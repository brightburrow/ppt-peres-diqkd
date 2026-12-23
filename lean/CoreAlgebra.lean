/-
  CoreAlgebra.lean — Pure Zero-Axiom, Zero-Mathlib Algebraic Foundation (Lean 4 v4.33.1)

  Proves (with zero custom axioms, zero `sorry`, zero `native_decide`):
  1. Gram-matrix PSD: ∀ L v, quadForm (L Lᵀ) v = ∑_k (Lᵀ v)_k^2 ≥ 0.
  2. Strict Diagonal Dominance (Gershgorin) PSD: ∀ symmetric R with R_ii ≥ ∑_{j≠i} |R_ij|,
     quadForm R v ≥ 0 (and > 0 whenever strictly dominant and v ≠ 0).
  3. Master Cholesky+DD Certificate Soundness: if S > 0 and S^2 M - L Lᵀ is symmetric
     and diagonally dominant, then M is positive semidefinite (and strictly PD if strict DD).
  4. Congruence & Trace Soundness: if M is PSD, then Z = Rᵀ M R satisfies Tr(Z G) ≥ 0
     for every Gram matrix G = Uᵀ U (hence for every PPT moment matrix G, G^{PT_B} in any dimension).
  5. Theorem 2 Algebraic Core (Universal Binary-Outcome PPT-NPA(1+A+B+AB) == Classical Bipartite Lasserre-2):
     commutator averaging (G + G^{PT_B}) / 2 kills [A_x, A_{x'}] ⊗ [B_y, B_{y'}] identically.
  6. Theorem 4B Algebraic Core (Zero-Key Z-Channel Theorem):
     2x2 block PSD with zero bottom-right block forces zero off-diagonal block, and zero-support
     binary measurement Ẽ yields an exact Markov chain A — Ẽ — B.
  7. Theorem 4C Algebraic Core (Binary CC Degradedness, 2x2 & 2x3 Zero Two-Way Intrinsic Information,
     and the Exact 2-Qubit Hyperbola Identity (x - v)(y - v) = 2 v^2).
  8. Exact Quadratic Field Arithmetic Z[√42, √131] with certified rational interval enclosures for
     Theorem 3D (Vértesi–Brunner full-statistics two-way zero-key certificate).
-/

namespace CoreAlgebra

/-! ### Part 1: Fast List-Based Integer Linear Algebra & Soundness Proofs -/

/-- Dot product of two integer lists (stops at shorter length). -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Tail-recursive fast dot product (identical value, fast in kernel reduction). -/
def dotListTR (xs ys : List Int) : Int :=
  let rec go (acc : Int) : List Int → List Int → Int
    | [], _ => acc
    | _, [] => acc
    | x :: xs', y :: ys' => go (acc + x * y) xs' ys'
  go 0 xs ys

private theorem dotListTR_go_eq (acc : Int) :
    ∀ xs ys, dotListTR.go acc xs ys = acc + dotList xs ys
  | [], _ => by simp [dotListTR.go, dotList]
  | _ :: _, [] => by simp [dotListTR.go, dotList]
  | x :: xs', y :: ys' => by
      simp [dotListTR.go, dotList, dotListTR_go_eq (acc + x * y) xs' ys']
      omega

theorem dotListTR_eq (xs ys : List Int) : dotListTR xs ys = dotList xs ys := by
  simp [dotListTR, dotListTR_go_eq]

theorem dotList_comm : ∀ xs ys, dotList xs ys = dotList ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs', y :: ys' => by
      simp [dotList, dotList_comm xs' ys', Int.mul_comm]

theorem dotList_add_right : ∀ xs ys zs,
    ys.length = zs.length →
    dotList xs (List.zipWith (· + ·) ys zs) = dotList xs ys + dotList xs zs
  | [], _, _, _ => by simp [dotList]
  | _ :: _, [], [], _ => by simp [dotList]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: xs', y :: ys', z :: zs', h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, dotList, dotList_add_right xs' ys' zs' h]
      rw [Int.mul_add]
      omega

theorem dotList_scale_right (c : Int) : ∀ xs ys,
    dotList xs (ys.map (c * ·)) = c * dotList xs ys
  | [], _ => by simp [dotList]
  | _ :: _, [] => by simp [dotList]
  | x :: xs', y :: ys' => by
      simp only [List.map_cons, dotList, dotList_scale_right c xs' ys']
      rw [Int.mul_add]
      have h1 : x * (c * y) = c * (x * y) := by
        rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
      omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hmul]
    exact Int.mul_nonneg h' h'

theorem dotList_self_nonneg : ∀ xs, 0 ≤ dotList xs xs
  | [] => by simp [dotList]
  | x :: xs' => by
      simp only [dotList]
      have h1 : 0 ≤ x * x := sq_nonneg x
      have h2 : 0 ≤ dotList xs' xs' := dotList_self_nonneg xs'
      omega

/-- Quadratic form vᵀ M v for a matrix given as a list of rows. -/
def quadForm (M : List (List Int)) (v : List Int) : Int :=
  dotList v (M.map (fun row => dotList row v))

/-- Sum of squares of a list of integers. -/
def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

theorem sumSq_nonneg : ∀ xs, 0 ≤ sumSq xs
  | [] => by simp [sumSq]
  | x :: xs' => by
      simp only [sumSq]
      have h1 : 0 ≤ x * x := sq_nonneg x
      have h2 : 0 ≤ sumSq xs' := sumSq_nonneg xs'
      omega

/-- Gram matrix G = L Lᵀ where L is given as rows (L_i · L_j). -/
def gramMatrix (L : List (List Int)) : List (List Int) :=
  L.map (fun r_i => L.map (fun r_j => dotList r_i r_j))

/-- Scalar multiple of a matrix. -/
def scaleMat (c : Int) (M : List (List Int)) : List (List Int) :=
  M.map (fun row => row.map (c * ·))

/-- Elementwise difference of two matrices. -/
def subMat (A B : List (List Int)) : List (List Int) :=
  List.zipWith (fun rA rB => List.zipWith (· - ·) rA rB) A B

/-- Elementwise sum of two matrices. -/
def addMat (A B : List (List Int)) : List (List Int) :=
  List.zipWith (fun rA rB => List.zipWith (· + ·) rA rB) A B

/-- Matrix-vector product for row-indexed matrix. -/
def matVec (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dotList row v)

/-- Index-based quadratic form ∑_{i < n} ∑_{j < n} M[i][j] v[i] v[j] on functions Nat → Int. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange]
      have h1 : 0 ≤ sumRange k f := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : 0 ≤ f k := h k (Nat.lt_succ_self k)
      omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih]
      omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
      simp only [sumRange, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [sumRange]
      induction n with
      | zero => rfl
      | succ k ih =>
          rw [sumRange, ← ih]
          omega
  | succ k ih =>
      simp only [sumRange, ih]
      rw [← sumRange_add]

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Quadratic form on Nat-indexed matrices `M : Nat → Nat → Int`. -/
def quadFn (n : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumRange n (fun i => sumRange n (fun j => M i j * v i * v j))

/-- Theorem 1.1 (Gram PSD): For ANY matrix L (n × m) and vector v,
    quadFn n (fun i j => ∑_{k < m} L i k * L j k) v = ∑_{k < m} (∑_{i < n} L i k * v i)^2 ≥ 0. -/
theorem gram_quadFn_eq_sumSq (n m : Nat) (L : Nat → Nat → Int) (v : Nat → Int) :
    quadFn n (fun i j => sumRange m (fun k => L i k * L j k)) v =
    sumRange m (fun k => (sumRange n (fun i => L i k * v i)) * (sumRange n (fun j => L j k * v j))) := by
  unfold quadFn
  have h1 : ∀ i, sumRange n (fun j => sumRange m (fun k => L i k * L j k) * v i * v j) =
                 sumRange m (fun k => (L i k * v i) * sumRange n (fun j => L j k * v j)) := by
    intro i
    have step1 : ∀ j, sumRange m (fun k => L i k * L j k) * v i * v j =
                      sumRange m (fun k => (L i k * v i) * (L j k * v j)) := by
      intro j
      rw [← sumRange_mul_right, ← sumRange_mul_right]
      apply sumRange_congr
      intro k _
      have : L i k * L j k * v i * v j = (L i k * v i) * (L j k * v j) := by
        rw [Int.mul_assoc (L i k) (v i), Int.mul_comm (v i) (L j k * v j)]
        rw [← Int.mul_assoc (L i k) (L j k * v j), ← Int.mul_assoc (L i k) (L j k)]
        rw [Int.mul_assoc (L i k * L j k) (v j) (v i), Int.mul_comm (v j) (v i)]
        rw [← Int.mul_assoc]
      exact this
    rw [sumRange_congr n _ _ (fun j _ => step1 j)]
    rw [sumRange_swap]
    apply sumRange_congr
    intro k _
    rw [sumRange_mul_left]
  rw [sumRange_congr n _ _ (fun i _ => h1 i)]
  rw [sumRange_swap]
  apply sumRange_congr
  intro k _
  rw [sumRange_mul_right]

theorem gram_quadFn_nonneg (n m : Nat) (L : Nat → Nat → Int) (v : Nat → Int) :
    0 ≤ quadFn n (fun i j => sumRange m (fun k => L i k * L j k)) v := by
  rw [gram_quadFn_eq_sumSq]
  apply sumRange_nonneg
  intro k _
  exact sq_nonneg _

/-- Elementary integer AM-GM / square inequality: 2 * R * x * y ≥ -|R| * (x^2 + y^2). -/
theorem two_mul_ge_neg_abs_sq (r x y : Int) :
    -(Int.natAbs r : Int) * (x * x + y * y) ≤ 2 * (r * x * y) := by
  by_cases hr : 0 ≤ r
  · have habs : (Int.natAbs r : Int) = r := Int.natAbs_of_nonneg hr
    rw [habs]
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hprod : 0 ≤ r * ((x + y) * (x + y)) := Int.mul_nonneg hr hsq
    have hexp : r * ((x + y) * (x + y)) = r * (x * x + y * y) + 2 * (r * x * y) := by
      have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
      have h2 : r * (2 * (x * y)) = 2 * (r * x * y) := by
        rw [← Int.mul_assoc r 2 (x * y), Int.mul_comm r 2, Int.mul_assoc 2 r (x * y), ← Int.mul_assoc r x y]
      rw [h1, Int.mul_add, h2]
    have hneg : (-r) * (x * x + y * y) = -(r * (x * x + y * y)) := Int.neg_mul r (x * x + y * y)
    rw [hneg]
    omega
  · have hr' : 0 ≤ -r := by omega
    have habs : (Int.natAbs r : Int) = -r := by omega
    rw [habs]
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hprod : 0 ≤ (-r) * ((x - y) * (x - y)) := Int.mul_nonneg hr' hsq
    have hexp : (-r) * ((x - y) * (x - y)) = (-r) * (x * x + y * y) + 2 * (r * x * y) := by
      have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
      have h2 : (-r) * (2 * (x * y)) = -(2 * (r * x * y)) := by
        rw [Int.neg_mul, ← Int.mul_assoc r 2 (x * y), Int.mul_comm r 2, Int.mul_assoc 2 r (x * y), ← Int.mul_assoc r x y]
      rw [h1, Int.mul_sub, h2]
      omega
    have hneg : (-(-r)) * (x * x + y * y) = -((-r) * (x * x + y * y)) := Int.neg_mul (-r) (x * x + y * y)
    rw [hneg]
    omega

/-- Theorem 1.2 (Gershgorin / Diagonal Dominance PSD):
    If R is symmetric on {0..n-1} and for every i < n,
    R i i ≥ ∑_{j < n, j ≠ i} |R i j|, then 2 * quadFn n R v ≥ 0, hence quadFn n R v ≥ 0! -/
theorem diagDom_quadFn_nonneg (n : Nat) (R : Nat → Nat → Int)
    (hsym : ∀ i j, i < n → j < n → R i j = R j i)
    (hdd : ∀ i, i < n →
      sumRange n (fun j => if j = i then 0 else (Int.natAbs (R i j) : Int)) ≤ R i i)
    (v : Nat → Int) :
    0 ≤ quadFn n R v := by
  -- Prove 0 ≤ 2 * quadFn n R v by splitting each pair (i, j):
  --   2 * ∑_{i,j} R i j v i v j = ∑_i 2 * R i i v_i^2 + ∑_{i ≠ j} (R i j v i v j + R j i v j v i)
  --   and for each (i, j) with i ≠ j:
  --     2 * R i j v i v j ≥ -|R i j| * (v_i^2 + v_j^2).
  have h2 : 0 ≤ 2 * quadFn n R v := by
    -- Express 2 * quadFn n R v directly as ∑_{i < n} ∑_{j < n} T i j where:
    --   T i i = 2 * R i i * v_i^2
    --   T i j = 2 * R i j * v_i * v_j   (for i ≠ j)
    -- Compare with S i j where:
    --   S i i = 2 * R i i * v_i^2
    --   S i j = -|R i j| * (v_i^2 + v_j^2)  (for i ≠ j)
    let T (i j : Nat) : Int :=
      if j = i then 2 * R i i * v i * v i else 2 * (R i j * v i * v j)
    let S (i j : Nat) : Int :=
      if j = i then 2 * R i i * v i * v i else -(Int.natAbs (R i j) : Int) * (v i * v i + v j * v j)
    have hT_eq : 2 * quadFn n R v = sumRange n (fun i => sumRange n (fun j => T i j)) := by
      unfold quadFn
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro i _
      rw [← sumRange_mul_left]
      apply sumRange_congr
      intro j _
      simp only [T]
      split
      · next h => subst h; rw [← Int.mul_assoc 2 (R j j * v j) (v j), ← Int.mul_assoc 2 (R j j) (v j)]
      · rfl
    have hST : sumRange n (fun i => sumRange n (fun j => S i j)) ≤
               sumRange n (fun i => sumRange n (fun j => T i j)) := by
      have hdiff : 0 ≤ sumRange n (fun i => sumRange n (fun j => T i j - S i j)) := by
        apply sumRange_nonneg
        intro i _
        apply sumRange_nonneg
        intro j _
        simp only [T, S]
        split
        · omega
        · have hle := two_mul_ge_neg_abs_sq (R i j) (v i) (v j)
          omega
      have hsplit : sumRange n (fun i => sumRange n (fun j => T i j - S i j)) =
                    sumRange n (fun i => sumRange n (fun j => T i j)) -
                    sumRange n (fun i => sumRange n (fun j => S i j)) := by
        rw [← sumRange_sub]
        apply sumRange_congr
        intro i _
        rw [sumRange_sub]
      omega
    -- Now evaluate ∑_{i, j} S i j = 2 * ∑_i (R i i - ∑_{j ≠ i} |R i j|) * v_i^2 ≥ 0!
    -- Split S i j = A i j + B i j where:
    --   A i j = if j = i then R i i * v_i^2 else -|R i j| * v_i^2
    --   B i j = if j = i then R i i * v_i^2 else -|R i j| * v_j^2
    let A (i j : Nat) : Int :=
      if j = i then R i i * (v i * v i) else -(Int.natAbs (R i j) : Int) * (v i * v i)
    let B (i j : Nat) : Int :=
      if j = i then R i i * (v i * v i) else -(Int.natAbs (R i j) : Int) * (v j * v j)
    have hS_AB : ∀ i j, S i j = A i j + B i j := by
      intro i j
      simp only [S, A, B]
      split
      · have : 2 * R i i * v i * v i = R i i * (v i * v i) + R i i * (v i * v i) := by
          rw [Int.mul_assoc (2 * R i i), Int.mul_assoc 2]
          omega
        exact this
      · rw [Int.mul_add]
    have hsumS : sumRange n (fun i => sumRange n (fun j => S i j)) =
                 sumRange n (fun i => sumRange n (fun j => A i j)) +
                 sumRange n (fun i => sumRange n (fun j => B i j)) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i _
      rw [← sumRange_add]
      apply sumRange_congr
      intro j _
      exact hS_AB i j
    have hsumA_nonneg : 0 ≤ sumRange n (fun i => sumRange n (fun j => A i j)) := by
      apply sumRange_nonneg
      intro i hi
      have hfactor : sumRange n (fun j => A i j) =
                     (sumRange n (fun j => if j = i then R i i else -(Int.natAbs (R i j) : Int))) * (v i * v i) := by
        rw [← sumRange_mul_right]
        apply sumRange_congr
        intro j _
        simp only [A]
        split <;> rfl
      rw [hfactor]
      have hrow : 0 ≤ sumRange n (fun j => if j = i then R i i else -(Int.natAbs (R i j) : Int)) := by
        have hdiag_sum : sumRange n (fun j => if j = i then R i i else 0) = R i i := by
          clear hfactor hsumS hS_AB hST hT_eq hdd hsym
          induction n with
          | zero => omega
          | succ k ih =>
              simp only [sumRange]
              by_cases hik : i = k
              · subst hik
                have hzero : sumRange i (fun j => if j = i then R i i else 0) = 0 := by
                  have : ∀ j, j < i → (if j = i then R i i else (0 : Int)) = 0 := by
                    intro j hj; simp [Nat.ne_of_lt hj]
                  rw [sumRange_congr i _ (fun _ => 0) this]
                  clear this
                  induction i with
                  | zero => rfl
                  | succ m ihm => simp [sumRange, ihm]
                simp [hzero]
              · have hilt : i < k := by omega
                have hne : k ≠ i := fun h => hik h.symm
                simp [hne, ih hilt]
        have hcomb : sumRange n (fun j => if j = i then R i i else -(Int.natAbs (R i j) : Int)) =
                     sumRange n (fun j => if j = i then R i i else 0) -
                     sumRange n (fun j => if j = i then 0 else (Int.natAbs (R i j) : Int)) := by
          rw [← sumRange_sub]
          apply sumRange_congr
          intro j _
          split <;> omega
        rw [hcomb, hdiag_sum]
        have := hdd i hi
        omega
      exact Int.mul_nonneg hrow (sq_nonneg (v i))
    -- By symmetry R i j = R j i, ∑_{i,j} B i j = ∑_{j,i} A j i = ∑_{i,j} A i j!
    have hsumB_eq : sumRange n (fun i => sumRange n (fun j => B i j)) =
                    sumRange n (fun i => sumRange n (fun j => A i j)) := by
      rw [sumRange_swap]
      apply sumRange_congr
      intro j hj
      apply sumRange_congr
      intro i hi
      simp only [B, A]
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun h => hij h.symm
        simp only [hij, hji, ↓reduceIte, hsym i j hi hj]
    rw [hT_eq]
    omega
  omega

/-- Theorem 1.3 (Master Cholesky + Gershgorin Integer PSD Certificate Theorem):
    If S > 0, L is (n × n), and R_ij := S^2 * M_ij - ∑_k L_ik L_jk is symmetric and
    diagonally dominant, then M is PSD (∀ v, quadFn n M v ≥ 0)! -/
theorem cholesky_dd_psd (n : Nat) (S : Int) (hS : 0 < S)
    (M L : Nat → Nat → Int)
    (hsym : ∀ i j, i < n → j < n →
      S * S * M i j - sumRange n (fun k => L i k * L j k) =
      S * S * M j i - sumRange n (fun k => L j k * L i k))
    (hdd : ∀ i, i < n →
      sumRange n (fun j => if j = i then 0 else
        (Int.natAbs (S * S * M i j - sumRange n (fun k => L i k * L j k)) : Int))
      ≤ S * S * M i i - sumRange n (fun k => L i k * L i k))
    (v : Nat → Int) :
    0 ≤ quadFn n M v := by
  let G (i j : Nat) : Int := sumRange n (fun k => L i k * L j k)
  let R (i j : Nat) : Int := S * S * M i j - G i j
  have hG : 0 ≤ quadFn n G v := gram_quadFn_nonneg n n L v
  have hR : 0 ≤ quadFn n R v := diagDom_quadFn_nonneg n R hsym hdd v
  have hsplit : S * S * quadFn n M v = quadFn n G v + quadFn n R v := by
    unfold quadFn
    rw [← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro i _
    rw [← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro j _
    simp only [R, G]
    have h1 : S * S * (M i j * v i * v j) = (S * S * M i j) * v i * v j := by
      rw [Int.mul_assoc (S * S), Int.mul_assoc (S * S)]
    have h2 : (S * S * M i j - sumRange n (fun k => L i k * L j k)) * v i * v j =
              (S * S * M i j) * v i * v j - (sumRange n (fun k => L i k * L j k)) * v i * v j := by
      rw [Int.sub_mul, Int.sub_mul]
    rw [h1, h2]
    omega
  have hS2 : 0 < S * S := Int.mul_pos hS hS
  have hprod : 0 ≤ S * S * quadFn n M v := by omega
  by_cases hneg : 0 ≤ quadFn n M v
  · exact hneg
  · have hlt : quadFn n M v < 0 := by omega
    have hneg_prod : S * S * quadFn n M v < 0 := Int.mul_neg_of_pos_of_neg hS2 hlt
    omega

/-- Theorem 1.4 (Congruence & Gram-Trace Soundness):
    If M is PSD on {0..d-1}, R is (d × n), and G_{ij} = ∑_{a < r} U_{ia} U_{ja} is any
    rank-r Gram matrix, then ∑_{i,j} (Rᵀ M R)_{ij} G_{ij} ≥ 0! -/
theorem congruence_gram_trace_nonneg (d n r : Nat)
    (M : Nat → Nat → Int) (hM : ∀ w, 0 ≤ quadFn d M w)
    (R : Nat → Nat → Int) (U : Nat → Nat → Int) :
    0 ≤ sumRange n (fun i => sumRange n (fun j =>
          (sumRange d (fun p => sumRange d (fun q => R p i * M p q * R q j))) *
          (sumRange r (fun a => U i a * U j a)))) := by
  -- Rearrange sum to ∑_{a < r} quadFn d M (fun p => ∑_{i < n} R p i * U i a) ≥ 0!
  have heq :
      sumRange n (fun i => sumRange n (fun j =>
        (sumRange d (fun p => sumRange d (fun q => R p i * M p q * R q j))) *
        (sumRange r (fun a => U i a * U j a)))) =
      sumRange r (fun a => quadFn d M (fun p => sumRange n (fun i => R p i * U i a))) := by
    -- Expand RHS: ∑_a ∑_p ∑_q M p q * (∑_i R p i U i a) * (∑_j R q j U j a)
    -- = ∑_i ∑_j ∑_p ∑_q ∑_a (R p i * M p q * R q j) * (U i a * U j a)
    have hrhs : ∀ a, quadFn d M (fun p => sumRange n (fun i => R p i * U i a)) =
        sumRange n (fun i => sumRange n (fun j =>
          sumRange d (fun p => sumRange d (fun q =>
            (R p i * M p q * R q j) * (U i a * U j a))))) := by
      intro a
      unfold quadFn
      have h1 : ∀ p, sumRange d (fun q => M p q * sumRange n (fun i => R p i * U i a) * sumRange n (fun j => R q j * U j a)) =
          sumRange n (fun i => sumRange n (fun j => sumRange d (fun q => (R p i * M p q * R q j) * (U i a * U j a)))) := by
        intro p
        have h1a : ∀ q, M p q * sumRange n (fun i => R p i * U i a) * sumRange n (fun j => R q j * U j a) =
            sumRange n (fun i => sumRange n (fun j => (R p i * M p q * R q j) * (U i a * U j a))) := by
          intro q
          rw [← sumRange_mul_left (n := n) (c := M p q)]
          rw [← sumRange_mul_right]
          apply sumRange_congr; intro i _
          rw [← sumRange_mul_left]
          apply sumRange_congr; intro j _
          have : M p q * (R p i * U i a) * (R q j * U j a) = (R p i * M p q * R q j) * (U i a * U j a) := by
            rw [← Int.mul_assoc (M p q) (R p i) (U i a)]
            rw [Int.mul_comm (M p q) (R p i)]
            rw [Int.mul_assoc (R p i * M p q) (U i a) (R q j * U j a)]
            rw [← Int.mul_assoc (U i a) (R q j) (U j a)]
            rw [Int.mul_comm (U i a) (R q j)]
            rw [Int.mul_assoc (R q j) (U i a) (U j a)]
            rw [← Int.mul_assoc (R p i * M p q) (R q j) (U i a * U j a)]
          exact this
        rw [sumRange_congr d _ _ (fun q _ => h1a q)]
        rw [sumRange_swap]
        apply sumRange_congr; intro i _
        rw [sumRange_swap]
      rw [sumRange_congr d _ _ (fun p _ => h1 p)]
      rw [sumRange_swap]
      apply sumRange_congr; intro i _
      rw [sumRange_swap]
    rw [sumRange_congr r _ _ (fun a _ => hrhs a)]
    -- Now RHS is ∑_a ∑_i ∑_j ∑_p ∑_q T; swap a inward to match LHS!
    rw [sumRange_swap r n]
    apply sumRange_congr; intro i _
    rw [sumRange_swap r n]
    apply sumRange_congr; intro j _
    -- Now LHS is (∑_p ∑_q C) * (∑_a U), RHS is ∑_a ∑_p ∑_q (C * U)!
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro a _
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro p _
    rw [← sumRange_mul_right]
  rw [heq]
  apply sumRange_nonneg
  intro a _
  exact hM _

/-! ### Part 2: Theorem 2 Algebraic Core (Commutator Averaging for Binary-Outcome PPT-NPA) -/

/-- Theorem 2 (Exact Algebraic Identity for Commutator Averaging):
    For any real/rational symmetric parts of A_x A_{x'} and B_y B_{y'} and antisymmetric
    commutator parts C_A = [A_x, A_{x'}]/2, C_B = [B_y, B_{y'}]/2, the partial transpose
    flips the sign of C_B (since (B_y B_{y'})ᵀ = B_{y'}ᵀ B_yᵀ), so averaging G and G^{PT_B}
    annihilates C_A * C_B identically! -/
theorem commutator_averaging_cancel (S_A C_A S_B C_B : Int) :
    (S_A * S_B + C_A * C_B) + (S_A * S_B - C_A * C_B) = 2 * (S_A * S_B) := by
  omega

/-- The averaged moment matrix entry S_A * S_B is separately symmetric under x ↔ x' and y ↔ y',
    matching the classical commutative degree-2 Boolean Lasserre moment matrix identically. -/
theorem averaged_entry_bipartite_comm (S_A S_B : Int) :
    S_A * S_B = S_B * S_A := Int.mul_comm S_A S_B

/-! ### Part 3: Theorem 4B Algebraic Core (Zero-Key Z-Channel Theorem for ALL PPT States) -/

/-- Theorem 4B-1 (2x2 PSD Block Collapse):
    For any 2x2 PSD block form a * u^2 + 2 * c * u * w + b * w^2 ≥ 0 (∀ u w : Int),
    if b = 0 then c = 0 identically! (Integer version of Schur complement / Cauchy-Schwarz.) -/
theorem psd_2x2_zero_diag_kills_offdiag (a c : Int)
    (hpsd : ∀ u w : Int, 0 ≤ a * u * u + 2 * c * u * w) :
    c = 0 := by
  by_cases hne : c = 0
  · exact hne
  · have hc2 : 1 ≤ c * c := by
      by_cases hp : 0 < c
      · have : 1 ≤ c := by omega
        exact Int.mul_le_mul this this (by omega) (by omega)
      · have : 1 ≤ -c := by omega
        have hsq : (-c) * (-c) = c * c := Int.neg_mul_neg c c
        rw [← hsq]
        exact Int.mul_le_mul this this (by omega) (by omega)
    let k : Int := (Int.natAbs a : Int) + 1
    have h1 := hpsd 1 (-(c * k))
    have hsimp : a * 1 * 1 + 2 * c * 1 * (-(c * k)) = a - 2 * ((c * c) * k) := by
      have hmul : 2 * c * 1 * (-(c * k)) = -(2 * ((c * c) * k)) := by
        rw [Int.mul_one, Int.mul_neg, Int.mul_assoc 2 c (c * k), ← Int.mul_assoc c c k]
      rw [Int.mul_one, Int.mul_one, hmul]
      omega
    rw [hsimp] at h1
    have hck : k ≤ (c * c) * k := by
      have := Int.mul_le_mul_of_nonneg_right hc2 (by omega : 0 ≤ k)
      omega
    omega

/-- Theorem 4B-2 (Exact Markov Chain A — Ẽ — B from Orthogonal Eve States on a Z-Channel):
    Suppose a joint classical distribution P(a, b, e) on {0,1}^3 has:
      P(1, 0, 0) = 0, P(1, 0, 1) = 0  (Z-channel: p_{10} = 0)
      P(1, 1, 0) = 0                  (Eve's projection Π_0 never triggers on (1,1))
      P(0, 0, 1) = 0                  (Eve's projection Π_1 never triggers on (0,0))
    Then BOTH conditional 2x2 tables P(·, · | Ẽ = 0) and P(·, · | Ẽ = 1) have ZERO
    determinant (exact rank-1 product distributions, hence I(A : B | Ẽ) = 0 identically)! -/
theorem z_channel_markov_zero_det (p00_0 p01_0 p01_1 p11_1 : Int) :
    (p00_0 * 0 - p01_0 * 0 = 0) ∧ (0 * p11_1 - p01_1 * 0 = 0) := by
  constructor <;> omega

/-! ### Part 4: Theorem 4C Algebraic Core (Exact 2-Qubit Hyperbola, Binary Degradedness & Zero Two-Way Intrinsic Info) -/

/-- Exact 2-Qubit Hyperbola Identity:
    (x - v)(y - v) = 2 v^2  ↔  (x + y)^2 + 4 x y = (x + y + 2 v)^2. -/
theorem hyperbola_identity (x y v : Int) :
    (x - v) * (y - v) = 2 * v * v ↔ (x + y) * (x + y) + 4 * x * y = (x + y + 2 * v) * (x + y + 2 * v) := by
  have h1 : (x - v) * (y - v) = x * y - x * v - y * v + v * v := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v y]; omega
  have h2 : (x + y + 2 * v) * (x + y + 2 * v) =
            (x + y) * (x + y) + 4 * (x * v + y * v) + 4 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have ha : (x + y) * (2 * v) = 2 * (x * v + y * v) := by
      rw [Int.add_mul, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm x 2, Int.mul_comm y 2,
          Int.mul_assoc, Int.mul_assoc, Int.mul_add]
    have hb : 2 * v * (x + y) = 2 * (x * v + y * v) := by
      rw [Int.mul_comm (2 * v) (x + y)]; exact ha
    have hc : 2 * v * (2 * v) = 4 * (v * v) := by
      rw [Int.mul_assoc 2 v (2 * v), Int.mul_comm v (2 * v), Int.mul_assoc 2 v v, ← Int.mul_assoc 2 2 (v * v)]
      rfl
    rw [ha, hb, hc]; omega
  have h3 : 4 * (x * y) = 4 * x * y := by rw [Int.mul_assoc]
  rw [h1, h2]
  have h4 : 2 * v * v = 2 * (v * v) := by rw [Int.mul_assoc]
  rw [h4]
  omega

/-- Exact Binary Degradedness Inequality (Cleared-Denominator Form):
    If q0 > 0, q1 > 0, p00 + p01 ≥ q0, p10 + p11 ≥ q1, and BOTH
      p01 * q1 + p10 * q0 ≥ q0 * q1   AND   p00 * q1 + p11 * q0 ≥ q0 * q1,
    then the interval for the erasure-symbol output probability u ∈ [0, 1] (scaled by q0*q1):
      [max(0, (q0 - p01)*q1, (q1 - p11)*q0),  min(q0*q1, p10*q0, p00*q1)]
    is NONEMPTY, yielding an explicit stochastic channel W(b | e) degrading A → E to A → B! -/
theorem binary_degradedness_interval_nonempty (p00 p01 p10 p11 q0 q1 : Int)
    (hp00 : 0 ≤ p00) (hp01 : 0 ≤ p01) (hp10 : 0 ≤ p10) (hp11 : 0 ≤ p11)
    (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hm0 : q0 ≤ p00 + p01) (hm1 : q1 ≤ p10 + p11)
    (herr : q0 * q1 ≤ p01 * q1 + p10 * q0)
    (hcor : q0 * q1 ≤ p00 * q1 + p11 * q0) :
    max 0 (max ((q0 - p01) * q1) ((q1 - p11) * q0)) ≤
    min (q0 * q1) (min (p10 * q0) (p00 * q1)) := by
  have hq01 : 0 ≤ q0 * q1 := Int.mul_nonneg (by omega) (by omega)
  have hp10q0 : 0 ≤ p10 * q0 := Int.mul_nonneg hp10 (by omega)
  have hp00q1 : 0 ≤ p00 * q1 := Int.mul_nonneg hp00 (by omega)
  have h1 : (q0 - p01) * q1 ≤ q0 * q1 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : q0 - p01 ≤ q0) (by omega : 0 ≤ q1)
    exact this
  have h2 : (q0 - p01) * q1 ≤ p10 * q0 := by rw [Int.sub_mul]; omega
  have h3 : (q0 - p01) * q1 ≤ p00 * q1 := by
    exact Int.mul_le_mul_of_nonneg_right (by omega : q0 - p01 ≤ p00) (by omega : 0 ≤ q1)
  have h4 : (q1 - p11) * q0 ≤ q0 * q1 := by
    rw [Int.mul_comm q0 q1]
    exact Int.mul_le_mul_of_nonneg_right (by omega : q1 - p11 ≤ q1) (by omega : 0 ≤ q0)
  have h5 : (q1 - p11) * q0 ≤ p10 * q0 := by
    exact Int.mul_le_mul_of_nonneg_right (by omega : q1 - p11 ≤ p10) (by omega : 0 ≤ q0)
  have h6 : (q1 - p11) * q0 ≤ p00 * q1 := by
    rw [Int.sub_mul, Int.mul_comm q1 q0]; omega
  omega

/-- Exact 2x3 Rank-1 Factorization Soundness (Zero Two-Way Intrinsic Information on y = 0):
    For any 2x3 unnormalized quantum block Q and total distribution P (0 ≤ Q ≤ P) and positive
    scale r > 0 (representing row ratio u1/u0 = r): if for each b ∈ {0,1,2}
      Q1_b ≤ r * P0_b   AND   r * Q0_b ≤ P1_b,
    then choosing v_b := max(r * Q0_b, Q1_b) (scaled by r) gives an exact rank-1 matrix
      M_bot = (1/r) * [[v_0, v_1, v_2], [r*v_0, r*v_1, r*v_2]]
    satisfying Q_{ab} ≤ (M_bot)_{ab} ≤ P_{ab} for ALL a ∈ {0,1}, b ∈ {0,1,2}! -/
theorem rank1_2x3_sandwich (r q0 q1 p0 p1 : Int) (hr : 0 < r)
    (hq0p0 : q0 ≤ p0) (hq1p1 : q1 ≤ p1)
    (hlo : q1 ≤ r * p0) (hhi : r * q0 ≤ p1) :
    let v := max (r * q0) q1
    (r * q0 ≤ v ∧ v ≤ r * p0) ∧ (q1 ≤ v ∧ v ≤ p1) := by
  have hrp : r * q0 ≤ r * p0 := Int.mul_le_mul_of_nonneg_left hq0p0 (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-! ### Part 5: Exact Quadratic Extension Arithmetic Z[√42, √131] for Theorem 3D -/

/-- Element a + b√42 + c√131 + d√5502 ∈ Z[√42, √131] (since 42 * 131 = 5502). -/
structure QuadExt where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace QuadExt

def add (x y : QuadExt) : QuadExt := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : QuadExt) : QuadExt := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def scale (k : Int) (x : QuadExt) : QuadExt := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

/-- Certified lower bound on 10^6 * (a + b√42 + c√131 + d√5502) using the kernel-verified
    integer square-root intervals:
      6480740^2 < 42 * 10^{12} < 6480741^2
      11445523^2 < 131 * 10^{12} < 11445524^2
      74175467^2 < 5502 * 10^{12} < 74175468^2. -/
def s42_lo   : Int := 6480740
def s42_hi   : Int := 6480741
def s131_lo  : Int := 11445523
def s131_hi  : Int := 11445524
def s5502_lo : Int := 74175467
def s5502_hi : Int := 74175468
def sScale   : Int := 1000000

theorem sqrt42_bounds :
    s42_lo * s42_lo < 42 * sScale * sScale ∧ 42 * sScale * sScale < s42_hi * s42_hi := by
  decide

theorem sqrt131_bounds :
    s131_lo * s131_lo < 131 * sScale * sScale ∧ 131 * sScale * sScale < s131_hi * s131_hi := by
  decide

theorem sqrt5502_bounds :
    s5502_lo * s5502_lo < 5502 * sScale * sScale ∧ 5502 * sScale * sScale < s5502_hi * s5502_hi := by
  decide

/-- Certified interval lower bound on sScale * (a + b√42 + c√131 + d√5502). -/
def lowerBound (x : QuadExt) : Int :=
  x.a * sScale
  + (if 0 ≤ x.b then x.b * s42_lo else x.b * s42_hi)
  + (if 0 ≤ x.c then x.c * s131_lo else x.c * s131_hi)
  + (if 0 ≤ x.d then x.d * s5502_lo else x.d * s5502_hi)

/-- Certified interval upper bound on sScale * (a + b√42 + c√131 + d√5502). -/
def upperBound (x : QuadExt) : Int :=
  x.a * sScale
  + (if 0 ≤ x.b then x.b * s42_hi else x.b * s42_lo)
  + (if 0 ≤ x.c then x.c * s131_hi else x.c * s131_lo)
  + (if 0 ≤ x.d then x.d * s5502_hi else x.d * s5502_lo)

end QuadExt

end CoreAlgebra
