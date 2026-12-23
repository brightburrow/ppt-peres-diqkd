/-
  CertCheckers.lean — Kernel-Verified Cholesky+DD Soundness Bridge, Exact Non-Commutative
  Projector Word Reduction, and Exact Monomial-Matching Verifiers
  (Lean 4 v4.33.1, zero Mathlib, zero custom axioms, zero sorry, zero native_decide)
-/
import CoreAlgebra

namespace CertCheckers

open CoreAlgebra

/-! ### Part 1: Soundness Bridge from Fast List Checkers to `CoreAlgebra.cholesky_dd_psd` -/

theorem sumRange_succ_zero (m : Nat) (f : Nat → Int) :
    sumRange (m + 1) f = f 0 + sumRange m (fun k => f (k + 1)) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
      rw [sumRange, ih, sumRange]
      omega

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

/-- Fast tail-recursive dot product of integer lists (zero-padded on the right). -/
def dotPad (xs ys : List Int) : Int :=
  let rec go (acc : Int) : List Int → List Int → Int
    | [], _ => acc
    | _, [] => acc
    | x :: xs', y :: ys' => go (acc + x * y) xs' ys'
  go 0 xs ys

private theorem dotPad_go_eq (acc : Int) :
    ∀ xs ys, dotPad.go acc xs ys = acc + dotList xs ys
  | [], _ => by simp [dotPad.go, dotList]
  | _ :: _, [] => by simp [dotPad.go, dotList]
  | x :: xs', y :: ys' => by
      simp [dotPad.go, dotList, dotPad_go_eq (acc + x * y) xs' ys']
      omega

theorem dotPad_eq_dotList (xs ys : List Int) : dotPad xs ys = dotList xs ys := by
  simp [dotPad, dotPad_go_eq]

theorem dotList_eq_sumRange :
    ∀ (n : Nat) (xs ys : List Int),
      xs.length ≤ n → ys.length ≤ n →
      dotList xs ys = sumRange n (fun k => xs.getD k 0 * ys.getD k 0)
  | 0, [], [], _, _ => by simp [dotList, sumRange]
  | 0, _ :: _, _, hx, _ => by simp at hx
  | 0, _, _ :: _, _, hy => by simp at hy
  | m + 1, [], ys, _, _ => by
      rw [sumRange_succ_zero]
      simp only [dotList, List.getD_nil, Int.zero_mul, Int.zero_add, sumRange_zero_fn]
  | m + 1, xs, [], _, _ => by
      rw [sumRange_succ_zero]
      simp only [List.getD_nil, Int.mul_zero, Int.zero_add, sumRange_zero_fn]
      cases xs <;> rfl
  | m + 1, x :: xs', y :: ys', hx, hy => by
      simp only [List.length_cons] at hx hy
      rw [sumRange_succ_zero]
      simp only [dotList, List.getD_cons_zero, List.getD_cons_succ]
      rw [dotList_eq_sumRange m xs' ys' (by omega) (by omega)]

/-- Matrix entry accessor with default 0. -/
def matAt (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Check that every row in `L` has length ≤ `n`. -/
def checkRowLensLe (n : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs => decide (r.length ≤ n) && checkRowLensLe n rs

theorem checkRowLensLe_sound (n : Nat) :
    ∀ (L : List (List Int)), checkRowLensLe n L = true →
      ∀ i, (L.getD i []).length ≤ n
  | [], _, i => by simp
  | r :: rs, h, 0 => by
      simp only [checkRowLensLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | r :: rs, h, i + 1 => by
      simp only [checkRowLensLe, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using checkRowLensLe_sound n rs h.2 i

/-- Universal quantifier checker over `{0, ..., n-1}`. -/
def checkForallNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && checkForallNat k p

theorem checkForallNat_sound (n : Nat) (p : Nat → Bool)
    (h : checkForallNat n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
      simp only [checkForallNat, Bool.and_eq_true] at h
      intro i hi
      by_cases hik : i = k
      · subst hik; exact h.1
      · exact ih h.2 i (by omega)

/-- Fast upper-triangle symmetry checker for `M` on `{0..n-1}` (hoists row `i`). -/
def checkSymMat (n : Nat) (M : List (List Int)) : Bool :=
  checkForallNat n (fun i =>
    let rowI := M.getD i []
    checkForallNat i (fun j => rowI.getD j 0 == matAt M j i))

theorem checkSymMat_sound (n : Nat) (M : List (List Int))
    (h : checkSymMat n M = true) :
    ∀ i j, i < n → j < n → matAt M i j = matAt M j i := by
  intro i j hi hj
  by_cases hlt : j < i
  · have h1 := checkForallNat_sound n _ h i hi
    have h2 := checkForallNat_sound i _ h1 j hlt
    simp only [beq_iff_eq] at h2
    exact h2
  · by_cases heq : i = j
    · subst heq; rfl
    · have hlt' : i < j := by omega
      have h1 := checkForallNat_sound n _ h j hj
      have h2 := checkForallNat_sound j _ h1 i hlt'
      simp only [beq_iff_eq] at h2
      exact h2.symm

/-- Fast zero-indexing row-by-row diagonal-dominance checker for `R_ij = S2 * M_ij - dotPad L_i L_j`. -/
def checkDDRow (S2 : Int) (i : Nat) (rowM rowLi : List Int) (allL : List (List Int)) : Bool :=
  let rec go (j : Nat) (diagVal : Int) (offSum : Int) :
      List Int → List (List Int) → Bool
    | [], [] => decide (offSum ≤ diagVal)
    | m_ij :: ms, rLj :: ls =>
        let r_ij := S2 * m_ij - dotPad rowLi rLj
        if j == i then
          go (j + 1) r_ij offSum ms ls
        else
          go (j + 1) diagVal (offSum + (Int.natAbs r_ij : Int)) ms ls
    | _, _ => false
  go 0 0 0 rowM allL

private theorem checkDDRow_go_sound (S2 : Int) (i n : Nat) (rowLi : List Int)
    (hLi : rowLi.length ≤ n) :
    ∀ (ms : List Int) (ls : List (List Int)) (j : Nat) (diagVal offSum : Int),
      (∀ k, (ls.getD k []).length ≤ n) →
      checkDDRow.go S2 i rowLi j diagVal offSum ms ls = true →
      ms.length = ls.length ∧
      (offSum + sumRange ms.length (fun k =>
        if j + k = i then 0
        else (Int.natAbs (S2 * ms.getD k 0 - sumRange n (fun t => rowLi.getD t 0 * (ls.getD k []).getD t 0)) : Int))
       ≤
       if i < j ∨ j + ms.length ≤ i then diagVal
       else S2 * ms.getD (i - j) 0 - sumRange n (fun t => rowLi.getD t 0 * (ls.getD (i - j) []).getD t 0)) := by
  intro ms
  induction ms with
  | nil =>
      intro ls j diagVal offSum _ h
      cases ls with
      | nil =>
          simp only [checkDDRow.go, decide_eq_true_eq] at h
          have hcond : i < j ∨ j ≤ i := by omega
          simp [sumRange, hcond, h]
      | cons _ _ => simp [checkDDRow.go] at h
  | cons m_ij ms' ih =>
      intro ls j diagVal offSum hls h
      cases ls with
      | nil => simp [checkDDRow.go] at h
      | cons rLj ls' =>
          have hrLj : rLj.length ≤ n := by simpa using hls 0
          have hls' : ∀ k, (ls'.getD k []).length ≤ n := fun k => by simpa using hls (k + 1)
          have hdot : dotPad rowLi rLj = sumRange n (fun t => rowLi.getD t 0 * rLj.getD t 0) := by
            rw [dotPad_eq_dotList, dotList_eq_sumRange n rowLi rLj hLi hrLj]
          simp only [checkDDRow.go] at h
          by_cases hji : j = i
          · subst hji
            simp only [beq_self_eq_true, ↓reduceIte] at h
            have ⟨hlen, hineq⟩ := ih ls' (j + 1) (S2 * m_ij - dotPad rowLi rLj) offSum hls' h
            refine ⟨by simp [hlen], ?_⟩
            have hcond1 : j < j + 1 ∨ j + 1 + ms'.length ≤ j := Or.inl (by omega)
            have hcond2 : ¬(j < j ∨ j + (ms'.length + 1) ≤ j) := by omega
            simp only [List.length_cons, hcond1, hcond2, ↓reduceIte] at hineq ⊢
            rw [sumRange_succ_zero]
            simp only [Nat.add_zero, ↓reduceIte, Int.zero_add, Nat.sub_self, List.getD_cons_zero]
            have hshift : sumRange ms'.length (fun k =>
                if j + (k + 1) = j then (0 : Int)
                else (Int.natAbs (S2 * (m_ij :: ms').getD (k + 1) 0 -
                  sumRange n (fun t => rowLi.getD t 0 * ((rLj :: ls').getD (k + 1) []).getD t 0)) : Int)) =
                sumRange ms'.length (fun k =>
                if j + 1 + k = j then (0 : Int)
                else (Int.natAbs (S2 * ms'.getD k 0 -
                  sumRange n (fun t => rowLi.getD t 0 * (ls'.getD k []).getD t 0)) : Int)) := by
              apply sumRange_congr; intro k _
              have hne2 : j + 1 + k ≠ j := by omega
              simp [hne2]
            rw [hshift, ← hdot]
            exact hineq
          · have hbeq : (j == i) = false := beq_false_of_ne hji
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
            let r_ij := S2 * m_ij - dotPad rowLi rLj
            have ⟨hlen, hineq⟩ := ih ls' (j + 1) diagVal (offSum + (Int.natAbs r_ij : Int)) hls' h
            refine ⟨by simp [hlen], ?_⟩
            simp only [List.length_cons]
            rw [sumRange_succ_zero]
            simp only [Nat.add_zero, hji, ↓reduceIte, List.getD_cons_zero]
            have hshift : sumRange ms'.length (fun k =>
                if j + (k + 1) = i then (0 : Int)
                else (Int.natAbs (S2 * (m_ij :: ms').getD (k + 1) 0 -
                  sumRange n (fun t => rowLi.getD t 0 * ((rLj :: ls').getD (k + 1) []).getD t 0)) : Int)) =
                sumRange ms'.length (fun k =>
                if j + 1 + k = i then (0 : Int)
                else (Int.natAbs (S2 * ms'.getD k 0 -
                  sumRange n (fun t => rowLi.getD t 0 * (ls'.getD k []).getD t 0)) : Int)) := by
              apply sumRange_congr; intro k _
              have hidx_eq : j + (k + 1) = j + 1 + k := by omega
              simp [hidx_eq]
            rw [hshift, ← hdot]
            have hrhs_eq :
                (if i < j ∨ j + (ms'.length + 1) ≤ i then diagVal
                 else S2 * (m_ij :: ms').getD (i - j) 0 -
                   sumRange n (fun t => rowLi.getD t 0 * ((rLj :: ls').getD (i - j) []).getD t 0)) =
                (if i < j + 1 ∨ j + 1 + ms'.length ≤ i then diagVal
                 else S2 * ms'.getD (i - (j + 1)) 0 -
                   sumRange n (fun t => rowLi.getD t 0 * (ls'.getD (i - (j + 1)) []).getD t 0)) := by
              by_cases hcond : i < j ∨ j + (ms'.length + 1) ≤ i
              · have hcond' : i < j + 1 ∨ j + 1 + ms'.length ≤ i := by omega
                simp [hcond, hcond']
              · have hcond' : ¬(i < j + 1 ∨ j + 1 + ms'.length ≤ i) := by omega
                have hsub : i - j = (i - (j + 1)) + 1 := by omega
                simp [hcond, hcond', hsub]
            rw [hrhs_eq]
            have : offSum + ((Int.natAbs (S2 * m_ij - dotPad rowLi rLj) : Int) +
              sumRange ms'.length (fun k =>
                if j + 1 + k = i then (0 : Int)
                else (Int.natAbs (S2 * ms'.getD k 0 -
                  sumRange n (fun t => rowLi.getD t 0 * (ls'.getD k []).getD t 0)) : Int))) =
              (offSum + (Int.natAbs r_ij : Int)) +
              sumRange ms'.length (fun k =>
                if j + 1 + k = i then (0 : Int)
                else (Int.natAbs (S2 * ms'.getD k 0 -
                  sumRange n (fun t => rowLi.getD t 0 * (ls'.getD k []).getD t 0)) : Int)) := by
              simp only [r_ij]; omega
            rw [this]
            exact hineq

/-- Check `checkDDRow` across all rows `i = 0 .. n-1`. -/
def checkAllDDRows (S2 : Int) (allL : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | i, rM :: ms, rL :: ls =>
      checkDDRow S2 i rM rL allL && checkAllDDRows S2 allL (i + 1) ms ls
  | _, _, _ => false

private theorem checkAllDDRows_sound (S2 : Int) (allL : List (List Int)) (n : Nat)
    (hallL : ∀ k, (allL.getD k []).length ≤ n) (hlenL : allL.length = n) :
    ∀ (ms ls : List (List Int)) (start : Nat),
      checkAllDDRows S2 allL start ms ls = true →
      (∀ k, (ls.getD k []).length ≤ n) →
      ∀ k, k < ms.length → start + k < n →
        sumRange n (fun j =>
          if j = start + k then 0
          else (Int.natAbs (S2 * (ms.getD k []).getD j 0 -
            sumRange n (fun t => (ls.getD k []).getD t 0 * (allL.getD j []).getD t 0)) : Int))
        ≤
        S2 * (ms.getD k []).getD (start + k) 0 -
          sumRange n (fun t => (ls.getD k []).getD t 0 * (allL.getD (start + k) []).getD t 0) := by
  intro ms
  induction ms with
  | nil => intro ls start _ _ k hk; simp at hk
  | cons rM ms' ih =>
      intro ls start h hls k hk hlt
      cases ls with
      | nil => simp [checkAllDDRows] at h
      | cons rL ls' =>
          simp only [checkAllDDRows, Bool.and_eq_true] at h
          cases k with
          | zero =>
              have hrL : rL.length ≤ n := by simpa using hls 0
              have ⟨hlen_rM, hineq⟩ := checkDDRow_go_sound S2 start n rL hrL rM allL 0 0 0 hallL h.1
              have hrM_n : rM.length = n := by rw [hlen_rM, hlenL]
              have hnot : ¬(n ≤ start) := by omega
              rw [hrM_n] at hineq
              simp only [Int.zero_add, Nat.zero_add, Nat.sub_zero] at hineq
              have hnot0 : ¬(start < 0 ∨ n ≤ start) := by omega
              simp only [hnot0, ↓reduceIte] at hineq
              simpa using hineq
          | succ k' =>
              have hls' : ∀ m, (ls'.getD m []).length ≤ n := fun m => by simpa using hls (m + 1)
              have hrec := ih ls' (start + 1) h.2 hls' k' (by simp at hk; omega) (by omega)
              have hidx : start + (k' + 1) = start + 1 + k' := by omega
              simpa [hidx] using hrec

/-- Complete kernel-reducible Cholesky + Diagonal Dominance PSD Checker. -/
def checkCholeskyDD (S : Int) (M L : List (List Int)) : Bool :=
  let n := M.length
  decide (0 < S)
  && decide (L.length == n)
  && checkRowLensLe n L
  && checkSymMat n M
  && checkAllDDRows (S * S) L 0 M L

theorem checkAllDDRows_nil (S2 : Int) (allL : List (List Int)) (i : Nat) :
    checkAllDDRows S2 allL i [] [] = true := rfl

theorem checkAllDDRows_cons (S2 : Int) (allL : List (List Int)) (i : Nat)
    (rM rL : List Int) (ms ls : List (List Int))
    (h1 : checkDDRow S2 i rM rL allL = true)
    (h2 : checkAllDDRows S2 allL (i + 1) ms ls = true) :
    checkAllDDRows S2 allL i (rM :: ms) (rL :: ls) = true := by
  simp only [checkAllDDRows, h1, h2, Bool.and_self]

theorem checkCholeskyDD_of_parts (S : Int) (M L : List (List Int))
    (hMeta : (decide (0 < S) && decide (L.length == M.length) && checkRowLensLe M.length L && checkSymMat M.length M) = true)
    (hDD : checkAllDDRows (S * S) L 0 M L = true) :
    checkCholeskyDD S M L = true := by
  simp only [checkCholeskyDD, hMeta, hDD, Bool.and_self]

/-- MASTER SOUNDNESS THEOREM:
    If `checkCholeskyDD S M L = true`, then `M` is PROVED positive semidefinite
    (`∀ v : Nat → Int, 0 ≤ quadFn M.length (matAt M) v`) with ZERO custom axioms! -/
theorem checkCholeskyDD_sound (S : Int) (M L : List (List Int))
    (h : checkCholeskyDD S M L = true) :
    ∀ v : Nat → Int, 0 ≤ quadFn M.length (matAt M) v := by
  simp only [checkCholeskyDD, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hS, hlenL⟩, hrowL⟩, hsymM⟩, hddM⟩
  have hL_le : ∀ k, (L.getD k []).length ≤ M.length := checkRowLensLe_sound M.length L hrowL
  have hsym_M : ∀ i j, i < M.length → j < M.length → matAt M i j = matAt M j i :=
    checkSymMat_sound M.length M hsymM
  have hsym_R : ∀ i j, i < M.length → j < M.length →
      S * S * matAt M i j - sumRange M.length (fun k => matAt L i k * matAt L j k) =
      S * S * matAt M j i - sumRange M.length (fun k => matAt L j k * matAt L i k) := by
    intro i j hi hj
    rw [hsym_M i j hi hj]
    have hcomm : sumRange M.length (fun k => matAt L i k * matAt L j k) =
                 sumRange M.length (fun k => matAt L j k * matAt L i k) := by
      apply sumRange_congr; intro k _; exact Int.mul_comm _ _
    rw [hcomm]
  have hdd_R : ∀ i, i < M.length →
      sumRange M.length (fun j => if j = i then 0 else
        (Int.natAbs (S * S * matAt M i j - sumRange M.length (fun k => matAt L i k * matAt L j k)) : Int))
      ≤ S * S * matAt M i i - sumRange M.length (fun k => matAt L i k * matAt L i k) := by
    intro i hi
    have hrec := checkAllDDRows_sound (S * S) L M.length hL_le hlenL M L 0 hddM hL_le i hi (by omega)
    simpa [matAt] using hrec
  exact cholesky_dd_psd M.length S hS (matAt M) (matAt L) hsym_R hdd_R

/-! ### Part 2: Fast Balanced Binary Trees for O(log N) Kernel-Reducible Monomial Accumulation -/

/-- Static balanced binary tree keyed by `Nat` (for O(log N) lookup and update in Lean 4 kernel!). -/
inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Nat → α → Tree α → Tree α → Tree α

/-- Build balanced `Tree α` directly from a `List (Nat × α)` via structural recursion on `fuel`
    (zero `WellFounded.fix`, 100% kernel-reducible in `decide`/`rfl`!). -/
def Tree.ofListFuel {α : Type} : Nat → Nat → List (Nat × α) → Tree α × List (Nat × α)
  | 0, _, l => (.leaf, l)
  | _, 0, l => (.leaf, l)
  | fuel + 1, n, l =>
      let m := n - 1
      let leftN := m / 2
      let rightN := m - leftN
      let (lt, rest1) := Tree.ofListFuel fuel leftN l
      match rest1 with
      | [] => (lt, [])
      | (k, v) :: rest2 =>
          let (rt, rest3) := Tree.ofListFuel fuel rightN rest2
          (.node k v lt rt, rest3)

def Tree.ofSortedList {α : Type} (xs : List (Nat × α)) : Tree α :=
  (Tree.ofListFuel 14 xs.length xs).1

def Tree.getD {α : Type} (t : Tree α) (key : Nat) (dflt : α) : α :=
  match t with
  | .leaf => dflt
  | .node k v l r =>
      if key == k then v
      else if key < k then l.getD key dflt
      else r.getD key dflt

def Tree.addInt (t : Tree Int) (key : Nat) (delta : Int) : Tree Int :=
  match t with
  | .leaf => .leaf
  | .node k v l r =>
      if key == k then .node k (v + delta) l r
      else if key < k then .node k v (l.addInt key delta) r
      else .node k v l (r.addInt key delta)

def Tree.eqAll (t : Tree Int) (expTree : Tree Int) : Bool :=
  match t, expTree with
  | .leaf, .leaf => true
  | .node k1 v1 l1 r1, .node k2 v2 l2 r2 =>
      k1 == k2 && v1 == v2 && l1.eqAll l2 && r1.eqAll r2
  | _, _ => false

/-- Balanced BST mapping a monomial key `κ` to its `Nat` index (O(log nMon) in kernel!). -/
inductive KeyBST (κ : Type) where
  | leaf : KeyBST κ
  | node : κ → Nat → KeyBST κ → KeyBST κ → KeyBST κ

def KeyBST.ofListFuel {κ : Type} : Nat → Nat → List (κ × Nat) → KeyBST κ × List (κ × Nat)
  | 0, _, l => (.leaf, l)
  | _, 0, l => (.leaf, l)
  | fuel + 1, n, l =>
      let m := n - 1
      let leftN := m / 2
      let rightN := m - leftN
      let (lt, rest1) := KeyBST.ofListFuel fuel leftN l
      match rest1 with
      | [] => (lt, [])
      | (k, idx) :: rest2 =>
          let (rt, rest3) := KeyBST.ofListFuel fuel rightN rest2
          (.node k idx lt rt, rest3)

def KeyBST.ofSortedList {κ : Type} (xs : List (κ × Nat)) : KeyBST κ :=
  (KeyBST.ofListFuel 14 xs.length xs).1

def isStrictlySorted {κ : Type} (cmp : κ → κ → Ordering) : List κ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (cmp x y == .lt) && isStrictlySorted cmp (y :: rest)

def KeyBST.find {κ : Type} (cmp : κ → κ → Ordering) (t : KeyBST κ) (key : κ) : Option Nat :=
  match t with
  | .leaf => none
  | .node k idx l r =>
      match cmp key k with
      | .eq => some idx
      | .lt => l.find cmp key
      | .gt => r.find cmp key

/-! ### Part 3: Exact Non-Commutative Projector Word Reduction & O(n^2 log nMon) Kernel Verifiers -/

/-- A single-party projector operator `(input, outcome)`. -/
abbrev Op := Nat × Nat

/-- Reduce a single-party product of projectors using:
    1. Idempotency: `(x, a) * (x, a) = (x, a)`.
    2. Orthogonality within same input: `(x, a) * (x, b) = 0` (`none`) when `a ≠ b`.
    Returns `none` if the word reduces to the zero operator, else `some reduced`. -/
def reducePartyWord (w : List Op) : Option (List Op) :=
  let rec go (acc : List Op) : List Op → Option (List Op)
    | [] => some acc.reverse
    | op :: rest =>
        match acc with
        | [] => go [op] rest
        | prev :: _ =>
            if prev.1 == op.1 then
              if prev.2 == op.2 then
                go acc rest
              else
                none
            else
              go (op :: acc) rest
  go [] w

/-- Lexicographic comparison on `List Op` so we canonically identify `w` with `w.reverse`. -/
def cmpOp (a b : Op) : Ordering :=
  match compare a.1 b.1 with
  | .eq => compare a.2 b.2
  | o => o

def cmpWord : List Op → List Op → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmpOp x y with
      | .eq => cmpWord xs ys
      | o => o

def cmpMonomial (m1 m2 : List Op × List Op) : Ordering :=
  match cmpWord m1.1 m2.1 with
  | .eq => cmpWord m1.2 m2.2
  | o => o

/-- Canonical key for bipartite monomial `(wA, wB)` under global adjoint `(wA, wB) ~ (wA.rev, wB.rev)`. -/
def evalMonomialKey (wA wB : List Op) : List Op × List Op :=
  let fwd := (wA, wB)
  let rev := (wA.reverse, wB.reverse)
  match cmpMonomial fwd rev with
  | .gt => rev
  | _ => fwd

/-- Sparse matrix-vector dot product using an O(log d) Tree vector! -/
def sparseDotTree (spRow : List (Nat × Int)) (vec : Tree Int) : Int :=
  spRow.foldl (fun acc (p, c) => acc + c * vec.getD p 0) 0

/-- Build O(log d) Tree for each row of `M` (so `MRCols` uses zero list/array indexing!). -/
def buildMRColTrees (M : List (List Int)) (RCols : List (List (Nat × Int))) : List (Tree Int) :=
  let MRowTrees : List (Nat × Tree Int) :=
    M.zipIdx.map (fun (row, p) =>
      (p, Tree.ofSortedList (row.zipIdx.map (fun (v, q) => (q, v)))))
  RCols.map (fun col =>
    Tree.ofSortedList (MRowTrees.map (fun (p, rowT) => (p, sparseDotTree col rowT))))

/-- Build balanced zero-initialized `Tree Int` for keys `0 .. nMon - 1`. -/
def buildZeroTree (nMon : Nat) : Tree Int :=
  Tree.ofSortedList ((List.range nMon).map (fun m => (m, (0 : Int))))

/-- Build balanced expected-value `Tree Int` from `expectedScaled : List Int`. -/
def buildExpTree (expectedScaled : List Int) : Tree Int :=
  Tree.ofSortedList (expectedScaled.zipIdx.map (fun (v, m) => (m, v)))

/-- Verify exact monomial identity for a bipartite PPT-NPA SOS certificate using ONLY
    O(log nMon) balanced tree updates and linear list walks (zero Array overhead!).
    Requires `monKeys` to be strictly sorted (checked by `isStrictlySorted`). -/
def verifyPPTMonomials
    (basis : List (List Op × List Op))
    (permBrev : List Nat)
    (M : List (List Int))
    (RCols : List (List (Nat × Int)))
    (monKeys : List (List Op × List Op))
    (expectedScaled : List Int) : Bool :=
  let n := basis.length
  let nMon := monKeys.length
  if permBrev.length != n || RCols.length != n || expectedScaled.length != nMon then false
  else if !isStrictlySorted cmpMonomial monKeys then false
  else
    let bst := KeyBST.ofSortedList (monKeys.zipIdx)
    let MRColTrees := buildMRColTrees M RCols
    let RColTree := Tree.ofSortedList (RCols.zipIdx.map (fun (c, i) => (i, c)))
    let MRTree := Tree.ofSortedList (MRColTrees.zipIdx.map (fun (t, i) => (i, t)))
    -- Pre-zip basis with (RCol, RCol_pt, MRCol, MRCol_pt)!
    let rowItems :=
      let rec mkItems : List (List Op × List Op) → List Nat → List (List (Nat × Int)) → List (Tree Int) →
          List ((List Op × List Op) × List (Nat × Int) × List (Nat × Int) × Tree Int × Tree Int)
        | b :: bs, p :: ps, rc :: rcs, mr :: mrs =>
            (b, rc, RColTree.getD p [], mr, MRTree.getD p .leaf) :: mkItems bs ps rcs mrs
        | _, _, _, _ => []
      mkItems basis permBrev RCols MRColTrees
    let (okAll, accTree) :=
      rowItems.foldl (fun (okI, accI) ((uA, uB), colI, colIpt, _, _) =>
        if !okI then (false, accI)
        else
          let uArev := uA.reverse
          let uBrev := uB.reverse
          rowItems.foldl (fun (okJ, accJ) ((vA, vB), _, _, mrJ, mrJpt) =>
            if !okJ then (false, accJ)
            else
              match reducePartyWord (uArev ++ vA) with
              | none => (true, accJ)
              | some wA =>
                  let (okG, accG) :=
                    match reducePartyWord (uBrev ++ vB) with
                    | none => (true, accJ)
                    | some wB =>
                        let zG := sparseDotTree colI mrJ
                        if zG == 0 then (true, accJ)
                        else
                          match bst.find cmpMonomial (evalMonomialKey wA wB) with
                          | none => (false, accJ)
                          | some m => (true, accJ.addInt m zG)
                  if !okG then (false, accG)
                  else
                    match reducePartyWord (vB ++ uBrev) with
                    | none => (true, accG)
                    | some wBpt =>
                        let zPT := sparseDotTree colIpt mrJpt
                        if zPT == 0 then (true, accG)
                        else
                          match bst.find cmpMonomial (evalMonomialKey wA wBpt) with
                          | none => (false, accG)
                          | some m => (true, accG.addInt m zPT)
          ) (true, accI)
      ) (true, buildZeroTree nMon)
    okAll && accTree.eqAll (buildExpTree expectedScaled)

/-- Exact verifier for Classical Bipartite Lasserre-2 XOR certificate (Theorem 2). -/
def verifyLas2Monomials
    (basis : List (Nat × Nat))
    (M : List (List Int))
    (RCols : List (List (Nat × Int)))
    (monKeys : List (Nat × Nat))
    (expectedScaled : List Int) : Bool :=
  let n := basis.length
  let nMon := monKeys.length
  if RCols.length != n || expectedScaled.length != nMon then false
  else
    let cmpPair (p q : Nat × Nat) : Ordering :=
      match compare p.1 q.1 with
      | .eq => compare p.2 q.2
      | o => o
    if !isStrictlySorted cmpPair monKeys then false
    else
    let bst := KeyBST.ofSortedList (monKeys.zipIdx)
    let MRColTrees := buildMRColTrees M RCols
    let rowItems :=
      let rec mkItems : List (Nat × Nat) → List (List (Nat × Int)) → List (Tree Int) →
          List ((Nat × Nat) × List (Nat × Int) × Tree Int)
        | b :: bs, rc :: rcs, mr :: mrs => (b, rc, mr) :: mkItems bs rcs mrs
        | _, _, _ => []
      mkItems basis RCols MRColTrees
    let (okAll, accTree) :=
      rowItems.foldl (fun (okI, accI) ((a1, b1), colI, _) =>
        if !okI then (false, accI)
        else
          rowItems.foldl (fun (okJ, accJ) ((a2, b2), _, mrJ) =>
            if !okJ then (false, accJ)
            else
              let z := sparseDotTree colI mrJ
              if z == 0 then (true, accJ)
              else
                match bst.find cmpPair (a1 ^^^ a2, b1 ^^^ b2) with
                | none => (false, accJ)
                | some m => (true, accJ.addInt m z)
          ) (true, accI)
      ) (true, buildZeroTree nMon)
    okAll && accTree.eqAll (buildExpTree expectedScaled)

end CertCheckers
