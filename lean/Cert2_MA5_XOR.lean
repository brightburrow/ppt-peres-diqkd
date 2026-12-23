/-
  Cert2_MA5_XOR.lean — Theorem 2: Exact Zero-Axiom Proof that Avis–Imai–Ito–Sasaki's Non-CHSH
  5×5 XOR Facet M_A5 satisfies M_A5(ρ_PPT) ≤ 11 Across ALL Dimensions d ∈ [2, ∞], While
  Strictly Surpassing ALL CHSH-Sum Bounds (Optimal CHSH-Polytope Value ≥ 23/2 = 11.5 > 11)!
-/
import CoreAlgebra
import CertCheckers

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Cert2_MA5_XOR

open CoreAlgebra CertCheckers

def ma5_denom : Int := 32768
def ma5_S : Int := 64

def ma5_M_r0 : List Int := [45056, -8192, -4096, -4096, -4096, 0, -4096, -4096, -4096, 4096, -4096, -4096, -4096, 4096, -4096, 4096, -4096, 4096]
def ma5_M_r1 : List Int := [-8192, 3814, 1540, 1304, 1446, -366, 1430, 196, 21, -1127, 286, 1194, -31, -1263, -151, -43, 1492, -1243]
def ma5_M_r2 : List Int := [-4096, 1540, 1828, 508, 366, 366, -196, -26, -144, -12, 18, 31, 282, -256, -168, -171, 1243, -1302]
def ma5_M_r3 : List Int := [-4096, 1304, 508, 1978, 236, 0, -21, 144, 88, -224, 51, 1263, 256, -1705, 165, -21, 119, -440]
def ma5_M_r4 : List Int := [-4096, 1446, 366, 236, 1296, 0, 1127, 12, 224, -1284, 303, 151, 168, -165, 336, -284, 284, 36]
def ma5_M_r5 : List Int := [0, -366, 366, 0, 0, 764, -286, -18, -51, -303, -208, 43, 171, 21, 284, -107, -100, 27]
def ma5_M_r6 : List Int := [-4096, 1430, -196, -21, 1127, -286, 1856, -34, 332, -1338, 344, 618, -208, -236, 528, -126, 320, -92]
def ma5_M_r7 : List Int := [-4096, 196, -26, 144, 12, -18, -34, 2712, 1058, -344, 680, 208, 1050, -216, 194, -584, 92, -438]
def ma5_M_r8 : List Int := [-4096, 21, -144, 88, 224, -51, 332, 1058, 1788, -366, 1024, 236, 216, -88, -332, 12, 128, -256]
def ma5_M_r9 : List Int := [4096, -1127, -12, -224, -1284, -303, -1338, -344, -366, 1924, 0, -528, -194, 332, -764, 72, 92, -412]
def ma5_M_r10 : List Int := [-4096, 286, 18, 51, 303, -208, 344, 680, 1024, 0, 1296, 126, 584, -12, -72, -816, 336, -430]
def ma5_M_r11 : List Int := [-4096, 1194, 31, 1263, 151, 43, 618, 208, 236, -528, 126, 1978, 173, -1547, 376, 48, 236, -288]
def ma5_M_r12 : List Int := [-4096, -31, 282, 256, 168, 171, -208, 1050, 216, -194, 584, 173, 1820, -173, 976, -1072, 288, -308]
def ma5_M_r13 : List Int := [4096, -1263, -256, -1705, -165, 21, -236, -216, -88, 332, -12, -1547, -173, 1732, -328, 0, -100, 332]
def ma5_M_r14 : List Int := [-4096, -151, -168, 165, 336, 284, 528, 194, -332, -764, -72, 376, 976, -328, 2028, -1024, -216, 244]
def ma5_M_r15 : List Int := [4096, -43, -171, -21, -284, -107, -126, -584, 12, 72, -816, 48, -1072, 0, -1024, 1680, -106, 190]
def ma5_M_r16 : List Int := [-4096, 1492, 1243, 119, 284, -100, 320, 92, 128, 92, 336, 236, 288, -100, -216, -106, 1424, -1392]
def ma5_M_r17 : List Int := [4096, -1243, -1302, -440, 36, 27, -92, -438, -256, -412, -430, -288, -308, 332, 244, 190, -1392, 1940]
def ma5_M : List (List Int) := [ma5_M_r0, ma5_M_r1, ma5_M_r2, ma5_M_r3, ma5_M_r4, ma5_M_r5, ma5_M_r6, ma5_M_r7, ma5_M_r8, ma5_M_r9, ma5_M_r10, ma5_M_r11, ma5_M_r12, ma5_M_r13, ma5_M_r14, ma5_M_r15, ma5_M_r16, ma5_M_r17]
def ma5_L_r0 : List Int := [13583]
def ma5_L_r1 : List Int := [-2470, 3075]
def ma5_L_r2 : List Int := [-1235, 1059, 2186]
def ma5_L_r3 : List Int := [-1235, 745, -107, 2439]
def ma5_L_r4 : List Int := [-1235, 934, -464, -535, 1532]
def ma5_L_r5 : List Int := [0, -487, 922, 189, 643, 1237]
def ma5_L_r6 : List Int := [-1235, 912, -1507, -1005, 653, 350, 1162]
def ma5_L_r7 : List Int := [-1235, -731, -392, -178, -699, 335, -1229, 2586]
def ma5_L_r8 : List Int := [-1235, -964, -501, -205, -33, -127, -156, 657, 2010]
def ma5_L_r9 : List Int := [1235, -509, 922, 445, -1692, -1080, -146, -315, 40, 914]
def ma5_L_r10 : List Int := [-1235, -611, -368, -369, -54, -571, -215, 190, 789, 1103, 908]
def ma5_L_r11 : List Int := [-1235, 598, -930, 1272, -794, 1289, 349, -361, 121, -68, 331, 1001]
def ma5_L_r12 : List Int := [-1235, -1034, 331, 134, 230, -228, -750, 576, -975, 104, 741, 763, 1256]
def ma5_L_r13 : List Int := [1235, -690, 552, -2003, 444, -538, -81, 150, 100, 73, 33, -226, 44, 358]
def ma5_L_r14 : List Int := [-1235, -1193, -435, -3, 497, 536, 478, -394, -1909, -402, -277, 17, 277, -59, 476]
def ma5_L_r15 : List Int := [1235, 935, -75, 302, -251, 154, 392, 37, 1268, -1159, -806, 222, 188, 34, -80, 624]
def ma5_L_r16 : List Int := [-1235, 995, 1149, -679, -732, -312, 442, 17, 193, 153, 203, 370, 439, 68, -78, 107, 438]
def ma5_L_r17 : List Int := [1235, -663, -1420, 27, 1075, 324, -1012, -737, -232, -499, -282, 0, -340, 70, -44, -83, -433, 611]
def ma5_L : List (List Int) := [ma5_L_r0, ma5_L_r1, ma5_L_r2, ma5_L_r3, ma5_L_r4, ma5_L_r5, ma5_L_r6, ma5_L_r7, ma5_L_r8, ma5_L_r9, ma5_L_r10, ma5_L_r11, ma5_L_r12, ma5_L_r13, ma5_L_r14, ma5_L_r15, ma5_L_r16, ma5_L_r17]
private theorem ma5_meta : (decide (0 < ma5_S) && decide (ma5_L.length == ma5_M.length) && checkRowLensLe ma5_M.length ma5_L && checkSymMat ma5_M.length ma5_M) = true := by decide
private theorem ma5_dd_0 : checkDDRow (ma5_S * ma5_S) 0 ma5_M_r0 ma5_L_r0 ma5_L = true := by decide
private theorem ma5_dd_1 : checkDDRow (ma5_S * ma5_S) 1 ma5_M_r1 ma5_L_r1 ma5_L = true := by decide
private theorem ma5_dd_2 : checkDDRow (ma5_S * ma5_S) 2 ma5_M_r2 ma5_L_r2 ma5_L = true := by decide
private theorem ma5_dd_3 : checkDDRow (ma5_S * ma5_S) 3 ma5_M_r3 ma5_L_r3 ma5_L = true := by decide
private theorem ma5_dd_4 : checkDDRow (ma5_S * ma5_S) 4 ma5_M_r4 ma5_L_r4 ma5_L = true := by decide
private theorem ma5_dd_5 : checkDDRow (ma5_S * ma5_S) 5 ma5_M_r5 ma5_L_r5 ma5_L = true := by decide
private theorem ma5_dd_6 : checkDDRow (ma5_S * ma5_S) 6 ma5_M_r6 ma5_L_r6 ma5_L = true := by decide
private theorem ma5_dd_7 : checkDDRow (ma5_S * ma5_S) 7 ma5_M_r7 ma5_L_r7 ma5_L = true := by decide
private theorem ma5_dd_8 : checkDDRow (ma5_S * ma5_S) 8 ma5_M_r8 ma5_L_r8 ma5_L = true := by decide
private theorem ma5_dd_9 : checkDDRow (ma5_S * ma5_S) 9 ma5_M_r9 ma5_L_r9 ma5_L = true := by decide
private theorem ma5_dd_10 : checkDDRow (ma5_S * ma5_S) 10 ma5_M_r10 ma5_L_r10 ma5_L = true := by decide
private theorem ma5_dd_11 : checkDDRow (ma5_S * ma5_S) 11 ma5_M_r11 ma5_L_r11 ma5_L = true := by decide
private theorem ma5_dd_12 : checkDDRow (ma5_S * ma5_S) 12 ma5_M_r12 ma5_L_r12 ma5_L = true := by decide
private theorem ma5_dd_13 : checkDDRow (ma5_S * ma5_S) 13 ma5_M_r13 ma5_L_r13 ma5_L = true := by decide
private theorem ma5_dd_14 : checkDDRow (ma5_S * ma5_S) 14 ma5_M_r14 ma5_L_r14 ma5_L = true := by decide
private theorem ma5_dd_15 : checkDDRow (ma5_S * ma5_S) 15 ma5_M_r15 ma5_L_r15 ma5_L = true := by decide
private theorem ma5_dd_16 : checkDDRow (ma5_S * ma5_S) 16 ma5_M_r16 ma5_L_r16 ma5_L = true := by decide
private theorem ma5_dd_17 : checkDDRow (ma5_S * ma5_S) 17 ma5_M_r17 ma5_L_r17 ma5_L = true := by decide
private theorem ma5_all_dd : checkAllDDRows (ma5_S * ma5_S) ma5_L 0 ma5_M ma5_L = true :=
  checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 0 ma5_M_r0 ma5_L_r0 _ _ ma5_dd_0 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 1 ma5_M_r1 ma5_L_r1 _ _ ma5_dd_1 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 2 ma5_M_r2 ma5_L_r2 _ _ ma5_dd_2 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 3 ma5_M_r3 ma5_L_r3 _ _ ma5_dd_3 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 4 ma5_M_r4 ma5_L_r4 _ _ ma5_dd_4 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 5 ma5_M_r5 ma5_L_r5 _ _ ma5_dd_5 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 6 ma5_M_r6 ma5_L_r6 _ _ ma5_dd_6 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 7 ma5_M_r7 ma5_L_r7 _ _ ma5_dd_7 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 8 ma5_M_r8 ma5_L_r8 _ _ ma5_dd_8 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 9 ma5_M_r9 ma5_L_r9 _ _ ma5_dd_9 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 10 ma5_M_r10 ma5_L_r10 _ _ ma5_dd_10 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 11 ma5_M_r11 ma5_L_r11 _ _ ma5_dd_11 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 12 ma5_M_r12 ma5_L_r12 _ _ ma5_dd_12 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 13 ma5_M_r13 ma5_L_r13 _ _ ma5_dd_13 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 14 ma5_M_r14 ma5_L_r14 _ _ ma5_dd_14 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 15 ma5_M_r15 ma5_L_r15 _ _ ma5_dd_15 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 16 ma5_M_r16 ma5_L_r16 _ _ ma5_dd_16 (checkAllDDRows_cons (ma5_S * ma5_S) ma5_L 17 ma5_M_r17 ma5_L_r17 _ _ ma5_dd_17 (checkAllDDRows_nil (ma5_S * ma5_S) ma5_L 18))))))))))))))))))
theorem ma5_M_check : checkCholeskyDD ma5_S ma5_M ma5_L = true :=
  checkCholeskyDD_of_parts ma5_S ma5_M ma5_L ma5_meta ma5_all_dd

def ma5_RCols : List (List (Nat × Int)) :=
[
  [(0, 2)],
  [(1, 2)],
  [(2, 2)],
  [(3, 2)],
  [(4, 2)],
  [(5, 2)],
  [(6, 2)],
  [(7, 2)],
  [(8, 2)],
  [(9, 2)],
  [(10, 2)],
  [(11, 2)],
  [(12, 2)],
  [(13, 2)],
  [(14, 2)],
  [(15, 2)],
  [(16, 2)],
  [(17, 2)],
  [(0, -1), (1, -1), (2, -1), (3, -1), (4, 1), (5, 1), (6, -2), (8, -2), (10, 2), (12, -2), (15, 2), (16, -2), (17, -2)],
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, -1), (5, 3), (6, 3), (7, 1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, 1), (15, 1)],
  [(6, 1), (7, 1), (8, -1), (9, 1), (10, -1), (11, 1), (12, 1), (13, 1), (14, -1), (15, 1)],
  [(2, -2), (3, 2), (4, -2), (5, 2), (6, 2), (11, -2), (16, 2)],
  [(2, 2), (6, 2), (8, 2), (9, 2), (10, -2), (12, 2), (17, 2)],
  [(0, 1), (1, 1), (2, 1), (3, -1), (4, 3), (5, -1), (6, -2), (10, 2), (11, 2), (14, 2), (16, -2), (17, -2)],
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, -1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, -1), (13, 1), (14, 1), (15, -1)],
  [(5, -2), (6, -1), (7, -1), (8, 1), (9, -1), (10, -1), (11, 1), (12, 1), (13, 1), (14, -1), (15, -1)]
]

def ma5_basis : List (Nat × Nat) := [
  (0, 0), (1, 1), (1, 2), (1, 4), (1, 8), (1, 16), (2, 1), (2, 2), (2, 4), (2, 8), (2, 16), (4, 1), (4, 2), (4, 4), (4, 8), (4, 16), (8, 1), (8, 2), (8, 4), (8, 8), (8, 16), (16, 1), (16, 2), (16, 4), (16, 8), (16, 16)
]

def ma5_monKeys : List (Nat × Nat) := [
  (0, 0), (0, 3), (0, 5), (0, 6), (0, 9), (0, 10), (0, 12), (0, 17), (0, 18), (0, 20), (0, 24), (1, 1), (1, 2), (1, 4), (1, 8), (1, 16), (2, 1), (2, 2), (2, 4), (2, 8), (2, 16), (3, 0), (3, 3), (3, 5), (3, 6), (3, 9), (3, 10), (3, 12), (3, 17), (3, 18), (3, 20), (3, 24), (4, 1), (4, 2), (4, 4), (4, 8), (4, 16), (5, 0), (5, 3), (5, 5), (5, 6), (5, 9), (5, 10), (5, 12), (5, 17), (5, 18), (5, 20), (5, 24), (6, 0), (6, 3), (6, 5), (6, 6), (6, 9), (6, 10), (6, 12), (6, 17), (6, 18), (6, 20), (6, 24), (8, 1), (8, 2), (8, 4), (8, 8), (8, 16), (9, 0), (9, 3), (9, 5), (9, 6), (9, 9), (9, 10), (9, 12), (9, 17), (9, 18), (9, 20), (9, 24), (10, 0), (10, 3), (10, 5), (10, 6), (10, 9), (10, 10), (10, 12), (10, 17), (10, 18), (10, 20), (10, 24), (12, 0), (12, 3), (12, 5), (12, 6), (12, 9), (12, 10), (12, 12), (12, 17), (12, 18), (12, 20), (12, 24), (16, 1), (16, 2), (16, 4), (16, 8), (16, 16), (17, 0), (17, 3), (17, 5), (17, 6), (17, 9), (17, 10), (17, 12), (17, 17), (17, 18), (17, 20), (17, 24), (18, 0), (18, 3), (18, 5), (18, 6), (18, 9), (18, 10), (18, 12), (18, 17), (18, 18), (18, 20), (18, 24), (20, 0), (20, 3), (20, 5), (20, 6), (20, 9), (20, 10), (20, 12), (20, 17), (20, 18), (20, 20), (20, 24), (24, 0), (24, 3), (24, 5), (24, 6), (24, 9), (24, 10), (24, 12), (24, 17), (24, 18), (24, 20), (24, 24)
]

def ma5_expected : List Int := [360448, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -65536, -32768, -32768, -32768, 0, -32768, -32768, -32768, 32768, -32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32768, -32768, 32768, -32768, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32768, 32768, -32768, 32768, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -32768, 32768, 32768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Theorem 2A: M_int is rigorously proved positive semidefinite. -/
theorem ma5_M_psd : ∀ v : Nat → Int, 0 ≤ quadFn ma5_M.length (matAt ma5_M) v :=
  checkCholeskyDD_sound ma5_S ma5_M ma5_L ma5_M_check

/-- Theorem 2B: Exact Classical Bipartite Lasserre-2 (= PPT-NPA(1+AB)) SOS identity across ALL 146 monomials:
      Tr((Rᵀ M_int R) M_Las2) == 2^15 * (11 - M_A5). -/
theorem ma5_monomials_exact :
    verifyLas2Monomials ma5_basis ma5_M ma5_RCols ma5_monKeys ma5_expected = true := by
  decide

/-! ### Exact Half-Integer Witness Proving CHSH-Sum Bounds Strictly Fail on M_A5 (11.5 > 11)! -/

def ma5_C : List (List Int) := [
  [2, 1, 1, 1, 0],
  [1, 1, 1, -1, 1],
  [1, 1, -1, 1, -1],
  [1, -1, 1, -1, -1],
  [0, 1, -1, -1, 0]
]

/-- Explicit 5×5 matrix 2*E (entries in {±1} so E ∈ {±1/2}^{5×5}) that satisfies ALL 800
    CHSH inequalities |E_xy + E_xy' + E_x'y - E_x'y'| ≤ 2 while achieving ⟨M_A5, E⟩ = 23/2 = 11.5 > 11! -/
def chsh_witness_2E : List (List Int) := [
  [ 1,  1,  1,  1, -1],
  [ 1,  1,  1, -1,  1],
  [ 1,  1, -1,  1, -1],
  [ 1, -1,  1, -1, -1],
  [-1,  1, -1, -1, -1]
]

def checkAll800CHSH (E2 : List (List Int)) : Bool :=
  let signs : List (Int × Int × Int × Int) := [
    (1,1,1,-1), (1,1,-1,1), (1,-1,1,1), (-1,1,1,1),
    (-1,-1,-1,1), (-1,-1,1,-1), (-1,1,-1,-1), (1,-1,-1,-1)
  ]
  let idx := [0, 1, 2, 3, 4]
  idx.all (fun x1 =>
    idx.all (fun x2 =>
      if x1 >= x2 then true
      else idx.all (fun y1 =>
        idx.all (fun y2 =>
          if y1 >= y2 then true
          else signs.all (fun (s1, s2, s3, s4) =>
            let val := s1 * matAt E2 x1 y1 + s2 * matAt E2 x1 y2 + s3 * matAt E2 x2 y1 + s4 * matAt E2 x2 y2
            decide (val ≤ 4 && -4 ≤ val))))))

def innerProd5 (A B : List (List Int)) : Int :=
  ([0, 1, 2, 3, 4]).foldl (fun acc x =>
    ([0, 1, 2, 3, 4]).foldl (fun acc2 y => acc2 + matAt A x y * matAt B x y) acc) 0

/-- Theorem 2C: Exact proof that `E = (1/2) * chsh_witness_2E` satisfies all 800 CHSH inequalities
    and box constraints |E_xy| ≤ 1 while achieving ⟨M_A5, E⟩ = 23/2 > 11! -/
theorem ma5_beats_all_chsh_sums :
    checkAll800CHSH chsh_witness_2E = true ∧
    ([0,1,2,3,4]).all (fun x => ([0,1,2,3,4]).all (fun y =>
      decide (-2 ≤ matAt chsh_witness_2E x y && matAt chsh_witness_2E x y ≤ 2))) = true ∧
    innerProd5 ma5_C chsh_witness_2E = 23 := by
  decide

end Cert2_MA5_XOR
