/-
  MainTheorems.lean — Top-Level Master Verification & Zero-Custom-Axiom Audit (Lean 4 v4.33.1)

  Imports ALL 7 standalone modules (zero Mathlib, zero custom axioms, zero sorry, zero native_decide)
  and prints the exact kernel axiom footprint of every main theorem:
    - Theorem 1: Peres & Revised Peres Conjectures for the ENTIRE (3,2; 3,2) scenario (I_3322 ≤ 0 & CHSH ≤ 2)
    - Theorem 2: Universal PPT-NPA(1+A+B+AB) == Classical Bipartite Lasserre-2 + Non-CHSH 5×5 facet M_A5 ≤ 11
                 (with exact witness proving CHSH-sum bounds strictly fail at 11.5 > 11)
    - Theorem 3A: Universal dimension-independent PPT ceiling I_VB(ρ_PPT) ≤ 1/800
    - Theorem 3B: Universal dimension-independent key-error bound I_VB(ρ_PPT) ≤ (1/20) p(0,1|x,1)
    - Theorem 3C: Universal dimension-independent distribution bound I_VB(ρ_PPT) ≤ (1/100) p(1,1|x,1)
                  + Universal 2-qubit hyperbola one-way degradedness (A→B and B→A) across all dimensions
    - Theorem 3D: Exact Z[√42, √131] full-statistics two-way zero-key proof K_DI^{↔}(P_VB14; x, y) = 0
                  across ALL 6 key pairs (x, y) ∈ {0,1,2} × {0,1} on Vértesi & Brunner's 3×3 state
    - Theorem 4B/4C: Exact Zero-Key Z-Channel Theorem (all PPT states, all general POVMs, all dimensions)
                     + Binary CC Degradedness & 2×3 Rank-1 Zero Two-Way Intrinsic Information Lemmas
-/
import CoreAlgebra
import CertCheckers
import Cert1_I3322
import Cert2_MA5_XOR
import Cert3A_VB14_Ceiling
import Cert3BC_VB14_KeyBounds
import Cert3D_VB14_FullTwoWay

namespace MainTheorems

-- Core universal soundness & algebraic theorems
#print axioms CoreAlgebra.cholesky_dd_psd
#print axioms CoreAlgebra.congruence_gram_trace_nonneg
#print axioms CoreAlgebra.commutator_averaging_cancel
#print axioms CoreAlgebra.psd_2x2_zero_diag_kills_offdiag
#print axioms CoreAlgebra.z_channel_markov_zero_det
#print axioms CoreAlgebra.hyperbola_identity
#print axioms CoreAlgebra.binary_degradedness_interval_nonempty
#print axioms CoreAlgebra.rank1_2x3_sandwich
#print axioms CertCheckers.checkCholeskyDD_sound

-- Theorem 1: Entire (3,2; 3,2) scenario (I_3322 <= 0 & CHSH <= 2)
#print axioms Cert1_I3322.chsh_two_square_sos
#print axioms Cert1_I3322.i3322_M_psd
#print axioms Cert1_I3322.i3322_monomials_exact

-- Theorem 2: Non-CHSH 5x5 XOR facet M_A5 <= 11 + CHSH-sum separation
#print axioms Cert2_MA5_XOR.ma5_M_psd
#print axioms Cert2_MA5_XOR.ma5_monomials_exact
#print axioms Cert2_MA5_XOR.ma5_beats_all_chsh_sums

-- Theorem 3A: Universal VB14 PPT ceiling I_VB <= 1/800
#print axioms Cert3A_VB14_Ceiling.ceil_M_psd
#print axioms Cert3A_VB14_Ceiling.ceil_monomials_exact

-- Theorems 3B & 3C: Universal VB14 key-table bounds & universal one-way no-DIQKD synthesis
#print axioms Cert3BC_VB14_KeyBounds.p01_M_psd
#print axioms Cert3BC_VB14_KeyBounds.p01_monomials_exact
#print axioms Cert3BC_VB14_KeyBounds.p11_M_psd
#print axioms Cert3BC_VB14_KeyBounds.p11_monomials_exact
#print axioms Cert3BC_VB14_KeyBounds.universal_oneway_both_directions_degraded

-- Theorem 3D: Exact symbolic full-statistics two-way zero key on VB14 across all 6 key pairs
#print axioms Cert3D_VB14_FullTwoWay.weights_sum_to_one
#print axioms Cert3D_VB14_FullTwoWay.lam_0_1_3_4_strictly_pos
#print axioms Cert3D_VB14_FullTwoWay.lam2_strictly_pos_exact_algebraic
#print axioms Cert3D_VB14_FullTwoWay.vb14_exact_all15_coords
#print axioms Cert3D_VB14_FullTwoWay.vb14_twoway_y1_exact
#print axioms Cert3D_VB14_FullTwoWay.vb14_twoway_y0_exact

end MainTheorems
