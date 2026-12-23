# Exact Algebraic Certificates for the Peres and Revised Peres Conjectures

**BrightBurrow Labs** (`research@brightburrowlabs.com` · [brightburrowlabs.com](https://brightburrowlabs.com))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25550096.svg)](https://doi.org/10.5281/zenodo.25550096)

- **Archival Manuscript (Zenodo):** [doi:10.5281/zenodo.25550096](https://doi.org/10.5281/zenodo.25550096) (Concept DOI: [10.5281/zenodo.25550095](https://doi.org/10.5281/zenodo.25550095))
- **QIQCOP Open Problem (`op_ff65ae017a01688a`):** [qiqc-op.com/problem/op_ff65ae017a01688a](https://qiqc-op.com/problem/op_ff65ae017a01688a) · **Progress Report:** [Naixu-Guo/quantum-open-problems#231](https://github.com/Naixu-Guo/quantum-open-problems/issues/231)

Zero-custom-axiom, zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4 (`v4.33.1`) algebraic certificates and exact symbolic proofs (using only standard Lean core axioms `propext`, `Classical.choice`, `Quot.sound` in `CoreAlgebra`/`CertCheckers` and zero axioms on `Cert3D_VB14_FullTwoWay`, paired with analytic operator/facet/entropy bridges in the manuscript) addressing the **Peres Conjecture** and **Arnon-Friedman & Leditzky's Revised Peres Conjecture** ([QIQCOP Open Problem `op_ff65ae017a01688a`](https://qiqc-op.com/problem/op_ff65ae017a01688a)):

> *Does there exist a behavior with a bipartite PPT realization that certifies a strictly positive device-independent secret-key rate against general quantum adversaries with memory?*

---

## Main Results

### Theorem 1 — Entire $`(3,2;3,2)`$ Scenario (Peres & Revised Peres Conjectures)
For every bipartite PPT quantum state $`\rho_{AB}`$ in every dimension $`d \in [2,\infty]`$ (including infinite-dimensional commuting-operator PPT states) and every triple of binary POVMs on Alice and Bob:
- $`I_{3322}(\rho_{AB}) \le 0`$ and $`\mathrm{CHSH}(\rho_{AB}) \le 2`$, certified by an exact dyadic integer $`40 \times 40`$ strictly positive definite sum-of-squares (SOS) matrix over $`D = 2^{19} = 524{,}288`$ with zero residuals across all $`1{,}108`$ non-commutative projector monomials (`lean/Cert1_I3322.lean`) plus a closed-form two-square CHSH identity.
- By the Collins–Gisin / Śliwa facet classification of $`\mathcal{L}_{(3,2;3,2)}`$, every $`(3,2;3,2)`$ PPT behavior is local and therefore has strictly zero device-independent secret-key capacity under all one-way and two-way protocols: $`K_{\mathrm{DI}}^{\leftrightarrow}(P) = 0`$.

### Theorem 2 — Universal PPT–Lasserre-2 Equivalence for All Binary-Outcome Scenarios
For every $`m, n \ge 2`$ and every linear Bell functional $`I`$ on $`(m,2;n,2)`$ (with or without marginals), partial-transpose commutator averaging ($`Z = \frac{1}{2}\mathrm{Re}(\Gamma + \Gamma^{T_B})`$) proves the exact universal equality:

```math
\sup_{\rho \in \mathrm{PPT}} I(\rho) \;\le\; \mathrm{SDP}_{\mathrm{PPT\text{-}NPA}(1+A+B+AB)}(I) \;=\; \mathrm{Las}_2^{\mathrm{bip}}\!\big(\mathcal{L}_{(m,2;n,2)};\, I\big).
```

This strictly surpasses all CHSH-sum bounds: on Avis–Imai–Ito–Sasaki's non-CHSH $`5 \times 5`$ XOR facet $`M_{A_5}`$ (classical bound $`L = 11`$, quantum max $`Q \approx 13.135`$), we construct:
1. An explicit half-integer witness $`E \in \{\pm \frac{1}{2}\}^{5 \times 5}`$ satisfying all $`800`$ CHSH inequalities while scoring $`\langle M_{A_5}, E\rangle = \frac{23}{2} = 11.5 > 11`$.
2. An exact $`18 \times 18`$ strictly PD integer SOS certificate over $`2^{15}`$ (`lean/Cert2_MA5_XOR.lean`, $`0/146`$ monomial residuals) proving $`M_{A_5}(\rho_{\mathrm{PPT}}) \le 11`$ across all dimensions $`d \in [2,\infty]`$.

### Theorem 3 — Dimension-Independent Bounds & Exact Two-Way Zero Key in the Vértesi–Brunner $`(3,2;2,[3,2])`$ Scenario
In the exact scenario where Vértesi and Brunner (2014) disproved the original Peres conjecture and certified DI randomness, we establish:
1. **Universal PPT Ceiling (`lean/Cert3A_VB14_Ceiling.lean`):** An exact full-rank $`80 \times 80`$ strictly PD integer SOS certificate over $`2^{15}`$ ($`0/546`$ monomial residuals) proving $`I_{\mathrm{VB}}(\rho_{\mathrm{PPT}}) \le \frac{1}{800} = 1.25 \times 10^{-3}`$ across all dimensions $`d \in [2,\infty]`$ (over $`202\times`$ below the quantum maximum $`0.253196`$, vs. the sharp $`80\times 80`$ SDP optimum $`1.242805 \times 10^{-3}`$).
2. **Universal Key-Table Inequalities (`lean/Cert3BC_VB14_KeyBounds.lean`):** Exact $`41 \times 41`$ and $`53 \times 53`$ integer SOS certificates ($`0/546`$ residuals each) proving $`p(0,1 \mid x, 1) \ge 20\,I_{\mathrm{VB}}`$ and $`p(1,1 \mid x, 1) \ge 100\,I_{\mathrm{VB}}`$ for every PPT state in every dimension $`d \in [2,\infty]`$ and every $`x \in \{0,1,2\}`$.
3. **Dimension-Independent Impossibility of One-Way DIQKD:** Combining these certificates with an explicit two-qubit tilted-state hyperbola attack $`(q_0 - v)(q_1 - v) = 2v^2`$ and our exact Binary Degradedness Lemma proves $`K_{\mathrm{DI}}^{A \to B}(I_{\mathrm{VB}}, P_{x,1}) = K_{\mathrm{DI}}^{B \to A}(I_{\mathrm{VB}}, P_{x,1}) = 0`$ under arbitrary one-way noisy preprocessing across all dimensions $`d \in [2,\infty]`$ whenever $`p_{00} \ge \frac{6}{5} I_{\mathrm{VB}}`$, and exact two-way zero key $`K_{\mathrm{DI}}^{\leftrightarrow}(I_{\mathrm{VB}}, P_{x,1}) = 0`$ whenever $`p_{00} \ge (1+\sqrt{2})v`$ and $`p_{01} p_{10} \ge (3+2\sqrt{2})v^2`$ ($`98.2\times`$ margin on Vértesi–Brunner's behavior).
4. **Exact Full-Statistics Two-Way Zero Key on Vértesi & Brunner's $`3\times 3`$ Behavior (`lean/Cert3D_VB14_FullTwoWay.lean`):** Verified in exact algebraic arithmetic over $`\mathbb{Z}[\sqrt{42}, \sqrt{131}]`$, stripping off the fourth eigencomponent of $`\rho_{\mathrm{VB14}}`$ yields the exact identity $`P_{\mathrm{VB14}} = \frac{27}{6884}\, P(|\psi_4\rangle) + \sum_{k=0}^{4} \lambda_k^{\mathrm{loc}}\, \bar{v}_k`$ ($`\lambda_k^{\mathrm{loc}} > 0`$) across all $`30`$ probabilities, where $`\bar{v}_0,\dots,\bar{v}_4`$ are $`5`$ explicit $`S_3`$-orbits of $`18`$ deterministic local vertices. Coarsening Eve's classical label proves exact zero two-way intrinsic information $`I(A_x : B_y \downarrow E) = 0`$, hence $`K_{\mathrm{DI}}^{\leftrightarrow}(P_{\mathrm{VB14}};\, x, y) = 0`$ for all $`(x,y) \in \{0,1,2\} \times \{0,1\}`$ ($`15.0\times`$ safety factor on $`y=1`$ and $`18.8\times`$ on $`y=0`$; optimizing the $`|\psi_4\rangle`$ weight to exact rational $`q = 1/500`$ gives $`57.7\times`$ / $`72.2\times`$, and to the exact LP minimum $`q_{\min} = I_{\mathrm{VB}}(P_{\mathrm{VB14}})/I_{\mathrm{VB}}(|\psi_4\rangle) \approx 0.001989`$ gives $`58.4\times`$ / $`73.0\times`$, all symbolically verified in `scripts/verify_all_python.py`).

### Theorem 4 — Zero-Key Z-Channel Theorem & Local-Filter Rank Barrier
For **any** bipartite PPT state $`\rho_{AB}`$ in **any** dimension $`d \in [2,\infty]`$ and **any** general binary POVMs $`\{M_0,M_1\}`$, $`\{N_0,N_1\}`$, if a single off-diagonal error probability vanishes ($`p_{01}=0`$ or $`p_{10}=0`$), then block positivity of $`\rho_{AB}^{T_B} \succeq 0`$ forces:

```math
(\sqrt{M_0} \otimes \sqrt{N_0})\,\rho_{AB}\,(\sqrt{M_1} \otimes \sqrt{N_1}) \;=\; 0
\;\implies\; \mathrm{Tr}_E(\tilde\rho_{E|00}\tilde\rho_{E|11}) \;=\; 0
\;\implies\; I(A : B \mid \tilde E) \;=\; 0
\;\implies\; K_{\mathrm{ccq}}^{\leftrightarrow} \;=\; K_{\mathrm{DI}}^{\leftrightarrow} \;=\; 0.
```

This rules out zero-error exposed-boundary DIQKD mechanisms for all PPT states in all dimensions (even device-dependently), and complements our Local-Filter Rank Barrier for sifted PPT protocols.

---

## Certified Exact SOS Summary

| Lean 4 Module | Bound Certified | Dual $`r \times r`$ | Basis $`n`$ | Monomials $`N`$ | Denominator $`D`$ | Scale $`S`$ | Min Integer DD Margin | Monomial Residuals |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Cert1_I3322.lean` | $`I_{3322} \le 0`$ | $`40 \times 40`$ | $`100`$ | $`1{,}108`$ | $`2^{19}`$ | $`2^4`$ | $`+538{,}216`$ | `0 / 1,108` |
| `Cert2_MA5_XOR.lean` | $`M_{A_5} \le 11`$ | $`18 \times 18`$ | $`26`$ | $`146`$ | $`2^{15}`$ | $`2^6`$ | $`+13{,}900`$ | `0 / 146` |
| `Cert3A_VB14_Ceiling.lean` | $`I_{\mathrm{VB}} \le \frac{1}{800}`$ | $`80 \times 80`$ | $`80`$ | $`546`$ | $`2^{15}`$ | $`2^{15}`$ | $`+10{,}564{,}403`$ | `0 / 546` |
| `Cert3BC_VB14_KeyBounds.lean` | $`I_{\mathrm{VB}} \le \frac{1}{20} p_{01}`$ | $`41 \times 41`$ | $`80`$ | $`546`$ | $`2^{17}`$ | $`2^6`$ | $`+884{,}574`$ | `0 / 546` |
| `Cert3BC_VB14_KeyBounds.lean` | $`I_{\mathrm{VB}} \le \frac{1}{100} p_{11}`$ | $`53 \times 53`$ | $`80`$ | $`546`$ | $`3 \cdot 2^{20}`$ | $`2^6`$ | $`+59{,}169`$ | `0 / 546` |

Every positive-semidefiniteness claim is certified inside Lean 4 via $`S^2 M_{\mathrm{int}} = L_{\mathrm{int}} L_{\mathrm{int}}^T + R_{\mathrm{DD}}`$ with strictly positive Gershgorin margins (`CoreAlgebra.cholesky_dd_psd` + `CertCheckers.checkCholeskyDD_sound`), using only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`) — **zero** `sorryAx`, **zero** `Lean.ofReduceBool` (`native_decide`), and **zero** Mathlib dependencies.

---

## Repository Structure

```text
ppt-peres-diqkd/
├── lean/
│   ├── CoreAlgebra.lean             # Universal SOS, Cholesky+DD, Z-channel, hyperbola, and Q(sqrt(42),sqrt(131)) proofs
│   ├── CertCheckers.lean            # Soundness bridge + O(log N) balanced-tree non-commutative monomial verifiers
│   ├── Cert1_I3322.lean             # Theorem 1: 40x40 SOS for I_3322 <= 0 + CHSH two-square SOS
│   ├── Cert2_MA5_XOR.lean           # Theorem 2: 18x18 SOS for M_A5 <= 11 + half-integer CHSH-sum separation witness
│   ├── Cert3A_VB14_Ceiling.lean     # Theorem 3A: 80x80 SOS for universal I_VB <= 1/800
│   ├── Cert3BC_VB14_KeyBounds.lean  # Theorems 3B & 3C: 41x41 & 53x53 SOS + universal one-way no-DIQKD theorem
│   ├── Cert3D_VB14_FullTwoWay.lean  # Theorem 3D: Exact Z[sqrt(42),sqrt(131)] full-stats two-way zero key on VB14
│   └── MainTheorems.lean            # Master import & #print axioms audit of every theorem
├── certs/                           # Exact integer .npz dual certificates & Cholesky witnesses
├── scripts/
│   ├── verify_all_python.py         # Independent exact-integer & symbolic SymPy audit (runs under `python -W error`)
│   ├── generate_lean_certs.py       # Deterministic Lean 4 certificate generator from certs/
│   └── make_figures.py              # Reproduces all 3 publication figures (PDF + PNG)
├── figures/                         # Publication-quality figures (PDF + PNG)
├── paper/
│   ├── main.tex                     # Complete LaTeX manuscript
│   └── main.pdf                     # Compiled manuscript
├── verify.sh                        # End-to-end automated verification script
├── CITATION.cff                     # Citation metadata (Concept DOI 10.5281/zenodo.25550095)
├── SHA256SUMS.txt                   # Cryptographic hashes of all deliverables
└── LICENSE                          # MIT License
```

---

## Independent Verification

Requirements:
- Lean 4 (`v4.33.1`, via `elan`) — **no Mathlib or external Lean packages required**.
- Python 3 with `numpy`, `sympy`, and `matplotlib` (for the independent Python audit and figure regeneration).
- `tectonic` (optional, for recompiling `paper/main.tex`).

Run the complete end-to-end verification pipeline:

```bash
./verify.sh
```

This script:
1. Compiles all 8 standalone Lean 4 modules in dependency order (`CoreAlgebra` → `CertCheckers` → `Cert1`..`Cert3D` → `MainTheorems`) and asserts zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms in `#print axioms`.
2. Runs the independent exact-integer and symbolic SymPy verification suite under `python -W error scripts/verify_all_python.py`.
3. Regenerates all 3 publication figures under `python -W error scripts/make_figures.py`.
4. Recompiles `paper/main.tex` if `tectonic` is installed.

---

## License

MIT License — see [`LICENSE`](LICENSE).
