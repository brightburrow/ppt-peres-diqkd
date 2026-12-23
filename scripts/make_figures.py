#!/usr/bin/env python3
"""
Generate 3 publication-quality figures for the BrightBurrow Labs manuscript:
  - figures/fig1_hierarchy_landscape.pdf / .png
      Overview of certified Peres & Revised Peres bounds across canonical Bell scenarios
      (CHSH, I_3322, M_A5 non-CHSH 5x5 XOR, Paley7, and Vertesi-Brunner I_VB).
  - figures/fig2_vb14_hyperbola_phase.pdf / .png
      Universal dimension-independent PPT region in the (p_01/v, p_00/v) and (p_01*p_10 / v^2)
      key-generation plane for (3,2; 2,[3,2]), showing our 2-qubit hyperbola attack region,
      certified PPT-NPA(80x80) boundaries (p_01 >= 20v, p_11 >= 100v, I_VB <= 1/800),
      the exact 3x3 Vertesi-Brunner point (98.2x two-way margin), and Theorem 4B Z-channel wall.
  - figures/fig3_sos_certificates_audit.pdf / .png
      Exact spectral & diagonal-dominance margins of all 5 zero-custom-axiom Lean 4 SOS certificates
      (I_3322 40x40, M_A5 18x18, I_VB<=1/800 80x80, I_VB<=p01/20 41x41, I_VB<=p11/100 53x53).
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_DIR = os.path.join(REPO, "certs")
FIG_DIR = os.path.join(REPO, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel A: Normalized Bell violations (Quantum max = 100%, Classical = 0%) across 5 benchmarks
    labels = ["CHSH\n(2,2;2,2)", "$I_{3322}$\n(3,2;3,2)", "$M_{A_5}$ (5×5)\nNon-CHSH XOR", "Paley$_7$\n(7×7 XOR)", "$I_{\\mathrm{VB}}$\n(3,2;2,[3,2])"]
    # Fractional violation relative to Quantum max (Q - L):
    #   CHSH: Q-L=0.8284, CHSH-LP=0, PPT-cert=0
    #   I_3322: Q-L=0.25088, Las2(1+AB)=0.125 (49.8%), Lean PPT-cert=0.0
    #   M_A5: L=11, CHSH-LP=11.5 (23.4% of Q-L=2.135), Q=13.135, Lean PPT-cert=11.0 (0%)
    #   Paley7: L=17, Q=19.80, PPT-NPA(1+AB)=Las2=18.961 (69.9%)
    #   I_VB: L=0, Q=0.2532, VB14(d=3)=2.63e-4 (0.104%), Lean PPT ceil=1/800=1.25e-3 (0.494%)
    x = np.arange(len(labels))
    w = 0.26
    q_vals = [100.0, 100.0, 100.0, 100.0, 100.0]
    prev_vals = [0.0, 49.8, 23.4, 69.9, 100.0]  # CHSH-LP / level 1+AB relaxation
    our_vals = [0.0, 0.0, 0.0, 69.9, 0.494]     # Our exact Lean 4 PPT-NPA certificates

    ax1.bar(x - w, q_vals, width=w, color="#CBD5E1", edgecolor="#475569", linewidth=0.8, label="Quantum max ($\\mathcal{Q}$)")
    ax1.bar(x, prev_vals, width=w, color="#F59E0B", edgecolor="#92400E", linewidth=0.8, alpha=0.85, label="CHSH-LP / Level $1{+}AB$")
    ax1.bar(x + w, our_vals, width=w, color="#1D4ED8", edgecolor="#1E3A8A", linewidth=0.8, label="Our Lean 4 PPT-NPA cert")

    # Annotate exact zeros and tiny ceiling
    for idx, val in enumerate(our_vals):
        txt = "0" if val == 0.0 else (f"{val:.2f}%" if val < 2 else f"{val:.1f}%")
        ax1.text(x[idx] + w, val + 2.5, txt, ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#1E3A8A")
    ax1.annotate("CHSH sums\nfail: 11.5 > 11", xy=(2, 23.4), xytext=(1.65, 62),
                 arrowprops=dict(arrowstyle="->", color="#92400E", lw=1.0),
                 fontsize=7.8, color="#92400E", ha="center",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#FEF3C7", ec="#D97706", lw=0.7))
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=8.5)
    ax1.set_ylabel("Violation (% of Quantum Max $Q - L$)")
    ax1.set_ylim(0, 138)
    ax1.set_title("(a) Certified PPT Upper Bounds Across Bell Scenarios")
    ax1.legend(loc="upper center", ncol=3, frameon=True, framealpha=0.96, fontsize=7.6, columnspacing=0.9)
    ax1.grid(axis="y", linestyle=":", alpha=0.45)

    # Panel B: Log-scale zoom on Vertesi-Brunner (3,2; 2,[3,2]) hierarchy (5 orders of magnitude!)
    cats = ["Quantum\nMax ($\\mathcal{Q}$)", "2-Qubit\nHyperbola", "Our Lean 4\nPPT Ceiling\n($\\forall d \\leq \\infty$)", "Exact 80×80\nPPT-NPA", "VB14\n$3\\times 3$ PPT"]
    vals_log = [0.253196, 0.207107, 1.0/800.0, 1.2428e-3, 2.6314e-4]
    cols_log = ["#64748B", "#0EA5E9", "#1D4ED8", "#3B82F6", "#10B981"]
    y_pos = np.arange(len(cats))
    ax2.barh(y_pos, vals_log, color=cols_log, edgecolor="#1E293B", linewidth=0.8, height=0.58)
    ax2.set_xscale("log")
    ax2.set_xlim(1e-4, 1.2)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(cats, fontsize=8.5)
    ax2.invert_yaxis()
    ax2.set_xlabel("$I_{\\mathrm{VB}}$ Bell Violation (log scale)")
    ax2.set_title("(b) $(3,2; 2,[3,2])$ Universal Gap ($202\\times$ Below $\\mathcal{Q}$)")
    for yp, v in zip(y_pos, vals_log):
        lbl = f"{v:.4f}" if v >= 0.01 else f"{v:.2e}"
        ax2.text(v * 1.18, yp, lbl, va="center", ha="left", fontsize=8.3, fontweight="bold", color="#0F172A")
    ax2.grid(axis="x", linestyle=":", alpha=0.45)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIG_DIR, f"fig1_hierarchy_landscape.{ext}"), dpi=300, bbox_inches="tight")
    plt.close(fig)

def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))

    # Panel A: Universal One-Way No-DIQKD Phase Diagram in (p00/v, p01/v) plane!
    # Our Lean 4 Theorem 3B certifies p01/v >= 20 for ALL PPT states in ALL dimensions!
    # And our 2-qubit hyperbola attack kills BOTH A->B and B->A one-way DIQKD whenever p00/v >= 1.2 and p01/v >= 20!
    xs = np.linspace(1.01, 8.0, 400)
    # Hyperbola y/v = 1 + 2/(x/v - 1) for x = min(p00, 3v):
    x_eff = np.minimum(xs, 3.0)
    y_req = 1.0 + 2.0 / (x_eff - 1.0)
    # One-way A->B degraded needs p01/v >= x_eff; one-way B->A degraded needs p01/v >= y_req!
    ax1.fill_between([1.0, 8.0], 0, 20.0, color="#FEE2E2", alpha=0.65, label="Forbidden for ALL PPT states\n(Lean 4 Thm 3B: $p_{01} \\geq 20 v$)")
    ax1.fill_between(xs, np.maximum(20.0, y_req), 80.0, where=(xs >= 1.105), color="#DBEAFE", alpha=0.80,
                     label="Certified $K_{\\mathrm{DI}}^{A\\to B}=K_{\\mathrm{DI}}^{B\\to A}=0$\n(2-qubit hyperbola attack)")
    ax1.axhline(20.0, color="#DC2626", lw=2.0, ls="-")
    ax1.plot(xs, y_req, color="#1D4ED8", lw=2.0, ls="--", label="Hyperbola curve $y/v = 1 + \\frac{2}{x/v - 1}$")
    ax1.axvline(1.0, color="#0F172A", lw=1.4, ls=":")
    # Plot VB14 (p00/v = 4.22, p01/v = 439.5 -> clip arrow at top!) and PPT-NPA P_max (p00/v = 26.4, p01/v = 164)
    ax1.scatter([4.218], [72.0], color="#059669", s=65, zorder=5, marker="^", edgecolor="black", lw=0.8)
    ax1.annotate("VB14 $3\\times 3$ PPT\n($p_{00}/v = 4.22,\\; p_{01}/v = 439.5$)",
                 xy=(4.218, 72.0), xytext=(4.5, 53.0),
                 arrowprops=dict(arrowstyle="->", color="#059669", lw=1.2),
                 fontsize=8.0, fontweight="bold", color="#065F46",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#ECFDF5", ec="#059669", lw=0.7))
    ax1.annotate("Thm 4B: $p_{10}=0$\nZ-channel wall\n($K_{\\mathrm{ccq}}^{\\leftrightarrow}=0$)",
                 xy=(1.02, 42), xytext=(1.55, 36),
                 arrowprops=dict(arrowstyle="->", color="#475569", lw=1.0),
                 fontsize=7.6, color="#334155")
    ax1.set_xlim(0.85, 8.0)
    ax1.set_ylim(0, 78)
    ax1.set_xlabel("Diagonal Key Weight Ratio $p_{00} / I_{\\mathrm{VB}}$")
    ax1.set_ylabel("Error Weight Ratio $p_{01} / I_{\\mathrm{VB}}$")
    ax1.set_title("(a) Universal One-Way No-DIQKD Region ($\\forall d \\in [2,\\infty]$)")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.6)
    ax1.grid(True, linestyle=":", alpha=0.4)

    # Panel B: Two-Way Zero Intrinsic Information Margins on VB14 (Log scale!)
    # Compare:
    #   1) 2-qubit hyperbola (I_VB, P_{x,1}) protocol: 98.2x margin
    #   2) Full 15-dim statistics |psi_4> attack (q_min = I_VB(VB14)/I_VB(|psi_4>) ≈ 1/503): y=1 58.4x, y=0 73.0x
    #      (exact rational q = 1/500 gives y=1 57.7x, y=0 72.2x)
    #   3) Exact eigenstate |psi_4> attack (q = lambda_4 = 27/6884, Lean 4 Thm 3D): y=1 15.0x, y=0 18.8x
    bars_lbl = [
        "Hyperbola $(I_{\\mathrm{VB}}, P_{x,1})$\n$y=1$ binary",
        "Full-stats $|\\psi_4\\rangle$ ($q_{\\min}\\approx\\frac{1}{503}$)\n$y=1$ binary",
        "Full-stats $|\\psi_4\\rangle$ ($q_{\\min}\\approx\\frac{1}{503}$)\n$y=0$ ternary",
        "Lean 4 Thm 3D ($q=\\lambda_4$)\n$y=1$ binary",
        "Lean 4 Thm 3D ($q=\\lambda_4$)\n$y=0$ ternary",
    ]
    margins = [98.2, 58.4, 73.0, 15.0, 18.8]
    cols_b = ["#0EA5E9", "#3B82F6", "#6366F1", "#1D4ED8", "#4338CA"]
    yp = np.arange(len(bars_lbl))
    ax2.barh(yp, margins, color=cols_b, edgecolor="#1E293B", lw=0.8, height=0.58)
    ax2.axvline(1.0, color="#DC2626", lw=1.8, ls="--", label="Zero two-way key threshold ($1\\times$)")
    ax2.set_xscale("log")
    ax2.set_xlim(0.6, 300.0)
    ax2.set_yticks(yp)
    ax2.set_yticklabels(bars_lbl, fontsize=8.0)
    ax2.invert_yaxis()
    ax2.set_xlabel("Two-Way Zero-Intrinsic-Info Safety Factor (log scale)")
    ax2.set_title("(b) Exact Two-Way $I(A_x : B_y \\downarrow E) = 0$ Margins on VB14")
    for y_i, m in zip(yp, margins):
        ax2.text(m * 1.15, y_i, f"{m:.1f}×", va="center", ha="left", fontsize=8.5, fontweight="bold", color="#0F172A")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=8.0)
    ax2.grid(axis="x", linestyle=":", alpha=0.45)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIG_DIR, f"fig2_vb14_hyperbola_phase.{ext}"), dpi=300, bbox_inches="tight")
    plt.close(fig)

def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))

    specs = [
        ("$I_{3322} \\leq 0$\n(40×40)", "i3322_exact_int_cert.npz", "#1D4ED8"),
        ("$M_{A_5} \\leq 11$\n(18×18)", "ma5_exact_int_cert.npz", "#059669"),
        ("$I_{\\mathrm{VB}} \\leq \\frac{1}{800}$\n(80×80)", "vb14_ceil_cert.npz", "#7C3AED"),
        ("$I_{\\mathrm{VB}} \\leq \\frac{p_{01}}{20}$\n(41×41)", "vb14_p01_cert.npz", "#D97706"),
        ("$I_{\\mathrm{VB}} \\leq \\frac{p_{11}}{100}$\n(53×53)", "vb14_p11_cert.npz", "#DC2626"),
    ]
    # Panel A: Normalized sorted eigenvalue spectra of M_int / denom for all 5 Lean 4 SOS certificates!
    for lbl, fname, col in specs:
        d = np.load(os.path.join(CERT_DIR, fname))
        M = d["M_int"].astype(float) / float(d["denom"])
        if "target_scale" in d:
            M = M / float(d["target_scale"])
        eigs = np.sort(np.linalg.eigvalsh(M))[::-1]
        t = np.linspace(0.0, 1.0, len(eigs))
        ax1.plot(t, eigs, lw=2.0, color=col, label=lbl.replace("\n", " "))
    ax1.set_yscale("log")
    ax1.set_xlabel("Normalized Eigenvalue Rank $k / d$")
    ax1.set_ylabel("Eigenvalue $\\lambda_k(M_{\\mathrm{int}} / (D \\cdot \\text{scale}))$")
    ax1.set_title("(a) Strictly Positive Spectra of All 5 Certified Dual Matrices")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=7.8)
    ax1.grid(True, linestyle=":", alpha=0.45)

    # Panel B: Exact integer diagonal-dominance margins (min_i (R_ii - sum_{j!=i} |R_ij|))!
    names_b = [s[0] for s in specs]
    cols_b = [s[2] for s in specs]
    margins_dd = []
    s_labels = []
    for _, fname, _ in specs:
        dc = np.load(os.path.join(CERT_DIR, fname.replace(".npz", "_cholesky.npz")))
        margins_dd.append(int(dc["min_margin"]))
        s_labels.append(f"$S=2^{{{int(dc['S_shift'])}}}$")
    x = np.arange(len(names_b))
    ax2.bar(x, margins_dd, color=cols_b, edgecolor="#1E293B", lw=0.8, width=0.55)
    ax2.set_yscale("log")
    ax2.set_ylim(1e3, 8e7)
    ax2.set_xticks(x)
    ax2.set_xticklabels(names_b, fontsize=8.0)
    ax2.set_ylabel("Minimum Integer Gershgorin Margin (log)")
    ax2.set_title("(b) Exact Integer Cholesky + DD Margins (Lean 4 Kernel)")
    for xi, m, sl in zip(x, margins_dd, s_labels):
        ax2.text(xi, m * 1.25, f"{m:,}\n({sl})", ha="center", va="bottom", fontsize=7.5, fontweight="bold")
    ax2.grid(axis="y", linestyle=":", alpha=0.45)

    plt.tight_layout(w_pad=2.0)
    for ext in ("pdf", "png"):
        fig.savefig(os.path.join(FIG_DIR, f"fig3_sos_certificates_audit.{ext}"), dpi=300, bbox_inches="tight")
    plt.close(fig)

if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 publication figures (PDF + PNG) in", FIG_DIR)
