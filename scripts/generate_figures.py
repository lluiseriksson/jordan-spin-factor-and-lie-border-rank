#!/usr/bin/env python3
r"""
Generate 3 publication-grade 300-DPI figures for Paper 122:
  fig1_spin_factor_rank_vs_border_rank.png — Exact J_D separation: R_Q(J_D) = 2D - 2 vs underline_R(J_D) = D + 1 (ratio -> 2)
  fig2_sym_n_strassen_ceiling_and_koszul.png — Sym_n diagonal-slice Strassen ceiling vs identity-slice ad_K & Sym_3 Koszul breakthrough
  fig3_lie_koszul_staircase_and_symmetrization.png — Multi-degree Koszul escalation on sl_3, so_5, so_4, so_3 & n=3 algebra comparison

Author: Lluis Eriksson
Standard: AIRR-FOUNDER-1.0 (CC-BY-4.0)
"""

from __future__ import annotations

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parents[1] / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.6,
    "axes.labelsize": 10,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 3.85))

    Ds = np.arange(3, 13)
    r_exact = 2 * Ds - 2
    r_border = Ds + 1

    # Panel (a): Exact rank vs exact border rank
    ax1.fill_between(Ds, r_border, r_exact, color="#f8d7da", alpha=0.55, label=r"Exact gap $R - \underline{R} = D - 3$")
    ax1.plot(Ds, r_exact, marker="s", ms=6, lw=2.2, color="#b02a37", label=r"Exact rank $R_{\mathbb{Q}}(J_D) = 2D - 2$")
    ax1.plot(Ds, r_border, marker="o", ms=6, lw=2.2, color="#0d6efd", label=r"Border rank $\underline{R}_{\mathbb{C}}(J_D) = D + 1$")

    pill = dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.88)
    ax1.annotate(r"Tight at $D=3$" + "\n" + r"($J_3 \cong \mathrm{Sym}_2$: $4=4$)",
                 xy=(3, 4), xytext=(3.8, 12.0), fontsize=7.9, color="#212529", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#212529", lw=0.85, shrinkB=5))
    ax1.annotate(r"$D=10$: $18$ vs $11$" + "\n" + r"(gap $= 7$)",
                 xy=(10, 18), xytext=(6.2, 20.4), fontsize=7.9, color="#842029", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#842029", lw=0.85, shrinkB=5))

    ax1.set_xlim(2.6, 12.4)
    ax1.set_ylim(2, 24.5)
    ax1.set_xticks(Ds)
    ax1.set_xlabel(r"Spin-factor dimension $D$")
    ax1.set_ylabel(r"Multiplicative complexity")
    ax1.set_title(r"(a) Exact Rank vs. Border Rank on $J_D$")
    ax1.legend(loc="lower right", framealpha=0.95)
    ax1.grid(True, linestyle=":", alpha=0.35)

    # Panel (b): Ratio R(J_D) / underline_R(J_D) -> 2
    D_ext = np.arange(3, 25)
    ratios = (2 * D_ext - 2) / (D_ext + 1)
    ax2.plot(D_ext, ratios, marker="o", ms=4.5, lw=2.0, color="#6f42c1",
             label=r"$R_{\mathbb{Q}}(J_D)/\underline{R}_{\mathbb{C}}(J_D) = 2 - \frac{4}{D+1}$")
    ax2.axhline(2.0, color="#198754", ls="--", lw=1.6, label=r"Asymptotic barrier $= 2$")
    ax2.axhline(1.0, color="#adb5bd", ls=":", lw=1.2)

    ax2.annotate(r"$D=3$: ratio $= 1.00$", xy=(3, 1.0), xytext=(5.5, 1.07),
                 fontsize=7.9, color="#495057", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#495057", lw=0.8, shrinkB=4))
    ax2.annotate(r"$D=19$: ratio $= 1.80$", xy=(19, 1.80), xytext=(12.2, 1.56),
                 fontsize=7.9, color="#5a189a", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#5a189a", lw=0.8, shrinkB=4))

    ax2.set_xlim(2.5, 24.5)
    ax2.set_ylim(0.92, 2.12)
    ax2.set_xlabel(r"Spin-factor dimension $D$")
    ax2.set_ylabel(r"Rank / border-rank ratio")
    ax2.set_title(r"(b) Factor-$2$ Asymptotic Separation Ratio")
    ax2.legend(loc="lower right", framealpha=0.95)
    ax2.grid(True, linestyle=":", alpha=0.35)

    fig.tight_layout()
    fig.savefig(OUT / "fig1_spin_factor_rank_vs_border_rank.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 3.85))

    ns = np.array([2, 3, 4, 5, 6, 7])
    dims = ns * (ns + 1) // 2
    rk_id = dims - (ns + 1) // 2
    rk_diag = np.where(dims % 2 == 1, dims - 1, dims - 2)
    lb_id = dims + (rk_id + 1) // 2
    lb_diag = dims + rk_diag // 2

    # Panel (a): Commutator rank: broken-symmetry diagonal slice vs identity slice ad_K
    x = np.arange(len(ns))
    w = 0.34
    ax1.bar(x - w / 2, rk_id, width=w, color="#74c0fc", edgecolor="#1864ab", label=r"Identity slice $A=I_n$: $d - \lceil n/2 \rceil$")
    ax1.bar(x + w / 2, rk_diag, width=w, color="#f06595", edgecolor="#a61e4d", label=r"Diagonal slice $A=\mathrm{diag}(1..n)$ (max even)")

    for i in range(len(ns)):
        ax1.text(x[i] - w / 2, rk_id[i] + 0.55, str(int(rk_id[i])), ha="center", va="bottom", fontsize=7.8, color="#1864ab")
        ax1.text(x[i] + w / 2, rk_diag[i] + 0.55, str(int(rk_diag[i])), ha="center", va="bottom", fontsize=7.8, color="#a61e4d", fontweight="bold")

    ax1.set_xticks(x)
    ax1.set_xticklabels([f"$n={n}$\n($d={d}$)" for n, d in zip(ns, dims)])
    ax1.set_ylim(0, 30.5)
    ax1.set_ylabel(r"Strassen commutator rank")
    ax1.set_title(r"(a) $\mathrm{Sym}_n$ Commutator Rank Attainment")
    ax1.legend(loc="upper left", framealpha=0.95)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.35)

    # Panel (b): Border-rank lower bounds on Sym_n + Sym_3 Koszul p=2 breakthrough
    ax2.plot(ns, dims, color="#6c757d", ls=":", lw=1.4, marker="^", ms=5, label=r"Trivial flattening $\dim(\mathrm{Sym}_n) = d$")
    ax2.plot(ns, lb_id, color="#0d6efd", ls="--", lw=1.9, marker="o", ms=5.5, label=r"Strassen ($A=I_n$)")
    ax2.plot(ns, lb_diag, color="#d6336c", ls="-", lw=2.2, marker="s", ms=6, label=r"Strassen ceiling ($A=\mathrm{diag}$)")
    ax2.scatter([3], [9], s=95, marker="*", color="#198754", edgecolor="black", lw=0.6, zorder=10,
                label=r"Koszul $p=2$ at $\mathrm{Sym}_3$ ($\geq 9 > 8$)")

    pill = dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.88)
    ax2.annotate(r"Koszul $p=2$: $84/10 \Rightarrow \underline{R} \geq 9$" + "\n" + r"(breaks Strassen ceiling $8$!)",
                 xy=(3, 9), xytext=(3.15, 22.0), fontsize=7.8, color="#146c43", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#146c43", lw=0.9, shrinkB=5), zorder=11)

    ax2.set_xticks(ns)
    ax2.set_xticklabels([f"$n={n}$" for n in ns])
    ax2.set_ylim(0, 45)
    ax2.set_xlabel(r"Matrix size $n$ in $\mathrm{Sym}_n$")
    ax2.set_ylabel(r"Certified border-rank lower bound")
    ax2.set_title(r"(b) Strassen Ceiling vs. Koszul Breakthrough")
    ax2.legend(loc="upper left", framealpha=0.95, fontsize=7.8)
    ax2.grid(True, linestyle=":", alpha=0.35)

    fig.tight_layout()
    fig.savefig(OUT / "fig2_sym_n_strassen_ceiling_and_koszul.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.4, 3.85))

    # Panel (a): Multi-degree Koszul staircase on Lie algebras (Strassen blind!)
    p_sl3 = [1, 2, 3]
    lb_sl3 = [10, 11, 13]
    p_so5 = [1, 2]
    lb_so5 = [12, 13]
    p_so4 = [1, 2]
    lb_so4 = [8, 8]
    p_so3 = [1]
    lb_so3 = [5]

    ax1.plot(p_sl3, lb_sl3, marker="o", ms=7, lw=2.3, color="#b02a37", label=r"$\mathfrak{sl}_3$ ($d=8$): $10 \to 11 \to 13$")
    ax1.plot(p_so5, lb_so5, marker="s", ms=6.5, lw=2.1, ls="--", color="#0d6efd", label=r"$\mathfrak{so}_5$ ($d=10$): $12 \to 13$")
    ax1.plot(p_so4, lb_so4, marker="^", ms=6.5, lw=1.9, ls="-.", color="#6f42c1", label=r"$\mathfrak{so}_4$ ($d=6$): $8 \to 8$")
    ax1.scatter(p_so3, lb_so3, marker="D", s=55, color="#198754", zorder=7, label=r"$\mathfrak{so}_3$ ($d=3$): $5$ (tight!)")

    pill = dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="none", alpha=0.86)
    ax1.annotate(r"$440/35 \Rightarrow \geq 13$", xy=(3, 13), xytext=(2.25, 14.1),
                 fontsize=7.9, color="#842029", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#842029", lw=0.85, shrinkB=5))
    ax1.annotate(r"$449/36 \Rightarrow \geq 13$", xy=(2, 13), xytext=(1.22, 14.1),
                 fontsize=7.9, color="#084298", bbox=pill,
                 arrowprops=dict(arrowstyle="->", color="#084298", lw=0.85, shrinkB=5))

    ax1.set_xticks([1, 2, 3])
    ax1.set_xticklabels([r"$p=1$", r"$p=2$", r"$p=3$"])
    ax1.set_xlim(0.75, 3.25)
    ax1.set_ylim(3.5, 15.6)
    ax1.set_xlabel(r"Koszul flattening degree $p$")
    ax1.set_ylabel(r"Certified border-rank lower bound")
    ax1.set_title(r"(a) Multi-Degree Koszul Escalation on Lie Algebras")
    ax1.legend(loc="lower right", framealpha=0.95, fontsize=7.8)
    ax1.grid(True, linestyle=":", alpha=0.35)

    # Panel (b): Symmetrization complexity landscape at n = 3 (M_3, sl_3, Sym_3, so_3)
    algs = [r"$\mathfrak{so}_3$" + "\n($d=3$)", r"$\mathrm{Sym}_3$" + "\n($d=6$)", r"$\mathfrak{sl}_3$" + "\n($d=8$)", r"$M_3$" + "\n($d=9$)"]
    lbs = [5, 9, 13, 15]
    ubs = [5, 14, 25, 23]
    x = np.arange(len(algs))
    w = 0.34
    ax2.bar(x - w / 2, lbs, width=w, color="#4dabf7", edgecolor="#1864ab", label=r"Koszul border-rank LB $\underline{R}$")
    ax2.bar(x + w / 2, ubs, width=w, color="#ffa8a8", edgecolor="#c92a2a", label=r"Explicit rational rank UB $R_{\mathbb{Q}}$")

    for i in range(len(algs)):
        ax2.text(x[i] - w / 2, lbs[i] + 0.55, str(lbs[i]), ha="center", va="bottom", fontsize=8.1, color="#1864ab", fontweight="bold")
        ax2.text(x[i] + w / 2, ubs[i] + 0.55, str(ubs[i]), ha="center", va="bottom", fontsize=8.1, color="#a61e4d", fontweight="bold")

    ax2.set_xticks(x)
    ax2.set_xticklabels(algs)
    ax2.set_ylim(0, 29.0)
    ax2.set_ylabel(r"Bilinear rank / border rank")
    ax2.set_title(r"(b) $3\times 3$ Matrix Algebra Landscape")
    ax2.legend(loc="upper left", framealpha=0.95, fontsize=8.0)
    ax2.grid(True, axis="y", linestyle=":", alpha=0.35)

    fig.tight_layout()
    fig.savefig(OUT / "fig3_lie_koszul_staircase_and_symmetrization.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED 3 PUBLICATION FIGURES FOR PAPER 122 AT 300 DPI IN", OUT)
