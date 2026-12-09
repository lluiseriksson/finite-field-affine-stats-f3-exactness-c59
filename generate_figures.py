#!/usr/bin/env python3
"""
Generate publication-quality 3-panel figure `fig_c59_frontier.pdf` and `.png`
(300 DPI, Computer Modern typography) for the All-Dimension F_3 Exactness &
Coupled Line-Partition Duality manuscript.
"""

import json
import pathlib
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 9.2,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.0,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "legend.fontsize": 7.3,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    certs = json.loads((pathlib.Path(__file__).resolve().parent / "c59_certs.json").read_text(encoding="utf-8"))

    fig, axes = plt.subplots(1, 3, figsize=(13.9, 4.45), dpi=300)
    plt.subplots_adjust(left=0.068, right=0.988, top=0.86, bottom=0.16, wspace=0.31)

    # ------------------------------------------------------------------
    # Panel (a): Gap closure across all remaining F_3 & F_4 regimes
    # ------------------------------------------------------------------
    ax = axes[0]
    labels = [
        r"$(3, 2)$", r"$(3, 3)$", r"$(3, 4)$", r"$(3, 5)$", r"$(3, d \geq 6)$",
        r"$(4, 2)$", r"$(4, 3)$", r"$(4, d \geq 4)$",
    ]

    def euler_c(q: int, d: int) -> Fraction:
        p = Fraction(1)
        for j in range(1, d + 1):
            p *= Fraction(q**j - 1, q**j)
        return p

    c_targets = [
        euler_c(3, 2), euler_c(3, 3), euler_c(3, 4), euler_c(3, 5), Fraction(560126, 1000000),
        euler_c(4, 2), euler_c(4, 3), euler_c(4, 4),
    ]
    ceils = [Fraction(2, 3)] * 5 + [Fraction(3, 4)] * 3
    # Prior drops from ARR-2026-205YJZQ4C29RNABR (F_5 exactness paper):
    # (3,2): 11/160, (3,>=3): 7/120, (4,2): 89/2560, (4,>=3): 31/800
    drop_prev = [
        Fraction(11, 160), Fraction(7, 120), Fraction(7, 120), Fraction(7, 120), Fraction(7, 120),
        Fraction(89, 2560), Fraction(31, 800), Fraction(31, 800),
    ]
    drop_new = [
        Fraction(3, 40), Fraction(97, 1000), Fraction(207, 2000), Fraction(529, 5000), Fraction(2131, 20000),
        Fraction(79, 2000), Fraction(23, 500), Fraction(19, 400),
    ]

    closed_prev = [float(100 * dp / (cl - c0)) for dp, cl, c0 in zip(drop_prev, ceils, c_targets)]
    closed_new_raw = [float(100 * dn / (cl - c0)) for dn, cl, c0 in zip(drop_new, ceils, c_targets)]
    closed_new = [min(100.0, v) for v in closed_new_raw]

    y = np.arange(len(labels))
    h = 0.36
    ax.barh(y - h / 2, closed_prev, height=h, color="#9ab8d4", edgecolor="#3a5d80", linewidth=0.65, label="Prior bound")
    bar_colors = ["#137a52"] * 5 + ["#124e82"] * 3
    bar_edges = ["#083d28"] * 5 + ["#082845"] * 3
    bars = ax.barh(y + h / 2, closed_new, height=h, color=bar_colors, edgecolor=bar_edges, linewidth=0.75, label="This work")
    # Proxy legend entries for Exact F3 vs Sharpened F4
    from matplotlib.patches import Patch
    handles = [
        Patch(facecolor="#9ab8d4", edgecolor="#3a5d80", label="Prior bound"),
        Patch(facecolor="#137a52", edgecolor="#083d28", label=r"This work ($\mathbb{F}_3$ EXACT)"),
        Patch(facecolor="#124e82", edgecolor="#082845", label=r"This work ($\mathbb{F}_4$ new record)"),
    ]

    ax.axvline(100.0, color="#8a1c14", linestyle=":", linewidth=1.15)
    for i, (vp, vn) in enumerate(zip(closed_prev, closed_new)):
        ax.text(vp + 1.2, y[i] - h / 2, f"{vp:.1f}%", va="center", ha="left", fontsize=6.7, color="#3a5d80")
        lbl = "100% (EXACT)" if i < 5 else f"{vn:.1f}%"
        col = "#083d28" if i < 5 else "#082845"
        ax.text(vn + 1.2, y[i] + h / 2, lbl, va="center", ha="left", fontsize=6.8, fontweight="bold", color=col)

    ax.set_yticks(y)
    ax.set_yticklabels(labels)
    ax.invert_yaxis()
    ax.set_xlim(0, 166)
    ax.set_xlabel(r"Gap Closed Toward $c_q(d_0, 0)$ (%)")
    ax.set_title(r"(a) Complete $\mathbb{F}_3$ Exactness & $\mathbb{F}_4$ Closure")
    ax.legend(handles=handles, loc="lower right", frameon=True, framealpha=0.96, edgecolor="#cccccc", fontsize=6.4)
    ax.grid(axis="x", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (b): Normalized drops q^2 * drop & universal floors
    # ------------------------------------------------------------------
    ax = axes[1]
    qs = [3, 4, 5, 7, 8, 9]
    x_pos = np.arange(len(qs))

    def exact_q2(q: int, d: int) -> float:
        return float(q * q * (Fraction(q - 1, q) - euler_c(q, d)))

    q2_d2 = [exact_q2(3, 2), float(Fraction(79, 125)), exact_q2(5, 2), exact_q2(7, 2), exact_q2(8, 2), exact_q2(9, 2)]
    q2_d3 = [exact_q2(3, 3), float(Fraction(92, 125)), exact_q2(5, 3), exact_q2(7, 3), exact_q2(8, 3), exact_q2(9, 3)]
    q2_d4 = [exact_q2(3, 4), float(Fraction(19, 25)), exact_q2(5, 4), exact_q2(7, 4), exact_q2(8, 4), exact_q2(9, 4)]

    w = 0.26
    ax.bar(x_pos - w, q2_d2, width=w, color="#d97724", edgecolor="#7c3d0a", linewidth=0.65, label=r"$d = 2$")
    ax.bar(x_pos, q2_d3, width=w, color="#198276", edgecolor="#0c463f", linewidth=0.65, label=r"$d = 3$")
    ax.bar(x_pos + w, q2_d4, width=w, color="#245896", edgecolor="#102c4d", linewidth=0.65, label=r"$d \geq 4$")

    ax.axhline(79 / 125, color="#b84a14", linestyle="--", linewidth=1.15, label=r"Univ. $d \geq 2$: $79/125 = 0.632 > 5/8$")
    ax.axhline(92 / 125, color="#0c5e54", linestyle="-.", linewidth=1.15, label=r"Univ. $d \geq 3$: $92/125 = 0.736$")
    ax.axhline(19 / 25, color="#1d3f7a", linestyle=":", linewidth=1.25, label=r"Univ. $d \geq 4$: $19/25 = 0.760 > 3/4$")
    ax.axhline(21 / 40, color="#888888", linestyle=(0, (2, 2)), linewidth=0.95, label=r"Prior Univ. $d \geq 2$: $21/40 = 0.525$")

    lbl_box = dict(facecolor="white", alpha=0.80, edgecolor="none", pad=0.3)
    for i in range(len(qs)):
        ax.text(x_pos[i] - w, q2_d2[i] + 0.02, f"{q2_d2[i]:.3f}", ha="center", va="bottom", fontsize=5.8, rotation=90, bbox=lbl_box)
        ax.text(x_pos[i] + w, q2_d4[i] + 0.02, f"{q2_d4[i]:.3f}", ha="center", va="bottom", fontsize=5.8, rotation=90, bbox=lbl_box)

    ax.set_xticks(x_pos)
    ax.set_xticklabels([f"{q}*" if q != 4 else "4" for q in qs])
    ax.set_xlabel("Field Size $q$  (* = exact for all $d \\geq 2$)")
    ax.set_ylabel(r"Normalized Drop $q^2(\frac{q-1}{q} - \lambda_q^*(d,1))$")
    ax.set_ylim(0, 1.85)
    ax.set_title("(b) Universal Normalized Drop Floors")
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=5.85, columnspacing=0.6)
    ax.grid(axis="y", linestyle=":", alpha=0.45)

    # ------------------------------------------------------------------
    # Panel (c): Coupled (a, L_in, L_tr) Farkas L_max^{ind} vs Combinatorial L_max^{ub}
    # ------------------------------------------------------------------
    ax = axes[2]
    lmax3 = certs["3_6p"]["Lmax_ind"]
    ks = np.arange(3, 19)

    def l_max_ub(q: int, k: int) -> int:
        if k < q:
            return 0
        if k <= 2 * q - 2:
            return 1
        best = (k * (k - 1)) // (q * (q - 1))
        mseq = 0
        for L in range(1, q + 2):
            if sum(max(0, q - j) for j in range(L)) <= k:
                mseq = L
        if mseq <= q:
            best = min(best, mseq)
        return min(best, (k * ((k - 1) // (q - 1))) // q)

    lub3 = [l_max_ub(3, int(k)) for k in ks]
    lind3 = [lmax3[int(k)] for k in ks]

    ax.plot(ks, lub3, "o--", color="#8c9eb2", markersize=4.0, linewidth=1.25, label=r"Uncoupled bound $L_{\max}^{\mathrm{ub}}(3, k)$")
    ax.plot(ks, lind3, "s-", color="#b82419", markersize=4.5, linewidth=1.65, label=r"Farkas inductive $L_{\max}^{\mathrm{ind}}(3, k)$")
    ax.fill_between(ks, lind3, lub3, color="#f5b7b1", alpha=0.45, label=r"Farkas-excluded $(k, L)$ region")

    # Annotate key Farkas cliffs and extremal p1=0 points
    ax.annotate(r"$p_1(8,8)=0$", xy=(8, 8), xytext=(4.3, 16), fontsize=7.2, color="#083d28", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#083d28", lw=0.8))
    ax.annotate(r"$p_1(9,12)=0$" + "\n" + r"($\mathrm{AG}(2,3)$)", xy=(9, 12), xytext=(4.0, 29), fontsize=7.0, color="#083d28", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#083d28", lw=0.8))
    ax.annotate(r"$L_{\max}^{\mathrm{ind}}(3,11)=13$" + "\n" + r"(vs. $18$ uncoupled)", xy=(11, 13), xytext=(11.8, 4.5), fontsize=7.0, color="#8a1c14", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#8a1c14", lw=0.8))

    ax.set_xlabel(r"Subset Size $k$ in $\mathrm{AG}(d+1, 3)$ ($d \geq 6$)")
    ax.set_ylabel(r"Max Full $3$-Lines $L_{\mathrm{full}}(S)$")
    ax.set_xlim(2.6, 18.4)
    ax.set_ylim(0, 54)
    ax.set_xticks(range(3, 19, 3))
    ax.set_title(r"(c) Farkas $L_{\max}^{\mathrm{ind}}$ & Extremal $p_1=0$ Collapse")
    ax.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.7)
    ax.grid(True, linestyle=":", alpha=0.45)

    out_dir = pathlib.Path(__file__).resolve().parent
    fig.savefig(out_dir / "fig_c59_frontier.pdf")
    fig.savefig(out_dir / "fig_c59_frontier.png", dpi=300)
    print("Saved fig_c59_frontier.pdf and fig_c59_frontier.png cleanly.")


if __name__ == "__main__":
    main()
