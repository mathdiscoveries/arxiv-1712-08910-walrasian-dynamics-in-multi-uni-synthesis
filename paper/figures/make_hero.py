"""Generate the 3.5:1 hero graphic for All-or-Nothing Walrasian dynamics."""

import pathlib
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


def replay_prices_d3():
    """Return exact price sequence for d=3, b=n_2=n_3=1 (n=8, M=15, t=(16,19,25))."""
    weights = [1, 1, 1, 3, 3, 9, 9, 26]
    # indices: 0,1 perm; 2 mobile; (3,4) tier2 L,R; (5,6) tier3 L,R; 7 extra
    active = [True, True, True, False, True, False, True, True]
    prices = [sum(w for w, on in zip(weights, active) if on)]

    def set_act(i, val):
        active[i] = val
        prices.append(sum(w for w, on in zip(weights, active) if on))

    # Init deactivation: rights (4, 6), mobile (2), extra (7)
    for i in (4, 6, 2, 7):
        set_act(i, False)
    # Init activation: lefts (3, 5), mobile (2)
    for i in (3, 5, 2):
        set_act(i, True)

    def order2():
        # tier 2 pair (3, 4)
        set_act(4, True)
        set_act(2, False)
        set_act(3, False)
        set_act(2, True)

    # order 3: order 2, then tier 3 pair (5, 6), then order 2
    order2()
    set_act(6, True)
    for i in (2, 4, 5):
        set_act(i, False)
    for i in (2, 3):
        set_act(i, True)
    order2()
    return prices


def main():
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'font.size': 9.2,
        'axes.titlesize': 10.2,
        'axes.labelsize': 9.2,
        'axes.edgecolor': '#334155',
        'axes.linewidth': 0.9,
    })

    fig, axes = plt.subplots(
        1, 3, figsize=(14.0, 4.0), dpi=300,
        gridspec_kw={'width_ratios': [1.22, 1.04, 1.24], 'wspace': 0.27},
    )

    navy = '#1e3a5f'
    teal = '#0f766e'
    amber = '#b45309'
    crimson = '#b91c1c'

    # Panel A: Worked example price trajectory (d=3, b=n2=n3=1, n=8)
    ax = axes[0]
    prices = replay_prices_d3()
    xs = np.arange(len(prices))
    ax.plot(xs, prices, '-o', color=navy, markersize=3.4, linewidth=1.6, zorder=4)

    for tv, col, lbl, ypos in [
        (16, teal, r'$t_1=16$ ($D=4$)', 15.2),
        (19, amber, r'$t_2=19$ ($D=2$)', 19.6),
        (25, crimson, r'$t_3=25$ ($D=1$)', 26.5),
    ]:
        ax.axhline(tv, color=col, linestyle='--', linewidth=1.0, alpha=0.85, zorder=2)
        ax.text(len(prices) - 0.3, ypos, lbl, ha='left', va='center',
                fontsize=7.2, color=col, fontweight='bold',
                bbox=dict(boxstyle='round,pad=0.12', facecolor='white', edgecolor='none', alpha=0.85))

    ax.annotate('Init drop\n(41 → 2)', xy=(4, 2), xytext=(6.2, 4.5),
                fontsize=7.5, color='#334155',
                arrowprops=dict(arrowstyle='->', color='#334155', lw=0.8))
    ax.annotate('Peak 24\n(tier 3)', xy=(12, 24), xytext=(14.0, 31.8),
                fontsize=7.5, color=navy, fontweight='bold',
                arrowprops=dict(arrowstyle='->', color=navy, lw=0.8))

    ax.set_title(r'(A) Saturating Path ($d=3,\; n=8,\; C=27$)', fontweight='bold', pad=7)
    ax.set_xlabel('Strict-improvement move index')
    ax.set_ylabel('Minimum envy-free price $p$')
    ax.set_xlim(-0.5, len(prices) + 7.2)
    ax.set_ylim(-1, 44)
    ax.grid(True, linestyle=':', alpha=0.35)

    # Panel B: Asymptotic bounds for 1 + F(n, d) vs n
    ax = axes[1]
    ns = np.array([8, 12, 16, 24, 32, 48, 64])
    palette = [(2, navy, 'o'), (3, teal, '^'), (4, amber, 's')]
    for dv, col, mk in palette:
        ub = (1.0 + ns / dv) ** dv
        lb = np.array([(1 + (n // (4 * min(dv, n // 4)))) ** min(dv, n // 4) for n in ns], dtype=float)
        ax.plot(ns, ub, '--', color=col, linewidth=1.2, alpha=0.75)
        ax.plot(ns, lb, f'-{mk}', color=col, markersize=3.8, linewidth=1.5,
                label=f'$d={dv}$: lower / $(1+n/d)^d$')

    ax.set_xscale('log')
    ax.set_yscale('log')
    ax.set_xticks([8, 16, 32, 64])
    ax.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    ax.set_title(r'(B) Scaling of $1 + F(n, d) = \Theta_d(n^d)$', fontweight='bold', pad=7)
    ax.set_xlabel('Number of buyers $n$ (log scale)')
    ax.set_ylabel(r'$1 + F(n, d)$ (log scale)')
    ax.grid(True, which='both', linestyle=':', alpha=0.35)
    ax.legend(loc='upper left', fontsize=7.3, frameon=True, facecolor='white', framealpha=0.9)

    # Panel C: Pure-kernel proof architecture (8/8 Lean 4)
    ax = axes[2]
    ax.axis('off')
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.set_title('(C) Pure-Kernel Proof Engine (8/8 Lean 4)', fontweight='bold', pad=7)

    boxes = [
        (5.0, 8.65, 9.3, 1.55, '#e0f2fe', navy,
         'Thm 1: Entry / Exit & Best-Response Dichotomy',
         r'All winning bids share price $w$; $l \leq z \leq w \leq h$, $l<h$'),
        (5.0, 6.25, 9.3, 1.55, '#eff6ff', navy,
         'Thm 2 & Cor 3: Telescoping Crossing Recurrence',
         r'$U(a) \leq \sum_{t_j>a} n_j(1+U(t_j)) \Rightarrow U(a) \leq P(a)-1,\; C \leq P-1$'),
        (5.0, 3.85, 9.3, 1.55, '#fef3c7', amber,
         'Thms 4–5: 3-Level Bid Encoding & Convergence',
         r'$\leq P(v_i)$ runs/dir/buyer $\Rightarrow$ length $\leq 2K(P-1)$ $\Rightarrow$ Pure Nash'),
        (5.0, 1.45, 9.3, 1.55, '#ecfdf5', teal,
         'Thms 6, 8 & Cor 7: Mixed-Radix Tightness & Order',
         r'Two-bid tie-free saturation + $F(n,d)=\Theta_d(n^d)$, $\log(1+F)=\Theta(d\log(1+n/d))$'),
    ]
    for cx, cy, bw, bh, fc, ec, head, sub in boxes:
        rect = plt.Rectangle((cx - bw / 2, cy - bh / 2), bw, bh,
                             facecolor=fc, edgecolor=ec, linewidth=1.2, zorder=2)
        ax.add_patch(rect)
        ax.text(cx, cy + bh * 0.21, head, ha='center', va='center',
                fontsize=7.6, fontweight='bold', color=ec, zorder=3)
        ax.text(cx, cy - bh * 0.20, sub, ha='center', va='center',
                fontsize=7.1, color='#1e293b', zorder=3)

    arrow_kw = dict(arrowstyle='->', color='#334155', lw=1.2, mutation_scale=11)
    for y_from, y_to in [(7.85, 7.05), (5.45, 4.65), (3.05, 2.25)]:
        ax.annotate('', xy=(5.0, y_to), xytext=(5.0, y_from), arrowprops=arrow_kw)

    fig.subplots_adjust(left=0.055, right=0.985, top=0.88, bottom=0.15)
    out_path = pathlib.Path(__file__).resolve().parent / 'hero_graphic.png'
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f'Wrote {out_path}')


if __name__ == '__main__':
    main()
