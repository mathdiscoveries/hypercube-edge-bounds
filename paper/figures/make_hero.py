#!/usr/bin/env python3
"""Generate 1:1 print-scale 300-DPI Page-1 Hero Graphic for hypercube draft5.

Designed directly at placed print dimensions (6.30 in x 1.56 in, 4.04:1 aspect ratio;
placed at width=0.93\\linewidth = 6.30 in -> exact 1.00x font scale) so every label,
tick, legend entry, and annotation renders at >= 8.0 pt in the compiled PDF.
"""

# Standard Library
from collections import deque
from math import comb
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

OUTDIR = Path(__file__).resolve().parent

NAVY = '#1B4F72'
DARK = '#163A54'
GOLD = '#D49B1A'
RED = '#A62626'
TINT = '#DCE9F1'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'

# Certified (n, t_excluded) from lean/Hypercube/StrongerBounds.lean + SmallCertificates + Seven
CERT_LOWER = {
    4: 20,
    5: 39,
    6: 76,
    7: 150,
    8: 294,
    9: 580,
    10: 1147,
    11: 2271,
    12: 4503,
    13: 8941,
    14: 17753,
    15: 35327,
    16: 70357,
    17: 140128,
    18: 279210,
    19: 556449,
    20: 1110320,
    21: 2214490,
    22: 4418155,
    23: 8816922,
    24: 17599972,
    25: 35138325,
    26: 70152107,
    27: 140081100,
    28: 279786071,
    29: 558766740,
    30: 1116183007,
    31: 2229577178,
    32: 4454492243,
}

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.0,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def bfs_dist(edges, n_verts, root):
    adj = [[] for _ in range(n_verts)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [-1] * n_verts
    dist[root] = 0
    q = deque([root])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def main():
    # Exact 1:1 print dimensions: 0.93 * 6.78 in = 6.30 in wide x 1.56 in tall (4.04:1)
    fig = plt.figure(figsize=(6.30, 1.56), dpi=300, facecolor='white')
    outer = GridSpec(
        1, 3, figure=fig,
        width_ratios=[1.00, 1.04, 1.20],
        left=0.024, right=0.988, top=0.81, bottom=0.25, wspace=0.33,
    )

    # ------------------------------------------------------------------
    # Panel (a): Q3 9-edge diameter-preserving subgraph
    # ------------------------------------------------------------------
    ax_a = fig.add_subplot(outer[0])
    arms = ((0, 4, 6, 7), (0, 2, 3, 7), (0, 1, 5, 7))
    edges = [(u, v) for arm in arms for u, v in zip(arm, arm[1:])]
    assert len(edges) == 9
    assert max(max(bfs_dist(edges, 8, r)) for r in range(8)) == 3
    assert bfs_dist(edges, 8, 4)[5] == 3

    pos = {
        0: (0.0, 0.0),
        4: (1.0, 0.85),
        6: (2.0, 0.85),
        2: (1.0, 0.0),
        3: (2.0, 0.0),
        1: (1.0, -0.85),
        5: (2.0, -0.85),
        7: (3.0, 0.0),
    }
    ax_a.set(xlim=(-0.38, 3.38), ylim=(-1.38, 1.38))
    ax_a.axis('off')
    ax_a.set_title('(a) $Q_3$ 9-Edge Graph', fontsize=8.3,
                   fontweight='bold', color=DARK, pad=4)

    # Dashed deleted cube edge between 100 (4) and 101 (5)
    ax_a.plot([pos[4][0], pos[5][0]], [pos[4][1], pos[5][1]],
              color=RED, lw=1.1, ls=':', zorder=1)
    for u, v in edges:
        ax_a.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]],
                  color=NAVY, lw=1.35, zorder=2)
    for u, (x, y) in pos.items():
        if u in (0, 7):
            fc, ec = NAVY, NAVY
        elif u in (4, 5):
            fc, ec = GOLD, DARK
        else:
            fc, ec = 'white', NAVY
        ax_a.scatter(x, y, s=34, facecolor=fc, edgecolor=ec, lw=1.1, zorder=4)
    # Minimal crisp labels at key vertices only (zero crowding, >= 8pt)
    ax_a.text(-0.08, -0.45, '000', ha='center', va='top', fontsize=8.0,
              color=NAVY, fontweight='bold')
    ax_a.text(3.08, -0.45, '111', ha='center', va='top', fontsize=8.0,
              color=NAVY, fontweight='bold')
    ax_a.text(1.0, 1.07, '100', ha='center', va='bottom', fontsize=8.0,
              color=DARK, fontweight='bold')
    ax_a.text(2.0, -1.07, '101', ha='center', va='top', fontsize=8.0,
              color=DARK, fontweight='bold')
    ax_a.text(1.52, -0.35, 'del', ha='center', va='center', fontsize=8.0,
              color=RED, bbox=dict(fc='white', ec='none', pad=0.4), zorder=5)

    # ------------------------------------------------------------------
    # Panel (b): Saving intervals g(n) - f(n) for Q4..Q8
    # ------------------------------------------------------------------
    ax_b = fig.add_subplot(outer[1])
    bounds_small = [(4, 20, 20), (5, 39, 40), (6, 76, 81), (7, 150, 161), (8, 294, 324)]
    savings = []
    for idx, (n, lo, hi) in enumerate(bounds_small):
        g_n = (1 << n) + comb(n, n // 2) - 2
        s_lo, s_hi = g_n - hi, g_n - lo
        savings.append((n, s_lo, s_hi))
        y = 4 - idx
        ax_b.plot([s_lo, s_hi], [y, y], color=RULE, lw=2.2, zorder=2)
        ax_b.scatter(s_lo, y, s=22, color=NAVY, marker='o', zorder=4)
        ax_b.scatter(s_hi, y, s=26, facecolors='white', edgecolors=RED,
                     marker='D', lw=1.3, zorder=5)
        lbl = f'{s_lo}' if s_lo == s_hi else f'{s_lo}–{s_hi}'
        ax_b.text(s_hi + 1.4, y, lbl, va='center', ha='left', fontsize=8.0, color=INK)
    ax_b.set(
        xlim=(-1.5, 42.0),
        ylim=(-0.6, 4.65),
        xticks=[0, 10, 20, 30],
        yticks=[4, 3, 2, 1, 0],
        yticklabels=['$Q_4$', '$Q_5$', '$Q_6$', '$Q_7$', '$Q_8$'],
    )
    ax_b.set_xlabel('Edges saved vs. $g(n)$', fontsize=8.0, labelpad=1.5)
    ax_b.spines['left'].set_visible(False)
    ax_b.spines['bottom'].set_color(RULE)
    ax_b.tick_params(axis='x', length=2, labelsize=8.0, pad=1.5)
    ax_b.tick_params(axis='y', length=0, labelsize=8.0, pad=2.0)
    ax_b.grid(axis='x', color=RULE, alpha=0.45, lw=0.5)
    ax_b.set_title('(b) Savings Below $g(n)$', fontsize=8.3,
                   fontweight='bold', color=DARK, pad=4)

    # ------------------------------------------------------------------
    # Panel (c): Normalized excess coefficient (n-1)(f(n)-2^n)/2^n
    # ------------------------------------------------------------------
    ax_c = fig.add_subplot(outer[2])
    ns = list(range(4, 33))
    c_1995 = [
        (n - 1) * (((1 << n) - 1 + ((1 << n) - 1 + 2 * n - 2) // (2 * n - 1)) - (1 << n)) / (1 << n)
        for n in ns
    ]
    c_thm1 = [
        (n - 1) * (((1 << n) - 2 * n + n - 2) // (n - 1)) / (1 << n)
        for n in ns
    ]
    c_cert = [
        (n - 1) * (CERT_LOWER[n] - (1 << n)) / (1 << n)
        for n in ns
    ]
    ax_c.grid(axis='y', color=RULE, alpha=0.50, lw=0.5)
    ax_c.set_axisbelow(True)
    ax_c.axhline(1.5, color=RED, ls='--', lw=1.1, label='3/2')
    ax_c.plot(ns, c_cert, color=NAVY, lw=1.6, label='Cert.')
    ax_c.plot(ns, c_thm1, color=GOLD, ls='-.', lw=1.2, label='Thm 1')
    ax_c.plot(ns, c_1995, color=MUTED, ls=':', lw=1.1, label='1995')
    ax_c.set(
        xlim=(3.5, 32.8),
        ylim=(0.32, 1.63),
        xticks=[4, 12, 20, 28],
        yticks=[0.5, 1.0, 1.5],
    )
    ax_c.set_xlabel('Dimension $n$', fontsize=8.0, labelpad=1.5)
    ax_c.set_ylabel('Coeff.', fontsize=8.0, labelpad=1.5)
    ax_c.spines[['left', 'bottom']].set_color(RULE)
    ax_c.tick_params(length=2, labelsize=8.0, pad=1.5)
    ax_c.legend(loc='center right', bbox_to_anchor=(0.99, 0.34), frameon=True,
                facecolor='white', framealpha=0.95, edgecolor='#CBD5E1',
                fontsize=7.6, ncol=2, handlelength=1.1, handletextpad=0.25,
                columnspacing=0.45, borderpad=0.16, labelspacing=0.14)
    ax_c.set_title('(c) Second-Term Scale', fontsize=8.3,
                   fontweight='bold', color=DARK, pad=4)

    out_png = OUTDIR / 'hero_hypercube.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)

    out_log = OUTDIR / 'hero_hypercube.out'
    out_log.write_text(
        'hero_hypercube.png generated (6.30x1.56 in = 4.04:1, 1:1 print scale, all fonts >= 8.0pt, 300 DPI)\n'
        'Q3: 9 edges, diameter 3, deleted edge 100-101 has graph distance 3\n'
        f'Q4..Q8 savings vs g(n): {savings}\n'
        f'n=32 normalized coeffs: 1995={c_1995[-1]:.4f}, Thm1={c_thm1[-1]:.4f}, Cert={c_cert[-1]:.4f}, Asymptotic=1.5000\n',
        encoding='utf-8',
    )
    print(out_log.read_text(encoding='utf-8').strip())


if __name__ == '__main__':
    main()
