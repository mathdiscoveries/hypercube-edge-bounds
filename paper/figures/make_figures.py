#!/usr/bin/env python3
"""Generate crisp 300-DPI body figures for hypercube draft5 in the hughes-article palette."""

# Standard Library
from collections import Counter, deque
from itertools import accumulate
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
PALE = '#F2F5F8'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 8.5,
    'text.color': INK,
    'axes.labelcolor': INK,
    'xtick.color': MUTED,
    'ytick.color': MUTED,
    'mathtext.fontset': 'stix',
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def bfs_distances(edges, root):
    adj = {u: set() for u in range(8)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    dist = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def make_discovery():
    arms = ((0, 4, 6, 7), (0, 2, 3, 7), (0, 1, 5, 7))
    edges = [(u, v) for arm in arms for u, v in zip(arm, arm[1:])]
    assert len(edges) == 9 and all((u ^ v).bit_count() == 1 for u, v in edges)
    assert max(max(bfs_distances(edges, u).values()) for u in range(8)) == 3
    levels = bfs_distances(edges, 4)
    assert levels[5] == 3

    pos_a = {
        0: (0.0, 0.0), 4: (1.0, 1.0), 6: (2.0, 1.0),
        2: (1.0, 0.0), 3: (2.0, 0.0),
        1: (1.0, -1.0), 5: (2.0, -1.0), 7: (3.0, 0.0),
    }
    pos_b = {
        4: (0.0, 0.0),
        0: (1.0, 0.65), 6: (1.0, -0.72),
        2: (2.0, 1.0), 1: (2.0, 0.0), 7: (2.0, -1.0),
        3: (3.0, 0.58), 5: (3.0, -0.58),
    }
    redundant = {frozenset((7, 3)), frozenset((7, 5))}

    fig = plt.figure(figsize=(6.55, 2.75), dpi=300, facecolor='white')
    gs = GridSpec(
        1, 3, figure=fig,
        width_ratios=[1.02, 1.02, 1.32],
        left=0.02, right=0.985, top=0.86, bottom=0.19, wspace=0.28,
    )

    for idx, pos in enumerate((pos_a, pos_b)):
        ax = fig.add_subplot(gs[0, idx])
        ax.set(xlim=(-0.32, 3.35), ylim=(-1.72, 1.48))
        ax.axis('off')
        for u, v in edges:
            e = frozenset((u, v))
            is_extra = idx == 1 and e in redundant
            ax.plot(
                [pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]],
                color=RED if is_extra else NAVY,
                lw=1.7 if is_extra else 1.25,
                ls='--' if is_extra else '-',
                zorder=1,
            )
        for u, (x, y) in pos.items():
            sel = u in (4, 5)
            ax.scatter(
                x, y, s=44,
                facecolor=GOLD if sel else 'white',
                edgecolor=DARK if sel else NAVY,
                lw=1.3, zorder=3,
            )
            dy = -0.32 if y < -0.4 else 0.30
            if idx == 1 and u == 1:
                dy = 0.27
            ax.text(
                x, y + dy, f'{u:03b}', ha='center', va='center',
                fontfamily='DejaVu Sans Mono', fontsize=8.0,
                color=DARK if sel else INK,
                bbox=dict(fc='white', ec='none', pad=0.35), zorder=4,
            )
        title = '(a) Three routes in $Q_3$' if idx == 0 else '(b) Layers rooted at 100'
        ax.set_title(title, loc='left', fontsize=8.8, fontweight='bold', color=DARK, pad=6)
        foot = '100 & 101: Hamming 1, dist 3' if idx == 0 else 'Dashed: 2 extra parents (depth 3)'
        ax.text(1.5, -1.68, foot, ha='center', va='bottom', fontsize=7.6,
                color=RED if idx == 1 else MUTED)

    # Panel (c): Unattained 1995 lower bound / refuted Bass-Sudborough Table 1 vs Certified Bounds vs Constructions (Q4..Q8)
    ax_c = fig.add_subplot(gs[0, 2])
    rows = [
        (4, 18, 19, 20, 20, 20),
        (5, 35, 38, 39, 40, 40),
        (6, 69, 75, 76, 81, 82),
        (7, 137, 147, 150, 161, 161),
        (8, 272, 291, 294, 324, 324),
    ]
    for i, (n, b95, b1, cert, hi, gn) in enumerate(rows):
        y = 4 - i
        denom = gn - (1 << n)
        x95 = (b95 - (1 << n)) / denom
        x1 = (b1 - (1 << n)) / denom
        xc = (cert - (1 << n)) / denom
        xhi = (hi - (1 << n)) / denom
        ax_c.plot([xc, xhi], [y, y], color=TINT, lw=5.5, solid_capstyle='round', zorder=1)
        ax_c.plot([xc, xhi], [y, y], color=NAVY, lw=1.6, zorder=2)
        ax_c.scatter(x95, y, s=28, marker='x', color=RED, lw=1.5, zorder=4,
                     label='1995/BS' if i == 0 else '')
        ax_c.scatter(x1, y, s=22, marker='^', color=GOLD, edgecolor=DARK, lw=0.5, zorder=4,
                     label='Thm 1' if i == 0 else '')
        ax_c.scatter(xc, y, s=26, marker='D', color=NAVY, zorder=5,
                     label='Cert. lo' if i == 0 else '')
        ax_c.scatter(xhi, y, s=24, marker='o', facecolor='white', edgecolor=NAVY, lw=1.3, zorder=5,
                     label='Known hi' if i == 0 else '')
    ax_c.set(
        xlim=(0.14, 1.07), ylim=(-0.60, 5.45),
        xticks=[0.2, 0.4, 0.6, 0.8, 1.0],
        xticklabels=['0.2', '0.4', '0.6', '0.8', '1.0'],
        yticks=[4, 3, 2, 1, 0],
        yticklabels=['$Q_4$', '$Q_5$', '$Q_6$', '$Q_7$', '$Q_8$'],
    )
    ax_c.set_xlabel(r'Excess ratio $(|E|-2^n)/(g(n)-2^n)$', fontsize=8.0, labelpad=2)
    ax_c.spines['left'].set_visible(False)
    ax_c.spines['bottom'].set_color(RULE)
    ax_c.tick_params(axis='x', length=2.5, labelsize=8.0)
    ax_c.tick_params(axis='y', length=0, labelsize=8.2)
    ax_c.grid(axis='x', color=RULE, alpha=0.45, lw=0.5)
    ax_c.legend(loc='upper center', frameon=True, facecolor='white', edgecolor='#CBD5E1',
                fontsize=7.3, ncol=2, handletextpad=0.25, columnspacing=0.60, borderpad=0.22)
    ax_c.set_title('(c) Narrowed Window ($Q_4$–$Q_8$)', loc='left', fontsize=8.8,
                   fontweight='bold', color=DARK, pad=6)

    out_png = OUTDIR / 'discovery_architecture.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    counts = Counter(levels.values())
    msg = (
        f'Q3: 9 edges; diameter 3; d(100,101)=3; '
        f'rooted sphere sizes {[counts[j] for j in range(4)]}; '
        f'2 extra parents at depth 3; Q4-Q8 certified windows [20,20],[39,40],[76,81],[150,161],[294,324].'
    )
    (OUTDIR / 'discovery_architecture.out').write_text(msg + '\n', encoding='utf-8')
    print(msg)


def make_thin_levels():
    n = 32
    vertices = 1 << n
    excess = (vertices - 2 * n + n - 2) // (n - 1)
    cap = 2 + 2 * excess
    cube = list(accumulate(comb(n, k) for k in range(n + 1)))
    envelope = [1]
    for size in cube[1:]:
        envelope.append(min(size, envelope[-1] + cap))
    deficit = sum(a - b for a, b in zip(cube[:-1], envelope[:-1]))
    assert deficit > 0 and all(a >= b for a, b in zip(cube, envelope))

    # 1:1 single-column print scale (3.25 in wide x 2.05 in tall)
    fig, ax = plt.subplots(figsize=(3.25, 2.05), dpi=300, facecolor='white')
    fig.subplots_adjust(left=0.16, right=0.97, top=0.91, bottom=0.21)
    u = [a / vertices for a in cube]
    v = [a / vertices for a in envelope]
    k = list(range(n + 1))

    ax.fill_between(k, v, u, step='post', color=TINT, edgecolor=RULE, lw=0.4, zorder=1)
    ax.step(k, u, where='post', lw=1.6, color=DARK, zorder=3, label='Hamming ball $B_k/N$')
    ax.step(k, v, where='post', lw=1.6, color=RED, ls='--', zorder=4, label='Width cap $U_k/N$')
    ax.annotate(
        r'Deficit $\Delta/N$',
        xy=(19.0, 0.56), xytext=(24.5, 0.25),
        ha='center', fontsize=8.0, color=NAVY, fontweight='bold',
        arrowprops={'arrowstyle': '->', 'color': NAVY, 'lw': 0.9},
    )
    ax.set(
        xlim=(0, 32), ylim=(-0.03, 1.08),
        xticks=[0, 8, 16, 24, 32],
        yticks=[0, 0.25, 0.5, 0.75, 1.0],
        yticklabels=['0', '0.25', '0.5', '0.75', '1'],
        xlabel='Radius $k$ from fixed root ($n=32$)',
        ylabel='Vertex fraction',
    )
    ax.grid(axis='y', color=RULE, alpha=0.45, lw=0.5)
    ax.spines[['left', 'bottom']].set_color(RULE)
    ax.tick_params(length=2.5, labelsize=8.0)
    ax.legend(loc='upper left', frameon=True, facecolor='white', edgecolor='#CBD5E1',
              fontsize=7.6, borderpad=0.25, handlelength=1.4)

    out_png = OUTDIR / 'thin_levels.png'
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)
    msg = f'Q{n}: t={excess}, cap={cap}, area in vertex-radii={deficit}, delta/N={deficit/vertices:.4f}.'
    (OUTDIR / 'thin_levels.out').write_text(msg + '\n', encoding='utf-8')
    print(msg)


if __name__ == '__main__':
    make_discovery()
    make_thin_levels()
