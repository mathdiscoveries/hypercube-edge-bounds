#!/usr/bin/env python3
"""Check the Q_6 witness of Section 1, the 29 certificates for n = 4..32 with Table 2, the Q_7 bound and the saved output of the Q_4 census.

It reads the Lean files in the folder Hypercube beside this folder paper/ and
the file crosscheck/census.out. It does not enumerate the subgraphs of Q_4:
crosscheck/census.cpp does that, and crosscheck/run_census.py starts it.
"""

# Standard Library
import argparse
from collections import Counter, deque
from itertools import combinations
from math import comb
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'Hypercube'
LIBRARY = LEAN / 'StrongerBounds.lean'
SMALL_CERTS_LEAN = LEAN / 'SmallCertificates.lean'

# The Python box printed in Section 1 of the paper, word for word.
SECTION_1_BOX = '''\
masks = (0xd55d90b5d55d90b5, 0xea80ea805d735d73, 0xaaaa4d4d02025b5b,
         0x88000022aa8822bb, 0xff00005aa0a5a55f, 0xccff3f0000000033)
adj = [{u ^ (32 >> i) for i, m in enumerate(masks) if m >> u & 1}
       for u in range(64)]
assert all(u in adj[v] for u, row in enumerate(adj) for v in row)
assert sum(map(len, adj)) == 2 * 81
for u in range(64):
    seen = {u}
    for _ in range(6): seen |= {w for v in seen for w in adj[v]}
    assert len(seen) == 64
'''

# The rows of Table 2 of the paper, word for word: n, bound, slope P.
TABLE_2_ROWS = r'''
9 & 580 & 1{,}162 \\
10 & 1{,}147 & 3{,}372 \\
11 & 2{,}271 & 8{,}506 \\
12 & 4{,}503 & 19{,}948 \\
13 & 8{,}941 & 49{,}030 \\
14 & 17{,}753 & 103{,}608 \\
15 & 35{,}327 & 257{,}230 \\
16 & 70{,}357 & 648{,}632 \\
17 & 140{,}128 & 1{,}504{,}554 \\
18 & 279{,}210 & 3{,}441{,}882 \\
19 & 556{,}449 & 7{,}572{,}022 \\
20 & 1{,}110{,}320 & 19{,}042{,}134 \\
21 & 2{,}214{,}490 & 42{,}385{,}900 \\
22 & 4{,}418{,}155 & 94{,}920{,}780 \\
23 & 8{,}816{,}922 & 212{,}708{,}224 \\
24 & 17{,}599{,}972 & 481{,}408{,}946 \\
25 & 35{,}138{,}325 & 1{,}086{,}331{,}110 \\
26 & 70{,}152{,}107 & 2{,}374{,}246{,}908 \\
27 & 140{,}081{,}100 & 5{,}216{,}260{,}844 \\
28 & 279{,}786{,}071 & 11{,}692{,}402{,}312 \\
29 & 558{,}766{,}740 & 25{,}227{,}109{,}738 \\
30 & 1{,}116{,}183{,}007 & 55{,}626{,}961{,}564 \\
31 & 2{,}229{,}577{,}178 & 119{,}603{,}426{,}680 \\
32 & 4{,}454{,}492{,}243 & 262{,}627{,}585{,}068 \\
'''

# Each pair is (excess edges t excluded, integer slope P in Theorem 14 / capCertOk).
CERTIFICATES = {
    4: (3, 6),
    5: (6, 22),
    6: (11, 54),
    7: (19, 140),
    8: (37, 554),
    9: (67, 1162),
    10: (122, 3372),
    11: (222, 8506),
    12: (406, 19948),
    13: (748, 49030),
    14: (1368, 103608),
    15: (2558, 257230),
    16: (4820, 648632),
    17: (9055, 1504554),
    18: (17065, 3441882),
    19: (32160, 7572022),
    20: (61743, 19042134),
    21: (117337, 42385900),
    22: (223850, 94920780),
    23: (428313, 212708224),
    24: (822755, 481408946),
    25: (1583892, 1086331110),
    26: (3043242, 2374246908),
    27: (5863371, 5216260844),
    28: (11350614, 11692402312),
    29: (21895827, 25227109738),
    30: (42441182, 55626961564),
    31: (82093529, 119603426680),
    32: (159524946, 262627585068),
}


def bfs(adj, start):
    dist = [-1] * len(adj)
    dist[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def check_identities(adj):
    """Verify root, global potential, antipodal pair, and local identities on a valid subgraph."""
    vertices = len(adj)
    n = vertices.bit_length() - 1
    assert vertices == 1 << n
    x = [len(row) - 2 for row in adj]
    t = sum(x) // 2
    mu = (n - 1) * t - vertices + 2 * n
    dist = [bfs(adj, w) for w in range(vertices)]
    assert all(min(row) == 0 and max(row) == n for row in dist)
    assert all(
        (u ^ v).bit_count() == 1 and u in adj[v]
        for u, row in enumerate(adj)
        for v in row
    )
    assert all(
        sum(x[v] for v in range(vertices) if v.bit_count() % 2 == parity) == t
        for parity in range(2)
    )
    merges, detours = [], []
    for root, row in enumerate(dist):
        extra = Counter()
        for v, depth in enumerate(row):
            if v != root:
                extra[depth] += sum(row[u] < depth for u in adj[v]) - 1
        assert sum(extra.values()) == t + 1
        weight = sum((n - j) * count for j, count in extra.items())
        merges.append(weight)
        detours.append(
            sum(d - (root ^ v).bit_count() for v, d in enumerate(row))
        )
        assert sum(z * d for z, d in zip(x, row)) + 2 * weight == (
            (2 * n - 1) * t + 2 * n - vertices
        )
        assert sum(z * ((n - d) // 2) for z, d in zip(x, row)) == (
            vertices // 2 - n + weight
        )
    assert sum(z * d for z, d in zip(x, detours)) + 2 * sum(merges) == (
        vertices * mu
    )
    for root, row in enumerate(dist):
        opposite = vertices - 1 - root
        penalty = sum(
            z * (a + b - n) for z, a, b in zip(x, row, dist[opposite])
        )
        assert 2 * (mu - merges[root] - merges[opposite]) == penalty
    return dist


def choices(n):
    radii = range(2 if n % 2 == 0 else 1, n - 1, 2)
    middle = (n + 1) // 2
    next_central = middle
    central = []
    staggered = []
    for m in radii:
        if m + 1 < middle:
            central.append(m + 1)
        else:
            central.append(next_central)
            next_central += 1
        if n % 2 == 0:
            level = m // 2 + 2
        elif m == 1:
            level = 2
        else:
            level = (m - 1) // 2 + 3
        staggered.append(level)
    for levels in (central, staggered):
        assert all(2 <= k <= m + 1 for k, m in zip(levels, radii))
    return central, staggered


def best_floor(n, t, x):
    mu = (n - 1) * t - (1 << n) + 2 * n
    p = {1: n - 2 - x}
    for k in range(2, n - 1):
        p[k] = max(0, p[k - 1] + comb(n - 1, k) - t - 1)
    candidates = []
    for chosen in choices(n):
        u = Counter(chosen)
        base = (
            (x if n % 2 == 0 else 0)
            + u[3] * p[1]
            - ((1 << (n - 1)) - n)
            + sum(comb(n, k) - 2 for k in chosen)
        )
        for alpha in (0, 2, 2 * x):
            terms = {
                k: 2 * x + alpha * (u[k + 2] - u[k]) for k in range(2, n - 1)
            }
            if min(terms.values()) >= 0:
                candidates.append(
                    2 * x * p[1]
                    + alpha * base
                    - max(0, alpha - 2) * mu
                    + sum(a * p[k] for k, a in terms.items())
                )
    return max(candidates)


def run_checks(quiet=False):
    if not __debug__:
        raise RuntimeError('Run this verifier without Python optimization.')
    snippet = SECTION_1_BOX
    assert len(snippet.splitlines()) == 10
    scope = {}
    exec(compile(snippet, 'Section 1 box', 'exec'), scope)
    adj = scope['adj']
    dist = check_identities(adj)
    assert max(map(max, dist)) == 6
    lean_masks = (
        LIBRARY.read_text(encoding='utf-8')
        .split('def q6DirMask', 1)[1]
        .split('private def', 1)[0]
    )
    assert tuple(map(int, re.findall(r'⟩ => (\d+)', lean_masks))) == scope['masks']

    # Q3 exhaustive check
    edges = [
        (u, u ^ (1 << i))
        for u in range(8)
        for i in range(3)
        if u < u ^ (1 << i)
    ]
    histogram = Counter()
    for size in range(8, 13):
        for kept in combinations(edges, size):
            rows = [set() for _ in range(8)]
            for u, v in kept:
                rows[u].add(v)
                rows[v].add(u)
            if min(map(len, rows)) < 2:
                continue
            if any(
                min(d) < 0 or max(d) > 3
                for d in (bfs(rows, root) for root in range(8))
            ):
                continue
            check_identities(rows)
            histogram[size] += 1
    assert min(histogram) == 9

    # Classical bounds & thin-levels example at n=10
    classical_1995 = [
        (1 << n) - 1 + ((1 << n) - 1 + 2 * n - 2) // (2 * n - 1)
        for n in range(4, 9)
    ]
    assert classical_1995 == [18, 35, 69, 137, 272]
    n10, t10 = 10, 112
    bound = cube_ball = 1
    delta10 = 0
    for k in range(1, n10):
        cube_ball += comb(n10, k)
        bound = min(cube_ball, bound + 2 + 2 * t10)
        delta10 += cube_ball - bound
    assert delta10 == 36
    assert 2 * t10 * delta10 == 8064 > (1 << n10) * ((n10 - 1) * t10 - (1 << n10) + 2 * n10) == 4096

    # Q7 three-radius certificate (f(7) >= 150)
    n7, t7 = 7, 21
    mu7 = (n7 - 1) * t7 - (1 << n7) + 2 * n7
    assert mu7 == 12 and comb(7, 2) + comb(7, 3) + comb(7, 4) == 91
    q7_floors = []
    for x in range(1, n7 - 1):
        fl = min(x * (76 - 4 * x - 2 * m) + 2 * m for m in range(mu7 + 1))
        assert fl == 52 * x - 4 * x * x + 24
        assert 5 * fl - 184 * x == (5 - x) * (20 * x + 24) >= 0
        q7_floors.append(fl)
    assert 5 * (1 << n7) * mu7 == 7680 < 184 * 2 * t7 == 7728

    # All 29 capCertOk certificates (n=4..32) + cross-check with Lean & Table 2 (bounds & slopes P)
    tab2 = TABLE_2_ROWS
    printed_tab2 = {}
    for line in tab2.strip().splitlines():
        vals = [int(z.replace(',', '')) for z in re.findall(r'[\d,]+', line.replace('{,}', ','))]
        assert len(vals) in (3, 6)
        printed_tab2[vals[0]] = (vals[1], vals[2])
        if len(vals) == 6:
            printed_tab2[vals[3]] = (vals[4], vals[5])
    assert set(printed_tab2) == set(range(9, 33))

    lean_pairs = {}
    pat = r'theorem14_from_cert (\d+) (\d+) (\d+) \(by decide\)'
    for src in (SMALL_CERTS_LEAN.read_text(encoding='utf-8'), LIBRARY.read_text(encoding='utf-8')):
        for n_s, t_s, p_s in re.findall(pat, src):
            lean_pairs[int(n_s)] = (int(t_s), int(p_s))
    assert lean_pairs == CERTIFICATES

    for n, (t, slope) in CERTIFICATES.items():
        vertices = 1 << n
        mu = (n - 1) * t - vertices + 2 * n
        floors = [best_floor(n, t, x) for x in range(1, n - 1)]
        assert all((n - 2) * fl >= x * slope for x, fl in enumerate(floors, 1))
        assert 2 * t * slope > (n - 2) * vertices * mu
        assert 2 * slope < (n - 2) * (n - 1) * vertices
        lower = vertices + t + 1
        if n >= 9:
            assert printed_tab2[n] == (lower, slope)
        if n == 4:
            assert floors == [4, 6] and (2 * t * slope, (n - 2) * vertices * mu) == (36, 32)
            assert lower == 20
        if n == 5:
            assert floors == [18, 24, 22] and (2 * t * slope, (n - 2) * vertices * mu) == (264, 192)
            assert lower == 39
        if n == 6:
            assert floors == [28, 38, 48, 54] and (2 * t * slope, (n - 2) * vertices * mu) == (1188, 768)
            assert lower == 76
        if n == 8:
            assert floors == [134, 226, 314, 398, 478, 554] and (2 * t * slope, (n - 2) * vertices * mu) == (40996, 29184)
            assert lower == 294

    # Q4 orbit reconstruction & cross-check with crosscheck/census.out
    assert 15 + 13 + 2 == 30 and 15 * 384 + 13 * 192 + 2 * 32 == 8320
    census_out = (HERE / 'crosscheck' / 'census.out').read_text(encoding='utf-8')
    assert 'edges 19 candidate graphs (even degree >=2) 38320128 valid 0 orbits 0 group 384' in census_out
    assert 'edges 20 candidate graphs (even degree >=2) 45432576 valid 8320 orbits 30 group 384' in census_out
    assert 'stabilizer order 1: 15 orbits' in census_out
    assert 'stabilizer order 2: 13 orbits' in census_out
    assert 'stabilizer order 12: 2 orbits' in census_out

    if not quiet:
        print('Section 1 Q6 81-edge Python box executed verbatim: 10 lines, 81 edges, all 4096 distances <= 6, matches Lean masks.')
        print(f'Q3 exhaustive labelled valid counts by size: {sorted(histogram.items())}')
        print(f'Classical 1995 / Bass-Sudborough Table 1 (n=4..8): {classical_1995}')
        print(f'Thin-levels example Q10 (t=112): Delta={delta10}, 2*t*Delta=8064 > 4096=N*mu.')
        print(f'Q6 certificate (6, 11, 54): floors=[28, 38, 48, 54], 1188 > 768 => f(6) >= 76.')
        print(f'Q7 three-radius certificate (t=21, P=184): floors={q7_floors}, 7680 < 7728 => f(7) >= 150.')
        print(f'Q8 certificate (8, 37, 554): floors=[134, 226, 314, 398, 478, 554], 40996 > 29184 => f(8) >= 294.')
        print('All 29 antipodal-cap certificates (n=4..32) verified; Table 2 (n=9..32) matches f(9)>=580 .. f(32)>=4454492243.')
        print('Q4 extremal orbit totals verified: 15*384 + 13*192 + 2*32 = 8320 labelled graphs in 30 classes.')
        print('ALL CHECKS PASSED.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-q', '--quiet', action='store_true', help='suppress summary output')
    args = parser.parse_args()
    run_checks(quiet=args.quiet)
