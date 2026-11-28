# Lower Bounds on Diameter-Preserving Spanning Subgraphs of the Hypercube

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490749.svg)](https://doi.org/10.5281/zenodo.24490749)

Companion paper, verification archive, and prior-work search logs: [mathdiscoveries.org/results/hypercube-edge-bounds](https://mathdiscoveries.org/results/hypercube-edge-bounds).

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization for Graham and Harary's hypercube diameter problem ($f(n)$ = minimum edges in a spanning subgraph of $Q_n$ of diameter $n$):

- Universal bound $2^n + \lceil (2^n - 2n)/(n - 1) \rceil \le f(n)$ for all $n \ge 2$ (Theorem 1) and strict improvement over the 1995 lower bound for all $n \ge 4$ (Corollary 2)
- Asymptotic $3/2$ lower coefficient on the scale $2^n / (n - 1)$ (Theorem 3) and symmetric-chain upper bound $f(n) \le 2^n + \binom{n}{\lfloor n/2 \rfloor} - 2$ for all $n \ge 1$ (Proposition 4)
- Global vertex-potential conservation (Lemma 5), antipodal pair conservation (Theorem 6), and blocking-vertex converse (Proposition 7)
- Small-dimension bounds $f(4) = 20$ (Proposition 8), $39 \le f(5) \le 40$ (Theorem 9), and $f(6) \le 81$ via Charton et al.'s explicit witness (Proposition 10)
- General antipodal-cap certificate bridge and kernel-checked bounds $f(6) \ge 76$, $f(7) \ge 150$, $f(8) \ge 294$, and every dimension $17 \le n \le 32$ (Theorem 11, Propositions 12 and 13), plus impossibility of a 19-edge valid subgraph of $Q_4$ (Lean half of Proposition 14)

Main results: 13 of 14 in pure-kernel Lean 4 (93%, all 13 compared in Palomar: Theorems 1, 3, 6, 9, 11, Corollary 2, Lemma 5, Propositions 4, 7, 8, 10, 12, 13; Proposition 14 split: 19-edge Q_4 impossibility proved and compared in Lean, 8,320 labelled 20-edge graphs in 30 classes by external enumeration; 0 written-only; Conjecture 15 open and not counted). Abstract claims: 12 of 12 in pure-kernel Lean 4 (100%, all 12 compared in Palomar, including Propositions 12 and 13 which are discharged in the Lean kernel here).

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution Hypercube
lake env lean Hypercube/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```
