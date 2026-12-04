# Lower Bounds on Diameter-Preserving Spanning Subgraphs of the Hypercube

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490749.svg)](https://doi.org/10.5281/zenodo.24490749)

Companion paper, verification archive, and prior-work search logs: [mathdiscoveries.org/results/hypercube-edge-bounds](https://mathdiscoveries.org/results/hypercube-edge-bounds).

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization for Graham and Harary's hypercube diameter problem ($f(n)$ = minimum edges in a spanning subgraph of $Q_n$ of diameter $n$):

- Universal bound $2^n + \lceil (2^n - 2n)/(n - 1) \rceil \le f(n)$ for all $n \ge 2$ (Theorem 1) and strict improvement over the 1995 lower bound for all $n \ge 4$ (Corollary 2)
- Asymptotic $3/2$ lower coefficient on the scale $2^n / (n - 1)$ (Theorem 3) and symmetric-chain upper bound $f(n) \le 2^n + \binom{n}{\lfloor n/2 \rfloor} - 2$ for all $n \ge 1$ (Proposition 4)
- Global vertex-potential conservation (Lemma 5), antipodal pair conservation (Theorem 6), and blocking-vertex converse (Proposition 7)
- Small-dimension bounds $f(4) = 20$ (Proposition 8), $39 \le f(5) \le 40$ (Theorem 9), and $f(6) \le 81$ via Charton et al.'s explicit witness (Proposition 10)
- General antipodal-cap certificate bridge and kernel-checked bounds $f(6) \ge 76$, $f(7) \ge 150$, $f(8) \ge 294$, and every dimension $17 \le n \le 32$ (Theorem 11, Propositions 12 and 13), plus impossibility of a 19-edge valid subgraph of $Q_4$ (Lean half of Proposition 14)

Main results: 13 of 14 in pure-kernel Lean 4 (93%, all 13 compared in Palomar: Theorems 1, 3, 6, 9, 11, Corollary 2, Lemma 5, Propositions 4, 7, 8, 10, 12, 13; Proposition 14 split: 19-edge Q_4 impossibility proved and compared in Lean, 8,320 labelled 20-edge graphs in 30 classes by external enumeration; 0 written-only; Conjecture 15 open and not counted). Abstract claims: 12 of 12 in pure-kernel Lean 4 (100%, all 12 compared in Palomar, including Propositions 12 and 13, discharged in the Lean kernel).

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution Hypercube
lake env lean Hypercube/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```

## Prior Work and Antecedents

- **Niall Graham and Frank Harary**, *"Changing and unchanging the diameter of a hypercube"* (`https://doi.org/10.1016/0166-218X(92)90137-Y`) — Read in full (pp. 265-274; cached as PR-0033). Introduces the diameter-preserving edge-deletion problem un^-(Q_n) and defines q_n as the minimum size of a diameter-n spanning subgraph of Q_n (our f(n)). Section 4 constructs double broadcast graphs R_n of...
- **A. Bouabdallah, Charles Delorme, and S. Djelloul**, *"Edge deletion preserving the diameter of the hypercube"* (`https://doi.org/10.1016/0166-218X(95)00023-K`) — Read in full (pp. 91-95; cached as PR-0034). Section 1 (p. 92) notes that the surviving-edge upper bound was found independently by Graham-Harary (1992) and their own 1990 LRI Orsay Research Report No. 538. Section 2 constructs a diameter-n spanning...
- **Pál Erdős, Peter Hamburger, Raymond E. Pippert, and William D. Weakley**, *"Hypercube subgraphs with minimal detours"* (`https://doi.org/10.1002/(SICI)1097-0118(199610)23:2<119::AID-JGT3>3.0.CO;2-W`) — Nenadov, Sawhney, Sudakov and Wagner (2019, Section 4) and Charton, Ellenberg, Wagner and Williamson (2024, Section 3.3) attribute the edge-minimization question and the construction with 2^n + C(n, floor(n/2)) - 2 edges to this paper (compared here as...
- **Rajko Nenadov, Mehtaab Sawhney, Benny Sudakov, and Adam Zsolt Wagner**, *"Bounded Degree Spanners of the Hypercube"* (`https://arxiv.org/abs/1910.09868`) — Section 4 proves an Omega(2^n / n) lower bound on f(n) - 2^n (read in full). The compared theorems independently give a bound of this order: theorem1_f_lower_bound_nat for every n >= 2, and theorem5_asymptotic_three_halves, which raises the coefficient to...
- **François Charton, Jordan S. Ellenberg, Adam Zsolt Wagner, and Geordie Williamson**, *"PatternBoost: Constructions in Mathematics with a Little Help from AI"* (`https://arxiv.org/abs/2411.00566`) — Section 3.3 and Appendix F (read directly) construct an explicit 81-edge diameter-6 spanning subgraph of Q_6 beating g(6) = 82; this package formalizes and kernel-verifies that 81-edge witness to prove the compared theorem f_six_le_81 (Proposition 10)....
- **N. G. de Bruijn, C. van Ebbenhorst Tengbergen, and D. Kruyswijk**, *"On the set of divisors of a number"* (Nieuw Archief voor Wiskunde (2) 23 (1951), 191-193) — Theorem 2 (read in full) gives an alternative (symmetric-chain) route to the layer matchings behind f_le_construction (Proposition 4); the Lean proof uses an explicit prefix-sum matching.
- **D. W. Bass and I. H. Sudborough**, *"Hamilton decompositions and (n/2)-factorizations of hypercubes"* (`https://doi.org/10.7155/jgaa.00061`) — Section 1.4 and Table 1 (p. 82, read in full; repeating Bass and Sudborough 2000, Telecommunication Systems 13, 135-146) print surviving-edge counts 18, 35, 69, 137, 272 for Q_4 through Q_8 that equal bound1995 and are refuted by Corollary 2...
- **J.-J. Wang, T.-Y. Ho, D. Ferrero, and T.-Y. Sung**, *"Diameter variability of cycles and tori"* (`https://doi.org/10.1016/j.ins.2008.03.008`) — Section 1.2 (p. 2961, read in full) surveys Graham and Harary (1992) and the two-sided bounds of Bouabdallah, Delorme and Djelloul (1995), both now verified directly from their full texts (PR-0033, PR-0034).
