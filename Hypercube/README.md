# `Hypercube`: Formalization of Graham's Hypercube Diameter-Preserving Spanning Subgraphs

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of Graham's hypercube problem: `243` audited public theorems and lemmas across seven modules (`Defs.lean`, `Theorem1.lean`, `Construction.lean`, `SmallDims.lean`, `StrongerBounds.lean`, `SmallCertificates.lean`, `Seven.lean`), covering Theorem 1, strict improvement over the 1995 lower bound and refutation of Bass–Sudborough Table 1 (`n = 4..8`), the symmetric-chain upper-bound construction `f(n) ≤ 2^n + C(n, ⌊n/2⌋) - 2`, exact values `f(2) = 4`, `f(3) = 9`, `f(4) = 20`, `39 ≤ f(5) ≤ 40`, PatternBoost's explicit 81-edge witness on `Q_6` (`f(6) ≤ 81`, strictly beating `edgeCount (grahamConstruction 6) = 82`), the blocking-vertex lower bound, earlier valid bounds (`f(6) ≥ 75`, `f(7) ≥ 148` via `corollary31` for `n ≥ 4`, and `f(8) ≥ 292`), the strengthened current bounds `f(6) ≥ 76` and `f(8) ≥ 294` (`SmallCertificates.lean`) and `f(7) ≥ 150` (`Seven.lean`), the unconditional `3/2` asymptotic second-term theorem, and the parity-ball / half-step / antipodal-cap theory proving `f(9) ≥ 580`, `f(10) ≥ 1147`, ..., `f(32) ≥ 4,454,492,243`. (Declaration names below reflect legacy draft numbering where noted.)

## Main Results Formalized

Let `CubeVertex n := Fin n → Bool`, let `Q n : SimpleGraph (CubeVertex n)` be the `n`-dimensional hypercube (`Adj u v ↔ hammingDist u v = 1`), let `IsValidSpanningSubgraph n G` hold iff `G ≤ Q n` and every pair of vertices is connected by a path of length at most `n` (proved equivalent to `G ≤ Q n ∧ G.ediam = n` in `isValidSpanningSubgraph_iff_ediam`), and let `f n` be the minimum edge count `sInf { e | ∃ G, IsValidSpanningSubgraph n G ∧ edgeCount G = e }`.

1. **Theorem 1 — General Lower Bound (`theorem1_lower_bound`, `theorem1_f_lower_bound`, `theorem1_f_lower_bound_nat`)**:
   For every `n ≥ 2` and every valid spanning subgraph `G` of `Q n`:
   - `(n - 1) * (|E(G)| - 2^n) ≥ 2^n - 2n`,
   - `2^n + (2^n - 2n + (n - 2)) / (n - 1) ≤ |E(G)|`,
   - `2^n + ⌈(2^n - 2n) / (n - 1)⌉ ≤ f n`.
   Includes the intermediate BFS growth bound (`level_growth_bound`), local excess inequality `L_n` (`local_excess_ineq`), exact level identities (`part_a`, `part_b`, `part_c`, `part_d`), and the Hamming-ball pairing identity `∑_{m ∈ R_n} B(n, m) = (n - 1) * 2^(n - 2)` (`hamming_ball_sum_identity`).
2. **Strict Improvement over the 1995 & 2019 Lower Bounds and Refutation of Bass–Sudborough Table 1 (`theorem1_beats_1995`, `not_attained_1995`, `bound2019_le_bound1995`, `bound2019_lt_f`, `bass_sudborough_table_refuted`)**:
   - For every `n ≥ 4`, Theorem 1 strictly exceeds both the 2019 lower bound `2^n - 1 + ⌈(2^n - 1)/(2n)⌉` and the 1995 lower bound `2^n - 1 + ⌈(2^n - 1)/(2n - 1)⌉`, neither of which is ever attained for `n ≥ 4`.
   - Concrete refutation of all five erroneous entries in Bass–Sudborough (2003) Table 1 (`n = 4..8`): `18 < f 4 ∧ 35 < f 5 ∧ 69 < f 6 ∧ 137 < f 7 ∧ 272 < f 8`.
3. **General Symmetric-Chain Construction & Kernel-Verified 81-Edge `Q_6` Witness (`grahamConstruction_valid`, `f_le_construction`, `q6_81_valid`, `q6_81_edgeCount`, `f_six_le_81`, `f_six_bounds`, `q6_beats_grahamConstruction`)**:
   - For every `n ≥ 1`, `grahamConstruction n` achieves `edgeCount (grahamConstruction n) = 2^n + C(n, ⌊n/2⌋) - 2`.
   - At `n = 6`, PatternBoost's explicit 81-edge subgraph `q6_81` is verified in Lean's pure kernel (`0` `native_decide`) to have `edgeCount q6_81 = 81` and diameter `6`, proving `f 6 ≤ 81` (`f_six_le_81`) and `f 6 < edgeCount (grahamConstruction 6)` (`82`); combined with the Theorem 1 lower bound `75 ≤ f 6` from `theorem1_concrete_values` (later sharpened to `76 ≤ f 6` in `SmallCertificates.lean`), this yields the earlier valid interval `75 ≤ f 6 ∧ f 6 ≤ 81` (`f_six_bounds`).
4. **Blocking-Vertex Lower Bound (`blocking_lower_bound`, `blocking_lower_bound_valid`, `q6_81_blocking_every_corner`)**:
   For every `n ≥ 1`, every corner `r : CubeVertex n`, and every spanning subgraph `G ≤ Q n` without isolated vertices, `2^n + C(n, ⌊n/2⌋) - 2 ≤ |E(G)| + blockingCount G r`. Consequently, `q6_81` has `1 ≤ blockingCount q6_81 r` from every one of the `64` corners `r` of `Q_6`.
5. **Exact Small Dimensions & Legacy Theorem 2 / Corollary 3.1 (`f_two_eq_four`, `f_three_eq_nine`, `f_four_eq_twenty`, `f_five_bounds`, `corollary31`, `f_seven_ge_148`)**:
   Full formalization of `f 2 = 4`, `f 3 = 9`, `f 4 = 20`, `39 ≤ f 5 ≤ 40` (current Theorem 9), and the earlier valid bound `148 ≤ f 7` via `corollary31` (`n ≥ 4`, later sharpened to `150 ≤ f 7` in `Seven.lean`).
6. **Global Thin-Levels Cap, Earlier Local `n = 8` Cap `f(8) ≥ 292`, and `3/2` Asymptotic Second Term (legacy Theorem 4 / Lemma 6 / Theorem 5; `lemma4_ball_cap`, `theorem4_thin_levels`, `f_ten_ge_1137`, `lemma6_psi_ge_124`, `f_eight_ge_292`, `theorem5_asymptotic_three_halves`)**:
   - For valid spanning subgraphs of `Q n` with `n ≥ 2`, exact vertex-potential conservation `∑_w ψ(w) = 2^n ((n - 1) t - (2^n - 2n))` (`sum_psi`), ball-deficit decomposition `δ(w) = ∑_{k<n} g_k(w)` (`distGap_eq_sum_ballGap`), and thin-levels Theorem 4 (`2 t Δ(n, 2 + 2t) ≤ 2^n ((n - 1) t - (2^n - 2n))`).
   - Local level-2 branching bound `|S_2(w)| ≤ (n - 1)|S_1(w)|` and explicit dual certificate proving `ψ(w) ≥ 124` at every vertex of positive degree excess in any valid spanning subgraph of `Q_8` (`lemma6_psi_ge_124`), ruling out `291` edges (`no_valid_q8_291_edges`) and establishing the earlier valid bound `292 ≤ f 8` (`f_eight_ge_292`; later sharpened to `294 ≤ f 8` in `SmallCertificates.lean`).
   - Algebraic second-moment Chebyshev proof (`sum_centered_hamming_sq`, `chebyshev_hammingBall_tail`, `ballCapDelta_lower_of_j0`) that `liminf_{n → ∞} (f(n) - 2^n)(n - 1) / 2^n ≥ 3/2` unconditionally over `ℚ` (`theorem5_asymptotic_three_halves`). For `n ≥ 2`, the normalized excess `(b - 2^n)(n - 1)/2^n` is below `1/2` for the 1995 and 2019 bounds `b` and at least `1 - 2n/2^n` for the bound in Theorem 1.
7. **Parity Balls, Half-Step Chain, Antipodal Pair Conservation, Strengthened Small Certificates (`76, 150, 294`), and `n = 9..32` Ladder (`lemma7_parityBall_le`, `lemma17_dist_parity_excess`, `lemma18_half_step`, `lemma19_halfStepChain_le`, `lemma20_antipodal_identity`, `antipodal_cap`, `theorem13_capped_floor`, `theorem14_from_cert`, `DraftThree.six`, `DraftThree.eight`, `DraftThree.seven_ge_150`, `f_nine_ge_580` .. `f_thirtytwo_ge_4454492243`)**:
   - For a valid spanning subgraph of `Q n` with `n ≥ 2` and any root `w`, parity-ball inequalities (`0 ≤ pg_k(w)`, `pg_{n-1}(w) = pg_n(w) = 0`), distance-parity excess conservation `∑_{d_G(w,u) ≡ r} x_u = t` for each parity `r ∈ {0, 1}` (`lemma17_dist_parity_excess`), and the half-step bound `P_k(w) - P_{k-1}(w) ≤ t + 1` for `1 ≤ k ≤ n` (`lemma18_half_step`).
   - For a valid spanning subgraph of `Q n` with `n ≥ 2` and every root `w`, exact antipodal pair conservation `M(w) + M(w̄) + ∑_v x_v (η_w(v) / 2) = μ` (`lemma20_antipodal_identity_div2`), giving the pointwise cap `0 ≤ M(w) ≤ μ` (`antipodal_cap`).
   - Antipodal-capped recipe floor (`theorem13_capped_floor`), certified verifier (`theorem14_from_cert`), and kernel-verified lower bounds across all `24` dimensions `n = 9..32`: `f 9 ≥ 580`, `f 10 ≥ 1147`, `f 11 ≥ 2271`, `f 12 ≥ 4503`, `f 13 ≥ 8941`, `f 14 ≥ 17753`, `f 15 ≥ 35327`, `f 16 ≥ 70357`, ..., `f 32 ≥ 4454492243`.

## File Layout

- `Hypercube.lean` — Root library file re-exporting all seven modules.
- `Hypercube/Defs.lean` (`82` public theorems/lemmas) — Faithful definitions (`CubeVertex`, `Q`, `IsValidSpanningSubgraph`, `edgeCount`, `f`), diameter equivalence, cube geometry, minimum degree (`two_le_degree`), bipartite excess balance (`sum_excess_part`), and exact BFS level identities (`part_a`–`part_d`).
- `Hypercube/Theorem1.lean` (`21` public theorems/lemmas) — BFS growth bound, local excess inequality `L_n`, Hamming-ball pairing identity, Theorem 1 (all forms), strict improvement over the 1995 lower bound and refutation of Bass–Sudborough Table 1, and Corollary 3.1 (`f(7) ≥ 148`).
- `Hypercube/Construction.lean` (`35` public theorems/lemmas) — General prefix-sum symmetric-chain construction `grahamConstruction n`, validity proof, exact edge count `2^n + C(n, ⌊n/2⌋) - 2`, and `f_le_construction`.
- `Hypercube/SmallDims.lean` (`8` public theorems/lemmas) — Exact `f(2) = 4`, `f(3) = 9`, proof of `f(4) = 20`, and Theorem 2 `f(5) ≥ 39` (`39 ≤ f(5) ≤ 40`).
- `Hypercube/StrongerBounds.lean` (`91` public theorems/lemmas) — Explicit 81-edge `Q_6` witness (`f(6) ≤ 81`), blocking-vertex lower bound, thin-levels Theorem 4, local cap `f(8) ≥ 292`, unconditional `3/2` asymptotic Theorem 5, parity-ball / half-step / antipodal-cap theory (Lemmas 7, 17, 18, 19, 20 & Theorem 13), and Theorem 14 concrete bounds for `n = 9..32`.
- `Hypercube/SmallCertificates.lean` (`5` public theorems) — Kernel-checked antipodal-cap certificates `f(4) ≥ 20`, `f(5) ≥ 39`, `f(6) ≥ 76`, `f(7) ≥ 148` and `f(8) ≥ 294`.
- `Hypercube/Seven.lean` (`1` public theorem) — Three-radius dimension-7 bound `f(7) ≥ 150`.
- `Hypercube/Sanity.lean` — Hypothesis-satisfiability witnesses for the compared theorems and affirmative/negative calibration tests of the library definitions that `Solution.lean` proves equal to the Challenge definitions.
- `Hypercube/fidelity.json` — Statement-fidelity claim-mapping ledger, hypothesis-satisfiability witness references, and domain/quantifier signoffs mapping the 16 compared claims.
- `Hypercube/Verify.lean` (`243` `#print axioms` checks) — Kernel axiom audit on each explicitly listed public theorem and lemma of the library (compiler-generated auxiliary theorems and `Sanity.lean` witnesses are not separately queried).
- `Hypercube/receipt.json` — Fail-closed verification receipt produced by the automated Lean kernel gate.

## Theorem-to-Lean Mapping

| English statement | Lean declaration | Module |
|---|---|---|
| Hypercube `Q n`, validity predicate, edge count, and `f n` | `CubeVertex`, `Q`, `IsValidSpanningSubgraph`, `edgeCount`, `f` | `Defs.lean` |
| Validity equivalence with `G ≤ Q n ∧ G.ediam = n`, and hypothesis-satisfiability (`Q n` has diameter `n`) | `isValidSpanningSubgraph_iff_ediam`, `Q_valid`, `Q_ediam` | `Defs.lean` |
| Exact BFS level identities (`part_a`, `part_b`, `part_c`, `part_d`) | `part_a`, `part_b`, `part_c`, `part_d` | `Defs.lean` |
| **Theorem 1** (`n ≥ 2`): `(n - 1)(|E(G)| - 2^n) ≥ 2^n - 2n` and ceiling forms | `theorem1_lower_bound`, `theorem1_f_lower_bound_nat`, `theorem1_f_lower_bound` | `Theorem1.lean` |
| **1995 & 2019 bounds beaten for `n ≥ 4`**, and **Bass–Sudborough Table 1 refuted (`n = 4..8`)** | `theorem1_beats_1995`, `not_attained_1995`, `bound2019_lt_f`, `bass_sudborough_table_refuted` | `Theorem1.lean`, `StrongerBounds.lean` |
| **Legacy Corollary 3.1** (`n ≥ 4` and `(n-1) ∣ (2^n - 2n)` adds `+1`) and earlier bound `f(7) ≥ 148` (sharpened to `150` in `Seven.lean`) | `corollary31`, `f_seven_ge_148` | `Theorem1.lean` |
| **General symmetric-chain construction** (current Prop. 4): `f(n) ≤ 2^n + C(n, ⌊n/2⌋) - 2` (`n ≥ 1`) | `grahamConstruction_valid`, `grahamConstruction_edgeCount`, `f_le_construction` | `Construction.lean` |
| Exact `f(2) = 4`, `f(3) = 9`, `f(4) = 20` (Prop. 8), and **legacy Theorem 2 / current Theorem 9 (`39 ≤ f(5) ≤ 40`)** | `f_two_eq_four`, `f_three_eq_nine`, `f_four_eq_twenty`, `f_five_bounds` | `SmallDims.lean` |
| **Explicit 81-edge witness on `Q_6`** (Prop. 10): `f(6) ≤ 81 < 82` (paired in `f_six_bounds` with the earlier Theorem 1 lower bound `75 ≤ f(6)` from `theorem1_concrete_values`, sharpened to `76` in `SmallCertificates.lean`) | `q6_81`, `q6_81_valid`, `q6_81_edgeCount`, `f_six_le_81`, `f_six_bounds`, `q6_beats_grahamConstruction` | `StrongerBounds.lean` |
| **Blocking-vertex lower bound** (Prop. 7) for `n ≥ 1`, valid `G` with decidable adjacency and every corner `r`: `2^n + C(n, ⌊n/2⌋) - 2 ≤ |E(G)| + β_r(G)` | `blocking_lower_bound`, `blocking_lower_bound_valid`, `q6_81_blocking_every_corner` | `StrongerBounds.lean` |
| **Legacy Theorem 4 (Thin Levels)** & earlier bound `f(10) ≥ 1137` (Lemma 4 & Theorem 4; current Lemma 5 is `sum_psi`) | `sum_psi`, `distGap_eq_sum_ballGap`, `lemma4_ball_cap`, `theorem4_thin_levels`, `f_ten_ge_1137` | `StrongerBounds.lean` |
| **Earlier Local Level Cap `f(8) ≥ 292`** (legacy Lemma 6 & Theorem 6; sharpened to `294` in `SmallCertificates.lean`) | `levelTwo_le_branch`, `lemma6_psi_ge_124`, `no_valid_q8_291_edges`, `f_eight_ge_292` | `StrongerBounds.lean` |
| **Legacy Theorem 5 / current Theorem 3 (`3/2` Asymptotic Second Term)**: `liminf (f(n) - 2^n)(n - 1)/2^n ≥ 3/2` | `bound1995_second_term_lt_half`, `theorem1_second_term_lower`, `sum_centered_hamming_sq`, `theorem5_asymptotic_three_halves` | `StrongerBounds.lean` |
| **Legacy Lemma 7 (Parity Balls)** & exact parity-gap decompositions | `lemma7_parityBall_le`, `lemma7_parityBall_eq_top`, `distGap_eq_sum_parityGap`, `levelSet_card_eq_parityGap` | `StrongerBounds.lean` |
| **Legacy Lemma 17 (Distance-Parity Excess Split)** & **Lemmas 18–19 (Half-Step Chain)** | `lemma17_dist_parity_excess`, `lemma18_half_step`, `lemma18_parityGap_step`, `lemma19_halfStepChain_le` | `StrongerBounds.lean` |
| **Legacy Lemma 20 / current Theorem 6 (Antipodal Pair Identity & Cap `0 ≤ M(w) ≤ μ` for valid `G`, `n ≥ 2` and every `w`)** | `lemma20_antipodal_identity`, `lemma20_antipodal_identity_div2`, `antipodal_cap` | `StrongerBounds.lean` |
| **Legacy Theorem 13 (Antipodal-Capped Recipe Floor)** & **Legacy Theorem 14 / current Theorem 11 & Prop. 12 bridge (`n = 9..32` Ladder)** | `recipe_weightedExtra_lower_bound`, `theorem13_capped_floor`, `theorem14_from_cert`, `f_nine_ge_580` .. `f_thirtytwo_ge_4454492243`, `theorem14_bounds_17_to_32` | `StrongerBounds.lean` |
| **Current small-cube certificates** (Prop. 12 instances): `f(4) ≥ 20`, `f(5) ≥ 39`, `f(6) ≥ 76`, `f(7) ≥ 148`, `f(8) ≥ 294` | `DraftThree.four`, `DraftThree.five`, `DraftThree.six`, `DraftThree.seven`, `DraftThree.eight` | `SmallCertificates.lean` |
| **Three-radius dimension-7 bound** (current Prop. 13): `f(7) ≥ 150` | `DraftThree.seven_ge_150` | `Seven.lean` |

## Trust Boundary

- **Axioms**: Every theorem depends ONLY on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Zero unproved hypotheses or domain truncations**: All theorems hold unconditionally over the true mathematical objects (`SimpleGraph (Fin n → Bool)`, `hammingDist`, `SimpleGraph.edist`, `SimpleGraph.ediam`, `edgeFinset.card`, `sInf`).
- **Scope note**: Deciding whether `f(5) = 39` or `f(5) = 40` remains open; the completed exhaustive external C++ enumeration of the 30 isomorphism classes of 20-edge valid subgraphs of `Q_4` up to cube automorphism resides outside this Lean library.
