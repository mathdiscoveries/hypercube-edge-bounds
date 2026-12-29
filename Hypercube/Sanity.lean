/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Solution
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sanity checks for the hypercube Challenge surface

Pure-kernel checks of the trusted definitions in `Challenge.lean`:

* hypothesis-satisfiability witnesses for the nine compared theorems that have
  hypotheses; the other seven have none (for `no_valid_q4_nineteen_edges`, whose
  conclusion is `False`, the witness covers every hypothesis except the 19-edge
  count that the theorem refutes);
* definition calibration tests, each with an affirmative and a negative
  statement: `CubeVertex n` has `2^n` elements; `Q n` joins exactly the
  vertex pairs at Hamming distance one; `IsValidSpanningSubgraph` requires
  both `G ≤ Q n` and connectivity within distance `n`; `edgeCount` counts
  undirected edges (not darts); and `f 0 = 0`, `f 1 = 1`, so `f` is the
  minimum over valid graphs only (the empty graph on two vertices is not
  valid);
* affirmative and negative tests of the potential, blocking-vertex and
  certificate definitions, on the empty and complete graphs on the vertices of `Q 2` and on small numerals;
* library witnesses: closed instances of six compared theorems
  (`not_attained_1995`, `f_le_construction`, `sum_psi`,
  `lemma20_antipodal_identity_div2`, `blocking_lower_bound_valid`,
  `theorem14_from_cert`), each meeting every hypothesis.
-/

@[expose] public section

namespace HypercubeChallenge

section NonVacuityWitnesses

/-- The hypothesis `2 ≤ n` of `theorem1_f_lower_bound_nat` is satisfiable. -/
theorem theorem1_f_lower_bound_nat_nonvacuous : ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

/-- The hypothesis `0 < ε` of `theorem5_asymptotic_three_halves` is satisfiable. -/
theorem theorem5_asymptotic_three_halves_nonvacuous :
    ∃ (ε : ℚ) (_ : 0 < ε), True :=
  ⟨1, one_pos, trivial⟩

/-- The hypothesis `4 ≤ n` of `not_attained_1995` is satisfiable. -/
theorem not_attained_1995_nonvacuous : ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

/-- The hypothesis `1 ≤ n` of `f_le_construction` is satisfiable. -/
theorem f_le_construction_nonvacuous : ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

/-- `Q n` is a valid spanning subgraph of itself. -/
theorem sanity_Q_valid (n : ℕ) : IsValidSpanningSubgraph n (Q n) :=
  Hypercube.Q_valid n

/-- The hypotheses of `sum_psi` hold for `n = 2` and `G = Q 2`. -/
theorem sum_psi_nonvacuous :
    ∃ (n : ℕ) (G : SimpleGraph (CubeVertex n)) (_ : 2 ≤ n)
      (_ : IsValidSpanningSubgraph n G), True :=
  ⟨2, Q 2, le_rfl, sanity_Q_valid 2, trivial⟩

/-- The hypotheses of `lemma20_antipodal_identity_div2` hold for `n = 2` and `G = Q 2`. -/
theorem lemma20_antipodal_identity_div2_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (CubeVertex n))
      (_ : IsValidSpanningSubgraph n G) (_ : CubeVertex n), True :=
  ⟨2, le_rfl, Q 2, sanity_Q_valid 2, ![false, false], trivial⟩

open scoped Classical in
/-- The hypotheses of `blocking_lower_bound_valid` hold for `n = 2` and `G = Q 2`. -/
theorem blocking_lower_bound_valid_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (CubeVertex n)) (_ : DecidableRel G.Adj)
      (_ : IsValidSpanningSubgraph n G) (_ : CubeVertex n), True :=
  ⟨2, one_le_two, Q 2, inferInstance, sanity_Q_valid 2, ![false, false], trivial⟩

/-- The certificate hypothesis of `theorem14_from_cert` holds at `(6, 11, 54)`. -/
theorem theorem14_from_cert_nonvacuous :
    ∃ (n t3 : ℕ) (P : ℤ) (_ : Hypercube.capCertOk n t3 P = true), True :=
  ⟨6, 11, 54, by decide, trivial⟩

/-- The validity hypothesis of `no_valid_q4_nineteen_edges` is satisfiable; its
edge-count hypothesis is the one the theorem refutes. -/
theorem no_valid_q4_nineteen_edges_nonvacuous :
    ∃ (G : SimpleGraph (CubeVertex 4)) (_ : IsValidSpanningSubgraph 4 G), True :=
  ⟨Q 4, sanity_Q_valid 4, trivial⟩

end NonVacuityWitnesses

end HypercubeChallenge

/-!
The tests below use the library definitions in `namespace Hypercube`.
`Solution.lean` relates these to the definitions in `HypercubeChallenge`.
For example, `f_eq` uses `rfl`, while `fastChoose_eq` and `allRange_eq`
use recursion and `capCertOk_eq` uses auxiliary equalities.
-/

namespace Hypercube

section DefinitionTests

/-- `CubeVertex 3` has `2^3 = 8` elements. -/
theorem sanity_CubeVertex_card : Fintype.card (CubeVertex 3) = 8 := by
  simp [CubeVertex]

/-- `CubeVertex 3` is not the set of `3` coordinates. -/
theorem sanity_CubeVertex_card_ne_coords : Fintype.card (CubeVertex 3) ≠ 3 := by
  simp [CubeVertex]

/-- Vertices at Hamming distance one are adjacent in `Q 2`. -/
theorem sanity_Q_adj : (Q 2).Adj ![false, false] ![true, false] := by
  show hammingDist _ _ = 1
  decide

/-- Antipodal vertices of `Q 2` (Hamming distance two) are not adjacent. -/
theorem sanity_Q_not_adj_antipodal : ¬ (Q 2).Adj ![false, false] ![true, true] := by
  show ¬ hammingDist _ _ = 1
  decide

/-- Every two distinct vertices of `Q 1` are adjacent. -/
theorem sanity_Q_one_adj_of_ne {u v : CubeVertex 1} (h : u ≠ v) : (Q 1).Adj u v := by
  show hammingDist u v = 1
  have h1 : hammingDist u v ≤ 1 := by
    simpa using hammingDist_le_card_fintype (x := u) (y := v)
  have h2 : 0 < hammingDist u v := hammingDist_pos.2 h
  omega

/-- The complete graph on the two vertices of `Q 1` is a valid spanning subgraph. -/
theorem sanity_IsValidSpanningSubgraph_top_one :
    IsValidSpanningSubgraph 1 (⊤ : SimpleGraph (CubeVertex 1)) := by
  refine ⟨fun u v huv => sanity_Q_one_adj_of_ne huv, fun u v => ?_⟩
  by_cases h : u = v
  · subst h
    exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
  · have hadj : (⊤ : SimpleGraph (CubeVertex 1)).Adj u v := h
    exact ⟨hadj.reachable, (SimpleGraph.edist_le hadj.toWalk).trans (by simp)⟩

/-- The complete graph on `CubeVertex 2` is not valid: it uses the diagonals,
which are not edges of `Q 2`. -/
theorem sanity_IsValidSpanningSubgraph_top_two :
    ¬ IsValidSpanningSubgraph 2 (⊤ : SimpleGraph (CubeVertex 2)) := by
  intro h
  have hne : (![false, false] : CubeVertex 2) ≠ ![true, true] := by
    intro he
    simpa using congrFun he 0
  exact sanity_Q_not_adj_antipodal (h.1 hne)

/-- The empty graph on the two vertices of `Q 1` is not valid: it is disconnected. -/
theorem sanity_IsValidSpanningSubgraph_bot_one :
    ¬ IsValidSpanningSubgraph 1 (⊥ : SimpleGraph (CubeVertex 1)) := by
  intro h
  have he := SimpleGraph.reachable_bot.1 (h.2 ![false] ![true]).1
  simpa using congrFun he 0

/-- `edgeCount` counts the `C(4, 2) = 6` undirected edges of the complete graph
on `CubeVertex 2`. -/
theorem sanity_edgeCount_top : edgeCount (⊤ : SimpleGraph (CubeVertex 2)) = 6 := by
  simp [edgeCount, CubeVertex]
  decide

/-- `edgeCount` does not count darts (ordered pairs). -/
theorem sanity_edgeCount_top_ne_darts :
    edgeCount (⊤ : SimpleGraph (CubeVertex 2)) ≠ 12 := by
  rw [sanity_edgeCount_top]
  decide

/-- `f 0 = 0`: the one-vertex cube needs no edges. -/
theorem sanity_f_zero : f 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨⊥, inferInstance, ⟨bot_le, fun u v => ?_⟩, by simp [edgeCount]⟩
  have huv : u = v := Subsingleton.elim u v
  subst huv
  exact ⟨SimpleGraph.Reachable.refl u, by simp⟩

/-- `f 1 ≠ 0`: the minimum is over valid graphs only, and the empty graph on
the two vertices of `Q 1` is not valid. -/
theorem sanity_f_one_ne_zero : f 1 ≠ 0 := by
  have hne : ({e : ℕ | ∃ (G : SimpleGraph (CubeVertex 1)) (_ : DecidableRel G.Adj),
      IsValidSpanningSubgraph 1 G ∧ edgeCount G = e}).Nonempty :=
    ⟨_, ⊤, inferInstance, sanity_IsValidSpanningSubgraph_top_one, rfl⟩
  obtain ⟨G, inst, hG, hcount⟩ := Nat.sInf_mem hne
  intro h0
  have hc : edgeCount G = 0 := hcount.trans h0
  have hbot : G = ⊥ := by
    have : G.edgeFinset = ∅ := Finset.card_eq_zero.1 hc
    exact SimpleGraph.edgeFinset_eq_empty.1 this
  subst hbot
  exact sanity_IsValidSpanningSubgraph_bot_one hG

/-- `f 1 = 1`: `Q 1` is a single edge. -/
theorem sanity_f_one : f 1 = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨⊤, inferInstance, sanity_IsValidSpanningSubgraph_top_one, ?_⟩)
    (Nat.one_le_iff_ne_zero.2 sanity_f_one_ne_zero)
  simp [edgeCount, CubeVertex]
  decide

end DefinitionTests

section PotentialAndCertificateTests

/-- The antipode flips every coordinate. -/
theorem sanity_antipode : antipode ![false, true] = ![true, false] := by decide

/-- The antipode differs from the vertex itself. -/
theorem sanity_antipode_ne : antipode ![false, true] ≠ ![false, true] := by decide

/-- In the empty graph every vertex has degree excess `0 - 2`. -/
theorem sanity_excess_bot (u : CubeVertex 2) :
    excess (⊥ : SimpleGraph (CubeVertex 2)) u = -2 := by
  simp [excess]

/-- In the complete graph on `4` vertices every vertex has degree excess `3 - 2`. -/
theorem sanity_excess_top (u : CubeVertex 2) :
    excess (⊤ : SimpleGraph (CubeVertex 2)) u = 1 := by
  have h : ((⊤ : SimpleGraph (CubeVertex 2)).neighborSet u).ncard = 3 := by
    rw [SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton]
    simp [CubeVertex, Nat.card_eq_fintype_card]
  simp [excess, h]

/-- The empty graph on `4` vertices has edge excess `0 - 4`. -/
theorem sanity_edgeExcess_bot :
    edgeExcess (⊥ : SimpleGraph (CubeVertex 2)) = -4 := by
  simp [edgeExcess]

/-- `edgeExcess` subtracts the number of vertices: it is not the edge count. -/
theorem sanity_edgeExcess_bot_ne_edges :
    edgeExcess (⊥ : SimpleGraph (CubeVertex 2)) ≠ 0 := by
  rw [sanity_edgeExcess_bot]
  decide

/-- Distances from a vertex of the complete graph on `4` vertices add up to `3`. -/
theorem sanity_distSum_top (w : CubeVertex 2) :
    distSum (⊤ : SimpleGraph (CubeVertex 2)) w = 3 := by
  revert w
  simp only [distSum, SimpleGraph.dist_top]
  decide

/-- The Hamming distances from the root in the 2-cube sum to `4`, so the gap here is `3 - 4`. -/
theorem sanity_distGap_top (w : CubeVertex 2) :
    distGap (⊤ : SimpleGraph (CubeVertex 2)) w = -1 := by
  rw [distGap, sanity_distSum_top]
  norm_num

/-- The level at distance `1` from `v` in the complete graph omits `v`. -/
theorem sanity_levelSet_top (v : CubeVertex 2) :
    v ∉ levelSet (⊤ : SimpleGraph (CubeVertex 2)) v 1 := by
  simp [levelSet]

/-- The level at distance `1` from `v` in the complete graph holds every other vertex. -/
theorem sanity_mem_levelSet_top {u v : CubeVertex 2} (h : v ≠ u) :
    u ∈ levelSet (⊤ : SimpleGraph (CubeVertex 2)) v 1 := by
  simp [levelSet, SimpleGraph.dist_top, h]

/-- In the empty graph, `(1,0)` is blocking relative to `(0,0)`. -/
theorem sanity_isBlockingVertex_bot :
    isBlockingVertex (⊥ : SimpleGraph (CubeVertex 2)) ![false, false] ![true, false] := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨⟨w, hw, -⟩, -⟩
  exact hw

/-- The corner `r` itself is never blocking. -/
theorem sanity_not_isBlockingVertex_corner {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (r : CubeVertex n) : ¬ isBlockingVertex G r r :=
  fun h => h.1 rfl

/-- The antipode of `r` is never blocking. -/
theorem sanity_not_isBlockingVertex_antipode {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (r : CubeVertex n) : ¬ isBlockingVertex G r (antipode r) :=
  fun h => h.2.1 rfl

/-- The 1995 lower bound at `n = 4` is `15 + ⌈15 / 7⌉ = 18`. -/
theorem sanity_bound1995_four : bound1995 4 = 18 := by
  have h : ⌈((2 : ℚ) ^ 4 - 1) / (2 * ((4 : ℕ) : ℚ) - 1)⌉ = 3 := by
    rw [Int.ceil_eq_iff]
    norm_num
  rw [bound1995, h]
  norm_num

/-- `fastChoose` computes binomial coefficients. -/
theorem sanity_fastChoose : fastChoose 6 3 = Nat.choose 6 3 := by decide

/-- The certificate checker accepts the `n = 6` certificate behind `76 ≤ f 6`. -/
theorem sanity_capCertOk_six : capCertOk 6 11 54 = true := by decide

/-- The checker rejects the same slope at `t3 = 17`, which would contradict `f 6 ≤ 81`. -/
theorem sanity_capCertOk_six_reject : capCertOk 6 17 54 ≠ true := by decide

/-- On the empty graph no vertex is a parent, so the four vertices at (default)
distance `0` contribute `0 - 1` each. -/
theorem sanity_extraParents_bot (v : CubeVertex 2) :
    extraParents (⊥ : SimpleGraph (CubeVertex 2)) v 0 = -4 := by
  simp [extraParents, levelSet, parentCount, SimpleGraph.dist_bot, CubeVertex]

/-- `extraParents` subtracts one per vertex of the level. -/
theorem sanity_extraParents_bot_ne (v : CubeVertex 2) :
    extraParents (⊥ : SimpleGraph (CubeVertex 2)) v 0 ≠ 0 := by
  rw [sanity_extraParents_bot]; decide

/-- In the complete graph `v` is the only parent of another vertex at level `1`. -/
theorem sanity_parentCount_top {u v : CubeVertex 2} (h : u ≠ v) :
    parentCount (⊤ : SimpleGraph (CubeVertex 2)) v 1 u = 1 := by
  have hs : {w | (⊤ : SimpleGraph (CubeVertex 2)).Adj u w ∧
      (⊤ : SimpleGraph (CubeVertex 2)).dist v w + 1 = 1} = {v} := by
    ext w
    by_cases hw : v = w
    · subst hw; simp [h]
    · simp [SimpleGraph.dist_top, hw, Ne.symm hw]
  rw [parentCount, hs, Set.ncard_singleton]

/-- `parentCount` does not count every neighbour (there are `3`). -/
theorem sanity_parentCount_top_ne {u v : CubeVertex 2} (h : u ≠ v) :
    parentCount (⊤ : SimpleGraph (CubeVertex 2)) v 1 u ≠ 3 := by
  rw [sanity_parentCount_top h]; decide

/-- `excess` subtracts two from the degree: it is not the degree `3`. -/
theorem sanity_excess_top_ne_degree (u : CubeVertex 2) :
    excess (⊤ : SimpleGraph (CubeVertex 2)) u ≠ 3 := by
  rw [sanity_excess_top]; decide

/-- All four vertices enter the sum, with the root contributing zero. -/
theorem sanity_distSum_top_ne (w : CubeVertex 2) :
    distSum (⊤ : SimpleGraph (CubeVertex 2)) w ≠ 4 := by
  rw [sanity_distSum_top]; decide

/-- `distGap` can be negative outside the valid graphs. -/
theorem sanity_distGap_top_ne (w : CubeVertex 2) :
    distGap (⊤ : SimpleGraph (CubeVertex 2)) w ≠ 0 := by
  rw [sanity_distGap_top]; decide

/-- For `n = 2` no level `2 ≤ j < n` exists, so `weightedExtra` is an empty sum. -/
theorem sanity_weightedExtra_two (G : SimpleGraph (CubeVertex 2)) (v : CubeVertex 2) :
    weightedExtra G v = 0 := by
  simp [weightedExtra]

/-- `weightedExtra` skips level `0`, whose extra-parent sum on the empty graph is `-4`. -/
theorem sanity_weightedExtra_ne_level_zero (v : CubeVertex 2) :
    weightedExtra (⊥ : SimpleGraph (CubeVertex 2)) v ≠
      extraParents (⊥ : SimpleGraph (CubeVertex 2)) v 0 := by
  rw [sanity_weightedExtra_two, sanity_extraParents_bot]; decide

/-- `psi` on the complete graph on four vertices is `1 * (-1) + 2 * 0`. -/
theorem sanity_psi_top (w : CubeVertex 2) :
    psi (⊤ : SimpleGraph (CubeVertex 2)) w = -1 := by
  rw [psi, sanity_excess_top, sanity_distGap_top, sanity_weightedExtra_two]; norm_num

/-- `psi` is not the distance term taken with the opposite sign. -/
theorem sanity_psi_top_ne (w : CubeVertex 2) :
    psi (⊤ : SimpleGraph (CubeVertex 2)) w ≠ 1 := by
  rw [sanity_psi_top]; decide

/-- `meanPsi` at the empty graph on four vertices is `1 * (-4) - (4 - 4)`. -/
theorem sanity_meanPsi_bot : meanPsi 2 (⊥ : SimpleGraph (CubeVertex 2)) = -4 := by
  rw [meanPsi, sanity_edgeExcess_bot]; norm_num

/-- `meanPsi` is not zero at a graph whose edge excess is not zero. -/
theorem sanity_meanPsi_bot_ne : meanPsi 2 (⊥ : SimpleGraph (CubeVertex 2)) ≠ 0 := by
  rw [sanity_meanPsi_bot]; decide

/-- In the complete graph a vertex other than `w` and its antipode has detour `1 + 1 - 2`. -/
theorem sanity_antipodalDetour_top :
    antipodalDetour (⊤ : SimpleGraph (CubeVertex 2)) ![false, false] ![true, false] = 0 := by
  simp only [antipodalDetour, SimpleGraph.dist_top]
  decide

/-- At `w` itself the complete graph takes a diagonal, so the detour is `0 + 1 - 2`. -/
theorem sanity_antipodalDetour_top_self :
    antipodalDetour (⊤ : SimpleGraph (CubeVertex 2)) ![false, false] ![false, false] ≠ 0 := by
  simp only [antipodalDetour, SimpleGraph.dist_top]
  decide

/-- The complete graph gives `(1, 0)` a neighbour one step further from `(0, 0)`. -/
theorem sanity_hasUpNeighbor_top :
    hasUpNeighbor (⊤ : SimpleGraph (CubeVertex 2)) ![false, false] ![true, false] :=
  ⟨![true, true], by simp only [SimpleGraph.top_adj]; decide, by decide⟩

/-- The empty graph gives no up-neighbour. -/
theorem sanity_not_hasUpNeighbor_bot (r u : CubeVertex 2) :
    ¬ hasUpNeighbor (⊥ : SimpleGraph (CubeVertex 2)) r u := by
  rintro ⟨w, hw, -⟩
  exact hw

/-- The complete graph gives `(1, 0)` a neighbour one step nearer to `(0, 0)`. -/
theorem sanity_hasDownNeighbor_top :
    hasDownNeighbor (⊤ : SimpleGraph (CubeVertex 2)) ![false, false] ![true, false] :=
  ⟨![false, false], by simp only [SimpleGraph.top_adj]; decide, by decide⟩

/-- No vertex is nearer to `r` than `r` itself. -/
theorem sanity_not_hasDownNeighbor_self {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (r : CubeVertex n) : ¬ hasDownNeighbor G r r := by
  rintro ⟨w, -, hw⟩
  simp at hw

/-- `(1, 0)` has both kinds of neighbour in the complete graph, so it does not block. -/
theorem sanity_not_isBlockingVertex_top :
    ¬ isBlockingVertex (⊤ : SimpleGraph (CubeVertex 2)) ![false, false] ![true, false] :=
  fun h => h.2.2 ⟨sanity_hasUpNeighbor_top, sanity_hasDownNeighbor_top⟩

/-- The empty graph has a blocking vertex, so its blocking count is not zero. -/
theorem sanity_blockingCount_bot_ne_zero :
    blockingCount (⊥ : SimpleGraph (CubeVertex 2)) ![false, false] ≠ 0 := by
  rw [blockingCount]
  exact Set.ncard_ne_zero_of_mem (a := ![true, false]) sanity_isBlockingVertex_bot (Set.toFinite _)

/-- `bound1995` includes the ceiling term beyond `2 ^ n - 1`. -/
theorem sanity_bound1995_four_ne : bound1995 4 ≠ 15 := by
  rw [sanity_bound1995_four]; decide

/-- `fastChoose 6 3` is not the number `6 * 5 * 4` of ordered choices. -/
theorem sanity_fastChoose_ne : fastChoose 6 3 ≠ 120 := by decide

/-- Values of the first radius recipe: even and odd dimension. -/
theorem sanity_recipeF : recipeF 6 2 = 3 ∧ recipeF 5 3 = 4 := by decide

/-- The two radius recipes differ at `(6, 0)`. -/
theorem sanity_recipeF_ne_recipeH : recipeF 6 0 ≠ recipeH 6 0 := by decide

/-- Values of the second radius recipe. -/
theorem sanity_recipeH : recipeH 6 0 = 1 ∧ recipeH 6 4 = 4 := by decide

/-- `recipeH` is capped beyond the middle: it is not `m + 1` there. -/
theorem sanity_recipeH_ne : recipeH 6 4 ≠ 5 := by decide

/-- The filtered sum adds `g 1 + g 3` below `5` for the odd filter. -/
theorem sanity_sumFilterRange :
    sumFilterRange (fun m => decide (m % 2 = 1)) (fun m => (m : ℤ)) 5 = 4 := by decide

/-- The range of the filtered sum is half open. -/
theorem sanity_sumFilterRange_ne :
    sumFilterRange (fun _ => true) (fun m => (m : ℤ)) 5 ≠ 15 := by decide

/-- `allRange` tests every index below the bound. -/
theorem sanity_allRange : allRange (fun m => decide (m < 3)) 3 = true := by decide

/-- `allRange` fails when one index fails. -/
theorem sanity_allRange_ne : allRange (fun m => decide (m < 3)) 4 ≠ true := by decide

/-- Exactly one radius `m` of the right parity has `recipeH 6 m = 3`. -/
theorem sanity_recipeCountFast : recipeCountFast 6 (recipeH 6) 3 = 1 := by decide

/-- The count skips radii of the wrong parity: `recipeH 6 1 = 2` is not counted. -/
theorem sanity_recipeCountFast_ne : recipeCountFast 6 (recipeH 6) 2 ≠ 1 := by decide

/-- The half-cap constant at `n = 6`, `x = 1`. -/
theorem sanity_recipeHalfKFast : recipeHalfKFast 6 (recipeH 6) 1 = 9 := by decide

/-- The half-cap constant is not the uncorrected binomial sum `20 + 15`. -/
theorem sanity_recipeHalfKFast_ne : recipeHalfKFast 6 (recipeH 6) 1 ≠ 35 := by decide

/-- The chain sum with unit weights: `4 + 10 - 12 = 2`, then `0`, `0`. -/
theorem sanity_sumWeightedChainAux :
    sumWeightedChainAux 6 11 (fun _ => 1) 3 2 4 = 2 := by decide

/-- The weight is taken at the current index, here `2`. -/
theorem sanity_sumWeightedChainAux_ne :
    sumWeightedChainAux 6 11 (fun k => (k : ℤ)) 3 2 4 ≠ 2 := by decide

/-- The capped floor at `n = 6`, `α = 2`, `x = 1`, `t = 11`. -/
theorem sanity_cappedFloorFast : cappedFloorFast 6 (recipeH 6) 2 1 11 = 28 := by decide

/-- The slope `α` matters: `α = 0` gives `8`, not `28`. -/
theorem sanity_cappedFloorFast_ne : cappedFloorFast 6 (recipeH 6) 0 1 11 ≠ 28 := by decide

/-- The weights at `α = 2`, `x = 1` are all nonnegative. -/
theorem sanity_weightsNonnegBool : weightsNonnegBool 6 (recipeH 6) 2 1 = true := by decide

/-- At `x = 0` the weights fail the joint nonnegativity test. -/
theorem sanity_weightsNonnegBool_ne : weightsNonnegBool 6 (recipeH 6) 2 0 ≠ true := by decide

/-- The candidate `α = 2` covers excess `1` at `(t3, P) = (11, 54)`. -/
theorem sanity_candidateOk : candidateOk 6 (recipeH 6) 2 1 11 54 = true := by decide

/-- A negative `α` is never accepted. -/
theorem sanity_candidateOk_ne : candidateOk 6 (recipeH 6) (-1) 1 11 54 ≠ true := by decide

/-- Excess `2` is covered at `t3 = 11`. -/
theorem sanity_excessCoveredBool : excessCoveredBool 6 11 54 2 = true := by decide

/-- Excess `2` is not covered at `t3 = 17`. -/
theorem sanity_excessCoveredBool_ne : excessCoveredBool 6 17 54 2 ≠ true := by decide

end PotentialAndCertificateTests

section LibraryWitnesses

/-!
Closed instances of six compared theorems: each witness
applies the library theorem to concrete arguments that meet every
hypothesis (`Q n` is valid by `Q_valid`; the Theorem 14 certificate is the
`n = 6` one), so none of these hypotheses is unsatisfiable.
-/

/-- `not_attained_1995` at `n = 4`, where `4 ≤ n` holds. -/
theorem not_attained_1995_nonvacuous : bound1995 4 < (f 4 : ℤ) :=
  not_attained_1995 (n := 4) le_rfl

/-- `f_le_construction` at `n = 2`, where `1 ≤ n` holds. -/
theorem f_le_construction_nonvacuous : f 2 ≤ 2 ^ 2 + Nat.choose 2 (2 / 2) - 2 :=
  f_le_construction (n := 2) (by decide)

/-- `sum_psi` at `n = 2` for the valid graph `Q 2`. -/
theorem sum_psi_nonvacuous :
    ∑ w : CubeVertex 2, psi (Q 2) w =
      (2 : ℤ) ^ 2 * ((((2 : ℕ) : ℤ) - 1) * edgeExcess (Q 2) -
        ((2 : ℤ) ^ 2 - 2 * ((2 : ℕ) : ℤ))) :=
  sum_psi (n := 2) (G := Q 2) le_rfl (Q_valid 2)

/-- `lemma20_antipodal_identity_div2` at `n = 2`, `G = Q 2`, `w = (0, 0)`. -/
theorem lemma20_antipodal_identity_div2_nonvacuous :
    weightedExtra (Q 2) ![false, false] + weightedExtra (Q 2) (antipode ![false, false]) +
        ∑ v : CubeVertex 2,
          excess (Q 2) v * (antipodalDetour (Q 2) ![false, false] v / 2) =
      meanPsi 2 (Q 2) :=
  lemma20_antipodal_identity_div2 (n := 2) le_rfl (G := Q 2) (Q_valid 2) ![false, false]

/-- `blocking_lower_bound_valid` at `n = 2`, `G = Q 2`, `r = (0, 0)`. -/
theorem blocking_lower_bound_valid_nonvacuous :
    2 ^ 2 + Nat.choose 2 (2 / 2) - 2 ≤ edgeCount (Q 2) + blockingCount (Q 2) ![false, false] :=
  blocking_lower_bound_valid (n := 2) (by decide) (G := Q 2) (Q_valid 2) ![false, false]

/-- `theorem14_from_cert` at the `n = 6` certificate `(t3, P) = (11, 54)`. -/
theorem theorem14_from_cert_nonvacuous : 2 ^ 6 + 11 + 1 ≤ f 6 :=
  theorem14_from_cert 6 11 54 (by decide)

end LibraryWitnesses

end Hypercube
