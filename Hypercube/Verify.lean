/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Hypercube

/-!
# Axiom Verification Audit for `Hypercube`

Prints the Lean 4 kernel axioms used by each explicitly listed public theorem and lemma across
`Defs.lean`, `Theorem1.lean`, `Construction.lean`, `SmallDims.lean`, `StrongerBounds.lean`,
`SmallCertificates.lean`, and `Seven.lean`.
Compiler-generated auxiliary theorems (such as `*.eq_1`, `*.eq_def`, `*.congr_simp`)
are not separately queried.
A clean audit must show ONLY Lean's three standard logical axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- Definitions, cube geometry, and exact BFS-level identities (Defs.lean)
#print axioms Hypercube.edgeCount_eq_ncard
#print axioms Hypercube.bool_ne_not
#print axioms Hypercube.bool_not_eq_of_ne
#print axioms Hypercube.bool_flip_iff
#print axioms Hypercube.bool_ite_add
#print axioms Hypercube.hammingDist_eq_sum
#print axioms Hypercube.hammingWeight_eq_hammingDist
#print axioms Hypercube.antipode_antipode
#print axioms Hypercube.hammingDist_antipode_left
#print axioms Hypercube.hammingDist_antipode_right
#print axioms Hypercube.hammingDist_antipode_antipode
#print axioms Hypercube.hammingDist_antipode_self
#print axioms Hypercube.hammingWeight_antipode
#print axioms Hypercube.hammingDist_le_n
#print axioms Hypercube.exists_coord_of_hammingDist_eq_one
#print axioms Hypercube.hammingDist_step
#print axioms Hypercube.hammingDist_of_adj
#print axioms Hypercube.walk_length_parity
#print axioms Hypercube.flipAt_apply_self
#print axioms Hypercube.flipAt_apply_of_ne
#print axioms Hypercube.flipAt_flipAt
#print axioms Hypercube.hammingDist_flipAt
#print axioms Hypercube.hammingDist_flipAt_of_ne
#print axioms Hypercube.exists_walk_hamming
#print axioms Hypercube.Q_reachable
#print axioms Hypercube.hammingDist_le_edist
#print axioms Hypercube.n_le_ediam_of_le_Q
#print axioms Hypercube.isValidSpanningSubgraph_iff_ediam
#print axioms Hypercube.Q_valid
#print axioms Hypercube.Q_ediam
#print axioms Hypercube.f_set_nonempty
#print axioms Hypercube.f_le_of_valid
#print axioms Hypercube.le_f_of_forall_valid
#print axioms Hypercube.card_filter_half
#print axioms Hypercube.card_vertices
#print axioms Hypercube.card_hamming_parity
#print axioms Hypercube.card_hamming_sphere
#print axioms Hypercube.sum_hammingDist
#print axioms Hypercube.connected_of_ediam
#print axioms Hypercube.dist_le_of_ediam
#print axioms Hypercube.dist_hamming
#print axioms Hypercube.adj_levels
#print axioms Hypercube.exists_parent
#print axioms Hypercube.two_le_ncard_neighborSet
#print axioms Hypercube.ncard_neighborSet_eq_degree
#print axioms Hypercube.two_le_degree
#print axioms Hypercube.ncard_neighborSet_le_n
#print axioms Hypercube.excess_nonneg
#print axioms Hypercube.excess_le
#print axioms Hypercube.ncard_eq_sum
#print axioms Hypercube.mem_levelSet
#print axioms Hypercube.degree_split
#print axioms Hypercube.sum_child_eq
#print axioms Hypercube.level_step
#print axioms Hypercube.card_levelSet_zero
#print axioms Hypercube.levelSet_zero
#print axioms Hypercube.levelExcess_zero
#print axioms Hypercube.parentCount_zero
#print axioms Hypercube.extraParents_zero
#print axioms Hypercube.parentCount_one
#print axioms Hypercube.extraParents_one
#print axioms Hypercube.extraParents_nonneg
#print axioms Hypercube.levelSet_eq_empty
#print axioms Hypercube.levels_sum
#print axioms Hypercube.sum_levelExcess
#print axioms Hypercube.sum_ncard_neighborSet
#print axioms Hypercube.sum_excess
#print axioms Hypercube.sum_ncard_neighborSet_part
#print axioms Hypercube.sum_excess_part
#print axioms Hypercube.part_a
#print axioms Hypercube.Icc_eq_Ico
#print axioms Hypercube.part_b
#print axioms Hypercube.sum_K
#print axioms Hypercube.part_c
#print axioms Hypercube.weightedExtra_nonneg
#print axioms Hypercube.card_rSet_ge
#print axioms Hypercube.lSum_eq
#print axioms Hypercube.pow_eq_two_mul
#print axioms Hypercube.sum_half
#print axioms Hypercube.sum_hammingDist_int
#print axioms Hypercube.distGap_nonneg
#print axioms Hypercube.part_d

-- Theorem 1, strict improvement over 1995 bound, Bass–Sudborough Table 1 refutation, and Corollary 3.1 (Theorem1.lean)
#print axioms Hypercube.two_mul_le_two_pow
#print axioms Hypercube.two_mul_lt_two_pow
#print axioms Hypercube.four_mul_le_two_pow
#print axioms Hypercube.level_growth_bound
#print axioms Hypercube.local_excess_ineq
#print axioms Hypercube.Q_dist_eq_hammingDist
#print axioms Hypercube.card_hamming_ball
#print axioms Hypercube.hamming_ball_sum_identity
#print axioms Hypercube.theorem1_slack_bound
#print axioms Hypercube.two_pow_le_edgeSet_ncard
#print axioms Hypercube.theorem1_lower_bound
#print axioms Hypercube.theorem1_lower_bound_nat_ceil
#print axioms Hypercube.theorem1_lower_bound_ceil
#print axioms Hypercube.theorem1_f_lower_bound_nat
#print axioms Hypercube.theorem1_f_lower_bound
#print axioms Hypercube.theorem1_beats_1995
#print axioms Hypercube.not_attained_1995
#print axioms Hypercube.theorem1_concrete_values
#print axioms Hypercube.bass_sudborough_table_refuted
#print axioms Hypercube.corollary31
#print axioms Hypercube.f_seven_ge_148

-- General symmetric-chain upper-bound construction (Construction.lean)
#print axioms Hypercube.prefixSum_zero
#print axioms Hypercube.prefixSum_succ
#print axioms Hypercube.prefixSum_n
#print axioms Hypercube.prefixSum_flipAt_le
#print axioms Hypercube.prefixSum_flipAt_gt_of_false
#print axioms Hypercube.hammingWeight_flipAt_of_false
#print axioms Hypercube.hammingWeight_flipAt_of_true
#print axioms Hypercube.minPrefix_le
#print axioms Hypercube.minPrefix_nonpos
#print axioms Hypercube.minPositions_nonempty
#print axioms Hypercube.firstMin_le_n
#print axioms Hypercube.prefixSum_firstMin
#print axioms Hypercube.lastMin_le_n
#print axioms Hypercube.prefixSum_lastMin
#print axioms Hypercube.lastMin_lt_n_of_two_mul_weight_lt
#print axioms Hypercube.x_at_lastMin_eq_false
#print axioms Hypercube.minPrefix_upVertex
#print axioms Hypercube.firstMin_upVertex
#print axioms Hypercube.firstMin_pos_of_minPrefix_neg
#print axioms Hypercube.y_at_firstMin_sub_one_eq_true
#print axioms Hypercube.hammingDist_parentVertex
#print axioms Hypercube.hammingWeight_parentVertex
#print axioms Hypercube.parentVertex_upVertex
#print axioms Hypercube.grahamConstruction_le_Q
#print axioms Hypercube.exists_down_neighbor
#print axioms Hypercube.exists_up_neighbor
#print axioms Hypercube.exists_walk_to_zero
#print axioms Hypercube.exists_walk_to_ones
#print axioms Hypercube.grahamConstruction_valid
#print axioms Hypercube.grahamConstruction_edgeCount
#print axioms Hypercube.f_le_construction
#print axioms Hypercube.f_two_le_four
#print axioms Hypercube.f_three_le_nine
#print axioms Hypercube.f_four_le_twenty
#print axioms Hypercube.f_five_le_forty

-- Exact small dimensions f(2)=4, f(3)=9, f(4)=20 and Theorem 2 f(5)≥39 (SmallDims.lean)
#print axioms Hypercube.f_two_eq_four
#print axioms Hypercube.f_three_eq_nine
#print axioms Hypercube.no_valid_q4_nineteen_edges
#print axioms Hypercube.f_four_ge_twenty
#print axioms Hypercube.f_four_eq_twenty
#print axioms Hypercube.no_valid_q5_thirtyeight_edges
#print axioms Hypercube.f_five_ge_thirtynine
#print axioms Hypercube.f_five_bounds

-- Q_6 81-edge witness, blocking-vertex bound, thin levels, f(8)≥292, 3/2 asymptotic,
-- parity balls, half-step, and antipodal cap n=9..32 (StrongerBounds.lean)
#print axioms Hypercube.q6HasDir_symm
#print axioms Hypercube.q6_81_le_Q
#print axioms Hypercube.q6_81_edgeCount
#print axioms Hypercube.q6_81_valid
#print axioms Hypercube.f_six_le_81
#print axioms Hypercube.f_six_bounds
#print axioms Hypercube.grahamConstruction_six_edgeCount
#print axioms Hypercube.q6_beats_grahamConstruction
#print axioms Hypercube.blocking_lower_bound
#print axioms Hypercube.blocking_lower_bound_valid
#print axioms Hypercube.q6_81_blocking_every_corner
#print axioms Hypercube.psi_nonneg
#print axioms Hypercube.sum_psi
#print axioms Hypercube.graphBallCard_eq_filter
#print axioms Hypercube.ballGap_nonneg
#print axioms Hypercube.distGap_eq_sum_ballGap
#print axioms Hypercube.ballCapBeta_le_hammingBallSize
#print axioms Hypercube.ballCapDelta_nonneg
#print axioms Hypercube.lemma4_ball_cap
#print axioms Hypercube.level_card_le_two_add_two_edgeExcess
#print axioms Hypercube.theorem4_thin_levels
#print axioms Hypercube.f_ten_ge_1137
#print axioms Hypercube.card_levelSet_one
#print axioms Hypercube.levelTwo_le_branch
#print axioms Hypercube.ballExcess_mono
#print axioms Hypercube.lemma6_psi_ge_124
#print axioms Hypercube.no_valid_q8_291_edges
#print axioms Hypercube.f_eight_ge_292
#print axioms Hypercube.bound2019_le_bound1995
#print axioms Hypercube.bound2019_lt_f
#print axioms Hypercube.bound1995_second_term_lt_half
#print axioms Hypercube.theorem1_second_term_lower
#print axioms Hypercube.sum_centered_hamming_sq
#print axioms Hypercube.chebyshev_hammingBall_tail
#print axioms Hypercube.hammingBall_upper_tail
#print axioms Hypercube.ballCapBeta_step_le
#print axioms Hypercube.ballCapDelta_lower_of_j0
#print axioms Hypercube.theorem5_asymptotic_three_halves
#print axioms Hypercube.fastChoose_eq_choose
#print axioms Hypercube.parityBallCard_eq_filter
#print axioms Hypercube.hammingParityBall_eq_filter
#print axioms Hypercube.lemma7_parityBall_le
#print axioms Hypercube.parityGap_nonneg
#print axioms Hypercube.lemma7_parityBall_eq_top
#print axioms Hypercube.parityGap_zero
#print axioms Hypercube.parityGap_one
#print axioms Hypercube.ballGap_eq_parityGap_add
#print axioms Hypercube.distGap_eq_sum_parityGap
#print axioms Hypercube.levelSet_card_eq_parityGap
#print axioms Hypercube.lemma17_dist_parity_excess
#print axioms Hypercube.lemma17_levelExcess_parity
#print axioms Hypercube.lemma18_half_step
#print axioms Hypercube.hammingParityBall_sub
#print axioms Hypercube.lemma18_parityGap_step
#print axioms Hypercube.lemma19_halfStepChain_le
#print axioms Hypercube.halfStepChain_antitone_t
#print axioms Hypercube.antipodalDetour_nonneg_and_even
#print axioms Hypercube.lemma20_antipodal_identity
#print axioms Hypercube.lemma20_antipodal_identity_div2
#print axioms Hypercube.antipodal_cap
#print axioms Hypercube.recipe_weightedExtra_lower_bound
#print axioms Hypercube.theorem13_capped_floor
#print axioms Hypercube.cappedFloor_antitone_t
#print axioms Hypercube.recipeF_valid
#print axioms Hypercube.recipeH_valid
#print axioms Hypercube.theorem14_from_cert
#print axioms Hypercube.f_nine_ge_580
#print axioms Hypercube.f_ten_ge_1147
#print axioms Hypercube.f_eleven_ge_2271
#print axioms Hypercube.f_twelve_ge_4503
#print axioms Hypercube.f_thirteen_ge_8941
#print axioms Hypercube.f_fourteen_ge_17753
#print axioms Hypercube.f_fifteen_ge_35327
#print axioms Hypercube.f_sixteen_ge_70357
#print axioms Hypercube.f_seventeen_ge_140128
#print axioms Hypercube.f_eighteen_ge_279210
#print axioms Hypercube.f_nineteen_ge_556449
#print axioms Hypercube.f_twenty_ge_1110320
#print axioms Hypercube.f_twentyone_ge_2214490
#print axioms Hypercube.f_twentytwo_ge_4418155
#print axioms Hypercube.f_twentythree_ge_8816922
#print axioms Hypercube.f_twentyfour_ge_17599972
#print axioms Hypercube.f_twentyfive_ge_35138325
#print axioms Hypercube.f_twentysix_ge_70152107
#print axioms Hypercube.f_twentyseven_ge_140081100
#print axioms Hypercube.f_twentyeight_ge_279786071
#print axioms Hypercube.f_twentynine_ge_558766740
#print axioms Hypercube.f_thirty_ge_1116183007
#print axioms Hypercube.f_thirtyone_ge_2229577178
#print axioms Hypercube.f_thirtytwo_ge_4454492243
#print axioms Hypercube.theorem14_bounds_17_to_32

-- Kernel-checked antipodal-cap certificates for dimensions 4-8 (SmallCertificates.lean)
#print axioms Hypercube.DraftThree.four
#print axioms Hypercube.DraftThree.five
#print axioms Hypercube.DraftThree.six
#print axioms Hypercube.DraftThree.seven
#print axioms Hypercube.DraftThree.eight

-- Three-radius dimension-7 bound (Seven.lean)
#print axioms Hypercube.DraftThree.seven_ge_150
