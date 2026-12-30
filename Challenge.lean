/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs

/-!
# Palomar Challenge: Lower Bounds on Diameter-Preserving Spanning Subgraphs of the Hypercube

For the `n`-dimensional hypercube `Q n`, let `f n` be the minimum number of
edges in a spanning subgraph `G ≤ Q n` preserving diameter `n`.

In this challenge, 12 companion results are compared in full (Theorems 1, 3, 6,
9, 11, Corollary 2, Lemma 5, Propositions 4, 7, 8, 12 and 13); Proposition 10 is
compared as `f 6 ≤ 81`, and the named witness (`Hypercube.q6_81`) with its
properties (`q6_81_valid`, `q6_81_edgeCount`) is verified separately in
`Hypercube/StrongerBounds.lean`; Proposition 14 is compared for the
impossibility of 19 edges only:
1. Universal lower bound `2^n + ⌈(2^n - 2n) / (n - 1)⌉ ≤ f n` for `n ≥ 2` (Theorem 1).
2. Strict improvement over the 1995 bound for `n ≥ 4` (Corollary 2).
3. The limit inferior of `((f n - 2^n) * (n - 1)) / 2^n` is at least `3 / 2` (Theorem 3).
4. Symmetric-chain upper bound `f n ≤ 2^n + C(n, ⌊n/2⌋) - 2` for `n ≥ 1` (Proposition 4).
5. For `n ≥ 2` and valid `G`, `∑_w ψ(w) = 2^n μ` (Lemma 5, global vertex-potential conservation).
6. For `n ≥ 2`, valid `G` and every vertex `w`,
   `M(w) + M(w̄) + ∑_v x_v (η_w(v)/2) = μ` (Theorem 6, antipodal pair conservation).
7. For `n ≥ 1`, valid `G` with decidable adjacency and any corner `r`,
   `2^n + C(n, ⌊n/2⌋) - 2 ≤ |E(G)| + β_r(G)` (Proposition 7, blocking-vertex converse).
8. Small-dimension bounds `f 4 = 20`, `39 ≤ f 5 ≤ 40`, `f 6 ≤ 81` (Proposition 8; Theorem 9; numerical bound of Proposition 10).
9. Antipodal-cap certificate bridge `capCertOk n t3 P = true → 2^n + t3 + 1 ≤ f n`,
   instances `f 6 ≥ 76`, `f 8 ≥ 294`, three-radius `f 7 ≥ 150`, and `17 ≤ n ≤ 32`
   (Theorem 11; Propositions 12, 13).
10. Impossibility of a 19-edge valid subgraph of `Q_4` (Lean half of Proposition 14).
-/

@[expose] public section

namespace HypercubeChallenge

abbrev CubeVertex (n : ℕ) := Fin n → Bool

def Q (n : ℕ) : SimpleGraph (CubeVertex n) where
  Adj u v := hammingDist u v = 1
  symm := ⟨fun u v (h : hammingDist u v = 1) => (hammingDist_comm v u).trans h⟩
  loopless := ⟨fun u (h : hammingDist u u = 1) =>
    absurd ((hammingDist_self u).symm.trans h) zero_ne_one⟩

def IsValidSpanningSubgraph (n : ℕ) (G : SimpleGraph (CubeVertex n)) : Prop :=
  G ≤ Q n ∧ ∀ u v : CubeVertex n, G.Reachable u v ∧ G.edist u v ≤ n

def edgeCount {n : ℕ} (G : SimpleGraph (CubeVertex n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

noncomputable def f (n : ℕ) : ℕ :=
  sInf { e : ℕ | ∃ (G : SimpleGraph (CubeVertex n)) (_ : DecidableRel G.Adj),
    IsValidSpanningSubgraph n G ∧ edgeCount G = e }

def antipode {n : ℕ} (x : CubeVertex n) : CubeVertex n :=
  fun i => !x i

noncomputable def levelSet {n : ℕ} (G : SimpleGraph (CubeVertex n)) (v : CubeVertex n)
    (k : ℕ) : Finset (CubeVertex n) :=
  Finset.univ.filter fun u => G.dist v u = k

noncomputable def excess {n : ℕ} (G : SimpleGraph (CubeVertex n)) (u : CubeVertex n) : ℤ :=
  ((G.neighborSet u).ncard : ℤ) - 2

noncomputable def parentCount {n : ℕ} (G : SimpleGraph (CubeVertex n)) (v : CubeVertex n)
    (k : ℕ) (u : CubeVertex n) : ℕ :=
  {w | G.Adj u w ∧ G.dist v w + 1 = k}.ncard

noncomputable def extraParents {n : ℕ} (G : SimpleGraph (CubeVertex n)) (v : CubeVertex n)
    (k : ℕ) : ℤ :=
  ∑ u ∈ levelSet G v k, ((parentCount G v k u : ℤ) - 1)

noncomputable def weightedExtra {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (v : CubeVertex n) : ℤ :=
  ∑ j ∈ Finset.Ico 2 n, ((n : ℤ) - j) * extraParents G v j

noncomputable def distSum {n : ℕ} (G : SimpleGraph (CubeVertex n)) (w : CubeVertex n) : ℤ :=
  ∑ v, (G.dist v w : ℤ)

noncomputable def distGap {n : ℕ} (G : SimpleGraph (CubeVertex n)) (w : CubeVertex n) : ℤ :=
  distSum G w - (n : ℤ) * 2 ^ (n - 1)

noncomputable def edgeExcess {n : ℕ} (G : SimpleGraph (CubeVertex n)) : ℤ :=
  (G.edgeSet.ncard : ℤ) - 2 ^ n

noncomputable def bound1995 (n : ℕ) : ℤ :=
  (2 : ℤ) ^ n - 1 + ⌈((2 : ℚ) ^ n - 1) / (2 * (n : ℚ) - 1)⌉

noncomputable def psi {n : ℕ} (G : SimpleGraph (CubeVertex n)) (w : CubeVertex n) : ℤ :=
  excess G w * distGap G w + 2 * weightedExtra G w

noncomputable def meanPsi (n : ℕ) (G : SimpleGraph (CubeVertex n)) : ℤ :=
  ((n : ℤ) - 1) * edgeExcess G - ((2 : ℤ) ^ n - 2 * (n : ℤ))

noncomputable def antipodalDetour {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (w v : CubeVertex n) : ℤ :=
  (G.dist v w : ℤ) + (G.dist v (antipode w) : ℤ) - (n : ℤ)

def hasUpNeighbor {n : ℕ} (G : SimpleGraph (CubeVertex n)) (r u : CubeVertex n) : Prop :=
  ∃ w, G.Adj u w ∧ hammingDist r u + 1 = hammingDist r w

def hasDownNeighbor {n : ℕ} (G : SimpleGraph (CubeVertex n)) (r u : CubeVertex n) : Prop :=
  ∃ w, G.Adj u w ∧ hammingDist r w + 1 = hammingDist r u

def isBlockingVertex {n : ℕ} (G : SimpleGraph (CubeVertex n)) (r u : CubeVertex n) : Prop :=
  u ≠ r ∧ u ≠ antipode r ∧ ¬(hasUpNeighbor G r u ∧ hasDownNeighbor G r u)

noncomputable def blockingCount {n : ℕ} (G : SimpleGraph (CubeVertex n))
    (r : CubeVertex n) : ℕ :=
  {u : CubeVertex n | isBlockingVertex G r u}.ncard

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

def recipeF (n m : ℕ) : ℕ :=
  if n % 2 = 1 then
    if m ≤ 1 then 2 else (m - 1) / 2 + 3
  else
    m / 2 + 2

def recipeH (n m : ℕ) : ℕ :=
  let top := (n + 1) / 2
  if m + 1 < top then
    m + 1
  else
    let m0 := if (top - 1) % 2 = n % 2 then top - 1 else top
    top + (m - m0) / 2

def sumFilterRange (p : ℕ → Bool) (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => sumFilterRange p g m + if p m then g m else 0

def allRange (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => allRange p m && p m

def recipeCountFast (n : ℕ) (κ : ℕ → ℕ) (k : ℕ) : ℤ :=
  sumFilterRange (fun m => decide ((m % 2 = n % 2 ∧ 1 ≤ m) ∧ κ m = k)) (fun _ => 1) (n - 1)

def recipeHalfKFast (n : ℕ) (κ : ℕ → ℕ) (x : ℤ) : ℤ :=
  (if n % 2 = 0 then x else 0) +
    sumFilterRange (fun m => decide (m % 2 = n % 2 ∧ 1 ≤ m))
      (fun m => (fastChoose n (κ m) : ℤ) - 2) (n - 1) +
    recipeCountFast n κ 3 * ((n : ℤ) - 2 - x) -
    ((2 : ℤ) ^ (n - 1) - (n : ℤ))

def sumWeightedChainAux (n : ℕ) (t : ℤ) (wt : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | r + 1, k, pPrev =>
    let pCur := max 0 (pPrev + (fastChoose (n - 1) k : ℤ) - (t + 1))
    wt k * pCur + sumWeightedChainAux n t wt r (k + 1) pCur

def cappedFloorFast (n : ℕ) (κ : ℕ → ℕ) (α x t : ℤ) : ℤ :=
  2 * x * ((n : ℤ) - 2 - x) + α * recipeHalfKFast n κ x -
    max 0 (α - 2) * (((n : ℤ) - 1) * t - ((2 : ℤ) ^ n - 2 * (n : ℤ))) +
    sumWeightedChainAux n t
      (fun k => 2 * x + α * (recipeCountFast n κ (k + 2) - recipeCountFast n κ k))
      (n - 3) 2 ((n : ℤ) - 2 - x)

def weightsNonnegBool (n : ℕ) (κ : ℕ → ℕ) (α x : ℤ) : Bool :=
  allRange (fun k =>
    if 2 ≤ k then
      decide (0 ≤ 2 * x + α * (recipeCountFast n κ (k + 2) - recipeCountFast n κ k))
    else true) (n - 1)

def candidateOk (n : ℕ) (κ : ℕ → ℕ) (α x t3 P : ℤ) : Bool :=
  decide (0 ≤ α) &&
    decide (x * P ≤ ((n : ℤ) - 2) * cappedFloorFast n κ α x t3) &&
    weightsNonnegBool n κ α x

def excessCoveredBool (n t3 : ℕ) (P : ℤ) (x : ℕ) : Bool :=
  let xZ : ℤ := x
  let tZ : ℤ := t3
  candidateOk n (recipeH n) (2 * xZ) xZ tZ P ||
    candidateOk n (recipeF n) (2 * xZ) xZ tZ P ||
    candidateOk n (recipeH n) 2 xZ tZ P ||
    candidateOk n (recipeF n) 2 xZ tZ P ||
    candidateOk n (recipeH n) 0 xZ tZ P ||
    candidateOk n (recipeF n) 0 xZ tZ P

def capCertOk (n t3 : ℕ) (P : ℤ) : Bool :=
  decide (4 ≤ n) &&
    decide (0 ≤ P) &&
    decide (2 * P < ((n : ℤ) - 2) * (2 : ℤ) ^ n * ((n : ℤ) - 1)) &&
    decide (((n : ℤ) - 2) * (2 : ℤ) ^ n *
      (((n : ℤ) - 1) * (t3 : ℤ) - ((2 : ℤ) ^ n - 2 * (n : ℤ))) < 2 * (t3 : ℤ) * P) &&
    allRange (fun x => if 1 ≤ x then excessCoveredBool n t3 P x else true) (n - 1)

theorem theorem1_f_lower_bound_nat {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n + (2 ^ n - 2 * n + (n - 2)) / (n - 1) ≤ f n := by
  sorry

theorem not_attained_1995 {n : ℕ} (hn : 4 ≤ n) :
    bound1995 n < (f n : ℤ) := by
  sorry

theorem theorem5_asymptotic_three_halves :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((3 : ℚ) / 2 - ε) * (2 : ℚ) ^ n ≤ ((f n : ℚ) - (2 : ℚ) ^ n) * ((n : ℚ) - 1) := by
  sorry

theorem f_le_construction {n : ℕ} (hn : 1 ≤ n) :
    f n ≤ 2 ^ n + n.choose (n / 2) - 2 := by
  sorry

theorem sum_psi {n : ℕ} {G : SimpleGraph (CubeVertex n)}
    (hn : 2 ≤ n) (hV : IsValidSpanningSubgraph n G) :
    ∑ w : CubeVertex n, psi G w =
      (2 : ℤ) ^ n * (((n : ℤ) - 1) * edgeExcess G - ((2 : ℤ) ^ n - 2 * (n : ℤ))) := by
  sorry

theorem lemma20_antipodal_identity_div2 {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (CubeVertex n)}
    (hV : IsValidSpanningSubgraph n G) (w : CubeVertex n) :
    weightedExtra G w + weightedExtra G (antipode w) +
        ∑ v : CubeVertex n, excess G v * (antipodalDetour G w v / 2) =
      meanPsi n G := by
  sorry

theorem blocking_lower_bound_valid {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (CubeVertex n)} [DecidableRel G.Adj]
    (hV : IsValidSpanningSubgraph n G) (r : CubeVertex n) :
    2 ^ n + n.choose (n / 2) - 2 ≤ edgeCount G + blockingCount G r := by
  sorry

theorem f_four_eq_twenty : f 4 = 20 := by sorry

theorem f_five_bounds : 39 ≤ f 5 ∧ f 5 ≤ 40 := by sorry

theorem f_six_le_81 : f 6 ≤ 81 := by sorry

theorem theorem14_bounds_17_to_32 :
    140128 ≤ f 17 ∧ 279210 ≤ f 18 ∧ 556449 ≤ f 19 ∧ 1110320 ≤ f 20 ∧
    2214490 ≤ f 21 ∧ 4418155 ≤ f 22 ∧ 8816922 ≤ f 23 ∧ 17599972 ≤ f 24 ∧
    35138325 ≤ f 25 ∧ 70152107 ≤ f 26 ∧ 140081100 ≤ f 27 ∧ 279786071 ≤ f 28 ∧
    558766740 ≤ f 29 ∧ 1116183007 ≤ f 30 ∧ 2229577178 ≤ f 31 ∧ 4454492243 ≤ f 32 := by
  sorry

theorem theorem14_from_cert (n t3 : ℕ) (P : ℤ) (hcert : capCertOk n t3 P = true) :
    2 ^ n + t3 + 1 ≤ f n := by
  sorry

theorem f_six_ge_76 : 76 ≤ f 6 := by sorry
theorem f_eight_ge_294 : 294 ≤ f 8 := by sorry
theorem f_seven_ge_150 : 150 ≤ f 7 := by sorry

theorem no_valid_q4_nineteen_edges {G : SimpleGraph (CubeVertex 4)}
    (hV : IsValidSpanningSubgraph 4 G) (he : G.edgeSet.ncard = 19) : False := by
  sorry

end HypercubeChallenge
