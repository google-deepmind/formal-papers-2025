module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harmender Gahlawat, "Pushing Cops and
   Robber on Graphs of Maximum Degree 4", arXiv:2505.21450v2, https://arxiv.org/abs/2505.21450v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21450.PushGame
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.Set.Card

/-!
# Local Push-Trapping Claims on 4-Regular Oriented Graphs

This module formalizes the local pure-push trapping combinators and the structural case analyses on
orientations of $4$-regular simple graphs from Harmender Gahlawat, *Pushing Cops and Robber on
Graphs of Maximum Degree 4* (`arXiv:2505.21450v2`), proved under standard Lean axioms on top of
`Papers.«arxiv-2505.21450».PushGame`:

1. **Pure-push finite-round trapping (`PurePushTrapsWithin`) and forced-move combinators**:
   an inductive predicate `PurePushTrapsWithin n D r` recording that vertex pushes alone (or
   passing when already trapped) trap a robber starting at `r` in `D` within at most `n` robber
   moves, together with round monotonicity, trapping from out-degree at most $1$, forced-move
   combinators for singleton out-neighborhoods, two-element out-neighborhoods, singleton
   in-neighborhoods, and double-push graph restoration, plus the bridge
   `PurePushTrapsWithin.toOneCopStrongCaptures` to `OneCopStrongCaptures` on connected underlying
   graphs.
2. **Degree-sum and neighborhood calculus on $4$-regular orientations**:
   exact identities `D.outDegree z + D.inDegree z = 4`, upper bounds on out-degree in the presence
   of known in-neighbors, and characterizations of `D.inNeighborSet z` when `D.outDegree z` equals
   $3$, $2$, or $1$.
3. **Adjacent out-neighbors**:
   when `D.outNeighborSet u = {x, y}` and `G.Adj x y` on an orientation `D` of a $4$-regular graph
   `G`, pure vertex pushes trap `u` within $3$ robber moves
   (`purePushTrapsWithin_three_of_outNeighborSet_pair_adj`,
   `purePushTrapsWithin_of_outNeighborSet_pair_adj`), yielding 1-cop strong-push capture on
   connected graphs (`oneCopStrongCaptures_of_outNeighborSet_pair_adj`).
4. **Non-adjacent out-neighbors with out-degree unequal to $2$**:
   when `D.outNeighborSet u = {x, y}` with `x ≠ y`, `¬ G.Adj x y`, and
   `D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2`, pure vertex pushes trap `u` in at most $2$ robber moves
   (`purePushTrapsWithin_two_of_outDegree_ne_two`, `oneCopStrongCaptures_of_outDegree_ne_two`).
5. **Non-adjacent out-neighbors with an edge inside a second out-neighborhood**:
   when `D.outNeighborSet u = {x, y}` (`x ≠ y`, `¬ G.Adj x y`),
   `D.outNeighborSet x = {x₁, x₂}` (`x₁ ≠ x₂`), `D.outNeighborSet y = {y₁, y₂}` (`y₁ ≠ y₂`),
   `D.outDegree x₁ ≤ 1`, `D.outDegree y₁ ≤ 1`, and `G.Adj x₁ x₂ ∨ G.Adj y₁ y₂`, pure vertex pushes
   trap `u` within $4$ robber moves (`purePushTrapsWithin_four_of_nonEdge_case_one`,
   `purePushTrapsWithin_of_nonEdge_case_one`, `oneCopStrongCaptures_of_nonEdge_case_one`),
   accompanied by explicit connected $4$-regular witnesses on $K_5$ and the octahedral graph
   $K_{2,2,2}$.

## Main declarations

- `Papers.«arxiv-2505.21450».PurePushTrapsWithin`,
  `Papers.«arxiv-2505.21450».PurePushTrapsWithin.mono`,
  `Papers.«arxiv-2505.21450».PurePushTrapsWithin.toOneCopStrongCaptures`
- `Papers.«arxiv-2505.21450».purePushTrapsWithin_zero_of_outDegree_le_one`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_outDegree_le_one`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_robberStep_of_outNeighborSet_eq_singleton`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_push_outNeighbor_pair`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_push_self_inNeighbor_singleton`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_double_push_outNeighbor_pair`
- `Papers.«arxiv-2505.21450».outDegree_add_inDegree_eq_four`,
  `Papers.«arxiv-2505.21450».inNeighborSet_eq_singleton_of_outDegree_eq_three`,
  `Papers.«arxiv-2505.21450».inNeighborSet_eq_pair_of_outDegree_eq_two`,
  `Papers.«arxiv-2505.21450».inNeighborSet_eq_triple_of_outDegree_eq_one`
- `Papers.«arxiv-2505.21450».purePushTrapsWithin_three_of_outNeighborSet_pair_adj`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_outNeighborSet_pair_adj`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_outNeighborSet_pair_adj`
- `Papers.«arxiv-2505.21450».purePushTrapsWithin_two_of_outDegree_ne_two`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_outDegree_ne_two`
- `Papers.«arxiv-2505.21450».purePushTrapsWithin_four_of_nonEdge_case_one_adj`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_four_of_nonEdge_case_one`,
  `Papers.«arxiv-2505.21450».purePushTrapsWithin_of_nonEdge_case_one`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_nonEdge_case_one`

## Source correspondence

- `main.tex`:
  - Proposition 2.1 (lines 314–316), Lemma 4.1 (lines 354–359), and Remark 4.2 (lines 362–364):
    `PurePushTrapsWithin`, `purePushTrapsWithin_zero_of_outDegree_le_one`,
    `purePushTrapsWithin_of_outDegree_le_one`,
    `purePushTrapsWithin_robberStep_of_outNeighborSet_eq_singleton`,
    `purePushTrapsWithin_of_push_outNeighbor_pair`,
    `purePushTrapsWithin_of_push_self_inNeighbor_singleton`,
    `purePushTrapsWithin_of_double_push_outNeighbor_pair`, and
    `PurePushTrapsWithin.toOneCopStrongCaptures`.
  - Claim 4.4 (lines 389–476):
    `purePushTrapsWithin_three_of_outNeighborSet_pair_adj`,
    `purePushTrapsWithin_of_outNeighborSet_pair_adj`, and
    `oneCopStrongCaptures_of_outNeighborSet_pair_adj`.
  - Claim 4.5 (lines 481–492):
    `purePushTrapsWithin_two_of_outDegree_ne_two` and `oneCopStrongCaptures_of_outDegree_ne_two`.
  - Claim 4.6 (first case, lines 505–573):
    `purePushTrapsWithin_four_of_nonEdge_case_one_adj`,
    `purePushTrapsWithin_four_of_nonEdge_case_one`, `purePushTrapsWithin_of_nonEdge_case_one`, and
    `oneCopStrongCaptures_of_nonEdge_case_one`.
-/

public section

namespace Papers.arxiv_2505_21450

/-! ### 1. Pure-Push Finite-Round Trapping and Forced-Move Combinators -/

section PurePushCombinators
variable {V : Type*} {D : Digraph V}

/-- Using vertex pushes alone (or passing when already trapped), the cop traps the robber
starting at `r` in `D` (`IsTrapped`) after at most `n` robber moves. -/
inductive PurePushTrapsWithin {V : Type*} : ℕ → Digraph V → V → Prop
  | already {n : ℕ} {D : Digraph V} {r : V} (htrap : IsTrapped D r) :
      PurePushTrapsWithin n D r
  | trapNow {n : ℕ} {D : Digraph V} {r : V} (w : V) (htrap : IsTrapped (pushVertex D w) r) :
      PurePushTrapsWithin n D r
  | pushStep {n : ℕ} {D : Digraph V} {r : V} (w : V)
      (hnext : ∀ r' : V, (r' = r ∨ (pushVertex D w).Adj r r') →
        PurePushTrapsWithin n (pushVertex D w) r') :
      PurePushTrapsWithin (n + 1) D r

/-- Monotonicity of `PurePushTrapsWithin` in the robber-move budget. -/
theorem PurePushTrapsWithin.mono {r : V} {n m : ℕ} (hle : n ≤ m)
    (h : PurePushTrapsWithin n D r) : PurePushTrapsWithin m D r := by
  induction h generalizing m with
  | already htrap => exact .already htrap
  | trapNow w htrap => exact .trapNow w htrap
  | pushStep w _ ih =>
    cases m with
    | zero => omega
    | succ k => exact .pushStep w fun r' hr' ↦ ih r' hr' (by omega)

private lemma adj_of_outNeighborSet_eq_singleton {u a : V} (hout : D.outNeighborSet u = {a}) :
    D.Adj u a :=
  Digraph.mem_outNeighborSet_iff.mp (hout ▸ Set.mem_singleton a)

private lemma adj_left_of_outNeighborSet_eq_pair {u a b : V}
    (hout : D.outNeighborSet u = {a, b}) : D.Adj u a :=
  Digraph.mem_outNeighborSet_iff.mp (hout ▸ Set.mem_insert a {b})

private lemma adj_right_of_outNeighborSet_eq_pair {u a b : V}
    (hout : D.outNeighborSet u = {a, b}) : D.Adj u b :=
  Digraph.mem_outNeighborSet_iff.mp (hout ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))

private lemma pair_sdiff_left {a b : V} (hab : a ≠ b) : ({a, b} : Set V) \ {a} = {b} := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, hza⟩ ↦ hz.resolve_left hza, fun hzb ↦ ⟨.inr hzb, hzb ▸ hab.symm⟩⟩

private lemma pair_sdiff_right {a b : V} (hab : a ≠ b) : ({a, b} : Set V) \ {b} = {a} := by
  rw [Set.pair_comm a b]; exact pair_sdiff_left hab.symm

/-- Pushing the unique out-neighbor `w` of `r` in an oriented digraph immediately traps `r`. -/
theorem isTrapped_pushVertex_of_outNeighborSet_eq_singleton (hD : D.IsOriented) {r w : V}
    (hout : D.outNeighborSet r = {w}) : IsTrapped (pushVertex D w) r := by
  rw [isTrapped_iff, outNeighborSet_pushVertex_of_adj hD (adj_of_outNeighborSet_eq_singleton hout),
    hout, Set.sdiff_self]

/-- If `D.outNeighborSet r = {w}`, pushing `w` traps `r` within `0` (and hence any `n`) robber
moves. -/
theorem purePushTrapsWithin_of_outNeighborSet_eq_singleton {n : ℕ} (hD : D.IsOriented) {r w : V}
    (hout : D.outNeighborSet r = {w}) : PurePushTrapsWithin n D r :=
  .trapNow w (isTrapped_pushVertex_of_outNeighborSet_eq_singleton hD hout)

/-- If `D.outDegree r ≤ 1` in a finite oriented digraph `D`, pure pushes trap `r` within `0`
robber moves. -/
theorem purePushTrapsWithin_zero_of_outDegree_le_one [Fintype V] (hD : D.IsOriented) {r : V}
    (hdeg : D.outDegree r ≤ 1) : PurePushTrapsWithin 0 D r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
  · exact .already (isTrapped_iff_outDegree_eq_zero.mpr h0)
  · obtain ⟨w, hw⟩ := exists_eq_singleton_of_outDegree_eq_one h1
    exact purePushTrapsWithin_of_outNeighborSet_eq_singleton hD hw

/-- If `D.outDegree r ≤ 1` in a finite oriented digraph `D`, pure pushes trap `r` within any
budget `n` of robber moves. -/
theorem purePushTrapsWithin_of_outDegree_le_one [Fintype V] {n : ℕ} (hD : D.IsOriented) {r : V}
    (hdeg : D.outDegree r ≤ 1) : PurePushTrapsWithin n D r :=
  (purePushTrapsWithin_zero_of_outDegree_le_one hD hdeg).mono (Nat.zero_le n)

/-- Forced robber-move combinator for `PurePushTrapsWithin` from a singleton out-neighborhood
`D.outNeighborSet u = {a}`. -/
theorem purePushTrapsWithin_robberStep_of_outNeighborSet_eq_singleton {n : ℕ} (hD : D.IsOriented)
    {u a r' : V} (hout : D.outNeighborSet u = {a}) (hwin : PurePushTrapsWithin n D a)
    (hr' : r' = u ∨ D.Adj u r') : PurePushTrapsWithin n D r' := by
  rcases hr' with rfl | hadj
  · exact purePushTrapsWithin_of_outNeighborSet_eq_singleton hD hout
  · have hmem : r' ∈ D.outNeighborSet u := Digraph.mem_outNeighborSet_iff.mpr hadj
    rw [hout, Set.mem_singleton_iff] at hmem
    exact hmem ▸ hwin

/-- Forced-move combinator for out-degree `2`: when `D.outNeighborSet u = {a, b}` with `a ≠ b`,
pushing `a` leaves `b` as the unique out-neighbor of `u`, so trapping from `(pushVertex D a, b)`
within `n` moves yields trapping from `(D, u)` within `n + 1` moves. -/
theorem purePushTrapsWithin_of_push_outNeighbor_pair {n : ℕ} (hD : D.IsOriented) {u a b : V}
    (hout : D.outNeighborSet u = {a, b}) (hab : a ≠ b)
    (hwin : PurePushTrapsWithin n (pushVertex D a) b) : PurePushTrapsWithin (n + 1) D u := by
  have hua : D.Adj u a := adj_left_of_outNeighborSet_eq_pair hout
  have hout' : (pushVertex D a).outNeighborSet u = {b} := by
    rw [outNeighborSet_pushVertex_of_adj hD hua, hout, pair_sdiff_left hab]
  exact .pushStep a fun r' hr' ↦
    purePushTrapsWithin_robberStep_of_outNeighborSet_eq_singleton
      (isOriented_pushVertex_iff.mpr hD) hout' hwin hr'

/-- Forced-move combinator for in-degree `1`: when `D.inNeighborSet u = {a}`, pushing `u` makes `a`
the unique out-neighbor of `u`, so trapping from `(pushVertex D u, a)` within `n` moves yields
trapping from `(D, u)` within `n + 1` moves. -/
theorem purePushTrapsWithin_of_push_self_inNeighbor_singleton {n : ℕ} (hD : D.IsOriented) {u a : V}
    (hin : D.inNeighborSet u = {a}) (hwin : PurePushTrapsWithin n (pushVertex D u) a) :
    PurePushTrapsWithin (n + 1) D u := by
  have hout' : (pushVertex D u).outNeighborSet u = {a} := by
    rw [outNeighborSet_pushVertex_self hD.isLoopless u, hin]
  exact .pushStep u fun r' hr' ↦
    purePushTrapsWithin_robberStep_of_outNeighborSet_eq_singleton
      (isOriented_pushVertex_iff.mpr hD) hout' hwin hr'

/-- Double-push restoration combinator: when `D.outNeighborSet u = {x, y}` with `x ≠ y`, pushing
`y` forces the robber from `u` to `x`, and pushing `y` a second time restores `D` via
`pushVertex_self D y` while the robber steps from `x` in `D`. -/
theorem purePushTrapsWithin_of_double_push_outNeighbor_pair {n : ℕ} (hD : D.IsOriented)
    {u x y : V} (hout : D.outNeighborSet u = {x, y}) (hxy : x ≠ y)
    (hstep : ∀ r' : V, (r' = x ∨ D.Adj x r') → PurePushTrapsWithin n D r') :
    PurePushTrapsWithin (n + 2) D u := by
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD (Set.pair_comm x y ▸ hout) hxy.symm ?_
  refine .pushStep y fun r' hr' ↦ ?_
  rw [pushVertex_self] at hr' ⊢
  exact hstep r' hr'

private lemma eq_of_isTrapped_robberStep {v r' : V} (htrap : IsTrapped D v)
    (hr' : r' = v ∨ D.Adj v r') : r' = v :=
  hr'.elim id fun hadj ↦ (isTrapped_iff_forall_not_adj.mp htrap r' hadj).elim

/-- On an orientation `D` of a connected simple graph `G`, pure-push trapping within `n` robber
moves implies 1-cop strong-push capture from any initial cop position `c`. -/
theorem PurePushTrapsWithin.toOneCopStrongCaptures {G : SimpleGraph V} (hconn : G.Connected)
    (hD : D.IsOrientationOf G) {n : ℕ} {r : V} (h : PurePushTrapsWithin n D r) (c : V) :
    OneCopStrongCaptures D c r := by
  revert hD
  induction h with
  | already htrap =>
    intro hD
    exact oneCopStrongCaptures_of_isTrapped hconn hD htrap c
  | trapNow w htrap =>
    intro hD
    refine .push w fun _ r' hr' ↦ ?_
    rw [eq_of_isTrapped_robberStep htrap hr']
    exact oneCopStrongCaptures_of_isTrapped hconn (isOrientationOf_pushVertex_iff.mpr hD) htrap c
  | pushStep w _ ih =>
    intro hD
    exact .push w fun _ r' hr' ↦ ih r' hr' (isOrientationOf_pushVertex_iff.mpr hD)

end PurePushCombinators

/-! ### 2. Degree-Sum and Neighborhood Calculus on 4-Regular Orientations -/

section FourRegularCalculus
variable {V : Type*}

/-- Pushing any vertex `w ≠ v` in a finite oriented digraph increases `D.outDegree v` by at most
`1`. -/
theorem outDegree_pushVertex_le_succ [Fintype V] {D : Digraph V} (hD : D.IsOriented) {v w : V}
    (hne : w ≠ v) : (pushVertex D w).outDegree v ≤ D.outDegree v + 1 := by
  by_cases hvw : D.Adj v w
  · rw [outDegree_pushVertex_of_adj hD hvw]; omega
  · by_cases hwv : D.Adj w v
    · rw [outDegree_pushVertex_of_adj_rev hD hwv]
    · rw [outDegree_pushVertex_of_not_adj hne hvw hwv]; omega

/-- If `D.outDegree z = 1` and `D.Adj z a`, then `D.outNeighborSet z = {a}`. -/
theorem outNeighborSet_eq_singleton_of_outDegree_eq_one [Fintype V] {D : Digraph V} {z a : V}
    (hdeg : D.outDegree z = 1) (hadj : D.Adj z a) : D.outNeighborSet z = {a} := by
  refine (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hadj) ?_ (Set.toFinite _)).symm
  rw [← Digraph.outDegree_eq_ncard, hdeg, Set.ncard_singleton]

/-- If `D.outDegree z = 2` and `D.Adj z a`, then `D.outNeighborSet z = {a, b}` for some `b ≠ a`. -/
theorem exists_other_outNeighbor_of_outDegree_eq_two [Fintype V] {D : Digraph V} {z a : V}
    (hdeg : D.outDegree z = 2) (hadj : D.Adj z a) :
    ∃ b : V, b ≠ a ∧ D.outNeighborSet z = {a, b} := by
  have ha : a ∈ D.outNeighborSet z := Digraph.mem_outNeighborSet_iff.mpr hadj
  have hins : insert a (D.outNeighborSet z \ {a}) = D.outNeighborSet z :=
    Set.insert_sdiff_self_of_mem ha
  have hcard : (insert a (D.outNeighborSet z \ {a})).ncard =
      (D.outNeighborSet z \ {a}).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) (Set.toFinite _)
  rw [hins, ← Digraph.outDegree_eq_ncard, hdeg] at hcard
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (show (D.outNeighborSet z \ {a}).ncard = 1 by omega)
  have hmem : b ∈ D.outNeighborSet z \ {a} := hb ▸ Set.mem_singleton b
  refine ⟨b, hmem.2, ?_⟩
  rw [← hins, hb]

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, every vertex satisfies
`D.outDegree z + D.inDegree z = 4`. -/
theorem outDegree_add_inDegree_eq_four [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G) (z : V) :
    D.outDegree z + D.inDegree z = 4 := by
  rw [hD.outDegree_add_inDegree z, hreg z]

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, any vertex `z` with an incoming
arc `D.Adj a z` satisfies `D.outDegree z ≤ 3`. -/
theorem outDegree_le_three_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G) {a z : V}
    (hadj : D.Adj a z) : D.outDegree z ≤ 3 := by
  have hsum := outDegree_add_inDegree_eq_four hreg hD z
  have hpos : 0 < D.inDegree z := Digraph.inDegree_pos_iff.mpr ⟨a, hadj⟩
  omega

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, any vertex `z` with two
distinct in-neighbors `a ≠ b` satisfies `D.outDegree z ≤ 2`. -/
theorem outDegree_le_two_of_adj_pair [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G) {a b z : V}
    (ha : D.Adj a z) (hb : D.Adj b z) (hab : a ≠ b) : D.outDegree z ≤ 2 := by
  have hsum := outDegree_add_inDegree_eq_four hreg hD z
  have hsub : ({a, b} : Set V) ⊆ D.inNeighborSet z := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    exacts [Digraph.mem_inNeighborSet_iff.mpr ha, Digraph.mem_inNeighborSet_iff.mpr hb]
  have hle : 2 ≤ D.inDegree z := by
    rw [Digraph.inDegree_eq_ncard, ← Set.ncard_pair hab]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outDegree z = 3` and
`D.Adj a z`, then `D.inNeighborSet z = {a}`. -/
theorem inNeighborSet_eq_singleton_of_outDegree_eq_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G)
    {z a : V} (hdeg : D.outDegree z = 3) (ha : D.Adj a z) : D.inNeighborSet z = {a} := by
  have hsum := outDegree_add_inDegree_eq_four hreg hD z
  have hin : (D.inNeighborSet z).ncard = 1 := by rw [← Digraph.inDegree_eq_ncard]; omega
  refine (Set.eq_of_subset_of_ncard_le
    (Set.singleton_subset_iff.mpr (Digraph.mem_inNeighborSet_iff.mpr ha))
    ?_ (Set.toFinite _)).symm
  rw [hin, Set.ncard_singleton]

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outDegree z = 2`,
`D.Adj a z`, `D.Adj b z`, and `a ≠ b`, then `D.inNeighborSet z = {a, b}`. -/
theorem inNeighborSet_eq_pair_of_outDegree_eq_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G)
    {z a b : V} (hdeg : D.outDegree z = 2) (ha : D.Adj a z) (hb : D.Adj b z) (hab : a ≠ b) :
    D.inNeighborSet z = {a, b} := by
  have hsum := outDegree_add_inDegree_eq_four hreg hD z
  have hin : (D.inNeighborSet z).ncard = 2 := by rw [← Digraph.inDegree_eq_ncard]; omega
  have hsub : ({a, b} : Set V) ⊆ D.inNeighborSet z := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    exacts [Digraph.mem_inNeighborSet_iff.mpr ha, Digraph.mem_inNeighborSet_iff.mpr hb]
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [hin, Set.ncard_pair hab]

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outDegree z = 1` and
`a, b, c` are pairwise distinct in-neighbors of `z`, then `D.inNeighborSet z = {a, b, c}`. -/
theorem inNeighborSet_eq_triple_of_outDegree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G)
    {z a b c : V} (hdeg : D.outDegree z = 1) (ha : D.Adj a z) (hb : D.Adj b z) (hc : D.Adj c z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : D.inNeighborSet z = {a, b, c} := by
  have hsum := outDegree_add_inDegree_eq_four hreg hD z
  have hin : (D.inNeighborSet z).ncard = 3 := by rw [← Digraph.inDegree_eq_ncard]; omega
  have hsub : ({a, b, c} : Set V) ⊆ D.inNeighborSet z := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    exacts [Digraph.mem_inNeighborSet_iff.mpr ha, Digraph.mem_inNeighborSet_iff.mpr hb,
      Digraph.mem_inNeighborSet_iff.mpr hc]
  have hnotMem : a ∉ ({b, c} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hab, hac⟩
  have hcard3 : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), Set.ncard_pair hbc]
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [hin, hcard3]

private lemma triple_sdiff_middle {a b c : V} (hab : a ≠ b) (hcb : c ≠ b) :
    ({a, b, c} : Set V) \ {b} = {a, c} := by
  ext w
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hw, hwb⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rcases hw with rfl | rfl | hw
    · exact .inl rfl
    · exact (hwb rfl).elim
    · exact .inr hw
  · rcases hw with rfl | rfl
    · exact ⟨.inl rfl, hab⟩
    · exact ⟨.inr (.inr rfl), hcb⟩

private lemma purePushTrapsWithin_one_of_outNeighbor_singleton_inNeighbor_singleton
    {D : Digraph V} (hD : D.IsOriented) {p q : V}
    (hout : D.outNeighborSet p = {q}) (hin : D.inNeighborSet q = {p}) :
    PurePushTrapsWithin 1 D q :=
  purePushTrapsWithin_of_push_self_inNeighbor_singleton hD hin
    (.already (isTrapped_pushVertex_of_outNeighborSet_eq_singleton hD hout))

private lemma purePushTrapsWithin_two_of_outNeighbor_pair_chain [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) {p q s w : V}
    (hdeg_p : D.outDegree p ≤ 1) (hout_q : D.outNeighborSet q = {p})
    (hout_s : D.outNeighborSet s = {w, q}) (hwq : w ≠ q) (hwp : w ≠ p) :
    PurePushTrapsWithin 2 D s := by
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD hout_s hwq ?_
  have hD' : (pushVertex D w).IsOriented := isOriented_pushVertex_iff.mpr hD
  have hnqw : ¬ D.Adj q w := fun hqw ↦ by
    have hmem : w ∈ D.outNeighborSet q := Digraph.mem_outNeighborSet_iff.mpr hqw
    rw [hout_q, Set.mem_singleton_iff] at hmem
    exact hwp hmem
  by_cases hwq_adj : D.Adj w q
  · have hout'_q : (pushVertex D w).outNeighborSet q = {w, p} := by
      rw [outNeighborSet_pushVertex_of_adj_rev hD hwq_adj, hout_q]
    refine purePushTrapsWithin_of_push_outNeighbor_pair hD' hout'_q hwp ?_
    rw [pushVertex_self]
    exact purePushTrapsWithin_zero_of_outDegree_le_one hD hdeg_p
  · have hout'_q : (pushVertex D w).outNeighborSet q = {p} := by
      rw [outNeighborSet_pushVertex_of_not_adj hwq hnqw hwq_adj, hout_q]
    exact purePushTrapsWithin_of_outNeighborSet_eq_singleton hD' hout'_q

end FourRegularCalculus

/-! ### 3. Adjacent Out-Neighbors on 4-Regular Orientations -/

section AdjacentOutNeighbors
variable {V : Type*}

private lemma purePushTrapsWithin_three_of_edge_case_one [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_dir : D.Adj x y) (hx_le : D.outDegree x ≤ 2) :
    PurePushTrapsWithin 3 D u := by
  have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy_dir
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD (Set.pair_comm x y ▸ hout) hxy_ne.symm ?_
  have hdeg' : (pushVertex D y).outDegree x ≤ 1 := by
    rw [outDegree_pushVertex_of_adj hD hxy_dir]; omega
  exact purePushTrapsWithin_of_outDegree_le_one (isOriented_pushVertex_iff.mpr hD) hdeg'

private lemma purePushTrapsWithin_three_of_edge_case_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_dir : D.Adj x y) (hx_eq : D.outDegree x = 3) (hy_le : D.outDegree y ≤ 1) :
    PurePushTrapsWithin 3 D u := by
  have hux : D.Adj u x := adj_left_of_outNeighborSet_eq_pair hout
  have huy : D.Adj u y := adj_right_of_outNeighborSet_eq_pair hout
  have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy_dir
  have hin_x : D.inNeighborSet x = {u} :=
    inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD hx_eq hux
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented hout hxy_ne ?_
  set D₁ := pushVertex D x
  have hD₁ : D₁.IsOriented := isOriented_pushVertex_iff.mpr hD.isOriented
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy_le with hy0 | hy1
  · have hdeg₁_y : D₁.outDegree y ≤ 1 := by
      rw [outDegree_pushVertex_of_adj_rev hD.isOriented hxy_dir, hy0]
    exact purePushTrapsWithin_of_outDegree_le_one hD₁ hdeg₁_y
  · obtain ⟨w, hw⟩ := exists_eq_singleton_of_outDegree_eq_one hy1
    have hyw : D.Adj y w := adj_of_outNeighborSet_eq_singleton hw
    have hwx : w ≠ x := fun heq ↦ hD.isOriented.not_adj_symm hxy_dir (heq ▸ hyw)
    have hwu : w ≠ u := fun heq ↦ hD.isOriented.not_adj_symm huy (heq ▸ hyw)
    have hout₁_u : D₁.outNeighborSet u = {y} := by
      rw [outNeighborSet_pushVertex_of_adj hD.isOriented hux, hout, pair_sdiff_left hxy_ne]
    have hdeg₁_u : D₁.outDegree u ≤ 1 := by
      rw [Digraph.outDegree_eq_ncard, hout₁_u, Set.ncard_singleton]
    have hout₁_x : D₁.outNeighborSet x = {u} := by
      rw [outNeighborSet_pushVertex_self hD.isLoopless x, hin_x]
    have hout₁_y : D₁.outNeighborSet y = {w, x} := by
      rw [outNeighborSet_pushVertex_of_adj_rev hD.isOriented hxy_dir, hw, Set.pair_comm]
    exact purePushTrapsWithin_two_of_outNeighbor_pair_chain hD₁ hdeg₁_u hout₁_x hout₁_y hwx hwu

private lemma purePushTrapsWithin_three_of_edge_case_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_dir : D.Adj x y) (hy_eq : D.outDegree y = 2) :
    PurePushTrapsWithin 3 D u := by
  have hux : D.Adj u x := adj_left_of_outNeighborSet_eq_pair hout
  have huy : D.Adj u y := adj_right_of_outNeighborSet_eq_pair hout
  have hux_ne : u ≠ x := hD.isLoopless.ne_of_adj hux
  have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy_dir
  have hin_y : D.inNeighborSet y = {u, x} :=
    inNeighborSet_eq_pair_of_outDegree_eq_two hreg hD hy_eq huy hxy_dir hux_ne
  refine (purePushTrapsWithin_of_push_outNeighbor_pair (n := 1) hD.isOriented hout hxy_ne ?_).mono
    (by omega)
  have hout₁_u : (pushVertex D x).outNeighborSet u = {y} := by
    rw [outNeighborSet_pushVertex_of_adj hD.isOriented hux, hout, pair_sdiff_left hxy_ne]
  have hin₁_y : (pushVertex D x).inNeighborSet y = {u} := by
    rw [inNeighborSet_pushVertex_of_adj_rev hD.isOriented hxy_dir, hin_y, pair_sdiff_right hux_ne]
  exact purePushTrapsWithin_one_of_outNeighbor_singleton_inNeighbor_singleton
    (isOriented_pushVertex_iff.mpr hD.isOriented) hout₁_u hin₁_y

private lemma purePushTrapsWithin_three_of_outNeighborSet_pair_adj_dir [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_dir : D.Adj x y) : PurePushTrapsWithin 3 D u := by
  have hux : D.Adj u x := adj_left_of_outNeighborSet_eq_pair hout
  have huy : D.Adj u y := adj_right_of_outNeighborSet_eq_pair hout
  have hx_le3 : D.outDegree x ≤ 3 := outDegree_le_three_of_adj hreg hD hux
  have hy_le2 : D.outDegree y ≤ 2 :=
    outDegree_le_two_of_adj_pair hreg hD huy hxy_dir (hD.isLoopless.ne_of_adj hux)
  by_cases hx_le2 : D.outDegree x ≤ 2
  · exact purePushTrapsWithin_three_of_edge_case_one hD.isOriented hout hxy_dir hx_le2
  · have hx_eq3 : D.outDegree x = 3 := by omega
    by_cases hy_le1 : D.outDegree y ≤ 1
    · exact purePushTrapsWithin_three_of_edge_case_two hreg hD hout hxy_dir hx_eq3 hy_le1
    · exact purePushTrapsWithin_three_of_edge_case_three hreg hD hout hxy_dir (by omega)

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outNeighborSet u = {x, y}`
and `G.Adj x y`, then pure vertex pushes trap the robber starting at `u` within at most `3` robber
moves. -/
theorem purePushTrapsWithin_three_of_outNeighborSet_pair_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_adj : G.Adj x y) : PurePushTrapsWithin 3 D u := by
  rcases hD.adj_or_adj_of_adj hxy_adj with hxy_dir | hyx_dir
  · exact purePushTrapsWithin_three_of_outNeighborSet_pair_adj_dir hreg hD hout hxy_dir
  · exact purePushTrapsWithin_three_of_outNeighborSet_pair_adj_dir hreg hD
      (Set.pair_comm x y ▸ hout) hyx_dir

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outNeighborSet u = {x, y}`
and `G.Adj x y`, then pure vertex pushes trap `u` in finitely many robber moves. -/
theorem purePushTrapsWithin_of_outNeighborSet_pair_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_adj : G.Adj x y) : ∃ n : ℕ, PurePushTrapsWithin n D u :=
  ⟨3, purePushTrapsWithin_three_of_outNeighborSet_pair_adj hreg hD hout hxy_adj⟩

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, if
`D.outNeighborSet u = {x, y}` and `G.Adj x y`, then one strong-push cop captures a robber at `u`
from any initial cop vertex `c`. -/
theorem oneCopStrongCaptures_of_outNeighborSet_pair_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_adj : G.Adj x y) (c : V) : OneCopStrongCaptures D c u :=
  (purePushTrapsWithin_three_of_outNeighborSet_pair_adj hreg hD hout
    hxy_adj).toOneCopStrongCaptures hconn hD c

end AdjacentOutNeighbors

/-! ### 4. Non-Adjacent Out-Neighbors with Degree Unequal to Two -/

section NonAdjacentDegreeNeTwo
variable {V : Type*}

private lemma purePushTrapsWithin_two_of_outDegree_ne_two_left [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) (hx_ne2 : D.outDegree x ≠ 2) :
    PurePushTrapsWithin 2 D u := by
  have hux : D.Adj u x := adj_left_of_outNeighborSet_eq_pair hout
  have huy : D.Adj u y := adj_right_of_outNeighborSet_eq_pair hout
  have hx_le3 : D.outDegree x ≤ 3 := outDegree_le_three_of_adj hreg hD hux
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented (Set.pair_comm x y ▸ hout)
    hxy_ne.symm ?_
  set D₁ := pushVertex D y
  have hD₁ : D₁.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hD
  have hdeg₁_x : D₁.outDegree x = D.outDegree x :=
    IsOrientationOf.outDegree_pushVertex_of_not_adj hD hxy_ne.symm hnadj
  by_cases hx_le1 : D.outDegree x ≤ 1
  · exact purePushTrapsWithin_of_outDegree_le_one hD₁.isOriented (hdeg₁_x ▸ hx_le1)
  · have hx_eq3 : D₁.outDegree x = 3 := by omega
    have hout₁_u : D₁.outNeighborSet u = {x} := by
      rw [outNeighborSet_pushVertex_of_adj hD.isOriented huy, hout, pair_sdiff_right hxy_ne]
    have hin₁_x : D₁.inNeighborSet x = {u} :=
      inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD₁ hx_eq3
        (adj_of_outNeighborSet_eq_singleton hout₁_u)
    exact purePushTrapsWithin_one_of_outNeighbor_singleton_inNeighbor_singleton hD₁.isOriented
      hout₁_u hin₁_x

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, if `D.outNeighborSet u = {x, y}`
with `x ≠ y`, `¬ G.Adj x y`, and `D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2`, then pure vertex pushes
trap `u` in at most `2` robber moves. -/
theorem purePushTrapsWithin_two_of_outDegree_ne_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) (hdeg : D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2) :
    PurePushTrapsWithin 2 D u := by
  rcases hdeg with hx_ne2 | hy_ne2
  · exact purePushTrapsWithin_two_of_outDegree_ne_two_left hreg hD hout hxy_ne hnadj hx_ne2
  · exact purePushTrapsWithin_two_of_outDegree_ne_two_left hreg hD (Set.pair_comm x y ▸ hout)
      hxy_ne.symm (fun h ↦ hnadj h.symm) hy_ne2

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, if
`D.outNeighborSet u = {x, y}` with `x ≠ y`, `¬ G.Adj x y`, and
`D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2`, then one strong-push cop captures a robber at `u` from any
initial cop vertex `c`. -/
theorem oneCopStrongCaptures_of_outDegree_ne_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y : V} (hout : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) (hdeg : D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2)
    (c : V) : OneCopStrongCaptures D c u :=
  (purePushTrapsWithin_two_of_outDegree_ne_two hreg hD hout hxy_ne hnadj
    hdeg).toOneCopStrongCaptures hconn hD c

end NonAdjacentDegreeNeTwo

/-! ### 5. Non-Adjacent Out-Neighbors with an Edge in a Second Out-Neighborhood -/

section NonEdgeCaseOne
variable {V : Type*}

private lemma ne_of_not_adj_of_adj {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    {x y z : V} (hnadj : ¬ G.Adj x y) (hadj : D.Adj x z) : y ≠ z :=
  fun heq ↦ hnadj (heq ▸ hD.adj_of_adj hadj)

private lemma purePushTrapsWithin_four_of_nonEdge_dir_forward [Fintype V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hvis_x1 : D.outDegree x₁ ≤ 1)
    (hx12 : D.Adj x₁ x₂) : PurePushTrapsWithin 4 D u := by
  have hy_ne_x1 : y ≠ x₁ :=
    ne_of_not_adj_of_adj hD hnadj_xy (adj_left_of_outNeighborSet_eq_pair hout_x)
  have hy_ne_x2 : y ≠ x₂ :=
    ne_of_not_adj_of_adj hD hnadj_xy (adj_right_of_outNeighborSet_eq_pair hout_x)
  refine (purePushTrapsWithin_of_push_outNeighbor_pair (n := 1) hD.isOriented
    (Set.pair_comm x y ▸ hout_u) hxy_ne.symm ?_).mono (by omega)
  set D₁ := pushVertex D y
  have hD₁ : D₁.IsOriented := isOriented_pushVertex_iff.mpr hD.isOriented
  have hout₁_x : D₁.outNeighborSet x = {x₁, x₂} := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hD hxy_ne.symm hnadj_xy, hout_x]
  have hdeg₁_x1 : D₁.outDegree x₁ ≤ 2 := by
    have hle : D₁.outDegree x₁ ≤ D.outDegree x₁ + 1 :=
      outDegree_pushVertex_le_succ hD.isOriented hy_ne_x1
    omega
  have h₁x12 : D₁.Adj x₁ x₂ :=
    (pushVertex_adj_of_ne hy_ne_x1.symm hy_ne_x2.symm).mpr hx12
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD₁ (Set.pair_comm x₁ x₂ ▸ hout₁_x)
    hx12_ne.symm ?_
  have hdeg₂_x1 : (pushVertex D₁ x₂).outDegree x₁ ≤ 1 := by
    rw [outDegree_pushVertex_of_adj hD₁ h₁x12]; omega
  exact purePushTrapsWithin_zero_of_outDegree_le_one (isOriented_pushVertex_iff.mpr hD₁) hdeg₂_x1

private lemma purePushTrapsWithin_four_of_nonEdge_dir_rev_outDegree_zero [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V} (hout_u : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hx1_zero : D.outDegree x₁ = 0) (hx21 : D.Adj x₂ x₁) :
    PurePushTrapsWithin 4 D u := by
  refine (purePushTrapsWithin_of_double_push_outNeighbor_pair (n := 1) hD.isOriented hout_u
    hxy_ne fun r' hr' ↦ ?_).mono (by omega)
  rcases hr' with rfl | hadj
  · refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented
      (Set.pair_comm x₁ x₂ ▸ hout_x) hx12_ne.symm ?_
    have hdeg' : (pushVertex D x₂).outDegree x₁ ≤ 1 := by
      rw [outDegree_pushVertex_of_adj_rev hD.isOriented hx21, hx1_zero]
    exact purePushTrapsWithin_zero_of_outDegree_le_one
      (isOriented_pushVertex_iff.mpr hD.isOriented) hdeg'
  · have hmem : r' ∈ D.outNeighborSet x := Digraph.mem_outNeighborSet_iff.mpr hadj
    rw [hout_x, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hr'1 | hr'2
    · rw [hr'1]; exact purePushTrapsWithin_of_outDegree_le_one hD.isOriented (by omega)
    · rw [hr'2]
      have hxx2 : D.Adj x x₂ := adj_right_of_outNeighborSet_eq_pair hout_x
      have hx2_le3 : D.outDegree x₂ ≤ 3 := outDegree_le_three_of_adj hreg hD hxx2
      by_cases hx2_le1 : D.outDegree x₂ ≤ 1
      · exact purePushTrapsWithin_of_outDegree_le_one hD.isOriented hx2_le1
      · by_cases hx2_eq2 : D.outDegree x₂ = 2
        · obtain ⟨w', hw'_ne, hout_x2⟩ := exists_other_outNeighbor_of_outDegree_eq_two hx2_eq2 hx21
          refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented
            (Set.pair_comm x₁ w' ▸ hout_x2) hw'_ne ?_
          have hdeg' : (pushVertex D w').outDegree x₁ ≤ 1 := by
            have hle := outDegree_pushVertex_le_succ hD.isOriented hw'_ne; omega
          exact purePushTrapsWithin_zero_of_outDegree_le_one
            (isOriented_pushVertex_iff.mpr hD.isOriented) hdeg'
        · have hx2_eq3 : D.outDegree x₂ = 3 := by omega
          have hin_x2 : D.inNeighborSet x₂ = {x} :=
            inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD hx2_eq3 hxx2
          refine purePushTrapsWithin_of_push_self_inNeighbor_singleton hD.isOriented hin_x2 ?_
          have hdeg_x : D.outDegree x = 2 := by
            rw [Digraph.outDegree_eq_ncard, hout_x, Set.ncard_pair hx12_ne]
          have hdeg'_x : (pushVertex D x₂).outDegree x ≤ 1 := by
            rw [outDegree_pushVertex_of_adj hD.isOriented hxx2, hdeg_x]
          exact purePushTrapsWithin_zero_of_outDegree_le_one
            (isOriented_pushVertex_iff.mpr hD.isOriented) hdeg'_x

private lemma purePushTrapsWithin_four_of_nonEdge_dir_rev_adj_y [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V} (hout_u : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y) (hout_x : D.outNeighborSet x = {x₁, x₂})
    (hx12_ne : x₁ ≠ x₂) (hx1_one : D.outDegree x₁ = 1) (hx21 : D.Adj x₂ x₁)
    (hyx1 : D.Adj y x₁) : PurePushTrapsWithin 4 D u := by
  have hxx1 : D.Adj x x₁ := adj_left_of_outNeighborSet_eq_pair hout_x
  have hxx2 : D.Adj x x₂ := adj_right_of_outNeighborSet_eq_pair hout_x
  have hx_ne_x2 : x ≠ x₂ := hD.isLoopless.ne_of_adj hxx2
  have hy_ne_x2 : y ≠ x₂ := ne_of_not_adj_of_adj hD hnadj_xy hxx2
  have hin_x1 : D.inNeighborSet x₁ = {x, y, x₂} :=
    inNeighborSet_eq_triple_of_outDegree_eq_one hreg hD hx1_one hxx1 hyx1 hx21 hxy_ne hx_ne_x2
      hy_ne_x2
  refine (purePushTrapsWithin_of_push_outNeighbor_pair (n := 2) hD.isOriented
    (Set.pair_comm x y ▸ hout_u) hxy_ne.symm ?_).mono (by omega)
  set D₁ := pushVertex D y
  have hD₁ : D₁.IsOriented := isOriented_pushVertex_iff.mpr hD.isOriented
  have hout₁_x : D₁.outNeighborSet x = {x₁, x₂} := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hD hxy_ne.symm hnadj_xy, hout_x]
  have hin₁_x1 : D₁.inNeighborSet x₁ = {x, x₂} := by
    rw [inNeighborSet_pushVertex_of_adj_rev hD.isOriented hyx1, hin_x1,
      triple_sdiff_middle hxy_ne hy_ne_x2.symm]
  have hy_ne_x1 : y ≠ x₁ := ne_of_not_adj_of_adj hD hnadj_xy hxx1
  have h₁x21 : D₁.Adj x₂ x₁ := (pushVertex_adj_of_ne hy_ne_x2.symm hy_ne_x1.symm).mpr hx21
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD₁ (Set.pair_comm x₁ x₂ ▸ hout₁_x)
    hx12_ne.symm ?_
  have hout₂_x : (pushVertex D₁ x₂).outNeighborSet x = {x₁} := by
    rw [outNeighborSet_pushVertex_of_adj hD₁ (adj_right_of_outNeighborSet_eq_pair hout₁_x),
      hout₁_x, pair_sdiff_right hx12_ne]
  have hin₂_x1 : (pushVertex D₁ x₂).inNeighborSet x₁ = {x} := by
    rw [inNeighborSet_pushVertex_of_adj_rev hD₁ h₁x21, hin₁_x1, pair_sdiff_right hx_ne_x2]
  exact purePushTrapsWithin_one_of_outNeighbor_singleton_inNeighbor_singleton
    (isOriented_pushVertex_iff.mpr hD₁) hout₂_x hin₂_x1

private lemma purePushTrapsWithin_four_of_nonEdge_dir_rev_not_adj_y [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V} (hout_u : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y) (hout_x : D.outNeighborSet x = {x₁, x₂})
    (hx12_ne : x₁ ≠ x₂) (hx1_one : D.outDegree x₁ = 1) (hx21 : D.Adj x₂ x₁)
    (hnyx1 : ¬ D.Adj y x₁) : PurePushTrapsWithin 4 D u := by
  have hxx1 : D.Adj x x₁ := adj_left_of_outNeighborSet_eq_pair hout_x
  have hxx2 : D.Adj x x₂ := adj_right_of_outNeighborSet_eq_pair hout_x
  have hy_ne_x1 : y ≠ x₁ := ne_of_not_adj_of_adj hD hnadj_xy hxx1
  have hy_ne_x2 : y ≠ x₂ := ne_of_not_adj_of_adj hD hnadj_xy hxx2
  obtain ⟨w₁, hw₁⟩ := exists_eq_singleton_of_outDegree_eq_one hx1_one
  have hx1w1 : D.Adj x₁ w₁ := adj_of_outNeighborSet_eq_singleton hw₁
  have hw1_ne_x2 : w₁ ≠ x₂ := fun heq ↦ hD.isOriented.not_adj_symm hx21 (heq ▸ hx1w1)
  have hw1_ne_x : w₁ ≠ x := fun heq ↦ hD.isOriented.not_adj_symm hxx1 (heq ▸ hx1w1)
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented
    (Set.pair_comm x y ▸ hout_u) hxy_ne.symm ?_
  set D₁ := pushVertex D y
  have hD₁ : D₁.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hD
  have hout₁_x : D₁.outNeighborSet x = {x₁, x₂} := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hD hxy_ne.symm hnadj_xy, hout_x]
  have h₁xx2 : D₁.Adj x x₂ := adj_right_of_outNeighborSet_eq_pair hout₁_x
  have h₁x21 : D₁.Adj x₂ x₁ := (pushVertex_adj_of_ne hy_ne_x2.symm hy_ne_x1.symm).mpr hx21
  have h₁x2_le3 : D₁.outDegree x₂ ≤ 3 := outDegree_le_three_of_adj hreg hD₁ h₁xx2
  by_cases h₁x2_le2 : D₁.outDegree x₂ ≤ 2
  · refine (purePushTrapsWithin_of_push_outNeighbor_pair (n := 0) hD₁.isOriented hout₁_x
      hx12_ne ?_).mono (by omega)
    have hdeg₂_x2 : (pushVertex D₁ x₁).outDegree x₂ ≤ 1 := by
      rw [outDegree_pushVertex_of_adj hD₁.isOriented h₁x21]; omega
    exact purePushTrapsWithin_zero_of_outDegree_le_one
      (isOriented_pushVertex_iff.mpr hD₁.isOriented) hdeg₂_x2
  · have h₁x2_eq3 : D₁.outDegree x₂ = 3 := by omega
    have hin₁_x2 : D₁.inNeighborSet x₂ = {x} :=
      inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD₁ h₁x2_eq3 h₁xx2
    refine purePushTrapsWithin_of_push_outNeighbor_pair hD₁.isOriented
      (Set.pair_comm x₁ x₂ ▸ hout₁_x) hx12_ne.symm ?_
    set D₂ := pushVertex D₁ x₂
    have hD₂ : D₂.IsOriented := isOriented_pushVertex_iff.mpr hD₁.isOriented
    by_cases hx1y : D.Adj x₁ y
    · have hw1_eq_y : y = w₁ := by
        have hmem : y ∈ D.outNeighborSet x₁ := Digraph.mem_outNeighborSet_iff.mpr hx1y
        rwa [hw₁, Set.mem_singleton_iff] at hmem
      have hout₁_x1 : D₁.outNeighborSet x₁ = ∅ := by
        rw [outNeighborSet_pushVertex_of_adj hD.isOriented hx1y, hw₁, hw1_eq_y, Set.sdiff_self]
      have hout₂_x1 : D₂.outNeighborSet x₁ = {x₂} := by
        rw [outNeighborSet_pushVertex_of_adj_rev hD₁.isOriented h₁x21, hout₁_x1]
        ext; simp
      exact purePushTrapsWithin_of_outNeighborSet_eq_singleton hD₂ hout₂_x1
    · have hout₂_x : D₂.outNeighborSet x = {x₁} := by
        rw [outNeighborSet_pushVertex_of_adj hD₁.isOriented h₁xx2, hout₁_x,
          pair_sdiff_right hx12_ne]
      have hdeg₂_x : D₂.outDegree x ≤ 1 := by
        rw [Digraph.outDegree_eq_ncard, hout₂_x, Set.ncard_singleton]
      have hout₂_x2 : D₂.outNeighborSet x₂ = {x} := by
        rw [outNeighborSet_pushVertex_self hD₁.isLoopless x₂, hin₁_x2]
      have hout₁_x1 : D₁.outNeighborSet x₁ = {w₁} := by
        rw [outNeighborSet_pushVertex_of_not_adj hy_ne_x1 hx1y hnyx1, hw₁]
      have hout₂_x1 : D₂.outNeighborSet x₁ = {w₁, x₂} := by
        rw [outNeighborSet_pushVertex_of_adj_rev hD₁.isOriented h₁x21, hout₁_x1, Set.pair_comm]
      exact purePushTrapsWithin_two_of_outNeighbor_pair_chain hD₂ hdeg₂_x hout₂_x2 hout₂_x1
        hw1_ne_x2 hw1_ne_x

private lemma purePushTrapsWithin_four_of_nonEdge_case_one_left [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V} (hout_u : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y) (hout_x : D.outNeighborSet x = {x₁, x₂})
    (hx12_ne : x₁ ≠ x₂) (hvis_x1 : D.outDegree x₁ ≤ 1) (hadj_x12 : G.Adj x₁ x₂) :
    PurePushTrapsWithin 4 D u := by
  rcases hD.adj_or_adj_of_adj hadj_x12 with hx12 | hx21
  · exact purePushTrapsWithin_four_of_nonEdge_dir_forward hD hout_u hxy_ne hnadj_xy hout_x hx12_ne
      hvis_x1 hx12
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvis_x1 with hx1_zero | hx1_one
    · exact purePushTrapsWithin_four_of_nonEdge_dir_rev_outDegree_zero hreg hD hout_u hxy_ne
        hout_x hx12_ne hx1_zero hx21
    · by_cases hyx1 : D.Adj y x₁
      · exact purePushTrapsWithin_four_of_nonEdge_dir_rev_adj_y hreg hD hout_u hxy_ne hnadj_xy
          hout_x hx12_ne hx1_one hx21 hyx1
      · exact purePushTrapsWithin_four_of_nonEdge_dir_rev_not_adj_y hreg hD hout_u hxy_ne hnadj_xy
          hout_x hx12_ne hx1_one hx21 hyx1

/-- Asymmetric form of the second-out-neighborhood edge trapping theorem on a finite $4$-regular
simple graph `G`: if `D.outNeighborSet u = {x, y}` (`x ≠ y`, `¬ G.Adj x y`),
`D.outNeighborSet x = {x₁, x₂}`, `D.outDegree x₁ ≤ 1`, and `G.Adj x₁ x₂`, then pure vertex pushes
trap `u` within at most `4` robber moves. -/
theorem purePushTrapsWithin_four_of_nonEdge_case_one_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V} (hout_u : D.outNeighborSet u = {x, y})
    (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y) (hout_x : D.outNeighborSet x = {x₁, x₂})
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hadj_x12 : G.Adj x₁ x₂) :
    PurePushTrapsWithin 4 D u :=
  purePushTrapsWithin_four_of_nonEdge_case_one_left hreg hD hout_u hxy_ne hnadj_xy hout_x
    hadj_x12.ne hvis_x1 hadj_x12

/-- Symmetric `4`-move bound when at least one of the two second out-neighborhood pairs `{x₁, x₂}`
or `{y₁, y₂}` spans an edge in a finite $4$-regular simple graph `G`. -/
theorem purePushTrapsWithin_four_of_nonEdge_case_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₁ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hout_y : D.outNeighborSet y = {y₁, y₂}) (hy12_ne : y₁ ≠ y₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hvis_y1 : D.outDegree y₁ ≤ 1)
    (hadj_12 : G.Adj x₁ x₂ ∨ G.Adj y₁ y₂) :
    PurePushTrapsWithin 4 D u := by
  rcases hadj_12 with hx12 | hy12
  · exact purePushTrapsWithin_four_of_nonEdge_case_one_left hreg hD hout_u hxy_ne hnadj_xy hout_x
      hx12_ne hvis_x1 hx12
  · exact purePushTrapsWithin_four_of_nonEdge_case_one_left hreg hD (Set.pair_comm x y ▸ hout_u)
      hxy_ne.symm (fun h ↦ hnadj_xy h.symm) hout_y hy12_ne hvis_y1 hy12

/-- On an orientation `D` of a finite $4$-regular simple graph `G`, when `u` has non-adjacent
out-neighbors `x ≠ y` whose size-`2` out-neighborhoods `{x₁, x₂}` and `{y₁, y₂}` each contain a
vertex of out-degree at most `1` (`x₁` and `y₁`) and satisfy `G.Adj x₁ x₂ ∨ G.Adj y₁ y₂`, pure
vertex pushes trap `u` in finitely many robber moves. -/
theorem purePushTrapsWithin_of_nonEdge_case_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₁ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hout_y : D.outNeighborSet y = {y₁, y₂}) (hy12_ne : y₁ ≠ y₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hvis_y1 : D.outDegree y₁ ≤ 1)
    (hadj_12 : G.Adj x₁ x₂ ∨ G.Adj y₁ y₂) :
    ∃ n : ℕ, PurePushTrapsWithin n D u :=
  ⟨4, purePushTrapsWithin_four_of_nonEdge_case_one hreg hD hout_u hxy_ne hnadj_xy hout_x hx12_ne
    hout_y hy12_ne hvis_x1 hvis_y1 hadj_12⟩

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, when `u` has
non-adjacent out-neighbors `x ≠ y` whose size-`2` out-neighborhoods `{x₁, x₂}` and `{y₁, y₂}` each
contain a vertex of out-degree at most `1` and satisfy `G.Adj x₁ x₂ ∨ G.Adj y₁ y₂`, one strong-push
cop captures a robber at `u` from any initial cop vertex `c`. -/
theorem oneCopStrongCaptures_of_nonEdge_case_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₁ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hout_y : D.outNeighborSet y = {y₁, y₂}) (hy12_ne : y₁ ≠ y₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hvis_y1 : D.outDegree y₁ ≤ 1)
    (hadj_12 : G.Adj x₁ x₂ ∨ G.Adj y₁ y₂) (c : V) :
    OneCopStrongCaptures D c u :=
  (purePushTrapsWithin_four_of_nonEdge_case_one hreg hD hout_u hxy_ne hnadj_xy hout_x hx12_ne
    hout_y hy12_ne hvis_x1 hvis_y1 hadj_12).toOneCopStrongCaptures hconn hD c

end NonEdgeCaseOne

/-! ### 6. Connected 4-Regular Benchmark Witnesses -/

section BenchmarkWitnesses

private abbrev octahedronAdj (i j : Fin 6) : Prop := i ≠ j ∧ (i.val + 3) % 6 ≠ j.val

private def octahedronGraph : SimpleGraph (Fin 6) where
  Adj := octahedronAdj
  symm := ⟨fun {i j} ⟨hne, hant⟩ ↦ ⟨hne.symm, by revert i j hne hant; decide⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel octahedronGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (octahedronAdj i j))

private abbrev k5WitnessAdj (i j : Fin 5) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 0 ∧ (i = 3 ∨ i = 4)) ∨ (i ≠ 0 ∧ j ≠ 0 ∧ i < j)

private def k5WitnessDigraph : Digraph (Fin 5) where Adj := k5WitnessAdj

private instance : DecidableRel k5WitnessDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (k5WitnessAdj i j))

private abbrev octahedronWitnessAdj (i j : Fin 6) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
  (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
  (i = 2 ∧ j = 0) ∨
  (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
  (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
  (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 3))

private def octahedronWitnessDigraph : Digraph (Fin 6) where Adj := octahedronWitnessAdj

private instance : DecidableRel octahedronWitnessDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (octahedronWitnessAdj i j))

/-- Concrete connected $4$-regular witness on $K_5$ (`Fin 5`) jointly inhabiting all hypotheses of
`oneCopStrongCaptures_of_outNeighborSet_pair_adj`. -/
theorem exists_fin_five_fourRegular_pair_adj_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (D : Digraph (Fin 5)),
      G.Connected ∧ G.IsRegularOfDegree 4 ∧ D.IsOrientationOf G ∧
        D.outNeighborSet 0 = {1, 2} ∧ G.Adj 1 2 ∧ OneCopStrongCaptures D 0 0 := by
  have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := by
    intro v
    rw [← (⊤ : SimpleGraph (Fin 5)).card_neighborFinset_eq_degree]
    revert v; decide
  have hD : k5WitnessDigraph.IsOrientationOf (⊤ : SimpleGraph (Fin 5)) := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    constructor
    · ext i j
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      change ¬ (k5WitnessAdj i j ∧ k5WitnessAdj j i)
      revert i j; decide
    · ext i j
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
        SimpleGraph.top_adj]
      change k5WitnessAdj i j ∨ k5WitnessAdj j i ↔ i ≠ j
      revert i j; decide
  have hout0 : k5WitnessDigraph.outNeighborSet 0 = {1, 2} := by
    ext j
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change k5WitnessAdj 0 j ↔ j = 1 ∨ j = 2
    revert j; decide
  refine ⟨⊤, inferInstance, k5WitnessDigraph, SimpleGraph.connected_top, hreg, hD, hout0,
    by decide, oneCopStrongCaptures_of_outNeighborSet_pair_adj SimpleGraph.connected_top hreg hD
      hout0 (by decide) 0⟩

/-- Concrete connected $4$-regular witness on the octahedral graph $K_{2,2,2}$ (`Fin 6`) jointly
inhabiting all hypotheses of `purePushTrapsWithin_of_nonEdge_case_one` and
`oneCopStrongCaptures_of_nonEdge_case_one`. -/
theorem exists_fin_six_fourRegular_nonEdge_case_one_witness :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (D : Digraph (Fin 6)),
      G.Connected ∧ G.IsRegularOfDegree 4 ∧ D.IsOrientationOf G ∧
        D.outNeighborSet 0 = {1, 4} ∧ ¬ G.Adj 1 4 ∧
        D.outNeighborSet 1 = {2, 3} ∧ D.outNeighborSet 4 = {2, 5} ∧
        D.outDegree 2 ≤ 1 ∧ G.Adj 2 3 ∧ OneCopStrongCaptures D 0 0 := by
  have hconn : octahedronGraph.Connected := by
    refine SimpleGraph.Connected.mk fun i j ↦ ?_
    by_cases h0i : octahedronGraph.Adj 0 i
    · by_cases h0j : octahedronGraph.Adj 0 j
      · exact (h0i.symm.reachable).trans h0j.reachable
      · have hj : j = 0 ∨ j = 3 := by revert j h0j; decide
        rcases hj with rfl | rfl
        · exact h0i.symm.reachable
        · have hi3 : octahedronGraph.Adj i 3 := by revert i h0i; decide
          exact hi3.reachable
    · have hi : i = 0 ∨ i = 3 := by revert i h0i; decide
      by_cases h0j : octahedronGraph.Adj 0 j
      · rcases hi with rfl | rfl
        · exact h0j.reachable
        · have h3j : octahedronGraph.Adj 3 j := by revert j h0j; decide
          exact h3j.reachable
      · have hj : j = 0 ∨ j = 3 := by revert j h0j; decide
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact .refl _
        · exact (show octahedronGraph.Adj 0 1 by decide).reachable.trans
            (show octahedronGraph.Adj 1 3 by decide).reachable
        · exact (show octahedronGraph.Adj 3 1 by decide).reachable.trans
            (show octahedronGraph.Adj 1 0 by decide).reachable
        · exact .refl _
  have hreg : octahedronGraph.IsRegularOfDegree 4 := by
    intro v
    rw [← octahedronGraph.card_neighborFinset_eq_degree]
    revert v; decide
  have hD : octahedronWitnessDigraph.IsOrientationOf octahedronGraph := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    constructor
    · ext i j
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      change ¬ (octahedronWitnessAdj i j ∧ octahedronWitnessAdj j i)
      revert i j; decide
    · ext i j
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      change octahedronWitnessAdj i j ∨ octahedronWitnessAdj j i ↔ octahedronAdj i j
      revert i j; decide
  have hout0 : octahedronWitnessDigraph.outNeighborSet 0 = {1, 4} := by
    ext j; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change octahedronWitnessAdj 0 j ↔ j = 1 ∨ j = 4; revert j; decide
  have hout1 : octahedronWitnessDigraph.outNeighborSet 1 = {2, 3} := by
    ext j; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change octahedronWitnessAdj 1 j ↔ j = 2 ∨ j = 3; revert j; decide
  have hout4 : octahedronWitnessDigraph.outNeighborSet 4 = {2, 5} := by
    ext j; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change octahedronWitnessAdj 4 j ↔ j = 2 ∨ j = 5; revert j; decide
  have hout2 : octahedronWitnessDigraph.outNeighborSet 2 = {0} := by
    ext j; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
    change octahedronWitnessAdj 2 j ↔ j = 0; revert j; decide
  have hdeg2 : octahedronWitnessDigraph.outDegree 2 ≤ 1 := by
    rw [Digraph.outDegree_eq_ncard, hout2, Set.ncard_singleton]
  refine ⟨octahedronGraph, inferInstance, octahedronWitnessDigraph, hconn, hreg, hD, hout0,
    by decide, hout1, hout4, hdeg2, by decide, ?_⟩
  exact oneCopStrongCaptures_of_nonEdge_case_one hconn hreg hD hout0 (by decide) (by decide) hout1
    (by decide) hout4 (by decide) hdeg2 hdeg2 (.inl (by decide)) 0

end BenchmarkWitnesses

end Papers.arxiv_2505_21450
