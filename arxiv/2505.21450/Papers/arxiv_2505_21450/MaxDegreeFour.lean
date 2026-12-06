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

public import Papers.arxiv_2505_21450.Degenerate
public import Papers.arxiv_2505_21450.FourRegularClaims
public import Papers.arxiv_2505_21450.PushableDAG

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card

/-!
# Orientations of 4-Regular Graphs and Graphs of Maximum Degree 4

This module completes the formalization of the main pursuit-evasion results for orientations of
finite connected $4$-regular simple graphs and graphs of maximum degree at most $4$ from Harmender
Gahlawat, *Pushing Cops and Robber on Graphs of Maximum Degree 4* (`arXiv:2505.21450v2`), proved in
standard Lean axioms:

1. **Second-out-neighborhood non-edge analysis and shortest-path arrival capture**:
   When a robber vertex `u` on an orientation `D` of a finite connected $4$-regular graph `G` has
   two non-adjacent out-neighbors `x ≠ y` whose size-$2$ out-neighborhoods `{x₁, x₂}` and
   `{y₁, y₂}` span no edges in `G` and contain low-out-degree vertices `x₁` and `y₁`
   (`D.outDegree x₁ ≤ 1`, `D.outDegree y₁ ≤ 1`), one strong-push cop captures the robber from any
   initial vertex `c` (`oneCopStrongCaptures_of_nonEdge_case_two`). In the hardest configuration
   where `x₁ ∈ D.outNeighborSet y`, `D.outDegree x₁ = 1`, `D.outDegree x₂ = D.outDegree y₂' = 2`,
   `x₂ ≠ y₂'`, `¬ G.Adj y x₂`, and `¬ G.Adj x y₂'`, the cop walks along a shortest path in `G` to
   the closed $G$-neighborhood `U` of `{u, x, y, x₁, x₂, y₂'}` without pushing any vertex in `U`
   and then executes an arrival-specific capture sequence.
2. **Full non-edge invariant-or-capture disjunction**:
   Combining the degree-$\ne 2$ reduction, push preservation of the visited-vertex invariant when
   `D.outNeighborSet x` or `D.outNeighborSet y` avoids the visited set `S`, and the adjacent and
   non-adjacent second-out-neighborhood capture theorems yields
   `exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`.
3. **Visited-vertex out-degree invariant on $4$-regular orientations**:
   At both the initial robber placement (`lemmaRegular_base`) and every subsequent robber step from
   a visited vertex (`lemmaRegular_step`, unified in
   `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`), the cop can
   either maintain `outDegree w ≤ 1` for every visited vertex `w` via a single vertex push or force
   capture in finitely many rounds.
4. **Strong-push cop number $1$ for $4$-regular orientations**:
   Strong induction on the number `(Sᶜ).ncard` of unvisited vertices proves that every orientation
   `D` of a finite connected $4$-regular simple graph satisfies `IsStrongPushCopWin D 1` and
   `strongPushCopNumber D = 1` (`isStrongPushCopWin_one_of_isRegularOfDegree_four`,
   `strongPushCopNumber_eq_one_of_isRegularOfDegree_four`, plus `[Finite V]` forms without
   `DecidableRel`).
5. **Strong-push cop number $1$ for maximum degree at most $4$**:
   Splitting on `G.IsRegularOfDegree 4` combines the $4$-regular theorem with the non-regular
   $3$-degeneracy reduction from `Papers.arxiv_2505_21450.Degenerate`, establishing
   `strongPushCopNumber D = 1` whenever $\Delta(G) \le 4$
   (`isStrongPushCopWin_one_of_maxDegree_le_four`,
   `strongPushCopNumber_eq_one_of_maxDegree_le_four`,
   `strongPushCopNumber_eq_one_of_forall_ncard_neighborSet_le_four`).
6. **Intended-domain non-vacuity and separation witnesses**:
   - `octahedronSixGraph` and `cyclicOctahedronDigraph` on `Fin 6`: a connected, non-complete
     ($K_{2,2,2} \ne K_6$), non-$3$-degenerate $4$-regular graph carrying a cyclic orientation with
     `strongPushCopNumber cyclicOctahedronDigraph = 1` (`cyclicOctahedronDigraph_benchmark`).
   - `nonPushableDAGFiveDigraph` on `Fin 5`: an orientation of $K_5$ ($\Delta = 4$, $4$-regular,
     not $3$-degenerate) that is not pushable to a DAG under any sequence of vertex pushes
     (`¬ IsPushableToDAG nonPushableDAGFiveDigraph`) yet satisfies
     `strongPushCopNumber nonPushableDAGFiveDigraph = 1` (`nonPushableDAGFiveDigraph_benchmark`).

## Main declarations

- `Papers.arxiv_2505_21450.oneCopStrongCaptures_of_nonEdge_case_two`
- `Papers.arxiv_2505_21450.exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`
- Visited-vertex invariant (`Papers.arxiv_2505_21450`): `lemmaRegular_base`, `lemmaRegular_step`,
  `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`
- `Papers.arxiv_2505_21450.oneCopStrongCaptures_of_isRegularOfDegree_four`,
  `Papers.arxiv_2505_21450.isStrongPushCopWin_one_of_isRegularOfDegree_four`,
  `Papers.arxiv_2505_21450.strongPushCopNumber_eq_one_of_isRegularOfDegree_four`,
  `Papers.arxiv_2505_21450.isStrongPushCopWin_one_of_isRegularOfDegree_four_of_finite`,
  `Papers.arxiv_2505_21450.strongPushCopNumber_eq_one_of_isRegularOfDegree_four_of_finite`
- `Papers.arxiv_2505_21450.isStrongPushCopWin_one_of_maxDegree_le_four`,
  `Papers.arxiv_2505_21450.strongPushCopNumber_eq_one_of_maxDegree_le_four`,
  `Papers.arxiv_2505_21450.isStrongPushCopWin_one_of_forall_ncard_neighborSet_le_four`,
  `Papers.arxiv_2505_21450.strongPushCopNumber_eq_one_of_forall_ncard_neighborSet_le_four`
- `Papers.arxiv_2505_21450.octahedronSixGraph`,
  `Papers.arxiv_2505_21450.cyclicOctahedronDigraph`,
  `Papers.arxiv_2505_21450.cyclicOctahedronDigraph_benchmark`,
  `Papers.arxiv_2505_21450.nonPushableDAGFiveDigraph`,
  `Papers.arxiv_2505_21450.not_isPushableToDAG_nonPushableDAGFiveDigraph`,
  `Papers.arxiv_2505_21450.nonPushableDAGFiveDigraph_benchmark`

## Source correspondence

- `main.tex`:
  - Claim 4.6 (second case, lines 576–616):
    `oneCopStrongCaptures_of_nonEdge_case_two`.
  - Claim 4.6 (lines 496–619):
    `exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge`.
  - Lemma 4.3 (lines 369–382 and 620–622): `lemmaRegular_base`,
    `lemmaRegular_step`, and
    `exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four`.
  - Lemma 1.4 (lines 265–267 and 625–631):
    `isStrongPushCopWin_one_of_isRegularOfDegree_four`,
    `strongPushCopNumber_eq_one_of_isRegularOfDegree_four`,
    `isStrongPushCopWin_one_of_isRegularOfDegree_four_of_finite`, and
    `strongPushCopNumber_eq_one_of_isRegularOfDegree_four_of_finite`.
  - Theorem 1.5 (lines 272–274 and 633–638):
    `isStrongPushCopWin_one_of_maxDegree_le_four`,
    `strongPushCopNumber_eq_one_of_maxDegree_le_four`, and
    `strongPushCopNumber_eq_one_of_forall_ncard_neighborSet_le_four`.
-/

public section

namespace Papers.arxiv_2505_21450

/-! ### 1. Second-Out-Neighborhood Non-Edge Case Analysis -/

section NonEdgeCaseTwo
variable {V : Type*}

private lemma adj_left_of_eq_pair {D : Digraph V} {u a b : V}
    (hout : D.outNeighborSet u = {a, b}) : D.Adj u a :=
  Digraph.mem_outNeighborSet_iff.mp (hout ▸ Set.mem_insert a {b})

private lemma adj_right_of_eq_pair {D : Digraph V} {u a b : V}
    (hout : D.outNeighborSet u = {a, b}) : D.Adj u b :=
  Digraph.mem_outNeighborSet_iff.mp (hout ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))

private lemma pair_diff_left {a b : V} (hab : a ≠ b) : ({a, b} : Set V) \ {a} = {b} := by
  ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, hza⟩ ↦ hz.resolve_left hza, fun hzb ↦ ⟨.inr hzb, hzb ▸ hab.symm⟩⟩

private lemma pair_diff_right {a b : V} (hab : a ≠ b) : ({a, b} : Set V) \ {b} = {a} := by
  rw [Set.pair_comm a b]; exact pair_diff_left hab.symm

private lemma outDegree_eq_one_of_eq_singleton [Fintype V] {D : Digraph V} {u a : V}
    (hout : D.outNeighborSet u = {a}) : D.outDegree u = 1 := by
  rw [Digraph.outDegree_eq_ncard, hout, Set.ncard_singleton]

private lemma outDegree_pushVertex_le_of_not_adj_rev [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {v w : V} (hne : w ≠ v) (hnrev : ¬ D.Adj w v) :
    (pushVertex D w).outDegree v ≤ D.outDegree v := by
  by_cases hvw : D.Adj v w
  · rw [outDegree_pushVertex_of_adj hD hvw]; omega
  · rw [outDegree_pushVertex_of_not_adj hne hvw hnrev]

private lemma ne_of_not_adj_of_adj_out {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) {x y z : V} (hnadj : ¬ G.Adj x y) (hadj : D.Adj x z) :
    y ≠ z :=
  fun heq ↦ hnadj (heq ▸ hD.adj_of_adj hadj)

private lemma purePushTrapsWithin_of_push_right_nonadj {n : ℕ} {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂})
    (hwin : (pushVertex D y).IsOrientationOf G →
      (pushVertex D y).outNeighborSet x = {x₁, x₂} →
      PurePushTrapsWithin n (pushVertex D y) x) :
    PurePushTrapsWithin (n + 1) D u := by
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD.isOriented
    (Set.pair_comm x y ▸ hout_u) hxy_ne.symm ?_
  have hout₁_x : (pushVertex D y).outNeighborSet x = {x₁, x₂} := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hD hxy_ne.symm hnadj_xy, hout_x]
  exact hwin (isOrientationOf_pushVertex_iff.mpr hD) hout₁_x

private lemma purePushTrapsWithin_one_of_outNeighbor_pair_visited [Fintype V]
    {G : SimpleGraph V} {E : Digraph V} (hE : E.IsOrientationOf G) {x x₁ x₂ : V}
    (hout_x : E.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hdeg_x1 : E.outDegree x₁ ≤ 1) : PurePushTrapsWithin 1 E x := by
  refine purePushTrapsWithin_of_push_outNeighbor_pair hE.isOriented
    (Set.pair_comm x₁ x₂ ▸ hout_x) hx12_ne.symm ?_
  have hdeg' : (pushVertex E x₂).outDegree x₁ = E.outDegree x₁ :=
    IsOrientationOf.outDegree_pushVertex_of_not_adj hE hx12_ne.symm hnadj_x12
  exact purePushTrapsWithin_zero_of_outDegree_le_one
    (isOriented_pushVertex_iff.mpr hE.isOriented) (hdeg' ▸ hdeg_x1)

private lemma purePushTrapsWithin_two_of_push_right_visited [Fintype V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hdeg₁_x1 : (pushVertex D y).outDegree x₁ ≤ 1) :
    PurePushTrapsWithin 2 D u :=
  purePushTrapsWithin_of_push_right_nonadj hD hout_u hxy_ne hnadj_xy hout_x fun hD₁ hout₁_x ↦
    purePushTrapsWithin_one_of_outNeighbor_pair_visited hD₁ hout₁_x hx12_ne hnadj_x12 hdeg₁_x1

/-- Subcase where `x₁ ∉ D.outNeighborSet y`: pushing `y` forces `u → x` without increasing
`outDegree x₁`, and pushing `x₂` forces `x → x₁` where `outDegree x₁ ≤ 1`. -/
private lemma purePushTrapsWithin_two_of_nonEdge_not_adj_y_x1 [Fintype V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hnadj_x12 : ¬ G.Adj x₁ x₂) (hnyx1 : ¬ D.Adj y x₁) :
    PurePushTrapsWithin 2 D u := by
  have hy_ne_x1 : y ≠ x₁ :=
    ne_of_not_adj_of_adj_out hD hnadj_xy (adj_left_of_eq_pair hout_x)
  exact purePushTrapsWithin_two_of_push_right_visited hD hout_u hxy_ne hnadj_xy hout_x hx12_ne
    hnadj_x12 ((outDegree_pushVertex_le_of_not_adj_rev hD.isOriented hy_ne_x1 hnyx1).trans hvis_x1)

/-- Subcase where `x₁` is a common out-neighbor and `D.outDegree x₂ ≠ 2`: double-pushing `y`
forces the robber to step from `x` in `D`, where every destination is trapped within `1` move. -/
private lemma purePushTrapsWithin_three_of_common_visited_outDegree_ne_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hx2_ne2 : D.outDegree x₂ ≠ 2) :
    PurePushTrapsWithin 3 D u := by
  refine purePushTrapsWithin_of_double_push_outNeighbor_pair hD.isOriented hout_u hxy_ne
    fun r' hr' ↦ ?_
  rcases hr' with rfl | hxr'
  · exact purePushTrapsWithin_one_of_outNeighbor_pair_visited hD hout_x hx12_ne hnadj_x12 hvis_x1
  · have hmem : r' ∈ ({x₁, x₂} : Set V) := hout_x ▸ Digraph.mem_outNeighborSet_iff.mpr hxr'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hr' | hr' <;> subst r'
    · exact purePushTrapsWithin_of_outDegree_le_one hD.isOriented hvis_x1
    · have hx2_le3 : D.outDegree x₂ ≤ 3 := outDegree_le_three_of_adj hreg hD hxr'
      by_cases hx2_le1 : D.outDegree x₂ ≤ 1
      · exact purePushTrapsWithin_of_outDegree_le_one hD.isOriented hx2_le1
      · have hx2_eq3 : D.outDegree x₂ = 3 := by omega
        have hin_x2 : D.inNeighborSet x₂ = {x} :=
          inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD hx2_eq3 hxr'
        refine purePushTrapsWithin_of_push_self_inNeighbor_singleton hD.isOriented hin_x2 ?_
        have hout_x' : (pushVertex D x₂).outNeighborSet x = {x₁} := by
          rw [outNeighborSet_pushVertex_of_adj hD.isOriented hxr', hout_x,
            pair_diff_right hx12_ne]
        exact purePushTrapsWithin_of_outNeighborSet_eq_singleton
          (isOriented_pushVertex_iff.mpr hD.isOriented) hout_x'

/-- Subcase where `D.outNeighborSet x = D.outNeighborSet y = {x₁, x₂}` and `D.outDegree x₂ = 2`:
pushing `y`, then `x₁`, then `x₂` forces `u → x → x₂ → x` with empty out-neighborhood at `x`. -/
private lemma purePushTrapsWithin_three_of_common_visited_eq_second [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hout_y : D.outNeighborSet y = {x₁, x₂}) (hx2_deg : D.outDegree x₂ = 2) :
    PurePushTrapsWithin 3 D u := by
  have hxx2 : D.Adj x x₂ := adj_right_of_eq_pair hout_x
  have hyx2 : D.Adj y x₂ := adj_right_of_eq_pair hout_y
  have hin_x2 : D.inNeighborSet x₂ = {x, y} :=
    inNeighborSet_eq_pair_of_outDegree_eq_two hreg hD hx2_deg hxx2 hyx2 hxy_ne
  refine purePushTrapsWithin_of_push_right_nonadj hD hout_u hxy_ne hnadj_xy hout_x
    fun hD₁ hout₁_x ↦ ?_
  have hin₁_x2 : (pushVertex D y).inNeighborSet x₂ = {x} := by
    rw [inNeighborSet_pushVertex_of_adj_rev hD.isOriented hyx2, hin_x2, pair_diff_right hxy_ne]
  refine purePushTrapsWithin_of_push_outNeighbor_pair hD₁.isOriented hout₁_x hx12_ne ?_
  set D₂ := pushVertex (pushVertex D y) x₁
  have hD₂ : D₂.IsOriented := isOriented_pushVertex_iff.mpr hD₁.isOriented
  have hout₂_x : D₂.outNeighborSet x = {x₂} := by
    rw [outNeighborSet_pushVertex_of_adj hD₁.isOriented (adj_left_of_eq_pair hout₁_x), hout₁_x,
      pair_diff_left hx12_ne]
  have hin₂_x2 : D₂.inNeighborSet x₂ = {x} := by
    rw [inNeighborSet_pushVertex_of_not_adj hx12_ne
      (fun h ↦ hnadj_x12 (hD₁.adj_of_adj h).symm) (fun h ↦ hnadj_x12 (hD₁.adj_of_adj h)),
      hin₁_x2]
  exact purePushTrapsWithin_of_push_self_inNeighbor_singleton hD₂ hin₂_x2
    (.already (isTrapped_pushVertex_of_outNeighborSet_eq_singleton hD₂ hout₂_x))

/-- Subcase where `x₂ ≠ y₂`, `D.outDegree x₂ = 2`, and `G.Adj y x₂`: since `x₂ ∉ {x₁, y₂}`, the
edge `{y, x₂}` is oriented `x₂ → y`, so pushing `y` then `x₁` forces `u → x → x₂` where
`outDegree x₂ = 1`. -/
private lemma purePushTrapsWithin_two_of_common_visited_adj_cross [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hout_y : D.outNeighborSet y = {x₁, y₂}) (hx2y2_ne : x₂ ≠ y₂)
    (hx2_deg : D.outDegree x₂ = 2) (hadj_yx2 : G.Adj y x₂) :
    PurePushTrapsWithin 2 D u := by
  have hnyx2 : ¬ D.Adj y x₂ := fun hyx2 ↦ by
    have hmem : x₂ ∈ ({x₁, y₂} : Set V) := hout_y ▸ Digraph.mem_outNeighborSet_iff.mpr hyx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.elim hx12_ne.symm hx2y2_ne
  have hx2y : D.Adj x₂ y := (hD.adj_or_adj_of_adj hadj_yx2).resolve_left hnyx2
  have hdeg₁_x2 : (pushVertex D y).outDegree x₂ ≤ 1 := by
    rw [outDegree_pushVertex_of_adj hD.isOriented hx2y, hx2_deg]
  exact purePushTrapsWithin_two_of_push_right_visited hD hout_u hxy_ne hnadj_xy
    (Set.pair_comm x₁ x₂ ▸ hout_x) hx12_ne.symm (fun h ↦ hnadj_x12 h.symm) hdeg₁_x2

/-- Subcase where `D.Adj y x₁` and `D.outDegree x₁ = 0`: pushing `y` then `x₂` forces `u → x → x₁`
where `outDegree x₁ = 1`. -/
private lemma purePushTrapsWithin_two_of_common_visited_outDegree_zero [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) {u x y x₁ x₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hyx1 : D.Adj y x₁) (hx1_zero : D.outDegree x₁ = 0) :
    PurePushTrapsWithin 2 D u := by
  have hdeg₁_x1 : (pushVertex D y).outDegree x₁ ≤ 1 := by
    rw [outDegree_pushVertex_of_adj_rev hD.isOriented hyx1, hx1_zero]
  exact purePushTrapsWithin_two_of_push_right_visited hD hout_u hxy_ne hnadj_xy hout_x hx12_ne
    hnadj_x12 hdeg₁_x1

section ShortestPathToNeighborhood

private lemma oneCopStrongCaptures_of_push_two_chain {G : SimpleGraph V} (hconn : G.Connected)
    {E : Digraph V} (hE : E.IsOrientationOf G) {u x y a b c : V}
    (hout_u : E.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : E.outNeighborSet x = {a, b}) (hab : a ≠ b)
    (hwin : OneCopStrongCaptures (pushVertex (pushVertex E y) a) c b) :
    OneCopStrongCaptures E c u := by
  refine oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE (Set.pair_comm x y ▸ hout_u)
    hxy_ne.symm ?_
  have hout₁_x : (pushVertex E y).outNeighborSet x = {a, b} := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE hxy_ne.symm hnadj_xy, hout_x]
  exact oneCopStrongCaptures_of_push_outNeighbor_pair hconn
    (isOrientationOf_pushVertex_iff.mpr hE) hout₁_x hab hwin

private lemma oneCopStrongCaptures_of_mem_coreSet {G : SimpleGraph V} (hconn : G.Connected)
    {E : Digraph V} (hE : E.IsOrientationOf G) {u x y x₁ x₂ y₂ c : V}
    (hout_u : E.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : E.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hout_y : E.outNeighborSet y = {x₁, y₂}) (hx1y2_ne : x₁ ≠ y₂)
    (hc : c ∈ ({u, x, y, x₁, x₂, y₂} : Set V)) :
    OneCopStrongCaptures E c u := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with hc | hc | hc | hc | hc | hc <;> subst c
  · exact .of_eq rfl
  · exact oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE (Set.pair_comm x y ▸ hout_u)
      hxy_ne.symm (.of_eq rfl)
  · exact oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE hout_u hxy_ne (.of_eq rfl)
  · exact oneCopStrongCaptures_of_push_two_chain hconn hE hout_u hxy_ne hnadj_xy
      (Set.pair_comm x₁ x₂ ▸ hout_x) hx12_ne.symm (.of_eq rfl)
  · exact oneCopStrongCaptures_of_push_two_chain hconn hE hout_u hxy_ne hnadj_xy hout_x hx12_ne
      (.of_eq rfl)
  · exact oneCopStrongCaptures_of_push_two_chain hconn hE (Set.pair_comm x y ▸ hout_u)
      hxy_ne.symm (fun h ↦ hnadj_xy h.symm) hout_y hx1y2_ne (.of_eq rfl)

private lemma oneCopStrongCaptures_of_notMem_adj_x1 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {E : Digraph V} (hE : E.IsOrientationOf G) {u x y x₁ x₂ c : V}
    (hout_u : E.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : E.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hyx1 : E.Adj y x₁) (hx1_deg : E.outDegree x₁ = 1) (hc_ne_y : c ≠ y) (hc_ne_x2 : c ≠ x₂)
    (hadj_x1c : G.Adj x₁ c) :
    OneCopStrongCaptures E c u := by
  have hx1_ne_y : x₁ ≠ y := (hE.isLoopless.ne_of_adj hyx1).symm
  refine oneCopStrongCaptures_of_push_two_chain hconn hE hout_u hxy_ne hnadj_xy
    (Set.pair_comm x₁ x₂ ▸ hout_x) hx12_ne.symm ?_
  set E₁ := pushVertex E y
  have hE₁ : E₁.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hE
  set E₂ := pushVertex E₁ x₂
  have hE₂ : E₂.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hE₁
  rcases hE.adj_or_adj_of_adj hadj_x1c with hx1c | hcx1
  · have hout_x1 : E.outNeighborSet x₁ = {c} :=
      outNeighborSet_eq_singleton_of_outDegree_eq_one hx1_deg hx1c
    have hout₁_x1 : E₁.outNeighborSet x₁ = {y, c} := by
      rw [outNeighborSet_pushVertex_of_adj_rev hE.isOriented hyx1, hout_x1]
    have hout₂_x1 : E₂.outNeighborSet x₁ = {y, c} := by
      rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE₁ hx12_ne.symm hnadj_x12,
        hout₁_x1]
    exact oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE₂ hout₂_x1 hc_ne_y.symm
      (.of_eq rfl)
  · have h₁cx1 : E₁.Adj c x₁ := (pushVertex_adj_of_ne hc_ne_y hx1_ne_y).mpr hcx1
    have h₂cx1 : E₂.Adj c x₁ := (pushVertex_adj_of_ne hc_ne_x2 hx12_ne).mpr h₁cx1
    exact .of_adj h₂cx1

private lemma oneCopStrongCaptures_of_notMem_adj_second [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {E : Digraph V} (hE : E.IsOrientationOf G) {u x y x₁ x₂ c : V}
    (hout_u : E.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : E.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hnadj_yx2 : ¬ G.Adj y x₂) (hx2_deg : E.outDegree x₂ = 2)
    (hc_ne_y : c ≠ y) (hc_ne_x1 : c ≠ x₁) (hadj_x2c : G.Adj x₂ c) :
    OneCopStrongCaptures E c u := by
  have hy_ne_x2 : y ≠ x₂ :=
    ne_of_not_adj_of_adj_out hE hnadj_xy (adj_right_of_eq_pair hout_x)
  refine oneCopStrongCaptures_of_push_two_chain hconn hE hout_u hxy_ne hnadj_xy hout_x hx12_ne ?_
  set E₁ := pushVertex E y
  have hE₁ : E₁.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hE
  set E₂ := pushVertex E₁ x₁
  have hE₂ : E₂.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hE₁
  have hout₁_x2 : E₁.outNeighborSet x₂ = E.outNeighborSet x₂ :=
    IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE hy_ne_x2 (fun h ↦ hnadj_yx2 h.symm)
  have hout₂_x2 : E₂.outNeighborSet x₂ = E.outNeighborSet x₂ := by
    rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE₁ hx12_ne
      (fun h ↦ hnadj_x12 h.symm), hout₁_x2]
  have hdeg₂_x2 : E₂.outDegree x₂ = 2 := by
    rw [Digraph.outDegree_eq_ncard, hout₂_x2, ← Digraph.outDegree_eq_ncard, hx2_deg]
  rcases hE.adj_or_adj_of_adj hadj_x2c with hx2c | hcx2
  · have h₂x2c : E₂.Adj x₂ c :=
      Digraph.mem_outNeighborSet_iff.mp (hout₂_x2.symm ▸ Digraph.mem_outNeighborSet_iff.mpr hx2c)
    obtain ⟨w', hw'_ne, hout₂_pair⟩ := exists_other_outNeighbor_of_outDegree_eq_two hdeg₂_x2 h₂x2c
    exact oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE₂
      (Set.pair_comm c w' ▸ hout₂_pair) hw'_ne (.of_eq rfl)
  · have h₁cx2 : E₁.Adj c x₂ := (pushVertex_adj_of_ne hc_ne_y hy_ne_x2.symm).mpr hcx2
    have h₂cx2 : E₂.Adj c x₂ := (pushVertex_adj_of_ne hc_ne_x1 hx12_ne.symm).mpr h₁cx2
    exact .of_adj h₂cx2

private lemma oneCopStrongCaptures_of_mem_extNeighborhood [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {E : Digraph V} (hE : E.IsOrientationOf G) {u x y x₁ x₂ y₂ c : V}
    (hout_u : E.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : E.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hout_y : E.outNeighborSet y = {x₁, y₂}) (hx1y2_ne : x₁ ≠ y₂) (hnadj_x1y2 : ¬ G.Adj x₁ y₂)
    (hnadj_yx2 : ¬ G.Adj y x₂) (hnadj_xy2 : ¬ G.Adj x y₂)
    (hx1_deg : E.outDegree x₁ = 1) (hx2_deg : E.outDegree x₂ = 2) (hy2_deg : E.outDegree y₂ = 2)
    (hcU : c ∈ ({u, x, y, x₁, x₂, y₂} : Set V) ∨
      ∃ q ∈ ({u, x, y, x₁, x₂, y₂} : Set V), G.Adj q c) :
    OneCopStrongCaptures E c u := by
  by_cases hc_core : c ∈ ({u, x, y, x₁, x₂, y₂} : Set V)
  · exact oneCopStrongCaptures_of_mem_coreSet hconn hE hout_u hxy_ne hnadj_xy hout_x hx12_ne
      hout_y hx1y2_ne hc_core
  · obtain ⟨q, hq, hadj_qc⟩ := hcU.resolve_left hc_core
    have hne : c ≠ u ∧ c ≠ x ∧ c ≠ y ∧ c ≠ x₁ ∧ c ≠ x₂ ∧ c ≠ y₂ := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hc_core
    rcases hne with ⟨_, hc_ne_x, hc_ne_y, hc_ne_x1, hc_ne_x2, hc_ne_y2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq | hq | hq | hq <;> subst q
    · have hnot_uc : ¬ E.Adj u c := fun huc ↦ by
        have hm : c ∈ ({x, y} : Set V) := hout_u ▸ Digraph.mem_outNeighborSet_iff.mpr huc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        exact hm.elim hc_ne_x hc_ne_y
      exact .of_adj ((hE.adj_or_adj_of_adj hadj_qc).resolve_left hnot_uc)
    · have hnot_xc : ¬ E.Adj x c := fun hxc ↦ by
        have hm : c ∈ ({x₁, x₂} : Set V) := hout_x ▸ Digraph.mem_outNeighborSet_iff.mpr hxc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        exact hm.elim hc_ne_x1 hc_ne_x2
      have hcx : E.Adj c x := (hE.adj_or_adj_of_adj hadj_qc).resolve_left hnot_xc
      refine oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE (Set.pair_comm x y ▸ hout_u)
        hxy_ne.symm ?_
      exact .of_adj ((pushVertex_adj_of_ne hc_ne_y hxy_ne).mpr hcx)
    · have hnot_yc : ¬ E.Adj y c := fun hyc ↦ by
        have hm : c ∈ ({x₁, y₂} : Set V) := hout_y ▸ Digraph.mem_outNeighborSet_iff.mpr hyc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        exact hm.elim hc_ne_x1 hc_ne_y2
      have hcy : E.Adj c y := (hE.adj_or_adj_of_adj hadj_qc).resolve_left hnot_yc
      refine oneCopStrongCaptures_of_push_outNeighbor_pair hconn hE hout_u hxy_ne ?_
      exact .of_adj ((pushVertex_adj_of_ne hc_ne_x hxy_ne.symm).mpr hcy)
    · exact oneCopStrongCaptures_of_notMem_adj_x1 hconn hE hout_u hxy_ne hnadj_xy hout_x hx12_ne
        hnadj_x12 (adj_left_of_eq_pair hout_y) hx1_deg hc_ne_y hc_ne_x2 hadj_qc
    · exact oneCopStrongCaptures_of_notMem_adj_second hconn hE hout_u hxy_ne hnadj_xy hout_x
        hx12_ne hnadj_x12 hnadj_yx2 hx2_deg hc_ne_y hc_ne_x1 hadj_qc
    · exact oneCopStrongCaptures_of_notMem_adj_second hconn hE (Set.pair_comm x y ▸ hout_u)
        hxy_ne.symm (fun h ↦ hnadj_xy h.symm) hout_y hx1y2_ne hnadj_x1y2 hnadj_xy2 hy2_deg
        hc_ne_x hc_ne_x1 hadj_qc

/-- Shortest-path walk to the closed `G`-neighborhood of `{u, x, y, x₁, x₂, y₂}` when
`D.outDegree x₁ = 1`, `D.outDegree x₂ = D.outDegree y₂ = 2`, `¬ G.Adj y x₂`, and
`¬ G.Adj x y₂`. -/
private lemma oneCopStrongCaptures_of_common_visited_outDegree_one [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {u x y x₁ x₂ y₂ : V} (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y)
    (hnadj_xy : ¬ G.Adj x y) (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hnadj_x12 : ¬ G.Adj x₁ x₂) (hout_y : D.outNeighborSet y = {x₁, y₂}) (hx1y2_ne : x₁ ≠ y₂)
    (hnadj_x1y2 : ¬ G.Adj x₁ y₂) (hnadj_yx2 : ¬ G.Adj y x₂) (hnadj_xy2 : ¬ G.Adj x y₂)
    (hx1_deg : D.outDegree x₁ = 1) (hx2_deg : D.outDegree x₂ = 2) (hy2_deg : D.outDegree y₂ = 2)
    (c : V) : OneCopStrongCaptures D c u := by
  let coreSet : Set V := {u, x, y, x₁, x₂, y₂}
  let U : Set V := {z : V | z ∈ coreSet ∨ ∃ q ∈ coreSet, G.Adj q z}
  have htrap_move : ∀ {E : Digraph V}, E.IsOrientationOf G →
      (∀ q ∈ coreSet, E.outNeighborSet q = D.outNeighborSet q) →
      ∀ c₀ r' : V, E.Adj u r' → OneCopStrongCaptures E c₀ r' := by
    intro E hE hagree c₀ r' hur'
    have houtE_u : E.outNeighborSet u = {x, y} :=
      (hagree u (by simp [coreSet])).trans hout_u
    have houtE_x : E.outNeighborSet x = {x₁, x₂} :=
      (hagree x (by simp [coreSet])).trans hout_x
    have houtE_y : E.outNeighborSet y = {x₁, y₂} :=
      (hagree y (by simp [coreSet])).trans hout_y
    have hdegE_x1 : E.outDegree x₁ ≤ 1 := by
      rw [Digraph.outDegree_eq_ncard, hagree x₁ (by simp [coreSet]),
        ← Digraph.outDegree_eq_ncard, hx1_deg]
    have hmem : r' ∈ ({x, y} : Set V) := houtE_u ▸ Digraph.mem_outNeighborSet_iff.mpr hur'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact (purePushTrapsWithin_one_of_outNeighbor_pair_visited hE houtE_x hx12_ne hnadj_x12
        hdegE_x1).toOneCopStrongCaptures hconn hE c₀
    · exact (purePushTrapsWithin_one_of_outNeighbor_pair_visited hE houtE_y hx1y2_ne hnadj_x1y2
        hdegE_x1).toOneCopStrongCaptures hconn hE c₀
  suffices ∀ (d : ℕ) {E : Digraph V}, E.IsOrientationOf G →
      (∀ q ∈ coreSet, E.outNeighborSet q = D.outNeighborSet q) →
      ∀ c₀ : V, G.dist c₀ u = d → OneCopStrongCaptures E c₀ u from
    this (G.dist c u) hD (fun _ _ ↦ rfl) c rfl
  intro d
  induction d with
  | zero =>
    intro E _ _ c₀ hd
    exact .of_eq (hconn.dist_eq_zero_iff.mp hd).symm
  | succ k ih =>
    intro E hE hagree c₀ hd
    by_cases hcU : c₀ ∈ U
    · have houtE_u := (hagree u (by simp [coreSet])).trans hout_u
      have houtE_x := (hagree x (by simp [coreSet])).trans hout_x
      have houtE_y := (hagree y (by simp [coreSet])).trans hout_y
      have hdegE_x1 : E.outDegree x₁ = 1 := by
        rw [Digraph.outDegree_eq_ncard, hagree x₁ (by simp [coreSet]),
          ← Digraph.outDegree_eq_ncard, hx1_deg]
      have hdegE_x2 : E.outDegree x₂ = 2 := by
        rw [Digraph.outDegree_eq_ncard, hagree x₂ (by simp [coreSet]),
          ← Digraph.outDegree_eq_ncard, hx2_deg]
      have hdegE_y2 : E.outDegree y₂ = 2 := by
        rw [Digraph.outDegree_eq_ncard, hagree y₂ (by simp [coreSet]),
          ← Digraph.outDegree_eq_ncard, hy2_deg]
      exact oneCopStrongCaptures_of_mem_extNeighborhood hconn hE houtE_u hxy_ne hnadj_xy houtE_x
        hx12_ne hnadj_x12 houtE_y hx1y2_ne hnadj_x1y2 hnadj_yx2 hnadj_xy2 hdegE_x1 hdegE_x2
        hdegE_y2 hcU
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c₀ u
      rw [hd] at hp
      cases p with
      | nil => cases hp
      | @cons _ c' _ hcc' p' =>
        simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
        have hdc'_le : G.dist c' u ≤ k := hp ▸ G.dist_le p'
        have htri : G.dist c₀ u ≤ G.dist c₀ c' + G.dist c' u := hconn.dist_triangle
        have hdcc' : G.dist c₀ c' = 1 := G.dist_eq_one_iff_adj.mpr hcc'
        have hdc' : G.dist c' u = k := by omega
        by_cases hecc' : E.Adj c₀ c'
        · refine .move c' (.inr hecc') fun _ r' hr' ↦ ?_
          rcases hr' with rfl | hur'
          · exact ih hE hagree c' hdc'
          · exact htrap_move hE hagree c' r' hur'
        · have hec'c : E.Adj c' c₀ := (hE.adj_or_adj_of_adj hcc').resolve_left hecc'
          have hE' : (pushVertex E c₀).IsOrientationOf G :=
            isOrientationOf_pushVertex_iff.mpr hE
          have hagree' : ∀ q ∈ coreSet,
              (pushVertex E c₀).outNeighborSet q = D.outNeighborSet q := by
            intro q hq
            have hne_cq : c₀ ≠ q := fun heq ↦ hcU (.inl (heq ▸ hq))
            have hnadj_qc : ¬ G.Adj q c₀ := fun hqc ↦ hcU (.inr ⟨q, hq, hqc⟩)
            rw [IsOrientationOf.outNeighborSet_pushVertex_of_not_adj hE hne_cq hnadj_qc]
            exact hagree q hq
          have he'cc' : (pushVertex E c₀).Adj c₀ c' :=
            (pushVertex_adj_self_left hcc'.ne.symm).mpr hec'c
          refine .push c₀ fun _ r₁ hr₁ ↦ ?_
          rcases hr₁ with rfl | hur₁
          · refine .move c' (.inr he'cc') fun _ r₂ hr₂ ↦ ?_
            rcases hr₂ with rfl | hur₂
            · exact ih hE' hagree' c' hdc'
            · exact htrap_move hE' hagree' c' r₂ hur₂
          · exact htrap_move hE' hagree' c₀ r₁ hur₁

end ShortestPathToNeighborhood

private lemma oneCopStrongCaptures_of_common_visited_nonEdge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂) (hnadj_x12 : ¬ G.Adj x₁ x₂)
    (hout_y : D.outNeighborSet y = {x₁, y₂}) (hx1y2_ne : x₁ ≠ y₂) (hnadj_x1y2 : ¬ G.Adj x₁ y₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (c : V) :
    OneCopStrongCaptures D c u := by
  by_cases hx2_ne2 : D.outDegree x₂ ≠ 2
  · exact (purePushTrapsWithin_three_of_common_visited_outDegree_ne_two hreg hD hout_u hxy_ne
      hout_x hx12_ne hvis_x1 hnadj_x12 hx2_ne2).toOneCopStrongCaptures hconn hD c
  · push Not at hx2_ne2
    by_cases hy2_ne2 : D.outDegree y₂ ≠ 2
    · exact (purePushTrapsWithin_three_of_common_visited_outDegree_ne_two hreg hD
        (Set.pair_comm x y ▸ hout_u) hxy_ne.symm hout_y hx1y2_ne hvis_x1 hnadj_x1y2
        hy2_ne2).toOneCopStrongCaptures hconn hD c
    · push Not at hy2_ne2
      by_cases hx2y2 : y₂ = x₂
      · subst hx2y2
        exact (purePushTrapsWithin_three_of_common_visited_eq_second hreg hD hout_u hxy_ne hnadj_xy
          hout_x hx12_ne hnadj_x12 hout_y hx2_ne2).toOneCopStrongCaptures hconn hD c
      · by_cases hadj_yx2 : G.Adj y x₂
        · exact (purePushTrapsWithin_two_of_common_visited_adj_cross hD hout_u hxy_ne hnadj_xy
            hout_x hx12_ne hnadj_x12 hout_y (Ne.symm hx2y2) hx2_ne2
            hadj_yx2).toOneCopStrongCaptures hconn hD c
        · by_cases hadj_xy2 : G.Adj x y₂
          · exact (purePushTrapsWithin_two_of_common_visited_adj_cross hD
              (Set.pair_comm x y ▸ hout_u) hxy_ne.symm (fun h ↦ hnadj_xy h.symm) hout_y hx1y2_ne
              hnadj_x1y2 hout_x hx2y2 hy2_ne2 hadj_xy2).toOneCopStrongCaptures hconn hD c
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvis_x1 with hx1_zero | hx1_one
            · exact (purePushTrapsWithin_two_of_common_visited_outDegree_zero hD hout_u hxy_ne
                hnadj_xy hout_x hx12_ne hnadj_x12 (adj_left_of_eq_pair hout_y)
                hx1_zero).toOneCopStrongCaptures hconn hD c
            · exact oneCopStrongCaptures_of_common_visited_outDegree_one hconn hD hout_u hxy_ne
                hnadj_xy hout_x hx12_ne hnadj_x12 hout_y hx1y2_ne hnadj_x1y2 hadj_yx2 hadj_xy2
                hx1_one hx2_ne2 hy2_ne2 c

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, when `u` has
non-adjacent out-neighbors `x ≠ y` whose size-`2` out-neighborhoods `{x₁, x₂}` and `{y₁, y₂}`
contain vertices `x₁` and `y₁` of out-degree at most `1` and span no edges in `G`
(`¬ G.Adj x₁ x₂` and `¬ G.Adj y₁ y₂`), one strong-push cop captures a robber at `u` from any
initial cop vertex `c`. -/
theorem oneCopStrongCaptures_of_nonEdge_case_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {u x y x₁ x₂ y₁ y₂ : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hout_x : D.outNeighborSet x = {x₁, x₂}) (hx12_ne : x₁ ≠ x₂)
    (hout_y : D.outNeighborSet y = {y₁, y₂}) (hy12_ne : y₁ ≠ y₂)
    (hvis_x1 : D.outDegree x₁ ≤ 1) (hvis_y1 : D.outDegree y₁ ≤ 1)
    (hnadj_x12 : ¬ G.Adj x₁ x₂) (hnadj_y12 : ¬ G.Adj y₁ y₂) (c : V) :
    OneCopStrongCaptures D c u := by
  by_cases hyx1 : D.Adj y x₁
  · have hmem : x₁ ∈ ({y₁, y₂} : Set V) := hout_y ▸ Digraph.mem_outNeighborSet_iff.mpr hyx1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact oneCopStrongCaptures_of_common_visited_nonEdge hconn hreg hD hout_u hxy_ne hnadj_xy
        hout_x hx12_ne hnadj_x12 hout_y hy12_ne hnadj_y12 hvis_x1 c
    · exact (purePushTrapsWithin_three_of_common_visited_outDegree_ne_two hreg hD
        (Set.pair_comm x y ▸ hout_u) hxy_ne.symm (Set.pair_comm y₁ x₁ ▸ hout_y) hy12_ne.symm
        hvis_x1 (fun h ↦ hnadj_y12 h.symm) (by omega)).toOneCopStrongCaptures hconn hD c
  · exact (purePushTrapsWithin_two_of_nonEdge_not_adj_y_x1 hD hout_u hxy_ne hnadj_xy hout_x
      hx12_ne hvis_x1 hnadj_x12 hyx1).toOneCopStrongCaptures hconn hD c

end NonEdgeCaseTwo

/-! ### 2. Full Non-Adjacent Out-Neighbor Invariant-or-Capture Step -/

section FullNonEdgeClaim
variable {V : Type*}

private lemma outDegree_pushVertex_outNeighbor_le_one_on_insert [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {S : Set V} (hinv : ∀ w ∈ S, D.outDegree w ≤ 1) {u x y : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hx_deg : D.outDegree x = 2)
    (havoid : ∀ a ∈ D.outNeighborSet x, a ∉ S) :
    ∀ w ∈ insert u S, (pushVertex D x).outDegree w ≤ 1 := by
  intro w hw
  rcases Set.mem_insert_iff.mp hw with hwu | hwS
  · subst w
    have hout' : (pushVertex D x).outNeighborSet u = {y} := by
      rw [outNeighborSet_pushVertex_of_adj hD (adj_left_of_eq_pair hout_u), hout_u,
        pair_diff_left hxy_ne]
    rw [outDegree_eq_one_of_eq_singleton hout']
  · have hdeg_w : D.outDegree w ≤ 1 := hinv w hwS
    have hxw_ne : x ≠ w := fun heq ↦ by subst heq; omega
    have hnadj_xw : ¬ D.Adj x w := fun hxw ↦ havoid w hxw hwS
    exact (outDegree_pushVertex_le_of_not_adj_rev hD hxw_ne hnadj_xw).trans hdeg_w

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, if every `w ∈ S`
satisfies `D.outDegree w ≤ 1` and `D.outNeighborSet u = {x, y}` with `x ≠ y` and `¬ G.Adj x y`,
then either pushing a single vertex establishes `outDegree w ≤ 1` for all `w ∈ insert u S` or one
strong-push cop captures a robber at `u` from any initial cop vertex `c`. -/
theorem exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G)
    {S : Set V} (hinv : ∀ w ∈ S, D.outDegree w ≤ 1) {u x y : V}
    (hout_u : D.outNeighborSet u = {x, y}) (hxy_ne : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (c : V) :
    (∃ z : V, ∀ w ∈ insert u S, (pushVertex D z).outDegree w ≤ 1) ∨
      OneCopStrongCaptures D c u := by
  by_cases hdeg_ne : D.outDegree x ≠ 2 ∨ D.outDegree y ≠ 2
  · exact .inr (oneCopStrongCaptures_of_outDegree_ne_two hconn hreg hD hout_u hxy_ne hnadj_xy
      hdeg_ne c)
  · push Not at hdeg_ne
    obtain ⟨hx_deg, hy_deg⟩ := hdeg_ne
    by_cases havoid_x : ∀ a ∈ D.outNeighborSet x, a ∉ S
    · exact .inl ⟨x, outDegree_pushVertex_outNeighbor_le_one_on_insert hD.isOriented hinv hout_u
        hxy_ne hx_deg havoid_x⟩
    · by_cases havoid_y : ∀ b ∈ D.outNeighborSet y, b ∉ S
      · exact .inl ⟨y, outDegree_pushVertex_outNeighbor_le_one_on_insert hD.isOriented hinv
          (Set.pair_comm x y ▸ hout_u) hxy_ne.symm hy_deg havoid_y⟩
      · push Not at havoid_x havoid_y
        obtain ⟨x₁, hxx1, hx1S⟩ := havoid_x
        obtain ⟨y₁, hyy1, hy1S⟩ := havoid_y
        obtain ⟨x₂, hx21_ne, hout_x⟩ := exists_other_outNeighbor_of_outDegree_eq_two hx_deg hxx1
        obtain ⟨y₂, hy21_ne, hout_y⟩ := exists_other_outNeighbor_of_outDegree_eq_two hy_deg hyy1
        by_cases hadj_12 : G.Adj x₁ x₂ ∨ G.Adj y₁ y₂
        · exact .inr (oneCopStrongCaptures_of_nonEdge_case_one hconn hreg hD hout_u hxy_ne
            hnadj_xy hout_x hx21_ne.symm hout_y hy21_ne.symm (hinv x₁ hx1S) (hinv y₁ hy1S)
            hadj_12 c)
        · obtain ⟨hnadj_x12, hnadj_y12⟩ := not_or.mp hadj_12
          exact .inr (oneCopStrongCaptures_of_nonEdge_case_two hconn hreg hD hout_u hxy_ne
            hnadj_xy hout_x hx21_ne.symm hout_y hy21_ne.symm (hinv x₁ hx1S) (hinv y₁ hy1S)
            hnadj_x12 hnadj_y12 c)

end FullNonEdgeClaim

/-! ### 3. Visited-Vertex Out-Degree Invariant on 4-Regular Orientations -/

section VisitedInvariant
variable {V : Type*}

/-- Base case of the visited-vertex invariant on an orientation `D` of a finite connected
$4$-regular simple graph `G`: for any initial robber vertex `u` and cop vertex `c`, either pushing
a single vertex makes `outDegree u ≤ 1` or one strong-push cop captures `u` from `c`. -/
theorem lemmaRegular_base [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) (c u : V) :
    (∃ z : V, (pushVertex D z).outDegree u ≤ 1) ∨ OneCopStrongCaptures D c u := by
  by_cases hu_le1 : D.outDegree u ≤ 1
  · exact .inr (oneCopStrongCaptures_of_outDegree_le_one hconn hD hu_le1 c)
  · by_cases hu_eq2 : D.outDegree u = 2
    · obtain ⟨x, y, hxy_ne, hout_u⟩ := exists_eq_pair_of_outDegree_eq_two hu_eq2
      refine .inl ⟨x, ?_⟩
      have hout' : (pushVertex D x).outNeighborSet u = {y} := by
        rw [outNeighborSet_pushVertex_of_adj hD.isOriented (adj_left_of_eq_pair hout_u), hout_u,
          pair_diff_left hxy_ne]
      rw [outDegree_eq_one_of_eq_singleton hout']
    · refine .inl ⟨u, ?_⟩
      rw [IsOrientationOf.outDegree_pushVertex_self hD u, hreg u]
      omega

/-- Inductive step of the visited-vertex invariant on an orientation `D` of a finite connected
$4$-regular simple graph `G`: when every `w ∈ S` satisfies `D.outDegree w ≤ 1` and the robber steps
from `v ∈ S` to `u` (`u = v ∨ D.Adj v u`), either pushing a single vertex establishes
`outDegree w ≤ 1` for all `w ∈ insert u S` or one strong-push cop captures `u` from `c`. -/
theorem lemmaRegular_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) {S : Set V} (hinv : ∀ w ∈ S, D.outDegree w ≤ 1) {v u : V}
    (hv : v ∈ S) (hstep : u = v ∨ D.Adj v u) (c : V) :
    (∃ z : V, ∀ w ∈ insert u S, (pushVertex D z).outDegree w ≤ 1) ∨
      OneCopStrongCaptures D c u := by
  rcases hstep with rfl | hvu
  · exact .inr (oneCopStrongCaptures_of_outDegree_le_one hconn hD (hinv u hv) c)
  · have hu_le3 : D.outDegree u ≤ 3 := outDegree_le_three_of_adj hreg hD hvu
    by_cases hu_le1 : D.outDegree u ≤ 1
    · exact .inr (oneCopStrongCaptures_of_outDegree_le_one hconn hD hu_le1 c)
    · by_cases hu_eq3 : D.outDegree u = 3
      · have hv_le1 : D.outDegree v ≤ 1 := hinv v hv
        have hv_pos : 0 < D.outDegree v := Digraph.outDegree_pos_iff.mpr ⟨u, hvu⟩
        have hout_v : D.outNeighborSet v = {u} :=
          outNeighborSet_eq_singleton_of_outDegree_eq_one (by omega) hvu
        have hin_u : D.inNeighborSet u = {v} :=
          inNeighborSet_eq_singleton_of_outDegree_eq_three hreg hD hu_eq3 hvu
        refine .inr (oneCopStrongCaptures_of_push_self_inNeighbor_singleton hconn hD hin_u ?_)
        exact oneCopStrongCaptures_of_isTrapped hconn (isOrientationOf_pushVertex_iff.mpr hD)
          (isTrapped_pushVertex_of_outNeighborSet_eq_singleton hD.isOriented hout_v) c
      · have hu_eq2 : D.outDegree u = 2 := by omega
        obtain ⟨x, y, hxy_ne, hout_u⟩ := exists_eq_pair_of_outDegree_eq_two hu_eq2
        by_cases hxy : G.Adj x y
        · exact .inr (oneCopStrongCaptures_of_outNeighborSet_pair_adj hconn hreg hD hout_u hxy c)
        · exact exists_push_invariant_or_oneCopStrongCaptures_of_nonEdge hconn hreg hD hinv hout_u
            hxy_ne hxy c

/-- Unified visited-vertex invariant theorem on an orientation `D` of a finite connected
$4$-regular simple graph `G`: whenever all previously visited vertices `w ∈ S` satisfy
`D.outDegree w ≤ 1` and the robber occupies `u` (either initially with `S = ∅` or by stepping from
some `v ∈ S`), the cop at `c` either has a strong-legal action establishing `outDegree w ≤ 1` on
`insert u S` or captures the robber from `(D, c, u)`. -/
theorem exists_strongLegal_invariant_or_oneCopStrongCaptures_of_isRegularOfDegree_four
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G)
    {S : Set V} (hinv : ∀ w ∈ S, D.outDegree w ≤ 1) {u : V}
    (hprev : S = ∅ ∨ ∃ v ∈ S, u = v ∨ D.Adj v u) (c : V) :
    (∃ act : CopAction V, act.IsStrongLegal D c ∧
        ∀ w ∈ insert u S, (applyOneCopAction D act).outDegree w ≤ 1) ∨
      OneCopStrongCaptures D c u := by
  rcases hprev with rfl | ⟨v, hv, hstep⟩
  · rcases lemmaRegular_base hconn hreg hD c u with ⟨z, hz⟩ | hcap
    · exact .inl ⟨.push z, trivial, fun w hw ↦ by
        rcases Set.mem_insert_iff.mp hw with hwu | hmem
        · subst w; exact hz
        · exact hmem.elim⟩
    · exact .inr hcap
  · rcases lemmaRegular_step hconn hreg hD hinv hv hstep c with ⟨z, hz⟩ | hcap
    · exact .inl ⟨.push z, trivial, hz⟩
    · exact .inr hcap

end VisitedInvariant

/-! ### 4. Strong-Push Cop Number One on 4-Regular Orientations -/

section FourRegularCopWin
variable {V : Type*}

private lemma oneCopStrongCaptures_of_visited_invariant_aux [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4) (k : ℕ) :
    ∀ {D : Digraph V}, D.IsOrientationOf G → ∀ {S : Set V}, (Sᶜ : Set V).ncard = k →
      (∀ w ∈ S, D.outDegree w ≤ 1) → ∀ {r r' : V}, r ∈ S → (r' = r ∨ D.Adj r r') →
      ∀ c : V, OneCopStrongCaptures D c r' := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro D hD S hk hinv r r' hrS hstep c
    by_cases hr'S : r' ∈ S
    · exact oneCopStrongCaptures_of_outDegree_le_one hconn hD (hinv r' hr'S) c
    · rcases lemmaRegular_step hconn hreg hD hinv hrS hstep c with ⟨z, hz⟩ | hcap
      · have hcompl_eq : insert r' ((insert r' S)ᶜ) = (Sᶜ : Set V) := by
          ext w; by_cases hw : w = r'
          · subst w; simp [hr'S]
          · simp [hw]
        have hnotMem : r' ∉ ((insert r' S)ᶜ : Set V) := by simp
        have hcard : (insert r' ((insert r' S)ᶜ)).ncard = ((insert r' S)ᶜ).ncard + 1 :=
          Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)
        rw [hcompl_eq, hk] at hcard
        refine .push z fun _ r'' hr'' ↦ ?_
        exact ih ((insert r' S)ᶜ).ncard (by omega) (isOrientationOf_pushVertex_iff.mpr hD) rfl hz
          (Set.mem_insert r' S) hr'' c
      · exact hcap

/-- On an orientation `D` of a finite connected $4$-regular simple graph `G`, a single strong-push
cop captures the robber from every initial pair `(c₀, r₀)` of cop and robber vertices. -/
theorem oneCopStrongCaptures_of_isRegularOfDegree_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) (c₀ r₀ : V) : OneCopStrongCaptures D c₀ r₀ := by
  rcases lemmaRegular_base hconn hreg hD c₀ r₀ with ⟨z, hz⟩ | hcap
  · refine .push z fun _ r' hr' ↦ ?_
    exact oneCopStrongCaptures_of_visited_invariant_aux hconn hreg (({r₀}ᶜ : Set V).ncard)
      (isOrientationOf_pushVertex_iff.mpr hD) rfl
      (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hz) (Set.mem_singleton r₀) hr' c₀
  · exact hcap

/-- Every orientation `D` of a finite connected $4$-regular simple graph `G` is 1-cop strong-push
winning. -/
theorem isStrongPushCopWin_one_of_isRegularOfDegree_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) : IsStrongPushCopWin D 1 := by
  obtain ⟨c₀⟩ := hconn.nonempty
  exact isStrongPushCopWin_one_iff.mpr
    ⟨c₀, oneCopStrongCaptures_of_isRegularOfDegree_four hconn hreg hD c₀⟩

/-- Every orientation `D` of a finite connected $4$-regular simple graph `G` has strong-push cop
number `1`. -/
theorem strongPushCopNumber_eq_one_of_isRegularOfDegree_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4) {D : Digraph V}
    (hD : D.IsOrientationOf G) : strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_isRegularOfDegree_four hconn hreg hD)
  omega

/-- `[Finite V]` form of `isStrongPushCopWin_one_of_isRegularOfDegree_four` without
`[DecidableRel G.Adj]`. -/
theorem isStrongPushCopWin_one_of_isRegularOfDegree_four_of_finite [Finite V]
    {G : SimpleGraph V} [hLF : G.LocallyFinite] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G) :
    IsStrongPushCopWin D 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine @isStrongPushCopWin_one_of_isRegularOfDegree_four V _ G _ hconn (fun v ↦ ?_) D hD
  exact (congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ (hLF v))).trans (hreg v)

/-- `[Finite V]` form of `strongPushCopNumber_eq_one_of_isRegularOfDegree_four` without
`[DecidableRel G.Adj]`. -/
theorem strongPushCopNumber_eq_one_of_isRegularOfDegree_four_of_finite [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4) {D : Digraph V} (hD : D.IsOrientationOf G) :
    strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_isRegularOfDegree_four_of_finite hconn hreg hD)
  omega

end FourRegularCopWin

/-! ### 5. Strong-Push Cop Number One on Graphs of Maximum Degree At Most Four -/

section MaxDegreeFourCopWin
variable {V : Type*}

/-- Every orientation `D` of a finite connected simple graph `G` with `G.maxDegree ≤ 4` is 1-cop
strong-push winning. -/
theorem isStrongPushCopWin_one_of_maxDegree_le_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : G.maxDegree ≤ 4) : IsStrongPushCopWin D 1 := by
  by_cases hreg : G.IsRegularOfDegree 4
  · exact isStrongPushCopWin_one_of_isRegularOfDegree_four hconn hreg hD
  · exact isStrongPushCopWin_one_of_maxDegree_le_four_of_not_isRegularOfDegree hconn hD hmax hreg

/-- Every orientation `D` of a finite connected simple graph `G` with `G.maxDegree ≤ 4` has
strong-push cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_maxDegree_le_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : G.maxDegree ≤ 4) : strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_maxDegree_le_four hconn hD hmax)
  omega

/-- `[Finite V]` `ncard` form of `isStrongPushCopWin_one_of_maxDegree_le_four` without
`[Fintype V]` or `[DecidableRel G.Adj]`. -/
theorem isStrongPushCopWin_one_of_forall_ncard_neighborSet_le_four [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : ∀ v : V, (G.neighborSet v).ncard ≤ 4) : IsStrongPushCopWin D 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hmax' : G.maxDegree ≤ 4 := G.maxDegree_le_of_forall_degree_le 4 fun v ↦ by
    rw [← G.ncard_neighborSet v]; exact hmax v
  exact isStrongPushCopWin_one_of_maxDegree_le_four hconn hD hmax'

/-- `[Finite V]` `ncard` form of `strongPushCopNumber_eq_one_of_maxDegree_le_four`: every
orientation `D` of a finite connected simple graph `G` in which every vertex has at most `4`
neighbors satisfies `strongPushCopNumber D = 1`. -/
theorem strongPushCopNumber_eq_one_of_forall_ncard_neighborSet_le_four [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : ∀ v : V, (G.neighborSet v).ncard ≤ 4) : strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_forall_ncard_neighborSet_le_four hconn hD hmax)
  omega

end MaxDegreeFourCopWin

/-! ### 6. Intended-Domain Non-Vacuity and Separation Witnesses -/

section BenchmarkWitnesses

/-- The $6$-vertex octahedral graph $K_{2,2,2}$ on `Fin 6` (the complement of the antipodal
matching `{0, 3}, {1, 4}, {2, 5}`). -/
@[expose, nolint defsWithUnderscore] def octahedronSixGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val + 3) % 6 ≠ j.val
  symm := ⟨fun {i j} ⟨hne, hant⟩ ↦ ⟨hne.symm, by revert i j hne hant; decide⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `octahedronSixGraph`. -/
theorem octahedronSixGraph_def :
    octahedronSixGraph =
      { Adj := fun i j ↦ i ≠ j ∧ (i.val + 3) % 6 ≠ j.val
        symm := octahedronSixGraph.symm
        loopless := octahedronSixGraph.loopless } := rfl

/-- Explicit adjacency characterization for `octahedronSixGraph`. -/
@[simp, grind =] theorem octahedronSixGraph_adj (i j : Fin 6) :
    octahedronSixGraph.Adj i j ↔ i ≠ j ∧ (i.val + 3) % 6 ≠ j.val := .rfl

@[nolint defsWithUnderscore]
instance instDecidableRelOctahedronSixGraphAdj : DecidableRel octahedronSixGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i.val + 3) % 6 ≠ j.val))

/-- Explicit cyclic orientation of `octahedronSixGraph` on `Fin 6` containing the directed
$3$-cycle `0 → 1 → 2 → 0`. -/
@[expose, nolint defsWithUnderscore] def cyclicOctahedronDigraph : Digraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
    (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
    (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
    (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 3))

/-- Definitional unfolding of `cyclicOctahedronDigraph`. -/
theorem cyclicOctahedronDigraph_def :
    cyclicOctahedronDigraph =
      ⟨fun i j ↦
        (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
        (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
        (i = 2 ∧ j = 0) ∨
        (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
        (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
        (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 3))⟩ := rfl

/-- Explicit arc characterization for `cyclicOctahedronDigraph`. -/
@[simp, grind =] theorem cyclicOctahedronDigraph_adj (i j : Fin 6) :
    cyclicOctahedronDigraph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
      (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ j = 0) ∨
      (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
      (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) := .rfl

@[nolint defsWithUnderscore]
instance instDecidableRelCyclicOctahedronDigraphAdj : DecidableRel cyclicOctahedronDigraph.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable <|
    (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
    (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
    (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
    (i = 4 ∧ (j = 2 ∨ j = 5)) ∨
    (i = 5 ∧ (j = 0 ∨ j = 1 ∨ j = 3))

/-- `octahedronSixGraph` is connected. -/
theorem connected_octahedronSixGraph : octahedronSixGraph.Connected := by
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  by_cases h1i : octahedronSixGraph.Adj 1 i
  · by_cases h1j : octahedronSixGraph.Adj 1 j
    · exact h1i.symm.reachable.trans h1j.reachable
    · have hj : j = 1 ∨ j = 4 := by revert j h1j; decide
      rcases hj with rfl | rfl
      · exact h1i.symm.reachable
      · have hi4 : octahedronSixGraph.Adj i 4 := by revert i h1i; decide
        exact hi4.reachable
  · have hi : i = 1 ∨ i = 4 := by revert i h1i; decide
    by_cases h1j : octahedronSixGraph.Adj 1 j
    · rcases hi with rfl | rfl
      · exact h1j.reachable
      · have h4j : octahedronSixGraph.Adj 4 j := by revert j h1j; decide
        exact h4j.reachable
    · have hj : j = 1 ∨ j = 4 := by revert j h1j; decide
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact .refl _
      · exact (show octahedronSixGraph.Adj 1 0 by decide).reachable.trans
          (show octahedronSixGraph.Adj 0 4 by decide).reachable
      · exact (show octahedronSixGraph.Adj 4 0 by decide).reachable.trans
          (show octahedronSixGraph.Adj 0 1 by decide).reachable
      · exact .refl _

/-- `octahedronSixGraph` is strictly non-complete (`octahedronSixGraph ≠ ⊤`). -/
theorem octahedronSixGraph_ne_top : octahedronSixGraph ≠ ⊤ := by
  intro heq
  have hadj : octahedronSixGraph.Adj 0 3 := heq ▸ (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 0 3)
  exact absurd hadj (by decide)

/-- `octahedronSixGraph` is $4$-regular. -/
theorem isRegularOfDegree_four_octahedronSixGraph : octahedronSixGraph.IsRegularOfDegree 4 := by
  intro v
  rw [← octahedronSixGraph.card_neighborFinset_eq_degree]
  revert v; decide

/-- `octahedronSixGraph` has maximum degree `4`. -/
theorem maxDegree_octahedronSixGraph : octahedronSixGraph.maxDegree = 4 := by decide

/-- No $4$-regular finite nonempty graph is `3`-subgraph-degenerate. -/
private lemma not_isSubgraphDegenerate_three_of_isRegularOfDegree_four {W : Type*} [Fintype W]
    [Nonempty W] {G : SimpleGraph W} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) :
    ¬ G.IsSubgraphDegenerate 3 := by
  intro hdeg
  obtain ⟨v, _, hv⟩ := hdeg Set.univ Set.finite_univ Set.univ_nonempty
  have hset : {w ∈ (Set.univ : Set W) | G.Adj v w} = G.neighborSet v := by ext; simp
  rw [hset, G.ncard_neighborSet v, hreg v] at hv
  omega

/-- `cyclicOctahedronDigraph` is an orientation of `octahedronSixGraph`. -/
theorem isOrientationOf_cyclicOctahedronDigraph :
    cyclicOctahedronDigraph.IsOrientationOf octahedronSixGraph := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext i j
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      cyclicOctahedronDigraph_adj, iff_false]
    revert i j; decide
  · ext i j
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      cyclicOctahedronDigraph_adj, octahedronSixGraph_adj]
    revert i j; decide

/-- `cyclicOctahedronDigraph` is not acyclic (`0 → 1 → 2 → 0`). -/
theorem not_isAcyclic_cyclicOctahedronDigraph : ¬ cyclicOctahedronDigraph.IsAcyclic := by
  intro hacyc
  have h01 : cyclicOctahedronDigraph.Adj 0 1 := by decide
  have h12 : cyclicOctahedronDigraph.Adj 1 2 := by decide
  have h20 : cyclicOctahedronDigraph.Adj 2 0 := by decide
  exact hacyc.not_transGen_self 0 (((Relation.TransGen.single h01).tail h12).tail h20)

/-- Joint intended-domain benchmark for `octahedronSixGraph` and `cyclicOctahedronDigraph` on
`Fin 6`. -/
theorem cyclicOctahedronDigraph_benchmark :
    octahedronSixGraph.Connected ∧
      octahedronSixGraph ≠ ⊤ ∧
      octahedronSixGraph.IsRegularOfDegree 4 ∧
      octahedronSixGraph.maxDegree = 4 ∧
      ¬ octahedronSixGraph.IsSubgraphDegenerate 3 ∧
      cyclicOctahedronDigraph.IsOrientationOf octahedronSixGraph ∧
      ¬ cyclicOctahedronDigraph.IsAcyclic ∧
      strongPushCopNumber cyclicOctahedronDigraph = 1 :=
  ⟨connected_octahedronSixGraph, octahedronSixGraph_ne_top,
    isRegularOfDegree_four_octahedronSixGraph, maxDegree_octahedronSixGraph,
    not_isSubgraphDegenerate_three_of_isRegularOfDegree_four
      isRegularOfDegree_four_octahedronSixGraph,
    isOrientationOf_cyclicOctahedronDigraph, not_isAcyclic_cyclicOctahedronDigraph,
    strongPushCopNumber_eq_one_of_isRegularOfDegree_four connected_octahedronSixGraph
      isRegularOfDegree_four_octahedronSixGraph isOrientationOf_cyclicOctahedronDigraph⟩

/-- Tournament orientation of $K_5$ (`⊤ : SimpleGraph (Fin 5)`) with directed $3$-cycle
`0 → 1 → 2 → 0`, `3 → {0, 1, 2}`, and `4 → {0, 1, 2, 3}`, belonging to the non-transitive Seidel
switching class on `5` vertices. -/
@[expose, nolint defsWithUnderscore] def nonPushableDAGFiveDigraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
    (i = 4 ∧ j ≠ 4)

/-- Definitional unfolding of `nonPushableDAGFiveDigraph`. -/
theorem nonPushableDAGFiveDigraph_def :
    nonPushableDAGFiveDigraph =
      ⟨fun i j ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
        (i = 4 ∧ j ≠ 4)⟩ := rfl

/-- Explicit arc characterization for `nonPushableDAGFiveDigraph`. -/
@[simp, grind =] theorem nonPushableDAGFiveDigraph_adj (i j : Fin 5) :
    nonPushableDAGFiveDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
      (i = 4 ∧ j ≠ 4) := .rfl

@[nolint defsWithUnderscore]
instance instDecidableRelNonPushableDAGFiveDigraphAdj :
    DecidableRel nonPushableDAGFiveDigraph.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable <|
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
    (i = 4 ∧ j ≠ 4)

/-- `nonPushableDAGFiveDigraph` is an orientation of `⊤ : SimpleGraph (Fin 5)`. -/
theorem isOrientationOf_nonPushableDAGFiveDigraph :
    nonPushableDAGFiveDigraph.IsOrientationOf (⊤ : SimpleGraph (Fin 5)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext i j
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      nonPushableDAGFiveDigraph_adj, iff_false]
    revert i j; decide
  · ext i j
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      SimpleGraph.top_adj, nonPushableDAGFiveDigraph_adj]
    revert i j; decide

private lemma pushSet_pushVertex_eq {W : Type*} (D : Digraph W) (w : W) (S : Set W) :
    pushSet (pushVertex D w) S = pushSet D {v : W | Xor (v = w) (v ∈ S)} := by
  ext x y
  have hxor : ∀ {P Q : Prop}, Xor P Q ↔ (P ∧ ¬ Q) ∨ (Q ∧ ¬ P) := .rfl
  simp only [pushSet_adj, pushVertex_adj, Set.mem_ofPred_eq, hxor]
  generalize D.Adj x y = A, D.Adj y x = B
  set P₁ := x = w; set Q₁ := y = w; set P₂ := x ∈ S; set Q₂ := y ∈ S
  by_cases h1 : P₁ <;> by_cases h2 : Q₁ <;> by_cases h3 : P₂ <;> by_cases h4 : Q₂ <;>
    simp [h1, h2, h3, h4]

private lemma exists_pushSet_eq_pushList {W : Type*} (D : Digraph W) (L : List W) :
    ∃ S : Set W, pushList D L = pushSet D S := by
  induction L generalizing D with
  | nil => exact ⟨∅, (pushSet_empty D).symm⟩
  | cons w t ih =>
    obtain ⟨S, hS⟩ := ih (pushVertex D w)
    exact ⟨{v : W | Xor (v = w) (v ∈ S)}, hS.trans (pushSet_pushVertex_eq D w S)⟩

private def maskFinFive (b₀ b₁ b₂ b₃ b₄ : Bool) : Fin 5 → Bool
  | 0 => b₀
  | 1 => b₁
  | 2 => b₂
  | 3 => b₃
  | 4 => b₄

private def nonPushableK5AdjBool (i j : Fin 5) : Bool :=
  decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨ (i = 4 ∧ j ≠ 4))

private def pushedK5MaskAdjBool (m : Fin 5 → Bool) (i j : Fin 5) : Bool :=
  if bne (m i) (m j) then nonPushableK5AdjBool j i else nonPushableK5AdjBool i j

private lemma exists_directed_triangle_pushedK5Mask (b₀ b₁ b₂ b₃ b₄ : Bool) :
    ∃ i j k : Fin 5,
      pushedK5MaskAdjBool (maskFinFive b₀ b₁ b₂ b₃ b₄) i j = true ∧
        pushedK5MaskAdjBool (maskFinFive b₀ b₁ b₂ b₃ b₄) j k = true ∧
        pushedK5MaskAdjBool (maskFinFive b₀ b₁ b₂ b₃ b₄) k i = true := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide

/-- No sequence of vertex pushes transforms `nonPushableDAGFiveDigraph` into a DAG: every subset
push on `Fin 5` preserves a directed $3$-cycle. -/
theorem not_isPushableToDAG_nonPushableDAGFiveDigraph :
    ¬ IsPushableToDAG nonPushableDAGFiveDigraph := by
  rw [isPushableToDAG_iff_exists_pushList]
  rintro ⟨L, hacyc⟩
  obtain ⟨S, hS⟩ := exists_pushSet_eq_pushList nonPushableDAGFiveDigraph L
  rw [hS] at hacyc
  classical
  let m := maskFinFive (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
    (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
  have hm : ∀ i : Fin 5, i ∈ S ↔ m i = true := by
    intro i
    rcases (by revert i; decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [m, maskFinFive]
  have hadj_base : ∀ i j : Fin 5,
      nonPushableDAGFiveDigraph.Adj i j ↔ nonPushableK5AdjBool i j = true := by
    intro i j; simp [nonPushableK5AdjBool, nonPushableDAGFiveDigraph_adj]
  have hadj_iff : ∀ i j : Fin 5,
      pushedK5MaskAdjBool m i j = true → (pushSet nonPushableDAGFiveDigraph S).Adj i j := by
    intro i j hb
    have hxor : ∀ {P Q : Prop}, Xor P Q ↔ (P ∧ ¬ Q) ∨ (Q ∧ ¬ P) := .rfl
    rw [pushSet_adj, hxor, hm i, hm j, hadj_base j i, hadj_base i j]
    simp only [pushedK5MaskAdjBool] at hb
    cases hmi : m i <;> cases hmj : m j <;> simp_all
  obtain ⟨i, j, k, hij, hjk, hki⟩ := exists_directed_triangle_pushedK5Mask
    (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
    (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
  exact hacyc.not_transGen_self i
    (((Relation.TransGen.single (hadj_iff i j hij)).tail (hadj_iff j k hjk)).tail
      (hadj_iff k i hki))

/-- Joint separation benchmark on `Fin 5`: `nonPushableDAGFiveDigraph` is an orientation of $K_5$
that is neither pushable to a DAG nor $3$-subgraph-degenerate, yet has strong-push cop number `1`.
-/
theorem nonPushableDAGFiveDigraph_benchmark :
    (⊤ : SimpleGraph (Fin 5)).Connected ∧
      (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
      (⊤ : SimpleGraph (Fin 5)).maxDegree = 4 ∧
      ¬ (⊤ : SimpleGraph (Fin 5)).IsSubgraphDegenerate 3 ∧
      nonPushableDAGFiveDigraph.IsOrientationOf ⊤ ∧
      ¬ IsPushableToDAG nonPushableDAGFiveDigraph ∧
      strongPushCopNumber nonPushableDAGFiveDigraph = 1 := by
  have hreg : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 := by
    intro v
    rw [← (⊤ : SimpleGraph (Fin 5)).card_neighborFinset_eq_degree]
    revert v; decide
  exact ⟨SimpleGraph.connected_top, hreg, by decide,
    not_isSubgraphDegenerate_three_of_isRegularOfDegree_four hreg,
    isOrientationOf_nonPushableDAGFiveDigraph, not_isPushableToDAG_nonPushableDAGFiveDigraph,
    strongPushCopNumber_eq_one_of_maxDegree_le_four SimpleGraph.connected_top
      isOrientationOf_nonPushableDAGFiveDigraph (by decide)⟩

end BenchmarkWitnesses

end Papers.arxiv_2505_21450
