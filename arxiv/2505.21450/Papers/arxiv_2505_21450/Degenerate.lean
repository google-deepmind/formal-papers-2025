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

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2505_21450.PushGame

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Degree-At-Most-Three Vertex Deletion and 3-Degenerate Oriented Graphs

This module formalizes the vertex-deletion reduction across vertices of total degree at most $3$
and the strong-push cop-win theorem for orientations of finite connected $3$-degenerate graphs in
Harmender Gahlawat, *Pushing Cops and Robber on Graphs of Maximum Degree 4* (`arXiv:2505.21450v2`),
proved under standard Lean axioms on top of `Papers.arxiv_2505_21450.PushGame` and
`PaperLib.Combinatorics.SimpleGraph.Degeneracy`:

1. **Component-subdigraph strategy lifting across a degree-at-most-three vertex**:
   Given a vertex $v$ of degree at most $3$ in a finite connected simple graph $G$ and a subset
   $C \subseteq V \setminus \{v\}$ closed under adjacency in $G - v$, any 1-cop strong-push
   capture strategy on the induced subdigraph $\overrightarrow{G}[C]$ lifts to $\overrightarrow{G}$
   (`oneCopStrongCaptures_of_induce_degree_le_three`,
   `oneCopStrongCaptures_of_induce_outDegree_add_inDegree_le_three`). Whenever the robber escapes
   $C$ into $v$, either $|N^+(v)| \le 1$ (immediate trapping and capture) or $|N^+(v)| = 2$ and
   $|N^-(v)| = 1$, where pushing $v$ forces the robber back to its previous vertex in $C$ while
   leaving $\overrightarrow{G}[C]$ unchanged.
2. **Initial walk-into-component phase and component-wise vertex deletion**:
   Starting the cop at $c_0 = v$, the cop first pushes all vertices in $C \cap N^-(v)$ while
   guarding $v$, orienting all edges between $v$ and $C$ away from $v$, and then traverses a
   shortest path in $G[C]$ from a closest neighbor of $v$ in $C$ to the winning start vertex of
   $\overrightarrow{G}[C]$ via reversible double-pushes without creating any arc from $C$ to $v$.
   Consequently, if every connected component of $G - v$ induces a 1-cop strong-push winning
   subdigraph, then $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$
   (`oneCopStrongCaptures_at_vertex_of_degree_le_three_of_components`,
   `isStrongPushCopWin_one_of_degree_le_three_of_components`,
   `strongPushCopNumber_eq_one_of_degree_le_three_of_components`).
3. **Single-vertex degree-at-most-three deletion**:
   When $|N^+(v)| + |N^-(v)| \le 3$ and $\mathsf{c_{sp}}(\overrightarrow{G} - v) = 1$,
   preconnectedness of $G - v$ reduces directly to the component-wise deletion theorem, yielding
   $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$
   (`isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three`,
   `strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`).
4. **Orientations of 3-degenerate, subcubic, outerplanar, triangle-free planar, 3D grid, and
   non-regular $\Delta \le 4$ graphs**:
   Strong induction on $|V(G)|$ via `SimpleGraph.IsSubgraphDegenerate.induce` establishes
   $\mathsf{c_{sp}}(\overrightarrow{G}) = 1$ for every orientation of a finite connected
   $3$-degenerate (or $d$-degenerate with $d \le 3$, subcubic, outerplanar, triangle-free planar, or
   $3$-dimensional grid) simple graph (`isStrongPushCopWin_one_of_isSubgraphDegenerate_three`,
   `strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three`,
   `isStrongPushCopWin_one_of_isDegenerate_three`,
   `strongPushCopNumber_eq_one_of_isDegenerate_three`,
   `strongPushCopNumber_eq_one_of_maxDegree_le_three`,
   `strongPushCopNumber_eq_one_of_isOuterplanar`,
   `strongPushCopNumber_eq_one_of_isTopologicallyPlanar_of_cliqueFree`,
   `strongPushCopNumber_eq_one_of_gridGraph_three`), together with the bridge reduction showing
   that every finite connected graph of maximum degree at most $4$ that is not $4$-regular is
   $3$-subgraph-degenerate
   (`isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree`).
5. **Intended-domain non-vacuity witnesses**:
   The $6$-vertex wheel graph $W_5$ (`wheelFiveGraph`) is connected, has maximum degree $5 > 4$
   (strictly outside the maximum-degree-$4$ regime), is not $2$-degenerate, has exact degeneracy
   $3$, and satisfies $\mathsf{c_{sp}}(\overrightarrow{W_5}) = 1$ for every orientation, while its
   $5$-vertex fan induced subgraph $W_5 - v_5$ witnesses the non-$4$-regular $\Delta(G) \le 4$
   reduction (`wheelFiveGraph_nonvacuity`).

## Main declarations

- `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_induce_degree_le_three`,
  `Papers.«arxiv-2505.21450».oneCopStrongCaptures_of_induce_outDegree_add_inDegree_le_three`
- `Papers.«arxiv-2505.21450».oneCopStrongCaptures_at_vertex_of_degree_le_three_of_components`,
  `Papers.«arxiv-2505.21450».isStrongPushCopWin_one_of_degree_le_three_of_components`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_degree_le_three_of_components`
- `Papers.«arxiv-2505.21450».isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`
- `Papers.«arxiv-2505.21450».isStrongPushCopWin_one_of_isSubgraphDegenerate_three`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three`,
  `Papers.«arxiv-2505.21450».isStrongPushCopWin_one_of_isDegenerate_three`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_isDegenerate_three`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_maxDegree_le_three`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_isOuterplanar`,
  `Papers.«arxiv-2505.21450».strongPushCopNumber_eq_one_of_gridGraph_three`
- Bridge to maximum degree $4$ (`Papers.«arxiv-2505.21450»`):
  `isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree`,
  `isDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree`,
  `isStrongPushCopWin_one_of_maxDegree_le_four_of_not_isRegularOfDegree`,
  `strongPushCopNumber_eq_one_of_maxDegree_le_four_of_not_isRegularOfDegree`
- `Papers.«arxiv-2505.21450».wheelFiveGraph`,
  `Papers.«arxiv-2505.21450».wheelFiveGraph_nonvacuity`

## Source correspondence

- `main.tex`:
  - Section 1 (Introduction, lines 224–225): subcubic orientations have strong-push cop number $1$
    (`isStrongPushCopWin_one_of_maxDegree_le_three`,
    `strongPushCopNumber_eq_one_of_maxDegree_le_three`).
  - Proposition 1.2 (lines 230–232, citing Das et al.):
    `oneCopStrongCaptures_of_induce_degree_le_three`,
    `isStrongPushCopWin_one_of_degree_le_three_of_components`,
    `isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three`, and
    `strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`.
  - Corollary 1.3 (lines 235–244):
    `isStrongPushCopWin_one_of_isSubgraphDegenerate_three`,
    `strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three`,
    `isStrongPushCopWin_one_of_isDegenerate_three`,
    `strongPushCopNumber_eq_one_of_isDegenerate_three`,
    `strongPushCopNumber_eq_one_of_isDegenerate_of_le_three`,
    `strongPushCopNumber_eq_one_of_isOuterplanar`, and
    `strongPushCopNumber_eq_one_of_gridGraph_three`.
  - Section 4 (lines 270–274, 349, 633–638): reduction of connected non-$4$-regular graphs of
    maximum degree at most $4$ to $3$-degenerate graphs
    (`isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree`,
    `strongPushCopNumber_eq_one_of_maxDegree_le_four_of_not_isRegularOfDegree`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2505_21450

/-! ### 1. Strategy Lifting Across a Degree-At-Most-Three Vertex -/

section StrategyLifting
variable {V : Type*}

/-- If `D₁.inDegree v = 1` and `r ∈ D₁.inNeighborSet v`, then `D₁.inNeighborSet v = {r}`. -/
private lemma inNeighborSet_eq_singleton_of_inDegree_eq_one [Fintype V] {D₁ : Digraph V}
    {v r : V} (hin1 : D₁.inDegree v = 1) (hrv : D₁.Adj r v) :
    D₁.inNeighborSet v = {r} := by
  rw [Digraph.inDegree_eq_ncard] at hin1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hin1
  have hra : r = a := by
    have hmem : r ∈ D₁.inNeighborSet v := hrv
    rwa [ha, Set.mem_singleton_iff] at hmem
  exact hra ▸ ha

/-- Robber-response handler across a vertex `v` of degree at most `3`: if the robber starts at
`r.1 ∈ C` and steps in `D₁` to `r_next`, then either `r_next ∈ C` (handled directly by the
induced-subdigraph continuation `hstep`) or `r_next = v`, where `1 ≤ D₁.inDegree v` and
`G.degree v ≤ 3` force either `D₁.outDegree v ≤ 1` (immediate capture) or `D₁.inDegree v = 1`
(pushing `v` forces the robber back to `r.1` while leaving `(pushVertex D₁ v).induce C` equal to
`D₁.induce C`). -/
private lemma oneCopStrongCaptures_robberStep_of_closed [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {v : V} (hdeg : G.degree v ≤ 3)
    {C : Set V} (hvC : v ∉ C) (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    {D₁ : Digraph V} (hD₁ : D₁.IsOrientationOf G) {c₁ r : C}
    (hstep : ∀ r' : C, (r' = r ∨ (D₁.induce C).Adj r r') →
      ∀ {D₂ : Digraph V}, D₂.IsOrientationOf G → D₂.induce C = D₁.induce C →
        OneCopStrongCaptures D₂ c₁.1 r'.1)
    {r_next : V} (hr_next : r_next = r.1 ∨ D₁.Adj r.1 r_next) :
    OneCopStrongCaptures D₁ c₁.1 r_next := by
  by_cases hrC : r_next ∈ C
  · have hstep_sub : (⟨r_next, hrC⟩ : C) = r ∨ (D₁.induce C).Adj r ⟨r_next, hrC⟩ := by
      rcases hr_next with heq | hadj
      · exact .inl (Subtype.ext heq)
      · exact .inr (Digraph.induce_adj.mpr hadj)
    exact hstep ⟨r_next, hrC⟩ hstep_sub hD₁ rfl
  · have hadj : D₁.Adj r.1 r_next := hr_next.resolve_left fun heq ↦ hrC (heq ▸ r.2)
    have hrv : r_next = v := hclosed r.2 hrC (hD₁.adj_of_adj hadj)
    rw [hrv] at hadj ⊢
    have hin_pos : 0 < D₁.inDegree v := D₁.inDegree_pos_iff.mpr ⟨r.1, hadj⟩
    have hsum : D₁.outDegree v + D₁.inDegree v = G.degree v := hD₁.outDegree_add_inDegree v
    by_cases hout : D₁.outDegree v ≤ 1
    · exact oneCopStrongCaptures_of_outDegree_le_one hconn hD₁ hout c₁.1
    · have hin1 : D₁.inDegree v = 1 := by omega
      have hin_eq : D₁.inNeighborSet v = {r.1} :=
        inNeighborSet_eq_singleton_of_inDegree_eq_one hin1 hadj
      refine oneCopStrongCaptures_of_push_self_inNeighbor_singleton hconn hD₁ hin_eq ?_
      exact hstep r (.inl rfl) (isOrientationOf_pushVertex_iff.mpr hD₁)
        (induce_pushVertex_of_notMem hvC)

/-- Lifting a 1-cop strong-push winning strategy from an induced subdigraph `D.induce C` closed
under `G - v` adjacency to the full orientation `D` when `G.degree v ≤ 3`. -/
theorem oneCopStrongCaptures_of_induce_degree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {v : V} (hdeg : G.degree v ≤ 3)
    {C : Set V} (hvC : v ∉ C) (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    {E : Digraph C} {c r : C} (hcap : OneCopStrongCaptures E c r)
    {D : Digraph V} (hD : D.IsOrientationOf G) (hE : D.induce C = E) :
    OneCopStrongCaptures D c.1 r.1 := by
  induction hcap generalizing D with
  | @move E c r c' hc' _ ih =>
    have hc'_D : c'.1 = c.1 ∨ D.Adj c.1 c'.1 := by
      rcases hc' with rfl | hadj
      · exact .inl rfl
      · rw [← hE] at hadj
        exact .inr (Digraph.induce_adj.mp hadj)
    refine .move c'.1 hc'_D fun hne r_next hr_next ↦ ?_
    have hne_sub : r ≠ c' := fun heq ↦ hne (congrArg Subtype.val heq)
    refine oneCopStrongCaptures_robberStep_of_closed hconn hdeg hvC hclosed hD ?_ hr_next
    intro r' hr' D₂ hD₂ hE₂
    rw [hE] at hr' hE₂
    exact ih hne_sub r' hr' hD₂ hE₂
  | @push E c r w _ ih =>
    let D₁ : Digraph V := pushVertex D w.1
    have hD₁ : D₁.IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hD
    have hE₁ : D₁.induce C = pushVertex E w := by
      rw [induce_pushVertex_of_mem w.2, hE]
    refine .push w.1 fun hne r_next hr_next ↦ ?_
    have hne_sub : r ≠ c := fun heq ↦ hne (congrArg Subtype.val heq)
    refine oneCopStrongCaptures_robberStep_of_closed hconn hdeg hvC hclosed hD₁ ?_ hr_next
    intro r' hr' D₂ hD₂ hE₂
    rw [hE₁] at hr' hE₂
    exact ih hne_sub r' hr' hD₂ hE₂

/-- Decidability-free form of `oneCopStrongCaptures_of_induce_degree_le_three` phrased directly in
terms of `D.outDegree v + D.inDegree v ≤ 3`. -/
theorem oneCopStrongCaptures_of_induce_outDegree_add_inDegree_le_three [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {v : V} {C : Set V} (hvC : v ∉ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    {E : Digraph C} {c r : C} (hcap : OneCopStrongCaptures E c r)
    {D : Digraph V} (hD : D.IsOrientationOf G) (hdeg : D.outDegree v + D.inDegree v ≤ 3)
    (hE : D.induce C = E) : OneCopStrongCaptures D c.1 r.1 := by
  classical
  have hdegG : G.degree v ≤ 3 := hD.outDegree_add_inDegree v ▸ hdeg
  exact oneCopStrongCaptures_of_induce_degree_le_three hconn hdegG hvC hclosed hcap hD hE

end StrategyLifting

/-! ### 2. Initial Walk-Into-Component Phase and Component-Wise Deletion -/

section ComponentDeletion
variable {V : Type*}

/-- Pushing any list of vertices contained in `C` transforms `D.induce C` to a push-reachable
induced subdigraph `(pushList D L).induce C`. -/
private lemma isPushReachable_induce_pushList_of_subset {D : Digraph V} {C : Set V} {L : List V}
    (hL : ∀ x ∈ L, x ∈ C) : IsPushReachable (D.induce C) ((pushList D L).induce C) := by
  induction L generalizing D with
  | nil => exact .refl _
  | cons w t ih =>
    have hwC : w ∈ C := hL w List.mem_cons_self
    have ht : ∀ x ∈ t, x ∈ C := fun x hx ↦ hL x (List.mem_cons_of_mem w hx)
    have hstep : IsPushReachable (D.induce C) ((pushVertex D w).induce C) := by
      rw [induce_pushVertex_of_mem hwC]
      exact .of_pushVertex (D.induce C) ⟨w, hwC⟩
    exact hstep.trans (ih ht)

/-- Pushing a finite vertex subset `S ⊆ C` transforms `D.induce C` to a push-reachable induced
subdigraph `(pushSet D S).induce C`. -/
private lemma isPushReachable_induce_pushSet_of_subset {D : Digraph V} {C S : Set V}
    (hSfin : S.Finite) (hSC : S ⊆ C) :
    IsPushReachable (D.induce C) ((pushSet D S).induce C) := by
  obtain ⟨L, hL, heq⟩ := exists_pushList_eq_pushSet hSfin D
  rw [← heq]
  exact isPushReachable_induce_pushList_of_subset fun x hx ↦ hSC (hL x hx)

/-- While the cop occupies a cut-like vertex `v` closing `C`, pushing any list `L` of vertices
either captures the robber immediately if the robber steps onto `v`, or keeps the robber inside `C`
until `pushList D L` is reached. -/
private lemma oneCopStrongCaptures_pushList_at_cutVertex {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) {v : V} {C : Set V}
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v) (L : List V)
    (hwin : ∀ r ∈ C, OneCopStrongCaptures (pushList D L) v r) {r : V} (hr : r ∈ C) :
    OneCopStrongCaptures D v r := by
  induction L generalizing D r with
  | nil => exact hwin r hr
  | cons w t ih =>
    have hD' : (pushVertex D w).IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hD
    refine .push w fun _ r' hr' ↦ ?_
    by_cases hr'C : r' ∈ C
    · exact ih hD' hwin hr'C
    · have hadj : (pushVertex D w).Adj r r' := hr'.resolve_left fun heq ↦ hr'C (heq ▸ hr)
      exact .of_eq (hclosed hr hr'C (hD'.adj_of_adj hadj))

/-- When no arc in `E` enters `v` from `C`, any legal robber step from `r ∈ C` remains in `C`. -/
private lemma mem_of_robberStep_of_forall_not_adj {G : SimpleGraph V} {E : Digraph V}
    (hE : E.IsOrientationOf G) {v : V} {C : Set V}
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    (hnot_uv : ∀ u ∈ C, ¬ E.Adj u v) {r r' : V} (hr : r ∈ C) (hr' : r' = r ∨ E.Adj r r') :
    r' ∈ C := by
  by_contra hr'C
  have hadj : E.Adj r r' := hr'.resolve_left fun heq ↦ hr'C (heq ▸ hr)
  obtain rfl : r' = v := hclosed hr hr'C (hE.adj_of_adj hadj)
  exact hnot_uv r hr hadj

/-- Single-edge walk step inside `C` preserving `D₁` and keeping the robber inside `C`: given
`G.Adj a.1 b.1` and `¬ G.Adj v b.1`, the cop advances from `a.1` to `b.1` either in one move (if
`D₁.Adj a.1 b.1`) or by pushing `b.1`, moving `a.1 → b.1`, and pushing `b.1` again to restore
`D₁`. -/
private lemma oneCopStrongCaptures_step_in_component {G : SimpleGraph V} {D₁ : Digraph V}
    (hD₁ : D₁.IsOrientationOf G) {v : V} {C : Set V} (hvC : v ∉ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    (hnot_uv : ∀ u ∈ C, ¬ D₁.Adj u v) {a b : C} (hab : G.Adj a.1 b.1) (hnb : ¬ G.Adj v b.1)
    (hgoal : ∀ r ∈ C, OneCopStrongCaptures D₁ b.1 r) {r : V} (hr : r ∈ C) :
    OneCopStrongCaptures D₁ a.1 r := by
  rcases hD₁.adj_or_adj_of_adj hab with hadj | hadj_rev
  · refine .move b.1 (.inr hadj) fun _ r' hr' ↦ ?_
    exact hgoal r' (mem_of_robberStep_of_forall_not_adj hD₁ hclosed hnot_uv hr hr')
  · have hbv : b.1 ≠ v := fun heq ↦ hvC (heq ▸ b.2)
    have hD₂ : (pushVertex D₁ b.1).IsOrientationOf G := isOrientationOf_pushVertex_iff.mpr hD₁
    have hnot_uv₂ : ∀ u ∈ C, ¬ (pushVertex D₁ b.1).Adj u v := by
      intro u hu huv
      by_cases hub : u = b.1
      · subst hub
        rw [pushVertex_adj_self_left hbv.symm] at huv
        exact hnb (hD₁.adj_of_adj huv)
      · rw [pushVertex_adj_of_ne hub hbv.symm] at huv
        exact hnot_uv u hu huv
    have hadj₂ : (pushVertex D₁ b.1).Adj a.1 b.1 :=
      (pushVertex_adj_self_right hab.ne).mpr hadj_rev
    refine .push b.1 fun _ r₁ hr₁ ↦ ?_
    have hr₁C : r₁ ∈ C := mem_of_robberStep_of_forall_not_adj hD₂ hclosed hnot_uv₂ hr hr₁
    refine .move b.1 (.inr hadj₂) fun _ r₂ hr₂ ↦ ?_
    have hr₂C : r₂ ∈ C := mem_of_robberStep_of_forall_not_adj hD₂ hclosed hnot_uv₂ hr₁C hr₂
    refine .push b.1 fun _ r₃ hr₃ ↦ ?_
    rw [pushVertex_self] at hr₃ ⊢
    exact hgoal r₃ (mem_of_robberStep_of_forall_not_adj hD₁ hclosed hnot_uv hr₂C hr₃)

/-- Walk induction inside `C` along a walk `w : (G.induce C).Walk a s` whose positive-step vertices
are all non-adjacent to `v` in `G`. -/
private lemma oneCopStrongCaptures_walk_in_component {G : SimpleGraph V} {D₁ : Digraph V}
    (hD₁ : D₁.IsOrientationOf G) {v : V} {C : Set V} (hvC : v ∉ C)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v)
    (hnot_uv : ∀ u ∈ C, ¬ D₁.Adj u v) {a s : C} (w : (G.induce C).Walk a s)
    (hw : ∀ z ∈ w.support.tail, ¬ G.Adj v z.1)
    (hs_win : ∀ r ∈ C, OneCopStrongCaptures D₁ s.1 r) {r : V} (hr : r ∈ C) :
    OneCopStrongCaptures D₁ a.1 r := by
  induction w generalizing r with
  | nil => exact hs_win r hr
  | @cons a b s hab q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hw
    have hnb : ¬ G.Adj v b.1 := hw b q.start_mem_support
    have hq : ∀ z ∈ q.support.tail, ¬ G.Adj v z.1 :=
      fun z hz ↦ hw z (List.tail_subset _ hz)
    refine oneCopStrongCaptures_step_in_component hD₁ hvC hclosed hnot_uv hab hnb ?_ hr
    exact fun r' hr' ↦ ih hq hs_win hr'

/-- Distance to the endpoint of any walk is bounded by the walk's length from every vertex on its
support. -/
private lemma dist_le_length_of_mem_support {W : Type*} {H : SimpleGraph W} {x y : W}
    (w : H.Walk x y) {z : W} (hz : z ∈ w.support) : H.dist z y ≤ w.length := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; simp
  | @cons a b c hab q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact H.dist_le (.cons hab q)
    · exact (ih hzq).trans (Nat.le_succ _)

/-- Every walk from `x ∈ S` to `y ∉ S` crosses at least one boundary edge `G.Adj a b` with `a ∈ S`
and `b ∉ S`. -/
private lemma exists_boundary_edge_of_walk {G : SimpleGraph V} {S : Set V} {x y : V}
    (w : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a, hx, b, hb, hab⟩

/-- The ambient vertex image `Subtype.val '' K.supp` of a connected component `K` of `G - v`
excludes `v`. -/
private lemma notMem_image_supp_of_ne {G : SimpleGraph V} {v : V}
    (K : (G.induce {x : V | x ≠ v}).ConnectedComponent) :
    v ∉ Subtype.val '' K.supp := by
  rintro ⟨u, _, huv⟩
  exact u.2 huv

/-- The ambient vertex image `Subtype.val '' K.supp` of a connected component `K` of `G - v` is
closed under `G - v` adjacency: any `G`-neighbor outside `Subtype.val '' K.supp` equals `v`. -/
private lemma closed_image_supp_of_ne {G : SimpleGraph V} {v : V}
    (K : (G.induce {x : V | x ≠ v}).ConnectedComponent) ⦃x y : V⦄
    (hx : x ∈ Subtype.val '' K.supp) (hy : y ∉ Subtype.val '' K.supp) (hadj : G.Adj x y) :
    y = v := by
  by_contra hyv
  obtain ⟨ux, hux, rfl⟩ := hx
  let uy : {z : V | z ≠ v} := ⟨y, hyv⟩
  have hadj_ind : (G.induce {z : V | z ≠ v}).Adj ux uy := hadj
  have huy : uy ∈ K.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hux ⊢
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_ind.symm.reachable).trans hux
  exact hy ⟨uy, huy, rfl⟩

/-- Any walk inside `G.induce {z | z ≠ v}` between vertices in `K.supp` lifts to reachability in
`G.induce (Subtype.val '' K.supp)`. -/
private lemma reachable_induce_image_supp_of_walk {G : SimpleGraph V} {v : V}
    {K : (G.induce {x : V | x ≠ v}).ConnectedComponent}
    {ua ub : {x : V | x ≠ v}} (w : (G.induce {x : V | x ≠ v}).Walk ua ub)
    (hua : ua ∈ K.supp) {a b : Subtype.val '' K.supp}
    (ha : ua.1 = a.1) (hb : ub.1 = b.1) :
    (G.induce (Subtype.val '' K.supp)).Reachable a b := by
  induction w generalizing a with
  | nil =>
    have hab : a = b := Subtype.ext (ha.symm.trans hb)
    exact hab ▸ .refl a
  | @cons ux uy uz hxy q ih =>
    have huy : uy ∈ K.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hua ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hxy.symm.reachable).trans hua
    let y : Subtype.val '' K.supp := ⟨uy.1, uy, huy, rfl⟩
    have hadj_ay : (G.induce (Subtype.val '' K.supp)).Adj a y := by
      change G.Adj a.1 uy.1
      exact ha ▸ hxy
    exact hadj_ay.reachable.trans (ih huy rfl hb)

/-- The induced subgraph `G.induce (Subtype.val '' K.supp)` of any connected component `K` of
`G - v` is connected. -/
private lemma connected_induce_image_supp {G : SimpleGraph V} {v : V}
    (K : (G.induce {x : V | x ≠ v}).ConnectedComponent) :
    (G.induce (Subtype.val '' K.supp)).Connected := by
  obtain ⟨u₀, hu₀⟩ := K.exists_rep
  have hu₀_mem : u₀.1 ∈ Subtype.val '' K.supp := ⟨u₀, (K.mem_supp_iff u₀).mpr hu₀, rfl⟩
  refine (G.induce (Subtype.val '' K.supp)).connected_iff.mpr ⟨fun a b ↦ ?_, ⟨⟨u₀.1, hu₀_mem⟩⟩⟩
  obtain ⟨ua, hua, ha⟩ := a.2
  obtain ⟨ub, hub, hb⟩ := b.2
  have hreach : (G.induce {x : V | x ≠ v}).Reachable ua ub := by
    rw [K.mem_supp_iff] at hua hub
    exact SimpleGraph.ConnectedComponent.eq.mp (hua.trans hub.symm)
  obtain ⟨w⟩ := hreach
  exact reachable_induce_image_supp_of_walk w hua ha hb

/-- On a connected graph `G`, every connected component `K` of `G - v` contains at least one
neighbor of `v` in `G`. -/
private lemma exists_mem_image_supp_adj_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {v : V} (K : (G.induce {x : V | x ≠ v}).ConnectedComponent) :
    ∃ u ∈ Subtype.val '' K.supp, G.Adj v u := by
  obtain ⟨u₀, hu₀⟩ := K.exists_rep
  have hu₀_mem : u₀.1 ∈ Subtype.val '' K.supp := ⟨u₀, (K.mem_supp_iff u₀).mpr hu₀, rfl⟩
  obtain ⟨w⟩ := hconn u₀.1 v
  obtain ⟨a, haC, b, hbC, hab⟩ :=
    exists_boundary_edge_of_walk w hu₀_mem (notMem_image_supp_of_ne K)
  have hbv : b = v := closed_image_supp_of_ne K haC hbC hab
  subst hbv
  exact ⟨a, haC, hab.symm⟩

/-- Component-wise deletion capture theorem at `c₀ = v`: if `G` is finite and connected, `v` has
degree at most `3` in `G`, and `D.induce (Subtype.val '' K.supp)` is 1-cop strong-push winning for
every connected component `K` of `G - v`, then a single strong-push cop starting at `v` captures
every initial robber position `r₀` in `D`. -/
theorem oneCopStrongCaptures_at_vertex_of_degree_le_three_of_components [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V}
    (hD : D.IsOrientationOf G) {v : V} (hdeg : G.degree v ≤ 3)
    (hcomp : ∀ K : (G.induce {x : V | x ≠ v}).ConnectedComponent,
      IsStrongPushCopWin (D.induce (Subtype.val '' K.supp)) 1)
    (r₀ : V) : OneCopStrongCaptures D v r₀ := by
  by_cases hr₀ : r₀ = v
  · exact .of_eq hr₀
  · classical
    let K : (G.induce {x : V | x ≠ v}).ConnectedComponent :=
      (G.induce {x : V | x ≠ v}).connectedComponentMk ⟨r₀, hr₀⟩
    let C : Set V := Subtype.val '' K.supp
    have hvC : v ∉ C := notMem_image_supp_of_ne K
    have hr₀C : r₀ ∈ C := ⟨⟨r₀, hr₀⟩, (K.mem_supp_iff ⟨r₀, hr₀⟩).mpr rfl, rfl⟩
    have hclosed : ∀ ⦃x y : V⦄, x ∈ C → y ∉ C → G.Adj x y → y = v := closed_image_supp_of_ne K
    have hC_conn : (G.induce C).Connected := connected_induce_image_supp K
    -- Step A: push `S_in = {u ∈ C | D.Adj u v}` while sitting at `v` so all `v`--`C` edges exit `v`
    let S_in : Set V := {u ∈ C | D.Adj u v}
    obtain ⟨L, hL_mem, hL_eq⟩ := exists_pushList_eq_pushSet (Set.toFinite S_in) D
    let D₁ : Digraph V := pushSet D S_in
    have hD₁ : D₁.IsOrientationOf G := isOrientationOf_pushSet_iff.mpr hD
    have hvS : v ∉ S_in := fun h ↦ hvC h.1
    have hnot_uv : ∀ u ∈ C, ¬ D₁.Adj u v := by
      intro u huC
      simp only [D₁, pushSet_adj]
      by_cases huS : u ∈ S_in
      · have hxor : Xor (u ∈ S_in) (v ∈ S_in) := .inl ⟨huS, hvS⟩
        simp only [hxor, true_and, not_true_eq_false, false_and, or_false]
        exact hD.isOriented.not_adj_symm huS.2
      · have hnxor : ¬ Xor (u ∈ S_in) (v ∈ S_in) := by
          rintro (⟨h1, _⟩ | ⟨h2, _⟩); exacts [huS h1, hvS h2]
        simp only [hnxor, false_and, not_false_eq_true, true_and, false_or]
        exact fun huv ↦ huS ⟨huC, huv⟩
    have hvu : ∀ u ∈ C, G.Adj v u → D₁.Adj v u := by
      intro u huC hadjG
      exact (hD₁.adj_or_adj_of_adj hadjG).resolve_right (hnot_uv u huC)
    have hreach : IsPushReachable (D.induce C) (D₁.induce C) :=
      isPushReachable_induce_pushSet_of_subset (Set.toFinite S_in) fun _ hu ↦ hu.1
    have hwin_C : IsStrongPushCopWin (D₁.induce C) 1 :=
      (hreach.isStrongPushCopWin_iff 1).mp (hcomp K)
    obtain ⟨s, hs⟩ := isStrongPushCopWin_one_iff.mp hwin_C
    have hs_lift : ∀ r ∈ C, OneCopStrongCaptures D₁ s.1 r := fun r hrC ↦
      oneCopStrongCaptures_of_induce_degree_le_three hconn hdeg hvC hclosed (hs ⟨r, hrC⟩) hD₁ rfl
    -- Step B: pick `p₀ ∈ C` adjacent to `v` minimizing `(G.induce C).dist p₀ s` and walk to `s`
    obtain ⟨u₀, hu₀C, hvu₀⟩ := exists_mem_image_supp_adj_of_connected hconn K
    have hex_dist : ∃ k : ℕ, ∃ u : C, G.Adj v u.1 ∧ (G.induce C).dist u s = k :=
      ⟨(G.induce C).dist ⟨u₀, hu₀C⟩ s, ⟨u₀, hu₀C⟩, hvu₀, rfl⟩
    let k : ℕ := Nat.find hex_dist
    obtain ⟨p₀, hvp₀, hdist_p₀⟩ := Nat.find_spec hex_dist
    have hmin_dist : ∀ z : C, (G.induce C).dist z s < k → ¬ G.Adj v z.1 :=
      fun z hz hzv ↦ Nat.find_min hex_dist hz ⟨z, hzv, rfl⟩
    obtain ⟨p, hp_len⟩ := hC_conn.exists_walk_length_eq_dist p₀ s
    rw [hdist_p₀] at hp_len
    have hp_tail : ∀ z ∈ p.support.tail, ¬ G.Adj v z.1 := by
      cases p with
      | nil => simp
      | @cons _ b _ hab q =>
        simp only [SimpleGraph.Walk.length_cons] at hp_len
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        intro z hz
        have hlt : (G.induce C).dist z s < k :=
          lt_of_le_of_lt (dist_le_length_of_mem_support q hz) (by omega)
        exact hmin_dist z hlt
    have hp₀_win : ∀ r ∈ C, OneCopStrongCaptures D₁ p₀.1 r := fun r hrC ↦
      oneCopStrongCaptures_walk_in_component hD₁ hvC hclosed hnot_uv p hp_tail hs_lift hrC
    have hv_win : ∀ r ∈ C, OneCopStrongCaptures D₁ v r := by
      intro r hrC
      refine .move p₀.1 (.inr (hvu p₀.1 p₀.2 hvp₀)) fun _ r' hr' ↦ ?_
      exact hp₀_win r' (mem_of_robberStep_of_forall_not_adj hD₁ hclosed hnot_uv hrC hr')
    refine oneCopStrongCaptures_pushList_at_cutVertex hD hclosed L ?_ hr₀C
    rw [hL_eq]
    exact hv_win

/-- Component-wise vertex-deletion theorem (`IsStrongPushCopWin` form): deleting a vertex `v` of
degree at most `3` preserves 1-cop strong-push winning whenever every connected component of
`G - v` induces a 1-cop strong-push winning subdigraph. -/
theorem isStrongPushCopWin_one_of_degree_le_three_of_components [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : G.degree v ≤ 3)
    (hcomp : ∀ K : (G.induce {x : V | x ≠ v}).ConnectedComponent,
      IsStrongPushCopWin (D.induce (Subtype.val '' K.supp)) 1) :
    IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_iff.mpr
    ⟨v, oneCopStrongCaptures_at_vertex_of_degree_le_three_of_components hconn hD hdeg hcomp⟩

/-- Component-wise vertex-deletion theorem (`strongPushCopNumber` form). -/
theorem strongPushCopNumber_eq_one_of_degree_le_three_of_components [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V}
    (hD : D.IsOrientationOf G) {v : V} (hdeg : G.degree v ≤ 3)
    (hcomp : ∀ K : (G.induce {x : V | x ≠ v}).ConnectedComponent,
      IsStrongPushCopWin (D.induce (Subtype.val '' K.supp)) 1) :
    strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_degree_le_three_of_components hconn hD hdeg hcomp)
  omega

/-- Decidability-free component-wise vertex-deletion theorem phrased with
`D.outDegree v + D.inDegree v ≤ 3`. -/
theorem isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three_of_components [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : D.outDegree v + D.inDegree v ≤ 3)
    (hcomp : ∀ K : (G.induce {x : V | x ≠ v}).ConnectedComponent,
      IsStrongPushCopWin (D.induce (Subtype.val '' K.supp)) 1) :
    IsStrongPushCopWin D 1 := by
  classical
  have hdegG : G.degree v ≤ 3 := hD.outDegree_add_inDegree v ▸ hdeg
  exact isStrongPushCopWin_one_of_degree_le_three_of_components hconn hD hdegG hcomp

end ComponentDeletion

/-! ### 3. Degree-At-Most-Three Vertex Deletion (Proposition 1.2) -/

section SingleVertexDeletion
variable {V : Type*}

/-- If `D` is an orientation of a finite connected simple graph `G`, `v` satisfies
`D.outDegree v + D.inDegree v ≤ 3`, and `D.induce {x | x ≠ v}` is 1-cop strong-push winning, then
`D` is 1-cop strong-push winning. -/
theorem isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : D.outDegree v + D.inDegree v ≤ 3)
    (hH : IsStrongPushCopWin (D.induce {x : V | x ≠ v}) 1) :
    IsStrongPushCopWin D 1 := by
  have hprec : (G.induce {x : V | x ≠ v}).Preconnected := by
    by_contra hnp
    exact not_isStrongPushCopWin_one_of_not_preconnected (hD.induce {x : V | x ≠ v}) hnp hH
  refine isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three_of_components hconn hD hdeg
    fun K ↦ ?_
  obtain ⟨u₀, hu₀⟩ := K.exists_rep
  have hsupp : Subtype.val '' K.supp = {x : V | x ≠ v} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, _, hux⟩ ↦ hux ▸ u.2, fun hxv ↦ ⟨⟨x, hxv⟩, ?_, rfl⟩⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu₀]
    exact SimpleGraph.ConnectedComponent.eq.mpr (hprec ⟨x, hxv⟩ u₀)
  rwa [hsupp]

/-- If `v` is a vertex of an orientation `D` of a finite connected simple graph `G` with
`D.outDegree v + D.inDegree v ≤ 3` and `strongPushCopNumber (D.induce {x | x ≠ v}) = 1`, then
`strongPushCopNumber D = 1`. -/
theorem strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : D.outDegree v + D.inDegree v ≤ 3)
    (hH : strongPushCopNumber (D.induce {x : V | x ≠ v}) = 1) :
    strongPushCopNumber D = 1 := by
  have hwinH : IsStrongPushCopWin (D.induce {x : V | x ≠ v}) 1 :=
    hH ▸ isStrongPushCopWin_strongPushCopNumber (D.induce {x : V | x ≠ v})
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three hconn hD hdeg hwinH)
  omega

/-- Undirected-degree counterpart of `isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three`. -/
theorem isStrongPushCopWin_one_of_degree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : G.degree v ≤ 3) (hH : IsStrongPushCopWin (D.induce {x : V | x ≠ v}) 1) :
    IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_outDegree_add_inDegree_le_three hconn hD
    ((hD.outDegree_add_inDegree v).trans_le hdeg) hH

/-- Undirected-degree counterpart of
`strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three`. -/
theorem strongPushCopNumber_eq_one_of_degree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    {v : V} (hdeg : G.degree v ≤ 3)
    (hH : strongPushCopNumber (D.induce {x : V | x ≠ v}) = 1) :
    strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_outDegree_add_inDegree_le_three hconn hD
    ((hD.outDegree_add_inDegree v).trans_le hdeg) hH

end SingleVertexDeletion

/-! ### 4. 3-Degenerate, Subcubic, and Non-Regular Maximum-Degree-Four Graphs -/

section ThreeDegenerate
universe u
variable {V : Type u}

/-- Excluding at least one vertex `v ∉ C` strictly decreases finite cardinality. -/
private lemma card_subtype_lt_of_notMem {W : Type u} [Fintype W] {C : Set W} [Fintype C]
    {v : W} (hv : v ∉ C) : Fintype.card C < Fintype.card W := by
  let g : Option C → W := fun o ↦ o.elim v Subtype.val
  have hg : Function.Injective g := by
    rintro (_ | x) (_ | y) h
    · rfl
    · change v = y.1 at h
      exact (hv (h.symm ▸ y.2)).elim
    · change x.1 = v at h
      exact (hv (h ▸ x.2)).elim
    · exact congrArg some (Subtype.ext h)
  have hle : Fintype.card (Option C) ≤ Fintype.card W := Fintype.card_le_of_injective g hg
  rw [Fintype.card_option] at hle
  omega

/-- Strong-induction engine over `Fintype.card W` for orientations of finite connected
`3`-subgraph-degenerate simple graphs. -/
private lemma isStrongPushCopWin_one_of_isSubgraphDegenerate_three_aux (n : ℕ) :
    ∀ {W : Type u} [Fintype W] {G : SimpleGraph W},
      G.Connected → ∀ {D : Digraph W}, D.IsOrientationOf G →
      G.IsSubgraphDegenerate 3 → Fintype.card W = n → IsStrongPushCopWin D 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hconn D hD hdeg hcard
    classical
    have : Nonempty W := hconn.nonempty
    obtain ⟨v, _, hv_ncard⟩ := hdeg Set.univ Set.finite_univ Set.univ_nonempty
    have hset : {w ∈ (Set.univ : Set W) | G.Adj v w} = G.neighborSet v := by ext; simp
    rw [hset, G.ncard_neighborSet v] at hv_ncard
    refine isStrongPushCopWin_one_of_degree_le_three_of_components hconn hD hv_ncard fun K ↦ ?_
    let C : Set W := Subtype.val '' K.supp
    have hlt : Fintype.card C < n := hcard ▸ card_subtype_lt_of_notMem (notMem_image_supp_of_ne K)
    exact ih (Fintype.card C) hlt (connected_induce_image_supp K) (hD.induce C) (hdeg.induce C) rfl

/-- Every orientation of a finite connected `3`-subgraph-degenerate simple graph is 1-cop
strong-push winning. -/
theorem isStrongPushCopWin_one_of_isSubgraphDegenerate_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hdeg : G.IsSubgraphDegenerate 3) : IsStrongPushCopWin D 1 := by
  have : Fintype V := Fintype.ofFinite V
  exact isStrongPushCopWin_one_of_isSubgraphDegenerate_three_aux (Fintype.card V) hconn hD hdeg rfl

/-- Every orientation of a finite connected `3`-subgraph-degenerate simple graph has strong-push
cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hdeg : G.IsSubgraphDegenerate 3) : strongPushCopNumber D = 1 := by
  have : Nonempty V := hconn.nonempty
  have h1 : 1 ≤ strongPushCopNumber D := one_le_strongPushCopNumber D
  have hle : strongPushCopNumber D ≤ 1 := strongPushCopNumber_le_iff.mpr
    (isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD hdeg)
  omega

/-- Every orientation of a finite connected `3`-degenerate simple graph is 1-cop strong-push
winning. -/
theorem isStrongPushCopWin_one_of_isDegenerate_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G) (hdeg : G.IsDegenerate 3) :
    IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD hdeg.isSubgraphDegenerate

/-- Every orientation of a finite connected `3`-degenerate simple graph has strong-push cop number
`1`. -/
theorem strongPushCopNumber_eq_one_of_isDegenerate_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G) (hdeg : G.IsDegenerate 3) :
    strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hconn hD hdeg.isSubgraphDegenerate

/-- Monotone degeneracy corollary: every orientation of a finite connected `d`-degenerate simple
graph with `d ≤ 3` (such as outerplanar graphs with `d = 2` or trees with `d = 1`) has strong-push
cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_isDegenerate_of_le_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G) {d : ℕ}
    (hdeg : G.IsDegenerate d) (hd : d ≤ 3) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isDegenerate_three hconn hD (hdeg.mono hd)

/-- Every orientation of a finite connected subcubic graph (`G.maxDegree ≤ 3`) is 1-cop strong-push
winning. -/
theorem isStrongPushCopWin_one_of_maxDegree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : G.maxDegree ≤ 3) : IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD
    ((G.isSubgraphDegenerate_maxDegree).mono hmax)

/-- Every orientation of a finite connected subcubic graph (`G.maxDegree ≤ 3`) has strong-push cop
number `1`. -/
theorem strongPushCopNumber_eq_one_of_maxDegree_le_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hmax : G.maxDegree ≤ 3) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hconn hD
    ((G.isSubgraphDegenerate_maxDegree).mono hmax)

/-- Every outerplanar simple graph is `2`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_two_of_isOuterplanar {G : SimpleGraph V} (hO : G.IsOuterplanar) :
    G.IsSubgraphDegenerate 2 := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S hfin hSne
  classical
  have : Fintype S := hfin.fintype
  have : Nonempty S := hSne.to_subtype
  obtain ⟨⟨v, hvS⟩, hvdeg⟩ := (hO.induce S).exists_degree_le_two
  refine ⟨v, hvS, ?_⟩
  have hsub : {u ∈ S | G.Adj v u} =
      Subtype.val '' ((G.induce S).neighborSet ⟨v, hvS⟩) := by
    ext u
    simp [SimpleGraph.mem_neighborSet, and_comm]
  rw [hsub, Set.ncard_image_of_injective _ Subtype.coe_injective,
    SimpleGraph.ncard_neighborSet]
  exact hvdeg

/-- Every orientation of a finite connected outerplanar simple graph is 1-cop strong-push
winning. -/
theorem isStrongPushCopWin_one_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hO : G.IsOuterplanar) : IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD
    ((isSubgraphDegenerate_two_of_isOuterplanar hO).mono (by decide))

/-- Every orientation of a finite connected outerplanar simple graph has strong-push cop number
`1`. -/
theorem strongPushCopNumber_eq_one_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hO : G.IsOuterplanar) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hconn hD
    ((isSubgraphDegenerate_two_of_isOuterplanar hO).mono (by decide))

/-- Every triangle-free topologically planar simple graph is `3`-subgraph-degenerate (by Euler's
edge bound `|E| + 4 ≤ 2 |V|`). -/
theorem isSubgraphDegenerate_three_of_isTopologicallyPlanar_of_cliqueFree
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) (hK3 : G.CliqueFree 3) :
    G.IsSubgraphDegenerate 3 := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S hSfin hSne
  classical
  have : Fintype S := hSfin.fintype
  by_cases h3 : Nat.card S < 3
  · obtain ⟨x, hxS⟩ := hSne
    refine ⟨x, hxS, ?_⟩
    have hlt : (G.induce S).degree ⟨x, hxS⟩ < Fintype.card S :=
      (G.induce S).degree_lt_card_verts ⟨x, hxS⟩
    have hcard : Fintype.card S = Nat.card S := Nat.card_eq_fintype_card.symm
    have hsub : {u ∈ S | G.Adj x u} = Subtype.val '' ((G.induce S).neighborSet ⟨x, hxS⟩) := by
      ext u
      simp [SimpleGraph.mem_neighborSet, and_comm]
    rw [hsub, Set.ncard_image_of_injective _ Subtype.coe_injective, SimpleGraph.ncard_neighborSet]
    omega
  · have hP_S : (G.induce S).IsTopologicallyPlanar := hP.induce S
    have hK3_S : (G.induce S).CliqueFree 3 := by
      intro t ht
      refine hK3 (t.map ⟨Subtype.val, Subtype.coe_injective⟩) ?_
      refine ⟨fun a ha b hb hab ↦ ?_, by simpa using ht.card_eq⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact ht.1 ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
    have heuler := hP_S.euler_edge_bounds.2 (by omega) hK3_S
    have hsum : ∑ v : S, (G.induce S).degree v = 2 * (G.induce S).edgeFinset.card :=
      (G.induce S).sum_degrees_eq_twice_card_edges
    have hedge : (G.induce S).edgeSet.ncard = (G.induce S).edgeFinset.card := by
      rw [← Set.ncard_coe_finset (G.induce S).edgeFinset, SimpleGraph.coe_edgeFinset]
    have hV : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
    have hex : ∃ v : S, (G.induce S).degree v ≤ 3 := by
      by_contra hall
      push Not at hall
      have hge : 4 * Fintype.card S ≤ ∑ v : S, (G.induce S).degree v := by
        calc
          4 * Fintype.card S = ∑ _v : S, 4 := by simp [mul_comm]
          _ ≤ ∑ v : S, (G.induce S).degree v := Finset.sum_le_sum fun v _ ↦ hall v
      omega
    obtain ⟨⟨v, hvS⟩, hvdeg⟩ := hex
    refine ⟨v, hvS, ?_⟩
    have hsub : {u ∈ S | G.Adj v u} = Subtype.val '' ((G.induce S).neighborSet ⟨v, hvS⟩) := by
      ext u
      simp [SimpleGraph.mem_neighborSet, and_comm]
    rw [hsub, Set.ncard_image_of_injective _ Subtype.coe_injective, SimpleGraph.ncard_neighborSet]
    exact hvdeg

/-- Every finite triangle-free topologically planar simple graph is `3`-degenerate. -/
theorem isDegenerate_three_of_isTopologicallyPlanar_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) (hK3 : G.CliqueFree 3) :
    G.IsDegenerate 3 :=
  (isSubgraphDegenerate_three_of_isTopologicallyPlanar_of_cliqueFree hP hK3).isDegenerate

/-- Every orientation of a finite connected triangle-free topologically planar simple graph is
1-cop strong-push winning. -/
theorem isStrongPushCopWin_one_of_isTopologicallyPlanar_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hP : G.IsTopologicallyPlanar) (hK3 : G.CliqueFree 3) : IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD
    (isSubgraphDegenerate_three_of_isTopologicallyPlanar_of_cliqueFree hP hK3)

/-- Every orientation of a finite connected triangle-free topologically planar simple graph has
strong-push cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_isTopologicallyPlanar_of_cliqueFree [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {D : Digraph V} (hD : D.IsOrientationOf G)
    (hP : G.IsTopologicallyPlanar) (hK3 : G.CliqueFree 3) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hconn hD
    (isSubgraphDegenerate_three_of_isTopologicallyPlanar_of_cliqueFree hP hK3)

/-- Every finite $3$-dimensional grid graph `Combinatorics.Grid.gridGraph α` (`α : Fin 3 → ℕ`)
is `3`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_three_gridGraph (α : Fin 3 → ℕ) :
    (Combinatorics.Grid.gridGraph α).IsSubgraphDegenerate 3 := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  classical
  have hTne : S.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, Set.mem_toFinset.mpr hx⟩
  obtain ⟨x, hxT, hmin⟩ :=
    Finset.exists_min_image S.toFinset (fun z ↦ ∑ i : Fin 3, (z i : ℕ)) hTne
  have hxS : x ∈ S := Set.mem_toFinset.mp hxT
  let g : Fin 3 → (∀ j : Fin 3, Fin (α j + 1)) := fun i j ↦
    if j = i then ⟨min ((x j : ℕ) + 1) (α j), Nat.lt_succ_of_le (min_le_right _ _)⟩ else x j
  have hsub : {y ∈ S | (Combinatorics.Grid.gridGraph α).Adj x y} ⊆ Set.range g := by
    intro y ⟨hyS, hadj⟩
    obtain ⟨i, hadj_i, heq⟩ := Combinatorics.Grid.gridGraph_adj.mp hadj
    rw [SimpleGraph.pathGraph_adj] at hadj_i
    have hsum_le : ∑ j : Fin 3, (x j : ℕ) ≤ ∑ j : Fin 3, (y j : ℕ) :=
      hmin y (Set.mem_toFinset.mpr hyS)
    have hx_split : ∑ j : Fin 3, (x j : ℕ) =
        (x i : ℕ) + ∑ j ∈ Finset.univ.erase i, (x j : ℕ) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (x j : ℕ)) (Finset.mem_univ i)).symm
    have hy_split : ∑ j : Fin 3, (y j : ℕ) =
        (y i : ℕ) + ∑ j ∈ Finset.univ.erase i, (y j : ℕ) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (y j : ℕ)) (Finset.mem_univ i)).symm
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, (x j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (y j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (heq j (Finset.ne_of_mem_erase hj))
    rw [hx_split, hy_split, hsum_erase] at hsum_le
    have hsucc : (x i : ℕ) + 1 = (y i : ℕ) := by omega
    refine ⟨i, funext fun j ↦ ?_⟩
    dsimp [g]
    split_ifs with hj
    · rw [hj]
      apply Fin.ext
      have hy_le : (y i : ℕ) ≤ α i := Nat.lt_succ_iff.mp (y i).isLt
      change min ((x i : ℕ) + 1) (α i) = (y i : ℕ)
      rw [hsucc, min_eq_left hy_le]
    · exact heq j hj
  refine ⟨x, hxS, ?_⟩
  calc
    {y ∈ S | (Combinatorics.Grid.gridGraph α).Adj x y}.ncard
        ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (g '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = 3 := by simp

/-- Every finite $3$-dimensional grid graph `Combinatorics.Grid.gridGraph α` (`α : Fin 3 → ℕ`)
is `3`-degenerate. -/
theorem isDegenerate_three_gridGraph (α : Fin 3 → ℕ) :
    (Combinatorics.Grid.gridGraph α).IsDegenerate 3 :=
  (isSubgraphDegenerate_three_gridGraph α).isDegenerate

/-- Every orientation of a finite $3$-dimensional grid graph `Combinatorics.Grid.gridGraph α`
(`α : Fin 3 → ℕ`) is 1-cop strong-push winning. -/
theorem isStrongPushCopWin_one_of_gridGraph_three (α : Fin 3 → ℕ)
    {D : Digraph (∀ i : Fin 3, Fin (α i + 1))}
    (hD : D.IsOrientationOf (Combinatorics.Grid.gridGraph α)) :
    IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three
    (Combinatorics.Grid.connected_gridGraph α) hD (isSubgraphDegenerate_three_gridGraph α)

/-- Every orientation of a finite $3$-dimensional grid graph `Combinatorics.Grid.gridGraph α`
(`α : Fin 3 → ℕ`) has strong-push cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_gridGraph_three (α : Fin 3 → ℕ)
    {D : Digraph (∀ i : Fin 3, Fin (α i + 1))}
    (hD : D.IsOrientationOf (Combinatorics.Grid.gridGraph α)) :
    strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three
    (Combinatorics.Grid.connected_gridGraph α) hD (isSubgraphDegenerate_three_gridGraph α)

/-- Every finite connected simple graph of maximum degree at most `4` that is not `4`-regular is
`3`-subgraph-degenerate: `Set.univ` has a vertex of degree at most `3` by non-regularity, and any
nonempty proper subset `S ≠ Set.univ` has a vertex `x ∈ S` adjacent to some `y ∉ S`, leaving at
most `G.degree x - 1 ≤ 3` neighbors of `x` inside `S`. -/
theorem isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : G.maxDegree ≤ 4)
    (hnreg : ¬ G.IsRegularOfDegree 4) : G.IsSubgraphDegenerate 3 := by
  rw [SimpleGraph.isSubgraphDegenerate_iff]
  intro S _ hSne
  by_cases hSu : S = Set.univ
  · subst hSu
    have hex : ∃ x : V, G.degree x ≤ 3 := by
      by_contra hall
      push Not at hall
      have hreg : G.IsRegularOfDegree 4 := fun x ↦ by
        have hle : G.degree x ≤ 4 := (G.degree_le_maxDegree x).trans hmax
        have hgt : 3 < G.degree x := hall x
        omega
      exact hnreg hreg
    obtain ⟨x, hx⟩ := hex
    have hset : {w ∈ (Set.univ : Set V) | G.Adj x w} = G.neighborSet x := by ext; simp
    exact ⟨x, Set.mem_univ x, by rw [hset, G.ncard_neighborSet x]; exact hx⟩
  · have hex_out : ∃ y₀ : V, y₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hSu (Set.eq_univ_of_forall hall)
    obtain ⟨x₀, hx₀S⟩ := hSne
    obtain ⟨y₀, hy₀S⟩ := hex_out
    obtain ⟨w⟩ := hconn x₀ y₀
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_boundary_edge_of_walk w hx₀S hy₀S
    have hsub : {u ∈ S | G.Adj x u} ⊆ G.neighborSet x \ {y} :=
      fun u ⟨huS, hxu⟩ ↦ ⟨hxu, fun huy ↦ hyS (huy ▸ huS)⟩
    have hins : insert y (G.neighborSet x \ {y}) = G.neighborSet x :=
      Set.insert_sdiff_self_of_mem hxy
    have hcard_ins : (insert y (G.neighborSet x \ {y})).ncard =
        (G.neighborSet x \ {y}).ncard + 1 :=
      Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) (Set.toFinite _)
    rw [hins, G.ncard_neighborSet x] at hcard_ins
    have hle_sdiff : {u ∈ S | G.Adj x u}.ncard ≤ (G.neighborSet x \ {y}).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hdeg_x : G.degree x ≤ 4 := (G.degree_le_maxDegree x).trans hmax
    exact ⟨x, hxS, by omega⟩

/-- Ordering-based `SimpleGraph.IsDegenerate 3` form of
`isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree`. -/
theorem isDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hmax : G.maxDegree ≤ 4)
    (hnreg : ¬ G.IsRegularOfDegree 4) : G.IsDegenerate 3 :=
  (isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree
    hconn hmax hnreg).isDegenerate

/-- Every orientation of a finite connected non-`4`-regular simple graph with `G.maxDegree ≤ 4` is
1-cop strong-push winning. -/
theorem isStrongPushCopWin_one_of_maxDegree_le_four_of_not_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V}
    (hD : D.IsOrientationOf G) (hmax : G.maxDegree ≤ 4) (hnreg : ¬ G.IsRegularOfDegree 4) :
    IsStrongPushCopWin D 1 :=
  isStrongPushCopWin_one_of_isSubgraphDegenerate_three hconn hD
    (isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree hconn hmax hnreg)

/-- Every orientation of a finite connected non-`4`-regular simple graph with `G.maxDegree ≤ 4` has
strong-push cop number `1`. -/
theorem strongPushCopNumber_eq_one_of_maxDegree_le_four_of_not_isRegularOfDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {D : Digraph V}
    (hD : D.IsOrientationOf G) (hmax : G.maxDegree ≤ 4) (hnreg : ¬ G.IsRegularOfDegree 4) :
    strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hconn hD
    (isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree hconn hmax hnreg)

end ThreeDegenerate

/-! ### 5. Intended-Domain Non-Vacuity Witnesses: Wheel Graph $W_5$ and Fan Graph $F_4$ -/

section NonVacuityWitness

/-- The `6`-vertex wheel graph $W_5$ on `Fin 6` (central hub `0` of degree `5` joined to all five
rim vertices `1, 2, 3, 4, 5` and outer `5`-cycle `1 - 2 - 3 - 4 - 5 - 1` of rim vertices of degree
`3`). -/
@[expose, nolint defsWithUnderscore] def wheelFiveGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `wheelFiveGraph`. -/
theorem wheelFiveGraph_def :
    wheelFiveGraph =
      { Adj := fun u v ↦
          (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
            (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
            (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
            (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
            (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
            (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)
        symm := wheelFiveGraph.symm
        loopless := wheelFiveGraph.loopless } := rfl

/-- Explicit adjacency characterization for `wheelFiveGraph`. -/
@[simp, grind =] theorem wheelFiveGraph_adj (u v : Fin 6) :
    wheelFiveGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
        (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) := .rfl

@[nolint defsWithUnderscore]
instance instDecidableRelWheelFiveGraphAdj : DecidableRel wheelFiveGraph.Adj := fun u v ↦
  inferInstanceAs <| Decidable <|
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)

/-- The wheel graph $W_5$ is connected because hub `0` is adjacent to every nonzero vertex. -/
theorem wheelFiveGraph_connected : wheelFiveGraph.Connected := by
  refine wheelFiveGraph.connected_iff_exists_forall_reachable.mpr ⟨0, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · rw [hv]
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)

/-- Hub `0` of `wheelFiveGraph` has degree `5`, while every rim vertex `v ≠ 0` has degree `3`. -/
theorem wheelFiveGraph_degrees :
    wheelFiveGraph.degree 0 = 5 ∧ ∀ v : Fin 6, v ≠ 0 → wheelFiveGraph.degree v = 3 :=
  ⟨by decide, by decide⟩

/-- The wheel graph $W_5$ has maximum degree `5`, placing it strictly outside the maximum-degree-`4`
class. -/
theorem wheelFiveGraph_maxDegree : wheelFiveGraph.maxDegree = 5 := by decide

/-- `wheelFiveGraph` is not `2`-subgraph-degenerate since every vertex has degree at least `3`. -/
theorem wheelFiveGraph_not_isSubgraphDegenerate_two :
    ¬ wheelFiveGraph.IsSubgraphDegenerate 2 := by
  intro h2
  obtain ⟨v, _, hv⟩ := h2 Set.univ Set.finite_univ Set.univ_nonempty
  have hset : {w ∈ (Set.univ : Set (Fin 6)) | wheelFiveGraph.Adj v w} =
      wheelFiveGraph.neighborSet v := by ext; simp
  rw [hset, wheelFiveGraph.ncard_neighborSet v] at hv
  have hmin : ∀ x : Fin 6, 3 ≤ wheelFiveGraph.degree x := by decide
  exact absurd hv (not_le_of_gt (hmin v))

/-- The canonical ordering `Equiv.refl (Fin 6)` (`0, 1, 2, 3, 4, 5`) is a `3`-degeneracy ordering
of `wheelFiveGraph`. -/
theorem wheelFiveGraph_isDegeneracyOrdering_three :
    wheelFiveGraph.IsDegeneracyOrdering 3 (Equiv.refl (Fin 6)) := by
  rw [wheelFiveGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  decide

/-- The wheel graph $W_5$ is `3`-degenerate. -/
theorem wheelFiveGraph_isDegenerate_three : wheelFiveGraph.IsDegenerate 3 :=
  SimpleGraph.isDegenerate_iff_exists_equiv_fin.mpr
    ⟨6, Equiv.refl (Fin 6), wheelFiveGraph_isDegeneracyOrdering_three⟩

/-- The wheel graph $W_5$ is `3`-subgraph-degenerate. -/
theorem wheelFiveGraph_isSubgraphDegenerate_three : wheelFiveGraph.IsSubgraphDegenerate 3 :=
  wheelFiveGraph_isDegenerate_three.isSubgraphDegenerate

/-- The wheel graph $W_5$ has exact degeneracy `3`. -/
theorem wheelFiveGraph_degeneracy : wheelFiveGraph.degeneracy = 3 := by
  apply le_antisymm
  · exact wheelFiveGraph_isSubgraphDegenerate_three.degeneracy_le
  · by_contra hlt
    have hle2 : wheelFiveGraph.degeneracy ≤ 2 := by omega
    exact wheelFiveGraph_not_isSubgraphDegenerate_two
      (wheelFiveGraph.degeneracy_le_iff_of_finite.mp hle2)

/-- Every orientation of `wheelFiveGraph` has strong-push cop number `1`. -/
theorem wheelFiveGraph_strongPushCopNumber_eq_one {D : Digraph (Fin 6)}
    (hD : D.IsOrientationOf wheelFiveGraph) : strongPushCopNumber D = 1 :=
  strongPushCopNumber_eq_one_of_isDegenerate_three wheelFiveGraph_connected hD
    wheelFiveGraph_isDegenerate_three

/-- Joint intended-domain non-vacuity witness for both `wheelFiveGraph` ($W_5$, strictly outside
$\Delta \le 4$ and strictly `3`-degenerate) and its `5`-vertex fan subgraph $W_5 - \{5\}$
(connected, $\Delta = 4$, not `4`-regular). -/
theorem wheelFiveGraph_nonvacuity :
    wheelFiveGraph.Connected ∧
      wheelFiveGraph.maxDegree = 5 ∧
      ¬ wheelFiveGraph.maxDegree ≤ 4 ∧
      ¬ wheelFiveGraph.IsSubgraphDegenerate 2 ∧
      ¬ wheelFiveGraph.IsDegenerate 2 ∧
      wheelFiveGraph.IsSubgraphDegenerate 3 ∧
      wheelFiveGraph.IsDegenerate 3 ∧
      wheelFiveGraph.degeneracy = 3 ∧
      (∃ D : Digraph (Fin 6), D.IsOrientationOf wheelFiveGraph) ∧
      (∀ D : Digraph (Fin 6), D.IsOrientationOf wheelFiveGraph →
        IsStrongPushCopWin D 1 ∧ strongPushCopNumber D = 1 ∧
          D.outDegree 5 + D.inDegree 5 ≤ 3 ∧
          strongPushCopNumber (D.induce {x : Fin 6 | x ≠ 5}) = 1) ∧
      (let F := wheelFiveGraph.induce {x : Fin 6 | x ≠ 5};
        F.Connected ∧ F.maxDegree ≤ 4 ∧ ¬ F.IsRegularOfDegree 4 ∧ F.IsSubgraphDegenerate 3) := by
  let F := wheelFiveGraph.induce {x : Fin 6 | x ≠ 5}
  have hF_conn : F.Connected := by
    have h0 : (0 : Fin 6) ≠ 5 := by decide
    refine F.connected_iff_exists_forall_reachable.mpr ⟨⟨0, h0⟩, fun u ↦ ?_⟩
    by_cases hu : u.1 = 0
    · have hu0 : (⟨0, h0⟩ : {x : Fin 6 | x ≠ 5}) = u := Subtype.ext hu.symm
      exact hu0 ▸ .refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hu⟩)
  have hF_max : F.maxDegree ≤ 4 := by decide
  have hF_nreg : ¬ F.IsRegularOfDegree 4 := by
    intro hreg
    have h1 : F.degree ⟨1, by decide⟩ = 4 := hreg ⟨1, by decide⟩
    have h1_eq : F.degree ⟨1, by decide⟩ = 2 := by decide
    omega
  have hF_deg3 : F.IsSubgraphDegenerate 3 :=
    isSubgraphDegenerate_three_of_maxDegree_le_four_of_not_isRegularOfDegree
      hF_conn hF_max hF_nreg
  refine ⟨wheelFiveGraph_connected, wheelFiveGraph_maxDegree,
    by rw [wheelFiveGraph_maxDegree]; decide,
    wheelFiveGraph_not_isSubgraphDegenerate_two,
    fun h2 ↦ wheelFiveGraph_not_isSubgraphDegenerate_two h2.isSubgraphDegenerate,
    wheelFiveGraph_isSubgraphDegenerate_three,
    wheelFiveGraph_isDegenerate_three,
    wheelFiveGraph_degeneracy,
    wheelFiveGraph.exists_isOrientationOf,
    fun D hD ↦ ⟨isStrongPushCopWin_one_of_isDegenerate_three wheelFiveGraph_connected hD
      wheelFiveGraph_isDegenerate_three, wheelFiveGraph_strongPushCopNumber_eq_one hD,
      by rw [hD.outDegree_add_inDegree 5, wheelFiveGraph_degrees.2 5 (by decide)],
      strongPushCopNumber_eq_one_of_isSubgraphDegenerate_three hF_conn (hD.induce _) hF_deg3⟩,
    ⟨hF_conn, hF_max, hF_nreg, hF_deg3⟩⟩

end NonVacuityWitness

end Papers.arxiv_2505_21450
