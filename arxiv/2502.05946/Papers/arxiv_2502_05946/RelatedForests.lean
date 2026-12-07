module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "Algorithm for Constructing
   Related Spanning Directed Forests of Minimum Weight", arXiv:2502.05946 (v2),
   https://arxiv.org/abs/2502.05946v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2502_05946.EnteringForest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Related and Related Spanning Directed Forests of Minimum Weight

This module formalizes pseudo-related and related spanning entering forests, surgical transformation
of minimal pseudo-descendants into minimal descendants, root-increment optimality criteria, direct
construction of minimal descendants bypassing pseudo-descendants, undirected component search with
exit-arc cutting, and absorbing-tree weight update identities for Vasily Buslov's paper
*Algorithm for Constructing Related Spanning Directed Forests of Minimum Weight*
(`arXiv:2502.05946v2`), proved under standard Lean axioms:

1. **Pseudo-related and related forests**:
   pseudo-descendant classes `pseudoDescendants V F y` and `IsPseudoRelated`, coincidence of
   outgoing arcs outside `treeVerts F y`, exact correspondence with rootless replacements from
   `forestsNoRootIn V (treeVerts F y)`, total weight difference localization onto `treeVerts F y`,
   descendants `IsDescendantVia` and `IsDescendant`, uniqueness of the exit arc from
   `treeVerts F y` and uniqueness of the absorbing root `x` with `treeVerts R x = treeVerts F x ∪
   treeVerts F y`, preservation of all non-absorbing component trees, and existence of both minimal
   descendants and minimal ancestors between `minSpanningForests V v (k + 1)` and
   `minSpanningForests V v k`.
2. **Surgical conversion of minimal pseudo-descendants into minimal descendants**:
   the induced weak component carrier `inducedComponentOf H Y y` of `y` in `H.induce Y` and surgical
   replacement `arcReplace F G (inducedComponentOf G (treeVerts F y) y)` turning any minimal
   pseudo-descendant `G` into a minimal descendant of `F`.
3. **Root increments, optimality of pseudo-descendants, and bypassing pseudo-descendants**:
   the root-elimination weight increment `rootIncrement V F v q`, recurrence for
   `minForestWeight V v k`, empty-forest termination characterization across `m ≤ k` via
   `outForestMin = ⊤`, necessary and sufficient conditions for `G ∈ pseudoDescendants V F y` to be
   minimal, and direct surgical construction `R = arcReplace F H D` from an optimal rootless forest
   `H ∈ forestsNoRootIn V (treeVerts F y)` without materializing a full pseudo-descendant.
4. **Undirected component search and absorbing-tree weight recurrences**:
   recovery of `D = inducedComponentOf H Y y` as the undirected connected component of `y` in
   `H.toSimpleGraphInclusive.deleteEdges {s(w, u)}` after cutting the unique exit arc `(w, u)` into
   `Yᶜ`, additive update of `forestMin` on the absorbing tree `treeVerts R x`, and surgical
   decomposition of `outForestMin V v Y` across `Y \ D` and `D`.

## Main declarations

- `Papers.arxiv_2502_05946.pseudoDescendants`, `Papers.arxiv_2502_05946.IsPseudoRelated`,
  `Papers.arxiv_2502_05946.adj_eq_of_mem_pseudoDescendants`,
  `Papers.arxiv_2502_05946.arcReplace_mem_pseudoDescendants`,
  `Papers.arxiv_2502_05946.digraphWeight_sub_of_mem_pseudoDescendants`
- `Papers.arxiv_2502_05946.IsDescendantVia`, `Papers.arxiv_2502_05946.IsDescendant`,
  `Papers.arxiv_2502_05946.existsUnique_exitArc_of_isDescendantVia`,
  `Papers.arxiv_2502_05946.existsUnique_absorbingRoot_of_isDescendantVia`,
  `Papers.arxiv_2502_05946.subsetWeight_absorbing_of_isDescendantVia`
- `Papers.arxiv_2502_05946.property_four_exists_minDescendant`,
  `Papers.arxiv_2502_05946.property_four_exists_minAncestor`
- `Papers.arxiv_2502_05946.inducedComponentOf`,
  `Papers.arxiv_2502_05946.theorem_one_minDescendant_of_pseudoDescendant`
- `Papers.arxiv_2502_05946.rootIncrement`,
  `Papers.arxiv_2502_05946.minForestWeight_eq_of_mem_minSpanningForests`,
  `Papers.arxiv_2502_05946.spanningForests_le_eq_empty_iff`,
  `Papers.arxiv_2502_05946.spanningForests_eq_empty_iff_forall_outForestMin_eq_top`,
  `Papers.arxiv_2502_05946.property_five_mem_minSpanningForests_iff`,
  `Papers.arxiv_2502_05946.theorem_two_bypass_pseudoDescendants`
- `Papers.arxiv_2502_05946.existsUnique_exitArc_and_deleteEdge_component`,
  `Papers.arxiv_2502_05946.forestMin_absorbing_tree_eq`,
  `Papers.arxiv_2502_05946.outForestMin_surgical_decomp`

## Source correspondence

- Section 3.1 (`Pseudo-related and related forests`, lines 146–176):
  - Pseudo-descendants $\mathcal{P}^F_y$ and pseudo-relatedness: `pseudoDescendants`,
    `IsPseudoRelated`, `adj_eq_of_mem_pseudoDescendants`,
    `eq_arcReplace_of_mem_pseudoDescendants`, `mem_forestsNoRootIn_of_mem_pseudoDescendants`,
    `arcReplace_mem_pseudoDescendants`.
  - Equation `\label{ps}` (lines 153–156): `digraphWeight_sub_of_mem_pseudoDescendants`.
  - Descendants, exit arc, absorbing root, and Equation `\label{p}` (lines 160–169):
    `IsDescendantVia`, `IsDescendant`, `existsUnique_exitArc_of_isDescendantVia`,
    `existsUnique_absorbingRoot_of_isDescendantVia`,
    `mem_inRoots_and_ne_of_mem_pseudoDescendants`, `exitArc_mem_treeVerts_absorbingRoot`,
    `treeVerts_and_adj_eq_of_ne_absorbingRoot`, `induce_treeVerts_absorbingRoot_eq_treeAt`,
    `subsetWeight_absorbing_of_isDescendantVia`,
    `subsetWeight_treeVerts_absorbing_of_isDescendantVia`.
  - Property 4 (lines 173–174): `property_four_exists_minDescendant`,
    `property_four_exists_minAncestor`.
- Section 3.2 (`Descendants among pseudo-descendants`, lines 258–362):
  - Induced component $\mathcal{D}$ and Theorem 1 (lines 342–362): `inducedComponentOf`,
    `theorem_one_minDescendant_of_pseudoDescendant`.
- Section 4.1 (`Bypassing the stage of pseudo-descendants to descendants`, lines 459–511):
  - Property 5, Equations `\label{ul}` and `\label{potom}` (lines 464–482):
    `rootIncrement`, `rootIncrement_add_forestMin_of_mem_minSpanningForests`,
    `rootIncrement_eq_subReal_forestMin_of_mem_minSpanningForests`,
    `minForestWeight_eq_of_mem_minSpanningForests`, `spanningForests_le_eq_empty_iff`,
    `spanningForests_eq_empty_iff_forall_outForestMin_eq_top`,
    `property_five_mem_minSpanningForests_iff`.
  - Theorem 2 / `\label{muh}` (lines 488–507): `theorem_two_bypass_pseudoDescendants`.
- Section 4.2 (`Finding a connected component and an absorbing tree`, lines 513–546):
  - Undirected component search cutting the unique exit arc `(w, u)` (lines 520–526):
    `existsUnique_exitArc_and_deleteEdge_component`.
  - Absorbing-tree recurrence `\label{Z}` (lines 530–535): `forestMin_absorbing_tree_eq`.
  - Surgical weight identity `\label{Y}` (lines 537–542): `outForestMin_surgical_decomp`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2502_05946

section PseudoRelatedAndRelatedForests
variable {α : Type*}

/-- The set of pseudo-descendants of a spanning entering forest `F` obtained by eliminating the
root `y`: spanning forests `G` with one fewer root than `F`, root set `inRootSet F \ {y}`, and
identical induced trees `treeAt F q` on `treeVerts F q` for every remaining root
`q ∈ inRootSet G`. -/
def pseudoDescendants [Fintype α] (V F : Digraph α) (y : α) : Set (Digraph α) :=
  {G | ∃ k : ℕ, F ∈ spanningForests V (k + 1) ∧ G ∈ spanningForests V k ∧
    y ∈ inRoots F ∧ inRootSet G = inRootSet F \ {y} ∧
    ∀ q ∈ inRootSet G, G.induce (treeVerts F q) = treeAt F q}
lemma pseudoDescendants_def [Fintype α] (V F : Digraph α) (y : α) :
    pseudoDescendants V F y =
      {G | ∃ k : ℕ, F ∈ spanningForests V (k + 1) ∧ G ∈ spanningForests V k ∧
        y ∈ inRoots F ∧ inRootSet G = inRootSet F \ {y} ∧
        ∀ q ∈ inRootSet G, G.induce (treeVerts F q) = treeAt F q} := rfl
@[simp, grind =] theorem mem_pseudoDescendants_iff [Fintype α] {V F G : Digraph α} {y : α} :
    G ∈ pseudoDescendants V F y ↔
      ∃ k : ℕ, F ∈ spanningForests V (k + 1) ∧ G ∈ spanningForests V k ∧
        y ∈ inRoots F ∧ inRootSet G = inRootSet F \ {y} ∧
        ∀ q ∈ inRootSet G, G.induce (treeVerts F q) = treeAt F q := .rfl

/-- Two spanning entering forests `F` and `G` are pseudo-related if `G` is a pseudo-descendant of
`F` with respect to some root `y ∈ inRoots F`. -/
def IsPseudoRelated [Fintype α] (V F G : Digraph α) : Prop :=
  ∃ y ∈ inRoots F, G ∈ pseudoDescendants V F y
lemma isPseudoRelated_def [Fintype α] (V F G : Digraph α) :
    IsPseudoRelated V F G = (∃ y ∈ inRoots F, G ∈ pseudoDescendants V F y) := rfl
@[grind =] theorem isPseudoRelated_iff [Fintype α] {V F G : Digraph α} :
    IsPseudoRelated V F G ↔ ∃ y ∈ inRoots F, G ∈ pseudoDescendants V F y := .rfl

/-- Every pseudo-descendant `G ∈ pseudoDescendants V F y` has the exact same outgoing arcs as `F`
at every vertex outside `treeVerts F y`. -/
theorem adj_eq_of_mem_pseudoDescendants [Fintype α] {V F G : Digraph α} {y : α}
    (hG : G ∈ pseudoDescendants V F y) :
    ∀ u ∉ treeVerts F y, ∀ p : α, G.Adj u p ↔ F.Adj u p := by
  obtain ⟨k, hF_span, hG_span, _, hroots, hind⟩ := mem_pseudoDescendants_iff.mp hG
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  have hG_in : IsInForest G := (mem_spanningForests_iff.mp hG_span).2.1
  intro u huNotY p
  obtain ⟨q, ⟨hqF, huq⟩, -⟩ := hF.existsUnique_root_reflTransGen u
  have hu_tree : u ∈ treeVerts F q := (hF.mem_treeVerts_iff_reflTransGen hqF).mpr huq
  have hqG : q ∈ inRootSet G := hroots ▸ ⟨hqF, fun h ↦ huNotY (h ▸ hu_tree)⟩
  by_cases huq_eq : u = q
  · subst huq_eq
    exact ⟨fun h ↦ ((mem_inRootSet_iff.mp hqG) p h).elim,
      fun h ↦ ((mem_inRootSet_iff.mp hqF) p h).elim⟩
  · have hex_step : ∃ p₀ : α, F.Adj u p₀ ∧ ReflTransGen F.Adj p₀ q := by
      cases huq using ReflTransGen.head_induction_on with
      | refl => exact (huq_eq rfl).elim
      | head hFp₀ hp₀q => exact ⟨_, hFp₀, hp₀q⟩
    obtain ⟨p₀, hFp₀, hp₀q⟩ := hex_step
    have hp₀_tree : p₀ ∈ treeVerts F q := (hF.mem_treeVerts_iff_reflTransGen hqF).mpr hp₀q
    have hGp₀ : G.Adj u p₀ := by
      have hadj_ind : (G.induce (treeVerts F q)).Adj ⟨u, hu_tree⟩ ⟨p₀, hp₀_tree⟩ ↔
          (treeAt F q).Adj ⟨u, hu_tree⟩ ⟨p₀, hp₀_tree⟩ := by rw [hind q hqG]
      rw [Digraph.induce_adj, treeAt_adj] at hadj_ind
      exact hadj_ind.mpr hFp₀
    exact ⟨fun hGp ↦ hG_in.eq_of_adj_left hGp hGp₀ ▸ hFp₀,
      fun hFp ↦ hF.eq_of_adj_left hFp hFp₀ ▸ hGp₀⟩

/-- Every pseudo-descendant `G ∈ pseudoDescendants V F y` equals
`arcReplace F G (treeVerts F y)`. -/
theorem eq_arcReplace_of_mem_pseudoDescendants [Fintype α] {V F G : Digraph α} {y : α}
    (hG : G ∈ pseudoDescendants V F y) :
    G = arcReplace F G (treeVerts F y) := by
  have hadj := adj_eq_of_mem_pseudoDescendants hG
  ext u p
  by_cases hu : u ∈ treeVerts F y
  · exact (arcReplace_adj_of_mem hu p).symm
  · rw [arcReplace_adj_of_notMem hu p, hadj u hu p]

/-- Every pseudo-descendant `G ∈ pseudoDescendants V F y` belongs to
`forestsNoRootIn V (treeVerts F y)`. -/
theorem mem_forestsNoRootIn_of_mem_pseudoDescendants [Fintype α] {V F G : Digraph α} {y : α}
    (hG : G ∈ pseudoDescendants V F y) :
    G ∈ forestsNoRootIn V (treeVerts F y) := by
  obtain ⟨k, hF_span, hG_span, hy, hroots, -⟩ := mem_pseudoDescendants_iff.mp hG
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  have hy_set : y ∈ inRootSet F := mem_inRoots_iff.mp hy
  obtain ⟨hGV, hG_in, -⟩ := mem_spanningForests_iff.mp hG_span
  refine mem_forestsNoRootIn_iff.mpr ⟨hGV, hG_in, Set.disjoint_left.mpr fun r hrG hrY ↦ ?_⟩
  rw [hroots] at hrG
  have hr_inter : r ∈ inRootSet F ∩ treeVerts F y := ⟨hrG.1, hrY⟩
  rw [hF.inRootSet_inter_treeVerts hy_set, Set.mem_singleton_iff] at hr_inter
  exact hrG.2 hr_inter

/-- Replacing outgoing arcs of `F ∈ spanningForests V (k + 1)` on `treeVerts F y` (`y ∈ inRoots F`)
with any `H ∈ forestsNoRootIn V (treeVerts F y)` produces a pseudo-descendant of `F`. -/
theorem arcReplace_mem_pseudoDescendants [Fintype α] {V F H : Digraph α} {k : ℕ} {y : α}
    (hF : F ∈ spanningForests V (k + 1)) (hy : y ∈ inRoots F)
    (hH : H ∈ forestsNoRootIn V (treeVerts F y)) :
    arcReplace F H (treeVerts F y) ∈ pseudoDescendants V F y := by
  have hF_in : IsInForest F := (mem_spanningForests_iff.mp hF).2.1
  have hy_set : y ∈ inRootSet F := mem_inRoots_iff.mp hy
  have hroots : inRootSet (arcReplace F H (treeVerts F y)) = inRootSet F \ {y} :=
    inRootSet_arcReplace_treeVerts_of_noRoot hF_in hy_set (mem_forestsNoRootIn_iff.mp hH).2.2
  refine mem_pseudoDescendants_iff.mpr
    ⟨k, hF, arcReplace_treeVerts_mem_spanningForests_of_noRoot hF hy hH, hy, hroots, fun q hq ↦ ?_⟩
  rw [hroots] at hq
  rw [induce_arcReplace_of_disjoint F H (hF_in.treeVerts_disjoint_of_ne hq.1 hy_set hq.2),
    ← treeAt_def]

/-- Total weight difference between a pseudo-descendant `G ∈ pseudoDescendants V F y` and `F`
equals the subset weight difference on `treeVerts F y`. -/
theorem digraphWeight_sub_of_mem_pseudoDescendants [Fintype α] {V F G : Digraph α}
    (v : α → α → ℝ) {y : α} (hG : G ∈ pseudoDescendants V F y) :
    digraphWeight v G - digraphWeight v F =
      subsetWeight v G (treeVerts F y) - subsetWeight v F (treeVerts F y) := by
  have hwG : digraphWeight v G =
      subsetWeight v G (treeVerts F y) + subsetWeight v F (treeVerts F y)ᶜ := by
    conv_lhs => rw [eq_arcReplace_of_mem_pseudoDescendants hG]
    exact digraphWeight_arcReplace v F G (treeVerts F y)
  have hwF := subsetWeight_add_compl v F (treeVerts F y)
  linarith

/-- A forest `R` is a descendant of `F` via root `y` if `R ∈ pseudoDescendants V F y` and the
subdigraph of `R` induced on `treeVerts F y` is an entering tree. -/
def IsDescendantVia [Fintype α] (V F R : Digraph α) (y : α) : Prop :=
  R ∈ pseudoDescendants V F y ∧ IsInTree (R.induce (treeVerts F y))
lemma isDescendantVia_def [Fintype α] (V F R : Digraph α) (y : α) :
    IsDescendantVia V F R y =
      (R ∈ pseudoDescendants V F y ∧ IsInTree (R.induce (treeVerts F y))) := rfl
@[grind =] theorem isDescendantVia_iff [Fintype α] {V F R : Digraph α} {y : α} :
    IsDescendantVia V F R y ↔
      R ∈ pseudoDescendants V F y ∧ IsInTree (R.induce (treeVerts F y)) := .rfl

/-- A forest `R` is a descendant of `F` (so `F` is an ancestor of `R`, and `F` and `R` are related
forests) if `IsDescendantVia V F R y` holds for some root `y ∈ inRoots F`. -/
def IsDescendant [Fintype α] (V F R : Digraph α) : Prop :=
  ∃ y ∈ inRoots F, IsDescendantVia V F R y
lemma isDescendant_def [Fintype α] (V F R : Digraph α) :
    IsDescendant V F R = (∃ y ∈ inRoots F, IsDescendantVia V F R y) := rfl
@[grind =] theorem isDescendant_iff [Fintype α] {V F R : Digraph α} :
    IsDescendant V F R ↔ ∃ y ∈ inRoots F, IsDescendantVia V F R y := .rfl

/-- `IsDescendantVia V F R y` implies `IsDescendant V F R`. -/
theorem IsDescendantVia.isDescendant [Fintype α] {V F R : Digraph α} {y : α}
    (h : IsDescendantVia V F R y) : IsDescendant V F R := by
  obtain ⟨_, _, _, hy, -⟩ := mem_pseudoDescendants_iff.mp h.1; exact ⟨y, hy, h⟩

/-- Every descendant `R` of `F` is pseudo-related to `F`. -/
theorem IsDescendant.isPseudoRelated [Fintype α] {V F R : Digraph α}
    (h : IsDescendant V F R) : IsPseudoRelated V F R := by
  obtain ⟨y, hy, hdesc⟩ := isDescendant_iff.mp h; exact ⟨y, hy, hdesc.1⟩

/-- If `IsDescendantVia V F R y`, there is a unique directed arc `(w, u)` of `R` leaving
`treeVerts F y`, and its tail `w` is the unique root of `R.induce (treeVerts F y)`. -/
theorem existsUnique_exitArc_of_isDescendantVia [Fintype α] {V F R : Digraph α} {y : α}
    (h : IsDescendantVia V F R y) :
    ∃! e : α × α, R.Adj e.1 e.2 ∧ e.1 ∈ treeVerts F y ∧ e.2 ∉ treeVerts F y := by
  obtain ⟨hR_pseudo, hR_tree⟩ := isDescendantVia_iff.mp h
  obtain ⟨_, hR_in, hdisj⟩ :=
    mem_forestsNoRootIn_iff.mp (mem_forestsNoRootIn_of_mem_pseudoDescendants hR_pseudo)
  obtain ⟨w', hw'_root⟩ := isInTree_iff_exists_isInTreeRootedAt.mp hR_tree
  have hw'_not_sink : ¬ R.IsSink w'.1 := fun hsink ↦
    Set.disjoint_left.mp hdisj (mem_inRootSet_iff.mpr hsink) w'.2
  rw [Digraph.isSink_iff] at hw'_not_sink; push Not at hw'_not_sink
  obtain ⟨u, hwu⟩ := hw'_not_sink
  have hu_notY : u ∉ treeVerts F y := fun huY ↦
    hw'_root.isSink_root ⟨u, huY⟩ (Digraph.induce_adj.mpr hwu)
  refine ⟨(w'.1, u), ⟨hwu, w'.2, hu_notY⟩, ?_⟩
  rintro ⟨w₁, u₁⟩ ⟨hw₁u₁, hw₁Y, hu₁_notY⟩
  have hw₁_mem : (⟨w₁, hw₁Y⟩ : treeVerts F y) ∈ inRootSet (R.induce (treeVerts F y)) :=
    mem_inRootSet_iff.mpr fun b hb ↦
      hu₁_notY (hR_in.eq_of_adj_left hw₁u₁ (Digraph.induce_adj.mp hb) ▸ b.2)
  rw [hw'_root.inRootSet_eq_singleton, Set.mem_singleton_iff] at hw₁_mem
  have hw_eq : w₁ = w'.1 := congrArg Subtype.val hw₁_mem
  subst hw_eq
  exact Prod.ext rfl (hR_in.eq_of_adj_left hw₁u₁ hwu)

/-- The tail `w` of any exit arc `(w, u)` of `R` from `treeVerts F y` under
`IsDescendantVia V F R y` is the root of `R.induce (treeVerts F y)`. -/
theorem isInTreeRootedAt_of_exitArc_of_isDescendantVia [Fintype α] {V F R : Digraph α}
    {y w u : α} (h : IsDescendantVia V F R y) (hadj : R.Adj w u) (hw : w ∈ treeVerts F y)
    (hu : u ∉ treeVerts F y) :
    IsInTreeRootedAt (R.induce (treeVerts F y)) ⟨w, hw⟩ := by
  obtain ⟨hR_pseudo, hR_tree⟩ := isDescendantVia_iff.mp h
  have hR_in : IsInForest R :=
    (mem_forestsNoRootIn_iff.mp (mem_forestsNoRootIn_of_mem_pseudoDescendants hR_pseudo)).2.1
  obtain ⟨w', hw'_root⟩ := isInTree_iff_exists_isInTreeRootedAt.mp hR_tree
  have hw_mem : (⟨w, hw⟩ : treeVerts F y) ∈ inRootSet (R.induce (treeVerts F y)) :=
    mem_inRootSet_iff.mpr fun b hb ↦
      hu (hR_in.eq_of_adj_left hadj (Digraph.induce_adj.mp hb) ▸ b.2)
  rw [hw'_root.inRootSet_eq_singleton, Set.mem_singleton_iff] at hw_mem
  exact hw_mem ▸ hw'_root

private lemma reflTransGen_adj_of_mem_treeVerts_pseudoDescendants [Fintype α] {V F G : Digraph α}
    {y q z : α} (hG : G ∈ pseudoDescendants V F y) (hq : q ∈ inRootSet G)
    (hz : z ∈ treeVerts F q) : ReflTransGen G.Adj z q := by
  obtain ⟨k, hF_span, _, hy, hroots, -⟩ := mem_pseudoDescendants_iff.mp hG
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  have hq' : q ∈ inRootSet F \ {y} := hroots ▸ hq
  have hdisj : Disjoint (treeVerts F q) (treeVerts F y) :=
    hF.treeVerts_disjoint_of_ne hq'.1 (mem_inRoots_iff.mp hy) hq'.2
  have hadj := adj_eq_of_mem_pseudoDescendants hG
  have hFzq : ReflTransGen F.Adj z q := (hF.mem_treeVerts_iff_reflTransGen hq'.1).mp hz
  induction hFzq using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbq ih =>
    have ha_q : a ∈ treeVerts F q :=
      (hF.mem_treeVerts_iff_reflTransGen hq'.1).mpr (ReflTransGen.head hab hbq)
    have hb_q : b ∈ treeVerts F q := (hF.mem_treeVerts_iff_reflTransGen hq'.1).mpr hbq
    exact ReflTransGen.head ((hadj a (Set.disjoint_left.mp hdisj ha_q) b).mpr hab) (ih hb_q)

private lemma absorbingRoot_decomp_of_exitArc [Fintype α] {V F R : Digraph α} {y w u x : α}
    (h : IsDescendantVia V F R y) (hwu : R.Adj w u) (hwY : w ∈ treeVerts F y)
    (hu_notY : u ∉ treeVerts F y) (hxF : x ∈ inRootSet F) (huX : u ∈ treeVerts F x) :
    x ∈ inRoots R ∧ x ≠ y ∧ treeVerts R x = treeVerts F x ∪ treeVerts F y ∧
      ∀ q ∈ inRoots R, q ≠ x → treeVerts R q = treeVerts F q := by
  obtain ⟨k, hF_span, hR_span, _, hroots, -⟩ := mem_pseudoDescendants_iff.mp h.1
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  have hR_in : IsInForest R := (mem_spanningForests_iff.mp hR_span).2.1
  have hxy : x ≠ y := fun heq ↦ hu_notY (heq ▸ huX)
  have hxR_set : x ∈ inRootSet R := hroots ▸ ⟨hxF, hxy⟩
  have hxR : x ∈ inRoots R := mem_inRoots_iff.mpr (mem_inRootSet_iff.mp hxR_set)
  have hw_root := isInTreeRootedAt_of_exitArc_of_isDescendantVia h hwu hwY hu_notY
  have hsub_other : ∀ q ∈ inRootSet R, treeVerts F q ⊆ treeVerts R q := fun q hq z hz ↦
    (hR_in.mem_treeVerts_iff_reflTransGen hq).mpr
      (reflTransGen_adj_of_mem_treeVerts_pseudoDescendants h.1 hq hz)
  have hY_sub_Rx : treeVerts F y ⊆ treeVerts R x := by
    intro z hz
    have hzw : ReflTransGen R.Adj z w := by
      have hlift : ∀ (a b : treeVerts F y),
          ReflTransGen (R.induce (treeVerts F y)).Adj a b → ReflTransGen R.Adj a.1 b.1 := by
        intro a b hab; induction hab with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (Digraph.induce_adj.mp hstep)
      exact hlift ⟨z, hz⟩ ⟨w, hwY⟩ (hw_root.2 ⟨z, hz⟩)
    have hux := reflTransGen_adj_of_mem_treeVerts_pseudoDescendants h.1 hxR_set huX
    exact (hR_in.mem_treeVerts_iff_reflTransGen hxR_set).mpr
      (hzw.trans (ReflTransGen.head hwu hux))
  have hRx_eq : treeVerts R x = treeVerts F x ∪ treeVerts F y := by
    refine Set.Subset.antisymm (fun z hzRx ↦ ?_) (Set.union_subset (hsub_other x hxR_set) hY_sub_Rx)
    obtain ⟨r, ⟨hrF, hzr⟩, -⟩ := hF.existsUnique_root_reflTransGen z
    have hzr_tree : z ∈ treeVerts F r := (hF.mem_treeVerts_iff_reflTransGen hrF).mpr hzr
    by_cases hry : r = y
    · exact .inr (hry ▸ hzr_tree)
    · by_cases hrx : r = x
      · exact .inl (hrx ▸ hzr_tree)
      · have hrR : r ∈ inRootSet R := hroots ▸ ⟨hrF, hry⟩
        exact (Set.disjoint_left.mp (hR_in.treeVerts_disjoint_of_ne hxR_set hrR (Ne.symm hrx))
          hzRx (hsub_other r hrR hzr_tree)).elim
  refine ⟨hxR, hxy, hRx_eq, fun q hq hqx ↦ ?_⟩
  have hqR_set : q ∈ inRootSet R := mem_inRoots_iff.mp hq
  refine Set.Subset.antisymm (fun z hzRq ↦ ?_) (hsub_other q hqR_set)
  obtain ⟨r, ⟨hrF, hzr⟩, -⟩ := hF.existsUnique_root_reflTransGen z
  have hzr_tree : z ∈ treeVerts F r := (hF.mem_treeVerts_iff_reflTransGen hrF).mpr hzr
  by_cases hry : r = y
  · exact (Set.disjoint_left.mp (hR_in.treeVerts_disjoint_of_ne hqR_set hxR_set hqx)
      hzRq (hY_sub_Rx (hry ▸ hzr_tree))).elim
  · have hrR : r ∈ inRootSet R := hroots ▸ ⟨hrF, hry⟩
    by_cases hrq : r = q
    · exact hrq ▸ hzr_tree
    · exact (Set.disjoint_left.mp (hR_in.treeVerts_disjoint_of_ne hqR_set hrR (Ne.symm hrq))
        hzRq (hsub_other r hrR hzr_tree)).elim

/-- If `IsDescendantVia V F R y`, there is a unique absorbing root `x ∈ inRoots R` whose component
vertex set in `R` equals `treeVerts F x ∪ treeVerts F y`. -/
theorem existsUnique_absorbingRoot_of_isDescendantVia [Fintype α] {V F R : Digraph α} {y : α}
    (h : IsDescendantVia V F R y) :
    ∃! x : α, x ∈ inRoots R ∧ treeVerts R x = treeVerts F x ∪ treeVerts F y := by
  obtain ⟨⟨w, u⟩, ⟨hwu, hwY, hu_notY⟩, -⟩ := existsUnique_exitArc_of_isDescendantVia h
  obtain ⟨_, hF_span, hR_span, -⟩ := mem_pseudoDescendants_iff.mp h.1
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  have hR_in : IsInForest R := (mem_spanningForests_iff.mp hR_span).2.1
  obtain ⟨x, ⟨hxF, hux⟩, -⟩ := hF.existsUnique_root_reflTransGen u
  have huX : u ∈ treeVerts F x := (hF.mem_treeVerts_iff_reflTransGen hxF).mpr hux
  obtain ⟨hxR, _, hRx_eq, -⟩ := absorbingRoot_decomp_of_exitArc h hwu hwY hu_notY hxF huX
  refine ⟨x, ⟨hxR, hRx_eq⟩, fun x' ⟨hx'R, hx'_eq⟩ ↦ ?_⟩
  by_contra hne
  have hyRx : y ∈ treeVerts R x := hRx_eq ▸ Set.mem_union_right _ (self_mem_treeVerts F y)
  have hyRx' : y ∈ treeVerts R x' := hx'_eq ▸ Set.mem_union_right _ (self_mem_treeVerts F y)
  exact Set.disjoint_left.mp
    (hR_in.treeVerts_disjoint_of_ne (mem_inRoots_iff.mp hx'R) (mem_inRoots_iff.mp hxR) hne)
    hyRx' hyRx

/-- Every root `x ∈ inRoots G` of `G ∈ pseudoDescendants V F y` satisfies `x ∈ inRoots F` and
`x ≠ y`. -/
theorem mem_inRoots_and_ne_of_mem_pseudoDescendants [Fintype α] {V F G : Digraph α} {y x : α}
    (hG : G ∈ pseudoDescendants V F y) (hx : x ∈ inRoots G) :
    x ∈ inRoots F ∧ x ≠ y := by
  obtain ⟨_, _, _, _, hroots, -⟩ := mem_pseudoDescendants_iff.mp hG
  have hx_set : x ∈ inRootSet F \ {y} := hroots ▸ mem_inRoots_iff.mp hx
  exact ⟨mem_inRoots_iff.mpr (mem_inRootSet_iff.mp hx_set.1), hx_set.2⟩

/-- For the absorbing root `x` (`x ∈ inRoots R` and `treeVerts R x = treeVerts F x ∪ treeVerts F y`)
of `R` (`IsDescendantVia V F R y`), `x ∈ inRoots F \ {y}` and the head `u` of the exit arc `(w, u)`
from `treeVerts F y` lies in `treeVerts F x`. -/
theorem exitArc_mem_treeVerts_absorbingRoot [Fintype α] {V F R : Digraph α} {y x w u : α}
    (h : IsDescendantVia V F R y) (hx : x ∈ inRoots R)
    (htree : treeVerts R x = treeVerts F x ∪ treeVerts F y)
    (hwu : R.Adj w u) (hwY : w ∈ treeVerts F y) (hu_notY : u ∉ treeVerts F y) :
    x ∈ inRoots F ∧ x ≠ y ∧ u ∈ treeVerts F x := by
  obtain ⟨hxF, hxy⟩ := mem_inRoots_and_ne_of_mem_pseudoDescendants h.1 hx
  obtain ⟨_, hF_span, -⟩ := mem_pseudoDescendants_iff.mp h.1
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  obtain ⟨x₀, ⟨hx₀F, hux₀⟩, -⟩ := hF.existsUnique_root_reflTransGen u
  have huX₀ : u ∈ treeVerts F x₀ := (hF.mem_treeVerts_iff_reflTransGen hx₀F).mpr hux₀
  obtain ⟨hx₀R, _, hRx₀_eq, -⟩ := absorbingRoot_decomp_of_exitArc h hwu hwY hu_notY hx₀F huX₀
  obtain ⟨_, _, huniq⟩ := existsUnique_absorbingRoot_of_isDescendantVia h
  have hxx₀ : x = x₀ := (huniq x ⟨hx, htree⟩).trans (huniq x₀ ⟨hx₀R, hRx₀_eq⟩).symm
  exact ⟨hxF, hxy, hxx₀ ▸ huX₀⟩

/-- Every non-absorbing root `q ∈ inRoots R` (`q ≠ x`) of a descendant `R`
(`IsDescendantVia V F R y`) preserves `treeVerts R q = treeVerts F q` and all outgoing arcs on
`treeVerts R q`. -/
theorem treeVerts_and_adj_eq_of_ne_absorbingRoot [Fintype α] {V F R : Digraph α} {y x q : α}
    (h : IsDescendantVia V F R y) (hx : x ∈ inRoots R)
    (htree : treeVerts R x = treeVerts F x ∪ treeVerts F y)
    (hq : q ∈ inRoots R) (hqx : q ≠ x) :
    treeVerts R q = treeVerts F q ∧
      ∀ z ∈ treeVerts R q, ∀ p : α, R.Adj z p ↔ F.Adj z p := by
  obtain ⟨⟨w, u⟩, ⟨hwu, hwY, hu_notY⟩, -⟩ := existsUnique_exitArc_of_isDescendantVia h
  obtain ⟨hxF, _, huX⟩ := exitArc_mem_treeVerts_absorbingRoot h hx htree hwu hwY hu_notY
  obtain ⟨_, _, _, hother⟩ :=
    absorbingRoot_decomp_of_exitArc h hwu hwY hu_notY (mem_inRoots_iff.mp hxF) huX
  have hq_eq : treeVerts R q = treeVerts F q := hother q hq hqx
  obtain ⟨_, hF_span, _, hy, -⟩ := mem_pseudoDescendants_iff.mp h.1
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  obtain ⟨hqF, hqy⟩ := mem_inRoots_and_ne_of_mem_pseudoDescendants h.1 hq
  have hdisj : Disjoint (treeVerts F q) (treeVerts F y) :=
    hF.treeVerts_disjoint_of_ne (mem_inRoots_iff.mp hqF) (mem_inRoots_iff.mp hy) hqy
  have hadj := adj_eq_of_mem_pseudoDescendants h.1
  exact ⟨hq_eq, fun z hz p ↦ hadj z (Set.disjoint_left.mp hdisj (hq_eq ▸ hz)) p⟩

/-- On the original vertex set `treeVerts F x` of any remaining root `x ∈ inRoots R`, the induced
subdigraph of `R` coincides with `treeAt F x`. -/
theorem induce_treeVerts_absorbingRoot_eq_treeAt [Fintype α] {V F R : Digraph α} {y x : α}
    (h : IsDescendantVia V F R y) (hx : x ∈ inRoots R) :
    R.induce (treeVerts F x) = treeAt F x :=
  (mem_pseudoDescendants_iff.mp h.1).choose_spec.2.2.2.2 x (mem_inRoots_iff.mp hx)

/-- Additive subset-weight identity on `treeVerts F x ∪ treeVerts F y` for a descendant `R` of `F`
via `y` and any remaining root `x ∈ inRoots R`. -/
theorem subsetWeight_absorbing_of_isDescendantVia [Fintype α] {V F R : Digraph α}
    (v : α → α → ℝ) {y x : α} (h : IsDescendantVia V F R y) (hx : x ∈ inRoots R) :
    subsetWeight v R (treeVerts F x ∪ treeVerts F y) =
      subsetWeight v F (treeVerts F x) + subsetWeight v R (treeVerts F y) := by
  obtain ⟨_, hF_span, _, hy, -⟩ := mem_pseudoDescendants_iff.mp h.1
  have hF : IsInForest F := (mem_spanningForests_iff.mp hF_span).2.1
  obtain ⟨hxF, hxy⟩ := mem_inRoots_and_ne_of_mem_pseudoDescendants h.1 hx
  have hdisj : Disjoint (treeVerts F x) (treeVerts F y) :=
    hF.treeVerts_disjoint_of_ne (mem_inRoots_iff.mp hxF) (mem_inRoots_iff.mp hy) hxy
  have hadj := adj_eq_of_mem_pseudoDescendants h.1
  rw [subsetWeight_union_of_disjoint v R hdisj,
    subsetWeight_congr v fun z hz p ↦ hadj z (Set.disjoint_left.mp hdisj hz) p]

/-- Subset weight of the absorbing component `treeVerts R x = treeVerts F x ∪ treeVerts F y` in a
descendant `R` (`IsDescendantVia V F R y`). -/
theorem subsetWeight_treeVerts_absorbing_of_isDescendantVia [Fintype α] {V F R : Digraph α}
    (v : α → α → ℝ) {y x : α} (h : IsDescendantVia V F R y) (hx : x ∈ inRoots R)
    (htree : treeVerts R x = treeVerts F x ∪ treeVerts F y) :
    subsetWeight v R (treeVerts R x) =
      subsetWeight v F (treeVerts F x) + subsetWeight v R (treeVerts F y) := by
  rw [htree]; exact subsetWeight_absorbing_of_isDescendantVia v h hx

end PseudoRelatedAndRelatedForests

section PropertyFourAndSurgicalHelper
variable {α : Type*}

private lemma isInTree_of_inRootSet_eq_singleton {β : Type*} [Finite β] {T : Digraph β}
    (hT : IsInForest T) {q : β} (hroot : inRootSet T = {q}) : IsInTree T := by
  refine IsInTreeRootedAt.isInTree (q := q) (isInTreeRootedAt_iff.mpr ⟨hT, fun u ↦ ?_⟩)
  obtain ⟨r, ⟨hr, hur⟩, -⟩ := hT.existsUnique_root_reflTransGen u
  rw [hroot, Set.mem_singleton_iff] at hr
  exact hr ▸ hur

/-- Shared surgical exchange step for minimal descendants and minimal ancestors when `D` contains
the `F`-root `y`, has no `G`-roots, has empty incoming `G`-boundary, and has a single outgoing
`G`-arc `(w, u)` entering `treeVerts G xG \ treeVerts F y`. -/
private lemma minDescendant_of_surgical_subset [Fintype α] {V F G : Digraph α} {v : α → α → ℝ}
    {k : ℕ} {y xG w u : α} {D : Set α}
    (hF : F ∈ minSpanningForests V v (k + 1)) (hG : G ∈ minSpanningForests V v k)
    (hy : y ∈ inRoots F) (hyD : y ∈ D) (hwD : w ∈ D)
    (hD_sub : D ⊆ treeVerts F y ∩ treeVerts G xG) (hG_disj : Disjoint (inRootSet G) D)
    (hin : G.reverse.extBoundary D = ∅) (hwu : G.Adj w u)
    (hu_mem : u ∈ treeVerts G xG \ treeVerts F y)
    (hstepD : ∀ z ∈ D, z ≠ w → ∃ c ∈ D, G.Adj z c) :
    arcReplace F G D ∈ minSpanningForests V v k ∧
      arcReplace G F D ∈ minSpanningForests V v (k + 1) ∧
      IsDescendantVia V F (arcReplace F G D) y := by
  have hF_span : F ∈ spanningForests V (k + 1) := (mem_minSpanningForests_iff.mp hF).1
  have hG_span : G ∈ spanningForests V k := (mem_minSpanningForests_iff.mp hG).1
  obtain ⟨hFV, hF_in, hF_card⟩ := mem_spanningForests_iff.mp hF_span
  obtain ⟨hGV, hG_in, hG_card⟩ := mem_spanningForests_iff.mp hG_span
  have hy_set : y ∈ inRootSet F := mem_inRoots_iff.mp hy
  have hDY : D ⊆ treeVerts F y := fun z hz ↦ (hD_sub hz).1
  have hout : G.extBoundary D ⊆ treeVerts G xG \ treeVerts F y := by
    intro p hp
    obtain ⟨⟨z, hzD, hGzp⟩, hp_notD⟩ := Digraph.mem_extBoundary_iff.mp hp
    by_cases hzw : z = w
    · subst hzw; exact hG_in.eq_of_adj_left hGzp hwu ▸ hu_mem
    · obtain ⟨c, hcD, hGzc⟩ := hstepD z hzD hzw
      exact (hp_notD (hG_in.eq_of_adj_left hGzp hGzc ▸ hcD)).elim
  obtain ⟨hR_in, hA_in⟩ := isInForest_arcReplace_of_treeVerts hF_in hG_in hD_sub hin hout
  have hF_inter_D : inRootSet F ∩ D = {y} := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hrF, hrD⟩ ↦ ?_, by rintro rfl; exact ⟨hy_set, hyD⟩⟩
    have hr_mem : r ∈ inRootSet F ∩ treeVerts F y := ⟨hrF, hDY hrD⟩
    rwa [hF_in.inRootSet_inter_treeVerts hy_set, Set.mem_singleton_iff] at hr_mem
  have hF_sdiff_D : inRootSet F \ D = inRootSet F \ {y} := by
    ext r; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hrF, hrD⟩ ↦ ⟨hrF, fun hry ↦ hrD (hry ▸ hyD)⟩, fun ⟨hrF, hry⟩ ↦ ⟨hrF, fun hrD ↦ ?_⟩⟩
    have hr_mem : r ∈ inRootSet F ∩ D := ⟨hrF, hrD⟩
    rw [hF_inter_D, Set.mem_singleton_iff] at hr_mem
    exact hry hr_mem
  have hR_roots : inRootSet (arcReplace F G D) = inRootSet F \ {y} := by
    rw [inRootSet_arcReplace, Set.disjoint_iff_inter_eq_empty.mp hG_disj, hF_sdiff_D,
      Set.empty_union]
  have hA_roots : inRootSet (arcReplace G F D) = insert y (inRootSet G) := by
    rw [inRootSet_arcReplace, hF_inter_D, hG_disj.sdiff_eq_left, Set.singleton_union]
  have hy_notG : y ∉ inRootSet G := fun hyG ↦ Set.disjoint_left.mp hG_disj hyG hyD
  have hR_span : arcReplace F G D ∈ spanningForests V k := by
    refine mem_spanningForests_iff.mpr ⟨arcReplace_le hFV hGV, hR_in, ?_⟩
    rw [card_inRoots_eq_ncard_inRootSet, hR_roots, Set.ncard_sdiff_singleton_of_mem hy_set,
      ← card_inRoots_eq_ncard_inRootSet, hF_card]
    omega
  have hA_span : arcReplace G F D ∈ spanningForests V (k + 1) := by
    refine mem_spanningForests_iff.mpr ⟨arcReplace_le hGV hFV, hA_in, ?_⟩
    rw [card_inRoots_eq_ncard_inRootSet, hA_roots,
      Set.ncard_insert_of_notMem hy_notG (Set.toFinite _),
      ← card_inRoots_eq_ncard_inRootSet, hG_card]
  obtain ⟨hR_min, hA_min⟩ := mem_minSpanningForests_arcReplace hF hG hR_span hA_span
  have hR_pseudo : arcReplace F G D ∈ pseudoDescendants V F y := by
    refine mem_pseudoDescendants_iff.mpr ⟨k, hF_span, hR_span, hy, hR_roots, fun q hq ↦ ?_⟩
    rw [hR_roots] at hq
    have hdisj_qD : Disjoint (treeVerts F q) D :=
      Set.disjoint_of_subset_right hDY (hF_in.treeVerts_disjoint_of_ne hq.1 hy_set hq.2)
    rw [induce_arcReplace_of_disjoint F G hdisj_qD, ← treeAt_def]
  have hR_ind_roots :
      inRootSet ((arcReplace F G D).induce (treeVerts F y)) = {⟨w, hDY hwD⟩} := by
    ext ⟨z, hzY⟩
    simp only [mem_inRootSet_iff, Digraph.isSink_iff, Digraph.induce_adj, Set.mem_singleton_iff,
      Subtype.mk.injEq]
    refine ⟨fun hsink ↦ ?_, fun hzw ⟨c, hcY⟩ hwc ↦ ?_⟩
    · by_contra hzw
      by_cases hzD : z ∈ D
      · obtain ⟨c, hcD, hGzc⟩ := hstepD z hzD hzw
        exact hsink ⟨c, hDY hcD⟩ ((arcReplace_adj_of_mem hzD c).mpr hGzc)
      · have hz_not_Froot : z ∉ inRootSet F := fun hzF ↦ by
          have hmem : z ∈ inRootSet F ∩ treeVerts F y := ⟨hzF, hzY⟩
          rw [hF_in.inRootSet_inter_treeVerts hy_set, Set.mem_singleton_iff] at hmem
          exact hzD (hmem ▸ hyD)
        rw [mem_inRootSet_iff, Digraph.isSink_iff] at hz_not_Froot; push Not at hz_not_Froot
        obtain ⟨c, hFzc⟩ := hz_not_Froot
        have hcY : c ∈ treeVerts F y := by
          by_contra hc_notY; exact not_adj_of_mem_treeVerts_of_notMem hzY hc_notY hFzc
        exact hsink ⟨c, hcY⟩ ((arcReplace_adj_of_notMem hzD c).mpr hFzc)
    · subst hzw
      exact hu_mem.2 (hG_in.eq_of_adj_left ((arcReplace_adj_of_mem hwD c).mp hwc) hwu ▸ hcY)
  have hR_tree : IsInTree ((arcReplace F G D).induce (treeVerts F y)) :=
    isInTree_of_inRootSet_eq_singleton (hR_in.induce (treeVerts F y)) hR_ind_roots
  exact ⟨hR_min, hA_min, isDescendantVia_iff.mpr ⟨hR_pseudo, hR_tree⟩⟩

private noncomputable def disagreeFinset [Fintype α] (F G : Digraph α) : Finset α := by
  classical exact Finset.univ.filter fun u : α ↦ ¬ ∀ p : α, F.Adj u p ↔ G.Adj u p

private lemma mem_disagreeFinset_iff [Fintype α] {F G : Digraph α} {u : α} :
    u ∈ disagreeFinset F G ↔ ¬ ∀ p : α, F.Adj u p ↔ G.Adj u p := by
  classical simp [disagreeFinset]

private noncomputable def disagreeCount [Fintype α] (F G : Digraph α) : ℕ :=
  (disagreeFinset F G).card

/-- If `F ∈ spanningForests V (k + 1)` and `G ∈ spanningForests V k`, some root `q ∈ inRoots F` has
`Disjoint (inRootSet G) (treeVerts F q)`. -/
private lemma exists_inRoots_disjoint_inRootSet [Fintype α] {V F G : Digraph α} {k : ℕ}
    (hF : F ∈ spanningForests V (k + 1)) (hG : G ∈ spanningForests V k) :
    ∃ q ∈ inRoots F, Disjoint (inRootSet G) (treeVerts F q) := by
  classical
  obtain ⟨_, hF_in, hF_card⟩ := mem_spanningForests_iff.mp hF
  obtain ⟨_, _, hG_card⟩ := mem_spanningForests_iff.mp hG
  by_contra h_all; push Not at h_all
  have hpos : ∀ q ∈ inRoots F, 1 ≤ (inRoots G ∩ treeFinset F q).card := fun q hq ↦ by
    obtain ⟨r, hrG, hrY⟩ := Set.not_disjoint_iff.mp (h_all q hq)
    exact Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr
      ⟨mem_inRoots_iff.mpr (mem_inRootSet_iff.mp hrG),
        mem_treeFinset_iff.mpr (mem_treeVerts_iff.mp hrY)⟩⟩
  have hsub : (inRoots F).biUnion (fun q ↦ inRoots G ∩ treeFinset F q) ⊆ inRoots G := by
    intro r hr; obtain ⟨_, _, hr_inter⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_inter.mp hr_inter).1
  have hdisj : (inRoots F : Set α).PairwiseDisjoint (fun q ↦ inRoots G ∩ treeFinset F q) :=
    fun q₁ hq₁ q₂ hq₂ hne ↦ Disjoint.mono inf_le_right inf_le_right
      (hF_in.treeFinset_disjoint_of_ne hq₁ hq₂ hne)
  have hle : k + 1 ≤ k := by
    calc
      k + 1 = ∑ _q ∈ inRoots F, 1 := by simp [hF_card]
      _ ≤ ∑ q ∈ inRoots F, (inRoots G ∩ treeFinset F q).card := Finset.sum_le_sum hpos
      _ = ((inRoots F).biUnion (fun q ↦ inRoots G ∩ treeFinset F q)).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ (inRoots G).card := Finset.card_le_card hsub
      _ = k := hG_card
  omega

/-- Minimal predecessor-closed surgical set between `F ∈ minSpanningForests V v (k + 1)` and
`G ∈ minSpanningForests V v k`. -/
private lemma exists_surgical_subset_between_minForests [Fintype α] {V F G : Digraph α}
    {v : α → α → ℝ} {k : ℕ} (hF : F ∈ minSpanningForests V v (k + 1))
    (hG : G ∈ minSpanningForests V v k) :
    (∃ D : Set α,
      arcReplace F G D ∈ minSpanningForests V v (k + 1) ∧
      arcReplace G F D ∈ minSpanningForests V v k ∧
      disagreeCount (arcReplace F G D) G < disagreeCount F G ∧
      disagreeCount F (arcReplace G F D) < disagreeCount F G) ∨
    (∃ (y : α) (D : Set α),
      y ∈ inRoots F ∧
      arcReplace F G D ∈ minSpanningForests V v k ∧
      arcReplace G F D ∈ minSpanningForests V v (k + 1) ∧
      IsDescendantVia V F (arcReplace F G D) y ∧
      disagreeFinset (arcReplace G F D) G ⊆ disagreeFinset F G ∧
      (∀ z ∉ D, z ∉ disagreeFinset (arcReplace G F D) G)) := by
  classical
  have hF_span : F ∈ spanningForests V (k + 1) := (mem_minSpanningForests_iff.mp hF).1
  have hG_span : G ∈ spanningForests V k := (mem_minSpanningForests_iff.mp hG).1
  obtain ⟨hFV, hF_in, hF_card⟩ := mem_spanningForests_iff.mp hF_span
  obtain ⟨hGV, hG_in, hG_card⟩ := mem_spanningForests_iff.mp hG_span
  let B : Set α := {w | ∃ u : α, G.Adj w u ∧ F.toWCC w ≠ F.toWCC u}
  have hB_nonempty : B.Nonempty := by
    obtain ⟨y₀, _, hdisj₀⟩ := exists_inRoots_disjoint_inRootSet hF_span hG_span
    obtain ⟨rG, ⟨hrG, hy₀rG⟩, -⟩ := hG_in.existsUnique_root_reflTransGen y₀
    have hrG_notY₀ : rG ∉ treeVerts F y₀ := Set.disjoint_left.mp hdisj₀ hrG
    have hwalk : ∀ {a b : α}, ReflTransGen G.Adj a b → a ∈ treeVerts F y₀ →
        b ∉ treeVerts F y₀ → B.Nonempty := by
      intro a b hab; induction hab using ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact (hb ha).elim
      | @head x z hxz _ ih =>
        intro hx hb
        by_cases hz : z ∈ treeVerts F y₀
        · exact ih hz hb
        · refine ⟨x, z, hxz, fun heq ↦ hz ?_⟩
          rw [mem_treeVerts_iff] at hx ⊢; exact heq.symm.trans hx
    exact hwalk hy₀rG (self_mem_treeVerts F y₀) hrG_notY₀
  let predFinset : α → Finset α := fun x ↦ Finset.univ.filter fun z ↦ ReflTransGen G.Adj z x
  have hB_fin : B.Finite := Set.toFinite B
  obtain ⟨w, hw_mem_fin, hw_min⟩ :=
    Finset.exists_min_image hB_fin.toFinset (fun x ↦ (predFinset x).card)
      (hB_fin.toFinset_nonempty.mpr hB_nonempty)
  have hwB : w ∈ B := hB_fin.mem_toFinset.mp hw_mem_fin
  have hw_minimal : ∀ z : α, TransGen G.Adj z w → z ∉ B := by
    intro z hzw hzB
    have hsub : predFinset z ⊂ predFinset w := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
      · simp only [predFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.trans hzw.to_reflTransGen
      · have hw_in : w ∈ predFinset w := Finset.mem_filter.mpr ⟨Finset.mem_univ w, .refl⟩
        rw [← heq] at hw_in
        have hwz_rt : ReflTransGen G.Adj w z := (Finset.mem_filter.mp hw_in).2
        rcases reflTransGen_iff_eq_or_transGen.mp hwz_rt with hweq | hwz
        · exact hG_in.isAcyclic z (hweq ▸ hzw)
        · exact hG_in.isAcyclic w (hwz.trans hzw)
    have hlt : (predFinset z).card < (predFinset w).card := Finset.card_lt_card hsub
    have hle := hw_min z (hB_fin.mem_toFinset.mpr hzB)
    omega
  obtain ⟨u, hwu, hwu_wcc⟩ := hwB
  obtain ⟨y, ⟨hy_set, hwy⟩, -⟩ := hF_in.existsUnique_root_reflTransGen w
  have hy : y ∈ inRoots F := mem_inRoots_iff.mpr (mem_inRootSet_iff.mp hy_set)
  have hwY : w ∈ treeVerts F y := (hF_in.mem_treeVerts_iff_reflTransGen hy_set).mpr hwy
  have hu_notY : u ∉ treeVerts F y := fun huY ↦ hwu_wcc <| by
    rw [mem_treeVerts_iff] at hwY huY; exact hwY.trans huY.symm
  obtain ⟨xG, ⟨hxG_set, hwxG⟩, -⟩ := hG_in.existsUnique_root_reflTransGen w
  have hw_xG : w ∈ treeVerts G xG := (hG_in.mem_treeVerts_iff_reflTransGen hxG_set).mpr hwxG
  have hu_xG : u ∈ treeVerts G xG := by
    rw [mem_treeVerts_iff] at hw_xG ⊢; exact (Digraph.toWCC_eq_of_adj hwu).symm.trans hw_xG
  let D : Set α := {z | ReflTransGen G.Adj z w}
  have hwD : w ∈ D := .refl
  have hD_sub : D ⊆ treeVerts F y ∩ treeVerts G xG := by
    intro z hzD
    have hz_wccF : F.toWCC z = F.toWCC w := by
      induction hzD using ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab hbw ih =>
        have ha_notB : a ∉ B := hw_minimal a (TransGen.head' hab hbw)
        have hab_eq : F.toWCC a = F.toWCC b := by
          by_contra hne; exact ha_notB ⟨b, hab, hne⟩
        exact hab_eq.trans ih
    have hz_xG : z ∈ treeVerts G xG := by
      rw [mem_treeVerts_iff] at hw_xG ⊢
      exact (Digraph.toWCC_eq_of_reflTransGen hzD).trans hw_xG
    refine ⟨?_, hz_xG⟩
    rw [mem_treeVerts_iff] at hwY ⊢; exact hz_wccF.trans hwY
  have hin : G.reverse.extBoundary D = ∅ := by
    ext a; simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff, Digraph.reverse_adj,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨b, hbD, hab⟩ haNotD; exact haNotD (ReflTransGen.head hab hbD)
  have hstepD : ∀ z ∈ D, z ≠ w → ∃ c ∈ D, G.Adj z c := by
    intro z hzD hzw
    cases hzD using ReflTransGen.head_induction_on with
    | refl => exact (hzw rfl).elim
    | head hzc hcw => exact ⟨_, hcw, hzc⟩
  have hG_disj : Disjoint (inRootSet G) D :=
    Set.disjoint_left.mpr fun r hrG hrD ↦
      let hrw : r = w := ((mem_inRootSet_iff.mp hrG).eq_of_reflTransGen hrD).symm
      mem_inRootSet_iff.mp hrG u (hrw ▸ hwu)
  have hw_disagree : w ∈ disagreeFinset F G := mem_disagreeFinset_iff.mpr fun hall ↦
    not_adj_of_mem_treeVerts_of_notMem hwY hu_notY ((hall u).mpr hwu)
  by_cases hyD : y ∈ D
  · right
    obtain ⟨hR_min, hA_min, hR_desc⟩ :=
      minDescendant_of_surgical_subset hF hG hy hyD hwD hD_sub hG_disj hin hwu ⟨hu_xG, hu_notY⟩
        hstepD
    refine ⟨y, D, hy, hR_min, hA_min, hR_desc, fun z hz ↦ ?_, fun z hzNotD hz ↦ ?_⟩
    · rw [mem_disagreeFinset_iff] at hz ⊢
      by_cases hzD : z ∈ D
      · exact fun hall ↦ hz fun p ↦ (arcReplace_adj_of_mem hzD p).trans (hall p)
      · exact (hz fun p ↦ arcReplace_adj_of_notMem hzD p).elim
    · exact (mem_disagreeFinset_iff.mp hz) fun p ↦ arcReplace_adj_of_notMem hzNotD p
  · left
    have hout : G.extBoundary D ⊆ treeVerts G xG \ treeVerts F y := by
      intro p hp
      obtain ⟨⟨z, hzD, hGzp⟩, hp_notD⟩ := Digraph.mem_extBoundary_iff.mp hp
      by_cases hzw : z = w
      · subst hzw; exact hG_in.eq_of_adj_left hGzp hwu ▸ ⟨hu_xG, hu_notY⟩
      · obtain ⟨c, hcD, hGzc⟩ := hstepD z hzD hzw
        exact (hp_notD (hG_in.eq_of_adj_left hGzp hGzc ▸ hcD)).elim
    obtain ⟨hFG_in, hGF_in⟩ := isInForest_arcReplace_of_treeVerts hF_in hG_in hD_sub hin hout
    have hF_disj : Disjoint (inRootSet F) D := Set.disjoint_left.mpr fun r hrF hrD ↦ hyD <| by
      have hr_mem : r ∈ inRootSet F ∩ treeVerts F y := ⟨hrF, (hD_sub hrD).1⟩
      rw [hF_in.inRootSet_inter_treeVerts hy_set, Set.mem_singleton_iff] at hr_mem
      exact hr_mem ▸ hrD
    have hFG_roots : inRootSet (arcReplace F G D) = inRootSet F := by
      rw [inRootSet_arcReplace, Set.disjoint_iff_inter_eq_empty.mp hG_disj,
        hF_disj.sdiff_eq_left, Set.empty_union]
    have hGF_roots : inRootSet (arcReplace G F D) = inRootSet G := by
      rw [inRootSet_arcReplace, Set.disjoint_iff_inter_eq_empty.mp hF_disj,
        hG_disj.sdiff_eq_left, Set.empty_union]
    have hFG_span : arcReplace F G D ∈ spanningForests V (k + 1) := by
      refine mem_spanningForests_iff.mpr ⟨arcReplace_le hFV hGV, hFG_in, ?_⟩
      rw [card_inRoots_eq_ncard_inRootSet, hFG_roots, ← card_inRoots_eq_ncard_inRootSet, hF_card]
    have hGF_span : arcReplace G F D ∈ spanningForests V k := by
      refine mem_spanningForests_iff.mpr ⟨arcReplace_le hGV hFV, hGF_in, ?_⟩
      rw [card_inRoots_eq_ncard_inRootSet, hGF_roots, ← card_inRoots_eq_ncard_inRootSet, hG_card]
    have hFle := (mem_minSpanningForests_iff_forall_le.mp hF).2 _ hFG_span
    have hGle := (mem_minSpanningForests_iff_forall_le.mp hG).2 _ hGF_span
    have hsum := digraphWeight_arcReplace_add_symm v F G D
    have hFG_wt : digraphWeight v (arcReplace F G D) = digraphWeight v F := by linarith
    have hGF_wt : digraphWeight v (arcReplace G F D) = digraphWeight v G := by linarith
    have hFG_min : arcReplace F G D ∈ minSpanningForests V v (k + 1) :=
      mem_minSpanningForests_iff.mpr ⟨hFG_span, hFG_wt ▸ (mem_minSpanningForests_iff.mp hF).2⟩
    have hGF_min : arcReplace G F D ∈ minSpanningForests V v k :=
      mem_minSpanningForests_iff.mpr ⟨hGF_span, hGF_wt ▸ (mem_minSpanningForests_iff.mp hG).2⟩
    have hlt_FG : disagreeCount (arcReplace F G D) G < disagreeCount F G := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
      · rw [mem_disagreeFinset_iff] at hz ⊢
        by_cases hzD : z ∈ D
        · exact (hz fun p ↦ arcReplace_adj_of_mem hzD p).elim
        · exact fun hall ↦ hz fun p ↦ (arcReplace_adj_of_notMem hzD p).trans (hall p)
      · exact (mem_disagreeFinset_iff.mp (heq ▸ hw_disagree))
          fun p ↦ arcReplace_adj_of_mem hwD p
    have hlt_GF : disagreeCount F (arcReplace G F D) < disagreeCount F G := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
      · rw [mem_disagreeFinset_iff] at hz ⊢
        by_cases hzD : z ∈ D
        · exact (hz fun p ↦ (arcReplace_adj_of_mem hzD p).symm).elim
        · exact fun hall ↦ hz fun p ↦ (hall p).trans (arcReplace_adj_of_notMem hzD p).symm
      · exact (mem_disagreeFinset_iff.mp (heq ▸ hw_disagree))
          fun p ↦ (arcReplace_adj_of_mem hwD p).symm
    exact ⟨D, hFG_min, hGF_min, hlt_FG, hlt_GF⟩

/-- Deleting the outgoing arc from one non-root vertex of `R ∈ spanningForests V j` when
`j < Fintype.card α` produces a spanning entering forest with `j + 1` roots. -/
private lemma nonempty_spanningForests_succ_of_lt_card [Fintype α] {V : Digraph α} {j : ℕ}
    (hj : j < Fintype.card α) (hne : (spanningForests V j).Nonempty) :
    (spanningForests V (j + 1)).Nonempty := by
  classical
  obtain ⟨R, hR⟩ := hne
  obtain ⟨hRV, hR_in, hR_card⟩ := mem_spanningForests_iff.mp hR
  have hex_nonroot : ∃ u₀ : α, u₀ ∉ inRoots R := by
    by_contra hall; push Not at hall
    rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hR_card; omega
  obtain ⟨u₀, hu₀⟩ := hex_nonroot
  have hu₀_set : u₀ ∉ inRootSet R := fun h ↦ hu₀ (mem_inRoots_iff.mpr (mem_inRootSet_iff.mp h))
  let F₀ := arcReplace R ⊥ {u₀}
  have hF₀_le_R : F₀ ≤ R := fun q p hqp ↦ by
    rcases (arcReplace_adj R ⊥ {u₀} q p).mp hqp with ⟨_, hbot⟩ | ⟨_, hRadj⟩
    · exact hbot.elim
    · exact hRadj
  have hF₀_roots : inRootSet F₀ = insert u₀ (inRootSet R) := by
    rw [inRootSet_arcReplace, inRootSet_bot, Set.univ_inter,
      (Set.disjoint_singleton_right.mpr hu₀_set).sdiff_eq_left, Set.singleton_union]
  refine ⟨F₀, mem_spanningForests_iff.mpr ⟨hF₀_le_R.trans hRV, hR_in.anti hF₀_le_R, ?_⟩⟩
  rw [card_inRoots_eq_ncard_inRootSet, hF₀_roots,
    Set.ncard_insert_of_notMem hu₀_set (Set.toFinite _),
    ← card_inRoots_eq_ncard_inRootSet, hR_card]

/-- Whenever `spanningForests V k` is nonempty, every minimal `(k + 1)`-tree spanning entering
forest `F ∈ minSpanningForests V v (k + 1)` has a minimal `k`-tree descendant
`R ∈ minSpanningForests V v k`. -/
theorem property_four_exists_minDescendant [Fintype α] {V F : Digraph α} {v : α → α → ℝ}
    {k : ℕ} (hne : (spanningForests V k).Nonempty)
    (hF : F ∈ minSpanningForests V v (k + 1)) :
    ∃ R ∈ minSpanningForests V v k, IsDescendant V F R := by
  have hmin_ne : (minSpanningForests V v k).Nonempty := nonempty_minSpanningForests_iff.mpr hne
  have hfin : (minSpanningForests V v k).Finite := finite_set_digraph _
  obtain ⟨G, hG_fin, hG_min_disagree⟩ :=
    Finset.exists_min_image hfin.toFinset (disagreeCount F) (hfin.toFinset_nonempty.mpr hmin_ne)
  rcases exists_surgical_subset_between_minForests hF (hfin.mem_toFinset.mp hG_fin) with
    ⟨D, _, hGF_min, _, hlt_GF⟩ | ⟨y, D, hy, hR_min, _, hR_desc, _, _⟩
  · have hle := hG_min_disagree (arcReplace G F D) (hfin.mem_toFinset.mpr hGF_min); omega
  · exact ⟨arcReplace F G D, hR_min, ⟨y, hy, hR_desc⟩⟩

/-- Whenever `k < Fintype.card α`, every minimal `k`-tree spanning entering forest
`R ∈ minSpanningForests V v k` has a minimal `(k + 1)`-tree ancestor
`F ∈ minSpanningForests V v (k + 1)`. -/
theorem property_four_exists_minAncestor [Fintype α] {V R : Digraph α} {v : α → α → ℝ}
    {k : ℕ} (hk : k < Fintype.card α)
    (hR : R ∈ minSpanningForests V v k) :
    ∃ F ∈ minSpanningForests V v (k + 1), IsDescendant V F R := by
  have hne_succ : (spanningForests V (k + 1)).Nonempty :=
    nonempty_spanningForests_succ_of_lt_card hk ⟨R, (mem_minSpanningForests_iff.mp hR).1⟩
  have hmin_ne : (minSpanningForests V v (k + 1)).Nonempty :=
    nonempty_minSpanningForests_iff.mpr hne_succ
  have hfin : (minSpanningForests V v (k + 1)).Finite := finite_set_digraph _
  obtain ⟨F, hF_fin, hF_min_disagree⟩ :=
    Finset.exists_min_image hfin.toFinset (fun F' ↦ disagreeCount F' R)
      (hfin.toFinset_nonempty.mpr hmin_ne)
  have hF : F ∈ minSpanningForests V v (k + 1) := hfin.mem_toFinset.mp hF_fin
  rcases exists_surgical_subset_between_minForests hF hR with
    ⟨D, hFG_min, _, hlt_FG, _⟩ |
    ⟨y, D, hy, _, hA_min, hR'_desc, hsub_disagree, houtside⟩
  · have hle := hF_min_disagree (arcReplace F R D) (hfin.mem_toFinset.mpr hFG_min); omega
  · have hle : disagreeCount F R ≤ disagreeCount (arcReplace R F D) R :=
      hF_min_disagree (arcReplace R F D) (hfin.mem_toFinset.mpr hA_min)
    have heq_disagree : disagreeFinset (arcReplace R F D) R = disagreeFinset F R :=
      Finset.eq_of_subset_of_card_le hsub_disagree hle
    have hR_eq : arcReplace F R D = R := by
      ext z p
      by_cases hzD : z ∈ D
      · exact arcReplace_adj_of_mem hzD p
      · rw [arcReplace_adj_of_notMem hzD p]
        have hz_not : z ∉ disagreeFinset F R := heq_disagree ▸ houtside z hzD
        rw [mem_disagreeFinset_iff] at hz_not; push Not at hz_not
        exact hz_not p
    rw [hR_eq] at hR'_desc
    exact ⟨F, hF, ⟨y, hy, hR'_desc⟩⟩

end PropertyFourAndSurgicalHelper

section InducedComponentAndTheoremOne
variable {α : Type*}

/-- The vertex set of the weakly connected component of `H.induce Y` containing `y` (empty when
`y ∉ Y`). -/
def inducedComponentOf (H : Digraph α) (Y : Set α) (y : α) : Set α :=
  ⋃ hy : y ∈ Y, Subtype.val '' ((H.induce Y).toWCC ⟨y, hy⟩).carrier
lemma inducedComponentOf_def (H : Digraph α) (Y : Set α) (y : α) :
    inducedComponentOf H Y y =
      ⋃ hy : y ∈ Y, Subtype.val '' ((H.induce Y).toWCC ⟨y, hy⟩).carrier := rfl

/-- Dependent `if`-expression characterization of `inducedComponentOf H Y y`. -/
theorem inducedComponentOf_eq_dite (H : Digraph α) (Y : Set α) (y : α) [Decidable (y ∈ Y)] :
    inducedComponentOf H Y y =
      if hy : y ∈ Y then Subtype.val '' ((H.induce Y).toWCC ⟨y, hy⟩).carrier else ∅ := by
  ext z; rw [inducedComponentOf_def]; split_ifs with hy <;> simp [hy]

/-- Membership characterization for `inducedComponentOf H Y y`. -/
@[simp, grind =] theorem mem_inducedComponentOf_iff {H : Digraph α} {Y : Set α} {y z : α} :
    z ∈ inducedComponentOf H Y y ↔
      ∃ (hy : y ∈ Y) (hz : z ∈ Y), (H.induce Y).toWCC ⟨z, hz⟩ = (H.induce Y).toWCC ⟨y, hy⟩ := by
  rw [inducedComponentOf_def]
  simp only [Set.mem_iUnion, Set.mem_image, Digraph.WCC.mem_carrier, Subtype.exists,
    exists_and_right, exists_eq_right]

/-- Whenever `y ∈ Y`, `y` belongs to `inducedComponentOf H Y y`. -/
theorem self_mem_inducedComponentOf {H : Digraph α} {Y : Set α} {y : α} (hy : y ∈ Y) :
    y ∈ inducedComponentOf H Y y :=
  mem_inducedComponentOf_iff.mpr ⟨hy, hy, rfl⟩

/-- `inducedComponentOf H Y y` is always a subset of `Y`. -/
theorem inducedComponentOf_subset (H : Digraph α) (Y : Set α) (y : α) :
    inducedComponentOf H Y y ⊆ Y :=
  fun _ hz ↦ (mem_inducedComponentOf_iff.mp hz).2.1

/-- `inducedComponentOf H Y y` depends on `H` only through `H.induce Y`. -/
theorem inducedComponentOf_congr {H₁ H₂ : Digraph α} {Y : Set α}
    (h : H₁.induce Y = H₂.induce Y) (y : α) :
    inducedComponentOf H₁ Y y = inducedComponentOf H₂ Y y := by
  rw [inducedComponentOf_def, inducedComponentOf_def, h]

/-- Every vertex of `inducedComponentOf H Y y` lies in the same weak component of `H` as `y`. -/
private lemma toWCC_eq_of_mem_inducedComponentOf {H : Digraph α} {Y : Set α} {y z : α}
    (hz : z ∈ inducedComponentOf H Y y) : H.toWCC z = H.toWCC y := by
  obtain ⟨hy, hzY, hwcc⟩ := mem_inducedComponentOf_iff.mp hz
  obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc
  have hwalk : ∀ {a b : Y}, (H.induce Y).toSimpleGraphInclusive.Walk a b →
      H.toSimpleGraphInclusive.Reachable a.1 b.1 := by
    intro a b w; induction w with
    | nil => exact .rfl
    | @cons x c d hadj _ ih =>
      have hadj' : H.toSimpleGraphInclusive.Adj x.1 c.1 :=
        ⟨fun heq ↦ hadj.1 (Subtype.ext heq),
          hadj.2.imp Digraph.induce_adj.mp Digraph.induce_adj.mp⟩
      exact hadj'.reachable.trans ih
  exact Digraph.toWCC_eq_iff_reachable.mpr (hwalk p)

/-- Structural exit-arc and internal-step properties of `D := inducedComponentOf H Y y` for any
finite rootless-on-`Y` forest `H ∈ forestsNoRootIn V Y` and `y ∈ Y`. -/
private lemma exitArc_data_of_forestsNoRootIn [Finite α] {V H : Digraph α} {Y : Set α} {y : α}
    (hH : H ∈ forestsNoRootIn V Y) (hy : y ∈ Y) :
    let D := inducedComponentOf H Y y
    (∃! e : α × α, H.Adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∉ Y) ∧
      ∀ w u : α, H.Adj w u → w ∈ D → u ∉ Y →
        (∀ z ∈ D, z ≠ w → ∃ c ∈ D, H.Adj z c) ∧
        H.extBoundary D = {u} := by
  intro D
  obtain ⟨_, hH_in, hdisj⟩ := mem_forestsNoRootIn_iff.mp hH
  have hU_in : IsInForest (H.induce Y) := hH_in.induce Y
  let Cy := (H.induce Y).toWCC ⟨y, hy⟩
  obtain ⟨w', ⟨hw'_Cy, hw'_root⟩, hw'_uniq⟩ := hU_in.existsUnique_root_in_wcc Cy
  have hw'D : w'.1 ∈ D := mem_inducedComponentOf_iff.mpr ⟨hy, w'.2, hw'_Cy⟩
  have hw'_not_sink : ¬ H.IsSink w'.1 := fun hsink ↦
    Set.disjoint_left.mp hdisj (mem_inRootSet_iff.mpr hsink) w'.2
  rw [Digraph.isSink_iff] at hw'_not_sink; push Not at hw'_not_sink
  obtain ⟨u₀, hw'u₀⟩ := hw'_not_sink
  have hu₀_notY : u₀ ∉ Y := fun hu₀Y ↦
    mem_inRootSet_iff.mp hw'_root ⟨u₀, hu₀Y⟩ (Digraph.induce_adj.mpr hw'u₀)
  have hex_uniq : ∃! e : α × α, H.Adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∉ Y := by
    refine ⟨(w'.1, u₀), ⟨hw'u₀, hw'D, hu₀_notY⟩, ?_⟩
    rintro ⟨w₁, u₁⟩ ⟨hw₁u₁, hw₁D, hu₁_notY⟩
    obtain ⟨_, hw₁Y, hw₁_Cy⟩ := mem_inducedComponentOf_iff.mp hw₁D
    have hw₁_sink : (H.induce Y).IsSink ⟨w₁, hw₁Y⟩ := fun b hb ↦
      hu₁_notY (hH_in.eq_of_adj_left hw₁u₁ (Digraph.induce_adj.mp hb) ▸ b.2)
    have hw₁_eq : (⟨w₁, hw₁Y⟩ : Y) = w' :=
      hw'_uniq ⟨w₁, hw₁Y⟩ ⟨hw₁_Cy, mem_inRootSet_iff.mpr hw₁_sink⟩
    have hw_val : w₁ = w'.1 := congrArg Subtype.val hw₁_eq
    subst hw_val
    exact Prod.ext rfl (hH_in.eq_of_adj_left hw₁u₁ hw'u₀)
  refine ⟨hex_uniq, fun w u hwu hwD hu_notY ↦ ?_⟩
  have hstep : ∀ z ∈ D, z ≠ w → ∃ c ∈ D, H.Adj z c := by
    intro z hzD hzw
    have hzY : z ∈ Y := inducedComponentOf_subset H Y y hzD
    have hz_not_sink : ¬ H.IsSink z := fun hsink ↦
      Set.disjoint_left.mp hdisj (mem_inRootSet_iff.mpr hsink) hzY
    rw [Digraph.isSink_iff] at hz_not_sink; push Not at hz_not_sink
    obtain ⟨c, hzc⟩ := hz_not_sink
    have hcY : c ∈ Y := by
      by_contra hc_notY
      obtain ⟨_, _, huniq⟩ := hex_uniq
      have h_eq := (huniq (z, c) ⟨hzc, hzD, hc_notY⟩).trans
        (huniq (w, u) ⟨hwu, hwD, hu_notY⟩).symm
      exact hzw (congrArg Prod.fst h_eq)
    obtain ⟨_, _, hz_Cy⟩ := mem_inducedComponentOf_iff.mp hzD
    have hc_Cy : (H.induce Y).toWCC ⟨c, hcY⟩ = Cy :=
      (Digraph.toWCC_eq_of_adj (Digraph.induce_adj.mpr hzc)).symm.trans hz_Cy
    exact ⟨c, mem_inducedComponentOf_iff.mpr ⟨hy, hcY, hc_Cy⟩, hzc⟩
  have hext : H.extBoundary D = {u} := by
    ext p
    simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hzD, hzp⟩, hp_notD⟩
      by_cases hzw : z = w
      · subst hzw; exact hH_in.eq_of_adj_left hzp hwu
      · obtain ⟨c, hcD, hzc⟩ := hstep z hzD hzw
        exact (hp_notD (hH_in.eq_of_adj_left hzp hzc ▸ hcD)).elim
    · rintro rfl
      exact ⟨⟨w, hwD, hwu⟩, fun huD ↦ hu_notY (inducedComponentOf_subset H Y y huD)⟩
  exact ⟨hstep, hext⟩

/-- If no arc of `H` enters `inducedComponentOf H Y y` from outside `Y`, then the incoming boundary
`H.reverse.extBoundary (inducedComponentOf H Y y)` is empty. -/
private lemma reverse_extBoundary_inducedComponentOf_eq_empty {H : Digraph α} {Y : Set α} {y : α}
    (hno_in : ∀ q ∉ Y, ∀ p ∈ inducedComponentOf H Y y, ¬ H.Adj q p) :
    H.reverse.extBoundary (inducedComponentOf H Y y) = ∅ := by
  ext q
  simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff, Digraph.reverse_adj,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨p, hpD, hqp⟩ hq_notD
  by_cases hqY : q ∈ Y
  · obtain ⟨hy, _, hp_Cy⟩ := mem_inducedComponentOf_iff.mp hpD
    have hq_Cy : (H.induce Y).toWCC ⟨q, hqY⟩ = (H.induce Y).toWCC ⟨y, hy⟩ :=
      (Digraph.toWCC_eq_of_adj (Digraph.induce_adj.mpr hqp)).trans hp_Cy
    exact hq_notD (mem_inducedComponentOf_iff.mpr ⟨hy, hqY, hq_Cy⟩)
  · exact hno_in q hqY p hpD hqp

/-- Replacing outgoing arcs of a minimal `(k + 1)`-tree spanning forest
`F ∈ minSpanningForests V v (k + 1)` on `D := inducedComponentOf G (treeVerts F y) y` for any
minimal pseudo-descendant `G` of `F` yields a minimal descendant `arcReplace F G D` of `F`. -/
theorem theorem_one_minDescendant_of_pseudoDescendant [Fintype α] {V F G : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {y : α} (hF : F ∈ minSpanningForests V v (k + 1))
    (hy : y ∈ inRoots F) (hG_min : G ∈ minSpanningForests V v k)
    (hG_pseudo : G ∈ pseudoDescendants V F y) :
    let D := inducedComponentOf G (treeVerts F y) y
    arcReplace F G D ∈ minSpanningForests V v k ∧
      IsDescendantVia V F (arcReplace F G D) y := by
  intro D
  let Y := treeVerts F y
  have hyY : y ∈ Y := self_mem_treeVerts F y
  have hyD : y ∈ D := self_mem_inducedComponentOf hyY
  have hDY : D ⊆ Y := inducedComponentOf_subset G Y y
  have hG_noRoot : G ∈ forestsNoRootIn V Y := mem_forestsNoRootIn_of_mem_pseudoDescendants hG_pseudo
  have hG_in : IsInForest G := (mem_forestsNoRootIn_iff.mp hG_noRoot).2.1
  obtain ⟨xG, ⟨hxG_set, hyxG⟩, -⟩ := hG_in.existsUnique_root_reflTransGen y
  have hy_xG : y ∈ treeVerts G xG := (hG_in.mem_treeVerts_iff_reflTransGen hxG_set).mpr hyxG
  have hD_sub : D ⊆ Y ∩ treeVerts G xG := fun z hzD ↦
    ⟨hDY hzD, mem_treeVerts_iff.mpr ((toWCC_eq_of_mem_inducedComponentOf hzD).trans hy_xG)⟩
  obtain ⟨⟨⟨w, u⟩, ⟨hwu, hwD, hu_notY⟩, -⟩, hdata⟩ := exitArc_data_of_forestsNoRootIn hG_noRoot hyY
  obtain ⟨hstepD, -⟩ := hdata w u hwu hwD hu_notY
  have hu_xG : u ∈ treeVerts G xG :=
    mem_treeVerts_iff.mpr ((Digraph.toWCC_eq_of_adj hwu).symm.trans (hD_sub hwD).2)
  have hadj_out := adj_eq_of_mem_pseudoDescendants hG_pseudo
  have hin : G.reverse.extBoundary D = ∅ :=
    reverse_extBoundary_inducedComponentOf_eq_empty fun q hq_notY p hpD hGqp ↦
      not_adj_of_notMem_treeVerts_of_mem hq_notY (hDY hpD) ((hadj_out q hq_notY p).mp hGqp)
  have hG_disj_D : Disjoint (inRootSet G) D :=
    Set.disjoint_of_subset_right hDY (mem_forestsNoRootIn_iff.mp hG_noRoot).2.2
  obtain ⟨hR_min, _, hR_desc⟩ :=
    minDescendant_of_surgical_subset hF hG_min hy hyD hwD hD_sub hG_disj_D hin hwu
      ⟨hu_xG, hu_notY⟩ hstepD
  exact ⟨hR_min, hR_desc⟩

end InducedComponentAndTheoremOne

section BypassingPseudoDescendants
variable {α : Type*}

/-- Weight increment in `WithTop ℝ` associated with eliminating root `q` of `F`:
`subReal (outForestMin V v (treeVerts F q)) (subsetWeight v F (treeVerts F q))`. -/
noncomputable def rootIncrement [Fintype α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    WithTop ℝ :=
  subReal (outForestMin V v (treeVerts F q)) (subsetWeight v F (treeVerts F q))
lemma rootIncrement_def [Fintype α] (V F : Digraph α) (v : α → α → ℝ) (q : α) :
    rootIncrement V F v q =
      subReal (outForestMin V v (treeVerts F q)) (subsetWeight v F (treeVerts F q)) := rfl

/-- For any root `q ∈ inRoots F` of a minimal spanning forest `F ∈ minSpanningForests V v m`,
`rootIncrement V F v q` added to `forestMin V v (treeVerts F q)` (or `treeMin V v (treeVerts F q)`)
recovers `outForestMin V v (treeVerts F q)`. -/
theorem rootIncrement_add_forestMin_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {m : ℕ} {q : α} (hF : F ∈ minSpanningForests V v m) (hq : q ∈ inRoots F) :
    rootIncrement V F v q + forestMin V v (treeVerts F q) =
      outForestMin V v (treeVerts F q) ∧
    rootIncrement V F v q + treeMin V v (treeVerts F q) =
      outForestMin V v (treeVerts F q) := by
  have hfm := forestMin_eq_subsetWeight_of_mem_minSpanningForests hF hq
  have htm := treeMin_eq_subsetWeight_of_mem_minSpanningForests hF hq
  have hadd : rootIncrement V F v q + (subsetWeight v F (treeVerts F q) : WithTop ℝ) =
      outForestMin V v (treeVerts F q) := by
    rw [rootIncrement_def]
    cases outForestMin V v (treeVerts F q) with
    | top => rfl
    | coe x => rw [subReal_coe, ← WithTop.coe_add, sub_add_cancel]
  exact ⟨hfm ▸ hadd, htm ▸ hadd⟩

/-- For any root `q ∈ inRoots F` of a minimal spanning forest `F ∈ minSpanningForests V v m`,
`rootIncrement V F v q` equals `subReal (outForestMin V v (treeVerts F q))` applied to the finite
real value of `forestMin V v (treeVerts F q)`. -/
theorem rootIncrement_eq_subReal_forestMin_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {m : ℕ} {q : α} (hF : F ∈ minSpanningForests V v m) (hq : q ∈ inRoots F) :
    rootIncrement V F v q =
      subReal (outForestMin V v (treeVerts F q))
        ((forestMin V v (treeVerts F q)).untopD 0) := by
  rw [rootIncrement_def, forestMin_eq_subsetWeight_of_mem_minSpanningForests hF hq,
    WithTop.untopD_coe]

private lemma map_add_left_le_iff (c : ℝ) {a₁ a₂ : WithTop ℝ} :
    a₁.map (c + ·) ≤ a₂.map (c + ·) ↔ a₁ ≤ a₂ := by
  cases a₁ with
  | top =>
    cases a₂ with
    | top => simp
    | coe _ =>
      change (⊤ : WithTop ℝ) ≤ ((c + _ : ℝ) : WithTop ℝ) ↔ (⊤ : WithTop ℝ) ≤ (_ : WithTop ℝ)
      simp only [top_le_iff]
      exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩
  | coe x₁ =>
    cases a₂ with
    | top => simp
    | coe x₂ =>
      change ((c + x₁ : ℝ) : WithTop ℝ) ≤ ((c + x₂ : ℝ) : WithTop ℝ) ↔
        (x₁ : WithTop ℝ) ≤ (x₂ : WithTop ℝ)
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma map_add_left_inj (c : ℝ) {a₁ a₂ : WithTop ℝ} :
    a₁.map (c + ·) = a₂.map (c + ·) ↔ a₁ = a₂ := by
  rw [le_antisymm_iff, map_add_left_le_iff c, map_add_left_le_iff c, le_antisymm_iff]

/-- Early-termination monotonicity: given any `F ∈ spanningForests V (k + 1)`, all forest classes
`spanningForests V m` with `m ≤ k` are empty if and only if `spanningForests V k` is empty. -/
theorem spanningForests_le_eq_empty_iff [Fintype α] {V F : Digraph α} {k : ℕ}
    (hF : F ∈ spanningForests V (k + 1)) :
    (∀ m ≤ k, spanningForests V m = ∅) ↔ spanningForests V k = ∅ := by
  refine ⟨fun h ↦ h k le_rfl, fun hk_empty m hmk ↦ ?_⟩
  have hF_card : (inRoots F).card = k + 1 := (mem_spanningForests_iff.mp hF).2.2
  have hk_lt_N : k < Fintype.card α := by have := card_inRoots_le_card F; omega
  by_contra hm_ne_empty
  have hm_ne : (spanningForests V m).Nonempty := Set.nonempty_iff_ne_empty.mpr hm_ne_empty
  have hstep : ∀ d : ℕ, m + d ≤ k → (spanningForests V (m + d)).Nonempty := by
    intro d; induction d with
    | zero => intro _; simpa using hm_ne
    | succ d ih =>
      intro hle
      rw [← Nat.add_assoc] at hle ⊢
      exact nonempty_spanningForests_succ_of_lt_card (j := m + d) (by omega) (ih (by omega))
  have hk_ne : (spanningForests V k).Nonempty := by
    simpa [Nat.add_sub_of_le hmk] using hstep (k - m) (by omega)
  exact hk_ne.ne_empty hk_empty

/-- Early-termination criterion via rootless subset minima: for `F ∈ spanningForests V (k + 1)`,
`spanningForests V k = ∅` if and only if `outForestMin V v (treeVerts F q) = ⊤` for all
`q ∈ inRoots F`. -/
theorem spanningForests_eq_empty_iff_forall_outForestMin_eq_top [Fintype α] {V F : Digraph α}
    (v : α → α → ℝ) {k : ℕ} (hF : F ∈ spanningForests V (k + 1)) :
    spanningForests V k = ∅ ↔
      ∀ q ∈ inRoots F, outForestMin V v (treeVerts F q) = ⊤ := by
  refine ⟨fun hk_empty q hq ↦ ?_, fun hall_top ↦ ?_⟩
  · rw [outForestMin_eq_top_iff, Set.eq_empty_iff_forall_notMem]
    intro H hH
    have hmem := arcReplace_treeVerts_mem_spanningForests_of_noRoot hF hq hH
    rw [hk_empty] at hmem; exact hmem
  · rw [Set.eq_empty_iff_forall_notMem]
    intro G hG
    obtain ⟨q, hq, hdisj⟩ := exists_inRoots_disjoint_inRootSet hF hG
    obtain ⟨hGV, hG_in, -⟩ := mem_spanningForests_iff.mp hG
    have hle := outForestMin_le_of_mem v (mem_forestsNoRootIn_iff.mpr ⟨hGV, hG_in, hdisj⟩)
    rw [hall_top q hq, top_le_iff] at hle
    exact WithTop.coe_ne_top hle

/-- Recurrence expressing `minForestWeight V v k` from any `F ∈ minSpanningForests V v (k + 1)`
by adding the minimal `rootIncrement V F v` over `inRoots F` to `digraphWeight v F`. -/
theorem minForestWeight_eq_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} (hF : F ∈ minSpanningForests V v (k + 1)) :
    minForestWeight V v k =
      ((inRoots F).inf (rootIncrement V F v)).map (digraphWeight v F + ·) := by
  have hF_span : F ∈ spanningForests V (k + 1) := (mem_minSpanningForests_iff.mp hF).1
  have hF_card : (inRoots F).card = k + 1 := (mem_spanningForests_iff.mp hF_span).2.2
  have hroots_ne : (inRoots F).Nonempty := Finset.card_pos.mp (by omega)
  rcases (spanningForests V k).eq_empty_or_nonempty with hk_empty | hne
  · rw [minForestWeight_eq_top_iff.mpr hk_empty]
    have hall_top :=
      (spanningForests_eq_empty_iff_forall_outForestMin_eq_top v hF_span).mp hk_empty
    have hinf_top : (inRoots F).inf (rootIncrement V F v) = ⊤ := by
      rw [Finset.inf_eq_top_iff]; intro q hq; rw [rootIncrement_def, hall_top q hq, subReal_top]
    rw [hinf_top]; rfl
  · apply le_antisymm
    · obtain ⟨q, hq, hq_inf⟩ :=
        Finset.exists_mem_eq_inf (inRoots F) hroots_ne (rootIncrement V F v)
      rw [hq_inf]
      by_cases htop : rootIncrement V F v q = ⊤
      · rw [htop]; exact le_top
      · have hlt_inc : rootIncrement V F v q < ⊤ := lt_top_iff_ne_top.mpr htop
        rw [rootIncrement_def, subReal_lt_top_iff] at hlt_inc
        obtain ⟨H, hH, hH_min⟩ := exists_mem_forestsNoRootIn_eq_outForestMin hlt_inc
        let G := arcReplace F H (treeVerts F q)
        have hG_pseudo : G ∈ pseudoDescendants V F q :=
          arcReplace_mem_pseudoDescendants hF_span hq hH
        have hG_span : G ∈ spanningForests V k :=
          arcReplace_treeVerts_mem_spanningForests_of_noRoot hF_span hq hH
        have hwG : digraphWeight v G = digraphWeight v F +
            (subsetWeight v H (treeVerts F q) - subsetWeight v F (treeVerts F q)) := by
          have hsub := digraphWeight_sub_of_mem_pseudoDescendants v hG_pseudo
          rw [subsetWeight_arcReplace_self] at hsub; linarith
        have hmap_eq : (rootIncrement V F v q).map (digraphWeight v F + ·) =
            (digraphWeight v G : WithTop ℝ) := by
          rw [rootIncrement_def, ← hH_min, subReal_coe, hwG]; rfl
        rw [hmap_eq]; exact minForestWeight_le_of_mem v hG_span
    · obtain ⟨R, hR_min, hR_desc⟩ := property_four_exists_minDescendant hne hF
      obtain ⟨y, hy, hRy_desc⟩ := isDescendant_iff.mp hR_desc
      have hR_pseudo : R ∈ pseudoDescendants V F y := (isDescendantVia_iff.mp hRy_desc).1
      have hR_noRoot := mem_forestsNoRootIn_of_mem_pseudoDescendants hR_pseudo
      have h_inf_le : (inRoots F).inf (rootIncrement V F v) ≤ rootIncrement V F v y :=
        Finset.inf_le hy
      have h_inc_le : rootIncrement V F v y ≤
          ((subsetWeight v R (treeVerts F y) - subsetWeight v F (treeVerts F y) : ℝ) :
            WithTop ℝ) := by
        rw [rootIncrement_def,
          ← subReal_coe (subsetWeight v R (treeVerts F y)) (subsetWeight v F (treeVerts F y))]
        exact subReal_le_subReal_iff.mpr (outForestMin_le_of_mem v hR_noRoot)
      have hsub := digraphWeight_sub_of_mem_pseudoDescendants v hR_pseudo
      have hmap_R :
          (((subsetWeight v R (treeVerts F y) - subsetWeight v F (treeVerts F y) : ℝ) :
              WithTop ℝ).map (digraphWeight v F + ·)) =
            (digraphWeight v R : WithTop ℝ) := by
        change ((digraphWeight v F +
          (subsetWeight v R (treeVerts F y) - subsetWeight v F (treeVerts F y)) : ℝ) :
            WithTop ℝ) = (digraphWeight v R : WithTop ℝ)
        exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by linarith)
      rw [← (mem_minSpanningForests_iff.mp hR_min).2, ← hmap_R,
        map_add_left_le_iff (digraphWeight v F)]
      exact h_inf_le.trans h_inc_le

/-- Optimality characterization for pseudo-descendants: given
`F ∈ minSpanningForests V v (k + 1)`, `y ∈ inRoots F`, and `G ∈ pseudoDescendants V F y`, `G`
belongs to `minSpanningForests V v k` if and only if `G` attains `outForestMin` on
`treeVerts F y` and `y` attains the minimum of `rootIncrement V F v` over `inRoots F`. -/
theorem property_five_mem_minSpanningForests_iff [Fintype α] {V F G : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {y : α} (hF : F ∈ minSpanningForests V v (k + 1))
    (hy : y ∈ inRoots F) (hG : G ∈ pseudoDescendants V F y) :
    G ∈ minSpanningForests V v k ↔
      (subsetWeight v G (treeVerts F y) : WithTop ℝ) = outForestMin V v (treeVerts F y) ∧
        rootIncrement V F v y = (inRoots F).inf (rootIncrement V F v) := by
  obtain ⟨k', hF_span', hG_span', -⟩ := mem_pseudoDescendants_iff.mp hG
  have hF_span : F ∈ spanningForests V (k + 1) := (mem_minSpanningForests_iff.mp hF).1
  have hk_eq : k' = k := by
    have h₁ := (mem_spanningForests_iff.mp hF_span').2.2
    have h₂ := (mem_spanningForests_iff.mp hF_span).2.2
    omega
  subst hk_eq
  have hG_noRoot := mem_forestsNoRootIn_of_mem_pseudoDescendants hG
  have h_inf_le : (inRoots F).inf (rootIncrement V F v) ≤ rootIncrement V F v y :=
    Finset.inf_le hy
  let ΔG : WithTop ℝ :=
    ((subsetWeight v G (treeVerts F y) - subsetWeight v F (treeVerts F y) : ℝ) : WithTop ℝ)
  have h_inc_le : rootIncrement V F v y ≤ ΔG := by
    dsimp only [ΔG]
    rw [rootIncrement_def,
      ← subReal_coe (subsetWeight v G (treeVerts F y)) (subsetWeight v F (treeVerts F y))]
    exact subReal_le_subReal_iff.mpr (outForestMin_le_of_mem v hG_noRoot)
  have hsub := digraphWeight_sub_of_mem_pseudoDescendants v hG
  have hmap_G : ΔG.map (digraphWeight v F + ·) = (digraphWeight v G : WithTop ℝ) := by
    change ((digraphWeight v F +
      (subsetWeight v G (treeVerts F y) - subsetWeight v F (treeVerts F y)) : ℝ) : WithTop ℝ) =
        (digraphWeight v G : WithTop ℝ)
    exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by linarith)
  rw [mem_minSpanningForests_iff, and_iff_right hG_span',
    minForestWeight_eq_of_mem_minSpanningForests hF, ← hmap_G,
    map_add_left_inj (digraphWeight v F)]
  have h_out_eq_iff :
      (subsetWeight v G (treeVerts F y) : WithTop ℝ) = outForestMin V v (treeVerts F y) ↔
        ΔG = rootIncrement V F v y := by
    dsimp only [ΔG]
    rw [rootIncrement_def, ← subReal_inj_left (b := subsetWeight v F (treeVerts F y)), subReal_coe]
  rw [h_out_eq_iff]
  exact ⟨fun heq ↦
    ⟨le_antisymm (heq ▸ h_inf_le) h_inc_le, le_antisymm (h_inc_le.trans heq.le) h_inf_le⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.trans h₂⟩

/-- Direct construction of a minimal descendant bypassing pseudo-descendants: if
`F ∈ minSpanningForests V v (k + 1)`, `y ∈ inRoots F` minimizes `rootIncrement V F v` over
`inRoots F`, and `H ∈ forestsNoRootIn V (treeVerts F y)` attains
`outForestMin V v (treeVerts F y)`, then the surgical replacement
`R := arcReplace F H (inducedComponentOf H (treeVerts F y) y)` is a minimal descendant of `F` via
`y` and also attains `outForestMin V v (treeVerts F y)`. -/
theorem theorem_two_bypass_pseudoDescendants [Fintype α] {V F H : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {y : α} (hF : F ∈ minSpanningForests V v (k + 1))
    (hy : y ∈ inRoots F)
    (hy_min : rootIncrement V F v y = (inRoots F).inf (rootIncrement V F v))
    (hH : H ∈ forestsNoRootIn V (treeVerts F y))
    (hH_min : (subsetWeight v H (treeVerts F y) : WithTop ℝ) =
      outForestMin V v (treeVerts F y)) :
    let D := inducedComponentOf H (treeVerts F y) y
    let R := arcReplace F H D
    R ∈ minSpanningForests V v k ∧ IsDescendantVia V F R y ∧
      (subsetWeight v R (treeVerts F y) : WithTop ℝ) = outForestMin V v (treeVerts F y) := by
  intro D R
  let Y := treeVerts F y
  have hF_span : F ∈ spanningForests V (k + 1) := (mem_minSpanningForests_iff.mp hF).1
  let G := arcReplace F H Y
  have hG_pseudo : G ∈ pseudoDescendants V F y := arcReplace_mem_pseudoDescendants hF_span hy hH
  have hG_wt : (subsetWeight v G Y : WithTop ℝ) = outForestMin V v Y := by
    rw [subsetWeight_arcReplace_self]; exact hH_min
  have hG_min : G ∈ minSpanningForests V v k :=
    (property_five_mem_minSpanningForests_iff hF hy hG_pseudo).mpr ⟨hG_wt, hy_min⟩
  have hR_eq : arcReplace F G (inducedComponentOf G Y y) = R := by
    rw [inducedComponentOf_congr (induce_arcReplace_self F H Y) y]
    exact arcReplace_arcReplace_of_subset F H (inducedComponentOf_subset H Y y)
  obtain ⟨hR_min, hR_desc⟩ :=
    theorem_one_minDescendant_of_pseudoDescendant hF hy hG_min hG_pseudo
  rw [hR_eq] at hR_min hR_desc
  have hR_wt : (subsetWeight v R Y : WithTop ℝ) = outForestMin V v Y :=
    ((property_five_mem_minSpanningForests_iff hF hy (isDescendantVia_iff.mp hR_desc).1).mp
      hR_min).1
  exact ⟨hR_min, hR_desc, hR_wt⟩

end BypassingPseudoDescendants

section ComponentSearchAndAbsorbingIdentities
variable {α : Type*}

/-- Undirected component search characterization: if `H ∈ forestsNoRootIn V Y`, `y ∈ Y`, and arcs
of `H` originate only from vertices in `Y`, then `D := inducedComponentOf H Y y` has a unique exit
arc `(w, u)` into `Yᶜ`, satisfies `H.extBoundary D = {u}` and `H.reverse.extBoundary D = ∅`, and
equals the undirected connected component of `y` in `H.toSimpleGraphInclusive` after deleting the
single edge `s(w, u)`. -/
theorem existsUnique_exitArc_and_deleteEdge_component [Finite α] {V H : Digraph α}
    {Y : Set α} {y : α} (hH : H ∈ forestsNoRootIn V Y) (hy : y ∈ Y)
    (hout_only : ∀ q ∉ Y, ∀ p : α, ¬ H.Adj q p) :
    let D := inducedComponentOf H Y y
    (∃! e : α × α, H.Adj e.1 e.2 ∧ e.1 ∈ D ∧ e.2 ∉ Y) ∧
      ∀ w u : α, H.Adj w u → w ∈ D → u ∉ Y →
        H.extBoundary D = {u} ∧
        H.reverse.extBoundary D = ∅ ∧
        ((H.toSimpleGraphInclusive.deleteEdges {s(w, u)}).connectedComponentMk y).supp = D := by
  intro D
  have hH_in : IsInForest H := (mem_forestsNoRootIn_iff.mp hH).2.1
  obtain ⟨hex_uniq, hdata⟩ := exitArc_data_of_forestsNoRootIn hH hy
  have hin : H.reverse.extBoundary D = ∅ :=
    reverse_extBoundary_inducedComponentOf_eq_empty fun q hq_notY p _ ↦ hout_only q hq_notY p
  refine ⟨hex_uniq, fun w u hwu hwD hu_notY ↦ ?_⟩
  obtain ⟨hstepD, hext⟩ := hdata w u hwu hwD hu_notY
  refine ⟨hext, hin, ?_⟩
  let G₀ := H.toSimpleGraphInclusive.deleteEdges {s(w, u)}
  have hD_closed : ∀ a ∈ D, ∀ b : α, G₀.Adj a b → b ∈ D := by
    intro a haD b hab
    obtain ⟨hadj_inc, hne_edge⟩ := SimpleGraph.deleteEdges_adj.mp hab
    rcases hadj_inc with ⟨_, hHab | hHba⟩
    · by_cases haw : a = w
      · subst haw
        have hbu : b = u := hH_in.eq_of_adj_left hHab hwu
        subst hbu; exact (hne_edge (Set.mem_singleton _)).elim
      · obtain ⟨c, hcD, hHac⟩ := hstepD a haD haw
        exact hH_in.eq_of_adj_left hHab hHac ▸ hcD
    · by_contra hb_notD
      have hmem : b ∈ H.reverse.extBoundary D :=
        Digraph.mem_extBoundary_iff.mpr ⟨Digraph.mem_outImage_iff.mpr ⟨a, haD, hHba⟩, hb_notD⟩
      rw [hin] at hmem; exact hmem
  ext z
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun hreach ↦ ?_, fun hzD ↦ ?_⟩
  · obtain ⟨p⟩ := hreach.symm
    have hwalk_closed : ∀ {a b : α}, G₀.Walk a b → a ∈ D → b ∈ D := by
      intro a b wp; induction wp with
      | nil => exact id
      | cons hadj _ ih => exact fun haD ↦ ih (hD_closed _ haD _ hadj)
    exact hwalk_closed p (self_mem_inducedComponentOf hy)
  · obtain ⟨_, hzY, hwcc⟩ := mem_inducedComponentOf_iff.mp hzD
    obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc
    have hwalk_lift : ∀ {a b : Y}, (H.induce Y).toSimpleGraphInclusive.Walk a b →
        G₀.Reachable a.1 b.1 := by
      intro a b wp; induction wp with
      | nil => exact .rfl
      | @cons x c d hadj _ ih =>
        have hG₀_adj : G₀.Adj x.1 c.1 := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨⟨fun heq ↦ hadj.1 (Subtype.ext heq),
            hadj.2.imp Digraph.induce_adj.mp Digraph.induce_adj.mp⟩, fun hedge ↦ ?_⟩
          have hu_mem_pair : u ∈ (s(w, u) : Sym2 α) := Sym2.mem_mk_right w u
          rw [← hedge, Sym2.mem_iff] at hu_mem_pair
          rcases hu_mem_pair with rfl | rfl
          · exact hu_notY x.2
          · exact hu_notY c.2
        exact hG₀_adj.reachable.trans ih
    exact hwalk_lift p

/-- Absorbing-tree structure and minimum-weight recurrence: under the hypotheses of
`theorem_two_bypass_pseudoDescendants`, if `(w, u)` is the exit arc of `H` from
`D := inducedComponentOf H (treeVerts F y) y` into `(treeVerts F y)ᶜ` and `x ∈ inRoots F` is the
root with `u ∈ treeVerts F x`, then `x` is the absorbing root of `R := arcReplace F H D` with
`treeVerts R x = treeVerts F x ∪ treeVerts F y` and additive `forestMin` update. -/
theorem forestMin_absorbing_tree_eq [Fintype α] {V F H : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {y w u x : α} (hF : F ∈ minSpanningForests V v (k + 1)) (hy : y ∈ inRoots F)
    (hy_min : rootIncrement V F v y = (inRoots F).inf (rootIncrement V F v))
    (hH : H ∈ forestsNoRootIn V (treeVerts F y))
    (hH_min : (subsetWeight v H (treeVerts F y) : WithTop ℝ) =
      outForestMin V v (treeVerts F y))
    (hwu : H.Adj w u) (hwD : w ∈ inducedComponentOf H (treeVerts F y) y)
    (hu_notY : u ∉ treeVerts F y) (hxF : x ∈ inRoots F) (huX : u ∈ treeVerts F x) :
    let D := inducedComponentOf H (treeVerts F y) y
    let R := arcReplace F H D
    x ∈ inRoots R ∧ x ≠ y ∧ treeVerts R x = treeVerts F x ∪ treeVerts F y ∧
      subsetWeight v R (treeVerts R x) =
        subsetWeight v F (treeVerts F x) + subsetWeight v H (treeVerts F y) ∧
      forestMin V v (treeVerts R x) =
        forestMin V v (treeVerts F x) + outForestMin V v (treeVerts F y) := by
  intro D R
  obtain ⟨hR_min, hR_desc, hR_out⟩ :=
    theorem_two_bypass_pseudoDescendants hF hy hy_min hH hH_min
  have hRwu : R.Adj w u := (arcReplace_adj_of_mem hwD u).mpr hwu
  have hwY : w ∈ treeVerts F y := inducedComponentOf_subset H (treeVerts F y) y hwD
  obtain ⟨hxR, hxy, hRx_eq, -⟩ :=
    absorbingRoot_decomp_of_exitArc hR_desc hRwu hwY hu_notY (mem_inRoots_iff.mp hxF) huX
  have hR_eq_H : subsetWeight v R (treeVerts F y) = subsetWeight v H (treeVerts F y) :=
    WithTop.coe_inj.mp (hR_out.trans hH_min.symm)
  have hsub_wt : subsetWeight v R (treeVerts R x) =
      subsetWeight v F (treeVerts F x) + subsetWeight v H (treeVerts F y) := by
    rw [subsetWeight_treeVerts_absorbing_of_isDescendantVia v hR_desc hxR hRx_eq, hR_eq_H]
  have hfm_Rx := forestMin_eq_subsetWeight_of_mem_minSpanningForests hR_min hxR
  have hfm_Fx := forestMin_eq_subsetWeight_of_mem_minSpanningForests hF hxF
  have hfm_eq : forestMin V v (treeVerts R x) =
      forestMin V v (treeVerts F x) + outForestMin V v (treeVerts F y) := by
    rw [hfm_Rx, hfm_Fx, ← hH_min, hsub_wt, WithTop.coe_add]
  exact ⟨hxR, hxy, hRx_eq, hsub_wt, hfm_eq⟩

/-- Surgical decomposition of `outForestMin V v (treeVerts F y)` across `Y \ D` and `D` under the
hypotheses of `theorem_two_bypass_pseudoDescendants`. -/
theorem outForestMin_surgical_decomp [Fintype α] {V F H : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {y : α} (hF : F ∈ minSpanningForests V v (k + 1)) (hy : y ∈ inRoots F)
    (hy_min : rootIncrement V F v y = (inRoots F).inf (rootIncrement V F v))
    (hH : H ∈ forestsNoRootIn V (treeVerts F y))
    (hH_min : (subsetWeight v H (treeVerts F y) : WithTop ℝ) =
      outForestMin V v (treeVerts F y)) :
    let Y := treeVerts F y
    let D := inducedComponentOf H Y y
    outForestMin V v Y = ((subsetWeight v F (Y \ D) + subsetWeight v H D : ℝ) : WithTop ℝ) ∧
      subsetWeight v F (Y \ D) + subsetWeight v H D =
        subsetWeight v F Y - subsetWeight v F D + subsetWeight v H D ∧
      outForestMin V v Y =
        subReal (forestMin V v Y) (subsetWeight v F D - subsetWeight v H D) := by
  intro Y D
  obtain ⟨_, _, hR_out⟩ := theorem_two_bypass_pseudoDescendants hF hy hy_min hH hH_min
  let R := arcReplace F H D
  have hDY : D ⊆ Y := inducedComponentOf_subset H Y y
  have hR_wt : subsetWeight v R Y = subsetWeight v F (Y \ D) + subsetWeight v H D := by
    conv_lhs => rw [← Set.sdiff_union_of_subset hDY]
    rw [subsetWeight_union_of_disjoint v R disjoint_sdiff_self_left,
      subsetWeight_arcReplace_of_disjoint v F H disjoint_sdiff_self_left,
      subsetWeight_arcReplace_self]
  have hout₁ : outForestMin V v Y =
      ((subsetWeight v F (Y \ D) + subsetWeight v H D : ℝ) : WithTop ℝ) := by
    rw [← hR_out, ← hR_wt]
  have hout₂ : subsetWeight v F (Y \ D) + subsetWeight v H D =
      subsetWeight v F Y - subsetWeight v F D + subsetWeight v H D := by
    rw [subsetWeight_sdiff v F hDY]
  have hout₃ : outForestMin V v Y =
      subReal (forestMin V v Y) (subsetWeight v F D - subsetWeight v H D) := by
    rw [hout₁, hout₂, forestMin_eq_subsetWeight_of_mem_minSpanningForests hF hy, subReal_coe]
    exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (by ring)
  exact ⟨hout₁, hout₂, hout₃⟩

end ComponentSearchAndAbsorbingIdentities

end Papers.arxiv_2502_05946
