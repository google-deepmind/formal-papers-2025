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

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith

/-!
# Entering Spanning Directed Forests, Arc Replacement, and Subset Weight Minima

This module formalizes the foundational definitions, structural properties, weight calculus, arc
replacement operation, and tree-like versus forest-like subset minima for Vasily Buslov's paper
*Algorithm for Constructing Related Spanning Directed Forests of Minimum Weight*
(`arXiv:2502.05946v2`), proved under standard Lean axioms:

1. **Entering (incoming) forests, roots, trees, and component decomposition**:
   `IsInForest` (acyclic digraphs in which at most one arc leaves each vertex, dual via
   `Digraph.reverse` to `Digraph.IsOutForest`), `inRootSet` and finite `inRoots`, unique reaching
   roots and component-root bijections, the arc-root identity `F.arcCount + (inRoots F).card = N`,
   component vertex sets `treeVerts` and `treeFinset`, induced component trees `treeAt`, and rooted
   entering trees `IsInTree` and `IsInTreeRootedAt`.
2. **Arc weights, finite infima in `WithTop ℝ`, and minimum spanning entering forests**:
   vertex-subset outgoing weight `subsetWeight`, total digraph weight `digraphWeight`, disjoint
   union additivity, induced-subdigraph weight reduction when no arc leaves the subset, `subReal`
   for subtracting finite real weights from `WithTop ℝ` values, the class `spanningForests V k` of
   `k`-tree spanning entering forests, minimum weight `minForestWeight V v k`, minimal forest class
   `minSpanningForests V v k`, and boundary evaluations at `k = 0`, `k = N`, and `k = N - 1`.
3. **Arc replacement and structural exchange properties**:
   the arc replacement operation `arcReplace F G S` replacing outgoing arcs from `S` in `F` by
   those in `G`, preservation of `IsInForest` on shared component subsets with empty incoming
   boundary and outgoing boundary avoiding the first component, and simultaneous optimality of
   complementary arc replacements between minimal forests in `minSpanningForests V v (k + 1)` and
   `minSpanningForests V v k`.
4. **Tree-like and forest-like subset weight minima**:
   `rootedTreesOn`, `treeMinRooted`, `treeMin`, `forestsOneRootIn`, `forestMinRooted`, `forestMin`,
   `forestsNoRootIn`, and `outForestMin`, independence from outgoing arcs outside `S`, tree-to-
   forest replacement into `spanningForests`, and the coincidence of all four rooted/unrooted tree
   and forest minima with `subsetWeight v F (treeVerts F s)` for every root `s` of a minimal
   spanning forest `F`.

## Main declarations

- `Papers.arxiv_2502_05946.IsInForest`, `Papers.arxiv_2502_05946.inRootSet`,
  `Papers.arxiv_2502_05946.inRoots`, `Papers.arxiv_2502_05946.treeVerts`,
  `Papers.arxiv_2502_05946.treeFinset`, `Papers.arxiv_2502_05946.treeAt`,
  `Papers.arxiv_2502_05946.IsInTree`, `Papers.arxiv_2502_05946.IsInTreeRootedAt`
- `Papers.arxiv_2502_05946.subsetWeight`, `Papers.arxiv_2502_05946.digraphWeight`,
  `Papers.arxiv_2502_05946.subReal`, `Papers.arxiv_2502_05946.spanningForests`,
  `Papers.arxiv_2502_05946.minForestWeight`, `Papers.arxiv_2502_05946.minSpanningForests`
- `Papers.arxiv_2502_05946.arcReplace`,
  `Papers.arxiv_2502_05946.isInForest_arcReplace_of_wcc`,
  `Papers.arxiv_2502_05946.isInForest_arcReplace_of_treeVerts`,
  `Papers.arxiv_2502_05946.mem_minSpanningForests_arcReplace`
- `Papers.arxiv_2502_05946.rootedTreesOn`, `Papers.arxiv_2502_05946.treeMinRooted`,
  `Papers.arxiv_2502_05946.treeMin`, `Papers.arxiv_2502_05946.forestsOneRootIn`,
  `Papers.arxiv_2502_05946.forestMinRooted`, `Papers.arxiv_2502_05946.forestMin`,
  `Papers.arxiv_2502_05946.forestsNoRootIn`, `Papers.arxiv_2502_05946.outForestMin`,
  `Papers.arxiv_2502_05946.property_three_tree_and_forest_minima`,
  `Papers.arxiv_2502_05946.forestMin_eq_subsetWeight_of_mem_minSpanningForests`

## Source correspondence

- Section 1 (`Basic notations and definitions`, lines 53–88):
  - Entering forests, roots $\mathcal{K}_F$, component trees $T^F_q$, and converse duality with
    outgoing forests: `IsInForest`, `isInForest_reverse_iff_isOutForest`, `inRootSet`, `inRoots`,
    `treeVerts`, `treeFinset`, `treeAt`, `IsInTree`, `IsInTreeRootedAt`.
  - Equation (1) ($\Upsilon^G_{\mathcal{S}}$ and $\Upsilon^G$), disjoint additivity, and induced
    subdigraph weight identity: `subsetWeight`, `digraphWeight`, `subsetWeight_union_of_disjoint`,
    `subsetWeight_eq_digraphWeight_induce`.
  - Forest classes $\mathcal{F}^k$, minimum weights $\phi^k$, minimal forests
    $\tilde{\mathcal{F}}^k$, and boundary values $\phi^0 = \infty$, $\mathcal{F}^N = \{\bot\}$,
    $\phi^N = 0$, and $\phi^{N-1} = \min_{(q,p) \in \mathcal{A}V} v_{qp}$: `spanningForests`,
    `minForestWeight`, `minSpanningForests`, `minForestWeight_zero`, `spanningForests_card_univ`,
    `minForestWeight_card_univ`, `minForestWeight_card_univ_sub_one`.
  - Arc replacement $F^G_{\uparrow\mathcal{S}}$: `arcReplace`.
- Section 2.1 (`Arc replacement operation`, lines 92–104):
  - Property 1 (lines 97–98): `isInForest_arcReplace_of_wcc`, `isInForest_arcReplace_of_treeVerts`.
  - Property 2 (lines 102–104): `mem_minSpanningForests_arcReplace`.
- Section 2.2 (`Different minima on subsets of the set of vertices`, lines 105–143):
  - Equation (2) ($\mathcal{T}^{\bullet q}_{\mathcal{S}}$, $\lambda^{\bullet q}_{\mathcal{S}}$,
    $\lambda^\bullet_{\mathcal{S}}$): `rootedTreesOn`, `treeMinRooted`, `treeMin`.
  - Equation (3) ($\mathcal{F}^{\bullet q}_{\mathcal{S}}$, $\mu^{\bullet q}_{\mathcal{S}}$,
    $\mu^\bullet_{\mathcal{S}}$): `forestsOneRootIn`, `forestMinRooted`, `forestMin`.
  - Property 3 / Equation (4) (lines 125–134): `property_three_tree_and_forest_minima`,
    `forestMin_eq_subsetWeight_of_mem_minSpanningForests`.
  - Equation (5) ($\mathcal{F}^\circ_{\mathcal{S}}$ and $\mu^\circ_{\mathcal{S}}$):
    `forestsNoRootIn`, `outForestMin`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2502_05946

section EnteringForests
variable {α β : Type*}

/-- A digraph `F` is an entering (incoming) forest if it is acyclic and at most one directed arc
leaves each vertex. -/
def IsInForest (F : Digraph α) : Prop :=
  F.IsAcyclic ∧ ∀ u v₁ v₂ : α, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂
lemma isInForest_def (F : Digraph α) :
    IsInForest F = (F.IsAcyclic ∧ ∀ u v₁ v₂ : α, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂) := rfl
@[grind =] theorem isInForest_iff {F : Digraph α} :
    IsInForest F ↔ F.IsAcyclic ∧ ∀ u v₁ v₂ : α, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := .rfl

/-- The converse of `F` is an outgoing forest if and only if `F` is an entering forest. -/
@[simp] theorem isInForest_reverse_iff_isOutForest {F : Digraph α} :
    F.reverse.IsOutForest ↔ IsInForest F := by
  rw [Digraph.isOutForest_iff, isInForest_iff, Digraph.isAcyclic_reverse_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h u v₁ v₂ h₁ h₂ ↦ h v₁ v₂ u h₁ h₂, fun h v₁ v₂ u h₁ h₂ ↦ h u v₁ v₂ h₁ h₂⟩
/-- `F` is an entering forest if and only if `F.reverse` is an outgoing forest. -/
theorem isInForest_iff_isOutForest_reverse {F : Digraph α} :
    IsInForest F ↔ F.reverse.IsOutForest := isInForest_reverse_iff_isOutForest.symm

/-- Every entering forest is directed-acyclic. -/
theorem IsInForest.isAcyclic {F : Digraph α} (h : IsInForest F) : F.IsAcyclic := h.1
/-- Every vertex of an entering forest has at most one outgoing neighbor. -/
theorem IsInForest.eq_of_adj_left {F : Digraph α} (h : IsInForest F) {u v₁ v₂ : α}
    (h₁ : F.Adj u v₁) (h₂ : F.Adj u v₂) : v₁ = v₂ := h.2 u v₁ v₂ h₁ h₂
/-- Every entering forest is asymmetric (`Digraph.IsOriented`). -/
theorem IsInForest.isOriented {F : Digraph α} (h : IsInForest F) : F.IsOriented :=
  h.isAcyclic.isOriented
/-- Every entering forest is loopless. -/
theorem IsInForest.isLoopless {F : Digraph α} (h : IsInForest F) : F.IsLoopless :=
  h.isAcyclic.isLoopless
/-- Every out-neighborhood in an entering forest is a subsingleton. -/
theorem IsInForest.outNeighborSet_subsingleton {F : Digraph α} (h : IsInForest F) (u : α) :
    (F.outNeighborSet u).Subsingleton := fun _ h₁ _ h₂ ↦ h.eq_of_adj_left h₁ h₂
/-- Every vertex of a finite entering forest has out-degree at most `1`. -/
theorem IsInForest.outDegree_le_one [Fintype α] {F : Digraph α} (h : IsInForest F) (u : α) :
    F.outDegree u ≤ 1 := by
  simpa only [Digraph.inDegree_reverse] using
    (isInForest_iff_isOutForest_reverse.mp h).inDegree_le_one u

/-- On a finite vertex type, `F` is an entering forest iff `F` is acyclic and all out-degrees are
at most `1`. -/
theorem isInForest_iff_isAcyclic_and_outDegree_le_one [Fintype α] {F : Digraph α} :
    IsInForest F ↔ F.IsAcyclic ∧ ∀ u : α, F.outDegree u ≤ 1 := by
  rw [isInForest_iff_isOutForest_reverse, Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one,
    Digraph.isAcyclic_reverse_iff]
  simp only [Digraph.inDegree_reverse]

/-- The inclusive underlying simple graph of any entering forest is acyclic. -/
theorem IsInForest.isAcyclic_toSimpleGraphInclusive {F : Digraph α} (h : IsInForest F) :
    F.toSimpleGraphInclusive.IsAcyclic := by
  simpa only [Digraph.toSimpleGraphInclusive_reverse] using
    (isInForest_iff_isOutForest_reverse.mp h).isAcyclic_toSimpleGraphInclusive

/-- Directed acyclicity and undirected acyclicity are equivalent under out-degree at most `1`. -/
theorem isInForest_iff_isOrientedForest_and_outNeighborSet_subsingleton {F : Digraph α} :
    IsInForest F ↔ F.IsOrientedForest ∧ ∀ u : α, (F.outNeighborSet u).Subsingleton :=
  ⟨fun h ↦ ⟨⟨h.isOriented, h.isAcyclic_toSimpleGraphInclusive⟩, h.outNeighborSet_subsingleton⟩,
    fun ⟨hor, hsub⟩ ↦ ⟨hor.isAcyclic, fun u _ _ h₁ h₂ ↦ hsub u h₁ h₂⟩⟩

@[simp] theorem isInForest_bot : IsInForest (⊥ : Digraph α) :=
  ⟨Digraph.isAcyclic_bot, fun _ _ _ h ↦ h.elim⟩
/-- `IsInForest` is downward closed under spanning subdigraph inclusion. -/
theorem IsInForest.anti {F₁ F₂ : Digraph α} (hle : F₁ ≤ F₂) (h : IsInForest F₂) :
    IsInForest F₁ := ⟨h.1.anti hle, fun _ _ _ h₁ h₂ ↦ h.2 _ _ _ (hle h₁) (hle h₂)⟩
/-- Induced subdigraphs of an entering forest are entering forests. -/
theorem IsInForest.induce {F : Digraph α} (h : IsInForest F) (S : Set α) :
    IsInForest (F.induce S) :=
  ⟨h.1.induce S, fun _ _ _ h₁ h₂ ↦
    Subtype.ext (h.2 _ _ _ (Digraph.induce_adj.mp h₁) (Digraph.induce_adj.mp h₂))⟩
/-- Digraph isomorphisms preserve and reflect `IsInForest`. -/
theorem IsInForest.iso_iff {F : Digraph α} {E : Digraph β} (φ : F.Iso E) :
    IsInForest F ↔ IsInForest E := by
  rw [isInForest_iff_isOutForest_reverse, isInForest_iff_isOutForest_reverse]
  exact φ.reverse.isOutForest_iff

/-- The set of roots (sinks, vertices with no outgoing arc) of a digraph `F`. -/
def inRootSet (F : Digraph α) : Set α := {q | F.IsSink q}
lemma inRootSet_def (F : Digraph α) : inRootSet F = {q | F.IsSink q} := rfl
@[simp, grind =] theorem mem_inRootSet_iff {F : Digraph α} {q : α} :
    q ∈ inRootSet F ↔ F.IsSink q := .rfl
/-- `inRootSet F` coincides with `F.reverse.rootSet`. -/
theorem inRootSet_eq_rootSet_reverse (F : Digraph α) : inRootSet F = F.reverse.rootSet := by
  ext q; simp
@[simp] theorem inRootSet_bot : inRootSet (⊥ : Digraph α) = Set.univ := by ext q; simp

/-- The finite set of roots (sinks) of `F`, defined classically without decidability binders. -/
noncomputable def inRoots [Fintype α] (F : Digraph α) : Finset α :=
  @Finset.filter α F.IsSink (Classical.decPred _) Finset.univ
lemma inRoots_def [Fintype α] (F : Digraph α) :
    inRoots F = @Finset.filter α F.IsSink (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_inRoots_iff [Fintype α] {F : Digraph α} {q : α} :
    q ∈ inRoots F ↔ F.IsSink q := by simp [inRoots_def]
@[simp] theorem coe_inRoots [Fintype α] (F : Digraph α) :
    (inRoots F : Set α) = inRootSet F := by ext q; simp
@[simp] theorem inRoots_bot [Fintype α] : inRoots (⊥ : Digraph α) = Finset.univ := by ext q; simp
/-- `(inRoots F).card` equals `(inRootSet F).ncard`. -/
theorem card_inRoots_eq_ncard_inRootSet [Fintype α] (F : Digraph α) :
    (inRoots F).card = (inRootSet F).ncard := by rw [← coe_inRoots, Set.ncard_coe_finset]

/-- In a finite entering forest, every vertex `v` reaches a unique root `r ∈ inRootSet F`. -/
theorem IsInForest.existsUnique_root_reflTransGen [Finite α] {F : Digraph α} (hF : IsInForest F)
    (v : α) : ∃! r : α, r ∈ inRootSet F ∧ ReflTransGen F.Adj v r := by
  obtain ⟨r, ⟨hr, hrv⟩, huniq⟩ :=
    (isInForest_iff_isOutForest_reverse.mp hF).existsUnique_root_reflTransGen v
  refine ⟨r, ⟨Digraph.isSource_reverse_iff.mp hr, Digraph.reflTransGen_reverse_iff.mp hrv⟩,
    fun r' ⟨hr', hvr'⟩ ↦ huniq r'
      ⟨Digraph.isSource_reverse_iff.mpr hr', Digraph.reflTransGen_reverse_iff.mpr hvr'⟩⟩

/-- In a finite entering forest, every weakly connected component contains a unique root. -/
theorem IsInForest.existsUnique_root_in_wcc [Finite α] {F : Digraph α} (hF : IsInForest F)
    (C : F.WCC) : ∃! r : α, r ∈ C.carrier ∧ r ∈ inRootSet F := by
  have hcar : (F.wccReverseEquiv.symm C).carrier = C.carrier := by
    simpa using (F.carrier_wccReverseEquiv (F.wccReverseEquiv.symm C)).symm
  obtain ⟨r, ⟨hrC, hr⟩, huniq⟩ :=
    (isInForest_iff_isOutForest_reverse.mp hF).existsUnique_root_in_wcc (F.wccReverseEquiv.symm C)
  refine ⟨r, ⟨hcar ▸ hrC, Digraph.isSource_reverse_iff.mp hr⟩, fun r' ⟨hr'C, hr'⟩ ↦ huniq r'
    ⟨hcar.symm ▸ hr'C, Digraph.isSource_reverse_iff.mpr hr'⟩⟩

/-- Any vertex in the same weakly connected component as a root `r` reaches `r` along `F.Adj`. -/
theorem IsInForest.reflTransGen_of_mem_inRootSet_of_toWCC_eq {F : Digraph α} (hF : IsInForest F)
    {r v : α} (hr : r ∈ inRootSet F) (hwcc : F.toWCC v = F.toWCC r) :
    ReflTransGen F.Adj v r := by
  rw [← Digraph.reflTransGen_reverse_iff]
  exact (isInForest_iff_isOutForest_reverse.mp hF).reflTransGen_of_isSource_of_toWCC_eq
    (Digraph.isSource_reverse_iff.mpr hr) .refl (Digraph.toWCC_reverse_eq_iff.mpr hwcc.symm)

/-- Two roots of an entering forest lie in the same WCC if and only if they are equal. -/
theorem IsInForest.toWCC_eq_iff_of_mem_inRootSet {F : Digraph α} (hF : IsInForest F) {r₁ r₂ : α}
    (hr₁ : r₁ ∈ inRootSet F) (hr₂ : r₂ ∈ inRootSet F) :
    F.toWCC r₁ = F.toWCC r₂ ↔ r₁ = r₂ := by
  rw [← Digraph.toWCC_reverse_eq_iff]
  exact (isInForest_iff_isOutForest_reverse.mp hF).toWCC_eq_iff_of_mem_rootSet
    (Digraph.mem_rootSet_iff.mpr (Digraph.isSource_reverse_iff.mpr hr₁))
    (Digraph.mem_rootSet_iff.mpr (Digraph.isSource_reverse_iff.mpr hr₂))

/-- In a finite entering forest, the number of arcs plus the number of roots equals the number of
vertices. -/
theorem IsInForest.arcCount_add_card_inRoots [Fintype α] {F : Digraph α} (hF : IsInForest F) :
    F.arcCount + (inRoots F).card = Fintype.card α := by
  classical
  have hout : ∀ u : α, ¬ F.IsSink u → F.outDegree u = 1 := fun u hu ↦ by
    have := hF.outDegree_le_one u; have := mt Digraph.isSink_iff_outDegree_eq_zero.mpr hu; omega
  have harc : F.arcCount = (Finset.univ.filter fun u : α ↦ ¬ F.IsSink u).card := by
    rw [← F.sum_outDegree_eq_arcCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : F.IsSink u
    · simp [hu, Digraph.isSink_iff_outDegree_eq_zero.mp hu]
    · simp [hu, hout u hu]
  have hroots : inRoots F = Finset.univ.filter fun u : α ↦ F.IsSink u := by ext u; simp
  rw [harc, hroots, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Every entering forest on a finite nonempty vertex type has at least one root. -/
theorem IsInForest.card_inRoots_pos [Fintype α] [Nonempty α] {F : Digraph α} (hF : IsInForest F) :
    0 < (inRoots F).card :=
  let ⟨q, hq⟩ := hF.isAcyclic.exists_isSink; Finset.card_pos.mpr ⟨q, mem_inRoots_iff.mpr hq⟩
/-- The number of roots of a finite digraph is at most `Fintype.card α`. -/
theorem card_inRoots_le_card [Fintype α] (F : Digraph α) :
    (inRoots F).card ≤ Fintype.card α := Finset.card_le_univ _
/-- The number of roots of a finite digraph is at most `Fintype.card α`. -/
theorem IsInForest.card_inRoots_le_card [Fintype α] (F : Digraph α) :
    (inRoots F).card ≤ Fintype.card α := Finset.card_le_univ _

/-- The vertex set of the weakly connected component (tree) of `F` containing `q`. -/
def treeVerts (F : Digraph α) (q : α) : Set α := (F.toWCC q).carrier
lemma treeVerts_def (F : Digraph α) (q : α) : treeVerts F q = (F.toWCC q).carrier := rfl
@[simp, grind =] theorem mem_treeVerts_iff {F : Digraph α} {q v : α} :
    v ∈ treeVerts F q ↔ F.toWCC v = F.toWCC q := .rfl
/-- Every vertex `q` belongs to its own component vertex set `treeVerts F q`. -/
theorem self_mem_treeVerts (F : Digraph α) (q : α) : q ∈ treeVerts F q := rfl

/-- The finite vertex set of the weakly connected component (tree) of `F` containing `q`. -/
noncomputable def treeFinset [Fintype α] (F : Digraph α) (q : α) : Finset α := (F.toWCC q).finset
lemma treeFinset_def [Fintype α] (F : Digraph α) (q : α) :
    treeFinset F q = (F.toWCC q).finset := rfl
@[simp, grind =] theorem mem_treeFinset_iff [Fintype α] {F : Digraph α} {q v : α} :
    v ∈ treeFinset F q ↔ F.toWCC v = F.toWCC q := Digraph.WCC.mem_finset
@[simp] theorem coe_treeFinset [Fintype α] (F : Digraph α) (q : α) :
    (treeFinset F q : Set α) = treeVerts F q := Digraph.WCC.coe_finset (F.toWCC q)
/-- Every vertex `q` belongs to its own finite component vertex set `treeFinset F q`. -/
theorem self_mem_treeFinset [Fintype α] (F : Digraph α) (q : α) :
    q ∈ treeFinset F q := by simp
/-- `(treeFinset F q).card` equals `(treeVerts F q).ncard`. -/
theorem card_treeFinset_eq_ncard_treeVerts [Fintype α] (F : Digraph α) (q : α) :
    (treeFinset F q).card = (treeVerts F q).ncard := Digraph.WCC.card_finset_eq_ncard (F.toWCC q)

/-- The induced subdigraph of `F` on the component vertex set `treeVerts F q`. -/
def treeAt (F : Digraph α) (q : α) : Digraph (treeVerts F q) := F.induce (treeVerts F q)
lemma treeAt_def (F : Digraph α) (q : α) : treeAt F q = F.induce (treeVerts F q) := rfl
@[simp, grind =] theorem treeAt_adj {F : Digraph α} {q : α} {u v : treeVerts F q} :
    (treeAt F q).Adj u v ↔ F.Adj u.1 v.1 := Digraph.induce_adj

/-- A vertex `v` belongs to the tree of a root `q` iff `v` reaches `q` along `F.Adj`. -/
theorem IsInForest.mem_treeVerts_iff_reflTransGen {F : Digraph α} (hF : IsInForest F) {q v : α}
    (hq : q ∈ inRootSet F) : v ∈ treeVerts F q ↔ ReflTransGen F.Adj v q :=
  ⟨hF.reflTransGen_of_mem_inRootSet_of_toWCC_eq hq, Digraph.toWCC_eq_of_reflTransGen⟩

/-- Component vertex sets of distinct roots of an entering forest are disjoint. -/
theorem IsInForest.treeVerts_disjoint_of_ne {F : Digraph α} (hF : IsInForest F) {q₁ q₂ : α}
    (hq₁ : q₁ ∈ inRootSet F) (hq₂ : q₂ ∈ inRootSet F) (hne : q₁ ≠ q₂) :
    Disjoint (treeVerts F q₁) (treeVerts F q₂) :=
  Digraph.WCC.disjoint_carrier_of_ne (mt (hF.toWCC_eq_iff_of_mem_inRootSet hq₁ hq₂).mp hne)

/-- Finite component vertex sets of distinct roots of an entering forest are disjoint. -/
theorem IsInForest.treeFinset_disjoint_of_ne [Fintype α] {F : Digraph α} (hF : IsInForest F)
    {q₁ q₂ : α} (hq₁ : q₁ ∈ inRoots F) (hq₂ : q₂ ∈ inRoots F) (hne : q₁ ≠ q₂) :
    Disjoint (treeFinset F q₁) (treeFinset F q₂) :=
  Finset.disjoint_coe.mp (by
    rw [coe_treeFinset, coe_treeFinset]
    exact hF.treeVerts_disjoint_of_ne (mem_inRoots_iff.mp hq₁) (mem_inRoots_iff.mp hq₂) hne)

/-- On a finite vertex type, the component vertex sets indexed by `inRootSet F` cover `Set.univ`. -/
theorem IsInForest.iUnion_treeVerts_inRootSet [Finite α] {F : Digraph α} (hF : IsInForest F) :
    (⋃ q ∈ inRootSet F, treeVerts F q) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨q, ⟨hq, hvq⟩, -⟩ := hF.existsUnique_root_reflTransGen v
  exact ⟨q, hq, Digraph.toWCC_eq_of_reflTransGen hvq⟩

/-- No arc of `F` leaves `treeVerts F q`. -/
theorem not_adj_of_mem_treeVerts_of_notMem {F : Digraph α} {q u w : α}
    (hu : u ∈ treeVerts F q) (hw : w ∉ treeVerts F q) : ¬ F.Adj u w :=
  fun hadj ↦ hw (Digraph.WCC.mem_carrier_of_adj_left hu hadj)
/-- No arc of `F` enters `treeVerts F q` from outside `treeVerts F q`. -/
theorem not_adj_of_notMem_treeVerts_of_mem {F : Digraph α} {q u w : α}
    (hu : u ∉ treeVerts F q) (hw : w ∈ treeVerts F q) : ¬ F.Adj u w :=
  fun hadj ↦ hu (Digraph.WCC.mem_carrier_of_adj_right hw hadj)

@[simp] theorem extBoundary_treeVerts_eq_empty (F : Digraph α) (q : α) :
    F.extBoundary (treeVerts F q) = ∅ := by
  ext w; simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨u, hu, hadj⟩ hw; exact not_adj_of_mem_treeVerts_of_notMem hu hw hadj

@[simp] theorem reverse_extBoundary_treeVerts_eq_empty (F : Digraph α) (q : α) :
    F.reverse.extBoundary (treeVerts F q) = ∅ := by
  ext u; simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff, Digraph.reverse_adj,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨w, hw, hadj⟩ hu; exact not_adj_of_notMem_treeVerts_of_mem hu hw hadj

/-- In an entering forest, the tree of a root `q` contains `q` as its unique root of `F`. -/
theorem IsInForest.inRootSet_inter_treeVerts {F : Digraph α} (hF : IsInForest F) {q : α}
    (hq : q ∈ inRootSet F) : inRootSet F ∩ treeVerts F q = {q} := by
  ext r; simp only [Set.mem_inter_iff, mem_treeVerts_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hr, hwcc⟩ ↦ (hF.toWCC_eq_iff_of_mem_inRootSet hr hq).mp hwcc,
    by rintro rfl; exact ⟨hq, rfl⟩⟩

/-- Summing `(treeFinset F q).card` over all roots `q ∈ inRoots F` yields `Fintype.card α`. -/
theorem IsInForest.sum_card_treeFinset_inRoots [Fintype α] {F : Digraph α} (hF : IsInForest F) :
    ∑ q ∈ inRoots F, (treeFinset F q).card = Fintype.card α := by
  classical
  have hbi : (inRoots F).biUnion (treeFinset F) = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, mem_inRoots_iff, mem_treeFinset_iff, Finset.mem_univ,
      iff_true]
    obtain ⟨q, ⟨hq, hvq⟩, -⟩ := hF.existsUnique_root_reflTransGen v
    exact ⟨q, hq, Digraph.toWCC_eq_of_reflTransGen hvq⟩
  rw [← Finset.card_biUnion (fun q₁ hq₁ q₂ hq₂ hne ↦ hF.treeFinset_disjoint_of_ne hq₁ hq₂ hne),
    hbi, Finset.card_univ]

/-- Each root tree of a finite entering forest has size at most
`Fintype.card α - ((inRoots F).card - 1)`. -/
theorem IsInForest.card_treeFinset_le [Fintype α] {F : Digraph α} (hF : IsInForest F) {q : α}
    (hq : q ∈ inRoots F) :
    (treeFinset F q).card ≤ Fintype.card α - ((inRoots F).card - 1) := by
  classical
  have hsum := hF.sum_card_treeFinset_inRoots
  rw [← Finset.add_sum_erase _ _ hq] at hsum
  have hrest : ((inRoots F).erase q).card ≤
      ∑ r ∈ (inRoots F).erase q, (treeFinset F r).card := by
    calc
      ((inRoots F).erase q).card = ∑ _r ∈ (inRoots F).erase q, 1 := by simp
      _ ≤ ∑ r ∈ (inRoots F).erase q, (treeFinset F r).card :=
        Finset.sum_le_sum fun r _ ↦ Finset.card_pos.mpr ⟨r, self_mem_treeFinset F r⟩
  have := Finset.card_erase_of_mem hq; omega

/-- A digraph `T` on `β` is an entering tree if `β` is nonempty, `T` is an entering forest, and `T`
has a single weakly connected component. -/
def IsInTree (T : Digraph β) : Prop :=
  Nonempty β ∧ IsInForest T ∧ ∀ u v : β, T.toWCC u = T.toWCC v
lemma isInTree_def (T : Digraph β) :
    IsInTree T = (Nonempty β ∧ IsInForest T ∧ ∀ u v : β, T.toWCC u = T.toWCC v) := rfl
@[grind =] theorem isInTree_iff {T : Digraph β} :
    IsInTree T ↔ Nonempty β ∧ IsInForest T ∧ ∀ u v : β, T.toWCC u = T.toWCC v := .rfl

/-- A digraph `T` on `β` is an entering tree rooted at `q` if `T` is an entering forest and every
vertex reaches `q` along directed arcs. -/
def IsInTreeRootedAt (T : Digraph β) (q : β) : Prop :=
  IsInForest T ∧ ∀ u : β, ReflTransGen T.Adj u q
lemma isInTreeRootedAt_def (T : Digraph β) (q : β) :
    IsInTreeRootedAt T q = (IsInForest T ∧ ∀ u : β, ReflTransGen T.Adj u q) := rfl
@[grind =] theorem isInTreeRootedAt_iff {T : Digraph β} {q : β} :
    IsInTreeRootedAt T q ↔ IsInForest T ∧ ∀ u : β, ReflTransGen T.Adj u q := .rfl

/-- Every rooted entering tree is an entering forest. -/
theorem IsInTreeRootedAt.isInForest {T : Digraph β} {q : β} (h : IsInTreeRootedAt T q) :
    IsInForest T := h.1
/-- Every entering tree rooted at `q` is an entering tree. -/
theorem IsInTreeRootedAt.isInTree {T : Digraph β} {q : β} (h : IsInTreeRootedAt T q) :
    IsInTree T :=
  ⟨⟨q⟩, h.1, fun u v ↦ (Digraph.toWCC_eq_of_reflTransGen (h.2 u)).trans
    (Digraph.toWCC_eq_of_reflTransGen (h.2 v)).symm⟩
/-- The root `q` of a rooted entering tree is a sink. -/
theorem IsInTreeRootedAt.isSink_root {T : Digraph β} {q : β} (h : IsInTreeRootedAt T q) :
    T.IsSink q := fun w hqw ↦ h.1.isAcyclic q (TransGen.head' hqw (h.2 w))
/-- The root set of an entering tree rooted at `q` is `{q}`. -/
theorem IsInTreeRootedAt.inRootSet_eq_singleton {T : Digraph β} {q : β}
    (h : IsInTreeRootedAt T q) : inRootSet T = {q} := by
  ext r; simp only [mem_inRootSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hr ↦ (hr.eq_of_reflTransGen (h.2 r)).symm, fun hr ↦ hr ▸ h.isSink_root⟩

/-- On a finite vertex type, `T` is an entering tree iff `T` is rooted at some vertex `q`. -/
theorem isInTree_iff_exists_isInTreeRootedAt [Finite β] {T : Digraph β} :
    IsInTree T ↔ ∃ q : β, IsInTreeRootedAt T q := by
  refine ⟨fun ⟨⟨v₀⟩, hF, hwcc⟩ ↦ ?_, fun ⟨_, h⟩ ↦ h.isInTree⟩
  obtain ⟨q, ⟨hq, -⟩, -⟩ := hF.existsUnique_root_reflTransGen v₀
  exact ⟨q, hF, fun u ↦ hF.reflTransGen_of_mem_inRootSet_of_toWCC_eq hq (hwcc u q)⟩

/-- On a finite vertex type, `T` is an entering tree iff `T` is an entering forest with one root. -/
theorem isInTree_iff_isInForest_and_card_inRoots_eq_one [Fintype β] {T : Digraph β} :
    IsInTree T ↔ IsInForest T ∧ (inRoots T).card = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hF, hcard⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := isInTree_iff_exists_isInTreeRootedAt.mp h
    exact ⟨hq.1, by rw [card_inRoots_eq_ncard_inRootSet, hq.inRootSet_eq_singleton]; simp⟩
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard
    refine isInTree_iff_exists_isInTreeRootedAt.mpr ⟨q, hF, fun u ↦ ?_⟩
    obtain ⟨r, ⟨hr, hur⟩, -⟩ := hF.existsUnique_root_reflTransGen u
    exact (Finset.mem_singleton.mp (hq_eq ▸ mem_inRoots_iff.mpr hr)) ▸ hur

/-- In an entering forest `F`, `treeAt F q` for `q ∈ inRootSet F` is rooted at `q`. -/
theorem IsInForest.isInTreeRootedAt_treeAt {F : Digraph α} (hF : IsInForest F) {q : α}
    (hq : q ∈ inRootSet F) : IsInTreeRootedAt (treeAt F q) ⟨q, self_mem_treeVerts F q⟩ := by
  refine ⟨hF.induce (treeVerts F q), fun u ↦ ?_⟩
  have hlift : ∀ {x : α} (hxq : ReflTransGen F.Adj x q) (hx : x ∈ treeVerts F q),
      ReflTransGen (treeAt F q).Adj ⟨x, hx⟩ ⟨q, self_mem_treeVerts F q⟩ := by
    intro x hxq; induction hxq using ReflTransGen.head_induction_on with
    | refl => intro _; exact .refl
    | @head a b hab hbq ih =>
      exact fun _ ↦
        ReflTransGen.head (treeAt_adj.mpr hab) (ih (Digraph.toWCC_eq_of_reflTransGen hbq))
  exact hlift ((hF.mem_treeVerts_iff_reflTransGen hq).mp u.2) u.2

/-- In an entering forest `F`, `treeAt F q` for `q ∈ inRootSet F` is an entering tree. -/
theorem IsInForest.isInTree_treeAt {F : Digraph α} (hF : IsInForest F) {q : α}
    (hq : q ∈ inRootSet F) : IsInTree (treeAt F q) := (hF.isInTreeRootedAt_treeAt hq).isInTree

end EnteringForests

section WeightsAndForestClasses
variable {α : Type*}

/-- The finite set of directed arcs `(q, p)` of `G` on a finite vertex type. -/
noncomputable def arcFinset [Finite α] (G : Digraph α) : Finset (α × α) :=
  (Set.toFinite G.arcSet).toFinset
lemma arcFinset_def [Finite α] (G : Digraph α) :
    arcFinset G = (Set.toFinite G.arcSet).toFinset := rfl
@[simp, grind =] theorem mem_arcFinset_iff [Finite α] {G : Digraph α} {e : α × α} :
    e ∈ arcFinset G ↔ G.Adj e.1 e.2 := by simp [arcFinset_def]
@[simp] theorem coe_arcFinset [Finite α] (G : Digraph α) :
    (arcFinset G : Set (α × α)) = G.arcSet := by ext e; simp
@[simp] theorem card_arcFinset [Fintype α] (G : Digraph α) :
    (arcFinset G).card = G.arcCount := by
  rw [Digraph.arcCount_def, ← coe_arcFinset, Set.ncard_coe_finset]
@[simp] theorem arcFinset_bot [Finite α] : arcFinset (⊥ : Digraph α) = ∅ := by ext e; simp

/-- The finite set of directed arcs `(q, p)` of `G` whose tail `q` belongs to `S`. -/
noncomputable def subsetArcFinset [Finite α] (G : Digraph α) (S : Set α) : Finset (α × α) :=
  (Set.toFinite {e : α × α | e.1 ∈ S ∧ G.Adj e.1 e.2}).toFinset
lemma subsetArcFinset_def [Finite α] (G : Digraph α) (S : Set α) :
    subsetArcFinset G S = (Set.toFinite {e : α × α | e.1 ∈ S ∧ G.Adj e.1 e.2}).toFinset := rfl
@[simp, grind =] theorem mem_subsetArcFinset_iff [Finite α] {G : Digraph α} {S : Set α}
    {e : α × α} : e ∈ subsetArcFinset G S ↔ e.1 ∈ S ∧ G.Adj e.1 e.2 := by simp [subsetArcFinset_def]

/-- Total weight of all arcs of `G` outgoing from vertices in `S`. -/
noncomputable def subsetWeight [Finite α] (v : α → α → ℝ) (G : Digraph α) (S : Set α) : ℝ :=
  ∑ e ∈ subsetArcFinset G S, v e.1 e.2
lemma subsetWeight_def [Finite α] (v : α → α → ℝ) (G : Digraph α) (S : Set α) :
    subsetWeight v G S = ∑ e ∈ subsetArcFinset G S, v e.1 e.2 := rfl

/-- Total weight of all arcs of `G`. -/
noncomputable def digraphWeight [Finite α] (v : α → α → ℝ) (G : Digraph α) : ℝ :=
  subsetWeight v G Set.univ
lemma digraphWeight_def [Finite α] (v : α → α → ℝ) (G : Digraph α) :
    digraphWeight v G = subsetWeight v G Set.univ := rfl

@[simp] theorem subsetWeight_empty [Finite α] (v : α → α → ℝ) (G : Digraph α) :
    subsetWeight v G ∅ = 0 := by
  have hemp : subsetArcFinset G ∅ = ∅ := by ext e; simp
  rw [subsetWeight_def, hemp, Finset.sum_empty]
@[simp] theorem subsetWeight_univ [Finite α] (v : α → α → ℝ) (G : Digraph α) :
    subsetWeight v G Set.univ = digraphWeight v G := rfl
@[simp] theorem subsetWeight_bot [Finite α] (v : α → α → ℝ) (S : Set α) :
    subsetWeight v (⊥ : Digraph α) S = 0 := by
  have hemp : subsetArcFinset (⊥ : Digraph α) S = ∅ := by ext e; simp
  rw [subsetWeight_def, hemp, Finset.sum_empty]
@[simp] theorem digraphWeight_bot [Finite α] (v : α → α → ℝ) :
    digraphWeight v (⊥ : Digraph α) = 0 := subsetWeight_bot v Set.univ

/-- `subsetWeight v G S` expressed as a finite sum over `subsetArcFinset G S`. -/
theorem subsetWeight_eq_sum [Finite α] (v : α → α → ℝ) (G : Digraph α) (S : Set α) :
    subsetWeight v G S = ∑ e ∈ subsetArcFinset G S, v e.1 e.2 := rfl
/-- `digraphWeight v G` expressed as a finite sum over `arcFinset G`. -/
theorem digraphWeight_eq_sum [Finite α] (v : α → α → ℝ) (G : Digraph α) :
    digraphWeight v G = ∑ e ∈ arcFinset G, v e.1 e.2 := by
  have heq : subsetArcFinset G Set.univ = arcFinset G := by ext e; simp
  rw [digraphWeight_def, subsetWeight_def, heq]

/-- Additivity of `subsetWeight` across disjoint vertex subsets. -/
theorem subsetWeight_union_of_disjoint [Finite α] (v : α → α → ℝ) (G : Digraph α) {S₁ S₂ : Set α}
    (hdisj : Disjoint S₁ S₂) :
    subsetWeight v G (S₁ ∪ S₂) = subsetWeight v G S₁ + subsetWeight v G S₂ := by
  classical
  have hunion : subsetArcFinset G (S₁ ∪ S₂) = subsetArcFinset G S₁ ∪ subsetArcFinset G S₂ := by
    ext e; simp [or_and_right]
  have hdisj' : Disjoint (subsetArcFinset G S₁) (subsetArcFinset G S₂) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp hdisj
      (mem_subsetArcFinset_iff.mp h₁).1 (mem_subsetArcFinset_iff.mp h₂).1
  rw [subsetWeight_def, subsetWeight_def, subsetWeight_def, hunion, Finset.sum_union hdisj']

/-- Set-difference identity for `subsetWeight` when `D ⊆ S`. -/
theorem subsetWeight_sdiff [Finite α] (v : α → α → ℝ) (G : Digraph α) {D S : Set α}
    (hDS : D ⊆ S) : subsetWeight v G (S \ D) = subsetWeight v G S - subsetWeight v G D := by
  have h := subsetWeight_union_of_disjoint v G (S₁ := S \ D) (S₂ := D) disjoint_sdiff_self_left
  rw [Set.sdiff_union_of_subset hDS] at h; linarith

/-- Complementary vertex subsets sum in weight to `digraphWeight v G`. -/
theorem subsetWeight_add_compl [Finite α] (v : α → α → ℝ) (G : Digraph α) (S : Set α) :
    subsetWeight v G S + subsetWeight v G Sᶜ = digraphWeight v G := by
  rw [← subsetWeight_union_of_disjoint v G disjoint_compl_right, Set.union_compl_self,
    subsetWeight_univ]

/-- `subsetWeight` depends only on outgoing arcs from `S`. -/
theorem subsetWeight_congr [Finite α] (v : α → α → ℝ) {G₁ G₂ : Digraph α} {S : Set α}
    (h : ∀ q ∈ S, ∀ p : α, G₁.Adj q p ↔ G₂.Adj q p) :
    subsetWeight v G₁ S = subsetWeight v G₂ S := by
  have heq : subsetArcFinset G₁ S = subsetArcFinset G₂ S := by
    ext ⟨q, p⟩; simp only [mem_subsetArcFinset_iff]; exact and_congr_right fun hq ↦ h q hq p
  rw [subsetWeight_def, subsetWeight_def, heq]

/-- `subsetWeight` depends only on arc weights along outgoing arcs from `S`. -/
theorem subsetWeight_congr_weight [Finite α] {v₁ v₂ : α → α → ℝ} {G : Digraph α} {S : Set α}
    (h : ∀ q ∈ S, ∀ p : α, G.Adj q p → v₁ q p = v₂ q p) :
    subsetWeight v₁ G S = subsetWeight v₂ G S :=
  Finset.sum_congr rfl fun ⟨q, p⟩ he ↦
    h q (mem_subsetArcFinset_iff.mp he).1 p (mem_subsetArcFinset_iff.mp he).2

/-- Decomposition of `subsetWeight` on a coerced `Finset` into singleton vertex weights. -/
theorem subsetWeight_coe_finset [Finite α] (v : α → α → ℝ) (G : Digraph α) (S : Finset α) :
    subsetWeight v G (S : Set α) = ∑ q ∈ S, subsetWeight v G {q} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint ({a} : Set α) (s : Set α) := by simpa using ha
    rw [Finset.coe_insert, ← Set.singleton_union, subsetWeight_union_of_disjoint v G hdisj,
      Finset.sum_insert ha, ih]

/-- A sink vertex contributes `0` singleton outgoing weight. -/
theorem subsetWeight_singleton_of_isSink [Finite α] (v : α → α → ℝ) {G : Digraph α} {q : α}
    (hq : G.IsSink q) : subsetWeight v G {q} = 0 := by
  have hemp : subsetArcFinset G {q} = ∅ := by
    ext ⟨a, b⟩; simp only [mem_subsetArcFinset_iff, Set.mem_singleton_iff, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl hab; exact hq b hab
  rw [subsetWeight_def, hemp, Finset.sum_empty]

/-- In an entering forest `F`, `F.Adj q p` implies `subsetWeight v F {q} = v q p`. -/
theorem IsInForest.subsetWeight_singleton_of_adj [Finite α] {F : Digraph α} (hF : IsInForest F)
    (v : α → α → ℝ) {q p : α} (hqp : F.Adj q p) : subsetWeight v F {q} = v q p := by
  have hsing : subsetArcFinset F {q} = {(q, p)} := by
    ext ⟨a, b⟩
    simp only [mem_subsetArcFinset_iff, Set.mem_singleton_iff, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl, hab⟩; exact ⟨rfl, hF.eq_of_adj_left hab hqp⟩,
      by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hqp⟩⟩
  rw [subsetWeight_def, hsing, Finset.sum_singleton]

/-- In a finite entering forest `F`, total weight equals the sum of root-tree weights. -/
theorem digraphWeight_eq_sum_inRoots [Fintype α] (v : α → α → ℝ) {F : Digraph α}
    (hF : IsInForest F) :
    digraphWeight v F = ∑ q ∈ inRoots F, subsetWeight v F (treeVerts F q) := by
  classical
  have hpart : ∀ s : Finset α, s ⊆ inRoots F →
      subsetWeight v F (⋃ q ∈ s, treeVerts F q) = ∑ q ∈ s, subsetWeight v F (treeVerts F q) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hsub
      have ha_root : a ∈ inRootSet F := mem_inRoots_iff.mp (hsub (Finset.mem_insert_self a t))
      have ht_sub : t ⊆ inRoots F := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      have hdisj : Disjoint (treeVerts F a) (⋃ q ∈ t, treeVerts F q) :=
        Set.disjoint_iUnion₂_right.mpr fun q hq ↦ hF.treeVerts_disjoint_of_ne ha_root
          (mem_inRoots_iff.mp (ht_sub hq)) (fun heq ↦ ha (heq ▸ hq))
      rw [Finset.set_biUnion_insert, subsetWeight_union_of_disjoint v F hdisj,
        Finset.sum_insert ha, ih ht_sub]
  have huniv : (⋃ q ∈ inRoots F, treeVerts F q) = Set.univ := by
    simpa only [mem_inRoots_iff, ← mem_inRootSet_iff] using hF.iUnion_treeVerts_inRootSet
  rw [← subsetWeight_univ, ← huniv]; exact hpart (inRoots F) Finset.Subset.rfl

/-- If `G.extBoundary S = ∅`, then `subsetWeight v G S` equals the weight of `G.induce S`. -/
theorem subsetWeight_eq_digraphWeight_induce [Finite α] (v : α → α → ℝ) {G : Digraph α}
    {S : Set α} (hS : G.extBoundary S = ∅) :
    subsetWeight v G S = digraphWeight (fun a b : S ↦ v a.1 b.1) (G.induce S) := by
  have hclosed : ∀ {q p : α}, q ∈ S → G.Adj q p → p ∈ S := fun hq hadj ↦ by
    by_contra hp
    have hmem : _ ∈ G.extBoundary S := ⟨⟨_, hq, hadj⟩, hp⟩; rw [hS] at hmem; exact hmem
  rw [subsetWeight_def, digraphWeight_eq_sum]
  refine (Finset.sum_bij (fun (e : S × S) _ ↦ (e.1.1, e.2.1))
    (fun e he ↦
      mem_subsetArcFinset_iff.mpr ⟨e.1.2, Digraph.induce_adj.mp (mem_arcFinset_iff.mp he)⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun ⟨q, p⟩ he ↦ let ⟨hq, hadj⟩ := mem_subsetArcFinset_iff.mp he
      ⟨(⟨q, hq⟩, ⟨p, hclosed hq hadj⟩), mem_arcFinset_iff.mpr (Digraph.induce_adj.mpr hadj), rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Every set of digraphs on a finite vertex type `β` is finite. -/
theorem finite_set_digraph {β : Type*} [Finite β] (A : Set (Digraph β)) : A.Finite := by
  have _ : Finite (Digraph β) :=
    Finite.of_equiv (β → β → Prop) ⟨fun r ↦ ⟨r⟩, Digraph.Adj, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Set.toFinite A

/-- Exact finite-set infimum in `WithTop ℝ` over `A : Set γ` (`∅` maps to `⊤`). -/
noncomputable def setInfWithTop {γ : Type*} {A : Set γ} (hA : A.Finite)
    (f : γ → WithTop ℝ) : WithTop ℝ := hA.toFinset.inf f
lemma setInfWithTop_def {γ : Type*} {A : Set γ} (hA : A.Finite) (f : γ → WithTop ℝ) :
    setInfWithTop hA f = hA.toFinset.inf f := rfl
theorem le_setInfWithTop_iff {γ : Type*} {A : Set γ} {hA : A.Finite} {f : γ → WithTop ℝ}
    {c : WithTop ℝ} : c ≤ setInfWithTop hA f ↔ ∀ x ∈ A, c ≤ f x := by simp [setInfWithTop_def]
/-- `setInfWithTop hA f` is bounded above by `f x` for all `x ∈ A`. -/
theorem setInfWithTop_le_of_mem {γ : Type*} {A : Set γ} (hA : A.Finite) (f : γ → WithTop ℝ)
    {x : γ} (hx : x ∈ A) : setInfWithTop hA f ≤ f x := Finset.inf_le (hA.mem_toFinset.mpr hx)
theorem setInfWithTop_eq_top_iff {γ : Type*} {A : Set γ} {hA : A.Finite} {f : γ → WithTop ℝ} :
    setInfWithTop hA f = ⊤ ↔ ∀ x ∈ A, f x = ⊤ := by simp [setInfWithTop_def]
theorem setInfWithTop_coe_eq_top_iff {γ : Type*} {A : Set γ} {hA : A.Finite} {g : γ → ℝ} :
    setInfWithTop hA (fun x ↦ (g x : WithTop ℝ)) = ⊤ ↔ A = ∅ := by
  rw [setInfWithTop_eq_top_iff, Set.eq_empty_iff_forall_notMem]
  simp only [WithTop.coe_ne_top, imp_false]
/-- On a nonempty finite set `A`, `setInfWithTop hA f` is attained on `A`. -/
theorem exists_mem_eq_setInfWithTop_of_nonempty {γ : Type*} {A : Set γ} (hA : A.Finite)
    (f : γ → WithTop ℝ) (hne : A.Nonempty) : ∃ x ∈ A, f x = setInfWithTop hA f :=
  let ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf hA.toFinset (hA.toFinset_nonempty.mpr hne) f
  ⟨x, hA.mem_toFinset.mp hx, hmin.symm⟩
/-- Whenever `setInfWithTop hA f < ⊤`, `setInfWithTop hA f` is attained on `A`. -/
theorem exists_mem_eq_setInfWithTop_of_lt_top {γ : Type*} {A : Set γ} (hA : A.Finite)
    (f : γ → WithTop ℝ) (hlt : setInfWithTop hA f < ⊤) : ∃ x ∈ A, f x = setInfWithTop hA f := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [setInfWithTop_def] at hlt
  · exact exists_mem_eq_setInfWithTop_of_nonempty hA f hne

/-- Subtract a finite real number `b : ℝ` from `a : WithTop ℝ` (`⊤ - b = ⊤`,
`↑x - b = ↑(x - b)`). -/
def subReal (a : WithTop ℝ) (b : ℝ) : WithTop ℝ := a.map (· - b)
lemma subReal_def (a : WithTop ℝ) (b : ℝ) : subReal a b = a.map (· - b) := rfl
@[simp, grind =] theorem subReal_top (b : ℝ) : subReal ⊤ b = ⊤ := rfl
@[simp, grind =] theorem subReal_coe (x b : ℝ) :
    subReal (x : WithTop ℝ) b = ((x - b : ℝ) : WithTop ℝ) := rfl
@[simp] theorem subReal_zero (a : WithTop ℝ) : subReal a 0 = a := by
  cases a with | top => rfl | coe x => exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (sub_zero x)
@[simp] theorem subReal_eq_top_iff {a : WithTop ℝ} {b : ℝ} : subReal a b = ⊤ ↔ a = ⊤ := by
  cases a with
  | top => simp only [subReal_top]
  | coe _ =>
    rw [subReal_coe]
    exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩
@[simp] theorem subReal_lt_top_iff {a : WithTop ℝ} {b : ℝ} : subReal a b < ⊤ ↔ a < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, subReal_eq_top_iff]
@[simp] theorem subReal_le_subReal_iff {a₁ a₂ : WithTop ℝ} {b : ℝ} :
    subReal a₁ b ≤ subReal a₂ b ↔ a₁ ≤ a₂ := by
  cases a₁ with
  | top => cases a₂ with
    | top => simp only [subReal_top, le_refl]
    | coe _ =>
      rw [subReal_top, subReal_coe, top_le_iff, top_le_iff]
      exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩
  | coe _ => cases a₂ with
    | top => simp only [subReal_coe, subReal_top, le_top]
    | coe _ =>
      rw [subReal_coe, subReal_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact sub_le_sub_iff_right b
@[simp] theorem subReal_lt_subReal_iff {a₁ a₂ : WithTop ℝ} {b : ℝ} :
    subReal a₁ b < subReal a₂ b ↔ a₁ < a₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, subReal_le_subReal_iff, subReal_le_subReal_iff]
/-- Subtracting a fixed real constant is injective on `WithTop ℝ`. -/
theorem subReal_inj_left {a₁ a₂ : WithTop ℝ} {b : ℝ} :
    subReal a₁ b = subReal a₂ b ↔ a₁ = a₂ := by
  rw [le_antisymm_iff, subReal_le_subReal_iff, subReal_le_subReal_iff, le_antisymm_iff]
theorem coe_le_subReal_iff {x : ℝ} {a : WithTop ℝ} {b : ℝ} :
    (x : WithTop ℝ) ≤ subReal a b ↔ ((x + b : ℝ) : WithTop ℝ) ≤ a := by
  cases a with
  | top => simp only [subReal_top, le_top]
  | coe _ =>
    rw [subReal_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem subReal_le_coe_iff {a : WithTop ℝ} {b x : ℝ} :
    subReal a b ≤ (x : WithTop ℝ) ↔ a ≤ ((x + b : ℝ) : WithTop ℝ) := by
  cases a with
  | top =>
    rw [subReal_top, top_le_iff, top_le_iff]
    exact ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun h ↦ (WithTop.coe_ne_top h).elim⟩
  | coe _ =>
    rw [subReal_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem subReal_eq_coe_iff {a : WithTop ℝ} {b x : ℝ} :
    subReal a b = (x : WithTop ℝ) ↔ a = ((x + b : ℝ) : WithTop ℝ) := by
  rw [le_antisymm_iff, subReal_le_coe_iff, coe_le_subReal_iff, le_antisymm_iff]
/-- Iterated `subReal` adds the subtracted real constants. -/
theorem subReal_subReal (a : WithTop ℝ) (b₁ b₂ : ℝ) :
    subReal (subReal a b₁) b₂ = subReal a (b₁ + b₂) := by
  cases a with
  | top => rfl
  | coe x => exact congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) (sub_sub x b₁ b₂)

/-- The set of spanning entering forests of `V` consisting of `k` trees (roots). -/
def spanningForests [Fintype α] (V : Digraph α) (k : ℕ) : Set (Digraph α) :=
  {F | F ≤ V ∧ IsInForest F ∧ (inRoots F).card = k}
lemma spanningForests_def [Fintype α] (V : Digraph α) (k : ℕ) :
    spanningForests V k = {F | F ≤ V ∧ IsInForest F ∧ (inRoots F).card = k} := rfl
@[simp, grind =] theorem mem_spanningForests_iff [Fintype α] {V F : Digraph α} {k : ℕ} :
    F ∈ spanningForests V k ↔ F ≤ V ∧ IsInForest F ∧ (inRoots F).card = k := .rfl

/-- Minimum total weight in `WithTop ℝ` among all `F ∈ spanningForests V k` (`⊤` when none
exist). -/
noncomputable def minForestWeight [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ) :
    WithTop ℝ :=
  setInfWithTop (finite_set_digraph (spanningForests V k)) fun F ↦ (digraphWeight v F : WithTop ℝ)
lemma minForestWeight_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ) :
    minForestWeight V v k = setInfWithTop (finite_set_digraph (spanningForests V k))
      fun F ↦ (digraphWeight v F : WithTop ℝ) := rfl

/-- The subset of `spanningForests V k` attaining the minimum weight `minForestWeight V v k`. -/
def minSpanningForests [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ) : Set (Digraph α) :=
  {F ∈ spanningForests V k | (digraphWeight v F : WithTop ℝ) = minForestWeight V v k}
lemma minSpanningForests_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (k : ℕ) :
    minSpanningForests V v k =
      {F ∈ spanningForests V k | (digraphWeight v F : WithTop ℝ) = minForestWeight V v k} := rfl
@[simp, grind =] theorem mem_minSpanningForests_iff [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} :
    F ∈ minSpanningForests V v k ↔
      F ∈ spanningForests V k ∧ (digraphWeight v F : WithTop ℝ) = minForestWeight V v k := .rfl

/-- Every `F ∈ spanningForests V k` has weight at least `minForestWeight V v k`. -/
theorem minForestWeight_le_of_mem [Fintype α] {V F : Digraph α} (v : α → α → ℝ) {k : ℕ}
    (hF : F ∈ spanningForests V k) :
    minForestWeight V v k ≤ (digraphWeight v F : WithTop ℝ) := setInfWithTop_le_of_mem _ _ hF
theorem le_minForestWeight_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ}
    {c : WithTop ℝ} :
    c ≤ minForestWeight V v k ↔
      ∀ F ∈ spanningForests V k, c ≤ (digraphWeight v F : WithTop ℝ) := le_setInfWithTop_iff
theorem minForestWeight_eq_top_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ} :
    minForestWeight V v k = ⊤ ↔ spanningForests V k = ∅ := setInfWithTop_coe_eq_top_iff

theorem mem_minSpanningForests_iff_forall_le [Fintype α] {V F : Digraph α} {v : α → α → ℝ}
    {k : ℕ} :
    F ∈ minSpanningForests V v k ↔
      F ∈ spanningForests V k ∧
        ∀ F' ∈ spanningForests V k, digraphWeight v F ≤ digraphWeight v F' := by
  rw [mem_minSpanningForests_iff]
  refine and_congr_right fun hF ↦ ?_
  rw [le_antisymm_iff, le_minForestWeight_iff]
  simp only [minForestWeight_le_of_mem v hF, and_true, WithTop.coe_le_coe]

theorem nonempty_minSpanningForests_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {k : ℕ} :
    (minSpanningForests V v k).Nonempty ↔ (spanningForests V k).Nonempty :=
  ⟨fun ⟨F, hF, _⟩ ↦ ⟨F, hF⟩, fun hne ↦
    let ⟨F, hF, hmin⟩ := exists_mem_eq_setInfWithTop_of_nonempty
      (finite_set_digraph (spanningForests V k)) (fun F ↦ (digraphWeight v F : WithTop ℝ)) hne
    ⟨F, hF, hmin⟩⟩

/-- On a nonempty finite vertex type, there are no spanning entering forests with `0` roots. -/
@[simp] theorem spanningForests_zero_eq_empty [Fintype α] [Nonempty α] (V : Digraph α) :
    spanningForests V 0 = ∅ := by
  ext F; simp only [mem_spanningForests_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ hF ↦ (hF.card_inRoots_pos).ne'
/-- On a nonempty finite vertex type, `minForestWeight V v 0 = ⊤`. -/
@[simp] theorem minForestWeight_zero [Fintype α] [Nonempty α] (V : Digraph α) (v : α → α → ℝ) :
    minForestWeight V v 0 = ⊤ := minForestWeight_eq_top_iff.mpr (spanningForests_zero_eq_empty V)

/-- For `k = Fintype.card α`, `spanningForests V k` consists solely of `⊥`. -/
@[simp] theorem spanningForests_card_univ [Fintype α] (V : Digraph α) :
    spanningForests V (Fintype.card α) = {⊥} := by
  ext F; simp only [mem_spanningForests_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hF, hcard⟩ ↦ ?_, by rintro rfl; simp⟩
  have harc := hF.arcCount_add_card_inRoots; rw [hcard] at harc
  exact Digraph.arcCount_eq_zero_iff.mp (by omega)

/-- For `k = Fintype.card α`, `minForestWeight V v k = 0`. -/
@[simp] theorem minForestWeight_card_univ [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    minForestWeight V v (Fintype.card α) = 0 := by
  refine le_antisymm ?_ (le_minForestWeight_iff.mpr fun F hF ↦ ?_)
  · simpa using minForestWeight_le_of_mem v (F := ⊥) (by simp)
  · have hbot : F = ⊥ := by simpa using hF
    subst hbot; simp

/-- For `k = Fintype.card α`, `minSpanningForests V v k = {⊥}`. -/
@[simp] theorem minSpanningForests_card_univ [Fintype α] (V : Digraph α) (v : α → α → ℝ) :
    minSpanningForests V v (Fintype.card α) = {⊥} := by
  ext F; simp only [mem_minSpanningForests_iff, spanningForests_card_univ, Set.mem_singleton_iff,
    minForestWeight_card_univ]
  exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by simp⟩⟩

private def singleArcDigraph (q p : α) : Digraph α where Adj x y := x = q ∧ y = p

private lemma isInForest_singleArcDigraph {q p : α} (hne : q ≠ p) :
    IsInForest (singleArcDigraph q p) := by
  refine ⟨fun x hxx ↦ ?_, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
  have hstep : ∀ {a b : α}, TransGen (singleArcDigraph q p).Adj a b → a = q ∧ b = p := by
    intro a b ht; induction ht with
    | single h => exact h
    | tail _ h ih => exact (hne (h.1.symm.trans ih.2)).elim
  obtain ⟨rfl, hp⟩ := hstep hxx; exact hne hp

/-- For a loopless digraph `V` on a finite nonempty vertex type, the `(N - 1)`-tree minimum forest
weight equals `(arcFinset V).inf (fun e ↦ (v e.1 e.2 : WithTop ℝ))`. -/
theorem minForestWeight_card_univ_sub_one [Fintype α] [Nonempty α] {V : Digraph α}
    (hV : V.IsLoopless) (v : α → α → ℝ) :
    minForestWeight V v (Fintype.card α - 1) =
      (arcFinset V).inf fun e ↦ (v e.1 e.2 : WithTop ℝ) := by
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
  apply le_antisymm
  · rw [Finset.le_inf_iff]; rintro ⟨q, p⟩ he
    have hqp : V.Adj q p := mem_arcFinset_iff.mp he
    let F := singleArcDigraph q p
    have hF_in : IsInForest F := isInForest_singleArcDigraph (hV.ne_of_adj hqp)
    have harcF : arcFinset F = {(q, p)} := by ext ⟨x, y⟩; simp [F, singleArcDigraph]
    have hcountF : F.arcCount = 1 := by rw [← card_arcFinset, harcF, Finset.card_singleton]
    have hrootsF : (inRoots F).card = Fintype.card α - 1 := by
      have := hF_in.arcCount_add_card_inRoots; omega
    have hmem : F ∈ spanningForests V (Fintype.card α - 1) :=
      ⟨by rintro x y ⟨rfl, rfl⟩; exact hqp, hF_in, hrootsF⟩
    have hwF : digraphWeight v F = v q p := by
      rw [digraphWeight_eq_sum, harcF, Finset.sum_singleton]
    exact hwF ▸ minForestWeight_le_of_mem v hmem
  · rw [le_minForestWeight_iff]; rintro F ⟨hFV, hF_in, hrootsF⟩
    have hcountF : F.arcCount = 1 := by have := hF_in.arcCount_add_card_inRoots; omega
    rw [← card_arcFinset, Finset.card_eq_one] at hcountF
    obtain ⟨e, heF⟩ := hcountF
    have he_adj : F.Adj e.1 e.2 := mem_arcFinset_iff.mp (heF ▸ Finset.mem_singleton_self e)
    have hwF : digraphWeight v F = v e.1 e.2 := by
      rw [digraphWeight_eq_sum, heF, Finset.sum_singleton]
    rw [hwF]; exact Finset.inf_le (mem_arcFinset_iff.mpr (hFV he_adj))

end WeightsAndForestClasses

section ArcReplacement
variable {α : Type*}

/-- The digraph obtained from `F` by replacing all arcs outgoing from vertices in `S` with the arcs
outgoing from the same vertices in `G`. -/
def arcReplace (F G : Digraph α) (S : Set α) : Digraph α where
  Adj q p := (q ∈ S ∧ G.Adj q p) ∨ (q ∉ S ∧ F.Adj q p)
lemma arcReplace_def (F G : Digraph α) (S : Set α) :
    arcReplace F G S = ⟨fun q p ↦ (q ∈ S ∧ G.Adj q p) ∨ (q ∉ S ∧ F.Adj q p)⟩ := rfl
@[simp, grind =] theorem arcReplace_adj (F G : Digraph α) (S : Set α) (q p : α) :
    (arcReplace F G S).Adj q p ↔ (q ∈ S ∧ G.Adj q p) ∨ (q ∉ S ∧ F.Adj q p) := .rfl
/-- From `q ∈ S`, outgoing arcs of `arcReplace F G S` coincide with those of `G`. -/
theorem arcReplace_adj_of_mem {F G : Digraph α} {S : Set α} {q : α} (hq : q ∈ S) (p : α) :
    (arcReplace F G S).Adj q p ↔ G.Adj q p := by simp [hq]
/-- From `q ∉ S`, outgoing arcs of `arcReplace F G S` coincide with those of `F`. -/
theorem arcReplace_adj_of_notMem {F G : Digraph α} {S : Set α} {q : α} (hq : q ∉ S) (p : α) :
    (arcReplace F G S).Adj q p ↔ F.Adj q p := by simp [hq]

@[simp] theorem arcReplace_empty (F G : Digraph α) : arcReplace F G ∅ = F := by ext q p; simp
@[simp] theorem arcReplace_univ (F G : Digraph α) : arcReplace F G Set.univ = G := by ext q p; simp
@[simp] theorem arcReplace_self (F : Digraph α) (S : Set α) : arcReplace F F S = F := by
  ext q p; by_cases hq : q ∈ S <;> simp [hq]
/-- Replacing outgoing arcs on `Sᶜ` swaps `F` and `G`. -/
theorem arcReplace_compl (F G : Digraph α) (S : Set α) :
    arcReplace F G Sᶜ = arcReplace G F S := by ext q p; by_cases hq : q ∈ S <;> simp [hq]

/-- If `F ≤ V` and `G ≤ V`, then `arcReplace F G S ≤ V`. -/
theorem arcReplace_le {F G V : Digraph α} {S : Set α} (hF : F ≤ V) (hG : G ≤ V) :
    arcReplace F G S ≤ V := by rintro q p (⟨_, h⟩ | ⟨_, h⟩); exacts [hG h, hF h]
/-- `arcReplace ⊥ H S` is a spanning subdigraph of `H`. -/
theorem arcReplace_bot_left_le (H : Digraph α) (S : Set α) : arcReplace ⊥ H S ≤ H := by
  rintro q p (⟨_, h⟩ | ⟨_, h⟩); exacts [h, h.elim]
/-- Replacing on `D ⊆ Y` from `arcReplace F H Y` agrees with `arcReplace F H D`. -/
theorem arcReplace_arcReplace_of_subset (F H : Digraph α) {D Y : Set α} (hDY : D ⊆ Y) :
    arcReplace F (arcReplace F H Y) D = arcReplace F H D := by
  ext q p; by_cases hD : q ∈ D
  · simp [hD, hDY hD]
  · simp [hD]

@[simp] theorem induce_arcReplace_self (F H : Digraph α) (S : Set α) :
    (arcReplace F H S).induce S = H.induce S := by ext a b; simp [a.2]
/-- On `T` disjoint from `S`, `(arcReplace F H S).induce T = F.induce T`. -/
theorem induce_arcReplace_of_disjoint (F H : Digraph α) {T S : Set α} (hTS : Disjoint T S) :
    (arcReplace F H S).induce T = F.induce T := by ext a b; simp [Set.disjoint_left.mp hTS a.2]

/-- Root-set decomposition of `arcReplace F G S` inside and outside `S`. -/
theorem inRootSet_arcReplace (F G : Digraph α) (S : Set α) :
    inRootSet (arcReplace F G S) = (inRootSet G ∩ S) ∪ (inRootSet F \ S) := by
  ext q; by_cases hq : q ∈ S <;> simp [inRootSet_def, Digraph.isSink_iff, hq]

/-- On `T ⊆ S`, `subsetWeight` of `arcReplace F G S` agrees with `subsetWeight` of `G`. -/
theorem subsetWeight_arcReplace_of_subset [Finite α] (v : α → α → ℝ) (F G : Digraph α)
    {T S : Set α} (hTS : T ⊆ S) :
    subsetWeight v (arcReplace F G S) T = subsetWeight v G T :=
  subsetWeight_congr v fun _ hq p ↦ arcReplace_adj_of_mem (hTS hq) p
@[simp] theorem subsetWeight_arcReplace_self [Finite α] (v : α → α → ℝ) (F G : Digraph α)
    (S : Set α) : subsetWeight v (arcReplace F G S) S = subsetWeight v G S :=
  subsetWeight_arcReplace_of_subset v F G Set.Subset.rfl
/-- On `T` disjoint from `S`, `subsetWeight` of `arcReplace F G S` agrees with `F`. -/
theorem subsetWeight_arcReplace_of_disjoint [Finite α] (v : α → α → ℝ) (F G : Digraph α)
    {T S : Set α} (hTS : Disjoint T S) :
    subsetWeight v (arcReplace F G S) T = subsetWeight v F T :=
  subsetWeight_congr v fun _ hq p ↦ arcReplace_adj_of_notMem (Set.disjoint_left.mp hTS hq) p

/-- Total weight decomposition of `arcReplace F G S` into `S` and `Sᶜ`. -/
theorem digraphWeight_arcReplace [Finite α] (v : α → α → ℝ) (F G : Digraph α) (S : Set α) :
    digraphWeight v (arcReplace F G S) = subsetWeight v G S + subsetWeight v F Sᶜ := by
  rw [← subsetWeight_add_compl v (arcReplace F G S) S, subsetWeight_arcReplace_self,
    subsetWeight_arcReplace_of_disjoint v F G disjoint_compl_left]
/-- Modular weight conservation for complementary arc replacements. -/
theorem digraphWeight_arcReplace_add_symm [Finite α] (v : α → α → ℝ) (F G : Digraph α)
    (S : Set α) :
    digraphWeight v (arcReplace F G S) + digraphWeight v (arcReplace G F S) =
      digraphWeight v F + digraphWeight v G := by
  rw [digraphWeight_arcReplace, digraphWeight_arcReplace, ← subsetWeight_add_compl v F S,
    ← subsetWeight_add_compl v G S]; ring

private lemma eq_of_adj_left_arcReplace {F G : Digraph α} (hF : IsInForest F) (hG : IsInForest G)
    (S : Set α) {u v₁ v₂ : α} (h₁ : (arcReplace F G S).Adj u v₁)
    (h₂ : (arcReplace F G S).Adj u v₂) : v₁ = v₂ := by
  by_cases hu : u ∈ S
  · exact hG.eq_of_adj_left ((arcReplace_adj_of_mem hu v₁).mp h₁)
      ((arcReplace_adj_of_mem hu v₂).mp h₂)
  · exact hF.eq_of_adj_left ((arcReplace_adj_of_notMem hu v₁).mp h₁)
      ((arcReplace_adj_of_notMem hu v₂).mp h₂)

private lemma isAcyclic_arcReplace_of_empty_inBoundary {F G : Digraph α} (hF : F.IsAcyclic)
    (hG : G.IsAcyclic) {S : Set α} (hin : F.reverse.extBoundary S = ∅) :
    (arcReplace F G S).IsAcyclic := by
  let R := arcReplace F G S
  have hout_step : ∀ {a b : α}, a ∉ S → R.Adj a b → F.Adj a b ∧ b ∉ S := fun ha hab ↦
    let hFab := (arcReplace_adj_of_notMem ha _).mp hab
    ⟨hFab, fun hb ↦ by
      have hmem : _ ∈ F.reverse.extBoundary S := ⟨⟨_, hb, hFab⟩, ha⟩; rw [hin] at hmem; exact hmem⟩
  have hout_trans : ∀ {a b : α}, a ∉ S → TransGen R.Adj a b → TransGen F.Adj a b ∧ b ∉ S := by
    intro a b ha ht; induction ht with
    | single hab => obtain ⟨hFab, hb⟩ := hout_step ha hab; exact ⟨.single hFab, hb⟩
    | tail _ hcb ih =>
      obtain ⟨hFac, hc⟩ := ih; obtain ⟨hFcb, hb⟩ := hout_step hc hcb; exact ⟨hFac.tail hFcb, hb⟩
  intro v hvv
  by_cases hvS : v ∈ S
  · have hallS : ∀ x, ReflTransGen R.Adj x v → x ∈ S := fun x hxv ↦ by
      rcases reflTransGen_iff_eq_or_transGen.mp hxv with rfl | ht
      · exact hvS
      · by_contra hxS; exact (hout_trans hxS ht).2 hvS
    have hin_trans : ∀ {a : α}, TransGen R.Adj a v → TransGen G.Adj a v := by
      intro a ht; induction ht using TransGen.head_induction_on with
      | @single x hxv => exact .single ((arcReplace_adj_of_mem (hallS x (.single hxv)) v).mp hxv)
      | @head x z hxz hzv ih' =>
        exact TransGen.head
          ((arcReplace_adj_of_mem (hallS x (ReflTransGen.head hxz hzv.to_reflTransGen)) z).mp hxz)
          ih'
    exact hG v (hin_trans hvv)
  · exact hF v (hout_trans hvS hvv).1

/-- If `F` and `G` are entering forests on the same vertex type with weakly connected components
`CF` and `CG`, `D ⊆ CF.carrier ∩ CG.carrier`, no arc of `G` enters `D` from outside `D`, and every
arc of `G` leaving `D` enters `CG.carrier \ CF.carrier`, then both `arcReplace F G D` and
`arcReplace G F D` are entering forests. -/
theorem isInForest_arcReplace_of_wcc {F G : Digraph α} (hF : IsInForest F) (hG : IsInForest G)
    {CF : F.WCC} {CG : G.WCC} {D : Set α} (hD : D ⊆ CF.carrier ∩ CG.carrier)
    (hin : G.reverse.extBoundary D = ∅) (hout : G.extBoundary D ⊆ CG.carrier \ CF.carrier) :
    IsInForest (arcReplace F G D) ∧ IsInForest (arcReplace G F D) := by
  have hDCF : D ⊆ CF.carrier := fun x hx ↦ (hD hx).1
  refine ⟨⟨?_, fun u v₁ v₂ ↦ eq_of_adj_left_arcReplace hF hG D⟩,
    ⟨isAcyclic_arcReplace_of_empty_inBoundary hG.isAcyclic hF.isAcyclic hin,
      fun u v₁ v₂ ↦ eq_of_adj_left_arcReplace hG hF D⟩⟩
  let R₁ := arcReplace F G D
  have hout_step : ∀ {a b : α}, a ∉ CF.carrier → R₁.Adj a b → F.Adj a b ∧ b ∉ CF.carrier :=
    fun ha hab ↦
      let hFab := (arcReplace_adj_of_notMem (fun h ↦ ha (hDCF h)) _).mp hab
      ⟨hFab, fun hb ↦ ha (Digraph.WCC.mem_carrier_of_adj_right hb hFab)⟩
  have hout_trans : ∀ {a b : α}, a ∉ CF.carrier → TransGen R₁.Adj a b →
      TransGen F.Adj a b ∧ b ∉ CF.carrier := by
    intro a b ha ht; induction ht with
    | single hab => obtain ⟨hFab, hb⟩ := hout_step ha hab; exact ⟨.single hFab, hb⟩
    | tail _ hcb ih =>
      obtain ⟨hFac, hc⟩ := ih; obtain ⟨hFcb, hb⟩ := hout_step hc hcb; exact ⟨hFac.tail hFcb, hb⟩
  have hmem_CF : ∀ {a y : α}, ReflTransGen R₁.Adj a y → y ∈ CF.carrier → a ∈ CF.carrier :=
    fun hay hy ↦ by
      rcases reflTransGen_iff_eq_or_transGen.mp hay with rfl | ht
      · exact hy
      · by_contra ha; exact (hout_trans ha ht).2 hy
  have hinD_reach : ∀ {a y : α}, ReflTransGen R₁.Adj a y → a ∈ D → y ∈ CF.carrier →
      y ∈ D ∧ ReflTransGen G.Adj a y := by
    intro a y hay; induction hay using ReflTransGen.head_induction_on with
    | refl => exact fun haD _ ↦ ⟨haD, .refl⟩
    | @head x z hxz hzy ih =>
      intro hxD hy
      have hzCF : z ∈ CF.carrier := hmem_CF hzy hy
      have hGxz : G.Adj x z := (arcReplace_adj_of_mem hxD z).mp hxz
      have hzD : z ∈ D := by by_contra hzNotD; exact (hout ⟨⟨x, hxD, hGxz⟩, hzNotD⟩).2 hzCF
      obtain ⟨hyD, hGzy⟩ := ih hzD hy; exact ⟨hyD, ReflTransGen.head hGxz hGzy⟩
  intro v hvv
  by_cases hvCF : v ∈ CF.carrier
  · by_cases hvD : v ∈ D
    · obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hvv
      have hwCF : w ∈ CF.carrier := hmem_CF hwv hvCF
      have hGvw : G.Adj v w := (arcReplace_adj_of_mem hvD w).mp hvw
      have hwD : w ∈ D := by by_contra hwNotD; exact (hout ⟨⟨v, hvD, hGvw⟩, hwNotD⟩).2 hwCF
      exact hG.isAcyclic v (TransGen.head' hGvw (hinD_reach hwv hwD hvCF).2)
    · have hnoD : ∀ x, ReflTransGen R₁.Adj x v → x ∉ D :=
        fun x hxv hxD ↦ hvD (hinD_reach hxv hxD hvCF).1
      have hnotD_trans : ∀ {a : α}, TransGen R₁.Adj a v → TransGen F.Adj a v := by
        intro a ht; induction ht using TransGen.head_induction_on with
        | @single x hxv =>
          exact .single ((arcReplace_adj_of_notMem (hnoD x (.single hxv)) v).mp hxv)
        | @head x z hxz hzv ih' =>
          exact TransGen.head
            ((arcReplace_adj_of_notMem (hnoD x (ReflTransGen.head hxz hzv.to_reflTransGen)) z).mp
              hxz) ih'
      exact hF.isAcyclic v (hnotD_trans hvv)
  · exact hF.isAcyclic v (hout_trans hvCF hvv).1

/-- Component-tree specialization of `isInForest_arcReplace_of_wcc` for `treeVerts F rF` and
`treeVerts G rG`. -/
theorem isInForest_arcReplace_of_treeVerts {F G : Digraph α} (hF : IsInForest F)
    (hG : IsInForest G) {rF rG : α} {D : Set α} (hD : D ⊆ treeVerts F rF ∩ treeVerts G rG)
    (hin : G.reverse.extBoundary D = ∅)
    (hout : G.extBoundary D ⊆ treeVerts G rG \ treeVerts F rF) :
    IsInForest (arcReplace F G D) ∧ IsInForest (arcReplace G F D) :=
  isInForest_arcReplace_of_wcc hF hG hD hin hout

/-- Optimality of complementary arc replacements between `minSpanningForests V v (k + 1)` and
`minSpanningForests V v k`. -/
theorem mem_minSpanningForests_arcReplace [Fintype α] {V F G : Digraph α} {v : α → α → ℝ}
    {k : ℕ} {D : Set α} (hF : F ∈ minSpanningForests V v (k + 1))
    (hG : G ∈ minSpanningForests V v k) (hFG : arcReplace F G D ∈ spanningForests V k)
    (hGF : arcReplace G F D ∈ spanningForests V (k + 1)) :
    arcReplace F G D ∈ minSpanningForests V v k ∧
      arcReplace G F D ∈ minSpanningForests V v (k + 1) := by
  have hFle := (mem_minSpanningForests_iff_forall_le.mp hF).2 _ hGF
  have hGle := (mem_minSpanningForests_iff_forall_le.mp hG).2 _ hFG
  have hsum := digraphWeight_arcReplace_add_symm v F G D
  have hFG_eq : digraphWeight v (arcReplace F G D) = digraphWeight v G := by linarith
  have hGF_eq : digraphWeight v (arcReplace G F D) = digraphWeight v F := by linarith
  exact ⟨⟨hFG, by rw [hFG_eq, (mem_minSpanningForests_iff.mp hG).2]⟩,
    ⟨hGF, by rw [hGF_eq, (mem_minSpanningForests_iff.mp hF).2]⟩⟩

end ArcReplacement

section SubsetMinima
variable {α : Type*}

/-- Spanning entering trees on the vertex subset `S` in `V.induce S` rooted at `q`. -/
def rootedTreesOn (V : Digraph α) (S : Set α) (q : α) : Set (Digraph S) :=
  {T | T ≤ V.induce S ∧ ∃ hq : q ∈ S, IsInTreeRootedAt T ⟨q, hq⟩}
lemma rootedTreesOn_def (V : Digraph α) (S : Set α) (q : α) :
    rootedTreesOn V S q = {T | T ≤ V.induce S ∧ ∃ hq : q ∈ S, IsInTreeRootedAt T ⟨q, hq⟩} := rfl
@[simp, grind =] theorem mem_rootedTreesOn_iff {V : Digraph α} {S : Set α} {q : α}
    {T : Digraph S} :
    T ∈ rootedTreesOn V S q ↔ T ≤ V.induce S ∧ ∃ hq : q ∈ S, IsInTreeRootedAt T ⟨q, hq⟩ := .rfl

/-- Minimum weight among all trees in `rootedTreesOn V S q` (`⊤` when none exist). -/
noncomputable def treeMinRooted [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) (q : α) :
    WithTop ℝ :=
  setInfWithTop (finite_set_digraph (rootedTreesOn V S q))
    fun T ↦ (digraphWeight (fun a b : S ↦ v a.1 b.1) T : WithTop ℝ)
lemma treeMinRooted_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) (q : α) :
    treeMinRooted V v S q = setInfWithTop (finite_set_digraph (rootedTreesOn V S q))
      fun T ↦ (digraphWeight (fun a b : S ↦ v a.1 b.1) T : WithTop ℝ) := rfl
theorem le_treeMinRooted_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} {q : α}
    {c : WithTop ℝ} : c ≤ treeMinRooted V v S q ↔
      ∀ T ∈ rootedTreesOn V S q, c ≤ (digraphWeight (fun a b : S ↦ v a.1 b.1) T : WithTop ℝ) :=
  le_setInfWithTop_iff
/-- Every `T ∈ rootedTreesOn V S q` has weight at least `treeMinRooted V v S q`. -/
theorem treeMinRooted_le_of_mem [Finite α] {V : Digraph α} (v : α → α → ℝ) {S : Set α} {q : α}
    {T : Digraph S} (hT : T ∈ rootedTreesOn V S q) :
    treeMinRooted V v S q ≤ (digraphWeight (fun a b : S ↦ v a.1 b.1) T : WithTop ℝ) :=
  setInfWithTop_le_of_mem _ _ hT
theorem treeMinRooted_eq_top_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α}
    {q : α} : treeMinRooted V v S q = ⊤ ↔ rootedTreesOn V S q = ∅ := setInfWithTop_coe_eq_top_iff
/-- Attainment of `treeMinRooted` whenever `treeMinRooted V v S q < ⊤`. -/
theorem exists_mem_rootedTreesOn_eq_treeMinRooted [Finite α] {V : Digraph α} {v : α → α → ℝ}
    {S : Set α} {q : α} (hlt : treeMinRooted V v S q < ⊤) :
    ∃ T ∈ rootedTreesOn V S q,
      (digraphWeight (fun a b : S ↦ v a.1 b.1) T : WithTop ℝ) = treeMinRooted V v S q :=
  exists_mem_eq_setInfWithTop_of_lt_top _ _ hlt

/-- Unrooted minimum tree weight on `S`, taking the infimum of `treeMinRooted V v S q` over
`q ∈ S`. -/
noncomputable def treeMin [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) : WithTop ℝ :=
  setInfWithTop (Set.toFinite S) fun q ↦ treeMinRooted V v S q
lemma treeMin_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    treeMin V v S = setInfWithTop (Set.toFinite S) fun q ↦ treeMinRooted V v S q := rfl
theorem le_treeMin_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} {c : WithTop ℝ} :
    c ≤ treeMin V v S ↔ ∀ q ∈ S, c ≤ treeMinRooted V v S q := le_setInfWithTop_iff
/-- For `q ∈ S`, `treeMin V v S ≤ treeMinRooted V v S q`. -/
theorem treeMin_le_treeMinRooted [Finite α] (V : Digraph α) (v : α → α → ℝ) {S : Set α} {q : α}
    (hq : q ∈ S) : treeMin V v S ≤ treeMinRooted V v S q := setInfWithTop_le_of_mem _ _ hq
@[simp] theorem treeMin_empty [Finite α] (V : Digraph α) (v : α → α → ℝ) :
    treeMin V v ∅ = ⊤ := by simp [treeMin_def, setInfWithTop_def]

/-- Spanning entering forests of `V` whose intersection of roots with `S` is `{q}`. -/
def forestsOneRootIn (V : Digraph α) (S : Set α) (q : α) : Set (Digraph α) :=
  {F | F ≤ V ∧ IsInForest F ∧ inRootSet F ∩ S = {q}}
lemma forestsOneRootIn_def (V : Digraph α) (S : Set α) (q : α) :
    forestsOneRootIn V S q = {F | F ≤ V ∧ IsInForest F ∧ inRootSet F ∩ S = {q}} := rfl
@[simp, grind =] theorem mem_forestsOneRootIn_iff {V F : Digraph α} {S : Set α} {q : α} :
    F ∈ forestsOneRootIn V S q ↔ F ≤ V ∧ IsInForest F ∧ inRootSet F ∩ S = {q} := .rfl

/-- Minimum outgoing subset weight `subsetWeight v F S` over all `F ∈ forestsOneRootIn V S q`. -/
noncomputable def forestMinRooted [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (q : α) : WithTop ℝ :=
  setInfWithTop (finite_set_digraph (forestsOneRootIn V S q))
    fun F ↦ (subsetWeight v F S : WithTop ℝ)
lemma forestMinRooted_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) (q : α) :
    forestMinRooted V v S q = setInfWithTop (finite_set_digraph (forestsOneRootIn V S q))
      fun F ↦ (subsetWeight v F S : WithTop ℝ) := rfl
theorem le_forestMinRooted_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} {q : α}
    {c : WithTop ℝ} : c ≤ forestMinRooted V v S q ↔
      ∀ F ∈ forestsOneRootIn V S q, c ≤ (subsetWeight v F S : WithTop ℝ) := le_setInfWithTop_iff
/-- Every `F ∈ forestsOneRootIn V S q` has weight on `S` at least `forestMinRooted V v S q`. -/
theorem forestMinRooted_le_of_mem [Finite α] {V F : Digraph α} (v : α → α → ℝ) {S : Set α}
    {q : α} (hF : F ∈ forestsOneRootIn V S q) :
    forestMinRooted V v S q ≤ (subsetWeight v F S : WithTop ℝ) := setInfWithTop_le_of_mem _ _ hF
theorem forestMinRooted_eq_top_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α}
    {q : α} : forestMinRooted V v S q = ⊤ ↔ forestsOneRootIn V S q = ∅ :=
  setInfWithTop_coe_eq_top_iff
/-- Attainment of `forestMinRooted` whenever `forestMinRooted V v S q < ⊤`. -/
theorem exists_mem_forestsOneRootIn_eq_forestMinRooted [Finite α] {V : Digraph α}
    {v : α → α → ℝ} {S : Set α} {q : α} (hlt : forestMinRooted V v S q < ⊤) :
    ∃ F ∈ forestsOneRootIn V S q, (subsetWeight v F S : WithTop ℝ) = forestMinRooted V v S q :=
  exists_mem_eq_setInfWithTop_of_lt_top _ _ hlt

/-- Unrooted minimum single-root forest weight on `S`, taking the infimum over `q ∈ S`. -/
noncomputable def forestMin [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) : WithTop ℝ :=
  setInfWithTop (Set.toFinite S) fun q ↦ forestMinRooted V v S q
lemma forestMin_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    forestMin V v S = setInfWithTop (Set.toFinite S) fun q ↦ forestMinRooted V v S q := rfl
theorem le_forestMin_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} {c : WithTop ℝ} :
    c ≤ forestMin V v S ↔ ∀ q ∈ S, c ≤ forestMinRooted V v S q := le_setInfWithTop_iff
/-- For `q ∈ S`, `forestMin V v S ≤ forestMinRooted V v S q`. -/
theorem forestMin_le_forestMinRooted [Finite α] (V : Digraph α) (v : α → α → ℝ) {S : Set α}
    {q : α} (hq : q ∈ S) : forestMin V v S ≤ forestMinRooted V v S q :=
  setInfWithTop_le_of_mem _ _ hq
@[simp] theorem forestMin_empty [Finite α] (V : Digraph α) (v : α → α → ℝ) :
    forestMin V v ∅ = ⊤ := by simp [forestMin_def, setInfWithTop_def]

/-- Spanning entering forests of `V` having no roots in `S` (an outgoing arc leaves every vertex
of `S`). -/
def forestsNoRootIn (V : Digraph α) (S : Set α) : Set (Digraph α) :=
  {F | F ≤ V ∧ IsInForest F ∧ Disjoint (inRootSet F) S}
lemma forestsNoRootIn_def (V : Digraph α) (S : Set α) :
    forestsNoRootIn V S = {F | F ≤ V ∧ IsInForest F ∧ Disjoint (inRootSet F) S} := rfl
@[simp, grind =] theorem mem_forestsNoRootIn_iff {V F : Digraph α} {S : Set α} :
    F ∈ forestsNoRootIn V S ↔ F ≤ V ∧ IsInForest F ∧ Disjoint (inRootSet F) S := .rfl

/-- Minimum outgoing subset weight `subsetWeight v F S` over all `F ∈ forestsNoRootIn V S`. -/
noncomputable def outForestMin [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    WithTop ℝ :=
  setInfWithTop (finite_set_digraph (forestsNoRootIn V S)) fun F ↦ (subsetWeight v F S : WithTop ℝ)
lemma outForestMin_def [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    outForestMin V v S = setInfWithTop (finite_set_digraph (forestsNoRootIn V S))
      fun F ↦ (subsetWeight v F S : WithTop ℝ) := rfl
theorem le_outForestMin_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α}
    {c : WithTop ℝ} : c ≤ outForestMin V v S ↔
      ∀ F ∈ forestsNoRootIn V S, c ≤ (subsetWeight v F S : WithTop ℝ) := le_setInfWithTop_iff
/-- Every `F ∈ forestsNoRootIn V S` has weight on `S` at least `outForestMin V v S`. -/
theorem outForestMin_le_of_mem [Finite α] {V F : Digraph α} (v : α → α → ℝ) {S : Set α}
    (hF : F ∈ forestsNoRootIn V S) :
    outForestMin V v S ≤ (subsetWeight v F S : WithTop ℝ) := setInfWithTop_le_of_mem _ _ hF
theorem outForestMin_eq_top_iff [Finite α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} :
    outForestMin V v S = ⊤ ↔ forestsNoRootIn V S = ∅ := setInfWithTop_coe_eq_top_iff
/-- Attainment of `outForestMin` whenever `outForestMin V v S < ⊤`. -/
theorem exists_mem_forestsNoRootIn_eq_outForestMin [Finite α] {V : Digraph α} {v : α → α → ℝ}
    {S : Set α} (hlt : outForestMin V v S < ⊤) :
    ∃ F ∈ forestsNoRootIn V S, (subsetWeight v F S : WithTop ℝ) = outForestMin V v S :=
  exists_mem_eq_setInfWithTop_of_lt_top _ _ hlt

/-- Deleting all outgoing arcs outside `S` preserves membership in `forestsOneRootIn V S q`. -/
theorem arcReplace_bot_left_mem_forestsOneRootIn {V H : Digraph α} {S : Set α} {q : α}
    (hH : H ∈ forestsOneRootIn V S q) : arcReplace ⊥ H S ∈ forestsOneRootIn V S q := by
  refine ⟨(arcReplace_bot_left_le H S).trans hH.1, hH.2.1.anti (arcReplace_bot_left_le H S), ?_⟩
  have hinter : inRootSet (arcReplace ⊥ H S) ∩ S = inRootSet H ∩ S := by
    ext x; by_cases hx : x ∈ S <;> simp [inRootSet_arcReplace, hx]
  rw [hinter, hH.2.2]

/-- Deleting all outgoing arcs outside `S` preserves membership in `forestsNoRootIn V S`. -/
theorem arcReplace_bot_left_mem_forestsNoRootIn {V H : Digraph α} {S : Set α}
    (hH : H ∈ forestsNoRootIn V S) : arcReplace ⊥ H S ∈ forestsNoRootIn V S := by
  refine ⟨(arcReplace_bot_left_le H S).trans hH.1, hH.2.1.anti (arcReplace_bot_left_le H S), ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty]
  have hinter : inRootSet (arcReplace ⊥ H S) ∩ S = inRootSet H ∩ S := by
    ext x; by_cases hx : x ∈ S <;> simp [inRootSet_arcReplace, hx]
  rw [hinter, Set.disjoint_iff_inter_eq_empty.mp hH.2.2]

private def embedInducedDigraph {S : Set α} (T : Digraph S) : Digraph α where
  Adj x y := ∃ (hx : x ∈ S) (hy : y ∈ S), T.Adj ⟨x, hx⟩ ⟨y, hy⟩

/-- Every rooted tree on `S` embeds as a single-root forest on `S`, so
`forestMinRooted V v S q ≤ treeMinRooted V v S q`. -/
theorem forestMinRooted_le_treeMinRooted [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (q : α) : forestMinRooted V v S q ≤ treeMinRooted V v S q := by
  rw [le_treeMinRooted_iff]; rintro T ⟨hTV, hq, hT⟩
  let H := embedInducedDigraph T
  have hHV : H ≤ V := fun _ _ ⟨_, _, hadj⟩ ↦ Digraph.induce_adj.mp (hTV hadj)
  have hH_in : IsInForest H := by
    refine ⟨fun x hxx ↦ ?_, fun _ _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦
      congrArg Subtype.val (hT.1.eq_of_adj_left h₁ h₂)⟩
    have hlift : ∀ {a b : α}, TransGen H.Adj a b →
        ∃ (ha : a ∈ S) (hb : b ∈ S), TransGen T.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b ht; induction ht with
      | single h => obtain ⟨ha, hb, hadj⟩ := h; exact ⟨ha, hb, .single hadj⟩
      | tail _ h ih =>
        obtain ⟨ha, _, htr⟩ := ih; obtain ⟨_, hb, hadj⟩ := h; exact ⟨ha, hb, htr.tail hadj⟩
    obtain ⟨hx, _, htr⟩ := hlift hxx; exact hT.1.isAcyclic ⟨x, hx⟩ htr
  have hH_roots : inRootSet H ∩ S = {q} := by
    ext x
    simp only [Set.mem_inter_iff, mem_inRootSet_iff, Digraph.isSink_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hsink, hxS⟩ ↦ ?_, ?_⟩
    · have hxT : ⟨x, hxS⟩ ∈ inRootSet T := fun y hadj ↦ hsink y.1 ⟨hxS, y.2, hadj⟩
      rw [hT.inRootSet_eq_singleton] at hxT; exact congrArg Subtype.val hxT
    · rintro rfl; exact ⟨fun y ⟨_, hy, hadj⟩ ↦ hT.isSink_root ⟨y, hy⟩ hadj, hq⟩
  have hH_ext : H.extBoundary S = ∅ := by
    ext y; simp only [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, _, _, hyS, _⟩ hyNotS; exact hyNotS hyS
  have hH_ind : H.induce S = T := by ext a b; simp [H, embedInducedDigraph, a.2, b.2]
  have hw : subsetWeight v H S = digraphWeight (fun a b : S ↦ v a.1 b.1) T := by
    rw [subsetWeight_eq_digraphWeight_induce v hH_ext, hH_ind]
  exact hw ▸ forestMinRooted_le_of_mem v ⟨hHV, hH_in, hH_roots⟩

/-- For any vertex subset `S`, `forestMin V v S ≤ treeMin V v S`. -/
theorem forestMin_le_treeMin [Finite α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    forestMin V v S ≤ treeMin V v S :=
  le_treeMin_iff.mpr fun q hq ↦
    (forestMin_le_forestMinRooted V v hq).trans (forestMinRooted_le_treeMinRooted V v S q)

/-- Replacing outgoing arcs on `treeVerts F s` with arcs from `H` preserves `IsInForest`. -/
theorem IsInForest.arcReplace_treeVerts {F H : Digraph α} (hF : IsInForest F) (hH : IsInForest H)
    (s : α) : IsInForest (arcReplace F H (treeVerts F s)) :=
  ⟨isAcyclic_arcReplace_of_empty_inBoundary hF.isAcyclic hH.isAcyclic
      (reverse_extBoundary_treeVerts_eq_empty F s),
    fun _ _ _ ↦ eq_of_adj_left_arcReplace hF hH (treeVerts F s)⟩

private lemma inRootSet_sdiff_treeVerts {F : Digraph α} (hF : IsInForest F) {s : α}
    (hs : s ∈ inRootSet F) : inRootSet F \ treeVerts F s = inRootSet F \ {s} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hxS⟩ ↦ ⟨hx, fun hxs ↦ hxS (hxs ▸ self_mem_treeVerts F s)⟩,
    fun ⟨hx, hxs⟩ ↦ ⟨hx, fun hxS ↦ hxs ?_⟩⟩
  have hx_mem : x ∈ inRootSet F ∩ treeVerts F s := ⟨hx, hxS⟩
  rwa [hF.inRootSet_inter_treeVerts hs, Set.mem_singleton_iff] at hx_mem

/-- Root-set formula when replacing `treeVerts F s` (`s ∈ inRootSet F`) by a single-root `H`. -/
theorem inRootSet_arcReplace_treeVerts_of_oneRoot {F H : Digraph α} (hF : IsInForest F) {s q : α}
    (hs : s ∈ inRootSet F) (hH : inRootSet H ∩ treeVerts F s = {q}) :
    inRootSet (arcReplace F H (treeVerts F s)) = insert q (inRootSet F \ {s}) := by
  rw [inRootSet_arcReplace, hH, inRootSet_sdiff_treeVerts hF hs, Set.singleton_union]

/-- Root-set formula when replacing `treeVerts F s` (`s ∈ inRootSet F`) by a rootless-on-`S` `H`. -/
theorem inRootSet_arcReplace_treeVerts_of_noRoot {F H : Digraph α} (hF : IsInForest F) {s : α}
    (hs : s ∈ inRootSet F) (hH : Disjoint (inRootSet H) (treeVerts F s)) :
    inRootSet (arcReplace F H (treeVerts F s)) = inRootSet F \ {s} := by
  rw [inRootSet_arcReplace, Set.disjoint_iff_inter_eq_empty.mp hH,
    inRootSet_sdiff_treeVerts hF hs, Set.empty_union]

/-- Replacing `treeVerts F s` (`s ∈ inRoots F`) in `F ∈ spanningForests V m` by
`H ∈ forestsOneRootIn V (treeVerts F s) q` preserves membership in `spanningForests V m`. -/
theorem arcReplace_treeVerts_mem_spanningForests_of_oneRoot [Fintype α] {V F H : Digraph α}
    {m : ℕ} {s q : α} (hF : F ∈ spanningForests V m) (hs : s ∈ inRoots F)
    (hH : H ∈ forestsOneRootIn V (treeVerts F s) q) :
    arcReplace F H (treeVerts F s) ∈ spanningForests V m := by
  have hs_set : s ∈ inRootSet F := mem_inRoots_iff.mp hs
  have hqS : q ∈ treeVerts F s := (Set.ext_iff.mp hH.2.2 q).mpr rfl |>.2
  refine ⟨arcReplace_le hF.1 hH.1, hF.2.1.arcReplace_treeVerts hH.2.1 s, ?_⟩
  rw [card_inRoots_eq_ncard_inRootSet,
    inRootSet_arcReplace_treeVerts_of_oneRoot hF.2.1 hs_set hH.2.2]
  have hq_notMem : q ∉ inRootSet F \ {s} := fun ⟨hqF, hqs⟩ ↦ by
    have hq_mem : q ∈ inRootSet F ∩ treeVerts F s := ⟨hqF, hqS⟩
    rw [hF.2.1.inRootSet_inter_treeVerts hs_set, Set.mem_singleton_iff] at hq_mem; exact hqs hq_mem
  rw [Set.ncard_insert_of_notMem hq_notMem (Set.toFinite _),
    Set.ncard_sdiff_singleton_of_mem hs_set, ← card_inRoots_eq_ncard_inRootSet, hF.2.2]
  have hm_pos : 0 < m := hF.2.2 ▸ Finset.card_pos.mpr ⟨s, hs⟩; omega

/-- Replacing `treeVerts F s` (`s ∈ inRoots F`) in `F ∈ spanningForests V (k + 1)` by
`H ∈ forestsNoRootIn V (treeVerts F s)` produces a forest in `spanningForests V k`. -/
theorem arcReplace_treeVerts_mem_spanningForests_of_noRoot [Fintype α] {V F H : Digraph α}
    {k : ℕ} {s : α} (hF : F ∈ spanningForests V (k + 1)) (hs : s ∈ inRoots F)
    (hH : H ∈ forestsNoRootIn V (treeVerts F s)) :
    arcReplace F H (treeVerts F s) ∈ spanningForests V k := by
  have hs_set : s ∈ inRootSet F := mem_inRoots_iff.mp hs
  refine ⟨arcReplace_le hF.1 hH.1, hF.2.1.arcReplace_treeVerts hH.2.1 s, ?_⟩
  rw [card_inRoots_eq_ncard_inRootSet,
    inRootSet_arcReplace_treeVerts_of_noRoot hF.2.1 hs_set hH.2.2,
    Set.ncard_sdiff_singleton_of_mem hs_set, ← card_inRoots_eq_ncard_inRootSet, hF.2.2]; omega

/-- For any minimal spanning entering forest `F ∈ minSpanningForests V v k` and any root
`s ∈ inRoots F`, all four rooted/unrooted forest-like and tree-like minima on `S := treeVerts F s`
coincide with `(subsetWeight v F S : WithTop ℝ)`. -/
theorem property_three_tree_and_forest_minima [Fintype α] {V F : Digraph α} {v : α → α → ℝ}
    {k : ℕ} {s : α} (hF : F ∈ minSpanningForests V v k) (hs : s ∈ inRoots F) :
    let S := treeVerts F s
    forestMin V v S = forestMinRooted V v S s ∧
      forestMinRooted V v S s = treeMin V v S ∧
      treeMin V v S = treeMinRooted V v S s ∧
      treeMinRooted V v S s = (subsetWeight v F S : WithTop ℝ) := by
  intro S
  have hF_span : F ∈ spanningForests V k := hF.1
  have hsS : s ∈ S := self_mem_treeVerts F s
  have hT₀_mem : treeAt F s ∈ rootedTreesOn V S s :=
    ⟨fun _ _ hadj ↦ Digraph.induce_adj.mpr (hF_span.1 (treeAt_adj.mp hadj)), hsS,
      hF_span.2.1.isInTreeRootedAt_treeAt (mem_inRoots_iff.mp hs)⟩
  have h_tmr_le : treeMinRooted V v S s ≤ (subsetWeight v F S : WithTop ℝ) :=
    (subsetWeight_eq_digraphWeight_induce v (extBoundary_treeVerts_eq_empty F s)).symm ▸
      treeMinRooted_le_of_mem v hT₀_mem
  have h_le_fm : (subsetWeight v F S : WithTop ℝ) ≤ forestMin V v S :=
    le_forestMin_iff.mpr fun _ _ ↦ le_forestMinRooted_iff.mpr fun H hH ↦
      WithTop.coe_le_coe.mpr <| by
        have hopt := (mem_minSpanningForests_iff_forall_le.mp hF).2 _
          (arcReplace_treeVerts_mem_spanningForests_of_oneRoot hF_span hs hH)
        rw [← subsetWeight_add_compl v F S, digraphWeight_arcReplace v F H S] at hopt; linarith
  have h_fm_le_fmr := forestMin_le_forestMinRooted V v hsS
  have h_fmr_le_tmr := forestMinRooted_le_treeMinRooted V v S s
  have h_fm_le_tm := forestMin_le_treeMin V v S
  have h_tm_le_tmr := treeMin_le_treeMinRooted V v hsS
  have h_tmr_eq := le_antisymm h_tmr_le (h_le_fm.trans (h_fm_le_fmr.trans h_fmr_le_tmr))
  have h_fmr_eq := le_antisymm (h_fmr_le_tmr.trans h_tmr_le) (h_le_fm.trans h_fm_le_fmr)
  have h_tm_eq := le_antisymm (h_tm_le_tmr.trans h_tmr_le) (h_le_fm.trans h_fm_le_tm)
  have h_fm_eq := le_antisymm (h_fm_le_fmr.trans (h_fmr_le_tmr.trans h_tmr_le)) h_le_fm
  exact ⟨h_fm_eq.trans h_fmr_eq.symm, h_fmr_eq.trans h_tm_eq.symm,
    h_tm_eq.trans h_tmr_eq.symm, h_tmr_eq⟩

/-- For `F ∈ minSpanningForests V v k` and `s ∈ inRoots F`, `forestMin` on `treeVerts F s` equals
`(subsetWeight v F (treeVerts F s) : WithTop ℝ)`. -/
theorem forestMin_eq_subsetWeight_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {s : α} (hF : F ∈ minSpanningForests V v k) (hs : s ∈ inRoots F) :
    forestMin V v (treeVerts F s) = (subsetWeight v F (treeVerts F s) : WithTop ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := property_three_tree_and_forest_minima hF hs
  exact ((h1.trans h2).trans h3).trans h4

/-- For `F ∈ minSpanningForests V v k` and `s ∈ inRoots F`, `treeMin` on `treeVerts F s` equals
`(subsetWeight v F (treeVerts F s) : WithTop ℝ)`. -/
theorem treeMin_eq_subsetWeight_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {s : α} (hF : F ∈ minSpanningForests V v k) (hs : s ∈ inRoots F) :
    treeMin V v (treeVerts F s) = (subsetWeight v F (treeVerts F s) : WithTop ℝ) := by
  obtain ⟨_, _, h3, h4⟩ := property_three_tree_and_forest_minima hF hs; exact h3.trans h4

/-- For `F ∈ minSpanningForests V v k` and `s ∈ inRoots F`, `treeMinRooted` at `s` on
`treeVerts F s` equals `(subsetWeight v F (treeVerts F s) : WithTop ℝ)`. -/
theorem treeMinRooted_eq_subsetWeight_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {s : α} (hF : F ∈ minSpanningForests V v k) (hs : s ∈ inRoots F) :
    treeMinRooted V v (treeVerts F s) s = (subsetWeight v F (treeVerts F s) : WithTop ℝ) :=
  (property_three_tree_and_forest_minima hF hs).2.2.2

/-- For `F ∈ minSpanningForests V v k` and `s ∈ inRoots F`, `forestMinRooted` at `s` on
`treeVerts F s` equals `(subsetWeight v F (treeVerts F s) : WithTop ℝ)`. -/
theorem forestMinRooted_eq_subsetWeight_of_mem_minSpanningForests [Fintype α] {V F : Digraph α}
    {v : α → α → ℝ} {k : ℕ} {s : α} (hF : F ∈ minSpanningForests V v k) (hs : s ∈ inRoots F) :
    forestMinRooted V v (treeVerts F s) s = (subsetWeight v F (treeVerts F s) : WithTop ℝ) := by
  obtain ⟨_, h2, h3, h4⟩ := property_three_tree_and_forest_minima hF hs
  exact (h2.trans h3).trans h4

end SubsetMinima

end Papers.arxiv_2502_05946
