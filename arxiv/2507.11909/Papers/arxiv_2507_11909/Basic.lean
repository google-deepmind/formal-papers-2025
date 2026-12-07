module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2) (2025-09-21), https://arxiv.org/abs/2507.11909v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Partition.Finpartition

/-!
# Foundations for Digraph Splitting: Entering Forests, Subdigraphs, and Subset Algebras

Formalization of Section 1 (Designations and definitions, and **Property 3**) from V. A. Buslov,
*Splitting a graph by a given partition of the set of vertices based on the minimum weight of the
induced trees* (`Splitting.tex`, `arXiv:2507.11909v2`).

## Main declarations

* **Entering forests & entering trees**: `IsEnteringForest`, `IsEnteringTree`,
  `enteringRoots`, `IsEnteringForest.existsUnique_root_in_wcc`,
  `IsEnteringTree.existsUnique_root`,
  `IsEnteringForest.arcCount_add_card_sinks_eq_card`.
* **Subdigraphs, restrictions, and arc replacement**: `Subdigraph`,
  `Subdigraph.induce`, `Subdigraph.outRestrict`,
  `Subdigraph.replaceOut`, `replaceOut`, `inNeighborhood`,
  `outNeighborhood`, and **Property 3**
  (`IsEnteringForest.replaceOut_of_inNeighborhood_eq_empty`,
  `IsEnteringForest.replaceOut_of_outNeighborhood_eq_empty`).
* **Outgoing weights, minimal forests, and subset algebras**: `outWeight`,
  `totalWeight`, `Digraph.outWeight_union`, `kEnteringForests`,
  `minForestWeight`, `minKEnteringForests`, `Digraph.IsAtomOfAlgebra`,
  `minForestTreeVerts`, `minForestAtomPartition`.

## Source correspondence

* `Splitting.tex` §1 (lines 65–116): entering forests, `Υ^G_D` additivity, `F^k`, `φ^k`,
  `tilde F^k`, subset algebra atoms `ℵ_k = ℵ_k^• ∪ ℵ_k^∘`, `G|_D`, `G^F_{↑D}`, `N^{in}`, `N^{out}`.
* `Splitting.tex` §1.2–1.3 (lines 151–196): outgoing restriction `G|_{↑S}`, **Property 3**, and
  nonemptiness of `F^k`.

## Formalization Notes

None in the sections formalized here.
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

/-! ### Entering Forests and Entering Trees -/

section EnteringForests

variable {V : Type*}

/-- An *entering forest* is a digraph in which every vertex has outdegree at most `1` and there
are no directed cycles, equivalently `F.reverse.IsOutForest`. -/
@[expose] def IsEnteringForest (F : Digraph V) : Prop := F.reverse.IsOutForest

/-- Definitional unfolding of `Digraph.IsEnteringForest`. -/
lemma isEnteringForest_def (F : Digraph V) : IsEnteringForest F = F.reverse.IsOutForest := rfl

/-- Characterization of `Digraph.IsEnteringForest` via acyclicity and uniqueness of
out-neighbors. -/
@[grind =]
theorem isEnteringForest_iff {F : Digraph V} :
    IsEnteringForest F ↔ F.IsAcyclic ∧ ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := by
  rw [isEnteringForest_def, isOutForest_iff, isAcyclic_reverse_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u v₁ v₂ h₁ h₂; exact h v₁ v₂ u h₁ h₂
  · intro h v₁ v₂ u h₁ h₂; exact h u v₁ v₂ h₁ h₂

/-- Every entering forest is directed-acyclic. -/
theorem IsEnteringForest.isAcyclic {F : Digraph V} (h : IsEnteringForest F) : F.IsAcyclic :=
  (isEnteringForest_iff.mp h).1

/-- In an entering forest, every vertex has at most one out-neighbor. -/
theorem IsEnteringForest.eq_of_adj_left {F : Digraph V} (h : IsEnteringForest F)
    {u v₁ v₂ : V} (h₁ : F.Adj u v₁) (h₂ : F.Adj u v₂) : v₁ = v₂ :=
  (isEnteringForest_iff.mp h).2 u v₁ v₂ h₁ h₂

/-- Every entering forest is oriented and loopless. -/
theorem IsEnteringForest.isOriented {F : Digraph V} (h : IsEnteringForest F) : F.IsOriented :=
  h.isAcyclic.isOriented

theorem IsEnteringForest.isLoopless {F : Digraph V} (h : IsEnteringForest F) : F.IsLoopless :=
  h.isAcyclic.isLoopless

/-- The empty digraph `⊥` is an entering forest. -/
@[simp] theorem isEnteringForest_bot : IsEnteringForest (⊥ : Digraph V) := by
  rw [isEnteringForest_def, reverse_bot]; exact isOutForest_bot

/-- Being an entering forest is downward closed under spanning subdigraph inclusion. -/
theorem IsEnteringForest.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (h : IsEnteringForest F₂) :
    IsEnteringForest F₁ :=
  IsOutForest.anti (reverse_mono hle) h

/-- Every induced subdigraph of an entering forest is an entering forest. -/
theorem IsEnteringForest.induce {F : Digraph V} (h : IsEnteringForest F) (S : Set V) :
    IsEnteringForest (F.induce S) := by
  rw [isEnteringForest_def, reverse_induce]
  exact IsOutForest.induce h S

/-- Deleting an arc preserves `IsEnteringForest`. -/
theorem IsEnteringForest.deleteArc {F : Digraph V} (h : IsEnteringForest F) (u v : V) :
    IsEnteringForest (F.deleteArc u v) :=
  h.anti (F.deleteArc_le u v)

/-- The inclusive underlying simple graph of any entering forest is acyclic. -/
theorem IsEnteringForest.isAcyclic_toSimpleGraphInclusive {F : Digraph V}
    (h : IsEnteringForest F) : F.toSimpleGraphInclusive.IsAcyclic := by
  rw [← toSimpleGraphInclusive_reverse]
  exact IsOutForest.isAcyclic_toSimpleGraphInclusive h

/-- The set of roots (sinks) of an entering forest `F`, denoted `K_F` in the paper. -/
@[expose] def enteringRoots (F : Digraph V) : Set V := {v | F.IsSink v}

lemma enteringRoots_def (F : Digraph V) : enteringRoots F = {v | F.IsSink v} := rfl

@[simp, grind =]
theorem mem_enteringRoots_iff {F : Digraph V} {v : V} : v ∈ enteringRoots F ↔ F.IsSink v := .rfl

theorem enteringRoots_eq_reverse_rootSet (F : Digraph V) :
    enteringRoots F = F.reverse.rootSet := by
  ext v; simp [enteringRoots_def, rootSet_def]

/-- In a finite entering forest, every vertex reaches a unique root (sink). -/
theorem IsEnteringForest.existsUnique_root_reflTransGen [Finite V] {F : Digraph V}
    (h : IsEnteringForest F) (v : V) :
    ∃! r : V, F.IsSink r ∧ ReflTransGen F.Adj v r := by
  simpa only [isSource_reverse_iff, reflTransGen_reverse_iff] using
    IsOutForest.existsUnique_root_reflTransGen h v

/-- In a finite entering forest, every weakly connected component contains a unique root (sink). -/
theorem IsEnteringForest.existsUnique_root_in_wcc [Finite V] {F : Digraph V}
    (h : IsEnteringForest F) (W : F.WCC) :
    ∃! r : V, r ∈ W.carrier ∧ F.IsSink r := by
  let W' : F.reverse.WCC := F.wccReverseEquiv.symm W
  have hcar : W'.carrier = W.carrier := by
    have heq := carrier_wccReverseEquiv F W'
    simpa [W'] using heq.symm
  obtain ⟨r, ⟨hrW', hr⟩, huniq⟩ := IsOutForest.existsUnique_root_in_wcc h W'
  refine ⟨r, ⟨hcar ▸ hrW', isSource_reverse_iff.mp hr⟩, fun r' ⟨hr'W, hr'⟩ ↦ ?_⟩
  exact huniq r' ⟨hcar.symm ▸ hr'W, isSource_reverse_iff.mpr hr'⟩

/-- In an entering forest, every vertex in a weakly connected component reaches its root. -/
theorem IsEnteringForest.reflTransGen_of_isSink_of_mem_carrier {F : Digraph V}
    (h : IsEnteringForest F) {W : F.WCC} {v r : V} (hrW : r ∈ W.carrier) (hr : F.IsSink r)
    (hvW : v ∈ W.carrier) : ReflTransGen F.Adj v r := by
  rw [← reflTransGen_reverse_iff]
  have hcar : (F.wccReverseEquiv.symm W).carrier = W.carrier := by
    have heq := carrier_wccReverseEquiv F (F.wccReverseEquiv.symm W)
    simpa using heq.symm
  exact IsOutForest.reflTransGen_of_isSource_of_mem_carrier h (hcar.symm ▸ hrW)
    (isSource_reverse_iff.mpr hr) (hcar.symm ▸ hvW)

/-- Two roots of an entering forest lie in the same weakly connected component iff they are
equal. -/
theorem IsEnteringForest.toWCC_eq_iff_of_isSink {F : Digraph V} (h : IsEnteringForest F)
    {r₁ r₂ : V} (hr₁ : F.IsSink r₁) (hr₂ : F.IsSink r₂) :
    F.toWCC r₁ = F.toWCC r₂ ↔ r₁ = r₂ := by
  rw [← toWCC_reverse_eq_iff]
  exact IsOutForest.toWCC_eq_iff_of_mem_rootSet h (isSource_reverse_iff.mpr hr₁)
    (isSource_reverse_iff.mpr hr₂)

/-- An *entering tree* is an entering forest whose inclusive underlying simple graph is
connected. -/
@[expose] def IsEnteringTree (T : Digraph V) : Prop :=
  IsEnteringForest T ∧ T.toSimpleGraphInclusive.Connected

lemma isEnteringTree_def (T : Digraph V) :
    IsEnteringTree T = (IsEnteringForest T ∧ T.toSimpleGraphInclusive.Connected) := rfl

@[simp, grind =]
theorem isEnteringTree_iff {T : Digraph V} :
    IsEnteringTree T ↔ IsEnteringForest T ∧ T.toSimpleGraphInclusive.Connected := .rfl

theorem IsEnteringTree.isEnteringForest {T : Digraph V} (h : IsEnteringTree T) :
    IsEnteringForest T := h.1

theorem IsEnteringTree.connected {T : Digraph V} (h : IsEnteringTree T) :
    T.toSimpleGraphInclusive.Connected := h.2

theorem IsEnteringTree.nonempty {T : Digraph V} (h : IsEnteringTree T) : Nonempty V :=
  h.2.nonempty

theorem IsEnteringTree.isTree_toSimpleGraphInclusive {T : Digraph V} (h : IsEnteringTree T) :
    T.toSimpleGraphInclusive.IsTree :=
  ⟨h.2, h.1.isAcyclic_toSimpleGraphInclusive⟩

/-- In a finite entering tree, there is a unique root (sink) reachable from every vertex. -/
theorem IsEnteringTree.existsUnique_root [Finite V] {T : Digraph V} (h : IsEnteringTree T) :
    ∃! r : V, T.IsSink r ∧ ∀ v : V, ReflTransGen T.Adj v r := by
  have hne : Nonempty V := h.nonempty
  have hrt : T.reverse.IsRootedTree := by
    refine ⟨⟨IsOutForest.isOriented h.1, ?_⟩, fun v ↦ ?_⟩
    · rw [toSimpleGraphInclusive_reverse]; exact h.isTree_toSimpleGraphInclusive
    · exact IsOutForest.inNeighborSet_subsingleton h.1 v
  obtain ⟨r, ⟨hr, hreach⟩, huniq⟩ := hrt.existsUnique_root
  refine ⟨r, ⟨isSource_reverse_iff.mp hr, fun v ↦ reflTransGen_reverse_iff.mp (hreach v)⟩, ?_⟩
  intro s ⟨hs, hsreach⟩
  exact huniq s ⟨isSource_reverse_iff.mpr hs, fun v ↦ reflTransGen_reverse_iff.mpr (hsreach v)⟩

/-- A finite entering tree has `T.arcCount + 1 = Fintype.card V`. -/
theorem IsEnteringTree.arcCount_add_one_eq_card [Fintype V] {T : Digraph V}
    (h : IsEnteringTree T) : T.arcCount + 1 = Fintype.card V := by
  have hrt : T.reverse.IsRootedTree := by
    refine ⟨⟨IsOutForest.isOriented h.1, ?_⟩, fun v ↦ IsOutForest.inNeighborSet_subsingleton h.1 v⟩
    rw [toSimpleGraphInclusive_reverse]; exact h.isTree_toSimpleGraphInclusive
  simpa [arcCount_reverse] using hrt.arcCount_add_one_eq_card

/-- In a finite entering forest, every non-sink has outdegree `1`, so
`F.arcCount = #{v : V | ¬ F.IsSink v}`. -/
theorem IsEnteringForest.arcCount_eq_card_nonSinks [Fintype V] {F : Digraph V}
    (h : IsEnteringForest F) :
    F.arcCount =
      (@Finset.filter V (fun v ↦ ¬ F.IsSink v) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [← sum_outDegree_eq_arcCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : F.IsSink v
  · rw [ite_eq_right (not_not.mpr hv), isSink_iff_outDegree_eq_zero.mp hv]
  · rw [ite_eq_left hv]
    have hle : F.outDegree v ≤ 1 := by
      simpa [outDegree_reverse] using IsOutForest.inDegree_le_one h v
    have hpos : 0 < F.outDegree v := by
      rw [outDegree_pos_iff]
      rw [isSink_iff] at hv; push Not at hv; exact hv
    omega

/-- In a finite entering forest, `F.arcCount + #{v : V | F.IsSink v} = Fintype.card V`. -/
theorem IsEnteringForest.arcCount_add_card_sinks_eq_card [Fintype V] {F : Digraph V}
    (h : IsEnteringForest F) :
    F.arcCount +
        (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card =
      Fintype.card V := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun v ↦ F.IsSink v)
  have h1 : (@Finset.filter V (fun v ↦ ¬ F.IsSink v) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun v ↦ ¬ F.IsSink v) := by ext; simp
  have h2 : (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter (fun v ↦ F.IsSink v) := by ext; simp
  rw [h.arcCount_eq_card_nonSinks, h1, h2, Finset.card_univ] at *
  omega

/-- In a finite entering forest, the number of weakly connected components equals the number of
roots (sinks). -/
theorem IsEnteringForest.card_wcc_eq_card_sinks [Fintype V] {F : Digraph V}
    (h : IsEnteringForest F) [Fintype F.WCC] :
    Fintype.card F.WCC =
      (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card := by
  classical
  refine Finset.card_bij
    (fun (W : F.WCC) _ ↦ (h.existsUnique_root_in_wcc W).choose)
    (fun W _ ↦ by
      have hspec := (h.existsUnique_root_in_wcc W).choose_spec.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hspec.2)
    (fun W₁ _ W₂ _ heq ↦ by
      have h1 := (h.existsUnique_root_in_wcc W₁).choose_spec.1
      have h2 := (h.existsUnique_root_in_wcc W₂).choose_spec.1
      rw [← WCC.mem_carrier.mp h1.1, heq, WCC.mem_carrier.mp h2.1])
    (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨F.toWCC r, Finset.mem_univ _, ?_⟩
      exact ((h.existsUnique_root_in_wcc (F.toWCC r)).choose_spec.2 r ⟨rfl, hr⟩).symm)

/-- Deleting an arc `(u, v)` from a finite entering forest increases the sink count by `1`. -/
theorem IsEnteringForest.card_sinks_deleteArc [Fintype V] {F : Digraph V}
    (h : IsEnteringForest F) {u v : V} (huv : F.Adj u v) :
    (@Finset.filter V (fun x ↦ (F.deleteArc u v).IsSink x) (Classical.decPred _) Finset.univ).card =
      (@Finset.filter V (fun x ↦ F.IsSink x) (Classical.decPred _) Finset.univ).card + 1 := by
  have harc := arcCount_deleteArc_add_one huv
  have h1 := h.arcCount_add_card_sinks_eq_card
  have h2 := (h.deleteArc u v).arcCount_add_card_sinks_eq_card
  omega

/-- On a finite vertex type, a digraph is an entering forest iff `F` is acyclic and every vertex
has outdegree at most `1`. -/
theorem isEnteringForest_iff_isAcyclic_and_outDegree_le_one [Fintype V] {F : Digraph V} :
    IsEnteringForest F ↔ F.IsAcyclic ∧ ∀ v : V, F.outDegree v ≤ 1 := by
  rw [isEnteringForest_def, isOutForest_iff_isAcyclic_and_inDegree_le_one, isAcyclic_reverse_iff]
  simp only [inDegree_reverse]

end EnteringForests

/-! ### Subdigraphs, Outgoing Restriction, Arc Replacement, and Property 3 -/

section Subdigraphs

variable {V : Type*}

/-- A subdigraph of a digraph `D : Digraph V`, consisting of a vertex subset `verts : Set V` and
an arc set `arcs : Set (V × V)` supported on `verts × verts` and contained in `D.Adj`. -/
structure Subdigraph (D : Digraph V) where
  /-- The vertex set of the subdigraph. -/
  verts : Set V
  /-- The arc set of the subdigraph. -/
  arcs : Set (V × V)
  adj_sub' : ∀ {u v : V}, (u, v) ∈ arcs → D.Adj u v
  fst_mem' : ∀ {u v : V}, (u, v) ∈ arcs → u ∈ verts
  snd_mem' : ∀ {u v : V}, (u, v) ∈ arcs → v ∈ verts

namespace Subdigraph

variable {D : Digraph V}

/-- The arc relation of a subdigraph `G : Subdigraph D`. -/
abbrev Adj (G : Subdigraph D) (u v : V) : Prop := (u, v) ∈ G.arcs

theorem adj_sub {G : Subdigraph D} {u v : V} (h : G.Adj u v) : D.Adj u v := G.adj_sub' h

theorem fst_mem {G : Subdigraph D} {u v : V} (h : G.Adj u v) : u ∈ G.verts := G.fst_mem' h

theorem snd_mem {G : Subdigraph D} {u v : V} (h : G.Adj u v) : v ∈ G.verts := G.snd_mem' h

@[ext]
theorem ext {G H : Subdigraph D} (hv : G.verts = H.verts)
    (ha : ∀ u v, G.Adj u v ↔ H.Adj u v) : G = H := by
  cases G; cases H
  simp only [mk.injEq]
  exact ⟨hv, Set.ext fun ⟨u, v⟩ ↦ ha u v⟩

@[simp]
theorem adj_mk (verts : Set V) (arcs : Set (V × V))
    (h1 : ∀ {u v : V}, (u, v) ∈ arcs → D.Adj u v)
    (h2 : ∀ {u v : V}, (u, v) ∈ arcs → u ∈ verts)
    (h3 : ∀ {u v : V}, (u, v) ∈ arcs → v ∈ verts) (u v : V) :
    (Subdigraph.mk verts arcs h1 h2 h3 : Subdigraph D).Adj u v ↔ (u, v) ∈ arcs := by rfl

/-- The spanning digraph on `V` having the arcs of `G : D.Subdigraph`. -/
@[expose] def toDigraph (G : Subdigraph D) : Digraph V where Adj := G.Adj

lemma toDigraph_def (G : Subdigraph D) : G.toDigraph = ⟨G.Adj⟩ := rfl

@[simp, grind =]
theorem toDigraph_adj (G : Subdigraph D) (u v : V) : G.toDigraph.Adj u v ↔ G.Adj u v := by rfl

theorem toDigraph_le (G : Subdigraph D) : G.toDigraph ≤ D := fun _ _ h ↦ G.adj_sub h

/-- The induced digraph `G.coe : Digraph G.verts` on the vertex subtype `G.verts`. -/
@[expose] def coe (G : Subdigraph D) : Digraph G.verts := G.toDigraph.induce G.verts

lemma coe_def (G : Subdigraph D) : G.coe = G.toDigraph.induce G.verts := rfl

@[simp, grind =]
theorem coe_adj (G : Subdigraph D) (u v : G.verts) : G.coe.Adj u v ↔ G.Adj u.1 v.1 := by
  simp only [coe, Digraph.induce_adj, G.toDigraph_adj]

/-- Promote a spanning subdigraph `F ≤ D` to a `D.Subdigraph` with `verts = Set.univ`. -/
@[expose] def ofDigraph (F : Digraph V) (hF : F ≤ D) : Subdigraph D where
  verts := Set.univ
  arcs := {p | F.Adj p.1 p.2}
  adj_sub' h := hF h
  fst_mem' _ := Set.mem_univ _
  snd_mem' _ := Set.mem_univ _

@[simp]
theorem ofDigraph_verts (F : Digraph V) (hF : F ≤ D) : (ofDigraph F hF).verts = Set.univ := rfl

@[simp, grind =]
theorem ofDigraph_adj (F : Digraph V) (hF : F ≤ D) (u v : V) :
    (ofDigraph F hF).Adj u v ↔ F.Adj u v := by rfl

/-- The induced subdigraph `G|_S` with vertex set `G.verts ∩ S` and all arcs of `G` with both
endpoints in `S`. -/
@[expose] def induce (G : Subdigraph D) (S : Set V) : Subdigraph D where
  verts := G.verts ∩ S
  arcs := {p | G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S}
  adj_sub' h := G.adj_sub h.1
  fst_mem' h := ⟨G.fst_mem h.1, h.2.1⟩
  snd_mem' h := ⟨G.snd_mem h.1, h.2.2⟩

lemma induce_def (G : Subdigraph D) (S : Set V) :
    G.induce S = ⟨G.verts ∩ S, {p | G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S},
      fun h ↦ G.adj_sub h.1, fun h ↦ ⟨G.fst_mem h.1, h.2.1⟩, fun h ↦ ⟨G.snd_mem h.1, h.2.2⟩⟩ :=
  rfl

@[simp]
theorem induce_verts (G : Subdigraph D) (S : Set V) : (G.induce S).verts = G.verts ∩ S := rfl

@[simp, grind =]
theorem induce_adj (G : Subdigraph D) (S : Set V) (u v : V) :
    (G.induce S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by rfl

/-- The outgoing restriction `G|_{↑S}`: vertex set `(G.verts ∩ S) ∪ {v | ∃ u ∈ S, G.Adj u v}`
and all arcs of `G` emanating from `S`. -/
@[expose] def outRestrict (G : Subdigraph D) (S : Set V) : Subdigraph D where
  verts := (G.verts ∩ S) ∪ {v | ∃ u ∈ S, G.Adj u v}
  arcs := {p | G.Adj p.1 p.2 ∧ p.1 ∈ S}
  adj_sub' h := G.adj_sub h.1
  fst_mem' h := Or.inl ⟨G.fst_mem h.1, h.2⟩
  snd_mem' h := Or.inr ⟨_, h.2, h.1⟩

lemma outRestrict_def (G : Subdigraph D) (S : Set V) :
    G.outRestrict S =
      ⟨(G.verts ∩ S) ∪ {v | ∃ u ∈ S, G.Adj u v}, {p | G.Adj p.1 p.2 ∧ p.1 ∈ S},
        fun h ↦ G.adj_sub h.1, fun h ↦ Or.inl ⟨G.fst_mem h.1, h.2⟩,
        fun h ↦ Or.inr ⟨_, h.2, h.1⟩⟩ := rfl

@[simp]
theorem outRestrict_verts (G : Subdigraph D) (S : Set V) :
    (G.outRestrict S).verts = (G.verts ∩ S) ∪ {v | ∃ u ∈ S, G.Adj u v} := rfl

@[simp, grind =]
theorem outRestrict_adj (G : Subdigraph D) (S : Set V) (u v : V) :
    (G.outRestrict S).Adj u v ↔ G.Adj u v ∧ u ∈ S := by rfl

/-- A subdigraph `G` is an entering forest if `G.coe` is an entering forest. -/
@[expose] def IsEnteringForest (G : Subdigraph D) : Prop :=
  Papers.arxiv_2507_11909.IsEnteringForest G.coe

lemma isEnteringForest_def (G : Subdigraph D) :
    G.IsEnteringForest = Papers.arxiv_2507_11909.IsEnteringForest G.coe := rfl

@[simp, grind =]
theorem isEnteringForest_iff {G : Subdigraph D} :
    G.IsEnteringForest ↔ Papers.arxiv_2507_11909.IsEnteringForest G.coe := .rfl

/-- A subdigraph `G` is an entering tree if `G.coe` is an entering tree. -/
@[expose] def IsEnteringTree (G : Subdigraph D) : Prop :=
  Papers.arxiv_2507_11909.IsEnteringTree G.coe

lemma isEnteringTree_def (G : Subdigraph D) :
    G.IsEnteringTree = Papers.arxiv_2507_11909.IsEnteringTree G.coe := rfl

@[simp, grind =]
theorem isEnteringTree_iff {G : Subdigraph D} :
    G.IsEnteringTree ↔ Papers.arxiv_2507_11909.IsEnteringTree G.coe := .rfl

/-- `G.IsEnteringForest` holds iff `G.toDigraph` is an entering forest. -/
theorem isEnteringForest_iff_toDigraph {G : Subdigraph D} :
    G.IsEnteringForest ↔ Papers.arxiv_2507_11909.IsEnteringForest G.toDigraph := by
  rw [Subdigraph.isEnteringForest_iff, Papers.arxiv_2507_11909.isEnteringForest_iff,
    Papers.arxiv_2507_11909.isEnteringForest_iff]
  constructor
  · intro ⟨hacyc, hout⟩
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · have hmem : v ∈ G.verts := by
        obtain ⟨w, hvw, _⟩ := TransGen.head'_iff.mp hv
        exact G.fst_mem hvw
      have hlift : ∀ {a b : V}, TransGen G.toDigraph.Adj a b →
          ∀ (ha : a ∈ G.verts) (hb : b ∈ G.verts),
          TransGen G.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | @single c h => exact fun ha hb ↦ .single ((coe_adj G ⟨a, ha⟩ ⟨c, hb⟩).mpr h)
        | @tail x y _ hxy ih =>
          intro ha hy
          have hx : x ∈ G.verts := G.fst_mem hxy
          exact (ih ha hx).tail ((coe_adj G ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
      exact hacyc ⟨v, hmem⟩ (hlift hv hmem hmem)
    · have h' := hout ⟨u, G.fst_mem h₁⟩ ⟨v₁, G.snd_mem h₁⟩ ⟨v₂, G.snd_mem h₂⟩
        ((coe_adj G _ _).mpr h₁) ((coe_adj G _ _).mpr h₂)
      exact congrArg Subtype.val h'
  · intro ⟨hacyc, hout⟩
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦
      Subtype.ext (hout u.1 v₁.1 v₂.1 ((coe_adj G _ _).mp h₁) ((coe_adj G _ _).mp h₂))⟩
    have hlift : ∀ {a b : G.verts}, TransGen G.coe.Adj a b → TransGen G.toDigraph.Adj a.1 b.1 := by
      intro a b hab
      induction hab with
      | single h => exact .single ((coe_adj G _ _).mp h)
      | tail _ hxy ih => exact ih.tail ((coe_adj G _ _).mp hxy)
    exact hacyc v.1 (hlift hv)

/-- Subdigraph restriction `G.induce S` preserves `IsEnteringForest`. -/
theorem IsEnteringForest.induce {G : Subdigraph D} (h : G.IsEnteringForest) (S : Set V) :
    (G.induce S).IsEnteringForest := by
  rw [Subdigraph.isEnteringForest_iff_toDigraph] at h ⊢
  exact h.anti fun _ _ h' ↦ h'.1

theorem IsEnteringForest.outRestrict {G : Subdigraph D} (h : G.IsEnteringForest) (S : Set V) :
    (G.outRestrict S).IsEnteringForest := by
  rw [Subdigraph.isEnteringForest_iff_toDigraph] at h ⊢
  exact h.anti fun _ _ h' ↦ h'.1

/-- The roots (sinks) of `G : D.Subdigraph` within `G.verts`. -/
@[expose] def enteringRoots (G : Subdigraph D) : Set V := {v ∈ G.verts | ∀ w, ¬ G.Adj v w}

lemma enteringRoots_def (G : Subdigraph D) :
    G.enteringRoots = {v ∈ G.verts | ∀ w, ¬ G.Adj v w} := rfl

@[simp, grind =]
theorem mem_enteringRoots_iff {G : Subdigraph D} {v : V} :
    v ∈ G.enteringRoots ↔ v ∈ G.verts ∧ ∀ w, ¬ G.Adj v w := .rfl

/-- In a finite entering tree `T : D.Subdigraph`, there is a unique root `q ∈ T.verts`. -/
theorem IsEnteringTree.existsUnique_root [Finite V] {T : Subdigraph D} (h : T.IsEnteringTree) :
    ∃! q : V, q ∈ T.verts ∧ ∀ w, ¬ T.Adj q w := by
  obtain ⟨⟨q, hq⟩, ⟨hqsink, _⟩, huniq⟩ :=
    Papers.arxiv_2507_11909.IsEnteringTree.existsUnique_root (T := T.coe) h
  refine ⟨q, ⟨hq, fun w hqw ↦ hqsink ⟨w, T.snd_mem hqw⟩ ((coe_adj T _ _).mpr hqw)⟩,
    fun r ⟨hr, hrsink⟩ ↦ ?_⟩
  have hreq : (⟨r, hr⟩ : T.verts) = ⟨q, hq⟩ := by
    apply huniq ⟨r, hr⟩
    refine ⟨fun x hrx ↦ hrsink x.1 ((coe_adj T _ _).mp hrx), fun v ↦ ?_⟩
    have hwcc : T.coe.toWCC v = T.coe.toWCC ⟨r, hr⟩ :=
      toWCC_eq_iff_reachable.mpr (h.connected v ⟨r, hr⟩)
    exact h.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
      (rfl : ⟨r, hr⟩ ∈ (T.coe.toWCC ⟨r, hr⟩).carrier)
      (fun x hrx ↦ hrsink x.1 ((coe_adj T _ _).mp hrx)) hwcc
  exact congrArg Subtype.val hreq

/-- Arc replacement `F.replaceOut G S` on `D.Subdigraph` when `G.verts ⊆ F.verts`, replacing
outgoing arcs of vertices in `S` by those of `G`. -/
@[expose] def replaceOut (F G : Subdigraph D) (S : Set V)
    (hGF : G.verts ⊆ F.verts) : Subdigraph D where
  verts := F.verts
  arcs := {p | (p.1 ∈ S ∧ G.Adj p.1 p.2) ∨ (p.1 ∉ S ∧ F.Adj p.1 p.2)}
  adj_sub' h := by
    rcases h with ⟨_, hG⟩ | ⟨_, hF⟩
    exacts [G.adj_sub hG, F.adj_sub hF]
  fst_mem' h := by
    rcases h with ⟨_, hG⟩ | ⟨_, hF⟩
    exacts [hGF (G.fst_mem hG), F.fst_mem hF]
  snd_mem' h := by
    rcases h with ⟨_, hG⟩ | ⟨_, hF⟩
    exacts [hGF (G.snd_mem hG), F.snd_mem hF]

@[simp]
theorem replaceOut_verts (F G : Subdigraph D) (S : Set V) (hGF : G.verts ⊆ F.verts) :
    (F.replaceOut G S hGF).verts = F.verts := rfl

@[simp, grind =]
theorem replaceOut_adj (F G : Subdigraph D) (S : Set V) (hGF : G.verts ⊆ F.verts) (u v : V) :
    (F.replaceOut G S hGF).Adj u v ↔ (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v) := by rfl

end Subdigraph

/-- Spanning arc replacement `F.replaceOut G S` (`F^G_{↑S}`): vertices in `S` take outgoing arcs
from `G`, and vertices outside `S` keep outgoing arcs from `F`. -/
@[expose] def replaceOut (F G : Digraph V) (S : Set V) : Digraph V where
  Adj u v := (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v)

lemma replaceOut_def (F G : Digraph V) (S : Set V) :
    replaceOut F G S = ⟨fun u v ↦ (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v)⟩ := rfl

@[simp, grind =]
theorem replaceOut_adj (F G : Digraph V) (S : Set V) (u v : V) :
    (replaceOut F G S).Adj u v ↔ (u ∈ S ∧ G.Adj u v) ∨ (u ∉ S ∧ F.Adj u v) := .rfl

theorem replaceOut_le_sup (F G : Digraph V) (S : Set V) : replaceOut F G S ≤ F ⊔ G := by
  rintro u v (⟨_, h⟩ | ⟨_, h⟩)
  · exact Or.inr h
  · exact Or.inl h

theorem replaceOut_le_of_le {F G Ψ : Digraph V} (S : Set V) (hF : F ≤ Ψ) (hG : G ≤ Ψ) :
    replaceOut F G S ≤ Ψ :=
  (replaceOut_le_sup F G S).trans (sup_le hF hG)

/-- The incoming neighborhood `N^{in}_S(F)` of `S` in `F`: vertices outside `S` having an arc into
`S`. -/
@[expose] def inNeighborhood (F : Digraph V) (S : Set V) : Set V :=
  {u | u ∉ S ∧ ∃ v ∈ S, F.Adj u v}

lemma inNeighborhood_def (F : Digraph V) (S : Set V) :
    inNeighborhood F S = {u | u ∉ S ∧ ∃ v ∈ S, F.Adj u v} := rfl

@[simp, grind =]
theorem mem_inNeighborhood_iff {F : Digraph V} {S : Set V} {u : V} :
    u ∈ inNeighborhood F S ↔ u ∉ S ∧ ∃ v ∈ S, F.Adj u v := .rfl

/-- The outgoing neighborhood `N^{out}_S(G)` of `S` in `G`: vertices outside `S` receiving an arc
from `S`. -/
@[expose] def outNeighborhood (G : Digraph V) (S : Set V) : Set V :=
  {v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}

lemma outNeighborhood_def (G : Digraph V) (S : Set V) :
    outNeighborhood G S = {v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} := rfl

@[simp, grind =]
theorem mem_outNeighborhood_iff {G : Digraph V} {S : Set V} {v : V} :
    v ∈ outNeighborhood G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := .rfl

private lemma replaceOut_transGen_of_closed_in {V : Type*} {F G : Digraph V} {D : Set V}
    (hin : inNeighborhood F D = ∅) {x y : V}
    (hxy : TransGen (replaceOut F G D).Adj x y) (hy : y ∈ D) : x ∈ D := by
  have hstep : ∀ a b : V, (replaceOut F G D).Adj a b → b ∈ D → a ∈ D := by
    intro a b hab hb
    by_contra ha
    rcases hab with ⟨ha', _⟩ | ⟨_, hFab⟩
    · exact ha ha'
    · have hmem : a ∈ inNeighborhood F D := ⟨ha, b, hb, hFab⟩
      rw [hin] at hmem; exact hmem
  induction hxy with
  | single h => exact hstep _ _ h hy
  | tail _ hbc ih => exact ih (hstep _ _ hbc hy)

private lemma replaceOut_transGen_mem_in_of_inNeighborhood {V : Type*} {F G : Digraph V} {D : Set V}
    (hin : inNeighborhood F D = ∅) {x y : V}
    (hxy : TransGen (replaceOut F G D).Adj x y) (hx : x ∈ D) (hy : y ∈ D) :
    TransGen G.Adj x y := by
  induction hxy with
  | single h =>
    rcases h with ⟨_, hab⟩ | ⟨ha, _⟩
    · exact .single hab
    · exact (ha hx).elim
  | @tail b c hxb hbc ih =>
    have hb : b ∈ D := replaceOut_transGen_of_closed_in hin (.single hbc) hy
    rcases hbc with ⟨_, hGbc⟩ | ⟨hb', _⟩
    · exact (ih hb).tail hGbc
    · exact (hb' hb).elim

private lemma replaceOut_transGen_of_closed_out {V : Type*} {F G : Digraph V} {D : Set V}
    (hout : outNeighborhood G D = ∅) {x y : V}
    (hxy : TransGen (replaceOut F G D).Adj x y) (hx : x ∈ D) :
    TransGen G.Adj x y ∧ y ∈ D := by
  have hstep : ∀ a b : V, (replaceOut F G D).Adj a b → a ∈ D → b ∈ D := by
    intro a b hab ha
    by_contra hb
    rcases hab with ⟨_, hGab⟩ | ⟨ha', _⟩
    · have hmem : b ∈ outNeighborhood G D := ⟨hb, a, ha, hGab⟩
      rw [hout] at hmem; exact hmem
    · exact ha' ha
  induction hxy with
  | single h =>
    have hy := hstep _ _ h hx
    rcases h with ⟨_, hab⟩ | ⟨ha, _⟩
    · exact ⟨.single hab, hy⟩
    · exact (ha hx).elim
  | @tail b c hxb hbc ih =>
    obtain ⟨ihG, hb⟩ := ih
    have hc := hstep b c hbc hb
    rcases hbc with ⟨_, hGbc⟩ | ⟨hb', _⟩
    · exact ⟨ihG.tail hGbc, hc⟩
    · exact (hb' hb).elim

private lemma replaceOut_transGen_out {V : Type*} {F G : Digraph V} {D : Set V}
    {x y : V} (hxy : TransGen (replaceOut F G D).Adj x y) (hx : x ∉ D)
    (hall : ∀ z, TransGen (replaceOut F G D).Adj x z →
      TransGen (replaceOut F G D).Adj z y → z ∉ D) : TransGen F.Adj x y := by
  induction hxy with
  | single h =>
    rcases h with ⟨ha, _⟩ | ⟨_, hab⟩
    · exact (hx ha).elim
    · exact .single hab
  | @tail b c hxb hbc ih =>
    have hb : b ∉ D := hall b hxb (.single hbc)
    have hall' : ∀ z, TransGen (replaceOut F G D).Adj x z →
        TransGen (replaceOut F G D).Adj z b → z ∉ D :=
      fun z hxz hzb ↦ hall z hxz (hzb.tail hbc)
    rcases hbc with ⟨hb', _⟩ | ⟨_, hFbc⟩
    · exact (hb hb').elim
    · exact (ih hall').tail hFbc

/-- **Property 3 (Condition 1)**: If `F` and `G` are entering forests and `N^{in}_D(F) = ∅`, then
`replaceOut F G D` is an entering forest. -/
theorem IsEnteringForest.replaceOut_of_inNeighborhood_eq_empty {F G : Digraph V}
    (hF : IsEnteringForest F) (hG : IsEnteringForest G) {D : Set V}
    (hin : inNeighborhood F D = ∅) : IsEnteringForest (replaceOut F G D) := by
  rw [isEnteringForest_iff]
  refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · by_cases hvD : v ∈ D
    · exact hG.isAcyclic v (replaceOut_transGen_mem_in_of_inNeighborhood hin hv hvD hvD)
    · have hall : ∀ z, TransGen (replaceOut F G D).Adj v z →
          TransGen (replaceOut F G D).Adj z v → z ∉ D := fun z hzv _ hzD ↦
        hvD (replaceOut_transGen_of_closed_in (F := F) (G := G) hin hzv hzD)
      exact hF.isAcyclic v (replaceOut_transGen_out hv hvD hall)
  · rcases h₁ with ⟨hu, hG₁⟩ | ⟨hu, hF₁⟩ <;> rcases h₂ with ⟨hu', hG₂⟩ | ⟨hu', hF₂⟩
    · exact hG.eq_of_adj_left hG₁ hG₂
    · exact (hu' hu).elim
    · exact (hu hu').elim
    · exact hF.eq_of_adj_left hF₁ hF₂

/-- **Property 3 (Condition 2)**: If `F` and `G` are entering forests and `N^{out}_D(G) = ∅`, then
`replaceOut F G D` is an entering forest. -/
theorem IsEnteringForest.replaceOut_of_outNeighborhood_eq_empty {F G : Digraph V}
    (hF : IsEnteringForest F) (hG : IsEnteringForest G) {D : Set V}
    (hout : outNeighborhood G D = ∅) : IsEnteringForest (replaceOut F G D) := by
  rw [isEnteringForest_iff]
  refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
  · by_cases hvD : v ∈ D
    · exact hG.isAcyclic v (replaceOut_transGen_of_closed_out hout hv hvD).1
    · have hall : ∀ z, TransGen (replaceOut F G D).Adj v z →
          TransGen (replaceOut F G D).Adj z v → z ∉ D := fun z _ hzv hzD ↦
        hvD (replaceOut_transGen_of_closed_out hout hzv hzD).2
      exact hF.isAcyclic v (replaceOut_transGen_out hv hvD hall)
  · rcases h₁ with ⟨hu, hG₁⟩ | ⟨hu, hF₁⟩ <;> rcases h₂ with ⟨hu', hG₂⟩ | ⟨hu', hF₂⟩
    · exact hG.eq_of_adj_left hG₁ hG₂
    · exact (hu' hu).elim
    · exact (hu hu').elim
    · exact hF.eq_of_adj_left hF₁ hF₂

end Subdigraphs

/-! ### Outgoing Weights, Minimal Forests, and Subset Algebras -/

section WeightsAndForests

variable {V : Type*} [Fintype V]

/-- Outgoing weight `Υ^G_D` of a digraph `G` on a vertex subset `D : Set V` with respect to an arc
weight matrix `w : V → V → ℝ`: sum of `w i j` over all arcs `(i, j)` of `G` with `i ∈ D`. -/
@[expose] noncomputable def outWeight (G : Digraph V) (w : V → V → ℝ) (D : Set V) : ℝ :=
  @Finset.sum (V × V) ℝ _
    (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D ∧ G.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ)
    (fun p ↦ w p.1 p.2)

/-- Total arc weight `Υ^G = Υ^G_V` of a digraph `G`. -/
@[expose] noncomputable def totalWeight (G : Digraph V) (w : V → V → ℝ) : ℝ :=
  outWeight G w Set.univ

lemma outWeight_def (G : Digraph V) (w : V → V → ℝ) (D : Set V) :
    outWeight G w D =
      @Finset.sum (V × V) ℝ _
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D ∧ G.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ)
        (fun p ↦ w p.1 p.2) := rfl

lemma totalWeight_def (G : Digraph V) (w : V → V → ℝ) :
    totalWeight G w = outWeight G w Set.univ := rfl

/-- Outgoing weight is finitely additive over disjoint vertex subsets (`Eq. 2` in §1). -/
theorem outWeight_union (G : Digraph V) (w : V → V → ℝ) {D₁ D₂ : Set V} (hd : Disjoint D₁ D₂) :
    outWeight G w (D₁ ∪ D₂) = outWeight G w D₁ + outWeight G w D₂ := by
  classical
  simp only [outWeight_def]
  have hpart : (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D₁ ∪ D₂ ∧ G.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ) =
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D₁ ∧ G.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) ∪
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D₂ ∧ G.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_union]
    tauto
  have hdisj : Disjoint
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D₁ ∧ G.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ)
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ D₂ ∧ G.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Set.disjoint_left.mp hd hp₁.1 hp₂.1
  rw [hpart, Finset.sum_union hdisj]

/-- Additivity of `outWeight` over a disjoint `Finset` of `Set V` subsets. -/
theorem outWeight_biUnion {ι : Type*} (G : Digraph V) (w : V → V → ℝ) (s : Finset ι)
    (f : ι → Set V) (hpair : Set.PairwiseDisjoint (s : Set ι) f) :
    outWeight G w (⋃ i ∈ s, f i) = ∑ i ∈ s, outWeight G w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [outWeight]
  | @insert a s ha ih =>
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hpair (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun heq ↦ ha (heq ▸ hi))
    have hiUnion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hiUnion, outWeight_union G w hdisj, Finset.sum_insert ha,
      ih (hpair.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- Additivity of `outWeight` over any `Finpartition (Finset.univ : Finset V)`. -/
theorem sum_outWeight_finpartition [DecidableEq V] (G : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    ∑ X ∈ P.parts, outWeight G w (X : Set V) = totalWeight G w := by
  rw [← outWeight_biUnion G w P.parts (fun X ↦ (X : Set V))]
  · have hcov : (⋃ X ∈ P.parts, (X : Set V)) = Set.univ := by
      ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      obtain ⟨X, hXP, hvX⟩ := P.exists_mem (Finset.mem_univ v)
      exact ⟨X, hXP, hvX⟩
    rw [hcov, totalWeight_def]
  · intro X hX Y hY hne
    exact Finset.disjoint_coe.mpr (P.disjoint hX hY hne)

/-- Total weight of `F.replaceOut G D` decomposes into `G.outWeight` on `D` and `F.outWeight` on
`Dᶜ`. -/
theorem totalWeight_replaceOut (F G : Digraph V) (w : V → V → ℝ) (D : Set V) :
    totalWeight (replaceOut F G D) w = outWeight G w D + outWeight F w Dᶜ := by
  classical
  rw [totalWeight_def, ← Set.union_compl_self D, outWeight_union _ _ disjoint_compl_right]
  congr 1
  · simp only [outWeight_def]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, replaceOut_adj]
    tauto
  · simp only [outWeight_def]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, replaceOut_adj, Set.mem_compl_iff]
    tauto

/-- Outgoing weight of `F.replaceOut G D` on `D` equals `G.outWeight w D`. -/
theorem outWeight_replaceOut_self (F G : Digraph V) (w : V → V → ℝ) (D : Set V) :
    outWeight (replaceOut F G D) w D = outWeight G w D := by
  classical
  simp only [outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, replaceOut_adj]
  tauto

/-- Outgoing weight of `F.replaceOut G D` on a set disjoint from `D` equals `F.outWeight`. -/
theorem outWeight_replaceOut_of_disjoint (F G : Digraph V) (w : V → V → ℝ) {D S : Set V}
    (hd : Disjoint D S) :
    outWeight (replaceOut F G D) w S = outWeight F w S := by
  classical
  simp only [outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, replaceOut_adj]
  constructor
  · rintro ⟨huS, (⟨huD, _⟩ | ⟨_, hF⟩)⟩
    · exact (Set.disjoint_left.mp hd huD huS).elim
    · exact ⟨huS, hF⟩
  · rintro ⟨huS, hF⟩
    exact ⟨huS, Or.inr ⟨fun huD ↦ Set.disjoint_left.mp hd huD huS, hF⟩⟩

/-- Difference of total weights for `F.replaceOut G D` minus `F`. -/
theorem totalWeight_replaceOut_sub (F G : Digraph V) (w : V → V → ℝ) (D : Set V) :
    totalWeight (replaceOut F G D) w - totalWeight F w =
      outWeight G w D - outWeight F w D := by
  rw [totalWeight_replaceOut, totalWeight_def]
  have hF : outWeight F w Set.univ = outWeight F w D + outWeight F w Dᶜ := by
    rw [← Set.union_compl_self D, outWeight_union F w disjoint_compl_right]
  linarith

/-- The set `F^k(Ψ)` of spanning `k`-component entering forests of `Ψ`, i.e., entering forests
`F ≤ Ψ` with exactly `k` roots (equivalently `k` weakly connected components). -/
@[expose] def kEnteringForests (Ψ : Digraph V) (k : ℕ) : Set (Digraph V) :=
  {F | F ≤ Ψ ∧ IsEnteringForest F ∧
    (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card = k}

lemma kEnteringForests_def (Ψ : Digraph V) (k : ℕ) :
    kEnteringForests Ψ k =
      {F | F ≤ Ψ ∧ IsEnteringForest F ∧
        (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card = k} :=
  rfl

@[simp, grind =]
theorem mem_kEnteringForests_iff {Ψ : Digraph V} {k : ℕ} {F : Digraph V} :
    F ∈ kEnteringForests Ψ k ↔ F ≤ Ψ ∧ IsEnteringForest F ∧
      (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card = k := .rfl

/-- A spanning entering forest `F` with `k` components satisfies `1 ≤ k ≤ |V|` whenever `V` is
nonempty, and `F^0 = ∅`. -/
theorem kEnteringForests_zero_eq_empty [Nonempty V] (Ψ : Digraph V) :
    kEnteringForests Ψ 0 = ∅ := by
  classical
  ext F
  simp only [mem_kEnteringForests_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hF hcard
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let W0 : F.WCC := F.toWCC v₀
  obtain ⟨r, ⟨_, hr⟩, _⟩ := hF.existsUnique_root_in_wcc W0
  have hmem : r ∈ @Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ := by
    simp [hr]
  have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
  rw [hcard] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Every `F ∈ Ψ.kEnteringForests k` has `k ≤ Fintype.card V`. -/
theorem le_card_of_mem_kEnteringForests {Ψ : Digraph V} {k : ℕ} {F : Digraph V}
    (hF : F ∈ kEnteringForests Ψ k) : k ≤ Fintype.card V := by
  rw [← hF.2.2]
  exact Finset.card_le_univ _

/-- If `Ψ.kEnteringForests 1` is nonempty, then `Ψ.kEnteringForests k` is nonempty for every
`1 ≤ k ≤ Fintype.card V` (§1, lines 196–197). -/
theorem exists_kEnteringForests_of_nonempty {Ψ : Digraph V}
    (hne : (kEnteringForests Ψ 1).Nonempty) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card V) :
    (kEnteringForests Ψ k).Nonempty := by
  classical
  suffices hstep : ∀ d : ℕ, 1 + d ≤ Fintype.card V → (kEnteringForests Ψ (1 + d)).Nonempty by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
    exact hstep d hkN
  intro d hd
  induction d with
  | zero => simpa using hne
  | succ d ih =>
    obtain ⟨F, hFΨ, hFF, hFcard⟩ := ih (by omega)
    have hlt : (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card <
        Fintype.card V := by
      rw [hFcard]; omega
    have hne_sinks : ∃ u : V, ¬ F.IsSink u := by
      by_contra hall
      push Not at hall
      have huniv : (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ) =
          Finset.univ := by
        ext v; simp [hall v]
      rw [huniv, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨u, hu⟩ := hne_sinks
    rw [isSink_iff] at hu
    push Not at hu
    obtain ⟨v, huv⟩ := hu
    refine ⟨F.deleteArc u v, (F.deleteArc_le u v).trans hFΨ, hFF.deleteArc u v, ?_⟩
    rw [hFF.card_sinks_deleteArc huv, hFcard]
    omega

/-- Finite decider set of spanning `k`-component entering forests of `Ψ`, constructed using
`Classical.decPred`. -/
noncomputable def kEnteringForestFinset (Ψ : Digraph V) (k : ℕ) : Finset (Digraph V) := by
  classical
  exact Finset.univ.filter fun F ↦ F ∈ kEnteringForests Ψ k

@[simp]
theorem mem_kEnteringForestFinset {Ψ : Digraph V} {k : ℕ} {F : Digraph V} :
    F ∈ kEnteringForestFinset Ψ k ↔ F ∈ kEnteringForests Ψ k := by
  classical
  simp [kEnteringForestFinset]

/-- Minimum weight `φ^k(Ψ) = min_{F ∈ F^k} Υ^F` as a `WithTop ℝ`, equal to `⊤` (`∞`) when
`F^k = ∅`. -/
@[expose] noncomputable def minForestWeight (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) : WithTop ℝ :=
  (kEnteringForestFinset Ψ k).inf fun F ↦ (totalWeight F w : WithTop ℝ)

lemma minForestWeight_def (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    minForestWeight Ψ w k =
      (kEnteringForestFinset Ψ k).inf fun F ↦ (totalWeight F w : WithTop ℝ) := rfl

@[simp]
theorem minForestWeight_eq_top_iff {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} :
    minForestWeight Ψ w k = ⊤ ↔ kEnteringForests Ψ k = ∅ := by
  rw [minForestWeight_def, Finset.inf_eq_top_iff]
  simp only [mem_kEnteringForestFinset, WithTop.coe_ne_top, imp_false,
    Set.eq_empty_iff_forall_notMem]

theorem minForestWeight_le_of_mem {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} {F : Digraph V}
    (hF : F ∈ kEnteringForests Ψ k) :
    minForestWeight Ψ w k ≤ (totalWeight F w : WithTop ℝ) :=
  Finset.inf_le (mem_kEnteringForestFinset.mpr hF)

/-- General attainment lemma for `Finset.inf` over `WithTop ℝ`. -/
theorem exists_mem_finset_eq_inf_withTop {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) :
    ∃ x ∈ s, (f x : WithTop ℝ) = s.inf (fun a ↦ (f a : WithTop ℝ)) := by
  have hmem := Finset.inf_mem_of_nonempty (f := fun a ↦ (f a : WithTop ℝ)) hs
  rcases hmem with ⟨x, hx, hxeq⟩
  exact ⟨x, hx, hxeq⟩

/-- Whenever `F^k(Ψ)` is nonempty, `φ^k(Ψ)` is attained by some `F ∈ F^k(Ψ)`. -/
theorem exists_mem_kEnteringForests_totalWeight_eq {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ}
    (hne : (kEnteringForests Ψ k).Nonempty) :
    ∃ F ∈ kEnteringForests Ψ k, (totalWeight F w : WithTop ℝ) = minForestWeight Ψ w k := by
  have hfin : (kEnteringForestFinset Ψ k).Nonempty := by
    obtain ⟨F, hF⟩ := hne
    exact ⟨F, mem_kEnteringForestFinset.mpr hF⟩
  obtain ⟨F, hFfin, hFeq⟩ := exists_mem_finset_eq_inf_withTop
    (kEnteringForestFinset Ψ k) hfin (fun G ↦ totalWeight G w)
  exact ⟨F, mem_kEnteringForestFinset.mp hFfin, hFeq⟩

/-- The set `tilde F^k(Ψ)` of minimal `k`-component spanning entering forests of `Ψ`. -/
@[expose] def minKEnteringForests (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) : Set (Digraph V) :=
  {F ∈ kEnteringForests Ψ k | (totalWeight F w : WithTop ℝ) = minForestWeight Ψ w k}

lemma minKEnteringForests_def (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    minKEnteringForests Ψ w k =
      {F ∈ kEnteringForests Ψ k | (totalWeight F w : WithTop ℝ) = minForestWeight Ψ w k} := rfl

@[simp, grind =]
theorem mem_minKEnteringForests_iff {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} {F : Digraph V} :
    F ∈ minKEnteringForests Ψ w k ↔
      F ∈ kEnteringForests Ψ k ∧ (totalWeight F w : WithTop ℝ) = minForestWeight Ψ w k := .rfl

/-- Characterization of `F ∈ tilde F^k(Ψ)` as minimizing `totalWeight` over `F^k(Ψ)`. -/
theorem mem_minKEnteringForests_iff_forall {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ}
    {F : Digraph V} :
    F ∈ minKEnteringForests Ψ w k ↔
      F ∈ kEnteringForests Ψ k ∧ ∀ G ∈ kEnteringForests Ψ k, totalWeight F w ≤ totalWeight G w := by
  constructor
  · rintro ⟨hF, hmin⟩
    refine ⟨hF, fun G hG ↦ ?_⟩
    have hle := minForestWeight_le_of_mem (w := w) hG
    rw [← hmin, WithTop.coe_le_coe] at hle
    exact hle
  · rintro ⟨hF, hle⟩
    refine ⟨hF, le_antisymm ?_ (minForestWeight_le_of_mem hF)⟩
    rw [minForestWeight_def]
    exact Finset.le_inf fun G hG ↦ WithTop.coe_le_coe.mpr (hle G (mem_kEnteringForestFinset.mp hG))

/-- The collection `B_k(Ψ)` of vertex sets of trees of `k`-component minimal entering forests:
for each `F ∈ tilde F^k(Ψ)` and each weakly connected component `W : F.WCC`, `W.finset`. -/
noncomputable def minForestTreeVerts (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    ∃ F ∈ minKEnteringForests Ψ w k, ∃ W : F.WCC, W.finset = S

lemma mem_minForestTreeVerts_iff {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ} {S : Finset V} :
    S ∈ minForestTreeVerts Ψ w k ↔
      ∃ F ∈ minKEnteringForests Ψ w k, ∃ W : F.WCC, W.finset = S := by
  classical
  simp [minForestTreeVerts]

/-- The finite partition `ℵ_k(Ψ)` of `Finset.univ : Finset V` into atoms of the subset algebra
generated by `B_k(Ψ)`, implemented canonically via `Finpartition.atomise`. -/
@[expose] noncomputable def minForestAtomPartition [DecidableEq V] (Ψ : Digraph V) (w : V → V → ℝ)
    (k : ℕ) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.atomise Finset.univ (minForestTreeVerts Ψ w k)

lemma minForestAtomPartition_def [DecidableEq V] (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    minForestAtomPartition Ψ w k =
      Finpartition.atomise Finset.univ (minForestTreeVerts Ψ w k) := rfl

/-- An atom of the subset algebra generated by a finite family `B : Finset (Finset V)` is a nonempty
subset `A ⊆ Finset.univ` belonging to `Finpartition.atomise Finset.univ B`. Equivalently (§1 line
114), `A` is minimal nonempty in the Boolean algebra generated by `B`: every generator `S ∈ B`
either contains `A` or is disjoint from `A`, and `A` is maximal with this property. -/
@[expose] def IsAtomOfAlgebra [DecidableEq V] (B : Finset (Finset V)) (A : Finset V) : Prop :=
  A ∈ (Finpartition.atomise Finset.univ B).parts

lemma isAtomOfAlgebra_def [DecidableEq V] (B : Finset (Finset V)) (A : Finset V) :
    IsAtomOfAlgebra B A = (A ∈ (Finpartition.atomise Finset.univ B).parts) := rfl

@[simp, grind =]
theorem isAtomOfAlgebra_iff [DecidableEq V] {B : Finset (Finset V)} {A : Finset V} :
    IsAtomOfAlgebra B A ↔ A ∈ (Finpartition.atomise Finset.univ B).parts := .rfl

/-- Every atom `A` of the algebra generated by `B` satisfies the defining splitting dichotomy (§1
line 114): for every `S ∈ B`, either `A ∩ S = ∅` or `A ∩ S = A` (i.e., `A ⊆ S`). -/
theorem IsAtomOfAlgebra.inter_eq_empty_or_self [DecidableEq V] {B : Finset (Finset V)}
    {A : Finset V} (hA : IsAtomOfAlgebra B A) {S : Finset V} (hS : S ∈ B) :
    A ∩ S = ∅ ∨ A ∩ S = A := by
  obtain ⟨_, Q, _, rfl⟩ := Finpartition.mem_atomise.mp hA
  by_cases hSQ : S ∈ Q
  · right
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hx
    exact (hx S hS).mp hSQ
  · left
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hx hxS
    exact hSQ ((hx S hS).mpr hxS)

/-- A labeled atom `Z ∈ ℵ_k^•` contains the root of at least one forest `F ∈ tilde F^k(Ψ)` (§1
line 116). -/
noncomputable def labeledAtoms [DecidableEq V] (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    Finset (Finset V) := by
  classical
  exact (minForestAtomPartition Ψ w k).parts.filter fun Z ↦
    ∃ F ∈ minKEnteringForests Ψ w k, ∃ r ∈ Z, F.IsSink r

/-- An unlabeled atom `X ∈ ℵ_k^∘ = ℵ_k \ ℵ_k^•` contains no root of any forest `F ∈ tilde F^k(Ψ)`
(§1 line 116). -/
noncomputable def unlabeledAtoms [DecidableEq V] (Ψ : Digraph V) (w : V → V → ℝ) (k : ℕ) :
    Finset (Finset V) :=
  (minForestAtomPartition Ψ w k).parts \ labeledAtoms Ψ w k

@[simp, grind =]
theorem mem_labeledAtoms_iff [DecidableEq V] {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ}
    {Z : Finset V} :
    Z ∈ labeledAtoms Ψ w k ↔
      Z ∈ (minForestAtomPartition Ψ w k).parts ∧
        ∃ F ∈ minKEnteringForests Ψ w k, ∃ r ∈ Z, F.IsSink r := by
  classical
  simp [labeledAtoms]

@[simp, grind =]
theorem mem_unlabeledAtoms_iff [DecidableEq V] {Ψ : Digraph V} {w : V → V → ℝ} {k : ℕ}
    {X : Finset V} :
    X ∈ unlabeledAtoms Ψ w k ↔
      X ∈ (minForestAtomPartition Ψ w k).parts ∧ X ∉ labeledAtoms Ψ w k := by
  classical
  simp [unlabeledAtoms, Finset.mem_sdiff]

end WeightsAndForests

end Papers.arxiv_2507_11909






