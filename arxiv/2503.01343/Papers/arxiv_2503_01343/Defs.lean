module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Gao, "Extremal graphs with maximum
   complementary second Zagreb index", arXiv:2503.01343, https://arxiv.org/abs/2503.01343.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.Basic
public import PaperLib.Combinatorics.TopologicalIndex.ComplementaryZagreb
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Extremal Complementary Second Zagreb Definitions and Mixed-Graph Operations

Foundational definitions and structural APIs (under standard Lean axioms) for
`Papers.arxiv_2503_01343`:

1. **Extremal graphs (`IsMaxComplementarySecondZagreb`)**: predicate asserting that a finite
   simple graph `G` maximizes `SimpleGraph.complementarySecondZagrebIndex` among all simple graphs
   on the same vertex type, with isomorphism transport across equinumerous vertex types.
2. **Degree orientation (`degreeOrient`) and vertex partition (`xFinset`, `yFinset`)**: the
   canonical mixed graph `F` obtained from `G` by keeping equal-degree edges as unoriented digons
   and orienting unequal-degree edges from higher degree to lower degree, together with the
   partition into `X = {u | F.inArcDegree u ≤ F.outArcDegree u}` and
   `Y = {u | F.outArcDegree u < F.inArcDegree u}` (`X ≠ ∅` for nonempty `V`).
3. **Simple-graph and mixed-graph modifications**: single-edge insertion/deletion (`addEdge`,
   `delEdge`), arc insertion/deletion (`addArc`, `delArc`), digon deletion/orientation
   (`delDigon`, `orientDigon`), and star-edge/out-arc batch deletion (`delEdgesFrom`,
   `delOutArcs`), with exact underlying-graph, arc-degree, and degree formulas.
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 0. Private Set-Cardinality Helpers -/

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = {x | p x}.ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp

private lemma ncard_insert_eq {α : Type*} [Finite α] (s : Set α) (a : α) (ha : a ∉ s) :
    (insert a s).ncard = s.ncard + 1 :=
  Set.ncard_insert_of_notMem ha s.toFinite

private lemma ncard_diff_singleton_add_one {α : Type*} [Finite α] (s : Set α) (a : α)
    (ha : a ∈ s) :
    (s \ {a}).ncard + 1 = s.ncard :=
  Set.ncard_sdiff_singleton_add_one ha s.toFinite

/-! ### 1. Maximizers of the Complementary Second Zagreb Index -/

section Extremality

/-- A finite simple graph `G` is extremal for the complementary second Zagreb index on `V` if
every simple graph `H` on `V` satisfies `cM₂(H) ≤ cM₂(G)`. -/
@[nolint defsWithUnderscore]
def IsMaxComplementarySecondZagreb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    H.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex

/-- Definitional unfolding of `IsMaxComplementarySecondZagreb`. -/
theorem isMaxComplementarySecondZagreb_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMaxComplementarySecondZagreb G =
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex := by
  rfl

/-- Characterization of `IsMaxComplementarySecondZagreb G`. -/
theorem isMaxComplementarySecondZagreb_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMaxComplementarySecondZagreb G ↔
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex :=
  .rfl

/-- An extremal graph `G` dominates any graph `H` on the same vertex type `V`. -/
theorem IsMaxComplementarySecondZagreb.le_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxComplementarySecondZagreb G) (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    H.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex :=
  hG H

/-- No graph `H` on `V` has strictly larger complementary second Zagreb index than a maximizer
`G`. -/
theorem IsMaxComplementarySecondZagreb.not_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxComplementarySecondZagreb G) (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    ¬ G.complementarySecondZagrebIndex < H.complementarySecondZagrebIndex :=
  _root_.not_lt.mpr (hG.le_self H)

/-- Any graph `H` on `V` achieving at least `cM₂(G)` has `cM₂(G) = cM₂(H)`. -/
theorem IsMaxComplementarySecondZagreb.eq_of_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxComplementarySecondZagreb G) {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (hle : G.complementarySecondZagrebIndex ≤ H.complementarySecondZagrebIndex) :
    G.complementarySecondZagrebIndex = H.complementarySecondZagrebIndex :=
  le_antisymm hle (hG.le_self H)

/-- A maximizer `G` on `V` dominates every graph `H` on an equinumerous vertex type `W`. -/
theorem IsMaxComplementarySecondZagreb.card_eq_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMaxComplementarySecondZagreb G)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : Fintype.card W = Fintype.card V) :
    H.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex := by
  let e : W ≃ V := Fintype.equivOfCardEq hcard
  let H' : SimpleGraph V := H.comap e.symm
  let inst : DecidableRel H'.Adj := fun x y ↦ ‹DecidableRel H.Adj› (e.symm x) (e.symm y)
  have iso : H' ≃g H := SimpleGraph.Iso.comap e.symm H
  rw [← @SimpleGraph.Iso.complementarySecondZagrebIndex_eq V W _ _ H' H inst _ iso]
  exact @IsMaxComplementarySecondZagreb.le_self V _ G _ hG H' inst

end Extremality

/-! ### 2. Degree Orientation and the `(X, Y)` Vertex Partition -/

section DegreeOrientation

/-- The mixed graph `degreeOrient G` associated to a finite simple graph `G`: edges between
equal-degree vertices remain unoriented digons, while edges between unequal-degree vertices are
oriented from the larger-degree endpoint to the smaller-degree endpoint. -/
@[nolint defsWithUnderscore]
def degreeOrient {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    MixedGraph V where
  digon :=
    { Adj := fun u v ↦ G.Adj u v ∧ G.degree u = G.degree v
      symm := ⟨fun _ _ ⟨h, hd⟩ ↦ ⟨h.symm, hd.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
  arc u v := G.Adj u v ∧ G.degree v < G.degree u
  arc_asymm _ _ h₁ h₂ := Nat.lt_asymm h₁.2 h₂.2
  disjoint_digon_arc _ _ hd ha := Nat.ne_of_lt ha.2 hd.2.symm

/-- Definitional unfolding of `degreeOrient`. -/
theorem degreeOrient_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeOrient G =
      ⟨{ Adj := fun u v ↦ G.Adj u v ∧ G.degree u = G.degree v
         symm := ⟨fun _ _ ⟨h, hd⟩ ↦ ⟨h.symm, hd.symm⟩⟩
         loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ },
        fun u v ↦ G.Adj u v ∧ G.degree v < G.degree u,
        fun _ _ h₁ h₂ ↦ Nat.lt_asymm h₁.2 h₂.2,
        fun _ _ hd ha ↦ Nat.ne_of_lt ha.2 hd.2.symm⟩ := by
  rfl

/-- Digon adjacency in `degreeOrient G` characterizes equal-degree adjacent vertices. -/
@[simp] theorem degreeOrient_digon_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    (degreeOrient G).digon.Adj u v ↔ G.Adj u v ∧ G.degree u = G.degree v :=
  .rfl

/-- An oriented arc `(u, v)` exists in `degreeOrient G` iff `G.Adj u v` and
`G.degree v < G.degree u`. -/
@[simp] theorem degreeOrient_arc {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (degreeOrient G).arc u v ↔ G.Adj u v ∧ G.degree v < G.degree u :=
  .rfl

/-- Decidability of digon adjacency in `degreeOrient G`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDegreeOrientDigonAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (degreeOrient G).digon.Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ G.degree u = G.degree v)
    (degreeOrient_digon_adj G u v).symm

/-- Decidability of the arc relation in `degreeOrient G`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDegreeOrientArc {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (degreeOrient G).arc :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ G.degree v < G.degree u)
    (degreeOrient_arc G u v).symm

/-- The underlying simple graph of `degreeOrient G` is `G`. -/
@[simp] theorem underlyingGraph_degreeOrient {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (degreeOrient G).underlyingGraph = G := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, degreeOrient_digon_adj, degreeOrient_arc]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h
    · exact h.symm
  · intro h
    rcases lt_trichotomy (G.degree u) (G.degree v) with hlt | heq | hgt
    · exact .inr (.inr ⟨h.symm, hlt⟩)
    · exact .inl ⟨h, heq⟩
    · exact .inr (.inl ⟨h, hgt⟩)

/-- Every vertex has the same degree in `degreeOrient G` as in `G`. -/
@[simp] theorem degree_degreeOrient {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (degreeOrient G).digon.Adj]
    [DecidableRel (degreeOrient G).arc] (v : V) :
    (degreeOrient G).degree v = G.degree v := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_degreeOrient,
    SimpleGraph.ncard_neighborSet]

/-- The finset `X` of vertices `u` with `(degreeOrient G).inArcDegree u ≤ outArcDegree u`. -/
@[nolint defsWithUnderscore]
def xFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun u ↦ (degreeOrient G).inArcDegree u ≤ (degreeOrient G).outArcDegree u

/-- Definitional unfolding of `xFinset`. -/
theorem xFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    xFinset G =
      Finset.univ.filter
        fun u ↦ (degreeOrient G).inArcDegree u ≤ (degreeOrient G).outArcDegree u := by
  rfl

/-- The finset `Y` of vertices `u` with `(degreeOrient G).outArcDegree u < inArcDegree u`. -/
@[nolint defsWithUnderscore]
def yFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun u ↦ (degreeOrient G).outArcDegree u < (degreeOrient G).inArcDegree u

/-- Definitional unfolding of `yFinset`. -/
theorem yFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    yFinset G =
      Finset.univ.filter
        fun u ↦ (degreeOrient G).outArcDegree u < (degreeOrient G).inArcDegree u := by
  rfl

/-- Membership characterization for `xFinset G`. -/
@[simp] theorem mem_xFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    u ∈ xFinset G ↔ (degreeOrient G).inArcDegree u ≤ (degreeOrient G).outArcDegree u := by
  simp [xFinset_def]

/-- Membership characterization for `yFinset G`. -/
@[simp] theorem mem_yFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    u ∈ yFinset G ↔ (degreeOrient G).outArcDegree u < (degreeOrient G).inArcDegree u := by
  simp [yFinset_def]

/-- Non-membership in `xFinset G` is equivalent to `outArcDegree u < inArcDegree u`. -/
theorem not_mem_xFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    u ∉ xFinset G ↔ (degreeOrient G).outArcDegree u < (degreeOrient G).inArcDegree u := by
  rw [mem_xFinset, not_le]

/-- Non-membership in `yFinset G` is equivalent to `inArcDegree u ≤ outArcDegree u`. -/
theorem not_mem_yFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) :
    u ∉ yFinset G ↔ (degreeOrient G).inArcDegree u ≤ (degreeOrient G).outArcDegree u := by
  rw [mem_yFinset, not_lt]

/-- `xFinset G` and `yFinset G` are disjoint. -/
theorem disjoint_xFinset_yFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Disjoint (xFinset G) (yFinset G) := by
  rw [Finset.disjoint_left]
  intro u hx hy
  rw [mem_xFinset] at hx
  rw [mem_yFinset] at hy
  omega

/-- `xFinset G` and `yFinset G` partition `Finset.univ`. -/
theorem xFinset_union_yFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    xFinset G ∪ yFinset G = Finset.univ := by
  ext u
  simp only [Finset.mem_union, mem_xFinset, mem_yFinset, Finset.mem_univ, iff_true]
  exact le_or_gt _ _

/-- The cardinalities of `xFinset G` and `yFinset G` sum to `Fintype.card V`. -/
theorem card_xFinset_add_card_yFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (xFinset G).card + (yFinset G).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_xFinset_yFinset G), xFinset_union_yFinset,
    Finset.card_univ]

/-- On every nonempty finite vertex type, `xFinset G` is nonempty. -/
theorem xFinset_nonempty {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (xFinset G).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hlt : ∀ u ∈ (Finset.univ : Finset V),
      (degreeOrient G).outArcDegree u < (degreeOrient G).inArcDegree u := fun u _ ↦ by
    have hnot : u ∉ xFinset G := by simp [hemp]
    exact (not_mem_xFinset_iff G u).mp hnot
  have hsum :
      ∑ u : V, (degreeOrient G).outArcDegree u < ∑ u : V, (degreeOrient G).inArcDegree u :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
  rw [MixedGraph.sum_outArcDegree_eq_arcCount, MixedGraph.sum_inArcDegree_eq_arcCount] at hsum
  exact lt_irrefl _ hsum

end DegreeOrientation

/-! ### 3. Simple Graph Edge Insertion and Deletion -/

section SimpleGraphOps

/-- Insert the unordered edge `{u, v}` into a simple graph `G`. -/
@[nolint defsWithUnderscore]
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Definitional unfolding of `addEdge`. -/
theorem addEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
  rfl

/-- `addEdge G u v` is symmetric in `u` and `v`. -/
theorem addEdge_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    addEdge G u v = addEdge G v u := by
  rw [addEdge_def, addEdge_def, Sym2.eq_swap]

/-- Adjacency characterization for `addEdge G u v`. -/
@[simp] theorem addEdge_adj {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  rw [addEdge_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]

/-- Decidability of adjacency in `addEdge G u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelAddEdgeAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (u v : V) : DecidableRel (addEdge G u v).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y)
    (addEdge_adj G u v x y).symm

/-- Adding a non-edge `{u, v}` increases the degree of `u` by `1`. -/
theorem degree_addEdge_left {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) [DecidableRel (addEdge G u v).Adj] :
    (addEdge G u v).degree u = G.degree u + 1 := by
  have hnb : (addEdge G u v).neighborSet u = insert v (G.neighborSet u) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, addEdge_adj, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨⟨_, rfl⟩ | ⟨huv, _⟩, _⟩)
      · exact .inr h
      · exact .inl rfl
      · exact absurd huv hne
    · rintro (rfl | h)
      · exact .inr ⟨.inl ⟨trivial, rfl⟩, hne⟩
      · exact .inl h
  have hnot : v ∉ G.neighborSet u := hn
  rw [← SimpleGraph.ncard_neighborSet, hnb, ncard_insert_eq _ v hnot,
    SimpleGraph.ncard_neighborSet]

/-- Adding a non-edge `{u, v}` increases the degree of `v` by `1`. -/
theorem degree_addEdge_right {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) [DecidableRel (addEdge G u v).Adj] :
    (addEdge G u v).degree v = G.degree v + 1 := by
  have hnb : (addEdge G u v).neighborSet v = insert u (G.neighborSet v) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, addEdge_adj, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨⟨hvu, _⟩ | ⟨_, rfl⟩, _⟩)
      · exact .inr h
      · exact absurd hvu hne.symm
      · exact .inl rfl
    · rintro (rfl | h)
      · exact .inr ⟨.inr ⟨trivial, rfl⟩, hne.symm⟩
      · exact .inl h
  have hnot : u ∉ G.neighborSet v := fun h ↦ hn h.symm
  rw [← SimpleGraph.ncard_neighborSet, hnb, ncard_insert_eq _ u hnot,
    SimpleGraph.ncard_neighborSet]

/-- Adding `{u, v}` leaves the degree of every other vertex `w` (`w ≠ u`, `w ≠ v`) unchanged. -/
theorem degree_addEdge_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (addEdge G u v).Adj] :
    (addEdge G u v).degree w = G.degree w := by
  have hnb : (addEdge G u v).neighborSet w = G.neighborSet w := by
    ext x
    simp [SimpleGraph.mem_neighborSet, addEdge_adj, hwu, hwv]
  rw [← SimpleGraph.ncard_neighborSet, hnb, SimpleGraph.ncard_neighborSet]

/-- Delete the unordered edge `{u, v}` from a simple graph `G`. -/
@[nolint defsWithUnderscore]
def delEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

/-- Definitional unfolding of `delEdge`. -/
theorem delEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    delEdge G u v = G.deleteEdges {s(u, v)} := by
  rfl

/-- `delEdge G u v` is symmetric in `u` and `v`. -/
theorem delEdge_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    delEdge G u v = delEdge G v u := by
  rw [delEdge_def, delEdge_def, Sym2.eq_swap]

/-- Adjacency characterization for `delEdge G u v`. -/
@[simp] theorem delEdge_adj {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    (delEdge G u v).Adj x y ↔ G.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) := by
  rw [delEdge_def, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]

/-- Decidability of adjacency in `delEdge G u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelEdgeAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (u v : V) : DecidableRel (delEdge G u v).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u))
    (delEdge_adj G u v x y).symm

/-- Deleting an existing edge `{u, v}` decreases the degree of `u` by `1`. -/
theorem degree_delEdge_left {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).degree u = G.degree u - 1 := by
  have hnb : (delEdge G u v).neighborSet u = G.neighborSet u \ {v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, delEdge_adj, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h₁, _⟩
      exact ⟨h, fun hw ↦ h₁ ⟨trivial, hw⟩⟩
    · rintro ⟨h, hne⟩
      refine ⟨h, fun ⟨_, hw⟩ ↦ hne hw, fun ⟨huv, _⟩ ↦ hadj.ne huv⟩
  have hv : v ∈ G.neighborSet u := hadj
  have hsub := ncard_diff_singleton_add_one (G.neighborSet u) v hv
  rw [← SimpleGraph.ncard_neighborSet, hnb]
  rw [SimpleGraph.ncard_neighborSet] at hsub
  omega

/-- Deleting an existing edge `{u, v}` decreases the degree of `v` by `1`. -/
theorem degree_delEdge_right {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hadj : G.Adj u v) [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).degree v = G.degree v - 1 := by
  have hnb : (delEdge G u v).neighborSet v = G.neighborSet v \ {u} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, delEdge_adj, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, _, h₂⟩
      exact ⟨h, fun hw ↦ h₂ ⟨trivial, hw⟩⟩
    · rintro ⟨h, hne⟩
      refine ⟨h, fun ⟨hvu, _⟩ ↦ hadj.ne hvu.symm, fun ⟨_, hw⟩ ↦ hne hw⟩
  have hu : u ∈ G.neighborSet v := hadj.symm
  have hsub := ncard_diff_singleton_add_one (G.neighborSet v) u hu
  rw [← SimpleGraph.ncard_neighborSet, hnb]
  rw [SimpleGraph.ncard_neighborSet] at hsub
  omega

/-- Deleting `{u, v}` leaves the degree of every other vertex `w` (`w ≠ u`, `w ≠ v`) unchanged. -/
theorem degree_delEdge_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).degree w = G.degree w := by
  have hnb : (delEdge G u v).neighborSet w = G.neighborSet w := by
    ext x
    simp [SimpleGraph.mem_neighborSet, delEdge_adj, hwu, hwv]
  rw [← SimpleGraph.ncard_neighborSet, hnb, SimpleGraph.ncard_neighborSet]

end SimpleGraphOps

/-! ### 4. Mixed Graph Modification Operators -/

section MixedGraphOps

/-- Add an oriented arc `(u, v)` to a mixed graph `F` whose underlying graph has no edge between
`u` and `v`. -/
@[nolint defsWithUnderscore]
def addArc {V : Type*} (F : MixedGraph V) (u v : V) (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) : MixedGraph V where
  digon := F.digon
  arc x y := F.arc x y ∨ (x = u ∧ y = v)
  arc_asymm := by
    rintro x y (hxy | ⟨hxu, hyv⟩) (hyx | ⟨hyu, hxv⟩)
    · exact F.arc_asymm hxy hyx
    · subst hyu hxv; exact hnot (F.adj_underlyingGraph_of_arc_symm hxy)
    · subst hxu hyv; exact hnot (F.adj_underlyingGraph_of_arc_symm hyx)
    · subst hxu hyv; exact hne hxv
  disjoint_digon_arc := by
    rintro x y hd (ha | ⟨rfl, rfl⟩)
    · exact F.disjoint_digon_arc hd ha
    · exact hnot (F.adj_underlyingGraph_of_digon hd)

/-- Definitional unfolding of `addArc`. -/
theorem addArc_def {V : Type*} (F : MixedGraph V) (u v : V) (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) :
    addArc F u v hne hnot =
      ⟨F.digon, fun x y ↦ F.arc x y ∨ (x = u ∧ y = v),
        fun _ _ h₁ h₂ ↦ h₁.elim
          (fun hxy ↦ h₂.elim (F.arc_asymm hxy)
            fun ⟨hyu, hxv⟩ ↦ hnot (F.adj_underlyingGraph_of_arc_symm (hyu ▸ hxv ▸ hxy)))
          (fun ⟨hxu, hyv⟩ ↦ h₂.elim
            (fun hyx ↦ hnot (F.adj_underlyingGraph_of_arc_symm (hxu ▸ hyv ▸ hyx)))
            fun ⟨_, hxv⟩ ↦ hne (hxu.symm.trans hxv)),
        fun _ _ hd ha ↦ ha.elim (F.disjoint_digon_arc hd)
          fun ⟨hxu, hyv⟩ ↦ hnot (F.adj_underlyingGraph_of_digon (hxu ▸ hyv ▸ hd))⟩ := by
  rfl

/-- `addArc` preserves the digon graph of `F`. -/
@[simp] theorem addArc_digon {V : Type*} (F : MixedGraph V) (u v : V) (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) :
    (addArc F u v hne hnot).digon = F.digon := by
  rfl

/-- Oriented arcs in `addArc F u v hne hnot`. -/
@[simp] theorem addArc_arc {V : Type*} (F : MixedGraph V) (u v : V) (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) (x y : V) :
    (addArc F u v hne hnot).arc x y ↔ F.arc x y ∨ (x = u ∧ y = v) :=
  .rfl

/-- Decidability of digon adjacency in `addArc F u v hne hnot`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelAddArcDigonAdj {V : Type*} (F : MixedGraph V) [DecidableRel F.digon.Adj]
    (u v : V) (hne : u ≠ v) (hnot : ¬ F.underlyingGraph.Adj u v) :
    DecidableRel (addArc F u v hne hnot).digon.Adj :=
  fun x y ↦ decidable_of_iff (F.digon.Adj x y) (by rw [addArc_digon])

/-- Decidability of the arc relation in `addArc F u v hne hnot`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelAddArcArc {V : Type*} (F : MixedGraph V) [DecidableRel F.arc]
    [DecidableEq V] (u v : V) (hne : u ≠ v) (hnot : ¬ F.underlyingGraph.Adj u v) :
    DecidableRel (addArc F u v hne hnot).arc :=
  fun x y ↦ decidable_of_iff (F.arc x y ∨ (x = u ∧ y = v))
    (addArc_arc F u v hne hnot x y).symm

/-- Adding arc `(u, v)` adds the undirected edge `{u, v}` to `F.underlyingGraph`. -/
theorem underlyingGraph_addArc {V : Type*} (F : MixedGraph V) (u v : V) (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) :
    (addArc F u v hne hnot).underlyingGraph = addEdge F.underlyingGraph u v := by
  ext x y
  simp only [MixedGraph.underlyingGraph_adj, addArc_digon, addArc_arc, addEdge_adj]
  constructor
  · rintro (hd | (ha | ⟨rfl, rfl⟩) | (ha | ⟨rfl, rfl⟩))
    · exact .inl (.inl hd)
    · exact .inl (.inr (.inl ha))
    · exact .inr ⟨.inl ⟨rfl, rfl⟩, hne⟩
    · exact .inl (.inr (.inr ha))
    · exact .inr ⟨.inr ⟨rfl, rfl⟩, hne.symm⟩
  · rintro ((hd | ha | ha) | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact .inl hd
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inl (.inr ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- Outgoing arc degree under `addArc`. -/
theorem outArcDegree_addArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (hne : u ≠ v) (hnot : ¬ F.underlyingGraph.Adj u v)
    [DecidableRel (addArc F u v hne hnot).arc] (w : V) :
    (addArc F u v hne hnot).outArcDegree w = F.outArcDegree w + if w = u then 1 else 0 := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = u
  · subst hw
    have hset : {x | (addArc F w v hne hnot).arc w x} = insert v {x | F.arc w x} := by
      ext x
      simp [or_comm]
    have hnv : v ∉ {x | F.arc w x} := fun hv ↦ hnot (F.adj_underlyingGraph_of_arc hv)
    rw [hset, ncard_insert_eq _ v hnv]
    simp
  · have hset : {x | (addArc F u v hne hnot).arc w x} = {x | F.arc w x} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Incoming arc degree under `addArc`. -/
theorem inArcDegree_addArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (hne : u ≠ v) (hnot : ¬ F.underlyingGraph.Adj u v)
    [DecidableRel (addArc F u v hne hnot).arc] (w : V) :
    (addArc F u v hne hnot).inArcDegree w = F.inArcDegree w + if w = v then 1 else 0 := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = v
  · subst hw
    have hset : {x | (addArc F u w hne hnot).arc x w} = insert u {x | F.arc x w} := by
      ext x
      simp [or_comm]
    have hnu : u ∉ {x | F.arc x w} := fun hu ↦ hnot (F.adj_underlyingGraph_of_arc hu)
    rw [hset, ncard_insert_eq _ u hnu]
    simp
  · have hset : {x | (addArc F u v hne hnot).arc x w} = {x | F.arc x w} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Vertex degree under `addArc`. -/
theorem degree_addArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc] {u v : V} (hne : u ≠ v)
    (hnot : ¬ F.underlyingGraph.Adj u v) [DecidableRel (addArc F u v hne hnot).digon.Adj]
    [DecidableRel (addArc F u v hne hnot).arc] (w : V) :
    (addArc F u v hne hnot).degree w =
      F.degree w + if w = u ∨ w = v then 1 else 0 := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_addArc,
    SimpleGraph.ncard_neighborSet]
  by_cases hwu : w = u
  · subst hwu
    simp only [true_or, ↓reduceIte]
    exact degree_addEdge_left F.underlyingGraph hne hnot
  · by_cases hwv : w = v
    · subst hwv
      simp only [or_true, ↓reduceIte]
      exact degree_addEdge_right F.underlyingGraph hne hnot
    · simp only [hwu, hwv, or_self, ↓reduceIte, add_zero]
      exact degree_addEdge_of_ne F.underlyingGraph hwu hwv

/-- Delete an oriented arc `(u, v)` from a mixed graph `F`. -/
@[nolint defsWithUnderscore]
def delArc {V : Type*} (F : MixedGraph V) (u v : V) : MixedGraph V where
  digon := F.digon
  arc x y := F.arc x y ∧ ¬ (x = u ∧ y = v)
  arc_asymm _ _ h₁ h₂ := F.arc_asymm h₁.1 h₂.1
  disjoint_digon_arc _ _ hd ha := F.disjoint_digon_arc hd ha.1

/-- Definitional unfolding of `delArc`. -/
theorem delArc_def {V : Type*} (F : MixedGraph V) (u v : V) :
    delArc F u v =
      ⟨F.digon, fun x y ↦ F.arc x y ∧ ¬ (x = u ∧ y = v),
        fun _ _ h₁ h₂ ↦ F.arc_asymm h₁.1 h₂.1,
        fun _ _ hd ha ↦ F.disjoint_digon_arc hd ha.1⟩ := by
  rfl

/-- `delArc` preserves the digon graph of `F`. -/
@[simp] theorem delArc_digon {V : Type*} (F : MixedGraph V) (u v : V) :
    (delArc F u v).digon = F.digon := by
  rfl

/-- Oriented arcs in `delArc F u v`. -/
@[simp] theorem delArc_arc {V : Type*} (F : MixedGraph V) (u v x y : V) :
    (delArc F u v).arc x y ↔ F.arc x y ∧ ¬ (x = u ∧ y = v) :=
  .rfl

/-- Decidability of digon adjacency in `delArc F u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelArcDigonAdj {V : Type*} (F : MixedGraph V) [DecidableRel F.digon.Adj]
    (u v : V) : DecidableRel (delArc F u v).digon.Adj :=
  fun x y ↦ decidable_of_iff (F.digon.Adj x y) (by rw [delArc_digon])

/-- Decidability of the arc relation in `delArc F u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelArcArc {V : Type*} (F : MixedGraph V) [DecidableRel F.arc]
    [DecidableEq V] (u v : V) : DecidableRel (delArc F u v).arc :=
  fun x y ↦ decidable_of_iff (F.arc x y ∧ ¬ (x = u ∧ y = v))
    (delArc_arc F u v x y).symm

/-- Deleting an existing arc `(u, v)` deletes `{u, v}` from `F.underlyingGraph`. -/
theorem underlyingGraph_delArc {V : Type*} (F : MixedGraph V) {u v : V} (h : F.arc u v) :
    (delArc F u v).underlyingGraph = delEdge F.underlyingGraph u v := by
  ext x y
  simp only [MixedGraph.underlyingGraph_adj, delArc_digon, delArc_arc, delEdge_adj]
  constructor
  · rintro (hd | ⟨ha, hne⟩ | ⟨ha, hne⟩)
    · refine ⟨.inl hd, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact F.not_digon_of_arc h hd
      · rintro ⟨rfl, rfl⟩; exact F.not_digon_of_arc h hd.symm
    · refine ⟨.inr (.inl ha), hne, ?_⟩
      rintro ⟨rfl, rfl⟩; exact F.arc_asymm h ha
    · refine ⟨.inr (.inr ha), ?_, fun ⟨hx, hy⟩ ↦ hne ⟨hy, hx⟩⟩
      rintro ⟨rfl, rfl⟩; exact F.arc_asymm h ha
  · rintro ⟨(hd | ha | ha), h₁, h₂⟩
    · exact .inl hd
    · exact .inr (.inl ⟨ha, h₁⟩)
    · exact .inr (.inr ⟨ha, fun ⟨hy, hx⟩ ↦ h₂ ⟨hx, hy⟩⟩)

/-- Outgoing arc degree under `delArc` when `F.arc u v`. -/
theorem outArcDegree_delArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (h : F.arc u v) [DecidableRel (delArc F u v).arc] (w : V) :
    (delArc F u v).outArcDegree w = F.outArcDegree w - if w = u then 1 else 0 := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = u
  · subst hw
    have hset : {x | (delArc F w v).arc w x} = {x | F.arc w x} \ {v} := by
      ext x
      simp
    have hsub := ncard_diff_singleton_add_one {x | F.arc w x} v h
    rw [hset]
    simp only [↓reduceIte]
    omega
  · have hset : {x | (delArc F u v).arc w x} = {x | F.arc w x} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Incoming arc degree under `delArc` when `F.arc u v`. -/
theorem inArcDegree_delArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (h : F.arc u v) [DecidableRel (delArc F u v).arc] (w : V) :
    (delArc F u v).inArcDegree w = F.inArcDegree w - if w = v then 1 else 0 := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = v
  · subst hw
    have hset : {x | (delArc F u w).arc x w} = {x | F.arc x w} \ {u} := by
      ext x
      simp
    have hsub := ncard_diff_singleton_add_one {x | F.arc x w} u h
    rw [hset]
    simp only [↓reduceIte]
    omega
  · have hset : {x | (delArc F u v).arc x w} = {x | F.arc x w} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Vertex degree under `delArc` when `F.arc u v`. -/
theorem degree_delArc {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc] {u v : V} (h : F.arc u v)
    [DecidableRel (delArc F u v).digon.Adj] [DecidableRel (delArc F u v).arc] (w : V) :
    (delArc F u v).degree w = F.degree w - if w = u ∨ w = v then 1 else 0 := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_delArc F h,
    SimpleGraph.ncard_neighborSet]
  have hadj : F.underlyingGraph.Adj u v := F.adj_underlyingGraph_of_arc h
  by_cases hwu : w = u
  · subst hwu
    simp only [true_or, ↓reduceIte]
    exact degree_delEdge_left F.underlyingGraph hadj
  · by_cases hwv : w = v
    · subst hwv
      simp only [or_true, ↓reduceIte]
      exact degree_delEdge_right F.underlyingGraph hadj
    · simp only [hwu, hwv, or_self, ↓reduceIte, Nat.sub_zero]
      exact degree_delEdge_of_ne F.underlyingGraph hwu hwv

/-- Delete an unoriented digon `{u, v}` from a mixed graph `F`. -/
@[nolint defsWithUnderscore]
def delDigon {V : Type*} (F : MixedGraph V) (u v : V) : MixedGraph V where
  digon := delEdge F.digon u v
  arc := F.arc
  arc_asymm := F.arc_asymm
  disjoint_digon_arc _ _ hd ha :=
    F.disjoint_digon_arc ((delEdge_adj F.digon u v _ _).mp hd).1 ha

/-- Definitional unfolding of `delDigon`. -/
theorem delDigon_def {V : Type*} (F : MixedGraph V) (u v : V) :
    delDigon F u v =
      ⟨delEdge F.digon u v, F.arc, F.arc_asymm,
        fun _ _ hd ha ↦ F.disjoint_digon_arc ((delEdge_adj F.digon u v _ _).mp hd).1 ha⟩ := by
  rfl

/-- `delDigon F u v` deletes `{u, v}` from `F.digon`. -/
@[simp] theorem delDigon_digon {V : Type*} (F : MixedGraph V) (u v : V) :
    (delDigon F u v).digon = delEdge F.digon u v := by
  rfl

/-- Digon adjacency characterization for `delDigon F u v`. -/
theorem delDigon_digon_adj {V : Type*} (F : MixedGraph V) (u v x y : V) :
    (delDigon F u v).digon.Adj x y ↔ F.digon.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) :=
  delEdge_adj F.digon u v x y

/-- `delDigon` preserves all oriented arcs of `F`. -/
@[simp] theorem delDigon_arc {V : Type*} (F : MixedGraph V) (u v x y : V) :
    (delDigon F u v).arc x y ↔ F.arc x y :=
  .rfl

/-- Decidability of digon adjacency in `delDigon F u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelDigonDigonAdj {V : Type*} (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableEq V] (u v : V) :
    DecidableRel (delDigon F u v).digon.Adj :=
  fun x y ↦ decidable_of_iff (F.digon.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u))
    (delDigon_digon_adj F u v x y).symm

/-- Decidability of the arc relation in `delDigon F u v`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelDigonArc {V : Type*} (F : MixedGraph V) [DecidableRel F.arc]
    (u v : V) : DecidableRel (delDigon F u v).arc :=
  fun x y ↦ decidable_of_iff (F.arc x y) (delDigon_arc F u v x y).symm

/-- Deleting an existing digon `{u, v}` deletes `{u, v}` from `F.underlyingGraph`. -/
theorem underlyingGraph_delDigon {V : Type*} (F : MixedGraph V) {u v : V}
    (hd : F.digon.Adj u v) :
    (delDigon F u v).underlyingGraph = delEdge F.underlyingGraph u v := by
  ext x y
  simp only [MixedGraph.underlyingGraph_adj, delDigon_digon, delEdge_adj, delDigon_arc]
  constructor
  · rintro (⟨h, h₁, h₂⟩ | ha | ha)
    · exact ⟨.inl h, h₁, h₂⟩
    · refine ⟨.inr (.inl ha), ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact F.disjoint_digon_arc hd ha
      · rintro ⟨rfl, rfl⟩; exact F.disjoint_digon_arc_symm hd ha
    · refine ⟨.inr (.inr ha), ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact F.disjoint_digon_arc_symm hd ha
      · rintro ⟨rfl, rfl⟩; exact F.disjoint_digon_arc hd ha
  · rintro ⟨(h | ha | ha), h₁, h₂⟩
    · exact .inl ⟨h, h₁, h₂⟩
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)

/-- `delDigon` preserves every vertex's outgoing arc degree. -/
theorem outArcDegree_delDigon {V : Type*} [Fintype V] (F : MixedGraph V) [DecidableRel F.arc]
    (u v : V) [DecidableRel (delDigon F u v).arc] (w : V) :
    (delDigon F u v).outArcDegree w = F.outArcDegree w := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  simp

/-- `delDigon` preserves every vertex's incoming arc degree. -/
theorem inArcDegree_delDigon {V : Type*} [Fintype V] (F : MixedGraph V) [DecidableRel F.arc]
    (u v : V) [DecidableRel (delDigon F u v).arc] (w : V) :
    (delDigon F u v).inArcDegree w = F.inArcDegree w := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  simp

/-- Vertex degree under `delDigon` when `F.digon.Adj u v`. -/
theorem degree_delDigon {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc] {u v : V} (hd : F.digon.Adj u v)
    [DecidableRel (delDigon F u v).digon.Adj] [DecidableRel (delDigon F u v).arc] (w : V) :
    (delDigon F u v).degree w = F.degree w - if w = u ∨ w = v then 1 else 0 := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_delDigon F hd,
    SimpleGraph.ncard_neighborSet]
  have hadj : F.underlyingGraph.Adj u v := F.adj_underlyingGraph_of_digon hd
  by_cases hwu : w = u
  · subst hwu
    simp only [true_or, ↓reduceIte]
    exact degree_delEdge_left F.underlyingGraph hadj
  · by_cases hwv : w = v
    · subst hwv
      simp only [or_true, ↓reduceIte]
      exact degree_delEdge_right F.underlyingGraph hadj
    · simp only [hwu, hwv, or_self, ↓reduceIte, Nat.sub_zero]
      exact degree_delEdge_of_ne F.underlyingGraph hwu hwv

/-- Replace an unoriented digon `{u, v}` in `F` with the oriented arc `(u, v)`. -/
@[nolint defsWithUnderscore]
def orientDigon {V : Type*} (F : MixedGraph V) (u v : V) (hd : F.digon.Adj u v) :
    MixedGraph V where
  digon := delEdge F.digon u v
  arc x y := F.arc x y ∨ (x = u ∧ y = v)
  arc_asymm := by
    rintro x y (hxy | ⟨hxu, hyv⟩) (hyx | ⟨hyu, hxv⟩)
    · exact F.arc_asymm hxy hyx
    · subst hyu hxv; exact F.disjoint_digon_arc_symm hd hxy
    · subst hxu hyv; exact F.disjoint_digon_arc_symm hd hyx
    · subst hxu hyv; exact hd.ne hxv
  disjoint_digon_arc := by
    rintro x y hd' (ha | ⟨hxu, hyv⟩)
    · exact F.disjoint_digon_arc ((delEdge_adj F.digon u v _ _).mp hd').1 ha
    · exact ((delEdge_adj F.digon u v _ _).mp hd').2.1 ⟨hxu, hyv⟩

/-- Definitional unfolding of `orientDigon`. -/
theorem orientDigon_def {V : Type*} (F : MixedGraph V) (u v : V) (hd : F.digon.Adj u v) :
    orientDigon F u v hd =
      ⟨delEdge F.digon u v, fun x y ↦ F.arc x y ∨ (x = u ∧ y = v),
        fun _ _ h₁ h₂ ↦ h₁.elim
          (fun hxy ↦ h₂.elim (F.arc_asymm hxy)
            fun ⟨hyu, hxv⟩ ↦ F.disjoint_digon_arc_symm hd (hyu ▸ hxv ▸ hxy))
          (fun ⟨hxu, hyv⟩ ↦ h₂.elim
            (fun hyx ↦ F.disjoint_digon_arc_symm hd (hxu ▸ hyv ▸ hyx))
            fun ⟨_, hxv⟩ ↦ hd.ne (hxu.symm.trans hxv)),
        fun _ _ hd' ha ↦ ha.elim
          (F.disjoint_digon_arc ((delEdge_adj F.digon u v _ _).mp hd').1)
          fun ⟨hxu, hyv⟩ ↦ ((delEdge_adj F.digon u v _ _).mp hd').2.1 ⟨hxu, hyv⟩⟩ := by
  rfl

/-- `orientDigon F u v hd` deletes `{u, v}` from `F.digon`. -/
@[simp] theorem orientDigon_digon {V : Type*} (F : MixedGraph V) (u v : V)
    (hd : F.digon.Adj u v) :
    (orientDigon F u v hd).digon = delEdge F.digon u v := by
  rfl

/-- Digon adjacency characterization for `orientDigon F u v hd`. -/
theorem orientDigon_digon_adj {V : Type*} (F : MixedGraph V) (u v : V) (hd : F.digon.Adj u v)
    (x y : V) :
    (orientDigon F u v hd).digon.Adj x y ↔
      F.digon.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) :=
  delEdge_adj F.digon u v x y

/-- Oriented arcs in `orientDigon F u v hd`. -/
@[simp] theorem orientDigon_arc {V : Type*} (F : MixedGraph V) (u v : V)
    (hd : F.digon.Adj u v) (x y : V) :
    (orientDigon F u v hd).arc x y ↔ F.arc x y ∨ (x = u ∧ y = v) :=
  .rfl

/-- Decidability of digon adjacency in `orientDigon F u v hd`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelOrientDigonDigonAdj {V : Type*} (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableEq V] (u v : V) (hd : F.digon.Adj u v) :
    DecidableRel (orientDigon F u v hd).digon.Adj :=
  fun x y ↦ decidable_of_iff (F.digon.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u))
    (orientDigon_digon_adj F u v hd x y).symm

/-- Decidability of the arc relation in `orientDigon F u v hd`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelOrientDigonArc {V : Type*} (F : MixedGraph V) [DecidableRel F.arc]
    [DecidableEq V] (u v : V) (hd : F.digon.Adj u v) :
    DecidableRel (orientDigon F u v hd).arc :=
  fun x y ↦ decidable_of_iff (F.arc x y ∨ (x = u ∧ y = v))
    (orientDigon_arc F u v hd x y).symm

/-- Orienting a digon `{u, v}` preserves the underlying simple graph `F.underlyingGraph`. -/
theorem underlyingGraph_orientDigon {V : Type*} (F : MixedGraph V) {u v : V}
    (hd : F.digon.Adj u v) :
    (orientDigon F u v hd).underlyingGraph = F.underlyingGraph := by
  ext x y
  simp only [MixedGraph.underlyingGraph_adj, orientDigon_digon, delEdge_adj, orientDigon_arc]
  constructor
  · rintro (⟨h, _⟩ | (ha | ⟨rfl, rfl⟩) | (ha | ⟨rfl, rfl⟩))
    · exact .inl h
    · exact .inr (.inl ha)
    · exact .inl hd
    · exact .inr (.inr ha)
    · exact .inl hd.symm
  · rintro (h | ha | ha)
    · by_cases h₁ : x = u ∧ y = v
      · exact .inr (.inl (.inr h₁))
      · by_cases h₂ : x = v ∧ y = u
        · exact .inr (.inr (.inr ⟨h₂.2, h₂.1⟩))
        · exact .inl ⟨h, h₁, h₂⟩
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))

/-- Orienting a digon preserves every vertex's total degree. -/
theorem degree_orientDigon {V : Type*} [Fintype V] (F : MixedGraph V) [DecidableRel F.digon.Adj]
    [DecidableRel F.arc] {u v : V} (hd : F.digon.Adj u v)
    [DecidableRel (orientDigon F u v hd).digon.Adj]
    [DecidableRel (orientDigon F u v hd).arc] (w : V) :
    (orientDigon F u v hd).degree w = F.degree w := by
  rw [MixedGraph.degree_def, MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet,
    underlyingGraph_orientDigon F hd, SimpleGraph.ncard_neighborSet]

/-- Outgoing arc degree under `orientDigon`. -/
theorem outArcDegree_orientDigon {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (hd : F.digon.Adj u v)
    [DecidableRel (orientDigon F u v hd).arc] (w : V) :
    (orientDigon F u v hd).outArcDegree w = F.outArcDegree w + if w = u then 1 else 0 := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = u
  · subst hw
    have hset : {x | (orientDigon F w v hd).arc w x} = insert v {x | F.arc w x} := by
      ext x
      simp [or_comm]
    have hnv : v ∉ {x | F.arc w x} := F.disjoint_digon_arc hd
    rw [hset, ncard_insert_eq _ v hnv]
    simp
  · have hset : {x | (orientDigon F u v hd).arc w x} = {x | F.arc w x} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Incoming arc degree under `orientDigon`. -/
theorem inArcDegree_orientDigon {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u v : V} (hd : F.digon.Adj u v)
    [DecidableRel (orientDigon F u v hd).arc] (w : V) :
    (orientDigon F u v hd).inArcDegree w = F.inArcDegree w + if w = v then 1 else 0 := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w = v
  · subst hw
    have hset : {x | (orientDigon F u w hd).arc x w} = insert u {x | F.arc x w} := by
      ext x
      simp [or_comm]
    have hnu : u ∉ {x | F.arc x w} := F.disjoint_digon_arc hd
    rw [hset, ncard_insert_eq _ u hnu]
    simp
  · have hset : {x | (orientDigon F u v hd).arc x w} = {x | F.arc x w} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

end MixedGraphOps

/-! ### 5. Batch Star-Edge and Out-Arc Deletion -/

section BatchDeletion

/-- Delete all edges `{u, v}` (`v ∈ S`) from a simple graph `G`. -/
@[nolint defsWithUnderscore]
def delEdgesFrom {V : Type*} (G : SimpleGraph V) (u : V) (S : Finset V) : SimpleGraph V :=
  G.deleteEdges ((fun v ↦ s(u, v)) '' (S : Set V))

/-- Definitional unfolding of `delEdgesFrom`. -/
theorem delEdgesFrom_def {V : Type*} (G : SimpleGraph V) (u : V) (S : Finset V) :
    delEdgesFrom G u S = G.deleteEdges ((fun v ↦ s(u, v)) '' (S : Set V)) := by
  rfl

/-- Characterization of `delEdgesFrom` via `Finset.image` when `DecidableEq V` is available. -/
theorem delEdgesFrom_eq_deleteEdges_image {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u : V)
    (S : Finset V) :
    delEdgesFrom G u S = G.deleteEdges (S.image fun v ↦ s(u, v) : Set (Sym2 V)) := by
  rw [delEdgesFrom_def, Finset.coe_image]

/-- Adjacency characterization for `delEdgesFrom G u S`. -/
@[simp] theorem delEdgesFrom_adj {V : Type*} (G : SimpleGraph V) (u : V) (S : Finset V)
    (x y : V) :
    (delEdgesFrom G u S).Adj x y ↔ G.Adj x y ∧ ¬ (x = u ∧ y ∈ S) ∧ ¬ (y = u ∧ x ∈ S) := by
  rw [delEdgesFrom_def, SimpleGraph.deleteEdges_adj, Set.mem_image]
  refine and_congr_right fun h ↦ ?_
  constructor
  · intro hne
    constructor
    · rintro ⟨rfl, hy⟩
      exact hne ⟨y, hy, rfl⟩
    · rintro ⟨rfl, hx⟩
      exact hne ⟨x, hx, Sym2.eq_swap⟩
  · rintro ⟨h₁, h₂⟩ ⟨v, hv, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₁ ⟨rfl, hv⟩
    · exact h₂ ⟨rfl, hv⟩

/-- Decidability of adjacency in `delEdgesFrom G u S`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelEdgesFromAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (u : V) (S : Finset V) : DecidableRel (delEdgesFrom G u S).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x y ∧ ¬ (x = u ∧ y ∈ S) ∧ ¬ (y = u ∧ x ∈ S))
    (delEdgesFrom_adj G u S x y).symm

/-- Deleting incident edges `{u, v}` for `v ∈ S` reduces `u`'s degree by `S.card`. -/
theorem degree_delEdgesFrom_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} {S : Finset V} (hS : ∀ v ∈ S, G.Adj u v)
    [DecidableRel (delEdgesFrom G u S).Adj] :
    (delEdgesFrom G u S).degree u = G.degree u - S.card := by
  have hnb : (delEdgesFrom G u S).neighborSet u = G.neighborSet u \ (S : Set V) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, delEdgesFrom_adj, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro ⟨hx, h₁, _⟩
      exact ⟨hx, fun hxS ↦ h₁ ⟨trivial, hxS⟩⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, fun ⟨_, hxS'⟩ ↦ hxS hxS', fun ⟨hx', _⟩ ↦ hx.ne hx'.symm⟩
  have hsub : (S : Set V) ⊆ G.neighborSet u := fun v hv ↦ hS v hv
  rw [← SimpleGraph.ncard_neighborSet, hnb, Set.ncard_sdiff hsub S.finite_toSet,
    Set.ncard_coe_finset, SimpleGraph.ncard_neighborSet]

/-- Deleting edges `{u, v}` (`v ∈ S`) reduces the degree of each `w ∈ S` by `1`. -/
theorem degree_delEdgesFrom_mem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} {S : Finset V} (hS : ∀ v ∈ S, G.Adj u v) {w : V} (hw : w ∈ S)
    [DecidableRel (delEdgesFrom G u S).Adj] :
    (delEdgesFrom G u S).degree w = G.degree w - 1 := by
  have huw : G.Adj u w := hS w hw
  have hnb : (delEdgesFrom G u S).neighborSet w = G.neighborSet w \ {u} := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, delEdgesFrom_adj, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, _, h₂⟩
      exact ⟨hx, fun rfl ↦ h₂ ⟨rfl, hw⟩⟩
    · rintro ⟨hx, hne⟩
      exact ⟨hx, fun ⟨hwu, _⟩ ↦ huw.ne hwu.symm, fun ⟨hxu, _⟩ ↦ hne hxu⟩
  have hu : u ∈ G.neighborSet w := huw.symm
  have hsub := ncard_diff_singleton_add_one (G.neighborSet w) u hu
  rw [← SimpleGraph.ncard_neighborSet, hnb]
  rw [SimpleGraph.ncard_neighborSet] at hsub
  omega

/-- Deleting edges `{u, v}` (`v ∈ S`) preserves the degree of any vertex `w ∉ insert u S`. -/
theorem degree_delEdgesFrom_of_ne_notMem {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w : V} {S : Finset V} (hwu : w ≠ u) (hwS : w ∉ S)
    [DecidableRel (delEdgesFrom G u S).Adj] :
    (delEdgesFrom G u S).degree w = G.degree w := by
  have hnb : (delEdgesFrom G u S).neighborSet w = G.neighborSet w := by
    ext x
    simp [SimpleGraph.mem_neighborSet, delEdgesFrom_adj, hwu, hwS]
  rw [← SimpleGraph.ncard_neighborSet, hnb, SimpleGraph.ncard_neighborSet]

/-- Delete all outgoing arcs `(u, v)` (`v ∈ S`) from a mixed graph `F`. -/
@[nolint defsWithUnderscore]
def delOutArcs {V : Type*} (F : MixedGraph V) (u : V) (S : Finset V) : MixedGraph V where
  digon := F.digon
  arc x y := F.arc x y ∧ ¬ (x = u ∧ y ∈ S)
  arc_asymm _ _ h₁ h₂ := F.arc_asymm h₁.1 h₂.1
  disjoint_digon_arc _ _ hd ha := F.disjoint_digon_arc hd ha.1

/-- Definitional unfolding of `delOutArcs`. -/
theorem delOutArcs_def {V : Type*} (F : MixedGraph V) (u : V) (S : Finset V) :
    delOutArcs F u S =
      ⟨F.digon, fun x y ↦ F.arc x y ∧ ¬ (x = u ∧ y ∈ S),
        fun _ _ h₁ h₂ ↦ F.arc_asymm h₁.1 h₂.1,
        fun _ _ hd ha ↦ F.disjoint_digon_arc hd ha.1⟩ := by
  rfl

/-- `delOutArcs` preserves the digon graph of `F`. -/
@[simp] theorem delOutArcs_digon {V : Type*} (F : MixedGraph V) (u : V) (S : Finset V) :
    (delOutArcs F u S).digon = F.digon := by
  rfl

/-- Oriented arcs in `delOutArcs F u S`. -/
@[simp] theorem delOutArcs_arc {V : Type*} (F : MixedGraph V) (u : V) (S : Finset V) (x y : V) :
    (delOutArcs F u S).arc x y ↔ F.arc x y ∧ ¬ (x = u ∧ y ∈ S) :=
  .rfl

/-- Decidability of digon adjacency in `delOutArcs F u S`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelOutArcsDigonAdj {V : Type*} (F : MixedGraph V)
    [DecidableRel F.digon.Adj] (u : V) (S : Finset V) :
    DecidableRel (delOutArcs F u S).digon.Adj :=
  fun x y ↦ decidable_of_iff (F.digon.Adj x y) (by rw [delOutArcs_digon])

/-- Decidability of the arc relation in `delOutArcs F u S`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelDelOutArcsArc {V : Type*} (F : MixedGraph V) [DecidableRel F.arc]
    [DecidableEq V] (u : V) (S : Finset V) : DecidableRel (delOutArcs F u S).arc :=
  fun x y ↦ decidable_of_iff (F.arc x y ∧ ¬ (x = u ∧ y ∈ S))
    (delOutArcs_arc F u S x y).symm

/-- Deleting a family of existing outgoing arcs `(u, v)` (`v ∈ S`) deletes `{u, v}` (`v ∈ S`)
from `F.underlyingGraph`. -/
theorem underlyingGraph_delOutArcs {V : Type*} (F : MixedGraph V) {u : V} {S : Finset V}
    (hS : ∀ v ∈ S, F.arc u v) :
    (delOutArcs F u S).underlyingGraph = delEdgesFrom F.underlyingGraph u S := by
  ext x y
  simp only [MixedGraph.underlyingGraph_adj, delOutArcs_digon, delOutArcs_arc, delEdgesFrom_adj]
  constructor
  · rintro (hd | ⟨ha, hne⟩ | ⟨ha, hne⟩)
    · refine ⟨.inl hd, ?_, ?_⟩
      · rintro ⟨rfl, hy⟩; exact F.not_digon_of_arc (hS y hy) hd
      · rintro ⟨rfl, hx⟩; exact F.not_digon_of_arc (hS x hx) hd.symm
    · refine ⟨.inr (.inl ha), hne, ?_⟩
      rintro ⟨rfl, hx⟩; exact F.arc_asymm (hS x hx) ha
    · refine ⟨.inr (.inr ha), ?_, hne⟩
      rintro ⟨rfl, hy⟩; exact F.arc_asymm (hS y hy) ha
  · rintro ⟨(hd | ha | ha), h₁, h₂⟩
    · exact .inl hd
    · exact .inr (.inl ⟨ha, h₁⟩)
    · exact .inr (.inr ⟨ha, h₂⟩)

/-- Every subset `S` of out-neighbors of `u` satisfies `S.card ≤ F.outArcDegree u`. -/
theorem card_le_outArcDegree_of_forall_arc {V : Type*} [Fintype V] (F : MixedGraph V)
    [DecidableRel F.arc] {u : V} {S : Finset V} (hS : ∀ v ∈ S, F.arc u v) :
    S.card ≤ F.outArcDegree u := by
  rw [MixedGraph.outArcDegree_def, card_filter_eq_ncard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun v hv ↦ hS v hv) {x | F.arc u x}.toFinite

/-- Deleting existing outgoing arcs `(u, v)` (`v ∈ S`) reduces `u`'s out-arc degree by
`S.card`. -/
theorem outArcDegree_delOutArcs_self {V : Type*} [Fintype V] (F : MixedGraph V)
    [DecidableRel F.arc] {u : V} {S : Finset V} (hS : ∀ v ∈ S, F.arc u v)
    [DecidableRel (delOutArcs F u S).arc] :
    (delOutArcs F u S).outArcDegree u = F.outArcDegree u - S.card := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  have hset : {x | (delOutArcs F u S).arc u x} = {x | F.arc u x} \ (S : Set V) := by
    ext x
    simp
  have hsub : (S : Set V) ⊆ {x | F.arc u x} := fun v hv ↦ hS v hv
  rw [hset, Set.ncard_sdiff hsub S.finite_toSet, Set.ncard_coe_finset]

/-- Deleting outgoing arcs from `u` leaves `w`'s out-arc degree unchanged for `w ≠ u`. -/
theorem outArcDegree_delOutArcs_ne {V : Type*} [Fintype V] (F : MixedGraph V)
    [DecidableRel F.arc] {u w : V} (hw : w ≠ u) (S : Finset V)
    [DecidableRel (delOutArcs F u S).arc] :
    (delOutArcs F u S).outArcDegree w = F.outArcDegree w := by
  rw [MixedGraph.outArcDegree_def, MixedGraph.outArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  have hset : {x | (delOutArcs F u S).arc w x} = {x | F.arc w x} := by
    ext x
    simp [hw]
  rw [hset]

/-- Incoming arc degree under `delOutArcs` when `∀ v ∈ S, F.arc u v`. -/
theorem inArcDegree_delOutArcs {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.arc] {u : V} {S : Finset V} (hS : ∀ v ∈ S, F.arc u v)
    [DecidableRel (delOutArcs F u S).arc] (w : V) :
    (delOutArcs F u S).inArcDegree w = F.inArcDegree w - if w ∈ S then 1 else 0 := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def, card_filter_eq_ncard,
    card_filter_eq_ncard]
  by_cases hw : w ∈ S
  · have hset : {x | (delOutArcs F u S).arc x w} = {x | F.arc x w} \ {u} := by
      ext x
      simp [hw]
    have hsub := ncard_diff_singleton_add_one {x | F.arc x w} u (hS w hw)
    rw [hset]
    simp only [hw, ↓reduceIte]
    omega
  · have hset : {x | (delOutArcs F u S).arc x w} = {x | F.arc x w} := by
      ext x
      simp [hw]
    rw [hset]
    simp [hw]

/-- Vertex degree under `delOutArcs` when `∀ v ∈ S, F.arc u v`. -/
theorem degree_delOutArcs {V : Type*} [Fintype V] [DecidableEq V] (F : MixedGraph V)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc] {u : V} {S : Finset V}
    (hS : ∀ v ∈ S, F.arc u v) [DecidableRel (delOutArcs F u S).digon.Adj]
    [DecidableRel (delOutArcs F u S).arc] (w : V) :
    (delOutArcs F u S).degree w =
      F.degree w - if w = u then S.card else if w ∈ S then 1 else 0 := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, underlyingGraph_delOutArcs F hS,
    SimpleGraph.ncard_neighborSet]
  have hS' : ∀ v ∈ S, F.underlyingGraph.Adj u v :=
    fun v hv ↦ F.adj_underlyingGraph_of_arc (hS v hv)
  by_cases hwu : w = u
  · subst hwu
    simp only [↓reduceIte]
    exact degree_delEdgesFrom_self F.underlyingGraph hS'
  · by_cases hwS : w ∈ S
    · simp only [hwu, ↓reduceIte, hwS]
      exact degree_delEdgesFrom_mem F.underlyingGraph hS' hwS
    · simp only [hwu, ↓reduceIte, hwS, Nat.sub_zero]
      exact degree_delEdgesFrom_of_ne_notMem F.underlyingGraph hwu hwS

end BatchDeletion

end Papers.arxiv_2503_01343
