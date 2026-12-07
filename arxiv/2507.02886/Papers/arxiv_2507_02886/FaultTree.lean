module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.SupIndep

/-!
# Static Fault Trees, Tree vs. DAG Structure, and Structure Functions

This module formalizes the graph-theoretic and Boolean foundations of static fault tree analysis
from *Fuzzy Fault Trees: the Fast and the Formal* (`arXiv:2507.02886v2`) under standard Lean
axioms:

1. **Gates, fault trees, basic events, and tree vs. DAG structure**:
   `GateType`, `FaultTree` on `Digraph V`, source uniqueness of `FaultTree.root`, child sets
   `FaultTree.children`, basic events `FaultTree.BasicEvent` / `FaultTree.basicEvents`, descendant
   basic events `FaultTree.descendantBE`, tree-structured vs. DAG-structured predicates
   `FaultTree.IsTreeStructured` and `FaultTree.IsDAGStructured`, equivalences with unique non-root
   parents, `Digraph.IsOutForest`, and `Digraph.IsRootedTree`, pairwise disjointness of child
   descendant basic-event sets, and the disjoint-subtree basic-event bijection
   `FaultTree.IsTreeStructured.sigmaChildrenDescendantEquiv`.
2. **Status vectors, structure functions, coherence, locality, and cut sets**:
   well-founded child recursion on finite acyclic fault trees, node and top-event structure
   functions `FaultTree.structureFunc` and `FaultTree.rootStructureFunc`, cut sets
   `FaultTree.IsCutSet` and `FaultTree.cutSets`, monotonicity (`FaultTree.structureFunc_mono`), and
   dependence solely on descendant basic events (`FaultTree.structureFunc_eq_of_eqOn_descendantBE`
   and `FaultTree.restrictedStructureFunc`).

## Main declarations

- `Papers.arxiv_2507_02886.GateType`, `Papers.arxiv_2507_02886.FaultTree`,
  `Papers.arxiv_2507_02886.FaultTree.BasicEvent`, `Papers.arxiv_2507_02886.FaultTree.children`,
  `Papers.arxiv_2507_02886.FaultTree.descendantBE`,
  `Papers.arxiv_2507_02886.FaultTree.IsTreeStructured`,
  `Papers.arxiv_2507_02886.FaultTree.IsDAGStructured`,
  `Papers.arxiv_2507_02886.FaultTree.IsTreeStructured.sigmaChildrenDescendantEquiv`
- `Papers.arxiv_2507_02886.FaultTree.StatusVec`,
  `Papers.arxiv_2507_02886.FaultTree.structureFunc`,
  `Papers.arxiv_2507_02886.FaultTree.rootStructureFunc`,
  `Papers.arxiv_2507_02886.FaultTree.IsCutSet`, `Papers.arxiv_2507_02886.FaultTree.cutSets`,
  `Papers.arxiv_2507_02886.FaultTree.structureFunc_mono`,
  `Papers.arxiv_2507_02886.FaultTree.restrictedStructureFunc`

## Source correspondence

- `sections/FTs.tex`: `\label{def:FTs}` (`GateType`, `FaultTree`, `FaultTree.children`,
  `FaultTree.BasicEvent`, `FaultTree.basicEvents`, `FaultTree.IsTreeStructured`,
  `FaultTree.IsDAGStructured`, `FaultTree.isTreeStructured_iff_forall_ne_root_existsUnique_parent`,
  `FaultTree.isTreeStructured_iff_isOutForest`, `FaultTree.isTreeStructured_iff_isRootedTree`);
  `\label{def:structure_func}` (`FaultTree.StatusVec`, `FaultTree.structureFunc`,
  `FaultTree.rootStructureFunc`, `FaultTree.IsCutSet`, `FaultTree.cutSets`,
  `FaultTree.structureFunc_mono`).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_02886

section GatesAndStructure

/-- Gate labels in a static fault tree: basic events (`be`, corresponding to leaves), disjunctive
`or` gates, and conjunctive `and` gates. -/
inductive GateType
  | be
  | or
  | and
  deriving DecidableEq, Repr

/-- Finite enumeration of the three static fault-tree gate types. -/
instance instFintypeGateType : Fintype GateType where
  elems := {.be, .or, .and}
  complete g := by cases g <;> simp

/-- Every non-leaf gate label is either `.or` or `.and`. -/
theorem GateType.eq_or_or_eq_and_of_ne_be {g : GateType} (hg : g ≠ .be) :
    g = .or ∨ g = .and := by cases g <;> simp_all

/-- A static fault tree on a finite vertex type `V`, consisting of a directed acyclic graph `graph`
with a distinguished top-event vertex `root` reaching all vertices and a gate map `gateType` whose
basic events (`.be`) are precisely the sinks (leaves) of `graph`. -/
@[ext]
structure FaultTree (V : Type*) [Fintype V] where
  /-- The underlying directed graph of gates and basic events. -/
  graph : Digraph V
  /-- The top-event root vertex of the fault tree. -/
  root : V
  /-- Assignment of `.be`, `.or`, or `.and` to each vertex. -/
  gateType : V → GateType
  /-- Acyclicity of the underlying directed graph. -/
  isAcyclic : graph.IsAcyclic
  /-- Every vertex in `V` is reachable from `root` by a directed walk of zero or more arcs. -/
  root_reaches : ∀ v : V, ReflTransGen graph.Adj root v
  /-- A vertex has gate type `.be` if and only if it is a sink (leaf) of `graph`. -/
  gateType_eq_be_iff : ∀ v : V, gateType v = .be ↔ graph.IsSink v

namespace FaultTree

section BasicAPI
variable {V : Type*} [Fintype V] (T : FaultTree V)

/-- The root of a fault tree has no incoming arcs (`Digraph.IsSource`). -/
theorem isSource_root : T.graph.IsSource T.root :=
  fun u hu ↦ T.isAcyclic T.root (TransGen.tail' (T.root_reaches u) hu)

/-- A vertex of a fault tree is a source of `T.graph` if and only if it equals `T.root`. -/
theorem isSource_iff_eq_root {v : V} : T.graph.IsSource v ↔ v = T.root :=
  ⟨fun hv ↦ (hv.eq_of_reflTransGen (T.root_reaches v)).symm, fun h ↦ h ▸ T.isSource_root⟩

/-- The finite set of children (out-neighbors) of a node `v` in `T`, defined via `Classical.decPred`
without requiring decidable equality on `V`. -/
noncomputable def children (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ T.graph.Adj v w) (Classical.decPred _) Finset.univ

lemma children_def (v : V) :
    T.children v =
      @Finset.filter V (fun w ↦ T.graph.Adj v w) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_children_iff {T : FaultTree V} {v w : V} :
    w ∈ T.children v ↔ T.graph.Adj v w := by simp [children_def]

/-- Coercing `T.children v` to `Set V` recovers `T.graph.outNeighborSet v`. -/
theorem coe_children (v : V) : (T.children v : Set V) = T.graph.outNeighborSet v := by
  ext w; simp [Digraph.mem_outNeighborSet_iff]

/-- A vertex has no children if and only if its gate type is `.be`. -/
theorem children_eq_empty_iff {T : FaultTree V} {v : V} :
    T.children v = ∅ ↔ T.gateType v = .be := by
  rw [Finset.eq_empty_iff_forall_notMem, T.gateType_eq_be_iff v, Digraph.isSink_iff]
  simp only [mem_children_iff]

/-- Every intermediate gate (`T.gateType v ≠ .be`) has at least one child. -/
theorem children_nonempty_of_ne_be {T : FaultTree V} {v : V} (hv : T.gateType v ≠ .be) :
    (T.children v).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (mt children_eq_empty_iff.mp hv)

/-- The subtype of basic events (leaves) of a fault tree `T`. -/
abbrev BasicEvent : Type _ := {v : V // T.gateType v = .be}

/-- Every fault tree possesses at least one basic event, obtained by following arcs from `T.root`
to a sink of the finite acyclic graph. -/
instance instNonemptyBasicEvent : Nonempty T.BasicEvent := by
  obtain ⟨l, hl, -⟩ := T.isAcyclic.exists_isSink_reflTransGen T.root
  exact ⟨⟨l, (T.gateType_eq_be_iff l).mpr hl⟩⟩

/-- The finite set of basic-event vertices in `V`. -/
noncomputable def basicEvents : Finset V :=
  Finset.univ.filter fun v ↦ T.gateType v = .be

lemma basicEvents_def : T.basicEvents = Finset.univ.filter fun v ↦ T.gateType v = .be := by rfl

@[simp, grind =]
theorem mem_basicEvents_iff {T : FaultTree V} {v : V} :
    v ∈ T.basicEvents ↔ T.gateType v = .be := by simp [basicEvents_def]

/-- The finite set of basic events reachable from node `v` by zero or more directed arcs. -/
noncomputable def descendantBE (v : V) : Finset T.BasicEvent :=
  @Finset.filter T.BasicEvent (fun b ↦ ReflTransGen T.graph.Adj v b.1)
    (Classical.decPred _) Finset.univ

lemma descendantBE_def (v : V) :
    T.descendantBE v =
      @Finset.filter T.BasicEvent (fun b ↦ ReflTransGen T.graph.Adj v b.1)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_descendantBE_iff {T : FaultTree V} {v : V} {b : T.BasicEvent} :
    b ∈ T.descendantBE v ↔ ReflTransGen T.graph.Adj v b.1 := by simp [descendantBE_def]

/-- Every node in a fault tree reaches at least one descendant basic event. -/
theorem descendantBE_nonempty (v : V) : (T.descendantBE v).Nonempty := by
  obtain ⟨l, hl, hvl⟩ := T.isAcyclic.exists_isSink_reflTransGen v
  exact ⟨⟨l, (T.gateType_eq_be_iff l).mpr hl⟩, mem_descendantBE_iff.mpr hvl⟩

/-- Every basic event of `T` is a descendant of `T.root`. -/
@[simp]
theorem descendantBE_root : T.descendantBE T.root = Finset.univ := by
  ext b; simp [T.root_reaches b.1]

/-- For a basic event `v`, its only descendant basic event is `⟨v, hv⟩` itself. -/
theorem descendantBE_be {v : V} (hv : T.gateType v = .be) :
    T.descendantBE v = {⟨v, hv⟩} := by
  have hsink : T.graph.IsSink v := (T.gateType_eq_be_iff v).mp hv
  ext b
  exact (mem_descendantBE_iff.trans
    ⟨fun h ↦ Subtype.ext (hsink.eq_of_reflTransGen h), fun h ↦ h ▸ .refl⟩).trans
    Finset.mem_singleton.symm

/-- Set-level decomposition of `T.descendantBE v` across children when `T.gateType v ≠ .be`. -/
theorem coe_descendantBE_eq_biUnion_children {v : V} (hv : T.gateType v ≠ .be) :
    (T.descendantBE v : Set T.BasicEvent) =
      ⋃ w ∈ T.children v, (T.descendantBE w : Set T.BasicEvent) := by
  ext b
  simp only [Finset.mem_coe, mem_descendantBE_iff, Set.mem_iUnion, mem_children_iff, exists_prop]
  refine ⟨fun hvb ↦ ?_, fun ⟨w, hvw, hwb⟩ ↦ ReflTransGen.head hvw hwb⟩
  cases hvb using ReflTransGen.head_induction_on with
  | refl => exact (hv b.2).elim
  | @head _ w hvw hwb _ => exact ⟨w, hvw, hwb⟩

/-- For a non-leaf gate `v`, `T.descendantBE v` is the union of `T.descendantBE w` over all
children `w ∈ T.children v`. -/
theorem descendantBE_eq_biUnion_children [DecidableEq V] {v : V} (hv : T.gateType v ≠ .be) :
    T.descendantBE v = (T.children v).biUnion T.descendantBE := by
  rw [← Finset.coe_inj, Finset.coe_biUnion]; exact T.coe_descendantBE_eq_biUnion_children hv

/-- A fault tree is tree-structured if every vertex has at most one parent (`inNeighborSet` is a
subsingleton). -/
def IsTreeStructured : Prop := ∀ v : V, (T.graph.inNeighborSet v).Subsingleton

lemma isTreeStructured_def :
    T.IsTreeStructured = ∀ v : V, (T.graph.inNeighborSet v).Subsingleton := by rfl

@[simp, grind =]
theorem isTreeStructured_iff {T : FaultTree V} :
    T.IsTreeStructured ↔ ∀ v : V, (T.graph.inNeighborSet v).Subsingleton := by
  rw [isTreeStructured_def]

/-- A fault tree is DAG-structured if it is not tree-structured (some vertex shares at least two
distinct parents). -/
def IsDAGStructured : Prop := ¬ T.IsTreeStructured

lemma isDAGStructured_def : T.IsDAGStructured = ¬ T.IsTreeStructured := by rfl

@[simp, grind =]
theorem isDAGStructured_iff {T : FaultTree V} :
    T.IsDAGStructured ↔ ¬ T.IsTreeStructured := by rw [isDAGStructured_def]

/-- A fault tree is tree-structured if and only if every non-root vertex has a unique parent. -/
theorem isTreeStructured_iff_forall_ne_root_existsUnique_parent :
    T.IsTreeStructured ↔ ∀ v : V, v ≠ T.root → ∃! u : V, T.graph.Adj u v := by
  rw [isTreeStructured_iff]
  refine ⟨fun hT v hv ↦ ?_, fun h v u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · have hnsrc : ¬ T.graph.IsSource v := mt T.isSource_iff_eq_root.mp hv
    rw [Digraph.isSource_iff] at hnsrc; push Not at hnsrc
    obtain ⟨u, huv⟩ := hnsrc
    exact ⟨u, huv, fun u' hu'v ↦ hT v hu'v huv⟩
  · by_cases hv : v = T.root
    · exact (T.isSource_root u₁ (hv ▸ hu₁)).elim
    · exact (h v hv).unique hu₁ hu₂

/-- A fault tree is tree-structured if and only if its underlying digraph is an out-forest
(`Digraph.IsOutForest`). -/
theorem isTreeStructured_iff_isOutForest : T.IsTreeStructured ↔ T.graph.IsOutForest := by
  rw [isTreeStructured_iff]
  exact ⟨fun hT ↦ ⟨T.isAcyclic, fun _ _ v h₁ h₂ ↦ hT v h₁ h₂⟩,
    fun h _ _ h₁ _ h₂ ↦ h.eq_of_adj_right h₁ h₂⟩

private lemma reachable_toSimpleGraphInclusive_root (v : V) :
    T.graph.toSimpleGraphInclusive.Reachable T.root v := by
  have hloop : T.graph.IsLoopless := T.isAcyclic.isLoopless
  induction T.root_reaches v with
  | refl => exact .refl _
  | @tail _ _ _ hxy ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hloop.ne_of_adj hxy, .inl hxy⟩

/-- A fault tree is tree-structured if and only if its underlying digraph is a rooted tree
(`Digraph.IsRootedTree`). -/
theorem isTreeStructured_iff_isRootedTree : T.IsTreeStructured ↔ T.graph.IsRootedTree := by
  refine ⟨fun hT ↦ ?_, fun h ↦ isTreeStructured_iff.mpr h.2⟩
  have hout : T.graph.IsOutForest := T.isTreeStructured_iff_isOutForest.mp hT
  have hconn : T.graph.toSimpleGraphInclusive.Connected :=
    { preconnected := fun u v ↦
        (T.reachable_toSimpleGraphInclusive_root u).symm.trans
          (T.reachable_toSimpleGraphInclusive_root v)
      nonempty := ⟨T.root⟩ }
  exact ⟨⟨hout.isOriented, ⟨hconn, hout.isAcyclic_toSimpleGraphInclusive⟩⟩,
    isTreeStructured_iff.mp hT⟩

/-- In a tree-structured fault tree, the descendant basic-event sets of distinct children of any
vertex `v` are pairwise disjoint. -/
theorem IsTreeStructured.pairwiseDisjoint_descendantBE {T : FaultTree V} (hT : T.IsTreeStructured)
    (v : V) : (T.children v : Set V).PairwiseDisjoint T.descendantBE := by
  have hout : T.graph.IsOutForest := T.isTreeStructured_iff_isOutForest.mp hT
  have hanti := hout.isAntichain_outNeighborSet v
  intro w₁ hw₁ w₂ hw₂ hne
  change Disjoint (T.descendantBE w₁) (T.descendantBE w₂)
  rw [Finset.disjoint_left]
  intro b hbw₁ hbw₂
  have hw₁' : w₁ ∈ T.graph.outNeighborSet v := by simpa using hw₁
  have hw₂' : w₂ ∈ T.graph.outNeighborSet v := by simpa using hw₂
  rcases hout.comparable_of_reflTransGen_right
      (mem_descendantBE_iff.mp hbw₁) (mem_descendantBE_iff.mp hbw₂) with h12 | h21
  · exact hanti hw₁' hw₂' hne h12
  · exact hanti hw₂' hw₁' hne.symm h21

/-- In a tree-structured fault tree, for any intermediate gate `v` (`T.gateType v ≠ .be`), the
sigma type of descendant basic events across all children `w : T.children v` maps bijectively onto
`T.descendantBE v`. -/
noncomputable def IsTreeStructured.sigmaChildrenDescendantEquiv {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v ≠ .be) :
    (Σ w : T.children v, T.descendantBE w.1) ≃ T.descendantBE v :=
  Equiv.ofBijective
    (fun x ↦ ⟨x.2.1, mem_descendantBE_iff.mpr <|
      ReflTransGen.head (mem_children_iff.mp x.1.2) (mem_descendantBE_iff.mp x.2.2)⟩)
    ⟨by
      rintro ⟨⟨w₁, hw₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨b₂, hb₂⟩⟩ heq
      cases Subtype.mk.inj heq
      have hw_eq : w₁ = w₂ := by_contra fun hne ↦ Finset.disjoint_left.mp
        (hT.pairwiseDisjoint_descendantBE v (Finset.mem_coe.mpr hw₁) (Finset.mem_coe.mpr hw₂) hne)
        hb₁ hb₂
      subst hw_eq; rfl,
    by
      rintro ⟨b, hvb⟩
      have hmem : (b : T.BasicEvent) ∈
          ⋃ w ∈ T.children v, (T.descendantBE w : Set T.BasicEvent) := by
        rw [← T.coe_descendantBE_eq_biUnion_children hv]; exact Finset.mem_coe.mpr hvb
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hmem
      obtain ⟨w, hw, hwb⟩ := hmem
      exact ⟨⟨⟨w, hw⟩, ⟨b, hwb⟩⟩, rfl⟩⟩

@[simp]
theorem IsTreeStructured.sigmaChildrenDescendantEquiv_coe {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v ≠ .be)
    (x : Σ w : T.children v, T.descendantBE w.1) :
    ((hT.sigmaChildrenDescendantEquiv hv x : T.descendantBE v) : T.BasicEvent) = x.2.1 := by rfl

end BasicAPI
end FaultTree
end GatesAndStructure

/-- Scoped finite enumeration of Boolean vectors `ι → Bool` for any finite index type `ι`, avoiding
`[DecidableEq ι]` binders via classical decidability inside `Pi.instFintype`. -/
noncomputable scoped instance instFintypeFunBool {ι : Type*} [Fintype ι] :
    Fintype (ι → Bool) :=
  @Pi.instFintype ι (fun _ ↦ Bool) (Classical.decEq ι) _ _

namespace FaultTree
section StructureFunction
variable {V : Type*} [Fintype V] (T : FaultTree V)

/-- A Boolean status vector assigning `true` (failed) or `false` (operational) to each basic event
of `T`. -/
abbrev StatusVec : Type _ := T.BasicEvent → Bool

/-- Equivalence between `T.BasicEvent` and `T.descendantBE T.root`, since every basic event is
reachable from `T.root`. -/
noncomputable def basicEventEquivDescendantBERoot : T.BasicEvent ≃ T.descendantBE T.root where
  toFun b := ⟨b, T.descendantBE_root ▸ Finset.mem_univ b⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem basicEventEquivDescendantBERoot_symm_apply (u : T.descendantBE T.root) :
    T.basicEventEquivDescendantBERoot.symm u = u.1 := by rfl

/-- Well-foundedness of the child relation `fun w v ↦ T.graph.Adj v w` on a finite acyclic fault
tree `T`. -/
theorem wellFounded_adj_flip : WellFounded (fun w v : V ↦ T.graph.Adj v w) := by
  have : IsTrans V (flip (TransGen T.graph.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen T.graph.Adj)) := ⟨T.isAcyclic⟩
  exact Subrelation.wf (fun {_ _} h ↦ TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen T.graph.Adj)))

/-- Bottom-up structural induction principle along children in a fault tree `T`. -/
theorem adj_induction {motive : V → Prop}
    (h : ∀ v : V, (∀ w ∈ T.children v, motive w) → motive v) (v : V) : motive v :=
  T.wellFounded_adj_flip.induction v fun u ih ↦ h u fun w hw ↦ ih w (mem_children_iff.mp hw)

/-- The node-level structure function $S_T(v, \vec{b})$ evaluating failure propagation at vertex
`v` under status vector `b`. -/
noncomputable def structureFunc (v : V) (b : T.StatusVec) : Bool :=
  T.wellFounded_adj_flip.fix
    (fun u rec ↦
      match hu : T.gateType u with
      | .be => b ⟨u, hu⟩
      | .or => (T.children u).attach.sup fun w ↦ rec w.1 (mem_children_iff.mp w.2)
      | .and => (T.children u).attach.inf fun w ↦ rec w.1 (mem_children_iff.mp w.2)) v

private lemma structureFunc_unfold (v : V) (b : T.StatusVec) :
    T.structureFunc v b =
      match hv : T.gateType v with
      | .be => b ⟨v, hv⟩
      | .or => (T.children v).attach.sup fun w ↦ T.structureFunc w.1 b
      | .and => (T.children v).attach.inf fun w ↦ T.structureFunc w.1 b :=
  T.wellFounded_adj_flip.fix_eq _ v

/-- At a basic event `v`, `T.structureFunc v b` evaluates the component `b ⟨v, hv⟩`. -/
theorem structureFunc_be {v : V} (hv : T.gateType v = .be) (b : T.StatusVec) :
    T.structureFunc v b = b ⟨v, hv⟩ := by
  rw [T.structureFunc_unfold v b]; split <;> simp_all

/-- At an `OR` gate `v`, `T.structureFunc v b` is the Boolean supremum across `T.children v`. -/
theorem structureFunc_or {v : V} (hv : T.gateType v = .or) (b : T.StatusVec) :
    T.structureFunc v b = (T.children v).sup fun w ↦ T.structureFunc w b := by
  rw [T.structureFunc_unfold v b]
  split <;> [simp_all; exact Finset.sup_attach (T.children v) fun w ↦ T.structureFunc w b; simp_all]

/-- An `OR` gate `v` evaluates to `true` iff at least one child evaluates to `true`. -/
theorem structureFunc_or_eq_true_iff {v : V} (hv : T.gateType v = .or) (b : T.StatusVec) :
    T.structureFunc v b = true ↔ ∃ w ∈ T.children v, T.structureFunc w b = true := by
  rw [T.structureFunc_or hv b]; exact Finset.sup_eq_top_iff

/-- An `OR` gate `v` evaluates to `false` iff every child evaluates to `false`. -/
theorem structureFunc_or_eq_false_iff {v : V} (hv : T.gateType v = .or) (b : T.StatusVec) :
    T.structureFunc v b = false ↔ ∀ w ∈ T.children v, T.structureFunc w b = false := by
  rw [← Bool.not_eq_true, T.structureFunc_or_eq_true_iff hv b]
  push Not; simp only [Bool.not_eq_true]

/-- At an `AND` gate `v`, `T.structureFunc v b` is the Boolean infimum across `T.children v`. -/
theorem structureFunc_and {v : V} (hv : T.gateType v = .and) (b : T.StatusVec) :
    T.structureFunc v b = (T.children v).inf fun w ↦ T.structureFunc w b := by
  rw [T.structureFunc_unfold v b]
  split <;> [simp_all; simp_all; exact Finset.inf_attach (T.children v) fun w ↦ T.structureFunc w b]

/-- An `AND` gate `v` evaluates to `true` iff every child evaluates to `true`. -/
theorem structureFunc_and_eq_true_iff {v : V} (hv : T.gateType v = .and) (b : T.StatusVec) :
    T.structureFunc v b = true ↔ ∀ w ∈ T.children v, T.structureFunc w b = true := by
  rw [T.structureFunc_and hv b]
  change (T.children v).inf (fun w ↦ T.structureFunc w b) = (⊤ : Bool) ↔
    ∀ w ∈ T.children v, T.structureFunc w b = (⊤ : Bool)
  simp only [← top_le_iff, Finset.le_inf_iff]

/-- An `AND` gate `v` evaluates to `false` iff at least one child evaluates to `false`. -/
theorem structureFunc_and_eq_false_iff {v : V} (hv : T.gateType v = .and) (b : T.StatusVec) :
    T.structureFunc v b = false ↔ ∃ w ∈ T.children v, T.structureFunc w b = false := by
  rw [← Bool.not_eq_true, T.structureFunc_and_eq_true_iff hv b]
  push Not; simp only [Bool.not_eq_true]

/-- The top-event structure function $S_T(\vec{b}) := S_T(R_T, \vec{b})$ at the root of `T`. -/
noncomputable def rootStructureFunc (b : T.StatusVec) : Bool := T.structureFunc T.root b

lemma rootStructureFunc_def (b : T.StatusVec) :
    T.rootStructureFunc b = T.structureFunc T.root b := by rfl

/-- A status vector `b` is a cut set of `T` if it causes top-event failure
(`T.rootStructureFunc b = true`). -/
def IsCutSet (b : T.StatusVec) : Prop := T.rootStructureFunc b = true

lemma isCutSet_def (b : T.StatusVec) : T.IsCutSet b = (T.rootStructureFunc b = true) := by rfl

@[simp, grind =]
theorem isCutSet_iff {T : FaultTree V} {b : T.StatusVec} :
    T.IsCutSet b ↔ T.rootStructureFunc b = true := by rw [isCutSet_def]

/-- The finite set $\mathcal{C}_T$ of all cut sets of `T`. -/
noncomputable def cutSets : Finset T.StatusVec :=
  Finset.univ.filter fun b ↦ T.rootStructureFunc b = true

lemma cutSets_def : T.cutSets = Finset.univ.filter fun b ↦ T.rootStructureFunc b = true := by rfl

@[simp, grind =]
theorem mem_cutSets_iff {T : FaultTree V} {b : T.StatusVec} :
    b ∈ T.cutSets ↔ T.rootStructureFunc b = true := by simp [cutSets_def]

/-- Coherence of static fault trees: for every node `v`, `T.structureFunc v` is monotone in the
status vector `b`. -/
theorem structureFunc_mono (v : V) : Monotone (T.structureFunc v) := by
  refine T.adj_induction (motive := fun u ↦ Monotone (T.structureFunc u)) (fun u ih b₁ b₂ hb ↦ ?_) v
  rcases hu : T.gateType u with _ | _ | _
  · rw [T.structureFunc_be hu, T.structureFunc_be hu]; exact hb ⟨u, hu⟩
  · rw [T.structureFunc_or hu, T.structureFunc_or hu]
    exact Finset.sup_mono_fun fun w hw ↦ ih w hw hb
  · rw [T.structureFunc_and hu, T.structureFunc_and hu]
    exact Finset.inf_mono_fun fun w hw ↦ ih w hw hb

/-- Coherence at the root: `T.rootStructureFunc` is monotone in the status vector `b`. -/
theorem rootStructureFunc_mono : Monotone T.rootStructureFunc := by
  intro b₁ b₂ hb
  rw [T.rootStructureFunc_def, T.rootStructureFunc_def]
  exact T.structureFunc_mono T.root hb

/-- Locality of failure propagation: `T.structureFunc v b` depends only on the status of basic
events in `T.descendantBE v`. -/
theorem structureFunc_eq_of_eqOn_descendantBE {v : V} {b₁ b₂ : T.StatusVec}
    (h : ∀ u ∈ T.descendantBE v, b₁ u = b₂ u) :
    T.structureFunc v b₁ = T.structureFunc v b₂ := by
  refine T.adj_induction
    (motive := fun x ↦ (∀ u ∈ T.descendantBE x, b₁ u = b₂ u) →
      T.structureFunc x b₁ = T.structureFunc x b₂)
    (fun x ih h_eq ↦ ?_) v h
  rcases hx : T.gateType x with _ | _ | _
  · rw [T.structureFunc_be hx, T.structureFunc_be hx]
    exact h_eq ⟨x, hx⟩ (mem_descendantBE_iff.mpr .refl)
  · rw [T.structureFunc_or hx, T.structureFunc_or hx]
    refine Finset.sup_congr rfl fun w hw ↦ ih w hw fun u hu ↦ h_eq u ?_
    exact mem_descendantBE_iff.mpr
      (ReflTransGen.head (mem_children_iff.mp hw) (mem_descendantBE_iff.mp hu))
  · rw [T.structureFunc_and hx, T.structureFunc_and hx]
    refine Finset.inf_congr rfl fun w hw ↦ ih w hw fun u hu ↦ h_eq u ?_
    exact mem_descendantBE_iff.mpr
      (ReflTransGen.head (mem_children_iff.mp hw) (mem_descendantBE_iff.mp hu))

/-- Subtree-restricted structure function at node `v`, taking status assignments only on
`T.descendantBE v`. -/
noncomputable def restrictedStructureFunc (v : V) (b : T.descendantBE v → Bool) : Bool :=
  T.structureFunc v fun u ↦
    @dite Bool (u ∈ T.descendantBE v) (Classical.dec _) (fun hu ↦ b ⟨u, hu⟩) (fun _ ↦ false)

lemma restrictedStructureFunc_def (v : V) (b : T.descendantBE v → Bool) :
    T.restrictedStructureFunc v b =
      T.structureFunc v fun u ↦
        @dite Bool (u ∈ T.descendantBE v) (Classical.dec _)
          (fun hu ↦ b ⟨u, hu⟩) (fun _ ↦ false) := by rfl

/-- Evaluating `T.structureFunc v` on a full status vector agrees with `T.restrictedStructureFunc v`
on its restriction to `T.descendantBE v`. -/
theorem structureFunc_eq_restrictedStructureFunc (v : V) (b : T.StatusVec) :
    T.structureFunc v b = T.restrictedStructureFunc v (fun u ↦ b u.1) := by
  rw [T.restrictedStructureFunc_def]
  exact T.structureFunc_eq_of_eqOn_descendantBE fun u hu ↦
    (dite_eq_left (t := fun h ↦ b (⟨u, h⟩ : T.descendantBE v).1) hu).symm

/-- `T.restrictedStructureFunc v` is monotone on `T.descendantBE v → Bool`. -/
theorem restrictedStructureFunc_mono (v : V) : Monotone (T.restrictedStructureFunc v) := by
  intro b₁ b₂ hb
  rw [T.restrictedStructureFunc_def, T.restrictedStructureFunc_def]
  refine T.structureFunc_mono v fun u ↦ ?_
  by_cases hu : u ∈ T.descendantBE v
  · rw [dite_eq_left hu, dite_eq_left hu]; exact hb ⟨u, hu⟩
  · rw [dite_eq_right hu, dite_eq_right hu]

end StructureFunction
end FaultTree
end Papers.arxiv_2507_02886
