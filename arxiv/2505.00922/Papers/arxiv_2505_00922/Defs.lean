module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cluster Deletion and Clique Partition Foundations

Foundational definitions and basic lemmas for cluster graphs, clique partitions, cluster
deletion, optimal objective values, maximum cliques, and cut boundaries from Galesi, Huynh,
Patey, and Ranjbar (`arXiv:2505.00922v2`, Sections 1, 2, 3, 5, 6, and Appendix A).

Reuses the canonical `SimpleGraph.IsClusterGraph` (`P₃`-free / transitive adjacency) from
`PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph` and `SimpleGraph.IsMaximumClique` /
`SimpleGraph.cliqueNum` from `Mathlib.Combinatorics.SimpleGraph.Clique`.

## Main declarations

* `Papers.arxiv_2505_00922.isClusterGraph_iff_forall_connectedComponent_isClique`:
  characterization of cluster graphs as disjoint unions of cliques (connected components are
  cliques).
* `Papers.arxiv_2505_00922.CliquePartition`,
  `Papers.arxiv_2505_00922.CliquePartition.singletons`,
  `Papers.arxiv_2505_00922.CliquePartition.existsUnique_mem_parts`,
  `Papers.arxiv_2505_00922.CliquePartition.partOf`,
  `Papers.arxiv_2505_00922.CliquePartition.sum_card_parts`,
  `Papers.arxiv_2505_00922.CliquePartition.mapIso`:
  finite vertex partitions into nonempty cliques, unique part assignment, and isomorphism transport.
* `Papers.arxiv_2505_00922.CliquePartition.edgeCount`,
  `Papers.arxiv_2505_00922.CliquePartition.two_mul_edgeCount_eq_sum_partOf`,
  `Papers.arxiv_2505_00922.CliquePartition.internalEdges`,
  `Papers.arxiv_2505_00922.CliquePartition.deletedEdges`,
  `Papers.arxiv_2505_00922.CliquePartition.deletedEdgeCount`,
  `Papers.arxiv_2505_00922.CliquePartition.isClusterGraph_deleteEdges`,
  `Papers.arxiv_2505_00922.exists_cliquePartition_of_isClusterGraph_deleteEdges`:
  internal edge set `E(X)`, deleted edge set `E(\bar{X})`, and exact equivalence between clique
  partitions and cluster-deletion edge sets.
* `Papers.arxiv_2505_00922.optCliquePartitionEdges`,
  `Papers.arxiv_2505_00922.CliquePartition.IsOptimal`,
  `Papers.arxiv_2505_00922.optClusterDeletionEdges`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_add_optClusterDeletionEdges`:
  optimal clique partition and cluster deletion objective values and their exact duality.
* `Papers.arxiv_2505_00922.nonempty_of_isMaximumClique`,
  `Papers.arxiv_2505_00922.exists_isMaximumClique`,
  `Papers.arxiv_2505_00922.isMaximumClique_iff_isClique_and_card_eq`,
  `Papers.arxiv_2505_00922.maxCliqueEdges`,
  `Papers.arxiv_2505_00922.cutEdges`, `Papers.arxiv_2505_00922.cutSize`:
  maximum-clique helpers on Mathlib's `SimpleGraph.IsMaximumClique`, `ω'(G)`, and cut boundary
  `δ(X)`.

## Source correspondence

* Section 1 (`\cd`, `\cp`) & Section 2 (`P₃`-free characterization, `E(X)`, `E(\bar{X})`):
  `isClusterGraph_iff_forall_connectedComponent_isClique`, `CliquePartition`,
  `CliquePartition.edgeCount`, `CliquePartition.internalEdges`, `CliquePartition.deletedEdges`,
  `CliquePartition.isClusterGraph_deleteEdges`,
  `exists_cliquePartition_of_isClusterGraph_deleteEdges`, `optCliquePartitionEdges`,
  `optClusterDeletionEdges`, `optCliquePartitionEdges_add_optClusterDeletionEdges`.
* Section 1 & 6 (`\omega(G)`, `\omega'(G)`): `maxCliqueEdges`.
* Section 5 (`\delta(X)`): `cutEdges`, `cutSize`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

/-! ### Cluster graphs as disjoint unions of cliques -/

section ClusterGraphs

variable {V : Type*} {G : SimpleGraph V}

private lemma adj_of_walk_of_isClusterGraph (hG : G.IsClusterGraph) {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : G.Adj u v := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons u x v hux pxv ih =>
    by_cases hxv : x = v
    · subst hxv; exact hux
    · exact hG hux (ih hxv) hne

/-- In a cluster graph, any two distinct reachable vertices are adjacent. -/
theorem adj_of_reachable_of_isClusterGraph (hG : G.IsClusterGraph) {u v : V}
    (h : G.Reachable u v) (hne : u ≠ v) : G.Adj u v :=
  h.elim fun p ↦ adj_of_walk_of_isClusterGraph hG p hne

/-- Every connected component of a cluster graph is a clique. -/
theorem isClique_supp_of_isClusterGraph (hG : G.IsClusterGraph) (c : G.ConnectedComponent) :
    G.IsClique c.supp := fun _ hu _ hv hne ↦
  adj_of_reachable_of_isClusterGraph hG (ConnectedComponent.exact (hu.trans hv.symm)) hne

/-- A simple graph is a cluster graph (`P₃`-free) if and only if every connected component is a
clique (Section 1, line 184; Section 2, line 270). -/
theorem isClusterGraph_iff_forall_connectedComponent_isClique :
    G.IsClusterGraph ↔ ∀ c : G.ConnectedComponent, G.IsClique c.supp := by
  refine ⟨fun hG ↦ isClique_supp_of_isClusterGraph hG, fun hc u v w huv hvw hne ↦ ?_⟩
  have hreach : G.Reachable u w := huv.reachable.trans hvw.reachable
  exact hc (G.connectedComponentMk u) rfl (ConnectedComponent.sound hreach.symm) hne

end ClusterGraphs

/-! ### Clique partitions -/

section CliquePartitionDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A *clique partition* of a finite simple graph `G` is a finite collection of pairwise disjoint
nonempty cliques of `G` whose union is the entire vertex set `V`. -/
@[ext]
structure CliquePartition (G : SimpleGraph V) where
  /-- The family of nonempty vertex cliques forming the partition of `V`. -/
  parts : Finset (Finset V)
  /-- Every part in a clique partition is nonempty. -/
  nonempty : ∀ ⦃X : Finset V⦄, X ∈ parts → X.Nonempty
  /-- Distinct parts in a clique partition are disjoint. -/
  pairwiseDisjoint : (parts : Set (Finset V)).PairwiseDisjoint id
  /-- The union of the parts of a clique partition covers all vertices. -/
  biUnion_eq_univ : parts.biUnion id = Finset.univ
  /-- Every part in a clique partition is a clique of `G`. -/
  isClique : ∀ ⦃X : Finset V⦄, X ∈ parts → G.IsClique (X : Set V)

namespace CliquePartition

variable {G : SimpleGraph V}

/-- The projection `CliquePartition.parts` is injective. -/
theorem parts_injective : Function.Injective (parts (G := G)) :=
  fun _ _ h ↦ CliquePartition.ext h

instance instDecidableEqCliquePartition : DecidableEq (CliquePartition G) :=
  parts_injective.decidableEq

instance instFiniteCliquePartition : Finite (CliquePartition G) :=
  Finite.of_injective parts parts_injective

noncomputable instance instFintypeCliquePartition : Fintype (CliquePartition G) :=
  Fintype.ofFinite (CliquePartition G)

/-- The trivial clique partition of `G` whose parts are all singleton vertex sets `{v}`. -/
def singletons (G : SimpleGraph V) : CliquePartition G where
  parts := Finset.univ.image (fun v : V ↦ ({v} : Finset V))
  nonempty X hX := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.singleton_nonempty v
  pairwiseDisjoint := by
    intro X hX Y hY hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    refine Finset.disjoint_singleton.mpr fun huv ↦ hne ?_
    rw [huv]
  biUnion_eq_univ := by
    ext v
    simp
  isClique X hX := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    simp

/-- Membership characterization of the parts of `CliquePartition.singletons G`. -/
@[simp]
theorem mem_singletons_parts_iff (G : SimpleGraph V) {X : Finset V} :
    X ∈ (singletons G).parts ↔ ∃ v : V, ({v} : Finset V) = X := by
  simp [singletons]

instance instInhabitedCliquePartition (G : SimpleGraph V) : Inhabited (CliquePartition G) :=
  ⟨singletons G⟩

/-- Every vertex `v : V` belongs to a unique part of any clique partition `P`. -/
theorem existsUnique_mem_parts (P : CliquePartition G) (v : V) :
    ∃! X : Finset V, X ∈ P.parts ∧ v ∈ X := by
  have hv : v ∈ P.parts.biUnion id := by rw [P.biUnion_eq_univ]; exact Finset.mem_univ v
  obtain ⟨X, hXP, hvX⟩ := Finset.mem_biUnion.mp hv
  refine ⟨X, ⟨hXP, hvX⟩, fun Y ⟨hYP, hvY⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hYP hXP hne) hvY hvX

/-- The unique clique in `P.parts` containing the vertex `v`. -/
noncomputable def partOf (P : CliquePartition G) (v : V) : Finset V :=
  Classical.choose (P.existsUnique_mem_parts v).exists

/-- The part `P.partOf v` belongs to `P.parts`. -/
@[simp]
theorem partOf_mem_parts (P : CliquePartition G) (v : V) : P.partOf v ∈ P.parts :=
  (Classical.choose_spec (P.existsUnique_mem_parts v).exists).1

/-- Every vertex `v` belongs to `P.partOf v`. -/
@[simp]
theorem mem_partOf (P : CliquePartition G) (v : V) : v ∈ P.partOf v :=
  (Classical.choose_spec (P.existsUnique_mem_parts v).exists).2

/-- Characterization of `P.partOf v = X`: `X ∈ P.parts` and `v ∈ X`. -/
theorem partOf_eq_iff (P : CliquePartition G) {v : V} {X : Finset V} :
    P.partOf v = X ↔ X ∈ P.parts ∧ v ∈ X := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact ⟨P.partOf_mem_parts v, P.mem_partOf v⟩
  · exact (P.existsUnique_mem_parts v).unique ⟨P.partOf_mem_parts v, P.mem_partOf v⟩ h

/-- A vertex `u` lies in `P.partOf v` if and only if `P.partOf u = P.partOf v`. -/
theorem mem_partOf_iff (P : CliquePartition G) {u v : V} :
    u ∈ P.partOf v ↔ P.partOf u = P.partOf v :=
  ⟨fun hu ↦ P.partOf_eq_iff.mpr ⟨P.partOf_mem_parts v, hu⟩,
    fun heq ↦ heq ▸ P.mem_partOf u⟩

/-- Distinct vertices lying in the same part of a clique partition are adjacent in `G`. -/
theorem adj_of_partOf_eq (P : CliquePartition G) {u v : V}
    (h : P.partOf u = P.partOf v) (hne : u ≠ v) : G.Adj u v :=
  P.isClique (P.partOf_mem_parts u) (P.mem_partOf u) (h ▸ P.mem_partOf v) hne

/-- The sum of the cardinalities of the parts in any clique partition of `G` equals
`Fintype.card V`. -/
theorem sum_card_parts (P : CliquePartition G) : ∑ X ∈ P.parts, X.card = Fintype.card V := by
  rw [← Finset.card_univ, ← P.biUnion_eq_univ,
    Finset.card_biUnion (fun X hX Y hY hne ↦ P.pairwiseDisjoint hX hY hne)]
  rfl

/-- The single-part clique partition `{Finset.univ}` of the complete graph `⊤` on a nonempty
finite vertex type. -/
def top [Nonempty V] : CliquePartition (⊤ : SimpleGraph V) where
  parts := {Finset.univ}
  nonempty X hX := by
    rw [Finset.mem_singleton.mp hX]
    exact Finset.univ_nonempty
  pairwiseDisjoint := by simp
  biUnion_eq_univ := by simp
  isClique X hX := by simp

/-- Transport a clique partition along a graph isomorphism `e : G ≃g H`. -/
def mapIso {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (e : G ≃g H) (P : CliquePartition G) : CliquePartition H where
  parts := P.parts.image (Finset.map e.toEmbedding.toEmbedding)
  nonempty Y hY := by
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    exact (P.nonempty hX).map
  pairwiseDisjoint := by
    intro Y₁ h₁ Y₂ h₂ hne
    obtain ⟨X₁, hX₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨X₂, hX₂, rfl⟩ := Finset.mem_image.mp h₂
    have hXne : X₁ ≠ X₂ := fun heq ↦ hne (by rw [heq])
    exact (Finset.disjoint_map _).mpr (P.pairwiseDisjoint hX₁ hX₂ hXne)
  biUnion_eq_univ := by
    ext w
    simp only [Finset.mem_univ, iff_true]
    have hv : e.symm w ∈ P.parts.biUnion id := by
      rw [P.biUnion_eq_univ]
      exact Finset.mem_univ _
    obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨X.map e.toEmbedding.toEmbedding,
      Finset.mem_image_of_mem _ hX, Finset.mem_map.mpr ⟨e.symm w, hvX, e.apply_symm_apply w⟩⟩
  isClique Y hY := by
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact e.map_adj_iff.mpr (P.isClique hX ha hb (e.injective.ne_iff.mp hne))

end CliquePartition

end CliquePartitionDef

/-! ### Internal edges, deleted edges, and cluster deletion equivalence -/

section EdgeCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace CliquePartition

/-- The number of internal edges `∑ X ∈ P.parts, X.card.choose 2` of a clique partition `P`. -/
def edgeCount (P : CliquePartition G) : ℕ :=
  ∑ X ∈ P.parts, X.card.choose 2

/-- Definitional expansion of `CliquePartition.edgeCount`. -/
lemma edgeCount_def (P : CliquePartition G) :
    P.edgeCount = ∑ X ∈ P.parts, X.card.choose 2 :=
  rfl

/-- The singleton clique partition has `0` internal edges. -/
@[simp]
theorem edgeCount_singletons (G : SimpleGraph V) : (singletons G).edgeCount = 0 := by
  rw [edgeCount_def]
  refine Finset.sum_eq_zero fun X hX ↦ ?_
  obtain ⟨v, rfl⟩ := (mem_singletons_parts_iff G).mp hX
  simp

/-- The single-part clique partition of `⊤` has `(Fintype.card V).choose 2` internal edges. -/
@[simp]
theorem edgeCount_top [Nonempty V] :
    (CliquePartition.top (V := V)).edgeCount = (Fintype.card V).choose 2 := by
  simp [edgeCount_def, CliquePartition.top]

/-- Transporting a clique partition along a graph isomorphism preserves `edgeCount`. -/
@[simp]
theorem edgeCount_mapIso {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (e : G ≃g H) (P : CliquePartition G) : (P.mapIso e).edgeCount = P.edgeCount := by
  rw [edgeCount_def, edgeCount_def, mapIso]
  dsimp only
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.card_map]
  · intro X₁ _ X₂ _ hEq
    exact Finset.map_injective _ hEq

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  exact Nat.mul_div_cancel' heven.two_dvd

/-- Twice the internal edge count equals `∑ X ∈ P.parts, X.card * (X.card - 1)`. -/
theorem two_mul_edgeCount (P : CliquePartition G) :
    2 * P.edgeCount = ∑ X ∈ P.parts, X.card * (X.card - 1) := by
  rw [edgeCount_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ two_mul_choose_two X.card

/-- Vertex-wise degree-sum identity for a clique partition:
`2 * P.edgeCount = ∑ v : V, ((P.partOf v).card - 1)`. -/
theorem two_mul_edgeCount_eq_sum_partOf (P : CliquePartition G) :
    2 * P.edgeCount = ∑ v : V, ((P.partOf v).card - 1) := by
  rw [P.two_mul_edgeCount]
  symm
  calc ∑ v : V, ((P.partOf v).card - 1)
      = ∑ v ∈ P.parts.biUnion id, ((P.partOf v).card - 1) := by rw [P.biUnion_eq_univ]
    _ = ∑ X ∈ P.parts, ∑ v ∈ X, ((P.partOf v).card - 1) :=
        Finset.sum_biUnion fun X hX Y hY hne ↦ P.pairwiseDisjoint hX hY hne
    _ = ∑ X ∈ P.parts, X.card * (X.card - 1) := by
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        have hcon : ∀ v ∈ X, (P.partOf v).card - 1 = X.card - 1 := fun v hv ↦ by
          rw [P.partOf_eq_iff.mpr ⟨hX, hv⟩]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]

/-- The finset `E(X)` of internal edges contained in the cliques of a clique partition `P`. -/
def internalEdges (P : CliquePartition G) : Finset (Sym2 V) :=
  P.parts.biUnion (fun X ↦ X.offDiag.image Sym2.mk.uncurry)

/-- Definitional expansion of `CliquePartition.internalEdges`. -/
lemma internalEdges_def (P : CliquePartition G) :
    P.internalEdges = P.parts.biUnion (fun X ↦ X.offDiag.image Sym2.mk.uncurry) :=
  rfl

/-- Characterization of membership in `P.internalEdges` for a pair `s(u, v)`. -/
theorem mem_internalEdges_iff (P : CliquePartition G) {u v : V} :
    s(u, v) ∈ P.internalEdges ↔ u ≠ v ∧ ∃ X ∈ P.parts, u ∈ X ∧ v ∈ X := by
  simp only [internalEdges_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag,
    Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hXP, a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hab, X, hXP, ha, hb⟩
    · exact ⟨hab.symm, X, hXP, hb, ha⟩
  · rintro ⟨hne, X, hXP, hu, hv⟩
    exact ⟨X, hXP, u, v, ⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- A pair `s(u, v)` belongs to `P.internalEdges` if and only if `u ≠ v` and `u, v` lie in the
same part of `P`. -/
theorem mem_internalEdges_iff_partOf (P : CliquePartition G) {u v : V} :
    s(u, v) ∈ P.internalEdges ↔ u ≠ v ∧ P.partOf u = P.partOf v := by
  rw [P.mem_internalEdges_iff]
  refine ⟨fun ⟨hne, X, hXP, hu, hv⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, heq⟩ ↦ ?_⟩
  · rw [P.partOf_eq_iff.mpr ⟨hXP, hu⟩, P.partOf_eq_iff.mpr ⟨hXP, hv⟩]
  · exact ⟨hne, P.partOf u, P.partOf_mem_parts u, P.mem_partOf u, heq ▸ P.mem_partOf v⟩

/-- The cardinality of `P.internalEdges` equals `P.edgeCount`. -/
theorem card_internalEdges (P : CliquePartition G) : P.internalEdges.card = P.edgeCount := by
  rw [internalEdges_def, edgeCount_def, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun X _ ↦ Sym2.card_image_offDiag X
  · intro X hX Y hY hne
    refine Finset.disjoint_left.mpr fun e heX heY ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp heX
    obtain ⟨⟨c, d⟩, hcd, heq'⟩ := Finset.mem_image.mp heY
    rw [Finset.mem_offDiag] at hab hcd
    have huX : u ∈ X := by
      rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab.1
      · exact hab.2.1
    have huY : u ∈ Y := by
      rcases Sym2.eq_iff.mp heq'.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd.1
      · exact hcd.2.1
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hX hY hne) huX huY

section DecidableAdj

variable [DecidableRel G.Adj]

/-- Every internal edge of a clique partition `P` is an edge of `G`. -/
theorem internalEdges_subset_edgeFinset (P : CliquePartition G) :
    P.internalEdges ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hne, X, hXP, hu, hv⟩ := P.mem_internalEdges_iff.mp he
  exact mem_edgeFinset.mpr (P.isClique hXP hu hv hne)

/-- Characterization of `P.internalEdges` as the edges of `G` with both endpoints in a common
part of `P`. -/
theorem internalEdges_eq_filter (P : CliquePartition G) :
    P.internalEdges = G.edgeFinset.filter (fun e ↦ ∃ X ∈ P.parts, ∀ v ∈ e, v ∈ X) := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
    P.mem_internalEdges_iff]
  refine ⟨fun ⟨hne, X, hXP, hu, hv⟩ ↦ ?_, fun ⟨hadj, X, hXP, hmem⟩ ↦ ?_⟩
  · exact ⟨P.isClique hXP hu hv hne, X, hXP, fun w hw ↦ hw.elim (· ▸ hu) (· ▸ hv)⟩
  · exact ⟨hadj.ne, X, hXP, hmem u (Or.inl rfl), hmem v (Or.inr rfl)⟩

/-- The internal edge count of any clique partition of `G` is at most `G.edgeFinset.card`. -/
theorem edgeCount_le_card_edgeFinset (P : CliquePartition G) :
    P.edgeCount ≤ G.edgeFinset.card := by
  rw [← P.card_internalEdges]
  exact Finset.card_le_card P.internalEdges_subset_edgeFinset

/-- The finset `E(\bar{X})` of edges of `G` deleted by a clique partition `P`. -/
def deletedEdges (P : CliquePartition G) : Finset (Sym2 V) :=
  G.edgeFinset \ P.internalEdges

/-- Definitional expansion of `CliquePartition.deletedEdges`. -/
lemma deletedEdges_def (P : CliquePartition G) :
    P.deletedEdges = G.edgeFinset \ P.internalEdges :=
  rfl

/-- An edge `s(u, v)` belongs to `P.deletedEdges` if and only if `G.Adj u v` and `u, v` lie in
different parts of `P`. -/
theorem mem_deletedEdges_iff (P : CliquePartition G) {u v : V} :
    s(u, v) ∈ P.deletedEdges ↔ G.Adj u v ∧ P.partOf u ≠ P.partOf v := by
  rw [deletedEdges_def, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet,
    P.mem_internalEdges_iff_partOf]
  exact ⟨fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun heq ↦ hnot ⟨hadj.ne, heq⟩⟩,
    fun ⟨hadj, hne⟩ ↦ ⟨hadj, fun ⟨_, heq⟩ ↦ hne heq⟩⟩

/-- The number of edges of `G` deleted by a clique partition `P`. -/
def deletedEdgeCount (P : CliquePartition G) : ℕ :=
  G.edgeFinset.card - P.edgeCount

/-- Definitional expansion of `CliquePartition.deletedEdgeCount`. -/
lemma deletedEdgeCount_def (P : CliquePartition G) :
    P.deletedEdgeCount = G.edgeFinset.card - P.edgeCount :=
  rfl

/-- The cardinality of `P.deletedEdges` equals `P.deletedEdgeCount`. -/
theorem card_deletedEdges (P : CliquePartition G) :
    P.deletedEdges.card = P.deletedEdgeCount := by
  rw [deletedEdges_def, Finset.card_sdiff_of_subset P.internalEdges_subset_edgeFinset,
    P.card_internalEdges, deletedEdgeCount_def]

/-- For every clique partition `P` of `G`, `P.edgeCount + P.deletedEdgeCount = G.edgeFinset.card`.
-/
theorem edgeCount_add_deletedEdgeCount (P : CliquePartition G) :
    P.edgeCount + P.deletedEdgeCount = G.edgeFinset.card := by
  have hle := P.edgeCount_le_card_edgeFinset
  rw [deletedEdgeCount_def]
  omega

/-- Deleting `P.deletedEdges` from `G` yields a cluster graph. -/
theorem isClusterGraph_deleteEdges (P : CliquePartition G) :
    (G.deleteEdges (P.deletedEdges : Set (Sym2 V))).IsClusterGraph := by
  rw [isClusterGraph_iff]
  intro u v w huv hvw hne
  rw [deleteEdges_adj, Finset.mem_coe, P.mem_deletedEdges_iff] at huv hvw ⊢
  have hpuv : P.partOf u = P.partOf v := by
    by_contra hc
    exact huv.2 ⟨huv.1, hc⟩
  have hpvw : P.partOf v = P.partOf w := by
    by_contra hc
    exact hvw.2 ⟨hvw.1, hc⟩
  have hpuw : P.partOf u = P.partOf w := hpuv.trans hpvw
  exact ⟨P.adj_of_partOf_eq hpuw hne, fun ⟨_, hc⟩ ↦ hc hpuw⟩

end DecidableAdj

end CliquePartition

/-- Given a set `S : Finset (Sym2 V)` whose deletion turns `G` into a cluster graph, the
connected components of `G.deleteEdges S` form a clique partition `P` of `G` with
`P.deletedEdges ⊆ S` and `P.deletedEdgeCount ≤ S.card`. -/
theorem exists_cliquePartition_of_isClusterGraph_deleteEdges {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : (G.deleteEdges (S : Set (Sym2 V))).IsClusterGraph) :
    ∃ P : CliquePartition G, P.deletedEdges ⊆ S ∧ P.deletedEdgeCount ≤ S.card := by
  classical
  let H := G.deleteEdges (S : Set (Sym2 V))
  let parts : Finset (Finset V) :=
    (Finset.univ : Finset V).image (fun v ↦ (H.connectedComponentMk v).supp.toFinset)
  let P : CliquePartition G :=
    { parts := parts
      nonempty := fun X hX ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
        exact ⟨v, Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff])⟩
      pairwiseDisjoint := fun X hX Y hY hne ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hY
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
        dsimp only [id_eq] at hv₁ hv₂
        rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv₁ hv₂
        rw [hv₁.symm.trans hv₂]
      biUnion_eq_univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        exact Finset.mem_biUnion.mpr ⟨(H.connectedComponentMk v).supp.toFinset,
          Finset.mem_image_of_mem _ (Finset.mem_univ v),
          Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff])⟩
      isClique := fun X hX ↦ by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hX
        intro u hu v hv hne
        rw [Finset.mem_coe, Set.mem_toFinset] at hu hv
        exact (deleteEdges_le _ : H ≤ G)
          (isClique_supp_of_isClusterGraph hS (H.connectedComponentMk w) hu hv hne) }
  have hsub : P.deletedEdges ⊆ S := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [P.deletedEdges_def, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet] at he
    by_contra hnotS
    have hadjH : H.Adj u v := deleteEdges_adj.mpr ⟨he.1, hnotS⟩
    have hc : H.connectedComponentMk u = H.connectedComponentMk v :=
      ConnectedComponent.sound hadjH.reachable
    apply he.2
    refine P.mem_internalEdges_iff.mpr ⟨hadjH.ne, (H.connectedComponentMk u).supp.toFinset,
      Finset.mem_image_of_mem _ (Finset.mem_univ u),
      Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff]), ?_⟩
    rw [hc]
    exact Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff])
  exact ⟨P, hsub, P.card_deletedEdges ▸ Finset.card_le_card hsub⟩

end EdgeCounting

/-! ### Optimal clique partitions and optimal cluster deletion -/

section Optimality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum number of internal edges over all clique partitions of `G` (`OPT_CP`). -/
noncomputable def optCliquePartitionEdges (G : SimpleGraph V) : ℕ :=
  (Finset.univ.image (CliquePartition.edgeCount (G := G))).max' (by simp)

/-- Definitional expansion of `optCliquePartitionEdges`. -/
lemma optCliquePartitionEdges_def (G : SimpleGraph V) :
    optCliquePartitionEdges G =
      (Finset.univ.image (CliquePartition.edgeCount (G := G))).max' (by simp) :=
  rfl

namespace CliquePartition

variable {G : SimpleGraph V}

/-- A clique partition `P` of `G` is *optimal* if its internal edge count equals
`optCliquePartitionEdges G`. -/
def IsOptimal (P : CliquePartition G) : Prop :=
  P.edgeCount = optCliquePartitionEdges G

/-- Definitional expansion of `CliquePartition.IsOptimal`. -/
lemma isOptimal_def (P : CliquePartition G) :
    P.IsOptimal = (P.edgeCount = optCliquePartitionEdges G) :=
  rfl

/-- Logical characterization of `CliquePartition.IsOptimal`. -/
@[simp, grind =]
theorem isOptimal_iff (P : CliquePartition G) :
    P.IsOptimal ↔ P.edgeCount = optCliquePartitionEdges G :=
  Iff.rfl

/-- Every clique partition `P` of `G` has at most `optCliquePartitionEdges G` internal edges. -/
theorem edgeCount_le_optCliquePartitionEdges (P : CliquePartition G) :
    P.edgeCount ≤ optCliquePartitionEdges G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ P))

end CliquePartition

/-- Every finite graph admits an optimal clique partition. -/
theorem exists_isOptimal_cliquePartition (G : SimpleGraph V) :
    ∃ P : CliquePartition G, P.IsOptimal := by
  have hmem := Finset.max'_mem (Finset.univ.image (CliquePartition.edgeCount (G := G))) (by simp)
  obtain ⟨P, _, hP⟩ := Finset.mem_image.mp hmem
  exact ⟨P, hP⟩

/-- A clique partition `P` is optimal if and only if no clique partition of `G` has more internal
edges. -/
theorem CliquePartition.isOptimal_iff_forall_le {G : SimpleGraph V} (P : CliquePartition G) :
    P.IsOptimal ↔ ∀ Q : CliquePartition G, Q.edgeCount ≤ P.edgeCount := by
  refine ⟨fun h Q ↦ h ▸ Q.edgeCount_le_optCliquePartitionEdges, fun h ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isOptimal_cliquePartition G
  exact le_antisymm P.edgeCount_le_optCliquePartitionEdges (hQ ▸ h Q)

/-- `optCliquePartitionEdges G` is at most `G.edgeFinset.card`. -/
theorem optCliquePartitionEdges_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    optCliquePartitionEdges G ≤ G.edgeFinset.card := by
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition G
  rw [← hP]
  exact P.edgeCount_le_card_edgeFinset

/-- The edgeless graph `⊥` has `optCliquePartitionEdges = 0`. -/
@[simp]
theorem optCliquePartitionEdges_bot : optCliquePartitionEdges (⊥ : SimpleGraph V) = 0 := by
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition (⊥ : SimpleGraph V)
  rw [← hP, CliquePartition.edgeCount_def]
  refine Finset.sum_eq_zero fun X hX ↦ ?_
  have hle : X.card ≤ 1 := Finset.card_le_one.mpr (isClique_bot_iff.mp (P.isClique hX))
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- The complete graph `⊤` has `optCliquePartitionEdges = (Fintype.card V).choose 2`. -/
@[simp]
theorem optCliquePartitionEdges_top :
    optCliquePartitionEdges (⊤ : SimpleGraph V) = (Fintype.card V).choose 2 := by
  by_cases hne : Nonempty V
  · refine le_antisymm ?_ ?_
    · have h := optCliquePartitionEdges_le_card_edgeFinset (⊤ : SimpleGraph V)
      rwa [card_edgeFinset_top_eq_card_choose_two] at h
    · simpa using (CliquePartition.top (V := V)).edgeCount_le_optCliquePartitionEdges
  · rw [not_nonempty_iff] at hne
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := optCliquePartitionEdges_le_card_edgeFinset (⊤ : SimpleGraph V)
    rw [card_edgeFinset_top_eq_card_choose_two, hcard] at hle
    rw [hcard]
    simpa using hle

/-- Graph isomorphisms preserve `optCliquePartitionEdges`. -/
theorem optCliquePartitionEdges_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    optCliquePartitionEdges G = optCliquePartitionEdges H := by
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition G
  obtain ⟨Q, hQ⟩ := exists_isOptimal_cliquePartition H
  refine le_antisymm ?_ ?_
  · rw [← hP, ← P.edgeCount_mapIso e]
    exact (P.mapIso e).edgeCount_le_optCliquePartitionEdges
  · rw [← hQ, ← Q.edgeCount_mapIso e.symm]
    exact (Q.mapIso e.symm).edgeCount_le_optCliquePartitionEdges

section ClusterDeletionOpt

/-- The minimum number of deleted edges over all clique partitions of `G` (`OPT_CD`). -/
noncomputable def optClusterDeletionEdges (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.image (CliquePartition.deletedEdgeCount (G := G))).min' (by simp)

/-- Definitional expansion of `optClusterDeletionEdges`. -/
lemma optClusterDeletionEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    optClusterDeletionEdges G =
      (Finset.univ.image (CliquePartition.deletedEdgeCount (G := G))).min' (by simp) :=
  rfl

/-- For every clique partition `P` of `G`, `optClusterDeletionEdges G ≤ P.deletedEdgeCount`. -/
theorem optClusterDeletionEdges_le_deletedEdgeCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : CliquePartition G) :
    optClusterDeletionEdges G ≤ P.deletedEdgeCount :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ P))

/-- Duality between optimal clique partitioning and optimal cluster deletion:
`optCliquePartitionEdges G + optClusterDeletionEdges G = G.edgeFinset.card`. -/
theorem optCliquePartitionEdges_add_optClusterDeletionEdges (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    optCliquePartitionEdges G + optClusterDeletionEdges G = G.edgeFinset.card := by
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition G
  have hmem := Finset.min'_mem (Finset.univ.image (CliquePartition.deletedEdgeCount (G := G)))
    (by simp)
  obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hmem
  rw [← optClusterDeletionEdges_def] at hQ
  have h1 : optCliquePartitionEdges G + optClusterDeletionEdges G ≤ G.edgeFinset.card := by
    have hle := optClusterDeletionEdges_le_deletedEdgeCount P
    have hsum := P.edgeCount_add_deletedEdgeCount
    rw [CliquePartition.isOptimal_iff] at hP
    omega
  have h2 : G.edgeFinset.card ≤ optCliquePartitionEdges G + optClusterDeletionEdges G := by
    have hle := Q.edgeCount_le_optCliquePartitionEdges
    have hsum := Q.edgeCount_add_deletedEdgeCount
    omega
  exact le_antisymm h1 h2

/-- A clique partition `P` is optimal if and only if its deleted edge count equals
`optClusterDeletionEdges G`. -/
theorem CliquePartition.isOptimal_iff_deletedEdgeCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : CliquePartition G) :
    P.IsOptimal ↔ P.deletedEdgeCount = optClusterDeletionEdges G := by
  rw [CliquePartition.isOptimal_iff]
  have hP := P.edgeCount_add_deletedEdgeCount
  have hopt := optCliquePartitionEdges_add_optClusterDeletionEdges G
  omega

/-- Any edge set `S` whose deletion leaves a cluster graph has cardinality at least
`optClusterDeletionEdges G`. -/
theorem optClusterDeletionEdges_le_card_of_isClusterGraph_deleteEdges {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset (Sym2 V)}
    (hS : (G.deleteEdges (S : Set (Sym2 V))).IsClusterGraph) :
    optClusterDeletionEdges G ≤ S.card := by
  obtain ⟨P, _, hcard⟩ := exists_cliquePartition_of_isClusterGraph_deleteEdges hS
  exact (optClusterDeletionEdges_le_deletedEdgeCount P).trans hcard

/-- There exists an edge subset `S ⊆ G.edgeFinset` of cardinality `optClusterDeletionEdges G`
whose deletion produces a cluster graph. -/
theorem exists_isClusterGraph_deleteEdges_card_eq_optClusterDeletionEdges (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ S : Finset (Sym2 V),
      S ⊆ G.edgeFinset ∧ (G.deleteEdges (S : Set (Sym2 V))).IsClusterGraph ∧
        S.card = optClusterDeletionEdges G := by
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition G
  refine ⟨P.deletedEdges, Finset.sdiff_subset, P.isClusterGraph_deleteEdges, ?_⟩
  rw [P.card_deletedEdges, ← P.isOptimal_iff_deletedEdgeCount_eq.mp hP]

end ClusterDeletionOpt

end Optimality

/-! ### Maximum cliques (`SimpleGraph.IsMaximumClique`) and cut boundaries `δ(X)` -/

section MaxCliquesAndCut

section MaxCliques

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite nonempty graph, every maximum clique is nonempty. -/
theorem nonempty_of_isMaximumClique [Finite V] [Nonempty V] {X : Finset V}
    (hX : G.IsMaximumClique X) : X.Nonempty :=
  Finset.card_pos.mp ((G.maximumClique_card_eq_cliqueNum X hX).symm ▸
    Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)

/-- Every finite simple graph admits a maximum clique (`SimpleGraph.IsMaximumClique`). -/
theorem exists_isMaximumClique [Finite V] (G : SimpleGraph V) :
    ∃ X : Finset V, G.IsMaximumClique X := by
  obtain ⟨X, hX⟩ := G.exists_isNClique_cliqueNum
  exact ⟨X, ⟨hX.isClique, fun Y hY ↦ hX.card_eq.symm ▸ hY.card_le_cliqueNum⟩⟩

/-- A clique `X` of a finite graph `G` is a maximum clique if and only if `X.card = G.cliqueNum`.
-/
theorem isMaximumClique_iff_isClique_and_card_eq [Finite V] {X : Finset V} :
    G.IsMaximumClique X ↔ G.IsClique (X : Set V) ∧ X.card = G.cliqueNum :=
  ⟨fun hX ↦ ⟨hX.isClique, G.maximumClique_card_eq_cliqueNum X hX⟩,
    fun ⟨hcl, hcard⟩ ↦ ⟨hcl, fun _ hY ↦ hcard.symm ▸ hY.card_le_cliqueNum⟩⟩

/-- The number of edges `ω'(G) = (G.cliqueNum).choose 2` in a maximum clique of `G`. -/
noncomputable def maxCliqueEdges (G : SimpleGraph V) : ℕ :=
  G.cliqueNum.choose 2

/-- Definitional expansion of `maxCliqueEdges`. -/
lemma maxCliqueEdges_def (G : SimpleGraph V) :
    maxCliqueEdges G = G.cliqueNum.choose 2 :=
  rfl

/-- Any maximum clique `X` of a finite graph `G` has `X.card.choose 2 = maxCliqueEdges G` edges. -/
theorem card_choose_two_eq_maxCliqueEdges [Finite V] {X : Finset V}
    (hX : G.IsMaximumClique X) : X.card.choose 2 = maxCliqueEdges G := by
  rw [G.maximumClique_card_eq_cliqueNum X hX, maxCliqueEdges_def]

/-- In a finite graph, any clique has at most `maxCliqueEdges G` edges. -/
theorem card_choose_two_le_maxCliqueEdges [Finite V] {X : Finset V}
    (hX : G.IsClique (X : Set V)) : X.card.choose 2 ≤ maxCliqueEdges G :=
  Nat.choose_le_choose 2 hX.card_le_cliqueNum

/-- Taking an induced subgraph of a finite graph does not increase `maxCliqueEdges`. -/
theorem maxCliqueEdges_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    maxCliqueEdges (G.induce S) ≤ maxCliqueEdges G :=
  Nat.choose_le_choose 2 (cliqueNum_induce_le S)

end MaxCliques

section CutBoundary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cut boundary `δ(X)` of edges of `G` with exactly one endpoint in `X`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∃ u ∈ X, ∃ v ∉ X, e = s(u, v))

/-- Definitional expansion of `cutEdges`. -/
lemma cutEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdges G X = G.edgeFinset.filter (fun e ↦ ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)) :=
  rfl

/-- The cardinality `|δ(X)|` of the cut boundary of `X` in `G`. -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  (cutEdges G X).card

/-- Definitional expansion of `cutSize`. -/
lemma cutSize_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutSize G X = (cutEdges G X).card :=
  rfl

/-- An unordered pair `s(u, v)` belongs to `cutEdges G X` if and only if `G.Adj u v` and
precisely one of `u, v` belongs to `X`. -/
theorem mem_cutEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) {u v : V} :
    s(u, v) ∈ cutEdges G X ↔ G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X)) := by
  rw [cutEdges_def, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Every edge in `cutEdges G X` belongs to `G.edgeFinset`. -/
theorem cutEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    cutEdges G X ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

end CutBoundary

end MaxCliquesAndCut

end Papers.arxiv_2505_00922
