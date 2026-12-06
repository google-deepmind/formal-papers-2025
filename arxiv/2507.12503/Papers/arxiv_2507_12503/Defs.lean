module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v1),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Matrix.Diagonal

/-!
# Directed Graph Relations, Neighborhoods, Degrees, and Oriented Dart Indexing

Foundational directed-edge trichotomy, directional neighborhoods and degrees, diagonal degree
matrices, directed versus mixed walks, and oriented $2m$-dart pairings on simple directed graphs
under standard Lean axioms.

## Main declarations

- **Adjacency trichotomy, neighborhoods, and degrees**: `StrictOutAdj`, `StrictInAdj`, `BiAdj`,
  `toSimpleGraphInclusive_adj_iff_trichotomy`, `isLoopless_toSimpleGraphInclusive_adj_iff`,
  `strictInNeighborFinset`, `strictOutNeighborFinset`, `biNeighborFinset`, `mixedNeighborFinset`,
  `strictInDegree`, `strictOutDegree`, `biDegree`, `mixedDegree`, `mixedDegreeMatrix`,
  `IsDirectedWalk`.
- **Oriented edges (`Dart`) and $2m$-indexing**: `card_dart_eq_two_mul_card_edgeFinset`,
  `natCard_dart_eq_two_mul_ncard_edgeSet`, `exists_dartIndexingEquiv`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v1`, `main.tex`
  (Section 2.1, lines 114–161).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 1. Directed Edge Relations, Neighborhoods, and Degrees -/

section EdgeRelationsAndDegrees
variable {V : Type*}

/-- Scoped decidability of underlying inclusive undirected adjacency on `G : Digraph V`. -/
scoped instance instDecidableRelToSimpleGraphInclusiveAdj [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : DecidableRel G.toSimpleGraphInclusive.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)))

private lemma toSimpleGraphInclusive_adj_iff (G : Digraph V) (u v : V) :
    G.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := by rfl

/-- Strict outgoing adjacency $u \rightarrow_G v$: an arc `(u, v)` with no reverse arc `(v, u)`. -/
def StrictOutAdj (G : Digraph V) (u v : V) : Prop := G.Adj u v ∧ ¬ G.Adj v u

lemma strictOutAdj_def (G : Digraph V) (u v : V) :
    StrictOutAdj G u v = (G.Adj u v ∧ ¬ G.Adj v u) := by rfl

@[grind =] theorem strictOutAdj_iff {G : Digraph V} {u v : V} :
    StrictOutAdj G u v ↔ G.Adj u v ∧ ¬ G.Adj v u := by rfl

/-- Computable decidability of `StrictOutAdj G`. -/
instance instDecidableRelStrictOutAdj (G : Digraph V) [DecidableRel G.Adj] :
    DecidableRel (StrictOutAdj G) :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ ¬ G.Adj v u))

@[simp] theorem not_strictOutAdj_self (G : Digraph V) (u : V) : ¬ StrictOutAdj G u u :=
  fun ⟨h, hn⟩ ↦ hn h

/-- Strict outgoing adjacency implies distinct endpoints. -/
theorem StrictOutAdj.ne {G : Digraph V} {u v : V} (h : StrictOutAdj G u v) : u ≠ v :=
  fun heq ↦ not_strictOutAdj_self G u (heq ▸ h)

/-- Strict outgoing adjacency implies adjacency in `G.toSimpleGraphInclusive`. -/
theorem StrictOutAdj.toSimpleGraphInclusive_adj {G : Digraph V} {u v : V}
    (h : StrictOutAdj G u v) : G.toSimpleGraphInclusive.Adj u v := ⟨h.ne, .inl h.1⟩

/-- Strict incoming adjacency $u \leftarrow_G v$: an arc `(v, u)` with no arc `(u, v)`. -/
def StrictInAdj (G : Digraph V) (u v : V) : Prop := G.Adj v u ∧ ¬ G.Adj u v

lemma strictInAdj_def (G : Digraph V) (u v : V) :
    StrictInAdj G u v = (G.Adj v u ∧ ¬ G.Adj u v) := by rfl

@[grind =] theorem strictInAdj_iff {G : Digraph V} {u v : V} :
    StrictInAdj G u v ↔ G.Adj v u ∧ ¬ G.Adj u v := by rfl

/-- Equivalence between `StrictInAdj G u v` and `StrictOutAdj G v u`. -/
theorem strictInAdj_iff_strictOutAdj {G : Digraph V} {u v : V} :
    StrictInAdj G u v ↔ StrictOutAdj G v u := by rfl

/-- Computable decidability of `StrictInAdj G`. -/
instance instDecidableRelStrictInAdj (G : Digraph V) [DecidableRel G.Adj] :
    DecidableRel (StrictInAdj G) :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj v u ∧ ¬ G.Adj u v))

@[simp] theorem not_strictInAdj_self (G : Digraph V) (u : V) : ¬ StrictInAdj G u u :=
  fun ⟨h, hn⟩ ↦ hn h

/-- Strict incoming adjacency implies distinct endpoints. -/
theorem StrictInAdj.ne {G : Digraph V} {u v : V} (h : StrictInAdj G u v) : u ≠ v :=
  (StrictOutAdj.ne h).symm

/-- Strict incoming adjacency implies adjacency in `G.toSimpleGraphInclusive`. -/
theorem StrictInAdj.toSimpleGraphInclusive_adj {G : Digraph V} {u v : V}
    (h : StrictInAdj G u v) : G.toSimpleGraphInclusive.Adj u v := ⟨h.ne, .inr h.1⟩

/-- Bidirectional adjacency $u \leftrightarrow_G v$: arcs in both directions between `u` and `v`. -/
def BiAdj (G : Digraph V) (u v : V) : Prop := G.Adj u v ∧ G.Adj v u

lemma biAdj_def (G : Digraph V) (u v : V) : BiAdj G u v = (G.Adj u v ∧ G.Adj v u) := by rfl

@[grind =] theorem biAdj_iff {G : Digraph V} {u v : V} :
    BiAdj G u v ↔ G.Adj u v ∧ G.Adj v u := by rfl

/-- Computable decidability of `BiAdj G`. -/
instance instDecidableRelBiAdj (G : Digraph V) [DecidableRel G.Adj] : DecidableRel (BiAdj G) :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ G.Adj v u))

/-- Symmetry of bidirectional adjacency. -/
theorem BiAdj.symm {G : Digraph V} {u v : V} (h : BiAdj G u v) : BiAdj G v u := ⟨h.2, h.1⟩

/-- Commutativity of `BiAdj G`. -/
theorem biAdj_comm {G : Digraph V} {u v : V} : BiAdj G u v ↔ BiAdj G v u :=
  ⟨BiAdj.symm, BiAdj.symm⟩

/-- On a loopless digraph, bidirectional adjacency implies adjacency in the underlying graph. -/
theorem BiAdj.toSimpleGraphInclusive_adj {G : Digraph V} (hG : G.IsLoopless) {u v : V}
    (h : BiAdj G u v) : G.toSimpleGraphInclusive.Adj u v := ⟨hG.ne_of_adj h.1, .inl h.1⟩

/-- Mutual exclusion between `StrictOutAdj` and `StrictInAdj`. -/
theorem StrictOutAdj.not_strictInAdj {G : Digraph V} {u v : V} (h : StrictOutAdj G u v) :
    ¬ StrictInAdj G u v := fun hin ↦ h.2 hin.1

/-- Mutual exclusion between `StrictOutAdj` and `BiAdj`. -/
theorem StrictOutAdj.not_biAdj {G : Digraph V} {u v : V} (h : StrictOutAdj G u v) :
    ¬ BiAdj G u v := fun hbi ↦ h.2 hbi.2

/-- Mutual exclusion between `StrictInAdj` and `StrictOutAdj`. -/
theorem StrictInAdj.not_strictOutAdj {G : Digraph V} {u v : V} (h : StrictInAdj G u v) :
    ¬ StrictOutAdj G u v := fun hout ↦ h.2 hout.1

/-- Mutual exclusion between `StrictInAdj` and `BiAdj`. -/
theorem StrictInAdj.not_biAdj {G : Digraph V} {u v : V} (h : StrictInAdj G u v) :
    ¬ BiAdj G u v := fun hbi ↦ h.2 hbi.1

/-- Mutual exclusion between `BiAdj` and `StrictOutAdj`. -/
theorem BiAdj.not_strictOutAdj {G : Digraph V} {u v : V} (h : BiAdj G u v) :
    ¬ StrictOutAdj G u v := fun hout ↦ hout.2 h.2

/-- Mutual exclusion between `BiAdj` and `StrictInAdj`. -/
theorem BiAdj.not_strictInAdj {G : Digraph V} {u v : V} (h : BiAdj G u v) :
    ¬ StrictInAdj G u v := fun hin ↦ hin.2 h.1

/-- Underlying undirected adjacency splits into `StrictOutAdj`, `StrictInAdj`, or `BiAdj`. -/
theorem toSimpleGraphInclusive_adj_iff_trichotomy (G : Digraph V) (u v : V) :
    G.toSimpleGraphInclusive.Adj u v ↔
      u ≠ v ∧ (StrictOutAdj G u v ∨ StrictInAdj G u v ∨ BiAdj G u v) := by
  rw [toSimpleGraphInclusive_adj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases huv : G.Adj u v <;> by_cases hvu : G.Adj v u
    exacts [.inr (.inr ⟨huv, hvu⟩), .inl ⟨huv, hvu⟩, .inr (.inl ⟨hvu, huv⟩), (h.elim huv hvu).elim]
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; exacts [.inl h, .inr h, .inl h]

/-- On a loopless digraph, underlying undirected adjacency is the trichotomy of directed types. -/
theorem isLoopless_toSimpleGraphInclusive_adj_iff {G : Digraph V} (hG : G.IsLoopless) (u v : V) :
    G.toSimpleGraphInclusive.Adj u v ↔ StrictOutAdj G u v ∨ StrictInAdj G u v ∨ BiAdj G u v := by
  rw [toSimpleGraphInclusive_adj_iff_trichotomy]; refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with h | h | h; exacts [h.ne, h.ne, hG.ne_of_adj h.1]

/-- Every dart of `G.toSimpleGraphInclusive` has strict-out, strict-in, or bidirectional type. -/
theorem dart_trichotomy (G : Digraph V) (e : G.toSimpleGraphInclusive.Dart) :
    StrictOutAdj G e.fst e.snd ∨ StrictInAdj G e.fst e.snd ∨ BiAdj G e.fst e.snd :=
  ((toSimpleGraphInclusive_adj_iff_trichotomy G e.fst e.snd).mp e.adj).2

/-- A mixed walk `W` in `G.toSimpleGraphInclusive` is a *directed walk* of `G` when every traversed
dart follows an arc in `G`. -/
def IsDirectedWalk (G : Digraph V) {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) : Prop :=
  ∀ d ∈ W.darts, G.Adj d.fst d.snd

lemma isDirectedWalk_def (G : Digraph V) {u v : V} (W : G.toSimpleGraphInclusive.Walk u v) :
    IsDirectedWalk G W = ∀ d ∈ W.darts, G.Adj d.fst d.snd := by rfl

@[simp] theorem isDirectedWalk_nil (G : Digraph V) (u : V) :
    IsDirectedWalk G (.nil : G.toSimpleGraphInclusive.Walk u u) := by
  simp [IsDirectedWalk]

@[simp] theorem isDirectedWalk_cons_iff (G : Digraph V) {u w v : V}
    (h : G.toSimpleGraphInclusive.Adj u w) (p : G.toSimpleGraphInclusive.Walk w v) :
    IsDirectedWalk G (.cons h p) ↔ G.Adj u w ∧ IsDirectedWalk G p := by
  simp [IsDirectedWalk]

section FiniteNeighborhoods
variable [Fintype V]

/-- Strict in-neighborhood finset $\overleftarrow{N_u} = \{v \in V \mid u \leftarrow_G v\}$. -/
noncomputable def strictInNeighborFinset (G : Digraph V) (u : V) : Finset V := by
  classical exact univ.filter (StrictInAdj G u)

lemma strictInNeighborFinset_def (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    strictInNeighborFinset G u = univ.filter (StrictInAdj G u) := by
  ext; simp [strictInNeighborFinset]

@[simp, grind =] theorem mem_strictInNeighborFinset {G : Digraph V} {u v : V} :
    v ∈ strictInNeighborFinset G u ↔ StrictInAdj G u v := by
  classical simp [strictInNeighborFinset]

/-- Strict out-neighborhood finset $\overrightarrow{N_u} = \{v \in V \mid u \rightarrow_G v\}$. -/
noncomputable def strictOutNeighborFinset (G : Digraph V) (u : V) : Finset V := by
  classical exact univ.filter (StrictOutAdj G u)

lemma strictOutNeighborFinset_def (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    strictOutNeighborFinset G u = univ.filter (StrictOutAdj G u) := by
  ext; simp [strictOutNeighborFinset]

@[simp, grind =] theorem mem_strictOutNeighborFinset {G : Digraph V} {u v : V} :
    v ∈ strictOutNeighborFinset G u ↔ StrictOutAdj G u v := by
  classical simp [strictOutNeighborFinset]

/-- Bidirectional neighborhood finset
$\overleftrightarrow{N_u} = \{v \in V \mid u \leftrightarrow_G v\}$. -/
noncomputable def biNeighborFinset (G : Digraph V) (u : V) : Finset V := by
  classical exact univ.filter (BiAdj G u)

lemma biNeighborFinset_def (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    biNeighborFinset G u = univ.filter (BiAdj G u) := by
  ext; simp [biNeighborFinset]

@[simp, grind =] theorem mem_biNeighborFinset {G : Digraph V} {u v : V} :
    v ∈ biNeighborFinset G u ↔ BiAdj G u v := by
  classical simp [biNeighborFinset]

/-- Combined mixed-walk neighborhood finset $N_u = \overleftrightarrow{N_u} \cup
\overleftarrow{N_u} \cup \overrightarrow{N_u}$. -/
noncomputable def mixedNeighborFinset (G : Digraph V) (u : V) : Finset V := by
  classical exact biNeighborFinset G u ∪ strictInNeighborFinset G u ∪ strictOutNeighborFinset G u

lemma mixedNeighborFinset_def (G : Digraph V) [DecidableEq V] (u : V) :
    mixedNeighborFinset G u =
      biNeighborFinset G u ∪ strictInNeighborFinset G u ∪ strictOutNeighborFinset G u := by
  ext; classical simp [mixedNeighborFinset]

@[simp, grind =] theorem mem_mixedNeighborFinset {G : Digraph V} {u v : V} :
    v ∈ mixedNeighborFinset G u ↔ BiAdj G u v ∨ StrictInAdj G u v ∨ StrictOutAdj G u v := by
  classical simp only [mixedNeighborFinset, mem_union, mem_biNeighborFinset,
    mem_strictInNeighborFinset, mem_strictOutNeighborFinset, or_assoc]

/-- Disjointness of bidirectional and strict in-neighborhoods. -/
theorem disjoint_biNeighborFinset_strictInNeighborFinset (G : Digraph V) (u : V) :
    Disjoint (biNeighborFinset G u) (strictInNeighborFinset G u) :=
  Finset.disjoint_left.mpr fun _ hb hi ↦
    (mem_biNeighborFinset.mp hb).not_strictInAdj (mem_strictInNeighborFinset.mp hi)

/-- Disjointness of bidirectional and strict out-neighborhoods. -/
theorem disjoint_biNeighborFinset_strictOutNeighborFinset (G : Digraph V) (u : V) :
    Disjoint (biNeighborFinset G u) (strictOutNeighborFinset G u) :=
  Finset.disjoint_left.mpr fun _ hb ho ↦
    (mem_biNeighborFinset.mp hb).not_strictOutAdj (mem_strictOutNeighborFinset.mp ho)

/-- Disjointness of strict in-neighborhoods and strict out-neighborhoods. -/
theorem disjoint_strictInNeighborFinset_strictOutNeighborFinset (G : Digraph V) (u : V) :
    Disjoint (strictInNeighborFinset G u) (strictOutNeighborFinset G u) :=
  Finset.disjoint_left.mpr fun _ hi ho ↦
    (mem_strictInNeighborFinset.mp hi).not_strictOutAdj (mem_strictOutNeighborFinset.mp ho)

/-- On a loopless digraph, `mixedNeighborFinset G u` equals the underlying graph neighborhood. -/
theorem isLoopless_mixedNeighborFinset_eq {G : Digraph V} (hG : G.IsLoopless)
    [DecidableRel G.toSimpleGraphInclusive.Adj] (u : V) :
    mixedNeighborFinset G u = G.toSimpleGraphInclusive.neighborFinset u := by
  ext v; rw [mem_mixedNeighborFinset, SimpleGraph.mem_neighborFinset,
    isLoopless_toSimpleGraphInclusive_adj_iff hG]; tauto

/-- Strict in-degree $\overleftarrow{d_u} = |\overleftarrow{N_u}|$. -/
noncomputable def strictInDegree (G : Digraph V) (u : V) : ℕ := #(strictInNeighborFinset G u)

lemma strictInDegree_def (G : Digraph V) (u : V) :
    strictInDegree G u = #(strictInNeighborFinset G u) := by rfl

/-- Strict out-degree $\overrightarrow{d_u} = |\overrightarrow{N_u}|$. -/
noncomputable def strictOutDegree (G : Digraph V) (u : V) : ℕ := #(strictOutNeighborFinset G u)

lemma strictOutDegree_def (G : Digraph V) (u : V) :
    strictOutDegree G u = #(strictOutNeighborFinset G u) := by rfl

/-- Bidirectional degree $\overleftrightarrow{d_u} = |\overleftrightarrow{N_u}|$. -/
noncomputable def biDegree (G : Digraph V) (u : V) : ℕ := #(biNeighborFinset G u)

lemma biDegree_def (G : Digraph V) (u : V) : biDegree G u = #(biNeighborFinset G u) := by rfl

/-- Total mixed degree $d_u = |N_u|$ of vertex `u`. -/
noncomputable def mixedDegree (G : Digraph V) (u : V) : ℕ := #(mixedNeighborFinset G u)

lemma mixedDegree_def (G : Digraph V) (u : V) :
    mixedDegree G u = #(mixedNeighborFinset G u) := by rfl

/-- Decomposition $d_u = \overleftarrow{d_u} + \overrightarrow{d_u} + \overleftrightarrow{d_u}$. -/
theorem mixedDegree_eq_add (G : Digraph V) (u : V) :
    mixedDegree G u = strictInDegree G u + strictOutDegree G u + biDegree G u := by
  classical
  have hd := Finset.disjoint_union_left.mpr ⟨disjoint_biNeighborFinset_strictOutNeighborFinset G u,
    disjoint_strictInNeighborFinset_strictOutNeighborFinset G u⟩
  rw [mixedDegree_def, mixedNeighborFinset_def, card_union_of_disjoint hd,
    card_union_of_disjoint (disjoint_biNeighborFinset_strictInNeighborFinset G u),
    strictInDegree_def, strictOutDegree_def, biDegree_def]; omega

/-- On a loopless digraph, `mixedDegree G u` equals the underlying `SimpleGraph.degree`. -/
theorem isLoopless_mixedDegree_eq {G : Digraph V} (hG : G.IsLoopless)
    [DecidableRel G.toSimpleGraphInclusive.Adj] (u : V) :
    mixedDegree G u = G.toSimpleGraphInclusive.degree u := by
  rw [mixedDegree_def, isLoopless_mixedNeighborFinset_eq hG,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Diagonal degree matrix $D = \mathrm{diag}(d_u)_{u \in V}$ over a semiring `S`. -/
noncomputable def mixedDegreeMatrix (G : Digraph V) (S : Type*) [Semiring S] : Matrix V V S := by
  classical exact Matrix.diagonal fun u ↦ (mixedDegree G u : S)

lemma mixedDegreeMatrix_def (G : Digraph V) [DecidableEq V] (S : Type*) [Semiring S] :
    mixedDegreeMatrix G S = Matrix.diagonal fun u ↦ (mixedDegree G u : S) := by
  ext; classical simp [mixedDegreeMatrix, Matrix.diagonal]

/-- Off-diagonal and diagonal entry formula for `mixedDegreeMatrix G S`. -/
theorem mixedDegreeMatrix_apply (G : Digraph V) [DecidableEq V] (S : Type*) [Semiring S]
    (u v : V) : mixedDegreeMatrix G S u v = if u = v then (mixedDegree G u : S) else 0 := by
  rw [mixedDegreeMatrix_def, Matrix.diagonal_apply]

@[simp, grind =] theorem mixedDegreeMatrix_apply_self (G : Digraph V) (S : Type*) [Semiring S]
    (u : V) : mixedDegreeMatrix G S u u = (mixedDegree G u : S) := by
  classical simp [mixedDegreeMatrix]

/-- Ring-homomorphism compatibility of `mixedDegreeMatrix`. -/
theorem map_mixedDegreeMatrix {S T : Type*} [Semiring S] [Semiring T] (G : Digraph V)
    (φ : S →+* T) : (mixedDegreeMatrix G S).map φ = mixedDegreeMatrix G T := by
  classical ext u v; simp [mixedDegreeMatrix_apply, apply_ite φ]

end FiniteNeighborhoods
end EdgeRelationsAndDegrees

/-! ### 2. Oriented Edges (`Dart`) and $2m$-Indexing -/

section DartIndexing
variable {V : Type*}

/-- A finite simple graph on $m$ unoriented edges has exactly $2m$ darts. -/
theorem card_dart_eq_two_mul_card_edgeFinset [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Fintype.card H.Dart = 2 * #H.edgeFinset :=
  H.dart_card_eq_twice_card_edges

/-- Cardinality `Nat.card H.Dart = 2 * H.edgeSet.ncard` without decidability hypotheses. -/
theorem natCard_dart_eq_two_mul_ncard_edgeSet [Finite V] (H : SimpleGraph V) :
    Nat.card H.Dart = 2 * H.edgeSet.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, H.dart_card_eq_twice_card_edges,
    ← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]

/-- Existence of a $2m$-indexing `e : Fin (2 * m) ≃ H.Dart` satisfying $e_{m + i} = e_i^{-1}$. -/
theorem exists_dartIndexingEquiv [Finite V] (H : SimpleGraph V) :
    ∃ e : Fin (2 * H.edgeSet.ncard) ≃ H.Dart,
      ∀ i : Fin H.edgeSet.ncard, e ⟨H.edgeSet.ncard + i, by omega⟩ = (e ⟨i, by omega⟩).symm := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD⟩ := H.exists_isOrientationOf
  let m := H.edgeSet.ncard
  let PosDart := {d : H.Dart // D.Adj d.fst d.snd}
  have hcard_pos : Fintype.card PosDart = m := by
    have heq : PosDart ≃ {p : V × V // D.Adj p.1 p.2} :=
      ⟨fun d ↦ ⟨d.1.toProd, d.2⟩, fun p ↦ ⟨⟨p.1, hD.adj_of_adj p.2⟩, p.2⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_subtype, ← D.arcCount_eq_card_filter,
      hD.arcCount_eq_card_edgeFinset, ← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]
  let e₀ : Fin m ≃ PosDart := (finCongr hcard_pos.symm).trans (Fintype.equivFin PosDart).symm
  let splitEquiv : PosDart ⊕ PosDart ≃ H.Dart :=
    { toFun := Sum.elim Subtype.val (fun d ↦ d.1.symm)
      invFun := fun d ↦ if hd : D.Adj d.fst d.snd then .inl ⟨d, hd⟩
        else .inr ⟨d.symm, (hD.adj_or_adj_of_adj d.adj).resolve_left hd⟩
      left_inv := fun x ↦ by
        rcases x with ⟨d, hd⟩ | ⟨d, hd⟩; · simp [hd]
        have hnot : ¬ D.Adj d.snd d.fst := hD.isOriented.not_adj_symm hd; simp [hnot]
      right_inv := fun d ↦ by by_cases hd : D.Adj d.fst d.snd <;> simp [hd] }
  let e : Fin (2 * m) ≃ H.Dart := (finCongr (two_mul m)).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr e₀ e₀).trans splitEquiv))
  refine ⟨e, fun i ↦ ?_⟩
  have hl : (finSumFinEquiv (m := m) (n := m)).symm ⟨i.1, by omega⟩ = .inl i :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
  have hr : (finSumFinEquiv (m := m) (n := m)).symm ⟨m + i.1, by omega⟩ = .inr i :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp; omega)
  change e ⟨m + i.1, by omega⟩ = (e ⟨i.1, by omega⟩).symm
  simp only [e, Equiv.trans_apply, finCongr_apply]
  have hc₁ : (Fin.cast (two_mul m) ⟨i.1, by omega⟩ : Fin (m + m)) = ⟨i.1, by omega⟩ := rfl
  have hc₂ : (Fin.cast (two_mul m) ⟨m + i.1, by omega⟩ : Fin (m + m)) = ⟨m + i.1, by omega⟩ := rfl
  rw [hc₁, hc₂, hl, hr]; rfl

end DartIndexing

end Papers.arxiv_2507_12503
