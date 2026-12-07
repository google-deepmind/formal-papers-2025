module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Awofeso, Patrick Greaves, Oded
   Lachish, Felix Reidl, "A practical algorithm for 2-admissibility", arXiv:2505.03419 (v2),
   https://arxiv.org/abs/2505.03419. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Admissibility
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

/-!
# Preliminaries, Bipartite Matchings, and Oracle State for 2-Admissibility

This module formalizes the foundational neighborhoods, spanning bipartite subgraphs,
oriented-side bipartite matchings, and Oracle data-structure invariants for
`arXiv:2505.03419v2` (*A practical algorithm for 2-admissibility*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_03419.leftNeighbors`, `Papers.arxiv_2505_03419.rightNeighbors`,
  `Papers.arxiv_2505_03419.twoStepLeft`, `Papers.arxiv_2505_03419.twoStepLeftLiteral`
- `Papers.arxiv_2505_03419.bipartiteBetween`, `Papers.arxiv_2505_03419.BipartiteMatching`,
  `Papers.arxiv_2505_03419.IsValidMatching`, `Papers.arxiv_2505_03419.IsMaximalMatching`,
  `Papers.arxiv_2505_03419.IsMaximumMatching`, `Papers.arxiv_2505_03419.OracleState`,
  `Papers.arxiv_2505_03419.OracleConditionsHold`

## Source correspondence

- `\label{sec:prelim}` (`main.tex` lines 416–444): `leftNeighbors`, `rightNeighbors`,
  `twoStepLeft`, `twoStepLeftLiteral`, `bipartiteBetween`, and `BipartiteMatching`.
- Subsection *The Oracle* (`main.tex` lines 670–719): `OracleState`, `OracleCond1`,
  `OracleCond2`, `OracleCond3`, and `OracleConditionsHold`.

## Formalization Notes

In `main.tex` line 433, the display formula for $T^2_L(v)$ omits restricting endpoints to
$L \setminus \{v\}$ as stated in prose and used in Lemma 2 and Claim 2; `twoStepLeft` formalizes
$\{x \in L \setminus (N(v) \cup \{v\}) \mid N_R(x) \cap N(v) \neq \emptyset\}$ while
`twoStepLeftLiteral` retains the literal display formula.
-/

public section

namespace Papers.arxiv_2505_03419

open SimpleGraph Finset

/-! ### 1. Partitioned Neighborhoods and Two-Step Reachability -/

section Neighborhoods

variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitGraphDefs
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The left neighborhood $N_L(v) = N_G(v) \cap L$ of `v` inside `L`. -/
def leftNeighbors (L : Finset V) (v : V) : Finset V := G.neighborFinset v ∩ L
theorem leftNeighbors_def (L : Finset V) (v : V) :
    leftNeighbors G L v = G.neighborFinset v ∩ L := by rfl
/-- The right neighborhood $N_R(v) = N_G(v) \setminus L$ of `v` outside `L`. -/
def rightNeighbors (L : Finset V) (v : V) : Finset V := G.neighborFinset v \ L
theorem rightNeighbors_def (L : Finset V) (v : V) :
    rightNeighbors G L v = G.neighborFinset v \ L := by rfl
/-- Repaired two-step $L$-avoiding reachability set
$T^2_L(v) = \{x \in L \setminus (N_G(v) \cup \{v\}) \mid N_R(x) \cap N_G(v) \neq \emptyset\}$. -/
def twoStepLeft (L : Finset V) (v : V) : Finset V :=
  (L \ (G.neighborFinset v ∪ {v})).filter fun x ↦
    (rightNeighbors G L x ∩ G.neighborFinset v).Nonempty
theorem twoStepLeft_def (L : Finset V) (v : V) :
    twoStepLeft G L v = (L \ (G.neighborFinset v ∪ {v})).filter fun x ↦
      (rightNeighbors G L x ∩ G.neighborFinset v).Nonempty := by rfl
/-- Literal display formula $\{x \in V \setminus N_G(v) \mid N_R(x) \cap N_G(v) \neq \emptyset\}$
prior to intersecting with $L \setminus \{v\}$. -/
def twoStepLeftLiteral (L : Finset V) (v : V) : Finset V :=
  (Finset.univ \ G.neighborFinset v).filter fun x ↦
    (rightNeighbors G L x ∩ G.neighborFinset v).Nonempty
theorem twoStepLeftLiteral_def (L : Finset V) (v : V) :
    twoStepLeftLiteral G L v = (Finset.univ \ G.neighborFinset v).filter fun x ↦
      (rightNeighbors G L x ∩ G.neighborFinset v).Nonempty := by rfl
end ExplicitGraphDefs

section ImplicitGraphLemmas
variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =] theorem mem_leftNeighbors_iff {L : Finset V} {v x : V} :
    x ∈ leftNeighbors G L v ↔ G.Adj v x ∧ x ∈ L := by simp [leftNeighbors]
@[simp, grind =] theorem mem_rightNeighbors_iff {L : Finset V} {v x : V} :
    x ∈ rightNeighbors G L v ↔ G.Adj v x ∧ x ∉ L := by simp [rightNeighbors]
theorem leftNeighbors_erase_of_adj (L : Finset V) {u v : V} (_hadj : G.Adj v u) :
    leftNeighbors G (L.erase u) v = (leftNeighbors G L v).erase u := by
  ext x; simp only [mem_leftNeighbors_iff, mem_erase]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
theorem leftNeighbors_erase_of_not_adj (L : Finset V) {u v : V} (hnadj : ¬ G.Adj v u) :
    leftNeighbors G (L.erase u) v = leftNeighbors G L v := by
  ext x; simp only [mem_leftNeighbors_iff, mem_erase, ne_eq]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun hxu ↦ hnadj (hxu ▸ h.1), h.2⟩⟩
theorem rightNeighbors_erase_of_adj (L : Finset V) {u v : V} (hadj : G.Adj v u) :
    rightNeighbors G (L.erase u) v = insert u (rightNeighbors G L v) := by
  ext x; simp only [mem_rightNeighbors_iff, mem_erase, mem_insert]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, ?_⟩
  · exact if hxu : x = u then Or.inl hxu else Or.inr ⟨hx, fun hxL ↦ hnot ⟨hxu, hxL⟩⟩
  · rintro (rfl | ⟨hx, hxL⟩)
    · exact ⟨hadj, fun ⟨hne, _⟩ ↦ hne rfl⟩
    · exact ⟨hx, fun ⟨_, hxL'⟩ ↦ hxL hxL'⟩
theorem rightNeighbors_erase_of_not_adj (L : Finset V) {u v : V} (hnadj : ¬ G.Adj v u) :
    rightNeighbors G (L.erase u) v = rightNeighbors G L v := by
  ext x; simp only [mem_rightNeighbors_iff, mem_erase, ne_eq, not_and]
  exact ⟨fun ⟨hx, hxu⟩ ↦ ⟨hx, hxu (fun h ↦ hnadj (h ▸ hx))⟩,
    fun ⟨hx, hxL⟩ ↦ ⟨hx, fun _ ↦ hxL⟩⟩
@[simp, grind =] theorem mem_twoStepLeft_iff {L : Finset V} {v x : V} :
    x ∈ twoStepLeft G L v ↔
      x ∈ L ∧ ¬ G.Adj v x ∧ x ≠ v ∧ ∃ z, z ∉ L ∧ G.Adj v z ∧ G.Adj z x := by
  simp only [twoStepLeft, mem_filter, mem_sdiff, mem_union, mem_neighborFinset, mem_singleton,
    not_or, Finset.Nonempty, mem_inter, mem_rightNeighbors_iff]
  exact ⟨fun ⟨⟨hxL, hnadj, hxv⟩, z, ⟨hxz, hzL⟩, hvz⟩ ↦ ⟨hxL, hnadj, hxv, z, hzL, hvz, hxz.symm⟩,
    fun ⟨hxL, hnadj, hxv, z, hzL, hvz, hzx⟩ ↦ ⟨⟨hxL, hnadj, hxv⟩, z, ⟨hzx.symm, hzL⟩, hvz⟩⟩
/-- Equivalent characterization of `twoStepLeft` via `rightNeighbors G L v`. -/
theorem mem_twoStepLeft_iff_exists_rightNeighbors {L : Finset V} {v x : V} :
    x ∈ twoStepLeft G L v ↔
      x ∈ L ∧ ¬ G.Adj v x ∧ x ≠ v ∧ ∃ z ∈ rightNeighbors G L v, x ∈ leftNeighbors G L z := by
  rw [mem_twoStepLeft_iff]
  refine ⟨fun ⟨hxL, hnadj, hxv, z, hzL, hvz, hzx⟩ ↦
      ⟨hxL, hnadj, hxv, z, mem_rightNeighbors_iff.mpr ⟨hvz, hzL⟩,
        mem_leftNeighbors_iff.mpr ⟨hzx, hxL⟩⟩,
    fun ⟨hxL, hnadj, hxv, z, hzR, hxLz⟩ ↦ ?_⟩
  rcases mem_rightNeighbors_iff.mp hzR with ⟨hvz, hzL⟩
  exact ⟨hxL, hnadj, hxv, z, hzL, hvz, (mem_leftNeighbors_iff.mp hxLz).1⟩
/-- Symmetry of two-step $L$-avoiding reachability for endpoints `u, v ∈ L`. -/
theorem mem_twoStepLeft_comm {L : Finset V} {u v : V} (hu : u ∈ L) (hv : v ∈ L) :
    u ∈ twoStepLeft G L v ↔ v ∈ twoStepLeft G L u := by
  simp only [mem_twoStepLeft_iff]
  exact ⟨fun ⟨_, hnadj, huv, z, hzL, hvz, hzu⟩ ↦
      ⟨hv, fun h ↦ hnadj h.symm, huv.symm, z, hzL, hzu.symm, hvz.symm⟩,
    fun ⟨_, hnadj, hvu, z, hzL, huz, hzv⟩ ↦
      ⟨hu, fun h ↦ hnadj h.symm, hvu.symm, z, hzL, hzv.symm, huz.symm⟩⟩
@[simp, grind =] theorem mem_twoStepLeftLiteral_iff {L : Finset V} {v x : V} :
    x ∈ twoStepLeftLiteral G L v ↔ ¬ G.Adj v x ∧ ∃ z, z ∉ L ∧ G.Adj v z ∧ G.Adj z x := by
  simp only [twoStepLeftLiteral, mem_filter, mem_sdiff, mem_univ, mem_neighborFinset, true_and,
    Finset.Nonempty, mem_inter, mem_rightNeighbors_iff]
  exact ⟨fun ⟨hnadj, z, ⟨hxz, hzL⟩, hvz⟩ ↦ ⟨hnadj, z, hzL, hvz, hxz.symm⟩,
    fun ⟨hnadj, z, hzL, hvz, hzx⟩ ↦ ⟨hnadj, z, ⟨hzx.symm, hzL⟩, hvz⟩⟩
end ImplicitGraphLemmas

section ExplicitGraphLemmas
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem notMem_leftNeighbors_self (L : Finset V) (v : V) : v ∉ leftNeighbors G L v := by simp
theorem leftNeighbors_subset_L (L : Finset V) (v : V) : leftNeighbors G L v ⊆ L := by
  rw [leftNeighbors_def]; exact inter_subset_right
private lemma leftNeighbors_subset_neighborFinset (L : Finset V) (v : V) :
    leftNeighbors G L v ⊆ G.neighborFinset v := by rw [leftNeighbors_def]; exact inter_subset_left
theorem leftNeighbors_mono {L L' : Finset V} (h : L ⊆ L') (v : V) :
    leftNeighbors G L v ⊆ leftNeighbors G L' v := by
  rw [leftNeighbors_def, leftNeighbors_def]; exact inter_subset_inter_left h
@[simp] theorem leftNeighbors_univ (v : V) :
    leftNeighbors G Finset.univ v = G.neighborFinset v := by
  rw [leftNeighbors_def]; exact inter_univ _
@[simp] theorem leftNeighbors_empty (v : V) : leftNeighbors G ∅ v = ∅ := by
  rw [leftNeighbors_def]; exact inter_empty _
theorem leftNeighbors_erase (L : Finset V) (u v : V) :
    leftNeighbors G (L.erase u) v = (leftNeighbors G L v).erase u := by
  ext x; simp only [mem_leftNeighbors_iff, mem_erase]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
theorem notMem_rightNeighbors_self (L : Finset V) (v : V) : v ∉ rightNeighbors G L v := by simp
theorem disjoint_rightNeighbors_L (L : Finset V) (v : V) : Disjoint (rightNeighbors G L v) L := by
  rw [rightNeighbors_def]; exact sdiff_disjoint
theorem disjoint_leftNeighbors_rightNeighbors (L : Finset V) (v : V) :
    Disjoint (leftNeighbors G L v) (rightNeighbors G L v) :=
  (disjoint_rightNeighbors_L G L v).symm.mono_left (leftNeighbors_subset_L G L v)
/-- Left and right neighborhoods partition `G.neighborFinset v`. -/
theorem leftNeighbors_union_rightNeighbors (L : Finset V) (v : V) :
    leftNeighbors G L v ∪ rightNeighbors G L v = G.neighborFinset v := by
  ext x; by_cases hx : x ∈ L <;> simp [hx]
/-- Sizes of `leftNeighbors` and `rightNeighbors` sum to `G.degree v`. -/
theorem card_leftNeighbors_add_card_rightNeighbors (L : Finset V) (v : V) :
    #(leftNeighbors G L v) + #(rightNeighbors G L v) = G.degree v := by
  rw [← card_union_of_disjoint (disjoint_leftNeighbors_rightNeighbors G L v),
    leftNeighbors_union_rightNeighbors, card_neighborFinset_eq_degree]
@[simp] theorem rightNeighbors_univ (v : V) : rightNeighbors G Finset.univ v = ∅ := by ext x; simp
theorem twoStepLeft_subset_L (L : Finset V) (v : V) : twoStepLeft G L v ⊆ L :=
  fun _ hx ↦ (mem_twoStepLeft_iff.mp hx).1
theorem notMem_twoStepLeft_self (L : Finset V) (v : V) : v ∉ twoStepLeft G L v := by simp
theorem disjoint_twoStepLeft_neighborFinset (L : Finset V) (v : V) :
    Disjoint (twoStepLeft G L v) (G.neighborFinset v) :=
  Finset.disjoint_left.mpr fun _ hx hxn ↦
    (mem_twoStepLeft_iff.mp hx).2.1 ((G.mem_neighborFinset _ _).mp hxn)
theorem disjoint_leftNeighbors_twoStepLeft (L : Finset V) (v : V) :
    Disjoint (leftNeighbors G L v) (twoStepLeft G L v) :=
  (disjoint_twoStepLeft_neighborFinset G L v).symm.mono_left
    (leftNeighbors_subset_neighborFinset G L v)
theorem disjoint_rightNeighbors_twoStepLeft (L : Finset V) (v : V) :
    Disjoint (rightNeighbors G L v) (twoStepLeft G L v) :=
  (disjoint_rightNeighbors_L G L v).mono_right (twoStepLeft_subset_L G L v)
@[simp] theorem twoStepLeft_univ (v : V) : twoStepLeft G Finset.univ v = ∅ := by ext x; simp
end ExplicitGraphLemmas

end Neighborhoods

/-! ### 2. Spanning Bipartite Subgraph and Oriented-Side Bipartite Matchings -/

section BipartiteBetween

variable {V : Type*}

/-- Spanning subgraph of `G` retaining only edges between `A` and `B`. -/
def bipartiteBetween (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
  symm := ⟨fun _ _ ⟨hadj, h⟩ ↦
    ⟨hadj.symm, h.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩
theorem bipartiteBetween_def (G : SimpleGraph V) (A B : Set V) :
    bipartiteBetween G A B =
      { Adj := fun x y ↦ G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
        symm := ⟨fun _ _ ⟨hadj, h⟩ ↦
          ⟨hadj.symm, h.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ } := by rfl
@[simp, grind =] theorem bipartiteBetween_adj {G : SimpleGraph V} {A B : Set V} {x y : V} :
    (bipartiteBetween G A B).Adj x y ↔
      G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) := by rfl
theorem bipartiteBetween_le (G : SimpleGraph V) (A B : Set V) :
    bipartiteBetween G A B ≤ G := fun _ _ h ↦ h.1
theorem bipartiteBetween_symm (G : SimpleGraph V) (A B : Set V) :
    bipartiteBetween G A B = bipartiteBetween G B A := by ext x y; simp [or_comm]
/-- When `Disjoint A B`, `bipartiteBetween G A B` is bipartite with parts `A` and `B`. -/
theorem isBipartiteWith_bipartiteBetween {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B) :
    (bipartiteBetween G A B).IsBipartiteWith A B := ⟨hAB, fun {_ _} h ↦ h.2⟩
/-- When `Disjoint A B`, `bipartiteBetween G A B` is a bipartite graph. -/
theorem isBipartite_bipartiteBetween {G : SimpleGraph V} {A B : Set V} (hAB : Disjoint A B) :
    (bipartiteBetween G A B).IsBipartite := (isBipartiteWith_bipartiteBetween hAB).isBipartite

end BipartiteBetween

/-- Oriented-side finite matching represented by matched `(right, left)` pairs `(r, l) ∈ pairs`
with `r` on the right side $R^{\mathcal{M}}$ and `l` on the left side $L^{\mathcal{M}}$. -/
@[ext]
structure BipartiteMatching (V : Type*) where
  /-- Finite set of matched `(right, left)` vertex pairs. -/
  pairs : Finset (V × V)
  deriving DecidableEq

namespace BipartiteMatching
variable {V : Type*}

/-- Empty bipartite matching with no matched pairs. -/
instance instEmptyCollection : EmptyCollection (BipartiteMatching V) := ⟨⟨∅⟩⟩
/-- Partial order on `BipartiteMatching V` given by inclusion of pair sets. -/
instance instPartialOrder : PartialOrder (BipartiteMatching V) :=
  PartialOrder.lift BipartiteMatching.pairs fun _ _ ↦ BipartiteMatching.ext
@[simp] theorem empty_pairs : (∅ : BipartiteMatching V).pairs = ∅ := by rfl
@[simp] theorem le_iff_pairs_subset {M₁ M₂ : BipartiteMatching V} :
    M₁ ≤ M₂ ↔ M₁.pairs ⊆ M₂.pairs := by rfl
/-- Number of edges in a bipartite matching. -/
def size (M : BipartiteMatching V) : ℕ := #M.pairs
theorem size_def (M : BipartiteMatching V) : M.size = #M.pairs := by rfl
@[simp] theorem size_empty : (∅ : BipartiteMatching V).size = 0 := by rfl

section DecidableVerts
variable [DecidableEq V]

/-- Set $R^{\mathcal{M}}$ of matched right-side vertices. -/
def rightVerts (M : BipartiteMatching V) : Finset V := M.pairs.image Prod.fst
theorem rightVerts_def (M : BipartiteMatching V) :
    M.rightVerts = M.pairs.image Prod.fst := by rfl
@[simp, grind =] theorem mem_rightVerts_iff {M : BipartiteMatching V} {r : V} :
    r ∈ M.rightVerts ↔ ∃ l, (r, l) ∈ M.pairs := by simp [rightVerts]
@[simp] theorem rightVerts_empty : (∅ : BipartiteMatching V).rightVerts = ∅ := by
  simp [rightVerts]
/-- Set $L^{\mathcal{M}}$ of matched left-side vertices. -/
def leftVerts (M : BipartiteMatching V) : Finset V := M.pairs.image Prod.snd
theorem leftVerts_def (M : BipartiteMatching V) :
    M.leftVerts = M.pairs.image Prod.snd := by rfl
@[simp, grind =] theorem mem_leftVerts_iff {M : BipartiteMatching V} {l : V} :
    l ∈ M.leftVerts ↔ ∃ r, (r, l) ∈ M.pairs := by simp [leftVerts]
@[simp] theorem leftVerts_empty : (∅ : BipartiteMatching V).leftVerts = ∅ := by simp [leftVerts]
/-- Set $V(\mathcal{M}) = R^{\mathcal{M}} \cup L^{\mathcal{M}}$ of all matched vertices. -/
def verts (M : BipartiteMatching V) : Finset V := M.rightVerts ∪ M.leftVerts
theorem verts_def (M : BipartiteMatching V) : M.verts = M.rightVerts ∪ M.leftVerts := by rfl
@[simp, grind =] theorem mem_verts_iff {M : BipartiteMatching V} {v : V} :
    v ∈ M.verts ↔ v ∈ M.rightVerts ∨ v ∈ M.leftVerts := by rw [verts_def, mem_union]
@[simp] theorem verts_empty : (∅ : BipartiteMatching V).verts = ∅ := by simp [verts_def]
/-- Undirected edge finset $E^{\mathcal{M}}$ of a bipartite matching. -/
def edgeFinset (M : BipartiteMatching V) : Finset (Sym2 V) := M.pairs.image fun p ↦ s(p.1, p.2)
theorem edgeFinset_def (M : BipartiteMatching V) :
    M.edgeFinset = M.pairs.image fun p ↦ s(p.1, p.2) := by rfl
@[simp, grind =] theorem mem_edgeFinset_iff {M : BipartiteMatching V} {e : Sym2 V} :
    e ∈ M.edgeFinset ↔ ∃ r l, (r, l) ∈ M.pairs ∧ s(r, l) = e := by simp [edgeFinset]
@[simp] theorem edgeFinset_empty : (∅ : BipartiteMatching V).edgeFinset = ∅ := by
  simp [edgeFinset]
/-- Adjoining a matched pair `(r, l)` to `M`. -/
def insertPair (M : BipartiteMatching V) (r l : V) : BipartiteMatching V :=
  ⟨insert (r, l) M.pairs⟩
theorem insertPair_def (M : BipartiteMatching V) (r l : V) :
    M.insertPair r l = ⟨insert (r, l) M.pairs⟩ := by rfl
@[simp] theorem pairs_insertPair (M : BipartiteMatching V) (r l : V) :
    (M.insertPair r l).pairs = insert (r, l) M.pairs := by rfl
@[simp] theorem rightVerts_insertPair (M : BipartiteMatching V) (r l : V) :
    (M.insertPair r l).rightVerts = insert r M.rightVerts := by simp [rightVerts, image_insert]
@[simp] theorem leftVerts_insertPair (M : BipartiteMatching V) (r l : V) :
    (M.insertPair r l).leftVerts = insert l M.leftVerts := by simp [leftVerts, image_insert]
@[simp] theorem verts_insertPair (M : BipartiteMatching V) (r l : V) :
    (M.insertPair r l).verts = insert r (insert l M.verts) := by
  ext x; simp [verts_def, or_left_comm]
@[simp] theorem edgeFinset_insertPair (M : BipartiteMatching V) (r l : V) :
    (M.insertPair r l).edgeFinset = insert s(r, l) M.edgeFinset := by
  simp [edgeFinset, image_insert]
theorem size_insertPair_of_notMem {M : BipartiteMatching V} {r l : V} (h : (r, l) ∉ M.pairs) :
    (M.insertPair r l).size = M.size + 1 := card_insert_of_notMem h
/-- Removing all pairs in `M` whose left endpoint equals `l`. -/
def eraseLeft (M : BipartiteMatching V) (l : V) : BipartiteMatching V :=
  ⟨M.pairs.filter fun p ↦ p.2 ≠ l⟩
theorem eraseLeft_def (M : BipartiteMatching V) (l : V) :
    M.eraseLeft l = ⟨M.pairs.filter fun p ↦ p.2 ≠ l⟩ := by rfl
@[simp, grind =] theorem mem_pairs_eraseLeft_iff {M : BipartiteMatching V} {l : V} {p : V × V} :
    p ∈ (M.eraseLeft l).pairs ↔ p ∈ M.pairs ∧ p.2 ≠ l := by rw [eraseLeft_def]; exact mem_filter
@[simp] theorem leftVerts_eraseLeft (M : BipartiteMatching V) (l : V) :
    (M.eraseLeft l).leftVerts = M.leftVerts.erase l := by
  ext x; simp only [mem_leftVerts_iff, mem_pairs_eraseLeft_iff, mem_erase, ne_eq]
  exact ⟨fun ⟨r, hrl, hne⟩ ↦ ⟨hne, r, hrl⟩, fun ⟨hne, r, hrl⟩ ↦ ⟨r, hrl, hne⟩⟩
theorem notMem_leftVerts_eraseLeft (M : BipartiteMatching V) (l : V) :
    l ∉ (M.eraseLeft l).leftVerts := by simp
end DecidableVerts
end BipartiteMatching

/-! ### Matching Predicates and Bridge to `SimpleGraph.matchingNumber` -/

section MatchingPredicates
variable {V : Type*}

/-- `M` is a valid bipartite matching in `G` between right-side `A` and left-side `B`. -/
def IsValidMatching (G : SimpleGraph V) (A B : Finset V) (M : BipartiteMatching V) : Prop :=
  (∀ p ∈ M.pairs, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
  (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.2 = q.2 → p = q) ∧
  (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 ≠ q.2)
theorem isValidMatching_def (G : SimpleGraph V) (A B : Finset V) (M : BipartiteMatching V) :
    IsValidMatching G A B M =
      ((∀ p ∈ M.pairs, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.2 = q.2 → p = q) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 ≠ q.2)) := by rfl
@[simp, grind =] theorem isValidMatching_iff {G : SimpleGraph V} {A B : Finset V}
    {M : BipartiteMatching V} :
    IsValidMatching G A B M ↔
      (∀ p ∈ M.pairs, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.2 = q.2 → p = q) ∧
      (∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p.1 ≠ q.2) := by rfl
theorem isValidMatching_empty (G : SimpleGraph V) (A B : Finset V) :
    IsValidMatching G A B ∅ := by simp

namespace IsValidMatching

variable {G : SimpleGraph V} {A B : Finset V} {M : BipartiteMatching V}

theorem fst_mem (hM : IsValidMatching G A B M) {p : V × V} (hp : p ∈ M.pairs) : p.1 ∈ A :=
  (hM.1 p hp).1
theorem snd_mem (hM : IsValidMatching G A B M) {p : V × V} (hp : p ∈ M.pairs) : p.2 ∈ B :=
  (hM.1 p hp).2.1
theorem adj (hM : IsValidMatching G A B M) {p : V × V} (hp : p ∈ M.pairs) : G.Adj p.1 p.2 :=
  (hM.1 p hp).2.2
theorem eq_of_fst_eq (hM : IsValidMatching G A B M) {p q : V × V} (hp : p ∈ M.pairs)
    (hq : q ∈ M.pairs) (h : p.1 = q.1) : p = q := hM.2.1 p hp q hq h
theorem eq_of_snd_eq (hM : IsValidMatching G A B M) {p q : V × V} (hp : p ∈ M.pairs)
    (hq : q ∈ M.pairs) (h : p.2 = q.2) : p = q := hM.2.2.1 p hp q hq h
theorem fst_ne_snd (hM : IsValidMatching G A B M) {p q : V × V} (hp : p ∈ M.pairs)
    (hq : q ∈ M.pairs) : p.1 ≠ q.2 := hM.2.2.2 p hp q hq
theorem mono {A' B' : Finset V} (hM : IsValidMatching G A B M) (hA : A ⊆ A') (hB : B ⊆ B') :
    IsValidMatching G A' B' M :=
  ⟨fun _ hp ↦ ⟨hA (hM.fst_mem hp), hB (hM.snd_mem hp), hM.adj hp⟩, hM.2.1, hM.2.2.1, hM.2.2.2⟩
theorem subset_pairs {M' : BipartiteMatching V} (hM : IsValidMatching G A B M)
    (hsub : M'.pairs ⊆ M.pairs) : IsValidMatching G A B M' :=
  ⟨fun p hp ↦ hM.1 p (hsub hp), fun p hp q hq ↦ hM.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hM.2.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hM.2.2.2 p (hsub hp) q (hsub hq)⟩

section DecidableAPI

variable [DecidableEq V]

theorem rightVerts_subset (hM : IsValidMatching G A B M) : M.rightVerts ⊆ A := by
  intro r hr; rcases BipartiteMatching.mem_rightVerts_iff.mp hr with ⟨l, hrl⟩
  exact hM.fst_mem hrl
theorem leftVerts_subset (hM : IsValidMatching G A B M) : M.leftVerts ⊆ B := by
  intro l hl; rcases BipartiteMatching.mem_leftVerts_iff.mp hl with ⟨r, hrl⟩
  exact hM.snd_mem hrl
theorem disjoint_rightVerts_leftVerts (hM : IsValidMatching G A B M) :
    Disjoint M.rightVerts M.leftVerts := by
  rw [Finset.disjoint_left]; intro v hvR hvL
  rcases BipartiteMatching.mem_rightVerts_iff.mp hvR with ⟨l, hvl⟩
  rcases BipartiteMatching.mem_leftVerts_iff.mp hvL with ⟨r, hrv⟩
  exact hM.fst_ne_snd hvl hrv rfl
theorem card_rightVerts (hM : IsValidMatching G A B M) : #M.rightVerts = M.size := by
  rw [BipartiteMatching.rightVerts_def, BipartiteMatching.size_def]
  exact card_image_of_injOn fun _ hp _ hq h ↦ hM.eq_of_fst_eq hp hq h
theorem card_leftVerts (hM : IsValidMatching G A B M) : #M.leftVerts = M.size := by
  rw [BipartiteMatching.leftVerts_def, BipartiteMatching.size_def]
  exact card_image_of_injOn fun _ hp _ hq h ↦ hM.eq_of_snd_eq hp hq h
theorem card_edgeFinset (hM : IsValidMatching G A B M) : #M.edgeFinset = M.size := by
  rw [BipartiteMatching.edgeFinset_def, BipartiteMatching.size_def]
  refine card_image_of_injOn fun p hp q hq heq ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact (hM.fst_ne_snd hp hq h1).elim
theorem card_verts (hM : IsValidMatching G A B M) : #M.verts = 2 * M.size := by
  rw [BipartiteMatching.verts_def, card_union_of_disjoint hM.disjoint_rightVerts_leftVerts,
    hM.card_rightVerts, hM.card_leftVerts, two_mul]
theorem existsUnique_left_of_mem_rightVerts (hM : IsValidMatching G A B M) {r : V}
    (hr : r ∈ M.rightVerts) : ∃! l, (r, l) ∈ M.pairs := by
  rcases BipartiteMatching.mem_rightVerts_iff.mp hr with ⟨l, hrl⟩
  exact ⟨l, hrl, fun l' hrl' ↦ congrArg Prod.snd (hM.eq_of_fst_eq hrl' hrl rfl)⟩
theorem existsUnique_right_of_mem_leftVerts (hM : IsValidMatching G A B M) {l : V}
    (hl : l ∈ M.leftVerts) : ∃! r, (r, l) ∈ M.pairs := by
  rcases BipartiteMatching.mem_leftVerts_iff.mp hl with ⟨r, hrl⟩
  exact ⟨r, hrl, fun r' hr'l ↦ congrArg Prod.fst (hM.eq_of_snd_eq hr'l hrl rfl)⟩

/-- Adjoining an unmatched edge `(r, l)` between disjoint sides `A` and `B` yields a valid
matching. -/
theorem insertPair (hM : IsValidMatching G A B M) (hAB : Disjoint A B) {r l : V} (hr : r ∈ A)
    (hl : l ∈ B) (hadj : G.Adj r l) (hrM : r ∉ M.rightVerts) (hlM : l ∉ M.leftVerts) :
    IsValidMatching G A B (M.insertPair r l) := by
  have hmem : ∀ p ∈ (M.insertPair r l).pairs, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2 := by
    intro p hp; rcases mem_insert.mp hp with rfl | hp'
    · exact ⟨hr, hl, hadj⟩
    · exact hM.1 p hp'
  refine ⟨hmem, ?_, ?_, fun p hp q hq ↦
    Finset.disjoint_iff_ne.mp hAB _ (hmem p hp).1 _ (hmem q hq).2.1⟩
  · intro p hp q hq heq
    rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
    · rfl
    · have hq_eq : q = (r, q.2) := Prod.ext heq.symm rfl
      exact (hrM (BipartiteMatching.mem_rightVerts_iff.mpr ⟨q.2, hq_eq ▸ hq'⟩)).elim
    · have hp_eq : p = (r, p.2) := Prod.ext heq rfl
      exact (hrM (BipartiteMatching.mem_rightVerts_iff.mpr ⟨p.2, hp_eq ▸ hp'⟩)).elim
    · exact hM.eq_of_fst_eq hp' hq' heq
  · intro p hp q hq heq
    rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
    · rfl
    · have hq_eq : q = (q.1, l) := Prod.ext rfl heq.symm
      exact (hlM (BipartiteMatching.mem_leftVerts_iff.mpr ⟨q.1, hq_eq ▸ hq'⟩)).elim
    · have hp_eq : p = (p.1, l) := Prod.ext rfl heq
      exact (hlM (BipartiteMatching.mem_leftVerts_iff.mpr ⟨p.1, hp_eq ▸ hp'⟩)).elim
    · exact hM.eq_of_snd_eq hp' hq' heq

theorem eraseLeft (hM : IsValidMatching G A B M) (l : V) :
    IsValidMatching G A B (M.eraseLeft l) :=
  hM.subset_pairs fun _ hp ↦ (BipartiteMatching.mem_pairs_eraseLeft_iff.mp hp).1
theorem rightVerts_eraseLeft_of_mem (hM : IsValidMatching G A B M) {r l : V}
    (hp : (r, l) ∈ M.pairs) : (M.eraseLeft l).rightVerts = M.rightVerts.erase r := by
  ext x
  simp only [BipartiteMatching.mem_rightVerts_iff, BipartiteMatching.mem_pairs_eraseLeft_iff,
    mem_erase, ne_eq]
  refine ⟨fun ⟨y, hxy, hyl⟩ ↦ ⟨?_, y, hxy⟩, fun ⟨hxr, y, hxy⟩ ↦ ⟨y, hxy, ?_⟩⟩
  · rintro rfl; exact hyl (congrArg Prod.snd (hM.eq_of_fst_eq hxy hp rfl))
  · rintro rfl; exact hxr (congrArg Prod.fst (hM.eq_of_snd_eq hxy hp rfl))
theorem size_eraseLeft_add_one (hM : IsValidMatching G A B M) {l : V} (hl : l ∈ M.leftVerts) :
    (M.eraseLeft l).size + 1 = M.size := by
  rw [← (hM.eraseLeft l).card_leftVerts, BipartiteMatching.leftVerts_eraseLeft,
    card_erase_add_one hl, hM.card_leftVerts]

end DecidableAPI

end IsValidMatching

/-- `M` is a maximal matching in `G` between `A` and `B` if `M` is valid and every edge of `G`
between `A` and `B` has at least one endpoint matched in `M`. -/
def IsMaximalMatching [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (M : BipartiteMatching V) : Prop :=
  IsValidMatching G A B M ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ M.rightVerts ∨ b ∈ M.leftVerts
theorem isMaximalMatching_def [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (M : BipartiteMatching V) :
    IsMaximalMatching G A B M =
      (IsValidMatching G A B M ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ M.rightVerts ∨ b ∈ M.leftVerts) := by rfl

/-- `M` is a maximum matching in `G` between `A` and `B` if `M` has maximum `size` among all
valid matchings between `A` and `B`. -/
def IsMaximumMatching (G : SimpleGraph V) (A B : Finset V) (M : BipartiteMatching V) : Prop :=
  IsValidMatching G A B M ∧ ∀ M', IsValidMatching G A B M' → M'.size ≤ M.size
theorem isMaximumMatching_def (G : SimpleGraph V) (A B : Finset V) (M : BipartiteMatching V) :
    IsMaximumMatching G A B M =
      (IsValidMatching G A B M ∧ ∀ M', IsValidMatching G A B M' → M'.size ≤ M.size) := by rfl

/-- Between any two finsets `A` and `B`, a maximum matching in `G` exists. -/
theorem exists_isMaximumMatching (G : SimpleGraph V) (A B : Finset V) :
    ∃ M, IsMaximumMatching G A B M := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ M, IsValidMatching G A B M ∧ M.size = k}
  have hne : S.Nonempty := ⟨0, ∅, isValidMatching_empty G A B, BipartiteMatching.size_empty⟩
  have hbdd : BddAbove S := ⟨#(A ×ˢ B), by
    rintro _ ⟨M, hM, rfl⟩; rw [BipartiteMatching.size_def]
    exact card_le_card fun p hp ↦ mem_product.mpr ⟨hM.fst_mem hp, hM.snd_mem hp⟩⟩
  rcases Nat.sSup_mem hne hbdd with ⟨M, hM, hsz⟩
  exact ⟨M, hM, fun M' hM' ↦ hsz ▸ le_csSup hbdd ⟨M', hM', rfl⟩⟩

section ImplicitMatchingTheorems

variable {G : SimpleGraph V} {A B : Finset V}

@[simp, grind =] theorem isMaximalMatching_iff [DecidableEq V] {M : BipartiteMatching V} :
    IsMaximalMatching G A B M ↔
      IsValidMatching G A B M ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a ∈ M.rightVerts ∨ b ∈ M.leftVerts := by rfl
theorem isMaximalMatching_empty_iff [DecidableEq V] :
    IsMaximalMatching G A B ∅ ↔ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by simp

/-- When `Disjoint A B`, `IsMaximalMatching G A B M` is equivalent to `Maximal` under `⊆`. -/
theorem isMaximalMatching_iff_maximal [DecidableEq V] (hAB : Disjoint A B)
    {M : BipartiteMatching V} :
    IsMaximalMatching G A B M ↔ Maximal (IsValidMatching G A B) M := by
  constructor
  · rintro ⟨hM, hcov⟩; refine ⟨hM, fun M' hM' hsub p hp ↦ ?_⟩
    rcases hcov p.1 (hM'.fst_mem hp) p.2 (hM'.snd_mem hp) (hM'.adj hp) with hp1 | hp2
    · rcases BipartiteMatching.mem_rightVerts_iff.mp hp1 with ⟨l, hpl⟩
      exact hM'.eq_of_fst_eq hp (hsub hpl) rfl ▸ hpl
    · rcases BipartiteMatching.mem_leftVerts_iff.mp hp2 with ⟨r, hrp⟩
      exact hM'.eq_of_snd_eq hp (hsub hrp) rfl ▸ hrp
  · intro hMax; refine ⟨hMax.1, fun a ha b hb hadj ↦ ?_⟩
    by_contra hnot; push Not at hnot; rcases hnot with ⟨haM, hbM⟩
    have hvalid' := hMax.1.insertPair hAB ha hb hadj haM hbM
    have hle : M ≤ M.insertPair a b := by
      rw [BipartiteMatching.le_iff_pairs_subset, BipartiteMatching.pairs_insertPair]
      exact subset_insert (a, b) M.pairs
    have hback := BipartiteMatching.le_iff_pairs_subset.mp (hMax.2 hvalid' hle)
    have hab : (a, b) ∈ M.pairs :=
      hback (BipartiteMatching.pairs_insertPair M a b ▸ mem_insert_self (a, b) M.pairs)
    exact haM (BipartiteMatching.mem_rightVerts_iff.mpr ⟨b, hab⟩)

/-- If `M₀` is maximal between disjoint `A` and `B`, `M₁` is valid, and `M₀.verts ⊆ M₁.verts`,
then `M₁` is also maximal between `A` and `B`. -/
theorem IsMaximalMatching.of_verts_subset [DecidableEq V] {M₀ M₁ : BipartiteMatching V}
    (hM₀ : IsMaximalMatching G A B M₀) (hM₁ : IsValidMatching G A B M₁) (hAB : Disjoint A B)
    (hsub : M₀.verts ⊆ M₁.verts) : IsMaximalMatching G A B M₁ := by
  refine ⟨hM₁, fun a ha b hb hadj ↦ ?_⟩
  rcases hM₀.2 a ha b hb hadj with ha₀ | hb₀
  · rcases BipartiteMatching.mem_verts_iff.mp
        (hsub (BipartiteMatching.mem_verts_iff.mpr (Or.inl ha₀))) with haR | haL
    · exact Or.inl haR
    · exact (Finset.disjoint_left.mp hAB ha (hM₁.leftVerts_subset haL)).elim
  · rcases BipartiteMatching.mem_verts_iff.mp
        (hsub (BipartiteMatching.mem_verts_iff.mpr (Or.inr hb₀))) with hbR | hbL
    · exact (Finset.disjoint_left.mp hAB (hM₁.rightVerts_subset hbR) hb).elim
    · exact Or.inr hbL

@[simp, grind =] theorem isMaximumMatching_iff {M : BipartiteMatching V} :
    IsMaximumMatching G A B M ↔
      IsValidMatching G A B M ∧ ∀ M', IsValidMatching G A B M' → M'.size ≤ M.size := by rfl

/-- Every maximum matching between disjoint finsets `A` and `B` is maximal. -/
theorem IsMaximumMatching.isMaximalMatching [DecidableEq V] {M : BipartiteMatching V}
    (hM : IsMaximumMatching G A B M) (hAB : Disjoint A B) : IsMaximalMatching G A B M := by
  refine ⟨hM.1, fun a ha b hb hadj ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨haM, hbM⟩
  have hnotMem : (a, b) ∉ M.pairs := fun hab ↦
    haM (BipartiteMatching.mem_rightVerts_iff.mpr ⟨b, hab⟩)
  have hle := hM.2 (M.insertPair a b) (hM.1.insertPair hAB ha hb hadj haM hbM)
  rw [BipartiteMatching.size_insertPair_of_notMem hnotMem] at hle; omega

/-- Canonical `Subgraph` of `bipartiteBetween G A B` associated to a valid matching `M`. -/
def BipartiteMatching.toSubgraph (M : BipartiteMatching V) (hM : IsValidMatching G A B M) :
    (bipartiteBetween G (A : Set V) (B : Set V)).Subgraph where
  verts := {v : V | ∃ p ∈ M.pairs, p.1 = v ∨ p.2 = v}
  Adj u v := (u, v) ∈ M.pairs ∨ (v, u) ∈ M.pairs
  adj_sub := by
    rintro _ _ (h | h)
    · exact ⟨hM.adj h, Or.inl ⟨hM.fst_mem h, hM.snd_mem h⟩⟩
    · exact ⟨(hM.adj h).symm, Or.inr ⟨hM.snd_mem h, hM.fst_mem h⟩⟩
  edge_vert := by
    rintro u v (h | h)
    · exact ⟨(u, v), h, Or.inl rfl⟩
    · exact ⟨(v, u), h, Or.inr rfl⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp] theorem BipartiteMatching.toSubgraph_adj (M : BipartiteMatching V)
    (hM : IsValidMatching G A B M) {u v : V} :
    (M.toSubgraph hM).Adj u v ↔ (u, v) ∈ M.pairs ∨ (v, u) ∈ M.pairs := by rfl
@[simp] theorem BipartiteMatching.mem_verts_toSubgraph_iff (M : BipartiteMatching V)
    (hM : IsValidMatching G A B M) {v : V} :
    v ∈ (M.toSubgraph hM).verts ↔ ∃ p ∈ M.pairs, p.1 = v ∨ p.2 = v := by rfl

theorem BipartiteMatching.verts_toSubgraph [DecidableEq V] (M : BipartiteMatching V)
    (hM : IsValidMatching G A B M) : (M.toSubgraph hM).verts = (M.verts : Set V) := by
  ext v
  simp only [BipartiteMatching.mem_verts_toSubgraph_iff, mem_coe, BipartiteMatching.mem_verts_iff,
    BipartiteMatching.mem_rightVerts_iff, BipartiteMatching.mem_leftVerts_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨r, l⟩, hrl, rfl | rfl⟩
    · exact Or.inl ⟨l, hrl⟩
    · exact Or.inr ⟨r, hrl⟩
  · rintro (⟨l, hvl⟩ | ⟨r, hrv⟩)
    · exact ⟨(v, l), hvl, Or.inl rfl⟩
    · exact ⟨(r, v), hrv, Or.inr rfl⟩

/-- `M.toSubgraph hM` is a `SimpleGraph.Subgraph.IsMatching`. -/
theorem BipartiteMatching.isMatching_toSubgraph (M : BipartiteMatching V)
    (hM : IsValidMatching G A B M) : (M.toSubgraph hM).IsMatching := by
  intro v hv
  rcases (M.mem_verts_toSubgraph_iff hM).mp hv with ⟨⟨r, l⟩, hrl, rfl | rfl⟩
  · refine ⟨l, (M.toSubgraph_adj hM).mpr (Or.inl hrl), fun w hw ↦ ?_⟩
    rcases (M.toSubgraph_adj hM).mp hw with hrw | hwr
    · exact congrArg Prod.snd (hM.eq_of_fst_eq hrw hrl rfl)
    · exact (hM.fst_ne_snd hrl hwr rfl).elim
  · refine ⟨r, (M.toSubgraph_adj hM).mpr (Or.inr hrl), fun w hw ↦ ?_⟩
    rcases (M.toSubgraph_adj hM).mp hw with hlw | hwl
    · exact (hM.fst_ne_snd hlw hrl rfl).elim
    · exact congrArg Prod.fst (hM.eq_of_snd_eq hwl hrl rfl)

/-- The coerced edge set of `M.toSubgraph hM` has cardinality `M.size`. -/
theorem BipartiteMatching.ncard_coe_edgeSet_toSubgraph (M : BipartiteMatching V)
    (hM : IsValidMatching G A B M) : (M.toSubgraph hM).coe.edgeSet.ncard = M.size := by
  classical
  let ψ : M.pairs → (M.toSubgraph hM).coe.edgeSet := fun p ↦
    ⟨s(⟨p.1.1, (M.mem_verts_toSubgraph_iff hM).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩,
       ⟨p.1.2, (M.mem_verts_toSubgraph_iff hM).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩),
     (M.toSubgraph_adj hM).mpr (Or.inl p.2)⟩
  have hψ : Function.Bijective ψ := ⟨fun p q hpq ↦ by
      rcases Sym2.eq_iff.mp (congrArg (Sym2.map Subtype.val ∘ Subtype.val) hpq) with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact (hM.fst_ne_snd p.2 q.2 h1).elim,
    fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v =>
      rcases (M.toSubgraph_adj hM).mp he with huv | hvu
      · exact ⟨⟨(u.1, v.1), huv⟩, rfl⟩
      · exact ⟨⟨(v.1, u.1), hvu⟩, Subtype.ext Sym2.eq_swap⟩⟩
  rw [← Nat.card_coe_set_eq, ← (Nat.card_congr (Equiv.ofBijective ψ hψ)),
    Nat.card_eq_fintype_card, Fintype.card_coe, BipartiteMatching.size_def]

/-- Every valid matching between `A` and `B` has size at most the matching number of
`bipartiteBetween G A B`. -/
theorem IsValidMatching.size_le_matchingNumber [Finite V] {M : BipartiteMatching V}
    (hM : IsValidMatching G A B M) :
    M.size ≤ (bipartiteBetween G (A : Set V) (B : Set V)).matchingNumber := by
  rw [← M.ncard_coe_edgeSet_toSubgraph hM]
  exact (M.isMatching_toSubgraph hM).ncard_coe_edgeSet_le_matchingNumber

private lemma exists_isValidMatching_size_eq_matchingNumber [Finite V] (hAB : Disjoint A B) :
    ∃ M : BipartiteMatching V, IsValidMatching G A B M ∧
      M.size = (bipartiteBetween G (A : Set V) (B : Set V)).matchingNumber := by
  classical
  let H := bipartiteBetween G (A : Set V) (B : Set V)
  obtain ⟨S, hSM, _, hScard⟩ :=
    cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber H)
  let M : BipartiteMatching V := ⟨(A ×ˢ B).filter fun p ↦ S.Adj p.1 p.2⟩
  have hvalid : IsValidMatching G A B M :=
    ⟨fun p hp ↦ ⟨(mem_product.mp (mem_filter.mp hp).1).1,
        (mem_product.mp (mem_filter.mp hp).1).2, (S.adj_sub (mem_filter.mp hp).2).1⟩,
     fun p hp q hq heq ↦ Prod.ext heq
        (hSM.eq_of_adj_left (mem_filter.mp hp).2 (heq ▸ (mem_filter.mp hq).2)),
     fun p hp q hq heq ↦ Prod.ext
        (hSM.eq_of_adj_right (mem_filter.mp hp).2 (heq ▸ (mem_filter.mp hq).2)) heq,
     fun p hp q hq ↦ Finset.disjoint_iff_ne.mp hAB _
        (mem_product.mp (mem_filter.mp hp).1).1 _ (mem_product.mp (mem_filter.mp hq).1).2⟩
  let φ : M.pairs → S.coe.edgeSet := fun p ↦
    have hpS : S.Adj p.1.1 p.1.2 := (mem_filter.mp p.2).2
    ⟨s(⟨p.1.1, S.edge_vert hpS⟩, ⟨p.1.2, S.edge_vert hpS.symm⟩), hpS⟩
  have hφ : Function.Bijective φ := ⟨fun p q hpq ↦ by
      rcases Sym2.eq_iff.mp (congrArg (Sym2.map Subtype.val ∘ Subtype.val) hpq) with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact (hvalid.fst_ne_snd p.2 q.2 h1).elim,
    fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v =>
      have huvS : S.Adj u.1 v.1 := he
      rcases (S.adj_sub huvS).2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact ⟨⟨(u.1, v.1), mem_filter.mpr ⟨mem_product.mpr ⟨huA, hvB⟩, huvS⟩⟩, rfl⟩
      · exact ⟨⟨(v.1, u.1), mem_filter.mpr ⟨mem_product.mpr ⟨hvA, huB⟩, huvS.symm⟩⟩,
          Subtype.ext Sym2.eq_swap⟩⟩
  refine ⟨M, hvalid, ?_⟩
  rw [← hScard, ← Nat.card_coe_set_eq, ← (Nat.card_congr (Equiv.ofBijective φ hφ)),
    Nat.card_eq_fintype_card, Fintype.card_coe, BipartiteMatching.size_def]

/-- When `Disjoint A B` on a finite vertex type, `M` is a maximum matching between `A` and `B`
if and only if `M` is valid and `M.size` equals `(bipartiteBetween G A B).matchingNumber`. -/
theorem isMaximumMatching_iff_size_eq_matchingNumber [Finite V] (hAB : Disjoint A B)
    {M : BipartiteMatching V} :
    IsMaximumMatching G A B M ↔
      IsValidMatching G A B M ∧
        M.size = (bipartiteBetween G (A : Set V) (B : Set V)).matchingNumber := by
  refine ⟨fun ⟨hM, hmax⟩ ↦ ?_,
    fun ⟨hM, hsz⟩ ↦ ⟨hM, fun M' hM' ↦ hsz ▸ hM'.size_le_matchingNumber⟩⟩
  obtain ⟨M₀, hM₀, hsz₀⟩ := exists_isValidMatching_size_eq_matchingNumber (G := G) hAB
  exact ⟨hM, le_antisymm hM.size_le_matchingNumber (hsz₀ ▸ hmax M₀ hM₀)⟩
theorem IsMaximumMatching.size_eq_matchingNumber [Finite V] {M : BipartiteMatching V}
    (hM : IsMaximumMatching G A B M) (hAB : Disjoint A B) :
    M.size = (bipartiteBetween G (A : Set V) (B : Set V)).matchingNumber :=
  ((isMaximumMatching_iff_size_eq_matchingNumber hAB).mp hM).2
end ImplicitMatchingTheorems
end MatchingPredicates

/-! ### 3. Oracle State and Data-Structure Conditions -/

/-- State maintained by the 2-admissibility Oracle: partition sets `L` and `R`, candidate vertex
set `candidates`, cached neighborhoods `nL` and `nR`, and per-vertex matchings `matching`. -/
@[ext]
structure OracleState (V : Type*) where
  /-- Remaining vertices not yet returned by the Oracle. -/
  L : Finset V
  /-- Returned vertices $V \setminus L$. -/
  R : Finset V
  /-- Candidate vertices in `L` ready to be returned. -/
  candidates : Finset V
  /-- Cached left-neighborhood sets $N_L(w)$. -/
  nL : V → Finset V
  /-- Cached right-neighborhood sets $N_R(w)$. -/
  nR : V → Finset V
  /-- Maintained bipartite matchings $\mathcal{M}_w$. -/
  matching : V → BipartiteMatching V

section OracleConditions
variable {V : Type*}

/-- First Oracle invariant: `st.candidates` consists precisely of vertices `u ∈ st.L` whose
radius-`2` path-packing number into `st.L` is at most `p`. -/
def OracleCond1 (G : SimpleGraph V) (p : ℕ) (st : OracleState V) : Prop :=
  ∀ u : V, u ∈ st.candidates ↔ u ∈ st.L ∧ G.pathPackingNumber 2 (st.L : Set V) u ≤ p
theorem oracleCond1_def (G : SimpleGraph V) (p : ℕ) (st : OracleState V) :
    OracleCond1 G p st =
      ∀ u : V, u ∈ st.candidates ↔ u ∈ st.L ∧ G.pathPackingNumber 2 (st.L : Set V) u ≤ p := by rfl
@[simp, grind =] theorem oracleCond1_iff {G : SimpleGraph V} {p : ℕ} {st : OracleState V} :
    OracleCond1 G p st ↔
      ∀ u : V, u ∈ st.candidates ↔ u ∈ st.L ∧ G.pathPackingNumber 2 (st.L : Set V) u ≤ p := by rfl
/-- Under `OracleCond1`, every candidate vertex belongs to `st.L`. -/
theorem OracleCond1.candidates_subset_L {G : SimpleGraph V} {p : ℕ} {st : OracleState V}
    (h : OracleCond1 G p st) : st.candidates ⊆ st.L :=
  fun u hu ↦ ((oracleCond1_iff.mp h u).mp hu).1

section FiniteOracleConditions
variable [Fintype V] [DecidableEq V]

/-- Second Oracle invariant: `(st.L, st.R)` partitions `Finset.univ`, and `st.nL`, `st.nR` equal
`leftNeighbors G st.L` and `rightNeighbors G st.L` at every vertex. -/
def OracleCond2 (G : SimpleGraph V) [DecidableRel G.Adj] (st : OracleState V) : Prop :=
  Disjoint st.L st.R ∧ st.L ∪ st.R = Finset.univ ∧
    ∀ w : V, st.nL w = leftNeighbors G st.L w ∧ st.nR w = rightNeighbors G st.L w
theorem oracleCond2_def (G : SimpleGraph V) [DecidableRel G.Adj] (st : OracleState V) :
    OracleCond2 G st =
      (Disjoint st.L st.R ∧ st.L ∪ st.R = Finset.univ ∧
        ∀ w : V, st.nL w = leftNeighbors G st.L w ∧ st.nR w = rightNeighbors G st.L w) := by rfl
@[simp, grind =] theorem oracleCond2_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {st : OracleState V} :
    OracleCond2 G st ↔
      Disjoint st.L st.R ∧ st.L ∪ st.R = Finset.univ ∧
        ∀ w : V, st.nL w = leftNeighbors G st.L w ∧ st.nR w = rightNeighbors G st.L w := by rfl

/-- Third Oracle invariant: for every `w ∈ st.L`, `st.matching w` is maximal between
`rightNeighbors G st.L w` and `twoStepLeft G st.L w`, non-candidates satisfy
`p + 1 ≤ #(leftNeighbors G st.L w) + (st.matching w).size`, and `st.matching w = ∅` outside
`st.L`. -/
def OracleCond3 (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (st : OracleState V) : Prop :=
  (∀ w ∈ st.L,
    IsMaximalMatching G (rightNeighbors G st.L w) (twoStepLeft G st.L w) (st.matching w) ∧
    (w ∉ st.candidates → p + 1 ≤ #(leftNeighbors G st.L w) + (st.matching w).size)) ∧
  (∀ w ∉ st.L, st.matching w = ∅)
theorem oracleCond3_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) (st : OracleState V) :
    OracleCond3 G p st =
      ((∀ w ∈ st.L,
        IsMaximalMatching G (rightNeighbors G st.L w) (twoStepLeft G st.L w) (st.matching w) ∧
        (w ∉ st.candidates → p + 1 ≤ #(leftNeighbors G st.L w) + (st.matching w).size)) ∧
      (∀ w ∉ st.L, st.matching w = ∅)) := by rfl
@[simp, grind =] theorem oracleCond3_iff {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}
    {st : OracleState V} :
    OracleCond3 G p st ↔
      (∀ w ∈ st.L,
        IsMaximalMatching G (rightNeighbors G st.L w) (twoStepLeft G st.L w) (st.matching w) ∧
        (w ∉ st.candidates → p + 1 ≤ #(leftNeighbors G st.L w) + (st.matching w).size)) ∧
      (∀ w ∉ st.L, st.matching w = ∅) := by rfl

/-- Combined Oracle data-structure invariant holding after initialization and across updates. -/
def OracleConditionsHold (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (st : OracleState V) : Prop :=
  OracleCond1 G p st ∧ OracleCond2 G st ∧ OracleCond3 G p st
theorem oracleConditionsHold_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (st : OracleState V) :
    OracleConditionsHold G p st =
      (OracleCond1 G p st ∧ OracleCond2 G st ∧ OracleCond3 G p st) := by rfl
@[simp, grind =] theorem oracleConditionsHold_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} {st : OracleState V} :
    OracleConditionsHold G p st ↔
      OracleCond1 G p st ∧ OracleCond2 G st ∧ OracleCond3 G p st := by rfl
end FiniteOracleConditions
end OracleConditions

end Papers.arxiv_2505_03419
