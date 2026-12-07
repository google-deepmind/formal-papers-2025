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

public import Papers.arxiv_2505_03419.Defs
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Auxiliary Matching Digraph and Algorithm `Augmenting`

This module formalizes the auxiliary matching digraph $\vec{H}_v$, the source and sink sets $S$
and $T$ with witness maps $\mathrm{out}$, Algorithm `Augmenting`, its work and space accounting,
the orientation claim on $H_v[\mathcal{M}_v]$, and Lemma 5 for `arXiv:2505.03419v2`
(*A practical algorithm for 2-admissibility*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_03419.auxDigraph`, `Papers.arxiv_2505_03419.claim_auxDigraph_orientation`
- `Papers.arxiv_2505_03419.sinkWitnesses`, `Papers.arxiv_2505_03419.sinkSet`,
  `Papers.arxiv_2505_03419.outSink`, `Papers.arxiv_2505_03419.sourceWitnesses`,
  `Papers.arxiv_2505_03419.sourceSet`, `Papers.arxiv_2505_03419.outSource`
- `Papers.arxiv_2505_03419.existsAugmentingDirPath`,
  `Papers.arxiv_2505_03419.augmentAlongDirPath`, `Papers.arxiv_2505_03419.augmenting`
- `Papers.arxiv_2505_03419.augmentingWork`, `Papers.arxiv_2505_03419.augmentingAuxSpace`
- `Papers.arxiv_2505_03419.lemma_augmenting`,
  `Papers.arxiv_2505_03419.errata_augmenting_nonmaximal_false`

## Source correspondence

- Algorithm `Augmenting` (`main.tex` lines 879–929): `auxDigraph`, `sinkWitnesses`, `sinkSet`,
  `outSink`, `sourceWitnesses`, `sourceSet`, `outSource`, `existsAugmentingDirPath`,
  `augmentAlongDirPath`, and `augmenting`.
- Orientation claim (`main.tex` lines 996–1001): `claim_auxDigraph_orientation`.
- Lemma 5 (`main.tex` lines 722–725, 989–1013): `augmentAlongDirPath_spec`,
  `lemma_augmenting`, and `errata_augmenting_nonmaximal_false`.
- Work and space bounds (`main.tex` lines 1038–1077): `augmentingWork`, `augmentingAuxSpace`,
  `augmentingAuxSpace_le`, `augmentingAuxSpace_le_three_mul_sq`, and `augmentingWork_le`.
-/

public section

namespace Papers.arxiv_2505_03419

open SimpleGraph Finset

/-! ### 1. Auxiliary Matching Digraph and Orientation Property -/

section AuxDigraph
variable {V : Type*} [Fintype V] [DecidableEq V]
section ExplicitAuxDigraph
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) (M : BipartiteMatching V)
/-- Auxiliary digraph orienting matched pairs from `rightNeighbors G L v` to `M.leftVerts` and
non-matching edges of `G` from `M.leftVerts` to `rightNeighbors G L v ∩ M.rightVerts`. -/
def auxDigraph : Digraph V where
  Adj x y :=
    (x ∈ rightNeighbors G L v ∧ y ∈ M.leftVerts ∧ (x, y) ∈ M.pairs) ∨
      (y ∈ rightNeighbors G L v ∧ y ∈ M.rightVerts ∧ x ∈ M.leftVerts ∧
        (y, x) ∉ M.pairs ∧ G.Adj y x)
theorem auxDigraph_def :
    auxDigraph G L v M =
      { Adj := fun x y ↦
          (x ∈ rightNeighbors G L v ∧ y ∈ M.leftVerts ∧ (x, y) ∈ M.pairs) ∨
            (y ∈ rightNeighbors G L v ∧ y ∈ M.rightVerts ∧ x ∈ M.leftVerts ∧
              (y, x) ∉ M.pairs ∧ G.Adj y x) } := by rfl
/-- Decidable adjacency relation on `auxDigraph G L v M`. -/
instance instDecidableRelAuxDigraphAdj : DecidableRel (auxDigraph G L v M).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (
    (x ∈ rightNeighbors G L v ∧ y ∈ M.leftVerts ∧ (x, y) ∈ M.pairs) ∨
      (y ∈ rightNeighbors G L v ∧ y ∈ M.rightVerts ∧ x ∈ M.leftVerts ∧
        (y, x) ∉ M.pairs ∧ G.Adj y x)))
end ExplicitAuxDigraph
@[simp, grind =] theorem auxDigraph_adj {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V}
    {v : V} {M : BipartiteMatching V} {x y : V} :
    (auxDigraph G L v M).Adj x y ↔
      (x ∈ rightNeighbors G L v ∧ y ∈ M.leftVerts ∧ (x, y) ∈ M.pairs) ∨
        (y ∈ rightNeighbors G L v ∧ y ∈ M.rightVerts ∧ x ∈ M.leftVerts ∧
          (y, x) ∉ M.pairs ∧ G.Adj y x) := by rfl
/-- The auxiliary digraph `auxDigraph G L v M` has at most `#M.rightVerts * #M.leftVerts` arcs. -/
theorem arcCount_auxDigraph_le (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V)
    (M : BipartiteMatching V) :
    (auxDigraph G L v M).arcCount ≤ #M.rightVerts * #M.leftVerts := by
  rw [Digraph.arcCount_eq_card_filter]
  let φ : V × V → V × V := fun p ↦ if p ∈ M.pairs then p else p.swap
  have hsub : Finset.univ.filter (fun q : V × V ↦ (auxDigraph G L v M).Adj q.1 q.2) ⊆
      (M.rightVerts ×ˢ M.leftVerts).image φ := by
    rintro ⟨x, y⟩ hxy; simp only [mem_filter, mem_univ, true_and, auxDigraph_adj] at hxy
    rw [mem_image]; rcases hxy with ⟨_, hyL, hpair⟩ | ⟨_, hyR, hxL, hnpair, _⟩
    · refine ⟨(x, y),
        mem_product.mpr ⟨BipartiteMatching.mem_rightVerts_iff.mpr ⟨y, hpair⟩, hyL⟩, ?_⟩
      simp [φ, hpair]
    · exact ⟨(y, x), mem_product.mpr ⟨hyR, hxL⟩, by simp [φ, hnpair]⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_product _ _).le)

section ImplicitAuxDigraph
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V} {M : BipartiteMatching V}

private lemma auxDigraph_adj_of_mem_rightVerts {A B : Finset V} {x y : V}
    (hM : IsValidMatching G A B M) (hx : x ∈ M.rightVerts) (hadj : (auxDigraph G L v M).Adj x y) :
    x ∈ rightNeighbors G L v ∧ y ∈ M.leftVerts ∧ (x, y) ∈ M.pairs :=
  (auxDigraph_adj.mp hadj).elim id fun h ↦
    (Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts hx h.2.2.1).elim
private lemma auxDigraph_adj_of_mem_leftVerts_right {A B : Finset V} {x y : V}
    (hM : IsValidMatching G A B M) (hy : y ∈ M.leftVerts) (hadj : (auxDigraph G L v M).Adj x y) :
    x ∈ rightNeighbors G L v ∧ (x, y) ∈ M.pairs :=
  (auxDigraph_adj.mp hadj).elim (fun h ↦ ⟨h.1, h.2.2⟩) fun h ↦
    (Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts h.2.1 hy).elim
private lemma auxDigraph_adj_of_mem_leftVerts_left {A B : Finset V} {x y : V}
    (hM : IsValidMatching G A B M) (hx : x ∈ M.leftVerts) (hadj : (auxDigraph G L v M).Adj x y) :
    y ∈ rightNeighbors G L v ∧ y ∈ M.rightVerts ∧ (y, x) ∉ M.pairs ∧ G.Adj y x :=
  (auxDigraph_adj.mp hadj).elim
    (fun h ↦ (Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts
      (BipartiteMatching.mem_rightVerts_iff.mpr ⟨y, h.2.2⟩) hx).elim)
    fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- When `M` is valid between `rightNeighbors G L v` and `twoStepLeft G L v`, `auxDigraph G L v M`
orients `bipartiteBetween G M.rightVerts M.leftVerts` with matched pairs directed from
`M.rightVerts` to `M.leftVerts` and non-matching edges directed conversely. -/
theorem claim_auxDigraph_orientation
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    (auxDigraph G L v M).IsOrientationOf
        (bipartiteBetween G (M.rightVerts : Set V) (M.leftVerts : Set V)) ∧
      ∀ r ∈ M.rightVerts, ∀ l ∈ M.leftVerts,
        ((r, l) ∈ M.pairs →
          (auxDigraph G L v M).Adj r l ∧ ¬ (auxDigraph G L v M).Adj l r) ∧
        (G.Adj r l ∧ (r, l) ∉ M.pairs →
          (auxDigraph G L v M).Adj l r ∧ ¬ (auxDigraph G L v M).Adj r l) := by
  have hdir : ∀ r ∈ M.rightVerts, ∀ l ∈ M.leftVerts,
      ((r, l) ∈ M.pairs → (auxDigraph G L v M).Adj r l ∧ ¬ (auxDigraph G L v M).Adj l r) ∧
      (G.Adj r l ∧ (r, l) ∉ M.pairs →
        (auxDigraph G L v M).Adj l r ∧ ¬ (auxDigraph G L v M).Adj r l) := by
    intro r hr l hl; have hrRN := hM.rightVerts_subset hr
    refine ⟨fun hrl ↦ ⟨Or.inl ⟨hrRN, hl, hrl⟩,
        fun hlr ↦ (auxDigraph_adj_of_mem_leftVerts_left hM hl hlr).2.2.1 hrl⟩,
      fun ⟨hadj, hnrl⟩ ↦ ⟨Or.inr ⟨hrRN, hr, hl, hnrl, hadj⟩,
        fun hrl ↦ hnrl (auxDigraph_adj_of_mem_rightVerts hM hr hrl).2.2⟩⟩
  refine ⟨Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mpr ⟨?_, ?_⟩, hdir⟩
  · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
    intro hxy hyx; rcases auxDigraph_adj.mp hxy with h | h
    · exact ((hdir x (BipartiteMatching.mem_rightVerts_iff.mpr ⟨y, h.2.2⟩) y h.2.1).1 h.2.2).2 hyx
    · exact ((hdir y h.2.1 x h.2.2.1).2 ⟨h.2.2.2.2, h.2.2.2.1⟩).2 hyx
  · ext x y
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      bipartiteBetween_adj, mem_coe]
    refine ⟨?_, ?_⟩
    · rintro (hxy | hyx) <;> rcases auxDigraph_adj.mp ‹_› with h | h
      · exact ⟨hM.adj h.2.2, Or.inl ⟨BipartiteMatching.mem_rightVerts_iff.mpr ⟨y, h.2.2⟩, h.2.1⟩⟩
      · exact ⟨h.2.2.2.2.symm, Or.inr ⟨h.2.2.1, h.2.1⟩⟩
      · exact ⟨(hM.adj h.2.2).symm,
          Or.inr ⟨h.2.1, BipartiteMatching.mem_rightVerts_iff.mpr ⟨x, h.2.2⟩⟩⟩
      · exact ⟨h.2.2.2.2, Or.inl ⟨h.2.1, h.2.2.1⟩⟩
    · rintro ⟨hadj, ⟨hxR, hyL⟩ | ⟨hxL, hyR⟩⟩
      · exact if hxy : (x, y) ∈ M.pairs then Or.inl ((hdir x hxR y hyL).1 hxy).1
          else Or.inr ((hdir x hxR y hyL).2 ⟨hadj, hxy⟩).1
      · exact if hyx : (y, x) ∈ M.pairs then Or.inr ((hdir y hyR x hxL).1 hyx).1
          else Or.inl ((hdir y hyR x hxL).2 ⟨hadj.symm, hyx⟩).1

/-- When `M` is a valid matching of size at most `p`, `auxDigraph G L v M` has at most `p ^ 2`
arcs. -/
theorem arcCount_auxDigraph_le_sq {p : ℕ}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) (hsz : M.size ≤ p) :
    (auxDigraph G L v M).arcCount ≤ p ^ 2 := by
  have h := arcCount_auxDigraph_le G L v M; rw [hM.card_rightVerts, hM.card_leftVerts] at h
  exact h.trans ((Nat.mul_le_mul hsz hsz).trans_eq (sq p).symm)
end ImplicitAuxDigraph
end AuxDigraph

/-! ### 2. Sink Set $T$, Source Set $S$, and Boundary Witness Maps -/

section BoundarySets
variable {V : Type*} [Fintype V] [DecidableEq V]
section ExplicitBoundaryDefs
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) (M : BipartiteMatching V)
/-- Unmatched right-side neighbors in `rightNeighbors G L v \ M.rightVerts` adjacent to `w`. -/
def sinkWitnesses (w : V) : Finset V := (rightNeighbors G L v \ M.rightVerts).filter (G.Adj · w)
theorem sinkWitnesses_def (w : V) :
    sinkWitnesses G L v M w = (rightNeighbors G L v \ M.rightVerts).filter (G.Adj · w) := by rfl
/-- Sink set of vertices `w ∈ M.leftVerts` with at least one unmatched right-side witness. -/
def sinkSet : Finset V := M.leftVerts.filter fun w ↦ (sinkWitnesses G L v M w).Nonempty
theorem sinkSet_def :
    sinkSet G L v M = M.leftVerts.filter fun w ↦ (sinkWitnesses G L v M w).Nonempty := by rfl
theorem sinkSet_subset_leftVerts : sinkSet G L v M ⊆ M.leftVerts := filter_subset _ _
/-- Unmatched two-step left witnesses in `leftNeighbors G L u` outside `M.leftVerts`,
`leftNeighbors G L v`, and `{v}`. -/
def sourceWitnesses (u : V) : Finset V :=
  leftNeighbors G L u \ (M.leftVerts ∪ leftNeighbors G L v ∪ {v})
theorem sourceWitnesses_def (u : V) : sourceWitnesses G L v M u =
    leftNeighbors G L u \ (M.leftVerts ∪ leftNeighbors G L v ∪ {v}) := by rfl
/-- Source set of vertices `u ∈ M.rightVerts` with an unmatched two-step left witness. -/
def sourceSet : Finset V := M.rightVerts.filter fun u ↦ (sourceWitnesses G L v M u).Nonempty
theorem sourceSet_def :
    sourceSet G L v M = M.rightVerts.filter fun u ↦ (sourceWitnesses G L v M u).Nonempty := by rfl
theorem sourceSet_subset_rightVerts : sourceSet G L v M ⊆ M.rightVerts := filter_subset _ _
end ExplicitBoundaryDefs
section ImplicitBoundaryiff
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V} {M : BipartiteMatching V}
@[simp, grind =] theorem mem_sinkWitnesses_iff {w u : V} : u ∈ sinkWitnesses G L v M w ↔
    u ∈ rightNeighbors G L v ∧ u ∉ M.rightVerts ∧ G.Adj u w := by simp [sinkWitnesses, and_assoc]
@[simp, grind =] theorem mem_sinkSet_iff {w : V} :
    w ∈ sinkSet G L v M ↔ w ∈ M.leftVerts ∧ (sinkWitnesses G L v M w).Nonempty := mem_filter
@[simp, grind =] theorem mem_sourceWitnesses_iff {u w : V} : w ∈ sourceWitnesses G L v M u ↔
    w ∈ leftNeighbors G L u ∧ w ∉ M.leftVerts ∧ w ∉ leftNeighbors G L v ∧ w ≠ v := by
  simp only [sourceWitnesses, mem_sdiff, mem_union, mem_singleton, not_or]
  exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, ⟨h2, h3⟩, h4⟩⟩
@[simp, grind =] theorem mem_sourceSet_iff {u : V} :
    u ∈ sourceSet G L v M ↔ u ∈ M.rightVerts ∧ (sourceWitnesses G L v M u).Nonempty := mem_filter
end ImplicitBoundaryiff
section ExplicitOutDefs
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) (M : BipartiteMatching V)
/-- Chosen unmatched right-side neighbor in `sinkWitnesses G L v M w` for `w ∈ sinkSet`. -/
noncomputable def outSink (w : V) (hw : w ∈ sinkSet G L v M) : V :=
  Classical.choose (mem_sinkSet_iff.mp hw).2
theorem outSink_def (w : V) (hw : w ∈ sinkSet G L v M) :
    outSink G L v M w hw = Classical.choose (mem_sinkSet_iff.mp hw).2 := by rfl
/-- Chosen unmatched left-side neighbor in `sourceWitnesses G L v M u` for `u ∈ sourceSet`. -/
noncomputable def outSource (u : V) (hu : u ∈ sourceSet G L v M) : V :=
  Classical.choose (mem_sourceSet_iff.mp hu).2
theorem outSource_def (u : V) (hu : u ∈ sourceSet G L v M) :
    outSource G L v M u hu = Classical.choose (mem_sourceSet_iff.mp hu).2 := by rfl
end ExplicitOutDefs
section OutSpecs
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V} {M : BipartiteMatching V}
theorem outSink_mem_sinkWitnesses {w : V} (hw : w ∈ sinkSet G L v M) :
    outSink G L v M w hw ∈ sinkWitnesses G L v M w :=
  Classical.choose_spec (mem_sinkSet_iff.mp hw).2
theorem outSink_mem_rightNeighbors {w : V} (hw : w ∈ sinkSet G L v M) :
    outSink G L v M w hw ∈ rightNeighbors G L v :=
  (mem_sinkWitnesses_iff.mp (outSink_mem_sinkWitnesses hw)).1
theorem outSink_notMem_rightVerts {w : V} (hw : w ∈ sinkSet G L v M) :
    outSink G L v M w hw ∉ M.rightVerts :=
  (mem_sinkWitnesses_iff.mp (outSink_mem_sinkWitnesses hw)).2.1
theorem adj_outSink {w : V} (hw : w ∈ sinkSet G L v M) : G.Adj (outSink G L v M w hw) w :=
  (mem_sinkWitnesses_iff.mp (outSink_mem_sinkWitnesses hw)).2.2
theorem outSource_mem_sourceWitnesses {u : V} (hu : u ∈ sourceSet G L v M) :
    outSource G L v M u hu ∈ sourceWitnesses G L v M u :=
  Classical.choose_spec (mem_sourceSet_iff.mp hu).2
theorem outSource_notMem_leftVerts {u : V} (hu : u ∈ sourceSet G L v M) :
    outSource G L v M u hu ∉ M.leftVerts :=
  (mem_sourceWitnesses_iff.mp (outSource_mem_sourceWitnesses hu)).2.1
theorem adj_outSource {u : V} (hu : u ∈ sourceSet G L v M) : G.Adj u (outSource G L v M u hu) :=
  (mem_leftNeighbors_iff.mp (mem_sourceWitnesses_iff.mp (outSource_mem_sourceWitnesses hu)).1).1
theorem outSource_mem_twoStepLeft {u : V} (hu : u ∈ sourceSet G L v M)
    (huR : u ∈ rightNeighbors G L v) : outSource G L v M u hu ∈ twoStepLeft G L v := by
  rcases mem_sourceWitnesses_iff.mp (outSource_mem_sourceWitnesses hu) with ⟨hwLu, _, hwNLv, hwne⟩
  rcases mem_leftNeighbors_iff.mp hwLu with ⟨hadj_uw, hwL⟩
  rcases mem_rightNeighbors_iff.mp huR with ⟨hadj_vu, huL⟩
  exact mem_twoStepLeft_iff.mpr
    ⟨hwL, fun hvw ↦ hwNLv (mem_leftNeighbors_iff.mpr ⟨hvw, hwL⟩), hwne, u, huL, hadj_vu, hadj_uw⟩
end OutSpecs
end BoundarySets

/-! ### 3. Path Augmentation and Work/Space Cost Accounting -/

section PathArcsAndRemoved
variable {V : Type*}
/-- Consecutive directed arcs `(x_i, x_{i+1})` traversed along a vertex list `P`. -/
def pathArcs (P : List V) : List (V × V) := P.zip P.tail
theorem pathArcs_def (P : List V) : pathArcs P = P.zip P.tail := by rfl
@[simp] theorem pathArcs_nil : pathArcs ([] : List V) = [] := by rfl
@[simp] theorem pathArcs_singleton (x : V) : pathArcs [x] = [] := by rfl
@[simp] theorem pathArcs_cons_cons (x y : V) (rest : List V) :
    pathArcs (x :: y :: rest) = (x, y) :: pathArcs (y :: rest) := by rfl
section DecidableRemoved
variable [DecidableEq V]
/-- Matched pairs in `M.pairs` traversed along `pathArcs P` and removed during augmentation. -/
def removedPairs (M : BipartiteMatching V) (P : List V) : Finset (V × V) :=
  (pathArcs P).toFinset ∩ M.pairs
theorem removedPairs_def (M : BipartiteMatching V) (P : List V) :
    removedPairs M P = (pathArcs P).toFinset ∩ M.pairs := by rfl
@[simp, grind =] theorem mem_removedPairs_iff {M : BipartiteMatching V} {P : List V}
    {p : V × V} : p ∈ removedPairs M P ↔ p ∈ pathArcs P ∧ p ∈ M.pairs := by simp [removedPairs]
end DecidableRemoved
end PathArcsAndRemoved

section AugmentationAndCost
variable {V : Type*} [Fintype V] [DecidableEq V]
section ExplicitAugmentingDefs
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) (M : BipartiteMatching V)
/-- Existence of a directed path in `auxDigraph G L v M` from `sourceSet` to `sinkSet`. -/
def existsAugmentingDirPath : Prop :=
  ∃ s ∈ sourceSet G L v M, ∃ t ∈ sinkSet G L v M,
    ∃ P : List V, (auxDigraph G L v M).IsDirectedPathFromTo P s t
theorem existsAugmentingDirPath_def : existsAugmentingDirPath G L v M =
    (∃ s ∈ sourceSet G L v M, ∃ t ∈ sinkSet G L v M,
      ∃ P : List V, (auxDigraph G L v M).IsDirectedPathFromTo P s t) := by rfl
/-- Oriented `(right, left)` pairs added when augmenting `M` along `P` from `s` to `t`. -/
noncomputable def addedPairs {s t : V} (hs : s ∈ sourceSet G L v M) (ht : t ∈ sinkSet G L v M)
    (P : List V) : Finset (V × V) :=
  insert (s, outSource G L v M s hs)
    (insert (outSink G L v M t ht, t) (((pathArcs P).toFinset \ M.pairs).image Prod.swap))
theorem addedPairs_def {s t : V} (hs : s ∈ sourceSet G L v M) (ht : t ∈ sinkSet G L v M)
    (P : List V) : addedPairs G L v M hs ht P = insert (s, outSource G L v M s hs)
      (insert (outSink G L v M t ht, t) (((pathArcs P).toFinset \ M.pairs).image Prod.swap)) := by
  rfl
/-- Matching obtained from `M` by removing `removedPairs M P` and adding `addedPairs`. -/
noncomputable def augmentAlongDirPath {s t : V} (hs : s ∈ sourceSet G L v M)
    (ht : t ∈ sinkSet G L v M) (P : List V) : BipartiteMatching V :=
  ⟨(M.pairs \ removedPairs M P) ∪ addedPairs G L v M hs ht P⟩
theorem augmentAlongDirPath_def {s t : V} (hs : s ∈ sourceSet G L v M) (ht : t ∈ sinkSet G L v M)
    (P : List V) : augmentAlongDirPath G L v M hs ht P =
      ⟨(M.pairs \ removedPairs M P) ∪ addedPairs G L v M hs ht P⟩ := by rfl
@[simp] theorem pairs_augmentAlongDirPath {s t : V} (hs : s ∈ sourceSet G L v M)
    (ht : t ∈ sinkSet G L v M) (P : List V) : (augmentAlongDirPath G L v M hs ht P).pairs =
      (M.pairs \ removedPairs M P) ∪ addedPairs G L v M hs ht P := by rfl
/-- Per-call work count of `augmenting` across boundary scans and directed-path search. -/
noncomputable def augmentingWork : ℕ :=
  #(rightNeighbors G L v) * #M.leftVerts + (∑ u ∈ M.rightVerts, #(leftNeighbors G L u)) +
    (#M.verts + (auxDigraph G L v M).arcCount)
theorem augmentingWork_def : augmentingWork G L v M =
    #(rightNeighbors G L v) * #M.leftVerts + (∑ u ∈ M.rightVerts, #(leftNeighbors G L u)) +
      (#M.verts + (auxDigraph G L v M).arcCount) := by rfl
/-- Per-call auxiliary space `#M.verts + (auxDigraph G L v M).arcCount` of `augmenting`. -/
noncomputable def augmentingAuxSpace : ℕ := #M.verts + (auxDigraph G L v M).arcCount
theorem augmentingAuxSpace_def :
    augmentingAuxSpace G L v M = #M.verts + (auxDigraph G L v M).arcCount := by rfl
end ExplicitAugmentingDefs
@[simp, grind =] theorem existsAugmentingDirPath_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : Finset V} {v : V} {M : BipartiteMatching V} : existsAugmentingDirPath G L v M ↔
      ∃ s ∈ sourceSet G L v M, ∃ t ∈ sinkSet G L v M,
        ∃ P : List V, (auxDigraph G L v M).IsDirectedPathFromTo P s t := by rfl
section ExplicitAugmentingFn
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (v : V) (M : BipartiteMatching V)
/-- Bipartite augmenting-path step returning `(true, M')` along a directed path from `sourceSet`
to `sinkSet` when one exists, and `(false, M)` otherwise. -/
noncomputable def augmenting : Bool × BipartiteMatching V :=
  @dite _ (existsAugmentingDirPath G L v M) (Classical.propDecidable _)
    (fun h ↦ let hex := existsAugmentingDirPath_iff.mp h
      (true, augmentAlongDirPath G L v M hex.choose_spec.1 hex.choose_spec.2.choose_spec.1
        hex.choose_spec.2.choose_spec.2.choose))
    (fun _ ↦ (false, M))
theorem augmenting_def : augmenting G L v M =
    @dite _ (existsAugmentingDirPath G L v M) (Classical.propDecidable _)
      (fun h ↦ let hex := existsAugmentingDirPath_iff.mp h
        (true, augmentAlongDirPath G L v M hex.choose_spec.1 hex.choose_spec.2.choose_spec.1
          hex.choose_spec.2.choose_spec.2.choose))
      (fun _ ↦ (false, M)) := by rfl
end ExplicitAugmentingFn
section ImplicitAugmentingAPI
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V} {M : BipartiteMatching V}
@[simp] theorem augmenting_fst_eq_true_iff :
    (augmenting G L v M).1 = true ↔ existsAugmentingDirPath G L v M := by
  by_cases hex : existsAugmentingDirPath G L v M
  · rw [augmenting_def, dite_eq_left_of_eq_true (eq_true hex)]; exact iff_of_true rfl hex
  · rw [augmenting_def, dite_eq_right_of_eq_false (eq_false hex)]
    exact iff_of_false Bool.false_ne_true hex
@[simp] theorem augmenting_fst_eq_false_iff :
    (augmenting G L v M).1 = false ↔ ¬ existsAugmentingDirPath G L v M := by
  by_cases hex : existsAugmentingDirPath G L v M
  · rw [augmenting_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact iff_of_false Bool.false_ne_true.symm (not_not.mpr hex)
  · rw [augmenting_def, dite_eq_right_of_eq_false (eq_false hex)]; exact iff_of_true rfl hex
theorem augmenting_snd_of_false (h : (augmenting G L v M).1 = false) :
    (augmenting G L v M).2 = M := by
  rw [augmenting_def, dite_eq_right_of_eq_false (eq_false (augmenting_fst_eq_false_iff.mp h))]
theorem exists_augmentAlongDirPath_of_true (h : (augmenting G L v M).1 = true) :
    ∃ (s : V) (hs : s ∈ sourceSet G L v M) (t : V) (ht : t ∈ sinkSet G L v M) (P : List V),
      (auxDigraph G L v M).IsDirectedPathFromTo P s t ∧
        (augmenting G L v M).2 = augmentAlongDirPath G L v M hs ht P := by
  have hex := augmenting_fst_eq_true_iff.mp h; let h' := existsAugmentingDirPath_iff.mp hex
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2.choose, h'.choose_spec.2.choose_spec.1,
    h'.choose_spec.2.choose_spec.2.choose, h'.choose_spec.2.choose_spec.2.choose_spec, ?_⟩
  rw [augmenting_def, dite_eq_left_of_eq_true (eq_true hex)]
/-- Per-call auxiliary space bound `augmentingAuxSpace G L v M ≤ 2 * p + p ^ 2`. -/
theorem augmentingAuxSpace_le {p : ℕ}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) (hsz : M.size ≤ p) :
    augmentingAuxSpace G L v M ≤ 2 * p + p ^ 2 := by
  rw [augmentingAuxSpace_def, hM.card_verts]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hsz) (arcCount_auxDigraph_le_sq hM hsz)
/-- Quadratic per-call auxiliary space bound `augmentingAuxSpace G L v M ≤ 3 * p ^ 2`. -/
theorem augmentingAuxSpace_le_three_mul_sq {p : ℕ}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) (hsz : M.size ≤ p) :
    augmentingAuxSpace G L v M ≤ 3 * p ^ 2 := by
  have h1 := augmentingAuxSpace_le hM hsz
  rcases Nat.eq_zero_or_pos p with rfl | hp <;> [omega; nlinarith]
/-- Per-call work bound `augmentingWork G L v M ≤ G.degree v * p + 4 * p ^ 2`. -/
theorem augmentingWork_le {p : ℕ}
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) (hsz : M.size ≤ p)
    (hdeg : ∀ u ∈ M.rightVerts, #(leftNeighbors G L u) ≤ p) :
    augmentingWork G L v M ≤ G.degree v * p + 4 * p ^ 2 := by
  rw [augmentingWork_def, ← augmentingAuxSpace_def]
  have hRN : #(rightNeighbors G L v) ≤ G.degree v := by
    have hsum := card_leftNeighbors_add_card_rightNeighbors G L v; omega
  have hloop1 : #(rightNeighbors G L v) * #M.leftVerts ≤ G.degree v * p := by
    rw [hM.card_leftVerts]; exact Nat.mul_le_mul hRN hsz
  have hloop2 : (∑ u ∈ M.rightVerts, #(leftNeighbors G L u)) ≤ p ^ 2 :=
    (sum_le_sum hdeg).trans (by
      rw [sum_const, smul_eq_mul, hM.card_rightVerts, sq]; exact Nat.mul_le_mul_right p hsz)
  have haux := augmentingAuxSpace_le_three_mul_sq hM hsz; omega
end ImplicitAugmentingAPI
end AugmentationAndCost

/-! ### 4. Correctness of `augmenting` and Non-Maximal Counterexample -/

section LemmaAugmenting
private lemma mem_of_mem_pathArcs {V : Type*} {P : List V} {p : V × V} (hp : p ∈ pathArcs P) :
    p.1 ∈ P ∧ p.2 ∈ P := by
  induction P with
  | nil => simp at hp
  | cons a rest ih =>
    cases rest with
    | nil => simp at hp
    | cons b tail =>
      exact (List.mem_cons.mp hp).elim
        (fun h ↦ h ▸ ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩)
        fun h ↦ ⟨List.mem_cons_of_mem a (ih h).1, List.mem_cons_of_mem a (ih h).2⟩

private lemma reflTransGen_iff_exists_isDirectedPathFromTo {V : Type*} (D : Digraph V)
    {s t : V} : Relation.ReflTransGen D.Adj s t ↔ ∃ P : List V, D.IsDirectedPathFromTo P s t := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl =>
      exact ⟨[s], Digraph.isDirectedPathFromTo_iff.mpr ⟨D.isDirectedPath_singleton s, rfl, rfl⟩⟩
    | @tail x y _ hadj ih =>
      rcases ih with ⟨P, hP⟩
      rcases Digraph.isDirectedPathFromTo_iff.mp hP with ⟨hdp, hhead, hlast⟩
      by_cases hy : y ∈ P
      · let i := P.idxOf y
        have hi : i < P.length := List.idxOf_lt_length_iff.mpr hy
        have hget : P[i]? = some y :=
          (List.getElem?_eq_getElem hi).trans (congrArg some (List.getElem_idxOf hi))
        exact ⟨P.take (i + 1), Digraph.isDirectedPathFromTo_iff.mpr
          ⟨hdp.take (Nat.succ_pos i), by simp [List.head?_take, hhead],
            by simp [List.getLast?_take, hget]⟩⟩
      · have hxy : x ≠ y := fun h ↦ hy (h ▸ List.mem_of_getLast? hlast)
        have hQ : D.IsDirectedPathFromTo [x, y] x y :=
          Digraph.isDirectedPathFromTo_iff.mpr ⟨Digraph.isDirectedPath_iff.mpr
            ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨by simp [hxy], List.nodup_singleton y⟩,
              List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton y⟩⟩, rfl, rfl⟩
        have hdisj : List.Disjoint P [x, y].tail := fun z hzP hzQ ↦ by
          rw [List.tail_cons, List.mem_singleton] at hzQ; exact hy (hzQ ▸ hzP)
        exact ⟨P ++ [x, y].tail, hP.append_tail hQ hdisj⟩
  · rintro ⟨P, hP⟩
    induction P generalizing s with
    | nil => simp [Digraph.isDirectedPathFromTo_iff] at hP
    | cons a rest ih =>
      rcases Digraph.isDirectedPathFromTo_iff.mp hP with ⟨hdp, hhead, hlast⟩
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst s; exact .refl
      | cons b tail =>
        rcases List.isChain_cons_cons.mp hdp.isChain with ⟨hab, hch'⟩
        exact .head hab (ih (Digraph.isDirectedPathFromTo_iff.mpr ⟨Digraph.isDirectedPath_iff.mpr
          ⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hdp.nodup).2, hch'⟩, rfl,
          by simpa using hlast⟩))

section FiniteAugmentingProofs
variable {V : Type*} [Fintype V] [DecidableEq V]
private def coreAugment (M : BipartiteMatching V) (P : List V) : BipartiteMatching V :=
  ⟨(M.pairs \ removedPairs M P) ∪ (((pathArcs P).toFinset \ M.pairs).image Prod.swap)⟩
section ImplicitFiniteProofs
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V} {v : V} {M : BipartiteMatching V}
private lemma coreAugment_spec
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    ∀ (n : ℕ) {P : List V} {r t : V}, P.length = n → r ∈ M.rightVerts → t ∈ M.leftVerts →
      (auxDigraph G L v M).IsDirectedPathFromTo P r t →
      IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) (coreAugment M P) ∧
        (coreAugment M P).rightVerts = M.rightVerts.erase r ∧
        (coreAugment M P).leftVerts = M.leftVerts.erase t ∧
        (coreAugment M P).size + 1 = M.size := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P r t hlen hr ht hP
    rcases Digraph.isDirectedPathFromTo_iff.mp hP with ⟨hdp, hhead, hlast⟩
    rcases Digraph.isDirectedPath_iff.mp hdp with ⟨_, hnd, hch⟩
    match P with
    | [] => simp at hhead
    | [a] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact (Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts hr
        ((hhead.symm.trans hlast) ▸ ht)).elim
    | [a, b] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst b
      have hrt := (auxDigraph_adj_of_mem_rightVerts hM hr (List.isChain_cons_cons.mp hch).1).2.2
      have hcore_eq : coreAugment M [r, t] = M.eraseLeft t := by
        ext p
        simp only [coreAugment, pathArcs_cons_cons, pathArcs_singleton, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, removedPairs_def, mem_union, mem_sdiff, mem_inter,
          mem_singleton, mem_image, Prod.exists, BipartiteMatching.mem_pairs_eraseLeft_iff]
        refine ⟨?_, fun ⟨hpM, hp2⟩ ↦ Or.inl ⟨hpM, fun ⟨hprt, _⟩ ↦ hp2 (congrArg Prod.snd hprt)⟩⟩
        rintro (⟨hpM, hnot⟩ | ⟨x, y, ⟨hxy, hnp⟩, rfl⟩)
        · exact ⟨hpM, fun hp2 ↦ hnot ⟨hM.eq_of_snd_eq hpM hrt hp2, hpM⟩⟩
        · exact (hnp (hxy ▸ hrt)).elim
      rw [hcore_eq]
      exact ⟨hM.eraseLeft t, hM.rightVerts_eraseLeft_of_mem hrt,
        BipartiteMatching.leftVerts_eraseLeft M t, hM.size_eraseLeft_add_one ht⟩
    | a :: b :: c :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      rcases List.nodup_cons.mp hnd with ⟨hr_notMem, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨hb_notMem, hnd2⟩
      rcases List.isChain_cons_cons.mp hch with ⟨hadj_rb, hch1⟩
      rcases List.isChain_cons_cons.mp hch1 with ⟨hadj_bc, hch2⟩
      have hrb_info := auxDigraph_adj_of_mem_rightVerts hM hr hadj_rb
      have hbL := hrb_info.2.1; have hrb := hrb_info.2.2
      have hbc_info := auxDigraph_adj_of_mem_leftVerts_left hM hbL hadj_bc
      have hcR := hbc_info.2.1
      have hbc_notMem : (b, c) ∉ M.pairs := fun hbc ↦
        Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts
          (BipartiteMatching.mem_rightVerts_iff.mpr ⟨c, hbc⟩) hbL
      let P' := c :: rest
      have hP' : (auxDigraph G L v M).IsDirectedPathFromTo P' c t :=
        Digraph.isDirectedPathFromTo_iff.mpr ⟨Digraph.isDirectedPath_iff.mpr
          ⟨List.cons_ne_nil _ _, hnd2, hch2⟩, rfl, by simpa [P'] using hlast⟩
      have hlen_lt : P'.length < n := by simp only [P', List.length_cons] at hlen ⊢; omega
      rcases ih P'.length hlen_lt rfl hcR ht hP' with ⟨hM', hR', hL', hsz'⟩
      have hr_notMem_P' : r ∉ P' := fun h ↦ hr_notMem (List.mem_cons_of_mem b h)
      have hrb_mem_M' : (r, b) ∈ (coreAugment M P').pairs := by
        simp only [coreAugment, mem_union, mem_sdiff, mem_removedPairs_iff, not_and]
        exact Or.inl ⟨hrb, fun hpa _ ↦ hr_notMem_P' (mem_of_mem_pathArcs hpa).1⟩
      have hrb_not_inner : (r, b) ∉ (((pathArcs P').toFinset \ M.pairs).image Prod.swap) := by
        rw [mem_image]; rintro ⟨q, hq, hqeq⟩
        have hq2 : q.2 = r := congrArg Prod.fst hqeq
        have hqpa := List.mem_toFinset.mp (mem_sdiff.mp hq).1
        exact hr_notMem_P' (hq2 ▸ (mem_of_mem_pathArcs hqpa).2)
      have hcore_step :
          coreAugment M (r :: b :: P') = ((coreAugment M P').eraseLeft b).insertPair c b := by
        ext p
        simp only [coreAugment, P', pathArcs_cons_cons, List.toFinset_cons, removedPairs_def,
          BipartiteMatching.pairs_insertPair, BipartiteMatching.mem_pairs_eraseLeft_iff,
          mem_insert, mem_union, mem_sdiff, mem_inter, mem_image, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro (⟨hpM, hnot⟩ | ⟨x, y, ⟨hxy | hxy | hxy, hnotM⟩, rfl⟩)
          · exact Or.inr ⟨Or.inl ⟨hpM, fun ⟨hp', _⟩ ↦ hnot ⟨Or.inr (Or.inr hp'), hpM⟩⟩,
              fun hp2 ↦ hnot ⟨Or.inl (hM.eq_of_snd_eq hpM hrb hp2), hpM⟩⟩
          · exact (hnotM (hxy ▸ hrb)).elim
          · cases hxy; exact Or.inl rfl
          · refine Or.inr ⟨Or.inr ⟨x, y, ⟨hxy, hnotM⟩, rfl⟩, fun hp2 ↦ hrb_not_inner ?_⟩
            have hin : (y, x) ∈ (((pathArcs P').toFinset \ M.pairs).image Prod.swap) :=
              mem_image.mpr ⟨(x, y), mem_sdiff.mpr ⟨hxy, hnotM⟩, rfl⟩
            exact hM'.eq_of_snd_eq (mem_union.mpr (Or.inr hin)) hrb_mem_M' hp2 ▸ hin
        · rintro (rfl | ⟨⟨hpM, hnot'⟩ | ⟨x, y, ⟨hxy, hnotM⟩, rfl⟩, hp2⟩)
          · exact Or.inr ⟨b, c, ⟨Or.inr (Or.inl rfl), hbc_notMem⟩, rfl⟩
          · refine Or.inl ⟨hpM, fun ⟨h1, _⟩ ↦ ?_⟩
            rcases h1 with rfl | rfl | hp'
            · exact hp2 rfl
            · exact hbc_notMem hpM
            · exact hnot' ⟨hp', hpM⟩
          · exact Or.inr ⟨x, y, ⟨Or.inr (Or.inr hxy), hnotM⟩, rfl⟩
      rw [hcore_step]
      let M'' := (coreAugment M P').eraseLeft b
      have hR'' : M''.rightVerts = (M.rightVerts.erase c).erase r := by
        rw [hM'.rightVerts_eraseLeft_of_mem hrb_mem_M', hR']
      have hL'' : M''.leftVerts = (M.leftVerts.erase t).erase b := by
        rw [BipartiteMatching.leftVerts_eraseLeft, hL']
      have hsz'' := hM'.size_eraseLeft_add_one (BipartiteMatching.mem_leftVerts_iff.mpr
        ⟨r, hrb_mem_M'⟩)
      have hc_notMem_R'' : c ∉ M''.rightVerts := by rw [hR'']; simp
      have hb_notMem_L'' : b ∉ M''.leftVerts := by rw [hL'']; simp
      have hvalid_next := (hM'.eraseLeft b).insertPair (disjoint_rightNeighbors_twoStepLeft G L v)
        hbc_info.1 (hM.snd_mem hrb) hbc_info.2.2.2 hc_notMem_R'' hb_notMem_L''
      have hrc_ne : c ≠ r := fun hcr ↦ hr_notMem_P' (hcr ▸ List.mem_cons_self)
      have hbt_ne : b ≠ t := fun hbt ↦ hb_notMem (hbt ▸ List.mem_of_getLast? hP'.getLast?_eq)
      have hR_next : (M''.insertPair c b).rightVerts = M.rightVerts.erase r := by
        rw [BipartiteMatching.rightVerts_insertPair, hR'', erase_right_comm,
          insert_erase (mem_erase.mpr ⟨hrc_ne, hcR⟩)]
      have hL_next : (M''.insertPair c b).leftVerts = M.leftVerts.erase t := by
        rw [BipartiteMatching.leftVerts_insertPair, hL'',
          insert_erase (mem_erase.mpr ⟨hbt_ne, hbL⟩)]
      have hcb_notMem_M'' : (c, b) ∉ M''.pairs := fun hcb' ↦
        hc_notMem_R'' (BipartiteMatching.mem_rightVerts_iff.mpr ⟨b, hcb'⟩)
      have hsz_ins := BipartiteMatching.size_insertPair_of_notMem hcb_notMem_M''
      exact ⟨hvalid_next, hR_next, hL_next, by dsimp only [M''] at hsz_ins hsz''; omega⟩
/-- Augmenting `M` along any directed path `P` in `auxDigraph G L v M` from `s ∈ sourceSet` to
`t ∈ sinkSet` yields a valid matching of size `M.size + 1` covering `M.verts`. -/
theorem augmentAlongDirPath_spec
    (hM : IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v) M)
    {s t : V} (hs : s ∈ sourceSet G L v M) (ht : t ∈ sinkSet G L v M) {P : List V}
    (hP : (auxDigraph G L v M).IsDirectedPathFromTo P s t) :
    IsValidMatching G (rightNeighbors G L v) (twoStepLeft G L v)
        (augmentAlongDirPath G L v M hs ht P) ∧
      (augmentAlongDirPath G L v M hs ht P).size = M.size + 1 ∧
      M.verts ⊆ (augmentAlongDirPath G L v M hs ht P).verts := by
  have hsR := sourceSet_subset_rightVerts G L v M hs
  have htL := sinkSet_subset_leftVerts G L v M ht
  rcases coreAugment_spec hM P.length rfl hsR htL hP with ⟨hM₀, hR₀, hL₀, hsz₀⟩
  let ut := outSink G L v M t ht; let ws := outSource G L v M s hs
  have hAB := disjoint_rightNeighbors_twoStepLeft G L v
  have hut_notR : ut ∉ M.rightVerts := outSink_notMem_rightVerts ht
  have hut_notR₀ : ut ∉ (coreAugment M P).rightVerts := by
    rw [hR₀]; exact fun h ↦ hut_notR (mem_of_mem_erase h)
  have ht_notL₀ : t ∉ (coreAugment M P).leftVerts := by rw [hL₀]; simp
  let M₁ := (coreAugment M P).insertPair ut t
  have hM₁ := hM₀.insertPair hAB (outSink_mem_rightNeighbors ht) (hM.leftVerts_subset htL)
    (adj_outSink ht) hut_notR₀ ht_notL₀
  have hutt_notMem : (ut, t) ∉ (coreAugment M P).pairs := fun h ↦
    hut_notR₀ (BipartiteMatching.mem_rightVerts_iff.mpr ⟨t, h⟩)
  have hsz₁ : M₁.size = M.size :=
    (BipartiteMatching.size_insertPair_of_notMem hutt_notMem).trans hsz₀
  have hs_RN := hM.rightVerts_subset hsR
  have hs_ne_ut : s ≠ ut := fun h ↦ hut_notR (h ▸ hsR)
  have hs_notR₁ : s ∉ M₁.rightVerts := by simp [M₁, hR₀, hs_ne_ut]
  have hws_notL₁ : ws ∉ M₁.leftVerts := by
    rw [BipartiteMatching.leftVerts_insertPair, hL₀, insert_erase htL]
    exact outSource_notMem_leftVerts hs
  let M₂ := M₁.insertPair s ws
  have hM₂ := hM₁.insertPair hAB hs_RN (outSource_mem_twoStepLeft hs hs_RN) (adj_outSource hs)
    hs_notR₁ hws_notL₁
  have hsws_notMem : (s, ws) ∉ M₁.pairs := fun h ↦
    hs_notR₁ (BipartiteMatching.mem_rightVerts_iff.mpr ⟨ws, h⟩)
  have hsz₂ : M₂.size = M.size + 1 :=
    (BipartiteMatching.size_insertPair_of_notMem hsws_notMem).trans (congrArg (· + 1) hsz₁)
  have heq : augmentAlongDirPath G L v M hs ht P = M₂ := by
    ext p
    simp only [ut, ws, M₂, M₁, coreAugment, augmentAlongDirPath_def, addedPairs_def,
      BipartiteMatching.pairs_insertPair, mem_union, mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr (Or.inl h1)))
        (fun h2 ↦ h2.elim Or.inl fun h3 ↦ h3.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)),
      fun h ↦ h.elim (Or.inr ∘ Or.inl) fun h1 ↦ h1.elim (Or.inr ∘ Or.inr ∘ Or.inl)
        fun h2 ↦ h2.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)⟩
  rw [heq]; refine ⟨hM₂, hsz₂, ?_⟩
  have hR₂ : M₂.rightVerts = insert ut M.rightVerts := by
    rw [BipartiteMatching.rightVerts_insertPair, BipartiteMatching.rightVerts_insertPair, hR₀,
      insert_comm, insert_erase hsR]
  have hL₂ : M₂.leftVerts = insert ws M.leftVerts := by simp [M₂, M₁, hL₀, insert_erase htL]
  intro x hx; rw [BipartiteMatching.mem_verts_iff] at hx ⊢; rw [hR₂, hL₂]
  exact hx.imp mem_insert_of_mem mem_insert_of_mem
private lemma isMaximumMatching_of_not_existsAugmentingDirPath
    (hmax : IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M)
    (hno : ¬ existsAugmentingDirPath G L v M) :
    IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M := by
  classical
  rcases isMaximalMatching_iff.mp hmax with ⟨hM, hmax_cov⟩
  let D := auxDigraph G L v M
  let Reach : V → Prop := fun x ↦ ∃ s ∈ sourceSet G L v M, Relation.ReflTransGen D.Adj s x
  let ZR : Finset V := M.rightVerts.filter fun r ↦ Reach r
  let ZL : Finset V := M.leftVerts.filter fun l ↦ Reach l
  have hpair_iff : ∀ {r l : V}, (r, l) ∈ M.pairs → (r ∈ ZR ↔ l ∈ ZL) := by
    intro r l hrl
    have hrR := BipartiteMatching.mem_rightVerts_iff.mpr ⟨l, hrl⟩
    have hlL := BipartiteMatching.mem_leftVerts_iff.mpr ⟨r, hrl⟩
    simp only [ZR, ZL, mem_filter, hrR, hlL, true_and]
    refine ⟨fun ⟨s, hs, hsr⟩ ↦ ⟨s, hs, hsr.tail (Or.inl ⟨hM.fst_mem hrl, hlL, hrl⟩)⟩, ?_⟩
    rintro ⟨s, hs, hsl⟩; cases hsl with
    | refl =>
      exact (Finset.disjoint_left.mp hM.disjoint_rightVerts_leftVerts
        (sourceSet_subset_rightVerts G L v M hs) hlL).elim
    | @tail x _ hsx hadj_xl =>
      have hxl := (auxDigraph_adj_of_mem_leftVerts_right hM hlL hadj_xl).2
      have hxr : x = r := congrArg Prod.fst (hM.eq_of_snd_eq hxl hrl rfl)
      exact ⟨s, hs, hxr ▸ hsx⟩
  have hcard_Z : #ZR = #ZL := by
    let P_reach := M.pairs.filter fun p ↦ Reach p.1
    have hZR_eq : ZR = P_reach.image Prod.fst := by
      ext r; simp only [ZR, P_reach, mem_filter, BipartiteMatching.mem_rightVerts_iff, mem_image,
        Prod.exists]
      exact ⟨fun ⟨⟨l, hrl⟩, hr⟩ ↦ ⟨r, l, ⟨hrl, hr⟩, rfl⟩,
        fun ⟨r', l, ⟨hrl, hr'⟩, heq⟩ ↦ heq ▸ ⟨⟨l, hrl⟩, hr'⟩⟩
    have hZL_eq : ZL = P_reach.image Prod.snd := by
      ext l; simp only [ZL, P_reach, mem_filter, BipartiteMatching.mem_leftVerts_iff, mem_image,
        Prod.exists]
      refine ⟨fun ⟨⟨r, hrl⟩, hl⟩ ↦ ⟨r, l, ⟨hrl, ?_⟩, rfl⟩,
        fun ⟨r, l', ⟨hrl', hr⟩, heq⟩ ↦ heq ▸ ⟨⟨r, hrl'⟩, ?_⟩⟩
      · exact (mem_filter.mp ((hpair_iff hrl).mpr
          (mem_filter.mpr ⟨BipartiteMatching.mem_leftVerts_iff.mpr ⟨r, hrl⟩, hl⟩))).2
      · exact (mem_filter.mp ((hpair_iff hrl').mp
          (mem_filter.mpr ⟨BipartiteMatching.mem_rightVerts_iff.mpr ⟨l', hrl'⟩, hr⟩))).2
    rw [hZR_eq, hZL_eq,
      card_image_of_injOn fun _ hp _ hq h ↦
        hM.eq_of_fst_eq (mem_filter.mp hp).1 (mem_filter.mp hq).1 h,
      card_image_of_injOn fun _ hp _ hq h ↦
        hM.eq_of_snd_eq (mem_filter.mp hp).1 (mem_filter.mp hq).1 h]
  let C : Finset V := ZR ∪ (M.leftVerts \ ZL)
  have hcard_C : #C = M.size := by
    rw [card_union_of_disjoint (hM.disjoint_rightVerts_leftVerts.mono (filter_subset _ _)
      sdiff_subset), hcard_Z, add_comm, card_sdiff_add_card_eq_card (filter_subset _ _),
      hM.card_leftVerts]
  have hcov : ∀ a ∈ rightNeighbors G L v, ∀ b ∈ twoStepLeft G L v, G.Adj a b →
      a ∈ ZR ∨ b ∈ M.leftVerts \ ZL := by
    intro a ha b hb hadj; by_contra hnot; push Not at hnot; rcases hnot with ⟨haZR, hb_notsdiff⟩
    by_cases hbL : b ∈ M.leftVerts
    · have hbZL : b ∈ ZL := by by_contra hbZL; exact hb_notsdiff (mem_sdiff.mpr ⟨hbL, hbZL⟩)
      rcases (mem_filter.mp hbZL).2 with ⟨s, hs, hsb⟩
      by_cases haR : a ∈ M.rightVerts
      · exact if hab_pair : (a, b) ∈ M.pairs then haZR ((hpair_iff hab_pair).mpr hbZL)
          else haZR (mem_filter.mpr
            ⟨haR, s, hs, hsb.tail (Or.inr ⟨ha, haR, hbL, hab_pair, hadj⟩)⟩)
      · rcases (reflTransGen_iff_exists_isDirectedPathFromTo D).mp hsb with ⟨P, hP⟩
        exact hno ⟨s, hs, b,
          mem_sinkSet_iff.mpr ⟨hbL, ⟨a, mem_sinkWitnesses_iff.mpr ⟨ha, haR, hadj⟩⟩⟩, P, hP⟩
    · have haR := (hmax_cov a ha b hb hadj).resolve_right hbL
      rcases mem_twoStepLeft_iff.mp hb with ⟨hb_in_L, hnadj_vb, hb_ne_v, _⟩
      have hb_wit := mem_sourceWitnesses_iff.mpr ⟨mem_leftNeighbors_iff.mpr ⟨hadj, hb_in_L⟩, hbL,
        fun h ↦ hnadj_vb (mem_leftNeighbors_iff.mp h).1, hb_ne_v⟩
      exact haZR (mem_filter.mpr ⟨haR, a, mem_sourceSet_iff.mpr ⟨haR, ⟨b, hb_wit⟩⟩, .refl⟩)
  refine isMaximumMatching_iff.mpr ⟨hM, fun M' hM' ↦ ?_⟩
  let f : V × V → V := fun p ↦ if p.1 ∈ ZR then p.1 else p.2
  have hf_sub : M'.pairs.image f ⊆ C := by
    intro x hx; rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    by_cases hp1 : p.1 ∈ ZR <;> simp only [f, hp1, ↓reduceIte]
    · exact mem_union_left _ hp1
    · exact mem_union_right _ ((hcov p.1 (hM'.fst_mem hp) p.2 (hM'.snd_mem hp)
        (hM'.adj hp)).resolve_left hp1)
  have hf_inj : Set.InjOn f (M'.pairs : Set (V × V)) := by
    intro p hp q hq heq; simp only [mem_coe] at hp hq
    by_cases hp1 : p.1 ∈ ZR <;> by_cases hq1 : q.1 ∈ ZR <;>
      simp only [f, hp1, hq1, ↓reduceIte] at heq
    · exact hM'.eq_of_fst_eq hp hq heq
    · exact (hM'.fst_ne_snd hp hq heq).elim
    · exact (hM'.fst_ne_snd hq hp heq.symm).elim
    · exact hM'.eq_of_snd_eq hp hq heq
  rw [BipartiteMatching.size_def, ← card_image_of_injOn hf_inj, ← hcard_C]
  exact card_le_card hf_sub
/-- Given a maximal matching `M` between `rightNeighbors G L v` and `twoStepLeft G L v`,
`augmenting G L v M` returns `(false, M)` if and only if `M` is maximum, and otherwise returns
`(true, M')` where `M'` is maximal of size `M.size + 1` covering `M.verts`. -/
theorem lemma_augmenting
    (hmax : IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    (((augmenting G L v M).1 = false ↔
        IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) ∧
      ((augmenting G L v M).1 = false → (augmenting G L v M).2 = M)) ∧
    (((augmenting G L v M).1 = true ↔
        ¬ IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) ∧
      ((augmenting G L v M).1 = true →
        IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) (augmenting G L v M).2 ∧
          (augmenting G L v M).2.size = M.size + 1 ∧
          M.verts ⊆ (augmenting G L v M).2.verts)) := by
  have hM := (isMaximalMatching_iff.mp hmax).1
  have htrue_spec : (augmenting G L v M).1 = true →
      IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) (augmenting G L v M).2 ∧
        (augmenting G L v M).2.size = M.size + 1 ∧
        M.verts ⊆ (augmenting G L v M).2.verts := by
    intro htrue
    rcases exists_augmentAlongDirPath_of_true htrue with ⟨s, hs, t, ht, P, hP, heq⟩
    rcases augmentAlongDirPath_spec hM hs ht hP with ⟨hvalid', hsz', hsub'⟩
    rw [heq]
    exact ⟨hmax.of_verts_subset hvalid' (disjoint_rightNeighbors_twoStepLeft G L v) hsub',
      hsz', hsub'⟩
  have hfalse_iff : (augmenting G L v M).1 = false ↔
      IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M := by
    refine ⟨fun hfalse ↦ isMaximumMatching_of_not_existsAugmentingDirPath hmax
      (augmenting_fst_eq_false_iff.mp hfalse), fun hMax ↦ ?_⟩
    by_contra hnot_false
    have htrue : (augmenting G L v M).1 = true := by
      cases h : (augmenting G L v M).1 <;> [exact (hnot_false h).elim; rfl]
    rcases htrue_spec htrue with ⟨hmax', hsz', _⟩
    have hle := (isMaximumMatching_iff.mp hMax).2 (augmenting G L v M).2
      (isMaximalMatching_iff.mp hmax').1; omega
  have htrue_iff : (augmenting G L v M).1 = true ↔
      ¬ IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M := by
    rw [← hfalse_iff]; cases (augmenting G L v M).1 <;> simp
  exact ⟨⟨hfalse_iff, augmenting_snd_of_false⟩, ⟨htrue_iff, htrue_spec⟩⟩
theorem augmenting_fst_eq_false_iff_isMaximumMatching
    (hmax : IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    (augmenting G L v M).1 = false ↔
      IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M :=
  (lemma_augmenting hmax).1.1
theorem augmenting_fst_eq_true_iff_not_isMaximumMatching
    (hmax : IsMaximalMatching G (rightNeighbors G L v) (twoStepLeft G L v) M) :
    (augmenting G L v M).1 = true ↔
      ¬ IsMaximumMatching G (rightNeighbors G L v) (twoStepLeft G L v) M :=
  (lemma_augmenting hmax).2.1
end ImplicitFiniteProofs
end FiniteAugmentingProofs
/-- Counterexample showing that `IsMaximalMatching` cannot be omitted from `lemma_augmenting`: on
`pathGraph 3` with `L = {0, 2}`, `v = 0`, and valid non-maximal matching `M = ∅`, `augmenting`
returns `false` although `∅` is not maximum between `rightNeighbors` and `twoStepLeft`. -/
theorem errata_augmenting_nonmaximal_false :
    (augmenting (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0 ∅).1 = false ∧
      ¬ IsMaximumMatching (pathGraph 3)
          (rightNeighbors (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0)
          (twoStepLeft (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0) ∅ := by
  refine ⟨by rw [augmenting_fst_eq_false_iff]; rintro ⟨s, hs, _⟩; simp [sourceSet] at hs, ?_⟩
  intro hMax
  have h1 : (1 : Fin 3) ∈ rightNeighbors (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0 :=
    mem_rightNeighbors_iff.mpr ⟨by decide, by decide⟩
  have h2 : (2 : Fin 3) ∈ twoStepLeft (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0 :=
    mem_twoStepLeft_iff.mpr ⟨by decide, by decide, by decide, 1, by decide, by decide, by decide⟩
  have hvalid₁ := (isValidMatching_empty (pathGraph 3)
    (rightNeighbors (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0)
    (twoStepLeft (pathGraph 3) ({0, 2} : Finset (Fin 3)) 0)).insertPair
    (disjoint_rightNeighbors_twoStepLeft _ _ _) h1 h2 (by decide) (by simp) (by simp)
  have hle := (isMaximumMatching_iff.mp hMax).2 _ hvalid₁
  rw [BipartiteMatching.size_insertPair_of_notMem (by simp), BipartiteMatching.size_empty] at hle
  omega
end LemmaAugmenting

end Papers.arxiv_2505_03419
