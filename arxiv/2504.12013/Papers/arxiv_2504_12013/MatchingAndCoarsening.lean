module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krause, Lars Gottesbüren, Nikolai
   Maas, "Deterministic Parallel High-Quality Hypergraph Partitioning", arXiv:2504.12013v2,
   https://arxiv.org/abs/2504.12013v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2504_12013.Rebalancing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# K-Way Matching-Based Flow Scheduling and Deterministic Coarsening

This module formalizes Section 4.2 (`\label{sec:flow-scheduling}`, `main.tex:634-644`) and
Section 5 (`Improving Deterministic Coarsening`, Algorithm 4 `algo:sync-local-moving`,
`main.tex:645-728`) of Krause–Gottesbüren–Maas, *Deterministic Parallel High-Quality Hypergraph
Partitioning* (`arXiv:2504.12013`).

## Main definitions

- `Papers.«arxiv-2504.12013».WeightedHypergraph.quotientGraph`: quotient graph
  `Q = (V_Q, E_Q)` on blocks `Fin k` (`main.tex:641`).
- `Papers.«arxiv-2504.12013».IsBlockPairMatching`, `matchingSubgraph`, `applyTwoWayPair`,
  `applyMatchingSeq`, `applyMatchingPar`: block-pair matchings in `Q`, connection to Mathlib's
  `SimpleGraph.Subgraph.IsMatching`, and sequential vs. simultaneous parallel 2-way refinement
  application (`main.tex:640-642`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.heavyEdgeRating`, `buggyHeavyEdgeRating`: the
  corrected heavy-edge rating function and the previous multi-pin overcounting implementation
  (`main.tex:662, 669-670`).
- `Papers.«arxiv-2504.12013».CoarsenOrderKey`, `coarsenSort`, `approveMaxPrefix`: Algorithm 4's
  deterministic `(weight asc, ID asc)` sorting and binary-search approval step
  (`main.tex:683-688`).
- `Papers.«arxiv-2504.12013».resolveSwaps`: swap-prevention pass breaking mutual target pairs
  `T[u] = v, T[v] = u` toward the heavier cluster (`main.tex:718-726`).
- `Papers.«arxiv-2504.12013».prefixDoublingSize`, `prefixDoublingCovered`: prefix-doubling
  subround schedule (`main.tex:705-717`).

## Main results

- `Papers.«arxiv-2504.12013».matching_blocks_pairwise_disjoint`,
  `applyMatchingSeq_eq_applyMatchingPar`, `applyMatchingSeq_perm_invariant`: parallel two-way
  refinements on a quotient-graph matching are conflict-free and order-independent
  (`main.tex:640-642`).
- `Papers.«arxiv-2504.12013».WeightedHypergraph.connectivityMetric_applyTwoWayPair` and
  `connectivityMetric_applyMatchingSeq`: exact additivity of global `(λ - 1)` improvement across
  all matched block pairs in terms of pin-restricted 2-way cuts.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.isBalanced_applyMatchingSeq`: simultaneous
  balance preservation across a matching step.
- `Papers.«arxiv-2504.12013».WeightedHypergraph.heavyEdgeRating_le_buggy`,
  `heavyEdgeRating_eq_buggy_of_card_le_one`, `heavyEdgeRating_lt_buggy_of_multi_pin`: exact
  relationship between corrected and buggy heavy-edge ratings (`main.tex:662, 669-670`).
- `Papers.«arxiv-2504.12013».approveMaxPrefix_weight_le` and
  `approveMaxPrefix_card_optimal`: Algorithm 4's approval step preserves the cluster weight
  constraint and achieves maximum cardinality over all weight-feasible subsets (`main.tex:685-701`).
- `Papers.«arxiv-2504.12013».resolveSwaps_swapFree`, `resolveSwaps_merges_swap`,
  `resolveSwaps_idempotent`: correctness and determinism of swap prevention (`main.tex:718-726`).
- `Papers.«arxiv-2504.12013».prefixDoubling_covers_log_rounds`: logarithmic round bound
  `201 + ⌈log₂(n + 1)⌉` for the prefix-doubling subround schedule (`main.tex:705-717`).
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset

/-! ### Section 4.2: Quotient Graph and Matching Schedule (`main.tex:634-644`) -/

section MatchingSchedule

variable {V E : Type*} {k : ℕ}

namespace WeightedHypergraph

/-- Quotient graph `Q = (V_Q, E_Q)` on the `k` blocks: two distinct blocks `i ≠ j` are adjacent
iff some hyperedge `e ∈ E(H)` has pins in both `V_i` and `V_j` (`main.tex:641`). -/
def quotientGraph (H : WeightedHypergraph V E) (π : V → Fin k) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ∃ e ∈ H.edges, 0 < H.pinCount π e i ∧ 0 < H.pinCount π e j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨e, he, hi, hj⟩ := h.2; ⟨e, he, hj, hi⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `H.quotientGraph π` matches `e ∩ V_i ≠ ∅ ∧ e ∩ V_j ≠ ∅` (`main.tex:641`). -/
theorem quotientGraph_adj_iff [DecidableEq V] (H : WeightedHypergraph V E) (π : V → Fin k)
    (i j : Fin k) :
    (H.quotientGraph π).Adj i j ↔
      i ≠ j ∧ ∃ e ∈ H.edges, (H.inc e ∩ H.block π i).Nonempty ∧
        (H.inc e ∩ H.block π j).Nonempty := by
  change (i ≠ j ∧ ∃ e ∈ H.edges, 0 < H.pinCount π e i ∧ 0 < H.pinCount π e j) ↔ _
  refine and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun he ↦ ?_
  rw [H.pinCount_eq_card_inter_block π he i, H.pinCount_eq_card_inter_block π he j,
    Finset.card_pos, Finset.card_pos]

end WeightedHypergraph

/-- Two block pairs `(i₁, j₁)` and `(i₂, j₂)` share no block index. -/
def PairDisjoint (p q : Fin k × Fin k) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Characterization of `PairDisjoint`. -/
theorem pairDisjoint_iff (p q : Fin k × Fin k) :
    PairDisjoint p q ↔ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- A list `M` of block pairs is a valid block-pair matching if each pair consists of distinct
blocks and distinct pairs in `M` share no block (`main.tex:640, 642`). -/
def IsBlockPairMatching (M : List (Fin k × Fin k)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧ M.Pairwise PairDisjoint

/-- Characterization of `IsBlockPairMatching`. -/
theorem isBlockPairMatching_iff (M : List (Fin k × Fin k)) :
    IsBlockPairMatching M ↔ (∀ p ∈ M, p.1 ≠ p.2) ∧ M.Pairwise PairDisjoint :=
  Iff.rfl

/-- Subgraph of a quotient graph `Q` induced by a list `M` of edges of `Q`. -/
def matchingSubgraph (Q : SimpleGraph (Fin k)) (M : List (Fin k × Fin k))
    (hQ : ∀ p ∈ M, Q.Adj p.1 p.2) : Q.Subgraph where
  verts := {i | ∃ p ∈ M, i = p.1 ∨ i = p.2}
  Adj i j := (i, j) ∈ M ∨ (j, i) ∈ M
  adj_sub h := by
    rcases h with h | h
    · exact hQ _ h
    · exact (hQ _ h).symm
  edge_vert h := by
    rcases h with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

private theorem pair_eq_of_mem_pairwise_disjoint {L : List (Fin k × Fin k)}
    (hpw : L.Pairwise PairDisjoint) {a b : Fin k × Fin k} (ha : a ∈ L) (hb : b ∈ L)
    (hshare : a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c rest ih =>
    have hpw' := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso
      have hd := hpw'.1 b hb'
      rcases hshare with h | h | h | h
      · exact hd.1 h
      · exact hd.2.1 h
      · exact hd.2.2.1 h
      · exact hd.2.2.2 h
    · exfalso
      have hd := hpw'.1 a ha'
      rcases hshare with h | h | h | h
      · exact hd.1 h.symm
      · exact hd.2.2.1 h.symm
      · exact hd.2.1 h.symm
      · exact hd.2.2.2 h.symm
    · exact ih hpw'.2 ha' hb'

private theorem pair_eq_of_mem_pairwise_disjoint_block {L : List (Fin k × Fin k)}
    (hpw : L.Pairwise PairDisjoint) {x : Fin k} {a b : Fin k × Fin k} (ha : a ∈ L) (hb : b ∈ L)
    (hax : x = a.1 ∨ x = a.2) (hbx : x = b.1 ∨ x = b.2) : a = b := by
  refine pair_eq_of_mem_pairwise_disjoint hpw ha hb ?_
  rcases hax with h1 | h2 <;> rcases hbx with h3 | h4
  · exact Or.inl (h1.symm.trans h3)
  · exact Or.inr (Or.inl (h1.symm.trans h4))
  · exact Or.inr (Or.inr (Or.inl (h2.symm.trans h3)))
  · exact Or.inr (Or.inr (Or.inr (h2.symm.trans h4)))

/-- Every `IsBlockPairMatching` whose pairs are edges of `Q` forms a Mathlib
`SimpleGraph.Subgraph.IsMatching` in `Q` (`main.tex:642`). -/
theorem isMatching_matchingSubgraph {Q : SimpleGraph (Fin k)} {M : List (Fin k × Fin k)}
    (hM : IsBlockPairMatching M) (hQ : ∀ p ∈ M, Q.Adj p.1 p.2) :
    (matchingSubgraph Q M hQ).IsMatching := by
  rintro i ⟨p, hp, rfl | rfl⟩
  · refine ⟨p.2, Or.inl hp, fun j hadj ↦ ?_⟩
    rcases hadj with h1 | h2
    · exact congrArg Prod.snd
        (pair_eq_of_mem_pairwise_disjoint hM.2 h1 hp (Or.inl rfl))
    · have heq := pair_eq_of_mem_pairwise_disjoint hM.2 h2 hp (Or.inr (Or.inr (Or.inl rfl)))
      exact absurd (congrArg Prod.snd heq) (hM.1 p hp)
  · refine ⟨p.1, Or.inr hp, fun j hadj ↦ ?_⟩
    rcases hadj with h1 | h2
    · have heq := pair_eq_of_mem_pairwise_disjoint hM.2 h1 hp (Or.inr (Or.inl rfl))
      exact absurd (congrArg Prod.fst heq).symm (hM.1 p hp)
    · exact congrArg Prod.fst
        (pair_eq_of_mem_pairwise_disjoint hM.2 h2 hp (Or.inr (Or.inr (Or.inr rfl))))

/-- Distinct pairs in a block-pair matching act on pairwise disjoint vertex unions
`V_{i₁} ∪ V_{j₁}` and `V_{i₂} ∪ V_{j₂}` (`main.tex:640, 642`). -/
theorem matching_blocks_pairwise_disjoint [DecidableEq V] (H : WeightedHypergraph V E)
    (π : V → Fin k) {p q : Fin k × Fin k} (hdisj : PairDisjoint p q) :
    Disjoint (H.block π p.1 ∪ H.block π p.2) (H.block π q.1 ∪ H.block π q.2) := by
  rw [Finset.disjoint_left]
  intro v hvp hvq
  rcases Finset.mem_union.mp hvp with h1 | h2 <;> rcases Finset.mem_union.mp hvq with h3 | h4
  · exact hdisj.1 (((H.mem_block_iff.mp h1).2).symm.trans (H.mem_block_iff.mp h3).2)
  · exact hdisj.2.1 (((H.mem_block_iff.mp h1).2).symm.trans (H.mem_block_iff.mp h4).2)
  · exact hdisj.2.2.1 (((H.mem_block_iff.mp h2).2).symm.trans (H.mem_block_iff.mp h3).2)
  · exact hdisj.2.2.2 (((H.mem_block_iff.mp h2).2).symm.trans (H.mem_block_iff.mp h4).2)

/-- Apply a two-way refinement `side : V → Bool` on block pair `(i, j)`: reassigns every vertex
currently in block `i` or `j` to `i` (if `side v = true`) or `j` (if `side v = false`), leaving
all other blocks untouched (`main.tex:536, 640`). -/
def applyTwoWayPair (π : V → Fin k) (i j : Fin k) (side : V → Bool) (v : V) : Fin k :=
  if π v = i ∨ π v = j then (if side v then i else j) else π v

/-- Evaluating `applyTwoWayPair` on a vertex inside block `i` or `j`. -/
theorem applyTwoWayPair_of_mem (π : V → Fin k) (i j : Fin k) (side : V → Bool) {v : V}
    (hv : π v = i ∨ π v = j) :
    applyTwoWayPair π i j side v = if side v then i else j := by
  simp [applyTwoWayPair, hv]

/-- Evaluating `applyTwoWayPair` on a vertex outside blocks `i` and `j`. -/
theorem applyTwoWayPair_of_not_mem (π : V → Fin k) (i j : Fin k) (side : V → Bool) {v : V}
    (hv : π v ≠ i ∧ π v ≠ j) :
    applyTwoWayPair π i j side v = π v := by
  simp [applyTwoWayPair, hv]

/-- Apply a matching `M` of two-way refinements sequentially in list order. -/
def applyMatchingSeq (π : V → Fin k) (sides : Fin k × Fin k → V → Bool) :
    List (Fin k × Fin k) → (V → Fin k)
  | [] => π
  | p :: rest => applyMatchingSeq (applyTwoWayPair π p.1 p.2 (sides p)) sides rest

/-- Empty matching leaves the partition unchanged. -/
@[simp]
theorem applyMatchingSeq_nil (π : V → Fin k) (sides : Fin k × Fin k → V → Bool) :
    applyMatchingSeq π sides [] = π := by rfl

/-- Step equation for `applyMatchingSeq` on a cons matching list. -/
@[simp]
theorem applyMatchingSeq_cons (π : V → Fin k) (sides : Fin k × Fin k → V → Bool)
    (p : Fin k × Fin k) (rest : List (Fin k × Fin k)) :
    applyMatchingSeq π sides (p :: rest) =
      applyMatchingSeq (applyTwoWayPair π p.1 p.2 (sides p)) sides rest := by rfl

/-- Apply a matching `M` of two-way refinements simultaneously in parallel (`main.tex:642`). -/
def applyMatchingPar (π : V → Fin k) (sides : Fin k × Fin k → V → Bool)
    (M : List (Fin k × Fin k)) (v : V) : Fin k :=
  match M.find? fun p ↦ decide (π v = p.1 ∨ π v = p.2) with
  | none => π v
  | some p => if sides p v then p.1 else p.2

/-- **Conflict-freedom of parallel matching execution** (`main.tex:640-642`): for any block-pair
matching `M`, sequential execution in `M` produces the exact same `k`-way partition as
simultaneous parallel execution `applyMatchingPar`. -/
theorem applyMatchingSeq_eq_applyMatchingPar (π : V → Fin k) (sides : Fin k × Fin k → V → Bool)
    {M : List (Fin k × Fin k)} (hM : IsBlockPairMatching M) :
    applyMatchingSeq π sides M = applyMatchingPar π sides M := by
  induction M generalizing π with
  | nil =>
    funext v
    rfl
  | cons p rest ih =>
    have hpw := List.pairwise_cons.mp hM.2
    have hrest : IsBlockPairMatching rest :=
      ⟨fun q hq ↦ hM.1 q (List.mem_cons_of_mem p hq), hpw.2⟩
    rw [applyMatchingSeq, ih _ hrest]
    funext v
    unfold applyMatchingPar
    rw [List.find?_cons]
    by_cases hvp : π v = p.1 ∨ π v = p.2
    · simp only [hvp, decide_true]
      have hnone : rest.find? (fun q ↦ decide (applyTwoWayPair π p.1 p.2 (sides p) v = q.1 ∨
          applyTwoWayPair π p.1 p.2 (sides p) v = q.2)) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [decide_eq_true_eq, not_or]
        have hd := hpw.1 q hq
        unfold applyTwoWayPair
        simp only [hvp, ↓reduceIte]
        split_ifs
        · exact ⟨hd.1, hd.2.1⟩
        · exact ⟨hd.2.2.1, hd.2.2.2⟩
      rw [hnone]
      unfold applyTwoWayPair
      simp [hvp]
    · simp only [hvp, decide_false]
      have hsame : applyTwoWayPair π p.1 p.2 (sides p) v = π v := by
        unfold applyTwoWayPair
        simp [hvp]
      simp [hsame]

/-- **Order-independence (determinism) of parallel matching refinements** (`main.tex:640-642`):
any two permutations `M₁, M₂` of a block-pair matching yield the exact same refined partition. -/
theorem applyMatchingSeq_perm_invariant (π : V → Fin k) (sides : Fin k × Fin k → V → Bool)
    {M₁ M₂ : List (Fin k × Fin k)} (hM₁ : IsBlockPairMatching M₁) (hM₂ : IsBlockPairMatching M₂)
    (hperm : List.Perm M₁ M₂) :
    applyMatchingSeq π sides M₁ = applyMatchingSeq π sides M₂ := by
  rw [applyMatchingSeq_eq_applyMatchingPar π sides hM₁,
    applyMatchingSeq_eq_applyMatchingPar π sides hM₂]
  funext v
  unfold applyMatchingPar
  cases hf₁ : M₁.find? fun p ↦ decide (π v = p.1 ∨ π v = p.2) with
  | none =>
    have hf₂ : M₂.find? (fun p ↦ decide (π v = p.1 ∨ π v = p.2)) = none := by
      rw [List.find?_eq_none] at hf₁ ⊢
      intro q hq
      exact hf₁ q (hperm.symm.subset hq)
    rw [hf₂]
  | some p =>
    have hp_mem₁ : p ∈ M₁ := List.mem_of_find?_eq_some hf₁
    have hp_pred : π v = p.1 ∨ π v = p.2 := by
      simpa using List.find?_some hf₁
    have hp_mem₂ : p ∈ M₂ := hperm.subset hp_mem₁
    cases hf₂ : M₂.find? fun q ↦ decide (π v = q.1 ∨ π v = q.2) with
    | none =>
      exfalso
      have := (List.find?_eq_none.mp hf₂) p hp_mem₂
      simp [hp_pred] at this
    | some q =>
      have hq_mem₂ : q ∈ M₂ := List.mem_of_find?_eq_some hf₂
      have hq_pred : π v = q.1 ∨ π v = q.2 := by
        simpa using List.find?_some hf₂
      have hpq : p = q :=
        pair_eq_of_mem_pairwise_disjoint_block hM₂.2 hp_mem₂ hq_mem₂ hp_pred hq_pred
      subst hpq
      rfl

namespace WeightedHypergraph

/-- Local two-way cut improvement achieved by applying `side : V → Bool` to block pair `(i, j)`
on the pin-restricted subhypergraph `H[V_i ∪ V_j]` (`main.tex:536, 642`). -/
def twoWayCutImprovement [DecidableEq V] (H : WeightedHypergraph V E) (π : V → Fin k)
    (i j : Fin k) (side : V → Bool) : ℤ :=
  let U := H.block π i ∪ H.block π j
  let Hsub := H.pinRestrict U
  (Hsub.hypergraphCut (H.block π i) : ℤ) -
    (Hsub.hypergraphCut (U.filter fun v ↦ side v = true) : ℤ)

/-- **Exact two-way connectivity-metric identity** (`main.tex:536, 642`): applying a two-way
refinement `side` to distinct blocks `i ≠ j` changes the global `k`-way connectivity metric
`(λ - 1)(π)` by the exact two-way cut improvement on the pin-restricted subhypergraph
`H[V_i ∪ V_j]`. -/
theorem connectivityMetric_applyTwoWayPair [DecidableEq V] (H : WeightedHypergraph V E)
    (π : V → Fin k) {i j : Fin k} (hij : i ≠ j) (side : V → Bool) :
    (H.connectivityMetric π : ℤ) -
        (H.connectivityMetric (applyTwoWayPair π i j side) : ℤ) =
      H.twoWayCutImprovement π i j side := by
  let π' := applyTwoWayPair π i j side
  let U := H.block π i ∪ H.block π j
  let Hsub := H.pinRestrict U
  let π₂_old : V → Fin 2 := fun v ↦ if π v = i then 0 else 1
  let π₂_new : V → Fin 2 := fun v ↦ if side v then 0 else 1
  have hsub_old : Hsub.block π₂_old 0 = H.block π i := by
    ext v
    simp only [Hsub, U, π₂_old, mem_block_iff, pinRestrict_verts, Finset.mem_inter,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨hv, _⟩, hite⟩
      split_ifs at hite with hvi
      · exact ⟨hv, hvi⟩
      · exact absurd hite (by decide)
    · rintro ⟨hv, hvi⟩
      exact ⟨⟨hv, Or.inl ⟨hv, hvi⟩⟩, by simp [hvi]⟩
  have hsub_new : Hsub.block π₂_new 0 = U.filter fun v ↦ side v = true := by
    ext v
    simp only [Hsub, U, π₂_new, mem_block_iff, pinRestrict_verts, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, hu⟩, hite⟩
      split_ifs at hite with hs
      · exact ⟨hu, hs⟩
      · exact absurd hite (by decide)
    · rintro ⟨hu, hs⟩
      have hv : v ∈ H.verts := by
        rcases hu with h | h <;> exact h.1
      exact ⟨⟨hv, hu⟩, by simp [hs]⟩
  change (H.connectivityMetric π : ℤ) - (H.connectivityMetric π' : ℤ) =
    (Hsub.hypergraphCut (H.block π i) : ℤ) -
      (Hsub.hypergraphCut (U.filter fun v ↦ side v = true) : ℤ)
  have hsub_edges : Hsub.edges = H.edges := H.pinRestrict_edges U
  have hsub_ew : Hsub.edgeWeight = H.edgeWeight := H.pinRestrict_edgeWeight U
  rw [← hsub_old, ← hsub_new, ← Hsub.connectivityMetric_two_eq_hypergraphCut π₂_old,
    ← Hsub.connectivityMetric_two_eq_hypergraphCut π₂_new,
    H.connectivityMetric_eq_sum π, H.connectivityMetric_eq_sum π',
    Hsub.connectivityMetric_eq_sum π₂_old, Hsub.connectivityMetric_eq_sum π₂_new,
    hsub_edges, hsub_ew]
  simp only [Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hout : (H.connectivitySet π' e \ {i, j}) = (H.connectivitySet π e \ {i, j}) := by
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
      mem_connectivitySet_iff, pinCount_pos_iff]
    refine and_congr_left fun hb ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    unfold π' applyTwoWayPair
    by_cases hvp : π v = i ∨ π v = j
    · simp only [hvp, ↓reduceIte]
      split_ifs <;> constructor <;> intro h
      · exact absurd h.symm hb.1
      · rcases hvp with h1 | h2
        · exact absurd (h.symm.trans h1) hb.1
        · exact absurd (h.symm.trans h2) hb.2
      · exact absurd h.symm hb.2
      · rcases hvp with h1 | h2
        · exact absurd (h.symm.trans h1) hb.1
        · exact absurd (h.symm.trans h2) hb.2
    · simp [hvp]
  have hin_old : #(H.connectivitySet π e ∩ {i, j}) = Hsub.connectivity π₂_old e := by
    have hcard_eq : #(H.connectivitySet π e ∩ {i, j}) = #(Hsub.connectivitySet π₂_old e) := by
      refine Finset.card_bij (fun b _ ↦ if b = i then (0 : Fin 2) else 1) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_inter, mem_connectivitySet_iff, pinCount_pos_iff] at hb
        obtain ⟨⟨v, hve, hvb⟩, hbij⟩ := hb
        have hvU : v ∈ U := by
          rcases Finset.mem_insert.mp hbij with rfl | hbj
          · exact Finset.mem_union_left _ (H.mem_block_iff.mpr ⟨H.inc_subset_verts he hve, hvb⟩)
          · rw [Finset.mem_singleton.mp hbj] at hvb
            exact Finset.mem_union_right _ (H.mem_block_iff.mpr ⟨H.inc_subset_verts he hve, hvb⟩)
        rw [Hsub.mem_connectivitySet_iff, Hsub.pinCount_pos_iff]
        refine ⟨v, (H.pinRestrict_inc U e).symm ▸ Finset.mem_inter.mpr ⟨hve, hvU⟩, ?_⟩
        simp [π₂_old, hvb]
      · intro a ha b hb heq
        have ha' := (Finset.mem_inter.mp ha).2
        have hb' := (Finset.mem_inter.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · simp [hij.symm] at heq
        · simp [hij.symm] at heq
        · rfl
      · intro c hc
        rw [Hsub.mem_connectivitySet_iff, Hsub.pinCount_pos_iff] at hc
        obtain ⟨v, hv, hvc⟩ := hc
        rw [pinRestrict_inc, Finset.mem_inter] at hv
        have hvp : π v = i ∨ π v = j := by
          rcases Finset.mem_union.mp hv.2 with h | h
          · exact Or.inl (H.mem_block_iff.mp h).2
          · exact Or.inr (H.mem_block_iff.mp h).2
        refine ⟨π v, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (H.mem_connectivitySet_iff).mpr ((H.pinCount_pos_iff π e (π v)).mpr ⟨v, hv.1, rfl⟩)
        · rcases hvp with h | h <;> simp [h]
        · exact hvc
    rw [Hsub.connectivity_eq_card]
    exact hcard_eq
  have hin_new : #(H.connectivitySet π' e ∩ {i, j}) = Hsub.connectivity π₂_new e := by
    have hcard_eq : #(H.connectivitySet π' e ∩ {i, j}) = #(Hsub.connectivitySet π₂_new e) := by
      refine Finset.card_bij (fun b _ ↦ if b = i then (0 : Fin 2) else 1) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_inter, mem_connectivitySet_iff, pinCount_pos_iff] at hb
        obtain ⟨⟨v, hve, hvb⟩, hbij⟩ := hb
        have hvp : π v = i ∨ π v = j := by
          by_contra hnot
          have hsame : π' v = π v := by unfold π' applyTwoWayPair; simp [hnot]
          rw [hsame] at hvb
          rcases Finset.mem_insert.mp hbij with rfl | hbj
          · exact hnot (Or.inl hvb)
          · exact hnot (Or.inr (Finset.mem_singleton.mp hbj ▸ hvb))
        have hvU : v ∈ U := by
          rcases hvp with h1 | h2
          · exact Finset.mem_union_left _ (H.mem_block_iff.mpr ⟨H.inc_subset_verts he hve, h1⟩)
          · exact Finset.mem_union_right _ (H.mem_block_iff.mpr ⟨H.inc_subset_verts he hve, h2⟩)
        rw [Hsub.mem_connectivitySet_iff, Hsub.pinCount_pos_iff]
        refine ⟨v, (H.pinRestrict_inc U e).symm ▸ Finset.mem_inter.mpr ⟨hve, hvU⟩, ?_⟩
        have hv' : π' v = if side v then i else j := by
          unfold π' applyTwoWayPair; simp [hvp]
        rw [hv'] at hvb
        dsimp only [π₂_new]
        cases hs : side v <;> simp [hs] at hvb ⊢ <;> simp [← hvb, hij.symm]
      · intro a ha b hb heq
        have ha' := (Finset.mem_inter.mp ha).2
        have hb' := (Finset.mem_inter.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · rfl
        · simp [hij.symm] at heq
        · simp [hij.symm] at heq
        · rfl
      · intro c hc
        rw [Hsub.mem_connectivitySet_iff, Hsub.pinCount_pos_iff] at hc
        obtain ⟨v, hv, hvc⟩ := hc
        rw [pinRestrict_inc, Finset.mem_inter] at hv
        have hvp : π v = i ∨ π v = j := by
          rcases Finset.mem_union.mp hv.2 with h | h
          · exact Or.inl (H.mem_block_iff.mp h).2
          · exact Or.inr (H.mem_block_iff.mp h).2
        have hv' : π' v = if side v then i else j := by
          unfold π' applyTwoWayPair; simp [hvp]
        refine ⟨π' v, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (H.mem_connectivitySet_iff).mpr
            ((H.pinCount_pos_iff π' e (π' v)).mpr ⟨v, hv.1, rfl⟩)
        · rw [hv']; split_ifs <;> simp
        · rw [hv']; dsimp only [π₂_new] at hvc
          cases hs : side v
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, hij.symm] at hvc ⊢
            exact hvc
          · simp only [hs, ↓reduceIte] at hvc ⊢
            exact hvc
    rw [Hsub.connectivity_eq_card]
    exact hcard_eq
  have hsplit_old : H.connectivity π e =
      #(H.connectivitySet π e \ {i, j}) + Hsub.connectivity π₂_old e := by
    rw [← hin_old, H.connectivity_eq_card]
    exact (Finset.card_sdiff_add_card_inter _ _).symm
  have hsplit_new : H.connectivity π' e =
      #(H.connectivitySet π e \ {i, j}) + Hsub.connectivity π₂_new e := by
    rw [← hout, ← hin_new, H.connectivity_eq_card]
    exact (Finset.card_sdiff_add_card_inter _ _).symm
  by_cases hne : (Hsub.inc e).Nonempty
  · have hpos_old : 0 < Hsub.connectivity π₂_old e := Hsub.connectivity_pos_of_nonempty hne
    have hpos_new : 0 < Hsub.connectivity π₂_new e := Hsub.connectivity_pos_of_nonempty hne
    have hpos_g_old : 0 < H.connectivity π e := by omega
    have hpos_g_new : 0 < H.connectivity π' e := by omega
    push_cast [Nat.cast_sub hpos_old, Nat.cast_sub hpos_new, Nat.cast_sub hpos_g_old,
      Nat.cast_sub hpos_g_new]
    have hdiff : (H.connectivity π e : ℤ) - (H.connectivity π' e : ℤ) =
        (Hsub.connectivity π₂_old e : ℤ) - (Hsub.connectivity π₂_new e : ℤ) := by omega
    linarith [congrArg (· * (H.edgeWeight e : ℤ)) hdiff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hc0_old : Hsub.connectivity π₂_old e = 0 := Hsub.connectivity_eq_zero_of_inc_eq_empty hne
    have hc0_new : Hsub.connectivity π₂_new e = 0 := Hsub.connectivity_eq_zero_of_inc_eq_empty hne
    rw [hc0_old] at hsplit_old
    rw [hc0_new] at hsplit_new
    rw [hsplit_old, hsplit_new, hc0_old, hc0_new]
    simp

/-- **Exact additivity of global `(λ - 1)` improvement across a matching schedule**
(`main.tex:640-642`): refining all pairs in a block-pair matching `M` simultaneously improves the
global `k`-way connectivity metric by the exact sum of the independent two-way cut improvements. -/
theorem connectivityMetric_applyMatchingSeq [DecidableEq V] (H : WeightedHypergraph V E)
    (π : V → Fin k) (sides : Fin k × Fin k → V → Bool) {M : List (Fin k × Fin k)}
    (hM : IsBlockPairMatching M) :
    (H.connectivityMetric π : ℤ) -
        (H.connectivityMetric (applyMatchingSeq π sides M) : ℤ) =
      (M.map fun p ↦ H.twoWayCutImprovement π p.1 p.2 (sides p)).sum := by
  induction M generalizing π with
  | nil => simp [applyMatchingSeq]
  | cons p rest ih =>
    have hpw := List.pairwise_cons.mp hM.2
    have hrest : IsBlockPairMatching rest :=
      ⟨fun q hq ↦ hM.1 q (List.mem_cons_of_mem p hq), hpw.2⟩
    let π₁ := applyTwoWayPair π p.1 p.2 (sides p)
    have hstep := H.connectivityMetric_applyTwoWayPair π (hM.1 p List.mem_cons_self) (sides p)
    have hih := ih π₁ hrest
    have hmap : rest.map (fun q ↦ H.twoWayCutImprovement π₁ q.1 q.2 (sides q)) =
        rest.map (fun q ↦ H.twoWayCutImprovement π q.1 q.2 (sides q)) := by
      refine List.map_congr_left fun q hq ↦ ?_
      have hd := hpw.1 q hq
      have hb₁ : H.block π₁ q.1 = H.block π q.1 := by
        ext v
        simp only [mem_block_iff]
        refine and_congr_right fun _ ↦ ?_
        unfold π₁ applyTwoWayPair
        by_cases hvp : π v = p.1 ∨ π v = p.2
        · simp only [hvp, ↓reduceIte]
          split_ifs <;> constructor <;> intro h
          · exact absurd h hd.1
          · rcases hvp with h1 | h2
            · exact absurd (h1.symm.trans h) hd.1
            · exact absurd (h2.symm.trans h) hd.2.2.1
          · exact absurd h hd.2.2.1
          · rcases hvp with h1 | h2
            · exact absurd (h1.symm.trans h) hd.1
            · exact absurd (h2.symm.trans h) hd.2.2.1
        · simp [hvp]
      have hb₂ : H.block π₁ q.2 = H.block π q.2 := by
        ext v
        simp only [mem_block_iff]
        refine and_congr_right fun _ ↦ ?_
        unfold π₁ applyTwoWayPair
        by_cases hvp : π v = p.1 ∨ π v = p.2
        · simp only [hvp, ↓reduceIte]
          split_ifs <;> constructor <;> intro h
          · exact absurd h hd.2.1
          · rcases hvp with h1 | h2
            · exact absurd (h1.symm.trans h) hd.2.1
            · exact absurd (h2.symm.trans h) hd.2.2.2
          · exact absurd h hd.2.2.2
          · rcases hvp with h1 | h2
            · exact absurd (h1.symm.trans h) hd.2.1
            · exact absurd (h2.symm.trans h) hd.2.2.2
        · simp [hvp]
      unfold twoWayCutImprovement
      rw [hb₁, hb₂]
    simp only [applyMatchingSeq, List.map_cons, List.sum_cons]
    change (H.connectivityMetric π : ℤ) -
        (H.connectivityMetric (applyMatchingSeq π₁ sides rest) : ℤ) = _
    rw [hmap] at hih
    linarith

/-- **Balance preservation across a matching step** (`main.tex:640-642`): if `π` is `ε`-balanced
and every matched pair's two-way refinement keeps both of its resulting blocks within `L_max`,
then `applyMatchingSeq π sides M` remains `ε`-balanced. -/
theorem isBalanced_applyMatchingSeq [DecidableEq V] (H : WeightedHypergraph V E) {ε : ℝ}
    {π : V → Fin k} (hbal : H.IsBalanced ε π) (sides : Fin k × Fin k → V → Bool)
    {M : List (Fin k × Fin k)} (hM : IsBlockPairMatching M)
    (hpairs : ∀ p ∈ M,
      let U := H.block π p.1 ∪ H.block π p.2
      (H.setVertexWeight (U.filter fun v ↦ sides p v = true) : ℝ) ≤ H.maxBlockWeight k ε ∧
        (H.setVertexWeight (U.filter fun v ↦ sides p v = false) : ℝ) ≤ H.maxBlockWeight k ε) :
    H.IsBalanced ε (applyMatchingSeq π sides M) := by
  rw [applyMatchingSeq_eq_applyMatchingPar π sides hM, H.isBalanced_iff]
  intro b
  by_cases hfound : ∃ p ∈ M, b = p.1 ∨ b = p.2
  · obtain ⟨p, hpM, hbp⟩ := hfound
    have huniq : ∀ q ∈ M, (b = q.1 ∨ b = q.2) → q = p := fun q hq hbq ↦
      pair_eq_of_mem_pairwise_disjoint_block hM.2 hq hpM hbq hbp
    have hfind_p : ∀ v, (π v = p.1 ∨ π v = p.2) →
        M.find? (fun q ↦ decide (π v = q.1 ∨ π v = q.2)) = some p := by
      intro v hv
      cases hf : M.find? fun q ↦ decide (π v = q.1 ∨ π v = q.2) with
      | none =>
        exfalso
        have := (List.find?_eq_none.mp hf) p hpM
        simp [hv] at this
      | some q =>
        have hqM := List.mem_of_find?_eq_some hf
        have hqv : π v = q.1 ∨ π v = q.2 := by simpa using List.find?_some hf
        have hqp : q = p := pair_eq_of_mem_pairwise_disjoint_block hM.2 hqM hpM hqv hv
        subst hqp; rfl
    have hpair_bal := hpairs p hpM
    rcases hbp with rfl | rfl
    · have hblk : H.block (applyMatchingPar π sides M) p.1 =
          (H.block π p.1 ∪ H.block π p.2).filter fun v ↦ sides p v = true := by
        ext v
        simp only [mem_block_iff, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hv, hpar⟩
          unfold applyMatchingPar at hpar
          cases hf : M.find? fun q ↦ decide (π v = q.1 ∨ π v = q.2) with
          | none =>
            rw [hf] at hpar
            exfalso
            have := (List.find?_eq_none.mp hf) p hpM
            simp [hpar] at this
          | some q =>
            rw [hf] at hpar
            dsimp only at hpar
            have hqM := List.mem_of_find?_eq_some hf
            have hqv : π v = q.1 ∨ π v = q.2 := by simpa using List.find?_some hf
            have hqp : q = p := huniq q hqM (by split_ifs at hpar <;> simp [hpar])
            subst hqp
            refine ⟨?_, ?_⟩
            · rcases hqv with h1 | h2
              · exact Or.inl ⟨hv, h1⟩
              · exact Or.inr ⟨hv, h2⟩
            · cases hs : sides q v
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpar
                exact absurd hpar.symm (hM.1 q hpM)
              · rfl
        · rintro ⟨hu, hs⟩
          have hv : v ∈ H.verts := by rcases hu with h | h <;> exact h.1
          have hvp : π v = p.1 ∨ π v = p.2 := by
            rcases hu with h | h <;> [exact Or.inl h.2; exact Or.inr h.2]
          refine ⟨hv, ?_⟩
          unfold applyMatchingPar
          rw [hfind_p v hvp]
          simp [hs]
      rw [H.blockWeight_eq_setVertexWeight, hblk]
      exact hpair_bal.1
    · have hblk : H.block (applyMatchingPar π sides M) p.2 =
          (H.block π p.1 ∪ H.block π p.2).filter fun v ↦ sides p v = false := by
        ext v
        simp only [mem_block_iff, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hv, hpar⟩
          unfold applyMatchingPar at hpar
          cases hf : M.find? fun q ↦ decide (π v = q.1 ∨ π v = q.2) with
          | none =>
            rw [hf] at hpar
            exfalso
            have := (List.find?_eq_none.mp hf) p hpM
            simp [hpar] at this
          | some q =>
            rw [hf] at hpar
            dsimp only at hpar
            have hqM := List.mem_of_find?_eq_some hf
            have hqv : π v = q.1 ∨ π v = q.2 := by simpa using List.find?_some hf
            have hqp : q = p := huniq q hqM (by split_ifs at hpar <;> simp [hpar])
            subst hqp
            refine ⟨?_, ?_⟩
            · rcases hqv with h1 | h2
              · exact Or.inl ⟨hv, h1⟩
              · exact Or.inr ⟨hv, h2⟩
            · cases hs : sides q v
              · rfl
              · simp only [hs, ↓reduceIte] at hpar
                exact absurd hpar (hM.1 q hpM)
        · rintro ⟨hu, hs⟩
          have hv : v ∈ H.verts := by rcases hu with h | h <;> exact h.1
          have hvp : π v = p.1 ∨ π v = p.2 := by
            rcases hu with h | h <;> [exact Or.inl h.2; exact Or.inr h.2]
          refine ⟨hv, ?_⟩
          unfold applyMatchingPar
          rw [hfind_p v hvp]
          simp [hs]
      rw [H.blockWeight_eq_setVertexWeight, hblk]
      exact hpair_bal.2
  · push Not at hfound
    have hblk : H.block (applyMatchingPar π sides M) b = H.block π b := by
      ext v
      simp only [mem_block_iff]
      refine and_congr_right fun _ ↦ ?_
      unfold applyMatchingPar
      cases hf : M.find? fun q ↦ decide (π v = q.1 ∨ π v = q.2) with
      | none => rfl
      | some q =>
        dsimp only
        have hqM := List.mem_of_find?_eq_some hf
        have hqv : π v = q.1 ∨ π v = q.2 := by simpa using List.find?_some hf
        have hnb := hfound q hqM
        constructor
        · intro h
          exfalso
          split_ifs at h
          · exact hnb.1 h.symm
          · exact hnb.2 h.symm
        · intro h
          exfalso
          rcases hqv with h1 | h2
          · exact hnb.1 (h.symm.trans h1)
          · exact hnb.2 (h.symm.trans h2)
    rw [H.blockWeight_eq_setVertexWeight, hblk, ← H.blockWeight_eq_setVertexWeight]
    exact (H.isBalanced_iff.mp hbal) b

end WeightedHypergraph

end MatchingSchedule

/-! ### Section 5: Improving Deterministic Coarsening (`main.tex:645-728`) -/

section Coarsening

variable {V E : Type*}

namespace WeightedHypergraph

/-- Corrected heavy-edge rating function (`main.tex:662`):
`∑_{e ∈ I(u), |e| > 1} (ω(e) · 1_{|e ∩ C| > 0}) / (|e| - 1)`. -/
noncomputable def heavyEdgeRating [DecidableEq V] (H : WeightedHypergraph V E) (u : V)
    (C : Finset V) : ℚ :=
  ∑ e ∈ (H.incNets u).filter fun e ↦ 1 < H.edgeSize e,
    if (H.inc e ∩ C).Nonempty then (H.edgeWeight e : ℚ) / ((H.edgeSize e - 1 : ℕ) : ℚ) else 0

/-- Corrected heavy-edge rating as a sum over incident non-singleton hyperedges meeting `C`
(`main.tex:662`). -/
theorem heavyEdgeRating_eq_sum_filter [DecidableEq V] (H : WeightedHypergraph V E) (u : V)
    (C : Finset V) :
    H.heavyEdgeRating u C =
      ∑ e ∈ ((H.incNets u).filter fun e ↦ 1 < H.edgeSize e).filter
          fun e ↦ (H.inc e ∩ C).Nonempty,
        (H.edgeWeight e : ℚ) / ((H.edgeSize e - 1 : ℕ) : ℚ) := by
  unfold heavyEdgeRating
  exact (Finset.sum_filter _ _).symm

/-- Previous buggy heavy-edge rating function (`main.tex:669`), which erroneously added
`ω(e) / (|e| - 1)` once per pin in `e ∩ C` instead of once per hyperedge. -/
noncomputable def buggyHeavyEdgeRating [DecidableEq V] (H : WeightedHypergraph V E) (u : V)
    (C : Finset V) : ℚ :=
  ∑ e ∈ (H.incNets u).filter fun e ↦ 1 < H.edgeSize e,
    (H.edgeWeight e : ℚ) * (#(H.inc e ∩ C) : ℚ) / ((H.edgeSize e - 1 : ℕ) : ℚ)

/-- The buggy heavy-edge rating adds `ω(e) / (|e| - 1)` once per pin in `e ∩ C`
(`main.tex:669`). -/
theorem buggyHeavyEdgeRating_eq_sum_pins [DecidableEq V] (H : WeightedHypergraph V E) (u : V)
    (C : Finset V) :
    H.buggyHeavyEdgeRating u C =
      ∑ e ∈ (H.incNets u).filter fun e ↦ 1 < H.edgeSize e,
        ∑ _v ∈ H.inc e ∩ C, (H.edgeWeight e : ℚ) / ((H.edgeSize e - 1 : ℕ) : ℚ) := by
  unfold buggyHeavyEdgeRating
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The buggy rating always dominates the corrected rating (`main.tex:669`). -/
theorem heavyEdgeRating_le_buggy [DecidableEq V] (H : WeightedHypergraph V E) (u : V)
    (C : Finset V) : H.heavyEdgeRating u C ≤ H.buggyHeavyEdgeRating u C := by
  unfold heavyEdgeRating buggyHeavyEdgeRating
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hgt : 1 < H.edgeSize e := (Finset.mem_filter.mp he).2
  have hden : (0 : ℚ) < ((H.edgeSize e - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < H.edgeSize e - 1)
  split_ifs with hne
  · have hcard : (1 : ℚ) ≤ (#(H.inc e ∩ C) : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
    have hnn : (0 : ℚ) ≤ (H.edgeWeight e : ℚ) := Nat.cast_nonneg _
    nlinarith
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hden)

/-- The corrected and buggy ratings agree when every incident hyperedge has at most one pin in `C`
(e.g. on graphs with `|e| = 2` and `u ∉ C`, or on singleton clusters `|C| = 1`). -/
theorem heavyEdgeRating_eq_buggy_of_card_le_one [DecidableEq V] (H : WeightedHypergraph V E)
    (u : V) (C : Finset V)
    (hsingle : ∀ e ∈ H.incNets u, 1 < H.edgeSize e → #(H.inc e ∩ C) ≤ 1) :
    H.heavyEdgeRating u C = H.buggyHeavyEdgeRating u C := by
  unfold heavyEdgeRating buggyHeavyEdgeRating
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hmem := Finset.mem_filter.mp he
  have hle1 := hsingle e hmem.1 hmem.2
  split_ifs with hne
  · have hpos : 0 < #(H.inc e ∩ C) := Finset.card_pos.mpr hne
    have h1 : #(H.inc e ∩ C) = 1 := by omega
    simp [h1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- The buggy rating strictly overcounts whenever some positively weighted incident hyperedge
contains at least two pins in `C` (`main.tex:669-670`). -/
theorem heavyEdgeRating_lt_buggy_of_multi_pin [DecidableEq V] (H : WeightedHypergraph V E)
    (u : V) (C : Finset V)
    (hmulti : ∃ e ∈ H.incNets u, 1 < H.edgeSize e ∧ 0 < H.edgeWeight e ∧ 2 ≤ #(H.inc e ∩ C)) :
    H.heavyEdgeRating u C < H.buggyHeavyEdgeRating u C := by
  obtain ⟨e₀, he₀_inc, he₀_sz, he₀_w, he₀_card⟩ := hmulti
  unfold heavyEdgeRating buggyHeavyEdgeRating
  refine Finset.sum_lt_sum (fun e he ↦ ?_) ⟨e₀, Finset.mem_filter.mpr ⟨he₀_inc, he₀_sz⟩, ?_⟩
  · have hgt : 1 < H.edgeSize e := (Finset.mem_filter.mp he).2
    have hden : (0 : ℚ) < ((H.edgeSize e - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < H.edgeSize e - 1)
    split_ifs with hne
    · have hcard : (1 : ℚ) ≤ (#(H.inc e ∩ C) : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr hne
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
      have hnn : (0 : ℚ) ≤ (H.edgeWeight e : ℚ) := Nat.cast_nonneg _
      nlinarith
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hden)
  · have hne : (H.inc e₀ ∩ C).Nonempty := Finset.card_pos.mp (by omega)
    simp only [hne, ↓reduceIte]
    have hden : (0 : ℚ) < ((H.edgeSize e₀ - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < H.edgeSize e₀ - 1)
    have hwQ : (0 : ℚ) < (H.edgeWeight e₀ : ℚ) := by exact_mod_cast he₀_w
    have hcQ : (2 : ℚ) ≤ (#(H.inc e₀ ∩ C) : ℚ) := by exact_mod_cast he₀_card
    exact div_lt_div_of_pos_right (by nlinarith) hden

end WeightedHypergraph

/-! #### Algorithm 4 Approval Step: Weight Invariant & Greedy Cardinality Optimality -/

section CoarseningApproval

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- Sort key for Algorithm 4 (`algo:sync-local-moving`, `main.tex:684`): ascending vertex weight
with ascending vertex-ID tie-breaking. -/
@[ext]
structure CoarsenOrderKey (V : Type) where
  /-- Vertex weight `c(u)`. -/
  weight : ℕ
  /-- Vertex identifier used for deterministic tie-breaking. -/
  vertex : V

namespace CoarsenOrderKey

variable {V : Type}

instance [DecidableEq V] : DecidableEq (CoarsenOrderKey V) := fun a b ↦
  if h1 : a.weight = b.weight then
    if h2 : a.vertex = b.vertex then
      isTrue (CoarsenOrderKey.ext h1 h2)
    else
      isFalse fun h ↦ h2 (congrArg vertex h)
  else
    isFalse fun h ↦ h1 (congrArg weight h)

/-- Lexicographic linear order on `CoarsenOrderKey V`: increasing vertex weight, then ID. -/
instance [LinearOrder V] : LinearOrder (CoarsenOrderKey V) :=
  LinearOrder.lift' (fun a : CoarsenOrderKey V ↦ toLex (a.weight, a.vertex)) fun a b h ↦ by
    have h' : (a.weight, a.vertex) = (b.weight, b.vertex) := ofLex.injective h
    exact CoarsenOrderKey.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

end CoarsenOrderKey

/-- Deterministically sort proposed vertices for a target cluster by increasing weight and ID
using `Cslib.Algorithms.Lean.TimeM.mergeSort` (`main.tex:684`). -/
def coarsenSort {V : Type} [LinearOrder V] (c : V → ℕ) (xs : List V) : List V :=
  ((mergeSort (xs.map fun v ↦ CoarsenOrderKey.mk (c v) v)).ret).map CoarsenOrderKey.vertex

/-- `coarsenSort` is invariant under arbitrary input permutations (`main.tex:684`). -/
theorem coarsenSort_perm_invariant {V : Type} [LinearOrder V] (c : V → ℕ) {xs₁ xs₂ : List V}
    (hperm : List.Perm xs₁ xs₂) : coarsenSort c xs₁ = coarsenSort c xs₂ := by
  let f : V → CoarsenOrderKey V := fun v ↦ CoarsenOrderKey.mk (c v) v
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg CoarsenOrderKey.vertex h
  have hkey : (mergeSort (xs₁.map f)).ret = (mergeSort (xs₂.map f)).ret :=
    ((mergeSort_perm (xs₁.map f)).trans
      ((hperm.map f).trans (mergeSort_perm (xs₂.map f)).symm)).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (mergeSort_sorted (xs₁.map f)) (mergeSort_sorted (xs₂.map f))
  unfold coarsenSort
  exact congrArg (List.map CoarsenOrderKey.vertex) hkey

/-- Maximal prefix length `pos ≤ xs.length` with `prefixWeight c xs pos ≤ cap`, computed via
`binarySearchLowerBound` (`main.tex:685-687`). -/
def approveMaxPrefix (c : V → ℕ) (xs : List V) (cap : ℕ) : ℕ :=
  if cap + 1 ≤ prefixWeight c xs xs.length then
    binarySearchLowerBound (prefixWeight c xs) (cap + 1) 0 xs.length - 1
  else
    xs.length

/-- Exactness and maximality of `approveMaxPrefix` (`main.tex:686-687`). -/
theorem approveMaxPrefix_spec (c : V → ℕ) (xs : List V) (cap : ℕ) :
    let pos := approveMaxPrefix c xs cap
    pos ≤ xs.length ∧ prefixWeight c xs pos ≤ cap ∧
      ∀ q, pos < q → q ≤ xs.length → cap < prefixWeight c xs q := by
  unfold approveMaxPrefix
  split_ifs with hex
  · have hspec := binarySearchLowerBound_spec (prefixWeight_mono c xs) (cap + 1) 0 xs.length
      (Nat.zero_le _) hex (fun q hq ↦ absurd hq (Nat.not_lt_zero q))
    set p := binarySearchLowerBound (prefixWeight c xs) (cap + 1) 0 xs.length
    have hp_pos : 0 < p := by
      by_contra h0
      have hpz : p = 0 := by omega
      have hge := hspec.2.2.1
      rw [hpz, prefixWeight_zero] at hge
      omega
    have hprev : prefixWeight c xs (p - 1) < cap + 1 := hspec.2.2.2 (p - 1) (by omega)
    refine ⟨by omega, by omega, fun q hq _ ↦ ?_⟩
    have hge_p : p ≤ q := by omega
    have hmono := prefixWeight_mono c xs hge_p
    omega
  · refine ⟨le_rfl, by omega, fun q hq hle ↦ by omega⟩

/-- **Cluster weight constraint preservation** (`main.tex:686-687, 697-701`): approving
`approveMaxPrefix c xs (maxWeight - curWeight)` vertices never violates `maxWeight`. -/
theorem approveMaxPrefix_weight_le (c : V → ℕ) (xs : List V) {curWeight maxWeight : ℕ}
    (hcur : curWeight ≤ maxWeight) :
    curWeight + prefixWeight c xs (approveMaxPrefix c xs (maxWeight - curWeight)) ≤ maxWeight := by
  have hle := (approveMaxPrefix_spec c xs (maxWeight - curWeight)).2.1
  omega

private theorem prefixWeight_le_sum_subset [DecidableEq V] (c : V → ℕ) :
    ∀ {xs : List V}, xs.Nodup → xs.Pairwise (fun u v ↦ c u ≤ c v) →
      ∀ {S : Finset V}, S ⊆ xs.toFinset → prefixWeight c xs S.card ≤ ∑ v ∈ S, c v := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ S hS
    have h0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst h0
    simp
  | cons a rest ih =>
    intro hnd hsort S hS
    have hnd' := List.nodup_cons.mp hnd
    have hsort' := List.pairwise_cons.mp hsort
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
      by_cases ha : a ∈ S
      · let S' := S.erase a
        have hS'_sub : S' ⊆ rest.toFinset := by
          intro x hx
          have hmem := hS (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_cons, Finset.mem_insert] at hmem
          exact hmem.resolve_left (Finset.ne_of_mem_erase hx)
        have hcard : S.card = S'.card + 1 := (Finset.card_erase_add_one ha).symm
        have hsum : ∑ v ∈ S, c v = c a + ∑ v ∈ S', c v := (Finset.add_sum_erase S c ha).symm
        rw [hcard, hsum, prefixWeight_cons_succ]
        have hih := ih hnd'.2 hsort'.2 hS'_sub
        omega
      · obtain ⟨b, hb⟩ := hSne
        let S' := S.erase b
        have hS'_sub : S' ⊆ rest.toFinset := by
          intro x hx
          have hmem := hS (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_cons, Finset.mem_insert] at hmem
          have hxa : x ≠ a := fun h ↦ ha (h ▸ Finset.mem_of_mem_erase hx)
          exact hmem.resolve_left hxa
        have hb_rest : b ∈ rest := by
          have hmem := hS hb
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hmem
          exact hmem.resolve_left fun h ↦ ha (h ▸ hb)
        have hab : c a ≤ c b := hsort'.1 b hb_rest
        have hcard : S.card = S'.card + 1 := (Finset.card_erase_add_one hb).symm
        have hsum : ∑ v ∈ S, c v = c b + ∑ v ∈ S', c v := (Finset.add_sum_erase S c hb).symm
        rw [hcard, hsum, prefixWeight_cons_succ]
        have hih := ih hnd'.2 hsort'.2 hS'_sub
        omega

/-- **Greedy cardinality optimality of Algorithm 4's approval step** (`main.tex:701`): when `xs` is
duplicate-free and sorted by increasing vertex weight, `approveMaxPrefix c xs cap` achieves the
maximum possible number of moved vertices over ALL subsets `S ⊆ xs.toFinset` whose total weight is
at most `cap`. -/
theorem approveMaxPrefix_card_optimal [DecidableEq V] (c : V → ℕ) {xs : List V} (hnd : xs.Nodup)
    (hsort : xs.Pairwise fun u v ↦ c u ≤ c v) (cap : ℕ) {S : Finset V} (hsub : S ⊆ xs.toFinset)
    (hwt : ∑ v ∈ S, c v ≤ cap) :
    S.card ≤ approveMaxPrefix c xs cap := by
  have hspec := approveMaxPrefix_spec c xs cap
  have hcard_le : S.card ≤ xs.length := by
    calc S.card ≤ xs.toFinset.card := Finset.card_le_card hsub
      _ = xs.length := List.toFinset_card_of_nodup hnd
  by_contra hgt
  have hlt : approveMaxPrefix c xs cap < S.card := Nat.lt_of_not_ge hgt
  have hcap_lt : cap < prefixWeight c xs S.card := hspec.2.2 S.card hlt hcard_le
  have hpref_le : prefixWeight c xs S.card ≤ ∑ v ∈ S, c v :=
    prefixWeight_le_sum_subset c hnd hsort hsub
  omega

end CoarseningApproval

/-! #### Preventing Vertex Swaps (`main.tex:718-726`) -/

section SwapPrevention

/-- Swap-prevention pass (`main.tex:718-726`): for every mutual swap pair (`u ≠ v`, `T u = v`,
`T v = u`), redirects both vertices to the heavier cluster (breaking equal-weight ties by smaller
vertex ID); leaves all non-swap vertices unchanged. -/
def resolveSwaps [LinearOrder V] (T : V → V) (w : V → ℕ) (u : V) : V :=
  let v := T u
  if u ≠ v ∧ T v = u then
    if w v < w u ∨ (w u = w v ∧ u < v) then u else v
  else
    v

private theorem swapWin_asymm [LinearOrder V] (w : V → ℕ) {u v : V}
    (h1 : w v < w u ∨ (w u = w v ∧ u < v)) (h2 : w u < w v ∨ (w v = w u ∧ v < u)) : False := by
  rcases h1 with hlt | ⟨heq, hlt⟩ <;> rcases h2 with hlt' | ⟨heq', hlt'⟩
  · omega
  · omega
  · omega
  · exact lt_irrefl u (lt_trans hlt hlt')

private theorem swapWin_total [LinearOrder V] (w : V → ℕ) {u v : V} (huv : u ≠ v) :
    (w v < w u ∨ (w u = w v ∧ u < v)) ∨ (w u < w v ∨ (w v = w u ∧ v < u)) := by
  rcases lt_trichotomy (w v) (w u) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy u v with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨h.symm, hlt⟩)
    · exact absurd heq huv
    · exact Or.inr (Or.inr ⟨h, hgt⟩)
  · exact Or.inr (Or.inl h)

private theorem resolveSwaps_eq_self_of_win [LinearOrder V] (T : V → V) (w : V → ℕ) {u : V}
    (hswap : u ≠ T u ∧ T (T u) = u) (hwin : w (T u) < w u ∨ (w u = w (T u) ∧ u < T u)) :
    resolveSwaps T w u = u := by
  unfold resolveSwaps
  dsimp only
  split_ifs
  rfl

private theorem resolveSwaps_eq_target_of_lose [LinearOrder V] (T : V → V) (w : V → ℕ) {u : V}
    (hswap : u ≠ T u ∧ T (T u) = u) (hlose : ¬ (w (T u) < w u ∨ (w u = w (T u) ∧ u < T u))) :
    resolveSwaps T w u = T u := by
  unfold resolveSwaps
  dsimp only
  split_ifs
  rfl

private theorem resolveSwaps_eq_target_of_not_swap [LinearOrder V] (T : V → V) (w : V → ℕ) {u : V}
    (hnot : ¬ (u ≠ T u ∧ T (T u) = u)) : resolveSwaps T w u = T u := by
  unfold resolveSwaps
  dsimp only
  split_ifs
  rfl

/-- **Swap-freedom** (`main.tex:723`): after `resolveSwaps`, no two distinct vertices mutually
target each other. -/
theorem resolveSwaps_swapFree [LinearOrder V] (T : V → V) (w : V → ℕ) {u v : V} (huv : u ≠ v) :
    ¬ (resolveSwaps T w u = v ∧ resolveSwaps T w v = u) := by
  rintro ⟨hu, hv⟩
  by_cases hswap_u : u ≠ T u ∧ T (T u) = u
  · by_cases hwin_u : w (T u) < w u ∨ (w u = w (T u) ∧ u < T u)
    · rw [resolveSwaps_eq_self_of_win T w hswap_u hwin_u] at hu
      exact huv hu
    · rw [resolveSwaps_eq_target_of_lose T w hswap_u hwin_u] at hu
      have hTu : T u = v := hu
      have hTv : T v = u := hTu ▸ hswap_u.2
      have hswap_v : v ≠ T v ∧ T (T v) = v := ⟨hTv ▸ huv.symm, hTv ▸ hTu⟩
      have hwin_v : w (T v) < w v ∨ (w v = w (T v) ∧ v < T v) := by
        rw [hTv]
        rcases swapWin_total w huv with h | h
        · exact absurd (hTu ▸ h) hwin_u
        · exact h
      rw [resolveSwaps_eq_self_of_win T w hswap_v hwin_v] at hv
      exact huv hv.symm
  · rw [resolveSwaps_eq_target_of_not_swap T w hswap_u] at hu
    have hTu : T u = v := hu
    by_cases hswap_v : v ≠ T v ∧ T (T v) = v
    · by_cases hwin_v : w (T v) < w v ∨ (w v = w (T v) ∧ v < T v)
      · rw [resolveSwaps_eq_self_of_win T w hswap_v hwin_v] at hv
        exact huv hv.symm
      · rw [resolveSwaps_eq_target_of_lose T w hswap_v hwin_v] at hv
        exact hswap_u ⟨hTu ▸ huv, hTu ▸ hv⟩
    · rw [resolveSwaps_eq_target_of_not_swap T w hswap_v] at hv
      exact hswap_u ⟨hTu ▸ huv, hTu ▸ hv⟩

/-- **Swap pair merging into the heavier cluster** (`main.tex:723-724`): every original swap pair
`u ≠ v` with `T u = v` and `T v = u` is merged to the same target in `{u, v}`, choosing the
heavier cluster. -/
theorem resolveSwaps_merges_swap [LinearOrder V] (T : V → V) (w : V → ℕ) {u v : V}
    (huv : u ≠ v) (hTu : T u = v) (hTv : T v = u) :
    resolveSwaps T w u = resolveSwaps T w v ∧
      (resolveSwaps T w u = u ∨ resolveSwaps T w u = v) ∧
      w u ≤ w (resolveSwaps T w u) ∧ w v ≤ w (resolveSwaps T w u) := by
  have hsu : u ≠ T u ∧ T (T u) = u := ⟨hTu ▸ huv, hTu ▸ hTv⟩
  have hsv : v ≠ T v ∧ T (T v) = v := ⟨hTv ▸ huv.symm, hTv ▸ hTu⟩
  rcases swapWin_total w huv with hwin_u | hwin_v
  · have hnot_v : ¬ (w (T v) < w v ∨ (w v = w (T v) ∧ v < T v)) := by
      rw [hTv]; exact fun h ↦ swapWin_asymm w hwin_u h
    have h1 : resolveSwaps T w u = u := resolveSwaps_eq_self_of_win T w hsu (by rwa [hTu])
    have h2 : resolveSwaps T w v = u := by
      rw [resolveSwaps_eq_target_of_lose T w hsv hnot_v, hTv]
    rw [h1, h2]
    refine ⟨rfl, Or.inl rfl, le_rfl, ?_⟩
    rcases hwin_u with h | ⟨h, _⟩ <;> omega
  · have hnot_u : ¬ (w (T u) < w u ∨ (w u = w (T u) ∧ u < T u)) := by
      rw [hTu]; exact fun h ↦ swapWin_asymm w h hwin_v
    have h1 : resolveSwaps T w u = v := by
      rw [resolveSwaps_eq_target_of_lose T w hsu hnot_u, hTu]
    have h2 : resolveSwaps T w v = v := resolveSwaps_eq_self_of_win T w hsv (by rwa [hTv])
    rw [h1, h2]
    refine ⟨rfl, Or.inr rfl, ?_, le_rfl⟩
    rcases hwin_v with h | ⟨h, _⟩ <;> omega

/-- Vertices not participating in a swap pair keep their original target (`main.tex:723`). -/
theorem resolveSwaps_of_not_swap [LinearOrder V] (T : V → V) (w : V → ℕ) {u : V}
    (h : ¬ (u ≠ T u ∧ T (T u) = u)) : resolveSwaps T w u = T u := by
  unfold resolveSwaps
  simp [h]

/-- `resolveSwaps` is idempotent. -/
theorem resolveSwaps_idempotent [LinearOrder V] (T : V → V) (w : V → ℕ) :
    resolveSwaps (resolveSwaps T w) w = resolveSwaps T w := by
  funext u
  refine resolveSwaps_of_not_swap (resolveSwaps T w) w ?_
  rintro ⟨hne, hback⟩
  exact resolveSwaps_swapFree T w hne ⟨rfl, hback⟩

end SwapPrevention

/-! #### Prefix-Doubling Subround Schedule (`main.tex:705-717`) -/

section PrefixDoubling

/-- Subround batch size at step `t` for a hypergraph with `n` vertices (`main.tex:714-716`):
size `1` for the first `100` subrounds, then doubling (`2^(t - 99)`) up to the `1%` cap
`max 1 (n / 100)`. -/
def prefixDoublingSize (n t : ℕ) : ℕ :=
  if t < 100 then 1 else min (2 ^ (t - 99)) (max 1 (n / 100))

/-- Total vertices covered by the first `r` subrounds of the prefix-doubling schedule. -/
def prefixDoublingCovered (n r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range r, prefixDoublingSize n t

/-- Every prefix-doubling subround processes at least one vertex. -/
theorem prefixDoublingSize_pos (n t : ℕ) : 0 < prefixDoublingSize n t := by
  unfold prefixDoublingSize
  split_ifs
  · decide
  · exact lt_min (Nat.two_pow_pos _) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

/-- **Logarithmic round bound for the prefix-doubling schedule** (`main.tex:713-717`):
`201 + ⌈log₂(n + 1)⌉` synchronization subrounds suffice to cover all `n` vertices. -/
theorem prefixDoubling_covers_log_rounds (n : ℕ) :
    n ≤ prefixDoublingCovered n (201 + Nat.clog 2 (n + 1)) := by
  set d := Nat.clog 2 (n + 1)
  have h100_sub : Finset.range 100 ⊆ Finset.range (201 + d) :=
    Finset.range_mono (by omega)
  by_cases hn : n ≤ 100
  · have hsum100 : prefixDoublingCovered n 100 = 100 := by
      unfold prefixDoublingCovered
      have heq : ∑ t ∈ Finset.range 100, prefixDoublingSize n t =
          ∑ _ ∈ Finset.range 100, 1 :=
        Finset.sum_congr rfl fun t ht ↦ by
          simp [prefixDoublingSize, Finset.mem_range.mp ht]
      rw [heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hmono : prefixDoublingCovered n 100 ≤ prefixDoublingCovered n (201 + d) :=
      Finset.sum_le_sum_of_subset h100_sub
    omega
  · push Not at hn
    let A := Finset.range 100
    let B := Finset.Ico (100 + d) (201 + d)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t htA htB
      have h1 := Finset.mem_range.mp htA
      have h2 := (Finset.mem_Ico.mp htB).1
      omega
    have hAB_sub : A ∪ B ⊆ Finset.range (201 + d) := by
      intro t ht
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp ht with hA | hB
      · have := Finset.mem_range.mp hA; omega
      · exact (Finset.mem_Ico.mp hB).2
    have hpow : n + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
    have hsumA : ∑ t ∈ A, prefixDoublingSize n t = 100 := by
      have heq : ∑ t ∈ A, prefixDoublingSize n t = ∑ _ ∈ A, 1 :=
        Finset.sum_congr rfl fun t ht ↦ by
          simp [prefixDoublingSize, Finset.mem_range.mp ht]
      rw [heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hsumB : ∑ t ∈ B, prefixDoublingSize n t = 101 * (n / 100) := by
      have hc_ge : 1 ≤ n / 100 := by omega
      have heq : ∑ t ∈ B, prefixDoublingSize n t = ∑ _ ∈ B, (n / 100) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlo : 100 + d ≤ t := (Finset.mem_Ico.mp ht).1
        have hnot100 : ¬ t < 100 := by omega
        have hexp : d ≤ t - 99 := by omega
        have h2pow : 2 ^ d ≤ 2 ^ (t - 99) := Nat.pow_le_pow_right (by decide) hexp
        have hcap_le : n / 100 ≤ 2 ^ (t - 99) := by omega
        unfold prefixDoublingSize
        simp only [hnot100, ↓reduceIte, max_eq_right hc_ge, min_eq_right hcap_le]
      rw [heq, Finset.sum_const, Nat.card_Ico]
      simp [show 201 + d - (100 + d) = 101 by omega]
    have htot : 100 + 101 * (n / 100) ≤ prefixDoublingCovered n (201 + d) := by
      unfold prefixDoublingCovered
      calc 100 + 101 * (n / 100)
          = (∑ t ∈ A, prefixDoublingSize n t) + ∑ t ∈ B, prefixDoublingSize n t := by
            rw [hsumA, hsumB]
        _ = ∑ t ∈ A ∪ B, prefixDoublingSize n t := (Finset.sum_union hdisj).symm
        _ ≤ ∑ t ∈ Finset.range (201 + d), prefixDoublingSize n t :=
            Finset.sum_le_sum_of_subset hAB_sub
    omega

end PrefixDoubling

end Coarsening

end Papers.arxiv_2504_12013
