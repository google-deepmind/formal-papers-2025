/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Judicious Partitions in Edge-Weighted Graphs with Bounded Maximum Weighted Degree
   Authors: Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   Source: https://arxiv.org/abs/2507.05827v1 (arXiv:2507.05827v1)
   Copyright: Copyright © 2025 Gregory Gutin, Mads Anker Nielsen, Anders Yeo, Yacong Zhou
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
     https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this formalization. -/

public import Papers.arxiv_2507_05827.Bipartition
public import Papers.arxiv_2507_05827.CutUniqueness
public import Papers.arxiv_2507_05827.Tripartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Simultaneous Judicious k-Partition Conjecture and k >= 4 Non-Simultaneity

This module formalizes the simultaneous judicious $k$-partition conjecture from Section 5 of
Gutin–Nielsen–Yeo–Zhou (`arXiv:2507.05827v1`), verifies it for
$k = 2$ and $k = 3$, characterizes unweighted $k$-cut tightness on complete graphs, and proves
that for every $k \ge 4$ no finite edge-weighted graph of order $n \ge k$ with positive total
edge weight can make both the general $k$-cut lower bound and the induced-weight upper bound
simultaneously tight.

## Main declarations

- **Simultaneous conjecture**:
  `Papers.arxiv_2507_05827.JudiciousKPartitionConjectureAt`,
  `Papers.arxiv_2507_05827.judiciousKPartitionConjectureAt_def`,
  `Papers.arxiv_2507_05827.JudiciousKPartitionConjecture`,
  `Papers.arxiv_2507_05827.judiciousKPartitionConjecture_def`,
  `Papers.arxiv_2507_05827.judiciousKPartitionConjectureAt_iff_fintype`.
- **Small-$k$ cases**:
  `Papers.arxiv_2507_05827.judiciousKPartitionConjectureAt_two`,
  `Papers.arxiv_2507_05827.judiciousKPartitionConjectureAt_three`.
- **Non-simultaneity for $k \ge 4$**:
  `Papers.arxiv_2507_05827.kCut_unweighted_tight_iff_complete`,
  `Papers.arxiv_2507_05827.strict_induced_of_kCut_eq_lowerBound_of_four_le`,
  `Papers.arxiv_2507_05827.exists_kPartition_strict_induced_of_kCut_tight_of_four_le`,
  `Papers.arxiv_2507_05827.not_simultaneous_tight_of_four_le`,
  `Papers.arxiv_2507_05827.kPartition_fin6_k4_witness`.

## Source correspondence

Corresponds to `wjud_v10.tex` (`arXiv:2507.05827v1`, Section 5
`\label{sec:disc}`, unlabelled Conjecture, `k = 2, 3` verification, and non-simultaneous
tightness impossibility for `k \ge 4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_05827

open Finset SimpleGraph

/-! ### Section 5: Simultaneous Conjecture and $k \ge 4$ Non-Simultaneity -/

section SimultaneousConjecture

private lemma isEdgeWeight_comap_equiv {U V : Type*} (e : U ≃ V) {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) :
    IsEdgeWeight (G.comap e) (fun a b ↦ w (e a) (e b)) := by
  rw [isEdgeWeight_iff]
  refine ⟨fun a b ↦ hw.nonneg _ _, fun a b ↦ hw.symm _ _, fun a b hnot ↦ ?_⟩
  exact hw.eq_zero_of_not_adj (fun hadj ↦ hnot hadj)

private lemma vertexWeightTo_comap_equiv {U V : Type*}
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    (S : Finset U) (u : U) :
    vertexWeightTo (G.comap e) (fun a b ↦ w (e a) (e b)) S u =
      vertexWeightTo G w (S.map e.toEmbedding) (e u) := by
  classical
  rw [vertexWeightTo_eq_sum (isEdgeWeight_comap_equiv e hw), vertexWeightTo_eq_sum hw,
    Finset.sum_map]
  rfl

private lemma inducedWeight_comap_equiv {U V : Type*}
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (S : Finset U) :
    inducedWeight (G.comap e) (fun a b ↦ w (e a) (e b)) S =
      inducedWeight G w (S.map e.toEmbedding) := by
  classical
  rw [inducedWeight_eq_sum_vertexWeightTo, inducedWeight_eq_sum_vertexWeightTo, Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ vertexWeightTo_comap_equiv e hw S u

private lemma totalWeight_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) :
    totalWeight (G.comap e) (fun a b ↦ w (e a) (e b)) = totalWeight G w := by
  classical
  rw [totalWeight_def, totalWeight_def, inducedWeight_comap_equiv e hw, Finset.map_univ_equiv]

private lemma weightedDegree_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (u : U) :
    weightedDegree (G.comap e) (fun a b ↦ w (e a) (e b)) u = weightedDegree G w (e u) := by
  classical
  rw [weightedDegree_def, weightedDegree_def, vertexWeightTo_comap_equiv e hw,
    Finset.map_univ_equiv]

private lemma maxWeightedDegree_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) :
    maxWeightedDegree (G.comap e) (fun a b ↦ w (e a) (e b)) = maxWeightedDegree G w := by
  cases isEmpty_or_nonempty U
  · have : IsEmpty V := e.symm.isEmpty
    rw [maxWeightedDegree_of_isEmpty, maxWeightedDegree_of_isEmpty]
  · have : Nonempty V := ⟨e (Classical.arbitrary U)⟩
    refine le_antisymm ?_ ?_
    · refine maxWeightedDegree_le_of_forall fun u ↦ ?_
      rw [weightedDegree_comap_equiv e hw]
      exact weightedDegree_le_maxWeightedDegree G w (e u)
    · refine maxWeightedDegree_le_of_forall fun v ↦ ?_
      rw [← e.apply_symm_apply v, ← weightedDegree_comap_equiv e hw]
      exact weightedDegree_le_maxWeightedDegree (G.comap e) _ (e.symm v)

private lemma avgWeightedDegree_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) :
    avgWeightedDegree (G.comap e) (fun a b ↦ w (e a) (e b)) = avgWeightedDegree G w := by
  rw [avgWeightedDegree_def, avgWeightedDegree_def, totalWeight_comap_equiv e hw,
    Fintype.card_congr e]

private lemma kCutWeight_comap_equiv {U V : Type*}
    (e : U ≃ V) {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w)
    {k : ℕ} (X : Fin k → Finset U) :
    kCutWeight (G.comap e) (fun a b ↦ w (e a) (e b)) X =
      kCutWeight G w (fun i ↦ (X i).map e.toEmbedding) := by
  classical
  rw [kCutWeight_def, kCutWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [betweenWeight_def, betweenWeight_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun u _ ↦ vertexWeightTo_comap_equiv e hw (X j) u

private lemma isKPartition_map_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) {k : ℕ} {X : Fin k → Finset U} (hX : IsKPartition k X) :
    IsKPartition k (fun i ↦ (X i).map e.toEmbedding) := by
  rw [isKPartition_iff]
  refine ⟨fun i ↦ let ⟨u, hu⟩ := hX.nonempty i; ⟨e u, Finset.mem_map_of_mem e.toEmbedding hu⟩,
    fun i j hij ↦ Finset.disjoint_map e.toEmbedding |>.mpr (hX.disjoint hij), fun v ↦ ?_⟩
  obtain ⟨i, hi⟩ := hX.mem_exists (e.symm v)
  exact ⟨i, Finset.mem_map.mpr ⟨e.symm v, hi, e.apply_symm_apply v⟩⟩

/-- The simultaneous judicious $k$-partition conjecture at a fixed `k`: for `2 ≤ k ≤ n`, every
finite edge-weighted graph `(G, w)` of order `n` admits a $k$-partition satisfying both the general
$k$-cut lower bound and the maximum induced-weight upper bound. -/
def JudiciousKPartitionConjectureAt (k : ℕ) : Prop :=
  2 ≤ k → ∀ (n : ℕ), k ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ),
      IsEdgeWeight G w →
        ∃ X : Fin k → Finset (Fin n),
          IsKPartition k X ∧
            kCutLowerBound k n (totalWeight G w) (avgWeightedDegree G w) ≤ kCutWeight G w X ∧
            ∀ i : Fin k, inducedWeight G w (X i) ≤
              totalWeight G w / (k : ℝ) ^ 2 +
                ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w

/-- Definitional expansion of `JudiciousKPartitionConjectureAt`. -/
theorem judiciousKPartitionConjectureAt_def (k : ℕ) :
    JudiciousKPartitionConjectureAt k =
      (2 ≤ k → ∀ (n : ℕ), k ≤ n →
        ∀ (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ),
          IsEdgeWeight G w →
            ∃ X : Fin k → Finset (Fin n),
              IsKPartition k X ∧
                kCutLowerBound k n (totalWeight G w) (avgWeightedDegree G w) ≤ kCutWeight G w X ∧
                ∀ i : Fin k, inducedWeight G w (X i) ≤
                  totalWeight G w / (k : ℝ) ^ 2 +
                    ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w) := by
  rw [JudiciousKPartitionConjectureAt]

/-- The full simultaneous judicious $k$-partition conjecture for all `k ≥ 2`. -/
def JudiciousKPartitionConjecture : Prop :=
  ∀ k : ℕ, JudiciousKPartitionConjectureAt k

/-- Definitional expansion of `JudiciousKPartitionConjecture`. -/
theorem judiciousKPartitionConjecture_def :
    JudiciousKPartitionConjecture = ∀ k : ℕ, JudiciousKPartitionConjectureAt k := by
  rw [JudiciousKPartitionConjecture]

/-- Universe-polymorphic equivalence between `JudiciousKPartitionConjectureAt` on `Fin n` and over
arbitrary finite vertex types `V : Type u`. -/
theorem judiciousKPartitionConjectureAt_iff_fintype.{u} {k : ℕ} :
    JudiciousKPartitionConjectureAt k ↔
      (2 ≤ k → ∀ (V : Type u) [Fintype V], k ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) (w : V → V → ℝ),
          IsEdgeWeight G w →
            ∃ X : Fin k → Finset V,
              IsKPartition k X ∧
                kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
                  kCutWeight G w X ∧
                ∀ i : Fin k, inducedWeight G w (X i) ≤
                  totalWeight G w / (k : ℝ) ^ 2 +
                    ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w) := by
  classical
  rw [judiciousKPartitionConjectureAt_def]
  constructor
  · intro h hk V _ hcard G w hw
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    obtain ⟨X, hX, hcut, hind⟩ := h hk (Fintype.card V) hcard (G.comap e)
      (fun a b ↦ w (e a) (e b)) (isEdgeWeight_comap_equiv e hw)
    refine ⟨fun i ↦ (X i).map e.toEmbedding, isKPartition_map_equiv e hX, ?_, fun i ↦ ?_⟩
    · rw [← kCutWeight_comap_equiv e hw, ← totalWeight_comap_equiv e hw,
        ← avgWeightedDegree_comap_equiv e hw]
      exact hcut
    · rw [← inducedWeight_comap_equiv e hw, ← totalWeight_comap_equiv e hw,
        ← maxWeightedDegree_comap_equiv e hw]
      exact hind i
  · intro h hk n hn G w hw
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have hcard : k ≤ Fintype.card (ULift.{u} (Fin n)) := by
      simpa [Fintype.card_ulift, Fintype.card_fin] using hn
    obtain ⟨X, hX, hcut, hind⟩ :=
      h hk (ULift.{u} (Fin n)) hcard (G.comap e) (fun a b ↦ w (e a) (e b))
        (isEdgeWeight_comap_equiv e hw)
    refine ⟨fun i ↦ (X i).map e.toEmbedding, isKPartition_map_equiv e hX, ?_, fun i ↦ ?_⟩
    · rw [kCutWeight_comap_equiv e hw, totalWeight_comap_equiv e hw,
        avgWeightedDegree_comap_equiv e hw, Fintype.card_ulift, Fintype.card_fin] at hcut
      exact hcut
    · have hi := hind i
      rw [inducedWeight_comap_equiv e hw, totalWeight_comap_equiv e hw,
        maxWeightedDegree_comap_equiv e hw] at hi
      exact hi

/-- The simultaneous judicious $k$-partition conjecture holds unconditionally at `k = 2`. -/
theorem judiciousKPartitionConjectureAt_two : JudiciousKPartitionConjectureAt 2 := by
  rw [judiciousKPartitionConjectureAt_def]
  intro _ n hn G w hw
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨X, hX, hcut, hind⟩ := judicious_bipartition hw hcard
  have hslack : kCutSlackFactor 2 n = 0 :=
    (kCutSlackFactor_eq_zero_iff (by decide) hn).mpr (Or.inl rfl)
  have hlb : kCutLowerBound 2 n (totalWeight G w) (avgWeightedDegree G w) =
      totalWeight G w / 2 + avgWeightedDegree G w / 4 := by
    rw [kCutLowerBound_def, hslack]; ring
  have hB : totalWeight G w / ((2 : ℕ) : ℝ) ^ 2 +
      (((2 : ℕ) : ℝ) - 1) / (2 * ((2 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w =
      totalWeight G w / 4 + maxWeightedDegree G w / 8 := by ring
  refine ⟨X, hX, hlb ▸ hcut, fun i ↦ ?_⟩
  rw [hB]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact (le_max_left _ _).trans hind
  · obtain rfl := Fin.eq_zero j
    exact (le_max_right _ _).trans hind

/-- The simultaneous judicious $k$-partition conjecture holds unconditionally at `k = 3`. -/
theorem judiciousKPartitionConjectureAt_three : JudiciousKPartitionConjectureAt 3 := by
  rw [judiciousKPartitionConjectureAt_def]
  intro _ n hn G w hw
  have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨X, hX, hcut, hind⟩ := judicious_tripartition hw hcard
  have hslack : kCutSlackFactor 3 n = 0 :=
    (kCutSlackFactor_eq_zero_iff (by decide) (by omega)).mpr (Or.inr rfl)
  have hlb : kCutLowerBound 3 n (totalWeight G w) (avgWeightedDegree G w) =
      2 * totalWeight G w / 3 + avgWeightedDegree G w / 3 := by
    rw [kCutLowerBound_def, hslack]; ring
  have hB : totalWeight G w / ((3 : ℕ) : ℝ) ^ 2 +
      (((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w =
      totalWeight G w / 9 + maxWeightedDegree G w / 9 := by ring
  refine ⟨X, hX, hlb ▸ hcut, fun i ↦ ?_⟩
  rw [hB]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact (le_max_left _ _).trans hind
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hind
    · obtain rfl := Fin.eq_zero m
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans hind

/-- Unweighted characterization of tightness for the general $k$-cut lower bound: for any finite
graph `G` of order `n ≥ k ≥ 2` with at least one edge, every $k$-partition has cut weight at most
`kCutLowerBound` if and only if `G = ⊤` and `n % k = k / 2 ∨ n % k = (k + 1) / 2`. -/
theorem kCut_unweighted_tight_iff_complete {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (he_pos : 0 < G.edgeFinset.card) :
    let w := WeightedGraph.simpleGraphWeight G
    (∀ X : Fin k → Finset V, IsKPartition k X →
        kCutWeight G w X ≤
          kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)) ↔
      G = ⊤ ∧ (Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2) := by
  have hw := isEdgeWeight_simpleGraphWeight G
  have hW_pos : 0 < totalWeight G (WeightedGraph.simpleGraphWeight G) := by
    rw [totalWeight_simpleGraphWeight]
    exact_mod_cast he_pos
  dsimp only
  rw [kCut_tight_iff_complete_const hw hW_pos hk hkn]
  constructor
  · rintro ⟨hmod, _, _, hG, _⟩
    exact ⟨hG, hmod⟩
  · rintro ⟨hG, hmod⟩
    refine ⟨hmod, 1, one_pos, hG, fun u v huv ↦ ?_⟩
    exact WeightedGraph.simpleGraphWeight_of_adj (hG ▸ (top_adj u v).mpr huv)

private lemma sum_sub_q_mul_sub_q_add_one {V : Type*} [Fintype V] {k : ℕ}
    {X : Fin k → Finset V} (hX : IsKPartition k X) (q : ℕ) :
    ∑ i : Fin k, (((X i).card : ℝ) - (q : ℝ)) * (((X i).card : ℝ) - ((q : ℝ) + 1)) =
      (∑ i : Fin k, ((X i).card : ℝ) ^ 2) - (2 * (q : ℝ) + 1) * (Fintype.card V : ℝ) +
        (k : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
  have hsumX : ∑ i : Fin k, ((X i).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hX.sum_card
  calc ∑ i : Fin k, (((X i).card : ℝ) - (q : ℝ)) * (((X i).card : ℝ) - ((q : ℝ) + 1))
      = ∑ i : Fin k, (((X i).card : ℝ) ^ 2 - (2 * (q : ℝ) + 1) * ((X i).card : ℝ) +
          (q : ℝ) * ((q : ℝ) + 1)) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin k, ((X i).card : ℝ) ^ 2) -
          (2 * (q : ℝ) + 1) * ∑ i : Fin k, ((X i).card : ℝ) +
          ∑ _i : Fin k, (q : ℝ) * ((q : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i : Fin k, ((X i).card : ℝ) ^ 2) - (2 * (q : ℝ) + 1) * (Fintype.card V : ℝ) +
          (k : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
          rw [hsumX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma kCut_eq_balanced_card_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ u v : V, u ≠ v → w u v = c) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {X : Fin k → Finset V} (hX : IsKPartition k X)
    (heq : kCutWeight G w X =
      kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w))
    (hG : G = ⊤) (ht : Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2) :
    ∀ i : Fin k, (X i).card = Fintype.card V / k ∨ (X i).card = Fintype.card V / k + 1 := by
  subst hG
  classical
  let q : ℕ := Fintype.card V / k
  let t : ℕ := Fintype.card V % k
  obtain ⟨P, hP, hPcard⟩ := exists_isKPartition_partSize (V := V) (by omega) hkn
  have hW : totalWeight (⊤ : SimpleGraph V) w =
      c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) :=
    totalWeight_eq_top_const hw fun _ _ h ↦ hconst _ _ h
  have hmod_mul : ((t : ℝ) * ((k : ℝ) - (t : ℝ))) =
      ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) := by
    have hkt : t * (k - t) = (k / 2) * (k - k / 2) := by
      dsimp only [t]
      rcases ht with h | h
      · rw [h]
      · rw [h]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show (m + m + 1) / 2 = m by omega, show (m + m) / 2 = m by omega]
        · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
            show 2 * m + 1 - (m + 1) = m by omega, show 2 * m + 1 - m = m + 1 by omega, mul_comm]
    have h1 : (t : ℝ) * ((k : ℝ) - (t : ℝ)) = ((t * (k - t) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ (by omega)).le]
    have h2 : ((k / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k / 2 : ℕ) : ℝ)) =
        (((k / 2) * (k - k / 2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.div_le_self k 2)]
    rw [h1, h2, hkt]
  have hP_cut : kCutWeight (⊤ : SimpleGraph V) w P = kCutWeight (⊤ : SimpleGraph V) w X := by
    have hcutBal := kCutWeight_balanced_top_const (V := V) hk2 hkn hc.le hP hPcard
    have hcutP_eq : kCutWeight (⊤ : SimpleGraph V) w P =
        kCutWeight (⊤ : SimpleGraph V) (constCompleteWeight c) P := by
      rw [kCutWeight_def, kCutWeight_def]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j hj ↦ ?_)
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [betweenWeight_eq_top_const hw (fun _ _ h ↦ hconst _ _ h) (hP.disjoint hij),
        betweenWeight_top_constCompleteWeight hc.le (hP.disjoint hij)]
    have htot_eq : totalWeight (⊤ : SimpleGraph V) w =
        totalWeight (⊤ : SimpleGraph V) (constCompleteWeight c) := by
      rw [hW, totalWeight_top_constCompleteWeight hc.le]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (hk2.trans hkn)
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hBal : kCutWeight (⊤ : SimpleGraph V) w P =
        kCutLowerBound k (Fintype.card V) (totalWeight (⊤ : SimpleGraph V) w)
          (avgWeightedDegree (⊤ : SimpleGraph V) w) := by
      rw [hcutP_eq, hcutBal, ← htot_eq, avgWeightedDegree_def]
      by_cases heven : Even k
      · rw [kCutLowerBound_even heven]
        obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
        have hk_r : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
        have hkm : ((k / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : k / 2 = m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm21_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
        rw [hkm] at hmod_mul
        have ht_sq : ((Fintype.card V % k : ℕ) : ℝ) *
            ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)) = (m : ℝ) ^ 2 := by
          change (t : ℝ) * ((k : ℝ) - (t : ℝ)) = _ at hmod_mul
          rw [hmod_mul, hk_r]; ring
        rw [ht_sq, hk_r]; field_simp; ring
      · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
        rw [kCutLowerBound_odd hodd]
        obtain ⟨m, hm⟩ := hodd
        have hk_r : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        have hkm : ((k / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : k / 2 = m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [hkm] at hmod_mul
        have ht_sq : ((Fintype.card V % k : ℕ) : ℝ) *
            ((k : ℝ) - ((Fintype.card V % k : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
          change (t : ℝ) * ((k : ℝ) - (t : ℝ)) = _ at hmod_mul
          rw [hmod_mul, hk_r]; ring
        rw [ht_sq, hk_r]; field_simp; ring
    exact hBal.trans heq.symm
  have hsum_sq : ∑ i : Fin k, ((X i).card : ℝ) ^ 2 = ∑ i : Fin k, ((P i).card : ℝ) ^ 2 := by
    have hX_cut := kCutWeight_eq_totalWeight_sub_sum_inducedWeight (⊤ : SimpleGraph V) w hX
    have hP_cut' := kCutWeight_eq_totalWeight_sub_sum_inducedWeight (⊤ : SimpleGraph V) w hP
    simp_rw [inducedWeight_eq_top_const hw fun _ _ h ↦ hconst _ _ h] at hX_cut hP_cut'
    have hsumX : ∑ i : Fin k, ((X i).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hX.sum_card
    have hsumP : ∑ i : Fin k, ((P i).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hP.sum_card
    have heq_ind : ∑ i : Fin k, c * (((X i).card : ℝ) * (((X i).card : ℝ) - 1) / 2) =
        ∑ i : Fin k, c * (((P i).card : ℝ) * (((P i).card : ℝ) - 1) / 2) := by linarith
    have heq_sum : ∑ i : Fin k, (((X i).card : ℝ) ^ 2 - ((X i).card : ℝ)) =
        ∑ i : Fin k, (((P i).card : ℝ) ^ 2 - ((P i).card : ℝ)) := by
      apply mul_left_cancel₀ (by positivity : c / 2 ≠ 0)
      calc (c / 2) * ∑ i : Fin k, (((X i).card : ℝ) ^ 2 - ((X i).card : ℝ))
          = ∑ i : Fin k, c * (((X i).card : ℝ) * (((X i).card : ℝ) - 1) / 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin k, c * (((P i).card : ℝ) * (((P i).card : ℝ) - 1) / 2) := heq_ind
        _ = (c / 2) * ∑ i : Fin k, (((P i).card : ℝ) ^ 2 - ((P i).card : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumX, hsumP] at heq_sum
    linarith
  have hsum_P_sq : ∑ i : Fin k, ((P i).card : ℝ) ^ 2 =
      (2 * (q : ℝ) + 1) * (Fintype.card V : ℝ) - (k : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
    have hsumP_int : ∑ i : Fin k, ((P i).card - q : ℤ) * ((P i).card - (q + 1) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hPcard i, partSize_def]
      change (((if i.val < t then q + 1 else q : ℕ) : ℤ) - q) *
        (((if i.val < t then q + 1 else q : ℕ) : ℤ) - (q + 1)) = 0
      split_ifs <;> push_cast <;> ring
    have hsumP_r : ∑ i : Fin k, (((P i).card : ℝ) - (q : ℝ)) * (((P i).card : ℝ) - ((q : ℝ) + 1)) =
        0 := by
      exact_mod_cast hsumP_int
    rw [sum_sub_q_mul_sub_q_add_one hP q] at hsumP_r
    linarith
  have hterm_nn : ∀ i : Fin k,
      (0 : ℤ) ≤ (((X i).card : ℤ) - (q : ℤ)) * (((X i).card : ℤ) - ((q : ℤ) + 1)) := fun i ↦ by
    rcases le_or_gt ((X i).card : ℤ) (q : ℤ) with _ | _
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hsum_X_zero : ∑ i : Fin k,
      (((X i).card : ℤ) - (q : ℤ)) * (((X i).card : ℤ) - ((q : ℤ) + 1)) = 0 := by
    have hzero_r : ∑ i : Fin k, (((X i).card : ℝ) - (q : ℝ)) * (((X i).card : ℝ) - ((q : ℝ) + 1)) =
        0 := by
      rw [sum_sub_q_mul_sub_q_add_one hX q, hsum_sq, hsum_P_sq]; ring
    exact_mod_cast hzero_r
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum_X_zero
  intro i
  have hi0 := mul_eq_zero.mp (heach i (Finset.mem_univ i))
  rcases hi0 with h | h <;> [left; right] <;> omega

private lemma top_const_balanced_induced_lt_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {c : ℝ} (hc : 0 < c)
    (hG : G = ⊤) (hconst : ∀ u v : V, u ≠ v → w u v = c)
    {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ Fintype.card V)
    (ht : Fintype.card V % k = k / 2 ∨ Fintype.card V % k = (k + 1) / 2)
    {S : Finset V} (hS : S.card = Fintype.card V / k ∨ S.card = Fintype.card V / k + 1) :
    inducedWeight G w S <
      totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w := by
  subst hG
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let q : ℕ := Fintype.card V / k
  let t : ℕ := Fintype.card V % k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have ht2 : 2 ≤ t := by dsimp only [t]; rcases ht with h | h <;> rw [h] <;> omega
  have hn_eq : (Fintype.card V : ℝ) = (k : ℝ) * (q : ℝ) + (t : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (Fintype.card V) k).symm
  have hW : totalWeight (⊤ : SimpleGraph V) w =
      c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) :=
    totalWeight_eq_top_const hw fun _ _ h ↦ hconst _ _ h
  have hΔ : maxWeightedDegree (⊤ : SimpleGraph V) w = c * ((Fintype.card V : ℝ) - 1) :=
    maxWeightedDegree_eq_top_const hw fun _ _ h ↦ hconst _ _ h
  have hindS : inducedWeight (⊤ : SimpleGraph V) w S ≤ c * ((q : ℝ) * ((q : ℝ) + 1) / 2) := by
    rw [inducedWeight_eq_top_const hw fun _ _ h ↦ hconst _ _ h]
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    rcases hS with h | h <;> rw [h] <;> push_cast <;> nlinarith
  have hstrict : c * ((q : ℝ) * ((q : ℝ) + 1) / 2) <
      totalWeight (⊤ : SimpleGraph V) w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree (⊤ : SimpleGraph V) w := by
    rw [hW, hΔ, ← sub_pos]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [show c * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * (c * ((Fintype.card V : ℝ) - 1)) -
        c * ((q : ℝ) * ((q : ℝ) + 1) / 2) =
        c * (((t : ℝ) - 1) * (2 * (k : ℝ) * (q : ℝ) + (k : ℝ) + (t : ℝ) - 1)) /
          (2 * (k : ℝ) ^ 2) by rw [hn_eq]; field_simp; ring]
    have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have ht2r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    have hfac_pos : 0 < 2 * (k : ℝ) * (q : ℝ) + (k : ℝ) + (t : ℝ) - 1 := by nlinarith
    exact div_pos (mul_pos hc (mul_pos ht1_pos hfac_pos)) (by positivity)
  exact hindS.trans_lt hstrict

/-- For `k ≥ 4`, if a finite graph `(G, w)` of order `n ≥ k` with `0 < w(G)` attains equality in
the general $k$-cut lower bound at a $k$-partition `X` while satisfying the global $k$-cut tightness
condition, then every part `X i` strictly satisfies the induced-weight upper bound. -/
theorem strict_induced_of_kCut_eq_lowerBound_of_four_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (hpos : 0 < totalWeight G w)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card V)
    (htight : ∀ Y : Fin k → Finset V, IsKPartition k Y →
      kCutWeight G w Y ≤
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w))
    {X : Fin k → Finset V} (hX : IsKPartition k X)
    (hcut : kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
      kCutWeight G w X) :
    ∀ i : Fin k, inducedWeight G w (X i) <
      totalWeight G w / (k : ℝ) ^ 2 +
        ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w := by
  obtain ⟨ht, c, hc, hG, hconst⟩ :=
    (kCut_tight_iff_complete_const hw hpos (by omega) hkn).mp htight
  have heq : kCutWeight G w X =
      kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) :=
    le_antisymm (htight X hX) hcut
  have hcards := kCut_eq_balanced_card_mem hw hc hconst (by omega) hkn hX heq hG ht
  intro i
  exact top_const_balanced_induced_lt_bound hw hc hG hconst hk hkn ht (hcards i)

/-- Every finite edge-weighted graph `(G, w)` of order `n ≥ k ≥ 4` with `0 < w(G)` that is tight
for the $k$-cut lower bound admits a $k$-partition satisfying the $k$-cut bound and strictly
satisfying the induced-weight upper bound on every part. -/
theorem exists_kPartition_strict_induced_of_kCut_tight_of_four_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (hpos : 0 < totalWeight G w)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card V)
    (htight : ∀ Y : Fin k → Finset V, IsKPartition k Y →
      kCutWeight G w Y ≤
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)) :
    ∃ X : Fin k → Finset V,
      IsKPartition k X ∧
        kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w) ≤
          kCutWeight G w X ∧
        ∀ i : Fin k, inducedWeight G w (X i) <
          totalWeight G w / (k : ℝ) ^ 2 +
            ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w := by
  obtain ⟨X, hmax⟩ := exists_isMaxKCut G w (by omega) hkn
  have hcut := hmax.kCutWeight_ge_lowerBound hw (by omega) hkn
  exact ⟨X, hmax.isKPartition, hcut,
    strict_induced_of_kCut_eq_lowerBound_of_four_le hw hpos hk hkn htight hmax.isKPartition hcut⟩

/-- For `k ≥ 4`, no finite edge-weighted graph `(G, w)` of order `n ≥ k` with `0 < w(G)` can make
both the $k$-cut lower bound and the induced-weight upper bound simultaneously tight. -/
theorem not_simultaneous_tight_of_four_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : IsEdgeWeight G w) (hpos : 0 < totalWeight G w)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card V) :
    ¬ ((∀ Y : Fin k → Finset V, IsKPartition k Y →
          kCutWeight G w Y ≤
            kCutLowerBound k (Fintype.card V) (totalWeight G w) (avgWeightedDegree G w)) ∧
        ∀ Y : Fin k → Finset V, IsKPartition k Y →
          ∃ i : Fin k,
            totalWeight G w / (k : ℝ) ^ 2 +
              ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) * maxWeightedDegree G w ≤
                inducedWeight G w (Y i)) := by
  rintro ⟨hcut_tight, hind_tight⟩
  obtain ⟨X, hX, _, hstrict⟩ :=
    exists_kPartition_strict_induced_of_kCut_tight_of_four_le hw hpos hk hkn hcut_tight
  obtain ⟨i, hi⟩ := hind_tight X hX
  exact (hstrict i).not_ge hi

/-- Concrete intended-domain witness for `k = 4` on `K_6`: every $4$-cut has weight at most the
$k$-cut lower bound (`13`), while an optimal balanced $4$-partition `({0, 1}, {2, 3}, {4}, {5})`
attains cut weight `13` and has all induced weights at most `1 < 45 / 32`. -/
theorem kPartition_fin6_k4_witness :
    let G : SimpleGraph (Fin 6) := ⊤
    let w := WeightedGraph.simpleGraphWeight G
    let X : Fin 4 → Finset (Fin 6) := ![{0, 1}, {2, 3}, {4}, {5}]
    IsEdgeWeight G w ∧ 0 < totalWeight G w ∧ IsKPartition 4 X ∧
      (∀ Y : Fin 4 → Finset (Fin 6), IsKPartition 4 Y →
        kCutWeight G w Y ≤
          kCutLowerBound 4 6 (totalWeight G w) (avgWeightedDegree G w)) ∧
      kCutLowerBound 4 6 (totalWeight G w) (avgWeightedDegree G w) ≤ kCutWeight G w X ∧
      ∀ i : Fin 4, inducedWeight G w (X i) <
        totalWeight G w / ((4 : ℕ) : ℝ) ^ 2 +
          (((4 : ℕ) : ℝ) - 1) / (2 * ((4 : ℕ) : ℝ) ^ 2) * maxWeightedDegree G w := by
  intro G w X
  have hw := isEdgeWeight_simpleGraphWeight G
  have hW : totalWeight G w = 15 := by
    dsimp only [G, w]; rw [totalWeight_top_simpleGraphWeight, Fintype.card_fin]; norm_num
  have havg : avgWeightedDegree G w = 5 := by
    dsimp only [G, w]; rw [avgWeightedDegree_top_simpleGraphWeight, Fintype.card_fin]; norm_num
  have hmax : maxWeightedDegree G w = 5 := by
    dsimp only [G, w]; rw [maxWeightedDegree_top_simpleGraphWeight, Fintype.card_fin]; norm_num
  have hlb : kCutLowerBound 4 6 (totalWeight G w) (avgWeightedDegree G w) = 13 := by
    rw [kCutLowerBound_even (by decide), hW, havg]; norm_num
  have hX : IsKPartition 4 X := by
    rw [isKPartition_iff_biUnion]
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · decide
  have he_pos : 0 < G.edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(0, 1), by simp [G]⟩
  have htight : ∀ Y : Fin 4 → Finset (Fin 6), IsKPartition 4 Y →
      kCutWeight G w Y ≤
        kCutLowerBound 4 6 (totalWeight G w) (avgWeightedDegree G w) := by
    have hiff := (kCut_unweighted_tight_iff_complete G (k := 4) (by decide) (by simp)
      he_pos).mpr ⟨rfl, Or.inl (by simp)⟩
    simpa [Fintype.card_fin, G, w] using hiff
  have hind : ∀ i : Fin 4, inducedWeight G w (X i) ≤ 1 := by
    intro i
    have hc : (X i).card ≤ 2 := by fin_cases i <;> decide
    dsimp only [G, w]
    rw [inducedWeight_top_simpleGraphWeight]
    have hcr : ((X i).card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith [show (0 : ℝ) ≤ ((X i).card : ℝ) by positivity]
  have hcut : kCutLowerBound 4 6 (totalWeight G w) (avgWeightedDegree G w) ≤
      kCutWeight G w X := by
    rw [hlb, kCutWeight_eq_totalWeight_sub_sum_inducedWeight G w hX, hW]
    have hsum2 : inducedWeight G w (X 0) + inducedWeight G w (X 1) +
        inducedWeight G w (X 2) + inducedWeight G w (X 3) ≤ 2 := by
      have hi0 : inducedWeight G w (X 0) ≤ 1 := hind 0
      have hi1 : inducedWeight G w (X 1) ≤ 1 := hind 1
      have hi2 : inducedWeight G w (X 2) = 0 := by
        change inducedWeight G w {4} = 0; simp
      have hi3 : inducedWeight G w (X 3) = 0 := by
        change inducedWeight G w {5} = 0; simp
      linarith
    rw [Fin.sum_univ_four]
    linarith
  refine ⟨hw, by linarith, hX, htight, hcut, fun i ↦ ?_⟩
  rw [hW, hmax]
  linarith [hind i]

end SimultaneousConjecture

end Papers.arxiv_2507_05827
