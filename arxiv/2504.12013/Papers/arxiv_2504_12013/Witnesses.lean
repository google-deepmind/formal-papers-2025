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

public import Papers.arxiv_2504_12013.FlowRefinement
public import Papers.arxiv_2504_12013.JetAfterburner
public import Papers.arxiv_2504_12013.MatchingAndCoarsening

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses for `arxiv-2504.12013`

This module provides unconditional, concrete, non-degenerate intended-domain witnesses verifying
joint satisfiability of the hypotheses of all main theorems across Sections 2–5 of
Krause–Gottesbüren–Maas, *Deterministic Parallel High-Quality Hypergraph Partitioning*
(`arXiv:2504.12013`), together with concrete sharpness witnesses for the multi-pin heavy-edge
rating bugfix (`main.tex:669-670`) and rebalancing deadzone behavior (`main.tex:499`).

## Main results

- `Papers.«arxiv-2504.12013».witness_jet_afterburner_nontrivial`: concrete 6-vertex, 3-hyperedge
  multi-pin weighted hypergraph with 3-way partition witnessing `Hypergraph-Afterburner`
  exactness, positive recomputed gain, and strict connectivity-metric improvement.
- `Papers.«arxiv-2504.12013».witness_rebalancing_deadzone_and_sharpness`: concrete overloaded
  block witnessing both deadzone landing under small-weight vertices and deadzone overshoot when
  the final moved vertex exceeds the deadzone size (`main.tex:499`).
- `Papers.«arxiv-2504.12013».witness_lawler_distinct_extremal_minCuts`: concrete 4-vertex
  multi-pin hypergraph with two distinct minimum `S`-`T` cuts (`Xmin ⊂ Xmax`) witnessing strict
  separation between inclusion-minimal and inclusion-maximal Lawler min-cuts (`main.tex:585-591`).
- `Papers.«arxiv-2504.12013».witness_kway_matching_improvement`: concrete 6-vertex, 4-way
  partition with a size-2 quotient-graph matching witnessing strict additive `(λ - 1)`
  improvement and balance preservation (`main.tex:640-642`).
- `Papers.«arxiv-2504.12013».witness_heavyEdgeRating_argmax_inversion`: concrete 5-vertex
  multi-pin hypergraph where the buggy per-pin rating reverses the optimal cluster choice
  relative to the fixed heavy-edge rating (`main.tex:662, 669-670`).
- `Papers.«arxiv-2504.12013».witness_swap_resolution`: concrete swap pair merged into the heavier
  cluster with swap-freedom verified (`main.tex:718-726`).
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset

/-! ### Witness 1: Multi-pin Weighted Hypergraph & Jet Afterburner (`main.tex:265, 417-447`) -/

/-- Non-degenerate 6-vertex, 3-hyperedge weighted hypergraph with 3-pin and 4-pin hyperedges and
non-unit vertex/edge weights. -/
def sampleHypergraph : WeightedHypergraph (Fin 6) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3, 4}
    | 2 => {3, 4, 5}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h
  vertexWeight
    | 0 => 2
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | 4 => 2
    | 5 => 5
  edgeWeight
    | 0 => 3
    | 1 => 5
    | 2 => 2

/-- Initial 3-way partition of `sampleHypergraph`: blocks `{0, 3}`, `{1, 2}`, `{4, 5}`. -/
def samplePartition3 : Fin 6 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 2
  | 5 => 2

/-- Target block assignment moving vertex `0` to block `1` and vertex `3` to block `2`. -/
def sampleTarget3 : Fin 6 → Fin 3
  | 0 => 1
  | 3 => 2
  | v => samplePartition3 v

private theorem sample_connSet_eq {π : Fin 6 → Fin 3} {e : Fin 3} {S : Finset (Fin 3)}
    (h : ∀ i : Fin 3, (∃ v ∈ sampleHypergraph.inc e, π v = i) ↔ i ∈ S) :
    sampleHypergraph.connectivity π e = #S := by
  rw [sampleHypergraph.connectivity_eq_card]
  congr 1
  ext i
  rw [sampleHypergraph.mem_connectivitySet_iff_exists]
  exact h i

/-- Unconditional intended-domain witness for Sections 2 and 3.2: on `sampleHypergraph` with
3-pin and 4-pin hyperedges, `Hypergraph-Afterburner` matches sequential simulation, keeps both
improving moves `[0, 3]`, and reduces `(λ - 1)` strictly from `15` to `5`. -/
theorem witness_jet_afterburner_nontrivial :
    let order : List (Fin 6) := [0, 3]
    order.Nodup ∧
      sampleHypergraph.hypergraphAfterburner samplePartition3 sampleTarget3 order =
        sampleHypergraph.seqAfterburner samplePartition3 sampleTarget3 order ∧
      sampleHypergraph.hypergraphAfterburner samplePartition3 sampleTarget3 order = [0, 3] ∧
      sampleHypergraph.connectivityMetric samplePartition3 = 15 ∧
      sampleHypergraph.connectivityMetric
        (WeightedHypergraph.applyMoveList samplePartition3 sampleTarget3 order) = 5 := by
  have hnd : ([0, 3] : List (Fin 6)).Nodup := by decide
  have hm0 : sampleHypergraph.connectivityMetric samplePartition3 = 15 := by
    rw [sampleHypergraph.connectivityMetric_eq_sum]
    change ∑ e : Fin 3, (sampleHypergraph.connectivity samplePartition3 e - 1) *
        sampleHypergraph.edgeWeight e = 15
    rw [Fin.sum_univ_three]
    have hc0 : sampleHypergraph.connectivity samplePartition3 0 = 2 := by
      have := sample_connSet_eq (π := samplePartition3) (e := 0) (S := {0, 1}) fun i ↦ by
        fin_cases i <;> decide
      simpa using this
    have hc1 : sampleHypergraph.connectivity samplePartition3 1 = 3 := by
      have := sample_connSet_eq (π := samplePartition3) (e := 1) (S := {0, 1, 2}) fun i ↦ by
        fin_cases i <;> decide
      simpa using this
    have hc2 : sampleHypergraph.connectivity samplePartition3 2 = 2 := by
      have := sample_connSet_eq (π := samplePartition3) (e := 2) (S := {0, 2}) fun i ↦ by
        fin_cases i <;> decide
      simpa using this
    rw [hc0, hc1, hc2]
    decide
  let π₁ := WeightedHypergraph.movePartition samplePartition3 0 1
  have hπ₁ : ∀ v : Fin 6, π₁ v = match v with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 2 := by
    intro v
    fin_cases v <;> simp [π₁, samplePartition3]
  have hm1 : sampleHypergraph.connectivityMetric π₁ = 12 := by
    rw [sampleHypergraph.connectivityMetric_eq_sum]
    change ∑ e : Fin 3, (sampleHypergraph.connectivity π₁ e - 1) *
        sampleHypergraph.edgeWeight e = 12
    rw [Fin.sum_univ_three]
    have hc0 : sampleHypergraph.connectivity π₁ 0 = 1 := by
      have := sample_connSet_eq (π := π₁) (e := 0) (S := {1}) fun i ↦ by
        simp only [hπ₁]; fin_cases i <;> decide
      simpa using this
    have hc1 : sampleHypergraph.connectivity π₁ 1 = 3 := by
      have := sample_connSet_eq (π := π₁) (e := 1) (S := {0, 1, 2}) fun i ↦ by
        simp only [hπ₁]; fin_cases i <;> decide
      simpa using this
    have hc2 : sampleHypergraph.connectivity π₁ 2 = 2 := by
      have := sample_connSet_eq (π := π₁) (e := 2) (S := {0, 2}) fun i ↦ by
        simp only [hπ₁]; fin_cases i <;> decide
      simpa using this
    rw [hc0, hc1, hc2]
    decide
  let π₂ := WeightedHypergraph.applyMoveList samplePartition3 sampleTarget3 [0, 3]
  have hπ₂_eq : π₂ = WeightedHypergraph.movePartition π₁ 3 2 := by
    simp [π₂, π₁, sampleTarget3]
  have hπ₂ : ∀ v : Fin 6, π₂ v = match v with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2 := by
    intro v
    rw [hπ₂_eq]
    fin_cases v <;> simp [hπ₁]
  have hm2 : sampleHypergraph.connectivityMetric π₂ = 5 := by
    rw [sampleHypergraph.connectivityMetric_eq_sum]
    change ∑ e : Fin 3, (sampleHypergraph.connectivity π₂ e - 1) *
        sampleHypergraph.edgeWeight e = 5
    rw [Fin.sum_univ_three]
    have hc0 : sampleHypergraph.connectivity π₂ 0 = 1 := by
      have := sample_connSet_eq (π := π₂) (e := 0) (S := {1}) fun i ↦ by
        simp only [hπ₂]; fin_cases i <;> decide
      simpa using this
    have hc1 : sampleHypergraph.connectivity π₂ 1 = 2 := by
      have := sample_connSet_eq (π := π₂) (e := 1) (S := {1, 2}) fun i ↦ by
        simp only [hπ₂]; fin_cases i <;> decide
      simpa using this
    have hc2 : sampleHypergraph.connectivity π₂ 2 = 1 := by
      have := sample_connSet_eq (π := π₂) (e := 2) (S := {2}) fun i ↦ by
        simp only [hπ₂]; fin_cases i <;> decide
      simpa using this
    rw [hc0, hc1, hc2]
    decide
  have heq_seq :=
    sampleHypergraph.hypergraphAfterburner_eq_seqAfterburner samplePartition3 sampleTarget3 hnd
  have hkeep : sampleHypergraph.seqAfterburner samplePartition3 sampleTarget3 [0, 3] = [0, 3] := by
    refine sampleHypergraph.seqAfterburner_eq_self_of_pos samplePartition3 sampleTarget3 ?_
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hg0 := sampleHypergraph.seqRecomputedGain_getElem samplePartition3 sampleTarget3 hnd
        (i := 0) (by decide)
      simp only [List.getElem_cons_zero, List.take_zero,
        WeightedHypergraph.applyMoveList_nil] at hg0
      rw [hg0, sampleHypergraph.moveGain_eq_sub_connectivityMetric]
      have ht0 : sampleTarget3 0 = 1 := rfl
      rw [ht0]
      change (sampleHypergraph.connectivityMetric samplePartition3 : ℤ) -
          (sampleHypergraph.connectivityMetric π₁ : ℤ) > 0
      omega
    · rcases List.mem_singleton.mp hv' with rfl
      have hg1 := sampleHypergraph.seqRecomputedGain_getElem samplePartition3 sampleTarget3 hnd
        (i := 1) (by decide)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_succ_cons,
        List.take_zero, WeightedHypergraph.applyMoveList_cons,
        WeightedHypergraph.applyMoveList_nil] at hg1
      rw [hg1, sampleHypergraph.moveGain_eq_sub_connectivityMetric]
      have ht0 : sampleTarget3 0 = 1 := rfl
      have ht3 : sampleTarget3 3 = 2 := rfl
      rw [ht0, ht3]
      change (sampleHypergraph.connectivityMetric π₁ : ℤ) -
          (sampleHypergraph.connectivityMetric (WeightedHypergraph.movePartition π₁ 3 2) : ℤ) > 0
      rw [← hπ₂_eq]
      omega
  exact ⟨hnd, heq_seq, heq_seq.trans hkeep, hm0, hm2⟩

/-! ### Witness 2: Rebalancing Deadzone Landing & Sharpness (`main.tex:493-501`) -/

/-- Simple 4-vertex hypergraph with vertex weights `[10, 4, 4, 2]` (total weight `20`) for
witnessing rebalancing balance restoration and deadzone behavior. -/
def rebalHypergraph : WeightedHypergraph (Fin 4) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := {0, 1, 2, 3}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h
  vertexWeight
    | 0 => 10
    | 1 => 4
    | 2 => 4
    | 3 => 2
  edgeWeight _ := 1

/-- Overloaded 2-way partition placing vertices `{0, 1, 2}` (weight `18`) in block `0` and `{3}`
(weight `2`) in block `1`, with `avgBlockWeight 2 = 10`, `ε = 0.5` (`L_max = 15`), and `d = 0.8`
(`deadzoneSize = 4`, `deadzoneThreshold = 11`). -/
def rebalPartition : Fin 4 → Fin 2
  | 3 => 1
  | _ => 0

/-- Unconditional intended-domain witness for Section 3.3:
(1) Moving eligible vertices `[1, 2]` (weight `4` each) from block `0` (`c = 18 > L_max = 15`)
    with `deadzoneSize = 4` (`ε = 0.5, d = 0.8`) restores balance (`18 - 4 = 14 ≤ 15`) and lands
    strictly inside the deadzone `(11, 15]`.
(2) Moving a heavy vertex `[0]` (weight `10 > deadzoneSize = 4`) restores balance (`18 - 10 = 8`)
    but drops strictly below `deadzoneThreshold = 11`, witnessing why `main.tex:499` states
    "usually within the deadzone". -/
theorem witness_rebalancing_deadzone_and_sharpness :
    let deficit := ⌈(rebalHypergraph.blockWeight rebalPartition 0 : ℝ) -
      rebalHypergraph.maxBlockWeight 2 (1 / 2)⌉₊
    let pSmall := selectMinimalPrefix rebalHypergraph.vertexWeight [1, 2] deficit
    let pHeavy := selectMinimalPrefix rebalHypergraph.vertexWeight [0] deficit
    rebalHypergraph.deadzoneThreshold 2 (1 / 2) (4 / 5) <
        (rebalHypergraph.setVertexWeight
          (rebalHypergraph.block rebalPartition 0 \ (([1, 2] : List (Fin 4)).take pSmall).toFinset)
          : ℝ) ∧
      (rebalHypergraph.setVertexWeight
        (rebalHypergraph.block rebalPartition 0 \ (([1, 2] : List (Fin 4)).take pSmall).toFinset)
        : ℝ) ≤ rebalHypergraph.maxBlockWeight 2 (1 / 2) ∧
      (rebalHypergraph.setVertexWeight
        (rebalHypergraph.block rebalPartition 0 \ (([0] : List (Fin 4)).take pHeavy).toFinset)
        : ℝ) < rebalHypergraph.deadzoneThreshold 2 (1 / 2) (4 / 5) := by
  have htotW : rebalHypergraph.totalVertexWeight = 20 := by
    rw [rebalHypergraph.totalVertexWeight_eq_sum]
    change ∑ v : Fin 4, rebalHypergraph.vertexWeight v = 20
    rw [Fin.sum_univ_four]
    rfl
  have havg : rebalHypergraph.avgBlockWeight 2 = 10 := by
    rw [rebalHypergraph.avgBlockWeight_eq_natCeil (by decide), htotW]
    norm_num
  have hblk0 : rebalHypergraph.block rebalPartition 0 = {0, 1, 2} := by
    ext v
    rw [rebalHypergraph.mem_block_iff]
    fin_cases v <;> decide
  have hbw0 : rebalHypergraph.blockWeight rebalPartition 0 = 18 := by
    rw [rebalHypergraph.blockWeight_eq_setVertexWeight, hblk0,
      rebalHypergraph.setVertexWeight_eq_sum]
    decide
  have hLmax : rebalHypergraph.maxBlockWeight 2 (1 / 2) = 15 := by
    rw [rebalHypergraph.maxBlockWeight_eq_add_mul, havg]
    norm_num
  have hdzThresh : rebalHypergraph.deadzoneThreshold 2 (1 / 2) (4 / 5) = 11 := by
    rw [rebalHypergraph.deadzoneThreshold_eq_avg_mul, havg]
    norm_num
  have hdef : ⌈(rebalHypergraph.blockWeight rebalPartition 0 : ℝ) -
      rebalHypergraph.maxBlockWeight 2 (1 / 2)⌉₊ = 3 := by
    rw [hbw0, hLmax]
    norm_num
  have hpS : selectMinimalPrefix rebalHypergraph.vertexWeight [1, 2] 3 = 1 := by
    have htot : 3 ≤ prefixWeight rebalHypergraph.vertexWeight [1, 2] 2 := by
      simp [rebalHypergraph]
    have hsp := selectMinimalPrefix_spec rebalHypergraph.vertexWeight [1, 2] 3 htot
    set p := selectMinimalPrefix rebalHypergraph.vertexWeight [1, 2] 3
    have hne0 : p ≠ 0 := by
      intro h0
      have hge := hsp.2.1
      rw [h0, prefixWeight_zero] at hge
      omega
    have hle1 : p ≤ 1 := by
      by_contra hgt
      have hlt := hsp.2.2 1 (by omega)
      simp [rebalHypergraph] at hlt
    omega
  have hpH : selectMinimalPrefix rebalHypergraph.vertexWeight [0] 3 = 1 := by
    have htot : 3 ≤ prefixWeight rebalHypergraph.vertexWeight [0] 1 := by
      simp [rebalHypergraph]
    have hsp := selectMinimalPrefix_spec rebalHypergraph.vertexWeight [0] 3 htot
    set p := selectMinimalPrefix rebalHypergraph.vertexWeight [0] 3
    have hne0 : p ≠ 0 := by
      intro h0
      have hge := hsp.2.1
      rw [h0, prefixWeight_zero] at hge
      omega
    have hle1 : p ≤ 1 := hsp.1
    omega
  have hwS : rebalHypergraph.setVertexWeight
      (rebalHypergraph.block rebalPartition 0 \ (([1, 2] : List (Fin 4)).take 1).toFinset) =
      14 := by
    rw [rebalHypergraph.setVertexWeight_eq_sum, hblk0]
    decide
  have hwH : rebalHypergraph.setVertexWeight
      (rebalHypergraph.block rebalPartition 0 \ (([0] : List (Fin 4)).take 1).toFinset) = 8 := by
    rw [rebalHypergraph.setVertexWeight_eq_sum, hblk0]
    decide
  dsimp only
  rw [hdef, hpS, hpH, hwS, hwH, hLmax, hdzThresh]
  norm_num

/-! ### Witness 3: Lawler Network with Distinct Minimal & Maximal Min-Cuts (`main.tex:585-591`) -/

/-- 4-vertex multi-pin hypergraph with hyperedges `{0, 1, 2}` (weight `1`), `{1, 2, 3}`
(weight `1`), `{0, 1}` (weight `3`), and `{2, 3}` (weight `1`): for `S = {0}` and `T = {3}`,
minimum `S`-`T` cut weight is `2`, achieved by BOTH `{0, 1}` and `{0, 1, 2}` (while `{0}` has
cut weight `4` and `{0, 2}` has cut weight `6`). -/
def flowWitnessHypergraph : WeightedHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {1, 2, 3}
    | 2 => {0, 1}
    | 3 => {2, 3}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h
  vertexWeight _ := 1
  edgeWeight
    | 0 => 1
    | 1 => 1
    | 2 => 3
    | 3 => 1

private theorem flowWitness_cut_val (Y : Finset (Fin 4)) :
    flowWitnessHypergraph.hypergraphCut Y =
      ∑ e : Fin 4,
        if (flowWitnessHypergraph.inc e ∩ Y).Nonempty ∧ (flowWitnessHypergraph.inc e \ Y).Nonempty
        then flowWitnessHypergraph.edgeWeight e else 0 := by
  rw [flowWitnessHypergraph.hypergraphCut_eq_sum]
  change ∑ e ∈ Finset.univ with _, _ = _
  rw [Finset.sum_filter]

private theorem flowWitness_cut_ge_two {Y : Finset (Fin 4)}
    (hY : IsHypergraphSTCut flowWitnessHypergraph {0} {3} Y) :
    2 ≤ flowWitnessHypergraph.hypergraphCut Y := by
  rw [isHypergraphSTCut_iff] at hY
  have h0 : (0 : Fin 4) ∈ Y := hY.1 (by simp)
  have h3 : (3 : Fin 4) ∉ Y := fun hm ↦ (Finset.disjoint_left.mp hY.2.2 hm) (by simp)
  rw [flowWitness_cut_val]
  by_cases h1 : (1 : Fin 4) ∈ Y <;> by_cases h2 : (2 : Fin 4) ∈ Y
  · have hYeq : Y = {0, 1, 2} := by
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    rw [hYeq]; decide
  · have hYeq : Y = {0, 1} := by
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    rw [hYeq]; decide
  · have hYeq : Y = {0, 2} := by
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    rw [hYeq]; decide
  · have hYeq : Y = {0} := by
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    rw [hYeq]; decide

/-- Unconditional intended-domain witness for Section 4.1: on `flowWitnessHypergraph` with
`S = {0}` and `T = {3}`, both `{0, 1}` and `{0, 1, 2}` are minimum `S`-`T` hypergraph cuts of
weight `2`, so the projected inclusion-minimal Lawler min-cut `{0, 1}` is strictly contained in
the projected inclusion-maximal Lawler min-cut `{0, 1, 2}`. -/
theorem witness_lawler_distinct_extremal_minCuts :
    let S : Finset (Fin 4) := {0}
    let T : Finset (Fin 4) := {3}
    let Xmin := projLawlerCut flowWitnessHypergraph
      (minimalMinCut (lawlerNetwork flowWitnessHypergraph S T))
    let Xmax := projLawlerCut flowWitnessHypergraph
      (maximalMinCut (lawlerNetwork flowWitnessHypergraph S T))
    IsHypergraphMinSTCut flowWitnessHypergraph S T Xmin ∧
      IsHypergraphMinSTCut flowWitnessHypergraph S T Xmax ∧
      Xmin = {0, 1} ∧ Xmax = {0, 1, 2} ∧ Xmin ⊂ Xmax := by
  have hS : ({0} : Finset (Fin 4)) ⊆ flowWitnessHypergraph.verts := Finset.subset_univ _
  have hST : Disjoint ({0} : Finset (Fin 4)) {3} := by decide
  have hmin_spec := lawler_proj_minimalMinCut_is_minimal flowWitnessHypergraph hS hST
  have hmax_spec := lawler_proj_maximalMinCut_is_maximal flowWitnessHypergraph hS hST
  have hcut01_val : flowWitnessHypergraph.hypergraphCut ({0, 1} : Finset (Fin 4)) = 2 := by
    rw [flowWitness_cut_val]; decide
  have hcut012_val : flowWitnessHypergraph.hypergraphCut ({0, 1, 2} : Finset (Fin 4)) = 2 := by
    rw [flowWitness_cut_val]; decide
  have hcut01 : IsHypergraphMinSTCut flowWitnessHypergraph {0} {3} {0, 1} := by
    rw [isHypergraphMinSTCut_iff]
    refine ⟨(isHypergraphSTCut_iff _ _ _ _).mpr ⟨by decide, Finset.subset_univ _, by decide⟩,
      fun Y hY ↦ ?_⟩
    rw [hcut01_val]
    exact flowWitness_cut_ge_two hY
  have hcut012 : IsHypergraphMinSTCut flowWitnessHypergraph {0} {3} {0, 1, 2} := by
    rw [isHypergraphMinSTCut_iff]
    refine ⟨(isHypergraphSTCut_iff _ _ _ _).mpr ⟨by decide, Finset.subset_univ _, by decide⟩,
      fun Y hY ↦ ?_⟩
    rw [hcut012_val]
    exact flowWitness_cut_ge_two hY
  set Xmin := projLawlerCut flowWitnessHypergraph
    (minimalMinCut (lawlerNetwork flowWitnessHypergraph {0} {3}))
  set Xmax := projLawlerCut flowWitnessHypergraph
    (maximalMinCut (lawlerNetwork flowWitnessHypergraph {0} {3}))
  have hXmin_sub : Xmin ⊆ {0, 1} := hmin_spec.2 {0, 1} hcut01
  have hXmin_sup : ({0, 1} : Finset (Fin 4)) ⊆ Xmin := by
    have hmin_un := (isHypergraphMinSTCut_iff _ _ _ _).mp hmin_spec.1
    have hst := (isHypergraphSTCut_iff _ _ _ _).mp hmin_un.1
    have hle := hmin_un.2 {0, 1} ((isHypergraphMinSTCut_iff _ _ _ _).mp hcut01).1
    have h0mem : (0 : Fin 4) ∈ Xmin := hst.1 (by simp)
    have h1mem : (1 : Fin 4) ∈ Xmin := by
      by_contra h1
      have hge3 : 3 ≤ flowWitnessHypergraph.hypergraphCut Xmin := by
        rw [flowWitnessHypergraph.hypergraphCut_eq_sum]
        have hmem2 : (2 : Fin 4) ∈ flowWitnessHypergraph.edges.filter
            (fun e ↦ (flowWitnessHypergraph.inc e ∩ Xmin).Nonempty ∧
              (flowWitnessHypergraph.inc e \ Xmin).Nonempty) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
          · exact Finset.mem_inter.mpr ⟨by decide, h0mem⟩
          · exact Finset.mem_sdiff.mpr ⟨by decide, h1⟩
        have hsing := Finset.single_le_sum (f := flowWitnessHypergraph.edgeWeight)
          (fun _ _ ↦ Nat.zero_le _) hmem2
        exact le_trans (by decide : 3 ≤ flowWitnessHypergraph.edgeWeight 2) hsing
      omega
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact h0mem
    · rw [Finset.mem_singleton.mp hv1]; exact h1mem
  have hXmin_eq : Xmin = {0, 1} := Finset.Subset.antisymm hXmin_sub hXmin_sup
  have hXmax_sup : ({0, 1, 2} : Finset (Fin 4)) ⊆ Xmax := hmax_spec.2 {0, 1, 2} hcut012
  have hXmax_sub : Xmax ⊆ {0, 1, 2} := by
    have hmax_st := (isHypergraphSTCut_iff _ _ _ _).mp
      ((isHypergraphMinSTCut_iff _ _ _ _).mp hmax_spec.1).1
    have h3not : (3 : Fin 4) ∉ Xmax := fun hm ↦ (Finset.disjoint_left.mp hmax_st.2.2 hm) (by simp)
    intro v hv
    fin_cases v
    · decide
    · decide
    · decide
    · exact absurd hv h3not
  have hXmax_eq : Xmax = {0, 1, 2} := Finset.Subset.antisymm hXmax_sub hXmax_sup
  refine ⟨hmin_spec.1, hmax_spec.1, hXmin_eq, hXmax_eq, ?_⟩
  change Xmin ⊂ Xmax
  rw [hXmin_eq, hXmax_eq]
  decide

/-! ### Witness 4: K-Way Quotient-Graph Matching Refinement (`main.tex:640-642`) -/

/-- 6-vertex, 2-hyperedge (3-pin) weighted hypergraph partitioned into `4` blocks, refined in
parallel on the size-2 matching `[(0, 1), (2, 3)]`. -/
def matchingHypergraph : WeightedHypergraph (Fin 6) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2}
    | 1 => {3, 4, 5}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h
  vertexWeight _ := 1
  edgeWeight
    | 0 => 4
    | 1 => 3

/-- Initial 4-way partition splitting `{0, 1, 2}` across blocks `0, 1` and `{3, 4, 5}` across
blocks `2, 3`. -/
def matchingInitPart : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3

/-- Local 2-way refinement sides collapsing `{0, 1, 2}` into block `1` and `{3, 4, 5}` into
block `3`. -/
def matchingLocalSides : Fin 4 × Fin 4 → Fin 6 → Bool
  | _, _ => false

private theorem match_connSet_eq {π : Fin 6 → Fin 4} {e : Fin 2} {S : Finset (Fin 4)}
    (h : ∀ i : Fin 4, (∃ v ∈ matchingHypergraph.inc e, π v = i) ↔ i ∈ S) :
    matchingHypergraph.connectivity π e = #S := by
  rw [matchingHypergraph.connectivity_eq_card]
  congr 1
  ext i
  rw [matchingHypergraph.mem_connectivitySet_iff_exists]
  exact h i

/-- Unconditional intended-domain witness for Section 4.2: the size-2 pair list
`M = [(0, 1), (2, 3)]` is a valid matching in `matchingHypergraph.quotientGraph matchingInitPart`,
parallel execution equals sequential execution, and global `(λ - 1)` drops strictly from `7` to
`0` by exact additivity (`4 + 3 = 7`). -/
theorem witness_kway_matching_improvement :
    let M : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
    IsBlockPairMatching M ∧
      (∀ p ∈ M, (matchingHypergraph.quotientGraph matchingInitPart).Adj p.1 p.2) ∧
      applyMatchingSeq matchingInitPart matchingLocalSides M =
        applyMatchingPar matchingInitPart matchingLocalSides M ∧
      matchingHypergraph.connectivityMetric matchingInitPart = 7 ∧
      matchingHypergraph.connectivityMetric
        (applyMatchingSeq matchingInitPart matchingLocalSides M) = 0 := by
  have hM : IsBlockPairMatching ([(0, 1), (2, 3)] : List (Fin 4 × Fin 4)) := by
    rw [isBlockPairMatching_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · decide
      · rcases List.mem_singleton.mp hp' with rfl; decide
    · exact List.Pairwise.cons
        (fun _ h ↦ by rcases List.mem_singleton.mp h with rfl; rw [pairDisjoint_iff]; decide)
        (List.pairwise_singleton _ _)
  have hinit : matchingHypergraph.connectivityMetric matchingInitPart = 7 := by
    rw [matchingHypergraph.connectivityMetric_eq_sum]
    change ∑ e : Fin 2, (matchingHypergraph.connectivity matchingInitPart e - 1) *
        matchingHypergraph.edgeWeight e = 7
    rw [Fin.sum_univ_two]
    have hc0 : matchingHypergraph.connectivity matchingInitPart 0 = 2 := by
      have := match_connSet_eq (π := matchingInitPart) (e := 0) (S := {0, 1}) fun i ↦ by
        fin_cases i <;> decide
      simpa using this
    have hc1 : matchingHypergraph.connectivity matchingInitPart 1 = 2 := by
      have := match_connSet_eq (π := matchingInitPart) (e := 1) (S := {2, 3}) fun i ↦ by
        fin_cases i <;> decide
      simpa using this
    rw [hc0, hc1]
    decide
  let πFinal := applyMatchingSeq matchingInitPart matchingLocalSides [(0, 1), (2, 3)]
  have hπFinal : ∀ v : Fin 6, πFinal v = match v with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 3 := by
    intro v
    simp only [πFinal, applyMatchingSeq_cons, applyMatchingSeq_nil]
    match v with
    | 0 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 0 = 1 := by
        rw [applyTwoWayPair_of_mem matchingInitPart 0 1 _ (Or.inl rfl)]; rfl
      rw [applyTwoWayPair_of_not_mem _ 2 3 _ (by rw [h1]; decide), h1]
    | 1 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 1 = 1 := by
        rw [applyTwoWayPair_of_mem matchingInitPart 0 1 _ (Or.inr rfl)]; rfl
      rw [applyTwoWayPair_of_not_mem _ 2 3 _ (by rw [h1]; decide), h1]
    | 2 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 2 = 1 := by
        rw [applyTwoWayPair_of_mem matchingInitPart 0 1 _ (Or.inr rfl)]; rfl
      rw [applyTwoWayPair_of_not_mem _ 2 3 _ (by rw [h1]; decide), h1]
    | 3 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 3 = 2 := by
        rw [applyTwoWayPair_of_not_mem matchingInitPart 0 1 _ (by decide)]; rfl
      rw [applyTwoWayPair_of_mem _ 2 3 _ (Or.inl h1)]; rfl
    | 4 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 4 = 3 := by
        rw [applyTwoWayPair_of_not_mem matchingInitPart 0 1 _ (by decide)]; rfl
      rw [applyTwoWayPair_of_mem _ 2 3 _ (Or.inr h1)]; rfl
    | 5 =>
      have h1 : applyTwoWayPair matchingInitPart 0 1 (matchingLocalSides (0, 1)) 5 = 3 := by
        rw [applyTwoWayPair_of_not_mem matchingInitPart 0 1 _ (by decide)]; rfl
      rw [applyTwoWayPair_of_mem _ 2 3 _ (Or.inr h1)]; rfl
  have hfinal : matchingHypergraph.connectivityMetric πFinal = 0 := by
    rw [matchingHypergraph.connectivityMetric_eq_sum]
    change ∑ e : Fin 2, (matchingHypergraph.connectivity πFinal e - 1) *
        matchingHypergraph.edgeWeight e = 0
    rw [Fin.sum_univ_two]
    have hc0 : matchingHypergraph.connectivity πFinal 0 = 1 := by
      have := match_connSet_eq (π := πFinal) (e := 0) (S := {1}) fun i ↦ by
        simp only [hπFinal]; fin_cases i <;> decide
      simpa using this
    have hc1 : matchingHypergraph.connectivity πFinal 1 = 1 := by
      have := match_connSet_eq (π := πFinal) (e := 1) (S := {3}) fun i ↦ by
        simp only [hπFinal]; fin_cases i <;> decide
      simpa using this
    rw [hc0, hc1]
    decide
  refine ⟨hM, ?_, applyMatchingSeq_eq_applyMatchingPar matchingInitPart matchingLocalSides hM,
    hinit, hfinal⟩
  intro p hp
  rw [matchingHypergraph.quotientGraph_adj_iff]
  rcases List.mem_cons.mp hp with rfl | hp'
  · refine ⟨by decide, 0, Finset.mem_univ _, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · exact Finset.mem_inter.mpr ⟨by decide, matchingHypergraph.mem_block_iff.mpr ⟨by decide, rfl⟩⟩
    · exact Finset.mem_inter.mpr ⟨by decide, matchingHypergraph.mem_block_iff.mpr ⟨by decide, rfl⟩⟩
  · rcases List.mem_singleton.mp hp' with rfl
    refine ⟨by decide, 1, Finset.mem_univ _, ⟨3, ?_⟩, ⟨4, ?_⟩⟩
    · exact Finset.mem_inter.mpr ⟨by decide, matchingHypergraph.mem_block_iff.mpr ⟨by decide, rfl⟩⟩
    · exact Finset.mem_inter.mpr ⟨by decide, matchingHypergraph.mem_block_iff.mpr ⟨by decide, rfl⟩⟩

/-! ### Witness 5: Multi-Pin Heavy-Edge Rating Argmax Inversion & Swap Prevention -/

/-- 5-vertex multi-pin hypergraph where vertex `0` shares a 4-pin hyperedge of weight `6` with
cluster `C₁ = {1, 2}` (2 pins in `C₁`) and a 2-pin edge of weight `3` with cluster `C₂ = {3}`
(1 pin in `C₂`): `r_fixed(0, C₁) = 6 / 3 = 2 < 3 = r_fixed(0, C₂)`, while
`r_buggy(0, C₁) = 12 / 3 = 4 > 3 = r_buggy(0, C₂)`, reversing the argmax cluster choice! -/
def ratingBugHypergraph : WeightedHypergraph (Fin 5) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2, 4}
    | 1 => {0, 3}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h
  vertexWeight _ := 1
  edgeWeight
    | 0 => 6
    | 1 => 3

/-- **Concrete argmax-inversion witness for the heavy-edge rating bugfix**
(`main.tex:662, 669-670`): the corrected heavy-edge rating strictly prefers cluster `{3}`
(`3 > 2`), whereas the buggy per-pin rating strictly prefers cluster `{1, 2}` (`4 > 3`). -/
theorem witness_heavyEdgeRating_argmax_inversion :
    ratingBugHypergraph.heavyEdgeRating 0 {1, 2} <
        ratingBugHypergraph.heavyEdgeRating 0 {3} ∧
      ratingBugHypergraph.buggyHeavyEdgeRating 0 {3} <
        ratingBugHypergraph.buggyHeavyEdgeRating 0 {1, 2} := by
  have hinc : ratingBugHypergraph.incNets 0 = Finset.univ := by
    ext e
    rw [ratingBugHypergraph.mem_incNets_iff]
    fin_cases e <;> decide
  have hs0 : ratingBugHypergraph.edgeSize 0 = 4 := by
    rw [ratingBugHypergraph.edgeSize_eq_card]; decide
  have hs1 : ratingBugHypergraph.edgeSize 1 = 2 := by
    rw [ratingBugHypergraph.edgeSize_eq_card]; decide
  have hfilt : (Finset.univ.filter fun e : Fin 2 ↦ 1 < ratingBugHypergraph.edgeSize e) =
      Finset.univ := by
    ext e
    fin_cases e
    · simp [hs0]
    · simp [hs1]
  have h1 : ratingBugHypergraph.heavyEdgeRating 0 {1, 2} = 2 := by
    rw [ratingBugHypergraph.heavyEdgeRating_eq_sum_filter, hinc, hfilt]
    have hset : (Finset.univ.filter fun e : Fin 2 ↦
        (ratingBugHypergraph.inc e ∩ ({1, 2} : Finset (Fin 5))).Nonempty) = {0} := by
      ext e; fin_cases e <;> decide
    rw [hset, Finset.sum_singleton, hs0]
    have hw0 : ratingBugHypergraph.edgeWeight 0 = 6 := rfl
    rw [hw0]
    norm_num
  have h2 : ratingBugHypergraph.heavyEdgeRating 0 {3} = 3 := by
    rw [ratingBugHypergraph.heavyEdgeRating_eq_sum_filter, hinc, hfilt]
    have hset : (Finset.univ.filter fun e : Fin 2 ↦
        (ratingBugHypergraph.inc e ∩ ({3} : Finset (Fin 5))).Nonempty) = {1} := by
      ext e; fin_cases e <;> decide
    rw [hset, Finset.sum_singleton, hs1]
    have hw1 : ratingBugHypergraph.edgeWeight 1 = 3 := rfl
    rw [hw1]
    norm_num
  have h3 : ratingBugHypergraph.buggyHeavyEdgeRating 0 {3} = 3 := by
    rw [ratingBugHypergraph.buggyHeavyEdgeRating_eq_sum_pins, hinc, hfilt, Fin.sum_univ_two]
    have hi0 : ratingBugHypergraph.inc 0 ∩ ({3} : Finset (Fin 5)) = ∅ := by decide
    have hi1 : ratingBugHypergraph.inc 1 ∩ ({3} : Finset (Fin 5)) = {3} := by decide
    have hw1 : ratingBugHypergraph.edgeWeight 1 = 3 := rfl
    rw [hi0, hi1, Finset.sum_empty, Finset.sum_singleton, zero_add, hs1, hw1]
    norm_num
  have h4 : ratingBugHypergraph.buggyHeavyEdgeRating 0 {1, 2} = 4 := by
    rw [ratingBugHypergraph.buggyHeavyEdgeRating_eq_sum_pins, hinc, hfilt, Fin.sum_univ_two]
    have hi0 : ratingBugHypergraph.inc 0 ∩ ({1, 2} : Finset (Fin 5)) = {1, 2} := by decide
    have hi1 : ratingBugHypergraph.inc 1 ∩ ({1, 2} : Finset (Fin 5)) = ∅ := by decide
    have hw0 : ratingBugHypergraph.edgeWeight 0 = 6 := rfl
    rw [hi0, hi1, Finset.sum_empty, add_zero, Finset.sum_pair (by decide), hs0, hw0]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

/-- Unconditional intended-domain witness for swap prevention (`main.tex:718-726`): given mutual
swap `T(0) = 1, T(1) = 0` with cluster weights `w(0) = 5 < w(1) = 9`, `resolveSwaps` redirects
both vertices to the heavier cluster `1` while leaving non-swapping vertex `2` untouched. -/
theorem witness_swap_resolution :
    let T : Fin 3 → Fin 3 := fun
      | 0 => 1
      | 1 => 0
      | 2 => 0
    let w : Fin 3 → ℕ := fun
      | 0 => 5
      | 1 => 9
      | 2 => 2
    resolveSwaps T w 0 = 1 ∧ resolveSwaps T w 1 = 1 ∧ resolveSwaps T w 2 = 0 ∧
      ∀ u v : Fin 3, u ≠ v → ¬ (resolveSwaps T w u = v ∧ resolveSwaps T w v = u) := by
  let T : Fin 3 → Fin 3 := fun
    | 0 => 1
    | 1 => 0
    | 2 => 0
  let w : Fin 3 → ℕ := fun
    | 0 => 5
    | 1 => 9
    | 2 => 2
  have hmerge := resolveSwaps_merges_swap T w (u := 0) (v := 1) (by decide) rfl rfl
  have h01 : resolveSwaps T w 0 = 1 := by
    rcases hmerge.2.1 with h0 | h1
    · have hw := hmerge.2.2.2
      rw [h0] at hw
      exact absurd hw (by decide)
    · exact h1
  have h11 : resolveSwaps T w 1 = 1 := hmerge.1.symm.trans h01
  have h20 : resolveSwaps T w 2 = 0 :=
    resolveSwaps_of_not_swap T w (u := 2) (by decide)
  exact ⟨h01, h11, h20, fun u v huv ↦ resolveSwaps_swapFree T w huv⟩

end Papers.arxiv_2504_12013
