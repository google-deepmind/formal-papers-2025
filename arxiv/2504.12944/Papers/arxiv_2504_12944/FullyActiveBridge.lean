module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12944.FullyActiveDist
public import Papers.arxiv_2504_12944.LPAndIDDMP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fully-Active CTMDP to BO-DOP Bridge and Extreme Design Points

This module proves that the stationary average operational cost and failure rate of the
continuous-time DMP under `fullyActivePolicy P.copies` coincide with the closed-form `BO-DOP`
objectives (`stationaryAverageCost_fullyActive_op`, `stationaryAverageCost_fullyActive_fail`),
embeds any sub-design `d ≤ P.copies` under fully active maintenance into `IsIDDMPFeasible P kc`,
and formalizes the two single-objective extreme designs (`0` and `F-DOP`).

## Main declarations

* `Papers.arxiv_2504_12944.stationaryAverageCost_fullyActive_op`,
  `Papers.arxiv_2504_12944.stationaryAverageCost_fullyActive_fail`: stationary average cost
  identities equating the impulsive CTMDP under fully active maintenance to `bodopOpObjInt` and
  `bodopFailObjInt`.
* `Papers.arxiv_2504_12944.fullyActiveFreq`,
  `Papers.arxiv_2504_12944.isDMPFeasible_fullyActive`,
  `Papers.arxiv_2504_12944.bodmpBiObj_fullyActive`: LP feasibility and bi-objective equivalence.
* `Papers.arxiv_2504_12944.isIDDMPFeasible_lift_fullyActive`: embedding any knapsack-feasible
  sub-design `d ≤ P.copies` with its fully active policy into the `p-IDDMP` feasible region.
* `Papers.arxiv_2504_12944.isMinOn_bodopOpObjInt_zero`,
  `Papers.arxiv_2504_12944.isMinOn_fdopObj_iff_bodopFailObjInt`: extreme-point theorems for
  `BO-DOP` and `F-DOP`.

## Source correspondence

Corresponds to Section 3.2 and Section 3.3
(`\label{paper1:methodology:dop}`, Eqs. 14–15 and `F-DOP`) of `arXiv:2504.12944v2`
(`main_short.tex`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-- Under nondecreasing usage costs `Monotone P.usageCost`, the stationary average operational
cost of `fullyActivePolicy P.copies` equals `bodopOpObjInt P P.copies`. -/
theorem stationaryAverageCost_fullyActive_op {N : ℕ} (P : DMPParams N)
    (hc : Monotone P.usageCost) :
    ProbabilityTheory.stationaryAverageCost (fullyActiveStatDist P)
      (fun s ↦ opCostRate P s (FeasibleAction.fullyActive s)) =
      bodopOpObjInt P P.copies := by
  rw [ProbabilityTheory.stationaryAverageCost_def]
  simp_rw [opCostRate_def]
  have hsplit :
      (∑ s : DMPState P.copies,
        fullyActiveStatDist P s *
          (usageCostRate P (postDecision s (FeasibleAction.fullyActive s)) +
            repairCostRate P (postDecision s (FeasibleAction.fullyActive s)))) =
      (∑ w : DMPState P.copies, fullyActivePostStatDist P w * repairCostRate P w) +
      (∑ w : DMPState P.copies, fullyActivePostStatDist P w * usageCostRate P w) := by
    rw [sum_mul_fullyActiveStatDist_postDecision P
      (fun w ↦ usageCostRate P w + repairCostRate P w)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [hsplit, bodopOpObjInt_def]
  congr 1
  · rw [sum_postDecision_zero_eq_sum_healthyTuple
      (fun w ↦ fullyActivePostStatDist P w * repairCostRate P w)
      (fun _ hv ↦ by rw [fullyActivePostStatDist_of_not P hv, zero_mul])]
    simp_rw [repairCostRate_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let β : (j : Fin N) → Fin (P.copies j + 1) → ℝ := fun j k ↦
      binomFactor P j k.val * if j = i then ((P.copies j - k.val : ℕ) : ℝ) else 1
    have hterm : ∀ h : (j : Fin N) → Fin (P.copies j + 1),
        fullyActivePostStatDist P (healthyTupleState h) *
          (P.repairCost i * ((healthyTupleState h i).repairing : ℝ)) =
        P.repairCost i * ∏ j : Fin N, β j (h j) := fun h ↦ by
      rw [fullyActivePostStatDist_eq_prod P (healthyTupleState_damaged h)]
      simp only [healthyTupleState_healthy, healthyTupleState_repairing]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ β j (h j)) (Finset.mem_univ i)]
      have her :
          (∏ j ∈ Finset.univ.erase i, β j (h j)) =
            ∏ j ∈ Finset.univ.erase i, binomFactor P j (h j).val :=
        Finset.prod_congr rfl fun j hj ↦ by simp [β, Finset.ne_of_mem_erase hj]
      simp only [β, ↓reduceIte, her]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi_sum : (∑ k : Fin (P.copies i + 1), β i k) =
        (P.copies i : ℝ) * fullyActiveFailProb P i := by
      simp only [β, ↓reduceIte]
      exact sum_binomFactor_repairing P i
    have hj_sum : (∏ j ∈ Finset.univ.erase i, ∑ k : Fin (P.copies j + 1), β j k) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [β, Finset.ne_of_mem_erase hj, ↓reduceIte, mul_one]
      exact sum_binomFactor P j
    rw [hi_sum, hj_sum, mul_one]
    ring
  · rw [sum_postDecision_zero_eq_sum_healthyTuple
      (fun w ↦ fullyActivePostStatDist P w * usageCostRate P w)
      (fun _ hv ↦ by rw [fullyActivePostStatDist_of_not P hv, zero_mul])]
    have husage_decomp : ∀ h : (j : Fin N) → Fin (P.copies j + 1),
        usageCostRate P (healthyTupleState h) =
          ∑ i : Fin N, P.usageCost i *
            (if 0 < (h i).val then (1 : ℝ) else 0) *
            (∏ k ∈ Finset.univ.filter (· < i), if h k = 0 then (1 : ℝ) else 0) := fun h ↦ by
      rw [usageCostRate_def]
      simp only [healthyTupleState_healthy]
      split_ifs with hH
      · let i₀ := (Finset.univ.filter fun i : Fin N ↦ 0 < (h i).val).min' hH
        have hi₀_mem := Finset.min'_mem _ hH
        have hi₀_pos : 0 < (h i₀).val := (Finset.mem_filter.mp hi₀_mem).2
        have hinf :
            (Finset.univ.filter fun i : Fin N ↦ 0 < (h i).val).inf' hH P.usageCost =
              P.usageCost i₀ := by
          refine le_antisymm (Finset.inf'_le P.usageCost hi₀_mem) ?_
          rw [Finset.le_inf'_iff]
          exact fun j hj ↦ hc (Finset.min'_le _ j hj)
        rw [hinf, Finset.sum_eq_single i₀]
        · have hprod1 :
              (∏ k ∈ Finset.univ.filter (· < i₀), if h k = 0 then (1 : ℝ) else 0) = 1 := by
            refine Finset.prod_eq_one fun k hk ↦ ?_
            have hklt : k < i₀ := (Finset.mem_filter.mp hk).2
            have hk0 : h k = 0 := by
              by_contra hknz
              have hkpos : 0 < (h k).val := Nat.pos_of_ne_zero fun hv ↦ hknz (Fin.ext hv)
              exact not_lt_of_ge (Finset.min'_le _ k
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos⟩)) hklt
            simp [hk0]
          rw [hprod1, mul_one]
          simp [hi₀_pos]
        · intro i _ hne
          rcases lt_trichotomy i i₀ with hlt | rfl | hgt
          · have hi0 : ¬ 0 < (h i).val := fun hipos ↦
              not_lt_of_ge (Finset.min'_le _ i
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos⟩)) hlt
            simp [hi0]
          · exact absurd rfl hne
          · have hi₀_ne : h i₀ ≠ 0 := fun hz ↦ by simp [hz] at hi₀_pos
            have hzero :
                (∏ k ∈ Finset.univ.filter (· < i), if h k = 0 then (1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hgt⟩)
                (by simp [hi₀_ne])
            rw [hzero, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ _) hi
      · symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi0 : ¬ 0 < (h i).val := fun hipos ↦
          hH ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos⟩⟩
        simp [hi0]
    simp_rw [husage_decomp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let γ : (j : Fin N) → Fin (P.copies j + 1) → ℝ := fun j k ↦
      binomFactor P j k.val *
        if j < i then (if k = 0 then 1 else 0)
        else if j = i then (if 0 < k.val then 1 else 0)
        else 1
    have hterm : ∀ h : (j : Fin N) → Fin (P.copies j + 1),
        fullyActivePostStatDist P (healthyTupleState h) *
          (P.usageCost i * (if 0 < (h i).val then (1 : ℝ) else 0) *
            ∏ k ∈ Finset.univ.filter (· < i), if h k = 0 then (1 : ℝ) else 0) =
        P.usageCost i * ∏ j : Fin N, γ j (h j) := fun h ↦ by
      rw [fullyActivePostStatDist_eq_prod P (healthyTupleState_damaged h)]
      simp only [healthyTupleState_healthy]
      have hsplit_prod :
          (∏ j : Fin N, γ j (h j)) =
            (∏ j : Fin N, binomFactor P j (h j).val) *
            (∏ j : Fin N,
              if j < i then (if h j = 0 then (1 : ℝ) else 0)
              else if j = i then (if 0 < (h j).val then 1 else 0)
              else 1) := Finset.prod_mul_distrib
      have hind_prod :
          (∏ j : Fin N,
            if j < i then (if h j = 0 then (1 : ℝ) else 0)
            else if j = i then (if 0 < (h j).val then 1 else 0)
            else 1) =
          (if 0 < (h i).val then (1 : ℝ) else 0) *
            ∏ k ∈ Finset.univ.filter (· < i), if h k = 0 then (1 : ℝ) else 0 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· < i)]
          have h1 : Finset.filter (· < i) (Finset.univ.erase i) =
              Finset.filter (· < i) Finset.univ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨ne_of_lt hk, hk⟩⟩
          have h2 :
              (∏ x ∈ Finset.filter (fun x ↦ ¬ x < i) (Finset.univ.erase i),
                if x < i then if h x = 0 then (1 : ℝ) else 0
                else if x = i then if 0 < (h x).val then 1 else 0 else 1) = 1 := by
            refine Finset.prod_eq_one fun k hk ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
            simp [hk.1, hk.2]
          rw [h2, mul_one, h1]
          exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
      rw [hsplit_prod, hind_prod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum]
    have hprod_eval :
        (∏ j : Fin N, ∑ k : Fin (P.copies j + 1), γ j k) =
          (1 - fullyActiveFailProb P i ^ P.copies i) *
            ∏ k ∈ Finset.univ.filter (· < i), fullyActiveFailProb P k ^ P.copies k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hi_γ : ∀ k : Fin (P.copies i + 1),
            γ i k = binomFactor P i k.val * if 0 < k.val then 1 else 0 := fun k ↦ by simp [γ]
        simp_rw [hi_γ]
        have hsum1 := sum_binomFactor P i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (P.copies i + 1)))] at hsum1 ⊢
        have h0_a : binomFactor P i (0 : Fin (P.copies i + 1)).val =
            fullyActiveFailProb P i ^ P.copies i := by
          simp [binomFactor_def]
        have h0_b : binomFactor P i (0 : Fin (P.copies i + 1)).val *
            (if 0 < (0 : Fin (P.copies i + 1)).val then (1 : ℝ) else 0) = 0 := by
          simp
        have herase_eq :
            (∑ x ∈ Finset.univ.erase (0 : Fin (P.copies i + 1)),
              binomFactor P i x.val * if 0 < x.val then 1 else 0) =
            ∑ x ∈ Finset.univ.erase (0 : Fin (P.copies i + 1)), binomFactor P i x.val := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun hv ↦ hx0 (Fin.ext hv)
          simp [hxpos]
        rw [h0_b, zero_add, herase_eq]
        rw [h0_a] at hsum1
        linarith
      · rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (· < i)]
        have h1 : Finset.filter (· < i) (Finset.univ.erase i) =
            Finset.filter (· < i) Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨ne_of_lt hk, hk⟩⟩
        have h2 :
            (∏ j ∈ Finset.filter (fun x ↦ ¬ x < i) (Finset.univ.erase i),
              ∑ k : Fin (P.copies j + 1), γ j k) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have hjγ : ∀ k : Fin (P.copies j + 1), γ j k = binomFactor P j k.val := fun k ↦ by
            simp [γ, hj.1, hj.2]
          simp_rw [hjγ]
          exact sum_binomFactor P j
        rw [h2, mul_one, h1]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt : j < i := (Finset.mem_filter.mp hj).2
        rw [Finset.sum_eq_single (0 : Fin (P.copies j + 1))]
        · simp [γ, hjlt, binomFactor_def]
        · intro k _ hk0
          simp [γ, hjlt, hk0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    rw [hprod_eval]
    ring

/-- The stationary average failure cost of `fullyActivePolicy P.copies` equals
`bodopFailObjInt P P.copies`. -/
theorem stationaryAverageCost_fullyActive_fail {N : ℕ} (P : DMPParams N) :
    ProbabilityTheory.stationaryAverageCost (fullyActiveStatDist P)
      (fun s ↦ failCostRate P s (FeasibleAction.fullyActive s)) =
      bodopFailObjInt P P.copies := by
  rw [ProbabilityTheory.stationaryAverageCost_def]
  have hinv : ∀ s : DMPState P.copies,
      failCostRate P s (FeasibleAction.fullyActive s) =
        failCostRate P (postDecision s (FeasibleAction.fullyActive s))
          (FeasibleAction.zero _) := fun s ↦ by
    simp [failCostRate_def]
  simp_rw [hinv]
  rw [sum_mul_fullyActiveStatDist_postDecision P (fun w ↦ failCostRate P w (FeasibleAction.zero w)),
    sum_postDecision_zero_eq_sum_healthyTuple
      (fun w ↦ fullyActivePostStatDist P w * failCostRate P w (FeasibleAction.zero w))
      (fun _ hv ↦ by rw [fullyActivePostStatDist_of_not P hv, zero_mul])]
  rw [Finset.sum_eq_single (fun _ ↦ 0), bodopFailObjInt_def]
  · rw [fullyActivePostStatDist_eq_prod P (healthyTupleState_damaged _), failCostRate_def]
    simp [healthyTupleState_healthy, binomFactor_def]
  · intro h _ hne
    have hex : ¬ ∀ i : Fin N, (postDecision (healthyTupleState h)
        (FeasibleAction.zero _) i).healthy = 0 := fun hall ↦
      hne (funext fun i ↦ Fin.ext (by simpa [healthyTupleState_healthy] using hall i))
    rw [failCostRate_def, ite_eq_right_iff.mpr fun hall ↦ absurd hall hex, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- LP state-action frequency induced by `fullyActivePolicy P.copies` and
`fullyActiveStatDist P`. -/
noncomputable def fullyActiveFreq {N : ℕ} (P : DMPParams N) : StateActionFreq P :=
  policyStateActionFreq (fullyActivePolicy P.copies) (fullyActiveStatDist P)

/-- Definitional equality for `fullyActiveFreq`. -/
lemma fullyActiveFreq_def {N : ℕ} (P : DMPParams N) :
    fullyActiveFreq P =
      policyStateActionFreq (fullyActivePolicy P.copies) (fullyActiveStatDist P) := by
  rfl

/-- `fullyActiveFreq P` is feasible for the `BO-DMP` linear program. -/
theorem isDMPFeasible_fullyActive {N : ℕ} (P : DMPParams N) :
    IsDMPFeasible P (fullyActiveFreq P) :=
  (isCTMCGlobalBalance_dmpGenerator_iff P (fullyActivePolicy P.copies)
    (fullyActiveStatDist P)).mp (isCTMCGlobalBalance_fullyActiveStatDist P)

/-- `bodmpOpObj` evaluated at `fullyActiveFreq P` equals `bodopOpObjInt P P.copies` whenever usage
costs are nondecreasing. -/
theorem bodmpOpObj_fullyActive {N : ℕ} (P : DMPParams N) (hc : Monotone P.usageCost) :
    bodmpOpObj P (fullyActiveFreq P) = bodopOpObjInt P P.copies := by
  rw [fullyActiveFreq_def, bodmpOpObj_policyStateActionFreq]
  simp_rw [fullyActivePolicy_apply]
  exact stationaryAverageCost_fullyActive_op P hc

/-- `bodmpFailObj` evaluated at `fullyActiveFreq P` equals `bodopFailObjInt P P.copies`. -/
theorem bodmpFailObj_fullyActive {N : ℕ} (P : DMPParams N) :
    bodmpFailObj P (fullyActiveFreq P) = bodopFailObjInt P P.copies := by
  rw [fullyActiveFreq_def, bodmpFailObj_policyStateActionFreq]
  simp_rw [fullyActivePolicy_apply]
  exact stationaryAverageCost_fullyActive_fail P

/-- Bi-objective `BO-DMP` value of `fullyActiveFreq P` matches `bodopBiObjInt P P.copies`. -/
theorem bodmpBiObj_fullyActive {N : ℕ} (P : DMPParams N) (hc : Monotone P.usageCost) :
    bodmpBiObj P (fullyActiveFreq P) = bodopBiObjInt P P.copies := by
  rw [bodmpBiObj_def, bodopBiObjInt_def, bodmpOpObj_fullyActive P hc, bodmpFailObj_fullyActive P]

/-- `IsDOPSymmetryBroken` and `BinaryDesign.IsSymmetryBroken` define identical predicates. -/
theorem isDOPSymmetryBroken_iff_binaryDesign {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) :
    IsDOPSymmetryBroken x ↔ BinaryDesign.IsSymmetryBroken x := by
  rw [isDOPSymmetryBroken_iff, BinaryDesign.isSymmetryBroken_iff]

/-- `dopCopyCount x` coincides pointwise with `BinaryDesign.copyCount x`. -/
theorem dopCopyCount_eq_copyCount {N : ℕ} {M : Fin N → ℕ} (x : BinaryDesign M) :
    dopCopyCount x = x.copyCount := by
  funext i
  rw [dopCopyCount_apply, BinaryDesign.copyCount_def]

/-- Replace the copy-count capacities of `P` with a sub-design `d : Fin N → ℕ`, retaining all
failure rates, repair rates, usage costs, and repair costs. -/
abbrev DMPParams.withCopies {N : ℕ} (P : DMPParams N) (d : Fin N → ℕ) : DMPParams N where
  copies := d
  failRate := P.failRate
  repairRate := P.repairRate
  usageCost := P.usageCost
  repairCost := P.repairCost
  failRate_pos := P.failRate_pos
  repairRate_pos := P.repairRate_pos

/-- Lifting the fully active frequency of any knapsack-feasible sub-design `d ≤ P.copies` (i.e., a
critical-component policy repairing copies `0 .. d i - 1` and neglecting `P.copies i - d i`
copies) yields a feasible `p-IDDMP` solution with `BO-DMP` objectives equal to
`bodopBiObjInt P d`. -/
theorem isIDDMPFeasible_lift_fullyActive {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    {d : Fin N → ℕ} (hd : ∀ i, d i ≤ P.copies i) (hkc : kc.Satisfies d)
    (hc : Monotone P.usageCost) :
    let πLift := liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd
      (fullyActiveFreq (P.withCopies d))
    IsIDDMPFeasible P kc πLift (dopCanonicalBin (M := P.copies) d) ∧
      bodmpBiObj P πLift = bodopBiObjInt P d := by
  intro πLift
  have hFeas₁ : IsDMPFeasible (P.withCopies d) (fullyActiveFreq (P.withCopies d)) :=
    isDMPFeasible_fullyActive (P.withCopies d)
  have hLiftFeas : IsDMPFeasible P πLift :=
    isDMPFeasible_liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd rfl rfl hFeas₁
  have hBi : bodmpBiObj P πLift = bodopBiObjInt P d := by
    rw [show πLift = liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd
      (fullyActiveFreq (P.withCopies d)) from rfl,
      bodmpBiObj_liftStateActionFreq (P₁ := P.withCopies d) (P₂ := P) hd rfl rfl,
      bodmpBiObj_fullyActive (P.withCopies d) hc]
    simp [bodopBiObjInt_def, bodopOpObjInt_def, bodopFailObjInt_def, fullyActiveFailProb_def]
  refine ⟨?_, hBi⟩
  rw [isIDDMPFeasible_iff]
  refine ⟨hLiftFeas, ?_, ?_, fun i j ↦ ?_⟩
  · rwa [← dopCopyCount_eq_copyCount, dopCopyCount_dopCanonicalBin hd]
  · rw [← isDOPSymmetryBroken_iff_binaryDesign]
    exact isDOPSymmetryBroken_dopCanonicalBin d
  · by_cases hxj : dopCanonicalBin (M := P.copies) d i j = true
    · exact iddmp_link_of_eq_true hLiftFeas hxj
    · have hxf : dopCanonicalBin (M := P.copies) d i j = false := Bool.eq_false_iff.mpr hxj
      rw [hxf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : d i ≤ j.val := by
        rw [dopCanonicalBin_apply, decide_eq_false_iff_not, not_lt] at hxf
        exact hxf
      refine le_of_eq (Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_)
      have hdam := (Finset.mem_filter.mp ha₂).2
      dsimp only [πLift]
      rw [liftStateActionFreq_def]
      split_ifs with hs₂ ha_un
      · exfalso
        have h1 : P.copies i - d i ≤ (s₂ i).damaged := hs₂ i
        have h2 : a₂.start i ≤ (s₂ i).damaged - (P.copies i - d i) := by
          have := ha_un i
          simpa [unembedDMPState_def] using this
        have hpd : (postDecision s₂ a₂ i).damaged = (s₂ i).damaged - a₂.start i := by
          simp [postDecision_damaged]
        have hdi : d i ≤ P.copies i := hd i
        omega
      · rfl
      · rfl

/-- The empty design `0` achieves zero `BO-DOP` operational cost (`g^o_DOP(0) = 0`) and failure
probability `1`. -/
@[simp] lemma bodopOpObjInt_zero {N : ℕ} (P : DMPParams N) :
    bodopOpObjInt P (fun _ ↦ 0) = 0 := by
  simp [bodopOpObjInt_def]

@[simp] lemma bodopFailObjInt_zero {N : ℕ} (P : DMPParams N) :
    bodopFailObjInt P (fun _ ↦ 0) = 1 := by
  simp [bodopFailObjInt_def]

@[simp] lemma fdopObj_zero {N : ℕ} (P : DMPParams N) :
    fdopObj P (fun _ ↦ 0) = 0 := by
  simp [fdopObj_def]

/-- Under nonnegative usage and repair cost rates, `bodopOpObjInt` is always nonnegative. -/
lemma bodopOpObjInt_nonneg {N : ℕ} (P : DMPParams N)
    (hc : ∀ i, 0 ≤ P.usageCost i) (hr : ∀ i, 0 ≤ P.repairCost i) (x : Fin N → ℕ) :
    0 ≤ bodopOpObjInt P x := by
  rw [bodopOpObjInt_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hr i) (le_of_lt (fullyActiveFailProb_pos P i)))
      (Nat.cast_nonneg _)
  · refine mul_nonneg (mul_nonneg (hc i) ?_)
      (Finset.prod_nonneg fun k _ ↦ pow_nonneg (le_of_lt (fullyActiveFailProb_pos P k)) _)
    rw [sub_nonneg]
    exact pow_le_one₀ (le_of_lt (fullyActiveFailProb_pos P i))
      (le_of_lt (fullyActiveFailProb_lt_one P i))

/-- The empty design `0` minimizes `bodopOpObjInt P` over any knapsack-feasible set containing
`0`. -/
theorem isMinOn_bodopOpObjInt_zero {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (hc : ∀ i, 0 ≤ P.usageCost i) (hr : ∀ i, 0 ≤ P.repairCost i) :
    IsMinOn (bodopOpObjInt P) {x | kc.Satisfies x} (fun _ ↦ 0) := by
  rw [isMinOn_iff]
  intro x _
  rw [bodopOpObjInt_zero]
  exact bodopOpObjInt_nonneg P hc hr x

/-- Minimizing `fdopObj P` (`\sum_i \log(q_i) x_i`) over any constraint set `S` is equivalent to
minimizing `bodopFailObjInt P`. -/
theorem isMinOn_fdopObj_iff_bodopFailObjInt {N : ℕ} (P : DMPParams N) (S : Set (Fin N → ℕ))
    (x : Fin N → ℕ) :
    IsMinOn (fdopObj P) S x ↔ IsMinOn (bodopFailObjInt P) S x := by
  simp only [isMinOn_iff, fdopObj_le_iff]

end Papers.arxiv_2504_12944
