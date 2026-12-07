module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Simon Camal, Arthur Lett,
   Guillaume Bontron, Jalal Kazempour, Georges Kariniotakis, "A Scenario-Spatial Decomposition
   Approach With a Performance Guarantee for the Combined Bidding of Cascaded Hydropower and
   Renewables", arXiv:2511.05418, https://arxiv.org/abs/2511.05418v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05418.AdmmExistence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Cascade Witness (`N = 2, T = 2, Ω = 2`)

Constructs an explicit, non-degenerate `CascadeVPP 2 2 2 (fun _ ↦ 2)` system with two
hydropower plants in series (unit hydraulic travel delays `\tau^{br}_1 = \tau^{tr}_1 = 1`),
two time steps, two scenarios with distinct probabilities and day-ahead prices, two operational
curve segments per plant, and nonzero renewable generation (`\hat{P}^W`, `\hat{P}^S`), and
verifies joint consistency of all standing, primal, decomposed, dual-balance, and CADMMB bound
hypotheses on this witness.

## Main declarations

- `witnessModel`, `witnessSchedule`, `witnessDual`: non-degenerate 2×2×2 cascade model,
  centralized feasible schedule, and pointwise dual-balanced multiplier.
- `witnessUpperRestrictedModel`, `witnessUpperSchedule`: non-degenerate 2×2×2 cascade witness
  with active barrage opening (`b^{br} = 1`, `q^{br} = 20`) and forebay-fixed operational
  segments.
- `witness_joint_guarantee_holds`, `witness_cadmmb_gap_guarantee`: joint verification of all main
  bounds and profit suboptimality guarantee.
- `witnessModel_hasStrictOperationalRecourse`, `witness_exists_isAdmmStepI_general`,
  `witness_exists_isAdmmStepI`, `witness_n0_exists_isMinOn_admmHydroSubObj`,
  `witness_exists_isAdmmTrajectory`: unconditional strict operational recourse, general ADMM
  Step I minimizer existence, plant-`0` local subproblem minimizer existence, and recursive ADMM
  trajectory existence with pointwise dual balance on `witnessModel`.

## Source correspondence

- `bare_jrnl_new_sample4.tex` (`arXiv:2511.05418`,
  Sections 2.1–2.4): non-vacuity and joint-consistency witnesses for the centralized, decomposed,
  bound, and performance-guarantee theorems.

## Formalization Notes

- None (`Witness.lean` instantiates only repaired/valid theorems).
-/

public section

namespace Papers.arxiv_2511_05418

/-- Non-degenerate 2-plant, 2-step, 2-scenario cascaded CHPP-vRES model with 2 operational curve
segments per plant and unit upstream water travel delays. -/
@[expose] noncomputable def witnessModel : CascadeVPP 2 2 2 (fun _ ↦ 2) where
  sOcPos := fun _ ↦ Nat.two_pos
  gravity := 10
  waterDensity := 1000
  etaTr := fun _ ↦ 0.8
  hMin := fun _ ↦ 4
  hMax := fun _ ↦ 6
  pHMax := fun _ _ _ ↦ 40
  qBrMin := fun _ ↦ 0
  qTrMin := fun _ ↦ 0
  qTrMax := fun _ ↦ 1000
  dqTrMax := fun _ ↦ 250
  zFblInit := fun n ↦ if n.val = 0 then 5 else 6
  zTlr := fun n ↦ if n.val = 0 then 0 else 1
  qInSeg := fun n i ↦
    if n.val = 0 then
      if i.val = 0 then 0 else if i.val = 1 then 300 else 1000
    else
      if i.val = 0 then 0 else if i.val = 1 then 400 else 1000
  zFblSegMin := fun n i ↦
    if n.val = 0 then (if i.val = 0 then 4 else 4.5) else (if i.val = 0 then 5 else 5.5)
  zFblSegMax := fun n i ↦
    if n.val = 0 then (if i.val = 0 then 6 else 6.5) else (if i.val = 0 then 7 else 7.5)
  surfArea := fun _ _ _ ↦ 10
  dt := 1
  prob := fun ω ↦ if ω.val = 0 then 1 / 3 else 2 / 3
  qExt := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 200 else 400) else 100
  pWind := fun ω _ ↦ if ω.val = 0 then 5 else 10
  pSolar := fun _ t ↦ if t.val = 0 then 3 else 7
  piE := fun ω _ ↦ if ω.val = 0 then 40 else 60
  piEUp := fun _ _ ↦ 80
  piEDown := fun _ _ ↦ 30
  tauBr := fun n ↦ if n.val = 0 then 0 else 1
  tauTr := fun n ↦ if n.val = 0 then 0 else 1
  qTrInit := fun n ω ↦
    if n.val = 0 then (if ω.val = 0 then 200 else 400)
    else (if ω.val = 0 then 300 else 500)
  qBrPre := fun _ _ _ ↦ 0
  qTrPre := fun _ ω _ ↦ if ω.val = 0 then 200 else 400
  mOc := 2000
  mBr := 1000

/-- Centralized feasible schedule for `witnessModel`. -/
@[expose] noncomputable def witnessSchedule : CentralizedVar 2 2 2 (fun _ ↦ 2) where
  e := fun ω t ↦
    if ω.val = 0 then (if t.val = 0 then 28 else 32)
    else (if t.val = 0 then 49 else 53)
  deltaUp := fun _ _ ↦ 0
  deltaDown := fun _ _ ↦ 0
  qTr := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 200 else 400)
    else (if ω.val = 0 then 300 else 500)
  qBr := fun _ _ _ ↦ 0
  zFbl := fun n _ _ ↦ if n.val = 0 then 5 else 6
  pH := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 8 else 16)
    else (if ω.val = 0 then 12 else 20)
  bBr := fun _ _ _ ↦ 0
  bOc := fun _ ω _ i ↦
    if ω.val = 0 then (if i.val = 0 then 1 else 0)
    else (if i.val = 0 then 0 else 1)

/-- Nontrivial pointwise dual-balanced multiplier on the 2-plant, 2-scenario cascade. -/
@[expose] def witnessDual : DualMultiplier 2 2 2 where
  tildeTrUp := fun _ _ _ ↦ 0
  tildeBrUp := fun _ _ _ ↦ 0
  barTr := fun _ _ _ ↦ 0
  barBr := fun _ _ _ ↦ 0
  tildeP := fun _ _ _ ↦ -1
  barP := fun _ _ _ ↦ 1

private lemma witnessModel_powerCoeff (n : Fin 2) : witnessModel.powerCoeff n = 0.008 := by
  rw [CascadeVPP.powerCoeff_def]
  simp [witnessModel]
  norm_num

/-- `witnessModel` satisfies all standing physical and numerical well-posedness assumptions. -/
theorem witnessModel_isWellPosed : witnessModel.IsWellPosed := by
  refine
    { gravity_pos := by norm_num [witnessModel]
      waterDensity_pos := by norm_num [witnessModel]
      etaTr_pos := fun _ ↦ by norm_num [witnessModel]
      dt_pos := by norm_num [witnessModel]
      surfArea_pos := fun _ _ _ ↦ by norm_num [witnessModel]
      prob_nonneg := fun ω ↦ by fin_cases ω <;> norm_num [witnessModel]
      sum_prob_eq_one := by norm_num [witnessModel, Fin.sum_univ_two]
      qTrBounds_le := fun _ ↦ by norm_num [witnessModel]
      hBounds_le := fun _ ↦ by norm_num [witnessModel]
      pHMax_nonneg := fun _ _ _ ↦ by norm_num [witnessModel]
      qBrMin_nonneg := fun _ ↦ by norm_num [witnessModel]
      dqTrMax_nonneg := fun _ ↦ by norm_num [witnessModel]
      qInSeg_mono := fun n i ↦ by fin_cases n <;> fin_cases i <;> norm_num [witnessModel]
      qInSeg_zero_nonneg := fun n ↦ by fin_cases n <;> norm_num [witnessModel]
      zFblSeg_le := fun n i ↦ by fin_cases n <;> fin_cases i <;> norm_num [witnessModel]
      maxZFblMax_pos := fun n ↦ by
        rcases (show n = 0 ∨ n = 1 by fin_cases n <;> decide) with rfl | rfl
        · have h := witnessModel.zFblSegMax_le_maxZFblMax 0 0
          have hv : witnessModel.zFblSegMax 0 0 = 6 := rfl
          linarith
        · have h := witnessModel.zFblSegMax_le_maxZFblMax 1 0
          have hv : witnessModel.zFblSegMax 1 0 = 7 := rfl
          linarith
      mOc_pos := by norm_num [witnessModel]
      mBr_nonneg := by norm_num [witnessModel] }

/-- `witnessSchedule` is feasible for the centralized MILP formulation of `witnessModel`. -/
theorem witnessSchedule_isCentralizedFeasible :
    witnessModel.IsCentralizedFeasible witnessSchedule := by
  have hInflow : ∀ (n : Fin 2) (ω : Fin 2) (t : Fin 2),
      witnessModel.inflow witnessSchedule.qBr witnessSchedule.qTr n ω t =
        if n.val = 0 then (if ω.val = 0 then 200 else 400)
        else (if ω.val = 0 then 300 else 500) := by
    intro n ω t
    rw [CascadeVPP.inflow_def]
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [CascadeVPP.localInflow_def, CascadeVPP.delayedUpstreamBr_def,
        CascadeVPP.delayedUpstreamTr_def, witnessModel, witnessSchedule] <;> norm_num
  have hMax0 : 6.5 ≤ witnessModel.maxZFblMax 0 := by
    have h := witnessModel.zFblSegMax_le_maxZFblMax 0 1
    have hv : witnessModel.zFblSegMax 0 1 = 6.5 := by norm_num [witnessModel]
    linarith
  have hMax1 : 7.5 ≤ witnessModel.maxZFblMax 1 := by
    have h := witnessModel.zFblSegMax_le_maxZFblMax 1 1
    have hv : witnessModel.zFblSegMax 1 1 = 7.5 := by norm_num [witnessModel]
    linarith
  rw [CascadeVPP.isCentralizedFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ω
    rw [CascadeVPP.satisfiesForebayDynamics_def]
    refine ⟨fun t ↦ ?_, by fin_cases n <;> simp [witnessSchedule, witnessModel]⟩
    rw [hInflow n ω t]
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [witnessSchedule, witnessModel]
  · intro n ω
    rw [CascadeVPP.satisfiesRampLimit_def]
    intro t
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [witnessSchedule, witnessModel]
  · intro n ω t
    rw [CascadeVPP.satisfiesOperationalCurve_def, hInflow n ω t]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases n <;> fin_cases ω <;> fin_cases i <;>
        simp [witnessSchedule, witnessModel] <;> norm_num
    · fin_cases n <;> fin_cases ω <;> fin_cases i <;>
        simp [witnessSchedule, witnessModel] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases ω <;> simp [witnessSchedule]
    · rw [Fin.sum_univ_two]
      fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num
  · intro n ω t
    rw [CascadeVPP.satisfiesBarrageSafety_def, Fin.sum_univ_two]
    have h00 : witnessModel.zFblSegMax 0 0 = 6 := rfl
    have h01 : witnessModel.zFblSegMax 0 1 = 6.5 := by norm_num [witnessModel]
    have h10 : witnessModel.zFblSegMax 1 0 = 7 := rfl
    have h11 : witnessModel.zFblSegMax 1 1 = 7.5 := by norm_num [witnessModel]
    have hq0 : witnessModel.qBrMin 0 = 0 := rfl
    have hq1 : witnessModel.qBrMin 1 = 0 := rfl
    have hm : witnessModel.mBr = 1000 := rfl
    rcases (show n = 0 ∨ n = 1 by fin_cases n <;> decide) with rfl | rfl <;>
      rcases (show ω = 0 ∨ ω = 1 by fin_cases ω <;> decide) with rfl | rfl
    · simp only [witnessSchedule, h00, h01, hq0, hm]
      norm_num
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp only [witnessSchedule, h00, h01, hq0, hm]
      norm_num
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    · simp only [witnessSchedule, h10, h11, hq1, hm]
      norm_num
      exact inv_le_one_of_one_le₀ (by linarith)
    · simp only [witnessSchedule, h10, h11, hq1, hm]
      norm_num
      exact div_le_one_of_le₀ (by linarith) (by linarith)
  · intro n ω t
    rw [CascadeVPP.satisfiesTurbineBounds_def]
    fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num
  · intro n ω t
    have hmc := witnessModel.nonlinearHydroPower_satisfiesMcCormick
      (n := n) (qTrVal := witnessSchedule.qTr n ω t)
      (hVal := witnessModel.head witnessSchedule.zFbl n ω t)
      (witnessModel.powerCoeff_pos witnessModel_isWellPosed n).le
      (by fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel])
      (by fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num)
      (by
        rw [CascadeVPP.head_def]
        fin_cases n <;> simp [witnessSchedule, witnessModel] <;> norm_num)
      (by
        rw [CascadeVPP.head_def]
        rcases (show n = 0 ∨ n = 1 by fin_cases n <;> decide) with rfl | rfl
        · simp [witnessSchedule, witnessModel]; norm_num
        · simp [witnessSchedule, witnessModel])
    have hpEq : witnessSchedule.pH n ω t =
        witnessModel.nonlinearHydroPower n (witnessSchedule.qTr n ω t)
          (witnessModel.head witnessSchedule.zFbl n ω t) := by
      rw [CascadeVPP.nonlinearHydroPower_def, witnessModel_powerCoeff n, CascadeVPP.head_def]
      fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num
    rwa [hpEq]
  · intro n ω t
    rw [CascadeVPP.satisfiesPowerLimits_def]
    fin_cases n <;> fin_cases ω <;> simp [witnessSchedule, witnessModel] <;> norm_num
  · intro n ω t
    refine ⟨Optimization.isBinary_zero, fun i ↦ ?_⟩
    fin_cases ω <;> fin_cases i <;> simp [witnessSchedule]
  · intro ω t
    rw [CascadeVPP.satisfiesPowerBalance_def, Fin.sum_univ_two]
    fin_cases ω <;> fin_cases t <;> simp [witnessSchedule, witnessModel] <;> norm_num
  · intro t
    rw [CascadeVPP.satisfiesBiddingCurveMonotonicity_def]
    intro ω ω' _
    fin_cases t <;> fin_cases ω <;> fin_cases ω' <;>
      simp [witnessModel, witnessSchedule] <;> norm_num

/-- `witnessDual` satisfies `IsPointwiseDualBalanced` on the 2-plant, 2-scenario cascade. -/
theorem witnessDual_isPointwiseDualBalanced :
    CascadeVPP.IsPointwiseDualBalanced (N := 2) witnessDual := by
  rw [CascadeVPP.isPointwiseDualBalanced_def]
  refine ⟨fun ω t ↦ ⟨rfl, rfl⟩, fun ω t ↦ ⟨rfl, rfl⟩, fun n ω t ↦ ?_, fun k hk ω t ↦ ?_⟩
  · simp [witnessDual]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [witnessDual]

/-- The decomposed image of `witnessSchedule` is feasible for the consensus problem. -/
theorem witnessSchedule_isDecomposedFeasible :
    witnessModel.IsDecomposedFeasible (witnessModel.toDecomposed witnessSchedule).1
      (witnessModel.toDecomposed witnessSchedule).2.1
      (witnessModel.toDecomposed witnessSchedule).2.2 :=
  witnessSchedule_isCentralizedFeasible.toDecomposed

/-- `witnessSchedule` is feasible for its fixed-binary LP. -/
theorem witnessSchedule_isFixedBinaryLPFeasible :
    witnessModel.IsFixedBinaryLPFeasible witnessSchedule.bBr witnessSchedule.bOc
      witnessSchedule := by
  rw [CascadeVPP.isFixedBinaryLPFeasible_def]
  exact ⟨witnessSchedule_isCentralizedFeasible.lpRelax, rfl, rfl⟩

/-- Non-degenerate 2-plant, 2-step, 2-scenario cascade model witnessing the forebay-fixed initial
upper-bound restriction with active barrage opening (`b^{br} = 1`, `q^{br} = 20 > 0`). -/
@[expose] noncomputable def witnessUpperRestrictedModel : CascadeVPP 2 2 2 (fun _ ↦ 2) where
  sOcPos := fun _ ↦ Nat.two_pos
  gravity := 10
  waterDensity := 1000
  etaTr := fun _ ↦ 0.8
  hMin := fun _ ↦ 4
  hMax := fun _ ↦ 7
  pHMax := fun _ _ _ ↦ 40
  qBrMin := fun _ ↦ 0
  qTrMin := fun _ ↦ 0
  qTrMax := fun _ ↦ 1000
  dqTrMax := fun _ ↦ 250
  zFblInit := fun n ↦ if n.val = 0 then 6 else 7
  zTlr := fun n ↦ if n.val = 0 then 0 else 1
  qInSeg := fun n i ↦
    if n.val = 0 then
      if i.val = 0 then 0 else if i.val = 1 then 300 else 1000
    else
      if i.val = 0 then 0 else if i.val = 1 then 400 else 1000
  zFblSegMin := fun n i ↦
    if n.val = 0 then (if i.val = 0 then 5 else 5.5) else (if i.val = 0 then 6 else 6.5)
  zFblSegMax := fun n _ ↦ if n.val = 0 then 6 else 7
  surfArea := fun _ _ _ ↦ 10
  dt := 1
  prob := fun ω ↦ if ω.val = 0 then 1 / 3 else 2 / 3
  qExt := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 220 else 420) else 120
  pWind := fun ω _ ↦ if ω.val = 0 then 5 else 10
  pSolar := fun _ t ↦ if t.val = 0 then 3 else 7
  piE := fun ω _ ↦ if ω.val = 0 then 40 else 60
  piEUp := fun _ _ ↦ 80
  piEDown := fun _ _ ↦ 30
  tauBr := fun n ↦ if n.val = 0 then 0 else 1
  tauTr := fun n ↦ if n.val = 0 then 0 else 1
  qTrInit := fun n ω ↦
    if n.val = 0 then (if ω.val = 0 then 200 else 400)
    else (if ω.val = 0 then 320 else 520)
  qBrPre := fun _ _ _ ↦ 20
  qTrPre := fun _ ω _ ↦ if ω.val = 0 then 200 else 400
  mOc := 2000
  mBr := 1000

/-- Forebay-fixed initial upper-bound feasible schedule (`z^{fbl} = \sum_i
\overline{Z}^{fbl}_{n,i} b^{oc}_i`, `b^{br} = 1`, `q^{br} = 20 > 0`) for
`witnessUpperRestrictedModel`. -/
@[expose] noncomputable def witnessUpperSchedule : CentralizedVar 2 2 2 (fun _ ↦ 2) where
  e := fun ω t ↦
    if ω.val = 0 then (if t.val = 0 then 32.96 else 36.96)
    else (if t.val = 0 then 57.16 else 61.16)
  deltaUp := fun _ _ ↦ 0
  deltaDown := fun _ _ ↦ 0
  qTr := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 200 else 400)
    else (if ω.val = 0 then 320 else 520)
  qBr := fun _ _ _ ↦ 20
  zFbl := fun n _ _ ↦ if n.val = 0 then 6 else 7
  pH := fun n ω _ ↦
    if n.val = 0 then (if ω.val = 0 then 9.6 else 19.2)
    else (if ω.val = 0 then 15.36 else 24.96)
  bBr := fun _ _ _ ↦ 1
  bOc := fun _ ω _ i ↦
    if ω.val = 0 then (if i.val = 0 then 1 else 0)
    else (if i.val = 0 then 0 else 1)

private lemma witnessUpperRestrictedModel_powerCoeff (n : Fin 2) :
    witnessUpperRestrictedModel.powerCoeff n = 0.008 := by
  rw [CascadeVPP.powerCoeff_def]
  simp [witnessUpperRestrictedModel]
  norm_num

/-- `witnessUpperRestrictedModel` satisfies all standing physical and numerical well-posedness
assumptions. -/
theorem witnessUpperRestrictedModel_isWellPosed :
    witnessUpperRestrictedModel.IsWellPosed := by
  refine
    { gravity_pos := by norm_num [witnessUpperRestrictedModel]
      waterDensity_pos := by norm_num [witnessUpperRestrictedModel]
      etaTr_pos := fun _ ↦ by norm_num [witnessUpperRestrictedModel]
      dt_pos := by norm_num [witnessUpperRestrictedModel]
      surfArea_pos := fun _ _ _ ↦ by norm_num [witnessUpperRestrictedModel]
      prob_nonneg := fun ω ↦ by fin_cases ω <;> norm_num [witnessUpperRestrictedModel]
      sum_prob_eq_one := by norm_num [witnessUpperRestrictedModel, Fin.sum_univ_two]
      qTrBounds_le := fun _ ↦ by norm_num [witnessUpperRestrictedModel]
      hBounds_le := fun _ ↦ by norm_num [witnessUpperRestrictedModel]
      pHMax_nonneg := fun _ _ _ ↦ by norm_num [witnessUpperRestrictedModel]
      qBrMin_nonneg := fun _ ↦ by norm_num [witnessUpperRestrictedModel]
      dqTrMax_nonneg := fun _ ↦ by norm_num [witnessUpperRestrictedModel]
      qInSeg_mono := fun n i ↦ by
        fin_cases n <;> fin_cases i <;> norm_num [witnessUpperRestrictedModel]
      qInSeg_zero_nonneg := fun n ↦ by fin_cases n <;> norm_num [witnessUpperRestrictedModel]
      zFblSeg_le := fun n i ↦ by
        fin_cases n <;> fin_cases i <;> norm_num [witnessUpperRestrictedModel]
      maxZFblMax_pos := fun n ↦ by
        rcases (show n = 0 ∨ n = 1 by fin_cases n <;> decide) with rfl | rfl
        · have h := witnessUpperRestrictedModel.zFblSegMax_le_maxZFblMax 0 0
          have hv : witnessUpperRestrictedModel.zFblSegMax 0 0 = 6 := rfl
          linarith
        · have h := witnessUpperRestrictedModel.zFblSegMax_le_maxZFblMax 1 0
          have hv : witnessUpperRestrictedModel.zFblSegMax 1 0 = 7 := rfl
          linarith
      mOc_pos := by norm_num [witnessUpperRestrictedModel]
      mBr_nonneg := by norm_num [witnessUpperRestrictedModel] }

/-- `witnessUpperSchedule` is feasible for the forebay-fixed initial upper-bound LP restriction on
`witnessUpperRestrictedModel`. -/
theorem witnessUpperSchedule_isInitialUpperRestrictedFeasible :
    witnessUpperRestrictedModel.IsInitialUpperRestrictedFeasible
      witnessUpperSchedule.bOc witnessUpperSchedule := by
  have hInflow : ∀ (n ω t : Fin 2),
      witnessUpperRestrictedModel.inflow witnessUpperSchedule.qBr witnessUpperSchedule.qTr n ω t =
        if n.val = 0 then (if ω.val = 0 then 220 else 420)
        else (if ω.val = 0 then 340 else 540) := by
    intro n ω t
    rw [CascadeVPP.inflow_def]
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [CascadeVPP.localInflow_def, CascadeVPP.delayedUpstreamBr_def,
        CascadeVPP.delayedUpstreamTr_def, witnessUpperRestrictedModel, witnessUpperSchedule]
    <;> norm_num
  rw [CascadeVPP.isInitialUpperRestrictedFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro n ω
    rw [CascadeVPP.satisfiesForebayDynamics_def]
    refine ⟨fun t ↦ ?_, by fin_cases n <;> simp [witnessUpperSchedule, witnessUpperRestrictedModel]⟩
    rw [hInflow n ω t]
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
  · intro n ω
    rw [CascadeVPP.satisfiesRampLimit_def]
    intro t
    fin_cases n <;> fin_cases ω <;> fin_cases t <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel]
  · intro n ω t
    rw [CascadeVPP.satisfiesOperationalCurve_def, hInflow n ω t]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · fin_cases n <;> fin_cases ω <;> fin_cases i <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
    · fin_cases n <;> fin_cases ω <;> fin_cases i <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases ω <;> simp [witnessUpperSchedule]
    · rw [Fin.sum_univ_two]
      fin_cases n <;> fin_cases ω <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases n <;> fin_cases ω <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel]
  · intro n ω t
    simp [witnessUpperSchedule, witnessUpperRestrictedModel]; norm_num
  · intro n ω t
    rw [CascadeVPP.satisfiesTurbineBounds_def]
    fin_cases n <;> fin_cases ω <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
  · intro n ω t
    have hmc := witnessUpperRestrictedModel.nonlinearHydroPower_satisfiesMcCormick
      (n := n) (qTrVal := witnessUpperSchedule.qTr n ω t)
      (hVal := witnessUpperRestrictedModel.head witnessUpperSchedule.zFbl n ω t)
      (witnessUpperRestrictedModel.powerCoeff_pos witnessUpperRestrictedModel_isWellPosed n).le
      (by fin_cases n <;> fin_cases ω <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel])
      (by fin_cases n <;> fin_cases ω <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num)
      (by
        rw [CascadeVPP.head_def]
        fin_cases n <;> simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num)
      (by
        rw [CascadeVPP.head_def]
        rcases (show n = 0 ∨ n = 1 by fin_cases n <;> decide) with rfl | rfl
        · simp [witnessUpperSchedule, witnessUpperRestrictedModel]; norm_num
        · simp [witnessUpperSchedule, witnessUpperRestrictedModel])
    have hpEq : witnessUpperSchedule.pH n ω t =
        witnessUpperRestrictedModel.nonlinearHydroPower n (witnessUpperSchedule.qTr n ω t)
          (witnessUpperRestrictedModel.head witnessUpperSchedule.zFbl n ω t) := by
      rw [CascadeVPP.nonlinearHydroPower_def, witnessUpperRestrictedModel_powerCoeff n,
        CascadeVPP.head_def]
      fin_cases n <;> fin_cases ω <;>
        simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
    rwa [hpEq]
  · intro n ω t
    rw [CascadeVPP.satisfiesPowerLimits_def]
    fin_cases n <;> fin_cases ω <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
  · intro n ω t
    rfl
  · intro n ω t
    rw [Fin.sum_univ_two]
    fin_cases n <;> fin_cases ω <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel]
  · intro ω t
    rw [CascadeVPP.satisfiesPowerBalance_def, Fin.sum_univ_two]
    fin_cases ω <;> fin_cases t <;>
      simp [witnessUpperSchedule, witnessUpperRestrictedModel] <;> norm_num
  · intro t
    rw [CascadeVPP.satisfiesBiddingCurveMonotonicity_def]
    intro ω ω' _
    fin_cases t <;> fin_cases ω <;> fin_cases ω' <;>
      simp [witnessUpperRestrictedModel, witnessUpperSchedule] <;> norm_num

/-- Joint verification of the main theorems (`lpRelaxOptVal_le_centralizedOptVal`,
`centralizedOptVal_eq_decomposedOptVal`, `dualLowerBound_le_centralizedOptVal`,
`quasiProjection_admm_ge_centralizedOptVal`, and
`initialUpperRestrictedOptVal_ge_centralizedOptVal`) on non-degenerate `N = 2, T = 2, Ω = 2`
witnesses. -/
theorem witness_joint_guarantee_holds :
    witnessModel.lpRelaxOptVal ≤ witnessModel.centralizedOptVal ∧
    witnessModel.centralizedOptVal = witnessModel.decomposedOptVal ∧
    witnessModel.dualLowerBound witnessDual ≤ (witnessModel.centralizedOptVal : EReal) ∧
    (witnessModel.dualLowerBound witnessDual ≠ ⊥ ∧
      witnessModel.dualLowerBound witnessDual ≠ ⊤) ∧
    (witnessModel.dualLowerBound witnessDual).toReal ≤ witnessModel.centralizedOptVal ∧
    witnessModel.centralizedOptVal ≤
      witnessModel.objective witnessSchedule.e witnessSchedule.deltaUp witnessSchedule.deltaDown ∧
    witnessUpperRestrictedModel.centralizedOptVal ≤
      witnessUpperRestrictedModel.initialUpperRestrictedOptVal witnessUpperSchedule.bOc ∧
    witnessModel.objective witnessSchedule.e witnessSchedule.deltaUp witnessSchedule.deltaDown =
      -(4880 : ℝ) := by
  have hProb : ∀ ω, 0 ≤ witnessModel.prob ω := witnessModel_isWellPosed.prob_nonneg
  have hPrices : ∀ ω t,
      witnessModel.piEDown ω t ≤ witnessModel.piE ω t ∧
      witnessModel.piE ω t ≤ witnessModel.piEUp ω t := fun ω t ↦ by
    fin_cases ω <;> simp [witnessModel] <;> norm_num
  have hFeas : ∃ z, witnessModel.IsCentralizedFeasible z :=
    ⟨witnessSchedule, witnessSchedule_isCentralizedFeasible⟩
  have hBddLP := witnessModel.bddBelow_centralizedLPRelaxObj hProb hPrices
  have hBddCen := witnessModel.bddBelow_centralizedObj hProb hPrices
  have hBddB := witnessModel.bddBelow_dualBalancingObj hProb hPrices witnessDual
  have hBddH : ∀ n ω, BddBelow {val : ℝ | ∃ zH : HydroSubVar 2 2,
      witnessModel.IsHydroSubFeasible n ω zH ∧
      val = CascadeVPP.dualHydroSubObj (sOc := fun _ ↦ 2) witnessDual n ω zH} := by
    intro n ω
    refine ⟨-80, ?_⟩
    rintro val ⟨zH, hzH, rfl⟩
    rw [CascadeVPP.isHydroSubFeasible_def, CascadeVPP.satisfiesLocalHydroPlant_def] at hzH
    rcases hzH with ⟨_, _, _, hStep⟩
    rw [CascadeVPP.dualHydroSubObj_def, blockMaskMatrix_dualVec_dotProduct_local, Fin.sum_univ_two]
    have hP0 := (hStep 0).2.2.2.2.1
    have hP1 := (hStep 1).2.2.2.2.1
    rw [CascadeVPP.satisfiesPowerLimits_def] at hP0 hP1
    simp only [witnessModel] at hP0 hP1
    have hp0 : zH.pHTilde 0 ≤ 40 := hP0.2
    have hp1 : zH.pHTilde 1 ≤ 40 := hP1.2
    simp only [witnessDual, zero_mul, add_zero, neg_mul, one_mul]
    linarith
  have hNeBot : witnessModel.dualLowerBound witnessDual ≠ ⊥ :=
    witnessModel.dualLowerBound_ne_bot_of_bddBelow hProb hBddB hBddH
  have hNeTop : witnessModel.dualLowerBound witnessDual ≠ ⊤ :=
    witnessModel.dualLowerBound_ne_top_of_nonempty hProb hFeas witnessDual
  have hDec := (CascadeVPP.isDecomposedFeasible_def witnessModel _ _ _).mp
    witnessSchedule_isDecomposedFeasible
  have hPrj : witnessModel.IsFixedBinaryLPFeasible
      (fun n ω t ↦ ((witnessModel.toDecomposed witnessSchedule).2.1 n ω).bBr t)
      (fun n ω t ↦ ((witnessModel.toDecomposed witnessSchedule).2.1 n ω).bOc t)
      witnessSchedule := by
    rw [CascadeVPP.toDecomposed_def]
    exact witnessSchedule_isFixedBinaryLPFeasible
  have hQuasi : witnessModel.centralizedOptVal ≤
      witnessModel.objective witnessSchedule.e witnessSchedule.deltaUp witnessSchedule.deltaDown :=
    witnessModel.quasiProjection_admm_ge_centralizedOptVal hBddCen hDec.2.1 hPrj
  have hBddUpper : BddBelow {val : ℝ | ∃ z : CentralizedVar 2 2 2 (fun _ ↦ 2),
      witnessUpperRestrictedModel.IsCentralizedFeasible z ∧
      val = witnessUpperRestrictedModel.objective z.e z.deltaUp z.deltaDown} :=
    witnessUpperRestrictedModel.bddBelow_centralizedObj
      witnessUpperRestrictedModel_isWellPosed.prob_nonneg
      (fun ω t ↦ by fin_cases ω <;> simp [witnessUpperRestrictedModel] <;> norm_num)
  have hUpperRestr : witnessUpperRestrictedModel.centralizedOptVal ≤
      witnessUpperRestrictedModel.initialUpperRestrictedOptVal witnessUpperSchedule.bOc :=
    witnessUpperRestrictedModel.initialUpperRestrictedOptVal_ge_centralizedOptVal hBddUpper
      (fun n ω t i ↦ by fin_cases ω <;> fin_cases i <;> simp [witnessUpperSchedule])
      ⟨witnessUpperSchedule, witnessUpperSchedule_isInitialUpperRestrictedFeasible⟩
  refine ⟨witnessModel.lpRelaxOptVal_le_centralizedOptVal hFeas hBddLP,
    witnessModel.centralizedOptVal_eq_decomposedOptVal,
    witnessModel.dualLowerBound_le_centralizedOptVal hProb hFeas
      witnessDual_isPointwiseDualBalanced,
    ⟨hNeBot, hNeTop⟩,
    witnessModel.dualLowerBound_toReal_le_centralizedOptVal hProb hFeas
      witnessDual_isPointwiseDualBalanced hNeBot,
    hQuasi, hUpperRestr, ?_⟩
  rw [CascadeVPP.objective_def, Fin.sum_univ_two]
  simp [witnessModel, witnessSchedule, Fin.sum_univ_two]
  norm_num

/-- Instantiation of the positive-profit CADMMB gap suboptimality guarantee on `witnessModel`,
`witnessSchedule`, and `witnessDual`. -/
theorem witness_cadmmb_gap_guarantee {epsGap : ℝ}
    (hGap : cadmmbGap (witnessModel.dualLowerBound witnessDual).toReal
      (witnessModel.objective witnessSchedule.e witnessSchedule.deltaUp witnessSchedule.deltaDown) ≤
      epsGap) :
    (witnessModel.objective witnessSchedule.e witnessSchedule.deltaUp witnessSchedule.deltaDown -
        witnessModel.centralizedOptVal) / |witnessModel.centralizedOptVal| ≤
      epsGap / 100 := by
  have hJoint := witness_joint_guarantee_holds
  exact cadmmb_profit_suboptimality_guarantee hJoint.2.2.2.2.1 hJoint.2.2.2.2.2.1
    (by rw [hJoint.2.2.2.2.2.2.2]; norm_num) hGap

/-- For the headwater plant `n = 0` on `witnessModel`, local inflow equals external inflow
(`200` or `400` m³/s), which never hits the segment upper bounds `300`, `1000`, or Big-`M`
`2000`; hence the closed-segment relaxation `\overline{\Gamma}_{0,\omega}` coincides with
`\Gamma_{0,\omega}`. -/
theorem witness_n0_isHydroSubClosureFeasible_iff (ω : Fin 2) (zH : HydroSubVar 2 2) :
    witnessModel.IsHydroSubClosureFeasible 0 ω zH ↔
      witnessModel.IsHydroSubFeasible 0 ω zH := by
  refine ⟨fun hzH ↦ hzH.of_strict ?_, fun hzH ↦ hzH.toClosure⟩
  rw [CascadeVPP.isHydroSubClosureFeasible_def] at hzH
  rw [CascadeVPP.satisfiesStrictOperationalCurveUpper_def]
  intro t i
  have hIn :
      witnessModel.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) 0 ω t =
        witnessModel.qExt 0 ω t :=
    witnessModel.localInflow_zero _ _ 0 rfl ω t
  have hOc := (CascadeVPP.satisfiesOperationalCurveClosed_def witnessModel 0 _ _ _).mp
    (hzH.2.2.2 t).1
  have hLe := hOc.2.1 i
  have hBin := (hzH.2.2.2 t).2.2.2.2.2.2 i
  rw [Optimization.isBinary_iff] at hBin
  rw [hIn] at hLe ⊢
  refine lt_of_le_of_ne hLe ?_
  fin_cases ω <;> fin_cases i <;> rcases hBin with hb | hb <;> simp at hb <;>
    simp [witnessModel, hb]

private lemma witnessModel_maxZFblMax_one : witnessModel.maxZFblMax 1 = 7.5 := by
  refine le_antisymm ?_ ?_
  · rw [CascadeVPP.maxZFblMax_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> norm_num [witnessModel]
  · have h := witnessModel.zFblSegMax_le_maxZFblMax 1 1
    have hv : witnessModel.zFblSegMax 1 1 = 7.5 := by norm_num [witnessModel]
    linarith

/-- Every closed-relaxation local hydropower schedule on `witnessModel` admits a strict-feasible
schedule with identical ADMM coupling coordinates, for both plants and both scenarios. -/
theorem witnessModel_hasStrictOperationalRecourse :
    ∀ (n : Fin 2) (ω : Fin 2), witnessModel.HasStrictOperationalRecourse n ω := by
  intro n ω
  fin_cases n
  · exact CascadeVPP.HasStrictOperationalRecourse.of_closure_imp_strict fun zH hzH ↦
      ((witness_n0_isHydroSubClosureFeasible_iff ω zH).mp hzH).satisfiesStrictOperationalCurveUpper
  · rw [CascadeVPP.hasStrictOperationalRecourse_def]
    intro zH hzHOrig
    have hzH := (CascadeVPP.isHydroSubClosureFeasible_def witnessModel 1 ω zH).mp hzHOrig
    rcases hzH with ⟨hHead, hDynOrig, hRampOrig, hStep⟩
    let qIn0 := witnessModel.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) 1 ω 0
    let qIn1 := witnessModel.localInflow (fun _ ↦ zH.qBrTildeUp) (fun _ ↦ zH.qTrTildeUp) 1 ω 1
    have hqIn0 : qIn0 = if ω.val = 0 then 300 else 500 := by
      dsimp only [qIn0]
      fin_cases ω <;>
        simp [CascadeVPP.localInflow_def, CascadeVPP.delayedUpstreamBr_def,
          CascadeVPP.delayedUpstreamTr_def, witnessModel] <;> norm_num
    have hqIn0Le : qIn0 ≤ 500 := by
      rw [hqIn0]
      fin_cases ω <;> norm_num
    have hOc0 := (CascadeVPP.satisfiesOperationalCurveClosed_def witnessModel 1 _ _ _).mp
      (hStep 0).1
    have hStrict0 : ∀ i : Fin 2,
        qIn0 < zH.bOc 0 i * witnessModel.qInSeg 1 i.succ +
          (1 - zH.bOc 0 i) * witnessModel.mOc := by
      intro i
      have hLe : qIn0 ≤ zH.bOc 0 i * witnessModel.qInSeg 1 i.succ +
          (1 - zH.bOc 0 i) * witnessModel.mOc := hOc0.2.1 i
      have hBin := (hStep 0).2.2.2.2.2.2 i
      rw [Optimization.isBinary_iff] at hBin
      refine lt_of_le_of_ne hLe ?_
      rw [hqIn0]
      fin_cases ω <;> fin_cases i <;> rcases hBin with hb | hb <;>
        (rw [hb]; simp [witnessModel])
    have hzFbl0Ge : 5 ≤ zH.zFbl 0 := by
      have hSum0 : zH.bOc 0 0 + zH.bOc 0 1 = 1 := by
        simpa [Fin.sum_univ_two] using hOc0.2.2.1
      have hZLo0 : witnessModel.zFblSegMin 1 0 * zH.bOc 0 0 +
          witnessModel.zFblSegMin 1 1 * zH.bOc 0 1 ≤ zH.zFbl 0 := by
        simpa [Fin.sum_univ_two] using hOc0.2.2.2.1
      have hb01 : 0 ≤ zH.bOc 0 1 := ((hStep 0).2.2.2.2.2.2 1).nonneg
      have hv0 : witnessModel.zFblSegMin 1 0 = 5 := rfl
      have hv1 : witnessModel.zFblSegMin 1 1 = 5.5 := by norm_num [witnessModel]
      rw [hv0, hv1] at hZLo0
      linarith
    have hDyn := (CascadeVPP.satisfiesForebayDynamics_def witnessModel _ _ _ 1 ω).mp hDynOrig
    have hBr0 := (CascadeVPP.satisfiesBarrageSafety_def witnessModel 1 _ _ _ _).mp (hStep 0).2.1
    have hqBrBar0Nonneg : 0 ≤ zH.qBrBar 0 := by
      have hv : witnessModel.qBrMin 1 = 0 := rfl
      have h0 := hBr0.1
      rw [hv, mul_zero] at h0
      exact h0
    have hqTrBar0Le : zH.qTrBar 0 ≤ 510 := by
      have hDyn0 := hDyn.1 0
      change zH.zFbl 0 =
        witnessModel.zFblInit 1 + (qIn0 - (zH.qBrBar 0 + zH.qTrBar 0)) * witnessModel.dt /
          witnessModel.surfArea 1 ω 0 at hDyn0
      have hInit : witnessModel.zFblInit 1 = 6 := rfl
      have hDt : witnessModel.dt = 1 := rfl
      have hArea : witnessModel.surfArea 1 ω 0 = 10 := rfl
      rw [hInit, hDt, hArea] at hDyn0
      linarith
    have hzFbl1Eq : zH.zFbl 1 = 6 := hDyn.2
    have hOc1 := (CascadeVPP.satisfiesOperationalCurveClosed_def witnessModel 1 _ _ _).mp
      (hStep 1).1
    have hSum1 : zH.bOc 1 0 + zH.bOc 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using hOc1.2.2.1
    have hSegMax1Ge : 7 ≤ ∑ i : Fin 2, witnessModel.zFblSegMax 1 i * zH.bOc 1 i := by
      rw [Fin.sum_univ_two]
      have hv0 : witnessModel.zFblSegMax 1 0 = 7 := rfl
      have hv1 : witnessModel.zFblSegMax 1 1 = 7.5 := by norm_num [witnessModel]
      have hb11 : 0 ≤ zH.bOc 1 1 := ((hStep 1).2.2.2.2.2.2 1).nonneg
      rw [hv0, hv1]
      linarith
    have hBr1 := (CascadeVPP.satisfiesBarrageSafety_def witnessModel 1 _ _ _ _).mp (hStep 1).2.1
    have hbBr1Eq : zH.bBr 1 = 0 := by
      have hCap := hBr1.2.2
      rw [hzFbl1Eq, witnessModel_maxZFblMax_one] at hCap
      have hBinBr1 := (hStep 1).2.2.2.2.2.1
      rw [Optimization.isBinary_iff] at hBinBr1
      rcases hBinBr1 with hb | hb
      · exact hb
      · exfalso
        rw [hb] at hCap
        have hPos : 0 < (∑ i : Fin 2, witnessModel.zFblSegMax 1 i * zH.bOc 1 i - 6) / 7.5 :=
          div_pos (by linarith) (by norm_num)
        linarith
    have hqBrBar1Eq : zH.qBrBar 1 = 0 := by
      have hLo := hBr1.1
      have hHi := hBr1.2.1
      rw [hbBr1Eq, zero_mul] at hLo hHi
      linarith
    have hqTrBar1Le : zH.qTrBar 1 ≤ 760 := by
      have hRamp1 := ((CascadeVPP.satisfiesRampLimit_def witnessModel _ 1 ω).mp hRampOrig 1).1
      change zH.qTrBar 1 - zH.qTrBar 0 ≤ witnessModel.dqTrMax 1 at hRamp1
      have hDq : witnessModel.dqTrMax 1 = 250 := rfl
      rw [hDq] at hRamp1
      linarith
    have hqIn1Le : qIn1 ≤ 770 := by
      have hDyn1 := hDyn.1 1
      change zH.zFbl 1 =
        zH.zFbl 0 + (qIn1 - (zH.qBrBar 1 + zH.qTrBar 1)) * witnessModel.dt /
          witnessModel.surfArea 1 ω 1 at hDyn1
      have hDt : witnessModel.dt = 1 := rfl
      have hArea : witnessModel.surfArea 1 ω 1 = 10 := rfl
      rw [hzFbl1Eq, hqBrBar1Eq, hDt, hArea] at hDyn1
      linarith
    by_cases h400 : qIn1 < 400
    · have hStrict : witnessModel.SatisfiesStrictOperationalCurveUpper 1 ω zH := by
        rw [CascadeVPP.satisfiesStrictOperationalCurveUpper_def]
        intro t i
        fin_cases t
        · exact hStrict0 i
        · have hb11 : zH.bOc 1 1 = 0 := by
            have hBinOc11 := (hStep 1).2.2.2.2.2.2 1
            rw [Optimization.isBinary_iff] at hBinOc11
            rcases hBinOc11 with hb | hb
            · exact hb
            · exfalso
              have hLo1 : zH.bOc 1 1 * witnessModel.qInSeg 1 (1 : Fin 2).castSucc ≤ qIn1 :=
                hOc1.1 1
              have hSeg : witnessModel.qInSeg 1 (1 : Fin 2).castSucc = 400 := rfl
              rw [hb, hSeg] at hLo1
              linarith
          have hb10 : zH.bOc 1 0 = 1 := by linarith
          fin_cases i
          · change qIn1 < zH.bOc 1 0 * witnessModel.qInSeg 1 (0 : Fin 2).succ +
              (1 - zH.bOc 1 0) * witnessModel.mOc
            have hSeg : witnessModel.qInSeg 1 (0 : Fin 2).succ = 400 := rfl
            have hM : witnessModel.mOc = 2000 := rfl
            rw [hb10, hSeg, hM]
            linarith
          · change qIn1 < zH.bOc 1 1 * witnessModel.qInSeg 1 (1 : Fin 2).succ +
              (1 - zH.bOc 1 1) * witnessModel.mOc
            have hSeg : witnessModel.qInSeg 1 (1 : Fin 2).succ = 1000 := rfl
            have hM : witnessModel.mOc = 2000 := rfl
            rw [hb11, hSeg, hM]
            linarith
      exact ⟨zH, hzHOrig.of_strict hStrict, rfl, rfl, rfl, rfl, rfl⟩
    · push Not at h400
      let zH' : HydroSubVar 2 2 :=
        { zH with bOc := fun t i ↦ if t.val = 1 then (if i.val = 1 then 1 else 0) else zH.bOc t i }
      refine ⟨zH', ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [CascadeVPP.isHydroSubFeasible_def, CascadeVPP.satisfiesLocalHydroPlant_def]
      refine ⟨hHead, hDynOrig, hRampOrig, fun t ↦ ?_⟩
      fin_cases t
      · rcases hStep 0 with ⟨_, hBr0', hTr0', hMc0', hP0', hbBr0', hbOc0'⟩
        refine ⟨?_, hBr0', hTr0', hMc0', hP0', hbBr0', hbOc0'⟩
        rw [CascadeVPP.satisfiesOperationalCurve_def]
        exact ⟨hOc0.1, hStrict0, hOc0.2.2.1, hOc0.2.2.2⟩
      · rcases hStep 1 with ⟨_, _, hTr1', hMc1', hP1', hbBr1', _⟩
        refine ⟨?_, ?_, hTr1', hMc1', hP1', hbBr1', fun i ↦ ?_⟩
        · rw [CascadeVPP.satisfiesOperationalCurve_def]
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
          · fin_cases i
            · change (0 : ℝ) * witnessModel.qInSeg 1 0 ≤ qIn1
              simp only [zero_mul]
              linarith
            · change (1 : ℝ) * witnessModel.qInSeg 1 1 ≤ qIn1
              have hSeg : witnessModel.qInSeg 1 1 = 400 := rfl
              rw [hSeg]
              linarith
          · fin_cases i
            · change qIn1 < (0 : ℝ) * witnessModel.qInSeg 1 1 + (1 - 0) * witnessModel.mOc
              have hM : witnessModel.mOc = 2000 := rfl
              rw [hM]
              linarith
            · change qIn1 < (1 : ℝ) * witnessModel.qInSeg 1 2 + (1 - 1) * witnessModel.mOc
              have hSeg : witnessModel.qInSeg 1 2 = 1000 := rfl
              rw [hSeg]
              linarith
          · rw [Fin.sum_univ_two]
            simp [zH']
          · rw [Fin.sum_univ_two]
            change witnessModel.zFblSegMin 1 0 * (0 : ℝ) +
              witnessModel.zFblSegMin 1 1 * (1 : ℝ) ≤ zH.zFbl 1
            rw [hzFbl1Eq]
            norm_num [witnessModel]
          · rw [Fin.sum_univ_two]
            change zH.zFbl 1 ≤ witnessModel.zFblSegMax 1 0 * (0 : ℝ) +
              witnessModel.zFblSegMax 1 1 * (1 : ℝ)
            rw [hzFbl1Eq]
            norm_num [witnessModel]
        · rw [CascadeVPP.satisfiesBarrageSafety_def, Fin.sum_univ_two]
          change zH.bBr 1 * witnessModel.qBrMin 1 ≤ zH.qBrBar 1 ∧
            zH.qBrBar 1 ≤ zH.bBr 1 * witnessModel.mBr ∧
            zH.bBr 1 ≤ 1 - ((witnessModel.zFblSegMax 1 0 * (0 : ℝ) +
              witnessModel.zFblSegMax 1 1 * (1 : ℝ)) - zH.zFbl 1) / witnessModel.maxZFblMax 1
          rw [hbBr1Eq, hqBrBar1Eq, hzFbl1Eq, witnessModel_maxZFblMax_one]
          have hv1 : witnessModel.zFblSegMax 1 1 = 7.5 := by norm_num [witnessModel]
          rw [hv1]
          norm_num
        · fin_cases i <;> simp [zH']

/-- Unconditional existence of a global minimizer for the plant-`0` local hydropower ADMM
subproblem on `witnessModel` for any `ρ > 0`, dual multiplier `lam`, and global coupling `zG`. -/
theorem witness_n0_exists_isMinOn_admmHydroSubObj
    (ω : Fin 2) (lam : DualMultiplier 2 2 2) {ρ : ℝ} (hρ : 0 < ρ)
    (zG : GlobalCouplingVar 2 2 2) :
    ∃ zH : HydroSubVar 2 2,
      witnessModel.IsHydroSubFeasible 0 ω zH ∧
      IsMinOn (CascadeVPP.admmHydroSubObj (sOc := fun _ ↦ 2) lam ρ zG 0 ω)
        {zH' | witnessModel.IsHydroSubFeasible 0 ω zH'} zH :=
  witnessModel.exists_isMinOn_admmHydroSubObj witnessModel_isWellPosed
    ⟨(witnessModel.toDecomposed witnessSchedule).2.1 0 ω,
      ((CascadeVPP.isDecomposedFeasible_def witnessModel _ _ _).mp
        witnessSchedule_isDecomposedFeasible).2.1 0 ω⟩
    hρ lam zG (witnessModel_hasStrictOperationalRecourse 0 ω)

/-- Unconditional existence of a full ADMM Step I minimizer pair `(zBNext, zHNext)` on
`witnessModel` for any positive penalty `ρ > 0`, dual multiplier `lamk`, and global coupling
`zGk`. -/
theorem witness_exists_isAdmmStepI_general
    {ρ : ℝ} (hρ : 0 < ρ) (lamk : DualMultiplier 2 2 2) (zGk : GlobalCouplingVar 2 2 2) :
    ∃ (zBNext : BalancingVar 2 2 2)
      (zHNext : Fin 2 → Fin 2 → HydroSubVar 2 2),
      witnessModel.IsAdmmStepI ρ lamk zGk zBNext zHNext := by
  have hPrices : ∀ ω t,
      witnessModel.piEDown ω t ≤ witnessModel.piE ω t ∧
      witnessModel.piE ω t ≤ witnessModel.piEUp ω t := fun ω t ↦ by
    fin_cases ω <;> simp [witnessModel] <;> norm_num
  have hDec := (CascadeVPP.isDecomposedFeasible_def witnessModel _ _ _).mp
    witnessSchedule_isDecomposedFeasible
  exact witnessModel.exists_isAdmmStepI witnessModel_isWellPosed hPrices
    ⟨(witnessModel.toDecomposed witnessSchedule).1, hDec.1⟩
    (fun n ω ↦ ⟨(witnessModel.toDecomposed witnessSchedule).2.1 n ω, hDec.2.1 n ω⟩)
    hρ lamk zGk witnessModel_hasStrictOperationalRecourse

/-- Unconditional existence of an ADMM Step I minimizer pair `(zBNext, zHNext)` on `witnessModel`
initialized at `(witnessModel.toDecomposed witnessSchedule).2.2` and zero dual multipliers. -/
theorem witness_exists_isAdmmStepI :
    ∃ (zBNext : BalancingVar 2 2 2)
      (zHNext : Fin 2 → Fin 2 → HydroSubVar 2 2),
      witnessModel.IsAdmmStepI 1
        { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0, tildeP := 0, barP := 0 }
        (witnessModel.toDecomposed witnessSchedule).2.2
        zBNext zHNext :=
  witness_exists_isAdmmStepI_general zero_lt_one _ _

/-- Unconditional recursive consensus ADMM trajectory existence, pointwise dual-balance
preservation, and all-iterate extended-real dual lower bound validity on `witnessModel` starting
from `(witnessModel.toDecomposed witnessSchedule).2.2` and zero dual multipliers with unit
penalty `ρ = 1`. -/
theorem witness_exists_isAdmmTrajectory :
    ∃ (zB : ℕ → BalancingVar 2 2 2)
      (zH : ℕ → Fin 2 → Fin 2 → HydroSubVar 2 2)
      (zG : ℕ → GlobalCouplingVar 2 2 2)
      (lam : ℕ → DualMultiplier 2 2 2),
      zG 0 = (witnessModel.toDecomposed witnessSchedule).2.2 ∧
      lam 0 =
        { tildeTrUp := 0, tildeBrUp := 0, barTr := 0, barBr := 0,
          tildeP := 0, barP := 0 } ∧
      witnessModel.IsAdmmTrajectory (fun _ ↦ 1) zB zH zG lam ∧
      (∀ k : ℕ, CascadeVPP.IsPointwiseDualBalanced (N := 2) (lam k)) ∧
      (∀ k : ℕ, witnessModel.dualLowerBound (lam k) ≤
        (witnessModel.centralizedOptVal : EReal)) := by
  have hPrices : ∀ ω t,
      witnessModel.piEDown ω t ≤ witnessModel.piE ω t ∧
      witnessModel.piE ω t ≤ witnessModel.piEUp ω t := fun ω t ↦ by
    fin_cases ω <;> simp [witnessModel] <;> norm_num
  obtain ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj, hBal, hDual⟩ :=
    witnessModel.exists_isAdmmTrajectory_with_valid_dualLowerBound
      witnessModel_isWellPosed hPrices
      ⟨witnessSchedule, witnessSchedule_isCentralizedFeasible⟩
      witnessModel_hasStrictOperationalRecourse
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (witnessModel.toDecomposed witnessSchedule).2.2
  exact ⟨zB, zH, zG, lam, hzG0, hlam0, hTraj, hBal, hDual⟩

end Papers.arxiv_2511_05418
