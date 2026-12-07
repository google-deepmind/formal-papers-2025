module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.FiniteTimeBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heterogeneous Non-Vacuous Domain Witness

This module constructs an explicit, heterogeneous, multi-state, multi-action, multi-constraint
weakly-coupled MDP (`witnessWCMDP` with $N = 2$ arms, $|\mathbb{S}| = 2$ states,
$|\mathbb{A}| = 2$ actions, $K = 2$ constraints, $r_{\max} = 2 > 0$, $c_{\max} = 1 >
\alpha_{\min} = 1/2$), exhibits an explicit optimal fluid LP solution `witnessLPSol` with distinct
arm stationary distributions $(1/2, 1/2)$ and $(1/3, 2/3)$, proves that all hypotheses of
Assumption 1 hold jointly at mixing-time bound $\tau = 1$, and jointly instantiates Theorem 1
(`idPolicyWithReassignment_optimalityGap_le`) and Proposition 1
(`idPolicyWithReassignment_finiteTime_optimalityGap_le`).

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.witnessWCMDP`: explicit 2-arm, 2-state, 2-action, 2-constraint
  heterogeneous WCMDP with non-vacuous coupled constraints ($c_{\max} > \alpha_{\min}$).
* `Papers.arxiv_2502_06072.WCMDP.witnessLPSol`,
  `Papers.arxiv_2502_06072.WCMDP.isOptimalLPSolution_witnessLPSol`,
  `Papers.arxiv_2502_06072.WCMDP.isUniformlyMixingUnichain_witnessLPSol`: verified optimal LP
  solution and joint Assumption 1 witness at $\tau = 1$.
* `Papers.arxiv_2502_06072.WCMDP.witnessWCMDP_optimalityGap_le`,
  `Papers.arxiv_2502_06072.WCMDP.witnessWCMDP_finiteTime_optimalityGap_le`: joint
  instantiations of Theorem 1 and Proposition 1 on `witnessWCMDP`.

## Source correspondence

Supports non-vacuity of Section 2 (`sec:background`), Assumption 1 (`ass:unichain`), Theorem 1
(`thm:opt-gap-bound`), and Proposition 1 (`prop:finite-time-bound`) of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

section WitnessConstruction

private noncomputable def witnessKernel (i s a s' : Fin 2) : ℝ :=
  if i = 0 then
    if a = 0 then (if s = s' then 3 / 4 else 1 / 4) else 1 / 2
  else
    if a = 0 then
      (if s = 0 then 1 / 2 else if s' = 0 then 1 / 4 else 3 / 4)
    else
      (if s' = 0 then 1 / 3 else 2 / 3)

private lemma witnessKernel_isMDP (i : Fin 2) :
    ProbabilityTheory.IsMDPTransitionKernel (witnessKernel i) := by
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases i <;> fin_cases a <;> fin_cases s <;> fin_cases s' <;>
      simp [witnessKernel] <;> norm_num
  · rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases a <;> fin_cases s <;> simp [witnessKernel] <;> norm_num

private def witnessReward (i _s a : Fin 2) : ℝ :=
  if a = 1 then (if i = 0 then 2 else 1) else 0

private noncomputable def witnessCost (k i _s a : Fin 2) : ℝ :=
  if a = 1 then (if k = i then 1 else 1 / 2) else 0

/-- Concrete heterogeneous 2-arm, 2-state, 2-action, 2-constraint WCMDP witness with
$r_{\max} = 2$, $c_{\max} = 1 > \alpha_{\min} = 1/2$, and distinct single-arm kernels. -/
noncomputable def witnessWCMDP : WCMDP (Fin 2) (Fin 2) 2 2 where
  kernel := witnessKernel
  isMDPKernel := witnessKernel_isMDP
  reward := witnessReward
  cost := witnessCost
  cost_nonneg k i s a := by
    fin_cases k <;> fin_cases i <;> fin_cases a <;> simp [witnessCost]
  zeroAction := 0
  cost_zeroAction k i s := by simp [witnessCost]
  budget _ := 1 / 2
  budget_pos _ := by norm_num

lemma witnessWCMDP_rMax : witnessWCMDP.rMax = 2 := by
  refine le_antisymm ?_ ?_
  · rw [rMax_def, ← NNReal.coe_mk (2 : ℝ) (by norm_num), NNReal.coe_le_coe]
    refine Finset.sup_le fun p _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mk]
    rcases p with ⟨i, s, a⟩
    change ‖witnessReward i s a‖ ≤ 2
    fin_cases i <;> fin_cases a <;> simp [witnessReward]
  · have h := witnessWCMDP.abs_reward_le_rMax 0 0 1
    simpa [witnessWCMDP, witnessReward] using h

lemma witnessWCMDP_cMax : witnessWCMDP.cMax = 1 := by
  refine le_antisymm ?_ ?_
  · rw [cMax_def, ← NNReal.coe_mk (1 : ℝ) (by norm_num), NNReal.coe_le_coe]
    refine Finset.sup_le fun p _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mk]
    rcases p with ⟨k, i, s, a⟩
    change ‖witnessCost k i s a‖ ≤ 1
    fin_cases k <;> fin_cases i <;> fin_cases a <;> simp [witnessCost] <;> norm_num
  · have h := witnessWCMDP.cost_le_cMax 0 0 0 1
    simpa [witnessWCMDP, witnessCost] using h

lemma witnessWCMDP_alphaMin : witnessWCMDP.αMin = 1 / 2 := by
  refine le_antisymm (witnessWCMDP.αMin_le_budget 0) ?_
  rw [αMin_def]
  exact (Finset.le_inf'_iff _ _).mpr fun k _ ↦ by
    change (1 / 2 : ℝ) ≤ witnessWCMDP.budget k
    simp [witnessWCMDP]

theorem witnessWCMDP_alphaMin_lt_cMax : witnessWCMDP.αMin < witnessWCMDP.cMax := by
  rw [witnessWCMDP_alphaMin, witnessWCMDP_cMax]
  norm_num

private noncomputable def witnessStatDist (i s : Fin 2) : ℝ :=
  if i = 0 then 1 / 2 else if s = 0 then 1 / 3 else 2 / 3

/-- Explicit optimal fluid LP occupation measure `witnessLPSol` for `witnessWCMDP`. -/
noncomputable def witnessLPSol (i s a : Fin 2) : ℝ :=
  witnessStatDist i s * (if a = 1 then 2 / 3 else 1 / 3)

theorem witnessWCMDP_heterogeneous_stationary :
    armStationaryDist witnessLPSol 0 ≠ armStationaryDist witnessLPSol 1 := by
  intro heq
  have h0 : armStationaryDist witnessLPSol 0 0 = 1 / 2 := by
    rw [armStationaryDist_def]
    simp [witnessLPSol, witnessStatDist, Fin.sum_univ_two]; norm_num
  have h1 : armStationaryDist witnessLPSol 1 0 = 1 / 3 := by
    rw [armStationaryDist_def]
    simp [witnessLPSol, witnessStatDist, Fin.sum_univ_two]; norm_num
  have hval := congrFun heq 0
  linarith

lemma isLPFeasible_witnessLPSol : witnessWCMDP.IsLPFeasible witnessLPSol := by
  refine ⟨fun i s a ↦ ?_, fun i ↦ ?_, fun i s ↦ ?_, fun k ↦ ?_⟩
  · fin_cases i <;> fin_cases s <;> fin_cases a <;>
      simp [witnessLPSol, witnessStatDist] <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    fin_cases i <;> simp [witnessLPSol, witnessStatDist] <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    fin_cases i <;> fin_cases s <;>
      simp [witnessWCMDP, witnessKernel, witnessLPSol, witnessStatDist] <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    fin_cases k <;> simp [witnessWCMDP, witnessCost, witnessLPSol, witnessStatDist] <;> norm_num

lemma lpObj_witnessLPSol : witnessWCMDP.lpObj witnessLPSol = 1 := by
  rw [lpObj_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, witnessWCMDP, witnessReward, witnessLPSol, witnessStatDist]
  norm_num

/-- `witnessLPSol` attains the global maximum of `witnessWCMDP.lpObj` over all LP-feasible
occupation measures. -/
theorem isOptimalLPSolution_witnessLPSol :
    witnessWCMDP.IsOptimalLPSolution witnessLPSol := by
  refine ⟨isLPFeasible_witnessLPSol, le_antisymm
    (witnessWCMDP.lpObj_le_lpOptimalValue isLPFeasible_witnessLPSol) ?_⟩
  refine csSup_le ⟨_, ⟨witnessLPSol, isLPFeasible_witnessLPSol, rfl⟩⟩ ?_
  rintro _ ⟨y', hy', rfl⟩
  have hbud := hy'.budget_le 0
  rw [lpObj_witnessLPSol, lpObj_def, Fin.sum_univ_two]
  rw [Fin.sum_univ_two] at hbud
  simp only [Fin.sum_univ_two, witnessWCMDP, witnessCost, witnessReward] at hbud ⊢
  norm_num at hbud ⊢
  linarith

end WitnessConstruction

section WitnessMixing

private lemma armStationaryDist_witnessLPSol_eq (i s : Fin 2) :
    armStationaryDist witnessLPSol i s = witnessStatDist i s := by
  rw [armStationaryDist_def, Fin.sum_univ_two]
  fin_cases i <;> fin_cases s <;> simp [witnessLPSol, witnessStatDist] <;> norm_num

private lemma singleArmPolicy_witnessLPSol_toReal (i s a : Fin 2) :
    (witnessWCMDP.singleArmPolicy witnessLPSol isLPFeasible_witnessLPSol i s a).toReal =
      if a = 1 then 2 / 3 else 1 / 3 := by
  rw [singleArmPolicy_apply_toReal]
  have hμ : 0 < ∑ a' : Fin 2, witnessLPSol i s a' := by
    rw [← armStationaryDist_def, armStationaryDist_witnessLPSol_eq]
    fin_cases i <;> fin_cases s <;> simp [witnessStatDist]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hμ h, ← armStationaryDist_def,
    armStationaryDist_witnessLPSol_eq, witnessLPSol]
  have hne : witnessStatDist i s ≠ 0 := by
    fin_cases i <;> fin_cases s <;> simp [witnessStatDist]
  field_simp [hne]

private lemma armTransitionMatrix_witnessLPSol_eval (i s s' : Fin 2) :
    witnessWCMDP.armTransitionMatrix witnessLPSol isLPFeasible_witnessLPSol i s s' =
      if i = 0 then (if s = s' then 7 / 12 else 5 / 12)
      else if s = 0 then (if s' = 0 then 7 / 18 else 11 / 18)
      else (if s' = 0 then 11 / 36 else 25 / 36) := by
  rw [armTransitionMatrix_apply, Fin.sum_univ_two]
  simp only [singleArmPolicy_witnessLPSol_toReal]
  fin_cases i <;> fin_cases s <;> fin_cases s' <;>
    simp [witnessWCMDP, witnessKernel] <;> norm_num

private lemma armTransitionMatrix_witnessLPSol_pos (i s s' : Fin 2) :
    0 < witnessWCMDP.armTransitionMatrix witnessLPSol isLPFeasible_witnessLPSol i s s' := by
  rw [armTransitionMatrix_witnessLPSol_eval]
  fin_cases i <;> fin_cases s <;> fin_cases s' <;> simp

private lemma isUnichain_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hpos : ∀ x y : S, 0 < P x y) :
    P.IsUnichain :=
  (Matrix.isUnichain_iff_exists_forall_pow_pos hStoch).mpr
    ⟨Classical.arbitrary S, fun x ↦ ⟨1, by simpa using hpos x (Classical.arbitrary S)⟩⟩

private lemma isClosedClassAperiodic_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hU : P.IsUnichain) (hpos : ∀ x y : S, 0 < P x y) :
    IsClosedClassAperiodic P hU := by
  have hpow : ∀ k : ℕ, 1 ≤ k → ∀ x y : S, 0 < (P ^ k) x y := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro x y
      rcases m with _ | n
      · simpa using hpos x y
      · rw [pow_succ, Matrix.mul_apply]
        have : Nonempty S := ⟨x⟩
        exact Finset.sum_pos
          (fun z _ ↦ mul_pos (ih (Nat.succ_le_succ (Nat.zero_le n)) x z) (hpos z y))
          Finset.univ_nonempty
  exact fun x _ ↦ ⟨1, fun k hk ↦ hpow k hk x x⟩

/-- Joint verification of Assumption 1 (`IsUniformlyMixingUnichain`) for `(witnessWCMDP,
witnessLPSol)` with uniform mixing-time bound `τ = 1`. -/
theorem isUniformlyMixingUnichain_witnessLPSol :
    witnessWCMDP.IsUniformlyMixingUnichain witnessLPSol isLPFeasible_witnessLPSol 1 := by
  have hu : ∀ i : Fin 2,
      (witnessWCMDP.armTransitionMatrix witnessLPSol isLPFeasible_witnessLPSol i).IsUnichain :=
    fun i ↦ isUnichain_of_pos
      (witnessWCMDP.isStochasticMatrix_armTransitionMatrix witnessLPSol isLPFeasible_witnessLPSol i)
      (armTransitionMatrix_witnessLPSol_pos i)
  refine ⟨le_rfl, hu, fun i ↦ isClosedClassAperiodic_of_pos (hu i)
    (armTransitionMatrix_witnessLPSol_pos i), fun i ↦ ?_⟩
  refine Matrix.mixingTime_le_of_le ?_
  rw [Matrix.maxTvDist_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  rw [pow_one, ProbabilityTheory.tvDistVec_apply, Fin.sum_univ_two]
  simp only [armTransitionMatrix_witnessLPSol_eval, armStationaryDist_witnessLPSol_eq,
    witnessStatDist]
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h12 : (1 / 12 : ℝ) ≤ 1 / (2 * Real.exp 1) := by
    rw [div_le_div_iff₀ (by norm_num) (mul_pos two_pos (Real.exp_pos 1))]
    linarith
  have htv : (1 / 2 : ℝ) * (|(if i = 0 then (if s = 0 then 7 / 12 else 5 / 12)
        else if s = 0 then 7 / 18 else 11 / 36) -
        (if i = 0 then 1 / 2 else 1 / 3)| +
      |(if i = 0 then (if s = 1 then 7 / 12 else 5 / 12)
        else if s = 0 then 11 / 18 else 25 / 36) -
        (if i = 0 then 1 / 2 else 2 / 3)|) ≤ 1 / 12 := by
    fin_cases i <;> fin_cases s <;> simp <;> norm_num
  exact htv.trans h12

/-- Joint instantiation of Theorem 1 (`thm:opt-gap-bound`) on `witnessWCMDP`: the long-run average
reward under Algorithm 2 exists and satisfies the explicit $O(1/\sqrt{N})$ bound. -/
theorem witnessWCMDP_optimalityGap_le (s₀ : Fin 2 → Fin 2) :
    witnessWCMDP.HasAvgReward
        (witnessWCMDP.idPolicyWithReassignment witnessLPSol
          isOptimalLPSolution_witnessLPSol.1).toHistoryPolicy s₀ ∧
      witnessWCMDP.optimalAvgReward s₀ -
          witnessWCMDP.avgReward
            (witnessWCMDP.idPolicyWithReassignment witnessLPSol
              isOptimalLPSolution_witnessLPSol.1).toHistoryPolicy s₀ ≤
        witnessWCMDP.idGapConst 1 / Real.sqrt 2 :=
  witnessWCMDP.idPolicyWithReassignment_optimalityGap_le
    isOptimalLPSolution_witnessLPSol isUniformlyMixingUnichain_witnessLPSol s₀

/-- Joint instantiation of Proposition 1 (`prop:finite-time-bound`) on `witnessWCMDP` for every
finite horizon `T ≥ 1`. -/
theorem witnessWCMDP_finiteTime_optimalityGap_le (s₀ : Fin 2 → Fin 2) {T : ℕ} (hT : 1 ≤ T) :
    witnessWCMDP.optimalAvgReward s₀ -
        witnessWCMDP.finiteHorizonAvgReward
          (witnessWCMDP.idPolicyWithReassignment witnessLPSol
            isOptimalLPSolution_witnessLPSol.1).toHistoryPolicy s₀ T ≤
      witnessWCMDP.idGapConst 1 / Real.sqrt 2 + witnessWCMDP.finiteTimeGapConst 1 / T :=
  witnessWCMDP.idPolicyWithReassignment_finiteTime_optimalityGap_le
    isOptimalLPSolution_witnessLPSol isUniformlyMixingUnichain_witnessLPSol s₀ hT

end WitnessMixing

end WCMDP

end Papers.arxiv_2502_06072
