module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Jagadeesan, Davide Viviano,
   "Publication Design with Incentives in Mind", arXiv:2504.21156 (v2),
   https://arxiv.org/abs/2504.21156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21156.DesignComparison
public import Papers.arxiv_2504_21156.OptimalManipulation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Incentive Costs and Pre-Specification Versus Manipulability

This module formalizes Section 5 and Appendix C of `arXiv:2504.21156v2`:

1. Properties of `incentiveCost η c_a E = optimalDesignLoss η c_a E - optimalDesignLoss η c_a E'`
   (`nonneg`, zero on cheap designs, strict positivity when `tailProb < E.cost`, and monotonicity
   in `E.cost`).
2. Attainment and upper-bound interface for `optimalManipLoss η c_a c_m S` via the optimal linearly
   smoothed cutoff equilibrium of Theorem 2(a).
3. Proposition 10 (`\label{prop:comparison_pap}`, `main_arxiv.tex:1162–1170`):
   * Part (a): if `E` is cheap (or more generally `incentiveCost η c_a E = 0`), then the verifiable
     experiment strictly dominates the manipulable observational study
     (`optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr`).
   * Part (b): if `incentiveCost η c_a E > (1 + 2 * (E.stdErr : ℝ) * c_m) / c_m ^ 2`, then the
     manipulable observational study strictly dominates the verifiable experiment
     (`optimalManipLoss η c_a c_m E.stdErr < optimalDesignLoss η c_a E`).
4. Section 6.1 parameter calibration equivalences (`bunchingCalibration_c_m_eq_iff` and
   `quantileCalibration_threshold_eq_iff`) and joint intended-domain non-vacuity witnesses for
   Proposition 10(a), Proposition 10(b), and the Section 6 medical calibration.

## Main declarations

* `Papers.arxiv_2504_21156.incentiveCost_nonneg`,
  `Papers.arxiv_2504_21156.incentiveCost_eq_zero_of_isCheap`,
  `Papers.arxiv_2504_21156.incentiveCost_pos_of_tailProb_lt`,
  `Papers.arxiv_2504_21156.cost_le_tailProb_of_incentiveCost_eq_zero`,
  `Papers.arxiv_2504_21156.errata_section5_boundary_incentiveCost_zero`,
  `Papers.arxiv_2504_21156.incentiveCost_mono_cost`:
  analytical properties of `incentiveCost` and equality-boundary counterexample.
* `Papers.arxiv_2504_21156.exists_optimalManipEquilibrium_achieving_loss`,
  `Papers.arxiv_2504_21156.optimalManipLoss_le`:
  attainment and upper-bound interface for `optimalManipLoss`.
* `Papers.arxiv_2504_21156.optimalDesignLoss_lt_optimalManipLoss_of_isCheap`,
  `Papers.arxiv_2504_21156.optimalDesignLoss_lt_optimalManipLoss_of_incentiveCost_eq_zero`,
  `Papers.arxiv_2504_21156.optimalManipLoss_lt_optimalDesignLoss_of_incentiveCost_gt`:
  Proposition 10(a) and Proposition 10(b).
* `Papers.arxiv_2504_21156.bunchingCalibration_c_m_eq_iff`,
  `Papers.arxiv_2504_21156.quantileCalibration_threshold_eq_iff`,
  `Papers.arxiv_2504_21156.exists_preAnalysis_cheap_witness`,
  `Papers.arxiv_2504_21156.exists_preAnalysis_expensive_dominates_witness`,
  `Papers.arxiv_2504_21156.exists_medicalCalibration_witness`:
  Section 6.1 calibration equations and joint intended-domain non-vacuity witnesses.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  Section 5 (`\label{set:pre_analysis}`, Definition 6 at `main_arxiv.tex:1155–1156`,
  `\label{prop:comparison_pap}` at `main_arxiv.tex:1162–1170`), Section 6.1
  (`main_arxiv.tex:1208–1228`), and Appendix C (`\label{proof:pre_analysis}`,
  `main_arxiv.tex:2424–2480`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2504_21156

public section

private lemma typeVar_pos''' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (0 : ℝ) < (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) := by
  change 0 < η ^ 2 + (S : ℝ) ^ 2; positivity

private lemma typeVar_ne_zero''' {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := by
  exact_mod_cast (typeVar_pos''' hη S).ne'

private lemma gammaStar_pos''' {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]; have : 0 < √c_a := Real.sqrt_pos.mpr hca; positivity

private lemma tailProb_zeroCostCounterpart {η : ℝ} {E : ResearchDesign} (hE : IsUnbiased E)
    (t : ℝ) :
    tailProb η (zeroCostCounterpart E) t = tailProb η E t := by
  rw [tailProb_eq_obsLaw, tailProb_eq_obsLaw, obsLaw_def, obsLaw_def,
    isUnbiased_iff.mp (isUnbiased_zeroCostCounterpart E), isUnbiased_iff.mp hE,
    zeroCostCounterpart_stdErr]

private lemma isCheap_zeroCostCounterpart {η c_a : ℝ} (hη : 0 < η) (E : ResearchDesign) :
    IsCheap η c_a (zeroCostCounterpart E) := by
  rw [isCheap_iff]
  refine ⟨isUnbiased_zeroCostCounterpart E, ?_⟩
  rw [zeroCostCounterpart_cost]
  exact tailProb_pos hη (isUnbiased_zeroCostCounterpart E) _

/-! ### Section 1: Analytical properties of `incentiveCost` -/

/-- For any unbiased design `E` with `0 ≤ E.cost ≤ 1` (`0 < η`, `0 < c_a`), the incentive cost
`incentiveCost η c_a E` is nonnegative. -/
theorem incentiveCost_nonneg {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) {E : ResearchDesign}
    (hE : IsUnbiased E) (hcost0 : 0 ≤ E.cost) (hcost1 : E.cost ≤ 1) :
    0 ≤ incentiveCost η c_a E := by
  rw [incentiveCost_def]
  have hle := optimalDesignLoss_mono_cost hη hca (isUnbiased_zeroCostCounterpart E) hE
    (zeroCostCounterpart_stdErr E) (by simp [hcost0]) hcost1
  linarith

/-- Whenever `E` is a cheap design (`0 < η`, `0 < c_a`), `incentiveCost η c_a E = 0`. -/
theorem incentiveCost_eq_zero_of_isCheap {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    {E : ResearchDesign} (hcheap : IsCheap η c_a E) :
    incentiveCost η c_a E = 0 := by
  have hE : IsUnbiased E := (isCheap_iff.mp hcheap).1
  have hE'_cheap := isCheap_zeroCostCounterpart (c_a := c_a) hη E
  rw [incentiveCost_def, optimalDesignLoss_of_isCheap hη hca hcheap,
    optimalDesignLoss_of_isCheap hη hca hE'_cheap, zeroCostCounterpart_stdErr,
    tailProb_zeroCostCounterpart hE, sub_self]

/-- Whenever `E` is unbiased with `E.cost ≤ 1` and
`tailProb η E (gammaStar η c_a E.stdErr) < E.cost` (strictly expensive),
`0 < incentiveCost η c_a E`. -/
theorem incentiveCost_pos_of_tailProb_lt {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    {E : ResearchDesign} (hE : IsUnbiased E) (hcost1 : E.cost ≤ 1)
    (hlt : tailProb η E (gammaStar η c_a E.stdErr) < E.cost) :
    0 < incentiveCost η c_a E := by
  rw [incentiveCost_def]
  let E' := zeroCostCounterpart E
  have hE'_cheap := isCheap_zeroCostCounterpart (c_a := c_a) hη E
  have hE_exp : IsExpensive η c_a E := isExpensive_iff.mpr ⟨hE, hlt.le⟩
  let pE := thresholdRule (optCutoff η c_a E)
  let pE' := thresholdRule (optCutoff η c_a E')
  have hpE_rule : IsPublicationRule pE := isPublicationRule_thresholdRule _
  have hpE'_rule : IsPublicationRule pE' := isPublicationRule_thresholdRule _
  have hloss_E : optimalDesignLoss η c_a E = expectedPlannerLoss η c_a E pE :=
    optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hca hE hcost1
  have hloss_E' : optimalDesignLoss η c_a E' = expectedPlannerLoss η c_a E' pE' :=
    optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hca (isUnbiased_zeroCostCounterpart E)
      (by simp [E'])
  have hobs_eq : obsLaw η E = obsLaw η E' := by
    rw [obsLaw_def, obsLaw_def, isUnbiased_iff.mp hE,
      isUnbiased_iff.mp (isUnbiased_zeroCostCounterpart E), zeroCostCounterpart_stdErr]
  have hE'_cost0 : E'.cost ≤ 1 := by simp [E']
  have hopt_E' := isConstrainedOptimalRule_thresholdRule_optCutoff hη hca
    (isUnbiased_zeroCostCounterpart E) hE'_cost0
  have hIR_E_for_E' : 0 ≤ expectedResearcherPayoff η E' pE := by
    rw [expectedResearcherPayoff_eq_integral_obsLaw η E' hpE_rule, zeroCostCounterpart_cost,
      sub_zero, ← hobs_eq]
    have hpE_ir := (isConstrainedOptimalRule_def η c_a E pE ▸
      isConstrainedOptimalRule_thresholdRule_optCutoff hη hca hE hcost1).2.1
    rw [expectedResearcherPayoff_eq_integral_obsLaw η E hpE_rule] at hpE_ir
    have hcost_pos : 0 ≤ E.cost := (tailProb_pos hη hE _).le.trans hlt.le
    linarith
  have hle := (isConstrainedOptimalRule_def η c_a E' pE' ▸ hopt_E').2.2 pE hpE_rule hIR_E_for_E'
  have hloss_pE_eq : expectedPlannerLoss η c_a E' pE = expectedPlannerLoss η c_a E pE := by
    rw [expectedPlannerLoss_eq_integral_obsLaw hη c_a (isUnbiased_zeroCostCounterpart E) hpE_rule,
      expectedPlannerLoss_eq_integral_obsLaw hη c_a hE hpE_rule,
      zeroCostCounterpart_stdErr, hobs_eq]
  have hne : expectedPlannerLoss η c_a E' pE' ≠ expectedPlannerLoss η c_a E' pE := by
    intro heq
    have hpE_opt_E' : IsConstrainedOptimalRule η c_a E' pE := by
      rw [isConstrainedOptimalRule_def]
      refine ⟨hpE_rule, hIR_E_for_E', fun q hq hIRq ↦ ?_⟩
      rw [← heq]
      exact (isConstrainedOptimalRule_def η c_a E' pE' ▸ hopt_E').2.2 q hq hIRq
    have hae := ae_eq_thresholdRule_optCutoff_of_isConstrainedOptimalRule hη hca
      (isUnbiased_zeroCostCounterpart E) hE'_cost0 hpE_opt_E'
    have h_int_eq : ∫ x, pE x ∂obsLaw η E' = ∫ x, pE' x ∂obsLaw η E' :=
      integral_congr_ae hae
    have hpay_E : ∫ x, pE x ∂obsLaw η E' = E.cost := by
      rw [← hobs_eq, ← tailProb_optCutoff_of_isExpensive hη hca hcost1 hE_exp, tailProb_eq_obsLaw]
      have hmeas_set : MeasurableSet {x : ℝ | optCutoff η c_a E ≤ |x|} :=
        isClosed_le continuous_const continuous_abs |>.measurableSet
      have heq_ind : pE = Set.indicator {x : ℝ | optCutoff η c_a E ≤ |x|} (fun _ ↦ (1 : ℝ)) := by
        ext x; simp_rw [pE, thresholdRule_def, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [heq_ind, integral_indicator hmeas_set]
      simp [Measure.real]
    have hpay_E' : ∫ x, pE' x ∂obsLaw η E' = tailProb η E (gammaStar η c_a E.stdErr) := by
      have hcut' : optCutoff η c_a E' = gammaStar η c_a E.stdErr := by
        simpa [E'] using optCutoff_eq_gammaStar_of_isCheap hη hca hE'_cheap
      rw [← tailProb_zeroCostCounterpart hE, tailProb_eq_obsLaw]
      change ∫ x, thresholdRule (optCutoff η c_a E') x ∂obsLaw η E' = _
      rw [hcut']
      have hmeas_set : MeasurableSet {x : ℝ | gammaStar η c_a E.stdErr ≤ |x|} :=
        isClosed_le continuous_const continuous_abs |>.measurableSet
      have heq_ind : thresholdRule (gammaStar η c_a E.stdErr) =
          Set.indicator {x : ℝ | gammaStar η c_a E.stdErr ≤ |x|} (fun _ ↦ (1 : ℝ)) := by
        ext x; simp_rw [thresholdRule_def, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [heq_ind, integral_indicator hmeas_set]
      simp [Measure.real, E']
    linarith
  have hlt_loss := lt_of_le_of_ne hle hne
  linarith

/-- If `E` is unbiased with `E.cost ≤ 1` and `incentiveCost η c_a E = 0`, then
`E.cost ≤ tailProb η E (gammaStar η c_a E.stdErr)`. -/
theorem cost_le_tailProb_of_incentiveCost_eq_zero {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    {E : ResearchDesign} (hE : IsUnbiased E) (hcost1 : E.cost ≤ 1)
    (hIC0 : incentiveCost η c_a E = 0) :
    E.cost ≤ tailProb η E (gammaStar η c_a E.stdErr) := by
  by_contra! hlt
  have hpos := incentiveCost_pos_of_tailProb_lt hη hca hE hcost1 hlt
  linarith

/-- Boundary counterexample to the Section 5 prose remark (`main_arxiv.tex:1158`) claiming
`IC(E) > 0` for all expensive designs: at `η = 1`, `c_a = 1`, `E.stdErr = 1`, and
`E.cost = tailProb 1 E (gammaStar 1 1 1)`, `E` is unbiased and formally `IsExpensive 1 1 E` with
`0 < E.cost < 1`, yet `incentiveCost 1 1 E = 0`. -/
theorem errata_section5_boundary_incentiveCost_zero :
    let γ := gammaStar 1 1 1
    let c₀ := tailProb 1 { stdErr := 1, bias := 0, cost := 0 } γ
    let E : ResearchDesign := { stdErr := 1, bias := 0, cost := c₀ }
    (0 : ℝ) < 1 ∧ 0 < E.stdErr ∧ 0 < E.cost ∧ E.cost < 1 ∧
      IsExpensive 1 1 E ∧ incentiveCost 1 1 E = 0 := by
  dsimp only
  let E₀ : ResearchDesign := { stdErr := 1, bias := 0, cost := 0 }
  let γ := gammaStar 1 1 1
  let c₀ := tailProb 1 E₀ γ
  let E : ResearchDesign := { stdErr := 1, bias := 0, cost := c₀ }
  have hE₀ : IsUnbiased E₀ := isUnbiased_iff.mpr rfl
  have hE : IsUnbiased E := isUnbiased_iff.mpr rfl
  have htail_eq : tailProb 1 E γ = c₀ := by
    dsimp [c₀]; rw [tailProb_eq_obsLaw, tailProb_eq_obsLaw, obsLaw_def, obsLaw_def]
  have hc₀_pos : 0 < c₀ := tailProb_pos one_pos hE₀ γ
  have hc₀_lt1 : c₀ < 1 := by
    have hγ_pos : 0 < γ := gammaStar_pos''' one_pos one_pos 1
    rw [show c₀ = tailProb 1 E₀ γ from rfl, tailProb_eq_two_mul_one_sub_cdf one_pos hE₀ hγ_pos.le]
    have hcdf : 1 / 2 < cdf (gaussianReal 0 1) (γ / √((E₀.stdErr : ℝ) ^ 2 + 1 ^ 2)) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by positivity)
    linarith
  have hexp : IsExpensive 1 1 E := by rw [isExpensive_iff]; exact ⟨hE, htail_eq.le⟩
  have hE'_cheap : IsCheap 1 1 (zeroCostCounterpart E) :=
    isCheap_zeroCostCounterpart (c_a := 1) one_pos E
  have hIC0 : incentiveCost 1 1 E = 0 := by
    rw [incentiveCost_def, optimalDesignLoss_of_isExpensive one_pos one_pos hc₀_lt1.le hexp,
      optimalDesignLoss_of_isCheap one_pos one_pos hE'_cheap, zeroCostCounterpart_stdErr,
      tailProb_zeroCostCounterpart hE, htail_eq, sub_self]
  exact ⟨one_pos, by simp, hc₀_pos, hc₀_lt1, hexp, hIC0⟩

/-- Holding residual standard error fixed (`E₁.stdErr = E₂.stdErr`), `incentiveCost η c_a` is
non-decreasing in researcher cost `E.cost` across unbiased designs with `E₁.cost ≤ E₂.cost ≤ 1`
(`0 < η`, `0 < c_a`). -/
theorem incentiveCost_mono_cost {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    {E₁ E₂ : ResearchDesign} (hE₁ : IsUnbiased E₁) (hE₂ : IsUnbiased E₂)
    (hstd : E₁.stdErr = E₂.stdErr) (hcost : E₁.cost ≤ E₂.cost) (hcost1 : E₂.cost ≤ 1) :
    incentiveCost η c_a E₁ ≤ incentiveCost η c_a E₂ := by
  rw [incentiveCost_def, incentiveCost_def]
  have hzero_eq : zeroCostCounterpart E₁ = zeroCostCounterpart E₂ := by
    ext <;> simp [hstd]
  rw [hzero_eq]
  linarith [optimalDesignLoss_mono_cost hη hca hE₁ hE₂ hstd hcost hcost1]

/-! ### Section 2: `optimalManipLoss` attainment and Proposition 10 -/

private lemma optimalManipLoss_eq_expectedManipLoss_of_eq {η c_a c_m : ℝ}
    {S : ℝ≥0} {pStar : ℝ → ℝ} {σStar : ℝ → Option ℝ}
    (hopt : IsOptimalManipEquilibrium η c_a c_m 0 S pStar σStar) :
    optimalManipLoss η c_a c_m S = expectedManipLoss η c_a S pStar σStar := by
  rw [optimalManipLoss_def]
  have hopt' := hopt; rw [isOptimalManipEquilibrium_def] at hopt'
  refine IsLeast.csInf_eq ⟨⟨pStar, σStar, hopt'.1, hopt'.2.1, rfl⟩, ?_⟩
  rintro _ ⟨q, τ, hq, hτ, rfl⟩
  exact hopt'.2.2 q τ hq hτ

/-- For any `η > 0`, `c_a > 0`, `c_m > 0`, and `S : ℝ≥0`, `optimalManipLoss η c_a c_m S` is
attained by the optimal linearly smoothed cutoff equilibrium from Theorem 2(a). -/
theorem exists_optimalManipEquilibrium_achieving_loss {η c_a c_m : ℝ}
    (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m) (S : ℝ≥0) :
    ∃ uStar ∈ Set.Ioo (0 : ℝ) 1,
      let xStar := gammaStar η c_a S + (1 - 0 - uStar) / c_m
      let pStar := linearlySmoothedCutoff xStar c_m
      let σStar := smoothedCutoffBestResponse η c_a c_m 0 S uStar
      IsOptimalManipEquilibrium η c_a c_m 0 S pStar σStar ∧
        optimalManipLoss η c_a c_m S = expectedManipLoss η c_a S pStar σStar := by
  have hset : InManipSetting η c_a c_m 0 := by
    rw [inManipSetting_def]; exact ⟨hη, hca, hcm, le_rfl, one_pos⟩
  obtain ⟨uStar, hu_ioo, _, hopt⟩ := exists_optimalManipEquilibrium_linearlySmoothedCutoff hset S
  refine ⟨uStar, by simpa using hu_ioo, hopt, ?_⟩
  exact optimalManipLoss_eq_expectedManipLoss_of_eq hopt

/-- Any Borel publication rule `q` and planner-preferred researcher best response `τ` (at `C_0 = 0`)
upper bounds `optimalManipLoss η c_a c_m S`. -/
theorem optimalManipLoss_le {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {q : ℝ → ℝ} (hq : IsPublicationRule q) {τ : ℝ → Option ℝ}
    (hτ : IsPlannerPreferredBestResponse η c_a c_m 0 S q τ) :
    optimalManipLoss η c_a c_m S ≤ expectedManipLoss η c_a S q τ := by
  obtain ⟨_, _, hopt, heq⟩ := exists_optimalManipEquilibrium_achieving_loss hη hca hcm S
  rw [heq]
  exact ((isOptimalManipEquilibrium_def _ _ _ _ _ _ _).mp hopt).2.2 q τ hq hτ

private lemma posteriorWeight_sq_mul_gammaStar_sq''' {η c_a : ℝ} (hη : 0 < η) (hca : 0 ≤ c_a)
    (S : ℝ≥0) : posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2 = c_a := by
  rw [posteriorWeight_def, gammaStar_def, mul_pow, Real.sq_sqrt hca]
  have h1 : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have h2 : η ≠ 0 := hη.ne'
  field_simp

private lemma optimalDesignLoss_zeroCost_eq_integral {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (S : ℝ≥0) :
    let E' : ResearchDesign := { stdErr := S, bias := 0, cost := 0 }
    optimalDesignLoss η c_a E' =
      η ^ 2 + ∫ y,
        (if |y| ≤ gammaStar η c_a S then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2)
        ∂gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) := by
  intro E'
  have hE' : IsUnbiased E' := isUnbiased_iff.mpr rfl
  have hcheap : IsCheap η c_a E' := by
    rw [isCheap_iff]; exact ⟨hE', by simpa [E'] using tailProb_pos hη hE' _⟩
  rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hca hE' (by simp [E']),
    optCutoff_eq_gammaStar_of_isCheap hη hca hcheap,
    expectedPlannerLoss_eq_integral_obsLaw hη c_a hE' (isPublicationRule_thresholdRule _)]
  have hobs : obsLaw η E' = gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) := by
    rw [obsLaw_def, isUnbiased_iff.mp hE']
  rw [hobs]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hw2 : posteriorWeight η S ^ 2 = η ^ 4 / ((S : ℝ) ^ 2 + η ^ 2) ^ 2 := by
    rw [posteriorWeight_def, div_pow]; ring
  rw [← hw2]
  change (c_a - posteriorWeight η S ^ 2 * y ^ 2) * thresholdRule (gammaStar η c_a S) y =
    if |y| ≤ gammaStar η c_a S then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2
  by_cases hlt : |y| < gammaStar η c_a S
  · rw [thresholdRule_of_lt hlt, ite_eq_left hlt.le, mul_zero]
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with heq | hgt
    · rw [thresholdRule_of_le hlt, ite_eq_left (by linarith : |y| ≤ gammaStar η c_a S), mul_one,
        show y ^ 2 = gammaStar η c_a S ^ 2 by rw [← sq_abs y, heq],
        posteriorWeight_sq_mul_gammaStar_sq''' hη hca.le S, sub_self]
    · rw [thresholdRule_of_le hlt, ite_eq_right (not_le.mpr hgt), mul_one]

/-- Proposition 10(a) (`\label{prop:comparison_pap}`, `main_arxiv.tex:1165–1166`): in Setting 3,
if `E` is cheap (so `incentiveCost η c_a E = 0`), then
`optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr`. -/
theorem optimalDesignLoss_lt_optimalManipLoss_of_isCheap {η c_a c_m : ℝ}
    (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m) {E : ResearchDesign}
    (hcheap : IsCheap η c_a E) :
    optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr := by
  have hset : InManipSetting η c_a c_m 0 := by
    rw [inManipSetting_def]; exact ⟨hη, hca, hcm, le_rfl, one_pos⟩
  obtain ⟨uStar, hu_ioo, _, heq_loss⟩ :=
    exists_optimalManipEquilibrium_achieving_loss hη hca hcm E.stdErr
  have hu_icc : uStar ∈ Set.Icc (0 : ℝ) (1 - 0) := by
    rw [sub_zero]; exact ⟨hu_ioo.1.le, hu_ioo.2.le⟩
  rw [heq_loss, ← smoothedCutoffExpectedLoss_def,
    smoothedCutoffExpectedLoss_eq_integral hset E.stdErr hu_icc]
  have hE_eq_zero : optimalDesignLoss η c_a E =
      optimalDesignLoss η c_a (zeroCostCounterpart E) := by
    have hIC := incentiveCost_eq_zero_of_isCheap hη hca hcheap
    rw [incentiveCost_def] at hIC; linarith
  have hE0_int := optimalDesignLoss_zeroCost_eq_integral hη hca E.stdErr
  have hE0_eq : zeroCostCounterpart E = { stdErr := E.stdErr, bias := 0, cost := 0 } :=
    zeroCostCounterpart_def E
  rw [← hE0_eq] at hE0_int
  rw [hE_eq_zero, hE0_int]
  set γ := gammaStar η c_a E.stdErr
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + E.stdErr ^ 2)
  let f₀ : ℝ → ℝ := fun y ↦ if |y| ≤ γ then 0 else c_a - posteriorWeight η E.stdErr ^ 2 * y ^ 2
  let f₁ : ℝ → ℝ := smoothedExcessIntegrand η c_a c_m 0 E.stdErr uStar
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_const (by fun_prop)
  have hγ_pos : 0 < γ := gammaStar_pos''' hη hca E.stdErr
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq''' hη hca.le E.stdErr
  have hω2_pos : 0 < posteriorWeight η E.stdErr ^ 2 := by rw [posteriorWeight_def]; positivity
  have hf₀_int : Integrable f₀ μY := by
    refine (integrable_dom_gaussian (c_a := c_a) E.stdErr).mono' hf₀_meas.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [f₀]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_zero]; positivity
    · push Not at h
      have hsq : γ ^ 2 < y ^ 2 := by nlinarith [sq_abs y]
      have hneg : c_a - posteriorWeight η E.stdErr ^ 2 * y ^ 2 ≤ 0 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonpos hneg]
      nlinarith
  have hf₁_int : Integrable f₁ μY := integrable_smoothedExcessIntegrand hset E.stdErr uStar
  have hpt_le : ∀ y, f₀ y ≤ f₁ y := by
    intro y
    dsimp only [f₀, f₁]
    rw [smoothedExcessIntegrand_def]
    rcases le_or_gt |y| γ with hy_le | hy_gt
    · rw [ite_eq_left hy_le]
      split_ifs with hcut
      · exact le_rfl
      · push Not at hcut
        have hv : min 1 (uStar + 0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 := by
          have : 0 < uStar + c_m * (|y| - γ) := by
            have h1 := mul_lt_mul_of_pos_left (by linarith : -(uStar / c_m) < |y| - γ) hcm
            field_simp [hcm.ne'] at h1; linarith
          exact ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        rw [condLossStar_eq_of_le hη hca hcm E.stdErr hy_le hv]
        have hsq : y ^ 2 ≤ γ ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
        exact mul_nonneg (by nlinarith) hv.1
    · rw [ite_eq_right (not_le.mpr hy_gt)]
      have hcut : ¬ |y| ≤ γ - uStar / c_m := by
        have : 0 < uStar / c_m := div_pos hu_ioo.1 hcm
        exact not_le.mpr (by linarith)
      rw [ite_eq_right hcut]
      have hv_icc : min 1 (uStar + 0 + c_m * (|y| - γ)) ∈ Set.Icc 0 1 :=
        ⟨le_min zero_le_one (by nlinarith [hu_ioo.1]), min_le_left _ _⟩
      obtain ⟨hp_m, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm E.stdErr y hv_icc
      rw [← hach]
      have hneg_base : c_a - posteriorWeight η E.stdErr ^ 2 * y ^ 2 ≤ 0 := by
        have hsq : γ ^ 2 < y ^ 2 := by nlinarith [sq_abs y]
        nlinarith
      have hp1 : (c_a - posteriorWeight η E.stdErr ^ 2 * y ^ 2) * 1 ≤
          (c_a - posteriorWeight η E.stdErr ^ 2 * y ^ 2) *
            optManipPubProb η c_a c_m E.stdErr y (min 1 (uStar + 0 + c_m * (|y| - γ))) := by
        nlinarith [hp_m.2]
      have hbias : 0 ≤ posteriorWeight η E.stdErr ^ 2 *
          optManipBias η c_a c_m E.stdErr y (min 1 (uStar + 0 + c_m * (|y| - γ))) ^ 2 *
          optManipPubProb η c_a c_m E.stdErr y (min 1 (uStar + 0 + c_m * (|y| - γ))) :=
        mul_nonneg (mul_nonneg hω2_pos.le (sq_nonneg _)) hp_m.1
      linarith
  let a := max 0 (γ - uStar / c_m)
  have ha_lt : a < γ := max_lt hγ_pos (by linarith [div_pos hu_ioo.1 hcm])
  have hstrict_on : ∀ y ∈ Set.Ioo a γ, 0 < f₁ y - f₀ y := by
    intro y hy
    have hy_pos : 0 < y := (le_max_left _ _).trans_lt hy.1
    have hy_abs : |y| = y := abs_of_pos hy_pos
    have hy_le : |y| ≤ γ := by rw [hy_abs]; exact hy.2.le
    have hy_gt_cut : ¬ |y| ≤ γ - uStar / c_m := by
      rw [hy_abs]; exact not_le.mpr ((le_max_right _ _).trans_lt hy.1)
    dsimp only [f₀, f₁]
    rw [smoothedExcessIntegrand_def, ite_eq_left hy_le, ite_eq_right hy_gt_cut, sub_zero]
    have hv_pos : 0 < uStar + 0 + c_m * (|y| - γ) := by
      have h1 := mul_lt_mul_of_pos_left
        (by linarith [not_le.mp hy_gt_cut] : -(uStar / c_m) < |y| - γ) hcm
      field_simp [hcm.ne'] at h1; linarith
    exact condLossStar_pos_of_lt hη hca hcm E.stdErr (by rw [hy_abs]; exact hy.2)
      ⟨lt_min zero_lt_one hv_pos, min_le_left _ _⟩
  have hlt_int : ∫ y, f₀ y ∂μY < ∫ y, f₁ y ∂μY := by
    suffices hpos : 0 < ∫ y, (f₁ y - f₀ y) ∂μY by
      rw [integral_sub hf₁_int hf₀_int] at hpos; linarith
    have hge_nonneg : ∀ y, 0 ≤ f₁ y - f₀ y := fun y ↦ sub_nonneg.mpr (hpt_le y)
    have hsplit := integral_add_compl (s := Set.Ioo a γ) (μ := μY)
      measurableSet_Ioo (hf₁_int.sub hf₀_int)
    have hcompl_nn : 0 ≤ ∫ y in (Set.Ioo a γ)ᶜ, (f₁ y - f₀ y) ∂μY :=
      setIntegral_nonneg measurableSet_Ioo.compl fun y _ ↦ hge_nonneg y
    have hIoo_pos : 0 < ∫ y in Set.Ioo a γ, (f₁ y - f₀ y) ∂μY := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y ↦ hge_nonneg y)
        (hf₁_int.sub hf₀_int).integrableOn]
      have hmeas_pos : 0 < μY (Set.Ioo a γ) := by
        have hpos := gaussianReal_zero_measure_Ioo_pos (typeVar_ne_zero''' hη E.stdErr) ha_lt
        exact ENNReal.toReal_pos_iff.mp hpos |>.1
      have hsub : Set.Ioo a γ ⊆ Function.support (fun y ↦ f₁ y - f₀ y) ∩ Set.Ioo a γ :=
        fun y hy ↦ ⟨ne_of_gt (hstrict_on y hy), hy⟩
      exact hmeas_pos.trans_le (measure_mono hsub)
    simp only [Pi.sub_apply] at hsplit
    linarith
  linarith

/-- Proposition 10(a) expressed via `incentiveCost`: whenever `incentiveCost η c_a E = 0`,
`optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr`. -/
theorem optimalDesignLoss_lt_optimalManipLoss_of_incentiveCost_eq_zero {η c_a c_m : ℝ}
    (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m) {E : ResearchDesign}
    (hIC0 : incentiveCost η c_a E = 0) :
    optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr := by
  have hE'_cheap := isCheap_zeroCostCounterpart (c_a := c_a) hη E
  have hlt := optimalDesignLoss_lt_optimalManipLoss_of_isCheap hη hca hcm hE'_cheap
  rw [zeroCostCounterpart_stdErr] at hlt
  rw [incentiveCost_def] at hIC0
  have hE_eq : optimalDesignLoss η c_a E = optimalDesignLoss η c_a (zeroCostCounterpart E) := by
    linarith
  rwa [hE_eq]

private lemma integrable_if_gt_gamma {η c_a c_m : ℝ} (S : ℝ≥0) (βFun : ℝ → ℝ)
    (hβ_meas : Measurable βFun) (hβ_abs : ∀ y, |βFun y| ≤ 1 / c_m) :
    let γ := gammaStar η c_a S
    let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
    Integrable (fun y ↦ if γ < |y| then
        c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) μY ∧
      Integrable (fun y ↦ if |y| ≤ γ then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2) μY ∧
      Integrable (fun y ↦ if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) μY := by
  intro γ μY
  have hs_gt : MeasurableSet {y : ℝ | γ < |y|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hs_le : MeasurableSet {y : ℝ | |y| ≤ γ} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hx2 : Integrable (fun y : ℝ ↦ y ^ 2) μY := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq
  have hdom1 : Integrable (fun y : ℝ ↦ |c_a| + posteriorWeight η S ^ 2 * (1 / c_m) ^ 2 +
      posteriorWeight η S ^ 2 * y ^ 2) μY :=
    (integrable_const _).add (hx2.const_mul _)
  have hβ2_le : ∀ y, βFun y ^ 2 ≤ (1 / c_m) ^ 2 := fun y ↦ by
    have : |βFun y| ^ 2 ≤ (1 / c_m) ^ 2 := by nlinarith [abs_nonneg (βFun y), hβ_abs y]
    rwa [sq_abs] at this
  have hω2 : 0 ≤ posteriorWeight η S ^ 2 := sq_nonneg _
  have hm1 : Measurable (fun y ↦ if γ < |y| then
      c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) :=
    Measurable.ite hs_gt ((measurable_const.sub ((measurable_id.pow_const 2).const_mul _)).add
      ((hβ_meas.pow_const 2).const_mul _)) measurable_const
  have hi1 : Integrable (fun y ↦ if γ < |y| then
      c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) μY := by
    refine hdom1.mono' hm1.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs]
      have h1 : |c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2| ≤
          |c_a| + posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 := by
        rw [abs_le]
        constructor
        · nlinarith [neg_abs_le c_a, le_abs_self c_a, sq_nonneg (βFun y), sq_nonneg y]
        · nlinarith [neg_abs_le c_a, le_abs_self c_a, sq_nonneg y]
      exact h1.trans (by nlinarith [hβ2_le y])
    · rw [Real.norm_eq_abs, abs_zero]; positivity
  have hi2 : Integrable (fun y ↦ if |y| ≤ γ then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2)
      μY := by
    refine (integrable_const |c_a| |>.add (hx2.const_mul (posteriorWeight η S ^ 2))).mono'
      (Measurable.ite hs_le measurable_const (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_zero]
      exact add_nonneg (abs_nonneg c_a) (mul_nonneg (sq_nonneg _) (sq_nonneg y))
    · have h1 : |c_a - posteriorWeight η S ^ 2 * y ^ 2| ≤
          |c_a| + posteriorWeight η S ^ 2 * y ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [neg_abs_le c_a, le_abs_self c_a, sq_nonneg y]
      exact h1
  have hi3 : Integrable (fun y ↦ if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0)
      μY := by
    have hm3 : Measurable (fun y ↦ if γ < |y| then
        posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) :=
      Measurable.ite hs_gt ((hβ_meas.pow_const 2).const_mul _) measurable_const
    refine (integrable_const (posteriorWeight η S ^ 2 * (1 / c_m) ^ 2)).mono'
      hm3.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hβ2_le y) hω2
    · rw [Real.norm_eq_abs, abs_zero]; positivity
  exact ⟨hi1, hi2, hi3⟩

private lemma gaussianReal_abs_eq_null {η : ℝ} (hη : 0 < η) (S : ℝ≥0) (γ : ℝ) :
    gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) {y : ℝ | |y| = γ} = 0 := by
  have hv_ne : (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2 : ℝ≥0) ≠ 0 := typeVar_ne_zero''' hη S
  have hsub : {y : ℝ | |y| = γ} ⊆ {γ} ∪ {-γ} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq] at hy
    rcases le_or_gt 0 y with h0 | h0
    · left; exact Set.mem_singleton_iff.mpr (by rwa [abs_of_nonneg h0] at hy)
    · right; rw [abs_of_neg h0] at hy; exact Set.mem_singleton_iff.mpr (by linarith)
  have hsing : ∀ x : ℝ, gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) {x} = 0 := fun x ↦ by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  exact measure_mono_null hsub (measure_union_null (hsing γ) (hsing (-γ)))

/-- Proposition 10(b) (`\label{prop:comparison_pap}`, `main_arxiv.tex:1167–1168`): in Setting 3,
if `E` satisfies
`incentiveCost η c_a E > (1 + 2 * (E.stdErr : ℝ) * c_m) / c_m ^ 2`, then
`optimalManipLoss η c_a c_m E.stdErr < optimalDesignLoss η c_a E`. -/
theorem optimalManipLoss_lt_optimalDesignLoss_of_incentiveCost_gt {η c_a c_m : ℝ}
    (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m) {E : ResearchDesign}
    (hIC : (1 + 2 * (E.stdErr : ℝ) * c_m) / c_m ^ 2 < incentiveCost η c_a E) :
    optimalManipLoss η c_a c_m E.stdErr < optimalDesignLoss η c_a E := by
  let S := E.stdErr
  let γ := gammaStar η c_a S
  let xHat := γ + 1 / c_m
  let p : ℝ → ℝ := thresholdRule xHat
  have hp : IsPublicationRule p := isPublicationRule_thresholdRule xHat
  let βFun : ℝ → ℝ := fun y ↦
    if γ < |y| ∧ |y| < xHat then (if 0 ≤ y then xHat - y else -(xHat + y)) else 0
  let σ : ℝ → Option ℝ := fun y ↦ if γ < |y| then some (βFun y) else none
  have hβ_meas : Measurable βFun := by
    have hs1 : MeasurableSet {y : ℝ | γ < |y| ∧ |y| < xHat} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    have h_eq : βFun = fun y ↦ if y ∈ {y : ℝ | γ < |y| ∧ |y| < xHat} then
        (if y ∈ Set.Ici (0 : ℝ) then xHat - y else -(xHat + y)) else 0 := by
      ext y; simp [βFun]
    rw [h_eq]
    exact Measurable.ite hs1 (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))
      measurable_const
  have hσ_meas : Measurable σ := by
    have hs2 : MeasurableSet {y : ℝ | γ < |y|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have h_eq : σ = fun y ↦ if y ∈ {y : ℝ | γ < |y|} then some (βFun y) else none := by
      ext y; simp [σ]
    rw [h_eq]
    exact Measurable.ite hs2 (Option.measurable_some.comp hβ_meas) measurable_const
  have hγ_pos : 0 < γ := gammaStar_pos''' hη hca S
  have h_y_add_β : ∀ y, γ < |y| → xHat ≤ |y + βFun y| := by
    intro y hy
    dsimp only [βFun]
    split_ifs with hband hy0
    · rw [show y + (xHat - y) = xHat by ring, abs_of_pos (by linarith [div_pos one_pos hcm])]
    · rw [show y + -(xHat + y) = -xHat by ring, abs_neg,
        abs_of_pos (by linarith [div_pos one_pos hcm])]
    · push Not at hband
      simpa [add_zero] using hband hy
  have h_β_abs : ∀ y, |βFun y| ≤ 1 / c_m := by
    intro y
    dsimp only [βFun]
    split_ifs with hband hy0
    · rw [abs_of_nonneg (by rw [abs_of_nonneg hy0] at hband; linarith)]
      rw [abs_of_nonneg hy0] at hband
      dsimp [xHat]; linarith [hband.1]
    · push Not at hy0
      rw [abs_of_neg hy0] at hband
      rw [abs_of_nonpos (by linarith [hband.2])]
      dsimp [xHat]; linarith [hband.1]
    · simp only [abs_zero]; exact div_nonneg zero_le_one hcm.le
  have h_β_abs_gt : ∀ {y}, γ < |y| → |βFun y| = max 0 (xHat - |y|) := by
    intro y hy
    dsimp only [βFun]
    split_ifs with hband hy0
    · rw [abs_of_nonneg hy0] at hband ⊢
      rw [abs_of_pos (by linarith), max_eq_right (by linarith)]
    · push Not at hy0
      rw [abs_of_neg hy0] at hband ⊢
      rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
    · push Not at hband
      have hge := hband hy
      rw [abs_zero, max_eq_left (by linarith)]
  have h_σ_payoff_max : ∀ y d,
      manipResearcherPayoff c_m 0 p y d ≤ manipResearcherPayoff c_m 0 p y (σ y) := by
    intro y d
    have hσ_val : manipResearcherPayoff c_m 0 p y (σ y) =
        if γ < |y| then 1 - c_m * |βFun y| else 0 := by
      dsimp only [σ]
      split_ifs with hy
      · simp only [manipResearcherPayoff_some, add_zero, p]
        rw [thresholdRule_of_le (h_y_add_β y hy)]
      · simp [manipResearcherPayoff_none]
    have hσ_pos_of_gt : γ < |y| → 0 < 1 - c_m * |βFun y| := fun hy ↦ by
      rw [h_β_abs_gt hy]
      rcases le_or_gt (xHat - |y|) 0 with h0 | h0
      · rw [max_eq_left h0, mul_zero, sub_zero]; exact one_pos
      · rw [max_eq_right h0.le]
        have : xHat - |y| < 1 / c_m := by dsimp [xHat]; linarith
        have := mul_lt_mul_of_pos_left this hcm
        field_simp [hcm.ne'] at this; linarith
    have hσ_nonneg : 0 ≤ manipResearcherPayoff c_m 0 p y (σ y) := by
      rw [hσ_val]; split_ifs with hy
      · exact (hσ_pos_of_gt hy).le
      · exact le_rfl
    cases d with
    | none => simpa [manipResearcherPayoff_none] using hσ_nonneg
    | some δ =>
      simp only [manipResearcherPayoff_some, add_zero]
      rcases lt_or_ge |y + δ| xHat with hlt | hge
      · change thresholdRule xHat (y + δ) - c_m * |δ| ≤ _
        rw [thresholdRule_of_lt hlt]
        exact (by nlinarith [abs_nonneg δ] : 0 - c_m * |δ| ≤ 0).trans hσ_nonneg
      · change thresholdRule xHat (y + δ) - c_m * |δ| ≤ _
        rw [thresholdRule_of_le hge]
        have hδ_ge : xHat - |y| ≤ |δ| := by linarith [abs_add_le y δ]
        by_cases hy : γ < |y|
        · rw [hσ_val, ite_eq_left hy, h_β_abs_gt hy]
          have hmax_le : max 0 (xHat - |y|) ≤ |δ| := max_le (abs_nonneg δ) hδ_ge
          nlinarith
        · push Not at hy
          rw [hσ_val, ite_eq_right (not_lt.mpr hy)]
          have hδ_ge1 : 1 / c_m ≤ |δ| := by dsimp [xHat] at hδ_ge; linarith
          have := mul_le_mul_of_nonneg_left hδ_ge1 hcm.le
          field_simp [hcm.ne'] at this; linarith
  have h_σ_tie : ∀ y d,
      manipResearcherPayoff c_m 0 p y (σ y) ≤ manipResearcherPayoff c_m 0 p y d →
      manipCondLoss η c_a S p y (σ y) ≤ manipCondLoss η c_a S p y d := by
    intro y d hge
    have hca_eq := posteriorWeight_sq_mul_gammaStar_sq''' hη hca.le S
    have hω2_pos : 0 < posteriorWeight η S ^ 2 := by rw [posteriorWeight_def]; positivity
    have hσ_eq : manipResearcherPayoff c_m 0 p y d = manipResearcherPayoff c_m 0 p y (σ y) :=
      le_antisymm (h_σ_payoff_max y d) hge
    by_cases hy : γ < |y|
    · have hσ_some : σ y = some (βFun y) := by simp [σ, hy]
      rw [hσ_some] at hσ_eq ⊢
      have hpay_σ : manipResearcherPayoff c_m 0 p y (some (βFun y)) = 1 - c_m * |βFun y| := by
        simp only [manipResearcherPayoff_some, add_zero, p]
        rw [thresholdRule_of_le (h_y_add_β y hy)]
      have hpay_pos : 0 < 1 - c_m * |βFun y| := by
        rw [h_β_abs_gt hy]
        rcases le_or_gt (xHat - |y|) 0 with h0 | h0
        · rw [max_eq_left h0, mul_zero, sub_zero]; exact one_pos
        · rw [max_eq_right h0.le]
          have := mul_lt_mul_of_pos_left (by dsimp [xHat]; linarith : xHat - |y| < 1 / c_m) hcm
          field_simp [hcm.ne'] at this; linarith
      cases d with
      | none => rw [manipResearcherPayoff_none, hpay_σ] at hσ_eq; linarith
      | some δ =>
        rw [manipResearcherPayoff_some, add_zero, hpay_σ] at hσ_eq
        have hpδ1 : p (y + δ) = 1 := by
          rcases lt_or_ge |y + δ| xHat with hlt | hge'
          · have hp0 : p (y + δ) = 0 := thresholdRule_of_lt hlt
            rw [hp0] at hσ_eq
            linarith [mul_nonneg hcm.le (abs_nonneg δ), hpay_pos]
          · exact thresholdRule_of_le hge'
        rw [hpδ1] at hσ_eq
        have hδ_abs : |δ| = |βFun y| := by nlinarith
        have hδ2 : δ ^ 2 = βFun y ^ 2 := by rw [← sq_abs δ, ← sq_abs (βFun y), hδ_abs]
        simp only [manipCondLoss_some, hpδ1, hδ2]
        have hpβ1 : p (y + βFun y) = 1 := thresholdRule_of_le (h_y_add_β y hy)
        rw [hpβ1]
    · push Not at hy
      have hσ_none : σ y = none := by simp [σ, not_lt.mpr hy]
      rw [hσ_none] at hσ_eq ⊢
      rw [manipResearcherPayoff_none] at hσ_eq
      cases d with
      | none => exact le_rfl
      | some δ =>
        simp only [manipCondLoss_none, manipCondLoss_some]
        have hpδ0 : 0 ≤ p (y + δ) := ((isPublicationRule_iff.mp hp).2 (y + δ)).1
        have hsq : y ^ 2 ≤ γ ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
        have hcoef : 0 ≤ posteriorWeight η S ^ 2 * (δ ^ 2 - y ^ 2) + c_a := by
          nlinarith [sq_nonneg δ]
        linarith [mul_nonneg hcoef hpδ0]
  have hσ_br : IsPlannerPreferredBestResponse η c_a c_m 0 S p σ := by
    rw [isPlannerPreferredBestResponse_def]
    exact ⟨hσ_meas, Eventually.of_forall h_σ_payoff_max, Eventually.of_forall h_σ_tie⟩
  have hle_manip : optimalManipLoss η c_a c_m S ≤ expectedManipLoss η c_a S p σ :=
    optimalManipLoss_le hη hca hcm S hp hσ_br
  rw [expectedManipLoss_eq_integral_manipCondLoss hη hcm S hp hσ_br] at hle_manip
  let μY := gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)
  have hbase_int : Integrable
      (fun y : ℝ ↦ posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2) μY :=
    (((memLp_id_gaussianReal (μ := (0 : ℝ)) 2).integrable_sq).const_mul _).add (integrable_const _)
  obtain ⟨hi1, hi2, hi3⟩ := integrable_if_gt_gamma S βFun hβ_meas h_β_abs
  have hfun_eq : (fun y ↦ manipCondLoss η c_a S p y (σ y)) = fun y ↦
      (if γ < |y| then
        c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) +
      (posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2) := by
    ext y
    dsimp only [σ]
    split_ifs with hy
    · simp only [manipCondLoss_some]
      have hp1 : p (y + βFun y) = 1 := thresholdRule_of_le (h_y_add_β y hy)
      rw [hp1]; ring
    · simp only [manipCondLoss_none]; ring
  rw [hfun_eq, integral_add hi1 hbase_int, integral_baseline_manipCondLoss hη S] at hle_manip
  have hae_ne : ∀ᵐ y ∂μY, |y| ≠ γ := by
    rw [ae_iff]
    convert gaussianReal_abs_eq_null hη S γ using 2
    ext y; simp
  have hsplit_ae : (fun y ↦ if γ < |y| then
        c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) =ᵐ[μY]
      fun y ↦ (if |y| ≤ γ then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2) +
        (if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) := by
    filter_upwards [hae_ne] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt.le,
        ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · rw [ite_eq_left hgt, ite_eq_right (not_le.mpr hgt), ite_eq_left hgt]
  have hmanip_split :
      ∫ y, (if γ < |y| then
          c_a - posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) ∂μY =
        (∫ y, (if |y| ≤ γ then 0 else c_a - posteriorWeight η S ^ 2 * y ^ 2) ∂μY) +
          ∫ y, (if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) ∂μY := by
    rw [integral_congr_ae hsplit_ae, integral_add hi2 hi3]
  have hE0_int := optimalDesignLoss_zeroCost_eq_integral hη hca S
  have hE0_eq : zeroCostCounterpart E = { stdErr := S, bias := 0, cost := 0 } :=
    zeroCostCounterpart_def E
  rw [← hE0_eq] at hE0_int
  have hβ_int_le : ∫ y, (if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) ∂μY ≤
      (1 + 2 * (S : ℝ) * c_m) / c_m ^ 2 := by
    have hω_le : posteriorWeight η S ≤ 1 := by
      rw [posteriorWeight_def, div_le_one (by positivity)]; linarith [sq_nonneg (S : ℝ)]
    have hω_nn : 0 ≤ posteriorWeight η S := (posteriorWeight_nonneg η S)
    have hβ2_bnd : ∀ y, (if γ < |y| then posteriorWeight η S ^ 2 * βFun y ^ 2 else 0) ≤
        (1 / c_m) ^ 2 := fun y ↦ by
      split_ifs
      · have h1 : βFun y ^ 2 ≤ (1 / c_m) ^ 2 := by
          have : |βFun y| ^ 2 ≤ (1 / c_m) ^ 2 := by nlinarith [abs_nonneg (βFun y), h_β_abs y]
          rwa [sq_abs] at this
        have hω2 : posteriorWeight η S ^ 2 ≤ 1 := by nlinarith
        calc posteriorWeight η S ^ 2 * βFun y ^ 2
            ≤ 1 * βFun y ^ 2 := mul_le_mul_of_nonneg_right hω2 (sq_nonneg _)
          _ = βFun y ^ 2 := one_mul _
          _ ≤ (1 / c_m) ^ 2 := h1
      · positivity
    have h1 := integral_mono hi3 (integrable_const ((1 / c_m) ^ 2)) hβ2_bnd
    rw [integral_const, probReal_univ, one_smul] at h1
    have h2 : (1 / c_m) ^ 2 ≤ (1 + 2 * (S : ℝ) * c_m) / c_m ^ 2 := by
      rw [show (1 / c_m) ^ 2 = 1 / c_m ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith [mul_nonneg (NNReal.coe_nonneg S) hcm.le])
        (sq_nonneg c_m)
    exact h1.trans h2
  have hIC' : (1 + 2 * (S : ℝ) * c_m) / c_m ^ 2 <
      optimalDesignLoss η c_a E - optimalDesignLoss η c_a (zeroCostCounterpart E) := by
    rwa [incentiveCost_def] at hIC
  linarith

/-! ### Section 3: Joint intended-domain non-vacuity and medical-calibration witnesses -/

/-- Joint intended-domain non-vacuity witness for Proposition 10(a): explicit unbiased design `E`
with `0 < E.stdErr`, `0 < E.cost < 1`, `IsCheap η c_a E`, `incentiveCost η c_a E = 0`, and
`optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr`. -/
theorem exists_preAnalysis_cheap_witness :
    ∃ (η c_a c_m : ℝ) (E : ResearchDesign),
      0 < η ∧ 0 < c_a ∧ 0 < c_m ∧ 0 < E.stdErr ∧ 0 < E.cost ∧ E.cost < 1 ∧
      IsCheap η c_a E ∧ incentiveCost η c_a E = 0 ∧
      optimalDesignLoss η c_a E < optimalManipLoss η c_a c_m E.stdErr := by
  let E : ResearchDesign := { stdErr := 1, bias := 0, cost := 1 / 10 }
  refine ⟨2, 1 / 100, 1, E, two_pos, by norm_num, one_pos, by simp [E],
    by norm_num [E], by norm_num [E], ?_⟩
  have hE : IsUnbiased E := isUnbiased_iff.mpr rfl
  have hcheap : IsCheap 2 (1 / 100) E := by
    rw [isCheap_iff]
    refine ⟨hE, ?_⟩
    rw [tailProb_eq_two_mul_one_sub_cdf two_pos hE
      (gammaStar_pos''' two_pos (by norm_num) E.stdErr).le]
    let z := gammaStar 2 (1 / 100) E.stdErr / √((E.stdErr : ℝ) ^ 2 + 2 ^ 2)
    have hz_nn : 0 ≤ z := by dsimp [z]; rw [gammaStar_def]; positivity
    have hsqrt_lt : √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) < 3 := by
      have h9 : √(9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_lt_sqrt (by positivity) (by norm_num [E])).trans_eq h9
    have hsqrt100 : √(1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hz_lt : z < 3 / 10 := by
      have hz_eq : z = √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 40) := by
        dsimp [z]
        rw [gammaStar_def, hsqrt100]
        have hpos : 0 < √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hsq : √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) ^ 2 = (E.stdErr : ℝ) ^ 2 + 2 ^ 2 :=
          Real.sq_sqrt (by positivity)
        calc ((E.stdErr : ℝ) ^ 2 + 2 ^ 2) / 2 ^ 2 * (1 / 10) /
              √((E.stdErr : ℝ) ^ 2 + 2 ^ 2)
            = √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) ^ 2 /
                √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 40) := by rw [hsq]; ring
          _ = √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 40) := by
                rw [sq, mul_div_cancel_right₀ _ hpos.ne']
      calc z = √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 40) := hz_eq
        _ < 3 * (1 / 40) := mul_lt_mul_of_pos_right hsqrt_lt (by norm_num)
        _ < 3 / 10 := by norm_num
    have hlb : 1 - z ≤ 2 * (1 - cdf (gaussianReal 0 1) z) := by
      rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
      · rw [← hz0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
      · have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc 0 z) := fun x _ ↦
          (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
            |>.continuousAt.continuousWithinAt
        obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) _ hz_pos hcont
          fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
        rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hsl
        have hφ_le : gaussianPDFReal 0 1 ξ ≤ 1 / 2 := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hsqrt_gt : 2 < √(2 * Real.pi) := by
            have h4 : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
            have hsq4 : √(4 : ℝ) = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            calc (2 : ℝ) = √4 := hsq4.symm
              _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by positivity) h4
          have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact (inv_strictAnti₀ two_pos hsqrt_gt).le
          exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
        have hcdf_le : cdf (gaussianReal 0 1) z - 1 / 2 ≤ z / 2 := by
          have hm := (div_le_iff₀ hz_pos).mp (hsl ▸ hφ_le); linarith
        linarith
    change E.cost < 2 * (1 - cdf (gaussianReal 0 1) z)
    dsimp [E]; linarith
  exact ⟨hcheap, incentiveCost_eq_zero_of_isCheap two_pos (by norm_num) hcheap,
    optimalDesignLoss_lt_optimalManipLoss_of_isCheap two_pos (by norm_num) one_pos hcheap⟩

/-- Joint intended-domain non-vacuity witness for Proposition 10(b): explicit unbiased worthwhile
design `E` with `0 < E.stdErr`, `0 < E.cost < 1`, large manipulation cost `c_m = 4`, and
`(1 + 2 * (E.stdErr : ℝ) * c_m) / c_m ^ 2 < incentiveCost η c_a E` so
`optimalManipLoss η c_a c_m E.stdErr < optimalDesignLoss η c_a E`. -/
theorem exists_preAnalysis_expensive_dominates_witness :
    ∃ (η c_a c_m : ℝ) (E : ResearchDesign),
      0 < η ∧ 0 < c_a ∧ 0 < c_m ∧ 0 < E.stdErr ∧ 0 < E.cost ∧ E.cost < 1 ∧
      IsExpensive η c_a E ∧ IsWorthwhile η c_a E ∧
      (1 + 2 * (E.stdErr : ℝ) * c_m) / c_m ^ 2 < incentiveCost η c_a E ∧
      optimalManipLoss η c_a c_m E.stdErr < optimalDesignLoss η c_a E := by
  let E : ResearchDesign := { stdErr := 1, bias := 0, cost := 9 / 10 }
  let E' : ResearchDesign := zeroCostCounterpart E
  refine ⟨4, 16, 4, E, by norm_num, by norm_num, by norm_num, by simp [E],
    by norm_num [E], by norm_num [E], ?_⟩
  have hE : IsUnbiased E := isUnbiased_iff.mpr rfl
  have hE' : IsUnbiased E' := isUnbiased_zeroCostCounterpart E
  have hpvr : postVarRed 4 E.stdErr = 256 / 17 := by
    rw [postVarRed_eq_div (by norm_num)]; norm_num [E]
  have hcdf_half : 1 / 2 + 23 / 144 < cdf (gaussianReal 0 1) (1 / 2) := by
    let c : ℝ := (√(2 * Real.pi))⁻¹
    let F : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x - 1 / 2 - c * (x - x ^ 3 / 6)
    have hF0 : F 0 = 0 := by simp [F, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (gaussianPDFReal 0 1 x - c * (1 - x ^ 2 / 2)) x := by
      intro x
      have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x)
      have hd_poly : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 6) (1 - x ^ 2 / 2) x :=
        ((hasDerivAt_id x).sub (hpow.div_const 6)).congr_deriv (by ring)
      exact ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub_const
        (1 / 2)).sub (hd_poly.const_mul c)
    obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope F _ (by norm_num : (0 : ℝ) < 1 / 2)
      (fun x _ ↦ (hF_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hF_deriv x)
    rw [hF0, sub_zero, sub_zero] at hsl
    have hd_nn : 0 ≤ gaussianPDFReal 0 1 ξ - c * (1 - ξ ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp1 : 1 - ξ ^ 2 / 2 ≤ Real.exp (-(ξ ^ 2 / 2)) := by
        linarith [Real.add_one_le_exp (-(ξ ^ 2 / 2))]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hF_half_nn : 0 ≤ F (1 / 2) := by
      have hdiv : 0 ≤ F (1 / 2) / (1 / 2) := hsl ▸ hd_nn
      linarith [(div_nonneg_iff.mp hdiv).resolve_right (by norm_num)]
    have hc_gt : 1 / 3 < c := by
      dsimp [c]; rw [one_div]
      have hsqrt_lt : √(2 * Real.pi) < 3 := by
        have h9 : √(9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])).trans_eq h9
      exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt
    have hF_eval : F (1 / 2) = cdf (gaussianReal 0 1) (1 / 2) - 1 / 2 - c * (23 / 48) := by
      dsimp [F]; ring
    have hmul : 1 / 3 * (23 / 48 : ℝ) < c * (23 / 48) :=
      mul_lt_mul_of_pos_right hc_gt (by norm_num)
    linarith
  have hexp : IsExpensive 4 16 E := by
    rw [isExpensive_iff]
    refine ⟨hE, ?_⟩
    rw [tailProb_eq_two_mul_one_sub_cdf (by norm_num) hE
      (gammaStar_pos''' (by norm_num) (by norm_num) E.stdErr).le]
    let z := gammaStar 4 16 E.stdErr / √((E.stdErr : ℝ) ^ 2 + 4 ^ 2)
    have hz_pos : 0 < z :=
      div_pos (gammaStar_pos''' (by norm_num) (by norm_num) E.stdErr)
        (Real.sqrt_pos.mpr (by positivity))
    have hz_sq : z ^ 2 = 17 / 16 := by
      dsimp [z]
      rw [gammaStar_def, div_pow, Real.sq_sqrt (by positivity)]
      have h16 : √(16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16]; norm_num [E]
    have hz_ge1 : 1 ≤ z := by
      have hsq : (1 : ℝ) ^ 2 ≤ z ^ 2 := by rw [hz_sq]; norm_num
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos one_pos, abs_of_pos hz_pos] at habs
    have hcdf_z : cdf (gaussianReal 0 1) (1 / 2) ≤ cdf (gaussianReal 0 1) z :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by linarith)
    change 2 * (1 - cdf (gaussianReal 0 1) z) ≤ E.cost
    dsimp [E]; linarith
  have hworthE : IsWorthwhile 4 16 E := by
    refine isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [E]) hexp ?_
    rw [hpvr]; norm_num [E]
  have hloss_E : optimalDesignLoss 4 16 E ≥ 16 + (9 / 10 : ℝ) * 16 - 256 / 17 := by
    have heq := optimalDesignLoss_of_isExpensive (by norm_num) (by norm_num) (by norm_num [E]) hexp
    have hups := upsilon_lt_one (by constructor <;> norm_num [E] : E.cost ∈ Set.Ioo (0 : ℝ) 1)
    have hpvr_pos : 0 < postVarRed 4 E.stdErr := postVarRed_pos (by norm_num) E.stdErr
    have hmul : postVarRed 4 E.stdErr * upsilon E.cost ≤ postVarRed 4 E.stdErr :=
      mul_le_of_le_one_right hpvr_pos.le hups.le
    rw [hpvr] at hmul
    rw [heq, hpvr]
    norm_num [E] at hmul ⊢
    linarith
  have hloss_E' : optimalDesignLoss 4 16 E' ≤ 12 := by
    let t := √((E'.stdErr : ℝ) ^ 2 + 4 ^ 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hq_eq : tailProb 4 E' t = 2 * (1 - cdf (gaussianReal 0 1) 1) := by
      rw [tailProb_eq_two_mul_one_sub_cdf (by norm_num) hE' ht_pos.le]
      have hdiv1 : t / √((E'.stdErr : ℝ) ^ 2 + 4 ^ 2) = 1 := div_self ht_pos.ne'
      rw [hdiv1]
    have hq_le : tailProb 4 E' t ≤ 2 * (1 - (1 / 2 + 23 / 144)) := by
      rw [hq_eq]
      have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      linarith
    have hp_rule : IsPublicationRule (thresholdRule t) := isPublicationRule_thresholdRule t
    have hIR : 0 ≤ expectedResearcherPayoff 4 E' (thresholdRule t) := by
      rw [expectedResearcherPayoff_eq_integral_obsLaw 4 E' hp_rule]
      have hind : thresholdRule t = Set.indicator {x : ℝ | t ≤ |x|} (fun _ ↦ (1 : ℝ)) := by
        ext x; simp_rw [thresholdRule_def, Set.indicator_apply, Set.mem_ofPred_eq]
      have hmeas : MeasurableSet {x : ℝ | t ≤ |x|} :=
        isClosed_le continuous_const continuous_abs |>.measurableSet
      rw [hind, integral_indicator hmeas]
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real, zeroCostCounterpart_cost,
        sub_zero, E']
      exact ENNReal.toReal_nonneg
    have hopt_le : optimalDesignLoss 4 16 E' ≤ expectedPlannerLoss 4 16 E' (thresholdRule t) := by
      rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff (by norm_num) (by norm_num) hE'
        (by simp [E'])]
      have hopt := isConstrainedOptimalRule_thresholdRule_optCutoff (η := 4) (c_a := 16)
        (by norm_num) (by norm_num) hE' (by simp [E'])
      exact ((isConstrainedOptimalRule_def 4 16 E' _).mp hopt).2.2 _ hp_rule hIR
    have hexp_eval : expectedPlannerLoss 4 16 E' (thresholdRule t) =
        16 + tailProb 4 E' t * 16 - (256 / 17) * upsilon (tailProb 4 E' t) := by
      rw [expectedPlannerLoss_thresholdRule (by norm_num : (0 : ℝ) < 4) 16 hE' t]
      have hpvr' : postVarRed 4 E'.stdErr = 256 / 17 := by simpa [E'] using hpvr
      rw [hpvr']; ring
    have hupsilon_eval : upsilon (tailProb 4 E' t) =
        2 * 1 * gaussianPDFReal 0 1 1 + tailProb 4 E' t := by
      rw [hq_eq, upsilon_def, show 1 - 2 * (1 - cdf (gaussianReal 0 1) 1) / 2 =
        cdf (gaussianReal 0 1) 1 by ring, stdNormalQuantile_cdf_gaussianReal]
    have hφ1_ge : (1 / 6 : ℝ) < gaussianPDFReal 0 1 1 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp_ge : 1 / 2 ≤ Real.exp (-(1 ^ 2 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 ^ 2 / 2 : ℝ))]
      have hsqrt_lt3 : √(2 * Real.pi) < 3 := by
        have h9 : √(9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])).trans_eq h9
      have hinv_gt : 1 / 3 < (√(2 * Real.pi))⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt3
      have := mul_lt_mul_of_pos_right hinv_gt (by positivity : (0 : ℝ) < Real.exp (-(1 ^ 2 / 2)))
      nlinarith
    rw [hupsilon_eval] at hexp_eval
    linarith
  have hIC_gt : (1 + 2 * (E.stdErr : ℝ) * 4) / 4 ^ 2 < incentiveCost 4 16 E := by
    rw [incentiveCost_def]
    change (1 + 2 * (E.stdErr : ℝ) * 4) / 4 ^ 2 <
      optimalDesignLoss 4 16 E - optimalDesignLoss 4 16 E'
    norm_num [E] at hloss_E hloss_E' ⊢
    linarith
  exact ⟨hexp, hworthE, hIC_gt,
    optimalManipLoss_lt_optimalDesignLoss_of_incentiveCost_gt (by norm_num) (by norm_num)
      (by norm_num) hIC_gt⟩

/-- Section 6.1 bunching calibration equation (`main_arxiv.tex:1208–1214`): for `0 < b < Φ(q)`
and `0 < c_m`, the bunching mass equation `Φ(q) - Φ(q - 1 / c_m) = b` holds if and only if
`c_m = 1 / (q - Φ⁻¹(Φ(q) - b))`. -/
theorem bunchingCalibration_c_m_eq_iff {q b c_m : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < cdf (gaussianReal 0 1) q) (hc_m : 0 < c_m) :
    cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (q - 1 / c_m) = b ↔
      c_m = 1 / (q - stdNormalQuantile (cdf (gaussianReal 0 1) q - b)) := by
  have hq_pos : 0 < cdf (gaussianReal 0 1) q :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero q
  have hq_lt1 : cdf (gaussianReal 0 1) q < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero q
  have hp_mem : cdf (gaussianReal 0 1) q - b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hb_lt, by linarith⟩
  have hq_mem : cdf (gaussianReal 0 1) q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq_pos, hq_lt1⟩
  have h_quant_lt : stdNormalQuantile (cdf (gaussianReal 0 1) q - b) < q := by
    have hmono := strictMonoOn_stdNormalQuantile hp_mem hq_mem (sub_lt_self _ hb_pos)
    rwa [stdNormalQuantile_cdf_gaussianReal] at hmono
  have hdiff_ne : q - stdNormalQuantile (cdf (gaussianReal 0 1) q - b) ≠ 0 :=
    (sub_pos.mpr h_quant_lt).ne'
  constructor
  · intro h
    have hcdf : cdf (gaussianReal 0 1) (q - 1 / c_m) = cdf (gaussianReal 0 1) q - b := by
      linarith
    have hq_eq : q - 1 / c_m = stdNormalQuantile (cdf (gaussianReal 0 1) q - b) := by
      have hcongr := congrArg stdNormalQuantile hcdf
      rwa [stdNormalQuantile_cdf_gaussianReal] at hcongr
    have hinv : 1 / c_m = q - stdNormalQuantile (cdf (gaussianReal 0 1) q - b) := by linarith
    rw [eq_div_iff hdiff_ne, ← hinv, mul_one_div_cancel hc_m.ne']
  · intro h
    have hinv : 1 / c_m = q - stdNormalQuantile (cdf (gaussianReal 0 1) q - b) := by
      rw [h, one_div_one_div]
    rw [show q - 1 / c_m = stdNormalQuantile (cdf (gaussianReal 0 1) q - b) by linarith,
      cdf_gaussianReal_stdNormalQuantile hp_mem.1 hp_mem.2]
    ring

/-- Section 6.1 two-sided `t`-test quantile calibration equation
(`main_arxiv.tex:1203, 1217–1219`): for an unbiased research design `Δ`, `η > 0`, significance
level `α ∈ (0, 1)`, and `0 ≤ qBar`, the two-sided tail probability equals `α` if and only if
`qBar = Φ⁻¹(1 - α / 2) * √(Δ.stdErr ^ 2 + η ^ 2)`. -/
theorem quantileCalibration_threshold_eq_iff {η α qBar : ℝ} (hη : 0 < η) (hα0 : 0 < α)
    (hα1 : α < 1) (hqBar : 0 ≤ qBar) {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) :
    tailProb η Δ qBar = α ↔
      qBar = stdNormalQuantile (1 - α / 2) * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) := by
  set s : ℝ := √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h1a0 : 0 < 1 - α / 2 := by linarith
  have h1a1 : 1 - α / 2 < 1 := by linarith
  constructor
  · intro h
    rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ hqBar] at h
    have hcdf : cdf (gaussianReal 0 1) (qBar / s) = 1 - α / 2 := by linarith
    have hdiv : qBar / s = stdNormalQuantile (1 - α / 2) := by
      have hcongr := congrArg stdNormalQuantile hcdf
      rwa [stdNormalQuantile_cdf_gaussianReal] at hcongr
    exact (div_eq_iff hs_ne).mp hdiv
  · intro h
    rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ hqBar]
    have hdiv : qBar / s = stdNormalQuantile (1 - α / 2) := (div_eq_iff hs_ne).mpr h
    rw [hdiv, cdf_gaussianReal_stdNormalQuantile h1a0 h1a1]
    ring

/-- Calibration witness for Section 6.1 (`main_arxiv.tex:1226–1228`): under normalized residual
standard error `S = 1`, prior variance `η^2 = 194 / 100`, and calibrated `c_a` satisfying
`gammaStar η c_a 1 = 196 / 100` (5%-level `t`-test cutoff), all standing assumptions of
`InManipSetting η c_a c_m 0` hold and `gammaStar η c_a 1 = 196 / 100`. -/
theorem exists_medicalCalibration_witness :
    ∃ (η c_a c_m : ℝ),
      η ^ 2 = 194 / 100 ∧
      InManipSetting η c_a c_m 0 ∧
      gammaStar η c_a 1 = 196 / 100 ∧
      c_a = (196 / 100 * (194 / 100) / (1 + 194 / 100)) ^ 2 := by
  let η : ℝ := √(194 / 100)
  let c_a : ℝ := (196 / 100 * (194 / 100) / (1 + 194 / 100)) ^ 2
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by norm_num)
  have hη2 : η ^ 2 = 194 / 100 := Real.sq_sqrt (by norm_num)
  have hca_pos : 0 < c_a := by dsimp [c_a]; positivity
  refine ⟨η, c_a, 98 / 100, hη2, ?_, ?_, rfl⟩
  · rw [inManipSetting_def]; exact ⟨hη_pos, hca_pos, by norm_num, le_rfl, one_pos⟩
  · rw [gammaStar_eq_iff_c_a_eq hη_pos hca_pos.le (by norm_num) 1]
    simp [c_a, hη2]

end

end Papers.arxiv_2504_21156
