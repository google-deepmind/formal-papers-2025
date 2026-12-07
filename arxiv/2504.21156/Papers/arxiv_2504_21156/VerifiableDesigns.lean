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

public import Papers.arxiv_2504_21156.GaussianPrelim

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.EReal.Inv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Quantile

/-!
# Optimal Publication Rules and Worthwhileness under Verifiable Designs

This module characterizes constrained optimal publication rules and design worthwhileness when the
social planner observes and verifies an unbiased research design `Δ`:

1. **Extended-real quantile and cutoff API**: evaluation of `erealStdNormalQuantile` and
   `optCutoff` across zero/nonpositive and positive execution costs, plus cheap versus expensive
   specializations (`optCutoff_eq_gammaStar_of_isCheap`, `optCutoff_eq_of_isExpensive`).
2. **Constrained optimal threshold rule and uniqueness**: proof that the symmetric threshold rule
   at `optCutoff η c_a Δ` is a constrained optimal publication rule and is unique up to sets of
   measure zero under `obsLaw η Δ`.
3. **Optimal planner loss and comparative statics**: closed-form expressions for
   `optimalDesignLoss` on expensive and cheap designs, strict decrease in posterior variance
   reduction, and monotonicity in researcher cost.
4. **Worthwhileness characterizations**: proof that every cheap design is strictly worthwhile,
   exact necessary and sufficient condition for expensive designs via `upsilon`, and sharp
   polynomial sufficient and necessary conditions.
5. **Sign-convention counterexample**: concrete unbiased design witnessing that the literal `- c_a`
   attention-cost sign in `literalPrintedLoss` contradicts `condExp_plannerLoss_unbiased`.

## Main declarations

* `Papers.arxiv_2504_21156.erealStdNormalQuantile_of_nonpos`,
  `Papers.arxiv_2504_21156.erealStdNormalQuantile_of_mem_Ioo`,
  `Papers.arxiv_2504_21156.optCutoff_of_cost_nonpos`,
  `Papers.arxiv_2504_21156.optCutoff_of_cost_pos`:
  extended-real quantile and optimal threshold evaluation lemmas.
* `Papers.arxiv_2504_21156.optCutoff_eq_gammaStar_of_isCheap`,
  `Papers.arxiv_2504_21156.optCutoff_eq_of_isExpensive`,
  `Papers.arxiv_2504_21156.tailProb_optCutoff_of_isExpensive`:
  cheap and expensive optimal cutoff characterizations.
* `Papers.arxiv_2504_21156.isConstrainedOptimalRule_thresholdRule_optCutoff`,
  `Papers.arxiv_2504_21156.isConstrainedOptimalRule_thresholdRule_of_cost_pos`,
  `Papers.arxiv_2504_21156.ae_eq_thresholdRule_optCutoff_of_isConstrainedOptimalRule`,
  `Papers.arxiv_2504_21156.optimalDesignLoss_eq_expectedPlannerLoss_optCutoff`:
  constrained optimality and almost-everywhere uniqueness of `thresholdRule (optCutoff η c_a Δ)`.
* `Papers.arxiv_2504_21156.optimalDesignLoss_lt_sq_of_isCheap`,
  `Papers.arxiv_2504_21156.isWorthwhile_of_isCheap`:
  strict worthwhileness of cheap designs.
* `Papers.arxiv_2504_21156.optimalDesignLoss_of_isExpensive`,
  `Papers.arxiv_2504_21156.optimalDesignLoss_of_isCheap`,
  `Papers.arxiv_2504_21156.optimalDesignLoss_strictAnti_postVarRed`,
  `Papers.arxiv_2504_21156.optimalDesignLoss_mono_cost`:
  closed-form optimal loss and comparative statics.
* `Papers.arxiv_2504_21156.isWorthwhile_iff_of_isExpensive`,
  `Papers.arxiv_2504_21156.isWorthwhile_of_postVarRed_ge`,
  `Papers.arxiv_2504_21156.not_isWorthwhile_of_postVarRed_lt`:
  exact and polynomial worthwhileness criteria for expensive designs.
* `Papers.arxiv_2504_21156.errata_eq2_minus_sign_refutes_lem_loss`:
  concrete counterexample demonstrating the sign discrepancy in `\label{eqn:loss}`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  `\label{prop:t_test}` (and Footnote 3 uniqueness), `\label{cor:worthwhileNeccSuff}`.

## Formalization Notes

* `Papers.arxiv_2504_21156.errata_eq2_minus_sign_refutes_lem_loss` formalizes the counterexample
  for Equation `\label{eqn:loss}` (`main_arxiv.tex:286`) vs. `\label{lem:loss}` documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_21156

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### Section 1: Extended-real standard normal quantile and `optCutoff` API -/

/-- For `u ≤ 0`, the extended-real standard normal quantile equals `-∞` (`⊥`). -/
theorem erealStdNormalQuantile_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    erealStdNormalQuantile u = ⊥ := by
  rw [erealStdNormalQuantile_def, EReal.eq_bot_iff_forall_lt]
  intro y
  refine lt_of_le_of_lt (sInf_le ⟨y - 1, hu.trans (cdf_nonneg _ _), rfl⟩) ?_
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- For `u ∈ (0, 1)`, the extended-real standard normal quantile coincides with the real quantile
`(stdNormalQuantile u : EReal)`. -/
theorem erealStdNormalQuantile_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    erealStdNormalQuantile u = (stdNormalQuantile u : EReal) := by
  rw [erealStdNormalQuantile_def, Measure.setOf_le_cdf_eq_Ici (gaussianReal 0 1) hu.1 hu.2,
    ← stdNormalQuantile_eq_quantile]
  have hmem : (stdNormalQuantile u : EReal) ∈ Real.toEReal '' Set.Ici (stdNormalQuantile u) :=
    ⟨stdNormalQuantile u, le_rfl, rfl⟩
  refine le_antisymm (sInf_le hmem) (le_sInf ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr hx

/-- For `0 < η` and `0 < c_a`, the unconstrained threshold `gammaStar η c_a S` is strictly
positive. -/
theorem gammaStar_pos {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]
  have hsqrt : 0 < √c_a := Real.sqrt_pos.mpr hc_a
  positivity

/-- When researcher cost is nonpositive (`Δ.cost ≤ 0`), `optCutoff η c_a Δ` equals the first-best
threshold `gammaStar η c_a Δ.stdErr`. -/
theorem optCutoff_of_cost_nonpos {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a) {Δ : ResearchDesign}
    (hcost : Δ.cost ≤ 0) :
    optCutoff η c_a Δ = gammaStar η c_a Δ.stdErr := by
  have hγ : 0 < gammaStar η c_a Δ.stdErr := gammaStar_pos hη hc_a Δ.stdErr
  have hσ : 0 < √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hσ_ne : ENNReal.ofReal √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hσ).ne'
  rw [optCutoff_def, erealStdNormalQuantile_of_nonpos (by linarith : Δ.cost / 2 ≤ 0),
    EReal.abs_bot, ENNReal.top_mul hσ_ne, min_top_right, ENNReal.toReal_ofReal hγ.le]

/-- When `0 < Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), `optCutoff η c_a Δ` equals
`min (gammaStar η c_a Δ.stdErr) (|stdNormalQuantile (Δ.cost / 2)| * √(S_Δ^2 + η^2))`. -/
theorem optCutoff_of_cost_pos {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a) {Δ : ResearchDesign}
    (hcost0 : 0 < Δ.cost) (hcost1 : Δ.cost ≤ 1) :
    optCutoff η c_a Δ =
      min (gammaStar η c_a Δ.stdErr)
        (|stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)) := by
  have hγ : 0 ≤ gammaStar η c_a Δ.stdErr := (gammaStar_pos hη hc_a Δ.stdErr).le
  have hu : Δ.cost / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hprod_nn : 0 ≤ |stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) := by
    positivity
  rw [optCutoff_def, erealStdNormalQuantile_of_mem_Ioo hu, EReal.abs_def,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min hγ hprod_nn)]

/-- For `0 < η`, `0 < c_a`, and `Δ.cost ≤ 1`, `optCutoff η c_a Δ` is nonnegative and at most
`gammaStar η c_a Δ.stdErr`. -/
theorem optCutoff_mem_Icc {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a) {Δ : ResearchDesign}
    (hcost1 : Δ.cost ≤ 1) :
    optCutoff η c_a Δ ∈ Set.Icc 0 (gammaStar η c_a Δ.stdErr) := by
  rcases le_or_gt Δ.cost 0 with hcost0 | hcost0
  · rw [optCutoff_of_cost_nonpos hη hc_a hcost0]
    exact ⟨(gammaStar_pos hη hc_a Δ.stdErr).le, le_rfl⟩
  · rw [optCutoff_of_cost_pos hη hc_a hcost0 hcost1]
    exact ⟨le_min (gammaStar_pos hη hc_a Δ.stdErr).le (by positivity), min_le_left _ _⟩

/-! ### Section 2: Cheap and expensive optimal cutoff formulas -/

private lemma strictAntiOn_tailProb {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (hΔ : IsUnbiased Δ) : StrictAntiOn (tailProb η Δ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ ht₁, tailProb_eq_two_mul_one_sub_cdf hη hΔ ht₂]
  have hσ : 0 < √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
    (div_lt_div_of_pos_right hlt hσ)
  linarith

private lemma abs_stdNormalQuantile_half_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    |stdNormalQuantile (c / 2)| = -stdNormalQuantile (c / 2) := by
  refine abs_of_nonpos ?_
  rcases eq_or_lt_of_le hc1 with rfl | hlt
  · simp
  · rw [← stdNormalQuantile_one_half]
    exact (strictMonoOn_stdNormalQuantile ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)).le

private lemma tailProb_cost_threshold {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (hΔ : IsUnbiased Δ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    tailProb η Δ (|stdNormalQuantile (c / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)) = c := by
  let σ : ℝ := √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ (by positivity)]
  have hdiv : |stdNormalQuantile (c / 2)| * σ / σ = -stdNormalQuantile (c / 2) := by
    rw [mul_div_cancel_right₀ _ hσ.ne', abs_stdNormalQuantile_half_eq hc0 hc1]
  change 2 * (1 - cdf (gaussianReal 0 1) (|stdNormalQuantile (c / 2)| * σ / σ)) = c
  rw [hdiv, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)]
  ring

/-- If `Δ` is a cheap design (`0 < η`, `0 < c_a`), then `Δ.cost < 1` (in particular `Δ.cost ≤ 1`).
-/
theorem cost_lt_one_of_isCheap {η c_a : ℝ} {Δ : ResearchDesign} (hcheap : IsCheap η c_a Δ) :
    Δ.cost ≤ 1 :=
  (isCheap_iff.mp hcheap).2.le.trans (tailProb_mem_Icc η Δ _).2

/-- If `Δ` is an expensive design (`0 < η`), then `0 < Δ.cost`. -/
theorem cost_pos_of_isExpensive {η c_a : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (hexp : IsExpensive η c_a Δ) : 0 < Δ.cost :=
  (tailProb_pos hη (isExpensive_iff.mp hexp).1 _).trans_le (isExpensive_iff.mp hexp).2

/-- If `Δ` is a cheap design (`0 < η`, `0 < c_a`), then its constrained optimal cutoff equals the
unconstrained first-best threshold `gammaStar η c_a Δ.stdErr`. -/
theorem optCutoff_eq_gammaStar_of_isCheap {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcheap : IsCheap η c_a Δ) :
    optCutoff η c_a Δ = gammaStar η c_a Δ.stdErr := by
  obtain ⟨hΔ, hlt⟩ := isCheap_iff.mp hcheap
  rcases le_or_gt Δ.cost 0 with hcost0 | hcost0
  · exact optCutoff_of_cost_nonpos hη hc_a hcost0
  · have hcost1 : Δ.cost ≤ 1 := cost_lt_one_of_isCheap hcheap
    rw [optCutoff_of_cost_pos hη hc_a hcost0 hcost1, min_eq_left_iff]
    let t_c := |stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
    have ht_c_nn : 0 ≤ t_c := by positivity
    have hγ_nn : 0 ≤ gammaStar η c_a Δ.stdErr := (gammaStar_pos hη hc_a Δ.stdErr).le
    by_contra! hgt
    have hanti := strictAntiOn_tailProb hη hΔ ht_c_nn hγ_nn hgt
    rw [tailProb_cost_threshold hη hΔ hcost0 hcost1] at hanti
    linarith

/-- If `Δ` is an expensive design with `Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), then its constrained
optimal cutoff equals `|stdNormalQuantile (Δ.cost / 2)| * √(S_Δ^2 + η^2)`. -/
theorem optCutoff_eq_of_isExpensive {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ) :
    optCutoff η c_a Δ =
      |stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2) := by
  have hcost0 : 0 < Δ.cost := cost_pos_of_isExpensive hη hexp
  obtain ⟨hΔ, hle⟩ := isExpensive_iff.mp hexp
  rw [optCutoff_of_cost_pos hη hc_a hcost0 hcost1, min_eq_right_iff]
  let t_c := |stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have ht_c_nn : 0 ≤ t_c := by positivity
  have hγ_nn : 0 ≤ gammaStar η c_a Δ.stdErr := (gammaStar_pos hη hc_a Δ.stdErr).le
  by_contra! hlt
  have hanti := strictAntiOn_tailProb hη hΔ hγ_nn ht_c_nn hlt
  rw [tailProb_cost_threshold hη hΔ hcost0 hcost1] at hanti
  linarith

/-- For an expensive design `Δ` with `Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), the two-sided tail
probability at `optCutoff η c_a Δ` equals `Δ.cost` (the researcher's individual rationality
constraint binds). -/
theorem tailProb_optCutoff_of_isExpensive {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ) :
    tailProb η Δ (optCutoff η c_a Δ) = Δ.cost := by
  rw [optCutoff_eq_of_isExpensive hη hc_a hcost1 hexp]
  exact tailProb_cost_threshold hη (isExpensive_iff.mp hexp).1
    (cost_pos_of_isExpensive hη hexp) hcost1

/-! ### Section 3: Constrained optimal publication rule and a.e. uniqueness -/

private lemma integral_thresholdRule_obsLaw (η : ℝ) (Δ : ResearchDesign) (t : ℝ) :
    ∫ x, thresholdRule t x ∂obsLaw η Δ = tailProb η Δ t := by
  have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have heq : thresholdRule t = Set.indicator {x : ℝ | t ≤ |x|} (fun _ ↦ (1 : ℝ)) := by
    ext x; simp_rw [thresholdRule_def, Set.indicator_apply, mem_ofPred_eq]
  rw [heq, integral_indicator hmeas_set, tailProb_eq_obsLaw]
  simp

private lemma isCheap_or_isExpensive {η c_a : ℝ} {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) :
    IsCheap η c_a Δ ∨ IsExpensive η c_a Δ := by
  rcases lt_or_ge Δ.cost (tailProb η Δ (gammaStar η c_a Δ.stdErr)) with h | h
  · exact Or.inl (isCheap_iff.mpr ⟨hΔ, h⟩)
  · exact Or.inr (isExpensive_iff.mpr ⟨hΔ, h⟩)

private lemma lagrangian_loss_diff {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost1 : Δ.cost ≤ 1)
    {q : ℝ → ℝ} (hq : IsPublicationRule q) :
    let tStar := optCutoff η c_a Δ
    let pStar := thresholdRule tStar
    let w := posteriorWeight η Δ.stdErr
    let lam := c_a - w ^ 2 * tStar ^ 2
    expectedPlannerLoss η c_a Δ q - expectedPlannerLoss η c_a Δ pStar =
      (∫ x, w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - pStar x) ∂obsLaw η Δ) +
        lam * expectedResearcherPayoff η Δ q := by
  dsimp only
  let tStar := optCutoff η c_a Δ
  let pStar := thresholdRule tStar
  let w := posteriorWeight η Δ.stdErr
  let lam := c_a - w ^ 2 * tStar ^ 2
  have hpStar : IsPublicationRule pStar := isPublicationRule_thresholdRule tStar
  have hw_sq : w ^ 2 = η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2 := by
    dsimp [w]; rw [posteriorWeight_def, div_pow]; ring
  have hcomp_slack : lam * expectedResearcherPayoff η Δ pStar = 0 := by
    rcases isCheap_or_isExpensive (η := η) (c_a := c_a) hΔ with hcheap | hexp
    · have ht : tStar = gammaStar η c_a Δ.stdErr :=
        optCutoff_eq_gammaStar_of_isCheap hη hc_a hcheap
      have hlam0 : lam = 0 := by
        dsimp [lam, w]
        rw [ht, posteriorWeight_def, gammaStar_def]
        have hden : (Δ.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
        have hη2 : η ^ 2 ≠ 0 := by positivity
        field_simp [hden, hη2]
        rw [Real.sq_sqrt hc_a.le]
        ring
      rw [hlam0, zero_mul]
    · rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ hpStar,
        integral_thresholdRule_obsLaw, tailProb_optCutoff_of_isExpensive hη hc_a hcost1 hexp,
        sub_self, mul_zero]
  rw [expectedPlannerLoss_eq_integral_obsLaw hη c_a hΔ hq,
    expectedPlannerLoss_eq_integral_obsLaw hη c_a hΔ hpStar, ← hw_sq]
  have hint_fn : ∀ {r : ℝ → ℝ}, IsPublicationRule r →
      Integrable (fun x : ℝ ↦ (c_a - w ^ 2 * x ^ 2) * r x) (obsLaw η Δ) := by
    intro r hr
    have hr_meas := (isPublicationRule_iff.mp hr).1
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (obsLaw η Δ) := by
      rw [obsLaw_def]; simpa using (memLp_id_gaussianReal 2).integrable_sq
    have hdom : Integrable (fun x : ℝ ↦ |c_a| + w ^ 2 * x ^ 2) (obsLaw η Δ) :=
      (integrable_const |c_a|).add (hx2.const_mul (w ^ 2))
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards with x
    have hmem := (isPublicationRule_iff.mp hr).2 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmem.1]
    have hpos : 0 ≤ w ^ 2 * x ^ 2 := by positivity
    exact (mul_le_of_le_one_right (abs_nonneg _) hmem.2).trans
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hpos]))
  have hint_prob : ∀ {r : ℝ → ℝ}, IsPublicationRule r → Integrable r (obsLaw η Δ) := by
    intro r hr
    refine (integrable_const (1 : ℝ)).mono' (isPublicationRule_iff.mp hr).1.aestronglyMeasurable ?_
    filter_upwards with x
    have hmem := (isPublicationRule_iff.mp hr).2 x
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
  have hsub_loss :
      (η ^ 2 + ∫ x, (c_a - w ^ 2 * x ^ 2) * q x ∂obsLaw η Δ) -
        (η ^ 2 + ∫ x, (c_a - w ^ 2 * x ^ 2) * pStar x ∂obsLaw η Δ) =
      ∫ x, (c_a - w ^ 2 * x ^ 2) * (q x - pStar x) ∂obsLaw η Δ := by
    rw [add_sub_add_left_eq_sub, ← integral_sub (hint_fn hq) (hint_fn hpStar)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsub_loss]
  have hqp_int : Integrable (fun x : ℝ ↦ q x - pStar x) (obsLaw η Δ) :=
    (hint_prob hq).sub (hint_prob hpStar)
  have hK_int : Integrable (fun x : ℝ ↦ w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - pStar x))
      (obsLaw η Δ) := by
    have heq : (fun x : ℝ ↦ w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - pStar x)) =
        fun x ↦ ((c_a - w ^ 2 * x ^ 2) * q x - (c_a - w ^ 2 * x ^ 2) * pStar x) -
          lam * (q x - pStar x) := by
      ext x; rw [sq_abs]; dsimp [lam]; ring
    rw [heq]
    exact ((hint_fn hq).sub (hint_fn hpStar)).sub (hqp_int.const_mul _)
  have hsplit :
      (∫ x, (c_a - w ^ 2 * x ^ 2) * (q x - pStar x) ∂obsLaw η Δ) =
        (∫ x, w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - pStar x) ∂obsLaw η Δ) +
          lam * ∫ x, (q x - pStar x) ∂obsLaw η Δ := by
    rw [← integral_const_mul, ← integral_add hK_int (hqp_int.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [lam]; rw [sq_abs]; ring
  rw [hsplit, integral_sub (hint_prob hq) (hint_prob hpStar)]
  have hpay_diff :
      (∫ x, q x ∂obsLaw η Δ) - ∫ x, pStar x ∂obsLaw η Δ =
        expectedResearcherPayoff η Δ q - expectedResearcherPayoff η Δ pStar := by
    rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ hq,
      expectedResearcherPayoff_eq_integral_obsLaw η Δ hpStar]
    ring
  rw [hpay_diff, mul_sub, hcomp_slack, sub_zero]

private lemma lagrangian_kernel_nonneg {tStar w : ℝ} (htStar : 0 ≤ tStar)
    {q : ℝ → ℝ} (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - thresholdRule tStar x) := by
  have hmem := hq x
  rcases le_or_gt tStar |x| with hge | hlt
  · rw [thresholdRule_of_le hge]
    have hsq : tStar ^ 2 ≤ |x| ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg htStar, abs_abs]; exact hge
    have h1 : w ^ 2 * (tStar ^ 2 - |x| ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith [hmem.2])
  · rw [thresholdRule_of_lt hlt, sub_zero]
    have hsq : |x| ^ 2 < tStar ^ 2 := by
      rw [sq_lt_sq, abs_abs, abs_of_nonneg htStar]; exact hlt
    have h1 : 0 ≤ w ^ 2 * (tStar ^ 2 - |x| ^ 2) :=
      mul_nonneg (sq_nonneg w) (by linarith)
    exact mul_nonneg h1 hmem.1

private lemma lagrangian_mult_nonneg {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) :
    0 ≤ c_a - posteriorWeight η Δ.stdErr ^ 2 * optCutoff η c_a Δ ^ 2 := by
  have ht_mem := optCutoff_mem_Icc hη hc_a hcost1
  have hw_nn : 0 ≤ posteriorWeight η Δ.stdErr := posteriorWeight_nonneg η Δ.stdErr
  have hγ_eq : posteriorWeight η Δ.stdErr * gammaStar η c_a Δ.stdErr = √c_a := by
    rw [posteriorWeight_def, gammaStar_def]
    field_simp [show (Δ.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 by positivity, show η ^ 2 ≠ 0 by positivity]
  have hle : posteriorWeight η Δ.stdErr * optCutoff η c_a Δ ≤ √c_a :=
    hγ_eq ▸ mul_le_mul_of_nonneg_left ht_mem.2 hw_nn
  have hsq : (posteriorWeight η Δ.stdErr * optCutoff η c_a Δ) ^ 2 ≤ (√c_a) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hw_nn ht_mem.1),
      abs_of_nonneg (Real.sqrt_nonneg _)]; exact hle)
  rw [Real.sq_sqrt hc_a.le] at hsq
  linarith

/-- For an unbiased design `Δ` with `Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), the symmetric threshold rule
`thresholdRule (optCutoff η c_a Δ)` is a constrained optimal publication rule. -/
theorem isConstrainedOptimalRule_thresholdRule_optCutoff {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost1 : Δ.cost ≤ 1) :
    IsConstrainedOptimalRule η c_a Δ (thresholdRule (optCutoff η c_a Δ)) := by
  rw [isConstrainedOptimalRule_def]
  let tStar := optCutoff η c_a Δ
  have hpStar : IsPublicationRule (thresholdRule tStar) := isPublicationRule_thresholdRule tStar
  have ht_mem := optCutoff_mem_Icc hη hc_a hcost1
  refine ⟨hpStar, ?_, fun q hq hIR ↦ ?_⟩
  · rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ hpStar, integral_thresholdRule_obsLaw]
    rcases isCheap_or_isExpensive (η := η) (c_a := c_a) hΔ with hcheap | hexp
    · change 0 ≤ tailProb η Δ (optCutoff η c_a Δ) - Δ.cost
      rw [optCutoff_eq_gammaStar_of_isCheap hη hc_a hcheap]
      linarith [(isCheap_iff.mp hcheap).2]
    · change 0 ≤ tailProb η Δ (optCutoff η c_a Δ) - Δ.cost
      rw [tailProb_optCutoff_of_isExpensive hη hc_a hcost1 hexp, sub_self]
  · have hdiff := lagrangian_loss_diff hη hc_a hΔ hcost1 hq
    dsimp only at hdiff
    have hint_nn : 0 ≤ ∫ x, posteriorWeight η Δ.stdErr ^ 2 * (tStar ^ 2 - |x| ^ 2) *
        (q x - thresholdRule tStar x) ∂obsLaw η Δ :=
      integral_nonneg fun x ↦ lagrangian_kernel_nonneg ht_mem.1 (isPublicationRule_iff.mp hq).2 x
    have hterm2_nn : 0 ≤ (c_a - posteriorWeight η Δ.stdErr ^ 2 * tStar ^ 2) *
        expectedResearcherPayoff η Δ q :=
      mul_nonneg (lagrangian_mult_nonneg hη hc_a hcost1) hIR
    linarith

/-- Explicit positive-cost form of constrained optimality: for an unbiased design `Δ` with
`0 < Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), the threshold rule at
`min (gammaStar η c_a Δ.stdErr) (|stdNormalQuantile (Δ.cost / 2)| * √(S_Δ^2 + η^2))` is
constrained optimal. -/
theorem isConstrainedOptimalRule_thresholdRule_of_cost_pos {η c_a : ℝ} (hη : 0 < η)
    (hc_a : 0 < c_a) {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost0 : 0 < Δ.cost)
    (hcost1 : Δ.cost ≤ 1) :
    IsConstrainedOptimalRule η c_a Δ
      (thresholdRule
        (min (gammaStar η c_a Δ.stdErr)
          (|stdNormalQuantile (Δ.cost / 2)| * √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)))) := by
  rw [← optCutoff_of_cost_pos hη hc_a hcost0 hcost1]
  exact isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ hcost1

/-- Almost-everywhere uniqueness of the constrained optimal publication rule: for any unbiased
design `Δ` with `Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), every constrained optimal publication rule `q`
agrees with `thresholdRule (optCutoff η c_a Δ)` almost everywhere under `obsLaw η Δ`. -/
theorem ae_eq_thresholdRule_optCutoff_of_isConstrainedOptimalRule {η c_a : ℝ} (hη : 0 < η)
    (hc_a : 0 < c_a) {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost1 : Δ.cost ≤ 1)
    {q : ℝ → ℝ} (hq_opt : IsConstrainedOptimalRule η c_a Δ q) :
    q =ᵐ[obsLaw η Δ] thresholdRule (optCutoff η c_a Δ) := by
  let tStar := optCutoff η c_a Δ
  let pStar := thresholdRule tStar
  let w := posteriorWeight η Δ.stdErr
  have hpStar_opt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ hcost1
  obtain ⟨hq, hq_IR, hq_min⟩ := isConstrainedOptimalRule_def η c_a Δ q ▸ hq_opt
  obtain ⟨hpStar, hpStar_IR, hpStar_min⟩ :=
    isConstrainedOptimalRule_def η c_a Δ pStar ▸ hpStar_opt
  have hloss_eq : expectedPlannerLoss η c_a Δ q = expectedPlannerLoss η c_a Δ pStar :=
    le_antisymm (hq_min pStar hpStar hpStar_IR) (hpStar_min q hq hq_IR)
  have ht_mem := optCutoff_mem_Icc hη hc_a hcost1
  have hw_pos : 0 < w := by dsimp [w]; rw [posteriorWeight_def]; positivity
  let K : ℝ → ℝ := fun x ↦ w ^ 2 * (tStar ^ 2 - |x| ^ 2) * (q x - pStar x)
  have hK_nn : 0 ≤ K := fun x ↦
    lagrangian_kernel_nonneg ht_mem.1 (isPublicationRule_iff.mp hq).2 x
  have hK_int : Integrable K (obsLaw η Δ) := by
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (obsLaw η Δ) := by
      rw [obsLaw_def]; simpa using (memLp_id_gaussianReal 2).integrable_sq
    have hdom : Integrable (fun x : ℝ ↦ w ^ 2 * (tStar ^ 2 + x ^ 2)) (obsLaw η Δ) :=
      ((integrable_const (tStar ^ 2)).add hx2).const_mul (w ^ 2)
    have hq_meas := (isPublicationRule_iff.mp hq).1
    have hp_meas := (isPublicationRule_iff.mp hpStar).1
    refine hdom.mono' (by dsimp [K]; fun_prop) ?_
    filter_upwards with x
    have hq_mem := (isPublicationRule_iff.mp hq).2 x
    have hp_mem := (isPublicationRule_iff.mp hpStar).2 x
    have hdiff_le : |q x - pStar x| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hq_mem.2, hp_mem.1], by linarith [hp_mem.2, hq_mem.1]⟩
    have hsq_le : |tStar ^ 2 - |x| ^ 2| ≤ tStar ^ 2 + x ^ 2 := by
      rw [sq_abs]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg tStar),
        abs_of_nonneg (sq_nonneg x)])
    rw [Real.norm_eq_abs]
    dsimp only [K]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w)]
    calc
      w ^ 2 * |tStar ^ 2 - |x| ^ 2| * |q x - pStar x|
          ≤ w ^ 2 * |tStar ^ 2 - |x| ^ 2| :=
            mul_le_of_le_one_right (by positivity) hdiff_le
      _ ≤ w ^ 2 * (tStar ^ 2 + x ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg w)
  have hdiff := lagrangian_loss_diff hη hc_a hΔ hcost1 hq
  dsimp only at hdiff
  rw [hloss_eq, sub_self] at hdiff
  have hK_int_zero : ∫ x, K x ∂obsLaw η Δ = 0 := by
    have h1 : 0 ≤ ∫ x, K x ∂obsLaw η Δ := integral_nonneg hK_nn
    have h2 : 0 ≤ (c_a - w ^ 2 * tStar ^ 2) * expectedResearcherPayoff η Δ q :=
      mul_nonneg (lagrangian_mult_nonneg hη hc_a hcost1) hq_IR
    linarith
  have hK_ae : K =ᵐ[obsLaw η Δ] 0 :=
    (integral_eq_zero_iff_of_nonneg hK_nn hK_int).mp hK_int_zero
  have hno_atoms : (obsLaw η Δ) {tStar, -tStar} = 0 := by
    let v : ℝ≥0 := NNReal.mk (η ^ 2) (sq_nonneg η) + Δ.stdErr ^ 2
    have hv_ne : v ≠ 0 := by
      have hv_pos : 0 < (v : ℝ) :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (NNReal.coe_nonneg _)
      exact_mod_cast hv_pos.ne'
    rw [obsLaw_def]
    change (gaussianReal Δ.bias v) ({tStar} ∪ {-tStar}) = 0
    have : NullSingletonClass (gaussianReal Δ.bias v) := nullSingletonClass_gaussianReal hv_ne
    exact measure_union_null (measure_singleton tStar) (measure_singleton (-tStar))
  have hne_ae : ∀ᵐ x ∂obsLaw η Δ, |x| ≠ tStar := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hno_atoms
    have hx_eq : |x| = tStar := by simpa using hx
    rcases (abs_eq ht_mem.1).mp hx_eq with rfl | rfl <;> simp [tStar]
  filter_upwards [hK_ae, hne_ae] with x hxK hx_ne
  dsimp only [K, pStar, tStar, Pi.zero_apply] at hxK hx_ne ⊢
  have h_fac_ne : w ^ 2 * (optCutoff η c_a Δ ^ 2 - |x| ^ 2) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 hw_pos.ne') (sub_ne_zero.mpr fun hsq ↦ hx_ne ?_)
    exact ((sq_eq_sq₀ ht_mem.1 (abs_nonneg x)).mp hsq).symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxK).resolve_left h_fac_ne)

/-- For an unbiased design `Δ` with `Δ.cost ≤ 1` (`0 < η`, `0 < c_a`), the planner's constrained
optimal design loss `optimalDesignLoss η c_a Δ` equals the expected planner loss at
`thresholdRule (optCutoff η c_a Δ)`. -/
theorem optimalDesignLoss_eq_expectedPlannerLoss_optCutoff {η c_a : ℝ} (hη : 0 < η)
    (hc_a : 0 < c_a) {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost1 : Δ.cost ≤ 1) :
    optimalDesignLoss η c_a Δ =
      expectedPlannerLoss η c_a Δ (thresholdRule (optCutoff η c_a Δ)) := by
  have hopt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ hcost1
  rw [isConstrainedOptimalRule_def] at hopt
  rw [optimalDesignLoss_def]
  refine IsLeast.csInf_eq ⟨⟨thresholdRule (optCutoff η c_a Δ), ⟨hopt.1, hopt.2.1⟩, rfl⟩, ?_⟩
  rintro _ ⟨q, ⟨hq, hIR⟩, rfl⟩
  exact hopt.2.2 q hq hIR

/-! ### Section 4: Strict worthwhileness of cheap designs and optimal loss comparative statics -/

/-- Every cheap design `Δ` (`0 < η`, `0 < c_a`) yields constrained optimal expected loss strictly
below the no-study prior variance `η^2`. -/
theorem optimalDesignLoss_lt_sq_of_isCheap {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcheap : IsCheap η c_a Δ) :
    optimalDesignLoss η c_a Δ < η ^ 2 := by
  have hΔ : IsUnbiased Δ := (isCheap_iff.mp hcheap).1
  have hcost1 : Δ.cost ≤ 1 := cost_lt_one_of_isCheap hcheap
  let γ := gammaStar η c_a Δ.stdErr
  have hγ_pos : 0 < γ := gammaStar_pos hη hc_a Δ.stdErr
  let σ : ℝ := √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = (Δ.stdErr : ℝ) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  let q := tailProb η Δ γ
  have hq_eq : q = 2 * (1 - cdf (gaussianReal 0 1) (γ / σ)) :=
    tailProb_eq_two_mul_one_sub_cdf hη hΔ hγ_pos.le
  have hcdf_gt : 1 / 2 < cdf (gaussianReal 0 1) (γ / σ) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (div_pos hγ_pos hσ_pos)
  have hcdf_lt : cdf (gaussianReal 0 1) (γ / σ) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (γ / σ)
  have hq_Ioo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_quant : stdNormalQuantile (1 - q / 2) = γ / σ := by
    have harg : 1 - q / 2 = cdf (gaussianReal 0 1) (γ / σ) := by rw [hq_eq]; ring
    rw [harg, stdNormalQuantile_cdf_gaussianReal]
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope upsilon _ hq_Ioo.1
    (continuousOn_upsilon.mono (Icc_subset_Icc_right hq_Ioo.2.le))
    (fun x hx ↦ hasDerivAt_upsilon ⟨hx.1, hx.2.trans hq_Ioo.2⟩)
  rw [upsilon_zero, sub_zero, sub_zero] at hsl
  have hquant_lt : γ / σ < stdNormalQuantile (1 - s / 2) := by
    rw [← hq_quant]
    exact strictMonoOn_stdNormalQuantile ⟨by linarith [hq_Ioo.2], by linarith [hq_Ioo.1]⟩
      ⟨by linarith [hs.2, hq_Ioo.2], by linarith [hs.1]⟩ (by linarith [hs.2])
  have hsq_lt : (γ / σ) ^ 2 < upsilon q / q := by
    rw [← hsl]
    exact sq_lt_sq.mpr (by
      rw [abs_of_pos (div_pos hγ_pos hσ_pos),
        abs_of_pos ((div_pos hγ_pos hσ_pos).trans hquant_lt)]
      exact hquant_lt)
  have hpvr_pos : 0 < postVarRed η Δ.stdErr := postVarRed_pos hη Δ.stdErr
  have hca_eq : postVarRed η Δ.stdErr * (γ / σ) ^ 2 = c_a := by
    rw [postVarRed_eq_div hη.ne', div_pow, hσ_sq]
    dsimp [γ]
    rw [gammaStar_def]
    have hden : (Δ.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hη2 : η ^ 2 ≠ 0 := by positivity
    field_simp [hden, hη2]
    rw [Real.sq_sqrt hc_a.le]
  have hgain_gt : q * c_a < postVarRed η Δ.stdErr * upsilon q := by
    have hm := mul_lt_mul_of_pos_left hsq_lt (mul_pos hq_Ioo.1 hpvr_pos)
    have hlhs : q * postVarRed η Δ.stdErr * (γ / σ) ^ 2 = q * c_a := by
      rw [mul_assoc, hca_eq]
    have hrhs : q * postVarRed η Δ.stdErr * (upsilon q / q) =
        postVarRed η Δ.stdErr * upsilon q := by
      field_simp [hq_Ioo.1.ne']
    linarith
  rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ hcost1,
    optCutoff_eq_gammaStar_of_isCheap hη hc_a hcheap,
    expectedPlannerLoss_thresholdRule hη c_a hΔ γ]
  dsimp [q, γ] at hgain_gt
  linarith

/-- Every cheap design `Δ` (`0 < η`, `0 < c_a`) is worthwhile (`IsWorthwhile η c_a Δ`). -/
theorem isWorthwhile_of_isCheap {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcheap : IsCheap η c_a Δ) :
    IsWorthwhile η c_a Δ :=
  isWorthwhile_iff.mpr (optimalDesignLoss_lt_sq_of_isCheap hη hc_a hcheap).le

/-- Closed-form optimal design loss for an expensive design `Δ` (`0 < η`, `0 < c_a`, `Δ.cost ≤ 1`):
`optimalDesignLoss η c_a Δ = η^2 + Δ.cost * c_a - postVarRed η Δ.stdErr * upsilon Δ.cost`. -/
theorem optimalDesignLoss_of_isExpensive {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ) :
    optimalDesignLoss η c_a Δ =
      η ^ 2 + Δ.cost * c_a - postVarRed η Δ.stdErr * upsilon Δ.cost := by
  have hΔ : IsUnbiased Δ := (isExpensive_iff.mp hexp).1
  rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ hcost1,
    expectedPlannerLoss_thresholdRule hη c_a hΔ,
    tailProb_optCutoff_of_isExpensive hη hc_a hcost1 hexp]

/-- Closed-form optimal design loss for a cheap design `Δ` (`0 < η`, `0 < c_a`):
`optimalDesignLoss η c_a Δ` equals
`η^2 + tailProb η Δ γ⋆_Δ * c_a - postVarRed η Δ.stdErr * upsilon (tailProb η Δ γ⋆_Δ)`. -/
theorem optimalDesignLoss_of_isCheap {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcheap : IsCheap η c_a Δ) :
    optimalDesignLoss η c_a Δ =
      η ^ 2 + tailProb η Δ (gammaStar η c_a Δ.stdErr) * c_a -
        postVarRed η Δ.stdErr * upsilon (tailProb η Δ (gammaStar η c_a Δ.stdErr)) := by
  have hΔ : IsUnbiased Δ := (isCheap_iff.mp hcheap).1
  rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ (cost_lt_one_of_isCheap hcheap),
    optCutoff_eq_gammaStar_of_isCheap hη hc_a hcheap,
    expectedPlannerLoss_thresholdRule hη c_a hΔ]

/-- Holding private execution cost fixed (`Δ₁.cost = Δ₂.cost ≤ 1`), `optimalDesignLoss η c_a Δ` is
strictly decreasing in posterior variance reduction `postVarRed η Δ.stdErr` across unbiased
designs (`0 < η`, `0 < c_a`). -/
theorem optimalDesignLoss_strictAnti_postVarRed {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ₁ Δ₂ : ResearchDesign} (hΔ₁ : IsUnbiased Δ₁) (hΔ₂ : IsUnbiased Δ₂)
    (hcost_eq : Δ₁.cost = Δ₂.cost) (hcost1 : Δ₂.cost ≤ 1)
    (hpvr : postVarRed η Δ₁.stdErr < postVarRed η Δ₂.stdErr) :
    optimalDesignLoss η c_a Δ₂ < optimalDesignLoss η c_a Δ₁ := by
  have hcost1_1 : Δ₁.cost ≤ 1 := hcost_eq ▸ hcost1
  let t₁ := optCutoff η c_a Δ₁
  let q₁ := tailProb η Δ₁ t₁
  have hq₁_pos : 0 < q₁ := tailProb_pos hη hΔ₁ t₁
  have hq₁_le : q₁ ≤ 1 := (tailProb_mem_Icc η Δ₁ t₁).2
  have hp₁_opt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ₁ hcost1_1
  have hIR₁ : 0 ≤ q₁ - Δ₁.cost := by
    have h := (isConstrainedOptimalRule_def η c_a Δ₁ _ ▸ hp₁_opt).2.1
    rwa [expectedResearcherPayoff_eq_integral_obsLaw η Δ₁ (isPublicationRule_thresholdRule t₁),
      integral_thresholdRule_obsLaw] at h
  let t₂ := |stdNormalQuantile (q₁ / 2)| * √((Δ₂.stdErr : ℝ) ^ 2 + η ^ 2)
  have ht₂_tail : tailProb η Δ₂ t₂ = q₁ := tailProb_cost_threshold hη hΔ₂ hq₁_pos hq₁_le
  have hIR₂ : 0 ≤ expectedResearcherPayoff η Δ₂ (thresholdRule t₂) := by
    rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ₂ (isPublicationRule_thresholdRule t₂),
      integral_thresholdRule_obsLaw, ht₂_tail, ← hcost_eq]
    exact hIR₁
  have hp₂_opt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ₂ hcost1
  have hle₂ : optimalDesignLoss η c_a Δ₂ ≤ expectedPlannerLoss η c_a Δ₂ (thresholdRule t₂) := by
    rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ₂ hcost1]
    exact (isConstrainedOptimalRule_def η c_a Δ₂ _ ▸ hp₂_opt).2.2
      (thresholdRule t₂) (isPublicationRule_thresholdRule t₂) hIR₂
  have hups_pos : 0 < upsilon q₁ := by
    rw [← upsilon_zero]
    exact strictMonoOn_upsilon_Icc ⟨le_rfl, zero_le_one⟩ ⟨hq₁_pos.le, hq₁_le⟩ hq₁_pos
  have hloss₁ : optimalDesignLoss η c_a Δ₁ =
      η ^ 2 + q₁ * c_a - postVarRed η Δ₁.stdErr * upsilon q₁ := by
    rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ₁ hcost1_1,
      expectedPlannerLoss_thresholdRule hη c_a hΔ₁ t₁]
  have hloss₂ : expectedPlannerLoss η c_a Δ₂ (thresholdRule t₂) =
      η ^ 2 + q₁ * c_a - postVarRed η Δ₂.stdErr * upsilon q₁ := by
    rw [expectedPlannerLoss_thresholdRule hη c_a hΔ₂ t₂, ht₂_tail]
  linarith [mul_lt_mul_of_pos_right hpvr hups_pos]

/-- Holding residual standard error fixed (`Δ₁.stdErr = Δ₂.stdErr`), `optimalDesignLoss η c_a Δ` is
non-decreasing in researcher cost `Δ.cost` across unbiased designs with `Δ₁.cost ≤ Δ₂.cost ≤ 1`
(`0 < η`, `0 < c_a`). -/
theorem optimalDesignLoss_mono_cost {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ₁ Δ₂ : ResearchDesign} (hΔ₁ : IsUnbiased Δ₁) (hΔ₂ : IsUnbiased Δ₂)
    (hstd : Δ₁.stdErr = Δ₂.stdErr) (hcost : Δ₁.cost ≤ Δ₂.cost) (hcost1 : Δ₂.cost ≤ 1) :
    optimalDesignLoss η c_a Δ₁ ≤ optimalDesignLoss η c_a Δ₂ := by
  have hobs_eq : obsLaw η Δ₁ = obsLaw η Δ₂ := by
    rw [obsLaw_def, obsLaw_def, isUnbiased_iff.mp hΔ₁, isUnbiased_iff.mp hΔ₂, hstd]
  let p₂ := thresholdRule (optCutoff η c_a Δ₂)
  have hp₂_rule : IsPublicationRule p₂ := isPublicationRule_thresholdRule _
  have hp₂_opt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ₂ hcost1
  have hIR₂ : 0 ≤ expectedResearcherPayoff η Δ₂ p₂ :=
    (isConstrainedOptimalRule_def η c_a Δ₂ p₂ ▸ hp₂_opt).2.1
  have hIR₁ : 0 ≤ expectedResearcherPayoff η Δ₁ p₂ := by
    rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ₁ hp₂_rule, hobs_eq]
    rw [expectedResearcherPayoff_eq_integral_obsLaw η Δ₂ hp₂_rule] at hIR₂
    linarith
  have hp₁_opt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hΔ₁ (hcost.trans hcost1)
  rw [optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ₁ (hcost.trans hcost1),
    optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hΔ₂ hcost1]
  have hle := (isConstrainedOptimalRule_def η c_a Δ₁ _ ▸ hp₁_opt).2.2 p₂ hp₂_rule hIR₁
  have hloss_eq : expectedPlannerLoss η c_a Δ₁ p₂ = expectedPlannerLoss η c_a Δ₂ p₂ := by
    rw [expectedPlannerLoss_eq_integral_obsLaw hη c_a hΔ₁ hp₂_rule,
      expectedPlannerLoss_eq_integral_obsLaw hη c_a hΔ₂ hp₂_rule, hstd, hobs_eq]
  linarith

/-! ### Section 5: Worthwhileness characterizations for expensive designs -/

/-- Exact worthwhileness characterization for an expensive design `Δ` (`0 < η`, `0 < c_a`,
`Δ.cost ≤ 1`): `Δ` is worthwhile if and only if
`Δ.cost * c_a ≤ upsilon Δ.cost * postVarRed η Δ.stdErr`. -/
theorem isWorthwhile_iff_of_isExpensive {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ) :
    IsWorthwhile η c_a Δ ↔ Δ.cost * c_a ≤ upsilon Δ.cost * postVarRed η Δ.stdErr := by
  rw [isWorthwhile_iff, optimalDesignLoss_of_isExpensive hη hc_a hcost1 hexp]
  constructor <;> intro h <;> linarith

/-- Sufficient condition for worthwhileness of an expensive design `Δ` (`0 < η`, `0 < c_a`,
`Δ.cost ≤ 1`): if `Δ.cost * c_a + η^2 * (1 - Δ.cost)^3 ≤ postVarRed η Δ.stdErr`, then `Δ` is
worthwhile. -/
theorem isWorthwhile_of_postVarRed_ge {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ)
    (hge : Δ.cost * c_a + η ^ 2 * (1 - Δ.cost) ^ 3 ≤ postVarRed η Δ.stdErr) :
    IsWorthwhile η c_a Δ := by
  rw [isWorthwhile_iff_of_isExpensive hη hc_a hcost1 hexp]
  have hcost0 : 0 < Δ.cost := cost_pos_of_isExpensive hη hexp
  have hups_ge : 1 - (1 - Δ.cost) ^ 3 ≤ upsilon Δ.cost := by
    rcases eq_or_lt_of_le hcost1 with h_eq | hlt
    · rw [h_eq]; simp
    · exact (upsilon_gt_one_sub_cube ⟨hcost0, hlt⟩).le
  have hpvr_pos : 0 < postVarRed η Δ.stdErr := postVarRed_pos hη Δ.stdErr
  have hpvr_le : postVarRed η Δ.stdErr ≤ η ^ 2 := postVarRed_le_sq hη Δ.stdErr
  have hcube_nn : 0 ≤ (1 - Δ.cost) ^ 3 := pow_nonneg (by linarith) 3
  have h1 : (1 - (1 - Δ.cost) ^ 3) * postVarRed η Δ.stdErr ≤
      upsilon Δ.cost * postVarRed η Δ.stdErr :=
    mul_le_mul_of_nonneg_right hups_ge hpvr_pos.le
  have h2 : postVarRed η Δ.stdErr * (1 - Δ.cost) ^ 3 ≤ η ^ 2 * (1 - Δ.cost) ^ 3 :=
    mul_le_mul_of_nonneg_right hpvr_le hcube_nn
  linarith

/-- Necessary condition for worthwhileness of an expensive design `Δ` (`0 < η`, `0 < c_a`,
`Δ.cost ≤ 1`): if `postVarRed η Δ.stdErr < Δ.cost * c_a`, then `Δ` is not worthwhile. -/
theorem not_isWorthwhile_of_postVarRed_lt {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hcost1 : Δ.cost ≤ 1) (hexp : IsExpensive η c_a Δ)
    (hlt : postVarRed η Δ.stdErr < Δ.cost * c_a) :
    ¬ IsWorthwhile η c_a Δ := by
  rw [isWorthwhile_iff_of_isExpensive hη hc_a hcost1 hexp]
  have hcost0 : 0 < Δ.cost := cost_pos_of_isExpensive hη hexp
  have hups_le : upsilon Δ.cost ≤ 1 := by
    rcases eq_or_lt_of_le hcost1 with h_eq | hlt_c
    · rw [h_eq, upsilon_one]
    · exact (upsilon_lt_one ⟨hcost0, hlt_c⟩).le
  have hpvr_pos : 0 < postVarRed η Δ.stdErr := postVarRed_pos hη Δ.stdErr
  have hle : upsilon Δ.cost * postVarRed η Δ.stdErr ≤ postVarRed η Δ.stdErr :=
    mul_le_of_le_one_left hpvr_pos.le hups_le
  linarith

/-! ### Section 6: Counterexample to the literal `- c_a` sign in `literalPrintedLoss` -/

/-- Concrete genuine-carrier counterexample (`η = 1`, `c_a = 1`, unbiased zero-cost design
`Δ = ⟨1, 0, 0⟩`, always-publish rule `p = 1`) satisfying all standing assumptions, demonstrating
that `literalPrintedLoss` (`- c_a * p`) violates both the integrated and conditional expectation
identities of `condExp_plannerLoss_unbiased`. -/
theorem errata_eq2_minus_sign_refutes_lem_loss :
    let Δ : ResearchDesign := { stdErr := 1, bias := 0, cost := 0 }
    let p : ℝ → ℝ := fun _ ↦ 1
    let P := noiseJointMeasure 1 Δ.stdErr
    let mX := MeasurableSpace.comap (obsX Δ) inferInstance
    (0 : ℝ) < 1 ∧ IsUnbiased Δ ∧ IsPublicationRule p ∧ Δ.cost ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ ω, literalPrintedLoss 1 1 Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1 ∂P ≠
        ∫ ω, ((1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) * (obsX Δ ω) ^ 2) *
            p (obsX Δ ω) + ω.1 ^ 2) ∂P) ∧
      ¬ (P[fun ω ↦ literalPrintedLoss 1 1 Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1 | mX] =ᵐ[P]
        fun ω ↦
          (1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) * (obsX Δ ω) ^ 2) *
            p (obsX Δ ω) + P[fun ω' : ℝ × ℝ ↦ ω'.1 ^ 2 | mX] ω) := by
  dsimp only
  let Δ : ResearchDesign := { stdErr := 1, bias := 0, cost := 0 }
  let p : ℝ → ℝ := fun _ ↦ 1
  let P := noiseJointMeasure 1 Δ.stdErr
  have hΔ : IsUnbiased Δ := isUnbiased_iff.mpr rfl
  have hp : IsPublicationRule p := isPublicationRule_iff.mpr
    ⟨measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hcost : Δ.cost ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmX_le : MeasurableSpace.comap (obsX Δ) inferInstance ≤
      (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) := by
    have hm : Measurable (obsX Δ) := by rw [obsX_def]; fun_prop
    exact hm.comap_le
  have htrim : SigmaFinite (P.trim hmX_le) :=
    (inferInstance : IsFiniteMeasure (P.trim hmX_le)).toSigmaFinite
  have hθ2_int : Integrable (fun ω : ℝ × ℝ ↦ ω.1 ^ 2) P := by
    have hlaw : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
        (gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) P := by
      dsimp [P]; rw [noiseJointMeasure_def]
      exact (measurePreserving_fst
        (μ := gaussianReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1)))
        (ν := gaussianReal 0 (Δ.stdErr ^ 2))).hasLaw
    have hid : Integrable (fun x : ℝ ↦ x ^ 2) (P.map Prod.fst) := by
      rw [hlaw.map_eq]; simpa using (memLp_id_gaussianReal 2).integrable_sq
    exact (integrable_map_measure hid.aestronglyMeasurable hlaw.aemeasurable).mp hid
  have hx2_int : Integrable (fun ω : ℝ × ℝ ↦ (obsX Δ ω) ^ 2) P := by
    have hlaw : HasLaw (obsX Δ) (obsLaw 1 Δ) P :=
      ⟨(by rw [obsX_def]; fun_prop : Measurable (obsX Δ)).aemeasurable,
        map_obsX_noiseJointMeasure 1 Δ⟩
    have hid : Integrable (fun x : ℝ ↦ x ^ 2) (P.map (obsX Δ)) := by
      rw [hlaw.map_eq, obsLaw_def]; simpa using (memLp_id_gaussianReal 2).integrable_sq
    exact (integrable_map_measure hid.aestronglyMeasurable hlaw.aemeasurable).mp hid
  let rhsFn : ℝ × ℝ → ℝ :=
    fun ω ↦ (1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) * (obsX Δ ω) ^ 2) *
      p (obsX Δ ω) + ω.1 ^ 2
  let planFn : ℝ × ℝ → ℝ :=
    fun ω ↦ plannerLoss 1 1 Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1
  let litFn : ℝ × ℝ → ℝ :=
    fun ω ↦ literalPrintedLoss 1 1 Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1
  have hg₁_int : Integrable
      (fun ω : ℝ × ℝ ↦ (1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) *
        (obsX Δ ω) ^ 2) * p (obsX Δ ω)) P := by
    have hsub : Integrable
        (fun ω : ℝ × ℝ ↦ 1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) * (obsX Δ ω) ^ 2)
        P := (integrable_const (1 : ℝ)).sub (hx2_int.const_mul _)
    exact hsub.congr (Eventually.of_forall fun ω ↦ by dsimp [p]; ring)
  have hplan_int : Integrable planFn P := by
    have heq : planFn =
        fun ω ↦ ω.1 ^ 2 - 2 * posteriorWeight 1 Δ.stdErr * ω.1 * obsX Δ ω +
          posteriorWeight 1 Δ.stdErr ^ 2 * (obsX Δ ω) ^ 2 + 1 := by
      ext ω
      dsimp [planFn, p]
      rw [plannerLoss_def, audienceActionPublished_eq_mul_posteriorWeight]
      ring
    have hmul_int : Integrable (fun ω : ℝ × ℝ ↦
        2 * posteriorWeight 1 Δ.stdErr * ω.1 * obsX Δ ω) P := by
      refine ((hθ2_int.add hx2_int).const_mul |posteriorWeight 1 Δ.stdErr|).mono'
        (by rw [obsX_def]; fun_prop) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      have h2ab : 2 * (|ω.1| * |obsX Δ ω|) ≤ ω.1 ^ 2 + (obsX Δ ω) ^ 2 := by
        nlinarith [sq_nonneg (|ω.1| - |obsX Δ ω|), sq_abs ω.1, sq_abs (obsX Δ ω)]
      calc
        2 * |posteriorWeight 1 Δ.stdErr| * |ω.1| * |obsX Δ ω|
            = |posteriorWeight 1 Δ.stdErr| * (2 * (|ω.1| * |obsX Δ ω|)) := by ring
        _ ≤ |posteriorWeight 1 Δ.stdErr| * (ω.1 ^ 2 + (obsX Δ ω) ^ 2) :=
            mul_le_mul_of_nonneg_left h2ab (abs_nonneg _)
    rw [heq]
    exact ((hθ2_int.sub hmul_int).add (hx2_int.const_mul _)).add (integrable_const 1)
  have hlit_eq : litFn = fun ω ↦ planFn ω - 2 := by
    ext ω; dsimp [litFn, planFn, p]; rw [literalPrintedLoss_def, plannerLoss_def]; ring
  have hplan_int_eq_rhs : ∫ ω, planFn ω ∂P = ∫ ω, rhsFn ω ∂P := by
    rw [← integral_condExp hmX_le,
      integral_congr_ae (condExp_plannerLoss_unbiased one_pos 1 hΔ hp),
      integral_add hg₁_int integrable_condExp, integral_condExp hmX_le,
      ← integral_add hg₁_int hθ2_int]
  have hint_ne : ∫ ω, litFn ω ∂P ≠ ∫ ω, rhsFn ω ∂P := by
    rw [hlit_eq, integral_sub hplan_int (integrable_const (2 : ℝ)), integral_const,
      probReal_univ, one_smul, hplan_int_eq_rhs]
    linarith
  refine ⟨one_pos, hΔ, hp, hcost, hint_ne, fun hae ↦ hint_ne ?_⟩
  calc
    ∫ ω, litFn ω ∂P
        = ∫ ω, P[litFn | MeasurableSpace.comap (obsX Δ) inferInstance] ω ∂P :=
            (integral_condExp hmX_le).symm
    _ = ∫ ω, ((1 - ((1 : ℝ) ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + 1 ^ 2) ^ 2) * (obsX Δ ω) ^ 2) *
          p (obsX Δ ω) +
          P[fun ω' : ℝ × ℝ ↦ ω'.1 ^ 2 | MeasurableSpace.comap (obsX Δ) inferInstance] ω) ∂P :=
            integral_congr_ae hae
    _ = ∫ ω, rhsFn ω ∂P := by
            rw [integral_add hg₁_int integrable_condExp, integral_condExp hmX_le,
              ← integral_add hg₁_int hθ2_int]

end Papers.arxiv_2504_21156
