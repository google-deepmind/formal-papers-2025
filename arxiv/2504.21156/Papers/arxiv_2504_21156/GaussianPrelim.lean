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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2504_21156.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Laws, Conditional Loss Decomposition, and Truncated-Normal Gain

This module establishes the Gaussian sampling and marginal distributions of study statistics,
the conjugate normal decomposition separating the researcher type from the posterior residual,
the conditional and integrated social planner loss decompositions for unbiased designs, the exact
truncated-normal loss formula under symmetric threshold rules, and the analytic properties and
sharp polynomial bounds of the truncated-normal variance gain function `upsilon`.

## Main declarations

* `Papers.arxiv_2504_21156.obsX_condLaw_given_theta`,
  `Papers.arxiv_2504_21156.map_obsX_noiseJointMeasure`,
  `Papers.arxiv_2504_21156.tailProb_eq_obsLaw`,
  `Papers.arxiv_2504_21156.tailProb_eq_two_mul_one_sub_cdf`:
  conditional and marginal Gaussian laws of `obsX Δ` and two-sided tail probability formulas.
* `Papers.arxiv_2504_21156.postVarRed_eq_div`, `Papers.arxiv_2504_21156.postVarRed_pos`,
  `Papers.arxiv_2504_21156.postVarRed_le_sq`:
  algebraic and order properties of posterior variance reduction.
* `Papers.arxiv_2504_21156.indepFun_researcherType_posteriorResidual`,
  `Papers.arxiv_2504_21156.hasLaw_researcherType`,
  `Papers.arxiv_2504_21156.hasLaw_posteriorResidual`:
  Gaussian conjugate independence and marginal laws of `researcherType` and the posterior residual.
* `Papers.arxiv_2504_21156.condExp_plannerLoss_unbiased`,
  `Papers.arxiv_2504_21156.expectedPlannerLoss_eq_integral_obsLaw`,
  `Papers.arxiv_2504_21156.expectedResearcherPayoff_eq_integral_obsLaw`:
  conditional and integrated planner loss and researcher payoff decompositions.
* `Papers.arxiv_2504_21156.isPublicationRule_thresholdRule`,
  `Papers.arxiv_2504_21156.expectedPlannerLoss_thresholdRule`:
  exact expected planner loss under a symmetric threshold rule via `upsilon`.
* `Papers.arxiv_2504_21156.hasDerivAt_upsilon`,
  `Papers.arxiv_2504_21156.strictMonoOn_upsilon`,
  `Papers.arxiv_2504_21156.strictMonoOn_upsilon_Icc`,
  `Papers.arxiv_2504_21156.upsilon_gt_one_sub_cube`,
  `Papers.arxiv_2504_21156.upsilon_lt_one`,
  `Papers.arxiv_2504_21156.upsilon_gt_one_sub_third_mul_sq`:
  derivative, monotonicity, continuity, and sharp bounds for `upsilon`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  `\label{eqn:distribution1}`,
  `\label{lem:taylorUpsilon}`.

## Formalization Notes

None beyond the `+ c_a p(X, \Delta)` attention-cost sign convention documented in
`Papers/arxiv_2504_21156/Defs.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_21156

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### Section 1: Gaussian sampling laws, tail probabilities, and posterior variance reduction -/

private lemma measurable_obsX (Δ : ResearchDesign) : Measurable (obsX Δ) := by
  rw [obsX_def]; fun_prop

private lemma measurable_researcherType : Measurable researcherType := by
  rw [researcherType_def]; fun_prop

private lemma gaussianReal_zero_one_map_const_mul (c : ℝ) (v₀ : ℝ≥0) (hv₀ : (v₀ : ℝ) = c ^ 2) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ c * z) = gaussianReal 0 v₀ := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 = v₀ := NNReal.eq (by simp [hv₀])
  rwa [mul_zero, hv] at h

/-- Conditional on the true parameter `θ`, the observed statistic `θ + β_Δ + ε` under
`ε ~ 𝒩(0, S_Δ^2)` has distribution `𝒩(θ + β_Δ, S_Δ^2)`. -/
theorem obsX_condLaw_given_theta (θ : ℝ) (Δ : ResearchDesign) :
    (gaussianReal (0 : ℝ) (Δ.stdErr ^ 2)).map (fun ε ↦ θ + Δ.bias + ε) =
      gaussianReal (θ + Δ.bias) (Δ.stdErr ^ 2) := by
  simpa [zero_add] using
    (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := Δ.stdErr ^ 2) (θ + Δ.bias))

/-- Under `noiseJointMeasure η S`, the researcher type `θ + ε` has Gaussian law
`𝒩(0, η^2 + S^2)`. -/
theorem hasLaw_researcherType (η : ℝ) (S : ℝ≥0) :
    HasLaw researcherType (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2))
      (noiseJointMeasure η S) := by
  let vη : ℝ≥0 := NNReal.mk (η ^ 2) (sq_nonneg η)
  rw [noiseJointMeasure_def]
  change HasLaw researcherType (gaussianReal 0 (vη + S ^ 2))
    ((gaussianReal 0 vη).prod (gaussianReal 0 (S ^ 2)))
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 vη)
      ((gaussianReal 0 vη).prod (gaussianReal 0 (S ^ 2))) :=
    (measurePreserving_fst (μ := gaussianReal 0 vη) (ν := gaussianReal 0 (S ^ 2))).hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (S ^ 2))
      ((gaussianReal 0 vη).prod (gaussianReal 0 (S ^ 2))) :=
    (measurePreserving_snd (μ := gaussianReal 0 vη) (ν := gaussianReal 0 (S ^ 2))).hasLaw
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
      ((gaussianReal 0 vη).prod (gaussianReal 0 (S ^ 2))) :=
    indepFun_prod measurable_id measurable_id
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  rw [zero_add] at hsum
  exact ⟨measurable_researcherType.aemeasurable, researcherType_def ▸ hsum⟩

/-- Under `noiseJointMeasure η Δ.stdErr`, the observed study statistic `obsX Δ` has marginal law
`obsLaw η Δ = 𝒩(β_Δ, η^2 + S_Δ^2)`. -/
theorem map_obsX_noiseJointMeasure (η : ℝ) (Δ : ResearchDesign) :
    (noiseJointMeasure η Δ.stdErr).map (obsX Δ) = obsLaw η Δ := by
  have hcomp : obsX Δ = (fun y : ℝ ↦ y + Δ.bias) ∘ researcherType := by
    ext ω; simp [add_right_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_researcherType,
    (hasLaw_researcherType η Δ.stdErr).map_eq, gaussianReal_map_add_const, zero_add, obsLaw_def]

/-- The two-sided tail probability `tailProb η Δ t` equals the measure of `{x | t ≤ |x|}` under the
marginal observation law `obsLaw η Δ`. -/
theorem tailProb_eq_obsLaw (η : ℝ) (Δ : ResearchDesign) (t : ℝ) :
    tailProb η Δ t = (obsLaw η Δ).real {x : ℝ | t ≤ |x|} := by
  have hmeas : MeasurableSet {x : ℝ | t ≤ |x|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  rw [tailProb_def, ← map_obsX_noiseJointMeasure η Δ]
  change (noiseJointMeasure η Δ.stdErr).real ((obsX Δ) ⁻¹' {x : ℝ | t ≤ |x|}) = _
  rw [Measure.real, Measure.real, Measure.map_apply (measurable_obsX Δ) hmeas]

/-- When `t ≤ 0`, the two-sided tail probability `tailProb η Δ t` equals `1`. -/
theorem tailProb_of_nonpos (η : ℝ) (Δ : ResearchDesign) {t : ℝ} (ht : t ≤ 0) :
    tailProb η Δ t = 1 := by
  have hset : {x : ℝ | t ≤ |x|} = Set.univ :=
    eq_univ_of_forall fun x ↦ ht.trans (abs_nonneg x)
  rw [tailProb_eq_obsLaw, hset, probReal_univ]

/-- For an unbiased design `Δ` with `0 < η` and threshold `0 ≤ t`, the two-sided tail probability
equals `2 * (1 - Φ(t / √(S_Δ^2 + η^2)))`. -/
theorem tailProb_eq_two_mul_one_sub_cdf {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (hΔ : IsUnbiased Δ) {t : ℝ} (ht : 0 ≤ t) :
    tailProb η Δ t =
      2 * (1 - cdf (gaussianReal 0 1) (t / √((Δ.stdErr : ℝ) ^ 2 + η ^ 2))) := by
  let v : ℝ≥0 := NNReal.mk (η ^ 2) (sq_nonneg η) + Δ.stdErr ^ 2
  have hv_coe : (v : ℝ) = (Δ.stdErr : ℝ) ^ 2 + η ^ 2 := by
    simp [v, add_comm]
  have hv_ne : v ≠ 0 := by
    have hv_pos : 0 < (v : ℝ) := by rw [hv_coe]; positivity
    exact_mod_cast hv_pos.ne'
  rw [tailProb_eq_obsLaw, obsLaw_def, isUnbiased_iff.mp hΔ]
  change (gaussianReal 0 v).real {x : ℝ | t ≤ |x|} = _
  have hset : {x : ℝ | t ≤ |x|} = (Set.Ioo (-t) t)ᶜ := by
    ext x; rw [mem_ofPred_eq, mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
  rw [hset, probReal_compl_eq_one_sub isOpen_Ioo.measurableSet,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne (by linarith)
      Subset.rfl Ioo_subset_Icc_self]
  have hneg : (-t - 0) / √(v : ℝ) = -(t / √(v : ℝ)) := by ring
  rw [sub_zero, hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hv_coe]
  ring

/-- For any unbiased design `Δ` with `0 < η` and any threshold `t : ℝ`, `tailProb η Δ t` is
strictly positive. -/
theorem tailProb_pos {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (t : ℝ) :
    0 < tailProb η Δ t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [tailProb_of_nonpos η Δ ht]; exact one_pos
  · rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ ht.le]
    linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
      (t / √((Δ.stdErr : ℝ) ^ 2 + η ^ 2))]

/-- For any `η` and `Δ`, `tailProb η Δ t` lies in `[0, 1]`. -/
theorem tailProb_mem_Icc (η : ℝ) (Δ : ResearchDesign) (t : ℝ) :
    tailProb η Δ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tailProb_eq_obsLaw]
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- The Bayesian shrinkage weight `posteriorWeight η S` is nonnegative. -/
theorem posteriorWeight_nonneg (η : ℝ) (S : ℝ≥0) : 0 ≤ posteriorWeight η S := by
  rw [posteriorWeight_def]; positivity

/-- For `η ≠ 0`, the posterior variance reduction equals `η^4 / (S^2 + η^2)`. -/
theorem postVarRed_eq_div {η : ℝ} (hη : η ≠ 0) (S : ℝ≥0) :
    postVarRed η S = η ^ 4 / ((S : ℝ) ^ 2 + η ^ 2) := by
  have hden : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
  rw [postVarRed_def]; field_simp [hden]; ring

/-- For `0 < η`, the posterior variance reduction `postVarRed η S` is strictly positive. -/
theorem postVarRed_pos {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    0 < postVarRed η S := by
  rw [postVarRed_eq_div hη.ne']; positivity

/-- For `0 < η`, the posterior variance reduction is bounded above by the prior variance `η^2`. -/
theorem postVarRed_le_sq {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    postVarRed η S ≤ η ^ 2 := by
  rw [postVarRed_def]
  linarith [show 0 ≤ (S : ℝ) ^ 2 * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) by positivity]

/-! ### Section 2: Conjugate Gaussian decomposition and conditional planner loss -/

private lemma measurable_posteriorResidual (η : ℝ) (S : ℝ≥0) :
    Measurable (fun ω : ℝ × ℝ ↦ ω.1 - posteriorWeight η S * researcherType ω) :=
  measurable_fst.sub (measurable_const.mul measurable_researcherType)

private lemma map_type_and_residual_eq_prod {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (noiseJointMeasure η S).map
        (fun ω : ℝ × ℝ ↦ (researcherType ω, ω.1 - posteriorWeight η S * researcherType ω)) =
      (gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2)).prod
        (gaussianReal 0 ⟨posteriorWeight η S * (S : ℝ) ^ 2,
          mul_nonneg (posteriorWeight_nonneg η S) (sq_nonneg (S : ℝ))⟩) := by
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let r : ℝ := √(η ^ 2 + (S : ℝ) ^ 2)
  have hr_sq : r ^ 2 = η ^ 2 + (S : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := η / r
  have hc_pos : 0 < c := div_pos hη hr_pos
  have hc_le : c ≤ 1 :=
    (div_le_one hr_pos).mpr (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (S : ℝ)]))
  let α : ℝ := Real.arccos c
  have hcos : Real.cos α = η / r := Real.cos_arccos (by linarith) hc_le
  have hsin : Real.sin α = (S : ℝ) / r := by
    rw [Real.sin_arccos]
    have h1 : 1 - c ^ 2 = ((S : ℝ) / r) ^ 2 := by
      dsimp [c]; field_simp [hr_pos.ne']; linarith [hr_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  let scaleIn : ℝ × ℝ → ℝ × ℝ := Prod.map (fun z ↦ η * z) (fun z ↦ (S : ℝ) * z)
  have hP_eq : noiseJointMeasure η S = P₀.map scaleIn := by
    rw [noiseJointMeasure_def]
    change (gaussianReal 0 (NNReal.mk (η ^ 2) (sq_nonneg η))).prod (gaussianReal 0 (S ^ 2)) =
      P₀.map scaleIn
    rw [← gaussianReal_zero_one_map_const_mul η (NNReal.mk (η ^ 2) (sq_nonneg η)) rfl,
      ← gaussianReal_zero_one_map_const_mul (S : ℝ) (S ^ 2) (by simp)]
    exact Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  let R : ℝ × ℝ → ℝ × ℝ :=
    fun z ↦ (Real.cos α * z.1 + Real.sin α * z.2, Real.sin α * z.1 - Real.cos α * z.2)
  let scaleOut : ℝ × ℝ → ℝ × ℝ :=
    Prod.map (fun u ↦ r * u) (fun v ↦ (η * (S : ℝ) / r) * v)
  have hm_pair : Measurable
      (fun ω : ℝ × ℝ ↦ (researcherType ω, ω.1 - posteriorWeight η S * researcherType ω)) :=
    measurable_researcherType.prodMk (measurable_posteriorResidual η S)
  have hcomp :
      (fun ω : ℝ × ℝ ↦ (researcherType ω, ω.1 - posteriorWeight η S * researcherType ω)) ∘ scaleIn =
        scaleOut ∘ R := by
    ext z
    · dsimp only [Function.comp_apply, scaleIn, scaleOut, R, Prod.map]
      rw [researcherType_apply, hcos, hsin]; field_simp [hr_pos.ne']
    · dsimp only [Function.comp_apply, scaleIn, scaleOut, R, Prod.map]
      rw [researcherType_apply, hcos, hsin, posteriorWeight_def]
      have hden : (S : ℝ) ^ 2 + η ^ 2 = r ^ 2 := by linarith [hr_sq]
      rw [hden]; field_simp [hr_pos.ne']; rw [hr_sq]; ring
  have hrefl : P₀.map R = P₀ :=
    (TauCeti.Probability.measurePreserving_reflection_gaussianReal α).map_eq
  rw [hP_eq, Measure.map_map hm_pair (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), hrefl,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  congr 1
  · exact gaussianReal_zero_one_map_const_mul r (NNReal.mk (η ^ 2) (sq_nonneg η) + S ^ 2)
      (by simp [hr_sq])
  · refine gaussianReal_zero_one_map_const_mul (η * (S : ℝ) / r) _ ?_
    change posteriorWeight η S * (S : ℝ) ^ 2 = (η * (S : ℝ) / r) ^ 2
    rw [posteriorWeight_def, show (S : ℝ) ^ 2 + η ^ 2 = r ^ 2 by linarith [hr_sq]]
    field_simp [hr_pos.ne']

/-- Under `noiseJointMeasure η S` with `0 < η`, the posterior residual
`θ - posteriorWeight η S * (θ + ε)` has Gaussian distribution `𝒩(0, ω * S^2)`. -/
theorem hasLaw_posteriorResidual {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    HasLaw (fun ω : ℝ × ℝ ↦ ω.1 - posteriorWeight η S * researcherType ω)
      (gaussianReal 0 ⟨posteriorWeight η S * (S : ℝ) ^ 2,
        mul_nonneg (posteriorWeight_nonneg η S) (sq_nonneg (S : ℝ))⟩)
      (noiseJointMeasure η S) := by
  let vY : ℝ≥0 := NNReal.mk (η ^ 2) (sq_nonneg η) + S ^ 2
  let vZ : ℝ≥0 := NNReal.mk (posteriorWeight η S * (S : ℝ) ^ 2)
    (mul_nonneg (posteriorWeight_nonneg η S) (sq_nonneg (S : ℝ)))
  have hm_pair : Measurable
      (fun ω : ℝ × ℝ ↦ (researcherType ω, ω.1 - posteriorWeight η S * researcherType ω)) :=
    measurable_researcherType.prodMk (measurable_posteriorResidual η S)
  refine ⟨(measurable_posteriorResidual η S).aemeasurable, ?_⟩
  have hprod : (noiseJointMeasure η S).map
      (fun ω : ℝ × ℝ ↦ (researcherType ω, ω.1 - posteriorWeight η S * researcherType ω)) =
      (gaussianReal 0 vY).prod (gaussianReal 0 vZ) := map_type_and_residual_eq_prod hη S
  calc
    (noiseJointMeasure η S).map (fun ω : ℝ × ℝ ↦ ω.1 - posteriorWeight η S * researcherType ω)
        = ((noiseJointMeasure η S).map
            (fun ω : ℝ × ℝ ↦ (researcherType ω,
              ω.1 - posteriorWeight η S * researcherType ω))).map Prod.snd := by
          rw [Measure.map_map measurable_snd hm_pair]; rfl
    _ = ((gaussianReal 0 vY).prod (gaussianReal 0 vZ)).map Prod.snd := by rw [hprod]
    _ = gaussianReal 0 vZ := by rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `noiseJointMeasure η S` with `0 < η`, the researcher type `θ + ε` and the posterior
residual `θ - posteriorWeight η S * (θ + ε)` are independent. -/
theorem indepFun_researcherType_posteriorResidual {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    IndepFun researcherType
      (fun ω : ℝ × ℝ ↦ ω.1 - posteriorWeight η S * researcherType ω)
      (noiseJointMeasure η S) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_researcherType.aemeasurable
    (measurable_posteriorResidual η S).aemeasurable, map_type_and_residual_eq_prod hη S]
  congr 1
  · exact (hasLaw_researcherType η S).map_eq.symm
  · exact (hasLaw_posteriorResidual hη S).map_eq.symm

private lemma integrable_sq_comp_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ X ω ^ 2) P := by
  have hid : Integrable (fun x : ℝ ↦ x ^ 2) (P.map X) := by
    rw [hX.map_eq]; simpa using (memLp_id_gaussianReal (μ := μ) (v := v) 2).integrable_sq
  exact (integrable_map_measure hid.aestronglyMeasurable hX.aemeasurable).mp hid

private lemma integrable_comp_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable X P := by
  have hid : Integrable (id : ℝ → ℝ) (P.map X) := by
    rw [hX.map_eq]; exact (memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl
  exact (integrable_map_measure hid.aestronglyMeasurable hX.aemeasurable).mp hid

private lemma hasLaw_fst_noiseJointMeasure (η : ℝ) (S : ℝ≥0) :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (NNReal.mk (η ^ 2) (sq_nonneg η)))
      (noiseJointMeasure η S) := by
  let vη : ℝ≥0 := NNReal.mk (η ^ 2) (sq_nonneg η)
  rw [noiseJointMeasure_def]
  exact (measurePreserving_fst (μ := gaussianReal 0 vη) (ν := gaussianReal 0 (S ^ 2))).hasLaw

/-- Conditional on the realized statistic `X(Δ)` of an unbiased design `Δ` (`0 < η`), the planner's
expected loss decomposes almost everywhere into the publication-weighted quadratic gain minus
attention cost plus `𝔼[θ^2 | X(Δ)]`. -/
theorem condExp_plannerLoss_unbiased {η : ℝ} (hη : 0 < η) (c_a : ℝ) {Δ : ResearchDesign}
    (hΔ : IsUnbiased Δ) {p : ℝ → ℝ} (hp : IsPublicationRule p) :
    let mX := MeasurableSpace.comap (obsX Δ) inferInstance
    let P := noiseJointMeasure η Δ.stdErr
    P[fun ω ↦ plannerLoss η c_a Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1 | mX] =ᵐ[P]
      fun ω ↦
        (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * (obsX Δ ω) ^ 2) * p (obsX Δ ω) +
          P[fun ω' : ℝ × ℝ ↦ ω'.1 ^ 2 | mX] ω := by
  dsimp only
  let P := noiseJointMeasure η Δ.stdErr
  have hmX_le := (measurable_obsX Δ).comap_le
  have hobs_eq : obsX Δ = researcherType := by
    ext ω; simp [isUnbiased_iff.mp hΔ]
  let Z : ℝ × ℝ → ℝ := fun ω ↦ ω.1 - posteriorWeight η Δ.stdErr * researcherType ω
  let g₁ : ℝ × ℝ → ℝ :=
    fun ω ↦ (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * (obsX Δ ω) ^ 2) * p (obsX Δ ω)
  let g₂ : ℝ × ℝ → ℝ := fun ω ↦ ω.1 ^ 2
  let g₃ : ℝ × ℝ → ℝ := fun ω ↦ 2 * posteriorWeight η Δ.stdErr * obsX Δ ω * p (obsX Δ ω)
  have hp_meas : Measurable p := (isPublicationRule_iff.mp hp).1
  have hg₁_sm : StronglyMeasurable[MeasurableSpace.comap (obsX Δ) inferInstance] g₁ := by
    have hmeas : Measurable (fun x : ℝ ↦
        (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2) * p x) := by fun_prop
    exact hmeas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg₃_sm : StronglyMeasurable[MeasurableSpace.comap (obsX Δ) inferInstance] g₃ := by
    have hmeas : Measurable (fun x : ℝ ↦ 2 * posteriorWeight η Δ.stdErr * x * p x) := by fun_prop
    exact hmeas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hx2_int : Integrable (fun ω : ℝ × ℝ ↦ obsX Δ ω ^ 2) P := by
    rw [hobs_eq]; exact integrable_sq_comp_hasLaw_gaussian (hasLaw_researcherType η Δ.stdErr)
  have hg₁_int : Integrable g₁ P := by
    have hdom : Integrable
        (fun ω : ℝ × ℝ ↦ |c_a| + (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * obsX Δ ω ^ 2) P :=
      (integrable_const |c_a|).add (hx2_int.const_mul _)
    refine hdom.mono' (hg₁_sm.mono hmX_le).aestronglyMeasurable ?_
    filter_upwards with ω
    have hmem := (isPublicationRule_iff.mp hp).2 (obsX Δ ω)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmem.1]
    have hpos : 0 ≤ (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * obsX Δ ω ^ 2 := by positivity
    have h1 : |c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * obsX Δ ω ^ 2| ≤
        |c_a| + (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * obsX Δ ω ^ 2 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hpos])
    exact (mul_le_of_le_one_right (abs_nonneg _) hmem.2).trans h1
  have hg₂_int : Integrable g₂ P :=
    integrable_sq_comp_hasLaw_gaussian (hasLaw_fst_noiseJointMeasure η Δ.stdErr)
  have hZ_law := hasLaw_posteriorResidual hη Δ.stdErr
  have hZ_int : Integrable Z P := integrable_comp_hasLaw_gaussian hZ_law
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := integrable_sq_comp_hasLaw_gaussian hZ_law
  have hg₃Z_int : Integrable (g₃ * Z) P := by
    have hdom : Integrable
        (fun ω : ℝ × ℝ ↦ posteriorWeight η Δ.stdErr * (obsX Δ ω ^ 2 + Z ω ^ 2)) P :=
      (hx2_int.add hZ2_int).const_mul _
    refine hdom.mono'
      (((hg₃_sm.mono hmX_le).aestronglyMeasurable).mul hZ_int.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hmem := (isPublicationRule_iff.mp hp).2 (obsX Δ ω)
    have hw_nn := posteriorWeight_nonneg η Δ.stdErr
    change ‖2 * posteriorWeight η Δ.stdErr * obsX Δ ω * p (obsX Δ ω) * Z ω‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg hmem.1]
    have h2xz : 2 * |obsX Δ ω| * |Z ω| ≤ obsX Δ ω ^ 2 + Z ω ^ 2 := by
      nlinarith [sq_nonneg (|obsX Δ ω| - |Z ω|), sq_abs (obsX Δ ω), sq_abs (Z ω)]
    calc
      2 * posteriorWeight η Δ.stdErr * |obsX Δ ω| * p (obsX Δ ω) * |Z ω|
          = posteriorWeight η Δ.stdErr * ((2 * |obsX Δ ω| * |Z ω|) * p (obsX Δ ω)) := by ring
      _ ≤ posteriorWeight η Δ.stdErr * (2 * |obsX Δ ω| * |Z ω|) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hmem.2) hw_nn
      _ ≤ posteriorWeight η Δ.stdErr * (obsX Δ ω ^ 2 + Z ω ^ 2) :=
          mul_le_mul_of_nonneg_left h2xz hw_nn
  have hdecomp :
      (fun ω : ℝ × ℝ ↦ plannerLoss η c_a Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1) =
        (g₁ + g₂) - g₃ * Z := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, g₁, g₂, g₃, Z]
    rw [plannerLoss_def, audienceActionPublished_eq_mul_posteriorWeight, ← hobs_eq,
      posteriorWeight_def]
    have hden : ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hindZ : P[Z | MeasurableSpace.comap (obsX Δ) inferInstance] =ᵐ[P] 0 := by
    have hind : Indep (MeasurableSpace.comap Z inferInstance)
        (MeasurableSpace.comap (obsX Δ) inferInstance) P := by
      rw [hobs_eq]
      exact (indepFun_researcherType_posteriorResidual hη Δ.stdErr).symm
    have htrim : SigmaFinite (P.trim hmX_le) :=
      (inferInstance : IsFiniteMeasure (P.trim hmX_le)).toSigmaFinite
    have hce := condExp_indep_eq (measurable_posteriorResidual η Δ.stdErr).comap_le hmX_le
      (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)) hind
    have hint0 : ∫ ω, Z ω ∂P = 0 := by
      calc ∫ ω, Z ω ∂P = ∫ z, z ∂(P.map Z) :=
              (integral_map hZ_law.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
        _ = ∫ z, z ∂gaussianReal 0
              ⟨posteriorWeight η Δ.stdErr * (Δ.stdErr : ℝ) ^ 2,
                mul_nonneg (posteriorWeight_nonneg η Δ.stdErr) (sq_nonneg _)⟩ := by
              rw [hZ_law.map_eq]
        _ = 0 := integral_id_gaussianReal
    change P[Z | MeasurableSpace.comap (obsX Δ) inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, Z ω ∂P at hce
    rw [hint0] at hce
    exact hce
  have hg₃Z_ce : P[g₃ * Z | MeasurableSpace.comap (obsX Δ) inferInstance] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hg₃_sm hg₃Z_int hZ_int, hindZ]
      with ω h1 h2
    simp [h1, h2]
  have hg₁_ce : P[g₁ | MeasurableSpace.comap (obsX Δ) inferInstance] = g₁ :=
    condExp_of_stronglyMeasurable (μ := P) hmX_le hg₁_sm hg₁_int
  rw [hdecomp]
  filter_upwards [condExp_sub (hg₁_int.add hg₂_int) hg₃Z_int
      (MeasurableSpace.comap (obsX Δ) inferInstance),
    condExp_add hg₁_int hg₂_int (MeasurableSpace.comap (obsX Δ) inferInstance),
    hg₃Z_ce] with ω hsub hadd hzero
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hsub hadd hzero
  change P[g₁ + g₂ - g₃ * Z | MeasurableSpace.comap (obsX Δ) inferInstance] ω =
    g₁ ω + P[g₂ | MeasurableSpace.comap (obsX Δ) inferInstance] ω
  rw [hsub, hadd, hg₁_ce, hzero, sub_zero]

/-- For an unbiased design `Δ` with `0 < η` and any publication rule `p`, the ex-ante expected
planner loss equals `η^2 + ∫ (c_a - (η^4 / (S_Δ^2 + η^2)^2) x^2) p(x) d(obsLaw η Δ)`. -/
theorem expectedPlannerLoss_eq_integral_obsLaw {η : ℝ} (hη : 0 < η) (c_a : ℝ)
    {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) {p : ℝ → ℝ} (hp : IsPublicationRule p) :
    expectedPlannerLoss η c_a Δ p =
      η ^ 2 + ∫ x, (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2) * p x
        ∂obsLaw η Δ := by
  let P := noiseJointMeasure η Δ.stdErr
  have hmX_le := (measurable_obsX Δ).comap_le
  have htrim : SigmaFinite (P.trim hmX_le) :=
    (inferInstance : IsFiniteMeasure (P.trim hmX_le)).toSigmaFinite
  rw [expectedPlannerLoss_def]
  change ∫ ω, plannerLoss η c_a Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1 ∂P = _
  rw [← integral_condExp hmX_le, integral_congr_ae (condExp_plannerLoss_unbiased hη c_a hΔ hp)]
  let f : ℝ → ℝ := fun x ↦ (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2) * p x
  have hf_meas : Measurable f := by
    have hp_meas := (isPublicationRule_iff.mp hp).1; fun_prop
  have hf_int_obs : Integrable f (obsLaw η Δ) := by
    have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (obsLaw η Δ) := by
      rw [obsLaw_def]
      simpa using (memLp_id_gaussianReal 2).integrable_sq
    have hdom : Integrable
        (fun x : ℝ ↦ |c_a| + (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2) (obsLaw η Δ) :=
      (integrable_const |c_a|).add (hx2.const_mul _)
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with x
    have hmem := (isPublicationRule_iff.mp hp).2 x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmem.1]
    have hpos : 0 ≤ (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2 := by positivity
    exact (mul_le_of_le_one_right (abs_nonneg _) hmem.2).trans
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hpos]))
  have hf_int_P : Integrable (fun ω ↦ f (obsX Δ ω)) P := by
    have hf_map : Integrable f (P.map (obsX Δ)) := by
      rwa [map_obsX_noiseJointMeasure]
    exact (integrable_map_measure hf_map.aestronglyMeasurable (measurable_obsX Δ).aemeasurable).mp
      hf_map
  rw [integral_add hf_int_P integrable_condExp, integral_condExp hmX_le]
  have hθ2_val : ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P = η ^ 2 := by
    have hlaw := hasLaw_fst_noiseJointMeasure η Δ.stdErr
    calc ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map Prod.fst) :=
            (integral_map hlaw.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
      _ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (NNReal.mk (η ^ 2) (sq_nonneg η)) := by rw [hlaw.map_eq]
      _ = η ^ 2 := by
            simpa using TauCeti.Probability.integral_sq_gaussianReal 0
              (NNReal.mk (η ^ 2) (sq_nonneg η))
  have hf_val : ∫ ω, f (obsX Δ ω) ∂P = ∫ x, f x ∂obsLaw η Δ := by
    rw [← map_obsX_noiseJointMeasure η Δ,
      integral_map (measurable_obsX Δ).aemeasurable hf_meas.aestronglyMeasurable]
  rw [hθ2_val, hf_val, add_comm]

/-- For any design `Δ` and publication rule `p`, the researcher's ex-ante expected payoff equals
`(∫ x, p x ∂obsLaw η Δ) - Δ.cost`. -/
theorem expectedResearcherPayoff_eq_integral_obsLaw (η : ℝ) (Δ : ResearchDesign)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) :
    expectedResearcherPayoff η Δ p = (∫ x, p x ∂obsLaw η Δ) - Δ.cost := by
  have hp_meas : Measurable p := (isPublicationRule_iff.mp hp).1
  have hp_int_obs : Integrable p (obsLaw η Δ) := by
    refine (integrable_const (1 : ℝ)).mono' hp_meas.aestronglyMeasurable ?_
    filter_upwards with x
    have hmem := (isPublicationRule_iff.mp hp).2 x
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
  have hp_int_P : Integrable (fun ω ↦ p (obsX Δ ω)) (noiseJointMeasure η Δ.stdErr) := by
    have hp_map : Integrable p ((noiseJointMeasure η Δ.stdErr).map (obsX Δ)) := by
      rwa [map_obsX_noiseJointMeasure]
    exact (integrable_map_measure hp_map.aestronglyMeasurable (measurable_obsX Δ).aemeasurable).mp
      hp_map
  rw [expectedResearcherPayoff_def]
  simp only [researcherPayoff_apply]
  rw [integral_sub hp_int_P (integrable_const Δ.cost), integral_const, probReal_univ, one_smul,
    ← map_obsX_noiseJointMeasure η Δ,
    integral_map (measurable_obsX Δ).aemeasurable hp_meas.aestronglyMeasurable]

/-! ### Section 3: Symmetric threshold rules and exact truncated-normal planner loss -/

/-- Every symmetric threshold rule `thresholdRule t` (`1{|x| ≥ t}`) is a Borel measurable
`[0, 1]`-valued publication rule. -/
theorem isPublicationRule_thresholdRule (t : ℝ) : IsPublicationRule (thresholdRule t) := by
  rw [isPublicationRule_iff]
  have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  refine ⟨?_, fun x ↦ ?_⟩
  · have heq : thresholdRule t = fun x ↦ if x ∈ {y : ℝ | t ≤ |y|} then (1 : ℝ) else 0 := by
      ext x; simp_rw [thresholdRule_def, mem_ofPred_eq]
    rw [heq]; exact Measurable.ite hmeas_set measurable_const measurable_const
  · rw [thresholdRule_def]; split_ifs <;> simp

/-- At `t = 0`, `upsilon 0 = 0`. -/
@[simp]
theorem upsilon_zero : upsilon 0 = 0 := by
  have hq1 : stdNormalQuantile 1 = 0 := by
    rw [stdNormalQuantile_eq_quantile, Measure.quantile_def]
    have hempty : {x : ℝ | 1 ≤ cdf (gaussianReal 0 1) x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        (not_le_of_gt (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x)) hx
    rw [hempty, Real.sInf_empty]
  rw [upsilon_def, zero_div, sub_zero, hq1, mul_zero, zero_mul, add_zero]

/-- At `t = 1`, `upsilon 1 = 1`. -/
@[simp]
theorem upsilon_one : upsilon 1 = 1 := by
  rw [upsilon_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, stdNormalQuantile_one_half]
  ring

private lemma integral_sq_mul_thresholdRule_stdNormal (z₀ : ℝ) :
    (∫ z, z ^ 2 * thresholdRule z₀ z ∂gaussianReal 0 1) =
      upsilon ((gaussianReal 0 1).real {z : ℝ | z₀ ≤ |z|}) := by
  rcases le_or_gt z₀ 0 with hz₀ | hz₀
  · have hset : {z : ℝ | z₀ ≤ |z|} = Set.univ :=
      eq_univ_of_forall fun z ↦ hz₀.trans (abs_nonneg z)
    have hthr : ∀ z : ℝ, thresholdRule z₀ z = 1 := fun z ↦
      thresholdRule_of_le (hz₀.trans (abs_nonneg z))
    simp only [hthr, mul_one, hset, probReal_univ, upsilon_one]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · let φ : ℝ → ℝ := gaussianPDFReal 0 1
    let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
    have htail : (gaussianReal 0 1).real {z : ℝ | z₀ ≤ |z|} = 2 * (1 - Φ z₀) := by
      have hset : {z : ℝ | z₀ ≤ |z|} = (Set.Ioo (-z₀) z₀)ᶜ := by
        ext z; rw [mem_ofPred_eq, mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
      rw [hset, probReal_compl_eq_one_sub isOpen_Ioo.measurableSet,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
          Subset.rfl Ioo_subset_Icc_self]
      have hneg : (-z₀ - 0) / √((1 : ℝ≥0) : ℝ) = -z₀ := by simp
      have hpos : (z₀ - 0) / √((1 : ℝ≥0) : ℝ) = z₀ := by simp
      rw [hpos, hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring
    have hupsilon_rhs : upsilon (2 * (1 - Φ z₀)) = 2 * z₀ * φ z₀ + 2 * (1 - Φ z₀) := by
      rw [upsilon_def, show 1 - 2 * (1 - Φ z₀) / 2 = Φ z₀ by ring,
        stdNormalQuantile_cdf_gaussianReal]
    rw [htail, hupsilon_rhs, integral_gaussianReal_eq_integral_smul one_ne_zero]
    let g : ℝ → ℝ := fun z ↦ z ^ 2 * φ z
    have hg_int : Integrable g volume := by
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := fun z : ℝ ↦ z ^ 2)).mp hsq
      exact hsmul.congr (Eventually.of_forall fun z ↦ by simp [g, φ, mul_comm])
    have hind_eq : (fun z : ℝ ↦ φ z • (z ^ 2 * thresholdRule z₀ z)) =
        Set.indicator {z : ℝ | z₀ ≤ |z|} g := by
      ext z
      simp_rw [thresholdRule_def, Set.indicator_apply, mem_ofPred_eq]
      split_ifs <;> simp [g, φ, mul_comm]
    have hmeas_tail : MeasurableSet {z : ℝ | z₀ ≤ |z|} :=
      isClosed_le continuous_const continuous_abs |>.measurableSet
    have hunion : {z : ℝ | z₀ ≤ |z|} = Set.Iic (-z₀) ∪ Set.Ici z₀ := by
      ext z
      rw [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
      exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (by linarith)),
        fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
    have hdisj : Disjoint (Set.Iic (-z₀)) (Set.Ici z₀) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Iic, mem_Ici] at hx1 hx2; linarith
    rw [hind_eq, integral_indicator hmeas_tail, hunion,
      setIntegral_union hdisj measurableSet_Ici hg_int.integrableOn hg_int.integrableOn]
    have hsymm : (∫ z in Set.Iic (-z₀), g z) = ∫ z in Set.Ioi z₀, g z :=
      (integral_comp_neg_Ioi z₀ g).symm.trans (setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        simp [g, φ, TauCeti.Probability.gaussianPDFReal_zero_neg])
    rw [hsymm, integral_Ici_eq_integral_Ioi]
    let F : ℝ → ℝ := fun z ↦ -(z * φ z) + Φ z
    have hF_deriv : ∀ z ∈ Set.Ici z₀, HasDerivAt F (g z) z := by
      intro z _
      have hd1 : HasDerivAt (fun x : ℝ ↦ x * φ x) (1 * φ z + z * (-z * φ z)) z :=
        (hasDerivAt_id z).mul
          (by simpa [φ] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z)
      have hd2 : HasDerivAt Φ (φ z) z :=
        TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
      exact (hd1.neg.add hd2).congr_deriv (by dsimp [g]; ring)
    have hF_lim : Tendsto F atTop (𝓝 1) := by
      have h1 : Tendsto (fun z : ℝ ↦ -(z * φ z)) atTop (𝓝 (-0)) :=
        (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
          atTop_le_cocompact).neg
      simpa [F] using h1.add (tendsto_cdf_atTop (gaussianReal 0 1))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hg_int.integrableOn hF_lim]
    dsimp [F]; ring

/-- For an unbiased design `Δ` with `0 < η` and any threshold `t : ℝ`, the ex-ante expected
planner loss under `thresholdRule t` equals
`η^2 + tailProb η Δ t * c_a - postVarRed η Δ.stdErr * upsilon (tailProb η Δ t)`. -/
theorem expectedPlannerLoss_thresholdRule {η : ℝ} (hη : 0 < η) (c_a : ℝ)
    {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (t : ℝ) :
    expectedPlannerLoss η c_a Δ (thresholdRule t) =
      η ^ 2 + tailProb η Δ t * c_a - postVarRed η Δ.stdErr * upsilon (tailProb η Δ t) := by
  rw [expectedPlannerLoss_eq_integral_obsLaw hη c_a hΔ (isPublicationRule_thresholdRule t)]
  let σ : ℝ := √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = (Δ.stdErr : ℝ) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hobs_eq : obsLaw η Δ = (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) := by
    rw [obsLaw_def, isUnbiased_iff.mp hΔ]
    exact (gaussianReal_zero_one_map_const_mul σ
      (NNReal.mk (η ^ 2) (sq_nonneg η) + Δ.stdErr ^ 2) (by simp [hσ_sq, add_comm])).symm
  have hmeas_thr : Measurable (thresholdRule t) :=
    (isPublicationRule_iff.mp (isPublicationRule_thresholdRule t)).1
  have hmeas_thr_s : Measurable (thresholdRule (t / σ)) :=
    (isPublicationRule_iff.mp (isPublicationRule_thresholdRule (t / σ))).1
  have hf_meas : Measurable
      (fun x : ℝ ↦ (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * x ^ 2) *
        thresholdRule t x) := by fun_prop
  rw [hobs_eq, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
  have hthr_scale : ∀ z : ℝ, thresholdRule t (σ * z) = thresholdRule (t / σ) z := by
    intro z
    simp_rw [thresholdRule_def, abs_mul, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos, mul_comm]
  have hrew :
      (fun z : ℝ ↦ (c_a - (η ^ 4 / ((Δ.stdErr : ℝ) ^ 2 + η ^ 2) ^ 2) * (σ * z) ^ 2) *
          thresholdRule t (σ * z)) =
        fun z : ℝ ↦ c_a * thresholdRule (t / σ) z -
          postVarRed η Δ.stdErr * (z ^ 2 * thresholdRule (t / σ) z) := by
    ext z
    rw [hthr_scale z, postVarRed_eq_div hη.ne', ← hσ_sq]
    field_simp [hσ_pos.ne']
  have hint1 : Integrable (fun z : ℝ ↦ c_a * thresholdRule (t / σ) z) (gaussianReal 0 1) := by
    refine (integrable_const |c_a|).mono' (measurable_const.mul hmeas_thr_s).aestronglyMeasurable ?_
    filter_upwards with z
    have hmem := (isPublicationRule_iff.mp (isPublicationRule_thresholdRule (t / σ))).2 z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hmem.1]
    exact mul_le_of_le_one_right (abs_nonneg c_a) hmem.2
  have hint2 : Integrable
      (fun z : ℝ ↦ postVarRed η Δ.stdErr * (z ^ 2 * thresholdRule (t / σ) z))
      (gaussianReal 0 1) := by
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    refine (hsq.const_mul (postVarRed η Δ.stdErr)).mono'
      (measurable_const.mul ((measurable_id.pow_const 2).mul hmeas_thr_s)).aestronglyMeasurable ?_
    filter_upwards with z
    have hmem := (isPublicationRule_iff.mp (isPublicationRule_thresholdRule (t / σ))).2 z
    have hpvr := (postVarRed_pos hη Δ.stdErr).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpvr, abs_of_nonneg (sq_nonneg z),
      abs_of_nonneg hmem.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg z) hmem.2) hpvr
  rw [hrew, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_sq_mul_thresholdRule_stdNormal]
  have htail_std : (gaussianReal 0 1).real {z : ℝ | t / σ ≤ |z|} = tailProb η Δ t := by
    have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
      isClosed_le continuous_const continuous_abs |>.measurableSet
    rw [tailProb_eq_obsLaw, hobs_eq, Measure.real, Measure.real,
      Measure.map_apply (measurable_const_mul σ) hmeas_set]
    congr 2
    ext z
    simp [abs_mul, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos, mul_comm]
  have hint_thr : ∫ z, thresholdRule (t / σ) z ∂gaussianReal 0 1 = tailProb η Δ t := by
    have hmeas_set : MeasurableSet {z : ℝ | t / σ ≤ |z|} :=
      isClosed_le continuous_const continuous_abs |>.measurableSet
    have heq : thresholdRule (t / σ) = Set.indicator {z : ℝ | t / σ ≤ |z|} (fun _ ↦ (1 : ℝ)) := by
      ext z; simp_rw [thresholdRule_def, Set.indicator_apply, mem_ofPred_eq]
    rw [heq, integral_indicator hmeas_set]; simp [htail_std]
  rw [hint_thr, htail_std]; ring

/-! ### Section 4: Derivative, monotonicity, continuity, and sharp bounds for `upsilon` -/

private lemma hasDerivAt_stdNormalQuantile {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt stdNormalQuantile (1 / gaussianPDFReal 0 1 (stdNormalQuantile u)) u := by
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlin : HasDerivAt (fun v : ℝ ↦ 2 * v - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have hcomp := ((Real.hasDerivAt_erfInv hy).comp u hlin).const_mul √2
  have hev : (fun v : ℝ ↦ √2 * Real.erfInv (2 * v - 1)) =ᶠ[𝓝 u] stdNormalQuantile := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (stdNormalQuantile_eq_erfInv hv).symm
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, stdNormalQuantile_eq_erfInv hu]
  have hsq : (√2 * Real.erfInv (2 * u - 1)) ^ 2 / 2 = Real.erfInv (2 * u - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_mul (by positivity), Real.exp_neg]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hexp : Real.exp (Real.erfInv (2 * u - 1) ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hpi, h2, hexp]

private lemma hasDerivAt_one_sub_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-(1 / 2 : ℝ)) t := by
  have h := ((hasDerivAt_id t).div_const 2).const_sub 1
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_upsilon_of_mem_Ioo_two {t : ℝ} (ht : t ∈ Set.Ioo 0 2) :
    HasDerivAt upsilon (stdNormalQuantile (1 - t / 2) ^ 2) t := by
  have hu : 1 - t / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let z := stdNormalQuantile (1 - t / 2)
  let φ := gaussianPDFReal 0 1
  have hφ_pos : 0 < φ z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hz : HasDerivAt (fun s : ℝ ↦ stdNormalQuantile (1 - s / 2)) (-(1 / (2 * φ z))) t := by
    refine (HasDerivAt.comp t (hasDerivAt_stdNormalQuantile hu) (hasDerivAt_one_sub_half t))
      |>.congr_deriv ?_
    change 1 / φ z * -(1 / 2) = -(1 / (2 * φ z))
    field_simp [hφ_pos.ne']
  have hdφ : HasDerivAt (gaussianPDFReal 0 1) (-z * φ z) z := by
    simpa [φ] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
  have hφz : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (stdNormalQuantile (1 - s / 2)))
      ((-z * φ z) * (-(1 / (2 * φ z)))) t :=
    HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) (h := fun s ↦ stdNormalQuantile (1 - s / 2))
      t hdφ hz
  have hprod : HasDerivAt
      (fun s : ℝ ↦
        2 * stdNormalQuantile (1 - s / 2) *
          gaussianPDFReal 0 1 (stdNormalQuantile (1 - s / 2)) + s)
      (stdNormalQuantile (1 - t / 2) ^ 2) t := by
    refine (((hz.const_mul 2).mul hφz).add (hasDerivAt_id t)).congr_deriv ?_
    change (2 * -(1 / (2 * φ z))) * φ z + 2 * z * ((-z * φ z) * -(1 / (2 * φ z))) + 1 = z ^ 2
    field_simp [hφ_pos.ne']; ring
  have heq : (fun s : ℝ ↦
      2 * stdNormalQuantile (1 - s / 2) *
        gaussianPDFReal 0 1 (stdNormalQuantile (1 - s / 2)) + s) = upsilon := by
    ext s; exact (upsilon_def s).symm
  rwa [heq] at hprod

/-- For every `t ∈ (0, 1)`, `upsilon` is differentiable at `t` with derivative
`stdNormalQuantile (1 - t / 2) ^ 2`. -/
theorem hasDerivAt_upsilon {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt upsilon (stdNormalQuantile (1 - t / 2) ^ 2) t :=
  hasDerivAt_upsilon_of_mem_Ioo_two ⟨ht.1, ht.2.trans one_lt_two⟩

private lemma stdNormalQuantile_one_sub_half_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < stdNormalQuantile (1 - t / 2) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2])

/-- The truncated-normal variance gain function `upsilon` is continuous on `[0, 1]`. -/
theorem continuousOn_upsilon : ContinuousOn upsilon (Set.Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have h_tend_q : Tendsto stdNormalQuantile (𝓝[<] 1) atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      let u₀ := cdf (gaussianReal 0 1) B
      have hu₀_pos : 0 < u₀ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero B
      have hu₀_lt : u₀ < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero B
      filter_upwards [Ioo_mem_nhdsLT hu₀_lt] with u hu
      rw [← stdNormalQuantile_cdf_gaussianReal B]
      exact (strictMonoOn_stdNormalQuantile ⟨hu₀_pos, hu₀_lt⟩ ⟨hu₀_pos.trans hu.1, hu.2⟩ hu.1).le
    have h_half : Tendsto (fun s : ℝ ↦ 1 - s / 2) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun s : ℝ ↦ 1 - s / 2) := by fun_prop
        have hc0 : Tendsto (fun s : ℝ ↦ 1 - s / 2) (𝓝 0) (𝓝 (1 - (0 : ℝ) / 2)) :=
          hc.continuousAt.tendsto
        simpa using hc0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [mem_Ioi] at hs
        simp only [mem_Iio]
        linarith
    have h_mul_zero : Tendsto
        (fun s : ℝ ↦ stdNormalQuantile (1 - s / 2) *
          gaussianPDFReal 0 1 (stdNormalQuantile (1 - s / 2)))
        (𝓝[>] 0) (𝓝 0) :=
      (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atTop_le_cocompact).comp (h_tend_q.comp h_half)
    have h_ups_gt : Tendsto upsilon (𝓝[>] 0) (𝓝 (upsilon 0)) := by
      have h1 : Tendsto
          (fun s : ℝ ↦ 2 * (stdNormalQuantile (1 - s / 2) *
            gaussianPDFReal 0 1 (stdNormalQuantile (1 - s / 2))) + s)
          (𝓝[>] 0) (𝓝 (2 * 0 + 0)) :=
        (h_mul_zero.const_mul 2).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
      rw [show (2 : ℝ) * 0 + 0 = 0 by ring] at h1
      rw [upsilon_zero]
      exact h1.congr fun s ↦ by rw [upsilon_def]; ring
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ {0} ∪ Set.Ioi 0 := fun x hx ↦
      (eq_or_lt_of_le hx.1).imp Eq.symm id
    rw [ContinuousWithinAt]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono 0 hsub)
    rw [nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, h_ups_gt⟩
  · exact (hasDerivAt_upsilon_of_mem_Ioo_two ⟨ht0, ht.2.trans_lt one_lt_two⟩).continuousAt
      |>.continuousWithinAt

/-- The truncated-normal variance gain function `upsilon` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_upsilon_Icc : StrictMonoOn upsilon (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_upsilon ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_upsilon ht).deriv]
  exact sq_pos_of_pos (stdNormalQuantile_one_sub_half_pos ht)

/-- The truncated-normal variance gain function `upsilon` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_upsilon : StrictMonoOn upsilon (Set.Ioo 0 1) :=
  strictMonoOn_upsilon_Icc.mono Ioo_subset_Icc_self

/-- For all `t ∈ (0, 1)`, `upsilon t < 1`. -/
theorem upsilon_lt_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : upsilon t < 1 := by
  rw [← upsilon_one]
  exact strictMonoOn_upsilon_Icc ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2

private lemma gaussianPDFReal_zero_one_strictAnti_nonneg {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁)
    (hlt : x₁ < x₂) : gaussianPDFReal 0 1 x₂ < gaussianPDFReal 0 1 x₁ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  have hsq : x₁ ^ 2 < x₂ ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hx₁, abs_of_nonneg (hx₁.trans hlt.le)]; exact hlt
  linarith

/-- For all `t ∈ (0, 1)`, `1 - (1 - t) ^ 3 < upsilon t`. -/
theorem upsilon_gt_one_sub_cube {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    1 - (1 - t) ^ 3 < upsilon t := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let u : ℝ → ℝ := fun x ↦ 2 * Φ x - 1
  let g : ℝ → ℝ := fun x ↦ √3 * u x - x
  let H : ℝ → ℝ := fun x ↦ 2 * x * φ x - u x + u x ^ 3
  have hu0 : u 0 = 0 := by simp [u, Φ, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hg0 : g 0 = 0 := by simp [g, hu0]
  have hH0 : H 0 = 0 := by simp [H, hu0]
  have hu_pos : ∀ x : ℝ, 0 < x → 0 < u x := by
    intro x hx
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
    dsimp [u, Φ]; linarith
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (2 * φ x) x := fun x ↦ by
    simpa [u, Φ] using
      ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_mul 2).sub_const 1
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (2 * √3 * φ x - 1) x := fun x ↦
    (((hu_deriv x).const_mul √3).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (2 * φ x * (√3 * u x + x) * g x) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y * φ y) (2 * (1 * φ x + x * (-x * φ x))) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y * φ y) (1 * φ x + x * (-x * φ x)) x :=
        (hasDerivAt_id x).mul
          (by simpa [φ] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x)
      simpa [mul_assoc] using hp.const_mul 2
    have hd3 : HasDerivAt (fun y : ℝ ↦ u y ^ 3) (3 * u x ^ 2 * (2 * φ x)) x := by
      convert (hu_deriv x).pow 3 using 1
    refine ((hd1.sub (hu_deriv x)).add hd3).congr_deriv ?_
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
    dsimp [g]
    calc
      2 * (1 * φ x + x * (-x * φ x)) - 2 * φ x + 3 * u x ^ 2 * (2 * φ x)
          = 2 * φ x * ((√3 : ℝ) ^ 2 * u x ^ 2 - x ^ 2) := by rw [hsq3]; ring
      _ = 2 * φ x * (√3 * u x + x) * (√3 * u x - x) := by ring
  have hg'_strictAnti : ∀ ⦃x₁ x₂ : ℝ⦄, 0 ≤ x₁ → x₁ < x₂ →
      2 * √3 * φ x₂ - 1 < 2 * √3 * φ x₁ - 1 := fun x₁ x₂ hx₁ hlt ↦ by
    have hφ_lt : φ x₂ < φ x₁ := gaussianPDFReal_zero_one_strictAnti_nonneg hx₁ hlt
    have h23 : (0 : ℝ) < 2 * √3 := by positivity
    linarith [mul_lt_mul_of_pos_left hφ_lt h23]
  let z := stdNormalQuantile (1 - t / 2)
  have hz_pos : 0 < z := stdNormalQuantile_one_sub_half_pos ht
  have huz : u z = 1 - t := by
    dsimp [u, Φ]
    rw [cdf_gaussianReal_stdNormalQuantile (by linarith [ht.2]) (by linarith [ht.1])]; ring
  have hHz_eq : H z = upsilon t - (1 - (1 - t) ^ 3) := by
    dsimp [H, z, φ]; rw [huz, upsilon_def]; ring
  suffices hHz_pos : 0 < H z by linarith
  rcases le_or_gt 0 (g z) with hgz | hgz
  · have hg_pos_Ioo : ∀ s ∈ Set.Ioo 0 z, 0 < g s := by
      intro s hs
      by_contra! hgs
      obtain ⟨c₁, hc₁, hsc₁⟩ := exists_hasDerivAt_eq_slope g _ hs.1
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
      obtain ⟨c₂, hc₂, hsc₂⟩ := exists_hasDerivAt_eq_slope g _ hs.2
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
      have hc₁_np : 2 * √3 * φ c₁ - 1 ≤ 0 := by
        rw [hsc₁, hg0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hgs hs.1.le
      have hc₂_nn : 0 ≤ 2 * √3 * φ c₂ - 1 := by
        rw [hsc₂]; exact div_nonneg (by linarith) (by linarith [hs.2])
      linarith [hg'_strictAnti hc₁.1.le (hc₁.2.trans hc₂.1)]
    obtain ⟨c, hc, hHc⟩ := exists_hasDerivAt_eq_slope H _ hz_pos
      (fun x _ ↦ (hH_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hH_deriv x)
    have hHc_pos : 0 < 2 * φ c * (√3 * u c + c) * g c := by
      have hφc : 0 < φ c := gaussianPDFReal_pos 0 1 c one_ne_zero
      have huc : 0 < u c := hu_pos c hc.1
      have hgc : 0 < g c := hg_pos_Ioo c hc
      have hc0 : 0 < c := hc.1
      positivity
    rwa [hHc, hH0, sub_zero, sub_zero, lt_div_iff₀ hz_pos, zero_mul] at hHc_pos
  · obtain ⟨c₁, hc₁, hsc₁⟩ := exists_hasDerivAt_eq_slope g _ hz_pos
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
    have hc₁_neg : 2 * √3 * φ c₁ - 1 < 0 := by
      rw [hsc₁, hg0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hgz hz_pos
    have hH'_neg : ∀ s : ℝ, z < s → 2 * φ s * (√3 * u s + s) * g s < 0 := by
      intro s hs
      obtain ⟨c₂, hc₂, hsc₂⟩ := exists_hasDerivAt_eq_slope g _ hs
        (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hg_deriv x)
      have hc₂_neg : 2 * √3 * φ c₂ - 1 < 0 :=
        (hg'_strictAnti hc₁.1.le (hc₁.2.trans hc₂.1)).trans hc₁_neg
      rw [hsc₂, div_lt_iff₀ (sub_pos.mpr hs), zero_mul] at hc₂_neg
      have hpos1 : 0 < 2 * φ s * (√3 * u s + s) := by
        have hs0 : 0 < s := hz_pos.trans hs
        have hφs : 0 < φ s := gaussianPDFReal_pos 0 1 s one_ne_zero
        have hus : 0 < u s := hu_pos s hs0
        positivity
      exact mul_neg_of_pos_of_neg hpos1 (by linarith)
    have hstep1 : H (z + 1) < H z := by
      obtain ⟨c, hc, hHc⟩ := exists_hasDerivAt_eq_slope H _ (lt_add_one z)
        (fun x _ ↦ (hH_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hH_deriv x)
      have hneg := hH'_neg c hc.1
      rw [hHc, add_sub_cancel_left, div_one] at hneg; linarith
    have hle_tail : ∀ w : ℝ, z + 1 ≤ w → H w ≤ H (z + 1) := by
      intro w hw
      rcases eq_or_lt_of_le hw with rfl | hlt
      · exact le_rfl
      · obtain ⟨c, hc, hHc⟩ := exists_hasDerivAt_eq_slope H _ hlt
          (fun x _ ↦ (hH_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hH_deriv x)
        have hneg := hH'_neg c ((lt_add_one z).trans hc.1)
        rw [hHc, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg; linarith
    have hH_lim : Tendsto H atTop (𝓝 0) := by
      have h1 : Tendsto (fun w : ℝ ↦ 2 * (w * φ w)) atTop (𝓝 (2 * 0)) :=
        (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
          atTop_le_cocompact).const_mul 2
      have h2 : Tendsto u atTop (𝓝 (2 * 1 - 1)) :=
        ((tendsto_cdf_atTop (gaussianReal 0 1)).const_mul 2).sub tendsto_const_nhds
      have h3 := (h1.sub h2).add (h2.pow 3)
      rw [show (2 : ℝ) * 0 - (2 * 1 - 1) + (2 * 1 - 1) ^ 3 = 0 by ring] at h3
      exact h3.congr fun w ↦ by dsimp [H]; ring
    linarith [le_of_tendsto hH_lim ((eventually_ge_atTop (z + 1)).mono fun w hw ↦ hle_tail w hw)]

/-- For all `t ∈ (0, 1)`, `1 - (1 - t) * stdNormalQuantile (1 - t / 2) ^ 2 / 3 < upsilon t`. -/
theorem upsilon_gt_one_sub_third_mul_sq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    1 - (1 - t) * stdNormalQuantile (1 - t / 2) ^ 2 / 3 < upsilon t := by
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let G : ℝ → ℝ :=
    fun s ↦ upsilon s - (1 - (1 - s) * stdNormalQuantile (1 - s / 2) ^ 2 / 3)
  have hG_deriv : ∀ s ∈ Set.Ioo 0 2,
      HasDerivAt G
        ((stdNormalQuantile (1 - s / 2) / (3 * φ (stdNormalQuantile (1 - s / 2)))) *
          (2 * stdNormalQuantile (1 - s / 2) * φ (stdNormalQuantile (1 - s / 2)) - (1 - s))) s := by
    intro s hs
    have hu : 1 - s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    let zs := stdNormalQuantile (1 - s / 2)
    have hφs : 0 < φ zs := gaussianPDFReal_pos 0 1 zs one_ne_zero
    have hzs : HasDerivAt (fun r : ℝ ↦ stdNormalQuantile (1 - r / 2))
        (-(1 / (2 * φ zs))) s := by
      refine (HasDerivAt.comp s (hasDerivAt_stdNormalQuantile hu) (hasDerivAt_one_sub_half s))
        |>.congr_deriv ?_
      change 1 / φ zs * -(1 / 2) = -(1 / (2 * φ zs))
      field_simp [hφs.ne']
    have hzs2 : HasDerivAt (fun r : ℝ ↦ stdNormalQuantile (1 - r / 2) ^ 2)
        (2 * zs * -(1 / (2 * φ zs))) s :=
      (hzs.pow 2).congr_deriv (by dsimp [zs]; ring)
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    have hterm : HasDerivAt
        (fun r : ℝ ↦ 1 - (1 - r) * stdNormalQuantile (1 - r / 2) ^ 2 / 3)
        (-((-1 * zs ^ 2 + (1 - s) * (2 * zs * -(1 / (2 * φ zs)))) / 3)) s :=
      (((hsub.mul hzs2).div_const 3).const_sub 1).congr_deriv (by ring)
    refine ((hasDerivAt_upsilon_of_mem_Ioo_two hs).sub hterm).congr_deriv ?_
    change zs ^ 2 - -((-1 * zs ^ 2 + (1 - s) * (2 * zs * -(1 / (2 * φ zs)))) / 3) =
      zs / (3 * φ zs) * (2 * zs * φ zs - (1 - s))
    field_simp [hφs.ne']; ring
  obtain ⟨c, hc, hGc⟩ := exists_hasDerivAt_eq_slope G _ ht.2
    (fun s hs ↦ (hG_deriv s ⟨ht.1.trans_le hs.1, hs.2.trans_lt one_lt_two⟩).continuousAt
      |>.continuousWithinAt)
    (fun s hs ↦ hG_deriv s ⟨ht.1.trans hs.1, hs.2.trans one_lt_two⟩)
  have hc_Ioo : c ∈ Set.Ioo 0 1 := ⟨ht.1.trans hc.1, hc.2⟩
  let zc := stdNormalQuantile (1 - c / 2)
  have hzc_pos : 0 < zc := stdNormalQuantile_one_sub_half_pos hc_Ioo
  have hφc_pos : 0 < φ zc := gaussianPDFReal_pos 0 1 zc one_ne_zero
  have hmvt_Φ : zc * φ zc < cdf (gaussianReal 0 1) zc - 1 / 2 := by
    obtain ⟨ξ, hξ, hΦξ⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) _ hzc_pos
      (fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
        |>.continuousWithinAt)
      (fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hΦξ
    have hφ_lt : gaussianPDFReal 0 1 zc < gaussianPDFReal 0 1 ξ :=
      gaussianPDFReal_zero_one_strictAnti_nonneg hξ.1.le hξ.2
    rw [hΦξ, lt_div_iff₀ hzc_pos, mul_comm] at hφ_lt
    exact hφ_lt
  have hΦzc : cdf (gaussianReal 0 1) zc = 1 - c / 2 :=
    cdf_gaussianReal_stdNormalQuantile (by linarith [hc_Ioo.2]) (by linarith [hc_Ioo.1])
  have hderiv_neg : (zc / (3 * φ zc)) * (2 * zc * φ zc - (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hG1 : G 1 = 0 := by simp [G]
  change (zc / (3 * φ zc)) * (2 * zc * φ zc - (1 - c)) = (G 1 - G t) / (1 - t) at hGc
  rw [hGc, hG1, zero_sub, div_lt_iff₀ (sub_pos.mpr ht.2), zero_mul] at hderiv_neg
  have hGt_pos : 0 < G t := by linarith
  dsimp [G] at hGt_pos
  linarith

end Papers.arxiv_2504_21156
