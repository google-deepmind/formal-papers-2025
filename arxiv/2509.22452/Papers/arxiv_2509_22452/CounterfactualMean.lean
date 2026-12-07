module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.AIPW
public import Papers.arxiv_2509_22452.MixedBias

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Counterfactual Outcome Mean and Mixed-Bias Estimator Specializations

This module instantiates the mixed bias framework of `Papers.arxiv_2509_22452.MixedBias` on the
counterfactual outcome mean / missing-at-random (MAR) functional over `ℒ × Bool × ℝ`, proves
identification from Neyman--Rubin potential outcomes under conditional unconfoundedness and strict
positivity, and establishes exact algebraic agreement with `MeasureTheory.aipwScore` and the
outcome-regression / IPW / mixed-bias estimator specializations.

## Main declarations

- `Papers.arxiv_2509_22452.cfPropensity`, `Papers.arxiv_2509_22452.cfOutcomeReg`,
  `Papers.arxiv_2509_22452.cfCondOutcomeReg`,
  `Papers.arxiv_2509_22452.counterfactualMeanParam`: propensity score, treated-arm outcome
  regression, full conditional outcome regression, and counterfactual outcome mean identifying
  functional on `Measure (ℒ × Bool × ℝ)`.
- `Papers.arxiv_2509_22452.cfCondOutcomeReg_true_ae_eq_cfOutcomeReg`: almost-everywhere agreement
  of `cfCondOutcomeReg P (l, true)` with `cfOutcomeReg P l` under strict positivity on general
  measurable covariate spaces `ℒ`.
- `Papers.arxiv_2509_22452.integral_potentialOutcome_true_eq_counterfactualMeanParam`:
  identification of $\int Y_1\,\mathrm{d}\mu$ via `counterfactualMeanParam` under consistency
  (`ProbabilityTheory.realizedOutcome`), `ProbabilityTheory.IsUnconfounded`, and strict overlap.
- `Papers.arxiv_2509_22452.cfSab`, `Papers.arxiv_2509_22452.cfM₁`,
  `Papers.arxiv_2509_22452.cfM₂`, `Papers.arxiv_2509_22452.cfNuisanceA`,
  `Papers.arxiv_2509_22452.cfNuisanceB`: mixed-bias operators and nuisances for the
  counterfactual outcome mean, score agreement with `MeasureTheory.aipwScore`, and exact IPW / OR
  / mixed-bias estimator identities.

## Source correspondence

Source: `augmented_note_v6.tex`, Sections 2--3 (lines 195--201 and
212--221).

- Section 2, lines 195--201 (`b_P(Z) = A / P(A = 1 | L)` and IPW specialization):
  `cfPropensity`, `cfOutcomeReg`, `cfCondOutcomeReg`, `counterfactualMeanParam`, `cfSab`, `cfM₁`,
  `cfM₂`, `cfNuisanceA`, `cfNuisanceB`, `cfMixedBiasScore_eq_aipwScore`, `ipwTypeEstimator_cf_eq`,
  `outcomeRegressionEstimator_cf_eq`, `mixedBiasEstimator_cf_eq`.
- Section 3, lines 212--221 (counterfactual outcome mean under consistency, positivity, and
  no unmeasured confounding): `integral_potentialOutcome_true_eq_counterfactualMeanParam`,
  `cfCondOutcomeReg_true_ae_eq_cfOutcomeReg`.

Source statement notes:
- Section 3, line 220 (`arXiv:2509.22452v2`): the text writes `b_P(Z) = A Y / P(A = 1 | L)`
  instead of `b_P(Z) = A / P(A = 1 | L)` (cf. line 199). Repaired in `cfNuisanceB` and refuted
  in `Papers/arxiv_2509_22452/CounterfactualMean/ErrataExamples.lean` (see `README.md`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2509_22452

/-! ### 1. Counterfactual outcome mean setup and potential-outcomes identification -/

section CounterfactualSetup

variable {ℒ : Type*}

/-- Covariate projection $L(o) = l$ on the observed-data space $\mathcal{L} \times \mathrm{Bool}
\times \mathbb{R}$. -/
@[expose] def cfCovar (o : ℒ × Bool × ℝ) : ℒ := o.1

/-- Definitional equality for `cfCovar`. -/
lemma cfCovar_def : (cfCovar : ℒ × Bool × ℝ → ℒ) = Prod.fst := rfl

/-- Pointwise evaluation of `cfCovar`. -/
@[simp, grind =]
theorem cfCovar_apply (o : ℒ × Bool × ℝ) : cfCovar o = o.1 := rfl

/-- Covariate-treatment subvector $Z(o) = (l, a)$ on $\mathcal{L} \times \mathrm{Bool} \times
\mathbb{R}$. -/
@[expose] def cfSubvector (o : ℒ × Bool × ℝ) : ℒ × Bool := (o.1, o.2.1)

/-- Definitional equality for `cfSubvector`. -/
lemma cfSubvector_def : (cfSubvector : ℒ × Bool × ℝ → ℒ × Bool) = fun o ↦ (o.1, o.2.1) := rfl

/-- Pointwise evaluation of `cfSubvector`. -/
@[simp, grind =]
theorem cfSubvector_apply (o : ℒ × Bool × ℝ) : cfSubvector o = (o.1, o.2.1) := rfl

/-- Observed outcome projection $Y(o) = y$ on $\mathcal{L} \times \mathrm{Bool} \times
\mathbb{R}$. -/
@[expose] def cfOutcome (o : ℒ × Bool × ℝ) : ℝ := o.2.2

/-- Definitional equality for `cfOutcome`. -/
lemma cfOutcome_def : (cfOutcome : ℒ × Bool × ℝ → ℝ) = fun o ↦ o.2.2 := rfl

/-- Pointwise evaluation of `cfOutcome`. -/
@[simp, grind =]
theorem cfOutcome_apply (o : ℒ × Bool × ℝ) : cfOutcome o = o.2.2 := rfl

section ConditionalObjects

variable [MeasurableSpace ℒ]

private lemma eq_comp_fst_of_measurable_covarSigma {f : ℒ × Bool × ℝ → ℝ}
    (hf : Measurable[MeasureTheory.covarSigma ℒ] f) (o : ℒ × Bool × ℝ) :
    f (o.1, true, 0) = f o := by
  obtain ⟨S, _, hS⟩ := hf (measurableSet_singleton (f o))
  have ho : o ∈ Prod.fst ⁻¹' S := by rw [hS]; rfl
  have ho' : (o.1, true, (0 : ℝ)) ∈ f ⁻¹' {f o} := by rw [← hS]; exact ho
  exact ho'

private lemma measurable_comp_section_of_measurable_covarSigma {f : ℒ × Bool × ℝ → ℝ}
    (hf : Measurable[MeasureTheory.covarSigma ℒ] f) :
    Measurable fun l : ℒ ↦ f (l, true, 0) := by
  have hsec : @Measurable ℒ (ℒ × Bool × ℝ) inferInstance (MeasureTheory.covarSigma ℒ)
      (fun l ↦ (l, true, 0)) :=
    measurable_iff_comap_le.mpr (by
      rw [MeasureTheory.covarSigma_def, MeasurableSpace.comap_comp]
      change MeasurableSpace.comap id _ ≤ _
      rw [MeasurableSpace.comap_id])
  exact hf.comp hsec

private lemma eq_comp_subvector_of_measurable_covarTrtSigma {f : ℒ × Bool × ℝ → ℝ}
    (hf : Measurable[MeasureTheory.covarTrtSigma ℒ] f) (o : ℒ × Bool × ℝ) :
    f (o.1, o.2.1, 0) = f o := by
  obtain ⟨S, _, hS⟩ := hf (measurableSet_singleton (f o))
  have ho : o ∈ (fun o' : ℒ × Bool × ℝ ↦ (o'.1, o'.2.1)) ⁻¹' S := by rw [hS]; rfl
  have ho' : (o.1, o.2.1, (0 : ℝ)) ∈ f ⁻¹' {f o} := by rw [← hS]; exact ho
  exact ho'

private lemma measurable_comp_section_of_measurable_covarTrtSigma {f : ℒ × Bool × ℝ → ℝ}
    (hf : Measurable[MeasureTheory.covarTrtSigma ℒ] f) :
    Measurable fun z : ℒ × Bool ↦ f (z.1, z.2, 0) := by
  have hsec : @Measurable (ℒ × Bool) (ℒ × Bool × ℝ) inferInstance
      (MeasureTheory.covarTrtSigma ℒ) (fun z ↦ (z.1, z.2, 0)) :=
    measurable_iff_comap_le.mpr (by
      rw [MeasureTheory.covarTrtSigma_def, MeasurableSpace.comap_comp]
      change MeasurableSpace.comap id _ ≤ _
      rw [MeasurableSpace.comap_id])
  exact hf.comp hsec

/-- Propensity score $\pi_P(l) := \mathbb{E}_P[\mathbf{1}_{\{A = 1\}} \mid L = l]$ extracted from
`P[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ]`. -/
@[expose] noncomputable def cfPropensity (P : Measure (ℒ × Bool × ℝ)) (l : ℒ) : ℝ :=
  P[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] (l, true, 0)

/-- Definitional equality for `cfPropensity`. -/
lemma cfPropensity_def (P : Measure (ℒ × Bool × ℝ)) :
    cfPropensity P = fun l ↦ P[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] (l, true, 0) :=
  rfl

/-- Pointwise evaluation of `cfPropensity`. -/
@[simp, grind =]
theorem cfPropensity_apply (P : Measure (ℒ × Bool × ℝ)) (l : ℒ) :
    cfPropensity P l = P[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] (l, true, 0) := rfl

/-- `cfPropensity P` is measurable on $\mathcal{L}$. -/
theorem measurable_cfPropensity (P : Measure (ℒ × Bool × ℝ)) : Measurable (cfPropensity P) :=
  measurable_comp_section_of_measurable_covarSigma stronglyMeasurable_condExp.measurable

/-- Pointwise agreement `cfPropensity P o.1 = P[trtInd | covarSigma ℒ] o`. -/
theorem cfPropensity_comp_fst (P : Measure (ℒ × Bool × ℝ)) (o : ℒ × Bool × ℝ) :
    cfPropensity P o.1 = P[MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] o :=
  eq_comp_fst_of_measurable_covarSigma stronglyMeasurable_condExp.measurable o

/-- Treated-arm outcome regression $\mu_{1,P}(l) := \mathbb{E}_P[A Y \mid L = l] / \pi_P(l)$. -/
@[expose] noncomputable def cfOutcomeReg (P : Measure (ℒ × Bool × ℝ)) (l : ℒ) : ℝ :=
  P[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℒ] (l, true, 0) /
    cfPropensity P l

/-- Definitional equality for `cfOutcomeReg`. -/
lemma cfOutcomeReg_def (P : Measure (ℒ × Bool × ℝ)) :
    cfOutcomeReg P = fun l ↦
      P[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℒ] (l, true, 0) /
        cfPropensity P l := rfl

/-- Pointwise evaluation of `cfOutcomeReg`. -/
@[simp, grind =]
theorem cfOutcomeReg_apply (P : Measure (ℒ × Bool × ℝ)) (l : ℒ) :
    cfOutcomeReg P l =
      P[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℒ] (l, true, 0) /
        cfPropensity P l := rfl

/-- `cfOutcomeReg P` is measurable on $\mathcal{L}$. -/
theorem measurable_cfOutcomeReg (P : Measure (ℒ × Bool × ℝ)) : Measurable (cfOutcomeReg P) :=
  (measurable_comp_section_of_measurable_covarSigma stronglyMeasurable_condExp.measurable).div
    (measurable_cfPropensity P)

/-- Factorization `cfPropensity P o.1 * cfOutcomeReg P o.1 = P[trtInd * Y | covarSigma ℒ] o`
whenever `cfPropensity P o.1 ≠ 0`. -/
theorem cfPropensity_mul_cfOutcomeReg_comp_fst {P : Measure (ℒ × Bool × ℝ)}
    {o : ℒ × Bool × ℝ} (hne : cfPropensity P o.1 ≠ 0) :
    cfPropensity P o.1 * cfOutcomeReg P o.1 =
      P[fun o' ↦ MeasureTheory.trtInd o' * o'.2.2 | MeasureTheory.covarSigma ℒ] o := by
  rw [cfOutcomeReg_apply, mul_div_cancel₀ _ hne]
  exact eq_comp_fst_of_measurable_covarSigma stronglyMeasurable_condExp.measurable o

/-- Full conditional outcome regression $a_P^{\mathrm{full}}(l, a) := \mathbb{E}_P[Y \mid L = l,
A = a]$ on $\mathcal{L} \times \mathrm{Bool}$. -/
@[expose] noncomputable def cfCondOutcomeReg (P : Measure (ℒ × Bool × ℝ)) (z : ℒ × Bool) : ℝ :=
  P[fun o ↦ o.2.2 | MeasureTheory.covarTrtSigma ℒ] (z.1, z.2, 0)

/-- Definitional equality for `cfCondOutcomeReg`. -/
lemma cfCondOutcomeReg_def (P : Measure (ℒ × Bool × ℝ)) :
    cfCondOutcomeReg P = fun z ↦
      P[fun o ↦ o.2.2 | MeasureTheory.covarTrtSigma ℒ] (z.1, z.2, 0) := rfl

/-- Pointwise evaluation of `cfCondOutcomeReg`. -/
@[simp, grind =]
theorem cfCondOutcomeReg_apply (P : Measure (ℒ × Bool × ℝ)) (z : ℒ × Bool) :
    cfCondOutcomeReg P z =
      P[fun o ↦ o.2.2 | MeasureTheory.covarTrtSigma ℒ] (z.1, z.2, 0) := rfl

/-- `cfCondOutcomeReg P` is measurable on $\mathcal{L} \times \mathrm{Bool}$. -/
theorem measurable_cfCondOutcomeReg (P : Measure (ℒ × Bool × ℝ)) :
    Measurable (cfCondOutcomeReg P) :=
  measurable_comp_section_of_measurable_covarTrtSigma stronglyMeasurable_condExp.measurable

/-- Pointwise agreement `cfCondOutcomeReg P (cfSubvector o) = P[Y | covarTrtSigma ℒ] o`. -/
theorem cfCondOutcomeReg_comp_subvector (P : Measure (ℒ × Bool × ℝ)) (o : ℒ × Bool × ℝ) :
    cfCondOutcomeReg P (cfSubvector o) =
      P[fun o' ↦ o'.2.2 | MeasureTheory.covarTrtSigma ℒ] o :=
  eq_comp_subvector_of_measurable_covarTrtSigma stronglyMeasurable_condExp.measurable o

private lemma setIntegral_cfPropensity_mul_condOutcomeReg_eq (P : Measure (ℒ × Bool × ℝ))
    [IsFiniteMeasure P] (hY : Integrable (fun o : ℒ × Bool × ℝ ↦ o.2.2) P)
    {δ : ℝ} (hδ : 0 < δ) (hoverlap : ∀ᵐ o ∂P, δ ≤ cfPropensity P o.1)
    {U : Set ℒ} (hU : MeasurableSet U) {K : ℕ}
    (hK : ∀ l ∈ U, |cfCondOutcomeReg P (l, true)| ≤ (K : ℝ)) :
    IntegrableOn (fun o : ℒ × Bool × ℝ ↦
        cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true)) (Prod.fst ⁻¹' U) P ∧
      ∫ o in Prod.fst ⁻¹' U, cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) ∂P =
        ∫ o in Prod.fst ⁻¹' U, cfPropensity P o.1 * cfOutcomeReg P o.1 ∂P := by
  have hcov_le : MeasureTheory.covarSigma ℒ ≤
      (inferInstance : MeasurableSpace (ℒ × Bool × ℝ)) :=
    MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le
  have htrt_meas : Measurable (MeasureTheory.trtInd (𝒲 := ℒ)) := by
    change Measurable fun o : ℒ × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0
    exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
      measurable_const measurable_const
  have htrt_bd : ∀ o : ℒ × Bool × ℝ, ‖MeasureTheory.trtInd o‖ ≤ 1 := fun o ↦ by
    rw [Real.norm_of_nonneg (MeasureTheory.trtInd_nonneg o)]; exact MeasureTheory.trtInd_le_one o
  have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := ℒ)) P :=
    (integrable_const (1 : ℝ)).mono' htrt_meas.aestronglyMeasurable (ae_of_all _ htrt_bd)
  have hprod_int : Integrable (fun o : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) P :=
    hY.bdd_mul htrt_meas.aestronglyMeasurable (ae_of_all _ htrt_bd)
  have hf₁_meas : Measurable fun l : ℒ ↦ cfCondOutcomeReg P (l, true) :=
    (measurable_cfCondOutcomeReg P).comp (measurable_id.prodMk measurable_const)
  have hπ_int : Integrable (fun o : ℒ × Bool × ℝ ↦ cfPropensity P o.1) P :=
    integrable_condExp.congr (ae_of_all _ fun o ↦ (cfPropensity_comp_fst P o).symm)
  let E : Set (ℒ × Bool × ℝ) := Prod.fst ⁻¹' U
  have hE_cov : MeasurableSet[MeasureTheory.covarSigma ℒ] E := ⟨U, hU, rfl⟩
  have hE : MeasurableSet E := hcov_le _ hE_cov
  let E₁ : Set (ℒ × Bool × ℝ) := (fun o : ℒ × Bool × ℝ ↦ (o.1, o.2.1)) ⁻¹' (U ×ˢ {true})
  have hE₁_trt : MeasurableSet[MeasureTheory.covarTrtSigma ℒ] E₁ :=
    ⟨U ×ˢ {true}, hU.prod (measurableSet_singleton true), rfl⟩
  have hE₁ : MeasurableSet E₁ := MeasureTheory.covarTrtSigma_le _ hE₁_trt
  let u : ℒ × Bool × ℝ → ℝ := fun o ↦ U.indicator (fun l ↦ cfCondOutcomeReg P (l, true)) o.1
  have hu_sm : StronglyMeasurable[MeasureTheory.covarSigma ℒ] u :=
    ((hf₁_meas.indicator hU).comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hu_bd : ∀ o : ℒ × Bool × ℝ, ‖u o‖ ≤ (K : ℝ) := fun o ↦ by
    rw [Real.norm_eq_abs]; dsimp [u]
    by_cases ho : o.1 ∈ U
    · rw [Set.indicator_of_mem ho]; exact hK o.1 ho
    · rw [Set.indicator_of_notMem ho, abs_zero]; positivity
  have hu_trt_int : Integrable (u * MeasureTheory.trtInd) P :=
    htrt_int.bdd_mul (hu_sm.mono hcov_le).aestronglyMeasurable (ae_of_all _ hu_bd)
  have h_ind_cond : (fun o ↦ u o * MeasureTheory.trtInd o) =
      E₁.indicator (fun o ↦ cfCondOutcomeReg P (cfSubvector o)) := by
    ext ⟨l, a, y⟩
    by_cases hl : l ∈ U <;> cases a <;>
      simp [u, E₁, hl, MeasureTheory.trtInd_def, cfSubvector_apply]
  have h_ind_Y : E₁.indicator (fun o : ℒ × Bool × ℝ ↦ o.2.2) =
      E.indicator (fun o ↦ MeasureTheory.trtInd o * o.2.2) := by
    ext ⟨l, a, y⟩
    by_cases hl : l ∈ U <;> cases a <;> simp [E₁, E, hl, MeasureTheory.trtInd_def]
  have h_ind_lhs : u * (fun o ↦ cfPropensity P o.1) =
      E.indicator (fun o ↦ cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true)) := by
    ext o; simp only [Pi.mul_apply, u, E]
    by_cases ho : o.1 ∈ U
    · simp [ho, mul_comm]
    · simp [ho]
  have h1 : IntegrableOn (fun o : ℒ × Bool × ℝ ↦
      cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true)) E P := by
    have h1' : Integrable (u * (fun o ↦ cfPropensity P o.1)) P :=
      hπ_int.bdd_mul (hu_sm.mono hcov_le).aestronglyMeasurable (ae_of_all _ hu_bd)
    rw [h_ind_lhs] at h1'
    exact (integrable_indicator_iff hE).mp h1'
  refine ⟨h1, ?_⟩
  have h_lhs_eq : ∫ o, u o * MeasureTheory.trtInd o ∂P =
      ∫ o in E, cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) ∂P := by
    have hu_mul : (fun o ↦ u o * MeasureTheory.trtInd o) = u * MeasureTheory.trtInd := rfl
    rw [hu_mul, ← integral_condExp hcov_le (f := u * MeasureTheory.trtInd)]
    have hce := condExp_mul_of_stronglyMeasurable_left hu_sm hu_trt_int htrt_int
    have hce' : P[u * MeasureTheory.trtInd | MeasureTheory.covarSigma ℒ] =ᵐ[P]
        u * (fun o ↦ cfPropensity P o.1) := by
      filter_upwards [hce] with o ho
      rw [ho, Pi.mul_apply, Pi.mul_apply, cfPropensity_comp_fst]
    rw [integral_congr_ae hce', h_ind_lhs, integral_indicator hE]
  have h_rhs_eq : ∫ o, u o * MeasureTheory.trtInd o ∂P =
      ∫ o in E, cfPropensity P o.1 * cfOutcomeReg P o.1 ∂P := by
    have hce₁ : ∫ o in E₁, cfCondOutcomeReg P (cfSubvector o) ∂P =
        ∫ o in E₁, P[fun o' ↦ o'.2.2 | MeasureTheory.covarTrtSigma ℒ] o ∂P :=
      setIntegral_congr_ae hE₁ (Eventually.of_forall fun o _ ↦ cfCondOutcomeReg_comp_subvector P o)
    rw [h_ind_cond, integral_indicator hE₁, hce₁,
      setIntegral_condExp MeasureTheory.covarTrtSigma_le hY hE₁_trt,
      ← integral_indicator hE₁, h_ind_Y, integral_indicator hE,
      ← setIntegral_condExp hcov_le hprod_int hE_cov]
    exact setIntegral_congr_ae hE (hoverlap.mono fun o ho _ ↦
      (cfPropensity_mul_cfOutcomeReg_comp_fst (hδ.trans_le ho).ne').symm)
  exact h_lhs_eq.symm.trans h_rhs_eq

private lemma null_set_of_sign_sub_pos (P : Measure (ℒ × Bool × ℝ))
    [IsFiniteMeasure P] (hY : Integrable (fun o : ℒ × Bool × ℝ ↦ o.2.2) P)
    {δ : ℝ} (hδ : 0 < δ) (hoverlap : ∀ᵐ o ∂P, δ ≤ cfPropensity P o.1)
    {S : Set ℒ} (hS : MeasurableSet S) (c : ℝ)
    (hpos : ∀ l ∈ S, 0 < c * (cfCondOutcomeReg P (l, true) - cfOutcomeReg P l)) :
    P (Prod.fst ⁻¹' S) = 0 := by
  have hcov_le : MeasureTheory.covarSigma ℒ ≤
      (inferInstance : MeasurableSpace (ℒ × Bool × ℝ)) :=
    MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le
  have hf₁_meas : Measurable fun l : ℒ ↦ cfCondOutcomeReg P (l, true) :=
    (measurable_cfCondOutcomeReg P).comp (measurable_id.prodMk measurable_const)
  have hg₁_int : Integrable (fun o : ℒ × Bool × ℝ ↦
      cfPropensity P o.1 * cfOutcomeReg P o.1) P :=
    integrable_condExp.congr (hoverlap.mono fun o ho ↦
      (cfPropensity_mul_cfOutcomeReg_comp_fst (hδ.trans_le ho).ne').symm)
  have hK_null : ∀ K : ℕ, P (Prod.fst ⁻¹' (S ∩ {l | |cfCondOutcomeReg P (l, true)| ≤ K})) = 0 := by
    intro K
    let U : Set ℒ := S ∩ {l | |cfCondOutcomeReg P (l, true)| ≤ (K : ℝ)}
    have hU : MeasurableSet U :=
      hS.inter (measurableSet_le (continuous_abs.measurable.comp hf₁_meas) measurable_const)
    let E : Set (ℒ × Bool × ℝ) := Prod.fst ⁻¹' U
    have hE : MeasurableSet E := hcov_le _ ⟨U, hU, rfl⟩
    obtain ⟨h1_int, h_eq⟩ := setIntegral_cfPropensity_mul_condOutcomeReg_eq P hY hδ hoverlap hU
      (fun _ hl ↦ hl.2)
    have h_diff_int : Integrable (fun o : ℒ × Bool × ℝ ↦
        c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
          cfPropensity P o.1 * cfOutcomeReg P o.1)) (P.restrict E) :=
      (h1_int.sub hg₁_int.integrableOn).const_mul c
    have h_nonneg : ∀ᵐ o ∂(P.restrict E), (0 : ℝ) ≤
        c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
          cfPropensity P o.1 * cfOutcomeReg P o.1) := by
      rw [ae_restrict_iff' hE]
      filter_upwards [hoverlap] with o ho hoE
      have hmul_pos := mul_pos (hδ.trans_le ho) (hpos o.1 hoE.1)
      linarith [show cfPropensity P o.1 * (c * (cfCondOutcomeReg P (o.1, true) -
          cfOutcomeReg P o.1)) = c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
          cfPropensity P o.1 * cfOutcomeReg P o.1) by ring]
    have h_int_zero : ∫ o in E, c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
        cfPropensity P o.1 * cfOutcomeReg P o.1) ∂P = 0 := by
      rw [integral_const_mul, integral_sub h1_int hg₁_int.integrableOn, h_eq, sub_self, mul_zero]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_diff_int).mp h_int_zero
    have hempty : ∀ᵐ o ∂(P.restrict E), False := by
      have hae0' : ∀ᵐ o ∂P, o ∈ E → c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
          cfPropensity P o.1 * cfOutcomeReg P o.1) = 0 := (ae_restrict_iff' hE).mp hae0
      rw [ae_restrict_iff' hE]
      filter_upwards [hae0', hoverlap] with o ho0 hoπ hoE
      have hmul_pos := mul_pos (hδ.trans_le hoπ) (hpos o.1 hoE.1)
      have h_id : cfPropensity P o.1 * (c * (cfCondOutcomeReg P (o.1, true) -
          cfOutcomeReg P o.1)) = c * (cfPropensity P o.1 * cfCondOutcomeReg P (o.1, true) -
          cfPropensity P o.1 * cfOutcomeReg P o.1) := by ring
      linarith [ho0 hoE]
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hempty
  have hunion : (Prod.fst ⁻¹' S : Set (ℒ × Bool × ℝ)) =
      ⋃ K : ℕ, Prod.fst ⁻¹' (S ∩ {l | |cfCondOutcomeReg P (l, true)| ≤ (K : ℝ)}) := by
    ext o; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ho ↦ let ⟨K, hK⟩ := exists_nat_ge |cfCondOutcomeReg P (o.1, true)|; ⟨K, ho, hK⟩,
      fun ⟨_, ho, _⟩ ↦ ho⟩
  rw [hunion]
  exact measure_iUnion_null hK_null

/-- Under integrable outcome and strictly positive propensity score on an arbitrary measurable
covariate space `ℒ`, `cfCondOutcomeReg P (l, true)` agrees $P$-almost everywhere with
`cfOutcomeReg P l`. -/
theorem cfCondOutcomeReg_true_ae_eq_cfOutcomeReg (P : Measure (ℒ × Bool × ℝ))
    [IsFiniteMeasure P] (hY : Integrable (fun o : ℒ × Bool × ℝ ↦ o.2.2) P)
    {δ : ℝ} (hδ : 0 < δ) (hoverlap : ∀ᵐ o ∂P, δ ≤ cfPropensity P o.1) :
    (fun o : ℒ × Bool × ℝ ↦ cfCondOutcomeReg P (o.1, true)) =ᵐ[P]
      fun o ↦ cfOutcomeReg P o.1 := by
  have hf₁_meas : Measurable fun l : ℒ ↦ cfCondOutcomeReg P (l, true) :=
    (measurable_cfCondOutcomeReg P).comp (measurable_id.prodMk measurable_const)
  have hf₂_meas : Measurable (cfOutcomeReg P) := measurable_cfOutcomeReg P
  have h_pos_null := null_set_of_sign_sub_pos P hY hδ hoverlap
    (measurableSet_lt hf₂_meas hf₁_meas) 1
      (fun _ h ↦ by linarith [show cfOutcomeReg P _ < _ from h])
  have h_neg_null := null_set_of_sign_sub_pos P hY hδ hoverlap
    (measurableSet_lt hf₁_meas hf₂_meas) (-1)
      (fun _ h ↦ by linarith [show _ < cfOutcomeReg P _ from h])
  have h_compl_pos : ∀ᵐ o ∂P,
      o ∉ (Prod.fst ⁻¹' {l | cfOutcomeReg P l < cfCondOutcomeReg P (l, true)} :
        Set (ℒ × Bool × ℝ)) := compl_mem_ae_iff.mpr h_pos_null
  have h_compl_neg : ∀ᵐ o ∂P,
      o ∉ (Prod.fst ⁻¹' {l | cfCondOutcomeReg P (l, true) < cfOutcomeReg P l} :
        Set (ℒ × Bool × ℝ)) := compl_mem_ae_iff.mpr h_neg_null
  filter_upwards [h_compl_pos, h_compl_neg] with o ho1 ho2
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at ho1 ho2
  exact le_antisymm ho1 ho2

/-- The counterfactual outcome mean identifying functional
$\chi_{\mathrm{cf}}(P) := \int \mu_{1,P}(l)\,\mathrm{d}P(l, a, y)$. -/
@[expose] noncomputable def counterfactualMeanParam (P : Measure (ℒ × Bool × ℝ)) : ℝ :=
  ∫ o, cfOutcomeReg P o.1 ∂P

/-- Definitional equality for `counterfactualMeanParam`. -/
lemma counterfactualMeanParam_def (P : Measure (ℒ × Bool × ℝ)) :
    counterfactualMeanParam P = ∫ o, cfOutcomeReg P o.1 ∂P := rfl

private lemma measurable_trtInd_cf : Measurable (MeasureTheory.trtInd (𝒲 := ℒ)) := by
  change Measurable fun o : ℒ × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    measurable_const measurable_const

private lemma condExp_covarSigma_map_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {L : Ω → ℒ} (hL : Measurable L) {Φ : Ω → ℒ × Bool × ℝ}
    (hΦ : Measurable Φ) (hΦ_fst : ∀ ω, (Φ ω).1 = L ω)
    {f : ℒ × Bool × ℝ → ℝ} (hf : Integrable f (μ.map Φ))
    {g : Ω → ℝ} (hg : Integrable g μ) (hgf : ∀ ω, g ω = f (Φ ω)) :
    let h : ℒ → ℝ := fun l ↦ (μ.map Φ)[f | MeasureTheory.covarSigma ℒ] (l, true, 0)
    Measurable h ∧ Integrable (fun ω ↦ h (L ω)) μ ∧
      (fun ω ↦ h (L ω)) =ᵐ[μ] μ[g | MeasurableSpace.comap L inferInstance] := by
  intro h
  have hcov_le : MeasureTheory.covarSigma ℒ ≤
      (inferInstance : MeasurableSpace (ℒ × Bool × ℝ)) :=
    MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le
  have hh_meas : Measurable h :=
    measurable_comp_section_of_measurable_covarSigma stronglyMeasurable_condExp.measurable
  have hh_fst : ∀ o : ℒ × Bool × ℝ, h o.1 = (μ.map Φ)[f | MeasureTheory.covarSigma ℒ] o :=
    fun o ↦ eq_comp_fst_of_measurable_covarSigma stronglyMeasurable_condExp.measurable o
  have hh_int : Integrable (fun ω ↦ h (L ω)) μ := by
    have hcomp := (integrable_map_measure
      (stronglyMeasurable_condExp.mono hcov_le).aestronglyMeasurable hΦ.aemeasurable).mp
      (integrable_condExp (μ := μ.map Φ) (m := MeasureTheory.covarSigma ℒ) (f := f))
    exact hcomp.congr (Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply, ← hΦ_fst ω, hh_fst (Φ ω)])
  refine ⟨hh_meas, hh_int, ae_eq_condExp_of_forall_setIntegral_eq hL.comap_le hg
    (fun _ _ _ ↦ hh_int.integrableOn) (fun t ht _ ↦ ?_)
    ((hh_meas.comp (comap_measurable L)).stronglyMeasurable.aestronglyMeasurable)⟩
  obtain ⟨S, hS, rfl⟩ := ht
  have hE : MeasurableSet[MeasureTheory.covarSigma ℒ] (Prod.fst ⁻¹' S) := ⟨S, hS, rfl⟩
  have hpre : Φ ⁻¹' (Prod.fst ⁻¹' S) = L ⁻¹' S := by ext ω; simp [hΦ_fst ω]
  have hmap0 : ∫ y in Prod.fst ⁻¹' S, (h ∘ Prod.fst) y ∂(μ.map Φ) =
      ∫ ω in L ⁻¹' S, (h ∘ Prod.fst) (Φ ω) ∂μ := by
    rw [← hpre]
    exact setIntegral_map (hcov_le _ hE) (hh_meas.comp measurable_fst).aestronglyMeasurable
      hΦ.aemeasurable
  have h1 : ∫ ω in L ⁻¹' S, h (L ω) ∂μ =
      ∫ o in Prod.fst ⁻¹' S, (μ.map Φ)[f | MeasureTheory.covarSigma ℒ] o ∂(μ.map Φ) := by
    have hcongr : ∫ ω in L ⁻¹' S, h (L ω) ∂μ = ∫ ω in L ⁻¹' S, (h ∘ Prod.fst) (Φ ω) ∂μ :=
      setIntegral_congr_ae (hL hS) (Eventually.of_forall fun ω _ ↦ by
        simp only [Function.comp_apply, hΦ_fst ω])
    rw [hcongr, ← hmap0]
    exact setIntegral_congr_ae (hcov_le _ hE) (Eventually.of_forall fun o _ ↦ hh_fst o)
  have hmap1 : ∫ y in Prod.fst ⁻¹' S, f y ∂(μ.map Φ) = ∫ ω in L ⁻¹' S, f (Φ ω) ∂μ := by
    rw [← hpre]
    exact setIntegral_map (hcov_le _ hE) hf.aestronglyMeasurable hΦ.aemeasurable
  rw [h1, setIntegral_condExp hcov_le hf hE, hmap1]
  exact setIntegral_congr_ae (hL hS) (Eventually.of_forall fun ω _ ↦ (hgf ω).symm)

/-- **Nonparametric identification of the counterfactual outcome mean.** Under consistency
$Y^{\mathrm{obs}} = \mathrm{realizedOutcome}(A, Y)$, conditional unconfoundedness
`ProbabilityTheory.IsUnconfounded A (Y false) (Y true) (mℒ.comap L) _ μ`, and strict positivity
$\delta \le e_\mu(A \mid L)$ ($\delta > 0$), the marginal potential outcome mean $\int Y_1\,d\mu$
coincides with `counterfactualMeanParam` evaluated at the induced law of
$(L, A, Y^{\mathrm{obs}})$. -/
theorem integral_potentialOutcome_true_eq_counterfactualMeanParam
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : Ω → ℒ} (hL : Measurable L) {A : Ω → Bool} (hA : Measurable A)
    {Y : Bool → Ω → ℝ} (hY₀_meas : Measurable (Y false)) (hY₁_meas : Measurable (Y true))
    (hY₀_int : Integrable (Y false) μ) (hY₁_int : Integrable (Y true) μ)
    (hUnc : ProbabilityTheory.IsUnconfounded A (Y false) (Y true)
      (MeasurableSpace.comap L inferInstance) hL.comap_le μ)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hoverlap : ∀ᵐ ω ∂μ, δ ≤ ProbabilityTheory.propensityScore A
      (MeasurableSpace.comap L inferInstance) μ ω) :
    ∫ ω, Y true ω ∂μ =
      counterfactualMeanParam
        (μ.map fun ω ↦ (L ω, A ω, ProbabilityTheory.realizedOutcome A Y ω)) := by
  let Φ : Ω → ℒ × Bool × ℝ := fun ω ↦ (L ω, A ω, ProbabilityTheory.realizedOutcome A Y ω)
  have hYobs_meas : Measurable (ProbabilityTheory.realizedOutcome A Y) :=
    hA.realizedOutcome hY₀_meas hY₁_meas
  have hYobs_int : Integrable (ProbabilityTheory.realizedOutcome A Y) μ :=
    hY₀_int.realizedOutcome hA hY₁_int
  have hΦ_meas : Measurable Φ := hL.prodMk (hA.prodMk hYobs_meas)
  have : IsProbabilityMeasure (μ.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have htrt_P : Integrable (MeasureTheory.trtInd (𝒲 := ℒ)) (μ.map Φ) :=
    (integrable_const (1 : ℝ)).mono' measurable_trtInd_cf.aestronglyMeasurable
      (Eventually.of_forall fun o ↦ by
        rw [Real.norm_of_nonneg (MeasureTheory.trtInd_nonneg o)]
        exact MeasureTheory.trtInd_le_one o)
  have h_prop_ae : (fun ω ↦ cfPropensity (μ.map Φ) (L ω)) =ᵐ[μ]
      ProbabilityTheory.propensityScore A (MeasurableSpace.comap L inferInstance) μ :=
    (condExp_covarSigma_map_ae_eq hL hΦ_meas (fun _ ↦ rfl) htrt_P
      ((integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton true)))
      (fun ω ↦ by dsimp [Φ]; rw [MeasureTheory.trtInd_def]; by_cases h : A ω =
        true <;> simp [h])).2.2
  have h_ind_Y_int : Integrable
      (fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        ProbabilityTheory.realizedOutcome A Y ω) μ :=
    hYobs_int.bdd_mul (c := 1)
      ((measurable_const.indicator (hA (measurableSet_singleton true))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
  have h_prod_eq : ∀ ω, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      ProbabilityTheory.realizedOutcome A Y ω = MeasureTheory.trtInd (Φ ω) * (Φ ω).2.2 :=
    fun ω ↦ by dsimp [Φ]; rw [MeasureTheory.trtInd_def]; by_cases h : A ω = true <;> simp [h]
  have h_prod_P : Integrable (fun o : ℒ × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) (μ.map Φ) :=
    (integrable_map_measure
      (measurable_trtInd_cf.mul (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      hΦ_meas.aemeasurable).mpr (h_ind_Y_int.congr (Eventually.of_forall h_prod_eq))
  have hnumCe_ae := (condExp_covarSigma_map_ae_eq hL hΦ_meas (fun _ ↦ rfl) h_prod_P
    h_ind_Y_int h_prod_eq).2.2.trans
    (ProbabilityTheory.condExp_indicator_true_mul_realizedOutcome_ae_eq hL.comap_le hA
      hY₀_meas hY₁_meas hY₁_int hUnc)
  have h_reg_ae : (fun ω ↦ cfOutcomeReg (μ.map Φ) (L ω)) =ᵐ[μ]
      μ[Y true | MeasurableSpace.comap L inferInstance] := by
    filter_upwards [h_prop_ae, hoverlap, hnumCe_ae] with ω hpe hδ hnum
    have he_ne : ProbabilityTheory.propensityScore A (MeasurableSpace.comap L inferInstance) μ ω ≠
        0 := (hδ_pos.trans_le hδ).ne'
    have hne : cfPropensity (μ.map Φ) (L ω) ≠ 0 := by rwa [hpe]
    have hmul : ProbabilityTheory.propensityScore A (MeasurableSpace.comap L inferInstance) μ ω *
          cfOutcomeReg (μ.map Φ) (L ω) =
        ProbabilityTheory.propensityScore A (MeasurableSpace.comap L inferInstance) μ ω *
          μ[Y true | MeasurableSpace.comap L inferInstance] ω := by
      conv_lhs => rw [← hpe, cfOutcomeReg_apply]
      rw [mul_div_cancel₀ _ hne]; exact hnum
    exact mul_left_cancel₀ he_ne hmul
  have hmap2 : ∫ o, (cfOutcomeReg (μ.map Φ) ∘ Prod.fst) o ∂(μ.map Φ) =
      ∫ ω, cfOutcomeReg (μ.map Φ) (L ω) ∂μ :=
    integral_map hΦ_meas.aemeasurable
      ((measurable_cfOutcomeReg (μ.map Φ)).comp measurable_fst).aestronglyMeasurable
  rw [counterfactualMeanParam_def]
  exact (integral_condExp hL.comap_le).symm.trans
    ((integral_congr_ae h_reg_ae.symm).trans hmap2.symm)

end ConditionalObjects

end CounterfactualSetup

/-! ### 2. Mixed-bias score decomposition and estimator specializations -/

section MixedBiasInstantiation

variable {ℒ : Type*}

/-- Interaction weight $s_{ab}(o) := -1$ for the counterfactual outcome mean. -/
@[expose] def cfSab (_ : ℒ × Bool × ℝ) : ℝ := -1

/-- Definitional equality for `cfSab`. -/
lemma cfSab_def : (cfSab : ℒ × Bool × ℝ → ℝ) = fun _ ↦ -1 := rfl

/-- Pointwise evaluation of `cfSab`. -/
@[simp, grind =]
theorem cfSab_apply (o : ℒ × Bool × ℝ) : cfSab o = -1 := rfl

/-- First linear operator $m_1(o, h) := h(l, 1)$ evaluating $h$ at active treatment $A = 1$. -/
@[expose] def cfM₁ (ℒ : Type*) : ((ℒ × Bool) → ℝ) →ₗ[ℝ] (ℒ × Bool × ℝ → ℝ) where
  toFun h o := h (o.1, true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `cfM₁`. -/
@[simp, grind =]
theorem cfM₁_apply (ℒ : Type*) (h : (ℒ × Bool) → ℝ) (o : ℒ × Bool × ℝ) :
    cfM₁ ℒ h o = h (o.1, true) := rfl

/-- Second linear operator $m_2(o, g) := g(l, a) y$ weighting the observed outcome $Y$ by $g(Z)$.
-/
@[expose] def cfM₂ (ℒ : Type*) : ((ℒ × Bool) → ℝ) →ₗ[ℝ] (ℒ × Bool × ℝ → ℝ) where
  toFun g o := g (o.1, o.2.1) * o.2.2
  map_add' f g := by ext o; dsimp; ring
  map_smul' c f := by ext o; dsimp; ring

/-- Pointwise evaluation of `cfM₂`. -/
@[simp, grind =]
theorem cfM₂_apply (ℒ : Type*) (g : (ℒ × Bool) → ℝ) (o : ℒ × Bool × ℝ) :
    cfM₂ ℒ g o = g (o.1, o.2.1) * o.2.2 := rfl

/-- Outcome-regression nuisance $a_P(l, a) := \mu_{1,P}(l)$ for the counterfactual outcome mean. -/
@[expose] noncomputable def cfNuisanceA [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ))
    (z : ℒ × Bool) : ℝ :=
  cfOutcomeReg P z.1

/-- Definitional equality for `cfNuisanceA`. -/
lemma cfNuisanceA_def [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ)) :
    cfNuisanceA P = fun z ↦ cfOutcomeReg P z.1 := rfl

/-- Pointwise evaluation of `cfNuisanceA`. -/
@[simp, grind =]
theorem cfNuisanceA_apply [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ)) (z : ℒ × Bool) :
    cfNuisanceA P z = cfOutcomeReg P z.1 := rfl

/-- Inverse-propensity nuisance $b_P(l, a) := \mathbf{1}_{\{a = 1\}} / \pi_P(l)$ for the
counterfactual outcome mean. -/
@[expose] noncomputable def cfNuisanceB [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ))
    (z : ℒ × Bool) : ℝ :=
  (if z.2 then 1 else 0) / cfPropensity P z.1

/-- Definitional equality for `cfNuisanceB`. -/
lemma cfNuisanceB_def [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ)) :
    cfNuisanceB P = fun z ↦ (if z.2 then 1 else 0) / cfPropensity P z.1 := rfl

/-- Pointwise evaluation of `cfNuisanceB`. -/
@[simp, grind =]
theorem cfNuisanceB_apply [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ)) (z : ℒ × Bool) :
    cfNuisanceB P z = (if z.2 then 1 else 0) / cfPropensity P z.1 := rfl

/-- Exact pointwise agreement between the counterfactual mixed-bias influence score and
`MeasureTheory.aipwScore` for arbitrary candidate nuisance functions $(\pi, \mu_1)$ and parameter
value $\theta$. -/
theorem cfMixedBiasScore_eq_aipwScore (π μ₁ : ℒ → ℝ) (θ : ℝ) (o : ℒ × Bool × ℝ) :
    cfSab o * (fun z : ℒ × Bool ↦ μ₁ z.1) (cfSubvector o) *
        (fun z : ℒ × Bool ↦ (if z.2 then 1 else 0) / π z.1) (cfSubvector o) +
      cfM₁ ℒ (fun z : ℒ × Bool ↦ μ₁ z.1) o +
      cfM₂ ℒ (fun z : ℒ × Bool ↦ (if z.2 then 1 else 0) / π z.1) o - θ =
    MeasureTheory.aipwScore π μ₁ θ o := by
  simp only [cfSab_apply, cfSubvector_apply, cfM₁_apply, cfM₂_apply, MeasureTheory.aipwScore_apply,
    MeasureTheory.trtInd_def]
  rcases o with ⟨l, a, y⟩
  cases a
  · simp
  · simp; ring

/-- True-nuisance specialization of `cfMixedBiasScore_eq_aipwScore` at $P$. -/
theorem cfMixedBiasScore_true_eq_aipwScore [MeasurableSpace ℒ] (P : Measure (ℒ × Bool × ℝ))
    (o : ℒ × Bool × ℝ) :
    cfSab o * cfNuisanceA P (cfSubvector o) * cfNuisanceB P (cfSubvector o) +
      cfM₁ ℒ (cfNuisanceA P) o + cfM₂ ℒ (cfNuisanceB P) o + 0 - counterfactualMeanParam P =
    MeasureTheory.aipwScore (cfPropensity P) (cfOutcomeReg P) (counterfactualMeanParam P) o := by
  rw [add_zero]
  exact cfMixedBiasScore_eq_aipwScore (cfPropensity P) (cfOutcomeReg P)
    (counterfactualMeanParam P) o

/-- Specializing `ipwTypeEstimator` with
$\widehat{b}(l, a) = \mathbf{1}_{\{a=1\}} / \widehat{\pi}(l)$ recovers the standard
Horvitz--Thompson / IPW empirical average $\mathbb{P}_n\{A Y / \widehat{\pi}(L)\}$. -/
theorem ipwTypeEstimator_cf_eq {n : ℕ} (O : Fin n → ℒ × Bool × ℝ) (π_hat : ℒ → ℝ) :
    ipwTypeEstimator O cfSubvector cfSab (cfM₁ ℒ) (cfM₂ ℒ)
      (fun z ↦ (if z.2 then 1 else 0) / π_hat z.1) =
    MeasureTheory.empiricalMean O (fun o ↦ MeasureTheory.trtInd o * o.2.2 / π_hat o.1) := by
  rw [ipwTypeEstimator_eq_empiricalMean]
  congr 1
  ext o
  simp only [cfM₂_apply, MeasureTheory.trtInd_def]
  ring

/-- Specializing `outcomeRegressionEstimator` with $\widehat{a}(l, a) = \widehat{\mu}_1(l)$
recovers the plug-in outcome-regression empirical average $\mathbb{P}_n\{\widehat{\mu}_1(L)\}$. -/
theorem outcomeRegressionEstimator_cf_eq {n : ℕ} (O : Fin n → ℒ × Bool × ℝ) (μ₁_hat : ℒ → ℝ) :
    outcomeRegressionEstimator O cfSubvector cfSab (cfM₁ ℒ) (cfM₂ ℒ) (fun z ↦ μ₁_hat z.1) =
      MeasureTheory.empiricalMean O (fun o ↦ μ₁_hat o.1) := by
  rw [outcomeRegressionEstimator_eq_empiricalMean]
  rfl

/-- Specializing `mixedBiasEstimator` with $(\widehat{a}, \widehat{b})$ recovers the empirical
mean of `MeasureTheory.aipwScore π_hat μ₁_hat 0`. -/
theorem mixedBiasEstimator_cf_eq {n : ℕ} (O : Fin n → ℒ × Bool × ℝ) (π_hat μ₁_hat : ℒ → ℝ) :
    mixedBiasEstimator O cfSubvector cfSab (cfM₁ ℒ) (cfM₂ ℒ)
      (fun z ↦ μ₁_hat z.1) (fun z ↦ (if z.2 then 1 else 0) / π_hat z.1) =
    MeasureTheory.empiricalMean O (fun o ↦ MeasureTheory.aipwScore π_hat μ₁_hat 0 o) := by
  rw [mixedBiasEstimator_eq_empiricalMean]
  congr 1
  ext o
  have h := cfMixedBiasScore_eq_aipwScore π_hat μ₁_hat 0 o
  simpa only [sub_zero] using h

end MixedBiasInstantiation

end Papers.arxiv_2509_22452
