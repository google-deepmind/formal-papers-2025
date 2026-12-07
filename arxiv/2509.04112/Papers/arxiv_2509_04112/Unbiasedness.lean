module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2509_04112.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Independence.Conditional

/-!
# Unbiasedness of the SP-CCI and SP-CCI++ Debiased Miscoverage Estimators

This module proves the inverse-propensity-weighted expectation identities under conditional
independence and establishes that the SP-CCI and SP-CCI++ debiased miscoverage estimators are
unbiased estimators of the population counterfactual miscoverage probability $L_\eta$, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_04112.exists_measurable_propensityScore_comp`,
  `Papers.arxiv_2509_04112.measureReal_true_ge_of_ae_le_propensityScore`,
  `Papers.arxiv_2509_04112.measureReal_false_ge_of_propensityScore_ae_le`:
  Doob--Dynkin covariate factorization of `propensityScore` and arm-prevalence lower bounds from
  strict overlap.
- `Papers.arxiv_2509_04112.integral_indicator_true_div_propensityScore_mul`,
  `Papers.arxiv_2509_04112.integral_indicator_false_div_one_sub_propensityScore_mul`,
  `Papers.arxiv_2509_04112.integral_indicator_true_mul_treatedWeight_mul`,
  `Papers.arxiv_2509_04112.integral_indicator_false_mul_controlWeight_mul`:
  inverse-propensity-weighted population expectation identities under conditional independence
  given covariates.
- `Papers.arxiv_2509_04112.integral_controlWeight_mul_miscoverageLoss_eq`,
  `Papers.arxiv_2509_04112.integral_treatedWeight_mul_synth_miscoverageLoss_eq`,
  `Papers.arxiv_2509_04112.integral_treatedWeight_mul_miscoverageLoss_eq`:
  arm-conditional calibration expectation identities and almost-sure range bounds
  `weightedGroupDebiasedLoss_mem_Icc` and `ae_weightedGroupDebiasedLoss_mem_Icc`.
- `Papers.arxiv_2509_04112.integral_weightedGroupDebiasedLoss_eq`,
  `Papers.arxiv_2509_04112.integral_groupDebiasedLoss_eq`,
  `Papers.arxiv_2509_04112.integral_weightedDebiasedLossEst_eq`,
  `Papers.arxiv_2509_04112.integral_debiasedLossEst_eq`,
  `Papers.arxiv_2509_04112.integral_debiasedLossEst_eq_of_isUnconfounded`:
  unbiasedness $\mathbb{E}[\hat{\ell}_{i,\eta}(\lambda)] = L_\eta$,
  $\mathbb{E}[\hat{L}_\eta(\lambda)] = L_\eta$, and $\mathbb{E}[\hat{L}_\eta] = L_\eta$.

## Source correspondence

Compiled source `neurips_2026.tex` (`arXiv:2509.04112v3`):
- Section 4.2, Eqs. (13)–(17) (lines 271–306): importance weights $w_i$ and $\tilde{w}_j$,
  group estimator $\hat{\ell}_{i,\eta}$, empirical estimator $\hat{L}_\eta$, and almost-sure
  interval bound $[-1/e_{\min},\, 1/e_{\min} + 1/(1 - e_{\max})]$ of width $C$.
- Appendix D, Proposition D.1 and Eqs. (23)–(26) (lines 752–774): unbiasedness
  $\mathbb{E}[\hat{L}_\eta] = L_\eta$ via arm-conditional importance-weight expectation
  identities and bias cancellation.
- Appendix E, Eq. (29) (lines 801–818): weighted group and empirical estimators
  $\hat{\ell}_{i,\eta}(\lambda)$ and $\hat{L}_\eta(\lambda)$.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-! ### 1. Propensity score factorization, overlap positivity, and unconfoundedness reductions -/

section PropensityAndOverlap

variable {Ω α : Type*}

/-- Definitional expansion of `weightedGroupDebiasedLoss`. -/
lemma weightedGroupDebiasedLoss_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (lam η : ℝ) (i : Fin n₁) :
    weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η i =
      ((r : ℝ)⁻¹ * ∑ k : Fin r,
          lam * w₀ (groupMember hr i k) *
            miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) -
        w₁ i * (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
          miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) := rfl

/-- Definitional expansion of `weightedDebiasedLossEst`. -/
lemma weightedDebiasedLossEst_def {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ) (lam η : ℝ) :
    weightedDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η =
      (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁,
        weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ lam η i := rfl

/-- Doob--Dynkin factorization of `propensityScore` given `comap X`: there exists a measurable
covariate propensity function `e : α → ℝ` satisfying `propensityScore A (comap X) μ = e ∘ X`. -/
theorem exists_measurable_propensityScore_comp [MeasurableSpace Ω] [MeasurableSpace α]
    (X : Ω → α) (A : Ω → Bool) (μ : Measure Ω) :
    ∃ e : α → ℝ, Measurable e ∧
      propensityScore A (MeasurableSpace.comap X inferInstance) μ = e ∘ X :=
  (measurable_propensityScore A (MeasurableSpace.comap X inferInstance) μ).exists_eq_measurable_comp

/-- The population integral of `propensityScore A mG μ` equals `μ.real {ω | A ω = true}`. -/
theorem integral_propensityScore_eq_measureReal_true {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A) :
    ∫ ω, propensityScore A mG μ ω ∂μ = μ.real {ω | A ω = true} := by
  have hs₁ : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  rw [propensityScore_def, integral_condExp hmG]
  exact integral_indicator_one hs₁

/-- On a probability space, integrating `1 - propensityScore A mG μ` yields
`μ.real {ω | A ω = false}`. -/
theorem integral_one_sub_propensityScore_eq_measureReal_false {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A) :
    ∫ ω, (1 - propensityScore A mG μ ω) ∂μ = μ.real {ω | A ω = false} := by
  have hs₁ : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hcompl : {ω | A ω = false} = {ω | A ω = true}ᶜ := by
    ext ω; cases h : A ω <;> simp [h]
  have hint : Integrable (propensityScore A mG μ) μ := integrable_condExp
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_propensityScore_eq_measureReal_true hmG hA, hcompl,
    measureReal_compl hs₁, probReal_univ]

/-- Lower bound `eMin ≤ μ.real {ω | A ω = true}` on the treated-arm probability from almost-sure
lower overlap `eMin ≤ propensityScore A mG μ`. -/
theorem measureReal_true_ge_of_ae_le_propensityScore {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A)
    {eMin : ℝ} (hle : ∀ᵐ ω ∂μ, eMin ≤ propensityScore A mG μ ω) :
    eMin ≤ μ.real {ω | A ω = true} := by
  have hint : Integrable (propensityScore A mG μ) μ := integrable_condExp
  rw [← integral_propensityScore_eq_measureReal_true hmG hA]
  have hc : ∫ _ : Ω, eMin ∂μ = eMin := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← hc]
  exact integral_mono_ae (integrable_const eMin) hint hle

/-- Strict positivity of `μ.real {ω | A ω = true}` under strict lower overlap `0 < eMin`. -/
theorem measureReal_true_pos_of_ae_le_propensityScore {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A)
    {eMin : ℝ} (heMin : 0 < eMin) (hle : ∀ᵐ ω ∂μ, eMin ≤ propensityScore A mG μ ω) :
    0 < μ.real {ω | A ω = true} :=
  heMin.trans_le (measureReal_true_ge_of_ae_le_propensityScore hmG hA hle)

/-- Lower bound `1 - eMax ≤ μ.real {ω | A ω = false}` on the control-arm probability from
almost-sure upper overlap `propensityScore A mG μ ≤ eMax`. -/
theorem measureReal_false_ge_of_propensityScore_ae_le {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A)
    {eMax : ℝ} (hle : ∀ᵐ ω ∂μ, propensityScore A mG μ ω ≤ eMax) :
    1 - eMax ≤ μ.real {ω | A ω = false} := by
  have hint : Integrable (propensityScore A mG μ) μ := integrable_condExp
  rw [← integral_one_sub_propensityScore_eq_measureReal_false hmG hA]
  have hc : ∫ _ : Ω, (1 - eMax) ∂μ = 1 - eMax := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← hc]
  exact integral_mono_ae (integrable_const (1 - eMax)) ((integrable_const 1).sub hint)
    (hle.mono fun _ h ↦ sub_le_sub_left h 1)

/-- Strict positivity of `μ.real {ω | A ω = false}` under strict upper overlap `eMax < 1`. -/
theorem measureReal_false_pos_of_propensityScore_ae_le {mG mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ) {A : Ω → Bool} (hA : Measurable A)
    {eMax : ℝ} (heMax : eMax < 1) (hle : ∀ᵐ ω ∂μ, propensityScore A mG μ ω ≤ eMax) :
    0 < μ.real {ω | A ω = false} :=
  (sub_pos.mpr heMax).trans_le (measureReal_false_ge_of_propensityScore_ae_le hmG hA hle)

/-- Joint unconfoundedness `IsUnconfounded A Y₀ Y₁ mG hmG μ` implies conditional independence of
`A` and the treated potential outcome `Y₁` given `mG`. -/
theorem condIndep_comap_right_of_isUnconfounded {β₀ β₁ : Type*} [MeasurableSpace β₀]
    [MeasurableSpace β₁] {mG mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁} {hmG : mG ≤ mΩ}
    (hUnc : IsUnconfounded A Y₀ Y₁ mG hmG μ) :
    CondIndep mG (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap Y₁ inferInstance) hmG μ :=
  condIndep_of_condIndep_of_le_right (isUnconfounded_iff.mp hUnc)
    (measurable_snd.comp (comap_measurable (fun ω ↦ (Y₀ ω, Y₁ ω)))).comap_le

/-- Joint unconfoundedness `IsUnconfounded A Y₀ Y₁ mG hmG μ` implies conditional independence of
`A` and the control potential outcome `Y₀` given `mG`. -/
theorem condIndep_comap_left_of_isUnconfounded {β₀ β₁ : Type*} [MeasurableSpace β₀]
    [MeasurableSpace β₁] {mG mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Bool} {Y₀ : Ω → β₀} {Y₁ : Ω → β₁} {hmG : mG ≤ mΩ}
    (hUnc : IsUnconfounded A Y₀ Y₁ mG hmG μ) :
    CondIndep mG (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap Y₀ inferInstance) hmG μ :=
  condIndep_of_condIndep_of_le_right (isUnconfounded_iff.mp hUnc)
    (measurable_fst.comp (comap_measurable (fun ω ↦ (Y₀ ω, Y₁ ω)))).comap_le

/-- Under consistency (`realizedOutcome A Y`), conditioning on `{ω | A ω = true}` identifies the
joint law of `(X, realizedOutcome A Y, Yhat₁)` with that of `(X, Y true, Yhat₁)`. -/
theorem map_realizedOutcome_cond_true [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} {A : Ω → Bool} (hA : Measurable A)
    (Y : Bool → Ω → ℝ) (Yhat₁ : Ω → ℝ) :
    Measure.map (fun ω ↦ (X ω, realizedOutcome A Y ω, Yhat₁ ω))
        (ProbabilityTheory.cond μ {ω | A ω = true}) =
      Measure.map (fun ω ↦ (X ω, Y true ω, Yhat₁ ω))
        (ProbabilityTheory.cond μ {ω | A ω = true}) := by
  refine Measure.map_congr ?_
  filter_upwards [ae_cond_mem (hA (measurableSet_singleton true))] with ω hω
  rw [realizedOutcome_of_eq_true Y hω]

end PropensityAndOverlap

/-! ### 2. Inverse-propensity-weighted expectation identities under conditional independence -/

section IPWExpectationIdentities

private lemma integrable_comp_of_bdd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Z : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) {g : α → ℝ → ℝ}
    (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2)) {M : ℝ} (hM : ∀ x y, ‖g x y‖ ≤ M) :
    Integrable (fun ω ↦ g (X ω) (Z ω)) μ :=
  Integrable.of_bound (hg.comp (hX.prodMk hZ)).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ hM (X ω) (Z ω))

private theorem integral_indicator_arm_div_weight_mul {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {A : Ω → Bool} {Z : Ω → ℝ} {w : Ω → ℝ} {δ : ℝ} (b : Bool)
    (hX : Measurable X) (hA : Measurable A) (hZ : Measurable Z)
    (hw_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] w)
    (hδ_pos : 0 < δ) (hw_lb : ∀ᵐ ω ∂μ, δ ≤ w ω)
    (hw_eq : μ[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[μ] w)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2))
    (hg_int : Integrable (fun ω ↦ g (X ω) (Z ω)) μ) :
    ∫ ω, {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * g (X ω) (Z ω) ∂μ =
      ∫ ω, g (X ω) (Z ω) ∂μ := by
  have hmZX : MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance ≤ mΩ :=
    sup_le hZ.comap_le hX.comap_le
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  let f : Ω → ℝ := fun ω ↦ g (X ω) (Z ω)
  let h : Ω → ℝ := fun ω ↦ (w ω)⁻¹ * f ω
  have hindb_meas : Measurable indb := measurable_const.indicator (hA (measurableSet_singleton b))
  have hindb_int : Integrable indb μ :=
    (integrable_const 1).indicator (hA (measurableSet_singleton b))
  have hf_mZX :
      Measurable[MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance] f :=
    hg.comp (((comap_measurable X).mono le_sup_right le_rfl).prodMk
      ((comap_measurable Z).mono le_sup_left le_rfl))
  have hw_inv_mZX :
      Measurable[MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance]
        w⁻¹ :=
    (measurable_inv.comp hw_sm.measurable).mono le_sup_right le_rfl
  have hh_sm : StronglyMeasurable[
      MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance] h :=
    (hw_inv_mZX.mul hf_mZX).stronglyMeasurable
  have hw_inv_bd : ∀ᵐ ω ∂μ, ‖(w ω)⁻¹‖ ≤ δ⁻¹ := by
    filter_upwards [hw_lb] with ω hω
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (hδ_pos.trans_le hω)]
    exact inv_anti₀ hδ_pos hω
  have hh_int : Integrable h μ :=
    hg_int.bdd_mul ((hw_inv_mZX.mono hmZX le_rfl).aestronglyMeasurable) hw_inv_bd
  have hprod_int : Integrable (indb * h) μ :=
    hh_int.bdd_mul (c := 1) hindb_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
  have hcond : μ[indb * h |
      MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance] =ᵐ[μ] f := by
    refine (condExp_mul_of_stronglyMeasurable_right hh_sm hprod_int hindb_int).trans ?_
    filter_upwards [hw_eq, hw_lb] with ω hω_eq hω_lb
    change μ[indb |
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X inferInstance] ω *
      ((w ω)⁻¹ * f ω) = f ω
    rw [hω_eq, ← mul_assoc, mul_inv_cancel₀ (hδ_pos.trans_le hω_lb).ne', one_mul]
  have hrew : (fun ω ↦ indb ω / w ω * f ω) = indb * h := by
    ext ω; simp only [Pi.mul_apply, h]; ring
  change ∫ ω, indb ω / w ω * f ω ∂μ = ∫ ω, f ω ∂μ
  rw [hrew, ← integral_condExp hmZX, integral_congr_ae hcond]

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] [MeasurableSpace α]

/-- Under conditional independence of `A` and `Z` given `X` and strict lower overlap,
weighting `g (X ω) (Z ω)` on `{ω | A ω = true}` by `(propensityScore A (comap X) μ ω)⁻¹`
recovers the population integral `∫ ω, g (X ω) (Z ω) ∂μ`. -/
theorem integral_indicator_true_div_propensityScore_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → α} {A : Ω → Bool} {Z : Ω → ℝ} (hX : Measurable X) (hA : Measurable A)
    (hZ : Measurable Z)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Z inferInstance)
      hX.comap_le μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2))
    (hg_int : Integrable (fun ω ↦ g (X ω) (Z ω)) μ) :
    ∫ ω, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω /
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω * g (X ω) (Z ω) ∂μ =
      ∫ ω, g (X ω) (Z ω) ∂μ := by
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    hZ.comap_le hX.comap_le hA.comap_le hCI.symm ⟨{true}, measurableSet_singleton true, rfl⟩
  exact integral_indicator_arm_div_weight_mul true hX hA hZ
    (stronglyMeasurable_propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    heMin hoverlap hproj hg hg_int

/-- Under conditional independence of `A` and `Z` given `X` and strict upper overlap,
weighting `g (X ω) (Z ω)` on `{ω | A ω = false}` by `(1 - propensityScore A (comap X) μ ω)⁻¹`
recovers the population integral `∫ ω, g (X ω) (Z ω) ∂μ`. -/
theorem integral_indicator_false_div_one_sub_propensityScore_mul {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → α} {A : Ω → Bool} {Z : Ω → ℝ} (hX : Measurable X)
    (hA : Measurable A) (hZ : Measurable Z)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Z inferInstance)
      hX.comap_le μ)
    {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2))
    (hg_int : Integrable (fun ω ↦ g (X ω) (Z ω)) μ) :
    ∫ ω, {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω /
        (1 - propensityScore A (MeasurableSpace.comap X inferInstance) μ ω) *
          g (X ω) (Z ω) ∂μ =
      ∫ ω, g (X ω) (Z ω) ∂μ := by
  have hproj := (TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    hZ.comap_le hX.comap_le hA.comap_le hCI.symm
    ⟨{false}, measurableSet_singleton false, rfl⟩).trans
    (condExp_indicator_false_ae_eq_one_sub_propensityScore hX.comap_le hA)
  exact integral_indicator_arm_div_weight_mul false hX hA hZ
    (stronglyMeasurable_const.sub
      (stronglyMeasurable_propensityScore A (MeasurableSpace.comap X inferInstance) μ))
    (sub_pos.mpr heMax) (hoverlap.mono fun _ h ↦ sub_le_sub_left h 1) hproj hg hg_int

/-- Direct `propensityScore` form of the treated-arm importance-weighted expectation identity
for bounded measurable `g : α → ℝ → ℝ`. -/
theorem integral_indicator_true_mul_treatedWeight_propensityScore_mul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {A : Ω → Bool} {Y₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (p₁ : ℝ) {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2)) {M : ℝ}
    (hM : ∀ x y, ‖g x y‖ ≤ M) :
    ∫ ω, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        treatedWeight p₁ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
        g (X ω) (Y₁ ω) ∂μ =
      p₁ * ∫ ω, g (X ω) (Y₁ ω) ∂μ := by
  have hrew : (fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      treatedWeight p₁ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
      g (X ω) (Y₁ ω)) =
      fun ω ↦ p₁ * ({ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω /
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω * g (X ω) (Y₁ ω)) := by
    ext ω; rw [treatedWeight_def]; ring
  rw [hrew, integral_const_mul,
    integral_indicator_true_div_propensityScore_mul hX hA hY₁ hCI heMin hoverlap hg
      (integrable_comp_of_bdd hX hY₁ hg hM)]

/-- Direct `propensityScore` form of the control-arm importance-weighted expectation identity
for bounded measurable `g : α → ℝ → ℝ`. -/
theorem integral_indicator_false_mul_controlWeight_propensityScore_mul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {A : Ω → Bool} {Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hYhat₁ : Measurable Yhat₁)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    (p₀ : ℝ) {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2)) {M : ℝ}
    (hM : ∀ x y, ‖g x y‖ ≤ M) :
    ∫ ω, {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        controlWeight p₀ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
        g (X ω) (Yhat₁ ω) ∂μ =
      p₀ * ∫ ω, g (X ω) (Yhat₁ ω) ∂μ := by
  have hrew : (fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
      controlWeight p₀ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
      g (X ω) (Yhat₁ ω)) =
      fun ω ↦ p₀ * ({ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω /
        (1 - propensityScore A (MeasurableSpace.comap X inferInstance) μ ω) *
          g (X ω) (Yhat₁ ω)) := by
    ext ω; rw [controlWeight_def]; ring
  rw [hrew, integral_const_mul,
    integral_indicator_false_div_one_sub_propensityScore_mul hX hA hYhat₁ hCI heMax hoverlap hg
      (integrable_comp_of_bdd hX hYhat₁ hg hM)]

/-- Treated-arm importance-weighted expectation identity for any covariate propensity function
`e : α → ℝ` with `e ∘ X =ᵐ[μ] propensityScore A (comap X) μ`. -/
theorem integral_indicator_true_mul_treatedWeight_mul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {A : Ω → Bool} {Y₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (p₁ : ℝ) {e : α → ℝ}
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2)) {M : ℝ}
    (hM : ∀ x y, ‖g x y‖ ≤ M) :
    ∫ ω, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        treatedWeight p₁ e (X ω) * g (X ω) (Y₁ ω) ∂μ =
      p₁ * ∫ ω, g (X ω) (Y₁ ω) ∂μ := by
  have hcongr : (fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      treatedWeight p₁ e (X ω) * g (X ω) (Y₁ ω)) =ᵐ[μ]
      fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        treatedWeight p₁ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
        g (X ω) (Y₁ ω) := by
    filter_upwards [he_eq] with ω hω
    simp only [treatedWeight_def, hω]
  rw [integral_congr_ae hcongr]
  exact integral_indicator_true_mul_treatedWeight_propensityScore_mul hX hA hY₁ hCI p₁ heMin
    hoverlap hg hM

/-- Control-arm importance-weighted expectation identity for any covariate propensity function
`e : α → ℝ` with `e ∘ X =ᵐ[μ] propensityScore A (comap X) μ`. -/
theorem integral_indicator_false_mul_controlWeight_mul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {A : Ω → Bool} {Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hYhat₁ : Measurable Yhat₁)
    (hCI : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    (p₀ : ℝ) {e : α → ℝ}
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {g : α → ℝ → ℝ} (hg : Measurable (fun p : α × ℝ ↦ g p.1 p.2)) {M : ℝ}
    (hM : ∀ x y, ‖g x y‖ ≤ M) :
    ∫ ω, {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        controlWeight p₀ e (X ω) * g (X ω) (Yhat₁ ω) ∂μ =
      p₀ * ∫ ω, g (X ω) (Yhat₁ ω) ∂μ := by
  have hcongr : (fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
      controlWeight p₀ e (X ω) * g (X ω) (Yhat₁ ω)) =ᵐ[μ]
      fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        controlWeight p₀ (propensityScore A (MeasurableSpace.comap X inferInstance) μ) ω *
        g (X ω) (Yhat₁ ω) := by
    filter_upwards [he_eq] with ω hω
    simp only [controlWeight_def, hω]
  rw [integral_congr_ae hcongr]
  exact integral_indicator_false_mul_controlWeight_propensityScore_mul hX hA hYhat₁ hCI p₀ heMax
    hoverlap hg hM

end IPWExpectationIdentities

/-! ### 3. Pointwise and almost-sure support bounds and arm-conditional expectations -/

section SupportBounds

variable {α : Type*}

/-- Pointwise interval bound `weightedGroupDebiasedLoss ... lam η i ∈
[-1 / eMin, 1 / eMin + 1 / (1 - eMax)]` for `lam ∈ [0, 1]` under strict overlap. -/
theorem weightedGroupDebiasedLoss_mem_Icc {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (hr_pos : 0 < r) (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α)
    (Yhat₀ : Fin n₀ → ℝ) (qLo qHi e : α → ℝ) {p₁ p₀ eMin eMax lam : ℝ}
    (hp₁_nonneg : 0 ≤ p₁) (hp₁_le : p₁ ≤ 1) (hp₀_nonneg : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1)
    (heMin : 0 < eMin) (heMax : eMax < 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (η : ℝ)
    (i : Fin n₁) (he₁ : eMin ≤ e (X₁ i))
    (he₀ : ∀ k : Fin r, e (X₀ (groupMember hr i k)) ≤ eMax) :
    weightedGroupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i'))
        (fun j' ↦ controlWeight p₀ e (X₀ j')) lam η i ∈
      Set.Icc (-(1 / eMin)) (1 / eMin + 1 / (1 - eMax)) := by
  rcases hlam with ⟨hlam₀, hlam₁⟩
  have h1eMax : 0 < 1 - eMax := sub_pos.mpr heMax
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hw₁_nonneg : 0 ≤ treatedWeight p₁ e (X₁ i) :=
    div_nonneg hp₁_nonneg (heMin.trans_le he₁).le
  have hw₁_le : treatedWeight p₁ e (X₁ i) ≤ 1 / eMin := by
    rw [treatedWeight_def]
    exact (div_le_div_of_nonneg_left hp₁_nonneg heMin he₁).trans
      (div_le_div_of_nonneg_right hp₁_le heMin.le)
  have hterm₀_nonneg : 0 ≤ (r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * controlWeight p₀ e (X₀ (groupMember hr i k)) *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k)) := by
    refine mul_nonneg (inv_nonneg.mpr hr_real.le) (Finset.sum_nonneg fun k _ ↦ ?_)
    have h1ek : 0 < 1 - e (X₀ (groupMember hr i k)) := h1eMax.trans_le (sub_le_sub_left (he₀ k) 1)
    exact mul_nonneg (mul_nonneg hlam₀ (div_nonneg hp₀_nonneg h1ek.le))
      (miscoverageLoss_nonneg _ _ _ _ _)
  have hterm₀_le : (r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * controlWeight p₀ e (X₀ (groupMember hr i k)) *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k)) ≤
      1 / (1 - eMax) := by
    have hsum_le : (∑ k : Fin r,
        lam * controlWeight p₀ e (X₀ (groupMember hr i k)) *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) ≤
        ∑ _ : Fin r, (1 / (1 - eMax)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1ek : 1 - eMax ≤ 1 - e (X₀ (groupMember hr i k)) := sub_le_sub_left (he₀ k) 1
      have hwk : controlWeight p₀ e (X₀ (groupMember hr i k)) ≤ 1 / (1 - eMax) := by
        rw [controlWeight_def]
        exact (div_le_div_of_nonneg_left hp₀_nonneg h1eMax h1ek).trans
          (div_le_div_of_nonneg_right hp₀_le h1eMax.le)
      have hwk_nn : 0 ≤ controlWeight p₀ e (X₀ (groupMember hr i k)) :=
        div_nonneg hp₀_nonneg (h1eMax.trans_le h1ek).le
      calc lam * controlWeight p₀ e (X₀ (groupMember hr i k)) *
            miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))
          ≤ 1 * (1 / (1 - eMax)) * 1 := by
            refine mul_le_mul (mul_le_mul hlam₁ hwk hwk_nn zero_le_one)
              (miscoverageLoss_le_one _ _ _ _ _) (miscoverageLoss_nonneg _ _ _ _ _)
              (by positivity)
        _ = 1 / (1 - eMax) := by ring
    calc (r : ℝ)⁻¹ * ∑ k : Fin r,
          lam * controlWeight p₀ e (X₀ (groupMember hr i k)) *
            miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))
        ≤ (r : ℝ)⁻¹ * ∑ _ : Fin r, (1 / (1 - eMax)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hr_real.le)
      _ = 1 / (1 - eMax) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hr_real.ne']
  have hdiff_lo : -1 ≤ lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
      miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) := by
    have hnn : 0 ≤ lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) :=
      mul_nonneg hlam₀ (miscoverageLoss_nonneg _ _ _ _ _)
    linarith [miscoverageLoss_le_one qLo qHi η (X₁ i) (Y₁ i)]
  have hdiff_hi : lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
      miscoverageLoss qLo qHi η (X₁ i) (Y₁ i) ≤ 1 := by
    have hle1 : lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) ≤ 1 := by
      calc lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i)
          ≤ 1 * 1 := mul_le_mul hlam₁ (miscoverageLoss_le_one _ _ _ _ _)
            (miscoverageLoss_nonneg _ _ _ _ _) zero_le_one
        _ = 1 := mul_one 1
    linarith [miscoverageLoss_nonneg qLo qHi η (X₁ i) (Y₁ i)]
  have hcorr_le : treatedWeight p₁ e (X₁ i) *
      (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
        miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) ≤ 1 / eMin := by
    calc treatedWeight p₁ e (X₁ i) *
          (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
            miscoverageLoss qLo qHi η (X₁ i) (Y₁ i))
        ≤ treatedWeight p₁ e (X₁ i) * 1 := mul_le_mul_of_nonneg_left hdiff_hi hw₁_nonneg
      _ ≤ 1 / eMin := by linarith
  have hcorr_ge : -(1 / eMin) ≤ treatedWeight p₁ e (X₁ i) *
      (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
        miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) := by
    calc -(1 / eMin) = (1 / eMin) * (-1) := by ring
      _ ≤ treatedWeight p₁ e (X₁ i) * (-1) :=
          mul_le_mul_of_nonpos_right hw₁_le (by norm_num)
      _ ≤ treatedWeight p₁ e (X₁ i) *
            (lam * miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
              miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) :=
          mul_le_mul_of_nonneg_left hdiff_lo hw₁_nonneg
  rw [weightedGroupDebiasedLoss_def, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Pointwise interval bound `groupDebiasedLoss ... η i ∈
[-1 / eMin, 1 / eMin + 1 / (1 - eMax)]` under strict overlap, matching width
`hoeffdingRangeConst eMin eMax`. -/
theorem groupDebiasedLoss_mem_Icc {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (hr_pos : 0 < r) (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α)
    (Yhat₀ : Fin n₀ → ℝ) (qLo qHi e : α → ℝ) {p₁ p₀ eMin eMax : ℝ}
    (hp₁_nonneg : 0 ≤ p₁) (hp₁_le : p₁ ≤ 1) (hp₀_nonneg : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1)
    (heMin : 0 < eMin) (heMax : eMax < 1) (η : ℝ) (i : Fin n₁)
    (he₁ : eMin ≤ e (X₁ i)) (he₀ : ∀ k : Fin r, e (X₀ (groupMember hr i k)) ≤ eMax) :
    groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i'))
        (fun j' ↦ controlWeight p₀ e (X₀ j')) η i ∈
      Set.Icc (-(1 / eMin)) (1 / eMin + 1 / (1 - eMax)) := by
  rw [← weightedGroupDebiasedLoss_one]
  exact weightedGroupDebiasedLoss_mem_Icc hr hr_pos X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi e
    hp₁_nonneg hp₁_le hp₀_nonneg hp₀_le heMin heMax ⟨zero_le_one, le_rfl⟩ η i he₁ he₀

/-- The width of the support interval `[-(1 / eMin), 1 / eMin + 1 / (1 - eMax)]` equals
`hoeffdingRangeConst eMin eMax`. -/
theorem support_width_eq_hoeffdingRangeConst (eMin eMax : ℝ) :
    (1 / eMin + 1 / (1 - eMax)) - (-(1 / eMin)) = hoeffdingRangeConst eMin eMax := by
  rw [hoeffdingRangeConst_def]
  ring

end SupportBounds

section CalibrationArmIdentities

private lemma cond_eq_smul_restrict {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Set Ω) :
    ProbabilityTheory.cond μ s = (μ s)⁻¹ • μ.restrict s := rfl

private lemma integral_cond_eq_inv_measureReal_mul_indicator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(ProbabilityTheory.cond μ s) =
      (μ.real s)⁻¹ * ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂μ := by
  rw [cond_eq_smul_restrict, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, ← integral_indicator hs]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ s <;> simp [hω]

private lemma norm_miscoverageLoss_le_one {α : Type*} (qLo qHi : α → ℝ) (η : ℝ) (x : α) (y : ℝ) :
    ‖miscoverageLoss qLo qHi η x y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (miscoverageLoss_nonneg qLo qHi η x y)]
  exact miscoverageLoss_le_one qLo qHi η x y

private lemma integrable_cond_controlWeight_mul {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω}
    {X : Ω → α} {A : Ω → Bool} {Yhat₁ : Ω → ℝ} (hX : Measurable X) (hYhat₁ : Measurable Yhat₁)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    (p₀ η : ℝ) :
    Integrable (fun ω ↦ controlWeight p₀ e (X ω) *
      miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω))
      (ProbabilityTheory.cond μ {ω | A ω = false}) := by
  have hm₀ : Measurable fun ω ↦
      controlWeight p₀ e (X ω) * miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) :=
    (measurable_const.div (measurable_const.sub (he.comp hX))).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp (hX.prodMk hYhat₁))
  have hae_μ : ∀ᵐ ω ∂μ, 1 - eMax ≤ 1 - e (X ω) := by
    filter_upwards [he_eq, hoverlap] with ω hω_eq hω_le
    linarith
  have hae_cond : ∀ᵐ ω ∂(ProbabilityTheory.cond μ {ω | A ω = false}),
      1 - eMax ≤ 1 - e (X ω) := cond_absolutelyContinuous hae_μ
  have hpos : 0 < 1 - eMax := sub_pos.mpr heMax
  refine Integrable.of_bound hm₀.aestronglyMeasurable (|p₀| / (1 - eMax)) ?_
  filter_upwards [hae_cond] with ω hω
  rw [controlWeight_def, norm_mul, norm_div, Real.norm_eq_abs p₀, Real.norm_eq_abs (1 - e (X ω)),
    abs_of_pos (hpos.trans_le hω)]
  have h1 : |p₀| / (1 - e (X ω)) ≤ |p₀| / (1 - eMax) :=
    div_le_div_of_nonneg_left (abs_nonneg p₀) hpos hω
  have h2 := norm_miscoverageLoss_le_one qLo qHi η (X ω) (Yhat₁ ω)
  calc |p₀| / (1 - e (X ω)) * ‖miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω)‖
      ≤ (|p₀| / (1 - eMax)) * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg (abs_nonneg p₀) hpos.le)
    _ = |p₀| / (1 - eMax) := mul_one _

private lemma integrable_cond_treatedWeight_mul {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω}
    {X : Ω → α} {A : Ω → Bool} {Z : Ω → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    (p₁ η : ℝ) :
    Integrable (fun ω ↦ treatedWeight p₁ e (X ω) *
      miscoverageLoss qLo qHi η (X ω) (Z ω))
      (ProbabilityTheory.cond μ {ω | A ω = true}) := by
  have hm₁ : Measurable fun ω ↦
      treatedWeight p₁ e (X ω) * miscoverageLoss qLo qHi η (X ω) (Z ω) :=
    (measurable_const.div (he.comp hX)).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp (hX.prodMk hZ))
  have hae_μ : ∀ᵐ ω ∂μ, eMin ≤ e (X ω) := by
    filter_upwards [he_eq, hoverlap] with ω hω_eq hω_le
    linarith
  have hae_cond : ∀ᵐ ω ∂(ProbabilityTheory.cond μ {ω | A ω = true}),
      eMin ≤ e (X ω) := cond_absolutelyContinuous hae_μ
  refine Integrable.of_bound hm₁.aestronglyMeasurable (|p₁| / eMin) ?_
  filter_upwards [hae_cond] with ω hω
  rw [treatedWeight_def, norm_mul, norm_div, Real.norm_eq_abs p₁, Real.norm_eq_abs (e (X ω)),
    abs_of_pos (heMin.trans_le hω)]
  have h1 : |p₁| / e (X ω) ≤ |p₁| / eMin :=
    div_le_div_of_nonneg_left (abs_nonneg p₁) heMin hω
  have h2 := norm_miscoverageLoss_le_one qLo qHi η (X ω) (Z ω)
  calc |p₁| / e (X ω) * ‖miscoverageLoss qLo qHi η (X ω) (Z ω)‖
      ≤ (|p₁| / eMin) * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg (abs_nonneg p₁) heMin.le)
    _ = |p₁| / eMin := mul_one _

/-- Almost-sure interval membership of `weightedGroupDebiasedLoss` under `P` derived directly
from population almost-sure overlap `eMin ≤ propensityScore ≤ eMax` and the arm-conditional
calibration laws. -/
theorem ae_weightedGroupDebiasedLoss_mem_Icc {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    {e : α → ℝ} (qLo qHi : α → ℝ) (he : Measurable e)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (i : Fin n₁) :
    ∀ᵐ ω' ∂P,
      weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i ∈
        Set.Icc (-(1 / eMin)) (1 / eMin + 1 / (1 - eMax)) := by
  have hr_pos : 0 < r := hr ▸ groupSize_pos hn₁ hle
  have hae₁_μ : ∀ᵐ ω ∂μ, eMin ≤ e (X ω) := by
    filter_upwards [he_eq, hoverlap] with ω hω_eq hω_ov; linarith [hω_ov.1]
  have hae₀_μ : ∀ᵐ ω ∂μ, e (X ω) ≤ eMax := by
    filter_upwards [he_eq, hoverlap] with ω hω_eq hω_ov; linarith [hω_ov.2]
  have hae₁_P : ∀ᵐ ω' ∂P, eMin ≤ e (X₁ i ω') := by
    have hmS : MeasurableSet {p : α × ℝ × ℝ | eMin ≤ e p.1} :=
      measurableSet_le measurable_const (he.comp measurable_fst)
    rw [← ae_map_iff (hX₁ i |>.prodMk (hY₁s i |>.prodMk (hYhat₁s i))).aemeasurable hmS,
      hlaw₁ i, ae_map_iff (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable hmS]
    exact cond_absolutelyContinuous hae₁_μ
  have hae₀_P : ∀ k : Fin r, ∀ᵐ ω' ∂P, e (X₀ (groupMember hr i k) ω') ≤ eMax := fun k ↦ by
    let j := groupMember hr i k
    have hmS : MeasurableSet {p : α × ℝ | e p.1 ≤ eMax} :=
      measurableSet_le (he.comp measurable_fst) measurable_const
    rw [← ae_map_iff (hX₀ j |>.prodMk (hYhat₀s j)).aemeasurable hmS,
      hlaw₀ j, ae_map_iff (hX.prodMk hYhat₁).aemeasurable hmS]
    exact cond_absolutelyContinuous hae₀_μ
  filter_upwards [hae₁_P, eventually_all.mpr hae₀_P] with ω' h₁ h₀
  exact weightedGroupDebiasedLoss_mem_Icc hr hr_pos
    (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
    (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi e
    measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    heMin heMax hlam η i h₁ h₀

/-- Almost-sure interval membership of `groupDebiasedLoss` under `P`. -/
theorem ae_groupDebiasedLoss_mem_Icc {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    {e : α → ℝ} (qLo qHi : α → ℝ) (he : Measurable e)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (η : ℝ) (i : Fin n₁) :
    ∀ᵐ ω' ∂P,
      groupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) η i ∈
        Set.Icc (-(1 / eMin)) (1 / eMin + 1 / (1 - eMax)) := by
  filter_upwards [ae_weightedGroupDebiasedLoss_mem_Icc hn₁ hle hr hX hY₁ hYhat₁ qLo qHi he
    he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ ⟨zero_le_one, le_rfl⟩
    η i] with ω' hω'
  rwa [← weightedGroupDebiasedLoss_one]

variable {Ω Ω' α : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace Ω'] [MeasurableSpace α]

/-- Expectation of a control-weighted synthetic calibration sample drawn from the control
conditional law equals the marginal synthetic miscoverage expectation. -/
theorem integral_controlWeight_mul_miscoverageLoss_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hYhat₁ : Measurable Yhat₁)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₀_j : Ω' → α} {Yhat₀_j : Ω' → ℝ} (hX₀ : Measurable X₀_j) (hYhat₀ : Measurable Yhat₀_j)
    (hlaw₀ : Measure.map (fun ω' ↦ (X₀_j ω', Yhat₀_j ω')) P =
      Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false}))
    (η : ℝ) :
    ∫ ω', controlWeight (μ.real {ω | A ω = false}) e (X₀_j ω') *
        miscoverageLoss qLo qHi η (X₀_j ω') (Yhat₀_j ω') ∂P =
      ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ := by
  let p₀ := μ.real {ω | A ω = false}
  have hp₀_pos : 0 < p₀ :=
    measureReal_false_pos_of_propensityScore_ae_le hX.comap_le hA heMax hoverlap
  let F : α × ℝ → ℝ := fun p ↦ controlWeight p₀ e p.1 * miscoverageLoss qLo qHi η p.1 p.2
  have hF_meas : Measurable F :=
    (measurable_const.div (measurable_const.sub (he.comp measurable_fst))).mul
      (measurable_miscoverageLoss hqLo hqHi η)
  change ∫ ω', F (X₀_j ω', Yhat₀_j ω') ∂P = ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ
  rw [← integral_map (hX₀.prodMk hYhat₀).aemeasurable hF_meas.aestronglyMeasurable, hlaw₀,
    integral_map (hX.prodMk hYhat₁).aemeasurable hF_meas.aestronglyMeasurable,
    integral_cond_eq_inv_measureReal_mul_indicator (s := {ω | A ω = false})
      (hA (measurableSet_singleton false))]
  have hmul : (fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
      F (X ω, Yhat₁ ω)) = fun ω ↦ {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω *
        controlWeight p₀ e (X ω) * miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) := by
    ext ω; dsimp only [F]; ring
  rw [hmul, integral_indicator_false_mul_controlWeight_mul (g := miscoverageLoss qLo qHi η)
    hX hA hYhat₁ hCI_Yhat₁ p₀ he_eq heMax hoverlap (measurable_miscoverageLoss hqLo hqHi η)
    (norm_miscoverageLoss_le_one qLo qHi η), inv_mul_cancel_left₀ hp₀_pos.ne']

/-- Expectation of a treated-weighted synthetic prediction loss on a sample drawn from the treated
conditional law equals the marginal synthetic miscoverage expectation. -/
theorem integral_treatedWeight_mul_synth_miscoverageLoss_eq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {X₁_i : Ω' → α} {Y₁_i Yhat₁_i : Ω' → ℝ} (hX₁ : Measurable X₁_i)
    (hY₁_i : Measurable Y₁_i) (hYhat₁_i : Measurable Yhat₁_i)
    (hlaw₁ : Measure.map (fun ω' ↦ (X₁_i ω', Y₁_i ω', Yhat₁_i ω')) P =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
    (η : ℝ) :
    ∫ ω', treatedWeight (μ.real {ω | A ω = true}) e (X₁_i ω') *
        miscoverageLoss qLo qHi η (X₁_i ω') (Yhat₁_i ω') ∂P =
      ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ := by
  let p₁ := μ.real {ω | A ω = true}
  have hp₁_pos : 0 < p₁ :=
    measureReal_true_pos_of_ae_le_propensityScore hX.comap_le hA heMin hoverlap
  let F : α × ℝ × ℝ → ℝ := fun p ↦ treatedWeight p₁ e p.1 * miscoverageLoss qLo qHi η p.1 p.2.2
  have hF_meas : Measurable F :=
    (measurable_const.div (he.comp measurable_fst)).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  change ∫ ω', F (X₁_i ω', Y₁_i ω', Yhat₁_i ω') ∂P =
    ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ
  rw [← integral_map (hX₁.prodMk (hY₁_i.prodMk hYhat₁_i)).aemeasurable hF_meas.aestronglyMeasurable,
    hlaw₁, integral_map (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable hF_meas.aestronglyMeasurable,
    integral_cond_eq_inv_measureReal_mul_indicator (s := {ω | A ω = true})
      (hA (measurableSet_singleton true))]
  have hmul : (fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      F (X ω, Y₁ ω, Yhat₁ ω)) = fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        treatedWeight p₁ e (X ω) * miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) := by
    ext ω; dsimp only [F]; ring
  rw [hmul, integral_indicator_true_mul_treatedWeight_mul (g := miscoverageLoss qLo qHi η)
    hX hA hYhat₁ hCI_Yhat₁ p₁ he_eq heMin hoverlap (measurable_miscoverageLoss hqLo hqHi η)
    (norm_miscoverageLoss_le_one qLo qHi η), inv_mul_cancel_left₀ hp₁_pos.ne']

/-- Expectation of a treated-weighted true outcome loss on a sample drawn from the treated
conditional law equals `expectedMiscoverageLoss μ X Y₁ qLo qHi η`. -/
theorem integral_treatedWeight_mul_miscoverageLoss_eq {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {X₁_i : Ω' → α} {Y₁_i Yhat₁_i : Ω' → ℝ} (hX₁ : Measurable X₁_i)
    (hY₁_i : Measurable Y₁_i) (hYhat₁_i : Measurable Yhat₁_i)
    (hlaw₁ : Measure.map (fun ω' ↦ (X₁_i ω', Y₁_i ω', Yhat₁_i ω')) P =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
    (η : ℝ) :
    ∫ ω', treatedWeight (μ.real {ω | A ω = true}) e (X₁_i ω') *
        miscoverageLoss qLo qHi η (X₁_i ω') (Y₁_i ω') ∂P =
      expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
  let p₁ := μ.real {ω | A ω = true}
  have hp₁_pos : 0 < p₁ :=
    measureReal_true_pos_of_ae_le_propensityScore hX.comap_le hA heMin hoverlap
  let F : α × ℝ × ℝ → ℝ := fun p ↦ treatedWeight p₁ e p.1 * miscoverageLoss qLo qHi η p.1 p.2.1
  have hF_meas : Measurable F :=
    (measurable_const.div (he.comp measurable_fst)).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  rw [expectedMiscoverageLoss_def]
  change ∫ ω', F (X₁_i ω', Y₁_i ω', Yhat₁_i ω') ∂P =
    ∫ ω, miscoverageLoss qLo qHi η (X ω) (Y₁ ω) ∂μ
  rw [← integral_map (hX₁.prodMk (hY₁_i.prodMk hYhat₁_i)).aemeasurable hF_meas.aestronglyMeasurable,
    hlaw₁, integral_map (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable hF_meas.aestronglyMeasurable,
    integral_cond_eq_inv_measureReal_mul_indicator (s := {ω | A ω = true})
      (hA (measurableSet_singleton true))]
  have hmul : (fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
      F (X ω, Y₁ ω, Yhat₁ ω)) = fun ω ↦ {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω *
        treatedWeight p₁ e (X ω) * miscoverageLoss qLo qHi η (X ω) (Y₁ ω) := by
    ext ω; dsimp only [F]; ring
  rw [hmul, integral_indicator_true_mul_treatedWeight_mul (g := miscoverageLoss qLo qHi η)
    hX hA hY₁ hCI_Y₁ p₁ he_eq heMin hoverlap (measurable_miscoverageLoss hqLo hqHi η)
    (norm_miscoverageLoss_le_one qLo qHi η), inv_mul_cancel_left₀ hp₁_pos.ne']

end CalibrationArmIdentities

/-! ### 4. Unbiasedness of group and empirical debiased miscoverage estimators -/

section UnbiasednessTheorems

private lemma integrable_sum_finset {Ω' ι : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    (s : Finset ι) {f : ι → Ω' → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω' ↦ ∑ i ∈ s, f i ω') P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω' ↦ ∑ i ∈ s, f i ω') P :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert ha, Pi.add_def] using h1.add h2

private lemma integral_sum_finset {Ω' ι : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    (s : Finset ι) {f : ι → Ω' → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω', (∑ i ∈ s, f i ω') ∂P = ∑ i ∈ s, ∫ ω', f i ω' ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω' ↦ ∑ i ∈ s, f i ω') P :=
        integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_calibration_control_term {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω}
    {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hYhat₁ : Measurable Yhat₁)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMax : ℝ} (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₀_j : Ω' → α} {Yhat₀_j : Ω' → ℝ} (hX₀ : Measurable X₀_j) (hYhat₀ : Measurable Yhat₀_j)
    (hlaw₀ : Measure.map (fun ω' ↦ (X₀_j ω', Yhat₀_j ω')) P =
      Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false}))
    (lam η : ℝ) :
    Integrable (fun ω' ↦ lam *
      controlWeight (μ.real {ω | A ω = false}) e (X₀_j ω') *
      miscoverageLoss qLo qHi η (X₀_j ω') (Yhat₀_j ω')) P := by
  let p₀ := μ.real {ω | A ω = false}
  let F : α × ℝ → ℝ := fun p ↦ controlWeight p₀ e p.1 * miscoverageLoss qLo qHi η p.1 p.2
  have hF_meas : Measurable F :=
    (measurable_const.div (measurable_const.sub (he.comp measurable_fst))).mul
      (measurable_miscoverageLoss hqLo hqHi η)
  have hF_int_cond : Integrable F
      (Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false})) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hX.prodMk hYhat₁).aemeasurable).mpr
      (integrable_cond_controlWeight_mul hX hYhat₁ he hqLo hqHi he_eq heMax hoverlap p₀ η)
  rw [← hlaw₀] at hF_int_cond
  have hbase : Integrable (fun ω' ↦ F (X₀_j ω', Yhat₀_j ω')) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hX₀.prodMk hYhat₀).aemeasurable).mp hF_int_cond
  have hrew : (fun ω' ↦ lam * controlWeight p₀ e (X₀_j ω') *
      miscoverageLoss qLo qHi η (X₀_j ω') (Yhat₀_j ω')) =
      fun ω' ↦ lam * F (X₀_j ω', Yhat₀_j ω') := by
    ext ω'; dsimp only [F]; ring
  rw [hrew]
  exact hbase.const_mul lam

private lemma integrable_calibration_treated_synth_term {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω}
    {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {X₁_i : Ω' → α} {Y₁_i Yhat₁_i : Ω' → ℝ} (hX₁ : Measurable X₁_i)
    (hY₁_i : Measurable Y₁_i) (hYhat₁_i : Measurable Yhat₁_i)
    (hlaw₁ : Measure.map (fun ω' ↦ (X₁_i ω', Y₁_i ω', Yhat₁_i ω')) P =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
    (lam η : ℝ) :
    Integrable (fun ω' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁_i ω') *
      (lam * miscoverageLoss qLo qHi η (X₁_i ω') (Yhat₁_i ω'))) P := by
  let p₁ := μ.real {ω | A ω = true}
  let F : α × ℝ × ℝ → ℝ := fun p ↦ treatedWeight p₁ e p.1 * miscoverageLoss qLo qHi η p.1 p.2.2
  have hF_meas : Measurable F :=
    (measurable_const.div (he.comp measurable_fst)).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hF_int_cond : Integrable F
      (Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true})) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable).mpr
      (integrable_cond_treatedWeight_mul hX hYhat₁ he hqLo hqHi he_eq heMin hoverlap p₁ η)
  rw [← hlaw₁] at hF_int_cond
  have hbase : Integrable (fun ω' ↦ F (X₁_i ω', Y₁_i ω', Yhat₁_i ω')) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hX₁.prodMk (hY₁_i.prodMk hYhat₁_i)).aemeasurable).mp hF_int_cond
  have hrew : (fun ω' ↦ treatedWeight p₁ e (X₁_i ω') *
      (lam * miscoverageLoss qLo qHi η (X₁_i ω') (Yhat₁_i ω'))) =
      fun ω' ↦ lam * F (X₁_i ω', Y₁_i ω', Yhat₁_i ω') := by
    ext ω'; dsimp only [F]; ring
  rw [hrew]
  exact hbase.const_mul lam

private lemma integrable_calibration_treated_true_term {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω}
    {P : Measure Ω'} {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin : ℝ} (heMin : 0 < eMin)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω)
    {X₁_i : Ω' → α} {Y₁_i Yhat₁_i : Ω' → ℝ} (hX₁ : Measurable X₁_i)
    (hY₁_i : Measurable Y₁_i) (hYhat₁_i : Measurable Yhat₁_i)
    (hlaw₁ : Measure.map (fun ω' ↦ (X₁_i ω', Y₁_i ω', Yhat₁_i ω')) P =
      Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
    (η : ℝ) :
    Integrable (fun ω' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁_i ω') *
      miscoverageLoss qLo qHi η (X₁_i ω') (Y₁_i ω')) P := by
  let p₁ := μ.real {ω | A ω = true}
  let F : α × ℝ × ℝ → ℝ := fun p ↦ treatedWeight p₁ e p.1 * miscoverageLoss qLo qHi η p.1 p.2.1
  have hF_meas : Measurable F :=
    (measurable_const.div (he.comp measurable_fst)).mul
      ((measurable_miscoverageLoss hqLo hqHi η).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hF_int_cond : Integrable F
      (Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true})) :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hX.prodMk (hY₁.prodMk hYhat₁)).aemeasurable).mpr
      (integrable_cond_treatedWeight_mul hX hY₁ he hqLo hqHi he_eq heMin hoverlap p₁ η)
  rw [← hlaw₁] at hF_int_cond
  exact (integrable_map_measure hF_meas.aestronglyMeasurable
    (hX₁.prodMk (hY₁_i.prodMk hYhat₁_i)).aemeasurable).mp hF_int_cond

/-- Bochner integrability of each per-group weighted debiased loss `weightedGroupDebiasedLoss`
under `P`. -/
theorem integrable_weightedGroupDebiasedLoss {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω}
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (lam η : ℝ) (i : Fin n₁) :
    Integrable (fun ω' ↦
      weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i) P := by
  have hov₁ := hoverlap.mono fun _ h ↦ h.1
  have hov₀ := hoverlap.mono fun _ h ↦ h.2
  have hsum_int : Integrable (fun ω' ↦ (r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
          (Yhat₀s (groupMember hr i k) ω')) P :=
    (integrable_sum_finset Finset.univ fun k _ ↦
      integrable_calibration_control_term hX hYhat₁ he hqLo hqHi he_eq heMax hov₀
        (hX₀ (groupMember hr i k)) (hYhat₀s (groupMember hr i k))
        (hlaw₀ (groupMember hr i k)) lam η).const_mul (r : ℝ)⁻¹
  have hts_int := integrable_calibration_treated_synth_term hX hY₁ hYhat₁ he hqLo hqHi he_eq
    heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) lam η
  have htt_int := integrable_calibration_treated_true_term hX hY₁ hYhat₁ he hqLo hqHi he_eq
    heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) η
  have hdiff_int : Integrable (fun ω' ↦
      treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) -
      treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        miscoverageLoss qLo qHi η (X₁ i ω') (Y₁s i ω')) P := hts_int.sub htt_int
  have hrew : (fun ω' ↦
      weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i) =
      fun ω' ↦ ((r : ℝ)⁻¹ * ∑ k : Fin r,
        lam * controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
            (Yhat₀s (groupMember hr i k) ω')) -
        (treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
          (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) -
        treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
          miscoverageLoss qLo qHi η (X₁ i ω') (Y₁s i ω')) := by
    ext ω'; rw [weightedGroupDebiasedLoss_def]; ring
  rw [hrew]
  exact hsum_int.sub hdiff_int

variable {Ω Ω' α : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace Ω'] [MeasurableSpace α]

/-- **Unbiasedness of each weighted group debiased loss**
$\mathbb{E}[\hat{\ell}_{i,\eta}(\lambda)] = L_\eta$ for every $\lambda \in \mathbb{R}$. -/
theorem integral_weightedGroupDebiasedLoss_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (lam η : ℝ) (i : Fin n₁) :
    ∫ ω', weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i ∂P =
      expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
  have hr_pos : 0 < r := hr ▸ groupSize_pos hn₁ hle
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  have hov₁ := hoverlap.mono fun _ h ↦ h.1
  have hov₀ := hoverlap.mono fun _ h ↦ h.2
  have hsum_int : Integrable (fun ω' ↦ (r : ℝ)⁻¹ * ∑ k : Fin r,
      lam * controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
          (Yhat₀s (groupMember hr i k) ω')) P :=
    (integrable_sum_finset Finset.univ fun k _ ↦
      integrable_calibration_control_term hX hYhat₁ he hqLo hqHi he_eq heMax hov₀
        (hX₀ (groupMember hr i k)) (hYhat₀s (groupMember hr i k))
        (hlaw₀ (groupMember hr i k)) lam η).const_mul (r : ℝ)⁻¹
  have hts_int := integrable_calibration_treated_synth_term hX hY₁ hYhat₁ he hqLo hqHi he_eq
    heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) lam η
  have htt_int := integrable_calibration_treated_true_term hX hY₁ hYhat₁ he hqLo hqHi he_eq
    heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) η
  have hdiff_int : Integrable (fun ω' ↦
      treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) -
      treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        miscoverageLoss qLo qHi η (X₁ i ω') (Y₁s i ω')) P := hts_int.sub htt_int
  have hrew : (fun ω' ↦
      weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i) =
      fun ω' ↦ ((r : ℝ)⁻¹ * ∑ k : Fin r,
        lam * controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
            (Yhat₀s (groupMember hr i k) ω')) -
        (treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
          (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) -
        treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
          miscoverageLoss qLo qHi η (X₁ i ω') (Y₁s i ω')) := by
    ext ω'; rw [weightedGroupDebiasedLoss_def]; ring
  rw [hrew, integral_sub hsum_int hdiff_int, integral_sub hts_int htt_int,
    integral_const_mul, integral_sum_finset Finset.univ fun k _ ↦
      integrable_calibration_control_term hX hYhat₁ he hqLo hqHi he_eq heMax hov₀
        (hX₀ (groupMember hr i k)) (hYhat₀s (groupMember hr i k))
        (hlaw₀ (groupMember hr i k)) lam η]
  have hctrl : ∀ k : Fin r,
      ∫ ω', lam * controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
            (Yhat₀s (groupMember hr i k) ω') ∂P =
        lam * ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ := fun k ↦ by
    have hmul : (fun ω' ↦ lam *
        controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
            (Yhat₀s (groupMember hr i k) ω')) =
        fun ω' ↦ lam * (controlWeight (μ.real {ω | A ω = false}) e (X₀ (groupMember hr i k) ω') *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k) ω')
            (Yhat₀s (groupMember hr i k) ω')) := by ext ω'; ring
    rw [hmul, integral_const_mul,
      integral_controlWeight_mul_miscoverageLoss_eq hX hA hYhat₁ hCI_Yhat₁ he hqLo hqHi he_eq
        heMax hov₀ (hX₀ (groupMember hr i k)) (hYhat₀s (groupMember hr i k))
        (hlaw₀ (groupMember hr i k)) η]
  have hts_eq : ∫ ω', treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) ∂P =
      lam * ∫ ω, miscoverageLoss qLo qHi η (X ω) (Yhat₁ ω) ∂μ := by
    have hmul : (fun ω' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
        (lam * miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω'))) =
        fun ω' ↦ lam * (treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω') *
          miscoverageLoss qLo qHi η (X₁ i ω') (Yhat₁s i ω')) := by ext ω'; ring
    rw [hmul, integral_const_mul,
      integral_treatedWeight_mul_synth_miscoverageLoss_eq hX hA hY₁ hYhat₁ hCI_Yhat₁ he hqLo hqHi
        he_eq heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) η]
  have htt_eq := integral_treatedWeight_mul_miscoverageLoss_eq hX hA hY₁ hYhat₁ hCI_Y₁ he hqLo
    hqHi he_eq heMin hov₁ (hX₁ i) (hY₁s i) (hYhat₁s i) (hlaw₁ i) η
  simp only [hctrl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hr_ne, hts_eq, htt_eq]
  ring

/-- **Unbiasedness of each unweighted group debiased loss**
$\mathbb{E}[\hat{\ell}_{i,\eta}] = L_\eta$. -/
theorem integral_groupDebiasedLoss_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (η : ℝ) (i : Fin n₁) :
    ∫ ω', groupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) η i ∂P =
      expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
  simp only [← weightedGroupDebiasedLoss_one]
  exact integral_weightedGroupDebiasedLoss_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ 1 η i

/-- **Unbiasedness of the weighted empirical debiased miscoverage estimator**
$\mathbb{E}[\hat{L}_\eta(\lambda)] = L_\eta$ for every $\lambda \in \mathbb{R}$. -/
theorem integral_weightedDebiasedLossEst_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (lam η : ℝ) :
    ∫ ω', weightedDebiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η ∂P =
      expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
  have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  simp only [weightedDebiasedLossEst_def]
  rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦
    integrable_weightedGroupDebiasedLoss hr hX hY₁ hYhat₁ he hqLo hqHi he_eq heMin heMax
      hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ lam η i]
  have hterm : ∀ i : Fin n₁,
      ∫ ω', weightedGroupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
          (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
          (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
          (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) lam η i ∂P =
        expectedMiscoverageLoss μ X Y₁ qLo qHi η :=
    integral_weightedGroupDebiasedLoss_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
      he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ lam η
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn₁_ne _

/-- **Unbiasedness of the SP-CCI debiased miscoverage estimator**
$\mathbb{E}[\hat{L}_\eta] = L_\eta$. -/
theorem integral_debiasedLossEst_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
    (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance)
      hX.comap_le μ)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (η : ℝ) :
    ∫ ω', debiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) η ∂P =
      expectedMiscoverageLoss μ X Y₁ qLo qHi η := by
  simp only [← weightedDebiasedLossEst_one]
  exact integral_weightedDebiasedLossEst_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ 1 η

/-- **Unbiasedness of `debiasedLossEst` under strong ignorability (`IsUnconfounded`) and SUTVA
consistency (`realizedOutcome`)** on observed treated calibration outcomes. -/
theorem integral_debiasedLossEst_eq_of_isUnconfounded {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀)
    (hr : r = groupSize n₀ n₁) {X : Ω → α} {A : Ω → Bool} {Y : Bool → Ω → ℝ} {Yhat₁ : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hY₁ : Measurable (Y true)) (hYhat₁ : Measurable Yhat₁)
    (hUnc : IsUnconfounded A (Y false) (Y true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ)
    (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
      hX.comap_le μ)
    {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
    (hoverlap : ∀ᵐ ω ∂μ,
      eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
    {X₁ : Fin n₁ → Ω' → α} {Yobs₁ Yhat₁s : Fin n₁ → Ω' → ℝ}
    {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hYobs₁ : ∀ i, Measurable (Yobs₁ i))
    (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
    (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
    (hlaw₁ : ∀ i : Fin n₁,
      Measure.map (fun ω' ↦ (X₁ i ω', Yobs₁ i ω', Yhat₁s i ω')) P =
        Measure.map (fun ω ↦ (X ω, realizedOutcome A Y ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = true}))
    (hlaw₀ : ∀ j : Fin n₀,
      Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond μ {ω | A ω = false}))
    (η : ℝ) :
    ∫ ω', debiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Yobs₁ i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ i' ω'))
        (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ j' ω')) η ∂P =
      expectedMiscoverageLoss μ X (Y true) qLo qHi η :=
  integral_debiasedLossEst_eq hn₁ hle hr hX hA hY₁ hYhat₁
    (condIndep_comap_right_of_isUnconfounded hUnc) hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax
    hoverlap hX₁ hYobs₁ hYhat₁s hX₀ hYhat₀s
    (fun i ↦ (hlaw₁ i).trans (map_realizedOutcome_cond_true hA Y Yhat₁)) hlaw₀ η

end UnbiasednessTheorems

end

end Papers.arxiv_2509_04112
