module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_23434.Setup
public import Papers.arxiv_2510_23434.GaussianAudience
public import Papers.arxiv_2510_23434.LinearRegret
public import Papers.arxiv_2510_23434.FrontierGeometry
public import Papers.arxiv_2510_23434.AudienceFrontier
public import Papers.arxiv_2510_23434.ConfidenceIntervals
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Adaptive Proportional Regret and Local Asymptotics

Formalization of Sections 5.4 and 5.5 of `arXiv:2510.23434v6` (re-exporting Section 5.1 via
`Papers.arxiv_2510_23434.ConfidenceIntervals`):
1. **Adaptive proportional regret for nonlinear estimators**: `estimatorBayesRisk` (via Lebesgue
   `lintegral` in `ℝ≥0∞` so non-square-integrable rules take value `\top`),
   `worstCaseEstimatorRisk`, `oracleAdaptiveRisk`, `adaptiveRegret`,
   `oracleAdaptiveRisk_eq_oracleAudienceRisk`, `adaptiveRegret_sandwiched`, and
   `unconstrained_linear_minimax_regret_eq`.
2. **Local asymptotics and plug-in covariance estimation**: `taylor_second_order_bound`,
   `tendsto_sqrt_mul_taylor_remainder_zero`, `direct_parameter_bias_rate_iff`,
   `gmm_moment_taylor_remainder_bound`, `tendsto_asymptoticCov_drift`, and
   `tendstoInMeasure_asymptoticCov_plugin`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped RealInnerProductSpace ENNReal Topology NNReal

namespace Papers.arxiv_2510_23434

/-! ### Section 5.4: Adaptive proportional regret for nonlinear estimators -/

section AdaptiveRegret

variable {p_o p p_e : ℕ}

private lemma inner_toEuclideanLin_eq_alphaVar {E : Finset (Fin p_e)}
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    ⟪a, covM.toEuclideanLin a⟫ = alphaVar covM a := by
  rw [alphaVar_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Extended nonnegative proportional regret ratio `x / y` in `ℝ≥0∞`, with `0 / 0 = 1`. -/
noncomputable def ennrealRegretRatio (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 ∧ y = 0 then 1 else x / y

lemma ennrealRegretRatio_def (x y : ℝ≥0∞) :
    ennrealRegretRatio x y = if x = 0 ∧ y = 0 then 1 else x / y := rfl

@[simp]
lemma ennrealRegretRatio_zero_zero : ennrealRegretRatio 0 0 = 1 := by simp [ennrealRegretRatio_def]

lemma ennrealRegretRatio_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ennrealRegretRatio (ENNReal.ofReal x) (ENNReal.ofReal y) = regretRatio x y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · have hne : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx_pos).ne'
      simp [ennrealRegretRatio_def, hne, regretRatio_pos_zero hx_pos, ENNReal.div_zero hne]
  · have hne : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.2 hy_pos).ne'
    simp [ennrealRegretRatio_def, hne, regretRatio_eq_div_of_pos hy_pos]

lemma ennrealRegretRatio_mono_left {x₁ x₂ y : ℝ≥0∞} (hx : x₁ ≤ x₂) :
    ennrealRegretRatio x₁ y ≤ ennrealRegretRatio x₂ y := by
  by_cases h1 : x₁ = 0 ∧ y = 0
  · rcases h1 with ⟨rfl, rfl⟩; by_cases hx2 : x₂ = 0
    · simp [hx2]
    · simp [ennrealRegretRatio_def, hx2, ENNReal.div_zero hx2]
  · have h2 : ¬(x₂ = 0 ∧ y = 0) := fun ⟨hx2, hy⟩ ↦ h1 ⟨le_antisymm (hx.trans_eq hx2) bot_le, hy⟩
    simp only [ennrealRegretRatio_def, h1, h2, ↓reduceIte]; exact ENNReal.div_le_div_right hx y

lemma ennrealRegretRatio_anti_right {x y₁ y₂ : ℝ≥0∞} (hy : y₁ ≤ y₂) :
    ennrealRegretRatio x y₂ ≤ ennrealRegretRatio x y₁ := by
  by_cases h2 : x = 0 ∧ y₂ = 0
  · rcases h2 with ⟨rfl, rfl⟩; simp [le_antisymm hy bot_le]
  · by_cases h1 : x = 0 ∧ y₁ = 0
    · rcases h1 with ⟨rfl, rfl⟩; simp_all [ennrealRegretRatio_def]
    · simp only [ennrealRegretRatio_def, h1, h2, ↓reduceIte]; exact ENNReal.div_le_div_left hy x

/-- Bayes risk `\mathbb{E}_\pi[(\delta(\tilde{S}_{\mathcal{E}, \Sigma}) - \tau_L(\theta))^2]`
of an arbitrary measurable estimator `\delta` under prior `\pi`, valued in `ℝ≥0∞` via Lebesgue
`lintegral` so non-square-integrable rules take value `\top`. -/
noncomputable def estimatorBayesRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((δ (audienceReport Λ d x) - linearizedTarget τ θ₀ x.1.1) ^ 2)
    ∂audienceJointMeasure d π

lemma estimatorBayesRisk_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (d : ExperimentDesign p_o p_e)
    (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) :
    estimatorBayesRisk Λ d π τ θ₀ δ =
      ∫⁻ x, ENNReal.ofReal ((δ (audienceReport Λ d x) - linearizedTarget τ θ₀ x.1.1) ^ 2)
        ∂audienceJointMeasure d π := rfl

/-- Worst-case Bayes risk
`\sup_{\pi \in \Pi_B} \mathbb{E}_\pi[(\delta(\tilde{S}) - \tau_L(\theta))^2]`. -/
noncomputable def worstCaseEstimatorRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ)
    (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) : ℝ≥0∞ :=
  ⨆ (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
    (_ : IsAdmissiblePrior C B π), estimatorBayesRisk Λ d π τ θ₀ δ

lemma worstCaseEstimatorRisk_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (d : ExperimentDesign p_o p_e) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ)
    (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) :
    worstCaseEstimatorRisk Λ d C τ θ₀ B δ =
      ⨆ (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)))
        (_ : IsAdmissiblePrior C B π), estimatorBayesRisk Λ d π τ θ₀ δ := rfl

/-- Oracle adaptive minimax risk
`\inf_{(\mathcal{E}', \Sigma') \in \mathcal{D}, \delta'} \sup_{\pi' \in \Pi_B}
\mathbb{E}_{\pi'}[(\delta'(\tilde{S}_{\mathcal{E}', \Sigma'}) - \tau_L(\theta))^2]`. -/
noncomputable def oracleAdaptiveRisk (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) : ℝ≥0∞ :=
  ⨅ (d' : ExperimentDesign p_o p_e) (_ : d' ∈ D)
    (δ' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments) → ℝ) (_ : Measurable δ'),
    worstCaseEstimatorRisk Λ d' C τ θ₀ B δ'

lemma oracleAdaptiveRisk_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) :
    oracleAdaptiveRisk Λ D C τ θ₀ B = ⨅ (d' : ExperimentDesign p_o p_e) (_ : d' ∈ D)
        (δ' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments) → ℝ) (_ : Measurable δ'),
        worstCaseEstimatorRisk Λ d' C τ θ₀ B δ' := rfl

/-- Adaptive proportional regret `\mathcal{R}^{\mathrm{ad}}(\mathcal{E}, \Sigma)` over all
measurable estimators `\delta` and bias radii `B \ge 0`. -/
noncomputable def adaptiveRegret (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) : ℝ≥0∞ :=
  ⨅ (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) (_ : Measurable δ),
    ⨆ (B : ℝ) (_ : 0 ≤ B), ennrealRegretRatio (worstCaseEstimatorRisk Λ d C τ θ₀ B δ)
        (oracleAdaptiveRisk Λ D C τ θ₀ B)

lemma adaptiveRegret_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) :
    adaptiveRegret Λ D C τ θ₀ d =
      ⨅ (δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ) (_ : Measurable δ),
        ⨆ (B : ℝ) (_ : 0 ≤ B), ennrealRegretRatio (worstCaseEstimatorRisk Λ d C τ θ₀ B δ)
            (oracleAdaptiveRisk Λ D C τ θ₀ B) := rfl

/-- Unconstrained linear minimax minimum variance `\alpha^\star`. -/
noncomputable def linearMinimaxAlphaStar
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf { r : ℝ | ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
    (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧ r = alphaVar d.cov a }

lemma linearMinimaxAlphaStar_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    linearMinimaxAlphaStar Λ D τ θ₀ =
      sInf { r : ℝ | ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧ r = alphaVar d.cov a } := rfl

/-- Unconstrained linear minimax minimum bias sensitivity `\beta^\star`. -/
noncomputable def linearMinimaxBetaStar
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf { r : ℝ | ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
    (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧ r = betaSens C a }

lemma linearMinimaxBetaStar_def (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    linearMinimaxBetaStar Λ D C τ θ₀ =
      sInf { r : ℝ | ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧ r = betaSens C a } := rfl

section AdaptiveHelpers

variable
  {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
  {D : Set (ExperimentDesign p_o p_e)}
  {C : UncertaintySet p_o} {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}

private lemma integral_sq_sub_condExp_le_adaptive {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hZm : StronglyMeasurable[m] Z) :
    ∫ x, (Y x - (μ[Y | m]) x) ^ 2 ∂μ ≤ ∫ x, (Z x - Y x) ^ 2 ∂μ := by
  set Yhat := μ[Y | m]; have hYhat_mem : MemLp Yhat 2 μ := hY.condExp one_le_two
  have hdiff1 : MemLp (Z - Yhat) 2 μ := hZ.sub hYhat_mem
  have hdiff2 : MemLp (Y - Yhat) 2 μ := hY.sub hYhat_mem
  have hprod_int : Integrable ((Z - Yhat) * (Y - Yhat)) μ := hdiff1.integrable_mul hdiff2
  have hcond_zero : μ[Y - Yhat | m] =ᵐ[μ] 0 := by
    refine (condExp_sub (hY.integrable one_le_two) integrable_condExp m).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hcross_zero : ∫ x, (Z x - Yhat x) * (Y x - Yhat x) ∂μ = 0 := by
    rw [← integral_condExp hm]; have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ)
      (hZm.sub stronglyMeasurable_condExp) hprod_int (hdiff2.integrable one_le_two)
    have hae0 : μ[(Z - Yhat) * (Y - Yhat) | m] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hcond_zero] with x hx1 hx2
      change μ[(Z - Yhat) * (Y - Yhat) | m] x = 0
      rw [hx1, Pi.mul_apply, show (Y - Yhat) = Y - μ[Y | m] from rfl, hx2, Pi.zero_apply, mul_zero]
    exact (integral_congr_ae hae0).trans (by simp)
  have hsq1 := hdiff2.integrable_sq; have hsq2 := hdiff1.integrable_sq
  have hi1 : ∫ x, ((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) ∂μ =
      (∫ x, (Y x - Yhat x) ^ 2 ∂μ) + ∫ x, (Z x - Yhat x) ^ 2 ∂μ := integral_add hsq1 hsq2
  have hi2 : ∫ x, (((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) -
      2 * ((Z x - Yhat x) * (Y x - Yhat x))) ∂μ =
      (∫ x, ((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) ∂μ) -
      ∫ x, 2 * ((Z x - Yhat x) * (Y x - Yhat x)) ∂μ :=
    integral_sub (hsq1.add hsq2) (hprod_int.const_mul 2)
  have heq : ∫ x, (((Y x - Yhat x) ^ 2 + (Z x - Yhat x) ^ 2) -
      2 * ((Z x - Yhat x) * (Y x - Yhat x))) ∂μ = ∫ x, (Z x - Y x) ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hcross2 : ∫ x, 2 * ((Z x - Yhat x) * (Y x - Yhat x)) ∂μ = 0 := by
    rw [integral_const_mul, hcross_zero, mul_zero]
  have hnn : 0 ≤ ∫ x, (Z x - Yhat x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _; linarith

private lemma audienceBayesRisk_le_estimatorBayesRisk (d : ExperimentDesign p_o p_e) (B : ℝ)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))}
    (hπ : IsAdmissiblePrior C B π) {δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ}
    (hδ : Measurable δ) :
    ENNReal.ofReal (audienceBayesRisk Λ d π τ θ₀) ≤ estimatorBayesRisk Λ d π τ θ₀ δ := by
  by_cases htop : estimatorBayesRisk Λ d π τ θ₀ δ = ⊤
  · rw [htop]; exact le_top
  · rcases (isAdmissiblePrior_def C B π).1 hπ with ⟨hπ_prob, hπ_fst, _, _⟩
    have : IsProbabilityMeasure π := hπ_prob; set μ := audienceJointMeasure d π
    have hμ_prob : IsProbabilityMeasure μ := by
      dsimp only [μ]; rw [audienceJointMeasure_def]; infer_instance
    let Y : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ := fun x ↦ linearizedTarget τ θ₀ x.1.1
    let Z : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
        EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ := fun x ↦ δ (audienceReport Λ d x)
    have hY_eq : Y = fun x ↦ (τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪gradient τ θ₀, x.1.1⟫ := by
      ext x; exact linearizedTarget_eq_add_inner τ θ₀ x.1.1
    have hY_mem : MemLp Y 2 μ := by
      rw [hY_eq]; exact (memLp_const _).add
        ((hπ_fst.comp_fst (multivariateGaussian 0 d.cov)).continuousLinearMap_comp
          (innerSL ℝ (gradient τ θ₀)))
    have hZ_meas : Measurable Z := hδ.comp (measurable_audienceReport Λ d)
    have hY_meas : Measurable Y := by rw [hY_eq]; fun_prop
    have hZY_sq_int : Integrable (fun x ↦ (Z x - Y x) ^ 2) μ := by
      refine ⟨(hZ_meas.sub hY_meas).pow_const 2 |>.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_top_iff_ne_top.2 htop)
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z x - Y x))]; exact le_rfl
    have hZ_mem : MemLp Z 2 μ := by
      simpa using ((memLp_two_iff_integrable_sq (hZ_meas.sub hY_meas).aestronglyMeasurable).2
          hZY_sq_int).add hY_mem
    have hZm : StronglyMeasurable[MeasurableSpace.comap (audienceReport Λ d) inferInstance] Z :=
      hδ.stronglyMeasurable.comp_measurable (comap_measurable (audienceReport Λ d))
    rw [audienceBayesRisk_def, estimatorBayesRisk_def,
      ← ofReal_integral_eq_lintegral_ofReal hZY_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_sq_sub_condExp_le_adaptive (μ := μ)
      (measurable_audienceReport Λ d).comap_le hY_mem hZ_mem hZm)

private lemma worstCaseAudienceRisk_le_worstCaseEstimatorRisk (d : ExperimentDesign p_o p_e)
    (B : ℝ) {δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ} (hδ : Measurable δ) :
    ENNReal.ofReal (worstCaseAudienceRisk Λ d C B τ θ₀) ≤
      worstCaseEstimatorRisk Λ d C τ θ₀ B δ := by
  set M := worstCaseEstimatorRisk Λ d C τ θ₀ B δ; by_cases htop : M = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop, worstCaseAudienceRisk_def]
    refine ENNReal.ofReal_le_ofReal (csSup_le
      ⟨audienceBayesRisk Λ d (gaussianTestPrior (p := p) 1 B 0) τ θ₀,
        ⟨gaussianTestPrior (p := p) 1 B 0,
          gaussianTestPrior_mem_priorClass C 1 B (zero_mem_covarianceHull C), rfl⟩⟩ ?_)
    rintro _ ⟨π, hπ, rfl⟩
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
    exact (audienceBayesRisk_le_estimatorBayesRisk d B hπ hδ).trans
      (le_iSup₂ (f := fun π' (_ : IsAdmissiblePrior C B π') ↦
        estimatorBayesRisk Λ d π' τ θ₀ δ) π hπ)

private lemma linearEstimator_estimatorBayesRisk_le {d : ExperimentDesign p_o p_e}
    (hcov : d.cov.PosSemidef) (B : ℝ)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o))}
    (hπ : IsAdmissiblePrior C B π) {a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)}
    (ha : (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp) :
    estimatorBayesRisk Λ d π τ θ₀ (fun s ↦ (τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪a, s⟫) ≤
      ENNReal.ofReal (riskCurve C d.cov a B) := by
  rcases (isAdmissiblePrior_def C B π).1 hπ with ⟨hπ_prob, _, hπ_snd, hπ_cond⟩
  have : IsProbabilityMeasure π := hπ_prob; set μ := audienceJointMeasure d π
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [audienceJointMeasure_def]; infer_instance
  let ω := gradient τ θ₀; let ω₀ := τ θ₀ - ⟪ω, θ₀⟫
  have hdiff_eq : ∀ x, ((ω₀ + ⟪a, audienceReport Λ d x⟫) - linearizedTarget τ θ₀ x.1.1) =
        ⟪obsPart a, x.1.2⟫ + ⟪a, x.2⟫ := fun x ↦ by
    rw [audienceReport_def, meanVec_def, inner_add_right, inner_meanVec_eq,
      linearizedTarget_eq_add_inner, show WithLp.toLp 2 ((Λ d.experiments)ᵀ *ᵥ a.ofLp) = ω from by
        ext j; exact congrFun ha j]
    dsimp only [ω, ω₀]; ring
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) d.cov
  let f₁ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) → ℝ := fun q ↦ ⟪obsPart a, q.2⟫
  let f₂ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ := fun ε ↦ ⟪a, ε⟫
  have hf₁_mem : MemLp f₁ 2 π := hπ_snd.continuousLinearMap_comp (innerSL ℝ (obsPart a))
  have hf₂_mem : MemLp f₂ 2 ν := IsGaussian.memLp_two_id.continuousLinearMap_comp (innerSL ℝ a)
  have h1_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ f₁ x.1 ^ 2) μ :=
    (hf₁_mem.comp_fst ν).integrable_sq
  have h2_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ f₂ x.2 ^ 2) μ :=
    (hf₂_mem.comp_snd π).integrable_sq
  have hcross_int : Integrable (fun x : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o)) ×
      EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ 2 * (f₁ x.1 * f₂ x.2)) μ :=
    ((hf₁_mem.comp_fst ν).integrable_mul (hf₂_mem.comp_snd π)).const_mul 2
  have hmap_ν : ν.map f₂ = gaussianReal 0 (⟪a, d.cov.toEuclideanLin a⟫).toNNReal := by
    simpa [ν, f₂] using TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) a hcov
  have hf₂_mean : ∫ ε, f₂ ε ∂ν = 0 := by
    have h1 : ∫ r : ℝ, r ∂(ν.map f₂) = ∫ ε, f₂ ε ∂ν := integral_map (by fun_prop) (by fun_prop)
    rw [← h1, hmap_ν, integral_id_gaussianReal]
  have hcross_zero : ∫ x, 2 * (f₁ x.1 * f₂ x.2) ∂μ = 0 := by
    rw [integral_const_mul, show μ = π.prod ν from rfl,
      integral_prod_mul (μ := π) (ν := ν) f₁ f₂, hf₂_mean, mul_zero, mul_zero]
  have hf₂_sq_eq : ∫ x, f₂ x.2 ^ 2 ∂μ = alphaVar d.cov a := by
    have hmul := integral_prod_mul (μ := π) (ν := ν)
      (fun _ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) ↦ (1 : ℝ)) (fun ε ↦ f₂ ε ^ 2)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at hmul
    have hid_sq : ∫ r : ℝ, r ^ 2 ∂(gaussianReal 0 (⟪a, d.cov.toEuclideanLin a⟫).toNNReal) =
        ⟪a, d.cov.toEuclideanLin a⟫ := by
      have hvar := variance_eq_integral (μ := gaussianReal 0 (⟪a, d.cov.toEuclideanLin a⟫).toNNReal)
        (IsGaussian.memLp_two_id (μ := gaussianReal 0 _)).aemeasurable
      simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at hvar
      rw [← hvar, Real.coe_toNNReal _ (inner_toEuclideanLin_eq_alphaVar d.cov a ▸
        alphaVar_nonneg hcov a)]
    have h1 : ∫ r : ℝ, r ^ 2 ∂(ν.map f₂) = ∫ ε, f₂ ε ^ 2 ∂ν :=
      integral_map (by fun_prop) (by fun_prop)
    rw [show μ = π.prod ν from rfl, hmul, ← h1, hmap_ν, hid_sq, inner_toEuclideanLin_eq_alphaVar]
  have hf₁_sq_le : ∫ x, f₁ x.1 ^ 2 ∂μ ≤ B ^ 2 * betaSens C a := by
    have hmul := integral_prod_mul (μ := π) (ν := ν)
      (fun q ↦ f₁ q ^ 2) (fun _ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at hmul
    rw [show μ = π.prod ν from rfl, hmul, ← integral_condExp measurable_fst.comap_le]
    have hce_le : π[fun q ↦ f₁ q ^ 2 | MeasurableSpace.comap Prod.fst inferInstance] ≤ᵐ[π]
        fun _ ↦ B ^ 2 * betaSens C a := by simpa only [f₁, betaSens_def] using hπ_cond (obsPart a)
    exact (integral_mono_ae integrable_condExp (integrable_const _) hce_le).trans_eq (by simp)
  have hexp_fn : (fun x ↦ ((ω₀ + ⟪a, audienceReport Λ d x⟫) - linearizedTarget τ θ₀ x.1.1) ^ 2) =
      fun x ↦ (f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) + f₂ x.2 ^ 2 := by
    ext x; exact (sq_eq_sq_iff_eq_or_eq_neg.2 (Or.inl (hdiff_eq x))).trans (by ring)
  have hint_tot : Integrable
      (fun x ↦ ((ω₀ + ⟪a, audienceReport Λ d x⟫) - linearizedTarget τ θ₀ x.1.1) ^ 2) μ := by
    rw [hexp_fn]; exact (h1_int.add hcross_int).add h2_int
  rw [estimatorBayesRisk_def,
    ← ofReal_integral_eq_lintegral_ofReal hint_tot (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hi1 : ∫ x, ((f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) + f₂ x.2 ^ 2) ∂μ =
      (∫ x, (f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) ∂μ) + ∫ x, f₂ x.2 ^ 2 ∂μ :=
    integral_add (h1_int.add hcross_int) h2_int
  have hi2 : ∫ x, (f₁ x.1 ^ 2 + 2 * (f₁ x.1 * f₂ x.2)) ∂μ =
      (∫ x, f₁ x.1 ^ 2 ∂μ) + ∫ x, 2 * (f₁ x.1 * f₂ x.2) ∂μ :=
    integral_add h1_int hcross_int
  rw [hexp_fn, hi1, hi2, hcross_zero, add_zero, hf₂_sq_eq, riskCurve_def]; linarith

end AdaptiveHelpers

/-- Equivalence of oracle adaptive risk over arbitrary measurable estimators and oracle audience
Bayes risk: `\inf_{d' \in \mathcal{D}, \delta'} \sup_{\pi' \in \Pi_B} L_{\pi'}(d', \delta') =
\inf_{d' \in \mathcal{D}} \bar{L}_B(d')`. -/
theorem oracleAdaptiveRisk_eq_oracleAudienceRisk
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) :
    oracleAdaptiveRisk Λ D C τ θ₀ B = ENNReal.ofReal (oracleAudienceRisk Λ D C τ θ₀ B) := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set O := oracleAudienceRisk Λ D C τ θ₀ B
    have hO_nn : 0 ≤ O := oracleAudienceRisk_nonneg hD C τ θ₀ B
    obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
    have hO_bdd : BddBelow ((fun d' : ExperimentDesign p_o p_e ↦
        worstCaseAudienceRisk Λ d' C B τ θ₀) '' D) :=
      ⟨0, by rintro _ ⟨d', hd', rfl⟩; dsimp only
             rw [worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd' C B τ θ₀]
             obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d' hd').2.2.2.1 (gradient τ θ₀)
             exact le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a', _, h⟩ ↦
               h ▸ riskCurve_nonneg C (hD.cov_posSemidef hd') a' B⟩
    obtain ⟨_, ⟨d', hd', rfl⟩, hd'_lt⟩ := (csInf_lt_iff hO_bdd (hD.1.image _)).1
      (lt_add_of_pos_right O (half_pos (NNReal.coe_pos.2 hε)))
    dsimp only at hd'_lt
    rw [worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd' C B τ θ₀] at hd'_lt
    obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d' hd').2.2.2.1 (gradient τ θ₀)
    have hR_bdd : BddBelow ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments) ↦
        riskCurve C d'.cov a B) ''
        { a | (Λ d'.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }) :=
      ⟨0, fun _ ⟨a', _, h⟩ ↦ h ▸ riskCurve_nonneg C (hD.cov_posSemidef hd') a' B⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := (csInf_lt_iff hR_bdd ⟨_, ⟨a₀, ha₀, rfl⟩⟩).1
      (lt_add_of_pos_right _ (half_pos (NNReal.coe_pos.2 hε)))
    let δ : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments) → ℝ :=
      fun s ↦ (τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪a, s⟫
    have hwc_le : worstCaseEstimatorRisk Λ d' C τ θ₀ B δ ≤
        ENNReal.ofReal (riskCurve C d'.cov a B) :=
      iSup₂_le fun π hπ ↦
        linearEstimator_estimatorBayesRisk_le (hD.cov_posSemidef hd') B hπ ha
    calc oracleAdaptiveRisk Λ D C τ θ₀ B ≤ worstCaseEstimatorRisk Λ d' C τ θ₀ B δ :=
            iInf₂_le_of_le d' hd' (iInf₂_le δ (by fun_prop))
      _ ≤ ENNReal.ofReal (riskCurve C d'.cov a B) := hwc_le
      _ ≤ ENNReal.ofReal (O + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal O + ε := by
            rw [ENNReal.ofReal_add hO_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  · refine le_iInf₂ fun d' hd' ↦ le_iInf₂ fun δ' hδ' ↦ ?_
    exact (ENNReal.ofReal_le_ofReal (oracleAudienceRisk_le hD C τ θ₀ B hd')).trans
      (worstCaseAudienceRisk_le_worstCaseEstimatorRisk d' B hδ')

private lemma regretRatio_riskCurve_le_max {α β αS βS B : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαS : 0 ≤ αS) (hβS : 0 ≤ βS) :
    regretRatio (α + B ^ 2 * β) (αS + B ^ 2 * βS) ≤
      max (regretRatio α αS) (regretRatio β βS) := by
  rcases eq_or_lt_of_le hαS with rfl | hαS_pos
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · by_cases hB0 : B = 0
      · simp [hB0]
      · have hB2 : 0 < B ^ 2 := sq_pos_iff.2 hB0
        rcases eq_or_lt_of_le hβS with rfl | hβS_pos
        · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
          · simp
          · rw [regretRatio_pos_zero hβ_pos, max_eq_right le_top]; exact le_top
        · rw [zero_add, zero_add, regretRatio_eq_of_pos (mul_pos hB2 hβS_pos),
            regretRatio_eq_of_pos hβS_pos, mul_div_mul_left _ _ hB2.ne']
          exact le_max_right _ _
    · rw [regretRatio_pos_zero hα_pos, max_eq_left le_top]; exact le_top
  · rcases eq_or_lt_of_le hβS with rfl | hβS_pos
    · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · simp only [mul_zero, add_zero, regretRatio_zero_zero]; exact le_max_left _ _
      · rw [regretRatio_pos_zero hβ_pos, max_eq_right le_top]; exact le_top
    · have hden_pos : 0 < αS + B ^ 2 * βS := by positivity
      rw [regretRatio_eq_of_pos hden_pos, regretRatio_eq_of_pos hαS_pos,
        regretRatio_eq_of_pos hβS_pos, ← Monotone.map_max ENNReal.ofReal_mono]
      refine ENNReal.ofReal_le_ofReal ?_; let M := max (α / αS) (β / βS)
      have hMα : α ≤ M * αS := (div_le_iff₀ hαS_pos).1 (le_max_left _ _)
      have hMβ : β ≤ M * βS := (div_le_iff₀ hβS_pos).1 (le_max_right _ _)
      rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg B]

/-- Adaptive regret sandwich inequality: for any feasible design `d \in \mathcal{D}`,
`\mathcal{R}^{\mathrm{Bayes}}(d) \le \mathcal{R}^{\mathrm{ad}}(d) \le
\inf_{a : \Lambda_{\mathcal{E}}^\top a = \omega}
\max\{\alpha(d, a) / \alpha^\star, \beta(C, a) / \beta^\star\}`. -/
theorem adaptiveRegret_sandwiched {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    audienceRegret Λ D C τ θ₀ d ≤ adaptiveRegret Λ D C τ θ₀ d ∧ adaptiveRegret Λ D C τ θ₀ d ≤
        ⨅ a : { a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) //
            (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp },
          max (regretRatio (alphaVar d.cov a.1) (linearMinimaxAlphaStar Λ D τ θ₀))
            (regretRatio (betaSens C a.1) (linearMinimaxBetaStar Λ D C τ θ₀)) := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD; constructor
  · rw [adaptiveRegret_def]; refine le_iInf₂ fun δ hδ ↦ audienceRegret_le fun B hB ↦ ?_
    have hwc_nn : 0 ≤ worstCaseAudienceRisk Λ d C B τ θ₀ := by
      rw [worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd C B τ θ₀]
      obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d hd).2.2.2.1 (gradient τ θ₀)
      exact le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a', _, h⟩ ↦
        h ▸ riskCurve_nonneg C (hD.cov_posSemidef hd) a' B
    have ho_nn : 0 ≤ oracleAudienceRisk Λ D C τ θ₀ B := oracleAudienceRisk_nonneg hD C τ θ₀ B
    have hratio : regretRatio (worstCaseAudienceRisk Λ d C B τ θ₀)
        (oracleAudienceRisk Λ D C τ θ₀ B) ≤
        ennrealRegretRatio (worstCaseEstimatorRisk Λ d C τ θ₀ B δ)
          (oracleAdaptiveRisk Λ D C τ θ₀ B) := by
      rw [← ennrealRegretRatio_ofReal hwc_nn ho_nn,
        oracleAdaptiveRisk_eq_oracleAudienceRisk hD C τ θ₀ B]
      exact ennrealRegretRatio_mono_left (worstCaseAudienceRisk_le_worstCaseEstimatorRisk d B hδ)
    exact hratio.trans (le_iSup₂ (f := fun B' (_ : 0 ≤ B') ↦
      ennrealRegretRatio (worstCaseEstimatorRisk Λ d C τ θ₀ B' δ)
        (oracleAdaptiveRisk Λ D C τ θ₀ B')) B hB)
  · refine le_iInf fun a ↦ ?_
    let δ : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) → ℝ :=
      fun s ↦ (τ θ₀ - ⟪gradient τ θ₀, θ₀⟫) + ⟪a.1, s⟫
    refine (iInf₂_le_of_le δ (by fun_prop) le_rfl).trans (iSup₂_le fun B _ ↦ ?_)
    have hnum_le : worstCaseEstimatorRisk Λ d C τ θ₀ B δ ≤
        ENNReal.ofReal (riskCurve C d.cov a.1 B) :=
      iSup₂_le fun π hπ ↦
        linearEstimator_estimatorBayesRisk_le (hD.cov_posSemidef hd) B hπ a.2
    obtain ⟨d₀, hd₀⟩ := hD.1
    obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d₀ hd₀).2.2.2.1 (gradient τ θ₀)
    have hαS_nn : 0 ≤ linearMinimaxAlphaStar Λ D τ θ₀ := by
      rw [linearMinimaxAlphaStar_def]
      exact le_csInf ⟨_, ⟨d₀, hd₀, a₀, ha₀, rfl⟩⟩ fun _ ⟨d', hd', a', _, h⟩ ↦
        h ▸ alphaVar_nonneg (hD.cov_posSemidef hd') a'
    have hβS_nn : 0 ≤ linearMinimaxBetaStar Λ D C τ θ₀ := by
      rw [linearMinimaxBetaStar_def]
      exact le_csInf ⟨_, ⟨d₀, hd₀, a₀, ha₀, rfl⟩⟩ fun _ ⟨_, _, a', _, h⟩ ↦
        h ▸ betaSens_nonneg C a'
    have hden_ge : linearMinimaxAlphaStar Λ D τ θ₀ + B ^ 2 * linearMinimaxBetaStar Λ D C τ θ₀ ≤
        oracleAudienceRisk Λ D C τ θ₀ B := by
      rw [oracleAudienceRisk_def]
      refine le_csInf ⟨worstCaseAudienceRisk Λ d₀ C B τ θ₀, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d', hd', h⟩ ↦ ?_
      dsimp only at h; rw [← h, worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd' C B τ θ₀]
      obtain ⟨a₀', ha₀'⟩ := exists_feasible_weight (hprop d' hd').2.2.2.1 (gradient τ θ₀)
      refine le_csInf ⟨_, ⟨a₀', ha₀', rfl⟩⟩ fun _ ⟨a', ha', h'⟩ ↦ ?_
      dsimp only at h'; rw [← h', riskCurve_def]
      have hα_le : linearMinimaxAlphaStar Λ D τ θ₀ ≤ alphaVar d'.cov a' := by
        rw [linearMinimaxAlphaStar_def]
        exact csInf_le ⟨0, fun _ ⟨d'', hd'', a'', _, r⟩ ↦
          r ▸ alphaVar_nonneg (hD.cov_posSemidef hd'') a''⟩ ⟨d', hd', a', ha', rfl⟩
      have hβ_le : linearMinimaxBetaStar Λ D C τ θ₀ ≤ betaSens C a' := by
        rw [linearMinimaxBetaStar_def]
        exact csInf_le ⟨0, fun _ ⟨_, _, a'', _, r⟩ ↦ r ▸ betaSens_nonneg C a''⟩
          ⟨d', hd', a', ha', rfl⟩
      exact add_le_add hα_le (mul_le_mul_of_nonneg_left hβ_le (sq_nonneg B))
    have hrisk_nn : 0 ≤ riskCurve C d.cov a.1 B :=
      riskCurve_nonneg C (hD.cov_posSemidef hd) a.1 B
    have hstar_nn : 0 ≤ linearMinimaxAlphaStar Λ D τ θ₀ +
        B ^ 2 * linearMinimaxBetaStar Λ D C τ θ₀ :=
      add_nonneg hαS_nn (mul_nonneg (sq_nonneg B) hβS_nn)
    rw [oracleAdaptiveRisk_eq_oracleAudienceRisk hD C τ θ₀ B]
    calc ennrealRegretRatio (worstCaseEstimatorRisk Λ d C τ θ₀ B δ)
          (ENNReal.ofReal (oracleAudienceRisk Λ D C τ θ₀ B))
        ≤ ennrealRegretRatio (ENNReal.ofReal (riskCurve C d.cov a.1 B))
            (ENNReal.ofReal (linearMinimaxAlphaStar Λ D τ θ₀ +
              B ^ 2 * linearMinimaxBetaStar Λ D C τ θ₀)) :=
          (ennrealRegretRatio_mono_left hnum_le).trans
            (ennrealRegretRatio_anti_right (ENNReal.ofReal_le_ofReal hden_ge))
      _ = regretRatio (alphaVar d.cov a.1 + B ^ 2 * betaSens C a.1)
            (linearMinimaxAlphaStar Λ D τ θ₀ + B ^ 2 * linearMinimaxBetaStar Λ D C τ θ₀) := by
          rw [ennrealRegretRatio_ofReal hrisk_nn hstar_nn, riskCurve_def]
      _ ≤ max (regretRatio (alphaVar d.cov a.1) (linearMinimaxAlphaStar Λ D τ θ₀))
            (regretRatio (betaSens C a.1) (linearMinimaxBetaStar Λ D C τ θ₀)) :=
          regretRatio_riskCurve_le_max (alphaVar_nonneg (hD.cov_posSemidef hd) a.1)
            (betaSens_nonneg C a.1) hαS_nn hβS_nn

private lemma inner_sq_div_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) : (‖v‖ ^ 2)⁻¹ * ⟪v, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [← div_eq_inv_mul, div_le_iff₀' (sq_pos_of_pos (norm_pos_iff.2 hv))]
    exact (sq_abs ⟪v, y⟫ ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v y) 2).trans_eq
      (by ring)

private lemma exists_admissibleWeightMatrix_eq
    {E : Finset (Fin p_e)} {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    (hΛ : Function.Injective Λ_E.mulVecLin) {ω : EuclideanSpace ℝ (Fin p)} (hω : ω ≠ 0)
    {a : EuclideanSpace ℝ (Fin p_o ⊕ E)} (ha : Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp) :
    ∃ W : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ,
      IsAdmissibleWeightMatrix Λ_E W ∧ linearEstimatorWeights Λ_E W ω = a := by
  let ι := Fin p_o ⊕ E; let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Λ_E *ᵥ ω.ofLp)
  have hω_ne : ω.ofLp ≠ 0 := fun h ↦ hω (by ext j; exact congrFun h j)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hω_ne <| hΛ <| by
    ext i; simpa [v] using congrFun (congrArg WithLp.ofLp hv0) i
  have hω_sq_pos : 0 < ‖ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hω)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
  have hav_eq : ⟪a, v⟫ = ‖ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq ω]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v, ← ha, mulVec, dotProduct,
      transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_; ring
  let W : Matrix ι ι ℝ := (‖ω‖ ^ 2)⁻¹ • Matrix.vecMulVec a.ofLp a.ofLp +
      ((1 : Matrix ι ι ℝ) - (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp)
  have hvecMulVec : ∀ u z : EuclideanSpace ℝ ι,
      (Matrix.vecMulVec u.ofLp u.ofLp) *ᵥ z.ofLp = ⟪u, z⟫ • u.ofLp := fun u z ↦ by
    ext i; simp only [mulVec, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot : ∀ u z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ u.ofLp = ⟪u, z⟫ := fun u z ↦ by
    rw [dotProduct_comm, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hquad_W : ∀ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ (W *ᵥ z.ofLp) =
        (‖ω‖ ^ 2)⁻¹ * ⟪a, z⟫ ^ 2 + (‖z‖ ^ 2 - (‖v‖ ^ 2)⁻¹ * ⟪v, z⟫ ^ 2) := fun z ↦ by
    have h1 : z.ofLp ⬝ᵥ ((Matrix.vecMulVec a.ofLp a.ofLp) *ᵥ z.ofLp) = ⟪a, z⟫ ^ 2 := by
      rw [hvecMulVec, dotProduct_smul, smul_eq_mul, hdot, sq]
    have h2 : z.ofLp ⬝ᵥ ((Matrix.vecMulVec v.ofLp v.ofLp) *ᵥ z.ofLp) = ⟪v, z⟫ ^ 2 := by
      rw [hvecMulVec, dotProduct_smul, smul_eq_mul, hdot, sq]
    have h3 : z.ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ z.ofLp) = ‖z‖ ^ 2 := by
      rw [Matrix.one_mulVec, hdot, real_inner_self_eq_norm_sq]
    dsimp only [W]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      h1, h2, h3]
  have hW_herm : W.IsHermitian := by
    have hvv : ∀ u : ι → ℝ, (Matrix.vecMulVec u u).IsHermitian := fun u ↦ by
      simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star u).isHermitian
    exact ((hvv a.ofLp).smul (isSelfAdjoint_iff.2 (star_trivial _))).add
      (Matrix.isHermitian_one.sub ((hvv v.ofLp).smul (isSelfAdjoint_iff.2 (star_trivial _))))
  have hW_psd : W.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hW_herm fun z ↦ by
    simp only [star_trivial]
    rw [show z ⬝ᵥ W *ᵥ z = (WithLp.toLp 2 z).ofLp ⬝ᵥ W *ᵥ (WithLp.toLp 2 z).ofLp from rfl, hquad_W]
    have := inner_sq_div_norm_sq_le v (WithLp.toLp 2 z)
    have : 0 ≤ (‖ω‖ ^ 2)⁻¹ * ⟪a, WithLp.toLp 2 z⟫ ^ 2 := by positivity
    linarith
  have hM_pd : (Λ_Eᵀ * W * Λ_E).PosDef := by
    have hM_herm : (Λ_Eᵀ * W * Λ_E).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (hW_psd.mul_mul_conjTranspose_same Λ_Eᵀ).isHermitian
    refine ⟨hM_herm, fun x hx ↦ ?_⟩; let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Λ_E *ᵥ ⇑x)
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
      ext i; exact congrFun (hΛ (by ext j; simpa [y] using congrFun (congrArg WithLp.ofLp hy0) j)) i
    have hquad_M : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Λ_Eᵀ * W * Λ_E) i j * xj) =
        y.ofLp ⬝ᵥ (W *ᵥ y.ofLp) := by
      have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Λ_Eᵀ * W * Λ_E) i j * xj) =
          (⇑x) ⬝ᵥ ((Λ_Eᵀ * W * Λ_E) *ᵥ ⇑x) := by
        simp only [dotProduct, mulVec, star_trivial]
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad_M]
    refine lt_of_le_of_ne
      (by simpa only [star_trivial] using hW_psd.dotProduct_mulVec_nonneg y.ofLp)
      fun hzero ↦ hy_ne ?_
    rw [hquad_W] at hzero; have hcs := inner_sq_div_norm_sq_le v y
    have hfirst_nn : 0 ≤ (‖ω‖ ^ 2)⁻¹ * ⟪a, y⟫ ^ 2 := by positivity
    have hfirst0 : (‖ω‖ ^ 2)⁻¹ * ⟪a, y⟫ ^ 2 = 0 := by linarith
    have hsecond0 : ‖y‖ ^ 2 - (‖v‖ ^ 2)⁻¹ * ⟪v, y⟫ ^ 2 = 0 := by linarith
    have hay0 : ⟪a, y⟫ = 0 := (mul_eq_zero.1 hfirst0).elim
      (fun h ↦ absurd h (inv_ne_zero hω_sq_pos.ne')) sq_eq_zero_iff.1
    let c : ℝ := ⟪v, y⟫ / ‖v‖ ^ 2
    have horth_sq : ‖y - c • v‖ ^ 2 = 0 := by
      have hc : c * ‖v‖ ^ 2 = ⟪v, y⟫ := div_mul_cancel₀ _ hv_sq_pos.ne'
      have hyv : ⟪y, v⟫ = ⟪v, y⟫ := real_inner_comm v y
      rw [← real_inner_self_eq_norm_sq (y - c • v), inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq y, real_inner_self_eq_norm_sq v, hyv]
      exact (by rw [hc]; dsimp only [c]; ring :
        ‖y‖ ^ 2 - c * ⟪v, y⟫ - (c * ⟪v, y⟫ - c * (c * ‖v‖ ^ 2)) =
          ‖y‖ ^ 2 - (‖v‖ ^ 2)⁻¹ * ⟪v, y⟫ ^ 2).trans hsecond0
    have hy_eq : y = c • v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 horth_sq))
    have hc0 : c = 0 := by
      have h0 : ⟪a, c • v⟫ = 0 := hy_eq ▸ hay0; rw [real_inner_smul_right, hav_eq] at h0
      exact (mul_eq_zero.1 h0).resolve_right hω_sq_pos.ne'
    rw [hy_eq, hc0, zero_smul]
  have hadm : IsAdmissibleWeightMatrix Λ_E W := ⟨hW_psd, hM_pd.det_pos.ne'.isUnit⟩
  refine ⟨W, hadm, ?_⟩
  have hWv : W *ᵥ v.ofLp = a.ofLp := by
    dsimp only [W]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hvecMulVec, hvecMulVec, Matrix.one_mulVec, real_inner_self_eq_norm_sq, hav_eq, smul_smul,
      inv_mul_cancel₀ hω_sq_pos.ne', one_smul, smul_smul, inv_mul_cancel₀ hv_sq_pos.ne', one_smul,
      sub_self, add_zero]
  have hWΛω : (W * Λ_E) *ᵥ ω.ofLp = a.ofLp := by rw [← Matrix.mulVec_mulVec]; exact hWv
  have hMω : (Λ_Eᵀ * W * Λ_E) *ᵥ ω.ofLp = ω.ofLp := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hWΛω, ha]
  have hMinv_ω : (Λ_Eᵀ * W * Λ_E)⁻¹ *ᵥ ω.ofLp = ω.ofLp := by
    calc (Λ_Eᵀ * W * Λ_E)⁻¹ *ᵥ ω.ofLp = (Λ_Eᵀ * W * Λ_E)⁻¹ *ᵥ ((Λ_Eᵀ * W * Λ_E) *ᵥ ω.ofLp) := by
            rw [hMω]
      _ = ((Λ_Eᵀ * W * Λ_E)⁻¹ * (Λ_Eᵀ * W * Λ_E)) *ᵥ ω.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = ω.ofLp := by rw [Matrix.nonsing_inv_mul _ hadm.2, Matrix.one_mulVec]
  rw [linearEstimatorWeights_def, ← Matrix.mulVec_mulVec, hMinv_ω, hWΛω]

private lemma isFeasibleWeightSet_admissible
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}
    (hWset : ∀ d ∈ D, Wset d = { W | IsAdmissibleWeightMatrix (Λ d.experiments) W }) :
    IsFeasibleWeightSet Λ D Wset := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  refine ⟨fun d' hd' W hW' ↦ by rw [hWset d' hd'] at hW'; exact hW', ?_⟩
  obtain ⟨d₀, hd₀⟩ := hD.1
  refine ⟨d₀, hd₀, (1 : Matrix (Fin p_o ⊕ d₀.experiments) (Fin p_o ⊕ d₀.experiments) ℝ), ?_⟩
  rw [hWset d₀ hd₀, mem_ofPred_eq]
  have hpd : ((Λ d₀.experiments)ᵀ *
      (1 : Matrix (Fin p_o ⊕ d₀.experiments) (Fin p_o ⊕ d₀.experiments) ℝ) *
      Λ d₀.experiments).PosDef := by
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one : (1 : Matrix (Fin p_o ⊕ d₀.experiments)
        (Fin p_o ⊕ d₀.experiments) ℝ).PosDef).conjTranspose_mul_mul_same (hprop d₀ hd₀).2.2.2.1
  exact ⟨Matrix.PosSemidef.one, hpd.det_pos.ne'.isUnit⟩

private lemma alphaStar_admissible_eq
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (hWset : ∀ d ∈ D, Wset d = { W | IsAdmissibleWeightMatrix (Λ d.experiments) W }) :
    alphaStar C Λ D Wset (gradient τ θ₀) = linearMinimaxAlphaStar Λ D τ θ₀ := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  have hWset_feas := isFeasibleWeightSet_admissible hD hWset
  rw [alphaStar_eq_sInf, linearMinimaxAlphaStar_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨d', hd', W', hW', h⟩ ↦ ⟨d', hd', linearEstimatorWeights (Λ d'.experiments) W'
    (gradient τ θ₀), linearEstimatorWeights_transpose_mulVec (hWset_feas.1 d' hd' W' hW') _, h⟩,
    fun ⟨d', hd', a', ha', h⟩ ↦ ?_⟩
  obtain ⟨W', hW'_adm, hW'_eq⟩ := exists_admissibleWeightMatrix_eq (hprop d' hd').2.2.2.1 hω ha'
  exact ⟨d', hd', W', by rw [hWset d' hd']; exact hW'_adm, by rw [hW'_eq, h]⟩

private lemma betaStar_admissible_eq {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (hWset : ∀ d ∈ D, Wset d = { W | IsAdmissibleWeightMatrix (Λ d.experiments) W }) :
    betaStar C Λ D Wset (gradient τ θ₀) = linearMinimaxBetaStar Λ D C τ θ₀ := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  have hWset_feas := isFeasibleWeightSet_admissible hD hWset
  rw [betaStar_def, linearMinimaxBetaStar_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨d', hd', W', hW', h⟩ ↦ ⟨d', hd', linearEstimatorWeights (Λ d'.experiments) W'
    (gradient τ θ₀), linearEstimatorWeights_transpose_mulVec (hWset_feas.1 d' hd' W' hW') _, h⟩,
    fun ⟨d', hd', a', ha', h⟩ ↦ ?_⟩
  obtain ⟨W', hW'_adm, hW'_eq⟩ := exists_admissibleWeightMatrix_eq (hprop d' hd').2.2.2.1 hω ha'
  exact ⟨d', hd', W', by rw [hWset d' hd']; exact hW'_adm, by rw [hW'_eq, h]⟩

/-- Unconstrained-weight specialization: when `\mathcal{W}(d)` consists of all admissible
weighting matrices for `\Lambda_{\mathcal{E}}`, the linear minimax surrogate upper bound in
`adaptiveRegret_sandwiched` coincides with
`\inf_{W \in \mathcal{W}(d)} \mathcal{R}^{\mathrm{MSE}}(d, W)`. -/
theorem unconstrained_linear_minimax_regret_eq
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (hWset : ∀ d ∈ D, Wset d = { W | IsAdmissibleWeightMatrix (Λ d.experiments) W })
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    (⨅ a : { a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) //
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp },
      max (regretRatio (alphaVar d.cov a.1) (linearMinimaxAlphaStar Λ D τ θ₀))
        (regretRatio (betaSens C a.1) (linearMinimaxBetaStar Λ D C τ θ₀))) =
      ⨅ (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) (_ : W ∈ Wset d),
        mseProportionalRegret C Λ D Wset (gradient τ θ₀) d W := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  have hWset_feas := isFeasibleWeightSet_admissible hD hWset
  have hα_eq := alphaStar_admissible_eq hD C τ θ₀ hω Wset hWset
  have hβ_eq := betaStar_admissible_eq hD C τ θ₀ hω Wset hWset; refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun W hW ↦ ?_
    have hmse := mseProportionalRegret_eq_max C hD hWset_feas hω hd hW; rw [hα_eq, hβ_eq] at hmse
    refine le_trans ?_ hmse.symm.le
    exact iInf_le (fun a : { a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) //
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp } ↦
      max (regretRatio (alphaVar d.cov a.1) (linearMinimaxAlphaStar Λ D τ θ₀))
        (regretRatio (betaSens C a.1) (linearMinimaxBetaStar Λ D C τ θ₀)))
      ⟨linearEstimatorWeights (Λ d.experiments) W (gradient τ θ₀),
        linearEstimatorWeights_transpose_mulVec (hWset_feas.1 d hd W hW) _⟩
  · refine le_iInf fun a ↦ ?_
    obtain ⟨W, hW_adm, hW_eq⟩ := exists_admissibleWeightMatrix_eq (hprop d hd).2.2.2.1 hω a.2
    have hW_mem : W ∈ Wset d := by rw [hWset d hd]; exact hW_adm
    have hmse := mseProportionalRegret_eq_max C hD hWset_feas hω hd hW_mem
    refine (iInf₂_le W hW_mem).trans ?_; rw [hmse, hW_eq, hα_eq, hβ_eq]

/-- Combined adaptive regret sandwich with the unconstrained linear estimator infimum. -/
theorem adaptiveRegret_sandwiched_unconstrained
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (hWset : ∀ d ∈ D, Wset d = { W | IsAdmissibleWeightMatrix (Λ d.experiments) W })
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    audienceRegret Λ D C τ θ₀ d ≤ adaptiveRegret Λ D C τ θ₀ d ∧ adaptiveRegret Λ D C τ θ₀ d ≤
        ⨅ (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) (_ : W ∈ Wset d),
          mseProportionalRegret C Λ D Wset (gradient τ θ₀) d W := by
  obtain ⟨h1, h2⟩ := adaptiveRegret_sandwiched hD C τ θ₀ hd
  rw [unconstrained_linear_minimax_regret_eq hD C τ θ₀ hω Wset hWset hd] at h2; exact ⟨h1, h2⟩

end AdaptiveRegret

/-! ### Section 5.5: Local asymptotics, Taylor remainders, and covariance drift -/

section LocalAsymptotics

variable {p_o p p_e : ℕ}

private lemma fderiv_comp_continuousLinearMap {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → F} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (φ : F →L[ℝ] G) :
    fderiv ℝ (fderiv ℝ (fun y ↦ φ (g y))) z =
      (ContinuousLinearMap.compL ℝ E F G φ).comp (fderiv ℝ (fderiv ℝ g) z) := by
  have hev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 g y := hg.eventually (by norm_num)
  have hf_eq : fderiv ℝ (fun y ↦ φ (g y)) =ᶠ[𝓝 z] fun y ↦ φ.comp (fderiv ℝ g y) := by
    filter_upwards [hev] with y hy
    exact (φ.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [Filter.EventuallyEq.fderiv_eq hf_eq]
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.compL ℝ E F G φ).hasFDerivAt.comp z hg'.hasFDerivAt).fderiv

private lemma taylor_second_order_bound_normed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin p) → F} {s : Set (EuclideanSpace ℝ (Fin p))} (hs : Convex ℝ s)
    {θ₀ θ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ s) (hθ : θ ∈ s)
    (hg : ∀ z ∈ s, ContDiffAt ℝ 2 g z) {M : ℝ} (hM : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M) :
    ‖g θ - g θ₀ - fderiv ℝ g θ₀ (θ - θ₀)‖ ≤ (M / 2) * ‖θ - θ₀‖ ^ 2 := by
  set v : F := g θ - g θ₀ - fderiv ℝ g θ₀ (θ - θ₀); by_cases hv : v = 0
  · have hM_nn : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ g) θ₀)) (hM θ₀ hθ₀)
    rw [hv, norm_zero]; positivity
  · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
    let h : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ φ (g z)
    let f : ℝ → ℝ := fun t ↦ h (θ₀ + t • (θ - θ₀))
    have hh : ∀ z ∈ s, ContDiffAt ℝ 2 h z := fun z hz ↦ φ.contDiff.contDiffAt.comp z (hg z hz)
    have hf_smooth : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 f t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact (hh _ (hs.add_smul_sub_mem hθ₀ hθ ht)).comp (f := fun u : ℝ ↦ θ₀ + u • (θ - θ₀)) t
        ((contDiffAt_const (𝕜 := ℝ) (c := θ₀)).add
          ((contDiffAt_id (𝕜 := ℝ)).smul (contDiffAt_const (𝕜 := ℝ) (c := θ - θ₀))))
    have hf_bound : ∀ t ∈ uIoo (0 : ℝ) 1, |iteratedDeriv 2 f t| ≤ M * ‖θ - θ₀‖ ^ 2 := by
      intro t ht; rw [uIoo_of_le zero_le_one] at ht
      have hmem : θ₀ + t • (θ - θ₀) ∈ s := hs.add_smul_sub_mem hθ₀ hθ (Ioo_subset_Icc_self ht)
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        (hh _ hmem).deriv_deriv_comp_add_smul, fderiv_comp_continuousLinearMap (hg _ hmem) φ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
      calc |φ (fderiv ℝ (fderiv ℝ g) (θ₀ + t • (θ - θ₀)) (θ - θ₀) (θ - θ₀))|
            ≤ ‖φ‖ * ‖fderiv ℝ (fderiv ℝ g) (θ₀ + t • (θ - θ₀)) (θ - θ₀) (θ - θ₀)‖ := φ.le_opNorm _
        _ ≤ M * ‖θ - θ₀‖ * ‖θ - θ₀‖ := by
              rw [hφ_norm, one_mul]
              exact ((fderiv ℝ (fderiv ℝ g) (θ₀ + t • (θ - θ₀))).le_opNorm₂ _ _).trans
                (by gcongr; exact hM _ hmem)
        _ = M * ‖θ - θ₀‖ ^ 2 := by ring
    have htaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hf_smooth hf_bound
    have hderiv0 : deriv f 0 = φ (fderiv ℝ g θ₀ (θ - θ₀)) := by
      have hd := (by simpa using (hh θ₀ hθ₀).differentiableAt (by norm_num) :
        DifferentiableAt ℝ h (θ₀ + (0 : ℝ) • (θ - θ₀))).deriv_comp_add_smul
      simp only [zero_smul, add_zero] at hd; rw [hd]
      have hfd : fderiv ℝ h θ₀ = φ.comp (fderiv ℝ g θ₀) :=
        (φ.hasFDerivAt.comp θ₀ ((hg θ₀ hθ₀).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      change (fderiv ℝ h θ₀) (θ - θ₀) = φ ((fderiv ℝ g θ₀) (θ - θ₀)); rw [hfd]; rfl
    have hpoly : taylorWithinEval f 1 univ 0 1 = φ (g θ₀) + φ (fderiv ℝ g θ₀ (θ - θ₀)) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        iteratedDeriv_one]; simp [f, h, hderiv0]
    have hval : f 1 - taylorWithinEval f 1 univ 0 1 = ‖v‖ := by
      rw [show f 1 = φ (g θ) by simp [f, h], hpoly, ← map_add, ← map_sub, sub_add_eq_sub_sub]
      exact hφ_val
    rw [hval, abs_of_nonneg (norm_nonneg v)] at htaylor; exact htaylor.trans_eq (by norm_num; ring)

/-- Second-order Taylor remainder bound on a convex set: if `\tau` is twice continuously
differentiable at every point of a convex set `s` and the operator norm of its second Fréchet
derivative is bounded by `M` on `s`, then
`|\tau(\theta) - \tau_L(\theta)| \le \frac{M}{2} \|\theta - \theta_0\|^2`
for all `\theta_0, \theta \in s`. -/
theorem taylor_second_order_bound {τ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin p))} (hs : Convex ℝ s)
    {θ₀ θ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ s) (hθ : θ ∈ s)
    (hτ : ∀ z ∈ s, ContDiffAt ℝ 2 τ z) {M : ℝ} (hM : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ τ) z‖ ≤ M) :
    |τ θ - linearizedTarget τ θ₀ θ| ≤ (M / 2) * ‖θ - θ₀‖ ^ 2 := by
  have h := taylor_second_order_bound_normed hs hθ₀ hθ hτ hM
  have hgrad : fderiv ℝ τ θ₀ (θ - θ₀) = ⟪gradient τ θ₀, θ - θ₀⟫ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [Real.norm_eq_abs, hgrad] at h; refine h.trans_eq' ?_; rw [linearizedTarget_def]; ring_nf

/-- Local second-order Taylor remainder bound on an open ball around `\theta_0` when `\tau` is
`C^2` at `\theta_0`. -/
lemma exists_ball_taylor_second_order_bound
    {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hτ : ContDiffAt ℝ 2 τ θ₀) :
    ∃ r > 0, ∃ M ≥ 0, ∀ θ ∈ Metric.ball θ₀ r,
      |τ θ - linearizedTarget τ θ₀ θ| ≤ (M / 2) * ‖θ - θ₀‖ ^ 2 := by
  have hcont := ((hτ.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  have hcont' : @ContinuousAt (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
      (@UniformSpace.toTopologicalSpace (EuclideanSpace ℝ (Fin p))
        (@PseudoMetricSpace.toUniformSpace _ SeminormedAddGroup.toPseudoMetricSpace))
      (@UniformSpace.toTopologicalSpace
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
        (@PseudoMetricSpace.toUniformSpace _ SeminormedAddGroup.toPseudoMetricSpace))
      (fderiv ℝ (fderiv ℝ τ)) θ₀ := hcont
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ τ) θ₀‖ + 1; have hM_nn : 0 ≤ M := by positivity
  have hev : ∀ᶠ z in 𝓝 θ₀, ContDiffAt ℝ 2 τ z ∧ ‖fderiv ℝ (fderiv ℝ τ) z‖ ≤ M := by
    refine (hτ.eventually (by norm_num)).and ?_
    filter_upwards [hcont'.norm (Metric.ball_mem_nhds _ zero_lt_one)] with z hz
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hz; linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨r, hr, M, hM_nn, fun θ hθ ↦ taylor_second_order_bound (convex_ball θ₀ r)
    (Metric.mem_ball_self hr) hθ (fun z hz ↦ (hball z hz).1) (fun z hz ↦ (hball z hz).2)⟩

/-- Asymptotic negligibility of the second-order Taylor remainder at the `\sqrt{n}` scale:
if `\tau` is twice continuously differentiable at `\theta_0` and
`\sqrt{n} \|\theta_n - \theta_0\|^2 \to 0`, then
`\sqrt{n} |\tau(\theta_n) - \tau_L(\theta_n)| \to 0`. -/
theorem tendsto_sqrt_mul_taylor_remainder_zero
    {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hτ : ContDiffAt ℝ 2 τ θ₀) {θSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    (hrate : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ‖θSeq n - θ₀‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * |τ (θSeq n) - linearizedTarget τ θ₀ (θSeq n)|)
      atTop (𝓝 0) := by
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖θSeq n - θ₀‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.2 ⟨1, fun n hn ↦
        le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.2 (by exact_mod_cast hn))⟩)
  have hθ_tend : Tendsto θSeq atTop (𝓝 θ₀) := tendsto_iff_norm_sub_tendsto_zero.2 (by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend)
  obtain ⟨r, hr, M, hM_nn, hbound⟩ := exists_ball_taylor_second_order_bound hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hrate.const_mul (M / 2)).trans_eq (by simp))
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) ?_
  filter_upwards [hθ_tend (Metric.ball_mem_nhds θ₀ hr)] with n hn
  calc √(n : ℝ) * |τ (θSeq n) - linearizedTarget τ θ₀ (θSeq n)|
        ≤ √(n : ℝ) * ((M / 2) * ‖θSeq n - θ₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound (θSeq n) hn) (Real.sqrt_nonneg _)
    _ = (M / 2) * (√(n : ℝ) * ‖θSeq n - θ₀‖ ^ 2) := by ring

/-- Direct-parameter bias equivalence: when `g^{\mathrm{obs}}(\theta) = \theta` and
`b_n = \theta_0 - \theta_n`, the `\sqrt{n}`-remainder condition
`\sqrt{n} \|\theta_n - \theta_0\|^2 \to 0` is equivalent to `\sqrt{n} \|b_n\|^2 \to 0`. -/
theorem direct_parameter_bias_rate_iff
    {θ₀ : EuclideanSpace ℝ (Fin p)} {θSeq bSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    (hb : ∀ n : ℕ, bSeq n = θ₀ - θSeq n) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ‖θSeq n - θ₀‖ ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * ‖bSeq n‖ ^ 2) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ √(n : ℝ) * ‖θSeq n - θ₀‖ ^ 2) = fun n : ℕ ↦ √(n : ℝ) * ‖bSeq n‖ ^ 2 from by
    ext n; rw [hb n, norm_sub_rev]]

/-- Under direct-parameter observational bias `b_n = \theta_0 - \theta_n` satisfying
`\sqrt{n} \|b_n\|^2 \to 0`, the `\sqrt{n}`-scaled Taylor remainder of `\tau` vanishes. -/
theorem tendsto_sqrt_mul_taylor_remainder_of_direct_bias
    {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hτ : ContDiffAt ℝ 2 τ θ₀) {θSeq bSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    (hb : ∀ n : ℕ, bSeq n = θ₀ - θSeq n)
    (hrate : Tendsto (fun n : ℕ ↦ √(n : ℝ) * ‖bSeq n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * |τ (θSeq n) - linearizedTarget τ θ₀ (θSeq n)|) atTop (𝓝 0) :=
  tendsto_sqrt_mul_taylor_remainder_zero hτ ((direct_parameter_bias_rate_iff hb).2 hrate)

/-- Second-order Taylor remainder bound for recentered GMM moment maps: if
`g : \mathbb{R}^p \to \mathbb{R}^{p_o + |\mathcal{E}|}` is `C^2` on a convex set `s` with second
derivative norm bounded by `M_g`, and
`\mathbb{E}[\bar{G}] = g(\theta) + (b, 0_{|\mathcal{E}|})^\top`,
then
`\|\mathbb{E}[\tilde{S}] - Dg(\theta_0)\theta - (b, 0_{|\mathcal{E}|})^\top\| \le
\frac{M_g}{2} \|\theta - \theta_0\|^2`. -/
theorem gmm_moment_taylor_remainder_bound {E : Finset (Fin p_e)}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p_o ⊕ E)}
    {s : Set (EuclideanSpace ℝ (Fin p))} (hs : Convex ℝ s)
    {θ₀ θ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ s) (hθ : θ ∈ s)
    (hg : ∀ z ∈ s, ContDiffAt ℝ 2 g z) {M_g : ℝ} (hM : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M_g)
    (b : EuclideanSpace ℝ (Fin p_o)) :
    ‖(g θ + embedBias E b - g θ₀ + fderiv ℝ g θ₀ θ₀) -
      (fderiv ℝ g θ₀ θ + embedBias E b)‖ ≤ (M_g / 2) * ‖θ - θ₀‖ ^ 2 := by
  rw [show (g θ + embedBias E b - g θ₀ + fderiv ℝ g θ₀ θ₀) - (fderiv ℝ g θ₀ θ + embedBias E b) =
      g θ - g θ₀ - fderiv ℝ g θ₀ (θ - θ₀) from by rw [map_sub]; abel]
  exact taylor_second_order_bound_normed hs hθ₀ hθ hg hM

/-- Vanishing of local observational bias `b_n = n^{-1/2} \delta_n` when
`\|\delta_n\| = o(n^{1/4})`. -/
lemma tendsto_localBias_zero {δSeq : ℕ → EuclideanSpace ℝ (Fin p_o)}
    (hδ : Tendsto (fun n : ℕ ↦ ‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2)) • δSeq n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hexp : (n : ℝ) ^ (-(1 : ℝ) / 2) =
      ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
  have hinv_le : ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge (by norm_num))
  have hdiv_nn : 0 ≤ ‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4) :=
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg hn_pos.le _)
  calc (n : ℝ) ^ (-(1 : ℝ) / 2) * ‖δSeq n‖
        = (‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4)) * ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by rw [hexp]; ring
    _ ≤ (‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4)) * 1 := mul_le_mul_of_nonneg_left hinv_le hdiv_nn
    _ = ‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4) := mul_one _

/-- Asymptotic variance drift under local parameter and bias perturbations: if
`\Sigma_{\mathcal{E}}(\theta, b)` is continuous at `(\theta_0, 0)`, `\theta_n \to \theta_0`,
and `b_n = n^{-1/2} \delta_n` with `\|\delta_n\| = o(n^{1/4})`, then
`\Sigma_{\mathcal{E}}(\theta_n, b_n) - \Sigma_{\mathcal{E}}(\theta_0, 0) \to 0`. -/
theorem tendsto_asymptoticCov_drift {E : Finset (Fin p_e)}
    {covMap : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) →
      Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hcov : ContinuousAt covMap (θ₀, 0))
    {θSeq : ℕ → EuclideanSpace ℝ (Fin p)} (hθ : Tendsto θSeq atTop (𝓝 θ₀))
    {δSeq : ℕ → EuclideanSpace ℝ (Fin p_o)}
    (hδ : Tendsto (fun n : ℕ ↦ ‖δSeq n‖ / (n : ℝ) ^ ((1 : ℝ) / 4)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      covMap (θSeq n, ((n : ℝ) ^ (-(1 : ℝ) / 2)) • δSeq n) - covMap (θ₀, 0)) atTop (𝓝 0) := by
  simpa using (hcov.tendsto.comp (hθ.prodMk_nhds (tendsto_localBias_zero hδ))).sub_const
    (covMap (θ₀, 0))

private lemma tendstoInMeasure_continuousAt_const {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {X : ℕ → Ω → E₁} {x₀ : E₁} (hX : TendstoInMeasure P X atTop (fun _ ↦ x₀))
    {f : E₁ → E₂} (hf : ContinuousAt f x₀) :
    TendstoInMeasure P (fun n ω ↦ f (X n ω)) atTop (fun _ ↦ f x₀) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX δ hδ)
    (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun n ↦ measure_mono fun ω hω ↦ ?_)
  by_contra hlt; rw [mem_ofPred_eq, not_le] at hlt; rw [mem_ofPred_eq] at hω
  exact absurd (hball hlt) (not_lt_of_ge hω)

private lemma continuous_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι ℝ ↦ A.toEuclideanLin.toContinuousLinearMap) := by
  rw [continuous_iff_continuousAt]; intro A; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let N : ℝ := (Fintype.card ι : ℝ) + 1; have hN : 0 < N := by positivity
  have hev : ∀ᶠ B : Matrix ι ι ℝ in 𝓝 A, ∀ i j, |B i j - A i j| ≤ ε / (2 * N) :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
      filter_upwards [(continuous_apply_apply i j).continuousAt
        (Metric.closedBall_mem_nhds (A i j) (by positivity : 0 < ε / (2 * N)))] with B hB
      change B i j ∈ Metric.closedBall (A i j) (ε / (2 * N)) at hB
      rw [Metric.mem_closedBall, Real.dist_eq] at hB; exact hB
  refine hev.mono fun B hball ↦ ?_
  rw [dist_eq_norm,
    show B.toEuclideanLin.toContinuousLinearMap - A.toEuclideanLin.toContinuousLinearMap =
      (B - A).toEuclideanLin.toContinuousLinearMap from by ext x i; simp [Matrix.toLpLin_apply]]
  have hop : ‖(B - A).toEuclideanLin.toContinuousLinearMap‖ ≤
      (Fintype.card ι : ℝ) * (ε / (2 * N)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ i : ι, ((B - A).toEuclideanLin x i) ^ 2 ≤
        (Fintype.card ι : ℝ) * (ε / (2 * N)) ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
      simp only [Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.sub_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : ι ↦ B i j - A i j) (fun j : ι ↦ x j)
      have hsum_le : ∑ j : ι, (B i j - A i j) ^ 2 ≤ (Fintype.card ι : ℝ) * (ε / (2 * N)) ^ 2 :=
        (Finset.sum_le_sum fun j _ ↦
          sq_abs (B i j - A i j) ▸ pow_le_pow_left₀ (abs_nonneg _) (hball i j) 2).trans_eq (by simp)
      rw [← EuclideanSpace.real_norm_sq_eq x] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _))
    calc ∑ i : ι, ((B - A).toEuclideanLin x i) ^ 2
          ≤ ∑ _ : ι, (Fintype.card ι : ℝ) * (ε / (2 * N)) ^ 2 * ‖x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((Fintype.card ι : ℝ) * (ε / (2 * N)) * ‖x‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hlt : (Fintype.card ι : ℝ) * (ε / (2 * N)) < ε := by
    calc (Fintype.card ι : ℝ) * (ε / (2 * N)) = ((Fintype.card ι : ℝ) / N) * (ε / 2) := by
            field_simp
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one hN).2 (lt_add_one _).le) (by positivity)
      _ < ε := by rw [one_mul]; exact half_lt_self hε
  exact hop.trans_lt hlt

/-- Entrywise plug-in consistency in probability: if `\widehat{\theta}_n \to_p \theta_0` and
`\Sigma_{\mathcal{E}}(\theta, b)` is continuous at `(\theta_0, 0)`, then every entry
`\Sigma_{\mathcal{E}}(\widehat{\theta}_n, 0)_{i, j} \to_p
\Sigma_{\mathcal{E}}(\theta_0, 0)_{i, j}`. -/
theorem tendstoInMeasure_asymptoticCov_plugin_matrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : Finset (Fin p_e)}
    {covMap : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) →
      Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hcov : ContinuousAt covMap (θ₀, 0))
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθHat : TendstoInMeasure P θHat atTop (fun _ ↦ θ₀)) (i j : Fin p_o ⊕ E) :
    TendstoInMeasure P (fun n ω ↦ covMap (θHat n ω, 0) i j) atTop (fun _ ↦ covMap (θ₀, 0) i j) :=
  tendstoInMeasure_continuousAt_const hθHat ((continuous_apply_apply i j).continuousAt.comp
      (hcov.comp (f := fun θ : EuclideanSpace ℝ (Fin p) ↦ (θ, (0 : EuclideanSpace ℝ (Fin p_o))))
        (continuousAt_id.prodMk continuousAt_const)))

/-- Plug-in asymptotic covariance consistency in probability (operator norm): if
`\widehat{\theta}_n \to_p \theta_0` and `\Sigma_{\mathcal{E}}(\theta, b)` is continuous at
`(\theta_0, 0)`, then
`\|\Sigma_{\mathcal{E}}(\widehat{\theta}_n, 0) - \Sigma_{\mathcal{E}}(\theta_0, 0)\|_{\mathrm{op}} =
o_p(1)`. -/
theorem tendstoInMeasure_asymptoticCov_plugin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : Finset (Fin p_e)}
    {covMap : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p_o) →
      Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hcov : ContinuousAt covMap (θ₀, 0))
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθHat : TendstoInMeasure P θHat atTop (fun _ ↦ θ₀)) :
    TendstoInMeasure P
      (fun n ω ↦ (covMap (θHat n ω, 0) - covMap (θ₀, 0)).toEuclideanLin.toContinuousLinearMap)
      atTop (fun _ ↦ 0) := by
  have h1 : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin p) ↦ covMap (θ, 0)) θ₀ :=
    hcov.comp (f := fun θ : EuclideanSpace ℝ (Fin p) ↦
      (θ, (0 : EuclideanSpace ℝ (Fin p_o)))) (continuousAt_id.prodMk continuousAt_const)
  have hcont : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin p) ↦
        (covMap (θ, 0) - covMap (θ₀, 0)).toEuclideanLin.toContinuousLinearMap) θ₀ :=
    continuous_toEuclideanCLM.continuousAt.comp (h1.sub continuousAt_const)
  simpa using tendstoInMeasure_continuousAt_const hθHat hcont

end LocalAsymptotics

end Papers.arxiv_2510_23434
