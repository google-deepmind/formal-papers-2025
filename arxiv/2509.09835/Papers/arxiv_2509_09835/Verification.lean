module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09835.Formulation
public import Papers.arxiv_2509_09835.HJBExistence
public import Papers.arxiv_2509_09835.HJBSolution
public import Papers.arxiv_2509_09835.ReflectedPerformance
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.CagladVariation
import PaperLib.Probability.StochasticCalculus.ItoFormula.Caglad
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2509_09835.ComparativeStatics
import Papers.arxiv_2509_09835.Examples
import Papers.arxiv_2509_09835.SturmLiouville
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

/-!
# Verification Theorem (Section 4, Theorem 4)

Lean 4 formalization of Theorem 4 (eq. (52)) from Section 4
of Gwee and Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*
(`arXiv:2509.09835v1`), under standard Lean axioms.

## Main declarations

- `optimalControlStar`, `optimalDriverStar`, `optimalStateStar`: optimal two-barrier reflected
  control $\xi^\star = \xi^{\alpha_\star(\theta), \beta_\star(\theta)}$, continuous driver
  $Y^\star$, and reflected state process $X^\star$.
- `isAdmissibleControl_optimalControlStar`, `performanceIndex_optimalControlStar`,
  `optimalControlStar_properties`: admissibility $\xi^\star \in \mathcal{A}$, attainment
  $J_x(\theta, \xi^\star) = \lambda_\star(\theta)$, and initial-jump/reflection structure.
- `lambdaStar_le_performanceIndex`: global verification lower bound
  $\lambda_\star(\theta) \le J_x(\theta, \xi)$ for all $\xi \in \mathcal{A}$, without requiring
  null-completeness of $\mathcal{F}_0$.
- `verification_main_theorem`: Theorem 4 establishing
  $\inf_{\xi \in \mathcal{A}} J_x(\theta, \xi) = J_x(\theta, \xi^\star) = \lambda_\star(\theta)
  > 0$.
- `example3_verification_witness`: concrete non-vacuity witness on `SingleWienerSpace` with
  Example 3 ($b = 0$, $\sigma = 1$, $h(y) = c y^2$, $k_+ = k_- = K$).

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`), Section 4:
  - Theorem 4 (eq. (52)): `optimalControlStar`,
    `optimalStateStar`, `isAdmissibleControl_optimalControlStar`,
    `performanceIndex_optimalControlStar`, `optimalControlStar_properties`,
    `lambdaStar_le_performanceIndex`, `verification_main_theorem`.

## Formalization Notes

- In the proof of Theorem 4 (`GweeZervos.tex` L1403 vs. L1430), the paper writes $w(X_{T+})$ in the
  initial Itô–Tanaka inequality and then switches to $w(X_T)$ inside the exponential expectation
  before applying Definition 1 (eq. (8), which constrains $|X_T|$ rather than
  $|X_{T+}|$). Applying the pre-jump $C^2$ Itô formula (`itoTanaka_totalCost_contDiff_lt_indist`)
  together with $k_\pm \ge 0$ leaves $w(X_T)$ directly on the left-hand side and handles the
  terminal jump cost at $t = T$ via nonnegativity.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Optimal Reflected Control $\xi^\star$ and Attainment -/

section OptimalControlStar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {P : Measure Ω}

/-- Optimal two-barrier reflected control
$\xi^\star = \xi^{\alpha_\star(\theta), \beta_\star(\theta)}$ from Theorem 4. -/
@[nolint defsWithUnderscore]
noncomputable def optimalControlStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  reflectedControl hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x

/-- Optimal continuous Itô driver $Y^\star = Y^{\alpha_\star(\theta), \beta_\star(\theta)}$
associated with `optimalControlStar`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalDriverStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  reflectedDriver hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x

/-- Optimal reflected state process $X^\star = X^{\alpha_\star(\theta), \beta_\star(\theta)}$
associated with `optimalControlStar`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalStateStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  reflectedState hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x

theorem optimalControlStar_def
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    optimalControlStar hW hcW h1 h2 hθ x =
      reflectedControl hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x := by rfl

@[simp, grind =]
theorem optimalControlStar_apply
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalControlStar hW hcW h1 h2 hθ x t ω =
      reflectedControl hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x t ω := by rfl

theorem optimalDriverStar_def
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    optimalDriverStar hW hcW h1 h2 hθ x =
      reflectedDriver hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x := by rfl

@[simp, grind =]
theorem optimalDriverStar_apply
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalDriverStar hW hcW h1 h2 hθ x t ω =
      reflectedDriver hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x t ω := by rfl

theorem optimalStateStar_def
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    optimalStateStar hW hcW h1 h2 hθ x =
      reflectedState hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x := by rfl

@[simp, grind =]
theorem optimalStateStar_apply
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalStateStar hW hcW h1 h2 hθ x t ω =
      reflectedState hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x t ω := by rfl

theorem isCagladBVZero_optimalControlStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (ω : Ω) :
    IsCagladBVZero (fun t ↦ optimalControlStar hW hcW h1 h2 hθ x t ω) := by
  have heq : (fun t ↦ optimalControlStar hW hcW h1 h2 hθ x t ω) =
      fun t ↦ reflectedControl hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x t ω :=
    funext fun t ↦ optimalControlStar_apply hW hcW h1 h2 hθ x t ω
  rw [heq]
  exact isCagladBVZero_reflectedControl hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x ω

theorem isControlledState_optimalControlStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    IsControlledState hW b σ x (optimalControlStar hW hcW h1 h2 hθ x)
      (optimalDriverStar hW hcW h1 h2 hθ x) (optimalStateStar hW hcW h1 h2 hθ x) :=
  isControlledState_reflectedControl hW hcW hnull h1 (alphaStar_lt_betaStar h1 h2 hθ) x

/-- Admissibility $\xi^\star \in \mathcal{A}$ of the optimal reflected control. -/
theorem isAdmissibleControl_optimalControlStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    IsAdmissibleControl hW b σ x (optimalControlStar hW hcW h1 h2 hθ x) :=
  isAdmissibleControl_reflectedControl hW hcW hnull h1 (alphaStar_lt_betaStar h1 h2 hθ) x

/-- Exact attainment $J_x(\theta, \xi^\star) = \lambda_\star(\theta)$ from Lemma 2 evaluated at
$(\alpha_\star(\theta), \beta_\star(\theta))$. -/
theorem performanceIndex_optimalControlStar
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    performanceIndex hW b σ h kPos kNeg x θ (optimalControlStar hW hcW h1 h2 hθ x)
        (isAdmissibleControl_optimalControlStar hW hcW hnull h1 h2 hθ x) =
      (lambdaStar b σ h kPos kNeg θ : EReal) := by
  have hperf := (performanceIndex_reflectedControl_eq hW hcW hnull h1 h2
    (alphaStar_lt_betaStar h1 h2 hθ) hθ x).1
  simpa only [optimalControlStar, lambdaStar_apply] using hperf

/-- Pathwise characterization of $\xi^\star$ and $X^\star$ in Theorem 4: initial jumps
$\Delta^{+,+}\xi^\star_0 = (\alpha_\star(\theta) - x)^+$ and
$\Delta^{+,-}\xi^\star_0 = (x - \beta_\star(\theta))^+$, continuity for $t > 0$, confinement of
$X^\star_t$ to $[\alpha_\star(\theta), \beta_\star(\theta)]$, and boundary support of
$\mathrm{d}(\xi^{\star, \pm})^{\mathrm{c}}$. -/
theorem optimalControlStar_properties
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    let α := alphaStar b σ h kPos kNeg θ
    let β := betaStar b σ h kPos kNeg θ
    let ξStar := optimalControlStar hW hcW h1 h2 hθ x
    let XStar := optimalStateStar hW hcW h1 h2 hθ x
    (∀ᵐ ω ∂P, cagladJumpPos (fun t ↦ ξStar t ω) 0 = max 0 (α - x)) ∧
      (∀ᵐ ω ∂P, cagladJumpNeg (fun t ↦ ξStar t ω) 0 = max 0 (x - β)) ∧
      (∀ ω (t : ℝ≥0), 0 < t → cagladJump (fun s ↦ ξStar s ω) t = 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → XStar t ω ∈ Icc α β) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(cagladContPosStieltjes (fun t ↦ ξStar t ω)
        (isCagladBVZero_optimalControlStar hW hcW h1 h2 hθ x ω)).measure,
        XStar s ω = α) ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(cagladContNegStieltjes (fun t ↦ ξStar t ω)
        (isCagladBVZero_optimalControlStar hW hcW h1 h2 hθ x ω)).measure,
        XStar s ω = β) := by
  refine ⟨reflectedJumpPos_zero hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x,
    reflectedJumpNeg_zero hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x,
    fun ω _ ht ↦ reflectedJump_of_pos hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x ω ht,
    reflectedState_ae_mem_Icc_of_pos hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x,
    (ae_cagladContPos_support_reflectedState hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x).mono
      fun ω hω ↦ ?_,
    (ae_cagladContNeg_support_reflectedState hW hcW h1 (alphaStar_lt_betaStar h1 h2 hθ) x).mono
      fun ω hω ↦ ?_⟩ <;>
  · convert hω <;> exact rfl

end OptimalControlStar

/-! ### 2. Global Verification Lower Bound (`lambdaStar_le_performanceIndex`) -/

section VerificationLowerBound

private lemma erealLog_mul_le_add {a b : ℝ≥0∞} :
    erealLog (a * b) ≤ erealLog a + erealLog b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases eq_or_ne a ⊤ with rfl | hatop
  · have hnbot : erealLog b ≠ ⊥ := by
      rcases eq_or_ne b ⊤ with rfl | hbtop
      · simp
      · simp [erealLog_def, hb0, hbtop]
    rw [ENNReal.top_mul hb0, erealLog_top, EReal.top_add_of_ne_bot hnbot]
  rcases eq_or_ne b ⊤ with rfl | hbtop
  · have hnbot : erealLog a ≠ ⊥ := by
      simp [erealLog_def, ha0, hatop]
    rw [ENNReal.mul_top ha0, erealLog_top, EReal.add_top_of_ne_bot hnbot]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have habtop : a * b ≠ ⊤ := ENNReal.mul_ne_top hatop hbtop
  simp only [erealLog_def, hab0, habtop, ha0, hatop, hb0, hbtop, ↓reduceIte,
    ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos ha0 hatop).ne'
      (ENNReal.toReal_pos hb0 hbtop).ne', EReal.coe_add, le_rfl]

private lemma ereal_sub_le_of_le_add_coe {a b : ℝ} {z : EReal}
    (h : ((a : ℝ) : EReal) ≤ z + (b : EReal)) : ((a - b : ℝ) : EReal) ≤ z := by
  induction z with
  | bot =>
    exfalso
    rw [EReal.bot_add] at h
    exact EReal.coe_ne_bot a (le_antisymm h bot_le)
  | top => exact le_top
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma shifted_rate_le_lambdaStar_sub_eps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) {θ ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < θ) (x : ℝ) (ξ : ℝ≥0 → Ω → ℝ)
    (hξ : IsAdmissibleControl hW b σ x ξ) :
    ((lambdaStar b σ h kPos kNeg (θ - ε) : ℝ) : EReal) ≤
      performanceIndex hW b σ h kPos kNeg x θ ξ hξ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let θ' : ℝ := θ - ε
  have hθ' : 0 < θ' := sub_pos.mpr hε_lt
  have hθ : 0 < θ := hε_pos.trans hε_lt
  let w : ℝ → ℝ := optimalValue b σ h kPos kNeg θ'
  let lam' : ℝ := lambdaStar b σ h kPos kNeg θ'
  let X : ℝ≥0 → Ω → ℝ := admissibleState hξ
  obtain ⟨Y, hc⟩ := isControlledState_admissibleState hξ
  have hcW := hc.isItoProcess.ae_continuous_W
  have hw_c2 : ContDiff ℝ 2 w := contDiff_two_optimalValue h1 h2 hθ'
  have hw_c1 : ContDiff ℝ 1 w := hw_c2.of_le one_le_two
  have hsol : IsHJBSolution b σ h kPos kNeg θ' w lam' := isHJBSolution_optimalValue h1 h2 hθ'
  obtain ⟨K, hK_pos, hK⟩ := h2.exists_k_bound
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := h1.exists_sq_bound
  have hdw_bd : ∀ y : ℝ, |deriv w y| ≤ K := fun y ↦ by
    have hm := optimalValueDeriv_mem_Icc h1 h2 hθ' y
    rw [← deriv_optimalValue h1 h2 hθ'] at hm
    exact abs_le.mpr ⟨(neg_le_neg (hK y).2.1.le).trans hm.1, hm.2.trans (hK y).2.2.2.le⟩
  have hw_lin : ∀ y : ℝ, |w y| ≤ K * |y| := fun y ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hw_c2.differentiable two_ne_zero z))
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hdw_bd z) (mem_univ 0) (mem_univ y)
    dsimp only [w] at hmv
    rw [optimalValue_zero] at hmv
    simpa only [Real.norm_eq_abs, sub_zero] using hmv
  let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv w (X s ω) * σ (X s ω)
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ θ' * M s ω
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  have hM_loc : LocallyBrownianIntegrable ℱ P M := by
    have hloc := locallyBrownianIntegrable_comp_add_caglad_mul (hw_c1.continuous_deriv le_rfl)
      hc.isItoProcess.isStronglyPredictable_X hc.isItoProcess.ae_continuous_X
      hc.stronglyAdapted_control hc.isCagladBVZero hc.isItoProcess.locallyBrownianIntegrable_diff
    have hX_eq : ∀ s ω, admissibleState hξ s ω = Y s ω + ξ s ω :=
      fun s ω ↦ congrFun (congrFun hc.eq_add s) ω
    have hX_eq' : ∀ s ω, X s ω = Y s ω + ξ s ω := hX_eq
    simpa only [M, hX_eq, hX_eq'] using hloc
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hM_loc.const_mul θ'
  have hH_bd : ∀ s ω, |H s ω| ≤ θ' * K * Real.sqrt Cσ := fun s ω ↦ by
    dsimp only [H, M]
    rw [abs_mul, abs_mul, abs_of_pos hθ']
    have hσ_abs : |σ (X s ω)| ≤ Real.sqrt Cσ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hCσ (X s ω)).2.le
    calc θ' * (|deriv w (X s ω)| * |σ (X s ω)|)
        ≤ θ' * (K * Real.sqrt Cσ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hdw_bd (X s ω)) hσ_abs (abs_nonneg _) hK_pos.le) hθ'.le
      _ = θ' * K * Real.sqrt Cσ := by ring
  have hito := itoTanaka_totalCost_contDiff_lt_indist hc h2.continuous_h h2.continuous_kPos
    h2.continuous_kNeg hw_c2 θ' lam'
  have hloc_mul := hW.localItoIntegral_const_mul_indist hcW θ' hM_loc
  have hineq_ae : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      Real.exp (θ' * w x + θ' * lam' * (T : ℝ)) * Z T ω ≤
        Real.exp (θ' * totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω) *
          Real.exp (θ' * K * |X T ω|) := by
    filter_upwards [hito, hloc_mul] with ω hω hlm T
    have ht1 : 0 ≤ ∫ s in Ioc 0 T, ((1 / 2) * σ (X s ω) ^ 2 * deriv (deriv w) (X s ω) +
        (1 / 2) * θ' * (σ (X s ω) * deriv w (X s ω)) ^ 2 +
        b (X s ω) * deriv w (X s ω) + h (X s ω) - lam') ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hsol.pde_nonneg (X s ω)
    have ht2 : 0 ≤ ∫ s in Ioc 0 T, (kPos (X s ω) + deriv w (X s ω))
        ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by linarith [hsol.neg_kPos_le_deriv (X s ω)]
    have ht3 : 0 ≤ ∫ s in Ioc 0 T, (kNeg (X s ω) - deriv w (X s ω))
        ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure :=
      setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by linarith [hsol.deriv_le_kNeg (X s ω)]
    have ht4 : 0 ≤ ∑' s : ℝ≥0, if s < T then
        ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
          (kPos (X s ω + r) + deriv w (X s ω + r)) else 0 := by
      refine tsum_nonneg fun s ↦ ?_
      split_ifs
      · exact intervalIntegral.integral_nonneg (cagladJumpPos_nonneg _ s) fun r _ ↦ by
          linarith [hsol.neg_kPos_le_deriv (X s ω + r)]
      · exact le_rfl
    have ht5 : 0 ≤ ∑' s : ℝ≥0, if s < T then
        ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
          (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0 := by
      refine tsum_nonneg fun s ↦ ?_
      split_ifs
      · exact intervalIntegral.integral_nonneg (cagladJumpNeg_nonneg _ s) fun r _ ↦ by
          linarith [hsol.deriv_le_kNeg (X s ω - r)]
      · exact le_rfl
    have ht6 : 0 ≤ ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) T, kPos (X T ω + r) :=
      intervalIntegral.integral_nonneg (cagladJumpPos_nonneg _ T) fun r _ ↦
        (h2.kPos_pos (X T ω + r)).le
    have ht7 : 0 ≤ ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) T, kNeg (X T ω - r) :=
      intervalIntegral.integral_nonneg (cagladJumpNeg_nonneg _ T) fun r _ ↦
        (h2.kNeg_pos (X T ω - r)).le
    have hbase : lam' * (T : ℝ) + w x - (1 / 2) * θ' * itoQuadVar M T ω +
        hW.localItoIntegral M T ω ≤
        totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω + w (X T ω) := by
      have hωT := hω T
      dsimp only [M] at hωT ⊢
      linarith
    have hqv_mul : itoQuadVar H T ω = θ' ^ 2 * itoQuadVar M T ω := by
      simpa only [H] using congrFun (congrFun (itoQuadVar_const_mul θ' M) T) ω
    have hZ_log : hW.localItoIntegral H T ω - (1 / 2) * itoQuadVar H T ω =
        θ' * (hW.localItoIntegral M T ω - (1 / 2) * θ' * itoQuadVar M T ω) := by
      rw [hlm T, hqv_mul]; ring
    have hwX_le : w (X T ω) ≤ K * |X T ω| := (le_abs_self _).trans (hw_lin (X T ω))
    have hexp_arg : θ' * w x + θ' * lam' * (T : ℝ) +
        (hW.localItoIntegral H T ω - (1 / 2) * itoQuadVar H T ω) ≤
        θ' * totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω + θ' * K * |X T ω| := by
      rw [hZ_log]
      nlinarith [hbase, hwX_le]
    dsimp only [Z]
    rw [hW.stochasticExp_apply, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_arg
  let p : ℝ := θ / θ'
  let q : ℝ := θ / ε
  have hqp : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hε_pos).mpr (by linarith [hθ']), ?_⟩
    dsimp only [p, q, θ']
    field_simp [hθ.ne']
    ring
  have h_rate_le : ∀ T : ℝ≥0, 0 < T →
      ((lam' + w x / (T : ℝ) : ℝ) : EReal) ≤
        (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
            totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω)) ∂P) +
        (((θ' * q)⁻¹ : ℝ) : EReal) * (((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp ((q * θ' * K) * |X T ω|)) ∂P)) := by
    intro T hT
    have hnov := hW.martingale_stochasticExp_of_bdd_on_Ioc hcW hH_loc T
      (fun s _ ω ↦ hH_bd s ω)
    have hZ_int : Integrable (Z T) P := memLp_one_iff_integrable.mp (by
      simpa using (hnov.1 1 le_rfl).1)
    have hZ_lint : ∫⁻ ω, ENNReal.ofReal (Z T ω) ∂P = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hZ_int
        (.of_forall fun ω ↦ hW.stochasticExp_nonneg H T ω), hnov.2.2.2, ENNReal.ofReal_one]
    let u : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp ((q * θ' * K) * |X T ω|))
    let v : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (θ *
      totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω))
    let f : Ω → ℝ≥0∞ := fun ω ↦ u ω ^ q⁻¹
    let g : Ω → ℝ≥0∞ := fun ω ↦ v ω ^ p⁻¹
    have hu_meas : AEMeasurable u P := by
      have hX_meas : Measurable (X T) := (hc.stronglyAdapted_state T).mono (ℱ.le T) |>.measurable
      exact ((Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (continuous_abs.measurable.comp hX_meas))).ennreal_ofReal).aemeasurable
    have hf_meas : AEMeasurable f P := hu_meas.pow_const q⁻¹
    have hfg_rew : ∀ ω : Ω, (f * g) ω = ENNReal.ofReal
        (Real.exp (θ' * totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω) *
          Real.exp (θ' * K * |X T ω|)) := fun ω ↦ by
      have hθp : θ * p⁻¹ = θ' := by
        dsimp only [p]; field_simp [hθ.ne', hθ'.ne']
      have hθq : q * θ' * K * q⁻¹ = θ' * K := by
        have hq0 : q ≠ 0 := (div_pos hθ hε_pos).ne'
        field_simp [hq0]
      dsimp only [Pi.mul_apply, f, g, u, v]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ← Real.exp_mul, ← Real.exp_mul,
        show θ * totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω * p⁻¹ =
          θ' * totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω by
            rw [mul_right_comm, hθp],
        show q * θ' * K * |X T ω| * q⁻¹ = θ' * K * |X T ω| by
            rw [mul_right_comm (q * θ' * K), hθq],
        mul_comm]
    have hleft_le : ENNReal.ofReal (Real.exp (θ' * w x + θ' * lam' * (T : ℝ))) ≤
        ∫⁻ ω, (f * g) ω ∂P := by
      calc ENNReal.ofReal (Real.exp (θ' * w x + θ' * lam' * (T : ℝ)))
          = ENNReal.ofReal (Real.exp (θ' * w x + θ' * lam' * (T : ℝ))) *
              ∫⁻ ω, ENNReal.ofReal (Z T ω) ∂P := by rw [hZ_lint, mul_one]
        _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (θ' * w x + θ' * lam' * (T : ℝ)) * Z T ω) ∂P := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun ω ↦ ?_
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ ∫⁻ ω, (f * g) ω ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hineq_ae] with ω hω
            rw [hfg_rew ω]
            exact ENNReal.ofReal_le_ofReal (hω T)
    have hIu_ge : 1 ≤ ∫⁻ ω, u ω ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ ∫⁻ ω, u ω ∂P := lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    have hIv_ge : 1 ≤ ∫⁻ ω, v ω ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ ∫⁻ ω, v ω ∂P := lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ.le ?_))
            exact totalCost_nonneg h2.h_nonneg (fun y ↦ (hK y).1.le)
              (fun y ↦ (hK y).2.2.1.le) _ _ _ T ω
    have hfq_rew : ∫⁻ ω, f ω ^ q ∂P = ∫⁻ ω, u ω ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      dsimp only [f]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hθ hε_pos).ne', ENNReal.rpow_one]
    have hgp_rew : ∫⁻ ω, g ω ^ p ∂P = ∫⁻ ω, v ω ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      dsimp only [g]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (div_pos hθ hθ').ne', ENNReal.rpow_one]
    have hhol : ∫⁻ ω, (f * g) ω ∂P ≤ (∫⁻ ω, u ω ∂P) ^ q⁻¹ * (∫⁻ ω, v ω ∂P) ^ p⁻¹ := by
      by_cases hu_top : ∫⁻ ω, u ω ∂P = ⊤
      · have hvp_ne0 : (∫⁻ ω, v ω ∂P) ^ p⁻¹ ≠ 0 := by
          have : 1 ≤ (∫⁻ ω, v ω ∂P) ^ p⁻¹ := by
            simpa only [ENNReal.one_rpow] using
              ENNReal.rpow_le_rpow hIv_ge (inv_nonneg.mpr (div_pos hθ hθ').le)
          exact (zero_lt_one.trans_le this).ne'
        rw [hu_top, ENNReal.top_rpow_of_pos (inv_pos.mpr (div_pos hθ hε_pos)),
          ENNReal.top_mul hvp_ne0]
        exact le_top
      · by_cases hv_top : ∫⁻ ω, v ω ∂P = ⊤
        · have huq_ne0 : (∫⁻ ω, u ω ∂P) ^ q⁻¹ ≠ 0 := by
            have : 1 ≤ (∫⁻ ω, u ω ∂P) ^ q⁻¹ := by
              simpa only [ENNReal.one_rpow] using
                ENNReal.rpow_le_rpow hIu_ge (inv_nonneg.mpr (div_pos hθ hε_pos).le)
            exact (zero_lt_one.trans_le this).ne'
          rw [hv_top, ENNReal.top_rpow_of_pos (inv_pos.mpr (div_pos hθ hθ')),
            ENNReal.mul_top huq_ne0]
          exact le_top
        · have hfq_top : ∫⁻ ω, f ω ^ q ∂P ≠ ⊤ := hfq_rew ▸ hu_top
          have hgp_top : ∫⁻ ω, g ω ^ p ∂P ≠ ⊤ := hgp_rew ▸ hv_top
          have hfq_ne0 : ∫⁻ ω, f ω ^ q ∂P ≠ 0 :=
            hfq_rew ▸ (zero_lt_one.trans_le hIu_ge).ne'
          have hgp_ne0 : ∫⁻ ω, g ω ^ p ∂P ≠ 0 :=
            hgp_rew ▸ (zero_lt_one.trans_le hIv_ge).ne'
          simpa only [one_div, hfq_rew, hgp_rew] using
            ENNReal.lintegral_mul_le_Lp_mul_Lq_of_ne_zero_of_ne_top hqp hf_meas
              hfq_top hgp_top hfq_ne0 hgp_ne0
    have hprod_le := hleft_le.trans hhol
    have hlog_le : ((θ' * w x + θ' * lam' * (T : ℝ) : ℝ) : EReal) ≤
        ((p⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, v ω ∂P) +
          ((q⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, u ω ∂P) := by
      have h1' := erealLog_mono hprod_le
      rw [erealLog_ofReal (Real.exp_pos _), Real.log_exp] at h1'
      refine h1'.trans (erealLog_mul_le_add.trans ?_)
      rw [add_comm, erealLog_rpow (inv_pos.mpr (div_pos hθ hθ')),
        erealLog_rpow (inv_pos.mpr (div_pos hθ hε_pos))]
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have hθ'T_pos : 0 < θ' * (T : ℝ) := mul_pos hθ' hT_pos
    have hinv_nn : (0 : EReal) ≤ (((θ' * (T : ℝ))⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_nonneg.mpr hθ'T_pos.le)
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le hinv_nn
    have hlhs_eq : (((θ' * (T : ℝ))⁻¹ : ℝ) : EReal) *
        ((θ' * w x + θ' * lam' * (T : ℝ) : ℝ) : EReal) =
        ((lam' + w x / (T : ℝ) : ℝ) : EReal) := by
      rw [← EReal.coe_mul]
      congr 1
      field_simp [hθ'.ne', hT_pos.ne']
      ring
    have hθ'_p : ((θ' * (T : ℝ))⁻¹ : ℝ) * p⁻¹ = (θ * (T : ℝ))⁻¹ := by
      dsimp only [p]
      field_simp [hθ.ne', hθ'.ne', hT_pos.ne']
    have hθ'_q : ((θ' * (T : ℝ))⁻¹ : ℝ) * q⁻¹ = (θ' * q)⁻¹ * (T : ℝ)⁻¹ := by
      have hq0 : q ≠ 0 := (div_pos hθ hε_pos).ne'
      field_simp [hθ'.ne', hq0, hT_pos.ne']
    have hT_inv : (((T : ℝ)⁻¹ : ℝ) : EReal) = ((T : ℝ)⁻¹ : EReal) :=
      EReal.coe_inv (T : ℝ)
    have hdist : (((θ' * (T : ℝ))⁻¹ : ℝ) : EReal) *
        (((p⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, v ω ∂P) +
          ((q⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, u ω ∂P)) =
        (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, v ω ∂P) +
          (((θ' * q)⁻¹ : ℝ) : EReal) * (((T : ℝ)⁻¹ : EReal) *
            erealLog (∫⁻ ω, u ω ∂P)) := by
      have hnn1 : 0 ≤ ((p⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, v ω ∂P) :=
        mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (div_pos hθ hθ').le))
          (erealLog_nonneg_of_one_le hIv_ge)
      have hnn2 : 0 ≤ ((q⁻¹ : ℝ) : EReal) * erealLog (∫⁻ ω, u ω ∂P) :=
        mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (div_pos hθ hε_pos).le))
          (erealLog_nonneg_of_one_le hIu_ge)
      rw [EReal.left_distrib_of_nonneg hnn1 hnn2, ← mul_assoc, ← mul_assoc,
        ← EReal.coe_mul, ← EReal.coe_mul, hθ'_p, hθ'_q, EReal.coe_mul, hT_inv, mul_assoc]
    rw [hlhs_eq, hdist] at hmul_le
    exact hmul_le
  have hq_pos : 0 < q := div_pos hθ hε_pos
  have hθq_pos : 0 < θ' * q := mul_pos hθ' hq_pos
  have hadm_zero := admissibleState_limsup_eq_zero hξ (mul_pos (mul_pos hq_pos hθ') hK_pos)
  have h_shift_le : ∀ δ : ℝ, 0 < δ →
      ((lam' - 2 * δ : ℝ) : EReal) ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ := by
    intro δ hδ
    have hlim_wx : Tendsto (fun T : ℝ≥0 ↦ lam' + w x / (T : ℝ)) atTop (𝓝 lam') := by
      simpa only [add_zero, id_eq] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    have hev_wx : ∀ᶠ T : ℝ≥0 in atTop, lam' - δ ≤ lam' + w x / (T : ℝ) :=
      hlim_wx.eventually (eventually_ge_nhds (by linarith))
    have hev_adm : ∀ᶠ T : ℝ≥0 in atTop,
        ((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp ((q * θ' * K) * |X T ω|)) ∂P) <
        ((δ * (θ' * q) : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt (by
        rw [hadm_zero]
        exact EReal.coe_pos.mpr (mul_pos hδ hθq_pos))
    have hev_cost : ∀ᶠ T : ℝ≥0 in atTop,
        ((lam' - 2 * δ : ℝ) : EReal) ≤
          (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
              totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω)) ∂P) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0), hev_wx, hev_adm] with T hT hwx hadm
      have hrate := h_rate_le T hT
      have herr_le : (((θ' * q)⁻¹ : ℝ) : EReal) * (((T : ℝ)⁻¹ : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp ((q * θ' * K) * |X T ω|)) ∂P)) ≤
          ((δ : ℝ) : EReal) := by
        have hmul := mul_le_mul_of_nonneg_left hadm.le
          (EReal.coe_nonneg.mpr (inv_nonneg.mpr hθq_pos.le))
        have hrhs : (((θ' * q)⁻¹ : ℝ) : EReal) * ((δ * (θ' * q) : ℝ) : EReal) =
            ((δ : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          field_simp [hθq_pos.ne']
        exact hmul.trans_eq hrhs
      have hcomb : ((lam' - δ : ℝ) : EReal) ≤
          (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
              totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω)) ∂P) +
            ((δ : ℝ) : EReal) :=
        (EReal.coe_le_coe_iff.mpr hwx).trans (hrate.trans (add_le_add_right herr_le _))
      have hsub := ereal_sub_le_of_le_add_coe hcomb
      simpa only [show lam' - δ - δ = lam' - 2 * δ by ring] using hsub
    rw [performanceIndex_eq_of_isControlledState hξ hc hc.isCagladBVZero, rawPerformanceIndex_def]
    exact Filter.le_limsup_of_frequently_le hev_cost.frequently
  have hlim_δ : Tendsto (fun δ : ℝ ↦ ((lam' - 2 * δ : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (lam' : EReal)) := by
    have hr : Tendsto (fun δ : ℝ ↦ lam' - 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝 lam') := by
      have hcont : Continuous fun δ : ℝ ↦ lam' - 2 * δ :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have h0 : Tendsto (fun δ : ℝ ↦ lam' - 2 * δ) (𝓝 (0 : ℝ)) (𝓝 lam') := by
        simpa only [mul_zero, sub_zero] using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hr
  exact le_of_tendsto hlim_δ (eventually_nhdsWithin_iff.mpr (.of_forall fun δ hδ ↦ h_shift_le δ hδ))

/-- Global verification lower bound (proof of Theorem 4, `GweeZervos.tex:1394-1458`):
for any admissible control $\xi \in \mathcal{A}$ (without needing null-completeness of
$\mathcal{F}_0$), $\lambda_\star(\theta) \le J_x(\theta, \xi)$. -/
theorem lambdaStar_le_performanceIndex
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (ξ : ℝ≥0 → Ω → ℝ) (hξ : IsAdmissibleControl hW b σ x ξ) :
    (lambdaStar b σ h kPos kNeg θ : EReal) ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ := by
  have hcont_sub : Tendsto (fun ε : ℝ ↦ θ - ε) (𝓝[>] (0 : ℝ)) (𝓝 θ) := by
    have hcont : Continuous fun ε : ℝ ↦ θ - ε := continuous_const.sub continuous_id
    have h0 : Tendsto (fun ε : ℝ ↦ θ - ε) (𝓝 (0 : ℝ)) (𝓝 θ) := by
      simpa only [sub_zero] using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hcont_lam : ContinuousAt (lambdaStar b σ h kPos kNeg) θ :=
    (continuousOn_lambdaStar h1 h2).continuousAt (isOpen_Ioi.mem_nhds hθ)
  have htend : Tendsto (fun ε : ℝ ↦ ((lambdaStar b σ h kPos kNeg (θ - ε) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((lambdaStar b σ h kPos kNeg θ : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
      (hcont_lam.tendsto.comp hcont_sub)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hθ)] with
    ε hε_pos hε_lt
  exact shifted_rate_le_lambdaStar_sub_eps hW h1 h2 hε_pos hε_lt x ξ hξ

end VerificationLowerBound

/-! ### 3. Main Verification Theorem and `SingleWienerSpace` Witness -/

section MainTheorem

/-- **Theorem 4 (eq. (52))**: under Assumptions 1 and 2, for
every $\theta > 0$ and $x \in \mathbb{R}$, the optimal reflected control
$\xi^\star = \xi^{\alpha_\star(\theta), \beta_\star(\theta)} \in \mathcal{A}$ satisfies
$\inf_{\xi \in \mathcal{A}} J_x(\theta, \xi) = J_x(\theta, \xi^\star) = \lambda_\star(\theta)
> 0$. -/
theorem verification_main_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    (∀ ξ (hξ : IsAdmissibleControl hW b σ x ξ),
      (lambdaStar b σ h kPos kNeg θ : EReal) ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ) ∧
    (∃ (ξStar : ℝ≥0 → Ω → ℝ) (hξStar : IsAdmissibleControl hW b σ x ξStar),
      performanceIndex hW b σ h kPos kNeg x θ ξStar hξStar =
        (lambdaStar b σ h kPos kNeg θ : EReal)) ∧
    iInf (fun p : {ξ : ℝ≥0 → Ω → ℝ // IsAdmissibleControl hW b σ x ξ} ↦
        performanceIndex hW b σ h kPos kNeg x θ p.1 p.2) =
      (lambdaStar b σ h kPos kNeg θ : EReal) ∧
    0 < lambdaStar b σ h kPos kNeg θ := by
  let ξStar := optimalControlStar hW hcW h1 h2 hθ x
  have hξStar := isAdmissibleControl_optimalControlStar hW hcW hnull h1 h2 hθ x
  have hperf := performanceIndex_optimalControlStar hW hcW hnull h1 h2 hθ x
  have hlower : ∀ ξ (hξ : IsAdmissibleControl hW b σ x ξ),
      (lambdaStar b σ h kPos kNeg θ : EReal) ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ :=
    fun ξ hξ ↦ lambdaStar_le_performanceIndex hW h1 h2 hθ x ξ hξ
  have hinf : iInf (fun p : {ξ : ℝ≥0 → Ω → ℝ // IsAdmissibleControl hW b σ x ξ} ↦
      performanceIndex hW b σ h kPos kNeg x θ p.1 p.2) =
      (lambdaStar b σ h kPos kNeg θ : EReal) :=
    le_antisymm
      (iInf_le_of_le ⟨ξStar, hξStar⟩ hperf.le)
      (le_iInf fun p ↦ hlower p.1 p.2)
  exact ⟨hlower, ⟨ξStar, hξStar, hperf⟩, hinf, lambdaStar_pos h1 h2 hθ⟩

/-- Concrete non-vacuity witness for Theorem 4 on `ProbabilityTheory.SingleWienerSpace` with
ambient null-augmented Wiener filtration and Example 3 ($b = 0$, $\sigma = 1$, $h(y) = c y^2$,
$k_+ = k_- = K$). -/
theorem example3_verification_witness {c K θ : ℝ} (hc : 0 < c) (hK : 0 < K) (hθ : 0 < θ)
    (x : ℝ) :
    let hW := isFilteredPreBrownianReal_singleGluedWiener.ambientNullAugmentation
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun y ↦ c * y ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    Assumption1 b σ ∧ Assumption2 b σ h kPos kNeg ∧
      (∀ ξ (hξ : IsAdmissibleControl hW b σ x ξ),
        (lambdaStar b σ h kPos kNeg θ : EReal) ≤ performanceIndex hW b σ h kPos kNeg x θ ξ hξ) ∧
      (∃ (ξStar : ℝ≥0 → SingleWienerSpace → ℝ) (hξStar : IsAdmissibleControl hW b σ x ξStar),
        performanceIndex hW b σ h kPos kNeg x θ ξStar hξStar =
          (lambdaStar b σ h kPos kNeg θ : EReal)) ∧
      iInf (fun p : {ξ : ℝ≥0 → SingleWienerSpace → ℝ // IsAdmissibleControl hW b σ x ξ} ↦
          performanceIndex hW b σ h kPos kNeg x θ p.1 p.2) =
        (lambdaStar b σ h kPos kNeg θ : EReal) ∧
      0 < lambdaStar b σ h kPos kNeg θ := by
  intro hW b σ h kPos kNeg
  let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
  obtain ⟨h1, h2⟩ := assumption1_and_assumption2_ex3 one_ne_zero hc hK
  have hcW : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous fun t ↦ gluedWienerProcess t ω :=
    .of_forall continuous_gluedWienerProcess
  have hnull : ∀ s : Set SingleWienerSpace, MeasurableSet s → stdWienerInfinitePi s = 0 →
      MeasurableSet[ℱ 0] s := fun _ hs hP ↦
    Filtration.measurableSet_ambientNullAugmentation_of_null _ _ 0 hs hP
  obtain ⟨hlower, hex, hinf, hpos⟩ := verification_main_theorem hW hcW hnull h1 h2 hθ x
  exact ⟨h1, h2, hlower, hex, hinf, hpos⟩

end MainTheorem

end Papers.arxiv_2509_09835
