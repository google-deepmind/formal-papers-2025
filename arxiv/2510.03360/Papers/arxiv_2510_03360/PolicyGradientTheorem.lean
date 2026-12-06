module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03360.PolicyGradientValueGrad
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Deterministic Policy Gradient Theorem for Neural Operators in Function Spaces

This module formalizes the Leibniz integral exchange
(Eq. (23)–Eq. (26), `texts/6_appendix.tex:70`), the Banach-space Deterministic Policy Gradient
Theorem for neural operators, and its Hilbert-space Riesz gradient corollary from Appendix B
("Theoretical results of DDPG", `texts/6_appendix.tex`) of Z. Zhao et al., *Physics-informed
Neural-operator Predictive Control for Drag Reduction in Turbulent Flows*, `arXiv:2510.03360v1`.
All results are proved under standard Lean axioms.

## Main Results

* `Papers.arxiv_2510_03360.hasFDerivAt_performanceObjective_integral_stateValue` and
  `Papers.arxiv_2510_03360.fderiv_performanceObjective_iterated_integral`: Leibniz rule and
  iterated-integral expansion for $D_\theta J(\mu_\theta)$ (Eq. (23) through Eq. (26)).
* `Papers.arxiv_2510_03360.deterministic_policy_gradient_neural_operator`,
  `Papers.arxiv_2510_03360.deterministic_policy_gradient_of_global_bound`, and
  `Papers.arxiv_2510_03360.gradient_performanceObjective_eq`: the Banach-space and
  Hilbert-space Deterministic Policy Gradient Theorems for function-space MDPs.
-/

public section

namespace Papers.arxiv_2510_03360

open MeasureTheory Filter
open scoped Topology ENNReal Gradient

/-! ### Internal Parametric and Bochner Integration Helpers -/

private theorem abs_of_nonneg_le' {x B : ℝ} (h0 : 0 ≤ x) (hB : x ≤ B) : |x| ≤ B :=
  (abs_of_nonneg h0).symm ▸ hB

private theorem continuous_at_param {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {μ : P → Y → Z} (hμ : Continuous (Function.uncurry μ)) (θ : P) :
    Continuous (μ θ) :=
  hμ.comp ((continuous_const (y := θ)).prodMk continuous_id)

private theorem integrable_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] (μ : Measure Y) [IsFiniteMeasure μ]
    (C : ℝ) {f : Y → E} (hf_cont : Continuous f) (hf_bdd : ∀ y, ‖f y‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall hf_bdd)

private theorem integrable_smul_of_cont_bdd {Y E : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (B C : ℝ) {w : Y → ℝ} {g : Y → E}
    (hw_cont : Continuous w) (hw_bdd : ∀ y, |w y| ≤ B)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y ↦ w y • g y) μ :=
  integrable_of_cont_bdd μ (B * C) (hw_cont.smul hg_cont) fun y ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw_bdd y) (hg_bdd y) (norm_nonneg _) ((abs_nonneg _).trans (hw_bdd y))

private theorem continuous_integral_of_cont_bdd {P Y E : Type*}
    [TopologicalSpace P] [FirstCountableTopology P]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) [IsFiniteMeasure μ] (C : ℝ) {F : P → Y → E}
    (hF_cont : Continuous (Function.uncurry F)) (hF_bdd : ∀ q y, ‖F q y‖ ≤ C) :
    Continuous (fun q ↦ ∫ y, F q y ∂μ) :=
  continuous_of_dominated (fun q ↦ (hF_cont.comp
      ((continuous_const (y := q)).prodMk continuous_id)).aestronglyMeasurable)
    (fun q ↦ Filter.Eventually.of_forall (hF_bdd q)) (integrable_const C)
    (Filter.Eventually.of_forall fun _ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))


private theorem summable_integral_norm_of_le_geom {Y E : Type*}
    [MeasurableSpace Y] [NormedAddCommGroup E]
    (μ : Measure Y) [IsFiniteMeasure μ] (C : ℝ) {F : ℕ → Y → E} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hF : ∀ k y, ‖F k y‖ ≤ C * γ ^ k) :
    Summable (fun k : ℕ ↦ ∫ y, ‖F k y‖ ∂μ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (C * μ.real Set.univ))
  calc
    (∫ y, ‖F k y‖ ∂μ) ≤ ‖∫ y, ‖F k y‖ ∂μ‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
    _ ≤ (C * γ ^ k) * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y ↦
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hF k y))
    _ = C * μ.real Set.univ * γ ^ k := by ring


/-! ### Differentiation of `performanceObjective` and Deterministic Policy Gradient Theorem -/

section PerformanceObjectiveDerivative

variable {X A Θ : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Leibniz integral rule for `performanceObjective`, expressing `D_θ J(μ_θ)` at `θ₀` as the
initial-density integral of `D_θ V^{μ_θ}(x)`. -/
theorem hasFDerivAt_performanceObjective_integral_stateValue (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hε : 0 < ε)
    (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) :
    HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
      (∫ x, p₁ x • fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ ∂ν) θ₀ := by
  set C₀ := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M / (1 - γ)
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ ε := Metric.mem_ball_self hε
  have h_eq_fn : (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) =
      fun θ ↦ ∫ x, p₁ x * stateValue ν p r γ (μ θ) x ∂ν :=
    funext fun θ ↦ performanceObjective_apply ν p₁ p r γ (μ θ)
  have h_fderiv_eq : (∫ x, p₁ x • fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ ∂ν) =
      ∫ x, p₁ x • stateValueGradSeries ν p r γ μ θ₀ x ∂ν := by
    congr 1 with x
    rw [(hasFDerivAt_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_bdd
      hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd hμ_diff
      hμ_fderiv_cont hε hμ_fderiv_bdd x).fderiv]
  rw [h_eq_fn, h_fderiv_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun θ x ↦ p₁ x • stateValueGradSeries ν p r γ μ θ x) (bound := fun _ ↦ b * C₀)
    (s := Metric.ball θ₀ ε) (Metric.ball_mem_nhds θ₀ hε)
    (Filter.Eventually.of_forall fun θ ↦
      (hp₁_cont.mul (stateValue_continuous ν hγ₀ hγ₁ hp_cont hr_cont
        (continuous_at_param hμ_cont θ) hp_nonneg hp_mass hp_bdd hr_bdd)).aestronglyMeasurable)
    (integrable_of_cont_bdd ν (b * (b / (1 - γ)))
      (hp₁_cont.mul (stateValue_continuous ν hγ₀ hγ₁ hp_cont hr_cont
        (continuous_at_param hμ_cont θ₀) hp_nonneg hp_mass hp_bdd hr_bdd))
      fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_of_nonneg_le' (hp₁_nonneg x) (hp₁_bdd x))
        (abs_stateValue_le ν hγ₀ hγ₁ hp_cont hr_cont (continuous_at_param hμ_cont θ₀) hp_nonneg
          hp_mass hp_bdd hr_bdd x) (abs_nonneg _) ((hp₁_nonneg x).trans (hp₁_bdd x)))
    ((hp₁_cont.smul (stateValueGradSeries_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont
      hp_nonneg hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff
      hr_fderiv_cont hr_fderiv_bdd hμ_fderiv_cont (hμ_fderiv_bdd θ₀ hθ₀))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x θ hθ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hp₁_nonneg x)]
      exact mul_le_mul (hp₁_bdd x)
        (norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
          hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
          hr_fderiv_bdd hμ_fderiv_cont (hμ_fderiv_bdd θ hθ) x)
        (norm_nonneg _) ((hp₁_nonneg x).trans (hp₁_bdd x)))
    (integrable_const _)
    (Filter.Eventually.of_forall fun x θ hθ ↦
      (hasFDerivAt_stateValue_on_ball ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass
        hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont hr_fderiv_bdd
        hμ_diff hμ_fderiv_cont hμ_fderiv_bdd hθ x).const_mul (p₁ x))

/-- Fubini and Neumann-series identity equating the `p₁`-weighted integral of
`stateValueGradSeries` to the `discountedOccupancyDensity`-weighted integral of
`stagePolicyGrad`. -/
theorem fderiv_performanceObjective_iterated_integral (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_cont : Continuous p₁) (hp₁_nonneg : ∀ x, 0 ≤ p₁ x)
    (hp₁_mass : ∫ x, p₁ x ∂ν = 1) (hp₁_bdd : ∀ x, p₁ x ≤ b)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hr_cont : Continuous (Function.uncurry r)) (hμ_cont : Continuous (Function.uncurry μ))
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_bdd : ∀ x' x a, p x' x a ≤ b) (hr_bdd : ∀ x a, |r x a| ≤ b)
    (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L) (hr_diff : ∀ x, Differentiable ℝ (r x))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L)
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hμ_bdd : ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ₀‖ ≤ M) :
    ∫ x, p₁ x • stateValueGradSeries ν p r γ μ θ₀ x ∂ν =
      ∫ x', discountedOccupancyDensity ν p₁ p γ (μ θ₀) x' •
        stagePolicyGrad ν p r γ μ θ₀ x' ∂ν := by
  set K := (L + γ * ν.real Set.univ * (b / (1 - γ)) * L) * M
  have hπ_cont := continuous_at_param hμ_cont θ₀
  have hp₁_abs : ∀ x, |p₁ x| ≤ b := fun x ↦ abs_of_nonneg_le' (hp₁_nonneg x) (hp₁_bdd x)
  have hG_cont := stagePolicyGrad_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hμ_fderiv_cont θ₀
  have hG_bdd := norm_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_bdd hμ_bdd
  have hS_cont := stateValueGradSeries_continuous ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hr_fderiv_bdd hμ_fderiv_cont hμ_bdd
  have hS_bdd := norm_stateValueGradSeries_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
    hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
    hr_fderiv_bdd hμ_fderiv_cont hμ_bdd
  have hI_cont : ∀ k : ℕ, Continuous (fun x ↦
      ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' • stagePolicyGrad ν p r γ μ θ₀ x' ∂ν) := by
    intro k
    refine continuous_integral_of_cont_bdd ν (b * K)
      ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).smul
        (hG_cont.comp continuous_snd)) fun x x' ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (stepTransitionDensity_nonneg ν (μ θ₀) hp_nonneg k x x')]
    exact mul_le_mul (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x')
      (hG_bdd x') (norm_nonneg _)
      ((stepTransitionDensity_nonneg ν (μ θ₀) hp_nonneg k x x').trans
        (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k x x'))
  have h1_int := integrable_smul_of_cont_bdd ν b K hp₁_cont hp₁_abs hG_cont hG_bdd
  have h2_int := integrable_smul_of_cont_bdd (g := fun x ↦
      stateValueGradSeries ν p r γ μ θ₀ x - stagePolicyGrad ν p r γ μ θ₀ x)
    ν b (K / (1 - γ) + K) hp₁_cont hp₁_abs
    (hS_cont.sub hG_cont) fun x ↦ (norm_sub_le _ _).trans (add_le_add (hS_bdd x) (hG_bdd x))
  have h_lhs_split : (∫ x, p₁ x • stateValueGradSeries ν p r γ μ θ₀ x ∂ν) =
      (∫ x, p₁ x • stagePolicyGrad ν p r γ μ θ₀ x ∂ν) +
        ∫ x, ∑' k : ℕ, p₁ x • (γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
            stagePolicyGrad ν p r γ μ θ₀ x' ∂ν) ∂ν := by
    have h_pt : (fun x ↦ p₁ x • stateValueGradSeries ν p r γ μ θ₀ x) =
        fun x ↦ p₁ x • stagePolicyGrad ν p r γ μ θ₀ x +
          p₁ x • (stateValueGradSeries ν p r γ μ θ₀ x - stagePolicyGrad ν p r γ μ θ₀ x) :=
      funext fun x ↦ by rw [← smul_add, add_sub_cancel]
    rw [h_pt, integral_add h1_int h2_int]
    congr 1; congr 1 with x
    rw [stateValueGradSeries_apply, add_sub_cancel_left, tsum_const_smul'' (p₁ x)]
  have hH_bdd : ∀ k x, ‖p₁ x • (γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
        stagePolicyGrad ν p r γ μ θ₀ x' ∂ν)‖ ≤ (b * K * γ) * γ ^ k := fun k x ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hp₁_nonneg x),
      Real.norm_of_nonneg (pow_nonneg hγ₀ (k + 1)), pow_succ]
    exact (mul_le_mul (hp₁_bdd x)
      (mul_le_mul_of_nonneg_left
        (norm_integral_step_stagePolicyGrad_le ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg
          hp_mass hp_bdd hr_bdd hp_diff hp_fderiv_cont hp_fderiv_bdd hr_diff hr_fderiv_cont
          hr_fderiv_bdd hμ_fderiv_cont hμ_bdd k x) (mul_nonneg (pow_nonneg hγ₀ k) hγ₀))
      (mul_nonneg (mul_nonneg (pow_nonneg hγ₀ k) hγ₀) (norm_nonneg _))
      ((hp₁_nonneg x).trans (hp₁_bdd x))).trans_eq (by ring)
  have hH_int : ∀ k : ℕ, Integrable (fun x ↦ p₁ x • (γ ^ (k + 1) •
      ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
        stagePolicyGrad ν p r γ μ θ₀ x' ∂ν)) ν :=
    fun k ↦ integrable_of_cont_bdd ν ((b * K * γ) * γ ^ k)
      (show Continuous _ from hp₁_cont.smul
        ((continuous_const (y := γ ^ (k + 1))).smul (hI_cont k))) (hH_bdd k)
  have h_term_swap : ∀ k : ℕ,
      (∫ x, p₁ x • (γ ^ (k + 1) •
        ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
          stagePolicyGrad ν p r γ μ θ₀ x' ∂ν) ∂ν) =
      ∫ x', (γ ^ (k + 1) * marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x') •
        stagePolicyGrad ν p r γ μ θ₀ x' ∂ν := by
    intro k
    have h_push : ∀ x : X, p₁ x • (γ ^ (k + 1) •
          ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
            stagePolicyGrad ν p r γ μ θ₀ x' ∂ν) =
        γ ^ (k + 1) • ∫ x', p₁ x • (stepTransitionDensity ν p (μ θ₀) k x x' •
            stagePolicyGrad ν p r γ μ θ₀ x') ∂ν :=
      fun x ↦ by rw [smul_comm (p₁ x) (γ ^ (k + 1)), integral_smul]
    simp_rw [h_push, integral_smul]
    have h_swap : Integrable (Function.uncurry fun x x' ↦
        p₁ x • (stepTransitionDensity ν p (μ θ₀) k x x' •
          stagePolicyGrad ν p r γ μ θ₀ x')) (ν.prod ν) :=
      integrable_of_cont_bdd (ν.prod ν) (b * (b * K))
        ((hp₁_cont.comp continuous_fst).smul
          ((stepTransitionDensity_continuous ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k).smul
            (hG_cont.comp continuous_snd))) fun q ↦ by
        rw [Function.uncurry_apply_pair, norm_smul, norm_smul,
          Real.norm_of_nonneg (hp₁_nonneg q.1),
          Real.norm_of_nonneg (stepTransitionDensity_nonneg ν (μ θ₀) hp_nonneg k q.1 q.2)]
        exact mul_le_mul (hp₁_bdd q.1)
          (mul_le_mul (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k
            q.1 q.2) (hG_bdd q.2) (norm_nonneg _)
            ((stepTransitionDensity_nonneg ν (μ θ₀) hp_nonneg k q.1 q.2).trans
              (stepTransitionDensity_le ν hp_cont hπ_cont hp_nonneg hp_mass hp_bdd k q.1 q.2)))
          (mul_nonneg (stepTransitionDensity_nonneg ν (μ θ₀) hp_nonneg k q.1 q.2) (norm_nonneg _))
          ((hp₁_nonneg q.1).trans (hp₁_bdd q.1))
    have h_inner_push :
        (∫ x, p₁ x • ∫ x', stepTransitionDensity ν p (μ θ₀) k x x' •
          stagePolicyGrad ν p r γ μ θ₀ x' ∂ν ∂ν) =
        ∫ x, ∫ x', p₁ x • (stepTransitionDensity ν p (μ θ₀) k x x' •
          stagePolicyGrad ν p r γ μ θ₀ x') ∂ν ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_smul _ _).symm)
    rw [h_inner_push, integral_integral_swap h_swap]
    simp_rw [← mul_smul]
    have h_inner : (∫ y, ∫ x, (p₁ x * stepTransitionDensity ν p (μ θ₀) k x y) •
        stagePolicyGrad ν p r γ μ θ₀ y ∂ν ∂ν) =
        ∫ x', marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x' •
          stagePolicyGrad ν p r γ μ θ₀ x' ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ by
        dsimp only; rw [integral_smul_const, marginalStateDensity_succ])
    rw [h_inner, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ (mul_smul _ _ _).symm)
  rw [h_lhs_split, ← integral_tsum_of_summable_integral_norm hH_int
    (summable_integral_norm_of_le_geom ν (b * K * γ) hγ₀ hγ₁ hH_bdd)]
  simp_rw [h_term_swap]
  have hM_bdd : ∀ k x', ‖(γ ^ (k + 1) * marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x') •
      stagePolicyGrad ν p r γ μ θ₀ x'‖ ≤ (b * K * γ) * γ ^ k := fun k x' ↦ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ₀ (k + 1))
      (marginalStateDensity_nonneg ν (μ θ₀) hp₁_nonneg hp_nonneg (k + 1) x')), pow_succ]
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left
        (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
          hp_nonneg hp_mass hp_bdd (k + 1) x') (mul_nonneg (pow_nonneg hγ₀ k) hγ₀))
      (hG_bdd x') (norm_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hγ₀ k) hγ₀)
        ((marginalStateDensity_nonneg ν (μ θ₀) hp₁_nonneg hp_nonneg (k + 1) x').trans
          (marginalStateDensity_le ν hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass hp₁_bdd
            hp_nonneg hp_mass hp_bdd (k + 1) x')))).trans_eq (by ring)
  have hM_int : ∀ k : ℕ, Integrable (fun x' ↦
      (γ ^ (k + 1) * marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x') •
        stagePolicyGrad ν p r γ μ θ₀ x') ν :=
    fun k ↦ integrable_of_cont_bdd ν ((b * K * γ) * γ ^ k)
      ((continuous_const.mul (marginalStateDensity_continuous ν hp₁_cont hp_cont hπ_cont
        hp₁_nonneg hp₁_bdd hp_nonneg hp_mass hp_bdd (k + 1))).smul hG_cont) (hM_bdd k)
  rw [integral_tsum_of_summable_integral_norm hM_int
    (summable_integral_norm_of_le_geom ν (b * K * γ) hγ₀ hγ₁ hM_bdd)]
  have hM_tsum_int : Integrable (fun x' ↦ ∑' k : ℕ,
      (γ ^ (k + 1) * marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x') •
        stagePolicyGrad ν p r γ μ θ₀ x') ν := by
    have h_eq : (fun x' ↦ ∑' k : ℕ,
        (γ ^ (k + 1) * marginalStateDensity ν p₁ p (μ θ₀) (k + 1) x') •
          stagePolicyGrad ν p r γ μ θ₀ x') =
        fun x' ↦ (discountedOccupancyDensity ν p₁ p γ (μ θ₀) x' - p₁ x') •
          stagePolicyGrad ν p r γ μ θ₀ x' := funext fun x' ↦ by
      have h_occ := summable_discountedOccupancy ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont
        hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd x'
      rw [((summable_nat_add_iff 1).2 h_occ).tsum_smul_const, discountedOccupancyDensity_apply,
        h_occ.tsum_eq_zero_add, pow_zero, one_mul, marginalStateDensity_zero, add_sub_cancel_left]
    exact h_eq ▸ integrable_smul_of_cont_bdd ν (b / (1 - γ) + b) K
      ((discountedOccupancyDensity_continuous ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg
        hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd).sub hp₁_cont)
      (fun x' ↦ (abs_sub _ _).trans (add_le_add
        (abs_of_nonneg_le' (discountedOccupancyDensity_nonneg ν (μ θ₀) hγ₀ hp₁_nonneg hp_nonneg x')
          (discountedOccupancyDensity_le ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg hp₁_mass
            hp₁_bdd hp_nonneg hp_mass hp_bdd x')) (hp₁_abs x'))) hG_cont hG_bdd
  rw [← integral_add h1_int hM_tsum_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  dsimp only
  have h_occ := summable_discountedOccupancy ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont
    hp₁_nonneg hp₁_mass hp₁_bdd hp_nonneg hp_mass hp_bdd x'
  rw [((summable_nat_add_iff 1).2 h_occ).tsum_smul_const, ← add_smul,
    discountedOccupancyDensity_apply, h_occ.tsum_eq_zero_add, pow_zero, one_mul,
    marginalStateDensity_zero]

/-- **Deterministic Policy Gradient Theorem for Neural Operators** on function spaces: under
continuous and bounded transition/reward densities and derivatives together with differentiable
policies whose parameter Fréchet derivatives are locally uniformly bounded around `θ₀`, both
`D_θ μ_θ(x)` and `D_a Q^{μ_{θ₀}}(x, a)` exist and `D_θ J(μ_θ)` at `θ₀` equals the
`discountedOccupancyDensity`-weighted (and `occupancyMeasure`-expected) integral of
`(D_a Q^{μ_{θ₀}}(x, μ_{θ₀}(x))) ∘ (D_θ μ_θ(x))`. -/
theorem deterministic_policy_gradient_neural_operator (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hμ_cont : Continuous (Function.uncurry μ)) (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L) (hε : 0 < ε)
    (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) :
    (∀ x, DifferentiableAt ℝ (fun θ ↦ μ θ x) θ₀) ∧
      (∀ x a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) x) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ x, discountedOccupancyDensity ν p₁ p γ (μ θ₀) x •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
            (fderiv ℝ (fun θ ↦ μ θ x) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ x, (fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) := by
  have hp₁_le : ∀ x, p₁ x ≤ b := fun x ↦ (hp₁_bdd x).le
  have hp_le : ∀ x' x a, p x' x a ≤ b := fun x' x a ↦ (hp_bdd x' x a).le
  have hr_le : ∀ x a, |r x a| ≤ b := fun x a ↦ Real.norm_eq_abs (r x a) ▸ (hr_bdd x a).le
  have hp_fderiv_le : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ ≤ L := fun x' x a ↦ (hp_fderiv_bdd x' x a).le
  have hr_fderiv_le : ∀ x a, ‖fderiv ℝ (r x) a‖ ≤ L := fun x a ↦ (hr_fderiv_bdd x a).le
  have hπ_cont := continuous_at_param hμ_cont θ₀
  have hJ_step := hasFDerivAt_performanceObjective_integral_stateValue ν hγ₀ hγ₁ hp₁_cont
    hp₁_nonneg hp₁_le hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_le hr_le hp_diff
    hp_fderiv_cont hp_fderiv_le hr_diff hr_fderiv_cont hr_fderiv_le hμ_diff hμ_fderiv_cont
    hε hμ_fderiv_bdd
  have h_eq_deriv :
      (∫ x, p₁ x • fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ ∂ν) =
      ∫ x, discountedOccupancyDensity ν p₁ p γ (μ θ₀) x •
        ((fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) θ₀)) ∂ν := by
    have h_v : ∀ x, fderiv ℝ (fun θ ↦ stateValue ν p r γ (μ θ) x) θ₀ =
        stateValueGradSeries ν p r γ μ θ₀ x := fun x ↦
      (hasFDerivAt_stateValue ν hγ₀ hγ₁ hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_le hr_le
        hp_diff hp_fderiv_cont hp_fderiv_le hr_diff hr_fderiv_cont hr_fderiv_le hμ_diff
        hμ_fderiv_cont hε hμ_fderiv_bdd x).fderiv
    simp_rw [h_v]
    rw [fderiv_performanceObjective_iterated_integral ν hγ₀ hγ₁ hp₁_cont hp₁_nonneg hp₁_mass
      hp₁_le hp_cont hr_cont hμ_cont hp_nonneg hp_mass hp_le hr_le hp_diff hp_fderiv_cont
      hp_fderiv_le hr_diff hr_fderiv_cont hr_fderiv_le hμ_fderiv_cont
      (hμ_fderiv_bdd θ₀ (Metric.mem_ball_self hε))]
    simp_rw [stagePolicyGrad_apply]
  have hJ : HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
      (∫ x, discountedOccupancyDensity ν p₁ p γ (μ θ₀) x •
        ((fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) θ₀)) ∂ν) θ₀ := h_eq_deriv ▸ hJ_step
  refine ⟨fun x ↦ hμ_diff x θ₀,
    fun x a ↦ differentiable_actionValue ν hγ₀ hγ₁ hp_cont hr_cont hπ_cont hp_nonneg hp_mass
      hp_le hr_le hp_diff hp_fderiv_cont hp_fderiv_le hr_diff x a,
    hJ, ?_⟩
  rw [hJ.fderiv, integral_occupancyMeasure ν hγ₀ hγ₁ hp₁_cont hp_cont hπ_cont hp₁_nonneg
    hp₁_mass hp₁_le hp_nonneg hp_mass hp_le]

/-- Global-bound specialization of `deterministic_policy_gradient_neural_operator` when
`‖D_θ μ_θ(x)‖ < M` holds uniformly over all `(θ, x) : Θ × X`. -/
theorem deterministic_policy_gradient_of_global_bound (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hμ_cont : Continuous (Function.uncurry μ)) (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L)
    (hμ_fderiv_bdd : ∀ θ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ < M) :
    (∀ x, DifferentiableAt ℝ (fun θ ↦ μ θ x) θ₀) ∧
      (∀ x a, DifferentiableAt ℝ (actionValue ν p r γ (μ θ₀) x) a) ∧
      HasFDerivAt (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ))
        (∫ x, discountedOccupancyDensity ν p₁ p γ (μ θ₀) x •
          ((fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
            (fderiv ℝ (fun θ ↦ μ θ x) θ₀)) ∂ν) θ₀ ∧
      fderiv ℝ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
        ∫ x, (fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) θ₀) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) :=
  deterministic_policy_gradient_neural_operator ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass hp_nonneg hp_mass
    hp_cont hμ_cont hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont hr_diff hμ_diff
    hμ_fderiv_cont hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd zero_lt_one
    (fun θ _ x ↦ (hμ_fderiv_bdd θ x).le)

end PerformanceObjectiveDerivative

/-! ### Hilbert Parameter-Space Riesz Gradient Corollary -/

section HilbertGradient

variable {X A Θ : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- Riesz gradient representation of `∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀`
when the policy parameter space `Θ` is a real Hilbert space. -/
theorem gradient_performanceObjective_eq (ν : Measure X) [IsFiniteMeasure ν]
    {p₁ : X → ℝ} {p : X → X → A → ℝ} {r : X → A → ℝ} {μ : Θ → X → A} {γ b L M ε : ℝ} {θ₀ : Θ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₁_nonneg : ∀ x, 0 ≤ p₁ x) (hp₁_mass : ∫ x, p₁ x ∂ν = 1)
    (hp_nonneg : ∀ x' x a, 0 ≤ p x' x a) (hp_mass : ∀ x a, ∫ x', p x' x a ∂ν = 1)
    (hp_cont : Continuous (fun q : X × X × A ↦ p q.1 q.2.1 q.2.2))
    (hμ_cont : Continuous (Function.uncurry μ)) (hr_cont : Continuous (Function.uncurry r))
    (hr_fderiv_cont : Continuous (fun q : X × A ↦ fderiv ℝ (r q.1) q.2))
    (hp₁_cont : Continuous p₁) (hp_diff : ∀ x' x, Differentiable ℝ (p x' x))
    (hp_fderiv_cont : Continuous (fun q : X × X × A ↦ fderiv ℝ (p q.1 q.2.1) q.2.2))
    (hr_diff : ∀ x, Differentiable ℝ (r x)) (hμ_diff : ∀ x, Differentiable ℝ (fun θ ↦ μ θ x))
    (hμ_fderiv_cont : Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ ↦ μ θ q.2) q.1))
    (hp₁_bdd : ∀ x, p₁ x < b) (hp_bdd : ∀ x' x a, p x' x a < b) (hr_bdd : ∀ x a, ‖r x a‖ < b)
    (hp_fderiv_bdd : ∀ x' x a, ‖fderiv ℝ (p x' x) a‖ < L)
    (hr_fderiv_bdd : ∀ x a, ‖fderiv ℝ (r x) a‖ < L) (hε : 0 < ε)
    (hμ_fderiv_bdd : ∀ θ ∈ Metric.ball θ₀ ε, ∀ x, ‖fderiv ℝ (fun θ' ↦ μ θ' x) θ‖ ≤ M) :
    ∇ (fun θ ↦ performanceObjective ν p₁ p r γ (μ θ)) θ₀ =
      ∫ x, (InnerProductSpace.toDual ℝ Θ).symm
        ((fderiv ℝ (actionValue ν p r γ (μ θ₀) x) (μ θ₀ x)).comp
          (fderiv ℝ (fun θ ↦ μ θ x) θ₀)) ∂(occupancyMeasure ν p₁ p γ (μ θ₀)) := by
  have h_dpg := deterministic_policy_gradient_neural_operator ν hγ₀ hγ₁ hp₁_nonneg hp₁_mass
    hp_nonneg hp_mass hp_cont hμ_cont hr_cont hr_fderiv_cont hp₁_cont hp_diff hp_fderiv_cont
    hr_diff hμ_diff hμ_fderiv_cont hp₁_bdd hp_bdd hr_bdd hp_fderiv_bdd hr_fderiv_bdd hε
    hμ_fderiv_bdd
  rw [(hasFDerivAt_iff_hasGradientAt.mp h_dpg.2.2.1).gradient, ← h_dpg.2.2.1.fderiv, h_dpg.2.2.2]
  exact (((InnerProductSpace.toDual ℝ Θ).symm : (Θ →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Θ).toLinearIsometry
    |>.integral_comp_comm _).symm

end HilbertGradient

end Papers.arxiv_2510_03360

end
