module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v1),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import Papers.arxiv_2510_05930.FokkerPlanckDirichlet
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckKernel
public import Papers.arxiv_2510_05930.MarginalFokkerPlanckBayes

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Parametric Differentiation Under the Integral for the Marginal CDC-FM Density

This module proves dominated spatial and temporal differentiation under the integral sign for the
CDC-FM conditional Gaussian kernel `cdcCondKernel`, together with uniform polynomial domination
bounds for the time derivative `cdcCondKernelTimeDeriv` and the pointwise conditional Fokker–Planck
identity `cdcCondKernel_fokkerPlanck`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_05930.hasDerivAt_const_mul_cdcCondKernel_update`,
  `hasDerivAt_coordPartial_const_mul_cdcCondKernel_update`: first- and second-order coordinate
  differentiability of `c * cdcCondKernel Γ t x₁`.
- `Papers.arxiv_2510_05930.coordPartial_integral_cdcCondKernel`,
  `coordPartial_coordPartial_integral_cdcCondKernel`: first- and second-order spatial Leibniz
  rules under `\int c(x_1) p_t(y \mid x_1)\,\nu(\mathrm{d}x_1)`.
- `Papers.arxiv_2510_05930.cdcCondKernelTimeDeriv`,
  `hasDerivAt_cdcCondKernel_of_lower`, `measurable_cdcCondKernelTimeDeriv`,
  `abs_cdcCondKernelTimeDeriv_le`, `cdcCondKernel_fokkerPlanck`: time derivative of
  `cdcCondKernel`, domination bound, and pointwise conditional Fokker–Planck equation.
- `Papers.arxiv_2510_05930.hasDerivWithinAt_integral_Ico_of_deriv_le`: one-sided dominated
  differentiation under the integral on `[0, 1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2510_05930

section SpatialDifferentiation

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    {M : Matrix ι ι ℝ} {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hu : ∀ i, |u i| ≤ A) (hv : ∀ j, |v j| ≤ B) (hM : ∀ i j, |M i j| ≤ C) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ (Fintype.card ι : ℝ) ^ 2 * A * C * B := by
  calc |u ⬝ᵥ (M *ᵥ v)|
      = |∑ i : ι, u i * ∑ j : ι, M i j * v j| := rfl
    _ ≤ ∑ i : ι, |u i * ∑ j : ι, M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, A * ((Fintype.card ι : ℝ) * C * B) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul (hu i) ?_ (abs_nonneg _) hA
        calc |∑ j : ι, M i j * v j|
            ≤ ∑ j : ι, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : ι, C * B := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) hC
          _ = (Fintype.card ι : ℝ) * C * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (Fintype.card ι : ℝ) ^ 2 * A * C * B := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_update_sub_mul_le {y x₁ : ι → ℝ} {α : ι} {u s : ℝ}
    (hu : u ∈ Metric.ball (y α) 1) (hs : |s| ≤ 1) (j : ι) :
    |Function.update y α u j - s * x₁ j| ≤ (1 + ‖y‖) * (1 + ‖x₁‖) := by
  have hyu : |Function.update y α u j| ≤ 1 + ‖y‖ := by
    by_cases hj : j = α
    · subst hj
      rw [Function.update_self]
      have hdist : |u - y j| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hyj : |y j| ≤ ‖y‖ := norm_le_pi_norm y j
      calc |u| = |(u - y j) + y j| := by ring_nf
        _ ≤ |u - y j| + |y j| := abs_add_le _ _
        _ ≤ 1 + ‖y‖ := add_le_add hdist.le hyj
    · rw [Function.update_of_ne hj]
      exact (norm_le_pi_norm y j).trans (le_add_of_nonneg_left zero_le_one)
  have hx1j : |s * x₁ j| ≤ ‖x₁‖ := by
    rw [abs_mul]
    exact (mul_le_mul hs (norm_le_pi_norm x₁ j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc |Function.update y α u j - s * x₁ j|
      ≤ |Function.update y α u j| + |s * x₁ j| := abs_sub _ _
    _ ≤ (1 + ‖y‖) + ‖x₁‖ := add_le_add hyu hx1j
    _ ≤ (1 + ‖y‖) * (1 + ‖x₁‖) := by nlinarith [norm_nonneg y, norm_nonneg x₁]

private lemma measurable_mulVec_inv_cdcCondCov {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) (z : ι → ℝ) (β : ι) :
    Measurable (fun x₁ ↦ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (z - fun i ↦ s * x₁ i)) β) := by
  have hinvm := measurable_cdcCondCov_inv hΓm s
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := β) (j := j)).comp hinvm).mul
    (measurable_const.sub (measurable_const.mul (measurable_pi_apply j)))

/-- Coordinate differentiability of `w ↦ c * cdcCondKernel Γ t x₁ (Function.update y α w)`. -/
theorem hasDerivAt_const_mul_cdcCondKernel_update (Γ : (ι → ℝ) → Matrix ι ι ℝ)
    (t : ℝ) (c : ℝ) (x₁ y : ι → ℝ) (α : ι) (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ c * cdcCondKernel Γ t x₁ (Function.update y α w))
      (coordPartial α (fun z ↦ c * cdcCondKernel Γ t x₁ z) (Function.update y α u)) u := by
  have hdiff_p : DifferentiableAt ℝ
      (fun w : ℝ ↦ cdcCondKernel Γ t x₁ (Function.update y α w)) u := by
    simp_rw [cdcCondKernel_apply]
    exact ((contDiff_gaussDensityCoord (fun i ↦ t * x₁ i) (cdcCondCov (Γ x₁) t)).differentiable
      (by simp) |>.comp (differentiable_update_coord y α)).differentiableAt
  have hdiff_cp : DifferentiableAt ℝ
      (fun w : ℝ ↦ c * cdcCondKernel Γ t x₁ (Function.update y α w)) u :=
    hdiff_p.const_mul c
  have hcp_eq : coordPartial α (fun z ↦ c * cdcCondKernel Γ t x₁ z) (Function.update y α u) =
      deriv (fun w : ℝ ↦ c * cdcCondKernel Γ t x₁ (Function.update y α w)) u := by
    rw [coordPartial_eq_deriv_update, Function.update_self]
    congr 1
    funext w
    rw [Function.update_idem]
  rw [hcp_eq]
  exact hdiff_cp.hasDerivAt

/-- Coordinate differentiability of first spatial partial derivatives of
`c * cdcCondKernel Γ t x₁`. -/
theorem hasDerivAt_coordPartial_const_mul_cdcCondKernel_update
    (Γ : (ι → ℝ) → Matrix ι ι ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (c : ℝ)
    (x₁ y : ι → ℝ) (α β : ι) (u : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ coordPartial β (fun z ↦ c * cdcCondKernel Γ t x₁ z) (Function.update y α w))
      (coordPartial α (coordPartial β (fun z ↦ c * cdcCondKernel Γ t x₁ z))
        (Function.update y α u)) u := by
  have hpd := posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1
  let S : Matrix ι ι ℝ := cdcCondCov (Γ x₁) t
  let m : ι → ℝ := fun i ↦ t * x₁ i
  have hfun_eq : ∀ z, coordPartial β (fun z' ↦ c * cdcCondKernel Γ t x₁ z') z =
      -c * cdcCondKernel Γ t x₁ z * (S⁻¹ *ᵥ (z - m)) β := fun z ↦ by
    simp_rw [cdcCondKernel_apply]
    rw [coordPartial_const_mul_at, coordPartial_gaussDensityCoord hpd]
    ring
  have hdiff_p : DifferentiableAt ℝ
      (fun w : ℝ ↦ cdcCondKernel Γ t x₁ (Function.update y α w)) u := by
    simp_rw [cdcCondKernel_apply]
    exact ((contDiff_gaussDensityCoord m S).differentiable (by simp) |>.comp
      (differentiable_update_coord y α)).differentiableAt
  have hdiff_lin : DifferentiableAt ℝ
      (fun w : ℝ ↦ (S⁻¹ *ᵥ (Function.update y α w - m)) β) u := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    by_cases hj : j = α
    · subst hj
      have heq : (fun w : ℝ ↦ S⁻¹ β j * (Function.update y j w j - m j)) =
          fun w ↦ S⁻¹ β j * (w - m j) := funext fun w ↦ by simp
      rw [heq]
      exact (differentiableAt_id.sub (differentiableAt_const _)).const_mul _
    · have heq : (fun w : ℝ ↦ S⁻¹ β j * (Function.update y α w j - m j)) =
          fun _ ↦ S⁻¹ β j * (y j - m j) := funext fun w ↦ by simp [hj]
      rw [heq]
      exact differentiableAt_const _
  have hdiff_comp : DifferentiableAt ℝ
      (fun w : ℝ ↦ coordPartial β (fun z ↦ c * cdcCondKernel Γ t x₁ z)
        (Function.update y α w)) u := by
    simp_rw [hfun_eq]
    exact (hdiff_p.const_mul (-c)).mul hdiff_lin
  have hcp_eq : coordPartial α (coordPartial β (fun z ↦ c * cdcCondKernel Γ t x₁ z))
        (Function.update y α u) =
      deriv (fun w : ℝ ↦ coordPartial β (fun z ↦ c * cdcCondKernel Γ t x₁ z)
        (Function.update y α w)) u := by
    rw [coordPartial_eq_deriv_update, Function.update_self]
    congr 1
    funext w
    rw [Function.update_idem]
  rw [hcp_eq]
  exact hdiff_comp.hasDerivAt

/-- First-order spatial differentiation under the integral sign for
`\int c(x_1) p_t(y \mid x_1)\,\nu(\mathrm{d}x_1)`. -/
theorem coordPartial_integral_cdcCondKernel {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    {c : (ι → ℝ) → ℝ} (hc_meas : Measurable c)
    (hc_int : Integrable (fun x₁ ↦ |c x₁| * (1 + ‖x₁‖)) ν) (y : ι → ℝ) (α : ι) :
    Integrable (fun x₁ ↦ coordPartial α (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z) y) ν ∧
      coordPartial α (fun z ↦ ∫ x₁, c x₁ * cdcCondKernel Γ t x₁ z ∂ν) y =
        ∫ x₁, coordPartial α (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z) y ∂ν := by
  let r : ℝ := 1 - t
  have hr : 0 < r := sub_pos.mpr ht1
  let C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r ^ (-(Fintype.card ι : ℝ))
  let K : ℝ := C₀ * ((Fintype.card ι : ℝ) * r⁻¹ ^ 2 * (1 + ‖y‖))
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hK_nn : 0 ≤ K := by positivity
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let F : ℝ → (ι → ℝ) → ℝ := fun w x₁ ↦ c x₁ * cdcCondKernel Γ t x₁ (Function.update y α w)
  let F' : ℝ → (ι → ℝ) → ℝ := fun w x₁ ↦
    coordPartial α (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z) (Function.update y α w)
  have hF_meas : ∀ w, Measurable (F w) := fun w ↦
    hc_meas.mul (measurable_cdcCondKernel_left hΓm t (Function.update y α w))
  have hF'_eq : ∀ w x₁, F' w x₁ = -c x₁ * cdcCondKernel Γ t x₁ (Function.update y α w) *
      ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α := by
    intro w x₁
    have hpd := posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1
    dsimp only [F']
    simp_rw [cdcCondKernel_apply]
    rw [coordPartial_const_mul_at, coordPartial_gaussDensityCoord hpd]
    ring
  have hF'_meas : Measurable (F' (y α)) := by
    have heq : F' (y α) = fun x₁ ↦ -c x₁ * cdcCondKernel Γ t x₁ (Function.update y α (y α)) *
        ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α (y α) - fun i ↦ t * x₁ i)) α :=
      funext (hF'_eq (y α))
    rw [heq]
    exact ((hc_meas.neg).mul (measurable_cdcCondKernel_left hΓm t _)).mul
      (measurable_mulVec_inv_cdcCondCov hΓm t _ α)
  have hF_int : Integrable (F (y α)) ν := by
    have hc_base : Integrable (fun x₁ ↦ |c x₁|) ν :=
      hc_int.mono (continuous_abs.measurable.comp hc_meas).aestronglyMeasurable
        (ae_of_all ν fun x₁ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg (c x₁)), Real.norm_eq_abs,
            abs_of_nonneg
              (mul_nonneg (abs_nonneg (c x₁)) (add_nonneg zero_le_one (norm_nonneg x₁)))]
          exact le_mul_of_one_le_right (abs_nonneg _)
            (le_add_of_nonneg_right (norm_nonneg _)))
    refine (hc_base.const_mul C₀).mono (hF_meas (y α)).aestronglyMeasurable
      (ae_of_all ν fun x₁ ↦ ?_)
    have hbd := cdcCondKernel_le_of_lower Γ hr x₁ (Function.update y α (y α))
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC₀_nn (abs_nonneg (c x₁))), abs_mul, abs_of_pos hbd.1,
      mul_comm C₀]
    exact mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _)
  have hbound : ∀ x₁, ∀ w ∈ Metric.ball (y α) 1, ‖F' w x₁‖ ≤ K * (|c x₁| * (1 + ‖x₁‖)) :=
    fun x₁ w hw ↦ by
      have hbd := cdcCondKernel_le_of_lower Γ hr x₁ (Function.update y α w)
        (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
      have hcov := (cdcCondCov_uniform_bounds (Γ := Γ x₁) (s := t) hr
        (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).2.2.2
      have hw_le : |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ
            (Function.update y α w - fun i ↦ t * x₁ i)) α| ≤
          (Fintype.card ι : ℝ) * r⁻¹ ^ 2 * ((1 + ‖y‖) * (1 + ‖x₁‖)) := by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ j : ι, (cdcCondCov (Γ x₁) t)⁻¹ α j * (Function.update y α w j - t * x₁ j)|
            ≤ ∑ j : ι, |(cdcCondCov (Γ x₁) t)⁻¹ α j * (Function.update y α w j - t * x₁ j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : ι, r⁻¹ ^ 2 * ((1 + ‖y‖) * (1 + ‖x₁‖)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hcov α j) (abs_update_sub_mul_le hw ht_abs j) (abs_nonneg _)
                (by positivity)
          _ = (Fintype.card ι : ℝ) * r⁻¹ ^ 2 * ((1 + ‖y‖) * (1 + ‖x₁‖)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [Real.norm_eq_abs, hF'_eq, abs_mul, abs_mul, abs_neg]
      calc |c x₁| * |cdcCondKernel Γ t x₁ (Function.update y α w)| *
            |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α|
          ≤ |c x₁| * C₀ * ((Fintype.card ι : ℝ) * r⁻¹ ^ 2 * ((1 + ‖y‖) * (1 + ‖x₁‖))) := by
            rw [abs_of_pos hbd.1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _)) hw_le (abs_nonneg _)
              (by positivity)
        _ = K * (|c x₁| * (1 + ‖x₁‖)) := by dsimp only [K]; ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (Metric.ball_mem_nhds (y α) zero_lt_one)
    (Filter.Eventually.of_forall fun w ↦ (hF_meas w).aestronglyMeasurable)
    hF_int hF'_meas.aestronglyMeasurable
    (ae_of_all ν hbound) (hc_int.const_mul K)
    (ae_of_all ν fun x₁ w _ ↦ hasDerivAt_const_mul_cdcCondKernel_update Γ t (c x₁) x₁ y α w)
  refine ⟨?_, ?_⟩
  · simpa only [F', Function.update_eq_self] using hderiv.1
  · rw [coordPartial_eq_deriv_update]
    simpa only [F, F', Function.update_eq_self] using hderiv.2.deriv

/-- Second-order spatial differentiation under the integral sign for
`\int c(x_1) p_t(y \mid x_1)\,\nu(\mathrm{d}x_1)`. -/
theorem coordPartial_coordPartial_integral_cdcCondKernel {ν : Measure (ι → ℝ)}
    {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {c : (ι → ℝ) → ℝ} (hc_meas : Measurable c)
    (hc_int : Integrable (fun x₁ ↦ |c x₁| * (1 + ‖x₁‖ ^ 2)) ν) (y : ι → ℝ) (α β : ι) :
    Integrable (fun x₁ ↦
        coordPartial α (coordPartial β (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z)) y) ν ∧
      coordPartial α (coordPartial β (fun z ↦ ∫ x₁, c x₁ * cdcCondKernel Γ t x₁ z ∂ν)) y =
        ∫ x₁, coordPartial α (coordPartial β (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z)) y ∂ν := by
  have hc_int1 : Integrable (fun x₁ ↦ |c x₁| * (1 + ‖x₁‖)) ν := by
    refine (hc_int.const_mul 2).mono
      ((continuous_abs.measurable.comp hc_meas).mul
        (measurable_const.add measurable_id.norm)).aestronglyMeasurable
      (ae_of_all ν fun x₁ ↦ ?_)
    have hle : 1 + ‖x₁‖ ≤ 2 * (1 + ‖x₁‖ ^ 2) := by nlinarith [sq_nonneg (‖x₁‖ - 1 / 2)]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg (c x₁)) (add_nonneg zero_le_one (norm_nonneg x₁))),
      Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (abs_nonneg (c x₁)) (add_nonneg zero_le_one (sq_nonneg ‖x₁‖))))]
    calc |c x₁| * (1 + ‖x₁‖) ≤ |c x₁| * (2 * (1 + ‖x₁‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = 2 * (|c x₁| * (1 + ‖x₁‖ ^ 2)) := by ring
  have hinner_eq : (coordPartial β (fun z ↦ ∫ x₁, c x₁ * cdcCondKernel Γ t x₁ z ∂ν)) =
      fun z ↦ ∫ x₁, coordPartial β (fun w ↦ c x₁ * cdcCondKernel Γ t x₁ w) z ∂ν :=
    funext fun z ↦ (coordPartial_integral_cdcCondKernel hΓm ht0 ht1 hc_meas hc_int1 z β).2
  rw [hinner_eq]
  let r : ℝ := 1 - t
  have hr : 0 < r := sub_pos.mpr ht1
  let C₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r ^ (-(Fintype.card ι : ℝ))
  let K₁ : ℝ := (Fintype.card ι : ℝ) * r⁻¹ ^ 2 * (1 + ‖y‖)
  let K₂ : ℝ := C₀ * (2 * K₁ ^ 2 + r⁻¹ ^ 2)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let F : ℝ → (ι → ℝ) → ℝ := fun w x₁ ↦
    coordPartial β (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z) (Function.update y α w)
  let F' : ℝ → (ι → ℝ) → ℝ := fun w x₁ ↦
    coordPartial α (coordPartial β (fun z ↦ c x₁ * cdcCondKernel Γ t x₁ z))
      (Function.update y α w)
  have hF_eq : ∀ w x₁, F w x₁ = -c x₁ * cdcCondKernel Γ t x₁ (Function.update y α w) *
      ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β := by
    intro w x₁
    have hpd := posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1
    dsimp only [F]
    simp_rw [cdcCondKernel_apply]
    rw [coordPartial_const_mul_at, coordPartial_gaussDensityCoord hpd]
    ring
  have hF'_eq : ∀ w x₁, F' w x₁ = c x₁ * cdcCondKernel Γ t x₁ (Function.update y α w) *
      (((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α *
        ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β -
        (cdcCondCov (Γ x₁) t)⁻¹ β α) := by
    intro w x₁
    have hpd := posDef_cdcCondCov_of_mem_Ico (Γ x₁) ht0 ht1
    let S : Matrix ι ι ℝ := cdcCondCov (Γ x₁) t
    let m : ι → ℝ := fun i ↦ t * x₁ i
    let z : ι → ℝ := Function.update y α w
    have h1 : coordPartial β (fun z' ↦ c x₁ * cdcCondKernel Γ t x₁ z') =
        fun z' ↦ (-c x₁ * gaussDensityCoord m S z') * (S⁻¹ *ᵥ (z' - m)) β := by
      funext z'
      simp_rw [cdcCondKernel_apply]
      rw [coordPartial_const_mul_at, coordPartial_gaussDensityCoord hpd]
      ring
    have hp_diff : DifferentiableAt ℝ (fun u ↦ gaussDensityCoord m S (Function.update z α u))
        (z α) :=
      ((contDiff_gaussDensityCoord m S).differentiable (by simp) |>.comp
        (differentiable_update_coord z α)).differentiableAt
    have hw_diff : DifferentiableAt ℝ
        (fun u ↦ (S⁻¹ *ᵥ (Function.update z α u - m)) β) (z α) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      by_cases hj : j = α
      · subst hj
        have heq : (fun u : ℝ ↦ S⁻¹ β j * (Function.update z j u j - m j)) =
            fun u ↦ S⁻¹ β j * (u - m j) := funext fun u ↦ by simp
        rw [heq]
        exact (differentiableAt_id.sub (differentiableAt_const _)).const_mul _
      · have heq : (fun u : ℝ ↦ S⁻¹ β j * (Function.update z α u j - m j)) =
            fun _ ↦ S⁻¹ β j * (z j - m j) := funext fun u ↦ by simp [hj]
        rw [heq]
        exact differentiableAt_const _
    have hw_partial : coordPartial α (fun z' ↦ (S⁻¹ *ᵥ (z' - m)) β) z = S⁻¹ β α := by
      rw [coordPartial_eq_deriv_update]
      have hterm : ∀ j : ι, HasDerivAt (fun u : ℝ ↦ S⁻¹ β j * (Function.update z α u j - m j))
          (if j = α then S⁻¹ β α else 0) (z α) := fun j ↦ by
        by_cases hj : j = α
        · subst hj
          have heq : (fun u : ℝ ↦ S⁻¹ β j * (Function.update z j u j - m j)) =
              fun u ↦ S⁻¹ β j * (u - m j) := funext fun u ↦ by simp
          rw [heq]
          simp only [ite_true]
          exact ((hasDerivAt_id (z j)).sub (hasDerivAt_const _ _)).const_mul _ |>.congr_deriv
            (by simp)
        · have heq : (fun u : ℝ ↦ S⁻¹ β j * (Function.update z α u j - m j)) =
              fun _ ↦ S⁻¹ β j * (z j - m j) := funext fun u ↦ by simp [hj]
          rw [heq]
          simp only [hj, ite_false]
          exact hasDerivAt_const _ _
      have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : ι, S⁻¹ β j * (Function.update z α u j - m j))
          (∑ j : ι, if j = α then S⁻¹ β α else 0) (z α) :=
        HasDerivAt.fun_sum fun j _ ↦ hterm j
      simpa [Matrix.mulVec, dotProduct, Finset.sum_ite_eq'] using hsum.deriv
    dsimp only [F']
    rw [h1, coordPartial_mul_at α (hp_diff.const_mul (-c x₁)) hw_diff,
      coordPartial_const_mul_at α (-c x₁) (gaussDensityCoord m S) z,
      coordPartial_gaussDensityCoord hpd m z α, hw_partial, cdcCondKernel_apply]
    ring
  have hF_meas : ∀ w, Measurable (F w) := fun w ↦ by
    have heq : F w = fun x₁ ↦ -c x₁ * cdcCondKernel Γ t x₁ (Function.update y α w) *
        ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β :=
      funext (hF_eq w)
    rw [heq]
    exact ((hc_meas.neg).mul (measurable_cdcCondKernel_left hΓm t _)).mul
      (measurable_mulVec_inv_cdcCondCov hΓm t _ β)
  have hF'_meas : Measurable (F' (y α)) := by
    have heq : F' (y α) = fun x₁ ↦ c x₁ * cdcCondKernel Γ t x₁ (Function.update y α (y α)) *
        (((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α (y α) - fun i ↦ t * x₁ i)) α *
          ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α (y α) - fun i ↦ t * x₁ i)) β -
          (cdcCondCov (Γ x₁) t)⁻¹ β α) := funext (hF'_eq (y α))
    rw [heq]
    refine (hc_meas.mul (measurable_cdcCondKernel_left hΓm t _)).mul ?_
    exact ((measurable_mulVec_inv_cdcCondCov hΓm t _ α).mul
      (measurable_mulVec_inv_cdcCondCov hΓm t _ β)).sub
      ((Matrix.measurable_apply (i := β) (j := α)).comp (measurable_cdcCondCov_inv hΓm t))
  have hF_int : Integrable (F (y α)) ν := by
    simpa only [F, Function.update_eq_self] using
      (coordPartial_integral_cdcCondKernel hΓm ht0 ht1 hc_meas hc_int1 y β).1
  have hbound : ∀ x₁, ∀ w ∈ Metric.ball (y α) 1, ‖F' w x₁‖ ≤ K₂ * (|c x₁| * (1 + ‖x₁‖ ^ 2)) :=
    fun x₁ w hw ↦ by
      have hbd := cdcCondKernel_le_of_lower Γ hr x₁ (Function.update y α w)
        (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)
      have hcov := (cdcCondCov_uniform_bounds (Γ := Γ x₁) (s := t) hr
        (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).2.2.2
      have hw_le : ∀ q : ι, |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ
            (Function.update y α w - fun i ↦ t * x₁ i)) q| ≤ K₁ * (1 + ‖x₁‖) := fun q ↦ by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ j : ι, (cdcCondCov (Γ x₁) t)⁻¹ q j * (Function.update y α w j - t * x₁ j)|
            ≤ ∑ j : ι, |(cdcCondCov (Γ x₁) t)⁻¹ q j * (Function.update y α w j - t * x₁ j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : ι, r⁻¹ ^ 2 * ((1 + ‖y‖) * (1 + ‖x₁‖)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hcov q j) (abs_update_sub_mul_le hw ht_abs j) (abs_nonneg _)
                (by positivity)
          _ = K₁ * (1 + ‖x₁‖) := by
              simp [Finset.sum_const, nsmul_eq_mul, K₁]; ring
      have hsq : (1 + ‖x₁‖) ^ 2 ≤ 2 * (1 + ‖x₁‖ ^ 2) := by nlinarith [sq_nonneg (‖x₁‖ - 1)]
      have hquad : |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ
            (Function.update y α w - fun i ↦ t * x₁ i)) α *
          ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β -
          (cdcCondCov (Γ x₁) t)⁻¹ β α| ≤
          (2 * K₁ ^ 2 + r⁻¹ ^ 2) * (1 + ‖x₁‖ ^ 2) := by
        calc |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α *
              ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β -
              (cdcCondCov (Γ x₁) t)⁻¹ β α|
            ≤ |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α *
                ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β| +
              |(cdcCondCov (Γ x₁) t)⁻¹ β α| := abs_sub _ _
          _ ≤ (K₁ * (1 + ‖x₁‖)) * (K₁ * (1 + ‖x₁‖)) + r⁻¹ ^ 2 := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul (hw_le α) (hw_le β) (abs_nonneg _) (by positivity))
                (hcov β α)
          _ = K₁ ^ 2 * (1 + ‖x₁‖) ^ 2 + r⁻¹ ^ 2 := by ring
          _ ≤ K₁ ^ 2 * (2 * (1 + ‖x₁‖ ^ 2)) + r⁻¹ ^ 2 * (1 + ‖x₁‖ ^ 2) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) ?_
              exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
          _ = (2 * K₁ ^ 2 + r⁻¹ ^ 2) * (1 + ‖x₁‖ ^ 2) := by ring
      rw [Real.norm_eq_abs, hF'_eq, abs_mul, abs_mul]
      calc |c x₁| * |cdcCondKernel Γ t x₁ (Function.update y α w)| *
            |((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) α *
              ((cdcCondCov (Γ x₁) t)⁻¹ *ᵥ (Function.update y α w - fun i ↦ t * x₁ i)) β -
              (cdcCondCov (Γ x₁) t)⁻¹ β α|
          ≤ |c x₁| * C₀ * ((2 * K₁ ^ 2 + r⁻¹ ^ 2) * (1 + ‖x₁‖ ^ 2)) := by
            rw [abs_of_pos hbd.1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg _)) hquad
              (abs_nonneg _) (by positivity)
        _ = K₂ * (|c x₁| * (1 + ‖x₁‖ ^ 2)) := by dsimp only [K₂]; ring
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (Metric.ball_mem_nhds (y α) zero_lt_one)
    (Filter.Eventually.of_forall fun w ↦ (hF_meas w).aestronglyMeasurable)
    hF_int hF'_meas.aestronglyMeasurable
    (ae_of_all ν hbound) (hc_int.const_mul K₂)
    (ae_of_all ν fun x₁ w _ ↦
      hasDerivAt_coordPartial_const_mul_cdcCondKernel_update Γ ht0 ht1 (c x₁) x₁ y α β w)
  refine ⟨?_, ?_⟩
  · simpa only [F', Function.update_eq_self] using hderiv.1
  · rw [coordPartial_eq_deriv_update]
    simpa only [F, F', Function.update_eq_self] using hderiv.2.deriv

end SpatialDifferentiation

section TimeDifferentiation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form time derivative `\partial_s p_s(x \mid x_1)` of the CDC-FM conditional Gaussian
kernel. -/
def cdcCondKernelTimeDeriv (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ)
    (x₁ x : ι → ℝ) : ℝ :=
  cdcCondKernel Γ s x₁ x *
    (-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
      x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
      (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
        (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
          (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i))))

theorem cdcCondKernelTimeDeriv_def (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ) :
    cdcCondKernelTimeDeriv Γ s = fun x₁ x ↦
      cdcCondKernel Γ s x₁ x *
        (-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
          x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
          (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
            (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
              (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))) := by
  funext x₁ x; rw [cdcCondKernelTimeDeriv]

@[simp]
theorem cdcCondKernelTimeDeriv_apply (Γ : (ι → ℝ) → Matrix ι ι ℝ) (s : ℝ)
    (x₁ x : ι → ℝ) :
    cdcCondKernelTimeDeriv Γ s x₁ x =
      cdcCondKernel Γ s x₁ x *
        (-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
          x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
          (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
            (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
              (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))) := by
  rw [cdcCondKernelTimeDeriv]

/-- Time differentiability of `u ↦ cdcCondKernel Γ u x₁ x` under any positive spectral lower
bound on `cdcSqrtFactor (Γ x₁) s`. -/
theorem hasDerivAt_cdcCondKernel_of_lower (Γ : (ι → ℝ) → Matrix ι ι ℝ) {s r : ℝ}
    (hr : 0 < r) (x₁ x : ι → ℝ)
    (hlow : ∀ v : ι → ℝ, r * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor (Γ x₁) s *ᵥ v)) :
    HasDerivAt (fun u ↦ cdcCondKernel Γ u x₁ x) (cdcCondKernelTimeDeriv Γ s x₁ x) s := by
  have hm : HasDerivAt (fun u i ↦ u * x₁ i) x₁ s :=
    hasDerivAt_pi.mpr fun i ↦ ((hasDerivAt_id s).mul_const (x₁ i)).congr_deriv (by simp)
  have hS : HasDerivAt (cdcCondCov (Γ x₁)) (cdcCondCovDeriv (Γ x₁) s) s := by
    rw [cdcCondCovDeriv_def]
    exact hasDerivAt_cdcCondCov (Γ x₁) s
  have hpd := (cdcCondCov_uniform_bounds hr hlow).1
  simp_rw [cdcCondKernel_apply, cdcCondKernelTimeDeriv_apply, cdcCondKernel_apply]
  exact hasDerivAt_gaussDensityCoord hm hS hpd x

/-- Measurability of `x₁ ↦ cdcCondKernelTimeDeriv Γ s x₁ x` for measurable `Γ`. -/
theorem measurable_cdcCondKernelTimeDeriv {Γ : (ι → ℝ) → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (s : ℝ) (x : ι → ℝ) :
    Measurable (fun x₁ ↦ cdcCondKernelTimeDeriv Γ s x₁ x) := by
  have hm_inv := measurable_cdcCondCov_inv hΓm s
  have hm_deriv := measurable_cdcCondCovDeriv hΓm s
  have hm_tr :
      Measurable (fun x₁ ↦ ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      ((Matrix.measurable_apply (i := i) (j := k)).comp hm_inv).mul
        ((Matrix.measurable_apply (i := k) (j := i)).comp hm_deriv)
  have hm_drift : Measurable
      (fun x₁ ↦ x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i))) := by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).mul (measurable_mulVec_inv_cdcCondCov hΓm s x i)
  have hm_triple : Measurable (fun x₁ i l ↦
      ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s * (cdcCondCov (Γ x₁) s)⁻¹) i l) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hm_inv).mul
          ((Matrix.measurable_apply (i := j) (j := k)).comp hm_deriv)).mul
        ((Matrix.measurable_apply (i := k) (j := l)).comp hm_inv)
  have hm_quad : Measurable (fun x₁ ↦ (x - fun i ↦ s * x₁ i) ⬝ᵥ
      (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s * (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ
        (x - fun i ↦ s * x₁ i))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hi : Measurable (fun x₁ : ι → ℝ ↦ x i - s * x₁ i) := by fun_prop
    refine hi.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
    have hl : Measurable (fun x₁ : ι → ℝ ↦ x l - s * x₁ l) := by fun_prop
    exact ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hm_triple)).mul hl
  have heq : (fun x₁ ↦ cdcCondKernelTimeDeriv Γ s x₁ x) = fun x₁ ↦ cdcCondKernel Γ s x₁ x *
      (-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
        x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
        (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
          (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
            (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))) :=
    funext fun x₁ ↦ cdcCondKernelTimeDeriv_apply Γ s x₁ x
  rw [heq]
  exact (measurable_cdcCondKernel_left hΓm s x).mul
    (((hm_tr.const_mul _).add hm_drift).add (hm_quad.const_mul _))

/-- Polynomial domination bound for `|cdcCondKernelTimeDeriv Γ s x₁ x|` in `(1 + ‖x₁‖^2)` and
`(1 + ‖CFC.sqrt (Γ x₁)‖_F^2)`. -/
theorem abs_cdcCondKernelTimeDeriv_le {Γ : (ι → ℝ) → Matrix ι ι ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (x : ι → ℝ) {s : ℝ} (hs : |s| ≤ 2) (x₁ : ι → ℝ)
    (hlow : ∀ v : ι → ℝ, r₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cdcSqrtFactor (Γ x₁) s *ᵥ v)) :
    |cdcCondKernelTimeDeriv Γ s x₁ x| ≤
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * r₀ ^ (-(Fintype.card ι : ℝ)) *
        (6 * (Fintype.card ι : ℝ) ^ 3 * r₀⁻¹ ^ 2 +
          2 * (Fintype.card ι : ℝ) ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
          12 * (Fintype.card ι : ℝ) ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2)) *
        ((1 + ‖x₁‖ ^ 2) * (1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2)) := by
  let d : ℝ := Fintype.card ι
  let mF2 : ℝ := 1 + ‖fun a b ↦ CFC.sqrt (Γ x₁) a b‖ ^ 2
  let n2 : ℝ := 1 + ‖x₁‖ ^ 2
  have hmF2_ge : 1 ≤ mF2 := le_add_of_nonneg_right (sq_nonneg _)
  have hn2_ge : 1 ≤ n2 := le_add_of_nonneg_right (sq_nonneg _)
  have hbd := cdcCondKernel_le_of_lower Γ hr₀ x₁ x hlow
  have hcov := (cdcCondCov_uniform_bounds hr₀ hlow).2.2.2
  have hS'_le : ∀ i j : ι, |cdcCondCovDeriv (Γ x₁) s i j| ≤ 12 * d * mF2 :=
    norm_cdcCondCovDeriv_le hs
  have hu_le : ∀ i : ι, |x i - s * x₁ i| ≤ (‖x‖ + 2) * (1 + ‖x₁‖) := fun i ↦ by
    have h1 : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    have h2 : |s * x₁ i| ≤ 2 * ‖x₁‖ := by
      rw [abs_mul]; exact mul_le_mul hs (norm_le_pi_norm x₁ i) (abs_nonneg _) (by norm_num)
    calc |x i - s * x₁ i| ≤ |x i| + |s * x₁ i| := abs_sub _ _
      _ ≤ ‖x‖ + 2 * ‖x₁‖ := add_le_add h1 h2
      _ ≤ (‖x‖ + 2) * (1 + ‖x₁‖) := by nlinarith [norm_nonneg x, norm_nonneg x₁]
  have htr : |(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace| ≤
      6 * d ^ 3 * r₀⁻¹ ^ 2 * (n2 * mF2) := by
    have htr0 : |((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace| ≤
        d ^ 2 * (r₀⁻¹ ^ 2 * (12 * d * mF2)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      calc |∑ i : ι, ∑ k : ι, (cdcCondCov (Γ x₁) s)⁻¹ i k * cdcCondCovDeriv (Γ x₁) s k i|
          ≤ ∑ i : ι, |∑ k : ι, (cdcCondCov (Γ x₁) s)⁻¹ i k * cdcCondCovDeriv (Γ x₁) s k i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, d * (r₀⁻¹ ^ 2 * (12 * d * mF2)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc |∑ k : ι, (cdcCondCov (Γ x₁) s)⁻¹ i k * cdcCondCovDeriv (Γ x₁) s k i|
                ≤ ∑ k : ι, |(cdcCondCov (Γ x₁) s)⁻¹ i k * cdcCondCovDeriv (Γ x₁) s k i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : ι, r₀⁻¹ ^ 2 * (12 * d * mF2) := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul (hcov i k) (hS'_le k i) (abs_nonneg _) (by positivity)
              _ = d * (r₀⁻¹ ^ 2 * (12 * d * mF2)) := by simp [Finset.sum_const, nsmul_eq_mul, d]
        _ = d ^ 2 * (r₀⁻¹ ^ 2 * (12 * d * mF2)) := by
            simp [Finset.sum_const, nsmul_eq_mul, d]; ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace|
        ≤ (1 / 2 : ℝ) * (d ^ 2 * (r₀⁻¹ ^ 2 * (12 * d * mF2))) :=
          mul_le_mul_of_nonneg_left htr0 (by positivity)
      _ = 6 * d ^ 3 * r₀⁻¹ ^ 2 * (1 * mF2) := by ring
      _ ≤ 6 * d ^ 3 * r₀⁻¹ ^ 2 * (n2 * mF2) := by gcongr
  have hdrift : |x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i))| ≤
      2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (n2 * mF2) := by
    have hdot := abs_dotProduct_mulVec_le (norm_nonneg x₁) (by positivity)
      (fun i ↦ norm_le_pi_norm x₁ i) hu_le hcov
    have hn_sq : ‖x₁‖ * (1 + ‖x₁‖) ≤ 2 * n2 := by nlinarith [sq_nonneg (‖x₁‖ - 1)]
    calc |x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i))|
        ≤ d ^ 2 * ‖x₁‖ * r₀⁻¹ ^ 2 * ((‖x‖ + 2) * (1 + ‖x₁‖)) := hdot
      _ = d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (‖x₁‖ * (1 + ‖x₁‖)) := by ring
      _ ≤ d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (2 * n2) := by gcongr
      _ = 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (n2 * 1) := by ring
      _ ≤ 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (n2 * mF2) := by gcongr
  have hquad : |(1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
        (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
          (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))| ≤
      12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2 * (n2 * mF2) := by
    have hM_le : ∀ i l : ι,
        |((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s * (cdcCondCov (Γ x₁) s)⁻¹) i l| ≤
        d ^ 2 * r₀⁻¹ ^ 4 * (12 * d * mF2) := fun i l ↦ by
      simp only [Matrix.mul_apply]
      calc |∑ k : ι, (∑ j : ι, (cdcCondCov (Γ x₁) s)⁻¹ i j * cdcCondCovDeriv (Γ x₁) s j k) *
            (cdcCondCov (Γ x₁) s)⁻¹ k l|
          ≤ ∑ k : ι, |(∑ j : ι, (cdcCondCov (Γ x₁) s)⁻¹ i j * cdcCondCovDeriv (Γ x₁) s j k) *
              (cdcCondCov (Γ x₁) s)⁻¹ k l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : ι, (d * (r₀⁻¹ ^ 2 * (12 * d * mF2))) * r₀⁻¹ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul ?_ (hcov k l) (abs_nonneg _) (by positivity)
            calc |∑ j : ι, (cdcCondCov (Γ x₁) s)⁻¹ i j * cdcCondCovDeriv (Γ x₁) s j k|
                ≤ ∑ j : ι, |(cdcCondCov (Γ x₁) s)⁻¹ i j * cdcCondCovDeriv (Γ x₁) s j k| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : ι, r₀⁻¹ ^ 2 * (12 * d * mF2) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul (hcov i j) (hS'_le j k) (abs_nonneg _) (by positivity)
              _ = d * (r₀⁻¹ ^ 2 * (12 * d * mF2)) := by simp [Finset.sum_const, nsmul_eq_mul, d]
        _ = d ^ 2 * r₀⁻¹ ^ 4 * (12 * d * mF2) := by
            simp [Finset.sum_const, nsmul_eq_mul, d]; ring
    have hdot := abs_dotProduct_mulVec_le (by positivity) (by positivity)
      hu_le hu_le hM_le
    have hsq : (1 + ‖x₁‖) ^ 2 ≤ 2 * n2 := by nlinarith [sq_nonneg (‖x₁‖ - 1)]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |(x - fun i ↦ s * x₁ i) ⬝ᵥ
          (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s * (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ
            (x - fun i ↦ s * x₁ i))|
        ≤ (1 / 2 : ℝ) * (d ^ 2 * ((‖x‖ + 2) * (1 + ‖x₁‖)) *
            (d ^ 2 * r₀⁻¹ ^ 4 * (12 * d * mF2)) * ((‖x‖ + 2) * (1 + ‖x₁‖))) :=
          mul_le_mul_of_nonneg_left hdot (by positivity)
      _ = 6 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2 * ((1 + ‖x₁‖) ^ 2 * mF2) := by ring
      _ ≤ 6 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2 * ((2 * n2) * mF2) := by gcongr
      _ = 12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2 * (n2 * mF2) := by ring
  rw [cdcCondKernelTimeDeriv_apply, abs_mul, abs_of_pos hbd.1]
  have hsum_abs : |-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
        x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
        (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
          (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
            (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))| ≤
      (6 * d ^ 3 * r₀⁻¹ ^ 2 + 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
        12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2) * (n2 * mF2) := by
    have htr' : |-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace| ≤
        6 * d ^ 3 * r₀⁻¹ ^ 2 * (n2 * mF2) := by
      simpa only [neg_mul, abs_neg] using htr
    calc |-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
            x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
            (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
              (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
                (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))|
        ≤ |-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
              x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i))| +
            |(1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
              (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
                (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))| := abs_add_le _ _
      _ ≤ (|-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace| +
              |x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i))|) +
            |(1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
              (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
                (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (6 * d ^ 3 * r₀⁻¹ ^ 2 * (n2 * mF2) +
              2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) * (n2 * mF2)) +
            12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2 * (n2 * mF2) :=
          add_le_add (add_le_add htr' hdrift) hquad
      _ = (6 * d ^ 3 * r₀⁻¹ ^ 2 + 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
            12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2) * (n2 * mF2) := by ring
  calc cdcCondKernel Γ s x₁ x *
        |-(1 / 2 : ℝ) * ((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s).trace +
          x₁ ⬝ᵥ ((cdcCondCov (Γ x₁) s)⁻¹ *ᵥ (x - fun i ↦ s * x₁ i)) +
          (1 / 2 : ℝ) * ((x - fun i ↦ s * x₁ i) ⬝ᵥ
            (((cdcCondCov (Γ x₁) s)⁻¹ * cdcCondCovDeriv (Γ x₁) s *
              (cdcCondCov (Γ x₁) s)⁻¹) *ᵥ (x - fun i ↦ s * x₁ i)))|
      ≤ ((2 * Real.pi) ^ (-d / 2) * r₀ ^ (-d)) *
          ((6 * d ^ 3 * r₀⁻¹ ^ 2 + 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
            12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2) * (n2 * mF2)) :=
        mul_le_mul hbd.2 hsum_abs (abs_nonneg _) (by positivity)
    _ = ((2 * Real.pi) ^ (-d / 2) * r₀ ^ (-d) *
          (6 * d ^ 3 * r₀⁻¹ ^ 2 + 2 * d ^ 2 * r₀⁻¹ ^ 2 * (‖x‖ + 2) +
            12 * d ^ 5 * r₀⁻¹ ^ 4 * (‖x‖ + 2) ^ 2)) * (n2 * mF2) := by ring

/-- Pointwise conditional Fokker–Planck identity matching `cdcCondKernelTimeDeriv` for every
`t ∈ [0, 1)` and arbitrary `Γ`. -/
theorem cdcCondKernel_fokkerPlanck (Γ : (ι → ℝ) → Matrix ι ι ℝ) (x₁ : ι → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ι → ℝ) :
    -(∑ α : ι, coordPartial α (fun z ↦ x₁ α * cdcCondKernel Γ t x₁ z) x) +
        (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β
          (fun z ↦ cdcCondCovDeriv (Γ x₁) t α β * cdcCondKernel Γ t x₁ z)) x =
      cdcCondKernelTimeDeriv Γ t x₁ x := by
  have hdrv : deriv (fun s ↦ cdcCondKernel Γ s x₁ x) t = cdcCondKernelTimeDeriv Γ t x₁ x :=
    (hasDerivAt_cdcCondKernel_of_lower Γ (sub_pos.mpr ht1) x₁ x
      (fun v ↦ cdcSqrtFactor_lower_of_nonneg ht0 v)).deriv
  have hfp := cdcCondCov_fokkerPlanck (Γ x₁) x₁ ht0 ht1 x
  rw [ProbabilityTheory.fokkerPlanckOperator_apply] at hfp
  simp_rw [cdcCondKernel_apply, cdcCondCovDeriv_apply]
  rw [← hfp]
  simp_rw [← cdcCondKernel_apply]
  exact hdrv

end TimeDifferentiation

section OneSidedParametricIntegral

/-- One-sided dominated differentiation under the integral sign within `[0, 1)`. -/
theorem hasDerivWithinAt_integral_Ico_of_deriv_le {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {F F' : ℝ → E → ℝ} {bound : E → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hF_meas : ∀ s ∈ Icc (t / 2) ((t + 1) / 2), AEStronglyMeasurable (F s) ν)
    (hF_int : ∀ s ∈ Icc (t / 2) ((t + 1) / 2), Integrable (F s) ν)
    (hF'_meas : AEStronglyMeasurable (F' t) ν)
    (hbound : ∀ᵐ x₁ ∂ν, ∀ s ∈ Icc (t / 2) ((t + 1) / 2), ‖F' s x₁‖ ≤ bound x₁)
    (bound_int : Integrable bound ν)
    (hdiff : ∀ᵐ x₁ ∂ν, ∀ s ∈ Icc (t / 2) ((t + 1) / 2), HasDerivAt (fun u ↦ F u x₁) (F' s x₁) s) :
    Integrable (F' t) ν ∧
      HasDerivWithinAt (fun s ↦ ∫ x₁, F s x₁ ∂ν) (∫ x₁, F' t x₁ ∂ν) (Ico 0 1) t := by
  let s₀ : Set ℝ := Icc (t / 2) ((t + 1) / 2)
  have ht_mem : t ∈ s₀ := ⟨by linarith, by linarith⟩
  have hF'_int : Integrable (F' t) ν :=
    bound_int.mono hF'_meas (hbound.mono fun x₁ hx ↦ (hx t ht_mem).trans (Real.le_norm_self _))
  refine ⟨hF'_int, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hs₀_mem : s₀ ∈ 𝓝[Ico 0 1 \ {t}] t := by
    by_cases ht_zero : t = 0
    · subst ht_zero
      refine mem_nhdsWithin.mpr ⟨Iio (1 / 2 : ℝ), isOpen_Iio, by norm_num, fun u hu ↦ ?_⟩
      have hlt : u < 1 / 2 := hu.1
      have hge : 0 ≤ u := hu.2.1.1
      exact ⟨by linarith, by linarith⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      refine mem_nhdsWithin.mpr
        ⟨Ioo (t / 2) ((t + 1) / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun u hu ↦ ?_⟩
      exact ⟨hu.1.1.le, hu.1.2.le⟩
  have hslope_eq : ∀ᶠ s in 𝓝[Ico 0 1 \ {t}] t,
      slope (fun u ↦ ∫ x₁, F u x₁ ∂ν) t s =
        ∫ x₁, (s - t)⁻¹ * (F s x₁ - F t x₁) ∂ν := by
    filter_upwards [hs₀_mem] with s hs
    rw [slope_def_module, ← integral_sub (hF_int s hs) (hF_int t ht_mem), ← integral_smul]
    simp only [smul_eq_mul]
  have hlim_int : Tendsto (fun s ↦ ∫ x₁, (s - t)⁻¹ * (F s x₁ - F t x₁) ∂ν)
      (𝓝[Ico 0 1 \ {t}] t) (𝓝 (∫ x₁, F' t x₁ ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ bound_int ?_
    · filter_upwards [hs₀_mem] with s hs
      exact ((hF_meas s hs).sub (hF_meas t ht_mem)).const_mul _
    · filter_upwards [hs₀_mem, self_mem_nhdsWithin] with s hs hne
      filter_upwards [hdiff, hbound] with x₁ hx_diff hx_bd
      have hmv : ‖F s x₁ - F t x₁‖ ≤ bound x₁ * ‖s - t‖ :=
        (convex_Icc (t / 2) ((t + 1) / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ (hx_diff u hu).hasDerivWithinAt) (fun u hu ↦ hx_bd u hu) ht_mem hs
      have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr (by simpa using hne.2)
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      calc |s - t|⁻¹ * |F s x₁ - F t x₁|
          ≤ |s - t|⁻¹ * (bound x₁ * |s - t|) :=
            mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (abs_nonneg _))
        _ = bound x₁ := by
            rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hst_ne), mul_one]
    · filter_upwards [hdiff] with x₁ hx_diff
      have hslope_tend : Tendsto (slope (fun u ↦ F u x₁) t) (𝓝[Ico 0 1 \ {t}] t)
          (𝓝 (F' t x₁)) :=
        (hasDerivWithinAt_iff_tendsto_slope (s := Ico 0 1)).mp
          (hx_diff t ht_mem).hasDerivWithinAt
      have heq : (fun s ↦ (s - t)⁻¹ * (F s x₁ - F t x₁)) = slope (fun u ↦ F u x₁) t :=
        funext fun s ↦ by rw [slope_def_module, smul_eq_mul]
      rw [heq]
      exact hslope_tend
  exact hlim_int.congr' (hslope_eq.mono fun s hs ↦ hs.symm)

end OneSidedParametricIntegral

end Papers.arxiv_2510_05930

end
