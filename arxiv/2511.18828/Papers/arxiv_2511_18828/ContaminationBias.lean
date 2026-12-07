module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18828.Defs
public import PaperLib.MeasureTheory.OptimalTransport.PowerCostDisplacement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Contamination Bias Interpolation Bounds and Displacement Density Control

Linear-interpolation analysis of the kernel density contamination bias (`arXiv:2511.18828`,
Section 3.3, `GPT.tex:371-441`), unconditional `r = 1` Kantorovich–Rubinstein bias control,
and displacement-interpolation density bounds for `(q, r) = (2, 2)` and general `(q, r)`.

## Main results

* `Papers.arxiv_2511_18828.hasDerivAt_integral_lineMap`: pointwise derivative identity along
  the linear displacement interpolation `(1 - t) • y + t • T y` (`GPT.tex:377-380`).
* `Papers.arxiv_2511_18828.integral_sub_integral_eq_integral_fderiv_lineMap`: fundamental
  theorem of calculus identity along the linear displacement interpolation `(1 - t) • y + t • T y`
  for `C^1` compactly supported test functions.
* `Papers.arxiv_2511_18828.abs_integral_sub_integral_le_cauchySchwarz` and
  `Papers.arxiv_2511_18828.abs_integral_sub_integral_le_cauchySchwarz_wassersteinTwo`:
  Cauchy–Schwarz `W_2` interpolation bounds for `C^1` compactly supported test functions, both
  for an arbitrary transport map `T` and combined with Brenier's optimal transport map.
* `Papers.arxiv_2511_18828.abs_kernel_contamination_bias_le_of_bounded_interp`,
  `Papers.arxiv_2511_18828.abs_kernel_contamination_bias_le_of_lipschitz`, and
  `Papers.arxiv_2511_18828.abs_kernel_contamination_bias_le_wassersteinOne`: `W_{q,r}` kernel
  contamination bias bounds for `r ∈ (1, ∞)` under uniform interpolant density envelope `M_ρ`,
  and for `r = 1` unconditionally via Kantorovich–Rubinstein duality.
* `Papers.arxiv_2511_18828.exists_brenier_transport_bounded_interp_density`: unconditional
  existence of the Brenier optimal transport map `T` for `(q, r) = (2, 2)` satisfying the
  interpolant density bound `max M_f M_fTilde` on `(0, 1)`.
* `Papers.arxiv_2511_18828.wassersteinEDist_two_le_sqrt_mul` and
  `Papers.arxiv_2511_18828.exists_powerCost_transport_bounded_interp_density`: norm-equivalence
  comparison `W_{2, r} ≤ √p · W_{q, r}` and general `(q, r)` displacement-interpolation density
  control for `1 ≤ p`, `q ∈ [1, ∞]`, and `1 < r`.

## Source correspondence

* Section 3.3 (`GPT.tex:371-441`): linear interpolation `S_t(y) = (1 - t) y + t T(y)`,
  Cauchy–Schwarz / Hölder dual-norm bounds, and displacement-interpolant density control.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section DensityIntegration

/-- Integrating a real-valued function against `densityMeasure f` equals integrating against
`f` with respect to Lebesgue `volume`. -/
lemma integral_densityMeasure {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (g : EuclideanSpace ℝ (Fin p) → ℝ) :
    ∫ y, g y ∂(densityMeasure f) = ∫ y, g y * f y := by
  have hae : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable
  rw [densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hae (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.1 y), smul_eq_mul, mul_comm]

end DensityIntegration

section LineInterpolation

/-- Joint product integrability of `(t, y) ↦ fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y`
on `(0, 1) × ℝ^p`. -/
lemma fderiv_lineMap_integrable_prod {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_int : Integrable (fun y ↦ ‖T y - y‖ * f y))
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Integrable (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) ↦
      fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  obtain ⟨C, hC⟩ := (hφ_supp.fderiv ℝ).exists_bound_of_continuous
    (hφ_diff.continuous_fderiv one_ne_zero)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (y : EuclideanSpace ℝ (Fin p)) ↦
        fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
    have h1 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin p) ↦
        fderiv ℝ φ ((1 - z.1) • z.2 + z.1 • T z.2) (T z.2 - z.2) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        (((hφ_diff.continuous_fderiv one_ne_zero).measurable.comp
          (((measurable_const.sub measurable_fst).smul measurable_snd).add
            (measurable_fst.smul (hT_meas.comp measurable_snd)))).prodMk
          ((hT_meas.comp measurable_snd).sub measurable_snd))
    exact h1.aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable.comp_snd
  have hdom : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin p) ↦
      (1 : ℝ) * (C * (‖T z.2 - z.2‖ * f z.2))) ((volume.restrict (Ioc 0 1)).prod volume) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mul_prod
      (hT_int.const_mul C)
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 z.2), one_mul]
  calc |fderiv ℝ φ ((1 - z.1) • z.2 + z.1 • T z.2) (T z.2 - z.2)| * f z.2
      ≤ (‖fderiv ℝ φ ((1 - z.1) • z.2 + z.1 • T z.2)‖ * ‖T z.2 - z.2‖) * f z.2 := by
        gcongr
        · exact hf.1 z.2
        · exact (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ C * (‖T z.2 - z.2‖ * f z.2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) (hf.1 z.2)

/-- **Pointwise derivative identity along linear displacement interpolation (`GPT.tex:377-380`).**
For a probability density `f`, a measurable transport map `T` satisfying
`∫ ‖T y - y‖ f(y) dy < ∞`, a `C^1` compactly supported test function `φ`, and every `t : ℝ`,
`d/dt ∫ φ((1 - t) • y + t • T y) f(y) dy = ∫ Dφ((1 - t) • y + t • T y)(T y - y) f(y) dy`. -/
theorem hasDerivAt_integral_lineMap {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : IsProbDensity f)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_int : Integrable (fun y ↦ ‖T y - y‖ * f y))
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ y, φ ((1 - s) • y + s • T y) * f y)
      (∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y)
      t := by
  let F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ := fun s y ↦ φ ((1 - s) • y + s • T y) * f y
  let F' : ℝ → EuclideanSpace ℝ (Fin p) → ℝ :=
    fun s y ↦ fderiv ℝ φ ((1 - s) • y + s • T y) (T y - y) * f y
  obtain ⟨B, hB⟩ := hφ_supp.exists_bound_of_continuous hφ_diff.continuous
  obtain ⟨C, hC⟩ := (hφ_supp.fderiv ℝ).exists_bound_of_continuous
    (hφ_diff.continuous_fderiv one_ne_zero)
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    (hφ_diff.continuous.measurable.comp
      ((measurable_id.const_smul (1 - s)).add
        (hT_meas.const_smul s))).aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable
  have hF_int : Integrable (F t) volume :=
    (hf.2.1.const_mul B).mono' (hF_meas t) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 y)]
      exact mul_le_mul_of_nonneg_right (hB _) (hf.1 y))
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (isBoundedBilinearMap_apply.continuous.measurable.comp
      (((hφ_diff.continuous_fderiv one_ne_zero).measurable.comp
        ((measurable_id.const_smul (1 - t)).add (hT_meas.const_smul t))).prodMk
        (hT_meas.sub measurable_id))).aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ s ∈ (univ : Set ℝ), ‖F' s y‖ ≤ C * (‖T y - y‖ * f y) :=
    ae_of_all _ fun y s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 y)]
      calc |fderiv ℝ φ ((1 - s) • y + s • T y) (T y - y)| * f y
          ≤ (‖fderiv ℝ φ ((1 - s) • y + s • T y)‖ * ‖T y - y‖) * f y := by
            gcongr
            · exact hf.1 y
            · exact (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ C * (‖T y - y‖ * f y) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) (hf.1 y)
  have hdiff : ∀ᵐ y ∂volume, ∀ s ∈ (univ : Set ℝ), HasDerivAt (F · y) (F' s y) s :=
    ae_of_all _ fun y s _ ↦
      ((hφ_diff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
        ((((hasDerivAt_id s).const_sub 1).smul_const y).add
          ((hasDerivAt_id s).smul_const (T y)) |>.congr_deriv (by module))).mul_const (f y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas hbound (hT_int.const_mul C) hdiff).2

/-- **Line-interpolation identity for contamination bias (`GPT.tex:371-390`).** For probability
densities `f, fTilde`, a measurable transport map `T` pushing `densityMeasure f` to
`densityMeasure fTilde`, and a `C^1` compactly supported test function `φ`,
`∫ φ f̃ - ∫ φ f = ∫₀¹ ∫ Dφ((1 - t)y + t T(y))(T(y) - y) f(y) dy dt`. -/
theorem integral_sub_integral_eq_integral_fderiv_lineMap {p : ℕ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_map : (densityMeasure f).map T = densityMeasure fTilde)
    (hT_int : Integrable (fun y ↦ ‖T y - y‖ * f y))
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ y, φ y * fTilde y) - ∫ y, φ y * f y =
      ∫ t in (0 : ℝ)..1, ∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y := by
  obtain ⟨B, hB⟩ := hφ_supp.exists_bound_of_continuous hφ_diff.continuous
  have hint1 : Integrable (fun y ↦ φ (T y) * f y) :=
    (hf.2.1.const_mul B).mono'
      ((hφ_diff.continuous.measurable.comp hT_meas).aestronglyMeasurable.mul
        hf.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 y)]
        exact mul_le_mul_of_nonneg_right (hB (T y)) (hf.1 y))
  have hint2 : Integrable (fun y ↦ φ y * f y) :=
    (hf.2.1.const_mul B).mono'
      (hφ_diff.continuous.aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 y)]
        exact mul_le_mul_of_nonneg_right (hB y) (hf.1 y))
  have hpush : ∫ y, φ y * fTilde y = ∫ y, φ (T y) * f y := by
    rw [← integral_densityMeasure hfTilde, ← hT_map,
      integral_map hT_meas.aemeasurable hφ_diff.continuous.aestronglyMeasurable,
      integral_densityMeasure hf]
  have hftc (y : EuclideanSpace ℝ (Fin p)) :
      (φ (T y) - φ y) * f y =
        ∫ t in (0 : ℝ)..1, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ ((1 - s) • y + s • T y))
          (fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y)) t := fun t _ ↦
      (hφ_diff.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        ((((hasDerivAt_id t).const_sub 1).smul_const y).add
          ((hasDerivAt_id t).smul_const (T y)) |>.congr_deriv (by module))
    have hcont : IntervalIntegrable
        (fun t : ℝ ↦ fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y)) volume 0 1 :=
      (isBoundedBilinearMap_apply.continuous.comp
        (((hφ_diff.continuous_fderiv one_ne_zero).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))).prodMk continuous_const)).intervalIntegrable 0 1
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
    simp only [sub_zero, zero_smul, one_smul, zero_add, sub_self, add_zero] at hsub
    rw [← hsub, intervalIntegral.integral_mul_const]
  have hlhs : (∫ y, φ y * fTilde y) - ∫ y, φ y * f y = ∫ y, (φ (T y) - φ y) * f y := by
    rw [hpush, ← integral_sub hint1 hint2]; simp_rw [← sub_mul]
  rw [hlhs, intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hftc, intervalIntegral.integral_of_le zero_le_one]
  exact (MeasureTheory.integral_integral_swap
    (fderiv_lineMap_integrable_prod hf hT_meas hT_int hφ_diff hφ_supp)).symm

end LineInterpolation

section CauchySchwarzInterpolation

/-- **Cauchy–Schwarz `W_2` interpolation bound (`GPT.tex:393-402`).** For probability densities
`f, fTilde`, a measurable transport map `T` pushing `densityMeasure f` to `densityMeasure fTilde`,
and a `C^1` compactly supported test function `φ`,
`|∫ φ f̃ - ∫ φ f| ≤ (∫₀¹ ∫ ‖Dφ((1 - t)y + t T(y))‖² f(y) dy dt)^{1/2}`
`  * (∫ ‖T(y) - y‖² f(y) dy)^{1/2}`.
-/
theorem abs_integral_sub_integral_le_cauchySchwarz {p : ℕ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_map : (densityMeasure f).map T = densityMeasure fTilde)
    (hT_sq : Integrable (fun y ↦ ‖T y - y‖ ^ 2 * f y))
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    |(∫ y, φ y * fTilde y) - ∫ y, φ y * f y| ≤
      (∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ ^ 2 * f y) ^
        (1 / 2 : ℝ) * (∫ y, ‖T y - y‖ ^ 2 * f y) ^ (1 / 2 : ℝ) := by
  have hT_int : Integrable (fun y ↦ ‖T y - y‖ * f y) := by
    refine (hf.2.1.add hT_sq).mono'
      ((hT_meas.sub measurable_id).norm.aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hf.1 y)]
    have hquad : ‖T y - y‖ ≤ 1 + ‖T y - y‖ ^ 2 := by nlinarith [norm_nonneg (T y - y)]
    exact (mul_le_mul_of_nonneg_right hquad (hf.1 y)).trans_eq (by simp only [Pi.add_apply]; ring)
  rw [integral_sub_integral_eq_integral_fderiv_lineMap hf hfTilde hT_meas hT_map hT_int
    hφ_diff hφ_supp]
  set μ_t : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ_t := ⟨by simp [μ_t, Real.volume_Ioc]⟩
  have : IsProbabilityMeasure (densityMeasure f) := isProbabilityMeasure_densityMeasure hf
  set μ_prod : Measure (ℝ × EuclideanSpace ℝ (Fin p)) := μ_t.prod (densityMeasure f)
  let A : ℝ × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z ↦ ‖fderiv ℝ φ ((1 - z.1) • z.2 + z.1 • T z.2)‖
  let B : ℝ × EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ ‖T z.2 - z.2‖
  obtain ⟨C, hC⟩ := (hφ_supp.fderiv ℝ).exists_bound_of_continuous
    (hφ_diff.continuous_fderiv one_ne_zero)
  have hA_meas : Measurable A :=
    ((hφ_diff.continuous_fderiv one_ne_zero).measurable.comp
      (((measurable_const.sub measurable_fst).smul measurable_snd).add
        (measurable_fst.smul (hT_meas.comp measurable_snd)))).norm
  have hB_meas : Measurable B := (hT_meas.sub measurable_id).norm.comp measurable_snd
  have hA_memLp : MemLp A 2 μ_prod := MemLp.of_bound hA_meas.aestronglyMeasurable C
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC _)
  have hB_memLp : MemLp B 2 μ_prod := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      two_ne_zero ENNReal.ofNat_ne_top hB_meas.aestronglyMeasurable]
    have hae : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable
    rw [ENNReal.toReal_ofNat, lintegral_prod _ (hB_meas.eNorm.pow_const 2).aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ y, ‖B (t, y)‖ₑ ^ (2 : ℝ) ∂(densityMeasure f) =
        ENNReal.ofReal (∫ y, ‖T y - y‖ ^ 2 * f y) := fun t ↦ by
      rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hae (by fun_prop),
        ofReal_integral_eq_lintegral_ofReal hT_sq
          (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hf.1 y))]
      refine lintegral_congr fun y ↦ ?_
      simp only [B, Pi.mul_apply, Real.eNorm_eq_ofReal (norm_nonneg _)]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg (T y - y)) 2,
        ← ENNReal.ofReal_mul (hf.1 y), mul_comm]
    simp only [hinner, lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have hB_int_sq : Integrable (fun z ↦ B z ^ 2) μ_prod := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hB_meas.aestronglyMeasurable).1 hB_memLp
  have hA_int_sq : Integrable (fun z ↦ A z ^ 2) μ_prod := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hA_meas.aestronglyMeasurable).1 hA_memLp
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := A) (g := B) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (by rwa [h2_eq]) (by rwa [h2_eq])
  have hprod_AB : ∫ z, A z * B z ∂μ_prod =
      ∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ * ‖T y - y‖ * f y := by
    rw [integral_prod (fun z ↦ A z * B z) (hA_memLp.integrable_mul hB_memLp),
      intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ integral_densityMeasure hf _
  have hprod_A2 : ∫ z, A z ^ 2 ∂μ_prod =
      ∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ ^ 2 * f y := by
    rw [integral_prod (fun z ↦ A z ^ 2) hA_int_sq, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ integral_densityMeasure hf _
  have hprod_B2 : ∫ z, B z ^ 2 ∂μ_prod = ∫ y, ‖T y - y‖ ^ 2 * f y := by
    rw [integral_prod (fun z ↦ B z ^ 2) hB_int_sq]
    dsimp only [B]; rw [integral_const, probReal_univ, one_smul, integral_densityMeasure hf]
  have hAB_slice : ∀ t : ℝ,
      Integrable (fun y ↦ ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ * ‖T y - y‖ * f y) volume :=
    fun t ↦ (hT_int.const_mul C).mono'
      ((((hφ_diff.continuous_fderiv one_ne_zero).measurable.comp
        ((measurable_id.const_smul (1 - t)).add (hT_meas.const_smul t))).norm.mul
        (hT_meas.sub measurable_id).norm).aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hf.1 y)]
        exact (mul_assoc _ _ _).trans_le
          (mul_le_mul_of_nonneg_right (hC _) (mul_nonneg (norm_nonneg _) (hf.1 y))))
  calc |∫ t in (0 : ℝ)..1, ∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y|
      ≤ ∫ t in (0 : ℝ)..1, |∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ∫ y,
          ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ * ‖T y - y‖ * f y := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
            ((fderiv_lineMap_integrable_prod hf hT_meas hT_int hφ_diff
              hφ_supp).integral_prod_left.norm))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
            ((hA_memLp.integrable_mul hB_memLp).integral_prod_left.congr
              (ae_of_all _ fun t ↦ integral_densityMeasure hf _)))
          fun t _ ↦ abs_integral_le_integral_abs.trans
            (integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _) (hAB_slice t)
              (ae_of_all _ fun y ↦ by
                dsimp only; rw [abs_mul, abs_of_nonneg (hf.1 y)]
                exact mul_le_mul_of_nonneg_right
                  ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _))
                  (hf.1 y)))
    _ = ∫ z, A z * B z ∂μ_prod := hprod_AB.symm
    _ ≤ (∫ z, A z ^ 2 ∂μ_prod) ^ (1 / 2 : ℝ) * (∫ z, B z ^ 2 ∂μ_prod) ^ (1 / 2 : ℝ) := hcs
    _ = (∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ ^ 2 * f y) ^
          (1 / 2 : ℝ) * (∫ y, ‖T y - y‖ ^ 2 * f y) ^ (1 / 2 : ℝ) := by
        simp only [Real.rpow_two]; rw [hprod_A2, hprod_B2]

end CauchySchwarzInterpolation

section KernelContaminationBias

lemma one_le_conjExponent {q : ℝ≥0∞} [Fact (1 ≤ q)] : 1 ≤ ENNReal.conjExponent q := by
  have hconj : q.HolderConjugate (ENNReal.conjExponent q) :=
    ENNReal.HolderConjugate.conjExponent Fact.out
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (le_trans le_add_self hconj.inv_add_inv_eq_one.le) (ENNReal.one_lt_inv.2 hlt)

/-- The `ℓ_{q*}` dual norm of the coordinate gradient `(∂_i K(z))_{i : Fin p}` of `K` at `z`,
where `q* = ENNReal.conjExponent q` is the Hölder conjugate of `q ∈ [1, ∞]`. -/
noncomputable def gradLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    (K : EuclideanSpace ℝ (Fin p) → ℝ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  let : Fact (1 ≤ ENNReal.conjExponent q) := ⟨one_le_conjExponent⟩
  ‖WithLp.toLp (ENNReal.conjExponent q)
    (fun i : Fin p ↦ fderiv ℝ K z (EuclideanSpace.basisFun (Fin p) ℝ i))‖

lemma gradLpNorm_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    (K : EuclideanSpace ℝ (Fin p) → ℝ) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ gradLpNorm q K z := by
  let : Fact (1 ≤ ENNReal.conjExponent q) := ⟨one_le_conjExponent⟩
  exact norm_nonneg (WithLp.toLp (ENNReal.conjExponent q)
    (fun i : Fin p ↦ fderiv ℝ K z (EuclideanSpace.basisFun (Fin p) ℝ i)))

/-- The `L^{r*}` norm of `gradLpNorm q K` against Lebesgue `volume`, where `r* = r / (r - 1)` is
the conjugate exponent of `r > 1`. -/
noncomputable def kernelGradLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : ℝ) {p : ℕ}
    (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  (∫ z, gradLpNorm q K z ^ (r / (r - 1))) ^ (1 - 1 / r)

lemma kernelGradLpNorm_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] (r : ℝ) {p : ℕ}
    (K : EuclideanSpace ℝ (Fin p) → ℝ) :
    0 ≤ kernelGradLpNorm q r K :=
  Real.rpow_nonneg (integral_nonneg fun z ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K z) _) _

/-- The `L^∞` (Lipschitz) constant `sup_z ‖∇K(z)‖_{q*}` of the kernel gradient. -/
noncomputable def kernelGradLipschitzConst (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    (K : EuclideanSpace ℝ (Fin p) → ℝ) : ℝ :=
  sSup (range (gradLpNorm q K))

private lemma abs_sum_mul_le_top_mul_one {p : ℕ} (u v : Fin p → ℝ) :
    |∑ i : Fin p, u i * v i| ≤ ‖WithLp.toLp ∞ u‖ * ‖WithLp.toLp 1 v‖ := by
  calc |∑ i : Fin p, u i * v i|
      ≤ ∑ i : Fin p, ‖u i‖ * ‖v i‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin p, ‖WithLp.toLp ∞ u‖ * ‖v i‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (WithLp.toLp ∞ u) i) (norm_nonneg _)
    _ = ‖WithLp.toLp ∞ u‖ * ‖WithLp.toLp 1 v‖ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [PiLp.norm_eq_sum (by norm_num)]
        simp

/-- Coordinate Hölder pairing between `WithLp.toLp q* a` and `WithLp.toLp q b` on `Fin p`
for `q ∈ [1, ∞]`. -/
lemma abs_sum_mul_le_piLp_norm {p : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (a b : Fin p → ℝ) :
    |∑ i : Fin p, b i * a i| ≤
      ‖WithLp.toLp (ENNReal.conjExponent q) a‖ * ‖WithLp.toLp q b‖ := by
  let : Fact (1 ≤ ENNReal.conjExponent q) := ⟨one_le_conjExponent⟩
  have hq_ge : 1 ≤ q := Fact.out
  have hconj : q.HolderConjugate (ENNReal.conjExponent q) :=
    ENNReal.HolderConjugate.conjExponent hq_ge
  by_cases hq1 : q = 1
  · have hq'_top : ENNReal.conjExponent q = ∞ := by
      have hinv := hconj.inv_add_inv_eq_one
      rw [hq1, inv_one] at hinv; rw [hq1]; exact ENNReal.inv_eq_zero.1 (by simpa using hinv)
    subst hq1; rw [hq'_top]
    simpa only [mul_comm] using abs_sum_mul_le_top_mul_one a b
  · by_cases hqtop : q = ∞
    · have hq'_one : ENNReal.conjExponent q = 1 := by
        have hinv := hconj.inv_add_inv_eq_one
        rw [hqtop, ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] at hinv; rwa [hqtop]
      subst hqtop; rw [hq'_one, mul_comm]
      exact abs_sum_mul_le_top_mul_one b a
    · have hq_gt_one : 1 < q := lt_of_le_of_ne hq_ge (Ne.symm hq1)
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq_gt_one).ne' hqtop
      have hq'top : ENNReal.conjExponent q ≠ ∞ := fun htop ↦ by
        have hinv := hconj.inv_add_inv_eq_one
        rw [htop, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv; exact hq1 hinv
      have hq'_ne_one : ENNReal.conjExponent q ≠ 1 := fun hone ↦ by
        have hinv := hconj.inv_add_inv_eq_one
        rw [hone, inv_one] at hinv; exact hqtop (ENNReal.inv_eq_zero.1 (by simpa using hinv))
      have hq'_gt_one : 1 < (ENNReal.conjExponent q).toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq'top).2
          (lt_of_le_of_ne one_le_conjExponent (Ne.symm hq'_ne_one))
      have hq'_pos : 0 < (ENNReal.conjExponent q).toReal := zero_lt_one.trans hq'_gt_one
      rw [PiLp.norm_eq_sum hq'_pos, PiLp.norm_eq_sum hq_pos]
      simp only [Real.norm_eq_abs]
      calc |∑ i : Fin p, b i * a i|
          ≤ ∑ i : Fin p, |a i| * |b i| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm])
        _ ≤ (∑ i : Fin p, |a i| ^ (ENNReal.conjExponent q).toReal) ^
              (1 / (ENNReal.conjExponent q).toReal) *
              (∑ i : Fin p, |b i| ^ q.toReal) ^ (1 / q.toReal) := by
            simpa only [abs_abs] using Real.inner_le_Lp_mul_Lq Finset.univ
              (fun i ↦ |a i|) (fun i ↦ |b i|) (hconj.symm.toReal hq'_gt_one)

/-- Dual norm pairing `|D K(z) v| ≤ ‖∇K(z)‖_{q*} ‖v‖_q` (`GPT.tex:434-436`). -/
lemma abs_fderiv_le_gradLpNorm_mul_toLpVec {p : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (K : EuclideanSpace ℝ (Fin p) → ℝ) (z v : EuclideanSpace ℝ (Fin p)) :
    |fderiv ℝ K z v| ≤ gradLpNorm q K z * ‖toLpVec q v‖ := by
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have hv : v = ∑ i : Fin p, e.repr v i • e i := (e.sum_repr v).symm
  have hsum : fderiv ℝ K z v = ∑ i : Fin p, v.ofLp i * fderiv ℝ K z (e i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr]
  rw [hsum]
  exact abs_sum_mul_le_piLp_norm (fun i ↦ fderiv ℝ K z (e i)) (fun i ↦ v.ofLp i)

/-- Continuity of `gradLpNorm q K` for a `C^1` kernel `K`. -/
lemma continuous_gradLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K) :
    Continuous (gradLpNorm q K) := by
  let : Fact (1 ≤ ENNReal.conjExponent q) := ⟨one_le_conjExponent⟩
  unfold gradLpNorm
  have hpi : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦
      fun i : Fin p ↦ fderiv ℝ K z (EuclideanSpace.basisFun (Fin p) ℝ i) :=
    continuous_pi fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin p) ℝ i)).continuous.comp
        (hK_diff.continuous_fderiv one_ne_zero)
  exact continuous_norm.comp
    ((PiLp.homeomorph (ENNReal.conjExponent q) (fun _ : Fin p ↦ ℝ)).symm.continuous.comp hpi)

/-- Compact support of `gradLpNorm q K` for a compactly supported `C^1` kernel `K`. -/
lemma hasCompactSupport_gradLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_supp : HasCompactSupport K) :
    HasCompactSupport (gradLpNorm q K) := by
  let : Fact (1 ≤ ENNReal.conjExponent q) := ⟨one_le_conjExponent⟩
  refine HasCompactSupport.of_support_subset_isCompact (hK_supp.fderiv ℝ) fun z hz ↦
    subset_tsupport _ ?_
  simp only [Function.mem_support, ne_eq] at hz ⊢
  intro h0
  apply hz
  simp only [gradLpNorm, h0, zero_apply]
  exact norm_zero (E := LpVec (ENNReal.conjExponent q) p)

/-- Smoothness and compact support of the rescaled kernel `y ↦ h^{-p} K(h⁻¹ • (x₀ - y))`. -/
lemma scaledKernel_contDiff_and_hasCompactSupport {p : ℕ} {h : ℝ} (hh : 0 < h)
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    ContDiff ℝ 1 (fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))) ∧
      HasCompactSupport (fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))) := by
  have hsmul : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin p) ↦ h⁻¹ • w) :=
    (h⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).contDiff
  have hK_comp : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin p) ↦ K (h⁻¹ • (x₀ - y))) :=
    hK_diff.comp (hsmul.comp (ContDiff.sub contDiff_const contDiff_id))
  have hmul : ContDiff ℝ 1 (fun t : ℝ ↦ h ^ (-(p : ℝ)) * t) :=
    (ContinuousLinearMap.mul ℝ ℝ (h ^ (-(p : ℝ)))).contDiff
  refine ⟨hmul.comp hK_comp, ?_⟩
  let ψ : EuclideanSpace ℝ (Fin p) ≃ₜ EuclideanSpace ℝ (Fin p) :=
    (Homeomorph.subLeft x₀).trans (Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh.ne'))
  refine HasCompactSupport.of_support_subset_isCompact (hK_supp.comp_homeomorph ψ) fun z hz ↦
    subset_tsupport _ ?_
  simp only [Function.mem_support, Function.comp_apply, ψ, Homeomorph.trans_apply,
    Homeomorph.subLeft_apply, Homeomorph.smulOfNeZero_apply, mul_eq_zero, ne_eq, not_or] at hz ⊢
  exact hz.2

/-- Scaling identity for `φ(y) = h^{-p} K(h⁻¹ • (x₀ - y))`: `|Dφ(z)(v)| = h^{-(p+1)} |DK(w)(v)|`
with `w = h⁻¹ • (x₀ - z)`. -/
lemma abs_fderiv_scaledKernel {p : ℕ} {h : ℝ} (hh : 0 < h)
    {K : EuclideanSpace ℝ (Fin p) → ℝ} (hK_diff : ContDiff ℝ 1 K)
    (x₀ z v : EuclideanSpace ℝ (Fin p)) :
    |fderiv ℝ (fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))) z v| =
      h ^ (-(p : ℝ) - 1) * |fderiv ℝ K (h⁻¹ • (x₀ - z)) v| := by
  let g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ h⁻¹ • (x₀ - y)
  have hg : HasFDerivAt g ((-h⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) z := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ x₀ - y)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) z := by
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) x₀ z).sub (hasFDerivAt_id z)
      rw [zero_sub] at h0
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    convert hsub.const_smul h⁻¹ using 1
    ext w; simp
  have hcomp : HasFDerivAt (fun y ↦ h ^ (-(p : ℝ)) * K (g y))
      (h ^ (-(p : ℝ)) • ((fderiv ℝ K (g z)).comp
        ((-h⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))))) z :=
    ((hK_diff.differentiable one_ne_zero (g z)).hasFDerivAt.comp z hg).const_smul (h ^ (-(p : ℝ)))
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, abs_mul, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_pos (inv_pos.2 hh)]
  have hexp : h ^ (-(p : ℝ)) * h⁻¹ = h ^ (-(p : ℝ) - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg_one]
  rw [← mul_assoc, hexp]

/-- Change of variables `∫ z, F(h⁻¹ • (x₀ - z)) = h^p ∫ u, F(u)` on `EuclideanSpace ℝ (Fin p)`. -/
lemma integral_comp_inv_smul_sub {p : ℕ} {h : ℝ} (hh : 0 < h)
    (x₀ : EuclideanSpace ℝ (Fin p)) (F : EuclideanSpace ℝ (Fin p) → ℝ) :
    ∫ z, F (h⁻¹ • (x₀ - z)) = h ^ (p : ℝ) * ∫ u, F u := by
  have hrew : (fun z : EuclideanSpace ℝ (Fin p) ↦ F (h⁻¹ • (x₀ - z))) =
      fun z ↦ F ((-h⁻¹) • (z - x₀)) := by
    ext z; congr 1; rw [neg_smul, ← smul_neg, neg_sub]
  have hr : -h⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hh.ne')
  let e : EuclideanSpace ℝ (Fin p) ≃ₜ EuclideanSpace ℝ (Fin p) :=
    Homeomorph.smul (isUnit_iff_ne_zero.2 hr).unit
  rw [hrew, integral_sub_right_eq_self (fun z ↦ F ((-h⁻¹) • z)) x₀]
  have hmap : ∫ z, F ((-h⁻¹) • z) = ∫ u, F u ∂(volume.map e.toMeasurableEquiv) :=
    (integral_map_equiv e.toMeasurableEquiv F).symm
  have he : (e.toMeasurableEquiv : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) =
      ((-h⁻¹) • ·) := rfl
  rw [hmap, he, Measure.map_addHaar_smul volume hr, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin]
  simp only [abs_inv, abs_pow, abs_neg, abs_of_pos (inv_pos.2 hh), inv_pow, inv_inv,
    smul_eq_mul, Real.rpow_natCast]

/-- Euclidean norm bound by the `ℓ_q` norm: `‖v‖ ≤ √p · ‖toLpVec q v‖` for all `p : ℕ` and
`q ∈ [1, ∞]`. -/
lemma norm_le_sqrt_mul_norm_toLpVec {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ≤ Real.sqrt p * ‖toLpVec q v‖ := by
  have hcoord : ∀ i : Fin p, |v i| ≤ ‖toLpVec q v‖ := fun i ↦ by
    have hq_ge : 1 ≤ q := Fact.out
    have hci : (toLpVec q v) i = v i := rfl
    by_cases hq_top : q = ∞
    · subst hq_top
      simpa only [hci, Real.norm_eq_abs] using PiLp.norm_apply_le (toLpVec ∞ v) i
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge).ne' hq_top
      have hsingle : |v i| ^ q.toReal ≤ ∑ j : Fin p, ‖(toLpVec q v) j‖ ^ q.toReal := by
        simpa only [hci, Real.norm_eq_abs] using
          Finset.single_le_sum (f := fun j : Fin p ↦ ‖(toLpVec q v) j‖ ^ q.toReal)
            (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
      have hrpow : (|v i| ^ q.toReal) ^ (1 / q.toReal) ≤
          (∑ j : Fin p, ‖(toLpVec q v) j‖ ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsingle (one_div_nonneg.2 hq_pos.le)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← PiLp.norm_eq_sum hq_pos] at hrpow
      exact hrpow
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt p * ‖toLpVec q v‖) ^ 2 := by
    calc ‖v‖ ^ 2
        = ∑ i : Fin p, |v i| ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin p, ‖toLpVec q v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Real.sqrt p * ‖toLpVec q v‖) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg p) (norm_nonneg _))).1 hsq

/-- Norm equivalence upper bound `‖v‖ ≤ c * ‖toLpVec q v‖` on `EuclideanSpace ℝ (Fin p)`. -/
lemma exists_norm_le_mul_toLpVec {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin p), ‖v‖ ≤ c * ‖toLpVec q v‖ :=
  ⟨Real.sqrt p + 1, by positivity, fun v ↦
    (norm_le_sqrt_mul_norm_toLpVec q v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

/-- Norm equivalence lower bound `‖toLpVec q v‖ ≤ c * ‖v‖` on `EuclideanSpace ℝ (Fin p)`. -/
lemma exists_toLpVec_le_mul_norm {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin p), ‖toLpVec q v‖ ≤ c * ‖v‖ := by
  let id_lin : EuclideanSpace ℝ (Fin p) ≃ₗ[ℝ] LpVec q p :=
    { toFun := toLpVec q, invFun := ofLpVec, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let id_clm : EuclideanSpace ℝ (Fin p) →L[ℝ] LpVec q p :=
    id_lin.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨‖id_clm‖ + 1, by positivity, fun v ↦ ?_⟩
  exact (ContinuousLinearMap.le_opNorm id_clm v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma bddAbove_range_gradLpNorm (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K) :
    BddAbove (range (gradLpNorm q K)) := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_gradLpNorm q hK_supp).exists_bound_of_continuous
    (continuous_gradLpNorm q hK_diff)
  exact ⟨C, by rintro _ ⟨z, rfl⟩; simpa only [Real.norm_eq_abs,
    abs_of_nonneg (gradLpNorm_nonneg q K z)] using hC z⟩

lemma kernelGradLipschitzConst_nonneg (q : ℝ≥0∞) [Fact (1 ≤ q)] {p : ℕ}
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K) :
    0 ≤ kernelGradLipschitzConst q K :=
  (gradLpNorm_nonneg q K 0).trans
    (le_csSup (bddAbove_range_gradLpNorm q hK_diff hK_supp) (mem_range_self 0))

/-- **Kernel contamination bias bound under bounded displacement-interpolant density
(`GPT.tex:412-441`).** For `q ∈ [1, ∞]`, `r ∈ (1, ∞)`, bandwidth `h > 0`, and a `C^1` compactly
supported kernel `K`, if `(S_t)_# (f dx) ≤ M_ρ dx` for all `t ∈ (0, 1)`, then
`|∫ K_h(x₀ - y) f̃(y) dy - ∫ K_h(x₀ - y) f(y) dy| ≤
  C_K M_ρ^{1 - 1/r} (∫ ‖T(y) - y‖_q^r f(y) dy)^{1/r} h^{-(1 + p/r)}`. -/
theorem abs_kernel_contamination_bias_le_of_bounded_interp {p : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {r h M_ρ : ℝ} (hr : 1 < r) (hh : 0 < h)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_map : (densityMeasure f).map T = densityMeasure fTilde)
    (hT_mom : Integrable (fun y ↦ ‖toLpVec q (T y - y)‖ ^ r * f y))
    (hinterp : ∀ t ∈ Ioo (0 : ℝ) 1,
      (densityMeasure f).map (fun y ↦ (1 - t) • y + t • T y) ≤ ENNReal.ofReal M_ρ • volume)
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) -
        ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y| ≤
      kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r) *
        (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) * h ^ (-(1 + (p : ℝ) / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set rStar : ℝ := r / (r - 1)
  have hconj : rStar.HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have hrStar_pos : 0 < rStar := div_pos hr0 (sub_pos.2 hr)
  have hone_div_rStar : 1 / rStar = 1 - 1 / r := by
    have hinv := hconj.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  have hM_nonneg : 0 ≤ M_ρ := by
    by_contra hlt
    push Not at hlt
    have : IsProbabilityMeasure (densityMeasure f) := isProbabilityMeasure_densityMeasure hf
    have hmap_prob : ((densityMeasure f).map
        (fun y ↦ (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • T y)) univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
    have hle := hinterp (1 / 2) ⟨by norm_num, by norm_num⟩ univ
    rw [hmap_prob, smul_apply, ENNReal.ofReal_of_nonpos hlt.le, smul_eq_mul, zero_mul] at hle
    exact one_ne_zero (le_antisymm hle zero_le_one)
  let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y))
  obtain ⟨hφ_diff, hφ_supp⟩ := scaledKernel_contDiff_and_hasCompactSupport hh hK_diff hK_supp x₀
  have hT_int : Integrable (fun y ↦ ‖T y - y‖ * f y) := by
    obtain ⟨c, hc0, hc⟩ := exists_norm_le_mul_toLpVec (p := p) q
    refine ((hf.2.1.add hT_mom).const_mul c).mono'
      ((hT_meas.sub measurable_id).norm.aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hf.1 y)]
    have hrpow : ‖toLpVec q (T y - y)‖ ≤ 1 + ‖toLpVec q (T y - y)‖ ^ r := by
      rcases le_or_gt ‖toLpVec q (T y - y)‖ 1 with h1 | h1
      · linarith [Real.rpow_nonneg (norm_nonneg (toLpVec q (T y - y))) r]
      · have := Real.rpow_le_rpow_of_exponent_le h1.le hr.le
        rw [Real.rpow_one] at this; linarith
    exact (mul_le_mul_of_nonneg_right ((hc _).trans (mul_le_mul_of_nonneg_left hrpow hc0.le))
      (hf.1 y)).trans_eq (by simp only [Pi.add_apply]; ring)
  rw [integral_sub_integral_eq_integral_fderiv_lineMap hf hfTilde hT_meas hT_map hT_int
    hφ_diff hφ_supp]
  obtain ⟨L_K, hL_K⟩ := (hasCompactSupport_gradLpNorm q hK_supp).exists_bound_of_continuous
    (continuous_gradLpNorm q hK_diff)
  have hL_K' : ∀ z, gradLpNorm q K z ≤ L_K := fun z ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gradLpNorm_nonneg q K z)] using hL_K z
  have : IsProbabilityMeasure (densityMeasure f) := isProbabilityMeasure_densityMeasure hf
  have hD_meas : Measurable fun y ↦ ‖toLpVec q (T y - y)‖ :=
    ((measurable_toLpVec q p).comp (hT_meas.sub measurable_id)).norm
  have hD_memLp : MemLp (fun y ↦ ‖toLpVec q (T y - y)‖) (ENNReal.ofReal r) (densityMeasure f) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top hD_meas.aestronglyMeasurable]
    have hae : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable
    rw [ENNReal.toReal_ofReal hr0.le, densityMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hae (hD_meas.eNorm.pow_const r).aemeasurable]
    have hlint : ∫⁻ y, ((fun x ↦ ENNReal.ofReal (f x)) *
        fun x ↦ ‖‖toLpVec q (T x - x)‖‖ₑ ^ r) y =
        ∫⁻ y, ENNReal.ofReal (‖toLpVec q (T y - y)‖ ^ r * f y) := lintegral_congr fun y ↦ by
      simp only [Pi.mul_apply, Real.eNorm_eq_ofReal (norm_nonneg _)]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
        ← ENNReal.ofReal_mul (hf.1 y), mul_comm]
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hT_mom (ae_of_all _ fun y ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y))]
    exact ENNReal.ofReal_lt_top
  have hD_int : ∫ y, ‖toLpVec q (T y - y)‖ ^ r ∂(densityMeasure f) =
      ∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y := integral_densityMeasure hf _
  set B : ℝ := kernelGradLpNorm q r K * M_ρ ^ (1 - 1 / r) *
    (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r) * h ^ (-(1 + (p : ℝ) / r))
  have ht_bound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y| ≤ B := by
    intro t ht
    let S_t : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun y ↦ (1 - t) • y + t • T y
    have hS_meas : Measurable S_t := (measurable_id.const_smul (1 - t)).add (hT_meas.const_smul t)
    let G_t : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ gradLpNorm q K (h⁻¹ • (x₀ - S_t y))
    have hG_meas : Measurable G_t := (continuous_gradLpNorm q hK_diff).measurable.comp
      ((measurable_const.sub hS_meas).const_smul h⁻¹)
    have hG_memLp : MemLp G_t (ENNReal.ofReal rStar) (densityMeasure f) :=
      MemLp.of_bound hG_meas.aestronglyMeasurable L_K (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gradLpNorm_nonneg q K _)]; exact hL_K' _)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (ae_of_all _ fun y ↦ gradLpNorm_nonneg q K _)
      (ae_of_all _ fun y ↦ norm_nonneg (toLpVec q (T y - y))) hG_memLp hD_memLp
    have hG_int_le : ∫ y, G_t y ^ rStar ∂(densityMeasure f) ≤
        M_ρ * (h ^ (p : ℝ) * ∫ u, gradLpNorm q K u ^ rStar) := by
      let g₀ : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ gradLpNorm q K (h⁻¹ • (x₀ - z)) ^ rStar
      have hg₀_cont : Continuous g₀ :=
        ((continuous_gradLpNorm q hK_diff).comp
          ((continuous_const.sub continuous_id).const_smul h⁻¹)).rpow_const
          (fun _ ↦ Or.inr hrStar_pos.le)
      have hg₀_supp : HasCompactSupport g₀ := by
        let ψ : EuclideanSpace ℝ (Fin p) ≃ₜ EuclideanSpace ℝ (Fin p) :=
          (Homeomorph.subLeft x₀).trans (Homeomorph.smulOfNeZero h⁻¹ (inv_ne_zero hh.ne'))
        refine HasCompactSupport.of_support_subset_isCompact
          ((hasCompactSupport_gradLpNorm q hK_supp).comp_homeomorph ψ)
          fun z hz ↦ subset_tsupport _ ?_
        simp only [g₀, Function.mem_support, Function.comp_apply, ψ, Homeomorph.trans_apply,
          Homeomorph.subLeft_apply, Homeomorph.smulOfNeZero_apply, ne_eq] at hz ⊢
        exact fun h0 ↦ hz (by rw [h0, Real.zero_rpow hrStar_pos.ne'])
      have hg₀_int : Integrable g₀ volume := hg₀_cont.integrable_of_hasCompactSupport hg₀_supp
      have hlint_map : ∫⁻ y, ENNReal.ofReal (g₀ (S_t y)) ∂(densityMeasure f) =
          ∫⁻ z, ENNReal.ofReal (g₀ z) ∂((densityMeasure f).map S_t) :=
        (lintegral_map (ENNReal.measurable_ofReal.comp hg₀_cont.measurable) hS_meas).symm
      have hlint_le : ∫⁻ y, ENNReal.ofReal (g₀ (S_t y)) ∂(densityMeasure f) ≤
          ENNReal.ofReal (M_ρ * ∫ z, g₀ z) := by
        rw [hlint_map]
        calc ∫⁻ z, ENNReal.ofReal (g₀ z) ∂((densityMeasure f).map S_t)
            ≤ ∫⁻ z, ENNReal.ofReal (g₀ z) ∂(ENNReal.ofReal M_ρ • volume) :=
              lintegral_mono' (hinterp t ht) le_rfl
          _ = ENNReal.ofReal (M_ρ * ∫ z, g₀ z) := by
              rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal
                hg₀_int (ae_of_all _ fun z ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K _) _),
                ENNReal.ofReal_mul hM_nonneg]
      have hg₀_dm_int : Integrable (fun y ↦ g₀ (S_t y)) (densityMeasure f) :=
        Integrable.mono' (g := fun _ ↦ L_K ^ rStar) (integrable_const _)
          (hg₀_cont.measurable.comp hS_meas).aestronglyMeasurable (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (gradLpNorm_nonneg q K _) _)]
            exact Real.rpow_le_rpow (gradLpNorm_nonneg q K _) (hL_K' _) hrStar_pos.le)
      have hreal_le : ∫ y, g₀ (S_t y) ∂(densityMeasure f) ≤ M_ρ * ∫ z, g₀ z := by
        rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_nonneg
          (integral_nonneg fun z ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K _) _)),
          ofReal_integral_eq_lintegral_ofReal hg₀_dm_int
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K _) _)]
        exact hlint_le
      exact hreal_le.trans_eq
        (by rw [integral_comp_inv_smul_sub hh x₀ (fun u ↦ gradLpNorm q K u ^ rStar)])
    have hprod_int : Integrable (fun y ↦ G_t y * ‖toLpVec q (T y - y)‖ * f y) := by
      obtain ⟨c, _, hc⟩ := exists_toLpVec_le_mul_norm (p := p) q
      refine ((hT_int.const_mul L_K).const_mul c).mono'
        ((hG_meas.mul hD_meas).aestronglyMeasurable.mul hf.2.1.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gradLpNorm_nonneg q K _),
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hf.1 y)]
      calc G_t y * ‖toLpVec q (T y - y)‖ * f y
          ≤ L_K * (c * ‖T y - y‖) * f y := by
            gcongr; exacts [hf.1 y, (gradLpNorm_nonneg q K 0).trans (hL_K' 0), hL_K' _, hc _]
        _ = c * (L_K * (‖T y - y‖ * f y)) := by ring
    calc |∫ y, fderiv ℝ φ (S_t y) (T y - y) * f y|
        ≤ ∫ y, |fderiv ℝ φ (S_t y) (T y - y) * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, h ^ (-(p : ℝ) - 1) * (G_t y * ‖toLpVec q (T y - y)‖ * f y) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _)
            (hprod_int.const_mul _) (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hf.1 y), abs_fderiv_scaledKernel hh hK_diff x₀ (S_t y),
            mul_assoc (h ^ (-(p : ℝ) - 1))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_fderiv_le_gradLpNorm_mul_toLpVec K _ _) (hf.1 y))
            (Real.rpow_nonneg hh.le _)
      _ = h ^ (-(p : ℝ) - 1) * ∫ y, G_t y * ‖toLpVec q (T y - y)‖ ∂(densityMeasure f) := by
          rw [integral_const_mul, integral_densityMeasure hf]
      _ ≤ h ^ (-(p : ℝ) - 1) * ((∫ y, G_t y ^ rStar ∂(densityMeasure f)) ^ (1 / rStar) *
            (∫ y, ‖toLpVec q (T y - y)‖ ^ r ∂(densityMeasure f)) ^ (1 / r)) := by gcongr
      _ ≤ h ^ (-(p : ℝ) - 1) *
            ((M_ρ * (h ^ (p : ℝ) * ∫ u, gradLpNorm q K u ^ rStar)) ^ (1 / rStar) *
              (∫ y, ‖toLpVec q (T y - y)‖ ^ r * f y) ^ (1 / r)) := by
          rw [hD_int]; gcongr
          · exact Real.rpow_nonneg (integral_nonneg fun y ↦ mul_nonneg
              (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y)) _
          · exact integral_nonneg fun y ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K _) _
      _ = B := by
          have hint_nonneg : 0 ≤ ∫ u, gradLpNorm q K u ^ rStar :=
            integral_nonneg fun u ↦ Real.rpow_nonneg (gradLpNorm_nonneg q K u) _
          have hp_nonneg : 0 ≤ h ^ (p : ℝ) := Real.rpow_nonneg hh.le _
          rw [Real.mul_rpow hM_nonneg (mul_nonneg hp_nonneg hint_nonneg),
            Real.mul_rpow hp_nonneg hint_nonneg, ← Real.rpow_mul hh.le, hone_div_rStar]
          have hh_combine : h ^ (-(p : ℝ) - 1) * h ^ ((p : ℝ) * (1 - 1 / r)) =
              h ^ (-(1 + (p : ℝ) / r)) := by rw [← Real.rpow_add hh]; congr 1; ring
          simp only [B, kernelGradLpNorm, rStar]; rw [← hh_combine]; ring
  calc |∫ t in (0 : ℝ)..1, ∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y|
      ≤ ∫ t in (0 : ℝ)..1, |∫ y, fderiv ℝ φ ((1 - t) • y + t • T y) (T y - y) * f y| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, B := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
          ((fderiv_lineMap_integrable_prod hf hT_meas hT_int hφ_diff
            hφ_supp).integral_prod_left.norm)) intervalIntegrable_const ht_bound
    _ = B := by simp

/-- Pointwise gradient Lipschitz bound for `K ∘ ofLpVec` with respect to the `ℓ_q` norm on
`LpVec q p`. -/
lemma abs_sub_le_kernelGradLipschitzConst_mul_norm {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x y : LpVec q p) :
    |K (ofLpVec x) - K (ofLpVec y)| ≤ kernelGradLipschitzConst q K * ‖x - y‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ (1 - t) • ofLpVec y + t • ofLpVec x
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ K (γ s)) (fderiv ℝ K (γ t) (ofLpVec x - ofLpVec y)) t := fun t _ ↦
    (hK_diff.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_id t).const_sub 1).smul_const (ofLpVec y)).add
        ((hasDerivAt_id t).smul_const (ofLpVec x)) |>.congr_deriv (by module))
  have hcont_fn : Continuous fun t : ℝ ↦ fderiv ℝ K (γ t) (ofLpVec x - ofLpVec y) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hK_diff.continuous_fderiv one_ne_zero).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).prodMk continuous_const)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_fn.intervalIntegrable 0 1)
  rw [(by simp [γ] : γ 1 = ofLpVec x), (by simp [γ] : γ 0 = ofLpVec y)] at hsub
  have hL_K : ∀ z, gradLpNorm q K z ≤ kernelGradLipschitzConst q K :=
    fun z ↦ le_csSup (bddAbove_range_gradLpNorm q hK_diff hK_supp) (mem_range_self z)
  have hto : toLpVec q (ofLpVec x - ofLpVec y) = x - y := rfl
  calc |K (ofLpVec x) - K (ofLpVec y)|
      = |∫ t in (0 : ℝ)..1, fderiv ℝ K (γ t) (ofLpVec x - ofLpVec y)| := by rw [hsub]
    _ ≤ ∫ t in (0 : ℝ)..1, |fderiv ℝ K (γ t) (ofLpVec x - ofLpVec y)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, kernelGradLipschitzConst q K * ‖x - y‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_fn.abs.intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ ?_
        have h1 := abs_fderiv_le_gradLpNorm_mul_toLpVec (q := q) K (γ t) (ofLpVec x - ofLpVec y)
        rw [hto] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hL_K (γ t)) (norm_nonneg (x - y)))
    _ = kernelGradLipschitzConst q K * ‖x - y‖ := by simp

/-- Lipschitz continuity of the rescaled kernel `z ↦ K (h⁻¹ • (x₀ - ofLpVec z))` on `LpVec q p`
with Lipschitz constant `kernelGradLipschitzConst q K * h⁻¹`. -/
lemma lipschitzWith_scaledKernel_lp {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] {h : ℝ} (hh : 0 < h)
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    LipschitzWith
      ⟨kernelGradLipschitzConst q K * h⁻¹,
        mul_nonneg (kernelGradLipschitzConst_nonneg q hK_diff hK_supp) (inv_nonneg.2 hh.le)⟩
      (fun z : LpVec q p ↦ K (h⁻¹ • (x₀ - ofLpVec z))) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
  rw [Real.dist_eq]
  change |K (h⁻¹ • (x₀ - ofLpVec x)) - K (h⁻¹ • (x₀ - ofLpVec y))| ≤
    kernelGradLipschitzConst q K * h⁻¹ * dist x y
  have hsub : toLpVec q (h⁻¹ • (x₀ - ofLpVec x)) - toLpVec q (h⁻¹ • (x₀ - ofLpVec y)) =
      (-h⁻¹) • (x - y) := by
    ext i; exact show h⁻¹ * (x₀ i - x i) - h⁻¹ * (x₀ i - y i) = (-h⁻¹) * (x i - y i) by ring
  have hnorm : ‖toLpVec q (h⁻¹ • (x₀ - ofLpVec x)) - toLpVec q (h⁻¹ • (x₀ - ofLpVec y))‖ =
      h⁻¹ * ‖x - y‖ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hh)]
  exact (abs_sub_le_kernelGradLipschitzConst_mul_norm q hK_diff hK_supp
    (toLpVec q (h⁻¹ • (x₀ - ofLpVec x))) (toLpVec q (h⁻¹ • (x₀ - ofLpVec y)))).trans_eq
    (by rw [hnorm, dist_eq_norm, mul_assoc])

/-- **Unconditional `r = 1` kernel contamination bias bound via Kantorovich–Rubinstein duality
(`arXiv:2511.18828`, Section 3.3, `GPT.tex:407`).** For `q ∈ [1, ∞]`, `r = 1`, bandwidth `h > 0`,
and a `C^1` compactly supported kernel `K`,
`|∫ K_h(x₀ - y) f̃(y) dy - ∫ K_h(x₀ - y) f(y) dy| ≤
  sup_z ‖∇K(z)‖_{q*} · ε · h^{-(1 + p)}`
whenever `W_{q, 1}(f, f̃) ≤ ε`, without assuming existence of a Monge transport map. -/
theorem abs_kernel_contamination_bias_le_wassersteinOne {p : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hW : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal ε)
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) -
        ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y| ≤
      kernelGradLipschitzConst q K * ε * h ^ (-(1 + (p : ℝ))) := by
  set L_K := kernelGradLipschitzConst q K
  have hL_nonneg : 0 ≤ L_K := kernelGradLipschitzConst_nonneg q hK_diff hK_supp
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hL_pos
  · have hK_const : ∀ y : EuclideanSpace ℝ (Fin p), K (h⁻¹ • (x₀ - y)) = K 0 := fun y ↦ by
      have hle := abs_sub_le_kernelGradLipschitzConst_mul_norm q hK_diff hK_supp
        (toLpVec q (h⁻¹ • (x₀ - y))) 0
      change |K (h⁻¹ • (x₀ - y)) - K 0| ≤ L_K * _ at hle
      rw [← hL0, zero_mul] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    simp_rw [hK_const, integral_const_mul, hfTilde.2.2, hf.2.2, mul_one, sub_self, abs_zero,
      ← hL0, zero_mul, le_rfl]
  · have hc_pos : 0 < L_K * h⁻¹ := mul_pos hL_pos (inv_pos.2 hh)
    let ψ : LpVec q p → ℝ := fun z ↦ (L_K * h⁻¹)⁻¹ * K (h⁻¹ • (x₀ - ofLpVec z))
    have hψ_lip : LipschitzWith 1 ψ := by
      have hbase := lipschitzWith_scaledKernel_lp q hh hK_diff hK_supp x₀
      refine lipschitzWith_iff_dist_le_mul.2 fun z₁ z₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      calc |ψ z₁ - ψ z₂|
          = (L_K * h⁻¹)⁻¹ * |K (h⁻¹ • (x₀ - ofLpVec z₁)) - K (h⁻¹ • (x₀ - ofLpVec z₂))| := by
            simp only [ψ, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc_pos)]
        _ ≤ (L_K * h⁻¹)⁻¹ * ((L_K * h⁻¹) * dist z₁ z₂) :=
            mul_le_mul_of_nonneg_left (hbase.dist_le_mul z₁ z₂) (inv_nonneg.2 hc_pos.le)
        _ = dist z₁ z₂ := inv_mul_cancel_left₀ hc_pos.ne' _
    obtain ⟨B, hB⟩ := hK_supp.exists_bound_of_continuous hK_diff.continuous
    have hψ_bdd : ∀ z, ‖ψ z‖ ≤ (L_K * h⁻¹)⁻¹ * B := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hc_pos)]
      exact mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.2 hc_pos.le)
    have : IsProbabilityMeasure (lpDensityMeasure q f) := isProbabilityMeasure_lpDensityMeasure q hf
    have : IsProbabilityMeasure (lpDensityMeasure q fTilde) :=
      isProbabilityMeasure_lpDensityMeasure q hfTilde
    have hψ_int_f : Integrable ψ (lpDensityMeasure q f) := Integrable.of_bound
      hψ_lip.continuous.aestronglyMeasurable ((L_K * h⁻¹)⁻¹ * B) (ae_of_all _ hψ_bdd)
    have hψ_int_fTilde : Integrable ψ (lpDensityMeasure q fTilde) := Integrable.of_bound
      hψ_lip.continuous.aestronglyMeasurable ((L_K * h⁻¹)⁻¹ * B) (ae_of_all _ hψ_bdd)
    have habs_ψ :
        |(∫ z, ψ z ∂(lpDensityMeasure q fTilde)) - ∫ z, ψ z ∂(lpDensityMeasure q f)| ≤ ε :=
      abs_sub_le_iff.2
        ⟨(ENNReal.ofReal_le_ofReal_iff hε).1
            ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
              hψ_lip hψ_int_fTilde hψ_int_f).trans
              (by rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact hW)),
         (ENNReal.ofReal_le_ofReal_iff hε).1
            ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
              hψ_lip hψ_int_f hψ_int_fTilde).trans hW)⟩
    have hint_eq : ∀ {g : EuclideanSpace ℝ (Fin p) → ℝ}, IsProbDensity g →
        ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * g y =
          (h ^ (-(p : ℝ)) * (L_K * h⁻¹)) * ∫ z, ψ z ∂(lpDensityMeasure q g) := fun {g} hg ↦ by
      rw [lpDensityMeasure_def, integral_map (measurable_toLpVec q p).aemeasurable
        hψ_lip.continuous.aestronglyMeasurable, integral_densityMeasure hg, ← integral_const_mul]
      congr 1; ext y; dsimp only [ψ]; rw [ofLpVec_toLpVec]; field_simp [hL_pos.ne', hh.ne']
    have hpref_pos : 0 < h ^ (-(p : ℝ)) * (L_K * h⁻¹) := mul_pos (Real.rpow_pos_of_pos hh _) hc_pos
    rw [hint_eq hfTilde, hint_eq hf, ← mul_sub, abs_mul, abs_of_pos hpref_pos]
    calc h ^ (-(p : ℝ)) * (L_K * h⁻¹) *
          |(∫ z, ψ z ∂(lpDensityMeasure q fTilde)) - ∫ z, ψ z ∂(lpDensityMeasure q f)|
        ≤ h ^ (-(p : ℝ)) * (L_K * h⁻¹) * ε := mul_le_mul_of_nonneg_left habs_ψ hpref_pos.le
      _ = L_K * ε * h ^ (-(1 + (p : ℝ))) := by
          have hexp : h ^ (-(p : ℝ)) * h⁻¹ = h ^ (-(1 + (p : ℝ))) := by
            rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
          rw [← hexp]; ring

/-- **Lipschitz (`r = 1`) kernel contamination bias bound (`GPT.tex:407`).** For `q ∈ [1, ∞]`,
`r = 1`, bandwidth `h > 0`, and a `C^1` compactly supported kernel `K`, no boundedness assumption
on the interpolant density is required:
`|∫ K_h(x₀ - y) f̃(y) dy - ∫ K_h(x₀ - y) f(y) dy| ≤
  sup_z ‖∇K(z)‖_{q*} (∫ ‖T(y) - y‖_q f(y) dy) h^{-(1 + p)}`. -/
theorem abs_kernel_contamination_bias_le_of_lipschitz {p : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {h : ℝ} (hh : 0 < h)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    {T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hT_meas : Measurable T) (hT_map : (densityMeasure f).map T = densityMeasure fTilde)
    (hT_mom : Integrable (fun y ↦ ‖toLpVec q (T y - y)‖ * f y))
    {K : EuclideanSpace ℝ (Fin p) → ℝ}
    (hK_diff : ContDiff ℝ 1 K) (hK_supp : HasCompactSupport K)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    |(∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * fTilde y) -
        ∫ y, h ^ (-(p : ℝ)) * K (h⁻¹ • (x₀ - y)) * f y| ≤
      kernelGradLipschitzConst q K *
        (∫ y, ‖toLpVec q (T y - y)‖ * f y) * h ^ (-(1 + (p : ℝ))) := by
  let T_lp : LpVec q p → LpVec q p := fun z ↦ toLpVec q (T (ofLpVec z))
  have hT_lp : Measurable T_lp :=
    (measurable_toLpVec q p).comp (hT_meas.comp (measurable_ofLpVec q p))
  have hmap : (lpDensityMeasure q f).map T_lp = lpDensityMeasure q fTilde := by
    rw [lpDensityMeasure_def, lpDensityMeasure_def, Measure.map_map hT_lp (measurable_toLpVec q p),
      ← hT_map, Measure.map_map (measurable_toLpVec q p) hT_meas]; rfl
  have hW : TauCeti.wassersteinEDist 1 (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤
      ENNReal.ofReal (∫ y, ‖toLpVec q (T y - y)‖ * f y) := by
    rw [← hmap]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist hT_lp.aemeasurable 1).trans_eq ?_
    have hed : AEStronglyMeasurable (fun x ↦ edist x (T_lp x)) (lpDensityMeasure q f) :=
      (measurable_id.edist hT_lp).aestronglyMeasurable
    have hfun : Measurable fun x : LpVec q p ↦ ‖edist x (T_lp x)‖ₑ :=
      (measurable_id.edist hT_lp).eNorm
    have hae : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable
    have hg : AEMeasurable (fun y ↦ ‖edist (toLpVec q y) (T_lp (toLpVec q y))‖ₑ) volume :=
      ((measurable_toLpVec q p).edist (hT_lp.comp (measurable_toLpVec q p))).eNorm.aemeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hed, lpDensityMeasure_def,
      lintegral_map hfun (measurable_toLpVec q p), densityMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hae hg, ofReal_integral_eq_lintegral_ofReal hT_mom
        (ae_of_all _ fun y ↦ mul_nonneg (norm_nonneg _) (hf.1 y))]
    refine lintegral_congr fun y ↦ ?_
    simp only [eNorm_eq_self, Pi.mul_apply, edist_dist, dist_eq_norm]
    have hsub : toLpVec q y - T_lp (toLpVec q y) = -(toLpVec q (T y - y)) := by
      ext i; exact show y i - T y i = -(T y i - y i) by ring
    rw [hsub, norm_neg, ← ENNReal.ofReal_mul (hf.1 y), mul_comm]
  exact abs_kernel_contamination_bias_le_wassersteinOne hh
    (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hf.1 y))
    hf hfTilde hW hK_diff hK_supp x₀

end KernelContaminationBias

section DisplacementDensityBounds

/-- **Unconditional `(q, r) = (2, 2)` Brenier displacement interpolation density bound.**
For any bounded probability densities `f ≤ M_f` and `fTilde ≤ M_fTilde` on
`EuclideanSpace ℝ (Fin p)` at finite `W_2` distance, the Brenier optimal transport map `T`
pushing `densityMeasure f` to `densityMeasure fTilde` attains the `W_2` transport cost and
satisfies `(S_t)_# (f dx) ≤ max M_f M_fTilde dx` for every `t ∈ (0, 1)`. -/
theorem exists_brenier_transport_bounded_interp_density {p : ℕ} {M_f M_fTilde : ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hf_bdd : ∀ x, f x ≤ M_f) (hfTilde_bdd : ∀ x, fTilde x ≤ M_fTilde)
    (hfin : TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde) ≠ ∞) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (densityMeasure f).map T = densityMeasure fTilde ∧
      Integrable (fun y ↦ ‖T y - y‖ ^ 2 * f y) volume ∧
      (∫ y, ‖T y - y‖ ^ 2 * f y) ^ (1 / 2 : ℝ) ≤
        (TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde)).toReal ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (densityMeasure f).map (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M_f M_fTilde) • volume := by
  obtain ⟨T, hT_meas, hT_map, hT_int, hT_cost, hinterp⟩ :=
    PaperLib.MeasureTheory.quadratic_powerCost_displacement_density_le
      hf.1 hf.2.1 hf.2.2 hfTilde.1 hfTilde.2.1 hfTilde.2.2 hf_bdd hfTilde_bdd hfin
  refine ⟨T, hT_meas, hT_map, by simpa only [Real.rpow_two] using hT_int, ?_, hinterp⟩
  set W := TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde)
  have hint_nonneg : 0 ≤ ∫ y, ‖T y - y‖ ^ 2 * f y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hf.1 y)
  rw [← densityMeasure_def, ← densityMeasure_def] at hT_cost
  have h_toReal : ∫ y, ‖T y - y‖ ^ 2 * f y ≤ W.toReal ^ 2 := by
    calc ∫ y, ‖T y - y‖ ^ 2 * f y
        = (ENNReal.ofReal (∫ y, ‖T y - y‖ ^ 2 * f y)).toReal :=
          (ENNReal.toReal_ofReal hint_nonneg).symm
      _ ≤ (W ^ (2 : ℝ)).toReal := ENNReal.toReal_mono
          (ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin)
          (by simpa only [Real.rpow_two] using hT_cost)
      _ = W.toReal ^ 2 := by rw [← ENNReal.toReal_rpow, Real.rpow_two]
  calc (∫ y, ‖T y - y‖ ^ 2 * f y) ^ (1 / 2 : ℝ)
      ≤ (W.toReal ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hint_nonneg h_toReal (by norm_num)
    _ = W.toReal := by
        rw [← Real.rpow_natCast W.toReal 2, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

/-- **Cauchy–Schwarz `W_2` interpolation bound (`GPT.tex:393-402`).**
For any probability densities `f` and `f̃` on `EuclideanSpace ℝ (Fin p)` at finite `W_2` distance,
Brenier's optimal transport map `T` satisfies
`|∫ φ f̃ - ∫ φ f| ≤ (∫₀¹ ∫ ‖Dφ((1 - t)y + t T(y))‖² f(y) dy dt)^{1/2} · W_2(f, f̃)`. -/
theorem abs_integral_sub_integral_le_cauchySchwarz_wassersteinTwo {p : ℕ}
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hfin : TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde) ≠ ∞)
    {φ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (densityMeasure f).map T = densityMeasure fTilde ∧
      |(∫ y, φ y * fTilde y) - ∫ y, φ y * f y| ≤
        (∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ ^ 2 * f y) ^
          (1 / 2 : ℝ) *
          (TauCeti.wassersteinEDist 2 (densityMeasure f) (densityMeasure fTilde)).toReal := by
  let E := EuclideanSpace ℝ (Fin p)
  set μ : Measure E := densityMeasure f
  set ν : Measure E := densityMeasure fTilde
  have : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hf
  have : IsProbabilityMeasure ν := isProbabilityMeasure_densityMeasure hfTilde
  have hμ_ac : μ ≪ volume := by
    dsimp only [μ]
    rw [densityMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  have hcost_fin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ := by
    have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top μ ν
    rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
      TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top] at h2
    refine fun htop ↦ ENNReal.rpow_ne_top_of_nonneg zero_le_two hfin ?_
    rw [h2, htop, ENNReal.mul_top two_ne_zero]
  obtain ⟨u, _, _, _, _, hT_opt, _, _⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hμ_ac hcost_fin
  set T : E → E := gradient fun x ↦ (u x).toReal
  have hT_meas : Measurable T := TauCeti.measurable_gradient _
  have hT_map : μ.map T = ν := hT_opt.toHasLaw.map_eq
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (TauCeti.graphPlan T μ) μ ν :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT_opt.toHasLaw
      TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.aemeasurable).1 hT_opt
  have h2 := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top μ ν
  rw [ENNReal.toReal_ofNat, funext TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two,
    TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top, ← hopt_half.lintegral_eq,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top] at h2
  have hlint : ∫⁻ y, ‖T y - y‖ₑ ^ 2 ∂μ = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
    calc ∫⁻ y, ‖T y - y‖ₑ ^ 2 ∂μ
        = ∫⁻ a : E × E, 2 * ENNReal.ofReal (‖a.1 - a.2‖ ^ 2 / 2) ∂TauCeti.graphPlan T μ := by
          rw [TauCeti.graphPlan_def, lintegral_map
            (TauCeti.continuous_ofReal_norm_sub_sq_div_two.measurable.const_mul 2) (by fun_prop)]
          refine lintegral_congr fun y ↦ ?_
          have hpt := TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two (y, T y)
          rw [eDist_eq_eNorm_sub, eNorm_sub_rev, ENNReal.rpow_two] at hpt
          exact hpt
      _ = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := h2.symm
  have hae_f : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.2.1.aemeasurable
  have hlint_vol : ∫⁻ y, ENNReal.ofReal (‖T y - y‖ ^ 2 * f y) =
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
    rw [← hlint]
    dsimp only [μ]
    rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hae_f (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
      ← ENNReal.ofReal_mul (hf.1 y), mul_comm]
  have hT_sq : Integrable (fun y ↦ ‖T y - y‖ ^ 2 * f y) := by
    refine ⟨(((hT_meas.sub measurable_id).norm.pow_const 2).aemeasurable.mul
      hf.2.1.aemeasurable).aestronglyMeasurable, ?_⟩
    have habs : (fun y ↦ ‖‖T y - y‖ ^ 2 * f y‖ₑ) =
        fun y ↦ ENNReal.ofReal (‖T y - y‖ ^ 2 * f y) :=
      funext fun y ↦ Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hf.1 y))
    rw [HasFiniteIntegral, habs, hlint_vol]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hfin
  have hint_nonneg : 0 ≤ ∫ y, ‖T y - y‖ ^ 2 * f y :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hf.1 y)
  have h_eq_sq : ∫ y, ‖T y - y‖ ^ 2 * f y = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
    have hofReal : ENNReal.ofReal (∫ y, ‖T y - y‖ ^ 2 * f y) =
        TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hT_sq
        (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (hf.1 y)), hlint_vol]
    calc ∫ y, ‖T y - y‖ ^ 2 * f y
        = (ENNReal.ofReal (∫ y, ‖T y - y‖ ^ 2 * f y)).toReal :=
          (ENNReal.toReal_ofReal hint_nonneg).symm
      _ = (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)).toReal := by rw [hofReal]
      _ = (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
          rw [← ENNReal.toReal_rpow, Real.rpow_two]
  have hT_cost : (∫ y, ‖T y - y‖ ^ 2 * f y) ^ (1 / 2 : ℝ) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal := le_of_eq (by
    rw [h_eq_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num)
  refine ⟨T, hT_meas, hT_map, ?_⟩
  have hcs := abs_integral_sub_integral_le_cauchySchwarz hf hfTilde hT_meas hT_map hT_sq
    hφ_diff hφ_supp
  have hnonneg :
      0 ≤ (∫ t in (0 : ℝ)..1, ∫ y, ‖fderiv ℝ φ ((1 - t) • y + t • T y)‖ ^ 2 * f y) ^
        (1 / 2 : ℝ) :=
    Real.rpow_nonneg
      (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ ↦
        integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hf.1 y)) _
  exact hcs.trans (mul_le_mul_of_nonneg_left hT_cost hnonneg)

/-- Norm-equivalence comparison between Euclidean `W_{2, r}` and `ℓ_q` `W_{q, r}`:
`W_{2, r}(f, f̃) ≤ √p · W_{q, r}(f, f̃)` for all `p : ℕ`, `q ∈ [1, ∞]`, and `r ≥ 1`. -/
theorem wassersteinEDist_two_le_sqrt_mul {p : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)] {r : ℝ}
    (hr : 1 ≤ r) {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) (densityMeasure f) (densityMeasure fTilde) ≤
      ENNReal.ofReal (Real.sqrt p) *
        TauCeti.wassersteinEDist (ENNReal.ofReal r)
          (lpDensityMeasure q f) (lpDensityMeasure q fTilde) := by
  have : IsProbabilityMeasure (lpDensityMeasure q f) := isProbabilityMeasure_lpDensityMeasure q hf
  have : IsProbabilityMeasure (lpDensityMeasure q fTilde) :=
    isProbabilityMeasure_lpDensityMeasure q hfTilde
  let c : ℝ≥0 := ⟨Real.sqrt p, Real.sqrt_nonneg p⟩
  have hLip : LipschitzWith c (ofLpVec (q := q) (p := p)) := by
    refine lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h := norm_le_sqrt_mul_norm_toLpVec q (ofLpVec x - ofLpVec y)
    have hto : toLpVec q (ofLpVec x - ofLpVec y) = x - y := rfl
    rw [hto] at h; exact h
  have hmap_eq : ∀ g : EuclideanSpace ℝ (Fin p) → ℝ,
      (lpDensityMeasure q g).map ofLpVec = densityMeasure g := fun g ↦ by
    rw [lpDensityMeasure_def, Measure.map_map (measurable_ofLpVec q p) (measurable_toLpVec q p)]
    exact Measure.map_id
  let r' : ℝ≥0 := ⟨r, zero_le_one.trans hr⟩
  have hr_eq : ENNReal.ofReal r = (r' : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (zero_le_one.trans hr)
  have hc_eq : (c : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt p) := ENNReal.ofReal_coe_nnreal.symm
  rw [← hmap_eq f, ← hmap_eq fTilde, hr_eq, ← hc_eq]
  exact TauCeti.wassersteinEDist_map_le_mul (p := (r' : ℝ≥0∞)) measurable_edist
    (measurable_ofLpVec q p) hLip (lpDensityMeasure q f) (lpDensityMeasure q fTilde)

/-- **General `(q, r)` power-cost displacement interpolation density bound (`1 ≤ p`,
`q ∈ [1, ∞]`, `1 < r`).** Reduces `W_{q, r}(f, f̃) ≤ ε` to Euclidean `W_{2, r}(f, f̃) ≤ √p · ε`
via `wassersteinEDist_two_le_sqrt_mul` and applies
`PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le` at `q' = 2` to obtain a
measurable transport map `T` with `(∫ ‖T y - y‖^r f(y) dy)^{1/r} ≤ √p · ε` and uniform interpolant
density envelope `max M_f M_fTilde` on `(0, 1)`. -/
theorem exists_powerCost_transport_bounded_interp_density {p : ℕ} (hp : 1 ≤ p)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {r ε M_f M_fTilde : ℝ} (hr : 1 < r) (hε : 0 ≤ ε)
    {f fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : IsProbDensity f) (hfTilde : IsProbDensity fTilde)
    (hf_bdd : ∀ x, f x ≤ M_f) (hfTilde_bdd : ∀ x, fTilde x ≤ M_fTilde)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      (lpDensityMeasure q f) (lpDensityMeasure q fTilde) ≤ ENNReal.ofReal ε) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      (densityMeasure f).map T = densityMeasure fTilde ∧
      Integrable (fun y ↦ ‖T y - y‖ ^ r * f y) volume ∧
      (∫ y, ‖T y - y‖ ^ r * f y) ^ (1 / r) ≤ Real.sqrt p * ε ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (densityMeasure f).map (fun y ↦ (1 - t) • y + t • T y) ≤
          ENNReal.ofReal (max M_f M_fTilde) • volume := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hW2_le :
      TauCeti.wassersteinEDist (ENNReal.ofReal r) (densityMeasure f) (densityMeasure fTilde) ≤
        ENNReal.ofReal (Real.sqrt p * ε) := by
    calc TauCeti.wassersteinEDist (ENNReal.ofReal r) (densityMeasure f) (densityMeasure fTilde)
        ≤ ENNReal.ofReal (Real.sqrt p) * TauCeti.wassersteinEDist (ENNReal.ofReal r)
            (lpDensityMeasure q f) (lpDensityMeasure q fTilde) :=
          wassersteinEDist_two_le_sqrt_mul q hr.le hf hfTilde
      _ ≤ ENNReal.ofReal (Real.sqrt p) * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hW zero_le
      _ = ENNReal.ofReal (Real.sqrt p * ε) := (ENNReal.ofReal_mul (Real.sqrt_nonneg p)).symm
  have hid : (WithLp.toLp (2 : ℝ≥0∞) ∘ WithLp.ofLp :
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) = id := rfl
  have hfin2 : TauCeti.wassersteinEDist (ENNReal.ofReal r)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map (WithLp.toLp 2 ∘ WithLp.ofLp))
      ((volume.withDensity fun x ↦ ENNReal.ofReal (fTilde x)).map
        (WithLp.toLp 2 ∘ WithLp.ofLp)) ≠ ∞ := by
    rw [hid, Measure.map_id, Measure.map_id]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW2_le
  obtain ⟨T, hT_meas, hT_map, hT_int, hT_cost, hinterp⟩ :=
    PaperLib.MeasureTheory.gangboMcCann_powerCost_displacement_density_le hp
      (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hr
      hf.1 hf.2.1 hf.2.2 hfTilde.1 hfTilde.2.1 hfTilde.2.2 hf_bdd hfTilde_bdd hfin2
  refine ⟨T, hT_meas, hT_map, hT_int, ?_, hinterp⟩
  have hint_nonneg : 0 ≤ ∫ y, ‖T y - y‖ ^ r * f y :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.1 y)
  have hsqrt_eps_nonneg : 0 ≤ Real.sqrt p * ε := mul_nonneg (Real.sqrt_nonneg p) hε
  have hint_le : ∫ y, ‖T y - y‖ ^ r * f y ≤ (Real.sqrt p * ε) ^ r := by
    rw [hid, Measure.map_id, Measure.map_id] at hT_cost
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsqrt_eps_nonneg r)).1 ?_
    exact hT_cost.trans ((ENNReal.rpow_le_rpow hW2_le hr_pos.le).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hsqrt_eps_nonneg hr_pos.le))
  calc (∫ y, ‖T y - y‖ ^ r * f y) ^ (1 / r)
      ≤ ((Real.sqrt p * ε) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hint_nonneg hint_le (one_div_nonneg.2 hr_pos.le)
    _ = Real.sqrt p * ε := by
        rw [← Real.rpow_mul hsqrt_eps_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one]

end DisplacementDensityBounds

end Papers.arxiv_2511_18828
