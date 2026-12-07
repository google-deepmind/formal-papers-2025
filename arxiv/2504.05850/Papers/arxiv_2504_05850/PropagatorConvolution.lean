module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.Propagators
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Propagator Chain Convolutions via Schwinger Parameters

Formalizes the Gamma-function prefactor `chainConvolutionCoeff` and the $D$-dimensional Euclidean
propagator chain convolution integral (`\label{convolution}`, `gft2.tex:337--341`) via Schwinger
parameterization, Gaussian completion of squares, and Beta-integral reduction.

## Main declarations

* `chainConvolutionCoeff`: Gamma-function prefactor of Equation (`\label{convolution}`).
* `integrable_scalar_chain_convolution`: Lebesgue integrability of the two-propagator chain in the
  convergent weight strip $0 < \nu, \mu < 1 + 1/\lambda$, $\nu + \mu > 1 + 1/\lambda$.
* `integral_scalar_chain_convolution`, `integral_diffPropagator_zero_chain_convolution`,
  `integral_diffPropagator_chain_convolution`: exact evaluation of the $D$-dimensional scalar and
  arbitrary-spin differential propagator chain convolution integrals.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 2
(`\label{convolution}`, lines 335--343).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory Real Set

namespace Papers.arxiv_2504_05850

/-- Schwinger-parameter chain convolution coefficient
$G^{(a, b)}(\nu, \mu) = \frac{\Gamma(1 + \frac{a}{2} + \lambda(1 - \nu)) \,
\Gamma(1 + \frac{b}{2} + \lambda(1 - \mu)) \,
\Gamma(\lambda(\nu + \mu - 1) - 1 - \frac{a + b}{2})}
{\Gamma(2 + \frac{a + b}{2} + \lambda(2 - \nu - \mu)) \,
\Gamma(\lambda\nu - \frac{a}{2}) \, \Gamma(\lambda\mu - \frac{b}{2})}$. -/
def chainConvolutionCoeff (lam ν μ : ℝ) (a b : ℕ) : ℝ :=
  Real.Gamma (1 + (a : ℝ) / 2 + lam * (1 - ν)) *
    Real.Gamma (1 + (b : ℝ) / 2 + lam * (1 - μ)) *
    Real.Gamma (lam * (ν + μ - 1) - 1 - ((a + b : ℕ) : ℝ) / 2) /
    (Real.Gamma (2 + ((a + b : ℕ) : ℝ) / 2 + lam * (2 - ν - μ)) *
      Real.Gamma (lam * ν - (a : ℝ) / 2) *
      Real.Gamma (lam * μ - (b : ℝ) / 2))

/-- Unfolding lemma for `chainConvolutionCoeff`. -/
theorem chainConvolutionCoeff_def (lam ν μ : ℝ) (a b : ℕ) :
    chainConvolutionCoeff lam ν μ a b =
      Real.Gamma (1 + (a : ℝ) / 2 + lam * (1 - ν)) *
        Real.Gamma (1 + (b : ℝ) / 2 + lam * (1 - μ)) *
        Real.Gamma (lam * (ν + μ - 1) - 1 - ((a + b : ℕ) : ℝ) / 2) /
        (Real.Gamma (2 + ((a + b : ℕ) : ℝ) / 2 + lam * (2 - ν - μ)) *
          Real.Gamma (lam * ν - (a : ℝ) / 2) *
          Real.Gamma (lam * μ - (b : ℝ) / 2)) := rfl

private lemma measure_singleton_euclideanSpace {D : ℕ} (hD : 0 < D)
    (x : EuclideanSpace ℝ (Fin D)) :
    (volume : Measure (EuclideanSpace ℝ (Fin D))) {x} = 0 := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  rw [← (PiLp.volume_preserving_toLp (Fin D)).measure_preimage
    (measurableSet_singleton x).nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ⁻¹' {x} = {x.ofLp} := by
    ext u
    simp [WithLp.ext_iff]
  rw [hpre, measure_singleton]

private lemma ae_ne_euclideanSpace {D : ℕ} (hD : 0 < D)
    (x : EuclideanSpace ℝ (Fin D)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin D), y ≠ x :=
  ae_iff.mpr (by simpa using measure_singleton_euclideanSpace hD x)

private lemma inner_complete_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y z : E) :
    ‖y - x‖ ^ 2 / t + ‖y - z‖ ^ 2 / s =
      ((t + s) / (t * s)) * ‖y - ((s / (t + s)) • x + (t / (t + s)) • z)‖ ^ 2 +
        ‖z - x‖ ^ 2 / (t + s) := by
  have hts : t + s ≠ 0 := (add_pos ht hs).ne'
  rw [norm_sub_sq_real y x, norm_sub_sq_real y z, norm_sub_sq_real z x,
    norm_sub_sq_real y ((s / (t + s)) • x + (t / (t + s)) • z),
    norm_add_sq_real ((s / (t + s)) • x) ((t / (t + s)) • z),
    inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le (add_pos ht hs).le),
    Real.norm_of_nonneg (div_nonneg ht.le (add_pos ht hs).le),
    real_inner_comm z x]
  field_simp
  ring

private lemma lintegral_exp_neg_mul_norm_sub_sq {D : ℕ} {b : ℝ} (hb : 0 < b)
    (y₀ : EuclideanSpace ℝ (Fin D)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-b * ‖y - y₀‖ ^ 2)) =
      ENNReal.ofReal ((π / b) ^ ((D : ℝ) / 2)) := by
  have hshift :
      (∫⁻ y : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-b * ‖y - y₀‖ ^ 2))) =
      ∫⁻ y : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-b * ‖y‖ ^ 2)) := by
    have h := lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin D))))
      (fun y : EuclideanSpace ℝ (Fin D) ↦ ENNReal.ofReal (Real.exp (-b * ‖y‖ ^ 2))) (-y₀)
    simpa [sub_eq_add_neg] using h
  have hintC := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin D) (b := (b : ℂ)) (by simpa using hb) 0 0
  have hintR : Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-b * ‖y‖ ^ 2)) := by
    refine hintC.norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero, show -(b : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-b * ‖y‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hintR
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le)]
  congr 1
  have hC := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin D) (b := (b : ℂ)) (by simpa using hb) 0 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Complex.exp_zero, mul_one, Fintype.card_fin] at hC
  have hC' : ∫ v : EuclideanSpace ℝ (Fin D), RCLike.ofReal (Real.exp (-b * ‖v‖ ^ 2)) =
      (((π / b) ^ ((D : ℝ) / 2) : ℝ) : ℂ) := by
    convert hC using 1
    · exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [Complex.ofReal_exp])
    · rw [← Complex.ofReal_div, Complex.ofReal_cpow (div_pos pi_pos hb).le]; push_cast; rfl
  rw [integral_ofReal] at hC'
  exact Complex.ofReal_injective hC'

private lemma lintegral_rpow_mul_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1)) * Real.exp (-(r / t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (rpow_nonneg ht.le _) (Real.exp_pos _).le),
    TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha hr]

private lemma betaIntegral_re_eq_gamma {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (Complex.betaIntegral A B).re = Real.Gamma A * Real.Gamma B / Real.Gamma (A + B) := by
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by simpa using hA : 0 < (A : ℂ).re) (by simpa using hB : 0 < (B : ℂ).re)
  have hne : Complex.Gamma ((A + B : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos hA hB)).ne'
  have hdiv : Complex.betaIntegral A B =
      Complex.Gamma A * Complex.Gamma B / Complex.Gamma ((A + B : ℝ) : ℂ) := by
    rw [eq_div_iff hne, mul_comm]; simpa [Complex.ofReal_add] using hG.symm
  rw [hdiv, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma lintegral_Ioo_rpow_mul_sub {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1)) =
      ENNReal.ofReal (u ^ (A + B - 1) *
        (Real.Gamma A * Real.Gamma B / Real.Gamma (A + B))) := by
  rw [← betaIntegral_re_eq_gamma hA hB]
  have hintC : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ ((A : ℂ) - 1) * ((u : ℂ) - t) ^ ((B : ℂ) - 1)) volume 0 u := by
    have h1 := (Complex.betaIntegral_convergent (u := (A : ℂ)) (v := (B : ℂ))
      (by simpa using hA) (by simpa using hB)).comp_mul_left (c := u⁻¹)
    rw [zero_div, div_inv_eq_mul, one_mul] at h1
    refine (h1.const_mul ((u : ℂ) ^ ((A : ℂ) + (B : ℂ) - 2))).congr fun t ht ↦ ?_
    rw [uIoc_of_le hu.le] at ht
    have ht0 : 0 ≤ u⁻¹ * t := mul_nonneg (inv_nonneg.mpr hu.le) ht.1.le
    have ht1 : 0 ≤ 1 - u⁻¹ * t := sub_nonneg.mpr ((inv_mul_le_iff₀ hu).mpr (by simpa using ht.2))
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hA' : (u : ℂ) ^ ((A : ℂ) - 1) * ((u⁻¹ * t : ℝ) : ℂ) ^ ((A : ℂ) - 1) =
        (t : ℂ) ^ ((A : ℂ) - 1) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hu.le ht0]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hB' : (u : ℂ) ^ ((B : ℂ) - 1) * ((1 - u⁻¹ * t : ℝ) : ℂ) ^ ((B : ℂ) - 1) =
        ((u : ℂ) - t) ^ ((B : ℂ) - 1) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hu.le ht1]; push_cast
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [show (u : ℂ) ^ ((A : ℂ) + (B : ℂ) - 2) =
          (u : ℂ) ^ ((A : ℂ) - 1) * (u : ℂ) ^ ((B : ℂ) - 1) by
        rw [← Complex.cpow_add _ _ hne]; congr 1; ring, ← hA', ← hB']; push_cast; ring
  have hintC' : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((A : ℂ) - 1) * ((u : ℂ) - t) ^ ((B : ℂ) - 1)) (Ioo 0 u) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hintC).mono_set Ioo_subset_Ioc_self
  have hre_pt : ∀ t ∈ Ioo (0 : ℝ) u,
      ((t : ℂ) ^ ((A : ℂ) - 1) * ((u : ℂ) - t) ^ ((B : ℂ) - 1)).re =
        t ^ (A - 1) * (u - t) ^ (B - 1) := fun t ht ↦ by
    rw [show (t : ℂ) ^ ((A : ℂ) - 1) = ((t ^ (A - 1) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow ht.1.le]; simp,
      show ((u : ℂ) - t) ^ ((B : ℂ) - 1) = (((u - t) ^ (B - 1) : ℝ) : ℂ) by
        rw [← Complex.ofReal_sub, Complex.ofReal_cpow (sub_pos.mpr ht.2).le]; simp,
      ← Complex.ofReal_mul]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal (hintC'.re.congr_fun hre_pt measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_pos.mpr ht.2).le _))]
  congr 1
  have heq_int : ∫ t in Ioo (0 : ℝ) u, t ^ (A - 1) * (u - t) ^ (B - 1) =
      (∫ t in (0 : ℝ)..u, (t : ℂ) ^ ((A : ℂ) - 1) * ((u : ℂ) - t) ^ ((B : ℂ) - 1)).re := by
    conv_rhs =>
      rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC']
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hre_pt t ht).symm
  rw [heq_int, Complex.betaIntegral_scaled (A : ℂ) (B : ℂ) hu, Complex.mul_re,
    show (u : ℂ) ^ ((A : ℂ) + (B : ℂ) - 1) = ((u ^ (A + B - 1) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hu.le]; simp,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma measurable_numPropagator (D : ℕ) (ν : ℝ) {k : ℕ} (α : Fin k → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    Measurable (numPropagator D ν α x) := by
  rw [funext (numPropagator_def D ν α x)]
  refine Measurable.ite (by simp) measurable_const (Measurable.mul
    (Finset.measurable_prod Finset.univ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (α i)).continuous.sub continuous_const).measurable)
    ((continuous_id.sub continuous_const).norm.measurable.pow_const _))

private lemma measurable_scalar_chain_prod {D : ℕ} (ν μ : ℝ)
    (x z : EuclideanSpace ℝ (Fin D)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
      numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) := by
  refine Measurable.mul (measurable_numPropagator D ν Fin.elim0 x) ?_
  rw [show (fun y : EuclideanSpace ℝ (Fin D) ↦
      numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) =
      fun y ↦ (-1 : ℝ) ^ 0 * numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) z y from
    funext fun y ↦ numPropagator_swap D μ Fin.elim0 z y]
  exact measurable_const.mul (measurable_numPropagator D μ Fin.elim0 z)

private lemma lintegral_Ioi_Ioi_sum_change {A B c R : ℝ} :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ c * Real.exp (-(R / (t + s))))) =
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u,
      ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1) * u ^ c * Real.exp (-(R / u))) := by
  let H : ℝ → ℝ → ℝ≥0∞ := fun u t ↦
    ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1) * u ^ c * Real.exp (-(R / u)))
  have hH_meas : Measurable (fun q' : ℝ × ℝ ↦ H q'.1 q'.2) :=
    Measurable.ennreal_ofReal (((measurable_snd.pow_const _).mul
      ((measurable_fst.sub measurable_snd).pow_const _)).mul (measurable_fst.pow_const _) |>.mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_fst).neg))
  have hshift_inner : ∀ t : ℝ, (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ c * Real.exp (-(R / (t + s))))) =
      ∫⁻ u : ℝ, if t < u then H u t else 0 := fun t ↦ by
    let g : ℝ → ℝ≥0∞ := fun u ↦ (Ioi (0 : ℝ)).indicator (fun s ↦
      ENNReal.ofReal (t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ c * Real.exp (-(R / (t + s)))))
      (u - t)
    rw [← lintegral_indicator measurableSet_Ioi,
      show (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s' ↦ ENNReal.ofReal
        (t ^ (A - 1) * s' ^ (B - 1) * (t + s') ^ c * Real.exp (-(R / (t + s'))))) s) =
        fun s ↦ g (t + s) from funext fun s ↦ by simp [g, add_sub_cancel_left],
      lintegral_add_left_eq_self g t]
    refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [g, indicator, mem_Ioi, sub_pos]; split_ifs <;> [simp [H]; rfl]
  simp_rw [hshift_inner]
  have hite_meas : Measurable (fun q' : ℝ × ℝ ↦ if q'.1 < q'.2 then H q'.2 q'.1 else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hH_meas.comp measurable_swap) measurable_const
  rw [← lintegral_prod _ hite_meas.aemeasurable, lintegral_prod_symm _ hite_meas.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu)]
    dsimp only
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [indicator, mem_Ioi, mem_Ioo]
    by_cases ht0 : 0 < t <;> by_cases htu : t < u <;> simp [ht0, htu, H]
  · rw [indicator_of_notMem (by simpa using hu)]
    exact setLIntegral_eq_zero measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [show ¬ (t < u) by linarith]

private lemma lintegral_Ioi_Ioi_beta_rpow {A B c R r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hr : 0 < r) (hR : 0 < R) (hr_eq : c + (A + B - 1) = -(r + 1)) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ c * Real.exp (-(R / (t + s))))) =
    ENNReal.ofReal (Real.Gamma A * Real.Gamma B / Real.Gamma (A + B)) *
      ENNReal.ofReal ((1 / R) ^ r * Real.Gamma r) := by
  rw [lintegral_Ioi_Ioi_sum_change, ← lintegral_rpow_mul_exp_neg_div_Ioi hr hR,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have huc : 0 ≤ u ^ c * Real.exp (-(R / u)) := by positivity
  have hinner : (∫⁻ t in Ioo (0 : ℝ) u,
        ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1) * u ^ c * Real.exp (-(R / u)))) =
      ENNReal.ofReal (u ^ c * Real.exp (-(R / u))) *
        ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← ENNReal.ofReal_mul huc]; congr 1; ring
  rw [hinner, lintegral_Ioo_rpow_mul_sub hA hB hu, ← ENNReal.ofReal_mul huc,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hA).le
      (Real.Gamma_pos_of_pos hB).le) (Real.Gamma_pos_of_pos (add_pos hA hB)).le)]
  congr 1
  rw [← show u ^ c * u ^ (A + B - 1) = u ^ (-(r + 1)) by rw [← rpow_add hu, hr_eq]]
  ring

private lemma lintegral_scalar_chain_convolution {D : ℕ} (hD : 3 ≤ D) {ν μ : ℝ}
    (hν0 : 0 < ν) (hμ0 : 0 < μ) (hν1 : ν < 1 + 1 / lambdaDim D)
    (hμ1 : μ < 1 + 1 / lambdaDim D) (hνμ : 1 + 1 / lambdaDim D < ν + μ)
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    ∫⁻ y : EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
          numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) =
      ENNReal.ofReal ((π : ℝ) ^ ((D : ℝ) / 2) * chainConvolutionCoeff (lambdaDim D) ν μ 0 0 *
        numPropagator D (ν + μ - 1 - 1 / lambdaDim D) (Fin.elim0 : Fin 0 → Fin D) x z) := by
  have hDpos : 0 < D := by omega
  have hlam_pos : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hDhalf : (D : ℝ) / 2 = lambdaDim D + 1 := by rw [← two_mul_lambdaDim_add_two D]; ring
  set lam : ℝ := lambdaDim D; set p : ℝ := lam * ν; set q : ℝ := lam * μ
  set A : ℝ := 1 + lam * (1 - ν); set B : ℝ := 1 + lam * (1 - μ)
  set ν' : ℝ := ν + μ - 1 - 1 / lam; set r : ℝ := lam * ν'
  have hlam_add : lam * (1 + 1 / lam) = lam + 1 := by field_simp [hlam_pos.ne']
  have hp : 0 < p := mul_pos hlam_pos hν0
  have hq : 0 < q := mul_pos hlam_pos hμ0
  have hA : 0 < A := by
    have := mul_lt_mul_of_pos_left hν1 hlam_pos
    have : A = lam + 1 - lam * ν := by dsimp only [A]; ring
    linarith
  have hB : 0 < B := by
    have := mul_lt_mul_of_pos_left hμ1 hlam_pos
    have : B = lam + 1 - lam * μ := by dsimp only [B]; ring
    linarith
  have hr : 0 < r := by
    have := mul_lt_mul_of_pos_left hνμ hlam_pos
    have : r = lam * (ν + μ) - (lam + 1) := by
      simp only [r, ν']; field_simp [hlam_pos.ne']; ring
    linarith
  set R : ℝ := ‖z - x‖ ^ 2
  have hR : 0 < R := pow_pos (norm_sub_pos_iff.mpr hxz.symm) 2
  let Φ : EuclideanSpace ℝ (Fin D) × ℝ × ℝ → ℝ≥0∞ := fun ⟨y, t, s⟩ ↦
    ENNReal.ofReal (t ^ (-(p + 1)) * s ^ (-(q + 1)) *
      Real.exp (-‖y - x‖ ^ 2 / t - ‖y - z‖ ^ 2 / s))
  have hΦ_meas : Measurable Φ := Measurable.ennreal_ofReal
    (((measurable_fst.comp measurable_snd).pow_const _ |>.mul
      ((measurable_snd.comp measurable_snd).pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        ((((((continuous_id.sub continuous_const).norm.pow 2).measurable.comp
          measurable_fst).neg).div (measurable_fst.comp measurable_snd)).sub
          ((((continuous_id.sub continuous_const).norm.pow 2).measurable.comp
            measurable_fst).div (measurable_snd.comp measurable_snd)))))
  let μts : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  have hmeas_prod : Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
      ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z)) :=
    (measurable_scalar_chain_prod ν μ x z).ennreal_ofReal
  have hLHS :
      (∫⁻ y : EuclideanSpace ℝ (Fin D), ∫⁻ ts : ℝ × ℝ, Φ (y, ts.1, ts.2) ∂μts) =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q) *
        ∫⁻ y : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
            numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) := by
    rw [← lintegral_const_mul _ hmeas_prod]; refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_euclideanSpace hDpos x, ae_ne_euclideanSpace hDpos z] with y hyx hyz
    have hrx : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hyx) 2
    have hrz : 0 < ‖y - z‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hyz) 2
    have hsplit : (∫⁻ ts : ℝ × ℝ, Φ (y, ts.1, ts.2) ∂μts) =
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(p + 1)) * Real.exp (-(‖y - x‖ ^ 2 / t)))) *
        (∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-(q + 1)) * Real.exp (-(‖y - z‖ ^ 2 / s)))) := by
      have hm1 : AEMeasurable (fun t : ℝ ↦
          ENNReal.ofReal (t ^ (-(p + 1)) * Real.exp (-(‖y - x‖ ^ 2 / t))))
          (volume.restrict (Ioi 0)) := (by fun_prop : Measurable _).aemeasurable
      have hm2 : AEMeasurable (fun s : ℝ ↦
          ENNReal.ofReal (s ^ (-(q + 1)) * Real.exp (-(‖y - z‖ ^ 2 / s))))
          (volume.restrict (Ioi 0)) := (by fun_prop : Measurable _).aemeasurable
      rw [← lintegral_prod_mul hm1 hm2]; refine lintegral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with
        ⟨t, s⟩ (ht : 0 < t) (hs : 0 < s)
      dsimp only [Φ]
      rw [← ENNReal.ofReal_mul (by positivity),
        show Real.exp (-‖y - x‖ ^ 2 / t - ‖y - z‖ ^ 2 / s) =
          Real.exp (-(‖y - x‖ ^ 2 / t)) * Real.exp (-(‖y - z‖ ^ 2 / s)) by
          rw [← Real.exp_add]; congr 1; ring]
      congr 1; ring
    rw [hsplit, lintegral_rpow_mul_exp_neg_div_Ioi hp hrx,
      lintegral_rpow_mul_exp_neg_div_Ioi hq hrz,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [numPropagator_of_ne D ν Fin.elim0 hyx.symm, numPropagator_of_ne D μ Fin.elim0 hyz]
    have hpx : (1 / ‖y - x‖ ^ 2) ^ p = ‖y - x‖ ^ (-(2 * lam * ν)) := by
      rw [one_div, inv_rpow (sq_nonneg _), ← rpow_neg (sq_nonneg _),
        ← rpow_natCast ‖y - x‖ 2, ← rpow_mul (norm_nonneg _)]
      congr 1; simp only [p]; push_cast; ring
    have hqz : (1 / ‖y - z‖ ^ 2) ^ q = ‖z - y‖ ^ (-(2 * lam * μ)) := by
      rw [norm_sub_rev z y, one_div, inv_rpow (sq_nonneg _), ← rpow_neg (sq_nonneg _),
        ← rpow_natCast ‖y - z‖ 2, ← rpow_mul (norm_nonneg _)]
      congr 1; simp only [q]; push_cast; ring
    rw [hpx, hqz]; simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero, lam]; ring
  have hRHS :
      (∫⁻ ts : ℝ × ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, ts.1, ts.2) ∂volume ∂μts) =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q) *
        ENNReal.ofReal ((π : ℝ) ^ ((D : ℝ) / 2) * chainConvolutionCoeff lam ν μ 0 0 *
          numPropagator D ν' (Fin.elim0 : Fin 0 → Fin D) x z) := by
    let G : ℝ → ℝ → ℝ := fun t s ↦
      t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) * Real.exp (-(R / (t + s)))
    have hstep1 :
        (∫⁻ ts : ℝ × ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, ts.1, ts.2) ∂volume ∂μts) =
        ENNReal.ofReal ((π : ℝ) ^ ((D : ℝ) / 2)) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (G t s) := by
      have hy_ts : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s →
          (∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, t, s)) =
          ENNReal.ofReal ((π : ℝ) ^ ((D : ℝ) / 2)) * ENNReal.ofReal (G t s) := fun t ht s hs ↦ by
        set b : ℝ := (t + s) / (t * s)
        have hb : 0 < b := div_pos (add_pos ht hs) (mul_pos ht hs)
        set y₀ : EuclideanSpace ℝ (Fin D) := (s / (t + s)) • x + (t / (t + s)) • z
        have hy_eq : (∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, t, s)) =
            ENNReal.ofReal (t ^ (-(p + 1)) * s ^ (-(q + 1)) * Real.exp (-(R / (t + s)))) *
              ∫⁻ y : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-b * ‖y - y₀‖ ^ 2)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only [Φ]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          rw [show Real.exp (-‖y - x‖ ^ 2 / t - ‖y - z‖ ^ 2 / s) =
              Real.exp (-(R / (t + s))) * Real.exp (-b * ‖y - y₀‖ ^ 2) by
            rw [← Real.exp_add]; congr 1
            have hcs := inner_complete_square ht hs x y z
            simp only [R, b, y₀, neg_div, neg_mul]; linarith]; ring
        rw [hy_eq, lintegral_exp_neg_mul_norm_sub_sq hb y₀, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [G]
        have hts : 0 < t + s := add_pos ht hs
        have hpi : (π / b) ^ ((D : ℝ) / 2) = π ^ ((D : ℝ) / 2) *
            t ^ ((D : ℝ) / 2) * s ^ ((D : ℝ) / 2) * (t + s) ^ (-((D : ℝ) / 2)) := by
          rw [show π / b = (π * t * s) / (t + s) by
              simp only [b]; field_simp [ht.ne', hs.ne', hts.ne'],
            div_rpow (by positivity) hts.le, mul_rpow (by positivity) hs.le,
            mul_rpow pi_pos.le ht.le, div_eq_mul_inv, ← rpow_neg hts.le]
        have hAt : t ^ (-(p + 1)) * t ^ ((D : ℝ) / 2) = t ^ (A - 1) := by
          rw [← rpow_add ht]; congr 1; rw [hDhalf]; simp only [A, p]; ring
        have hBs : s ^ (-(q + 1)) * s ^ ((D : ℝ) / 2) = s ^ (B - 1) := by
          rw [← rpow_add hs]; congr 1; rw [hDhalf]; simp only [B, q]; ring
        rw [hpi, show t ^ (-(p + 1)) * s ^ (-(q + 1)) * Real.exp (-(R / (t + s))) *
              (π ^ ((D : ℝ) / 2) * t ^ ((D : ℝ) / 2) * s ^ ((D : ℝ) / 2) *
                (t + s) ^ (-((D : ℝ) / 2))) =
            π ^ ((D : ℝ) / 2) * ((t ^ (-(p + 1)) * t ^ ((D : ℝ) / 2)) *
              (s ^ (-(q + 1)) * s ^ ((D : ℝ) / 2)) * (t + s) ^ (-((D : ℝ) / 2)) *
              Real.exp (-(R / (t + s)))) by ring, hAt, hBs]
      have hm_pair : Measurable (fun q' : ℝ × ℝ ↦ ENNReal.ofReal (G q'.1 q'.2)) := by
        dsimp only [G]; fun_prop
      have hm_t : Measurable (fun t : ℝ ↦
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (G t s)) := hm_pair.lintegral_prod_right'
      dsimp only [μts]
      rw [lintegral_prod _ (hΦ_meas.lintegral_prod_left').aemeasurable,
        show (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, t, s)) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((π : ℝ) ^ ((D : ℝ) / 2)) *
            ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (G t s) from
          setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
            have hm_s : Measurable (fun s : ℝ ↦ ENNReal.ofReal (G t s)) :=
              hm_pair.comp measurable_prodMk_left
            rw [← lintegral_const_mul _ hm_s]
            exact setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ hy_ts t ht s hs,
        lintegral_const_mul _ hm_t]
    have hr_eq : -((D : ℝ) / 2) + (A + B - 1) = -(r + 1) := by
      rw [hDhalf]; simp only [A, B, r, ν']; field_simp [hlam_pos.ne']; ring
    rw [hstep1, lintegral_Ioi_Ioi_beta_rpow hA hB hr hR hr_eq, ← mul_assoc,
      ← ENNReal.ofReal_mul (rpow_nonneg pi_pos.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg pi_pos.le _)
        (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hA).le (Real.Gamma_pos_of_pos hB).le)
          (Real.Gamma_pos_of_pos (add_pos hA hB)).le)),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos hp).le
        (Real.Gamma_pos_of_pos hq).le)]
    congr 1
    rw [numPropagator_of_ne D ν' Fin.elim0 hxz,
      show (1 / R) ^ r = ‖z - x‖ ^ (-(2 * lam * ν')) by
        simp only [R]; rw [one_div, inv_rpow (sq_nonneg _), ← rpow_neg (sq_nonneg _),
          ← rpow_natCast ‖z - x‖ 2, ← rpow_mul (norm_nonneg _)]
        congr 1; dsimp only [r]; push_cast; ring,
      show chainConvolutionCoeff lam ν μ 0 0 =
          Real.Gamma A * Real.Gamma B * Real.Gamma r /
            (Real.Gamma (A + B) * Real.Gamma p * Real.Gamma q) by
        simp only [chainConvolutionCoeff, Nat.cast_zero, zero_div, add_zero, sub_zero]
        rw [show lam * (ν + μ - 1) - 1 = r by dsimp only [r, ν']; field_simp [hlam_pos.ne'],
          show 2 + lam * (2 - ν - μ) = A + B by dsimp only [A, B]; ring]]
    have hGp := (Real.Gamma_pos_of_pos hp).ne'
    have hGq := (Real.Gamma_pos_of_pos hq).ne'
    simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero, lam]; field_simp
  have hfub :
      (∫⁻ y : EuclideanSpace ℝ (Fin D), ∫⁻ ts : ℝ × ℝ, Φ (y, ts.1, ts.2) ∂μts) =
      ∫⁻ ts : ℝ × ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin D), Φ (y, ts.1, ts.2) ∂volume ∂μts := by
    dsimp only [μts]
    rw [← lintegral_prod _ hΦ_meas.aemeasurable, lintegral_prod_symm Φ hΦ_meas.aemeasurable]
  exact (ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (mul_pos (Real.Gamma_pos_of_pos hp)
      (Real.Gamma_pos_of_pos hq))).ne' ENNReal.ofReal_ne_top).mp
    (hLHS.symm.trans (hfub.trans hRHS))

/-- Integrability of the scalar chain convolution integrand
$y \mapsto Q^\emptyset_\nu(x, y) Q^\emptyset_\mu(y, z)$ on $\mathbb{R}^D$
for $D \ge 3$, $0 < \nu, \mu < 1 + 1/\lambda$, $\nu + \mu > 1 + 1/\lambda$,
and $x \neq z$. -/
theorem integrable_scalar_chain_convolution {D : ℕ} (hD : 3 ≤ D) {ν μ : ℝ}
    (hν0 : 0 < ν) (hμ0 : 0 < μ) (hν1 : ν < 1 + 1 / lambdaDim D)
    (hμ1 : μ < 1 + 1 / lambdaDim D) (hνμ : 1 + 1 / lambdaDim D < ν + μ)
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦
      numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) := by
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin D) ↦
      numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) volume :=
    (measurable_scalar_chain_prod ν μ x z).aestronglyMeasurable
  have hnonneg : ∀ y : EuclideanSpace ℝ (Fin D),
      0 ≤ numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z := fun y ↦ by
    rw [numPropagator_def, numPropagator_def]; split_ifs <;> positivity
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ y : EuclideanSpace ℝ (Fin D),
      ‖numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z‖ₑ) =
      ∫⁻ y : EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
          numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) from
      lintegral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg y)]),
    lintegral_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz]
  exact ENNReal.ofReal_lt_top

/-- Scalar chain convolution identity in $D \ge 3$ dimensions:
$\pi^{-D/2} \int_{\mathbb{R}^D} Q^\emptyset_\nu(x, y) Q^\emptyset_\mu(y, z) \, \mathrm{d}y =
G^{(0, 0)}(\nu, \mu) Q^\emptyset_{\nu + \mu - 1 - 1/\lambda}(x, z)$
for $0 < \nu, \mu < 1 + 1/\lambda$, $\nu + \mu > 1 + 1/\lambda$, and $x \neq z$. -/
theorem integral_scalar_chain_convolution {D : ℕ} (hD : 3 ≤ D) {ν μ : ℝ}
    (hν0 : 0 < ν) (hμ0 : 0 < μ) (hν1 : ν < 1 + 1 / lambdaDim D)
    (hμ1 : μ < 1 + 1 / lambdaDim D) (hνμ : 1 + 1 / lambdaDim D < ν + μ)
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        (∫ y : EuclideanSpace ℝ (Fin D),
          numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
            numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) =
      chainConvolutionCoeff (lambdaDim D) ν μ 0 0 *
        numPropagator D (ν + μ - 1 - 1 / lambdaDim D) (Fin.elim0 : Fin 0 → Fin D) x z := by
  have hint := integrable_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz
  have hnonneg : ∀ y : EuclideanSpace ℝ (Fin D),
      0 ≤ numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
        numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z := fun y ↦ by
    rw [numPropagator_def, numPropagator_def]; split_ifs <;> positivity
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)
  rw [lintegral_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz] at hofReal
  have hlam : 0 < lambdaDim D := lambdaDim_pos (by omega)
  have hlam_add : lambdaDim D * (1 + 1 / lambdaDim D) = lambdaDim D + 1 := by
    field_simp [hlam.ne']
  have hA : 0 < 1 + lambdaDim D * (1 - ν) := by
    have := mul_lt_mul_of_pos_left hν1 hlam; linarith
  have hB : 0 < 1 + lambdaDim D * (1 - μ) := by
    have := mul_lt_mul_of_pos_left hμ1 hlam; linarith
  have hr : 0 < lambdaDim D * (ν + μ - 1) - 1 := by
    have := mul_lt_mul_of_pos_left hνμ hlam; linarith
  have hcoeff_nonneg : 0 ≤ chainConvolutionCoeff (lambdaDim D) ν μ 0 0 := by
    rw [chainConvolutionCoeff_def]; simp only [Nat.cast_zero, zero_div, add_zero, sub_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hA).le
        (Real.Gamma_pos_of_pos hB).le) (Real.Gamma_pos_of_pos hr).le)
      (mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Real.Gamma_pos_of_pos (mul_pos hlam hν0)).le)
        (Real.Gamma_pos_of_pos (mul_pos hlam hμ0)).le)
  have hRHS_nonneg : 0 ≤ (π : ℝ) ^ ((D : ℝ) / 2) * chainConvolutionCoeff (lambdaDim D) ν μ 0 0 *
      numPropagator D (ν + μ - 1 - 1 / lambdaDim D) (Fin.elim0 : Fin 0 → Fin D) x z := by
    refine mul_nonneg (mul_nonneg (rpow_nonneg pi_pos.le _) hcoeff_nonneg) ?_
    rw [numPropagator_def]; split_ifs <;> positivity
  rw [(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) hRHS_nonneg).mp hofReal,
    ← mul_assoc, ← mul_assoc, ← rpow_add pi_pos,
    show -(D : ℝ) / 2 + (D : ℝ) / 2 = 0 by ring, rpow_zero, one_mul]

/-- Scalar chain convolution identity for spin-0 differential propagators. -/
theorem integral_diffPropagator_zero_chain_convolution {D : ℕ} (hD : 3 ≤ D) {ν μ : ℝ}
    (hν0 : 0 < ν) (hμ0 : 0 < μ) (hν1 : ν < 1 + 1 / lambdaDim D)
    (hμ1 : μ < 1 + 1 / lambdaDim D) (hνμ : 1 + 1 / lambdaDim D < ν + μ)
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        (∫ y : EuclideanSpace ℝ (Fin D),
          diffPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
            diffPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) =
      chainConvolutionCoeff (lambdaDim D) ν μ 0 0 *
        diffPropagator D (ν + μ - 1 - 1 / lambdaDim D) (Fin.elim0 : Fin 0 → Fin D) x z := by
  simp_rw [diffPropagator_zero]
  exact integral_scalar_chain_convolution hD hν0 hμ0 hν1 hμ1 hνμ hxz

private def gaussKernel {D : ℕ} (t : ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (-‖v‖ ^ 2 / t)

private def gaussDeriv {D k : ℕ} (α : Fin k → Fin D) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  iteratedFDeriv ℝ k (gaussKernel t) v (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))

private def gaussBoundConst (k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) * 2 ^ k * ((Nat.factorial k : ℝ) / (1 / 4 : ℝ) ^ k * Real.exp (1 / 2))

private lemma gaussBoundConst_nonneg (k : ℕ) : 0 ≤ gaussBoundConst k := by
  unfold gaussBoundConst; positivity

private lemma contDiff_gaussKernel {D : ℕ} (t : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussKernel (D := D) t) :=
  Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const t)

private lemma norm_iteratedFDeriv_neg_norm_sq {D i : ℕ} (hi : 1 ≤ i)
    (u : EuclideanSpace ℝ (Fin D)) :
    ‖iteratedFDeriv ℝ i (fun v : EuclideanSpace ℝ (Fin D) ↦ -‖v‖ ^ 2) u‖ ≤
      (2 * (1 + ‖u‖)) ^ i := by
  let L : EuclideanSpace ℝ (Fin D) →L[ℝ] (EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) :=
    { toFun := fun w ↦ (-2 : ℝ) • innerSL ℝ w
      map_add' := fun a b ↦ by ext v; simp
      map_smul' := fun c a ↦ by ext v; simp [mul_left_comm]
      cont := Continuous.const_smul (innerSL ℝ).continuous (-2 : ℝ) }
  have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
        innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |⟪w, v⟫| ≤ 2 * (‖w‖ * ‖v‖) := by gcongr; exact abs_real_inner_le_norm w v
        _ = 2 * ‖w‖ * ‖v‖ := by ring
  have hfderiv : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin D) ↦ -‖v‖ ^ 2) = L := by
    ext v w
    change fderiv ℝ (-(fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)) v w = L v w
    rw [(hasStrictFDerivAt_norm_sq v).hasFDerivAt.neg.fderiv]; simp [L, two_smul]
  rcases i with _ | j; · omega
  rw [← norm_iteratedFDeriv_fderiv, hfderiv]
  rcases j with _ | j'
  · rw [norm_iteratedFDeriv_zero, pow_one]
    exact (L.le_opNorm u).trans (by nlinarith [norm_nonneg u, hL])
  · rcases j' with _ | j''
    · rw [norm_iteratedFDeriv_one, L.fderiv]
      have hsq : (2 : ℝ) ≤ (2 * (1 + ‖u‖)) ^ 2 := by nlinarith [norm_nonneg u]
      exact hL.trans hsq
    · rw [L.iteratedFDeriv_add_two, norm_zero]; positivity

private lemma norm_iteratedFDeriv_gaussKernel_one {D : ℕ} (k : ℕ)
    (u : EuclideanSpace ℝ (Fin D)) :
    ‖iteratedFDeriv ℝ k (gaussKernel (D := D) 1) u‖ ≤
      gaussBoundConst k * Real.exp (-(1 / 2) * ‖u‖ ^ 2) := by
  have hcomp : (gaussKernel (D := D) 1) =
      Real.exp ∘ (fun v : EuclideanSpace ℝ (Fin D) ↦ -‖v‖ ^ 2) := by ext v; simp [gaussKernel]
  rw [hcomp]
  have hle := norm_iteratedFDeriv_comp_le (E := EuclideanSpace ℝ (Fin D)) (F := ℝ) (G := ℝ)
    (n := k) (N := ⊤) Real.contDiff_exp (contDiff_norm_sq ℝ).neg le_top u
    (C := Real.exp (-‖u‖ ^ 2)) (D := 2 * (1 + ‖u‖))
    (fun i _ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
    (fun i hi _ ↦ norm_iteratedFDeriv_neg_norm_sq hi u)
  have htau : (1 + ‖u‖) ^ k * Real.exp (-(1 / 2) * ‖u‖ ^ 2) ≤
      (Nat.factorial k : ℝ) / (1 / 2 / 2) ^ k * Real.exp (1 / 2) :=
    TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (by norm_num : (0 : ℝ) < 1 / 2) k
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at htau
  have hexp : Real.exp (-‖u‖ ^ 2) =
      Real.exp (-(1 / 2) * ‖u‖ ^ 2) * Real.exp (-(1 / 2) * ‖u‖ ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖iteratedFDeriv ℝ k (Real.exp ∘ fun v : EuclideanSpace ℝ (Fin D) ↦ -‖v‖ ^ 2) u‖
      ≤ (Nat.factorial k : ℝ) * Real.exp (-‖u‖ ^ 2) * (2 * (1 + ‖u‖)) ^ k := hle
    _ = (Nat.factorial k : ℝ) * 2 ^ k * ((1 + ‖u‖) ^ k * Real.exp (-(1 / 2) * ‖u‖ ^ 2)) *
          Real.exp (-(1 / 2) * ‖u‖ ^ 2) := by rw [hexp, mul_pow]; ring
    _ ≤ gaussBoundConst k * Real.exp (-(1 / 2) * ‖u‖ ^ 2) := by unfold gaussBoundConst; gcongr

private lemma gaussKernel_eq_comp_smul {D : ℕ} {t : ℝ} (ht : 0 < t) :
    (gaussKernel (D := D) t) = fun v ↦ gaussKernel 1 ((Real.sqrt t)⁻¹ • v) := by
  ext v; simp only [gaussKernel, div_one, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)), mul_pow, inv_pow, Real.sq_sqrt ht.le]
  ring_nf

private lemma norm_iteratedFDeriv_gaussKernel_le {D : ℕ} {t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (gaussKernel (D := D) t) v‖ ≤
      gaussBoundConst k * t ^ (-(k : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * t)) := by
  rw [gaussKernel_eq_comp_smul ht, TauCeti.norm_iteratedFDeriv_comp_const_smul]
  have hnorm_pow : ‖(Real.sqrt t)⁻¹‖ ^ k = t ^ (-(k : ℝ) / 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)),
      Real.sqrt_eq_rpow, ← rpow_neg ht.le, ← rpow_natCast _ k, ← rpow_mul ht.le]; congr 1; ring
  have hexp : -(1 / 2 : ℝ) * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2 = -‖v‖ ^ 2 / (2 * t) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)),
      mul_pow, inv_pow, Real.sq_sqrt ht.le]; field_simp [ht.ne']
  have h1 := norm_iteratedFDeriv_gaussKernel_one k ((Real.sqrt t)⁻¹ • v)
  rw [hexp] at h1; rw [hnorm_pow]
  calc t ^ (-(k : ℝ) / 2) * ‖iteratedFDeriv ℝ k (gaussKernel 1) ((Real.sqrt t)⁻¹ • v)‖
      ≤ t ^ (-(k : ℝ) / 2) * (gaussBoundConst k * Real.exp (-‖v‖ ^ 2 / (2 * t))) := by gcongr
    _ = _ := by ring

private lemma abs_gaussDeriv_le {D k : ℕ} (α : Fin k → Fin D) {t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin D)) :
    |gaussDeriv α t v| ≤
      gaussBoundConst k * t ^ (-(k : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * t)) := by
  have h1 := (iteratedFDeriv ℝ k (gaussKernel t) v).le_opNorm
    (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at h1
  exact h1.trans (norm_iteratedFDeriv_gaussKernel_le ht v k)

private lemma gaussDeriv_eq_smul {D k : ℕ} (α : Fin k → Fin D) {t : ℝ} (ht : 0 < t)
    (v : EuclideanSpace ℝ (Fin D)) :
    gaussDeriv α t v = (Real.sqrt t)⁻¹ ^ k * gaussDeriv α 1 ((Real.sqrt t)⁻¹ • v) := by
  simp only [gaussDeriv, gaussKernel_eq_comp_smul ht,
    TauCeti.iteratedFDeriv_comp_const_smul_apply, smul_apply, smul_eq_mul]

private lemma continuous_gaussDeriv_one {D k : ℕ} (α : Fin k → Fin D) :
    Continuous (gaussDeriv α 1) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) ℝ
    (fun i ↦ EuclideanSpace.single (α i) (1 : ℝ))).continuous.comp
    ((contDiff_gaussKernel 1 (n := ⊤)).continuous_iteratedFDeriv (by simp))

private lemma aestronglyMeasurable_gaussDeriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D k : ℕ} (α : Fin k → Fin D) {t : Ω → ℝ} {v : Ω → EuclideanSpace ℝ (Fin D)}
    (ht_meas : Measurable t) (hv_meas : Measurable v) (ht_pos : ∀ᵐ ω ∂μ, 0 < t ω) :
    AEStronglyMeasurable (fun ω ↦ gaussDeriv α (t ω) (v ω)) μ := by
  have hinv : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ (Real.sqrt q.1)⁻¹) :=
    (Real.continuous_sqrt.measurable.comp measurable_fst).inv
  refine (((hinv.pow_const k).mul ((continuous_gaussDeriv_one α).measurable.comp
    (hinv.smul measurable_snd))).comp (ht_meas.prodMk hv_meas)).aestronglyMeasurable.congr ?_
  filter_upwards [ht_pos] with ω hω using (gaussDeriv_eq_smul α hω (v ω)).symm

private lemma integrable_exp_neg_mul_norm_sub_sq {D : ℕ} {b : ℝ} (hb : 0 < b)
    (y₀ : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-b * ‖y - y₀‖ ^ 2)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ y : EuclideanSpace ℝ (Fin D),
      ‖Real.exp (-b * ‖y - y₀‖ ^ 2)‖ₑ) =
      ∫⁻ y : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-b * ‖y - y₀‖ ^ 2)) from
    lintegral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]),
    lintegral_exp_neg_mul_norm_sub_sq hb y₀]
  exact ENNReal.ofReal_lt_top

private lemma integral_exp_neg_mul_norm_sub_sq {D : ℕ} {b : ℝ} (hb : 0 < b)
    (y₀ : EuclideanSpace ℝ (Fin D)) :
    ∫ y : EuclideanSpace ℝ (Fin D), Real.exp (-b * ‖y - y₀‖ ^ 2) = (π / b) ^ ((D : ℝ) / 2) := by
  have h1 := ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sub_sq hb y₀)
    (ae_of_all _ fun y ↦ (Real.exp_pos _).le)
  rw [lintegral_exp_neg_mul_norm_sub_sq hb y₀] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ (Real.exp_pos _).le)
    (by positivity)).mp h1

private lemma lintegral_schwinger_gaussDeriv_le {D k : ℕ} (α : Fin k → Fin D)
    {p : ℝ} (hp : 0 < p + (k : ℝ) / 2) {v : EuclideanSpace ℝ (Fin D)} (hv : v ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ‖t ^ (-(p + 1)) * gaussDeriv α t v‖ₑ ≤
      ENNReal.ofReal (gaussBoundConst k * 2 ^ (p + (k : ℝ) / 2) *
        Real.Gamma (p + (k : ℝ) / 2) * ‖v‖ ^ (-(2 * (p + (k : ℝ) / 2)))) := by
  have hR : 0 < ‖v‖ ^ 2 / 2 := div_pos (pow_pos (norm_pos_iff.mpr hv) 2) (by norm_num)
  have hle : ∫⁻ t in Ioi (0 : ℝ), ‖t ^ (-(p + 1)) * gaussDeriv α t v‖ₑ ≤
      ENNReal.ofReal (gaussBoundConst k) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ (-((p + (k : ℝ) / 2) + 1)) * Real.exp (-((‖v‖ ^ 2 / 2) / t))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with t (ht : 0 < t)
    rw [← ENNReal.ofReal_mul (gaussBoundConst_nonneg k), Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (rpow_nonneg ht.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : t ^ (-(p + 1)) * t ^ (-(k : ℝ) / 2) = t ^ (-((p + (k : ℝ) / 2) + 1)) := by
      rw [← rpow_add ht]; congr 1; ring
    calc t ^ (-(p + 1)) * |gaussDeriv α t v|
        ≤ t ^ (-(p + 1)) *
            (gaussBoundConst k * t ^ (-(k : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (2 * t))) := by
          gcongr; exact abs_gaussDeriv_le α ht v
      _ = _ := by
          rw [← hpow, show -‖v‖ ^ 2 / (2 * t) = -((‖v‖ ^ 2 / 2) / t) by ring]; ring
  refine hle.trans_eq ?_
  rw [lintegral_rpow_mul_exp_neg_div_Ioi hp hR, ← ENNReal.ofReal_mul (gaussBoundConst_nonneg k)]
  congr 1
  have h1 : (1 / (‖v‖ ^ 2 / 2)) ^ (p + (k : ℝ) / 2) =
      2 ^ (p + (k : ℝ) / 2) * ‖v‖ ^ (-(2 * (p + (k : ℝ) / 2))) := by
    rw [one_div, inv_div, div_rpow (by norm_num) (sq_nonneg _), div_eq_mul_inv,
      ← rpow_neg (sq_nonneg _), ← rpow_natCast ‖v‖ 2, ← rpow_mul (norm_nonneg _)]; congr 2; ring
  rw [h1]; ring

private lemma iteratedFDeriv_rpow_norm_eq_schwinger {D : ℕ} {p : ℝ} (hp : 0 < p)
    {u₀ : EuclideanSpace ℝ (Fin D)} (hu₀ : u₀ ≠ 0) (k : ℕ)
    (m : Fin k → EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ (-(2 * p))) u₀ m =
      (Real.Gamma p)⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (-(p + 1)) * iteratedFDeriv ℝ k (gaussKernel t) u₀ m := by
  let s : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball u₀ (‖u₀‖ / 2)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hu₀_mem : u₀ ∈ s := Metric.mem_ball_self (half_pos (norm_pos_iff.mpr hu₀))
  have hs_lb : ∀ u ∈ s, ‖u₀‖ / 2 ≤ ‖u‖ := fun u hu ↦ by
    have hlt : ‖u - u₀‖ < ‖u₀‖ / 2 := by simpa [s, Metric.mem_ball, dist_eq_norm] using hu
    linarith [norm_sub_norm_le u₀ u, norm_sub_rev u u₀]
  let F : EuclideanSpace ℝ (Fin D) → ℝ → ℝ := fun u t ↦ t ^ (-(p + 1)) * gaussKernel t u
  let P : EuclideanSpace ℝ (Fin D) → ℝ →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin D)) ℝ :=
    fun u t i ↦ t ^ (-(p + 1)) • iteratedFDeriv ℝ i (gaussKernel t) u
  let R₀ : ℝ := ‖u₀‖ ^ 2 / 8
  have hR₀ : 0 < R₀ := div_pos (pow_pos (norm_pos_iff.mpr hu₀) 2) (by norm_num)
  let bound : ℕ → ℝ → ℝ := fun i t ↦
    gaussBoundConst i * (t ^ (-((p + (i : ℝ) / 2) + 1)) * Real.exp (-(R₀ / t)))
  have hF_meas : ∀ u ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ →
      AEStronglyMeasurable (fun t ↦ P u t i) (volume.restrict (Ioi 0)) := fun u _ i _ ↦ by
    have hc_sqrt : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Ioi (0 : ℝ)) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun t (ht : 0 < t) ↦ (Real.sqrt_pos.mpr ht).ne'
    have hQ : ContinuousOn (fun t : ℝ ↦ (t ^ (-(p + 1)) * (Real.sqrt t)⁻¹ ^ i) •
        iteratedFDeriv ℝ i (gaussKernel 1) ((Real.sqrt t)⁻¹ • u)) (Ioi (0 : ℝ)) :=
      ((continuousOn_id.rpow_const fun t (ht : 0 < t) ↦ Or.inl ht.ne').mul (hc_sqrt.pow i)).smul
        (((contDiff_gaussKernel 1 (n := ⊤)).continuous_iteratedFDeriv (by simp)).comp_continuousOn
          (hc_sqrt.smul (continuousOn_const (c := u))))
    refine (hQ.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [P]
    rw [gaussKernel_eq_comp_smul ht, TauCeti.iteratedFDeriv_comp_const_smul_apply, smul_smul]
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ u ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ → ‖P u t i‖ ≤ bound i t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) u hu i _
    have hu_sq : R₀ ≤ ‖u‖ ^ 2 / 2 := by
      have hsq : (‖u₀‖ / 2) ^ 2 ≤ ‖u‖ ^ 2 := by
        nlinarith [hs_lb u hu, norm_nonneg u₀, norm_nonneg u]
      dsimp only [R₀]; linarith
    have hexp : Real.exp (-‖u‖ ^ 2 / (2 * t)) ≤ Real.exp (-(R₀ / t)) := by
      gcongr; rw [neg_div, neg_le_neg_iff, show ‖u‖ ^ 2 / (2 * t) = (‖u‖ ^ 2 / 2) / t by ring]
      exact div_le_div_of_nonneg_right hu_sq ht.le
    have hpow : t ^ (-(p + 1)) * t ^ (-(i : ℝ) / 2) = t ^ (-((p + (i : ℝ) / 2) + 1)) := by
      rw [← rpow_add ht]; congr 1; ring
    have hgb := gaussBoundConst_nonneg i
    dsimp only [P, bound]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg ht.le _)]
    calc t ^ (-(p + 1)) * ‖iteratedFDeriv ℝ i (gaussKernel t) u‖
        ≤ t ^ (-(p + 1)) *
            (gaussBoundConst i * t ^ (-(i : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * t))) := by
          gcongr; exact norm_iteratedFDeriv_gaussKernel_le ht u i
      _ ≤ t ^ (-(p + 1)) *
            (gaussBoundConst i * t ^ (-(i : ℝ) / 2) * Real.exp (-(R₀ / t))) := by gcongr
      _ = _ := by rw [← hpow]; ring
  have hbound_int : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ →
      Integrable (bound i) (volume.restrict (Ioi 0)) := fun i _ ↦
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (by positivity) hR₀).const_mul _
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      HasFTaylorSeriesUpToOn ⊤ (fun u ↦ F u t) (fun u ↦ P u t) s := by
    refine ae_of_all _ fun t ↦ ?_
    have hpeq : ftaylorSeries ℝ (fun u ↦ F u t) = fun u ↦ P u t := by
      ext u i m'
      exact congrArg (· m') (iteratedFDeriv_const_smul_apply (a := t ^ (-(p + 1)))
        (f := gaussKernel t) (contDiff_gaussKernel t).contDiffAt (x := u))
    have hft := (contDiff_const.mul (contDiff_gaussKernel t) : ContDiff ℝ ⊤ (fun u ↦ F u t))
      |>.ftaylorSeries.hasFTaylorSeriesUpToOn s
    rwa [hpeq] at hft
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open hF_meas h_bound
    hbound_int h_diff
  have hPk_int : Integrable (fun t ↦ P u₀ t k) (volume.restrict (Ioi 0)) :=
    (hbound_int k le_top).mono' (hF_meas u₀ hu₀_mem k le_top)
      (h_bound.mono fun _ ht ↦ ht u₀ hu₀_mem k le_top)
  have heq_f : (fun u : EuclideanSpace ℝ (Fin D) ↦ ∫ t in Ioi (0 : ℝ), F u t) =ᶠ[𝓝 u₀]
      fun u ↦ Real.Gamma p * ‖u‖ ^ (-(2 * p)) := by
    filter_upwards [hs_open.mem_nhds hu₀_mem] with u hu
    have hu_pos : 0 < ‖u‖ ^ 2 :=
      pow_pos (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hu₀)) (hs_lb u hu)) 2
    dsimp only [F, gaussKernel]; simp_rw [neg_div]
    rw [TauCeti.integral_rpow_mul_exp_neg_div_Ioi hp hu_pos, one_div, inv_rpow (sq_nonneg _),
      ← rpow_neg (sq_nonneg _), ← rpow_natCast ‖u‖ 2, ← rpow_mul (norm_nonneg _), mul_comm]
    congr 2; ring
  have hL : iteratedFDeriv ℝ k (fun u ↦ ∫ t in Ioi (0 : ℝ), F u t) u₀ =
      ∫ t in Ioi (0 : ℝ), P u₀ t k := by
    rw [← iteratedFDerivWithin_of_isOpen k hs_open hu₀_mem]
    exact (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn le_top hs_open.uniqueDiffOn
      hu₀_mem).symm
  have hsm_rpow : ContDiffAt ℝ k (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ (-(2 * p))) u₀ :=
    ((contDiffAt_id.norm ℝ hu₀).rpow_const_of_ne (norm_ne_zero_iff.mpr hu₀)).of_le le_top
  have hL' : iteratedFDeriv ℝ k (fun u ↦ ∫ t in Ioi (0 : ℝ), F u t) u₀ =
      Real.Gamma p • iteratedFDeriv ℝ k (fun u ↦ ‖u‖ ^ (-(2 * p))) u₀ := by
    rw [(heq_f.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDeriv_const_smul_apply hsm_rpow]; rfl
  have heval := congrArg (· m) (hL'.symm.trans hL)
  rw [ContinuousMultilinearMap.integral_apply hPk_int m, smul_apply, smul_eq_mul] at heval
  exact (eq_inv_mul_iff_mul_eq₀ (Real.Gamma_pos_of_pos hp).ne').mpr heval

private lemma diffPropagator_eq_schwinger {D : ℕ} (hD : 2 < D) {ν : ℝ} {k : ℕ}
    (α : Fin k → Fin D) (hν : (k : ℝ) / (2 * lambdaDim D) < ν)
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    diffPropagator D ν α x y =
      (Real.Gamma (lambdaDim D * ν - (k : ℝ) / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          t ^ (-(lambdaDim D * ν - (k : ℝ) / 2 + 1)) * gaussDeriv α t (y - x) := by
  have hlam : 0 < lambdaDim D := lambdaDim_pos hD
  set p : ℝ := lambdaDim D * ν - (k : ℝ) / 2
  have hp : 0 < p := by
    have h1 := mul_lt_mul_of_pos_left hν (by positivity : 0 < 2 * lambdaDim D)
    rw [show 2 * lambdaDim D * ((k : ℝ) / (2 * lambdaDim D)) = (k : ℝ) by
      field_simp [hlam.ne']] at h1
    dsimp only [p]; linarith
  rw [diffPropagator_of_ne D ν α hxy, show -(2 * lambdaDim D * ν - (k : ℝ)) = -(2 * p) by
    dsimp only [p]; ring, iteratedFDeriv_comp_sub (𝕜 := ℝ)
      (f := fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ (-(2 * p))) k x y]
  exact iteratedFDeriv_rpow_norm_eq_schwinger hp (sub_ne_zero.mpr hxy.symm) k _

private lemma iteratedFDeriv_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ} (h : n = m) (f : E → F) (x : E)
    (v : Fin m → E) : iteratedFDeriv ℝ m f x v = iteratedFDeriv ℝ n f x (v ∘ Fin.cast h) := by
  subst h; rfl

private lemma iteratedFDeriv_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℕ) {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (w₀ : E) (u : Fin a → E) (v : Fin b → E) :
    iteratedFDeriv ℝ a (fun w ↦ iteratedFDeriv ℝ b f w v) w₀ u =
      iteratedFDeriv ℝ (a + b) f w₀ (Fin.append u v) := by
  induction a generalizing w₀ with
  | zero =>
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_cast (Nat.zero_add b)]
    congr 1; ext i; change v ⟨i.1, by omega⟩ = Fin.append u v i
    have hi : i = Fin.natAdd 0 ⟨i.1, by omega⟩ := by ext; simp
    have h0 : Fin.append u v i = v ⟨i.1, by omega⟩ := by conv_lhs => rw [hi, Fin.append_right]
    exact h0.symm
  | succ a ih =>
    let g : E → ℝ := fun w ↦ iteratedFDeriv ℝ b f w v
    have hg : ContDiff ℝ ⊤ g :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b ↦ E) ℝ v).contDiff.comp
        (hf.iteratedFDeriv_right (m := ⊤) (i := b) le_top)
    have hda : DifferentiableAt ℝ (iteratedFDeriv ℝ a g) w₀ :=
      ((hg.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp)).differentiable
        (by simp)) w₀
    have hdab : DifferentiableAt ℝ (iteratedFDeriv ℝ (a + b) f) w₀ :=
      ((hf.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (by simp)).differentiable
        (by simp)) w₀
    let ev1 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin a ↦ E) ℝ (Fin.tail u)
    let ev2 := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) ↦ E) ℝ
      (Fin.append (Fin.tail u) v)
    have hev1 : fderiv ℝ (iteratedFDeriv ℝ a g) w₀ (u 0) (Fin.tail u) =
        fderiv ℝ (fun w ↦ iteratedFDeriv ℝ a g w (Fin.tail u)) w₀ (u 0) := by
      simpa [ev1, Function.comp_def] using
        (congrArg (· (u 0)) (ev1.hasFDerivAt.comp w₀ hda.hasFDerivAt).fderiv).symm
    have heq : (fun w ↦ iteratedFDeriv ℝ a g w (Fin.tail u)) =
        fun w ↦ iteratedFDeriv ℝ (a + b) f w (Fin.append (Fin.tail u) v) := by
      ext w; exact ih w (Fin.tail u)
    have hev2 :
        fderiv ℝ (fun w ↦ iteratedFDeriv ℝ (a + b) f w (Fin.append (Fin.tail u) v)) w₀ (u 0) =
        fderiv ℝ (iteratedFDeriv ℝ (a + b) f) w₀ (u 0) (Fin.append (Fin.tail u) v) := by
      simpa [ev2, Function.comp_def] using
        congrArg (· (u 0)) (ev2.hasFDerivAt.comp w₀ hdab.hasFDerivAt).fderiv
    have hcast : a + b + 1 = a + 1 + b := by omega
    rw [iteratedFDeriv_succ_apply_left, hev1, heq, hev2, iteratedFDeriv_cast hcast,
      iteratedFDeriv_succ_apply_left,
      show (Fin.append u v ∘ Fin.cast hcast) 0 = u 0 by
        simp [show Fin.cast hcast 0 = Fin.castAdd b 0 from rfl, Fin.append_left]]
    congr 1; ext i; cases i using Fin.addCases with
    | left k =>
      simp [Fin.tail, show Fin.cast hcast (Fin.castAdd b k).succ = Fin.castAdd b k.succ from rfl,
        Fin.append_left]
    | right k =>
      have hi : Fin.cast hcast (Fin.natAdd a k).succ = Fin.natAdd (a + 1) k := by ext; simp; omega
      simp [Fin.tail, hi, Fin.append_right]

private lemma iteratedFDeriv_integral_mul_gaussKernel {D : ℕ}
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hh_cont : Continuous h)
    {C_h : ℝ} (hC_h : ∀ y, |h y| ≤ C_h) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin D)) (m : Fin k → EuclideanSpace ℝ (Fin D)) :
    iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin D) ↦
        ∫ y : EuclideanSpace ℝ (Fin D), h y * gaussKernel r (w - y)) w₀ m =
      ∫ y : EuclideanSpace ℝ (Fin D), h y * iteratedFDeriv ℝ k (gaussKernel r) (w₀ - y) m := by
  let s : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball w₀ 1
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hw₀ : w₀ ∈ s := Metric.mem_ball_self one_pos
  let F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun w y ↦ h y * gaussKernel r (w - y)
  let P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin D)) ℝ :=
    fun w y i ↦ h y • iteratedFDeriv ℝ i (gaussKernel r) (w - y)
  let bound : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun i y ↦
    (C_h * gaussBoundConst i * r ^ (-(i : ℝ) / 2) * Real.exp (1 / (2 * r))) *
      Real.exp (-(1 / (4 * r)) * ‖y - w₀‖ ^ 2)
  have hF_meas : ∀ w ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ →
      AEStronglyMeasurable (fun y ↦ P w y i) volume := fun w _ i _ ↦
    (hh_cont.smul (((contDiff_gaussKernel r (n := ⊤)).continuous_iteratedFDeriv
      (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ y : EuclideanSpace ℝ (Fin D),
      ∀ w ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ → ‖P w y i‖ ≤ bound i y := by
    refine ae_of_all _ fun y w hw i _ ↦ ?_
    have hlt : ‖w - w₀‖ < 1 := by simpa [s, Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖y - w₀‖ ≤ ‖w - y‖ + 1 := by
      have h1 := norm_add_le (y - w) (w - w₀)
      rw [sub_add_sub_cancel, norm_sub_rev y w] at h1; linarith
    have hsq : ‖y - w₀‖ ^ 2 ≤ 2 * ‖w - y‖ ^ 2 + 2 := by
      have h2 : (‖w - y‖ + 1) ^ 2 ≤ 2 * ‖w - y‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖w - y‖ - 1)]
      nlinarith [norm_nonneg (y - w₀)]
    have hexp : Real.exp (-‖w - y‖ ^ 2 / (2 * r)) ≤
        Real.exp (1 / (2 * r)) * Real.exp (-(1 / (4 * r)) * ‖y - w₀‖ ^ 2) := by
      rw [← Real.exp_add]; gcongr
      have hdiv : (-2 * ‖w - y‖ ^ 2) / (4 * r) ≤ (2 - ‖y - w₀‖ ^ 2) / (4 * r) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show -‖w - y‖ ^ 2 / (2 * r) = (-2 * ‖w - y‖ ^ 2) / (4 * r) by ring,
        show 1 / (2 * r) + -(1 / (4 * r)) * ‖y - w₀‖ ^ 2 = (2 - ‖y - w₀‖ ^ 2) / (4 * r) by ring]
    have hCh : 0 ≤ C_h := (abs_nonneg (h 0)).trans (hC_h 0)
    have hgb := gaussBoundConst_nonneg i
    dsimp only [P, bound]; rw [norm_smul, Real.norm_eq_abs]
    calc |h y| * ‖iteratedFDeriv ℝ i (gaussKernel r) (w - y)‖
        ≤ C_h * (gaussBoundConst i * r ^ (-(i : ℝ) / 2) * Real.exp (-‖w - y‖ ^ 2 / (2 * r))) :=
          mul_le_mul (hC_h y) (norm_iteratedFDeriv_gaussKernel_le hr (w - y) i)
            (norm_nonneg _) hCh
      _ ≤ C_h * (gaussBoundConst i * r ^ (-(i : ℝ) / 2) *
            (Real.exp (1 / (2 * r)) * Real.exp (-(1 / (4 * r)) * ‖y - w₀‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have hbound_int : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ ⊤ → Integrable (bound i) volume := fun i _ ↦
    (integrable_exp_neg_mul_norm_sub_sq (by positivity : 0 < 1 / (4 * r)) w₀).const_mul _
  have h_diff : ∀ᵐ y : EuclideanSpace ℝ (Fin D),
      HasFTaylorSeriesUpToOn ⊤ (fun w ↦ F w y) (fun w ↦ P w y) s := by
    refine ae_of_all _ fun y ↦ ?_
    have hpeq : ftaylorSeries ℝ (fun w ↦ F w y) = fun w ↦ P w y := by
      ext w i m'
      have h1 := congrArg (· m') (iteratedFDeriv_const_smul_apply (a := h y)
        (f := fun w' : EuclideanSpace ℝ (Fin D) ↦ gaussKernel r (w' - y))
        ((contDiff_gaussKernel r).comp (contDiff_id.sub contDiff_const)).contDiffAt (x := w))
      rwa [iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := gaussKernel (D := D) r) i y w] at h1
    have hsm : ContDiff ℝ ⊤ (fun w ↦ F w y) :=
      contDiff_const.mul ((contDiff_gaussKernel r).comp (contDiff_id.sub contDiff_const))
    have hft := hsm.ftaylorSeries.hasFTaylorSeriesUpToOn s
    rwa [hpeq] at hft
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open hF_meas h_bound
    hbound_int h_diff
  have hPk_int : Integrable (fun y ↦ P w₀ y k) volume :=
    (hbound_int k le_top).mono' (hF_meas w₀ hw₀ k le_top)
      (h_bound.mono fun _ hy ↦ hy w₀ hw₀ k le_top)
  have hL : iteratedFDeriv ℝ k (fun w ↦ ∫ y : EuclideanSpace ℝ (Fin D), F w y) w₀ =
      ∫ y : EuclideanSpace ℝ (Fin D), P w₀ y k := by
    rw [← iteratedFDerivWithin_of_isOpen k hs_open hw₀]
    exact (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn le_top hs_open.uniqueDiffOn hw₀).symm
  have heval := congrArg (· m) hL
  rwa [ContinuousMultilinearMap.integral_apply hPk_int m] at heval

private lemma integral_gaussKernel_mul_gaussKernel {D : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x z : EuclideanSpace ℝ (Fin D)) :
    ∫ y : EuclideanSpace ℝ (Fin D), gaussKernel t (y - x) * gaussKernel s (z - y) =
      (π * t * s / (t + s)) ^ ((D : ℝ) / 2) * gaussKernel (t + s) (z - x) := by
  set b : ℝ := (t + s) / (t * s)
  have hb : 0 < b := div_pos (add_pos ht hs) (mul_pos ht hs)
  set y₀ : EuclideanSpace ℝ (Fin D) := (s / (t + s)) • x + (t / (t + s)) • z
  have hfn : (fun y : EuclideanSpace ℝ (Fin D) ↦ gaussKernel t (y - x) * gaussKernel s (z - y)) =
      fun y ↦ gaussKernel (t + s) (z - x) * Real.exp (-b * ‖y - y₀‖ ^ 2) := by
    ext y; dsimp only [gaussKernel]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hcs := inner_complete_square ht hs x y z
    rw [norm_sub_rev z y]; dsimp only [b, y₀]; linear_combination -hcs
  rw [hfn, integral_const_mul, integral_exp_neg_mul_norm_sub_sq hb y₀, mul_comm]
  congr 2; dsimp only [b]; field_simp [ht.ne', hs.ne', (add_pos ht hs).ne']

private lemma integral_gaussDeriv_mul_gaussDeriv {D a b : ℕ}
    (α : Fin a → Fin D) (β : Fin b → Fin D)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x z : EuclideanSpace ℝ (Fin D)) :
    ∫ y : EuclideanSpace ℝ (Fin D), gaussDeriv α t (y - x) * gaussDeriv β s (z - y) =
      (π * t * s / (t + s)) ^ ((D : ℝ) / 2) *
        gaussDeriv (Fin.append α β) (t + s) (z - x) := by
  set C : ℝ := (π * t * s / (t + s)) ^ ((D : ℝ) / 2)
  set u : Fin a → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
  set v : Fin b → EuclideanSpace ℝ (Fin D) := fun j ↦ EuclideanSpace.single (β j) (1 : ℝ)
  have hstep1 : ∀ x' z' : EuclideanSpace ℝ (Fin D),
      ∫ y : EuclideanSpace ℝ (Fin D), gaussKernel t (y - x') * gaussDeriv β s (z' - y) =
        C * gaussDeriv β (t + s) (z' - x') := fun x' z' ↦ by
    have hh_cont : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ gaussKernel t (y - x')) :=
      (contDiff_gaussKernel t (n := ⊤)).continuous.comp (continuous_id.sub continuous_const)
    have hh_bd : ∀ y : EuclideanSpace ℝ (Fin D), |gaussKernel t (y - x')| ≤ 1 := fun y ↦ by
      dsimp only [gaussKernel]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le
    have hLHS := iteratedFDeriv_integral_mul_gaussKernel hh_cont hh_bd hs b z' v
    rw [show (fun w : EuclideanSpace ℝ (Fin D) ↦
        ∫ y : EuclideanSpace ℝ (Fin D), gaussKernel t (y - x') * gaussKernel s (w - y)) =
        fun w ↦ C * gaussKernel (t + s) (w - x') from
      funext fun w ↦ integral_gaussKernel_mul_gaussKernel ht hs x' w] at hLHS
    have hRHS_smul : iteratedFDeriv ℝ b (fun w ↦ C * gaussKernel (t + s) (w - x')) z' =
        C • iteratedFDeriv ℝ b (fun w ↦ gaussKernel (t + s) (w - x')) z' :=
      iteratedFDeriv_const_smul_apply (a := C)
        (f := fun w : EuclideanSpace ℝ (Fin D) ↦ gaussKernel (t + s) (w - x'))
        ((contDiff_gaussKernel (t + s)).comp (contDiff_id.sub contDiff_const)).contDiffAt
    rw [hRHS_smul, smul_apply, smul_eq_mul,
      iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := gaussKernel (D := D) (t + s)) b x' z'] at hLHS
    exact hLHS.symm
  have hh2_cont : Continuous (fun y : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β s (z - y)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b ↦ EuclideanSpace ℝ (Fin D)) ℝ
      v).continuous.comp (((contDiff_gaussKernel s (n := ⊤)).continuous_iteratedFDeriv
        (by simp)).comp (continuous_const.sub continuous_id))
  have hh2_bd : ∀ y : EuclideanSpace ℝ (Fin D),
      |gaussDeriv β s (z - y)| ≤ gaussBoundConst b * s ^ (-(b : ℝ) / 2) := fun y ↦ by
    refine (abs_gaussDeriv_le β hs (z - y)).trans ?_
    have hexp : Real.exp (-‖z - y‖ ^ 2 / (2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (gaussBoundConst_nonneg b) (rpow_nonneg hs.le _))
  have hLHS2 := iteratedFDeriv_integral_mul_gaussKernel hh2_cont hh2_bd ht a x u
  rw [show (fun w : EuclideanSpace ℝ (Fin D) ↦
      ∫ y : EuclideanSpace ℝ (Fin D), gaussDeriv β s (z - y) * gaussKernel t (w - y)) =
      fun w ↦ C * gaussDeriv β (t + s) (z - w) from funext fun w ↦ by
    rw [show (fun y : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β s (z - y) * gaussKernel t (w - y)) =
        fun y ↦ gaussKernel t (y - w) * gaussDeriv β s (z - y) from
      funext fun y ↦ by simp only [gaussKernel, norm_sub_rev w y, mul_comm], hstep1 w z]] at hLHS2
  have heven : (fun w : EuclideanSpace ℝ (Fin D) ↦ gaussKernel (D := D) t (-w)) = gaussKernel t :=
    funext fun w ↦ by simp [gaussKernel, norm_neg]
  have hflip_ker : ∀ y : EuclideanSpace ℝ (Fin D),
      iteratedFDeriv ℝ a (gaussKernel t) (x - y) u = (-1 : ℝ) ^ a * gaussDeriv α t (y - x) :=
    fun y ↦ by
      have h1 := congrArg (· u)
        (TauCeti.iteratedFDeriv_comp_const_smul_apply (gaussKernel (D := D) t) (-1 : ℝ) (y - x) a)
      simp only [neg_one_smul, heven, neg_sub, smul_apply, smul_eq_mul] at h1
      have h2 := congrArg ((-1 : ℝ) ^ a * ·) h1
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h2; exact h2.symm
  have hRHS2_sm : iteratedFDeriv ℝ a (fun w ↦ C * gaussDeriv β (t + s) (z - w)) x u =
      C * (-1 : ℝ) ^ a * gaussDeriv (Fin.append α β) (t + s) (z - x) := by
    have hcont_gd : ContDiff ℝ (a : ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β (t + s) w) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b ↦ EuclideanSpace ℝ (Fin D)) ℝ
        v).contDiff.comp ((contDiff_gaussKernel (t + s)).iteratedFDeriv_right le_top)
    have h1 : iteratedFDeriv ℝ a (fun w ↦ C * gaussDeriv β (t + s) (z - w)) x =
        C • iteratedFDeriv ℝ a (fun w ↦ gaussDeriv β (t + s) (z - w)) x :=
      iteratedFDeriv_const_smul_apply (a := C)
        (f := fun w : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β (t + s) (z - w))
        (hcont_gd.comp ((contDiff_const (c := z)).sub contDiff_id)).contDiffAt
    have h2 : (fun w : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β (t + s) (z - w)) =
        fun w ↦ (fun q ↦ gaussDeriv β (t + s) ((-1 : ℝ) • q)) (w - z) :=
      funext fun w ↦ by simp [neg_sub]
    rw [h1, smul_apply, smul_eq_mul, h2, iteratedFDeriv_comp_sub (𝕜 := ℝ)
        (f := fun q : EuclideanSpace ℝ (Fin D) ↦ gaussDeriv β (t + s) ((-1 : ℝ) • q)) a z x,
      TauCeti.iteratedFDeriv_comp_const_smul_apply _ (-1 : ℝ) (x - z) a,
      neg_one_smul, neg_sub, smul_apply, smul_eq_mul]
    have happ := iteratedFDeriv_append a b (contDiff_gaussKernel (t + s)) (z - x) u v
    have hfin : (fun i : Fin (a + b) ↦ EuclideanSpace.single (Fin.append α β i) (1 : ℝ)) =
        Fin.append u v := by
      ext i j; cases i using Fin.addCases <;> simp [u, v, Fin.append_left, Fin.append_right]
    change C * ((-1 : ℝ) ^ a *
      (iteratedFDeriv ℝ a (fun w ↦ iteratedFDeriv ℝ b (gaussKernel (t + s)) w v) (z - x)) u) = _
    rw [happ, ← hfin]; dsimp only [gaussDeriv]; ring
  have hLHS2' : ∫ y : EuclideanSpace ℝ (Fin D),
      gaussDeriv β s (z - y) * iteratedFDeriv ℝ a (gaussKernel t) (x - y) u =
      (-1 : ℝ) ^ a * ∫ y : EuclideanSpace ℝ (Fin D),
        gaussDeriv α t (y - x) * gaussDeriv β s (z - y) := by
    simp_rw [hflip_ker]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hRHS2_sm, hLHS2'] at hLHS2
  exact mul_left_cancel₀ (pow_ne_zero a (by norm_num : (-1 : ℝ) ≠ 0))
    (by linear_combination -hLHS2)

private lemma integral_Ioi_Ioi_beta_gaussDeriv {D a b : ℕ}
    (α : Fin a → Fin D) (β : Fin b → Fin D)
    {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hr_eq : A + B - 1 - (D : ℝ) / 2 = -(r + 1))
    {v : EuclideanSpace ℝ (Fin D)} (hv : v ≠ 0) :
    ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) *
          gaussDeriv (Fin.append α β) (t + s) v =
      (Real.Gamma A * Real.Gamma B / Real.Gamma (A + B)) *
        ∫ u in Ioi (0 : ℝ), u ^ (-(r + 1)) * gaussDeriv (Fin.append α β) u v := by
  let γ := Fin.append α β; let k : ℕ := a + b
  let R : ℝ := ‖v‖ ^ 2 / 2
  have hR : 0 < R := div_pos (pow_pos (norm_pos_iff.mpr hv) 2) (by norm_num)
  let c' : ℝ := -((D : ℝ) / 2 + (k : ℝ) / 2)
  let F : ℝ → ℝ → ℝ := fun t s ↦
    t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) * gaussDeriv γ (t + s) v
  let K : ℝ → ℝ → ℝ := fun t u ↦
    if t < u then t ^ (A - 1) * (u - t) ^ (B - 1) * u ^ (-((D : ℝ) / 2)) * gaussDeriv γ u v
    else 0
  have hF_fin : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ‖F t s‖ₑ) < ⊤ := by
    have h1 : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ‖F t s‖ₑ) ≤
        ENNReal.ofReal (gaussBoundConst k) *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
            (t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ c' * Real.exp (-(R / (t + s)))) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s (hs : 0 < s) ↦ ?_)
      have hts : 0 < t + s := add_pos ht hs
      rw [← ENNReal.ofReal_mul (gaussBoundConst_nonneg k), Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [F]; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hpow : (t + s) ^ (-((D : ℝ) / 2)) * (t + s) ^ (-(k : ℝ) / 2) = (t + s) ^ c' := by
        rw [← rpow_add hts]; congr 1; dsimp only [c']; ring
      have hexp : -‖v‖ ^ 2 / (2 * (t + s)) = -(R / (t + s)) := by
        dsimp only [R]; field_simp [hts.ne']
      calc t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) * |gaussDeriv γ (t + s) v|
          ≤ t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) *
              (gaussBoundConst k * (t + s) ^ (-(k : ℝ) / 2) *
                Real.exp (-‖v‖ ^ 2 / (2 * (t + s)))) := by
            gcongr; exact abs_gaussDeriv_le γ hts v
        _ = _ := by rw [← hpow, hexp]; ring
    rw [lintegral_Ioi_Ioi_beta_rpow hA hB (by positivity : 0 < r + (k : ℝ) / 2) hR
      (by dsimp only [c']; linarith)] at h1
    exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioi 0)).prod volume) := by
    let g : ℝ → ℝ := fun u ↦ (Real.sqrt u)⁻¹ ^ k * gaussDeriv γ 1 ((Real.sqrt u)⁻¹ • v)
    have hg : Measurable g := ((Real.continuous_sqrt.measurable.inv).pow_const k).mul
      ((continuous_gaussDeriv_one γ).measurable.comp
        ((Real.continuous_sqrt.measurable.inv).smul measurable_const))
    let K' : ℝ × ℝ → ℝ := fun p ↦
      if p.1 < p.2 then p.1 ^ (A - 1) * (p.2 - p.1) ^ (B - 1) * p.2 ^ (-((D : ℝ) / 2)) * g p.2
      else 0
    have hK'_meas : Measurable K' :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((((measurable_fst.pow_const _).mul ((measurable_snd.sub measurable_fst).pow_const _)).mul
          (measurable_snd.pow_const _)).mul (hg.comp measurable_snd)) measurable_const
    refine hK'_meas.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with ⟨t, u⟩ (ht : 0 < t)
    dsimp only [Function.uncurry, K, K']
    split_ifs with htu
    · rw [gaussDeriv_eq_smul γ (lt_trans ht htu) v]
    · rfl
  have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioi 0)).prod volume) := by
    refine ⟨hK_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_meas.eNorm]
    have heq : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u : ℝ, ‖K t u‖ₑ) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ‖F t s‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hs_eq : (fun u : ℝ ↦ ‖K t u‖ₑ) =
          fun u ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ ‖F t s‖ₑ) (u - t) := by
        ext u; simp only [K, F, indicator, mem_Ioi, sub_pos]
        split_ifs with htu <;> [rw [add_sub_cancel]; simp]
      rw [hs_eq, ← lintegral_add_left_eq_self
        (fun u ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ ‖F t s‖ₑ) (u - t)) t]
      simp_rw [add_sub_cancel_left]; exact lintegral_indicator measurableSet_Ioi _
    dsimp only [Function.uncurry]; rwa [heq]
  have hshift_F : ∀ t : ℝ, (∫ s in Ioi (0 : ℝ), F t s) = ∫ u : ℝ, K t u := fun t ↦ by
    let g : ℝ → ℝ := fun u ↦ (Ioi (0 : ℝ)).indicator (F t) (u - t)
    rw [show (∫ s in Ioi (0 : ℝ), F t s) = ∫ s : ℝ, g (t + s) by
      rw [← integral_indicator measurableSet_Ioi]; simp [g], integral_add_left_eq_self g t]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [g, K, F, indicator, mem_Ioi, sub_pos]; split_ifs <;> [rw [add_sub_cancel]; rfl]
  change (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F t s) = _; simp_rw [hshift_F]
  have hu_eq : (∫ u : ℝ, (Ioi (0 : ℝ)).indicator (fun u' ↦ (Real.Gamma A * Real.Gamma B /
      Real.Gamma (A + B)) * (u' ^ (-(r + 1)) * gaussDeriv γ u' v)) u) =
      ∫ u : ℝ, ∫ t in Ioi (0 : ℝ), K t u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.mpr hu)]
      have hK_split : (∫ t in Ioi (0 : ℝ), K t u) = (u ^ (-((D : ℝ) / 2)) * gaussDeriv γ u v) *
            ∫ t in Ioo (0 : ℝ) u, t ^ (A - 1) * (u - t) ^ (B - 1) := by
        rw [show (∫ t in Ioi (0 : ℝ), K t u) = ∫ t in Ioo (0 : ℝ) u,
            (t ^ (A - 1) * (u - t) ^ (B - 1)) * (u ^ (-((D : ℝ) / 2)) * gaussDeriv γ u v) by
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          simp only [K, indicator, mem_Ioi, mem_Ioo]
          by_cases ht0 : 0 < t <;> by_cases htu : t < u <;> simp [ht0, htu, mul_assoc],
          integral_mul_const]; ring
      have hnn : ∀ t ∈ Ioo (0 : ℝ) u, 0 ≤ t ^ (A - 1) * (u - t) ^ (B - 1) := fun t ht ↦
        mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_pos.mpr ht.2).le _)
      have hIoo_int : IntegrableOn (fun t : ℝ ↦ t ^ (A - 1) * (u - t) ^ (B - 1)) (Ioo 0 u) :=
        ⟨(by fun_prop : Measurable fun t : ℝ ↦
            t ^ (A - 1) * (u - t) ^ (B - 1)).aestronglyMeasurable, by
          rw [HasFiniteIntegral, show (∫⁻ t in Ioo (0 : ℝ) u,
                ‖t ^ (A - 1) * (u - t) ^ (B - 1)‖ₑ) =
              ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (A - 1) * (u - t) ^ (B - 1)) from
            setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn t ht)],
            lintegral_Ioo_rpow_mul_sub hA hB hu]
          exact ENNReal.ofReal_lt_top⟩
      have hofR := ofReal_integral_eq_lintegral_ofReal hIoo_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hnn)
      rw [lintegral_Ioo_rpow_mul_sub hA hB hu] at hofR
      have hbeta := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioo hnn)
        (by positivity)).mp hofR
      dsimp only; rw [hK_split, hbeta]
      rw [← show u ^ (-((D : ℝ) / 2)) * u ^ (A + B - 1) = u ^ (-(r + 1)) by
        rw [← rpow_add hu]; congr 1; linarith]; ring
    · rw [indicator_of_notMem (by simpa using hu)]
      exact (setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ by
        simp [K, (by linarith : ¬ (t < u))]).symm
  rw [integral_integral_swap hK_int, ← hu_eq, integral_indicator measurableSet_Ioi,
    integral_const_mul]

/-- General-spin differential propagator chain convolution identity in $D \ge 3$ dimensions
(`\label{convolution}`, `gft2.tex:336--343`):
$\pi^{-D/2} \int_{\mathbb{R}^D} Q_{\nu; \alpha}(x, y) Q_{\mu; \beta}(y, z) \, \mathrm{d}y =
G^{(a, b)}(\nu, \mu) Q_{\nu + \mu - 1 - 1/\lambda; \alpha \Vert \beta}(x, z)$
for $\frac{a}{2\lambda} < \nu < 1 + \frac{1}{\lambda}$,
$\frac{b}{2\lambda} < \mu < 1 + \frac{1}{\lambda}$,
$1 + \frac{1}{\lambda} < \nu + \mu - \frac{a + b}{2\lambda}$, and $x \neq z$. -/
theorem integral_diffPropagator_chain_convolution {D : ℕ} (hD : 3 ≤ D) {ν μ : ℝ}
    {a b : ℕ} (α : Fin a → Fin D) (β : Fin b → Fin D)
    (hν0 : (a : ℝ) / (2 * lambdaDim D) < ν)
    (hμ0 : (b : ℝ) / (2 * lambdaDim D) < μ)
    (hν1 : ν < 1 + 1 / lambdaDim D)
    (hμ1 : μ < 1 + 1 / lambdaDim D)
    (hνμ : 1 + 1 / lambdaDim D < ν + μ - ((a + b : ℕ) : ℝ) / (2 * lambdaDim D))
    {x z : EuclideanSpace ℝ (Fin D)} (hxz : x ≠ z) :
    (π : ℝ) ^ (-(D : ℝ) / 2) *
        (∫ y : EuclideanSpace ℝ (Fin D),
          diffPropagator D ν α x y * diffPropagator D μ β y z) =
      chainConvolutionCoeff (lambdaDim D) ν μ a b *
        diffPropagator D (ν + μ - 1 - 1 / lambdaDim D) (Fin.append α β) x z := by
  have hDpos : 0 < D := by omega
  have hD2 : 2 < D := by omega
  have hlam : 0 < lambdaDim D := lambdaDim_pos hD2
  have hDhalf : (D : ℝ) / 2 = lambdaDim D + 1 := by rw [← two_mul_lambdaDim_add_two D]; ring
  set lam : ℝ := lambdaDim D
  set p : ℝ := lam * ν - (a : ℝ) / 2; set q : ℝ := lam * μ - (b : ℝ) / 2
  set ν' : ℝ := ν + μ - 1 - 1 / lam; set r : ℝ := lam * ν' - ((a + b : ℕ) : ℝ) / 2
  set A : ℝ := 1 + (a : ℝ) / 2 + lam * (1 - ν); set B : ℝ := 1 + (b : ℝ) / 2 + lam * (1 - μ)
  have hlam_add : lam * (1 + 1 / lam) = lam + 1 := by field_simp [hlam.ne']
  have hp : 0 < p := by
    dsimp only [p]; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * lam)).mp hν0]
  have hq : 0 < q := by
    dsimp only [q]; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * lam)).mp hμ0]
  have hν'0 : ((a + b : ℕ) : ℝ) / (2 * lam) < ν' := by dsimp only [ν']; linarith
  have hr : 0 < r := by
    dsimp only [r]; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * lam)).mp hν'0]
  have hA : 0 < A := by
    have := mul_lt_mul_of_pos_left hν1 hlam; have : (0 : ℝ) ≤ (a : ℝ) / 2 := by positivity
    dsimp only [A]; linarith
  have hB : 0 < B := by
    have := mul_lt_mul_of_pos_left hμ1 hlam; have : (0 : ℝ) ≤ (b : ℝ) / 2 := by positivity
    dsimp only [B]; linarith
  have hν0' : 0 < ν := lt_of_le_of_lt (by positivity) hν0
  have hμ0' : 0 < μ := lt_of_le_of_lt (by positivity) hμ0
  have hνμ' : 1 + 1 / lam < ν + μ := by
    have : 0 ≤ ((a + b : ℕ) : ℝ) / (2 * lam) := by positivity
    linarith
  have hr_eq : A + B - 1 - (D : ℝ) / 2 = -(r + 1) := by
    rw [hDhalf]; dsimp only [A, B, r, ν']; field_simp [hlam.ne']; push_cast; ring
  let μts : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  let Ψ : EuclideanSpace ℝ (Fin D) × (ℝ × ℝ) → ℝ := fun ⟨y, t, s⟩ ↦
    (t ^ (-(p + 1)) * gaussDeriv α t (y - x)) * (s ^ (-(q + 1)) * gaussDeriv β s (z - y))
  have hΨ_meas : AEStronglyMeasurable Ψ (volume.prod μts) := by
    have hae : ∀ᵐ q : EuclideanSpace ℝ (Fin D) × (ℝ × ℝ) ∂(volume.prod μts),
        0 < q.2.1 ∧ 0 < q.2.2 :=
      (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))).and
        (Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)))
    exact (((measurable_fst.comp measurable_snd).pow_const _).aestronglyMeasurable.mul
      (aestronglyMeasurable_gaussDeriv α (measurable_fst.comp measurable_snd)
        (measurable_fst.sub measurable_const) (hae.mono fun _ h ↦ h.1))).mul
      (((measurable_snd.comp measurable_snd).pow_const _).aestronglyMeasurable.mul
        (aestronglyMeasurable_gaussDeriv β (measurable_snd.comp measurable_snd)
          (measurable_const.sub measurable_fst) (hae.mono fun _ h ↦ h.2)))
  have hΨ_int : Integrable Ψ (volume.prod μts) := by
    refine ⟨hΨ_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hΨ_meas.eNorm]
    let Ca : ℝ := gaussBoundConst a * 2 ^ (lam * ν) * Real.Gamma (lam * ν)
    let Cb : ℝ := gaussBoundConst b * 2 ^ (lam * μ) * Real.Gamma (lam * μ)
    have hCa : 0 ≤ Ca := mul_nonneg (mul_nonneg (gaussBoundConst_nonneg a) (by positivity))
      (Real.Gamma_pos_of_pos (mul_pos hlam hν0')).le
    have hCb : 0 ≤ Cb := mul_nonneg (mul_nonneg (gaussBoundConst_nonneg b) (by positivity))
      (Real.Gamma_pos_of_pos (mul_pos hlam hμ0')).le
    have hm_prod : Measurable (fun y : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
          numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z)) :=
      (measurable_scalar_chain_prod ν μ x z).ennreal_ofReal
    have hbound : (∫⁻ y : EuclideanSpace ℝ (Fin D), ∫⁻ ts : ℝ × ℝ, ‖Ψ (y, ts)‖ₑ ∂μts) ≤
        ENNReal.ofReal (Ca * Cb) * ∫⁻ y : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal (numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y *
            numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z) := by
      rw [← lintegral_const_mul _ hm_prod]; refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_euclideanSpace hDpos x, ae_ne_euclideanSpace hDpos z] with y hyx hyz
      have hm1 : AEMeasurable (fun t : ℝ ↦ ‖t ^ (-(p + 1)) * gaussDeriv α t (y - x)‖ₑ)
          (volume.restrict (Ioi 0)) := ((measurable_id.pow_const _).aestronglyMeasurable.mul
        (aestronglyMeasurable_gaussDeriv α measurable_id measurable_const
          (ae_restrict_mem measurableSet_Ioi))).eNorm
      have hm2 : AEMeasurable (fun s : ℝ ↦ ‖s ^ (-(q + 1)) * gaussDeriv β s (z - y)‖ₑ)
          (volume.restrict (Ioi 0)) := ((measurable_id.pow_const _).aestronglyMeasurable.mul
        (aestronglyMeasurable_gaussDeriv β measurable_id measurable_const
          (ae_restrict_mem measurableSet_Ioi))).eNorm
      have hsplit : (∫⁻ ts : ℝ × ℝ, ‖Ψ (y, ts)‖ₑ ∂μts) =
          (∫⁻ t in Ioi (0 : ℝ), ‖t ^ (-(p + 1)) * gaussDeriv α t (y - x)‖ₑ) *
          (∫⁻ s in Ioi (0 : ℝ), ‖s ^ (-(q + 1)) * gaussDeriv β s (z - y)‖ₑ) := by
        simpa [Ψ, eNorm_mul] using lintegral_prod_mul hm1 hm2
      have hp_eq : p + (a : ℝ) / 2 = lam * ν := by dsimp only [p]; ring
      have hq_eq : q + (b : ℝ) / 2 = lam * μ := by dsimp only [q]; ring
      have ha_le := lintegral_schwinger_gaussDeriv_le α
        (hp_eq ▸ mul_pos hlam hν0') (sub_ne_zero.mpr hyx)
      have hb_le := lintegral_schwinger_gaussDeriv_le β
        (hq_eq ▸ mul_pos hlam hμ0') (sub_ne_zero.mpr hyz.symm)
      rw [hp_eq] at ha_le; rw [hq_eq] at hb_le
      have hnx : ‖y - x‖ ^ (-(2 * (lam * ν))) =
          numPropagator D ν (Fin.elim0 : Fin 0 → Fin D) x y := by
        rw [numPropagator_of_ne D ν Fin.elim0 hyx.symm, Fin.prod_univ_zero, one_mul]
        simp [lam, mul_assoc]
      have hnz : ‖z - y‖ ^ (-(2 * (lam * μ))) =
          numPropagator D μ (Fin.elim0 : Fin 0 → Fin D) y z := by
        rw [numPropagator_of_ne D μ Fin.elim0 hyz, Fin.prod_univ_zero, one_mul]
        simp [lam, mul_assoc]
      rw [hsplit]; refine (mul_le_mul' ha_le hb_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hCa hCb)]
      congr 1; rw [← hnx, ← hnz]; dsimp only [Ca, Cb]; ring
    refine lt_of_le_of_lt hbound ?_
    rw [lintegral_scalar_chain_convolution hD hν0' hμ0' hν1 hμ1 hνμ' hxz,
      ← ENNReal.ofReal_mul (mul_nonneg hCa hCb)]
    exact ENNReal.ofReal_lt_top
  have hint_eq : (∫ y : EuclideanSpace ℝ (Fin D),
        diffPropagator D ν α x y * diffPropagator D μ β y z) =
      (Real.Gamma p)⁻¹ * (Real.Gamma q)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin D),
        ∫ ts : ℝ × ℝ, Ψ (y, ts) ∂μts := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_ne_euclideanSpace hDpos x, ae_ne_euclideanSpace hDpos z] with y hyx hyz
    rw [diffPropagator_eq_schwinger hD2 α hν0 hyx.symm,
      diffPropagator_eq_schwinger hD2 β hμ0 hyz, mul_mul_mul_comm,
      ← integral_prod_mul (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0))
        (fun t ↦ t ^ (-(p + 1)) * gaussDeriv α t (y - x))
        (fun s ↦ s ^ (-(q + 1)) * gaussDeriv β s (z - y))]
  rw [hint_eq, integral_integral_swap (f := fun y ts ↦ Ψ (y, ts)) hΨ_int,
    integral_prod _ hΨ_int.integral_prod_right]
  have hts_eq : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin D),
        Ψ (y, (t, s))) =
      (π : ℝ) ^ ((D : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        t ^ (A - 1) * s ^ (B - 1) * (t + s) ^ (-((D : ℝ) / 2)) *
          gaussDeriv (Fin.append α β) (t + s) (z - x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [show (fun y : EuclideanSpace ℝ (Fin D) ↦ Ψ (y, (t, s))) =
        fun y ↦ (t ^ (-(p + 1)) * s ^ (-(q + 1))) *
          (gaussDeriv α t (y - x) * gaussDeriv β s (z - y)) from funext fun y ↦ by
        dsimp only [Ψ]; ring,
      integral_const_mul, integral_gaussDeriv_mul_gaussDeriv α β ht hs x z]
    have hts : 0 < t + s := add_pos ht hs
    have hpi : (π * t * s / (t + s)) ^ ((D : ℝ) / 2) = π ^ ((D : ℝ) / 2) *
        t ^ ((D : ℝ) / 2) * s ^ ((D : ℝ) / 2) * (t + s) ^ (-((D : ℝ) / 2)) := by
      rw [div_rpow (by positivity) hts.le, mul_rpow (by positivity) hs.le,
        mul_rpow pi_pos.le ht.le, div_eq_mul_inv, ← rpow_neg hts.le]
    have hAt : t ^ (-(p + 1)) * t ^ ((D : ℝ) / 2) = t ^ (A - 1) := by
      rw [← rpow_add ht]; congr 1; rw [hDhalf]; dsimp only [A, p]; ring
    have hBs : s ^ (-(q + 1)) * s ^ ((D : ℝ) / 2) = s ^ (B - 1) := by
      rw [← rpow_add hs]; congr 1; rw [hDhalf]; dsimp only [B, q]; ring
    rw [hpi, show t ^ (-(p + 1)) * s ^ (-(q + 1)) * (π ^ ((D : ℝ) / 2) *
          t ^ ((D : ℝ) / 2) * s ^ ((D : ℝ) / 2) * (t + s) ^ (-((D : ℝ) / 2)) *
          gaussDeriv (Fin.append α β) (t + s) (z - x)) =
        π ^ ((D : ℝ) / 2) * ((t ^ (-(p + 1)) * t ^ ((D : ℝ) / 2)) *
          (s ^ (-(q + 1)) * s ^ ((D : ℝ) / 2)) * (t + s) ^ (-((D : ℝ) / 2)) *
          gaussDeriv (Fin.append α β) (t + s) (z - x)) by ring, hAt, hBs]
  rw [hts_eq, integral_Ioi_Ioi_beta_gaussDeriv α β hA hB hr hr_eq (sub_ne_zero.mpr hxz.symm)]
  have hGu : ∫ u in Ioi (0 : ℝ), u ^ (-(r + 1)) * gaussDeriv (Fin.append α β) u (z - x) =
      Real.Gamma r * diffPropagator D ν' (Fin.append α β) x z := by
    rw [diffPropagator_eq_schwinger hD2 (Fin.append α β) hν'0 hxz, ← mul_assoc,
      mul_inv_cancel₀ (Real.Gamma_pos_of_pos hr).ne', one_mul]
  have hcoeff : chainConvolutionCoeff lam ν μ a b =
      Real.Gamma A * Real.Gamma B * Real.Gamma r /
        (Real.Gamma (A + B) * Real.Gamma p * Real.Gamma q) := by
    rw [chainConvolutionCoeff_def,
      show lam * (ν + μ - 1) - 1 - ((a + b : ℕ) : ℝ) / 2 = r by
        dsimp only [r, ν']; field_simp [hlam.ne'],
      show 2 + ((a + b : ℕ) : ℝ) / 2 + lam * (2 - ν - μ) = A + B by
        dsimp only [A, B]; push_cast; ring]
  rw [hGu, hcoeff]
  have hGp := (Real.Gamma_pos_of_pos hp).ne'
  have hGq := (Real.Gamma_pos_of_pos hq).ne'
  have hGAB := (Real.Gamma_pos_of_pos (add_pos hA hB)).ne'
  rw [show (π : ℝ) ^ (-(D : ℝ) / 2) * ((Real.Gamma p)⁻¹ * (Real.Gamma q)⁻¹ *
        ((π : ℝ) ^ ((D : ℝ) / 2) * (Real.Gamma A * Real.Gamma B / Real.Gamma (A + B) *
          (Real.Gamma r * diffPropagator D ν' (Fin.append α β) x z)))) =
      ((π : ℝ) ^ (-(D : ℝ) / 2) * (π : ℝ) ^ ((D : ℝ) / 2)) *
        ((Real.Gamma A * Real.Gamma B * Real.Gamma r /
          (Real.Gamma (A + B) * Real.Gamma p * Real.Gamma q)) *
          diffPropagator D ν' (Fin.append α β) x z) by field_simp,
    ← rpow_add pi_pos, show -(D : ℝ) / 2 + (D : ℝ) / 2 = 0 by ring, rpow_zero, one_mul]

end Papers.arxiv_2504_05850
