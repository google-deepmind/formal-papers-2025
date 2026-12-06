module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Basic Definitions, Fourier Representation, Moments, and Reference Densities

Foundational objects and shared analytic lemmas for the kinetic autocatalysis models of
P. O. Mchedlov-Petrosyan and L. N. Davydov (`arXiv:2501.01795v1`).

## Main declarations

* `Papers.arxiv_2501_01795.fourierRep`: Normalized complex Fourier/Laplace transform
  `F(ω) = (2π)⁻¹ ∫ exp(-iωz) g(z) dz`.
* `Papers.arxiv_2501_01795.meanProductivity`,
  `Papers.arxiv_2501_01795.secondMoment`, `Papers.arxiv_2501_01795.dispersion`:
  First moment, second moment, and dispersion of a productivity density.
* `Papers.arxiv_2501_01795.tiltedMoment`, `Papers.arxiv_2501_01795.tiltedVariance`:
  Exponential-tilted ratios `∫ z^n exp(s z) f₀(z) dz / ∫ exp(s z) f₀(z) dz` and variance,
  bridged to Mathlib's `MeasureTheory.Measure.tilted` and `ProbabilityTheory.cgf`.
* `Papers.arxiv_2501_01795.gaussianDensity`, `Papers.arxiv_2501_01795.cauchyDensity`,
  `Papers.arxiv_2501_01795.heaviside`, `Papers.arxiv_2501_01795.rectangularDensity`:
  Gaussian, Cauchy-Lorentz, and rectangular initial/kernel densities bridged to Mathlib's
  `ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.cauchyPDFReal`.

## Source correspondence

* Equations `(2.1)`, `(2.2)`, `(2.3)`, `(2.13)`, `(2.16)`, `(2.21)`, `(2.22)`, `(3.25)`, `(5.10)`,
  `(5.13)`, `(5.23)`, `(5.28)` in `main.tex` (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ProbabilityTheory

section ExponentialMoments

private theorem withDensity_ofReal_eq {g : ℝ → ℝ} (hg : Integrable g) :
    ∃ g' : ℝ → ℝ, Measurable g' ∧ g =ᵐ[volume] g' ∧
      volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (g z)) =
        volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (g' z)) := by
  refine ⟨hg.aestronglyMeasurable.mk g,
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hg.aestronglyMeasurable.ae_eq_mk, ?_⟩
  exact withDensity_congr_ae
    (hg.aestronglyMeasurable.ae_eq_mk.mono fun z hz ↦ congrArg ENNReal.ofReal hz)

private theorem two_pi_complex_ne_zero : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem complex_integral_ofReal (f : ℝ → ℝ) :
    ∫ z : ℝ, (f z : ℂ) = ((∫ z : ℝ, f z : ℝ) : ℂ) :=
  integral_ofReal

/-- A function with finite exponential moments `∫ exp(a * z) * g z` for all `a : ℝ` has
integrable `|z| ^ n * exp(a * z) * |g z|` for every `n : ℕ` and `a : ℝ`. -/
theorem integrable_abs_pow_mul_exp_mul_abs (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z))
    (n : ℕ) (a : ℝ) :
    Integrable (fun z : ℝ ↦ |z| ^ n * Real.exp (a * z) * |g z|) := by
  have hbound : Integrable (fun z : ℝ ↦
      ((n.factorial : ℝ) * (Real.exp ((a + 1) * z) * |g z| +
        Real.exp ((a - 1) * z) * |g z|))) := by
    have hp := (hg (a + 1)).norm
    have hm := (hg (a - 1)).norm
    have hp' : Integrable (fun z : ℝ ↦ Real.exp ((a + 1) * z) * |g z|) := by
      refine hp.congr (Eventually.of_forall fun z ↦ ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos ((a + 1) * z))]
    have hm' : Integrable (fun z : ℝ ↦ Real.exp ((a - 1) * z) * |g z|) := by
      refine hm.congr (Eventually.of_forall fun z ↦ ?_)
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos ((a - 1) * z))]
    exact (hp'.add hm').const_mul _
  refine hbound.mono' ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (0 * z) * g z) volume :=
      (hg 0).aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable g volume := by
      simpa using hmeas
    have h_pre : AEStronglyMeasurable (fun z : ℝ ↦ |z| ^ n * Real.exp (a * z)) volume :=
      ((continuous_abs.pow n).mul (continuous_const.mul continuous_id).rexp).aestronglyMeasurable
    exact h_pre.mul (continuous_abs.comp_aestronglyMeasurable hg_meas)
  · filter_upwards with z
    have hpow : |z| ^ n ≤ (n.factorial : ℝ) * Real.exp |z| := by
      have h1 : |z| ^ n / (n.factorial : ℝ) ≤ Real.exp |z| :=
        Real.pow_div_factorial_le_exp |z| (abs_nonneg z) n
      have hfac : (0 : ℝ) < n.factorial := by positivity
      calc |z| ^ n = (n.factorial : ℝ) * (|z| ^ n / (n.factorial : ℝ)) := by field_simp
        _ ≤ (n.factorial : ℝ) * Real.exp |z| := mul_le_mul_of_nonneg_left h1 hfac.le
    have hexp : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz]
        linarith [Real.exp_pos (-z)]
      · rw [abs_of_nonpos hz]
        linarith [Real.exp_pos z]
    have hnn : 0 ≤ |z| ^ n * Real.exp (a * z) * |g z| := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc |z| ^ n * Real.exp (a * z) * |g z|
        ≤ ((n.factorial : ℝ) * (Real.exp z + Real.exp (-z))) * Real.exp (a * z) * |g z| := by
          have hmul : |z| ^ n ≤ (n.factorial : ℝ) * (Real.exp z + Real.exp (-z)) :=
            hpow.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
          gcongr
      _ = (n.factorial : ℝ) * ((Real.exp z * Real.exp (a * z)) * |g z| +
            (Real.exp (-z) * Real.exp (a * z)) * |g z|) := by ring
      _ = (n.factorial : ℝ) * (Real.exp ((a + 1) * z) * |g z| +
            Real.exp ((a - 1) * z) * |g z|) := by
          have h1 : Real.exp z * Real.exp (a * z) = Real.exp ((a + 1) * z) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (-z) * Real.exp (a * z) = Real.exp ((a - 1) * z) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1, h2]

/-- A function with all real exponential moments satisfies integrability of
`z ^ n * exp(a * z) * g z` for all `n : ℕ` and `a : ℝ`. -/
theorem integrable_pow_mul_exp_mul (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z))
    (n : ℕ) (a : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ n * Real.exp (a * z) * g z) := by
  have h_abs := integrable_abs_pow_mul_exp_mul_abs g hg n a
  have hg_meas : AEStronglyMeasurable g volume := by
    simpa using (hg 0).aestronglyMeasurable
  refine h_abs.mono' ?_ ?_
  · exact (((continuous_pow n).mul (continuous_const.mul continuous_id).rexp).aestronglyMeasurable
      ).mul hg_meas
  · filter_upwards with z
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos (a * z))]
    exact le_rfl

/-- Complex exponential version of `integrable_pow_mul_exp_mul`. -/
theorem integrable_pow_mul_cexp_mul (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z))
    (n : ℕ) (y : ℂ) :
    Integrable (fun z : ℝ ↦ (z : ℂ) ^ n * Complex.exp (-I * y * z) * (g z : ℂ)) := by
  have h_abs := integrable_abs_pow_mul_exp_mul_abs g hg n y.im
  have hg_meas : AEStronglyMeasurable g volume := by
    simpa using (hg 0).aestronglyMeasurable
  refine h_abs.mono' ?_ ?_
  · refine (((Complex.continuous_ofReal.pow n).mul ?_).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas)
    fun_prop
  · filter_upwards with z
    have hre : (-I * y * (z : ℂ)).re = y.im * z := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_exp, hre]
    simp [Real.norm_eq_abs, mul_assoc]

private theorem integrable_of_exp_moments (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) :
    Integrable g := by
  simpa using hg 0

end ExponentialMoments

section FourierRepresentation

/-- Normalized complex Fourier/Laplace representation `(2π)⁻¹ ∫ exp(-iωz) g(z) dz`
used in equations `(2.1)`, `(2.2)`, `(3.19)`, `(4.16)` of `arXiv:2501.01795v1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierRep (g : ℝ → ℝ) (ω : ℂ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ z : ℝ, Complex.exp (-I * ω * z) * (g z : ℂ)

/-- Unfolding lemma for `fourierRep`. -/
theorem fourierRep_def (g : ℝ → ℝ) (ω : ℂ) :
    fourierRep g ω = (2 * π : ℂ)⁻¹ * ∫ z : ℝ, Complex.exp (-I * ω * z) * (g z : ℂ) := rfl

/-- Evaluation of `fourierRep` at `0`. -/
@[simp]
theorem fourierRep_zero (g : ℝ → ℝ) :
    fourierRep g 0 = (2 * π : ℂ)⁻¹ * ((∫ z : ℝ, g z : ℝ) : ℂ) := by
  rw [fourierRep_def]
  simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [complex_integral_ofReal]

/-- On real arguments, `fourierRep g ω` agrees with Mathlib's Fourier transform `𝓕`
up to the `2π` frequency scaling and prefactor. -/
theorem fourierRep_ofReal_eq_fourierIntegral (g : ℝ → ℝ) (ω : ℝ) :
    fourierRep g (ω : ℂ) =
      (2 * π : ℂ)⁻¹ * 𝓕 (fun z : ℝ ↦ (g z : ℂ)) (ω / (2 * π)) := by
  rw [fourierRep_def, Real.fourier_real_eq_integral_exp_smul]
  congr 2
  ext z
  simp only [smul_eq_mul]
  congr 1
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Link between `fourierRep` of a nonnegative density and Mathlib's
`ProbabilityTheory.complexMGF` of the corresponding measure `volume.withDensity`. -/
theorem two_pi_mul_fourierRep_eq_complexMGF {g : ℝ → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hg_int : Integrable g) (ω : ℂ) :
    (2 * π : ℂ) * fourierRep g ω =
      ProbabilityTheory.complexMGF id
        (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (g z))) (-I * ω) := by
  rw [fourierRep_def, ← mul_assoc, mul_inv_cancel₀ two_pi_complex_ne_zero, one_mul]
  obtain ⟨g', hg'_meas, h_ae, hwd⟩ := withDensity_ofReal_eq hg_int
  rw [ProbabilityTheory.complexMGF, hwd]
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (g' z) < ⊤ :=
    ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have h_int_wd := integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hg'_meas) hlt (fun x : ℝ ↦ Complex.exp ((-I * ω) * ↑(id x)))
  rw [show (∫ x : ℝ, Complex.exp ((-I * ω) * ↑(id x)) ∂volume.withDensity fun z ↦
      ENNReal.ofReal (g' z)) =
      ∫ x : ℝ, (ENNReal.ofReal (g' x)).toReal • Complex.exp ((-I * ω) * ↑(id x)) from h_int_wd]
  refine integral_congr_ae (h_ae.mono fun z hz ↦ ?_)
  have hnn : 0 ≤ g' z := hz ▸ hg_nn z
  simp only [id_eq, ENNReal.toReal_ofReal hnn, Complex.real_smul]
  rw [← hz]
  ring

/-- Higher-order complex derivatives of `fourierRep g` under exponential-moment assumptions. -/
theorem hasDerivAt_fourierRep_pow (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z))
    (n : ℕ) (y : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ n * Complex.exp (-I * w * z) * (g z : ℂ))
      ((2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ (n + 1) * Complex.exp (-I * y * z) * (g z : ℂ)) y := by
  refine HasDerivAt.const_mul (2 * π : ℂ)⁻¹ ?_
  let F : ℂ → ℝ → ℂ := fun w z ↦ (-I * (z : ℂ)) ^ n * Complex.exp (-I * w * z) * (g z : ℂ)
  let F' : ℂ → ℝ → ℂ :=
    fun w z ↦ (-I * (z : ℂ)) ^ (n + 1) * Complex.exp (-I * w * z) * (g z : ℂ)
  let B : ℝ → ℝ := fun z ↦
    |z| ^ (n + 1) * (Real.exp ((y.im + 1) * z) * |g z| + Real.exp ((y.im - 1) * z) * |g z|)
  have hB : Integrable B := by
    have h1 := integrable_abs_pow_mul_exp_mul_abs g hg (n + 1) (y.im + 1)
    have h2 := integrable_abs_pow_mul_exp_mul_abs g hg (n + 1) (y.im - 1)
    exact (h1.add h2).congr (Eventually.of_forall fun z ↦ by dsimp [B]; ring)
  have hg_meas : AEStronglyMeasurable g volume := by
    simpa using (hg 0).aestronglyMeasurable
  have hF_meas : ∀ᶠ w in 𝓝 y, AEStronglyMeasurable (F w) volume := by
    refine Eventually.of_forall fun w ↦ ?_
    exact (((((Complex.continuous_ofReal.const_mul (-I)).pow n).mul
      (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas))
  have hF_int : Integrable (F y) volume := by
    have h0 := integrable_pow_mul_cexp_mul g hg n y
    have h0' := h0.const_mul ((-I) ^ n)
    refine h0'.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [F, mul_pow]
    ring
  have hF'_meas : AEStronglyMeasurable (F' y) volume := by
    exact (((((Complex.continuous_ofReal.const_mul (-I)).pow (n + 1)).mul
      (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas))
  have h_bound : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball y 1, ‖F' w z‖ ≤ B z := by
    refine ae_of_all _ fun z w hw ↦ ?_
    have hw_im : |w.im - y.im| ≤ 1 := by
      have hdist : ‖w - y‖ < 1 := mem_ball_iff_norm.mp hw
      have him : |w.im - y.im| ≤ ‖w - y‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - y)
      exact him.trans hdist.le
    have hre : (-I * w * (z : ℂ)).re = w.im * z := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have hexp_le : Real.exp (w.im * z) ≤ Real.exp ((y.im + 1) * z) + Real.exp ((y.im - 1) * z) := by
      have h_range : y.im - 1 ≤ w.im ∧ w.im ≤ y.im + 1 :=
        ⟨by linarith [(abs_sub_le_iff.mp hw_im).2], by linarith [(abs_sub_le_iff.mp hw_im).1]⟩
      rcases le_total 0 z with hz | hz
      · have : w.im * z ≤ (y.im + 1) * z := mul_le_mul_of_nonneg_right h_range.2 hz
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos ((y.im - 1) * z)]
      · have : w.im * z ≤ (y.im - 1) * z := mul_le_mul_of_nonpos_right h_range.1 hz
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos ((y.im + 1) * z)]
    have hnorm : ‖F' w z‖ = |z| ^ (n + 1) * Real.exp (w.im * z) * |g z| := by
      dsimp [F']
      rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_exp, hre]
      simp [Real.norm_eq_abs]
    rw [hnorm]
    dsimp [B]
    have : |z| ^ (n + 1) * Real.exp (w.im * z) * |g z| ≤
        |z| ^ (n + 1) * (Real.exp ((y.im + 1) * z) + Real.exp ((y.im - 1) * z)) * |g z| := by
      gcongr
    linarith [this]
  have h_diff : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball y 1,
      HasDerivAt (fun w' ↦ F w' z) (F' w z) w := by
    refine ae_of_all _ fun z w _ ↦ ?_
    dsimp [F, F']
    have h1 : HasDerivAt (fun w' : ℂ ↦ -I * w' * (z : ℂ)) (-I * (z : ℂ)) w := by
      have hid := ((hasDerivAt_id w).const_mul (-I)).mul_const (z : ℂ)
      convert hid using 1
      · rfl
      · simp
    convert ((h1.cexp).const_mul ((-I * (z : ℂ)) ^ n)).mul_const (g z : ℂ) using 1
    rw [pow_succ']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y one_pos)
    hF_meas hF_int hF'_meas h_bound hB h_diff).2

/-- First derivative of `fourierRep g` at any complex `y : ℂ`. -/
theorem hasDerivAt_fourierRep (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (y : ℂ) :
    HasDerivAt (fourierRep g)
      ((2 * π : ℂ)⁻¹ * ∫ z : ℝ, (-I * (z : ℂ)) * Complex.exp (-I * y * z) * (g z : ℂ)) y := by
  have hfun : fourierRep g = fun w ↦ (2 * π : ℂ)⁻¹ *
      ∫ z : ℝ, (-I * (z : ℂ)) ^ 0 * Complex.exp (-I * w * z) * (g z : ℂ) := by
    ext w
    simp [fourierRep_def]
  rw [hfun]
  simpa using hasDerivAt_fourierRep_pow g hg 0 y

/-- Second derivative of `fourierRep g` at any complex `y : ℂ`. -/
theorem hasDerivAt_deriv_fourierRep (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (y : ℂ) :
    HasDerivAt (deriv (fourierRep g))
      ((2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ 2 * Complex.exp (-I * y * z) * (g z : ℂ)) y := by
  have h_eq : deriv (fourierRep g) =
      fun w : ℂ ↦ (2 * π : ℂ)⁻¹ *
        ∫ z : ℝ, (-I * (z : ℂ)) ^ 1 * Complex.exp (-I * w * z) * (g z : ℂ) := by
    ext w
    simpa using (hasDerivAt_fourierRep g hg w).deriv
  rw [h_eq]
  simpa using hasDerivAt_fourierRep_pow g hg 1 y

/-- Equation `(2.3)` / `(2.13)`: `∫ z g(z) dz = 2πi ∂_ω F(0)`. -/
theorem two_pi_I_mul_deriv_fourierRep_zero (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) :
    (2 * π * I : ℂ) * deriv (fourierRep g) 0 = ((∫ z : ℝ, z * g z : ℝ) : ℂ) := by
  rw [(hasDerivAt_fourierRep g hg 0).deriv]
  have h_int : ∫ z : ℝ, (-I * (z : ℂ)) * Complex.exp (-I * 0 * z) * (g z : ℂ) =
      (-I) * ∫ z : ℝ, ((z * g z : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr with z
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul]
    ring
  rw [h_int, complex_integral_ofReal]
  calc (2 * π * I : ℂ) * ((2 * π : ℂ)⁻¹ * ((-I) * ((∫ z : ℝ, z * g z : ℝ) : ℂ)))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) * (I * (-I)) * ((∫ z : ℝ, z * g z : ℝ) : ℂ) := by ring
    _ = 1 * 1 * ((∫ z : ℝ, z * g z : ℝ) : ℂ) := by
        rw [mul_inv_cancel₀ two_pi_complex_ne_zero]
        simp [mul_neg, Complex.I_mul_I]
    _ = ((∫ z : ℝ, z * g z : ℝ) : ℂ) := by ring

/-- Equation `(2.16)`: `∫ z^2 g(z) dz = -2π ∂_ω^2 F(0)`. -/
theorem neg_two_pi_mul_second_deriv_fourierRep_zero (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fourierRep g) 0 =
      ((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_fourierRep g hg 0).deriv]
  have h_int : ∫ z : ℝ, (-I * (z : ℂ)) ^ 2 * Complex.exp (-I * 0 * z) * (g z : ℂ) =
      (-1 : ℂ) * ∫ z : ℝ, ((z ^ 2 * g z : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr with z
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul,
      Complex.ofReal_pow]
    rw [mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [h_int, complex_integral_ofReal]
  calc -(2 * π : ℂ) * ((2 * π : ℂ)⁻¹ * ((-1 : ℂ) * ((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ)))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) * ((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ) := by ring
    _ = ((∫ z : ℝ, z ^ 2 * g z : ℝ) : ℂ) := by
        rw [mul_inv_cancel₀ two_pi_complex_ne_zero, one_mul]

/-- Fourier transform derivative on the imaginary axis `y = i * s` equals exponential-tilted
moment integral. -/
theorem I_mul_deriv_fourierRep_I_mul (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (s : ℝ) :
    (2 * π * I : ℂ) * deriv (fourierRep g) (I * s) =
      ((∫ z : ℝ, z * Real.exp (s * z) * g z : ℝ) : ℂ) := by
  rw [(hasDerivAt_fourierRep g hg (I * s)).deriv]
  have h_int : ∫ z : ℝ, (-I * (z : ℂ)) * Complex.exp (-I * (I * s) * z) * (g z : ℂ) =
      (-I) * ∫ z : ℝ, ((z * Real.exp (s * z) * g z : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr with z
    have hexp : Complex.exp (-I * (I * (s : ℂ)) * (z : ℂ)) = (Real.exp (s * z) : ℂ) := by
      have : -I * (I * (s : ℂ)) * (z : ℂ) = ((s * z : ℝ) : ℂ) := by
        calc -I * (I * (s : ℂ)) * (z : ℂ) = -(I * I) * ((s : ℂ) * (z : ℂ)) := by ring
          _ = -(-1) * ((s : ℂ) * (z : ℂ)) := by rw [Complex.I_mul_I]
          _ = ((s * z : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_exp]
    rw [hexp]
    push_cast
    ring
  rw [h_int, complex_integral_ofReal]
  calc (2 * π * I : ℂ) * ((2 * π : ℂ)⁻¹ * ((-I) * ((∫ z : ℝ, z * Real.exp (s * z) * g z : ℝ) : ℂ)))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) * (I * (-I)) *
          ((∫ z : ℝ, z * Real.exp (s * z) * g z : ℝ) : ℂ) := by ring
    _ = ((∫ z : ℝ, z * Real.exp (s * z) * g z : ℝ) : ℂ) := by
        rw [mul_inv_cancel₀ two_pi_complex_ne_zero]
        simp [mul_neg, Complex.I_mul_I]

/-- Value of `fourierRep` on the imaginary axis `y = i * s`. -/
theorem two_pi_mul_fourierRep_I_mul (g : ℝ → ℝ) (s : ℝ) :
    (2 * π : ℂ) * fourierRep g (I * s) = ((∫ z : ℝ, Real.exp (s * z) * g z : ℝ) : ℂ) := by
  rw [fourierRep_def, ← mul_assoc, mul_inv_cancel₀ two_pi_complex_ne_zero, one_mul]
  have h_eq : (fun z : ℝ ↦ Complex.exp (-I * (I * (s : ℂ)) * (z : ℂ)) * (g z : ℂ)) =
      fun z : ℝ ↦ ((Real.exp (s * z) * g z : ℝ) : ℂ) := by
    ext z
    have hexp : Complex.exp (-I * (I * (s : ℂ)) * (z : ℂ)) = (Real.exp (s * z) : ℂ) := by
      have : -I * (I * (s : ℂ)) * (z : ℂ) = ((s * z : ℝ) : ℂ) := by
        calc -I * (I * (s : ℂ)) * (z : ℂ) = -(I * I) * ((s : ℂ) * (z : ℂ)) := by ring
          _ = ((s * z : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      rw [this, Complex.ofReal_exp]
    rw [hexp, Complex.ofReal_mul]
  rw [h_eq, complex_integral_ofReal]

/-- Second derivative of `fourierRep` on the imaginary axis `y = i * s`. -/
theorem neg_two_pi_mul_second_deriv_fourierRep_I_mul (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (s : ℝ) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fourierRep g) (I * s) =
      ((∫ z : ℝ, z ^ 2 * Real.exp (s * z) * g z : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_fourierRep g hg (I * s)).deriv]
  have h_int : ∫ z : ℝ, (-I * (z : ℂ)) ^ 2 * Complex.exp (-I * (I * s) * z) * (g z : ℂ) =
      (-1 : ℂ) * ∫ z : ℝ, ((z ^ 2 * Real.exp (s * z) * g z : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr with z
    have hexp : Complex.exp (-I * (I * (s : ℂ)) * (z : ℂ)) = (Real.exp (s * z) : ℂ) := by
      have : -I * (I * (s : ℂ)) * (z : ℂ) = ((s * z : ℝ) : ℂ) := by
        calc -I * (I * (s : ℂ)) * (z : ℂ) = -(I * I) * ((s : ℂ) * (z : ℂ)) := by ring
          _ = ((s * z : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      rw [this, Complex.ofReal_exp]
    rw [hexp]
    have hsq : (-I * (z : ℂ)) ^ 2 = -(z : ℂ) ^ 2 := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq]
    push_cast
    ring
  rw [h_int, complex_integral_ofReal]
  calc -(2 * π : ℂ) * ((2 * π : ℂ)⁻¹ *
          ((-1 : ℂ) * ((∫ z : ℝ, z ^ 2 * Real.exp (s * z) * g z : ℝ) : ℂ)))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) *
          ((∫ z : ℝ, z ^ 2 * Real.exp (s * z) * g z : ℝ) : ℂ) := by ring
    _ = ((∫ z : ℝ, z ^ 2 * Real.exp (s * z) * g z : ℝ) : ℂ) := by
        rw [mul_inv_cancel₀ two_pi_complex_ne_zero, one_mul]

end FourierRepresentation

section MomentsAndTilting

/-- Average productivity `⟨x⟩ = ∫ z f(z) dz`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanProductivity (g : ℝ → ℝ) : ℝ := ∫ z : ℝ, z * g z

/-- Second moment `⟨x²⟩ = ∫ z² f(z) dz`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def secondMoment (g : ℝ → ℝ) : ℝ := ∫ z : ℝ, z ^ 2 * g z

/-- Dispersion `⟨x²⟩ - ⟨x⟩²` of a density `g`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dispersion (g : ℝ → ℝ) : ℝ :=
  secondMoment g - (meanProductivity g) ^ 2

theorem meanProductivity_def (g : ℝ → ℝ) :
    meanProductivity g = ∫ z : ℝ, z * g z := rfl

theorem secondMoment_def (g : ℝ → ℝ) :
    secondMoment g = ∫ z : ℝ, z ^ 2 * g z := rfl

theorem dispersion_def (g : ℝ → ℝ) :
    dispersion g = secondMoment g - (meanProductivity g) ^ 2 := rfl

/-- Connection between `dispersion g` and Mathlib's `ProbabilityTheory.variance`
for a nonnegative unit-integral density `g`. -/
theorem dispersion_eq_variance {g : ℝ → ℝ} (hg_nn : ∀ z, 0 ≤ g z)
    (hg_int1 : ∫ z : ℝ, g z = 1) (hg_sq : Integrable (fun z : ℝ ↦ z ^ 2 * g z))
    (hg : Integrable g) :
    dispersion g =
      ProbabilityTheory.variance id
        (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (g z))) := by
  obtain ⟨g', hg'_meas, h_ae, hwd⟩ := withDensity_ofReal_eq hg
  rw [hwd]
  let μ := volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (g' z))
  have h_univ : μ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.congr h_ae)
      (h_ae.mono fun z hz ↦ hz ▸ hg_nn z), integral_congr_ae h_ae.symm, hg_int1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨h_univ⟩
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (g' z) < ⊤ :=
    ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have h_memLp : MemLp (id : ℝ → ℝ) 2 μ := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    dsimp [μ]
    rw [integrable_withDensity_iff hg'_meas.ennreal_ofReal hlt]
    refine hg_sq.congr (h_ae.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ g' z := hz ▸ hg_nn z
    dsimp only
    rw [ENNReal.toReal_ofReal hnn, ← hz, mul_comm]
  rw [ProbabilityTheory.variance_eq_sub h_memLp]
  have h1 : ∫ z, id z ∂μ = meanProductivity g := by
    have hi := integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hg'_meas) hlt (id : ℝ → ℝ)
    rw [show (∫ z : ℝ, id z ∂μ) =
        ∫ x : ℝ, (ENNReal.ofReal (g' x)).toReal • id x from hi, meanProductivity_def]
    refine integral_congr_ae (h_ae.symm.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ g' z := hz ▸ hg_nn z
    simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul, id_eq]
    rw [hz, mul_comm]
  have h2 : ∫ z, (id ^ 2) z ∂μ = secondMoment g := by
    have hi := integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hg'_meas) hlt (id ^ 2 : ℝ → ℝ)
    rw [show (∫ z : ℝ, (id ^ 2) z ∂μ) =
        ∫ x : ℝ, (ENNReal.ofReal (g' x)).toReal • (id ^ 2) x from hi, secondMoment_def]
    refine integral_congr_ae (h_ae.symm.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ g' z := hz ▸ hg_nn z
    simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul, Pi.pow_apply, id_eq]
    rw [hz, mul_comm]
  rw [h1, h2, dispersion_def]

/-- `n`-th exponential-tilted moment `∫ z^n exp(s z) f₀(z) dz / ∫ exp(s z) f₀(z) dz`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tiltedMoment (f₀ : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (∫ z : ℝ, z ^ n * Real.exp (s * z) * f₀ z) / (∫ z : ℝ, Real.exp (s * z) * f₀ z)

/-- Exponential-tilted variance `tiltedMoment f₀ 2 s - (tiltedMoment f₀ 1 s) ^ 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tiltedVariance (f₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  tiltedMoment f₀ 2 s - (tiltedMoment f₀ 1 s) ^ 2

theorem tiltedMoment_def (f₀ : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    tiltedMoment f₀ n s =
      (∫ z : ℝ, z ^ n * Real.exp (s * z) * f₀ z) / (∫ z : ℝ, Real.exp (s * z) * f₀ z) := rfl

theorem tiltedVariance_def (f₀ : ℝ → ℝ) (s : ℝ) :
    tiltedVariance f₀ s = tiltedMoment f₀ 2 s - (tiltedMoment f₀ 1 s) ^ 2 := rfl

/-- Positivity of the partition integral `∫ exp(s z) f₀(z) dz` for a nonnegative density
with `∫ f₀ = 1`. -/
theorem integral_exp_mul_pos {f₀ : ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ) :
    0 < ∫ z : ℝ, Real.exp (s * z) * f₀ z := by
  have h_nn : ∀ z, 0 ≤ Real.exp (s * z) * f₀ z := fun z ↦ mul_nonneg (Real.exp_pos _).le (hf_nn z)
  by_contra h_le
  have h_eq : ∫ z : ℝ, Real.exp (s * z) * f₀ z = 0 :=
    le_antisymm (not_lt.mp h_le) (integral_nonneg h_nn)
  have h_ae := (integral_eq_zero_iff_of_nonneg h_nn (hf_exp s)).mp h_eq
  have hf_ae : f₀ =ᵐ[volume] 0 := by
    filter_upwards [h_ae] with z hz
    rcases mul_eq_zero.mp hz with hex | hfz
    · exact absurd hex (Real.exp_pos _).ne'
    · exact hfz
  have : ∫ z : ℝ, f₀ z = 0 := by
    rw [integral_congr_ae hf_ae]
    simp
  linarith

/-- Nonnegativity of `tiltedVariance` via the centered square integral identity. -/
theorem tiltedVariance_eq_centered_integral {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {s : ℝ} (hZ : ∫ z : ℝ, Real.exp (s * z) * f₀ z ≠ 0) :
    tiltedVariance f₀ s =
      (∫ z : ℝ, (z - tiltedMoment f₀ 1 s) ^ 2 * Real.exp (s * z) * f₀ z) /
        (∫ z : ℝ, Real.exp (s * z) * f₀ z) := by
  set Z := ∫ z : ℝ, Real.exp (s * z) * f₀ z
  set μ := tiltedMoment f₀ 1 s
  have h0 : Integrable (fun z : ℝ ↦ Real.exp (s * z) * f₀ z) := hf_exp s
  have h1 : Integrable (fun z : ℝ ↦ z * Real.exp (s * z) * f₀ z) := by
    simpa using integrable_pow_mul_exp_mul f₀ hf_exp 1 s
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (s * z) * f₀ z) :=
    integrable_pow_mul_exp_mul f₀ hf_exp 2 s
  have h1m : Integrable (fun z : ℝ ↦ (2 * μ) * (z * Real.exp (s * z) * f₀ z)) :=
    h1.const_mul (2 * μ)
  have h0m : Integrable (fun z : ℝ ↦ μ ^ 2 * (Real.exp (s * z) * f₀ z)) :=
    h0.const_mul (μ ^ 2)
  have hsub : Integrable (fun z : ℝ ↦
      z ^ 2 * Real.exp (s * z) * f₀ z - (2 * μ) * (z * Real.exp (s * z) * f₀ z)) :=
    h2.sub h1m
  have h_exp : (fun z : ℝ ↦ (z - μ) ^ 2 * Real.exp (s * z) * f₀ z) =
      fun z : ℝ ↦ (z ^ 2 * Real.exp (s * z) * f₀ z -
        (2 * μ) * (z * Real.exp (s * z) * f₀ z)) + μ ^ 2 * (Real.exp (s * z) * f₀ z) := by
    ext z; ring
  have h_lin : ∫ z : ℝ, (z - μ) ^ 2 * Real.exp (s * z) * f₀ z =
      (∫ z : ℝ, z ^ 2 * Real.exp (s * z) * f₀ z) -
        2 * μ * (∫ z : ℝ, z * Real.exp (s * z) * f₀ z) + μ ^ 2 * Z := by
    rw [h_exp, integral_add hsub h0m, integral_sub h2 h1m, integral_const_mul, integral_const_mul]
  have hμ : ∫ z : ℝ, z * Real.exp (s * z) * f₀ z = μ * Z := by
    simp only [μ, tiltedMoment_def, pow_one]
    exact (div_mul_cancel₀ _ hZ).symm
  rw [h_lin, hμ, tiltedVariance_def, tiltedMoment_def, tiltedMoment_def]
  simp only [pow_one]
  have hμ_val : (∫ z : ℝ, z * Real.exp (s * z) * f₀ z) /
      (∫ z : ℝ, Real.exp (s * z) * f₀ z) = μ := by
    simp only [μ, tiltedMoment_def, pow_one]
  rw [hμ_val]
  set I2 := ∫ z : ℝ, z ^ 2 * Real.exp (s * z) * f₀ z
  change I2 / Z - μ ^ 2 = (I2 - 2 * μ * (μ * Z) + μ ^ 2 * Z) / Z
  field_simp [hZ]
  ring

/-- Nonnegativity of `tiltedVariance` for nonnegative unit-integral densities. -/
theorem tiltedVariance_nonneg {f₀ : ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ) :
    0 ≤ tiltedVariance f₀ s := by
  have hZ := integral_exp_mul_pos hf_nn hf_int1 hf_exp s
  rw [tiltedVariance_eq_centered_integral hf_exp hZ.ne']
  refine div_nonneg (integral_nonneg fun z ↦ ?_) hZ.le
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hf_nn z)

/-- Bridge between `tiltedMoment f₀ 1 s` and Mathlib's `MeasureTheory.Measure.tilted`
and `ProbabilityTheory.cgf`. -/
theorem tiltedMoment_one_eq_integral_tilted {f₀ : ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f₀ z)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ) :
    tiltedMoment f₀ 1 s =
      ∫ z : ℝ, z ∂((volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (f₀ z))).tilted (s * id ·)) := by
  have hf0 : Integrable f₀ := integrable_of_exp_moments f₀ hf_exp
  obtain ⟨f₀', hf₀'_meas, h_ae, hwd⟩ := withDensity_ofReal_eq hf0
  let μ₀ := volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (f₀' z))
  have h_tilt := ProbabilityTheory.integral_tilted_mul_eq_mgf
    (μ := μ₀) (X := id) (t := s) (g := id)
  change tiltedMoment f₀ 1 s =
    ∫ (ω : ℝ), id ω ∂(volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (f₀ z))).tilted
      (fun x ↦ s * id x)
  rw [hwd]
  change tiltedMoment f₀ 1 s = ∫ (ω : ℝ), id ω ∂μ₀.tilted (fun x ↦ s * id x)
  rw [h_tilt]
  have hlt : ∀ᵐ z ∂volume, ENNReal.ofReal (f₀' z) < ⊤ :=
    ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have h_eq_integrand :
      (fun z : ℝ ↦ (Real.exp (s * id z) / ProbabilityTheory.mgf id μ₀ s) • id z) =
        fun z : ℝ ↦ (Real.exp (s * z) * z) / ProbabilityTheory.mgf id μ₀ s := by
    ext z
    simp [id_eq, smul_eq_mul, mul_div_right_comm]
  rw [show (∫ ω : ℝ, (Real.exp (s * id ω) / ProbabilityTheory.mgf id μ₀ s) • id ω ∂μ₀) =
      ∫ z : ℝ, (Real.exp (s * z) * z) / ProbabilityTheory.mgf id μ₀ s ∂μ₀ from
        congrArg (integral μ₀) h_eq_integrand]
  rw [integral_div]
  have h_num : ∫ z : ℝ, Real.exp (s * z) * z ∂μ₀ =
      ∫ z : ℝ, z * Real.exp (s * z) * f₀ z := by
    have hi := integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hf₀'_meas) hlt (fun z : ℝ ↦ Real.exp (s * z) * z)
    rw [show (∫ z : ℝ, Real.exp (s * z) * z ∂μ₀) =
        ∫ x : ℝ, (ENNReal.ofReal (f₀' x)).toReal • (Real.exp (s * x) * x) from hi]
    refine integral_congr_ae (h_ae.symm.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ f₀' z := hz ▸ hf_nn z
    simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    rw [hz]
    ring
  have h_den : ProbabilityTheory.mgf id μ₀ s = ∫ z : ℝ, Real.exp (s * z) * f₀ z := by
    rw [ProbabilityTheory.mgf]
    have hi := integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hf₀'_meas) hlt (fun z : ℝ ↦ Real.exp (s * id z))
    rw [show (∫ x : ℝ, Real.exp (s * id x) ∂μ₀) =
        ∫ x : ℝ, (ENNReal.ofReal (f₀' x)).toReal • Real.exp (s * id x) from hi]
    refine integral_congr_ae (h_ae.symm.mono fun z hz ↦ ?_)
    have hnn : 0 ≤ f₀' z := hz ▸ hf_nn z
    simp only [id_eq, ENNReal.toReal_ofReal hnn, smul_eq_mul]
    rw [hz]
    ring
  rw [h_num, h_den, tiltedMoment_def]
  simp only [pow_one]

/-- Differentiation under the integral for `s ↦ ∫ z^n exp(s z) g(z) dz`. -/
theorem hasDerivAt_integral_pow_mul_exp_real (g : ℝ → ℝ)
    (hg : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ z : ℝ, z ^ n * Real.exp (t * z) * g z)
      (∫ z : ℝ, z ^ (n + 1) * Real.exp (s * z) * g z) s := by
  let F : ℝ → ℝ → ℝ := fun t z ↦ z ^ n * Real.exp (t * z) * g z
  let F' : ℝ → ℝ → ℝ := fun t z ↦ z ^ (n + 1) * Real.exp (t * z) * g z
  let B : ℝ → ℝ := fun z ↦
    |z| ^ (n + 1) * (Real.exp ((s + 1) * z) * |g z| + Real.exp ((s - 1) * z) * |g z|)
  have hB : Integrable B := by
    have h1 := integrable_abs_pow_mul_exp_mul_abs g hg (n + 1) (s + 1)
    have h2 := integrable_abs_pow_mul_exp_mul_abs g hg (n + 1) (s - 1)
    exact (h1.add h2).congr (Eventually.of_forall fun z ↦ by dsimp [B]; ring)
  have hg_meas : AEStronglyMeasurable g volume := by
    simpa using (hg 0).aestronglyMeasurable
  have hF_meas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (((continuous_pow n).mul (continuous_const.mul continuous_id).rexp).aestronglyMeasurable).mul
        hg_meas
  have hF_int : Integrable (F s) volume := integrable_pow_mul_exp_mul g hg n s
  have hF'_meas : AEStronglyMeasurable (F' s) volume :=
    (((continuous_pow (n + 1)).mul
      (continuous_const.mul continuous_id).rexp).aestronglyMeasurable).mul hg_meas
  have h_bound : ∀ᵐ z ∂volume, ∀ t ∈ Metric.ball s 1, ‖F' t z‖ ≤ B z := by
    refine ae_of_all _ fun z t ht ↦ ?_
    have ht_dist : |t - s| ≤ 1 := (Real.dist_eq t s ▸ (Metric.mem_ball.mp ht)).le
    have h_range : s - 1 ≤ t ∧ t ≤ s + 1 :=
      ⟨by linarith [(abs_sub_le_iff.mp ht_dist).2], by linarith [(abs_sub_le_iff.mp ht_dist).1]⟩
    have hexp_le : Real.exp (t * z) ≤ Real.exp ((s + 1) * z) + Real.exp ((s - 1) * z) := by
      rcases le_total 0 z with hz | hz
      · have : t * z ≤ (s + 1) * z := mul_le_mul_of_nonneg_right h_range.2 hz
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos ((s - 1) * z)]
      · have : t * z ≤ (s - 1) * z := mul_le_mul_of_nonpos_right h_range.1 hz
        linarith [Real.exp_le_exp.mpr this, Real.exp_pos ((s + 1) * z)]
    have hnorm : ‖F' t z‖ = |z| ^ (n + 1) * Real.exp (t * z) * |g z| := by
      simp [F', Real.norm_eq_abs, abs_of_pos (Real.exp_pos (t * z))]
    rw [hnorm]
    dsimp [B]
    have : |z| ^ (n + 1) * Real.exp (t * z) * |g z| ≤
        |z| ^ (n + 1) * (Real.exp ((s + 1) * z) + Real.exp ((s - 1) * z)) * |g z| := by
      gcongr
    linarith [this]
  have h_diff : ∀ᵐ z ∂volume, ∀ t ∈ Metric.ball s 1,
      HasDerivAt (fun t' ↦ F t' z) (F' t z) t := by
    refine ae_of_all _ fun z t _ ↦ ?_
    dsimp [F, F']
    have h1 : HasDerivAt (fun t' : ℝ ↦ Real.exp (t' * z)) (z * Real.exp (t * z)) t := by
      have hlin := (hasDerivAt_id t).mul_const z
      simpa [mul_comm] using hlin.exp
    convert (h1.const_mul (z ^ n)).mul_const (g z) using 1
    rw [pow_succ']
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    hF_meas hF_int hF'_meas h_bound hB h_diff).2

/-- Derivative of `tiltedMoment f₀ n s` with respect to `s`. -/
theorem hasDerivAt_tiltedMoment (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (n : ℕ) {s : ℝ} (hZ : ∫ z : ℝ, Real.exp (s * z) * f₀ z ≠ 0) :
    HasDerivAt (tiltedMoment f₀ n)
      (tiltedMoment f₀ (n + 1) s - tiltedMoment f₀ n s * tiltedMoment f₀ 1 s) s := by
  have hfun : tiltedMoment f₀ n =
      fun t ↦ (∫ z : ℝ, z ^ n * Real.exp (t * z) * f₀ z) / (∫ z : ℝ, Real.exp (t * z) * f₀ z) :=
    funext (tiltedMoment_def f₀ n)
  rw [hfun]
  have h_num := hasDerivAt_integral_pow_mul_exp_real f₀ hf_exp n s
  have h_den := hasDerivAt_integral_pow_mul_exp_real f₀ hf_exp 0 s
  have h_den' : HasDerivAt (fun t : ℝ ↦ ∫ z : ℝ, Real.exp (t * z) * f₀ z)
      (∫ z : ℝ, z * Real.exp (s * z) * f₀ z) s := by
    simpa only [pow_zero, one_mul, zero_add, pow_one] using h_den
  have h_div := h_num.div h_den' hZ
  convert h_div using 1
  simp only [tiltedMoment_def, pow_one]
  field_simp [hZ]

/-- Derivative of `tiltedMoment f₀ 1 s` with respect to `s` is `tiltedVariance f₀ s`. -/
theorem hasDerivAt_tiltedMoment_one (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {s : ℝ} (hZ : ∫ z : ℝ, Real.exp (s * z) * f₀ z ≠ 0) :
    HasDerivAt (tiltedMoment f₀ 1) (tiltedVariance f₀ s) s := by
  simpa [tiltedVariance_def, sq] using hasDerivAt_tiltedMoment f₀ hf_exp 1 hZ

/-- Derivative of `tiltedVariance f₀ s` with respect to `s` (central third moment formula,
used in equation `(2.20)`). -/
theorem hasDerivAt_tiltedVariance (f₀ : ℝ → ℝ)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {s : ℝ} (hZ : ∫ z : ℝ, Real.exp (s * z) * f₀ z ≠ 0) :
    HasDerivAt (tiltedVariance f₀)
      (tiltedMoment f₀ 3 s - 3 * tiltedMoment f₀ 2 s * tiltedMoment f₀ 1 s +
        2 * (tiltedMoment f₀ 1 s) ^ 3) s := by
  have hfun : tiltedVariance f₀ = fun t ↦ tiltedMoment f₀ 2 t - (tiltedMoment f₀ 1 t) ^ 2 :=
    funext (tiltedVariance_def f₀)
  rw [hfun]
  have h2 := hasDerivAt_tiltedMoment f₀ hf_exp 2 hZ
  have h1 := hasDerivAt_tiltedMoment f₀ hf_exp 1 hZ
  have h1sq := h1.pow 2
  convert h2.sub h1sq using 1
  norm_num
  ring

/-- Monotonicity of `s ↦ tiltedMoment f₀ 1 s` for a nonnegative unit-integral density. -/
theorem monotone_tiltedMoment_one {f₀ : ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    Monotone (tiltedMoment f₀ 1) := by
  apply monotone_of_deriv_nonneg
  · intro s
    exact (hasDerivAt_tiltedMoment_one f₀ hf_exp
      (integral_exp_mul_pos hf_nn hf_int1 hf_exp s).ne').differentiableAt
  · intro s
    rw [(hasDerivAt_tiltedMoment_one f₀ hf_exp
      (integral_exp_mul_pos hf_nn hf_int1 hf_exp s).ne').deriv]
    exact tiltedVariance_nonneg hf_nn hf_int1 hf_exp s

end MomentsAndTilting

section ReferenceDistributions

/-- Gaussian density `(α / √π) exp(-α² (x - X)²)` from `(2.21)`, `(2.22)`, `(3.25)`, `(5.10)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gaussianDensity (α X x : ℝ) : ℝ :=
  (α / √π) * Real.exp (-α ^ 2 * (x - X) ^ 2)

/-- Unfolding lemma for `gaussianDensity`. -/
theorem gaussianDensity_def (α X x : ℝ) :
    gaussianDensity α X x = (α / √π) * Real.exp (-α ^ 2 * (x - X) ^ 2) := rfl

/-- Nonnegativity of `gaussianDensity α X x` when `0 ≤ α`. -/
theorem gaussianDensity_nonneg {α : ℝ} (hα : 0 ≤ α) (X x : ℝ) :
    0 ≤ gaussianDensity α X x := by
  rw [gaussianDensity_def]
  positivity

/-- Bridge from `gaussianDensity` to Mathlib's `ProbabilityTheory.gaussianPDFReal`. -/
theorem gaussianDensity_eq_gaussianPDFReal {α : ℝ} (hα : 0 < α) (X x : ℝ) :
    gaussianDensity α X x =
      ProbabilityTheory.gaussianPDFReal X ⟨(2 * α ^ 2)⁻¹, by positivity⟩ x := by
  let v : ℝ≥0 := ⟨(2 * α ^ 2)⁻¹, by positivity⟩
  change gaussianDensity α X x = ProbabilityTheory.gaussianPDFReal X v x
  rw [gaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  have hv_coe : (v : ℝ) = (2 * α ^ 2)⁻¹ := rfl
  rw [hv_coe]
  have hsqrt : √(2 * π * (2 * α ^ 2)⁻¹) = √π / α := by
    have h1 : 2 * π * (2 * α ^ 2)⁻¹ = π / α ^ 2 := by field_simp
    rw [h1, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hα.le]
  rw [hsqrt, inv_div]
  congr 2
  field_simp

/-- Exponential-moment integrability for `gaussianDensity α X` when `0 < α`. -/
theorem integrable_exp_mul_gaussianDensity {α : ℝ} (hα : 0 < α) (X a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * z) * gaussianDensity α X z) := by
  have h_eq : (fun z : ℝ ↦ Real.exp (a * z) * gaussianDensity α X z) =
      fun z : ℝ ↦ (α / √π) * Real.exp (-α ^ 2 * z ^ 2 + (2 * α ^ 2 * X + a) * z -
        α ^ 2 * X ^ 2) := by
    ext z
    rw [gaussianDensity_def, mul_comm (Real.exp (a * z)), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h_eq]
  refine Integrable.const_mul ?_ _
  have hc : (((-α ^ 2 : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.ofReal_re]
    nlinarith [sq_pos_of_pos hα]
  have hint := integrable_cexp_quadratic' hc (((2 * α ^ 2 * X + a : ℝ) : ℂ))
    (((-α ^ 2 * X ^ 2 : ℝ) : ℂ))
  refine hint.norm.congr (Eventually.of_forall fun z ↦ ?_)
  have hre : (((-α ^ 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 + ((2 * α ^ 2 * X + a : ℝ) : ℂ) * (z : ℂ) +
      ((-α ^ 2 * X ^ 2 : ℝ) : ℂ)).re =
        -α ^ 2 * z ^ 2 + (2 * α ^ 2 * X + a) * z - α ^ 2 * X ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, ← Complex.ofReal_pow]
    ring
  dsimp only
  rw [Complex.norm_exp, hre]

/-- Normalization of `gaussianDensity α X` when `0 < α`. -/
theorem integral_gaussianDensity {α : ℝ} (hα : 0 < α) (X : ℝ) :
    ∫ x : ℝ, gaussianDensity α X x = 1 := by
  let v : ℝ≥0 := ⟨(2 * α ^ 2)⁻¹, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by change (2 * α ^ 2)⁻¹ ≠ 0; positivity)
  have h_eq : (fun x : ℝ ↦ gaussianDensity α X x) =
      fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal X v x :=
    funext (gaussianDensity_eq_gaussianPDFReal hα X)
  rw [h_eq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one X hv

/-- Real moment-generating integral of `gaussianDensity α X`. -/
theorem integral_exp_mul_gaussianDensity {α : ℝ} (hα : 0 < α) (X s : ℝ) :
    ∫ z : ℝ, Real.exp (s * z) * gaussianDensity α X z =
      Real.exp (s * X + s ^ 2 / (4 * α ^ 2)) := by
  let v : ℝ≥0 := ⟨(2 * α ^ 2)⁻¹, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by change (2 * α ^ 2)⁻¹ ≠ 0; positivity)
  have hv_coe : (v : ℝ) = (2 * α ^ 2)⁻¹ := rfl
  have h_eq : (fun z : ℝ ↦ Real.exp (s * z) * gaussianDensity α X z) =
      fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal X v z • Real.exp (s * z) := by
    ext z
    rw [gaussianDensity_eq_gaussianPDFReal hα X z, smul_eq_mul, mul_comm]
  rw [h_eq, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  have hmgf := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := X) (v := v)) s
  rw [ProbabilityTheory.mgf] at hmgf
  rw [hmgf]
  congr 1
  rw [hv_coe]
  ring

/-- Normalized complex Fourier/Laplace transform of `gaussianDensity α X`. -/
theorem fourierRep_gaussianDensity {α : ℝ} (hα : 0 < α) (X : ℝ) (ω : ℂ) :
    fourierRep (gaussianDensity α X) ω =
      (2 * π : ℂ)⁻¹ * Complex.exp (-I * ω * X - ω ^ 2 / (4 * α ^ 2)) := by
  let v : ℝ≥0 := ⟨(2 * α ^ 2)⁻¹, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by change (2 * α ^ 2)⁻¹ ≠ 0; positivity)
  have hv_coe : (v : ℝ) = (2 * α ^ 2)⁻¹ := rfl
  have h_eq : (fun z : ℝ ↦ Complex.exp (-I * ω * z) * (gaussianDensity α X z : ℂ)) =
      fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal X v z • Complex.exp (-I * ω * z) := by
    ext z
    rw [gaussianDensity_eq_gaussianPDFReal hα X z, Complex.real_smul, mul_comm]
  rw [fourierRep_def, h_eq]
  have h_law := ProbabilityTheory.complexMGF_id_gaussianReal (μ := X) (v := v) (-I * ω)
  rw [ProbabilityTheory.complexMGF, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    at h_law
  have h_law' : ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal X v z • Complex.exp (-I * ω * z) =
      Complex.exp (-I * ω * X - ω ^ 2 / (4 * α ^ 2)) := by
    have hid : (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal X v z • Complex.exp (-I * ω * z)) =
        fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal X v x • Complex.exp (-I * ω * ↑(id x)) := rfl
    rw [hid, h_law]
    congr 1
    have hsq : (-I * ω) ^ 2 = -(ω ^ 2) := by rw [mul_pow, neg_sq, Complex.I_sq]; ring
    rw [hsq, hv_coe]
    push_cast
    ring
  rw [h_law']

/-- Tilted first moment of `gaussianDensity α X` at parameter `s`: `X + s / (2 * α²)`. -/
theorem tiltedMoment_one_gaussianDensity {α : ℝ} (hα : 0 < α) (X s : ℝ) :
    tiltedMoment (gaussianDensity α X) 1 s = X + s / (2 * α ^ 2) := by
  have hg := fun a ↦ integrable_exp_mul_gaussianDensity hα X a
  have h_deriv_rhs : HasDerivAt (fun t : ℝ ↦ Real.exp (t * X + t ^ 2 / (4 * α ^ 2)))
      ((X + s / (2 * α ^ 2)) * Real.exp (s * X + s ^ 2 / (4 * α ^ 2))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * X + t ^ 2 / (4 * α ^ 2)) (X + s / (2 * α ^ 2)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ t * X) X s := by
        simpa using (hasDerivAt_id s).mul_const X
      have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (4 * α ^ 2)) (2 * s / (4 * α ^ 2)) s := by
        simpa using (hasDerivAt_pow 2 s).div_const (4 * α ^ 2)
      convert ha.add hb using 1
      ring
    convert h1.exp using 1
    ring
  have h_deriv_lhs := hasDerivAt_integral_pow_mul_exp_real (gaussianDensity α X) hg 0 s
  simp only [pow_zero, one_mul, zero_add] at h_deriv_lhs
  have h_eq : (fun t : ℝ ↦ ∫ z : ℝ, Real.exp (t * z) * gaussianDensity α X z) =
      fun t : ℝ ↦ Real.exp (t * X + t ^ 2 / (4 * α ^ 2)) :=
    funext (integral_exp_mul_gaussianDensity hα X)
  rw [h_eq] at h_deriv_lhs
  have h_num : ∫ z : ℝ, z * Real.exp (s * z) * gaussianDensity α X z =
      (X + s / (2 * α ^ 2)) * Real.exp (s * X + s ^ 2 / (4 * α ^ 2)) := by
    simpa [pow_one] using h_deriv_lhs.unique h_deriv_rhs
  simp only [tiltedMoment_def, pow_one]
  rw [h_num, integral_exp_mul_gaussianDensity hα X s]
  field_simp [(Real.exp_pos (s * X + s ^ 2 / (4 * α ^ 2))).ne']

/-- Tilted variance of `gaussianDensity α X` at parameter `s`: `(2 * α²)⁻¹`. -/
theorem tiltedVariance_gaussianDensity {α : ℝ} (hα : 0 < α) (X s : ℝ) :
    tiltedVariance (gaussianDensity α X) s = (2 * α ^ 2)⁻¹ := by
  have hg := fun a ↦ integrable_exp_mul_gaussianDensity hα X a
  have hZ : ∫ z : ℝ, Real.exp (s * z) * gaussianDensity α X z ≠ 0 := by
    rw [integral_exp_mul_gaussianDensity hα X s]
    exact (Real.exp_pos _).ne'
  have h1 := hasDerivAt_tiltedMoment_one (gaussianDensity α X) hg hZ
  have h_eq : tiltedMoment (gaussianDensity α X) 1 = fun t : ℝ ↦ X + t / (2 * α ^ 2) :=
    funext (tiltedMoment_one_gaussianDensity hα X)
  have h2 : HasDerivAt (fun t : ℝ ↦ X + t / (2 * α ^ 2)) (2 * α ^ 2)⁻¹ s := by
    have := ((hasDerivAt_id s).div_const (2 * α ^ 2)).const_add X
    simpa [one_div] using this
  rw [h_eq] at h1
  exact h1.unique h2

/-- Tilted second moment of `gaussianDensity α X` at parameter `s`. -/
theorem tiltedMoment_two_gaussianDensity {α : ℝ} (hα : 0 < α) (X s : ℝ) :
    tiltedMoment (gaussianDensity α X) 2 s = (2 * α ^ 2)⁻¹ + (X + s / (2 * α ^ 2)) ^ 2 := by
  have hv := tiltedVariance_gaussianDensity hα X s
  rw [tiltedVariance_def, tiltedMoment_one_gaussianDensity hα X s] at hv
  linarith

/-- Cauchy-Lorentz density `α / (π (α² (x - X)² + 1))` from `(5.23)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cauchyDensity (α X x : ℝ) : ℝ :=
  α / (π * (α ^ 2 * (x - X) ^ 2 + 1))

/-- Unfolding lemma for `cauchyDensity`. -/
theorem cauchyDensity_def (α X x : ℝ) :
    cauchyDensity α X x = α / (π * (α ^ 2 * (x - X) ^ 2 + 1)) := rfl

/-- Positivity of `cauchyDensity α X x` when `0 < α`. -/
theorem cauchyDensity_pos {α : ℝ} (hα : 0 < α) (X x : ℝ) : 0 < cauchyDensity α X x := by
  rw [cauchyDensity_def]
  positivity

/-- Bridge from `cauchyDensity` to Mathlib's `ProbabilityTheory.cauchyPDFReal`. -/
theorem cauchyDensity_eq_cauchyPDFReal {α : ℝ} (hα : 0 < α) (X x : ℝ) :
    cauchyDensity α X x = ProbabilityTheory.cauchyPDFReal X ⟨α⁻¹, by positivity⟩ x := by
  let γ : ℝ≥0 := ⟨α⁻¹, by positivity⟩
  change cauchyDensity α X x = ProbabilityTheory.cauchyPDFReal X γ x
  rw [cauchyDensity_def, ProbabilityTheory.cauchyPDFReal_def]
  have hγ_coe : (γ : ℝ) = α⁻¹ := rfl
  rw [hγ_coe]
  have hα0 : α ≠ 0 := hα.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hd : α ^ 2 * (x - X) ^ 2 + 1 ≠ 0 := by positivity
  have hd' : (x - X) ^ 2 + (α⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [hα0, hpi, hd, hd']

/-- Integrability of `cauchyDensity α X` on `ℝ`. -/
theorem integrable_cauchyDensity (α X : ℝ) :
    Integrable (cauchyDensity α X) := by
  rcases le_or_gt α 0 with hα | hα
  · by_cases h0 : α = 0
    · have hzero : cauchyDensity α X = 0 := by
        ext x
        simp [cauchyDensity_def, h0]
      rw [hzero]
      exact integrable_zero _ _ _
    · have hp : 0 < -α := neg_pos.mpr (lt_of_le_of_ne hα h0)
      have h_eq : cauchyDensity α X =
          fun x ↦ -ProbabilityTheory.cauchyPDFReal X ⟨(-α)⁻¹, by positivity⟩ x := by
        ext x
        have hd := cauchyDensity_eq_cauchyPDFReal hp X x
        rw [cauchyDensity_def] at hd ⊢
        calc α / (π * (α ^ 2 * (x - X) ^ 2 + 1))
            = -((-α) / (π * ((-α) ^ 2 * (x - X) ^ 2 + 1))) := by ring
          _ = -ProbabilityTheory.cauchyPDFReal X ⟨(-α)⁻¹, by positivity⟩ x := by rw [← hd]
      rw [h_eq]
      exact (ProbabilityTheory.integrable_cauchyPDFReal X).neg
  · have h_eq : cauchyDensity α X =
        ProbabilityTheory.cauchyPDFReal X ⟨α⁻¹, by positivity⟩ :=
      funext (cauchyDensity_eq_cauchyPDFReal hα X)
    rw [h_eq]
    exact ProbabilityTheory.integrable_cauchyPDFReal X

/-- Normalization of `cauchyDensity α X` when `0 < α`. -/
theorem integral_cauchyDensity {α : ℝ} (hα : 0 < α) (X : ℝ) :
    ∫ x : ℝ, cauchyDensity α X x = 1 := by
  let γ : ℝ≥0 := ⟨α⁻¹, by positivity⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp (by change α⁻¹ ≠ 0; positivity)
  have h_eq : cauchyDensity α X = ProbabilityTheory.cauchyPDFReal X γ :=
    funext (cauchyDensity_eq_cauchyPDFReal hα X)
  rw [h_eq]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one X hγ

/-- Equation `(5.28)`: improper quadratic integral `∫ (a z² + b z + c)⁻¹ dz = 2π / √(4ac - b²)`. -/
theorem integral_inv_quadratic {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 < 4 * a * c) :
    ∫ z : ℝ, (a * z ^ 2 + b * z + c)⁻¹ = 2 * π / √(4 * a * c - b ^ 2) := by
  set D := 4 * a * c - b ^ 2
  have hD : 0 < D := sub_pos.mpr hdisc
  set α := (2 * a) / √D
  have hα : 0 < α := by positivity
  set X := -b / (2 * a)
  have h_eq : (fun z : ℝ ↦ (a * z ^ 2 + b * z + c)⁻¹) =
      fun z : ℝ ↦ (2 * π / √D) * cauchyDensity α X z := by
    ext z
    rw [cauchyDensity_def]
    have hD_sq : (√D) ^ 2 = D := Real.sq_sqrt hD.le
    have h_quad : a * z ^ 2 + b * z + c = (D / (4 * a)) * (α ^ 2 * (z - X) ^ 2 + 1) := by
      simp only [α, X]
      field_simp [ha.ne', (Real.sqrt_pos.mpr hD).ne']
      rw [hD_sq]
      ring
    rw [h_quad]
    have hpos1 : 0 < α ^ 2 * (z - X) ^ 2 + 1 := by positivity
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [ha.ne', (Real.sqrt_pos.mpr hD).ne', hpos1.ne', hpi]
    dsimp [α]
    field_simp [(Real.sqrt_pos.mpr hD).ne']
    rw [hD_sq]
    ring
  rw [h_eq, integral_const_mul, integral_cauchyDensity hα X, mul_one]

/-- Integrability of `(1 + x²)⁻²` on `ℝ`. -/
theorem integrable_inv_one_add_sq_sq : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ ^ 2) := by
  refine integrable_inv_one_add_sq.mono' ?_ ?_
  · exact ((continuous_const.add (continuous_pow 2)).inv₀
      (fun x ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne')).pow 2
      |>.aestronglyMeasurable
  · filter_upwards with x
    have hx : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    rw [Real.norm_of_nonneg (by positivity), sq, inv_mul_eq_div]
    exact div_le_self (by positivity) hx

/-- Exact integral `∫ (1 + x²)⁻² dx = π / 2` used for the Cauchy-Lorentz normalization of `f²`. -/
theorem integral_inv_one_add_sq_sq : ∫ x : ℝ, (1 + x ^ 2)⁻¹ ^ 2 = π / 2 := by
  let F : ℝ → ℝ := fun x ↦ x / (2 * (1 + x ^ 2)) + (1 / 2) * Real.arctan x
  have h_deriv : ∀ x : ℝ, HasDerivAt F ((1 + x ^ 2)⁻¹ ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t / (2 * (1 + t ^ 2)))
        ((1 * (2 * (1 + x ^ 2)) - x * (2 * (2 * x))) / (2 * (1 + x ^ 2)) ^ 2) x := by
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (2 * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_add 1).const_mul 2
      exact (hasDerivAt_id x).div hden (by positivity)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.arctan t)
        ((1 / 2 : ℝ) * (1 / (1 + x ^ 2))) x :=
      (Real.hasDerivAt_arctan x).const_mul (1 / 2)
    convert h1.add h2 using 1
    have hd : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp [hd]
    ring
  have h_rat_top : Tendsto (fun x : ℝ ↦ x / (2 * (1 + x ^ 2))) atTop (𝓝 0) := by
    have h_eq : (fun x : ℝ ↦ x / (2 * (1 + x ^ 2))) =ᶠ[atTop] fun x : ℝ ↦ (2 * (x⁻¹ + x))⁻¹ := by
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
      field_simp [hx]
    rw [tendsto_congr' h_eq]
    have hsum : Tendsto (fun x : ℝ ↦ 2 * (x⁻¹ + x)) atTop atTop :=
      (tendsto_inv_atTop_zero.add_atTop tendsto_id).const_mul_atTop zero_lt_two
    exact tendsto_inv_atTop_zero.comp hsum
  have h_rat_bot : Tendsto (fun x : ℝ ↦ x / (2 * (1 + x ^ 2))) atBot (𝓝 0) := by
    have h_neg : (fun x : ℝ ↦ x / (2 * (1 + x ^ 2))) =
        fun x : ℝ ↦ -((-x) / (2 * (1 + (-x) ^ 2))) := by
      ext x; ring
    rw [h_neg, show (0 : ℝ) = -0 by ring]
    exact (h_rat_top.comp tendsto_neg_atBot_atTop).neg
  have h_top : Tendsto F atTop (𝓝 (π / 4)) := by
    have h_arc : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.arctan x) atTop (𝓝 ((1 / 2) * (π / 2))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).const_mul (1 / 2)
    convert h_rat_top.add h_arc using 2
    ring
  have h_bot : Tendsto F atBot (𝓝 (-(π / 4))) := by
    have h_arc :
        Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.arctan x) atBot (𝓝 ((1 / 2) * (-(π / 2)))) :=
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).const_mul (1 / 2)
    convert h_rat_bot.add h_arc using 2
    ring
  have hint := integral_of_hasDerivAt_of_tendsto h_deriv integrable_inv_one_add_sq_sq h_bot h_top
  linarith

/-- Square integral of `cauchyDensity α X`: `∫ f(x)^2 dx = α / (2π)` for `0 < α`. -/
theorem integral_cauchyDensity_sq {α : ℝ} (hα : 0 < α) (X : ℝ) :
    ∫ x : ℝ, (cauchyDensity α X x) ^ 2 = α / (2 * π) := by
  have h_eq : (fun x : ℝ ↦ (cauchyDensity α X x) ^ 2) =
      fun x : ℝ ↦ (α / π) ^ 2 * (1 + (α * (x - X)) ^ 2)⁻¹ ^ 2 := by
    ext x
    rw [cauchyDensity_def]
    have hpos : 0 < α ^ 2 * (x - X) ^ 2 + 1 := by positivity
    field_simp [hpos.ne', Real.pi_ne_zero]
    ring
  rw [h_eq, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + (α * u) ^ 2)⁻¹ ^ 2),
    Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ ^ 2) α, integral_inv_one_add_sq_sq]
  rw [abs_inv, abs_of_pos hα, smul_eq_mul]
  field_simp [hα.ne', Real.pi_ne_zero]

/-- Integrability of `(x - X) * cauchyDensity α X x ^ 2` and `x * cauchyDensity α X x ^ 2`. -/
theorem integrable_mul_cauchyDensity_sq {α : ℝ} (hα : 0 < α) (X : ℝ) :
    Integrable (fun x : ℝ ↦ x * (cauchyDensity α X x) ^ 2) := by
  have hsub : Integrable (fun u : ℝ ↦ u * (1 + u ^ 2)⁻¹ ^ 2) := by
    have hbound : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    refine hbound.mono' ?_ ?_
    · exact (continuous_id.mul (((continuous_const.add (continuous_pow 2)).inv₀
        (fun u ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg u)).ne')).pow 2)
        ).aestronglyMeasurable
    · filter_upwards with u
      have h1 : ‖u * (1 + u ^ 2)⁻¹ ^ 2‖ = |u| * (1 + u ^ 2)⁻¹ * (1 + u ^ 2)⁻¹ := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (1 + u ^ 2)⁻¹)]
        ring
      have h2 : |u| * (1 + u ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
      have h3 : |u| * (1 + u ^ 2)⁻¹ * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [h1]
      exact h3.trans (by rw [one_mul])
  have hscale : Integrable (fun x : ℝ ↦ (α * (x - X)) * (1 + (α * (x - X)) ^ 2)⁻¹ ^ 2) :=
    (hsub.comp_mul_left' hα.ne').comp_sub_right X
  have hsq : Integrable (fun x : ℝ ↦ (cauchyDensity α X x) ^ 2) := by
    have h_eq : (fun x : ℝ ↦ (cauchyDensity α X x) ^ 2) =
        fun x : ℝ ↦ (α / π) ^ 2 * (1 + (α * (x - X)) ^ 2)⁻¹ ^ 2 := by
      ext x; rw [cauchyDensity_def]
      field_simp [(by positivity : 0 < α ^ 2 * (x - X) ^ 2 + 1).ne', Real.pi_ne_zero]; ring
    rw [h_eq]
    exact ((integrable_inv_one_add_sq_sq.comp_mul_left' hα.ne').comp_sub_right X).const_mul _
  have h_decomp : (fun x : ℝ ↦ x * (cauchyDensity α X x) ^ 2) =
      fun x : ℝ ↦ (α / π ^ 2) * ((α * (x - X)) * (1 + (α * (x - X)) ^ 2)⁻¹ ^ 2) +
        X * (cauchyDensity α X x) ^ 2 := by
    ext x
    rw [cauchyDensity_def]
    field_simp [(by positivity : 0 < α ^ 2 * (x - X) ^ 2 + 1).ne', Real.pi_ne_zero]
    ring
  rw [h_decomp]
  exact (hscale.const_mul _).add (hsq.const_mul _)

/-- Centered odd moment `∫ (x - X) * cauchyDensity α X x ^ 2 dx = 0`, so `∫ x f² / ∫ f² = X`. -/
theorem integral_mul_cauchyDensity_sq {α : ℝ} (hα : 0 < α) (X : ℝ) :
    ∫ x : ℝ, x * (cauchyDensity α X x) ^ 2 = X * (α / (2 * π)) := by
  have h_odd : ∫ u : ℝ, (cauchyDensity α 0 u) ^ 2 * u = 0 := by
    have h_neg : (fun u : ℝ ↦ (cauchyDensity α 0 (-u)) ^ 2 * (-u)) =
        fun u : ℝ ↦ -((cauchyDensity α 0 u) ^ 2 * u) := by
      ext u
      simp [cauchyDensity_def]
    have h_eq : ∫ u : ℝ, (cauchyDensity α 0 (-u)) ^ 2 * (-u) =
        ∫ u : ℝ, (cauchyDensity α 0 u) ^ 2 * u :=
      MeasureTheory.integral_neg_eq_self (fun u : ℝ ↦ (cauchyDensity α 0 u) ^ 2 * u) volume
    rw [h_neg, integral_neg] at h_eq
    linarith
  have h_shift : ∫ x : ℝ, (x - X) * (cauchyDensity α X x) ^ 2 = 0 := by
    have h_eq : (fun x : ℝ ↦ (x - X) * (cauchyDensity α X x) ^ 2) =
        fun x : ℝ ↦ (cauchyDensity α 0 (x - X)) ^ 2 * (x - X) := by
      ext x; simp [cauchyDensity_def, mul_comm]
    rw [h_eq, integral_sub_right_eq_self (fun u : ℝ ↦ (cauchyDensity α 0 u) ^ 2 * u), h_odd]
  have hsq : Integrable (fun x : ℝ ↦ (cauchyDensity α X x) ^ 2) := by
    have h_eq : (fun x : ℝ ↦ (cauchyDensity α X x) ^ 2) =
        fun x : ℝ ↦ (α / π) ^ 2 * (1 + (α * (x - X)) ^ 2)⁻¹ ^ 2 := by
      ext x; rw [cauchyDensity_def]
      field_simp [(by positivity : 0 < α ^ 2 * (x - X) ^ 2 + 1).ne', Real.pi_ne_zero]; ring
    rw [h_eq]
    exact ((integrable_inv_one_add_sq_sq.comp_mul_left' hα.ne').comp_sub_right X).const_mul _
  have hx : Integrable (fun x : ℝ ↦ x * (cauchyDensity α X x) ^ 2) :=
    integrable_mul_cauchyDensity_sq hα X
  have hsub : (fun x : ℝ ↦ (x - X) * (cauchyDensity α X x) ^ 2) =
      fun x : ℝ ↦ x * (cauchyDensity α X x) ^ 2 - X * (cauchyDensity α X x) ^ 2 := by
    ext x; ring
  have h_id : (fun x : ℝ ↦ x * (cauchyDensity α X x) ^ 2) =
      fun x : ℝ ↦ (x - X) * (cauchyDensity α X x) ^ 2 + X * (cauchyDensity α X x) ^ 2 := by
    ext x; ring
  rw [h_id, integral_add (hsub ▸ hx.sub (hsq.const_mul X)) (hsq.const_mul X), h_shift, zero_add,
    integral_const_mul, integral_cauchyDensity_sq hα X]

/-- Heaviside step function `H(y)` with `H(0) = 0`, matching `(5.13)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def heaviside (y : ℝ) : ℝ := if 0 < y then 1 else 0

/-- Evaluation of `heaviside` on strictly positive arguments. -/
@[simp]
theorem heaviside_of_pos {y : ℝ} (hy : 0 < y) : heaviside y = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Evaluation of `heaviside` on nonpositive arguments. -/
@[simp]
theorem heaviside_of_nonpos {y : ℝ} (hy : y ≤ 0) : heaviside y = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)

/-- Rectangular initial distribution `(a₂ - a₁)⁻¹ {H(a₂ - x) - H(a₁ - x)}` from `(5.13)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rectangularDensity (a₁ a₂ x : ℝ) : ℝ :=
  (a₂ - a₁)⁻¹ * (heaviside (a₂ - x) - heaviside (a₁ - x))

/-- Unfolding lemma for `rectangularDensity`. -/
theorem rectangularDensity_def (a₁ a₂ x : ℝ) :
    rectangularDensity a₁ a₂ x = (a₂ - a₁)⁻¹ * (heaviside (a₂ - x) - heaviside (a₁ - x)) := rfl

/-- Identification of `rectangularDensity a₁ a₂` with the uniform indicator on `[a₁, a₂)`. -/
theorem rectangularDensity_eq_indicator {a₁ a₂ : ℝ} (h : a₁ < a₂) (x : ℝ) :
    rectangularDensity a₁ a₂ x = Set.indicator (Set.Ico a₁ a₂) (fun _ ↦ (a₂ - a₁)⁻¹) x := by
  rw [rectangularDensity_def]
  by_cases hx : x ∈ Set.Ico a₁ a₂
  · rw [Set.indicator_of_mem hx, Set.mem_Ico] at *
    rw [heaviside_of_pos (sub_pos.mpr hx.2), heaviside_of_nonpos (sub_nonpos.mpr hx.1)]
    ring
  · rw [Set.indicator_of_notMem hx, Set.mem_Ico, not_and_or, not_le, not_lt] at *
    rcases hx with hlt | hge
    · rw [heaviside_of_pos (sub_pos.mpr (hlt.trans h)), heaviside_of_pos (sub_pos.mpr hlt)]
      ring
    · rw [heaviside_of_nonpos (sub_nonpos.mpr hge),
        heaviside_of_nonpos (sub_nonpos.mpr (h.le.trans hge))]
      ring

/-- Normalization of `rectangularDensity a₁ a₂` for `a₁ < a₂`. -/
theorem integral_rectangularDensity {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    ∫ x : ℝ, rectangularDensity a₁ a₂ x = 1 := by
  have h_eq : rectangularDensity a₁ a₂ =
      Set.indicator (Set.Ico a₁ a₂) (fun _ ↦ (a₂ - a₁)⁻¹) :=
    funext (rectangularDensity_eq_indicator h)
  rw [h_eq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le h.le, mul_inv_cancel₀ (sub_pos.mpr h).ne']

end ReferenceDistributions

end Papers.arxiv_2501_01795
