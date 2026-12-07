module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Irregular Nonparametric Spectral Density Estimation

This module defines the core mathematical objects of Christopher J. Geoga and Paul G. Beckman,
*Fast nonparametric spectral density estimation from irregularly sampled data*
(`arXiv:2503.00492v3`): window Fourier transforms, weighted nonuniform Fourier sums,
first-kind Chebyshev frequency grids, nonuniform discrete Fourier matrices, irregular
trapezoidal quadrature weights, sinc kernel matrices, spectral densities, the weighted
periodogram estimator, uncontrolled aliasing bands, aliasing bias, and symmetric sampling
densities with their characteristic functions.

## Main declarations

- `Papers.arxiv_2503_00492.windowFourierComplex`, `Papers.arxiv_2503_00492.windowFourier`:
  complex and real-frequency Fourier transform $G(z) = \int_a^b e^{-2\pi i z x} g(x)\,dx$.
- `Papers.arxiv_2503_00492.weightedFourierSumComplex`,
  `Papers.arxiv_2503_00492.weightedFourierSum`,
  `Papers.arxiv_2503_00492.weightedFourierSumPos`:
  weighted nonuniform Fourier sums $H_\alpha$ with negative or positive Fourier phase.
- `Papers.arxiv_2503_00492.chebFreqNodes`, `Papers.arxiv_2503_00492.nuftMatrix`,
  `Papers.arxiv_2503_00492.irTrapWeights`, `Papers.arxiv_2503_00492.sincKernelMatrix`:
  Chebyshev frequency nodes on $[-\Omega, \Omega]$, the NUFT matrix $\mathcal{F}$, irregular
  trapezoidal weights, and generalized prolate kernel matrix.
- `Papers.arxiv_2503_00492.IsSpectralDensity`,
  `Papers.arxiv_2503_00492.spectralCovariance`,
  `Papers.arxiv_2503_00492.spectralEstimator`,
  `Papers.arxiv_2503_00492.uncontrolledBand`,
  `Papers.arxiv_2503_00492.aliasingBias`,
  `Papers.arxiv_2503_00492.expectation_spectralEstimator_eq`:
  spectral densities, Wiener–Khinchin covariance, the estimator $\hat{S}(\xi)$, aliasing bias
  $\varepsilon(\xi)$, and exact expectation convolution identity.
- `Papers.arxiv_2503_00492.IsSymmetricSamplingPDF`,
  `Papers.arxiv_2503_00492.samplingCharFun`,
  `Papers.arxiv_2503_00492.tendsto_samplingCharFun_cocompact`:
  symmetric sampling densities on $[-a, a]$, real-valued characteristic functions $\varphi(t)$,
  and Riemann–Lebesgue decay as $|t| \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Section 1: `\label{eq:sdf}`, `\label{eq:quad-g}`.
  - Section 2.2–2.5: `\label{eq:bias_decomp}`,
    assumptions `(A1)`–`(A5)`, `\label{eq:epsj}`.

## Formalization Notes

None for the definitions in this module; see `README.md#formalization-notes` for
discrepancies in downstream theorem statements.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology FourierTransform
open MeasureTheory Complex Filter

/-! ### Window Fourier Transforms -/

/-- Complex-frequency Fourier transform $G(z) = \int_a^b e^{-2\pi i z x} g(x)\,dx$ of a window
function $g$ over $[a, b]$. -/
noncomputable def windowFourierComplex (g : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Set.Icc a b, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * g x

/-- Definitional formula for `windowFourierComplex`. -/
theorem windowFourierComplex_def (g : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    windowFourierComplex g a b z =
      ∫ x in Set.Icc a b, Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * g x := by rfl

/-- Real-frequency Fourier transform $G(\omega) = \int_a^b e^{-2\pi i \omega x} g(x)\,dx$. -/
noncomputable def windowFourier (g : ℝ → ℂ) (a b ω : ℝ) : ℂ :=
  windowFourierComplex g a b (ω : ℂ)

/-- Definitional formula for `windowFourier`. -/
theorem windowFourier_def (g : ℝ → ℂ) (a b ω : ℝ) :
    windowFourier g a b ω = windowFourierComplex g a b (ω : ℂ) := by rfl

/-- Evaluation formula for `windowFourier` as a set integral on `Set.Icc a b`. -/
@[simp]
theorem windowFourier_eq_setIntegral (g : ℝ → ℂ) (a b ω : ℝ) :
    windowFourier g a b ω =
      ∫ x in Set.Icc a b, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) * g x :=
  by rfl

/-- On `[a, b]` with `a ≤ b`, `windowFourier` equals the interval integral over `a..b`. -/
theorem windowFourier_eq_intervalIntegral {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (ω : ℝ) :
    windowFourier g a b ω =
      ∫ x in a..b, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) * g x := by
  rw [windowFourier_eq_setIntegral, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- When `Function.support g ⊆ Set.Icc a b`, `windowFourier` equals the full-line integral. -/
theorem windowFourier_eq_integral_of_support_subset {g : ℝ → ℂ} {a b : ℝ}
    (hsupp : Function.support g ⊆ Set.Icc a b) (ω : ℝ) :
    windowFourier g a b ω =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) * g x := by
  rw [windowFourier_eq_setIntegral]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hgx : g x = 0 := Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem)
  simp [hgx]

/-- Uniform bound on `windowFourier` on $\mathbb{R}$ by $\|g\|_{L^1([a, b])}$. -/
theorem norm_windowFourier_le (g : ℝ → ℂ) (a b ω : ℝ) :
    ‖windowFourier g a b ω‖ ≤ ∫ x in Set.Icc a b, ‖g x‖ := by
  rw [windowFourier_eq_setIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [norm_mul, show (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x : ℂ)) =
      ((-2 * Real.pi * ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Conjugate symmetry $\overline{G(\omega)} = G(-\omega)$ for real-valued windows $g$. -/
theorem windowFourier_conj_neg_of_real (g : ℝ → ℝ) (a b ω : ℝ) :
    starRingEnd ℂ (windowFourier (fun x ↦ (g x : ℂ)) a b ω) =
      windowFourier (fun x ↦ (g x : ℂ)) a b (-ω) := by
  rw [windowFourier_eq_setIntegral, windowFourier_eq_setIntegral, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Centered analytic bound for `windowFourierComplex`: multiplying by
`Complex.exp (2 * π * I * z * ((a + b) / 2))` centers `[a, b]` at `0` so growth is bounded by
`Real.exp (Real.pi * |z.im| * (b - a)) * ∫ x in Set.Icc a b, ‖g x‖`. -/
theorem norm_exp_center_mul_windowFourierComplex_le {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntegrableOn g (Set.Icc a b)) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (((a + b) / 2 : ℝ) : ℂ)) *
        windowFourierComplex g a b z‖ ≤
      Real.exp (Real.pi * |z.im| * (b - a)) * ∫ x in Set.Icc a b, ‖g x‖ := by
  let m : ℝ := (a + b) / 2
  have hconst :
      Complex.exp (2 * Real.pi * Complex.I * z * (m : ℂ)) * windowFourierComplex g a b z =
        ∫ x in Set.Icc a b,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x := by
    rw [windowFourierComplex_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hconst]
  have hpt : ∀ x ∈ Set.Icc a b,
      ‖Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x‖ ≤
        Real.exp (Real.pi * |z.im| * (b - a)) * ‖g x‖ := fun x hx ↦ by
    have hx_abs : |x - m| ≤ (b - a) / 2 := by
      dsimp only [m]
      exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * z * ((x - m : ℝ) : ℂ)).re =
        2 * Real.pi * z.im * (x - m) := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have hre_le : 2 * Real.pi * z.im * (x - m) ≤ Real.pi * |z.im| * (b - a) := by
      have h1 : 2 * Real.pi * z.im * (x - m) ≤ 2 * Real.pi * |z.im| * |x - m| := by
        calc 2 * Real.pi * z.im * (x - m)
            ≤ |2 * Real.pi * z.im * (x - m)| := le_abs_self _
          _ = 2 * Real.pi * |z.im| * |x - m| := by
              rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
      have h2 : 2 * Real.pi * |z.im| * |x - m| ≤ 2 * Real.pi * |z.im| * ((b - a) / 2) := by
        gcongr
      linarith
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre_le) (norm_nonneg _)
  have hint_prod : IntegrableOn
      (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x)
      (Set.Icc a b) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x)
        (volume.restrict (Set.Icc a b)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
    refine (hg.norm.const_mul (Real.exp (Real.pi * |z.im| * (b - a)))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hpt x hx
  calc ‖∫ x in Set.Icc a b,
          Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x‖
      ≤ ∫ x in Set.Icc a b,
          ‖Complex.exp (-2 * Real.pi * Complex.I * z * ((x - m : ℝ) : ℂ)) * g x‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Icc a b, Real.exp (Real.pi * |z.im| * (b - a)) * ‖g x‖ :=
        MeasureTheory.setIntegral_mono_on hint_prod.norm (hg.norm.const_mul _)
          measurableSet_Icc hpt
    _ = Real.exp (Real.pi * |z.im| * (b - a)) * ∫ x in Set.Icc a b, ‖g x‖ :=
        MeasureTheory.integral_const_mul _ _

/-- Complex differentiability (entireness) of `windowFourierComplex g a b` whenever `g` is
integrable on `[a, b]`. -/
theorem differentiable_windowFourierComplex {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntegrableOn g (Set.Icc a b)) : Differentiable ℂ (windowFourierComplex g a b) := by
  intro z₀
  let R : ℝ := max |a| |b|
  let B : ℝ := 2 * Real.pi * R * Real.exp (2 * Real.pi * (‖z₀‖ + 1) * R)
  let coeff : ℂ → ℝ → ℂ := fun z x ↦
    -2 * Real.pi * Complex.I * (x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ))
  let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-2 * Real.pi * Complex.I * z * (x : ℂ)) * g x
  let F' : ℂ → ℝ → ℂ →L[ℂ] ℂ := fun z x ↦ (g x * coeff z x) • ContinuousLinearMap.id ℂ ℂ
  have hF_meas : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Icc a b)) :=
    .of_forall fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Icc a b)) := by
    have hnorm : ∀ x ∈ Set.Icc a b, ‖F z₀ x‖ ≤ Real.exp (2 * Real.pi * ‖z₀‖ * R) * ‖g x‖ :=
        fun x hx ↦ by
      have hxR : |x| ≤ R := by
        rcases le_or_gt x 0 with hx0 | hx0
        · rw [abs_of_nonpos hx0]
          exact (neg_le_neg hx.1).trans (le_trans (neg_le_abs a) (le_max_left _ _))
        · rw [abs_of_pos hx0]
          exact hx.2.trans (le_trans (le_abs_self b) (le_max_right _ _))
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * z₀ * (x : ℂ)).re = 2 * Real.pi * z₀.im * x := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      have hre_le : 2 * Real.pi * z₀.im * x ≤ 2 * Real.pi * ‖z₀‖ * R := by
        calc 2 * Real.pi * z₀.im * x
            ≤ |2 * Real.pi * z₀.im * x| := le_abs_self _
          _ = 2 * Real.pi * |z₀.im| * |x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
          _ ≤ 2 * Real.pi * ‖z₀‖ * R := by
              gcongr
              exact Complex.abs_im_le_norm z₀
      rw [norm_mul, Complex.norm_exp, hre]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre_le) (norm_nonneg _)
    refine (hg.norm.const_mul (Real.exp (2 * Real.pi * ‖z₀‖ * R))).mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hnorm x hx
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Icc a b)) := by
    have hc : Continuous (coeff z₀) := by dsimp [coeff]; fun_prop
    exact (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable).smul_const
      (ContinuousLinearMap.id ℂ ℂ)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ B * ‖g x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx z hz
    have hxR : |x| ≤ R := by
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0]
        exact (neg_le_neg hx.1).trans (le_trans (neg_le_abs a) (le_max_left _ _))
      · rw [abs_of_pos hx0]
        exact hx.2.trans (le_trans (le_abs_self b) (le_max_right _ _))
    have hz_ball : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + 1 := add_comm _ _
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)).re = 2 * Real.pi * z.im * x := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    have hre_le : 2 * Real.pi * z.im * x ≤ 2 * Real.pi * (‖z₀‖ + 1) * R := by
      calc 2 * Real.pi * z.im * x
          ≤ |2 * Real.pi * z.im * x| := le_abs_self _
        _ = 2 * Real.pi * |z.im| * |x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * (‖z₀‖ + 1) * R := by
            gcongr
            exact (Complex.abs_im_le_norm z).trans hz_norm
    change ‖(g x * coeff z x) • ContinuousLinearMap.id ℂ ℂ‖ ≤ B * ‖g x‖
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul]
    have hcoeff : ‖coeff z x‖ ≤ B := by
      dsimp [coeff, B]
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, Complex.norm_exp, hre]
      rw [abs_of_pos Real.pi_pos]
      gcongr
    calc ‖g x‖ * ‖coeff z x‖ ≤ ‖g x‖ * B := mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
      _ = B * ‖g x‖ := mul_comm _ _
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      ∀ z ∈ Metric.ball z₀ 1, HasFDerivAt (F · x) (F' z x) z := by
    refine .of_forall fun x z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ -2 * (Real.pi : ℂ) * Complex.I * w * (x : ℂ))
        (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) z := by
      simpa using (((hasDerivAt_id z).const_mul (-2 * (Real.pi : ℂ) * Complex.I)).mul_const
        (x : ℂ))
    have hd : HasDerivAt (F · x) (coeff z x * g x) z := by
      convert (hlin.cexp).mul_const (g x) using 1
      dsimp [coeff]; ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [F', coeff]
    ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound (hg.norm.const_mul B)
    h_diff
  exact hfderiv.differentiableAt

/-! ### Weighted Nonuniform Fourier Sums -/

/-- Complex-weight, complex-frequency weighted Fourier sum
$H_\alpha(z) = \sum_{j=1}^n \alpha_j e^{-2\pi i z x_j}$. -/
noncomputable def weightedFourierSumComplex (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ)
    (z : ℂ) : ℂ :=
  ∑ j : Fin n, α j * Complex.exp (-2 * Real.pi * Complex.I * z * (x j : ℂ))

/-- Definitional formula for `weightedFourierSumComplex`. -/
theorem weightedFourierSumComplex_def (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) (z : ℂ) :
    weightedFourierSumComplex n x α z =
      ∑ j : Fin n, α j * Complex.exp (-2 * Real.pi * Complex.I * z * (x j : ℂ)) := by rfl

/-- Complex differentiability (entireness) of `weightedFourierSumComplex`. -/
theorem differentiable_weightedFourierSumComplex (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) :
    Differentiable ℂ (weightedFourierSumComplex n x α) := by
  intro z
  change DifferentiableAt ℂ (fun w ↦ ∑ j : Fin n, α j *
    Complex.exp (-2 * Real.pi * Complex.I * w * (x j : ℂ))) z
  fun_prop

/-- Centered analytic bound for `weightedFourierSumComplex` when all nodes $x_j$ lie in $[a, b]$. -/
theorem norm_exp_center_mul_weightedFourierSumComplex_le {n : ℕ} {x : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (α : Fin n → ℂ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z * (((a + b) / 2 : ℝ) : ℂ)) *
        weightedFourierSumComplex n x α z‖ ≤
      Real.exp (Real.pi * |z.im| * (b - a)) * ∑ j : Fin n, ‖α j‖ := by
  let m : ℝ := (a + b) / 2
  rw [weightedFourierSumComplex_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hx_abs : |x j - m| ≤ (b - a) / 2 := by
    dsimp only [m]
    exact abs_le.mpr ⟨by linarith [(hx j).1, (hx j).2], by linarith [(hx j).1, (hx j).2]⟩
  have hmul : Complex.exp (2 * Real.pi * Complex.I * z * (m : ℂ)) *
      (α j * Complex.exp (-2 * Real.pi * Complex.I * z * (x j : ℂ))) =
      α j * Complex.exp (-2 * Real.pi * Complex.I * z * ((x j - m : ℝ) : ℂ)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * z * ((x j - m : ℝ) : ℂ)).re =
      2 * Real.pi * z.im * (x j - m) := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hre_le : 2 * Real.pi * z.im * (x j - m) ≤ Real.pi * |z.im| * (b - a) := by
    have h1 : 2 * Real.pi * z.im * (x j - m) ≤ 2 * Real.pi * |z.im| * |x j - m| := by
      calc 2 * Real.pi * z.im * (x j - m)
          ≤ |2 * Real.pi * z.im * (x j - m)| := le_abs_self _
        _ = 2 * Real.pi * |z.im| * |x j - m| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
    have h2 : 2 * Real.pi * |z.im| * |x j - m| ≤ 2 * Real.pi * |z.im| * ((b - a) / 2) := by
      gcongr
    linarith
  rw [hmul, norm_mul, Complex.norm_exp, hre, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_le) (norm_nonneg _)

/-- Real-weight, real-frequency weighted Fourier sum
$H_\alpha(\omega) = \sum_{j=1}^n \alpha_j e^{-2\pi i \omega x_j}$. -/
noncomputable def weightedFourierSum (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) : ℂ :=
  weightedFourierSumComplex n x (fun j ↦ (α j : ℂ)) (ω : ℂ)

/-- Definitional formula for `weightedFourierSum`. -/
theorem weightedFourierSum_def (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    weightedFourierSum n x α ω =
      ∑ j : Fin n, (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ)) :=
  by rfl

/-- Evaluation formula for `weightedFourierSum`. -/
@[simp]
theorem weightedFourierSum_apply (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    weightedFourierSum n x α ω =
      ∑ j : Fin n, (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ)) :=
  by rfl

/-- Uniform $\ell^1$ bound $|H_\alpha(\omega)| \le \|\alpha\|_1$. -/
theorem norm_weightedFourierSum_le (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    ‖weightedFourierSum n x α ω‖ ≤ ∑ j : Fin n, |α j| := by
  rw [weightedFourierSum_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ)) =
      ((-2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Homogeneity $H_{c\alpha}(\omega) = c\,H_\alpha(\omega)$. -/
theorem weightedFourierSum_smul (n : ℕ) (x : Fin n → ℝ) (c : ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    weightedFourierSum n x (fun j ↦ c * α j) ω = (c : ℂ) * weightedFourierSum n x α ω := by
  simp only [weightedFourierSum_def, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- Conjugate symmetry $H_\alpha(-\omega) = \overline{H_\alpha(\omega)}$ for real weights. -/
theorem weightedFourierSum_neg (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    weightedFourierSum n x α (-ω) = starRingEnd ℂ (weightedFourierSum n x α ω) := by
  simp only [weightedFourierSum_def, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  simp only [map_neg, map_ofNat, Complex.conj_I]
  push_cast
  ring

/-- Modulus evenness $|H_\alpha(-\omega)| = |H_\alpha(\omega)|$ for real weights. -/
theorem norm_weightedFourierSum_neg (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℝ) (ω : ℝ) :
    ‖weightedFourierSum n x α (-ω)‖ = ‖weightedFourierSum n x α ω‖ := by
  rw [weightedFourierSum_neg, Complex.norm_conj]

private lemma norm_cexp_real_mul_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.exp ((u : ℂ) * Complex.I) - 1).re = Real.cos u - 1 := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((u : ℂ) * Complex.I) - 1).im = Real.sin u := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have htrig : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        4 * Real.sin (u / 2) ^ 2 := by
      have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        conv_lhs => rw [show u = 2 * (u / 2) by ring]
        rw [Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [htrig, sq_abs]
    have hsin : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      have h1 : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (abs_nonneg u)]
  exact sq_le_sq.mp hsq

/-- Lipschitz estimate $|H_\alpha(\omega_1) - H_\alpha(\omega_2)| \le
2\pi (\max_j |x_j|) \|\alpha\|_1 |\omega_1 - \omega_2|$. -/
theorem norm_weightedFourierSum_sub_le {n : ℕ} {x : Fin n → ℝ} {R : ℝ} (hx : ∀ j, |x j| ≤ R)
    (α : Fin n → ℝ) (ω₁ ω₂ : ℝ) :
    ‖weightedFourierSum n x α ω₁ - weightedFourierSum n x α ω₂‖ ≤
      2 * Real.pi * R * (∑ j : Fin n, |α j|) * |ω₁ - ω₂| := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  rw [weightedFourierSum_def, weightedFourierSum_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖Complex.exp (-2 * Real.pi * Complex.I * (ω₁ : ℂ) * (x j : ℂ)) -
      Complex.exp (-2 * Real.pi * Complex.I * (ω₂ : ℂ) * (x j : ℂ))‖ ≤
      2 * Real.pi * R * |ω₁ - ω₂| := by
    have hfac : Complex.exp (-2 * Real.pi * Complex.I * (ω₁ : ℂ) * (x j : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (ω₂ : ℂ) * (x j : ℂ)) =
        Complex.exp (((-2 * Real.pi * ω₂ * x j : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * (ω₁ - ω₂) * x j : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (norm_cexp_real_mul_I_sub_one_le _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
    calc 2 * Real.pi * |ω₁ - ω₂| * |x j|
        ≤ 2 * Real.pi * |ω₁ - ω₂| * R := by gcongr; exact hx j
      _ = 2 * Real.pi * R * |ω₁ - ω₂| := by ring
  calc |α j| * ‖Complex.exp (-2 * Real.pi * Complex.I * (ω₁ : ℂ) * (x j : ℂ)) -
          Complex.exp (-2 * Real.pi * Complex.I * (ω₂ : ℂ) * (x j : ℂ))‖
      ≤ |α j| * (2 * Real.pi * R * |ω₁ - ω₂|) :=
        mul_le_mul_of_nonneg_left hphase (abs_nonneg _)
    _ = 2 * Real.pi * R * |α j| * |ω₁ - ω₂| := by ring

/-- Positive-phase weighted Fourier sum
$\sum_{j=1}^n \alpha_j e^{2\pi i \omega x_j}$ used in the asymptotic distribution analysis. -/
noncomputable def weightedFourierSumPos (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) (ω : ℝ) : ℂ :=
  ∑ j : Fin n, α j * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ))

/-- Definitional formula for `weightedFourierSumPos`. -/
theorem weightedFourierSumPos_def (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) (ω : ℝ) :
    weightedFourierSumPos n x α ω =
      ∑ j : Fin n, α j * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ)) := by rfl

/-- Real part expansion $H_\alpha^r(\omega) = \sum_{j=1}^n (\cos(2\pi\omega x_j) a_j -
\sin(2\pi\omega x_j) b_j)$. -/
theorem weightedFourierSumPos_re (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) (ω : ℝ) :
    (weightedFourierSumPos n x α ω).re =
      ∑ j : Fin n, (Real.cos (2 * Real.pi * ω * x j) * (α j).re -
        Real.sin (2 * Real.pi * ω * x j) * (α j).im) := by
  rw [weightedFourierSumPos_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ)) =
      (Real.cos (2 * Real.pi * ω * x j) : ℂ) +
        (Real.sin (2 * Real.pi * ω * x j) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ) =
        ((2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part expansion $H_\alpha^i(\omega) = \sum_{j=1}^n (\sin(2\pi\omega x_j) a_j +
\cos(2\pi\omega x_j) b_j)$. -/
theorem weightedFourierSumPos_im (n : ℕ) (x : Fin n → ℝ) (α : Fin n → ℂ) (ω : ℝ) :
    (weightedFourierSumPos n x α ω).im =
      ∑ j : Fin n, (Real.sin (2 * Real.pi * ω * x j) * (α j).re +
        Real.cos (2 * Real.pi * ω * x j) * (α j).im) := by
  rw [weightedFourierSumPos_def, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ)) =
      (Real.cos (2 * Real.pi * ω * x j) : ℂ) +
        (Real.sin (2 * Real.pi * ω * x j) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ) =
        ((2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Complex.mul_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ### Chebyshev Frequency Nodes, NUFT Matrix, Quadrature Weights, and Sinc Kernel -/

/-- The $n$ first-kind Chebyshev frequency nodes
$\omega_k = \Omega \cos\bigl(\frac{2k + 1}{2n}\pi\bigr)$ on $[-\Omega, \Omega]$
(indexed $0 \le k < n$; totalized to $0$ when $n = 0$). -/
noncomputable def chebFreqNodes (n : ℕ) (Ω : ℝ) (k : Fin n) : ℝ :=
  if h : 0 < n then Ω * Polynomial.Chebyshev.chebyshevZeroNode (n - 1) ⟨k.1, by omega⟩ else 0

/-- Definitional formula for `chebFreqNodes`. -/
theorem chebFreqNodes_def (n : ℕ) (Ω : ℝ) (k : Fin n) :
    chebFreqNodes n Ω k =
      if h : 0 < n then Ω * Polynomial.Chebyshev.chebyshevZeroNode (n - 1) ⟨k.1, by omega⟩
      else 0 := by rfl

/-- For `0 < n`, `chebFreqNodes n Ω k` equals `Ω * Real.cos ((2 * k + 1) * π / (2 * n))`. -/
theorem chebFreqNodes_eq {n : ℕ} (hn : 0 < n) (Ω : ℝ) (k : Fin n) :
    chebFreqNodes n Ω k =
      Ω * Real.cos (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) := by
  rw [chebFreqNodes_def, dite_eq_left hn, Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  simp [hcast]

/-- Every Chebyshev frequency node lies in $[-\Omega, \Omega]$ when $0 \le \Omega$. -/
theorem chebFreqNodes_mem_Icc {n : ℕ} {Ω : ℝ} (hΩ : 0 ≤ Ω) (k : Fin n) :
    chebFreqNodes n Ω k ∈ Set.Icc (-Ω) Ω := by
  by_cases hn : 0 < n
  · rw [chebFreqNodes_def, dite_eq_left hn]
    have hmem := Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc (n - 1) ⟨k.1, by omega⟩
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  · exact absurd k.isLt (by omega)

/-- Anti-symmetry of Chebyshev frequency nodes under index reversal:
$\omega_{n - 1 - k} = -\omega_k$. -/
theorem chebFreqNodes_rev (n : ℕ) (Ω : ℝ) (k : Fin n) :
    chebFreqNodes n Ω (Fin.rev k) = -chebFreqNodes n Ω k := by
  have hn : 0 < n := k.pos
  rw [chebFreqNodes_eq hn, chebFreqNodes_eq hn, ← mul_neg]
  congr 1
  have hrev : ((Fin.rev k : Fin n) : ℕ) = n - 1 - k.1 := by
    rw [Fin.val_rev]; omega
  have hcast : ((n - 1 - k.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (k.1 : ℝ) := by
    have hk : k.1 ≤ n - 1 := Nat.le_pred_of_lt k.isLt
    rw [Nat.cast_sub hk, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  rw [hrev, hcast]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hang : (2 * ((n : ℝ) - 1 - (k.1 : ℝ)) + 1) * Real.pi / (2 * (n : ℝ)) =
      Real.pi - ((2 * (k.1 : ℝ) + 1) * Real.pi) / (2 * (n : ℝ)) := by
    field_simp [hn0]; ring
  rw [hang, Real.cos_pi_sub]

/-- Nonuniform discrete Fourier matrix $\mathcal{F}_{k j} = e^{-2\pi i \omega_k x_j}$. -/
noncomputable def nuftMatrix (n : ℕ) (x ω : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω k : ℂ) * (x j : ℂ))

/-- Definitional formula for `nuftMatrix`. -/
theorem nuftMatrix_def (n : ℕ) (x ω : Fin n → ℝ) :
    nuftMatrix n x ω =
      Matrix.of fun k j ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω k : ℂ) * (x j : ℂ)) :=
  by rfl

/-- Entry formula for `nuftMatrix`. -/
@[simp]
theorem nuftMatrix_apply (n : ℕ) (x ω : Fin n → ℝ) (k j : Fin n) :
    nuftMatrix n x ω k j =
      Complex.exp (-2 * Real.pi * Complex.I * (ω k : ℂ) * (x j : ℂ)) := by rfl

/-- Action of `nuftMatrix` on a real weight vector recovers `weightedFourierSum` at the frequency
nodes $\omega_k$. -/
theorem nuftMatrix_mulVec_eq (n : ℕ) (x ω α : Fin n → ℝ) (k : Fin n) :
    (nuftMatrix n x ω).mulVec (fun j ↦ (α j : ℂ)) k = weightedFourierSum n x α (ω k) := by
  simp only [Matrix.mulVec, dotProduct, nuftMatrix_apply, weightedFourierSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Irregular trapezoidal quadrature weights $\gamma_j$ for nodes $x_0, \dots, x_{n-1}$. -/
noncomputable def irTrapWeights (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ := fun j ↦
  if h : n ≤ 1 then 0
  else if h0 : j.1 = 0 then (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) / 2
  else if hl : j.1 = n - 1 then (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) / 2
  else (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1 - 1, by omega⟩) / 2

/-- Definitional formula for `irTrapWeights`. -/
theorem irTrapWeights_def (n : ℕ) (x : Fin n → ℝ) (j : Fin n) :
    irTrapWeights n x j =
      if h : n ≤ 1 then 0
      else if h0 : j.1 = 0 then (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) / 2
      else if hl : j.1 = n - 1 then (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) / 2
      else (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1 - 1, by omega⟩) / 2 := by rfl

private lemma irTrapWeights_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    irTrapWeights n x ⟨0, by omega⟩ = (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) / 2 := by
  rw [irTrapWeights_def, dite_eq_right (by omega : ¬ n ≤ 1), dite_eq_left rfl]

private lemma irTrapWeights_last {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    irTrapWeights n x ⟨n - 1, by omega⟩ = (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) / 2 := by
  rw [irTrapWeights_def, dite_eq_right (by omega : ¬ n ≤ 1),
    dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp)]

private lemma irTrapWeights_mid {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) {j : ℕ}
    (hj0 : j ≠ 0) (hjl : j < n - 1) :
    irTrapWeights n x ⟨j, by omega⟩ = (x ⟨j + 1, by omega⟩ - x ⟨j - 1, by omega⟩) / 2 := by
  rw [irTrapWeights_def, dite_eq_right (by omega : ¬ n ≤ 1),
    dite_eq_right (by dsimp; exact hj0), dite_eq_right (by dsimp; omega)]

/-- Telescoping sum of irregular trapezoidal weights: $\sum_{j=0}^{n-1} \gamma_j = x_{n-1} - x_0$
for all $n \ge 2$. -/
theorem sum_irTrapWeights {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ∑ j : Fin n, irTrapWeights n x j = x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ := by
  have hsum : ∀ m : ℕ, (hm : m ≤ n) → 2 ≤ m →
      ∑ j ∈ Finset.range m, (if hj : j < n then irTrapWeights n x ⟨j, hj⟩ else 0) =
        if hmn : m = n then x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩
        else (x ⟨m - 1, by omega⟩ + x ⟨m, by omega⟩) / 2 - x ⟨0, by omega⟩ := by
    intro m hm hm2
    induction m, hm2 using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [dite_eq_left (by omega : 0 < n), dite_eq_left (by omega : 1 < n), irTrapWeights_zero hn]
      by_cases h2n : 2 = n
      · subst h2n
        rw [dite_eq_left rfl]
        have h1 : (⟨1, by omega⟩ : Fin 2) = ⟨2 - 1, by omega⟩ := by ext; simp
        rw [h1, irTrapWeights_last hn]
        have h2 : (⟨2 - 2, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := by ext; simp
        rw [h2]; ring
      · rw [dite_eq_right h2n, irTrapWeights_mid hn x (by omega) (by omega)]
        have h2 : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by ext; simp
        have h0 : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; simp
        have hm1 : (⟨2 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by ext; simp
        rw [h2, h0, hm1]; ring
    | succ m hm2 ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), dite_eq_left (by omega : m < n),
        dite_eq_right (by omega : m ≠ n)]
      by_cases hmn : m + 1 = n
      · rw [dite_eq_left hmn]
        have hmeq : (⟨m, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp; omega
        rw [hmeq, irTrapWeights_last hn]
        have hm1 : (⟨m - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by ext; simp; omega
        rw [hm1]; ring
      · rw [dite_eq_right hmn, irTrapWeights_mid hn x (by omega) (by omega)]
        have hm0 : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by ext; simp
        rw [hm0]; ring
  have h0 : ∑ j : Fin n, irTrapWeights n x j =
      ∑ j : Fin n, (if hj : (j : ℕ) < n then irTrapWeights n x ⟨j, hj⟩ else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.isLt, Fin.eta]
  rw [h0, Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < n then irTrapWeights n x ⟨j, hj⟩ else 0)
    n, hsum n le_rfl hn, dite_eq_left rfl]

/-- The sinc kernel matrix $A_{jk} = \frac{\sin(2\pi W (x_j - x_k))}{\pi (x_j - x_k)} =
2 W\,\mathrm{sinc}(2\pi W (x_j - x_k))$ for the generalized prolate energy quadratic form on
$[-W, W]$. -/
noncomputable def sincKernelMatrix (W : ℝ) (n : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ 2 * W * Real.sinc (2 * Real.pi * W * (x j - x k))

/-- Definitional formula for `sincKernelMatrix`. -/
theorem sincKernelMatrix_def (W : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    sincKernelMatrix W n x =
      Matrix.of fun j k ↦ 2 * W * Real.sinc (2 * Real.pi * W * (x j - x k)) := by rfl

/-- Entry formula for `sincKernelMatrix`. -/
@[simp]
theorem sincKernelMatrix_apply (W : ℝ) (n : ℕ) (x : Fin n → ℝ) (j k : Fin n) :
    sincKernelMatrix W n x j k = 2 * W * Real.sinc (2 * Real.pi * W * (x j - x k)) := by rfl

private lemma intervalIntegral_exp_neg_two_pi_I_mul (W d : ℝ) :
    ∫ ω in (-W)..W, Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (d : ℂ)) =
      (2 * W * Real.sinc (2 * Real.pi * W * d) : ℂ) := by
  by_cases hd : d = 0
  · subst hd
    simp [Complex.ofReal_zero]
    ring
  · by_cases hW : W = 0
    · subst hW; simp
    · let c : ℂ := -2 * Real.pi * Complex.I * (d : ℂ)
      have hc : c ≠ 0 := by
        simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hd]
      let F : ℝ → ℂ := fun ω ↦ Complex.exp (c * (ω : ℂ)) / c
      have hderiv : ∀ ω ∈ Set.uIcc (-W) W,
          HasDerivAt F (Complex.exp (c * (ω : ℂ))) ω := fun ω _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c ω := by
          simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
        have hexp := (Complex.hasDerivAt_exp (c * (ω : ℂ))).comp ω hlin
        simpa [F, mul_div_cancel_right₀ _ hc] using hexp.div_const c
      have heq : (fun ω : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (d : ℂ))) =
          fun ω : ℝ ↦ Complex.exp (c * (ω : ℂ)) := by
        ext ω; congr 1; dsimp [c]; ring
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      dsimp [F, c]
      rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        hW) hd)]
      have hsin : (Real.sin (2 * Real.pi * W * d) : ℂ) =
          (Complex.exp (-(2 * Real.pi * W * d : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * W * d : ℝ) * Complex.I)) * Complex.I / 2 := by
        rw [Complex.ofReal_sin, Complex.sin]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, hsin]
      have harg1 : -2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * (W : ℂ) =
          -(2 * (Real.pi : ℂ) * (W : ℂ) * (d : ℂ)) * Complex.I := by ring
      have harg2 : -2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) * ((-W : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) * (W : ℂ) * (d : ℂ)) * Complex.I := by push_cast; ring
      rw [harg1, harg2]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hW' : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW
      have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      field_simp [hpi, hW', hd', Complex.I_ne_zero]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-- Exact $L^2([-W, W])$ quadratic form identity for `weightedFourierSum`:
$\int_{-W}^W |H_\beta(\omega)|^2\,d\omega = \beta^T A \beta$ for real weights $\beta$. -/
theorem integral_norm_sq_weightedFourierSum_eq_sincKernel (W : ℝ) (n : ℕ) (x β : Fin n → ℝ) :
    ∫ ω in (-W)..W, ‖weightedFourierSum n x β ω‖ ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, β j * β k * sincKernelMatrix W n x j k := by
  have hpt : ∀ ω : ℝ, ((‖weightedFourierSum n x β ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n, (β j * β k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)) := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, weightedFourierSum_apply,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x k : ℂ)) =
        2 * Real.pi * Complex.I * (ω : ℂ) * (x k : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have hint : ∀ j k : Fin n, IntervalIntegrable (fun ω : ℝ ↦
      (β j * β k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)))
      volume (-W) W := fun j k ↦ (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_sum : ∀ j : Fin n, IntervalIntegrable (fun ω : ℝ ↦ ∑ k : Fin n,
      (β j * β k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)))
      volume (-W) W := fun j ↦ by
    have hfun : (fun ω : ℝ ↦ ∑ k : Fin n, (β j * β k : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ))) =
        ∑ k : Fin n, fun ω : ℝ ↦ (β j * β k : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)) := by
      ext ω; simp
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hint j k
  have hre : ((∫ ω in (-W)..W, ((‖weightedFourierSum n x β ω‖ ^ 2 : ℝ) : ℂ))).re =
      ∫ ω in (-W)..W, ‖weightedFourierSum n x β ω‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal]; rfl
  rw [← hre]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (f := fun j ω ↦ ∑ k : Fin n,
      (β j * β k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)))
    fun j _ ↦ hint_sum j]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun k ω ↦
      (β j * β k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)))
    fun k _ ↦ hint j k, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_two_pi_I_mul W (x j - x k)]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re,
    sincKernelMatrix_apply]

/-! ### Spectral Densities, Estimator, Aliasing Bias, and Sampling Assumptions -/

/-- A valid spectral density $S : \mathbb{R} \to \mathbb{R}$ is integrable, nonnegative, and
symmetric about the origin ($S(-\omega) = S(\omega)$). -/
def IsSpectralDensity (S : ℝ → ℝ) : Prop :=
  Integrable S ∧ (∀ ω, 0 ≤ S ω) ∧ (∀ ω, S (-ω) = S ω)

/-- Unfolding equivalence for `IsSpectralDensity`. -/
theorem isSpectralDensity_iff (S : ℝ → ℝ) :
    IsSpectralDensity S ↔ Integrable S ∧ (∀ ω, 0 ≤ S ω) ∧ (∀ ω, S (-ω) = S ω) := Iff.rfl

/-- Wiener–Khinchin covariance function
$K(h) = \int_{\mathbb{R}} e^{2\pi i \omega h} S(\omega)\,d\omega$. -/
noncomputable def spectralCovariance (S : ℝ → ℝ) (h : ℝ) : ℂ :=
  ∫ ω : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ)

/-- Definitional formula for `spectralCovariance`. -/
theorem spectralCovariance_def (S : ℝ → ℝ) (h : ℝ) :
    spectralCovariance S h =
      ∫ ω : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ) := by rfl

/-- Symmetry $S(-\omega) = S(\omega)$ forces `spectralCovariance S h` to be real-valued. -/
theorem spectralCovariance_im_eq_zero {S : ℝ → ℝ} (hS : IsSpectralDensity S) (h : ℝ) :
    (spectralCovariance S h).im = 0 := by
  rw [spectralCovariance_def]
  have hint : Integrable
      (fun ω : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ)) := by
    refine hS.1.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hS.1.ofReal.aestronglyMeasurable) ?_
    refine .of_forall fun ω ↦ ?_
    rw [norm_mul, show (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (h : ℂ)) =
        ((2 * Real.pi * ω * h : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  change Complex.imCLM
    (∫ ω : ℝ, Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ)) = 0
  rw [← Complex.imCLM.integral_comp_comm hint]
  simp_rw [Complex.imCLM_apply]
  have hodd : ∀ ω : ℝ,
      (Complex.exp (2 * Real.pi * Complex.I * ((-ω : ℝ) : ℂ) * (h : ℂ)) * (S (-ω) : ℂ)).im =
      -(Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ)).im := by
    intro ω
    rw [hS.2.2 ω]
    have hexp : ∀ u : ℝ,
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (h : ℂ)) * (S ω : ℂ)).im =
        Real.sin (2 * Real.pi * u * h) * S ω := fun u ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (h : ℂ) =
          ((2 * Real.pi * u * h : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
    rw [hexp (-ω), hexp ω, show 2 * Real.pi * (-ω) * h = -(2 * Real.pi * ω * h) by ring,
      Real.sin_neg, neg_mul]
  have hneg := integral_neg_eq_self (μ := volume) (fun ω : ℝ ↦
    (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ)) * (S ω : ℂ)).im)
  simp_rw [hodd, integral_neg] at hneg
  linarith

/-- Nonparametric weighted spectral density estimator
$\hat{S}(\xi) = \left|\sum_{j=1}^n e^{-2\pi i \xi x_j} \alpha_j y_j\right|^2$. -/
noncomputable def spectralEstimator (n : ℕ) (x α y : Fin n → ℝ) (ξ : ℝ) : ℝ :=
  ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x j : ℂ)) *
    (α j : ℂ) * (y j : ℂ)‖ ^ 2

/-- Definitional formula for `spectralEstimator`. -/
theorem spectralEstimator_def (n : ℕ) (x α y : Fin n → ℝ) (ξ : ℝ) :
    spectralEstimator n x α y ξ =
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x j : ℂ)) *
        (α j : ℂ) * (y j : ℂ)‖ ^ 2 := by rfl

/-- Uncontrolled frequency band
$E_{\Omega, \xi} = \mathbb{R} \setminus [-\Omega + \xi, \Omega + \xi]$. -/
def uncontrolledBand (Ω ξ : ℝ) : Set ℝ :=
  (Set.Icc (-Ω + ξ) (Ω + ξ))ᶜ

/-- Definitional formula for `uncontrolledBand`. -/
theorem uncontrolledBand_def (Ω ξ : ℝ) :
    uncontrolledBand Ω ξ = (Set.Icc (-Ω + ξ) (Ω + ξ))ᶜ := by rfl

/-- Membership characterization for `uncontrolledBand`. -/
@[simp]
theorem mem_uncontrolledBand_iff (Ω ξ ω : ℝ) :
    ω ∈ uncontrolledBand Ω ξ ↔ ω < -Ω + ξ ∨ Ω + ξ < ω := by
  rw [uncontrolledBand_def, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le]

/-- Measurability of `uncontrolledBand`. -/
theorem measurableSet_uncontrolledBand (Ω ξ : ℝ) : MeasurableSet (uncontrolledBand Ω ξ) :=
  measurableSet_Icc.compl

/-- Aliasing bias
$\varepsilon(\xi) = \int_{E_{\Omega,\xi}} |H_\alpha(\omega - \xi)|^2 S(\omega)\,d\omega$. -/
noncomputable def aliasingBias (n : ℕ) (x α : Fin n → ℝ) (S : ℝ → ℝ) (Ω ξ : ℝ) : ℝ :=
  ∫ ω in uncontrolledBand Ω ξ, ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω

/-- Definitional formula for `aliasingBias`. -/
theorem aliasingBias_def (n : ℕ) (x α : Fin n → ℝ) (S : ℝ → ℝ) (Ω ξ : ℝ) :
    aliasingBias n x α S Ω ξ =
      ∫ ω in uncontrolledBand Ω ξ, ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω := by rfl

/-- Nonnegativity of `aliasingBias` for any valid spectral density. -/
theorem aliasingBias_nonneg {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ) (x α : Fin n → ℝ)
    (Ω ξ : ℝ) : 0 ≤ aliasingBias n x α S Ω ξ :=
  MeasureTheory.setIntegral_nonneg (measurableSet_uncontrolledBand Ω ξ) fun ω _ ↦
    mul_nonneg (sq_nonneg _) (hS.2.1 ω)

/-- Deterministic $\ell^1$ bound on `aliasingBias`:
$\varepsilon(\xi) \le \|\alpha\|_1^2 \int_{E_{\Omega,\xi}} S(\omega)\,d\omega$. -/
theorem aliasingBias_le_norm_one_sq {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ)
    (x α : Fin n → ℝ) (Ω ξ : ℝ) :
    aliasingBias n x α S Ω ξ ≤
      (∑ j : Fin n, |α j|) ^ 2 * ∫ ω in uncontrolledBand Ω ξ, S ω := by
  rw [aliasingBias_def, ← MeasureTheory.integral_const_mul]
  have hint_rhs : IntegrableOn (fun ω ↦ (∑ j : Fin n, |α j|) ^ 2 * S ω)
      (uncontrolledBand Ω ξ) := (hS.1.const_mul _).integrableOn
  have hpt : ∀ ω ∈ uncontrolledBand Ω ξ,
      ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω ≤ (∑ j : Fin n, |α j|) ^ 2 * S ω :=
    fun ω _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedFourierSum_le n x α (ω - ξ)) 2)
      (hS.2.1 ω)
  have hint_lhs : IntegrableOn (fun ω ↦ ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω)
      (uncontrolledBand Ω ξ) := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω)
        (volume.restrict (uncontrolledBand Ω ξ)) := by
      have hc : Continuous (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2) := by
        simp_rw [weightedFourierSum_apply]; fun_prop
      exact hc.aestronglyMeasurable.mul hS.1.aestronglyMeasurable.restrict
    refine hint_rhs.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_uncontrolledBand Ω ξ)] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hS.2.1 ω))]
    exact hpt ω hω
  exact MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs
    (measurableSet_uncontrolledBand Ω ξ) hpt

/-- Convolution identity for the expected spectral estimator
$\mathbb{E}[\hat{S}(\xi)] = \int_{\mathbb{R}} |H_\alpha(\xi - \omega)|^2 S(\omega)\,d\omega$
under Wiener–Khinchin covariance. -/
theorem expectation_spectralEstimator_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ) (x α : Fin n → ℝ) (Y : ℝ → Ω₀ → ℝ)
    (hY_lp : ∀ j : Fin n, MemLp (Y (x j)) 2 P)
    (hcov : ∀ u v : ℝ, ∫ ω₀ : Ω₀, Y u ω₀ * Y v ω₀ ∂P = (spectralCovariance S (u - v)).re)
    (ξ : ℝ) :
    ∫ ω₀ : Ω₀, spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ ∂P =
      ∫ ω : ℝ, ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω := by
  have hint_prod (j k : Fin n) : Integrable (fun ω₀ : Ω₀ ↦ Y (x j) ω₀ * Y (x k) ω₀) P :=
    (hY_lp j).integrable_mul (hY_lp k)
  have hpt_ω₀ (ω₀ : Ω₀) :
      (spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ : ℂ) =
        ∑ j : Fin n, ∑ k : Fin n,
          (α j * α k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
            ((Y (x j) ω₀ * Y (x k) ω₀ : ℝ) : ℂ) := by
    rw [spectralEstimator_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x k : ℂ)) =
        2 * Real.pi * Complex.I * (ξ : ℂ) * (x k : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x j : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x k : ℂ)) * (α k : ℂ) *
            (Y (x k) ω₀ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x j : ℂ)) * (α j : ℂ) *
            (Y (x j) ω₀ : ℂ))
        = (α j * α k : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x k : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x j : ℂ))) *
            ((Y (x j) ω₀ * Y (x k) ω₀ : ℝ) : ℂ) := by push_cast; ring
      _ = (α j * α k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
            ((Y (x j) ω₀ * Y (x k) ω₀ : ℝ) : ℂ) := by rw [hexp]
  have hcovC (j k : Fin n) :
      ((∫ ω₀ : Ω₀, Y (x j) ω₀ * Y (x k) ω₀ ∂P : ℝ) : ℂ) = spectralCovariance S (x j - x k) := by
    rw [hcov (x j) (x k)]
    exact Complex.ext rfl (spectralCovariance_im_eq_zero hS (x j - x k)).symm
  have hlhs : ((∫ ω₀ : Ω₀, spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ ∂P : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n,
        (α j * α k : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
          spectralCovariance S (x j - x k) := by
    have hco : (∫ ω₀ : Ω₀, (spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ : ℂ) ∂P) =
        ((∫ ω₀ : Ω₀, spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ ∂P : ℝ) : ℂ) := by
      convert (integral_ofReal (𝕜 := ℂ) (μ := P)
        (f := fun ω₀ ↦ spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ))
    rw [← hco]
    simp_rw [hpt_ω₀]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hint_prod j k).ofReal.const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_prod j k).ofReal.const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hco2 : (∫ ω₀ : Ω₀, ((Y (x j) ω₀ * Y (x k) ω₀ : ℝ) : ℂ) ∂P) =
        ((∫ ω₀ : Ω₀, Y (x j) ω₀ * Y (x k) ω₀ ∂P : ℝ) : ℂ) := by
      convert (integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun ω₀ ↦ Y (x j) ω₀ * Y (x k) ω₀))
    rw [hco2, hcovC j k]
  have hintS (j k : Fin n) : Integrable (fun ω : ℝ ↦
      (α j * α k : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) *
        (S ω : ℂ)) := by
    refine (hS.1.norm.const_mul |α j * α k|).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hS.1.ofReal.aestronglyMeasurable) ?_
    refine .of_forall fun ω ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
      show (-2 * (Real.pi : ℂ) * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) =
        ((-2 * Real.pi * (ξ - ω) * (x j - x k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpt_ω (ω : ℝ) :
      ((‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω : ℝ) : ℂ) =
        ∑ j : Fin n, ∑ k : Fin n,
          (α j * α k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) *
            (S ω : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, weightedFourierSum_apply, map_sum, Finset.sum_mul,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * ((ξ - ω : ℝ) : ℂ) *
        (x k : ℂ)) = 2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x k : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x j : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((α k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x k : ℂ))) *
          ((α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x j : ℂ))) *
          (S ω : ℂ)
        = (α j * α k : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x k : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * (x j : ℂ))) *
            (S ω : ℂ) := by push_cast; ring
      _ = (α j * α k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) *
            (S ω : ℂ) := by rw [hexp]
  have hrhs : ((∫ ω : ℝ, ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n,
        (α j * α k : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
          spectralCovariance S (x j - x k) := by
    have hco : (∫ ω : ℝ, ((‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω : ℝ) : ℂ)) =
        ((∫ ω : ℝ, ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω : ℝ) : ℂ) := by
      convert (integral_ofReal (𝕜 := ℂ) (μ := volume)
        (f := fun ω ↦ ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω))
    rw [← hco]
    simp_rw [hpt_ω]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hintS j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hintS j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [spectralCovariance_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (α j * α k : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ξ - ω : ℝ) : ℂ) * ((x j - x k : ℝ) : ℂ)) *
          (S ω : ℂ)
        = (α j * α k : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ))) *
            (S ω : ℂ) := by rw [hexp]
      _ = (α j * α k : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((x j - x k : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * ((x j - x k : ℝ) : ℂ)) *
              (S ω : ℂ)) := by ring
  exact Complex.ofReal_injective (hlhs.trans hrhs.symm)

/-! ### Symmetric Sampling Densities and Characteristic Functions -/

/-- Assumption `(A2)`: $p : \mathbb{R} \to \mathbb{R}$ is an even probability density supported
on $[-a, a]$. -/
def IsSymmetricSamplingPDF (p : ℝ → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ Integrable p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x : ℝ, p x = 1) ∧
    (∀ x, p (-x) = p x) ∧ (∀ x, x ∉ Set.Icc (-a) a → p x = 0)

/-- Unfolding equivalence for `IsSymmetricSamplingPDF`. -/
theorem isSymmetricSamplingPDF_iff (p : ℝ → ℝ) (a : ℝ) :
    IsSymmetricSamplingPDF p a ↔
      0 ≤ a ∧ Integrable p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x : ℝ, p x = 1) ∧
        (∀ x, p (-x) = p x) ∧ (∀ x, x ∉ Set.Icc (-a) a → p x = 0) := Iff.rfl

/-- Real-valued characteristic function $\varphi(t) = \int_{\mathbb{R}} \cos(2\pi t x) p(x)\,dx$
associated with a symmetric sampling density $p$. -/
noncomputable def samplingCharFun (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.cos (2 * Real.pi * t * x) * p x

/-- Definitional formula for `samplingCharFun`. -/
theorem samplingCharFun_def (p : ℝ → ℝ) (t : ℝ) :
    samplingCharFun p t = ∫ x : ℝ, Real.cos (2 * Real.pi * t * x) * p x := by rfl

/-- Value at zero: $\varphi(0) = 1$ for any symmetric sampling PDF. -/
theorem samplingCharFun_zero {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a) :
    samplingCharFun p 0 = 1 := by
  simpa [samplingCharFun_def] using hp.2.2.2.1

/-- Evenness $\varphi(-t) = \varphi(t)$ of `samplingCharFun`. -/
@[simp]
theorem samplingCharFun_neg (p : ℝ → ℝ) (t : ℝ) :
    samplingCharFun p (-t) = samplingCharFun p t := by
  simp only [samplingCharFun_def, mul_neg, neg_mul, Real.cos_neg]

/-- Uniform bound $|\varphi(t)| \le 1$ for any symmetric sampling PDF. -/
theorem abs_samplingCharFun_le_one {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    (t : ℝ) : |samplingCharFun p t| ≤ 1 := by
  rw [samplingCharFun_def, ← hp.2.2.2.1]
  have hint : Integrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * t * x) * p x) := by
    refine hp.2.1.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hp.2.1.aestronglyMeasurable) ?_
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  refine MeasureTheory.integral_mono hint.abs hp.2.1 fun x ↦ ?_
  rw [abs_mul, abs_of_nonneg (hp.2.2.1 x)]
  exact mul_le_of_le_one_left (hp.2.2.1 x) (Real.abs_cos_le_one _)

/-- Complex characteristic function identity $\int_{\mathbb{R}} e^{2\pi i t x} p(x)\,dx =
\varphi(t)$ for any symmetric sampling PDF $p$. -/
theorem samplingCharFun_eq_integral_exp {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    (t : ℝ) :
    ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ) =
      (samplingCharFun p t : ℂ) := by
  have hint : Integrable (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)) := by
    refine hp.2.1.norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hp.2.1.ofReal.aestronglyMeasurable) ?_
    refine .of_forall fun x ↦ ?_
    rw [norm_mul, show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ)) =
        ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have him_zero :
      (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)).im = 0 := by
    change Complex.imCLM
      (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)) = 0
    rw [← Complex.imCLM.integral_comp_comm hint]
    simp_rw [Complex.imCLM_apply]
    have hodd : ∀ x : ℝ,
        (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((-x : ℝ) : ℂ)) * (p (-x) : ℂ)).im =
        -(Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)).im := by
      intro x
      rw [hp.2.2.2.2.1 x]
      have hexp : ∀ u : ℝ,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (u : ℂ)) * (p x : ℂ)).im =
          Real.sin (2 * Real.pi * t * u) * p x := fun u ↦ by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (u : ℂ) =
            ((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
          Complex.exp_ofReal_mul_I_im]
      rw [hexp (-x), hexp x, mul_neg, Real.sin_neg, neg_mul]
    have hneg := integral_neg_eq_self (μ := volume) (fun x : ℝ ↦
      (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)).im)
    simp_rw [hodd, integral_neg] at hneg
    linarith
  have hre :
      (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)).re =
      samplingCharFun p t := by
    change Complex.reCLM
      (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ)) =
      samplingCharFun p t
    rw [← Complex.reCLM.integral_comp_comm hint, samplingCharFun_def]
    simp_rw [Complex.reCLM_apply]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ) =
        ((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  exact Complex.ext hre him_zero

/-- Riemann–Lebesgue decay of the characteristic function:
$\varphi(t) \to 0$ as $|t| \to \infty$. -/
theorem tendsto_samplingCharFun_cocompact {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) :
    Tendsto (samplingCharFun p) (cocompact ℝ) (𝓝 0) := by
  have hrl : Tendsto (fun t : ℝ ↦ (𝓕 (fun x : ℝ ↦ (p x : ℂ)) t).re) (cocompact ℝ) (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp (Real.zero_at_infty_fourier (fun x : ℝ ↦ (p x : ℂ)))
  refine hrl.congr fun t ↦ ?_
  have hfourier : 𝓕 (fun x : ℝ ↦ (p x : ℂ)) t =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ) := by
    rw [Real.fourier_real_eq]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 2; push_cast; ring
  have hexp_eq :
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) * (p x : ℂ) =
      (samplingCharFun p (-t) : ℂ) := by
    have := samplingCharFun_eq_integral_exp hp (-t)
    simpa [mul_neg, neg_mul] using this
  rw [hfourier, hexp_eq, Complex.ofReal_re, samplingCharFun_neg]

end Papers.arxiv_2503_00492
