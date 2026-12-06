module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Rectangular Contour Residue Formula and Weight Asymptotics for Shifted Zeta Zeros

This module formalizes the complex-analytic contour infrastructure for the shifted zeta-zero
exponential sum $\mathcal{I}(x, y, \tau)$ (`arXiv:2505.14228v1`, Section 3): the holomorphic
exponential weight $(i(1/2 - s))^{-i\tau}$ on the upper half-plane and its Taylor–exponential
approximation, the functional-equation logarithmic derivative $\Delta'/\Delta(s)$ and its Stirling
asymptotic $-\log(t/(2\pi)) + O(1/t)$, the left-vertical oscillatory mode integral
$\mathcal{L}(n)$, and the Cauchy–residue rectangular boundary decomposition on
$[-\eta, 3/2] \times [x', y']$.

## Main declarations

* `Papers.arxiv_2505_14228.leftVerticalModeIntegral`: the $n$-th oscillatory mode integral
  $\int_x^y e^{d \tau / t} \mathrm{e}((t \log n - \tau \log t)/(2\pi))\,dt$ arising along the
  left vertical contour line $\mathrm{Re}\,s = -\eta$ with $d = 1/2 + \eta$.
* `Papers.arxiv_2505_14228.contourWeight`,
  `Papers.arxiv_2505_14228.differentiableOn_contourWeight`,
  `Papers.arxiv_2505_14228.contourWeight_half_add`,
  `Papers.arxiv_2505_14228.norm_contourWeight_le_of_le_half`,
  `Papers.arxiv_2505_14228.norm_contourWeight_le_one_of_half_le`,
  `Papers.arxiv_2505_14228.norm_contourWeight_sub_approx_le`: the contour weight
  $(i(1/2 - s))^{-i\tau}$, its holomorphy on $\{\mathrm{Im}\,s > 0\}$, its value $t^{-i\tau}$ on
  the critical line, and its pointwise modulus and asymptotic bounds.
* `Papers.arxiv_2505_14228.zetaDeltaLogDeriv`,
  `Papers.arxiv_2505_14228.differentiableOn_zetaDeltaLogDeriv`,
  `Papers.arxiv_2505_14228.logDeriv_riemannZeta_eq_zetaDeltaLogDeriv_sub`,
  `Papers.arxiv_2505_14228.exists_norm_zetaDeltaLogDeriv_sub_log_le`: the logarithmic derivative
  $\Delta'/\Delta(s) = -\Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}}(1-s) -
  \Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}}(s)$, the functional-equation identity
  $\zeta'/\zeta(s) = \Delta'/\Delta(s) - \zeta'/\zeta(1-s)$, and its Stirling approximation.
* `Papers.arxiv_2505_14228.shiftedZetaZeroSum_eq_rect_integral`: rectangular Cauchy–residue
  identity expressing `shiftedZetaZeroSum x' y' τ` as the four-edge contour integral on
  $[-\eta, 3/2] \times [x', y']$.

## Source correspondence

- `arXiv_version.tex`, Section 3 (`arXiv:2505.14228v1`):
  - Rectangular residue identity (Eq. (9), lines 254–266): `contourWeight`,
    `shiftedZetaZeroSum_eq_rect_integral`.
  - Exponential weight expansion (Eq. (10), lines 268–275):
    `differentiableOn_contourWeight`, `contourWeight_half_add`,
    `norm_contourWeight_le_of_le_half`, `norm_contourWeight_le_one_of_half_le`,
    `norm_contourWeight_sub_approx_le`.
  - Functional equation and Stirling bound for $\Delta'/\Delta$ (Eq. (14), lines 302–321):
    `zetaDeltaLogDeriv`, `differentiableOn_zetaDeltaLogDeriv`,
    `logDeriv_riemannZeta_eq_zetaDeltaLogDeriv_sub`, `exists_norm_zetaDeltaLogDeriv_sub_log_le`.
  - Left-vertical mode integral (Eq. (16), lines 333–340): `leftVerticalModeIntegral`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Left-Vertical Oscillatory Mode Integral and Exponential Weight Estimates -/

/-- The $n$-th oscillatory mode integral
$\int_x^y e^{d \tau / t} \mathrm{e}\!\left(\frac{t \log n - \tau \log t}{2\pi}\right)\,dt$
appearing on the left vertical contour $\mathrm{Re}\,s = -\eta$ with $d = 1/2 + \eta$. -/
noncomputable def leftVerticalModeIntegral (x y d τ : ℝ) (n : ℕ) : ℂ :=
  ∫ t in x..y,
    (Real.exp (d * τ / t) : ℂ) * stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π))

/-- Defining formula for `leftVerticalModeIntegral`. -/
theorem leftVerticalModeIntegral_def (x y d τ : ℝ) (n : ℕ) :
    leftVerticalModeIntegral x y d τ n =
      ∫ t in x..y,
        (Real.exp (d * τ / t) : ℂ) *
          stdExp ((t * Real.log (n : ℝ) - τ * Real.log t) / (2 * π)) := by rfl

/-- Complex exponential contour weight $(i(1/2 - s))^{-i\tau}$ analytic on the upper half-plane
$\{\mathrm{Im}\,s > 0\}$. -/
noncomputable def contourWeight (τ : ℝ) (s : ℂ) : ℂ :=
  (I * ((1 / 2 : ℂ) - s)) ^ (-(τ : ℂ) * I)

/-- Defining formula for `contourWeight`. -/
theorem contourWeight_def (τ : ℝ) (s : ℂ) :
    contourWeight τ s = (I * ((1 / 2 : ℂ) - s)) ^ (-(τ : ℂ) * I) := by rfl

/-- Logarithmic derivative $\Delta'/\Delta(s) = -\Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}}(1 - s) -
\Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}}(s)$ of the functional-equation factor $\Delta(s)$ in
$\zeta(s) = \Delta(s)\zeta(1 - s)$. -/
noncomputable def zetaDeltaLogDeriv (s : ℂ) : ℂ :=
  -logDeriv Gammaℝ (1 - s) - logDeriv Gammaℝ s

/-- Defining formula for `zetaDeltaLogDeriv`. -/
theorem zetaDeltaLogDeriv_def (s : ℂ) :
    zetaDeltaLogDeriv s = -logDeriv Gammaℝ (1 - s) - logDeriv Gammaℝ s := by rfl

private lemma contourWeight_eq_exp_log (τ : ℝ) {s : ℂ} (hs : 0 < s.im) :
    contourWeight τ s =
      Complex.exp (-(τ : ℂ) * I * Complex.log ((s.im : ℂ) + ((1 / 2 - s.re : ℝ) : ℂ) * I)) := by
  have h1 : I * ((1 / 2 : ℂ) - s) = (s.im : ℂ) + ((1 / 2 - s.re : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [sub_eq_add_neg, add_comm]
  have hne : I * ((1 / 2 : ℂ) - s) ≠ 0 := by
    intro h0; have := congrArg Complex.re (h1.symm.trans h0); simp at this; linarith
  rw [contourWeight, cpow_def_of_ne_zero hne, h1]; ring_nf

/-- The contour weight `contourWeight τ` is complex differentiable on the upper half-plane
`{s : ℂ | 0 < s.im}`. -/
theorem differentiableOn_contourWeight (τ : ℝ) :
    DifferentiableOn ℂ (contourWeight τ) {s : ℂ | 0 < s.im} := by
  intro s hs
  have hs' : 0 < s.im := hs
  have hre : 0 < (I * ((1 / 2 : ℂ) - s)).re := by simp [hs']
  have hslit : I * ((1 / 2 : ℂ) - s) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ I * ((1 / 2 : ℂ) - z)) s := by fun_prop
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.log (I * ((1 / 2 : ℂ) - z)) * (-(τ : ℂ) * I)) s :=
    (h1.clog hslit).mul_const _
  have hfeq : contourWeight τ =ᶠ[𝓝 s]
      fun z : ℂ ↦ Complex.exp (Complex.log (I * ((1 / 2 : ℂ) - z)) * (-(τ : ℂ) * I)) := by
    have hop : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hop.mem_nhds hs'] with z hz
    have hne : I * ((1 / 2 : ℂ) - z) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [contourWeight, cpow_def_of_ne_zero hne]
  exact (h2.cexp.congr_of_eventuallyEq hfeq).differentiableWithinAt

/-- On the critical line $s = 1/2 + i t$, `contourWeight τ (1/2 + i t)` simplifies to
$t^{-i\tau}$. -/
theorem contourWeight_half_add (t τ : ℝ) :
    contourWeight τ ((1 / 2 : ℂ) + (t : ℂ) * I) = (t : ℂ) ^ (-(τ : ℂ) * I) := by
  have h1 : I * ((1 / 2 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * I)) = (t : ℂ) := by
    apply Complex.ext <;> simp
  rw [contourWeight, h1]

private lemma arg_le_im_div_re_of_pos {z : ℂ} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    z.arg ≤ z.im / z.re := by
  have hlt : z.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him
  have htan : z.arg ≤ Real.tan z.arg := by
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0, Real.tan_zero]
    · have hderiv : ∀ x ∈ Set.Icc 0 z.arg, HasDerivAt Real.tan ((Real.cos x)⁻¹ ^ 2) x :=
        fun x hx ↦ by
          have h1 : -(π / 2) < x := by linarith [hx.1, Real.pi_pos]
          have h2 : x < π / 2 := lt_of_le_of_lt hx.2 hlt
          exact (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne').congr_deriv
            (by simp [one_div, inv_pow])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tan
        (fun x ↦ (Real.cos x)⁻¹ ^ 2) hpos
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
      have hc_cos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hc.1, Real.pi_pos], lt_trans hc.2 hlt⟩
      have hsq_ge : 1 ≤ (Real.cos c)⁻¹ ^ 2 := by
        have hinv : 1 ≤ (Real.cos c)⁻¹ := (one_le_inv₀ hc_cos).mpr (Real.cos_le_one c)
        nlinarith
      rw [Real.tan_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hslope
      nlinarith
  rwa [Complex.tan_arg] at htan

/-- For `t > 0`, `σ ≤ 1/2`, and `0 ≤ τ`, `‖contourWeight τ (σ + i t)‖ ≤ exp ((1/2 - σ) * τ / t)`. -/
theorem norm_contourWeight_le_of_le_half {σ t τ : ℝ} (ht : 0 < t) (hσ : σ ≤ 1 / 2)
    (hτ : 0 ≤ τ) :
    ‖contourWeight τ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp ((1 / 2 - σ) * τ / t) := by
  have hpos : 0 < ((σ : ℂ) + (t : ℂ) * I).im := by simp [ht]
  set z : ℂ := (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I
  have hcw : contourWeight τ ((σ : ℂ) + (t : ℂ) * I) =
      Complex.exp (-(τ : ℂ) * I * Complex.log z) := by
    rw [contourWeight_eq_exp_log τ hpos]
    simp [z]
  have harg : z.arg ≤ (1 / 2 - σ) / t := by
    have h1 := arg_le_im_div_re_of_pos (z := z) (by simp [z, ht]) (by simp [z]; linarith)
    simpa [z] using h1
  have hre_eq : (-(τ : ℂ) * I * Complex.log z).re = τ * z.arg := by
    simp [Complex.log_im]
  rw [hcw, Complex.norm_exp, hre_eq, Real.exp_le_exp]
  calc τ * z.arg ≤ τ * ((1 / 2 - σ) / t) := mul_le_mul_of_nonneg_left harg hτ
    _ = (1 / 2 - σ) * τ / t := by ring

/-- For `t > 0`, `1/2 ≤ σ`, and `0 ≤ τ`, `‖contourWeight τ (σ + i t)‖ ≤ 1`. -/
theorem norm_contourWeight_le_one_of_half_le {σ t τ : ℝ} (ht : 0 < t) (hσ : 1 / 2 ≤ σ)
    (hτ : 0 ≤ τ) :
    ‖contourWeight τ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
  have hpos : 0 < ((σ : ℂ) + (t : ℂ) * I).im := by simp [ht]
  set z : ℂ := (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I
  have hcw : contourWeight τ ((σ : ℂ) + (t : ℂ) * I) =
      Complex.exp (-(τ : ℂ) * I * Complex.log z) := by
    rw [contourWeight_eq_exp_log τ hpos]
    simp [z]
  have harg_np : z.arg ≤ 0 := by
    by_cases heq : σ = 1 / 2
    · subst heq; simp [z, Complex.arg_ofReal_of_nonneg ht.le]
    · exact (Complex.arg_neg_iff.mpr
        (by simp [z]; linarith [lt_of_le_of_ne hσ (Ne.symm heq)])).le
  have hre_eq : (-(τ : ℂ) * I * Complex.log z).re = τ * z.arg := by
    simp [Complex.log_im]
  rw [hcw, Complex.norm_exp, hre_eq, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hτ harg_np

private lemma arg_one_add_ofReal_mul_I (u : ℝ) :
    ((1 : ℂ) + (u : ℂ) * I).arg = Real.arctan u := by
  set θ : ℝ := Real.arctan u
  have hθ : θ ∈ Set.Ioo (-(π / 2)) (π / 2) := Real.arctan_mem_Ioo u
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have htan : Real.sin θ / Real.cos θ = u := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan u
  have hrepr : (1 : ℂ) + (u : ℂ) * I =
      ((Real.cos θ)⁻¹ : ℝ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    have hu : (u : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) := by exact_mod_cast htan.symm
    have hc0 : Complex.cos (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]; exact ofReal_ne_zero.mpr hcos.ne'
    rw [hu, ofReal_inv, Complex.ofReal_cos, Complex.ofReal_sin]; field_simp [hc0]
  have hθ_ioo : θ ∈ Set.Ioo (-π) π :=
    Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ
  rw [hrepr]
  exact Complex.arg_mul_cos_add_sin_mul_I (inv_pos.mpr hcos) (Set.Ioo_subset_Ioc_self hθ_ioo)

private lemma norm_log_one_add_mul_I_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.log ((1 : ℂ) + (u : ℂ) * I) - (u : ℂ) * I‖ ≤ (3 / 2) * u ^ 2 := by
  set z : ℂ := (1 : ℂ) + (u : ℂ) * I
  have hnsq : ‖z‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
  have hre_bd : |(Complex.log z - (u : ℂ) * I).re| ≤ u ^ 2 / 2 := by
    have hre : (Complex.log z - (u : ℂ) * I).re = (1 / 2) * Real.log (1 + u ^ 2) := by
      simp only [sub_re, Complex.log_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, sub_zero]
      have hnorm : ‖z‖ = Real.sqrt (1 + u ^ 2) := by
        rw [← hnsq, Real.sqrt_sq (norm_nonneg z)]
      rw [hnorm, Real.log_sqrt (by positivity)]; ring
    have hlog_nn : 0 ≤ Real.log (1 + u ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg u])
    rw [hre, abs_of_nonneg (mul_nonneg (by norm_num) hlog_nn)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2)]
  have him_bd : |(Complex.log z - (u : ℂ) * I).im| ≤ u ^ 2 := by
    have him : (Complex.log z - (u : ℂ) * I).im = Real.arctan u - u := by
      simp [z, Complex.log_im, arg_one_add_ofReal_mul_I]
    rw [him]
    have hderiv : ∀ x ∈ Set.Icc (-|u|) |u|,
        HasDerivAt (fun t : ℝ ↦ Real.arctan t - t) ((1 + x ^ 2)⁻¹ - 1) x := fun x _ ↦
      ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hbound : ∀ x ∈ Set.Icc (-|u|) |u|, ‖(1 + x ^ 2)⁻¹ - 1‖ ≤ |u| := fun x hx ↦ by
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hinv1 : (1 + x ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr (by nlinarith [sq_nonneg x])
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      have h1 : 1 - (1 + x ^ 2)⁻¹ ≤ x ^ 2 := by
        have heq : 1 - (1 + x ^ 2)⁻¹ = x ^ 2 / (1 + x ^ 2) := by field_simp [hpos.ne']; ring
        rw [heq]
        exact div_le_self (sq_nonneg x) (by nlinarith [sq_nonneg x])
      have hx2 : x ^ 2 ≤ |u| ^ 2 := sq_le_sq.mpr (by rw [abs_abs]; exact abs_le.mpr hx)
      nlinarith [abs_nonneg u, sq_abs u]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hbound (convex_Icc (-|u|) |u|)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩)
      (Set.mem_Icc.mpr ⟨neg_abs_le u, le_abs_self u⟩)
    simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs] at hmvt
    nlinarith [sq_abs u]
  calc ‖Complex.log z - (u : ℂ) * I‖
      ≤ |(Complex.log z - (u : ℂ) * I).re| + |(Complex.log z - (u : ℂ) * I).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ u ^ 2 / 2 + u ^ 2 := add_le_add hre_bd him_bd
    _ = (3 / 2) * u ^ 2 := by ring

/-- Asymptotic approximation of `contourWeight τ (σ + i t)` by
`exp ((1/2 - σ) * τ / t) * stdExp (-(τ * log t) / (2 * π))` for `2 ≤ t`, `0 ≤ τ`,
`|1 / 2 - σ| ≤ 3 / 2`, and `4 * τ ≤ t ^ 2`. -/
theorem norm_contourWeight_sub_approx_le {σ t τ : ℝ} (ht2 : 2 ≤ t) (hτ : 0 ≤ τ)
    (hσ : |1 / 2 - σ| ≤ 3 / 2) (hτt : 4 * τ ≤ t ^ 2) :
    ‖contourWeight τ ((σ : ℂ) + (t : ℂ) * I) -
        (Real.exp ((1 / 2 - σ) * τ / t) : ℂ) * stdExp (-(τ * Real.log t) / (2 * π))‖ ≤
      7 * Real.exp ((1 / 2 - σ) * τ / t) * (τ / t ^ 2) := by
  have ht : 0 < t := by linarith
  have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  set u : ℝ := (1 / 2 - σ) / t
  have hu_abs : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    linarith
  have hlog_split : Complex.log ((t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I) =
      (Real.log t : ℂ) + Complex.log ((1 : ℂ) + (u : ℂ) * I) := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hw0 : (1 : ℂ) + (u : ℂ) * I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hmul : (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I =
        (t : ℝ) * ((1 : ℂ) + (u : ℂ) * I) := by
      simp only [u, ofReal_div]; field_simp [ht0]
    rw [hmul, Complex.log_ofReal_mul ht hw0]
  set z₀ : ℂ := ((1 / 2 - σ) * τ / t : ℝ) - (τ * Real.log t : ℝ) * I
  set R : ℂ := -(τ : ℂ) * I * (Complex.log ((1 : ℂ) + (u : ℂ) * I) - (u : ℂ) * I)
  have hexp_eq : contourWeight τ ((σ : ℂ) + (t : ℂ) * I) = Complex.exp (z₀ + R) := by
    rw [contourWeight_eq_exp_log τ (by simp [ht]), him, hre, hlog_split]
    congr 1
    dsimp [z₀, R, u]
    push_cast
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp [ht0]
    linear_combination -((τ : ℂ) * (1 - 2 * (σ : ℂ)) * Complex.I_sq)
  have hmain_eq : (Real.exp ((1 / 2 - σ) * τ / t) : ℂ) *
      stdExp (-(τ * Real.log t) / (2 * π)) = Complex.exp z₀ := by
    rw [stdExp_def, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [z₀]
    push_cast
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hpi0]
    ring
  have hR_le : ‖R‖ ≤ (27 / 8) * (τ / t ^ 2) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ,
      norm_I, mul_one]
    have hu_sq : u ^ 2 ≤ (9 / 4) / t ^ 2 := by
      have hnum : (1 / 2 - σ) ^ 2 ≤ 9 / 4 := by
        have := abs_le.mp hσ; nlinarith
      dsimp [u]; rw [div_pow]; exact div_le_div_of_nonneg_right hnum (sq_nonneg t)
    calc τ * ‖Complex.log ((1 : ℂ) + (u : ℂ) * I) - (u : ℂ) * I‖
        ≤ τ * ((3 / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_log_one_add_mul_I_sub_le hu_abs) hτ
      _ ≤ τ * ((3 / 2) * ((9 / 4) / t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq (by norm_num)) hτ
      _ = (27 / 8) * (τ / t ^ 2) := by ring
  have hR1 : ‖R‖ ≤ 1 := by
    have hdiv : τ / t ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
    linarith
  rw [hexp_eq, hmain_eq, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp]
  have hz₀_re : z₀.re = (1 / 2 - σ) * τ / t := by simp [z₀]
  rw [hz₀_re]
  calc Real.exp ((1 / 2 - σ) * τ / t) * ‖Complex.exp R - 1‖
      ≤ Real.exp ((1 / 2 - σ) * τ / t) * (2 * ‖R‖) :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hR1) (Real.exp_pos _).le
    _ ≤ Real.exp ((1 / 2 - σ) * τ / t) * (7 * (τ / t ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [div_nonneg hτ (sq_nonneg t)]) (Real.exp_pos _).le
    _ = 7 * Real.exp ((1 / 2 - σ) * τ / t) * (τ / t ^ 2) := by ring

/-! ### 2. Functional Equation for `ζ'/ζ` and Stirling Asymptotic for `Δ'/Δ` -/

/-- `zetaDeltaLogDeriv` is complex differentiable on the upper half-plane `{s : ℂ | 0 < s.im}`
since all poles of $\Gamma_{\mathbb{R}}(s)$ and $\Gamma_{\mathbb{R}}(1 - s)$ are real. -/
theorem differentiableOn_zetaDeltaLogDeriv :
    DifferentiableOn ℂ zetaDeltaLogDeriv {s : ℂ | 0 < s.im} := by
  intro s hs
  have hs' : 0 < s.im := hs
  have hnp1 : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn; have := congrArg Complex.im hn; simp at this; linarith
  have hnp2 : ∀ n : ℕ, 1 - s ≠ -(2 * n) := by
    intro n hn; have := congrArg Complex.im hn; simp at this; linarith
  have hG1 : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
    exact hnp1 m (by linear_combination 2 * hm)
  have hG2 : Gammaℝ (1 - s) ≠ 0 := by
    rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
    exact hnp2 m (by linear_combination 2 * hm)
  have h1 : DifferentiableAt ℂ (logDeriv Gammaℝ) s :=
    (Complex.analyticAt_logDeriv_Gammaℝ hG1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ logDeriv Gammaℝ (1 - z)) s :=
    (Complex.analyticAt_logDeriv_Gammaℝ hG2).differentiableAt.comp s (by fun_prop)
  exact (h2.neg.sub h1).differentiableWithinAt

/-- Functional equation for the logarithmic derivative of `riemannZeta` on `{0 < Im s}` away from
zeros: `logDeriv riemannZeta s = zetaDeltaLogDeriv s - logDeriv riemannZeta (1 - s)`. -/
theorem logDeriv_riemannZeta_eq_zetaDeltaLogDeriv_sub {s : ℂ} (hs : 0 < s.im)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = zetaDeltaLogDeriv s - logDeriv riemannZeta (1 - s) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := by intro h; exact hs0 (by linear_combination -h)
  have hnp1 : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn; have := congrArg Complex.im hn; simp at this; linarith
  have hnp2 : ∀ n : ℕ, 1 - s ≠ -(2 * n) := by
    intro n hn; have := congrArg Complex.im hn; simp at this; linarith
  have hG1 : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
    exact hnp1 m (by linear_combination 2 * hm)
  have hG2 : Gammaℝ (1 - s) ≠ 0 := by
    rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
    exact hnp2 m (by linear_combination 2 * hm)
  have hdG1 : DifferentiableAt ℂ Gammaℝ s := by
    rw [show Gammaℝ = fun z : ℂ ↦ (π : ℂ) ^ (-z / 2) * Gamma (z / 2) from funext Gammaℝ_def]
    exact (((hasDerivAt_id' s).neg.div_const 2).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt.mul
      ((differentiableAt_Gamma _ fun m hm ↦ hnp1 m (by linear_combination 2 * hm)).comp s
        (by fun_prop))
  have hdG2 : DifferentiableAt ℂ Gammaℝ (1 - s) := by
    rw [show Gammaℝ = fun z : ℂ ↦ (π : ℂ) ^ (-z / 2) * Gamma (z / 2) from funext Gammaℝ_def]
    exact (((hasDerivAt_id' (1 - s)).neg.div_const 2).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt.mul
      ((differentiableAt_Gamma _ fun m hm ↦ hnp2 m (by linear_combination 2 * hm)).comp (1 - s)
        (by fun_prop))
  have hζ1s : riemannZeta (1 - s) ≠ 0 := by
    intro h0
    have hcomp := completedRiemannZeta_one_sub s
    rw [riemannZeta_def_of_ne_zero hs0] at hζ
    rw [riemannZeta_def_of_ne_zero h1s0] at h0
    have hc1 : completedRiemannZeta (1 - s) = 0 := (div_eq_zero_iff.mp h0).resolve_right hG2
    rw [hcomp] at hc1
    exact hζ (div_eq_zero_iff.mpr (Or.inl hc1))
  have hfeq1 : completedRiemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦ Gammaℝ z * riemannZeta z := by
    filter_upwards [continuousAt_id.eventually_ne hs0, hdG1.continuousAt.eventually_ne hG1]
      with z hz hGz
    dsimp only [id_eq] at hz
    rw [riemannZeta_def_of_ne_zero hz, mul_div_cancel₀ _ hGz]
  have hfeq2 : completedRiemannZeta =ᶠ[𝓝 (1 - s)] fun z : ℂ ↦ Gammaℝ z * riemannZeta z := by
    filter_upwards [continuousAt_id.eventually_ne h1s0, hdG2.continuousAt.eventually_ne hG2]
      with z hz hGz
    dsimp only [id_eq] at hz
    rw [riemannZeta_def_of_ne_zero hz, mul_div_cancel₀ _ hGz]
  have hld1 : logDeriv completedRiemannZeta s = logDeriv Gammaℝ s + logDeriv riemannZeta s := by
    rw [(logDeriv_congr_nhds hfeq1).eq_of_nhds,
      logDeriv_fun_mul s hG1 hζ hdG1 (differentiableAt_riemannZeta hs1)]
  have hld2 : logDeriv completedRiemannZeta (1 - s) =
      logDeriv Gammaℝ (1 - s) + logDeriv riemannZeta (1 - s) := by
    rw [(logDeriv_congr_nhds hfeq2).eq_of_nhds,
      logDeriv_fun_mul (1 - s) hG2 hζ1s hdG2 (differentiableAt_riemannZeta h1s1)]
  have hsymm : logDeriv completedRiemannZeta s = -logDeriv completedRiemannZeta (1 - s) := by
    have hcomp : completedRiemannZeta ∘ (fun z : ℂ ↦ 1 - z) = completedRiemannZeta :=
      funext completedRiemannZeta_one_sub
    have hchain := logDeriv_comp (differentiableAt_completedZeta h1s0 h1s1)
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) s)
    have hsub_deriv : deriv (fun z : ℂ ↦ 1 - z) s = -1 := by simp
    rw [hcomp, hsub_deriv, mul_neg_one] at hchain
    exact hchain
  dsimp [zetaDeltaLogDeriv]
  linear_combination -hld1 - hld2 + hsymm

private lemma abs_arg_le_three_quarters_pi_of_im_ge {z : ℂ} (him : |z.re| ≤ z.im) (hz : 0 < z.im) :
    |z.arg| ≤ π - π / 4 := by
  have hpos : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  have hpi : 0 < π := Real.pi_pos
  rw [abs_of_nonneg hpos, show π - π / 4 = 3 * π / 4 by ring]
  by_contra hgt; push Not at hgt
  have h1 : π / 2 < z.arg := by linarith
  have hle_pi : z.arg ≤ π := Complex.arg_le_pi z
  have hre_neg : z.re < 0 := by
    by_contra hnn; push Not at hnn
    have := Complex.abs_arg_le_pi_div_two_iff.mpr hnn
    rw [abs_of_nonneg hpos] at this
    linarith
  have hsub_arg : (-z).arg = z.arg - π := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz
  have hle0 : (-z).arg ≤ 0 := (Complex.arg_neg_iff.mpr (by simp [hz])).le
  have hge_neg_quarter : -(π / 4) < (-z).arg := by linarith
  have htan_mono := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := -((-z).arg)) (y := π / 4)
    (by linarith) (by linarith) (by linarith)
  rw [Real.tan_neg, Real.tan_pi_div_four, Complex.tan_arg, neg_re, neg_im] at htan_mono
  have hdiv : z.im / (-z.re) < 1 := by
    have : (-z.im) / (-z.re) = -(z.im / (-z.re)) := neg_div (-z.re) z.im
    linarith
  rw [div_lt_one (by linarith)] at hdiv
  have habs : |z.re| = -z.re := abs_of_neg hre_neg
  linarith

/-- Stirling asymptotic `zetaDeltaLogDeriv (σ + i t) = -log (t / (2 * π)) + O(1 / t)` uniformly
for `|σ| ≤ 1` and `2 ≤ t`. -/
theorem exists_norm_zetaDeltaLogDeriv_sub_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, |σ| ≤ 1 → 2 ≤ t →
      ‖zetaDeltaLogDeriv ((σ : ℂ) + (t : ℂ) * I) -
          (-(Real.log (t / (2 * π)) : ℂ))‖ ≤ C / t := by
  let C_sec : ℝ := 1 + 4 / (1 - Real.cos (π / 4)) ^ 2
  refine ⟨4 * C_sec + 12, by positivity, fun σ t hσ ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have hpi : 0 < π := Real.pi_pos
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set z₁ : ℂ := s / 2
  set z₂ : ℂ := (1 - s) / 2
  have hnp1 : ∀ n : ℕ, s ≠ -(2 * n) := fun n hn ↦ by
    have := congrArg Complex.im hn; simp [s] at this; linarith
  have hnp2 : ∀ n : ℕ, 1 - s ≠ -(2 * n) := fun n hn ↦ by
    have := congrArg Complex.im hn; simp [s] at this; linarith
  have hz₁_im : z₁.im = t / 2 := by simp [z₁, s]
  have hz₁_re : z₁.re = σ / 2 := by simp [z₁, s]
  have hz₂_im : z₂.im = -(t / 2) := by simp [z₂, s]; ring
  have hz₂_re : z₂.re = (1 - σ) / 2 := by simp [z₂, s]
  have hz₁_arg : |z₁.arg| ≤ π - π / 4 :=
    abs_arg_le_three_quarters_pi_of_im_ge (by
      rw [hz₁_re, hz₁_im]; have := abs_le.mp hσ; rw [abs_le]; constructor <;> linarith)
      (by linarith)
  have hz₂_arg : |z₂.arg| ≤ π - π / 4 := by
    have hconj : (starRingEnd ℂ z₂).im = t / 2 ∧ (starRingEnd ℂ z₂).re = (1 - σ) / 2 := by
      simp [hz₂_im, hz₂_re]
    have hc_arg := abs_arg_le_three_quarters_pi_of_im_ge (z := starRingEnd ℂ z₂) (by
      rw [hconj.1, hconj.2]; have := abs_le.mp hσ; rw [abs_le]; constructor <;> linarith)
      (by linarith)
    have harg_eq : |(starRingEnd ℂ z₂).arg| = |z₂.arg| := by
      rw [Complex.arg_conj]; split_ifs with hpi'
      · rw [hpi', abs_of_pos hpi]
      · exact abs_neg _
    rwa [← harg_eq]
  have hz₁_norm : t / 2 ≤ ‖z₁‖ := by
    have := Complex.abs_im_le_norm z₁; rw [hz₁_im, abs_of_pos (by linarith)] at this; exact this
  have hz₂_norm : t / 2 ≤ ‖z₂‖ := by
    have := Complex.abs_im_le_norm z₂; rw [hz₂_im, abs_neg, abs_of_pos (by linarith)] at this
    exact this
  have hd1 := Complex.norm_digamma_sub_log_le_of_abs_arg_le (by positivity : 0 < π / 4)
    (by linarith) hz₁_arg
  have hd2 := Complex.norm_digamma_sub_log_le_of_abs_arg_le (by positivity : 0 < π / 4)
    (by linarith) hz₂_arg
  have hlog_sum : Complex.log z₁ + Complex.log z₂ =
      2 * (Real.log (t / 2) : ℂ) +
        Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I) +
        Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I) := by
    set w₁ : ℂ := (1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I
    set w₂ : ℂ := (1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I
    have ht2_pos : 0 < t / 2 := by linarith
    have hw₁_ne : w₁ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w₁] at this
    have hw₂_ne : w₂ ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w₂] at this
    have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
    have hnegI_ne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have hz₁_eq : z₁ = ((t / 2 : ℝ) : ℂ) * (I * w₁) := by
      apply Complex.ext <;> simp [z₁, s, w₁]; field_simp [ht_pos.ne']
    have hz₂_eq : z₂ = ((t / 2 : ℝ) : ℂ) * ((-I) * w₂) := by
      apply Complex.ext <;> simp [z₂, s, w₂] <;> field_simp [ht_pos.ne']
    have hw₁_arg : |w₁.arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [w₁]))
    have hw₂_arg : |w₂.arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [w₂]))
    have hmul1 : Complex.log (I * w₁) = Complex.log I + Complex.log w₁ :=
      (Complex.log_mul_eq_add_log_iff hI_ne hw₁_ne).mpr (by
        rw [Complex.arg_I]; have := abs_lt.mp hw₁_arg; constructor <;> linarith)
    have hmul2 : Complex.log ((-I) * w₂) = Complex.log (-I) + Complex.log w₂ :=
      (Complex.log_mul_eq_add_log_iff hnegI_ne hw₂_ne).mpr (by
        rw [Complex.arg_neg_I]; have := abs_lt.mp hw₂_arg; constructor <;> linarith)
    rw [hz₁_eq, hz₂_eq, Complex.log_ofReal_mul ht2_pos (mul_ne_zero hI_ne hw₁_ne),
      Complex.log_ofReal_mul ht2_pos (mul_ne_zero hnegI_ne hw₂_ne),
      hmul1, hmul2, Complex.log_I, Complex.log_neg_I]
    ring
  have hlog_w_bd : ∀ y : ℝ, |y| ≤ 1 →
      ‖Complex.log ((1 : ℂ) + (y : ℂ) * I)‖ ≤ 3 * |y| := by
    intro y hy
    have h1 := norm_log_one_add_mul_I_sub_le hy
    have h2 : ‖Complex.log ((1 : ℂ) + (y : ℂ) * I)‖ ≤
        ‖Complex.log ((1 : ℂ) + (y : ℂ) * I) - (y : ℂ) * I‖ + ‖(y : ℂ) * I‖ := by
      simpa using norm_add_le (Complex.log ((1 : ℂ) + (y : ℂ) * I) - (y : ℂ) * I) ((y : ℂ) * I)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] at h2
    have hysq : y ^ 2 ≤ |y| := by nlinarith [abs_nonneg y, sq_abs y]
    nlinarith [abs_nonneg y]
  have hw₁_bd : ‖Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I)‖ ≤ 3 / t := by
    have habs : |(-σ) / t| ≤ 1 / t := by
      rw [abs_div, abs_neg, abs_of_pos ht_pos]; exact div_le_div_of_nonneg_right hσ ht_pos.le
    have habs1 : |(-σ) / t| ≤ 1 := habs.trans ((div_le_one ht_pos).mpr (by linarith))
    calc ‖Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I)‖
        ≤ 3 * |(-σ) / t| := hlog_w_bd _ habs1
      _ ≤ 3 * (1 / t) := by linarith
      _ = 3 / t := by ring
  have hw₂_bd : ‖Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖ ≤ 6 / t := by
    have habs : |(1 - σ) / t| ≤ 2 / t := by
      rw [abs_div, abs_of_pos ht_pos]
      refine div_le_div_of_nonneg_right ?_ ht_pos.le
      have := abs_le.mp hσ; rw [abs_le]; constructor <;> linarith
    have habs1 : |(1 - σ) / t| ≤ 1 := habs.trans ((div_le_one ht_pos).mpr ht)
    calc ‖Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖
        ≤ 3 * |(1 - σ) / t| := hlog_w_bd _ habs1
      _ ≤ 3 * (2 / t) := by linarith
      _ = 6 / t := by ring
  have hlog_pi : (Real.log (t / 2) : ℂ) - (Real.log π : ℂ) = (Real.log (t / (2 * π)) : ℂ) := by
    rw [← ofReal_sub, ← Real.log_div (by positivity) hpi.ne']
    congr 2; field_simp [hpi.ne']
  have hsplit : zetaDeltaLogDeriv s - (-(Real.log (t / (2 * π)) : ℂ)) =
      -(1 / 2 : ℂ) * ((digamma z₁ - Complex.log z₁) + (digamma z₂ - Complex.log z₂) +
        Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I) +
        Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)) := by
    dsimp [zetaDeltaLogDeriv]
    rw [Complex.logDeriv_Gammaℝ hnp1, Complex.logDeriv_Gammaℝ hnp2]
    change -(digamma z₂ / 2 - (Real.log π : ℂ) / 2) - (digamma z₁ / 2 - (Real.log π : ℂ) / 2) -
      (-(Real.log (t / (2 * π)) : ℂ)) = _
    have h2log : Complex.log z₁ + Complex.log z₂ - 2 * (Real.log π : ℂ) =
        2 * (Real.log (t / (2 * π)) : ℂ) +
          Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I) +
          Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I) := by
      rw [hlog_sum, ← hlog_pi]; ring
    linear_combination -(1 / 2 : ℂ) * h2log
  rw [hsplit, norm_mul]
  have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hd1' : ‖digamma z₁ - Complex.log z₁‖ ≤ 2 * C_sec / t := by
    refine hd1.trans ?_
    change C_sec / ‖z₁‖ ≤ 2 * C_sec / t
    rw [div_le_div_iff₀ (by linarith) ht_pos]
    nlinarith [show 0 ≤ C_sec by positivity]
  have hd2' : ‖digamma z₂ - Complex.log z₂‖ ≤ 2 * C_sec / t := by
    refine hd2.trans ?_
    change C_sec / ‖z₂‖ ≤ 2 * C_sec / t
    rw [div_le_div_iff₀ (by linarith) ht_pos]
    nlinarith [show 0 ≤ C_sec by positivity]
  have htri : ‖(digamma z₁ - Complex.log z₁) + (digamma z₂ - Complex.log z₂) +
      Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I) +
      Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖ ≤
      (4 * C_sec + 9) / t := by
    calc _ ≤ ‖(digamma z₁ - Complex.log z₁) + (digamma z₂ - Complex.log z₂) +
              Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I)‖ +
            ‖Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ ‖(digamma z₁ - Complex.log z₁) + (digamma z₂ - Complex.log z₂)‖ +
            ‖Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I)‖ +
            ‖Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖digamma z₁ - Complex.log z₁‖ + ‖digamma z₂ - Complex.log z₂‖ +
            ‖Complex.log ((1 : ℂ) + (((-σ) / t : ℝ) : ℂ) * I)‖ +
            ‖Complex.log ((1 : ℂ) + (((1 - σ) / t : ℝ) : ℂ) * I)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 2 * C_sec / t + 2 * C_sec / t + 3 / t + 6 / t := by linarith
      _ = (4 * C_sec + 9) / t := by ring
  rw [hhalf]
  have hC_nn : 0 ≤ C_sec := by positivity
  calc (1 / 2) * ‖_‖ ≤ (1 / 2) * ((4 * C_sec + 9) / t) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = (2 * C_sec + 9 / 2) / t := by ring
    _ ≤ (4 * C_sec + 12) / t := div_le_div_of_nonneg_right (by linarith) ht_pos.le

/-! ### 3. Rectangular Cauchy–Residue Decomposition -/

private lemma meromorphicAndResidue_logDeriv_riemannZeta_mul (ρ : ZetaZeroSupport) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (ρ : ℂ)) :
    MeromorphicAt (fun z : ℂ ↦ logDeriv riemannZeta z * g z) (ρ : ℂ) ∧
      TauCeti.Contour.residue (fun z : ℂ ↦ logDeriv riemannZeta z * g z) (ρ : ℂ) =
        (zetaZeroMult ρ : ℂ) * g (ρ : ℂ) := by
  have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
  simp only [zetaZeroVal_def] at hstrip
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h ↦ by rw [h, zero_re] at hstrip; linarith [hstrip.1]
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith [hstrip.2.1]
  have hξ_an := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (ρ : ℂ)
  have hξ_univ : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hne_top : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) ≠ ⊤ :=
    hξ_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
      (mem_univ _) (by
        rw [(hξ_univ 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
          (zetaEntireCompletion_ne_zero_of_one_le_re (s := 2) (by norm_num))]
        simp)
  have hord : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      ((zetaZeroMult ρ : ℤ) : WithTop ℤ) := by
    rw [intCast_zetaZeroMult ρ, hξ_univ.meromorphicOn.divisor_apply (mem_univ _),
      hξ_an.meromorphicOrderAt_eq]
    have hcast : (analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ)).map
        (Nat.cast : ℕ → ℤ) =
        ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) : ℤ) : WithTop ℤ) := by
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
    rw [hcast, WithTop.untop₀_coe]
  obtain ⟨q, hq_an, hq_ne, hq_germ⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart hξ_an.meromorphicAt hord
  let p : ℂ → ℂ := fun z ↦ z * (z - 1) * Gammaℝ z
  have hpos_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hp_an : AnalyticAt ℂ p (ρ : ℂ) := by
    have hd' : DifferentiableOn ℂ p {z : ℂ | 0 < z.re} := fun z hz ↦ by
      have hz' : 0 < z.re := hz
      have hG : DifferentiableAt ℂ Gammaℝ z := by
        rw [show Gammaℝ = fun w : ℂ ↦ (π : ℂ) ^ (-w / 2) * Gamma (w / 2) from funext Gammaℝ_def]
        exact (((hasDerivAt_id' z).neg.div_const 2).const_cpow
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt.mul
          ((differentiableAt_Gamma _ fun m hm ↦ by
            have := congrArg Complex.re hm; simp at this
            linarith [Nat.cast_nonneg (α := ℝ) m]).comp z (by fun_prop))
      exact ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        hG).differentiableWithinAt
    exact hd'.analyticAt (hpos_open.mem_nhds hstrip.1)
  have hp_ne : p (ρ : ℂ) ≠ 0 := by
    have hG : Gammaℝ (ρ : ℂ) ≠ 0 := by
      rw [Gammaℝ_def]; refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ ?_)
      have := congrArg Complex.re hm; simp at this; linarith [hstrip.1, Nat.cast_nonneg (α := ℝ) m]
    exact mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) hG
  have hlogp_an : AnalyticAt ℂ (logDeriv p) (ρ : ℂ) :=
    AnalyticAt.logDeriv hp_an hp_ne
  have hlogq_an : AnalyticAt ℂ (logDeriv q) (ρ : ℂ) :=
    AnalyticAt.logDeriv hq_an hq_ne
  have hgerm : ∀ᶠ z in 𝓝[≠] (ρ : ℂ),
      logDeriv riemannZeta z = (zetaZeroMult ρ : ℂ) * (z - (ρ : ℂ))⁻¹ +
        (logDeriv q z - logDeriv p z) := by
    have hU : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} := hpos_open.inter isOpen_ne
    have hξ_ne_near : ∀ᶠ z in 𝓝[≠] (ρ : ℂ),
        TauCeti.LFunctions.zetaEntireCompletion z ≠ 0 := by
      obtain ⟨g', hg'_an, hg'_ne, hg'_eq⟩ := hξ_an.analyticOrderAt_ne_top.mp hne_top
      filter_upwards [mem_nhdsWithin_of_mem_nhds hg'_eq,
        mem_nhdsWithin_of_mem_nhds (hg'_an.continuousAt.eventually_ne hg'_ne),
        self_mem_nhdsWithin] with z hzeq hzne hzρ
      rw [hzeq, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hzρ)) hzne
    filter_upwards [hq_germ, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ⟨hstrip.1, hρ1⟩),
      mem_nhdsWithin_of_mem_nhds (hp_an.continuousAt.eventually_ne hp_ne),
      mem_nhdsWithin_of_mem_nhds hp_an.eventually_analyticAt, hξ_ne_near]
      with z hz_q hzU hz_pne hz_pan hz_ξne
    have hnp : ∀ n : ℕ, z ≠ -(2 * n) := fun n hn ↦ by
      have := congrArg Complex.re hn; simp at this; linarith [hzU.1, Nat.cast_nonneg (α := ℝ) n]
    have hζz : riemannZeta z ≠ 0 := fun h0 ↦
      hz_ξne (by rw [zetaEntireCompletion_eq_mul_riemannZeta hnp hzU.2, h0, mul_zero])
    have hfeq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 z] fun w ↦ p w * riemannZeta w := by
      filter_upwards [hU.mem_nhds hzU] with w hw
      exact zetaEntireCompletion_eq_mul_riemannZeta (fun n hn ↦ by
        have := congrArg Complex.re hn; simp at this
        linarith [hw.1, Nat.cast_nonneg (α := ℝ) n]) hw.2
    have hld := (logDeriv_congr_nhds hfeq).eq_of_nhds
    rw [logDeriv_fun_mul z hz_pne hζz hz_pan.differentiableAt
      (differentiableAt_riemannZeta hzU.2), hz_q] at hld
    push_cast at hld
    linear_combination -hld
  have hmero_ld : MeromorphicAt (fun z : ℂ ↦
      (zetaZeroMult ρ : ℂ) * (z - (ρ : ℂ))⁻¹ + (logDeriv q z - logDeriv p z)) (ρ : ℂ) :=
    (analyticAt_const.meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv (ρ : ℂ))).add
      (hlogq_an.sub hlogp_an).meromorphicAt
  have hmero : MeromorphicAt (fun z : ℂ ↦ logDeriv riemannZeta z * g z) (ρ : ℂ) :=
    (hmero_ld.mul hg.meromorphicAt).congr (by
      filter_upwards [hgerm] with z hz; simp only [Pi.mul_apply, hz])
  have hlim : Tendsto (fun z : ℂ ↦ (z - (ρ : ℂ)) * (logDeriv riemannZeta z * g z))
      (𝓝[≠] (ρ : ℂ)) (𝓝 ((zetaZeroMult ρ : ℂ) * g (ρ : ℂ))) := by
    have htarget : Tendsto (fun z : ℂ ↦
        (zetaZeroMult ρ : ℂ) * g z + (z - (ρ : ℂ)) * (logDeriv q z - logDeriv p z) * g z)
        (𝓝[≠] (ρ : ℂ)) (𝓝 ((zetaZeroMult ρ : ℂ) * g (ρ : ℂ))) := by
      have h0 : Tendsto (fun z : ℂ ↦ z - (ρ : ℂ)) (𝓝[≠] (ρ : ℂ)) (𝓝 0) := by
        simpa using ((continuous_sub_right (ρ : ℂ)).tendsto (ρ : ℂ)).mono_left nhdsWithin_le_nhds
      have hg_t : Tendsto g (𝓝[≠] (ρ : ℂ)) (𝓝 (g (ρ : ℂ))) :=
        hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlq_t : Tendsto (logDeriv q) (𝓝[≠] (ρ : ℂ)) (𝓝 (logDeriv q (ρ : ℂ))) :=
        hlogq_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlp_t : Tendsto (logDeriv p) (𝓝[≠] (ρ : ℂ)) (𝓝 (logDeriv p (ρ : ℂ))) :=
        hlogp_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hg_t.const_mul (zetaZeroMult ρ : ℂ)).add ((h0.mul (hlq_t.sub hlp_t)).mul hg_t)
    refine htarget.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzρ
    rw [hz]; field_simp [sub_ne_zero.mpr hzρ]
  exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim⟩

/-- Rectangular Cauchy–residue identity expressing `shiftedZetaZeroSum x' y' τ` as `(2πi)⁻¹` times
the boundary integral of `(ζ'/ζ)(s) * contourWeight τ s` over `[−η, 3/2] × [x', y']` whenever `x'`
and `y'` avoid all zeta-zero ordinates. -/
theorem shiftedZetaZeroSum_eq_rect_integral {η x' y' τ : ℝ}
    (hη0 : 0 < η) (hx' : 10 ≤ x') (hxy : x' ≤ y')
    (hav_x : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ x')
    (hav_y : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ y') :
    shiftedZetaZeroSum x' y' τ =
      (1 / (2 * (π : ℂ) * I)) * (
        (∫ σ in (-η)..(3 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (x' : ℂ) * I) *
          contourWeight τ ((σ : ℂ) + (x' : ℂ) * I)) -
        (∫ σ in (-η)..(3 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (y' : ℂ) * I) *
          contourWeight τ ((σ : ℂ) + (y' : ℂ) * I)) +
        I * (∫ t in x'..y', logDeriv riemannZeta ((3 / 2 : ℂ) + (t : ℂ) * I) *
          contourWeight τ ((3 / 2 : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in x'..y', logDeriv riemannZeta ((-η : ℂ) + (t : ℂ) * I) *
          contourWeight τ ((-η : ℂ) + (t : ℂ) * I))) := by
  classical
  let F : ℂ → ℂ := fun s ↦ logDeriv riemannZeta s * contourWeight τ s
  let a : ℂ := (-η : ℂ) + (x' : ℂ) * I
  let b : ℂ := (3 / 2 : ℂ) + (y' : ℂ) * I
  have ha_re : a.re = -η := by simp [a]
  have ha_im : a.im = x' := by simp [a]
  have hb_re : b.re = 3 / 2 := by simp [b]
  have hb_im : b.im = y' := by simp [b]
  have hab_re : a.re ≤ b.re := by rw [ha_re, hb_re]; linarith
  have hab_im : a.im ≤ b.im := by rw [ha_im, hb_im]; exact hxy
  let F_idx := (finite_zetaZeroIdx_im_mem_Icc x' y').toFinset
  let P : Finset ZetaZeroSupport := F_idx.image Sigma.fst
  let F_big := (finite_zetaZeroIdx_im_mem_Icc (x' - 1) (y' + 1)).toFinset
  let P_big : Finset ZetaZeroSupport := F_big.image Sigma.fst
  let S_big : Finset ℂ := P_big.image Subtype.val
  let U : Set ℂ := {s : ℂ | x' - 1 < s.im ∧ s.im < y' + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hRU : Rectangle a b ⊆ U := by
    intro s hs
    rw [Rectangle, mem_reProdIm, uIcc_of_le hab_im, ha_im, hb_im] at hs
    exact ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  have hF_diff : DifferentiableOn ℂ F (U \ (S_big : Set ℂ)) := by
    intro s ⟨hsU, hsS⟩
    have hsU' : x' - 1 < s.im ∧ s.im < y' + 1 := hsU
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hsU'; linarith [hsU'.1]
    have hnp : ∀ n : ℕ, s ≠ -(2 * n) := fun n hn ↦ by
      have := congrArg Complex.im hn; simp at this; linarith [hsU'.1]
    have hζ : riemannZeta s ≠ 0 := by
      intro hζ0
      have hξ0 : TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
        rw [zetaEntireCompletion_eq_mul_riemannZeta hnp hs1, hζ0, mul_zero]
      let ρ : ZetaZeroSupport := ⟨s, (divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ0⟩
      let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
      have hi : i ∈ F_big := by
        simp only [F_big, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def, i, ρ]
        exact ⟨hsU'.1.le, hsU'.2.le⟩
      exact hsS (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨ρ, Finset.mem_image.mpr ⟨i, hi, rfl⟩, rfl⟩))
    have hdζ : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
      fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hζ_an : AnalyticAt ℂ riemannZeta s := hdζ.analyticAt (isOpen_ne.mem_nhds hs1)
    have hld := (AnalyticAt.logDeriv hζ_an hζ).differentiableAt
    have hw := (differentiableOn_contourWeight τ).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show 0 < s.im by linarith [hsU'.1]))
    exact (hld.mul hw).differentiableWithinAt
  have hfr_off : ∀ s ∈ frontier (Rectangle a b), s ∉ S_big := by
    intro s hs hsS
    have hrect := (isClosed_rectangle a b).frontier_subset hs
    rw [Rectangle, mem_reProdIm, uIcc_of_le hab_re, uIcc_of_le hab_im,
      ha_re, hb_re, ha_im, hb_im] at hrect
    have hnot_int : s ∉ interior (Rectangle a b) :=
      disjoint_right.1 disjoint_interior_frontier hs
    rw [interior_rectangle hab_re hab_im, mem_reProdIm, ha_re, hb_re, ha_im, hb_im] at hnot_int
    rcases Finset.mem_image.mp hsS with ⟨ρ, hρ, rfl⟩
    rcases Finset.mem_image.mp hρ with ⟨i, _, rfl⟩
    have hstrip := zetaZeroVal_mem_criticalStrip i
    simp only [zetaZeroVal_def] at hstrip
    have hne_x : (i.1 : ℂ).im ≠ x' := by simpa [zetaZeroVal_def] using hav_x i
    have hne_y : (i.1 : ℂ).im ≠ y' := by simpa [zetaZeroVal_def] using hav_y i
    exact hnot_int ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
      ⟨lt_of_le_of_ne hrect.2.1 hne_x.symm, lt_of_le_of_ne hrect.2.2 hne_y⟩⟩
  have hw_an : ∀ ρ ∈ P_big, AnalyticAt ℂ (contourWeight τ) (ρ : ℂ) := by
    intro ρ hρ
    rcases Finset.mem_image.mp hρ with ⟨i, hi, rfl⟩
    simp only [F_big, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def] at hi
    exact (differentiableOn_contourWeight τ).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show 0 < (i.1 : ℂ).im by linarith [hi.1]))
  have hmero : ∀ s ∈ S_big, s ∈ U → MeromorphicAt F s := by
    intro s hs _
    rcases Finset.mem_image.mp hs with ⟨ρ, hρ, rfl⟩
    exact (meromorphicAndResidue_logDeriv_riemannZeta_mul ρ (hw_an ρ hρ)).1
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (f := F) (S := S_big)
    (U := U) hU_open hF_diff hmero (isPiecewiseC1On_rectBoundary a b)
    (fun t _ ↦ hRU (rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ht ↦ hfr_off _ (rectBoundary_mem_frontier t) (Finset.mem_coe.mp ht))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hcont_fr : ContinuousOn F (frontier (Rectangle a b)) :=
    fun s hs ↦ (hF_diff.differentiableAt
      ((hU_open.sdiff S_big.finite_toSet.isClosed).mem_nhds
        ⟨hRU ((isClosed_rectangle a b).frontier_subset hs),
          fun h ↦ hfr_off s hs (Finset.mem_coe.mp h)⟩)).continuousAt.continuousWithinAt
  have hsplit := Complex.integral_rectBoundary (z := a) (w := b) hcont_fr
  rw [ha_re, ha_im, hb_re, hb_im] at hsplit
  rw [hsplit] at hres
  have hP_sub : P ⊆ P_big := by
    intro ρ hρ
    rcases Finset.mem_image.mp hρ with ⟨i, hi, rfl⟩
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    simp only [F_idx, F_big, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc] at hi ⊢
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hsum_eval : ∑ s ∈ S_big, TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 s *
        TauCeti.Contour.residue F s =
      shiftedZetaZeroSum x' y' τ := by
    rw [Finset.sum_image (fun ρ₁ _ ρ₂ _ h ↦ Subtype.ext h)]
    have hterm : ∀ ρ ∈ P_big,
        TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 (ρ : ℂ) *
          TauCeti.Contour.residue F (ρ : ℂ) =
        if ρ ∈ P then (zetaZeroMult ρ : ℂ) * contourWeight τ (ρ : ℂ) else 0 := by
      intro ρ hρ_big
      have hstrip := zetaZeroVal_mem_criticalStrip ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
      simp only [zetaZeroVal_def] at hstrip
      by_cases hρP : ρ ∈ P
      · simp only [hρP, ↓reduceIte]
        rcases Finset.mem_image.mp hρP with ⟨i, hi, rfl⟩
        simp only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def] at hi
        have hne_x : (i.1 : ℂ).im ≠ x' := by simpa [zetaZeroVal_def] using hav_x i
        have hne_y : (i.1 : ℂ).im ≠ y' := by simpa [zetaZeroVal_def] using hav_y i
        have hwρ : TauCeti.Contour.windingNumber (rectBoundary a b) 0 4 (i.1 : ℂ) = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [mem_reProdIm, ha_re, hb_re, ha_im, hb_im]
            exact ⟨⟨by linarith [hstrip.1], by linarith [hstrip.2.1]⟩,
              ⟨lt_of_le_of_ne hi.1 hne_x.symm, lt_of_le_of_ne hi.2 hne_y⟩⟩)
        rw [hwρ, one_mul]
        exact (meromorphicAndResidue_logDeriv_riemannZeta_mul i.1 (hw_an i.1 hρ_big)).2
      · simp only [hρP, ↓reduceIte]
        have hnot_rect : (ρ : ℂ) ∉ Rectangle a b := by
          intro hmem
          rw [Rectangle, mem_reProdIm, uIcc_of_le hab_re, uIcc_of_le hab_im,
            ha_re, hb_re, ha_im, hb_im] at hmem
          let i : ZetaZeroIdx := ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩
          have hi : i ∈ F_idx := by
            simp only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, zetaZeroVal_def, i]
            exact hmem.2
          exact hρP (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect, zero_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP_sub]
    have hF_ico : (finite_zetaZeroIdx_im_mem_Ico x' y').toFinset = F_idx := by
      ext i
      simp only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ico, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 (hav_y i)⟩⟩
    have hFidx_eq : F_idx = P.sigma (fun ρ ↦ (Finset.univ : Finset (Fin (zetaZeroMult ρ)))) := by
      ext ⟨ρ, k⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, and_true, P, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨ρ, k⟩, h, rfl⟩
      · rintro ⟨⟨ρ', k'⟩, h, rfl⟩
        simpa only [F_idx, Finite.mem_toFinset, Set.mem_ofPred_eq, zetaZeroVal_def] using h
    rw [shiftedZetaZeroSum_def, hF_ico, hFidx_eq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [contourWeight, zetaZeroVal_def]
  rw [hsum_eval] at hres
  have h2pi_ne : 2 * (π : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  simp only [smul_eq_mul, ofReal_div, ofReal_ofNat, ofReal_neg, F] at hres
  apply mul_left_cancel₀ h2pi_ne
  rw [← hres]
  field_simp [h2pi_ne]

end Papers.arxiv_2505_14228
