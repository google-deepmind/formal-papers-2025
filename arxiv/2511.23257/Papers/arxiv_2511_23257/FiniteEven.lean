module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_23257.FiniteGeneral

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Finite-Dimensional Even Spectral Action: Shannon Sampling, Entire Fourier Transform, and Witnesses

Formalization of the analytic Section 5 results (Shannon sampling on `[0, L]` and Theorem 5.6
(ii) on entireness and real zeros of the indicator Fourier transform) together with concrete `N = 1`
positive and sharpness witnesses from Alain Connes and Walter D. van Suijlekom,
*Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1248–1316).

Re-exports `Papers.arxiv_2511_23257.FiniteGeneral` (which provides the general Section 5.1
finite-dimensional theory and the algebraic circle-Dirac specialization up to Theorem 5.6
(i)).

## Main declarations

- **Shannon sampling proposition (Section 5)**: `fSigma`,
  `fourierReal`, `fourierCoeffInterval`,
  `fourierReal_fSigma_eq_intervalIntegral`,
  `integrable_fSigma_mul_exp`, `shannon_i`,
  `intervalIntegral_exp_fourier_ne`,
  `intervalIntegral_exp_fourier_eq`, `shannon_exp`,
  `shannon_ii`.
- **Entireness and zeros of the indicator Fourier transform (Section 5)**:
  `trigIndicator`, `fourierReal_of_support_Icc`,
  `differentiable_fourierReal_of_integrableOn_Icc`,
  `differentiable_fourierReal_trigIndicator`,
  `fourierReal_trigIndicator_eq`,
  `fourierReal_trigIndicator_at_grid`,
  `fourierReal_trigIndicator_outside_grid`,
  `finmain_ii`, `finmain_ii_one`.
- **Concrete `N = 1` positive and sharpness witnesses**: `witnessA`,
  `witnessB`, `witnessXi`,
  `witnessN1_Q_posSemidef`, `witnessN1_ker_finrank`,
  `witnessN1_e0_not_mem_ker`, `witnessN1_finmain_i`,
  `witnessN1_finmain_ii`,
  `not_comm_grading_of_a_not_even`,
  `lagrangeKernelPoly_zero_I`,
  `not_finmain_of_ker_finrank_ne_one`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, Section 5 (lines 1248–1316):
- Proposition 5.5 (Shannon sampling, Eqs. (19)–(20), lines 1253–1271): `shannon_i`,
  `intervalIntegral_exp_fourier_ne`, `shannon_exp`, `shannon_ii`.
- Theorem 5.6 (ii) (lines 1273–1316): `differentiable_fourierReal_trigIndicator`,
  `fourierReal_trigIndicator_eq`, `finmain_ii`, `finmain_ii_one`.

## Formalization notes

Sharpness witnesses for the two minor omissions documented in `FiniteGeneral.lean`:
1. Lemma 5.7 (line 1325) omits the evenness hypothesis `a (-i) = a i` needed for
   `Q γ = γ Q` (`not_comm_grading_of_a_not_even`).
2. Theorem 5.6 (line 1273) and Proposition 5.10 (line 1356) omit `ξ ≠ 0`, without
   which `P ≡ 0` vanishes at `i` (`lagrangeKernelPoly_zero_I`).
-/

public section

open Complex Finset Function Matrix MeasureTheory
open scoped Real

namespace Papers.arxiv_2511_23257

/-! ### 4. Proposition 5.5: Shannon sampling (Section 5, lines 1248–1271) -/

/-- Centered extension `f^σ` of a function on `[0, L]` to `ℝ`: `f(x + L/2)` for `|x| ≤ L/2`
and `0` elsewhere. -/
@[expose]
noncomputable def fSigma (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if |x| ≤ L / 2 then f (x + L / 2) else 0

theorem fSigma_def (L : ℝ) (f : ℝ → ℂ) :
    fSigma L f = fun x ↦ if |x| ≤ L / 2 then f (x + L / 2) else 0 := rfl

@[simp, grind =]
theorem fSigma_apply (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    fSigma L f x = if |x| ≤ L / 2 then f (x + L / 2) else 0 := rfl

/-- Real-line Fourier transform `∫_ℝ g(x) exp(-i s x) dx`. -/
@[expose]
noncomputable def fourierReal (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-Complex.I * s * x)

theorem fourierReal_def (g : ℝ → ℂ) (s : ℂ) :
    fourierReal g s = ∫ x : ℝ, g x * Complex.exp (-Complex.I * s * x) := rfl

@[simp, grind =]
theorem fourierReal_apply (g : ℝ → ℂ) (s : ℂ) :
    fourierReal g s = ∫ x : ℝ, g x * Complex.exp (-Complex.I * s * x) := rfl

/-- Unnormalized `[0, L]`-interval Fourier coefficient `∫_0^L f(x) exp(-2π i n x / L) dx`. -/
@[expose]
noncomputable def fourierCoeffInterval (L : ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..L, f x * Complex.exp (-2 * Real.pi * Complex.I * n * x / L)

theorem fourierCoeffInterval_def (L : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffInterval L f n =
      ∫ x in (0 : ℝ)..L, f x * Complex.exp (-2 * Real.pi * Complex.I * n * x / L) := rfl

@[simp, grind =]
theorem fourierCoeffInterval_apply (L : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffInterval L f n =
      ∫ x in (0 : ℝ)..L, f x * Complex.exp (-2 * Real.pi * Complex.I * n * x / L) := rfl

private lemma fourierCoeffInterval_eq_fourierCoeffOn {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffInterval L f n = (L : ℂ) * fourierCoeffOn hL f n := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [fourierCoeffOn_eq_integral, sub_zero, real_smul, Complex.ofReal_div, Complex.ofReal_one,
    one_div, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul,
    fourierCoeffInterval_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, mul_comm (f x)]
  congr 2; push_cast; ring

private lemma fSigma_mul_exp_eq_indicator (L : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    (fun x : ℝ ↦ fSigma L f x * Complex.exp (-Complex.I * s * x)) =
      (Set.Icc (-L / 2) (L / 2)).indicator
        (fun x ↦ f (x + L / 2) * Complex.exp (-Complex.I * s * x)) := by
  ext x; by_cases hx : x ∈ Set.Icc (-L / 2) (L / 2)
  · have hx' : |x| ≤ L / 2 := abs_le.mpr (by simpa [neg_div] using Set.mem_Icc.mp hx)
    simp only [fSigma_apply, Set.indicator, hx, hx', ↓reduceIte]
  · have hx' : ¬(|x| ≤ L / 2) := fun h ↦ hx (Set.mem_Icc.mpr (by simpa [neg_div] using abs_le.mp h))
    simp only [fSigma_apply, Set.indicator, hx, hx', ↓reduceIte, zero_mul]

/-- Expressing `fourierReal (fSigma L f) s` as an integral on `[0, L]` when `0 < L`. -/
theorem fourierReal_fSigma_eq_intervalIntegral {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (s : ℂ) :
    fourierReal (fSigma L f) s =
      Complex.exp (Complex.I * L * s / 2) *
        ∫ y in (0 : ℝ)..L, f y * Complex.exp (-Complex.I * s * y) := by
  conv_lhs => rw [fourierReal_def, fSigma_mul_exp_eq_indicator]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_right (a := -L / 2) (b := L / 2)
    (fun y ↦ f y * Complex.exp (-Complex.I * s * (y - L / 2))) (L / 2)
  rw [show (-L / 2 + L / 2 : ℝ) = 0 by ring, show (L / 2 + L / 2 : ℝ) = L by ring] at hcomp
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    add_sub_cancel_right] at hcomp
  rw [hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show -Complex.I * s * ((y : ℂ) - L / 2) = Complex.I * L * s / 2 + (-Complex.I * s * y) by
    ring, Complex.exp_add]; ring

/-- Integrability of `x ↦ fSigma L f x * exp (-i s x)` for `f ∈ L¹([0, L])`. -/
theorem integrable_fSigma_mul_exp {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Icc 0 L)) (s : ℂ) :
    Integrable (fun x : ℝ ↦ fSigma L f x * Complex.exp (-Complex.I * s * x)) := by
  have hint0 : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hf
  have hint1 : IntervalIntegrable (fun x ↦ f (x + L / 2)) volume (-L / 2) (L / 2) := by
    simpa [show (0 - L / 2 : ℝ) = -L / 2 by ring, show (L - L / 2 : ℝ) = L / 2 by ring] using
      hint0.comp_add_right (L / 2)
  have hintIcc : IntegrableOn
      (fun x ↦ f (x + L / 2) * Complex.exp (-Complex.I * s * x)) (Set.Icc (-L / 2) (L / 2)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
      (hint1.mul_continuousOn (by fun_prop))
  rw [fSigma_mul_exp_eq_indicator]; exact (integrable_indicator_iff measurableSet_Icc).mpr hintIcc

/-- Proposition 5.5 (i) (Shannon sampling, Eq. (19)): grid values `s = 2π n / L` for
`f ∈ L¹([0, L])`. -/
theorem shannon_i {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Icc 0 L)) (n : ℤ) :
    Integrable (fun x : ℝ ↦ fSigma L f x *
        Complex.exp (-Complex.I * (2 * Real.pi * n / L) * x)) ∧
      fourierReal (fSigma L f) (2 * Real.pi * n / L) =
        (-1 : ℂ) ^ n * fourierCoeffInterval L f n := by
  refine ⟨integrable_fSigma_mul_exp hL hf _, ?_⟩
  rw [fourierReal_fSigma_eq_intervalIntegral hL]
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hexp : Complex.exp (Complex.I * L * (2 * Real.pi * n / L) / 2) = (-1 : ℂ) ^ n := by
    rw [show Complex.I * L * (2 * Real.pi * n / L) / 2 = (n : ℂ) * (Real.pi * Complex.I) by
      field_simp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hexp, fourierCoeffInterval_def]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2; ring

/-- `[0, L]`-interval exponential Fourier transform (line 1296), off the grid `L s ≠ 2π k`. -/
theorem intervalIntegral_exp_fourier_ne {L : ℝ} (hL : 0 < L) (k : ℤ) {s : ℂ}
    (hs : L * s ≠ 2 * Real.pi * k) :
    ∫ x in (0 : ℝ)..L,
        Complex.exp (2 * Real.pi * Complex.I * k * x / L) * Complex.exp (-Complex.I * s * x) =
      2 * L * Complex.exp (-Complex.I * L * s / 2) * Complex.sin (L * s / 2) /
        (L * s - 2 * Real.pi * k) := by
  let a : ℂ := Complex.I * (2 * Real.pi * k / L - s)
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero fun h ↦ hs <| by
    calc (L : ℂ) * s = L * (2 * Real.pi * k / L) := by rw [sub_eq_zero.mp h]
      _ = 2 * Real.pi * k := by field_simp
  have hfn : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L) *
      Complex.exp (-Complex.I * s * x)) = fun x : ℝ ↦ Complex.exp (a * x) := by
    ext x; rw [← Complex.exp_add]; congr 1; simp only [a]; field_simp; ring
  rw [hfn]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (a * x) / a) (Complex.exp (a * x)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ ha] using
      ((hasDerivAt_id x).ofReal_comp.const_mul a).cexp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  have haL : Complex.exp (a * L) = Complex.exp (-Complex.I * L * s) := by
    rw [show a * L = (k : ℂ) * (2 * Real.pi * Complex.I) + (-Complex.I * L * s) by
      simp only [a]; field_simp; ring, Complex.exp_add, Complex.exp_int_mul,
      Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, haL]
  have hsin : Complex.sin (L * s / 2) =
      (Complex.exp (-(Complex.I * L * s / 2)) - Complex.exp (Complex.I * L * s / 2)) *
        Complex.I / 2 := by
    change (Complex.exp (-(L * s / 2) * Complex.I) - Complex.exp (L * s / 2 * Complex.I)) *
      Complex.I / 2 = _
    rw [show -(L * s / 2) * Complex.I = -(Complex.I * L * s / 2) by ring,
      show (L * s / 2) * Complex.I = Complex.I * L * s / 2 by ring]
  have hexp_half : Complex.exp (-Complex.I * L * s) =
      Complex.exp (-(Complex.I * L * s / 2)) * Complex.exp (-(Complex.I * L * s / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_one : (1 : ℂ) =
      Complex.exp (-(Complex.I * L * s / 2)) * Complex.exp (Complex.I * L * s / 2) := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hden : (L : ℂ) * s - 2 * Real.pi * k ≠ 0 := sub_ne_zero.mpr hs
  rw [hsin, hexp_half]; nth_rw 1 [hexp_one]
  simp only [a, show -Complex.I * L * s / 2 = -(Complex.I * L * s / 2) by ring]
  field_simp [ha, hLℂ, hden]; norm_num [Complex.I_sq]; ring

/-- `[0, L]`-interval exponential Fourier transform at a grid point `L s = 2π k`. -/
theorem intervalIntegral_exp_fourier_eq {L : ℝ} (hL : 0 < L) (k : ℤ) {s : ℂ}
    (hs : L * s = 2 * Real.pi * k) :
    ∫ x in (0 : ℝ)..L,
        Complex.exp (2 * Real.pi * Complex.I * k * x / L) * Complex.exp (-Complex.I * s * x) =
      L := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hs' : s = 2 * Real.pi * k / L := by rw [← hs]; field_simp
  have hfn : (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * k * x / L) *
      Complex.exp (-Complex.I * s * x)) = fun _ ↦ (1 : ℂ) := by
    ext x; rw [hs', ← Complex.exp_add, show 2 * Real.pi * Complex.I * k * x / L +
      -Complex.I * (2 * Real.pi * k / L) * x = 0 by field_simp; ring, Complex.exp_zero]
  rw [hfn, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]

/-- Shannon sampling `(ii)` for a single exponential mode `x ↦ exp(2π i n x / L)`. -/
theorem shannon_exp {L : ℝ} (hL : 0 < L) (n : ℤ) {s : ℂ} (hs : L * s ≠ 2 * Real.pi * n) :
    fourierReal (fSigma L (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * n * x / L))) s =
      (L : ℂ) * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) := by
  rw [fourierReal_fSigma_eq_intervalIntegral hL, intervalIntegral_exp_fourier_ne hL n hs]
  have h1 : Complex.exp (Complex.I * L * s / 2) * Complex.exp (-Complex.I * L * s / 2) = 1 := by
    rw [← Complex.exp_add, show Complex.I * L * s / 2 + -Complex.I * L * s / 2 = 0 by ring,
      Complex.exp_zero]
  have hden : (L : ℂ) * s / 2 - n * Real.pi ≠ 0 := fun h ↦ hs (by linear_combination 2 * h)
  have hden2 : (L : ℂ) * s - 2 * Real.pi * n ≠ 0 := sub_ne_zero.mpr hs
  calc Complex.exp (Complex.I * L * s / 2) *
        (2 * L * Complex.exp (-Complex.I * L * s / 2) * Complex.sin (L * s / 2) /
          (L * s - 2 * Real.pi * n))
      = (Complex.exp (Complex.I * L * s / 2) * Complex.exp (-Complex.I * L * s / 2)) *
          (2 * L * Complex.sin (L * s / 2) / (L * s - 2 * Real.pi * n)) := by ring
    _ = (L : ℂ) * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) := by
        rw [h1, one_mul]; field_simp

private lemma inner_liftIoc_eq {L : ℝ} [hL : Fact (0 < L)] {g : ℝ → ℂ}
    (hg : MemLp (AddCircle.liftIoc L 0 g) 2 AddCircle.haarAddCircle)
    {X : Lp ℂ 2 (AddCircle.haarAddCircle (T := L))} {x : AddCircle L → ℂ}
    (hX : (X : AddCircle L → ℂ) =ᵐ[AddCircle.haarAddCircle] x) :
    inner ℂ (hg.toLp (AddCircle.liftIoc L 0 g)) X =
      (L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L, star (g y) * x (y : AddCircle L) := by
  rw [MeasureTheory.L2.inner_def]
  have hae :
      (fun t ↦ inner ℂ ((hg.toLp (AddCircle.liftIoc L 0 g)) t) (X t)) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ star (AddCircle.liftIoc L 0 g t) * x t := by
    filter_upwards [hg.coeFn_toLp, hX] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply', Complex.star_def]
  rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage L 0 (fun t ↦ star (AddCircle.liftIoc L 0 g t) * x t),
    zero_add, Complex.real_smul, Complex.ofReal_inv]
  congr 1; rw [intervalIntegral.integral_of_le hL.out.le, intervalIntegral.integral_of_le hL.out.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  rw [AddCircle.liftIoc_coe_apply (by rwa [zero_add])]

/-- Proposition 5.5 (ii) (Shannon sampling, Eq. (20)) for `f ∈ L²([0, L])` off `(2π/L)ℤ`. -/
theorem shannon_ii {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc 0 L)))
    {s : ℂ} (hs : ∀ n : ℤ, L * s ≠ 2 * Real.pi * n) :
    HasSum (fun n : ℤ ↦ fourierCoeffInterval L f n *
        (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)))
      (fourierReal (fSigma L f) s) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hf_ioc : MemLp f 2 (volume.restrict (Set.Ioc 0 (0 + L))) := by
    rwa [zero_add, Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  have hF₀ : MemLp (AddCircle.liftIoc L 0 f) 2 AddCircle.haarAddCircle :=
    hf_ioc.memLp_liftIoc.haarAddCircle
  let F := hF₀.toLp (AddCircle.liftIoc L 0 f)
  let g : ℝ → ℂ := fun y ↦
    star (Complex.exp (Complex.I * L * s / 2) * Complex.exp (-Complex.I * s * y))
  have hg_ioc : MemLp g 2 (volume.restrict (Set.Ioc 0 (0 + L))) := by
    rw [zero_add]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) L)) := ⟨by simp [Real.volume_Ioc]⟩
    refine MemLp.of_bound (by fun_prop : Continuous g).aestronglyMeasurable
      (‖Complex.exp (Complex.I * L * s / 2)‖ * Real.exp (|s.im| * L))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
    simp only [g, norm_star, norm_mul, Complex.norm_exp, show (-Complex.I * s * (y : ℂ)).re =
      s.im * y by simp [Complex.mul_re]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    calc s.im * y ≤ |s.im| * y := mul_le_mul_of_nonneg_right (le_abs_self _) hy.1.le
      _ ≤ |s.im| * L := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
  have hG₀ : MemLp (AddCircle.liftIoc L 0 g) 2 AddCircle.haarAddCircle :=
    hg_ioc.memLp_liftIoc.haarAddCircle
  let G := hG₀.toLp (AddCircle.liftIoc L 0 g)
  have hsum := ((innerSL ℂ G).hasSum (_root_.hasSum_fourier_series_L2 F)).mul_left (L : ℂ)
  have hG_F : (L : ℂ) * ((innerSL ℂ G) F) = fourierReal (fSigma L f) s := by
    change (L : ℂ) * inner ℂ G F = _
    rw [inner_liftIoc_eq hG₀ hF₀.coeFn_toLp, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul,
      fourierReal_fSigma_eq_intervalIntegral hL, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hy' : y ∈ Set.Ioc 0 (0 + L) := by rw [zero_add]; exact hy
    simp only [g, star_star, AddCircle.liftIoc_coe_apply hy']; ring
  have hG_mode (n : ℤ) : (L : ℂ) * ((innerSL ℂ G) (fourierCoeff F n • fourierLp 2 n)) =
      fourierCoeffInterval L f n * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) := by
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    change (L : ℂ) * (fourierCoeff F n * inner ℂ G (fourierLp 2 n)) = _
    rw [inner_liftIoc_eq hG₀ (coeFn_fourierLp 2 n)]
    have hcoeff : fourierCoeff F n = (L : ℂ)⁻¹ * fourierCoeffInterval L f n := by
      rw [fourierCoeff_congr_ae hF₀.coeFn_toLp, fourierCoeff_liftIoc_eq,
        fourierCoeffInterval_eq_fourierCoeffOn hL f n, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]
      congr 1; simp only [zero_add]
    have hmode : (L : ℂ) * ((L : ℂ)⁻¹ * ∫ y in (0 : ℝ)..L,
        star (g y) * (fourier n (y : AddCircle L))) =
        (L : ℂ) * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul,
        ← shannon_exp hL n (hs n), fourierReal_fSigma_eq_intervalIntegral hL,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp only [g, star_star, fourier_coe_apply]; ring
    calc (L : ℂ) * (fourierCoeff F n * ((L : ℂ)⁻¹ *
          ∫ y in (0 : ℝ)..L, star (g y) * fourier n (y : AddCircle L)))
        = fourierCoeff F n * ((L : ℂ) * ((L : ℂ)⁻¹ *
            ∫ y in (0 : ℝ)..L, star (g y) * fourier n (y : AddCircle L))) := by ring
      _ = ((L : ℂ)⁻¹ * fourierCoeffInterval L f n) *
            ((L : ℂ) * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi))) := by
          rw [hcoeff, hmode]
      _ = fourierCoeffInterval L f n * (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) := by
          have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
          linear_combination fourierCoeffInterval L f n *
            (Complex.sin (L * s / 2) / (L * s / 2 - n * Real.pi)) * inv_mul_cancel₀ hLℂ
  simpa only [hG_mode, hG_F] using hsum

/-! ### 5. Entireness and zeros of the indicator Fourier transform (Theorem 5.6 (ii)) -/

/-- Trigonometric polynomial supported on `[0, L]`: `∑ k, ξ_k exp(2π i k x / L)` on `[0, L]`
and `0` outside. -/
@[expose]
noncomputable def trigIndicator {N : ℕ} (L : ℝ) (ξ : IccInt N → ℝ) (x : ℝ) : ℂ :=
  if x ∈ Set.Icc 0 L then
    ∑ k : IccInt N, (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x / L)
  else 0

theorem trigIndicator_def {N : ℕ} (L : ℝ) (ξ : IccInt N → ℝ) :
    trigIndicator L ξ = fun x ↦ if x ∈ Set.Icc 0 L then
      ∑ k : IccInt N, (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x / L) else 0 := rfl

@[simp, grind =]
theorem trigIndicator_apply {N : ℕ} (L : ℝ) (ξ : IccInt N → ℝ) (x : ℝ) :
    trigIndicator L ξ x = if x ∈ Set.Icc 0 L then
      ∑ k : IccInt N, (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x / L) else 0 := rfl

/-- When `g` vanishes outside `[0, L]`, `fourierReal g s` reduces to the `[0, L]` interval
integral. -/
theorem fourierReal_of_support_Icc {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℂ}
    (hsupp : ∀ x, x ∉ Set.Icc 0 L → g x = 0) (s : ℂ) :
    fourierReal g s = ∫ x in (0 : ℝ)..L, g x * Complex.exp (-Complex.I * s * x) := by
  have hind : (fun x : ℝ ↦ g x * Complex.exp (-Complex.I * s * x)) =
      (Set.Icc 0 L).indicator (fun x ↦ g x * Complex.exp (-Complex.I * s * x)) := by
    ext x; by_cases hx : x ∈ Set.Icc 0 L <;> simp [hx, hsupp x]
  conv_lhs => rw [fourierReal_def, hind]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]

/-- Any `L¹([0, L])` function extended by `0` outside `[0, L]` has an entire Fourier transform. -/
theorem differentiable_fourierReal_of_integrableOn_Icc {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc 0 L)) (hsupp : ∀ x, x ∉ Set.Icc 0 L → g x = 0) :
    Differentiable ℂ (fun s ↦ fourierReal g s) := by
  simp_rw [fourierReal_of_support_Icc hL hsupp]; intro s₀
  let F : ℂ → ℝ → ℂ := fun s x ↦ g x * Complex.exp (-Complex.I * s * x)
  let F' : ℂ → ℝ → ℂ := fun s x ↦ g x * (-Complex.I * x * Complex.exp (-Complex.I * s * x))
  let bound : ℝ → ℝ := fun x ↦ ‖g x‖ * (L * Real.exp ((‖s₀‖ + 1) * L))
  have hg_int : IntervalIntegrable g volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr hg
  have hmeas (s : ℂ) : AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc 0 L)) := by
    rw [Set.uIoc_of_le hL]
    exact hg_int.1.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * s * x)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F s₀) volume 0 L := hg_int.mul_continuousOn (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.uIoc 0 L)) := by
    rw [Set.uIoc_of_le hL]
    exact hg_int.1.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦
        -Complex.I * x * Complex.exp (-Complex.I * s₀ * x)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 L → ∀ s ∈ Metric.ball s₀ 1, ‖F' s t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t ht s hs ↦ ?_
    rw [Set.uIoc_of_le hL] at ht
    have hsim : |s.im| ≤ ‖s₀‖ + 1 := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      calc |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        _ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + 1 := by linarith
    have hexp_le : ‖Complex.exp (-Complex.I * s * t)‖ ≤ Real.exp ((‖s₀‖ + 1) * L) := by
      rw [Complex.norm_exp, show (-Complex.I * s * (t : ℂ)).re = s.im * t by simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le)
        (mul_le_mul hsim ht.2 ht.1.le (by positivity)))
    calc ‖F' s t‖
        = ‖g t‖ * (‖(-Complex.I : ℂ)‖ * ‖(t : ℂ)‖ * ‖Complex.exp (-Complex.I * s * t)‖) := by
          simp only [F', norm_mul]
      _ ≤ ‖g t‖ * (1 * L * Real.exp ((‖s₀‖ + 1) * L)) := by
          gcongr
          · simp
          · simpa [Real.norm_of_nonneg ht.1.le] using ht.2
      _ = bound t := by simp only [bound, one_mul]
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 L → ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun x ↦ F x t) (F' s t) s := Filter.Eventually.of_forall fun t _ s _ ↦ by
    dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℂ ↦ -Complex.I * y * (t : ℂ)) (-Complex.I * (t : ℂ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-Complex.I)).mul_const (t : ℂ)
    convert h1.cexp.const_mul (g t) using 1; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ one_pos) (Filter.Eventually.of_forall hmeas) hF_int hF'_meas
    h_bound (hg_int.norm.mul_const _) h_diff).2.differentiableAt

/-- Entireness of `s ↦ fourierReal (trigIndicator L ξ) s` for `0 < L`. -/
theorem differentiable_fourierReal_trigIndicator {N : ℕ} {L : ℝ} (hL : 0 < L)
    (ξ : IccInt N → ℝ) : Differentiable ℂ (fun s ↦ fourierReal (trigIndicator L ξ) s) := by
  refine differentiable_fourierReal_of_integrableOn_Icc hL.le ?_ (fun x hx ↦ by
    simp [trigIndicator_apply, hx])
  exact (ContinuousOn.congr (f := fun x : ℝ ↦
    ∑ k : IccInt N, (ξ k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * x / L))
    (Continuous.continuousOn (by fun_prop))
    (fun x hx ↦ by simp [trigIndicator_apply, hx])).integrableOn_Icc

private lemma fourierReal_trigIndicator_sum {N : ℕ} {L : ℝ} (hL : 0 < L) (ξ : IccInt N → ℝ)
    (s : ℂ) :
    fourierReal (trigIndicator L ξ) s = ∑ k : IccInt N, (ξ k : ℂ) * ∫ x in (0 : ℝ)..L,
      Complex.exp (2 * Real.pi * Complex.I * k * x / L) * Complex.exp (-Complex.I * s * x) := by
  rw [fourierReal_of_support_Icc hL.le (fun x hx ↦ by simp [trigIndicator_apply, hx])]
  have hcongr : ∫ x in (0 : ℝ)..L, trigIndicator L ξ x * Complex.exp (-Complex.I * s * x) =
      ∫ x in (0 : ℝ)..L, ∑ k : IccInt N,
        (ξ k : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * k * x / L) *
          Complex.exp (-Complex.I * s * x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx
    simp only [trigIndicator_apply, hx, ↓reduceIte, Finset.sum_mul, mul_assoc]
  rw [hcongr, intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 L]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Explicit formula Eq. (20) / line 1300 for `fourierReal (trigIndicator L ξ) s` off the
grid `L s = 2π k`. -/
theorem fourierReal_trigIndicator_eq {N : ℕ} {L : ℝ} (hL : 0 < L) (ξ : IccInt N → ℝ) {s : ℂ}
    (hs : ∀ k : IccInt N, L * s ≠ 2 * Real.pi * k) :
    fourierReal (trigIndicator L ξ) s =
      2 * L * Complex.exp (-Complex.I * L * s / 2) * Complex.sin (L * s / 2) *
        ∑ k : IccInt N, (ξ k : ℂ) / (L * s - 2 * Real.pi * k) := by
  rw [fourierReal_trigIndicator_sum hL ξ s, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral_exp_fourier_ne hL k (hs k)]; ring

private lemma sin_grid_eq_zero {L : ℝ} (hL : 0 < L) (m : ℤ) :
    Complex.sin (L * (2 * Real.pi * (m : ℂ) / L) / 2) = 0 := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [show (L : ℂ) * (2 * Real.pi * (m : ℂ) / L) / 2 = (m : ℤ) * (Real.pi : ℂ) by field_simp]
  exact Complex.sin_int_mul_pi m

/-- Value of `fourierReal (trigIndicator L ξ)` at `s = 2π j / L` (`j ∈ IccInt N`). -/
theorem fourierReal_trigIndicator_at_grid {N : ℕ} {L : ℝ} (hL : 0 < L) (ξ : IccInt N → ℝ)
    (j : IccInt N) :
    fourierReal (trigIndicator L ξ) (2 * Real.pi * (j : ℂ) / L) = L * (ξ j : ℂ) := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [fourierReal_trigIndicator_sum hL ξ _, Finset.sum_eq_single j]
  · rw [intervalIntegral_exp_fourier_eq hL j (by field_simp), mul_comm]
  · intro k _ hkj
    have hne : (L : ℂ) * (2 * Real.pi * (j : ℂ) / L) ≠ 2 * Real.pi * (k : ℂ) := fun heq ↦ hkj <|
      Subtype.ext (Int.cast_injective (mul_left_cancel₀
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (by simpa [mul_div_cancel₀ _ hLℂ] using heq))).symm
    rw [intervalIntegral_exp_fourier_ne hL k hne, sin_grid_eq_zero hL j]; simp
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Value of `fourierReal (trigIndicator L ξ)` at `s = 2π m / L` for `m ∉ [-N, N]`: `0`. -/
theorem fourierReal_trigIndicator_outside_grid {N : ℕ} {L : ℝ} (hL : 0 < L)
    (ξ : IccInt N → ℝ) {m : ℤ} (hm : m ∉ Finset.Icc (-(N : ℤ)) N) :
    fourierReal (trigIndicator L ξ) (2 * Real.pi * (m : ℂ) / L) = 0 := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hne : ∀ k : IccInt N, (L : ℂ) * (2 * Real.pi * (m : ℂ) / L) ≠ 2 * Real.pi * k :=
    fun k heq ↦ hm <| (Int.cast_injective (mul_left_cancel₀
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by simpa [mul_div_cancel₀ _ hLℂ] using heq))) ▸ k.2
  rw [fourierReal_trigIndicator_eq hL ξ hne, sin_grid_eq_zero hL m]; simp

/-- **Theorem 5.6 (ii)** for general `L > 0`: every complex zero of
`fourierReal (trigIndicator L ξ)` is real. -/
theorem finmain_ii {N : ℕ} {L : ℝ} (hL : 0 < L) {a b ξ : IccInt N → ℝ}
    (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix (diracSpec N) a b).PosSemidef)
    (hker_dim :
      Module.finrank ℝ (LinearMap.ker (specActionMatrix (diracSpec N) a b).mulVecLin) = 1)
    (hξ_ne : ξ ≠ 0) (hξ_ker : specActionMatrix (diracSpec N) a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) :
    ∀ z : ℂ, fourierReal (trigIndicator L ξ) z = 0 → z.im = 0 := by
  intro z hz
  by_cases hgrid : ∃ m : ℤ, L * z = 2 * Real.pi * m
  · obtain ⟨m, hm⟩ := hgrid
    have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [show z = ((2 * Real.pi * m / L : ℝ) : ℂ) by push_cast; rw [← hm]; field_simp,
      Complex.ofReal_im]
  · have hk : ∀ k : IccInt N, (L : ℂ) * z ≠ 2 * Real.pi * k := fun k hk ↦ hgrid ⟨k, hk⟩
    rw [fourierReal_trigIndicator_eq hL ξ hk] at hz
    have hsin_ne : Complex.sin (L * z / 2) ≠ 0 := by
      rw [ne_eq, Complex.sin_eq_zero_iff]; rintro ⟨m, hm⟩
      exact hgrid ⟨m, by linear_combination 2 * hm⟩
    have hpref_ne : (2 : ℂ) * L * Complex.exp (-Complex.I * L * z / 2) *
        Complex.sin (L * z / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne'))
        (Complex.exp_ne_zero _)) hsin_ne
    have hsum0 := (mul_eq_zero.mp hz).resolve_left hpref_ne
    let s : ℂ := L * z / (2 * Real.pi)
    have hs_ne : ∀ k : IccInt N, s - (k : ℂ) ≠ 0 := fun k hsk ↦ hk k <| by
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      calc (L : ℂ) * z = s * (2 * Real.pi) := by simp only [s]; field_simp
        _ = (k : ℂ) * (2 * Real.pi) := by rw [sub_eq_zero.mp hsk]
        _ = 2 * Real.pi * k := by ring
    have hlag0 : lagrangeKernelPoly (diracSpec N) ξ s = 0 := by
      have hlag : lagrangeKernelPoly (diracSpec N) ξ s =
          -(∏ j : IccInt N, (((j : ℤ) : ℂ) - s)) *
            ∑ k : IccInt N, (ξ k : ℂ) / (s - (k : ℂ)) := by
        simp only [lagrangeKernelPoly_def, diracSpec_apply, Complex.ofReal_intCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfac := Finset.mul_prod_erase Finset.univ (fun j : IccInt N ↦ ((j : ℤ) : ℂ) - s)
          (Finset.mem_univ k)
        have hsk := hs_ne k
        rw [← hfac]; field_simp; ring
      have hsum_s : (∑ k : IccInt N, (ξ k : ℂ) / (s - (k : ℂ))) = 0 := by
        have : (∑ k : IccInt N, (ξ k : ℂ) / (s - (k : ℂ))) =
            (2 * Real.pi : ℂ) * ∑ k : IccInt N, (ξ k : ℂ) / (L * z - 2 * Real.pi * k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [s]; field_simp [Real.pi_ne_zero]
        rw [this, hsum0, mul_zero]
      rw [hlag, hsum_s, mul_zero]
    have hsim := finmain_i hb hQ_psd hker_dim hξ_ne hξ_ker hξ_even s hlag0
    rw [show z = ((2 * Real.pi / L : ℝ) : ℂ) * s by
      simp only [s]; push_cast; field_simp [hL.ne', Real.pi_ne_zero],
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsim, mul_zero, zero_mul, add_zero]

/-- **Theorem 5.6 (ii)** (`L = 1` specialization, lines 1278–1282). -/
theorem finmain_ii_one {N : ℕ} {a b ξ : IccInt N → ℝ} (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix (diracSpec N) a b).PosSemidef)
    (hker_dim :
      Module.finrank ℝ (LinearMap.ker (specActionMatrix (diracSpec N) a b).mulVecLin) = 1)
    (hξ_ne : ξ ≠ 0) (hξ_ker : specActionMatrix (diracSpec N) a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) :
    ∀ z : ℂ, fourierReal (trigIndicator 1 ξ) z = 0 → z.im = 0 :=
  finmain_ii one_pos hb hQ_psd hker_dim hξ_ne hξ_ker hξ_even

/-! ### 6. Concrete `N = 1` positive witness and sharpness witnesses -/

/-- Positive witness parameter `a` on `IccInt 1`: constant `2`. -/
@[expose]
def witnessA : IccInt 1 → ℝ := fun _ ↦ 2

theorem witnessA_def : witnessA = fun _ : IccInt 1 ↦ (2 : ℝ) := rfl

@[simp, grind =]
theorem witnessA_apply (j : IccInt 1) : witnessA j = 2 := rfl

/-- Positive witness parameter `b` on `IccInt 1`: `b j = -j`. -/
@[expose]
def witnessB : IccInt 1 → ℝ := fun j ↦ -(j : ℝ)

theorem witnessB_def : witnessB = fun j : IccInt 1 ↦ -(j : ℝ) := rfl

@[simp, grind =]
theorem witnessB_apply (j : IccInt 1) : witnessB j = -((j : ℤ) : ℝ) := rfl

/-- Positive witness kernel vector `ξ` on `IccInt 1`: constant `1` (note `e_0 ∉ ker Q`). -/
@[expose]
def witnessXi : IccInt 1 → ℝ := fun _ ↦ 1

theorem witnessXi_def : witnessXi = fun _ : IccInt 1 ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem witnessXi_apply (j : IccInt 1) : witnessXi j = 1 := rfl

private lemma sum_iccInt_one {R : Type*} [AddCommMonoid R] (f : IccInt 1 → R) :
    ∑ k : IccInt 1, f k = f ⟨-1, by decide⟩ + f (zeroIccInt 1) + f ⟨1, by decide⟩ := by
  let e : Fin 3 ≃ IccInt 1 :=
    { toFun := fun k ↦ match k with | 0 => ⟨-1, by decide⟩ | 1 => zeroIccInt 1 | 2 => ⟨1, by decide⟩
      invFun := fun k ↦ if k = ⟨-1, by decide⟩ then 0 else if k = zeroIccInt 1 then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> decide
      right_inv := fun ⟨k, hk⟩ ↦ by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        norm_num at hk1 hk2; interval_cases k <;> exact Subtype.ext rfl }
  rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl), Fin.sum_univ_three]; rfl

private lemma lagrangeKernelPoly_iccInt_one (ξ : IccInt 1 → ℝ) (s : ℂ) :
    lagrangeKernelPoly (diracSpec 1) ξ s =
      (ξ ⟨-1, by decide⟩ : ℂ) * ((0 - s) * (1 - s)) +
        (ξ (zeroIccInt 1) : ℂ) * ((-1 - s) * (1 - s)) +
        (ξ ⟨1, by decide⟩ : ℂ) * ((-1 - s) * (0 - s)) := by
  have he (k : IccInt 1) :
      ∏ j ∈ Finset.univ.erase k, ((diracSpec 1 j : ℂ) - s) =
        if k = ⟨-1, by decide⟩ then (0 - s) * (1 - s)
        else if k = zeroIccInt 1 then (-1 - s) * (1 - s) else (-1 - s) * (0 - s) := by
    rcases k with ⟨k, hk⟩; obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    norm_num at hk1 hk2; interval_cases k
    · have hp : Finset.univ.erase (⟨-1, hk⟩ : IccInt 1) =
          {zeroIccInt 1, ⟨1, by decide⟩} := by
        ext ⟨a, ha⟩; obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha; norm_num at ha1 ha2
        simp [Finset.mem_erase, Subtype.ext_iff]; omega
      rw [hp, Finset.prod_pair (by decide : (zeroIccInt 1 : IccInt 1) ≠ ⟨1, by decide⟩)]
      simp [diracSpec_apply, zeroIccInt_val]
    · have hp : Finset.univ.erase (⟨0, hk⟩ : IccInt 1) =
          {⟨-1, by decide⟩, ⟨1, by decide⟩} := by
        ext ⟨a, ha⟩; obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha; norm_num at ha1 ha2
        simp [Finset.mem_erase, Subtype.ext_iff]; omega
      rw [hp, Finset.prod_pair (by decide : (⟨-1, by decide⟩ : IccInt 1) ≠ ⟨1, by decide⟩)]
      simp [Subtype.ext_iff, diracSpec_apply]
    · have hp : Finset.univ.erase (⟨1, hk⟩ : IccInt 1) =
          {⟨-1, by decide⟩, zeroIccInt 1} := by
        ext ⟨a, ha⟩; obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha; norm_num at ha1 ha2
        simp [Finset.mem_erase, Subtype.ext_iff]; omega
      rw [hp, Finset.prod_pair (by decide : (⟨-1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1)]
      simp [Subtype.ext_iff, diracSpec_apply]
  rw [lagrangeKernelPoly_def, sum_iccInt_one]
  simp only [he, ↓reduceIte, show (zeroIccInt 1 : IccInt 1) ≠ ⟨-1, by decide⟩ by decide,
    show (⟨1, by decide⟩ : IccInt 1) ≠ ⟨-1, by decide⟩ by decide,
    show (⟨1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 by decide]

private lemma witnessN1_Q_apply (i j : IccInt 1) :
    specActionMatrix (diracSpec 1) witnessA witnessB i j = if i = j then 2 else -1 := by
  rw [specActionMatrix_apply]; by_cases hij : i = j
  · simp [hij]
  · have hne : ((i : ℤ) : ℝ) - ((j : ℤ) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr ((diracSpec_injective 1).ne hij)
    simp only [hij, ↓reduceIte, witnessB_apply, diracSpec_apply]
    rw [show -((i : ℤ) : ℝ) - -((j : ℤ) : ℝ) = -(((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)) by ring,
      neg_div, div_self hne]

private lemma witnessN1_Q_dotProduct (x : IccInt 1 → ℝ) :
    dotProduct x (specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ x) =
      (x ⟨-1, by decide⟩ - x (zeroIccInt 1)) ^ 2 +
        (x (zeroIccInt 1) - x ⟨1, by decide⟩) ^ 2 +
        (x ⟨-1, by decide⟩ - x ⟨1, by decide⟩) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, sum_iccInt_one, witnessN1_Q_apply]
  have h12 : (⟨-1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 := by decide
  have h23 : zeroIccInt 1 ≠ (⟨1, by decide⟩ : IccInt 1) := by decide
  have h13 : (⟨-1, by decide⟩ : IccInt 1) ≠ ⟨1, by decide⟩ := by decide
  simp only [↓reduceIte, h12, h12.symm, h23, h23.symm, h13, h13.symm]; ring

/-- The concrete `N = 1` matrix `Q` (`2 I - |η⟩⟨η|` on `IccInt 1`) is positive semidefinite. -/
theorem witnessN1_Q_posSemidef :
    (specActionMatrix (diracSpec 1) witnessA witnessB).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_specActionMatrix _ _ _) fun x ↦ by
    simpa [star_trivial, witnessN1_Q_dotProduct] using by positivity

private lemma witnessN1_xi_props :
    (∀ i, witnessB (negIccInt i) = -witnessB i) ∧ witnessXi ≠ 0 ∧
      specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ witnessXi = 0 ∧
      gradingMap 1 *ᵥ witnessXi = witnessXi := by
  refine ⟨fun i ↦ by simp,
    fun h ↦ by simpa using congrFun h (zeroIccInt 1), ?_,
    funext fun i ↦ by simp⟩
  ext ⟨i, hi⟩; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi; norm_num at hi1 hi2
  simp only [Matrix.mulVec, dotProduct, sum_iccInt_one, witnessN1_Q_apply, witnessXi_apply, mul_one,
    Pi.zero_apply]
  interval_cases i <;> simp only [Subtype.ext_iff] <;> norm_num

/-- The kernel of the `N = 1` witness matrix `Q` is 1-dimensional (spanned by `witnessXi`). -/
theorem witnessN1_ker_finrank :
    Module.finrank ℝ (LinearMap.ker (specActionMatrix (diracSpec 1) witnessA witnessB).mulVecLin) =
      1 := by
  have hker_eq : LinearMap.ker (specActionMatrix (diracSpec 1) witnessA witnessB).mulVecLin =
      Submodule.span ℝ {witnessXi} := by
    apply le_antisymm
    · intro x hx
      have hmul0 : specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ x = 0 :=
        LinearMap.mem_ker.mp hx
      have hdot : dotProduct x (specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ x) = 0 := by
        rw [hmul0, dotProduct_zero]
      rw [witnessN1_Q_dotProduct] at hdot
      have h12 : x ⟨-1, by decide⟩ = x (zeroIccInt 1) := by
        nlinarith [sq_nonneg (x (zeroIccInt 1) - x ⟨1, by decide⟩),
          sq_nonneg (x ⟨-1, by decide⟩ - x ⟨1, by decide⟩)]
      have h23 : x (zeroIccInt 1) = x ⟨1, by decide⟩ := by
        nlinarith [sq_nonneg (x ⟨-1, by decide⟩ - x (zeroIccInt 1)),
          sq_nonneg (x ⟨-1, by decide⟩ - x ⟨1, by decide⟩)]
      rw [Submodule.mem_span_singleton]
      refine ⟨x (zeroIccInt 1), funext fun ⟨k, hk⟩ ↦ ?_⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; norm_num at hk1 hk2
      interval_cases k
      · simp [h12, show (⟨-1, hk⟩ : IccInt 1) = ⟨-1, by decide⟩ from rfl]
      · simp [show (⟨0, hk⟩ : IccInt 1) = zeroIccInt 1 from rfl]
      · simp [h23, show (⟨1, hk⟩ : IccInt 1) = ⟨1, by decide⟩ from rfl]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact witnessN1_xi_props.2.2.1
  rw [hker_eq, finrank_span_singleton witnessN1_xi_props.2.1]

/-- The `N = 1` witness exercises the generic case `e_0 ∉ ker Q`. -/
theorem witnessN1_e0_not_mem_ker :
    specActionMatrix (diracSpec 1) witnessA witnessB *ᵥ Pi.single (zeroIccInt 1) 1 ≠ 0 := by
  intro h
  have h0 := congrFun h (zeroIccInt 1)
  simp only [Matrix.mulVec, dotProduct, sum_iccInt_one, witnessN1_Q_apply, Pi.zero_apply] at h0
  have h12 : (⟨-1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 := by decide
  have h23 : zeroIccInt 1 ≠ (⟨1, by decide⟩ : IccInt 1) := by decide
  simp [h12.symm, h23] at h0

/-- Explicit formula `P(s) = 3 s^2 - 1` and real-roots conclusion of `finmain_i` for the
concrete `N = 1` witness. -/
theorem witnessN1_finmain_i (s : ℂ) :
    lagrangeKernelPoly (diracSpec 1) witnessXi s = 3 * s ^ 2 - 1 ∧
      (lagrangeKernelPoly (diracSpec 1) witnessXi s = 0 → s.im = 0) := by
  obtain ⟨hb, hxi_ne, hxi_ker, hxi_even⟩ := witnessN1_xi_props
  refine ⟨?_, finmain_i hb witnessN1_Q_posSemidef witnessN1_ker_finrank hxi_ne hxi_ker hxi_even s⟩
  rw [lagrangeKernelPoly_iccInt_one]; simp; ring

/-- Verification of `finmain_ii_one` for the concrete `N = 1` witness. -/
theorem witnessN1_finmain_ii (z : ℂ) :
    fourierReal (trigIndicator 1 witnessXi) z = 0 → z.im = 0 := by
  obtain ⟨hb, hxi_ne, hxi_ker, hxi_even⟩ := witnessN1_xi_props
  exact finmain_ii_one hb witnessN1_Q_posSemidef witnessN1_ker_finrank hxi_ne hxi_ker hxi_even z

/-- Sharpness witness (Formalization Note 4, Lemma 5.7): `Q` need not commute with `γ` when `a`
is not even. -/
theorem not_comm_grading_of_a_not_even :
    ∃ (a : IccInt 1 → ℝ),
      specActionMatrix (diracSpec 1) a 0 * gradingMap 1 ≠
        gradingMap 1 * specActionMatrix (diracSpec 1) a 0 := by
  let a : IccInt 1 → ℝ := fun j ↦ (j : ℝ)
  refine ⟨a, fun h ↦ ?_⟩
  have he := congrArg (fun M ↦ M ⟨1, by decide⟩ ⟨-1, by decide⟩) h
  have hneg1 : negIccInt (⟨1, by decide⟩ : IccInt 1) = ⟨-1, by decide⟩ := rfl
  have hneg2 : negIccInt (⟨-1, by decide⟩ : IccInt 1) = ⟨1, by decide⟩ := rfl
  have h12 : (⟨1, by decide⟩ : IccInt 1) ≠ ⟨-1, by decide⟩ := by decide
  have h10 : (⟨1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 := by decide
  have hm10 : (⟨-1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 := by decide
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_iccInt_one, sum_iccInt_one] at he
  simp only [specActionMatrix_apply, gradingMap_apply, hneg1, hneg2, ↓reduceIte, h12, h12.symm,
    h10, hm10.symm, h10.symm, a, Pi.zero_apply] at he
  norm_num at he

/-- Sharpness witness (Formalization Note 4, Theorem 5.6 & Proposition 5.10): for `ξ = 0`,
`lagrangeKernelPoly` vanishes at `I` (`im ≠ 0`), showing `ξ ≠ 0` is essential. -/
theorem lagrangeKernelPoly_zero_I (N : ℕ) (lam : IccInt N → ℝ) :
    lagrangeKernelPoly lam 0 Complex.I = 0 ∧ Complex.I.im ≠ 0 :=
  ⟨by simp [lagrangeKernelPoly_def], by simp⟩

/-- Sharpness witness: dropping `finrank (ker Q) = 1` (`Q = 0`, `finrank = 3`) breaks
`finmain_i`, since `ξ₁ = (1, -1, 1)` gives `P(s) = s^2 + 1` with root `I`. -/
theorem not_finmain_of_ker_finrank_ne_one :
    let a : IccInt 1 → ℝ := 0
    let b : IccInt 1 → ℝ := 0
    let ξ₁ : IccInt 1 → ℝ := fun j ↦ if j = zeroIccInt 1 then -1 else 1
    (specActionMatrix (diracSpec 1) a b).PosSemidef ∧
      (∀ i, a (negIccInt i) = a i) ∧ (∀ i, b (negIccInt i) = -b i) ∧
      ξ₁ ≠ 0 ∧ specActionMatrix (diracSpec 1) a b *ᵥ ξ₁ = 0 ∧ gradingMap 1 *ᵥ ξ₁ = ξ₁ ∧
      lagrangeKernelPoly (diracSpec 1) ξ₁ Complex.I = 0 ∧ Complex.I.im ≠ 0 := by
  intro a b ξ₁
  have hQ0 : specActionMatrix (diracSpec 1) a b = 0 := by
    ext i j; simp [a, b, specActionMatrix_apply]
  refine ⟨by rw [hQ0]; exact Matrix.PosSemidef.zero, fun _ ↦ rfl, fun _ ↦ by simp [b],
    fun h ↦ by simpa [ξ₁] using congrFun h (zeroIccInt 1), by simp [hQ0], ?_, ?_, by simp⟩
  · ext i; simp only [gradingMap_mulVec_apply, ξ₁]; by_cases hi : i = zeroIccInt 1
    · subst hi; simp
    · simp [hi, show negIccInt i ≠ zeroIccInt 1 from fun h ↦ hi (by
        simpa using congrArg negIccInt h)]
  · rw [lagrangeKernelPoly_iccInt_one]
    simp only [ξ₁, ↓reduceIte, show (⟨-1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 by decide,
      show (⟨1, by decide⟩ : IccInt 1) ≠ zeroIccInt 1 by decide]
    simp only [Complex.ofReal_one, Complex.ofReal_neg]
    ring_nf; rw [Complex.I_sq]; norm_num

end Papers.arxiv_2511_23257
