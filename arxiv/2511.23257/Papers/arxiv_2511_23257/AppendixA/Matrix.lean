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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Papers.arxiv_2511_23257.QuadraticForm

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.Support

/-!
# Appendix A: Matrix Elements, Rank-4 Decomposition, and Periodic Convolution (`arXiv:2511.23257v1`)

Formalization of the matrix-level and periodic-convolution identities in the first half of
Appendix A of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes
of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1524–1611),
built on `Mathlib`, `TauCeti`, `PaperLib`, and `QuadraticForm`.

## Main declarations

- **Shared elementary and exponential integral helpers**: `sq_ne_one_of_ne`, `ofReal_sin_eq_exp`,
  `integral_exp_int_mul`.
- **Distribution Eq. (29), function `psiAppA` & derivative**: `simpleDist`,
  `simpleDist_def`, `dsupport_simpleDist_subset`, `psiAppA`, `psiAppA_def`,
  `psiDist_simpleDist`, `psiAppA_eq_of_sq_ne_one`, `psiAppA_one`, `psiAppA_neg_one`,
  `psiAppA_intCast_of_ne_one`, `hasDerivAt_psiAppA`, `hasDerivAt_psiAppA_of_sq_ne_one`,
  `deriv_psiAppA_intCast_of_ne_one`, `deriv_psiAppA_one`, `deriv_psiAppA_neg_one`.
- **Matrix `μ` & `quadFormMatrix (simpleDist b) 1`**: `muEntry`, `muEntry_def`, `muEntry_symm`,
  `quadFormMatrix_simpleDist_eq_div_sub`, `quadFormMatrix_simpleDist_eq_deriv`,
  `quadFormMatrix_simpleDist`.
- **Rank-4 decomposition & `α`**: `xiCoeff`, `xiCoeff_def`, `etaCoeff`, `etaCoeff_def`, `xiFun`,
  `xiFun_def`, `etaFun`, `etaFun_def`, `star_xiFun`, `fourierCoeffOn_xiFun`,
  `fourierCoeffOn_etaFun`, `sum_Icc_xiCoeff_mul_etaCoeff`, `tendsto_sum_Icc_xiCoeff_mul_etaCoeff`,
  `hasSum_xiCoeff_mul_etaCoeff`, `integral_star_xiFun_mul_etaFun`, `dDiag`, `dDiag_def`, `rEntry`,
  `rEntry_def`, `muEntry_eq_dDiag_add_rEntry`, `alphaPer`, `alphaPer_def`, `alphaPer_periodic`,
  `alphaPer_eq_on_Ico`, `fourierCoeffOn_alphaPer`, `integral_sub_half_mul_sin_mul_cos`,
  `integral_alphaPer_sub_mul_exp`.

## Source correspondence

Coverage of `Araki-final-oct25.tex`, Appendix A (
lines 1524–1611):
- Distribution Eq. (29) and function `ψ` (`lines 1527–1539`): `simpleDist`,
  `dsupport_simpleDist_subset`, `psiAppA`, `psiDist_simpleDist`, `psiAppA_eq_of_sq_ne_one`,
  `psiAppA_one`, `psiAppA_neg_one`, `psiAppA_intCast_of_ne_one`, `hasDerivAt_psiAppA`,
  `hasDerivAt_psiAppA_of_sq_ne_one`, `deriv_psiAppA_intCast_of_ne_one`, `deriv_psiAppA_one`,
  `deriv_psiAppA_neg_one`.
- Lemma A.1 (`lines 1540–1554`): `muEntry`, `muEntry_symm`,
  `quadFormMatrix_simpleDist_eq_div_sub`, `quadFormMatrix_simpleDist_eq_deriv`,
  `quadFormMatrix_simpleDist`.
- Rank-4 decomposition `μ = D + R` and periodic convolution kernel `α` (`lines 1574–1611`):
  `xiCoeff`, `etaCoeff`, `xiFun`, `etaFun`, `star_xiFun`, `fourierCoeffOn_xiFun`,
  `fourierCoeffOn_etaFun`, `sum_Icc_xiCoeff_mul_etaCoeff`, `tendsto_sum_Icc_xiCoeff_mul_etaCoeff`,
  `hasSum_xiCoeff_mul_etaCoeff`, `integral_star_xiFun_mul_etaFun`, `dDiag`, `rEntry`,
  `muEntry_eq_dDiag_add_rEntry`, `alphaPer`, `alphaPer_periodic`, `fourierCoeffOn_alphaPer`,
  `integral_sub_half_mul_sin_mul_cos`, `integral_alphaPer_sub_mul_exp`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ComplexConjugate Distributions

namespace Papers.arxiv_2511_23257.AppendixA

/-! ### Shared elementary and exponential integral helpers -/

/-- For a real number `x` distinct from `1` and `-1`, the denominator `1 - x ^ 2` is nonzero. -/
theorem sq_ne_one_of_ne {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) : 1 - x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (show (1 - x) * (1 + x) = 0 by linear_combination h) with h1 | h2
  · exact hx1 (by linarith)
  · exact hx2 (by linarith)

/-- Complex exponential representation `(Real.sin θ : ℂ) = (exp (i θ) - exp (-i θ)) / (2 i)`. -/
theorem ofReal_sin_eq_exp (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp (Complex.I * θ) - Complex.exp (-Complex.I * θ)) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, show -(θ : ℂ) * Complex.I = -(Complex.I * θ) by ring,
    show (θ : ℂ) * Complex.I = Complex.I * θ by ring,
    show -Complex.I * (θ : ℂ) = -(Complex.I * θ) by ring]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp; linear_combination (Complex.exp (-(Complex.I * θ)) - Complex.exp (Complex.I * θ)) * hI

/-- Orthogonality integral `∫_0^1 exp(-2π i m x) exp(2π i k x) dx = δ_{m, k}` for `m, k : ℤ`. -/
theorem integral_exp_int_mul (m k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * m * x) *
        Complex.exp (2 * Real.pi * Complex.I * k * x) = if m = k then 1 else 0 := by
  have hcongr :
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * m * x) *
          Complex.exp (2 * Real.pi * Complex.I * k * x)) =
        fun x : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (k - m : ℤ)) * x) := by
    ext x
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcongr]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hc : (2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hmk)))
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ)) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show 2 * Real.pi * Complex.I * ((k - m : ℤ) : ℂ) =
          ((k - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I (k - m)
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div,
      ite_eq_right_iff.mpr (fun h ↦ (hmk h).elim)]

/-! ### Part 1: Distribution Eq. (29), function `psiAppA`, and its derivative -/

/-- Distribution Eq. (29) on `[0, 1]`: `δ_0(x) + 2π b sin(2π x)`. -/
@[expose] def simpleDist (b : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.delta (0 : ℝ) +
    intervalFunDist 1 (fun y ↦ 2 * Real.pi * b * Real.sin (2 * Real.pi * y))

/-- Definitional formula for `simpleDist`. -/
theorem simpleDist_def (b : ℝ) :
    simpleDist b = Distribution.delta (0 : ℝ) +
      intervalFunDist 1 (fun y ↦ 2 * Real.pi * b * Real.sin (2 * Real.pi * y)) := rfl

/-- The distributional support of `simpleDist b` is contained in `[0, 1]`. -/
theorem dsupport_simpleDist_subset (b : ℝ) :
    Distribution.dsupport (simpleDist b) ⊆ Set.Icc 0 1 := by
  rw [simpleDist_def]
  exact (Distribution.dsupport_add_subset ⇑(Distribution.delta (0 : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ))
    ⇑(intervalFunDist 1 (fun y ↦ 2 * Real.pi * b * Real.sin (2 * Real.pi * y)))).trans
    (Set.union_subset (dsupport_delta_zero_subset_Icc zero_le_one)
      (dsupport_intervalFunDist_subset 1 _))

/-- The function `ψ(x) = sin(2πx)/π + 2b ∫_0^1 sin(2πy) sin(2πx(1 - y)) dy` associated with the
distribution `δ_0(x) + 2πb sin(2πx)` on `[0, 1]`. -/
@[expose] def psiAppA (b x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) / Real.pi +
    2 * b * ∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y))

/-- Definitional formula for `psiAppA`. -/
theorem psiAppA_def (b x : ℝ) :
    psiAppA b x = Real.sin (2 * Real.pi * x) / Real.pi +
      2 * b * ∫ y in (0 : ℝ)..1,
        Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y)) := rfl

/-- Pairing `simpleDist b` with the sine kernel reproduces `psiAppA b`. -/
theorem psiDist_simpleDist (b x : ℝ) : psiDist (simpleDist b) 1 x = psiAppA b x := by
  rw [psiDist_def, simpleDist_def, pairInterval_add_left,
    pairInterval_delta_zero zero_le_one (by fun_prop),
    pairInterval_intervalFunDist zero_le_one (by fun_prop) (by fun_prop), psiAppA_def]
  simp only [div_one, sub_zero, mul_one, mul_add]
  have hcongr :
      (fun y : ℝ ↦ 2 * Real.pi * b * Real.sin (2 * Real.pi * y) *
        Real.sin (2 * Real.pi * x * (1 - y))) =
        fun y : ℝ ↦ (2 * Real.pi * b) *
          (Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y))) :=
    funext fun y ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private theorem integral_sin_mul_sin_eq {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    ∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y)) =
      Real.sin (2 * Real.pi * x) / (2 * Real.pi * (1 - x ^ 2)) := by
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hx2' : 1 + x ≠ 0 := by intro h; exact hx2 (by linarith)
  have hsq : 1 - x ^ 2 ≠ 0 := sq_ne_one_of_ne hx1 hx2
  let F : ℝ → ℝ := fun y ↦
    (Real.sin (2 * Real.pi * (1 + x) * y - 2 * Real.pi * x) / (2 * Real.pi * (1 + x)) -
      Real.sin (2 * Real.pi * (1 - x) * y + 2 * Real.pi * x) / (2 * Real.pi * (1 - x))) / 2
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y))) y := by
    intro y _
    have hd1 : HasDerivAt (fun t ↦ 2 * Real.pi * (1 + x) * t - 2 * Real.pi * x)
        (2 * Real.pi * (1 + x)) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi * (1 + x))).sub_const (2 * Real.pi * x)
    have hd2 : HasDerivAt (fun t ↦ 2 * Real.pi * (1 - x) * t + 2 * Real.pi * x)
        (2 * Real.pi * (1 - x)) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi * (1 - x))).add_const (2 * Real.pi * x)
    have hraw := ((((Real.hasDerivAt_sin _).comp y hd1).div_const (2 * Real.pi * (1 + x))).sub
      (((Real.hasDerivAt_sin _).comp y hd2).div_const (2 * Real.pi * (1 - x)))).div_const 2
    refine hraw.congr_deriv ?_
    have hpi := Real.pi_ne_zero
    have hcos : Real.cos (2 * Real.pi * (1 + x) * y - 2 * Real.pi * x) -
        Real.cos (2 * Real.pi * (1 - x) * y + 2 * Real.pi * x) =
        2 * (Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * x * (1 - y))) := by
      rw [show 2 * Real.pi * (1 + x) * y - 2 * Real.pi * x =
          2 * Real.pi * y - 2 * Real.pi * x * (1 - y) by ring,
        show 2 * Real.pi * (1 - x) * y + 2 * Real.pi * x =
          2 * Real.pi * y + 2 * Real.pi * x * (1 - y) by ring, Real.cos_sub, Real.cos_add]; ring
    rw [mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hx2'),
      mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hx1'), hcos]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [F]
  rw [show 2 * Real.pi * (1 + x) * 1 - 2 * Real.pi * x = 2 * Real.pi by ring,
    show 2 * Real.pi * (1 - x) * 1 + 2 * Real.pi * x = 2 * Real.pi by ring,
    show 2 * Real.pi * (1 + x) * 0 - 2 * Real.pi * x = -(2 * Real.pi * x) by ring,
    show 2 * Real.pi * (1 - x) * 0 + 2 * Real.pi * x = 2 * Real.pi * x by ring,
    Real.sin_two_pi, Real.sin_neg]
  have hpi := Real.pi_ne_zero; field_simp; ring

/-- Closed form of `psiAppA b x` for `x ≠ ±1`. -/
theorem psiAppA_eq_of_sq_ne_one {b x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    psiAppA b x = (Real.sin (2 * Real.pi * x) / Real.pi) * (1 + b / (1 - x ^ 2)) := by
  rw [psiAppA_def, integral_sin_mul_sin_eq hx1 hx2]
  have hpi := Real.pi_ne_zero; have hsq := sq_ne_one_of_ne hx1 hx2; field_simp

private theorem integral_sin_sq_two_pi :
    ∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) ^ 2 = 1 / 2 := by
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ t / 2 - Real.sin (4 * Real.pi * t) / (8 * Real.pi))
        (Real.sin (2 * Real.pi * y) ^ 2) y := fun y _ ↦ by
    have hd : HasDerivAt (fun t ↦ 4 * Real.pi * t) (4 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * Real.pi)
    have hraw := ((hasDerivAt_id y).div_const 2).sub
      (((Real.hasDerivAt_sin _).comp y hd).div_const (8 * Real.pi))
    refine hraw.congr_deriv ?_
    have hpi := Real.pi_ne_zero
    have hcos : Real.cos (4 * Real.pi * y) = 1 - 2 * Real.sin (2 * Real.pi * y) ^ 2 := by
      rw [show 4 * Real.pi * y = 2 * (2 * Real.pi * y) by ring, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [hcos]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [zero_div, mul_zero, Real.sin_zero, sub_zero]
  rw [show 4 * Real.pi * 1 = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]; ring

/-- Value of `psiAppA b` at `1`. -/
@[simp, grind =] theorem psiAppA_one (b : ℝ) : psiAppA b 1 = -b := by
  rw [psiAppA_def, mul_one, Real.sin_two_pi, zero_div, zero_add]
  have heq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * (1 - y))) =
      fun y : ℝ ↦ -(Real.sin (2 * Real.pi * y) ^ 2) := by
    ext y; rw [show 2 * Real.pi * (1 - y) = 2 * Real.pi - 2 * Real.pi * y by ring,
      Real.sin_two_pi_sub]; ring
  rw [heq, intervalIntegral.integral_neg, integral_sin_sq_two_pi]; ring

/-- Value of `psiAppA b` at `-1`. -/
@[simp, grind =] theorem psiAppA_neg_one (b : ℝ) : psiAppA b (-1) = b := by
  rw [psiAppA_def, show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring,
    Real.sin_neg, Real.sin_two_pi, neg_zero, zero_div, zero_add]
  have heq : (fun y : ℝ ↦ Real.sin (2 * Real.pi * y) * Real.sin (-(2 * Real.pi) * (1 - y))) =
      fun y : ℝ ↦ Real.sin (2 * Real.pi * y) ^ 2 := by
    ext y; rw [show -(2 * Real.pi) * (1 - y) = -(2 * Real.pi - 2 * Real.pi * y) by ring,
      Real.sin_neg, Real.sin_two_pi_sub]; ring
  rw [heq, integral_sin_sq_two_pi]; ring

/-- Value of `psiAppA b` at integer points `n ≠ ±1`. -/
theorem psiAppA_intCast_of_ne_one {b : ℝ} {n : ℤ} (hn1 : n ≠ 1) (hn2 : n ≠ -1) :
    psiAppA b n = 0 := by
  rw [psiAppA_eq_of_sq_ne_one (by exact_mod_cast hn1) (by exact_mod_cast hn2),
    show 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi, zero_div, zero_mul]

private theorem hasDerivAt_sin_two_pi_div_pi (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t) / Real.pi)
      (2 * Real.cos (2 * Real.pi * x)) x := by
  have hd : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  refine (((Real.hasDerivAt_sin _).comp x hd).div_const Real.pi).congr_deriv ?_
  have hpi := Real.pi_ne_zero; field_simp

/-- Global derivative of `psiAppA b` obtained by differentiating under the integral sign. -/
theorem hasDerivAt_psiAppA (b x : ℝ) :
    HasDerivAt (psiAppA b)
      (2 * Real.cos (2 * Real.pi * x) + 4 * Real.pi * b * ∫ y in (0 : ℝ)..1,
        (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * x * (1 - y))) x := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ Real.sin (2 * Real.pi * y) * Real.sin (2 * Real.pi * t * (1 - y))
  let F' : ℝ → ℝ → ℝ := fun t y ↦
    2 * Real.pi * (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * t * (1 - y))
  have hbound :
      ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 → ∀ t ∈ Set.univ, ‖F' t y‖ ≤ 2 * Real.pi := by
    refine Filter.Eventually.of_forall fun y hy t _ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hy
    have h1y : |1 - y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    calc
      ‖F' t y‖ = 2 * Real.pi * |1 - y| * |Real.sin (2 * Real.pi * y)| *
          |Real.cos (2 * Real.pi * t * (1 - y))| := by
        simp only [F', Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      _ ≤ 2 * Real.pi * 1 * 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
      _ = 2 * Real.pi := by ring
  have hdiff : ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ t ∈ Set.univ, HasDerivAt (fun u ↦ F u y) (F' t y) t := by
    refine Filter.Eventually.of_forall fun y _ t _ ↦ ?_
    have hd : HasDerivAt (fun u ↦ 2 * Real.pi * u * (1 - y)) (2 * Real.pi * (1 - y)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).mul_const (1 - y)
      simpa [mul_one] using h1
    exact (((Real.hasDerivAt_sin _).comp t hd).const_mul
      (Real.sin (2 * Real.pi * y))).congr_deriv (by simp only [F']; ring)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable hbound intervalIntegrable_const hdiff).2
  have hpull : ∫ y in (0 : ℝ)..1, F' x y = 2 * Real.pi * ∫ y in (0 : ℝ)..1,
      (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * x * (1 - y)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; simp only [F']; ring
  convert (hasDerivAt_sin_two_pi_div_pi x).add (hleib.const_mul (2 * b)) using 1
  · ext t; exact (psiAppA_def b t).symm
  · rw [hpull]; ring

/-- Explicit derivative of `psiAppA b` away from `±1`. -/
theorem hasDerivAt_psiAppA_of_sq_ne_one {b x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    HasDerivAt (psiAppA b)
      (2 * b * x * Real.sin (2 * Real.pi * x) / (Real.pi * (1 - x ^ 2) ^ 2) +
        2 * b * Real.cos (2 * Real.pi * x) / (1 - x ^ 2) + 2 * Real.cos (2 * Real.pi * x)) x := by
  have hsq := sq_ne_one_of_ne hx1 hx2
  have h_eq : psiAppA b =ᶠ[𝓝 x]
      fun t ↦ (Real.sin (2 * Real.pi * t) / Real.pi) * (1 + b / (1 - t ^ 2)) := by
    filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hx1, hx2⟩] with t ht
    exact psiAppA_eq_of_sq_ne_one ht.1 ht.2
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    ring
  have hd_frac : HasDerivAt (fun t : ℝ ↦ 1 + b / (1 - t ^ 2))
      (2 * b * x / (1 - x ^ 2) ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add ((hd_den.inv hsq).const_mul b) using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  refine ((hasDerivAt_sin_two_pi_div_pi x).mul hd_frac).congr_of_eventuallyEq h_eq |>.congr_deriv ?_
  have hpi := Real.pi_ne_zero; field_simp; ring

/-- Derivative of `psiAppA b` at integers `n ≠ ±1`. -/
theorem deriv_psiAppA_intCast_of_ne_one {b : ℝ} {n : ℤ} (hn1 : n ≠ 1) (hn2 : n ≠ -1) :
    deriv (psiAppA b) n = 2 + 2 * b / (1 - (n : ℝ) ^ 2) := by
  rw [(hasDerivAt_psiAppA_of_sq_ne_one (by exact_mod_cast hn1) (by exact_mod_cast hn2)).deriv,
    show 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi,
    show ((2 * n : ℤ) : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_int_mul_two_pi]
  ring

private theorem integral_one_sub_mul_sin_two_pi_mul_cos_two_pi :
    ∫ y in (0 : ℝ)..1, (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) =
      1 / (8 * Real.pi) := by
  let F : ℝ → ℝ := fun y ↦
    (y - 1) * Real.cos (4 * Real.pi * y) / (8 * Real.pi) -
      Real.sin (4 * Real.pi * y) / (32 * Real.pi ^ 2)
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y)) y := by
    intro y _
    have hd : HasDerivAt (fun t ↦ 4 * Real.pi * t) (4 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * Real.pi)
    have hraw := ((((hasDerivAt_id' y).sub_const 1).mul
      ((Real.hasDerivAt_cos _).comp y hd)).div_const (8 * Real.pi)).sub
      (((Real.hasDerivAt_sin _).comp y hd).div_const (32 * Real.pi ^ 2))
    refine hraw.congr_deriv ?_
    have hpi := Real.pi_ne_zero
    have hsin4 : Real.sin (4 * Real.pi * y) =
        2 * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) := by
      rw [show 4 * Real.pi * y = 2 * (2 * Real.pi * y) by ring, Real.sin_two_mul]
    dsimp only [Function.comp_def]
    rw [hsin4]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [F, sub_self, zero_mul, zero_div, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero]
  rw [show 4 * Real.pi * 1 = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]; ring

/-- Derivative of `psiAppA b` at `1`. -/
@[simp, grind =]
theorem deriv_psiAppA_one (b : ℝ) : deriv (psiAppA b) 1 = b / 2 + 2 := by
  rw [(hasDerivAt_psiAppA b 1).deriv, mul_one, Real.cos_two_pi, mul_one]
  have heq :
      (fun y : ℝ ↦ (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * (1 - y))) =
        fun y : ℝ ↦ (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) := by
    ext y; rw [show 2 * Real.pi * (1 - y) = 2 * Real.pi - 2 * Real.pi * y by ring,
      Real.cos_two_pi_sub]
  rw [heq, integral_one_sub_mul_sin_two_pi_mul_cos_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-- Derivative of `psiAppA b` at `-1`. -/
@[simp, grind =]
theorem deriv_psiAppA_neg_one (b : ℝ) : deriv (psiAppA b) (-1) = b / 2 + 2 := by
  rw [(hasDerivAt_psiAppA b (-1)).deriv,
    show 2 * Real.pi * (-1 : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg, Real.cos_two_pi, mul_one]
  have heq :
      (fun y : ℝ ↦ (1 - y) * Real.sin (2 * Real.pi * y) *
          Real.cos (-(2 * Real.pi) * (1 - y))) =
        fun y : ℝ ↦ (1 - y) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) := by
    ext y; rw [show -(2 * Real.pi) * (1 - y) = -(2 * Real.pi - 2 * Real.pi * y) by ring,
      Real.cos_neg, Real.cos_two_pi_sub]
  rw [heq, integral_one_sub_mul_sin_two_pi_mul_cos_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

/-! ### Part 2: Matrix `μ` and quadratic form `Q` -/

/-- Matrix entry `μ_{n, m}` from Appendix A, independent of `b`. -/
@[expose] def muEntry (n m : ℤ) : ℝ :=
  if n = m then
    if n = 1 ∨ n = -1 then 1 / 2 else 2 / (1 - (n : ℝ) ^ 2)
  else if (n = -1 ∧ m = 1) ∨ (n = 1 ∧ m = -1) then -1
  else if n = -1 then 1 / (-1 - (m : ℝ))
  else if m = -1 then 1 / (-1 - (n : ℝ))
  else if n = 1 then 1 / (-1 + (m : ℝ))
  else if m = 1 then 1 / (-1 + (n : ℝ))
  else 0

/-- Definitional formula for `muEntry`. -/
theorem muEntry_def (n m : ℤ) :
    muEntry n m =
      if n = m then if n = 1 ∨ n = -1 then 1 / 2 else 2 / (1 - (n : ℝ) ^ 2)
      else if (n = -1 ∧ m = 1) ∨ (n = 1 ∧ m = -1) then -1
      else if n = -1 then 1 / (-1 - (m : ℝ))
      else if m = -1 then 1 / (-1 - (n : ℝ))
      else if n = 1 then 1 / (-1 + (m : ℝ))
      else if m = 1 then 1 / (-1 + (n : ℝ))
      else 0 := rfl

/-- `muEntry` is symmetric in `n` and `m`. -/
theorem muEntry_symm (n m : ℤ) : muEntry n m = muEntry m n := by
  simp only [muEntry_def]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hmn : m ≠ n := Ne.symm hnm
    simp only [hnm, hmn, ↓reduceIte]
    by_cases hn1 : n = 1 <;> by_cases hnn1 : n = -1 <;>
      by_cases hm1 : m = 1 <;> by_cases hmm1 : m = -1 <;> simp [hn1, hnn1, hm1, hmm1]

private theorem psiAppA_intCast_eq (b : ℝ) (n : ℤ) :
    psiAppA b n = if n = -1 then b else if n = 1 then -b else 0 := by
  by_cases hn2 : n = -1
  · subst hn2; simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [hn2, hn1, psiAppA_intCast_of_ne_one hn1 hn2]

/-- Off-diagonal entries of `quadFormMatrix (simpleDist b) 1` equal
`(psiAppA b n - psiAppA b m) / (n - m)`. -/
theorem quadFormMatrix_simpleDist_eq_div_sub (b : ℝ) {n m : ℤ} (hnm : n ≠ m) :
    quadFormMatrix (simpleDist b) 1 n m = (psiAppA b n - psiAppA b m) / ((n : ℝ) - m) := by
  rw [quadFormMatrix_eq_psiDist, ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim),
    psiDist_simpleDist, psiDist_simpleDist]

/-- Diagonal entries of `quadFormMatrix (simpleDist b) 1` equal `deriv (psiAppA b) n`. -/
theorem quadFormMatrix_simpleDist_eq_deriv (b : ℝ) (n : ℤ) :
    quadFormMatrix (simpleDist b) 1 n n = deriv (psiAppA b) n := by
  rw [quadFormMatrix_eq_psiDist, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    show psiDist (simpleDist b) 1 = psiAppA b from funext (psiDist_simpleDist b)]

/-- Lemma A.1: for `L = 1` and `simpleDist b` (Eq. (29)), the quadratic form
matrix satisfies `quadFormMatrix (simpleDist b) 1 n m = 2 δ_{n, m} + b μ_{n, m}`. -/
theorem quadFormMatrix_simpleDist (b : ℝ) (n m : ℤ) :
    quadFormMatrix (simpleDist b) 1 n m = 2 * (if n = m then 1 else 0) + b * muEntry n m := by
  by_cases hnm : n = m
  · subst hnm
    rw [quadFormMatrix_simpleDist_eq_deriv, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one,
      muEntry_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    by_cases hn1 : n = 1
    · subst hn1; simp only [true_or, ↓reduceIte, Int.cast_one, deriv_psiAppA_one]; ring
    · by_cases hn2 : n = -1
      · subst hn2
        simp only [or_true, ↓reduceIte, Int.cast_neg, Int.cast_one, deriv_psiAppA_neg_one]; ring
      · rw [ite_eq_right_iff.mpr (by tauto), deriv_psiAppA_intCast_of_ne_one hn1 hn2]; ring
  · have hsub : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
    rw [quadFormMatrix_simpleDist_eq_div_sub b hnm, ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim),
      mul_zero, zero_add, muEntry_def, ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim),
      psiAppA_intCast_eq, psiAppA_intCast_eq]
    rcases eq_or_ne n 1 with rfl | hn1
    · rcases eq_or_ne m (-1) with rfl | hm2
      · norm_num; linarith
      · have hm1 : m ≠ 1 := Ne.symm hnm
        have hd : (-1 : ℝ) + m ≠ 0 := by exact_mod_cast (by omega : -1 + m ≠ 0)
        simp only [show (1 : ℤ) ≠ -1 by decide, hm1, hm2, and_false, false_or, ↓reduceIte,
          Int.cast_one]
        rw [show (1 : ℝ) - m = -((-1 : ℝ) + m) by ring]
        field_simp; ring
    · rcases eq_or_ne n (-1) with rfl | hn2
      · rcases eq_or_ne m 1 with rfl | hm1
        · norm_num; linarith
        · have hm2 : m ≠ -1 := Ne.symm hnm
          have hd : (-1 : ℝ) - m ≠ 0 := by exact_mod_cast (by omega : -1 - m ≠ 0)
          simp only [show (-1 : ℤ) ≠ 1 by decide, hm1, hm2, and_false, false_or, ↓reduceIte,
            Int.cast_neg, Int.cast_one]
          field_simp; ring
      · rcases eq_or_ne m 1 with rfl | hm1
        · have hd : (-1 : ℝ) + n ≠ 0 := by exact_mod_cast (by omega : -1 + n ≠ 0)
          simp only [hn1, hn2, show (1 : ℤ) ≠ -1 by decide, false_and, or_false, ↓reduceIte,
            Int.cast_one]
          rw [show (n : ℝ) - 1 = (-1 : ℝ) + n by ring]
          field_simp; ring
        · rcases eq_or_ne m (-1) with rfl | hm2
          · have hd : (-1 : ℝ) - n ≠ 0 := by exact_mod_cast (by omega : -1 - n ≠ 0)
            simp only [hn1, hn2, show (-1 : ℤ) ≠ 1 by decide, false_and, or_false, ↓reduceIte,
              Int.cast_neg, Int.cast_one]
            rw [show (n : ℝ) - -1 = -((-1 : ℝ) - n) by ring]
            field_simp; ring
          · simp [hn1, hn2, hm1, hm2]

/-! ### Part 3: Vectors `ξ, η`, rank-4 `R`, diagonal `D`, and `α(x)` -/

/-- Coordinates `ξ(n)` of the vector `ξ` (`ξ(-1) = 0`, `ξ(n) = 1 / (1 + n)` otherwise). -/
@[expose] def xiCoeff (n : ℤ) : ℝ := if n = -1 then 0 else 1 / (1 + (n : ℝ))

/-- Definitional formula for `xiCoeff`. -/
theorem xiCoeff_def (n : ℤ) : xiCoeff n = if n = -1 then 0 else 1 / (1 + (n : ℝ)) := rfl

/-- Coordinates `η(n)` of the vector `η` (`η(1) = 0`, `η(n) = 1 / (-1 + n)` otherwise). -/
@[expose] def etaCoeff (n : ℤ) : ℝ := if n = 1 then 0 else 1 / (-1 + (n : ℝ))

/-- Definitional formula for `etaCoeff`. -/
theorem etaCoeff_def (n : ℤ) : etaCoeff n = if n = 1 then 0 else 1 / (-1 + (n : ℝ)) := rfl

/-- Function `ξ(x) = -2π i (x - 1/2) exp(-2π i x)` on `[0, 1]`. -/
@[expose] def xiFun (x : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) * Complex.exp (-2 * Real.pi * Complex.I * x)

/-- Definitional formula for `xiFun`. -/
theorem xiFun_def (x : ℝ) :
    xiFun x = -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) *
      Complex.exp (-2 * Real.pi * Complex.I * x) := rfl

/-- Function `η(x) = -2π i (x - 1/2) exp(2π i x)` on `[0, 1]`. -/
@[expose] def etaFun (x : ℝ) : ℂ :=
  -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * x)

/-- Definitional formula for `etaFun`. -/
theorem etaFun_def (x : ℝ) :
    etaFun x = -2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) *
      Complex.exp (2 * Real.pi * Complex.I * x) := rfl

/-- Pointwise conjugation relation `star (ξ(x)) = -η(x)`. -/
@[simp, grind =] theorem star_xiFun (x : ℝ) : star (xiFun x) = -etaFun x := by
  simp only [xiFun_def, etaFun_def, star_mul, star_neg, star_sub, star_div₀, star_one,
    star_ofNat, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [show -2 * (Real.pi : ℂ) * -Complex.I * (x : ℂ) = 2 * Real.pi * Complex.I * x by ring]
  ring

private theorem hasDerivAt_ofReal_sub_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) - 1 / 2) 1 x :=
  ((hasDerivAt_id (x : ℂ)).sub_const (1 / 2 : ℂ)).comp_ofReal

private theorem hasDerivAt_exp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * x)) x := by
  simpa [mul_comm c] using (((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).const_mul c)).comp_ofReal)

private theorem integral_sub_half_mul_exp_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, ((x : ℂ) - 1 / 2) * Complex.exp (-2 * Real.pi * Complex.I * m * x) =
      if m = 0 then 0 else -1 / (2 * Real.pi * Complex.I * m) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ↓reduceIte]
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - 1 / 2) ^ 2 / 2) ((x : ℂ) - 1 / 2) x := fun x _ ↦
      (((hasDerivAt_ofReal_sub_half x).pow 2).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  · simp only [hm, ↓reduceIte]
    let c : ℂ := -2 * Real.pi * Complex.I * m
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun x ↦ (((x : ℂ) - 1 / 2) / c - 1 / c ^ 2) * Complex.exp (c * x)
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((x : ℂ) - 1 / 2) * Complex.exp (-2 * Real.pi * Complex.I * m * x)) x := by
      intro x _
      have hx : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - 1 / 2) / c - 1 / c ^ 2) (1 / c) x :=
        ((hasDerivAt_ofReal_sub_half x).div_const c).sub_const _
      refine (hx.mul (hasDerivAt_exp_const_mul c x)).congr_deriv ?_
      have he : c * (x : ℂ) = -2 * Real.pi * Complex.I * m * x := by ring
      rw [← he]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      rw [show c = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by simp only [c, Int.cast_neg]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
      hexp1, c]
    field_simp; ring

private lemma fourier_neg_mul_exp_add {n : ℤ} (k : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) * Complex.exp (2 * Real.pi * Complex.I * k * x) =
      Complex.exp (-2 * Real.pi * Complex.I * (n - k : ℤ) * x) := by
  rw [fourier_coe_apply, ← Complex.exp_add]
  congr 1; simp only [sub_zero, Complex.ofReal_one, div_one, Int.cast_neg, Int.cast_sub]; ring

private lemma fourierCoeffOn_sub_half_mul_exp (k n : ℤ) :
    fourierCoeffOn zero_lt_one
        (fun x : ℝ ↦ ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * k * x)) n =
      if n - k = 0 then 0 else -1 / (2 * Real.pi * Complex.I * (n - k : ℤ)) := by
  let T : ℝ := (1 : ℝ) - 0
  rw [fourierCoeffOn_eq_integral]
  change (1 / T) • ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * k * x)) =
    if n - k = 0 then 0 else -1 / (2 * Real.pi * Complex.I * (n - k : ℤ))
  have hT1 : (1 / T) = 1 := by simp [T]
  rw [hT1, one_smul]
  refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans
    (integral_sub_half_mul_exp_int (n - k))
  change fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) •
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * k * x)) =
    ((x : ℂ) - 1 / 2) * Complex.exp (-2 * Real.pi * Complex.I * (n - k : ℤ) * x)
  rw [smul_eq_mul, mul_left_comm, fourier_neg_mul_exp_add k x]

/-- The `n`-th Fourier coefficient of `xiFun` on `[0, 1]` equals `xiCoeff n`. -/
theorem fourierCoeffOn_xiFun (n : ℤ) :
    fourierCoeffOn zero_lt_one xiFun n = (xiCoeff n : ℂ) := by
  have h : xiFun = fun x : ℝ ↦ (-2 * Real.pi * Complex.I) *
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) := by
    ext x
    rw [xiFun_def, mul_assoc]
    exact congrArg (_ * ·) (congrArg (_ * ·) (congrArg Complex.exp (by push_cast; ring)))
  rw [h, fourierCoeffOn.const_mul, fourierCoeffOn_sub_half_mul_exp (-1) n, xiCoeff_def]
  by_cases hn : n = -1
  · subst hn; simp
  · have hne : n - -1 ≠ 0 := by omega
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn1 : (1 : ℂ) + n ≠ 0 := by exact_mod_cast (by omega : 1 + n ≠ 0)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim),
      ite_eq_right_iff.mpr (fun h0 ↦ (hn h0).elim)]
    push_cast
    rw [show (n : ℂ) - -1 = 1 + n by ring]
    field_simp

/-- The `n`-th Fourier coefficient of `etaFun` on `[0, 1]` equals `etaCoeff n`. -/
theorem fourierCoeffOn_etaFun (n : ℤ) :
    fourierCoeffOn zero_lt_one etaFun n = (etaCoeff n : ℂ) := by
  have h : etaFun = fun x : ℝ ↦ (-2 * Real.pi * Complex.I) *
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x)) := by
    ext x
    rw [etaFun_def, mul_assoc]
    exact congrArg (_ * ·) (congrArg (_ * ·) (congrArg Complex.exp (by push_cast; ring)))
  rw [h, fourierCoeffOn.const_mul, fourierCoeffOn_sub_half_mul_exp 1 n, etaCoeff_def]
  by_cases hn : n = 1
  · subst hn; simp
  · have hne : n - 1 ≠ 0 := by omega
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn1 : (-1 : ℂ) + n ≠ 0 := by exact_mod_cast (by omega : -1 + n ≠ 0)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim),
      ite_eq_right_iff.mpr (fun h0 ↦ (hn h0).elim)]
    push_cast
    rw [show (n : ℂ) - 1 = -1 + n by ring]
    field_simp

/-- Symmetric partial sum `∑_{n=-k}^k ξ(n) η(n) = (k^2 - 3k - 2) / (2k(k + 1))` for `k ≥ 1`. -/
theorem sum_Icc_xiCoeff_mul_etaCoeff {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc (-(k : ℤ)) k, xiCoeff n * etaCoeff n =
      ((k : ℝ) ^ 2 - 3 * k - 2) / (2 * k * (k + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]
    norm_num [xiCoeff_def, etaCoeff_def]
  | succ m hm ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert (-(m + 1 : ℤ)) (insert (m + 1 : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : -(m + 1 : ℤ) ∉ insert (m + 1 : ℤ) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : (m + 1 : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih]
    have hm1 : (m : ℤ) + 1 ≠ 1 := by omega
    have hm2 : (m : ℤ) + 1 ≠ -1 := by omega
    have hnm1 : -(m + 1 : ℤ) ≠ 1 := by omega
    have hnm2 : -(m + 1 : ℤ) ≠ -1 := by omega
    simp only [xiCoeff_def, etaCoeff_def, hm1, hm2, hnm1, hnm2, ↓reduceIte, Int.cast_neg,
      Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1' : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2' : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast
    rw [show (1 : ℝ) + -((m : ℝ) + 1) = -(m : ℝ) by ring,
      show (-1 : ℝ) + -((m : ℝ) + 1) = -((m : ℝ) + 2) by ring,
      show (1 : ℝ) + ((m : ℝ) + 1) = (m : ℝ) + 2 by ring,
      show (-1 : ℝ) + ((m : ℝ) + 1) = (m : ℝ) by ring,
      show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    field_simp; ring

/-- The symmetric partial sums `∑_{n=-k}^k ξ(n) η(n)` converge to `1 / 2` as `k → ∞`. -/
theorem tendsto_sum_Icc_xiCoeff_mul_etaCoeff :
    Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.Icc (-(k : ℤ)) k, xiCoeff n * etaCoeff n)
      atTop (nhds (1 / 2)) := by
  have hev : (fun k : ℕ ↦ ∑ n ∈ Finset.Icc (-(k : ℤ)) k, xiCoeff n * etaCoeff n) =ᶠ[atTop]
      fun k : ℕ ↦ (1 - 3 * (k : ℝ)⁻¹ - 2 * ((k : ℝ)⁻¹) ^ 2) / (2 * (1 + (k : ℝ)⁻¹)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [sum_Icc_xiCoeff_mul_etaCoeff hk]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 3 * (k : ℝ)⁻¹ - 2 * ((k : ℝ)⁻¹) ^ 2)
      atTop (nhds ((1 : ℝ) - 3 * 0 - 2 * 0 ^ 2)) :=
    ((tendsto_const_nhds.sub (hinv.const_mul 3)).sub ((hinv.pow 2).const_mul 2))
  have hden : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (1 + (k : ℝ)⁻¹))
      atTop (nhds ((2 : ℝ) * (1 + 0))) :=
    (tendsto_const_nhds.add hinv).const_mul 2
  have hdiv : Tendsto (fun k : ℕ ↦
      ((1 : ℝ) - 3 * (k : ℝ)⁻¹ - 2 * ((k : ℝ)⁻¹) ^ 2) / ((2 : ℝ) * (1 + (k : ℝ)⁻¹)))
      atTop (nhds (((1 : ℝ) - 3 * 0 - 2 * 0 ^ 2) / ((2 : ℝ) * (1 + 0)))) :=
    hnum.div hden (by norm_num)
  exact hdiv.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans
    (by rw [show ((1 : ℝ) - 3 * 0 - 2 * 0 ^ 2) / ((2 : ℝ) * (1 + 0)) = 1 / 2 by norm_num])

/-- The series `∑' n : ℤ, ξ(n) η(n)` has sum `1 / 2`. -/
theorem hasSum_xiCoeff_mul_etaCoeff :
    HasSum (fun n : ℤ ↦ xiCoeff n * etaCoeff n) (1 / 2) := by
  have hshift_bound : ∀ n : ℕ, ‖xiCoeff (n + 2 : ℤ) * etaCoeff (n + 2 : ℤ)‖ ≤
      2 * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    have h1 : (n + 2 : ℤ) ≠ 1 := by omega
    have h2 : (n + 2 : ℤ) ≠ -1 := by omega
    have h2n : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hpos : 0 < (((n + 2 : ℕ) : ℝ) ^ 2 - 1) := by nlinarith
    simp only [xiCoeff_def, etaCoeff_def, h1, h2, ↓reduceIte, Real.norm_eq_abs]
    rw [one_div_mul_one_div,
      show (1 + ((n + 2 : ℤ) : ℝ)) * (-1 + ((n + 2 : ℤ) : ℝ)) = ((n + 2 : ℕ) : ℝ) ^ 2 - 1 by
        push_cast; ring,
      abs_of_pos (one_div_pos.mpr hpos), mul_one_div, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have hp2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable (fun n : ℕ ↦ xiCoeff (n + 2 : ℤ) * etaCoeff (n + 2 : ℤ)) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hshift_bound
      (((summable_nat_add_iff 2).mpr hp2).mul_left 2)
  have hnat : Summable (fun n : ℕ ↦ xiCoeff n * etaCoeff n) :=
    (summable_nat_add_iff 2).mp hshift
  have hneg : Summable (fun n : ℕ ↦ xiCoeff (-(n : ℤ)) * etaCoeff (-(n : ℤ))) := by
    refine (summable_nat_add_iff 2).mp ?_
    have heq : (fun n : ℕ ↦ xiCoeff (-((n + 2 : ℕ) : ℤ)) * etaCoeff (-((n + 2 : ℕ) : ℤ))) =
        fun n : ℕ ↦ xiCoeff (n + 2 : ℤ) * etaCoeff (n + 2 : ℤ) := by
      ext n
      have h1 : -((n + 2 : ℕ) : ℤ) ≠ -1 := by omega
      have h2 : -((n + 2 : ℕ) : ℤ) ≠ 1 := by omega
      have h3 : (n + 2 : ℤ) ≠ -1 := by omega
      have h4 : (n + 2 : ℤ) ≠ 1 := by omega
      simp only [xiCoeff_def, etaCoeff_def, h1, h2, h3, h4, ↓reduceIte]
      push_cast
      have hd1 : (1 : ℝ) + -(n + 2 : ℝ) ≠ 0 := by linarith
      have hd2 : (-1 : ℝ) + -(n + 2 : ℝ) ≠ 0 := by linarith
      have hd3 : (1 : ℝ) + ((n : ℝ) + 2) ≠ 0 := by positivity
      have hd4 : (-1 : ℝ) + ((n : ℝ) + 2) ≠ 0 := by linarith
      field_simp; ring
    rw [heq]; exact hshift
  have hsum : Summable (fun n : ℤ ↦ xiCoeff n * etaCoeff n) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩
  have ht_Icc : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.Icc (-(k : ℤ)) k, xiCoeff n * etaCoeff n)
      atTop (nhds (∑' n : ℤ, xiCoeff n * etaCoeff n)) := by
    have hhs : Tendsto (fun s : Finset ℤ ↦ ∑ n ∈ s, xiCoeff n * etaCoeff n) atTop
        (nhds (∑' n : ℤ, xiCoeff n * etaCoeff n)) := by
      simpa [HasSum, SummationFilter.unconditional_filter] using hsum.hasSum
    have hmap : Tendsto (fun k : ℕ ↦ Finset.Icc (-(k : ℤ)) k) atTop atTop :=
      Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr
        ⟨s.sup Int.natAbs, fun k hk n hn ↦ by
          simp only [Finset.mem_Icc]; have hle := (Finset.le_sup hn).trans hk; omega⟩
    exact hhs.comp hmap
  rw [← tendsto_nhds_unique ht_Icc tendsto_sum_Icc_xiCoeff_mul_etaCoeff]; exact hsum.hasSum

/-- Exact inner product `∫_0^1 star (ξ(x)) η(x) dx = 1 / 2`. -/
theorem integral_star_xiFun_mul_etaFun :
    ∫ x in (0 : ℝ)..1, star (xiFun x) * etaFun x = 1 / 2 := by
  have hint : (fun x : ℝ ↦ star (xiFun x) * etaFun x) = fun x : ℝ ↦
      4 * Real.pi ^ 2 * ((x : ℂ) - 1 / 2) ^ 2 * Complex.exp (4 * Real.pi * Complex.I * x) := by
    ext x; rw [star_xiFun, etaFun_def]
    have hmul : Complex.exp (2 * Real.pi * Complex.I * x) *
        Complex.exp (2 * Real.pi * Complex.I * x) = Complex.exp (4 * Real.pi * Complex.I * x) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      -(-2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * x)) *
          (-2 * Real.pi * Complex.I * ((x : ℂ) - 1 / 2) *
            Complex.exp (2 * Real.pi * Complex.I * x))
          = (-4 * Real.pi ^ 2 * Complex.I ^ 2) * ((x : ℂ) - 1 / 2) ^ 2 *
              (Complex.exp (2 * Real.pi * Complex.I * x) *
                Complex.exp (2 * Real.pi * Complex.I * x)) := by ring
      _ = _ := by rw [hI, hmul]; ring
  rw [hint]
  let c : ℂ := 4 * Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let F : ℝ → ℂ := fun x ↦ 4 * Real.pi ^ 2 *
    (((x : ℂ) - 1 / 2) ^ 2 / c - 2 * ((x : ℂ) - 1 / 2) / c ^ 2 + 2 / c ^ 3) * Complex.exp (c * x)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (4 * Real.pi ^ 2 * ((x : ℂ) - 1 / 2) ^ 2 *
      Complex.exp (4 * Real.pi * Complex.I * x)) x := fun x _ ↦ by
    have hx := hasDerivAt_ofReal_sub_half x
    have hpoly : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi ^ 2 * (((t : ℂ) - 1 / 2) ^ 2 / c -
          2 * ((t : ℂ) - 1 / 2) / c ^ 2 + 2 / c ^ 3))
        (4 * Real.pi ^ 2 * (2 * ((x : ℂ) - 1 / 2) / c - 2 / c ^ 2)) x := by
      refine (((((hx.pow 2).div_const c).sub ((hx.const_mul 2).div_const (c ^ 2))).add_const
        (2 / c ^ 3)).const_mul (4 * (Real.pi : ℂ) ^ 2)).congr_deriv ?_
      ring
    refine (hpoly.mul (hasDerivAt_exp_const_mul c x)).congr_deriv ?_
    have he : c * (x : ℂ) = 4 * Real.pi * Complex.I * x := by ring
    rw [← he]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hexp1 : Complex.exp c = 1 := by
    rw [show c = ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by simp only [c, Int.cast_ofNat]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I 2
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero,
    hexp1, c]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination -(32 * (Real.pi : ℂ) * Complex.I) * hI

/-- Diagonal entries `d_n` (`d_{±1} = 1/2`, `d_n = 2 / (1 - n^2)` otherwise). -/
@[expose] def dDiag (n : ℤ) : ℝ := if n = 1 ∨ n = -1 then 1 / 2 else 2 / (1 - (n : ℝ) ^ 2)

/-- Definitional formula for `dDiag`. -/
theorem dDiag_def (n : ℤ) :
    dDiag n = if n = 1 ∨ n = -1 then 1 / 2 else 2 / (1 - (n : ℝ) ^ 2) := rfl

/-- Matrix entry `R_{n, m}` of `R = |η⟩⟨U_1| + |U_1⟩⟨η| - |ξ⟩⟨U_{-1}| - |U_{-1}⟩⟨ξ|`. -/
@[expose] def rEntry (n m : ℤ) : ℝ :=
  etaCoeff n * (if m = 1 then 1 else 0) + (if n = 1 then 1 else 0) * etaCoeff m -
    xiCoeff n * (if m = -1 then 1 else 0) - (if n = -1 then 1 else 0) * xiCoeff m

/-- Definitional formula for `rEntry`. -/
theorem rEntry_def (n m : ℤ) :
    rEntry n m = etaCoeff n * (if m = 1 then 1 else 0) + (if n = 1 then 1 else 0) * etaCoeff m -
      xiCoeff n * (if m = -1 then 1 else 0) - (if n = -1 then 1 else 0) * xiCoeff m := rfl

/-- Decomposition `μ = D + R`, i.e., `muEntry n m = d_n δ_{n, m} + R_{n, m}` for all `n, m`. -/
theorem muEntry_eq_dDiag_add_rEntry (n m : ℤ) :
    muEntry n m = (if n = m then dDiag n else 0) + rEntry n m := by
  rw [muEntry_def, dDiag_def, rEntry_def]
  by_cases hnm : n = m
  · subst hnm
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num [xiCoeff_def, etaCoeff_def]
    · rcases eq_or_ne n (-1) with rfl | hn2
      · norm_num [xiCoeff_def, etaCoeff_def]
      · simp [xiCoeff_def, etaCoeff_def, hn1, hn2]
  · rcases eq_or_ne n 1 with rfl | hn1
    · rcases eq_or_ne m (-1) with rfl | hm2
      · norm_num [xiCoeff_def, etaCoeff_def]
      · have hm1 : m ≠ 1 := Ne.symm hnm
        simp [xiCoeff_def, etaCoeff_def, hnm, hm1, hm2]
    · rcases eq_or_ne n (-1) with rfl | hn2
      · rcases eq_or_ne m 1 with rfl | hm1
        · norm_num [xiCoeff_def, etaCoeff_def]
        · have hm2 : m ≠ -1 := Ne.symm hnm
          have hd : (1 : ℝ) + m ≠ 0 := by exact_mod_cast (by omega : 1 + m ≠ 0)
          have hd' : (-1 : ℝ) - m ≠ 0 := by exact_mod_cast (by omega : -1 - m ≠ 0)
          simp only [xiCoeff_def, etaCoeff_def, hnm, show (-1 : ℤ) ≠ 1 by decide, hm1, hm2,
            and_false, or_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
            sub_zero, zero_sub]
          field_simp; ring
      · rcases eq_or_ne m 1 with rfl | hm1
        · simp [xiCoeff_def, etaCoeff_def, hnm, hn2]
        · rcases eq_or_ne m (-1) with rfl | hm2
          · simp only [xiCoeff_def, etaCoeff_def, hnm, hn1, show (-1 : ℤ) ≠ 1 by decide,
              false_and, or_self, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
              zero_sub]
            have hd : (1 : ℝ) + n ≠ 0 := by exact_mod_cast (by omega : 1 + n ≠ 0)
            have hd' : (-1 : ℝ) - n ≠ 0 := by exact_mod_cast (by omega : -1 - n ≠ 0)
            field_simp; ring
          · simp [xiCoeff_def, etaCoeff_def, hnm, hn1, hn2, hm1, hm2]

/-- Periodic function `α(x) = -4π (x - ⌊x⌋ - 1/2) sin(2π x)` of period `1`. -/
@[expose] def alphaPer (x : ℝ) : ℝ :=
  -4 * Real.pi * (Int.fract x - 1 / 2) * Real.sin (2 * Real.pi * x)

/-- Definitional formula for `alphaPer`. -/
theorem alphaPer_def (x : ℝ) :
    alphaPer x = -4 * Real.pi * (Int.fract x - 1 / 2) * Real.sin (2 * Real.pi * x) := rfl

/-- `alphaPer` is `1`-periodic. -/
theorem alphaPer_periodic : Function.Periodic alphaPer 1 := fun x ↦ by
  simp only [alphaPer_def]
  rw [show x + 1 = x + ((1 : ℤ) : ℝ) by norm_num, Int.fract_add_intCast,
    show 2 * Real.pi * (x + (1 : ℤ)) = 2 * Real.pi * x + 2 * Real.pi by push_cast; ring,
    Real.sin_add_two_pi]

/-- On `[0, 1)`, `alphaPer x = -4π (x - 1/2) sin(2π x)`. -/
theorem alphaPer_eq_on_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    alphaPer x = -4 * Real.pi * (x - 1 / 2) * Real.sin (2 * Real.pi * x) := by
  rw [alphaPer_def, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

/-- The `n`-th Fourier coefficient of `alphaPer` on `[0, 1]` equals `dDiag n`. -/
theorem fourierCoeffOn_alphaPer (n : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (alphaPer x : ℂ)) n = (dDiag n : ℂ) := by
  let T : ℝ := (1 : ℝ) - 0
  have hcongr : Set.EqOn (fun x : ℝ ↦ (alphaPer x : ℂ))
      (fun x : ℝ ↦ (2 * Real.pi * Complex.I) *
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x) -
          ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)))
      (Set.Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [alphaPer_eq_on_Ico hx.1.le hx.2]
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
    push_cast
    have h1 : Complex.exp (-(2 * Real.pi * (x : ℂ)) * Complex.I) =
        Complex.exp (-(2 * Real.pi * Complex.I * x)) := by congr 1; ring
    have h1' : Complex.exp (2 * Real.pi * Complex.I * -1 * (x : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * x)) := by congr 1; ring
    have h2 : Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * x) := by congr 1; ring
    have h2' : Complex.exp (2 * Real.pi * Complex.I * 1 * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * x) := by congr 1; ring
    rw [h1, h1', h2, h2']
    calc
      -4 * (Real.pi : ℂ) * ((x : ℂ) - 1 / 2) *
            ((Complex.exp (-(2 * Real.pi * Complex.I * x)) -
              Complex.exp (2 * Real.pi * Complex.I * x)) * Complex.I / 2)
          = (-2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) - 1 / 2) *
              (Complex.exp (-(2 * Real.pi * Complex.I * x)) -
                Complex.exp (2 * Real.pi * Complex.I * x)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * x) -
              ((x : ℂ) - 1 / 2) * Complex.exp (-(2 * Real.pi * Complex.I * x))) := by ring
  have hfc_eq : fourierCoeffOn zero_lt_one (fun x ↦ (alphaPer x : ℂ)) n =
      fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (2 * Real.pi * Complex.I) *
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x) -
          ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x))) n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    congr 1; refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
    exact congrArg (fourier (-n) (x : AddCircle T) • ·) (hcongr hx)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle T) •
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle T) •
      (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hsub_smul :
      ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x) -
          ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) =
      (∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x))) -
      ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) := by
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans
      (intervalIntegral.integral_sub hint1 hint2)
    exact smul_sub _ _ _
  have hfc_lin : fourierCoeffOn zero_lt_one (fun x : ℝ ↦
        ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x) -
          ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) n =
      fourierCoeffOn zero_lt_one (fun x : ℝ ↦
        ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x)) n -
      fourierCoeffOn zero_lt_one (fun x : ℝ ↦
        ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    change (1 / T) • ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x) -
          ((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x)) =
      (1 / T) • (∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * x))) -
      (1 / T) • ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
        (((x : ℂ) - 1 / 2) * Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * x))
    rw [hsub_smul, smul_sub]
  rw [hfc_eq, fourierCoeffOn.const_mul, hfc_lin, fourierCoeffOn_sub_half_mul_exp 1 n,
    fourierCoeffOn_sub_half_mul_exp (-1) n, dDiag_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [sub_self, ↓reduceIte, true_or, show (1 : ℤ) - -1 ≠ 0 by decide, Int.cast_sub,
      Int.cast_one, Int.cast_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp; ring
  · rcases eq_or_ne n (-1) with rfl | hn2
    · simp only [sub_self, ↓reduceIte, or_true, show (-1 : ℤ) - 1 ≠ 0 by decide, Int.cast_sub,
        Int.cast_neg, Int.cast_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp; ring
    · have hne1 : n - 1 ≠ 0 := by omega
      have hne2 : n - -1 ≠ 0 := by omega
      have hd1 : (n : ℂ) - 1 ≠ 0 := by exact_mod_cast hne1
      have hd2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      have h1n : (1 : ℂ) - (n : ℂ) ^ 2 ≠ 0 := by
        rw [show (1 : ℂ) - (n : ℂ) ^ 2 = -(((n : ℂ) - 1) * (n + 1)) by ring]
        exact neg_ne_zero.mpr (mul_ne_zero hd1 hd2)
      simp only [hne1, hne2, ↓reduceIte, hn1, hn2, or_self]
      push_cast
      rw [show (n : ℂ) - -1 = n + 1 by ring]
      field_simp; ring

/-- The integral `2π ∫_0^1 (x - 1/2) sin(2πx) cos(2πnx) dx` equals `-1/4` at `n = ±1` and
`1 / (n^2 - 1)` otherwise. -/
theorem integral_sub_half_mul_sin_mul_cos (n : ℤ) :
    2 * Real.pi * ∫ x in (0 : ℝ)..1,
        (x - 1 / 2) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * n * x) =
      if n = 1 ∨ n = -1 then -1 / 4 else 1 / ((n : ℝ) ^ 2 - 1) := by
  let T : ℝ := (1 : ℝ) - 0
  have hfc := congrArg (RCLike.re : ℂ → ℝ) (fourierCoeffOn_alphaPer n)
  rw [fourierCoeffOn_eq_integral] at hfc
  change RCLike.re ((1 / T) • ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle T) •
    (alphaPer x : ℂ)) = RCLike.re (dDiag n : ℂ) at hfc
  have hT1 : (1 / T) = 1 := by simp [T]
  rw [hT1, one_smul] at hfc
  have hint : IntervalIntegrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle T) •
      (alphaPer x : ℂ)) volume 0 1 := by
    refine (Continuous.intervalIntegrable (by fun_prop : Continuous fun x : ℝ ↦
      fourier (-n) (x : AddCircle T) *
        ((-4 * Real.pi * (x - 1 / 2) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ)) 0 1).congr_ae ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [alphaPer_def, smul_eq_mul]
    · simp [alphaPer_eq_on_Ico hx.1.le hx1, smul_eq_mul]
  rw [← intervalIntegral.intervalIntegral_re hint] at hfc
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hfc
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (fourier (-n) (x : AddCircle T) • (alphaPer x : ℂ)).re)
      (fun x : ℝ ↦ -4 * Real.pi *
        ((x - 1 / 2) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * n * x)))
      (Set.Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [smul_eq_mul, fourier_coe_apply, alphaPer_eq_on_Ico hx.1.le hx.2]
    simp only [T, sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
    rw [show 2 * Real.pi * Complex.I * -(n : ℂ) * x =
        ((-(2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, Real.cos_neg]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr,
    intervalIntegral.integral_const_mul] at hfc
  rw [dDiag_def] at hfc
  by_cases hn : n = 1 ∨ n = -1
  · simp only [hn, ↓reduceIte] at hfc ⊢; linarith
  · simp only [hn, ↓reduceIte] at hfc ⊢
    have h1 : 2 / (1 - (n : ℝ) ^ 2) = -(2 * (1 / ((n : ℝ) ^ 2 - 1))) := by
      rw [show (1 : ℝ) - (n : ℝ) ^ 2 = -((n : ℝ) ^ 2 - 1) by ring, div_neg]
      ring
    linarith

/-- Convolution with periodic `α(x)` acts on `exp(2π i n x)` with eigenvalue `d_n`. -/
theorem integral_alphaPer_sub_mul_exp (n : ℤ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, (alphaPer (x - y) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * y) =
      (dDiag n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  let T : ℝ := (1 : ℝ) - 0
  let g : ℝ → ℂ := fun u ↦ (alphaPer u : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * n * u)
  have hsub : ∫ y in (0 : ℝ)..1, (alphaPer (x - y) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * y) =
      Complex.exp (2 * Real.pi * Complex.I * n * x) * ∫ u in (x - 1)..x, g u := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * x) * g u) x (a := 0) (b := 1)
    rw [sub_zero] at hcomp
    rw [← intervalIntegral.integral_const_mul, ← hcomp]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [g]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * n * x) *
        Complex.exp (-2 * Real.pi * Complex.I * n * ((x - y : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * n * y) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (alphaPer (x - y) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * y)
          = (alphaPer (x - y) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * n * x) *
              Complex.exp (-2 * Real.pi * Complex.I * n * ((x - y : ℝ) : ℂ))) := by
            rw [← hexp]
      _ = Complex.exp (2 * Real.pi * Complex.I * n * x) *
            ((alphaPer (x - y) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * n * ((x - y : ℝ) : ℂ))) := by ring
  have hper : Function.Periodic g 1 := fun u ↦ by
    dsimp only [g]
    rw [alphaPer_periodic u, show (u + 1 : ℝ) = u + ((1 : ℤ) : ℝ) by norm_num,
      show -2 * Real.pi * Complex.I * n * ((u + ((1 : ℤ) : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * n * u + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint_per := hper.intervalIntegral_add_eq (x - 1) 0
  rw [sub_add_cancel, zero_add] at hint_per
  have hfc := fourierCoeffOn_alphaPer n
  rw [fourierCoeffOn_eq_integral] at hfc
  change (1 / T) • ∫ u in (0 : ℝ)..1, fourier (-n) (u : AddCircle T) • (alphaPer u : ℂ) =
    (dDiag n : ℂ) at hfc
  have hT1 : (1 / T) = 1 := by simp [T]
  rw [hT1, one_smul] at hfc
  have heq_fc : ∫ u in (0 : ℝ)..1, g u =
      ∫ u in (0 : ℝ)..1, fourier (-n) (u : AddCircle T) • (alphaPer u : ℂ) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [g]
    rw [smul_eq_mul, fourier_coe_apply]
    simp only [T, sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -n * u = -2 * Real.pi * Complex.I * n * u by ring,
      mul_comm]
  rw [hsub, hint_per, heq_fc, hfc, mul_comm]

/-- Diagonal evaluation `muEntry 1 1 = 1 / 2`. -/
@[simp, grind =] theorem muEntry_one_one : muEntry 1 1 = 1 / 2 := by simp [muEntry_def]

/-- Diagonal evaluation `muEntry (-1) (-1) = 1 / 2`. -/
@[simp, grind =] theorem muEntry_neg_one_neg_one : muEntry (-1) (-1) = 1 / 2 := by
  simp [muEntry_def]

/-- Diagonal evaluation `muEntry 0 0 = 2`. -/
@[simp, grind =] theorem muEntry_zero_zero : muEntry 0 0 = 2 := by norm_num [muEntry_def]

/-- Evaluation `xiCoeff (-1) = 0`. -/
@[simp, grind =] theorem xiCoeff_neg_one : xiCoeff (-1) = 0 := by simp [xiCoeff_def]

/-- Evaluation `etaCoeff 1 = 0`. -/
@[simp, grind =] theorem etaCoeff_one : etaCoeff 1 = 0 := by simp [etaCoeff_def]

/-- Evaluation `dDiag 1 = 1 / 2`. -/
@[simp, grind =] theorem dDiag_one : dDiag 1 = 1 / 2 := by simp [dDiag_def]

/-- Evaluation `dDiag (-1) = 1 / 2`. -/
@[simp, grind =] theorem dDiag_neg_one : dDiag (-1) = 1 / 2 := by simp [dDiag_def]

end Papers.arxiv_2511_23257.AppendixA
end
