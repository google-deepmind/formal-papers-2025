module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Moments.Variance

/-!
# Lyapunov Equivalence, Bessel Characteristic Function, and Gaussian CLT

Formalizes the equivalence of the Lyapunov conditions across exponents `q > 1`, the exact Bessel
`J_0` characteristic function of the planar walk on the torus, elementary bounds and analyticity
for `J_0` and `log J_0` (including the first cumulant `b_1 = -1 / 4`), and both directions of the
central limit theorem for rescaled spectral amplitudes under the Lyapunov condition.

## Source correspondence

- `SFF_v5.tex` §II (`eq:generic_weights`, `thm:CLT_lyapunovplus`, L512–541) and Appendix B
  (`eq:series`, `eq:d_cumulant`, `eq:holder`, L924–1010).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators NNReal ContDiff
open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Lyapunov ratio inequalities and exponent equivalence -/

private lemma lyapunovRatio_eq_sum_div_rpow {N : ℕ} (d : Fin N → ℝ) {q : ℝ}
    (hS : 0 < ∑ i : Fin N, d i ^ 2) :
    lyapunovRatio d q = ∑ j : Fin N, (d j ^ 2 / ∑ i : Fin N, d i ^ 2) ^ q := by
  rw [lyapunovRatio_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ (Real.div_rpow (sq_nonneg (d j)) hS.le q).symm

private lemma lyapunovRatio_eq_zero_of_sum_sq_eq_zero {N : ℕ} {d : Fin N → ℝ}
    (hS : ∑ i : Fin N, d i ^ 2 = 0) {q : ℝ} (hq : 0 < q) : lyapunovRatio d q = 0 := by
  rw [lyapunovRatio_def, hS, Real.zero_rpow hq.ne', div_zero]

private lemma mul_rpow_sub_one {x a : ℝ} (hx : 0 ≤ x) (ha : 1 < a) : x * x ^ (a - 1) = x ^ a := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [show x ^ a = x ^ (1 + (a - 1)) by ring_nf, Real.rpow_add hpos, Real.rpow_one]

/-- The Lyapunov ratio is antitone in the exponent `q ≥ 1`. -/
theorem lyapunovRatio_le_of_le {N : ℕ} (d : Fin N → ℝ) {q p : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    lyapunovRatio d p ≤ lyapunovRatio d q := by
  set S : ℝ := ∑ i : Fin N, d i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · rw [lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS.symm (by linarith),
      lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS.symm (by linarith)]
  · rw [lyapunovRatio_eq_sum_div_rpow d hS, lyapunovRatio_eq_sum_div_rpow d hS]
    refine Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (sq_nonneg _) hS.le)
      ((div_le_one hS).mpr (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)))
      (by linarith) hqp

/-- For every exponent `q ≥ 1`, the Lyapunov ratio is bounded above by `1`. -/
theorem lyapunovRatio_le_one {N : ℕ} (d : Fin N → ℝ) {q : ℝ} (hq : 1 ≤ q) :
    lyapunovRatio d q ≤ 1 := by
  refine (lyapunovRatio_le_of_le d le_rfl hq).trans ?_
  by_cases hS : ∑ i : Fin N, d i ^ 2 = 0
  · rw [lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS zero_lt_one]; exact zero_le_one
  · rw [lyapunovRatio_one d hS]

/-- Interpolation inequality comparing `lyapunovRatio d p` to a power of `lyapunovRatio d q`
for `1 < p < q`. -/
theorem lyapunovRatio_le_rpow_of_lt {N : ℕ} (d : Fin N → ℝ) {p q : ℝ}
    (hp : 1 < p) (hpq : p < q) :
    lyapunovRatio d p ≤ (lyapunovRatio d q) ^ ((p - 1) / (q - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 0 < q - 1 := sub_pos.mpr (hp.trans hpq)
  have hexp : 0 < (p - 1) / (q - 1) := div_pos hp1 hq1
  set S : ℝ := ∑ i : Fin N, d i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · rw [lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS.symm (by linarith),
      lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS.symm (by linarith), Real.zero_rpow hexp.ne']
  · set r : ℝ := (q - 1) / (p - 1)
    have hr1 : 1 ≤ r := (one_le_div hp1).mpr (by linarith)
    let w : Fin N → ℝ := fun j ↦ d j ^ 2 / S
    have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w j :=
      fun j _ ↦ div_nonneg (sq_nonneg _) hS.le
    have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin N)), w j = 1 := by
      change ∑ j : Fin N, d j ^ 2 / S = 1; rw [← Finset.sum_div, div_self hS.ne']
    have hjensen := (convexOn_rpow hr1).map_sum_le hw_nn hw_sum
      (fun j _ ↦ Real.rpow_nonneg (hw_nn j (Finset.mem_univ j)) (p - 1))
    have hmul_p : ∀ j : Fin N, w j * w j ^ (p - 1) = w j ^ p :=
      fun j ↦ mul_rpow_sub_one (hw_nn j (Finset.mem_univ j)) hp
    have hmul_q : ∀ j : Fin N, w j * (w j ^ (p - 1)) ^ r = w j ^ q := fun j ↦ by
      rw [← Real.rpow_mul (hw_nn j (Finset.mem_univ j)),
        show (p - 1) * r = q - 1 from mul_div_cancel₀ (q - 1) hp1.ne']
      exact mul_rpow_sub_one (hw_nn j (Finset.mem_univ j)) (hp.trans hpq)
    have hpow_le : (lyapunovRatio d p) ^ r ≤ lyapunovRatio d q := by
      rw [lyapunovRatio_eq_sum_div_rpow d hS, lyapunovRatio_eq_sum_div_rpow d hS]
      simpa only [smul_eq_mul, hmul_p, hmul_q] using hjensen
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (lyapunovRatio_nonneg d p) r)
      hpow_le hexp.le
    rwa [← Real.rpow_mul (lyapunovRatio_nonneg d p),
      show r * ((p - 1) / (q - 1)) = 1 by dsimp only [r]; field_simp [hp1.ne', hq1.ne'],
      Real.rpow_one] at hraise

/-- Each normalized squared weight is bounded by the `1 / q`-th power of the Lyapunov ratio. -/
theorem max_sq_div_sum_sq_le_lyapunovRatio {N : ℕ} (d : Fin N → ℝ) {q : ℝ} (hq : 0 < q)
    (j : Fin N) : d j ^ 2 / (∑ i : Fin N, d i ^ 2) ≤ (lyapunovRatio d q) ^ (1 / q) := by
  set S : ℝ := ∑ i : Fin N, d i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, div_zero, lyapunovRatio_eq_zero_of_sum_sq_eq_zero hS.symm hq,
      Real.zero_rpow (one_div_pos.mpr hq).ne']
  · have hnn : 0 ≤ d j ^ 2 / S := div_nonneg (sq_nonneg _) hS.le
    have hsingle : (d j ^ 2 / S) ^ q ≤ lyapunovRatio d q := by
      rw [lyapunovRatio_eq_sum_div_rpow d hS]
      exact Finset.single_le_sum
        (fun _ _ ↦ Real.rpow_nonneg (div_nonneg (sq_nonneg _) hS.le) q) (Finset.mem_univ j)
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hnn q) hsingle (one_div_pos.mpr hq).le
    rwa [← Real.rpow_mul hnn, mul_one_div_cancel hq.ne', Real.rpow_one] at hraise

/-- Vanishing of the Lyapunov ratio for a single exponent `q > 1` is equivalent to vanishing for
every exponent `p > 1`. -/
theorem tendsto_lyapunovRatio_of_exists {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ} :
    (∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) ↔
      (∀ p > 1, Tendsto (fun n ↦ lyapunovRatio (d n) p) atTop (𝓝 0)) := by
  refine ⟨?_, fun hall ↦ ⟨2, by norm_num, hall 2 (by norm_num)⟩⟩
  rintro ⟨q, hq, hlim⟩ p hp
  rcases le_or_gt q p with hqp | hpq
  · exact squeeze_zero (fun n ↦ lyapunovRatio_nonneg (d n) p)
      (fun n ↦ lyapunovRatio_le_of_le (d n) hq.le hqp) hlim
  · have hexp : 0 < (p - 1) / (q - 1) := div_pos (sub_pos.mpr hp) (sub_pos.mpr hq)
    have h0 : (0 : ℝ) ^ ((p - 1) / (q - 1)) = 0 := Real.zero_rpow hexp.ne'
    exact squeeze_zero (fun n ↦ lyapunovRatio_nonneg (d n) p)
      (fun n ↦ lyapunovRatio_le_rpow_of_lt (d n) hp hpq) (by
        simpa only [Function.comp_def, h0] using
          (Real.continuous_rpow_const hexp.le).continuousAt.tendsto.comp hlim)

/-- Exact identity relating `lyapunovRatio d q ^ (1 / (2 * q))` to the `ℓ^{2q} / ℓ^2` norm ratio. -/
lemma lyapunovRatio_rpow_eq_norm_ratio {N : ℕ} (d : Fin N → ℝ) {q : ℝ} (hq : 0 < q) :
    (lyapunovRatio d q) ^ (1 / (2 * q)) =
      (∑ j : Fin N, |d j| ^ (2 * q)) ^ (1 / (2 * q)) /
        (∑ j : Fin N, |d j| ^ 2) ^ (1 / 2 : ℝ) := by
  have hnum : ∑ j : Fin N, (d j ^ 2) ^ q = ∑ j : Fin N, |d j| ^ (2 * q) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← sq_abs (d j), ← Real.rpow_natCast |d j| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  have hden : ∑ j : Fin N, d j ^ 2 = ∑ j : Fin N, |d j| ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq_abs (d j)).symm
  rw [lyapunovRatio_def, hnum, hden,
    Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 2; field_simp [hq.ne']

/-- Vanishing of the Lyapunov ratio at exponent `q > 0` is equivalent to vanishing of the
`ℓ^{2q} / ℓ^2` norm ratio of the weights. -/
theorem tendsto_lyapunovRatio_iff_norm_ratio {N : ℕ → ℕ} {d : ∀ n, Fin (N n) → ℝ}
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0) ↔
      Tendsto (fun n ↦
        (∑ j : Fin (N n), |d n j| ^ (2 * q)) ^ (1 / (2 * q)) /
          (∑ j : Fin (N n), |d n j| ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  have h2q : 0 < 2 * q := by positivity
  have hinv : 0 < 1 / (2 * q) := one_div_pos.mpr h2q
  simp_rw [← lyapunovRatio_rpow_eq_norm_ratio _ hq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (0 : ℝ) ^ (1 / (2 * q)) = 0 := Real.zero_rpow hinv.ne'
    simpa only [Function.comp_def, h0] using
      (Real.continuous_rpow_const hinv.le).continuousAt.tendsto.comp h
  · have h0 : (0 : ℝ) ^ (2 * q) = 0 := Real.zero_rpow h2q.ne'
    have heq : (fun n ↦ ((lyapunovRatio (d n) q) ^ (1 / (2 * q))) ^ (2 * q)) =
        fun n ↦ lyapunovRatio (d n) q := funext fun n ↦ by
      rw [← Real.rpow_mul (lyapunovRatio_nonneg (d n) q), one_div_mul_cancel h2q.ne',
        Real.rpow_one]
    simpa only [Function.comp_def, heq, h0] using
      (Real.continuous_rpow_const h2q.le).continuousAt.tendsto.comp h

/-! ### Characteristic functions of the standard complex Gaussian and torus walks -/

/-- Characteristic function of the standard isotropic complex Gaussian distribution
`stdComplexGaussian`. -/
theorem charFun_stdComplexGaussian (k : ℂ) :
    charFun (stdComplexGaussian : Measure ℂ) k = Complex.exp (-((‖k‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  rw [charFun_apply, coe_stdComplexGaussian, stdComplexGaussianMeasure_def,
    integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable (by fun_prop)]
  rw [show (fun p : ℝ × ℝ ↦
        Complex.exp ((inner ℝ (Complex.equivRealProdCLM.symm p) k : ℝ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((p.1 * k.re : ℝ) * Complex.I) *
        Complex.exp ((p.2 * k.im : ℝ) * Complex.I) from funext fun ⟨x, y⟩ ↦ by
    rw [← Complex.exp_add]; congr 1; rw [Complex.inner, Complex.equivRealProdCLM_symm_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]; push_cast; ring,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Complex.exp ((x * k.re : ℝ) * Complex.I))
      (fun y : ℝ ↦ Complex.exp ((y * k.im : ℝ) * Complex.I))]
  have h1D : ∀ r : ℝ, ∫ x : ℝ, Complex.exp ((x * r : ℝ) * Complex.I) ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      Complex.exp (-((r ^ 2 / 4 : ℝ) : ℂ)) := fun r ↦ by
    have hc := charFun_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) r
    rw [charFun_apply] at hc
    rw [show ∫ x : ℝ, Complex.exp ((x * r : ℝ) * Complex.I) ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
        ∫ x : ℝ, Complex.exp ((inner ℝ x r : ℝ) * Complex.I) ∂gaussianReal 0 (1 / 2 : ℝ≥0) from
      integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm]), hc]
    congr 1; simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; push_cast; ring
  rw [h1D k.re, h1D k.im, ← Complex.exp_add]; congr 1
  have hnormC : (k.re : ℂ) ^ 2 + (k.im : ℂ) ^ 2 = (‖k‖ : ℂ) ^ 2 := by
    exact_mod_cast (show k.re ^ 2 + k.im ^ 2 = ‖k‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring)
  push_cast; rw [← hnormC]; ring

/-- Single-mode Haar circle integral giving the order-zero Bessel function `J_0 (a ‖k‖)`. -/
theorem integral_cexp_inner_fourier_haarAddCircle (a : ℝ) (k : ℂ) :
    ∫ u : UnitAddCircle,
      Complex.exp ((inner ℝ k ((a : ℂ) * fourier (-1 : ℤ) u) : ℝ) * Complex.I)
      ∂AddCircle.haarAddCircle = (Real.besselJ 0 (a * ‖k‖) : ℂ) := by
  rw [integral_haarAddCircle_unit]
  have hinner : ∀ x : ℝ, inner ℝ k ((a : ℂ) * fourier (-1 : ℤ) (x : UnitAddCircle)) =
      a * ‖k‖ * Real.cos (2 * Real.pi * x - (-k.arg)) := fun x ↦ by
    rw [Complex.inner, fourier_coe_apply, Complex.ofReal_one, div_one,
      show Complex.exp (2 * Real.pi * Complex.I * (-1 : ℤ) * (x : ℂ)) =
          (Real.cos (2 * Real.pi * x) : ℂ) - (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℤ) * (x : ℂ) =
          ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
          sub_eq_add_neg],
      show (((a : ℂ) * ((Real.cos (2 * Real.pi * x) : ℂ) -
          (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I)) * starRingEnd ℂ k).re =
          a * (k.re * Real.cos (2 * Real.pi * x) - k.im * Real.sin (2 * Real.pi * x)) by
        simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]; ring]
    rw [← Complex.norm_mul_cos_arg k, ← Complex.norm_mul_sin_arg k, sub_neg_eq_add, Real.cos_add]
    ring
  simp_rw [hinner]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ Complex.exp (Complex.I * ((a * ‖k‖ : ℝ) : ℂ) * Real.cos (θ - (-k.arg))))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one] at hsub
  rw [show ∫ x in (0 : ℝ)..1,
      Complex.exp (((a * ‖k‖ * Real.cos (2 * Real.pi * x - (-k.arg)) : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a * ‖k‖ : ℝ) : ℂ) * Real.cos (θ - (-k.arg))) by
    rw [← hsub]; exact intervalIntegral.integral_congr fun x _ ↦ by congr 1; push_cast; ring,
    Real.integral_exp_I_mul_cos_sub (a * ‖k‖) (-k.arg), Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- Exact characteristic function of the unrescaled torus walk `torusWalk d`. -/
theorem charFun_torusLaw_torusWalk {N : ℕ} (d : Fin N → ℝ) (k : ℂ) :
    charFun (torusLaw (torusWalk d) (continuous_torusWalk d).measurable : Measure ℂ) k =
      ∏ j : Fin N, (Real.besselJ 0 (d j * ‖k‖) : ℂ) := by
  rw [charFun_apply, coe_torusLaw,
    integral_map (continuous_torusWalk d).measurable.aemeasurable (by fun_prop),
    show (fun θ : UnitAddTorus (Fin N) ↦
        Complex.exp ((inner ℝ (torusWalk d θ) k : ℝ) * Complex.I)) =
      fun θ : UnitAddTorus (Fin N) ↦ ∏ j : Fin N,
        Complex.exp ((inner ℝ k ((d j : ℂ) * fourier (-1 : ℤ) (θ j)) : ℝ) * Complex.I) from
      funext fun θ ↦ by
        rw [← Complex.exp_sum]; congr 1
        rw [real_inner_comm, torusWalk_def, inner_sum, Complex.ofReal_sum, Finset.sum_mul],
    integral_prod_torusHaarMeasure (fun j u ↦
      Complex.exp ((inner ℝ k ((d j : ℂ) * fourier (-1 : ℤ) u) : ℝ) * Complex.I))]
  exact Finset.prod_congr rfl fun j _ ↦ integral_cexp_inner_fourier_haarAddCircle (d j) k

private lemma torusRescaledWalk_eq_torusWalk {N : ℕ} (d : Fin N → ℝ) :
    torusRescaledWalk d = torusWalk (fun j ↦ d j / walkScale d) := by
  ext θ; rw [torusRescaledWalk_def, torusWalk_def, torusWalk_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

/-- Exact characteristic function of the rescaled torus walk `torusRescaledWalk d`. -/
theorem charFun_torusLaw_torusRescaledWalk {N : ℕ} (d : Fin N → ℝ) (k : ℂ) :
    charFun (torusLaw (torusRescaledWalk d) (continuous_torusRescaledWalk d).measurable : Measure ℂ)
        k =
      ∏ j : Fin N, (Real.besselJ 0 ((d j / walkScale d) * ‖k‖) : ℂ) := by
  simpa only [← torusRescaledWalk_eq_torusWalk d] using
    charFun_torusLaw_torusWalk (fun j ↦ d j / walkScale d) k

/-- For `ℚ`-linearly independent eigenenergies `E`, the infinite time average of the characteristic
oscillation `exp(i ⟪k, Y_n(t)⟫)` equals the product of order-zero Bessel functions. -/
theorem hasTimeAvg_cexp_inner_rescaledWalk {N : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (d : Fin N → ℝ) (k : ℂ) :
    HasTimeAvg (fun t ↦ Complex.exp ((inner ℝ k (rescaledWalk d E t) : ℝ) * Complex.I))
      (∏ j : Fin N, (Real.besselJ 0 ((d j / walkScale d) * ‖k‖) : ℂ)) := by
  let F : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun θ ↦ Complex.exp ((inner ℝ k (torusRescaledWalk d θ) : ℝ) * Complex.I), by
      have : Continuous (torusRescaledWalk d) := continuous_torusRescaledWalk d; fun_prop⟩
  have hkw := hasTimeAvg_continuous_torusFlow hE F
  have hfn : (fun t ↦ F (torusFlow E t)) =
      fun t ↦ Complex.exp ((inner ℝ k (rescaledWalk d E t) : ℝ) * Complex.I) :=
    funext fun t ↦ congrArg (fun z ↦ Complex.exp ((inner ℝ k z : ℝ) * Complex.I))
      (torusRescaledWalk_torusFlow d E t)
  have hint : ∫ θ : UnitAddTorus (Fin N), F θ ∂(torusHaarMeasure N) =
      ∏ j : Fin N, (Real.besselJ 0 ((d j / walkScale d) * ‖k‖) : ℂ) := by
    rw [← charFun_torusLaw_torusRescaledWalk d k, charFun_apply, coe_torusLaw,
      integral_map (continuous_torusRescaledWalk d).measurable.aemeasurable (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [F, real_inner_comm])
  rwa [hfn, hint] at hkw

/-! ### Sharp elementary bounds and cumulant analyticity for `J_0` and `log J_0` -/

private noncomputable def besselTerm (t : ℝ) (j : ℕ) : ℝ :=
  (t / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))

private lemma hasSum_besselJ_zero_alt (t : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselTerm t j) (Real.besselJ 0 t) := by
  simpa only [Nat.cast_zero, add_zero, besselTerm, mul_div_assoc] using
    Real.hasSum_besselJ_natCast 0 t

private lemma besselTerm_antitone {t : ℝ} (ht : |t| ≤ 2) (j : ℕ) :
    besselTerm t (j + 1) ≤ besselTerm t j := by
  have hsq : (t / 2) ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [show besselTerm t (j + 1) = besselTerm t j * ((t / 2) ^ 2 / ((j + 1 : ℝ) ^ 2)) by
    simp only [besselTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hj1]]
  exact mul_le_of_le_one_right
    (div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j) (by positivity))
    ((div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))

private lemma bessel_pair_step (t : ℝ) (m k : ℕ) :
    ∑ j ∈ Finset.range (2 * (m + 1) + k), (-1 : ℝ) ^ j * besselTerm t j =
      (∑ j ∈ Finset.range (2 * m + k), (-1 : ℝ) ^ j * besselTerm t j) +
        (-1 : ℝ) ^ (2 * m + k) * (besselTerm t (2 * m + k) - besselTerm t (2 * m + k + 1)) := by
  rw [show 2 * (m + 1) + k = (2 * m + k) + 1 + 1 by ring,
    Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; ring

/-- Alternating-series lower bound `1 - t^2 / 4 ≤ J_0(t)` for `|t| ≤ 2`. -/
theorem besselJ_zero_ge_one_sub_sq_div_four {t : ℝ} (ht : |t| ≤ 2) :
    1 - t ^ 2 / 4 ≤ Real.besselJ 0 t := by
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ j * besselTerm t j)
      atTop (𝓝 (Real.besselJ 0 t)) := (hasSum_besselJ_zero_alt t).tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  refine ge_of_tendsto' hlim fun m ↦ ?_
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      besselTerm, Nat.factorial_zero, Nat.factorial_one]; norm_num; ring_nf; exact le_rfl
  | succ m ih =>
    rw [bessel_pair_step t m 2, show (-1 : ℝ) ^ (2 * m + 2) = 1 by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num]
    linarith [besselTerm_antitone ht (2 * m + 2)]

/-- Alternating-series upper bound `J_0(t) ≤ 1 - t^2 / 4 + t^4 / 64` for `|t| ≤ 2`. -/
theorem besselJ_zero_le_one_sub_sq_div_four_add {t : ℝ} (ht : |t| ≤ 2) :
    Real.besselJ 0 t ≤ 1 - t ^ 2 / 4 + t ^ 4 / 64 := by
  have hlim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (2 * m + 3), (-1 : ℝ) ^ j * besselTerm t j)
      atTop (𝓝 (Real.besselJ 0 t)) := (hasSum_besselJ_zero_alt t).tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  refine le_of_tendsto' hlim fun m ↦ ?_
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      besselTerm, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
    norm_num; ring_nf; exact le_rfl
  | succ m ih =>
    rw [bessel_pair_step t m 3, show (-1 : ℝ) ^ (2 * m + 3) = -1 by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]; norm_num]
    linarith [besselTerm_antitone ht (2 * m + 3)]

/-- Strict positivity of `J_0(t)` on the closed unit interval `|t| ≤ 1`. -/
theorem besselJ_zero_pos_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : 0 < Real.besselJ 0 t := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  linarith [besselJ_zero_ge_one_sub_sq_div_four (t := t) (by linarith)]

private lemma log_one_sub_le_neg_sub_sq_div_two {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log (1 - y) ≤ -y - y ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) y, HasDerivAt f (-(x ^ 2) / (1 - x)) x := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun z ↦ Real.log (1 - z)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have hsum : HasDerivAt f (-1 / (1 - x) + 1 + x) x := (hlog.add (hasDerivAt_id x)).add hsq
    rwa [show -1 / (1 - x) + 1 + x = -(x ^ 2) / (1 - x) by field_simp [h1x]; ring] at hsum
  have hle : f y ≤ f 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by linarith [(interior_subset hx).2]))
    (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
  rw [show f 0 = 0 by simp [f]] at hle; dsimp only [f] at hle; linarith

/-- Sharp upper bound `log (J_0(t)) ≤ -t^2 / 4 - t^4 / 128` for `|t| ≤ 1`. -/
theorem log_besselJ_zero_le_neg_sq_div_four_sub {t : ℝ} (ht : |t| ≤ 1) :
    Real.log (Real.besselJ 0 t) ≤ -t ^ 2 / 4 - t ^ 4 / 128 := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  let y : ℝ := t ^ 2 / 4 - t ^ 4 / 64
  have hy0 : 0 ≤ y := by dsimp only [y]; nlinarith [sq_nonneg t]
  have hy1 : y < 1 := by dsimp only [y]; nlinarith [sq_nonneg (t ^ 2)]
  have hlog : Real.log (Real.besselJ 0 t) ≤ Real.log (1 - y) :=
    Real.log_le_log (besselJ_zero_pos_of_abs_le_one ht)
      (by dsimp only [y]; linarith [besselJ_zero_le_one_sub_sq_div_four_add (t := t) (by linarith)])
  have hrem : -y - y ^ 2 / 2 ≤ -t ^ 2 / 4 - t ^ 4 / 128 := by
    have hdiff : (-t ^ 2 / 4 - t ^ 4 / 128) - (-y - y ^ 2 / 2) =
        t ^ 4 * (1 / 128 - t ^ 2 / 256 + t ^ 4 / 8192) := by dsimp only [y]; ring
    linarith [mul_nonneg (show (0 : ℝ) ≤ t ^ 4 by positivity)
      (show 0 ≤ 1 / 128 - t ^ 2 / 256 + t ^ 4 / 8192 by nlinarith [sq_nonneg (t ^ 2)])]
  exact (hlog.trans (log_one_sub_le_neg_sub_sq_div_two hy0 hy1)).trans hrem

/-- Two-sided quadratic approximation `|log (J_0(t)) + t^2 / 4| ≤ t^4 / 8` for `|t| ≤ 1`. -/
theorem abs_log_besselJ_zero_add_sq_div_four_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.log (Real.besselJ 0 t) + t ^ 2 / 4| ≤ t ^ 4 / 8 := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hup := log_besselJ_zero_le_neg_sq_div_four_sub ht
  let u : ℝ := t ^ 2 / 4
  have hu4 : u ≤ 1 / 4 := by dsimp only [u]; linarith
  have h1u : 0 < 1 - u := by linarith
  have hlow : -t ^ 2 / 4 - t ^ 4 / 8 ≤ Real.log (Real.besselJ 0 t) := by
    have h3 : -u - 2 * u ^ 2 ≤ 1 - (1 - u)⁻¹ := by
      have hdiff : (1 - (1 - u)⁻¹) - (-u - 2 * u ^ 2) = u ^ 2 * (1 - 2 * u) / (1 - u) := by
        field_simp [h1u.ne']; ring
      linarith [div_nonneg (mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - 2 * u by linarith)) h1u.le]
    have h4 := (h3.trans (Real.one_sub_inv_le_log_of_pos h1u)).trans
      (Real.log_le_log h1u (besselJ_zero_ge_one_sub_sq_div_four (t := t) (by linarith)))
    rwa [show -u - 2 * u ^ 2 = -t ^ 2 / 4 - t ^ 4 / 8 by dsimp only [u]; ring] at h4
  exact abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ t ^ 4 by positivity]⟩

/-- Real analyticity of `x ↦ log (J_0(x))` at every point with `|x| ≤ 1`. -/
theorem analyticAt_log_besselJ_zero {x : ℝ} (hx : |x| ≤ 1) :
    AnalyticAt ℝ (fun y ↦ Real.log (Real.besselJ 0 y)) x :=
  (by simpa using Real.analyticAt_besselJ_natCast 0 x : AnalyticAt ℝ (Real.besselJ 0) x).log
    (besselJ_zero_pos_of_abs_le_one hx)

/-- First derivative of `J_1` at the origin equals `1 / 2`. -/
lemma deriv_besselJ_one_zero : deriv (Real.besselJ 1) 0 = 1 / 2 := by
  obtain ⟨hdiff1, hcont_d1⟩ := contDiff_infty_iff_deriv.mp
    (by simpa using Real.contDiff_besselJ_natCast 1 : ContDiff ℝ ∞ (Real.besselJ 1))
  have hdiff_d1 := (contDiff_infty_iff_deriv.mp hcont_d1).1
  have hdiff0 := (contDiff_infty_iff_deriv.mp
    (by simpa using Real.contDiff_besselJ_natCast 0 : ContDiff ℝ ∞ (Real.besselJ 0))).1
  have heq : (fun y : ℝ ↦ y * Real.besselJ 0 y) =
      fun y : ℝ ↦ Real.besselJ 1 y + y * deriv (Real.besselJ 1) y := funext fun y ↦ by
    have h2 : HasDerivAt (fun z : ℝ ↦ z * Real.besselJ 1 z)
        (1 * Real.besselJ 1 y + y * deriv (Real.besselJ 1) y) y :=
      (hasDerivAt_id y).mul (hdiff1 y).hasDerivAt
    simpa only [one_mul] using (Real.hasDerivAt_mul_besselJ_one y).unique h2
  have hlhs : HasDerivAt (fun y : ℝ ↦ y * Real.besselJ 0 y) 1 0 := by
    have h : HasDerivAt (fun y : ℝ ↦ y * Real.besselJ 0 y)
        (1 * Real.besselJ 0 0 + 0 * deriv (Real.besselJ 0) 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (hdiff0 0).hasDerivAt
    simpa [Real.besselJ_zero_zero] using h
  have hrhs : HasDerivAt (fun y : ℝ ↦ Real.besselJ 1 y + y * deriv (Real.besselJ 1) y)
      (2 * deriv (Real.besselJ 1) 0) 0 := by
    have h : HasDerivAt (fun y : ℝ ↦ Real.besselJ 1 y + y * deriv (Real.besselJ 1) y)
        (deriv (Real.besselJ 1) 0 +
          (1 * deriv (Real.besselJ 1) 0 + 0 * deriv (deriv (Real.besselJ 1)) 0)) 0 :=
      (hdiff1 0).hasDerivAt.add ((hasDerivAt_id (0 : ℝ)).mul (hdiff_d1 0).hasDerivAt)
    rwa [show deriv (Real.besselJ 1) 0 +
      (1 * deriv (Real.besselJ 1) 0 + 0 * deriv (deriv (Real.besselJ 1)) 0) =
      2 * deriv (Real.besselJ 1) 0 by ring] at h
  rw [heq] at hlhs; linarith [hlhs.unique hrhs]

/-- First cumulant coefficient `b_1 = (log J_0)''(0) / 2 = -1 / 4`. -/
theorem iteratedDeriv_two_log_besselJ_zero_div_two :
    iteratedDeriv 2 (fun x ↦ Real.log (Real.besselJ 0 x)) 0 / 2 = -1 / 4 := by
  have hderiv_ev : deriv (fun x ↦ Real.log (Real.besselJ 0 x)) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ -Real.besselJ 1 x / Real.besselJ 0 x := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    have habs : |x| ≤ 1 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
    exact ((Real.hasDerivAt_besselJ_zero x).log (besselJ_zero_pos_of_abs_le_one habs).ne').deriv
  have hdiff1 := (contDiff_infty_iff_deriv.mp
    (by simpa using Real.contDiff_besselJ_natCast 1 : ContDiff ℝ ∞ (Real.besselJ 1))).1 0
  have hJ10 : Real.besselJ 1 0 = 0 := by simp [Real.besselJ_zero]
  have hnum : HasDerivAt (fun x ↦ -Real.besselJ 1 x) (-1 / 2) 0 := by
    have h : HasDerivAt (fun x ↦ -Real.besselJ 1 x) (-deriv (Real.besselJ 1) 0) 0 :=
      hdiff1.hasDerivAt.neg
    rwa [deriv_besselJ_one_zero, ← neg_div] at h
  have hden : HasDerivAt (Real.besselJ 0) 0 0 := by
    simpa [hJ10] using Real.hasDerivAt_besselJ_zero 0
  have hquot : HasDerivAt (fun x ↦ -Real.besselJ 1 x / Real.besselJ 0 x) (-1 / 2) 0 := by
    have hd := hnum.fun_div hden (by rw [Real.besselJ_zero_zero]; norm_num)
    simpa [Real.besselJ_zero_zero, hJ10] using hd
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hquot.deriv]; norm_num

/-! ### Central limit theorem under the Lyapunov condition (forward and converse) -/

/-- Continuity of the rescaled planar walk `rescaledWalk d E`. -/
lemma continuous_rescaledWalk {N : ℕ} (d E : Fin N → ℝ) : Continuous (rescaledWalk d E) := by
  rw [show rescaledWalk d E = fun t ↦ ((walkScale d)⁻¹ : ℂ) * sffAmplitude d E t from
    funext fun t ↦ rescaledWalk_def d E t]
  exact continuous_const.mul (continuous_sffAmplitude d E)

private lemma abs_div_walkScale_le_one {N : ℕ} (d : Fin N → ℝ) (j : Fin N) :
    |d j / walkScale d| ≤ 1 := by
  set S : ℝ := ∑ i : Fin N, d i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS0.eq_or_lt with hS | hS
  · rw [walkScale_def]; change |d j / Real.sqrt S| ≤ 1
    rw [← hS, Real.sqrt_zero, div_zero, abs_zero]; exact zero_le_one
  · have hsq : (d j / walkScale d) ^ 2 ≤ 1 := by
      rw [div_pow, walkScale_sq, div_le_one hS]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (d j / walkScale d), abs_nonneg (d j / walkScale d)]

private lemma sum_mul_sq_div_four {N : ℕ} {d : Fin N → ℝ} (hd : 0 < ∑ i : Fin N, d i ^ 2) (r : ℝ) :
    ∑ j : Fin N, ((d j / walkScale d) * r) ^ 2 / 4 = r ^ 2 / 4 := by
  rw [show ∑ j : Fin N, ((d j / walkScale d) * r) ^ 2 / 4 =
      ((∑ j : Fin N, d j ^ 2) / walkScale d ^ 2) * (r ^ 2 / 4) by
    rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
    walkScale_sq, div_self hd.ne', one_mul]

private lemma sum_mul_pow_four {N : ℕ} (d : Fin N → ℝ) (r : ℝ) :
    ∑ j : Fin N, ((d j / walkScale d) * r) ^ 4 = r ^ 4 * lyapunovRatio d 2 := by
  rw [lyapunovRatio_def, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ i : Fin N, d i ^ 2) ^ (2 : ℝ) = walkScale d ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, walkScale_sq]; norm_cast,
    show (d j ^ 2) ^ (2 : ℝ) = d j ^ 4 by norm_cast; ring]
  ring

private lemma prod_besselJ_bounds {N : ℕ} {d : Fin N → ℝ} (hd : 0 < ∑ i : Fin N, d i ^ 2)
    {r : ℝ} (hr : |r| ≤ 1) :
    Real.exp (-r ^ 2 / 4 - r ^ 4 / 8) ≤
      ∏ j : Fin N, Real.besselJ 0 ((d j / walkScale d) * r) ∧
    ∏ j : Fin N, Real.besselJ 0 ((d j / walkScale d) * r) ≤
      Real.exp (-r ^ 2 / 4 - (r ^ 4 / 128) * lyapunovRatio d 2) := by
  have hle1 : ∀ j : Fin N, |(d j / walkScale d) * r| ≤ 1 := fun j ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_div_walkScale_le_one d j) (abs_nonneg r)).trans
      (by linarith)
  have hprod : ∏ j : Fin N, Real.besselJ 0 ((d j / walkScale d) * r) =
      Real.exp (∑ j : Fin N, Real.log (Real.besselJ 0 ((d j / walkScale d) * r))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦
      (Real.exp_log (besselJ_zero_pos_of_abs_le_one (hle1 j))).symm
  rw [hprod, Real.exp_le_exp, Real.exp_le_exp]
  refine ⟨?_, ?_⟩
  · have hR := lyapunovRatio_le_one d (by norm_num : (1 : ℝ) ≤ 2)
    refine (show -r ^ 2 / 4 - r ^ 4 / 8 ≤ -r ^ 2 / 4 - (r ^ 4 / 8) * lyapunovRatio d 2 by
      nlinarith [show (0 : ℝ) ≤ r ^ 4 / 8 by positivity]).trans ?_
    rw [show -r ^ 2 / 4 - (r ^ 4 / 8) * lyapunovRatio d 2 =
        ∑ j : Fin N, (-(((d j / walkScale d) * r) ^ 2 / 4) - ((d j / walkScale d) * r) ^ 4 / 8) by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_mul_sq_div_four hd r,
        ← Finset.sum_div, sum_mul_pow_four d r]; ring]
    exact Finset.sum_le_sum fun j _ ↦ by
      linarith [(abs_le.mp (abs_log_besselJ_zero_add_sq_div_four_le (hle1 j))).1]
  · refine (Finset.sum_le_sum fun j _ ↦ show Real.log (Real.besselJ 0 ((d j / walkScale d) * r)) ≤
        -(((d j / walkScale d) * r) ^ 2 / 4) - ((d j / walkScale d) * r) ^ 4 / 128 by
      linarith [log_besselJ_zero_le_neg_sq_div_four_sub (hle1 j)]).trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_mul_sq_div_four hd r,
      ← Finset.sum_div, sum_mul_pow_four d r]; ring

/-- Forward Lyapunov central limit theorem: if the weights `d n` have positive total squared mass
and satisfy the Lyapunov condition for some `q > 1`, then the torus pushforward laws of the
rescaled walks converge weakly to `stdComplexGaussian`. -/
theorem thm_CLT_lyapunovplus {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (d n)) (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 stdComplexGaussian) := by
  have hR2 : Tendsto (fun n ↦ lyapunovRatio (d n) 2) atTop (𝓝 0) :=
    (tendsto_lyapunovRatio_of_exists.mp hlyap) 2 (by norm_num)
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun k ↦ ?_
  simp_rw [charFun_torusLaw_torusRescaledWalk, charFun_stdComplexGaussian]
  rw [show (fun n ↦ ∏ j : Fin (N n), (Real.besselJ 0 ((d n j / walkScale (d n)) * ‖k‖) : ℂ)) =
      fun n ↦ ((∏ j : Fin (N n), Real.besselJ 0 ((d n j / walkScale (d n)) * ‖k‖) : ℝ) : ℂ) from
    funext fun n ↦ (Complex.ofReal_prod _ _).symm, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  have hR2_sqrt : Tendsto (fun n ↦ (lyapunovRatio (d n) 2) ^ (1 / 2 : ℝ) * ‖k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simpa only [Function.comp_def, h0, zero_mul] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hR2).mul_const (‖k‖ ^ 2)
  have hsmall : ∀ᶠ n in atTop, ∀ j : Fin (N n), |(d n j / walkScale (d n)) * ‖k‖| ≤ 1 := by
    filter_upwards [hR2_sqrt.eventually (gt_mem_nhds zero_lt_one)] with n hn j
    have hsq : ((d n j / walkScale (d n)) * ‖k‖) ^ 2 ≤ 1 := by
      rw [mul_pow, div_pow, walkScale_sq]
      exact (mul_le_mul_of_nonneg_right
        (max_sq_div_sum_sq_le_lyapunovRatio (d n) two_pos j) (sq_nonneg _)).trans hn.le
    nlinarith [sq_abs ((d n j / walkScale (d n)) * ‖k‖),
      abs_nonneg ((d n j / walkScale (d n)) * ‖k‖)]
  have hlog_lim :
      Tendsto (fun n ↦ ∑ j : Fin (N n), Real.log (Real.besselJ 0 ((d n j / walkScale (d n)) * ‖k‖)))
        atTop (𝓝 (-(‖k‖ ^ 2 / 4))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hR2.const_mul (‖k‖ ^ 4 / 8))
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← sum_mul_sq_div_four (hd n) ‖k‖,
      ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ abs_log_besselJ_zero_add_sq_div_four_le (hn j)).trans_eq <| by
        rw [← Finset.sum_div, sum_mul_pow_four (d n) ‖k‖]; ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
  filter_upwards [hsmall] with n hn
  simp only [Function.comp_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (besselJ_zero_pos_of_abs_le_one (hn j))

/-- Combined Kronecker–Weyl and Lyapunov CLT statement for `ℚ`-linearly independent energies. -/
theorem thm_CLT_lyapunovplus_of_linearIndependent {N : ℕ → ℕ}
    (d E : ∀ n, Fin (N n) → ℝ) (hE : ∀ n, LinearIndependent ℚ (E n))
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hlyap : ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) :
    (∀ (n : ℕ) {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k), Tendsto τ atTop atTop →
      Tendsto (fun k ↦ timeWindowLaw (rescaledWalk (d n) (E n))
          (continuous_rescaledWalk (d n) (E n)).measurable (hτ_pos k))
        atTop (𝓝 (torusLaw (torusRescaledWalk (d n))
          (continuous_torusRescaledWalk (d n)).measurable))) ∧
    Tendsto (fun n ↦ torusLaw (torusRescaledWalk (d n))
        (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 stdComplexGaussian) := by
  refine ⟨fun n τ hτ_pos hτ_top ↦ ?_, thm_CLT_lyapunovplus d hd hlyap⟩
  have hcomp : torusRescaledWalk (d n) ∘ torusFlow (E n) = rescaledWalk (d n) (E n) :=
    funext fun t ↦ torusRescaledWalk_torusFlow (d n) (E n) t
  simpa only [hcomp] using tendsto_timeWindowLaw_torusLaw (hE n) (torusRescaledWalk (d n))
    (continuous_torusRescaledWalk (d n)) hτ_pos hτ_top

private lemma tendsto_lyapunovRatio_of_tendsto_prod_besselJ_one {N : ℕ → ℕ}
    {d : ∀ n, Fin (N n) → ℝ} (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hprod : Tendsto (fun n ↦ ∏ j : Fin (N n), Real.besselJ 0 (d n j / walkScale (d n)))
      atTop (𝓝 (Real.exp (-1 / 4)))) :
    ∀ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0) := by
  have hlog : Tendsto
      (fun n ↦ Real.log (∏ j : Fin (N n), Real.besselJ 0 (d n j / walkScale (d n))))
      atTop (𝓝 (-1 / 4)) := by
    simpa only [Function.comp_def, Real.log_exp] using
      (Real.continuousAt_log (Real.exp_pos (-1 / 4)).ne').tendsto.comp hprod
  have hR2 : Tendsto (fun n ↦ lyapunovRatio (d n) 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ lyapunovRatio_nonneg (d n) 2) (fun n ↦ ?_)
      (by simpa using ((tendsto_const_nhds (x := (-1 / 4 : ℝ))).sub hlog).const_mul 128)
    have hpos : 0 < ∏ j : Fin (N n), Real.besselJ 0 (d n j / walkScale (d n)) :=
      Finset.prod_pos fun j _ ↦ besselJ_zero_pos_of_abs_le_one (abs_div_walkScale_le_one (d n) j)
    have hlog_le := Real.log_le_log hpos
      (by simpa only [mul_one] using (prod_besselJ_bounds (hd n) (r := 1) (by norm_num)).2)
    rw [Real.log_exp] at hlog_le; linarith
  exact tendsto_lyapunovRatio_of_exists.mp ⟨2, by norm_num, hR2⟩

/-- Converse Lyapunov central limit theorem: weak convergence of the torus laws of the rescaled
walks to `stdComplexGaussian` implies that the Lyapunov ratios vanish for all `q > 1`. -/
theorem thm_CLT_lyapunovplus_converse {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hconv : Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (d n)) (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 stdComplexGaussian)) :
    ∀ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0) := by
  have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv) (1 : ℂ)
  rw [charFun_stdComplexGaussian] at hcf
  simp_rw [charFun_torusLaw_torusRescaledWalk, norm_one, mul_one, one_pow] at hcf
  refine tendsto_lyapunovRatio_of_tendsto_prod_besselJ_one hd ?_
  simpa only [Function.comp_def,
    show (fun n ↦ (∏ j : Fin (N n), (Real.besselJ 0 (d n j / walkScale (d n)) : ℂ)).re) =
      fun n ↦ ∏ j : Fin (N n), Real.besselJ 0 (d n j / walkScale (d n)) from
        funext fun n ↦ by rw [← Complex.ofReal_prod, Complex.ofReal_re],
    show (Complex.exp (-((1 / 4 : ℝ) : ℂ))).re = Real.exp (-1 / 4) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]; ring_nf] using
    Complex.continuous_re.continuousAt.tendsto.comp hcf

/-- Equivalence form of the Lyapunov central limit theorem for the rescaled torus walks. -/
theorem thm_CLT_lyapunovplus_iff {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2) :
    Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (d n)) (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 stdComplexGaussian) ↔
      ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0) :=
  ⟨fun hconv ↦ ⟨2, by norm_num, thm_CLT_lyapunovplus_converse d hd hconv 2 (by norm_num)⟩,
    thm_CLT_lyapunovplus d hd⟩

/-- Strengthened Gaussian converse: if the torus laws of the rescaled walks converge weakly to
any Gaussian probability measure `μ` on `ℂ`, then the Lyapunov ratios vanish for all `q > 1`
and necessarily `μ = stdComplexGaussian`. -/
theorem thm_CLT_lyapunovplus_converse_of_isGaussian {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    {μ : ProbabilityMeasure ℂ} (hG : IsGaussian (μ : Measure ℂ))
    (hconv : Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (d n)) (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 μ)) :
    (∀ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0)) ∧ μ = stdComplexGaussian := by
  have : IsGaussian (μ : Measure ℂ) := hG
  set v : ℝ := Var[fun z : ℂ ↦ inner ℝ (1 : ℂ) z; (μ : Measure ℂ)]
  have hnorm_lim : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Tendsto (fun n ↦ ∏ j : Fin (N n), Real.besselJ 0 ((d n j / walkScale (d n)) * t))
        atTop (𝓝 (Real.exp (-(t ^ 2 * v / 2)))) := fun t ht0 ht1 ↦ by
    have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv) (t : ℂ)
    simp_rw [charFun_torusLaw_torusRescaledWalk] at hcf
    have hlhs : (fun n ↦ ‖∏ j : Fin (N n),
        (Real.besselJ 0 ((d n j / walkScale (d n)) * ‖(t : ℂ)‖) : ℂ)‖) =
        fun n ↦ ∏ j : Fin (N n), Real.besselJ 0 ((d n j / walkScale (d n)) * t) := funext fun n ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, ← Complex.ofReal_prod,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
      refine Finset.prod_pos fun j _ ↦ besselJ_zero_pos_of_abs_le_one ?_
      rw [abs_mul, abs_of_pos ht0]
      exact (mul_le_mul_of_nonneg_right (abs_div_walkScale_le_one (d n) j) ht0.le).trans
        (by linarith)
    have hrhs : ‖charFun (μ : Measure ℂ) (t : ℂ)‖ = Real.exp (-(t ^ 2 * v / 2)) := by
      rw [IsGaussian.charFun_eq (t : ℂ), Complex.norm_exp]
      have hvar : Var[fun z : ℂ ↦ inner ℝ (t : ℂ) z; (μ : Measure ℂ)] = t ^ 2 * v := by
        rw [show (fun z : ℂ ↦ inner ℝ (t : ℂ) z) = fun z : ℂ ↦ t * inner ℝ (1 : ℂ) z from
          funext fun z ↦ by
            rw [show (t : ℂ) = t • (1 : ℂ) by simp [Complex.real_smul], inner_smul_left]; simp,
          variance_const_mul]
      have hm : (∫ x : ℂ, ((inner ℝ (t : ℂ) x : ℝ) : ℂ) ∂(μ : Measure ℂ)) =
          ((∫ x : ℂ, inner ℝ (t : ℂ) x ∂(μ : Measure ℂ) : ℝ) : ℂ) := integral_ofReal
      dsimp only; rw [hvar, hm]; congr 1
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.div_ofNat_re, zero_sub, sub_zero]
    simpa only [hlhs, hrhs] using hcf.norm
  have hv_bounds : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 / 2 ≤ v ∧ v ≤ 1 / 2 + t ^ 2 / 4 := fun t ht0 ht1 ↦ by
    have hlim := hnorm_lim t ht0 ht1
    have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have hlow := Real.exp_le_exp.mp (ge_of_tendsto' hlim fun n ↦
      (prod_besselJ_bounds (hd n) ht_abs).1)
    have hup_pt : ∀ n, ∏ j : Fin (N n), Real.besselJ 0 ((d n j / walkScale (d n)) * t) ≤
        Real.exp (-t ^ 2 / 4) := fun n ↦ by
      have hnn : 0 ≤ t ^ 4 / 128 * lyapunovRatio (d n) 2 :=
        mul_nonneg (by positivity) (lyapunovRatio_nonneg (d n) 2)
      exact (prod_besselJ_bounds (hd n) ht_abs).2.trans (Real.exp_le_exp.mpr (by linarith))
    have hup := Real.exp_le_exp.mp (le_of_tendsto' hlim hup_pt)
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    exact ⟨by nlinarith, by nlinarith⟩
  have hv_eq : v = 1 / 2 := by
    have hv_ge : 1 / 2 ≤ v := (hv_bounds 1 zero_lt_one le_rfl).1
    by_contra hne
    have hv_gt : 1 / 2 < v := lt_of_le_of_ne hv_ge (Ne.symm hne)
    set t : ℝ := min 1 (Real.sqrt (v - 1 / 2))
    have ht0 : 0 < t := lt_min zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr hv_gt))
    have ht2 : t ^ 2 ≤ v - 1 / 2 :=
      (by nlinarith [min_le_right (1 : ℝ) (Real.sqrt (v - 1 / 2))] :
        t ^ 2 ≤ (Real.sqrt (v - 1 / 2)) ^ 2).trans_eq (Real.sq_sqrt (sub_nonneg.mpr hv_ge))
    linarith [(hv_bounds t ht0 (min_le_left _ _)).2]
  have hall := tendsto_lyapunovRatio_of_tendsto_prod_besselJ_one hd
    (by simpa only [mul_one, show -(1 ^ 2 * v / 2) = -1 / 4 by rw [hv_eq]; norm_num] using
      hnorm_lim 1 zero_lt_one le_rfl)
  exact ⟨hall, tendsto_nhds_unique hconv
    (thm_CLT_lyapunovplus d hd ⟨2, by norm_num, hall 2 (by norm_num)⟩)⟩

/-- Contrapositive form of the Gaussian converse: if the weights fail the Lyapunov condition, then
the torus laws of the rescaled walks do not converge weakly to any Gaussian distribution on `ℂ`. -/
theorem not_tendsto_isGaussian_of_not_lyapunov {N : ℕ → ℕ} (d : ∀ n, Fin (N n) → ℝ)
    (hd : ∀ n, 0 < ∑ j : Fin (N n), d n j ^ 2)
    (hnot : ¬ ∃ q > 1, Tendsto (fun n ↦ lyapunovRatio (d n) q) atTop (𝓝 0))
    (μ : ProbabilityMeasure ℂ) (hG : IsGaussian (μ : Measure ℂ)) :
    ¬ Tendsto
      (fun n ↦ torusLaw (torusRescaledWalk (d n)) (continuous_torusRescaledWalk (d n)).measurable)
      atTop (𝓝 μ) := fun hconv ↦
  hnot ⟨2, by norm_num,
    (thm_CLT_lyapunovplus_converse_of_isGaussian d hd hG hconv).1 2 (by norm_num)⟩

end Papers.arxiv_2505_05199
