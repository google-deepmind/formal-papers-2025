module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import PaperLib.Analysis.FrequencyEnvelope.HardyAlgebra
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev Norms, Fourier Transforms, and Scattering of Rational Solitons

Exact $L^2$, $\dot{H}^{1/2}$, $\dot{H}^s$, and Bessel-potential $H^s$ norm formulas, exact
Fourier transforms, genuine Hilbert-transform consistency for $|\nabla|$, and scattering in all
Sobolev norms for rational solutions to the 1D Half-Wave Maps equation, formalized under standard
Lean axioms following Gaspard Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps
Equation" (arXiv:2502.08604), including `integral_pow_mul_exp_neg_complex_Ioi` and
`integral_inv_sub_mul_inv_sub_conj`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped ComplexConjugate ENNReal BesselPotentialSpace SchwartzMap ZeroAtInfty

/-! ### 1. Exact Fourier Transform of Rational Poles -/

private lemma ofReal_sub_ne_zero {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) : (x : ℂ) - a ≠ 0 := fun h ↦
  ha <| by simpa using congr_arg Complex.im h
private lemma norm_ofReal_sub_sq (a : ℂ) (x : ℝ) :
    ‖(x : ℂ) - a‖ ^ 2 = (x - a.re) ^ 2 + a.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
private lemma integrable_inv_sub_sq_norm {a : ℂ} (ha : a.im ≠ 0) :
    Integrable (fun x : ℝ ↦ ((x - a.re) ^ 2 + a.im ^ 2)⁻¹) := by
  refine (((integrable_inv_one_add_mul_sq (inv_ne_zero ha)).const_mul
    (a.im ^ 2)⁻¹).comp_sub_right a.re).congr (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]; have hy : a.im ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp [hy, ha]; ring
/-- Square-integrability of $x \mapsto ((x - a)^{k+1})^{-1}$ for $\mathrm{Im}(a) \neq 0$. -/
theorem memLp_inv_sub_pow (k : ℕ) {a : ℂ} (ha : a.im ≠ 0) :
    MemLp (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹) :=
    Continuous.inv₀ ((Complex.continuous_ofReal.sub continuous_const).pow _) fun x ↦
      pow_ne_zero _ (ofReal_sub_ne_zero ha x)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ((integrable_inv_sub_sq_norm ha).const_mul ((|a.im| ^ (2 * k))⁻¹)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv, norm_pow, inv_pow, ← pow_mul]
  have h1 : |a.im| ≤ ‖(x : ℂ) - a‖ := by simpa using Complex.abs_im_le_norm ((x : ℂ) - a)
  have h2 : |a.im| ^ (2 * k) * ((x - a.re) ^ 2 + a.im ^ 2) ≤ ‖(x : ℂ) - a‖ ^ ((k + 1) * 2) := by
    rw [← norm_ofReal_sub_sq a x,
      show ‖(x : ℂ) - a‖ ^ ((k + 1) * 2) = ‖(x : ℂ) - a‖ ^ (2 * k) * ‖(x : ℂ) - a‖ ^ 2 by
        rw [← pow_add]; ring_nf]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 _) (sq_nonneg _)
  exact (inv_anti₀ (by positivity) h2).trans_eq (mul_inv _ _)
/-- Integrability of the product $((x - a)^{k+1})^{-1} ((x - b)^{k+1})^{-1}$. -/
theorem integrable_inv_sub_pow_mul_inv_sub_pow (k : ℕ) {a b : ℂ} (ha : a.im ≠ 0) (hb : b.im ≠ 0) :
    Integrable (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹ * (((x : ℂ) - b) ^ (k + 1))⁻¹) :=
  (memLp_inv_sub_pow k ha).integrable_mul (memLp_inv_sub_pow k hb)
/-- One-sided exponential Fourier transform of $x \mapsto (x - a)^{-1}$, $\mathrm{Im}(a) > 0$. -/
def cauchyFourier (a : ℂ) (ξ : ℝ) : ℂ :=
  if ξ < 0 then 2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ))
  else 0
theorem cauchyFourier_def (a : ℂ) (ξ : ℝ) : cauchyFourier a ξ =
    if ξ < 0 then 2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ))
    else 0 := rfl
/-- Positive-frequency conjugate counterpart of `cauchyFourier`. -/
def cauchyFourierPos (a : ℂ) (ξ : ℝ) : ℂ := if 0 < ξ then
  -2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * conj a * (ξ : ℂ)) else 0
theorem cauchyFourierPos_def (a : ℂ) (ξ : ℝ) : cauchyFourierPos a ξ = if 0 < ξ then
  -2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * conj a * (ξ : ℂ))
  else 0 := rfl
theorem cauchyFourierPos_eq_conj_neg (a : ℂ) (ξ : ℝ) :
    cauchyFourierPos a ξ = conj (cauchyFourier a (-ξ)) := by
  simp only [cauchyFourierPos_def, cauchyFourier_def, Left.neg_neg_iff]; split_ifs with h
  · simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
      map_neg, Complex.ofReal_neg]; ring_nf
  · simp
private lemma norm_cauchyFourier (a : ℂ) (ξ : ℝ) :
    ‖cauchyFourier a ξ‖ =
      if ξ < 0 then 2 * Real.pi * Real.exp (2 * Real.pi * a.im * ξ) else 0 := by
  simp only [cauchyFourier_def]; split_ifs with h
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
    congr 2; simp [Complex.mul_re, Complex.mul_im]
  · simp
private lemma integrable_pow_mul_exp_Iic (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ n * Real.exp (c * ξ)) (Set.Iic 0) := by
  have hc2 : 0 < c / 2 := by linarith
  refine ((integrableOn_exp_mul_Iic hc2 0).const_mul ((n.factorial : ℝ) / (c / 2) ^ n)).mono'
    ((continuous_abs.pow n).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with ξ hξ
  have hnn : 0 ≤ -ξ := by linarith [Set.mem_Iic.mp hξ]
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonpos hξ]
  have hexp := Real.pow_div_factorial_le_exp ((c / 2) * (-ξ)) (mul_nonneg hc2.le hnn) n
  rw [mul_pow] at hexp
  have h1 : (-ξ) ^ n ≤ ((n.factorial : ℝ) / (c / 2) ^ n) * Real.exp ((c / 2) * (-ξ)) := by
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hcp : (0 : ℝ) < (c / 2) ^ n := pow_pos hc2 n
    calc (-ξ) ^ n = ((n.factorial : ℝ) / (c / 2) ^ n) *
          (((c / 2) ^ n * (-ξ) ^ n) / (n.factorial : ℝ)) := by field_simp [hfac.ne', hcp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  calc (-ξ) ^ n * Real.exp (c * ξ)
      ≤ (((n.factorial : ℝ) / (c / 2) ^ n) * Real.exp ((c / 2) * (-ξ))) * Real.exp (c * ξ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (c / 2) ^ n) * Real.exp ((c / 2) * ξ) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma measurable_cauchyFourier (a : ℂ) : Measurable (cauchyFourier a) :=
  Measurable.ite measurableSet_Iio (measurable_const.mul (Complex.continuous_exp.measurable.comp
    (measurable_const.mul Complex.continuous_ofReal.measurable))) measurable_const
/-- Integrability of `cauchyFourier a` for $\mathrm{Im}(a) > 0$. -/
theorem integrable_cauchyFourier {a : ℂ} (ha : 0 < a.im) : Integrable (cauchyFourier a) := by
  refine ((integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_mul_Iic (by positivity : 0 < 2 * Real.pi * a.im) 0).const_mul
      (2 * Real.pi))).mono'
    (measurable_cauchyFourier a).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [norm_cauchyFourier]; by_cases h : ξ < 0
  · simp [h, Set.indicator_of_mem (Set.mem_Iic.mpr h.le)]
  · simp only [h, ↓reduceIte]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
/-- Square-integrability of `cauchyFourier a` weighted by any Bessel weight. -/
theorem memLp_bessel_mul_cauchyFourier (r : ℝ) {a : ℂ} (ha : 0 < a.im) :
    MemLp (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * cauchyFourier a ξ) 2
      (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * cauchyFourier a ξ) volume :=
    ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_pow 2)).rpow_const fun _ ↦
      Or.inl (by dsimp; positivity))).measurable.mul
      (measurable_cauchyFourier a)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  let m : ℕ := Nat.ceil (max r 0)
  have hrm : r ≤ (m : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have hc : 0 < 4 * Real.pi * a.im := by positivity
  refine ((integrable_indicator_iff measurableSet_Iic).mpr
    (((integrableOn_exp_mul_Iic hc 0).add (integrable_pow_mul_exp_Iic (2 * m) hc)).const_mul
      ((2 : ℝ) ^ m * (2 * Real.pi) ^ 2))).mono' (hmeas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  have h1nn : 0 ≤ 1 + ξ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h1nn _), ← Real.rpow_natCast ((1 + ξ ^ 2) ^ (r / 2)) 2,
    ← Real.rpow_mul h1nn, show r / 2 * (2 : ℕ) = r by push_cast; ring, norm_cauchyFourier]
  by_cases h : ξ < 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, Set.indicator_of_mem (Set.mem_Iic.mpr h.le),
      mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (2 * Real.pi * a.im * ξ) = 4 * Real.pi * a.im * ξ by push_cast; ring]
    have hpow : (1 + ξ ^ 2) ^ r ≤ (2 : ℝ) ^ m * (1 + |ξ| ^ (2 * m)) := by
      have h1 : (1 + ξ ^ 2) ^ r ≤ (1 + ξ ^ 2) ^ m := by
        rw [← Real.rpow_natCast (1 + ξ ^ 2) m]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ξ]) hrm
      refine h1.trans ((pow_le_pow_left₀ h1nn
        (show 1 + ξ ^ 2 ≤ 2 * max (1 : ℝ) (ξ ^ 2) by
          linarith [le_max_left (1 : ℝ) (ξ ^ 2), le_max_right (1 : ℝ) (ξ ^ 2)]) m).trans ?_)
      rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total (1 : ℝ) (ξ ^ 2) with hle | hle
      · rw [max_eq_right hle, ← sq_abs, ← pow_mul]; linarith
      · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (abs_nonneg ξ) (2 * m)]
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity :
      0 ≤ (2 * Real.pi) ^ 2 * Real.exp (4 * Real.pi * a.im * ξ))
    exact hmul.trans_eq (by dsimp only [Pi.add_apply]; ring)
  · simp only [h, ↓reduceIte, zero_pow two_ne_zero, mul_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by dsimp only [Pi.add_apply]; positivity) _
theorem memLp_cauchyFourier {a : ℂ} (ha : 0 < a.im) :
    MemLp (cauchyFourier a) 2 (volume : Measure ℝ) := by
  simpa using memLp_bessel_mul_cauchyFourier 0 ha
theorem integrable_cauchyFourierPos {a : ℂ} (ha : 0 < a.im) :
    Integrable (cauchyFourierPos a) :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (integrable_cauchyFourier ha).comp_neg).congr
    (.of_forall fun ξ ↦ (cauchyFourierPos_eq_conj_neg a ξ).symm)
theorem memLp_bessel_mul_cauchyFourierPos (r : ℝ) {a : ℂ} (ha : 0 < a.im) :
    MemLp (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * cauchyFourierPos a ξ) 2
      (volume : Measure ℝ) := by
  have h := (memLp_bessel_mul_cauchyFourier r ha).comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * cauchyFourierPos a ξ) volume :=
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ by simp [Function.comp_apply, cauchyFourierPos_eq_conj_neg])
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr
    (.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [cauchyFourierPos_eq_conj_neg, neg_sq, norm_mul, norm_mul, Complex.norm_conj]
theorem memLp_cauchyFourierPos {a : ℂ} (ha : 0 < a.im) :
    MemLp (cauchyFourierPos a) 2 (volume : Measure ℝ) := by
  simpa using memLp_bessel_mul_cauchyFourierPos 0 ha
private lemma integrableOn_pow_mul_exp_neg_complex_Ioi (k : ℕ) {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) (Set.Ioi 0) := by
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ k * Real.exp (-c.re * u)) (Set.Ioi 0) := by
    have h0 := (integrable_pow_mul_exp_Iic k hc).comp_neg
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici]
    simpa [IntegrableOn, abs_neg, mul_neg, neg_mul] using h0
  refine hneg.mono' ((Complex.continuous_ofReal.pow k).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simp [Complex.mul_re]
/-- Exact Laplace integral $\int_0^\infty u^k e^{-c u}\,du = k!/c^{k+1}$ ($\mathrm{Re}(c)>0$). -/
theorem integral_pow_mul_exp_neg_complex_Ioi (k : ℕ) {c : ℂ} (hc : 0 < c.re) :
    ∫ u : ℝ in Set.Ioi 0, (u : ℂ) ^ k * Complex.exp (-c * (u : ℂ)) =
      (k.factorial : ℂ) / c ^ (k + 1) := by
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc; exact lt_irrefl 0 hc
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_exp_mul_complex_Ioi (by simp; linarith : (-c).re < 0) 0]; simp [div_neg, neg_div]
  | succ k ih =>
    let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (k + 1) * Complex.exp (-c * (u : ℂ))
    let F' : ℝ → ℂ := fun u ↦ ((k + 1 : ℕ) : ℂ) * ((u : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) -
      c * ((u : ℂ) ^ (k + 1) * Complex.exp (-c * (u : ℂ)))
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k) u := by
        simpa using Complex.ofRealCLM.hasDerivAt.fun_pow (k + 1)
      have h2 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-c * (r : ℂ)))
          (-c * Complex.exp (-c * (u : ℂ))) u := by
        simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul (-c)).cexp
      exact (h1.fun_mul h2).congr_deriv (by dsimp only [F']; ring)
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      ((Complex.continuous_ofReal.pow (k + 1)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        ).continuousWithinAt
    have hint : IntegrableOn F' (Set.Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg_complex_Ioi k hc).const_mul _).sub
        ((integrableOn_pow_mul_exp_neg_complex_Ioi (k + 1) hc).const_mul _)
    have htop : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_inv_atTop_zero.const_mul (((k + 2).factorial : ℝ) / c.re ^ (k + 2))).trans_eq
          (by simp))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.norm_exp,
        show (-c * (u : ℂ)).re = -(c.re * u) by simp [Complex.mul_re], Real.exp_neg]
      have h2 : (Real.exp (c.re * u))⁻¹ ≤
          ((k + 2).factorial : ℝ) / (c.re ^ (k + 2) * u ^ (k + 2)) := by
        rw [← inv_div, ← mul_pow]
        exact inv_anti₀ (by positivity)
          (Real.pow_div_factorial_le_exp (c.re * u) (mul_nonneg hc.le hu.le) (k + 2))
      calc u ^ (k + 1) * (Real.exp (c.re * u))⁻¹
          ≤ u ^ (k + 1) * (((k + 2).factorial : ℝ) / (c.re ^ (k + 2) * u ^ (k + 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((k + 2).factorial : ℝ) / c.re ^ (k + 2) * u⁻¹ := by
            have hcp : (0 : ℝ) < c.re ^ (k + 2) := pow_pos hc _
            rw [show u ^ (k + 2) = u ^ (k + 1) * u by rw [pow_succ]]
            field_simp [hu.ne', hcp.ne']
    have hzero : ∫ u in Set.Ioi (0 : ℝ), F' u = 0 := by
      simpa [F] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), F' u =
        ((k + 1 : ℕ) : ℂ) * (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) -
          c * (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-c * (u : ℂ))) := by
      rw [integral_sub ((integrableOn_pow_mul_exp_neg_complex_Ioi k hc).const_mul _)
        ((integrableOn_pow_mul_exp_neg_complex_Ioi (k + 1) hc).const_mul _),
        integral_const_mul, integral_const_mul]
    have heq : c * (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-c * (u : ℂ))) =
        ((k + 1 : ℕ) : ℂ) * ((k.factorial : ℂ) / c ^ (k + 1)) := by
      rw [← ih]; linear_combination hsplit - hzero
    apply mul_left_cancel₀ hc0; rw [heq, Nat.factorial_succ, pow_succ]; push_cast
    field_simp [hc0]; ring
/-- Elementary inverse Fourier transform of `(2πi ξ)^k * cauchyFourier a ξ`. -/
theorem fourierInv_pow_mul_cauchyFourier (k : ℕ) {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) x =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / ((x : ℂ) - a) ^ (k + 1) := by
  rw [Real.fourierInv_eq']
  have h1 : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) •
      ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ)) =
      Set.indicator (Set.Iio 0) (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) ^ (k + 1) *
        ((ξ : ℂ) ^ k * Complex.exp ((2 * Real.pi * Complex.I * ((x : ℂ) - a)) * (ξ : ℂ)))) := by
    ext ξ; simp only [cauchyFourier_def, Set.indicator_apply, Set.mem_Iio, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; split_ifs with h
    · rw [mul_pow, pow_succ]
      calc Complex.exp (↑(2 * Real.pi * (x * ξ)) * Complex.I) *
            ((2 * Real.pi * Complex.I) ^ k * (ξ : ℂ) ^ k *
              (2 * Real.pi * Complex.I * Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ))))
          = (2 * Real.pi * Complex.I) ^ k * (2 * Real.pi * Complex.I) * ((ξ : ℂ) ^ k *
              (Complex.exp (↑(2 * Real.pi * (x * ξ)) * Complex.I) *
                Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ)))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 3; push_cast; ring
    · simp
  rw [h1, integral_indicator measurableSet_Iio, ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_const_mul]
  let c : ℂ := 2 * Real.pi * Complex.I * ((x : ℂ) - a)
  have hcre : 0 < c.re := by
    rw [show c.re = 2 * Real.pi * a.im by simp [c, Complex.mul_re, Complex.mul_im]]; positivity
  have hcomp := integral_comp_neg_Iic (0 : ℝ)
    (fun u : ℝ ↦ (-(u : ℂ)) ^ k * Complex.exp (-c * (u : ℂ)))
  simp only [neg_zero, Complex.ofReal_neg, neg_neg, mul_neg, neg_mul] at hcomp
  rw [hcomp, show (fun u : ℝ ↦ (-(u : ℂ)) ^ k * Complex.exp (-(c * (u : ℂ)))) =
      fun u : ℝ ↦ (-1 : ℂ) ^ k * ((u : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) from funext fun u ↦ by
        rw [neg_eq_neg_one_mul, mul_pow, neg_mul]; ring,
    integral_const_mul, integral_pow_mul_exp_neg_complex_Ioi k hcre]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hne : (x : ℂ) - a ≠ 0 := ofReal_sub_ne_zero ha.ne' x
  have hcp : c ^ (k + 1) = (2 * Real.pi * Complex.I) ^ (k + 1) * ((x : ℂ) - a) ^ (k + 1) :=
    mul_pow _ _ _; rw [hcp]; field_simp [hpi, hne]
theorem fourierInv_cauchyFourier {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    𝓕⁻ (cauchyFourier a) x = ((x : ℂ) - a)⁻¹ := by
  simpa using fourierInv_pow_mul_cauchyFourier 0 ha x
theorem fourierInv_cauchyFourierPos {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    𝓕⁻ (cauchyFourierPos a) x = ((x : ℂ) - conj a)⁻¹ := by
  rw [Real.fourierInv_eq']
  have h1 : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) •
      cauchyFourierPos a ξ) = Set.indicator (Set.Ioi 0) (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I) *
        Complex.exp ((2 * Real.pi * Complex.I * ((x : ℂ) - conj a)) * (ξ : ℂ))) := by
    ext ξ; simp only [cauchyFourierPos_def, Set.indicator_apply, Set.mem_Ioi, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]; split_ifs with h
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · simp
  rw [h1, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi
    (by simp [Complex.mul_re, Complex.mul_im]; nlinarith [Real.pi_pos, ha]) 0]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_pos.ne', Complex.I_ne_zero]
  have hne : (x : ℂ) - conj a ≠ 0 := ofReal_sub_ne_zero (by simp; linarith) x
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hpi, hne]
/-- Square-integrability of `(2πi ξ)^k * cauchyFourier a ξ` for $\mathrm{Im}(a) > 0$. -/
theorem memLp_pow_mul_cauchyFourier (k : ℕ) {a : ℂ} (ha : 0 < a.im) :
    MemLp (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) 2
      (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) volume :=
    ((((continuous_const.mul Complex.continuous_ofReal).pow k).measurable).mul
      (measurable_cauchyFourier a)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrable_indicator_iff measurableSet_Iic).mpr
    ((integrable_pow_mul_exp_Iic (2 * k) (by positivity : 0 < 4 * Real.pi * a.im)).const_mul
      ((2 * Real.pi) ^ (2 * k + 2)))).mono' (hmeas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, norm_cauchyFourier]
  by_cases h : ξ < 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, Set.indicator_of_mem (Set.mem_Iic.mpr h.le)]
    simp only [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    rw [show k * 2 = 2 * k by ring,
      show (2 : ℕ) * (2 * Real.pi * a.im * ξ) = 4 * Real.pi * a.im * ξ by push_cast; ring]
    ring_nf; exact le_rfl
  · simp only [h, ↓reduceIte, mul_zero, zero_pow two_ne_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
private lemma integrable_pow_mul_cauchyFourier (k : ℕ) {a : ℂ} (ha : 0 < a.im) :
    Integrable (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) volume :=
    ((((continuous_const.mul Complex.continuous_ofReal).pow k).measurable).mul
      (measurable_cauchyFourier a)).aestronglyMeasurable
  refine ((integrable_indicator_iff measurableSet_Iic).mpr
    ((integrable_pow_mul_exp_Iic k (by positivity : 0 < 2 * Real.pi * a.im)).const_mul
      ((2 * Real.pi) ^ (k + 1)))).mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, norm_cauchyFourier]
  by_cases h : ξ < 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, Set.indicator_of_mem (Set.mem_Iic.mpr h.le),
      mul_pow, pow_succ]; ring_nf; exact le_rfl
  · simp only [h, ↓reduceIte, mul_zero]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
/-- Exact $L^2$ Fourier transform of the $k$-th derivative of $x \mapsto (x - a)^{-1}$. -/
theorem fourier_iteratedDeriv_inv_sub_toLp (k : ℕ) {a : ℂ} (ha : 0 < a.im) :
    𝓕 (((memLp_inv_sub_pow k ha.ne').const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))).toLp
        (fun x : ℝ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * (((x : ℂ) - a) ^ (k + 1))⁻¹)) =
      (memLp_pow_mul_cauchyFourier k ha).toLp
        (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := (memLp_pow_mul_cauchyFourier k ha).toLp _
  have hf := (memLp_inv_sub_pow k ha.ne').const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))
  have hu : 𝓕⁻ g = hf.toLp _ := by
    refine Lp.ext ((Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ g)
      (hf.locallyIntegrable (by norm_num)) fun φ ↦ ?_).trans hf.coeFn_toLp.symm)
    rw [← Lp.fourierInv_toTemperedDistribution_eq g,
      Lp.fourierInv_toTemperedDistribution_apply g (integrable_pow_mul_cauchyFourier k ha)
        (memLp_pow_mul_cauchyFourier k ha).coeFn_toLp φ]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [fourierInv_pow_mul_cauchyFourier k ha x, div_eq_mul_inv])
  rw [← hu, FourierTransform.fourier_fourierInv_eq]
theorem fourier_inv_sub_toLp {a : ℂ} (ha : 0 < a.im) :
    𝓕 ((memLp_inv_sub_pow 0 ha.ne').toLp (fun x : ℝ ↦ (((x : ℂ) - a) ^ 1)⁻¹)) =
      (memLp_cauchyFourier ha).toLp (cauchyFourier a) := by
  simpa using fourier_iteratedDeriv_inv_sub_toLp 0 ha
theorem fourier_inv_sub_conj_toLp {a : ℂ} (ha : 0 < a.im) :
    𝓕 ((memLp_inv_sub_pow 0 (by simp; linarith : (conj a).im ≠ 0)).toLp
        (fun x : ℝ ↦ (((x : ℂ) - conj a) ^ 1)⁻¹)) =
      (memLp_cauchyFourierPos ha).toLp (cauchyFourierPos a) := by
  let g : Lp ℂ 2 (volume : Measure ℝ) := (memLp_cauchyFourierPos ha).toLp (cauchyFourierPos a)
  have hne : (conj a).im ≠ 0 := by simp; linarith
  have hu : 𝓕⁻ g = (memLp_inv_sub_pow 0 hne).toLp _ := by
    refine Lp.ext ((Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ g)
      ((memLp_inv_sub_pow 0 hne).locallyIntegrable (by norm_num)) fun φ ↦ ?_).trans
        (memLp_inv_sub_pow 0 hne).coeFn_toLp.symm)
    rw [← Lp.fourierInv_toTemperedDistribution_eq g,
      Lp.fourierInv_toTemperedDistribution_apply g (integrable_cauchyFourierPos ha)
        (memLp_cauchyFourierPos ha).coeFn_toLp φ]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [fourierInv_cauchyFourierPos ha x, zero_add, pow_one])
  rw [← hu, FourierTransform.fourier_fourierInv_eq]

/-! ### 2. Exact Plancherel Integrals, Derivatives, Gamma Norms, and Decay -/

private lemma re_integral_ofReal (f : ℝ → ℝ) : (∫ x : ℝ, (f x : ℂ)).re = ∫ x : ℝ, f x := by
  by_cases hf : Integrable f
  · have hcf : Integrable (fun x : ℝ ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hcf]
    simp [Complex.reCLM_apply]
  · have hcf : ¬ Integrable (fun x : ℝ ↦ (f x : ℂ)) := fun h ↦
      hf ((Complex.reCLM.integrable_comp h).congr (.of_forall fun _ ↦ by simp))
    rw [integral_undef hcf, integral_undef hf, Complex.zero_re]
/-- Unified exact Plancherel scalar product for higher-order upper-half-plane poles. -/
theorem integral_inv_sub_pow_mul_inv_sub_conj_pow (k : ℕ) {a b : ℂ} (ha : 0 < a.im)
    (hb : 0 < b.im) :
    ∫ x : ℝ, (((x : ℂ) - a) ^ (k + 1))⁻¹ * (((x : ℂ) - conj b) ^ (k + 1))⁻¹ =
      (-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
        ((k.factorial : ℂ) ^ 2 * (a - conj b) ^ (2 * k + 1)) := by
  let ua := ((memLp_inv_sub_pow k ha.ne').const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))).toLp _
  let ub := ((memLp_inv_sub_pow k hb.ne').const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))).toLp _
  have hpl : inner ℂ (𝓕 ub) (𝓕 ua) = inner ℂ ub ua :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map ub ua
  have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hL : inner ℂ ub ua = (k.factorial : ℂ) ^ 2 *
      ∫ x : ℝ, (((x : ℂ) - a) ^ (k + 1))⁻¹ * (((x : ℂ) - conj b) ^ (k + 1))⁻¹ := by
    rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [((memLp_inv_sub_pow k ha.ne').const_mul _).coeFn_toLp,
      ((memLp_inv_sub_pow k hb.ne').const_mul _).coeFn_toLp] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
      map_inv₀, map_pow, map_sub, Complex.conj_ofReal]
    linear_combination (k.factorial : ℂ) ^ 2 * (((x : ℂ) - a) ^ (k + 1))⁻¹ *
      (((x : ℂ) - conj b) ^ (k + 1))⁻¹ * hm1
  have hR : inner ℂ (𝓕 ub) (𝓕 ua) = (-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) *
      ((2 * k).factorial : ℂ) / (a - conj b) ^ (2 * k + 1) := by
    rw [L2.inner_def, fourier_iteratedDeriv_inv_sub_toLp k ha,
      fourier_iteratedDeriv_inv_sub_toLp k hb]
    let c : ℂ := -2 * Real.pi * Complex.I * (a - conj b)
    have hcre : 0 < c.re := by simp [c, Complex.mul_re, Complex.mul_im]; nlinarith [Real.pi_pos]
    have hpt : (fun ξ : ℝ ↦ inner ℂ (((memLp_pow_mul_cauchyFourier k hb).toLp _) ξ)
          (((memLp_pow_mul_cauchyFourier k ha).toLp _) ξ)) =ᵐ[volume]
        Set.indicator (Set.Iio 0) (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ)) ^ (2 * k + 2) *
          ((-(ξ : ℂ)) ^ (2 * k) * Complex.exp (c * (ξ : ℂ)))) := by
      filter_upwards [(memLp_pow_mul_cauchyFourier k ha).coeFn_toLp,
        (memLp_pow_mul_cauchyFourier k hb).coeFn_toLp] with ξ hξa hξb
      rw [hξa, hξb, RCLike.inner_apply, Set.indicator_apply, cauchyFourier_def, cauchyFourier_def]
      by_cases h : ξ < 0
      · have hexp : Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ)) *
            starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * b * (ξ : ℂ))) =
            Complex.exp (c * (ξ : ℂ)) := by
          rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          dsimp only [c]; ring
        simp only [h, ↓reduceIte, Set.mem_Iio, map_mul, map_pow, map_ofNat, Complex.conj_ofReal,
          Complex.conj_I]
        have hI : (-Complex.I) ^ k * Complex.I ^ k = 1 := by
          rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
        have hI2 : (Complex.I : ℂ) * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        have hneg : (-(ξ : ℂ)) ^ (2 * k) = (ξ : ℂ) ^ k * (ξ : ℂ) ^ k := by
          rw [pow_mul, neg_sq, ← pow_mul, two_mul, pow_add]
        have h2p : (2 * (Real.pi : ℂ)) ^ (2 * k + 2) =
            (2 * Real.pi) ^ k * (2 * Real.pi) ^ k * (2 * Real.pi) ^ 2 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hneg, h2p, ← hexp, show (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ k =
            (2 * Real.pi) ^ k * Complex.I ^ k * (ξ : ℂ) ^ k by simp only [mul_pow],
          show (2 * (Real.pi : ℂ) * -Complex.I * (ξ : ℂ)) ^ k =
            (2 * Real.pi) ^ k * (-Complex.I) ^ k * (ξ : ℂ) ^ k by simp only [mul_pow]]
        linear_combination (2 * (Real.pi : ℂ)) ^ k * (2 * Real.pi) ^ k * (2 * Real.pi) ^ 2 *
          ((ξ : ℂ) ^ k * (ξ : ℂ) ^ k) * Complex.exp (-2 * Real.pi * Complex.I * a * (ξ : ℂ)) *
          starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * b * (ξ : ℂ))) *
          ((-Complex.I) ^ k * Complex.I ^ k * hI2 + hI)
      · simp [h]
    rw [integral_congr_ae hpt, integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_Iic_eq_integral_Iio, integral_const_mul]
    have hcomp := integral_comp_neg_Iic (0 : ℝ)
      (fun u : ℝ ↦ (u : ℂ) ^ (2 * k) * Complex.exp (-c * (u : ℂ)))
    simp only [neg_zero, Complex.ofReal_neg, neg_neg, mul_neg, neg_mul] at hcomp
    rw [show (∫ ξ in Set.Iic (0 : ℝ), (-(ξ : ℂ)) ^ (2 * k) * Complex.exp (c * (ξ : ℂ))) =
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (2 * k) * Complex.exp (-c * (u : ℂ)) by
          simpa [mul_neg, neg_mul] using hcomp, integral_pow_mul_exp_neg_complex_Ioi (2 * k) hcre]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_pos.ne']
    have hab : a - conj b ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith
    have hinv : ((-1 : ℂ) ^ k * (-Complex.I))⁻¹ = (-1 : ℂ) ^ k * Complex.I :=
      inv_eq_of_mul_eq_one_right <| by
        rw [mul_mul_mul_comm, hm1, one_mul, neg_mul, Complex.I_mul_I, neg_neg]
    have hc_pow : c ^ (2 * k + 1) = ((-1 : ℂ) ^ k * (-Complex.I)) *
        ((2 * Real.pi) ^ (2 * k + 1) * (a - conj b) ^ (2 * k + 1)) := by
      dsimp only [c]; rw [show -2 * (Real.pi : ℂ) * Complex.I * (a - conj b) =
        (-Complex.I) * ((2 * Real.pi) * (a - conj b)) by ring, mul_pow, mul_pow,
        pow_succ (-Complex.I), pow_mul (-Complex.I), neg_sq, Complex.I_sq]
    rw [hc_pow, show (2 * (Real.pi : ℂ)) ^ (2 * k + 2) =
      (2 * Real.pi) * (2 * Real.pi) ^ (2 * k + 1) by rw [← pow_succ'],
      div_eq_mul_inv, mul_inv, hinv]; field_simp [hpi, hab]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hL, hR] at hpl; apply mul_left_cancel₀ (pow_ne_zero 2 hfac); rw [← hpl]; field_simp [hfac]
/-- Exact Cauchy scalar product integral for upper-half-plane poles. -/
theorem integral_inv_sub_mul_inv_sub_conj {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * ((x : ℂ) - conj b)⁻¹ =
      (2 * Real.pi * Complex.I) / (a - conj b) := by
  simpa using integral_inv_sub_pow_mul_inv_sub_conj_pow 0 ha hb
/-- Spin-vector $L^2$ inner product of two single-pole rational solitons. -/
theorem lemma_scalar {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (s₁ s₂ : Fin 3 → ℂ) :
    ∫ x : ℝ, dotProduct (((x : ℂ) - a)⁻¹ • s₁) (vecConj (((x : ℂ) - b)⁻¹ • s₂)) =
      (2 * Real.pi * Complex.I) * dotProduct s₁ (vecConj s₂) / (a - conj b) := by
  have heq : (fun x : ℝ ↦ dotProduct (((x : ℂ) - a)⁻¹ • s₁) (vecConj (((x : ℂ) - b)⁻¹ • s₂))) =
      fun x : ℝ ↦ (((x : ℂ) - a)⁻¹ * ((x : ℂ) - conj b)⁻¹) * dotProduct s₁ (vecConj s₂) := by
    ext x; rw [vecConj_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      map_inv₀, map_sub, Complex.conj_ofReal]; ring
  rw [heq, integral_mul_const, integral_inv_sub_mul_inv_sub_conj ha hb]; ring
/-- Diagonal $L^2$ norm squared of a single-pole rational soliton. -/
theorem integral_spinNormSq_inv_sub {a : ℂ} (ha : 0 < a.im) (s₁ : Fin 3 → ℂ) :
    ∫ x : ℝ, spinNormSq (((x : ℂ) - a)⁻¹ • s₁) = Real.pi * spinNormSq s₁ / a.im := by
  have h := congr_arg Complex.re (lemma_scalar ha ha s₁ s₁)
  rw [show (fun x : ℝ ↦ dotProduct (((x : ℂ) - a)⁻¹ • s₁) (vecConj (((x : ℂ) - a)⁻¹ • s₁))) =
      fun x : ℝ ↦ ((spinNormSq (((x : ℂ) - a)⁻¹ • s₁) : ℝ) : ℂ) from
        funext fun x ↦ dotProduct_vecConj_self _,
    re_integral_ofReal, dotProduct_vecConj_self,
    show a - conj a = (2 * a.im : ℝ) * Complex.I by apply Complex.ext <;> simp; ring] at h
  have hne : (a.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [h, show (2 * Real.pi * Complex.I) * (spinNormSq s₁ : ℂ) / ((2 * a.im : ℝ) * Complex.I) =
    ((Real.pi * spinNormSq s₁ / a.im : ℝ) : ℂ) by push_cast; field_simp [hne, Complex.I_ne_zero],
    Complex.ofReal_re]
/-- Explicit $k$-th spatial derivative of $u \mapsto (u - a)^{-1}$. -/
theorem iteratedDeriv_inv_sub (k : ℕ) (a : ℂ) (ha : a.im ≠ 0) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ ((u : ℂ) - a)⁻¹) x =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / ((x : ℂ) - a) ^ (k + 1) := by
  suffices h : iteratedDeriv k (fun u : ℝ ↦ ((u : ℂ) - a)⁻¹) =
      fun u : ℝ ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) / ((u : ℂ) - a) ^ (k + 1) from congr_fun h x
  induction k with
  | zero => ext u; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext u; have hne := ofReal_sub_ne_zero ha u
    have h1 : HasDerivAt (fun r : ℝ ↦ ((r : ℂ) - a) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * ((u : ℂ) - a) ^ k) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt.sub_const a).fun_pow (k + 1)
    exact ((hasDerivAt_const u ((-1 : ℂ) ^ k * (k.factorial : ℂ))).fun_div h1
      (pow_ne_zero _ hne)).congr_deriv
        (by rw [Nat.factorial_succ]; push_cast; field_simp [hne]; ring) |>.deriv
private lemma contDiff_inv_sub {a : ℂ} (ha : a.im ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ((u : ℂ) - a)⁻¹) :=
  (Complex.ofRealCLM.contDiff.sub contDiff_const).inv (ofReal_sub_ne_zero ha)
theorem iteratedDeriv_ratSolNeg_term (k : ℕ) (a : ℂ) (ha : a.im ≠ 0) (s : Fin 3 → ℂ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ ((u : ℂ) - a)⁻¹ • s) x =
      ((-1 : ℂ) ^ k * (k.factorial : ℂ) / ((x : ℂ) - a) ^ (k + 1)) • s := by
  rw [iteratedDeriv_smul_const ((contDiff_inv_sub ha).contDiffAt.of_le (by simp)) s,
    iteratedDeriv_inv_sub k a ha x]
theorem iteratedDeriv_ratSolNeg {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, (x j).im ≠ 0) (u : ℝ) :
    iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s x r) u =
      ∑ j : Fin N, ((-1 : ℂ) ^ k * (k.factorial : ℂ) / ((u : ℂ) - x j) ^ (k + 1)) • s j := by
  have hfun : (fun r : ℝ ↦ ratSolNeg s x r) =
      ∑ j : Fin N, (fun r : ℝ ↦ ((r : ℂ) - x j)⁻¹ • s j) := by
    ext r i; simp [ratSolNeg_def, Finset.sum_apply]
  have hcd : ∀ j ∈ (univ : Finset (Fin N)),
      ContDiffAt ℝ k (fun r : ℝ ↦ ((r : ℂ) - x j)⁻¹ • s j) u := fun j _ ↦
    ((contDiff_inv_sub (hx j)).smul (contDiff_const (c := s j))).contDiffAt.of_le (by simp)
  rw [hfun, iteratedDeriv_sum hcd]
  exact sum_congr rfl fun j _ ↦ iteratedDeriv_ratSolNeg_term k (x j) (hx j) (s j) u
private lemma contDiff_ratSolNeg {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, (x j).im ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ ratSolNeg s x r) := by
  simp only [ratSolNeg_def]
  exact ContDiff.sum fun j _ ↦ (contDiff_inv_sub (hx j)).smul (contDiff_const (c := s j))
private lemma central_binom_gamma (k : ℕ) :
    Real.pi * ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k)) =
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]; simp
  | succ k ih =>
    have hg1 := Real.Gamma_add_one (s := (k : ℝ) + 1 / 2) (by positivity)
    have hg2 := Real.Gamma_add_one (s := (k : ℝ) + 1) (by positivity)
    have hgn : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show (((k + 1 : ℕ) : ℝ) + 1 / 2) = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      show (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) + 1 by push_cast; ring, hg1, hg2,
      show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_add,
      show Real.sqrt Real.pi * (((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)) /
          (((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) = ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1) *
            (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1)) by
        field_simp [hgn, hk1], ← ih]
    push_cast; field_simp [hfac, hk1]; ring
/-- Exact Gamma-function evaluation of $\int_{\mathbb{R}} (z^2 + 1)^{-(k+1)}\,dz$. -/
theorem integral_one_div_one_add_sq_pow (k : ℕ) :
    ∫ z : ℝ, ((z ^ 2 + 1) ^ (k + 1))⁻¹ =
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1) := by
  have h := congr_arg Complex.re (integral_inv_sub_pow_mul_inv_sub_conj_pow k
    (a := Complex.I) (b := Complex.I) (by simp) (by simp))
  have hpt : (fun x : ℝ ↦ (((x : ℂ) - Complex.I) ^ (k + 1))⁻¹ *
      (((x : ℂ) - conj Complex.I) ^ (k + 1))⁻¹) =
      fun x : ℝ ↦ ((((x ^ 2 + 1) ^ (k + 1))⁻¹ : ℝ) : ℂ) := funext fun x ↦ by
    rw [Complex.conj_I, sub_neg_eq_add, ← mul_inv, ← mul_pow]
    push_cast; congr 2; ring_nf; rw [Complex.I_sq]; ring
  rw [hpt, re_integral_ofReal, Complex.conj_I, sub_neg_eq_add,
    show Complex.I + Complex.I = 2 * Complex.I by ring, mul_pow, pow_succ Complex.I,
    pow_mul Complex.I, Complex.I_sq] at h
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [h, ← central_binom_gamma k,
    show (-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
        ((k.factorial : ℂ) ^ 2 * (2 ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I))) =
        ((Real.pi * ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k)) : ℝ) : ℂ) by
      rw [pow_succ (2 : ℂ)]; push_cast; field_simp [hfac, hm1, Complex.I_ne_zero],
    Complex.ofReal_re]
/-- Exact $L^2$ norm squared of a higher-order pole term $((x - a)^{k+1})^{-1} s$. -/
theorem l2_norm_sq_inv_sub_pow (k : ℕ) (a : ℂ) (ha : 0 < a.im) (s : Fin 3 → ℂ) :
    ∫ x : ℝ, spinNormSq ((((x : ℂ) - a) ^ (k + 1))⁻¹ • s) =
      (spinNormSq s / a.im ^ (2 * k + 1)) *
        (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma ((k : ℝ) + 1)) := by
  have h := congr_arg Complex.re (integral_inv_sub_pow_mul_inv_sub_conj_pow k ha ha)
  have hpt : (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹ * (((x : ℂ) - conj a) ^ (k + 1))⁻¹) =
      fun x : ℝ ↦ (((‖(((x : ℂ) - a) ^ (k + 1))⁻¹‖ ^ 2 : ℝ) : ℂ)) := funext fun x ↦ by
    rw [norm_inv, norm_pow, inv_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul,
      ← Complex.normSq_eq_norm_sq, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.normSq_eq_conj_mul_self, map_sub, Complex.conj_ofReal, mul_pow, mul_inv, mul_comm]
  rw [hpt, re_integral_ofReal,
    show a - conj a = (2 * a.im : ℝ) * Complex.I by apply Complex.ext <;> simp; ring,
    mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq] at h
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have haim : (a.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [show (fun x : ℝ ↦ spinNormSq ((((x : ℂ) - a) ^ (k + 1))⁻¹ • s)) =
      fun x : ℝ ↦ ‖(((x : ℂ) - a) ^ (k + 1))⁻¹‖ ^ 2 * spinNormSq s from
        funext fun x ↦ spinNormSq_smul _ _,
    integral_mul_const, h, ← central_binom_gamma k,
    show (-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
        ((k.factorial : ℂ) ^ 2 *
          (((2 * a.im : ℝ) : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I))) =
        (((Real.pi * ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2 * 2 ^ (2 * k))) /
          a.im ^ (2 * k + 1) : ℝ) : ℂ) by
      push_cast; rw [mul_pow, pow_succ' (2 : ℂ) (2 * k)]
      field_simp [hfac, hm1, Complex.I_ne_zero, haim], Complex.ofReal_re]; ring
/-- Quantitative off-diagonal decay bound for higher-order pole inner products. -/
theorem norm_integral_dotProduct_inv_sub_pow_le (k : ℕ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (hre : a.re ≠ b.re) (s₁ s₂ : Fin 3 → ℂ) :
    ‖∫ x : ℝ, dotProduct ((((x : ℂ) - a) ^ (k + 1))⁻¹ • s₁)
        (vecConj ((((x : ℂ) - b) ^ (k + 1))⁻¹ • s₂))‖ ≤
      (2 * Real.pi * ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2) *
        spinNorm s₁ * spinNorm s₂ / |a.re - b.re| ^ (2 * k + 1) := by
  have heq : (fun x : ℝ ↦ dotProduct ((((x : ℂ) - a) ^ (k + 1))⁻¹ • s₁)
        (vecConj ((((x : ℂ) - b) ^ (k + 1))⁻¹ • s₂))) =
      fun x : ℝ ↦ ((((x : ℂ) - a) ^ (k + 1))⁻¹ * (((x : ℂ) - conj b) ^ (k + 1))⁻¹) *
        dotProduct s₁ (vecConj s₂) := funext fun x ↦ by
    rw [vecConj_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      map_inv₀, map_pow, map_sub, Complex.conj_ofReal]; ring
  rw [heq, integral_mul_const, integral_inv_sub_pow_mul_inv_sub_conj_pow k ha hb, norm_mul,
    norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast,
    norm_pow]
  have hre_pos : 0 < |a.re - b.re| := abs_pos.mpr (sub_ne_zero.mpr hre)
  have hle : |a.re - b.re| ≤ ‖a - conj b‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (a - conj b)
  have hdot : ‖dotProduct s₁ (vecConj s₂)‖ ≤ spinNorm s₁ * spinNorm s₂ := by
    simpa [spinNorm_conj] using norm_dotProduct_le_spinNorm_mul s₁ (vecConj s₂)
  calc 2 * Real.pi * ((2 * k).factorial : ℝ) /
        ((k.factorial : ℝ) ^ 2 * ‖a - conj b‖ ^ (2 * k + 1)) * ‖dotProduct s₁ (vecConj s₂)‖
      ≤ 2 * Real.pi * ((2 * k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ 2 * |a.re - b.re| ^ (2 * k + 1)) * (spinNorm s₁ * spinNorm s₂) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hre_pos.le hle _) (sq_nonneg _)))
          hdot (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Papers.arxiv_2502_08604
