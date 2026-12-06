module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real-Power Regularity, Signed Powers, and Coordinate Integrability Helpers

This module provides real-power differentiability, `C^k` regularity, and real-analyticity
infrastructure for `posPow p x`, `|x| ^ p`, and `signedOrAbsRpow p x`, together with shared
coordinate partial-derivative chain rules and complete-integrability bridges on `Fin n → ℝ`.

## Main declarations

- **Truncated positive powers (`posPow`)**: `posPow`, `posPow_def`, `posPow_of_pos`,
  `posPow_of_nonpos`, `posPow_nonneg`, `posPow_zero`, `continuous_posPow`, `hasDerivAt_posPow`,
  `contDiff_posPow_of_lt`.
- **Absolute real powers (`|x| ^ p`)**: `abs_rpow_eq_posPow_add`, `contDiff_abs_rpow_of_lt`,
  `hasDerivAt_abs_rpow_of_ne`, `analyticAt_abs_rpow_of_ne`.
- **Signed integer / absolute real powers (`signedOrAbsRpow`)**: `signedOrAbsRpow`,
  `signedOrAbsRpow_def`, `signedOrAbsRpow_eq_rpow_of_pos`, `signedOrAbsRpow_of_int`,
  `signedOrAbsRpow_of_nat`, `signedOrAbsRpow_of_not_int`, `signedOrAbsRpow_ne_zero`,
  `contDiff_signedOrAbsRpow_of_le`, `hasDerivAt_signedOrAbsRpow_of_ne`,
  `analyticAt_signedOrAbsRpow_of_ne`.
- **Coordinate calculus & integrability bridges**: `partialDeriv_exp_comp`, `grad_exp_comp`,
  `partialDeriv_signedOrAbsRpow_comp`, `partialDeriv_rpow_comp`,
  `isPolynomiallyFirstIntegralOn_of_grad_ne_zero`,
  `isCompletelyIntegrableOn_fin_two_of_grad_ne_zero`, `isCompletelyIntegrableOn_fin_three_of_li`.

## Source correspondence

- Shared real-power, coordinate-calculus, and integrability infrastructure supporting `C^k` and
  `C^ω` integrability proofs for examples in `arXiv:2501.17946v1` (in particular Examples 3, 6,
  7, and 13).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Topology

/-! ### Truncated positive real powers (`posPow`) -/

section PosPow

/-- Truncated positive real power: `x ^ p` for `0 < x`, and `0` for `x ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def posPow (p x : ℝ) : ℝ := if 0 < x then x ^ p else 0

/-- Definitional unfolding of `posPow`. -/
theorem posPow_def (p x : ℝ) : posPow p x = if 0 < x then x ^ p else 0 := rfl

/-- Evaluation of `posPow` on strictly positive inputs. -/
theorem posPow_of_pos {p x : ℝ} (hx : 0 < x) : posPow p x = x ^ p := ite_eq_left hx

/-- Evaluation of `posPow` on nonpositive inputs. -/
theorem posPow_of_nonpos {p x : ℝ} (hx : x ≤ 0) : posPow p x = 0 := ite_eq_right (not_lt.mpr hx)

/-- `posPow p x` is everywhere nonnegative. -/
theorem posPow_nonneg (p x : ℝ) : 0 ≤ posPow p x := by
  by_cases hx : 0 < x
  · rw [posPow_of_pos hx]
    exact Real.rpow_nonneg hx.le p
  · rw [posPow_of_nonpos (not_lt.mp hx)]

/-- At `x = 0`, `posPow p 0 = 0` for every exponent `p : ℝ` (in particular for `0 < p`). -/
@[simp, grind =]
theorem posPow_zero (p : ℝ) : posPow p 0 = 0 := posPow_of_nonpos le_rfl

/-- For every `0 < p`, `posPow p` is continuous on `ℝ`. -/
theorem continuous_posPow {p : ℝ} (hp : 0 < p) : Continuous (posPow p) := by
  have hfun : posPow p = fun x : ℝ ↦ (max x 0) ^ p := by
    ext x
    rcases lt_or_ge 0 x with hx | hx
    · rw [posPow_of_pos hx, max_eq_left hx.le]
    · rw [posPow_of_nonpos hx, max_eq_right hx, Real.zero_rpow hp.ne']
  rw [hfun]
  exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp.le

private lemma hasDerivAt_posPow_of_ne {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (posPow p) (p * posPow (p - 1) x) x := by
  rcases hx.lt_or_gt with hxlt | hxgt
  · have hev : posPow p =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (isOpen_Iio.eventually_mem hxlt).mono fun y hy ↦ posPow_of_nonpos hy.le
    rw [posPow_of_nonpos hxlt.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : posPow p =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p :=
      (isOpen_Ioi.eventually_mem hxgt).mono fun y hy ↦ posPow_of_pos hy
    rw [posPow_of_pos hxgt]
    exact (Real.hasDerivAt_rpow_const (Or.inl hxgt.ne')).congr_of_eventuallyEq hev

/-- For `1 < p`, `posPow p` is everywhere differentiable on `ℝ` with derivative
`p * posPow (p - 1) x`. -/
theorem hasDerivAt_posPow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (posPow p) (p * posPow (p - 1) x) x :=
  hasDerivAt_of_hasDerivAt_of_ne' (fun _ hy ↦ hasDerivAt_posPow_of_ne hy)
    (continuous_posPow (zero_lt_one.trans hp)).continuousAt
    (continuousAt_const.mul (continuous_posPow (sub_pos.mpr hp)).continuousAt) x

/-- For `n : ℕ` and `(n : ℝ) < p`, `posPow p` is `C^n` on `ℝ`. -/
theorem contDiff_posPow_of_lt {n : ℕ} {p : ℝ} (hp : (n : ℝ) < p) : ContDiff ℝ n (posPow p) := by
  induction n generalizing p with
  | zero => exact contDiff_zero.mpr (continuous_posPow (by simpa using hp))
  | succ n ih =>
    have hp1 : 1 < p := lt_of_le_of_lt (by simp) hp
    have hderiv : deriv (posPow p) = fun x ↦ p * posPow (p - 1) x :=
      funext fun x ↦ (hasDerivAt_posPow hp1 x).deriv
    have hpn : (n : ℝ) < p - 1 := by
      rw [Nat.cast_add_one] at hp
      linarith
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv, hderiv]
    simp only [WithTop.natCast_ne_top, analyticOn_univ, IsEmpty.forall_iff, true_and]
    exact ⟨fun x ↦ (hasDerivAt_posPow hp1 x).differentiableAt, contDiff_const.mul (ih hpn)⟩

end PosPow

/-! ### Absolute real powers (`|x| ^ p`) -/

section AbsRpow

/-- Decomposition of `|x| ^ p` for `0 < p` as the sum of positive and negative truncated powers. -/
theorem abs_rpow_eq_posPow_add {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |x| ^ p = posPow p x + posPow p (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, posPow_of_nonpos hx.le, posPow_of_pos (neg_pos.mpr hx), zero_add]
  · rw [abs_zero, Real.zero_rpow hp.ne', posPow_zero, neg_zero, posPow_zero, add_zero]
  · rw [abs_of_pos hx, posPow_of_pos hx, posPow_of_nonpos (neg_nonpos.mpr hx.le), add_zero]

/-- For `n : ℕ` and `(n : ℝ) < p`, `fun x : ℝ ↦ |x| ^ p` is `C^n` on `ℝ`. -/
theorem contDiff_abs_rpow_of_lt {n : ℕ} {p : ℝ} (hp : (n : ℝ) < p) :
    ContDiff ℝ n (fun x : ℝ ↦ |x| ^ p) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hfun : (fun x : ℝ ↦ |x| ^ p) = fun x ↦ posPow p x + posPow p (-x) :=
    funext (abs_rpow_eq_posPow_add hp0)
  rw [hfun]
  exact (contDiff_posPow_of_lt hp).add ((contDiff_posPow_of_lt hp).comp contDiff_neg)

/-- At any `x ≠ 0`, `t ↦ |t| ^ p` has derivative `p * |x| ^ p / x`. -/
theorem hasDerivAt_abs_rpow_of_ne {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |x| ^ p / x) x := by
  rcases hx.lt_or_gt with hxlt | hxgt
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] fun t ↦ (-t) ^ p :=
      (isOpen_Iio.eventually_mem hxlt).mono fun t ht ↦ by dsimp only; rw [abs_of_neg ht]
    have hneg : 0 < -x := neg_pos.mpr hxlt
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-x) ^ (p - 1) * -1) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hneg.ne')).comp x (hasDerivAt_neg x)
    have hval : p * (-x) ^ (p - 1) * -1 = p * |x| ^ p / x := by
      rw [abs_of_neg hxlt, Real.rpow_sub_one hneg.ne']
      field_simp
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 x] fun t ↦ t ^ p :=
      (isOpen_Ioi.eventually_mem hxgt).mono fun t ht ↦ by dsimp only; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxgt.ne')
    have hval : p * x ^ (p - 1) = p * |x| ^ p / x := by
      rw [abs_of_pos hxgt, Real.rpow_sub_one hxgt.ne', mul_div_assoc]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev

/-- At any `x ≠ 0`, `t ↦ |t| ^ p` is real-analytic. -/
theorem analyticAt_abs_rpow_of_ne {p x : ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ (fun t : ℝ ↦ |t| ^ p) x := by
  rcases hx.lt_or_gt with hxlt | hxgt
  · have hev : (fun t : ℝ ↦ Real.exp (Real.log (-t) * p)) =ᶠ[𝓝 x] fun t ↦ |t| ^ p :=
      (isOpen_Iio.eventually_mem hxlt).mono fun t ht ↦ by
        dsimp only
        rw [abs_of_neg ht, Real.rpow_def_of_pos (neg_pos.mpr ht)]
    have han : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log (-t) * p)) x :=
      (((analyticAt_log (neg_pos.mpr hxlt)).comp analyticAt_id.neg).mul analyticAt_const).rexp'
    exact han.congr hev
  · have hev : (fun t : ℝ ↦ Real.exp (Real.log t * p)) =ᶠ[𝓝 x] fun t ↦ |t| ^ p :=
      (isOpen_Ioi.eventually_mem hxgt).mono fun t ht ↦ by
        dsimp only
        rw [abs_of_pos ht, Real.rpow_def_of_pos ht]
    have han : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log t * p)) x :=
      ((analyticAt_log hxgt).mul analyticAt_const).rexp'
    exact han.congr hev

end AbsRpow

/-! ### Signed integer / absolute real powers (`signedOrAbsRpow`) -/

section SignedOrAbsRpow

/-- Signed real power for integer exponents (`x ^ p`), and `|x| ^ p` for non-integer real
exponents `p`. -/
@[expose, nolint defsWithUnderscore] noncomputable def signedOrAbsRpow (p x : ℝ) : ℝ :=
  @ite ℝ (∃ m : ℤ, (m : ℝ) = p) (Classical.propDecidable _) (x ^ p) (|x| ^ p)

/-- Definitional unfolding of `signedOrAbsRpow`. -/
theorem signedOrAbsRpow_def (p x : ℝ) :
    signedOrAbsRpow p x =
      @ite ℝ (∃ m : ℤ, (m : ℝ) = p) (Classical.propDecidable _) (x ^ p) (|x| ^ p) :=
  rfl

/-- For `0 < x`, `signedOrAbsRpow p x` agrees with `x ^ p` for all exponents `p`. -/
theorem signedOrAbsRpow_eq_rpow_of_pos {p x : ℝ} (hx : 0 < x) :
    signedOrAbsRpow p x = x ^ p := by
  classical
  rw [signedOrAbsRpow_def]
  split_ifs
  · rfl
  · rw [abs_of_pos hx]

/-- For an integer exponent `(m : ℤ)`, `signedOrAbsRpow (m : ℝ) x = x ^ m`. -/
@[simp, norm_cast]
theorem signedOrAbsRpow_of_int (m : ℤ) (x : ℝ) : signedOrAbsRpow (m : ℝ) x = x ^ m := by
  rw [signedOrAbsRpow_def, ite_eq_left ⟨m, rfl⟩, Real.rpow_intCast]

/-- For a natural number exponent `(m : ℕ)`, `signedOrAbsRpow (m : ℝ) x = x ^ m`. -/
@[simp, norm_cast]
theorem signedOrAbsRpow_of_nat (m : ℕ) (x : ℝ) : signedOrAbsRpow (m : ℝ) x = x ^ m := by
  rw [← Int.cast_natCast m, signedOrAbsRpow_of_int, zpow_natCast]

/-- For non-integer exponents `p`, `signedOrAbsRpow p x = |x| ^ p`. -/
theorem signedOrAbsRpow_of_not_int {p : ℝ} (hp : ¬ ∃ m : ℤ, (m : ℝ) = p) (x : ℝ) :
    signedOrAbsRpow p x = |x| ^ p :=
  ite_eq_right hp

/-- Whenever `x ≠ 0`, `signedOrAbsRpow p x ≠ 0`. -/
theorem signedOrAbsRpow_ne_zero {p x : ℝ} (hx : x ≠ 0) : signedOrAbsRpow p x ≠ 0 := by
  by_cases h : ∃ m : ℤ, (m : ℝ) = p
  · obtain ⟨m, rfl⟩ := h
    rw [signedOrAbsRpow_of_int]
    exact zpow_ne_zero m hx
  · rw [signedOrAbsRpow_of_not_int h]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne'

/-- For `n : ℕ` and `(n : ℝ) ≤ p`, `signedOrAbsRpow p` is `C^n` on `ℝ`. -/
theorem contDiff_signedOrAbsRpow_of_le {n : ℕ} {p : ℝ} (hp : (n : ℝ) ≤ p) :
    ContDiff ℝ n (signedOrAbsRpow p) := by
  by_cases h : ∃ m : ℤ, (m : ℝ) = p
  · obtain ⟨m, rfl⟩ := h
    have hm_nonneg : (0 : ℤ) ≤ m := by
      exact_mod_cast le_trans (Nat.cast_nonneg n) hp
    have hfun : signedOrAbsRpow (m : ℝ) = fun x : ℝ ↦ x ^ m.toNat := by
      ext x
      rw [signedOrAbsRpow_of_int]
      conv_lhs => rw [← Int.toNat_of_nonneg hm_nonneg, zpow_natCast]
    rw [hfun]
    exact (contDiff_id.pow m.toNat).of_le le_top
  · have hlt : (n : ℝ) < p := lt_of_le_of_ne hp fun heq ↦ h ⟨(n : ℤ), by simp [heq]⟩
    have hfun : signedOrAbsRpow p = fun x : ℝ ↦ |x| ^ p :=
      funext (signedOrAbsRpow_of_not_int h)
    rw [hfun]
    exact contDiff_abs_rpow_of_lt hlt

/-- At any `x ≠ 0`, `signedOrAbsRpow p` has derivative `p * signedOrAbsRpow p x / x`. -/
theorem hasDerivAt_signedOrAbsRpow_of_ne {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (signedOrAbsRpow p) (p * signedOrAbsRpow p x / x) x := by
  by_cases h : ∃ m : ℤ, (m : ℝ) = p
  · have hfun : signedOrAbsRpow p = fun t : ℝ ↦ t ^ p := funext fun t ↦ ite_eq_left h
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx)
    have hval : p * x ^ (p - 1) = p * signedOrAbsRpow p x / x := by
      rw [hfun, Real.rpow_sub_one hx, mul_div_assoc]
    rw [← hfun, hval] at hd
    exact hd
  · have hfun : signedOrAbsRpow p = fun t : ℝ ↦ |t| ^ p :=
      funext (signedOrAbsRpow_of_not_int h)
    rw [hfun]
    exact hasDerivAt_abs_rpow_of_ne hx

/-- At any `x ≠ 0`, `signedOrAbsRpow p` is real-analytic. -/
theorem analyticAt_signedOrAbsRpow_of_ne {p x : ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ (signedOrAbsRpow p) x := by
  by_cases h : ∃ m : ℤ, (m : ℝ) = p
  · obtain ⟨m, rfl⟩ := h
    have hfun : signedOrAbsRpow (m : ℝ) = fun t : ℝ ↦ t ^ m :=
      funext (signedOrAbsRpow_of_int m)
    rw [hfun]
    exact analyticAt_id.zpow hx
  · have hfun : signedOrAbsRpow p = fun t : ℝ ↦ |t| ^ p :=
      funext (signedOrAbsRpow_of_not_int h)
    rw [hfun]
    exact analyticAt_abs_rpow_of_ne hx

end SignedOrAbsRpow

/-! ### Coordinate partial-derivative chain rules and integrability bridges -/

section CoordinateHelpers

/-- Coordinate partial derivative of `y ↦ Real.exp (f y)` when `f` is differentiable at `x`. -/
theorem partialDeriv_exp_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ Real.exp (f y)) x = Real.exp (f x) * partialDeriv i f x := by
  simpa only [Function.comp_def, Real.deriv_exp] using
    partialDeriv_comp_real i Real.differentiableAt_exp hf

/-- Coordinate gradient of `y ↦ Real.exp (f y)` when `f` is differentiable at `x`. -/
theorem grad_exp_comp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    grad (fun y ↦ Real.exp (f y)) x = Real.exp (f x) • grad f x := by
  ext i
  rw [grad_apply, Pi.smul_apply, smul_eq_mul, grad_apply, partialDeriv_exp_comp i hf]

/-- Coordinate partial derivative of `y ↦ signedOrAbsRpow p (f y)` at a point where `f` is
differentiable and `f x ≠ 0`. -/
theorem partialDeriv_signedOrAbsRpow_comp {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    partialDeriv i (fun y ↦ signedOrAbsRpow p (f y)) x =
      (p * signedOrAbsRpow p (f x) / f x) * partialDeriv i f x := by
  have hd := hasDerivAt_signedOrAbsRpow_of_ne (p := p) hfx
  simpa only [Function.comp_def, hd.deriv] using
    partialDeriv_comp_real i hd.differentiableAt hf

/-- Coordinate partial derivative of `y ↦ f y ^ p` at a point where `f` is differentiable and
`0 < f x`. -/
theorem partialDeriv_rpow_comp {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hfx : 0 < f x) :
    partialDeriv i (fun y ↦ f y ^ p) x = p * f x ^ (p - 1) * partialDeriv i f x := by
  have hd := Real.hasDerivAt_rpow_const (p := p) (Or.inl hfx.ne')
  simpa only [Function.comp_def, hd.deriv] using
    partialDeriv_comp_real i hd.differentiableAt hf

/-- Bridge from full-measure nonzero gradient and orthogonality to `IsPolynomiallyFirstIntegralOn`
on an open set `Ω ⊆ Fin n → ℝ`. -/
theorem isPolynomiallyFirstIntegralOn_of_grad_ne_zero {n : ℕ}
    {F : (Fin n → ℝ) → Fin n → ℝ} {P : MvPolynomial (Fin n) ℝ} {Ω W : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hgrad : ∀ x ∈ W, grad (fun y ↦ MvPolynomial.eval y P) x ≠ 0)
    (horth : ∀ x ∈ Ω, dotProduct (grad (fun y ↦ MvPolynomial.eval y P) x) (F x) = 0) :
    IsPolynomiallyFirstIntegralOn F P Ω := by
  have hind : IsFunctionallyIndependentOn
      (fun (_ : Fin 1) (y : Fin n → ℝ) ↦ MvPolynomial.eval y P) Ω :=
    isFunctionallyIndependentOn_pi_fin_one_iff.mpr ⟨W, hW, hgrad⟩
  exact isPolynomiallyFirstIntegralOn_iff_grad.mpr
    ⟨hind.isLocallyNonconstantOn hΩ 0, horth⟩

/-- Bridge for planar (`n = 2`) `C^k` complete integrability from a single `C^k` function `H`
whose gradient is nonzero on a full-measure open subset `W ⊆ Ω` and orthogonal to `F` on `Ω`. -/
theorem isCompletelyIntegrableOn_fin_two_of_grad_ne_zero {k : ℕ∞ω}
    {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {H : (Fin 2 → ℝ) → ℝ} {Ω W : Set (Fin 2 → ℝ)}
    (hk : 1 ≤ k) (hH : ContDiffOn ℝ k H Ω) (hΩ : IsOpen Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hgrad : ∀ x ∈ W, grad H x ≠ 0) (horth : ∀ x ∈ Ω, dotProduct (grad H x) (F x) = 0) :
    IsCompletelyIntegrableOn k F Ω := by
  have hind : IsFunctionallyIndependentOn (fun _ : Fin 1 ↦ H) Ω :=
    isFunctionallyIndependentOn_pi_fin_one_iff.mpr ⟨W, hW, hgrad⟩
  have hfi : IsFirstIntegralOn k F H Ω :=
    isFirstIntegralOn_pi_iff.mpr ⟨hk, hH, hind.isLocallyNonconstantOn hΩ 0, horth⟩
  exact isCompletelyIntegrableOn_fin_two_iff.mpr ⟨H, hfi, W, hW, hgrad⟩

/-- Bridge for spatial (`n = 3`) `C^k` complete integrability from two `C^k` functions
`H 0, H 1` whose gradients are linearly independent on a full-measure open subset `W ⊆ Ω` and
orthogonal to `F` on `Ω`. -/
theorem isCompletelyIntegrableOn_fin_three_of_li {k : ℕ∞ω}
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {H : Fin 2 → (Fin 3 → ℝ) → ℝ} {Ω W : Set (Fin 3 → ℝ)}
    (hk : 1 ≤ k) (hH0 : ContDiffOn ℝ k (H 0) Ω) (hH1 : ContDiffOn ℝ k (H 1) Ω)
    (hΩ : IsOpen Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hli : ∀ x ∈ W, LinearIndependent ℝ (fun j : Fin 2 ↦ grad (H j) x))
    (horth : ∀ j, ∀ x ∈ Ω, dotProduct (grad (H j) x) (F x) = 0) :
    IsCompletelyIntegrableOn k F Ω := by
  have hind : IsFunctionallyIndependentOn H Ω :=
    isFunctionallyIndependentOn_pi_iff.mpr ⟨W, hW, hli⟩
  have hcont : ∀ j : Fin 2, ContDiffOn ℝ k (H j) Ω := Fin.forall_fin_two.mpr ⟨hH0, hH1⟩
  have hfi : ∀ j : Fin 2, IsFirstIntegralOn k F (H j) Ω := fun j ↦
    isFirstIntegralOn_pi_iff.mpr ⟨hk, hcont j, hind.isLocallyNonconstantOn hΩ j, horth j⟩
  exact isCompletelyIntegrableOn_pi_iff.mpr ⟨H, hfi, hind⟩

end CoordinateHelpers

end Papers.arxiv_2501_17946
