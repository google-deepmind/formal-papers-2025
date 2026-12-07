/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, Egor D. Shermatov,
   "Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz-Riley, and
   Chebyshev filters", arXiv:2508.07206 (v2), https://arxiv.org/abs/2508.07206, DOI:
   https://doi.org/10.1016/j.fraope.2026.100508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07206.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Pure Time-Shift Spectral Block Matrices (`arXiv:2508.07206v2`)

Closed-form cosine-basis matrix entries for the pure time-shift linear-system blocks $S(\tau)$,
$S^+(\tau)$, and $S^-(\tau)$ studied in Section 3 and the Appendix of Konstantin A. Rybakov and
Egor D. Shermatov, *Applying the Spectral Method for Modeling Linear Filters: Butterworth,
Linkwitz--Riley, and Chebyshev Filters* (`arXiv:2508.07206v2`), proved under standard Lean
axioms.

## Main results

* `shiftBlockNaturalEntry_eq_formula`, `shiftBlockNaturalEntry_zero`: closed-form entries for the
  natural-extension pure time-shift operator $S(\tau)$ and the identity $S(0) = E$.
* `shiftBlockZeroExtEntry_eq_posFormula`, `shiftBlockZeroExtEntry_eq_negFormula`: closed-form
  entries for the Appendix zero-extension time-advance operator $S^+(\tau)$ ($0 \le \tau \le T$)
  and time-delay operator $S^-(\tau)$ ($-T \le \tau \le 0$).

## Source correspondence

* `Article_arXiv_v2.tex`, Section 3 (`\label{secSpectral}`,
  lines 213 and 244) and Appendix (lines 884--899).
-/

public section

namespace Papers.arxiv_2508_07206

open MeasureTheory Set Filter Topology
open scoped Real

/-! ### Pure time-shift blocks $S$, $S^+$, and $S^-$ -/

private lemma hasDerivAt_mul_pi_div (c T t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * Real.pi * x / T) (c * Real.pi / T) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (c * Real.pi / T) * x) (c * Real.pi / T) t := by
    simpa using (hasDerivAt_id t).const_mul (c * Real.pi / T)
  convert h1 using 1
  ext x; ring

private lemma sqrt_div_mul_sqrt_div {T : ℝ} (hT : 0 < T) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a / T) * Real.sqrt (b / T) = Real.sqrt (a * b) / T := by
  rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, ← sq,
    Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]

private lemma nat_sq_sub_ne_zero {i j : ℕ} (hij : i ≠ j) :
    (i : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by
  intro h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h1 | h2
  · exact hij (Nat.cast_injective h1)
  · linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity, show (0 : ℝ) ≤ (j : ℝ) by positivity,
      show (i : ℝ) + (j : ℝ) > 0 by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have hj : 0 < j := Nat.pos_of_ne_zero (Ne.symm hij); positivity
        · positivity]

private lemma integral_cos_basis_zero_to (T : ℝ) (j : ℕ) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, cosineBasisFun T j t =
      if j = 0 then Real.sqrt (1 / T) * u
      else Real.sqrt (2 / T) * (T / ((j : ℝ) * Real.pi)) *
        Real.sin ((j : ℝ) * Real.pi * u / T) := by
  by_cases hj : j = 0
  · subst hj; simp [cosineBasisFun_zero, mul_comm]
  · simp only [hj, ↓reduceIte]
    have hfun : (fun t ↦ cosineBasisFun T j t) =
        fun t ↦ Real.sqrt (2 / T) * Real.cos ((j : ℝ) * Real.pi * t / T) := by
      ext t; exact cosineBasisFun_of_ne_zero hj t
    rw [hfun, intervalIntegral.integral_const_mul]
    by_cases hT : T = 0
    · subst hT; simp
    · have hjpi : (j : ℝ) * Real.pi ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hj) Real.pi_ne_zero
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun x ↦ (T / ((j : ℝ) * Real.pi)) *
            Real.sin ((j : ℝ) * Real.pi * x / T))
            (Real.cos ((j : ℝ) * Real.pi * t / T)) t := by
        intro t _
        convert ((Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div j T t)).const_mul
          (T / ((j : ℝ) * Real.pi)) using 1
        · rfl
        · field_simp [hT, hjpi]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _)]
      simp only [mul_zero, zero_div, Real.sin_zero, sub_zero]; ring

private lemma integral_cos_mul_cos_zero_to {T : ℝ} (hT : 0 < T) (i j : ℕ) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, cosineBasisFun T i t * cosineBasisFun T j t =
      propBlockIndicatorFormula T u i j := by
  rw [propBlockIndicatorFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, cosineBasisFun_zero, intervalIntegral.integral_const_mul,
      integral_cos_basis_zero_to]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      ring
    · simp only [hj, ↓reduceIte]
      have hsqrt : Real.sqrt (1 / T) * Real.sqrt (2 / T) = Real.sqrt 2 / T := by
        rw [sqrt_div_mul_sqrt_div hT 1 2 zero_le_one (by norm_num), one_mul]
      calc
        _ = (Real.sqrt (1 / T) * Real.sqrt (2 / T)) * (T / ((j : ℝ) * Real.pi)) *
              Real.sin ((j : ℝ) * Real.pi * u / T) := by ring
        _ = _ := by rw [hsqrt]; field_simp [hT.ne', hj, hpi]
  · simp only [hi, ↓reduceIte]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, cosineBasisFun_zero]
      have hmul : (fun t ↦ cosineBasisFun T i t * Real.sqrt (1 / T)) =
          fun t ↦ Real.sqrt (1 / T) * cosineBasisFun T i t := by ext t; ring
      rw [hmul, intervalIntegral.integral_const_mul, integral_cos_basis_zero_to]
      simp only [hi, ↓reduceIte]
      have hsqrt : Real.sqrt (1 / T) * Real.sqrt (2 / T) = Real.sqrt 2 / T := by
        rw [sqrt_div_mul_sqrt_div hT 1 2 zero_le_one (by norm_num), one_mul]
      calc
        _ = (Real.sqrt (1 / T) * Real.sqrt (2 / T)) * (T / ((i : ℝ) * Real.pi)) *
              Real.sin ((i : ℝ) * Real.pi * u / T) := by ring
        _ = _ := by rw [hsqrt]; field_simp [hT.ne', hi, hpi]
    · simp only [hj, ↓reduceIte]
      have hfun : (fun t ↦ cosineBasisFun T i t * cosineBasisFun T j t) =
          fun t ↦ (2 / T) * (Real.cos ((i : ℝ) * Real.pi * t / T) *
            Real.cos ((j : ℝ) * Real.pi * t / T)) := by
        ext t
        rw [cosineBasisFun_of_ne_zero hi, cosineBasisFun_of_ne_zero hj]
        have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
          Real.mul_self_sqrt (by positivity)
        calc
          _ = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
                (Real.cos ((i : ℝ) * Real.pi * t / T) * Real.cos ((j : ℝ) * Real.pi * t / T)) := by
              ring
          _ = _ := by rw [hsqrt]
      rw [hfun, intervalIntegral.integral_const_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
            HasDerivAt (fun x ↦ x / 2 + T / (4 * (i : ℝ) * Real.pi) *
              Real.sin (2 * (i : ℝ) * Real.pi * x / T))
              (Real.cos ((i : ℝ) * Real.pi * t / T) *
                Real.cos ((i : ℝ) * Real.pi * t / T)) t := by
          intro t _
          have hsin := ((Real.hasDerivAt_sin _).comp t
            (hasDerivAt_mul_pi_div (2 * (i : ℝ)) T t)).const_mul (T / (4 * (i : ℝ) * Real.pi))
          convert ((hasDerivAt_id t).div_const (2 : ℝ)).add hsin using 1
          · rfl
          · have hcos2 : Real.cos (2 * (i : ℝ) * Real.pi * t / T) =
                2 * Real.cos ((i : ℝ) * Real.pi * t / T) ^ 2 - 1 := by
              rw [show 2 * (i : ℝ) * Real.pi * t / T = 2 * ((i : ℝ) * Real.pi * t / T) by ring]
              exact Real.cos_two_mul _
            rw [hcos2]; field_simp [hT.ne', hi_ne, hpi]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((Real.continuous_cos.comp (by fun_prop)).mul
            (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _)]
        simp only [zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
        field_simp [hT.ne', hi_ne, hpi]; ring
      · simp only [hij, ↓reduceIte]
        have hij_sq := nat_sq_sub_ne_zero hij
        let F : ℝ → ℝ := fun x ↦
          T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
            ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * x / T) *
              Real.cos ((j : ℝ) * Real.pi * x / T) -
             (j : ℝ) * Real.cos ((i : ℝ) * Real.pi * x / T) *
              Real.sin ((j : ℝ) * Real.pi * x / T))
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
            HasDerivAt F (Real.cos ((i : ℝ) * Real.pi * t / T) *
              Real.cos ((j : ℝ) * Real.pi * t / T)) t := by
          intro t _
          have hsi := (Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div i T t)
          have hci := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div i T t)
          have hsj := (Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div j T t)
          have hcj := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div j T t)
          have htot := (((hsi.const_mul (i : ℝ)).mul hcj).sub
            ((hci.const_mul (j : ℝ)).mul hsj)).const_mul
              (T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi))
          convert htot using 1
          · rfl
          · dsimp; field_simp [hT.ne', hij_sq, hpi]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((Real.continuous_cos.comp (by fun_prop)).mul
            (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _)]
        simp only [F, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, mul_one, sub_self,
          sub_zero]
        field_simp [hT.ne', hij_sq, hpi]

private lemma integral_cos_mul_sin_zero_to {T : ℝ} (hT : 0 < T) (i : ℕ) {j : ℕ} (hj : j ≠ 0)
    (u : ℝ) :
    ∫ t in (0 : ℝ)..u, cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T) =
      if i = 0 then
        Real.sqrt (1 / T) * (T / ((j : ℝ) * Real.pi)) *
          (1 - Real.cos ((j : ℝ) * Real.pi * u / T))
      else if i = j then
        Real.sqrt (2 / T) * (T / (2 * (j : ℝ) * Real.pi)) *
          (1 - Real.cos ((j : ℝ) * Real.pi * u / T) ^ 2)
      else
        Real.sqrt (2 / T) * (T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi)) *
          ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * u / T) *
            Real.sin ((j : ℝ) * Real.pi * u / T) +
           (j : ℝ) * (Real.cos ((i : ℝ) * Real.pi * u / T) *
            Real.cos ((j : ℝ) * Real.pi * u / T) - 1)) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, cosineBasisFun_zero, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun x ↦ -(T / ((j : ℝ) * Real.pi)) *
          Real.cos ((j : ℝ) * Real.pi * x / T))
          (Real.sin ((j : ℝ) * Real.pi * t / T)) t := by
      intro t _
      convert ((Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div j T t)).const_mul
        (-(T / ((j : ℝ) * Real.pi))) using 1
      · rfl
      · field_simp [hT.ne', hj_ne, hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _)]
    simp only [mul_zero, zero_div, Real.cos_zero, mul_one]; ring
  · simp only [hi, ↓reduceIte]
    have hfun : (fun t ↦ cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T)) =
        fun t ↦ Real.sqrt (2 / T) * (Real.cos ((i : ℝ) * Real.pi * t / T) *
          Real.sin ((j : ℝ) * Real.pi * t / T)) := by
      ext t; rw [cosineBasisFun_of_ne_zero hi]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun x ↦ -(T / (2 * (i : ℝ) * Real.pi)) *
            Real.cos ((i : ℝ) * Real.pi * x / T) ^ 2)
            (Real.cos ((i : ℝ) * Real.pi * t / T) *
              Real.sin ((i : ℝ) * Real.pi * t / T)) t := by
        intro t _
        have hcos := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div i T t)
        convert (hcos.pow 2).const_mul (-(T / (2 * (i : ℝ) * Real.pi))) using 1
        · rfl
        · norm_num; field_simp [hT.ne', hj_ne, hpi]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_cos.comp (by fun_prop)).mul
          (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable _ _)]
      simp only [mul_zero, zero_div, Real.cos_zero, one_pow, mul_one]; ring
    · simp only [hij, ↓reduceIte]
      have hij_sq := nat_sq_sub_ne_zero hij
      let G : ℝ → ℝ := fun x ↦
        T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
          ((i : ℝ) * Real.sin ((i : ℝ) * Real.pi * x / T) *
            Real.sin ((j : ℝ) * Real.pi * x / T) +
           (j : ℝ) * Real.cos ((i : ℝ) * Real.pi * x / T) *
            Real.cos ((j : ℝ) * Real.pi * x / T))
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
          HasDerivAt G (Real.cos ((i : ℝ) * Real.pi * t / T) *
            Real.sin ((j : ℝ) * Real.pi * t / T)) t := by
        intro t _
        have hsi := (Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div i T t)
        have hci := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div i T t)
        have hsj := (Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div j T t)
        have hcj := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div j T t)
        have htot := (((hsi.const_mul (i : ℝ)).mul hsj).add
          ((hci.const_mul (j : ℝ)).mul hcj)).const_mul
            (T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi))
        convert htot using 1
        · rfl
        · dsimp; field_simp [hT.ne', hij_sq, hpi]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((Real.continuous_cos.comp (by fun_prop)).mul
          (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable _ _)]
      simp only [G, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, mul_one]; ring

private lemma cosineBasisFun_shift_expand (T τ : ℝ) {j : ℕ} (hj : j ≠ 0) (t : ℝ) :
    cosineBasisFun T j (t + τ) =
      Real.cos ((j : ℝ) * Real.pi * τ / T) * cosineBasisFun T j t -
        Real.sqrt (2 / T) * Real.sin ((j : ℝ) * Real.pi * τ / T) *
          Real.sin ((j : ℝ) * Real.pi * t / T) := by
  rw [cosineBasisFun_of_ne_zero hj, cosineBasisFun_of_ne_zero hj]
  rw [show (j : ℝ) * Real.pi * (t + τ) / T =
      (j : ℝ) * Real.pi * t / T + (j : ℝ) * Real.pi * τ / T by ring, Real.cos_add]
  ring

private lemma integral_cos_mul_shift_zero_to {T : ℝ} (hT : 0 < T) (τ u : ℝ) (i j : ℕ) :
    ∫ t in (0 : ℝ)..u, cosineBasisFun T i t * cosineBasisFun T j (t + τ) =
      if j = 0 then propBlockIndicatorFormula T u i 0
      else Real.cos ((j : ℝ) * Real.pi * τ / T) * propBlockIndicatorFormula T u i j -
        Real.sqrt (2 / T) * Real.sin ((j : ℝ) * Real.pi * τ / T) *
          ∫ t in (0 : ℝ)..u, cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T) := by
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, cosineBasisFun_zero, ← integral_cos_mul_cos_zero_to hT i 0 u]
  · simp only [hj, ↓reduceIte]
    have hfun : (fun t ↦ cosineBasisFun T i t * cosineBasisFun T j (t + τ)) =
        fun t ↦ Real.cos ((j : ℝ) * Real.pi * τ / T) *
            (cosineBasisFun T i t * cosineBasisFun T j t) -
          (Real.sqrt (2 / T) * Real.sin ((j : ℝ) * Real.pi * τ / T)) *
            (cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T)) := by
      ext t; rw [cosineBasisFun_shift_expand T τ hj t]; ring
    have hi1 : IntervalIntegrable (fun t ↦ Real.cos ((j : ℝ) * Real.pi * τ / T) *
        (cosineBasisFun T i t * cosineBasisFun T j t)) volume 0 u :=
      (continuous_const.mul ((continuous_cosineBasisFun T i).mul
        (continuous_cosineBasisFun T j))).intervalIntegrable 0 u
    have hi2 : IntervalIntegrable (fun t ↦
        (Real.sqrt (2 / T) * Real.sin ((j : ℝ) * Real.pi * τ / T)) *
          (cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T))) volume 0 u :=
      (continuous_const.mul ((continuous_cosineBasisFun T i).mul
        (Real.continuous_sin.comp (by fun_prop)))).intervalIntegrable 0 u
    rw [hfun, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_zero_to hT i j u]

/-- Closed-form entries of the natural-extension pure time-shift block $S(\tau)$ (line 244). -/
theorem shiftBlockNaturalEntry_eq_formula {T : ℝ} (hT : 0 < T) (τ : ℝ) (i j : ℕ) :
    shiftBlockNaturalEntry T τ i j = shiftBlockNaturalFormula T τ i j := by
  rw [shiftBlockNaturalEntry_apply, integral_cos_mul_shift_zero_to hT τ T i j,
    shiftBlockNaturalFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, propBlockIndicatorFormula_def]
    by_cases hi : i = 0
    · subst hi; simp [div_self hT.ne']
    · have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
      simp [hi, harg, Real.sin_nat_mul_pi]
  · simp only [hj, ↓reduceIte, integral_cos_mul_sin_zero_to hT i hj T]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hargj : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, propBlockIndicatorFormula_def, hj, hargj, Real.sin_nat_mul_pi,
        Real.cos_nat_mul_pi, mul_zero, zero_sub]
      have hsqrt := sqrt_div_mul_sqrt_div hT 2 1 (by norm_num) zero_le_one
      rw [mul_one] at hsqrt
      calc
        _ = -(Real.sqrt (2 / T) * Real.sqrt (1 / T)) * (T / ((j : ℝ) * Real.pi)) *
              (1 - (-1 : ℝ) ^ j) * Real.sin ((j : ℝ) * Real.pi * τ / T) := by ring
        _ = _ := by rw [hsqrt]; field_simp [hT.ne', hj_ne, hpi]; ring
    · simp only [hi, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, propBlockIndicatorFormula_def, hi, hargj, Real.cos_nat_mul_pi]
        have harg2 : 2 * (i : ℝ) * Real.pi * T / T = ((2 * i : ℕ) : ℝ) * Real.pi := by
          push_cast; field_simp [hT.ne']
        rw [harg2, Real.sin_nat_mul_pi, ← pow_mul, mul_comm i 2,
          Even.neg_one_pow ⟨i, two_mul i⟩]
        simp [div_self hT.ne']
      · simp only [hij, ↓reduceIte, propBlockIndicatorFormula_def, hi, hj]
        have hij_sq := nat_sq_sub_ne_zero hij
        have hargi : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [hargi, hargj, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
        have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
          Real.mul_self_sqrt (by positivity)
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (i + j) := (pow_add (-1 : ℝ) i j).symm
        calc
          _ = -(Real.sqrt (2 / T) * Real.sqrt (2 / T)) * (j : ℝ) * T *
                ((-1 : ℝ) ^ (i + j) - 1) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
                  Real.sin ((j : ℝ) * Real.pi * τ / T) := by rw [hpow]; ring
          _ = _ := by rw [hsqrt]; field_simp [hT.ne', hij_sq, hpi]; ring

/-- Identity property $S(0) = E$ (Section 3 remark, line 213). -/
theorem shiftBlockNaturalEntry_zero {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    shiftBlockNaturalEntry T 0 i j = if i = j then 1 else 0 := by
  rw [shiftBlockNaturalEntry_eq_formula hT 0 i j, shiftBlockNaturalFormula_def]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · by_cases hj : j = 0
    · subst hj; simp [hi]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hj, hij]

/-- Appendix zero-extension time-advance block $S^+_{ij}(\tau)$ for $0 \le \tau \le T$
(line 890). -/
theorem shiftBlockZeroExtEntry_eq_posFormula {T τ : ℝ} (hT : 0 < T) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (i j : ℕ) :
    shiftBlockZeroExtEntry T τ i j = shiftBlockZeroPosFormula T τ i j := by
  rw [shiftBlockZeroExtEntry_def]
  let f : ℝ → ℝ := fun t ↦ cosineBasisFun T i t * cosineBasisZeroExt T j (t + τ)
  let g : ℝ → ℝ := fun t ↦ cosineBasisFun T i t * cosineBasisFun T j (t + τ)
  have hg_cont : Continuous g :=
    (continuous_cosineBasisFun T i).mul
      ((continuous_cosineBasisFun T j).comp (continuous_id.add continuous_const))
  have hleft : ∫ t in (0 : ℝ)..(T - τ), f t = ∫ t in (0 : ℝ)..(T - τ), g t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr hτT)] at ht
    have hm : 0 ≤ t + τ ∧ t + τ ≤ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [f, g, cosineBasisZeroExt_def, hm]
  have hright : ∫ t in (T - τ)..T, f t = 0 := by
    rw [intervalIntegral.integral_of_le (sub_le_self T hτ0)]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnm : ¬ (0 ≤ t + τ ∧ t + τ ≤ T) := fun hm ↦ by linarith [ht.1, hm.2]
    simp [f, cosineBasisZeroExt_def, hnm]
  have hf_int1 : IntervalIntegrable f volume 0 (T - τ) :=
    (intervalIntegrable_congr fun t ht ↦ by
      rw [uIoc_of_le (sub_nonneg.mpr hτT)] at ht
      have hm : 0 ≤ t + τ ∧ t + τ ≤ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [f, g, cosineBasisZeroExt_def, hm]).mpr
      (hg_cont.intervalIntegrable 0 (T - τ))
  have hf_int2 : IntervalIntegrable f volume (T - τ) T :=
    (intervalIntegrable_congr fun t ht ↦ by
      rw [uIoc_of_le (sub_le_self T hτ0)] at ht
      have hnm : ¬ (0 ≤ t + τ ∧ t + τ ≤ T) := fun hm ↦ by linarith [ht.1, hm.2]
      simp [f, cosineBasisZeroExt_def, hnm]).mpr
      (intervalIntegrable_const (c := (0 : ℝ)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2, hleft, hright, add_zero,
    integral_cos_mul_shift_zero_to hT τ (T - τ) i j, shiftBlockZeroPosFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin_shift : ∀ k : ℕ,
      Real.sin ((k : ℝ) * Real.pi * (T - τ) / T) =
        -(-1 : ℝ) ^ k * Real.sin ((k : ℝ) * Real.pi * τ / T) := by
    intro k
    rw [show (k : ℝ) * Real.pi * (T - τ) / T =
        (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * τ / T by field_simp [hT.ne'],
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hcos_shift : ∀ k : ℕ,
      Real.cos ((k : ℝ) * Real.pi * (T - τ) / T) =
        (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * Real.pi * τ / T) := by
    intro k
    rw [show (k : ℝ) * Real.pi * (T - τ) / T =
        (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * τ / T by field_simp [hT.ne'],
      Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte, propBlockIndicatorFormula_def]
  · simp only [hj, ↓reduceIte, integral_cos_mul_sin_zero_to hT i hj (T - τ)]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, propBlockIndicatorFormula_def, hj, hsin_shift j, hcos_shift j]
      have hsqrtT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [hT.ne', hj_ne, hpi, hsqrtT]
      rw [show Real.sqrt T ^ 2 = T from Real.sq_sqrt hT.le]
      ring
    · simp only [hi, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, propBlockIndicatorFormula_def, hi, hcos_shift i]
        have hsin2 : Real.sin (2 * (i : ℝ) * Real.pi * (T - τ) / T) =
            -Real.sin (2 * (i : ℝ) * Real.pi * τ / T) := by
          rw [show 2 * (i : ℝ) * Real.pi * (T - τ) / T =
              ((2 * i : ℕ) : ℝ) * Real.pi - 2 * (i : ℝ) * Real.pi * τ / T by
                push_cast; field_simp [hT.ne'],
            Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
            Even.neg_one_pow ⟨i, two_mul i⟩]; ring
        have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
          Real.mul_self_sqrt (by positivity)
        have hsq1 : ((-1 : ℝ) ^ i * Real.cos ((i : ℝ) * Real.pi * τ / T)) ^ 2 =
            Real.cos ((i : ℝ) * Real.pi * τ / T) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm i 2, Even.neg_one_pow ⟨i, two_mul i⟩, one_mul]
        have hdouble : Real.sin (2 * (i : ℝ) * Real.pi * τ / T) =
            2 * Real.sin ((i : ℝ) * Real.pi * τ / T) * Real.cos ((i : ℝ) * Real.pi * τ / T) := by
          rw [show 2 * (i : ℝ) * Real.pi * τ / T = 2 * ((i : ℝ) * Real.pi * τ / T) by ring]
          exact Real.sin_two_mul _
        have hpyth : 1 - Real.cos ((i : ℝ) * Real.pi * τ / T) ^ 2 =
            Real.sin ((i : ℝ) * Real.pi * τ / T) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq ((i : ℝ) * Real.pi * τ / T)]
        rw [hsin2, hsq1, hdouble, hpyth]
        have hsc := Real.sin_sq_add_cos_sq ((i : ℝ) * Real.pi * τ / T)
        calc
          _ = Real.cos ((i : ℝ) * Real.pi * τ / T) *
                ((T - τ) / T + 1 / (2 * (i : ℝ) * Real.pi) *
                  -(2 * Real.sin ((i : ℝ) * Real.pi * τ / T) *
                    Real.cos ((i : ℝ) * Real.pi * τ / T))) -
              (Real.sqrt (2 / T) * Real.sqrt (2 / T)) * (T / (2 * (i : ℝ) * Real.pi)) *
                Real.sin ((i : ℝ) * Real.pi * τ / T) ^ 3 := by ring
          _ = _ := by
            rw [hsqrt]; field_simp [hT.ne', hj_ne, hpi]
            linear_combination -T * Real.sin ((i : ℝ) * Real.pi * τ / T) * hsc
      · simp only [hij, ↓reduceIte, propBlockIndicatorFormula_def, hi, hj,
          hsin_shift i, hsin_shift j, hcos_shift i, hcos_shift j]
        have hij_sq := nat_sq_sub_ne_zero hij
        have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
          Real.mul_self_sqrt (by positivity)
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (i + j) := (pow_add (-1 : ℝ) i j).symm
        have hsc := Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi * τ / T)
        calc
          _ = Real.cos ((j : ℝ) * Real.pi * τ / T) *
                (2 / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) *
                  ((i : ℝ) * (-(-1 : ℝ) ^ i * Real.sin ((i : ℝ) * Real.pi * τ / T)) *
                    ((-1 : ℝ) ^ j * Real.cos ((j : ℝ) * Real.pi * τ / T)) -
                   (j : ℝ) * ((-1 : ℝ) ^ i * Real.cos ((i : ℝ) * Real.pi * τ / T)) *
                    (-(-1 : ℝ) ^ j * Real.sin ((j : ℝ) * Real.pi * τ / T)))) -
              (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
                (T / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi)) *
                Real.sin ((j : ℝ) * Real.pi * τ / T) *
                ((i : ℝ) * (-(-1 : ℝ) ^ i * Real.sin ((i : ℝ) * Real.pi * τ / T)) *
                  (-(-1 : ℝ) ^ j * Real.sin ((j : ℝ) * Real.pi * τ / T)) +
                 (j : ℝ) * ((-1 : ℝ) ^ i * Real.cos ((i : ℝ) * Real.pi * τ / T) *
                  ((-1 : ℝ) ^ j * Real.cos ((j : ℝ) * Real.pi * τ / T)) - 1)) := by ring
          _ = _ := by
            rw [hsqrt]; field_simp [hT.ne', hij_sq, hpi]
            calc
              _ = (j : ℝ) * Real.sin ((j : ℝ) * Real.pi * τ / T) -
                    (i : ℝ) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) *
                      Real.sin ((i : ℝ) * Real.pi * τ / T) *
                      (Real.sin ((j : ℝ) * Real.pi * τ / T) ^ 2 +
                        Real.cos ((j : ℝ) * Real.pi * τ / T) ^ 2) := by ring
              _ = _ := by rw [hpow, hsc, mul_one]; ring

/-- Appendix zero-extension time-delay block $S^-_{ij}(\tau)$ for $-T \le \tau \le 0$
(line 895). -/
theorem shiftBlockZeroExtEntry_eq_negFormula {T τ : ℝ} (hT : 0 < T) (hτT : -T ≤ τ) (hτ0 : τ ≤ 0)
    (i j : ℕ) :
    shiftBlockZeroExtEntry T τ i j = shiftBlockZeroNegFormula T τ i j := by
  have hshift : shiftBlockZeroExtEntry T τ i j = shiftBlockZeroExtEntry T (-τ) j i := by
    rw [shiftBlockZeroExtEntry_def, shiftBlockZeroExtEntry_def]
    have hsub := intervalIntegral.integral_comp_add_right
      (fun s ↦ cosineBasisFun T i (s - τ) * cosineBasisZeroExt T j s) τ (a := 0) (b := T)
    simp only [zero_add, add_sub_cancel_right] at hsub
    rw [hsub]
    have hae_zero1 : ∀ᵐ s ∂volume, s ∈ uIoc τ 0 →
        cosineBasisFun T i (s - τ) * cosineBasisZeroExt T j s = 0 := by
      rw [uIoc_of_le hτ0]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs0 hs
      have hs_neg : s < 0 := lt_of_le_of_ne hs.2 hs0
      have hnm : ¬ (0 ≤ s ∧ s ≤ T) := fun hm ↦ by linarith [hs_neg, hm.1]
      simp only [cosineBasisZeroExt_def, mem_Icc, hnm, ↓reduceIte, mul_zero]
    have hzero1 : ∫ s in τ..0, cosineBasisFun T i (s - τ) * cosineBasisZeroExt T j s = 0 := by
      rw [intervalIntegral.integral_congr_ae hae_zero1]
      exact intervalIntegral.integral_zero
    have hzero2 : ∫ s in (T + τ)..T,
        cosineBasisFun T j s * cosineBasisZeroExt T i (s + -τ) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hnm : ¬ (0 ≤ s + (-τ) ∧ s + (-τ) ≤ T) := fun hm ↦ by linarith [hs.1, hm.2]
      simp only [cosineBasisZeroExt_def, mem_Icc, hnm, ↓reduceIte, mul_zero, Pi.zero_apply]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ cosineBasisFun T i (s - τ) * cosineBasisZeroExt T j s)
      (a := τ) (b := 0) (c := T + τ)
      ((intervalIntegrable_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_zero1)).mpr
        (intervalIntegrable_const (c := (0 : ℝ))))
      ((intervalIntegrable_congr fun s hs ↦ by
          rw [uIoc_of_le (by linarith)] at hs
          have hm : 0 ≤ s ∧ s ≤ T := ⟨hs.1.le, by linarith [hs.2]⟩
          simp only [cosineBasisZeroExt_def, mem_Icc, hm, and_self, ↓reduceIte]; rfl).mpr
        (((continuous_cosineBasisFun T i).comp
          (continuous_id.sub (continuous_const (y := τ)))).mul
          (continuous_cosineBasisFun T j) |>.intervalIntegrable 0 (T + τ)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (f := fun s ↦ cosineBasisFun T j s * cosineBasisZeroExt T i (s + -τ))
      (a := 0) (b := T + τ) (c := T)
      ((intervalIntegrable_congr fun s hs ↦ by
          rw [uIoc_of_le (by linarith)] at hs
          have hm : 0 ≤ s + (-τ) ∧ s + (-τ) ≤ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simp only [cosineBasisZeroExt_def, mem_Icc, hm, and_self, ↓reduceIte]; rfl).mpr
        (((continuous_cosineBasisFun T j).mul ((continuous_cosineBasisFun T i).comp
          (continuous_id.add (continuous_const (y := -τ))))).intervalIntegrable 0 (T + τ)))
      ((intervalIntegrable_congr fun s hs ↦ by
          rw [uIoc_of_le (by linarith)] at hs
          have hnm : ¬ (0 ≤ s + (-τ) ∧ s + (-τ) ≤ T) := fun hm ↦ by linarith [hs.1, hm.2]
          simp only [cosineBasisZeroExt_def, mem_Icc, hnm, ↓reduceIte, mul_zero]).mpr
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))))
    rw [← hsplit1, hzero1, zero_add, ← hsplit2, hzero2, add_zero]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    have hm1 : 0 ≤ s ∧ s ≤ T := ⟨hs.1, by linarith [hs.2]⟩
    have hm2 : 0 ≤ s + (-τ) ∧ s + (-τ) ≤ T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [cosineBasisZeroExt_def, mem_Icc, hm1, hm2, and_self, ↓reduceIte, sub_eq_add_neg]
    ring
  rw [hshift, shiftBlockZeroExtEntry_eq_posFormula hT (by linarith) (by linarith) j i,
    shiftBlockZeroPosFormula_def, shiftBlockZeroNegFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
  · ring
  · congr 2; ring
  · have harg : (i : ℝ) * Real.pi * (-τ) / T = -((i : ℝ) * Real.pi * τ / T) := by ring
    rw [harg, Real.sin_neg]; ring
  · by_cases hij : i = j
    · subst hij
      have harg : (i : ℝ) * Real.pi * (-τ) / T = -((i : ℝ) * Real.pi * τ / T) := by ring
      simp only [↓reduceIte, harg, Real.cos_neg, Real.sin_neg]; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      have hargi : (i : ℝ) * Real.pi * (-τ) / T = -((i : ℝ) * Real.pi * τ / T) := by ring
      have hargj : (j : ℝ) * Real.pi * (-τ) / T = -((j : ℝ) * Real.pi * τ / T) := by ring
      rw [hargi, hargj, Real.sin_neg, Real.sin_neg]
      have hij_sq := nat_sq_sub_ne_zero hij
      have hden : ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) * Real.pi =
          -(((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi) := by ring
      rw [show (-1 : ℝ) ^ (j + i) = (-1 : ℝ) ^ (i + j) by rw [add_comm], hden, div_neg]
      field_simp [hij_sq, hpi]; ring

end Papers.arxiv_2508_07206
