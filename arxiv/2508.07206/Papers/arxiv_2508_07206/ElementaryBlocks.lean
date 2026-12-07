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

public import Papers.arxiv_2508_07206.SpectralOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Closed-Form Elementary Spectral Block Matrices (`arXiv:2508.07206v2`)

Closed-form cosine-basis matrix entries and algebraic identities for the elementary linear-system
blocks studied in Section 3 of Konstantin A. Rybakov and Egor D. Shermatov,
*Applying the Spectral Method for Modeling Linear Filters: Butterworth, Linkwitz--Riley, and
Chebyshev Filters* (`arXiv:2508.07206v2`), proved under standard Lean axioms.

## Main results

* `propBlockEntry_symm`, `propBlockEntry_const`, `propBlockEntry_indicator_Icc`,
  `propBlockEntry_indicator_Icc_sub`: symmetry, constant-gain identity $A = c E$, and closed-form
  entries for $\chi_{[0, \tau]}$ and $\chi_{[0, T - \tau]}$.
* `intBlockEntry_eq_formula`, `diffBlockEntry_eq_formula`,
  `hasSum_diffBlockFormula_mul_intBlockFormula`, `hasSum_intBlockFormula_mul_diffBlockFormula`:
  closed-form entries of $P^{-1}$ and $P$ and exact mutual invertibility
  $P P^{-1} = P^{-1} P = E$.

## Source correspondence

* `Article_arXiv_v2.tex`, Section 3 (`\label{secSpectral}`,
  lines 195--248).
-/

public section

namespace Papers.arxiv_2508_07206

open MeasureTheory Set Filter Topology
open scoped Real

/-! ### Section 3: Closed-form elementary spectral block matrices -/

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

/-! #### Proportional block $A$ -/

theorem propBlockEntry_symm (T : ℝ) (a : ℝ → ℝ) (i j : ℕ) :
    propBlockEntry T a i j = propBlockEntry T a j i := by
  simp only [propBlockEntry_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Constant gain $a(t) = c$ yields $A = c E$ (Section 3 remark). -/
theorem propBlockEntry_const {T : ℝ} (hT : 0 < T) (c : ℝ) (i j : ℕ) :
    propBlockEntry T (fun _ ↦ c) i j = if i = j then c else 0 := by
  rw [propBlockEntry_apply]
  have hfun : (fun t ↦ c * cosineBasisFun T i t * cosineBasisFun T j t) =
      fun t ↦ c * (cosineBasisFun T i t * cosineBasisFun T j t) := by ext t; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_cos_mul_cos_zero_to hT i j T,
    propBlockIndicatorFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp [div_self hT.ne']
    · have harg : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
      simp [hj, Ne.symm hj, harg, Real.sin_nat_mul_pi]
  · by_cases hj : j = 0
    · subst hj
      have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
      simp [hi, harg, Real.sin_nat_mul_pi]
    · by_cases hij : i = j
      · subst hij
        have harg2 : 2 * (i : ℝ) * Real.pi * T / T = ((2 * i : ℕ) : ℝ) * Real.pi := by
          push_cast; field_simp [hT.ne']
        rw [harg2, Real.sin_nat_mul_pi]
        simp [hi, div_self hT.ne']
      · have hargi : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        have hargj : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
        simp [hi, hj, hij, hargi, hargj, Real.sin_nat_mul_pi]

/-- Proportional block entries for $a(t) = \chi_{[0, \tau]}(t)$ ($0 \le \tau \le T$,
lines 239--240). -/
theorem propBlockEntry_indicator_Icc {T τ : ℝ} (hT : 0 < T) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (i j : ℕ) :
    propBlockEntry T (Set.indicator (Icc 0 τ) 1) i j =
      propBlockIndicatorFormula T τ i j := by
  rw [propBlockEntry_apply]
  let f : ℝ → ℝ := fun t ↦
    Set.indicator (Icc 0 τ) 1 t * cosineBasisFun T i t * cosineBasisFun T j t
  let g : ℝ → ℝ := fun t ↦ cosineBasisFun T i t * cosineBasisFun T j t
  have hg_cont : Continuous g :=
    (continuous_cosineBasisFun T i).mul (continuous_cosineBasisFun T j)
  have hleft : ∫ t in (0 : ℝ)..τ, f t = ∫ t in (0 : ℝ)..τ, g t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hτ0] at ht; simp [f, g, Set.indicator_of_mem ht]
  have hright : ∫ t in τ..T, f t = 0 := by
    rw [intervalIntegral.integral_of_le hτT]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [f, Set.indicator_of_notMem (fun hm : t ∈ Icc 0 τ ↦ not_lt.mpr hm.2 ht.1)]
  have hf_int1 : IntervalIntegrable f volume 0 τ :=
    (intervalIntegrable_congr fun t ht ↦ by
      rw [uIoc_of_le hτ0] at ht
      simp [f, g, Set.indicator_of_mem (Ioc_subset_Icc_self ht)]).mpr
      (hg_cont.intervalIntegrable 0 τ)
  have hf_int2 : IntervalIntegrable f volume τ T :=
    (intervalIntegrable_congr fun t ht ↦ by
      rw [uIoc_of_le hτT] at ht
      simp [f, Set.indicator_of_notMem (fun hm : t ∈ Icc 0 τ ↦ not_lt.mpr hm.2 ht.1)]).mpr
      (intervalIntegrable_const (c := (0 : ℝ)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2, hleft, hright, add_zero]
  exact integral_cos_mul_cos_zero_to hT i j τ

/-- Repaired proportional block entries for $a(t) = \chi_{[0, T - \tau]}(t)$ ($0 \le \tau \le T$,
line 217). -/
theorem propBlockEntry_indicator_Icc_sub {T τ : ℝ} (hT : 0 < T) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (i j : ℕ) :
    propBlockEntry T (Set.indicator (Icc 0 (T - τ)) 1) i j =
      propBlockIndicatorFormula T (T - τ) i j :=
  propBlockEntry_indicator_Icc hT (sub_nonneg.mpr hτT) (sub_le_self T hτ0) i j

/-! #### Integral block $P^{-1}$ and derivative block $P$ -/

private lemma integral_id_mul_cos_zero_to {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : i ≠ 0) (u : ℝ) :
    ∫ t in (0 : ℝ)..u, t * Real.cos ((i : ℝ) * Real.pi * t / T) =
      (T / ((i : ℝ) * Real.pi)) * u * Real.sin ((i : ℝ) * Real.pi * u / T) +
        (T / ((i : ℝ) * Real.pi)) ^ 2 * (Real.cos ((i : ℝ) * Real.pi * u / T) - 1) := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun x ↦
    (T / ((i : ℝ) * Real.pi)) * x * Real.sin ((i : ℝ) * Real.pi * x / T) +
      (T / ((i : ℝ) * Real.pi)) ^ 2 * Real.cos ((i : ℝ) * Real.pi * x / T)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt F (t * Real.cos ((i : ℝ) * Real.pi * t / T)) t := by
    intro t _
    have hsi := (Real.hasDerivAt_sin _).comp t (hasDerivAt_mul_pi_div i T t)
    have hci := (Real.hasDerivAt_cos _).comp t (hasDerivAt_mul_pi_div i T t)
    have ht1 := ((hasDerivAt_id t).const_mul (T / ((i : ℝ) * Real.pi))).mul hsi
    have ht2 := hci.const_mul ((T / ((i : ℝ) * Real.pi)) ^ 2)
    convert ht1.add ht2 using 1
    · ext x; simp [F]
    · dsimp; field_simp [hT.ne', hi_ne, hpi]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _)]
  simp only [F, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, mul_one, zero_add]; ring

/-- Closed-form entries of the integral block $P^{-1}$ (line 230). -/
theorem intBlockEntry_eq_formula {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    intBlockEntry T i j = intBlockFormula T i j := by
  rw [intBlockEntry_apply, intBlockFormula_def]
  simp_rw [integral_cos_basis_zero_to]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, cosineBasisFun_zero]
      have hfun : (fun t ↦ Real.sqrt (1 / T) * (Real.sqrt (1 / T) * t)) =
          fun t ↦ (1 / T) * t := by
        ext t
        have hsqrt : Real.sqrt (1 / T) * Real.sqrt (1 / T) = 1 / T :=
          Real.mul_self_sqrt (by positivity)
        calc
          _ = (Real.sqrt (1 / T) * Real.sqrt (1 / T)) * t := by ring
          _ = _ := by rw [hsqrt]
      rw [hfun, intervalIntegral.integral_const_mul, integral_id]
      simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      field_simp [hT.ne']
    · simp only [hj, ↓reduceIte]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
      have hfun : (fun t ↦ cosineBasisFun T 0 t *
          (Real.sqrt (2 / T) * (T / ((j : ℝ) * Real.pi)) *
            Real.sin ((j : ℝ) * Real.pi * t / T))) =
          fun t ↦ (Real.sqrt (2 / T) * (T / ((j : ℝ) * Real.pi))) *
            (cosineBasisFun T 0 t * Real.sin ((j : ℝ) * Real.pi * t / T)) := by ext t; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_cos_mul_sin_zero_to hT 0 hj T]
      simp only [↓reduceIte]
      have harg : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
      rw [harg, Real.cos_nat_mul_pi]
      have hsqrt := sqrt_div_mul_sqrt_div hT 2 1 (by norm_num) zero_le_one
      rw [mul_one] at hsqrt
      calc
        _ = (Real.sqrt (2 / T) * Real.sqrt (1 / T)) * T ^ 2 * (1 - (-1 : ℝ) ^ j) /
              ((j : ℝ) ^ 2 * Real.pi ^ 2) := by ring
        _ = _ := by rw [hsqrt]; field_simp [hT.ne', hj_ne, hpi]
  · simp only [hi, ↓reduceIte]
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      have hfun : (fun t ↦ cosineBasisFun T i t * (Real.sqrt (1 / T) * t)) =
          fun t ↦ (Real.sqrt (2 / T) * Real.sqrt (1 / T)) *
            (t * Real.cos ((i : ℝ) * Real.pi * t / T)) := by
        ext t; rw [cosineBasisFun_of_ne_zero hi]; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_id_mul_cos_zero_to hT hi T]
      have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
      rw [harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
        sqrt_div_mul_sqrt_div hT 2 1 (by norm_num) zero_le_one, mul_one]
      field_simp [hT.ne', hi_ne, hpi]; ring
    · simp only [hj, ↓reduceIte]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
      have hfun : (fun t ↦ cosineBasisFun T i t *
          (Real.sqrt (2 / T) * (T / ((j : ℝ) * Real.pi)) *
            Real.sin ((j : ℝ) * Real.pi * t / T))) =
          fun t ↦ (Real.sqrt (2 / T) * (T / ((j : ℝ) * Real.pi))) *
            (cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T)) := by ext t; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_cos_mul_sin_zero_to hT i hj T]
      simp only [hi, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        simp only [↓reduceIte, harg, Real.cos_nat_mul_pi]
        rw [← pow_mul, mul_comm i 2, Even.neg_one_pow ⟨i, two_mul i⟩]
        ring
      · simp only [hij, ↓reduceIte]
        have hij_sq := nat_sq_sub_ne_zero hij
        have hargi : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        have hargj : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [hargi, hargj, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
        have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
          Real.mul_self_sqrt (by positivity)
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (i + j) := (pow_add (-1 : ℝ) i j).symm
        calc
          _ = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) * T ^ 2 *
                ((-1 : ℝ) ^ (i + j) - 1) / (((i : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2) := by
              rw [hpow]; field_simp [hT.ne', hj_ne, hij_sq, hpi]; ring
          _ = _ := by rw [hsqrt]; field_simp [hT.ne', hij_sq, hpi]

/-- Closed-form entries of the derivative block $P$ (line 234). -/
theorem diffBlockEntry_eq_formula {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    diffBlockEntry T i j = diffBlockFormula T i j := by
  rw [diffBlockEntry_apply, diffBlockFormula_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hj : j = 0
  · subst hj
    simp only [cosineBasisDeriv_zero, mul_zero, intervalIntegral.integral_zero, add_zero]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, cosineBasisFun_zero,
        sqrt_div_mul_sqrt_div hT 1 1 zero_le_one zero_le_one, mul_one, Real.sqrt_one]
    · simp only [hi, ↓reduceIte, cosineBasisFun_of_ne_zero hi, cosineBasisFun_zero, mul_zero,
        zero_div, Real.cos_zero, mul_one,
        sqrt_div_mul_sqrt_div hT 2 1 (by norm_num) zero_le_one, mul_one]
  · simp only [hj, ↓reduceIte]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hfun : (fun t ↦ cosineBasisFun T i t * cosineBasisDeriv T j t) =
        fun t ↦ (-Real.sqrt (2 / T) * ((j : ℝ) * Real.pi / T)) *
          (cosineBasisFun T i t * Real.sin ((j : ℝ) * Real.pi * t / T)) := by
      ext t; rw [cosineBasisDeriv_of_ne_zero hj]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_cos_mul_sin_zero_to hT i hj T]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, cosineBasisFun_zero, cosineBasisFun_of_ne_zero hj, mul_zero,
        zero_div, Real.cos_zero, mul_one]
      have harg : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
      rw [harg, Real.cos_nat_mul_pi]
      have hsqrt1 := sqrt_div_mul_sqrt_div hT 1 2 zero_le_one (by norm_num)
      have hsqrt2 := sqrt_div_mul_sqrt_div hT 2 1 (by norm_num) zero_le_one
      rw [one_mul] at hsqrt1; rw [mul_one] at hsqrt2
      calc
        _ = (Real.sqrt (1 / T) * Real.sqrt (2 / T)) -
              (Real.sqrt (2 / T) * Real.sqrt (1 / T)) * (1 - (-1 : ℝ) ^ j) := by
            field_simp [hT.ne', hj_ne, hpi]; ring
        _ = _ := by rw [hsqrt1, hsqrt2]; ring
    · simp only [hi, ↓reduceIte, cosineBasisFun_of_ne_zero hi, cosineBasisFun_of_ne_zero hj,
        mul_zero, zero_div, Real.cos_zero, mul_one]
      have hsqrt : Real.sqrt (2 / T) * Real.sqrt (2 / T) = 2 / T :=
        Real.mul_self_sqrt (by positivity)
      by_cases hij : i = j
      · subst hij
        have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        simp only [↓reduceIte, harg, Real.cos_nat_mul_pi, hsqrt]
        rw [← pow_mul, mul_comm i 2, Even.neg_one_pow ⟨i, two_mul i⟩]
        ring
      · simp only [hij, ↓reduceIte]
        have hij_sq := nat_sq_sub_ne_zero hij
        have hargi : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
        have hargj : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [hargi, hargj, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi,
          Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
        have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (i + j) := (pow_add (-1 : ℝ) i j).symm
        calc
          _ = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
                ((i : ℝ) ^ 2 - (-1 : ℝ) ^ (i + j) * (j : ℝ) ^ 2) /
                  ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
              rw [hpow]; field_simp [hT.ne', hij_sq, hpi]; ring
          _ = _ := by rw [hsqrt]; field_simp [hT.ne', hij_sq]

/-! #### Mutual invertibility $P P^{-1} = P^{-1} P = E$ -/

private lemma hasSum_one_div_odd_sq :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have hall := hasSum_zeta_two
  have heven : HasSum (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ)) ^ 2) (Real.pi ^ 2 / 24) := by
    convert hall.mul_left (1 / 4 : ℝ) using 1 <;> [ext m; skip] <;> ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)] at hall heven ⊢
  have hsplit : ∀ N : ℕ,
      (∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2) =
        (∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ)) ^ 2) +
          ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast; ring
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hall2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hall.comp h2N
  have hdiff := hall2.sub heven
  simp_rw [hsplit, add_sub_cancel_left] at hdiff
  convert hdiff using 2; ring

private lemma telescope_odd_diff_base (j : ℕ) (hj : 1 ≤ j) :
    (∑ k ∈ (Finset.Ico 1 (2 * j + 1)).filter (fun k ↦ k % 2 ≠ j % 2),
      ((1 : ℝ) / ((k : ℝ) - (j : ℝ)) - 1 / ((k : ℝ) + (j : ℝ)))) =
      (if j % 2 = 1 then (1 : ℝ) / (j : ℝ) else 0) -
        ∑ m ∈ (Finset.Ico (j + 1) (3 * j + 1)).filter (fun m ↦ m % 2 = 1),
          (1 : ℝ) / (m : ℝ) := by
  rw [Finset.sum_sub_distrib]
  have hright :
      (∑ k ∈ (Finset.Ico 1 (2 * j + 1)).filter (fun k ↦ k % 2 ≠ j % 2),
        (1 : ℝ) / ((k : ℝ) + (j : ℝ))) =
      ∑ m ∈ (Finset.Ico (j + 1) (3 * j + 1)).filter (fun m ↦ m % 2 = 1),
        (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k + j) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      (fun _ _ ↦ by push_cast; rfl)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨m - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hleft :
      (∑ k ∈ (Finset.Ico 1 (2 * j + 1)).filter (fun k ↦ k % 2 ≠ j % 2),
        (1 : ℝ) / ((k : ℝ) - (j : ℝ))) =
      if j % 2 = 1 then (1 : ℝ) / (j : ℝ) else 0 := by
    have hIco : Finset.Ico 1 (2 * j + 1) = Finset.Ico 1 (2 * j) ∪ {2 * j} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hIco, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter (by simp))]
    have hpair :
        (∑ k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2),
          (1 : ℝ) / ((k : ℝ) - (j : ℝ))) = 0 := by
      have hinv : ∀ k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2),
          2 * j - k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2) := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hsum_eq :
          (∑ k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2),
            (1 : ℝ) / ((k : ℝ) - (j : ℝ))) =
          ∑ k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2),
            (1 : ℝ) / (((2 * j - k : ℕ) : ℝ) - (j : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ 2 * j - k) hinv ?_ ?_ fun k hk ↦ ?_
        · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico] at hm
          refine ⟨2 * j - m, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          congr 3; omega
      have hneg : ∀ k ∈ (Finset.Ico 1 (2 * j)).filter (fun k ↦ k % 2 ≠ j % 2),
          (1 : ℝ) / ((k : ℝ) - (j : ℝ)) +
            (1 : ℝ) / (((2 * j - k : ℕ) : ℝ) - (j : ℝ)) = 0 := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        rw [Nat.cast_sub (by omega : k ≤ 2 * j)]; push_cast
        have hne : (k : ℝ) - (j : ℝ) ≠ 0 := by
          intro h0
          have hkj : k = j := Nat.cast_injective (sub_eq_zero.mp h0)
          omega
        have hne2 : (j : ℝ) - (k : ℝ) ≠ 0 := fun h0 ↦ hne (by linarith)
        rw [show 2 * (j : ℝ) - (k : ℝ) - (j : ℝ) = (j : ℝ) - (k : ℝ) by ring]
        field_simp [hne, hne2]; ring
      have h2 := Finset.sum_congr rfl hneg
      rw [Finset.sum_add_distrib, ← hsum_eq, Finset.sum_const_zero] at h2
      linarith
    rw [hpair, zero_add]
    by_cases hodd : j % 2 = 1
    · rw [Finset.filter_singleton, ite_eq_left_iff.mpr (by omega), Finset.sum_singleton,
        ite_eq_left_iff.mpr (by omega)]
      push_cast
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hj_ne]; ring
    · rw [Finset.filter_singleton, ite_eq_right_iff.mpr (by omega), Finset.sum_empty,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
  rw [hleft, hright]

private lemma telescope_odd_diff (j d : ℕ) (hj : 1 ≤ j) :
    (∑ k ∈ (Finset.Ico 1 (2 * j + 1 + d)).filter (fun k ↦ k % 2 ≠ j % 2),
      ((1 : ℝ) / ((k : ℝ) - (j : ℝ)) - 1 / ((k : ℝ) + (j : ℝ)))) =
      (if j % 2 = 1 then (1 : ℝ) / (j : ℝ) else 0) -
        ∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
          (1 : ℝ) / (m : ℝ) := by
  induction d with
  | zero => simpa only [add_zero] using telescope_odd_diff_base j hj
  | succ d ih =>
    let N := 2 * j + 1 + d
    have hIcoL : Finset.Ico 1 (N + 1) = Finset.Ico 1 N ∪ {N} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [show 2 * j + 1 + (d + 1) = N + 1 by omega, hIcoL, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter (by simp)), ih]
    have hR1 : Finset.Ico (j + 1 + d) (3 * j + 1 + d) =
        {j + 1 + d} ∪ Finset.Ico (j + 1 + (d + 1)) (3 * j + 1 + d) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hR2 : Finset.Ico (j + 1 + (d + 1)) (3 * j + 1 + (d + 1)) =
        Finset.Ico (j + 1 + (d + 1)) (3 * j + 1 + d) ∪ {3 * j + 1 + d} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hR1, hR2, Finset.filter_union, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter (by simp)),
      Finset.sum_union (Finset.disjoint_filter_filter (by simp)),
      Finset.filter_singleton, Finset.filter_singleton, Finset.filter_singleton]
    by_cases hpar : N % 2 ≠ j % 2
    · have hp1 : (j + 1 + d) % 2 = 1 := by dsimp [N] at hpar; omega
      have hp2 : (3 * j + 1 + d) % 2 = 1 := by dsimp [N] at hpar; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp2 h),
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      have hc1 : ((j + 1 + d : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
        have h : ((j + 1 + d + j : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast (by dsimp [N]; omega : j + 1 + d + j = N)
        push_cast at h ⊢; linarith
      have hc2 : ((3 * j + 1 + d : ℕ) : ℝ) = (N : ℝ) + (j : ℝ) := by
        have h : ((3 * j + 1 + d : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [N]; omega : 3 * j + 1 + d = N + j)
        push_cast at h ⊢; exact h
      rw [hc1, hc2]; ring
    · have hp1 : (j + 1 + d) % 2 ≠ 1 := by dsimp [N] at hpar; omega
      have hp2 : (3 * j + 1 + d) % 2 ≠ 1 := by dsimp [N] at hpar; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp2),
        Finset.sum_empty]
      ring

private lemma hasSum_intBlockFormula_mul_cosineBasisFun_T {T : ℝ} (hT : 0 < T) (j : ℕ) :
    HasSum (fun k : ℕ ↦ intBlockFormula T k j * cosineBasisFun T k T)
      (if j = 0 then Real.sqrt T else 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    have hterm : ∀ k : ℕ, intBlockFormula T k 0 * cosineBasisFun T k T =
        if k = 0 then Real.sqrt T / 2
        else -2 * Real.sqrt T * (1 - (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k /
          ((k : ℝ) ^ 2 * Real.pi ^ 2) := by
      intro k
      rw [intBlockFormula_def]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, cosineBasisFun_zero]
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        calc
          _ = (T / Real.sqrt T) / 2 := by ring
          _ = Real.sqrt T / 2 := by rw [Real.div_sqrt]
      · simp only [hk, ↓reduceIte, cosineBasisFun_of_ne_zero hk]
        have harg : (k : ℝ) * Real.pi * T / T = (k : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [harg, Real.cos_nat_mul_pi]
        have hsqrt : T * Real.sqrt (2 / T) = Real.sqrt 2 * Real.sqrt T := by
          rw [Real.sqrt_div (by norm_num)]
          calc
            _ = Real.sqrt 2 * (T / Real.sqrt T) := by ring
            _ = Real.sqrt 2 * Real.sqrt T := by rw [Real.div_sqrt]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          _ = -(Real.sqrt 2 * (T * Real.sqrt (2 / T))) *
                (1 - (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k / ((k : ℝ) ^ 2 * Real.pi ^ 2) := by ring
          _ = _ := by rw [hsqrt, ← mul_assoc (Real.sqrt 2), hs2]; ring
    have hnonneg : ∀ k : ℕ, 0 ≤ intBlockFormula T k 0 * cosineBasisFun T k T := by
      intro k; rw [hterm]; split_ifs with hk
      · positivity
      · rcases Nat.even_or_odd k with hev | hodd_k
        · simp [hev.neg_one_pow]
        · rw [hodd_k.neg_one_pow]
          have hpos : 0 ≤ 4 * Real.sqrt T / ((k : ℝ) ^ 2 * Real.pi ^ 2) := by positivity
          convert hpos using 1; ring
    have hodd_term : ∀ m : ℕ,
        intBlockFormula T (2 * m + 1) 0 * cosineBasisFun T (2 * m + 1) T =
          4 * Real.sqrt T / Real.pi ^ 2 * ((1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) := by
      intro m; rw [hterm, ite_eq_right_iff.mpr (by omega), Odd.neg_one_pow ⟨m, rfl⟩]
      push_cast; field_simp [hpi]; ring
    have heven_term : ∀ m : ℕ,
        intBlockFormula T (2 * m + 2) 0 * cosineBasisFun T (2 * m + 2) T = 0 := by
      intro m; rw [hterm, ite_eq_right_iff.mpr (by omega), Even.neg_one_pow ⟨m + 1, by omega⟩]; ring
    have hodd := (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ hnonneg (2 * m + 1))
      (Real.sqrt T / 2)).mp (by
        convert hasSum_one_div_odd_sq.mul_left (4 * Real.sqrt T / Real.pi ^ 2) using 1
        · ext m; exact hodd_term m
        · field_simp [hpi]; ring)
    have heven_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.range (2 * N + 1), intBlockFormula T k 0 * cosineBasisFun T k T) =
          Real.sqrt T / 2 +
            ∑ m ∈ Finset.range N,
              intBlockFormula T (2 * m + 1) 0 * cosineBasisFun T (2 * m + 1) T := by
      intro N; induction N with
      | zero => simp [hterm]
      | succ N ih =>
        rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
          show 2 * N + 1 + 1 = 2 * N + 2 by omega, heven_term]; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    refine tendsto_atTop_isLUB (fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hab) (fun _ _ _ ↦ hnonneg _)) ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      calc
        _ ≤ ∑ k ∈ Finset.range (2 * n + 1), intBlockFormula T k 0 * cosineBasisFun T k T :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ 2 * n + 1))
                (fun _ _ _ ↦ hnonneg _)
        _ = Real.sqrt T / 2 + ∑ m ∈ Finset.range n,
              intBlockFormula T (2 * m + 1) 0 * cosineBasisFun T (2 * m + 1) T := heven_eq n
        _ ≤ Real.sqrt T / 2 + Real.sqrt T / 2 := by
          gcongr
          exact le_of_tendsto_of_tendsto tendsto_const_nhds hodd
            ((Filter.eventually_ge_atTop n).mono fun m hm ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ ↦ hnonneg _))
        _ = Real.sqrt T := by ring
    · intro b hb
      have hle : ∀ N : ℕ, Real.sqrt T / 2 + ∑ m ∈ Finset.range N,
          intBlockFormula T (2 * m + 1) 0 * cosineBasisFun T (2 * m + 1) T ≤ b := by
        intro N; rw [← heven_eq N]; exact hb ⟨2 * N + 1, rfl⟩
      linarith [le_of_tendsto (hodd.const_add (Real.sqrt T / 2)) (Filter.Eventually.of_forall hle)]
  · simp only [hj, ↓reduceIte]
    have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hsqrt : T * Real.sqrt (2 / T) = Real.sqrt (2 * T) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      calc
        _ = Real.sqrt 2 * (T / Real.sqrt T) := by ring
        _ = Real.sqrt 2 * Real.sqrt T := by rw [Real.div_sqrt]
    have hterm0 : intBlockFormula T 0 j * cosineBasisFun T 0 T =
        Real.sqrt (2 * T) * (1 - (-1 : ℝ) ^ j) / ((j : ℝ) ^ 2 * Real.pi ^ 2) := by
      rw [intBlockFormula_def, cosineBasisFun_zero]; simp only [hj, ↓reduceIte]
      have hs : Real.sqrt 2 * T * Real.sqrt (1 / T) = Real.sqrt (2 * T) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num)]
        calc
          _ = Real.sqrt 2 * (T / Real.sqrt T) := by ring
          _ = Real.sqrt 2 * Real.sqrt T := by rw [Real.div_sqrt]
      calc
        _ = (Real.sqrt 2 * T * Real.sqrt (1 / T)) * (1 - (-1 : ℝ) ^ j) /
              ((j : ℝ) ^ 2 * Real.pi ^ 2) := by ring
        _ = _ := by rw [hs]
    have hterm_pos : ∀ k : ℕ, k ≠ 0 →
        intBlockFormula T k j * cosineBasisFun T k T =
          if k = j then 0
          else 2 * Real.sqrt (2 * T) * ((-1 : ℝ) ^ j - (-1 : ℝ) ^ k) /
            (((k : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2) := by
      intro k hk
      rw [intBlockFormula_def, cosineBasisFun_of_ne_zero hk]; simp only [hk, hj, ↓reduceIte]
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [hkj, ↓reduceIte]
        have harg : (k : ℝ) * Real.pi * T / T = (k : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [harg, Real.cos_nat_mul_pi]
        have hpow : ((-1 : ℝ) ^ (k + j) - 1) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ j - (-1 : ℝ) ^ k := by
          calc
            ((-1 : ℝ) ^ (k + j) - 1) * (-1 : ℝ) ^ k
                = (-1 : ℝ) ^ (k + k) * (-1 : ℝ) ^ j - (-1 : ℝ) ^ k := by
                  rw [pow_add, pow_add]; ring
            _ = 1 * (-1 : ℝ) ^ j - (-1 : ℝ) ^ k := by rw [Even.neg_one_pow ⟨k, rfl⟩]
            _ = (-1 : ℝ) ^ j - (-1 : ℝ) ^ k := by ring
        calc
          _ = 2 * (T * Real.sqrt (2 / T)) * (((-1 : ℝ) ^ (k + j) - 1) * (-1 : ℝ) ^ k) /
                (((k : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2) := by ring
          _ = _ := by rw [hsqrt, hpow]
    have hsumm : Summable (fun k : ℕ ↦ ‖intBlockFormula T k j * cosineBasisFun T k T‖) := by
      rw [← summable_nat_add_iff (2 * j + 1)]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((hasSum_zeta_two.summable.comp_injective (add_left_injective (2 * j + 1))).mul_left
          (8 * Real.sqrt (2 * T) / Real.pi ^ 2))
      rw [hterm_pos (n + (2 * j + 1)) (by omega), ite_eq_right_iff.mpr (by omega),
        Real.norm_eq_abs, abs_div]
      have hnum_le : |2 * Real.sqrt (2 * T) * ((-1 : ℝ) ^ j - (-1 : ℝ) ^ (n + (2 * j + 1)))| ≤
          4 * Real.sqrt (2 * T) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hdiff : |(-1 : ℝ) ^ j - (-1 : ℝ) ^ (n + (2 * j + 1))| ≤ 2 :=
          (abs_sub _ _).trans (by simp; norm_num)
        linarith [mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * Real.sqrt (2 * T) by positivity)]
      have hden_ge : (((n + (2 * j + 1) : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 / 2 ≤
          |(((n + (2 * j + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2| := by
        have hk_ge : (2 : ℝ) * (j : ℝ) ≤ ((n + (2 * j + 1) : ℕ) : ℝ) := by push_cast; linarith
        have hj_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
        have hpos_d : 0 < (((n + (2 * j + 1) : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) * Real.pi ^ 2 := by
          have : (j : ℝ) ^ 2 < ((n + (2 * j + 1) : ℕ) : ℝ) ^ 2 := by nlinarith
          positivity
        rw [abs_of_pos hpos_d]
        have : (j : ℝ) ^ 2 ≤ ((n + (2 * j + 1) : ℕ) : ℝ) ^ 2 / 2 := by nlinarith
        nlinarith [sq_pos_of_ne_zero hpi]
      calc
        _ ≤ (4 * Real.sqrt (2 * T)) / ((((n + (2 * j + 1) : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (8 * Real.sqrt (2 * T) / Real.pi ^ 2) *
              ((1 : ℝ) / ((n + (2 * j + 1) : ℕ) : ℝ) ^ 2) := by
            have hkne : ((n + (2 * j + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hkne, hpi]; ring
        _ = _ := by dsimp
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
    set C : ℝ := 2 * Real.sqrt (2 * T) * (-1 : ℝ) ^ j / ((j : ℝ) * Real.pi ^ 2)
    have hpartial : ∀ d : ℕ,
        (∑ k ∈ Finset.range (2 * j + 1 + d), intBlockFormula T k j * cosineBasisFun T k T) =
          -C * ∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
            (1 : ℝ) / (m : ℝ) := by
      intro d
      have hrange : Finset.range (2 * j + 1 + d) = {0} ∪ Finset.Ico 1 (2 * j + 1 + d) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_union (by simp), Finset.sum_singleton, hterm0]
      have hsum_Ico :
          (∑ k ∈ Finset.Ico 1 (2 * j + 1 + d), intBlockFormula T k j * cosineBasisFun T k T) =
            C * ∑ k ∈ (Finset.Ico 1 (2 * j + 1 + d)).filter (fun k ↦ k % 2 ≠ j % 2),
              ((1 : ℝ) / ((k : ℝ) - (j : ℝ)) - 1 / ((k : ℝ) + (j : ℝ))) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_Ico] at hk
        by_cases hpar : k % 2 ≠ j % 2
        · have hkj : k ≠ j := fun h ↦ hpar (h ▸ rfl)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h), hterm_pos k (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
          have hpow_k : (-1 : ℝ) ^ k = -(-1 : ℝ) ^ j := by
            rcases Nat.even_or_odd j with hev | hodd_j
            · have hj0 := Nat.even_iff.mp hev
              rw [hev.neg_one_pow, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
            · have hj1 := Nat.odd_iff.mp hodd_j
              rw [hodd_j.neg_one_pow, (Nat.even_iff.mpr (by omega)).neg_one_pow]; norm_num
          have hsub_ne : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkj)
          have hadd_ne : (k : ℝ) + (j : ℝ) ≠ 0 := by positivity
          have hsq_ne := nat_sq_sub_ne_zero hkj
          rw [hpow_k]; simp only [C]; field_simp [hj_ne, hpi, hsub_ne, hadd_ne, hsq_ne]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar), hterm_pos k (by omega)]
          split_ifs with hkj
          · rfl
          · have hpow_k : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j := by
              rcases Nat.even_or_odd j with hev | hodd_j
              · have hj0 := Nat.even_iff.mp hev
                rw [hev.neg_one_pow, (Nat.even_iff.mpr (by omega)).neg_one_pow]
              · have hj1 := Nat.odd_iff.mp hodd_j
                rw [hodd_j.neg_one_pow, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
            simp [hpow_k]
      rw [hsum_Ico, telescope_odd_diff j d hj_pos]
      rcases Nat.mod_two_eq_zero_or_one j with hev | hodd_j
      · simp only [hev, zero_ne_one, ↓reduceIte, (Nat.even_iff.mpr hev).neg_one_pow, sub_self,
          mul_zero, zero_div, zero_sub]
        ring
      · simp only [hodd_j, ↓reduceIte, (Nat.odd_iff.mpr hodd_j).neg_one_pow, C]
        field_simp [hj_ne, hpi]; ring
    have htail_zero : Tendsto (fun d : ℕ ↦
        -C * ∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
          (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ d : ℕ,
          ‖-C * ∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
            (1 : ℝ) / (m : ℝ)‖ ≤ |C| * (2 * (j : ℝ)) / ((d : ℝ) + 1) := by
        intro d
        rw [norm_mul, Real.norm_eq_abs, abs_neg]
        have hsum_le :
            ‖∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
              (1 : ℝ) / (m : ℝ)‖ ≤ (2 * (j : ℝ)) / ((d : ℝ) + 1) := by
          calc
            _ ≤ ∑ m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
                  ‖(1 : ℝ) / (m : ℝ)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ (Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter (fun m ↦ m % 2 = 1),
                  (1 : ℝ) / ((d : ℝ) + 1) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_Ico] at hm
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast (by omega : d + 1 ≤ m))
            _ ≤ (2 * (j : ℝ)) * ((1 : ℝ) / ((d : ℝ) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : ((Finset.Ico (j + 1 + d) (3 * j + 1 + d)).filter
                  (fun m ↦ m % 2 = 1)).card ≤ 2 * j :=
                (Finset.card_filter_le _ _).trans (by simp; omega)
              exact_mod_cast hcard
            _ = _ := by ring
        calc
          _ ≤ |C| * ((2 * (j : ℝ)) / ((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          _ = _ := by ring
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hshift_lim : Tendsto (fun d : ℕ ↦
        ∑ k ∈ Finset.range (d + (2 * j + 1)), intBlockFormula T k j * cosineBasisFun T k T)
        atTop (𝓝 0) := by
      convert htail_zero using 1
      ext d; rw [add_comm d]; exact hpartial d
    exact (tendsto_add_atTop_iff_nat (2 * j + 1)).mp hshift_lim

private lemma hasSum_intBlockFormula_mul_cosineBasisFun_zero {T : ℝ} (hT : 0 < T) (i : ℕ) :
    HasSum (fun k : ℕ ↦ intBlockFormula T i k * cosineBasisFun T k 0)
      (if i = 0 then Real.sqrt T else 0) := by
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    convert hasSum_intBlockFormula_mul_cosineBasisFun_T hT 0 using 2 with k
    · rw [intBlockFormula_def, intBlockFormula_def]
      by_cases hk : k = 0
      · subst hk; simp [cosineBasisFun_zero]
      · simp only [hk, ↓reduceIte, cosineBasisFun_of_ne_zero hk, mul_zero, zero_div,
          Real.cos_zero, mul_one]
        have harg : (k : ℝ) * Real.pi * T / T = (k : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [harg, Real.cos_nat_mul_pi]
        rcases Nat.even_or_odd k with hev | hodd
        · simp [hev.neg_one_pow]
        · rw [hodd.neg_one_pow]; ring
    · simp
  · simp only [hi, ↓reduceIte]
    have hterm : ∀ k : ℕ, intBlockFormula T i k * cosineBasisFun T k 0 =
        (-1 : ℝ) ^ i * (intBlockFormula T k i * cosineBasisFun T k T) := by
      intro k
      rw [intBlockFormula_def, intBlockFormula_def]
      by_cases hk : k = 0
      · subst hk
        simp only [hi, ↓reduceIte, cosineBasisFun_zero]
        rcases Nat.even_or_odd i with hev | hodd
        · simp [hev.neg_one_pow]
        · rw [hodd.neg_one_pow]; ring
      · simp only [hi, hk, ↓reduceIte, cosineBasisFun_of_ne_zero hk, mul_zero, zero_div,
          Real.cos_zero, mul_one]
        have harg : (k : ℝ) * Real.pi * T / T = (k : ℝ) * Real.pi := by field_simp [hT.ne']
        rw [harg, Real.cos_nat_mul_pi]
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp only [hik, hki, ↓reduceIte]
          rw [show (-1 : ℝ) ^ (i + k) = (-1 : ℝ) ^ (k + i) by rw [add_comm]]
          rcases Nat.even_or_odd (k + i) with hev | hodd
          · simp [hev.neg_one_pow]
          · have hpar : (-1 : ℝ) ^ i * (-1 : ℝ) ^ k = -1 := by
              rw [← pow_add, add_comm, hodd.neg_one_pow]
            have hden : ((i : ℝ) ^ 2 - (k : ℝ) ^ 2) * Real.pi ^ 2 =
                -(((k : ℝ) ^ 2 - (i : ℝ) ^ 2) * Real.pi ^ 2) := by ring
            rw [hodd.neg_one_pow, hden, div_neg]
            linear_combination
              (4 * T * ((k : ℝ) ^ 2 * Real.pi ^ 2 - (i : ℝ) ^ 2 * Real.pi ^ 2)⁻¹ *
                Real.sqrt (2 / T)) * hpar
    have h0 := (hasSum_intBlockFormula_mul_cosineBasisFun_T hT i).mul_left ((-1 : ℝ) ^ i)
    simp only [hi, ↓reduceIte, mul_zero] at h0
    convert h0 using 1
    ext k; exact hterm k

private lemma memLp_of_continuous_interval {T : ℝ} (_hT : 0 < T) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (intervalMeasure T) := by
  have : IsFiniteMeasure (intervalMeasure T) := by
    rw [intervalMeasure_def]
    exact isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [intervalMeasure_eq_Ioc, ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht ↦ hC t (Ioc_subset_Icc_self ht)

private lemma continuous_cosineBasisDeriv (T : ℝ) (i : ℕ) :
    Continuous (cosineBasisDeriv T i) := by
  by_cases hi : i = 0
  · subst hi
    have hfun : cosineBasisDeriv T 0 = fun _ : ℝ ↦ 0 := by ext t; exact cosineBasisDeriv_zero T t
    rw [hfun]; exact continuous_const
  · have hfun : cosineBasisDeriv T i =
        fun t : ℝ ↦ -Real.sqrt (2 / T) * ((i : ℝ) * Real.pi / T) *
          Real.sin ((i : ℝ) * Real.pi * t / T) := by
      ext t; exact cosineBasisDeriv_of_ne_zero hi t
    rw [hfun]; exact continuous_const.mul (Real.continuous_sin.comp (by fun_prop))

private lemma continuous_primitive_zero_to (T : ℝ) (j : ℕ) :
    Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T j τ) := by
  simp_rw [integral_cos_basis_zero_to]
  split_ifs
  · exact continuous_const.mul continuous_id
  · exact continuous_const.mul (Real.continuous_sin.comp (by fun_prop))

private lemma integral_cosineBasisFun_mul_eq_ite {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ t in (0 : ℝ)..T, cosineBasisFun T i t * cosineBasisFun T j t =
      if i = j then 1 else 0 := by
  rw [integral_cos_mul_cos_zero_to hT i j T,
    ← propBlockEntry_indicator_Icc (τ := T) hT hT.le le_rfl i j]
  have h1 : propBlockEntry T (Set.indicator (Icc 0 T) 1) i j =
      propBlockEntry T (fun _ ↦ 1) i j := by
    simp only [propBlockEntry_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht; simp [Set.indicator_of_mem ht]
  rw [h1, propBlockEntry_const hT 1 i j]

/-- Exact right-inverse matrix identity $P P^{-1} = E$ (Section 3 remark, line 213). -/
theorem hasSum_diffBlockFormula_mul_intBlockFormula {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    HasSum (fun k : ℕ ↦ diffBlockFormula T i k * intBlockFormula T k j)
      (if i = j then 1 else 0) := by
  let u : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T j τ
  let q'_lp : L2Signal T :=
    (memLp_of_continuous_interval hT (continuous_cosineBasisDeriv T i)).toLp (cosineBasisDeriv T i)
  let u_lp : L2Signal T :=
    (memLp_of_continuous_interval hT (continuous_primitive_zero_to T j)).toLp u
  have hq'_coe : ⇑q'_lp =ᵐ[intervalMeasure T] cosineBasisDeriv T i := MemLp.coeFn_toLp _
  have hu_coe : ⇑u_lp =ᵐ[intervalMeasure T] u := MemLp.coeFn_toLp _
  have hparseval := hasSum_spectralTransform_mul hT q'_lp u_lp
  have hq'_coeff : ∀ k : ℕ, spectralTransform T (⇑q'_lp) k =
      ∫ t in (0 : ℝ)..T, cosineBasisDeriv T i t * cosineBasisFun T k t := by
    intro k
    rw [spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hq'_coe] with t ht
    rw [ht, mul_comm]
  have hu_coeff : ∀ k : ℕ, spectralTransform T (⇑u_lp) k = intBlockFormula T k j := by
    intro k
    rw [← intBlockEntry_eq_formula hT k j, intBlockEntry_apply, spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hu_coe] with t ht
    rw [ht]
  have hibp_ik : ∀ k : ℕ, diffBlockFormula T i k =
      cosineBasisFun T i T * cosineBasisFun T k T -
        ∫ t in (0 : ℝ)..T, cosineBasisDeriv T i t * cosineBasisFun T k t := by
    intro k
    rw [← diffBlockEntry_eq_formula hT i k, diffBlockEntry_apply]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_cosineBasisFun T i t)
      (fun t _ ↦ hasDerivAt_cosineBasisFun T k t)
      ((continuous_cosineBasisDeriv T i).intervalIntegrable 0 T)
      ((continuous_cosineBasisDeriv T k).intervalIntegrable 0 T)
    linarith
  have hibp_ij : ∫ t in (0 : ℝ)..T, q'_lp t * u_lp t =
      cosineBasisFun T i T * u T - (if i = j then 1 else 0) := by
    have hcongr : ∫ t in (0 : ℝ)..T, q'_lp t * u_lp t =
        ∫ t in (0 : ℝ)..T, cosineBasisDeriv T i t * u t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hq'_coe, hu_coe] with t ht1 ht2
      rw [ht1, ht2]
    rw [hcongr]
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (cosineBasisFun T j t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_cosineBasisFun T j).intervalIntegrable 0 t)
        ((continuous_cosineBasisFun T j).stronglyMeasurableAtFilter volume (𝓝 t))
        (continuous_cosineBasisFun T j).continuousAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_cosineBasisFun T i t)
      (fun t _ ↦ hu_deriv t)
      ((continuous_cosineBasisDeriv T i).intervalIntegrable 0 T)
      ((continuous_cosineBasisFun T j).intervalIntegrable 0 T)
    have hu0 : u 0 = 0 := by simp [u]
    rw [hu0, mul_zero, sub_zero, integral_cosineBasisFun_mul_eq_ite hT i j] at hibp
    linarith
  have huT : u T = if j = 0 then Real.sqrt T else 0 := by
    simp only [u, integral_cos_basis_zero_to]
    split_ifs with hj
    · rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div, Real.div_sqrt]
    · have harg : (j : ℝ) * Real.pi * T / T = (j : ℝ) * Real.pi := by field_simp [hT.ne']
      simp [harg, Real.sin_nat_mul_pi]
  simp_rw [hq'_coeff, hu_coeff] at hparseval
  rw [hibp_ij, huT] at hparseval
  have hsub := ((hasSum_intBlockFormula_mul_cosineBasisFun_T hT j).mul_left
    (cosineBasisFun T i T)).sub hparseval
  convert hsub using 1 <;> [ext k; skip] <;> [rw [hibp_ik k]; skip] <;> ring

private lemma tail_primitive_coeff (T : ℝ) (i k : ℕ) :
    spectralTransform T (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) k = intBlockEntry T i k := by
  let w : ℝ → ℝ := fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ
  rw [intBlockEntry_apply, spectralTransform_apply]
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-cosineBasisFun T i t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_left
      ((continuous_cosineBasisFun T i).intervalIntegrable t T)
      ((continuous_cosineBasisFun T i).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_cosineBasisFun T i).continuousAt
  let u_k : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, cosineBasisFun T k τ
  have huk_deriv : ∀ t : ℝ, HasDerivAt u_k (cosineBasisFun T k t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_cosineBasisFun T k).intervalIntegrable 0 t)
      ((continuous_cosineBasisFun T k).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_cosineBasisFun T k).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hw_deriv t) (fun t _ ↦ huk_deriv t)
    ((continuous_cosineBasisFun T i).neg.intervalIntegrable 0 T)
    ((continuous_cosineBasisFun T k).intervalIntegrable 0 T)
  have hwT : w T = 0 := by simp [w]
  have huk0 : u_k 0 = 0 := by simp [u_k]
  have hcomm : ∫ x in (0 : ℝ)..T, w x * cosineBasisFun T k x =
      ∫ t in (0 : ℝ)..T, cosineBasisFun T k t * w t :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hwT, huk0, zero_mul, mul_zero, sub_self, hcomm] at hibp
  simp only [neg_mul, intervalIntegral.integral_neg] at hibp
  linarith

private lemma continuous_tail_primitive (T : ℝ) (i : ℕ) :
    Continuous (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) := by
  have hfun : (fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ) =
      fun t ↦ (∫ τ in (0 : ℝ)..T, cosineBasisFun T i τ) -
        (∫ τ in (0 : ℝ)..t, cosineBasisFun T i τ) := by
    ext t
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cosineBasisFun T i).intervalIntegrable 0 t)
      ((continuous_cosineBasisFun T i).intervalIntegrable t T)]
    ring
  rw [hfun]
  exact continuous_const.sub (continuous_primitive_zero_to T i)

/-- Exact left-inverse matrix identity $P^{-1} P = E$ (Section 3 remark, line 213). -/
theorem hasSum_intBlockFormula_mul_diffBlockFormula {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    HasSum (fun k : ℕ ↦ intBlockFormula T i k * diffBlockFormula T k j)
      (if i = j then 1 else 0) := by
  let w : ℝ → ℝ := fun t ↦ ∫ τ in t..T, cosineBasisFun T i τ
  let w_lp : L2Signal T := (memLp_of_continuous_interval hT (continuous_tail_primitive T i)).toLp w
  let q'_lp : L2Signal T :=
    (memLp_of_continuous_interval hT (continuous_cosineBasisDeriv T j)).toLp (cosineBasisDeriv T j)
  have hw_coe : ⇑w_lp =ᵐ[intervalMeasure T] w := MemLp.coeFn_toLp _
  have hq'_coe : ⇑q'_lp =ᵐ[intervalMeasure T] cosineBasisDeriv T j := MemLp.coeFn_toLp _
  have hparseval := hasSum_spectralTransform_mul hT w_lp q'_lp
  have hw_coeff : ∀ k : ℕ, spectralTransform T (⇑w_lp) k = intBlockFormula T i k := by
    intro k
    rw [← intBlockEntry_eq_formula hT i k, ← tail_primitive_coeff T i k,
      spectralTransform_apply, spectralTransform_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hw_coe] with t ht
    rw [ht]
  have hq'_coeff : ∀ k : ℕ,
      spectralTransform T (⇑q'_lp) k =
        diffBlockFormula T k j - cosineBasisFun T k 0 * cosineBasisFun T j 0 := by
    intro k
    rw [← diffBlockEntry_eq_formula hT k j, diffBlockEntry_apply, spectralTransform_apply,
      add_sub_cancel_left]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
    filter_upwards [hq'_coe] with t ht
    rw [ht]
  have hibp_ij : ∫ t in (0 : ℝ)..T, w_lp t * q'_lp t =
      -w 0 * cosineBasisFun T j 0 + (if i = j then 1 else 0) := by
    have hcongr : ∫ t in (0 : ℝ)..T, w_lp t * q'_lp t =
        ∫ t in (0 : ℝ)..T, w t * cosineBasisDeriv T j t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc, ← intervalMeasure_eq_Ioc]
      filter_upwards [hw_coe, hq'_coe] with t ht1 ht2
      rw [ht1, ht2]
    rw [hcongr]
    have hw_deriv : ∀ t : ℝ, HasDerivAt w (-cosineBasisFun T i t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_left
        ((continuous_cosineBasisFun T i).intervalIntegrable t T)
        ((continuous_cosineBasisFun T i).stronglyMeasurableAtFilter volume (𝓝 t))
        (continuous_cosineBasisFun T i).continuousAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hw_deriv t) (fun t _ ↦ hasDerivAt_cosineBasisFun T j t)
      ((continuous_cosineBasisFun T i).neg.intervalIntegrable 0 T)
      ((continuous_cosineBasisDeriv T j).intervalIntegrable 0 T)
    have hwT : w T = 0 := by simp [w]
    rw [hwT, zero_mul, zero_sub] at hibp
    simp only [neg_mul, intervalIntegral.integral_neg,
      integral_cosineBasisFun_mul_eq_ite hT i j] at hibp
    linarith
  have hw0 : w 0 = if i = 0 then Real.sqrt T else 0 := by
    simp only [w, integral_cos_basis_zero_to]
    split_ifs with hi
    · rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_eq_div, Real.div_sqrt]
    · have harg : (i : ℝ) * Real.pi * T / T = (i : ℝ) * Real.pi := by field_simp [hT.ne']
      simp [harg, Real.sin_nat_mul_pi]
  simp_rw [hw_coeff, hq'_coeff] at hparseval
  rw [hibp_ij, hw0] at hparseval
  have hadd := ((hasSum_intBlockFormula_mul_cosineBasisFun_zero hT i).mul_right
    (cosineBasisFun T j 0)).add hparseval
  convert hadd using 1 <;> [ext k; skip] <;> ring

end Papers.arxiv_2508_07206
