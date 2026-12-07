module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349v1,
   https://arxiv.org/abs/2502.08349v1. Original paper copyright (c) 2025 Christian Kuehn,
   Pascal Sedlmeier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08349.MelnikovIntegrals
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic Melnikov Integrals, Twist Regimes, and Parameter Independence

This module formalizes in Lean with standard axioms the rescaled `(R10)`/`(R11)` Melnikov
integrals, explicit logistic antiderivatives and asymptotic improper integrals (Lemma 3.6),
large-$r$ and near-threshold twist asymptotics (`H_2` Lemma 3.3 & Theorem 3.4; `H_3` Theorems
3.5, 3.7 & Lemma 3.8), and linear independence of the two-parameter Melnikov gradients (`H_4`
Theorem 3.10) for Kuehn & Sedlmeier, `arXiv:2502.08349v1`.

## Main declarations

* Lemma 3.6 & improper integrals: `hasDerivAt_barkleyAntideriv1`, `hasDerivAt_barkleyAntideriv2`,
  `intervalIntegral_barkleyAntideriv1`, `intervalIntegral_barkleyAntideriv2`,
  `integral_barkleyAsymp1_eq_half`, `integral_barkleyAsymp2_eq`,
  `integral_exp_mul_deriv_barkleyPhi_sq`, `integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi`,
  `integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi_sq`,
  `integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi_cube`.
* `(R10)`/`(R11)` & Formalization Note 2: `barkleyMhatF`, `barkleyMf`, `barkleyMhatB`, `barkleyMb`,
  `barkleyMhatBLiteral`, `barkleyMhatBLiteral_seven_tenths_pos`, `barkleyMtildeF_eq_chi_integral`.
* `H_2` & `H_3`: `tendsto_barkleyQfPlus_atTop`, `tendsto_barkleyQfMinus_atTop`,
  `tendsto_barkleyQbPlus_atTop`, `tendsto_barkleyQbMinus_atTop`, `tendsto_barkleyMf_atTop`,
  `tendsto_barkleyMb_atTop`, `barkley_hatM_eq_ratio_sub`, `barkley_Mhat_eventually_ne_zero`,
  `exists_beta_barkleyMtildeF_pos`, `tendsto_barkleyMtildeF_atTop`, `barkley_fastMelnikovU_ne_zero`.
* `H_4` Theorem 3.10: `barkleyGradQf`, `barkleyGradQb`, `linearIndependent_barkleyGradQ`.

## Formalization notes

* In Section 3.1, Eq. (30) (line 321 of `main.tex`), the printed formula for
  $\widehat{M}_b(r)$ omits $D_0(r)$ in the numerator and has a leading minus sign that makes it
  strictly positive at $r = 7/10$ (`barkleyMhatBLiteral_seven_tenths_pos`), contradicting the
  printed claim $< 0$. The exact rescaled integral satisfies `barkleyMhatB_eq`,
  `barkleyMhatB_neg` ($< 0$ for all $r > 2/3$), and `barkleyMhatB_eq_of_ne`.
-/

public section

namespace Papers.arxiv_2502_08349

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Logistic Antiderivatives and Exact Improper Integrals -/

private lemma one_add_exp_neg_pos (χ : ℝ) :
    0 < 1 + Real.exp (-(Real.sqrt 2 / 2) * χ) := by
  linarith [Real.exp_pos (-(Real.sqrt 2 / 2) * χ)]

private lemma one_sub_barkleyPhi_eq_inv_exp_add_one (χ : ℝ) :
    1 - barkleyPhi χ = (Real.exp (Real.sqrt 2 / 2 * χ) + 1)⁻¹ := by
  rw [one_sub_barkleyPhi, barkleyPhi_def]
  set E := Real.exp (Real.sqrt 2 / 2 * χ)
  have hE : 0 < E := Real.exp_pos _
  rw [show Real.exp (-(Real.sqrt 2 / 2) * χ) = E⁻¹ by
    rw [show -(Real.sqrt 2 / 2) * χ = -(Real.sqrt 2 / 2 * χ) by ring, Real.exp_neg]]
  have h1 : E + 1 ≠ 0 := by positivity
  have h2 : 1 + E⁻¹ ≠ 0 := by positivity
  field_simp [hE.ne', h1, h2]

private lemma barkleyPhi_mul_one_sub_pow_eq (k : ℕ) (χ : ℝ) :
    barkleyPhi χ * (1 - barkleyPhi χ) ^ k =
      Real.exp (-((k : ℝ) * (Real.sqrt 2 / 2)) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ (k + 1) := by
  rw [one_sub_barkleyPhi, barkleyPhi_def]
  set E := Real.exp (-(Real.sqrt 2 / 2) * χ)
  have hE : 1 + E ≠ 0 := (one_add_exp_neg_pos χ).ne'
  have hEk : E ^ k = Real.exp (-((k : ℝ) * (Real.sqrt 2 / 2)) * χ) := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← hEk, mul_pow, inv_pow, pow_succ]
  field_simp [hE]

/-- Pointwise derivative of the first logistic antiderivative on $\mathbb{R}$. -/
theorem hasDerivAt_barkleyAntideriv1 (χ : ℝ) :
    HasDerivAt
      (fun t ↦ -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * t) + 1) ^ 2)))
      (Real.exp (-Real.sqrt 2 * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3) χ := by
  have hfun : (fun t ↦ -(1 / Real.sqrt 2) * (1 - barkleyPhi t) ^ 2) =
      fun t ↦ -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * t) + 1) ^ 2)) := by
    ext t; rw [one_sub_barkleyPhi_eq_inv_exp_add_one]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have he : Real.exp (Real.sqrt 2 / 2 * t) + 1 ≠ 0 := by positivity
    field_simp [hs2, he]
  have h1 := (hasDerivAt_const χ (1 : ℝ)).fun_sub (hasDerivAt_barkleyPhi χ)
  have hd := ((h1.pow 2).const_mul (-(1 / Real.sqrt 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ congrFun hfun.symm t)
  refine hd.congr_deriv ?_
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show Real.exp (-Real.sqrt 2 * χ) =
      Real.exp (-(((2 : ℕ) : ℝ) * (Real.sqrt 2 / 2)) * χ) by push_cast; congr 2; ring,
    ← barkleyPhi_mul_one_sub_pow_eq 2 χ]
  field_simp [hs2]; ring

/-- Pointwise derivative of the second logistic antiderivative on $\mathbb{R}$. -/
theorem hasDerivAt_barkleyAntideriv2 (χ : ℝ) :
    HasDerivAt
      (fun t ↦ -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * t) + 1) ^ 3)))
      (Real.exp (-(3 * Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4) χ := by
  have hfun : (fun t ↦ -(Real.sqrt 2 / 3) * (1 - barkleyPhi t) ^ 3) =
      fun t ↦ -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * t) + 1) ^ 3)) := by
    ext t; rw [one_sub_barkleyPhi_eq_inv_exp_add_one]
    have he : Real.exp (Real.sqrt 2 / 2 * t) + 1 ≠ 0 := by positivity
    field_simp [he]
  have h1 := (hasDerivAt_const χ (1 : ℝ)).fun_sub (hasDerivAt_barkleyPhi χ)
  have hd := ((h1.pow 3).const_mul (-(Real.sqrt 2 / 3))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ congrFun hfun.symm t)
  refine hd.congr_deriv ?_
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  rw [show Real.exp (-(3 * Real.sqrt 2 / 2) * χ) =
      Real.exp (-(((3 : ℕ) : ℝ) * (Real.sqrt 2 / 2)) * χ) by push_cast; congr 2; ring,
    ← barkleyPhi_mul_one_sub_pow_eq 3 χ]
  linear_combination (1 / 2 : ℝ) * barkleyPhi χ * (1 - barkleyPhi χ) ^ 3 * hs2sq

private lemma continuous_exp_div_one_add_exp_pow (a : ℝ) (n : ℕ) :
    Continuous (fun χ : ℝ ↦
      Real.exp (a * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ n) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
    ((continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).pow n)
    fun χ ↦ pow_ne_zero n (one_add_exp_neg_pos χ).ne'

/-- Definite integral formula for the first logistic antiderivative on any interval $[a, b]$. -/
theorem intervalIntegral_barkleyAntideriv1 (a b : ℝ) :
    (∫ χ in a..b,
      Real.exp (-Real.sqrt 2 * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3) =
      -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * b) + 1) ^ 2)) -
        -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * a) + 1) ^ 2)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun χ _ ↦ hasDerivAt_barkleyAntideriv1 χ)
    ((continuous_exp_div_one_add_exp_pow (-Real.sqrt 2) 3).intervalIntegrable a b)

/-- Definite integral formula for the second logistic antiderivative on any interval $[a, b]$. -/
theorem intervalIntegral_barkleyAntideriv2 (a b : ℝ) :
    (∫ χ in a..b,
      Real.exp (-(3 * Real.sqrt 2 / 2) * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4) =
      -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * b) + 1) ^ 3)) -
        -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * a) + 1) ^ 3)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun χ _ ↦ hasDerivAt_barkleyAntideriv2 χ)
    ((continuous_exp_div_one_add_exp_pow (-(3 * Real.sqrt 2 / 2)) 4).intervalIntegrable a b)

private lemma continuous_deriv_barkleyPhi : Continuous (deriv barkleyPhi) := by
  rw [funext deriv_barkleyPhi]
  exact (continuous_const.mul contDiff_barkleyPhi.continuous).mul
    (continuous_const.sub contDiff_barkleyPhi.continuous)

private lemma integrable_of_exp_bounds {g : ℝ → ℝ} {C aNeg aPos : ℝ}
    (hg : Continuous g) (haNeg : 0 < aNeg) (haPos : 0 < aPos)
    (hNeg : ∀ χ ≤ 0, |g χ| ≤ C * Real.exp (aNeg * χ))
    (hPos : ∀ χ > 0, |g χ| ≤ C * Real.exp (-aPos * χ)) :
    Integrable g := by
  have hiic : IntegrableOn g (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic haNeg 0).const_mul C).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with χ hχ
    rw [Real.norm_eq_abs]; exact hNeg χ hχ
  have hioi : IntegrableOn g (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr haPos) 0).const_mul C).mono'
      hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with χ hχ
    rw [Real.norm_eq_abs]; simpa [neg_mul] using hPos χ hχ
  have hu := hiic.union hioi
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hu

private lemma barkleyPhi_le_exp (χ : ℝ) :
    barkleyPhi χ ≤ Real.exp ((Real.sqrt 2 / 2) * χ) := by
  have h := one_sub_barkleyPhi (-χ)
  rw [barkleyPhi_neg, sub_sub_cancel,
    show -(Real.sqrt 2 / 2) * -χ = (Real.sqrt 2 / 2) * χ by ring] at h
  rw [h]; exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_lt_self 1 (barkleyPhi_pos χ)).le

private lemma one_sub_barkleyPhi_le_exp (χ : ℝ) :
    1 - barkleyPhi χ ≤ Real.exp (-(Real.sqrt 2 / 2) * χ) := by
  rw [one_sub_barkleyPhi]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (barkleyPhi_lt_one _).le

private lemma deriv_barkleyPhi_le_exp_neg (χ : ℝ) :
    deriv barkleyPhi χ ≤ (Real.sqrt 2 / 2) * Real.exp ((Real.sqrt 2 / 2) * χ) := by
  rw [deriv_barkleyPhi]
  have h1 : 0 < 1 - barkleyPhi χ := sub_pos.mpr (barkleyPhi_lt_one χ)
  have h2 : 1 - barkleyPhi χ ≤ 1 := by linarith [barkleyPhi_pos χ]
  calc (Real.sqrt 2 / 2) * barkleyPhi χ * (1 - barkleyPhi χ)
      ≤ (Real.sqrt 2 / 2) * Real.exp ((Real.sqrt 2 / 2) * χ) * 1 := by
        gcongr; exact barkleyPhi_le_exp χ
    _ = _ := by ring

private lemma deriv_barkleyPhi_le_exp_pos (χ : ℝ) :
    deriv barkleyPhi χ ≤ (Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ) := by
  rw [deriv_barkleyPhi]
  have h1 : barkleyPhi χ ≤ 1 := (barkleyPhi_lt_one χ).le
  have h2 : 0 < barkleyPhi χ := barkleyPhi_pos χ
  calc (Real.sqrt 2 / 2) * barkleyPhi χ * (1 - barkleyPhi χ)
      ≤ (Real.sqrt 2 / 2) * 1 * Real.exp (-(Real.sqrt 2 / 2) * χ) := by
        gcongr; exact one_sub_barkleyPhi_le_exp χ
    _ = _ := by ring

private lemma integrable_exp_mul_deriv_barkleyPhi_sq {θ : ℝ} (hθ : |θ| < Real.sqrt 2) :
    Integrable (fun χ : ℝ ↦ Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2) := by
  have hcont : Continuous (fun χ : ℝ ↦ Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_deriv_barkleyPhi.pow 2)
  have hθ_lt : θ < Real.sqrt 2 := (abs_lt.mp hθ).2
  have hθ_gt : -Real.sqrt 2 < θ := (abs_lt.mp hθ).1
  have hs2 : Real.sqrt 2 ^ 2 / 4 = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine integrable_of_exp_bounds (C := 1 / 2) (aNeg := Real.sqrt 2 - θ)
    (aPos := Real.sqrt 2 + θ) hcont (by linarith) (by linarith) (fun χ _ ↦ ?_) (fun χ _ ↦ ?_)
  · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsq := pow_le_pow_left₀ (deriv_barkleyPhi_pos χ).le (deriv_barkleyPhi_le_exp_neg χ) 2
    calc Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2
        ≤ Real.exp (-θ * χ) *
            ((Real.sqrt 2 / 2) * Real.exp ((Real.sqrt 2 / 2) * χ)) ^ 2 := by gcongr
      _ = (Real.sqrt 2 ^ 2 / 4) *
            (Real.exp (-θ * χ) * Real.exp (((2 : ℕ) : ℝ) * (Real.sqrt 2 / 2 * χ))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring
      _ = (1 / 2) * Real.exp ((Real.sqrt 2 - θ) * χ) := by
          rw [hs2, ← Real.exp_add]; congr 2; push_cast; ring
  · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsq := pow_le_pow_left₀ (deriv_barkleyPhi_pos χ).le (deriv_barkleyPhi_le_exp_pos χ) 2
    calc Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2
        ≤ Real.exp (-θ * χ) *
            ((Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 2 := by gcongr
      _ = (Real.sqrt 2 ^ 2 / 4) *
            (Real.exp (-θ * χ) * Real.exp (((2 : ℕ) : ℝ) * (-(Real.sqrt 2 / 2) * χ))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring
      _ = (1 / 2) * Real.exp (-(Real.sqrt 2 + θ) * χ) := by
          rw [hs2, ← Real.exp_add]; congr 2; push_cast; ring

private lemma integrable_exp_mul_deriv_barkleyPhi_mul_pow {θ : ℝ}
    (hθ_gt : -(Real.sqrt 2 / 2) < θ) (hθ_lt : θ < Real.sqrt 2) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun χ : ℝ ↦ Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) := by
  have hcont : Continuous (fun χ : ℝ ↦
      Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_deriv_barkleyPhi).mul (contDiff_barkleyPhi.continuous.pow k)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have haNeg : 0 < ((k : ℝ) + 1) * (Real.sqrt 2 / 2) - θ := by
    have h1 : Real.sqrt 2 ≤ ((k : ℝ) + 1) * (Real.sqrt 2 / 2) := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine integrable_of_exp_bounds (C := Real.sqrt 2 / 2)
    (aNeg := ((k : ℝ) + 1) * (Real.sqrt 2 / 2) - θ) (aPos := Real.sqrt 2 / 2 + θ)
    hcont haNeg (by linarith) (fun χ _ ↦ ?_) (fun χ _ ↦ ?_)
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (deriv_barkleyPhi_pos χ).le)
      (pow_nonneg (barkleyPhi_pos χ).le k))]
    have hpow := pow_le_pow_left₀ (barkleyPhi_pos χ).le (barkleyPhi_le_exp χ) k
    have h12 := mul_le_mul_of_nonneg_left (deriv_barkleyPhi_le_exp_neg χ) (Real.exp_pos (-θ * χ)).le
    calc Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k
        ≤ Real.exp (-θ * χ) * ((Real.sqrt 2 / 2) * Real.exp ((Real.sqrt 2 / 2) * χ)) *
            Real.exp ((Real.sqrt 2 / 2) * χ) ^ k :=
          mul_le_mul h12 hpow (pow_nonneg (barkleyPhi_pos χ).le k) (by positivity)
      _ = (Real.sqrt 2 / 2) * (Real.exp (-θ * χ) *
            (Real.exp ((Real.sqrt 2 / 2) * χ) * Real.exp ((k : ℝ) * (Real.sqrt 2 / 2) * χ))) := by
            rw [← Real.exp_nat_mul]; ring_nf
      _ = (Real.sqrt 2 / 2) * Real.exp ((((k : ℝ) + 1) * (Real.sqrt 2 / 2) - θ) * χ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (deriv_barkleyPhi_pos χ).le)
      (pow_nonneg (barkleyPhi_pos χ).le k))]
    have hpow : barkleyPhi χ ^ k ≤ 1 := pow_le_one₀ (barkleyPhi_pos χ).le (barkleyPhi_lt_one χ).le
    have h12 := mul_le_mul_of_nonneg_left (deriv_barkleyPhi_le_exp_pos χ) (Real.exp_pos (-θ * χ)).le
    calc Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k
        ≤ Real.exp (-θ * χ) * ((Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ)) * 1 :=
          mul_le_mul h12 hpow (pow_nonneg (barkleyPhi_pos χ).le k) (by positivity)
      _ = (Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2 + θ) * χ) := by
            rw [mul_one, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma tendsto_exp_sqrt2_half_atBot :
    Tendsto (fun χ : ℝ ↦ Real.exp (Real.sqrt 2 / 2 * χ)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by positivity) tendsto_id)

private lemma tendsto_exp_sqrt2_half_atTop :
    Tendsto (fun χ : ℝ ↦ Real.exp (Real.sqrt 2 / 2 * χ)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)

private lemma asymp2_integrand_eq :
    (fun χ : ℝ ↦ Real.exp (-(3 * Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4) =
      fun χ : ℝ ↦ 2 * (Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ ^ 2) := by
  ext χ; rw [deriv_barkleyPhi_eq_exp]
  set E := Real.exp (-(Real.sqrt 2 / 2) * χ)
  have hE : 1 + E ≠ 0 := (one_add_exp_neg_pos χ).ne'
  have hE3 : Real.exp (-(3 * Real.sqrt 2 / 2) * χ) = E ^ 3 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hE3]; field_simp [hE]; rw [hs2]

/-- First exact asymptotic improper integral on $\mathbb{R}$, yielding $1/2$. -/
theorem integral_barkleyAsymp1_eq_half :
    (Real.sqrt 2 / 2) *
      ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3 =
      1 / 2 := by
  have hint_phi : Integrable (fun χ : ℝ ↦
      Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ) := by
    simpa only [pow_one] using integrable_exp_mul_deriv_barkleyPhi_mul_pow (θ := Real.sqrt 2 / 2)
      (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
      (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) le_rfl
  have hcongr : (fun χ : ℝ ↦
        Real.exp (-Real.sqrt 2 * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3) =
      fun χ : ℝ ↦ Real.sqrt 2 *
        (Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ) := by
    ext χ; rw [deriv_barkleyPhi_eq_exp, barkleyPhi_def]
    set E := Real.exp (-(Real.sqrt 2 / 2) * χ)
    have hE : 1 + E ≠ 0 := (one_add_exp_neg_pos χ).ne'
    have hE2 : Real.exp (-Real.sqrt 2 * χ) = E ^ 2 := by
      dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hE2]; field_simp [hE]; rw [hs2]
  have hint : Integrable (fun χ : ℝ ↦
      Real.exp (-Real.sqrt 2 * χ) / (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 3) := by
    rw [hcongr]; exact hint_phi.const_mul _
  have hbot : Tendsto
      (fun χ : ℝ ↦ -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 2)))
      atBot (𝓝 (-(1 / Real.sqrt 2))) := by
    have hden : Tendsto (fun χ : ℝ ↦ Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 2)
        atBot (𝓝 (Real.sqrt 2 * (0 + 1) ^ 2)) :=
      (tendsto_const_nhds (x := Real.sqrt 2)).mul
        ((tendsto_exp_sqrt2_half_atBot.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
    simpa [mul_one, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)).neg
  have htop : Tendsto
      (fun χ : ℝ ↦ -(1 / (Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 2)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun χ : ℝ ↦ Real.sqrt 2 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 2)
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_exp_sqrt2_half_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).neg
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_barkleyAntideriv1 hint hbot htop]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]; ring

/-- Second exact asymptotic improper integral on $\mathbb{R}$, yielding $1/(3\sqrt{2})$. -/
theorem integral_barkleyAsymp2_eq :
    (1 / 2) *
      ∫ χ : ℝ, Real.exp (-(3 * Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4 =
      1 / (3 * Real.sqrt 2) := by
  have hint_phi : Integrable (fun χ : ℝ ↦
      Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ ^ 2) :=
    integrable_exp_mul_deriv_barkleyPhi_sq (θ := Real.sqrt 2 / 2) (by
      rw [abs_of_pos (by positivity)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have hint : Integrable (fun χ : ℝ ↦
      Real.exp (-(3 * Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4) := by
    rw [asymp2_integrand_eq]; exact hint_phi.const_mul 2
  have hbot : Tendsto
      (fun χ : ℝ ↦ -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 3)))
      atBot (𝓝 (-(Real.sqrt 2 / 3))) := by
    have hden : Tendsto (fun χ : ℝ ↦ 3 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 3)
        atBot (𝓝 (3 * (0 + 1) ^ 3)) :=
      (tendsto_const_nhds (x := (3 : ℝ))).mul
        ((tendsto_exp_sqrt2_half_atBot.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 3)
    simpa [mul_one, one_pow] using
      ((tendsto_const_nhds (x := Real.sqrt 2)).div hden (by positivity)).neg
  have htop : Tendsto
      (fun χ : ℝ ↦ -(Real.sqrt 2 / (3 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 3)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun χ : ℝ ↦ 3 * (Real.exp (Real.sqrt 2 / 2 * χ) + 1) ^ 3)
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_exp_sqrt2_half_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    simpa using ((tendsto_const_nhds (x := Real.sqrt 2)).div_atTop hden).neg
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_barkleyAntideriv2 hint hbot htop]
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [zero_sub, neg_neg, eq_div_iff (by positivity)]
  calc (1 / 2) * (Real.sqrt 2 / 3) * (3 * Real.sqrt 2) = Real.sqrt 2 ^ 2 / 2 := by ring
    _ = 1 := by rw [hs2sq]; norm_num

/-- Exact asymptotic $\phi'^2$ integral on $\mathbb{R}$:
$\int_{\mathbb{R}} e^{-(\sqrt{2}/2)\chi} \phi'(\chi)^2 \, d\chi = \frac{1}{3\sqrt{2}}$. -/
theorem integral_exp_mul_deriv_barkleyPhi_sq :
    (∫ χ : ℝ, Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ ^ 2) =
      1 / (3 * Real.sqrt 2) := by
  have hcongr : (fun χ : ℝ ↦ Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ ^ 2) =
      fun χ : ℝ ↦ (1 / 2) * (Real.exp (-(3 * Real.sqrt 2 / 2) * χ) /
        (1 + Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 4) := by
    ext χ; rw [congrFun asymp2_integrand_eq χ]; ring
  rw [hcongr, integral_const_mul, integral_barkleyAsymp2_eq]

private lemma integral_exp_mul_deriv_barkleyPhi_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (∫ χ : ℝ, Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) =
      1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  let F : ℝ → ℝ := fun χ ↦
    (1 / (k : ℝ)) * barkleyPhi χ ^ k - (1 / ((k : ℝ) + 1)) * barkleyPhi χ ^ (k + 1)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ χ : ℝ, HasDerivAt F
      (Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) χ := fun χ ↦ by
    have hp : HasDerivAt barkleyPhi (deriv barkleyPhi χ) χ :=
      (hasDerivAt_barkleyPhi χ).congr_deriv (deriv_barkleyPhi χ).symm
    refine (((hp.pow k).const_mul (1 / (k : ℝ))).sub
      ((hp.pow (k + 1)).const_mul (1 / ((k : ℝ) + 1)))).congr_deriv ?_
    have hpow_k : barkleyPhi χ ^ k = barkleyPhi χ * barkleyPhi χ ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    calc (1 / (k : ℝ)) * (↑k * barkleyPhi χ ^ (k - 1) * deriv barkleyPhi χ) -
          (1 / ((k : ℝ) + 1)) * (↑(k + 1) * barkleyPhi χ ^ (k + 1 - 1) * deriv barkleyPhi χ)
        = (barkleyPhi χ ^ (k - 1) - barkleyPhi χ ^ k) * deriv barkleyPhi χ := by
          rw [Nat.add_sub_cancel]; push_cast; field_simp [hk_ne, hk1_ne]
      _ = (1 - barkleyPhi χ) * barkleyPhi χ ^ (k - 1) * deriv barkleyPhi χ := by
          rw [hpow_k]; ring
      _ = Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k := by
          rw [one_sub_barkleyPhi, hpow_k]; ring
  have hint : Integrable (fun χ : ℝ ↦
      Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) :=
    integrable_exp_mul_deriv_barkleyPhi_mul_pow
      (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
      (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) hk
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun χ ↦ (1 / (k : ℝ)) * barkleyPhi χ ^ k) atBot (𝓝 0) := by
      simpa [zero_pow (by omega : k ≠ 0)] using
        (tendsto_const_nhds (x := 1 / (k : ℝ))).mul (tendsto_barkleyPhi_atBot.pow k)
    have h2 : Tendsto (fun χ ↦ (1 / ((k : ℝ) + 1)) * barkleyPhi χ ^ (k + 1)) atBot (𝓝 0) := by
      simpa [zero_pow (by omega : k + 1 ≠ 0)] using
        (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1))).mul (tendsto_barkleyPhi_atBot.pow (k + 1))
    simpa [F] using h1.sub h2
  have htop : Tendsto F atTop (𝓝 (1 / ((k : ℝ) * ((k : ℝ) + 1)))) := by
    have h1 : Tendsto (fun χ ↦ (1 / (k : ℝ)) * barkleyPhi χ ^ k) atTop (𝓝 (1 / (k : ℝ))) := by
      simpa using (tendsto_const_nhds (x := 1 / (k : ℝ))).mul (tendsto_barkleyPhi_atTop.pow k)
    have h2 : Tendsto (fun χ ↦ (1 / ((k : ℝ) + 1)) * barkleyPhi χ ^ (k + 1)) atTop
        (𝓝 (1 / ((k : ℝ) + 1))) := by
      simpa using
        (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1))).mul (tendsto_barkleyPhi_atTop.pow (k + 1))
    have hsub := h1.sub h2
    rwa [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by
      field_simp [hk_ne, hk1_ne]; ring] at hsub
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_zero]

/-- Exact asymptotic first logistic moment integral:
$\int_{\mathbb{R}} e^{-(\sqrt{2}/2)\chi} \phi'(\chi) \phi(\chi) \, d\chi = \frac{1}{2}$. -/
theorem integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi :
    (∫ χ : ℝ, Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ) =
      1 / 2 := by
  simpa using (integral_exp_mul_deriv_barkleyPhi_mul_pow (k := 1) le_rfl).trans (by norm_num)

/-- Exact asymptotic quadratic logistic moment integral:
$\int_{\mathbb{R}} e^{-(\sqrt{2}/2)\chi} \phi'(\chi) \phi(\chi)^2 \, d\chi = \frac{1}{6}$. -/
theorem integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi_sq :
    (∫ χ : ℝ, Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ 2) =
      1 / 6 := by
  simpa using (integral_exp_mul_deriv_barkleyPhi_mul_pow (k := 2) (by omega)).trans (by norm_num)

/-- Exact asymptotic cubic logistic moment integral:
$\int_{\mathbb{R}} e^{-(\sqrt{2}/2)\chi} \phi'(\chi) \phi(\chi)^3 \, d\chi = \frac{1}{12}$. -/
theorem integral_exp_mul_deriv_barkleyPhi_mul_barkleyPhi_cube :
    (∫ χ : ℝ, Real.exp (-(Real.sqrt 2 / 2) * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ 3) =
      1 / 12 := by
  simpa using (integral_exp_mul_deriv_barkleyPhi_mul_pow (k := 3) (by omega)).trans (by norm_num)

/-! ### 2. Rescaled Melnikov Integrals and Erratum 2 Witness -/

/-- Rescaled front $\mu$-Melnikov integral $\widehat{M}_f(r)$. -/
noncomputable def barkleyMhatF (r : ℝ) : ℝ :=
  (barkleyD0 r ^ 2 / (barkleyQfPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovAF r

theorem barkleyMhatF_def (r : ℝ) :
    barkleyMhatF r =
      (barkleyD0 r ^ 2 / (barkleyQfPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovAF r := by rfl

/-- Rescaled front $D$-Melnikov integral $M_f(r)$. -/
noncomputable def barkleyMf (r : ℝ) : ℝ :=
  (barkleyD0 r ^ 2 / (barkleyQfPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovBF r

theorem barkleyMf_def (r : ℝ) :
    barkleyMf r =
      (barkleyD0 r ^ 2 / (barkleyQfPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovBF r := by rfl

/-- Rescaled back $\mu$-Melnikov integral $\widehat{M}_b(r)$. -/
noncomputable def barkleyMhatB (r : ℝ) : ℝ :=
  (barkleyD0 r ^ 2 / (barkleyQbPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovAB r

theorem barkleyMhatB_def (r : ℝ) :
    barkleyMhatB r =
      (barkleyD0 r ^ 2 / (barkleyQbPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovAB r := by rfl

/-- Rescaled back $D$-Melnikov integral $M_b(r)$. -/
noncomputable def barkleyMb (r : ℝ) : ℝ :=
  (barkleyD0 r ^ 2 / (barkleyQbPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovBB r

theorem barkleyMb_def (r : ℝ) :
    barkleyMb r =
      (barkleyD0 r ^ 2 / (barkleyQbPlus r ^ 2 * (r + 1 / 10))) * barkleyMelnikovBB r := by rfl

/-- Literal printed expression for $\widehat{M}_b(r)$ in Section 3.1 of the paper. -/
noncomputable def barkleyMhatBLiteral (r : ℝ) : ℝ :=
  -(barkleyQbPlus r * Real.sqrt 2 * (barkleyQbPlus r - 2 * barkleyQbMinus r)) /
      (2 * (barkleyMu0 r + barkleyUb r)) *
    ∫ χ : ℝ,
      Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
        deriv barkleyPhi χ ^ 2

theorem barkleyMhatBLiteral_def (r : ℝ) :
    barkleyMhatBLiteral r =
      -(barkleyQbPlus r * Real.sqrt 2 * (barkleyQbPlus r - 2 * barkleyQbMinus r)) /
          (2 * (barkleyMu0 r + barkleyUb r)) *
        ∫ χ : ℝ,
          Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
            deriv barkleyPhi χ ^ 2 := by rfl

private lemma qfPlus_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < barkleyQfPlus r :=
  lt_trans zero_lt_one (lt_trans (barkleyQbPlus_bounds hr).1 (barkleyQbPlus_bounds hr).2.1)

private lemma qbPlus_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < barkleyQbPlus r :=
  lt_trans zero_lt_one (barkleyQbPlus_bounds hr).1

/-- Rescaled front $\mu$-Melnikov identity. -/
theorem fastMelnikovMu_barkleyQfProfile_eq_rescaled {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQfProfile r (barkleyD0 r)) =
      (barkleyQfPlus r ^ 2 * (r + 1 / 10) / barkleyD0 r ^ 2) * barkleyMhatF r := by
  rw [fastMelnikovMu_barkleyQfProfile_eq, barkleyMhatF_def]
  field_simp [(barkleyD0_pos hr).2.ne', (qfPlus_pos hr).ne', (by linarith : r + 1 / 10 ≠ 0)]

/-- Rescaled front $D$-Melnikov identity. -/
theorem fastMelnikovD_barkleyQfProfile_eq_rescaled {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQfProfile r (barkleyD0 r)) =
      (barkleyQfPlus r ^ 2 * (r + 1 / 10) / barkleyD0 r ^ 2) * barkleyMf r := by
  rw [fastMelnikovD_barkleyQfProfile_eq hr, barkleyMf_def]
  field_simp [(barkleyD0_pos hr).2.ne', (qfPlus_pos hr).ne', (by linarith : r + 1 / 10 ≠ 0)]

/-- Rescaled back $\mu$-Melnikov identity. -/
theorem fastMelnikovMu_barkleyQbProfile_eq_rescaled {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQbProfile r (barkleyD0 r)) =
      (barkleyQbPlus r ^ 2 * (r + 1 / 10) / barkleyD0 r ^ 2) * barkleyMhatB r := by
  rw [fastMelnikovMu_barkleyQbProfile_eq, barkleyMhatB_def]
  field_simp [(barkleyD0_pos hr).2.ne', (qbPlus_pos hr).ne', (by linarith : r + 1 / 10 ≠ 0)]

/-- Rescaled back $D$-Melnikov identity. -/
theorem fastMelnikovD_barkleyQbProfile_eq_rescaled {r : ℝ} (hr : 2 / 3 < r) :
    PaperLib.Dynamics.fastMelnikovDir
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQbProfile r (barkleyD0 r)) =
      (barkleyQbPlus r ^ 2 * (r + 1 / 10) / barkleyD0 r ^ 2) * barkleyMb r := by
  rw [fastMelnikovD_barkleyQbProfile_eq hr, barkleyMb_def]
  field_simp [(barkleyD0_pos hr).2.ne', (qbPlus_pos hr).ne', (by linarith : r + 1 / 10 ≠ 0)]

private lemma barkleySfProfile_eq_deriv_barkleyPhi (r D ξ : ℝ) :
    barkleySfProfile r D ξ =
      barkleyQfPlus r * (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D)) *
        deriv barkleyPhi (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) := by
  rw [barkleySfProfile_eq_logistic, barkleyQfProfile_def, deriv_barkleyPhi]; ring

private lemma barkleySbProfile_eq_deriv_barkleyPhi (r D ξ : ℝ) :
    barkleySbProfile r D ξ =
      barkleyQbPlus r * (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D)) *
        deriv barkleyPhi (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / D) * ξ) := by
  rw [barkleySbProfile_eq_logistic, barkleyQbProfile_def, deriv_barkleyPhi]; ring

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le),
    show (a / b) * (b / a) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]

private lemma div_mul_sqrt_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) * Real.sqrt (b / a) = Real.sqrt (a / b) := by
  calc (a / b) * Real.sqrt (b / a)
      = Real.sqrt (a / b) ^ 2 * Real.sqrt (b / a) := by
        rw [Real.sq_sqrt (div_nonneg ha.le hb.le)]
    _ = Real.sqrt (a / b) * (Real.sqrt (b / a) * Real.sqrt (a / b)) := by ring
    _ = Real.sqrt (a / b) := by rw [sqrt_div_mul_sqrt_div hb ha, mul_one]

private lemma sqrt_two_mul_D_mul_r10' {r : ℝ} (hr : 2 / 3 < r) :
    (1 / 2) * Real.sqrt (2 * barkleyD0 r * (r + 1 / 10)) =
      barkleyD0 r * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r)) := by
  set D₀ := barkleyD0 r
  have hD₀ : 0 < D₀ := (barkleyD0_pos hr).2
  have hr10 : 0 < r + 1 / 10 := by linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10))),
    ← Real.sqrt_sq (by positivity :
      0 ≤ D₀ * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / D₀)))]
  congr 1
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ 2 * D₀ * (r + 1 / 10))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 := Real.sq_sqrt (div_nonneg hr10.le hD₀.le)
  calc ((1 / 2) * Real.sqrt (2 * D₀ * (r + 1 / 10))) ^ 2
      = (1 / 4) * Real.sqrt (2 * D₀ * (r + 1 / 10)) ^ 2 := by ring
    _ = (D₀ ^ 2 / 4) * 2 * ((r + 1 / 10) / D₀) := by rw [h1]; field_simp [hD₀.ne']
    _ = (D₀ ^ 2 / 4) * Real.sqrt 2 ^ 2 * Real.sqrt ((r + 1 / 10) / D₀) ^ 2 := by rw [h2, h3]
    _ = (D₀ * (Real.sqrt 2 / 2 * Real.sqrt ((r + 1 / 10) / D₀))) ^ 2 := by ring

private lemma front_damping_eq {r : ℝ} (hr : 2 / 3 < r) :
    (barkleyMu0 r + 2) / barkleyD0 r =
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        (barkleyQfPlus r - 2 * barkleyQfMinus r) := by
  have hm := (barkleyMu0_matching_identities hr).1
  rw [sqrt_two_mul_D_mul_r10' hr] at hm
  rw [show barkleyMu0 r + 2 = 2 + barkleyMu0 r by ring, hm]
  field_simp [(barkleyD0_pos hr).2.ne']

private lemma back_damping_eq {r : ℝ} (hr : 2 / 3 < r) :
    (barkleyMu0 r + barkleyUb r) / barkleyD0 r =
      -((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r)) *
        (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
  have hm := (barkleyMu0_matching_identities hr).2
  have hs := sqrt_two_mul_D_mul_r10' hr
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  have h1 : barkleyMu0 r + barkleyUb r =
      barkleyD0 r * (-((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r)) *
        (barkleyQbPlus r - 2 * barkleyQbMinus r)) := by
    linarith [congrArg (· * (barkleyQbPlus r - 2 * barkleyQbMinus r)) hs]
  rw [h1, mul_div_cancel_left₀ _ hD₀]

private lemma thetaF_bounds {r : ℝ} (hr : 2 / 3 < r) :
    0 < Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) ∧
    Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) < Real.sqrt 2 / 2 := by
  have hqf := qfPlus_pos hr
  have hqm_pos : 0 < barkleyQfMinus r := by
    have hlt : Real.sqrt (r / (r + 1 / 10)) < 1 :=
      lt_of_lt_of_eq (Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith))) Real.sqrt_one
    rw [barkleyQfMinus_def]; linarith
  have hqf_diff : 0 < barkleyQfPlus r - 2 * barkleyQfMinus r := by
    have hgt : 2 / 3 < Real.sqrt (r / (r + 1 / 10)) := by
      rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ (by linarith)]; linarith)
    rw [barkleyQfPlus_def, barkleyQfMinus_def]; linarith
  have h1 : 0 < 1 / 2 - barkleyQfMinus r / barkleyQfPlus r := by
    rw [show 1 / 2 - barkleyQfMinus r / barkleyQfPlus r =
      (barkleyQfPlus r - 2 * barkleyQfMinus r) / (2 * barkleyQfPlus r) by field_simp [hqf.ne']]
    positivity
  have h2 : 1 / 2 - barkleyQfMinus r / barkleyQfPlus r < 1 / 2 := by
    linarith [div_pos hqm_pos hqf]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  exact ⟨mul_pos hs2 h1, by nlinarith⟩

private lemma thetaB_bounds {r : ℝ} (hr : 2 / 3 < r) :
    -(Real.sqrt 2 / 2) < Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) ∧
    Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) < Real.sqrt 2 / 2 := by
  have hqb_gt : 1 < barkleyQbPlus r := (barkleyQbPlus_bounds hr).1
  have hqb_lt : barkleyQbPlus r < 2 :=
    lt_trans (barkleyQbPlus_bounds hr).2.1 (barkleyQbPlus_bounds hr).2.2
  have hsum : barkleyQbPlus r + barkleyQbMinus r = 2 := by
    rw [barkleyQbPlus_def, barkleyQbMinus_def]; ring
  have hqm_pos : 0 < barkleyQbMinus r := by linarith
  have h1 : -(1 / 2 : ℝ) < 1 / 2 - barkleyQbMinus r / barkleyQbPlus r := by
    linarith [(div_lt_one (by linarith : 0 < barkleyQbPlus r)).mpr (by linarith)]
  have h2 : 1 / 2 - barkleyQbMinus r / barkleyQbPlus r < 1 / 2 := by
    linarith [div_pos hqm_pos (by linarith : 0 < barkleyQbPlus r)]
  have hs2 : 0 < Real.sqrt 2 := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

private lemma front_damping_mul_inv_scale {r : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    -((barkleyMu0 r + 2) / barkleyD0 r) * ξ =
      -Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) *
        (barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * ξ) := by
  have hrad : Real.sqrt ((r + 1 / 10) / barkleyD0 r) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2)).ne'
  rw [front_damping_eq hr]; field_simp [(qfPlus_pos hr).ne', hrad]

private lemma back_damping_mul_inv_scale {r : ℝ} (hr : 2 / 3 < r) (ξ : ℝ) :
    -((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ =
      -Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) *
        (-barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * ξ) := by
  have hrad : Real.sqrt ((r + 1 / 10) / barkleyD0 r) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2)).ne'
  rw [back_damping_eq hr]; field_simp [(qbPlus_pos hr).ne', hrad]

private lemma exp_deriv_barkleyPhi_sq_comp_mul {θ A ω : ℝ} (hω : ω ≠ 0) :
    (∫ ξ : ℝ, Real.exp (-(θ * ω) * ξ) * ((A * ω) * deriv barkleyPhi (ω * ξ)) ^ 2) =
      A ^ 2 * |ω| * ∫ χ : ℝ, Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2 := by
  have hpt : (fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) * ((A * ω) * deriv barkleyPhi (ω * ξ)) ^ 2) =
      fun ξ : ℝ ↦ (A * ω) ^ 2 * (Real.exp (-θ * (ω * ξ)) * deriv barkleyPhi (ω * ξ) ^ 2) := by
    ext ξ; rw [show -(θ * ω) * ξ = -θ * (ω * ξ) by ring]; ring
  rw [hpt, integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left
    (fun χ ↦ Real.exp (-θ * χ) * deriv barkleyPhi χ ^ 2) ω, smul_eq_mul, abs_inv]
  have hωa : |ω| ≠ 0 := abs_ne_zero.mpr hω
  rw [mul_pow, ← sq_abs ω]; field_simp [hωa]

private lemma exp_deriv_barkleyPhi_mul_pow_comp_mul (θ : ℝ) {A ω : ℝ} (hω : ω ≠ 0)
    (hθ_gt : -(Real.sqrt 2 / 2) < θ) (hθ_lt : θ < Real.sqrt 2) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
      ((A * ω) * deriv barkleyPhi (ω * ξ)) * (A * barkleyPhi (ω * ξ)) ^ k) ∧
    (∫ ξ : ℝ, Real.exp (-(θ * ω) * ξ) *
      ((A * ω) * deriv barkleyPhi (ω * ξ)) * (A * barkleyPhi (ω * ξ)) ^ k) =
      (A ^ (k + 1) * (ω * |ω|⁻¹)) *
        ∫ χ : ℝ, Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k := by
  have hint_chi := integrable_exp_mul_deriv_barkleyPhi_mul_pow hθ_gt hθ_lt hk
  have hpt : (fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
        ((A * ω) * deriv barkleyPhi (ω * ξ)) * (A * barkleyPhi (ω * ξ)) ^ k) =
      fun ξ : ℝ ↦ (A ^ (k + 1) * ω) *
        (Real.exp (-θ * (ω * ξ)) * deriv barkleyPhi (ω * ξ) * barkleyPhi (ω * ξ) ^ k) := by
    ext ξ; rw [show -(θ * ω) * ξ = -θ * (ω * ξ) by ring, mul_pow, pow_succ']; ring
  rw [hpt]
  refine ⟨((MeasureTheory.integrable_comp_mul_left_iff _ hω).mpr hint_chi).const_mul _, ?_⟩
  rw [integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left
    (fun χ ↦ Real.exp (-θ * χ) * deriv barkleyPhi χ * barkleyPhi χ ^ k) ω, smul_eq_mul, abs_inv]
  ring

private lemma front_sq_integral_eq_chi {r : ℝ} (hr : 2 / 3 < r) :
    (∫ ξ : ℝ, Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) =
      barkleyQfPlus r ^ 3 * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  set ω := barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r)
  set θ := Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r)
  have hω : 0 < ω :=
    mul_pos (qfPlus_pos hr) (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2))
  have hpt : (fun ξ : ℝ ↦ Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ ^ 2) =
      fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
        ((barkleyQfPlus r * ω) * deriv barkleyPhi (ω * ξ)) ^ 2 := by
    ext ξ; rw [front_damping_mul_inv_scale hr ξ, barkleySfProfile_eq_deriv_barkleyPhi]
    dsimp [θ, ω]; ring_nf
  rw [hpt, exp_deriv_barkleyPhi_sq_comp_mul hω.ne', abs_of_pos hω]
  simp only [neg_mul]; dsimp [θ, ω]; ring

private lemma front_deriv_pow_integrable_and_eq {r : ℝ} (hr : 2 / 3 < r) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ * barkleyQfProfile r (barkleyD0 r) ξ ^ k) ∧
    (∫ ξ : ℝ, Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ * barkleyQfProfile r (barkleyD0 r) ξ ^ k) =
      barkleyQfPlus r ^ (k + 1) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ k := by
  set ω := barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r)
  set θ := Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r)
  have hω : 0 < ω :=
    mul_pos (qfPlus_pos hr) (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2))
  have hθ := thetaF_bounds hr
  have hpt : (fun ξ : ℝ ↦ Real.exp (-((barkleyMu0 r + 2) / barkleyD0 r) * ξ) *
        barkleySfProfile r (barkleyD0 r) ξ * barkleyQfProfile r (barkleyD0 r) ξ ^ k) =
      fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
        ((barkleyQfPlus r * ω) * deriv barkleyPhi (ω * ξ)) *
        (barkleyQfPlus r * barkleyPhi (ω * ξ)) ^ k := by
    ext ξ; rw [front_damping_mul_inv_scale hr ξ, barkleySfProfile_eq_deriv_barkleyPhi,
      barkleyQfProfile_def]
    dsimp [θ, ω]; ring_nf
  rw [hpt]
  obtain ⟨hint, heq⟩ := exp_deriv_barkleyPhi_mul_pow_comp_mul θ (A := barkleyQfPlus r) hω.ne'
    (by dsimp [θ]; linarith [hθ.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
    (by dsimp [θ]; linarith [hθ.2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) hk
  refine ⟨hint, ?_⟩
  rw [heq, abs_of_pos hω, mul_inv_cancel₀ hω.ne', mul_one]
  simp only [neg_mul]; rfl

private lemma back_sq_integral_eq_chi {r : ℝ} (hr : 2 / 3 < r) :
    (∫ ξ : ℝ, Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) =
      barkleyQbPlus r ^ 3 * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  set ω := -barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r)
  set θ := Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r)
  have hω_neg : ω < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (qbPlus_pos hr))
    (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2))
  have hpt : (fun ξ : ℝ ↦ Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ ^ 2) =
      fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
        ((barkleyQbPlus r * ω) * deriv barkleyPhi (ω * ξ)) ^ 2 := by
    ext ξ; rw [back_damping_mul_inv_scale hr ξ, barkleySbProfile_eq_deriv_barkleyPhi]
    dsimp [θ, ω]; ring_nf
  rw [hpt, exp_deriv_barkleyPhi_sq_comp_mul hω_neg.ne, abs_of_neg hω_neg]
  simp only [neg_mul]; dsimp [θ, ω]; ring

private lemma back_deriv_pow_integrable_and_eq {r : ℝ} (hr : 2 / 3 < r) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ξ : ℝ ↦
      Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ * barkleyQbProfile r (barkleyD0 r) ξ ^ k) ∧
    (∫ ξ : ℝ, Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ * barkleyQbProfile r (barkleyD0 r) ξ ^ k) =
      -barkleyQbPlus r ^ (k + 1) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ k := by
  set ω := -barkleyQbPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r)
  set θ := Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r)
  have hω_neg : ω < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (qbPlus_pos hr))
    (Real.sqrt_pos.mpr (div_pos (by linarith) (barkleyD0_pos hr).2))
  have hθ := thetaB_bounds hr
  have hpt : (fun ξ : ℝ ↦ Real.exp (-((barkleyMu0 r + barkleyUb r) / barkleyD0 r) * ξ) *
        barkleySbProfile r (barkleyD0 r) ξ * barkleyQbProfile r (barkleyD0 r) ξ ^ k) =
      fun ξ : ℝ ↦ Real.exp (-(θ * ω) * ξ) *
        ((barkleyQbPlus r * ω) * deriv barkleyPhi (ω * ξ)) *
        (barkleyQbPlus r * barkleyPhi (ω * ξ)) ^ k := by
    ext ξ; rw [back_damping_mul_inv_scale hr ξ, barkleySbProfile_eq_deriv_barkleyPhi,
      barkleyQbProfile_def]
    dsimp [θ, ω]; ring_nf
  rw [hpt]
  obtain ⟨hint, heq⟩ := exp_deriv_barkleyPhi_mul_pow_comp_mul θ (A := barkleyQbPlus r) hω_neg.ne
    hθ.1 (by dsimp [θ]; linarith [hθ.2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) hk
  refine ⟨hint, ?_⟩
  rw [heq, abs_of_neg hω_neg, inv_neg, mul_neg, mul_inv_cancel₀ hω_neg.ne]
  simp only [neg_mul]; ring

private lemma integral_pos_of_forall_pos {g : ℝ → ℝ} (hg : Integrable g) (hpos : ∀ ξ, 0 < g ξ) :
    0 < ∫ ξ : ℝ, g ξ := by
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun ξ ↦ (hpos ξ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ (hpos ξ).le) hg, hsupp]; simp

private lemma rescaled_melnikovA_prefactor {r D₀ A : ℝ}
    (hD₀ : 0 < D₀) (hr10 : 0 < r + 1 / 10) (hA : 0 < A) :
    (D₀ ^ 2 / (A ^ 2 * (r + 1 / 10))) *
        (-(1 / D₀) * (A ^ 3 * Real.sqrt ((r + 1 / 10) / D₀))) =
      -A * Real.sqrt (D₀ / (r + 1 / 10)) := by
  calc _ = -A * ((D₀ / (r + 1 / 10)) * Real.sqrt ((r + 1 / 10) / D₀)) := by
        field_simp [hD₀.ne', hA.ne', hr10.ne']
    _ = -A * Real.sqrt (D₀ / (r + 1 / 10)) := by rw [div_mul_sqrt_inv hD₀ hr10]

private lemma sqrt_div_eq_of_damping {R D₀ a Δ : ℝ} (hD₀ : 0 < D₀) (hR : 0 < R) (ha : a ≠ 0)
    (hd : a / D₀ = (Real.sqrt 2 / 2) * Real.sqrt (R / D₀) * Δ) :
    Real.sqrt (D₀ / R) = (D₀ * Real.sqrt 2 * Δ) / (2 * a) := by
  have ha1 : a = D₀ * ((Real.sqrt 2 / 2) * Real.sqrt (R / D₀) * Δ) := by
    rw [← hd, mul_div_cancel₀ _ hD₀.ne']
  rw [eq_div_iff (mul_ne_zero two_ne_zero ha), ha1]
  calc Real.sqrt (D₀ / R) * (2 * (D₀ * ((Real.sqrt 2 / 2) * Real.sqrt (R / D₀) * Δ)))
      = D₀ * Real.sqrt 2 * Δ * (Real.sqrt (R / D₀) * Real.sqrt (D₀ / R)) := by ring
    _ = _ := by rw [sqrt_div_mul_sqrt_div hR hD₀, mul_one]

/-- Exact rescaled `(R10)` integral formula for $\widehat{M}_f(r)$. -/
theorem barkleyMhatF_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMhatF r =
      -(barkleyQfPlus r * barkleyD0 r * Real.sqrt 2 *
          (barkleyQfPlus r - 2 * barkleyQfMinus r)) /
        (2 * (barkleyMu0 r + 2)) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  have hpref := rescaled_melnikovA_prefactor (r := r) (barkleyD0_pos hr).2
    (by linarith) (qfPlus_pos hr)
  have hsq := sqrt_div_eq_of_damping (barkleyD0_pos hr).2 (by linarith)
    (by linarith [(barkleyMu0_mem_Ioo hr).1] : barkleyMu0 r + 2 ≠ 0) (front_damping_eq hr)
  rw [barkleyMhatF_def, barkleyMelnikovAF_def, front_sq_integral_eq_chi hr,
    ← mul_assoc, ← mul_assoc, mul_assoc _ (-(1 / barkleyD0 r)), hpref, hsq]
  ring

/-- For every $r > 2/3$, $\widehat{M}_f(r) < 0$. -/
theorem barkleyMhatF_neg {r : ℝ} (hr : 2 / 3 < r) : barkleyMhatF r < 0 := by
  rw [barkleyMhatF_def]
  exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos (barkleyD0_pos hr).2)
    (mul_pos (sq_pos_of_pos (qfPlus_pos hr)) (by linarith))) (barkleyMelnikovAF_neg hr)

/-- Simplified IBP identity for $M_f(r)$ without $(\mu_0 + 2)$ or $D_0$. -/
theorem barkleyMf_eq_ibp {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMf r =
      (barkleyQfPlus r * Real.sqrt 2 * (barkleyQfPlus r - 2 * barkleyQfMinus r) / 4) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  have hD₀ : barkleyD0 r ≠ 0 := (barkleyD0_pos hr).2.ne'
  have hμ2 : barkleyMu0 r + 2 ≠ 0 := by linarith [(barkleyMu0_mem_Ioo hr).1]
  rw [barkleyMf_def, barkleyMelnikovBF_eq hr, ← mul_assoc,
    mul_comm _ (-((barkleyMu0 r + 2) / (2 * barkleyD0 r))), mul_assoc,
    ← barkleyMhatF_def, barkleyMhatF_eq hr]
  field_simp [hD₀, hμ2]; ring

private lemma barkleyFastPhi_expand (r q s u D μ : ℝ) (hD : D ≠ 0) :
    barkleyFastPhi r q s u D μ =
      ((μ + u) / D) * s + ((21 / 10 - u) / D) * q -
        (2 * (r + 1 / 10) / D) * q ^ 2 + ((r + 1 / 10) / D) * q ^ 3 := by
  rw [barkleyFastPhi_def, barkleyF_def]; field_simp [hD]; ring

private lemma melnikovD_four_term_split {r D₀ u μ : ℝ} (hD₀ : D₀ ≠ 0)
    {q s : ℝ → ℝ} (hode : ∀ ξ, deriv s ξ = barkleyFastPhi r (q ξ) (s ξ) u D₀ μ)
    (hint0 : Integrable (fun ξ ↦ Real.exp (-((μ + u) / D₀) * ξ) * s ξ ^ 2))
    (hint1 : Integrable (fun ξ ↦ Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 1))
    (hint2 : Integrable (fun ξ ↦ Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 2))
    (hint3 : Integrable (fun ξ ↦ Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 3)) :
    (∫ ξ : ℝ, Real.exp (-((μ + u) / D₀) * ξ) * s ξ * deriv s ξ) =
      ((μ + u) / D₀) * (∫ ξ : ℝ, Real.exp (-((μ + u) / D₀) * ξ) * s ξ ^ 2) +
      ((21 / 10 - u) / D₀) * (∫ ξ : ℝ, Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 1) -
      (2 * (r + 1 / 10) / D₀) * (∫ ξ : ℝ, Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 2) +
      ((r + 1 / 10) / D₀) * (∫ ξ : ℝ, Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 3) := by
  have hpt : (fun ξ : ℝ ↦ Real.exp (-((μ + u) / D₀) * ξ) * s ξ * deriv s ξ) =
      fun ξ : ℝ ↦ ((μ + u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ ^ 2) +
        ((21 / 10 - u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 1) -
        (2 * (r + 1 / 10) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 2) +
        ((r + 1 / 10) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 3) := by
    ext ξ; rw [hode ξ, barkleyFastPhi_expand _ _ _ _ _ _ hD₀]; ring
  have h0 := hint0.const_mul ((μ + u) / D₀)
  have h1 := hint1.const_mul ((21 / 10 - u) / D₀)
  have h2 := hint2.const_mul (2 * (r + 1 / 10) / D₀)
  have h3 := hint3.const_mul ((r + 1 / 10) / D₀)
  have h01 : Integrable (fun ξ ↦
      ((μ + u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ ^ 2) +
      ((21 / 10 - u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 1)) := h0.add h1
  have h012 : Integrable (fun ξ ↦
      ((μ + u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ ^ 2) +
      ((21 / 10 - u) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 1) -
      (2 * (r + 1 / 10) / D₀) * (Real.exp (-((μ + u) / D₀) * ξ) * s ξ * q ξ ^ 2)) := h01.sub h2
  rw [hpt, integral_add h012 h3, integral_sub h01 h2, integral_add h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

private lemma rescaled_melnikovD_combine {R D₀ A c u s0 σ J0 J1 J2 J3 : ℝ}
    (hD₀ : 0 < D₀) (hR : 0 < R) (hA : 0 < A) :
    (D₀ ^ 2 / (A ^ 2 * R)) * ((1 / D₀) *
      ((s0 * ((Real.sqrt 2 / 2) * Real.sqrt (R / D₀) * c)) *
          (A ^ 3 * Real.sqrt (R / D₀) * J0) +
        ((21 / 10 - u) / D₀) * (σ * A ^ (1 + 1) * J1) -
        (2 * R / D₀) * (σ * A ^ (2 + 1) * J2) +
        (R / D₀) * (σ * A ^ (3 + 1) * J3))) =
      s0 * (A / 2) * Real.sqrt 2 * c * J0 +
        σ * (((21 / 10 - u) / R) * J1 - 2 * A * J2 + A ^ 2 * J3) := by
  have hsq : Real.sqrt (R / D₀) ^ 2 = R / D₀ := Real.sq_sqrt (div_nonneg hR.le hD₀.le)
  calc _ = s0 * (A / 2) * Real.sqrt 2 * c * J0 * ((D₀ * Real.sqrt (R / D₀) ^ 2) / R) +
          σ * (((21 / 10 - u) / R) * J1 - 2 * A * J2 + A ^ 2 * J3) := by
        field_simp [hD₀.ne', hR.ne', hA.ne']; ring
    _ = _ := by rw [hsq, mul_div_cancel₀ _ hD₀.ne', div_self hR.ne', mul_one]

/-- Exact four-term `(R10)` integral formula for $M_f(r)$. -/
theorem barkleyMf_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMf r =
      (barkleyQfPlus r / 2) * Real.sqrt 2 * (barkleyQfPlus r - 2 * barkleyQfMinus r) *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ ^ 2) +
      (1 / 10) / (r + 1 / 10) *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ) -
      2 * barkleyQfPlus r *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ 2) +
      barkleyQfPlus r ^ 2 *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ 3) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hr10 : 0 < r + 1 / 10 := by linarith
  have hqf : 0 < barkleyQfPlus r := qfPlus_pos hr
  obtain ⟨hint1, heq1⟩ := front_deriv_pow_integrable_and_eq hr (k := 1) le_rfl
  obtain ⟨hint2, heq2⟩ := front_deriv_pow_integrable_and_eq hr (k := 2) (by omega)
  obtain ⟨hint3, heq3⟩ := front_deriv_pow_integrable_and_eq hr (k := 3) (by omega)
  have hsf_fun : deriv (barkleyQfProfile r (barkleyD0 r)) = barkleySfProfile r (barkleyD0 r) :=
    funext fun t ↦ (barkleySfProfile_def r (barkleyD0 r) t).symm
  have hode : ∀ ξ, deriv (barkleySfProfile r (barkleyD0 r)) ξ = barkleyFastPhi r
      (barkleyQfProfile r (barkleyD0 r) ξ) (barkleySfProfile r (barkleyD0 r) ξ)
      2 (barkleyD0 r) (barkleyMu0 r) := fun ξ ↦ by
    simpa only [← hsf_fun] using deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ
  have hsplit := melnikovD_four_term_split (r := r) (u := 2) (μ := barkleyMu0 r) hD₀.ne' hode
    (integrable_barkleyMelnikovAF_integrand hr) hint1 hint2 hint3
  rw [barkleyMf_def, barkleyMelnikovBF_def, hsplit, front_sq_integral_eq_chi hr, heq1, heq2, heq3,
    front_damping_eq hr]
  simp only [pow_one]
  set J0 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
    deriv barkleyPhi χ ^ 2
  set J1 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ
  set J2 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ ^ 2
  set J3 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ ^ 3
  calc _ = (barkleyD0 r ^ 2 / (barkleyQfPlus r ^ 2 * (r + 1 / 10))) * ((1 / barkleyD0 r) *
          ((1 * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
              (barkleyQfPlus r - 2 * barkleyQfMinus r))) *
              (barkleyQfPlus r ^ 3 * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * J0) +
            ((21 / 10 - 2) / barkleyD0 r) * (1 * barkleyQfPlus r ^ (1 + 1) * J1) -
            (2 * (r + 1 / 10) / barkleyD0 r) * (1 * barkleyQfPlus r ^ (2 + 1) * J2) +
            ((r + 1 / 10) / barkleyD0 r) * (1 * barkleyQfPlus r ^ (3 + 1) * J3))) := by ring
    _ = _ := rescaled_melnikovD_combine hD₀ hr10 hqf
    _ = _ := by norm_num; ring

/-- Exact rescaled integral formula for $\widehat{M}_b(r)$ valid for all $r > 2/3$. -/
theorem barkleyMhatB_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMhatB r =
      -barkleyQbPlus r * Real.sqrt (barkleyD0 r / (r + 1 / 10)) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  have hpref := rescaled_melnikovA_prefactor (r := r) (barkleyD0_pos hr).2
    (by linarith) (qbPlus_pos hr)
  rw [barkleyMhatB_def, barkleyMelnikovAB_def, back_sq_integral_eq_chi hr,
    ← mul_assoc, ← mul_assoc, mul_assoc _ (-(1 / barkleyD0 r)), hpref]

/-- Corrected quotient form of $\widehat{M}_b(r)$ (with numerator $D_0(r)$ and positive leading
sign) whenever $\mu_0(r) + u_b(r) \neq 0$. -/
theorem barkleyMhatB_eq_of_ne {r : ℝ} (hr : 2 / 3 < r) (hne : barkleyMu0 r + barkleyUb r ≠ 0) :
    barkleyMhatB r =
      (barkleyQbPlus r * barkleyD0 r * Real.sqrt 2 *
          (barkleyQbPlus r - 2 * barkleyQbMinus r)) /
        (2 * (barkleyMu0 r + barkleyUb r)) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  have hd : -(barkleyMu0 r + barkleyUb r) / barkleyD0 r =
      (Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        (barkleyQbPlus r - 2 * barkleyQbMinus r) := by
    rw [neg_div, back_damping_eq hr]; ring
  have hsq := sqrt_div_eq_of_damping (barkleyD0_pos hr).2 (by linarith) (neg_ne_zero.mpr hne) hd
  rw [barkleyMhatB_eq hr, hsq, mul_neg, div_neg]; ring

/-- For every $r > 2/3$, $\widehat{M}_b(r) < 0$. -/
theorem barkleyMhatB_neg {r : ℝ} (hr : 2 / 3 < r) : barkleyMhatB r < 0 := by
  rw [barkleyMhatB_def]
  exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos (barkleyD0_pos hr).2)
    (mul_pos (sq_pos_of_pos (qbPlus_pos hr)) (by linarith))) (barkleyMelnikovAB_neg hr)

/-- **Erratum 2 counterexample**: at $r = 7/10 > 2/3$, the literal printed formula
`barkleyMhatBLiteral (7 / 10)` is strictly positive, contradicting the paper's `< 0` claim. -/
theorem barkleyMhatBLiteral_seven_tenths_pos : 0 < barkleyMhatBLiteral (7 / 10) := by
  have hr : (2 / 3 : ℝ) < 7 / 10 := by norm_num
  have hμ_pos : 0 < barkleyMu0 (7 / 10) + barkleyUb (7 / 10) :=
    barkleyMu0_add_barkleyUb_pos_of_lt hr (by norm_num)
  have hqb_diff_neg : barkleyQbPlus (7 / 10) - 2 * barkleyQbMinus (7 / 10) < 0 := by
    have hD₀ : 0 < barkleyD0 (7 / 10) := (barkleyD0_pos hr).2
    have hquot : 0 < (barkleyMu0 (7 / 10) + barkleyUb (7 / 10)) / barkleyD0 (7 / 10) :=
      div_pos hμ_pos hD₀
    rw [back_damping_eq hr] at hquot
    have hfac : 0 < (Real.sqrt 2 / 2) * Real.sqrt ((7 / 10 + 1 / 10) / barkleyD0 (7 / 10)) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos (by norm_num) hD₀))
    nlinarith
  have hθ := thetaB_bounds hr
  have hint_chi : Integrable (fun χ : ℝ ↦
      Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus (7 / 10) / barkleyQbPlus (7 / 10)) * χ) *
        deriv barkleyPhi χ ^ 2) := by
    have habs : |Real.sqrt 2 * (1 / 2 - barkleyQbMinus (7 / 10) / barkleyQbPlus (7 / 10))| <
        Real.sqrt 2 :=
      abs_lt.mpr ⟨by linarith [hθ.1, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)],
        by linarith [hθ.2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩
    simpa only [neg_mul] using integrable_exp_mul_deriv_barkleyPhi_sq habs
  have hint_pos : 0 < ∫ χ : ℝ,
      Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus (7 / 10) / barkleyQbPlus (7 / 10)) * χ) *
        deriv barkleyPhi χ ^ 2 :=
    integral_pos_of_forall_pos hint_chi fun χ ↦
      mul_pos (Real.exp_pos _) (sq_pos_of_pos (deriv_barkleyPhi_pos χ))
  have hnum : 0 < -(barkleyQbPlus (7 / 10) * Real.sqrt 2 *
      (barkleyQbPlus (7 / 10) - 2 * barkleyQbMinus (7 / 10))) := by
    have : 0 < barkleyQbPlus (7 / 10) * Real.sqrt 2 := mul_pos (qbPlus_pos hr) (by positivity)
    nlinarith
  rw [barkleyMhatBLiteral_def]
  exact mul_pos (div_pos hnum (by linarith)) hint_pos

/-- Simplified IBP identity for $M_b(r)$ without $(\mu_0 + u_b)$ or $D_0$. -/
theorem barkleyMb_eq_ibp {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMb r =
      -(barkleyQbPlus r * Real.sqrt 2 * (barkleyQbPlus r - 2 * barkleyQbMinus r) / 4) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ ^ 2 := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hr10 : 0 < r + 1 / 10 := by linarith
  set I := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
    deriv barkleyPhi χ ^ 2
  rw [barkleyMb_def, barkleyMelnikovBB_eq hr, ← mul_assoc,
    mul_comm _ (-((barkleyMu0 r + barkleyUb r) / (2 * barkleyD0 r))), mul_assoc,
    ← barkleyMhatB_def, barkleyMhatB_eq hr,
    show -((barkleyMu0 r + barkleyUb r) / (2 * barkleyD0 r)) =
      -(1 / 2) * ((barkleyMu0 r + barkleyUb r) / barkleyD0 r) by ring,
    back_damping_eq hr]
  calc _ = -(barkleyQbPlus r * Real.sqrt 2 * (barkleyQbPlus r - 2 * barkleyQbMinus r) / 4) *
          (Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
            Real.sqrt (barkleyD0 r / (r + 1 / 10))) * I := by ring
    _ = _ := by rw [sqrt_div_mul_sqrt_div hr10 hD₀, mul_one]

/-- Exact four-term `(R10)` integral formula for $M_b(r)$. -/
theorem barkleyMb_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMb r =
      -(barkleyQbPlus r / 2) * Real.sqrt 2 * (barkleyQbPlus r - 2 * barkleyQbMinus r) *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ ^ 2) +
      (barkleyUb r - 21 / 10) / (r + 1 / 10) *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ) +
      2 * barkleyQbPlus r *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ 2) -
      barkleyQbPlus r ^ 2 *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
          deriv barkleyPhi χ * barkleyPhi χ ^ 3) := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hr10 : 0 < r + 1 / 10 := by linarith
  have hqb : 0 < barkleyQbPlus r := qbPlus_pos hr
  obtain ⟨hint1, heq1⟩ := back_deriv_pow_integrable_and_eq hr (k := 1) le_rfl
  obtain ⟨hint2, heq2⟩ := back_deriv_pow_integrable_and_eq hr (k := 2) (by omega)
  obtain ⟨hint3, heq3⟩ := back_deriv_pow_integrable_and_eq hr (k := 3) (by omega)
  have hsb_fun : deriv (barkleyQbProfile r (barkleyD0 r)) = barkleySbProfile r (barkleyD0 r) :=
    funext fun t ↦ (barkleySbProfile_def r (barkleyD0 r) t).symm
  have hode : ∀ ξ, deriv (barkleySbProfile r (barkleyD0 r)) ξ = barkleyFastPhi r
      (barkleyQbProfile r (barkleyD0 r) ξ) (barkleySbProfile r (barkleyD0 r) ξ)
      (barkleyUb r) (barkleyD0 r) (barkleyMu0 r) := fun ξ ↦ by
    simpa only [← hsb_fun] using deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ
  have hsplit := melnikovD_four_term_split (r := r) (u := barkleyUb r) (μ := barkleyMu0 r)
    hD₀.ne' hode (integrable_barkleyMelnikovAB_integrand hr) hint1 hint2 hint3
  rw [barkleyMb_def, barkleyMelnikovBB_def, hsplit, back_sq_integral_eq_chi hr, heq1, heq2, heq3,
    back_damping_eq hr]
  simp only [pow_one]
  set J0 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
    deriv barkleyPhi χ ^ 2
  set J1 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ
  set J2 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ ^ 2
  set J3 := ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQbMinus r / barkleyQbPlus r) * χ) *
    deriv barkleyPhi χ * barkleyPhi χ ^ 3
  calc _ = (barkleyD0 r ^ 2 / (barkleyQbPlus r ^ 2 * (r + 1 / 10))) * ((1 / barkleyD0 r) *
          (((-1) * ((Real.sqrt 2 / 2) * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
              (barkleyQbPlus r - 2 * barkleyQbMinus r))) *
              (barkleyQbPlus r ^ 3 * Real.sqrt ((r + 1 / 10) / barkleyD0 r) * J0) +
            ((21 / 10 - barkleyUb r) / barkleyD0 r) * ((-1) * barkleyQbPlus r ^ (1 + 1) * J1) -
            (2 * (r + 1 / 10) / barkleyD0 r) * ((-1) * barkleyQbPlus r ^ (2 + 1) * J2) +
            ((r + 1 / 10) / barkleyD0 r) * ((-1) * barkleyQbPlus r ^ (3 + 1) * J3))) := by ring
    _ = _ := rescaled_melnikovD_combine hD₀ hr10 hqb
    _ = _ := by ring

/-- Exact `(R11)` rescaled $\chi$-integral representation for $\widetilde{M}_f(r)$. -/
theorem barkleyMtildeF_eq_chi_integral {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMtildeF r =
      -barkleyQfPlus r * Real.sqrt ((r + 1 / 10) / barkleyD0 r) *
        (∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
          deriv barkleyPhi χ ^ 2) +
      ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r) * χ) *
        deriv barkleyPhi χ * barkleyPhi χ := by
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  set D₀ := barkleyD0 r
  set γf := (barkleyMu0 r + 2) / D₀
  obtain ⟨hint1, heq1⟩ := front_deriv_pow_integrable_and_eq hr (k := 1) le_rfl
  have hint0 := integrable_barkleyMelnikovAF_integrand hr
  have hrew : (fun ξ ↦ PaperLib.Dynamics.abelIntegratingFactor
        (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 D₀ (barkleyMu0 r))
        (barkleyQfProfile r D₀) ξ *
        deriv (barkleyQfProfile r D₀) ξ *
        deriv (fun u' ↦ barkleyFastPhi r (barkleyQfProfile r D₀ ξ)
          (deriv (barkleyQfProfile r D₀) ξ) u' D₀ (barkleyMu0 r)) 2) =
      fun ξ ↦ (1 / D₀) * (Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ ^ 2 -
        Real.exp (-γf * ξ) * barkleySfProfile r D₀ ξ * barkleyQfProfile r D₀ ξ ^ 1) := by
    ext ξ
    have hdu : deriv (fun u' ↦ barkleyFastPhi r (barkleyQfProfile r D₀ ξ)
        (deriv (barkleyQfProfile r D₀) ξ) u' D₀ (barkleyMu0 r)) 2 =
        (barkleySfProfile r D₀ ξ - barkleyQfProfile r D₀ ξ) / D₀ := by
      have heq : (fun u' ↦ barkleyFastPhi r (barkleyQfProfile r D₀ ξ)
            (deriv (barkleyQfProfile r D₀) ξ) u' D₀ (barkleyMu0 r)) =
          fun u' ↦ ((barkleySfProfile r D₀ ξ - barkleyQfProfile r D₀ ξ) / D₀) * u' +
            (barkleyMu0 r * barkleySfProfile r D₀ ξ -
              barkleyQfProfile r D₀ ξ * (r - 2 -
                (r + 1 / 10) * (barkleyQfProfile r D₀ ξ - 1) ^ 2)) / D₀ := by
        ext u'; rw [barkleyFastPhi_def, barkleyF_def, barkleySfProfile_def]; ring
      rw [heq]
      exact (((hasDerivAt_id 2).const_mul _).add_const _).congr_deriv (by ring) |>.deriv
    rw [abelIntegratingFactor_barkleyFastPhi, hdu, ← barkleySfProfile_def]
    dsimp [γf]; ring
  rw [barkleyMtildeF_def, PaperLib.Dynamics.fastMelnikovU_def,
    PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral,
    hrew, integral_const_mul, integral_sub hint0 hint1, front_sq_integral_eq_chi hr, heq1]
  simpa only [pow_one] using by field_simp [hD₀.ne', (qfPlus_pos hr).ne']; ring

/-! ### 3. Asymptotics and Nonvanishing (`H_2` and `H_3`) -/

private lemma tendsto_sqrt_r_div_r_add_atTop :
    Tendsto (fun r : ℝ ↦ Real.sqrt (r / (r + 1 / 10))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun r : ℝ ↦ 1 - (1 / 10) * (r + 1 / 10)⁻¹) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 / 10 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 10 : ℝ))))))
    rwa [mul_zero, sub_zero] at ht
  have harg : Tendsto (fun r : ℝ ↦ r / (r + 1 / 10)) atTop (𝓝 1) := by
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr10 : r + 1 / 10 ≠ 0 := by linarith
    field_simp [hr10]; ring
  simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp harg

private lemma tendsto_sqrt_back_rad_atTop :
    Tendsto (fun r : ℝ ↦ Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10))) atTop (𝓝 1) := by
  have hnum : Tendsto (fun r : ℝ ↦ (barkleyUb r - 21 / 10) * (r + 1 / 10)⁻¹) atTop (𝓝 0) := by
    have ht := (tendsto_barkleyUb_atTop.sub (tendsto_const_nhds (x := (21 / 10 : ℝ)))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 / 10 : ℝ)))))
    rwa [mul_zero] at ht
  have harg : Tendsto (fun r : ℝ ↦ (r + barkleyUb r - 2) / (r + 1 / 10)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hnum
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr10 : r + 1 / 10 ≠ 0 := by linarith
    field_simp [hr10]; ring
  simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp harg

/-- Asymptotic limit $\lim_{r \to +\infty} q_{f,+}(r) = 2$. -/
theorem tendsto_barkleyQfPlus_atTop : Tendsto barkleyQfPlus atTop (𝓝 2) := by
  rw [funext barkleyQfPlus_def]
  simpa [one_add_one_eq_two] using
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sqrt_r_div_r_add_atTop

/-- Asymptotic limit $\lim_{r \to +\infty} q_{f,-}(r) = 0$. -/
theorem tendsto_barkleyQfMinus_atTop : Tendsto barkleyQfMinus atTop (𝓝 0) := by
  rw [funext barkleyQfMinus_def]
  simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_sqrt_r_div_r_add_atTop

/-- Asymptotic limit $\lim_{r \to +\infty} q_{b,+}(r) = 2$. -/
theorem tendsto_barkleyQbPlus_atTop : Tendsto barkleyQbPlus atTop (𝓝 2) := by
  rw [funext barkleyQbPlus_def]
  simpa [one_add_one_eq_two] using
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sqrt_back_rad_atTop

/-- Asymptotic limit $\lim_{r \to +\infty} q_{b,-}(r) = 0$. -/
theorem tendsto_barkleyQbMinus_atTop : Tendsto barkleyQbMinus atTop (𝓝 0) := by
  rw [funext barkleyQbMinus_def]
  simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_sqrt_back_rad_atTop

private lemma tendsto_theta_of_limits {qp qm : ℝ → ℝ}
    (hqp : Tendsto qp atTop (𝓝 2)) (hqm : Tendsto qm atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ Real.sqrt 2 * (1 / 2 - qm r / qp r))
      atTop (𝓝 (Real.sqrt 2 / 2)) := by
  have hdiv : Tendsto (fun r ↦ qm r / qp r) atTop (𝓝 0) := by
    have ht := hqm.div hqp (by norm_num)
    rwa [zero_div] at ht
  have ht := (tendsto_const_nhds (x := Real.sqrt 2)).mul
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hdiv)
  rwa [sub_zero, mul_one_div] at ht

private lemma tendsto_integral_exp_mul_deriv_barkleyPhi_sq {θ : ℝ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 (Real.sqrt 2 / 2)))
    (hθ_bound : ∀ᶠ r in atTop, |θ r| ≤ Real.sqrt 2 / 2) :
    Tendsto (fun r : ℝ ↦ ∫ χ : ℝ, Real.exp (-θ r * χ) * deriv barkleyPhi χ ^ 2)
      atTop (𝓝 (1 / (3 * Real.sqrt 2))) := by
  rw [← integral_exp_mul_deriv_barkleyPhi_sq]
  let bound : ℝ → ℝ := fun χ ↦ (1 / 2) * Real.exp (-(Real.sqrt 2 / 2) * |χ|)
  have hbound_int : Integrable bound := by
    have hcont : Continuous bound :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
    refine integrable_of_exp_bounds (C := 1 / 2) (aNeg := Real.sqrt 2 / 2) (aPos := Real.sqrt 2 / 2)
      hcont (by positivity) (by positivity) (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_)
    · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le), abs_of_nonpos hχ]
      exact le_of_eq (by congr 2; ring)
    · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le), abs_of_pos hχ]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards with r
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_deriv_barkleyPhi.pow 2)).aestronglyMeasurable
  · filter_upwards [hθ_bound] with r hr_bd
    refine Eventually.of_forall fun χ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hs2 : Real.sqrt 2 ^ 2 / 4 = 1 / 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hexp_bd : Real.exp (-θ r * χ) ≤ Real.exp ((Real.sqrt 2 / 2) * |χ|) := by
      refine Real.exp_le_exp.mpr ?_
      calc -θ r * χ ≤ |-θ r * χ| := le_abs_self _
        _ = |θ r| * |χ| := by rw [abs_mul, abs_neg]
        _ ≤ (Real.sqrt 2 / 2) * |χ| := mul_le_mul_of_nonneg_right hr_bd (abs_nonneg χ)
    rcases le_total χ 0 with hχ | hχ
    · have hsq := pow_le_pow_left₀ (deriv_barkleyPhi_pos χ).le (deriv_barkleyPhi_le_exp_neg χ) 2
      calc Real.exp (-θ r * χ) * deriv barkleyPhi χ ^ 2
          ≤ Real.exp ((Real.sqrt 2 / 2) * |χ|) *
              ((Real.sqrt 2 / 2) * Real.exp ((Real.sqrt 2 / 2) * χ)) ^ 2 := by gcongr
        _ = (Real.sqrt 2 ^ 2 / 4) * (Real.exp ((Real.sqrt 2 / 2) * (-χ)) *
              Real.exp (((2 : ℕ) : ℝ) * ((Real.sqrt 2 / 2) * χ))) := by
            rw [abs_of_nonpos hχ, mul_pow, ← Real.exp_nat_mul]; ring
        _ = (1 / 2) * Real.exp (-(Real.sqrt 2 / 2) * |χ|) := by
            rw [hs2, ← Real.exp_add, abs_of_nonpos hχ]; congr 2; push_cast; ring
    · have hsq := pow_le_pow_left₀ (deriv_barkleyPhi_pos χ).le (deriv_barkleyPhi_le_exp_pos χ) 2
      calc Real.exp (-θ r * χ) * deriv barkleyPhi χ ^ 2
          ≤ Real.exp ((Real.sqrt 2 / 2) * |χ|) *
              ((Real.sqrt 2 / 2) * Real.exp (-(Real.sqrt 2 / 2) * χ)) ^ 2 := by gcongr
        _ = (Real.sqrt 2 ^ 2 / 4) * (Real.exp ((Real.sqrt 2 / 2) * χ) *
              Real.exp (((2 : ℕ) : ℝ) * (-(Real.sqrt 2 / 2) * χ))) := by
            rw [abs_of_nonneg hχ, mul_pow, ← Real.exp_nat_mul]; ring
        _ = (1 / 2) * Real.exp (-(Real.sqrt 2 / 2) * |χ|) := by
            rw [hs2, ← Real.exp_add, abs_of_nonneg hχ]; congr 2; push_cast; ring
  · refine Eventually.of_forall fun χ ↦ ?_
    exact ((Real.continuous_exp.tendsto _).comp (hθ.neg.mul (tendsto_const_nhds (x := χ)))).mul
      (tendsto_const_nhds (x := deriv barkleyPhi χ ^ 2))

private lemma tendsto_melnikovB_limit {qp qm M : ℝ → ℝ}
    (hqp : Tendsto qp atTop (𝓝 2)) (hqm : Tendsto qm atTop (𝓝 0))
    (hθ_bd : ∀ᶠ r in atTop, |Real.sqrt 2 * (1 / 2 - qm r / qp r)| ≤ Real.sqrt 2 / 2) (σ : ℝ)
    (hM : ∀ᶠ r in atTop, M r =
      σ * (qp r * Real.sqrt 2 * (qp r - 2 * qm r) / 4) *
        ∫ χ : ℝ, Real.exp (-Real.sqrt 2 * (1 / 2 - qm r / qp r) * χ) * deriv barkleyPhi χ ^ 2) :
    Tendsto M atTop (𝓝 (σ * (1 / 3))) := by
  let θ : ℝ → ℝ := fun r ↦ Real.sqrt 2 * (1 / 2 - qm r / qp r)
  have hint_lim := tendsto_integral_exp_mul_deriv_barkleyPhi_sq
    (tendsto_theta_of_limits hqp hqm) hθ_bd
  have hpref_lim : Tendsto (fun r ↦ σ * (qp r * Real.sqrt 2 * (qp r - 2 * qm r) / 4))
      atTop (𝓝 (σ * (2 * Real.sqrt 2 * (2 - 2 * 0) / 4))) :=
    (tendsto_const_nhds (x := σ)).mul
      (((hqp.mul (tendsto_const_nhds (x := Real.sqrt 2))).mul
        (hqp.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hqm))).div_const 4)
  have hprod := hpref_lim.mul hint_lim
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [show σ * (2 * Real.sqrt 2 * (2 - 2 * 0) / 4) * (1 / (3 * Real.sqrt 2)) = σ * (1 / 3) by
    field_simp [hs2]; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [hM] with r hr
  rw [hr]; congr 1; refine integral_congr_ae (Eventually.of_forall fun χ ↦ ?_)
  dsimp [θ]; congr 2; ring

/-- Asymptotic limit $\lim_{r \to +\infty} M_f(r) = 1/3$. -/
theorem tendsto_barkleyMf_atTop : Tendsto barkleyMf atTop (𝓝 (1 / 3)) := by
  simpa using tendsto_melnikovB_limit tendsto_barkleyQfPlus_atTop tendsto_barkleyQfMinus_atTop
    (by filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
        rw [abs_of_pos (thetaF_bounds hr).1]; exact (thetaF_bounds hr).2.le)
    1 (by filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
          rw [barkleyMf_eq_ibp hr]; ring)

/-- Asymptotic limit $\lim_{r \to +\infty} M_b(r) = -1/3$. -/
theorem tendsto_barkleyMb_atTop : Tendsto barkleyMb atTop (𝓝 (-(1 / 3))) := by
  simpa using tendsto_melnikovB_limit tendsto_barkleyQbPlus_atTop tendsto_barkleyQbMinus_atTop
    (by filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
        rw [abs_le]; exact ⟨(thetaB_bounds hr).1.le, (thetaB_bounds hr).2.le⟩)
    (-1) (by filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
             rw [barkleyMb_eq_ibp hr]; ring)

/-- **Rescaled slope-difference formula**: for every $r > 2/3$,
$\widehat{M}(r) = \frac{M_b(r)}{\widehat{M}_b(r)} - \frac{M_f(r)}{\widehat{M}_f(r)}$. -/
theorem barkley_hatM_eq_ratio_sub {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMhat r = barkleyMb r / barkleyMhatB r - barkleyMf r / barkleyMhatF r := by
  rw [barkleyMhat_def, barkleyMb_def, barkleyMhatB_def, barkleyMf_def, barkleyMhatF_def]
  field_simp [(barkleyD0_pos hr).2.ne', (by linarith : r + 1 / 10 ≠ 0),
    (qfPlus_pos hr).ne', (qbPlus_pos hr).ne',
    (barkleyMelnikovAF_neg hr).ne, (barkleyMelnikovAB_neg hr).ne]

/-- **Eventual nonvanishing of $\widehat{M}(r)$**: there exists $r_0 > 0$ such that
$\widehat{M}(r) \neq 0$ for all $r > r_0$. -/
theorem barkley_Mhat_eventually_ne_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r > r₀, barkleyMhat r ≠ 0 :=
  ⟨2 / 3, by norm_num, fun _ hr ↦ (barkleyMhat_pos hr).ne'⟩

/-- **Near-threshold double-twisted interval**: there exists $\beta > 2/3$ such that
$\widetilde{M}_f(r) > 0$ for all $r \in (2/3, \beta)$. -/
theorem exists_beta_barkleyMtildeF_pos :
    ∃ β : ℝ, 2 / 3 < β ∧ ∀ r ∈ Set.Ioo (2 / 3) β, 0 < barkleyMtildeF r :=
  ⟨253 / 350, by norm_num, fun _ hr ↦ (fastMelnikovU_barkleyQfProfile_pos_of_lt hr.1 hr.2).2⟩

private lemma tendsto_sqrt_div_D0_atTop {f : ℝ → ℝ} (hf : ∀ᶠ r in atTop, 1 ≤ f r) :
    Tendsto (fun r ↦ Real.sqrt (f r / barkleyD0 r)) atTop atTop := by
  have hD₀_inv : Tendsto (fun r ↦ (barkleyD0 r)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_barkleyD0_and_barkleyMu0.2.2.2, ?_⟩)
    filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
    exact (barkleyD0_pos hr).2
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_ hD₀_inv)
  filter_upwards [hf, eventually_gt_atTop (2 / 3 : ℝ)] with r hfr hr
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (barkleyD0_pos hr).2.le) hfr

/-- **Large-$r$ asymptotic behavior of $\widetilde{M}_f(r)$**:
$\lim_{r \to +\infty} \widetilde{M}_f(r) = -\infty$. -/
theorem tendsto_barkleyMtildeF_atTop : Tendsto barkleyMtildeF atTop atBot := by
  let θf : ℝ → ℝ := fun r ↦ Real.sqrt 2 * (1 / 2 - barkleyQfMinus r / barkleyQfPlus r)
  have hθf_lim := tendsto_theta_of_limits tendsto_barkleyQfPlus_atTop tendsto_barkleyQfMinus_atTop
  have hθf_bd : ∀ᶠ r in atTop, |θf r| ≤ Real.sqrt 2 / 2 := by
    filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
    rw [abs_of_pos (thetaF_bounds hr).1]; exact (thetaF_bounds hr).2.le
  have hint_lim := tendsto_integral_exp_mul_deriv_barkleyPhi_sq hθf_lim hθf_bd
  have hrad_atTop := tendsto_sqrt_div_D0_atTop (f := fun r ↦ r + 1 / 10)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr; linarith)
  have hrad2_atTop : Tendsto (fun r ↦ 2 * Real.sqrt (2 * r / barkleyD0 r)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos (tendsto_sqrt_div_D0_atTop (f := fun r ↦ 2 * r)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr; linarith))
  have hfac_lim : Tendsto (fun r ↦ 1 - 3 / (2 * Real.sqrt (2 * r / barkleyD0 r))) atTop (𝓝 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hrad2_atTop)
  have hcoef_lim : Tendsto (fun r ↦
      (1 - 3 / (2 * Real.sqrt (2 * r / barkleyD0 r))) * barkleyQfPlus r *
        ∫ χ : ℝ, Real.exp (-θf r * χ) * deriv barkleyPhi χ ^ 2)
      atTop (𝓝 (1 * 2 * (1 / (3 * Real.sqrt 2)))) :=
    (hfac_lim.mul tendsto_barkleyQfPlus_atTop).mul hint_lim
  have hpos_atTop := hcoef_lim.pos_mul_atTop (by positivity) hrad_atTop
  refine (tendsto_neg_atTop_atBot.comp hpos_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (2 / 3 : ℝ)] with r hr
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  rw [barkleyMtildeF_def, fastMelnikovU_barkleyQfProfile_eq hr, barkleyMelnikovAF_def,
    front_sq_integral_eq_chi hr]
  dsimp [θf]; field_simp [hD₀.ne', (qfPlus_pos hr).ne']

/-! ### 4. Slow Melnikov Nonvanishing and Gradient Linear Independence (`H_4`) -/

section
open PaperLib.Dynamics

/-- **Nonvanishing of slow-coupling Melnikov integrals**: for all
$r \in (2/3, 253/350) \cup (2, +\infty)$, both `PaperLib.Dynamics.fastMelnikovU` integrals along
the front and back profiles are nonzero. -/
theorem barkley_fastMelnikovU_ne_zero :
    ∀ r ∈ Set.Ioo (2 / 3) (253 / 350) ∪ Set.Ioi 2,
      fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        2 (barkleyD0 r, barkleyMu0 r) (barkleyQfProfile r (barkleyD0 r)) ≠ 0 ∧
      fastMelnikovU (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (barkleyQbProfile r (barkleyD0 r)) ≠ 0 := by
  rintro r (⟨hr1, hr2⟩ | hr2)
  · exact ⟨(fastMelnikovU_barkleyQfProfile_pos_of_lt hr1 hr2).1.ne',
      (fastMelnikovU_barkleyQbProfile_neg hr1).ne⟩
  · exact ⟨(fastMelnikovU_barkleyQfProfile_neg_of_gt_two (Set.mem_Ioi.mp hr2)).1.ne,
      (fastMelnikovU_barkleyQbProfile_neg (by linarith [Set.mem_Ioi.mp hr2])).ne⟩

/-- Parameter gradient $\nabla Q_f(r) = (\partial_D Q_f, \partial_\mu Q_f) \in \mathbb{R}^2$. -/
noncomputable def barkleyGradQf (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQfProfile r (barkleyD0 r)),
    fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQfProfile r (barkleyD0 r))]

theorem barkleyGradQf_def (r : ℝ) :
    barkleyGradQf r =
      !₂[fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
          2 (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQfProfile r (barkleyD0 r)),
        fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
          2 (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQfProfile r (barkleyD0 r))] := by rfl

@[simp, grind =]
theorem barkleyGradQf_zero (r : ℝ) :
    barkleyGradQf r 0 = fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQfProfile r (barkleyD0 r)) := by rfl

@[simp, grind =]
theorem barkleyGradQf_one (r : ℝ) :
    barkleyGradQf r 1 = fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      2 (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQfProfile r (barkleyD0 r)) := by rfl

/-- Parameter gradient $\nabla Q_b(r) = (\partial_D Q_b, \partial_\mu Q_b) \in \mathbb{R}^2$. -/
noncomputable def barkleyGradQb (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQbProfile r (barkleyD0 r)),
    fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQbProfile r (barkleyD0 r))]

theorem barkleyGradQb_def (r : ℝ) :
    barkleyGradQb r =
      !₂[fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
          (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQbProfile r (barkleyD0 r)),
        fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
          (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQbProfile r (barkleyD0 r))] := by
  rfl

@[simp, grind =]
theorem barkleyGradQb_zero (r : ℝ) :
    barkleyGradQb r 0 = fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (1, 0) (barkleyQbProfile r (barkleyD0 r)) := by rfl

@[simp, grind =]
theorem barkleyGradQb_one (r : ℝ) :
    barkleyGradQb r 1 = fastMelnikovDir (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (barkleyUb r) (barkleyD0 r, barkleyMu0 r) (0, 1) (barkleyQbProfile r (barkleyD0 r)) := by rfl

end

/-- Melnikov determinant factored via $\widehat{M}(r)$ for all $r > 2/3$. -/
theorem barkleyMelnikovDet_eq_barkleyMhat_mul {r : ℝ} (hr : 2 / 3 < r) :
    barkleyMelnikovDet r = barkleyMhat r * barkleyMelnikovAF r * barkleyMelnikovAB r := by
  rw [barkleyMhat_def, barkleyMelnikovDet_def]
  field_simp [(barkleyMelnikovAF_neg hr).ne, (barkleyMelnikovAB_neg hr).ne]

/-- **Linear independence of the parameter Melnikov gradients**: for every $r > 2/3$,
$\nabla Q_f(r)$ and $\nabla Q_b(r)$ are linearly independent in $\mathbb{R}^2$ and in particular
both are nonzero. -/
theorem linearIndependent_barkleyGradQ {r : ℝ} (hr : 2 / 3 < r) :
    LinearIndependent ℝ ![barkleyGradQf r, barkleyGradQb r] ∧
      barkleyGradQf r ≠ 0 ∧ barkleyGradQb r ≠ 0 := by
  have haf : barkleyMelnikovAF r ≠ 0 := (barkleyMelnikovAF_neg hr).ne
  have hab : barkleyMelnikovAB r ≠ 0 := (barkleyMelnikovAB_neg hr).ne
  have hdet : barkleyMelnikovDet r ≠ 0 := by
    rw [barkleyMelnikovDet_eq_barkleyMhat_mul hr]
    exact mul_ne_zero (mul_ne_zero (barkleyMhat_pos hr).ne' haf) hab
  have hqf0 := fastMelnikovD_barkleyQfProfile_eq hr
  have hqf1 := fastMelnikovMu_barkleyQfProfile_eq r
  have hqb0 := fastMelnikovD_barkleyQbProfile_eq hr
  have hqb1 := fastMelnikovMu_barkleyQbProfile_eq r
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_,
    fun h ↦ haf (by simpa [hqf1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h),
    fun h ↦ hab (by simpa [hqb1] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)⟩
  have h0 : c 0 * barkleyMelnikovBF r + c 1 * barkleyMelnikovBB r = 0 := by
    simpa [Fin.sum_univ_two, hqf0, hqb0] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have h1 : c 0 * barkleyMelnikovAF r + c 1 * barkleyMelnikovAB r = 0 := by
    simpa [Fin.sum_univ_two, hqf1, hqb1] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  have hdet_eq : barkleyMelnikovAF r * barkleyMelnikovBB r -
      barkleyMelnikovBF r * barkleyMelnikovAB r = barkleyMelnikovDet r := by
    rw [barkleyMelnikovDet_def]
  have hc0 : c 0 * barkleyMelnikovDet r = 0 := by
    rw [← hdet_eq]; linear_combination -(barkleyMelnikovAB r * h0) + barkleyMelnikovBB r * h1
  have hc1 : c 1 * barkleyMelnikovDet r = 0 := by
    rw [← hdet_eq]; linear_combination barkleyMelnikovAF r * h0 - barkleyMelnikovBF r * h1
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

end Papers.arxiv_2502_08349
