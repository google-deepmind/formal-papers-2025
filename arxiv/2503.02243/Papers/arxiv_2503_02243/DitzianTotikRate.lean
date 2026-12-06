module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.DitzianTotik

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ditzian-Totik Weighted Convergence Rate (Theorem 3.3)

This module formalizes Theorem 3.3 (lines 263-314 of `arXiv:2503.02243v1`), proving the
quantitative weighted convergence rate for the Boas-Buck-Durrmeyer operators
$\tilde{\mathcal{B}}_n$ in terms of the Ditzian-Totik modulus of smoothness
$\varpi_{\chi^\gamma}(f, \delta)$ via Hölder weight-integral estimates and Peetre's
$K$-functional, together with `erratum_theorem3_3_at_zero` witnessing why $0 < x$ is
mathematically necessary for $\gamma < 1$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.abs_boasBuckDurrmeyerOp_sub_le_ditzianTotikModulus`: weighted
  convergence rate $|\tilde{\mathcal{B}}_n(f; x) - f(x)| \le
  D\,\varpi_{\chi^\gamma}(f, \chi^{1 - \gamma}(x) / \sqrt{n})$ (Theorem 3.3).
* `Papers.arxiv_2503_02243.erratum_theorem3_3_at_zero`: formal witness on
  `canonicalBoasBuckSetup` showing the bound fails at $x = 0$ when $0 \le \gamma < 1$.

## Source correspondence

* Section 3, Theorem 3.3 (lines 246-314):
  `abs_boasBuckDurrmeyerOp_sub_le_ditzianTotikModulus`, `erratum_theorem3_3_at_zero`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Private Hölder, Weight-Integral, and Sobolev Increment Estimates -/

private lemma rpow_add_le_add_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hγ_pos.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hγ_pos.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le1 : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb_le1 : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ γ :=
    (Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) ha_le1 hγ1).trans_eq' (Real.rpow_one _)
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ γ :=
    (Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hb_le1 hγ1).trans_eq' (Real.rpow_one _)
  have hsum1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
  have hsum_ge : 1 ≤ (a / (a + b)) ^ γ + (b / (a + b)) ^ γ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsum_ge (Real.rpow_nonneg hab.le γ)
  rw [one_mul, add_mul, Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab γ).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab γ).ne'] at hmul
  exact hmul

private lemma integral_ditzianWeight_inv_le_holder {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, (ditzianWeight γ u)⁻¹) ≤
      (b - a) ^ (1 - γ) * (∫ u in a..b, (ditzianWeight 1 u)⁻¹) ^ γ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self, intervalIntegral.integral_same]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  rcases eq_or_lt_of_le hγ0 with rfl | hγ_pos
  · simp
  rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt1
  · simp
  set A : ℝ := b - a
  set B : ℝ := ∫ u in a..b, (ditzianWeight 1 u)⁻¹
  have hA : 0 < A := sub_pos.mpr hlt
  have hB : 0 < B :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_ditzianWeight_inv zero_le_one le_rfl ha hlt.le)
      (fun u hu ↦ inv_pos.mpr (ditzianWeight_pos 1 (lt_of_le_of_lt ha hu.1))) hlt
  have hC_pos : 0 < A ^ (1 - γ) * B ^ γ :=
    mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hint1 := intervalIntegrable_ditzianWeight_inv zero_le_one le_rfl ha hlt.le
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ A ^ (1 - γ) * B ^ γ * ((1 - γ) / A + γ * (ditzianWeight 1 u)⁻¹ / B))
      volume a b :=
    ((intervalIntegrable_const (c := (1 - γ) / A)).add
      ((hint1.const_mul γ).div_const B)).const_mul _
  have hmono : (∫ u in a..b, (ditzianWeight γ u)⁻¹) ≤
      ∫ u in a..b, A ^ (1 - γ) * B ^ γ * ((1 - γ) / A + γ * (ditzianWeight 1 u)⁻¹ / B) := by
    refine intervalIntegral_mono_on_Ioo hlt.le
      (intervalIntegrable_ditzianWeight_inv hγ0 hγ1 ha hlt.le) hint_rhs fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have hyoung := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - γ) (w₂ := γ)
      (p₁ := 1 / A) (p₂ := (ditzianWeight 1 u)⁻¹ / B)
      (by linarith) hγ_pos.le (by positivity)
      (div_nonneg (inv_nonneg.mpr (ditzianWeight_pos 1 hu_pos).le) hB.le) (by ring)
    have hmul := mul_le_mul_of_nonneg_left hyoung hC_pos.le
    have hlhs_eq : A ^ (1 - γ) * B ^ γ * ((1 / A) ^ (1 - γ) * ((ditzianWeight 1 u)⁻¹ / B) ^ γ) =
        (ditzianWeight γ u)⁻¹ := by
      rw [one_div, Real.inv_rpow hA.le,
        Real.div_rpow (inv_nonneg.mpr (ditzianWeight_pos 1 hu_pos).le) hB.le, div_eq_mul_inv]
      have hcancel :
          A ^ (1 - γ) * B ^ γ * ((A ^ (1 - γ))⁻¹ * (((ditzianWeight 1 u)⁻¹) ^ γ * (B ^ γ)⁻¹)) =
          ((ditzianWeight 1 u)⁻¹) ^ γ := by
        field_simp [(Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hB _).ne']
      rw [hcancel, Real.inv_rpow (ditzianWeight_pos 1 hu_pos).le]
      congr 1
      rw [ditzianWeight_def, ditzianWeight_def, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hrhs_eq : A ^ (1 - γ) * B ^ γ * ((1 - γ) * (1 / A) + γ * ((ditzianWeight 1 u)⁻¹ / B)) =
        A ^ (1 - γ) * B ^ γ * ((1 - γ) / A + γ * (ditzianWeight 1 u)⁻¹ / B) := by ring
    linarith
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const (c := (1 - γ) / A))
      ((hint1.const_mul γ).div_const B),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hmono
  have hval : A ^ (1 - γ) * B ^ γ * (A * ((1 - γ) / A) + γ * B / B) = A ^ (1 - γ) * B ^ γ := by
    field_simp [hA.ne', hB.ne']; ring
  linarith

private lemma integral_ditzianWeight_one_inv_le {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    |∫ u in x..s, (ditzianWeight 1 u)⁻¹| ≤
      2 * (|s - x| / (Real.sqrt s + Real.sqrt x)) *
        (1 / Real.sqrt (1 + x) + 1 / Real.sqrt (1 + s)) := by
  have hden_pos : 0 < Real.sqrt s + Real.sqrt x := by positivity
  have hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 < a + b →
      (∫ u in a..b, (ditzianWeight 1 u)⁻¹) ≤
        2 * ((b - a) / (Real.sqrt b + Real.sqrt a)) *
          (1 / Real.sqrt (1 + a) + 1 / Real.sqrt (1 + b)) := by
    intro a b ha hab hab_pos
    have hden_ab : 0 < Real.sqrt b + Real.sqrt a := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_pos : 0 < b := by linarith
        positivity
      · positivity
    have hmono := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_ditzianWeight_inv zero_le_one le_rfl ha hab)
      ((intervalIntegrable_rpow_neg_half zero_le_one le_rfl ha hab).1.const_mul
        (1 / Real.sqrt (1 + a) + 1 / Real.sqrt (1 + b)))
      fun u hu ↦ by
        have hu_nn : 0 ≤ u := le_trans ha hu.1
        have hsqrt_1u : 1 / Real.sqrt (1 + u) ≤ 1 / Real.sqrt (1 + a) + 1 / Real.sqrt (1 + b) :=
          (one_div_le_one_div_of_le (by positivity)
            (Real.sqrt_le_sqrt (by linarith [hu.1]))).trans
            (le_add_of_nonneg_right (by positivity))
        rcases eq_or_lt_of_le hu_nn with rfl | hu_pos
        · simp
        · have hw_eq : (ditzianWeight 1 u)⁻¹ = (1 / Real.sqrt (1 + u)) * u ^ (-1 / 2 : ℝ) := by
            rw [ditzianWeight_one u, Real.sqrt_mul hu_nn, mul_inv, one_div,
              Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
              Real.rpow_neg hu_nn, mul_comm]
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_right hsqrt_1u (Real.rpow_nonneg hu_nn _)
    have hhalf : (∫ u in a..b, u ^ (-1 / 2 : ℝ)) = 2 * (Real.sqrt b - Real.sqrt a) := by
      have h := (intervalIntegrable_rpow_neg_half zero_le_one le_rfl ha hab).2
      have heq1 : (-1 / 2 : ℝ) = -(1 : ℝ) / 2 := by norm_num
      have heq2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [heq1, h, heq2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
    rw [intervalIntegral.integral_const_mul, hhalf] at hmono
    have hsqrt_id : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      nlinarith [Real.sq_sqrt (le_trans ha hab), Real.sq_sqrt ha]
    have hdiff_sqrt : Real.sqrt b - Real.sqrt a = (b - a) / (Real.sqrt b + Real.sqrt a) :=
      eq_div_of_mul_eq hden_ab.ne' hsqrt_id
    rw [hdiff_sqrt] at hmono
    linarith [show (1 / Real.sqrt (1 + a) + 1 / Real.sqrt (1 + b)) *
      (2 * ((b - a) / (Real.sqrt b + Real.sqrt a))) =
      2 * ((b - a) / (Real.sqrt b + Real.sqrt a)) *
        (1 / Real.sqrt (1 + a) + 1 / Real.sqrt (1 + b)) by ring]
  rcases le_total x s with hxs | hsx
  · have hpos : (0 : ℝ) ≤ ∫ u in x..s, (ditzianWeight 1 u)⁻¹ :=
      intervalIntegral.integral_nonneg hxs fun u _ ↦
        inv_nonneg.mpr (ditzianWeight_nonneg zero_le_one le_rfl u)
    rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hxs)]
    exact hord x s hx.le hxs (by linarith)
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsx)]
    have hpos : (0 : ℝ) ≤ ∫ u in s..x, (ditzianWeight 1 u)⁻¹ :=
      intervalIntegral.integral_nonneg hsx fun u _ ↦
        inv_nonneg.mpr (ditzianWeight_nonneg zero_le_one le_rfl u)
    rw [abs_of_nonneg hpos, add_comm (Real.sqrt s), add_comm (1 / Real.sqrt (1 + x))]
    exact hord s x hs hsx (by linarith)

private lemma abs_sobolev_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ψ ψ' : ℝ → ℝ} (hψ : MemDitzianSobolev γ ψ ψ')
    {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    |ψ s - ψ x| ≤
      (2 ^ γ * peetreWeightNorm γ ψ' / x ^ (γ / 2)) * |s - x| *
        ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)) := by
  set W : ℝ := peetreWeightNorm γ ψ'
  have hW_nn : 0 ≤ W := peetreWeightNorm_nonneg γ ψ'
  have hψ_props := memDitzianSobolev_iff.mp hψ
  have hint_abs_le : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |ψ b - ψ a| ≤ W * ∫ u in a..b, (ditzianWeight γ u)⁻¹ := by
    intro a b ha hab
    rw [← hψ_props.2.1 a b ha hab]
    have habs_int : IntervalIntegrable (fun u : ℝ ↦ |ψ' u|) volume a b := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact IntervalIntegrable.refl
      · exact (hψ_props.2.2.1 b (lt_of_le_of_lt ha hlt)).mono_set (by
          rw [uIcc_of_le hlt.le, uIcc_of_le (le_trans ha hlt.le)]
          exact Icc_subset_Icc ha le_rfl)
    calc |∫ u in a..b, ψ' u|
        ≤ ∫ u in a..b, |ψ' u| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ u in a..b, W * (ditzianWeight γ u)⁻¹ := by
          refine intervalIntegral_mono_on_Ioo hab habs_int
            ((intervalIntegrable_ditzianWeight_inv hγ0 hγ1 ha hab).const_mul W) fun u hu ↦ ?_
          have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
          have hw_pos : 0 < ditzianWeight γ u := ditzianWeight_pos γ hu_pos
          calc |ψ' u| = (ditzianWeight γ u * |ψ' u|) * (ditzianWeight γ u)⁻¹ := by
                field_simp [hw_pos.ne']
            _ ≤ W * (ditzianWeight γ u)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (ditzianWeight_mul_abs_le_peetreWeightNorm hψ hu_pos) (inv_nonneg.mpr hw_pos.le)
      _ = W * ∫ u in a..b, (ditzianWeight γ u)⁻¹ := intervalIntegral.integral_const_mul _ _
  have hstep12 : |ψ s - ψ x| ≤
      W * (|s - x| ^ (1 - γ) * |∫ u in x..s, (ditzianWeight 1 u)⁻¹| ^ γ) := by
    have hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |ψ b - ψ a| ≤ W * ((b - a) ^ (1 - γ) * (∫ u in a..b, (ditzianWeight 1 u)⁻¹) ^ γ) :=
      fun a b ha hab ↦ (hint_abs_le a b ha hab).trans
        (mul_le_mul_of_nonneg_left (integral_ditzianWeight_inv_le_holder hγ0 hγ1 ha hab) hW_nn)
    rcases le_total x s with hxs | hsx
    · have hnn : (0 : ℝ) ≤ ∫ u in x..s, (ditzianWeight 1 u)⁻¹ :=
        intervalIntegral.integral_nonneg hxs fun u _ ↦
          inv_nonneg.mpr (ditzianWeight_nonneg zero_le_one le_rfl u)
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hxs)]
      exact hord x s hx.le hxs
    · have hnn : (0 : ℝ) ≤ ∫ u in s..x, (ditzianWeight 1 u)⁻¹ :=
        intervalIntegral.integral_nonneg hsx fun u _ ↦
          inv_nonneg.mpr (ditzianWeight_nonneg zero_le_one le_rfl u)
      rw [abs_sub_comm, abs_sub_comm s x, intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hsx)]
      exact hord s x hs hsx
  have hstep3 : |∫ u in x..s, (ditzianWeight 1 u)⁻¹| ^ γ ≤
      2 ^ γ * (|s - x| ^ γ / x ^ (γ / 2)) * ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)) := by
    have hint1 := integral_ditzianWeight_one_inv_le hx hs
    have hden_ge : Real.sqrt x ≤ Real.sqrt s + Real.sqrt x :=
      le_add_of_nonneg_left (Real.sqrt_nonneg s)
    have h1 : |∫ u in x..s, (ditzianWeight 1 u)⁻¹| ≤
        2 * (|s - x| / Real.sqrt x) * (1 / Real.sqrt (1 + x) + 1 / Real.sqrt (1 + s)) := by
      refine hint1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hx) hden_ge) zero_le_two
    have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hγ0
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow zero_le_two (by positivity),
      Real.div_rpow (abs_nonneg _) (Real.sqrt_pos.mpr hx).le] at h2
    have hsqrtx : (Real.sqrt x) ^ γ = x ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
    have hadd := rpow_add_le_add_rpow
      (one_div_nonneg.mpr (Real.sqrt_nonneg (1 + x)))
      (one_div_nonneg.mpr (Real.sqrt_nonneg (1 + s))) hγ0 hγ1
    have h1x : (1 / Real.sqrt (1 + x)) ^ γ = (1 + x) ^ (-γ / 2) := by
      rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
      congr 1; ring
    have h1s : (1 / Real.sqrt (1 + s)) ^ γ = (1 + s) ^ (-γ / 2) := by
      rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
      congr 1; ring
    rw [hsqrtx] at h2
    rw [h1x, h1s] at hadd
    exact h2.trans (mul_le_mul_of_nonneg_left hadd (by positivity))
  have hsx_pow : |s - x| ^ (1 - γ) * |s - x| ^ γ = |s - x| := by
    rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt1
    · simp
    · rcases eq_or_ne |s - x| 0 with h0 | hne
      · rw [h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) hne.symm)]; simp
  calc |ψ s - ψ x|
      ≤ W * (|s - x| ^ (1 - γ) * |∫ u in x..s, (ditzianWeight 1 u)⁻¹| ^ γ) := hstep12
    _ ≤ W * (|s - x| ^ (1 - γ) *
          (2 ^ γ * (|s - x| ^ γ / x ^ (γ / 2)) * ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg (abs_nonneg _) _)) hW_nn
    _ = (2 ^ γ * W / x ^ (γ / 2)) * (|s - x| ^ (1 - γ) * |s - x| ^ γ) *
          ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)) := by ring
    _ = (2 ^ γ * W / x ^ (γ / 2)) * |s - x| *
          ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)) := by rw [hsx_pow]

private lemma eventually_boasBuckDurrmeyerOp_one_add_rpow_le (B : BoasBuckSetup)
    {l₁ l₂ : ℝ → ℝ} {M : ℝ} (h : HasCentralMomentLimits B l₁ l₂ M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) {x : ℝ} (hx : 0 < x) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x ≤ 2 * (1 + x) ^ (-γ) := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ (-γ)
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuous_const.add continuous_id).continuousOn).rpow_const fun s hs ↦
      Or.inl (by
        have hs0 : 0 ≤ s := mem_Ici.mp hs
        simp only [Pi.add_apply, id_eq]; positivity)
  have hg_bdd : ∀ s : ℝ, 0 ≤ s → 0 ≤ g s ∧ g s ≤ 1 := fun s hs ↦ by
    dsimp only [g]
    refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hγ0)
  have hadm_g : DurrmeyerAdmissible 2 g := by
    refine ⟨(hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
      0, le_rfl, by norm_num, 1, one_pos, fun s hs ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, abs_of_nonneg (hg_bdd s hs.le).1]
    exact (hg_bdd s hs.le).2.trans (by norm_num)
  set ε₀ : ℝ := (1 + x) ^ (-γ) / 2
  have hε₀ : 0 < ε₀ := half_pos (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨δ₀, hδ₀, hcont_x⟩ := Metric.continuousOn_iff.mp hg_cont x hx.le ε₀ hε₀
  obtain ⟨C₂, hC₂, hq_bound⟩ := exists_quad_bound_boasBuckDurrmeyerOp_central_two B h hx.le
  set K : ℝ := 2 / δ₀ ^ 2
  have hK : 0 < K := by positivity
  have hpt : ∀ s : ℝ, 0 ≤ s → |g s - g x| ≤ ε₀ + K * (s - x) ^ 2 := fun s hs ↦ by
    rcases lt_or_ge |s - x| δ₀ with hlt | hge
    · have hd := hcont_x s hs (by simpa [Real.dist_eq] using hlt)
      rw [Real.dist_eq] at hd
      linarith [show 0 ≤ K * (s - x) ^ 2 by positivity]
    · have h1 : 1 ≤ (s - x) ^ 2 / δ₀ ^ 2 :=
        (one_le_div (sq_pos_of_pos hδ₀)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hδ₀]))
      have habs : |g s - g x| ≤ 2 := by
        calc |g s - g x| ≤ |g s| + |g x| := abs_sub _ _
          _ = g s + g x := by rw [abs_of_nonneg (hg_bdd s hs).1, abs_of_nonneg (hg_bdd x hx.le).1]
          _ ≤ 1 + 1 := add_le_add (hg_bdd s hs).2 (hg_bdd x hx.le).2
          _ = 2 := by norm_num
      calc |g s - g x| ≤ 2 := habs
        _ = 2 * 1 := by ring
        _ ≤ 2 * ((s - x) ^ 2 / δ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 zero_le_two
        _ = K * (s - x) ^ 2 := by dsimp only [K]; ring
        _ ≤ ε₀ + K * (s - x) ^ 2 := by linarith
  set B_const : ℝ := K * C₂ * (x ^ 2 + x + 1)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B_const / ε₀)
  refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := le_trans (le_max_right N₁ 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hadm_gx : DurrmeyerAdmissible n (fun _ : ℝ ↦ g x) := durrmeyerAdmissible_const n (g x)
  have hadm_gn : DurrmeyerAdmissible n g := by
    rcases hadm_g with ⟨hm, σ, hσ0, hσ2, M', hM', hb⟩
    push_cast at hσ2
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    exact ⟨hm, σ, hσ0, by linarith, M', hM', hb⟩
  have hadm_q := durrmeyerAdmissible_central_two hn2 x
  have hadm_rhs := (durrmeyerAdmissible_const n ε₀).add (hadm_q.const_mul K)
  have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_gn.sub hadm_gx).abs hadm_rhs hx.le hpt
  rw [boasBuckDurrmeyerOp_add B (durrmeyerAdmissible_const n ε₀) (hadm_q.const_mul K) hx.le,
    boasBuckDurrmeyerOp_const_val B hn1 ε₀ hx.le,
    boasBuckDurrmeyerOp_const_mul B K hadm_q hx.le] at hmono
  have habs_le := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_gn.sub hadm_gx) hx.le
  rw [boasBuckDurrmeyerOp_sub B hadm_gn hadm_gx hx.le,
    boasBuckDurrmeyerOp_const_val B hn1 (g x) hx.le] at habs_le
  have hq_n := hq_bound n hn2
  have hn_gt : B_const / ε₀ < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left N₁ 2) hn))
  have htail_le : K * (C₂ * (x ^ 2 + x + 1) / (n : ℝ)) ≤ ε₀ := by
    have hmul : B_const < (n : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp hn_gt
    rw [show K * (C₂ * (x ^ 2 + x + 1) / (n : ℝ)) = B_const / (n : ℝ) by dsimp only [B_const]; ring]
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  have hdiff_le : boasBuckDurrmeyerOp B n g x - g x ≤ 2 * ε₀ := by
    calc boasBuckDurrmeyerOp B n g x - g x
        ≤ |boasBuckDurrmeyerOp B n g x - g x| := le_abs_self _
      _ ≤ ε₀ + K * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x := habs_le.trans hmono
      _ ≤ ε₀ + K * (C₂ * (x ^ 2 + x + 1) / (n : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_n hK.le)
      _ ≤ ε₀ + ε₀ := add_le_add le_rfl htail_le
      _ = 2 * ε₀ := by ring
  dsimp only [g, ε₀] at hdiff_le ⊢
  linarith

/-! ### Ditzian-Totik Convergence Rate Theorem 3.3 -/

/-- Ditzian-Totik weighted convergence rate (Theorem 3.3 of `arXiv:2503.02243v1`): given
`HasCentralMomentLimits B l₁ l₂ M`, there exists `D > 0` (depending only on `B` and `M`) such
that for every `0 ≤ γ ≤ 1` and `x > 0`, there exists `N₀ : ℕ` (depending on `B, h, γ, x`) such
that for every bounded continuous function `f` on `[0, ∞)` and all `n ≥ N₀`,
$$|\tilde{\mathcal{B}}_n(f; x) - f(x)| \le
  D\,\varpi_{\chi^\gamma}\!\left(f, \frac{\chi^{1 - \gamma}(x)}{\sqrt{n}}\right).$$ -/
theorem abs_boasBuckDurrmeyerOp_sub_le_ditzianTotikModulus (B : BoasBuckSetup)
    {l₁ l₂ : ℝ → ℝ} {M : ℝ} (h : HasCentralMomentLimits B l₁ l₂ M) :
    ∃ D > 0, ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ {x : ℝ}, 0 < x →
      ∃ N₀ : ℕ, ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) →
        Bornology.IsBounded (f '' Ici 0) → ∀ n : ℕ, N₀ ≤ n →
          |boasBuckDurrmeyerOp B n f x - f x| ≤
            D * ditzianTotikModulus γ f (ditzianWeight (1 - γ) x / Real.sqrt (n : ℝ)) := by
  set M₁ : ℝ := max M (2 + iteratedDeriv 2 B.U 1) + 1
  have hM₁ : 0 < M₁ := by
    have := h.M_pos
    have := h.U_second_deriv_nonneg
    positivity
  set C₀ : ℝ := max 2 (2 * (1 + Real.sqrt 2) * Real.sqrt M₁)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro γ hγ0 hγ1 x hx
  obtain ⟨N₁, hN₁⟩ := eventually_boasBuckDurrmeyerOp_one_add_rpow_le B h hγ0 hγ1 hx
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_boasBuckDurrmeyerOp_central_two_le_mul_one_add B h hx)
  refine ⟨max (max N₁ N₂) 2, ?_⟩
  intro f hf_cont hf_bdd n hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := le_trans (le_max_right _ 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set δₙ : ℝ := ditzianWeight (1 - γ) x / Real.sqrt (n : ℝ)
  have hδₙ : 0 < δₙ := div_pos (ditzianWeight_pos (1 - γ) hx) hsqrtn_pos
  have hμ₂_le : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x ≤
      (M₁ / (n : ℝ)) * (x * (1 + x)) := by
    have h1 := hN₂ n (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ 2) hn))
    dsimp only [M₁]
    linarith [show (max M (2 + iteratedDeriv 2 B.U 1) + 1) * x * (x + 1) / (n : ℝ) =
      ((max M (2 + iteratedDeriv 2 B.U 1) + 1) / (n : ℝ)) * (x * (1 + x)) by ring]
  have hsqrt_μ₂ : Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x) ≤
      (Real.sqrt M₁ / Real.sqrt (n : ℝ)) * ditzianWeight 1 x := by
    calc Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)
        ≤ Real.sqrt ((M₁ / (n : ℝ)) * (x * (1 + x))) := Real.sqrt_le_sqrt hμ₂_le
      _ = (Real.sqrt M₁ / Real.sqrt (n : ℝ)) * ditzianWeight 1 x := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div hM₁.le, ditzianWeight_one x]
  have h_one_add := hN₁ n (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ 2) hn))
  have hadm_f := durrmeyerAdmissible_of_continuousOn_isBounded n hf_cont hf_bdd
  have hadm_q := durrmeyerAdmissible_central_two hn2 x
  have hadm_abs : DurrmeyerAdmissible n (fun s : ℝ ↦ |s - x|) :=
    ((durrmeyerAdmissible_id hn1).sub (durrmeyerAdmissible_const n x)).abs
  have hadm_rpow : DurrmeyerAdmissible n (fun s : ℝ ↦ (1 + s) ^ (-γ)) := by
    refine ⟨(ContinuousOn.rpow_const ((continuous_const.add continuous_id).continuousOn.mono
        (Ioi_subset_Ici_self)) fun s hs ↦
        Or.inl (by
          have hs0 : 0 < s := mem_Ioi.mp hs
          simp only [Pi.add_apply, id_eq]; positivity)).aestronglyMeasurable
        measurableSet_Ioi,
      0, le_rfl, by positivity, 1, one_pos, fun s hs ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.rpow_neg (by linarith)]
    exact (inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hγ0)).trans (by norm_num)
  have hadm_half_rpow : DurrmeyerAdmissible n (fun s : ℝ ↦ (1 + s) ^ (-γ / 2)) := by
    refine ⟨(ContinuousOn.rpow_const ((continuous_const.add continuous_id).continuousOn.mono
        (Ioi_subset_Ici_self)) fun s hs ↦
        Or.inl (by
          have hs0 : 0 < s := mem_Ioi.mp hs
          simp only [Pi.add_apply, id_eq]; positivity)).aestronglyMeasurable
        measurableSet_Ioi,
      0, le_rfl, by positivity, 1, one_pos, fun s hs ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg (by linarith)]
    exact (inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))).trans
      (by norm_num)
  have h1_adm : DurrmeyerAdmissible n (fun _ : ℝ ↦ (1 : ℝ) ^ 2) := by
    simpa using durrmeyerAdmissible_const n 1
  have hcs1 : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x ≤
      Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := boasBuckDurrmeyerOp_mul_sq_le B hn1 hadm_abs.1 aestronglyMeasurable_const
      (by simpa [sq_abs] using hadm_q) h1_adm hx.le
    simp only [mul_one, sq_abs] at hcs
    rw [show (fun _ : ℝ ↦ (1 : ℝ) ^ 2) = fun _ : ℝ ↦ (1 : ℝ) by ext; norm_num,
      boasBuckDurrmeyerOp_one B hn1 hx.le, mul_one] at hcs
    exact hcs
  have hadm_sq_half : DurrmeyerAdmissible n (fun s : ℝ ↦ ((1 + s) ^ (-γ / 2)) ^ 2) := by
    refine hadm_rpow.of_abs_le (hadm_half_rpow.1.pow 2) fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hcs2 : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x| * (1 + s) ^ (-γ / 2)) x ≤
      Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x) *
        Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x) := by
    rw [← Real.sqrt_mul (boasBuckDurrmeyerOp_nonneg B hn1 hx.le fun _ _ ↦ sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := boasBuckDurrmeyerOp_mul_sq_le B hn1 hadm_abs.1 hadm_half_rpow.1
      (by simpa [sq_abs] using hadm_q) hadm_sq_half hx.le
    have hsq_eq : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ ((1 + s) ^ (-γ / 2)) ^ 2) x =
        boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x := by
      have h1 : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ ((1 + s) ^ (-γ / 2)) ^ 2) x ≤
          boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x :=
        boasBuckDurrmeyerOp_mono B hn1 hadm_sq_half hadm_rpow hx.le fun s hs ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have h2 : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x ≤
          boasBuckDurrmeyerOp B n (fun s : ℝ ↦ ((1 + s) ^ (-γ / 2)) ^ 2) x :=
        boasBuckDurrmeyerOp_mono B hn1 hadm_rpow hadm_sq_half hx.le fun s hs ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    simpa [sq_abs, hsq_eq] using hcs
  have hcs2_adm : DurrmeyerAdmissible n (fun s : ℝ ↦ |s - x| * (1 + s) ^ (-γ / 2)) := by
    refine hadm_abs.of_abs_le (hadm_abs.1.mul hadm_half_rpow.1) fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    rw [abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      show -γ / 2 = -(γ / 2) by ring, Real.rpow_neg (by linarith)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity)))
  obtain ⟨R_f, hRf⟩ := hf_bdd.subset_closedBall 0
  have h_key : ∀ ψ ψ' : ℝ → ℝ, MemDitzianSobolev γ ψ ψ' →
      BddAbove (Set.range fun u : ℝ ↦ if 0 ≤ u then |f u - ψ u| else 0) →
      |boasBuckDurrmeyerOp B n f x - f x| ≤
        C₀ * (supNormIci (fun u ↦ f u - ψ u) + δₙ * peetreWeightNorm γ ψ') := by
    intro ψ ψ' hψ hbdd_fψ
    set E : ℝ := supNormIci (fun u ↦ f u - ψ u)
    set W : ℝ := peetreWeightNorm γ ψ'
    have hE_nn : 0 ≤ E := supNormIci_nonneg _
    have hW_nn : 0 ≤ W := peetreWeightNorm_nonneg γ ψ'
    have hψ_bdd : Bornology.IsBounded (ψ '' Ici 0) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max R_f 0 + E, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have hfu : |f u| ≤ max R_f 0 :=
        (by simpa [Real.norm_eq_abs] using hRf ⟨u, hu, rfl⟩ : |f u| ≤ R_f).trans (le_max_left _ _)
      have hdiff_u : |f u - ψ u| ≤ E := abs_le_supNormIci hbdd_fψ hu
      have htri : |ψ u| ≤ |f u| + |f u - ψ u| := by
        have h1 := abs_sub_le (ψ u) (f u) 0
        rw [sub_zero, sub_zero, abs_sub_comm (ψ u) (f u)] at h1
        linarith
      linarith
    have hadm_ψ := durrmeyerAdmissible_of_continuousOn_isBounded n
      (memDitzianSobolev_iff.mp hψ).1 hψ_bdd
    have hadm_ψx := durrmeyerAdmissible_const n (ψ x)
    have hterm1 : |boasBuckDurrmeyerOp B n (fun s ↦ f s - ψ s) x| ≤ E := by
      have habs := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_f.sub hadm_ψ) hx.le
      have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_f.sub hadm_ψ).abs
        (durrmeyerAdmissible_const n E) hx.le (fun s hs ↦ abs_le_supNormIci hbdd_fψ hs)
      rw [boasBuckDurrmeyerOp_const_val B hn1 E hx.le] at hmono
      exact habs.trans hmono
    have hterm2 : |boasBuckDurrmeyerOp B n ψ x - ψ x| ≤
        (2 ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁) * (δₙ * W) := by
      set K_sob : ℝ := 2 ^ γ * W / x ^ (γ / 2)
      have hK_sob : 0 ≤ K_sob := by positivity
      have hpt_sob : ∀ s : ℝ, 0 ≤ s →
          |ψ s - ψ x| ≤
            K_sob * ((1 + x) ^ (-γ / 2) * |s - x| + |s - x| * (1 + s) ^ (-γ / 2)) := fun s hs ↦ by
        calc |ψ s - ψ x|
            ≤ K_sob * |s - x| * ((1 + x) ^ (-γ / 2) + (1 + s) ^ (-γ / 2)) :=
              abs_sobolev_sub_le hγ0 hγ1 hψ hx hs
          _ = K_sob * ((1 + x) ^ (-γ / 2) * |s - x| + |s - x| * (1 + s) ^ (-γ / 2)) := by ring
      have hadm_rhs :=
        ((hadm_abs.const_mul ((1 + x) ^ (-γ / 2))).add hcs2_adm).const_mul K_sob
      have hmono := boasBuckDurrmeyerOp_mono B hn1 (hadm_ψ.sub hadm_ψx).abs hadm_rhs hx.le hpt_sob
      rw [boasBuckDurrmeyerOp_const_mul B K_sob
            ((hadm_abs.const_mul ((1 + x) ^ (-γ / 2))).add hcs2_adm) hx.le,
        boasBuckDurrmeyerOp_add B (hadm_abs.const_mul ((1 + x) ^ (-γ / 2))) hcs2_adm hx.le,
        boasBuckDurrmeyerOp_const_mul B ((1 + x) ^ (-γ / 2)) hadm_abs hx.le] at hmono
      have habs := abs_boasBuckDurrmeyerOp_le B hn1 (hadm_ψ.sub hadm_ψx) hx.le
      rw [boasBuckDurrmeyerOp_sub B hadm_ψ hadm_ψx hx.le,
        boasBuckDurrmeyerOp_const_val B hn1 (ψ x) hx.le] at habs
      have hsqrt_one : Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x) ≤
          Real.sqrt 2 * (1 + x) ^ (-γ / 2) := by
        calc Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (1 + s) ^ (-γ)) x)
            ≤ Real.sqrt (2 * (1 + x) ^ (-γ)) := Real.sqrt_le_sqrt h_one_add
          _ = Real.sqrt 2 * Real.sqrt ((1 + x) ^ (-γ)) := Real.sqrt_mul zero_le_two _
          _ = Real.sqrt 2 * (1 + x) ^ (-γ / 2) := by
              congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring
      set μ_sqrt : ℝ := Real.sqrt (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x)
      have hμ_sqrt_nn : 0 ≤ μ_sqrt := Real.sqrt_nonneg _
      have hbr_le :
          (1 + x) ^ (-γ / 2) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x +
            boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x| * (1 + s) ^ (-γ / 2)) x ≤
          (1 + Real.sqrt 2) * (1 + x) ^ (-γ / 2) * μ_sqrt := by
        have h1 : (1 + x) ^ (-γ / 2) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x ≤
            (1 + x) ^ (-γ / 2) * μ_sqrt :=
          mul_le_mul_of_nonneg_left hcs1 (Real.rpow_nonneg (by linarith) _)
        have h2 : boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x| * (1 + s) ^ (-γ / 2)) x ≤
            μ_sqrt * (Real.sqrt 2 * (1 + x) ^ (-γ / 2)) :=
          hcs2.trans (mul_le_mul_of_nonneg_left hsqrt_one hμ_sqrt_nn)
        linarith [show (1 + Real.sqrt 2) * (1 + x) ^ (-γ / 2) * μ_sqrt =
          (1 + x) ^ (-γ / 2) * μ_sqrt + μ_sqrt * (Real.sqrt 2 * (1 + x) ^ (-γ / 2)) by ring]
      have hw_cancel :
          x ^ (-(γ / 2)) * (1 + x) ^ (-γ / 2) * ditzianWeight 1 x = ditzianWeight (1 - γ) x := by
        have hw_prod : x ^ (γ / 2) * (1 + x) ^ (γ / 2) = ditzianWeight γ x := by
          rw [ditzianWeight_def, Real.mul_rpow hx.le (by linarith)]
        have hinv_eq : x ^ (-(γ / 2)) * (1 + x) ^ (-γ / 2) = (ditzianWeight γ x)⁻¹ := by
          rw [show (-γ / 2 : ℝ) = -(γ / 2) by ring, ← hw_prod, mul_inv,
            Real.rpow_neg hx.le, Real.rpow_neg (by linarith)]
        rw [hinv_eq, ← ditzianWeight_rpow_mul γ hx, mul_comm (ditzianWeight (1 - γ) x)]
        exact inv_mul_cancel_left₀ (ditzianWeight_pos γ hx).ne' _
      calc |boasBuckDurrmeyerOp B n ψ x - ψ x|
          ≤ K_sob * ((1 + x) ^ (-γ / 2) * boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x|) x +
              boasBuckDurrmeyerOp B n (fun s : ℝ ↦ |s - x| * (1 + s) ^ (-γ / 2)) x) :=
            habs.trans hmono
        _ ≤ K_sob * ((1 + Real.sqrt 2) * (1 + x) ^ (-γ / 2) * μ_sqrt) :=
            mul_le_mul_of_nonneg_left hbr_le hK_sob
        _ ≤ K_sob * ((1 + Real.sqrt 2) * (1 + x) ^ (-γ / 2) *
              ((Real.sqrt M₁ / Real.sqrt (n : ℝ)) * ditzianWeight 1 x)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_μ₂ (by positivity)) hK_sob
        _ = (2 ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁) * (W / Real.sqrt (n : ℝ)) *
              (x ^ (-(γ / 2)) * (1 + x) ^ (-γ / 2) * ditzianWeight 1 x) := by
            dsimp only [K_sob]; rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]; ring
        _ = (2 ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁) * (δₙ * W) := by
            rw [hw_cancel]; dsimp only [δₙ]; ring
    have hsplit : boasBuckDurrmeyerOp B n f x - f x =
        boasBuckDurrmeyerOp B n (fun s ↦ f s - ψ s) x +
          (boasBuckDurrmeyerOp B n ψ x - ψ x) + (ψ x - f x) := by
      rw [boasBuckDurrmeyerOp_sub B hadm_f hadm_ψ hx.le]; ring
    have htri1 := abs_add_le
      (boasBuckDurrmeyerOp B n (fun s ↦ f s - ψ s) x + (boasBuckDurrmeyerOp B n ψ x - ψ x))
      (ψ x - f x)
    have htri2 := abs_add_le
      (boasBuckDurrmeyerOp B n (fun s ↦ f s - ψ s) x)
      (boasBuckDurrmeyerOp B n ψ x - ψ x)
    have hfx_ψx : |ψ x - f x| ≤ E := by
      rw [abs_sub_comm]; exact abs_le_supNormIci hbdd_fψ hx.le
    have hbound1 : 2 * E ≤ C₀ * E := mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn
    have h2γ : (2 : ℝ) ^ γ ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hγ1).trans_eq (Real.rpow_one 2)
    have hCγ : (2 : ℝ) ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁ ≤ C₀ := by
      have hmul : (2 : ℝ) ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁ ≤
          2 * (1 + Real.sqrt 2) * Real.sqrt M₁ := by
        gcongr
      exact hmul.trans (le_max_right _ _)
    have hbound2 : (2 ^ γ * (1 + Real.sqrt 2) * Real.sqrt M₁) * (δₙ * W) ≤ C₀ * (δₙ * W) :=
      mul_le_mul_of_nonneg_right hCγ (mul_nonneg hδₙ.le hW_nn)
    rw [hsplit]
    linarith [htri1, htri2, hterm1, hterm2, hfx_ψx, hbound1, hbound2,
      show C₀ * (E + δₙ * W) = C₀ * E + C₀ * (δₙ * W) by ring]
  obtain ⟨ψₙ, ψ'ₙ, hsob_n, hbdd_n, hsup_n, hmul_n⟩ :=
    exists_steklov_ditzianSobolev hγ0 hγ1 hf_cont hf_bdd hδₙ
  set ωₙ : ℝ := ditzianTotikModulus γ f δₙ
  calc |boasBuckDurrmeyerOp B n f x - f x|
      ≤ C₀ * (supNormIci (fun u ↦ f u - ψₙ u) + δₙ * peetreWeightNorm γ ψ'ₙ) :=
        h_key ψₙ ψ'ₙ hsob_n hbdd_n
    _ ≤ C₀ * (4 * ωₙ + 4 * ωₙ) :=
        mul_le_mul_of_nonneg_left (add_le_add hsup_n hmul_n) hC₀.le
    _ = (8 * C₀) * ditzianTotikModulus γ f (ditzianWeight (1 - γ) x / Real.sqrt (n : ℝ)) := by
        dsimp only [ωₙ, δₙ]; ring

/-- Erratum witness showing why `0 < x` is mathematically necessary in Theorem 3.3
(`abs_boasBuckDurrmeyerOp_sub_le_ditzianTotikModulus`): for `f(s) = min s 1`, `0 ≤ γ < 1`,
and every `n ≥ 2` and `D : ℝ`, at `x = 0` we have
`ditzianTotikModulus γ f (ditzianWeight (1 - γ) 0 / √n) = 0`, while
`|tilde{B}_n(f; 0) - f(0)| > 0`, refuting the unweighted bound at `x = 0`. -/
theorem erratum_theorem3_3_at_zero {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    let f : ℝ → ℝ := fun s ↦ min s 1
    ContinuousOn f (Ici 0) ∧ Bornology.IsBounded (f '' Ici 0) ∧
      ditzianTotikModulus γ f (ditzianWeight (1 - γ) 0 / Real.sqrt (n : ℝ)) = 0 ∧
      0 < |boasBuckDurrmeyerOp canonicalBoasBuckSetup n f 0 - f 0| ∧
      ¬ (|boasBuckDurrmeyerOp canonicalBoasBuckSetup n f 0 - f 0| ≤
        D * ditzianTotikModulus γ f (ditzianWeight (1 - γ) 0 / Real.sqrt (n : ℝ))) := by
  intro f
  have hf_cont : ContinuousOn f (Ici 0) :=
    (continuous_id.min continuous_const).continuousOn
  have hf_bdd : Bornology.IsBounded (f '' Ici 0) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h0 : 0 ≤ min s 1 := le_min hs zero_le_one
    have h1 : min s 1 ≤ 1 := min_le_right s 1
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hmod_zero : ditzianTotikModulus γ f (ditzianWeight (1 - γ) 0 / Real.sqrt (n : ℝ)) = 0 := by
    rw [ditzianWeight_zero_right (sub_pos.mpr hγ1), zero_div]
    refine le_antisymm ?_ (ditzianTotikModulus_nonneg γ f 0)
    rw [ditzianTotikModulus_def]
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨h, x, hh0, hh_le, _, rfl⟩
    have h0 : h = 0 := le_antisymm hh_le hh0
    simp [h0]
  have hn1 : 1 ≤ n := by omega
  have hadm_f := durrmeyerAdmissible_of_continuousOn_isBounded n hf_cont hf_bdd
  have hf0 : f 0 = 0 := by simp [f]
  have hne0 : boasBuckDurrmeyerOp canonicalBoasBuckSetup n f 0 ≠ 0 := by
    intro heq
    have hf_rep := (integrableOn_durrmeyerKernel_mul_and_fubini
      canonicalBoasBuckSetup hn1 hadm_f le_rfl).2
    rw [heq, hf0, mul_zero, zero_add] at hf_rep
    have hint_eq : ∫ s in Ioi (0 : ℝ), durrmeyerKernel canonicalBoasBuckSetup n 0 s * f s = 0 :=
      hf_rep.symm
    have hint_f := (integrableOn_durrmeyerKernel_mul_and_fubini
      canonicalBoasBuckSetup hn1 hadm_f le_rfl).1
    have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
        fun s : ℝ ↦ durrmeyerKernel canonicalBoasBuckSetup n 0 s * f s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := (mem_Ioi.mp hs).le
      exact mul_nonneg (durrmeyerKernel_nonneg canonicalBoasBuckSetup hn1 le_rfl hs0)
        (le_min hs0 zero_le_one)
    have hae_zero : ∀ᵐ s ∂Measure.restrict volume (Ioi (0 : ℝ)),
        durrmeyerKernel canonicalBoasBuckSetup n 0 s * f s = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_f).mp hint_eq
    have hae_k : ∀ᵐ s ∂Measure.restrict volume (Ioi (0 : ℝ)),
        durrmeyerKernel canonicalBoasBuckSetup n 0 s * (s - 0) ^ 2 = 0 := by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioi] with s hs_eq hs
      have hs_pos : 0 < s := mem_Ioi.mp hs
      have hfs_pos : 0 < f s := lt_min hs_pos zero_lt_one
      have hk0 : durrmeyerKernel canonicalBoasBuckSetup n 0 s = 0 :=
        (mul_eq_zero.mp hs_eq).resolve_right hfs_pos.ne'
      rw [hk0, zero_mul]
    have hint_q_zero :
        ∫ s in Ioi (0 : ℝ), durrmeyerKernel canonicalBoasBuckSetup n 0 s * (s - 0) ^ 2 = 0 := by
      rw [MeasureTheory.integral_congr_ae hae_k, integral_zero]
    have hq_rep := (integrableOn_durrmeyerKernel_mul_and_fubini
      canonicalBoasBuckSetup hn1 (durrmeyerAdmissible_central_two hn 0) le_rfl).2
    rw [hint_q_zero] at hq_rep
    have hq0 : boasBuckDurrmeyerOp canonicalBoasBuckSetup n (fun s : ℝ ↦ (s - 0) ^ 2) 0 = 0 := by
      simpa using hq_rep
    have hpos_q := (erratum_lemma2_4_quad_bound hn 1).2.1
    linarith
  have hpos : 0 < |boasBuckDurrmeyerOp canonicalBoasBuckSetup n f 0 - f 0| := by
    rw [hf0, sub_zero]
    exact abs_pos.mpr hne0
  refine ⟨hf_cont, hf_bdd, hmod_zero, hpos, fun hle ↦ ?_⟩
  rw [hmod_zero, mul_zero] at hle
  linarith

end Papers.arxiv_2503_02243
