module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2512_10556.ErrataCounterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Verified Source Discrepancies (Section 5.2)

This module supplies concrete, compiling counterexamples on genuine canonical carriers (satisfying
all standing hypotheses of the paper) for Errata 6–8 documented in
`README.md#formalization-notes` for Minoru Wakimoto (`arXiv:2512.10556`):

6. **Proposition 5.1(1)** (`erratum_prop_5_1_missing_minus_sign`): the printed statement omits
   the leading minus sign derived in its proof.
7. **Proposition 5.2** (`erratum_prop_5_2_overall_sign`, `erratum_prop_5_2_missing_parity`,
   `erratum_prop_5_2_missing_odd_K`, `erratum_prop_5_2_misprinted_plus_lhs`): overall minus sign
   in (1)–(2), missing parity condition $(n_1 \text{ odd}, n_2 \text{ even})$ in (2), missing
   odd-$K$ condition in (2)(ii)–(iii), and misprinted `(+)` on the LHS of (2)(iii)–(iv).
8. **Propositions 5.3 & 5.5** (`erratum_prop_5_3_missing_odd_K`,
   `erratum_prop_5_3_and_5_5_minus_sign_error`, `erratum_prop_5_5_no_K_indep_Q`): missing
   odd-$K$ condition, wrong sign `+` instead of `-` in the $(n_1, k_1)$ exponential difference
   of Propositions 5.3(1)(ii) and 5.5(2)(ii), and impossibility of $K$-independent Kac slash
   covariance for the printed $e^{4\pi i (K+2) t}$ character.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped ModularForm MatrixGroups

/-! ### 0. Nonvanishing Helpers for Minimal QHR Numerators at $\tau = i$ -/

private lemma exp_neg_pi_div_eight_gt : (1 / 2 : ℝ) < Real.exp (-(π / 8)) := by
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (π / 8) < 2 := by
    have hlt : Real.exp (π / 8) < Real.exp (1 / 2 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
    have hpow : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 2
      rw [hpow] at this
      linarith
    linarith
  rw [Real.exp_neg]
  exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)

private lemma c2MinQHRNumPlus_neg1_ne_zero (z : ℝ) :
    c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I (z : ℂ) 0 ≠ 0 := by
  rw [c2MinQHRNumPlus_eq_extendedKacTheta (by norm_num)]
  simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  rw [htoNat]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) ?_
  · refine kacTheta_I_sub_ne_zero_of_dom (by norm_num) (by decide) (by decide) z ?_
    have h1 : (1 / 5 : ℝ) < Real.exp (-(π * (((-(1 : ℕ) : ℤ) + (-1 + 3) : ℤ) : ℝ) ^ 2 /
        (2 * (4 : ℕ)))) := by
      refine lt_trans exp_neg_pi_div_two_gt (Real.exp_lt_exp.mpr ?_)
      have := Real.pi_pos; push_cast; linarith
    have h2 : Real.exp (-(π * (((1 : ℕ) + (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 20 := by
      have : -(π * (((1 : ℕ) + (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(9 * π / 8) := by
        push_cast; ring
      rw [this]; exact exp_neg_nine_pi_div_eight_lt
    linarith
  · refine kacTheta_I_sub_ne_zero_of_dom_left (by norm_num) (by decide) (by decide) z ?_
    have h1 : Real.exp (-(π * (((2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) = 1 := by
      norm_num
    have h2 : Real.exp (-(π * ((-(2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 100 := by
      have : -(π * ((-(2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(2 * π) := by
        push_cast; ring
      rw [this]; exact exp_neg_two_pi_lt
    linarith

private lemma c2MinQHRNumPlus_one_ne_zero (z : ℝ) :
    c2MinQHRNumPlus 1 1 2 UpperHalfPlane.I (z : ℂ) 0 ≠ 0 := by
  rw [c2MinQHRNumPlus_eq_extendedKacTheta (by norm_num)]
  simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((1 : ℤ) + 3).toNat = 8 := by decide
  rw [htoNat]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) ?_
  · refine kacTheta_I_sub_ne_zero_of_dom (by norm_num) (by decide) (by decide) z ?_
    have h1 : (1 / 6 : ℝ) < Real.exp (-(π * (((-(1 : ℕ) : ℤ) + (1 + 3) : ℤ) : ℝ) ^ 2 /
        (2 * (8 : ℕ)))) := by
      have : -(π * (((-(1 : ℕ) : ℤ) + (1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (8 : ℕ))) =
          -(9 * π / 16) := by push_cast; ring
      rw [this]; exact exp_neg_nine_pi_div_sixteen_gt
    have h2 : Real.exp (-(π * (((1 : ℕ) + (1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (8 : ℕ)))) < 1 / 50 := by
      have : -(π * (((1 : ℕ) + (1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (8 : ℕ))) =
          -(25 * π / 16) := by push_cast; ring
      rw [this]; exact exp_neg_25_pi_div_sixteen_lt
    linarith
  · refine kacTheta_I_sub_ne_zero_of_dom_left (by norm_num) (by decide) (by decide) z ?_
    have h1 : (1 / 5 : ℝ) < Real.exp (-(π * (((2 : ℕ) - (1 + 3) : ℤ) : ℝ) ^ 2 /
        (2 * (8 : ℕ)))) := by
      refine lt_trans exp_neg_pi_div_two_gt (Real.exp_lt_exp.mpr ?_)
      have := Real.pi_pos; push_cast; linarith
    have h2 : Real.exp (-(π * ((-(2 : ℕ) - (1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (8 : ℕ)))) < 1 / 50 := by
      refine lt_trans (Real.exp_lt_exp.mpr ?_) exp_neg_25_pi_div_sixteen_lt
      have := Real.pi_pos; push_cast; linarith
    linarith

private lemma kacTheta_I_zero_add_ne_zero (j₁ j₂ : ℤ) {m : ℕ} (hm : 0 < m) :
    kacTheta j₁ m UpperHalfPlane.I 0 + kacTheta j₂ m UpperHalfPlane.I 0 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at hre
  linarith [(kacTheta_I_zero_re_pos j₁ hm).1, (kacTheta_I_zero_re_pos j₂ hm).1]

private lemma c2MinQHRNumMinus_neg1_zero_ne_zero :
    c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0 ≠ 0 := by
  rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
  simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  rw [htoNat]
  have he1 : cexp (π * I * ((1 : ℕ) : ℂ)) = -1 := by simp
  have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
    rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  rw [he1, he2, neg_one_mul, sub_neg_eq_add, one_mul]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (kacTheta_I_zero_add_ne_zero _ _ (by norm_num))) ?_
  refine kacTheta_I_sub_ne_zero_of_dom_left (by norm_num) (by decide) (by decide) 0 ?_
  have h1 : Real.exp (-(π * (((2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) = 1 := by
    norm_num
  have h2 : Real.exp (-(π * ((-(2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 100 := by
    have : -(π * ((-(2 : ℕ) - (-1 + 3) : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(2 * π) := by
      push_cast; ring
    rw [this]; exact exp_neg_two_pi_lt
  linarith

private lemma c2MinQHRNumMinus_zero_level_ne_zero :
    c2MinQHRNumMinus 0 1 2 UpperHalfPlane.I 0 0 ≠ 0 := by
  rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
  simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((0 : ℤ) + 3).toNat = 6 := by decide
  rw [htoNat]
  have he1 : cexp (π * I * ((1 : ℕ) : ℂ)) = -1 := by simp
  have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
    rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  rw [he1, he2, neg_one_mul, sub_neg_eq_add, one_mul]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (kacTheta_I_zero_add_ne_zero _ _ (by norm_num))) ?_
  refine kacTheta_I_sub_ne_zero_of_dom_left (by norm_num) (by decide) (by decide) 0 ?_
  have h1 : (1 / 5 : ℝ) < Real.exp (-(π * (((2 : ℕ) - (0 + 3) : ℤ) : ℝ) ^ 2 /
      (2 * (6 : ℕ)))) := by
    refine lt_trans exp_neg_pi_div_two_gt (Real.exp_lt_exp.mpr ?_)
    have := Real.pi_pos; push_cast; linarith
  have h2 : Real.exp (-(π * ((-(2 : ℕ) - (0 + 3) : ℤ) : ℝ) ^ 2 / (2 * (6 : ℕ)))) < 1 / 50 := by
    refine lt_trans (Real.exp_lt_exp.mpr ?_) exp_neg_25_pi_div_sixteen_lt
    have := Real.pi_pos; push_cast; linarith
  linarith

/-! ### 6. Erratum 6: Missing Leading Minus Sign in Proposition 5.1(1) -/

/-- Counterexample to the printed statement of Proposition 5.1(1) (`prop:2025-720a`, L2142):
at $K = -1$, $(n_1, n_2) = (1, 2)$, $(\tau, z, t) = (i, 0, 0)$, the minimal QHR `+`-numerator is
nonzero and equals the negative of the printed theta product. -/
theorem erratum_prop_5_1_missing_minus_sign :
    admissibleWeight (-1 : ℚ) 1 2 ∈ admissibleWeightSet 1 (-1 : ℚ) ∧
    c2MinPrintedQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 ≠
      (extendedKacTheta 3 4 UpperHalfPlane.I 0 0 - extendedKacTheta 1 4 UpperHalfPlane.I 0 0) *
        (extendedKacTheta 0 4 UpperHalfPlane.I 0 0 -
          extendedKacTheta (-4) 4 UpperHalfPlane.I 0 0) := by
  refine ⟨by
    have h := (mem_admissibleWeightSet_one_iff (K := -1) (by norm_num)
      (Λ := admissibleWeight (-1 : ℚ) 1 2)).mpr
      ⟨1, 2, by decide, by decide, by decide, by decide, by decide, rfl⟩
    simpa using h, ?_⟩
  intro heq
  have htrue := c2MinPrintedQHRNumPlus_eq_extendedKacTheta (K := -1) (by norm_num) 1 2
    UpperHalfPlane.I 0 0
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  have ha : ((1 : ℕ) + (-1 + 3) : ℤ) = 3 := by decide
  have hb : (-(1 : ℕ) + (-1 + 3) : ℤ) = 1 := by decide
  have hc : ((2 : ℕ) - (-1 + 3) : ℤ) = 0 := by decide
  have hd : (-(2 : ℕ) - (-1 + 3) : ℤ) = -4 := by decide
  rw [htoNat, ha, hb, hc, hd] at htrue
  have h0 : c2MinPrintedQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 = 0 := by
    linear_combination (heq + htrue) / 2
  rw [c2MinPrintedQHRNumPlus_eq_cov, mul_zero] at h0
  exact c2MinQHRNumPlus_neg1_ne_zero 0 h0

/-! ### 7. Erratum 7: Sign, Parity, Level, and Label Discrepancies in Proposition 5.2 -/

/-- Counterexample to the printed overall sign of Proposition 5.2(1)(i) (`eqn:2025-724b1`) and
Proposition 5.2(2)(i) (`eqn:2025-724c1`) at $K = -1$, $(n_1, n_2) = (1, 2)$, $(\tau, z, t) =
(i, 0, 0)$. -/
theorem erratum_prop_5_2_overall_sign :
    4 * c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 ≠
      funcComboEvenPlus (-1) (-(1 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenMinus (-1) (-(2 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 ∧
    4 * c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0 ≠
      cexp (π * I / 2 * ((1 : ℂ) - (2 : ℂ))) *
        funcComboOddPlus (-1) (-(1 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenMinus (-1) (-(2 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 := by
  constructor
  · intro heq
    have htrue := four_mul_c2MinQHRNumPlus_eq (K := -1) (by norm_num) 1 2 UpperHalfPlane.I 0 0
    rw [zero_div] at htrue
    have h0 : 4 * c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 = 0 := by
      linear_combination (heq + htrue) / 2
    exact mul_ne_zero (by norm_num) (c2MinQHRNumPlus_neg1_ne_zero 0) h0
  · intro heq
    have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
    have htrue := four_mul_c2MinQHRNumMinus_eq (K := -1) (by norm_num) odd_one hev2
      UpperHalfPlane.I 0 0
    rw [zero_div] at htrue
    push_cast at htrue
    rw [show (-(1 : ℕ) + (-1 + 3) : ℤ) = 1 by decide,
      show (-(2 : ℕ) + (-1 + 3) : ℤ) = 0 by decide] at heq
    have h0 : 4 * c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0 = 0 := by
      linear_combination (heq + htrue) / 2
    exact mul_ne_zero (by norm_num) c2MinQHRNumMinus_neg1_zero_ne_zero h0

/-- Counterexample to the missing parity hypothesis ($n_1$ odd, $n_2$ even) in Proposition 5.2(2)(i)
(`eqn:2025-724c1`): at $K = -1$, $(n_1, n_2) = (2, 1)$ (which belongs to $P_{-1}^+(S_{(1)}^\vee)$),
the LHS has strictly negative imaginary part at $(\tau, z, t) = (i, 0, 0)$ whereas the sign-fixed
RHS has strictly positive imaginary part. -/
theorem erratum_prop_5_2_missing_parity :
    admissibleWeight (-1 : ℚ) 2 1 ∈ admissibleWeightSet 1 (-1 : ℚ) ∧
    4 * c2MinQHRNumMinus (-1) 2 1 UpperHalfPlane.I 0 0 ≠
      -cexp (π * I / 2 * ((2 : ℂ) - (1 : ℂ))) *
        funcComboOddPlus (-1) (-(2 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenMinus (-1) (-(1 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 := by
  refine ⟨by
    have h := (mem_admissibleWeightSet_one_iff (K := -1) (by norm_num)
      (Λ := admissibleWeight (-1 : ℚ) 2 1)).mpr
      ⟨2, 1, by decide, by decide, by decide, by decide, by decide, rfl⟩
    simpa using h, ?_⟩
  have hreal : ∀ j : ℤ, (kacTheta j 4 UpperHalfPlane.I 0).im = 0 :=
    fun j ↦ (kacTheta_I_zero_re_pos j (by norm_num)).2
  have hpos : ∀ j : ℤ, 0 < (kacTheta j 4 UpperHalfPlane.I 0).re :=
    fun j ↦ (kacTheta_I_zero_re_pos j (by norm_num)).1
  have h40 : (kacTheta 4 4 UpperHalfPlane.I 0).re < (kacTheta 0 4 UpperHalfPlane.I 0).re := by
    have h4 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := 4) (by decide) 0
    have h0 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := 0) (by decide) 0
    rw [kacTheta_zero_term_eq 4 (by norm_num) 0] at h4
    rw [kacTheta_zero_term_eq 0 (by norm_num) 0] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h4 h0
    simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, neg_zero,
      Real.exp_zero] at h0
    have h4re : (kacTheta 4 4 UpperHalfPlane.I 0).re -
        Real.exp (-(π * ((4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 40 := by
      have := Complex.re_le_norm (kacTheta 4 4 UpperHalfPlane.I 0 -
        ((Real.exp (-(π * ((4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    have h0re : 1 - (kacTheta 0 4 UpperHalfPlane.I 0).re < 1 / 40 := by
      have := Complex.re_le_norm (((1 : ℝ) : ℂ) - kacTheta 0 4 UpperHalfPlane.I 0)
      rw [norm_sub_rev] at this
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    have he4 : Real.exp (-(π * ((4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 100 := by
      have : -(π * ((4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(2 * π) := by push_cast; ring
      rw [this]; exact exp_neg_two_pi_lt
    linarith
  have hm3m1 :
      (kacTheta (-3) 4 UpperHalfPlane.I 0).re < (kacTheta (-1) 4 UpperHalfPlane.I 0).re := by
    have h3 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := -3) (by decide) 0
    have h1 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := -1) (by decide) 0
    rw [kacTheta_zero_term_eq (-3) (by norm_num) 0] at h3
    rw [kacTheta_zero_term_eq (-1) (by norm_num) 0] at h1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h3 h1
    have h3re : (kacTheta (-3) 4 UpperHalfPlane.I 0).re -
        Real.exp (-(π * ((-3 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 40 := by
      have := Complex.re_le_norm (kacTheta (-3) 4 UpperHalfPlane.I 0 -
        ((Real.exp (-(π * ((-3 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) : ℝ) : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    have h1re : Real.exp (-(π * ((-1 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) -
        (kacTheta (-1) 4 UpperHalfPlane.I 0).re < 1 / 40 := by
      have := Complex.re_le_norm (((Real.exp (-(π * ((-1 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) : ℝ) : ℂ) -
        kacTheta (-1) 4 UpperHalfPlane.I 0)
      rw [norm_sub_rev] at this
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    have he3 : Real.exp (-(π * ((-3 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 20 := by
      have : -(π * ((-3 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(9 * π / 8) := by push_cast; ring
      rw [this]; exact exp_neg_nine_pi_div_eight_lt
    have he1 : (1 / 2 : ℝ) < Real.exp (-(π * ((-1 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) := by
      have : -(π * ((-1 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(π / 8) := by push_cast; ring
      rw [this]; exact exp_neg_pi_div_eight_gt
    linarith
  have hLHS_im : (4 * c2MinQHRNumMinus (-1) 2 1 UpperHalfPlane.I 0 0).im < 0 := by
    rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
    simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    have ha : ((2 : ℕ) + (-1 + 3) : ℤ) = 4 := by decide
    have hb : (-(2 : ℕ) + (-1 + 3) : ℤ) = 0 := by decide
    have hc : ((1 : ℕ) - (-1 + 3) : ℤ) = -1 := by decide
    have hd : (-(1 : ℕ) - (-1 + 3) : ℤ) = -3 := by decide
    have he0 : cexp (π * I / 2 * (((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ))) = -I := by
      rw [show π * I / 2 * (((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) = -((π / 2 : ℂ) * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have he2 : cexp (π * I * ((2 : ℕ) : ℂ)) = 1 := by
      rw [show π * I * ((2 : ℕ) : ℂ) = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]
    have he1 : cexp (-π * I * ((1 : ℕ) : ℂ)) = -1 := by
      rw [show -π * I * ((1 : ℕ) : ℂ) = -(π * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg_one]
    rw [htoNat, ha, hb, hc, hd, he0, he2, he1]
    simp only [neg_neg, one_mul, neg_one_mul, sub_neg_eq_add, Complex.mul_im, Complex.mul_re,
      Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hreal]
    nlinarith [hpos (-1), hpos (-3)]
  have hRHS_im :
      0 < (-cexp (π * I / 2 * ((2 : ℂ) - (1 : ℂ))) *
        funcComboOddPlus (-1) (-(2 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenMinus (-1) (-(1 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0).im := by
    have he0 : cexp (π * I / 2 * ((2 : ℂ) - (1 : ℂ))) = I := by
      rw [show π * I / 2 * ((2 : ℂ) - 1) = (π / 2 : ℂ) * I by ring, Complex.exp_pi_div_two_mul_I]
    have hj0 : (-(2 : ℕ) + (-1 + 3) : ℤ) = 0 := by decide
    have hj1 : (-(1 : ℕ) + (-1 + 3) : ℤ) = 1 := by decide
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    have hodd : funcComboOddPlus (-1) 0 UpperHalfPlane.I 0 0 =
        2 * (kacTheta 0 4 UpperHalfPlane.I 0 + kacTheta 4 4 UpperHalfPlane.I 0) := by
      rw [funcComboOddPlus_def]; dsimp only
      rw [htoNat]
      simp only [funcF_apply, ite_true, Bool.false_eq_true, ite_false, neg_zero, zero_add,
        Nat.cast_ofNat, extendedKacTheta_apply, mul_zero, Complex.exp_zero, one_mul]
      ring
    have heven : funcComboEvenMinus (-1) 1 UpperHalfPlane.I 0 0 =
        2 * (kacTheta (-3) 4 UpperHalfPlane.I 0 - kacTheta (-1) 4 UpperHalfPlane.I 0) := by
      rw [funcComboEvenMinus_def]; dsimp only
      rw [htoNat]
      simp only [funcF_apply, ite_true, Bool.false_eq_true, ite_false, extendedKacTheta_apply,
        mul_zero, Complex.exp_zero, one_mul]
      have h5 : kacTheta ((1 : ℤ) + (4 : ℕ)) 4 UpperHalfPlane.I 0 =
          kacTheta (-3) 4 UpperHalfPlane.I 0 := by
        have h := kacTheta_add_two_mul (-3) 4 UpperHalfPlane.I 0
        have hidx : (-3 : ℤ) + 2 * ((4 : ℕ) : ℤ) = (1 : ℤ) + (4 : ℕ) := by decide
        rw [hidx] at h
        exact h
      rw [h5]; ring
    rw [he0, hj0, hj1, hodd, heven]
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.add_im,
      Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hreal]
    nlinarith [hpos 0, hpos 4]
  intro heq
  have him := congrArg Complex.im heq
  linarith

/-- Counterexample to the missing odd-$K$ hypothesis in Proposition 5.2(2)(ii) (`eqn:2025-724c2`):
at even level $K = 0$, $(n_1, n_2) = (1, 2)$, the true factor $(-1)^{K+3} = -1$ differs in sign
from $+1$. -/
theorem erratum_prop_5_2_missing_odd_K :
    admissibleWeight (0 : ℚ) 1 2 ∈ admissibleWeightSet 1 (0 : ℚ) ∧
    4 * c2MinQHRNumMinus 0 5 2 UpperHalfPlane.I 0 0 ≠
      cexp (π * I / 2 * ((1 : ℂ) - (2 : ℂ))) *
        funcComboOddMinus 0 (-(1 : ℕ) + (0 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenMinus 0 (-(2 : ℕ) + (0 + 3)) UpperHalfPlane.I 0 0 := by
  refine ⟨by
    have h := (mem_admissibleWeightSet_one_iff (K := 0) (by norm_num)
      (Λ := admissibleWeight (0 : ℚ) 1 2)).mpr
      ⟨1, 2, by decide, by decide, by decide, by decide, by decide, rfl⟩
    simpa using h, ?_⟩
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have htrue := four_mul_c2MinQHRNumMinus_reflect_left (K := 0) (by norm_num)
    (n₁ := 1) (n₂ := 2) (by decide) odd_one hev2 UpperHalfPlane.I 0 0
  have hsub : 2 * ((0 : ℤ) + 3).toNat - 1 = 5 := by decide
  rw [hsub, zero_div] at htrue
  have hpow : (-1 : ℂ) ^ ((0 : ℤ) + 3) = -1 := by norm_num
  rw [hpow] at htrue
  push_cast at htrue
  intro heq
  rw [show (-(1 : ℕ) + (0 + 3) : ℤ) = 2 by decide,
    show (-(2 : ℕ) + (0 + 3) : ℤ) = 1 by decide] at heq
  have h0 : 4 * c2MinQHRNumMinus 0 5 2 UpperHalfPlane.I 0 0 = 0 := by
    linear_combination (heq + htrue) / 2
  have hne : c2MinQHRNumMinus 0 5 2 UpperHalfPlane.I 0 0 ≠ 0 := by
    rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
    simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
    have htoNat : 2 * ((0 : ℤ) + 3).toNat = 6 := by decide
    rw [htoNat]
    have he5 : cexp (π * I * ((5 : ℕ) : ℂ)) = -1 := by
      have : π * I * ((5 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * (2 * π * I) + π * I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]
    have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
      rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one]
    rw [he5, he2, neg_one_mul, sub_neg_eq_add, one_mul]
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (kacTheta_I_zero_add_ne_zero _ _ (by norm_num))) ?_
    refine kacTheta_I_sub_ne_zero_of_dom_left (by norm_num) (by decide) (by decide) 0 ?_
    have h1 : (1 / 5 : ℝ) < Real.exp (-(π * (((2 : ℕ) - (0 + 3) : ℤ) : ℝ) ^ 2 /
        (2 * (6 : ℕ)))) := by
      refine lt_trans exp_neg_pi_div_two_gt (Real.exp_lt_exp.mpr ?_)
      have := Real.pi_pos; push_cast; linarith
    have h2 : Real.exp (-(π * ((-(2 : ℕ) - (0 + 3) : ℤ) : ℝ) ^ 2 / (2 * (6 : ℕ)))) < 1 / 50 := by
      refine lt_trans (Real.exp_lt_exp.mpr ?_) exp_neg_25_pi_div_sixteen_lt
      have := Real.pi_pos; push_cast; linarith
    linarith
  exact mul_ne_zero (by norm_num) hne h0

/-- Counterexample to the misprinted `(+)` label on the LHS of Proposition 5.2(2)(iii)
(`eqn:2025-724c3`, L2573): at $K = -1$, $(n_1, n_2) = (1, 2)$, $(\tau, z, t) = (i, 0, 0)$, the
`+`-numerator is real and nonzero whereas the RHS is purely imaginary. -/
theorem erratum_prop_5_2_misprinted_plus_lhs :
    4 * c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 ≠
      -cexp (π * I / 2 * ((1 : ℂ) - (2 : ℂ))) *
        funcComboOddPlus (-1) (-(1 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 *
        funcComboEvenPlus (-1) (-(2 : ℕ) + (-1 + 3)) UpperHalfPlane.I 0 0 := by
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hRHS := four_mul_c2MinQHRNumMinus_reflect_right (K := -1) (by norm_num)
    (n₁ := 1) (n₂ := 2) (by decide) odd_one hev2 UpperHalfPlane.I 0 0
  have hsub : 2 * ((-1 : ℤ) + 3).toNat - 2 = 2 := by decide
  rw [hsub, zero_div] at hRHS
  have hpow : (-1 : ℂ) ^ ((-1 : ℤ) + 3) = 1 := by norm_num
  rw [hpow, one_mul] at hRHS
  push_cast at hRHS
  intro heq
  rw [show (-(1 : ℕ) + (-1 + 3) : ℤ) = 1 by decide,
    show (-(2 : ℕ) + (-1 + 3) : ℤ) = 0 by decide] at heq
  have hpm : c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 =
      -c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0 := by
    have h4 : (4 : ℂ) * c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0 =
        (4 : ℂ) * (-c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0) := by
      linear_combination heq + hRHS
    exact mul_left_cancel₀ (by norm_num) h4
  have hreal : ∀ j : ℤ, (kacTheta j 4 UpperHalfPlane.I 0).im = 0 :=
    fun j ↦ (kacTheta_I_zero_re_pos j (by norm_num)).2
  have hP_im : (c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0).im = 0 := by
    rw [c2MinQHRNumPlus_eq_extendedKacTheta (by norm_num)]
    simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    rw [htoNat]
    simp only [Complex.mul_im, Complex.neg_im, Complex.sub_im, hreal, sub_self, mul_zero, zero_mul,
      add_zero, neg_zero]
  have hM_re : (c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I 0 0).re = 0 := by
    rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
    simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
    have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
    rw [htoNat]
    have he0 : cexp (π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))) = I := by
      rw [show π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have he1 : cexp (π * I * ((1 : ℕ) : ℂ)) = -1 := by simp
    have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
      rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one]
    rw [he0, he1, he2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, hreal]
    ring
  have hP_re : (c2MinQHRNumPlus (-1) 1 2 UpperHalfPlane.I 0 0).re = 0 := by
    rw [hpm, Complex.neg_re, hM_re, neg_zero]
  exact c2MinQHRNumPlus_neg1_ne_zero 0 (Complex.ext hP_re hP_im)

/-! ### 8. Erratum 8: Odd-$K$, Sign Error, and $t$-Factor Discrepancies in Propositions 5.3 & 5.5 -/

/-- Counterexample to the missing odd-$K$ hypothesis in Proposition 5.3(2)(i) (`prop:2025-725a`):
at even level $K = 0$, $(n_1, n_2) = (1, 2)$, the $T$-transformation carries multiplier $i$ rather
than $\pm 1$. -/
theorem erratum_prop_5_3_missing_odd_K :
    admissibleWeight (0 : ℚ) 1 2 ∈ admissibleWeightSet 1 (0 : ℚ) ∧
    ∀ s : ℂ, (s = 1 ∨ s = -1) →
      kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRNumPlus 0 1 2)
          UpperHalfPlane.I 0 0 ≠
        s * cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ))) *
          c2MinQHRNumMinus 0 1 2 UpperHalfPlane.I 0 0 := by
  refine ⟨by
    have h := (mem_admissibleWeightSet_one_iff (K := 0) (by norm_num)
      (Λ := admissibleWeight (0 : ℚ) 1 2)).mpr
      ⟨1, 2, by decide, by decide, by decide, by decide, by decide, rfl⟩
    simpa using h, ?_⟩
  have hT :
      kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.T (c2MinQHRNumPlus 0 1 2)
          UpperHalfPlane.I 0 0 =
        I * cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ))) *
          c2MinQHRNumMinus 0 1 2 UpperHalfPlane.I 0 0 := by
    rw [ModularForm.kacSlash_T, c2MinQHRNumPlus_eq_extendedKacTheta (by norm_num),
      c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
    simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
    have htoNat : 2 * ((0 : ℤ) + 3).toNat = 6 := by decide
    rw [htoNat]
    have hkt : ∀ j : ℤ,
        kacTheta j 6 ((1 : ℝ) +ᵥ UpperHalfPlane.I) 0 =
          cexp (π * I * (j : ℂ) ^ 2 / (2 * (6 : ℕ))) * kacTheta j 6 UpperHalfPlane.I 0 :=
      fun j ↦ kacTheta_T (by norm_num : 0 < 6) j UpperHalfPlane.I 0
    rw [hkt, hkt, hkt, hkt]
    have h4 : cexp (π * I * (((1 : ℕ) + (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
        cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : cexp (π * I * (((-(1 : ℕ) : ℤ) + (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
        -cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) := by
      have : cexp (π * I * (((-(1 : ℕ) : ℤ) + (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
          cexp (-(π * I)) * (cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) *
            cexp (3 * π * I / 4)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]; ring
    have hm1 : cexp (π * I * (((2 : ℕ) - (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
        cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm5 : cexp (π * I * ((-(2 : ℕ) - (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
        cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4) := by
      have : cexp (π * I * ((-(2 : ℕ) - (0 + 3) : ℤ) : ℂ) ^ 2 / (2 * (6 : ℕ))) =
          cexp (2 * π * I) * (cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) *
            cexp (3 * π * I / 4)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, one_mul]
    rw [h4, h2, hm1, hm5]
    have he1 : cexp (π * I * ((1 : ℕ) : ℂ)) = -1 := by simp
    have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
      rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one]
    have he0 : cexp (π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))) = I := by
      rw [show π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = (π / 2 : ℂ) * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hphase :
        cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) *
          (cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4)) =
        -cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      have : cexp (π * I * (1 : ℂ) ^ 2 / 12 + π * I / 2 + 3 * π * I / 4 +
          (π * I * (2 : ℂ) ^ 2 / 12 + -(π * I) + 3 * π * I / 4)) =
        cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ)) + π * I) := by
        congr 1; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [he1, he2, he0]
    have hfactor :
        -(cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) *
              kacTheta ((1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0 -
            -cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) *
              kacTheta (-(1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0) *
          (cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4) *
              kacTheta ((2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0 -
            cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4) *
              kacTheta (-(2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0) =
        -(cexp (π * I * (1 : ℂ) ^ 2 / 12) * cexp (π * I / 2) * cexp (3 * π * I / 4) *
          (cexp (π * I * (2 : ℂ) ^ 2 / 12) * cexp (-(π * I)) * cexp (3 * π * I / 4))) *
          ((kacTheta ((1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0 +
              kacTheta (-(1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0) *
            (kacTheta ((2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0 -
              kacTheta (-(2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0)) := by ring
    rw [hfactor, hphase]
    have hI : I * -I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    linear_combination -cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ))) *
      (kacTheta ((1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0 +
        kacTheta (-(1 : ℕ) + (0 + 3)) 6 UpperHalfPlane.I 0) *
      (kacTheta ((2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0 -
        kacTheta (-(2 : ℕ) - (0 + 3)) 6 UpperHalfPlane.I 0) * hI
  intro s hs heq
  rw [hT] at heq
  have hne : cexp (π * I * ((1 : ℂ) ^ 2 + (2 : ℂ) ^ 2) / (4 * ((0 : ℤ) + 3 : ℂ))) *
      c2MinQHRNumMinus 0 1 2 UpperHalfPlane.I 0 0 ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) c2MinQHRNumMinus_zero_level_ne_zero
  have hIs : I = s := mul_right_cancel₀ hne (by linear_combination heq)
  rcases hs with rfl | rfl
  · have := congrArg Complex.im hIs; norm_num at this
  · have := congrArg Complex.im hIs; norm_num at this

private lemma minQHRNumMinus_diff_ne_zero :
    c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I (1 / 4) 0 +
      cexp (-π * I / 4) * c2MinQHRNumMinus (-1) 3 2 UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
  rw [c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num),
    c2MinQHRNumMinus_eq_extendedKacTheta (by norm_num)]
  simp only [extendedKacTheta_apply, zero_div, mul_zero, Complex.exp_zero, one_mul]
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  rw [htoNat]
  have he1 : cexp (π * I * ((1 : ℕ) : ℂ)) = -1 := by simp [Complex.exp_pi_mul_I]
  have he3 : cexp (π * I * ((3 : ℕ) : ℂ)) = -1 := by
    have : π * I * ((3 : ℕ) : ℂ) = 2 * π * I + π * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  have he2 : cexp (-π * I * ((2 : ℕ) : ℂ)) = 1 := by
    rw [show -π * I * ((2 : ℕ) : ℂ) = -(2 * π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  have hp1 : cexp (π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))) = I := by
    rw [show π * I / 2 * (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = (π / 2 : ℂ) * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hp3 : cexp (π * I / 2 * (((2 : ℕ) : ℂ) - ((3 : ℕ) : ℂ))) = -I := by
    rw [show π * I / 2 * (((2 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) = -((π / 2 : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have h5 : kacTheta (((3 : ℕ) : ℤ) + (-1 + 3)) 4 UpperHalfPlane.I (1 / 4) =
      kacTheta (-3) 4 UpperHalfPlane.I (1 / 4) := by
    have h := kacTheta_add_two_mul (-3) 4 UpperHalfPlane.I (1 / 4)
    have hidx : (-3 : ℤ) + 2 * ((4 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) + (-1 + 3) := by decide
    rw [hidx] at h
    exact h
  rw [he1, he3, he2, hp1, hp3, h5]
  have hfac :
      -I * (kacTheta ((1 : ℕ) + (-1 + 3)) 4 UpperHalfPlane.I (1 / 4) -
              -1 * kacTheta (-(1 : ℕ) + (-1 + 3)) 4 UpperHalfPlane.I (1 / 4)) *
            (kacTheta ((2 : ℕ) - (-1 + 3)) 4 UpperHalfPlane.I (1 / 4) -
              1 * kacTheta (-(2 : ℕ) - (-1 + 3)) 4 UpperHalfPlane.I (1 / 4)) +
        cexp (-π * I / 4) *
          (- -I * (kacTheta (-3) 4 UpperHalfPlane.I (1 / 4) -
              -1 * kacTheta (-(3 : ℕ) + (-1 + 3)) 4 UpperHalfPlane.I (1 / 4)) *
            (kacTheta ((2 : ℕ) - (-1 + 3)) 4 UpperHalfPlane.I (1 / 4) -
              1 * kacTheta (-(2 : ℕ) - (-1 + 3)) 4 UpperHalfPlane.I (1 / 4))) =
      (-I * (kacTheta 3 4 UpperHalfPlane.I (1 / 4) + kacTheta 1 4 UpperHalfPlane.I (1 / 4)) +
          cexp (-π * I / 4) * I *
            (kacTheta (-3) 4 UpperHalfPlane.I (1 / 4) + kacTheta (-1) 4 UpperHalfPlane.I (1 / 4))) *
        (kacTheta 0 4 UpperHalfPlane.I (1 / 4) - kacTheta (-4) 4 UpperHalfPlane.I (1 / 4)) := by
    have ha : ((1 : ℕ) + (-1 + 3) : ℤ) = 3 := by decide
    have hb : (-(1 : ℕ) + (-1 + 3) : ℤ) = 1 := by decide
    have hc : (-(3 : ℕ) + (-1 + 3) : ℤ) = -1 := by decide
    have hd : ((2 : ℕ) - (-1 + 3) : ℤ) = 0 := by decide
    have he : (-(2 : ℕ) - (-1 + 3) : ℤ) = -4 := by decide
    rw [ha, hb, hc, hd, he]; ring
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · have h1 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := 1) (by decide) (1 / 4)
    have hm1 :=
      norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := -1) (by decide) (1 / 4)
    have h3 := norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := 3) (by decide) (1 / 4)
    have hm3 :=
      norm_kacTheta_I_sub_zero_term_lt (m := 4) (by norm_num) (j := -3) (by decide) (1 / 4)
    rw [kacTheta_zero_term_eq 1 (by norm_num) (1 / 4)] at h1
    rw [kacTheta_zero_term_eq (-1) (by norm_num) (1 / 4)] at hm1
    rw [kacTheta_zero_term_eq 3 (by norm_num) (1 / 4)] at h3
    rw [kacTheta_zero_term_eq (-3) (by norm_num) (1 / 4)] at hm3
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] at h1 hm1 h3 hm3
    set e1 : ℂ := ((Real.exp (-(π / 8)) : ℝ) : ℂ) * cexp (π * I / 4)
    set em1 : ℂ := ((Real.exp (-(π / 8)) : ℝ) : ℂ) * cexp (-π * I / 4)
    have h1' : ‖kacTheta 1 4 UpperHalfPlane.I (1 / 4) - e1‖ < 1 / 40 := by
      simp only [e1]
      rw [show -(π / 8) = -(π * 1 ^ 2 / (2 * 4)) by ring,
        show π * I / 4 = π * I * 1 * (1 / 4) by ring]
      exact h1
    have hm1' : ‖kacTheta (-1) 4 UpperHalfPlane.I (1 / 4) - em1‖ < 1 / 40 := by
      simp only [em1]
      rw [show -(π / 8) = -(π * (-1) ^ 2 / (2 * 4)) by ring,
        show -π * I / 4 = π * I * -1 * (1 / 4) by ring]
      exact hm1
    have hnorm3 : ‖kacTheta 3 4 UpperHalfPlane.I (1 / 4)‖ < 3 / 40 := by
      have h0 : ‖((Real.exp (-(π * 3 ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * 3 * (1 / 4))‖ =
          Real.exp (-(9 * π / 8)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
        have hre : (π * I * 3 * (1 / 4 : ℂ)).re = 0 := by
          have : (((3 * π / 4 : ℝ) : ℂ) * I) = π * I * 3 * (1 / 4 : ℂ) := by push_cast; ring
          rw [← this]; simp
        rw [hre, Real.exp_zero, mul_one]; congr 1; ring
      have htri := norm_add_le (kacTheta 3 4 UpperHalfPlane.I (1 / 4) -
        ((Real.exp (-(π * 3 ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * 3 * (1 / 4)))
        (((Real.exp (-(π * 3 ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * 3 * (1 / 4)))
      rw [sub_add_cancel, h0] at htri
      linarith [exp_neg_nine_pi_div_eight_lt]
    have hnormm3 : ‖kacTheta (-3) 4 UpperHalfPlane.I (1 / 4)‖ < 3 / 40 := by
      have h0 : ‖((Real.exp (-(π * (-3) ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * (-3) * (1 / 4))‖ =
          Real.exp (-(9 * π / 8)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
        have hre : (π * I * (-3) * (1 / 4 : ℂ)).re = 0 := by
          have : (((-3 * π / 4 : ℝ) : ℂ) * I) = π * I * (-3) * (1 / 4 : ℂ) := by push_cast; ring
          rw [← this]; simp
        rw [hre, Real.exp_zero, mul_one]; congr 1; ring
      have htri := norm_add_le (kacTheta (-3) 4 UpperHalfPlane.I (1 / 4) -
        ((Real.exp (-(π * (-3) ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * (-3) * (1 / 4)))
        (((Real.exp (-(π * (-3) ^ 2 / (2 * 4))) : ℝ) : ℂ) * cexp (π * I * (-3) * (1 / 4)))
      rw [sub_add_cancel, h0] at htri
      linarith [exp_neg_nine_pi_div_eight_lt]
    have hunit : ‖cexp (-π * I / 4) * I‖ = 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : (-π * I / 4 : ℂ).re = 0 := by
        have : (((-(π / 4) : ℝ) : ℂ) * I) = -π * I / 4 := by push_cast; ring
        rw [← this]; simp
      rw [hre, Real.exp_zero]
    set main : ℂ := -I * e1 + cexp (-π * I / 4) * I * em1
    have hmain_re : 1 / 2 < main.re := by
      have h1e : cexp (-π * I / 4) * I * em1 = ((Real.exp (-(π / 8)) : ℝ) : ℂ) := by
        simp only [em1]
        have hmul : cexp (-π * I / 4) * I * cexp (-π * I / 4) = 1 := by
          have : cexp (-π * I / 4) * cexp (-π * I / 4) = -I := by
            rw [← Complex.exp_add, show -π * I / 4 + -π * I / 4 = -((π / 2 : ℂ) * I) by ring,
              Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
          calc cexp (-π * I / 4) * I * cexp (-π * I / 4)
              = I * (cexp (-π * I / 4) * cexp (-π * I / 4)) := by ring
            _ = I * (-I) := by rw [this]
            _ = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        calc cexp (-π * I / 4) * I * (((Real.exp (-(π / 8)) : ℝ) : ℂ) * cexp (-π * I / 4))
            = ((Real.exp (-(π / 8)) : ℝ) : ℂ) * (cexp (-π * I / 4) * I * cexp (-π * I / 4)) := by
                ring
          _ = ((Real.exp (-(π / 8)) : ℝ) : ℂ) := by rw [hmul, mul_one]
      have h2e : (-I * e1).re = Real.exp (-(π / 8)) * (√2 / 2) := by
        simp only [e1]
        have heq : cexp (π * I / 4) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
          have h := Complex.exp_mul_I (π / 4 : ℂ)
          rw [show (π / 4 : ℂ) * I = π * I / 4 by ring] at h
          rw [h]
          have hcos : Complex.cos (π / 4 : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
            rw [show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos,
              Real.cos_pi_div_four]
          have hsin : Complex.sin (π / 4 : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
            rw [show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin,
              Real.sin_pi_div_four]
          rw [hcos, hsin]
        rw [heq]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp only [main, Complex.add_re, h1e, Complex.ofReal_re, h2e]
      have hpos : 0 < Real.exp (-(π / 8)) * (√2 / 2) := by positivity
      linarith [exp_neg_pi_div_eight_gt]
    intro h0
    have hdiff : main =
        -(-I * kacTheta 3 4 UpperHalfPlane.I (1 / 4) +
          (-I) * (kacTheta 1 4 UpperHalfPlane.I (1 / 4) - e1) +
          cexp (-π * I / 4) * I * kacTheta (-3) 4 UpperHalfPlane.I (1 / 4) +
          (cexp (-π * I / 4) * I) * (kacTheta (-1) 4 UpperHalfPlane.I (1 / 4) - em1)) := by
      simp only [main]
      linear_combination h0
    have hle : ‖main‖ < 1 / 4 := by
      rw [hdiff, norm_neg]
      have t1 := norm_add_le
        (-I * kacTheta 3 4 UpperHalfPlane.I (1 / 4) +
          (-I) * (kacTheta 1 4 UpperHalfPlane.I (1 / 4) - e1) +
          cexp (-π * I / 4) * I * kacTheta (-3) 4 UpperHalfPlane.I (1 / 4))
        ((cexp (-π * I / 4) * I) * (kacTheta (-1) 4 UpperHalfPlane.I (1 / 4) - em1))
      have t2 := norm_add_le
        (-I * kacTheta 3 4 UpperHalfPlane.I (1 / 4) +
          (-I) * (kacTheta 1 4 UpperHalfPlane.I (1 / 4) - e1))
        (cexp (-π * I / 4) * I * kacTheta (-3) 4 UpperHalfPlane.I (1 / 4))
      have t3 := norm_add_le
        (-I * kacTheta 3 4 UpperHalfPlane.I (1 / 4))
        ((-I) * (kacTheta 1 4 UpperHalfPlane.I (1 / 4) - e1))
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, hunit] at t1 t2 t3
      linarith
    have hre_le : main.re ≤ ‖main‖ := Complex.re_le_norm main
    linarith
  · have hq : kacTheta 0 4 UpperHalfPlane.I ((1 / 4 : ℝ) : ℂ) -
        kacTheta (-4) 4 UpperHalfPlane.I ((1 / 4 : ℝ) : ℂ) ≠ 0 := by
      refine kacTheta_I_sub_ne_zero_of_dom_left (m := 4) (by norm_num) (j₁ := 0) (j₂ := -4)
        (by decide) (by decide) (1 / 4) ?_
      have h1 : Real.exp (-(π * ((0 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) = 1 := by norm_num
      have h2 : Real.exp (-(π * ((-4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ)))) < 1 / 100 := by
        have : -(π * ((-4 : ℤ) : ℝ) ^ 2 / (2 * (4 : ℕ))) = -(2 * π) := by push_cast; ring
        rw [this]; exact exp_neg_two_pi_lt
      linarith
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hq

/-- Counterexample to the printed `+` sign in the $(n_1, k_1)$ exponential factor of
Proposition 5.3(1)(ii) (`prop:2025-725a`, L3063) and Proposition 5.5(2)(ii)
(`paper:prop:2025-1105c`, L3747): at $K = -1$, $(n_1, n_2) = (1, 2)$, $(\tau, z, t) = (i, 1/4, 0)$,
both the numerator and character $ST^2S$-transformations fail with `+` (the true factor is `-`). -/
theorem erratum_prop_5_3_and_5_5_minus_sign_error :
    c2MinQHRDenomMinus UpperHalfPlane.I (1 / 4) 0 ≠ 0 ∧
    kacSlash 2 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRNumMinus (-1) 1 2)
        UpperHalfPlane.I (1 / 4) 0 ≠
      (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2 *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
            (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) +
              cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
            (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
              cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
            c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0 ∧
    kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRCharMinus (-1) 1 2)
        UpperHalfPlane.I (1 / 4) 0 ≠
      -I * (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2 *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
            (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) +
              cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
            (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
              cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
            c2MinQHRCharMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0 := by
  have hS1 : (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k) = {1, 3} := by decide
  have hS2 : (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k) = {2} := by decide
  have htoNat : 2 * ((-1 : ℤ) + 3).toNat = 4 := by decide
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hgauss_ne : (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (div_ne_zero (kacGaussSum_ne_zero_of_even (by norm_num) ⟨2, rfl⟩) ?_)
    norm_num
  have hdiff_ne :
      ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
        ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
          2 * cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) *
            (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
              cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
            c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
    rw [hS1, hS2]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), Finset.sum_singleton]
    have h22 : cexp (-π * I * ((2 : ℂ) + ((2 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
        cexp (-π * I * ((2 : ℂ) - ((2 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) = -2 := by
      have ha : -π * I * ((2 : ℂ) + ((2 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)) = -(π * I) := by
        push_cast; ring
      have hb : -π * I * ((2 : ℂ) - ((2 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)) = 0 := by
        push_cast; ring
      rw [ha, hb, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one, Complex.exp_zero]; norm_num
    have h11 : cexp (-π * I * ((1 : ℂ) - ((1 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) = 1 := by
      have : -π * I * ((1 : ℂ) - ((1 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have h13 : cexp (-π * I * ((1 : ℂ) - ((3 : ℕ) : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) =
        cexp (-π * I / 4) := by
      congr 1; push_cast; ring
    rw [h22, h11, h13]
    have hrew :
        2 * 1 * -2 * c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I (1 / 4) 0 +
          2 * cexp (-π * I / 4) * -2 * c2MinQHRNumMinus (-1) 3 2 UpperHalfPlane.I (1 / 4) 0 =
        -4 * (c2MinQHRNumMinus (-1) 1 2 UpperHalfPlane.I (1 / 4) 0 +
          cexp (-π * I / 4) * c2MinQHRNumMinus (-1) 3 2 UpperHalfPlane.I (1 / 4) 0) := by ring
    rw [hrew]
    exact mul_ne_zero (by norm_num) minQHRNumMinus_diff_ne_zero
  refine ⟨c2MinQHRDenomMinus_ne_zero_witness, ?_, ?_⟩
  · intro heq
    have htrue := c2MinQHRNumMinus_kacSlash_ST2S (K := -1) (by norm_num) ⟨-1, by norm_num⟩
      odd_one hev2 UpperHalfPlane.I (1 / 4) 0
    dsimp only at htrue
    rw [htoNat] at htrue
    push_cast at htrue
    have hsub : (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2 *
        ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
            2 * cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0 = 0 := by
      have hdiff_sum :
          (∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) +
                cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) -
          (∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) =
          ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              2 * cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
                c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
      rw [← hdiff_sum, mul_sub]
      push_cast at heq ⊢
      linear_combination htrue - heq
    exact mul_ne_zero hgauss_ne hdiff_ne hsub
  · intro heq
    have htrue := c2MinQHRCharMinus_kacSlash_ST2S (K := -1) (by norm_num) ⟨-1, by norm_num⟩
      odd_one hev2 UpperHalfPlane.I (1 / 4) 0
    rw [htoNat] at htrue
    push_cast at htrue
    have hsub : (-I * (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2) *
        ((∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
          ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
            2 * cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) /
          c2MinQHRDenomMinus UpperHalfPlane.I (1 / 4) 0) = 0 := by
      have hdiff_sum :
          (∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) +
                cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRCharMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) -
          (∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
              c2MinQHRCharMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) =
          (∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              2 * cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
                c2MinQHRNumMinus (-1) k₁ k₂ UpperHalfPlane.I (1 / 4) 0) /
            c2MinQHRDenomMinus UpperHalfPlane.I (1 / 4) 0 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        simp only [c2MinQHRCharMinus_apply]; ring
      rw [← hdiff_sum, mul_sub]
      push_cast at heq ⊢
      linear_combination htrue - heq
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hgauss_ne)
      (div_ne_zero hdiff_ne c2MinQHRDenomMinus_ne_zero_witness) hsub

/-- Impossibility theorem for the printed time-rescaled minimal QHR characters
`c2MinPrintedQHRCharPlus` (carrying $e^{4\pi i (K+2) t}$): there is NO $K$-independent function
$Q : \mathbb{C} \to \mathbb{C}$ (in particular not the $C_2$ norm $Q(z) = 2 z^2$) under which
`c2MinPrintedQHRCharPlus K 1 2` satisfies Proposition 5.5(2)(i) simultaneously for the odd levels
$K = -1$ and $K = 1$. -/
theorem erratum_prop_5_5_no_K_indep_Q (Q : ℂ → ℂ) :
    let τ₀ : ℍ := ModularGroup.ST2S⁻¹ • UpperHalfPlane.I
    let z₀ : ℂ := UpperHalfPlane.denom ModularGroup.ST2S τ₀ * (1 / 4)
    ¬ (kacSlash 0 Q ModularGroup.ST2S (c2MinPrintedQHRCharPlus (-1) 1 2) τ₀ z₀ 0 =
        (kacGaussSum 4 / (4 * (((-1 : ℤ) : ℂ) + 3))) ^ 2 *
          ∑ k₁ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 4).filter (fun k : ℕ ↦ Even k),
              (-1 : ℂ) ^ (((1 : ℤ) + 2 + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
                (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) +
                  cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((-1 : ℤ) : ℂ) + 3)))) *
                c2MinPrintedQHRCharPlus (-1) k₁ k₂ τ₀ z₀ 0 ∧
       kacSlash 0 Q ModularGroup.ST2S (c2MinPrintedQHRCharPlus 1 1 2) τ₀ z₀ 0 =
        (kacGaussSum 8 / (4 * (((1 : ℤ) : ℂ) + 3))) ^ 2 *
          ∑ k₁ ∈ (Finset.Ioo 0 8).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 8).filter (fun k : ℕ ↦ Even k),
              (-1 : ℂ) ^ (((1 : ℤ) + 2 + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
                (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * (((1 : ℤ) : ℂ) + 3))) +
                  cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * (((1 : ℤ) : ℂ) + 3)))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * (((1 : ℤ) : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * (((1 : ℤ) : ℂ) + 3)))) *
                c2MinPrintedQHRCharPlus 1 k₁ k₂ τ₀ z₀ 0) := by
  intro τ₀ z₀ ⟨hneg1, hpos1⟩
  have hsmul : ModularGroup.ST2S • τ₀ = UpperHalfPlane.I := by simp [τ₀]
  have hd_ne : UpperHalfPlane.denom ModularGroup.ST2S τ₀ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero ModularGroup.ST2S τ₀
  have hz : (UpperHalfPlane.denom ModularGroup.ST2S τ₀)⁻¹ • z₀ = 1 / 4 := by
    simp [z₀, smul_eq_mul]
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hstep : ∀ (K : ℤ) (hK : -1 ≤ K) (hKodd : Odd K)
      (hnum_ne : c2MinQHRNumPlus K 1 2 UpperHalfPlane.I (1 / 4) 0 ≠ 0),
      kacSlash 0 Q ModularGroup.ST2S (c2MinPrintedQHRCharPlus K 1 2) τ₀ z₀ 0 =
        (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 *
          ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k),
              (-1 : ℂ) ^ (((1 : ℤ) + 2 + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
                (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) +
                  cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                c2MinPrintedQHRCharPlus K k₁ k₂ τ₀ z₀ 0 →
      cexp ((-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
        (2 * ((K : ℂ) + 2) * Q z₀ - (2 * (K : ℂ) + 1) * z₀ ^ 2)) = 1 := by
    intro K hK hKodd hnum_ne hEq
    have hRHS :
        (kacGaussSum (2 * (K + 3).toNat) / (4 * ((K : ℂ) + 3))) ^ 2 *
          ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Odd k),
            ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter (fun k : ℕ ↦ Even k),
              (-1 : ℂ) ^ (((1 : ℤ) + 2 + (k₁ : ℤ) + (k₂ : ℤ)) / 2) *
                (cexp (-π * I * ((1 : ℂ) + (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) +
                  cexp (-π * I * ((1 : ℂ) - (k₁ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                (cexp (-π * I * ((2 : ℂ) + (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3))) -
                  cexp (-π * I * ((2 : ℂ) - (k₂ : ℂ)) ^ 2 / (8 * ((K : ℂ) + 3)))) *
                c2MinPrintedQHRCharPlus K k₁ k₂ τ₀ z₀ 0 =
        kacSlash 0 (fun w : ℂ ↦ 2 * w ^ 2) ModularGroup.ST2S (c2MinQHRCharPlus K 1 2) τ₀ z₀ 0 := by
      have hcov := c2MinQHRCharPlus_kacSlash_ST2S hK hKodd odd_one hev2 τ₀ z₀ 0
      push_cast at hcov
      rw [hcov]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [c2MinPrintedQHRCharPlus_eq_cexp_mul hK, mul_zero, Complex.exp_zero, one_mul,
        show (1 : ℤ) + 2 + (k₁ : ℤ) + (k₂ : ℤ) = 3 + (k₁ : ℤ) + (k₂ : ℤ) by ring]
    rw [hRHS] at hEq
    simp only [ModularForm.kacSlash_apply, hsmul, hz, zero_div, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, zero_sub] at hEq
    rw [c2MinPrintedQHRCharPlus_t_eq hK, c2MinQHRCharPlus_t_eq hK] at hEq
    have h0eq : c2MinPrintedQHRCharPlus K 1 2 UpperHalfPlane.I (1 / 4) 0 =
        c2MinQHRCharPlus K 1 2 UpperHalfPlane.I (1 / 4) 0 := by
      rw [c2MinPrintedQHRCharPlus_eq_cexp_mul hK, mul_zero, Complex.exp_zero, one_mul]
    rw [h0eq] at hEq
    have hchar_ne : c2MinQHRCharPlus K 1 2 UpperHalfPlane.I (1 / 4) 0 ≠ 0 := by
      rw [c2MinQHRCharPlus_apply]
      exact div_ne_zero hnum_ne c2MinQHRDenomPlus_ne_zero_witness
    have hexp_eq := mul_right_cancel₀ hchar_ne hEq
    have hdiv := congrArg (fun x ↦ x / cexp (2 * π * I * ((K : ℂ) + 1 / 2) *
      -((ModularGroup.ST2S 1 0 : ℂ) * (2 * z₀ ^ 2) /
        (2 * UpperHalfPlane.denom ModularGroup.ST2S τ₀)))) hexp_eq
    rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at hdiv
    convert hdiv using 2
    rw [ModularGroup.ST2S_apply]
    push_cast
    field_simp [hd_ne]
    ring
  have h1 := hstep (-1) (by norm_num) ⟨-1, by norm_num⟩
    (by simpa using c2MinQHRNumPlus_neg1_ne_zero (1 / 4))
    (by simpa [show 2 * ((-1 : ℤ) + 3).toNat = 4 by decide] using hneg1)
  have h2 := hstep 1 (by norm_num) ⟨0, by norm_num⟩
    (by simpa using c2MinQHRNumPlus_one_ne_zero (1 / 4))
    (by simpa [show 2 * ((1 : ℤ) + 3).toNat = 8 by decide] using hpos1)
  have hcube : (cexp ((-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
      (2 * (((-1 : ℤ) : ℂ) + 2) * Q z₀ - (2 * ((-1 : ℤ) : ℂ) + 1) * z₀ ^ 2))) ^ (3 : ℕ) = 1 := by
    rw [h1, one_pow]
  rw [← Complex.exp_nat_mul] at hcube
  have hcomb :
      cexp (((3 : ℕ) : ℂ) * ((-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
          (2 * (((-1 : ℤ) : ℂ) + 2) * Q z₀ - (2 * ((-1 : ℤ) : ℂ) + 1) * z₀ ^ 2)) -
        (-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
          (2 * (((1 : ℤ) : ℂ) + 2) * Q z₀ - (2 * ((1 : ℤ) : ℂ) + 1) * z₀ ^ 2)) = 1 := by
    rw [Complex.exp_sub, hcube, h2, div_one]
  have hd : UpperHalfPlane.denom ModularGroup.ST2S τ₀ = (-1 + 2 * I) / 5 := denom_ST2S_inv_I
  have harg :
      ((3 : ℕ) : ℂ) * ((-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
          (2 * (((-1 : ℤ) : ℂ) + 2) * Q z₀ - (2 * ((-1 : ℤ) : ℂ) + 1) * z₀ ^ 2)) -
        (-2 * π * I / UpperHalfPlane.denom ModularGroup.ST2S τ₀) *
          (2 * (((1 : ℤ) : ℂ) + 2) * Q z₀ - (2 * ((1 : ℤ) : ℂ) + 1) * z₀ ^ 2) =
      (3 * π / 20 : ℂ) * (2 + I) := by
    rw [show z₀ = UpperHalfPlane.denom ModularGroup.ST2S τ₀ * (1 / 4) from rfl, hd]
    have hdne : ((-1 + 2 * I) / 5 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hdne2 : (-1 + 2 * I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hI2 : (I : ℂ) ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    push_cast
    field_simp [hdne, hdne2]
    ring_nf
    rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, hI2]; ring, hI2]
    ring
  rw [harg] at hcomb
  refine cexp_ne_one_of_re_ne_zero ?_ hcomb
  have hre : ((3 * (π : ℂ) / 20) * (2 + I)).re = 3 * π / 10 := by
    have : (3 * (π : ℂ) / 20) * (2 + I) =
        ((3 * π / 10 : ℝ) : ℂ) + ((3 * π / 20 : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; simp
  rw [hre]
  positivity

end Papers.arxiv_2512_10556

end
