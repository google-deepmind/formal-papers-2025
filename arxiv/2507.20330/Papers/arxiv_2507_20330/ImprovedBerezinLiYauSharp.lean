/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20330.SpectralFourierDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Improved Berezin–Li–Yau Inequality and Consequences on Pólya's Conjecture

Formalization of Section 2 (and the Dirichlet main theorems of Section 1) of Zaihui Gan, Renjin
Jiang, and Fanghua Lin, *Improved Berezin-Li-Yau inequality and Kröger inequality and consequences*
(`arXiv:2507.20330v2`):

* **Theorem 2.4**: `improved_berezin_li_yau_sharp` — sharp implicit-shift
  Riesz-mean upper bound in terms of the unique bathtub shift `t_0`.
* **Remark 2.5 & Classical BLY (Eq. (1.7))**:
  `improved_berezin_li_yau_strict_lt_classical` and `classical_berezin_li_yau`.
* **Remark 2.6**: `dirichletGammaFactor_gt_one` (uniform lower bound
  `100/99 < (1 - q_n)^{n-1}(2 - q_n)` for all `n \ge 3`) and `tendsto_dirichletGammaFactor_atTop`
  (asymptotic limit `2 e^{-e/4}` as `n \to \infty`).
* **Counterexamples (`BLYK_2025_.tex` line 962 & Eq. (1.14))**:
  `integral_sub_sqrt_mul_eq_one_div_48`, `counterexample_line962_integral_five_div_48`, and
  `counterexample_dirichlet1_not_le_dirichlet2_paper_const`.

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Theorem 2.4: `improved_berezin_li_yau_sharp`.
* Remark 2.5: `improved_berezin_li_yau_strict_lt_classical`,
  `classical_berezin_li_yau`.
* Remark 2.6: `dirichletGammaFactor_gt_one`,
  `tendsto_dirichletGammaFactor_atTop`.

See `README.md#formalization-notes` for `BLYK_2025_.tex` lines 960–962 and Eq. (1.14): the
integral on line 962 equals `\frac{1}{48} J_1^3` rather than `\frac{5}{48} J_1^3`
(`counterexample_line962_integral_five_div_48`), and for every `n \ge 3` the Theorem 2.4 upper
bound exceeds the literal `5n(n+2)/96` expression of Eq. (1.14) for all large `\lambda`
(`counterexample_dirichlet1_not_le_dirichlet2_paper_const`). Replacing `5n(n+2)/96` by `n(n+2)/96`
(`repairedDirichletImprovementConst`) restores Theorem 1.1 and Theorem 2.8 for all `n \ge 3`;
Theorem 2.4, Corollary 2.7, and Corollary 1.2 hold verbatim as stated in the paper.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Interval NNReal Real Topology

/-! ### Part 1: Gamma-Factor Bounds, Remark 2.6, and Theorem 2.4 -/

/-- Auxiliary ratio `q_n = \frac{\sqrt{n+2}}{8 \sqrt{n} \Gamma(1 + n/2)^{2/n}}` appearing in
`C_1(n)` (Eq. (1.14)). -/
@[expose, nolint defsWithUnderscore]
def dirichletGammaRatio (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 2) /
    (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))

/-- Auxiliary Gamma factor `(1 - q_n)^{n-1} (2 - q_n)` in Remark 2.6. -/
@[expose, nolint defsWithUnderscore]
def dirichletGammaFactor (n : ℕ) : ℝ :=
  (1 - dirichletGammaRatio n) ^ (n - 1) * (2 - dirichletGammaRatio n)

theorem dirichletGammaRatio_def (n : ℕ) :
    dirichletGammaRatio n =
      Real.sqrt ((n : ℝ) + 2) /
        (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ))) := rfl

theorem dirichletGammaFactor_def (n : ℕ) :
    dirichletGammaFactor n =
      (1 - dirichletGammaRatio n) ^ (n - 1) * (2 - dirichletGammaRatio n) := rfl

private lemma one_le_gamma_one_add_half {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Real.Gamma (1 + (n : ℝ) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm3
    · have h : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
      rw [h, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm3) with rfl | hm4
      · have h52 : (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) + 1 := by norm_num
        have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have hpi : (16 / 9 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
        have hsq : (4 / 3 : ℝ) < Real.sqrt Real.pi := by
          rw [show (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) from
            (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have hih := ih k (by omega) hk2
        have harg : (1 + ((k + 2 : ℕ) : ℝ) / 2) = (1 + (k : ℝ) / 2) + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
        have h1 : (2 : ℝ) ≤ 1 + (k : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        nlinarith

private lemma gamma_one_add_half_ge_three_mul {n : ℕ} (hn : 3 ≤ n) :
    3 * ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) ≤ Real.Gamma (1 + (n : ℝ) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm4
    · have h52 : (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) + 1 := by norm_num
      have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hbase_le : (((3 : ℕ) : ℝ) / (2 * Real.exp 1)) ≤ 300 / 542 := by
        rw [Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hlhs_sq : (3 * ((((3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((3 : ℕ) : ℝ) / 2))) ^ 2 ≤
          9 * (300 / 542 : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]
        have hexp : (((3 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        have hp3 := pow_le_pow_left₀ (by positivity) hbase_le 3
        linarith
      have hrhs_sq : 9 * (300 / 542 : ℝ) ^ 3 ≤
          (((1 / 2 : ℝ) + 1) * ((1 / 2 : ℝ) * Real.sqrt Real.pi)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt (hlhs_sq.trans hrhs_sq)).trans_eq (Real.sqrt_sq (by positivity)))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
      · change 3 * (((4 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((4 : ℕ) : ℝ) / 2) ≤
          Real.Gamma (1 + ((4 : ℕ) : ℝ) / 2)
        have hG4 : Real.Gamma (1 + ((4 : ℕ) : ℝ) / 2) = 2 := by
          rw [show (1 + ((4 : ℕ) : ℝ) / 2) = (2 : ℝ) + 1 by norm_num,
            Real.Gamma_add_one (by norm_num),
            show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
            Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
          norm_num
        rw [hG4]
        have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (((4 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((4 : ℕ) : ℝ) / 2) =
            (2 / Real.exp 1) ^ 2 := by
          have h1 : (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) := by norm_num
          rw [h1, Real.rpow_natCast]
          congr 1; push_cast; field_simp; ring
        rw [hpow]
        have hle : 2 / Real.exp 1 ≤ 200 / 271 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hsq := pow_le_pow_left₀ (by positivity) hle 2
        linarith
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        have hih := ih k (by omega) hk3
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have harg : (1 + ((k + 2 : ℕ) : ℝ) / 2) = (1 + (k : ℝ) / 2) + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
        have hstep : (1 + (k : ℝ) / 2) * (3 * ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) ≤
            (1 + (k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
        refine le_trans ?_ hstep
        have hexp_bound : (((k + 2 : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) ≤ Real.exp 1 := by
          have h1 : ((k + 2 : ℕ) : ℝ) / (k : ℝ) = 2 / (k : ℝ) + 1 := by
            push_cast; field_simp; ring
          rw [h1]
          have hle := Real.rpow_le_rpow (by positivity) (Real.add_one_le_exp (2 / (k : ℝ)))
            (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
          have hmul_k : 2 / (k : ℝ) * ((k : ℝ) / 2) = 1 := by field_simp
          rwa [← Real.exp_mul, hmul_k] at hle
        have hsplit : (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((k + 2 : ℕ) : ℝ) / 2) =
            (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) *
              (((k + 2 : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) *
              ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2) := by
          have h1 : (((k + 2 : ℕ) : ℝ) / 2) = 1 + (k : ℝ) / 2 := by push_cast; ring
          have h2 : ((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1) =
              (((k + 2 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / (2 * Real.exp 1)) := by
            field_simp
          rw [h1, Real.rpow_add (by positivity), Real.rpow_one, mul_assoc]
          congr 1
          rw [h2, Real.mul_rpow (by positivity) (by positivity)]
        rw [hsplit]
        have hmul1 : 3 * ((((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) *
            (((k + 2 : ℕ) : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) *
            ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) ≤
            3 * ((((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) * Real.exp 1 *
            ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) := by
          gcongr
        refine hmul1.trans_eq ?_
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        push_cast
        field_simp
        ring

private lemma gamma_one_add_half_le_two_mul {n : ℕ} (hn : 2 ≤ n) :
    Real.Gamma (1 + (n : ℝ) / 2) ≤
      2 * (n : ℝ) * ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm3
    · have h1 : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
      have h2 : (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
      rw [h1, h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.rpow_one]
      have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hdiv : 1 ≤ 4 / Real.exp 1 := by rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
      push_cast; field_simp at hdiv ⊢; linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm3) with rfl | hm4
      · change Real.Gamma (1 + ((3 : ℕ) : ℝ) / 2) ≤
          2 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((3 : ℕ) : ℝ) / 2)
        have h52 : (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 2 : ℝ) + 1 := by norm_num
        have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have hbase_ge : (300 / 544 : ℝ) ≤ (((3 : ℕ) : ℝ) / (2 * Real.exp 1)) := by
          rw [Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hlhs_sq : (((1 / 2 : ℝ) + 1) * ((1 / 2 : ℝ) * Real.sqrt Real.pi)) ^ 2 ≤ 9 / 4 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; linarith [Real.pi_lt_four]
        have hrhs_sq : (9 / 4 : ℝ) ≤
            (2 * ((3 : ℕ) : ℝ) *
              ((((3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((3 : ℕ) : ℝ) / 2))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]
          have hexp : (((3 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
          rw [hexp, Real.rpow_natCast]
          have hp3 := pow_le_pow_left₀ (by norm_num) hbase_ge 3
          push_cast; linarith
        exact (Real.sqrt_sq (by positivity)).symm.trans_le
          ((Real.sqrt_le_sqrt (hlhs_sq.trans hrhs_sq)).trans_eq (Real.sqrt_sq (by positivity)))
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have hih := ih k (by omega) hk2
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have harg : (1 + ((k + 2 : ℕ) : ℝ) / 2) = (1 + (k : ℝ) / 2) + 1 := by push_cast; ring
        rw [harg, Real.Gamma_add_one (by positivity)]
        refine (mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_
        have hexp_le : ((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2) ≤
            (Real.exp 1)⁻¹ := by
          have h1 : (k : ℝ) / ((k + 2 : ℕ) : ℝ) = -(2 / ((k + 2 : ℕ) : ℝ)) + 1 := by
            push_cast; field_simp; ring
          rw [h1]
          have hle := Real.rpow_le_rpow (by
              have : -(2 / ((k + 2 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 2 : ℕ) : ℝ) := h1.symm
              rw [this]; positivity)
            (Real.add_one_le_exp (-(2 / ((k + 2 : ℕ) : ℝ))))
            (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2)
          have hmul_e : -(2 / ((k + 2 : ℕ) : ℝ)) * (((k + 2 : ℕ) : ℝ) / 2) = -1 := by
            have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          rwa [← Real.exp_mul, hmul_e, Real.exp_neg] at hle
        have hrew_lhs : (1 + (k : ℝ) / 2) *
            (2 * (k : ℝ) * ((k : ℝ) / (2 * Real.exp 1)) ^ ((k : ℝ) / 2)) =
            2 * ((k + 2 : ℕ) : ℝ) * Real.exp 1 *
              (((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2) *
                (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((k + 2 : ℕ) : ℝ) / 2)) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          have hprod : ((k : ℝ) / ((k + 2 : ℕ) : ℝ)) *
              (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) = (k : ℝ) / (2 * Real.exp 1) := by
            have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          have hexp_s : (((k + 2 : ℕ) : ℝ) / 2) = 1 + (k : ℝ) / 2 := by push_cast; ring
          rw [hprod, hexp_s, Real.rpow_add (by positivity), Real.rpow_one]
          have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          push_cast; field_simp; ring
        rw [hrew_lhs]
        calc 2 * ((k + 2 : ℕ) : ℝ) * Real.exp 1 *
              (((k : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (((k + 2 : ℕ) : ℝ) / 2) *
                (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((k + 2 : ℕ) : ℝ) / 2))
            ≤ 2 * ((k + 2 : ℕ) : ℝ) * Real.exp 1 *
              ((Real.exp 1)⁻¹ *
                (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((k + 2 : ℕ) : ℝ) / 2)) := by
              gcongr
          _ = 2 * ((k + 2 : ℕ) : ℝ) *
              (((k + 2 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
              have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              field_simp

theorem dirichletGammaRatio_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < dirichletGammaRatio n ∧
      dirichletGammaRatio n ≤ (17 / 25 : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) ∧
      dirichletGammaRatio n < 1 / 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_ge := gamma_one_add_half_ge_three_mul hn
  have hpow := Real.rpow_le_rpow (by positivity) hG_ge
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
    show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one] at hpow
  have h3_gt : 1 + 2 / (n : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / (n : ℝ)) := by
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc 1 + 2 / (n : ℝ) = 2 / (n : ℝ) + 1 := add_comm _ _
      _ ≤ Real.exp (2 / (n : ℝ)) := Real.add_one_le_exp _
      _ = (Real.exp 1) ^ ((2 : ℝ) / (n : ℝ)) := by
          rw [← Real.exp_mul, one_mul]
      _ ≤ (3 : ℝ) ^ ((2 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le he3 (by positivity)
  have hG_rpow : ((n : ℝ) + 2) / (2 * Real.exp 1) ≤
      Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) := by
    calc ((n : ℝ) + 2) / (2 * Real.exp 1)
        = (1 + 2 / (n : ℝ)) * ((n : ℝ) / (2 * Real.exp 1)) := by field_simp
      _ ≤ (3 : ℝ) ^ ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_right h3_gt (by positivity)
      _ ≤ Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) := hpow
  have hq_pos : 0 < dirichletGammaRatio n := by
    rw [dirichletGammaRatio_def]
    exact div_pos (Real.sqrt_pos.mpr (by positivity))
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _))
  have hq_le_e : dirichletGammaRatio n ≤
      (Real.exp 1 / 4) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) := by
    rw [dirichletGammaRatio_def]
    have hden : 8 * Real.sqrt (n : ℝ) * (((n : ℝ) + 2) / (2 * Real.exp 1)) ≤
        8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hG_rpow (by positivity)
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden).trans_eq ?_
    rw [Real.sqrt_mul hn_pos.le]
    have hsq2 : Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) = (n : ℝ) + 2 :=
      Real.mul_self_sqrt (by positivity)
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsn2_ne : Real.sqrt ((n : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    nlinarith [hsq2]
  have he4 : Real.exp 1 / 4 ≤ 17 / 25 := by linarith [Real.exp_one_lt_d9]
  have hq_le : dirichletGammaRatio n ≤ (17 / 25 : ℝ) / Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) :=
    hq_le_e.trans (div_le_div_of_nonneg_right he4 (Real.sqrt_nonneg _))
  have hsqrt15 : (17 / 5 : ℝ) < Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show (17 / 5 : ℝ) = Real.sqrt ((17 / 5 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have hq_lt : dirichletGammaRatio n < 1 / 5 := by
    refine hq_le.trans_lt ?_
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    linarith
  exact ⟨hq_pos, hq_le, hq_lt⟩

private lemma exp_neg_quad_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2) :
    Real.exp (-(u + u ^ 2)) ≤ 1 - u := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u + u ^ 2) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, zero_add, pow_zero, Nat.cast_one, div_one, pow_one] at hsum
  norm_num at hsum
  have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
        (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by ring
    have hrem : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
      linarith
    nlinarith [sq_nonneg u]
  have hprod : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hm := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(u + u ^ 2))).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm

/-- **Remark 2.6 (`BLYK_2025_.tex` lines 994–1004), Part I**: uniform strict
lower bound `1 < 100/99 \le (1 - q_n)^{n-1} (2 - q_n)` for all dimensions `n \ge 3`. -/
theorem dirichletGammaFactor_gt_one {n : ℕ} (hn : 3 ≤ n) :
    (100 / 99 : ℝ) ≤ dirichletGammaFactor n ∧ 1 < dirichletGammaFactor n := by
  obtain ⟨hq_pos, hq_le, hq_lt⟩ := dirichletGammaRatio_bounds hn
  set q := dirichletGammaRatio n
  have h1 : Real.exp (-((n - 1 : ℕ) : ℝ) * (q + q ^ 2)) ≤ (1 - q) ^ (n - 1) := by
    have hstep := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_neg_quad_le_one_sub hq_pos.le (by linarith)) (n - 1)
    rwa [← Real.exp_nat_mul, show ((n - 1 : ℕ) : ℝ) * -(q + q ^ 2) =
      -((n - 1 : ℕ) : ℝ) * (q + q ^ 2) by ring] at hstep
  have h2 : 2 * Real.exp (-(q / 2 + (q / 2) ^ 2)) ≤ 2 - q := by
    have h := mul_le_mul_of_nonneg_left
      (exp_neg_quad_le_one_sub (by positivity : 0 ≤ q / 2) (by linarith)) zero_le_two
    linarith
  have hprod_ge : 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + q / 2 + (q / 2) ^ 2)) ≤
      dirichletGammaFactor n := by
    rw [dirichletGammaFactor_def]
    calc 2 * Real.exp (-(((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + q / 2 + (q / 2) ^ 2))
        = Real.exp (-((n - 1 : ℕ) : ℝ) * (q + q ^ 2)) *
            (2 * Real.exp (-(q / 2 + (q / 2) ^ 2))) := by
          have hex : -(((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + q / 2 + (q / 2) ^ 2) =
              -((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + -(q / 2 + (q / 2) ^ 2) := by ring
          rw [hex, Real.exp_add]; ring
      _ ≤ (1 - q) ^ (n - 1) * (2 - q) :=
          mul_le_mul h1 h2 (by positivity) (pow_nonneg (by linarith) _)
  set S : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) + 2))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = (n : ℝ) * ((n : ℝ) + 2) := Real.sq_sqrt (by positivity)
  have hS_lt : S < (n : ℝ) + 1 := by
    rw [show (n : ℝ) + 1 = Real.sqrt (((n : ℝ) + 1) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by ring_nf; linarith)
  have hS_gt_n : (n : ℝ) < S := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) from (Real.sqrt_sq hn_pos.le).symm]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hexp_sum_le : ((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + q / 2 + (q / 2) ^ 2 ≤ 17 / 25 := by
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1_cast]
    have hq_n : q ≤ (17 / 25 : ℝ) / (n : ℝ) :=
      hq_le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hS_gt_n.le)
    have hq_sq : q ^ 2 ≤ (17 / 25 : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)) := by
      exact (pow_le_pow_left₀ hq_pos.le hq_le 2).trans_eq (by rw [div_pow, hS_sq])
    have h1_le : ((n : ℝ) - 1) * (q + q ^ 2) ≤
        ((n : ℝ) - 1) * ((17 / 25 : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 2)) +
          (17 / 25 : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hq_sq) (by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)
      calc q ≤ (17 / 25 : ℝ) / S := hq_le
        _ = (17 / 25 : ℝ) * S / S ^ 2 := by field_simp
        _ ≤ (17 / 25 : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 2)) := by
            rw [hS_sq]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_lt.le (by norm_num)) (by positivity)
    have hrat : ((n : ℝ) - 1) * ((17 / 25 : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 2)) +
          (17 / 25 : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) +
        ((17 / 25 : ℝ) / (n : ℝ)) / 2 + ((17 / 25 : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) / 4 ≤
        17 / 25 := by
      set t : ℝ := (n : ℝ) - 3
      have ht : 0 ≤ t := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [t]; linarith
      have hn_t : (n : ℝ) = t + 3 := by dsimp [t]; ring
      rw [hn_t]
      have hd_pos : 0 < (t + 3) * (t + 3 + 2) := by positivity
      have hd_ne : (t + 3) * (t + 3 + 2) ≠ 0 := hd_pos.ne'
      have hn_ne : t + 3 ≠ 0 := by positivity
      suffices hmul : 0 ≤ (17 / 25 -
          ((t + 3 - 1) * ((17 / 25 : ℝ) * (t + 3 + 1) / ((t + 3) * (t + 3 + 2)) +
              (17 / 25 : ℝ) ^ 2 / ((t + 3) * (t + 3 + 2))) +
            ((17 / 25 : ℝ) / (t + 3)) / 2 +
            ((17 / 25 : ℝ) ^ 2 / ((t + 3) * (t + 3 + 2))) / 4)) *
          (2500 * (t + 3) * (t + 3 + 2)) by
        have hpos_f : 0 < 2500 * (t + 3) * (t + 3 + 2) := by positivity
        linarith [nonneg_of_mul_nonneg_left hmul hpos_f]
      have hexp_p : (17 / 25 -
          ((t + 3 - 1) * ((17 / 25 : ℝ) * (t + 3 + 1) / ((t + 3) * (t + 3 + 2)) +
              (17 / 25 : ℝ) ^ 2 / ((t + 3) * (t + 3 + 2))) +
            ((17 / 25 : ℝ) / (t + 3)) / 2 +
            ((17 / 25 : ℝ) ^ 2 / ((t + 3) * (t + 3 + 2))) / 4)) *
          (2500 * (t + 3) * (t + 3 + 2)) = 1394 * t + 5049 := by
        field_simp
        ring
      rw [hexp_p]
      positivity
    have hq2_4 : (q / 2) ^ 2 ≤ ((17 / 25 : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) / 4 := by
      rw [div_pow]; norm_num; linarith [hq_sq]
    linarith [div_le_div_of_nonneg_right hq_n zero_le_two]
  -- Upper bound `exp(17/25) ≤ 99/50` from `(1 + x + x^2/2 + x^3/6 + x^4/16) e^{-x} ≥ 1`.
  have hexp_17_25 : Real.exp (17 / 25 : ℝ) ≤ 99 / 50 := by
    let P : ℝ → ℝ := fun x ↦ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16) * Real.exp (-x)
    have hP_mono : MonotoneOn P (Icc 0 1) := by
      have hP_cd : ContDiff ℝ 1 P :=
        ((((contDiff_const.add contDiff_id).add ((contDiff_id.pow 2).div_const 2)).add
          ((contDiff_id.pow 3).div_const 6)).add ((contDiff_id.pow 4).div_const 16)).mul
          (Real.contDiff_exp.comp contDiff_id.neg)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hP_cd.continuous.continuousOn
        (hP_cd.differentiable one_ne_zero).differentiableOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hd1 : HasDerivAt (fun y : ℝ ↦ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 16)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 4) x := by
        have hp1 := (hasDerivAt_id x).const_add (1 : ℝ)
        have hp2 := ((hasDerivAt_pow 2 x).div_const 2)
        have hp3 := ((hasDerivAt_pow 3 x).div_const 6)
        have hp4 := ((hasDerivAt_pow 4 x).div_const 16)
        refine ((((hp1.add hp2).add hp3).add hp4).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        push_cast; ring
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        refine (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        ring
      have hd : HasDerivAt P
          ((1 + x + x ^ 2 / 2 + x ^ 3 / 4) * Real.exp (-x) +
            (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16) * -Real.exp (-x)) x :=
        (hd1.mul hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hd.deriv]
      have hfac : (1 + x + x ^ 2 / 2 + x ^ 3 / 4) * Real.exp (-x) +
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16) * -Real.exp (-x) =
          x ^ 3 * (1 / 12 - x / 16) * Real.exp (-x) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 3) (by linarith [hx.2]))
        (Real.exp_pos _).le
    have hP0 : (1 : ℝ) ≤ P (17 / 25) := by
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h17_mem : (17 / 25 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h := hP_mono h0_mem h17_mem (by norm_num)
      simpa [P] using h
    have hm := mul_le_mul_of_nonneg_right hP0 (Real.exp_pos (17 / 25 : ℝ)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hm
    exact hm.trans (by norm_num)
  have hexp_ge : (50 / 99 : ℝ) ≤
      Real.exp (-(((n - 1 : ℕ) : ℝ) * (q + q ^ 2) + q / 2 + (q / 2) ^ 2)) := by
    have hmon := Real.exp_le_exp.mpr (neg_le_neg hexp_sum_le)
    rw [Real.exp_neg] at hmon
    have hinv : (50 / 99 : ℝ) ≤ (Real.exp (17 / 25 : ℝ))⁻¹ := by
      have h := inv_anti₀ (Real.exp_pos _) hexp_17_25
      simpa using h
    exact hinv.trans hmon
  have h100_99 : (100 / 99 : ℝ) ≤ dirichletGammaFactor n := by linarith
  exact ⟨h100_99, by linarith⟩

/-- Positivity of `repairedDirichletImprovementConst n` for every dimension `n \ge 2`. -/
theorem repairedDirichletImprovementConst_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < repairedDirichletImprovementConst n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [repairedDirichletImprovementConst_two]; norm_num
  · rw [repairedDirichletImprovementConst_of_three_le (Nat.succ_le_of_lt hn3)]
    dsimp only
    rw [mul_assoc]
    change 0 < ((n : ℝ) * ((n : ℝ) + 2) / 96) * dirichletGammaFactor n
    have hgt1 := (dirichletGammaFactor_gt_one (Nat.succ_le_of_lt hn3)).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (by positivity) (zero_lt_one.trans hgt1)

/-- **Remark 2.6 (`BLYK_2025_.tex` lines 998–1000), Part II**: asymptotic
convergence `(1 - q_n)^{n-1} (2 - q_n) \to 2 e^{-e/4}` as `n \to \infty`. -/
theorem tendsto_dirichletGammaFactor_atTop :
    Tendsto dirichletGammaFactor atTop (𝓝 (2 * Real.exp (-Real.exp 1 / 4))) := by
  -- Step 1: `Gamma(1 + n/2)^{2/n} / n → 1 / (2 e)` via `3^{2/n}` and `(2n)^{2/n}`.
  have h3_lim : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ ((2 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using
      ((Real.continuousAt_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp h0)
  have h2n_lim : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) * Real.log (2 * (n : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
        (f := fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) * Real.log (2 * (n : ℝ)))
        (g := fun n : ℕ ↦ (4 * Real.sqrt 2) / Real.sqrt (n : ℝ)) ?_
      · have : (1 : ℝ) ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact mul_nonneg (by positivity) (Real.log_nonneg this)
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        set t : ℝ := Real.sqrt (2 * (n : ℝ))
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have hlog_t : Real.log (2 * (n : ℝ)) ≤ 2 * t := by
          have hsq : 2 * (n : ℝ) = t ^ 2 := (Real.sq_sqrt (by positivity)).symm
          rw [hsq, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_le_sub_one_of_pos ht_pos]
        calc (2 : ℝ) / (n : ℝ) * Real.log (2 * (n : ℝ))
            ≤ (2 : ℝ) / (n : ℝ) * (2 * t) :=
              mul_le_mul_of_nonneg_left hlog_t (by positivity)
          _ = (4 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by
              dsimp [t]
              rw [Real.sqrt_mul zero_le_two]
              have hsn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt hn_pos.le
              have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              field_simp
              nlinarith [hsn]
      · have hsq_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsq_top
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp ((2 : ℝ) / (n : ℝ) * Real.log (2 * (n : ℝ))))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_div
    refine hexp_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only
    have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hG_div_lim : Tendsto (fun n : ℕ ↦
      Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / (n : ℝ))
      atTop (𝓝 (1 / (2 * Real.exp 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h3_lim.mul_const (1 / (2 * Real.exp 1)))
      (by simpa using h2n_lim.mul_const (1 / (2 * Real.exp 1)))
      (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h := Real.rpow_le_rpow (by positivity) (gamma_one_add_half_ge_three_mul hn)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
        show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one] at h
      exact (le_of_eq (by field_simp)).trans (div_le_div_of_nonneg_right h hn_pos.le)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h := Real.rpow_le_rpow (Real.Gamma_pos_of_pos (by positivity)).le
        (gamma_one_add_half_le_two_mul hn) (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ))
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        show ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one] at h
      exact (div_le_div_of_nonneg_right h hn_pos.le).trans_eq (by field_simp)
  -- Step 2: `n * q_n → e / 4` and `q_n → 0`.
  have hnq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * dirichletGammaRatio n)
      atTop (𝓝 (Real.exp 1 / 4)) := by
    have hsq_ratio : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 2 / (n : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (2 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hcomb : Tendsto (fun n : ℕ ↦
        Real.sqrt (1 + 2 / (n : ℝ)) /
          (8 * (Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / (n : ℝ))))
        atTop (𝓝 (Real.exp 1 / 4)) := by
      have hd := hG_div_lim.const_mul 8
      have hlim_eq : (1 : ℝ) / (8 * (1 / (2 * Real.exp 1))) = Real.exp 1 / 4 := by
        have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp; ring
      rw [← hlim_eq]
      exact hsq_ratio.div hd (by positivity)
    refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_eq : Real.sqrt ((n : ℝ) + 2) / Real.sqrt (n : ℝ) = Real.sqrt (1 + 2 / (n : ℝ)) := by
      rw [← Real.sqrt_div (by positivity), show ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) by
        field_simp]
    rw [dirichletGammaRatio_def]
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hG_ne : Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _).ne'
    calc Real.sqrt (1 + 2 / (n : ℝ)) /
            (8 * (Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) / (n : ℝ)))
        = (n : ℝ) * ((Real.sqrt ((n : ℝ) + 2) / Real.sqrt (n : ℝ)) /
            (8 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) := by
          rw [hsq_eq]; field_simp
      _ = (n : ℝ) * (Real.sqrt ((n : ℝ) + 2) /
            (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))) := by
          field_simp
  have hq_lim : Tendsto dirichletGammaRatio atTop (𝓝 0) := by
    have h := hnq_lim.div_atTop tendsto_natCast_atTop_atTop
    refine h.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  -- Step 3: `(n - 1) * log (1 - q_n) → -e / 4` via `-u - u^2 ≤ log(1 - u) ≤ -u` on `[0, 1/2]`.
  have hn1q_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) * dirichletGammaRatio n)
      atTop (𝓝 (Real.exp 1 / 4)) := by
    have hsub := hnq_lim.sub hq_lim
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only
    rw [Nat.cast_sub hn]; ring
  have hlog_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) * Real.log (1 - dirichletGammaRatio n))
      atTop (𝓝 (-Real.exp 1 / 4)) := by
    have hlow : Tendsto (fun n : ℕ ↦
        -((n - 1 : ℕ) : ℝ) * dirichletGammaRatio n * (1 + dirichletGammaRatio n))
        atTop (𝓝 (-Real.exp 1 / 4)) := by
      have h := (hn1q_lim.neg).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hq_lim)
      simpa [neg_div] using h
    have hhigh : Tendsto (fun n : ℕ ↦ -((n - 1 : ℕ) : ℝ) * dirichletGammaRatio n)
        atTop (𝓝 (-Real.exp 1 / 4)) := by
      simpa [neg_div] using hn1q_lim.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
      (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
    · obtain ⟨hq_pos, _, hq_lt⟩ := dirichletGammaRatio_bounds hn
      have hexp_le := exp_neg_quad_le_one_sub hq_pos.le (by linarith)
      have hlog_ge : -(dirichletGammaRatio n + dirichletGammaRatio n ^ 2) ≤
          Real.log (1 - dirichletGammaRatio n) := by
        rw [← Real.log_exp (-(dirichletGammaRatio n + dirichletGammaRatio n ^ 2))]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hm := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg (n - 1))
      linarith [show ((n - 1 : ℕ) : ℝ) * -(dirichletGammaRatio n + dirichletGammaRatio n ^ 2) =
        -((n - 1 : ℕ) : ℝ) * dirichletGammaRatio n * (1 + dirichletGammaRatio n) by ring]
    · obtain ⟨hq_pos, _, hq_lt⟩ := dirichletGammaRatio_bounds hn
      have hlog_le : Real.log (1 - dirichletGammaRatio n) ≤ -dirichletGammaRatio n := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - dirichletGammaRatio n)]
      have hm := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (n - 1))
      linarith
  have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - dirichletGammaRatio n) ^ (n - 1))
      atTop (𝓝 (Real.exp (-Real.exp 1 / 4))) := by
    have hexp_l := (Real.continuous_exp.tendsto (-Real.exp 1 / 4)).comp hlog_lim
    refine hexp_l.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
    obtain ⟨_, _, hq_lt⟩ := dirichletGammaRatio_bounds hn
    have hpos : 0 < 1 - dirichletGammaRatio n := by linarith
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast (1 - dirichletGammaRatio n) (n - 1),
      Real.rpow_def_of_pos hpos, mul_comm]
  have h2_lim : Tendsto (fun n : ℕ ↦ 2 - dirichletGammaRatio n) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hq_lim
  exact ((hpow_lim.mul h2_lim).congr fun x ↦ (dirichletGammaFactor_def x).symm).trans_eq
    (by rw [mul_comm])

/-! ### Part 2: Theorem 2.4 and Remark 2.5 -/

theorem inertiaRatioJ1_pos_of_isBounded_nonempty {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < momentOfInertia Ω ∧ 0 < inertiaRatioJ1 Ω := by
  have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  have hI_pos : 0 < momentOfInertia Ω := momentOfInertia_pos hn hΩ_bd hΩ_ne
  rw [inertiaRatioJ1_def]
  exact ⟨hI_pos, div_pos (Real.sqrt_pos.mpr hV_pos) (mul_pos two_pos (Real.sqrt_pos.mpr hI_pos))⟩

/-- **Theorem 2.4 (`BLYK_2025_.tex` lines 422–436 & 664–722)**: Sharp
implicit-shift Berezin–Li–Yau Riesz-mean upper bound on any bounded nonempty open domain
`\Omega \subseteq \mathbb{R}^n` (`n \ge 2`) for
`\lambda > (2\pi)^2 / (|\Omega|^{2/n}\,\omega(n)^{2/n})`. -/
theorem improved_berezin_li_yau_sharp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ}
    (hlam : (2 * Real.pi) ^ 2 /
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
          unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) < lam) :
    (∃! t₀ : ℝ, 0 < t₀ ∧ t₀ < Real.sqrt lam ∧ Real.sqrt lam < t₀ + inertiaRatioJ1 Ω ∧
        lam * ((t₀ + inertiaRatioJ1 Ω) ^ n - t₀ ^ n) / (n : ℝ) =
          ((t₀ + inertiaRatioJ1 Ω) ^ (n + 2) - t₀ ^ (n + 2)) / ((n : ℝ) + 2)) ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ < Real.sqrt lam → Real.sqrt lam < t₀ + inertiaRatioJ1 Ω →
        lam * ((t₀ + inertiaRatioJ1 Ω) ^ n - t₀ ^ n) / (n : ℝ) =
          ((t₀ + inertiaRatioJ1 Ω) ^ (n + 2) - t₀ ^ (n + 2)) / ((n : ℝ) + 2) →
        dirichletRieszMean Ω lam ≤
          (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
            Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            Real.sqrt (momentOfInertia Ω) *
            (lam * ((t₀ + inertiaRatioJ1 Ω) ^ (n + 1) - t₀ ^ (n + 1)) /
                ((n : ℝ) * ((n : ℝ) + 1)) -
              ((t₀ + inertiaRatioJ1 Ω) ^ (n + 3) - t₀ ^ (n + 3)) /
                (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  obtain ⟨hI_pos, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty hn1 hΩ_bd hΩ_ne
  have hlam_pos : 0 < lam := by
    refine (div_pos (by positivity) (mul_pos ?_ ?_)).trans hlam
    · exact Real.rpow_pos_of_pos hV_pos _
    · exact Real.rpow_pos_of_pos hω_pos _
  let A : ℝ := (2 * Real.pi) ^ (-(n : ℝ)) * V
  let B : ℝ := 2 * (2 * Real.pi) ^ (-(n : ℝ)) * Real.sqrt V * Real.sqrt (momentOfInertia Ω)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hAB_eq : A / B = inertiaRatioJ1 Ω := by
    dsimp only [A, B]
    rw [inertiaRatioJ1_def]
    have hsqV : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_pos.le
    have hp_ne : (2 * Real.pi) ^ (-(n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    field_simp
    nlinarith [hsqV]
  have hJ_lt : inertiaRatioJ1 Ω < Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) := by
    have h4 := (four_mul_gamma_rpow_mul_inertiaRatioJ1_lt_sqrt hn hΩ_bd hΩ_ne hlam).1
    have hG1 : 1 ≤ Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) :=
      Real.one_le_rpow (one_le_gamma_one_add_half hn) (by positivity)
    calc inertiaRatioJ1 Ω
        ≤ 4 * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)) * inertiaRatioJ1 Ω := by
          nlinarith [hJ_pos]
      _ < Real.sqrt (((n : ℝ) + 2) / (n : ℝ) * lam) := h4
  have hex_t₀ := exists_unique_bathtub_shift hn hlam_pos hA_pos hB_pos (hAB_eq ▸ hJ_lt)
  rw [hAB_eq] at hex_t₀
  refine ⟨hex_t₀, fun t₀ ht₀_pos ht₀_lt ht₀_gt ht₀_eq ↦ ?_⟩
  obtain ⟨basis, φ, hval, heig, _⟩ :=
    TauCeti.PDE.exists_hilbertBasis_dirichletVariationalEigenvalue hΩ_ne hΩ_bd.measure_lt_top.ne
  let F_lam := dirichletSpectralFourierDensity Ω φ lam
  have hF_nn := dirichletSpectralFourierDensity_nonneg Ω φ lam
  have hF_le : ∀ ξ, F_lam ξ ≤ A := dirichletSpectralFourierDensity_le hn1 hΩ_bd hΩ_ne hval lam
  have hF_lip := dirichletSpectralFourierDensity_lipschitzWith hn1 hΩ_bd hΩ_ne hval lam
  obtain ⟨hF_int, hF_sq_int, hriesz_eq⟩ :=
    integral_sub_norm_sq_mul_dirichletSpectralFourierDensity hn1 hΩ_bd hΩ_ne hval heig lam
  have hibp := radial_integration_by_parts_bound hn hlam_pos hF_nn hF_le hF_lip hF_int hF_sq_int
  rw [hriesz_eq] at hibp
  let g : ℝ → ℝ := fun r ↦ -deriv (radialRearrangementProfile n F_lam) r
  have hg_bounds : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r ∧ g r ≤ B := by
    intro r hr
    have hanti := radialRearrangementProfile_antitone hF_le
    have hlip := radialRearrangementProfile_lipschitzOnWith hn hF_lip
    have hnonpos : deriv (radialRearrangementProfile n F_lam) r ≤ 0 := hanti.deriv_nonpos
    have hnorm := norm_deriv_le_of_lipschitzOn (Ici_mem_nhds hr) hlip
    rw [Real.norm_eq_abs, abs_le] at hnorm
    exact ⟨neg_nonneg.mpr hnonpos, neg_le.mpr hnorm.1⟩
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_neg_deriv_radialRearrangementProfile hn hF_le hF_lip
  have hg_le : ∫ r in Ioi (0 : ℝ), g r ≤ A :=
    (integral_neg_deriv_radialRearrangementProfile_le hn hF_le hF_lip).trans
      (radialRearrangementProfile_le_of_forall_le hA_pos.le hF_le 0)
  have hpull : (∫ r in Ioi (0 : ℝ), (n : ℝ) * unitBallVolume n *
        (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) * g r) =
      ((n : ℝ) * unitBallVolume n) *
        ∫ r in Ioi (0 : ℝ),
          (lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)) * g r := by
    simp_rw [mul_assoc ((n : ℝ) * unitBallVolume n)]
    exact integral_const_mul _ _
  have hθg_int :=
    integrableOn_radial_integration_by_parts hn hlam_pos hF_nn hF_le hF_lip hF_int hF_sq_int
  have hbat := bathtub_integral_le hn hlam_pos hA_pos hB_pos ht₀_pos ht₀_lt
    (hAB_eq.symm ▸ ht₀_gt) (hAB_eq.symm ▸ ht₀_eq) hg_bounds hg_int hθg_int hg_le
  rw [hAB_eq] at hbat
  refine hibp.trans ?_
  rw [hpull]
  refine (mul_le_mul_of_nonneg_left hbat (by positivity)).trans_eq ?_
  dsimp only [B, V]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  ring

/-- **Remark 2.5 (`BLYK_2025_.tex` lines 723–742)**: the sharp bound
of Theorem 2.4 is strictly smaller than the classical Berezin–Li–Yau bound
`\frac{2}{n+2} \frac{\omega(n) |\Omega|}{(2\pi)^n} \lambda^{1 + n/2}`. -/
theorem improved_berezin_li_yau_strict_lt_classical {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam t₀ : ℝ} (hlam : 0 < lam)
    (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < Real.sqrt lam)
    (ht₀_gt : Real.sqrt lam < t₀ + inertiaRatioJ1 Ω) :
    (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
        Real.sqrt (momentOfInertia Ω) *
        (lam * ((t₀ + inertiaRatioJ1 Ω) ^ (n + 1) - t₀ ^ (n + 1)) /
            ((n : ℝ) * ((n : ℝ) + 1)) -
          ((t₀ + inertiaRatioJ1 Ω) ^ (n + 3) - t₀ ^ (n + 3)) /
            (((n : ℝ) + 2) * ((n : ℝ) + 3))) <
      (2 / ((n : ℝ) + 2)) *
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        lam ^ (1 + (n : ℝ) / 2) := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  obtain ⟨hI_pos, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  set J₁ := inertiaRatioJ1 Ω
  set L := Real.sqrt lam
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hlam
  have hL_sq : L ^ 2 = lam := Real.sq_sqrt hlam.le
  let θ : ℝ → ℝ := fun r ↦ lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)
  let Θ : ℝ → ℝ := fun r ↦
    lam * r ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) -
      r ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hΘ_deriv : ∀ r : ℝ, HasDerivAt Θ (θ r) r := fun r ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3_ne : (n : ℝ) + 3 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)))
        (lam * r ^ n / (n : ℝ)) r := by
      convert ((hasDerivAt_pow (n + 1) r).const_mul lam).div_const
        ((n : ℝ) * ((n : ℝ) + 1)) using 1
      push_cast; field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 3) / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
        (r ^ (n + 2) / ((n : ℝ) + 2)) r := by
      convert (hasDerivAt_pow (n + 3) r).div_const (((n : ℝ) + 2) * ((n : ℝ) + 3)) using 1
      push_cast; field_simp
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hθ_cont : Continuous θ :=
    ((continuous_const.mul (continuous_pow n)).div_const _).sub
      ((continuous_pow (n + 2)).div_const _)
  have hint_eq : (∫ r in t₀..(t₀ + J₁), θ r) =
      lam * ((t₀ + J₁) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
        ((t₀ + J₁) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hΘ_deriv r)
      (hθ_cont.intervalIntegrable t₀ (t₀ + J₁))]
    dsimp [Θ]; ring
  -- Pointwise `θ r ≤ θ L` on `[0, ∞)` with strict inequality at `r = t₀ < L`.
  have hθ_deriv : ∀ r : ℝ, HasDerivAt θ (r ^ (n - 1) * (lam - r ^ 2)) r := fun r ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ n / (n : ℝ)) (lam * r ^ (n - 1)) r := by
      convert ((hasDerivAt_pow n r).const_mul lam).div_const (n : ℝ) using 1; field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (r ^ (n + 1)) r := by
      convert (hasDerivAt_pow (n + 2) r).div_const ((n : ℝ) + 2) using 1
      have : n + 2 - 1 = n + 1 := by omega
      rw [this]; push_cast; field_simp
    refine (h1.sub h2).congr_deriv ?_
    calc lam * r ^ (n - 1) - r ^ (n + 1)
        = lam * r ^ (n - 1) - r ^ (n - 1 + 2) := by congr 2; omega
      _ = r ^ (n - 1) * (lam - r ^ 2) := by rw [pow_add]; ring
  have hθ_le : ∀ r : ℝ, 0 ≤ r → θ r ≤ θ L := by
    intro r hr
    rcases lt_trichotomy r L with hlt | rfl | hgt
    · have hmono : StrictMonoOn θ (Icc 0 L) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 L) hθ_cont.continuousOn fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hθ_deriv s).deriv]
          refine mul_pos (pow_pos hs.1 _) (sub_pos.mpr ?_)
          rw [← hL_sq]
          exact sq_lt_sq.mpr (by rw [abs_of_pos hs.1, abs_of_pos hL_pos]; exact hs.2)
      exact (hmono ⟨hr, hlt.le⟩ ⟨hL_pos.le, le_rfl⟩ hlt).le
    · exact le_rfl
    · have hanti : StrictAntiOn θ (Ici L) :=
        strictAntiOn_of_deriv_neg (convex_Ici L) hθ_cont.continuousOn fun s hs ↦ by
          rw [interior_Ici] at hs
          have hs_pos : 0 < s := hL_pos.trans hs
          rw [(hθ_deriv s).deriv]
          refine mul_neg_of_pos_of_neg (pow_pos hs_pos _) (sub_neg.mpr ?_)
          rw [← hL_sq]
          exact sq_lt_sq.mpr (by rw [abs_of_pos hL_pos, abs_of_pos hs_pos]; exact hs)
      exact (hanti self_mem_Ici hgt.le hgt).le
  have hθ_t₀_lt : θ t₀ < θ L := by
    have hmono : StrictMonoOn θ (Icc 0 L) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 L) hθ_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hθ_deriv s).deriv]
        refine mul_pos (pow_pos hs.1 _) (sub_pos.mpr ?_)
        rw [← hL_sq]
        exact sq_lt_sq.mpr (by rw [abs_of_pos hs.1, abs_of_pos hL_pos]; exact hs.2)
    exact hmono ⟨ht₀_pos.le, ht₀_lt.le⟩ ⟨hL_pos.le, le_rfl⟩ ht₀_lt
  -- By continuity at `t₀`, `θ r ≤ (θ t₀ + θ L) / 2 < θ L` on `[t₀, t₀ + δ]` for small `δ > 0`.
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hnhds : {r : ℝ | θ r < (θ t₀ + θ L) / 2} ∈ 𝓝 t₀ :=
    (isOpen_lt hθ_cont continuous_const).mem_nhds
      (show θ t₀ < (θ t₀ + θ L) / 2 by linarith)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε_pos, hε_sub⟩ := hnhds
  set δ : ℝ := min (J₁ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_J : t₀ + δ ≤ t₀ + J₁ := by dsimp [δ]; linarith [min_le_left (J₁ / 2) (ε / 2)]
  have hint_strict : (∫ r in t₀..(t₀ + J₁), θ r) < J₁ * θ L := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hθ_cont.intervalIntegrable t₀ (t₀ + δ))
      (hθ_cont.intervalIntegrable (t₀ + δ) (t₀ + J₁))]
    have hpart1 : (∫ r in t₀..(t₀ + δ), θ r) ≤ δ * ((θ t₀ + θ L) / 2) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ (θ t₀ + θ L) / 2)
        (le_add_of_nonneg_right hδ_pos.le)
        (hθ_cont.intervalIntegrable t₀ (t₀ + δ)) intervalIntegrable_const fun r hr ↦ by
          have hdist : dist r t₀ < ε := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
            have : δ ≤ ε / 2 := min_le_right _ _
            linarith [hr.2]
          exact (hε_sub hdist).le
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hm
      exact hm
    have hpart2 : (∫ r in (t₀ + δ)..(t₀ + J₁), θ r) ≤ (J₁ - δ) * θ L := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ θ L) hδ_le_J
        (hθ_cont.intervalIntegrable (t₀ + δ) (t₀ + J₁)) intervalIntegrable_const fun r hr ↦
          hθ_le r (by linarith [ht₀_pos, hδ_pos, hr.1])
      simpa [smul_eq_mul, add_sub_add_left_eq_sub] using hm
    nlinarith
  rw [← hint_eq]
  have hθL_val : θ L = (2 / ((n : ℝ) * ((n : ℝ) + 2))) * lam ^ (1 + (n : ℝ) / 2) := by
    dsimp [θ, L]
    have hLn : Real.sqrt lam ^ n = lam ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hlam.le]
      congr 1; ring
    have hLn2 : Real.sqrt lam ^ (n + 2) = lam * lam ^ ((n : ℝ) / 2) := by
      rw [pow_add, hLn, Real.sq_sqrt hlam.le, mul_comm]
    rw [hLn, hLn2, Real.rpow_add hlam, Real.rpow_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hpref_pos : 0 < (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
      Real.sqrt V * Real.sqrt (momentOfInertia Ω) := by positivity
  calc (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
          Real.sqrt V * Real.sqrt (momentOfInertia Ω) * (∫ r in t₀..(t₀ + J₁), θ r)
      < (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
          Real.sqrt V * Real.sqrt (momentOfInertia Ω) * (J₁ * θ L) :=
        mul_lt_mul_of_pos_left hint_strict hpref_pos
    _ = (2 / ((n : ℝ) + 2)) * (unitBallVolume n * V / (2 * Real.pi) ^ n) *
          lam ^ (1 + (n : ℝ) / 2) := by
        dsimp only [J₁]
        rw [inertiaRatioJ1_def, hθL_val]
        dsimp only [V] at hV_pos ⊢
        have hsqV :
            Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
              Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
          Real.mul_self_sqrt hV_pos.le
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
        have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
        have hp_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
        field_simp
        nlinarith [hsqV]

/-- **Classical Berezin–Li–Yau Inequality (Eq. (1.7), `BLYK_2025_.tex` lines
252–254 & 725–727)** deduced from Theorem 2.4 and Remark 2.5 for all `\lambda \ge 0`. -/
theorem classical_berezin_li_yau {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dirichletRieszMean Ω lam ≤
      (2 / ((n : ℝ) + 2)) *
        (unitBallVolume n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) /
          (2 * Real.pi) ^ n) *
        lam ^ (1 + (n : ℝ) / 2) := by
  by_cases hgt : (2 * Real.pi) ^ 2 /
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
        unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) < lam
  · obtain ⟨⟨t₀, ⟨ht₀_pos, ht₀_lt, ht₀_gt, ht₀_eq⟩, _⟩, hbound⟩ :=
      improved_berezin_li_yau_sharp hn hΩ_bd hΩ_ne hgt
    have hV_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
    have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
    have hlam_pos : 0 < lam :=
      (div_pos (by positivity)
        (mul_pos (Real.rpow_pos_of_pos hV_pos _) (Real.rpow_pos_of_pos hω_pos _))).trans hgt
    exact (hbound t₀ ht₀_pos ht₀_lt ht₀_gt ht₀_eq).trans
      (improved_berezin_li_yau_strict_lt_classical
        hn hΩ_bd hΩ_ne hlam_pos ht₀_pos ht₀_lt ht₀_gt).le
  · have hle_lam1 : lam ≤ TauCeti.PDE.dirichletVariationalEigenvalue Ω 1 :=
      (not_lt.mp hgt).trans (dirichletVariationalEigenvalue_one_ge_weyl hn hΩ_bd hΩ_ne)
    rw [dirichletRieszMean_eq_zero_of_le_one hΩ_ne hle_lam1]
    have hV_nn : 0 ≤ volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := measureReal_nonneg
    have hω_nn : 0 ≤ unitBallVolume n := (unitBallVolume_pos n).le
    have hl_nn : 0 ≤ lam ^ (1 + (n : ℝ) / 2) := Real.rpow_nonneg hlam _
    positivity

/-! ### Part 3: Counterexamples (`BLYK_2025_.tex` Line 962 & Eq. (1.14)) -/

/-- Exact value `\frac{1}{48} J_1^3` of the integral on `BLYK_2025_.tex` lines 960–962. -/
theorem integral_sub_sqrt_mul_eq_one_div_48 (lam J₁ : ℝ) :
    (∫ r in (Real.sqrt lam - J₁ / 2)..(Real.sqrt lam),
        (Real.sqrt lam - r) * (r - Real.sqrt lam + J₁ / 2)) =
      (1 / 48 : ℝ) * J₁ ^ 3 := by
  let L := Real.sqrt lam
  let F : ℝ → ℝ := fun r ↦ (1 / 3 : ℝ) * (L - r) ^ 3 - (J₁ / 4) * (L - r) ^ 2
  have hderiv : ∀ r : ℝ, HasDerivAt F ((L - r) * (r - L + J₁ / 2)) r := fun r ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ L - x) (-1) r := (hasDerivAt_id r).const_sub L
    have h1 := ((hasDerivAt_pow 3 (L - r)).comp r hsub).const_mul (1 / 3 : ℝ)
    have h2 := ((hasDerivAt_pow 2 (L - r)).comp r hsub).const_mul (J₁ / 4)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hcont : Continuous (fun r : ℝ ↦ (L - r) * (r - L + J₁ / 2)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_id.sub continuous_const).add continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hcont.intervalIntegrable _ _)]
  dsimp [F, L]
  ring

/-- **Counterexample to `BLYK_2025_.tex` line 962**: for every `\lambda > 0` and `J_1 > 0`, the
integral `\int_{\sqrt{\lambda} - J_1/2}^{\sqrt{\lambda}} (\sqrt{\lambda} - r)(r - \sqrt{\lambda} +
J_1/2)\,dr` is strictly not equal to `\frac{5}{48} J_1^3` (its exact value is
`\frac{1}{48} J_1^3`). -/
theorem counterexample_line962_integral_five_div_48 {lam J₁ : ℝ} (hJ₁ : 0 < J₁) :
    (∫ r in (Real.sqrt lam - J₁ / 2)..(Real.sqrt lam),
        (Real.sqrt lam - r) * (r - Real.sqrt lam + J₁ / 2)) ≠
      (5 / 48 : ℝ) * J₁ ^ 3 := by
  rw [integral_sub_sqrt_mul_eq_one_div_48]
  have hpos : 0 < J₁ ^ 3 := pow_pos hJ₁ 3
  linarith

/-- **Counterexample to `BLYK_2025_.tex` lines 308, 421, and 923–992 (Eq. (1.14))**:
for every dimension `n \ge 3` and every bounded nonempty open set `\Omega \subseteq \mathbb{R}^n`,
there exists `\Lambda > (2\pi)^2 / (|\Omega|^{2/n}\,\omega(n)^{2/n})` such that for every
`\lambda \ge \Lambda`, the sharp upper bound of Theorem 2.4 is **strictly
greater** than the literal `dirichletImprovementConst n` (`5n(n+2)/96` prefactor) upper bound of
Theorem 1.1. Thus Theorem 2.4 cannot imply Theorem 1.1 with the literal
prefactor `5n(n+2)/96` on any bounded nonempty open domain in dimension `n \ge 3`. -/
theorem counterexample_dirichlet1_not_le_dirichlet2_paper_const {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_bd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ Λ : ℝ,
      (2 * Real.pi) ^ 2 /
          (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ ((2 : ℝ) / (n : ℝ)) *
            unitBallVolume n ^ ((2 : ℝ) / (n : ℝ))) < Λ ∧
      ∀ lam : ℝ, Λ ≤ lam →
        ∀ t₀ : ℝ, 0 < t₀ → t₀ < Real.sqrt lam → Real.sqrt lam < t₀ + inertiaRatioJ1 Ω →
          lam * ((t₀ + inertiaRatioJ1 Ω) ^ n - t₀ ^ n) / (n : ℝ) =
            ((t₀ + inertiaRatioJ1 Ω) ^ (n + 2) - t₀ ^ (n + 2)) / ((n : ℝ) + 2) →
          (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
              (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * unitBallVolume n /
                (2 * Real.pi) ^ n) *
              max 0 (1 - dirichletImprovementConst n * lam⁻¹ * inertiaRatioJ1 Ω ^ 2) <
            (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
              Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
              Real.sqrt (momentOfInertia Ω) *
              (lam * ((t₀ + inertiaRatioJ1 Ω) ^ (n + 1) - t₀ ^ (n + 1)) /
                  ((n : ℝ) * ((n : ℝ) + 1)) -
                ((t₀ + inertiaRatioJ1 Ω) ^ (n + 3) - t₀ ^ (n + 3)) /
                  (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  have hn2 : 2 ≤ n := by omega
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  obtain ⟨hI_pos, hJ_pos⟩ := inertiaRatioJ1_pos_of_isBounded_nonempty (by omega) hΩ_bd hΩ_ne
  set J₁ := inertiaRatioJ1 Ω
  set W_th : ℝ := (2 * Real.pi) ^ 2 /
    (V ^ ((2 : ℝ) / (n : ℝ)) * unitBallVolume n ^ ((2 : ℝ) / (n : ℝ)))
  let Λ : ℝ := max (W_th + 1) ((32 * ((n : ℝ) + 2) * J₁) ^ 2)
  refine ⟨Λ, (lt_add_one W_th).trans_le (le_max_left _ _), fun lam hlam_ge t₀ ht₀_pos ht₀_lt
    ht₀_gt ht₀_eq ↦ ?_⟩
  have hlam_W : W_th < lam := (lt_add_one W_th).trans_le ((le_max_left _ _).trans hlam_ge)
  have hW_th_pos : 0 < W_th :=
    div_pos (by positivity)
      (mul_pos (Real.rpow_pos_of_pos hV_pos _) (Real.rpow_pos_of_pos hω_pos _))
  have hlam_pos : 0 < lam := hW_th_pos.trans hlam_W
  set L := Real.sqrt lam
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hlam_pos
  have hL_ge : 32 * ((n : ℝ) + 2) * J₁ ≤ L := by
    have hsq : (32 * ((n : ℝ) + 2) * J₁) ^ 2 ≤ lam := (le_max_right _ _).trans hlam_ge
    calc 32 * ((n : ℝ) + 2) * J₁
        = Real.sqrt ((32 * ((n : ℝ) + 2) * J₁) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ L := Real.sqrt_le_sqrt hsq
  -- Apply `bathtub_integral_le` to `g_sym = B * 1_{[L - J₁/2, L + J₁/2]}`.
  let A : ℝ := V
  let B : ℝ := 2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω)
  have hA_pos : 0 < A := hV_pos
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hAB_eq : A / B = J₁ := by
    dsimp [A, B, J₁]; rw [inertiaRatioJ1_def]
    dsimp only [V] at hV_pos ⊢
    have hsqV :
        Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
          Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Real.mul_self_sqrt hV_pos.le
    have hV_ne : Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≠ 0 :=
      (Real.sqrt_pos.mpr hV_pos).ne'
    have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    field_simp; nlinarith [hsqV]
  let g_sym : ℝ → ℝ := (Icc (L - J₁ / 2) (L + J₁ / 2)).indicator (fun _ ↦ B)
  have hL_sub_pos : 0 < L - J₁ / 2 := by
    have : (5 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hg_bounds : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g_sym r ∧ g_sym r ≤ B := fun r _ ↦ by
    dsimp [g_sym]
    by_cases hr : r ∈ Icc (L - J₁ / 2) (L + J₁ / 2)
    · simp [hr, hB_pos.le]
    · simp [hr, hB_pos.le]
  have hg_int : IntegrableOn g_sym (Ioi (0 : ℝ)) := by
    have h1 : Integrable g_sym volume :=
      (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
    exact h1.integrableOn
  have hg_mass : ∫ r in Ioi (0 : ℝ), g_sym r ≤ A := by
    have hsub_Ioi : Icc (L - J₁ / 2) (L + J₁ / 2) ⊆ Ioi (0 : ℝ) :=
      fun r hr ↦ hL_sub_pos.trans_le hr.1
    dsimp only [g_sym]
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_Ioi, setIntegral_const,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      show (L + J₁ / 2) - (L - J₁ / 2) = J₁ by ring, smul_eq_mul]
    have : J₁ * B = A := by rw [← hAB_eq]; field_simp
    exact this.le
  let θ : ℝ → ℝ := fun r ↦ lam * r ^ n / (n : ℝ) - r ^ (n + 2) / ((n : ℝ) + 2)
  have hind : (fun r ↦ θ r * g_sym r) =
      (Icc (L - J₁ / 2) (L + J₁ / 2)).indicator (fun r ↦ B * θ r) := by
    ext r; dsimp [g_sym]; by_cases hr : r ∈ Icc (L - J₁ / 2) (L + J₁ / 2) <;> simp [hr, mul_comm]
  have hθg_int : IntegrableOn (fun r ↦ θ r * g_sym r) (Ioi (0 : ℝ)) := by
    have hθ_cont : Continuous (fun r ↦ B * θ r) :=
      continuous_const.mul
        (((continuous_const.mul (continuous_pow n)).div_const _).sub
          ((continuous_pow (n + 2)).div_const _))
    rw [hind]
    exact (hθ_cont.continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc).integrableOn
  have hbat := bathtub_integral_le hn2 hlam_pos hA_pos hB_pos ht₀_pos ht₀_lt
    (hAB_eq.symm ▸ ht₀_gt) (hAB_eq.symm ▸ ht₀_eq) hg_bounds hg_int hθg_int hg_mass
  rw [hAB_eq] at hbat
  -- Lower bound `∫_{L - J₁/2}^{L + J₁/2} θ(r) dr` using `-θ''(r) ≤ (44 / 21) L^n`.
  have hsym_int : ∫ r in Ioi (0 : ℝ), θ r * g_sym r =
      B * ∫ r in (L - J₁ / 2)..(L + J₁ / 2), θ r := by
    have hsub_Ioi : Icc (L - J₁ / 2) (L + J₁ / 2) ⊆ Ioi (0 : ℝ) :=
      fun r hr ↦ hL_sub_pos.trans_le hr.1
    rw [hind, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub_Ioi,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  -- Pointwise quadratic lower bound `θ L - (22/21) L^n (r - L)^2 ≤ θ r` on `[L - J₁/2, L + J₁/2]`.
  have hquad_lb : ∀ r ∈ Icc (L - J₁ / 2) (L + J₁ / 2),
      θ L - (22 / 21 : ℝ) * L ^ n * (r - L) ^ 2 ≤ θ r := by
    let φ_aux : ℝ → ℝ := fun r ↦ θ r - θ L + (22 / 21 : ℝ) * L ^ n * (r - L) ^ 2
    let dφ_aux : ℝ → ℝ := fun r ↦ r ^ (n - 1) * (lam - r ^ 2) + (44 / 21 : ℝ) * L ^ n * (r - L)
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ_aux (dφ_aux r) r := fun r ↦ by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ n / (n : ℝ)) (lam * r ^ (n - 1)) r := by
        convert ((hasDerivAt_pow n r).const_mul lam).div_const (n : ℝ) using 1; field_simp
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (r ^ (n + 1)) r := by
        convert (hasDerivAt_pow (n + 2) r).div_const ((n : ℝ) + 2) using 1
        have : n + 2 - 1 = n + 1 := by omega
        rw [this]; push_cast; field_simp
      have hθd : HasDerivAt θ (r ^ (n - 1) * (lam - r ^ 2)) r := by
        refine (h1.sub h2).congr_deriv ?_
        calc lam * r ^ (n - 1) - r ^ (n + 1)
            = lam * r ^ (n - 1) - r ^ (n - 1 + 2) := by congr 2; omega
          _ = r ^ (n - 1) * (lam - r ^ 2) := by rw [pow_add]; ring
      have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 r := (hasDerivAt_id r).sub_const L
      have hqd : HasDerivAt (fun x : ℝ ↦ (22 / 21 : ℝ) * L ^ n * (x - L) ^ 2)
          ((44 / 21 : ℝ) * L ^ n * (r - L)) r := by
        refine (((hasDerivAt_pow 2 (r - L)).comp r hsub).const_mul
          ((22 / 21 : ℝ) * L ^ n)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        ring
      exact ((hθd.sub_const (θ L)).add hqd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hdφ_deriv : ∀ r : ℝ, HasDerivAt dφ_aux
        (((n - 1 : ℕ) : ℝ) * lam * r ^ (n - 2) - ((n + 1 : ℕ) : ℝ) * r ^ n +
          (44 / 21 : ℝ) * L ^ n) r := fun r ↦ by
      have hp1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ (n - 1))
          (((n - 1 : ℕ) : ℝ) * lam * r ^ (n - 2)) r := by
        convert ((hasDerivAt_pow (n - 1) r).const_mul lam) using 1
        have : n - 1 - 1 = n - 2 := by omega
        rw [this]; ring
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * r ^ n) r := by
        simpa using hasDerivAt_pow (n + 1) r
      have hp_sub : HasDerivAt (fun x : ℝ ↦ x ^ (n - 1) * (lam - x ^ 2))
          (((n - 1 : ℕ) : ℝ) * lam * r ^ (n - 2) - ((n + 1 : ℕ) : ℝ) * r ^ n) r := by
        refine (hp1.sub hp2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp
        calc x ^ (n - 1) * (lam - x ^ 2) = lam * x ^ (n - 1) - x ^ (n - 1 + 2) := by
              rw [pow_add]; ring
          _ = lam * x ^ (n - 1) - x ^ (n + 1) := by congr 2; omega
      have hlin : HasDerivAt (fun x : ℝ ↦ (44 / 21 : ℝ) * L ^ n * (x - L))
          ((44 / 21 : ℝ) * L ^ n) r := by
        simpa using ((hasDerivAt_id r).sub_const L).const_mul ((44 / 21 : ℝ) * L ^ n)
      exact (hp_sub.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hdφ_mono : MonotoneOn dφ_aux (Icc (L - J₁ / 2) (L + J₁ / 2)) := by
      have hdφ_cont : Continuous dφ_aux :=
        ((continuous_pow (n - 1)).mul (continuous_const.sub (continuous_pow 2))).add
          (continuous_const.mul (continuous_id.sub continuous_const))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdφ_cont.continuousOn
        (fun x _ ↦ (hdφ_deriv x).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hdφ_deriv r).deriv]
      have hr_pos : 0 < r := hL_sub_pos.trans hr.1
      have hr_le : r ≤ L * (1 + 1 / (64 * ((n : ℝ) + 2))) := by
        have hJ_le : J₁ / 2 ≤ L / (64 * ((n : ℝ) + 2)) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
        calc r ≤ L + J₁ / 2 := hr.2.le
          _ ≤ L + L / (64 * ((n : ℝ) + 2)) := add_le_add_right hJ_le L
          _ = L * (1 + 1 / (64 * ((n : ℝ) + 2))) := by ring
      have hr_pow : r ^ (n - 2) ≤ (64 / 63 : ℝ) * L ^ (n - 2) := by
        have h1 : (1 + 1 / (64 * ((n : ℝ) + 2))) ^ (n - 2) ≤ 64 / 63 := by
          have hexp1 : 1 + 1 / (64 * ((n : ℝ) + 2)) ≤
              Real.exp (1 / (64 * ((n : ℝ) + 2))) := by
            rw [add_comm]; exact Real.add_one_le_exp _
          have hp := (pow_le_pow_left₀ (by positivity) hexp1 (n - 2)).trans_eq
            (Real.exp_nat_mul _ _).symm
          have hexp_arg : ((n - 2 : ℕ) : ℝ) * (1 / (64 * ((n : ℝ) + 2))) ≤ 1 / 64 := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
            have : (n : ℝ) - 2 ≤ (n : ℝ) + 2 := by linarith
            calc ((n : ℝ) - 2) * (1 / (64 * ((n : ℝ) + 2)))
                ≤ ((n : ℝ) + 2) * (1 / (64 * ((n : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = 1 / 64 := by
                  have hne : (n : ℝ) + 2 ≠ 0 := by positivity
                  field_simp
          have he64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
            have hneg := Real.add_one_le_exp (-(1 / 64 : ℝ))
            rw [show -(1 / 64 : ℝ) + 1 = 63 / 64 by norm_num, Real.exp_neg] at hneg
            have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 63 / 64) hneg
            simpa using hi
          exact hp.trans ((Real.exp_le_exp.mpr hexp_arg).trans he64)
        calc r ^ (n - 2) ≤ (L * (1 + 1 / (64 * ((n : ℝ) + 2)))) ^ (n - 2) :=
              pow_le_pow_left₀ hr_pos.le hr_le (n - 2)
          _ = (1 + 1 / (64 * ((n : ℝ) + 2))) ^ (n - 2) * L ^ (n - 2) := by
              rw [mul_pow, mul_comm]
          _ ≤ (64 / 63 : ℝ) * L ^ (n - 2) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hL_pos.le _)
      have hquad_r : ((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam ≤
          (33 / 16 : ℝ) * L ^ 2 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one,
          ← Real.sq_sqrt hlam_pos.le]
        set s : ℝ := r - L
        have hr_s : r = L + s := by dsimp [s]; ring
        have hs_le : s ≤ L / (64 * ((n : ℝ) + 2)) := by
          have : J₁ / 2 ≤ L / (64 * ((n : ℝ) + 2)) := by
            rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
          dsimp [s]; linarith [hr.2]
        have hs_abs : |s| ≤ L / (64 * ((n : ℝ) + 2)) := by
          rw [abs_le]
          have : J₁ / 2 ≤ L / (64 * ((n : ℝ) + 2)) := by
            rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
          exact ⟨by dsimp [s]; linarith [hr.1], hs_le⟩
        have hs_sq : s ^ 2 ≤ (L / (64 * ((n : ℝ) + 2))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
        rw [hr_s]
        have hexp_s : ((n : ℝ) + 1) * (L + s) ^ 2 - ((n : ℝ) - 1) * L ^ 2 =
            2 * L ^ 2 + 2 * ((n : ℝ) + 1) * L * s + ((n : ℝ) + 1) * s ^ 2 := by ring
        rw [hexp_s]
        have ht1 : 2 * ((n : ℝ) + 1) * L * s ≤ (1 / 32 : ℝ) * L ^ 2 := by
          calc 2 * ((n : ℝ) + 1) * L * s
              ≤ 2 * ((n : ℝ) + 1) * L * (L / (64 * ((n : ℝ) + 2))) :=
                mul_le_mul_of_nonneg_left hs_le (by positivity)
            _ ≤ 2 * ((n : ℝ) + 2) * L * (L / (64 * ((n : ℝ) + 2))) := by gcongr; linarith
            _ = (1 / 32 : ℝ) * L ^ 2 := by
                have hne : (n : ℝ) + 2 ≠ 0 := by positivity
                field_simp; ring
        have ht2 : ((n : ℝ) + 1) * s ^ 2 ≤ (1 / 4096 : ℝ) * L ^ 2 := by
          have hn2_ge5 : (5 : ℝ) ≤ (n : ℝ) + 2 := by
            have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          calc ((n : ℝ) + 1) * s ^ 2
              ≤ ((n : ℝ) + 2) * (L / (64 * ((n : ℝ) + 2))) ^ 2 :=
                mul_le_mul (by linarith) hs_sq (sq_nonneg s) (by positivity)
            _ = (L ^ 2 / 4096) / ((n : ℝ) + 2) := by
                have hne : (n : ℝ) + 2 ≠ 0 := by positivity
                field_simp; ring
            _ ≤ (L ^ 2 / 4096) / 1 :=
                div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)
            _ = (1 / 4096 : ℝ) * L ^ 2 := by ring
        have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
        linarith
      have hfac_rn : ((n + 1 : ℕ) : ℝ) * r ^ n - ((n - 1 : ℕ) : ℝ) * lam * r ^ (n - 2) =
          r ^ (n - 2) * (((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam) := by
        have hn_split : n = (n - 2) + 2 := by omega
        conv_lhs => enter [1, 2]; rw [hn_split, pow_add]
        ring
      rcases le_or_gt (((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam) 0 with hnp | hpos_q
      · have hprod_np : r ^ (n - 2) * (((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr_pos.le _) hnp
        have : (0 : ℝ) ≤ (44 / 21 : ℝ) * L ^ n := by positivity
        linarith
      · have hprod_le :
            r ^ (n - 2) * (((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam) ≤
              (44 / 21 : ℝ) * L ^ n := by
          calc r ^ (n - 2) * (((n + 1 : ℕ) : ℝ) * r ^ 2 - ((n - 1 : ℕ) : ℝ) * lam)
              ≤ ((64 / 63 : ℝ) * L ^ (n - 2)) * ((33 / 16 : ℝ) * L ^ 2) :=
                mul_le_mul hr_pow hquad_r hpos_q.le (by positivity)
            _ = (44 / 21 : ℝ) * L ^ ((n - 2) + 2) := by rw [pow_add]; ring
            _ = (44 / 21 : ℝ) * L ^ n := by congr 2; omega
        linarith
    have hdφ_L : dφ_aux L = 0 := by
      dsimp [dφ_aux]; rw [Real.sq_sqrt hlam_pos.le]; simp
    have hL_mem : L ∈ Icc (L - J₁ / 2) (L + J₁ / 2) := ⟨by linarith, by linarith⟩
    have hφ_cont : Continuous φ_aux :=
      (((continuous_const.mul (continuous_pow n)).div_const _).sub
        ((continuous_pow (n + 2)).div_const _)).sub continuous_const |>.add
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
    intro r hr
    suffices h0 : 0 ≤ φ_aux r by dsimp [φ_aux] at h0; linarith
    have hφ_L : φ_aux L = 0 := by dsimp [φ_aux]; ring
    rw [← hφ_L]
    rcases le_total r L with hle | hge
    · have hanti : AntitoneOn φ_aux (Icc (L - J₁ / 2) L) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) hφ_cont.continuousOn
          (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hφ_deriv s).deriv, ← hdφ_L]
            exact hdφ_mono ⟨hs.1.le, by linarith [hs.2]⟩ hL_mem hs.2.le
      exact hanti ⟨hr.1, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · have hmono : MonotoneOn φ_aux (Icc L (L + J₁ / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _) hφ_cont.continuousOn
          (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hφ_deriv s).deriv, ← hdφ_L]
            exact hdφ_mono hL_mem ⟨by linarith [hs.1], hs.2.le⟩ hs.1.le
      exact hmono ⟨le_rfl, by linarith⟩ ⟨hge, hr.2⟩ hge
  -- Integrate the quadratic lower bound on `[L - J₁/2, L + J₁/2]`.
  have hθ_cont : Continuous θ :=
    ((continuous_const.mul (continuous_pow n)).div_const _).sub
      ((continuous_pow (n + 2)).div_const _)
  have hquad_cont : Continuous (fun r : ℝ ↦ θ L - (22 / 21 : ℝ) * L ^ n * (r - L) ^ 2) :=
    continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hint_quad : (∫ r in (L - J₁ / 2)..(L + J₁ / 2),
      (θ L - (22 / 21 : ℝ) * L ^ n * (r - L) ^ 2)) =
      J₁ * θ L - (11 / 126 : ℝ) * L ^ n * J₁ ^ 3 := by
    let Q : ℝ → ℝ := fun r ↦ θ L * (r - L) - (22 / 63 : ℝ) * L ^ n * (r - L) ^ 3
    have hQd : ∀ r : ℝ, HasDerivAt Q (θ L - (22 / 21 : ℝ) * L ^ n * (r - L) ^ 2) r := fun r ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - L) 1 r := (hasDerivAt_id r).sub_const L
      have h1 := hsub.const_mul (θ L)
      have h2 := ((hasDerivAt_pow 3 (r - L)).comp r hsub).const_mul ((22 / 63 : ℝ) * L ^ n)
      refine ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hQd r)
      (hquad_cont.intervalIntegrable _ _)]
    dsimp [Q]
    ring
  have hint_θ_ge : J₁ * θ L - (11 / 126 : ℝ) * L ^ n * J₁ ^ 3 ≤
      ∫ r in (L - J₁ / 2)..(L + J₁ / 2), θ r := by
    rw [← hint_quad]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hquad_cont.intervalIntegrable _ _) (hθ_cont.intervalIntegrable _ _) hquad_lb
  rw [hsym_int] at hbat
  have hbracket_ge : J₁ * θ L - (11 / 126 : ℝ) * L ^ n * J₁ ^ 3 ≤
      lam * ((t₀ + J₁) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
        ((t₀ + J₁) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
    hint_θ_ge.trans (le_of_mul_le_mul_left hbat hB_pos)
  -- Compare `(11 / 252) n (n + 2)` with `dirichletImprovementConst n > (5 / 96) n (n + 2)`.
  have hC1_gt : (5 * (n : ℝ) * ((n : ℝ) + 2) / 96) < dirichletImprovementConst n := by
    have hC1_eq : dirichletImprovementConst n =
        (5 * (n : ℝ) * ((n : ℝ) + 2) / 96) * dirichletGammaFactor n := by
      rw [dirichletImprovementConst_of_three_le hn, dirichletGammaFactor_def,
        dirichletGammaRatio_def, mul_assoc]
    rw [hC1_eq]
    have hgt1 := (dirichletGammaFactor_gt_one hn).2
    have hn_pos : (0 : ℝ) < 5 * (n : ℝ) * ((n : ℝ) + 2) / 96 := by positivity
    exact lt_mul_of_one_lt_right hn_pos hgt1
  have hθL_val : θ L = (2 / ((n : ℝ) * ((n : ℝ) + 2))) * lam ^ (1 + (n : ℝ) / 2) := by
    dsimp [θ, L]
    have hLn : Real.sqrt lam ^ n = lam ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hlam_pos.le]
      congr 1; ring
    have hLn2 : Real.sqrt lam ^ (n + 2) = lam * lam ^ ((n : ℝ) / 2) := by
      rw [pow_add, hLn, Real.sq_sqrt hlam_pos.le, mul_comm]
    rw [hLn, hLn2, Real.rpow_add hlam_pos, Real.rpow_one]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hLn_eq : L ^ n = lam ^ (1 + (n : ℝ) / 2) * lam⁻¹ := by
    dsimp [L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hlam_pos.le,
      show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring,
      Real.rpow_add hlam_pos, Real.rpow_one]
    field_simp
  have hBJ : (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
      Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
      (J₁ * θ L - (11 / 126 : ℝ) * L ^ n * J₁ ^ 3) =
      (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
        (V * unitBallVolume n / (2 * Real.pi) ^ n) *
        (1 - (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * lam⁻¹ * J₁ ^ 2) := by
    have hJB : 2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁ = V := by
      dsimp [J₁]; rw [inertiaRatioJ1_def]
      dsimp only [V] at hV_pos ⊢
      have hsqV :
          Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) =
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        Real.mul_self_sqrt hV_pos.le
      have hI_ne : Real.sqrt (momentOfInertia Ω) ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
      field_simp; nlinarith [hsqV]
    rw [hθL_val, hLn_eq]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hp_ne : (2 * Real.pi) ^ n ≠ 0 := by positivity
    calc (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
            Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
            (J₁ * (2 / ((n : ℝ) * ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2)) -
              (11 / 126 : ℝ) * (lam ^ (1 + (n : ℝ) / 2) * lam⁻¹) * J₁ ^ 3)
        = (2 * Real.sqrt V * Real.sqrt (momentOfInertia Ω) * J₁) *
            ((n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
            (2 / ((n : ℝ) * ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) -
              (11 / 126 : ℝ) * (lam ^ (1 + (n : ℝ) / 2) * lam⁻¹) * J₁ ^ 2) := by ring
      _ = (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
            (V * unitBallVolume n / (2 * Real.pi) ^ n) *
            (1 - (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * lam⁻¹ * J₁ ^ 2) := by
          rw [hJB]; field_simp; ring
  have h1_pos : 0 < 1 - (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * lam⁻¹ * J₁ ^ 2 := by
    have hlam_big : (32 * ((n : ℝ) + 2) * J₁) ^ 2 ≤ lam := (le_max_right _ _).trans hlam_ge
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h1 : (n : ℝ) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_right hn_le (by positivity)
    have h2 : (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * J₁ ^ 2 ≤
        (11 / 252 : ℝ) * (((n : ℝ) + 2) ^ 2 * J₁ ^ 2) := by
      calc (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * J₁ ^ 2
          = (11 / 252 : ℝ) * ((n : ℝ) * ((n : ℝ) + 2)) * J₁ ^ 2 := by ring
        _ ≤ (11 / 252 : ℝ) * ((n : ℝ) + 2) ^ 2 * J₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (sq_nonneg J₁)
        _ = (11 / 252 : ℝ) * (((n : ℝ) + 2) ^ 2 * J₁ ^ 2) := by ring
    have h3 : (11 / 252 : ℝ) * (((n : ℝ) + 2) ^ 2 * J₁ ^ 2) <
        (32 * ((n : ℝ) + 2) * J₁) ^ 2 := by
      have hsq_exp : (32 * ((n : ℝ) + 2) * J₁) ^ 2 =
          1024 * (((n : ℝ) + 2) ^ 2 * J₁ ^ 2) := by ring
      rw [hsq_exp]
      exact mul_lt_mul_of_pos_right (by norm_num) (mul_pos (by positivity) (sq_pos_of_pos hJ_pos))
    have hnum_lt : (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * J₁ ^ 2 < lam :=
      (h2.trans_lt h3).trans_le hlam_big
    rw [sub_pos, mul_comm _ lam⁻¹, mul_assoc, inv_mul_lt_iff₀ hlam_pos, mul_one]
    exact hnum_lt
  have hmax_lt : max 0 (1 - dirichletImprovementConst n * lam⁻¹ * J₁ ^ 2) <
      1 - (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * lam⁻¹ * J₁ ^ 2 := by
    refine max_lt h1_pos ?_
    have hc_cmp : 11 * (n : ℝ) * ((n : ℝ) + 2) / 252 < dirichletImprovementConst n := by
      have h5 : 11 * (n : ℝ) * ((n : ℝ) + 2) / 252 < 5 * (n : ℝ) * ((n : ℝ) + 2) / 96 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 2) := by positivity
        calc 11 * (n : ℝ) * ((n : ℝ) + 2) / 252
            = (11 / 252 : ℝ) * ((n : ℝ) * ((n : ℝ) + 2)) := by ring
          _ < (5 / 96 : ℝ) * ((n : ℝ) * ((n : ℝ) + 2)) :=
            mul_lt_mul_of_pos_right (by norm_num) hn_pos
          _ = 5 * (n : ℝ) * ((n : ℝ) + 2) / 96 := by ring
      exact h5.trans hC1_gt
    have hpos_lj : 0 < lam⁻¹ * J₁ ^ 2 := by positivity
    have hmul_c := mul_lt_mul_of_pos_right hc_cmp hpos_lj
    rw [mul_assoc, mul_assoc]
    exact sub_lt_sub_left hmul_c 1
  have hW_pos : 0 < (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
      (V * unitBallVolume n / (2 * Real.pi) ^ n) := by positivity
  calc (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
          (V * unitBallVolume n / (2 * Real.pi) ^ n) *
          max 0 (1 - dirichletImprovementConst n * lam⁻¹ * J₁ ^ 2)
      < (2 / ((n : ℝ) + 2)) * lam ^ (1 + (n : ℝ) / 2) *
          (V * unitBallVolume n / (2 * Real.pi) ^ n) *
          (1 - (11 * (n : ℝ) * ((n : ℝ) + 2) / 252) * lam⁻¹ * J₁ ^ 2) :=
        mul_lt_mul_of_pos_left hmax_lt hW_pos
    _ = (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
          Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
          (J₁ * θ L - (11 / 126 : ℝ) * L ^ n * J₁ ^ 3) := hBJ.symm
    _ ≤ (2 * (n : ℝ) * unitBallVolume n / (2 * Real.pi) ^ n) *
          Real.sqrt V * Real.sqrt (momentOfInertia Ω) *
          (lam * ((t₀ + J₁) ^ (n + 1) - t₀ ^ (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) -
            ((t₀ + J₁) ^ (n + 3) - t₀ ^ (n + 3)) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) :=
        mul_le_mul_of_nonneg_left hbracket_ge (by positivity)

end Papers.arxiv_2507_20330
