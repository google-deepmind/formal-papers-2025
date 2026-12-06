module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12906.Defs
public import Papers.arxiv_2507_12906.Preliminaries

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Difference of Two $g$-Repdigits Representing Thabit and Williams Numbers

This module formalizes Section 4 (*The difference of two $g$-repdigits*, lines 912–1173) and
Theorem 4 (lines 207–212) of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena
Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits*
(`arXiv:2507.12906v2`, `main.tex`).

The elementary parameter inequalities, non-vanishing and upper bounds for the two linear forms
$\Lambda_3$ and $\Lambda_4$, and the base-$2$ upper bound are proved under standard Lean axioms.
The Matveev bounds in Steps 1 and 2 and the resulting general upper bounds and finiteness theorem
follow from `Papers.arxiv_2507_12906.log_abs_rat_three_gt` (via `Preliminaries`).

## Main declarations

- **Elementary exponent inequalities**:
  `Papers.arxiv_2507_12906.diff_m_le_l`,
  `Papers.arxiv_2507_12906.diff_n_lt_one_five_mul_log_g`,
  `Papers.arxiv_2507_12906.diff_l_lt_one_three_mul_log_ratio_add_two`,
  `Papers.arxiv_2507_12906.exists_diffRepdigitSolution_violating_l_bound`.
- **Linear forms $\Lambda_3$ and $\Lambda_4$**:
  `Papers.arxiv_2507_12906.diffLambda₃`,
  `Papers.arxiv_2507_12906.diffLambda₃_def`,
  `Papers.arxiv_2507_12906.abs_diffLambda₃_lt`,
  `Papers.arxiv_2507_12906.diffLambda₃_ne_zero`,
  `Papers.arxiv_2507_12906.diffLambda₄`,
  `Papers.arxiv_2507_12906.diffLambda₄_def`,
  `Papers.arxiv_2507_12906.abs_diffLambda₄_lt`,
  `Papers.arxiv_2507_12906.diffLambda₄_ne_zero`.
- **Two-step Matveev bounds and headline finiteness**:
  `Papers.arxiv_2507_12906.diff_l_sub_m_lt`,
  `Papers.arxiv_2507_12906.diff_n_lt_step2`,
  `Papers.arxiv_2507_12906.diff_bounds`,
  `Papers.arxiv_2507_12906.finite_diffRepdigitSolution_pos`,
  `Papers.arxiv_2507_12906.isDiffRepdigitSolution_two_ten_mm_witness`.

## Source correspondence

- `main.tex`:
  - Lemma 14 (`\label{lemma:diff_m_l}`, lines 919–929): `Papers.arxiv_2507_12906.diff_m_le_l`.
  - Lemma 15 (`\label{lemma:diff_l_n}`, lines 931–949):
    `Papers.arxiv_2507_12906.diff_n_lt_one_five_mul_log_g`.
  - Lemma 16 (`\label{lemma:diff_m_l_n}`, lines 951–1007):
    `Papers.arxiv_2507_12906.diff_l_lt_one_three_mul_log_ratio_add_two`,
    `Papers.arxiv_2507_12906.exists_diffRepdigitSolution_violating_l_bound`.
  - Lemma 17 (`\label{tm:second_3}`, `\label{tm:second_4}`, `\label{lemma:diff_lambda3}`,
    lines 1016–1064): `Papers.arxiv_2507_12906.diffLambda₃`,
    `Papers.arxiv_2507_12906.diffLambda₃_def`, `Papers.arxiv_2507_12906.abs_diffLambda₃_lt`,
    `Papers.arxiv_2507_12906.diffLambda₃_ne_zero`.
  - Step 1 Matveev bound (`\label{tm:second_5}`, lines 1065–1075):
    `Papers.arxiv_2507_12906.diff_l_sub_m_lt`.
  - Lemma 18 (`\label{tm:second_8}`, `\label{diff:lambda_4}`, `\label{lemma:diff_lambda4}`,
    lines 1080–1119): `Papers.arxiv_2507_12906.diffLambda₄`,
    `Papers.arxiv_2507_12906.diffLambda₄_def`, `Papers.arxiv_2507_12906.abs_diffLambda₄_lt`,
    `Papers.arxiv_2507_12906.diffLambda₄_ne_zero`.
  - Step 2 Matveev bound (`\label{tm:second_10}`, lines 1134–1155):
    `Papers.arxiv_2507_12906.diff_n_lt_step2`.
  - Theorem 4 (`\label{tm:second}`, lines 207–212, 1156–1173):
    `Papers.arxiv_2507_12906.diff_bounds`,
    `Papers.arxiv_2507_12906.finite_diffRepdigitSolution_pos`,
    `Papers.arxiv_2507_12906.isDiffRepdigitSolution_two_ten_mm_witness`.

## Formalization notes

- Excluding Proposition 2 (`\label{prop:infinitely_diff}`) in Lemma 16 (`\label{lemma:diff_m_l_n}`)
  and Theorem 4 (`\label{tm:second}`) is equivalent to $0 < (b + s_1) b^n + s_2$
  (`thabitWilliamsVal_pos_iff`), since the vanishing case $(2 - 1) \cdot 2^0 - 1 = 0$ admits
  equal-repdigit solutions $(d, d, l, l, 0)$ with arbitrarily large $l$
  (`Papers.arxiv_2507_12906.exists_diffRepdigitSolution_violating_l_bound`).
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Shared Numerical and Logarithmic Helpers -/

private lemma log_gt_of_ge_two {b : ℕ} (hb : 2 ≤ b) : (0.6931 : ℝ) < Real.log b :=
  log_two_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hb))

private lemma log_gt_of_ge_three {g : ℕ} (hg : 3 ≤ g) : (1.0986 : ℝ) < Real.log g :=
  log_three_gt.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hg))

private lemma log_max_gt_of_ge_three {b g : ℕ} (hg : 3 ≤ g) :
    (1.0986 : ℝ) < Real.log (max (b : ℝ) g) :=
  (log_gt_of_ge_three hg).trans_le
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < g)) (le_max_right _ _))

private lemma max_height_abs_log_div_nat_le {p q : ℕ} {A : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hA : Real.log (max (p : ℝ) q) ≤ A) (h016 : (0.16 : ℝ) ≤ A) :
    max (NumberField.absLogHeight₁ (((p : ℚ) / q : ℚ) : ℝ))
      (max |Real.log (((p : ℚ) / q : ℚ) : ℝ)| 0.16) ≤ A := by
  have hcast : (((p : ℚ) / q : ℚ) : ℝ) = (p : ℝ) / q := by push_cast; rfl
  rw [hcast]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hlogp_le : Real.log p ≤ Real.log (max (p : ℝ) q) := Real.log_le_log hp_pos (le_max_left _ _)
  have hlogq_le : Real.log q ≤ Real.log (max (p : ℝ) q) := Real.log_le_log hq_pos (le_max_right _ _)
  have habs : |Real.log ((p : ℝ) / q)| ≤ A := by
    rw [Real.log_div hp_pos.ne' hq_pos.ne', abs_le]; exact ⟨by linarith, by linarith⟩
  exact max_le ((absLogHeight₁_div_nat_le hp hq).trans hA) (max_le habs h016)

private lemma max_height_abs_log_nat_le {a : ℕ} (ha : 2 ≤ a) :
    max (NumberField.absLogHeight₁ (((a : ℚ) : ℝ)))
      (max |Real.log (((a : ℚ) : ℝ))| 0.16) ≤ Real.log a := by
  have h1 : 1 ≤ a := by omega
  have hmax : max (a : ℝ) (1 : ℕ) = (a : ℝ) := max_eq_left (by exact_mod_cast h1)
  have h016 : (0.16 : ℝ) ≤ Real.log a := le_trans (by norm_num) (log_gt_of_ge_two ha).le
  simpa using max_height_abs_log_div_nat_le h1 (le_refl 1) (by rw [hmax]) h016

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  have hsq := mul_le_mul h h (by norm_num) (Real.exp_nonneg _)
  rw [← Real.exp_add] at hsq; norm_num at hsq; linarith

private lemma log_lt_half {t : ℝ} (ht : 0 < t) : Real.log t < t / 2 := by
  have h1 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at h1; linarith [log_two_lt_one]

private lemma log_one_point_six_gt : (0.45 : ℝ) < Real.log 1.6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (151 : ℝ) / 160 ≤ Real.exp (-(0.45 / 8)) := by
    have := Real.add_one_le_exp (-(0.45 / 8 : ℝ)); norm_num at this ⊢; linarith
  have h2 : Real.exp (0.45 / 8) ≤ 160 / 151 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (0.45 / 8))
    rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h2 8
  rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith

private lemma log_four_point_five_lt : Real.log 4.5 < 1.7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (97 : ℝ) / 80 ≤ Real.exp (1.7 / 8) := by
    have := Real.add_one_le_exp (1.7 / 8 : ℝ); norm_num at this ⊢; linarith
  have hpow := pow_le_pow_left₀ (by norm_num) h1 8
  rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith

private lemma log_step_const_lt_sixty : Real.log (1.42e25 : ℝ) < 60 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp1 : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hpow10 : (20000 : ℝ) ≤ Real.exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num) hexp1 10
    rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
  have hpow60 := pow_le_pow_left₀ (by norm_num) hpow10 6
  rw [← Real.exp_nat_mul] at hpow60; norm_num at hpow60 ⊢; linarith

/-! ### Elementary Parameter Bounds -/

/-- Every solution to the difference-of-two-repdigits equation satisfies $m \le l$. -/
theorem diff_m_le_l {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) : m ≤ l := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg, hs₁, hs₂, _, hd₁', hd₂, _, _, hm, heq⟩
  have hnn : 0 ≤ thabitWilliamsVal b n s₁ s₂ := thabitWilliamsVal_nonneg hb hs₁ hs₂
  have hle : repdigitVal g d₂ m ≤ repdigitVal g d₁ l := by omega
  have hlt : g ^ (m - 1) < g ^ l :=
    (pow_pred_le_repdigitVal hg hd₂ hm).trans_lt (hle.trans_lt (repdigitVal_lt_pow hg hd₁'))
  have hml : m - 1 < l := (Nat.pow_lt_pow_iff_right (by omega : 1 < g)).mp hlt
  omega

/-- For $g \ge 3$, every solution to the difference-of-two-repdigits equation satisfies
$n < 1.5 \, l \log g$. -/
theorem diff_n_lt_one_five_mul_log_g {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    (n : ℝ) < 1.5 * (l : ℝ) * Real.log g := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg2, hs₁, hs₂, _, hd₁', hd₂, _, hl, hm, heq⟩
  have hr1 : repdigitVal g d₁ l ≤ g ^ l - 1 := repdigitVal_le_pow_sub_one hg2 hd₁'
  have hr2 : 1 ≤ repdigitVal g d₂ m := repdigitVal_pos hg2 hd₂ hm
  have hgl_pos : 1 ≤ g ^ l := Nat.one_le_pow l g (by omega)
  have hbn_le : (b : ℤ) ^ n ≤ ((b : ℤ) + s₁) * (b : ℤ) ^ n := by
    have hbs : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
    have hpow : (0 : ℤ) ≤ (b : ℤ) ^ n := pow_nonneg (by omega) n
    nlinarith only [hbs, hpow]
  have hlt_int : (b : ℤ) ^ n < (g : ℤ) ^ l := by
    rw [thabitWilliamsVal_def] at heq
    have hs₂_ge : (-1 : ℤ) ≤ s₂ := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
    have hr1Z : (repdigitVal g d₁ l : ℤ) ≤ (g : ℤ) ^ l - 1 := by
      simpa [Nat.cast_sub hgl_pos] using Nat.cast_le (α := ℤ).mpr hr1
    have hr2Z : (1 : ℤ) ≤ (repdigitVal g d₂ m : ℤ) := Nat.one_le_cast.mpr hr2
    linarith
  have hlt_real : (b : ℝ) ^ n < (g : ℝ) ^ l := by exact_mod_cast hlt_int
  have hlog : (n : ℝ) * Real.log b < (l : ℝ) * Real.log g := by
    have h := Real.log_lt_log (pow_pos (by exact_mod_cast (by omega : 0 < b)) n) hlt_real
    rwa [Real.log_pow, Real.log_pow] at h
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt
  have hlogb_ge : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hlog2_pos hlogb_ge
  have hlogg_pos : 0 < Real.log g := lt_trans (by norm_num) (log_gt_of_ge_three hg)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hinv : 1 / Real.log b < 1.5 :=
    (one_div_le_one_div_of_le hlog2_pos hlogb_ge).trans_lt inv_log_two_lt
  have hdiv : (n : ℝ) < (l : ℝ) * Real.log g * (1 / Real.log b) := by
    rw [mul_one_div, lt_div_iff₀ hlogb_pos]; exact hlog
  have hmul : (l : ℝ) * Real.log g * (1 / Real.log b) < (l : ℝ) * Real.log g * 1.5 :=
    mul_lt_mul_of_pos_left hinv (mul_pos hl_pos hlogg_pos)
  linarith

/-- For $g \ge 3$, every solution to the difference-of-two-repdigits equation with strictly
positive Thabit/Williams value satisfies
$l < 1.3 (n + 1.6) (\log b / \log g) + 2$. -/
theorem diff_l_lt_one_three_mul_log_ratio_add_two {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    (l : ℝ) < 1.3 * ((n : ℝ) + 1.6) * (Real.log b / Real.log g) + 2 := by
  have hml : m ≤ l := diff_m_le_l hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg2, hs₁, hs₂, hd₁, _, hd₂, hd₂', hl, hm, heq⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hlogb_pos : 0 < Real.log b := lt_trans (by norm_num) (log_gt_of_ge_two hb)
  have hlogg_pos : 0 < Real.log g := lt_trans (by norm_num) (log_gt_of_ge_three hg)
  have hlog_add : Real.log ((b : ℝ) + 1) < 1.6 * Real.log b :=
    log_add_one_lt_one_point_six_mul_log hb
  have htw_le : thabitWilliamsVal b n s₁ s₂ ≤ ((b : ℤ) + 1) * (b : ℤ) ^ n + 1 := by
    rw [thabitWilliamsVal_def]
    have hs₁_le : s₁ ≤ 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
    have hs₂_le : s₂ ≤ 1 := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
    have hbn_nn : (0 : ℤ) ≤ (b : ℤ) ^ n := pow_nonneg (by omega) n
    nlinarith only [hs₁_le, hs₂_le, hbn_nn]
  rcases eq_or_lt_of_le hml with rfl | hlt
  · have hmul_eq : thabitWilliamsVal b n s₁ s₂ * ((g : ℤ) - 1) =
        ((d₁ : ℤ) - d₂) * ((g : ℤ) ^ m - 1) := by
      rw [heq, sub_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2]
      ring
    have hgm_gt : (1 : ℤ) < (g : ℤ) ^ m :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < g)) (by omega)
    have hd_pos : (1 : ℤ) ≤ (d₁ : ℤ) - d₂ := by
      have hprod_pos : 0 < ((d₁ : ℤ) - d₂) * ((g : ℤ) ^ m - 1) := by
        rw [← hmul_eq]; exact mul_pos hpos (by omega)
      have hgt : 0 < (d₁ : ℤ) - d₂ := pos_of_mul_pos_left hprod_pos (by omega)
      omega
    have hrep_eq : (repdigitVal g 1 m : ℤ) * ((d₁ : ℤ) - d₂) =
        (repdigitVal g d₁ m : ℤ) - repdigitVal g d₂ m := by
      apply mul_right_cancel₀ (b := (g : ℤ) - 1) (by omega)
      calc (repdigitVal g 1 m : ℤ) * ((d₁ : ℤ) - d₂) * ((g : ℤ) - 1)
          = (repdigitVal g 1 m : ℤ) * ((g : ℤ) - 1) * ((d₁ : ℤ) - d₂) := by ring
        _ = (1 : ℤ) * ((g : ℤ) ^ m - 1) * ((d₁ : ℤ) - d₂) := by
            rw [intCast_repdigitVal_mul_sub_one hg2]; push_cast; ring
        _ = ((repdigitVal g d₁ m : ℤ) - repdigitVal g d₂ m) * ((g : ℤ) - 1) := by
            rw [sub_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2]
            ring
    have hpow_le : (g : ℤ) ^ (m - 1) ≤ thabitWilliamsVal b n s₁ s₂ := by
      have h1 : (g : ℤ) ^ (m - 1) ≤ (repdigitVal g 1 m : ℤ) := by
        exact_mod_cast pow_pred_le_repdigitVal hg2 (le_refl 1) hm
      have h2 : (repdigitVal g 1 m : ℤ) ≤ (repdigitVal g 1 m : ℤ) * ((d₁ : ℤ) - d₂) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hd_pos
      linarith
    have hreal_lt : (g : ℝ) ^ (m - 1) < (((b : ℝ) + 1) * (b : ℝ) ^ n) ^ (1.3 : ℝ) :=
      (show (g : ℝ) ^ (m - 1) ≤ ((b : ℝ) + 1) * (b : ℝ) ^ n + 1 by
        exact_mod_cast hpow_le.trans htw_le).trans_lt (thabit_upper_lt_rpow hb)
    have hlog_lt := Real.log_lt_log (pow_pos hg_pos (m - 1)) hreal_lt
    rw [Real.log_pow, Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (pow_pos hb_pos n).ne', Real.log_pow,
      Nat.cast_sub hm, Nat.cast_one] at hlog_lt
    have hdiv : (m : ℝ) - 1 < 1.3 * ((n : ℝ) + 1.6) * (Real.log b / Real.log g) := by
      rw [mul_div_assoc', lt_div_iff₀ hlogg_pos]; linarith
    linarith
  · have hl2 : 2 ≤ l := by omega
    have hgm_le : g ^ m ≤ g ^ (l - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_le_tw : (g : ℤ) ^ (l - 2) + 1 ≤ thabitWilliamsVal b n s₁ s₂ := by
      have hmul_le : ((g : ℤ) ^ (l - 2) + 1) * ((g : ℤ) - 1) ≤
          thabitWilliamsVal b n s₁ s₂ * ((g : ℤ) - 1) := by
        rw [heq, sub_mul, intCast_repdigitVal_mul_sub_one hg2, intCast_repdigitVal_mul_sub_one hg2]
        have hgl1 : (g : ℤ) ^ l = (g : ℤ) * (g : ℤ) ^ (l - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
        have hgl2 : (g : ℤ) ^ (l - 1) = (g : ℤ) * (g : ℤ) ^ (l - 2) := by
          have : l - 1 = (l - 2) + 1 := by omega
          rw [this, pow_succ']
        have hd1Z : (1 : ℤ) ≤ d₁ := Nat.one_le_cast.mpr hd₁
        have hd2Z : (d₂ : ℤ) ≤ (g : ℤ) - 1 := by
          simpa [Nat.cast_sub (by omega : 1 ≤ g)] using Nat.cast_le (α := ℤ).mpr hd₂'
        have hgmZ : (g : ℤ) ^ m ≤ (g : ℤ) ^ (l - 1) := by exact_mod_cast hgm_le
        have hgl_ge1 : (1 : ℤ) ≤ (g : ℤ) ^ l := one_le_pow₀ (by omega)
        have hgm_ge1 : (1 : ℤ) ≤ (g : ℤ) ^ m := one_le_pow₀ (by omega)
        have hgl2_ge1 : (1 : ℤ) ≤ (g : ℤ) ^ (l - 2) := one_le_pow₀ (by omega)
        nlinarith only [hgl1, hgl2, hd1Z, hd2Z, hgmZ, hgl_ge1, hgm_ge1, hgl2_ge1]
      exact le_of_mul_le_mul_right hmul_le (by omega)
    have hgl2_le : (g : ℝ) ^ (l - 2) ≤ ((b : ℝ) + 1) * (b : ℝ) ^ n := by
      have : (g : ℤ) ^ (l - 2) ≤ ((b : ℤ) + 1) * (b : ℤ) ^ n := by linarith
      exact_mod_cast this
    have hlog_le := Real.log_le_log (pow_pos hg_pos (l - 2)) hgl2_le
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hb_pos n).ne',
      Real.log_pow, Nat.cast_sub hl2] at hlog_le
    have hratio_pos : 0 < ((n : ℝ) + 1.6) * (Real.log b / Real.log g) :=
      mul_pos (by positivity) (div_pos hlogb_pos hlogg_pos)
    have hdiv : (l : ℝ) - 2 < ((n : ℝ) + 1.6) * (Real.log b / Real.log g) := by
      rw [mul_div_assoc', lt_div_iff₀ hlogg_pos]; norm_num at hlog_le; linarith
    linarith

/-- Counterexample showing the necessity of positivity of `thabitWilliamsVal` in the upper bound
on `l`: at `(b, n, s₁, s₂) = (2, 0, -1, -1)`, every base `g ≥ 2` admits solutions with arbitrarily
large length `l`. -/
theorem exists_diffRepdigitSolution_violating_l_bound {g : ℕ} (hg : 2 ≤ g) (B : ℝ) :
    ∃ d l, IsDiffRepdigitSolution 2 g (-1) (-1) d d l l 0 ∧ B < (l : ℝ) := by
  obtain ⟨l, hl⟩ := exists_nat_gt (max B 1)
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) < l := lt_of_le_of_lt (le_max_right B 1) hl
    exact_mod_cast this.le
  exact ⟨1, l, isDiffRepdigitSolution_two_zero_mm hg (le_refl 1) (by omega) hl1,
    lt_of_le_of_lt (le_max_left B 1) hl⟩

/-! ### Linear Forms $\Lambda_3$ and $\Lambda_4$ -/

/-- First multiplicative linear form minus one for the difference equation:
$\Lambda_3 = \frac{(b + s_1) b^n (g - 1)}{d_1 g^l} - 1$. -/
noncomputable def diffLambda₃ (b g : ℕ) (s₁ : ℤ) (d₁ l n : ℕ) : ℝ :=
  ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) / ((d₁ : ℝ) * (g : ℝ) ^ l) - 1

/-- Definitional unfolding of `diffLambda₃`. -/
theorem diffLambda₃_def (b g : ℕ) (s₁ : ℤ) (d₁ l n : ℕ) :
    diffLambda₃ b g s₁ d₁ l n =
      ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) / ((d₁ : ℝ) * (g : ℝ) ^ l) - 1 := by
  rw [diffLambda₃]

/-- Upper bound $|\Lambda_3| < 1 / g^{l - m - 2}$ for every solution to the
difference-of-two-repdigits equation. -/
theorem abs_diffLambda₃_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    |diffLambda₃ b g s₁ d₁ l n| < 1 / (g : ℝ) ^ ((l : ℤ) - m - 2) := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨_, hg, _, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm, heq⟩
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hgl_pos : (0 : ℝ) < (g : ℝ) ^ l := pow_pos hg_pos l
  have hden_pos : (0 : ℝ) < (d₁ : ℝ) * (g : ℝ) ^ l := mul_pos hd₁_pos hgl_pos
  have hmulZ : ((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) - (d₁ : ℤ) * (g : ℤ) ^ l =
      -s₂ * ((g : ℤ) - 1) - (d₂ : ℤ) * (g : ℤ) ^ m - ((d₁ : ℤ) - d₂) := by
    have h := congrArg (· * ((g : ℤ) - 1)) heq
    rw [thabitWilliamsVal_def, sub_mul, intCast_repdigitVal_mul_sub_one hg,
      intCast_repdigitVal_mul_sub_one hg] at h
    linarith
  have hnum_lt : |((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) - (d₁ : ℤ) * (g : ℤ) ^ l| <
      (g : ℤ) ^ (m + 2) := by
    rw [hmulZ]
    have hgm_ge : (g : ℤ) ≤ (g : ℤ) ^ m := by
      calc (g : ℤ) = (g : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (g : ℤ) ^ m := pow_le_pow_right₀ (by omega) hm
    have hg_ge2 : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have hd1_lo : (1 : ℤ) ≤ d₁ := Nat.one_le_cast.mpr hd₁
    have hd1_hi : (d₁ : ℤ) ≤ (g : ℤ) - 1 := by
      simpa [Nat.cast_sub (by omega : 1 ≤ g)] using Nat.cast_le (α := ℤ).mpr hd₁'
    have hd2_lo : (1 : ℤ) ≤ d₂ := Nat.one_le_cast.mpr hd₂
    have hd2_hi : (d₂ : ℤ) ≤ (g : ℤ) - 1 := by
      simpa [Nat.cast_sub (by omega : 1 ≤ g)] using Nat.cast_le (α := ℤ).mpr hd₂'
    have hd2_mul : (d₂ : ℤ) * (g : ℤ) ^ m ≤ ((g : ℤ) - 1) * (g : ℤ) ^ m :=
      mul_le_mul_of_nonneg_right hd2_hi (by linarith)
    have hgm_mul : (2 : ℤ) * (g : ℤ) ^ m ≤ (g : ℤ) * (g : ℤ) ^ m :=
      mul_le_mul_of_nonneg_right hg_ge2 (by linarith)
    have hpow2 : (2 : ℤ) * ((g : ℤ) * (g : ℤ) ^ m) ≤ (g : ℤ) ^ (m + 2) := by
      have heq2 : (g : ℤ) ^ (m + 2) = (g : ℤ) * ((g : ℤ) * (g : ℤ) ^ m) := by
        rw [pow_add, pow_two]; ring
      rw [heq2]; exact mul_le_mul_of_nonneg_right hg_ge2 (by nlinarith only [hg_ge2, hgm_ge])
    rw [abs_lt]
    rcases isSign_iff.mp hs₂ with rfl | rfl <;> constructor <;>
      nlinarith only [hgm_ge, hg_ge2, hd1_lo, hd1_hi, hd2_lo, hd2_hi, hd2_mul, hgm_mul, hpow2]
  have hnum_ltR : |((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) - (d₁ : ℝ) * (g : ℝ) ^ l| <
      (g : ℝ) ^ (m + 2) := by exact_mod_cast hnum_lt
  have hdiff_eq : diffLambda₃ b g s₁ d₁ l n =
      (((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) - (d₁ : ℝ) * (g : ℝ) ^ l) /
        ((d₁ : ℝ) * (g : ℝ) ^ l) := by
    rw [diffLambda₃_def, sub_div, div_self hden_pos.ne']
  have hlt_div : |diffLambda₃ b g s₁ d₁ l n| < (g : ℝ) ^ (m + 2) / ((d₁ : ℝ) * (g : ℝ) ^ l) := by
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
    exact div_lt_div_of_pos_right hnum_ltR hden_pos
  have hd1_ge1 : (1 : ℝ) ≤ d₁ := Nat.one_le_cast.mpr hd₁
  have hle_drop : (g : ℝ) ^ (m + 2) / ((d₁ : ℝ) * (g : ℝ) ^ l) ≤ (g : ℝ) ^ (m + 2) / (g : ℝ) ^ l :=
    div_le_div_of_nonneg_left (by positivity) hgl_pos (le_mul_of_one_le_left hgl_pos.le hd1_ge1)
  have hpow_eq : (g : ℝ) ^ (m + 2) / (g : ℝ) ^ l = 1 / (g : ℝ) ^ ((l : ℤ) - m - 2) := by
    rw [← zpow_natCast (g : ℝ) (m + 2), ← zpow_natCast (g : ℝ) l, ← zpow_sub₀ hg_pos.ne',
      one_div, ← zpow_neg]
    congr 1; push_cast; ring
  exact hlt_div.trans_le (hpow_eq ▸ hle_drop)

/-- Non-vanishing of the first linear form: $\Lambda_3 \ne 0$ for every solution to the
difference-of-two-repdigits equation. -/
theorem diffLambda₃_ne_zero {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    diffLambda₃ b g s₁ d₁ l n ≠ 0 := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg, hs₁, hs₂, hd₁, hd₁', hd₂, _, _, hm, heq⟩
  intro hzero
  rw [diffLambda₃_def, sub_eq_zero] at hzero
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hden_ne : ((d₁ : ℝ) * (g : ℝ) ^ l) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero l hg_pos.ne')
  have hmulR : ((b : ℝ) + s₁) * (b : ℝ) ^ n * ((g : ℝ) - 1) = (d₁ : ℝ) * (g : ℝ) ^ l :=
    (div_eq_one_iff_eq hden_ne).mp hzero
  have hmulZ : ((b : ℤ) + s₁) * (b : ℤ) ^ n * ((g : ℤ) - 1) = (d₁ : ℤ) * (g : ℤ) ^ l := by
    exact_mod_cast hmulR
  have hbs_pos : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  set a : ℕ := ((b : ℤ) + s₁).toNat
  have ha_cast : (a : ℤ) = (b : ℤ) + s₁ := Int.toNat_of_nonneg (by omega)
  have hmulN : a * b ^ n * (g - 1) = d₁ * g ^ l := by
    have hZ : ((a * b ^ n * (g - 1) : ℕ) : ℤ) = ((d₁ * g ^ l : ℕ) : ℤ) := by
      push_cast; rw [ha_cast, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]; exact hmulZ
    exact_mod_cast hZ
  have hcop_g : Nat.Coprime (g - 1) g := by
    have h1 : g = (g - 1) + 1 := by omega
    conv_rhs => rw [h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (g - 1))
  have hdvd_d1 : (g - 1) ∣ d₁ :=
    (hcop_g.pow_right l).dvd_of_dvd_mul_right ⟨a * b ^ n, by linarith⟩
  have hd1_eq : d₁ = g - 1 := le_antisymm hd₁' (Nat.le_of_dvd hd₁ hdvd_d1)
  have hpow_eq : ((b : ℤ) + s₁) * (b : ℤ) ^ n = (g : ℤ) ^ l := by
    apply mul_right_cancel₀ (b := (g : ℤ) - 1) (by omega)
    rw [hmulZ, hd1_eq, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]; ring
  have hrep1 : (repdigitVal g d₁ l : ℤ) = (g : ℤ) ^ l - 1 := by
    apply mul_right_cancel₀ (b := (g : ℤ) - 1) (by omega)
    rw [intCast_repdigitVal_mul_sub_one hg, hd1_eq, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    ring
  rw [thabitWilliamsVal_def, hpow_eq, hrep1] at heq
  have hrep2_pos : (0 : ℤ) < repdigitVal g d₂ m := Nat.cast_pos.mpr (repdigitVal_pos hg hd₂ hm)
  rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega

/-- Second multiplicative linear form minus one for the difference equation:
$\Lambda_4 = \frac{(d_1 g^{l - m} - d_2) g^m}{(g - 1)(b + s_1) b^n} - 1$. -/
noncomputable def diffLambda₄ (b g : ℕ) (s₁ : ℤ) (d₁ d₂ l m n : ℕ) : ℝ :=
  ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m /
    (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) - 1

/-- Definitional unfolding of `diffLambda₄`. -/
theorem diffLambda₄_def (b g : ℕ) (s₁ : ℤ) (d₁ d₂ l m n : ℕ) :
    diffLambda₄ b g s₁ d₁ d₂ l m n =
      ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m /
        (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) - 1 := by
  rw [diffLambda₄]

/-- Upper bound $|\Lambda_4| < 1 / b^{n - 1}$ for every solution to the
difference-of-two-repdigits equation. -/
theorem abs_diffLambda₄_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    |diffLambda₄ b g s₁ d₁ d₂ l m n| < 1 / (b : ℝ) ^ ((n : ℤ) - 1) := by
  have hml : m ≤ l := diff_m_le_l hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, _, heq⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hbs_ge1 : (1 : ℝ) ≤ (b : ℝ) + s₁ := by
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> (push_cast; linarith)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hden_pos : (0 : ℝ) < ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := by positivity
  have hpow_split : (g : ℝ) ^ (l - m) * (g : ℝ) ^ m = (g : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hml]
  have hmulZ : (d₁ : ℤ) * (g : ℤ) ^ l - (d₂ : ℤ) * (g : ℤ) ^ m -
      ((g : ℤ) - 1) * ((b : ℤ) + s₁) * (b : ℤ) ^ n =
      s₂ * ((g : ℤ) - 1) + ((d₁ : ℤ) - d₂) := by
    have h := congrArg (· * ((g : ℤ) - 1)) heq
    rw [thabitWilliamsVal_def, sub_mul, intCast_repdigitVal_mul_sub_one hg,
      intCast_repdigitVal_mul_sub_one hg] at h
    linarith
  have hnum_eq : ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m -
      ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n =
      (s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) - d₂) := by
    have hR : (d₁ : ℝ) * (g : ℝ) ^ l - (d₂ : ℝ) * (g : ℝ) ^ m -
        ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n =
        (s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) - d₂) := by exact_mod_cast hmulZ
    calc ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m -
            ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n
        = (d₁ : ℝ) * ((g : ℝ) ^ (l - m) * (g : ℝ) ^ m) - (d₂ : ℝ) * (g : ℝ) ^ m -
            ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := by ring
      _ = (d₁ : ℝ) * (g : ℝ) ^ l - (d₂ : ℝ) * (g : ℝ) ^ m -
            ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := by rw [hpow_split]
      _ = (s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) - d₂) := hR
  have hnum_lt : |(s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) - d₂)| < 2 * ((g : ℝ) - 1) := by
    have hd1_lo : (1 : ℝ) ≤ d₁ := Nat.one_le_cast.mpr hd₁
    have hd1_hi : (d₁ : ℝ) ≤ (g : ℝ) - 1 := by
      simpa [Nat.cast_sub (by omega : 1 ≤ g)] using Nat.cast_le (α := ℝ).mpr hd₁'
    have hd2_lo : (1 : ℝ) ≤ d₂ := Nat.one_le_cast.mpr hd₂
    have hd2_hi : (d₂ : ℝ) ≤ (g : ℝ) - 1 := by
      simpa [Nat.cast_sub (by omega : 1 ≤ g)] using Nat.cast_le (α := ℝ).mpr hd₂'
    rw [abs_lt]
    rcases isSign_iff.mp hs₂ with rfl | rfl <;> constructor <;> push_cast <;> linarith
  have hdiff_eq : diffLambda₄ b g s₁ d₁ d₂ l m n =
      ((s₂ : ℝ) * ((g : ℝ) - 1) + ((d₁ : ℝ) - d₂)) /
        (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) := by
    rw [diffLambda₄_def, ← hnum_eq, sub_div, div_self hden_pos.ne']
  have hlt1 : |diffLambda₄ b g s₁ d₁ d₂ l m n| <
      2 * ((g : ℝ) - 1) / (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) := by
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
    exact div_lt_div_of_pos_right hnum_lt hden_pos
  have h2_le : (2 : ℝ) ≤ (b : ℝ) * ((b : ℝ) + s₁) := by
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith only [hbR, hbs_ge1]
  have hle2 : 2 * ((g : ℝ) - 1) / (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) ≤
      (b : ℝ) / (b : ℝ) ^ n := by
    rw [div_le_div_iff₀ hden_pos hbn_pos]
    have hmul := mul_le_mul_of_nonneg_right h2_le (mul_pos hg1_pos hbn_pos).le
    linarith
  have hpow_eq : (b : ℝ) / (b : ℝ) ^ n = 1 / (b : ℝ) ^ ((n : ℤ) - 1) := by
    have h1 : (b : ℝ) / (b : ℝ) ^ n = (b : ℝ) ^ (1 : ℤ) / (b : ℝ) ^ (n : ℤ) := by
      rw [zpow_one, zpow_natCast]
    rw [h1, ← zpow_sub₀ hb_pos.ne', one_div, ← zpow_neg]
    congr 1; ring
  exact hlt1.trans_le (hpow_eq ▸ hle2)

/-- Non-vanishing of the second linear form: $\Lambda_4 \ne 0$ for every solution to the
difference-of-two-repdigits equation. -/
theorem diffLambda₄_ne_zero {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    diffLambda₄ b g s₁ d₁ d₂ l m n ≠ 0 := by
  have hml : m ≤ l := diff_m_le_l hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨hb, hg, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, _, heq⟩
  intro hzero
  rw [diffLambda₄_def, sub_eq_zero] at hzero
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hbs_pos : (0 : ℝ) < (b : ℝ) + s₁ := by
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
    rcases isSign_iff.mp hs₁ with rfl | rfl <;> norm_num <;> linarith
  have hden_ne : (((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n) ≠ 0 := by positivity
  have hmulR : ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m =
      ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n :=
    (div_eq_one_iff_eq hden_ne).mp hzero
  have hpow_split : (g : ℝ) ^ (l - m) * (g : ℝ) ^ m = (g : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hml]
  have hmulR' : (d₁ : ℝ) * (g : ℝ) ^ l - (d₂ : ℝ) * (g : ℝ) ^ m =
      ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := by
    calc (d₁ : ℝ) * (g : ℝ) ^ l - (d₂ : ℝ) * (g : ℝ) ^ m
        = (d₁ : ℝ) * ((g : ℝ) ^ (l - m) * (g : ℝ) ^ m) - (d₂ : ℝ) * (g : ℝ) ^ m := by
            rw [hpow_split]
      _ = ((d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂) * (g : ℝ) ^ m := by ring
      _ = ((g : ℝ) - 1) * ((b : ℝ) + s₁) * (b : ℝ) ^ n := hmulR
  have hmulZ : (d₁ : ℤ) * (g : ℤ) ^ l - (d₂ : ℤ) * (g : ℤ) ^ m =
      ((g : ℤ) - 1) * ((b : ℤ) + s₁) * (b : ℤ) ^ n := by exact_mod_cast hmulR'
  have h := congrArg (· * ((g : ℤ) - 1)) heq
  rw [thabitWilliamsVal_def, sub_mul, intCast_repdigitVal_mul_sub_one hg,
    intCast_repdigitVal_mul_sub_one hg] at h
  have hs_eq : s₂ * ((g : ℤ) - 1) = (d₂ : ℤ) - d₁ := by linarith
  rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega

/-! ### Step 1 and Step 2 Matveev Bounds -/

/-- Step 1 Matveev bound: for $g \ge 3$, every solution to the difference-of-two-repdigits
equation satisfies
$l - m < 3.73 \cdot 10^{11} (1 + \log(1.5 \, l \log g)) \log b \log(\max(b, g))$. -/
theorem diff_l_sub_m_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n) :
    (l : ℝ) - m <
      3.73e11 * (1 + Real.log (1.5 * l * Real.log g)) * Real.log b *
        Real.log (max (b : ℝ) g) := by
  have hn_lt : (n : ℝ) < 1.5 * (l : ℝ) * Real.log g := diff_n_lt_one_five_mul_log_g hg hsol
  have hΛ_ne : diffLambda₃ b g s₁ d₁ l n ≠ 0 := diffLambda₃_ne_zero hsol
  have hΛ_lt : |diffLambda₃ b g s₁ d₁ l n| < 1 / (g : ℝ) ^ ((l : ℤ) - m - 2) :=
    abs_diffLambda₃_lt hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, hd₁, hd₁', _, _, hl, _, _⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hlogb_gt : (0.6931 : ℝ) < Real.log b := log_gt_of_ge_two hb
  have hlogg_gt : (1.0986 : ℝ) < Real.log g := log_gt_of_ge_three hg
  have hlogM_gt : (1.0986 : ℝ) < Real.log (max (b : ℝ) g) := log_max_gt_of_ge_three hg
  set B : ℝ := 1.5 * (l : ℝ) * Real.log g
  have hl_ge1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hB_gt1 : 1 < B := by simp only [B]; nlinarith only [hl_ge1, hlogg_gt]
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
  have hbs_pos : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  set a : ℕ := ((b : ℤ) + s₁).toNat
  have ha_cast : (a : ℤ) = (b : ℤ) + s₁ := Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have ha_le : a ≤ b + 1 := by
    have : (b : ℤ) + s₁ ≤ (b : ℤ) + 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
    omega
  set p₃ : ℕ := a * (g - 1)
  have hp₃_pos : 1 ≤ p₃ := Nat.mul_pos ha_pos (by omega)
  set q₁ : ℚ := (b : ℚ)
  set q₂ : ℚ := (g : ℚ)
  set q₃ : ℚ := (p₃ : ℚ) / (d₁ : ℚ)
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (by omega)
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (by omega)
  have hq₃_pos : 0 < q₃ := div_pos (Nat.cast_pos.mpr hp₃_pos) (Nat.cast_pos.mpr hd₁)
  have hΛ_eq : (q₁ : ℝ) ^ (n : ℤ) * (q₂ : ℝ) ^ (-(l : ℤ)) * (q₃ : ℝ) ^ (1 : ℤ) - 1 =
      diffLambda₃ b g s₁ d₁ l n := by
    have haR : (a : ℝ) = (b : ℝ) + s₁ := by exact_mod_cast ha_cast
    have hg1R : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ g)]; norm_num
    rw [diffLambda₃_def]
    simp only [q₁, q₂, q₃, p₃, Nat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, haR,
      hg1R, zpow_natCast, zpow_neg, zpow_one]
    field_simp [(pow_pos hg_pos l).ne', (Nat.cast_pos.mpr hd₁).ne']
  have hB₁ : |((n : ℤ) : ℝ)| ≤ B := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]; exact hn_lt.le
  have hB₂ : |((-(l : ℤ) : ℤ) : ℝ)| ≤ B := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)]
    simp only [B]; nlinarith only [hl_ge1, hlogg_gt]
  have hB₃ : |((1 : ℤ) : ℝ)| ≤ B := by norm_num; linarith
  have hA₃_bound : Real.log (max (p₃ : ℝ) d₁) ≤ 2.6 * Real.log (max (b : ℝ) g) := by
    have hd₁_le_p₃ : d₁ ≤ p₃ := hd₁'.trans (Nat.le_mul_of_pos_left _ ha_pos)
    rw [max_eq_left (Nat.cast_le.mpr hd₁_le_p₃)]
    have hp₃_le : (p₃ : ℝ) ≤ ((b : ℝ) + 1) * (g : ℝ) := by
      have h1 : p₃ ≤ (b + 1) * g := Nat.mul_le_mul ha_le (by omega)
      exact_mod_cast h1
    have hlog_p₃ : Real.log (p₃ : ℝ) ≤ Real.log ((b : ℝ) + 1) + Real.log g := by
      rw [← Real.log_mul (by positivity) hg_pos.ne']
      exact Real.log_le_log (Nat.cast_pos.mpr hp₃_pos) hp₃_le
    have h1 := log_add_one_lt_one_point_six_mul_log hb
    have h2 : Real.log b ≤ Real.log (max (b : ℝ) g) := Real.log_le_log hb_pos (le_max_left _ _)
    have h3 : Real.log g ≤ Real.log (max (b : ℝ) g) := Real.log_le_log hg_pos (le_max_right _ _)
    linarith
  have hmat := log_abs_rat_three_gt hq₁_pos hq₂_pos hq₃_pos (hΛ_eq.symm ▸ hΛ_ne)
    hB₁ hB₂ hB₃ (max_height_abs_log_nat_le hb) (max_height_abs_log_nat_le (by omega))
    (max_height_abs_log_div_nat_le hp₃_pos hd₁ hA₃_bound (by linarith))
  rw [hΛ_eq] at hmat
  have hlog_upper : Real.log |diffLambda₃ b g s₁ d₁ l n| < -(((l : ℝ) - m - 2) * Real.log g) := by
    have h1 := Real.log_lt_log (abs_pos.mpr hΛ_ne) hΛ_lt
    rw [one_div, Real.log_inv, Real.log_zpow] at h1; push_cast at h1; linarith
  have hdiv_lt : (l : ℝ) - m - 2 <
      (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6) * (1 + Real.log B) *
        Real.log b * Real.log (max (b : ℝ) g) := by
    nlinarith only [hmat, hlog_upper, hlogg_gt]
  set P : ℝ := (1 + Real.log B) * Real.log b * Real.log (max (b : ℝ) g)
  have hP_gt : (0.7 : ℝ) < P := by
    have h1 : (0.7 : ℝ) < Real.log b * Real.log (max (b : ℝ) g) := by
      nlinarith only [hlogb_gt, hlogM_gt]
    simp only [P]; nlinarith only [h1, hlogB_pos]
  have hC : 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6 < 3.7232e11 := by
    have := matveev_three_const_lt; linarith
  have hmul_C : (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6) * P < 3.7232e11 * P :=
    mul_lt_mul_of_pos_right hC (by linarith only [hP_gt])
  have hgap : (2 : ℝ) < (3.73e11 - 3.7232e11) * P := by nlinarith only [hP_gt]
  calc (l : ℝ) - m < 3.7232e11 * P + 2 := by
        have hP_eq : (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6) * (1 + Real.log B) *
            Real.log b * Real.log (max (b : ℝ) g) =
            (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 2.6) * P := by simp only [P]; ring
        linarith only [hdiv_lt, hmul_C, hP_eq]
    _ < 3.73e11 * P := by linarith only [hgap]
    _ = 3.73e11 * (1 + Real.log (1.5 * l * Real.log g)) * Real.log b *
          Real.log (max (b : ℝ) g) := by simp only [P, B]; ring

private lemma diff_num_pos {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    d₂ < d₁ * g ^ (l - m) := by
  have hml : m ≤ l := diff_m_le_l hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨_, hg, _, _, hd₁, _, _, hd₂', _, hm, heq⟩
  rcases eq_or_lt_of_le hml with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    have hmul_eq : thabitWilliamsVal b n s₁ s₂ * ((g : ℤ) - 1) =
        ((d₁ : ℤ) - d₂) * ((g : ℤ) ^ m - 1) := by
      rw [heq, sub_mul, intCast_repdigitVal_mul_sub_one hg, intCast_repdigitVal_mul_sub_one hg]
      ring
    have hgm_gt : (1 : ℤ) < (g : ℤ) ^ m :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < g)) (by omega)
    have hprod : 0 < ((d₁ : ℤ) - d₂) * ((g : ℤ) ^ m - 1) := by
      rw [← hmul_eq]; exact mul_pos hpos (by omega)
    have hgt : 0 < (d₁ : ℤ) - d₂ := pos_of_mul_pos_left hprod (by omega)
    omega
  · have h1 : g ≤ g ^ (l - m) := by
      calc g = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ (l - m) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : g ^ (l - m) ≤ d₁ * g ^ (l - m) := Nat.le_mul_of_pos_left _ hd₁
    omega

private lemma diff_step2_max_le_g_pow {b g d₁ d₂ l m a : ℕ}
    (hb : 2 ≤ b) (hg : 3 ≤ g) (hd₁' : d₁ ≤ g - 1) (ha_le : a ≤ b + 1)
    (hcase : b ≤ g ∨ b ≤ g ^ (l - m)) :
    max ((d₁ * g ^ (l - m) - d₂ : ℕ) : ℝ) (((g - 1) * a : ℕ) : ℝ) ≤ (g : ℝ) ^ (l - m + 2) := by
  refine max_le ?_ ?_
  · have hp : d₁ * g ^ (l - m) - d₂ ≤ g ^ (l - m + 1) := by
      calc d₁ * g ^ (l - m) - d₂ ≤ d₁ * g ^ (l - m) := Nat.sub_le _ _
        _ ≤ g * g ^ (l - m) := Nat.mul_le_mul_right _ (by omega)
        _ = g ^ (l - m + 1) := by rw [pow_succ']
    exact_mod_cast hp.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rcases hcase with hbg | hbgpow
    · have hr : (g - 1) * a ≤ g ^ 2 := by
        have h1 : (g - 1) * a ≤ (g - 1) * (g + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : (g - 1) * (g + 1) ≤ g ^ 2 := by zify [show 1 ≤ g by omega]; nlinarith
        exact h1.trans h2
      exact_mod_cast hr.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have hlm1 : 1 ≤ l - m := by
        by_contra h0; push Not at h0
        have : l - m = 0 := by omega
        rw [this, pow_zero] at hbgpow; omega
      have hg_le : g ≤ g ^ (l - m) := by
        calc g = g ^ 1 := (pow_one g).symm
          _ ≤ g ^ (l - m) := Nat.pow_le_pow_right (by omega) hlm1
      have hr : (g - 1) * a ≤ g ^ (l - m + 1) := by
        have h1 : (g - 1) * a ≤ (g - 1) * (g ^ (l - m) + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : (g - 1) * (g ^ (l - m) + 1) ≤ g ^ (l - m + 1) := by
          rw [pow_succ']; zify [show 1 ≤ g by omega] at hg_le ⊢; nlinarith
        exact h1.trans h2
      exact_mod_cast hr.trans (Nat.pow_le_pow_right (by omega) (by omega))

private lemma diff_step2_max_le_b_sq {b g d₁ d₂ l m a : ℕ}
    (hb : 2 ≤ b) (hd₁' : d₁ ≤ g - 1) (ha_le : a ≤ b + 1)
    (hgb : g < b) (hpow_lt : g ^ (l - m) < b) :
    max ((d₁ * g ^ (l - m) - d₂ : ℕ) : ℝ) (((g - 1) * a : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by
  refine max_le ?_ ?_
  · have hp : d₁ * g ^ (l - m) - d₂ ≤ b ^ 2 := by
      have h1 : d₁ * g ^ (l - m) - d₂ ≤ d₁ * g ^ (l - m) := Nat.sub_le _ _
      have h2 : d₁ * g ^ (l - m) ≤ b * b := Nat.mul_le_mul (by omega) hpow_lt.le
      simpa [sq] using h1.trans h2
    exact_mod_cast hp
  · have hr : (g - 1) * a ≤ b ^ 2 := by
      have h1 : (g - 1) * a ≤ (b - 2) * (b + 1) := Nat.mul_le_mul (by omega) ha_le
      have h2 : (b - 2) * (b + 1) ≤ b ^ 2 := by zify [show 2 ≤ b by omega]; nlinarith
      exact h1.trans h2
    exact_mod_cast hr

/-- Step 2 Matveev bound: for $g \ge 3$, every solution to the difference-of-two-repdigits
equation with strictly positive Thabit/Williams value satisfies
$n < 5.38 \cdot 10^{22} (1 + \log(1.5 \, l \log g))^2 \log^2 g \log b \log(\max(b, g))$. -/
theorem diff_n_lt_step2 {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    (n : ℝ) <
      5.38e22 * (1 + Real.log (1.5 * l * Real.log g)) ^ 2 *
        (Real.log g) ^ 2 * Real.log b * Real.log (max (b : ℝ) g) := by
  have hml : m ≤ l := diff_m_le_l hsol
  have hn_lt : (n : ℝ) < 1.5 * (l : ℝ) * Real.log g := diff_n_lt_one_five_mul_log_g hg hsol
  have hstep1 := diff_l_sub_m_lt hg hsol
  have hΛ_ne : diffLambda₄ b g s₁ d₁ d₂ l m n ≠ 0 := diffLambda₄_ne_zero hsol
  have hΛ_lt : |diffLambda₄ b g s₁ d₁ d₂ l m n| < 1 / (b : ℝ) ^ ((n : ℤ) - 1) :=
    abs_diffLambda₄_lt hsol
  have hnum_gt : d₂ < d₁ * g ^ (l - m) := diff_num_pos hsol hpos
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, _, _, hd₁', _, _, hl, _, _⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlogb_gt : (0.6931 : ℝ) < Real.log b := log_gt_of_ge_two hb
  have hlogg_gt : (1.0986 : ℝ) < Real.log g := log_gt_of_ge_three hg
  have hlogM_gt : (1.0986 : ℝ) < Real.log (max (b : ℝ) g) := log_max_gt_of_ge_three hg
  set B : ℝ := 1.5 * (l : ℝ) * Real.log g
  have hl_ge1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hB_gt1 : 1 < B := by simp only [B]; nlinarith only [hl_ge1, hlogg_gt]
  set K : ℝ := 1 + Real.log B
  have hK_gt1 : 1 < K := by simp only [K]; linarith [Real.log_pos hB_gt1]
  have hbs_pos : (1 : ℤ) ≤ (b : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  set a : ℕ := ((b : ℤ) + s₁).toNat
  have ha_cast : (a : ℤ) = (b : ℤ) + s₁ := Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have ha_le : a ≤ b + 1 := by
    have : (b : ℤ) + s₁ ≤ (b : ℤ) + 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
    omega
  set p₃ : ℕ := d₁ * g ^ (l - m) - d₂
  set r₃ : ℕ := (g - 1) * a
  have hp₃_pos : 1 ≤ p₃ := by omega
  have hr₃_pos : 1 ≤ r₃ := Nat.mul_pos (by omega) ha_pos
  set q₁ : ℚ := (b : ℚ)
  set q₂ : ℚ := (g : ℚ)
  set q₃ : ℚ := (p₃ : ℚ) / (r₃ : ℚ)
  have hq₁_pos : 0 < q₁ := Nat.cast_pos.mpr (by omega)
  have hq₂_pos : 0 < q₂ := Nat.cast_pos.mpr (by omega)
  have hq₃_pos : 0 < q₃ := div_pos (Nat.cast_pos.mpr hp₃_pos) (Nat.cast_pos.mpr hr₃_pos)
  have hΛ_eq : (q₁ : ℝ) ^ (-(n : ℤ)) * (q₂ : ℝ) ^ (m : ℤ) * (q₃ : ℝ) ^ (1 : ℤ) - 1 =
      diffLambda₄ b g s₁ d₁ d₂ l m n := by
    have haR : (a : ℝ) = (b : ℝ) + s₁ := by exact_mod_cast ha_cast
    have hg1R : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ g)]; norm_num
    have hp₃R : (p₃ : ℝ) = (d₁ : ℝ) * (g : ℝ) ^ (l - m) - d₂ := by
      rw [Nat.cast_sub hnum_gt.le]; push_cast; ring
    have ha_ne : ((b : ℝ) + s₁) ≠ 0 := by rw [← haR]; exact Nat.cast_ne_zero.mpr (by omega)
    have hg1_ne : ((g : ℝ) - 1) ≠ 0 := by rw [← hg1R]; exact Nat.cast_ne_zero.mpr (by omega)
    rw [diffLambda₄_def]
    simp only [q₁, q₂, q₃, r₃, Nat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, hp₃R,
      haR, hg1R, zpow_natCast, zpow_neg, zpow_one]
    field_simp [(pow_pos hb_pos n).ne', ha_ne, hg1_ne]
  have hB₁ : |((-(n : ℤ) : ℤ) : ℝ)| ≤ B := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]; exact hn_lt.le
  have hB₂ : |((m : ℤ) : ℝ)| ≤ B := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
    have hm_le : (m : ℝ) ≤ l := Nat.cast_le.mpr hml
    simp only [B]; nlinarith only [hm_le, hl_ge1, hlogg_gt]
  have hB₃ : |((1 : ℤ) : ℝ)| ≤ B := by norm_num; linarith
  have hlog_upper : Real.log |diffLambda₄ b g s₁ d₁ d₂ l m n| < -(((n : ℝ) - 1) * Real.log b) := by
    have h1 := Real.log_lt_log (abs_pos.mpr hΛ_ne) hΛ_lt
    rw [one_div, Real.log_inv, Real.log_zpow] at h1; push_cast at h1; linarith
  have hmat_bound : ∀ A₃ : ℝ,
      Real.log (max (p₃ : ℝ) r₃) ≤ A₃ → (0.16 : ℝ) ≤ A₃ →
      (n : ℝ) < 1.432e11 * K * A₃ * Real.log g + 1 := by
    intro A₃ hA₃ h016
    have hmat := log_abs_rat_three_gt hq₁_pos hq₂_pos hq₃_pos (hΛ_eq.symm ▸ hΛ_ne)
      hB₁ hB₂ hB₃ (max_height_abs_log_nat_le hb) (max_height_abs_log_nat_le (by omega))
      (max_height_abs_log_div_nat_le hp₃_pos hr₃_pos hA₃ h016)
    rw [hΛ_eq] at hmat
    have h2 : (n : ℝ) - 1 < (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ)) * K * A₃ * Real.log g := by
      nlinarith only [hmat, hlog_upper, hlogb_gt]
    have hpos_fac : 0 < K * A₃ * Real.log g := by
      have : 0 < A₃ := lt_of_lt_of_le (by norm_num) h016
      positivity
    have h3 : (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ)) * (K * A₃ * Real.log g) <
        1.432e11 * (K * A₃ * Real.log g) :=
      mul_lt_mul_of_pos_right (by linarith [matveev_three_const_lt]) hpos_fac
    linarith only [h2, h3]
  by_cases hcase : b ≤ g ∨ b ≤ g ^ (l - m)
  · have hA₃ : Real.log (max (p₃ : ℝ) r₃) ≤ ((l : ℝ) - m + 2) * Real.log g := by
      have hmax := diff_step2_max_le_g_pow (d₂ := d₂) hb hg hd₁' ha_le hcase
      have h1 := Real.log_le_log (lt_of_lt_of_le (Nat.cast_pos.mpr hp₃_pos) (le_max_left _ _)) hmax
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_sub hml, Nat.cast_ofNat] at h1
    have hlm_nn : (0 : ℝ) ≤ (l : ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr hml)
    have hn_mat := hmat_bound (((l : ℝ) - m + 2) * Real.log g) hA₃
      (by nlinarith only [hlm_nn, hlogg_gt])
    set P : ℝ := K * Real.log b * Real.log (max (b : ℝ) g)
    have hP_gt : (0.7 : ℝ) < P := by
      have h1 : (0.7 : ℝ) < Real.log b * Real.log (max (b : ℝ) g) := by
        nlinarith only [hlogb_gt, hlogM_gt]
      simp only [P]; nlinarith only [h1, hK_gt1]
    have hlm2 : (l : ℝ) - m + 2 < 3.74e11 * P := by
      have h1 : (l : ℝ) - m < 3.73e11 * P := by simpa only [P, K, B, mul_assoc] using hstep1
      nlinarith only [h1, hP_gt]
    have hKgg : (1 : ℝ) < K * (Real.log g) ^ 2 := by nlinarith only [hK_gt1, hlogg_gt]
    have hprod : 1.432e11 * K * (((l : ℝ) - m + 2) * Real.log g) * Real.log g <
        (1.432e11 * 3.74e11) * (K * (Real.log g) ^ 2 * P) := by
      have hmul := mul_lt_mul_of_pos_left hlm2 (by positivity : 0 < 1.432e11 * K * (Real.log g) ^ 2)
      linarith only [hmul]
    have h1_small : (1 : ℝ) < 0.01e22 * (K * (Real.log g) ^ 2 * P) := by
      nlinarith only [hKgg, hP_gt]
    have hfinal : (n : ℝ) < 5.38e22 * (K * (Real.log g) ^ 2 * P) := by
      nlinarith only [hn_mat, hprod, h1_small, hKgg, hP_gt]
    convert hfinal using 1; simp only [P, K, B]; ring
  · push Not at hcase
    have hA₃ : Real.log (max (p₃ : ℝ) r₃) ≤ 2 * Real.log b := by
      have hmax := diff_step2_max_le_b_sq (d₂ := d₂) hb hd₁' ha_le hcase.1 hcase.2
      have h1 := Real.log_le_log (lt_of_lt_of_le (Nat.cast_pos.mpr hp₃_pos) (le_max_left _ _)) hmax
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hn_mat := hmat_bound (2 * Real.log b) hA₃ (by linarith only [hlogb_gt])
    set Q : ℝ := K ^ 2 * (Real.log g) ^ 2 * Real.log b * Real.log (max (b : ℝ) g)
    have hKbg : (0.7 : ℝ) < K * Real.log b * Real.log g := by
      have h1 : (0.7 : ℝ) < Real.log b * Real.log g := by nlinarith only [hlogb_gt, hlogg_gt]
      nlinarith only [h1, hK_gt1]
    have hfac : (1 : ℝ) < K * Real.log g * Real.log (max (b : ℝ) g) := by
      have h1 : (1 : ℝ) < Real.log g * Real.log (max (b : ℝ) g) := by
        nlinarith only [hlogg_gt, hlogM_gt]
      nlinarith only [h1, hK_gt1]
    have hKbg_lt_Q : K * Real.log b * Real.log g < Q := by
      have h := mul_lt_mul_of_pos_left hfac
        (by linarith only [hKbg] : 0 < K * Real.log b * Real.log g)
      have heq : (K * Real.log b * Real.log g) * (K * Real.log g * Real.log (max (b : ℝ) g)) = Q :=
        by simp only [Q]; ring
      linarith only [h, heq]
    have hfinal : (n : ℝ) < 5.38e22 * Q := by nlinarith only [hn_mat, hKbg, hKbg_lt_Q]
    convert hfinal using 1; simp only [Q, K, B]; ring

/-! ### Headline Upper Bounds and Finiteness -/

private lemma one_add_log_step_lt {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    1 + Real.log (1.5 * (l : ℝ) * Real.log g) <
      16.22 * Real.log ((n : ℝ) + 1.6) * Real.sqrt (Real.log b) * Real.sqrt (Real.log g) := by
  have hl_lt := diff_l_lt_one_three_mul_log_ratio_add_two hg hsol hpos
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb, _, _, _, _, _, _, _, hl, _, _⟩
  have hlogb_gt : (0.6931 : ℝ) < Real.log b := log_gt_of_ge_two hb
  have hlogg_gt : (1.0986 : ℝ) < Real.log g := log_gt_of_ge_three hg
  have hlogb_pos : 0 < Real.log b := by linarith
  have hlogg_pos : 0 < Real.log g := by linarith
  set x : ℝ := (n : ℝ) + 1.6
  have hx_ge : (1.6 : ℝ) ≤ x := by simp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have harg_lt : 1.5 * (l : ℝ) * Real.log g < 4.5 * x * Real.log b * Real.log g := by
    have h1 : 1.5 * (l : ℝ) * Real.log g <
        1.5 * (1.3 * x * (Real.log b / Real.log g) + 2) * Real.log g := by
      nlinarith only [hl_lt, hlogg_pos]
    have h2 : 1.5 * (1.3 * x * (Real.log b / Real.log g) + 2) * Real.log g =
        1.95 * x * Real.log b + 3 * Real.log g := by
      field_simp [hlogg_pos.ne']; ring
    have h3 : 1.95 * x * Real.log b < 1.78 * x * Real.log b * Real.log g := by
      have : (1.95 : ℝ) < 1.78 * Real.log g := by linarith only [hlogg_gt]
      nlinarith only [this, mul_pos (by linarith only [hx_ge] : 0 < x) hlogb_pos]
    have h4 : 3 * Real.log g < 2.72 * x * Real.log b * Real.log g := by
      have : (3 : ℝ) < 2.72 * x * Real.log b := by nlinarith only [hx_ge, hlogb_gt]
      nlinarith only [this, hlogg_pos]
    linarith only [h1, h2, h3, h4]
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hlog_lt := Real.log_lt_log (by positivity) harg_lt
  have hlog_rhs : Real.log (4.5 * x * Real.log b * Real.log g) =
      Real.log 4.5 + Real.log x + Real.log (Real.log b) + Real.log (Real.log g) := by
    rw [Real.log_mul (by positivity) hlogg_pos.ne',
      Real.log_mul (by positivity) hlogb_pos.ne',
      Real.log_mul (by norm_num) (by linarith only [hx_ge])]
  rw [hlog_rhs] at hlog_lt
  set u : ℝ := Real.log x
  set v : ℝ := Real.sqrt (Real.log b)
  set w : ℝ := Real.sqrt (Real.log g)
  have hu_gt : (0.45 : ℝ) < u :=
    log_one_point_six_gt.trans_le (Real.log_le_log (by norm_num) hx_ge)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hlogb_pos
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hlogg_pos
  have hv_gt : (0.832 : ℝ) < v := by
    have hsq : (0.832 : ℝ) ^ 2 < v ^ 2 := by
      rw [Real.sq_sqrt hlogb_pos.le]; linarith only [hlogb_gt]
    nlinarith only [hsq, hv_pos]
  have hw_gt : (1.048 : ℝ) < w := by
    have hsq : (1.048 : ℝ) ^ 2 < w ^ 2 := by
      rw [Real.sq_sqrt hlogg_pos.le]; linarith only [hlogg_gt]
    nlinarith only [hsq, hw_pos]
  have hlog_logb : Real.log (Real.log b) < v := by
    rw [← Real.sq_sqrt hlogb_pos.le, Real.log_pow]; have := log_lt_half hv_pos; push_cast; linarith
  have hlog_logg : Real.log (Real.log g) < w := by
    rw [← Real.sq_sqrt hlogg_pos.le, Real.log_pow]; have := log_lt_half hw_pos; push_cast; linarith
  have hconst_lt : 1 + Real.log 4.5 < 6.9 * (u * v * w) := by
    have h1 := log_four_point_five_lt
    have h2 : (0.45 * 0.832 : ℝ) < u * v := by nlinarith only [hu_gt, hv_gt]
    have h3 : (0.45 * 0.832 * 1.048 : ℝ) < u * v * w := by nlinarith only [h2, hw_gt]
    linarith only [h1, h3]
  have hu_lt : u < 1.15 * (u * v * w) := by
    have h1 : (1 : ℝ) < 1.15 * (v * w) := by nlinarith only [hv_gt, hw_gt]
    nlinarith only [h1, hu_gt]
  have hv_lt : v < 2.13 * (u * v * w) := by
    have h1 : (1 : ℝ) < 2.13 * (u * w) := by nlinarith only [hu_gt, hw_gt]
    nlinarith only [h1, hv_gt]
  have hw_lt : w < 2.68 * (u * v * w) := by
    have h1 : (1 : ℝ) < 2.68 * (u * v) := by nlinarith only [hu_gt, hv_gt]
    nlinarith only [h1, hw_gt]
  have hpos_uvw : 0 < u * v * w := by positivity
  have heq_uvw : 16.22 * u * v * w = 16.22 * (u * v * w) := by ring
  linarith only [hlog_lt, hlog_logb, hlog_logg, hconst_lt, hu_lt, hv_lt, hw_lt, hpos_uvw, heq_uvw]

private lemma log_H_lt_sixty_two_sqrt {b g : ℕ} (hb : 2 ≤ b) (hg : 3 ≤ g) :
    Real.log (1.42e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log (max (b : ℝ) g)) <
      62 * Real.sqrt (Real.log (max (b : ℝ) g)) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hlogb_pos : 0 < Real.log b := lt_trans (by norm_num) (log_gt_of_ge_two hb)
  have hlogg_pos : 0 < Real.log g := lt_trans (by norm_num) (log_gt_of_ge_three hg)
  set M : ℝ := max (b : ℝ) g
  have hlogM_gt : (1.0986 : ℝ) < Real.log M := log_max_gt_of_ge_three hg
  have hlogM_pos : 0 < Real.log M := by linarith
  have hlogb_le : Real.log b ≤ Real.log M := Real.log_le_log hb_pos (le_max_left _ _)
  have hlogg_le : Real.log g ≤ Real.log M := Real.log_le_log hg_pos (le_max_right _ _)
  have hH_le : 1.42e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M ≤
      1.42e25 * (Real.log M) ^ 6 := by
    have h1 : (Real.log g) ^ 3 ≤ (Real.log M) ^ 3 := pow_le_pow_left₀ hlogg_pos.le hlogg_le 3
    have h2 : (Real.log b) ^ 2 ≤ (Real.log M) ^ 2 := pow_le_pow_left₀ hlogb_pos.le hlogb_le 2
    have h3 : (Real.log g) ^ 3 * (Real.log b) ^ 2 ≤ (Real.log M) ^ 3 * (Real.log M) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hlogM_pos.le
    have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1.42e25)
    calc 1.42e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M
        = 1.42e25 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M) := by ring
      _ ≤ 1.42e25 * ((Real.log M) ^ 3 * (Real.log M) ^ 2 * Real.log M) := h5
      _ = 1.42e25 * (Real.log M) ^ 6 := by ring
  have hlog_le := Real.log_le_log (by positivity) hH_le
  rw [Real.log_mul (by norm_num) (pow_pos hlogM_pos 6).ne', Real.log_pow] at hlog_le
  set t : ℝ := Real.sqrt (Real.log M)
  have ht_gt1 : 1 < t := by
    have hsq : (1 : ℝ) ^ 2 < t ^ 2 := by rw [Real.sq_sqrt hlogM_pos.le]; linarith only [hlogM_gt]
    nlinarith only [hsq, Real.sqrt_nonneg (Real.log M)]
  have hlogM_eq : Real.log (Real.log M) = 2 * Real.log t := by
    rw [← Real.sq_sqrt hlogM_pos.le, Real.log_pow]; push_cast; ring
  have hlogt_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith only [ht_gt1])
  have h60 := log_step_const_lt_sixty
  linarith only [hlog_le, hlogM_eq, hlogt_le, ht_gt1, h60]

private lemma diff_bounds_of_ge_three {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hg : 3 ≤ g) (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    (l : ℝ) < 2.85e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 *
        (Real.log (max (b : ℝ) g)) ^ 2 ∧
    (n : ℝ) < 2.19e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 *
        (Real.log (max (b : ℝ) g)) ^ 2 := by
  have hstep2 := diff_n_lt_step2 hg hsol hpos
  have hlog_step := one_add_log_step_lt hg hsol hpos
  have hl_lt := diff_l_lt_one_three_mul_log_ratio_add_two hg hsol hpos
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb, _, _, _, _, _, _, _, hl, _, _⟩
  have hlogb_gt : (0.6931 : ℝ) < Real.log b := log_gt_of_ge_two hb
  have hlogg_gt : (1.0986 : ℝ) < Real.log g := log_gt_of_ge_three hg
  have hlogb_pos : 0 < Real.log b := by linarith
  have hlogg_pos : 0 < Real.log g := by linarith
  set M : ℝ := max (b : ℝ) g
  have hlogM_gt : (1.0986 : ℝ) < Real.log M := log_max_gt_of_ge_three hg
  have hlogM_pos : 0 < Real.log M := by linarith
  set L : ℝ := (n : ℝ) + 1.6
  have hL_ge : (1.6 : ℝ) ≤ L := by simp only [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlogL_gt : (0.45 : ℝ) < Real.log L :=
    log_one_point_six_gt.trans_le (Real.log_le_log (by norm_num) hL_ge)
  have hlogL_pos : 0 < Real.log L := by linarith
  have hK_nn : 0 ≤ 1 + Real.log (1.5 * (l : ℝ) * Real.log g) := by
    have hl_ge1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
    have : 1 < 1.5 * (l : ℝ) * Real.log g := by nlinarith only [hl_ge1, hlogg_gt]
    linarith [Real.log_pos this]
  have hK_sq : (1 + Real.log (1.5 * (l : ℝ) * Real.log g)) ^ 2 <
      16.22 ^ 2 * (Real.log L) ^ 2 * Real.log b * Real.log g := by
    have hsq := pow_lt_pow_left₀ hlog_step hK_nn (by decide : 2 ≠ 0)
    have hrhs : (16.22 * Real.log L * Real.sqrt (Real.log b) * Real.sqrt (Real.log g)) ^ 2 =
        16.22 ^ 2 * (Real.log L) ^ 2 * Real.log b * Real.log g := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlogb_pos.le, Real.sq_sqrt hlogg_pos.le]
    linarith only [hsq, hrhs]
  set H : ℝ := 1.42e25 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M
  have hL_def : L = (n : ℝ) + 1.6 := rfl
  have hG_gt : (0.48 : ℝ) < (Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M := by
    have h1 : (1 : ℝ) < (Real.log g) ^ 3 := one_lt_pow₀ (by linarith only [hlogg_gt]) (by decide)
    have h2 : (0.48 : ℝ) < (Real.log b) ^ 2 := by nlinarith only [hlogb_gt]
    have h3 : (0.48 : ℝ) < (Real.log g) ^ 3 * (Real.log b) ^ 2 := by nlinarith only [h1, h2]
    nlinarith only [h3, hlogM_gt]
  have hL_lt_Hlog2 : L < H * (Real.log L) ^ 2 := by
    have hprod_pos : 0 < (Real.log g) ^ 2 * Real.log b * Real.log M := by positivity
    have hn_lt1 : (n : ℝ) <
        (5.38e22 * 16.22 ^ 2) * (Real.log L) ^ 2 *
          ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M) := by
      have hmul := mul_lt_mul_of_pos_right hK_sq hprod_pos
      have hmul2 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 5.38e22)
      linarith only [hstep2, hmul2]
    have hL2_gt : (0.2 : ℝ) < (Real.log L) ^ 2 := by nlinarith only [hlogL_gt]
    have hLG_gt : (0.09 : ℝ) <
        (Real.log L) ^ 2 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M) := by
      nlinarith only [hL2_gt, hG_gt]
    have hgap : (1.6 : ℝ) <
        (1.42e25 - 5.38e22 * 16.22 ^ 2) *
          ((Real.log L) ^ 2 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M)) := by
      nlinarith only [hLG_gt]
    have hH_eq : H * (Real.log L) ^ 2 =
        1.42e25 * ((Real.log L) ^ 2 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M)) := by
      simp only [H]; ring
    linarith only [hL_def, hn_lt1, hgap, hH_eq]
  have hH_gt : (4 * (2 : ℝ) ^ 2) ^ 2 < H := by
    have hH_eq : H = 1.42e25 * ((Real.log g) ^ 3 * (Real.log b) ^ 2 * Real.log M) := by
      simp only [H]; ring
    nlinarith only [hH_eq, hG_gt]
  have hdiv_lt : L / (Real.log L) ^ 2 < H := (div_lt_iff₀ (pow_pos hlogL_pos 2)).mpr hL_lt_Hlog2
  have hGL := lt_two_pow_mul_log_pow_of_div_log_pow_lt (l := 2) (by decide) hH_gt hdiv_lt
  have hlogH_lt : Real.log H < 62 * Real.sqrt (Real.log M) := log_H_lt_sixty_two_sqrt hb hg
  have hlogH_sq : (Real.log H) ^ 2 < 62 ^ 2 * Real.log M := by
    have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg (by linarith only [hH_gt])
    have hsq := pow_lt_pow_left₀ hlogH_lt hlogH_nn (by decide : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hlogM_pos.le] at hsq
  have hL_bound : L < 2.183392e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hlogH_sq (by positivity : 0 < 2 ^ 2 * H)
    have hlt := hGL.trans hmul
    have hrhs : 2 ^ 2 * H * (62 ^ 2 * Real.log M) =
        2.183392e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
      simp only [H]; ring
    linarith only [hlt, hrhs]
  have hn_final : (n : ℝ) <
      2.19e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by
    have hpos_rhs : 0 < (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 := by positivity
    linarith only [hL_def, hL_bound, hpos_rhs]
  have hl_final : (l : ℝ) <
      2.85e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hL_bound (div_pos hlogb_pos hlogg_pos)
    have hmul2 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 1.3)
    have hcancel : 1.3 * (2.183392e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log M) ^ 2 *
        (Real.log b / Real.log g)) =
        (1.3 * 2.183392e29) * ((Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2) := by
      field_simp [hlogg_pos.ne']
    have hbase_gt : (0.33 : ℝ) < (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2 := by
      have h1 : (1 : ℝ) < (Real.log g) ^ 2 := by nlinarith only [hlogg_gt]
      have hb2 : (0.48 : ℝ) < (Real.log b) ^ 2 := by nlinarith only [hlogb_gt]
      have h2 : (0.33 : ℝ) < (Real.log b) ^ 3 := by nlinarith only [hb2, hlogb_gt]
      have h3 : (1 : ℝ) < (Real.log M) ^ 2 := by nlinarith only [hlogM_gt]
      have h4 : (0.33 : ℝ) < (Real.log g) ^ 2 * (Real.log b) ^ 3 := by nlinarith only [h1, h2]
      nlinarith only [h4, h3]
    have h2_small : (2 : ℝ) <
        (2.85e29 - 1.3 * 2.183392e29) * ((Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log M) ^ 2) :=
      by nlinarith only [hbase_gt]
    have hmul_eq : 1.3 * L * (Real.log b / Real.log g) = 1.3 * (L * (Real.log b / Real.log g)) :=
      by ring
    linarith only [hl_lt, hmul2, hcancel, h2_small, hmul_eq]
  exact ⟨hl_final, hn_final⟩

private lemma diff_bounds_of_eq_two {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b 2 s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    (l : ℝ) < 2.85e29 * (Real.log (2 : ℕ)) ^ 2 * (Real.log b) ^ 3 *
        (Real.log (max (b : ℝ) (2 : ℕ))) ^ 2 ∧
    (n : ℝ) < 2.19e29 * (Real.log (2 : ℕ)) ^ 3 * (Real.log b) ^ 2 *
        (Real.log (max (b : ℝ) (2 : ℕ))) ^ 2 := by
  obtain ⟨_, _, rfl, hb_eq⟩ := eq_zero_and_base_eq_of_isDiffRepdigitSolution_two hsol
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨hb, _, hs₁, hs₂, _, _, _, _, hl, _, _⟩
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := log_two_gt
  have hlogb_gt : (0.6931 : ℝ) < Real.log b := log_gt_of_ge_two hb
  have hmax_eq : max (b : ℝ) (2 : ℕ) = (b : ℝ) := max_eq_left (by exact_mod_cast hb)
  have htw0 : (b : ℤ) + s₁ + s₂ = (2 : ℤ) ^ l - (2 : ℤ) ^ m := by linarith
  have htw_pos : (0 : ℤ) < (b : ℤ) + s₁ + s₂ := by
    rw [thabitWilliamsVal_def, pow_zero, mul_one] at hpos; linarith
  have hml : m < l := by
    have hpow : (2 : ℕ) ^ m < (2 : ℕ) ^ l := by
      have : (2 : ℤ) ^ m < (2 : ℤ) ^ l := by linarith
      exact_mod_cast this
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  have h2pow_le : (2 : ℤ) ^ (l - 1) ≤ 2 * (b : ℤ) := by
    have hsplit : (2 : ℤ) ^ l = 2 * (2 : ℤ) ^ (l - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
    have hmpow : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (l - 1) := pow_le_pow_right₀ (by omega) (by omega)
    have hs1_le : s₁ ≤ 1 := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
    have hs2_le : s₂ ≤ 1 := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
    omega
  have h2pow_leR : (2 : ℝ) ^ (l - 1) ≤ 2 * (b : ℝ) := by exact_mod_cast h2pow_le
  have hlog_le := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) (l - 1)) h2pow_leR
  rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)),
    Nat.cast_sub hl, Nat.cast_one] at hlog_le
  have hl_le : (l : ℝ) ≤ 2 + Real.log b / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have : (l : ℝ) - 2 ≤ Real.log b / Real.log 2 := by rw [le_div_iff₀ hlog2_pos]; linarith
    linarith
  have hl_lt_lin : (l : ℝ) < 2 + 1.5 * Real.log b := by
    have hdiv : Real.log b / Real.log 2 < 1.5 * Real.log b := by
      rw [div_eq_mul_one_div]
      have h := mul_lt_mul_of_pos_left inv_log_two_lt (by linarith : 0 < Real.log b)
      linarith
    linarith
  rw [hmax_eq, Nat.cast_ofNat]
  refine ⟨?_, ?_⟩
  · have hy2 : (0.48 : ℝ) < (Real.log b) ^ 2 := by nlinarith only [hlogb_gt]
    have hy4 : (0.23 : ℝ) < (Real.log b) ^ 4 := by nlinarith only [hy2]
    have hy5 : (0.15 : ℝ) < (Real.log b) ^ 5 := by nlinarith only [hy4, hlogb_gt]
    have h2_sq : (0.48 : ℝ) < (Real.log 2) ^ 2 := by nlinarith only [hlog2_gt]
    have hprod_gt : (0.48 : ℝ) * (Real.log b) ^ 5 < (Real.log 2) ^ 2 * (Real.log b) ^ 5 :=
      mul_lt_mul_of_pos_right h2_sq (by linarith only [hy5])
    have hlin_lt : 2 + 1.5 * Real.log b < 1e28 * (Real.log b) ^ 5 := by
      nlinarith only [hy4, hy5, hlogb_gt]
    have hrhs_eq : 2.85e29 * (Real.log 2) ^ 2 * (Real.log b) ^ 3 * (Real.log b) ^ 2 =
        2.85e29 * ((Real.log 2) ^ 2 * (Real.log b) ^ 5) := by ring
    rw [hrhs_eq]
    nlinarith only [hl_lt_lin, hlin_lt, hprod_gt]
  · rw [Nat.cast_zero]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hlogb_pos : 0 < Real.log b := by linarith
    positivity

/-- Explicit upper bounds for all bases $b, g \ge 2$ on every solution to the
difference-of-two-repdigits equation with strictly positive Thabit/Williams value:
$m \le l < 2.85 \cdot 10^{29} \log^2 g \log^3 b \log^2(\max(b, g))$ and
$n < 2.19 \cdot 10^{29} \log^3 g \log^2 b \log^2(\max(b, g))$. -/
theorem diff_bounds {b g : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b g s₁ s₂ d₁ d₂ l m n)
    (hpos : 0 < thabitWilliamsVal b n s₁ s₂) :
    m ≤ l ∧
    (l : ℝ) < 2.85e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 *
        (Real.log (max (b : ℝ) g)) ^ 2 ∧
    (n : ℝ) < 2.19e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 *
        (Real.log (max (b : ℝ) g)) ^ 2 := by
  have hml : m ≤ l := diff_m_le_l hsol
  have hg2 : 2 ≤ g := (isDiffRepdigitSolution_iff.mp hsol).2.1
  rcases eq_or_lt_of_le hg2 with rfl | hg3
  · obtain ⟨hl_lt, hn_lt⟩ := diff_bounds_of_eq_two hsol hpos
    exact ⟨hml, hl_lt, hn_lt⟩
  · obtain ⟨hl_lt, hn_lt⟩ := diff_bounds_of_ge_three (by omega) hsol hpos
    exact ⟨hml, hl_lt, hn_lt⟩

/-- For every fixed choice of bases $b, g$ and signs $s_1, s_2$, the set of solutions
$(d_1, d_2, l, m, n)$ to the difference-of-two-repdigits equation with strictly positive
Thabit/Williams value is finite. -/
theorem finite_diffRepdigitSolution_pos (b g : ℕ) (s₁ s₂ : ℤ) :
    Set.Finite {p : ℕ × ℕ × ℕ × ℕ × ℕ |
      IsDiffRepdigitSolution b g s₁ s₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        0 < thabitWilliamsVal b p.2.2.2.2 s₁ s₂} := by
  set L₀ : ℕ :=
    Nat.ceil (2.85e29 * (Real.log g) ^ 2 * (Real.log b) ^ 3 * (Real.log (max (b : ℝ) g)) ^ 2)
  set N₀ : ℕ :=
    Nat.ceil (2.19e29 * (Real.log g) ^ 3 * (Real.log b) ^ 2 * (Real.log (max (b : ℝ) g)) ^ 2)
  have hfin : (Set.Iic g ×ˢ Set.Iic g ×ˢ Set.Iic L₀ ×ˢ Set.Iic L₀ ×ˢ Set.Iic N₀).Finite :=
    (Set.finite_Iic g).prod <| (Set.finite_Iic g).prod <|
      (Set.finite_Iic L₀).prod <| (Set.finite_Iic L₀).prod (Set.finite_Iic N₀)
  refine hfin.subset ?_
  rintro ⟨d₁, d₂, l, m, n⟩ ⟨hsol, hpos⟩
  dsimp only at hsol hpos
  obtain ⟨hml, hl_lt, hn_lt⟩ := diff_bounds hsol hpos
  rcases isDiffRepdigitSolution_iff.mp hsol with ⟨_, _, _, _, _, hd₁', _, hd₂', _, _, _⟩
  have hl_le : l ≤ L₀ := (Nat.cast_le (α := ℝ)).mp (hl_lt.le.trans (Nat.le_ceil _))
  have hm_le : m ≤ L₀ := hml.trans hl_le
  have hn_le : n ≤ N₀ := (Nat.cast_le (α := ℝ)).mp (hn_lt.le.trans (Nat.le_ceil _))
  exact ⟨hd₁'.trans (Nat.sub_le g 1), hd₂'.trans (Nat.sub_le g 1), hl_le, hm_le, hn_le⟩

/-- Concrete intended-domain witness for the difference-of-two-repdigits equation with strictly
positive Williams value: $(2 - 1) \cdot 2^9 - 1 = 555 - 44 = 511$. -/
theorem isDiffRepdigitSolution_two_ten_mm_witness :
    IsDiffRepdigitSolution 2 10 (-1) (-1) 5 4 3 2 9 ∧
      0 < thabitWilliamsVal 2 9 (-1) (-1) := by
  refine ⟨isDiffRepdigitSolution_iff.mpr ⟨by omega, by omega, isSign_iff.mpr (Or.inl rfl),
    isSign_iff.mpr (Or.inl rfl), by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩,
    ?_⟩
  · rw [thabitWilliamsVal_def, repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10),
      repdigitVal_eq_mul_pow_sub_one_div (by omega : 2 ≤ 10)]
    norm_num
  · rw [thabitWilliamsVal_def]; norm_num

end Papers.arxiv_2507_12906

end
