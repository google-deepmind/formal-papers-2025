module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang, "A
   note on the binomial distribution motivated by Chvátal's theorem and Tomasewski's theorem",
   arXiv:2503.15899, https://arxiv.org/abs/2503.15899v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15899.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Concentration Lower Bound for Small Mean (`n ≥ 40`, `k < 10`)

Formalization of Subsection 2.3 of *A note on the binomial distribution motivated by Chvátal's
theorem and Tomasewski's theorem* (`arXiv:2503.15899`), establishing `f_n(1) ≤ f_n(k)` whenever
`n ≥ 40` and `k < 10`.

## Main declarations

* `Papers.arxiv_2503_15899.sqrt_binomialVariance_gt_one_lt_two` and
  `Papers.arxiv_2503_15899.variance_window_two_three_four`: standard-deviation window
  `1 < √Var(X_{n,k}) < 2` and support `{k - 1, k, k + 1}` for `k ∈ {2, 3, 4}` when `40 ≤ n`.
* `Papers.arxiv_2503_15899.sqrt_binomialVariance_gt_two_lt_three` and
  `Papers.arxiv_2503_15899.variance_window_five_to_nine`: standard-deviation window
  `2 < √Var(X_{n,k}) < 3` and support `{k - 2, ..., k + 2}` for `k ∈ {5, 6, 7, 8, 9}` when `40 ≤ n`.
* `Papers.arxiv_2503_15899.stdDevProb_two_eq`, `Papers.arxiv_2503_15899.stdDevProb_one_le_two`:
  exact 3-term formula and inequality for `k = 2`.
* `Papers.arxiv_2503_15899.stdDevProb_three_eq`,
  `Papers.arxiv_2503_15899.stdDevProb_one_le_three`: exact formula and inequality for
  `k = 3`.
* `Papers.arxiv_2503_15899.stdDevProb_four_eq`,
  `Papers.arxiv_2503_15899.stdDevProb_one_le_four`: exact formula and inequality for `k = 4`.
* `Papers.arxiv_2503_15899.stdDevProb_one_le_of_five_to_eight`: monotonicity lower bound for
  `k ∈ {5, 6, 7, 8}`.
* `Papers.arxiv_2503_15899.stdDevProb_one_le_nine`: asymptotic (`100 ≤ n`) and exact integer
  (`40 ≤ n ≤ 99`) lower bound for `k = 9`.
* `Papers.arxiv_2503_15899.stdDevProb_one_le_of_forty_le_of_lt_ten`: combined inequality
  `f_n(1) ≤ f_n(k)` for all `40 ≤ n` and `k < 10`.

## Source correspondence

Corresponds to `main.tex`, Subsection 2.3 (lines 195–343),
equations `(2.9)`–`(2.16)`.

## Formalization Notes

* Line 318 and line 335 write the truncated sum `∑_{i=7}^9` instead of
  `∑_{i=7}^{11}` when comparing with `≈ 1.25277 > 1`. At `n = 100`, the `i = 7, 8, 9` sum equals
  `≈ 0.79976 < 1` (`case5_truncated_sum_lt_one_at_100`), while the full 5-term sum `∑_{i=7}^{11}`
  satisfies `≥ 1` (`stdDevProb_one_le_nine_of_hundred_le`).
-/

public section

namespace Papers.arxiv_2503_15899

open Finset Real

/-! ### Variance windows for `40 ≤ n` -/

/-- For `40 ≤ n` and `k ∈ {2, 3, 4}`, the standard deviation `√(k(n - k)/n)` lies strictly
between `1` and `2`. -/
theorem sqrt_binomialVariance_gt_one_lt_two {n k : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
    1 < Real.sqrt (binomialVariance n k) ∧ Real.sqrt (binomialVariance n k) < 2 := by
  rw [binomialVariance_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · have h1 : (1 : ℝ) < ((2 : ℕ) : ℝ) * ((n : ℝ) - ((2 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((2 : ℕ) : ℝ) * ((n : ℝ) - ((2 : ℕ) : ℝ)) / (n : ℝ) < 4 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (1 : ℝ) < ((3 : ℕ) : ℝ) * ((n : ℝ) - ((3 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((3 : ℕ) : ℝ) * ((n : ℝ) - ((3 : ℕ) : ℝ)) / (n : ℝ) < 4 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (1 : ℝ) < ((4 : ℕ) : ℝ) * ((n : ℝ) - ((4 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((4 : ℕ) : ℝ) * ((n : ℝ) - ((4 : ℕ) : ℝ)) / (n : ℝ) < 4 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩

/-- For `40 ≤ n` and `k ∈ {2, 3, 4}`, the integer condition `|j - k| ≤ √(k(n - k)/n)` holds if and
only if `j ∈ {k - 1, k, k + 1}`. -/
theorem variance_window_two_three_four {n k j : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
    n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) ↔
      j = k - 1 ∨ j = k ∨ j = k + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hk_bounds : 2 ≤ k ∧ k ≤ 4 := by omega
  have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
  have hkn_lt : k * (n - k) < n * 4 := by nlinarith
  constructor
  · intro h
    have hd1 : (j - k) ^ 2 < 4 := Nat.lt_of_mul_lt_mul_left (show n * (j - k) ^ 2 < n * 4 by omega)
    have hd2 : (k - j) ^ 2 < 4 := Nat.lt_of_mul_lt_mul_left (show n * (k - j) ^ 2 < n * 4 by omega)
    have hb1 : j - k ≤ 1 := by nlinarith
    have hb2 : k - j ≤ 1 := by nlinarith
    omega
  · rintro (rfl | rfl | rfl)
    · have h1 : (k - 1) - k = 0 := by omega
      have h2 : k - (k - 1) = 1 := by omega
      rw [h1, h2]; nlinarith
    · simp
    · have h1 : (k + 1) - k = 1 := by omega
      have h2 : k - (k + 1) = 0 := by omega
      rw [h1, h2]; nlinarith

/-- For `40 ≤ n` and `k ∈ {5, 6, 7, 8, 9}`, the standard deviation `√(k(n - k)/n)` lies strictly
between `2` and `3`. -/
theorem sqrt_binomialVariance_gt_two_lt_three {n k : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({5, 6, 7, 8, 9} : Finset ℕ)) :
    2 < Real.sqrt (binomialVariance n k) ∧ Real.sqrt (binomialVariance n k) < 3 := by
  rw [binomialVariance_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · have h1 : (4 : ℝ) < ((5 : ℕ) : ℝ) * ((n : ℝ) - ((5 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((5 : ℕ) : ℝ) * ((n : ℝ) - ((5 : ℕ) : ℝ)) / (n : ℝ) < 9 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [h2_eq]; exact Real.sqrt_lt_sqrt (by norm_num) h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (4 : ℝ) < ((6 : ℕ) : ℝ) * ((n : ℝ) - ((6 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((6 : ℕ) : ℝ) * ((n : ℝ) - ((6 : ℕ) : ℝ)) / (n : ℝ) < 9 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [h2_eq]; exact Real.sqrt_lt_sqrt (by norm_num) h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (4 : ℝ) < ((7 : ℕ) : ℝ) * ((n : ℝ) - ((7 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((7 : ℕ) : ℝ) * ((n : ℝ) - ((7 : ℕ) : ℝ)) / (n : ℝ) < 9 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [h2_eq]; exact Real.sqrt_lt_sqrt (by norm_num) h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (4 : ℝ) < ((8 : ℕ) : ℝ) * ((n : ℝ) - ((8 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((8 : ℕ) : ℝ) * ((n : ℝ) - ((8 : ℕ) : ℝ)) / (n : ℝ) < 9 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [h2_eq]; exact Real.sqrt_lt_sqrt (by norm_num) h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩
  · have h1 : (4 : ℝ) < ((9 : ℕ) : ℝ) * ((n : ℝ) - ((9 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; push_cast; linarith
    have h2 : ((9 : ℕ) : ℝ) * ((n : ℝ) - ((9 : ℕ) : ℝ)) / (n : ℝ) < 9 := by
      rw [div_lt_iff₀ hn_pos]; push_cast; linarith
    exact ⟨by rw [h2_eq]; exact Real.sqrt_lt_sqrt (by norm_num) h1,
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact h2)⟩

/-- For `40 ≤ n` and `k ∈ {5, 6, 7, 8, 9}`, the integer condition `|j - k| ≤ √(k(n - k)/n)` holds if
and only if `k - 2 ≤ j ∧ j ≤ k + 2`. -/
theorem variance_window_five_to_nine {n k j : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({5, 6, 7, 8, 9} : Finset ℕ)) :
    n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) ↔
      k - 2 ≤ j ∧ j ≤ k + 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hk_bounds : 5 ≤ k ∧ k ≤ 9 := by omega
  have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
  have hkn_lt : k * (n - k) < n * 9 := by nlinarith
  constructor
  · intro h
    have hd1 : (j - k) ^ 2 < 9 := Nat.lt_of_mul_lt_mul_left (show n * (j - k) ^ 2 < n * 9 by omega)
    have hd2 : (k - j) ^ 2 < 9 := Nat.lt_of_mul_lt_mul_left (show n * (k - j) ^ 2 < n * 9 by omega)
    have hb1 : j - k ≤ 2 := by nlinarith
    have hb2 : k - j ≤ 2 := by nlinarith
    omega
  · rintro ⟨hlo, hhi⟩
    have hsum4 : (j - k) ^ 2 + (k - j) ^ 2 ≤ 4 := by
      rcases le_or_gt k j with hkj | hjk
      · have h0 : k - j = 0 := by omega
        have hb : j - k ≤ 2 := by omega
        nlinarith
      · have h0 : j - k = 0 := by omega
        have hb : k - j ≤ 2 := by omega
        nlinarith
    have h4 : n * 4 ≤ k * (n - k) := by nlinarith
    have hmul : n * ((j - k) ^ 2 + (k - j) ^ 2) ≤ n * 4 := Nat.mul_le_mul_left n hsum4
    linarith [Nat.mul_add n ((j - k) ^ 2) ((k - j) ^ 2)]

private lemma stdDevProb_eq_sum_three {n k : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
    stdDevProb n k (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega) =
      ∑ j ∈ ({k - 1, k, k + 1} : Finset ℕ),
        (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j) := by
  have hk_le : k ≤ n := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  rw [stdDevProb_eq_sum (by omega) hk_le]
  refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)).symm.trans
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk hj
    exact Finset.mem_Iic.mpr (by omega)
  · rw [ite_eq_right_iff]
    intro hcond
    have hmem := (variance_window_two_three_four hn hk).mp hcond
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact False.elim (hj hmem)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ((variance_window_two_three_four hn hk).mpr hj))]

private lemma stdDevProb_eq_sum_five {n k : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({5, 6, 7, 8, 9} : Finset ℕ)) :
    stdDevProb n k (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega) =
      ∑ i ∈ Finset.Icc (k - 2) (k + 2),
        (n.choose i : ℝ) * ((k : ℝ) / (n : ℝ)) ^ i * (1 - (k : ℝ) / (n : ℝ)) ^ (n - i) := by
  have hk_le : k ≤ n := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  rw [stdDevProb_eq_sum (by omega) hk_le]
  refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)).symm.trans
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_Iic.mpr (by omega)
  · rw [ite_eq_right_iff]
    intro hcond
    have hmem := (variance_window_five_to_nine hn hk).mp hcond
    rw [Finset.mem_Icc] at hi
    exact False.elim (hi hmem)
  · rw [Finset.mem_Icc] at hi
    rw [ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ((variance_window_five_to_nine hn hk).mpr hi))]

/-! ### Analytic logarithmic bounds and monotonicity -/

private lemma one_add_div_pow_le_exp {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    (1 + c / (m : ℝ)) ^ m ≤ Real.exp c := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx_pos : 0 < 1 + c / (m : ℝ) := by positivity
  have hlog : Real.log (1 + c / (m : ℝ)) ≤ c / (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hmul : (m : ℝ) * Real.log (1 + c / (m : ℝ)) ≤ c := by
    calc (m : ℝ) * Real.log (1 + c / (m : ℝ))
        ≤ (m : ℝ) * (c / (m : ℝ)) := mul_le_mul_of_nonneg_left hlog hm_pos.le
      _ = c := mul_div_cancel₀ c hm_pos.ne'
  calc (1 + c / (m : ℝ)) ^ m
      = Real.exp (Real.log ((1 + c / (m : ℝ)) ^ m)) :=
        (Real.exp_log (pow_pos hx_pos m)).symm
    _ = Real.exp ((m : ℝ) * Real.log (1 + c / (m : ℝ))) := by rw [Real.log_pow]
    _ ≤ Real.exp c := Real.exp_le_exp.mpr hmul

private lemma log_le_sq_sub_one_div_two_mul {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ (z ^ 2 - 1) / (2 * z) := by
  let h : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) / (2 * t) - Real.log t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / (2 * x))
        ((2 * t * (2 * t) - (t ^ 2 - 1) * 2) / (2 * t) ^ 2) t := by
      refine HasDerivAt.div ?_ ?_ (mul_ne_zero two_ne_zero ht_ne)
      · simpa using (hasDerivAt_pow 2 t).sub_const 1
      · simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert h1.sub (Real.hasDerivAt_log ht_ne) using 1
    field_simp [ht_ne]; ring
  have hcont : ContinuousOn h (Set.Ici 1) := fun t ht ↦
    (hderiv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont ?_ ?_
    · intro t ht; rw [interior_Ici] at ht
      exact (hderiv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      rw [(hderiv t (lt_trans zero_lt_one ht)).deriv]; positivity
  have h1z := hmono (Set.mem_Ici.mpr le_rfl) hz hz
  dsimp [h] at h1z
  norm_num at h1z
  linarith

private lemma one_sub_div_pow_mono_step {c m : ℕ} (hc : 2 ≤ c) (hm : c + 1 ≤ m) :
    (1 - (c : ℝ) / (m : ℝ)) ^ (m - 1) ≤ (1 - (c : ℝ) / ((m : ℝ) + 1)) ^ m := by
  have hc_ge : (2 : ℝ) ≤ c := Nat.cast_le.mpr hc
  have hm_ge : (c : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have hmc_pos : (0 : ℝ) < (m : ℝ) - (c : ℝ) := by linarith
  have hm1c_pos : (0 : ℝ) < (m : ℝ) + 1 - (c : ℝ) := by linarith
  have hb1 : 0 < 1 - (c : ℝ) / (m : ℝ) := by rw [sub_pos, div_lt_one hm_pos]; linarith
  have hb2 : 0 < 1 - (c : ℝ) / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  let u : ℝ := (c : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) - (c : ℝ)))
  let v : ℝ := (c : ℝ) / ((m : ℝ) + 1 - (c : ℝ))
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have h1u : 1 + u = (((m : ℝ) + 1 - (c : ℝ)) * (m : ℝ)) /
      (((m : ℝ) + 1) * ((m : ℝ) - (c : ℝ))) := by
    dsimp [u]; field_simp [hmc_pos.ne', hm1_ne]; ring
  have h1v : 1 + v = ((m : ℝ) + 1) / ((m : ℝ) + 1 - (c : ℝ)) := by
    dsimp [v]; field_simp [hm1c_pos.ne']; ring
  have hlogu : 2 * u / (u + 2) ≤ Real.log (1 + u) :=
    Real.le_log_one_add_of_nonneg hu_pos.le
  have hlogv : Real.log (1 + v) ≤ v * (v + 2) / (2 * (v + 1)) := by
    convert log_le_sq_sub_one_div_two_mul (z := 1 + v) (by linarith) using 1
    field_simp [show v + 1 ≠ 0 by linarith]; ring
  have hrat : 0 ≤ ((m : ℝ) - 1) * (2 * u / (u + 2)) - v * (v + 2) / (2 * (v + 1)) := by
    have h1 : 2 * u / (u + 2) =
        2 * (c : ℝ) / ((c : ℝ) + 2 * ((m : ℝ) + 1) * ((m : ℝ) - (c : ℝ))) := by
      dsimp [u]; field_simp [hmc_pos.ne', hm1_ne]
    have h2 : v * (v + 2) / (2 * (v + 1)) =
        (c : ℝ) * (2 * (m : ℝ) + 2 - (c : ℝ)) / (2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ))) := by
      dsimp [v]; field_simp [hm1c_pos.ne', hm1_ne]; ring
    rw [h1, h2, ← mul_div_assoc]
    have hd1 : 0 < (c : ℝ) + 2 * ((m : ℝ) + 1) * ((m : ℝ) - (c : ℝ)) := by positivity
    have hd2 : 0 < 2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ)) := by positivity
    rw [sub_nonneg, div_le_div_iff₀ hd2 hd1]
    have hnum : 0 ≤ (c : ℝ) * (2 * ((c : ℝ) - 2) * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ)) +
        (c : ℝ) ^ 2) := by
      have : 0 ≤ ((c : ℝ) - 2) * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ)) := by positivity
      nlinarith
    linarith [show (c : ℝ) * (2 * (m : ℝ) + 2 - (c : ℝ)) *
          ((c : ℝ) + 2 * ((m : ℝ) + 1) * ((m : ℝ) - (c : ℝ))) +
        (c : ℝ) * (2 * ((c : ℝ) - 2) * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ)) +
          (c : ℝ) ^ 2) =
        ((m : ℝ) - 1) * (2 * (c : ℝ)) * (2 * ((m : ℝ) + 1) * ((m : ℝ) + 1 - (c : ℝ))) by ring]
  have hinv : 1 - (c : ℝ) / ((m : ℝ) + 1) = (1 + v)⁻¹ := by
    rw [h1v, inv_div]; field_simp [hm1_ne]
  have hprod_eq : (1 + u) * (1 - (c : ℝ) / (m : ℝ)) = 1 - (c : ℝ) / ((m : ℝ) + 1) := by
    rw [h1u]; field_simp [hm_pos.ne', hmc_pos.ne', hm1_ne]
  have hlog_rel :
      Real.log (1 + u) + Real.log (1 - (c : ℝ) / (m : ℝ)) =
        Real.log (1 - (c : ℝ) / ((m : ℝ) + 1)) := by
    rw [← Real.log_mul (by positivity) hb1.ne', hprod_eq]
  have hlog_v : Real.log (1 - (c : ℝ) / ((m : ℝ) + 1)) = -Real.log (1 + v) := by
    rw [hinv, Real.log_inv]
  have hlog_diff :
      ((m - 1 : ℕ) : ℝ) * Real.log (1 - (c : ℝ) / (m : ℝ)) ≤
        (m : ℝ) * Real.log (1 - (c : ℝ) / ((m : ℝ) + 1)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlog_m : Real.log (1 - (c : ℝ) / (m : ℝ)) = -Real.log (1 + u) - Real.log (1 + v) := by
      linarith [hlog_rel, hlog_v]
    rw [hlog_m, hlog_v]
    have hineq := mul_le_mul_of_nonneg_left hlogu (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
    linarith [hrat, hlogv, hineq,
      show ((m : ℝ) - 1) * (-Real.log (1 + u) - Real.log (1 + v)) - (m : ℝ) * (-Real.log (1 + v)) =
        Real.log (1 + v) - ((m : ℝ) - 1) * Real.log (1 + u) by ring]
  calc (1 - (c : ℝ) / (m : ℝ)) ^ (m - 1)
      = Real.exp (Real.log ((1 - (c : ℝ) / (m : ℝ)) ^ (m - 1))) :=
        (Real.exp_log (pow_pos hb1 (m - 1))).symm
    _ = Real.exp (((m - 1 : ℕ) : ℝ) * Real.log (1 - (c : ℝ) / (m : ℝ))) := by rw [Real.log_pow]
    _ ≤ Real.exp ((m : ℝ) * Real.log (1 - (c : ℝ) / ((m : ℝ) + 1))) :=
        Real.exp_le_exp.mpr hlog_diff
    _ = Real.exp (Real.log ((1 - (c : ℝ) / ((m : ℝ) + 1)) ^ m)) := by rw [Real.log_pow]
    _ = (1 - (c : ℝ) / ((m : ℝ) + 1)) ^ m := Real.exp_log (pow_pos hb2 m)

private lemma one_sub_div_pow_mono {c a b : ℕ} (hc : 2 ≤ c) (ha : c + 2 ≤ a) (hab : a ≤ b) :
    (1 - (c : ℝ) / ((a : ℝ) - 1)) ^ (a - 2) ≤ (1 - (c : ℝ) / ((b : ℝ) - 1)) ^ (b - 2) := by
  induction hab with
  | refl => exact le_rfl
  | @step k hak ih =>
    have hak_le : a ≤ k := hak
    refine ih.trans ?_
    have hstep := one_sub_div_pow_mono_step hc (m := k - 1) (by omega)
    rw [Nat.succ_eq_add_one]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) - 1 + 1 := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    have hk3 : (k - 1) - 1 = k - 2 := by omega
    have hk4 : (k + 1) - 2 = k - 1 := by omega
    rw [hk1, hk3] at hstep
    rw [hk2, hk4]
    exact hstep

/-! ### Cases 1, 2, and 3 (`k = 2, 3, 4`) -/

private lemma choose_two_cast {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_two]

private lemma choose_three_cast {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hcast : (((n - 2) * ((n - 1) * n) : ℕ) : ℝ) =
      (((3 : ℕ).factorial * n.choose 3 : ℕ) : ℝ) := congrArg Nat.cast h
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega)] at hcast
  norm_num at hcast; linarith

private lemma choose_four_cast {n : ℕ} (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hcast : (((n - 3) * ((n - 2) * ((n - 1) * n)) : ℕ) : ℝ) =
      (((4 : ℕ).factorial * n.choose 4 : ℕ) : ℝ) := congrArg Nat.cast h
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega)] at hcast
  norm_num at hcast; linarith

private lemma choose_five_cast {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 5 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) / 120 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 5
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hcast : (((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n))) : ℕ) : ℝ) =
      (((5 : ℕ).factorial * n.choose 5 : ℕ) : ℝ) := congrArg Nat.cast h
  simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega),
    Nat.cast_sub (show 4 ≤ n by omega)] at hcast
  norm_num at hcast; linarith

private lemma pow_sub_eq_mul_pow_sub {x : ℝ} {n a b : ℕ} (hb : b ≤ a) (ha : a ≤ n) :
    x ^ (n - b) = x ^ (a - b) * x ^ (n - a) := by
  rw [← pow_add]
  congr 1
  omega

private lemma binom_term_over_pow_sub_one {n j c : ℕ}
    (hn : 1 ≤ n) (hjn : j ≤ n) :
    ((c : ℝ) / (n : ℝ)) ^ j * (((n : ℝ) - (c : ℝ)) / (n : ℝ)) ^ (n - j) =
      ((c : ℝ) ^ j * ((n : ℝ) - (c : ℝ)) ^ (n - j)) /
        ((n : ℝ) * (n : ℝ) ^ (n - 1)) := by
  rw [div_pow, div_pow, div_mul_div_comm]
  congr 1
  rw [← pow_add, ← pow_succ']
  congr 1
  omega

/-- Exact 3-term formula for `f_n(2)` when `40 ≤ n`. -/
theorem stdDevProb_two_eq {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 2 (by omega) =
      (2 * ((n : ℝ) - 2) ^ (n - 1) +
        (10 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ (n - 2)) / (n : ℝ) ^ (n - 1) := by
  rw [stdDevProb_eq_sum_three hn (by simp)]
  have hset : ({2 - 1, 2, 2 + 1} : Finset ℕ) = {1, 2, 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.cast_ofNat, Nat.choose_one_right, pow_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : 1 - (2 : ℝ) / (n : ℝ) = ((n : ℝ) - 2) / (n : ℝ) := by field_simp [hn_ne]
  have ht1 := binom_term_over_pow_sub_one (n := n) (j := 1) (c := 2) (by omega) (by omega)
  have ht2 := binom_term_over_pow_sub_one (n := n) (j := 2) (c := 2) (by omega) (by omega)
  have ht3 := binom_term_over_pow_sub_one (n := n) (j := 3) (c := 2) (by omega) (by omega)
  norm_num at ht1 ht2 ht3
  rw [choose_two_cast (by omega), choose_three_cast (by omega), hp1]
  simp only [mul_assoc, ht1, ht2, ht3]
  rw [pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 2) (show 1 ≤ 3 by omega) (show 3 ≤ n by omega),
    pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 2) (show 2 ≤ 3 by omega) (show 3 ≤ n by omega)]
  field_simp [hn_ne]
  ring

private lemma ten_thirds_mul_pow_ge_one {n : ℕ} (hn : 40 ≤ n) :
    1 ≤ (10 / 3 : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 2) := by
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hstep := one_add_div_pow_le_exp (m := n - 2) (by omega) (c := 1) zero_le_one
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hm_cast] at hstep
  have hbase : 1 + 1 / ((n : ℝ) - 2) = ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
    field_simp [hn2_pos.ne']; ring
  rw [hbase, div_pow] at hstep
  have hinv : (Real.exp 1)⁻¹ ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 2) := by
    rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (pow_pos hn1_pos _)]
    rw [div_le_iff₀ (pow_pos hn2_pos _)] at hstep
    linarith
  have he_lt : Real.exp 1 < 10 / 3 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = (10 / 3 : ℝ) * (10 / 3 : ℝ)⁻¹ := by norm_num
    _ ≤ (10 / 3 : ℝ) * (Real.exp 1)⁻¹ := by gcongr
    _ ≤ (10 / 3 : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) ^ (n - 2) := by gcongr

/-- **Case 1**: `f_n(1) ≤ f_n(2)` for `40 ≤ n`. -/
theorem stdDevProb_one_le_two {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 2 (by omega) := by
  rw [stdDevProb_one (by omega), stdDevProb_two_eq hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h10 := ten_thirds_mul_pow_ge_one hn
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hn1_pos _)] at h10
  have he : n - 1 = (n - 2) + 1 := by omega
  have hpow : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 2) := by
    rw [he, pow_succ']
  have hnum : ((n : ℝ) - 1) ^ (n - 1) ≤
      2 * ((n : ℝ) - 2) ^ (n - 1) + (10 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ (n - 2) := by
    calc ((n : ℝ) - 1) ^ (n - 1)
        = ((n : ℝ) - 1) * (1 * ((n : ℝ) - 1) ^ (n - 2)) := by rw [hpow, one_mul]
      _ ≤ ((n : ℝ) - 1) * ((10 / 3 : ℝ) * ((n : ℝ) - 2) ^ (n - 2)) := by gcongr
      _ ≤ 2 * ((n : ℝ) - 2) ^ (n - 1) +
            (10 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ (n - 2) := by
          have : 0 ≤ 2 * ((n : ℝ) - 2) ^ (n - 1) := by positivity
          linarith
  rw [div_pow]
  exact div_le_div_of_nonneg_right hnum (pow_nonneg hn_pos.le _)

/-- Exact 3-term formula for `f_n(3)` when `40 ≤ n`. -/
theorem stdDevProb_three_eq {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 3 (by omega) =
      ((9 / 2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 3) ^ (n - 2) +
        (63 / 8 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) ^ (n - 3)) /
      (n : ℝ) ^ (n - 1) := by
  rw [stdDevProb_eq_sum_three hn (by simp)]
  have hset : ({3 - 1, 3, 3 + 1} : Finset ℕ) = {2, 3, 4} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.cast_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : 1 - (3 : ℝ) / (n : ℝ) = ((n : ℝ) - 3) / (n : ℝ) := by field_simp [hn_ne]
  have ht2 := binom_term_over_pow_sub_one (n := n) (j := 2) (c := 3) (by omega) (by omega)
  have ht3 := binom_term_over_pow_sub_one (n := n) (j := 3) (c := 3) (by omega) (by omega)
  have ht4 := binom_term_over_pow_sub_one (n := n) (j := 4) (c := 3) (by omega) (by omega)
  norm_num at ht2 ht3 ht4
  rw [choose_two_cast (by omega), choose_three_cast (by omega), choose_four_cast (by omega), hp1]
  simp only [mul_assoc, ht2, ht3, ht4]
  rw [pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 3) (show 2 ≤ 4 by omega) (show 4 ≤ n by omega),
    pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 3) (show 3 ≤ 4 by omega) (show 4 ≤ n by omega)]
  field_simp [hn_ne]
  ring

/-- **Case 2**: `f_n(1) ≤ f_n(3)` for `40 ≤ n`. -/
theorem stdDevProb_one_le_three {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 3 (by omega) := by
  rw [stdDevProb_one (by omega), stdDevProb_three_eq hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have h1 : (37 / 39 : ℝ) ^ 38 ≤ (1 - 2 / ((n : ℝ) - 1)) ^ (n - 2) := by
    have hmono := one_sub_div_pow_mono (c := 2) le_rfl (by omega) hn
    have h39 : (1 - ((2 : ℕ) : ℝ) / (((40 : ℕ) : ℝ) - 1)) ^ (40 - 2) =
        (37 / 39 : ℝ) ^ 38 := by norm_num
    rw [h39] at hmono; exact hmono
  have h2 : (38 / 39 : ℝ) ≤ 1 - 1 / ((n : ℝ) - 1) := by
    have hdiv : 1 / ((n : ℝ) - 1) ≤ 1 / 39 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hstep := one_add_div_pow_le_exp (m := n - 3) (by omega) (c := 2) (by norm_num)
  have hm_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hm_cast] at hstep
  have hbase : 1 + 2 / ((n : ℝ) - 3) = ((n : ℝ) - 1) / ((n : ℝ) - 3) := by
    field_simp [hn3_pos.ne']; ring
  rw [hbase, div_pow] at hstep
  have h3 : (Real.exp 2)⁻¹ ≤ (1 - 2 / ((n : ℝ) - 1)) ^ (n - 3) := by
    have heq : 1 - 2 / ((n : ℝ) - 1) = ((n : ℝ) - 3) / ((n : ℝ) - 1) := by
      field_simp [hn1_pos.ne']; ring
    rw [heq, div_pow, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 2) (pow_pos hn1_pos _)]
    rw [div_le_iff₀ (pow_pos hn3_pos _)] at hstep
    linarith
  have hexp2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
    have he : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hlt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos 1]
  have h3' : ((272 / 100 : ℝ) ^ 2)⁻¹ ≤ (1 - 2 / ((n : ℝ) - 1)) ^ (n - 3) :=
    le_trans (by gcongr) h3
  have hcomb : (1 : ℝ) ≤
      (9 / 2 : ℝ) * (1 - 2 / ((n : ℝ) - 1)) ^ (n - 2) +
        (63 / 8 : ℝ) * (1 - 1 / ((n : ℝ) - 1)) * (1 - 2 / ((n : ℝ) - 1)) ^ (n - 3) := by
    have hnum : (1 : ℝ) ≤ (9 / 2 : ℝ) * (37 / 39 : ℝ) ^ 38 +
        (63 / 8 : ℝ) * (38 / 39 : ℝ) * ((272 / 100 : ℝ) ^ 2)⁻¹ := by norm_num
    have hprod : (38 / 39 : ℝ) * ((272 / 100 : ℝ) ^ 2)⁻¹ ≤
        (1 - 1 / ((n : ℝ) - 1)) * (1 - 2 / ((n : ℝ) - 1)) ^ (n - 3) := by gcongr
    linarith
  have hb_eq : 1 - 2 / ((n : ℝ) - 1) = ((n : ℝ) - 3) / ((n : ℝ) - 1) := by
    field_simp [hn1_pos.ne']; ring
  have hb1_eq : 1 - 1 / ((n : ℝ) - 1) = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
    field_simp [hn1_pos.ne']; ring
  rw [hb_eq, hb1_eq, div_pow, div_pow] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg hn1_pos.le (n - 1))
  have he1 : n - 1 = (n - 2) + 1 := by omega
  have he2 : n - 1 = (n - 3) + 2 := by omega
  have hp1 : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 2) := by
    rw [he1, pow_succ']
  have hp2 : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 1) ^ (n - 3) := by
    rw [he2, pow_add]; ring
  have hclear :
      ((n : ℝ) - 1) ^ (n - 1) ≤
        (9 / 2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 3) ^ (n - 2) +
          (63 / 8 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) ^ (n - 3) := by
    calc ((n : ℝ) - 1) ^ (n - 1)
        = ((n : ℝ) - 1) ^ (n - 1) * 1 := (mul_one _).symm
      _ ≤ ((n : ℝ) - 1) ^ (n - 1) *
            ((9 / 2 : ℝ) * (((n : ℝ) - 3) ^ (n - 2) / ((n : ℝ) - 1) ^ (n - 2)) +
              (63 / 8 : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) *
                (((n : ℝ) - 3) ^ (n - 3) / ((n : ℝ) - 1) ^ (n - 3))) := hmul
      _ = (9 / 2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 3) ^ (n - 2) +
            (63 / 8 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) ^ (n - 3) := by
          rw [mul_add]; congr 1
          · rw [hp1]; field_simp [hn1_pos.ne']
          · rw [hp2]; field_simp [hn1_pos.ne']
  rw [div_pow]
  exact div_le_div_of_nonneg_right hclear (pow_nonneg hn_pos.le _)

/-- Exact 3-term formula for `f_n(4)` when `40 ≤ n`. -/
theorem stdDevProb_four_eq {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 4 (by omega) =
      ((32 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4) ^ (n - 3) +
        (96 / 5 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
          ((n : ℝ) - 4) ^ (n - 4)) / (n : ℝ) ^ (n - 1) := by
  rw [stdDevProb_eq_sum_three hn (by simp)]
  have hset : ({4 - 1, 4, 4 + 1} : Finset ℕ) = {3, 4, 5} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Nat.cast_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : 1 - (4 : ℝ) / (n : ℝ) = ((n : ℝ) - 4) / (n : ℝ) := by field_simp [hn_ne]
  have ht3 := binom_term_over_pow_sub_one (n := n) (j := 3) (c := 4) (by omega) (by omega)
  have ht4 := binom_term_over_pow_sub_one (n := n) (j := 4) (c := 4) (by omega) (by omega)
  have ht5 := binom_term_over_pow_sub_one (n := n) (j := 5) (c := 4) (by omega) (by omega)
  norm_num at ht3 ht4 ht5
  rw [choose_three_cast (by omega), choose_four_cast (by omega), choose_five_cast (by omega), hp1]
  simp only [mul_assoc, ht3, ht4, ht5]
  rw [pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 4) (show 3 ≤ 5 by omega) (show 5 ≤ n by omega),
    pow_sub_eq_mul_pow_sub (x := (n : ℝ) - 4) (show 4 ≤ 5 by omega) (show 5 ≤ n by omega)]
  field_simp [hn_ne]
  ring

/-- **Case 3**: `f_n(1) ≤ f_n(4)` for `40 ≤ n`. -/
theorem stdDevProb_one_le_four {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 4 (by omega) := by
  rw [stdDevProb_one (by omega), stdDevProb_four_eq hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn4_nn : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
  have h1 : (1 : ℝ) ≤ ((32 / 3 : ℝ) + (96 / 5 : ℝ)) * (1 - 3 / ((n : ℝ) - 1)) ^ (n - 2) := by
    have hnum : (1 : ℝ) ≤ ((32 / 3 : ℝ) + (96 / 5 : ℝ)) * (36 / 39 : ℝ) ^ 38 := by norm_num
    have hmono := one_sub_div_pow_mono (c := 3) (by omega) (by omega) hn
    have h39 : (1 - ((3 : ℕ) : ℝ) / (((40 : ℕ) : ℝ) - 1)) ^ (40 - 2) =
        (36 / 39 : ℝ) ^ 38 := by norm_num
    rw [h39] at hmono
    nlinarith
  have hb3 : 1 - 3 / ((n : ℝ) - 1) = ((n : ℝ) - 4) / ((n : ℝ) - 1) := by
    field_simp [hn1_pos.ne']; ring
  rw [hb3, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hn1_pos _)] at h1
  have he1 : n - 1 = (n - 2) + 1 := by omega
  have he2 : n - 2 = (n - 3) + 1 := by omega
  have he3 : n - 2 = (n - 4) + 2 := by omega
  have hp1 : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 2) := by
    rw [he1, pow_succ']
  have h4a : ((n : ℝ) - 4) ^ (n - 2) ≤ ((n : ℝ) - 2) * ((n : ℝ) - 4) ^ (n - 3) := by
    rw [he2, pow_succ']; gcongr; linarith
  have h4b : ((n : ℝ) - 4) ^ (n - 2) ≤
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) ^ (n - 4) := by
    rw [he3, pow_add]
    have hsq : ((n : ℝ) - 4) ^ 2 ≤ ((n : ℝ) - 2) * ((n : ℝ) - 3) := by nlinarith
    nlinarith [pow_nonneg hn4_nn (n - 4)]
  have hclear :
      ((n : ℝ) - 1) ^ (n - 1) ≤
        (32 / 3 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 4) ^ (n - 3) +
          (96 / 5 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
            ((n : ℝ) - 4) ^ (n - 4) := by
    nlinarith
  rw [div_pow]
  exact div_le_div_of_nonneg_right hclear (pow_nonneg hn_pos.le _)

/-! ### Cases 4 and 5 (`k ∈ {5, 6, 7, 8}` and `k = 9`) -/

private lemma choose_term_div_stdDevProb_one {n k i : ℕ}
    (hn : 40 ≤ n) (hk : 1 ≤ k) (_hkn : k < n) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    ((n.choose i : ℝ) * ((k : ℝ) / (n : ℝ)) ^ i * (1 - (k : ℝ) / (n : ℝ)) ^ (n - i)) /
      stdDevProb n 1 (by omega) =
    ((k : ℝ) ^ i / (i.factorial : ℝ)) *
      ((∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * ((n : ℝ) - (k : ℝ)) ^ (n - i) /
        ((n : ℝ) - 1) ^ (n - 2)) := by
  rw [stdDevProb_one (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n i
  rw [Nat.descFactorial_eq_prod_range] at hdesc
  have hprod_split :
      (∏ m ∈ Finset.range i, (n - m)) = n * (n - 1) * ∏ m ∈ Finset.Ico 2 i, (n - m) := by
    rw [Finset.range_eq_Ico,
      ← Finset.prod_Ico_consecutive (m := 0) (n := 2) (k := i) _ (Nat.zero_le 2) hi2]
    have h02 : Finset.Ico 0 2 = {0, 1} := by decide
    rw [h02, Finset.prod_pair (by decide), Nat.sub_zero]
  rw [hprod_split] at hdesc
  have hcast :
      ((n * (n - 1) * ∏ m ∈ Finset.Ico 2 i, (n - m) : ℕ) : ℝ) =
        ((i.factorial * n.choose i : ℕ) : ℝ) := congrArg Nat.cast hdesc
  simp only [Nat.cast_mul, Nat.cast_prod] at hcast
  have hprod_cast :
      (∏ m ∈ Finset.Ico 2 i, ((n - m : ℕ) : ℝ)) = ∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    exact Nat.cast_sub (by omega)
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, hprod_cast] at hcast
  have hchoose : (n.choose i : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) / (i.factorial : ℝ) := by
    rw [eq_div_iff hfac_ne]; linarith
  have hp1 : 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by field_simp [hn_ne]
  rw [hchoose, hp1, div_pow, div_pow, div_pow]
  have hpow_n : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow_n1 : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (n - 2) := by
    have he : n - 1 = (n - 2) + 1 := by omega
    rw [he, pow_succ']
  have hpow_ni : (n : ℝ) ^ i * (n : ℝ) ^ (n - i) = (n : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  field_simp [hn_ne, hn1_ne, hfac_ne]
  calc ((n : ℝ) * ((n : ℝ) - 1) * ∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) *
        ((n : ℝ) - (k : ℝ)) ^ (n - i) * (n : ℝ) ^ (n - 1) * ((n : ℝ) - 1) ^ (n - 2)
      = (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * (n : ℝ) ^ n *
          ((n : ℝ) - (k : ℝ)) ^ (n - i) * ((n : ℝ) - 1) ^ (n - 1) := by
        rw [hpow_n, hpow_n1]; ring
    _ = (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * ((n : ℝ) ^ i * (n : ℝ) ^ (n - i)) *
          ((n : ℝ) - (k : ℝ)) ^ (n - i) * ((n : ℝ) - 1) ^ (n - 1) := by rw [hpow_ni]
    _ = (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * (n : ℝ) ^ i * ((n : ℝ) - (k : ℝ)) ^ (n - i) *
          (n : ℝ) ^ (n - i) * ((n : ℝ) - 1) ^ (n - 1) := by ring

private lemma prod_Ico_ge_sub_pow {n k i : ℕ}
    (hn : 40 ≤ n) (hk5 : 5 ≤ k) (hk9 : k ≤ 9) (hi_lo : k - 2 ≤ i) (hi_hi : i ≤ k + 2) :
    ((n : ℝ) - (k : ℝ)) ^ (i - 2) ≤ ∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m) := by
  have hn_ge : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith
  rcases Nat.lt_or_eq_of_le hi_hi with hilt | rfl
  · calc ((n : ℝ) - (k : ℝ)) ^ (i - 2)
        = ∏ _m ∈ Finset.Ico 2 i, ((n : ℝ) - (k : ℝ)) := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ hnk_nn) fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have : (m : ℝ) ≤ k := Nat.cast_le.mpr (by omega); linarith
  · have hsplit :
        (∏ m ∈ Finset.Ico 2 (k + 2), ((n : ℝ) - m)) =
          ((n : ℝ) - (2 : ℕ)) * ((n : ℝ) - (k + 1 : ℕ)) *
            ∏ m ∈ Finset.Ico 3 (k + 1), ((n : ℝ) - m) := by
      rw [← Finset.prod_Ico_consecutive (m := 2) (n := 3) (k := k + 2) _ (by omega) (by omega),
        ← Finset.prod_Ico_consecutive (m := 3) (n := k + 1) (k := k + 2) _ (by omega) (by omega)]
      have h23 : Finset.Ico 2 3 = {2} := by decide
      have hk12 : Finset.Ico (k + 1) (k + 2) = {k + 1} := Nat.Ico_succ_singleton (k + 1)
      rw [h23, hk12, Finset.prod_singleton, Finset.prod_singleton]; ring
    rw [hsplit]
    have hmid : ((n : ℝ) - (k : ℝ)) ^ (k - 2) ≤ ∏ m ∈ Finset.Ico 3 (k + 1), ((n : ℝ) - m) := by
      calc ((n : ℝ) - (k : ℝ)) ^ (k - 2)
          = ∏ _m ∈ Finset.Ico 3 (k + 1), ((n : ℝ) - (k : ℝ)) := by
            rw [Finset.prod_const, Nat.card_Ico, show k + 1 - 3 = k - 2 by omega]
        _ ≤ ∏ m ∈ Finset.Ico 3 (k + 1), ((n : ℝ) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ hnk_nn) fun m hm ↦ ?_
            rw [Finset.mem_Ico] at hm
            have : (m : ℝ) ≤ k := Nat.cast_le.mpr (by omega); linarith
    have hk5' : (5 : ℝ) ≤ k := Nat.cast_le.mpr hk5
    have hk9' : (k : ℝ) ≤ 9 := Nat.cast_le.mpr hk9
    have hend : ((n : ℝ) - (k : ℝ)) ^ 2 ≤ ((n : ℝ) - (2 : ℕ)) * ((n : ℝ) - (k + 1 : ℕ)) := by
      push_cast; nlinarith
    have hnn1 : 0 ≤ (n : ℝ) - (2 : ℕ) := by push_cast; linarith
    have hnn2 : 0 ≤ (n : ℝ) - (k + 1 : ℕ) := by push_cast; linarith
    have hexp : (k + 2) - 2 = 2 + (k - 2) := by omega
    rw [hexp, pow_add]
    exact mul_le_mul hend hmid (pow_nonneg hnk_nn _) (mul_nonneg hnn1 hnn2)

private lemma sum_Icc_five (a : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc a (a + 4), g i =
      g a + g (a + 1) + g (a + 2) + g (a + 3) + g (a + 4) := by
  have h1 : Finset.Icc a (a + 4) = insert a (Finset.Icc (a + 1) (a + 4)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc (a + 1) (a + 4) = insert (a + 1) (Finset.Icc (a + 2) (a + 4)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc (a + 2) (a + 4) = insert (a + 2) (Finset.Icc (a + 3) (a + 4)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h4 : Finset.Icc (a + 3) (a + 4) = {a + 3, a + 4} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp),
    h3, Finset.sum_insert (by simp), h4, Finset.sum_pair (by omega)]
  ring

/-- **Case 4**: `f_n(1) ≤ f_n(k)` for `40 ≤ n` and `k ∈ {5, 6, 7, 8}`. -/
theorem stdDevProb_one_le_of_five_to_eight {n k : ℕ}
    (hn : 40 ≤ n) (hk : k ∈ ({5, 6, 7, 8} : Finset ℕ)) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n k (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega) := by
  have hk_bounds : 5 ≤ k ∧ k ≤ 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
  have h1_pos : 0 < stdDevProb n 1 (by omega) := by
    rw [stdDevProb_one (by omega)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    positivity
  rw [← one_le_div h1_pos, stdDevProb_eq_sum_five hn (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; omega), Finset.sum_div]
  have hterm :
      ∑ i ∈ Finset.Icc (k - 2) (k + 2),
        ((k : ℝ) ^ i / (i.factorial : ℝ)) * (1 - ((k - 1 : ℕ) : ℝ) / 39) ^ 38 ≤
      ∑ i ∈ Finset.Icc (k - 2) (k + 2),
        ((n.choose i : ℝ) * ((k : ℝ) / (n : ℝ)) ^ i * (1 - (k : ℝ) / (n : ℝ)) ^ (n - i)) /
          stdDevProb n 1 (by omega) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [choose_term_div_stdDevProb_one hn (by omega) (by omega) (by omega) (by omega)]
    have hfac_pos : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos i)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod := prod_Ico_ge_sub_pow hn hk_bounds.1 (by omega) hi.1 hi.2
    have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (40 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hnum : ((n : ℝ) - (k : ℝ)) ^ (n - 2) ≤
        (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * ((n : ℝ) - (k : ℝ)) ^ (n - i) := by
      have hexp : n - 2 = (i - 2) + (n - i) := by omega
      rw [hexp, pow_add]
      exact mul_le_mul_of_nonneg_right hprod (pow_nonneg hnk_nn _)
    have hbase : 1 - ((k - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) =
        ((n : ℝ) - (k : ℝ)) / ((n : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hn1_pos.ne']; ring
    have hmono := one_sub_div_pow_mono (c := k - 1) (by omega) (by omega) hn
    have h39 : ((40 : ℕ) : ℝ) - 1 = 39 := by norm_num
    have h38 : 40 - 2 = 38 := rfl
    rw [h39, h38, hbase, div_pow] at hmono
    exact hmono.trans (div_le_div_of_nonneg_right hnum (pow_nonneg hn1_pos.le _))
  refine le_trans ?_ hterm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    (rw [show Finset.Icc (_ - 2) (_ + 2) = Finset.Icc _ (_ + 4) from rfl, sum_Icc_five]; norm_num)

/-- Exact 5-term formula for `f_n(9)` when `40 ≤ n`. -/
theorem stdDevProb_nine_eq_sum {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 9 (by omega) =
      ∑ i ∈ Finset.Icc 7 11,
        (n.choose i : ℝ) * ((9 : ℝ) / (n : ℝ)) ^ i * (1 - (9 : ℝ) / (n : ℝ)) ^ (n - i) := by
  have h := stdDevProb_eq_sum_five (n := n) (k := 9) hn (by simp)
  simp only [Nat.cast_ofNat] at h
  exact h

/-- Asymptotic subcase `100 ≤ n` of Case 5. -/
theorem stdDevProb_one_le_nine_of_hundred_le {n : ℕ} (hn : 100 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 9 (by omega) := by
  have h1_pos : 0 < stdDevProb n 1 (by omega) := by
    rw [stdDevProb_one (by omega)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    positivity
  rw [← one_le_div h1_pos, stdDevProb_nine_eq_sum (by omega), Finset.sum_div]
  have hterm :
      ∑ i ∈ Finset.Icc 7 11, ((9 : ℝ) ^ i / (i.factorial : ℝ)) * (91 / 99 : ℝ) ^ 98 ≤
      ∑ i ∈ Finset.Icc 7 11,
        ((n.choose i : ℝ) * ((9 : ℝ) / (n : ℝ)) ^ i * (1 - (9 : ℝ) / (n : ℝ)) ^ (n - i)) /
          stdDevProb n 1 (by omega) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hstep := choose_term_div_stdDevProb_one (n := n) (k := 9) (i := i)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hstep
    rw [hstep]
    have hfac_pos : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos i)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod := prod_Ico_ge_sub_pow (n := n) (k := 9) (i := i)
      (by omega) (by omega) le_rfl (by omega) (by omega)
    simp only [Nat.cast_ofNat] at hprod
    have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - 9 := by
      have : (9 : ℝ) ≤ n := Nat.cast_le.mpr (show 9 ≤ n by omega); linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have hnum : ((n : ℝ) - 9) ^ (n - 2) ≤
        (∏ m ∈ Finset.Ico 2 i, ((n : ℝ) - m)) * ((n : ℝ) - 9) ^ (n - i) := by
      have hexp : n - 2 = (i - 2) + (n - i) := by omega
      rw [hexp, pow_add]
      exact mul_le_mul_of_nonneg_right hprod (pow_nonneg hnk_nn _)
    have hbase : 1 - ((8 : ℕ) : ℝ) / ((n : ℝ) - 1) = ((n : ℝ) - 9) / ((n : ℝ) - 1) := by
      norm_num; field_simp [hn1_pos.ne']; ring
    have hmono := one_sub_div_pow_mono (c := 8) (by omega) (by omega) hn
    have h99 : (1 - ((8 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) - 1)) ^ (100 - 2) =
        (91 / 99 : ℝ) ^ 98 := by norm_num
    rw [hbase, div_pow, h99] at hmono
    exact le_trans hmono (div_le_div_of_nonneg_right hnum (pow_nonneg hn1_pos.le _))
  have hp7 : (5544 / 10000 : ℝ) ≤ (91 / 99 : ℝ) ^ 7 := by norm_num
  have hp14 : (3073 / 10000 : ℝ) ^ 7 ≤ (91 / 99 : ℝ) ^ 98 := by
    calc (3073 / 10000 : ℝ) ^ 7 ≤ ((5544 / 10000 : ℝ) ^ 2) ^ 7 := by gcongr; norm_num
      _ = (5544 / 10000 : ℝ) ^ 14 := by ring
      _ ≤ ((91 / 99 : ℝ) ^ 7) ^ 14 := by gcongr
      _ = (91 / 99 : ℝ) ^ 98 := by ring
  have hp98 : (25 / 100000 : ℝ) ≤ (91 / 99 : ℝ) ^ 98 := by
    have h3 : (2901 / 100000 : ℝ) ≤ (3073 / 10000 : ℝ) ^ 3 := by norm_num
    have h4 : (8917 / 1000000 : ℝ) ≤ (3073 / 10000 : ℝ) ^ 4 := by norm_num
    calc (25 / 100000 : ℝ) ≤ (2901 / 100000 : ℝ) * (8917 / 1000000 : ℝ) := by norm_num
      _ ≤ (3073 / 10000 : ℝ) ^ 3 * (3073 / 10000 : ℝ) ^ 4 := by gcongr
      _ = (3073 / 10000 : ℝ) ^ 7 := by ring
      _ ≤ (91 / 99 : ℝ) ^ 98 := hp14
  have hsum_ge : (4831 : ℝ) ≤ ∑ i ∈ Finset.Icc 7 11, (9 : ℝ) ^ i / (i.factorial : ℝ) := by
    rw [show Finset.Icc 7 11 = Finset.Icc 7 (7 + 4) from rfl, sum_Icc_five]; norm_num
  have hnum : (1 : ℝ) ≤
      ∑ i ∈ Finset.Icc 7 11, ((9 : ℝ) ^ i / (i.factorial : ℝ)) * (91 / 99 : ℝ) ^ 98 := by
    calc (1 : ℝ) ≤ 4831 * (25 / 100000 : ℝ) := by norm_num
      _ ≤ (∑ i ∈ Finset.Icc 7 11, (9 : ℝ) ^ i / (i.factorial : ℝ)) * (91 / 99 : ℝ) ^ 98 := by
        gcongr
      _ = ∑ i ∈ Finset.Icc 7 11, ((9 : ℝ) ^ i / (i.factorial : ℝ)) * (91 / 99 : ℝ) ^ 98 := by
        rw [Finset.sum_mul]
  exact le_trans hnum hterm

/-- Counterexample for the index truncation in eq. `(2.15)` / line 335 (`main.tex`): at `n = 100`,
the sum restricted to `i ∈ {7, 8, 9}` is strictly less than `1` (whereas the full sum over
`i ∈ {7, ..., 11}` exceeds `1.25`). -/
theorem case5_truncated_sum_lt_one_at_100 {n : ℕ} (hn : n = 100) :
    ∑ i ∈ Finset.Icc 7 9,
      ((9 : ℝ) ^ i / (i.factorial : ℝ)) * (1 - (8 : ℝ) / ((n : ℝ) - 1)) ^ (n - 2) < 1 := by
  subst hn
  have h99 : (((100 : ℕ) : ℝ) - 1) = 99 := by norm_num
  have h100 : (100 - 2 : ℕ) = 98 := rfl
  rw [h99, h100]
  have hsum :
      ∑ i ∈ Finset.Icc 7 9, ((9 : ℝ) ^ i / (i.factorial : ℝ)) = 34543665 / 11200 := by
    have hIcc : Finset.Icc 7 9 = {7, 8, 9} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hpow : (1 - (8 : ℝ) / 99) ^ 98 < 1 / 3800 := by
    have h7 : (91 / 99 : ℝ) ^ 7 < 5545 / 10000 := by norm_num
    have h14 : (91 / 99 : ℝ) ^ 14 < (5545 / 10000 : ℝ) ^ 2 := by
      calc (91 / 99 : ℝ) ^ 14 = ((91 / 99 : ℝ) ^ 7) ^ 2 := by ring
        _ < (5545 / 10000 : ℝ) ^ 2 := by gcongr
    have h98 : (91 / 99 : ℝ) ^ 98 < ((5545 / 10000 : ℝ) ^ 2) ^ 7 := by
      calc (91 / 99 : ℝ) ^ 98 = ((91 / 99 : ℝ) ^ 14) ^ 7 := by ring
        _ < ((5545 / 10000 : ℝ) ^ 2) ^ 7 := by gcongr
    have hnum : ((5545 / 10000 : ℝ) ^ 2) ^ 7 < (3075 / 10000 : ℝ) ^ 7 := by gcongr; norm_num
    have hnum2 : (3075 / 10000 : ℝ) ^ 7 < 1 / 3800 := by
      have h3 : (3075 / 10000 : ℝ) ^ 3 < 2908 / 100000 := by norm_num
      have h4 : (3075 / 10000 : ℝ) ^ 4 < 8942 / 1000000 := by norm_num
      calc (3075 / 10000 : ℝ) ^ 7 = (3075 / 10000 : ℝ) ^ 3 * (3075 / 10000 : ℝ) ^ 4 := by ring
        _ < (2908 / 100000 : ℝ) * (8942 / 1000000 : ℝ) := by gcongr
        _ < 1 / 3800 := by norm_num
    rw [show (1 - (8 : ℝ) / 99) = 91 / 99 by norm_num]
    linarith
  rw [← Finset.sum_mul, hsum]
  calc (34543665 / 11200 : ℝ) * (1 - (8 : ℝ) / 99) ^ 98
      < (34543665 / 11200 : ℝ) * (1 / 3800) := by gcongr
    _ < 1 := by norm_num

private lemma natScaledProb_eq_sum {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    natScaledProb n k =
      ∑ j ∈ Finset.Iic n,
        if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
          n.choose j * k ^ j * (n - k) ^ (n - j)
        else 0 := by
  have h1 := stdDevProb_eq_natScaledProb_div hn hk
  rw [stdDevProb_eq_sum hn hk] at h1
  have hn_ne : ((n : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have h2 :
      (∑ j ∈ Finset.Iic n,
        if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
          (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j)
        else 0) =
      ((∑ j ∈ Finset.Iic n,
        if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then
          n.choose j * k ^ j * (n - k) ^ (n - j)
        else 0 : ℕ) : ℝ) / (n : ℝ) ^ n := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Finset.mem_Iic.mp hj
    split_ifs with h
    · simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk]
      have hp : 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)]
      rw [hp, div_pow, div_pow]
      have hmul :
          (n.choose j : ℝ) * ((k : ℝ) ^ j / (n : ℝ) ^ j) *
              (((n : ℝ) - (k : ℝ)) ^ (n - j) / (n : ℝ) ^ (n - j)) =
            (n.choose j : ℝ) * (k : ℝ) ^ j * ((n : ℝ) - (k : ℝ)) ^ (n - j) /
              ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) := by ring
      rw [hmul, ← pow_add, Nat.add_sub_of_le hjn]
    · simp
  rw [h2, div_left_inj₀ hn_ne] at h1
  exact Nat.cast_injective h1.symm

private lemma natScaledProb_one {n : ℕ} (hn : 1 ≤ n) :
    natScaledProb n 1 = n * (n - 1) ^ (n - 1) := by
  rw [natScaledProb_eq_sum hn hn, Finset.sum_eq_single 1]
  · simp
  · intro j _ hj1
    rw [ite_eq_right_iff]
    intro h
    rcases eq_or_ne j 0 with rfl | hj0
    · simp at h; omega
    · have h1 : 1 ≤ j - 1 := by omega
      have h2 : 1 ≤ (j - 1) ^ 2 := Nat.one_le_pow 2 (j - 1) h1
      have h3 : n * 1 ≤ n * (j - 1) ^ 2 := Nat.mul_le_mul_left n h2
      omega
  · intro hnot; exact False.elim (hnot (Finset.mem_Iic.mpr hn))

private lemma natScaledProb_nine_eq {n : ℕ} (hn : 40 ≤ n) :
    natScaledProb n 9 =
      ∑ j ∈ Finset.Icc 7 11,
        (n.descFactorial j / j.factorial) * 9 ^ j * (n - 9) ^ (n - j) := by
  rw [natScaledProb_eq_sum (by omega) (by omega)]
  refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)).symm.trans
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj; exact Finset.mem_Iic.mpr (by omega)
  · rw [ite_eq_right_iff]
    intro hcond
    have hmem := (variance_window_five_to_nine hn (by simp)).mp hcond
    rw [Finset.mem_Icc] at hj
    exact False.elim (hj hmem)
  · rw [Finset.mem_Icc] at hj
    have hcond : n * (j - 9) ^ 2 + n * (9 - j) ^ 2 ≤ 9 * (n - 9) :=
      (variance_window_five_to_nine hn (by simp)).mpr hj
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hcond),
      Nat.choose_eq_descFactorial_div_factorial]

private lemma natScaledProb_one_le_nine_of_lt_hundred :
    ∀ n ∈ Finset.Icc 40 99, natScaledProb n 1 ≤ natScaledProb n 9 := by
  have hdec :
      ∀ n ∈ Finset.Icc 40 99,
        n * (n - 1) ^ (n - 1) ≤
          ∑ j ∈ Finset.Icc 7 11,
            (n.descFactorial j / j.factorial) * 9 ^ j * (n - 9) ^ (n - j) := by decide
  intro n hn
  have hbounds := Finset.mem_Icc.mp hn
  rw [natScaledProb_one (by omega), natScaledProb_nine_eq hbounds.1]
  exact hdec n hn

/-- Finite subcase `40 ≤ n ≤ 99` of Case 5 via exact integer numerators. -/
theorem stdDevProb_one_le_nine_of_lt_hundred {n : ℕ} (hn40 : 40 ≤ n) (hn99 : n ≤ 99) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 9 (by omega) := by
  rw [stdDevProb_eq_natScaledProb_div (by omega) (by omega),
    stdDevProb_eq_natScaledProb_div (by omega) (by omega)]
  gcongr
  exact natScaledProb_one_le_nine_of_lt_hundred n (Finset.mem_Icc.mpr ⟨hn40, hn99⟩)

/-- **Case 5**: `f_n(1) ≤ f_n(9)` for all `40 ≤ n`. -/
theorem stdDevProb_one_le_nine {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n 9 (by omega) := by
  rcases le_or_gt n 99 with h99 | h100
  · exact stdDevProb_one_le_nine_of_lt_hundred hn h99
  · exact stdDevProb_one_le_nine_of_hundred_le h100

/-! ### Main result of Subsection 2.3 -/

/-- **Subsection 2.3**: for every `40 ≤ n` and `k < 10`, `f_n(1) ≤ f_n(k)`. -/
theorem stdDevProb_one_le_of_forty_le_of_lt_ten {n k : ℕ}
    (hn : 40 ≤ n) (hk : k < 10) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n k (by omega) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [stdDevProb_zero (by omega)]
    exact stdDevProb_le_one n 1 (by omega)
  · exact le_rfl
  · exact stdDevProb_one_le_two hn
  · exact stdDevProb_one_le_three hn
  · exact stdDevProb_one_le_four hn
  · exact stdDevProb_one_le_of_five_to_eight hn (by simp)
  · exact stdDevProb_one_le_of_five_to_eight hn (by simp)
  · exact stdDevProb_one_le_of_five_to_eight hn (by simp)
  · exact stdDevProb_one_le_of_five_to_eight hn (by simp)
  · exact stdDevProb_one_le_nine hn

end Papers.arxiv_2503_15899
