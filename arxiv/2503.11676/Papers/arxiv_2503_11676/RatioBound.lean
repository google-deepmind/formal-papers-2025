module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Sequence $h(n)$ and Logarithmic Lower Bounds

This module formalizes the first part of Section 5 of Ding, Liu, and Wang, *Note on a theorem of
Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`):

* The auxiliary real sequence $h_m(n)$ (`hSeq m n`): $h_m(n) = n$ for $1 \le n \le m$, and for
  $n \ge m$, $h_m(n + 1) = h_m(n) + 1$ if $m \nmid n$ and
  $h_m(n + 1) = h_m(n)\bigl(1 - 1/h_m(n/m + 1)\bigr) + 1$ if $m \mid n$.
* Basic positivity bounds `hSeq_ge_two` and `hSeq_ge_one`.
* Logarithmic lower bound `lemma5_1`: $h_q(n) \ge \lfloor \log n / \log q \rfloor$ for $q \ge 3$
  and $n \ge 1$, together with the uniform extension `hSeq_ge_floor_log` to all $m \ge 2$ used in
  proving the $m$-ary partition ratio limit.

## Main declarations

* `Papers.«arxiv-2503.11676».hSeq`, `Papers.«arxiv-2503.11676».hSeq_of_le`,
  `Papers.«arxiv-2503.11676».hSeq_succ_of_le`
* `Papers.«arxiv-2503.11676».hSeq_ge_two`, `Papers.«arxiv-2503.11676».hSeq_ge_one`
* `Papers.«arxiv-2503.11676».lemma5_1`, `Papers.«arxiv-2503.11676».hSeq_ge_floor_log`

## Source correspondence

* Section 5 definition of $h(n)$: `hSeq`, `hSeq_of_le`, `hSeq_succ_of_le`, `hSeq_ge_two`.
* `\label{lemma4}`: `lemma5_1`, `hSeq_ge_floor_log`.
-/

public section

namespace Papers.arxiv_2503_11676

/-! ### 1. Auxiliary Sequence $h(n)$ and Basic Lower Bounds -/

/-- Auxiliary real sequence $h_m(n)$ defined by `hSeq m 0 = 0`, `hSeq m n = n` for
$1 \le n \le m$, and for $n \ge m$ by $h_m(n + 1) = h_m(n) + 1$ when $m \nmid n$ and
$h_m(n + 1) = h_m(n)(1 - 1 / h_m(n / m + 1)) + 1$ when $m \mid n$. -/
noncomputable def hSeq (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if hnm : n + 1 ≤ m then ((n + 1 : ℕ) : ℝ)
    else if hm_dvd : 2 ≤ m ∧ m ∣ n then
      have hlt_sub : n / m + 1 < n + 1 := by
        have hn_pos : 0 < n := by omega
        have : n / m < n := Nat.div_lt_self hn_pos hm_dvd.1
        omega
      hSeq m n * (1 - 1 / hSeq m (n / m + 1)) + 1
    else hSeq m n + 1
  termination_by n => n

/-- Evaluation of `hSeq m 0`. -/
@[simp]
theorem hSeq_zero (m : ℕ) : hSeq m 0 = 0 := by rw [hSeq]

/-- Evaluation of `hSeq m n` for `1 ≤ n ≤ m`. -/
theorem hSeq_of_le {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m) : hSeq m n = (n : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [hSeq]
    exact dite_eq_left hnm

/-- Evaluation of `hSeq m (n + 1)` for `2 ≤ m` and `m ≤ n` (i.e., `¬ n + 1 ≤ m`). -/
theorem hSeq_succ_of_le {m n : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ n) :
    hSeq m (n + 1) =
      if m ∣ n then hSeq m n * (1 - 1 / hSeq m (n / m + 1)) + 1 else hSeq m n + 1 := by
  conv_lhs => rw [hSeq]
  rw [dite_eq_right (by omega : ¬ n + 1 ≤ m)]
  simp only [hm2, true_and]
  split_ifs <;> rfl

/-- For `m ≥ 2` and `n ≥ 2`, `2 ≤ hSeq m n`. -/
theorem hSeq_ge_two {m : ℕ} (hm : 2 ≤ m) : ∀ {n : ℕ}, 2 ≤ n → 2 ≤ hSeq m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2
    by_cases hnm : n ≤ m
    · rw [hSeq_of_le (by omega) hnm]
      exact_mod_cast hn2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hmk : m ≤ k := by omega
      rw [hSeq_succ_of_le hm hmk]
      have hk2 : 2 ≤ k := by omega
      have ih_k : 2 ≤ hSeq m k := ih k (Nat.lt_succ_self k) hk2
      split_ifs with hdvd
      · have hk_div : 1 ≤ k / m := by
          rw [Nat.le_div_iff_mul_le (by omega), one_mul]
          exact hmk
        have hlt : k / m + 1 < k + 1 := by
          have : k / m < k := Nat.div_lt_self (by omega) hm
          omega
        have ih_div : 2 ≤ hSeq m (k / m + 1) := ih (k / m + 1) hlt (by omega)
        have h1 : 1 / hSeq m (k / m + 1) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by linarith) (by linarith)]
          exact ih_div
        nlinarith
      · linarith

/-- For `m ≥ 2` and `n ≥ 1`, `1 ≤ hSeq m n`. -/
theorem hSeq_ge_one {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hSeq m n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hSeq_of_le le_rfl (by omega)]
    norm_num
  · linarith [hSeq_ge_two hm hn2]

/-! ### 2. Logarithmic Lower Bounds -/

private lemma floor_log_div_eq {m k n : ℕ} (hm : 2 ≤ m) (hlo : m ^ k ≤ n) (hhi : n < m ^ (k + 1)) :
    Nat.floor (Real.log (n : ℝ) / Real.log (m : ℝ)) = k := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hmR
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
    exact_mod_cast (by omega : 0 < n)
  rw [Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by
    have : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
    exact_mod_cast (by omega : 1 ≤ n))) hlogm.le)]
  rw [le_div_iff₀ hlogm, div_lt_iff₀ hlogm]
  have hloR : (m : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhiR : (n : ℝ) < (m : ℝ) ^ (k + 1) := by exact_mod_cast hhi
  constructor
  · have h1 := Real.log_le_log (pow_pos (by linarith) k) hloR
    simpa [Real.log_pow] using h1
  · have h2 := Real.log_lt_log hn_pos hhiR
    simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using h2

private lemma exists_pow_interval {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ k : ℕ, m ^ k ≤ n ∧ n < m ^ (k + 1) := by
  let S := (Finset.range (n + 1)).filter (fun k ↦ m ^ k ≤ n)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hn⟩
  have hSne : S.Nonempty := ⟨0, h0⟩
  let k := S.max' hSne
  have hk := Finset.mem_filter.mp (S.max'_mem hSne)
  refine ⟨k, hk.2, ?_⟩
  by_contra hle
  push Not at hle
  have hk1 : k + 1 < n + 1 := by
    have : k + 1 < m ^ (k + 1) := Nat.lt_pow_self (by omega)
    omega
  have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hle⟩
  have hmax := Finset.le_max' S (k + 1) hmem
  omega

private lemma lemma5_1_case_q3 {q : ℕ} (hq : 3 ≤ q)
    (hih2 : ((Nat.floor (Real.log ((q ^ 3 - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (q ^ 3 - 2)) :
    ((Nat.floor (Real.log ((q ^ 3 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤ hSeq q (q ^ 3) := by
  have hq2 : 2 ≤ q := by omega
  have hq_le_sub1 : q ≤ q ^ 3 - 1 := by
    have : q < q ^ 3 := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
    omega
  have hq_le_sub2 : q ≤ q ^ 3 - 2 := by
    have : q * 2 < q ^ 3 := by
      have : 3 * 3 ≤ q ^ 2 := by nlinarith
      nlinarith [show q ^ 3 = q * q ^ 2 by ring]
    omega
  have hnd1 : ¬ q ∣ q ^ 3 - 1 := by
    intro hd
    have hd' : q ∣ q ^ 3 := ⟨q ^ 2, by ring⟩
    have hd1 : q ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ q ^ 3) hd').mp hd
    have := Nat.le_of_dvd (by decide) hd1
    omega
  have hnd2 : ¬ q ∣ q ^ 3 - 2 := by
    intro hd
    have hd' : q ∣ q ^ 3 := ⟨q ^ 2, by ring⟩
    have hd2 : q ∣ 2 := (Nat.dvd_sub_iff_right (by omega : 2 ≤ q ^ 3) hd').mp hd
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hs1 : hSeq q (q ^ 3) = hSeq q (q ^ 3 - 1) + 1 := by
    have hsub : q ^ 3 = (q ^ 3 - 1) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub1, ite_eq_right hnd1]
  have hs2 : hSeq q (q ^ 3 - 1) = hSeq q (q ^ 3 - 2) + 1 := by
    have hsub : q ^ 3 - 1 = (q ^ 3 - 2) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub2, ite_eq_right hnd2]
  have hfl2 : Nat.floor (Real.log ((q ^ 3 - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) = 2 := by
    apply floor_log_div_eq hq2
    · have h1 : q ^ 2 * 3 ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq
      have h2 : q ^ 2 * q = q ^ 3 := by ring
      have h3 : 9 ≤ q ^ 2 := by nlinarith
      omega
    · have h1 : q ^ 3 = q ^ (2 + 1) := by ring
      omega
  rw [hfl2, Nat.cast_ofNat] at hih2
  have hfl3 : Nat.floor (Real.log ((q ^ 3 : ℕ) : ℝ) / Real.log (q : ℝ)) = 3 :=
    floor_log_div_eq hq2 le_rfl (Nat.pow_lt_pow_right (by omega) (by decide))
  rw [hfl3, Nat.cast_ofNat, hs1, hs2]
  linarith

private lemma lemma5_1_case_pow {q k : ℕ} (hq : 3 ≤ q) (hk3 : 3 ≤ k)
    (hih2 : ((Nat.floor (Real.log ((q ^ k - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (q ^ k - 2))
    (hih_div : ((Nat.floor (Real.log ((q ^ k / q + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (q ^ k / q + 1)) :
    ((Nat.floor (Real.log ((q ^ k + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (q ^ k) * (1 - 1 / hSeq q (q ^ k / q + 1)) + 1 := by
  have hq2 : 2 ≤ q := by omega
  have hq_le_sub2 : q ≤ q ^ k - 2 := by
    have h1 : q * 3 ≤ q ^ k := by
      calc q * 3 ≤ q * q ^ (k - 1) := Nat.mul_le_mul_left q (by
            have : 3 ≤ q ^ 2 := by nlinarith
            have : q ^ 2 ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega)
        _ = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hq_le_sub1 : q ≤ q ^ k - 1 := by omega
  have hnd1 : ¬ q ∣ q ^ k - 1 := by
    intro hd
    have hd' : q ∣ q ^ k := dvd_pow_self q (by omega)
    have hd1 : q ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ q ^ k) hd').mp hd
    have := Nat.le_of_dvd (by decide) hd1
    omega
  have hnd2 : ¬ q ∣ q ^ k - 2 := by
    intro hd
    have hd' : q ∣ q ^ k := dvd_pow_self q (by omega)
    have hd2 : q ∣ 2 := (Nat.dvd_sub_iff_right (by omega : 2 ≤ q ^ k) hd').mp hd
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hs1 : hSeq q (q ^ k) = hSeq q (q ^ k - 1) + 1 := by
    have hsub : q ^ k = (q ^ k - 1) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub1, ite_eq_right hnd1]
  have hs2 : hSeq q (q ^ k - 1) = hSeq q (q ^ k - 2) + 1 := by
    have hsub : q ^ k - 1 = (q ^ k - 2) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub2, ite_eq_right hnd2]
  have hfl2 : Nat.floor (Real.log ((q ^ k - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) = k - 1 := by
    apply floor_log_div_eq hq2
    · have h1 : q ^ (k - 1) * 3 ≤ q ^ k := by
        calc q ^ (k - 1) * 3 ≤ q ^ (k - 1) * q := Nat.mul_le_mul_left _ hq
          _ = q ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h2 : 3 ≤ q ^ (k - 1) := by
        have : q ^ 2 ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      omega
    · rw [Nat.sub_add_cancel (by omega)]; omega
  rw [hfl2] at hih2
  have hqk_ge : ((k : ℝ) + 1) ≤ hSeq q (q ^ k) := by
    rw [hs1, hs2]
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk1R] at hih2
    linarith
  have hdiv_eq : q ^ k / q = q ^ (k - 1) := by
    have h1 : q ^ k = q * q ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h1, Nat.mul_div_right _ (by omega)]
  have hfl_div :
      k - 1 ≤ Nat.floor (Real.log ((q ^ k / q + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) := by
    rw [hdiv_eq]
    have hlo : q ^ (k - 1) ≤ q ^ (k - 1) + 1 := Nat.le_succ _
    have hhi : q ^ (k - 1) + 1 < q ^ k := by
      have h1 : q ^ (k - 1) * 3 ≤ q ^ k := by
        calc q ^ (k - 1) * 3 ≤ q ^ (k - 1) * q := Nat.mul_le_mul_left _ hq
          _ = q ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h2 : 3 ≤ q ^ (k - 1) := by
        have : q ^ 2 ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      omega
    rw [floor_log_div_eq hq2 hlo (by rwa [Nat.sub_add_cancel (by omega)])]
  have hk_div_R : ((k : ℝ) - 1) ≤ hSeq q (q ^ k / q + 1) := by
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ hSeq q (q ^ k / q + 1) :=
      le_trans (by exact_mod_cast hfl_div) hih_div
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h1_sub : 1 - 1 / ((k : ℝ) - 1) ≤ 1 - 1 / hSeq q (q ^ k / q + 1) := by gcongr; linarith
  have hmul_ge : ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) - 1)) + 1 ≤
      hSeq q (q ^ k) * (1 - 1 / hSeq q (q ^ k / q + 1)) + 1 := by
    have h0 : 0 ≤ 1 - 1 / ((k : ℝ) - 1) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    nlinarith
  have halg : (k : ℝ) ≤ ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) - 1)) + 1 := by
    have hk1_pos : (0 : ℝ) < k - 1 := by linarith
    rw [← sub_nonneg]
    have heq : ((k : ℝ) + 1) * (1 - 1 / ((k : ℝ) - 1)) + 1 - k = (k - 3) / (k - 1) := by
      field_simp; ring
    rw [heq]
    exact div_nonneg (by linarith) hk1_pos.le
  have hfl_succ : Nat.floor (Real.log ((q ^ k + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) = k := by
    apply floor_log_div_eq hq2 (Nat.le_succ _)
    have h1 : q ^ k * 3 ≤ q ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq
    have h2 : 3 ≤ q ^ k := by
      have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
      have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk3
      omega
    omega
  rw [hfl_succ]
  linarith

private lemma lemma5_1_case_dvd_sq {q m k : ℕ} (hq : 3 ≤ q) (hk3 : 3 ≤ k)
    (hdvd : q ∣ m) (hdvd2 : q ^ 2 ∣ m) (hlt_pow : q ^ k < m) (hk_hi : m < q ^ (k + 1))
    (hih2 : ((Nat.floor (Real.log ((m - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (m - 2))
    (hih_div : ((Nat.floor (Real.log ((m / q + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (m / q + 1)) :
    (k : ℝ) ≤ hSeq q m * (1 - 1 / hSeq q (m / q + 1)) + 1 := by
  have hq2 : 2 ≤ q := by omega
  have hm_ge : q ^ k + q ^ 2 ≤ m := by
    have hq2_div_k : q ^ 2 ∣ q ^ k := by
      obtain ⟨t, ht⟩ : ∃ t, k = 2 + t := ⟨k - 2, by omega⟩
      rw [ht, pow_add]; exact dvd_mul_right _ _
    rcases hdvd2 with ⟨a, rfl⟩
    rcases hq2_div_k with ⟨b, hb⟩
    rw [hb] at hlt_pow ⊢
    have hab : b < a := lt_of_mul_lt_mul_left hlt_pow (by positivity)
    have : q ^ 2 * (b + 1) ≤ q ^ 2 * a := Nat.mul_le_mul_left _ (by omega)
    simpa [mul_add] using this
  have hm_le_sub : m ≤ q ^ (k + 1) - q := by
    rcases hdvd with ⟨r, rfl⟩
    have h1 : q * r < q * q ^ k := by simpa [pow_succ'] using hk_hi
    have h2 : r < q ^ k := lt_of_mul_lt_mul_left h1 (by omega)
    have h3 : q * r ≤ q * (q ^ k - 1) := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ'] at h3
    exact h3
  have hq_le_sub2 : q ≤ m - 2 := by
    have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk3
    have : q * 2 < q ^ 3 := by
      calc q * 2 < q * 9 := by omega
        _ ≤ q * q ^ 2 := Nat.mul_le_mul_left q (by nlinarith)
        _ = q ^ 3 := by ring
    omega
  have hq_le_sub1 : q ≤ m - 1 := by omega
  have hnd1 : ¬ q ∣ m - 1 := by
    intro hd
    have hd1 : q ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ m) hdvd).mp hd
    have := Nat.le_of_dvd (by decide) hd1
    omega
  have hnd2 : ¬ q ∣ m - 2 := by
    intro hd
    have hd2 : q ∣ 2 := (Nat.dvd_sub_iff_right (by omega : 2 ≤ m) hdvd).mp hd
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hs1 : hSeq q m = hSeq q (m - 1) + 1 := by
    have hsub : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub1, ite_eq_right hnd1]
  have hs2 : hSeq q (m - 1) = hSeq q (m - 2) + 1 := by
    have hsub : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [hsub, hSeq_succ_of_le hq2 hq_le_sub2, ite_eq_right hnd2]
  have hfl2 : Nat.floor (Real.log ((m - 2 : ℕ) : ℝ) / Real.log (q : ℝ)) = k := by
    apply floor_log_div_eq hq2
    · have : 9 ≤ q ^ 2 := by nlinarith
      omega
    · omega
  rw [hfl2] at hih2
  have hm_ge_R : ((k : ℝ) + 2) ≤ hSeq q m := by rw [hs1, hs2]; linarith
  have hfl_div :
      k - 1 ≤ Nat.floor (Real.log ((m / q + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) := by
    rcases hdvd with ⟨r, rfl⟩
    rw [Nat.mul_div_right _ (by omega)]
    have hlo : q ^ (k - 1) ≤ r + 1 := by
      have h1 : q * q ^ (k - 1) < q * r := by
        calc q * q ^ (k - 1) = q ^ ((k - 1) + 1) := (pow_succ' q _).symm
          _ = q ^ k := by rw [Nat.sub_add_cancel (by omega)]
          _ < q * r := hlt_pow
      have h2 : q ^ (k - 1) < r := lt_of_mul_lt_mul_left h1 (by omega)
      omega
    have hhi : r + 1 < q ^ k := by
      have h1 : q * r < q * q ^ k := by simpa [pow_succ'] using hk_hi
      have h2 : r < q ^ k := lt_of_mul_lt_mul_left h1 (by omega)
      have hdvd_r : q ∣ r := by
        rcases hdvd2 with ⟨a, ha⟩
        rw [show q ^ 2 * a = q * (q * a) by ring] at ha
        exact ⟨a, Nat.eq_of_mul_eq_mul_left (by omega) ha⟩
      rcases hdvd_r with ⟨s, rfl⟩
      have h5 : q * s < q * q ^ (k - 1) := by
        calc q * s < q ^ k := h2
          _ = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h6 : s < q ^ (k - 1) := lt_of_mul_lt_mul_left h5 (by omega)
      have h7 : q * s + 1 < q * q ^ (k - 1) := by nlinarith
      calc q * s + 1 < q * q ^ (k - 1) := h7
        _ = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [floor_log_div_eq hq2 hlo (by rwa [Nat.sub_add_cancel (by omega)])]
  have hk_div_R : ((k : ℝ) - 1) ≤ hSeq q (m / q + 1) := by
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ hSeq q (m / q + 1) :=
      le_trans (by exact_mod_cast hfl_div) hih_div
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
  have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h1_sub : 1 - 1 / ((k : ℝ) - 1) ≤ 1 - 1 / hSeq q (m / q + 1) := by gcongr; linarith
  have hmul_ge : ((k : ℝ) + 2) * (1 - 1 / ((k : ℝ) - 1)) + 1 ≤
      hSeq q m * (1 - 1 / hSeq q (m / q + 1)) + 1 := by
    have h0 : 0 ≤ 1 - 1 / ((k : ℝ) - 1) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    nlinarith
  have halg : (k : ℝ) ≤ ((k : ℝ) + 2) * (1 - 1 / ((k : ℝ) - 1)) + 1 := by
    have hk1_pos : (0 : ℝ) < k - 1 := by linarith
    rw [← sub_nonneg]
    have heq : ((k : ℝ) + 2) * (1 - 1 / ((k : ℝ) - 1)) + 1 - k = (2 * k - 5) / (k - 1) := by
      field_simp; ring
    rw [heq]
    exact div_nonneg (by linarith) hk1_pos.le
  linarith

private lemma lemma5_1_case_dvd_not_sq {q m k : ℕ} (hq : 3 ≤ q) (hk3 : 3 ≤ k)
    (hdvd : q ∣ m) (hdvd2 : ¬ q ^ 2 ∣ m) (hlt_pow : q ^ k < m) (hk_hi : m < q ^ (k + 1))
    (hih_m : ((Nat.floor (Real.log (m : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤ hSeq q m)
    (hih_div : ((Nat.floor (Real.log ((m / q : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
      hSeq q (m / q)) :
    (k : ℝ) ≤ hSeq q m * (1 - 1 / hSeq q (m / q + 1)) + 1 := by
  have hq2 : 2 ≤ q := by omega
  have hnd_div : ¬ q ∣ m / q := by
    intro hd
    rcases hdvd with ⟨r, rfl⟩
    rw [Nat.mul_div_right _ (by omega)] at hd
    rcases hd with ⟨s, rfl⟩
    exact hdvd2 ⟨s, by ring⟩
  have hqm_div : q ≤ m / q := by
    have hq2_le : q ^ 2 ≤ m := by
      have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk3
      have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    rw [Nat.le_div_iff_mul_le (by omega), ← sq]
    exact hq2_le
  have hs_div : hSeq q (m / q + 1) = hSeq q (m / q) + 1 := by
    rw [hSeq_succ_of_le hq2 hqm_div, ite_eq_right hnd_div]
  have hfl_div : Nat.floor (Real.log ((m / q : ℕ) : ℝ) / Real.log (q : ℝ)) = k - 1 := by
    rcases hdvd with ⟨r, rfl⟩
    rw [Nat.mul_div_right _ (by omega)]
    have hlo : q ^ (k - 1) ≤ r := by
      have h1 : q * q ^ (k - 1) < q * r := by
        calc q * q ^ (k - 1) = q ^ ((k - 1) + 1) := (pow_succ' q _).symm
          _ = q ^ k := by rw [Nat.sub_add_cancel (by omega)]
          _ < q * r := hlt_pow
      exact (lt_of_mul_lt_mul_left h1 (by omega)).le
    have hhi : r < q ^ k := by
      have h1 : q * r < q * q ^ k := by simpa [pow_succ'] using hk_hi
      exact lt_of_mul_lt_mul_left h1 (by omega)
    exact floor_log_div_eq hq2 hlo (by rwa [Nat.sub_add_cancel (by omega)])
  rw [hfl_div] at hih_div
  have hk_div_R : (k : ℝ) ≤ hSeq q (m / q + 1) := by
    rw [hs_div]
    have h1 : ((k - 1 : ℕ) : ℝ) ≤ hSeq q (m / q) := hih_div
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    linarith
  rw [floor_log_div_eq hq2 hlt_pow.le hk_hi] at hih_m
  have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h1_sub : 1 - 1 / (k : ℝ) ≤ 1 - 1 / hSeq q (m / q + 1) := by gcongr
  have hmul_ge : (k : ℝ) * (1 - 1 / (k : ℝ)) + 1 ≤
      hSeq q m * (1 - 1 / hSeq q (m / q + 1)) + 1 := by
    have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    nlinarith
  have halg : (k : ℝ) * (1 - 1 / (k : ℝ)) + 1 = (k : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- For any integer $q \ge 3$ and any $n \ge 1$,
$$h_q(n) \ge \left\lfloor \frac{\log n}{\log q} \right\rfloor.$$ -/
theorem lemma5_1 {q : ℕ} (hq : 3 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.floor (Real.log (n : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤ hSeq q n := by
  have hq2 : 2 ≤ q := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt3 : n < q ^ 3
    · obtain ⟨k, hk_lo, hk_hi⟩ := exists_pow_interval hq2 hn
      rw [floor_log_div_eq hq2 hk_lo hk_hi]
      have hk2 : k ≤ 2 := by
        by_contra hk3
        have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rcases eq_or_ne n 1 with rfl | hn2
      · have hk0 : k = 0 := by
          by_contra hk_ne
          have : q ≤ q ^ k := Nat.le_self_pow hk_ne q
          omega
        rw [hk0, Nat.cast_zero]
        linarith [hSeq_ge_one hq2 (le_rfl : 1 ≤ 1)]
      · have h2 : 2 ≤ n := by omega
        have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
        exact hkR.trans (hSeq_ge_two hq2 h2)
    · push Not at hlt3
      rcases eq_or_ne n (q ^ 3) with rfl | hne3
      · have hq3_2 : 1 ≤ q ^ 3 - 2 := by
          have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
          omega
        exact lemma5_1_case_q3 hq (ih (q ^ 3 - 2) (by omega) hq3_2)
      · have hgt3 : q ^ 3 < n := lt_of_le_of_ne hlt3 hne3.symm
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hqm : q ≤ m := by
          have : q < q ^ 3 := by
            calc q = q ^ 1 := (pow_one q).symm
              _ < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
          omega
        have hm1 : 1 ≤ m := by omega
        rw [hSeq_succ_of_le hq2 hqm]
        by_cases hdvd : q ∣ m
        · rw [ite_eq_left hdvd]
          obtain ⟨k, hk_lo, hk_hi⟩ := exists_pow_interval hq2 hm1
          have hk3 : 3 ≤ k := by
            by_contra hk2
            have hle : q ^ (k + 1) ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          by_cases hpow : m = q ^ k
          · subst hpow
            have hq_k2 : 1 ≤ q ^ k - 2 := by
              have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
              have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk3
              omega
            have hdiv_lt : q ^ k / q + 1 < q ^ k + 1 := by
              have : q ^ k / q < q ^ k := Nat.div_lt_self (Nat.pow_pos (by omega)) hq2
              omega
            exact lemma5_1_case_pow hq hk3 (ih (q ^ k - 2) (by omega) hq_k2)
              (ih (q ^ k / q + 1) hdiv_lt (Nat.le_add_left 1 _))
          · have hlt_pow : q ^ k < m := lt_of_le_of_ne hk_lo (Ne.symm hpow)
            have hm_le_sub : m ≤ q ^ (k + 1) - q := by
              rcases hdvd with ⟨r, rfl⟩
              have h1 : q * r < q * q ^ k := by simpa [pow_succ'] using hk_hi
              have h2 : r < q ^ k := lt_of_mul_lt_mul_left h1 (by omega)
              have h3 : q * r ≤ q * (q ^ k - 1) := Nat.mul_le_mul_left q (by omega)
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ'] at h3
              exact h3
            have hfl_succ : Nat.floor (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) = k :=
              floor_log_div_eq hq2 (by omega) (by omega : m + 1 < q ^ (k + 1))
            rw [hfl_succ]
            by_cases hdvd2 : q ^ 2 ∣ m
            · have hm2_pos : 1 ≤ m - 2 := by
                have : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
                have : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk3
                omega
              have hdiv_lt : m / q + 1 < m + 1 := by
                have : m / q < m := Nat.div_lt_self (by omega) hq2
                omega
              exact lemma5_1_case_dvd_sq hq hk3 hdvd hdvd2 hlt_pow hk_hi
                (ih (m - 2) (by omega) hm2_pos)
                (ih (m / q + 1) hdiv_lt (Nat.le_add_left 1 _))
            · have hdiv_pos : 1 ≤ m / q := by
                rw [Nat.le_div_iff_mul_le (by omega), one_mul]
                exact hqm
              exact lemma5_1_case_dvd_not_sq hq hk3 hdvd hdvd2 hlt_pow hk_hi
                (ih m (Nat.lt_succ_self m) hm1)
                (ih (m / q) (lt_trans (Nat.div_lt_self hm1 hq2) (Nat.lt_succ_self m)) hdiv_pos)
        · rw [ite_eq_right hdvd]
          have hih_m := ih m (Nat.lt_succ_self m) hm1
          have hfl_step : Nat.floor (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) ≤
              Nat.floor (Real.log (m : ℝ) / Real.log (q : ℝ)) + 1 := by
            obtain ⟨k, hk_lo, hk_hi⟩ := exists_pow_interval hq2 hm1
            rw [floor_log_div_eq hq2 hk_lo hk_hi]
            have hle_mul : m + 1 < q ^ (k + 2) := by
              have h1 : q ^ (k + 1) * 2 ≤ q ^ (k + 1) * q := Nat.mul_le_mul_left _ (by omega)
              have h2 : q ^ (k + 1) * q = q ^ (k + 2) := by ring
              have h3 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
              omega
            by_cases hlt' : m + 1 < q ^ (k + 1)
            · rw [floor_log_div_eq hq2 (hk_lo.trans (Nat.le_succ m)) hlt']
              omega
            · push Not at hlt'
              rw [floor_log_div_eq hq2 hlt' hle_mul]
          have hfl_R : ((Nat.floor (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) ≤
              ((Nat.floor (Real.log (m : ℝ) / Real.log (q : ℝ)) : ℕ) : ℝ) + 1 := by
            exact_mod_cast hfl_step
          linarith

private lemma hSeq_two_three_clauses :
    ∀ k : ℕ, 2 ≤ k →
      (∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → (k : ℝ) ≤ hSeq 2 n) ∧
        ((k : ℝ) + 1 ≤ hSeq 2 (2 ^ k)) ∧
        ((k : ℝ) + 1 ≤ hSeq 2 (2 ^ (k + 1) - 1)) := by
  have h2 : hSeq 2 2 = 2 := hSeq_of_le (by decide) le_rfl
  have h3 : hSeq 2 3 = 2 := by
    rw [hSeq_succ_of_le (by decide) le_rfl, ite_eq_left (by decide : 2 ∣ 2),
      Nat.div_self (by decide : 0 < 2), h2]
    norm_num
  have h4 : hSeq 2 4 = 3 := by
    rw [hSeq_succ_of_le (by decide) (by decide : 2 ≤ 3), ite_eq_right (by decide : ¬ 2 ∣ 3), h3]
    norm_num
  have h5 : hSeq 2 5 = 5 / 2 := by
    rw [hSeq_succ_of_le (by decide) (by decide : 2 ≤ 4), ite_eq_left (by decide : 2 ∣ 4),
      show 4 / 2 + 1 = 3 by decide, h4, h3]
    norm_num
  have h6 : hSeq 2 6 = 7 / 2 := by
    rw [hSeq_succ_of_le (by decide) (by decide : 2 ≤ 5), ite_eq_right (by decide : ¬ 2 ∣ 5), h5]
    norm_num
  have h7 : hSeq 2 7 = 10 / 3 := by
    rw [hSeq_succ_of_le (by decide) (by decide : 2 ≤ 6), ite_eq_left (by decide : 2 ∣ 6),
      show 6 / 2 + 1 = 4 by decide, h6, h4]
    norm_num
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun n hn1 hn2 ↦ ?_, ?_, ?_⟩
    · have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [h4, h5, h6, h7]
    · norm_num [h4]
    · norm_num [h7]
  | succ k hk ih =>
    rcases ih with ⟨ih_all, ih_pow, ih_pred⟩
    have hpow_succ : (k : ℝ) + 2 ≤ hSeq 2 (2 ^ (k + 1)) := by
      have hsub : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      have hle2 : 2 ≤ 2 ^ (k + 1) - 1 := by
        have : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hnd : ¬ 2 ∣ 2 ^ (k + 1) - 1 := by
        have hdvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
        intro h
        have : 2 ∣ 1 := (Nat.dvd_sub_iff_right (by omega) hdvd).mp h
        omega
      conv_rhs => rw [hsub, hSeq_succ_of_le (by decide) hle2, ite_eq_right hnd]
      linarith
    have hall_succ : ∀ n : ℕ, 2 ^ (k + 1) ≤ n → n < 2 ^ (k + 2) → (k : ℝ) + 1 ≤ hSeq 2 n := by
      intro n hn1 hn2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn1
      subst hd
      have hbound : d < 2 ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by ring, pow_succ] at hn2
        omega
      clear hn1 hn2
      induction d using Nat.strong_induction_on with
      | ind d ih_d =>
        cases d with
        | zero => rw [add_zero]; linarith
        | succ d =>
          have hlt_d : d < 2 ^ (k + 1) := by omega
          have ih_prev := ih_d d (Nat.lt_succ_self d) hlt_d
          have hle2 : 2 ≤ 2 ^ (k + 1) + d := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k + 1)
            omega
          rw [← add_assoc, hSeq_succ_of_le (by decide) hle2]
          split_ifs with hdvd
          · have hge_k2 : (k : ℝ) + 2 ≤ hSeq 2 (2 ^ (k + 1) + d) := by
              rcases eq_or_ne d 0 with rfl | hd0
              · rw [add_zero]; exact hpow_succ
              · have ih_prev2 := ih_d (d - 1) (by omega) (by omega)
                have hle_prev : 2 ≤ 2 ^ (k + 1) + (d - 1) := by omega
                have hnd_prev : ¬ 2 ∣ 2 ^ (k + 1) + (d - 1) := by omega
                have hstep : hSeq 2 (2 ^ (k + 1) + d) =
                    hSeq 2 (2 ^ (k + 1) + (d - 1)) + 1 := by
                  have heq : 2 ^ (k + 1) + d = (2 ^ (k + 1) + (d - 1)) + 1 := by omega
                  conv_lhs => rw [heq, hSeq_succ_of_le (by decide) hle_prev, ite_eq_right hnd_prev]
                linarith
            have hdiv_ge : (k : ℝ) ≤ hSeq 2 ((2 ^ (k + 1) + d) / 2 + 1) := by
              have hlo : 2 ^ k ≤ (2 ^ (k + 1) + d) / 2 + 1 := by rw [pow_succ]; omega
              have hhi : (2 ^ (k + 1) + d) / 2 + 1 ≤ 2 ^ (k + 1) := by
                rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ]; ring] at hbound ⊢
                omega
              rcases eq_or_lt_of_le hhi with heq | hlt
              · rw [heq]; linarith
              · exact ih_all _ hlo hlt
            have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
            have h1_sub : 1 - 1 / (k : ℝ) ≤ 1 - 1 / hSeq 2 ((2 ^ (k + 1) + d) / 2 + 1) := by
              gcongr
            have hmul_ge : ((k : ℝ) + 2) * (1 - 1 / (k : ℝ)) + 1 ≤
                hSeq 2 (2 ^ (k + 1) + d) * (1 - 1 / hSeq 2 ((2 ^ (k + 1) + d) / 2 + 1)) + 1 := by
              have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
                rw [sub_nonneg, div_le_one (by linarith)]
                linarith
              nlinarith
            have halg : (k : ℝ) + 1 ≤ ((k : ℝ) + 2) * (1 - 1 / (k : ℝ)) + 1 := by
              have hk0 : (0 : ℝ) < k := by linarith
              rw [← sub_nonneg]
              have heq : ((k : ℝ) + 2) * (1 - 1 / (k : ℝ)) + 1 - ((k : ℝ) + 1) =
                  (k - 2) / k := by field_simp; ring
              rw [heq]
              exact div_nonneg (by linarith) hk0.le
            linarith
          · linarith
    refine ⟨?_, ?_, ?_⟩
    · intro n hn1 hn2
      push_cast
      rw [show k + 1 + 1 = k + 2 by ring] at hn2
      exact hall_succ n hn1 hn2
    · push_cast; linarith
    · push_cast
      rw [show k + 1 + 1 = k + 2 by ring]
      have h8 : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsub1 : 2 ^ (k + 2) - 1 = (2 ^ (k + 2) - 2) + 1 := by omega
      have hle2 : 2 ≤ 2 ^ (k + 2) - 2 := by omega
      have hdvd : 2 ∣ 2 ^ (k + 2) - 2 := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      have hdiv_eq : (2 ^ (k + 2) - 2) / 2 + 1 = 2 ^ (k + 1) := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        omega
      have hge_k2 : (k : ℝ) + 2 ≤ hSeq 2 (2 ^ (k + 2) - 2) := by
        have hsub2 : 2 ^ (k + 2) - 2 = (2 ^ (k + 2) - 3) + 1 := by omega
        have hle3 : 2 ≤ 2 ^ (k + 2) - 3 := by omega
        have hnd3 : ¬ 2 ∣ 2 ^ (k + 2) - 3 := by
          have : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
          omega
        have hall3 : ((k : ℝ) + 1) ≤ hSeq 2 (2 ^ (k + 2) - 3) := by
          apply hall_succ
          · have : 2 ^ (k + 1) * 2 = 2 ^ (k + 2) := by ring
            have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · omega
        conv_rhs => rw [hsub2, hSeq_succ_of_le (by decide) hle3, ite_eq_right hnd3]
        linarith
      conv_rhs => rw [hsub1, hSeq_succ_of_le (by decide) hle2, ite_eq_left hdvd, hdiv_eq]
      have h1_sub : 1 - 1 / ((k : ℝ) + 2) ≤ 1 - 1 / hSeq 2 (2 ^ (k + 1)) := by gcongr
      have hmul_ge : ((k : ℝ) + 2) * (1 - 1 / ((k : ℝ) + 2)) + 1 ≤
          hSeq 2 (2 ^ (k + 2) - 2) * (1 - 1 / hSeq 2 (2 ^ (k + 1))) + 1 := by
        have h0 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
          have : (0 : ℝ) ≤ k := by positivity
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        nlinarith
      have halg : ((k : ℝ) + 2) * (1 - 1 / ((k : ℝ) + 2)) + 1 = (k : ℝ) + 2 := by
        have hk2_pos : (0 : ℝ) < k + 2 := by positivity
        field_simp
        ring
      linarith

/-- Lower bound on `hSeq m n` for all $m \ge 2$ and $n \ge 1$:
$h_m(n) \ge \lfloor \log n / \log m \rfloor$. -/
theorem hSeq_ge_floor_log {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.floor (Real.log (n : ℝ) / Real.log (m : ℝ)) : ℕ) : ℝ) ≤ hSeq m n := by
  by_cases hm3 : 3 ≤ m
  · exact lemma5_1 hm3 hn
  · obtain rfl : m = 2 := by omega
    obtain ⟨k, hk_lo, hk_hi⟩ := exists_pow_interval (by decide : 2 ≤ 2) hn
    rw [floor_log_div_eq (by decide : 2 ≤ 2) hk_lo hk_hi]
    by_cases hk2 : 2 ≤ k
    · exact (hSeq_two_three_clauses k hk2).1 n hk_lo hk_hi
    · have hk_le1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      exact hk_le1.trans (hSeq_ge_one (by decide : 2 ≤ 2) hn)

end Papers.arxiv_2503_11676
