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

public import Papers.arxiv_2503_11676.MAryPartitions
public import Papers.arxiv_2503_11676.Parity
public import Papers.arxiv_2503_11676.RatioBound

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Ratio Limit for $f_{2,q}(n)$ and $m$-ary Partitions

This module formalizes the second half of Section 5 and the $m$-ary partition ratio-limit corollary
from Ding, Liu, and Wang, *Note on a theorem of Birch--Erdős and $m$-ary partitions*
(`arXiv:2503.11676v3`):

* Inductive comparison `lemma5_2`: $g(n) \ge h(n)\, g(\lceil n / q \rceil)$ for odd $q > 2$ and
  $n \ge 1$.
* Consecutive-term ratio limit `theorem4`: $\lim_{n \to \infty} f_{2,q}(n + 1) / f_{2,q}(n) = 1$
  for odd $q > 2$.
* General $m$-ary partition ratio limit `corollary8`:
  $\lim_{n \to \infty} b_m(n + 1) / b_m(n) = 1$ for every integer $m \ge 2$.

## Main declarations

* `Papers.«arxiv-2503.11676».lemma5_2`
* `Papers.«arxiv-2503.11676».theorem4`
* `Papers.«arxiv-2503.11676».corollary8`

## Source correspondence

* `\label{lemma5}`: `lemma5_2`.
* `\label{thm4}`: `theorem4`.
* `\label{cor8}`: `corollary8`.
-/

public section

namespace Papers.arxiv_2503_11676

/-! ### 1. Abstract Mahler-Recurrence Ratio-Limit Machinery -/

private noncomputable def genG (F : ℕ → ℕ) (m n : ℕ) : ℕ :=
  if n = 0 then 0 else F (m * n - 1)

private lemma genG_of_pos (F : ℕ → ℕ) {m n : ℕ} (hn : 1 ≤ n) :
    genG F m n = F (m * n - 1) :=
  ite_eq_right (by omega)

private lemma genG_block (F : ℕ → ℕ) {m : ℕ}
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0)
    {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    F (m * n - r) = genG F m n := by
  rw [genG_of_pos F hn]
  have hle : m * n - r ≤ m * n - 1 := by omega
  have hge : m * (n - 1) ≤ m * n - r := by
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  have h1 : ∀ k, m * (n - 1) ≤ k → k < m * n - 1 → F (k + 1) = F k := by
    intro k hk1 hk2
    have hnd : ¬ m ∣ k + 1 := by
      rintro ⟨t, ht⟩
      have ht1 : n - 1 < t := Nat.lt_of_mul_lt_mul_left (by omega : m * (n - 1) < m * t)
      have ht2 : t < n := Nat.lt_of_mul_lt_mul_left (by omega : m * t < m * n)
      omega
    rw [hrec k, ite_eq_right hnd, add_zero]
  have hconst : ∀ k, m * (n - 1) ≤ k → k ≤ m * n - 1 → F k = F (m * n - 1) := by
    intro k _ hk2
    have hdiff : ∀ d, k + d ≤ m * n - 1 → F (k + d) = F k := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih => rw [← add_assoc, h1 (k + d) (by omega) (by omega), ih (by omega)]
    have h := hdiff (m * n - 1 - k) (by omega)
    rw [Nat.add_sub_cancel' hk2] at h
    exact h.symm
  exact hconst (m * n - r) hge hle

private lemma F_eq_genG (F : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0)
    (k : ℕ) :
    F k = genG F m (k / m + 1) := by
  have hmod : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hlt : k % m < m := Nat.mod_lt k (by omega)
  have heq_add : m * (k / m + 1) - (m - k % m) = m * (k / m) + k % m := by
    rw [mul_add, mul_one, Nat.add_sub_assoc (by omega)]
    congr 1
    omega
  have hk_eq : k = m * (k / m + 1) - (m - k % m) := hmod.trans heq_add.symm
  have hr1 : 1 ≤ m - k % m := by omega
  have hrm : m - k % m ≤ m := by omega
  conv_lhs => rw [hk_eq]
  exact genG_block F hrec (Nat.le_add_left 1 (k / m)) hr1 hrm

private lemma genG_succ (F : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) (h0 : F 0 = 1)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0)
    (n : ℕ) :
    genG F m (n + 1) = genG F m n + genG F m (n / m + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [genG_of_pos F le_rfl, mul_one]
    have h0' : genG F m 0 = 0 := ite_eq_left rfl
    rw [h0', zero_add, Nat.zero_div, zero_add]
    have h1 := F_eq_genG F hm hrec 0
    rw [h0, Nat.zero_div, zero_add] at h1
    have h2 := F_eq_genG F hm hrec (m - 1)
    rw [Nat.div_eq_of_lt (by omega)] at h2
    rw [h2, ← h1]
  · rw [genG_of_pos F (by omega), genG_of_pos F (Nat.one_le_iff_ne_zero.mpr hn0)]
    have h1 : m * (n + 1) - 1 = m * n + (m - 1) := by rw [mul_add, mul_one]; omega
    have h2 : F (m * n + (m - 1)) = F (m * n) := by
      have hsub : m * n = m * (n + 1) - m := by rw [mul_add, mul_one]; omega
      have heq1 := genG_block F hrec (by omega : 1 ≤ n + 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ m)
      have heq2 := genG_block F hrec (by omega : 1 ≤ n + 1) (by omega : 1 ≤ m) le_rfl
      rw [h1] at heq1
      rw [← hsub] at heq2
      exact heq1.trans heq2.symm
    rw [h1, h2]
    have hmn1 : m * n = (m * n - 1) + 1 := by
      have : 1 ≤ m * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn0)
      omega
    rw [hmn1, hrec (m * n - 1),
      ite_eq_left (by rw [← hmn1]; exact dvd_mul_right m n)]
    rw [← hmn1, Nat.mul_div_right _ (by omega), F_eq_genG F hm hrec n]

private lemma genG_eq_self_of_le (F : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) (h0 : F 0 = 1)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0)
    {n : ℕ} (hn : n ≤ m) :
    genG F m n = n := by
  induction n with
  | zero => exact ite_eq_left rfl
  | succ n ih =>
    rw [genG_succ F hm h0 hrec n, ih (by omega), Nat.div_eq_of_lt (by omega)]
    have h1 : genG F m 1 = 1 := by
      have ha := F_eq_genG F hm hrec 0
      rw [h0, Nat.zero_div, zero_add] at ha
      exact ha.symm
    rw [h1]

private lemma genG_ge_hSeq_mul (F : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) (h0 : F 0 = 1)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0) :
    ∀ {n : ℕ}, 1 ≤ n →
      hSeq m n * (genG F m ((n - 1) / m + 1) : ℝ) ≤ (genG F m n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hnm : n ≤ m
    · have hdiv : (n - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, zero_add, genG_eq_self_of_le F hm h0 hrec (by omega : 1 ≤ m),
        genG_eq_self_of_le F hm h0 hrec hnm, hSeq_of_le hn1 hnm]
      norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hmk : m ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hsucc_div : (k + 1 - 1) / m + 1 = k / m + 1 := by simp
      rw [hsucc_div, hSeq_succ_of_le hm hmk]
      have hgen_succ : (genG F m (k + 1) : ℝ) =
          (genG F m k : ℝ) + (genG F m (k / m + 1) : ℝ) := by
        exact_mod_cast genG_succ F hm h0 hrec k
      by_cases hdvd : m ∣ k
      · rw [ite_eq_left hdvd]
        rcases hdvd with ⟨r, hr⟩
        have hr1 : 1 ≤ r := by
          rcases eq_or_ne r 0 with rfl | hr0
          · simp at hr; omega
          · omega
        have hdiv_eq : k / m = r := by rw [hr, Nat.mul_div_right _ (by omega)]
        have hdiv_pred : (k - 1) / m + 1 = r := by
          have h1 : k - 1 = m * (r - 1) + (m - 1) := by
            rw [hr, Nat.mul_sub_left_distrib, mul_one]; omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          omega
        have ih_k := ih k (Nat.lt_succ_self k) hk1
        rw [hdiv_pred] at ih_k
        have hr1_lt : r + 1 < k + 1 := by
          have : r < m * r := by nlinarith
          omega
        have ih_r1 := ih (r + 1) hr1_lt (by omega)
        have hdiv_r : (r + 1 - 1) / m + 1 = r / m + 1 := by simp
        rw [hdiv_r] at ih_r1
        have hr_succ : (genG F m r : ℝ) =
            (genG F m (r + 1) : ℝ) - (genG F m (r / m + 1) : ℝ) := by
          have := genG_succ F hm h0 hrec r
          have hcast : (genG F m (r + 1) : ℝ) =
              (genG F m r : ℝ) + (genG F m (r / m + 1) : ℝ) := by exact_mod_cast this
          linarith
        have hhk_pos : 0 ≤ hSeq m k := by linarith [hSeq_ge_one hm hk1]
        have hhr1_pos : 0 < hSeq m (r + 1) := by linarith [hSeq_ge_one hm (by omega : 1 ≤ r + 1)]
        have h1 : (genG F m (r / m + 1) : ℝ) ≤ (genG F m (r + 1) : ℝ) / hSeq m (r + 1) :=
          (le_div_iff₀' hhr1_pos).mpr ih_r1
        rw [hdiv_eq]
        calc (hSeq m k * (1 - 1 / hSeq m (r + 1)) + 1) * (genG F m (r + 1) : ℝ)
            = (hSeq m k + 1) * (genG F m (r + 1) : ℝ) -
                hSeq m k * ((genG F m (r + 1) : ℝ) / hSeq m (r + 1)) := by ring
          _ ≤ (hSeq m k + 1) * (genG F m (r + 1) : ℝ) -
                hSeq m k * (genG F m (r / m + 1) : ℝ) := by gcongr
          _ = hSeq m k * (genG F m r : ℝ) + (genG F m (r + 1) : ℝ) := by rw [hr_succ]; ring
          _ ≤ (genG F m k : ℝ) + (genG F m (r + 1) : ℝ) := by gcongr
          _ = (genG F m (k + 1) : ℝ) := by rw [← hdiv_eq, ← hgen_succ]
      · rw [ite_eq_right hdvd]
        have hdiv_eq : (k - 1) / m = k / m := by
          have hmod_pos : 1 ≤ k % m :=
            Nat.pos_of_ne_zero fun h0' ↦ hdvd (Nat.dvd_of_mod_eq_zero h0')
          have hmod_lt : k % m < m := Nat.mod_lt k (by omega : 0 < m)
          have hk_eq : k - 1 = m * (k / m) + (k % m - 1) := by
            have := Nat.div_add_mod k m
            omega
          rw [hk_eq, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega : k % m - 1 < m), add_zero]
        have ih_k := ih k (Nat.lt_succ_self k) hk1
        rw [hdiv_eq] at ih_k
        calc (hSeq m k + 1) * (genG F m (k / m + 1) : ℝ)
            = hSeq m k * (genG F m (k / m + 1) : ℝ) + (genG F m (k / m + 1) : ℝ) := by ring
          _ ≤ (genG F m k : ℝ) + (genG F m (k / m + 1) : ℝ) := by gcongr
          _ = (genG F m (k + 1) : ℝ) := hgen_succ.symm

private lemma F_pos_of_rec (F : ℕ → ℕ) {m : ℕ} (h0 : F 0 = 1)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0)
    (n : ℕ) : 1 ≤ F n := by
  induction n with
  | zero => omega
  | succ n ih => rw [hrec n]; split_ifs <;> omega

private lemma ratio_limit_gen (F : ℕ → ℕ) {m : ℕ} (hm : 2 ≤ m) (h0 : F 0 = 1)
    (hrec : ∀ n : ℕ, F (n + 1) = F n + if m ∣ n + 1 then F ((n + 1) / m) else 0) :
    Filter.Tendsto (fun n : ℕ ↦ (F (n + 1) : ℝ) / (F n : ℝ)) Filter.atTop (nhds 1) := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hmR
  have hfloor_tendsto : Filter.Tendsto
      (fun k : ℕ ↦
        (1 : ℝ) / ((Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨m ^ (K + 1), fun k hk ↦ ?_⟩
    have hfl : K + 1 ≤ Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) := by
      have hpos : (0 : ℝ) < m ^ (K + 1) := by positivity
      have hle : (m : ℝ) ^ (K + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (le_trans hk (Nat.le_succ k))
      have hlog_le : ((K + 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log hpos hle
      have hdiv : ((K + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ) :=
        (le_div_iff₀ hlogm).mpr hlog_le
      exact Nat.le_floor hdiv
    have hfl_pos :
        (0 : ℝ) < (Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) := by
      exact_mod_cast (by omega : 0 < Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)))
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hfl_pos), div_lt_iff₀ hfl_pos]
    have hK_lt : 1 < ε * (K : ℝ) := by
      have h' := (div_lt_iff₀ hε).mp hK
      linarith
    have hK_le : (K : ℝ) ≤ (Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) := by
      exact_mod_cast (by omega : K ≤ Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)))
    nlinarith
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ (F n : ℝ) / (F (n + 1) : ℝ))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hfloor_tendsto
    obtain ⟨K₀, hK₀⟩ := hfloor_tendsto ε hε
    refine ⟨m * (max K₀ m) + m, fun n hn ↦ ?_⟩
    by_cases hdvd : m ∣ n + 1
    · rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk
        · omega
      have hmax_le : max K₀ m ≤ k := by
        have : m * (max K₀ m) ≤ m * k := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hK₀k : K₀ ≤ k := (le_max_left K₀ m).trans hmax_le
      have hmk : m ≤ k := (le_max_right K₀ m).trans hmax_le
      have hFn : F n = genG F m k := by
        rw [show n = m * k - 1 by omega, genG_of_pos F hk1]
      have hFn1 : F (n + 1) = genG F m (k + 1) := by
        have h := F_eq_genG F hm hrec (m * k)
        rw [Nat.mul_div_right _ (by omega)] at h
        rw [hk, h]
      have hsucc : (genG F m k : ℝ) =
          (genG F m (k + 1) : ℝ) - (genG F m (k / m + 1) : ℝ) := by
        have : genG F m (k + 1) = genG F m k + genG F m (k / m + 1) := genG_succ F hm h0 hrec k
        have hcast : (genG F m (k + 1) : ℝ) =
            (genG F m k : ℝ) + (genG F m (k / m + 1) : ℝ) := by exact_mod_cast this
        linarith
      have hge := genG_ge_hSeq_mul F hm h0 hrec (n := k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at hge
      have hfl := hSeq_ge_floor_log hm (n := k + 1) (by omega)
      have hgen_pos : (0 : ℝ) < genG F m (k + 1) := by
        rw [← hFn1]
        exact_mod_cast F_pos_of_rec F h0 hrec (n + 1)
      have hgen_div_nonneg : (0 : ℝ) ≤ genG F m (k / m + 1) := Nat.cast_nonneg _
      have hfl_pos : (0 : ℝ) < hSeq m (k + 1) := by
        linarith [hSeq_ge_one hm (by omega : 1 ≤ k + 1)]
      have hbound : (genG F m (k / m + 1) : ℝ) / (genG F m (k + 1) : ℝ) ≤
          1 / ((Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) : ℝ) := by
        have hfl_ge1 : 1 ≤ Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) := by
          apply Nat.le_floor
          rw [Nat.cast_one, le_div_iff₀ hlogm, one_mul]
          exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m ≤ k + 1))
        have hfl_pos' :
            (0 : ℝ) < (Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) := by
          exact_mod_cast hfl_ge1
        have h1 : (genG F m (k / m + 1) : ℝ) / (genG F m (k + 1) : ℝ) ≤ 1 / hSeq m (k + 1) := by
          rw [div_le_div_iff₀ hgen_pos hfl_pos, one_mul]
          linarith
        have h2 : 1 / hSeq m (k + 1) ≤
            1 / ((Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) : ℝ) := by
          rw [one_div_le_one_div hfl_pos hfl_pos']
          exact hfl
        exact h1.trans h2
      have hdist := hK₀ k hK₀k
      rw [Real.dist_eq, sub_zero] at hdist
      have hnonneg : 0 ≤ (genG F m (k / m + 1) : ℝ) / (genG F m (k + 1) : ℝ) :=
        div_nonneg hgen_div_nonneg hgen_pos.le
      have hlt_eps : (genG F m (k / m + 1) : ℝ) / (genG F m (k + 1) : ℝ) < ε := by
        have habs :
            |1 / ((Nat.floor (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (m : ℝ)) : ℕ) : ℝ)| < ε :=
          hdist
        exact lt_of_le_of_lt hbound (lt_of_le_of_lt (le_abs_self _) habs)
      rw [hFn, hFn1, hsucc, Real.dist_eq]
      have heq : ((genG F m (k + 1) : ℝ) - (genG F m (k / m + 1) : ℝ)) /
          (genG F m (k + 1) : ℝ) - 1 =
          -((genG F m (k / m + 1) : ℝ) / (genG F m (k + 1) : ℝ)) := by
        field_simp [hgen_pos.ne']
        ring
      rw [heq, abs_neg, abs_of_nonneg hnonneg]
      exact hlt_eps
    · have hFn1 : F (n + 1) = F n := by rw [hrec n, ite_eq_right hdvd, add_zero]
      have hF_pos : (F n : ℝ) ≠ 0 := by
        exact_mod_cast (by have := F_pos_of_rec F h0 hrec n; omega)
      rw [hFn1, div_self hF_pos, dist_self]
      exact hε
  have hinv := Filter.Tendsto.inv₀ hinv_tendsto (by norm_num)
  simp only [inv_div, inv_one] at hinv
  exact hinv

/-! ### 2. Ratio-Limit Theorems for $f_{2,q}(n)$ and $b_m(n)$ -/

/-- For any odd integer $q > 2$ and any $n \ge 1$,
$$g(n) \ge h_q(n)\, g\big(\lceil n / q \rceil\big).$$ -/
theorem lemma5_2 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) {n : ℕ} (hn : 1 ≤ n) :
    hSeq q n * (gSeq q ⌈(n : ℝ) / q⌉₊ : ℝ) ≤ (gSeq q n : ℝ) := by
  have hm : 2 ≤ q := by omega
  have h0 : expRepCount 2 q 0 = 1 := expRepCount_zero (by decide) (by omega)
  have hrec : ∀ k, expRepCount 2 q (k + 1) =
      expRepCount 2 q k + if q ∣ k + 1 then expRepCount 2 q ((k + 1) / q) else 0 := by
    intro k
    rw [theorem2 hq hq_odd k]
    split_ifs <;> omega
  have hceil : ⌈(n : ℝ) / q⌉₊ = (n - 1) / q + 1 := by
    rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero _)]
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hdiv : q * ((n - 1) / q) + (n - 1) % q = n - 1 := Nat.div_add_mod (n - 1) q
    have hmod : (n - 1) % q < q := Nat.mod_lt (n - 1) (by omega : 0 < q)
    have hdivR : (q : ℝ) * (((n - 1) / q : ℕ) : ℝ) + (((n - 1) % q : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hmodR : (((n - 1) % q : ℕ) : ℝ) < q := by exact_mod_cast hmod
    have hnat_ub : n ≤ ((n - 1) / q + 1) * q := by
      rw [add_mul, one_mul, mul_comm ((n - 1) / q) q]
      omega
    have hreal_ub : (n : ℝ) ≤ ((((n - 1) / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
      exact_mod_cast hnat_ub
    have hnR : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hq1 : (((n - 1) / q + 1 - 1 : ℕ) : ℝ) = ((n - 1) / q : ℕ) := by simp
    rw [hq1, lt_div_iff₀ hqR, div_le_iff₀ hqR]
    constructor
    · nlinarith
    · have hcast1 : (((n - 1) / q + 1 : ℕ) : ℝ) = (((n - 1) / q : ℕ) : ℝ) + 1 := by
        push_cast; rfl
      rw [hcast1]
      exact hreal_ub
  have hg : ∀ k, genG (expRepCount 2 q) q k = gSeq q k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [genG]
    · rw [genG_of_pos _ (Nat.one_le_iff_ne_zero.mpr hk0),
        gSeq_of_pos (Nat.one_le_iff_ne_zero.mpr hk0)]
  rw [hceil, ← hg, ← hg]
  exact genG_ge_hSeq_mul (expRepCount 2 q) hm h0 hrec hn

/-- For any odd integer $q > 2$,
$$\lim_{n \to \infty} \frac{f_{2,q}(n + 1)}{f_{2,q}(n)} = 1.$$ -/
theorem theorem4 {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) :
    Filter.Tendsto (fun n : ℕ ↦ (expRepCount 2 q (n + 1) : ℝ) / (expRepCount 2 q n : ℝ))
      Filter.atTop (nhds 1) := by
  have hm : 2 ≤ q := by omega
  have h0 : expRepCount 2 q 0 = 1 := expRepCount_zero (by decide) (by omega)
  have hrec : ∀ k, expRepCount 2 q (k + 1) =
      expRepCount 2 q k + if q ∣ k + 1 then expRepCount 2 q ((k + 1) / q) else 0 := by
    intro k
    rw [theorem2 hq hq_odd k]
    split_ifs <;> omega
  exact ratio_limit_gen (expRepCount 2 q) hm h0 hrec

/-- For any integer $m \ge 2$, the $m$-ary partition function satisfies
$$\lim_{n \to \infty} \frac{b_m(n + 1)}{b_m(n)} = 1.$$ -/
theorem corollary8 {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ (mAryPartitionCount m (n + 1) : ℝ) / (mAryPartitionCount m n : ℝ))
      Filter.atTop (nhds 1) := by
  refine ratio_limit_gen (mAryPartitionCount m) hm (mAryPartitionCount_zero m) (fun n ↦ ?_)
  rw [mAryPartitionCount_succ hm n]
  split_ifs <;> omega

end Papers.arxiv_2503_11676
