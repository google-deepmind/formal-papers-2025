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

public import Papers.arxiv_2503_11676.IntervalCover

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Birch--Erdős Completeness Theorem

This module proves the Birch--Erdős theorem cited in Section 1 of Ding, Liu, and Wang, *Note on a
theorem of Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`): for any coprime integers
$p, q > 1$, every sufficiently large integer $n$ can be written as a sum of distinct integers of
the form $p^\alpha q^\beta$ ($\alpha, \beta \in \mathbb{N}$), i.e., $f_{p,q}(n) \ge 1$ for all
sufficiently large $n$.

## Main declarations

* `Papers.«arxiv-2503.11676».birch_theorem`: for coprime $p, q > 1$, there exists $N_0 \in
  \mathbb{N}$ such that $f_{p,q}(n) \ge 1$ for all $n \ge N_0$.

## Source correspondence

* Birch--Erdős theorem (Section 1): `birch_theorem`.
-/

public section

namespace Papers.arxiv_2503_11676

open scoped BigOperators

/-! ### 1. Irrationality of $\log q / \log p$ and Dense Dyadic Ratios -/

private lemma irrational_log_div_log {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) :
    Irrational (Real.log (q : ℝ) / Real.log (p : ℝ)) := by
  rw [irrational_iff_ne_rational]
  intro a b hb heq
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  have hb_pos : 0 < b ∨ b < 0 := lt_or_gt_of_ne hb.symm
  have hba : 0 < (a : ℝ) / (b : ℝ) := heq ▸ div_pos hlogq hlogp
  have ha_ne : a ≠ 0 := by
    rintro rfl
    simp at hba
  have hab_sign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
    rcases hb_pos with hb_pos | hb_neg
    · left
      have ha_pos : 0 < (a : ℝ) := by
        have := mul_pos hba (by exact_mod_cast hb_pos : (0 : ℝ) < b)
        rw [div_mul_cancel₀ _ (by exact_mod_cast hb : (b : ℝ) ≠ 0)] at this
        exact this
      exact ⟨by exact_mod_cast ha_pos, hb_pos⟩
    · right
      have ha_neg : (a : ℝ) < 0 := by
        have := mul_neg_of_pos_of_neg hba (by exact_mod_cast hb_neg : (b : ℝ) < 0)
        rw [div_mul_cancel₀ _ (by exact_mod_cast hb : (b : ℝ) ≠ 0)] at this
        exact this
      exact ⟨by exact_mod_cast ha_neg, hb_neg⟩
  let aN : ℕ := a.natAbs
  let bN : ℕ := b.natAbs
  have haN : 1 ≤ aN := Int.natAbs_pos.mpr ha_ne
  have hbN : 1 ≤ bN := Int.natAbs_pos.mpr hb
  have heqN : (aN : ℝ) / (bN : ℝ) = (a : ℝ) / (b : ℝ) := by
    dsimp only [aN, bN]
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    rcases hab_sign with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [abs_of_pos (by exact_mod_cast ha), abs_of_pos (by exact_mod_cast hb')]
    · rw [abs_of_neg (by exact_mod_cast ha), abs_of_neg (by exact_mod_cast hb'), neg_div_neg_eq]
  have hlog_eq : (bN : ℝ) * Real.log (q : ℝ) = (aN : ℝ) * Real.log (p : ℝ) := by
    have hbR : (bN : ℝ) ≠ 0 := by exact_mod_cast (by omega : bN ≠ 0)
    rw [← heqN] at heq
    have hmul : (Real.log (q : ℝ) / Real.log (p : ℝ)) * (bN : ℝ) = (aN : ℝ) := by
      rw [heq, div_mul_cancel₀ _ hbR]
    have hmul2 := congrArg (· * Real.log (p : ℝ)) hmul
    rw [mul_right_comm, div_mul_cancel₀ _ hlogp.ne'] at hmul2
    linarith
  have hpow_real : ((q ^ bN : ℕ) : ℝ) = ((p ^ aN : ℕ) : ℝ) := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    push_cast
    rw [Real.log_pow, Real.log_pow]
    exact hlog_eq
  have hpow_nat : q ^ bN = p ^ aN := by exact_mod_cast hpow_real
  have hp_dvd : p ∣ q ^ bN := by
    rw [hpow_nat]
    exact dvd_pow_self p (by omega)
  have hcop_pow : Nat.Coprime p (q ^ bN) := hcop.pow_right bN
  have hp_dvd1 : p ∣ 1 := hcop_pow.dvd_of_dvd_mul_left (by simpa using hp_dvd)
  have := Nat.le_of_dvd (by decide) hp_dvd1
  omega

private lemma exists_small_step_of_ordered_pair {ξ δ : ℝ} {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂)
    (hdiff_ne_zero : ∀ a b : ℕ, a < b → Int.fract ((a : ℝ) * ξ) ≠ Int.fract ((b : ℝ) * ξ))
    (hclose : |Int.fract ((k₂ : ℝ) * ξ) - Int.fract ((k₁ : ℝ) * ξ)| < δ) :
    ∃ step : ℕ, 1 ≤ step ∧ 0 < Int.fract ((step : ℝ) * ξ) ∧ Int.fract ((step : ℝ) * ξ) < δ := by
  have hne_f := hdiff_ne_zero k₁ k₂ hlt
  have hpos_step : 1 ≤ k₂ - k₁ := by omega
  by_cases hsign : Int.fract ((k₁ : ℝ) * ξ) < Int.fract ((k₂ : ℝ) * ξ)
  · have hf_val : Int.fract (((k₂ - k₁ : ℕ) : ℝ) * ξ) =
        Int.fract ((k₂ : ℝ) * ξ) - Int.fract ((k₁ : ℝ) * ξ) := by
      have h1 : ((k₂ - k₁ : ℕ) : ℝ) * ξ =
          ((⌊(k₂ : ℝ) * ξ⌋ - ⌊(k₁ : ℝ) * ξ⌋ : ℤ) : ℝ) +
            (Int.fract ((k₂ : ℝ) * ξ) - Int.fract ((k₁ : ℝ) * ξ)) := by
        rw [Nat.cast_sub hlt.le]
        simp only [Int.fract, Int.cast_sub]
        ring
      rw [h1, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by
        have := Int.fract_lt_one ((k₂ : ℝ) * ξ)
        have := Int.fract_nonneg ((k₁ : ℝ) * ξ)
        linarith⟩
    refine ⟨k₂ - k₁, hpos_step, ?_, ?_⟩
    · rw [hf_val]; linarith
    · rw [hf_val]; rw [abs_of_pos (by linarith)] at hclose; linarith
  · have hgt_f : Int.fract ((k₂ : ℝ) * ξ) < Int.fract ((k₁ : ℝ) * ξ) := by
      rcases lt_or_gt_of_ne hne_f with h | h
      · exact absurd h hsign
      · exact h
    let eps : ℝ := Int.fract ((k₁ : ℝ) * ξ) - Int.fract ((k₂ : ℝ) * ξ)
    have heps_pos : 0 < eps := by linarith
    have heps_lt : eps < δ := by
      have : |Int.fract ((k₂ : ℝ) * ξ) - Int.fract ((k₁ : ℝ) * ξ)| = eps := by
        rw [abs_of_neg (by linarith)]; dsimp [eps]; ring
      linarith
    let m : ℕ := ⌊1 / eps⌋₊
    have hm1 : 1 ≤ m := by
      rw [Nat.one_le_floor_iff]
      have : eps < 1 := by
        have := Int.fract_lt_one ((k₁ : ℝ) * ξ)
        have := Int.fract_nonneg ((k₂ : ℝ) * ξ)
        linarith
      exact (one_le_div heps_pos).mpr this.le
    have hm_le : (m : ℝ) * eps ≤ 1 :=
      (le_div_iff₀ heps_pos).mp (Nat.floor_le (div_nonneg zero_le_one heps_pos.le))
    have hm_gt : 1 - eps < (m : ℝ) * eps := by
      have := Nat.lt_floor_add_one (1 / eps)
      have hmul := (div_lt_iff₀ heps_pos).mp (by linarith : 1 / eps < (m : ℝ) + 1)
      linarith
    have h1_decomp : ((k₂ - k₁ : ℕ) : ℝ) * ξ =
        (⌊(k₂ : ℝ) * ξ⌋ : ℝ) - (⌊(k₁ : ℝ) * ξ⌋ : ℝ) - 1 + (1 - eps) := by
      rw [Nat.cast_sub hlt.le]
      simp only [eps, Int.fract]
      ring
    have hm_lt_strict : (m : ℝ) * eps < 1 := by
      by_contra heq1
      have hme : (m : ℝ) * eps = 1 := le_antisymm hm_le (by linarith)
      have hf0 := hdiff_ne_zero 0 (m * (k₂ - k₁)) (Nat.mul_pos hm1 hpos_step)
      have hm_rat : ((m * (k₂ - k₁) : ℕ) : ℝ) * ξ =
          ((m * (⌊(k₂ : ℝ) * ξ⌋ - ⌊(k₁ : ℝ) * ξ⌋ - 1) + (m - 1 : ℕ) : ℤ) : ℝ) := by
        push_cast [Nat.cast_sub hm1]
        rw [mul_assoc, h1_decomp]
        linarith
      have hfr : Int.fract (((m * (k₂ - k₁) : ℕ) : ℝ) * ξ) = 0 := by
        rw [hm_rat, Int.fract_intCast]
      rw [hfr] at hf0
      simp at hf0
    have hrem_pos : 0 < 1 - (m : ℝ) * eps := by linarith
    have hm_eps_pos : 0 < (m : ℝ) * eps := mul_pos (by positivity) heps_pos
    have hf_m : Int.fract (((m * (k₂ - k₁) : ℕ) : ℝ) * ξ) = 1 - (m : ℝ) * eps := by
      have h2 : ((m * (k₂ - k₁) : ℕ) : ℝ) * ξ =
          ((m * (⌊(k₂ : ℝ) * ξ⌋ - ⌊(k₁ : ℝ) * ξ⌋ - 1) + ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) +
            (1 - (m : ℝ) * eps) := by
        push_cast [Nat.cast_sub hm1]
        rw [mul_assoc, h1_decomp]
        ring
      rw [h2, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨hrem_pos.le, by linarith⟩
    refine ⟨m * (k₂ - k₁), Nat.mul_pos hm1 hpos_step, ?_, ?_⟩
    · rw [hf_m]; exact hrem_pos
    · rw [hf_m]; linarith

private lemma exists_small_step_of_irrational {ξ : ℝ} (hξ : Irrational ξ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ step : ℕ, 1 ≤ step ∧ 0 < Int.fract ((step : ℝ) * ξ) ∧ Int.fract ((step : ℝ) * ξ) < δ := by
  let N : ℕ := Nat.ceil (1 / δ) + 1
  have hN_lt : 1 / (N : ℝ) < δ := by
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < N := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < δ * ((Nat.ceil (1 / δ) : ℝ) + 1) := by
      have h2 := (div_le_iff₀ hδ).mp hceil
      nlinarith
    have hNcast : (N : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by
      dsimp [N]; push_cast; rfl
    rw [hNcast]
    exact h1
  let bin : ℕ → ℕ := fun k ↦ ⌊(N : ℝ) * Int.fract ((k : ℝ) * ξ)⌋₊
  have hbin_lt : ∀ k : ℕ, bin k < N := fun k ↦ by
    have hlt : (N : ℝ) * Int.fract ((k : ℝ) * ξ) < N :=
      mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
    exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))).mpr hlt
  obtain ⟨k₁, _, k₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (N + 1)) (t := Finset.range N)
      (f := bin) (by rw [Finset.card_range, Finset.card_range]; omega)
      (fun k _ ↦ Finset.mem_range.mpr (hbin_lt k))
  have hfract_close : ∀ a b : ℕ, bin a = bin b →
      |Int.fract ((a : ℝ) * ξ) - Int.fract ((b : ℝ) * ξ)| < δ := by
    intro a b hab
    have hfa : (bin a : ℝ) ≤ (N : ℝ) * Int.fract ((a : ℝ) * ξ) ∧
        (N : ℝ) * Int.fract ((a : ℝ) * ξ) < (bin a : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
    have hfb : (bin b : ℝ) ≤ (N : ℝ) * Int.fract ((b : ℝ) * ξ) ∧
        (N : ℝ) * Int.fract ((b : ℝ) * ξ) < (bin b : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
    rw [hab] at hfa
    have hNpos : (0 : ℝ) < N := by positivity
    have hlt_inv : |Int.fract ((a : ℝ) * ξ) - Int.fract ((b : ℝ) * ξ)| < 1 / (N : ℝ) := by
      refine abs_lt.mpr ⟨?_, (lt_div_iff₀ hNpos).mpr (by linarith)⟩
      rw [← neg_div]
      exact (div_lt_iff₀ hNpos).mpr (by linarith)
    exact hlt_inv.trans hN_lt
  have hdiff_ne_zero : ∀ a b : ℕ, a < b → Int.fract ((a : ℝ) * ξ) ≠ Int.fract ((b : ℝ) * ξ) := by
    intro a b hab hfeq
    have hsub : ((b - a : ℕ) : ℝ) * ξ = (⌊(b : ℝ) * ξ⌋ : ℝ) - (⌊(a : ℝ) * ξ⌋ : ℝ) := by
      have h1 : Int.fract ((b : ℝ) * ξ) = Int.fract ((a : ℝ) * ξ) := hfeq.symm
      rw [Int.fract, Int.fract] at h1
      rw [Nat.cast_sub hab.le]
      linarith
    have hrat : ξ = (((⌊(b : ℝ) * ξ⌋ - ⌊(a : ℝ) * ξ⌋ : ℤ) : ℝ) / ((b - a : ℕ) : ℝ)) := by
      have hba : ((b - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : b - a ≠ 0)
      rw [eq_div_iff hba, mul_comm]
      push_cast
      linarith
    exact (irrational_iff_ne_rational ξ).mp hξ (⌊(b : ℝ) * ξ⌋ - ⌊(a : ℝ) * ξ⌋) ((b - a : ℕ) : ℤ)
      (by exact_mod_cast (by omega : b - a ≠ 0)) (by rw [Int.cast_natCast]; exact hrat)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact exists_small_step_of_ordered_pair hlt hdiff_ne_zero (hfract_close k₂ k₁ heq.symm)
  · exact exists_small_step_of_ordered_pair hlt hdiff_ne_zero (hfract_close k₁ k₂ heq)

private lemma exists_dense_pow_ratio_block {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hcop : Nat.Coprime p q) (B₀ : ℕ) :
    ∃ B₁ : ℕ, 1 ≤ B₁ ∧
      ∀ t : ℕ, q ^ (B₀ + B₁) ≤ t →
        ∃ a : ℕ, ∃ b ∈ Finset.Ico B₀ (B₀ + B₁),
          t < p ^ a * q ^ b ∧ p ^ a * q ^ b ≤ 2 * t := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  let ξ : ℝ := Real.log (q : ℝ) / Real.log (p : ℝ)
  have hξ : Irrational ξ := irrational_log_div_log hp hq hcop
  let δ : ℝ := Real.log 2 / Real.log (p : ℝ)
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) hlogp
  obtain ⟨step, hstep1, hstep_pos, hstep_lt⟩ := exists_small_step_of_irrational hξ hδ
  let α : ℝ := Int.fract ((step : ℝ) * ξ)
  let M_cnt : ℕ := ⌈1 / α⌉₊ + 1
  let B₁ : ℕ := M_cnt * step + 1
  refine ⟨B₁, by omega, fun t ht ↦ ?_⟩
  let r : ℝ := Real.log (t : ℝ) / Real.log (p : ℝ)
  let b_start : ℝ := (B₀ : ℝ) * ξ - r
  let x₀ : ℝ := Int.fract b_start
  have ht_pos : (0 : ℝ) < t := by
    have h1 : 1 ≤ q ^ (B₀ + B₁) := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by omega : 0 < t)
  have hlog_ge : ((B₀ + B₁ : ℕ) : ℝ) * ξ ≤ r := by
    have hpow : ((q ^ (B₀ + B₁) : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h1 : Real.log ((q : ℝ) ^ (B₀ + B₁)) ≤ Real.log (t : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast at hpow; exact hpow)
    rw [Real.log_pow] at h1
    dsimp only [r, ξ]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hlogp]
    exact h1
  let k_step : ℤ := ⌊(step : ℝ) * ξ⌋
  have hstep_eq : (step : ℝ) * ξ = (k_step : ℝ) + α := (Int.floor_add_fract _).symm
  let m : ℕ := ⌊(1 - x₀) / α⌋₊ + 1
  have hm_le : m ≤ M_cnt := by
    dsimp only [m, M_cnt]
    have h1x : 1 - x₀ ≤ 1 := by linarith [Int.fract_nonneg b_start]
    have hdiv : (1 - x₀) / α ≤ 1 / α := div_le_div_of_nonneg_right h1x hstep_pos.le
    have hfl : ⌊(1 - x₀) / α⌋₊ ≤ ⌈1 / α⌉₊ := (Nat.floor_mono hdiv).trans (Nat.floor_le_ceil _)
    omega
  let b : ℕ := B₀ + m * step
  have hb_mem : b ∈ Finset.Ico B₀ (B₀ + B₁) := by
    rw [Finset.mem_Ico]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hmul : m * step ≤ M_cnt * step := Nat.mul_le_mul_right step hm_le
    dsimp only [B₁]
    omega
  have hb_le_r : (b : ℝ) * ξ ≤ r := by
    have hb_le : b ≤ B₀ + B₁ := by
      have := (Finset.mem_Ico.mp hb_mem).2; omega
    have hξ_nn : 0 ≤ ξ :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) hlogp.le
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le) hξ_nn).trans hlog_ge
  let s : ℝ := x₀ + (m : ℝ) * α - 1
  have hs_range : 0 < s ∧ s < δ := by
    have hm_eq : (m : ℝ) = ((⌊(1 - x₀) / α⌋₊ : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
    have h1x_nn : 0 ≤ (1 - x₀) / α :=
      div_nonneg (by linarith [Int.fract_lt_one b_start]) hstep_pos.le
    have hfl_lt : (1 - x₀) / α < ((⌊(1 - x₀) / α⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_le : ((⌊(1 - x₀) / α⌋₊ : ℕ) : ℝ) ≤ (1 - x₀) / α := Nat.floor_le h1x_nn
    have hmul1 : 1 - x₀ < (m : ℝ) * α := by rw [hm_eq]; exact (div_lt_iff₀ hstep_pos).mp hfl_lt
    have hmul2 : (m : ℝ) * α ≤ (1 - x₀) + α := by
      rw [hm_eq, add_mul, one_mul]
      have := (le_div_iff₀ hstep_pos).mp hfl_le
      linarith
    dsimp only [s]
    constructor <;> linarith
  let aZ : ℤ := -(⌊b_start⌋ + (m : ℤ) * k_step + 1)
  have haZ_eq : (aZ : ℝ) = r - (b : ℝ) * ξ + s := by
    have hbf : (b : ℝ) * ξ = (B₀ : ℝ) * ξ + (m : ℝ) * ((step : ℝ) * ξ) := by
      dsimp [b]; push_cast; ring
    have hst : b_start = (⌊b_start⌋ : ℝ) + x₀ := (Int.floor_add_fract _).symm
    have hb0 : (B₀ : ℝ) * ξ - r = (⌊b_start⌋ : ℝ) + x₀ := by linarith
    rw [hstep_eq] at hbf
    dsimp [aZ, s]
    push_cast
    linarith
  have haZ_nn : 0 ≤ aZ := by
    have : (0 : ℝ) ≤ (aZ : ℝ) := by linarith [hs_range.1, hb_le_r]
    exact_mod_cast this
  let a : ℕ := aZ.toNat
  have ha_eq : (a : ℝ) = r - (b : ℝ) * ξ + s := by
    have : (a : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
    rw [← haZ_eq]
    exact_mod_cast this
  refine ⟨a, b, hb_mem, ?_, ?_⟩
  · have hlog_lt : Real.log (t : ℝ) < Real.log (((p ^ a * q ^ b : ℕ) : ℝ)) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h1 : r < (a : ℝ) + (b : ℝ) * ξ := by linarith [hs_range.1]
      have h2 := mul_lt_mul_of_pos_right h1 hlogp
      dsimp [r, ξ] at h2
      rw [div_mul_cancel₀ _ hlogp.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hlogp.ne'] at h2
      exact h2
    have hreal : (t : ℝ) < ((p ^ a * q ^ b : ℕ) : ℝ) :=
      (Real.log_lt_log_iff ht_pos (by positivity)).mp hlog_lt
    exact_mod_cast hreal
  · have hlog_le : Real.log (((p ^ a * q ^ b : ℕ) : ℝ)) ≤ Real.log (((2 * t : ℕ) : ℝ)) := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) ht_pos.ne',
        Real.log_pow, Real.log_pow]
      have h1 : (a : ℝ) + (b : ℝ) * ξ ≤ r + δ := by linarith [hs_range.2]
      have h2 := mul_le_mul_of_nonneg_right h1 hlogp.le
      dsimp only [r, ξ, δ] at h2
      rw [add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hlogp.ne',
        div_mul_cancel₀ _ hlogp.ne', div_mul_cancel₀ _ hlogp.ne'] at h2
      linarith
    have hreal : ((p ^ a * q ^ b : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by push_cast; positivity)).mp hlog_le
    exact_mod_cast hreal

/-! ### 2. Digit Clearing Modulo $p^A$ and Proof of the Birch--Erdős Theorem -/

private lemma exists_digit_clear_rect {p q : ℕ} (hp : 1 < p) (hcop : Nat.Coprime p q)
    (A n : ℕ) :
    let φ_p := Nat.totient p
    let C_dig := (p - 2) * φ_p
    let M_dig := ∑ j ∈ Finset.range (p - 1), q ^ (j * φ_p)
    ∃ S : Finset (ℕ × ℕ),
      S ⊆ Finset.range A ×ˢ Finset.range (C_dig + 1) ∧
      (∑ ab ∈ S, evalPair p q ab) ≡ n [MOD p ^ A] ∧
      ∑ ab ∈ S, evalPair p q ab ≤ M_dig * (p ^ A - 1) := by
  classical
  intro φ_p C_dig M_dig
  have hφ_p : 1 ≤ φ_p := Nat.totient_pos.mpr (by omega)
  have hq_φp : q ^ φ_p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop.symm
  induction A generalizing n with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp [Nat.ModEq, Nat.mod_one], by simp⟩
  | succ A ih =>
    let r₀ : ℕ := n % p
    have hr₀ : r₀ < p := Nat.mod_lt n (by omega)
    let T₀ : Finset ℕ := (Finset.range r₀).image (fun j ↦ j * φ_p)
    have hinj_j : Function.Injective (fun j ↦ j * φ_p) := fun a b h ↦ by
      dsimp only at h
      exact Nat.eq_of_mul_eq_mul_right hφ_p h
    have hT₀_sub : T₀ ⊆ Finset.range (C_dig + 1) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      have : j * φ_p ≤ C_dig := Nat.mul_le_mul_right φ_p (by omega : j ≤ p - 2)
      omega
    let d₀ : ℕ := ∑ b ∈ T₀, q ^ b
    have hd₀_mod : d₀ ≡ r₀ [MOD p] := by
      dsimp only [d₀, T₀]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj_j h)]
      have hsum := modEq_sum_const (Finset.range r₀) (fun j ↦ q ^ (j * φ_p)) 1 p
        fun j _ ↦ modEq_pow_mul_one q j hq_φp
      simpa using hsum
    have hd₀_le : d₀ ≤ M_dig := by
      dsimp only [d₀, T₀, M_dig]
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj_j h)]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hpow_ge1 : 1 ≤ p ^ (A + 1) := Nat.one_le_pow _ _ (by omega)
    have hd₀_le_big : d₀ ≤ n + d₀ * p ^ (A + 1) := by nlinarith
    have hp_dvd : p ∣ (n + d₀ * p ^ (A + 1)) - d₀ := by
      have h1 : d₀ ≡ n [MOD p] := hd₀_mod.trans (Nat.mod_modEq n p)
      have h2 : n ≡ n + d₀ * p ^ (A + 1) [MOD p] := by
        have hdvd : p ∣ d₀ * p ^ (A + 1) := by
          rw [pow_succ']
          exact dvd_mul_of_dvd_right (dvd_mul_right p _) d₀
        rcases hdvd with ⟨k, hk⟩
        rw [hk, add_comm n (p * k)]
        exact Nat.ModEq.modulus_mul_add.symm
      exact (Nat.modEq_iff_dvd' hd₀_le_big).mp (h1.trans h2)
    let n' : ℕ := ((n + d₀ * p ^ (A + 1)) - d₀) / p
    obtain ⟨S', hS'_sub, hS'_mod, hS'_le⟩ := ih n'
    let S₀ : Finset (ℕ × ℕ) := T₀.image (fun b ↦ (0, b))
    let S₁ : Finset (ℕ × ℕ) := S'.image (fun ab ↦ (ab.1 + 1, ab.2))
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨ab', _, hab'⟩
      have := congrArg Prod.fst hab'
      simp at this
    have hsum0 : ∑ ab ∈ S₀, evalPair p q ab = d₀ := by
      dsimp only [S₀, d₀]
      rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using congrArg Prod.snd h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    have hsum1 : ∑ ab ∈ S₁, evalPair p q ab = p * ∑ ab ∈ S', evalPair p q ab := by
      dsimp only [S₁]
      have hinjS : Set.InjOn (fun ab : ℕ × ℕ ↦ (ab.1 + 1, ab.2)) S' := by
        rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        dsimp only at h
        injection h with h1 h2
        exact Prod.ext (by omega) h2
      rw [Finset.sum_image hinjS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      simp [pow_succ', mul_assoc]
    refine ⟨S₀ ∪ S₁, Finset.union_subset ?_ ?_, ?_, ?_⟩
    · intro ab hab
      rcases Finset.mem_image.mp hab with ⟨b, hb, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos A), hT₀_sub hb⟩
    · intro ab hab
      rcases Finset.mem_image.mp hab with ⟨ab', hab', rfl⟩
      have hm := Finset.mem_product.mp (hS'_sub hab')
      rw [Finset.mem_range] at hm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
    · rw [Finset.sum_union hdisj, hsum0, hsum1]
      have hmul_mod : p * ∑ ab ∈ S', evalPair p q ab ≡ p * n' [MOD p * p ^ A] :=
        hS'_mod.mul_left' p
      rw [← pow_succ'] at hmul_mod
      have hadd_mod := hmul_mod.add_left d₀
      have heq_n : d₀ + p * n' = n + d₀ * p ^ (A + 1) := by
        have hmul := Nat.mul_div_cancel' hp_dvd
        dsimp only [n']
        omega
      rw [heq_n] at hadd_mod
      have hmod_n : n + d₀ * p ^ (A + 1) ≡ n [MOD p ^ (A + 1)] := by
        rw [add_comm n _, mul_comm d₀ _]
        exact Nat.ModEq.modulus_mul_add
      exact hadd_mod.trans hmod_n
    · rw [Finset.sum_union hdisj, hsum0, hsum1]
      have hp_le : p ≤ p ^ (A + 1) := by
        calc p = p * 1 := (mul_one p).symm
          _ ≤ p * p ^ A := Nat.mul_le_mul_left p (Nat.one_le_pow _ _ (by omega))
          _ = p ^ (A + 1) := (pow_succ' p A).symm
      have hexp : 1 + p * (p ^ A - 1) ≤ p ^ (A + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
        omega
      calc d₀ + p * ∑ ab ∈ S', evalPair p q ab
          ≤ M_dig + p * (M_dig * (p ^ A - 1)) := by nlinarith
        _ = M_dig * (1 + p * (p ^ A - 1)) := by ring
        _ ≤ M_dig * (p ^ (A + 1) - 1) := Nat.mul_le_mul_left M_dig hexp

/-- **Birch--Erdős Theorem**: For coprime integers `p, q > 1`, every sufficiently large natural
number `n` admits at least one representation as a sum of distinct integers of the form
`p ^ α * q ^ β`, i.e., `1 ≤ expRepCount p q n`. -/
theorem birch_theorem {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 1 ≤ expRepCount p q n := by
  classical
  let φ_p : ℕ := Nat.totient p
  let C_dig : ℕ := (p - 2) * φ_p
  let M_dig : ℕ := ∑ j ∈ Finset.range (p - 1), q ^ (j * φ_p)
  obtain ⟨B_V, k_V, M₀, hM₀_cov⟩ := exists_interval_subsetSums_expPair hp hq hcop (M_dig + 1)
  have hM₀_rect : ∀ m ∈ Finset.Icc M₀ (M₀ + (M_dig + 1)),
      ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range k_V ×ˢ Finset.range (B_V + 1) ∧
        ∑ ab ∈ S, evalPair p q ab = m := by
    intro m hm
    obtain ⟨F, hF_rep, hF_sub⟩ := hM₀_cov m hm
    rw [← evalPair_def] at hF_sub
    obtain ⟨S, hS_sub, rfl⟩ := Finset.subset_image_iff.mp hF_sub
    refine ⟨S, hS_sub, ?_⟩
    have hsum := (mem_expRepSet_iff.mp hF_rep).2
    rw [Finset.sum_image (fun a _ b _ h ↦ evalPair_inj hp hq hcop h)] at hsum
    simpa using hsum
  let B₀ : ℕ := max B_V C_dig
  obtain ⟨B₁, _, hdense⟩ := exists_dense_pow_ratio_block hp hq hcop (B₀ + 1)
  let K_tail : ℕ := 2 * q ^ (B₀ + 1 + B₁) + 1
  obtain ⟨A, hA_pow⟩ : ∃ A : ℕ, K_tail ≤ p ^ A := ⟨K_tail, (Nat.lt_pow_self hp).le⟩
  let M_start : ℕ := p ^ A * M₀ + M_dig * p ^ A
  have hbase_cov : ∀ n ∈ Finset.Ico M_start (M_start + p ^ A),
      ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range (A + k_V) ×ˢ Finset.range (B₀ + 1) ∧
        ∑ ab ∈ S, evalPair p q ab = n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨S_d, hS_d_sub, hS_d_mod, hS_d_le⟩ := exists_digit_clear_rect (q := q) hp hcop A n
    let D : ℕ := ∑ ab ∈ S_d, evalPair p q ab
    have hD_le_pow : D ≤ M_dig * p ^ A :=
      hS_d_le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hD_le_n : D ≤ n := by dsimp only [M_start] at hn; omega
    have hdvd : p ^ A ∣ n - D := (Nat.modEq_iff_dvd' hD_le_n).mp hS_d_mod
    let m : ℕ := (n - D) / p ^ A
    have hm_eq : p ^ A * m + D = n := by
      have := Nat.mul_div_cancel' hdvd
      dsimp only [m]; omega
    have hp1 : 1 ≤ p ^ A := Nat.one_le_pow _ _ (by omega)
    have hm_ge : M₀ ≤ m := by
      refine Nat.le_of_mul_le_mul_left ?_ hp1
      dsimp only [M_start] at hn; omega
    have hm_le : m ≤ M₀ + (M_dig + 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ hp1
      dsimp only [M_start] at hn
      rw [mul_add, mul_add, mul_one, mul_comm (p ^ A) M_dig]
      omega
    obtain ⟨S_V, hS_V_sub, hS_V_sum⟩ := hM₀_rect m (Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩)
    let S_V' : Finset (ℕ × ℕ) := S_V.image (fun ab ↦ (ab.1 + A, ab.2))
    have hdisj : Disjoint S_d S_V' := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      have ha1 : ab.1 < A := Finset.mem_range.mp (Finset.mem_product.mp (hS_d_sub h1)).1
      rcases Finset.mem_image.mp h2 with ⟨ab', _, hab'⟩
      have ha2 := congrArg Prod.fst hab'
      dsimp only at ha2; omega
    refine ⟨S_d ∪ S_V', Finset.union_subset ?_ ?_, ?_⟩
    · intro ab hab
      have hm := Finset.mem_product.mp (hS_d_sub hab)
      rw [Finset.mem_range, Finset.mem_range] at hm
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr ?_⟩
      have hCB : C_dig ≤ B₀ := le_max_right _ _
      dsimp only [C_dig, φ_p] at hCB
      omega
    · intro ab hab
      rcases Finset.mem_image.mp hab with ⟨ab', hab', rfl⟩
      have hm := Finset.mem_product.mp (hS_V_sub hab')
      rw [Finset.mem_range, Finset.mem_range] at hm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by have : B_V ≤ B₀ := le_max_left _ _; omega)⟩
    · have hinjV : Set.InjOn (fun ab : ℕ × ℕ ↦ (ab.1 + A, ab.2)) S_V := by
        rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        dsimp only at h
        injection h with h1 h2
        exact Prod.ext (by omega) h2
      have hsum_V' : ∑ ab ∈ S_V', evalPair p q ab = p ^ A * m := by
        dsimp only [S_V']
        rw [Finset.sum_image hinjV, ← hS_V_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        simp [pow_add, mul_comm (p ^ ab.1) (p ^ A), mul_assoc]
      rw [Finset.sum_union hdisj, hsum_V', add_comm]
      exact hm_eq
  have hgreedy : ∀ d : ℕ, ∃ S : Finset (ℕ × ℕ),
      ∑ ab ∈ S, evalPair p q ab = M_start + d ∧
      ∀ ab ∈ S, B₀ + 1 ≤ ab.2 → evalPair p q ab ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd_lt : d < p ^ A
      · obtain ⟨S, hS_sub, hS_sum⟩ :=
          hbase_cov (M_start + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
        refine ⟨S, hS_sum, fun ab hab hge ↦ ?_⟩
        have hb := Finset.mem_range.mp (Finset.mem_product.mp (hS_sub hab)).2
        omega
      · have hK_le_d : 2 * q ^ (B₀ + 1 + B₁) + 1 ≤ d := by
          dsimp only [K_tail] at hA_pow; omega
        have ht_ge : q ^ (B₀ + 1 + B₁) ≤ d / 2 := by omega
        obtain ⟨a_star, b_star, hb_star, hx_gt, hx_le2⟩ := hdense (d / 2) ht_ge
        let ab_star : ℕ × ℕ := (a_star, b_star)
        let x_star : ℕ := evalPair p q ab_star
        have hx_eq : x_star = p ^ a_star * q ^ b_star := by simp [x_star, ab_star]
        have hx_gt' : d / 2 < x_star := hx_eq ▸ hx_gt
        have hx_le : x_star ≤ d := by omega
        obtain ⟨S', hS'_sum, hS'_bnd⟩ := ih (d - x_star) (by omega)
        have hab_not_mem : ab_star ∉ S' := by
          intro hmem
          have hb_ge : B₀ + 1 ≤ ab_star.2 := (Finset.mem_Ico.mp hb_star).1
          have hle_rem : x_star ≤ d - x_star := hS'_bnd ab_star hmem hb_ge
          omega
        refine ⟨insert ab_star S', ?_, ?_⟩
        · rw [Finset.sum_insert hab_not_mem, hS'_sum]
          change x_star + (M_start + (d - x_star)) = M_start + d
          omega
        · intro ab hab hge
          rcases Finset.mem_insert.mp hab with rfl | hab'
          · exact hx_le
          · exact (hS'_bnd ab hab' hge).trans (Nat.sub_le _ _)
  refine ⟨M_start, fun n hn ↦ ?_⟩
  obtain ⟨S, hS_sum, _⟩ := hgreedy (n - M_start)
  rw [Nat.add_sub_of_le hn] at hS_sum
  rw [one_le_expRepCount_iff (by omega) (by omega)]
  exact ⟨S.image (evalPair p q), hS_sum ▸ subsetSum_mem_expRepSet hp hq hcop S⟩

end Papers.arxiv_2503_11676
