module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Papers.arxiv_2502_03154.Defs
import Papers.arxiv_2502_03154.DoubleLogAux
import Papers.arxiv_2502_03154.SeriesAux

/-!
# Auxiliary Estimates for the Theorem 2 Upper Bound

This module provides the comparison sequence `thm2Z`, elementary Gamma-factorial and logarithmic
inequalities, and the shared `√Y`-split estimate used in Cases 1 and 2 of the upper bound lemma
in Section 4 of *Infinite products with algebraic numbers* by Simon Kristensen and Mathias
Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_03154.thm2Z`, `Papers.arxiv_2502_03154.thm2Z_def`: the comparison
  sequence `Z_N`.
- `Papers.arxiv_2502_03154.gamma_add_one_le_mul_factorial`: elementary upper bound
  `Γ(n + δ + 1) ≤ Γ(δ + 1) * exp δ * n ^ δ * n!` for `δ ∈ [0, 1)` and `n ≥ 1`.
- `Papers.arxiv_2502_03154.upper_bound_2_sqrt_split`: the shared `√Y`-split estimate bounding the
  iterated-logarithm prefactor and tail under a Gamma-weighted jump on `‖α_{N+1, 1}‖`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Lemma 19 (`lem:upper bound 2`, lines 1097–1210): `thm2Z`, `gamma_add_one_le_mul_factorial`,
    `upper_bound_2_sqrt_split`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set

/-! ### Comparison sequence `Z_N` -/

/-- The comparison sequence `Z_N` for the superexponential upper bound lemma. -/
noncomputable def thm2Z (D : ℕ) (D_seq : ℕ → ℕ) (ε : ℝ) (α : ℕ → ℕ → ℂ) (N : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
    ∏ n ∈ Finset.Icc 1 N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) ^
    (D * D_seq N) *
    ∑' k : ℕ,
      ‖α (N + k + 1) 1‖ ^
        (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε))

/-- Unfolding identity for `thm2Z`. -/
lemma thm2Z_def (D : ℕ) (D_seq : ℕ → ℕ) (ε : ℝ) (α : ℕ → ℕ → ℂ) (N : ℕ) :
    thm2Z D D_seq ε α N =
      ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
        ∏ n ∈ Finset.Icc 1 N,
          ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) ^
        (D * D_seq N) *
        ∑' k : ℕ,
          ‖α (N + k + 1) 1‖ ^
            (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε)) := by rfl

/-- If `‖α 1 1‖ = 0`, then `thm2Z D D_seq ε α N = 0` for every `N ≥ 1`. -/
lemma thm2Z_eq_zero_of_norm_one_eq_zero {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (h0 : ‖α 1 1‖ = 0) {N : ℕ} (hN : 1 ≤ N) :
    thm2Z D D_seq ε α N = 0 := by
  rw [thm2Z_def]
  have hprod : (∏ n ∈ Finset.Icc 1 N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) ?_
    have h3ε : (3 + ε : ℝ) ≠ 0 := by linarith
    simp [h0, Real.zero_rpow h3ε]
  have hpow_ne : D * D_seq N ≠ 0 := Nat.mul_ne_zero (by omega) (by have := hD_seq N hN; omega)
  rw [hprod, mul_zero, zero_pow hpow_ne, zero_mul]

/-- Factoring `thm2Z` into the leading `‖α n 1‖ ^ n` product and the iterated-logarithm
residual factor. -/
lemma thm2Z_eq_prod_mul_helper {D : ℕ} {D_seq : ℕ → ℕ} {ε : ℝ} {α : ℕ → ℕ → ℂ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖) (N : ℕ) :
    thm2Z D D_seq ε α N =
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
        (((2 : ℝ) ^ ((N : ℝ) ^ 2) *
          ∏ n ∈ Finset.Icc 1 N,
            ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) *
          ∑' k : ℕ,
            ‖α (N + k + 1) 1‖ ^
              (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) := by
  rw [thm2Z_def]
  have hprod : (∏ n ∈ Finset.Icc 1 N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) =
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) *
        (∏ n ∈ Finset.Icc 1 N,
          ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    exact rpow_add (hpos n (Finset.mem_Icc.mp hn).1) _ _
  rw [hprod, show (2 : ℝ) ^ ((N : ℝ) ^ 2) * ((∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) *
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)))) =
    (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) * ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)))) by ring,
    mul_pow, mul_assoc]

/-- Monotonicity from step-by-step inequalities starting at index `1`. -/
lemma mono_from_step_one {a : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : a m ≤ a n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

/-! ### Elementary Gamma, factorial, and logarithmic bounds -/

private lemma gamma_eq_mul_prod_Icc {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    Gamma ((n : ℝ) + δ + 1) = Gamma (δ + 1) * ∏ k ∈ Finset.Icc 1 n, ((k : ℝ) + δ) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    have hne : (m : ℝ) + δ + 1 ≠ 0 := by positivity
    have hcast : ((m + 1 : ℕ) : ℝ) + δ + 1 = ((m : ℝ) + δ + 1) + 1 := by push_cast; ring
    rw [hcast, Gamma_add_one hne, ih]
    push_cast
    ring

private lemma prod_Icc_natCast_eq_factorial (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.factorial_succ]
    push_cast
    ring

private lemma sum_Icc_inv_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)) ≤ 1 + log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hdiff] at hlog
    linarith

/-- Elementary Gamma-factorial upper bound: for `δ ∈ [0, 1)` and `1 ≤ n`,
`Γ(n + δ + 1) ≤ Γ(δ + 1) * exp δ * n ^ δ * n!`. -/
theorem gamma_add_one_le_mul_factorial {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    Gamma ((n : ℝ) + δ + 1) ≤ Gamma (δ + 1) * exp δ * (n : ℝ) ^ δ * (n.factorial : ℝ) := by
  have hδ0 : 0 ≤ δ := hδ.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hG_pos : 0 < Gamma (δ + 1) := Gamma_pos_of_pos (by linarith)
  rw [gamma_eq_mul_prod_Icc hδ0 n]
  have hprod_split : (∏ k ∈ Finset.Icc 1 n, ((k : ℝ) + δ)) =
      (n.factorial : ℝ) * ∏ k ∈ Finset.Icc 1 n, (1 + δ / (k : ℝ)) := by
    rw [← prod_Icc_natCast_eq_factorial n, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    field_simp [hk_pos.ne']
  have hprod_exp : (∏ k ∈ Finset.Icc 1 n, (1 + δ / (k : ℝ))) ≤ exp δ * (n : ℝ) ^ δ := by
    calc (∏ k ∈ Finset.Icc 1 n, (1 + δ / (k : ℝ)))
        ≤ exp (∑ k ∈ Finset.Icc 1 n, δ / (k : ℝ)) :=
          prod_one_add_le_exp_sum _ fun _ ↦ by positivity
      _ = exp (δ * ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ exp (δ * (1 + log (n : ℝ))) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hn) hδ0)
      _ = exp δ * exp (log (n : ℝ) * δ) := by rw [← exp_add]; congr 1; ring
      _ = exp δ * (n : ℝ) ^ δ := by rw [rpow_def_of_pos hn_pos]
  rw [hprod_split]
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg n.factorial)) hG_pos.le
  linarith

/-- Elementary Gamma-factorial lower bound: `Γ(δ + 1) * n! ≤ Γ(n + δ + 1)` for `0 ≤ δ`. -/
lemma mul_factorial_le_gamma_add_one {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    Gamma (δ + 1) * (n.factorial : ℝ) ≤ Gamma ((n : ℝ) + δ + 1) := by
  have hG_pos : 0 < Gamma (δ + 1) := Gamma_pos_of_pos (by linarith)
  rw [gamma_eq_mul_prod_Icc hδ n, ← prod_Icc_natCast_eq_factorial n]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun k _ ↦ Nat.cast_nonneg k) fun k _ ↦ by linarith) hG_pos.le

private lemma half_rpow_half_le_factorial {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / 2) ^ ((n : ℝ) / 2) ≤ (n.factorial : ℝ) := by
  let m : ℕ := n / 2
  have hsub : Finset.Icc (m + 1) n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by omega)
  have hfac_ge : (∏ k ∈ Finset.Icc (m + 1) n, (k : ℝ)) ≤ (n.factorial : ℝ) := by
    rw [← prod_Icc_natCast_eq_factorial n, ← Finset.sdiff_union_of_subset hsub,
      Finset.prod_union Finset.sdiff_disjoint]
    refine le_mul_of_one_le_left
      (Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg k)
      (Finset.one_le_prod₀ fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.sdiff_subset hk)).1
    exact_mod_cast hk1
  have hbase_ge_one : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard_eq : (Finset.Icc (m + 1) n).card = n - m := by
    rw [Nat.card_Icc]
    omega
  have hcard_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
    have h2 : n ≤ 2 * (n - m) := by omega
    have h2R : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hterm : ∀ k ∈ Finset.Icc (m + 1) n, (n : ℝ) / 2 ≤ (k : ℝ) := by
    intro k hk
    have hmk : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2 : n ≤ 2 * k := by omega
    have h2R : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2
    linarith
  calc ((n : ℝ) / 2) ^ ((n : ℝ) / 2)
      ≤ ((n : ℝ) / 2) ^ ((n - m : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le hbase_ge_one hcard_ge
    _ = ((n : ℝ) / 2) ^ (n - m) := rpow_natCast _ _
    _ = ∏ _k ∈ Finset.Icc (m + 1) n, ((n : ℝ) / 2) := by rw [Finset.prod_const, hcard_eq]
    _ ≤ ∏ k ∈ Finset.Icc (m + 1) n, (k : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
    _ ≤ (n.factorial : ℝ) := hfac_ge

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv := inv_anti₀ (by norm_num) h1
    rw [exp_neg, inv_inv] at hinv
    linarith
  have hlog := log_le_log (exp_pos _) h2
  rwa [log_exp] at hlog

private lemma exp_one_lt_four : exp 1 < 4 := by
  have h1 : (2 / 3 : ℝ) ≤ exp (-(1 / 3 : ℝ)) := by linarith [add_one_le_exp (-(1 / 3 : ℝ))]
  have hpow : (2 / 3 : ℝ) ^ 3 ≤ (exp 1)⁻¹ := by
    calc (2 / 3 : ℝ) ^ 3 ≤ (exp (-(1 / 3 : ℝ))) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = exp (-1) := by rw [← exp_nat_mul]; norm_num
      _ = (exp 1)⁻¹ := exp_neg 1
  have hinv := inv_anti₀ (by norm_num) hpow
  rw [inv_inv] at hinv
  linarith [show ((2 / 3 : ℝ) ^ 3)⁻¹ < 4 by norm_num]

/-- Elementary lower bound `x / 2 ≤ log (1 + x)` for `x ∈ [0, 1]`. -/
lemma half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hlog
  have hfrac : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hx0 hpos (by linarith)
  linarith

private lemma log_log_gt_one_of_two_pow_lt {n : ℕ} {x : ℝ} (hn : 16 ≤ n) (hx : (2 : ℝ) ^ n < x) :
    exp 1 < log x ∧ 1 < log (log x) := by
  have hlog_x : exp 1 < log x := by
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n : ℝ) * log 2 < log x := by
      rw [← log_pow]
      exact log_lt_log (by positivity) hx
    have h2 : (8 : ℝ) ≤ (n : ℝ) * log 2 := by nlinarith [half_le_log_two]
    linarith [exp_one_lt_four]
  have hllog : 1 < log (log x) := by
    rw [← log_exp 1]
    exact log_lt_log (exp_pos 1) hlog_x
  exact ⟨hlog_x, hllog⟩

/-- An `EReal`-valued `limsup` strictly below `⊤` yields an eventual upper bound `B > 1`. -/
lemma eventually_lt_of_limsup_lt_top {f : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop < ⊤) :
    ∃ B : ℝ, 1 < B ∧ ∃ N₃ : ℕ, ∀ n : ℕ, N₃ ≤ n → f n < B := by
  set L : EReal := Filter.limsup (fun n : ℕ ↦ (f n : EReal)) Filter.atTop
  set B : ℝ := max L.toReal 1 + 1
  have hB1 : 1 < B := by dsimp [B]; linarith [le_max_right L.toReal 1]
  have hLB : L < (B : EReal) := by
    rcases eq_or_ne L ⊥ with hbot | hbot
    · rw [hbot]
      exact EReal.bot_lt_coe B
    · have hL_eq : L = (L.toReal : EReal) := (EReal.coe_toReal hlim.ne hbot).symm
      rw [hL_eq]
      exact EReal.coe_lt_coe_iff.mpr (by dsimp [B]; linarith [le_max_left L.toReal 1])
  have hev : ∀ᶠ n in atTop, (f n : EReal) < (B : EReal) :=
    Filter.eventually_lt_of_limsup_lt hLB
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hev
  exact ⟨B, hB1, N₃, fun n hn ↦ EReal.coe_lt_coe_iff.mp (hN₃ n hn)⟩

/-- Products of degree weights `D_seq i ≥ 1` are at least `1`. -/
lemma prod_Icc_ge_one {D_seq : ℕ → ℕ} (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) (k : ℕ) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 k, (D_seq i : ℝ) :=
  Finset.one_le_prod₀ fun i hi ↦ by exact_mod_cast hD_seq i (Finset.mem_Icc.mp hi).1

/-- Products of degree weights `D_seq i ≥ 1` are monotone in the upper index. -/
lemma prod_Icc_le_prod_Icc_D_seq {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {m n : ℕ} (hmn : m ≤ n) :
    (∏ i ∈ Finset.Icc 1 m, (D_seq i : ℝ)) ≤ ∏ i ∈ Finset.Icc 1 n, (D_seq i : ℝ) := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  refine le_mul_of_one_le_left
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.one_le_prod₀ fun i hi ↦ ?_)
  exact_mod_cast hD_seq i (Finset.mem_Icc.mp (Finset.sdiff_subset hi)).1

/-! ### Factored helpers for the shared `√Y`-split estimate -/

private lemma thm2_U_log_lower_bound {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ K_Y : ℝ} (hδ0 : 0 ≤ δ) {N : ℕ}
    (hN16 : 16 ≤ N) (hKY_bound : 4 * K_Y / Gamma (δ + 1) ≤ (N : ℝ)) :
    K_Y * (N : ℝ) ^ ((N : ℝ) / 4) ≤
      (1 / 2) * (((D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
        ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) * log (1 + 1 / (N : ℝ) ^ 2)) := by
  set cΓ : ℝ := Gamma (δ + 1)
  have hcΓ_pos : 0 < cΓ := Gamma_pos_of_pos (by linarith)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN16R : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  set U : ℝ := (D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
    ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
  have hU_ge_G : Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) ≤ U := by
    have hDn : (1 : ℝ) ≤ (D : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hD)
    have hPn : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) := prod_Icc_ge_one hD_seq _
    have hG_nn : 0 ≤ Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) :=
      (Gamma_pos_of_pos (by positivity)).le
    have h1 : Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) ≤
        (D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) := le_mul_of_one_le_left hG_nn hDn
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (by positivity) hG_nn) hPn)
  have hG_ge_fac : cΓ * (((N + 1).factorial : ℕ) : ℝ) ≤ Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) := by
    have heq : (((N + 1 : ℕ) : ℝ) + 1 + δ) = ((N + 1 : ℕ) : ℝ) + δ + 1 := by ring
    rw [heq]
    exact mul_factorial_le_gamma_add_one hδ0 (N + 1)
  have hlog_inv_sq : 1 / (2 * (N : ℝ) ^ 2) ≤ log (1 + 1 / (N : ℝ) ^ 2) := by
    have hx1 : 1 / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have h := half_mul_le_log_one_add (by positivity) hx1
    linarith [show (1 / (N : ℝ) ^ 2) / 2 = 1 / (2 * (N : ℝ) ^ 2) by ring]
  have hfac_div : (N.factorial : ℝ) / (N : ℝ) ≤ (((N + 1).factorial : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
    rw [Nat.factorial_succ]
    push_cast
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (N.factorial : ℝ) by positivity]
  have hhalf_eq : ((N : ℝ) / 2) ^ ((N : ℝ) / 2) =
      (N : ℝ) ^ ((N : ℝ) / 4) * ((N : ℝ) / 4) ^ ((N : ℝ) / 4) := by
    rw [← mul_rpow hN_pos.le (by positivity),
      show (N : ℝ) * ((N : ℝ) / 4) = ((N : ℝ) / 2) ^ (2 : ℝ) by norm_num; ring,
      ← rpow_mul (by positivity)]
    congr 1; ring
  have hquarter_ge : (N : ℝ) ^ 2 ≤ ((N : ℝ) / 4) ^ ((N : ℝ) / 4) := by
    calc (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 / 256 := by
          nlinarith [sq_nonneg ((N : ℝ) - 16), sq_nonneg (N : ℝ)]
      _ = ((N : ℝ) / 4) ^ (4 : ℝ) := by norm_num; ring
      _ ≤ ((N : ℝ) / 4) ^ ((N : ℝ) / 4) :=
          rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hKY_le_cN : K_Y ≤ (cΓ / 4) * (N : ℝ) := by
    have h := (div_le_iff₀ hcΓ_pos).mp hKY_bound
    linarith
  have hU_lb : (cΓ / 4) * (((N + 1).factorial : ℕ) : ℝ) / (N : ℝ) ^ 2 ≤
      (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) := by
    have h1 : cΓ * (((N + 1).factorial : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) ≤
        U * log (1 + 1 / (N : ℝ) ^ 2) :=
      mul_le_mul (hG_ge_fac.trans hU_ge_G) hlog_inv_sq (by positivity)
        (le_trans (by positivity) (hG_ge_fac.trans hU_ge_G))
    linarith [show (cΓ / 4) * (((N + 1).factorial : ℕ) : ℝ) / (N : ℝ) ^ 2 =
      (1 / 2) * (cΓ * (((N + 1).factorial : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2))) by ring]
  have hN_fac : (N : ℝ) * (N : ℝ) ^ ((N : ℝ) / 4) ≤ (N.factorial : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    calc (N : ℝ) * (N : ℝ) ^ ((N : ℝ) / 4) * (N : ℝ)
        = (N : ℝ) ^ ((N : ℝ) / 4) * (N : ℝ) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ ((N : ℝ) / 4) * ((N : ℝ) / 4) ^ ((N : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hquarter_ge (by positivity)
      _ = ((N : ℝ) / 2) ^ ((N : ℝ) / 2) := hhalf_eq.symm
      _ ≤ (N.factorial : ℝ) := half_rpow_half_le_factorial (by omega)
  calc K_Y * (N : ℝ) ^ ((N : ℝ) / 4)
      ≤ (cΓ / 4) * (N : ℝ) * (N : ℝ) ^ ((N : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hKY_le_cN (by positivity)
    _ = (cΓ / 4) * ((N : ℝ) * (N : ℝ) ^ ((N : ℝ) / 4)) := by ring
    _ ≤ (cΓ / 4) * ((N.factorial : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_fac (by positivity)
    _ ≤ (cΓ / 4) * ((((N + 1).factorial : ℕ) : ℝ) / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hfac_div (by positivity)
    _ = (cΓ / 4) * (((N + 1).factorial : ℕ) : ℝ) / (N : ℝ) ^ 2 := by ring
    _ ≤ (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) := hU_lb

private lemma thm2_piece_N2_le {ε Y : ℝ} (hε : 0 < ε) {N : ℕ} (hN8 : 8 ≤ N)
    (hN_pow : (N : ℝ) ^ (11 + ε) ≤ Y) :
    (N : ℝ) ^ 2 * log 2 ≤ (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * Y := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_gt_one : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog2_lt_1 : log 2 < 1 := by
    rw [← log_exp 1]
    exact log_lt_log zero_lt_two (by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h8_le : 8 * (N : ℝ) ^ (5 + ε / 2) ≤ Y := by
    calc 8 * (N : ℝ) ^ (5 + ε / 2)
        ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (5 + ε / 2) := by
          rw [rpow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN8) (by positivity)
      _ = (N : ℝ) ^ (6 + ε / 2) := by rw [← rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (11 + ε) := rpow_le_rpow_of_exponent_le hN_gt_one.le (by linarith)
      _ ≤ Y := hN_pow
  have hmul := mul_le_mul_of_nonneg_left h8_le
    (by positivity : 0 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)))
  have hsimp : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (8 * (N : ℝ) ^ (5 + ε / 2)) =
      (N : ℝ) ^ 2 := by
    rw [show (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (8 * (N : ℝ) ^ (5 + ε / 2)) =
      (N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (5 + ε / 2) by ring,
      ← rpow_add hN_pos, show -(3 + ε / 2) + (5 + ε / 2) = (2 : ℝ) by ring, rpow_two]
  rw [hsimp] at hmul
  nlinarith [show 0 ≤ (N : ℝ) ^ 2 by positivity]

private lemma thm2_piece_pref_le {ε C₁ Y : ℝ} (hε : 0 < ε) {N : ℕ} (hN2 : 2 ≤ N)
    (hK_le : 8 * |C₁| ≤ (N : ℝ)) (hN_pow : (N : ℝ) ^ (11 + ε) ≤ Y) :
    C₁ ≤ (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * Y := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_gt_one : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hC1_le : 8 * |C₁| * (N : ℝ) ^ (3 + ε / 2) ≤ Y := by
    calc 8 * |C₁| * (N : ℝ) ^ (3 + ε / 2)
        ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 + ε / 2) := by
          rw [rpow_one]
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (N : ℝ) ^ (4 + ε / 2) := by rw [← rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (11 + ε) := rpow_le_rpow_of_exponent_le hN_gt_one.le (by linarith)
      _ ≤ Y := hN_pow
  have hmul := mul_le_mul_of_nonneg_left hC1_le
    (by positivity : 0 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)))
  have hsimp : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (8 * |C₁| * (N : ℝ) ^ (3 + ε / 2)) =
      |C₁| := by
    rw [show (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (8 * |C₁| * (N : ℝ) ^ (3 + ε / 2)) =
      |C₁| * ((N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (3 + ε / 2)) by ring,
      ← rpow_add hN_pos, neg_add_cancel, rpow_zero, mul_one]
  rw [hsimp] at hmul
  exact (le_abs_self C₁).trans hmul

private lemma thm2_piece_hi_le {ε δ Y : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hY_pos : 0 < Y)
    {α : ℕ → ℕ → ℂ} {N₁ N : ℕ} (hN₁_16 : 16 ≤ N₁) (hN₁_N : N₁ ≤ N)
    (hN₁_2 : ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    (hN_ge_Ksplit : (24 * (8 : ℝ) ^ (3 + ε)) ^ (2 / ε) ≤ (N : ℝ))
    (hlogY_ge : (N : ℝ) * log (N : ℝ) / 4 ≤ log Y)
    (hsum_tail_le_Y : ∑ n ∈ Finset.Icc N₁ N, ((n : ℝ) + δ) * log ‖α n 1‖ ≤ Y) :
    (∑ n ∈ (Finset.Icc N₁ N).filter (fun n ↦ √Y ≤ log ‖α n 1‖),
      (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) ≤
      (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * Y := by
  classical
  set S_hi := (Finset.Icc N₁ N).filter (fun n ↦ √Y ≤ log ‖α n 1‖)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge_one : (1 : ℝ) ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (exp_one_lt_four.le.trans (by exact_mod_cast (by omega : 4 ≤ N)))
  have hN_over_8_pos : 0 < (N : ℝ) * log (N : ℝ) / 8 := by positivity
  have hterm_hi : ∀ n ∈ S_hi,
      (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖ ≤
        (3 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε)) * (((n : ℝ) + δ) * log ‖α n 1‖) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hll := log_log_gt_one_of_two_pow_lt (hN₁_16.trans hn.1.1) (hN₁_2 n hn.1.1)
    have hlog_pos : 0 < log ‖α n 1‖ := lt_trans (exp_pos 1) hll.1
    have hllog_pos : 0 < log (log ‖α n 1‖) := lt_trans zero_lt_one hll.2
    have hllog_ge : (N : ℝ) * log (N : ℝ) / 8 ≤ log (log ‖α n 1‖) := by
      have h1 : log (√Y) ≤ log (log ‖α n 1‖) := log_le_log (sqrt_pos.mpr hY_pos) hn.2
      rw [log_sqrt hY_pos.le] at h1
      linarith
    have hpow_ge : ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε) ≤ (log (log ‖α n 1‖)) ^ (3 + ε) :=
      rpow_le_rpow hN_over_8_pos.le hllog_ge (by positivity)
    have hdiv_le : 1 / (log (log ‖α n 1‖)) ^ (3 + ε) ≤
        1 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε) :=
      one_div_le_one_div_of_le (rpow_pos_of_pos hN_over_8_pos _) hpow_ge
    have hn2_le : (n : ℝ) + 2 ≤ 3 * ((n : ℝ) + δ) := by linarith
    calc (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖
        = ((n : ℝ) + 2) * (1 / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖ := by ring
      _ ≤ (3 * ((n : ℝ) + δ)) * (1 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε)) * log ‖α n 1‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
          exact mul_le_mul hn2_le hdiv_le (by positivity) (by positivity)
      _ = (3 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε)) * (((n : ℝ) + δ) * log ‖α n 1‖) := by ring
  have hcoeff_le : 3 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε) ≤
      (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) := by
    have hN_eps_half : 24 * (8 : ℝ) ^ (3 + ε) ≤ (N : ℝ) ^ (ε / 2) := by
      calc 24 * (8 : ℝ) ^ (3 + ε)
          = ((24 * (8 : ℝ) ^ (3 + ε)) ^ (2 / ε)) ^ (ε / 2) := by
            rw [← rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp, rpow_one]
        _ ≤ (N : ℝ) ^ (ε / 2) := rpow_le_rpow (by positivity) hN_ge_Ksplit (by positivity)
    have hden_ge : 24 * (N : ℝ) ^ (3 + ε / 2) ≤ ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε) := by
      have hN_le_Nlog : (N : ℝ) ≤ (N : ℝ) * log (N : ℝ) :=
        le_mul_of_one_le_right hN_pos.le hlogN_ge_one
      calc 24 * (N : ℝ) ^ (3 + ε / 2)
          = (24 * (8 : ℝ) ^ (3 + ε)) * (N : ℝ) ^ (3 + ε / 2) / (8 : ℝ) ^ (3 + ε) := by
            field_simp [ne_of_gt (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) (3 + ε))]
        _ ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (3 + ε / 2) / (8 : ℝ) ^ (3 + ε) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hN_eps_half (by positivity)) (by positivity)
        _ = ((N : ℝ) / 8) ^ (3 + ε) := by
            rw [← rpow_add hN_pos, show ε / 2 + (3 + ε / 2) = 3 + ε by ring,
              div_rpow hN_pos.le (by norm_num)]
        _ ≤ ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε) :=
            rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hN_le_Nlog (by norm_num))
              (by positivity)
    rw [div_le_iff₀ (rpow_pos_of_pos hN_over_8_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hden_ge
      (by positivity : 0 ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)))
    have hsimp : (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (24 * (N : ℝ) ^ (3 + ε / 2)) = 3 := by
      rw [show (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 + ε / 2)) * (24 * (N : ℝ) ^ (3 + ε / 2)) =
        3 * ((N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (3 + ε / 2)) by ring,
        ← rpow_add hN_pos, neg_add_cancel, rpow_zero, mul_one]
    linarith
  have hterm_nn : ∀ n ∈ Finset.Icc N₁ N, 0 ≤ ((n : ℝ) + δ) * log ‖α n 1‖ := by
    intro n hn
    have hnN₁ : N₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_pos : 0 < log ‖α n 1‖ :=
      lt_trans (exp_pos 1) (log_log_gt_one_of_two_pow_lt (hN₁_16.trans hnN₁) (hN₁_2 n hnN₁)).1
    positivity
  have hsum_hi_le : (∑ n ∈ S_hi, ((n : ℝ) + δ) * log ‖α n 1‖) ≤ Y :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun n hn _ ↦ hterm_nn n hn).trans hsum_tail_le_Y
  calc (∑ n ∈ S_hi, (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖)
      ≤ ∑ n ∈ S_hi, (3 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε)) *
          (((n : ℝ) + δ) * log ‖α n 1‖) := Finset.sum_le_sum hterm_hi
    _ = (3 / ((N : ℝ) * log (N : ℝ) / 8) ^ (3 + ε)) *
          ∑ n ∈ S_hi, ((n : ℝ) + δ) * log ‖α n 1‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((1 / 8) * (N : ℝ) ^ (-(3 + ε / 2))) * Y :=
        mul_le_mul hcoeff_le hsum_hi_le
          (Finset.sum_nonneg fun n hn ↦ hterm_nn n (Finset.filter_subset _ _ hn))
          (by positivity)

private lemma thm2_piece_lo_le {ε Y : ℝ} (hε : 0 < ε) (hY_pos : 0 < Y)
    {α : ℕ → ℕ → ℂ} {N₁ N : ℕ} (hN₁_16 : 16 ≤ N₁) (hN_256 : 256 ≤ N)
    (hN₁_2 : ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    (hN_pow : (N : ℝ) ^ (11 + ε) ≤ Y) :
    (∑ n ∈ (Finset.Icc N₁ N).filter (fun n ↦ ¬ √Y ≤ log ‖α n 1‖),
      (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) ≤
      (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * Y := by
  classical
  set S_lo := (Finset.Icc N₁ N).filter (fun n ↦ ¬ √Y ≤ log ‖α n 1‖)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hterm_lo : ∀ n ∈ S_lo,
      (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖ ≤ ((N : ℝ) + 2) * √Y := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hll := log_log_gt_one_of_two_pow_lt (hN₁_16.trans hn.1.1) (hN₁_2 n hn.1.1)
    have hpow_ge_one : 1 ≤ (log (log ‖α n 1‖)) ^ (3 + ε) := one_le_rpow hll.2.le (by positivity)
    have hdiv_le : ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε) ≤ (N : ℝ) + 2 :=
      (div_le_self (by positivity) hpow_ge_one).trans (by
        have : (n : ℝ) ≤ N := by exact_mod_cast hn.1.2
        linarith)
    have hlog_pos : 0 < log ‖α n 1‖ := lt_trans (exp_pos 1) hll.1
    exact mul_le_mul hdiv_le (le_of_not_ge hn.2) hlog_pos.le (by positivity)
  have hcard_le : (S_lo.card : ℝ) ≤ (N : ℝ) := by
    have hsub : S_lo ⊆ Finset.Icc 1 N :=
      (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by omega))
    have hc : S_lo.card ≤ N := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact_mod_cast hc
  have hsqrt_le : 16 * (N : ℝ) ^ (5 + ε / 2) ≤ √Y := by
    rw [le_sqrt (by positivity) hY_pos.le]
    calc (16 * (N : ℝ) ^ (5 + ε / 2)) ^ 2
        = 256 * ((N : ℝ) ^ (5 + ε / 2)) ^ (2 : ℝ) := by norm_num; ring
      _ = 256 * (N : ℝ) ^ (10 + ε) := by rw [← rpow_mul hN_pos.le]; congr 2; ring
      _ ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (10 + ε) := by
          rw [rpow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN_256) (by positivity)
      _ = (N : ℝ) ^ (11 + ε) := by rw [← rpow_add hN_pos]; congr 1; ring
      _ ≤ Y := hN_pow
  have h2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hNsq : (N : ℝ) * (((N : ℝ) + 2) * √Y) ≤ 2 * (N : ℝ) ^ 2 * √Y := by
    calc (N : ℝ) * (((N : ℝ) + 2) * √Y)
        ≤ (N : ℝ) * ((2 * (N : ℝ)) * √Y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2N (sqrt_nonneg Y)) hN_pos.le
      _ = 2 * (N : ℝ) ^ 2 * √Y := by ring
  have hpow : (N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (5 + ε / 2) = (N : ℝ) ^ 2 := by
    rw [← rpow_add hN_pos, show -(3 + ε / 2) + (5 + ε / 2) = (2 : ℝ) by ring, rpow_two]
  calc (∑ n ∈ S_lo, (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖)
      ≤ ∑ _n ∈ S_lo, ((N : ℝ) + 2) * √Y := Finset.sum_le_sum hterm_lo
    _ = (S_lo.card : ℝ) * (((N : ℝ) + 2) * √Y) := by simp
    _ ≤ (N : ℝ) * (((N : ℝ) + 2) * √Y) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ 2 * (N : ℝ) ^ 2 * √Y := hNsq
    _ = (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * ((16 * (N : ℝ) ^ (5 + ε / 2)) * √Y) := by
        rw [← hpow]; ring
    _ ≤ (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * (√Y * √Y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_le (sqrt_nonneg Y))
          (by positivity)
    _ = (1 / 8) * (N : ℝ) ^ (-(3 + ε / 2)) * Y := by rw [mul_self_sqrt hY_pos.le]

private lemma thm2_tail_exp_le {ε Y x : ℝ} (hε : 0 < ε) (hY_pos : 0 < Y) {N : ℕ}
    (hN_pos : (0 : ℝ) < N) (hlogN_ge_8 : (8 : ℝ) ≤ log (N : ℝ))
    (hlogY_ge : (N : ℝ) * log (N : ℝ) / 4 ≤ log Y) (hlog_ge_Y : Y ≤ log x) :
    1 / (log (log x)) ^ (3 + ε / 2) ≤ (1 / 2) * (N : ℝ) ^ (-(3 + ε / 2)) := by
  have hllog_ge_2N : 2 * (N : ℝ) ≤ log (log x) := by
    have h1 : log Y ≤ log (log x) := log_le_log hY_pos hlog_ge_Y
    nlinarith
  have hpow_ge : 2 * (N : ℝ) ^ (3 + ε / 2) ≤ (log (log x)) ^ (3 + ε / 2) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (3 + ε / 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (3 + ε / 2) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc 2 * (N : ℝ) ^ (3 + ε / 2)
        ≤ (2 : ℝ) ^ (3 + ε / 2) * (N : ℝ) ^ (3 + ε / 2) :=
          mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = (2 * (N : ℝ)) ^ (3 + ε / 2) := (mul_rpow zero_le_two hN_pos.le).symm
      _ ≤ (log (log x)) ^ (3 + ε / 2) :=
          rpow_le_rpow (by positivity) hllog_ge_2N (by positivity)
  have h1 := one_div_le_one_div_of_le (by positivity : 0 < 2 * (N : ℝ) ^ (3 + ε / 2)) hpow_ge
  calc 1 / (log (log x)) ^ (3 + ε / 2)
      ≤ 1 / (2 * (N : ℝ) ^ (3 + ε / 2)) := h1
    _ = (1 / 2) * (N : ℝ) ^ (-(3 + ε / 2)) := by rw [rpow_neg hN_pos.le]; ring

/-! ### Shared `√Y`-split estimate for Cases 1 and 2 -/

/-- Shared `√Y`-split estimate: for `δ ∈ [0, 1)` and eventually `2 ^ n < ‖α n 1‖`, any
sufficiently large jump index `N` satisfies the iterated-logarithm prefactor-times-tail bound
strictly below `‖α (N + 1) 1‖ ^ (-1 + N ^ (-(3 + ε / 2)))`. -/
lemma upper_bound_2_sqrt_split {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    (h2 : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (((1 + 1 / (N : ℝ) ^ 2) ^
          ((D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
            ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
        ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ (D * D_seq N)) < ‖α (N + 1) 1‖ →
      ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
        ∏ n ∈ Finset.Icc 1 N,
          ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) *
        (∑' k : ℕ,
          ‖α (N + k + 1) 1‖ ^
            (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) <
        ‖α (N + 1) 1‖ ^ (-1 + (N : ℝ) ^ (-(3 + ε / 2))) := by
  classical
  have hδ0 : 0 ≤ δ := hδ.1
  obtain ⟨N₁_raw, hN₁_raw⟩ := h2
  let N₁ : ℕ := max N₁_raw 16
  have hN₁_16 : 16 ≤ N₁ := le_max_right _ _
  have hN₁_2 : ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖ :=
    fun n hn ↦ hN₁_raw n ((le_max_left _ _).trans hn)
  obtain ⟨N_tail, _, htail⟩ :=
    tsum_rpow_lt_of_two_pow_lt hε hmono ⟨N₁, by omega, hN₁_2⟩
  set C₁ : ℝ := ∑ n ∈ Finset.Ico 1 N₁,
    (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖
  set C₂ : ℝ := ∑ n ∈ Finset.Ico 1 N₁, ((n : ℝ) + δ) * log ‖α n 1‖
  set cΓ : ℝ := Gamma (δ + 1)
  set K_Y : ℝ := max 1 |C₂|
  set K_split : ℝ := (24 * (8 : ℝ) ^ (3 + ε)) ^ (2 / ε)
  set K_pref : ℝ := 8 * |C₁|
  let N₀ : ℕ := max (max (max N₁ N_tail) (max 256 (⌈exp 8⌉₊ + 1)))
    (max (max (⌈4 * K_Y / cΓ⌉₊ + 1) (⌈K_split⌉₊ + 1))
      (max (⌈K_pref⌉₊ + 1) (⌈4 * (11 + ε)⌉₊ + 1)))
  refine ⟨N₀, by omega, fun N hN hjump ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := by omega
  have hN_tail : N_tail ≤ N + 1 := by omega
  have hN_256 : 256 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_gt_one : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hDD_nat : 1 ≤ D * D_seq N := Nat.mul_pos (by omega) (by have := hD_seq N hN1; omega)
  have hDD_pos : (0 : ℝ) < ((D * D_seq N : ℕ) : ℝ) := by exact_mod_cast hDD_nat
  have hDD_ge_one : (1 : ℝ) ≤ ((D * D_seq N : ℕ) : ℝ) := by exact_mod_cast hDD_nat
  set U : ℝ := (D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
    ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
  have hU_log_ge : K_Y * (N : ℝ) ^ ((N : ℝ) / 4) ≤ (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) :=
    thm2_U_log_lower_bound hD hD_seq hδ0 (by omega)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * K_Y / cΓ⌉₊ ≤ N)))
  set Y : ℝ := log ‖α (N + 1) 1‖ / ((D * D_seq N : ℕ) : ℝ)
  have hY_gt : U * log (1 + 1 / (N : ℝ) ^ 2) +
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * log ‖α n 1‖ < Y := by
    have hlhs_pos : 0 < ((1 + 1 / (N : ℝ) ^ 2) ^ U *
        ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ (D * D_seq N) := by
      refine pow_pos (mul_pos (rpow_pos_of_pos (by positivity) _) ?_) _
      exact Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _
    have hlog_lt := log_lt_log hlhs_pos hjump
    rw [log_pow, log_mul (rpow_pos_of_pos (by positivity) _).ne'
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne',
      log_rpow (by positivity), log_prod fun n hn ↦
        (rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne'] at hlog_lt
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N, log (‖α n 1‖ ^ ((n : ℝ) + δ))) =
        ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * log ‖α n 1‖ :=
      Finset.sum_congr rfl fun n hn ↦ log_rpow (hpos n (Finset.mem_Icc.mp hn).1) _
    rw [hsum_eq, ← lt_div_iff₀' hDD_pos] at hlog_lt
    simpa [Y, mul_comm U] using hlog_lt
  have hIcc_split : Finset.Icc 1 N = Finset.Ico 1 N₁ ∪ Finset.Icc N₁ N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_split : Disjoint (Finset.Ico 1 N₁) (Finset.Icc N₁ N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hsum_tail_nn : 0 ≤ ∑ n ∈ Finset.Icc N₁ N, ((n : ℝ) + δ) * log ‖α n 1‖ := by
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hnN₁ : N₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_pos : 0 < log ‖α n 1‖ :=
      lt_trans (exp_pos 1) (log_log_gt_one_of_two_pow_lt (hN₁_16.trans hnN₁) (hN₁_2 n hnN₁)).1
    positivity
  have hU_half_ge_C2 : |C₂| ≤ (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) := by
    have h1_le_pow : (1 : ℝ) ≤ (N : ℝ) ^ ((N : ℝ) / 4) := one_le_rpow hN_gt_one.le (by positivity)
    calc |C₂| ≤ K_Y := le_max_right _ _
      _ ≤ K_Y * (N : ℝ) ^ ((N : ℝ) / 4) := le_mul_of_one_le_right (by positivity) h1_le_pow
      _ ≤ (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) := hU_log_ge
  have hsplit2 : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * log ‖α n 1‖ =
      C₂ + ∑ n ∈ Finset.Icc N₁ N, ((n : ℝ) + δ) * log ‖α n 1‖ := by
    rw [hIcc_split, Finset.sum_union hdisj_split]
  have hY_ge_pow : (N : ℝ) ^ ((N : ℝ) / 4) ≤ Y := by
    have h1 : (N : ℝ) ^ ((N : ℝ) / 4) ≤ K_Y * (N : ℝ) ^ ((N : ℝ) / 4) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    have hC2_le : -C₂ ≤ |C₂| := neg_le_abs C₂
    linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (rpow_pos_of_pos hN_pos _) hY_ge_pow
  have hsum_tail_le_Y : ∑ n ∈ Finset.Icc N₁ N, ((n : ℝ) + δ) * log ‖α n 1‖ ≤ Y := by
    have hC2_le : -C₂ ≤ |C₂| := neg_le_abs C₂
    have hnn_U : 0 ≤ (1 / 2) * (U * log (1 + 1 / (N : ℝ) ^ 2)) :=
      (abs_nonneg C₂).trans hU_half_ge_C2
    linarith
  have hlogY_ge : (N : ℝ) * log (N : ℝ) / 4 ≤ log Y := by
    have h := log_le_log (rpow_pos_of_pos hN_pos _) hY_ge_pow
    rw [log_rpow hN_pos] at h
    linarith
  have hN_pow_ge : (N : ℝ) ^ (11 + ε) ≤ Y := by
    have h11 : 11 + ε ≤ (N : ℝ) / 4 := by
      have hceilR : 4 * (11 + ε) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * (11 + ε)⌉₊ ≤ N))
      linarith
    exact (rpow_le_rpow_of_exponent_le hN_gt_one.le h11).trans hY_ge_pow
  set p_exp : ℝ := (N : ℝ) ^ (-(3 + ε / 2))
  have hpiece_N2 : (N : ℝ) ^ 2 * log 2 ≤ (1 / 8) * p_exp * Y :=
    thm2_piece_N2_le hε (by omega) hN_pow_ge
  have hpiece_pref : C₁ ≤ (1 / 8) * p_exp * Y :=
    thm2_piece_pref_le hε (by omega)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈K_pref⌉₊ ≤ N))) hN_pow_ge
  have hpiece_hi := thm2_piece_hi_le hε hδ0 hY_pos hN₁_16 hN_N₁ hN₁_2
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈K_split⌉₊ ≤ N)))
    hlogY_ge hsum_tail_le_Y
  have hpiece_lo := thm2_piece_lo_le hε hY_pos hN₁_16 hN_256 hN₁_2 hN_pow_ge
  have hpref_log_le : ((D * D_seq N : ℕ) : ℝ) * ((N : ℝ) ^ 2 * log 2 +
      ∑ n ∈ Finset.Icc 1 N,
        (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) ≤
      ((1 / 2) * p_exp) * log ‖α (N + 1) 1‖ := by
    have hsum_all : (∑ n ∈ Finset.Icc 1 N,
        (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) =
        C₁ + (∑ n ∈ (Finset.Icc N₁ N).filter (fun n ↦ √Y ≤ log ‖α n 1‖),
            (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) +
          (∑ n ∈ (Finset.Icc N₁ N).filter (fun n ↦ ¬ √Y ≤ log ‖α n 1‖),
            (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖) := by
      rw [hIcc_split, Finset.sum_union hdisj_split, add_assoc]
      congr 1
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc N₁ N)
        (fun n ↦ √Y ≤ log ‖α n 1‖) _).symm
    have hinner : (N : ℝ) ^ 2 * log 2 + ∑ n ∈ Finset.Icc 1 N,
        (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖ ≤ (1 / 2) * p_exp * Y := by
      rw [hsum_all]
      linarith
    have hDDY : ((D * D_seq N : ℕ) : ℝ) * Y = log ‖α (N + 1) 1‖ :=
      mul_div_cancel₀ _ hDD_pos.ne'
    calc ((D * D_seq N : ℕ) : ℝ) * ((N : ℝ) ^ 2 * log 2 + ∑ n ∈ Finset.Icc 1 N,
            (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖)
        ≤ ((D * D_seq N : ℕ) : ℝ) * ((1 / 2) * p_exp * Y) :=
          mul_le_mul_of_nonneg_left hinner hDD_pos.le
      _ = ((1 / 2) * p_exp) * (((D * D_seq N : ℕ) : ℝ) * Y) := by ring
      _ = ((1 / 2) * p_exp) * log ‖α (N + 1) 1‖ := by rw [hDDY]
  have hpref_pos : 0 < ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
      ∏ n ∈ Finset.Icc 1 N,
        ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) := by
    refine pow_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) ?_) _
    exact Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _
  have haN1_pos : 0 < ‖α (N + 1) 1‖ := hpos (N + 1) (by omega)
  have hpref_le : ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
      ∏ n ∈ Finset.Icc 1 N,
        ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) ≤
      ‖α (N + 1) 1‖ ^ ((1 / 2) * p_exp) := by
    rw [← exp_log hpref_pos, rpow_def_of_pos haN1_pos, mul_comm (log ‖α (N + 1) 1‖)]
    refine exp_le_exp.mpr ?_
    rw [log_pow, log_mul (rpow_pos_of_pos zero_lt_two _).ne'
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne',
      log_rpow zero_lt_two, log_prod fun n hn ↦
        (rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne']
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N,
        log (‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)))) =
        ∑ n ∈ Finset.Icc 1 N,
          (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) * log ‖α n 1‖ :=
      Finset.sum_congr rfl fun n hn ↦ log_rpow (hpos n (Finset.mem_Icc.mp hn).1) _
    rw [hsum_eq]
    exact hpref_log_le
  have htail_lt : (∑' k : ℕ,
      ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) <
      ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) := by
    have h := (htail (N + 1) hN_tail).2
    simpa [Nat.add_right_comm] using h
  have hlogN_ge_8 : (8 : ℝ) ≤ log (N : ℝ) := by
    have h8_le : exp 8 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈exp 8⌉₊ ≤ N))
    rw [← log_exp 8]
    exact log_le_log (exp_pos 8) h8_le
  have hlog_ge_Y : Y ≤ log ‖α (N + 1) 1‖ := by
    have hDDY : ((D * D_seq N : ℕ) : ℝ) * Y = log ‖α (N + 1) 1‖ :=
      mul_div_cancel₀ _ hDD_pos.ne'
    rw [← hDDY]
    exact le_mul_of_one_le_left hY_pos.le hDD_ge_one
  have htail_exp_le : 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2) ≤ (1 / 2) * p_exp :=
    thm2_tail_exp_le hε hY_pos hN_pos hlogN_ge_8 hlogY_ge hlog_ge_Y
  have haN1_ge_one : 1 ≤ ‖α (N + 1) 1‖ :=
    le_trans (by norm_num) ((one_le_pow₀ one_le_two).trans (hN₁_2 (N + 1) (by omega)).le)
  have htail_lt' : (∑' k : ℕ,
      ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) <
      ‖α (N + 1) 1‖ ^ (-1 + (1 / 2) * p_exp) :=
    htail_lt.trans_le (rpow_le_rpow_of_exponent_le haN1_ge_one (by linarith))
  calc ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
          ∏ n ∈ Finset.Icc 1 N,
            ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) *
        (∑' k : ℕ,
          ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε)))
      < ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
          ∏ n ∈ Finset.Icc 1 N,
            ‖α n 1‖ ^ (((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) *
          ‖α (N + 1) 1‖ ^ (-1 + (1 / 2) * p_exp) :=
        mul_lt_mul_of_pos_left htail_lt' hpref_pos
    _ ≤ ‖α (N + 1) 1‖ ^ ((1 / 2) * p_exp) * ‖α (N + 1) 1‖ ^ (-1 + (1 / 2) * p_exp) :=
        mul_le_mul_of_nonneg_right hpref_le (rpow_nonneg haN1_pos.le _)
    _ = ‖α (N + 1) 1‖ ^ (-1 + p_exp) := by
        rw [← rpow_add haN1_pos]; congr 1; ring

end Papers.arxiv_2502_03154
