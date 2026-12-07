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

public import Papers.arxiv_2502_03154.Theorem2UpperAux

import Papers.arxiv_2502_03154.DoubleLogAux

/-!
# Upper Bound for Theorem 2: Eventually Superexponential Regime (Cases 1 and 2)

This module formalizes the first two cases of the upper bound lemma in Section 4 of *Infinite
products with algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen
(`arXiv:2502.03154v1`), verified under standard Lean axioms.

Specifically, re-exporting `thm2Z`, `thm2Z_def`, and `gamma_add_one_le_mul_factorial` from
`Papers.arxiv_2502_03154.Theorem2UpperAux`, we prove that `thm2Z` has no positive lower bound
when `2 ^ n < ‖α_{n, 1}‖` eventually, both in Case 1 (some `δ ∈ (0, 1)` gives Gamma-weighted
divergence) and in Case 2 (no `δ ∈ (0, 1)` gives Gamma-weighted divergence).

## Main declarations

- `Papers.arxiv_2502_03154.thm2Z`, `Papers.arxiv_2502_03154.thm2Z_def` (re-exported): the
  Section 4 comparison sequence `Z_N`.
- `Papers.arxiv_2502_03154.gamma_add_one_le_mul_factorial` (re-exported): elementary upper
  bound `Γ(n + δ + 1) ≤ Γ(δ + 1) * exp δ * n ^ δ * n!` for `δ ∈ [0, 1)` and `n ≥ 1`.
- `Papers.arxiv_2502_03154.lemma_upper_bound_2_case1`: Case 1 of the upper bound lemma
  (`2 ^ n < ‖α_{n, 1}‖` eventually, with `δ ∈ (0, 1)` giving Gamma-weighted divergence).
- `Papers.arxiv_2502_03154.lemma_upper_bound_2_case2`: Case 2 of the upper bound lemma
  (`2 ^ n < ‖α_{n, 1}‖` eventually, with no `δ ∈ (0, 1)` giving Gamma-weighted divergence).

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Lemma 19 (`lem:upper bound 2`, lines 1097–1210): `thm2Z`, `lemma_upper_bound_2_case1` (Case 1,
    lines 1113–1168), `lemma_upper_bound_2_case2` (Case 2, lines 1170–1210).
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set

/-! ### Factored helpers for Case 1 -/

private lemma case1_p_exp_lt_half {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN16 : 16 ≤ N) :
    (N : ℝ) ^ (-(3 + ε / 2)) < 1 / 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN16R : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  rw [rpow_neg hN_pos.le, inv_lt_comm₀ (by positivity) (by norm_num)]
  calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    _ < (N : ℝ) ^ (1 : ℝ) := by rw [rpow_one]; linarith
    _ ≤ (N : ℝ) ^ (3 + ε / 2) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private lemma case1_combine_rpow {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {δ p_exp : ℝ} (N K : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ K *
        ((∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ K) ^ (-1 + p_exp) =
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ^ K := by
  have hprod_delta_pos : 0 < ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ) :=
    Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _
  rw [← rpow_natCast (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)),
    ← rpow_mul hprod_delta_pos.le, mul_comm (K : ℝ),
    rpow_mul hprod_delta_pos.le, rpow_natCast, ← mul_pow,
    ← Real.finsetProd_rpow _ _ (fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  have han_pos : 0 < ‖α n 1‖ := hpos n (Finset.mem_Icc.mp hn).1
  rw [← rpow_mul han_pos.le, ← rpow_add han_pos]
  congr 1; ring

private lemma case1_inner_prod_lt {ε δ η' : ℝ} (hε : 0 < ε) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hη'_pos : 0 < η') {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {N₁ N : ℕ} (hN₁_16 : 16 ≤ N₁) (hN₁_N : N₁ ≤ N)
    (hN₁_2 : ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    (hN_ge_δ : (4 / δ) ^ (1 / (2 + ε / 2)) ≤ (N : ℝ))
    (hN_ge_log : (2 / δ) * (log ((∏ n ∈ Finset.Ico 1 N₁,
        max (‖α n 1‖ ^ (-1 : ℝ)) (‖α n 1‖ ^ ((N₁ : ℝ) + 1))) / η') / log 2 + 1) ≤ (N : ℝ)) :
    (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * (N : ℝ) ^ (-(3 + ε / 2)))) < η' := by
  have hδ_pos : 0 < δ := hδ.1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge_16 : (16 : ℝ) ≤ N := by exact_mod_cast (hN₁_16.trans hN₁_N)
  set p_exp : ℝ := (N : ℝ) ^ (-(3 + ε / 2))
  have hp_lt_half : p_exp < 1 / 2 := case1_p_exp_lt_half hε (hN₁_16.trans hN₁_N)
  set M_pref : ℝ := ∏ n ∈ Finset.Ico 1 N₁, max (‖α n 1‖ ^ (-1 : ℝ)) (‖α n 1‖ ^ ((N₁ : ℝ) + 1))
  have hM_pref_pos : 0 < M_pref :=
    Finset.prod_pos fun n hn ↦
      lt_of_lt_of_le (rpow_pos_of_pos (hpos n (Finset.mem_Ico.mp hn).1) _) (le_max_left _ _)
  have hIcc_split : Finset.Icc 1 N = Finset.Ico 1 N₁ ∪ Finset.Icc N₁ N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 N₁) (Finset.Icc N₁ N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2; omega
  rw [hIcc_split, Finset.prod_union hdisj]
  have hpref_le : (∏ n ∈ Finset.Ico 1 N₁, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ≤ M_pref := by
    refine Finset.prod_le_prod₀
      (fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Ico.mp hn).1).le _) fun n hn ↦ ?_
    have hn_lt : n < N₁ := (Finset.mem_Ico.mp hn).2
    have han_pos : 0 < ‖α n 1‖ := hpos n (Finset.mem_Ico.mp hn).1
    have he_ge : (-1 : ℝ) ≤ -δ + ((n : ℝ) + δ) * p_exp := by
      have : 0 ≤ ((n : ℝ) + δ) * p_exp := by positivity
      linarith [hδ.2]
    have he_le : -δ + ((n : ℝ) + δ) * p_exp ≤ (N₁ : ℝ) + 1 := by
      have hnR : (n : ℝ) ≤ N₁ := by exact_mod_cast hn_lt.le
      have : ((n : ℝ) + δ) * p_exp ≤ ((n : ℝ) + δ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [hδ.1, hδ.2]
    rcases le_or_gt 1 ‖α n 1‖ with hge1 | hlt1
    · exact (rpow_le_rpow_of_exponent_le hge1 he_le).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_exponent_ge han_pos hlt1.le he_ge).trans (le_max_left _ _)
  have hN_delta_bound : ((N : ℝ) + δ) * p_exp ≤ δ / 2 := by
    have hpow : 4 / δ ≤ (N : ℝ) ^ (2 + ε / 2) := by
      calc 4 / δ = ((4 / δ) ^ (1 / (2 + ε / 2))) ^ (2 + ε / 2) := by
            rw [← rpow_mul (by positivity), one_div_mul_cancel (by positivity), rpow_one]
        _ ≤ (N : ℝ) ^ (2 + ε / 2) := rpow_le_rpow (by positivity) hN_ge_δ (by positivity)
    have h2N : (N : ℝ) + δ ≤ 2 * (N : ℝ) := by linarith [hδ.2]
    calc ((N : ℝ) + δ) * p_exp
        ≤ (2 * (N : ℝ)) * p_exp := mul_le_mul_of_nonneg_right h2N (by positivity)
      _ = 2 / (N : ℝ) ^ (2 + ε / 2) := by
          dsimp [p_exp]
          rw [rpow_neg hN_pos.le, show 3 + ε / 2 = 1 + (2 + ε / 2) by ring,
            rpow_add hN_pos, rpow_one, mul_inv]
          field_simp [hN_pos.ne']
      _ ≤ 2 / (4 / δ) := div_le_div_of_nonneg_left zero_le_two (by positivity) hpow
      _ = δ / 2 := by field_simp [hδ_pos.ne']; ring
  have htail_le : (∏ n ∈ Finset.Icc N₁ N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ≤
      (2 : ℝ) ^ (-(δ / 2) * (N : ℝ)) := by
    have hmemN : N ∈ Finset.Icc N₁ N := Finset.mem_Icc.mpr ⟨hN₁_N, le_rfl⟩
    have hle_single : (∏ n ∈ Finset.Icc N₁ N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ≤
        ‖α N 1‖ ^ (-δ + ((N : ℝ) + δ) * p_exp) := by
      rw [← Finset.mul_prod_erase _ _ hmemN]
      refine mul_le_of_le_one_right (rpow_nonneg (hpos N hN1).le _) ?_
      refine Finset.prod_le_one₀ (fun n hn ↦ rpow_nonneg (hpos n (by
        have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1; omega)).le _) fun n hn ↦ ?_
      have hn_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)
      have han_ge_one : 1 ≤ ‖α n 1‖ := (one_le_pow₀ one_le_two).trans (hN₁_2 n hn_mem.1).le
      have hexp_np : -δ + ((n : ℝ) + δ) * p_exp ≤ 0 := by
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn_mem.2
        have : ((n : ℝ) + δ) * p_exp ≤ ((N : ℝ) + δ) * p_exp :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      exact rpow_le_one_of_one_le_of_nonpos han_ge_one hexp_np
    have haN_gt : (2 : ℝ) ^ N < ‖α N 1‖ := hN₁_2 N hN₁_N
    have haN_ge_one : 1 ≤ ‖α N 1‖ := (one_le_pow₀ one_le_two).trans haN_gt.le
    calc (∏ n ∈ Finset.Icc N₁ N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp))
        ≤ ‖α N 1‖ ^ (-δ + ((N : ℝ) + δ) * p_exp) := hle_single
      _ ≤ ‖α N 1‖ ^ (-(δ / 2)) := rpow_le_rpow_of_exponent_le haN_ge_one (by linarith)
      _ ≤ ((2 : ℝ) ^ N) ^ (-(δ / 2)) :=
          rpow_le_rpow_of_nonpos (by positivity) haN_gt.le (by linarith)
      _ = (2 : ℝ) ^ (-(δ / 2) * (N : ℝ)) := by
          rw [← rpow_natCast (2 : ℝ) N, ← rpow_mul zero_le_two, mul_comm]
  have hM_mul_lt : M_pref * (2 : ℝ) ^ (-(δ / 2) * (N : ℝ)) < η' := by
    have hlog_lt : log (M_pref / η') < (δ / 2) * (N : ℝ) * log 2 := by
      have h1 : log (M_pref / η') / log 2 < (δ / 2) * (N : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN_ge_log (by positivity : 0 ≤ δ / 2)
        rw [show (δ / 2) * ((2 / δ) * (log (M_pref / η') / log 2 + 1)) =
          log (M_pref / η') / log 2 + 1 by field_simp [hδ_pos.ne']] at h
        linarith
      exact (div_lt_iff₀ (log_pos one_lt_two)).mp h1
    have hexp_lt : M_pref / η' < (2 : ℝ) ^ ((δ / 2) * (N : ℝ)) := by
      rw [← exp_log (div_pos hM_pref_pos hη'_pos), rpow_def_of_pos zero_lt_two, mul_comm (log 2)]
      exact exp_lt_exp.mpr hlog_lt
    rw [rpow_def_of_pos zero_lt_two, show log 2 * (-(δ / 2) * (N : ℝ)) =
      -(log 2 * ((δ / 2) * (N : ℝ))) by ring, exp_neg, ← rpow_def_of_pos zero_lt_two]
    rw [div_lt_iff₀ hη'_pos] at hexp_lt
    calc M_pref * ((2 : ℝ) ^ ((δ / 2) * (N : ℝ)))⁻¹
        = M_pref / (2 : ℝ) ^ ((δ / 2) * (N : ℝ)) := (div_eq_mul_inv _ _).symm
      _ < η' := (div_lt_iff₀ (rpow_pos_of_pos zero_lt_two _)).mpr (by linarith)
  calc (∏ n ∈ Finset.Ico 1 N₁, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) *
          (∏ n ∈ Finset.Icc N₁ N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp))
      ≤ M_pref * (2 : ℝ) ^ (-(δ / 2) * (N : ℝ)) :=
        mul_le_mul hpref_le htail_le
          (Finset.prod_nonneg fun n hn ↦
            rpow_nonneg (hpos n (by have := (Finset.mem_Icc.mp hn).1; omega)).le _)
          hM_pref_pos.le
    _ < η' := hM_mul_lt

/-! ### Case 1 -/

/-- Case 1 of the superexponential upper bound lemma: if `2 ^ n < ‖α_{n, 1}‖` eventually and some
`δ ∈ (0, 1)` yields Gamma-weighted root divergence, then `thm2Z D D_seq ε α N` takes arbitrarily
small values for arbitrarily large `N ≥ 1`. -/
theorem lemma_upper_bound_2_case1 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (h2 : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    (hδ_lim : ∃ δ ∈ Ioo (0 : ℝ) 1,
      Filter.limsup (fun n : ℕ ↦
        ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
          ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ thm2Z D D_seq ε α N < η := by
  intro η hη M
  by_cases hα1 : ‖α 1 1‖ = 0
  · refine ⟨max M 1, le_max_left _ _, le_max_right _ _, ?_⟩
    rw [thm2Z_eq_zero_of_norm_one_eq_zero hD hD_seq hε hα1 (le_max_right _ _)]
    exact hη
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖ := fun n hn ↦
    lt_of_lt_of_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα1))
      (mono_from_step_one hmono le_rfl hn)
  obtain ⟨δ, hδ_mem, hlim⟩ := hδ_lim
  have hδ_Ico : δ ∈ Ico (0 : ℝ) 1 := ⟨hδ_mem.1.le, hδ_mem.2⟩
  obtain ⟨N₁_raw, hN₁_raw⟩ := h2
  let N₁ : ℕ := max N₁_raw 16
  have hN₁_16 : 16 ≤ N₁ := le_max_right _ _
  have hN₁_2 : ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖ :=
    fun n hn ↦ hN₁_raw n ((le_max_left _ _).trans hn)
  obtain ⟨N₀, _, hhelper⟩ := upper_bound_2_sqrt_split hD hD_seq hε hmono hpos ⟨N₁, hN₁_2⟩ hδ_Ico
  have hlim' : Filter.limsup (fun n : ℕ ↦
      (((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + 1 + δ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)))) : ℝ) : EReal)) Filter.atTop = ⊤ := by
    convert hlim using 2
    ext n; congr 4; ring_nf
  have hinf := infinite_jump_and_prod_lt_of_limsup_eq_top hδ_Ico hD hD_seq hpos hlim'
  rw [Set.infinite_iff_exists_gt] at hinf
  set M_pref : ℝ := ∏ n ∈ Finset.Ico 1 N₁, max (‖α n 1‖ ^ (-1 : ℝ)) (‖α n 1‖ ^ ((N₁ : ℝ) + 1))
  set η' : ℝ := min 1 η
  have hη'_pos : 0 < η' := lt_min zero_lt_one hη
  let N_δ : ℕ := max (⌈(4 / δ) ^ (1 / (2 + ε / 2))⌉₊ + 1)
    (⌈(2 / δ) * (log (M_pref / η') / log 2 + 1)⌉₊ + 1)
  obtain ⟨N, ⟨hN1, -, hN_jump⟩, hN_gt⟩ := hinf (max (max M N₀) (max N₁ N_δ))
  have hN_M : M ≤ N := by omega
  have hN_N₀ : N₀ ≤ N := by omega
  have hN_N₁ : N₁ ≤ N := by omega
  have hN_Nδ : N_δ ≤ N := by omega
  refine ⟨N, hN_M, hN1, ?_⟩
  set p_exp : ℝ := (N : ℝ) ^ (-(3 + ε / 2))
  have hexp_neg : -1 + p_exp < 0 := by
    linarith [case1_p_exp_lt_half hε (hN₁_16.trans hN_N₁)]
  have hprod_pos : 0 < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) :=
    pow_pos (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _) _
  have hZ_lt : thm2Z D D_seq ε α N <
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
        ‖α (N + 1) 1‖ ^ (-1 + p_exp) := by
    rw [thm2Z_eq_prod_mul_helper hpos N]
    exact mul_lt_mul_of_pos_left (hhelper N hN_N₀ hN_jump) hprod_pos
  have hprod_delta_pos : 0 < ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ) :=
    Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _
  have hbase_le : (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ (D * D_seq N) <
      ‖α (N + 1) 1‖ := by
    have hδ0 : 0 ≤ δ := hδ_mem.1.le
    have h1 : (1 : ℝ) ≤ (1 + 1 / (N : ℝ) ^ 2) ^
        ((D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
          ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) :=
      one_le_rpow (le_add_of_nonneg_right (by positivity))
        (mul_nonneg (mul_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    exact (pow_le_pow_left₀ hprod_delta_pos.le
      (le_mul_of_one_le_left hprod_delta_pos.le h1) _).trans_lt hN_jump
  have haN1_rpow_lt : ‖α (N + 1) 1‖ ^ (-1 + p_exp) <
      ((∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ (D * D_seq N)) ^ (-1 + p_exp) :=
    rpow_lt_rpow_of_neg (pow_pos hprod_delta_pos _) hbase_le hexp_neg
  have hcombine := case1_combine_rpow hpos (δ := δ) (p_exp := p_exp) N (D * D_seq N)
  have hN_ge_log : (2 / δ) * (log (M_pref / η') / log 2 + 1) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega :
      ⌈(2 / δ) * (log (M_pref / η') / log 2 + 1)⌉₊ ≤ N))
  have hinner_lt : (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) < η' :=
    case1_inner_prod_lt hε hδ_mem hη'_pos hpos hN₁_16 hN_N₁ hN₁_2
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(4 / δ) ^ (1 / (2 + ε / 2))⌉₊ ≤ N)))
      hN_ge_log
  have hDD_ge1 : 1 ≤ D * D_seq N := Nat.mul_pos (by omega) (by have := hD_seq N hN1; omega)
  have hpow_le : (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ^ (D * D_seq N) ≤
      ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp) :=
    pow_le_of_le_one
      (Finset.prod_nonneg fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _)
      (hinner_lt.le.trans (min_le_left 1 η)) (by omega)
  calc thm2Z D D_seq ε α N
      < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
          ‖α (N + 1) 1‖ ^ (-1 + p_exp) := hZ_lt
    _ < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
          ((∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + δ)) ^ (D * D_seq N)) ^ (-1 + p_exp) :=
        mul_lt_mul_of_pos_left haN1_rpow_lt hprod_pos
    _ = (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp)) ^ (D * D_seq N) := hcombine
    _ ≤ ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (-δ + ((n : ℝ) + δ) * p_exp) := hpow_le
    _ < η' := hinner_lt
    _ ≤ η := min_le_right 1 η

/-! ### Factored helpers for Case 2 -/

private lemma case2_combine_rpow {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {U₀ p_exp : ℝ} (N K : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ K *
        (((1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
          ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ K) ^ (-1 + p_exp) =
      ((1 + 1 / (N : ℝ) ^ 2) ^ (U₀ * (-1 + p_exp)) *
        ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) * p_exp)) ^ K := by
  have hfac_pos : 0 < (1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
      ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ) :=
    mul_pos (rpow_pos_of_pos (by positivity) _)
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _)
  rw [← rpow_natCast ((1 + 1 / (N : ℝ) ^ 2) ^ U₀ * ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)),
    ← rpow_mul hfac_pos.le, mul_comm (K : ℝ),
    rpow_mul hfac_pos.le, rpow_natCast, ← mul_pow]
  congr 1
  rw [mul_rpow (rpow_pos_of_pos (by positivity) _).le
    (Finset.prod_nonneg fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _),
    ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / (N : ℝ) ^ 2),
    ← Real.finsetProd_rpow _ _ (fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _),
    ← mul_assoc, mul_comm (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)), mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun n hn ↦ ?_
  have han_pos : 0 < ‖α n 1‖ := hpos n (Finset.mem_Icc.mp hn).1
  rw [← rpow_mul han_pos.le, ← rpow_add han_pos]
  congr 1; ring

private lemma case2_log_inner_eq {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {U₀ p_exp : ℝ} (N : ℕ) :
    log ((1 + 1 / (N : ℝ) ^ 2) ^ (U₀ * (-1 + p_exp)) *
        ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) * p_exp)) =
      U₀ * (-1 + p_exp) * log (1 + 1 / (N : ℝ) ^ 2) +
        p_exp * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * log ‖α n 1‖ := by
  rw [log_mul (rpow_pos_of_pos (by positivity) _).ne'
    (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne',
    log_rpow (by positivity), log_prod fun n hn ↦
      (rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _).ne', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [log_rpow (hpos n (Finset.mem_Icc.mp hn).1)]
  ring

private lemma case2_neg_term_le {U₀ p_exp : ℝ} (hU₀_pos : 0 < U₀) (hp_lt_half : p_exp < 1 / 2)
    {N : ℕ} (hN1 : 1 ≤ N) :
    U₀ * (-1 + p_exp) * log (1 + 1 / (N : ℝ) ^ 2) ≤ -(1 / 4) * (U₀ / (N : ℝ) ^ 2) := by
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog_ge : 1 / (2 * (N : ℝ) ^ 2) ≤ log (1 + 1 / (N : ℝ) ^ 2) := by
    have hx1 : 1 / (N : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h := half_mul_le_log_one_add (by positivity) hx1
    linarith [show (1 / (N : ℝ) ^ 2) / 2 = 1 / (2 * (N : ℝ) ^ 2) by ring]
  have h2 : (1 / 2 : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) ≤ (1 - p_exp) * log (1 + 1 / (N : ℝ) ^ 2) :=
    mul_le_mul (by linarith) hlog_ge (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 hU₀_pos.le
  linarith [
    show U₀ * ((1 / 2 : ℝ) * (1 / (2 * (N : ℝ) ^ 2))) = (1 / 4) * (U₀ / (N : ℝ) ^ 2) by ring,
    show U₀ * (-1 + p_exp) * log (1 + 1 / (N : ℝ) ^ 2) =
      -(U₀ * ((1 - p_exp) * log (1 + 1 / (N : ℝ) ^ 2))) by ring]

private lemma case2_cube_le_succ_factorial {N : ℕ} (hN4 : 4 ≤ N) :
    (N : ℝ) ^ 3 ≤ (((N + 1).factorial : ℕ) : ℝ) := by
  have hrec : (N + 1).factorial = (N + 1) * (N * ((N - 1) * (N - 2).factorial)) := by
    have h1 : N + 1 = (N - 2) + 3 := by omega
    have h2 : N = (N - 2) + 2 := by omega
    have h3 : N - 1 = (N - 2) + 1 := by omega
    conv_lhs => rw [h1]
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ← h2, ← h3]
  have hfac2 : 2 ≤ (N - 2).factorial :=
    (by decide : 2 ≤ (2 : ℕ).factorial).trans (Nat.factorial_le (by omega))
  have h4 : (N - 1) * N * (N + 1) * 2 ≤ (N + 1).factorial := by
    rw [hrec]
    nlinarith
  have h4R : ((N - 1 : ℕ) : ℝ) * (N : ℝ) * ((N + 1 : ℕ) : ℝ) * 2 ≤
      (((N + 1).factorial : ℕ) : ℝ) := by exact_mod_cast h4
  have hsubR : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hsubR] at h4R
  push_cast at h4R
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hsq : (N : ℝ) ^ 2 ≤ 2 * (((N : ℝ) - 1) * ((N : ℝ) + 1)) := by nlinarith
  have hcube : (N : ℝ) ^ 3 ≤ ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) * 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ N)
    linarith [show (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 by ring,
      show (N : ℝ) * (2 * (((N : ℝ) - 1) * ((N : ℝ) + 1))) =
        ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) * 2 by ring]
  exact hcube.trans h4R

private lemma case2_main_sum_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε δ B : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1) (hδ_le_eps : δ ≤ ε / 4) (hB_gt_1 : 1 < B) {α : ℕ → ℕ → ℂ}
    {N₃ N : ℕ} (hN₃_1 : 1 ≤ N₃) (hN16 : 16 ≤ N)
    (hlog_a_le : ∀ n : ℕ, N₃ ≤ n →
      log ‖α n 1‖ ≤ log B * ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)))
    (hN_ge_Cδ : (16 * (log B * (Gamma (δ + 1) * exp δ))) ^ (4 / ε) ≤ (N : ℝ)) :
    (N : ℝ) ^ (-(3 + ε / 2)) * (∑ n ∈ Finset.Icc N₃ N, (n : ℝ) * log ‖α n 1‖) ≤
      (1 / 16) * (((D : ℝ) ^ N * (((N + 1).factorial : ℕ) : ℝ) *
        ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hlogB_pos : 0 < log B := log_pos hB_gt_1
  set C_δ : ℝ := log B * (Gamma (δ + 1) * exp δ)
  have hCδ_pos : 0 < C_δ :=
    mul_pos hlogB_pos (mul_pos (Gamma_pos_of_pos (by linarith)) (exp_pos δ))
  set U₀ : ℝ := (D : ℝ) ^ N * (((N + 1).factorial : ℕ) : ℝ) *
    ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
  have hDP_nn : 0 ≤ (D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hU₀_pos : 0 < U₀ := by
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
      Finset.prod_pos fun i hi ↦ by exact_mod_cast hD_seq i (Finset.mem_Icc.mp hi).1
    dsimp [U₀]; positivity
  have hterm_le : ∀ n ∈ Finset.Icc N₃ N,
      (n : ℝ) * log ‖α n 1‖ ≤
        C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
          ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ)) := by
    intro n hn
    have hn_mem := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hG_le := gamma_add_one_le_mul_factorial ⟨hδ_pos.le, hδ_lt_one⟩ hn1
    have hG_le_N : Gamma ((n : ℝ) + δ + 1) ≤
        Gamma (δ + 1) * exp δ * (N : ℝ) ^ δ * (N.factorial : ℝ) := by
      have hnr : (n : ℝ) ^ δ ≤ (N : ℝ) ^ δ :=
        rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_mem.2) hδ_pos.le
      have hnf : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hn_mem.2
      have hG_nn : 0 ≤ Gamma (δ + 1) * exp δ :=
        mul_nonneg (Gamma_pos_of_pos (by linarith)).le (exp_pos δ).le
      exact hG_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hnr hG_nn) hnf
        (Nat.cast_nonneg _) (by positivity))
    have hDn : (D : ℝ) ^ n ≤ (D : ℝ) ^ N := pow_le_pow_right₀ (by exact_mod_cast hD) hn_mem.2
    have hPn : (∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) ≤
        ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
      prod_Icc_le_prod_Icc_D_seq hD_seq (Nat.sub_le_sub_right hn_mem.2 1)
    have hlog_n : log ‖α n 1‖ ≤ C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
        ((N : ℝ) ^ δ * (N.factorial : ℝ)) := by
      have h1 := hlog_a_le n hn_mem.1
      have h2 : (D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
          ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) ≤
          (D : ℝ) ^ N * (Gamma (δ + 1) * exp δ * (N : ℝ) ^ δ * (N.factorial : ℝ)) *
            ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
        mul_le_mul (mul_le_mul hDn hG_le_N (Gamma_pos_of_pos (by positivity)).le (by positivity))
          hPn (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      calc log ‖α n 1‖
          ≤ log B * ((D : ℝ) ^ N * (Gamma (δ + 1) * exp δ * (N : ℝ) ^ δ * (N.factorial : ℝ)) *
              ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hlogB_pos.le)
        _ = C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
              ((N : ℝ) ^ δ * (N.factorial : ℝ)) := by dsimp [C_δ]; ring
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn_mem.2
    calc (n : ℝ) * log ‖α n 1‖
        ≤ (n : ℝ) * (C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) ^ δ * (N.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg n)
      _ ≤ (N : ℝ) * (C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) ^ δ * (N.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right hnN (mul_nonneg (mul_nonneg hCδ_pos.le hDP_nn) (by positivity))
      _ = C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ)) := by ring
  have hcard_le : ((Finset.Icc N₃ N).card : ℝ) ≤ (N : ℝ) := by
    have hsub : Finset.Icc N₃ N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left hN₃_1
    have hc : (Finset.Icc N₃ N).card ≤ N := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact_mod_cast hc
  have hsum_le : (∑ n ∈ Finset.Icc N₃ N, (n : ℝ) * log ‖α n 1‖) ≤
      C_δ * (N : ℝ) ^ (1 + δ) * U₀ := by
    have hN2_div : (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ)) ≤
        (N : ℝ) ^ (1 + δ) * (((N + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [rpow_add hN_pos, rpow_one]
      have : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have hnn : 0 ≤ (N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ) := by positivity
      nlinarith
    calc (∑ n ∈ Finset.Icc N₃ N, (n : ℝ) * log ‖α n 1‖)
        ≤ ∑ _n ∈ Finset.Icc N₃ N,
            C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
              ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ)) := Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc N₃ N).card : ℝ) *
            (C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
              ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ))) := by simp
      _ ≤ (N : ℝ) * (C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) * ((N : ℝ) * (N : ℝ) ^ δ * (N.factorial : ℝ))) := by ring
      _ ≤ C_δ * ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
            ((N : ℝ) ^ (1 + δ) * (((N + 1).factorial : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hN2_div (mul_nonneg hCδ_pos.le hDP_nn)
      _ = C_δ * (N : ℝ) ^ (1 + δ) * U₀ := by dsimp [U₀]; ring
  have hcoeff_le : (N : ℝ) ^ (-(3 + ε / 2)) * (C_δ * (N : ℝ) ^ (1 + δ)) ≤
      (1 / 16) / (N : ℝ) ^ 2 := by
    have hN_eps : 16 * C_δ ≤ (N : ℝ) ^ (ε / 4) := by
      calc 16 * C_δ = ((16 * C_δ) ^ (4 / ε)) ^ (ε / 4) := by
            rw [← rpow_mul (by positivity), show (4 / ε) * (ε / 4) = 1 by field_simp, rpow_one]
        _ ≤ (N : ℝ) ^ (ε / 4) := rpow_le_rpow (by positivity) hN_ge_Cδ (by positivity)
    have hexp_le : (N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (1 + δ) ≤ (N : ℝ) ^ (-(2 + ε / 4)) := by
      rw [← rpow_add hN_pos]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (N : ℝ) ^ (-(3 + ε / 2)) * (C_δ * (N : ℝ) ^ (1 + δ))
        = C_δ * ((N : ℝ) ^ (-(3 + ε / 2)) * (N : ℝ) ^ (1 + δ)) := by ring
      _ ≤ C_δ * (N : ℝ) ^ (-(2 + ε / 4)) := mul_le_mul_of_nonneg_left hexp_le hCδ_pos.le
      _ = (16 * C_δ) * (1 / 16) * ((N : ℝ) ^ (-(ε / 4)) / (N : ℝ) ^ 2) := by
          rw [show -(2 + ε / 4) = -(ε / 4) + (-2) by ring, rpow_add hN_pos,
            show (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ by rw [rpow_neg hN_pos.le]; norm_num]
          ring
      _ ≤ (N : ℝ) ^ (ε / 4) * (1 / 16) * ((N : ℝ) ^ (-(ε / 4)) / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_eps (by norm_num))
            (by positivity)
      _ = (1 / 16) / (N : ℝ) ^ 2 := by
          rw [show (N : ℝ) ^ (ε / 4) * (1 / 16) * ((N : ℝ) ^ (-(ε / 4)) / (N : ℝ) ^ 2) =
            ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (-(ε / 4))) * ((1 / 16) / (N : ℝ) ^ 2) by ring,
            ← rpow_add hN_pos, add_neg_cancel, rpow_zero, one_mul]
  calc (N : ℝ) ^ (-(3 + ε / 2)) * (∑ n ∈ Finset.Icc N₃ N, (n : ℝ) * log ‖α n 1‖)
      ≤ (N : ℝ) ^ (-(3 + ε / 2)) * (C_δ * (N : ℝ) ^ (1 + δ) * U₀) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((N : ℝ) ^ (-(3 + ε / 2)) * (C_δ * (N : ℝ) ^ (1 + δ))) * U₀ := by ring
    _ ≤ ((1 / 16) / (N : ℝ) ^ 2) * U₀ := mul_le_mul_of_nonneg_right hcoeff_le hU₀_pos.le
    _ = (1 / 16) * (U₀ / (N : ℝ) ^ 2) := by ring

/-! ### Case 2 -/

/-- Case 2 of the superexponential upper bound lemma: if `2 ^ n < ‖α_{n, 1}‖` eventually, the
factorial-weighted root `limsup` is `⊤`, and no `δ ∈ (0, 1)` yields Gamma-weighted root
divergence, then `thm2Z D D_seq ε α N` takes arbitrarily small values for arbitrarily large
`N ≥ 1`. -/
theorem lemma_upper_bound_2_case2 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hlimsup : Filter.limsup (fun n : ℕ ↦
      ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * (n.factorial : ℝ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤)
    (h2 : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖)
    (hno_δ : ∀ δ ∈ Ioo (0 : ℝ) 1,
      Filter.limsup (fun n : ℕ ↦
        ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
          ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop < ⊤) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ thm2Z D D_seq ε α N < η := by
  intro η hη M
  by_cases hα1 : ‖α 1 1‖ = 0
  · refine ⟨max M 1, le_max_left _ _, le_max_right _ _, ?_⟩
    rw [thm2Z_eq_zero_of_norm_one_eq_zero hD hD_seq hε hα1 (le_max_right _ _)]
    exact hη
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖ := fun n hn ↦
    lt_of_lt_of_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα1))
      (mono_from_step_one hmono le_rfl hn)
  set δ : ℝ := min (1 / 4) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨B, hB_gt_1, N₃_raw, hN₃_raw⟩ :=
    eventually_lt_of_limsup_lt_top (hno_δ δ ⟨hδ_pos, hδ_lt_one⟩)
  let N₃ : ℕ := max N₃_raw 1
  have hN₃_1 : 1 ≤ N₃ := le_max_right _ _
  have hlog_a_le : ∀ n : ℕ, N₃ ≤ n →
      log ‖α n 1‖ ≤ log B * ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) := by
    intro n hn
    set W_δ : ℝ := (D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
      ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)
    have hW_pos : 0 < W_δ := by
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
      have hG_pos : 0 < Gamma ((n : ℝ) + δ + 1) := Gamma_pos_of_pos (by positivity)
      have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) :=
        Finset.prod_pos fun i hi ↦ by exact_mod_cast hD_seq i (Finset.mem_Icc.mp hi).1
      dsimp [W_δ]; positivity
    have hlt := hN₃_raw n ((le_max_left _ _).trans hn)
    have hlog_lt := log_lt_log (rpow_pos_of_pos (hpos n (by omega)) _) hlt
    rw [log_rpow (hpos n (by omega)), one_div_mul_eq_div, div_lt_iff₀ hW_pos] at hlog_lt
    linarith
  have h0_Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨N₀, hN₀_16, hhelper⟩ := upper_bound_2_sqrt_split hD hD_seq hε hmono hpos h2 h0_Ico
  have hlim0 : Filter.limsup (fun n : ℕ ↦
      (((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + 1 + 0) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)))) : ℝ) : EReal)) Filter.atTop = ⊤ := by
    convert hlimsup using 2
    ext n
    rw [add_zero, Gamma_nat_eq_factorial]
  have hinf := infinite_jump_and_prod_lt_of_limsup_eq_top h0_Ico hD hD_seq hpos hlim0
  rw [Set.infinite_iff_exists_gt] at hinf
  set C₃ : ℝ := ∑ n ∈ Finset.Ico 1 N₃, (n : ℝ) * log ‖α n 1‖
  set C_δ : ℝ := log B * (Gamma (δ + 1) * exp δ)
  let N_bnd : ℕ := max (max (⌈(16 * C_δ) ^ (4 / ε)⌉₊ + 1) (⌈16 * |C₃|⌉₊ + 1))
    (⌈8 * max 0 (-log η)⌉₊ + 1)
  obtain ⟨N, ⟨hN1, -, hN_jump⟩, hN_gt⟩ := hinf (max (max M N₀) (max N₃ N_bnd))
  have hN_M : M ≤ N := by omega
  have hN_N₀ : N₀ ≤ N := by omega
  have hN_N₃ : N₃ ≤ N := by omega
  have hN_bnd : N_bnd ≤ N := by omega
  have hN16 : 16 ≤ N := by omega
  refine ⟨N, hN_M, hN1, ?_⟩
  set p_exp : ℝ := (N : ℝ) ^ (-(3 + ε / 2))
  have hp_lt_half : p_exp < 1 / 2 := case1_p_exp_lt_half hε hN16
  have hexp_neg : -1 + p_exp < 0 := by linarith
  set U₀ : ℝ := (D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + 0) *
    ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
  have hU₀_eq : U₀ = (D : ℝ) ^ N * (((N + 1).factorial : ℕ) : ℝ) *
      ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) := by
    dsimp [U₀]
    rw [add_zero, Gamma_nat_eq_factorial]
  have hU₀_ge_fac : (((N + 1).factorial : ℕ) : ℝ) ≤ U₀ := by
    rw [hU₀_eq]
    have hDn : (1 : ℝ) ≤ (D : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hD)
    have hPn : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) := prod_Icc_ge_one hD_seq _
    calc (((N + 1).factorial : ℕ) : ℝ)
        ≤ (D : ℝ) ^ N * (((N + 1).factorial : ℕ) : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hDn
      _ ≤ (D : ℝ) ^ N * (((N + 1).factorial : ℕ) : ℝ) *
            ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
          le_mul_of_one_le_right (by positivity) hPn
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _)) hU₀_ge_fac
  have hprod_pos : 0 < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) :=
    pow_pos (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _) _
  have hZ_lt : thm2Z D D_seq ε α N <
      (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
        ‖α (N + 1) 1‖ ^ (-1 + p_exp) := by
    rw [thm2Z_eq_prod_mul_helper hpos N]
    exact mul_lt_mul_of_pos_left (hhelper N hN_N₀ hN_jump) hprod_pos
  have hprod_0_eq : (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) + 0)) =
      ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ) := by simp
  have hbase_pos : 0 < ((1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
      ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) :=
    pow_pos (mul_pos (rpow_pos_of_pos (by positivity) _)
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _)) _
  have hjump' : ((1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
      ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) < ‖α (N + 1) 1‖ := by
    simpa [U₀, hprod_0_eq] using hN_jump
  have haN1_rpow_lt : ‖α (N + 1) 1‖ ^ (-1 + p_exp) <
      (((1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
        ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N)) ^ (-1 + p_exp) :=
    rpow_lt_rpow_of_neg hbase_pos hjump' hexp_neg
  set inner : ℝ := (1 + 1 / (N : ℝ) ^ 2) ^ (U₀ * (-1 + p_exp)) *
    ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ ((n : ℝ) * p_exp)
  have hinner_pos : 0 < inner :=
    mul_pos (rpow_pos_of_pos (by positivity) _)
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _)
  have hcombine := case2_combine_rpow hpos (U₀ := U₀) (p_exp := p_exp) N (D * D_seq N)
  have hlog_inner := case2_log_inner_eq hpos (U₀ := U₀) (p_exp := p_exp) N
  have hterm_neg := case2_neg_term_le hU₀_pos hp_lt_half hN1
  have hIcc_split : Finset.Icc 1 N = Finset.Ico 1 N₃ ∪ Finset.Icc N₃ N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 1 N₃) (Finset.Icc N₃ N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hsum_main_le : p_exp * (∑ n ∈ Finset.Icc N₃ N, (n : ℝ) * log ‖α n 1‖) ≤
      (1 / 16) * (U₀ / (N : ℝ) ^ 2) := by
    rw [hU₀_eq]
    exact case2_main_sum_le hD hD_seq hε hδ_pos hδ_lt_one hδ_le_eps hB_gt_1 hN₃_1 hN16
      hlog_a_le ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(16 * C_δ) ^ (4 / ε)⌉₊ ≤ N)))
  have hU₀_div_ge_N : (N : ℝ) ≤ U₀ / (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (N : ℝ) * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by ring
      _ ≤ (((N + 1).factorial : ℕ) : ℝ) := case2_cube_le_succ_factorial (by omega)
      _ ≤ U₀ := hU₀_ge_fac
  have hsum_pref_le : p_exp * C₃ ≤ (1 / 16) * (U₀ / (N : ℝ) ^ 2) := by
    have h16C : 16 * |C₃| ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 * |C₃|⌉₊ ≤ N))
    calc p_exp * C₃
        ≤ p_exp * |C₃| := mul_le_mul_of_nonneg_left (le_abs_self C₃) (by positivity)
      _ ≤ 1 * |C₃| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C₃)
      _ ≤ (1 / 16) * (N : ℝ) := by linarith
      _ ≤ (1 / 16) * (U₀ / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hU₀_div_ge_N (by norm_num)
  have hlog_inner_le : log inner ≤ -((N : ℝ) / 8) := by
    have h1 : log inner ≤ -(1 / 8) * (U₀ / (N : ℝ) ^ 2) := by
      rw [hlog_inner, hIcc_split, Finset.sum_union hdisj, mul_add]
      linarith
    linarith
  have hinner_lt_η : inner < η := by
    have hN_gt_log : 8 * max 0 (-log η) < (N : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈8 * max 0 (-log η)⌉₊ < N))
    have hlog_lt : log inner < log η := by
      have : -log η ≤ max 0 (-log η) := le_max_right _ _
      linarith
    rw [← exp_log hinner_pos, ← exp_log hη]
    exact exp_lt_exp.mpr hlog_lt
  have hinner_le_one : inner ≤ 1 := by
    rw [← exp_log hinner_pos, ← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hDD_ge1 : 1 ≤ D * D_seq N := Nat.mul_pos (by omega) (by have := hD_seq N hN1; omega)
  have hpow_le : inner ^ (D * D_seq N) ≤ inner :=
    pow_le_of_le_one hinner_pos.le hinner_le_one (by omega)
  calc thm2Z D D_seq ε α N
      < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
          ‖α (N + 1) 1‖ ^ (-1 + p_exp) := hZ_lt
    _ < (∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N) *
          (((1 + 1 / (N : ℝ) ^ 2) ^ U₀ *
            ∏ n ∈ Finset.Icc 1 N, ‖α n 1‖ ^ (n : ℝ)) ^ (D * D_seq N)) ^ (-1 + p_exp) :=
        mul_lt_mul_of_pos_left haN1_rpow_lt hprod_pos
    _ = inner ^ (D * D_seq N) := hcombine
    _ ≤ inner := hpow_le
    _ < η := hinner_lt_η

end Papers.arxiv_2502_03154
