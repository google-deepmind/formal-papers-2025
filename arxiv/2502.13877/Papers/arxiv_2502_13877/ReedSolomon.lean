module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ray Li, Nikhil Shagrithaya, "Near-Optimal
   List-Recovery of Linear Code Families", arXiv:2502.13877 (v2),
   https://arxiv.org/abs/2502.13877. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13877.Preliminaries
public import Papers.arxiv_2502_13877.RandomLinearCodes

/-!
# Section 4: List-Recovery of Reed–Solomon Codes

This module formalizes Section 4 and Theorem 1.2 of Ray Li and Nikhil Shagrithaya, *Near-Optimal
List-Recovery of Linear Code Families* (`arXiv:2502.13877v2`, lines 120–131 and 318–351):

1. Deduction of the random-linear-code LCL threshold bound `R < R_P + ε_star`
   and `R ≤ R_P` for the complement of `(1 - R - ε, ℓ, L)`-list-recovery
   from Theorem 3.1 and Theorem 2.1(1) (`main.tex` lines 328–335):
   `rlcProb_lclCodeProperty_listRecoveryComplement_le`,
   `rlc_rate_lt_lms_threshold_add_of_theorem_3_1`,
   `rlc_rate_le_lms_threshold_of_forall_pos`, and
   `rlc_rate_le_lms_threshold_of_family_theorem_3_1` (using a sequence of block lengths `N → ∞`).
2. Formal refutation of the Section 4 sign typo `1 - q ^ (ε_star * n + b ^ 2)` (`main.tex`
   lines 331, 333; `section_4_sign_typo_disproof`) and of sending `ε_star → 0⁺` at a fixed block
   length `n` (`section_4_fixed_n_limit_disproof`).
3. Exponential upper bound on `(2 ^ (L + 1) - 1) * |ℱ_P|` from Equation (2)
   (`main.tex` lines 219–221 and 342–348):
   `mul_ncard_listRecoveryComplementProfiles_le_rpow_two`, together with derivation of the
   Theorem 3.1 alphabet lower bounds `hq1`, `hq2` from the Corollary 4.1 alphabet condition
   (`hq1_hq2_of_rs_alphabet_bound`).
4. Near-optimal list-recovery of random Reed–Solomon codes (Corollary 4.1 `\label{cor:list-rec-rs}`,
   lines 320–351, and Theorem 1.2 `\label{thm:main-2}`, lines 122–125) with exact paper output
   list size `L = ⌊(2 * ℓ / ε) ^ (2 * ℓ / ε)⌋₊` and derived `R ≤ R_P`:
   `corollary_4_1_list_recovery_random_rs_not_le`,
   `corollary_4_1_list_recovery_random_rs_of_rate_le`,
   `corollary_4_1_list_recovery_random_rs`, `theorem_1_2_main_rs`, and
   `corollary_4_1_parameters_nonvacuous`.

## Main declarations

* `Papers.arxiv_2502_13877.rlcProb_lclCodeProperty_listRecoveryComplement_le`,
  `Papers.arxiv_2502_13877.rlc_rate_lt_lms_threshold_add_of_theorem_3_1`,
  `Papers.arxiv_2502_13877.rlc_rate_le_lms_threshold_of_forall_pos`,
  `Papers.arxiv_2502_13877.rlc_rate_le_lms_threshold_of_family_theorem_3_1`
* `Papers.arxiv_2502_13877.section_4_sign_typo_disproof`,
  `Papers.arxiv_2502_13877.section_4_fixed_n_limit_disproof`
* `Papers.arxiv_2502_13877.mul_ncard_listRecoveryComplementProfiles_le_rpow_two`,
  `Papers.arxiv_2502_13877.hq1_hq2_of_rs_alphabet_bound`
* `Papers.arxiv_2502_13877.corollary_4_1_list_recovery_random_rs_not_le`,
  `Papers.arxiv_2502_13877.corollary_4_1_list_recovery_random_rs_of_rate_le`,
  `Papers.arxiv_2502_13877.corollary_4_1_list_recovery_random_rs`,
  `Papers.arxiv_2502_13877.theorem_1_2_main_rs`,
  `Papers.arxiv_2502_13877.corollary_4_1_parameters_nonvacuous`

## Source correspondence

* `main.tex` (`arXiv:2502.13877v2`), Theorem 1.2
  (`\label{thm:main-2}`, lines 122–125) and Section 4 (`\label{sec:list-rec-rs}`, lines 318–351):
  Corollary 4.1.

## Formalization Notes

* `main.tex` lines 331 and 333 omit the minus sign before `ε^* n` in `1 - q^{-ε^* n + b^2}`,
  writing `1 - q^{ε^* n + b^2}` (disproved in `section_4_sign_typo_disproof`), and lines 329–334
  pass `ε^* → 0⁺` without explicitly noting that the block length `n` in Theorem 2.1 must tend to
  infinity as `ε^* → 0⁺` (`section_4_fixed_n_limit_disproof`, repaired in
  `rlc_rate_le_lms_threshold_of_family_theorem_3_1`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13877

/-! ### RLC threshold rate deduction for list-recovery complement LCL property -/

section ThresholdDeduction

/-- By Theorem 3.1 / Theorem 1.1 and Proposition 2.2 (`main.tex` lines 328–333), for any output
list size `L ≥ ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊` and agreement threshold
`m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊`, a random linear code of dimension `k ≤ R * n` in `Fin n → F`
satisfies the `(L + 1)`-LCL complement property
`InformationTheory.lclCodeProperty (listRecoveryComplementProfiles F n m ℓ L)` with probability at
most `2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8))`. -/
theorem rlcProb_lclCodeProperty_listRecoveryComplement_le
    {F : Type*} [Field F] [Fintype F]
    {n k m ℓ L : ℕ} {R ε : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hk : (k : ℝ) ≤ R * (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ))
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L)
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊) :
    rlcProb F n k
      (fun C ↦ (C : Set (Fin n → F)) ∈
        InformationTheory.lclCodeProperty (listRecoveryComplementProfiles F n m ℓ L)) ≤
      2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) := by
  classical
  have hpow_gt_one : (1 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hℓF : ℓ ≤ Fintype.card F := by
    have h : (ℓ : ℝ) ≤ (Fintype.card F : ℝ) :=
      (le_mul_of_one_le_right (by positivity) hpow_gt_one).trans hq2
    exact_mod_cast h
  have hmain := theorem_1_1_main_rlc hn hℓ hR0 hε0 hRε hk hq1 hq2 hL
  have hnot := rlcProb_not F n k (fun C ↦
    IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L)
  have hnot_le :
      rlcProb F n k (fun C ↦
        ¬ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) ≤
        2 * (Fintype.card F : ℝ) ^ (- (ε * (n : ℝ) / 8)) := by
    linarith
  refine (rlcProb_mono F fun C hC ↦ ?_).trans hnot_le
  exact (mem_lclCodeProperty_listRecoveryComplementProfiles_iff hℓ hℓF hm).mp hC

/-- Step 1 of the proof of Corollary 4.1 (`main.tex` lines 329–334): combining Theorem 3.1 with
Theorem 2.1(1) (`rate_lt_add_of_lmsRlcThresholdSpec`), for every `ε_star > 0` such that
`2 * q ^ (- (ε * n / 8)) < 1 - q ^ (-ε_star * n + (L + 1) ^ 2)`, the rate `R = k / n` satisfies
`R < R_P + ε_star`. -/
theorem rlc_rate_lt_lms_threshold_add_of_theorem_3_1
    {F : Type*} [Field F] [Fintype F]
    {n k m ℓ L : ℕ} {R ε R_P ε_star : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hkn : k ≤ n) (hR : R = (k : ℝ) / (n : ℝ))
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ))
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L)
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊)
    (hspec : LmsRlcThresholdSpec F n (L + 1) (listRecoveryComplementProfiles F n m ℓ L) R_P)
    (hε_star : 0 < ε_star)
    (hgap :
      2 * (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ) / 8)) <
        1 - (Fintype.card F : ℝ) ^ (-ε_star * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2)) :
    R < R_P + ε_star := by
  have hk_le : (k : ℝ) ≤ R * (n : ℝ) := by
    rw [hR, div_mul_cancel₀ _ (by positivity)]
  have hprob_le :=
    rlcProb_lclCodeProperty_listRecoveryComplement_le hn hℓ hR0 hε0 hRε hk_le hq1 hq2 hL hm
  exact rate_lt_add_of_lmsRlcThresholdSpec hspec hkn hR hε_star (hprob_le.trans_lt hgap)

/-- Sending `ε_star → 0⁺` (`main.tex` line 334): if `R < R_P + ε_star` holds for every
`ε_star > 0`, then `R ≤ R_P`. -/
theorem rlc_rate_le_lms_threshold_of_forall_pos {R R_P : ℝ}
    (h : ∀ ε_star : ℝ, 0 < ε_star → R < R_P + ε_star) :
    R ≤ R_P := by
  by_contra! hgt
  have h1 := h ((R - R_P) / 2) (by linarith)
  linarith

/-- Disproof of the literal sign typo in Section 4 (`main.tex` lines 331 and 333): with the printed
positive exponent `+ε_star * n + (L + 1) ^ 2` instead of `-ε_star * n + (L + 1) ^ 2`, we have
`1 - q ^ (ε_star * n + (L + 1) ^ 2) < 0 < 2 * q ^ (-(ε * n / 8))` for every `2 ≤ q`,
`0 < ε_star`, `1 ≤ n`, `0 < ε`, and `L : ℕ`, so the displayed comparison
`2 * q ^ (-(ε * n / 8)) < 1 - q ^ (ε_star * n + (L + 1) ^ 2)` never holds. -/
theorem section_4_sign_typo_disproof {q n L : ℕ} {ε ε_star : ℝ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (_hε : 0 < ε) (hε_star : 0 < ε_star) :
    ¬ (2 * (q : ℝ) ^ (-(ε * (n : ℝ) / 8)) <
      1 - (q : ℝ) ^ (ε_star * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_pos : 0 < ε_star * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpow_gt : (1 : ℝ) < (q : ℝ) ^ (ε_star * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2) :=
    Real.one_lt_rpow hq1 hexp_pos
  have h_lhs_pos : 0 < 2 * (q : ℝ) ^ (-(ε * (n : ℝ) / 8)) := by positivity
  linarith

/-- Disproof of passing `ε_star → 0⁺` at a fixed block length `n` (`main.tex` lines 329–334):
even after restoring the minus sign `-ε_star * n + (L + 1) ^ 2`, for every fixed `2 ≤ q`, `1 ≤ n`,
`0 < ε`, and `L : ℕ`, taking `ε_star = 1 / (2 * n) > 0` yields `-ε_star * n + (L + 1) ^ 2 ≥ 1 / 2`
and thus `1 - q ^ (-ε_star * n + (L + 1) ^ 2) < 0 < 2 * q ^ (-(ε * n / 8))`. -/
theorem section_4_fixed_n_limit_disproof {q n L : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (_hε : 0 < ε) :
    ¬ (∀ ε_star : ℝ, 0 < ε_star →
      2 * (q : ℝ) ^ (-(ε * (n : ℝ) / 8)) <
        1 - (q : ℝ) ^ (-ε_star * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2)) := by
  intro h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hε_star : 0 < (1 : ℝ) / (2 * (n : ℝ)) := by positivity
  have hspec := h (1 / (2 * (n : ℝ))) hε_star
  have hq1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    have : 1 ≤ L + 1 := Nat.succ_pos L
    exact_mod_cast this
  have hsq : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hexp_pos : 0 < -(1 / (2 * (n : ℝ))) * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2 := by
    have hmul : (1 / (2 * (n : ℝ))) * (n : ℝ) = 1 / 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hpow_gt : (1 : ℝ) < (q : ℝ) ^ (-(1 / (2 * (n : ℝ))) * (n : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2) :=
    Real.one_lt_rpow hq1 hexp_pos
  have h_lhs_pos : 0 < 2 * (q : ℝ) ^ (-(ε * (n : ℝ) / 8)) := by positivity
  linarith

/-- Sharp family deduction of `R ≤ R_P` (`main.tex` lines 328–335): given an asymptotic family of
random linear code threshold specifications `LmsRlcThresholdSpec F N (L + 1) (...) R_P` across
arbitrarily large block lengths `N ≥ N₀`, Theorem 3.1 applied at block length `N` and dimension
`k_N = ⌊R * N⌋₊` (together with `IsListRecoverable.mono_radius` since `k_N / N ≤ R`) yields
`R < R_P + ε_star` for every `ε_star > 0`, and hence `R ≤ R_P`. -/
theorem rlc_rate_le_lms_threshold_of_family_theorem_3_1
    {F : Type*} [Field F] [Fintype F]
    {ℓ L : ℕ} {R ε R_P : ℝ}
    (hℓ : 1 ≤ ℓ) (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ))
    (hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ))
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L)
    (hthr :
      ∀ N₀ : ℕ, ∃ N ≥ N₀,
        LmsRlcThresholdSpec F N (L + 1)
          (listRecoveryComplementProfiles F N ⌈(1 - (1 - R - ε)) * (N : ℝ)⌉₊ ℓ L) R_P) :
    R ≤ R_P := by
  classical
  refine rlc_rate_le_lms_threshold_of_forall_pos fun ε_star hε_star ↦ ?_
  set q : ℕ := Fintype.card F
  set b : ℕ := L + 1
  have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpow_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by
    have h4 : (1 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h4
  have hq_ge_two : (2 : ℝ) ≤ (q : ℝ) :=
    hpow_ge_two.trans ((le_mul_of_one_le_left (by positivity) hℓ_ge_one).trans hq2)
  have hℓF : ℓ ≤ q := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := by linarith
    have h : (ℓ : ℝ) ≤ (q : ℝ) := (le_mul_of_one_le_right (by positivity) hpow1).trans hq2
    exact_mod_cast h
  set N₀ : ℕ :=
    max 1 (max ⌈1 / R⌉₊
      (max (⌈2 / ε_star⌉₊ + 1) (max ⌈24 / ε⌉₊ ⌈2 * ((b : ℝ) ^ 2 + 2) / ε_star⌉₊)))
  obtain ⟨N, hN_ge, hspec_N⟩ := hthr N₀
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_rest1 : max ⌈1 / R⌉₊
      (max (⌈2 / ε_star⌉₊ + 1) (max ⌈24 / ε⌉₊ ⌈2 * ((b : ℝ) ^ 2 + 2) / ε_star⌉₊)) ≤ N :=
    (le_max_right _ _).trans hN_ge
  have hN_R : ⌈1 / R⌉₊ ≤ N := (le_max_left _ _).trans hN_rest1
  have hN_rest2 :
      max (⌈2 / ε_star⌉₊ + 1) (max ⌈24 / ε⌉₊ ⌈2 * ((b : ℝ) ^ 2 + 2) / ε_star⌉₊) ≤ N :=
    (le_max_right _ _).trans hN_rest1
  have hN_eps_star : ⌈2 / ε_star⌉₊ + 1 ≤ N := (le_max_left _ _).trans hN_rest2
  have hN_rest3 : max ⌈24 / ε⌉₊ ⌈2 * ((b : ℝ) ^ 2 + 2) / ε_star⌉₊ ≤ N :=
    (le_max_right _ _).trans hN_rest2
  have hN_eps : ⌈24 / ε⌉₊ ≤ N := (le_max_left _ _).trans hN_rest3
  have hN_b : ⌈2 * ((b : ℝ) ^ 2 + 2) / ε_star⌉₊ ≤ N := (le_max_right _ _).trans hN_rest3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let k_N : ℕ := ⌊R * (N : ℝ)⌋₊
  let R_N : ℝ := (k_N : ℝ) / (N : ℝ)
  have hk_N_le : (k_N : ℝ) ≤ R * (N : ℝ) := Nat.floor_le (by positivity)
  have hk_N_le_N : k_N ≤ N := by
    have : (k_N : ℝ) ≤ (N : ℝ) := hk_N_le.trans (by nlinarith)
    exact_mod_cast this
  have hRN_le_R : R_N ≤ R := (div_le_iff₀ hN_pos).mpr hk_N_le
  have hk_N_ge_one : 1 ≤ k_N := by
    have h1 : 1 / R ≤ (N : ℝ) := (Nat.ceil_le.mp hN_R)
    have h2 : 1 ≤ R * (N : ℝ) := (div_le_iff₀' hR0).mp h1
    exact Nat.floor_pos.mpr h2
  have hRN0 : 0 < R_N := by
    have hk_pos : (0 : ℝ) < (k_N : ℝ) := by exact_mod_cast hk_N_ge_one
    exact div_pos hk_pos hN_pos
  have hR_lt_RN : R < R_N + ε_star / 2 := by
    have hlt_floor : R * (N : ℝ) < (k_N : ℝ) + 1 := Nat.lt_floor_add_one (R * (N : ℝ))
    have hlt_div : R < R_N + 1 / (N : ℝ) := by
      have hmul : R * (N : ℝ) < (R_N + 1 / (N : ℝ)) * (N : ℝ) := by
        have heq : (R_N + 1 / (N : ℝ)) * (N : ℝ) = (k_N : ℝ) + 1 := by
          dsimp [R_N]
          field_simp [hN_pos.ne']
        linarith
      by_contra! hle
      have := mul_le_mul_of_nonneg_right hle hN_pos.le
      linarith
    have hinv_lt : 1 / (N : ℝ) < ε_star / 2 := by
      have hceil : 2 / ε_star ≤ (⌈2 / ε_star⌉₊ : ℝ) := Nat.le_ceil _
      have hN_gt : 2 / ε_star < (N : ℝ) := by
        have hcast : (⌈2 / ε_star⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_eps_star
        linarith
      have hmul : 2 < (N : ℝ) * ε_star := (div_lt_iff₀ hε_star).mp hN_gt
      exact (div_lt_iff₀ hN_pos).mpr (by linarith)
    linarith
  have hRN_eps : R_N + ε < 1 := by linarith
  have hk_N_mul : (k_N : ℝ) ≤ R_N * (N : ℝ) := by
    dsimp [R_N]
    rw [div_mul_cancel₀ _ hN_pos.ne']
  have hq1_N : (ℓ : ℝ) ^ (8 * R_N / ε + 6) ≤ (Fintype.card F : ℝ) := by
    have hexp : 8 * R_N / ε + 6 ≤ 8 * R / ε + 6 := by
      have : 8 * R_N / ε ≤ 8 * R / ε := div_le_div_of_nonneg_right (by linarith) hε0.le
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hℓ_ge_one hexp).trans hq1
  have hmain_N := theorem_1_1_main_rlc hN1 hℓ hRN0 hε0 hRN_eps hk_N_mul hq1_N hq2 hL
  have hmono_N :
      1 - 2 * (Fintype.card F : ℝ) ^ (-(ε * (N : ℝ) / 8)) ≤
        rlcProb F N k_N (fun C ↦
          IsListRecoverable (C : Set (Fin N → F)) (1 - R - ε) ℓ L) := by
    refine hmain_N.trans (rlcProb_mono F fun C hC ↦ ?_)
    exact InformationTheory.IsListRecoverable.mono_radius hC (by linarith)
  have hnot_N := rlcProb_not F N k_N (fun C ↦
    IsListRecoverable (C : Set (Fin N → F)) (1 - R - ε) ℓ L)
  have hprob_comp :
      rlcProb F N k_N (fun C ↦
        (C : Set (Fin N → F)) ∈
          InformationTheory.lclCodeProperty
            (listRecoveryComplementProfiles F N ⌈(1 - (1 - R - ε)) * (N : ℝ)⌉₊ ℓ L)) ≤
        2 * (Fintype.card F : ℝ) ^ (-(ε * (N : ℝ) / 8)) := by
    have hnot_le :
        rlcProb F N k_N (fun C ↦
          ¬ IsListRecoverable (C : Set (Fin N → F)) (1 - R - ε) ℓ L) ≤
          2 * (Fintype.card F : ℝ) ^ (-(ε * (N : ℝ) / 8)) := by
      linarith
    refine (rlcProb_mono F fun C hC ↦ ?_).trans hnot_le
    exact (mem_lclCodeProperty_listRecoveryComplementProfiles_iff hℓ hℓF rfl).mp hC
  have htail1 : 2 * (q : ℝ) ^ (-(ε * (N : ℝ) / 8)) ≤ 1 / 4 := by
    have hN_ge_eps : 24 / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN_eps)
    have h24 : 24 ≤ ε * (N : ℝ) := (div_le_iff₀' hε0).mp hN_ge_eps
    have h3 : (3 : ℝ) ≤ ε * (N : ℝ) / 8 := by linarith
    have hpow_ge : (2 : ℝ) ^ (3 : ℝ) ≤ (q : ℝ) ^ (ε * (N : ℝ) / 8) := by
      calc
        (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (ε * (N : ℝ) / 8) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
        _ ≤ (q : ℝ) ^ (ε * (N : ℝ) / 8) :=
            Real.rpow_le_rpow (by norm_num) hq_ge_two (by positivity)
    have hinv : (q : ℝ) ^ (-(ε * (N : ℝ) / 8)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by positivity)]
      have h8 : (8 : ℝ) ≤ (q : ℝ) ^ (ε * (N : ℝ) / 8) := by
        have hpow_nat : (2 : ℝ) ^ 3 ≤ (q : ℝ) ^ (ε * (N : ℝ) / 8) := by
          simpa using hpow_ge
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (q : ℝ) ^ (ε * (N : ℝ) / 8) := hpow_nat
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) h8
    linarith
  have htail2 : (q : ℝ) ^ (-(ε_star / 2) * (N : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by
    have hN_ge_b : 2 * ((b : ℝ) ^ 2 + 2) / ε_star ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN_b)
    have hmul : 2 * ((b : ℝ) ^ 2 + 2) ≤ (N : ℝ) * ε_star := (div_le_iff₀ hε_star).mp hN_ge_b
    have h2 : (2 : ℝ) ≤ (ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2 := by
      change (2 : ℝ) ≤ (ε_star / 2) * (N : ℝ) - (b : ℝ) ^ 2
      linarith
    have hpow_ge :
        (2 : ℝ) ^ (2 : ℝ) ≤ (q : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) := by
      calc
        (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
        _ ≤ (q : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) :=
            Real.rpow_le_rpow (by norm_num) hq_ge_two (by linarith)
    have hexp_eq :
        -(ε_star / 2) * (N : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2 =
          -(((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2)) := by
      ring
    rw [hexp_eq, Real.rpow_neg (by positivity), inv_eq_one_div]
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) := by
      have hpow_nat :
          (2 : ℝ) ^ 2 ≤ (q : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) := by
        simpa using hpow_ge
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (q : ℝ) ^ ((ε_star / 2) * (N : ℝ) - ((L + 1 : ℕ) : ℝ) ^ 2) := hpow_nat
    exact (one_div_le_one_div_of_le (by positivity) h4).trans_eq (by norm_num)
  have hgap :
      2 * (Fintype.card F : ℝ) ^ (-(ε * (N : ℝ) / 8)) <
        1 - (Fintype.card F : ℝ) ^ (-(ε_star / 2) * (N : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2) := by
    change 2 * (q : ℝ) ^ (-(ε * (N : ℝ) / 8)) <
      1 - (q : ℝ) ^ (-(ε_star / 2) * (N : ℝ) + ((L + 1 : ℕ) : ℝ) ^ 2)
    linarith
  have hRN_lt := rate_lt_add_of_lmsRlcThresholdSpec hspec_N hk_N_le_N rfl (half_pos hε_star)
    (hprob_comp.trans_lt hgap)
  linarith

end ThresholdDeduction

/-! ### Local profile family cardinality bound and Corollary 4.1 / Theorem 1.2 -/

section RandomReedSolomonListRecovery

/-- Exponential upper bound on
`((2 : ℝ) ^ (L + 1) - 1) * |(listRecoveryComplementProfiles F n m ℓ L)|`
(`main.tex` lines 219–221 and 342–348): for `1 ≤ n` and `1 ≤ ℓ`,
`((2 : ℝ) ^ (L + 1) - 1) * ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ) ≤
  (2 : ℝ) ^ ((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) * (n : ℝ))`. -/
theorem mul_ncard_listRecoveryComplementProfiles_le_rpow_two
    (F : Type*) [Semiring F] {n m ℓ L : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    ((2 : ℝ) ^ (L + 1) - 1) * ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) * (n : ℝ)) := by
  set b : ℕ := L + 1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hncard_nat :
      (listRecoveryComplementProfiles F n m ℓ L).ncard ≤ (2 ^ (b * n)) * ℓ ^ (b * n) := by
    have h1 := ncard_listRecoveryComplementProfiles_le F n m ℓ L
    have h2 : (n.choose m) ^ b ≤ (2 ^ n) ^ b :=
      Nat.pow_le_pow_left (Nat.choose_le_two_pow n m) b
    rw [← pow_mul, mul_comm n b] at h2
    rw [show n * (L + 1) = b * n by dsimp [b]; ring] at h1
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hncard_real :
      ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ) ≤
        (2 : ℝ) ^ ((b : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) * (b : ℝ) * (n : ℝ)) := by
    have hcast :
        ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ) ≤
          (2 : ℝ) ^ (b * n) * (ℓ : ℝ) ^ (b * n) := by
      exact_mod_cast hncard_nat
    refine hcast.trans_eq ?_
    have h2pow : ((2 : ℝ) ^ (b * n)) = (2 : ℝ) ^ ((b : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    have hℓpow :
        ((ℓ : ℝ) ^ (b * n)) = (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) * (b : ℝ) * (n : ℝ)) := by
      have hℓ_eq : (ℓ : ℝ) = (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ)) :=
        (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hℓ_pos).symm
      calc
        ((ℓ : ℝ) ^ (b * n)) = ((2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ))) ^ (b * n) := by rw [← hℓ_eq]
        _ = (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) * ((b * n : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ = (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) * (b : ℝ) * (n : ℝ)) := by
              congr 1
              push_cast
              ring
    rw [h2pow, hℓpow]
  have h2b_le : (2 : ℝ) ^ b - 1 ≤ (2 : ℝ) ^ ((b : ℝ) * (n : ℝ)) := by
    have hbn : b ≤ b * n := Nat.le_mul_of_pos_right b hn
    have hpow : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (b * n) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hbn
    have hrpow : ((2 : ℝ) ^ (b * n)) = (2 : ℝ) ^ ((b : ℝ) * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    linarith
  have h2b_nonneg : 0 ≤ (2 : ℝ) ^ b - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  refine (mul_le_mul h2b_le hncard_real (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  dsimp [b]
  ring

-- Corollary 4.1 (`\label{cor:list-rec-rs}`, `main.tex` lines 320–350), failure probability form.
/-- Under the hypotheses of Section 4, a random Reed–Solomon code of dimension `k' ≤ (R - ε') * n`
over `F` fails to be `(1 - R - ε, ℓ, L)`-list-recoverable with probability at most
`(2 : ℝ) ^ (-(η * (n : ℝ)))`. -/
theorem corollary_4_1_list_recovery_random_rs_not_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k' m ℓ L : ℕ} {R ε ε' η R_P : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hε'0 : 0 < ε') (hε'R : ε' < R) (hη0 : 0 < η)
    (hR_le_RP : R ≤ R_P)
    (hn_large :
      2 * ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) ≤ ε' * (n : ℝ))
    (hk' : (k' : ℝ) ≤ (R - ε') * (n : ℝ))
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊)
    (hred :
      LmsRsReductionHypothesis F n (L + 1)
        (listRecoveryComplementProfiles F n m ℓ L) R_P)
    (hq :
      ((4 * ((L + 1 : ℕ) : ℝ)) ^ (4 * (L + 1)) * R * (n : ℝ) / ε') *
        (2 : ℝ) ^
          (((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) + η) *
            (2 * ((L + 1 : ℕ) : ℝ)) / ε') ≤
        (Fintype.card F : ℝ)) :
    randomRSProb F n k'
      (fun C ↦ ¬ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) ≤
      (2 : ℝ) ^ (-(η * (n : ℝ))) := by
  classical
  set b : ℕ := L + 1
  set R' : ℝ := R - ε'
  set q : ℕ := Fintype.card F
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp [b]; positivity
  have hb_ge_one : (1 : ℝ) ≤ (b : ℝ) := by dsimp [b]; exact_mod_cast Nat.succ_pos L
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlogℓ_nonneg : 0 ≤ Real.logb 2 (ℓ : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hℓ_ge_one
  have hR'0 : 0 < R' := by dsimp [R']; linarith
  have hR'1 : R' < 1 := by dsimp [R']; linarith
  have hR'_le_R : R' ≤ R := by dsimp [R']; linarith
  have h4b_ge : (b : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) := by
    have h1 : (b : ℝ) ≤ 4 * (b : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ 4 * (b : ℝ) := by linarith
    have h3 : 1 ≤ 4 * b := by dsimp [b]; omega
    exact h1.trans (le_self_pow₀ h2 (by omega))
  have hpref_ge_Rnb :
      R * (n : ℝ) * (b : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε' := by
    rw [le_div_iff₀ hε'0]
    have h1 : R * (n : ℝ) * (b : ℝ) * ε' ≤ R * (n : ℝ) * (b : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : R * (n : ℝ) * (b : ℝ) * 1 ≤ (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h4b_ge (by positivity : 0 ≤ R * (n : ℝ))
      linarith
    exact h1.trans h2
  have h2pow_ge_one :
      (1 : ℝ) ≤
        (2 : ℝ) ^ (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε') :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hq_ge_Rnb : R * (n : ℝ) * (b : ℝ) ≤ (q : ℝ) :=
    (hpref_ge_Rnb.trans (le_mul_of_one_le_right (by positivity) h2pow_ge_one)).trans hq
  have hR'nb_lt_q : R' * (n : ℝ) * (b : ℝ) < (q : ℝ) := by
    have hlt : R' * (n : ℝ) * (b : ℝ) < R * (n : ℝ) * (b : ℝ) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by dsimp [R']; linarith) hn_pos) hb_pos
    exact hlt.trans_le hq_ge_Rnb
  have hℓF : ℓ ≤ q := by
    have hpref_ge_one : (1 : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε' := by
      have hRn : ε' ≤ R * (n : ℝ) * (b : ℝ) := by
        have h1 : ε' ≤ R := hε'R.le
        have h2 : R ≤ R * ((n : ℝ) * (b : ℝ)) :=
          le_mul_of_one_le_right hR0.le
            (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hb_ge_one)
        linarith
      rw [le_div_iff₀ hε'0, one_mul]
      have h4b_one : (1 : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) := by linarith
      have := mul_le_mul_of_nonneg_left h4b_ge (by positivity : 0 ≤ R * (n : ℝ))
      linarith
    have hexp_ge :
        Real.logb 2 (ℓ : ℝ) ≤
          ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε' := by
      rw [le_div_iff₀ hε'0]
      have h1 : Real.logb 2 (ℓ : ℝ) * ε' ≤ Real.logb 2 (ℓ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hlogℓ_nonneg
      have h2 : Real.logb 2 (ℓ : ℝ) ≤ (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η := by
        have := le_mul_of_one_le_right (by linarith : 0 ≤ Real.logb 2 (ℓ : ℝ) + 2) hb_ge_one
        linarith
      have h3 : (1 : ℝ) ≤ 2 * (b : ℝ) := by linarith
      have h4 :
          (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η ≤
            ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) :=
        le_mul_of_one_le_right (by positivity) h3
      linarith
    have hℓ_le_pow :
        (ℓ : ℝ) ≤
          (2 : ℝ) ^ (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε') := by
      conv_lhs =>
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hℓ_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    have hℓ_le_q : (ℓ : ℝ) ≤ (q : ℝ) :=
      (hℓ_le_pow.trans (le_mul_of_one_le_left (by positivity) hpref_ge_one)).trans hq
    exact_mod_cast hℓ_le_q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < R' * (n : ℝ) * (b : ℝ) := by positivity
    linarith
  rw [lmsRsReductionHypothesis_def] at hred
  have hstep_red :=
    hred k' R' ε' hR'0 hR'1 hε'0 hR'nb_lt_q hn_large (by dsimp [R']; linarith) hk'
  have hprob_eq :
      randomRSProb F n k'
        (fun C ↦ ¬ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) ≤
        randomRSProb F n k'
          (fun C ↦ (C : Set (Fin n → F)) ∈
            InformationTheory.lclCodeProperty (listRecoveryComplementProfiles F n m ℓ L)) :=
    randomRSProb_mono F fun C hC ↦
      (mem_lclCodeProperty_listRecoveryComplementProfiles_iff hℓ hℓF hm).mpr hC
  refine (hprob_eq.trans hstep_red).trans ?_
  have hratio_le :
      ((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (q : ℝ)) ≤
        (2 : ℝ) ^ (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) := by
    rw [div_le_iff₀ (by positivity)]
    have hR'_le :
        (4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ) ≤
          (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) := by
      have : (4 * (b : ℝ)) ^ (4 * b) * R' ≤ (4 * (b : ℝ)) ^ (4 * b) * R :=
        mul_le_mul_of_nonneg_left hR'_le_R (by positivity)
      exact mul_le_mul_of_nonneg_right this hn_pos.le
    have hq' :
        (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) ≤
          (2 : ℝ) ^ (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) *
            (ε' * (q : ℝ)) := by
      have hmul :=
        mul_le_mul_of_nonneg_left hq
          (by positivity :
            0 ≤ ε' * (2 : ℝ) ^
              (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')))
      have hsimp :
          ε' * (2 : ℝ) ^ (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) *
            (((4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε') *
              (2 : ℝ) ^ (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) =
            (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) := by
        have hpow_cancel :
            (2 : ℝ) ^ (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) *
              (2 : ℝ) ^ (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε') =
                1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
        calc
          ε' * (2 : ℝ) ^ (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) *
              (((4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε') *
                (2 : ℝ) ^ (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε'))
              = (ε' * ((4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε')) *
                  ((2 : ℝ) ^
                    (- (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) *
                    (2 : ℝ) ^
                      (((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε')) := by
                ring
          _ = (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) := by
                rw [hpow_cancel, mul_one, mul_div_cancel₀ _ hε'0.ne']
      linarith
    exact hR'_le.trans hq'
  have hrpow_le :
      (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (q : ℝ))) ^
        ((ε' * (n : ℝ)) / (2 * (b : ℝ))) ≤
        (2 : ℝ) ^ (-(((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (n : ℝ))) := by
    refine (Real.rpow_le_rpow (by positivity) hratio_le (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp [hε'0.ne', hb_pos.ne']
  have hfam_le := mul_ncard_listRecoveryComplementProfiles_le_rpow_two F (m := m) (L := L) hn hℓ
  have hrew :
      ((2 : ℝ) ^ b - 1) *
        (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (q : ℝ))) ^
          ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
        ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ) =
        (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (q : ℝ))) ^
          ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
          (((2 : ℝ) ^ b - 1) * ((listRecoveryComplementProfiles F n m ℓ L).ncard : ℝ)) := by
    ring
  rw [hrew]
  have h2b_nonneg : 0 ≤ (2 : ℝ) ^ b - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  refine (mul_le_mul hrpow_le hfam_le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  dsimp [b]
  ring

/-- For any valid Reed–Solomon list-recovery parameters (`1 ≤ n`, `1 ≤ ℓ`, `0 < ε`,
`R + ε < 1`, `0 < ε' < R`, `0 < η`, and `⌊(2 * ℓ / ε) ^ ⌊2 * ℓ / ε⌋₊⌋₊ ≤ L`), the random
Reed–Solomon alphabet lower bound `hq` (`main.tex` line 323) automatically implies both Theorem 3.1
alphabet lower bounds `ℓ ^ (8 * R / ε + 6) ≤ q` (`hq1`) and `ℓ * 2 ^ (4 / ε) ≤ q` (`hq2`). -/
theorem hq1_hq2_of_rs_alphabet_bound
    {F : Type*} [Fintype F]
    {n ℓ L : ℕ} {R ε ε' η : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hε'0 : 0 < ε') (hε'R : ε' < R) (hη0 : 0 < η)
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L)
    (hq :
      ((4 * ((L + 1 : ℕ) : ℝ)) ^ (4 * (L + 1)) * R * (n : ℝ) / ε') *
        (2 : ℝ) ^
          (((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) + η) *
            (2 * ((L + 1 : ℕ) : ℝ)) / ε') ≤
        (Fintype.card F : ℝ)) :
    (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ) ∧
      (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ) := by
  set b : ℕ := L + 1
  set q : ℕ := Fintype.card F
  set x : ℝ := 2 * (ℓ : ℝ) / ε
  set E : ℝ := ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) / ε'
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlogℓ_nonneg : 0 ≤ Real.logb 2 (ℓ : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hℓ_ge_one
  have hε_lt_one : ε < 1 := by linarith
  have hx_gt_two : 2 < x := by
    dsimp [x]
    rw [lt_div_iff₀ hε0]
    nlinarith
  have hfloor_ge_two : 2 ≤ ⌊x⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hx_le_sq : x ≤ x ^ (2 : ℕ) := by
    rw [sq]
    nlinarith
  have h4_lt_sq : (4 : ℝ) < x ^ (2 : ℕ) := by
    rw [sq]
    nlinarith
  have hsq_le_pow : x ^ (2 : ℕ) ≤ x ^ ⌊x⌋₊ :=
    pow_le_pow_right₀ (by linarith) hfloor_ge_two
  have hpow_lt_b : x ^ ⌊x⌋₊ < (b : ℝ) := by
    have h1 : x ^ ⌊x⌋₊ < (⌊x ^ ⌊x⌋₊⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊x ^ ⌊x⌋₊⌋₊ : ℝ) + 1 ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hL
    have h3 : (L : ℝ) + 1 = (b : ℝ) := by dsimp [b]; push_cast; ring
    linarith
  have hx_lt_b : x < (b : ℝ) := lt_of_le_of_lt hx_le_sq (lt_of_le_of_lt hsq_le_pow hpow_lt_b)
  have h4_lt_b : (4 : ℝ) < (b : ℝ) := lt_trans h4_lt_sq (lt_of_le_of_lt hsq_le_pow hpow_lt_b)
  have hb5 : 5 ≤ b := by
    have : 4 < b := by exact_mod_cast h4_lt_b
    omega
  have hb_ge_five : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb5
  have h2_div_ε_le_b : 2 / ε ≤ (b : ℝ) := by
    have h1 : 2 / ε ≤ x := by
      dsimp [x]
      exact div_le_div_of_nonneg_right (by linarith) hε0.le
    exact h1.trans hx_lt_b.le
  have hpref_ge_one : (1 : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε' := by
    have h4b : (1 : ℝ) ≤ 4 * (b : ℝ) := by linarith
    have hpow : (1 : ℝ) ≤ (4 * (b : ℝ)) ^ (4 * b) := one_le_pow₀ h4b
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hRε' : 1 ≤ R / ε' := (one_le_div hε'0).mpr hε'R.le
    have hprod : 1 ≤ (4 * (b : ℝ)) ^ (4 * b) * (R / ε') * (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow hRε') hn1
    have heq :
        (4 * (b : ℝ)) ^ (4 * b) * (R / ε') * (n : ℝ) =
          (4 * (b : ℝ)) ^ (4 * b) * R * (n : ℝ) / ε' := by
      ring
    linarith
  have h2E_le_q : (2 : ℝ) ^ E ≤ (q : ℝ) :=
    (le_mul_of_one_le_left (by positivity) hpref_ge_one).trans hq
  have h_one_le_2b_div_ε' : 1 ≤ 2 * (b : ℝ) / ε' := by
    rw [le_div_iff₀ hε'0]
    linarith
  have h_base_le_E : (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) ≤ E := by
    have hpos : 0 ≤ (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η := by positivity
    have h1 : (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) ≤
        ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * 1 := by linarith
    have h2 : ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * 1 ≤
        ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ) / ε') :=
      mul_le_mul_of_nonneg_left h_one_le_2b_div_ε' hpos
    have h3 : ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ) / ε') = E := by
      dsimp [E]; ring
    linarith
  have hℓ_eq_rpow : (ℓ : ℝ) = (2 : ℝ) ^ Real.logb 2 (ℓ : ℝ) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hℓ_pos).symm
  have hq1 : (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (q : ℝ) := by
    have h8R : 8 * R / ε + 6 ≤ 2 * (b : ℝ) ^ 2 := by
      have hR1 : R ≤ 1 := by linarith
      have h_num : 8 * R / ε ≤ 4 * (2 / ε) := by
        have h1 : 8 * R / ε ≤ 8 * 1 / ε := div_le_div_of_nonneg_right (by linarith) hε0.le
        linarith [show (8 : ℝ) * 1 / ε = 4 * (2 / ε) by ring]
      nlinarith
    have hexp1 : Real.logb 2 (ℓ : ℝ) * (8 * R / ε + 6) ≤
        Real.logb 2 (ℓ : ℝ) * (2 * (b : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h8R hlogℓ_nonneg
    have hexp2 : Real.logb 2 (ℓ : ℝ) * (2 * (b : ℝ) ^ 2) ≤ E := by
      have h1 : Real.logb 2 (ℓ : ℝ) * (2 * (b : ℝ) ^ 2) ≤
          (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) * (2 * (b : ℝ)) := by
        nlinarith
      have h2 : (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) * (2 * (b : ℝ)) ≤
          ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) := by
        nlinarith
      have hε'1 : ε' ≤ 1 := by linarith
      have hpos_C :
          0 ≤ ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) := by positivity
      have h3 : ((Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) + η) * (2 * (b : ℝ)) ≤ E := by
        dsimp [E]
        exact (le_div_iff₀ hε'0).mpr (mul_le_of_le_one_right hpos_C hε'1)
      linarith
    have hrpow : (ℓ : ℝ) ^ (8 * R / ε + 6) =
        (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) * (8 * R / ε + 6)) := by
      conv_lhs => rw [hℓ_eq_rpow]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hrpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hexp1.trans hexp2)).trans h2E_le_q
  have hq2 : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (q : ℝ) := by
    have hexp2 : Real.logb 2 (ℓ : ℝ) + 4 / ε ≤ E := by
      have h4 : 4 / ε ≤ 2 * (b : ℝ) := by
        linarith [show (4 : ℝ) / ε = 2 * (2 / ε) by ring]
      have hlog : Real.logb 2 (ℓ : ℝ) ≤ Real.logb 2 (ℓ : ℝ) * (b : ℝ) :=
        le_mul_of_one_le_right hlogℓ_nonneg (by linarith)
      have hsplit : (Real.logb 2 (ℓ : ℝ) + 2) * (b : ℝ) =
          Real.logb 2 (ℓ : ℝ) * (b : ℝ) + 2 * (b : ℝ) := by ring
      linarith
    have hprod : (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) = (2 : ℝ) ^ (Real.logb 2 (ℓ : ℝ) + 4 / ε) := by
      conv_lhs => rw [hℓ_eq_rpow]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [hprod]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2).trans h2E_le_q
  exact ⟨hq1, hq2⟩

-- Corollary 4.1 (`\label{cor:list-rec-rs}`, `main.tex` lines 320–325), direct `hR_le_RP` variant.
/-- Success-probability form of `corollary_4_1_list_recovery_random_rs_not_le` assuming an explicit
threshold inequality `R ≤ R_P` for any output list size `L : ℕ`. -/
theorem corollary_4_1_list_recovery_random_rs_of_rate_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k' m ℓ L : ℕ} {R ε ε' η R_P : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hε'0 : 0 < ε') (hε'R : ε' < R) (hη0 : 0 < η)
    (hR_le_RP : R ≤ R_P)
    (hn_large :
      2 * ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) ≤ ε' * (n : ℝ))
    (hk' : (k' : ℝ) ≤ (R - ε') * (n : ℝ))
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊)
    (hred :
      LmsRsReductionHypothesis F n (L + 1)
        (listRecoveryComplementProfiles F n m ℓ L) R_P)
    (hq :
      ((4 * ((L + 1 : ℕ) : ℝ)) ^ (4 * (L + 1)) * R * (n : ℝ) / ε') *
        (2 : ℝ) ^
          (((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) + η) *
            (2 * ((L + 1 : ℕ) : ℝ)) / ε') ≤
        (Fintype.card F : ℝ)) :
    1 - (2 : ℝ) ^ (-(η * (n : ℝ))) ≤
      randomRSProb F n k'
        (fun C ↦ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) := by
  have hfail :=
    corollary_4_1_list_recovery_random_rs_not_le hn hℓ hR0 hε0 hRε hε'0 hε'R hη0
      hR_le_RP hn_large hk' hm hred hq
  have hnot := randomRSProb_not F n k'
    (fun C ↦ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L)
  linarith

-- Corollary 4.1 (`\label{cor:list-rec-rs}`, `main.tex` lines 320–351).
/-- Near-optimal list-recovery of random Reed–Solomon codes: for `0 < R < 1`, `0 < ε` with
`R + ε < 1`, `0 < ε' < R`, `0 < η`, `1 ≤ n`, `1 ≤ ℓ`, and exact paper output list size
`L = ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊`, under the family RLC threshold specification
`hthr` (`LmsRlcThresholdSpec`) and the RLC-to-RS local-property reduction hypothesis
`LmsRsReductionHypothesis`, if `2 * (L + 1) * (L + 2) ≤ ε' * n` and
`Fintype.card F ≥ ((4 * (L + 1)) ^ (4 * (L + 1)) * R * n / ε') *
  2 ^ (((log_2 ℓ + 2) * (L + 1) + η) * 2 * (L + 1) / ε')`,
then `R ≤ R_P` is deduced from Theorem 3.1 and a random Reed–Solomon code of dimension
`k' ≤ (R - ε') * n` in `Fin n → F` is `(1 - R - ε, ℓ, L)`-list-recoverable with probability at
least `1 - 2 ^ (-η * n)`. -/
theorem corollary_4_1_list_recovery_random_rs
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k' m ℓ : ℕ} {R ε ε' η R_P : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hε'0 : 0 < ε') (hε'R : ε' < R) (hη0 : 0 < η)
    (hn_large :
      let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      2 * ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) ≤ ε' * (n : ℝ))
    (hk' : (k' : ℝ) ≤ (R - ε') * (n : ℝ))
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊)
    (hthr :
      let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      ∀ N₀ : ℕ, ∃ N ≥ N₀,
        LmsRlcThresholdSpec F N (L + 1)
          (listRecoveryComplementProfiles F N ⌈(1 - (1 - R - ε)) * (N : ℝ)⌉₊ ℓ L) R_P)
    (hred :
      let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      LmsRsReductionHypothesis F n (L + 1)
        (listRecoveryComplementProfiles F n m ℓ L) R_P)
    (hq :
      let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      ((4 * ((L + 1 : ℕ) : ℝ)) ^ (4 * (L + 1)) * R * (n : ℝ) / ε') *
        (2 : ℝ) ^
          (((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) + η) *
            (2 * ((L + 1 : ℕ) : ℝ)) / ε') ≤
        (Fintype.card F : ℝ)) :
    let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
    1 - (2 : ℝ) ^ (-(η * (n : ℝ))) ≤
      randomRSProb F n k'
        (fun C ↦ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) := by
  dsimp only
  set L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
  have hx1 : 1 ≤ 2 * (ℓ : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hL_floor : ⌊(2 * (ℓ : ℝ) / ε) ^ ⌊2 * (ℓ : ℝ) / ε⌋₊⌋₊ ≤ L :=
    (theorem_3_1_list_size_le_rpow hε0 hx1).2
  obtain ⟨hq1, hq2⟩ := hq1_hq2_of_rs_alphabet_bound hn hℓ hε0 hRε hε'0 hε'R hη0 hL_floor hq
  have hR_le_RP : R ≤ R_P :=
    rlc_rate_le_lms_threshold_of_family_theorem_3_1 hℓ hR0 hε0 hRε hq1 hq2 hL_floor hthr
  exact corollary_4_1_list_recovery_random_rs_of_rate_le hn hℓ hR0 hε0 hRε hε'0 hε'R hη0
    hR_le_RP hn_large hk' hm hred hq

-- Theorem 1.2 (`\label{thm:main-2}`, `main.tex` lines 122–125).
/-- Main random Reed–Solomon list-recovery theorem: under the hypotheses of Section 4, for any
output list size `L ≥ ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊`, a random Reed–Solomon code of
dimension `k' ≤ (R - ε') * n` in `Fin n → F` is `(1 - R - ε, ℓ, L)`-list-recoverable with
probability at least `1 - 2 ^ (-η * n)`. -/
theorem theorem_1_2_main_rs
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k' m ℓ L : ℕ} {R ε ε' η R_P : ℝ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hR0 : 0 < R) (hε0 : 0 < ε) (hRε : R + ε < 1)
    (hε'0 : 0 < ε') (hε'R : ε' < R) (hη0 : 0 < η)
    (hL : ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊ ≤ L)
    (hn_large :
      let L₀ : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      2 * ((L₀ + 1 : ℕ) : ℝ) * (((L₀ + 1 : ℕ) : ℝ) + 1) ≤ ε' * (n : ℝ))
    (hk' : (k' : ℝ) ≤ (R - ε') * (n : ℝ))
    (hm : m = ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊)
    (hthr :
      let L₀ : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      ∀ N₀ : ℕ, ∃ N ≥ N₀,
        LmsRlcThresholdSpec F N (L₀ + 1)
          (listRecoveryComplementProfiles F N ⌈(1 - (1 - R - ε)) * (N : ℝ)⌉₊ ℓ L₀) R_P)
    (hred :
      let L₀ : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      LmsRsReductionHypothesis F n (L₀ + 1)
        (listRecoveryComplementProfiles F n m ℓ L₀) R_P)
    (hq :
      let L₀ : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
      ((4 * ((L₀ + 1 : ℕ) : ℝ)) ^ (4 * (L₀ + 1)) * R * (n : ℝ) / ε') *
        (2 : ℝ) ^
          (((Real.logb 2 (ℓ : ℝ) + 2) * ((L₀ + 1 : ℕ) : ℝ) + η) *
            (2 * ((L₀ + 1 : ℕ) : ℝ)) / ε') ≤
        (Fintype.card F : ℝ)) :
    1 - (2 : ℝ) ^ (-(η * (n : ℝ))) ≤
      randomRSProb F n k'
        (fun C ↦ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L) := by
  refine (corollary_4_1_list_recovery_random_rs hn hℓ hR0 hε0 hRε hε'0 hε'R hη0
    hn_large hk' hm hthr hred hq).trans ?_
  exact randomRSProb_mono F fun C hC ↦ InformationTheory.IsListRecoverable.mono_listSize hC hL

/-- Joint parameter non-vacuity witness for Corollary 4.1 (`R = 1/4`, `ε = 1/2`, `ε' = 1/8`,
`η = 1`, `ℓ = 1`, `L = 256`, `n = 1060896`, `k' = 132612`) over a sufficiently large prime field
`ZMod p`, verifying all numeric/alphabet inequalities simultaneously and showing that
`corollary_4_1_list_recovery_random_rs` yields `1 - 2 ^ (-(η * n)) ≤ randomRSProb ...` whenever
`hthr` and `hred` hold. -/
theorem corollary_4_1_parameters_nonvacuous :
    let n : ℕ := 1060896
    let k' : ℕ := 132612
    let ℓ : ℕ := 1
    let R : ℝ := 1 / 4
    let ε : ℝ := 1 / 2
    let ε' : ℝ := 1 / 8
    let η : ℝ := 1
    let L : ℕ := ⌊(2 * (ℓ : ℝ) / ε) ^ (2 * (ℓ : ℝ) / ε)⌋₊
    let m : ℕ := ⌈(1 - (1 - R - ε)) * (n : ℝ)⌉₊
    ∃ p : ℕ, ∃ hp : Nat.Prime p,
      let _ : Fact p.Prime := ⟨hp⟩
      let F := ZMod p
      1 ≤ n ∧ 1 ≤ ℓ ∧ 0 < R ∧ 0 < ε ∧ R + ε < 1 ∧
        0 < ε' ∧ ε' < R ∧ 0 < η ∧ L = 256 ∧
        2 * ((L + 1 : ℕ) : ℝ) * (((L + 1 : ℕ) : ℝ) + 1) ≤ ε' * (n : ℝ) ∧
        (k' : ℝ) ≤ (R - ε') * (n : ℝ) ∧
        ((4 * ((L + 1 : ℕ) : ℝ)) ^ (4 * (L + 1)) * R * (n : ℝ) / ε') *
          (2 : ℝ) ^
            (((Real.logb 2 (ℓ : ℝ) + 2) * ((L + 1 : ℕ) : ℝ) + η) *
              (2 * ((L + 1 : ℕ) : ℝ)) / ε') ≤
          (Fintype.card F : ℝ) ∧
        (ℓ : ℝ) ^ (8 * R / ε + 6) ≤ (Fintype.card F : ℝ) ∧
        (ℓ : ℝ) * (2 : ℝ) ^ (4 / ε) ≤ (Fintype.card F : ℝ) ∧
        0 < 1 - (2 : ℝ) ^ (-(η * (n : ℝ))) ∧
        (∀ R_P : ℝ,
          (∀ N₀ : ℕ, ∃ N ≥ N₀,
            LmsRlcThresholdSpec F N (L + 1)
              (listRecoveryComplementProfiles F N ⌈(1 - (1 - R - ε)) * (N : ℝ)⌉₊ ℓ L) R_P) →
          LmsRsReductionHypothesis F n (L + 1)
            (listRecoveryComplementProfiles F n m ℓ L) R_P →
          1 - (2 : ℝ) ^ (-(η * (n : ℝ))) ≤
            randomRSProb F n k'
              (fun C ↦ IsListRecoverable (C : Set (Fin n → F)) (1 - R - ε) ℓ L)) := by
  dsimp only
  have hL_eq :
      ⌊(2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ)) ^ (2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ))⌋₊ = 256 := by
    have hbase : 2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ) = (4 : ℝ) := by norm_num
    have hpow : (4 : ℝ) ^ (4 : ℝ) = ((256 : ℕ) : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hbase, hpow, Nat.floor_natCast]
  set Q_req : ℕ :=
    ⌈((4 * ((256 + 1 : ℕ) : ℝ)) ^ (4 * (256 + 1)) * (1 / 4 : ℝ) *
        (1060896 : ℝ) / (1 / 8 : ℝ)) *
      (2 : ℝ) ^
        (((Real.logb 2 ((1 : ℕ) : ℝ) + 2) * ((256 + 1 : ℕ) : ℝ) + (1 : ℝ)) *
          (2 * ((256 + 1 : ℕ) : ℝ)) / (1 / 8 : ℝ))⌉₊
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes Q_req
  have : Fact p.Prime := ⟨hp⟩
  have hhn_large :
      2 * ((256 + 1 : ℕ) : ℝ) * (((256 + 1 : ℕ) : ℝ) + 1) ≤ (1 / 8 : ℝ) * (1060896 : ℝ) := by
    norm_num
  have hhk' : ((132612 : ℕ) : ℝ) ≤ (1 / 4 - 1 / 8 : ℝ) * (1060896 : ℝ) := by norm_num
  have hhq :
      ((4 * ((256 + 1 : ℕ) : ℝ)) ^ (4 * (256 + 1)) * (1 / 4 : ℝ) *
          (1060896 : ℝ) / (1 / 8 : ℝ)) *
        (2 : ℝ) ^
          (((Real.logb 2 ((1 : ℕ) : ℝ) + 2) * ((256 + 1 : ℕ) : ℝ) + (1 : ℝ)) *
            (2 * ((256 + 1 : ℕ) : ℝ)) / (1 / 8 : ℝ)) ≤
        (Fintype.card (ZMod p) : ℝ) := by
    rw [ZMod.card p]
    have hp_real : (Q_req : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    exact (Nat.le_ceil _).trans hp_real
  have hL_floor :
      ⌊(2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ)) ^ ⌊2 * ((1 : ℕ) : ℝ) / (1 / 2 : ℝ)⌋₊⌋₊ ≤ 256 := by
    rw [← hL_eq]
    exact (theorem_3_1_list_size_le_rpow (by norm_num) (by norm_num)).2
  obtain ⟨hq1_p, hq2_p⟩ := hq1_hq2_of_rs_alphabet_bound (n := 1060896) (ℓ := 1) (L := 256)
    (by omega) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hL_floor hhq
  have hpos_prob : 0 < 1 - (2 : ℝ) ^ (-(1 * ((1060896 : ℕ) : ℝ))) := by
    rw [sub_pos]
    have hexp : 0 < 1 * ((1060896 : ℕ) : ℝ) := by norm_num
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 * ((1060896 : ℕ) : ℝ)) :=
      Real.one_lt_rpow (by norm_num) hexp
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ hgt
  refine ⟨p, hp, by omega, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hL_eq, ?_, hhk', ?_, hq1_p, hq2_p, hpos_prob, ?_⟩
  · rw [hL_eq]
    exact hhn_large
  · rw [hL_eq]
    exact hhq
  · intro R_P hthr hred
    exact corollary_4_1_list_recovery_random_rs (n := 1060896) (k' := 132612) (ℓ := 1)
      (by omega) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; rw [hL_eq]; exact hhn_large) hhk' rfl hthr hred
      (by dsimp only; rw [hL_eq]; exact hhq)

end RandomReedSolomonListRecovery

end Papers.arxiv_2502_13877

end
