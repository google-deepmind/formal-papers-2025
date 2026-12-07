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

import Mathlib.Analysis.PSeries
import Papers.arxiv_2502_03154.SeriesAux

/-!
# Iterated-Logarithm Series Bounds and Weighted Product Jumps

Auxiliary iterated-logarithm tail bounds, disjoint-interval estimates, and Gamma-weighted product
jump results for *Infinite products with algebraic numbers* by Simon Kristensen and Mathias
Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_03154.tsum_rpow_lt_of_rpow_le`: tail bound for
  `∑ ‖α_{N + k, 1}‖ ^ (-1 + 1 / (log log ‖α_{N + k, 1}‖) ^ (3 + ε))` under polynomial growth.
- `Papers.arxiv_2502_03154.sum_Icc_rpow_lt_of_two_pow_lt`,
  `Papers.arxiv_2502_03154.tsum_rpow_lt_of_two_pow_lt`,
  `Papers.arxiv_2502_03154.eventually_sum_Icc_rpow_lt_of_disjoint`: single-interval, tail, and
  pairwise-disjoint-interval bounds under `2 ^ n < ‖α_{n, 1}‖`.
- `Papers.arxiv_2502_03154.infinite_jump_and_prod_lt_of_limsup_eq_top`: simultaneous
  prefix-maximum jump and weighted product lower bounds along infinitely many indices `N` under
  factorial/Gamma root divergence.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 2):
  - Lemma 10 (`lem:bound_series_general`): `tsum_rpow_lt_of_rpow_le`.
  - Lemma 11 (`lem:bound_series_an>2n`): `tsum_rpow_lt_of_two_pow_lt`.
  - Lemma 12 (`lem:bound_prod_an_huge`): `infinite_jump_and_prod_lt_of_limsup_eq_top`.
  - Corollary 13 (`cor:bound_series_an>2n`): `sum_Icc_rpow_lt_of_two_pow_lt`,
    `eventually_sum_Icc_rpow_lt_of_disjoint`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set

private lemma mono_from_step' {a : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : a m ≤ a n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

private lemma prod_Icc_le_prod_Icc_of_one_le' {f : ℕ → ℝ} {a b c : ℕ} (hbc : b ≤ c)
    (hf : ∀ i ∈ Finset.Icc a c, 1 ≤ f i) :
    ∏ i ∈ Finset.Icc a b, f i ≤ ∏ i ∈ Finset.Icc a c, f i := by
  have hsub : Finset.Icc a b ⊆ Finset.Icc a c := Finset.Icc_subset_Icc_right hbc
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hsub hi)))
    (Finset.one_le_prod₀ fun i hi ↦ hf i (Finset.sdiff_subset hi))

private lemma exists_gt_of_limsup_eq_top' {a : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (a n : EReal)) Filter.atTop = ⊤) (B : ℝ) (m₀ : ℕ) :
    ∃ n ≥ m₀, B < a n := by
  by_contra! hle
  have hev : ∀ᶠ n in atTop, (a n : EReal) ≤ (B : EReal) :=
    eventually_atTop.mpr ⟨m₀, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hle n hn)⟩
  have htop := Filter.limsup_le_of_le (h := hev)
  rw [hlim, top_le_iff] at htop
  exact EReal.coe_ne_top B htop

/-! ### Iterated-logarithm series and interval bounds -/

/-- If `(‖α_{n,1}‖)_{n ≥ 1}` is nondecreasing and satisfies `n ^ (1 + ε) ≤ ‖α_{n,1}‖` eventually
for `ε > 0`, then for all sufficiently large `N` the series
`∑' k, ‖α_{N + k, 1}‖ ^ (-1 + 1 / (log log ‖α_{N + k, 1}‖) ^ (3 + ε))` is summable and strictly
bounded above by `‖α_{N, 1}‖ ^ (-ε / (2 * (1 + ε)))`. -/
theorem tsum_rpow_lt_of_rpow_le {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Summable (fun k : ℕ ↦
        ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) ∧
      (∑' k : ℕ,
        ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) <
        ‖α N 1‖ ^ (-ε / (2 * (1 + ε))) := by
  obtain ⟨n₀, hn₀_1, hn₀_grow⟩ := hgrow
  set ε' : ℝ := 3 * ε / 4
  have hε' : 0 < ε' := by positivity
  set δ : ℝ := ε / (4 * (1 + ε))
  have hδ : 0 < δ := by positivity
  have h1δ : 0 < 1 - δ := by
    have : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hprod_exp : (1 + ε) * (1 - δ) = 1 + ε' := by
    dsimp [δ, ε']; field_simp; ring
  set B₁ : ℝ := exp (exp ((1 / δ) ^ (1 / (3 + ε)) + 1))
  set B₂ : ℝ := (2 + 1 / ε') ^ (4 * (1 + ε) / ε) + 1
  set B : ℝ := max B₁ B₂
  have hB_pos : 0 < B := lt_of_lt_of_le (exp_pos _) (le_max_left _ _)
  let N₀ : ℕ := max n₀ (⌊B⌋₊ + 1)
  have hN₀_1 : 1 ≤ N₀ := hn₀_1.trans (le_max_left _ _)
  have hN₀_n₀ : n₀ ≤ N₀ := le_max_left _ _
  have hy_gt_B (n : ℕ) (hn : N₀ ≤ n) : B < ‖α n 1‖ ∧ 1 < ‖α n 1‖ := by
    have hBn : B < (n : ℝ) :=
      (Nat.lt_floor_add_one B).trans_le
        (by exact_mod_cast (le_max_right n₀ (⌊B⌋₊ + 1)).trans hn)
    have h1B : 1 ≤ B := (one_le_exp (exp_pos _).le).trans (le_max_left _ _)
    have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt h1B hBn
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + ε) := rpow_le_rpow_of_exponent_le hn1.le (by linarith)
    have hyn : (n : ℝ) ≤ ‖α n 1‖ := hpow.trans (hn₀_grow n (hN₀_n₀.trans hn))
    exact ⟨hBn.trans_le hyn, hn1.trans_le hyn⟩
  have hterm_le (n : ℕ) (hn : N₀ ≤ n) :
      ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε)) ≤ 1 / ‖α n 1‖ ^ (1 - δ) := by
    obtain ⟨hB, h1⟩ := hy_gt_B n hn
    have hB₁_lt : B₁ < ‖α n 1‖ := (le_max_left B₁ B₂).trans_lt hB
    have hlog1 : exp ((1 / δ) ^ (1 / (3 + ε)) + 1) < log ‖α n 1‖ := by
      rw [← log_exp (exp ((1 / δ) ^ (1 / (3 + ε)) + 1))]
      exact log_lt_log (exp_pos _) hB₁_lt
    have hlog2 : (1 / δ) ^ (1 / (3 + ε)) < log (log ‖α n 1‖) := by
      have hlt : (1 / δ) ^ (1 / (3 + ε)) + 1 < log (log ‖α n 1‖) := by
        have h := log_lt_log (exp_pos _) hlog1
        rwa [log_exp] at h
      linarith [rpow_nonneg (one_div_nonneg.mpr hδ.le) (1 / (3 + ε))]
    have h3ε : 0 < 3 + ε := by linarith
    have hpow_gt : 1 / δ < (log (log ‖α n 1‖)) ^ (3 + ε) := by
      calc 1 / δ = ((1 / δ) ^ (1 / (3 + ε))) ^ (3 + ε) := by
            rw [← rpow_mul (by positivity), one_div_mul_cancel h3ε.ne', rpow_one]
        _ < (log (log ‖α n 1‖)) ^ (3 + ε) := rpow_lt_rpow (by positivity) hlog2 h3ε
    have hexp_le : -1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε) ≤ -(1 - δ) := by
      have : 1 / (log (log ‖α n 1‖)) ^ (3 + ε) < δ := by
        simpa [one_div] using (one_div_lt_one_div (lt_trans (by positivity) hpow_gt)
          (by positivity)).mpr hpow_gt
      linarith
    calc ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε))
        ≤ ‖α n 1‖ ^ (-(1 - δ)) := rpow_le_rpow_of_exponent_le h1.le hexp_le
      _ = 1 / ‖α n 1‖ ^ (1 - δ) := by rw [rpow_neg (by positivity), one_div]
  let b : ℕ → ℝ := fun n ↦ if n < N₀ then (n : ℝ) ^ (1 + ε') else ‖α n 1‖ ^ (1 - δ)
  have hb_grow (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (1 + ε') ≤ b n := by
    dsimp [b]
    split_ifs with hlt
    · exact le_rfl
    · rw [← hprod_exp, rpow_mul (Nat.cast_nonneg n)]
      exact rpow_le_rpow (by positivity) (hn₀_grow n (hN₀_n₀.trans (not_lt.mp hlt))) h1δ.le
  have hb_mono (n : ℕ) (hn : 1 ≤ n) : b n ≤ b (n + 1) := by
    dsimp [b]
    split_ifs with h1 h2 h2
    · exact rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) (by positivity)
    · have heq : n + 1 = N₀ := by omega
      rw [heq]
      calc (n : ℝ) ^ (1 + ε') ≤ (N₀ : ℝ) ^ (1 + ε') :=
            rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast (by omega : n ≤ N₀)) (by positivity)
        _ = ((N₀ : ℝ) ^ (1 + ε)) ^ (1 - δ) := by rw [← rpow_mul (Nat.cast_nonneg N₀), hprod_exp]
        _ ≤ ‖α N₀ 1‖ ^ (1 - δ) :=
            rpow_le_rpow (by positivity) (hn₀_grow N₀ hN₀_n₀) h1δ.le
    · omega
    · exact rpow_le_rpow (norm_nonneg _) (hmono n hn) h1δ.le
  refine ⟨N₀, hN₀_1, fun N hN ↦ ?_⟩
  obtain ⟨hsum_b, hlt_b⟩ := tsum_one_div_lt_of_rpow_le hε' hb_mono hb_grow (hN₀_1.trans hN)
  have hb_eq (k : ℕ) : b (N + k) = ‖α (N + k) 1‖ ^ (1 - δ) := by
    simp [b, show ¬ N + k < N₀ by omega]
  have hsum_f : Summable (fun k : ℕ ↦
      ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) :=
    hsum_b.of_nonneg_of_le (fun _ ↦ rpow_nonneg (norm_nonneg _) _) fun k ↦ by
      rw [hb_eq]; exact hterm_le (N + k) (by omega)
  refine ⟨hsum_f, ?_⟩
  have hle_tsum : (∑' k : ℕ,
      ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) ≤
      ∑' k : ℕ, 1 / b (N + k) :=
    Summable.tsum_le_tsum (fun k ↦ by rw [hb_eq]; exact hterm_le (N + k) (by omega)) hsum_f hsum_b
  obtain ⟨hBN, h1N⟩ := hy_gt_B N hN
  have hB₂_lt : (2 + 1 / ε') ^ (4 * (1 + ε) / ε) < ‖α N 1‖ :=
    lt_of_lt_of_le (by dsimp [B₂]; linarith) (le_max_right B₁ B₂) |>.trans hBN
  have hconst_lt : 2 + 1 / ε' < ‖α N 1‖ ^ (ε / (4 * (1 + ε))) := by
    have hexp_pos : 0 < ε / (4 * (1 + ε)) := by positivity
    calc 2 + 1 / ε'
        = ((2 + 1 / ε') ^ (4 * (1 + ε) / ε)) ^ (ε / (4 * (1 + ε))) := by
          rw [← rpow_mul (by positivity),
            show 4 * (1 + ε) / ε * (ε / (4 * (1 + ε))) = 1 by field_simp, rpow_one]
      _ < ‖α N 1‖ ^ (ε / (4 * (1 + ε))) := rpow_lt_rpow (by positivity) hB₂_lt hexp_pos
  have hbN_pow : b N ^ (ε' / (1 + ε')) =
      ‖α N 1‖ ^ (ε / (4 * (1 + ε))) * ‖α N 1‖ ^ (ε / (2 * (1 + ε))) := by
    have hN0 : b N = ‖α N 1‖ ^ (1 - δ) := by simpa using hb_eq 0
    rw [hN0, ← rpow_mul (norm_nonneg _), ← rpow_add (zero_lt_one.trans h1N)]
    congr 1; dsimp [δ, ε']; field_simp; ring
  calc (∑' k : ℕ, ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε)))
      ≤ ∑' k : ℕ, 1 / b (N + k) := hle_tsum
    _ < (2 + 1 / ε') / b N ^ (ε' / (1 + ε')) := hlt_b
    _ = (2 + 1 / ε') / (‖α N 1‖ ^ (ε / (4 * (1 + ε))) * ‖α N 1‖ ^ (ε / (2 * (1 + ε)))) := by
        rw [hbN_pow]
    _ < ‖α N 1‖ ^ (ε / (4 * (1 + ε))) /
          (‖α N 1‖ ^ (ε / (4 * (1 + ε))) * ‖α N 1‖ ^ (ε / (2 * (1 + ε)))) :=
        div_lt_div_of_pos_right hconst_lt (by positivity)
    _ = ‖α N 1‖ ^ (-ε / (2 * (1 + ε))) := by
        have hpos1 : 0 < ‖α N 1‖ ^ (ε / (4 * (1 + ε))) := rpow_pos_of_pos (zero_lt_one.trans h1N) _
        rw [div_mul_eq_div_div, div_self hpos1.ne', one_div,
          show -ε / (2 * (1 + ε)) = -(ε / (2 * (1 + ε))) by ring, rpow_neg (norm_nonneg _)]

private lemma antitoneOn_rpow_log_log {p : ℝ} (hp : 0 < p) {y x : ℝ}
    (hy : exp (exp 1) ≤ y) (hyx : y ≤ x) :
    x ^ (-1 + 1 / (log (log x)) ^ p) ≤ y ^ (-1 + 1 / (log (log y)) ^ p) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos _) hy
  have hx_ge_one : 1 ≤ x := (one_le_exp (exp_pos _).le).trans (hy.trans hyx)
  have hlogy_ge : exp 1 ≤ log y := by
    rw [← log_exp (exp 1)]; exact log_le_log (exp_pos _) hy
  have hlogy_pos : 0 < log y := lt_of_lt_of_le (exp_pos _) hlogy_ge
  have hlog_le : log y ≤ log x := log_le_log hy_pos hyx
  have hllogy_ge_one : 1 ≤ log (log y) := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hlogy_ge
  have hllog_le : log (log y) ≤ log (log x) := log_le_log hlogy_pos hlog_le
  have hpow_ge_one : 1 ≤ (log (log y)) ^ p := one_le_rpow hllogy_ge_one hp.le
  have hpow_le : (log (log y)) ^ p ≤ (log (log x)) ^ p :=
    rpow_le_rpow (zero_le_one.trans hllogy_ge_one) hllog_le hp.le
  have hexp_le : -1 + 1 / (log (log x)) ^ p ≤ -1 + 1 / (log (log y)) ^ p := by gcongr
  have hexp_nonpos : -1 + 1 / (log (log y)) ^ p ≤ 0 := by
    have : 1 / (log (log y)) ^ p ≤ 1 :=
      (div_le_one (zero_lt_one.trans_le hpow_ge_one)).mpr hpow_ge_one
    linarith
  calc x ^ (-1 + 1 / (log (log x)) ^ p)
      ≤ x ^ (-1 + 1 / (log (log y)) ^ p) := rpow_le_rpow_of_exponent_le hx_ge_one hexp_le
    _ ≤ y ^ (-1 + 1 / (log (log y)) ^ p) := rpow_le_rpow_of_nonpos hy_pos hyx hexp_nonpos

private lemma exp_one_le_sixteen_div_fifteen_pow : exp 1 ≤ (16 / 15 : ℝ) ^ 16 := by
  have h1 : (15 / 16 : ℝ) ≤ exp (-1 / 16 : ℝ) := by linarith [add_one_le_exp (-1 / 16 : ℝ)]
  have hpow : (15 / 16 : ℝ) ^ 16 ≤ (exp 1)⁻¹ := by
    calc (15 / 16 : ℝ) ^ 16 ≤ (exp (-1 / 16 : ℝ)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
      _ = exp (-1) := by rw [← exp_nat_mul]; norm_num
      _ = (exp 1)⁻¹ := exp_neg 1
  have hinv := inv_anti₀ (by positivity) hpow
  rw [inv_inv] at hinv
  exact hinv.trans_eq (by norm_num)

private lemma exp_exp_two_lt_two_pow_sixteen : exp (exp 2) < (2 : ℝ) ^ 16 := by
  have he1 : exp 1 < 3 := exp_one_le_sixteen_div_fifteen_pow.trans_lt (by norm_num)
  have he2 : exp 2 < 9 := by
    calc exp 2 = exp (1 + 1) := by norm_num
      _ = exp 1 * exp 1 := exp_add 1 1
      _ < 3 * 3 := mul_lt_mul'' he1 he1 (exp_pos 1).le (exp_pos 1).le
      _ = 9 := by norm_num
  have he9 : exp 9 < (2 : ℝ) ^ 16 := by
    rw [show exp 9 = (exp 1) ^ 9 by rw [← exp_nat_mul]; norm_num]
    exact (pow_lt_pow_left₀ he1 (exp_pos 1).le (by omega)).trans (by norm_num)
  exact (exp_lt_exp.mpr he2).trans he9

private lemma four_div_log_two_lt_six : 4 / log 2 < 6 := by
  have he2_lt_8 : exp 2 < (2 : ℝ) ^ 3 := by
    have he1 := exp_one_le_sixteen_div_fifteen_pow
    calc exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      _ ≤ (16 / 15 : ℝ) ^ 16 * (16 / 15 : ℝ) ^ 16 :=
          mul_le_mul he1 he1 (exp_pos 1).le (by positivity)
      _ < (2 : ℝ) ^ 3 := by norm_num
  have h2_lt : 2 < 3 * log 2 := by
    have h := log_lt_log (exp_pos 2) he2_lt_8
    rwa [log_exp, log_pow, Nat.cast_ofNat] at h
  rw [div_lt_iff₀ (log_pos one_lt_two)]
  linarith

private lemma uniform_sum_Icc_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, 16 ≤ T₀ ∧ ∀ {α : ℕ → ℕ → ℂ},
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) →
      ∀ {t k : ℕ}, T₀ ≤ t → t ≤ k →
      (∀ n ∈ Finset.Icc t k, (2 : ℝ) ^ n < ‖α n 1‖) →
      (∑ n ∈ Finset.Icc t k, ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε))) ≤
        (6 * log ‖α t 1‖ + 1) * ‖α t 1‖ ^ (-1 + 1 / (log (log ‖α t 1‖)) ^ (3 + ε)) ∧
      (6 * log ‖α t 1‖ + 1) * ‖α t 1‖ ^ (-1 + 1 / (log (log ‖α t 1‖)) ^ (3 + ε)) <
        ‖α t 1‖ ^ (-1 + 1 / (log (log ‖α t 1‖)) ^ (3 + ε / 2)) := by
  classical
  let m : ℕ := ⌊4 + ε / 2⌋₊ + 2
  set W₀ : ℝ := max ((2 : ℝ) ^ (2 / ε)) (6 * (m.factorial : ℝ) + 1)
  let T₀ : ℕ := max 16 (⌊exp W₀ / log 2⌋₊ + 1)
  refine ⟨T₀, le_max_left _ _, fun {α} hmono {t k} ht htk h2 ↦ ?_⟩
  have ht16 : 16 ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := by omega
  have hyt_2t : (2 : ℝ) ^ t < ‖α t 1‖ := h2 t (Finset.mem_Icc.mpr ⟨le_rfl, htk⟩)
  have h2_16_le : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ one_le_two ht16
  have hyt_gt_ee2 : exp (exp 2) < ‖α t 1‖ :=
    exp_exp_two_lt_two_pow_sixteen.trans_le (h2_16_le.trans hyt_2t.le)
  have hee_lt_ee2 : exp (exp 1) < exp (exp 2) := exp_lt_exp.mpr (exp_lt_exp.mpr one_lt_two)
  have hyt_pos : 0 < ‖α t 1‖ := lt_trans (exp_pos _) hyt_gt_ee2
  set u : ℝ := log ‖α t 1‖
  have hu_gt_e2 : exp 2 < u := by
    rw [← log_exp (exp 2)]; exact log_lt_log (exp_pos _) hyt_gt_ee2
  have hu_pos : 0 < u := lt_trans (exp_pos 2) hu_gt_e2
  set w : ℝ := log u
  have hw_gt_2 : 2 < w := by
    rw [← log_exp 2]; exact log_lt_log (exp_pos 2) hu_gt_e2
  have hw_gt_W₀ : W₀ < w := by
    have ht_gt : exp W₀ / log 2 < (t : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le
        (by exact_mod_cast (le_max_right 16 (⌊exp W₀ / log 2⌋₊ + 1)).trans ht)
    have hexp_lt_u : exp W₀ < u := by
      have h1 : exp W₀ < (t : ℝ) * log 2 := (div_lt_iff₀ (log_pos one_lt_two)).mp ht_gt
      have h2' : (t : ℝ) * log 2 < u := by rw [← log_pow]; exact log_lt_log (by positivity) hyt_2t
      exact h1.trans h2'
    rw [← log_exp W₀]
    exact log_lt_log (exp_pos W₀) hexp_lt_u
  set f : ℝ → ℝ := fun x ↦ x ^ (-1 + 1 / (log (log x)) ^ (3 + ε))
  have hf_pos : 0 < f ‖α t 1‖ := rpow_pos_of_pos hyt_pos _
  set K : ℕ := ⌊4 / log 2 * u⌋₊
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc t k) (· ≤ K)
    (fun n ↦ f ‖α n 1‖)).symm
  have hs1 : (∑ n ∈ (Finset.Icc t k).filter (· ≤ K), f ‖α n 1‖) ≤ 6 * u * f ‖α t 1‖ := by
    have hterm (n : ℕ) (hn : n ∈ (Finset.Icc t k).filter (· ≤ K)) : f ‖α n 1‖ ≤ f ‖α t 1‖ := by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact antitoneOn_rpow_log_log (by linarith) (hee_lt_ee2.trans hyt_gt_ee2).le
        (mono_from_step' hmono ht1 hn.1.1)
    have hcard : (((Finset.Icc t k).filter (· ≤ K)).card : ℝ) ≤ 6 * u := by
      have hsub : (Finset.Icc t k).filter (· ≤ K) ⊆ Finset.Icc 1 K := fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Icc.mpr ⟨ht1.trans hn.1.1, hn.2⟩
      have hc1 : ((Finset.Icc t k).filter (· ≤ K)).card ≤ K := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      calc (((Finset.Icc t k).filter (· ≤ K)).card : ℝ)
          ≤ (K : ℝ) := by exact_mod_cast hc1
        _ ≤ 4 / log 2 * u := Nat.floor_le (by positivity)
        _ ≤ 6 * u := mul_le_mul_of_nonneg_right four_div_log_two_lt_six.le hu_pos.le
    calc (∑ n ∈ (Finset.Icc t k).filter (· ≤ K), f ‖α n 1‖)
        ≤ ∑ _n ∈ (Finset.Icc t k).filter (· ≤ K), f ‖α t 1‖ := Finset.sum_le_sum hterm
      _ = (((Finset.Icc t k).filter (· ≤ K)).card : ℝ) * f ‖α t 1‖ := by simp
      _ ≤ 6 * u * f ‖α t 1‖ := mul_le_mul_of_nonneg_right hcard hf_pos.le
  have hs2 : (∑ n ∈ (Finset.Icc t k).filter (¬ · ≤ K), f ‖α n 1‖) ≤ f ‖α t 1‖ := by
    set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr_pos : 0 < r := rpow_pos_of_pos zero_lt_two _
    have hr_lt : r < 3 / 4 := by
      have hsq : r ^ 2 = 1 / 2 := by rw [← rpow_natCast, ← rpow_mul zero_le_two]; norm_num
      nlinarith [sq_nonneg (3 / 4 - r)]
    have hr_lt_one : r < 1 := hr_lt.trans (by norm_num)
    have hterm2 (n : ℕ) (hn : n ∈ (Finset.Icc t k).filter (¬ · ≤ K)) :
        f ‖α n 1‖ ≤ r ^ (K + 1) * r ^ (n - (K + 1)) := by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have h2n_lt : (2 : ℝ) ^ n < ‖α n 1‖ := h2 n (Finset.mem_Icc.mpr hn.1)
      have h2n_ee2 : exp (exp 2) < (2 : ℝ) ^ n :=
        exp_exp_two_lt_two_pow_sixteen.trans_le (pow_le_pow_right₀ one_le_two (ht16.trans hn.1.1))
      have hf_2n : f ‖α n 1‖ ≤ f ((2 : ℝ) ^ n) :=
        antitoneOn_rpow_log_log (by linarith) (hee_lt_ee2.trans h2n_ee2).le h2n_lt.le
      have hllog_gt_2 : 2 < log (log ((2 : ℝ) ^ n)) := by
        have h1 : exp 2 < log ((2 : ℝ) ^ n) := by
          have h := log_lt_log (exp_pos _) h2n_ee2; rwa [log_exp] at h
        have h2' := log_lt_log (exp_pos 2) h1
        rwa [log_exp] at h2'
      have hpow_ge_2 : 2 ≤ (log (log ((2 : ℝ) ^ n))) ^ (3 + ε) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (3 + ε) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ ≤ (log (log ((2 : ℝ) ^ n))) ^ (3 + ε) :=
            rpow_le_rpow zero_le_two hllog_gt_2.le (by linarith)
      have hexp_le : -1 + 1 / (log (log ((2 : ℝ) ^ n))) ^ (3 + ε) ≤ -(1 / 2 : ℝ) := by
        have : 1 / (log (log ((2 : ℝ) ^ n))) ^ (3 + ε) ≤ 1 / 2 :=
          one_div_le_one_div_of_le zero_lt_two hpow_ge_2
        linarith
      have h1_le_2n : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      have hr_pow : ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) = r ^ (K + 1) * r ^ (n - (K + 1)) := by
        have hr_n : ((2 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) = r ^ n := by
          dsimp [r]
          rw [← rpow_natCast (2 : ℝ) n, ← rpow_mul zero_le_two, mul_comm,
            rpow_mul zero_le_two, rpow_natCast]
        rw [hr_n, ← pow_add, show K + 1 + (n - (K + 1)) = n by omega]
      exact hf_2n.trans ((rpow_le_rpow_of_exponent_le h1_le_2n hexp_le).trans_eq hr_pow)
    have hgeom : Summable (fun j : ℕ ↦ r ^ j) := summable_geometric_of_lt_one hr_pos.le hr_lt_one
    have hsum_r : (∑ n ∈ (Finset.Icc t k).filter (¬ · ≤ K), r ^ (K + 1) * r ^ (n - (K + 1))) ≤
        r ^ (K + 1) * (1 - r)⁻¹ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← tsum_geometric_of_lt_one hr_pos.le hr_lt_one]
      let S := (Finset.Icc t k).filter (¬ · ≤ K)
      have hbij : ∑ n ∈ S, r ^ (n - (K + 1)) = ∑ j ∈ S.image (· - (K + 1)), r ^ j := by
        refine (Finset.sum_image ?_).symm
        intro x hx y hy hxy
        dsimp [S] at hx hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        omega
      rw [hbij]
      exact hgeom.sum_le_tsum _ fun _ _ ↦ by positivity
    have hrK1_lt : r ^ (K + 1) < ‖α t 1‖ ^ (-2 : ℝ) := by
      have h4u : 4 * u < ((K + 1 : ℕ) : ℝ) * log 2 := by
        have hlt_fl : 4 * u / log 2 < ((K + 1 : ℕ) : ℝ) := by
          rw [← div_mul_eq_mul_div]
          exact_mod_cast Nat.lt_floor_add_one (4 / log 2 * u)
        exact (div_lt_iff₀ (log_pos one_lt_two)).mp hlt_fl
      have hyt4 : ‖α t 1‖ ^ (4 : ℝ) < (2 : ℝ) ^ (K + 1) := by
        have heq1 : ‖α t 1‖ ^ (4 : ℝ) = exp (4 * u) := by rw [rpow_def_of_pos hyt_pos, mul_comm]
        have heq2 : (2 : ℝ) ^ (K + 1) = exp (((K + 1 : ℕ) : ℝ) * log 2) := by
          rw [← log_pow]; exact (exp_log (by positivity)).symm
        rw [heq1, heq2]
        exact exp_lt_exp.mpr h4u
      calc r ^ (K + 1)
          = ((2 : ℝ) ^ (K + 1)) ^ (-(1 / 2 : ℝ)) := by
            dsimp [r]
            rw [← rpow_natCast (2 : ℝ) (K + 1), ← rpow_mul zero_le_two, mul_comm,
              rpow_mul zero_le_two, rpow_natCast]
        _ < (‖α t 1‖ ^ (4 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
            rpow_lt_rpow_of_neg (by positivity) hyt4 (by norm_num)
        _ = ‖α t 1‖ ^ (-2 : ℝ) := by rw [← rpow_mul hyt_pos.le]; norm_num
    have hinv_le : (1 - r)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h4_yt : 4 * ‖α t 1‖ ^ (-2 : ℝ) ≤ f ‖α t 1‖ := by
      have hyt_gt_4 : 4 < ‖α t 1‖ := lt_of_lt_of_le (by norm_num) (h2_16_le.trans hyt_2t.le)
      have h1_le_yt : 1 ≤ ‖α t 1‖ := by linarith
      calc 4 * ‖α t 1‖ ^ (-2 : ℝ)
          ≤ ‖α t 1‖ ^ (1 : ℝ) * ‖α t 1‖ ^ (-2 : ℝ) := by
            rw [rpow_one]; exact mul_le_mul_of_nonneg_right hyt_gt_4.le (by positivity)
        _ = ‖α t 1‖ ^ (-1 : ℝ) := by rw [← rpow_add hyt_pos]; norm_num
        _ ≤ f ‖α t 1‖ := by
            refine rpow_le_rpow_of_exponent_le h1_le_yt ?_
            have hw_pos : 0 < w := by linarith
            have : 0 < 1 / w ^ (3 + ε) := by positivity
            dsimp [f, w, u] at this ⊢; linarith
    calc (∑ n ∈ (Finset.Icc t k).filter (¬ · ≤ K), f ‖α n 1‖)
        ≤ ∑ n ∈ (Finset.Icc t k).filter (¬ · ≤ K), r ^ (K + 1) * r ^ (n - (K + 1)) :=
          Finset.sum_le_sum hterm2
      _ ≤ r ^ (K + 1) * (1 - r)⁻¹ := hsum_r
      _ ≤ ‖α t 1‖ ^ (-2 : ℝ) * 4 := mul_le_mul hrK1_lt.le hinv_le (by positivity) (by positivity)
      _ = 4 * ‖α t 1‖ ^ (-2 : ℝ) := mul_comm _ _
      _ ≤ f ‖α t 1‖ := h4_yt
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    calc (∑ n ∈ (Finset.Icc t k).filter (· ≤ K), f ‖α n 1‖) +
            (∑ n ∈ (Finset.Icc t k).filter (¬ · ≤ K), f ‖α n 1‖)
        ≤ 6 * u * f ‖α t 1‖ + f ‖α t 1‖ := add_le_add hs1 hs2
      _ = (6 * u + 1) * f ‖α t 1‖ := by ring
  · have hw_pos : 0 < w := by linarith
    have hw_2ε : (2 : ℝ) ^ (2 / ε) < w := (le_max_left _ _).trans_lt hw_gt_W₀
    have hw_m : 6 * (m.factorial : ℝ) + 1 < w := (le_max_right _ _).trans_lt hw_gt_W₀
    have hw_half : 2 ≤ w ^ (ε / 2) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (2 / ε)) ^ (ε / 2) := by
            rw [← rpow_mul zero_le_two, show 2 / ε * (ε / 2) = 1 by field_simp, rpow_one]
        _ ≤ w ^ (ε / 2) := rpow_le_rpow (by positivity) hw_2ε.le (by positivity)
    have hdiff_ge : 1 / (2 * w ^ (3 + ε / 2)) ≤
        1 / w ^ (3 + ε / 2) - 1 / w ^ (3 + ε) := by
      have hsplit_w : w ^ (3 + ε) = w ^ (3 + ε / 2) * w ^ (ε / 2) := by
        rw [← rpow_add hw_pos]; congr 1; ring
      have hle_half : 1 / w ^ (ε / 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hw_half
      rw [hsplit_w, show 1 / (w ^ (3 + ε / 2) * w ^ (ε / 2)) =
        (1 / w ^ (3 + ε / 2)) * (1 / w ^ (ε / 2)) by ring]
      have hpos_w : 0 < 1 / w ^ (3 + ε / 2) := by positivity
      calc 1 / (2 * w ^ (3 + ε / 2))
          = (1 / w ^ (3 + ε / 2)) * (1 - 1 / 2) := by ring
        _ ≤ (1 / w ^ (3 + ε / 2)) * (1 - 1 / w ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos_w.le
        _ = 1 / w ^ (3 + ε / 2) - (1 / w ^ (3 + ε / 2)) * (1 / w ^ (ε / 2)) := by ring
    have hu_gt_6w : 6 * w * w ^ (3 + ε / 2) < u := by
      have hu_ew : exp w = u := exp_log hu_pos
      have htaylor : w ^ m / (m.factorial : ℝ) ≤ exp w := pow_div_factorial_le_exp w hw_pos.le m
      have hm_ge : 4 + ε / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        have hlt_m : 4 + ε / 2 < ((⌊4 + ε / 2⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one (4 + ε / 2)
        have heq_m : m - 1 = ⌊4 + ε / 2⌋₊ + 1 := rfl
        rw [heq_m]; exact hlt_m.le
      have hw_rpow_le : w ^ (4 + ε / 2) ≤ w ^ (m - 1) := by
        rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by linarith) hm_ge
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hw_div_gt : 6 < w / (m.factorial : ℝ) := (lt_div_iff₀ hfac_pos).mpr (by linarith)
      calc 6 * w * w ^ (3 + ε / 2)
          = 6 * w ^ (4 + ε / 2) := by
            rw [mul_assoc]
            nth_rw 1 [← rpow_one w]
            rw [← rpow_add hw_pos]
            congr 2
            ring
        _ ≤ 6 * w ^ (m - 1) := mul_le_mul_of_nonneg_left hw_rpow_le (by norm_num)
        _ < (w / (m.factorial : ℝ)) * w ^ (m - 1) :=
            mul_lt_mul_of_pos_right hw_div_gt (by positivity)
        _ = w ^ m / (m.factorial : ℝ) := by
            rw [div_mul_eq_mul_div, ← pow_succ', show m - 1 + 1 = m by omega]
        _ ≤ exp w := htaylor
        _ = u := hu_ew
    have h3w_lt : 3 * w < u * (1 / (2 * w ^ (3 + ε / 2))) := by
      rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith
    have h6u1_lt : 6 * u + 1 < exp (3 * w) := by
      have h2_lt_e1 : (2 : ℝ) < exp 1 := by
        linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h8_lt_e3 : (8 : ℝ) < exp 3 := by
        rw [show exp 3 = (exp 1) ^ 3 by rw [← exp_nat_mul]; norm_num]
        exact (by norm_num : (8 : ℝ) = 2 ^ 3).trans_lt
          (pow_lt_pow_left₀ h2_lt_e1 zero_le_two (by omega))
      have hu_gt_1 : 1 < u := (one_le_exp zero_le_two).trans_lt hu_gt_e2
      calc 6 * u + 1 < 8 * u := by linarith
        _ = 8 * exp w := by rw [exp_log hu_pos]
        _ < exp 3 * exp w := mul_lt_mul_of_pos_right h8_lt_e3 (exp_pos w)
        _ = exp (3 + w) := (exp_add 3 w).symm
        _ ≤ exp (3 * w) := exp_le_exp.mpr (by linarith)
    calc (6 * u + 1) * f ‖α t 1‖
        < exp (3 * w) * f ‖α t 1‖ := mul_lt_mul_of_pos_right h6u1_lt hf_pos
      _ < exp (u * (1 / (2 * w ^ (3 + ε / 2)))) * f ‖α t 1‖ :=
          mul_lt_mul_of_pos_right (exp_lt_exp.mpr h3w_lt) hf_pos
      _ ≤ exp (u * (1 / w ^ (3 + ε / 2) - 1 / w ^ (3 + ε))) * f ‖α t 1‖ :=
          mul_le_mul_of_nonneg_right
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff_ge hu_pos.le)) hf_pos.le
      _ = ‖α t 1‖ ^ (-1 + 1 / w ^ (3 + ε / 2)) := by
          dsimp [f]; rw [rpow_def_of_pos hyt_pos, rpow_def_of_pos hyt_pos, ← exp_add]
          congr 1; dsimp [u, w]; ring

/-- **Corollary 13**: If `(‖α_{n,1}‖)_{n ≥ 1}` is nondecreasing
and `ε > 0`, then for all sufficiently large `t` and every `k ≥ t` such that `2 ^ n < ‖α_{n,1}‖` on
`[t, k]`,
`∑_{n=t}^k ‖α_{n,1}‖ ^ (-1 + 1 / (log log ‖α_{n,1}‖) ^ (3 + ε)) <
‖α_{t,1}‖ ^ (-1 + 1 / (log log ‖α_{t,1}‖) ^ (3 + ε / 2))`. -/
theorem sum_Icc_rpow_lt_of_two_pow_lt {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) :
    ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t → ∀ k : ℕ, t ≤ k →
      (∀ n ∈ Finset.Icc t k, (2 : ℝ) ^ n < ‖α n 1‖) →
      (∑ n ∈ Finset.Icc t k, ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε))) <
        ‖α t 1‖ ^ (-1 + 1 / (log (log ‖α t 1‖)) ^ (3 + ε / 2)) := by
  obtain ⟨T₀, hT₀, hbound⟩ := uniform_sum_Icc_rpow_bound hε
  exact ⟨T₀, by omega, fun t ht k htk h2 ↦
    let ⟨h1, h2'⟩ := hbound hmono ht htk h2; h1.trans_lt h2'⟩

/-- If `(‖α_{n,1}‖)_{n ≥ 1}` is nondecreasing, `ε > 0`, and `2 ^ n < ‖α_{n,1}‖` eventually, then
for all sufficiently large `N` the tail series
`∑' k, ‖α_{N + k, 1}‖ ^ (-1 + 1 / (log log ‖α_{N + k, 1}‖) ^ (3 + ε))` is summable and strictly
bounded above by `‖α_{N, 1}‖ ^ (-1 + 1 / (log log ‖α_{N, 1}‖) ^ (3 + ε / 2))`. -/
theorem tsum_rpow_lt_of_two_pow_lt {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (h2 : ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n → (2 : ℝ) ^ n < ‖α n 1‖) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Summable (fun k : ℕ ↦
        ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) ∧
      (∑' k : ℕ,
        ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) <
        ‖α N 1‖ ^ (-1 + 1 / (log (log ‖α N 1‖)) ^ (3 + ε / 2)) := by
  obtain ⟨n₁, hn₁_1, hn₁_2⟩ := h2
  obtain ⟨T₀, hT₀, hbound⟩ := uniform_sum_Icc_rpow_bound hε
  let N₀ : ℕ := max T₀ n₁
  refine ⟨N₀, hn₁_1.trans (le_max_right _ _), fun N hN ↦ ?_⟩
  have hNT₀ : T₀ ≤ N := (le_max_left _ _).trans hN
  have hNn₁ : n₁ ≤ N := (le_max_right _ _).trans hN
  set C : ℝ := (6 * log ‖α N 1‖ + 1) *
    ‖α N 1‖ ^ (-1 + 1 / (log (log ‖α N 1‖)) ^ (3 + ε))
  have hpart (M : ℕ) :
      (∑ k ∈ Finset.range M,
        ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) ≤ C := by
    rcases M.eq_zero_or_pos with rfl | hM
    · simp only [Finset.range_zero, Finset.sum_empty]
      have ⟨h1, _⟩ := hbound hmono hNT₀ le_rfl (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn; exact hn₁_2 n (hNn₁.trans hn.1))
      exact (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _).trans h1
    · have hbij : (∑ k ∈ Finset.range M,
          ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) =
          ∑ n ∈ Finset.Icc N (N + M - 1),
            ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε)) := by
        refine Finset.sum_nbij' (N + ·) (· - N) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · intro k _; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; omega
      rw [hbij]
      exact (hbound hmono hNT₀ (by omega) (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn; exact hn₁_2 n (hNn₁.trans hn.1))).1
  have hsum : Summable (fun k : ℕ ↦
      ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) :=
    summable_of_sum_range_le (fun _ ↦ rpow_nonneg (norm_nonneg _) _) hpart
  have htsum_le : (∑' k : ℕ,
      ‖α (N + k) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k) 1‖)) ^ (3 + ε))) ≤ C :=
    tsum_le_of_sum_range_le (fun _ ↦ rpow_nonneg (norm_nonneg _) _) hpart
  have hC_lt := (hbound hmono hNT₀ le_rfl (fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; exact hn₁_2 n (hNn₁.trans hn.1))).2
  exact ⟨hsum, htsum_le.trans_lt hC_lt⟩

/-- For any sequence of pairwise disjoint nonempty intervals `[t_j, k_j]` on which
`2 ^ n < ‖α_{n,1}‖` holds, all sufficiently large indices `j` satisfy
`∑_{n = t_j}^{k_j} ‖α_{n,1}‖ ^ (-1 + 1 / (log log ‖α_{n,1}‖) ^ (3 + ε)) <
‖α_{t_j, 1}‖ ^ (-1 + 1 / (log log ‖α_{t_j, 1}‖) ^ (3 + ε / 2))`. -/
theorem eventually_sum_Icc_rpow_lt_of_disjoint {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) {t k : ℕ → ℕ}
    (htk : ∀ j : ℕ, t j ≤ k j)
    (hdisj : Pairwise fun i j ↦ Disjoint (Finset.Icc (t i) (k i)) (Finset.Icc (t j) (k j)))
    (h2 : ∀ j : ℕ, ∀ n ∈ Finset.Icc (t j) (k j), (2 : ℝ) ^ n < ‖α n 1‖) :
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      (∑ n ∈ Finset.Icc (t j) (k j),
        ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε))) <
        ‖α (t j) 1‖ ^ (-1 + 1 / (log (log ‖α (t j) 1‖)) ^ (3 + ε / 2)) := by
  classical
  obtain ⟨T₀, _, hsingle⟩ := sum_Icc_rpow_lt_of_two_pow_lt hε hmono
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hmem_i : t i ∈ Finset.Icc (t i) (k i) := Finset.mem_Icc.mpr ⟨le_rfl, htk i⟩
    have hmem_j : t i ∈ Finset.Icc (t j) (k j) :=
      Finset.mem_Icc.mpr ⟨hij.symm.le, hij.trans_le (htk j)⟩
    exact Finset.disjoint_left.mp (hdisj hne) hmem_i hmem_j
  have hfin : {j : ℕ | t j < T₀}.Finite :=
    (Finset.finite_toSet (Finset.range T₀)).preimage hinj.injOn |>.subset fun j hj ↦ by
      simpa using hj
  let J₀ : ℕ := hfin.toFinset.sup id + 1
  refine ⟨J₀, fun j hj ↦ hsingle (t j) ?_ (k j) (htk j) (h2 j)⟩
  by_contra! hlt
  have hmem : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt
  have hle : j ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-! ### Factorial/Gamma root divergence and weighted product jumps -/

private lemma sum_Icc_gamma_telescope {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ) ≤
      Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) := by
  have htel : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ) =
        Gamma (((M + 1 : ℕ) : ℝ) + 1 + δ) - Gamma (2 + δ) := by
    intro M
    induction M with
    | zero =>
      have h0 : Finset.Icc 1 0 = ∅ := rfl
      rw [h0, Finset.sum_empty, show (((0 + 1 : ℕ) : ℝ) + 1 + δ) = 2 + δ by norm_num, sub_self]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]
      have hs_ne : ((m + 1 : ℕ) : ℝ) + 1 + δ ≠ 0 := by positivity
      have hg := Gamma_add_one hs_ne
      have hcast : (((m + 1 + 1 : ℕ) : ℝ) + 1 + δ) = (((m + 1 : ℕ) : ℝ) + 1 + δ) + 1 := by
        push_cast; ring
      rw [hcast, hg]; push_cast; ring
  rw [htel N]
  linarith [Gamma_pos_of_pos (by linarith : 0 < 2 + δ)]

/-- If `δ ∈ [0, 1)`, `D ≥ 1`, `D_i ≥ 1` for all `i ≥ 1`, and `(a_n)` is a sequence of positive
real numbers satisfying
`limsup_{n → ∞} a_n ^ (1 / (D^n Γ(n + 1 + δ) ∏_{i=1}^{n-1} D_i)) = ∞`,
then infinitely many `N ≥ 1` simultaneously satisfy the prefix-maximum jump inequality and the
weighted product lower bound on `a_{N + 1}`. -/
theorem infinite_jump_and_prod_lt_of_limsup_eq_top {δ : ℝ} (hδ : δ ∈ Ico 0 1)
    {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ} (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i)
    {a : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < a n)
    (hlim : Filter.limsup (fun n : ℕ ↦
      (((a n ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + 1 + δ) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    {N : ℕ | ∃ hN : 1 ≤ N,
      (1 + 1 / (N : ℝ) ^ 2) *
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
          (fun n : ℕ ↦ a n ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + 1 + δ) *
            ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)))) <
        a (N + 1) ^ (1 / ((D : ℝ) ^ (N + 1) * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
          ∏ i ∈ Finset.Icc 1 N, (D_seq i : ℝ))) ∧
      (((1 + 1 / (N : ℝ) ^ 2) ^
          ((D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
            ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
        ∏ n ∈ Finset.Icc 1 N, a n ^ ((n : ℝ) + δ)) ^ (D * D_seq N)) < a (N + 1)}.Infinite := by
  have hδ0 : 0 ≤ δ := hδ.1
  let W : ℕ → ℝ := fun n ↦
    (D : ℝ) ^ n * Gamma ((n : ℝ) + 1 + δ) * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)
  let H : ℕ → ℝ := fun n ↦ a n ^ (1 / W n)
  have hW_pos (n : ℕ) : 0 < W n := by
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hG_pos : 0 < Gamma ((n : ℝ) + 1 + δ) := Gamma_pos_of_pos (by positivity)
    have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) :=
      Finset.prod_pos fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact_mod_cast hD_seq i hi.1
    dsimp [W]; positivity
  have hinf_H : {N : ℕ | ∃ hN : 1 ≤ N,
      (1 + 1 / (N : ℝ) ^ 2) *
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ H < H (N + 1)}.Infinite :=
    infinite_jump_one_add_inv_sq hlim
  obtain ⟨n₀, hn₀_1, hn₀_gt⟩ := exists_gt_of_limsup_eq_top' hlim 1 1
  rw [Set.infinite_iff_exists_gt] at hinf_H ⊢
  intro M₀
  obtain ⟨N, ⟨hN1, hN_jump⟩, hN_gt⟩ := hinf_H (max M₀ n₀)
  have hN_n₀ : n₀ ≤ N := (le_max_right M₀ n₀).trans hN_gt.le
  have hN_M₀ : M₀ < N := lt_of_le_of_lt (le_max_left M₀ n₀) hN_gt
  refine ⟨N, ⟨hN1, ?_, ?_⟩, hN_M₀⟩
  · simpa [H, W] using hN_jump
  · let hneN : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩
    set S : ℝ := (Finset.Icc 1 N).sup' hneN H
    have hS_gt_1 : 1 < S :=
      hn₀_gt.trans_le (Finset.le_sup' H (Finset.mem_Icc.mpr ⟨hn₀_1, hN_n₀⟩))
    have hS_pos : 0 < S := zero_lt_one.trans hS_gt_1
    set U : ℝ := (D : ℝ) ^ N * Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) *
      ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
    have hW_succ : W (N + 1) = ((D * D_seq N : ℕ) : ℝ) * U := by
      have hprod_N : ∏ i ∈ Finset.Icc 1 N, (D_seq i : ℝ) =
          (∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) * (D_seq N : ℝ) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.prod_Icc_succ_top (by omega), show N - 1 + 1 = N by omega]
      dsimp [W, U]; rw [pow_succ, hprod_N]; push_cast; ring
    have hprod_a : ∏ n ∈ Finset.Icc 1 N, a n ^ ((n : ℝ) + δ) ≤ S ^ U := by
      have han_le (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
          a n ^ ((n : ℝ) + δ) ≤ S ^ (((n : ℝ) + δ) * W n) := by
        rw [Finset.mem_Icc] at hn
        have han_pos : 0 < a n := hpos n hn.1
        have hHn_le : H n ≤ S := Finset.le_sup' H (Finset.mem_Icc.mpr hn)
        have ha_eq : a n = H n ^ W n := by
          dsimp [H]; rw [← rpow_mul han_pos.le, one_div_mul_cancel (hW_pos n).ne', rpow_one]
        calc a n ^ ((n : ℝ) + δ)
            = (H n ^ W n) ^ ((n : ℝ) + δ) := by rw [← ha_eq]
          _ ≤ (S ^ W n) ^ ((n : ℝ) + δ) :=
              rpow_le_rpow (by positivity)
                (rpow_le_rpow (by positivity) hHn_le (hW_pos n).le) (by positivity)
          _ = S ^ (((n : ℝ) + δ) * W n) := by rw [← rpow_mul hS_pos.le, mul_comm]
      have hsum_exp : ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * W n ≤ U := by
        have hterm_W (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
            ((n : ℝ) + δ) * W n ≤
              ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
                (((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ)) := by
          rw [Finset.mem_Icc] at hn
          have hDn : (D : ℝ) ^ n ≤ (D : ℝ) ^ N :=
            pow_le_pow_right₀ (by exact_mod_cast hD) hn.2
          have hPn : ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) ≤
              ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) :=
            prod_Icc_le_prod_Icc_of_one_le' (Nat.sub_le_sub_right hn.2 1)
              (fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact_mod_cast hD_seq i hi.1)
          have hmul : (D : ℝ) ^ n * (∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) ≤
              (D : ℝ) ^ N * (∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) :=
            mul_le_mul hDn hPn (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
          have hnn : 0 ≤ ((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ) :=
            mul_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le
          calc ((n : ℝ) + δ) * W n
              = ((D : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) *
                  (((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ)) := by dsimp [W]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hmul hnn
        calc ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * W n
            ≤ ∑ n ∈ Finset.Icc 1 N,
                ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
                  (((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ)) := Finset.sum_le_sum hterm_W
          _ = ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * Gamma ((n : ℝ) + 1 + δ) := by
              rw [← Finset.mul_sum]
          _ ≤ ((D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) *
                Gamma (((N + 1 : ℕ) : ℝ) + 1 + δ) :=
              mul_le_mul_of_nonneg_left (sum_Icc_gamma_telescope hδ0 N) (by positivity)
          _ = U := by dsimp [U]; ring
      calc ∏ n ∈ Finset.Icc 1 N, a n ^ ((n : ℝ) + δ)
          ≤ ∏ n ∈ Finset.Icc 1 N, S ^ (((n : ℝ) + δ) * W n) :=
            Finset.prod_le_prod₀ (fun n hn ↦
              rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _) han_le
        _ = S ^ (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + δ) * W n) :=
            (rpow_sum_of_pos hS_pos _ _).symm
        _ ≤ S ^ U := rpow_le_rpow_of_exponent_le hS_gt_1.le hsum_exp
    have haN1_eq : H (N + 1) ^ W (N + 1) = a (N + 1) := by
      dsimp [H]
      rw [← rpow_mul (hpos (N + 1) (by omega)).le, one_div_mul_cancel (hW_pos (N + 1)).ne',
        rpow_one]
    have hprod_nn : 0 ≤ ∏ n ∈ Finset.Icc 1 N, a n ^ ((n : ℝ) + δ) :=
      Finset.prod_nonneg fun n hn ↦ rpow_nonneg (hpos n (Finset.mem_Icc.mp hn).1).le _
    calc (((1 + 1 / (N : ℝ) ^ 2) ^ U * ∏ n ∈ Finset.Icc 1 N, a n ^ ((n : ℝ) + δ)) ^
            (D * D_seq N))
        ≤ (((1 + 1 / (N : ℝ) ^ 2) ^ U * S ^ U) ^ (D * D_seq N)) :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) hprod_nn)
            (mul_le_mul_of_nonneg_left hprod_a (by positivity)) _
      _ = (((1 + 1 / (N : ℝ) ^ 2) * S) ^ U) ^ (D * D_seq N) := by
          rw [mul_rpow (by positivity) hS_pos.le]
      _ = ((1 + 1 / (N : ℝ) ^ 2) * S) ^ W (N + 1) := by
          rw [← rpow_natCast (((1 + 1 / (N : ℝ) ^ 2) * S) ^ U), ← rpow_mul (by positivity),
            hW_succ, mul_comm U]
      _ < H (N + 1) ^ W (N + 1) :=
          rpow_lt_rpow (by positivity) hN_jump (hW_pos (N + 1))
      _ = a (N + 1) := haN1_eq

end Papers.arxiv_2502_03154
