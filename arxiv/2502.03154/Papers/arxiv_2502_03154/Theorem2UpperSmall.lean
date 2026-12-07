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

public import Papers.arxiv_2502_03154.Theorem2UpperLarge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2502_03154.DoubleLogAux

/-!
# Upper Bound for Theorem 2: Infinitely Often Subexponential Regime (Shared Helpers and Case 3)

This module establishes the shared analytic helpers, factorial/Gamma weight estimates, and Case 3 of
the upper bound lemma in Section 4 of *Infinite products with algebraic numbers* by Simon Kristensen
and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_03154.weightW`: factorial/Gamma weight sequence `W_δ(n)` and its telescoping
  estimates (`weightW_zero`, `sum_Icc_mul_weightW_zero_le`, `sum_Icc_inv_sq_mul_weightW_zero_le`).
- `Papers.arxiv_2502_03154.subexp_prefix_M1_le`,
  `Papers.arxiv_2502_03154.subexp_tail_split_lt`: prefix `M_1` bound and tail `S_1 + S_2` split
  for the infinitely-often subexponential regime (`‖α_{n, 1}‖ ≤ 2 ^ n` i.o.).
- `Papers.arxiv_2502_03154.lemma_upper_bound_2_case3`: Case 3 of the upper bound lemma
  (`‖α_{n, 1}‖ ≤ 2 ^ n` infinitely often, with `δ ∈ (0, 1)` giving Gamma-weighted divergence).

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Lemma 19 (`lem:upper bound 2`, Case 3, lines 1211–1286): `lemma_upper_bound_2_case3`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set

/-! ### Elementary analytic helpers -/

lemma mono_from_step_s {a : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : a m ≤ a n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

lemma thm2Z_eq_zero_of_norm_one_eq_zero_s {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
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

private lemma prod_Icc_ge_one_s {D_seq : ℕ → ℕ} (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) (k : ℕ) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 k, (D_seq i : ℝ) :=
  Finset.one_le_prod₀ fun i hi ↦ by exact_mod_cast hD_seq i (Finset.mem_Icc.mp hi).1

lemma half_le_log_two_s : (1 / 2 : ℝ) ≤ log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
    have hinv := inv_anti₀ (by norm_num) h1
    rw [exp_neg, inv_inv] at hinv
    linarith
  have hlog := log_le_log (exp_pos _) h2
  rwa [log_exp] at hlog

private lemma exp_one_lt_four_s : exp 1 < 4 := by
  have h1 : (2 / 3 : ℝ) ≤ exp (-(1 / 3 : ℝ)) := by linarith [add_one_le_exp (-(1 / 3 : ℝ))]
  have hpow : (2 / 3 : ℝ) ^ 3 ≤ (exp 1)⁻¹ := by
    calc (2 / 3 : ℝ) ^ 3 ≤ (exp (-(1 / 3 : ℝ))) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = exp (-1) := by rw [← exp_nat_mul]; norm_num
      _ = (exp 1)⁻¹ := exp_neg 1
  have hinv := inv_anti₀ (by norm_num) hpow
  rw [inv_inv] at hinv
  linarith [show ((2 / 3 : ℝ) ^ 3)⁻¹ < 4 by norm_num]

lemma half_mul_le_log_one_add_s {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [log_inv] at hlog
  have hfrac : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hx0 hpos (by linarith)
  linarith

lemma exists_gt_of_limsup_eq_top_s {a : ℕ → ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (a n : EReal)) Filter.atTop = ⊤) (B : ℝ) (m₀ : ℕ) :
    ∃ n ≥ m₀, B < a n := by
  by_contra! hle
  have hev : ∀ᶠ n in atTop, (a n : EReal) ≤ (B : EReal) :=
    eventually_atTop.mpr ⟨m₀, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hle n hn)⟩
  have htop := Filter.limsup_le_of_le (h := hev)
  rw [hlim, top_le_iff] at htop
  exact EReal.coe_ne_top B htop

/-- For `p > 0`, `u ↦ u / (log u) ^ p` is nondecreasing on `[exp p, ∞)`. -/
lemma div_log_rpow_le_of_exp_le {p u v : ℝ} (hp : 0 < p) (hu : exp p ≤ u) (huv : u ≤ v) :
    u / (log u) ^ p ≤ v / (log v) ^ p := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x / (log x) ^ p) (Ici (exp p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · refine continuousOn_id.div ?_ fun x hx ↦ ?_
      · refine ContinuousOn.rpow_const (continuousOn_log.mono fun x hx ↦ ?_) fun x hx ↦ Or.inl ?_
        · exact (lt_of_lt_of_le (exp_pos p) hx).ne'
        · have h1 : p ≤ log x := by rw [← log_exp p]; exact log_le_log (exp_pos p) hx
          exact (lt_of_lt_of_le hp h1).ne'
      · have h1 : p ≤ log x := by rw [← log_exp p]; exact log_le_log (exp_pos p) hx
        exact (rpow_pos_of_pos (lt_of_lt_of_le hp h1) p).ne'
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (exp_pos p) hx
      have hlog_gt : p < log x := by rw [← log_exp p]; exact log_lt_log (exp_pos p) hx
      have hlog_pos : 0 < log x := hp.trans hlog_gt
      have hd1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun y : ℝ ↦ (log y) ^ p) (x⁻¹ * p * (log x) ^ (p - 1)) x :=
        (hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
      exact (hd1.div hd2 (rpow_pos_of_pos hlog_pos p).ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (exp_pos p) hx
      have hlog_gt : p < log x := by rw [← log_exp p]; exact log_lt_log (exp_pos p) hx
      have hlog_pos : 0 < log x := hp.trans hlog_gt
      have hd1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun y : ℝ ↦ (log y) ^ p) (x⁻¹ * p * (log x) ^ (p - 1)) x :=
        (hasDerivAt_log hx_pos.ne').rpow_const (Or.inl hlog_pos.ne')
      have hderiv_eq : deriv (fun y : ℝ ↦ y / (log y) ^ p) x =
          (1 * (log x) ^ p - x * (x⁻¹ * p * (log x) ^ (p - 1))) / ((log x) ^ p) ^ 2 :=
        (hd1.div hd2 (rpow_pos_of_pos hlog_pos p).ne').deriv
      rw [hderiv_eq]
      refine div_nonneg ?_ (sq_nonneg _)
      have hcancel : x * (x⁻¹ * p * (log x) ^ (p - 1)) = p * (log x) ^ (p - 1) := by
        field_simp [hx_pos.ne']
      have hpow_eq : (log x) ^ p = log x * (log x) ^ (p - 1) := by
        nth_rw 2 [← rpow_one (log x)]
        rw [← rpow_add hlog_pos]
        congr 1; ring
      rw [one_mul, hcancel, hpow_eq]
      have : (log x - p) * (log x) ^ (p - 1) ≥ 0 :=
        mul_nonneg (by linarith) (rpow_nonneg hlog_pos.le _)
      linarith
  exact hmono hu (hu.trans huv) huv

lemma antitoneOn_rpow_log_log_s {p : ℝ} (hp : 0 < p) {y x : ℝ}
    (hy : exp (exp 1) ≤ y) (hyx : y ≤ x) :
    x ^ (-1 + 1 / (log (log x)) ^ p) ≤ y ^ (-1 + 1 / (log (log y)) ^ p) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (exp_pos _) hy
  have hx_ge_one : 1 ≤ x := (one_le_exp (exp_pos _).le).trans (hy.trans hyx)
  have hlogy_ge : exp 1 ≤ log y := by
    rw [← log_exp (exp 1)]; exact log_le_log (exp_pos _) hy
  have hlogy_pos : 0 < log y := lt_of_lt_of_le (exp_pos _) hlogy_ge
  have hllogy_ge_one : 1 ≤ log (log y) := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) hlogy_ge
  have hllog_le : log (log y) ≤ log (log x) :=
    log_le_log hlogy_pos (log_le_log hy_pos hyx)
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

private lemma half_rpow_half_le_factorial_s {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / 2) ^ ((n : ℝ) / 2) ≤ (n.factorial : ℝ) := by
  let m : ℕ := n / 2
  have hsub : Finset.Icc (m + 1) n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by omega)
  have hprod_fac : (∏ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n.factorial : ℝ) := by
    clear hsub m hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih, Nat.factorial_succ]
      push_cast; ring
  have hfac_ge : (∏ k ∈ Finset.Icc (m + 1) n, (k : ℝ)) ≤ (n.factorial : ℝ) := by
    rw [← hprod_fac, ← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun k _ ↦ Nat.cast_nonneg k)
      (Finset.one_le_prod₀ fun k hk ↦ ?_)
    exact_mod_cast (Finset.mem_Icc.mp (Finset.sdiff_subset hk)).1
  have hbase_ge_one : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard_eq : (Finset.Icc (m + 1) n).card = n - m := by rw [Nat.card_Icc]; omega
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

lemma log_factorial_ge_n {n : ℕ} (hn : 32 ≤ n) :
    (n : ℝ) ≤ log (n.factorial : ℝ) := by
  have h1 := log_le_log (rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2) _)
    (half_rpow_half_le_factorial_s (by omega))
  rw [log_rpow (by positivity)] at h1
  have hlog : (2 : ℝ) ≤ log ((n : ℝ) / 2) := by
    nth_rw 1 [← log_exp 2]
    refine log_le_log (exp_pos 2) ?_
    have he2 : exp 2 < 16 := by
      calc exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        _ < 4 * 4 := mul_lt_mul'' exp_one_lt_four_s exp_one_lt_four_s (exp_pos 1).le (exp_pos 1).le
        _ = 16 := by norm_num
    have : (32 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  calc (n : ℝ) = (n : ℝ) / 2 * 2 := by ring
    _ ≤ (n : ℝ) / 2 * log ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left hlog hn0
    _ ≤ log (n.factorial : ℝ) := h1

/-! ### Weight function `W_δ(n)` and telescoping sums -/

/-- Gamma/factorial weight `W_δ(n) = D ^ n * Γ(n + δ + 1) * ∏_{i = 1}^{n - 1} D_i` appearing in the
root-limsup thresholds of Section 4. -/
noncomputable def weightW (D : ℕ) (D_seq : ℕ → ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  (D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)

@[simp]
lemma weightW_zero (D : ℕ) (D_seq : ℕ → ℕ) (n : ℕ) :
    weightW D D_seq 0 n =
      (D : ℝ) ^ n * (n.factorial : ℝ) * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) := by
  simp only [weightW, add_zero, Gamma_nat_eq_factorial]

lemma weightW_pos {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    0 < weightW D D_seq δ n := by
  dsimp [weightW]
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hG_pos : 0 < Gamma ((n : ℝ) + δ + 1) := Gamma_pos_of_pos (by positivity)
  have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) :=
    Finset.prod_pos fun i hi ↦ by exact_mod_cast hD_seq i (Finset.mem_Icc.mp hi).1
  positivity

lemma weightW_succ {D : ℕ} {D_seq : ℕ → ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    weightW D D_seq δ (n + 1) =
      ((D * D_seq n : ℕ) : ℝ) * ((n : ℝ) + δ + 1) * weightW D D_seq δ n := by
  dsimp [weightW]
  have hcast : ((n + 1 : ℕ) : ℝ) + δ + 1 = ((n : ℝ) + δ + 1) + 1 := by push_cast; ring
  rw [hcast, Gamma_add_one (by positivity), pow_succ]
  have hIcc : ∏ i ∈ Finset.Icc 1 n, (D_seq i : ℝ) =
      (∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) * (D_seq n : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.prod_Icc_succ_top (by omega), show (n - 1) + 1 = n by omega]
  rw [hIcc]
  push_cast
  ring

private lemma weightW_le_succ {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    weightW D D_seq δ n ≤ weightW D D_seq δ (n + 1) := by
  rw [weightW_succ hδ hn]
  have hDD : (1 : ℝ) ≤ ((D * D_seq n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by have := hD_seq n hn; omega)
  have hfac : (1 : ℝ) ≤ (n : ℝ) + δ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_mul_of_one_le_left (weightW_pos hD hD_seq hδ n).le
    (one_le_mul_of_one_le_of_one_le hDD hfac)

lemma weightW_mono {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ : 0 ≤ δ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    weightW D D_seq δ m ≤ weightW D D_seq δ n :=
  mono_from_step_s (a := weightW D D_seq δ)
    (fun _ hk ↦ weightW_le_succ hD hD_seq hδ hk) hm hmn

private lemma half_factorial_le_weightW {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ0 : 0 ≤ δ) (n : ℕ) :
    Gamma (δ + 1) * (n.factorial : ℝ) ≤ weightW D D_seq δ n := by
  dsimp [weightW]
  have hDn : (1 : ℝ) ≤ (D : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hD)
  have hPn : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) := prod_Icc_ge_one_s hD_seq _
  have hG : Gamma (δ + 1) * (n.factorial : ℝ) ≤ Gamma ((n : ℝ) + δ + 1) :=
    mul_factorial_le_gamma_add_one hδ0 n
  have hG_nn : 0 ≤ Gamma ((n : ℝ) + δ + 1) := (Gamma_pos_of_pos (by positivity)).le
  calc Gamma (δ + 1) * (n.factorial : ℝ)
      ≤ Gamma ((n : ℝ) + δ + 1) := hG
    _ ≤ (D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) := le_mul_of_one_le_left hG_nn hDn
    _ ≤ (D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ) :=
        le_mul_of_one_le_right (by positivity) hPn

lemma factorial_le_weightW_zero {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) (n : ℕ) :
    (n.factorial : ℝ) ≤ weightW D D_seq 0 n := by
  have h := half_factorial_le_weightW hD hD_seq le_rfl n
  rwa [zero_add, Gamma_one, one_mul] at h

private lemma weightW_step_div {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    weightW D D_seq δ n ≤ weightW D D_seq δ (n + 1) / ((n : ℝ) + δ + 1) := by
  rw [weightW_succ hδ hn]
  have hDD : (1 : ℝ) ≤ ((D * D_seq n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by have := hD_seq n hn; omega)
  have hden : 0 < (n : ℝ) + δ + 1 := by positivity
  rw [le_div_iff₀ hden]
  have hW_pos := (weightW_pos hD hD_seq hδ n).le
  calc weightW D D_seq δ n * ((n : ℝ) + δ + 1)
      = 1 * ((n : ℝ) + δ + 1) * weightW D D_seq δ n := by ring
    _ ≤ ((D * D_seq n : ℕ) : ℝ) * ((n : ℝ) + δ + 1) * weightW D D_seq δ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD hden.le) hW_pos

lemma sum_Icc_mul_weightW_zero_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {N : ℕ} (hN : 1 ≤ N) :
    ((D * D_seq N : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * weightW D D_seq 0 n ≤
      weightW D D_seq 0 (N + 1) := by
  have hDP_mono : ∀ n ∈ Finset.Icc 1 N,
      (D : ℝ) ^ n * (∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) ≤
        (D : ℝ) ^ N * (∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)) := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hDn : (D : ℝ) ^ n ≤ (D : ℝ) ^ N := pow_le_pow_right₀ (by exact_mod_cast hD) hnN
    have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.Icc 1 (N - 1) :=
      Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right hnN 1)
    have hPn : (∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) ≤
        ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ) := by
      rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
      refine le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.one_le_prod₀ fun i hi ↦ ?_)
      exact_mod_cast hD_seq i (Finset.mem_Icc.mp (Finset.sdiff_subset hi)).1
    exact mul_le_mul hDn hPn (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
  have htel : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (n.factorial : ℝ)) =
      (((N + 1).factorial : ℕ) : ℝ) - 1 := by
    clear hDP_mono
    induction N, hN using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (m + 1)]
      push_cast; ring
  set P_N : ℝ := (D : ℝ) ^ N * ∏ i ∈ Finset.Icc 1 (N - 1), (D_seq i : ℝ)
  have hP_N_nn : 0 ≤ P_N :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hsum_le : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * weightW D D_seq 0 n) ≤
      P_N * (((N + 1).factorial : ℕ) : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * weightW D D_seq 0 n)
        ≤ ∑ n ∈ Finset.Icc 1 N, P_N * ((n : ℝ) * (n.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [weightW_zero]
          have h1 := hDP_mono n hn
          have hnn : 0 ≤ (n : ℝ) * (n.factorial : ℝ) := by positivity
          calc (n : ℝ) * ((D : ℝ) ^ n * (n.factorial : ℝ) *
                  ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))
              = ((D : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ)) *
                  ((n : ℝ) * (n.factorial : ℝ)) := by ring
            _ ≤ P_N * ((n : ℝ) * (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right h1 hnn
      _ = P_N * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (n.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = P_N * ((((N + 1).factorial : ℕ) : ℝ) - 1) := by rw [htel]
      _ ≤ P_N * (((N + 1).factorial : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hP_N_nn
  have hW_eq : weightW D D_seq 0 (N + 1) =
      ((D * D_seq N : ℕ) : ℝ) * (P_N * (((N + 1).factorial : ℕ) : ℝ)) := by
    rw [weightW_succ le_rfl hN, weightW_zero, Nat.factorial_succ N]
    dsimp [P_N]; push_cast; ring
  rw [hW_eq]
  exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)

/-- For `δ ∈ (0, 1)` and `N ≥ 4`, the weighted sum `∑_{n=1}^N (n + 1/n^2) W_δ(n)` leaves a
negative margin of at least `(δ - 4/N) W_δ(N)` below `W_δ(N + 1) / (D * D_seq N)`. -/
private lemma sum_Icc_add_inv_sq_mul_weightW_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {N : ℕ}
    (hN : 4 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) ≤
      weightW D D_seq δ (N + 1) / ((D * D_seq N : ℕ) : ℝ) -
        (δ - 4 / (N : ℝ)) * weightW D D_seq δ N := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hW_pos (k : ℕ) : 0 < weightW D D_seq δ k := weightW_pos hD hD_seq hδ0 k
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hDD_pos : (0 : ℝ) < ((D * D_seq N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by have := hD_seq N (by omega); omega)
  -- Split `Icc 1 N` into `Icc 1 (N - 3)`, `N - 2`, `N - 1`, `N`.
  have hsplit : (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) =
      (∑ n ∈ Finset.Icc 1 (N - 3), ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) +
        ((((N - 2 : ℕ) : ℝ) + 1 / ((N - 2 : ℕ) : ℝ) ^ 2) * weightW D D_seq δ (N - 2)) +
        ((((N - 1 : ℕ) : ℝ) + 1 / ((N - 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq δ (N - 1)) +
        (((N : ℝ) + 1 / (N : ℝ) ^ 2) * weightW D D_seq δ N) := by
    have h1 : N = (N - 1) + 1 := by omega
    have h2 : N - 1 = (N - 2) + 1 := by omega
    have h3 : N - 2 = (N - 3) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_Icc_succ_top (by omega), ← h1]
    conv_lhs => rw [h2, Finset.sum_Icc_succ_top (by omega), ← h2]
    conv_lhs => rw [h3, Finset.sum_Icc_succ_top (by omega), ← h3]
  -- Term `n = N`
  have htN : ((N : ℝ) + 1 / (N : ℝ) ^ 2) * weightW D D_seq δ N =
      weightW D D_seq δ (N + 1) / ((D * D_seq N : ℕ) : ℝ) -
        (1 + δ - 1 / (N : ℝ) ^ 2) * weightW D D_seq δ N := by
    rw [weightW_succ hδ0 (by omega)]
    field_simp [hDD_pos.ne']
    ring
  -- Weight ratios for `N - 1`, `N - 2`, and `N - 3` in terms of `W(N)`.
  have hW1 : weightW D D_seq δ (N - 1) ≤ weightW D D_seq δ N / (N : ℝ) := by
    have h := weightW_step_div hD hD_seq hδ0 (n := N - 1) (by omega)
    rw [show (N - 1) + 1 = N by omega] at h
    have hcast : ((N - 1 : ℕ) : ℝ) + δ + 1 = (N : ℝ) + δ := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast] at h
    exact h.trans (div_le_div_of_nonneg_left (hW_pos N).le hN_pos (by linarith))
  have hW2 : weightW D D_seq δ (N - 2) ≤ weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h := weightW_step_div hD hD_seq hδ0 (n := N - 2) (by omega)
    rw [show (N - 2) + 1 = N - 1 by omega] at h
    have hcast : ((N - 2 : ℕ) : ℝ) + δ + 1 = (N : ℝ) - 1 + δ := by
      rw [Nat.cast_sub (by omega)]; norm_num; ring
    rw [hcast] at h
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    calc weightW D D_seq δ (N - 2)
        ≤ weightW D D_seq δ (N - 1) / ((N : ℝ) - 1 + δ) := h
      _ ≤ weightW D D_seq δ (N - 1) / ((N : ℝ) - 1) :=
          div_le_div_of_nonneg_left (hW_pos _).le hNm1 (by linarith)
      _ ≤ (weightW D D_seq δ N / (N : ℝ)) / ((N : ℝ) - 1) :=
          div_le_div_of_nonneg_right hW1 hNm1.le
      _ = weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1)) := div_div _ _ _
  have hW3 : weightW D D_seq δ (N - 3) ≤
      weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
    have h := weightW_step_div hD hD_seq hδ0 (n := N - 3) (by omega)
    rw [show (N - 3) + 1 = N - 2 by omega] at h
    have hcast : ((N - 3 : ℕ) : ℝ) + δ + 1 = (N : ℝ) - 2 + δ := by
      rw [Nat.cast_sub (by omega)]; norm_num; ring
    rw [hcast] at h
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    calc weightW D D_seq δ (N - 3)
        ≤ weightW D D_seq δ (N - 2) / ((N : ℝ) - 2 + δ) := h
      _ ≤ weightW D D_seq δ (N - 2) / ((N : ℝ) - 2) :=
          div_le_div_of_nonneg_left (hW_pos _).le hNm2 (by linarith)
      _ ≤ (weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1))) / ((N : ℝ) - 2) :=
          div_le_div_of_nonneg_right hW2 hNm2.le
      _ = weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := div_div _ _ _
  -- Term `n = N - 1`: `≤ W(N)`
  have htNm1 : (((N - 1 : ℕ) : ℝ) + 1 / ((N - 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq δ (N - 1) ≤
      weightW D D_seq δ N := by
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hinv : 1 / ((N : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc ((N : ℝ) - 1 + 1 / ((N : ℝ) - 1) ^ 2) * weightW D D_seq δ (N - 1)
        ≤ (N : ℝ) * (weightW D D_seq δ N / (N : ℝ)) :=
          mul_le_mul (by linarith) hW1 (hW_pos _).le hN_pos.le
      _ = weightW D D_seq δ N := mul_div_cancel₀ _ hN_pos.ne'
  -- Term `n = N - 2`: `≤ (1 / N) * W(N)`
  have htNm2 : (((N - 2 : ℕ) : ℝ) + 1 / ((N - 2 : ℕ) : ℝ) ^ 2) * weightW D D_seq δ (N - 2) ≤
      (1 / (N : ℝ)) * weightW D D_seq δ N := by
    have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub]
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    have hinv : 1 / ((N : ℝ) - 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    calc ((N : ℝ) - 2 + 1 / ((N : ℝ) - 2) ^ 2) * weightW D D_seq δ (N - 2)
        ≤ ((N : ℝ) - 1) * (weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1))) :=
          mul_le_mul (by linarith) hW2 (hW_pos _).le hNm1.le
      _ = (1 / (N : ℝ)) * weightW D D_seq δ N := by field_simp [hN_pos.ne', hNm1.ne']
  -- Sum over `1 ≤ n ≤ N - 3`: `≤ (2 / N) * W(N)`
  have htRest : (∑ n ∈ Finset.Icc 1 (N - 3),
      ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) ≤
      (2 / (N : ℝ)) * weightW D D_seq δ N := by
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 3),
        ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n ≤
          ((N : ℝ) - 2) * weightW D D_seq δ (N - 3) := by
      intro n hn
      have hn_mem := Finset.mem_Icc.mp hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_mem.1
      have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have hle : (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ (N : ℝ) - 2 := by
        have h1 : (n : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast hn_mem.2
        have h2 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      exact mul_le_mul hle (weightW_mono hD hD_seq hδ0 hn_mem.1 hn_mem.2)
        (hW_pos n).le (by linarith)
    have hcard : ((Finset.Icc 1 (N - 3)).card : ℝ) ≤ (N : ℝ) - 1 := by
      have hc : (Finset.Icc 1 (N - 3)).card ≤ N - 1 := by rw [Nat.card_Icc]; omega
      have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← h1]; exact_mod_cast hc
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    have hNm3_pos : 0 < weightW D D_seq δ (N - 3) := hW_pos (N - 3)
    calc (∑ n ∈ Finset.Icc 1 (N - 3), ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n)
        ≤ ∑ _n ∈ Finset.Icc 1 (N - 3), ((N : ℝ) - 2) * weightW D D_seq δ (N - 3) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (N - 3)).card : ℝ) * (((N : ℝ) - 2) * weightW D D_seq δ (N - 3)) := by
          simp
      _ ≤ ((N : ℝ) - 1) * (((N : ℝ) - 2) *
            (weightW D D_seq δ N / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)))) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hW3 hNm2.le) (by positivity) hNm1.le
      _ = (1 / (N : ℝ)) * weightW D D_seq δ N := by
          field_simp [hN_pos.ne', hNm1.ne', hNm2.ne']
      _ ≤ (2 / (N : ℝ)) * weightW D D_seq δ N := by
          have : 1 / (N : ℝ) ≤ 2 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hN_pos.le
          exact mul_le_mul_of_nonneg_right this (hW_pos N).le
  have hinv_sq : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
  have hinv_mul : (1 / (N : ℝ) ^ 2) * weightW D D_seq δ N ≤ (1 / (N : ℝ)) * weightW D D_seq δ N :=
    mul_le_mul_of_nonneg_right hinv_sq (hW_pos N).le
  have hcomb : (2 / (N : ℝ)) * weightW D D_seq δ N + (1 / (N : ℝ)) * weightW D D_seq δ N +
        weightW D D_seq δ N +
        (weightW D D_seq δ (N + 1) / ((D * D_seq N : ℕ) : ℝ) -
          (1 + δ - 1 / (N : ℝ) ^ 2) * weightW D D_seq δ N) =
      weightW D D_seq δ (N + 1) / ((D * D_seq N : ℕ) : ℝ) -
        (δ - 4 / (N : ℝ)) * weightW D D_seq δ N -
        ((1 / (N : ℝ)) * weightW D D_seq δ N - (1 / (N : ℝ) ^ 2) * weightW D D_seq δ N) := by
    ring
  rw [hsplit, htN]
  linarith

lemma sum_Icc_inv_sq_mul_weightW_zero_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ i : ℕ, 1 ≤ i → 1 ≤ D_seq i) {N : ℕ} (hN : 4 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n) ≤
      (6 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
  have hW_pos (k : ℕ) : 0 < weightW D D_seq 0 k := weightW_pos hD hD_seq le_rfl k
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n) =
      (∑ n ∈ Finset.Icc 1 (N - 3), (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n) +
        (1 / ((N - 2 : ℕ) : ℝ) ^ 2) * weightW D D_seq 0 (N - 2) +
        (1 / ((N - 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq 0 (N - 1) +
        (1 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    have h1 : N = (N - 1) + 1 := by omega
    have h2 : N - 1 = (N - 2) + 1 := by omega
    have h3 : N - 2 = (N - 3) + 1 := by omega
    conv_lhs => rw [h1, Finset.sum_Icc_succ_top (by omega), ← h1]
    conv_lhs => rw [h2, Finset.sum_Icc_succ_top (by omega), ← h2]
    conv_lhs => rw [h3, Finset.sum_Icc_succ_top (by omega), ← h3]
  have hW1 : weightW D D_seq 0 (N - 1) ≤ weightW D D_seq 0 N / (N : ℝ) := by
    have h := weightW_step_div hD hD_seq le_rfl (n := N - 1) (by omega)
    rw [show (N - 1) + 1 = N by omega, Nat.cast_sub (by omega), Nat.cast_one] at h
    have hcast : (N : ℝ) - 1 + 0 + 1 = (N : ℝ) := by ring
    rwa [hcast] at h
  have hW2 : weightW D D_seq 0 (N - 2) ≤ weightW D D_seq 0 N / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h := weightW_step_div hD hD_seq le_rfl (n := N - 2) (by omega)
    rw [show (N - 2) + 1 = N - 1 by omega, Nat.cast_sub (by omega)] at h
    have hcast : (N : ℝ) - (2 : ℕ) + 0 + 1 = (N : ℝ) - 1 := by norm_num; ring
    rw [hcast] at h
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    exact h.trans ((div_le_div_of_nonneg_right hW1 hNm1.le).trans_eq (div_div _ _ _))
  have hW3 : weightW D D_seq 0 (N - 3) ≤
      weightW D D_seq 0 N / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
    have h := weightW_step_div hD hD_seq le_rfl (n := N - 3) (by omega)
    rw [show (N - 3) + 1 = N - 2 by omega, Nat.cast_sub (by omega)] at h
    have hcast : (N : ℝ) - (3 : ℕ) + 0 + 1 = (N : ℝ) - 2 := by norm_num; ring
    rw [hcast] at h
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    exact h.trans ((div_le_div_of_nonneg_right hW2 hNm2.le).trans_eq (div_div _ _ _))
  have htNm1 : (1 / ((N - 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq 0 (N - 1) ≤
      (1 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hsq : (N : ℝ) ^ 2 ≤ ((N : ℝ) - 1) ^ 2 * (N : ℝ) := by nlinarith
    have hdiv : 1 / ((N : ℝ) - 1) ^ 2 ≤ (N : ℝ) / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (1 / ((N : ℝ) - 1) ^ 2) * weightW D D_seq 0 (N - 1)
        ≤ ((N : ℝ) / (N : ℝ) ^ 2) * (weightW D D_seq 0 N / (N : ℝ)) :=
          mul_le_mul hdiv hW1 (hW_pos _).le (by positivity)
      _ = (1 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by field_simp [hN_pos.ne']
  have htNm2 : (1 / ((N - 2 : ℕ) : ℝ) ^ 2) * weightW D D_seq 0 (N - 2) ≤
      (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    rw [Nat.cast_sub (by omega)]
    have hNm2 : 1 ≤ (N : ℝ) - (2 : ℕ) := by norm_num; linarith
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hinv1 : 1 / ((N : ℝ) - (2 : ℕ)) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hdiv2 : 1 / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 2 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (1 / ((N : ℝ) - (2 : ℕ)) ^ 2) * weightW D D_seq 0 (N - 2)
        ≤ 1 * (weightW D D_seq 0 N / ((N : ℝ) * ((N : ℝ) - 1))) :=
          mul_le_mul hinv1 hW2 (hW_pos _).le zero_le_one
      _ = (1 / ((N : ℝ) * ((N : ℝ) - 1))) * weightW D D_seq 0 N := by ring
      _ ≤ (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N :=
          mul_le_mul_of_nonneg_right hdiv2 (hW_pos N).le
  have htRest : (∑ n ∈ Finset.Icc 1 (N - 3), (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n) ≤
      (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by
    have hterm : ∀ n ∈ Finset.Icc 1 (N - 3),
        (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n ≤ weightW D D_seq 0 (N - 3) := by
      intro n hn
      obtain ⟨hn1, hnN3⟩ := Finset.mem_Icc.mp hn
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hinv : 1 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      calc (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n
          ≤ 1 * weightW D D_seq 0 (N - 3) :=
            mul_le_mul hinv (weightW_mono hD hD_seq le_rfl hn1 hnN3) (hW_pos n).le zero_le_one
        _ = weightW D D_seq 0 (N - 3) := one_mul _
    have hcard : ((Finset.Icc 1 (N - 3)).card : ℝ) ≤ (N : ℝ) - 2 := by
      have hc : (Finset.Icc 1 (N - 3)).card ≤ N - 2 := by rw [Nat.card_Icc]; omega
      have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hsub]; exact_mod_cast hc
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hNm2 : 0 < (N : ℝ) - 2 := by linarith
    have hNm3_pos : 0 < weightW D D_seq 0 (N - 3) := hW_pos (N - 3)
    have hdiv2 : 1 / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 2 / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (∑ n ∈ Finset.Icc 1 (N - 3), (1 / (n : ℝ) ^ 2) * weightW D D_seq 0 n)
        ≤ ∑ _n ∈ Finset.Icc 1 (N - 3), weightW D D_seq 0 (N - 3) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (N - 3)).card : ℝ) * weightW D D_seq 0 (N - 3) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) - 2) *
            (weightW D D_seq 0 N / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))) :=
          mul_le_mul hcard hW3 hNm3_pos.le hNm2.le
      _ = (1 / ((N : ℝ) * ((N : ℝ) - 1))) * weightW D D_seq 0 N := by
          field_simp [hN_pos.ne', hNm1.ne', hNm2.ne']
      _ ≤ (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N :=
          mul_le_mul_of_nonneg_right hdiv2 (hW_pos N).le
  have hcomb : (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N +
      (2 / (N : ℝ) ^ 2) * weightW D D_seq 0 N +
      (1 / (N : ℝ) ^ 2) * weightW D D_seq 0 N +
      (1 / (N : ℝ) ^ 2) * weightW D D_seq 0 N =
      (6 / (N : ℝ) ^ 2) * weightW D D_seq 0 N := by ring
  rw [hsplit]
  linarith

/-! ### Shared helpers for the subexponential regime (Cases 3 and 4) -/

lemma nat_pow_four_div_sixteen_le_factorial {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ 4 / 16 ≤ (N.factorial : ℝ) := by
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ((N : ℝ) / 2) ^ (4 : ℕ) ≤ ((N : ℝ) / 2) ^ ((N : ℝ) / 2) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  calc (N : ℝ) ^ 4 / 16 = ((N : ℝ) / 2) ^ (4 : ℕ) := by ring
    _ ≤ ((N : ℝ) / 2) ^ ((N : ℝ) / 2) := h1
    _ ≤ (N.factorial : ℝ) := half_rpow_half_le_factorial_s (by omega)

lemma add_two_div_quarter_rpow_le_inv_sq {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn4 : 4 ≤ n)
    (hn_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (n : ℝ)) :
    ((n : ℝ) + 2) / ((n : ℝ) / 4) ^ (3 + ε) ≤ 1 / (n : ℝ) ^ 2 := by
  have hnR4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_pos : 0 < (n : ℝ) / 4 := by positivity
  have h128 : (128 : ℝ) ≤ ((n : ℝ) / 4) ^ ε := by
    have hdiv : (128 : ℝ) ^ (1 / ε) ≤ (n : ℝ) / 4 := by linarith
    calc (128 : ℝ) = ((128 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← rpow_mul (by norm_num), one_div_mul_cancel hε.ne', rpow_one]
      _ ≤ ((n : ℝ) / 4) ^ ε := rpow_le_rpow (by positivity) hdiv hε.le
  have hpow : ((n : ℝ) + 2) * (n : ℝ) ^ 2 ≤ ((n : ℝ) / 4) ^ (3 + ε) := by
    calc ((n : ℝ) + 2) * (n : ℝ) ^ 2
        ≤ (2 * (n : ℝ)) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = ((n : ℝ) / 4) ^ (3 : ℕ) * 128 := by ring
      _ ≤ ((n : ℝ) / 4) ^ (3 : ℕ) * ((n : ℝ) / 4) ^ ε :=
          mul_le_mul_of_nonneg_left h128 (by positivity)
      _ = ((n : ℝ) / 4) ^ (3 + ε) := by rw [← rpow_natCast, ← rpow_add hq_pos]; norm_num
  rw [div_le_div_iff₀ (rpow_pos_of_pos hq_pos _) (by positivity)]
  linarith

lemma subexp_tail_split_lt {ε : ℝ} (_hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    {T₀ N_tail : ℕ}
    (hT₀ : ∀ t : ℕ, T₀ ≤ t → ∀ k : ℕ, t ≤ k →
      (∀ n ∈ Finset.Icc t k, (2 : ℝ) ^ n < ‖α n 1‖) →
      (∑ n ∈ Finset.Icc t k, ‖α n 1‖ ^ (-1 + 1 / (log (log ‖α n 1‖)) ^ (3 + ε))) <
        ‖α t 1‖ ^ (-1 + 1 / (log (log ‖α t 1‖)) ^ (3 + ε / 2)))
    (hN_tail : ∀ K : ℕ, N_tail ≤ K →
      Summable (fun j : ℕ ↦
        ‖α (K + j) 1‖ ^ (-1 + 1 / (log (log ‖α (K + j) 1‖)) ^ (3 + ε))) ∧
      (∑' j : ℕ,
        ‖α (K + j) 1‖ ^ (-1 + 1 / (log (log ‖α (K + j) 1‖)) ^ (3 + ε))) <
        ‖α K 1‖ ^ (-ε / (2 * (1 + ε))))
    {N k₁ : ℕ} (hNT₀ : T₀ ≤ N + 1) (hk₁_tail : N_tail ≤ k₁) (hNk₁ : N + 1 ≤ k₁)
    (hpos_N1 : 0 < ‖α (N + 1) 1‖)
    (h2_mid : ∀ n ∈ Finset.Icc (N + 1) (k₁ - 1), (2 : ℝ) ^ n < ‖α n 1‖) :
    (∑' k : ℕ,
      ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) <
      ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) +
        ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) := by
  let f : ℕ → ℝ := fun m ↦ ‖α m 1‖ ^ (-1 + 1 / (log (log ‖α m 1‖)) ^ (3 + ε))
  obtain ⟨hsum_k₁, hlt_S₂⟩ := hN_tail k₁ hk₁_tail
  have hsum_N1 : Summable (fun k : ℕ ↦ f (N + k + 1)) := by
    rw [← summable_nat_add_iff (k₁ - (N + 1))]
    exact hsum_k₁.congr fun j ↦ by
      dsimp only [f]
      rw [show k₁ + j = N + (j + (k₁ - (N + 1))) + 1 by omega]
  change (∑' k : ℕ, f (N + k + 1)) < _
  rw [← hsum_N1.sum_add_tsum_nat_add (k₁ - (N + 1))]
  have hS₂_eq : (∑' j : ℕ, f (N + (j + (k₁ - (N + 1))) + 1)) = ∑' j : ℕ, f (k₁ + j) :=
    tsum_congr fun j ↦ by dsimp only [f]; rw [show N + (j + (k₁ - (N + 1))) + 1 = k₁ + j by omega]
  rw [hS₂_eq]
  have hS₁_le : (∑ j ∈ Finset.range (k₁ - (N + 1)), f (N + j + 1)) ≤
      ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) := by
    rcases eq_or_lt_of_le hNk₁ with heq | hlt
    · rw [← heq, Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact rpow_nonneg hpos_N1.le _
    · have hbij : (∑ j ∈ Finset.range (k₁ - (N + 1)), f (N + j + 1)) =
          ∑ n ∈ Finset.Icc (N + 1) (k₁ - 1), f n := by
        refine Finset.sum_nbij' (N + · + 1) (· - (N + 1)) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc]
          omega
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · intro j _; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; omega
        · intro _ _; rfl
      rw [hbij]
      exact (hT₀ (N + 1) hNT₀ (k₁ - 1) (by omega) h2_mid).le
  exact add_lt_add_of_le_of_lt hS₁_le hlt_S₂

lemma subexp_prefix_M1_le {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    {n₀ : ℕ} (_hn₀_1 : 1 ≤ n₀) (hgrow : ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖) :
    ∃ C_init : ℝ, 1 ≤ C_init ∧ ∀ k₂ : ℕ, max n₀ 256 ≤ k₂ → ‖α k₂ 1‖ ≤ (2 : ℝ) ^ k₂ →
      (∏ n ∈ Finset.Icc 1 k₂,
        ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ≤
        C_init * (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3) := by
  let n_init : ℕ := max n₀ 256
  let g : ℕ → ℝ := fun n ↦ ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))
  set C_init : ℝ := ∏ n ∈ Finset.Ico 1 n_init, max 1 (g n)
  have hC1 : 1 ≤ C_init := Finset.one_le_prod₀ fun _ _ ↦ le_max_left 1 _
  refine ⟨C_init, hC1, fun k₂ hk₂_ge hk₂_le ↦ ?_⟩
  have hsplit : Finset.Icc 1 k₂ = Finset.Ico 1 n_init ∪ Finset.Icc n_init k₂ := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 n_init) (Finset.Icc n_init k₂) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1; rw [Finset.mem_Icc] at hj2; omega
  change (∏ n ∈ Finset.Icc 1 k₂, g n) ≤ _
  rw [hsplit, Finset.prod_union hdisj]
  have hp1 : (∏ n ∈ Finset.Ico 1 n_init, g n) ≤ C_init :=
    Finset.prod_le_prod₀ (fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) fun _ _ ↦ le_max_right 1 _
  have hp2 : (∏ n ∈ Finset.Icc n_init k₂, g n) ≤ (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3) := by
    have hterm : ∀ n ∈ Finset.Icc n_init k₂, g n ≤ (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 2) := by
      intro n hn
      obtain ⟨hnn, hnk₂⟩ := Finset.mem_Icc.mp hn
      have hn256 : 256 ≤ n := (le_max_right n₀ 256).trans hnn
      have hn_n₀ : n₀ ≤ n := (le_max_left n₀ 256).trans hnn
      have hn1 : 1 ≤ n := by omega
      have hn256R : (256 : ℝ) ≤ n := by exact_mod_cast hn256
      have han_ge : (256 : ℝ) ≤ ‖α n 1‖ := by
        have hnpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
          simpa [rpow_one] using
            rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) (by linarith : 1 ≤ 1 + ε)
        exact hn256R.trans (hnpow.trans (hgrow n hn_n₀))
      have han_le : ‖α n 1‖ ≤ (2 : ℝ) ^ k₂ :=
        (mono_from_step_s hmono hn1 hnk₂).trans hk₂_le
      have hllog_gt1 : 1 < log (log ‖α n 1‖) := by
        have hexp4 : exp 4 < 256 := by
          calc exp 4 = (exp 1) ^ 4 := by rw [← exp_nat_mul]; norm_num
            _ < 4 ^ 4 := pow_lt_pow_left₀ exp_one_lt_four_s (exp_pos 1).le (by omega)
            _ = 256 := by norm_num
        have hlog_gt4 : 4 < log ‖α n 1‖ := by
          rw [← log_exp 4]
          exact log_lt_log (exp_pos 4) (hexp4.trans_le han_ge)
        rw [← log_exp 1]
        exact log_lt_log (exp_pos 1) (exp_one_lt_four_s.trans hlog_gt4)
      have hpow_ge1 : 1 ≤ (log (log ‖α n 1‖)) ^ (3 + ε) :=
        one_le_rpow hllog_gt1.le (by positivity)
      have hexp_le : (n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε) ≤ 3 * (k₂ : ℝ) := by
        have hdiv : ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε) ≤ (n : ℝ) + 2 :=
          div_le_self (by positivity) hpow_ge1
        have hnk₂R : (n : ℝ) ≤ k₂ := by exact_mod_cast hnk₂
        have hk₂2 : (2 : ℝ) ≤ k₂ := by exact_mod_cast (by omega : 2 ≤ k₂)
        linarith
      dsimp only [g]
      calc ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))
          ≤ ‖α n 1‖ ^ (3 * (k₂ : ℝ)) :=
            rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ ≤ ((2 : ℝ) ^ k₂) ^ (3 * (k₂ : ℝ)) :=
            rpow_le_rpow (by positivity) han_le (by positivity)
        _ = (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 2) := by
            rw [← rpow_natCast 2 k₂, ← rpow_mul zero_le_two]
            congr 1; ring
    calc (∏ n ∈ Finset.Icc n_init k₂, g n)
        ≤ ∏ _n ∈ Finset.Icc n_init k₂, (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) hterm
      _ = ((2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 2)) ^ (Finset.Icc n_init k₂).card := by simp
      _ ≤ ((2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 2)) ^ k₂ := by
          refine pow_le_pow_right₀ (one_le_rpow one_le_two (by positivity)) ?_
          rw [Nat.card_Icc]; omega
      _ = (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3) := by
          rw [← rpow_natCast _ k₂, ← rpow_mul zero_le_two]
          congr 1; ring
  exact mul_le_mul hp1 hp2
    (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _) (by linarith)

lemma exists_maximal_subexp_lt {α : ℕ → ℕ → ℂ} {m₀ k₁ : ℕ} (hmk : m₀ < k₁)
    (hm₀ : ‖α m₀ 1‖ ≤ (2 : ℝ) ^ m₀) :
    ∃ k₂ : ℕ, m₀ ≤ k₂ ∧ k₂ < k₁ ∧ ‖α k₂ 1‖ ≤ (2 : ℝ) ^ k₂ ∧
      ∀ n ∈ Finset.Icc (k₂ + 1) (k₁ - 1), (2 : ℝ) ^ n < ‖α n 1‖ := by
  classical
  let S : Finset ℕ := (Finset.Icc m₀ (k₁ - 1)).filter (fun j ↦ ‖α j 1‖ ≤ (2 : ℝ) ^ j)
  have hm₀_mem : m₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hm₀⟩
  let k₂ : ℕ := S.max' ⟨m₀, hm₀_mem⟩
  have hk₂_mem : k₂ ∈ S := Finset.max'_mem S ⟨m₀, hm₀_mem⟩
  obtain ⟨hk₂_Icc, hk₂_le⟩ := Finset.mem_filter.mp hk₂_mem
  obtain ⟨hm₀_k₂, hk₂_k₁⟩ := Finset.mem_Icc.mp hk₂_Icc
  refine ⟨k₂, hm₀_k₂, by omega, hk₂_le, fun n hn ↦ ?_⟩
  obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Icc.mp hn
  by_contra! hle
  have hn_mem : n ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn_le⟩, hle⟩
  have hn_le_k₂ : n ≤ k₂ := Finset.le_max' S n hn_mem
  omega

/-! ### Case 3 -/

private lemma case3_mid_prod_le {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {α : ℕ → ℕ → ℂ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖)
    {k₂ N : ℕ} (hk₂_32 : 32 ≤ k₂) (hk₂N : k₂ ≤ N)
    (hk₂_exp : 2 * exp (3 + ε) ≤ (k₂ : ℝ))
    (hk₂_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (k₂ : ℝ))
    (hk₂_cδ : 2 * |log (Gamma (δ + 1) * log 2)| ≤ (k₂ : ℝ))
    (h2_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, (2 : ℝ) ^ n < ‖α n 1‖)
    (hW_mid : ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ (2 : ℝ) ^ weightW D D_seq δ n) :
    (∏ n ∈ Finset.Icc (k₂ + 1) N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N) ≤
      (2 : ℝ) ^ (weightW D D_seq δ (N + 1) -
        ((D * D_seq N : ℕ) : ℝ) * (δ - 4 / (N : ℝ)) * weightW D D_seq δ N) := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hterm : ∀ n ∈ Finset.Icc (k₂ + 1) N,
      ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε)) ≤
        (2 : ℝ) ^ (((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) := by
    intro n hn
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Icc.mp hn
    have hn32 : 32 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have han_pos : 0 < ‖α n 1‖ := hpos n hn1
    set u : ℝ := log ‖α n 1‖
    set v : ℝ := weightW D D_seq δ n * log 2
    have hu_ge_exp : exp (3 + ε) ≤ u := by
      have h2n : (n : ℝ) * log 2 < u := by
        have h := log_lt_log (by positivity) (h2_mid n hn)
        simpa [u, log_pow] using h
      have hnR : (k₂ : ℝ) ≤ n := by exact_mod_cast (by omega : k₂ ≤ n)
      nlinarith [half_le_log_two_s]
    have huv : u ≤ v := by
      have h := log_le_log han_pos (hW_mid n hn)
      rwa [log_rpow zero_lt_two] at h
    have hlogv_ge : (n : ℝ) / 4 ≤ log v := by
      set c_δ : ℝ := Gamma (δ + 1) * log 2
      have hc_δ_pos : 0 < c_δ := mul_pos (Gamma_pos_of_pos (by linarith [hδ.1])) hlog2_pos
      have hv_ge : c_δ * (n.factorial : ℝ) ≤ v := by
        dsimp only [c_δ, v]
        have h1 := mul_le_mul_of_nonneg_right (half_factorial_le_weightW hD hD_seq hδ0 n)
          hlog2_pos.le
        linarith
      have hlog_ge : log c_δ + (n : ℝ) ≤ log v := by
        have h1 := log_le_log (by positivity) hv_ge
        rw [log_mul hc_δ_pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at h1
        linarith [log_factorial_ge_n hn32]
      have habs : -|log c_δ| ≤ log c_δ := neg_abs_le _
      have hn_cδ : 2 * |log c_δ| ≤ (n : ℝ) :=
        hk₂_cδ.trans (by exact_mod_cast (by omega : k₂ ≤ n))
      linarith
    have hdiv_le : ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε)) ≤ (1 / (n : ℝ) ^ 2) * v := by
      have hmono_u := div_log_rpow_le_of_exp_le (by linarith : 0 < 3 + ε) hu_ge_exp huv
      have hq_pos : 0 < (n : ℝ) / 4 := by positivity
      have hpow_v : ((n : ℝ) / 4) ^ (3 + ε) ≤ (log v) ^ (3 + ε) :=
        rpow_le_rpow hq_pos.le hlogv_ge (by positivity)
      have hv_nn : 0 ≤ v := mul_nonneg (weightW_pos hD hD_seq hδ0 n).le hlog2_pos.le
      have hv_div : v / (log v) ^ (3 + ε) ≤ v / ((n : ℝ) / 4) ^ (3 + ε) :=
        div_le_div_of_nonneg_left hv_nn (rpow_pos_of_pos hq_pos _) hpow_v
      have hn_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (n : ℝ) :=
        hk₂_eps.trans (by exact_mod_cast (by omega : k₂ ≤ n))
      have hinv := add_two_div_quarter_rpow_le_inv_sq hε (by omega) hn_eps
      calc ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε))
          ≤ ((n : ℝ) + 2) * (v / ((n : ℝ) / 4) ^ (3 + ε)) :=
            mul_le_mul_of_nonneg_left (hmono_u.trans hv_div) (by positivity)
        _ = (((n : ℝ) + 2) / ((n : ℝ) / 4) ^ (3 + ε)) * v := by ring
        _ ≤ (1 / (n : ℝ) ^ 2) * v := mul_le_mul_of_nonneg_right hinv hv_nn
    have hexp_le : u * ((n : ℝ) + ((n : ℝ) + 2) / (log u) ^ (3 + ε)) ≤
        (((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) * log 2 := by
      have h1 : (n : ℝ) * u ≤ (n : ℝ) * v := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg n)
      have h2 : u * ((n : ℝ) + ((n : ℝ) + 2) / (log u) ^ (3 + ε)) =
          (n : ℝ) * u + ((n : ℝ) + 2) * (u / (log u) ^ (3 + ε)) := by ring
      have h3 : (((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) * log 2 =
          (n : ℝ) * v + (1 / (n : ℝ) ^ 2) * v := by dsimp only [v]; ring
      linarith
    rw [rpow_def_of_pos han_pos, rpow_def_of_pos zero_lt_two, mul_comm (log 2)]
    exact exp_le_exp.mpr hexp_le
  have hsub : Finset.Icc (k₂ + 1) N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
  have hsum_sub : (∑ n ∈ Finset.Icc (k₂ + 1) N,
      ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) ≤
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
      mul_nonneg (by positivity) (weightW_pos hD hD_seq hδ0 n).le
  have hsum_le := hsum_sub.trans (sum_Icc_add_inv_sq_mul_weightW_le hD hD_seq hδ (by omega))
  have hDD_pos : (0 : ℝ) < ((D * D_seq N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by have := hD_seq N (by omega); omega)
  have hmul_sum : ((D * D_seq N : ℕ) : ℝ) *
      (∑ n ∈ Finset.Icc (k₂ + 1) N, ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) ≤
      weightW D D_seq δ (N + 1) -
        ((D * D_seq N : ℕ) : ℝ) * (δ - 4 / (N : ℝ)) * weightW D D_seq δ N := by
    have h := mul_le_mul_of_nonneg_left hsum_le hDD_pos.le
    have hcancel : ((D * D_seq N : ℕ) : ℝ) *
        (weightW D D_seq δ (N + 1) / ((D * D_seq N : ℕ) : ℝ) -
          (δ - 4 / (N : ℝ)) * weightW D D_seq δ N) =
        weightW D D_seq δ (N + 1) -
          ((D * D_seq N : ℕ) : ℝ) * (δ - 4 / (N : ℝ)) * weightW D D_seq δ N := by
      field_simp [hDD_pos.ne']
    rwa [hcancel] at h
  calc (∏ n ∈ Finset.Icc (k₂ + 1) N,
          ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))) ^ (D * D_seq N)
      ≤ (∏ n ∈ Finset.Icc (k₂ + 1) N,
          (2 : ℝ) ^ (((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n)) ^ (D * D_seq N) :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun n _ ↦ rpow_nonneg (norm_nonneg _) _)
          (Finset.prod_le_prod₀ (fun n _ ↦ rpow_nonneg (norm_nonneg _) _) hterm) _
    _ = ((2 : ℝ) ^ (∑ n ∈ Finset.Icc (k₂ + 1) N,
          ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n)) ^ (D * D_seq N) := by
        rw [← rpow_sum_of_pos zero_lt_two]
    _ = (2 : ℝ) ^ (((D * D_seq N : ℕ) : ℝ) *
          ∑ n ∈ Finset.Icc (k₂ + 1) N, ((n : ℝ) + 1 / (n : ℝ) ^ 2) * weightW D D_seq δ n) := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two, mul_comm]
    _ ≤ (2 : ℝ) ^ (weightW D D_seq δ (N + 1) -
          ((D * D_seq N : ℕ) : ℝ) * (δ - 4 / (N : ℝ)) * weightW D D_seq δ N) :=
        rpow_le_rpow_of_exponent_le one_le_two hmul_sum

private lemma case3_S1_bound {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε δ x : ℝ}
    (hε : 0 < ε) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {N : ℕ} (hN256 : 256 ≤ N)
    (hN_cδ : 2 * |log (Gamma (δ + 1) * log 2)| ≤ ((N + 1 : ℕ) : ℝ))
    (hjump : (2 : ℝ) ^ weightW D D_seq δ (N + 1) ≤ x) :
    x ^ (-1 + 1 / (log (log x)) ^ (3 + ε / 2)) ≤
      (2 : ℝ) ^ (-weightW D D_seq δ (N + 1) +
        ((D * D_seq N : ℕ) : ℝ) * (128 / (N : ℝ)) * weightW D D_seq δ N) := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hN1 : 1 ≤ N := by omega
  set c_δ : ℝ := Gamma (δ + 1) * log 2
  have hc_δ_pos : 0 < c_δ :=
    mul_pos (Gamma_pos_of_pos (by linarith [hδ.1])) (log_pos one_lt_two)
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  set y : ℝ := (2 : ℝ) ^ weightW D D_seq δ (N + 1)
  have hlog_logy_ge : ((N + 1 : ℕ) : ℝ) / 4 ≤ log (log y) := by
    have hlogy : log y = weightW D D_seq δ (N + 1) * log 2 := log_rpow zero_lt_two _
    rw [hlogy]
    have hv_ge : c_δ * (((N + 1).factorial : ℕ) : ℝ) ≤ weightW D D_seq δ (N + 1) * log 2 := by
      dsimp only [c_δ]
      have h1 := mul_le_mul_of_nonneg_right (half_factorial_le_weightW hD hD_seq hδ0 (N + 1))
        (log_pos one_lt_two).le
      linarith
    have hlog_ge : log c_δ + ((N + 1 : ℕ) : ℝ) ≤ log (weightW D D_seq δ (N + 1) * log 2) := by
      have h1 := log_le_log (by positivity) hv_ge
      rw [log_mul hc_δ_pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at h1
      linarith [log_factorial_ge_n (n := N + 1) (by omega)]
    linarith [neg_abs_le (log c_δ)]
  have hy_ge_ee : exp (exp 1) ≤ y := by
    have hll : 1 < log (log y) := by
      have : (256 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 256 ≤ N + 1)
      linarith
    have hl_pos : 0 < log y := by
      rw [log_rpow zero_lt_two]
      exact mul_pos (weightW_pos hD hD_seq hδ0 (N + 1)) (log_pos one_lt_two)
    have h1 : exp 1 < log y := by
      have h := exp_lt_exp.mpr hll
      rwa [exp_log hl_pos] at h
    have h2 := exp_lt_exp.mpr h1
    rw [exp_log (rpow_pos_of_pos zero_lt_two _)] at h2
    exact h2.le
  have hanti := antitoneOn_rpow_log_log_s (by positivity : 0 < 3 + ε / 2) hy_ge_ee hjump
  have hy_eq : y ^ (-1 + 1 / (log (log y)) ^ (3 + ε / 2)) =
      (2 : ℝ) ^ (-weightW D D_seq δ (N + 1) +
        weightW D D_seq δ (N + 1) / (log (log y)) ^ (3 + ε / 2)) := by
    dsimp only [y]
    rw [← rpow_mul zero_le_two]
    congr 1; ring
  rw [hy_eq] at hanti
  refine hanti.trans (rpow_le_rpow_of_exponent_le one_le_two ?_)
  have hpow_ge : (((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℕ) ≤ (log (log y)) ^ (3 + ε / 2) := by
    have hq1 : 1 ≤ ((N + 1 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ N + 1)
      linarith
    calc (((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℕ)
        = (((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℝ) := (rpow_natCast _ 3).symm
      _ ≤ (((N + 1 : ℕ) : ℝ) / 4) ^ (3 + ε / 2) :=
          rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ ≤ (log (log y)) ^ (3 + ε / 2) := rpow_le_rpow (by positivity) hlog_logy_ge (by positivity)
  have hW_succ := weightW_succ (D := D) (D_seq := D_seq) hδ0 hN1
  have hW_pos_N : 0 < weightW D D_seq δ N := weightW_pos hD hD_seq hδ0 N
  have hnum_le : weightW D D_seq δ (N + 1) ≤
      DD * (2 * ((N + 1 : ℕ) : ℝ)) * weightW D D_seq δ N := by
    rw [hW_succ]
    have h1 : (N : ℝ) + δ + 1 ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith [hδ.2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hW_pos_N.le
  have hdiv_le : weightW D D_seq δ (N + 1) / (log (log y)) ^ (3 + ε / 2) ≤
      DD * (128 / (N : ℝ)) * weightW D D_seq δ N := by
    have hden_pos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℕ) := by positivity
    calc weightW D D_seq δ (N + 1) / (log (log y)) ^ (3 + ε / 2)
        ≤ weightW D D_seq δ (N + 1) / ((((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℕ)) :=
          div_le_div_of_nonneg_left (weightW_pos hD hD_seq hδ0 (N + 1)).le hden_pos hpow_ge
      _ ≤ (DD * (2 * ((N + 1 : ℕ) : ℝ)) * weightW D D_seq δ N) /
            ((((N + 1 : ℕ) : ℝ) / 4) ^ (3 : ℕ)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = DD * (128 / ((N + 1 : ℕ) : ℝ) ^ 2) * weightW D D_seq δ N := by
          have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
      _ ≤ DD * (128 / (N : ℝ)) * weightW D D_seq δ N := by
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
          have hsq : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
            have : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
            nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) hN_pos hsq) (Nat.cast_nonneg _))
            hW_pos_N.le
  linarith

private lemma case3_margin {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {δ L_init η : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hL_init_nn : 0 ≤ L_init)
    {N : ℕ} (hN8 : 8 ≤ N)
    (hN_δ : 264 / δ ≤ (N : ℝ))
    (hN_big : (5 + L_init + (max 0 (-Real.logb 2 (η / 2)) + 1)) /
        ((δ / 2) * Gamma (δ + 1) / 16) ≤ (N : ℝ)) :
    ((D * D_seq N : ℕ) : ℝ) * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
      (δ - 132 / (N : ℝ)) * weightW D D_seq δ N) < Real.logb 2 (η / 2) := by
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  have hDD_ge1 : 1 ≤ DD := by
    dsimp only [DD]
    exact_mod_cast Nat.mul_pos hD (hD_seq N hN1)
  have hG_pos : 0 < Gamma (δ + 1) := Gamma_pos_of_pos (by linarith [hδ.1])
  set C_fac : ℝ := (δ / 2) * Gamma (δ + 1) / 16
  have hC_fac_pos : 0 < C_fac := by
    have : 0 < δ / 2 := half_pos hδ.1
    dsimp [C_fac]; positivity
  set L_η : ℝ := max 0 (-Real.logb 2 (η / 2)) + 1
  have hδ_half : δ / 2 ≤ δ - 132 / (N : ℝ) := by
    have h1 : 264 ≤ δ * (N : ℝ) := (div_le_iff₀ hδ.1).mp hN_δ |>.trans_eq (mul_comm _ _)
    have h2 : 132 / (N : ℝ) ≤ δ / 2 := (div_le_iff₀ hN_pos).mpr (by linarith)
    linarith
  have hWN_ge : C_fac * (N : ℝ) ^ 4 ≤ (δ / 2) * weightW D D_seq δ N := by
    dsimp only [C_fac]
    have h1 := half_factorial_le_weightW hD hD_seq hδ0 N
    have h2 := nat_pow_four_div_sixteen_le_factorial hN8
    have h3 : Gamma (δ + 1) * ((N : ℝ) ^ 4 / 16) ≤ weightW D D_seq δ N :=
      (mul_le_mul_of_nonneg_left h2 hG_pos.le).trans h1
    have h4 := mul_le_mul_of_nonneg_left h3 (half_pos hδ.1).le
    linarith
  have hC_N4 : (5 + L_init + L_η) * (N : ℝ) ^ 3 ≤ C_fac * (N : ℝ) ^ 4 := by
    have h1 : 5 + L_init + L_η ≤ C_fac * (N : ℝ) :=
      (div_le_iff₀ hC_fac_pos).mp hN_big |>.trans_eq (mul_comm _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N : ℝ) ^ 3)
    linarith [show C_fac * (N : ℝ) * (N : ℝ) ^ 3 = C_fac * (N : ℝ) ^ 4 by ring]
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN1)
  have hNR2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  have hL_η_pos : 0 < L_η := by dsimp [L_η]; positivity
  have hW_pos_N : 0 < weightW D D_seq δ N := weightW_pos hD hD_seq hδ0 N
  have hinner_lt : (N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
      (δ - 132 / (N : ℝ)) * weightW D D_seq δ N ≤ -L_η := by
    have hw_step := mul_le_mul_of_nonneg_right hδ_half hW_pos_N.le
    nlinarith
  have hDD_le : DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
      (δ - 132 / (N : ℝ)) * weightW D D_seq δ N) ≤ -L_η := by
    calc DD * _ ≤ DD * (-L_η) := mul_le_mul_of_nonneg_left hinner_lt (Nat.cast_nonneg _)
      _ ≤ 1 * (-L_η) := by nlinarith
      _ = -L_η := one_mul _
  have hL_η_gt : -L_η < Real.logb 2 (η / 2) := by
    dsimp only [L_η]
    linarith [le_max_right 0 (-Real.logb 2 (η / 2))]
  exact hDD_le.trans_lt hL_η_gt

/-- Case 3 of the superexponential upper bound lemma: if `‖α_{n, 1}‖ ≤ 2 ^ n` infinitely often and
some `δ ∈ (0, 1)` yields Gamma-weighted root divergence, then `thm2Z D D_seq ε α N` takes
arbitrarily small values for arbitrarily large `N ≥ 1`. -/
theorem lemma_upper_bound_2_case3 {D : ℕ} (hD : 1 ≤ D) {D_seq : ℕ → ℕ}
    (hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ D_seq n) {ε : ℝ} (hε : 0 < ε) {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hinf_le : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ ‖α n 1‖ ≤ (2 : ℝ) ^ n)
    (hδ_lim : ∃ δ ∈ Ioo (0 : ℝ) 1,
      Filter.limsup (fun n : ℕ ↦
        ((‖α n 1‖ ^ (1 / ((D : ℝ) ^ n * Gamma ((n : ℝ) + δ + 1) *
          ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ thm2Z D D_seq ε α N < η := by
  classical
  intro η hη M
  by_cases hα1 : ‖α 1 1‖ = 0
  · refine ⟨max M 1, le_max_left _ _, le_max_right _ _, ?_⟩
    rw [thm2Z_eq_zero_of_norm_one_eq_zero_s hD hD_seq hε hα1 (le_max_right _ _)]
    exact hη
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖α n 1‖ := fun n hn ↦
    lt_of_lt_of_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα1)) (mono_from_step_s hmono le_rfl hn)
  obtain ⟨δ, hδ_mem, hlim_raw⟩ := hδ_lim
  have hlim : Filter.limsup (fun n : ℕ ↦
      ((‖α n 1‖ ^ (1 / weightW D D_seq δ n) : ℝ) : EReal)) Filter.atTop = ⊤ := hlim_raw
  have hδ0 : 0 ≤ δ := hδ_mem.1.le
  obtain ⟨n₀, hn₀_1, hgrow_n₀⟩ := hgrow
  obtain ⟨T₀, _, hT₀⟩ := sum_Icc_rpow_lt_of_two_pow_lt hε hmono
  obtain ⟨N_tail, _, hN_tail⟩ := tsum_rpow_lt_of_rpow_le hε hmono ⟨n₀, hn₀_1, hgrow_n₀⟩
  obtain ⟨C_init, hC_init1, hM1_bound⟩ := subexp_prefix_M1_le hε hmono hn₀_1 hgrow_n₀
  set c_δ : ℝ := Gamma (δ + 1) * log 2
  set C_fac : ℝ := (δ / 2) * Gamma (δ + 1) / 16
  set L_η : ℝ := max 0 (-Real.logb 2 (η / 2)) + 1
  set L_init : ℝ := Real.logb 2 C_init
  obtain ⟨M_target, hMt_M, hMt_256, hMt_n₀, hMt_T₀, hMt_exp, hMt_eps, hMt_cδ, hMt_δ, hMt_big⟩ :
      ∃ M_target : ℕ, M ≤ M_target ∧ 256 ≤ M_target ∧ n₀ ≤ M_target ∧ T₀ ≤ M_target ∧
        ⌈2 * exp (3 + ε)⌉₊ + 1 ≤ M_target ∧ ⌈4 * (128 : ℝ) ^ (1 / ε)⌉₊ + 1 ≤ M_target ∧
        ⌈2 * |log c_δ|⌉₊ + 1 ≤ M_target ∧ ⌈264 / δ⌉₊ + 1 ≤ M_target ∧
        ⌈(5 + L_init + L_η) / C_fac⌉₊ + 1 ≤ M_target := by
    refine ⟨max (max (max M 256) (max n₀ T₀))
      (max (max (⌈2 * exp (3 + ε)⌉₊ + 1) (⌈4 * (128 : ℝ) ^ (1 / ε)⌉₊ + 1))
        (max (⌈2 * |log c_δ|⌉₊ + 1)
          (max (⌈264 / δ⌉₊ + 1) (⌈(5 + L_init + L_η) / C_fac⌉₊ + 1)))),
      ((le_max_left M 256).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_right M 256).trans (le_max_left _ _)).trans (le_max_left _ _),
      ((le_max_left n₀ T₀).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right n₀ T₀).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _),
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)⟩
  obtain ⟨m₀, hm₀_ge, hm₀_le⟩ := hinf_le M_target
  set A : ℝ := (2 : ℝ) ^ ((2 * (1 + ε)) / ε + 2)
  have hA_gt2 : 2 < A := by
    dsimp only [A]
    nth_rw 1 [← rpow_one 2]
    refine rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    have hpos_div : 0 < (2 * (1 + ε)) / ε := by positivity
    linarith
  obtain ⟨k₁, hk₁_ge, hk₁_gt⟩ := exists_gt_of_limsup_eq_top_s hlim A (max (m₀ + 1) N_tail)
  have hk₁_m₀ : m₀ + 1 ≤ k₁ := (le_max_left _ _).trans hk₁_ge
  have hk₁_tail : N_tail ≤ k₁ := (le_max_right _ _).trans hk₁_ge
  obtain ⟨k₂, hm₀_k₂, hk₂_k₁, hk₂_le, h2_mid_all⟩ := exists_maximal_subexp_lt hk₁_m₀ hm₀_le
  have hk₂_M : M_target ≤ k₂ := hm₀_ge.trans hm₀_k₂
  obtain ⟨N, hk₂_N, hN_lt_k₁, hN_jump, hW_mid⟩ :
      ∃ N : ℕ, k₂ ≤ N ∧ N < k₁ ∧ (2 : ℝ) ^ weightW D D_seq δ (N + 1) < ‖α (N + 1) 1‖ ∧
        ∀ n ∈ Finset.Icc (k₂ + 1) N, ‖α n 1‖ ≤ (2 : ℝ) ^ weightW D D_seq δ n := by
    let J : Finset ℕ := (Finset.Icc k₂ (k₁ - 1)).filter
      (fun n ↦ (2 : ℝ) ^ weightW D D_seq δ (n + 1) < ‖α (n + 1) 1‖)
    have hk₁_pred_mem : k₁ - 1 ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k₁)]
      have hWk₁ : 0 < weightW D D_seq δ k₁ := weightW_pos hD hD_seq hδ0 k₁
      have ha_gt : A ^ weightW D D_seq δ k₁ < ‖α k₁ 1‖ := by
        have h := rpow_lt_rpow (by linarith : 0 ≤ A) hk₁_gt hWk₁
        rwa [← rpow_mul (hpos k₁ (by omega)).le, one_div_mul_cancel hWk₁.ne', rpow_one] at h
      exact (rpow_lt_rpow (by norm_num) hA_gt2 hWk₁).trans ha_gt
    let N := J.min' ⟨k₁ - 1, hk₁_pred_mem⟩
    obtain ⟨hN_Icc, hN_jump⟩ := Finset.mem_filter.mp (Finset.min'_mem J ⟨k₁ - 1, hk₁_pred_mem⟩)
    obtain ⟨hk₂_N, hN_k₁_pred⟩ := Finset.mem_Icc.mp hN_Icc
    refine ⟨N, hk₂_N, by omega, hN_jump, fun n hn ↦ ?_⟩
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Icc.mp hn
    by_contra! hgt
    have hpred_mem : n - 1 ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hN_le : N ≤ n - 1 := Finset.min'_le J (n - 1) hpred_mem
    omega
  have hN_Mtarget : M_target ≤ N := hk₂_M.trans hk₂_N
  have hN256 : 256 ≤ N := hMt_256.trans hN_Mtarget
  have hN1 : 1 ≤ N := by omega
  refine ⟨N, hMt_M.trans hN_Mtarget, hN1, ?_⟩
  let g : ℕ → ℝ := fun n ↦ ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (log (log ‖α n 1‖)) ^ (3 + ε))
  have hsplit_prod : (∏ n ∈ Finset.Icc 1 N, g n) =
      (∏ n ∈ Finset.Icc 1 k₂, g n) * (∏ n ∈ Finset.Icc (k₂ + 1) N, g n) := by
    have hIcc : Finset.Icc 1 N = Finset.Icc 1 k₂ ∪ Finset.Icc (k₂ + 1) N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 k₂) (Finset.Icc (k₂ + 1) N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    rw [hIcc, Finset.prod_union hdisj]
  have hk₂_256 : 256 ≤ k₂ := hMt_256.trans hk₂_M
  have hk₂_init : max n₀ 256 ≤ k₂ := max_le (hMt_n₀.trans hk₂_M) hk₂_256
  have hM1 : (∏ n ∈ Finset.Icc 1 k₂, g n) ≤ (2 : ℝ) ^ (L_init + 3 * (N : ℝ) ^ 3) := by
    have hk₂N_R : (k₂ : ℝ) ≤ N := by exact_mod_cast hk₂_N
    have hk3 : (k₂ : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg k₂) hk₂N_R 3
    calc (∏ n ∈ Finset.Icc 1 k₂, g n)
        ≤ C_init * (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3) := hM1_bound k₂ hk₂_init hk₂_le
      _ = (2 : ℝ) ^ L_init * (2 : ℝ) ^ (3 * (k₂ : ℝ) ^ 3) := by
          dsimp only [L_init]
          rw [Real.rpow_logb zero_lt_two one_lt_two.ne' (zero_lt_one.trans_le hC_init1)]
      _ = (2 : ℝ) ^ (L_init + 3 * (k₂ : ℝ) ^ 3) := (rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ (L_init + 3 * (N : ℝ) ^ 3) :=
          rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hk₂_exp : 2 * exp (3 + ε) ≤ (k₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_exp.trans hk₂_M)))
  have hk₂_eps : 4 * (128 : ℝ) ^ (1 / ε) ≤ (k₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_eps.trans hk₂_M)))
  have hk₂_cδ : 2 * |log c_δ| ≤ (k₂ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_cδ.trans hk₂_M)))
  have hM2 := case3_mid_prod_le hD hD_seq hε hδ_mem hpos (by omega) hk₂_N hk₂_exp hk₂_eps hk₂_cδ
    (fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      exact h2_mid_all n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)) hW_mid
  set DD : ℝ := ((D * D_seq N : ℕ) : ℝ)
  set P_pref : ℝ := ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 N, g n) ^ (D * D_seq N)
  have hP_pref_le : P_pref ≤
      (2 : ℝ) ^ (weightW D D_seq δ (N + 1) +
        DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
          (δ - 4 / (N : ℝ)) * weightW D D_seq δ N)) := by
    dsimp only [P_pref]
    rw [hsplit_prod, ← mul_assoc, mul_pow]
    have h1 : ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N) ≤
        (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3)) := by
      calc ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N)
          ≤ ((2 : ℝ) ^ ((N : ℝ) ^ 2) *
              (2 : ℝ) ^ (L_init + 3 * (N : ℝ) ^ 3)) ^ (D * D_seq N) :=
            pow_le_pow_left₀ (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _))
              (mul_le_mul_of_nonneg_left hM1 (by positivity)) _
        _ = (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3)) := by
            rw [← rpow_add zero_lt_two, ← rpow_natCast, ← rpow_mul zero_le_two]
            congr 1; dsimp [DD]; ring
    calc ((2 : ℝ) ^ ((N : ℝ) ^ 2) * ∏ n ∈ Finset.Icc 1 k₂, g n) ^ (D * D_seq N) *
            (∏ n ∈ Finset.Icc (k₂ + 1) N, g n) ^ (D * D_seq N)
        ≤ (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3)) *
            (2 : ℝ) ^ (weightW D D_seq δ (N + 1) -
              DD * (δ - 4 / (N : ℝ)) * weightW D D_seq δ N) :=
          mul_le_mul h1 hM2 (pow_nonneg (Finset.prod_nonneg fun _ _ ↦
            rpow_nonneg (norm_nonneg _) _) _) (by positivity)
      _ = _ := by rw [← rpow_add zero_lt_two]; congr 1; ring
  have hNT₀ : T₀ ≤ N + 1 := (hMt_T₀.trans hN_Mtarget).trans (Nat.le_succ N)
  have htail_lt := subexp_tail_split_lt hε hT₀ hN_tail hNT₀ hk₁_tail
    (by omega : N + 1 ≤ k₁) (hpos (N + 1) (by omega))
    (fun n hn ↦ by
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      exact h2_mid_all n (Finset.mem_Icc.mpr ⟨by omega, hn2⟩))
  have hS1_bound := case3_S1_bound hD hD_seq hε hδ_mem hN256
    (hk₂_cδ.trans (by exact_mod_cast (by omega : k₂ ≤ N + 1))) hN_jump.le
  have hN_δ : 264 / δ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_δ.trans hN_Mtarget)))
  have hN_big : (5 + L_init + L_η) / C_fac ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le (hMt_big.trans hN_Mtarget)))
  have hmargin := case3_margin hD hD_seq hδ_mem (Real.logb_nonneg one_lt_two hC_init1)
    (by omega) hN_δ hN_big
  have hpart1 : P_pref *
      ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) < η / 2 := by
    calc P_pref * ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2))
        ≤ (2 : ℝ) ^ (weightW D D_seq δ (N + 1) +
            DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
              (δ - 4 / (N : ℝ)) * weightW D D_seq δ N)) *
          (2 : ℝ) ^ (-weightW D D_seq δ (N + 1) +
            DD * (128 / (N : ℝ)) * weightW D D_seq δ N) :=
          mul_le_mul hP_pref_le hS1_bound (rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
            (δ - 132 / (N : ℝ)) * weightW D D_seq δ N)) := by
          rw [← rpow_add zero_lt_two]
          congr 1; ring
      _ < (2 : ℝ) ^ (Real.logb 2 (η / 2)) := rpow_lt_rpow_of_exponent_lt one_lt_two hmargin
      _ = η / 2 := Real.rpow_logb zero_lt_two one_lt_two.ne' (half_pos hη)
  have hpart2 : P_pref * ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) < η / 2 := by
    have hWk₁ : 0 < weightW D D_seq δ k₁ := weightW_pos hD hD_seq hδ0 k₁
    have ha_gt : A ^ weightW D D_seq δ k₁ < ‖α k₁ 1‖ := by
      have h := rpow_lt_rpow (by linarith : 0 ≤ A) hk₁_gt hWk₁
      rwa [← rpow_mul (hpos k₁ (by omega)).le, one_div_mul_cancel hWk₁.ne', rpow_one] at h
    have hW_le : weightW D D_seq δ (N + 1) ≤ weightW D D_seq δ k₁ :=
      weightW_mono hD hD_seq hδ0 (by omega) (by omega)
    have ha_ge : A ^ weightW D D_seq δ (N + 1) ≤ ‖α k₁ 1‖ :=
      (rpow_le_rpow_of_exponent_le (by linarith) hW_le).trans ha_gt.le
    have hS2_le : ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) ≤
        (2 : ℝ) ^ (-weightW D D_seq δ (N + 1)) := by
      calc ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε)))
          ≤ (A ^ weightW D D_seq δ (N + 1)) ^ (-ε / (2 * (1 + ε))) :=
            rpow_le_rpow_of_nonpos (rpow_pos_of_pos (by linarith) _) ha_ge
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        _ = (2 : ℝ) ^ (-(((2 * (1 + ε)) / ε + 2) * (ε / (2 * (1 + ε)))) *
              weightW D D_seq δ (N + 1)) := by
            dsimp only [A]
            rw [← rpow_mul zero_le_two, ← rpow_mul zero_le_two]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (-weightW D D_seq δ (N + 1)) := by
            refine rpow_le_rpow_of_exponent_le one_le_two ?_
            have h1ε : (2 * (1 + ε)) ≠ 0 := by positivity
            have hprod_ge1 : 1 ≤ ((2 * (1 + ε)) / ε + 2) * (ε / (2 * (1 + ε))) := by
              have h1 : ((2 * (1 + ε)) / ε) * (ε / (2 * (1 + ε))) = 1 := by
                field_simp [hε.ne', h1ε]
              have h2 : 0 ≤ 2 * (ε / (2 * (1 + ε))) := by positivity
              linarith
            nlinarith [weightW_pos hD hD_seq hδ0 (N + 1)]
    have hexp_le : DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
          (δ - 4 / (N : ℝ)) * weightW D D_seq δ N) ≤
        DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
          (δ - 132 / (N : ℝ)) * weightW D D_seq δ N) := by
      have h1 : δ - 132 / (N : ℝ) ≤ δ - 4 / (N : ℝ) := by
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
        have : 4 / (N : ℝ) ≤ 132 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (weightW_pos hD hD_seq hδ0 N).le
      have hDD_nn : 0 ≤ DD := Nat.cast_nonneg _
      nlinarith
    calc P_pref * ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε)))
        ≤ (2 : ℝ) ^ (weightW D D_seq δ (N + 1) +
            DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
              (δ - 4 / (N : ℝ)) * weightW D D_seq δ N)) *
          (2 : ℝ) ^ (-weightW D D_seq δ (N + 1)) :=
          mul_le_mul hP_pref_le hS2_le (rpow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
            (δ - 4 / (N : ℝ)) * weightW D D_seq δ N)) := by
          rw [← rpow_add zero_lt_two]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (DD * ((N : ℝ) ^ 2 + L_init + 3 * (N : ℝ) ^ 3 -
            (δ - 132 / (N : ℝ)) * weightW D D_seq δ N)) :=
          rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ < (2 : ℝ) ^ (Real.logb 2 (η / 2)) := rpow_lt_rpow_of_exponent_lt one_lt_two hmargin
      _ = η / 2 := Real.rpow_logb zero_lt_two one_lt_two.ne' (half_pos hη)
  have hP_pref_pos : 0 < P_pref := by
    dsimp only [P_pref]
    exact pow_pos (mul_pos (by positivity)
      (Finset.prod_pos fun n hn ↦ rpow_pos_of_pos (hpos n (Finset.mem_Icc.mp hn).1) _)) _
  rw [thm2Z_def]
  change P_pref * _ < η
  calc P_pref * ∑' k : ℕ, ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + k + 1) 1‖)) ^ (3 + ε))
      < P_pref * (‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) +
          ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε)))) := mul_lt_mul_of_pos_left htail_lt hP_pref_pos
    _ = P_pref * ‖α (N + 1) 1‖ ^ (-1 + 1 / (log (log ‖α (N + 1) 1‖)) ^ (3 + ε / 2)) +
          P_pref * ‖α k₁ 1‖ ^ (-ε / (2 * (1 + ε))) := mul_add _ _ _
    _ < η / 2 + η / 2 := add_lt_add hpart1 hpart2
    _ = η := add_halves η

end Papers.arxiv_2502_03154
