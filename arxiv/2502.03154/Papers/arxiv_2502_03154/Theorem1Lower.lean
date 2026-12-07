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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03154.Defs
public import TauCeti.NumberTheory.Height.House

import PaperLib.NumberTheory.Height.PolyEval
import Papers.arxiv_2502_03154.HeightAux
import Papers.arxiv_2502_03154.SeriesAux
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField

/-!
# Lower Bound Lemma for Theorem 1 (`lem:lower bound 1`)

This module formalizes the lower bound lemma from Section 3 of *Infinite products with algebraic
numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under
standard Lean axioms.

Given a sequence of algebraic integers `α : ℕ → ℂ` and positive integers `b : ℕ → ℕ` satisfying
the growth, house, monotonicity, non-vanishing, and signed real-part hypotheses of Theorem 1:

1. **Convergence (`summable_norm_div_of_thm1_hyp`)**: `∑' k, ‖(b (k + 1) : ℂ) / α (k + 1)‖` is
   summable and `∏' k, (1 + (b (k + 1) : ℂ) / α (k + 1))` is multipliable.
2. **Sign and monotonicity (`norm_one_add_div_sq`, `norm_one_add_div_sign`,
   `partialProd_ne_tprod`)**: The modulus of each factor `1 + b_n / α_n` is compared to `1` via the
   sign of `Re(α_n / b_n) + 1/2`, showing that `‖x_N‖` is monotone and non-constant, so `x_N ≠ x`
   for all `N`.
3. **Liouville–Mignotte lower bound (`norm_sub_partialProd_ge`)**: Assuming `deg_K x ≤ D`, height
   estimates and `norm_ge_two_mul_absMulHeight₁_rpow` yield
   `(2 ^ (2 N (log₂ ‖α_N‖)^a) ∏_{n=1}^N ‖α_n‖) ^ (-D D_N) ≤ ‖x - x_N‖` eventually.
4. **Tail upper bound (`norm_sub_partialProd_le`)**: Applying `norm_one_sub_tprod_one_add_le` and
   monotonicity of `‖x_N‖` yields `‖x - x_N‖ ≤ max 1 ‖x‖ * ∑_{n > N} ‖b_n / α_n‖`.
5. **Lower bound divergence (`lemma_lower_bound_1`)**: Combining the two bounds proves that
   `(2 ^ (N^2 (log₂ ‖α_N‖)^a) ∏_{n=1}^N ‖α_n‖) ^ (D D_N) * ∑_{n > N} ‖b_n / α_n‖ → ∞`.

## Main declarations

- `Papers.arxiv_2502_03154.cast_b_le_two_rpow_logb`
- `Papers.arxiv_2502_03154.summable_norm_div_of_thm1_hyp`
- `Papers.arxiv_2502_03154.norm_one_add_div_sq`
- `Papers.arxiv_2502_03154.norm_one_add_div_sign`
- `Papers.arxiv_2502_03154.partialProd_ne_tprod`
- `Papers.arxiv_2502_03154.norm_sub_partialProd_le`
- `Papers.arxiv_2502_03154.norm_sub_partialProd_ge`
- `Papers.arxiv_2502_03154.lemma_lower_bound_1`

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 3):
  - Lemma 15 (`lem:lower bound 1`, lines 363–444): `summable_norm_div_of_thm1_hyp`,
    `norm_one_add_div_sq`, `norm_one_add_div_sign`, `partialProd_ne_tprod`,
    `norm_sub_partialProd_le`, `norm_sub_partialProd_ge`, `lemma_lower_bound_1`.

## Formalization notes

- In Theorem 1 (`main.tex:128–144`) and Lemma 15 (`main.tex:363–392`), when `e = -1`, the
  non-vanishing factor guard `α_n ≠ -b_n` (equivalently `1 + b_n / α_n ≠ 0`) is required (while
  for `e = 1` it follows automatically from `(Re(α_n / b_n) + 1/2) ≥ 0` and `1 ≤ b_n`); see
  `Papers.arxiv_2502_03154.not_lemma_lower_bound_1_without_ne_neg` and
  `Papers.arxiv_2502_03154.not_thm_main1_without_ne_neg` in `Counterexamples.lean` and
  `Papers/arxiv_2502_03154/README.md`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter NumberField Real
open scoped Topology

/-! ### Auxiliary product and growth helpers -/

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ n ∈ Finset.Icc 1 m, f n = ∏ k ∈ Finset.range m, f (k + 1) := by
  refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro _ _; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega

private lemma prod_Icc_add {M : Type*} [CommMonoid M] (f : ℕ → M) (N m : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, f n) * (∏ j ∈ Finset.Icc 1 m, f (N + j)) =
      ∏ n ∈ Finset.Icc 1 (N + m), f n := by
  rw [prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range,
    Finset.prod_range_add]
  simp only [Nat.add_assoc]

private lemma mono_from_step {f : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → f n ≤ f (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : f m ≤ f n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

private lemma two_rpow_logb_rpow_le_rpow {a δ x : ℝ} (ha1 : a < 1) (hδ : 0 < δ)
    (hx : (2 : ℝ) ^ (max 1 ((1 / δ) ^ (1 / (1 - a)))) ≤ x) :
    (2 : ℝ) ^ ((Real.logb 2 x) ^ a) ≤ x ^ δ := by
  have h1a : 0 < 1 - a := by linarith
  set U : ℝ := max 1 ((1 / δ) ^ (1 / (1 - a)))
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hu_ge : U ≤ Real.logb 2 x := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hx
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  have hu_pos : 0 < Real.logb 2 x := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hu_ge
  have hpow : 1 / δ ≤ (Real.logb 2 x) ^ (1 - a) := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hu_ge) h1a.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one] at h1
  have hexp : (Real.logb 2 x) ^ a ≤ δ * Real.logb 2 x := by
    have hsplit : Real.logb 2 x = (Real.logb 2 x) ^ (1 - a) * (Real.logb 2 x) ^ a := by
      rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
    calc (Real.logb 2 x) ^ a
        = δ * (1 / δ) * (Real.logb 2 x) ^ a := by field_simp [hδ.ne']
      _ ≤ δ * (Real.logb 2 x) ^ (1 - a) * (Real.logb 2 x) ^ a := by gcongr
      _ = δ * Real.logb 2 x := by rw [mul_assoc, ← hsplit]
  calc (2 : ℝ) ^ ((Real.logb 2 x) ^ a)
      ≤ (2 : ℝ) ^ (δ * Real.logb 2 x) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    _ = ((2 : ℝ) ^ (Real.logb 2 x)) ^ δ := by rw [← Real.rpow_mul zero_le_two, mul_comm]
    _ = x ^ δ := by rw [Real.rpow_logb zero_lt_two (by norm_num) hx_pos]

private lemma prod_mul_tprod_nat_add {f : ℕ → ℂ} (hf : Multipliable f) (N : ℕ)
    (hshift : Multipliable (fun k : ℕ ↦ f (N + k))) :
    (∏ k ∈ Finset.range N, f k) * (∏' k : ℕ, f (N + k)) = ∏' k : ℕ, f k := by
  have h1 : Tendsto (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k))
      atTop (𝓝 ((∏ k ∈ Finset.range N, f k) * ∏' k : ℕ, f (N + k))) :=
    hshift.hasProd.tendsto_prod_nat.const_mul _
  have h2 : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k) atTop (𝓝 (∏' k : ℕ, f k)) := by
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact hf.hasProd.tendsto_prod_nat.comp hadd
  have heq : (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k)) =
      fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k := by
    funext M; rw [Finset.prod_range_add]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma one_add_div_ne_zero {b : ℕ} {α : ℂ} (hα : α ≠ 0) (hne : α ≠ -(b : ℂ)) :
    1 + (b : ℂ) / α ≠ 0 := by
  intro hzero
  apply hne
  have hmul : α * (1 + (b : ℂ) / α) = 0 := by rw [hzero, mul_zero]
  rw [mul_add, mul_one, mul_div_cancel₀ _ hα] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

/-! ### Convergence of the series and infinite product -/

/-- From `house(α_n) * b_n ≤ ‖α_n‖ * 2 ^ ((log₂ ‖α_n‖) ^ a)` and `‖α_n‖ ≤ house(α_n)` for an
algebraic integer `α_n` with `1 ≤ ‖α_n‖`, we deduce `b_n ≤ 2 ^ ((log₂ ‖α_n‖) ^ a)`. -/
theorem cast_b_le_two_rpow_logb {a : ℝ} {b : ℕ} {α : ℂ}
    (hα_int : IsIntegral ℤ α) (hge1 : 1 ≤ ‖α‖)
    (hhouse : TauCeti.house α * (b : ℝ) ≤ ‖α‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α‖) ^ a)) :
    (b : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 ‖α‖) ^ a) := by
  have hnorm_le : ‖α‖ ≤ TauCeti.house α :=
    TauCeti.norm_le_house ((hα_int.tower_top (A := ℚ)).isAlgebraic)
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hnorm_le (Nat.cast_nonneg b)).trans hhouse)
    (zero_lt_one.trans_le hge1)

/-- Under the growth and house assumptions of Theorem 1, `∑' k, ‖b_{k+1} / α_{k+1}‖` is summable
and the infinite product `∏' k, (1 + b_{k+1} / α_{k+1})` is multipliable. -/
theorem summable_norm_div_of_thm1_hyp {ε a : ℝ} (hε : 0 < ε) (ha1 : a < 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hα_int : ∀ n, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖) :
    Summable (fun k : ℕ ↦ ‖(b (k + 1) : ℂ) / α (k + 1)‖) ∧
      Multipliable (fun k : ℕ ↦ 1 + (b (k + 1) : ℂ) / α (k + 1)) := by
  obtain ⟨n₀, hn₀, hgrow⟩ := hgrow
  set δ : ℝ := ε / (2 * (1 + ε))
  have h1ε : 0 < 1 + ε := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set U : ℝ := max 1 ((1 / δ) ^ (1 / (1 - a)))
  set N₁ : ℕ := max (max n₀ 2) (Nat.ceil ((2 : ℝ) ^ U) + 1)
  have hsum : Summable (fun k : ℕ ↦ ‖(b (k + 1) : ℂ) / α (k + 1)‖) := by
    rw [← summable_nat_add_iff N₁]
    have hp : Summable (fun k : ℕ ↦ 1 / ((k + N₁ + 1 : ℕ) : ℝ) ^ (1 + ε / 2)) := by
      simpa [Nat.add_assoc] using (summable_nat_add_iff (N₁ + 1)).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε / 2))
    refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    set n : ℕ := k + N₁ + 1
    have hn_ge_N₁ : N₁ ≤ n := by omega
    have hn_ge_n₀ : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge_N₁
    have hn1 : 1 ≤ n := hn₀.trans hn_ge_n₀
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hα_gt : (n : ℝ) ^ (1 + ε) < ‖α n‖ := hgrow n hn_ge_n₀
    have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith : 1 ≤ 1 + ε)
    have hα_ge1 : 1 ≤ ‖α n‖ := hnR1.trans (hn_le_pow.trans hα_gt.le)
    have hα_pos : 0 < ‖α n‖ := zero_lt_one.trans_le hα_ge1
    have h2U_le : (2 : ℝ) ^ U ≤ ‖α n‖ := by
      have hceil_nat : Nat.ceil ((2 : ℝ) ^ U) ≤ n :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans hn_ge_N₁)
      have hceil : (2 : ℝ) ^ U ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
      exact (hceil.trans hn_le_pow).trans hα_gt.le
    have hb_le : (b n : ℝ) ≤ ‖α n‖ ^ δ :=
      (cast_b_le_two_rpow_logb (hα_int n hn1) hα_ge1 (hhouse n hn1)).trans
        (two_rpow_logb_rpow_le_rpow ha1 hδ_pos h2U_le)
    have hexp_eq : (1 + ε) * (δ - 1) = -(1 + ε / 2) := by
      dsimp only [δ]; field_simp [h1ε.ne']; ring
    rw [norm_div, Complex.norm_natCast]
    calc (b n : ℝ) / ‖α n‖
        ≤ ‖α n‖ ^ δ / ‖α n‖ := div_le_div_of_nonneg_right hb_le hα_pos.le
      _ = ‖α n‖ ^ (δ - 1) := by rw [Real.rpow_sub hα_pos, Real.rpow_one]
      _ ≤ ((n : ℝ) ^ (1 + ε)) ^ (δ - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hα_gt.le (by linarith)
      _ = (n : ℝ) ^ (-(1 + ε / 2)) := by rw [← Real.rpow_mul (Nat.cast_nonneg n), hexp_eq]
      _ = 1 / (n : ℝ) ^ (1 + ε / 2) := by rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  exact ⟨hsum, Complex.multipliable_one_add_of_summable hsum.of_norm⟩

/-! ### Modulus sign characterization and monotonicity of partial products -/

/-- Exact identity relating `‖1 + r / z‖ ^ 2` to `Re(z / r)` for `z ≠ 0` and `r > 0`. -/
theorem norm_one_add_div_sq {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    ‖1 + (r : ℂ) / z‖ ^ 2 = 1 + (1 + 2 * (z / (r : ℂ)).re) / ‖z / (r : ℂ)‖ ^ 2 := by
  set w : ℂ := z / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw : w ≠ 0 := div_ne_zero hz hrC
  have hrew : 1 + (r : ℂ) / z = (w + 1) / w := by dsimp only [w]; field_simp [hz, hrC]
  rw [hrew, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  have hnsq : Complex.normSq (w + 1) = Complex.normSq w + (1 + 2 * w.re) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [hnsq, add_div, div_self (Complex.normSq_pos.mpr hw).ne']

/-- Sign characterization comparing `‖1 + r / z‖` against `1` via `Re(z / r) + 1/2`. -/
theorem norm_one_add_div_sign {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    (1 ≤ ‖1 + (r : ℂ) / z‖ ↔ 0 ≤ (z / (r : ℂ)).re + 1 / 2) ∧
      (1 < ‖1 + (r : ℂ) / z‖ ↔ 0 < (z / (r : ℂ)).re + 1 / 2) ∧
      (‖1 + (r : ℂ) / z‖ ≤ 1 ↔ (z / (r : ℂ)).re + 1 / 2 ≤ 0) ∧
      (‖1 + (r : ℂ) / z‖ < 1 ↔ (z / (r : ℂ)).re + 1 / 2 < 0) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw : z / (r : ℂ) ≠ 0 := div_ne_zero hz hrC
  have hw_pos : 0 < ‖z / (r : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hsq := norm_one_add_div_sq hz hr
  have hnn : 0 ≤ ‖1 + (r : ℂ) / z‖ := norm_nonneg _
  have h1 : 1 ≤ ‖1 + (r : ℂ) / z‖ ↔ 0 ≤ (z / (r : ℂ)).re + 1 / 2 := by
    rw [← sq_le_sq₀ zero_le_one hnn, one_pow, hsq, le_add_iff_nonneg_right, div_nonneg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨by linarith, hw_pos.le⟩⟩
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · linarith
  have h2 : 1 < ‖1 + (r : ℂ) / z‖ ↔ 0 < (z / (r : ℂ)).re + 1 / 2 := by
    rw [← sq_lt_sq₀ zero_le_one hnn, one_pow, hsq, lt_add_iff_pos_right,
      div_pos_iff_of_pos_right hw_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨h1, h2, by rw [← not_lt, h2, not_lt], by rw [← not_le, h1, not_le]⟩

private lemma antitone_norm_partialProd {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0)
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * (-1 : ℝ)) :
    Antitone (fun m : ℕ ↦ ‖∏ n ∈ Finset.Icc 1 m, (1 + (b n : ℂ) / α n)‖) :=
  antitone_nat_of_succ_le fun m ↦ by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hbR : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast hb (m + 1) hm1
    have hre' : (α (m + 1) / ((b (m + 1) : ℝ) : ℂ)).re + 1 / 2 ≤ 0 := by
      have := hre (m + 1) hm1; simp only [Complex.ofReal_natCast]; linarith
    have hle1 : ‖1 + (b (m + 1) : ℂ) / α (m + 1)‖ ≤ 1 := by
      simpa [Complex.ofReal_natCast] using
        (norm_one_add_div_sign (hα_ne (m + 1) hm1) hbR).2.2.1.mpr hre'
    rw [Finset.prod_Icc_succ_top hm1, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hle1

private lemma monotone_norm_partialProd {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0)
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * (1 : ℝ)) :
    Monotone (fun m : ℕ ↦ ‖∏ n ∈ Finset.Icc 1 m, (1 + (b n : ℂ) / α n)‖) :=
  monotone_nat_of_le_succ fun m ↦ by
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hbR : (0 : ℝ) < (b (m + 1) : ℝ) := by exact_mod_cast hb (m + 1) hm1
    have hre' : 0 ≤ (α (m + 1) / ((b (m + 1) : ℝ) : ℂ)).re + 1 / 2 := by
      have := hre (m + 1) hm1; simp only [Complex.ofReal_natCast]; linarith
    have hge1 : 1 ≤ ‖1 + (b (m + 1) : ℂ) / α (m + 1)‖ := by
      simpa [Complex.ofReal_natCast] using
        (norm_one_add_div_sign (hα_ne (m + 1) hm1) hbR).1.mpr hre'
    rw [Finset.prod_Icc_succ_top hm1, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hge1

private lemma tendsto_norm_partialProd {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hmult : Multipliable (fun k : ℕ ↦ 1 + (b (k + 1) : ℂ) / α (k + 1))) :
    Tendsto (fun m : ℕ ↦ ‖∏ n ∈ Finset.Icc 1 m, (1 + (b n : ℂ) / α n)‖) atTop
      (𝓝 ‖∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))‖) := by
  have hfun : (fun m : ℕ ↦ ‖∏ n ∈ Finset.Icc 1 m, (1 + (b n : ℂ) / α n)‖) =
      fun m : ℕ ↦ ‖∏ k ∈ Finset.range m, (1 + (b (k + 1) : ℂ) / α (k + 1))‖ := by
    funext m; rw [prod_Icc_one_eq_prod_range]
  rw [hfun]
  exact hmult.hasProd.tendsto_prod_nat.norm

private lemma norm_partialProd_le_max_one_tprod {e : ℝ} (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0)
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hmult : Multipliable (fun k : ℕ ↦ 1 + (b (k + 1) : ℂ) / α (k + 1))) (N : ℕ) :
    ‖∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)‖ ≤
      max 1 ‖∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))‖ := by
  rcases he with rfl | rfl
  · calc ‖∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)‖
        ≤ ‖∏ n ∈ Finset.Icc 1 0, (1 + (b n : ℂ) / α n)‖ :=
          antitone_norm_partialProd hb hα_ne hre (Nat.zero_le N)
      _ = 1 := by simp
      _ ≤ max 1 _ := le_max_left _ _
  · have hle := ge_of_tendsto (tendsto_norm_partialProd hmult)
      (eventually_atTop.mpr ⟨N, fun _ hm ↦ monotone_norm_partialProd hb hα_ne hre hm⟩)
    exact hle.trans (le_max_right _ _)

private lemma ne_neg_of_sign {e : ℝ} (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n)
    (hne_neg : e = -1 → ∀ n, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (n : ℕ) (hn : 1 ≤ n) : α n ≠ -(b n : ℂ) := by
  rcases he with rfl | rfl
  · exact hne_neg rfl n hn
  · intro heq
    have hb_ne : (b n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb n hn))
    have h1 := hre n hn
    rw [heq, neg_div, div_self hb_ne] at h1
    norm_num at h1

/-- Under the non-vanishing hypothesis `α_n ≠ -b_n` (when `e = -1`) and the signed real-part
hypothesis (strict infinitely often), every partial product `x_N` differs from the infinite
product `x`. -/
theorem partialProd_ne_tprod {e : ℝ} (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0)
    (hne_neg : e = -1 → ∀ n, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hre_io : ∀ M : ℕ, ∃ n, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hmult : Multipliable (fun k : ℕ ↦ 1 + (b (k + 1) : ℂ) / α (k + 1))) (N : ℕ) :
    (∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)) ≠
      ∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1)) := by
  let xN : ℕ → ℂ := fun m ↦ ∏ n ∈ Finset.Icc 1 m, (1 + (b n : ℂ) / α n)
  have hxN_pos (m : ℕ) : 0 < ‖xN m‖ := norm_pos_iff.mpr <|
    Finset.prod_ne_zero_iff.mpr fun n hn ↦
      one_add_div_ne_zero (hα_ne n (Finset.mem_Icc.mp hn).1)
        (ne_neg_of_sign he hb hne_neg hre n (Finset.mem_Icc.mp hn).1)
  have hstep_eq (m : ℕ) (hm1 : 1 ≤ m) :
      ‖xN m‖ = ‖xN (m - 1)‖ * ‖1 + (b m : ℂ) / α m‖ := by
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    dsimp only [xN]
    conv_lhs => rw [← hm_eq, Finset.prod_Icc_succ_top (by omega)]
    rw [hm_eq, norm_mul]
  intro heq
  have hnorm_eq : ‖xN N‖ = ‖∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))‖ := congrArg norm heq
  obtain ⟨m, hmN, hm1, hm_pos⟩ := hre_io (N + 1)
  have hbR : (0 : ℝ) < (b m : ℝ) := by exact_mod_cast hb m hm1
  rcases he with rfl | rfl
  · have hanti := antitone_norm_partialProd hb hα_ne hre
    have hlt1 : ‖1 + (b m : ℂ) / α m‖ < 1 := by
      have hre' : (α m / ((b m : ℝ) : ℂ)).re + 1 / 2 < 0 := by
        simp only [Complex.ofReal_natCast]; linarith
      simpa [Complex.ofReal_natCast] using
        (norm_one_add_div_sign (hα_ne m hm1) hbR).2.2.2.mpr hre'
    have hstep : ‖xN m‖ < ‖xN (m - 1)‖ := by
      rw [hstep_eq m hm1]; exact mul_lt_of_lt_one_right (hxN_pos (m - 1)) hlt1
    have hlim_le := le_of_tendsto (tendsto_norm_partialProd hmult)
      (eventually_atTop.mpr ⟨m, fun _ hk ↦ hanti hk⟩)
    have hleN : ‖xN (m - 1)‖ ≤ ‖xN N‖ := hanti (by omega)
    linarith
  · have hmono := monotone_norm_partialProd hb hα_ne hre
    have hgt1 : 1 < ‖1 + (b m : ℂ) / α m‖ := by
      have hre' : 0 < (α m / ((b m : ℝ) : ℂ)).re + 1 / 2 := by
        simp only [Complex.ofReal_natCast]; linarith
      simpa [Complex.ofReal_natCast] using
        (norm_one_add_div_sign (hα_ne m hm1) hbR).2.1.mpr hre'
    have hstep : ‖xN (m - 1)‖ < ‖xN m‖ := by
      rw [hstep_eq m hm1]; exact lt_mul_of_one_lt_right (hxN_pos (m - 1)) hgt1
    have hle_lim := ge_of_tendsto (tendsto_norm_partialProd hmult)
      (eventually_atTop.mpr ⟨m, fun _ hk ↦ hmono hk⟩)
    have hNle : ‖xN N‖ ≤ ‖xN (m - 1)‖ := hmono (by omega)
    linarith

/-! ### Tail upper bound on `‖x - x_N‖` -/

/-- Upper bound `‖x - x_N‖ ≤ max 1 ‖x‖ * ∑_{k=0}^∞ ‖b_{N+k+1} / α_{N+k+1}‖`, obtained from
`norm_one_sub_tprod_one_add_le` and monotonicity of the partial-product norms. -/
theorem norm_sub_partialProd_le {e : ℝ} (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0)
    (hne_neg : e = -1 → ∀ n, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hsum : Summable (fun k : ℕ ↦ ‖(b (k + 1) : ℂ) / α (k + 1)‖)) (N : ℕ) :
    ‖(∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) -
        (∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n))‖ ≤
      max 1 ‖∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))‖ *
        ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖ := by
  have hmult : Multipliable (fun k : ℕ ↦ 1 + (b (k + 1) : ℂ) / α (k + 1)) :=
    Complex.multipliable_one_add_of_summable hsum.of_norm
  set x : ℂ := ∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))
  set xN : ℂ := ∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)
  let tail : ℕ → ℂ := fun j ↦ (b (N + j) : ℂ) / α (N + j)
  have htail_sum : Summable (fun k : ℕ ↦ ‖tail (k + 1)‖) := by
    simpa [tail, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff N).mpr hsum
  have htail_mult : Multipliable (fun k : ℕ ↦ 1 + tail (k + 1)) :=
    Complex.multipliable_one_add_of_summable htail_sum.of_norm
  have hsplit : xN * (∏' k : ℕ, (1 + tail (k + 1))) = x := by
    have hshift : Multipliable (fun k : ℕ ↦ 1 + (b (N + k + 1) : ℂ) / α (N + k + 1)) := by
      simpa [tail, Nat.add_assoc] using htail_mult
    simpa [x, xN, tail, prod_Icc_one_eq_prod_range, Nat.add_assoc] using
      prod_mul_tprod_nat_add hmult N hshift
  have hxN_pos : 0 < ‖xN‖ := norm_pos_iff.mpr <|
    Finset.prod_ne_zero_iff.mpr fun n hn ↦
      one_add_div_ne_zero (hα_ne n (Finset.mem_Icc.mp hn).1)
        (ne_neg_of_sign he hb hne_neg hre n (Finset.mem_Icc.mp hn).1)
  obtain ⟨-, -, htail_le⟩ := norm_one_sub_tprod_one_add_le htail_sum
  set S : Set ℝ := (fun K : ℕ ↦ ∏ j ∈ Finset.Icc 1 (K - 1), ‖1 + tail j‖) '' Set.Ici 1
  have hCsup : sSup S ≤ max 1 ‖x‖ / ‖xN‖ := by
    refine csSup_le ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨K, _, rfl⟩
    dsimp only
    rw [le_div_iff₀ hxN_pos, mul_comm]
    have hprod_eq : ‖xN‖ * ∏ j ∈ Finset.Icc 1 (K - 1), ‖1 + tail j‖ =
        ‖∏ n ∈ Finset.Icc 1 (N + (K - 1)), (1 + (b n : ℂ) / α n)‖ := by
      rw [← norm_prod, ← norm_mul]
      exact congrArg norm (prod_Icc_add (fun n ↦ 1 + (b n : ℂ) / α n) N (K - 1))
    rw [hprod_eq]
    exact norm_partialProd_le_max_one_tprod he hb hα_ne hre hmult (N + (K - 1))
  have hmul_sup : ‖xN‖ * sSup S ≤ max 1 ‖x‖ :=
    (mul_le_mul_of_nonneg_left hCsup hxN_pos.le).trans_eq (mul_div_cancel₀ _ hxN_pos.ne')
  have hdiff : ‖x - xN‖ = ‖xN‖ * ‖1 - ∏' k : ℕ, (1 + tail (k + 1))‖ := by
    rw [← hsplit, show xN * (∏' k : ℕ, (1 + tail (k + 1))) - xN =
        -(xN * (1 - ∏' k : ℕ, (1 + tail (k + 1)))) by ring, norm_neg, norm_mul]
  calc ‖x - xN‖
      = ‖xN‖ * ‖1 - ∏' k : ℕ, (1 + tail (k + 1))‖ := hdiff
    _ ≤ ‖xN‖ * (sSup S * ∑' k : ℕ, ‖tail (k + 1)‖) :=
        mul_le_mul_of_nonneg_left htail_le hxN_pos.le
    _ = (‖xN‖ * sSup S) * ∑' k : ℕ, ‖tail (k + 1)‖ := by ring
    _ ≤ max 1 ‖x‖ * ∑' k : ℕ, ‖tail (k + 1)‖ :=
        mul_le_mul_of_nonneg_right hmul_sup (tsum_nonneg fun _ ↦ norm_nonneg _)
    _ = max 1 ‖x‖ * ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖ := by
        simp only [tail, Nat.add_assoc]

/-! ### Liouville–Mignotte lower bound on `‖x - x_N‖` -/

/-- Under the hypotheses of Lemma 15 and `algDeg K x ≤ D`, for all sufficiently large `N`,
`(2 ^ (2 N (log₂ ‖α_N‖)^a) ∏_{n=1}^N ‖α_n‖) ^ (-D D_N) ≤ ‖x - x_N‖`. -/
theorem norm_sub_partialProd_ge {D : ℕ} {ε a e : ℝ}
    (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_int : ∀ n, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0) (hne_neg : e = -1 → ∀ n, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hre_io : ∀ M : ℕ, ∃ n, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hdeg : algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((2 : ℝ) ^ (2 * (N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (-((D * seqAbsDeg α N : ℕ) : ℝ)) ≤
        ‖(∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) -
          (∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n))‖ := by
  set x : ℂ := ∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))
  have ⟨_, hmult⟩ := summable_norm_div_of_thm1_hyp hε ha1 hα_int hhouse hgrow
  have hα_alg : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n) := fun n hn ↦
    ((hα_int n hn).tower_top (A := ℚ)).isAlgebraic
  rw [← iSup_seqTower_eq_adjoin α] at hdeg
  obtain ⟨N_deg, hN_deg1, hdeg_N⟩ := exists_algDeg_le_of_iSup_le (seqTower_mono α) hdeg
  obtain ⟨n₀, -, hgrow⟩ := hgrow
  set n₁ : ℕ := max n₀ 2
  have hge1_tail (n : ℕ) (hn : n₁ ≤ n) : 1 ≤ ‖α n‖ := by
    have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n₁).trans hn
    have hnpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1R (by linarith : 1 ≤ 1 + ε)
    exact hn1R.trans (hnpow.trans (hgrow n hn_n₀).le)
  set C_pref : ℝ := ∏ n ∈ Finset.Ico 1 n₁, max 1 ((2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
  have hC_pref_ge1 : 1 ≤ C_pref := Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  set Cx : ℝ := 4 * absMulHeight₁ x * C_pref
  have hCx_pos : 0 < Cx := by have := one_le_absMulHeight₁ x; positivity
  set M_log : ℕ := Nat.ceil (Real.logb 2 Cx)
  set M_pow : ℕ := Nat.ceil ((2 : ℝ) ^ ((2 : ℝ) ^ (1 / a))) + 1
  set N₀ : ℕ := max (max N_deg n₁) (max M_log M_pow)
  have hN₀1 : 1 ≤ N₀ := hN_deg1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀1.trans hN
  have hN_deg : N_deg ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_n₁ : n₁ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_n₀ : n₀ ≤ N := (le_max_left _ _).trans hN_n₁
  have hN_Mlog : M_log ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Mpow : M_pow ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  set xN : ℂ := ∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)
  have hfin : FiniteDimensional ℚ (seqTower α N) := finiteDimensional_seqTower hα_alg N
  have hxN_mem : xN ∈ seqTower α N := prod_one_add_div_mem_seqTower α b N
  obtain ⟨hx_alg, hsub_alg, hmin_deg⟩ :=
    isAlgebraic_sub_and_natDegree_minpoly_le hxN_mem (hdeg_N N hN_deg)
  rw [finrank_seqTower_eq_seqAbsDeg hα_alg N, mul_comm] at hmin_deg
  have hxN_alg : IsAlgebraic ℚ xN :=
    IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨xN, hxN_mem⟩ : seqTower α N))
  have hsub_ne : x - xN ≠ 0 :=
    sub_ne_zero.mpr (partialProd_ne_tprod he hb hα_ne hne_neg hre hre_io hmult N).symm
  have hliouv : (2 * absMulHeight₁ (x - xN)) ^ (-((D * seqAbsDeg α N : ℕ) : ℝ)) ≤ ‖x - xN‖ := by
    have hbase1 : 1 ≤ 2 * absMulHeight₁ (x - xN) := by
      have := one_le_absMulHeight₁ (x - xN); linarith
    have hexp_le : -((D * seqAbsDeg α N : ℕ) : ℝ) ≤ -((minpoly ℚ (x - xN)).natDegree : ℝ) :=
      neg_le_neg (by exact_mod_cast hmin_deg)
    exact (Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le).trans
      (norm_ge_two_mul_absMulHeight₁_rpow hsub_alg hsub_ne)
  have hdiv_alg (n : ℕ) (hn1 : 1 ≤ n) : IsAlgebraic ℚ ((b n : ℂ) / α n) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_natCast (R := ℚ) (b n)).mul (hα_alg n hn1).inv
  have hfac_height (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      absMulHeight₁ (1 + (b n : ℂ) / α n) ≤
        2 * (‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a)) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    calc absMulHeight₁ (1 + (b n : ℂ) / α n)
        ≤ 2 * absMulHeight₁ (1 : ℂ) * absMulHeight₁ ((b n : ℂ) / α n) :=
          absMulHeight₁_add_le (isAlgebraic_one (R := ℚ)) (hdiv_alg n hn1)
      _ = 2 * absMulHeight₁ ((b n : ℂ) / α n) := by rw [absMulHeight₁_one, mul_one]
      _ ≤ 2 * (absMulHeight₁ (b n : ℂ) * absMulHeight₁ (α n)) :=
          mul_le_mul_of_nonneg_left
            (absMulHeight₁_div_le (isAlgebraic_natCast (R := ℚ) (b n)) (hα_alg n hn1)) zero_le_two
      _ = 2 * ((b n : ℝ) * absMulHeight₁ (α n)) := by
          rw [absMulHeight₁_natCast_eq (b n) (hb n hn1)]
      _ ≤ 2 * ((b n : ℝ) * TauCeti.house (α n)) := by
          gcongr; exact absMulHeight₁_le_house_of_isIntegral (hα_int n hn1) (hα_ne n hn1)
      _ = 2 * (TauCeti.house (α n) * (b n : ℝ)) := by ring
      _ ≤ 2 * (‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a)) :=
          mul_le_mul_of_nonneg_left (hhouse n hn1) zero_le_two
  have hheight_xN : absMulHeight₁ xN ≤
      C_pref * (2 : ℝ) ^ N * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
        ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by
    have hfac_alg : ∀ n ∈ Finset.Icc 1 N, IsAlgebraic ℚ (1 + (b n : ℂ) / α n) := fun n hn ↦
      (isAlgebraic_one (R := ℚ)).add (hdiv_alg n (Finset.mem_Icc.mp hn).1)
    have hprod_le : ∏ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a) ≤
        C_pref * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) := by
      have hsplit_Icc : Finset.Icc 1 N = Finset.Ico 1 n₁ ∪ Finset.Icc n₁ N := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 n₁) (Finset.Icc n₁ N) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_Ico] at hj1; rw [Finset.mem_Icc] at hj2; omega
      rw [hsplit_Icc, Finset.prod_union hdisj]
      have hp1 : ∏ n ∈ Finset.Ico 1 n₁, (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a) ≤ C_pref :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun n _ ↦ le_max_right 1 _
      have hp2 : ∏ n ∈ Finset.Icc n₁ N, (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a) ≤
          (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) := by
        calc ∏ n ∈ Finset.Icc n₁ N, (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a)
            ≤ ∏ _n ∈ Finset.Icc n₁ N, (2 : ℝ) ^ ((Real.logb 2 ‖α N‖) ^ a) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun n hn ↦ ?_
              obtain ⟨hnn₁, hnN⟩ := Finset.mem_Icc.mp hn
              have hn1 : 1 ≤ n := (by omega : 1 ≤ n₁).trans hnn₁
              have hge1_n := hge1_tail n hnn₁
              exact Real.rpow_le_rpow_of_exponent_le one_le_two <|
                Real.rpow_le_rpow (Real.logb_nonneg one_lt_two hge1_n)
                  (Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le hge1_n)
                    (mono_from_step hmono hn1 hnN)) ha0.le
          _ = ((2 : ℝ) ^ ((Real.logb 2 ‖α N‖) ^ a)) ^ (Finset.Icc n₁ N).card := by simp
          _ ≤ ((2 : ℝ) ^ ((Real.logb 2 ‖α N‖) ^ a)) ^ N := by
              refine pow_le_pow_right₀ ?_ ?_
              · exact Real.one_le_rpow one_le_two
                  (Real.rpow_nonneg (Real.logb_nonneg one_lt_two (hge1_tail N hN_n₁)) _)
              · rw [Nat.card_Icc]; omega
          _ = (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      exact mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    calc absMulHeight₁ xN
        ≤ ∏ n ∈ Finset.Icc 1 N, absMulHeight₁ (1 + (b n : ℂ) / α n) :=
          absMulHeight₁_prod_Icc_le N hfac_alg
      _ ≤ ∏ n ∈ Finset.Icc 1 N, (2 * (‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (one_le_absMulHeight₁ _)) hfac_height
      _ = (2 : ℝ) ^ N * ((∏ n ∈ Finset.Icc 1 N, ‖α n‖) *
            ∏ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a)) := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (2 : ℝ) ^ N * ((∏ n ∈ Finset.Icc 1 N, ‖α n‖) *
            (C_pref * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a))) := by gcongr
      _ = C_pref * (2 : ℝ) ^ N * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by ring
  have hCx_bound : Cx * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) := by
    have hlog_Cx : Real.logb 2 Cx ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_Mlog)
    have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hαN_ge : (2 : ℝ) ^ ((2 : ℝ) ^ (1 / a)) ≤ ‖α N‖ := by
      have hceil_nat : Nat.ceil ((2 : ℝ) ^ ((2 : ℝ) ^ (1 / a))) ≤ N :=
        (Nat.le_succ _).trans hN_Mpow
      have hceil : (2 : ℝ) ^ ((2 : ℝ) ^ (1 / a)) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
      have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith : 1 ≤ 1 + ε)
      exact (hceil.trans hN_pow).trans (hgrow N hN_n₀).le
    have hlogN_ge : (2 : ℝ) ^ (1 / a) ≤ Real.logb 2 ‖α N‖ := by
      have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hαN_ge
      rwa [Real.logb_rpow zero_lt_two (by norm_num)] at h
    have hlogN_pow : (2 : ℝ) ≤ (Real.logb 2 ‖α N‖) ^ a := by
      have h := Real.rpow_le_rpow (by positivity) hlogN_ge ha0.le
      rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel ha0.ne', Real.rpow_one] at h
    calc Cx * (2 : ℝ) ^ N
        = (2 : ℝ) ^ (Real.logb 2 Cx) * (2 : ℝ) ^ (N : ℝ) := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hCx_pos, Real.rpow_natCast]
      _ = (2 : ℝ) ^ (Real.logb 2 Cx + (N : ℝ)) := (Real.rpow_add zero_lt_two _ _).symm
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  have h2H_le : 2 * absMulHeight₁ (x - xN) ≤
      (2 : ℝ) ^ (2 * (N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) * ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by
    calc 2 * absMulHeight₁ (x - xN)
        ≤ 2 * (2 * absMulHeight₁ x * absMulHeight₁ xN) :=
          mul_le_mul_of_nonneg_left (absMulHeight₁_sub_le hx_alg hxN_alg) zero_le_two
      _ ≤ 2 * (2 * absMulHeight₁ x *
            (C_pref * (2 : ℝ) ^ N * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
              ∏ n ∈ Finset.Icc 1 N, ‖α n‖)) := by
          have := one_le_absMulHeight₁ x
          gcongr
      _ = (Cx * (2 : ℝ) ^ N) * (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by dsimp only [Cx]; ring
      _ ≤ (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
            (2 : ℝ) ^ ((N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by gcongr
      _ = (2 : ℝ) ^ (2 * (N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖ := by
          rw [← Real.rpow_add zero_lt_two]; congr 2; ring
  have h2H_pos : 0 < 2 * absMulHeight₁ (x - xN) := by
    have := one_le_absMulHeight₁ (x - xN); positivity
  exact (Real.rpow_le_rpow_of_nonpos h2H_pos h2H_le
    (neg_nonpos.mpr (Nat.cast_nonneg (D * seqAbsDeg α N)))).trans hliouv

/-! ### Main lower bound divergence (`lem:lower bound 1`) -/

/-- **Lemma 15 (`lem:lower bound 1`)**: Under the standing hypotheses of Theorem 1 (without the
final root-divergence assumption) together with `α_n ≠ 0` and the conditional non-vanishing factor
guard `e = -1 → ∀ n ≥ 1, α_n ≠ -b_n`, if the infinite product `∏_{n=1}^∞ (1 + b_n / α_n)` has
degree at most `D` over `ℚ(α_1, α_2, …)`, then
`(2 ^ (N^2 * (log₂ ‖α_N‖)^a) * ∏_{n=1}^N ‖α_n‖) ^ (D * D_N) * ∑_{n > N} ‖b_n / α_n‖ → ∞`. -/
theorem lemma_lower_bound_1 {D : ℕ} {ε a e : ℝ}
    (hD : 1 ≤ D) (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n, 1 ≤ n → 1 ≤ b n) (hα_int : ∀ n, 1 ≤ n → IsIntegral ℤ (α n))
    (hhouse : ∀ n, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hα_ne : ∀ n, 1 ≤ n → α n ≠ 0) (hne_neg : e = -1 → ∀ n, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hre : ∀ n, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hre_io : ∀ M : ℕ, ∃ n, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hdeg : algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞)) :
    Tendsto
      (fun N : ℕ ↦
        ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) *
            ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
          ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖)
      atTop atTop := by
  have ⟨hsum, _⟩ := summable_norm_div_of_thm1_hyp hε ha1 hα_int hhouse hgrow
  have hα_alg : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n) := fun n hn ↦
    ((hα_int n hn).tower_top (A := ℚ)).isAlgebraic
  obtain ⟨N₀, _, hlower⟩ :=
    norm_sub_partialProd_ge hε ha0 ha1 he hb hα_int hhouse hmono hgrow hα_ne hne_neg hre hre_io
      hdeg
  obtain ⟨n₀, -, hgrow⟩ := hgrow
  set M : ℝ := max 1 ‖∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))‖
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const hM_pos)
  refine eventually_atTop.mpr ⟨max (max N₀ n₀) 3, fun N hN ↦ ?_⟩
  have hN_N₀ : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_n₀ : n₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hcomb := (hlower N hN_N₀).trans (norm_sub_partialProd_le he hb hα_ne hne_neg hre hsum N)
  set P : ℝ := ∏ n ∈ Finset.Icc 1 N, ‖α n‖
  have hP_pos : 0 < P :=
    Finset.prod_pos fun n hn ↦ norm_pos_iff.mpr (hα_ne n (Finset.mem_Icc.mp hn).1)
  set A : ℝ := (2 : ℝ) ^ (2 * (N : ℝ) * (Real.logb 2 ‖α N‖) ^ a) * P
  set B : ℝ := (2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ a) * P
  set E : ℕ := D * seqAbsDeg α N
  set T : ℝ := ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖
  have hA_pos : 0 < A := by positivity
  have hE1 : 1 ≤ E := Nat.mul_pos hD (one_le_seqAbsDeg hα_alg N)
  have hT_ge : (A ^ E)⁻¹ / M ≤ T := by
    rw [Real.rpow_neg hA_pos.le, Real.rpow_natCast] at hcomb
    exact (div_le_iff₀' hM_pos).mpr hcomb
  have hBA : B / A = (2 : ℝ) ^ (((N : ℝ) ^ 2 - 2 * (N : ℝ)) * (Real.logb 2 ‖α N‖) ^ a) := by
    dsimp only [A, B]
    rw [mul_div_mul_right _ _ hP_pos.ne', ← Real.rpow_sub zero_lt_two]
    congr 1; ring
  have h2_le_norm : (2 : ℝ) ≤ ‖α N‖ := by
    have hNR2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
        (by linarith : 1 ≤ 1 + ε)
    exact (hNR2.trans hN_le).trans (hgrow N hN_n₀).le
  have hlog_ge1 : 1 ≤ (Real.logb 2 ‖α N‖) ^ a := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 ‖α N‖ := by
      have h := Real.logb_le_logb_of_le one_lt_two zero_lt_two h2_le_norm
      rwa [Real.logb_self_eq_one one_lt_two] at h
    exact Real.one_le_rpow h1 ha0.le
  have hexp_ge : (N : ℝ) ≤ ((N : ℝ) ^ 2 - 2 * (N : ℝ)) * (Real.logb 2 ‖α N‖) ^ a := by
    have hNR3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((N : ℝ) ^ 2 - 2 * (N : ℝ)) * (Real.logb 2 ‖α N‖) ^ a :=
        mul_le_mul (by nlinarith) hlog_ge1 zero_le_one (by nlinarith)
  have hpow_ge : (2 : ℝ) ^ N ≤ (B / A) ^ E := by
    rw [hBA, ← Real.rpow_natCast _ E, ← Real.rpow_mul zero_le_two]
    have hER1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1
    rw [← Real.rpow_natCast 2 N]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (((N : ℝ) ^ 2 - 2 * (N : ℝ)) * (Real.logb 2 ‖α N‖) ^ a) * (E : ℝ) :=
        mul_le_mul hexp_ge hER1 zero_le_one ((Nat.cast_nonneg N).trans hexp_ge)
  calc (2 : ℝ) ^ N / M
      ≤ (B / A) ^ E / M := div_le_div_of_nonneg_right hpow_ge hM_pos.le
    _ = B ^ E * ((A ^ E)⁻¹ / M) := by rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ B ^ E * T := mul_le_mul_of_nonneg_left hT_ge (by positivity)

end Papers.arxiv_2502_03154
