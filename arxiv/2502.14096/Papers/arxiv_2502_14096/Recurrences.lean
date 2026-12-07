module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Iteration Recurrence Bounds for `CAMOO` and `PAMOO` (`arXiv:2502.14096v2`)

Convergence rate bounds for the nonlinear rational recurrences governing `CAMOO` and `PAMOO`
in exact AMOO and approximate `ε`-AAMOO, together with a reusable two-regime squared-contraction
theorem invoked by the exact and approximate convergence proofs.

## Main declarations

* `Papers.arxiv_2502_14096.exact_iteration_bound`: two-regime bound for nonnegative sequences
  satisfying `r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k))`.
* `Papers.arxiv_2502_14096.epsilon_app_iteration_bound`: two-regime bound for nonnegative
  sequences satisfying `r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k)) + α₃ + α₄ * r k`.
* `Papers.arxiv_2502_14096.two_regime_sq_iteration_bound`: general two-regime squared-contraction
  bound from explicit incremental decrease (`R < r j → r (j + 1) ≤ r j - δ`) and linear-regime
  invariants (`r j ≤ R → r (j + 1) ≤ R ∧ r (j + 1) ^ 2 ≤ ρ * r j ^ 2 + c`).

## Source correspondence

Read against `appendix.tex` (`arXiv:2502.14096v2`):

* `\label{lemma:exact_iteration_bound}`: `exact_iteration_bound`.
* `\label{lemma:epsilon_app_iteration_bound}`: `epsilon_app_iteration_bound`.

## Formalization Notes

In `appendix.tex` line 289, the exponent in the
`k ≥ k₀` branch is printed as `(k' - k) / 2` with an unbound symbol `k'` copied from the proof
on line 784; `epsilon_app_iteration_bound` uses the intended exponent `(k - k₀) / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2502_14096

/-! ### Private algebraic and geometric helpers -/

private lemma rpow_half_pow_eq {base : ℝ} (hbase : 0 ≤ base) (m : ℕ) :
    (Real.sqrt base) ^ m = base ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  ring_nf

private lemma le_ceil_toNat (x : ℝ) : x ≤ (Int.toNat ⌈x⌉ : ℝ) :=
  (Int.le_ceil x).trans (by exact_mod_cast Int.self_le_toNat ⌈x⌉)

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]

private lemma linear_recurrence_bound {u : ℕ → ℝ} {ρ c : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hc_nonneg : 0 ≤ c)
    (hstep : ∀ t, u (t + 1) ≤ ρ * u t + c) (t : ℕ) :
    u t ≤ u 0 * ρ ^ t + c / (1 - ρ) := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hgeom : ∀ k : ℕ, u k ≤ u 0 * ρ ^ k + c * ∑ j ∈ Finset.range k, ρ ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsum_eq : ρ * (c * ∑ j ∈ Finset.range k, ρ ^ j) =
          c * ∑ j ∈ Finset.range k, ρ ^ (j + 1) := by
        calc ρ * (c * ∑ j ∈ Finset.range k, ρ ^ j)
            = c * (ρ * ∑ j ∈ Finset.range k, ρ ^ j) := by ring
          _ = c * ∑ j ∈ Finset.range k, ρ * ρ ^ j := by rw [Finset.mul_sum]
          _ = c * ∑ j ∈ Finset.range k, ρ ^ (j + 1) := by simp_rw [← pow_succ']
      calc u (k + 1)
          ≤ ρ * u k + c := hstep k
        _ ≤ ρ * (u 0 * ρ ^ k + c * ∑ j ∈ Finset.range k, ρ ^ j) + c := by gcongr
        _ = u 0 * ρ ^ (k + 1) + c * ((∑ j ∈ Finset.range k, ρ ^ (j + 1)) + 1) := by
            rw [mul_add, hsum_eq]; ring
        _ = u 0 * ρ ^ (k + 1) + c * ∑ j ∈ Finset.range (k + 1), ρ ^ j := by
            rw [Finset.sum_range_succ', pow_zero]
  have hsum : ∑ j ∈ Finset.range t, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    have hge : ∑ j ∈ Finset.range t, ρ ^ j = (1 - ρ ^ t) / (1 - ρ) := by
      rw [geom_sum_eq hρ_lt.ne]
      field_simp [sub_ne_zero.mpr hρ_lt.ne, sub_ne_zero.mpr hρ_lt.ne']
      ring
    have hle1 : (1 - ρ ^ t) / (1 - ρ) ≤ 1 / (1 - ρ) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_pos.le t)) h1ρ_pos.le
    simpa [hge, one_div] using hle1
  calc u t
      ≤ u 0 * ρ ^ t + c * ∑ j ∈ Finset.range t, ρ ^ j := hgeom t
    _ ≤ u 0 * ρ ^ t + c * (1 - ρ)⁻¹ := by gcongr
    _ = u 0 * ρ ^ t + c / (1 - ρ) := by rw [div_eq_mul_inv]

/-! ### 1. Reusable two-regime squared-contraction bound -/

/-- Two-regime bound for nonnegative sequences `r` that decrease linearly by `δ > 0` whenever
`R < r j`, remain below `R` once `r j ≤ R`, and contract in squared norm via
`r (j + 1) ^ 2 ≤ ρ * r j ^ 2 + c` on `r j ≤ R`. -/
theorem two_regime_sq_iteration_bound {r : ℕ → ℝ} {R δ ρ c : ℝ}
    (h_nonneg : ∀ k, 0 ≤ r k) (hδ_pos : 0 < δ) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hc_nonneg : 0 ≤ c)
    (h_inc : ∀ j, R < r j → r (j + 1) ≤ r j - δ)
    (h_lin : ∀ j, r j ≤ R → r (j + 1) ≤ R ∧ r (j + 1) ^ 2 ≤ ρ * r j ^ 2 + c) (k : ℕ) :
    let k₀ : ℕ := Int.toNat ⌈(r 0 - R) / δ⌉
    if k₀ ≤ k then
      r k ≤ r k₀ * ρ ^ (((k - k₀ : ℕ) : ℝ) / 2) + Real.sqrt (c / (1 - ρ))
    else
      r k ≤ r 0 - δ * k := by
  intro k₀
  have h_dich : ∀ n : ℕ, r n ≤ R ∨ r n ≤ r 0 - δ * n := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp)
    | succ n ih =>
      rcases ih with hn_le | hn_inc
      · exact Or.inl (h_lin n hn_le).1
      · by_cases hn : r n ≤ R
        · exact Or.inl (h_lin n hn).1
        · exact Or.inr (by push_cast; linarith [h_inc n (not_le.mp hn)])
  have hk₀_le : r k₀ ≤ R := by
    rcases h_dich k₀ with hk0 | hk0_inc
    · exact hk0
    · have hceil : (r 0 - R) / δ ≤ (k₀ : ℝ) := le_ceil_toNat _
      have hmul : r 0 - R ≤ δ * k₀ := by
        rwa [div_le_iff₀ hδ_pos, mul_comm (k₀ : ℝ) δ] at hceil
      linarith
  split_ifs with hk
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h_step : ∀ j : ℕ, r (k₀ + j) ≤ R := fun j ↦ by
      induction j with
      | zero => simpa using hk₀_le
      | succ j ihj =>
        rw [show k₀ + (j + 1) = k₀ + j + 1 by ring]
        exact (h_lin _ ihj).1
    have h_quad : ∀ j : ℕ, r (k₀ + j + 1) ^ 2 ≤ ρ * r (k₀ + j) ^ 2 + c :=
      fun j ↦ (h_lin _ (h_step j)).2
    have h_geom := linear_recurrence_bound (u := fun j ↦ r (k₀ + j) ^ 2)
      hρ_pos hρ_lt hc_nonneg h_quad t
    simp only [add_zero] at h_geom
    have h_pow_eq : r k₀ ^ 2 * ρ ^ t = (r k₀ * (Real.sqrt ρ) ^ t) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hρ_pos.le]
    have h_geom' : r (k₀ + t) ^ 2 ≤ (r k₀ * (Real.sqrt ρ) ^ t) ^ 2 + c / (1 - ρ) := by
      linarith
    have h_sqrt := Real.sqrt_le_sqrt h_geom'
    rw [Real.sqrt_sq (h_nonneg _)] at h_sqrt
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have h_add := h_sqrt.trans
      (sqrt_add_le_add_sqrt (sq_nonneg _) (div_nonneg hc_nonneg h1ρ_pos.le))
    rw [Real.sqrt_sq (mul_nonneg (h_nonneg k₀) (pow_nonneg (Real.sqrt_nonneg _) t))] at h_add
    have hrp := rpow_half_pow_eq hρ_pos.le t
    rw [Nat.add_sub_cancel_left k₀ t]
    rwa [← hrp]
  · have hk_lt : (k : ℝ) < (r 0 - R) / δ := by
      by_contra hge
      push Not at hge
      exact hk (Int.toNat_le.mpr (Int.ceil_le.mpr (by simpa using hge)))
    have hmul : δ * k < r 0 - R := by
      rwa [lt_div_iff₀ hδ_pos, mul_comm (k : ℝ) δ] at hk_lt
    rcases h_dich k with hk_le | hk_inc
    · linarith
    · exact hk_inc

/-! ### 2. Exact AMOO recurrence bound -/

/-- Recurrence bound for exact aligned multi-objective optimization: if `(r k)` is a nonnegative
real sequence satisfying `r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k))` with
`0 < α₁ < 2` and `0 < α₂`, then for `k₀ = Int.toNat ⌈4 * (r 0 * α₂ - 1) / α₁⌉`, `r k` decreases
linearly at rate `α₁ / (4 * α₂)` for `k < k₀` and contracts with factor
`(1 - α₁ / 2) ^ ((k - k₀) / 2)` for `k ≥ k₀`. -/
theorem exact_iteration_bound {r : ℕ → ℝ} {α₁ α₂ : ℝ}
    (h_nonneg : ∀ k, 0 ≤ r k) (h_α₁_pos : 0 < α₁) (h_α₁_lt : α₁ < 2) (h_α₂_pos : 0 < α₂)
    (h_rec : ∀ k, r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k))) (k : ℕ) :
    let k₀ : ℕ := Int.toNat ⌈4 * (r 0 * α₂ - 1) / α₁⌉
    if k₀ ≤ k then
      r k ≤ r k₀ * (1 - α₁ / 2) ^ (((k - k₀ : ℕ) : ℝ) / 2)
    else
      r k ≤ r 0 - (α₁ / (4 * α₂)) * k := by
  have h_inc : ∀ j, 1 / α₂ < r j → r (j + 1) ≤ r j - α₁ / (4 * α₂) := by
    intro j hj
    have h1lt : 1 < α₂ * r j := by rwa [div_lt_iff₀' h_α₂_pos] at hj
    have hden_pos : 0 < 1 + α₂ * r j := by linarith
    have hden_lt : 1 + α₂ * r j < 2 * (α₂ * r j) := by linarith
    have hfrac : α₁ * (r j ^ 2 / (2 * (α₂ * r j))) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by
      gcongr
    have hsimp : α₁ * (r j ^ 2 / (2 * (α₂ * r j))) = (α₁ / (2 * α₂)) * r j := by
      field_simp [h_α₂_pos.ne']
    have hsq1 : r (j + 1) ^ 2 ≤ r j ^ 2 - (α₁ / (2 * α₂)) * r j := by
      have hr := h_rec j
      linarith
    have hsq2 : r j ^ 2 - (α₁ / (2 * α₂)) * r j ≤ (r j - α₁ / (4 * α₂)) ^ 2 := by
      have hexp : (r j - α₁ / (4 * α₂)) ^ 2 =
          r j ^ 2 - (α₁ / (2 * α₂)) * r j + (α₁ / (4 * α₂)) ^ 2 := by ring
      have hsq : 0 ≤ (α₁ / (4 * α₂)) ^ 2 := sq_nonneg _
      linarith
    have hr_ge : α₁ / (4 * α₂) ≤ r j := by
      have hlt4 : α₁ / (4 * α₂) < 1 / α₂ := by
        rw [div_lt_div_iff₀ (by positivity) h_α₂_pos]
        nlinarith
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hr_ge) (hsq1.trans hsq2)
  have h_lin : ∀ j, r j ≤ 1 / α₂ → r (j + 1) ≤ 1 / α₂ ∧
      r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + 0 := by
    intro j hj
    have hle1 : α₂ * r j ≤ 1 := by rwa [le_div_iff₀' h_α₂_pos] at hj
    have hden_pos : 0 < 1 + α₂ * r j := by nlinarith [h_nonneg j]
    have hden_le : 1 + α₂ * r j ≤ 2 := by linarith
    have hfrac : α₁ * (r j ^ 2 / 2) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by gcongr
    have hquad : r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 := by linarith [h_rec j]
    have hstay_sq : r (j + 1) ^ 2 ≤ (1 / α₂) ^ 2 := by
      calc r (j + 1) ^ 2
          ≤ (1 - α₁ / 2) * r j ^ 2 := hquad
        _ ≤ 1 * (1 / α₂) ^ 2 := by
            have hsq : r j ^ 2 ≤ (1 / α₂) ^ 2 := pow_le_pow_left₀ (h_nonneg j) hj 2
            nlinarith [sq_nonneg (r j)]
        _ = (1 / α₂) ^ 2 := one_mul _
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (one_div_nonneg.mpr h_α₂_pos.le) hstay_sq,
      by linarith⟩
  have h_main := two_regime_sq_iteration_bound h_nonneg (by positivity : 0 < α₁ / (4 * α₂))
    (by linarith : 0 < 1 - α₁ / 2) (by linarith : 1 - α₁ / 2 < 1) le_rfl h_inc h_lin k
  have hk₀_eq : (r 0 - 1 / α₂) / (α₁ / (4 * α₂)) = 4 * (r 0 * α₂ - 1) / α₁ := by
    field_simp [h_α₁_pos.ne', h_α₂_pos.ne']
  simpa only [hk₀_eq, zero_div, Real.sqrt_zero, add_zero] using h_main

/-! ### 3. Approximate `ε`-AAMOO recurrence bound -/

private lemma epsilon_app_step_invariants {r : ℕ → ℝ} {α₁ α₂ α₃ α₄ : ℝ}
    (h_nonneg : ∀ k, 0 ≤ r k) (h_α₁_pos : 0 < α₁) (h_α₁_lt : α₁ < 2) (h_α₂_pos : 0 < α₂)
    (h_α₃_le : α₃ ≤ α₁ ^ 2 / (256 * α₂ ^ 2)) (h_α₄_nonneg : 0 ≤ α₄)
    (h_α₄_le : α₄ ≤ α₁ / (4 * α₂))
    (h_rec :
      ∀ k, r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k)) + α₃ + α₄ * r k) :
    (∀ j, 1 / α₂ < r j → r (j + 1) ≤ r j - α₁ / (16 * α₂)) ∧
      (∀ j, r j ≤ 1 / α₂ → r (j + 1) ≤ 1 / α₂ ∧
        r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂)) := by
  have hα1_sq : α₁ ^ 2 ≤ 2 * α₁ := by nlinarith
  refine ⟨?_, ?_⟩
  · intro j hj
    have h1lt : 1 < α₂ * r j := by rwa [div_lt_iff₀' h_α₂_pos] at hj
    have hden_pos : 0 < 1 + α₂ * r j := by linarith
    have hden_lt : 1 + α₂ * r j < 2 * (α₂ * r j) := by linarith
    have hfrac : α₁ * (r j ^ 2 / (2 * (α₂ * r j))) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by
      gcongr
    have hsimp : α₁ * (r j ^ 2 / (2 * (α₂ * r j))) = (α₁ / (2 * α₂)) * r j := by
      field_simp [h_α₂_pos.ne']
    have h4 : α₄ * r j ≤ (α₁ / (4 * α₂)) * r j := mul_le_mul_of_nonneg_right h_α₄_le (h_nonneg j)
    have hrec_j := h_rec j
    have hhalf1 : (α₁ / (2 * α₂)) * r j - (α₁ / (4 * α₂)) * r j = (α₁ / (4 * α₂)) * r j := by
      ring
    have hsq1 : r (j + 1) ^ 2 ≤ r j ^ 2 - (α₁ / (4 * α₂)) * r j + α₃ := by linarith
    have hsq2 : r j ^ 2 - (α₁ / (4 * α₂)) * r j + α₃ ≤ (r j - α₁ / (16 * α₂)) ^ 2 := by
      have hlin : (α₁ / (8 * α₂)) * (1 / α₂) ≤ (α₁ / (8 * α₂)) * r j :=
        mul_le_mul_of_nonneg_left hj.le (by positivity)
      have hlin' : α₁ / (8 * α₂ ^ 2) ≤ (α₁ / (8 * α₂)) * r j := by
        calc α₁ / (8 * α₂ ^ 2) = (α₁ / (8 * α₂)) * (1 / α₂) := by ring
          _ ≤ (α₁ / (8 * α₂)) * r j := hlin
      have h82 : α₁ ^ 2 / (256 * α₂ ^ 2) ≤ α₁ / (8 * α₂ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg α₂]
      have hexp : (r j - α₁ / (16 * α₂)) ^ 2 =
          r j ^ 2 - (α₁ / (8 * α₂)) * r j + α₁ ^ 2 / (256 * α₂ ^ 2) := by ring
      have hhalf2 : (α₁ / (8 * α₂)) * r j + (α₁ / (8 * α₂)) * r j = (α₁ / (4 * α₂)) * r j := by
        ring
      have hpos8 : 0 ≤ α₁ / (8 * α₂ ^ 2) := by positivity
      linarith
    have hr_ge : α₁ / (16 * α₂) ≤ r j := by
      have hlt16 : α₁ / (16 * α₂) < 1 / α₂ := by
        rw [div_lt_div_iff₀ (by positivity) h_α₂_pos]
        nlinarith
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hr_ge) (hsq1.trans hsq2)
  · intro j hj
    have hle1 : α₂ * r j ≤ 1 := by rwa [le_div_iff₀' h_α₂_pos] at hj
    have hden_pos : 0 < 1 + α₂ * r j := by nlinarith [h_nonneg j]
    have hden_le : 1 + α₂ * r j ≤ 2 := by linarith
    have hfrac : α₁ * (r j ^ 2 / 2) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by gcongr
    have hα4r : α₄ * r j ≤ α₄ / α₂ := by
      calc α₄ * r j ≤ α₄ * (1 / α₂) := mul_le_mul_of_nonneg_left hj h_α₄_nonneg
        _ = α₄ / α₂ := by ring
    have hquad : r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂) := by
      linarith [h_rec j]
    have hα3' : α₃ ≤ α₁ / (4 * α₂ ^ 2) := by
      have h1 : α₁ ^ 2 / (256 * α₂ ^ 2) ≤ α₁ / (4 * α₂ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg α₂]
      exact h_α₃_le.trans h1
    have hα4' : α₄ / α₂ ≤ α₁ / (4 * α₂ ^ 2) := by
      rw [div_le_div_iff₀ h_α₂_pos (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h_α₄_le
      nlinarith
    have hα'_le : α₃ + α₄ / α₂ ≤ α₁ / (2 * α₂ ^ 2) := by
      have hhalf : α₁ / (4 * α₂ ^ 2) + α₁ / (4 * α₂ ^ 2) = α₁ / (2 * α₂ ^ 2) := by ring
      linarith
    have hrj_sq : r j ^ 2 ≤ (1 / α₂) ^ 2 := pow_le_pow_left₀ (h_nonneg j) hj 2
    have h1α_nonneg : 0 ≤ 1 - α₁ / 2 := by linarith
    have hsq_inv : r (j + 1) ^ 2 ≤ (1 / α₂) ^ 2 := by
      calc r (j + 1) ^ 2
          ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂) := hquad
        _ ≤ (1 - α₁ / 2) * (1 / α₂) ^ 2 + α₁ / (2 * α₂ ^ 2) := by gcongr
        _ = (1 / α₂) ^ 2 := by field_simp [h_α₂_pos.ne']; ring
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (one_div_nonneg.mpr h_α₂_pos.le) hsq_inv, hquad⟩

/-- Recurrence bound for approximate aligned multi-objective optimization: if `(r k)` is a
nonnegative real sequence satisfying
`r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k)) + α₃ + α₄ * r k` with `0 < α₁ < 2`,
`0 < α₂`, `0 ≤ α₃ ≤ α₁ ^ 2 / (256 * α₂ ^ 2)`, and `0 ≤ α₄ ≤ α₁ / (4 * α₂)`, then for
`k₀ = Int.toNat ⌈16 * (r 0 * α₂ - 1) / α₁⌉`, `r k` decreases at rate `α₁ / (16 * α₂)` for
`k < k₀` and satisfies
`r k ≤ r k₀ * (1 - α₁ / 2) ^ ((k - k₀) / 2) + √(2 * α₃ / α₁ + 2 * α₄ / (α₁ * α₂))` for `k ≥ k₀`.
-/
theorem epsilon_app_iteration_bound {r : ℕ → ℝ} {α₁ α₂ α₃ α₄ : ℝ}
    (h_nonneg : ∀ k, 0 ≤ r k) (h_α₁_pos : 0 < α₁) (h_α₁_lt : α₁ < 2) (h_α₂_pos : 0 < α₂)
    (h_α₃_nonneg : 0 ≤ α₃) (h_α₃_le : α₃ ≤ α₁ ^ 2 / (256 * α₂ ^ 2))
    (h_α₄_nonneg : 0 ≤ α₄) (h_α₄_le : α₄ ≤ α₁ / (4 * α₂))
    (h_rec :
      ∀ k, r (k + 1) ^ 2 ≤ r k ^ 2 - α₁ * (r k ^ 2 / (1 + α₂ * r k)) + α₃ + α₄ * r k)
    (k : ℕ) :
    let k₀ : ℕ := Int.toNat ⌈16 * (r 0 * α₂ - 1) / α₁⌉
    if k₀ ≤ k then
      r k ≤ r k₀ * (1 - α₁ / 2) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
        Real.sqrt (2 * α₃ / α₁ + 2 * α₄ / (α₁ * α₂))
    else
      r k ≤ r 0 - (α₁ / (16 * α₂)) * k := by
  obtain ⟨h_inc, h_lin⟩ := epsilon_app_step_invariants h_nonneg h_α₁_pos h_α₁_lt h_α₂_pos
    h_α₃_le h_α₄_nonneg h_α₄_le h_rec
  have h_main := two_regime_sq_iteration_bound h_nonneg (by positivity : 0 < α₁ / (16 * α₂))
    (by linarith : 0 < 1 - α₁ / 2) (by linarith : 1 - α₁ / 2 < 1) (by positivity) h_inc h_lin k
  have hk₀_eq : (r 0 - 1 / α₂) / (α₁ / (16 * α₂)) = 16 * (r 0 * α₂ - 1) / α₁ := by
    field_simp [h_α₁_pos.ne', h_α₂_pos.ne']
  have hden_eq : (α₃ + α₄ / α₂) / (1 - (1 - α₁ / 2)) =
      2 * α₃ / α₁ + 2 * α₄ / (α₁ * α₂) := by
    field_simp [h_α₁_pos.ne', h_α₂_pos.ne']; ring
  simpa only [hk₀_eq, hden_eq] using h_main

end Papers.arxiv_2502_14096
