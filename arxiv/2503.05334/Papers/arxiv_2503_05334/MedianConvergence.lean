module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2503_05334.GaussianSobolev
public import Papers.arxiv_2503_05334.MedianQMC

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Probability.HasLaw

/-!
# Median QMC Convergence Rates, $L^1$ Mean Absolute Error, and Errata Counterexamples

Formalizes the simplified median QMC tail bounds (`Corollary 3.6`), $L^1$ MAE
bounds (`Theorem 3.7` with `√(sobolevL2EmbeddingConst φ ψ γ)`), the optimal
$O(N^{-r + \varepsilon})$ rate (`Corollary 3.8`), dimension-independent and schedule
remarks, and errata witnesses.

## Main declarations

* `cor2PrimeConst`, `cor2Const`, `prob_abs_medianQMC_sub_gt_cor2_prime_le`,
  `prob_abs_medianQMC_sub_gt_cor2_le`, `prob_abs_medianQMC_sub_ge_cor2_prime_le`,
  `prob_abs_medianQMC_sub_ge_cor2_le`, `sSup_prob_abs_medianQMC_sub_*`: simplified median
  probabilistic bounds (`Corollary 3.6`).
* `mae_medianQMC_sub_le_prime`, `mae_medianQMC_sub_le`, `mae_medianQMC_sub_rate_le`,
  `sSup_mae_medianQMC_sub_*`: $L^1$ MAE bounds (`Theorem 3.7`,
  `Corollary 3.8`).
* `momentUpperBound_le_of_summable`, `sobolevL2EmbeddingConst_le_of_summable`,
  `prob_abs_medianQMC_sub_gt_cor2_*_dimIndep`, `mae_medianQMC_sub_rate_le_*_dimIndep`,
  `mae_medianQMC_sub_rate_le_of_r_le_one`, `mae_medianQMC_sub_rate_le_of_tendsto`: remarks.
* `erratum_thm2_ge_at_zero`, `erratum_thm2_ge_dim_zero`, `erratum_thm3_ge_at_zero`,
  `erratum_cor2_totient_rpow`: boundary and composite-`N` counterexamples.

## Source correspondence & errata

Corresponds to Section 3 of `median_main.tex`.
The weak `≥` inequality fails at `f = 0` and `s = 0` (`erratum_thm2_ge_at_zero`,
`erratum_thm2_ge_dim_zero`, `erratum_thm3_ge_at_zero`), and `φ(N)^{-(r - ε)}` is not
`O(N^{-r + ε})` over composite `N` (`erratum_cor2_totient_rpow`); prime `N` keeps
`ρ^{-(1/2 + r - ε)}`, general `N ≥ 1` uses `λ = 1 / (2 (r - ε / 2))`, and `Corollary 3.8`
holds for all `N ≥ 1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Simplified Median Probabilistic Bound (`Corollary 3.6`) -/

section Corollary2

/-- Explicit constant for the prime-`N` simplified median QMC probabilistic bound. -/
@[expose, nolint defsWithUnderscore]
def cor2PrimeConst (s : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (r eps : ℝ) : ℝ :=
  (8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps) * (2 : ℝ) ^ (r - eps) *
    (momentUpperBound s 1 γ C rVec (1 / (2 * (r - eps)))) ^ (r - eps)

/-- Definitional equation for `cor2PrimeConst`. -/
lemma cor2PrimeConst_def (s : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (r eps : ℝ) :
    cor2PrimeConst s γ C rVec r eps = (8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps) * (2 : ℝ) ^ (r - eps) *
      (momentUpperBound s 1 γ C rVec (1 / (2 * (r - eps)))) ^ (r - eps) := rfl

/-- Explicit constant for the general-`N` simplified median QMC probabilistic bound using
`λ = 1 / (2 (r - ε / 2))` and the inverse-totient sub-polynomial bound. -/
@[expose, nolint defsWithUnderscore]
def cor2Const (s : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ)
    (r eps : ℝ) : ℝ :=
  (8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2) *
    (Nat.divisorRpowBoundConst ((eps / 2) / (r - eps / 2))) ^ (r - eps / 2) *
    (momentUpperBound s 1 γ C rVec (1 / (2 * (r - eps / 2)))) ^ (r - eps / 2)

/-- Definitional equation for `cor2Const`. -/
lemma cor2Const_def (s : ℕ) (γ : Finset (Fin s) → ℝ) (C rVec : Fin s → ℝ) (r eps : ℝ) :
    cor2Const s γ C rVec r eps = (8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2) *
      (Nat.divisorRpowBoundConst ((eps / 2) / (r - eps / 2))) ^ (r - eps / 2) *
      (momentUpperBound s 1 γ C rVec (1 / (2 * (r - eps / 2)))) ^ (r - eps / 2) := rfl

private lemma two_mul_rVec_mul_inv_gt_one {s : ℕ} {r : ℝ} {rVec : Fin s → ℝ}
    (hrVec : ∀ j, r ≤ rVec j) (t : ℝ) (ht0 : 0 < t) (ht1 : t < r) (j : Fin s) :
    1 < 2 * rVec j * (1 / (2 * t)) := by
  have hlt : t < rVec j := lt_of_lt_of_le ht1 (hrVec j)
  rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith

lemma cor2PrimeConst_nonneg {s : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j) (hrVec : ∀ j, r ≤ rVec j) :
    0 ≤ cor2PrimeConst s γ C rVec r eps :=
  mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg
    (momentUpperBound_nonneg hγ hC (two_mul_rVec_mul_inv_gt_one hrVec (r - eps)
      (by linarith [heps.2]) (by linarith [heps.1]))) _)

lemma cor2PrimeConst_pos {s : ℕ} (hs : 1 ≤ s) {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) :
    0 < cor2PrimeConst s γ C rVec r eps :=
  mul_pos (mul_pos (by positivity) (by positivity)) (Real.rpow_pos_of_pos
    (momentUpperBound_pos hs hγ hC (two_mul_rVec_mul_inv_gt_one hrVec (r - eps)
      (by linarith [heps.2]) (by linarith [heps.1]))) _)

lemma cor2Const_nonneg {s : ℕ} {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hγ : ∀ u, 0 ≤ γ u) (hC : ∀ j, 0 ≤ C j) (hrVec : ∀ j, r ≤ rVec j) :
    0 ≤ cor2Const s γ C rVec r eps := by
  have h0 : 0 < r - eps / 2 := by linarith [heps.1, heps.2]
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg
      (Nat.divisorRpowBoundConst_pos (div_pos (by linarith [heps.1]) h0)).le _))
    (Real.rpow_nonneg (momentUpperBound_nonneg hγ hC
      (two_mul_rVec_mul_inv_gt_one hrVec (r - eps / 2) h0 (by linarith [heps.1]))) _)

lemma cor2Const_pos {s : ℕ} (hs : 1 ≤ s) {γ : Finset (Fin s) → ℝ} {C rVec : Fin s → ℝ}
    {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hγ : ∀ u, 0 < γ u) (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) :
    0 < cor2Const s γ C rVec r eps := by
  have h0 : 0 < r - eps / 2 := by linarith [heps.1, heps.2]
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos
      (Nat.divisorRpowBoundConst_pos (div_pos (by linarith [heps.1]) h0)) _))
    (Real.rpow_pos_of_pos (momentUpperBound_pos hs hγ hC
      (two_mul_rVec_mul_inv_gt_one hrVec (r - eps / 2) h0 (by linarith [heps.1]))) _)

private lemma cor1Eps_mul_norm_div_sqrt_le_of_totient {s N : ℕ} [NeZero N]
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r eps ρ p K : ℝ} (hp_lt : p < r) (hp_pos : 0 < p) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (htot : (N.totient : ℝ) ^ (-p) ≤ K * (N : ℝ) ^ (-r + eps))
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    cor1Eps s N γ C rVec (ρ / 8) (1 / (2 * p)) * ‖f‖ / Real.sqrt (ρ / 8) ≤
      ((8 : ℝ) ^ ((1 / 2 : ℝ) + p) * K *
        (momentUpperBound s 1 γ C rVec (1 / (2 * p))) ^ p) / ρ ^ ((1 / 2 : ℝ) + p) *
        (N : ℝ) ^ (-r + eps) := by
  set lam : ℝ := 1 / (2 * p)
  have h12lam : 1 / (2 * lam) = p := by dsimp [lam]; field_simp [hp_pos.ne']
  have hM_nn := momentUpperBound_nonneg (s := s) (N := 1) (γ := γ) (C := C) (rVec := rVec)
    (lam := lam) (fun u ↦ (IsPositiveWeights.pos u).le) (fun j ↦ (hC j).le)
    (two_mul_rVec_mul_inv_gt_one hrVec p hp_pos hp_lt)
  have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hcor1_eq : cor1Eps s N γ C rVec (ρ / 8) lam = ((8 : ℝ) ^ p / ρ ^ p) *
      (N.totient : ℝ) ^ (-p) * (momentUpperBound s 1 γ C rVec lam) ^ p := by
    rw [cor1Eps_def, show (ρ / 8 * (N.totient : ℝ))⁻¹ *
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          (γ u) ^ lam * ∏ j ∈ u, (2 * (C j) ^ lam * (riemannZeta (2 * rVec j * lam)).re) =
        ((8 / ρ) * (N.totient : ℝ)⁻¹) * momentUpperBound s 1 γ C rVec lam by
      rw [momentUpperBound_def, Nat.totient_one, Nat.cast_one, inv_one, one_mul, mul_inv,
        inv_div, mul_assoc], h12lam,
      Real.mul_rpow (mul_nonneg (div_nonneg (by norm_num) hρ.1.le) (inv_nonneg.mpr htot_pos.le))
        hM_nn, Real.mul_rpow (div_nonneg (by norm_num) hρ.1.le) (inv_nonneg.mpr htot_pos.le),
      Real.div_rpow (by norm_num) hρ.1.le, Real.inv_rpow htot_pos.le, ← Real.rpow_neg htot_pos.le]
  have hcor1_nn : 0 ≤ cor1Eps s N γ C rVec (ρ / 8) lam := by
    rw [hcor1_eq]; exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hρ.1.le _)) (Real.rpow_nonneg htot_pos.le _)) (Real.rpow_nonneg hM_nn _)
  have hsqrt_eq : (Real.sqrt (ρ / 8))⁻¹ = (8 : ℝ) ^ (1 / 2 : ℝ) / ρ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div hρ.1.le, inv_div, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h8_nn : 0 ≤ (8 : ℝ) ^ ((1 / 2 : ℝ) + p) / ρ ^ ((1 / 2 : ℝ) + p) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hρ.1.le _)
  have hMr_nn : 0 ≤ (momentUpperBound s 1 γ C rVec lam) ^ p := Real.rpow_nonneg hM_nn _
  calc cor1Eps s N γ C rVec (ρ / 8) lam * ‖f‖ / Real.sqrt (ρ / 8)
      ≤ cor1Eps s N γ C rVec (ρ / 8) lam / Real.sqrt (ρ / 8) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right hcor1_nn hf) (Real.sqrt_nonneg _)
    _ = ((8 : ℝ) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ p) / (ρ ^ (1 / 2 : ℝ) * ρ ^ p) *
          (N.totient : ℝ) ^ (-p) * (momentUpperBound s 1 γ C rVec lam) ^ p := by
        rw [div_eq_mul_inv, hcor1_eq, hsqrt_eq]; ring
    _ = (8 : ℝ) ^ ((1 / 2 : ℝ) + p) / ρ ^ ((1 / 2 : ℝ) + p) * (N.totient : ℝ) ^ (-p) *
          (momentUpperBound s 1 γ C rVec lam) ^ p := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hρ.1]
    _ ≤ (8 : ℝ) ^ ((1 / 2 : ℝ) + p) / ρ ^ ((1 / 2 : ℝ) + p) * (K * (N : ℝ) ^ (-r + eps)) *
          (momentUpperBound s 1 γ C rVec lam) ^ p := by gcongr
    _ = ((8 : ℝ) ^ ((1 / 2 : ℝ) + p) * K * (momentUpperBound s 1 γ C rVec lam) ^ p) /
          ρ ^ ((1 / 2 : ℝ) + p) * (N : ℝ) ^ (-r + eps) := by ring

private lemma cor1Eps_mul_norm_div_sqrt_le_prime {s N : ℕ} (hN : Nat.Prime N)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r eps ρ : ℝ} (_hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    cor1Eps s N γ C rVec (ρ / 8) (1 / (2 * (r - eps))) * ‖f‖ / Real.sqrt (ρ / 8) ≤
      cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) * (N : ℝ) ^ (-r + eps) := by
  have _ : NeZero N := ⟨hN.ne_zero⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.two_le
  have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hN.pos)
  have hinv_tot_le : (N.totient : ℝ)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
    rw [Nat.totient_prime hN, Nat.cast_sub hN.one_le, Nat.cast_one,
      inv_le_iff_one_le_mul₀' (by linarith)]
    have hinv2 : (N : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith)
    calc (1 : ℝ) ≤ 2 - 2 * (N : ℝ)⁻¹ := by linarith
      _ = (N - 1) * (2 * (N : ℝ)⁻¹) := by field_simp [(by linarith : (N : ℝ) ≠ 0)]
  have htot_rpow : (N.totient : ℝ) ^ (-(r - eps)) ≤
      (2 : ℝ) ^ (r - eps) * (N : ℝ) ^ (-r + eps) := by
    rw [Real.rpow_neg htot_pos.le, ← Real.inv_rpow htot_pos.le]
    calc ((N.totient : ℝ)⁻¹) ^ (r - eps) ≤ (2 * (N : ℝ)⁻¹) ^ (r - eps) :=
          Real.rpow_le_rpow (inv_nonneg.mpr htot_pos.le) hinv_tot_le (by linarith [heps.2])
      _ = (2 : ℝ) ^ (r - eps) * (N : ℝ) ^ (-r + eps) := by
          rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr (by positivity)), Real.inv_rpow
            (by positivity), ← Real.rpow_neg (by positivity), show -(r - eps) = -r + eps by ring]
  refine (cor1Eps_mul_norm_div_sqrt_le_of_totient (by linarith [heps.1])
    (by linarith [heps.2]) hρ hC hrVec htot_rpow hf).trans_eq ?_
  rw [cor2PrimeConst_def, show (1 / 2 : ℝ) + (r - eps) = 1 / 2 + r - eps by ring]

private lemma cor1Eps_mul_norm_div_sqrt_le_general {s N : ℕ} (hN : 1 ≤ N)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r eps ρ : ℝ} (_hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    cor1Eps s N γ C rVec (ρ / 8) (1 / (2 * (r - eps / 2))) * ‖f‖ / Real.sqrt (ρ / 8) ≤
      cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) * (N : ℝ) ^ (-r + eps) := by
  have _ : NeZero N := ⟨by omega⟩
  set p : ℝ := r - eps / 2; set δ : ℝ := (eps / 2) / p
  have hp_pos : 0 < p := by dsimp [p]; linarith [heps.1, heps.2]
  have hδ_pos : 0 < δ := div_pos (by linarith [heps.1]) hp_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hN)
  have hinv_tot_le : (N.totient : ℝ)⁻¹ ≤ Nat.divisorRpowBoundConst δ * (N : ℝ) ^ (δ - 1) := by
    have hdiv := div_totient_le_divisorRpowBoundConst_mul_rpow hδ_pos hN
    calc (N.totient : ℝ)⁻¹ = ((N : ℝ) / (N.totient : ℝ)) * (N : ℝ)⁻¹ := by
          field_simp [hN_pos.ne', htot_pos.ne']
      _ ≤ (Nat.divisorRpowBoundConst δ * (N : ℝ) ^ δ) * (N : ℝ)⁻¹ := by gcongr
      _ = Nat.divisorRpowBoundConst δ * (N : ℝ) ^ (δ - 1) := by
          rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hN_pos, sub_eq_add_neg]
  have htot_rpow : (N.totient : ℝ) ^ (-p) ≤
      (Nat.divisorRpowBoundConst δ) ^ p * (N : ℝ) ^ (-r + eps) := by
    rw [Real.rpow_neg htot_pos.le, ← Real.inv_rpow htot_pos.le]
    have hexp : (δ - 1) * p = -r + eps := by
      dsimp [δ]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hp_pos.ne']; dsimp [p]; ring
    calc ((N.totient : ℝ)⁻¹) ^ p ≤ (Nat.divisorRpowBoundConst δ * (N : ℝ) ^ (δ - 1)) ^ p :=
          Real.rpow_le_rpow (inv_nonneg.mpr htot_pos.le) hinv_tot_le hp_pos.le
      _ = (Nat.divisorRpowBoundConst δ) ^ p * (N : ℝ) ^ (-r + eps) := by
          rw [Real.mul_rpow (Nat.divisorRpowBoundConst_pos hδ_pos).le
            (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le, hexp]
  refine (cor1Eps_mul_norm_div_sqrt_le_of_totient (by dsimp [p]; linarith [heps.1])
    hp_pos hρ hC hrVec htot_rpow hf).trans_eq ?_
  rw [cor2Const_def, show (1 / 2 : ℝ) + p = 1 / 2 + r - eps / 2 by dsimp [p]; ring]

private lemma two_pow_sub_one_mul_div_four_pow {k : ℕ} (hk : Odd k) (ρ : ℝ) :
    (2 : ℝ) ^ (k - 1) * (ρ / 8 + ρ / 8) ^ ((k + 1) / 2) = ρ ^ ((k + 1) / 2) / 4 := by
  obtain ⟨m, rfl⟩ := hk
  have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m) * 4 := by
    rw [pow_succ, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show ρ / 8 + ρ / 8 = ρ / 4 by ring, div_pow, h4]
  field_simp

private lemma medianQMC_zero_fun {s k : ℕ} (hk : 0 < k) (N : ℕ) (φ : ℝ → ℝ)
    (Z : Fin k → Fin s → ℕ) (Δ : Fin k → Fin s → ℝ) :
    medianQMC N φ Z Δ (0 : (Fin s → ℝ) → ℝ) = 0 := by
  obtain ⟨l, hl⟩ := exists_eq_medianQMC hk N φ Z Δ 0
  simp [hl, shiftedLatticeQMC_def]

private lemma prob_abs_medianQMC_sub_gt_of_le {s N k : ℕ} [NeZero N] (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r lam ρ : ℝ} (hr : (1 / 2 : ℝ) < r) (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    (f : WeightedSobolevSpace φ ψ γ) {T : ℝ}
    (hT : cor1Eps s N γ C rVec (ρ / 8) lam * ‖f‖ / Real.sqrt (ρ / 8) ≤ T) :
    P.real {ω | T < |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM φ ψ γ f|} ≤ ρ ^ ((k + 1) / 2) / 4 := by
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  have hδ : ρ / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  exact (measureReal_mono fun _ hω ↦ hT.trans_lt hω).trans ((prob_abs_medianQMC_sub_gt_le hk hr
    hC hrVec hdecay hlam hδ hδ hZ hΔ hIndPairs hIndEach f).trans_eq
    (two_pow_sub_one_mul_div_four_pow hk ρ))

private lemma prob_abs_medianQMC_sub_ge_of_le {s N k : ℕ} (hs : 1 ≤ s) [NeZero N] (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r lam ρ : ℝ} (hr : (1 / 2 : ℝ) < r) (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    (f : WeightedSobolevSpace φ ψ γ) {T : ℝ} (hT_pos : 0 < T)
    (hT : cor1Eps s N γ C rVec (ρ / 8) lam * ‖f‖ / Real.sqrt (ρ / 8) ≤ T) :
    P.real {ω | T ≤ |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
        sobolevIntegralCLM φ ψ γ f|} ≤ ρ ^ ((k + 1) / 2) / 4 := by
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  by_cases hf0 : f = 0
  · subst hf0
    have hemp : {ω | T ≤ |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω)
        (0 : WeightedSobolevSpace φ ψ γ) - sobolevIntegralCLM φ ψ γ 0|} = ∅ := by
      ext ω; simp [medianQMC_zero_fun hk.pos, hT_pos]
    rw [hemp, measureReal_empty]; exact div_nonneg (pow_nonneg hρ.1.le _) (by norm_num)
  · have hδ : ρ / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    exact (measureReal_mono fun _ hω ↦ hT.trans hω).trans ((prob_abs_medianQMC_sub_ge_le hs hk hr
      hC hrVec hdecay hlam hδ hδ hZ hΔ hIndPairs hIndEach hf0).trans_eq
      (two_pow_sub_one_mul_div_four_pow hk ρ))

private lemma lam_prime_mem_Ioc {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) :
    1 / (2 * (r - eps)) ∈ Ioc (1 / (2 * r)) 1 :=
  ⟨one_div_lt_one_div_of_lt (by linarith [heps.2]) (by linarith [heps.1]),
    (div_le_one (by linarith [heps.2])).mpr (by linarith [heps.2])⟩

private lemma lam_gen_mem_Ioc {r eps : ℝ} (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) :
    1 / (2 * (r - eps / 2)) ∈ Ioc (1 / (2 * r)) 1 :=
  ⟨one_div_lt_one_div_of_lt (by linarith [heps.1, heps.2]) (by linarith [heps.1]),
    (div_le_one (by linarith [heps.1, heps.2])).mpr (by linarith [heps.1, heps.2])⟩

/-- Simplified median QMC probabilistic error bound for prime `N`
(`Corollary 3.6`). -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_le {s N k : ℕ} (hN : Nat.Prime N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) *
          (N : ℝ) ^ (-r + eps) <
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      ρ ^ ((k + 1) / 2) / 4 := by
  have _ : NeZero N := ⟨hN.ne_zero⟩
  exact prob_abs_medianQMC_sub_gt_of_le hk hr (lam_prime_mem_Ioc heps) hρ hC hrVec hdecay
    hZ hΔ hIndPairs hIndEach f (cor1Eps_mul_norm_div_sqrt_le_prime hN hr heps hρ hC hrVec hf)

/-- Simplified median QMC probabilistic error bound for general `N ≥ 1` (composite-`N` repair). -/
theorem prob_abs_medianQMC_sub_gt_cor2_le {s N k : ℕ} (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) *
          (N : ℝ) ^ (-r + eps) <
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      ρ ^ ((k + 1) / 2) / 4 := by
  have _ : NeZero N := ⟨by omega⟩
  exact prob_abs_medianQMC_sub_gt_of_le hk hr (lam_gen_mem_Ioc heps) hρ hC hrVec hdecay
    hZ hΔ hIndPairs hIndEach f (cor1Eps_mul_norm_div_sqrt_le_general hN hr heps hρ hC hrVec hf)

/-- Weak `≥` simplified median probabilistic bound for positive dimension and prime `N`. -/
theorem prob_abs_medianQMC_sub_ge_cor2_prime_le {s N k : ℕ} (hs : 1 ≤ s) (hN : Nat.Prime N)
    (hk : Odd k) {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) *
          (N : ℝ) ^ (-r + eps) ≤
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      ρ ^ ((k + 1) / 2) / 4 := by
  have _ : NeZero N := ⟨hN.ne_zero⟩
  have hpos : 0 < cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) *
      (N : ℝ) ^ (-r + eps) := mul_pos (div_pos (cor2PrimeConst_pos hs heps
    (fun u ↦ IsPositiveWeights.pos u) hC hrVec) (Real.rpow_pos_of_pos hρ.1 _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN.pos) _)
  exact prob_abs_medianQMC_sub_ge_of_le hs hk hr (lam_prime_mem_Ioc heps) hρ hC hrVec hdecay
    hZ hΔ hIndPairs hIndEach f hpos (cor1Eps_mul_norm_div_sqrt_le_prime hN hr heps hρ hC hrVec hf)

/-- Weak `≥` simplified median probabilistic bound for positive dimension and general `N ≥ 1`. -/
theorem prob_abs_medianQMC_sub_ge_cor2_le {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    P.real {ω | cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) *
          (N : ℝ) ^ (-r + eps) ≤
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      ρ ^ ((k + 1) / 2) / 4 := by
  have _ : NeZero N := ⟨by omega⟩
  have hpos : 0 < cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) *
      (N : ℝ) ^ (-r + eps) := mul_pos (div_pos (cor2Const_pos hs heps
    (fun u ↦ IsPositiveWeights.pos u) hC hrVec) (Real.rpow_pos_of_pos hρ.1 _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  exact prob_abs_medianQMC_sub_ge_of_le hs hk hr (lam_gen_mem_Ioc heps) hρ hC hrVec hdecay hZ hΔ
    hIndPairs hIndEach f hpos (cor1Eps_mul_norm_div_sqrt_le_general hN hr heps hρ hC hrVec hf)

/-- Unit-ball supremum form of `Corollary 3.6` (strict `<`) for prime `N`. -/
theorem sSup_prob_abs_medianQMC_sub_gt_cor2_prime_le {s N k : ℕ} (hN : Nat.Prime N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {p : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ p =
      P.real {ω | cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) *
            (N : ℝ) ^ (-r + eps) <
          |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|}} ≤
      ρ ^ ((k + 1) / 2) / 4 :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦ h ▸
    prob_abs_medianQMC_sub_gt_cor2_prime_le hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs
      hIndEach hf

/-- Unit-ball supremum form of `Corollary 3.6` (strict `<`) for general `N ≥ 1`. -/
theorem sSup_prob_abs_medianQMC_sub_gt_cor2_le {s N k : ℕ} (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {p : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ p =
      P.real {ω | cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) *
            (N : ℝ) ^ (-r + eps) <
          |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|}} ≤
      ρ ^ ((k + 1) / 2) / 4 :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦ h ▸
    prob_abs_medianQMC_sub_gt_cor2_le hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs hIndEach hf

/-- Unit-ball supremum form of `Corollary 3.6` (weak `≥`) for positive dimension
and prime `N`. -/
theorem sSup_prob_abs_medianQMC_sub_ge_cor2_prime_le {s N k : ℕ} (hs : 1 ≤ s) (hN : Nat.Prime N)
    (hk : Odd k) {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {p : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ p =
      P.real {ω | cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) *
            (N : ℝ) ^ (-r + eps) ≤
          |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|}} ≤
      ρ ^ ((k + 1) / 2) / 4 :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦ h ▸
    prob_abs_medianQMC_sub_ge_cor2_prime_le hs hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs
      hIndEach hf

/-- Unit-ball supremum form of `Corollary 3.6` (weak `≥`) for positive dimension
and general `N ≥ 1`. -/
theorem sSup_prob_abs_medianQMC_sub_ge_cor2_le {s N k : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {p : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ p =
      P.real {ω | cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) *
            (N : ℝ) ^ (-r + eps) ≤
          |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|}} ≤
      ρ ^ ((k + 1) / 2) / 4 :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦ h ▸
    prob_abs_medianQMC_sub_ge_cor2_le hs hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs hIndEach
      hf

end Corollary2

/-! ### Part 2: $L^1$ Mean Absolute Error Bounds (`Theorem 3.7`, `Corollary 3.8`) -/

section Theorem4AndCorollary3

private lemma memLp_two_and_integral_sq_shiftedLatticeQMC_sub_le {s N : ℕ} [NeZero N]
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin s → ℕ} {Δ : Ω → Fin s → ℝ}
    (hZ : HasLaw Z (coprimeVectorMeasure s N) P)
    (hΔ : HasLaw Δ ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hInd : IndepFun Z Δ P) (f : WeightedSobolevSpace φ ψ γ) :
    MemLp (fun ω ↦ shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f) 2 P ∧
      ∫ ω, (shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f) ^ 2 ∂P ≤
        sobolevL2EmbeddingConst φ ψ γ * ‖f‖ ^ 2 := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let μZ := coprimeVectorMeasure s N
  let μΔ := (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)
  have _ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  let g : (Fin s → ℕ) × (Fin s → ℝ) → ℝ :=
    fun p ↦ (shiftedLatticeQMC N φ p.1 p.2 f - sobolevIntegralCLM φ ψ γ f) ^ 2
  have hg_meas : Measurable g :=
    ((measurable_shiftedLatticeQMC_prod N f).sub measurable_const).pow_const 2
  have hg_int_prod : Integrable g (μZ.prod μΔ) :=
    (integrable_prod_iff hg_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z ↦
      ((memLp_two_shiftedLatticeQMC N z f).sub
        (memLp_const (sobolevIntegralCLM φ ψ γ f))).integrable_sq,
      integrable_coprimeVectorMeasure s N _⟩
  have hpair := hInd.hasLaw_prod hZ hΔ
  refine ⟨(memLp_two_iff_integrable_sq (((measurable_shiftedLatticeQMC_prod N f).sub
    measurable_const).comp_aemeasurable hpair.aemeasurable).aestronglyMeasurable).mpr
    ((integrable_map_measure hg_meas.aestronglyMeasurable hpair.aemeasurable).mp
      (by rwa [hpair.map_eq])), ?_⟩
  have hZ_le := integral_mono (integrable_coprimeVectorMeasure s N _) (integrable_const _)
    fun z : Fin s → ℕ ↦ integral_shiftedLatticeQMC_sub_sq_le N z f
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hZ_le
  rw [← integral_map hpair.aemeasurable hg_meas.aestronglyMeasurable, hpair.map_eq,
    integral_prod _ hg_int_prod]
  exact hZ_le

private lemma integral_abs_medianQMC_sub_le_of_tail {s N k : ℕ} (hk : Odd k) [NeZero N]
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1)
    {thresh q : ℝ} (hthresh : 0 ≤ thresh) (htail : P.real {ω | thresh <
      |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤ q) :
    ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
      thresh + Real.sqrt q * Real.sqrt k * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  let Ival : ℝ := sobolevIntegralCLM φ ψ γ f
  let M : Ω → ℝ := fun ω ↦ medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f
  have hM_ae := aemeasurable_medianQMC N (fun l ↦ (hZ l).aemeasurable)
    (fun l ↦ (hΔ l).aemeasurable) f
  let M' := hM_ae.mk M; have hM'_meas : Measurable M' := hM_ae.measurable_mk
  have hM_eq : M =ᵐ[P] M' := hM_ae.ae_eq_mk
  have hcomp := fun l ↦ memLp_two_and_integral_sq_shiftedLatticeQMC_sub_le (hZ l) (hΔ l)
    (hIndEach l) f
  have hsum_int : Integrable (fun ω ↦
      ∑ l : Fin k, (shiftedLatticeQMC N φ (Z l ω) (Δ l ω) f - Ival) ^ 2) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hcomp l).1.integrable_sq
  have hsq_M'_int : Integrable (fun ω ↦ (M' ω - Ival) ^ 2) P := by
    refine hsum_int.mono' ((hM'_meas.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hM_eq] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hω]
    exact sq_medianQMC_sub_le_sum hk.pos N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f Ival
  have hM'_L2 : MemLp (fun ω ↦ |M' ω - Ival|) (ENNReal.ofReal 2) P := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs, Pi.sub_apply] using
      ((memLp_two_iff_integrable_sq (hM'_meas.sub measurable_const).aestronglyMeasurable).mpr
        hsq_M'_int).norm
  have hM'_L1 : Integrable (fun ω ↦ |M' ω - Ival|) P :=
    (by simpa only [ENNReal.ofReal_ofNat] using hM'_L2 : MemLp _ 2 P).integrable (by norm_num)
  let A : Set Ω := {ω | thresh < |M' ω - Ival|}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hM'_meas.sub measurable_const))
  have hA_prob : P.real A ≤ q := by
    rwa [← measureReal_congr (hM_eq.mono fun ω hω ↦
      show (ω ∈ {ω | thresh < |M ω - Ival|}) ↔ (ω ∈ A) by simp [A, hω])]
  have hsq_M'_le : ∫ ω, (M' ω - Ival) ^ 2 ∂P ≤ (k : ℝ) * sobolevL2EmbeddingConst φ ψ γ := by
    have hint_le := integral_mono_ae hsq_M'_int hsum_int (hM_eq.mono fun ω hω ↦ by
      dsimp only; rw [← hω]; exact sq_medianQMC_sub_le_sum hk.pos N φ _ _ f Ival)
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hcomp l).1.integrable_sq] at hint_le
    have hnorm_sq : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    have hL2_nn : 0 ≤ sobolevL2EmbeddingConst φ ψ γ := (sobolevL2EmbeddingConst_pos φ ψ γ).le
    calc ∫ ω, (M' ω - Ival) ^ 2 ∂P
        ≤ ∑ l : Fin k, ∫ ω, (shiftedLatticeQMC N φ (Z l ω) (Δ l ω) f - Ival) ^ 2 ∂P := hint_le
      _ ≤ ∑ _l : Fin k, sobolevL2EmbeddingConst φ ψ γ :=
          Finset.sum_le_sum fun l _ ↦ (hcomp l).2.trans (mul_le_of_le_one_right hL2_nn hnorm_sq)
      _ = (k : ℝ) * sobolevL2EmbeddingConst φ ψ γ := by simp
  let gInd : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hgInd_sq : (fun ω ↦ (gInd ω) ^ 2) = gInd := by
    ext ω; by_cases hω : ω ∈ A <;> simp [gInd, hω]
  have h1_L2 : MemLp gInd (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_const.indicator hA_meas).aestronglyMeasurable, hgInd_sq]
    exact (integrable_const (1 : ℝ)).indicator hA_meas
  have hcompl_le : ∫ ω in Aᶜ, |M' ω - Ival| ∂P ≤ thresh := by
    calc ∫ ω in Aᶜ, |M' ω - Ival| ∂P ≤ ∫ _ω in Aᶜ, thresh ∂P := setIntegral_mono_on
          hM'_L1.integrableOn (integrable_const _).integrableOn hA_meas.compl
          fun _ h ↦ not_lt.mp h
      _ = P.real Aᶜ * thresh := setIntegral_const _
      _ ≤ 1 * thresh := mul_le_mul_of_nonneg_right measureReal_le_one hthresh
      _ = thresh := one_mul _
  have hA_cs : ∫ ω in A, |M' ω - Ival| ∂P ≤
      Real.sqrt q * Real.sqrt k * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by
    rw [← integral_indicator hA_meas, show (fun ω ↦ A.indicator (fun ω ↦ |M' ω - Ival|) ω) =
        fun ω ↦ |M' ω - Ival| * gInd ω by ext ω; by_cases hω : ω ∈ A <;> simp [gInd, hω]]
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hM'_L2 h1_L2
    rw [show (∫ ω, |M' ω - Ival| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ ω, (M' ω - Ival) ^ 2 ∂P) by
      rw [Real.sqrt_eq_rpow]
      exact congrArg (· ^ (1 / (2 : ℝ)))
        (integral_congr_ae (ae_of_all _ fun _ ↦ by norm_cast; exact sq_abs _)),
      show (∫ ω, (gInd ω) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = Real.sqrt (P.real A) by
      rw [Real.sqrt_eq_rpow]
      exact congrArg (· ^ (1 / (2 : ℝ))) ((integral_congr_ae (ae_of_all _ fun ω ↦ by
        norm_cast; exact congrFun hgInd_sq ω)).trans
        ((integral_indicator hA_meas).trans (by simp [measureReal_def])))] at hhold
    calc ∫ ω, |M' ω - Ival| * gInd ω ∂P
        ≤ Real.sqrt (∫ ω, (M' ω - Ival) ^ 2 ∂P) * Real.sqrt (P.real A) := hhold
      _ ≤ Real.sqrt ((k : ℝ) * sobolevL2EmbeddingConst φ ψ γ) * Real.sqrt q := by gcongr
      _ = Real.sqrt q * Real.sqrt k * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring
  rw [integral_congr_ae (hM_eq.mono fun ω hω ↦ congrArg (|· - Ival|) hω),
    ← integral_add_compl hA_meas hM'_L1, add_comm]
  exact add_le_add hcompl_le hA_cs

private lemma sqrt_rpow_div_four {k : ℕ} (hk : Odd k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.sqrt (ρ ^ ((k + 1) / 2) / 4) = ρ ^ (((k : ℝ) + 1) / 4) / 2 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, Real.sqrt_div (pow_nonneg hρ _),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ρ (m + 1), ← Real.rpow_mul hρ]
  congr 2; push_cast; ring

/-- Mean absolute error ($L^1$) convergence bound for prime `N` (`Theorem 3.7`). -/
theorem mae_medianQMC_sub_le_prime {s N k : ℕ} (hN : Nat.Prime N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
      cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) * (N : ℝ) ^ (-r + eps) +
        (ρ ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by
  have _ : NeZero N := ⟨hN.ne_zero⟩
  have hthresh_nn : 0 ≤ cor2PrimeConst s γ C rVec r eps /
      ρ ^ ((1 / 2 : ℝ) + r - eps) * (N : ℝ) ^ (-r + eps) :=
    mul_nonneg (div_nonneg (cor2PrimeConst_nonneg heps (fun u ↦ (IsPositiveWeights.pos u).le)
      (fun j ↦ (hC j).le) hrVec) (Real.rpow_nonneg hρ.1.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hmae := integral_abs_medianQMC_sub_le_of_tail hk hZ hΔ hIndEach hf hthresh_nn
    (prob_abs_medianQMC_sub_gt_cor2_prime_le hN hk hr heps hρ hC hrVec hdecay
      hZ hΔ hIndPairs hIndEach hf)
  rwa [sqrt_rpow_div_four hk hρ.1.le] at hmae

/-- Mean absolute error ($L^1$) convergence bound for general `N ≥ 1`
(`Theorem 3.7`). -/
theorem mae_medianQMC_sub_le {s N k : ℕ} (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P) (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P)
    {f : WeightedSobolevSpace φ ψ γ} (hf : ‖f‖ ≤ 1) :
    ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
      cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) * (N : ℝ) ^ (-r + eps) +
        (ρ ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by
  have _ : NeZero N := ⟨by omega⟩
  have hthresh_nn : 0 ≤ cor2Const s γ C rVec r eps /
      ρ ^ ((1 / 2 : ℝ) + r - eps / 2) * (N : ℝ) ^ (-r + eps) :=
    mul_nonneg (div_nonneg (cor2Const_nonneg heps (fun u ↦ (IsPositiveWeights.pos u).le)
      (fun j ↦ (hC j).le) hrVec) (Real.rpow_nonneg hρ.1.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hmae := integral_abs_medianQMC_sub_le_of_tail hk hZ hΔ hIndEach hf hthresh_nn
    (prob_abs_medianQMC_sub_gt_cor2_le hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs
      hIndEach hf)
  rwa [sqrt_rpow_div_four hk hρ.1.le] at hmae

private lemma half_rpow_mul_sqrt_le {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ^ (c * (k : ℝ)) * Real.sqrt k ≤ 1 / (c * Real.log 2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := c * Real.log 2; have ha_pos : 0 < a := mul_pos hc (Real.log_pos (by norm_num))
  have hrpow_exp : (1 / 2 : ℝ) ^ (c * (k : ℝ)) = Real.exp (-a * k) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_mul]
    congr 1; dsimp [a]; ring
  have hexp_le : Real.exp (-a * k) ≤ 1 / (a * k) := by
    rw [show -a * k = -(a * k) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (mul_pos ha_pos hk_pos) (by linarith [Real.add_one_le_exp (a * k)])
  have hsqrt_div : (1 / (a * (k : ℝ))) * Real.sqrt k = 1 / (a * Real.sqrt k) := by
    have hk_sq : (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk_pos.le).symm
    nth_rw 1 [hk_sq]; field_simp [(Real.sqrt_pos.mpr hk_pos).ne', ha_pos.ne']
  calc (1 / 2 : ℝ) ^ (c * (k : ℝ)) * Real.sqrt k = Real.exp (-a * k) * Real.sqrt k := by
        rw [hrpow_exp]
    _ ≤ (1 / (a * k)) * Real.sqrt k := mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
    _ = 1 / (a * Real.sqrt k) := hsqrt_div
    _ ≤ 1 / a := one_div_le_one_div_of_le ha_pos (le_mul_of_one_le_right ha_pos.le
        (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hk)))

private lemma half_rpow_quarter_mul_sqrt_le {r eps : ℝ} (hr : (1 / 2 : ℝ) < r)
    (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hk_log : (4 : ℝ) * ⌈r * Real.logb 2 N⌉ - 1 ≤ (k : ℝ)) :
    ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k ≤
      (2 * r / (eps * Real.log 2)) * (N : ℝ) ^ (-r + eps) := by
  have hr_pos : 0 < r := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hquarter : r * Real.logb 2 N ≤ ((k : ℝ) + 1) / 4 := by
    linarith [Int.le_ceil (r * Real.logb 2 N)]
  have hexp_split : ((k : ℝ) + 1) / 4 =
      ((r - eps) / r) * (((k : ℝ) + 1) / 4) + (eps / r) * (((k : ℝ) + 1) / 4) := by
    rw [← add_mul, ← add_div, sub_add_cancel, div_self hr_pos.ne', one_mul]
  have h1 : (1 / 2 : ℝ) ^ (((r - eps) / r) * (((k : ℝ) + 1) / 4)) ≤ (N : ℝ) ^ (-r + eps) := by
    have hle_exp : (r - eps) * Real.logb 2 N ≤ ((r - eps) / r) * (((k : ℝ) + 1) / 4) := by
      rw [show (r - eps) * Real.logb 2 N = ((r - eps) / r) * (r * Real.logb 2 N) by
        field_simp [hr_pos.ne']]
      exact mul_le_mul_of_nonneg_left hquarter (div_nonneg (by linarith [heps.2]) hr_pos.le)
    calc (1 / 2 : ℝ) ^ (((r - eps) / r) * (((k : ℝ) + 1) / 4))
        ≤ (1 / 2 : ℝ) ^ ((r - eps) * Real.logb 2 N) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle_exp
      _ = ((2 : ℝ) ^ (Real.logb 2 N)) ^ (-(r - eps)) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -((r - eps) * Real.logb 2 N) = Real.logb 2 N * -(r - eps) by ring,
            Real.rpow_mul (by norm_num)]
      _ = (N : ℝ) ^ (-r + eps) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hN_pos]; ring_nf
  have h2 : (1 / 2 : ℝ) ^ ((eps / r) * (((k : ℝ) + 1) / 4)) * Real.sqrt k ≤
      4 * r / (eps * Real.log 2) := by
    have hle_exp2 : (eps / (4 * r)) * (k : ℝ) ≤ (eps / r) * (((k : ℝ) + 1) / 4) :=
      (mul_le_mul_of_nonneg_left (show (k : ℝ) / 4 ≤ ((k : ℝ) + 1) / 4 by linarith)
        (div_nonneg heps.1.le hr_pos.le)).trans_eq' (by ring)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc (1 / 2 : ℝ) ^ ((eps / r) * (((k : ℝ) + 1) / 4)) * Real.sqrt k
        ≤ (1 / 2 : ℝ) ^ ((eps / (4 * r)) * (k : ℝ)) * Real.sqrt k := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle_exp2)
          (Real.sqrt_nonneg _)
      _ ≤ 1 / ((eps / (4 * r)) * Real.log 2) :=
          half_rpow_mul_sqrt_le (div_pos heps.1 (by positivity)) hk
      _ = 4 * r / (eps * Real.log 2) := by field_simp [hr_pos.ne', heps.1.ne', hlog2.ne']
  calc ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k
      = (1 / 2 : ℝ) ^ (((r - eps) / r) * (((k : ℝ) + 1) / 4)) *
          ((1 / 2 : ℝ) ^ ((eps / r) * (((k : ℝ) + 1) / 4)) * Real.sqrt k) / 2 := by
        nth_rw 1 [hexp_split]; rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ (N : ℝ) ^ (-r + eps) * (4 * r / (eps * Real.log 2)) / 2 := by
        linarith [mul_le_mul h1 h2 (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.sqrt_nonneg _)) (Real.rpow_nonneg hN_pos.le _)]
    _ = (2 * r / (eps * Real.log 2)) * (N : ℝ) ^ (-r + eps) := by ring

/-- Optimal $O(N^{-r + \varepsilon})$ $L^1$ mean absolute error rate
(`Corollary 3.8`). -/
theorem mae_medianQMC_sub_rate_le {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ]
    [StrongerCondition φ ψ] {r eps : ℝ} (hr : (1 / 2 : ℝ) < r)
    (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j)
    (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j)) :
    ∃ c > 0, ∀ (N k : ℕ), 1 ≤ N → Odd k → (4 : ℝ) * ⌈r * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
        {Δ : Fin k → Ω → Fin s → ℝ}, (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        ∀ {f : WeightedSobolevSpace φ ψ γ}, ‖f‖ ≤ 1 →
        ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
          c * (N : ℝ) ^ (-r + eps) := by
  let c₁ : ℝ := cor2Const s γ C rVec r eps / (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2)
  let c₂ : ℝ := (2 * r / (eps * Real.log 2)) * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ)
  refine ⟨max (c₁ + c₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  have hmae := mae_medianQMC_sub_le (ρ := 1 / 2) hN hk hr heps ⟨by norm_num, by norm_num⟩
    hC hrVec hdecay hZ hΔ hIndPairs hIndEach hf
  have hhalf := half_rpow_quarter_mul_sqrt_le hr heps hN hk.pos hk_log
  have hN_nn : 0 ≤ (N : ℝ) ^ (-r + eps) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hL2_nn : 0 ≤ Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := Real.sqrt_nonneg _
  calc ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P
      ≤ c₁ * (N : ℝ) ^ (-r + eps) + ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := hmae
    _ ≤ c₁ * (N : ℝ) ^ (-r + eps) + ((2 * r / (eps * Real.log 2)) * (N : ℝ) ^ (-r + eps)) *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := by gcongr
    _ = (c₁ + c₂) * (N : ℝ) ^ (-r + eps) := by dsimp [c₂]; ring
    _ ≤ max (c₁ + c₂) 1 * (N : ℝ) ^ (-r + eps) := by gcongr; exact le_max_left _ _

/-- Unit-ball supremum form of `Theorem 3.7` for prime `N`. -/
theorem sSup_mae_medianQMC_sub_le_prime {s N k : ℕ} (hN : Nat.Prime N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {m : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ m =
      ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P} ≤
      cor2PrimeConst s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps) * (N : ℝ) ^ (-r + eps) +
        (ρ ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦
    h ▸ mae_medianQMC_sub_le_prime hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs hIndEach hf

/-- Unit-ball supremum form of `Theorem 3.7` for general `N ≥ 1`. -/
theorem sSup_mae_medianQMC_sub_le {s N k : ℕ} (hN : 1 ≤ N) (hk : Odd k)
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] {r eps ρ : ℝ}
    (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s)
      {h : ℤ}, h ≠ 0 → thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
    {Δ : Fin k → Ω → Fin s → ℝ} (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    sSup {m : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ m =
      ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P} ≤
      cor2Const s γ C rVec r eps / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) * (N : ℝ) ^ (-r + eps) +
        (ρ ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦
    h ▸ mae_medianQMC_sub_le hN hk hr heps hρ hC hrVec hdecay hZ hΔ hIndPairs hIndEach hf

/-- Unit-ball supremum form of `Corollary 3.8`. -/
theorem sSup_mae_medianQMC_sub_rate_le {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ]
    [StrongerCondition φ ψ] {r eps : ℝ} (hr : (1 / 2 : ℝ) < r)
    (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j)
    (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j)) :
    ∃ c > 0, ∀ (N k : ℕ), 1 ≤ N → Odd k → (4 : ℝ) * ⌈r * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ}
        {Δ : Fin k → Ω → Fin s → ℝ}, (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        sSup {m : ℝ | ∃ f : WeightedSobolevSpace φ ψ γ, ‖f‖ ≤ 1 ∧ m =
          ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
            sobolevIntegralCLM φ ψ γ f| ∂P} ≤ c * (N : ℝ) ^ (-r + eps) := by
  obtain ⟨c, hc, hrate⟩ := mae_medianQMC_sub_rate_le (φ := φ) (ψ := ψ) (γ := γ)
    hr heps hC hrVec hdecay
  exact ⟨c, hc, fun N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach ↦
    csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨_, hf, h⟩ ↦
      h ▸ hrate N k hN hk hk_log hZ hΔ hIndPairs hIndEach hf⟩

end Theorem4AndCorollary3

/-! ### Part 2b: Dimension-Independent Constants and `k`-Schedule Remarks -/

section Remarks

private lemma riemannZeta_re_antitone {p₁ p₂ : ℝ} (hp₁ : 1 < p₁) (hple : p₁ ≤ p₂) :
    (riemannZeta p₂).re ≤ (riemannZeta p₁).re := by
  have hs₁ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hp₁
  have hs₂ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (lt_of_lt_of_le hp₁ hple)
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  exact hs₂.summable.tsum_le_tsum (fun n ↦ Real.rpow_le_rpow_of_exponent_le
    (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (neg_le_neg hple)) hs₁.summable

/-- Restriction of a countable positive coordinate weight sequence to `Fin s`. -/
lemma isPositiveWeight_restrict {ψSeq : ℕ → ℝ → ℝ} (hψ_pos : ∀ j t, 0 < ψSeq j t)
    (hψ_meas : ∀ j, Measurable (ψSeq j)) (s : ℕ) :
    IsPositiveWeight (fun j : Fin s ↦ ψSeq j.1) :=
  ⟨fun j ↦ hψ_pos j.1, fun j ↦ hψ_meas j.1⟩

/-- Restriction of countable positive subset weights to `Finset (Fin s)`. -/
lemma isPositiveWeights_restrict {γSeq : Finset ℕ → ℝ} (hγ_pos : ∀ u, 0 < γSeq u) (s : ℕ) :
    IsPositiveWeights (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding)) :=
  ⟨fun _ ↦ hγ_pos _⟩

/-- Uniform-in-dimension bound on `momentUpperBound` (`Remark 1`). -/
theorem momentUpperBound_le_of_summable {r lam : ℝ} (hr : (1 / 2 : ℝ) < r)
    (hlam : lam ∈ Ioc (1 / (2 * r)) 1) (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ lam * ∏ j ∈ u, (2 * (CSeq j) ^ lam * (riemannZeta (2 * r * lam)).re)) (s : ℕ) :
    momentUpperBound s 1 (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
        (fun j : Fin s ↦ CSeq j.1) (fun j : Fin s ↦ rSeq j.1) lam ≤
      ∑' u : Finset ℕ,
        (γSeq u) ^ lam * ∏ j ∈ u, (2 * (CSeq j) ^ lam * (riemannZeta (2 * r * lam)).re) := by
  have h1_lt : 1 < 2 * r * lam := (div_lt_iff₀' (by linarith)).mp hlam.1
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam.1
  have hζ_pos : 0 < (riemannZeta (2 * r * lam)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1_lt
  let e : Finset (Fin s) ↪ Finset ℕ :=
    ⟨fun u ↦ u.map Fin.valEmbedding, Finset.map_injective Fin.valEmbedding⟩
  let g : ℕ → ℝ := fun j ↦ 2 * (CSeq j) ^ lam * (riemannZeta (2 * r * lam)).re
  let f : Finset ℕ → ℝ := fun u ↦ (γSeq u) ^ lam * ∏ j ∈ u, g j
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ mul_nonneg (Real.rpow_nonneg (hγ_pos u).le _)
    (Finset.prod_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hC_pos j).le _)) hζ_pos.le)
  have hterm : ∀ u : Finset (Fin s), (γSeq (u.map Fin.valEmbedding)) ^ lam *
      ∏ j ∈ u, (2 * (CSeq j.1) ^ lam * (riemannZeta (2 * rSeq j.1 * lam)).re) ≤ f (e u) := by
    intro u
    have hr_mul : ∀ j : Fin s, 2 * r * lam ≤ 2 * rSeq j.1 * lam := fun j ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr_le j.1) zero_le_two) hlam_pos.le
    refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun j _ ↦ ?_)
      (fun j _ ↦ ?_)).trans_eq (Finset.prod_map u Fin.valEmbedding g).symm)
      (Real.rpow_nonneg (hγ_pos _).le _)
    · have hζj : 0 < (riemannZeta (2 * rSeq j.1 * lam)).re := by
        simpa using riemannZeta_re_pos_of_one_lt (lt_of_lt_of_le h1_lt (hr_mul j))
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hC_pos j.1).le _)) hζj.le
    · exact mul_le_mul_of_nonneg_left (by simpa using riemannZeta_re_antitone h1_lt (hr_mul j))
        (mul_nonneg zero_le_two (Real.rpow_nonneg (hC_pos j.1).le _))
  rw [momentUpperBound_def, Nat.totient_one, Nat.cast_one, inv_one, one_mul]
  calc ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (γSeq (u.map Fin.valEmbedding)) ^ lam *
          ∏ j ∈ u, (2 * (CSeq j.1) ^ lam * (riemannZeta (2 * rSeq j.1 * lam)).re)
      ≤ ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, f (e u) :=
        Finset.sum_le_sum fun u _ ↦ hterm u
    _ = ∑ v ∈ ((Finset.univ : Finset (Finset (Fin s))).erase ∅).map e, f v :=
        (Finset.sum_map _ e f).symm
    _ ≤ ∑' v : Finset ℕ, f v := hSum.sum_le_tsum _ fun v _ ↦ hf_nn v

private lemma cor2PrimeConst_le_of_summable (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps))))).re)) :
    ∃ c > 0, ∀ s : ℕ, cor2PrimeConst s
      (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
      (fun j : Fin s ↦ CSeq j.1) (fun j : Fin s ↦ rSeq j.1) r eps ≤ c := by
  let lam : ℝ := 1 / (2 * (r - eps)); have hr_eps : 0 < r - eps := by linarith [heps.2]
  have hlam : lam ∈ Ioc (1 / (2 * r)) 1 := ⟨one_div_lt_one_div_of_lt (by linarith)
    (by linarith [heps.1]), (div_le_one (by linarith)).mpr (by linarith [heps.2])⟩
  let S := ∑' u : Finset ℕ,
    (γSeq u) ^ lam * ∏ j ∈ u, (2 * (CSeq j) ^ lam * (riemannZeta (2 * r * lam)).re)
  refine ⟨max ((8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps) * (2 : ℝ) ^ (r - eps) * S ^ (r - eps)) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ ?_⟩
  have hM := momentUpperBound_le_of_summable hr hlam γSeq hγ_pos CSeq rSeq hC_pos hr_le
    (by dsimp only [lam]; push_cast; exact hSum) s
  have hM_nn := momentUpperBound_nonneg (s := s) (N := 1)
    (γ := fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
    (C := fun j : Fin s ↦ CSeq j.1) (rVec := fun j : Fin s ↦ rSeq j.1)
    (fun _ ↦ (hγ_pos _).le) (fun j ↦ (hC_pos j.1).le)
    (two_mul_rVec_mul_inv_gt_one (fun j ↦ hr_le j.1) (r - eps) hr_eps (by linarith [heps.1]))
  rw [cor2PrimeConst_def]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM_nn hM hr_eps.le)
    (by positivity)).trans (le_max_left _ _)

private lemma cor2Const_le_of_summable (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps / 2))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps / 2))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps / 2))))).re)) :
    ∃ c > 0, ∀ s : ℕ, cor2Const s
      (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
      (fun j : Fin s ↦ CSeq j.1) (fun j : Fin s ↦ rSeq j.1) r eps ≤ c := by
  let lam : ℝ := 1 / (2 * (r - eps / 2))
  have hr_eps2 : 0 < r - eps / 2 := by linarith [heps.1, heps.2]
  have hlam : lam ∈ Ioc (1 / (2 * r)) 1 := ⟨one_div_lt_one_div_of_lt (by linarith)
    (by linarith [heps.1]), (div_le_one (by linarith)).mpr (by linarith [heps.1, heps.2])⟩
  let S := ∑' u : Finset ℕ,
    (γSeq u) ^ lam * ∏ j ∈ u, (2 * (CSeq j) ^ lam * (riemannZeta (2 * r * lam)).re)
  let c₀ : ℝ := (8 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2) *
    (Nat.divisorRpowBoundConst ((eps / 2) / (r - eps / 2))) ^ (r - eps / 2) * S ^ (r - eps / 2)
  refine ⟨max c₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ ?_⟩
  have hM := momentUpperBound_le_of_summable hr hlam γSeq hγ_pos CSeq rSeq hC_pos hr_le
    (by dsimp only [lam]; push_cast; exact hSum) s
  have hM_nn := momentUpperBound_nonneg (s := s) (N := 1)
    (γ := fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
    (C := fun j : Fin s ↦ CSeq j.1) (rVec := fun j : Fin s ↦ rSeq j.1)
    (fun _ ↦ (hγ_pos _).le) (fun j ↦ (hC_pos j.1).le)
    (two_mul_rVec_mul_inv_gt_one (fun j ↦ hr_le j.1) (r - eps / 2) hr_eps2 (by linarith [heps.1]))
  rw [cor2Const_def]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM_nn hM hr_eps2.le)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.divisorRpowBoundConst_pos
      (div_pos (by linarith [heps.1]) hr_eps2)).le _))).trans (le_max_left _ _)

/-- Dimension-independent prime-`N` simplified median QMC bound (`Remark 1`). -/
theorem prob_abs_medianQMC_sub_gt_cor2_prime_le_dimIndep {φ : ℝ → ℝ} [IsProbDensity φ]
    (ψSeq : ℕ → ℝ → ℝ) (hψ_pos : ∀ j t, 0 < ψSeq j t) (hψ_meas : ∀ j, Measurable (ψSeq j))
    (hψ_sc : ∀ s, StrongerCondition φ (fun j : Fin s ↦ ψSeq j.1))
    (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hdecay : ∀ (j : ℕ) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψSeq j) h ≤ CSeq j / |(h : ℝ)| ^ (2 * rSeq j))
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps))))).re)) :
    ∃ c > 0, (∀ s : ℕ, cor2PrimeConst s
        (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
        (fun j : Fin s ↦ CSeq j.1) (fun j : Fin s ↦ rSeq j.1) r eps ≤ c) ∧
      ∀ (s N k : ℕ), Nat.Prime N → Odd k → ∀ {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
          (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
          (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
          iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
          let _ := isPositiveWeight_restrict hψ_pos hψ_meas s
          let _ := isPositiveWeights_restrict hγ_pos s; let _ := hψ_sc s
          ∀ {f : WeightedSobolevSpace φ (fun j ↦ ψSeq j.1)
              (fun u ↦ γSeq (u.map Fin.valEmbedding))}, ‖f‖ ≤ 1 →
            P.real {ω | c / ρ ^ ((1 / 2 : ℝ) + r - eps) * (N : ℝ) ^ (-r + eps) <
              |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
                sobolevIntegralCLM φ _ _ f|} ≤ ρ ^ ((k + 1) / 2) / 4 := by
  obtain ⟨c, hc, hc_le⟩ :=
    cor2PrimeConst_le_of_summable γSeq hγ_pos hr heps CSeq rSeq hC_pos hr_le hSum
  refine ⟨c, hc, hc_le, fun s N k hN hk ρ hρ Ω _ P Z Δ hZ hΔ hIndPairs hIndEach ↦ ?_⟩
  intro _ _ _ f hf; have _ : NeZero N := ⟨hN.ne_zero⟩
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  let γs := fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding)
  have hprob := prob_abs_medianQMC_sub_gt_cor2_prime_le (s := s) (N := N) (k := k) hN hk (φ := φ)
    (ψ := fun j : Fin s ↦ ψSeq j.1) (γ := γs) hr heps hρ (fun j ↦ hC_pos j.1)
    (fun j ↦ hr_le j.1) (fun j {h} hh ↦ hdecay j.1 hh) hZ hΔ hIndPairs hIndEach hf
  exact (measureReal_mono fun _ hω ↦ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hc_le s) (Real.rpow_nonneg hρ.1.le _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_lt
      hω).trans hprob

/-- Dimension-independent general-`N` simplified median QMC bound (`Remark 1`). -/
theorem prob_abs_medianQMC_sub_gt_cor2_le_dimIndep {φ : ℝ → ℝ} [IsProbDensity φ]
    (ψSeq : ℕ → ℝ → ℝ) (hψ_pos : ∀ j t, 0 < ψSeq j t) (hψ_meas : ∀ j, Measurable (ψSeq j))
    (hψ_sc : ∀ s, StrongerCondition φ (fun j : Fin s ↦ ψSeq j.1))
    (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hdecay : ∀ (j : ℕ) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψSeq j) h ≤ CSeq j / |(h : ℝ)| ^ (2 * rSeq j))
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps / 2))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps / 2))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps / 2))))).re)) :
    ∃ c > 0, (∀ s : ℕ, cor2Const s
        (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding))
        (fun j : Fin s ↦ CSeq j.1) (fun j : Fin s ↦ rSeq j.1) r eps ≤ c) ∧
      ∀ (s N k : ℕ), 1 ≤ N → Odd k → ∀ {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
          (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
          (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
          iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
          let _ := isPositiveWeight_restrict hψ_pos hψ_meas s
          let _ := isPositiveWeights_restrict hγ_pos s; let _ := hψ_sc s
          ∀ {f : WeightedSobolevSpace φ (fun j ↦ ψSeq j.1)
              (fun u ↦ γSeq (u.map Fin.valEmbedding))}, ‖f‖ ≤ 1 →
            P.real {ω | c / ρ ^ ((1 / 2 : ℝ) + r - eps / 2) * (N : ℝ) ^ (-r + eps) <
              |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
                sobolevIntegralCLM φ _ _ f|} ≤ ρ ^ ((k + 1) / 2) / 4 := by
  obtain ⟨c, hc, hc_le⟩ :=
    cor2Const_le_of_summable γSeq hγ_pos hr heps CSeq rSeq hC_pos hr_le hSum
  refine ⟨c, hc, hc_le, fun s N k hN hk ρ hρ Ω _ P Z Δ hZ hΔ hIndPairs hIndEach ↦ ?_⟩
  intro _ _ _ f hf; have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  let γs := fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding)
  have hprob := prob_abs_medianQMC_sub_gt_cor2_le (s := s) (N := N) (k := k) hN hk (φ := φ)
    (ψ := fun j : Fin s ↦ ψSeq j.1) (γ := γs) hr heps hρ (fun j ↦ hC_pos j.1)
    (fun j ↦ hr_le j.1) (fun j {h} hh ↦ hdecay j.1 hh) hZ hΔ hIndPairs hIndEach hf
  exact (measureReal_mono fun _ hω ↦ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hc_le s) (Real.rpow_nonneg hρ.1.le _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_lt
      hω).trans hprob

/-- Uniform-in-dimension bound on `sobolevL2EmbeddingConst`. -/
theorem sobolevL2EmbeddingConst_le_of_summable (φ : ℝ → ℝ) (ψSeq : ℕ → ℝ → ℝ)
    (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    (hSum : Summable fun u : Finset ℕ ↦ γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)) (s : ℕ) :
    sobolevL2EmbeddingConst φ (fun j : Fin s ↦ ψSeq j.1)
        (fun u : Finset (Fin s) ↦ γSeq (u.map Fin.valEmbedding)) ≤
      ∑' u : Finset ℕ, γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j) := by
  let e : Finset (Fin s) ↪ Finset ℕ :=
    ⟨fun u ↦ u.map Fin.valEmbedding, Finset.map_injective Fin.valEmbedding⟩
  let f : Finset ℕ → ℝ := fun u ↦ γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)
  rw [sobolevL2EmbeddingConst_def]
  calc ∑ u : Finset (Fin s), γSeq (u.map Fin.valEmbedding) * ∏ j ∈ u, sobolevL2Const φ (ψSeq j.1)
      = ∑ u : Finset (Fin s), f (e u) := Finset.sum_congr rfl fun u _ ↦ by
        simp [f, e, Finset.prod_map]
    _ = ∑ v ∈ (Finset.univ : Finset (Finset (Fin s))).map e, f v := (Finset.sum_map _ e f).symm
    _ ≤ ∑' v : Finset ℕ, f v := hSum.sum_le_tsum _ fun v _ ↦
        mul_nonneg (hγ_pos v).le (Finset.prod_nonneg fun _ _ ↦ sobolevL2Const_nonneg _ _)

private lemma mae_dimIndep_combine {r eps N_real err C_s cB denom T L SL2 : ℝ}
    (hr : 1 / 2 < r) (heps : eps ∈ Ioc 0 (r - 1 / 2)) (hdenom : 0 < denom) (hN_nn : 0 ≤ N_real)
    (hL_le : L ≤ SL2) (hC_le : C_s ≤ cB) (hT : T ≤ 2 * r / (eps * Real.log 2) * N_real)
    (herr : err ≤ C_s / denom * N_real + T * Real.sqrt L) :
    err ≤ max (cB / denom + (2 * r / (eps * Real.log 2)) * Real.sqrt SL2) 1 * N_real := by
  have hsqrt_le : Real.sqrt L ≤ Real.sqrt SL2 := Real.sqrt_le_sqrt hL_le
  have hT_nn : 0 ≤ 2 * r / (eps * Real.log 2) * N_real := mul_nonneg (div_nonneg (by linarith)
    (mul_nonneg heps.1.le (Real.log_pos (by norm_num)).le)) hN_nn
  have hL_nn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  calc err ≤ cB / denom * N_real + (2 * r / (eps * Real.log 2) * N_real) * Real.sqrt SL2 :=
        herr.trans (by gcongr)
    _ = (cB / denom + (2 * r / (eps * Real.log 2)) * Real.sqrt SL2) * N_real := by ring
    _ ≤ max (cB / denom + (2 * r / (eps * Real.log 2)) * Real.sqrt SL2) 1 * N_real := by
        gcongr; exact le_max_left _ _

/-- Dimension-independent $O(N^{-r + \varepsilon})$ $L^1$ convergence for prime `N`. -/
theorem mae_medianQMC_sub_rate_le_prime_dimIndep {φ : ℝ → ℝ} [IsProbDensity φ]
    (ψSeq : ℕ → ℝ → ℝ) (hψ_pos : ∀ j t, 0 < ψSeq j t) (hψ_meas : ∀ j, Measurable (ψSeq j))
    (hψ_sc : ∀ s, StrongerCondition φ (fun j : Fin s ↦ ψSeq j.1))
    (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hdecay : ∀ (j : ℕ) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψSeq j) h ≤ CSeq j / |(h : ℝ)| ^ (2 * rSeq j))
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps))))).re))
    (hSumL2 : Summable fun u : Finset ℕ ↦ γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)) :
    ∃ c > 0, ∀ (s N k : ℕ), Nat.Prime N → Odd k →
      (4 : ℝ) * ⌈r * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        let _ := isPositiveWeight_restrict hψ_pos hψ_meas s
        let _ := isPositiveWeights_restrict hγ_pos s; let _ := hψ_sc s
        ∀ {f : WeightedSobolevSpace φ (fun j ↦ ψSeq j.1)
            (fun u ↦ γSeq (u.map Fin.valEmbedding))}, ‖f‖ ≤ 1 →
          ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
            sobolevIntegralCLM φ _ _ f| ∂P ≤ c * (N : ℝ) ^ (-r + eps) := by
  obtain ⟨cB, _, hcB_le⟩ :=
    cor2PrimeConst_le_of_summable γSeq hγ_pos hr heps CSeq rSeq hC_pos hr_le hSum
  let SL2 := ∑' u : Finset ℕ, γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)
  refine ⟨max (cB / (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + r - eps) +
      (2 * r / (eps * Real.log 2)) * Real.sqrt SL2) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun s N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach ↦ ?_⟩
  intro _ _ _ f hf
  exact mae_dimIndep_combine hr heps (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (sobolevL2EmbeddingConst_le_of_summable φ ψSeq γSeq hγ_pos hSumL2 s) (hcB_le s)
    (half_rpow_quarter_mul_sqrt_le hr heps hN.one_le hk.pos hk_log)
    (mae_medianQMC_sub_le_prime (s := s) (N := N) (k := k) hN hk (φ := φ)
      (ψ := fun j : Fin s ↦ ψSeq j.1) (γ := fun u ↦ γSeq (u.map Fin.valEmbedding))
      hr heps ⟨by norm_num, by norm_num⟩ (fun j ↦ hC_pos j.1) (fun j ↦ hr_le j.1)
      (fun j {h} hh ↦ hdecay j.1 hh) hZ hΔ hIndPairs hIndEach hf)

/-- Dimension-independent $O(N^{-r + \varepsilon})$ $L^1$ convergence for `N ≥ 1`. -/
theorem mae_medianQMC_sub_rate_le_dimIndep {φ : ℝ → ℝ} [IsProbDensity φ]
    (ψSeq : ℕ → ℝ → ℝ) (hψ_pos : ∀ j t, 0 < ψSeq j t) (hψ_meas : ∀ j, Measurable (ψSeq j))
    (hψ_sc : ∀ s, StrongerCondition φ (fun j : Fin s ↦ ψSeq j.1))
    (γSeq : Finset ℕ → ℝ) (hγ_pos : ∀ u, 0 < γSeq u)
    {r eps : ℝ} (hr : (1 / 2 : ℝ) < r) (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2))
    (CSeq rSeq : ℕ → ℝ) (hC_pos : ∀ j, 0 < CSeq j) (hr_le : ∀ j, r ≤ rSeq j)
    (hdecay : ∀ (j : ℕ) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψSeq j) h ≤ CSeq j / |(h : ℝ)| ^ (2 * rSeq j))
    (hSum : Summable fun u : Finset ℕ ↦
      (γSeq u) ^ (1 / (2 * (r - eps / 2))) * ∏ j ∈ u, (2 * (CSeq j) ^ (1 / (2 * (r - eps / 2))) *
        (riemannZeta (2 * r * (1 / (2 * (r - eps / 2))))).re))
    (hSumL2 : Summable fun u : Finset ℕ ↦ γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)) :
    ∃ c > 0, ∀ (s N k : ℕ), 1 ≤ N → Odd k →
      (4 : ℝ) * ⌈r * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        let _ := isPositiveWeight_restrict hψ_pos hψ_meas s
        let _ := isPositiveWeights_restrict hγ_pos s; let _ := hψ_sc s
        ∀ {f : WeightedSobolevSpace φ (fun j ↦ ψSeq j.1)
            (fun u ↦ γSeq (u.map Fin.valEmbedding))}, ‖f‖ ≤ 1 →
          ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f -
            sobolevIntegralCLM φ _ _ f| ∂P ≤ c * (N : ℝ) ^ (-r + eps) := by
  obtain ⟨cB, _, hcB_le⟩ :=
    cor2Const_le_of_summable γSeq hγ_pos hr heps CSeq rSeq hC_pos hr_le hSum
  let SL2 := ∑' u : Finset ℕ, γSeq u * ∏ j ∈ u, sobolevL2Const φ (ψSeq j)
  refine ⟨max (cB / (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2) +
      (2 * r / (eps * Real.log 2)) * Real.sqrt SL2) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun s N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach ↦ ?_⟩
  intro _ _ _ f hf
  exact mae_dimIndep_combine hr heps (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (sobolevL2EmbeddingConst_le_of_summable φ ψSeq γSeq hγ_pos hSumL2 s) (hcB_le s)
    (half_rpow_quarter_mul_sqrt_le hr heps hN hk.pos hk_log)
    (mae_medianQMC_sub_le (s := s) (N := N) (k := k) hN hk (φ := φ)
      (ψ := fun j : Fin s ↦ ψSeq j.1) (γ := fun u ↦ γSeq (u.map Fin.valEmbedding))
      hr heps ⟨by norm_num, by norm_num⟩ (fun j ↦ hC_pos j.1) (fun j ↦ hr_le j.1)
      (fun j {h} hh ↦ hdecay j.1 hh) hZ hΔ hIndPairs hIndEach hf)

/-- When `r ∈ (1/2, 1]`, odd `k ≥ 4 ⌈log_2 N⌉ - 1` suffices for the optimal $L^1$ rate. -/
theorem mae_medianQMC_sub_rate_le_of_r_le_one {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ]
    [StrongerCondition φ ψ] {r eps : ℝ} (hr : r ∈ Ioc (1 / 2 : ℝ) 1)
    (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j)
    (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j)) :
    ∃ c > 0, ∀ (N k : ℕ), 1 ≤ N → Odd k → (4 : ℝ) * ⌈Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        ∀ {f : WeightedSobolevSpace φ ψ γ}, ‖f‖ ≤ 1 →
        ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
          c * (N : ℝ) ^ (-r + eps) := by
  obtain ⟨c, hc, hrate⟩ := mae_medianQMC_sub_rate_le (φ := φ) (ψ := ψ) (γ := γ)
    hr.1 heps hC hrVec hdecay
  refine ⟨c, hc, fun N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  have hceil : (⌈r * Real.logb 2 N⌉ : ℝ) ≤ ⌈Real.logb 2 N⌉ := by
    exact_mod_cast Int.ceil_mono
      (mul_le_of_le_one_left (Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)) hr.2)
  exact hrate N k hN hk (by linarith) hZ hΔ hIndPairs hIndEach hf

private lemma half_rpow_quarter_mul_sqrt_le_const {k : ℕ} (hk : 1 ≤ k) :
    ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k ≤ 2 / Real.log 2 := by
  have hpow1 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
    (show (1 / 4 : ℝ) * k ≤ ((k : ℝ) + 1) / 4 by linarith)
  have hcore := half_rpow_mul_sqrt_le (c := 1 / 4) (by norm_num) hk
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k
      ≤ ((1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * k) * Real.sqrt k) / 2 := by
        rw [div_mul_eq_mul_div]; gcongr
    _ ≤ (1 / ((1 / 4 : ℝ) * Real.log 2)) / 2 := by gcongr
    _ = 2 / Real.log 2 := by field_simp [hlog2.ne']; ring

/-- For any `r > 1/2` and any schedule `h : ℕ → [1, ∞)` tending to `∞`, taking odd
`k ≥ 4 ⌈h(N) log_2 N⌉ - 1` achieves the optimal $O(N^{-r + \varepsilon})$ $L^1$ rate. -/
theorem mae_medianQMC_sub_rate_le_of_tendsto {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ]
    [StrongerCondition φ ψ] {r eps : ℝ} (hr : (1 / 2 : ℝ) < r)
    (heps : eps ∈ Ioc (0 : ℝ) (r - 1 / 2)) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j)
    (hrVec : ∀ j, r ≤ rVec j) (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {h : ℕ → ℝ} (_hh_ge : ∀ n, 1 ≤ h n) (hh_tend : Filter.Tendsto h Filter.atTop Filter.atTop) :
    ∃ c > 0, ∀ (N k : ℕ), 1 ≤ N → Odd k → (4 : ℝ) * ⌈h N * Real.logb 2 N⌉ - 1 ≤ (k : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ},
        (∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P) →
        (∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P) →
        iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P → (∀ l, IndepFun (Z l) (Δ l) P) →
        ∀ {f : WeightedSobolevSpace φ ψ γ}, ‖f‖ ≤ 1 →
        ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P ≤
          c * (N : ℝ) ^ (-r + eps) := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hh_tend (Filter.mem_atTop r))
  obtain ⟨c₀, hc₀, hrate⟩ := mae_medianQMC_sub_rate_le (φ := φ) (ψ := ψ) (γ := γ)
    hr heps hC hrVec hdecay
  let N₀ : ℕ := max N₁ 2
  let c₁ : ℝ := cor2Const s γ C rVec r eps / (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + r - eps / 2)
  let c₂ : ℝ := (2 / Real.log 2) * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) *
    (N₀ : ℝ) ^ (r - eps)
  refine ⟨max c₀ (c₁ + c₂), lt_of_lt_of_le hc₀ (le_max_left _ _),
    fun N k hN hk hk_log Ω _ P Z Δ hZ hΔ hIndPairs hIndEach f hf ↦ ?_⟩
  by_cases hbig : N₀ ≤ N
  · have hceil : (⌈r * Real.logb 2 N⌉ : ℝ) ≤ ⌈h N * Real.logb 2 N⌉ := by
      exact_mod_cast Int.ceil_mono (mul_le_mul_of_nonneg_right
        (hN₁ N ((le_max_left N₁ 2).trans hbig))
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)))
    exact (hrate N k hN hk (by linarith) hZ hΔ hIndPairs hIndEach hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  · have hmae := mae_medianQMC_sub_le (ρ := 1 / 2) hN hk hr heps ⟨by norm_num, by norm_num⟩
      hC hrVec hdecay hZ hΔ hIndPairs hIndEach hf
    have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
    have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) ^ (r - eps) * (N : ℝ) ^ (-r + eps) := by
      have hrpow_le : (N₀ : ℝ) ^ (-r + eps) ≤ (N : ℝ) ^ (-r + eps) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN)
          (by exact_mod_cast (not_le.mp hbig).le) (by linarith [heps.1, heps.2])
      have hone : (N₀ : ℝ) ^ (r - eps) * (N₀ : ℝ) ^ (-r + eps) = 1 := by
        rw [← Real.rpow_add hN₀_pos, show (r - eps) + (-r + eps) = 0 by ring, Real.rpow_zero]
      exact hone.symm.trans_le (mul_le_mul_of_nonneg_left hrpow_le
        (Real.rpow_nonneg hN₀_pos.le _))
    have h0 : 0 ≤ (2 / Real.log 2) * Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) :=
      mul_nonneg (div_nonneg zero_le_two (Real.log_pos (by norm_num)).le) (Real.sqrt_nonneg _)
    have h2_le : ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
          Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) ≤ c₂ * (N : ℝ) ^ (-r + eps) :=
      ((mul_le_mul_of_nonneg_right (half_rpow_quarter_mul_sqrt_le_const hk.pos)
        (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_right h0 h1_le)).trans_eq
        (by dsimp [c₂]; ring)
    calc ∫ ω, |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f| ∂P
        ≤ c₁ * (N : ℝ) ^ (-r + eps) + ((1 / 2 : ℝ) ^ (((k : ℝ) + 1) / 4) / 2) * Real.sqrt k *
            Real.sqrt (sobolevL2EmbeddingConst φ ψ γ) := hmae
      _ ≤ (c₁ + c₂) * (N : ℝ) ^ (-r + eps) := by rw [add_mul]; gcongr
      _ ≤ max c₀ (c₁ + c₂) * (N : ℝ) ^ (-r + eps) := by gcongr; exact le_max_right _ _

end Remarks

/-! ### Part 3: Formalized Errata Counterexamples -/

section Errata

private lemma stdGaussian_exp_decay :
    ∀ (_j : Fin 1) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff stdGaussianDensity (expWeight 1 1) h ≤
        gaussianExpFourierConst 1 1 (1 / 4) / |(h : ℝ)| ^ (2 * (3 / 4 : ℝ)) := fun _ _ hh ↦ by
  have h1 := thetaFourierCoeff_stdGaussian_exp_le
    (c := 1) (α := 1) (η := 1 / 4) one_pos zero_le_one (by norm_num) (by norm_num) hh
  rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h1

private lemma prod_fst_snd_laws {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    HasLaw Prod.fst μ (μ.prod ν) ∧ HasLaw Prod.snd ν (μ.prod ν) ∧
      IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  refine ⟨⟨measurable_fst.aemeasurable, by simp⟩, ⟨measurable_snd.aemeasurable, by simp⟩, ?_⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
  rw [show (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) = A ×ˢ B from by ext ⟨a, b⟩; simp,
    show (Prod.fst : α × β → α) ⁻¹' A = A ×ˢ univ from by ext ⟨a, b⟩; simp,
    show (Prod.snd : α × β → β) ⁻¹' B = univ ×ˢ B from by ext ⟨a, b⟩; simp]
  simp [Measure.prod_prod]

/-- Counterexample showing that the weak `≥` single-sample bound fails at `f = 0`. -/
theorem erratum_thm2_ge_at_zero :
    let φ := stdGaussianDensity; let ψ : Fin 1 → ℝ → ℝ := fun _ t ↦ expWeight 1 1 t
    let γ : Finset (Fin 1) → ℝ := fun _ ↦ 1
    let _ : IsPositiveWeight ψ := isPositiveWeight_expWeight (fun _ ↦ one_pos)
    let _ : IsPositiveWeights γ := ⟨fun _ ↦ one_pos⟩
    let _ : StrongerCondition φ ψ := strongerCondition_stdGaussian_exp (fun _ ↦ one_ne_zero)
    let μZ := coprimeVectorMeasure 1 2
    let μΔ := (volume : Measure (Fin 1 → ℝ)).restrict (QMC.unitCube 1); let P := μZ.prod μΔ
    let Z : (Fin 1 → ℕ) × (Fin 1 → ℝ) → Fin 1 → ℕ := Prod.fst
    let Δ : (Fin 1 → ℕ) × (Fin 1 → ℝ) → Fin 1 → ℝ := Prod.snd
    let δ₁ : ℝ := 1 / 4; let δ₂ : ℝ := 1 / 4; let f : WeightedSobolevSpace φ ψ γ := 0
    (∀ (j : Fin 1) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤
        gaussianExpFourierConst 1 1 (1 / 4) / |(h : ℝ)| ^ (2 * (3 / 4 : ℝ))) ∧
    HasLaw Z μZ P ∧ HasLaw Δ μΔ P ∧ IndepFun Z Δ P ∧
      δ₁ ∈ Ioo (0 : ℝ) 1 ∧ δ₂ ∈ Ioo (0 : ℝ) 1 ∧
      δ₁ + δ₂ < P.real {ω | cor1Eps 1 2 γ (fun _ ↦ gaussianExpFourierConst 1 1 (1 / 4))
          (fun _ ↦ 3 / 4) δ₂ 1 * ‖f‖ / Real.sqrt δ₁ ≤
        |shiftedLatticeQMC 2 φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} := by
  intro φ ψ γ _ _ _ μZ μΔ P Z Δ δ₁ δ₂ f
  have _ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  obtain ⟨hZ, hΔ, hInd⟩ := prod_fst_snd_laws μZ μΔ
  refine ⟨stdGaussian_exp_decay, hZ, hΔ, hInd, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show {ω : (Fin 1 → ℕ) × (Fin 1 → ℝ) | _} = Set.univ from by ext ω; simp [f],
    measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- Degenerate boundary witness at `s = 0` (`Fin 0`, outside the paper's standing `s ≥ 1`
convention), showing why the weak `≥` single-sample bound in Lean requires an explicit `1 ≤ s`
guard even when `f ≠ 0`. -/
theorem erratum_thm2_ge_dim_zero :
    let φ := stdGaussianDensity; let ψ : Fin 0 → ℝ → ℝ := Fin.elim0
    let γ : Finset (Fin 0) → ℝ := fun _ ↦ 1
    let _ : IsPositiveWeight ψ := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    let _ : IsPositiveWeights γ := ⟨fun _ ↦ one_pos⟩
    let _ : StrongerCondition φ ψ := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    let μZ := coprimeVectorMeasure 0 2
    let μΔ := (volume : Measure (Fin 0 → ℝ)).restrict (QMC.unitCube 0); let P := μZ.prod μΔ
    let Z : (Fin 0 → ℕ) × (Fin 0 → ℝ) → Fin 0 → ℕ := Prod.fst
    let Δ : (Fin 0 → ℕ) × (Fin 0 → ℝ) → Fin 0 → ℝ := Prod.snd
    let δ₁ : ℝ := 1 / 4; let δ₂ : ℝ := 1 / 4
    let f : WeightedSobolevSpace φ ψ γ := RKHS.kerFun (WeightedSobolevSpace φ ψ γ) Fin.elim0 1
    f ≠ 0 ∧ HasLaw Z μZ P ∧ HasLaw Δ μΔ P ∧ IndepFun Z Δ P ∧
      δ₁ ∈ Ioo (0 : ℝ) 1 ∧ δ₂ ∈ Ioo (0 : ℝ) 1 ∧
      δ₁ + δ₂ < P.real {ω | cor1Eps 0 2 γ Fin.elim0 Fin.elim0 δ₂ 1 * ‖f‖ / Real.sqrt δ₁ ≤
        |shiftedLatticeQMC 2 φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} := by
  intro φ ψ γ _ _ _ μZ μΔ P Z Δ δ₁ δ₂ f
  have _ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  obtain ⟨hZ, hΔ, hInd⟩ := prod_fst_snd_laws μZ μΔ
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hker := congr_arg (fun g : WeightedSobolevSpace φ ψ γ ↦ g Fin.elim0) h0
    rw [RKHS.kerFun_apply, kernel_weightedSobolevSpace, sobolevKernelMatrix_apply,
      sobolevKernel_def, show (Finset.univ : Finset (Finset (Fin 0))) = {∅} from by
        ext u; exact iff_of_true (Finset.mem_univ u) (by simp [Subsingleton.elim u ∅]),
      Finset.sum_singleton, Finset.prod_empty, mul_one] at hker
    simp [γ] at hker
  refine ⟨hf_ne, hZ, hΔ, hInd, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hI : sobolevIntegralCLM φ ψ γ f = f Fin.elim0 := by
    rw [sobolevIntegralCLM_apply, show (fun y : Fin 0 → ℝ ↦ f y) = fun _ ↦ f Fin.elim0 from
        funext fun y ↦ congrArg f (Subsingleton.elim y Fin.elim0),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [show {ω : (Fin 0 → ℕ) × (Fin 0 → ℝ) | _} = Set.univ from ?_,
    measureReal_def, measure_univ, ENNReal.toReal_one]
  · norm_num
  · ext ω; simp [hI]

/-- Counterexample showing that the weak `≥` median QMC probabilistic bound fails at `f = 0`. -/
theorem erratum_thm3_ge_at_zero :
    let φ := stdGaussianDensity; let ψ : Fin 1 → ℝ → ℝ := fun _ t ↦ expWeight 1 1 t
    let γ : Finset (Fin 1) → ℝ := fun _ ↦ 1
    let _ : IsPositiveWeight ψ := isPositiveWeight_expWeight (fun _ ↦ one_pos)
    let _ : IsPositiveWeights γ := ⟨fun _ ↦ one_pos⟩
    let _ : StrongerCondition φ ψ := strongerCondition_stdGaussian_exp (fun _ ↦ one_ne_zero)
    let μZ := coprimeVectorMeasure 1 2
    let μΔ := (volume : Measure (Fin 1 → ℝ)).restrict (QMC.unitCube 1)
    let P := Measure.pi (fun _ : Fin 3 ↦ μZ.prod μΔ)
    let Z : Fin 3 → (Fin 3 → (Fin 1 → ℕ) × (Fin 1 → ℝ)) → Fin 1 → ℕ := fun l ω ↦ (ω l).1
    let Δ : Fin 3 → (Fin 3 → (Fin 1 → ℕ) × (Fin 1 → ℝ)) → Fin 1 → ℝ := fun l ω ↦ (ω l).2
    let δ₁ : ℝ := 1 / 16; let δ₂ : ℝ := 1 / 16; let f : WeightedSobolevSpace φ ψ γ := 0
    (∀ (j : Fin 1) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤
        gaussianExpFourierConst 1 1 (1 / 4) / |(h : ℝ)| ^ (2 * (3 / 4 : ℝ))) ∧
    (∀ l, HasLaw (Z l) μZ P) ∧ (∀ l, HasLaw (Δ l) μΔ P) ∧
      iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P ∧ (∀ l, IndepFun (Z l) (Δ l) P) ∧
      δ₁ ∈ Ioo (0 : ℝ) 1 ∧ δ₂ ∈ Ioo (0 : ℝ) 1 ∧ δ₁ + δ₂ < 1 / 4 ∧
      (2 : ℝ) ^ (3 - 1) * (δ₁ + δ₂) ^ ((3 + 1) / 2) <
        P.real {ω | cor1Eps 1 2 γ (fun _ ↦ gaussianExpFourierConst 1 1 (1 / 4))
            (fun _ ↦ 3 / 4) δ₂ 1 * ‖f‖ / Real.sqrt δ₁ ≤
          |medianQMC 2 φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} := by
  intro φ ψ γ _ _ _ μZ μΔ P Z Δ δ₁ δ₂ f
  have _ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  obtain ⟨hZ₀, hΔ₀, _⟩ := prod_fst_snd_laws μZ μΔ
  let eval : Fin 3 → (Fin 3 → (Fin 1 → ℕ) × (Fin 1 → ℝ)) → (Fin 1 → ℕ) × (Fin 1 → ℝ) :=
    fun l ω ↦ ω l
  have heval := fun l : Fin 3 ↦ measurePreserving_eval (fun _ : Fin 3 ↦ μZ.prod μΔ) l
  have hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P := by
    simpa [Z, Δ] using iIndepFun_pi (μ := fun _ : Fin 3 ↦ μZ.prod μΔ)
      (X := fun _ (x : (Fin 1 → ℕ) × (Fin 1 → ℝ)) ↦ x) (fun _ ↦ aemeasurable_id)
  refine ⟨stdGaussian_exp_decay,
    fun l ↦ ⟨(measurable_fst.comp (measurable_pi_apply l)).aemeasurable, by
      rw [show Z l = Prod.fst ∘ eval l from rfl, ← Measure.map_map measurable_fst
        (measurable_pi_apply l), (heval l).map_eq, hZ₀.map_eq]⟩,
    fun l ↦ ⟨(measurable_snd.comp (measurable_pi_apply l)).aemeasurable, by
      rw [show Δ l = Prod.snd ∘ eval l from rfl, ← Measure.map_map measurable_snd
        (measurable_pi_apply l), (heval l).map_eq, hΔ₀.map_eq]⟩,
    hIndPairs, fun l ↦ ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_⟩
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
    rw [show Z l ⁻¹' A ∩ Δ l ⁻¹' B = eval l ⁻¹' (A ×ˢ B) from by ext; simp [eval, Z, Δ],
      show Z l ⁻¹' A = eval l ⁻¹' (A ×ˢ univ) from by ext; simp [eval, Z],
      show Δ l ⁻¹' B = eval l ⁻¹' (univ ×ˢ B) from by ext; simp [eval, Δ],
      (heval l).measure_preimage (hA.prod hB).nullMeasurableSet,
      (heval l).measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet,
      (heval l).measure_preimage (MeasurableSet.univ.prod hB).nullMeasurableSet]
    simp [Measure.prod_prod]
  · rw [show {ω : Fin 3 → (Fin 1 → ℕ) × (Fin 1 → ℝ) | _} = Set.univ from by ext ω; simp [f],
      measureReal_def, measure_univ, ENNReal.toReal_one]
    norm_num

/-- Refutation of the composite-`N` totient-exponent step: for any `p > 0`, `φ(N)^{-p}` is not
bounded above by `C * N^{-p}` uniformly over `N ≥ 2`. -/
theorem erratum_cor2_totient_rpow {p : ℝ} (hp : 0 < p) :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → (N.totient : ℝ) ^ (-p) ≤ C * (N : ℝ) ^ (-p) := by
  rintro ⟨C, hC⟩; apply not_exists_div_totient_le_const
  refine ⟨(max C 1) ^ (1 / p), fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · norm_num; exact Real.one_le_rpow (le_max_right C 1) (by positivity)
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have htot_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hN)
    have hbound := hC N hN2
    rw [Real.rpow_neg htot_pos.le, Real.rpow_neg hN_pos.le, ← Real.inv_rpow htot_pos.le,
      ← Real.inv_rpow hN_pos.le] at hbound
    have hdiv_pow : ((N : ℝ) / (N.totient : ℝ)) ^ p ≤ max C 1 := by
      rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (inv_nonneg.mpr htot_pos.le), mul_comm]
      exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans (le_trans (le_of_eq (by
        rw [Real.inv_rpow hN_pos.le]; field_simp [(Real.rpow_pos_of_pos hN_pos p).ne']))
        (le_max_left _ _))
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hN_pos.le htot_pos.le) p)
      hdiv_pow (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul (div_nonneg hN_pos.le htot_pos.le), mul_one_div_cancel hp.ne',
      Real.rpow_one] at hrpow

end Errata

end Papers.arxiv_2503_05334
