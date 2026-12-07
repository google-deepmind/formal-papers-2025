module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.TractabilityBase

import Mathlib.NumberTheory.Bertrand

/-!
# Dimension Dependence and Tractability of Median Lattice `L_2`-Approximation

This module builds on `Papers.arxiv_2501_15331.TractabilityBase` to formalize polynomial
tractability of the randomized median rank-1 lattice `L_2`-approximation algorithm on weighted
Korobov spaces (`arXiv:2501.15331v3`) under
`limsup_{d → ∞} (∑_{j ≤ d} γ_j^{1/(2α)}) / log d < ∞`, together with its unit-ball
specialization and explicit counterexamples showing that `‖f‖^2` cannot be replaced by unsquared
`‖f‖` outside the closed unit ball.

## Main declarations

- `Papers.arxiv_2501_15331.thm_error_bound_limsup_div_log`,
  `Papers.arxiv_2501_15331.thm_error_bound_limsup_div_log_unitBall`: polynomial-in-`d`
  tractability theorems under `limsup_{d → ∞} (∑_{j < d} γ_j^{1/(2α)}) / log d < ∞` and
  unit-ball specialization.
- `Papers.arxiv_2501_15331.exampleSummableWeights`,
  `Papers.arxiv_2501_15331.counterexample_unsquared_norm_any_prime_odd`,
  `Papers.arxiv_2501_15331.counterexample_unsquared_norm_thm_error_bound_summable_family`:
  explicit counterexamples showing that `‖f‖^2` cannot be replaced by unsquared `‖f‖` outside the
  unit ball.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{sec:tractability}`, `\label{thm:error_bound}`.

## Formalization notes

- In `arXiv:2501.15331v3`, display `\label{eq:err_bound}` and both items of
  `\label{thm:error_bound}` write unsquared `‖f‖_{d,α,γ}` on the right-hand side of a bound for the
  squared `L_2` error `[err(f, L_2, A^{rand})]^2`, whereas the preceding display in
  `\label{sec:tractability}` (substituting `\label{cor:error_bound}`) carries `‖f‖_{d,α,γ}^2`. On
  the closed unit ball `‖f‖_{d,α,γ} ≤ 1`, `‖f‖_{d,α,γ}^2 ≤ ‖f‖_{d,α,γ}` so the printed unsquared
  inequality holds verbatim (`exists_prime_odd_err_bound_weightSum_unitBall`,
  `thm_error_bound_summable_unitBall`, `thm_error_bound_limsup_div_log_unitBall`). For general
  `f ∈ ℋ_{d,α,γ}` of arbitrary norm, scaling homogeneity requires `‖f‖_{d,α,γ}^2`; the unsquared
  form fails for functions of sufficiently large norm under all standing assumptions of the paper
  (`counterexample_unsquared_norm_any_prime_odd`,
  `counterexample_unsquared_norm_thm_error_bound_summable_family`).
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC

namespace Papers.arxiv_2501_15331

/-! ### 1. Polynomial-in-`d` tractability under logarithmic weight-sum growth -/

private lemma thm_error_bound_limsup_div_log_dim_one {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1) {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ D p_poly C_poly : ℝ, C₁ ≤ C_poly → ∀ N₀ : ℕ,
      ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
        (N : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * ((1 : ℕ) : ℝ) ^ p_poly) ∧
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin 1 ↦ γ j)) α
          (fun j : Fin 1 ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
        ∀ f : KorobovSpace 1 α (fun j : Fin 1 ↦ γ j),
          1 - δ ≤ (medianLatticeMeasure R N 1).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin 1 ↦ γ j)) α
                  (fun j : Fin 1 ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSum α (fun j : Fin 1 ↦ γ j)) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                ((1 : ℕ) : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) * (N : ℝ) ^ (2 * α * η)} := by
  let γ₁ : Fin 1 → ℝ := fun j ↦ γ j
  have hG₁_pos : 0 < korobovWeightSum α γ₁ := korobovWeightSum_pos le_rfl fun j ↦ (hγ j).1
  let τ₁ : ℝ := η / korobovWeightSum α γ₁
  have hτ₁_pos : 0 < τ₁ := div_pos hη.1 hG₁_pos
  obtain ⟨Ka, _, hKa⟩ := exists_korobovProdFactor_le_rpow_half (d := 1) (τ := τ₁) (α := α)
    (γ := γ₁) hτ₁_pos.le (fun j ↦ (hγ j).1.le) zero_lt_one
  obtain ⟨Kb, hKb1, hKb⟩ := exists_korobovProdFactor_le_rpow_half (d := 1) (τ := τ₁) (α := α)
    (γ := γ₁) hτ₁_pos.le (fun j ↦ (hγ j).1.le) hη.1
  let E₁ : ℝ := Real.exp ((4 * τ₁⁻¹ + 4) / Real.exp (-1))
  let B₁ : ℝ := max ((Ka * E₁ + 1) ^ 2)
    (max ((Real.exp (τ₁⁻¹) * Kb) ^ (2 / η)) (Real.exp (η⁻¹)))
  let C₁ : ℝ := 2 * ((⌈B₁⌉₊ + 1 : ℕ) : ℝ)
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁, hC₁_pos, fun D p_poly C_poly hC_ge N₀ ↦ ?_⟩
  let M₁ : ℕ := max N₀ (⌈B₁⌉₊ + 1)
  obtain ⟨N₁, hN₁_prime, hM₁_lt, hN₁_le_2M₁⟩ :=
    Nat.exists_prime_lt_and_le_two_mul M₁ (by dsimp only [M₁]; omega)
  have hN₁_0 : N₀ ≤ N₁ := (le_max_left _ _).trans hM₁_lt.le
  have hN₁_ge : B₁ ≤ (N₁ : ℝ) := by
    have hcast : ((⌈B₁⌉₊ + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hM₁_lt.le
    push_cast at hcast; linarith [Nat.le_ceil B₁]
  obtain ⟨R₁, hR₁_odd, hR₁_lo, hR₁_hi, _⟩ := exists_odd_repetitions_coro hN₁_prime.two_le hδ
  let _ : Fact (Nat.Prime N₁) := ⟨hN₁_prime⟩
  have hN₁_1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_prime.one_le
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := zero_lt_one.trans_le hN₁_1
  have hN₁_poly : (N₁ : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * ((1 : ℕ) : ℝ) ^ p_poly) := by
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have h2M₁ : (N₁ : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hN₁_le_2M₁
    rcases le_or_gt N₀ (⌈B₁⌉₊ + 1) with hle | hlt
    · have hM₁_eq : M₁ = ⌈B₁⌉₊ + 1 := max_eq_right hle
      rw [hM₁_eq] at h2M₁
      exact (h2M₁.trans hC_ge).trans (le_max_right _ _)
    · have hM₁_eq : M₁ = N₀ := max_eq_left hlt.le
      rw [hM₁_eq] at h2M₁
      exact h2M₁.trans (le_max_left _ _)
  have hN₁_cond : korobovProdFactor τ₁ α γ₁ (N₁ : ℝ) * E₁ + 1 ≤ (N₁ : ℝ) := by
    have hP := hKa (N₁ : ℝ) hN₁_1; rw [← Real.sqrt_eq_rpow] at hP
    have hsqrt := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hN₁_ge)
    have hE₁_pos : 0 < E₁ := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hP hE₁_pos.le
    nlinarith [Real.mul_self_sqrt hN₁_pos.le, Real.one_le_sqrt.mpr hN₁_1]
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hN₁_star₁ : 1 ≤ korobovNStar N₁ τ₁ α γ₁ :=
    (less_than_c_of_exp_bound hτ₁_pos (fun j ↦ (hγ j).1.le) hc_mem hN₁_cond).1
  have hexp_N₁ : Real.exp (η⁻¹) ≤ (N₁ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN₁_ge
  have hN₁_star₂ : korobovNStar N₁ τ₁ α γ₁ < (N₁ : ℝ) / 2 :=
    korobovNStar_lt_half_of_two_le_mul hN₁_prime.one_le <| by
      nlinarith [two_le_korobovProdFactor_eta_div (α := α) (γ := γ₁) le_rfl hη.1
        (fun j ↦ (hγ j).1) hexp_N₁, Real.one_le_exp (inv_nonneg.mpr hτ₁_pos.le)]
  have hprod_le_eta : Real.exp (τ₁⁻¹) * korobovProdFactor τ₁ α γ₁ (N₁ : ℝ) ≤ (N₁ : ℝ) ^ η := by
    have hr := Real.rpow_le_rpow (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN₁_ge)
      (div_pos hη.1 two_pos).le
    rw [← Real.rpow_mul (by positivity), show 2 / η * (η / 2) = 1 by field_simp [hη.1.ne'],
      Real.rpow_one] at hr
    have hstep1 : Real.exp (τ₁⁻¹) * korobovProdFactor τ₁ α γ₁ (N₁ : ℝ) ≤
        Real.exp (τ₁⁻¹) * (Kb * (N₁ : ℝ) ^ (η / 2)) :=
      mul_le_mul_of_nonneg_left (hKb (N₁ : ℝ) hN₁_1) (Real.exp_pos (τ₁⁻¹)).le
    have hstep2 : Real.exp (τ₁⁻¹) * (Kb * (N₁ : ℝ) ^ (η / 2)) ≤
        (N₁ : ℝ) ^ (η / 2) * (N₁ : ℝ) ^ (η / 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hN₁_pos.le (η / 2))
    exact (hstep1.trans hstep2).trans_eq (by rw [← Real.rpow_add hN₁_pos, add_halves])
  refine ⟨N₁, R₁, hN₁_0, hN₁_prime, hR₁_odd, hN₁_poly, hN₁_star₁, hR₁_hi, fun f ↦ ?_⟩
  refine (cor_error_bound_of_params hα (fun j ↦ hγ j) hN₁_prime hR₁_odd hτ₁_pos hδ.1
    hN₁_star₂ hN₁_cond hR₁_lo hR₁_hi f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq, Nat.cast_one, Real.one_rpow, mul_one] at hω ⊢
  refine hω.trans ?_
  have hP_pos := korobovProdFactor_pos (α := α) hτ₁_pos.le (fun j : Fin 1 ↦ (hγ j).1.le) hN₁_1
  have hpow2α : Real.exp (2 * α * τ₁⁻¹) * (korobovProdFactor τ₁ α γ₁ (N₁ : ℝ)) ^ (2 * α) ≤
      (N₁ : ℝ) ^ (2 * α * η) := by
    have hr := Real.rpow_le_rpow (mul_pos (Real.exp_pos _) hP_pos).le hprod_le_eta
      (by positivity : 0 ≤ 2 * α)
    rwa [Real.mul_rpow (Real.exp_pos _).le hP_pos.le, ← Real.exp_mul, mul_comm (τ₁⁻¹) (2 * α),
      ← Real.rpow_mul hN₁_pos.le, mul_comm η (2 * α)] at hr
  have hC_nn := korobovRateConst_nonneg (α := α) hN₁_prime.two_le hτ₁_pos.le ⟨hδ.1, hδ.2.le⟩
  have hpref_nn : 0 ≤ korobovRateConst N₁ τ₁ δ α * (‖f‖ ^ 2 / ((R₁ * N₁ : ℕ) : ℝ) ^ (2 * α)) :=
    mul_nonneg hC_nn (div_nonneg (sq_nonneg _) (by positivity))
  have hstep := mul_le_mul_of_nonneg_left hpow2α hpref_nn
  rw [mul_assoc]
  exact hstep.trans_eq (by ring)

private lemma thm_error_bound_limsup_div_log_dim_ge_two {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1) {D : ℝ} (hD_pos : 0 < D)
    (hD_bound : ∀ d : ℕ, 2 ≤ d → korobovWeightSum α (fun j : Fin d ↦ γ j) ≤ D * Real.log (d : ℝ))
    {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∃ C₂ p_poly : ℝ, 0 < C₂ ∧ 0 < p_poly ∧
      ∀ d : ℕ, 2 ≤ d → ∀ C_poly : ℝ, C₂ ≤ C_poly → ∀ N₀ : ℕ,
      ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
        (N : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * (d : ℝ) ^ p_poly) ∧
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
          (fun j : Fin d ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
        ∀ f : KorobovSpace d α (fun j : Fin d ↦ γ j),
          1 - δ ≤ (medianLatticeMeasure R N d).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
                  (fun j : Fin d ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                (d : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) * (N : ℝ) ^ (2 * α * η)} := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  let K₁ : ℝ := (4 * Real.exp 1 * η⁻¹ + 1) * D
  have hK₁_pos : 0 < K₁ := mul_pos (by have := hη.1; positivity) hD_pos
  let E₀ : ℝ := Real.exp (4 * Real.exp 1)
  have hE₀_ge1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  let p_poly : ℝ := K₁ / (1 - η)
  have hp_pos : 0 < p_poly := div_pos hK₁_pos h1η
  let C₀ : ℝ := max ((2 * E₀) ^ ((1 - η)⁻¹)) (Real.exp (η⁻¹))
  have hC₀_pos : 0 < C₀ := (Real.exp_pos _).trans_le (le_max_right _ _)
  let C₂ : ℝ := 2 * C₀ + 4
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  refine ⟨C₂, p_poly, hC₂_pos, hp_pos, fun d hd_ge2 C_poly hC_ge N₀ ↦ ?_⟩
  have hd : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd_ge2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd1
  have hdp_ge1 : 1 ≤ (d : ℝ) ^ p_poly := Real.one_le_rpow hd1 hp_pos.le
  let Md : ℕ := max N₀ (⌈C₀ * (d : ℝ) ^ p_poly⌉₊ + 1)
  obtain ⟨N, hN_prime, hMd_lt, hN_le_2Md⟩ :=
    Nat.exists_prime_lt_and_le_two_mul Md (by dsimp only [Md]; omega)
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hMd_lt.le
  let _ : Fact (Nat.Prime N) := ⟨hN_prime⟩
  have hN_ge_C₀ : C₀ * (d : ℝ) ^ p_poly ≤ (N : ℝ) := by
    have h1 : (Md : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMd_lt.le
    have h2 : ((⌈C₀ * (d : ℝ) ^ p_poly⌉₊ + 1 : ℕ) : ℝ) ≤ (Md : ℝ) := by
      exact_mod_cast le_max_right N₀ _
    push_cast at h2; linarith [Nat.le_ceil (C₀ * (d : ℝ) ^ p_poly)]
  have hN_poly : (N : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * (d : ℝ) ^ p_poly) := by
    have h2Md : (N : ℝ) ≤ 2 * (Md : ℝ) := by exact_mod_cast hN_le_2Md
    rcases le_or_gt N₀ (⌈C₀ * (d : ℝ) ^ p_poly⌉₊ + 1) with hle | hlt
    · have hMd_eq : Md = ⌈C₀ * (d : ℝ) ^ p_poly⌉₊ + 1 := max_eq_right hle
      rw [hMd_eq] at h2Md; push_cast at h2Md
      have hceil_lt : (⌈C₀ * (d : ℝ) ^ p_poly⌉₊ : ℝ) < C₀ * (d : ℝ) ^ p_poly + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlin : (N : ℝ) ≤ C₂ * (d : ℝ) ^ p_poly := by dsimp only [C₂]; nlinarith
      exact (hlin.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))).trans
        (le_max_right _ _)
    · have hMd_eq : Md = N₀ := max_eq_left hlt.le
      rw [hMd_eq] at h2Md; exact h2Md.trans (le_max_left _ _)
  let γd : Fin d → ℝ := fun j ↦ γ j
  have hGd_pos : 0 < korobovWeightSum α γd := korobovWeightSum_pos hd fun j ↦ (hγ j).1
  have hGd_le : korobovWeightSum α γd ≤ D * Real.log (d : ℝ) := hD_bound d hd_ge2
  have hτd_pos : 0 < η / korobovWeightSum α γd := div_pos hη.1 hGd_pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_prime.one_le
  let Ad : ℝ := E₀ * (d : ℝ) ^ K₁
  have hAd1 : 1 ≤ Ad :=
    one_le_mul_of_one_le_of_one_le hE₀_ge1 (Real.one_le_rpow hd1 hK₁_pos.le)
  have h2Ad_le : (2 * Ad) ^ ((1 - η)⁻¹) ≤ (N : ℝ) := by
    have heq : (2 * Ad) ^ ((1 - η)⁻¹) = (2 * E₀) ^ ((1 - η)⁻¹) * (d : ℝ) ^ p_poly := by
      dsimp only [Ad, p_poly]
      rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le K₁),
        ← Real.rpow_mul hd_pos.le, div_eq_mul_inv]
    rw [heq]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN_ge_C₀
  have hAd_cond : Ad * (N : ℝ) ^ η + 1 ≤ (N : ℝ) := (rpow_eta_mul_add_one_le hAd1 hη h2Ad_le).2
  have hN_cond : korobovProdFactor (η / korobovWeightSum α γd) α γd (N : ℝ) *
      Real.exp ((4 * (η / korobovWeightSum α γd)⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) := by
    have hle := korobovProdFactor_eta_div_exp_le (γ := γd) hd hη.1 (fun j ↦ (hγ j).1) hN1 hGd_le
    have hexp_eq : Real.exp ((4 * Real.exp 1 * η⁻¹ + 1) * (D * Real.log (d : ℝ)) +
        4 * Real.exp 1) = Ad := by
      dsimp only [Ad, E₀, K₁]
      rw [add_comm, Real.exp_add, Real.rpow_def_of_pos hd_pos]; congr 2; ring
    rw [hexp_eq] at hle; linarith
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ : 1 ≤ korobovNStar N (η / korobovWeightSum α γd) α γd :=
    (less_than_c_of_exp_bound hτd_pos (fun j ↦ (hγ j).1.le) hc_mem hN_cond).1
  have hexp_N : Real.exp (η⁻¹) ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((le_mul_of_one_le_right hC₀_pos.le hdp_ge1).trans hN_ge_C₀)
  have hNstar₂ : korobovNStar N (η / korobovWeightSum α γd) α γd < (N : ℝ) / 2 :=
    korobovNStar_lt_half_of_two_le_mul hN_prime.one_le <| by
      nlinarith [two_le_korobovProdFactor_eta_div (α := α) (γ := γd) hd hη.1
        (fun j ↦ (hγ j).1) hexp_N, Real.one_le_exp (inv_nonneg.mpr hτd_pos.le)]
  obtain ⟨R, hR_odd, hR_lo, hR_hi, _⟩ := exists_odd_repetitions_coro hN_prime.two_le hδ
  refine ⟨N, R, hN0, hN_prime, hR_odd, hN_poly, hNstar₁, hR_hi, fun f ↦ ?_⟩
  refine (err_bound_weightSum_of_params hd hα (fun j ↦ hγ j) hη.1 hδ.1 hN_prime hR_odd
    hNstar₂ hN_cond hR_lo hR_hi f).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hexp_d : Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γd) ≤
      (d : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hGd_le
      (by have := hη.1; positivity))).trans_eq ?_
    rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
  have hC_nn := korobovRateConst_nonneg (α := α) hN_prime.two_le hτd_pos.le ⟨hδ.1, hδ.2.le⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_d
    (mul_nonneg (sq_nonneg _) (div_nonneg hC_nn (by positivity)))) (by positivity)

/-- Polynomial-in-`d` high-probability `L_2` error bound when
`limsup_{d → ∞} (∑_{j < d} γ_j^{1/(2α)}) / log d < ∞`: there exist `D > 0`, `C_poly > 0`, and
`p_poly > 0` independent of `d` such that for every `d ≥ 1` and `N₀ : ℕ`, there exist a prime
`N ≥ N₀` with `N ≤ max (2 * N₀) (C_poly * d^p)` and an odd `R` logarithmic in `N` achieving the
polynomial-in-`d` error bound. -/
theorem thm_error_bound_limsup_div_log {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlimsup : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤)
    {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∃ D : ℝ, 0 < D ∧ ∃ C_poly : ℝ, 0 < C_poly ∧ ∃ p_poly : ℝ, 0 < p_poly ∧
      ∀ d : ℕ, 1 ≤ d → ∀ N₀ : ℕ,
      ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
        (N : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * (d : ℝ) ^ p_poly) ∧
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
          (fun j : Fin d ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
        ∀ f : KorobovSpace d α (fun j : Fin d ↦ γ j),
          1 - δ ≤ (medianLatticeMeasure R N d).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
                  (fun j : Fin d ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                (d : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) * (N : ℝ) ^ (2 * α * η)} := by
  obtain ⟨D, hD_pos, hD_bound⟩ := exists_pos_korobovWeightSum_le_mul_log hlimsup
  obtain ⟨C₁, hC₁_pos, hdim1⟩ := thm_error_bound_limsup_div_log_dim_one hα hγ hδ hη
  obtain ⟨C₂, p_poly, _, hp_pos, hdim2⟩ :=
    thm_error_bound_limsup_div_log_dim_ge_two hα hγ hD_pos hD_bound hδ hη
  refine ⟨D, hD_pos, max C₁ C₂, hC₁_pos.trans_le (le_max_left _ _),
    p_poly, hp_pos, fun d hd N₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact hdim1 D p_poly (max C₁ C₂) (le_max_left _ _) N₀
  · exact hdim2 d hd2 (max C₁ C₂) (le_max_right _ _) N₀

/-- Unit-ball specialization (`‖f‖ ≤ 1`) of `thm_error_bound_limsup_div_log`, where the unsquared
`‖f‖` right-hand side holds verbatim. -/
theorem thm_error_bound_limsup_div_log_unitBall {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlimsup : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤)
    {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∃ D : ℝ, 0 < D ∧ ∃ C_poly : ℝ, 0 < C_poly ∧ ∃ p_poly : ℝ, 0 < p_poly ∧
      ∀ d : ℕ, 1 ≤ d → ∀ N₀ : ℕ,
      ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
        (N : ℝ) ≤ max (2 * (N₀ : ℝ)) (C_poly * (d : ℝ) ^ p_poly) ∧
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
          (fun j : Fin d ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
        ∀ f : KorobovSpace d α (fun j : Fin d ↦ γ j), ‖f‖ ≤ 1 →
          1 - δ ≤ (medianLatticeMeasure R N d).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
                  (fun j : Fin d ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ * (korobovRateConst N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                (d : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) * (N : ℝ) ^ (2 * α * η)} := by
  obtain ⟨D, hD, C_poly, hC, p_poly, hp, herr⟩ :=
    thm_error_bound_limsup_div_log hα hγ hlimsup hδ hη
  refine ⟨D, hD, C_poly, hC, p_poly, hp, fun d hd N₀ ↦ ?_⟩
  obtain ⟨N, R, hN0, hN, hR, hN_poly, hNstar₁, hR_hi, hf_err⟩ := herr d hd N₀
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  refine ⟨N, R, hN0, hN, hR, hN_poly, hNstar₁, hR_hi, fun f hf ↦ (hf_err f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))⟩
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hτ_nn : 0 ≤ η / korobovWeightSum α (fun j : Fin d ↦ γ j) :=
    div_nonneg hη.1.le (korobovWeightSum_pos hd fun j ↦ (hγ j).1).le
  have hC_nn := korobovRateConst_nonneg (α := α) hN.two_le hτ_nn ⟨hδ.1, hδ.2.le⟩
  have hrest_nn : 0 ≤ (korobovRateConst N (η / korobovWeightSum α (fun j : Fin d ↦ γ j))
      δ α / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      (d : ℝ) ^ (2 * α * D * (η⁻¹ + 1)) * (N : ℝ) ^ (2 * α * η) :=
    mul_nonneg (mul_nonneg (div_nonneg hC_nn (by positivity))
      (Real.rpow_nonneg (by positivity) _)) (by positivity)
  have hsq_le : ‖f‖ ^ 2 ≤ ‖f‖ := by nlinarith [norm_nonneg f]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq_le hrest_nn

/-! ### 4. Counterexamples to unsquared `‖f‖` scaling outside the closed unit ball -/

/-- Canonical non-increasing product-weight sequence `γ_j = (1 / 4)^{j + 1}` satisfying all
standing and tractability assumptions at `α = 1`. -/
@[expose] noncomputable def exampleSummableWeights (j : ℕ) : ℝ := (1 / 4 : ℝ) ^ (j + 1)

lemma exampleSummableWeights_def (j : ℕ) : exampleSummableWeights j = (1 / 4 : ℝ) ^ (j + 1) := rfl

/-- Every coordinate of `exampleSummableWeights` lies in `(0, 1]`. -/
theorem exampleSummableWeights_mem_Ioc (j : ℕ) : exampleSummableWeights j ∈ Ioc 0 1 :=
  ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- `exampleSummableWeights` is non-increasing (`1 ≥ γ_0 ≥ γ_1 ≥ ⋯ > 0`). -/
theorem antitone_exampleSummableWeights : Antitone exampleSummableWeights :=
  fun _ _ hij ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)

private lemma exampleSummableWeights_rpow_half (j : ℕ) :
    (exampleSummableWeights j) ^ (1 / (2 * (1 : ℝ))) = (1 / 2 : ℝ) ^ (j + 1) := by
  rw [exampleSummableWeights_def, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
    ← pow_mul, mul_comm 2 (j + 1), pow_mul, ← Real.rpow_natCast (_ ^ (j + 1)),
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- Summability of `j ↦ (exampleSummableWeights j)^{1 / (2 * 1)}`. -/
theorem summable_exampleSummableWeights_rpow :
    Summable fun j : ℕ ↦ (exampleSummableWeights j) ^ (1 / (2 * (1 : ℝ))) := by
  simp_rw [exampleSummableWeights_rpow_half, pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)

/-- Finite `limsup` condition of the second tractability regime for `exampleSummableWeights`. -/
theorem limsup_exampleSummableWeights_lt_top :
    Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (exampleSummableWeights j) ^ (1 / (2 * (1 : ℝ)))) /
        Real.log (d : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ :=
  limsup_sum_div_log_lt_top_of_summable
    (fun j ↦ (exampleSummableWeights_mem_Ioc j).1.le) summable_exampleSummableWeights_rpow

private lemma singleFreq_coord_zero_error_ge {d N R : ℕ} (hd : 1 ≤ d) {α τ : ℝ} (hα : 0 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hN : 2 ≤ N) (hτ : 0 < τ)
    {m : ℕ} (hm : N ≤ m) (a : ℝ)
    (ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ)) :
    a ^ 2 ≤ ‖KorobovSpace.toL2
        (KorobovSpace.singleFreq α γ (fun j ↦ if j = ⟨0, hd⟩ then (m : ℤ) else 0) (a : ℂ)) -
      medianLatticeAlg N τ α γ ω
        ((KorobovSpace.singleFreq α γ
        (fun j ↦ if j = ⟨0, hd⟩ then (m : ℤ) else 0) (a : ℂ)))‖ ^ 2 := by
  let h₀ : Fin d → ℤ := fun j ↦ if j = ⟨0, hd⟩ then (m : ℤ) else 0
  let f : KorobovSpace d α γ := KorobovSpace.singleFreq α γ h₀ (a : ℂ)
  let A := korobovHyperbolicCross α γ (korobovNStar N τ α γ)
  have hNs_pos := korobovNStar_pos (α := α) hN hτ fun j ↦ (hγ j).1.le
  have hNs_lt := korobovNStar_lt_natCast (α := α) (N := N) (by omega) hτ fun j ↦ (hγ j).1.le
  have hh₀_notMem : h₀ ∉ A := fun hh₀ ↦ by
    have hlt := abs_coord_lt_of_mem_korobovHyperbolicCross hα hγ hNs_pos.le hNs_lt hh₀ ⟨0, hd⟩
    simp only [h₀, ↓reduceIte, Int.cast_natCast, Nat.abs_cast] at hlt
    have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [norm_toL2_sub_medianLatticeAlg_sq]
  have hs : Summable fun h : {h : Fin d → ℤ // h ∉ A} ↦ ‖f.coeff h.1‖ ^ 2 :=
    (((KorobovSpace.memℓp_coeff f).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).congr
      fun _ ↦ by norm_cast).subtype _
  have hle_tsum : a ^ 2 ≤ ∑' h : {h : Fin d → ℤ // h ∉ A}, ‖f.coeff h.1‖ ^ 2 := by
    have h1 := hs.sum_le_tsum ({⟨h₀, hh₀_notMem⟩} : Finset {h : Fin d → ℤ // h ∉ A})
      fun _ _ ↦ sq_nonneg _
    simpa [f, KorobovSpace.coeff_singleFreq, Complex.norm_real, sq_abs] using h1
  linarith [Finset.sum_nonneg fun h (_ : h ∈ A) ↦
    sq_nonneg ‖medianFourierEstimator N ω f h - f.coeff h‖]

/-- For every `d ≥ 1`, `δ ∈ (0, 1)`, `τ > 0`, `B ≥ 0`, prime `N`, and odd `R`, there exists a
function `f` in `KorobovSpace d 1 (fun j ↦ exampleSummableWeights j)` for which the event
`‖toL2 f - medianLatticeAlg N τ 1 γ ω f‖^2 ≤ ‖f‖ * B` has probability `0 < 1 - δ`, refuting any
unsquared-`‖f‖` bound with `(N, R)` chosen prior to `f`. -/
theorem counterexample_unsquared_norm_any_prime_odd {d : ℕ} (hd : 1 ≤ d) {δ τ B : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hτ : 0 < τ) (hB : 0 ≤ B) {N R : ℕ} (hN : Nat.Prime N) (_hR : Odd R) :
    ∃ f : KorobovSpace d 1 (fun j : Fin d ↦ exampleSummableWeights j),
      (medianLatticeMeasure R N d).real
        {ω | ‖KorobovSpace.toL2 f -
            medianLatticeAlg N τ 1 (fun j : Fin d ↦ exampleSummableWeights j) ω f‖ ^ 2 ≤
          ‖f‖ * B} = 0 ∧
      (medianLatticeMeasure R N d).real
        {ω | ‖KorobovSpace.toL2 f -
            medianLatticeAlg N τ 1 (fun j : Fin d ↦ exampleSummableWeights j) ω f‖ ^ 2 ≤
          ‖f‖ * B} < 1 - δ := by
  let γd : Fin d → ℝ := fun j ↦ exampleSummableWeights j
  let h₀ : Fin d → ℤ := fun j ↦ if j = ⟨0, hd⟩ then (N : ℤ) else 0
  let W : ℝ := korobovProdWeight 1 γd h₀
  have hW_pos : 0 < W := korobovProdWeight_pos 1 γd h₀
  let a : ℝ := B * Real.sqrt W + 1
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  let f : KorobovSpace d 1 γd := KorobovSpace.singleFreq 1 γd h₀ (a : ℂ)
  have hf_norm : ‖f‖ = a * Real.sqrt W := by
    have hsq : ‖f‖ ^ 2 = (a * Real.sqrt W) ^ 2 := by
      rw [KorobovSpace.norm_singleFreq_sq, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        mul_pow, Real.sq_sqrt hW_pos.le]
    exact (sq_eq_sq₀ (norm_nonneg f) (by positivity)).mp hsq
  have hempty : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) |
      ‖KorobovSpace.toL2 f - medianLatticeAlg N τ 1 γd ω f‖ ^ 2 ≤ ‖f‖ * B} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have herr := singleFreq_coord_zero_error_ge (γ := γd) hd zero_lt_one
      (fun j ↦ exampleSummableWeights_mem_Ioc j) hN.two_le hτ le_rfl a ω
    have hlt : ‖f‖ * B < a ^ 2 := by
      rw [hf_norm]; dsimp only [a]; nlinarith [Real.sqrt_nonneg W]
    exact hlt.trans_le herr
  refine ⟨f, ?_, ?_⟩
  · rw [hempty, measureReal_empty]
  · rw [hempty, measureReal_empty]; linarith [hδ.2]

/-- Even if prime `N` and odd `R` are allowed to depend on the function family `(f_d)_{d ≥ 1}`
(as long as `N` and `R` are independent of `d`), the unsquared-`‖f‖` version of the summable-weight
bound fails under all standing assumptions (`α = 1`, `exampleSummableWeights`). -/
theorem counterexample_unsquared_norm_thm_error_bound_summable_family {δ η : ℝ}
    (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∃ f : ∀ d : ℕ, KorobovSpace d 1 (fun j : Fin d ↦ exampleSummableWeights j),
      ¬ ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ ∀ d : ℕ, 1 ≤ d →
        1 - δ ≤ (medianLatticeMeasure R N d).real
          {ω | ‖KorobovSpace.toL2 (f d) -
              medianLatticeAlg N (η / korobovWeightSum 1 (fun j : Fin d ↦ exampleSummableWeights j))
                1 (fun j : Fin d ↦ exampleSummableWeights j) ω (f d)‖ ^ 2 ≤
            ‖f d‖ * (korobovRateConst N (η / korobovWeightSumInf 1 exampleSummableWeights) δ 1 /
              ((R * N : ℕ) : ℝ) ^ (2 * (1 : ℝ))) *
              Real.exp (2 * (1 : ℝ) * (η⁻¹ + 1) * korobovWeightSumInf 1 exampleSummableWeights) *
              (N : ℝ) ^ (2 * (1 : ℝ) * η)} := by
  let f : ∀ d : ℕ, KorobovSpace d 1 (fun j : Fin d ↦ exampleSummableWeights j) := fun d ↦
    if hd : 1 ≤ d then
      KorobovSpace.singleFreq 1 (fun j : Fin d ↦ exampleSummableWeights j)
        (fun j ↦ if j = ⟨0, hd⟩ then (d : ℤ) else 0) (((d : ℝ) ^ 2 : ℝ) : ℂ)
    else 0
  refine ⟨f, ?_⟩
  rintro ⟨N, R, hN, -, hall⟩
  have hG_inf_pos : 0 < korobovWeightSumInf 1 exampleSummableWeights :=
    korobovWeightSumInf_pos summable_exampleSummableWeights_rpow
      fun j ↦ (exampleSummableWeights_mem_Ioc j).1
  let B : ℝ := (korobovRateConst N (η / korobovWeightSumInf 1 exampleSummableWeights) δ 1 /
      ((R * N : ℕ) : ℝ) ^ (2 * (1 : ℝ))) *
    Real.exp (2 * (1 : ℝ) * (η⁻¹ + 1) * korobovWeightSumInf 1 exampleSummableWeights) *
    (N : ℝ) ^ (2 * (1 : ℝ) * η)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg
    (div_nonneg (korobovRateConst_nonneg hN.two_le (div_nonneg hη.1.le hG_inf_pos.le)
      ⟨hδ.1, hδ.2.le⟩) (by positivity)) (Real.exp_pos _).le) (by positivity)
  let d : ℕ := max N (⌈2 * B⌉₊ + 1)
  have hd1 : 1 ≤ d := le_trans hN.one_le (le_max_left _ _)
  have hd_gt_2B : 2 * B < (d : ℝ) := by
    have hc : ((⌈2 * B⌉₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right N _
    push_cast at hc; linarith [Nat.le_ceil (2 * B)]
  let γd : Fin d → ℝ := fun j ↦ exampleSummableWeights j
  let hd_vec : Fin d → ℤ := fun j ↦ if j = ⟨0, hd1⟩ then (d : ℤ) else 0
  have hfd : f d = KorobovSpace.singleFreq 1 γd hd_vec (((d : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [f, hd1, ↓reduceDIte, γd, hd_vec]
  have hW_eq : korobovProdWeight 1 γd hd_vec = 4 * (d : ℝ) ^ 2 := by
    rw [korobovProdWeight_def, Finset.prod_eq_single ⟨0, hd1⟩]
    · simp only [hd_vec, ↓reduceIte, Int.cast_natCast, Nat.abs_cast, mul_one, Real.rpow_two, γd,
        exampleSummableWeights_def, zero_add, pow_one]
      have hd_cast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      rw [show (d : ℝ) ^ 2 / (1 / 4 : ℝ) = 4 * (d : ℝ) ^ 2 by ring]
      exact max_eq_left (by nlinarith)
    · intro j _ hj; simp [hd_vec, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hnorm_fd : ‖f d‖ = 2 * (d : ℝ) ^ 3 := by
    have hsq : ‖f d‖ ^ 2 = (2 * (d : ℝ) ^ 3) ^ 2 := by
      rw [hfd, KorobovSpace.norm_singleFreq_sq, hW_eq, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg (d : ℝ))]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hτd : 0 < η / korobovWeightSum 1 γd :=
    div_pos hη.1 (korobovWeightSum_pos hd1 fun j ↦ (exampleSummableWeights_mem_Ioc j).1)
  have hempty : {ω : Fin R → (Fin d → ℕ) × (Fin d → ℝ) |
      ‖KorobovSpace.toL2 (f d) -
          medianLatticeAlg N (η / korobovWeightSum 1 γd) 1 γd ω (f d)‖ ^ 2 ≤
        ‖f d‖ * B} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have herr : ((d : ℝ) ^ 2) ^ 2 ≤
        ‖KorobovSpace.toL2 (f d) -
          medianLatticeAlg N (η / korobovWeightSum 1 γd) 1 γd ω (f d)‖ ^ 2 := by
      rw [hfd]
      exact singleFreq_coord_zero_error_ge (γ := γd) hd1 zero_lt_one
        (fun j ↦ exampleSummableWeights_mem_Ioc j) hN.two_le hτd (le_max_left _ _) ((d : ℝ) ^ 2) ω
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlt : ‖f d‖ * B < ((d : ℝ) ^ 2) ^ 2 := by
      rw [hnorm_fd]; nlinarith [pow_pos hd_pos 3]
    exact hlt.trans_le herr
  have hprob := hall d hd1
  have hprob' : 1 - δ ≤ (medianLatticeMeasure R N d).real
      {ω | ‖KorobovSpace.toL2 (f d) -
          medianLatticeAlg N (η / korobovWeightSum 1 γd) 1 γd ω (f d)‖ ^ 2 ≤ ‖f d‖ * B} := by
    simpa only [mul_assoc, γd, B] using hprob
  rw [hempty, measureReal_empty] at hprob'
  linarith [hδ.2]

end Papers.arxiv_2501_15331
