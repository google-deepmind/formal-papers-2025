module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.StationaryPhaseKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Stationary Phase Asymptotics for Real Oscillatory Integrals

This module proves the stationary-phase asymptotic and combined oscillatory-integral bounds for
$\int_x^y \phi(t)\,\mathrm{e}(f(t))\,dt$ (`arXiv:2505.14228v1`, Section 3,
Lemma 1), where $\mathrm{e}(u) = e^{2\pi i u}$ is `stdExp` and the error scale
is `stationaryPhaseError`.

## Main declarations

* `Papers.arxiv_2505_14228.exists_norm_integral_stdExp_sub_mainTerm_le_within`,
  `Papers.arxiv_2505_14228.exists_norm_integral_stdExp_sub_mainTerm_le`:
  stationary-phase asymptotic with independent $(M_0, M_1, M_2)$ amplitude bounds on $[x, y]$ and
  on open neighborhoods.
* `Papers.arxiv_2505_14228.exists_stationary_phase_asymptotic_within`,
  `Papers.arxiv_2505_14228.exists_stationary_phase_asymptotic`:
  stationary-point asymptotic in terms of `H * stationaryPhaseError A U (f' x) (f' y)`.
* `Papers.arxiv_2505_14228.exists_stationary_phase_bound_of_derivWithin_ne_zero`,
  `Papers.arxiv_2505_14228.exists_stationary_phase_bound_of_deriv_ne_zero`:
  non-stationary oscillatory bound in terms of `H * stationaryPhaseError A U (f' x) (f' y)`.
* `Papers.arxiv_2505_14228.exists_stationary_phase_within`,
  `Papers.arxiv_2505_14228.exists_stationary_phase`:
  combined stationary and non-stationary oscillatory integral theorem on $[x, y]$ and on open
  neighborhoods.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Lines 234–253 (Lemma 1): `exists_stationary_phase_within`,
    `exists_stationary_phase`, `exists_stationary_phase_asymptotic_within`,
    `exists_stationary_phase_asymptotic`, `exists_stationary_phase_bound_of_derivWithin_ne_zero`,
    `exists_stationary_phase_bound_of_deriv_ne_zero`, together with the decoupled-amplitude
    refinements `exists_norm_integral_stdExp_sub_mainTerm_le_within` and
    `exists_norm_integral_stdExp_sub_mainTerm_le`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval

private lemma exists_norm_integral_stdExp_sub_mainTerm_le_contDiff
    {c₁ C₂ C₃ C₄ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A M₀ M₁ M₂ t₀ : ℝ} {F Φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A →
      ContDiff ℝ (4 : ℕ) F → ContDiff ℝ (2 : ℕ) Φ →
      t₀ ∈ Set.Icc x y → deriv F t₀ = 0 →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t) →
      (∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 3 F t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 4 F t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀) →
      (∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 Φ t| ≤ M₂) →
      ‖(∫ t in x..y, (Φ t : ℂ) * stdExp (F t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
            (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (M₀ * stationaryPhaseError A U (deriv F x) (deriv F y) +
          M₁ * (A + U * ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹)) +
          M₂ * A * U) := by
  have hC₂_pos : 0 < C₂ := hc₁.trans_le hC₂
  let κ_h0 : ℝ := Real.sqrt c₁
  let κ_h1 : ℝ := C₃ / κ_h0
  let κ_h2 : ℝ := C₄ / κ_h0 + C₃ ^ 2 / κ_h0 ^ 3
  let κ_R0 : ℝ := c₁ / Real.sqrt C₂
  let κ_R1 : ℝ := C₃ / κ_h0 + C₂ * κ_h1 / κ_h0 ^ 2
  let κ_R2 : ℝ := C₄ / κ_h0 + 2 * C₃ * κ_h1 / κ_h0 ^ 2 + C₂ * κ_h2 / κ_h0 ^ 2 +
    2 * C₂ * κ_h1 ^ 2 / κ_h0 ^ 3
  let κ_Q1_0 : ℝ := κ_R1 / κ_R0 ^ 2
  let κ_Q1_1 : ℝ := 1 / κ_R0
  let κ_Q2_0 : ℝ := κ_R2 / κ_R0 ^ 2 + 2 * κ_R1 ^ 2 / κ_R0 ^ 3
  let κ_Q2_1 : ℝ := 2 * κ_R1 / κ_R0 ^ 2
  let κ_Q2_2 : ℝ := 1 / κ_R0
  let L₀ : ℝ := max 1 (1 / Real.sqrt c₁)
  let C_near : ℝ := (4 / Real.sqrt (Real.pi * c₁) + 1 / Real.sqrt c₁) * max 1 (C₂ * L₀)
  let C_int : ℝ := max 1 (C₂ / κ_h0) / (Real.pi * κ_h0) +
    (2 * (κ_Q1_0 / κ_h0) + κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) / (2 * Real.pi) +
    (2 * (κ_Q1_1 / κ_h0) + κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) / (2 * Real.pi) +
    (κ_Q2_2 / κ_h0) / (2 * Real.pi)
  have hC_near_pos : 0 < C_near :=
    mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨max C_near C_int, lt_max_of_lt_left hC_near_pos,
    fun {x y U A M₀ M₁ M₂ t₀ F Φ} hxy hU hA hF hΦ ht₀ hF't₀ hlo hhi hF₃ hF₄ hΦ₀ hΦ₁ hΦ₂ ↦ ?_⟩
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΦ₀ t₀ ht₀)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hΦ₁ t₀ ht₀)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hΦ₂ t₀ ht₀)
  rcases le_or_gt (min (t₀ - x) (y - t₀)) (L₀ * Real.sqrt A) with hnear | hfar
  · refine (norm_integral_stdExp_sub_mainTerm_le_of_min_dist_le hc₁ hC₂ (by positivity) hxy hU hA
      hF hΦ ht₀ hF't₀ hlo hhi hΦ₀ hΦ₁ hnear).trans ?_
    set E_end := (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
      (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹
    have hE_nn : 0 ≤ E_end := by positivity
    have h1 : (M₀ + M₁ * U) * E_end ≤
        M₀ * stationaryPhaseError A U (deriv F x) (deriv F y) +
          M₁ * (A + U * E_end) + M₂ * A * U := by
      rw [stationaryPhaseError_def]
      have : A / U + (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹ = A / U + E_end := by dsimp only [E_end]; ring
      rw [this]
      nlinarith [mul_nonneg hM₀ (div_nonneg hA.le hU_pos.le), mul_nonneg hM₁ hA.le,
        mul_nonneg (mul_nonneg hM₂ hA.le) hU_pos.le]
    calc C_near * (M₀ + M₁ * U) * E_end
        = C_near * ((M₀ + M₁ * U) * E_end) := by ring
      _ ≤ max C_near C_int *
            (M₀ * stationaryPhaseError A U (deriv F x) (deriv F y) +
              M₁ * (A + U * E_end) + M₂ * A * U) :=
          mul_le_mul (le_max_left _ _) h1 (by positivity) (hC_near_pos.le.trans (le_max_left _ _))
  · rw [lt_min_iff] at hfar
    refine (norm_integral_stdExp_sub_mainTerm_le_case_int hc₁ hC₂ hC₃ hC₄ hxy hU hA hF hΦ
      ht₀ hF't₀ hlo hhi hF₃ hF₄ hΦ₀ hΦ₁ hΦ₂ hfar.1 hfar.2).trans ?_
    refine mul_le_mul_of_nonneg_right (le_max_right C_near C_int) ?_
    rw [stationaryPhaseError_def]
    positivity

/-- Stationary-phase asymptotic on `[x, y]` with decoupled `(M₀, M₁, M₂)` amplitude bounds:
given curvature and higher-derivative constants `(c₁, C₂, C₃, C₄)` with `0 < c₁ ≤ C₂`,
`0 ≤ C₃`, `0 ≤ C₄`, there exists `C > 0` such that for any `f ∈ C^4[x, y]`, `φ ∈ C^2[x, y]`,
and stationary point `t₀ ∈ [x, y]` (`f'(t₀) = 0`, `c₁ * A⁻¹ ≤ f''(t) ≤ C₂ * A⁻¹`), the
difference between `∫ t in x..y, (φ t : ℂ) * stdExp (f t)` and
`e^{π i / 4} φ(t₀) e(f(t₀)) / (f''(t₀))^{1/2}` is bounded by `C` times the decoupled error scale. -/
theorem exists_norm_integral_stdExp_sub_mainTerm_le_within
    {c₁ C₂ C₃ C₄ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A M₀ M₁ M₂ t₀ : ℝ} {f φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A →
      ContDiffOn ℝ 4 f (Set.Icc x y) → ContDiffOn ℝ 2 φ (Set.Icc x y) →
      t₀ ∈ Set.Icc x y → derivWithin f (Set.Icc x y) t₀ = 0 →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDerivWithin 2 f (Set.Icc x y) t) →
      (∀ t ∈ Set.Icc x y, iteratedDerivWithin 2 f (Set.Icc x y) t ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 3 f (Set.Icc x y) t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 4 f (Set.Icc x y) t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ M₀) →
      (∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ M₁) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 2 φ (Set.Icc x y) t| ≤ M₂) →
      ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
            (((iteratedDerivWithin 2 f (Set.Icc x y) t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (M₀ * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
              (derivWithin f (Set.Icc x y) y) +
          M₁ * (A + U * ((max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹)) +
          M₂ * A * U) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_integral_stdExp_sub_mainTerm_le_contDiff hc₁ hC₂ hC₃ hC₄
  refine ⟨C, hC_pos, fun {x y U A M₀ M₁ M₂ t₀ f φ} hxy hU hA hf hφ ht₀ hf'0
    hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ↦ ?_⟩
  obtain ⟨F, hF_cd, hF_eq, hF_iter⟩ := exists_contDiff_eqOn_Icc 4 hxy hf
  obtain ⟨Φ, hΦ_cd, hΦ_eq, hΦ_iter⟩ := exists_contDiff_eqOn_Icc 2 hxy hφ
  have hF1 : ∀ t ∈ Set.Icc x y, deriv F t = derivWithin f (Set.Icc x y) t := fun t ht ↦ by
    simpa using hF_iter 1 (by omega) t ht
  have hΦ1 : ∀ t ∈ Set.Icc x y, deriv Φ t = derivWithin φ (Set.Icc x y) t := fun t ht ↦ by
    simpa using hΦ_iter 1 (by omega) t ht
  have hint_eq : (∫ t in x..y, (φ t : ℂ) * stdExp (f t)) =
      ∫ t in x..y, (Φ t : ℂ) * stdExp (F t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hxy.le] at ht; rw [hΦ_eq t ht, hF_eq t ht]
  rw [hint_eq, ← hΦ_eq t₀ ht₀, ← hF_eq t₀ ht₀, ← hF_iter 2 (by omega) t₀ ht₀,
    ← hF1 x ⟨le_rfl, hxy.le⟩, ← hF1 y ⟨hxy.le, le_rfl⟩]
  exact hC hxy hU hA hF_cd hΦ_cd ht₀ (by rw [hF1 t₀ ht₀]; exact hf'0)
    (fun t ht ↦ by rw [hF_iter 2 (by omega) t ht]; exact hlo t ht)
    (fun t ht ↦ by rw [hF_iter 2 (by omega) t ht]; exact hhi t ht)
    (fun t ht ↦ by rw [hF_iter 3 (by omega) t ht]; exact hf₃ t ht)
    (fun t ht ↦ by rw [hF_iter 4 le_rfl t ht]; exact hf₄ t ht)
    (fun t ht ↦ by rw [hΦ_eq t ht]; exact hφ₀ t ht)
    (fun t ht ↦ by rw [hΦ1 t ht]; exact hφ₁ t ht)
    (fun t ht ↦ by rw [hΦ_iter 2 le_rfl t ht]; exact hφ₂ t ht)

/-- Open-neighborhood stationary-phase asymptotic with decoupled `(M₀, M₁, M₂)` amplitude bounds,
stated directly in terms of `deriv` and `iteratedDeriv` on an open set `V ⊇ [x, y]`. -/
theorem exists_norm_integral_stdExp_sub_mainTerm_le
    {c₁ C₂ C₃ C₄ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A M₀ M₁ M₂ t₀ : ℝ} {f φ : ℝ → ℝ} {V : Set ℝ},
      x < y → y - x ≤ U → 0 < A →
      IsOpen V → Set.Icc x y ⊆ V →
      ContDiffOn ℝ 4 f V → ContDiffOn ℝ 2 φ V →
      t₀ ∈ Set.Icc x y → deriv f t₀ = 0 →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 f t) →
      (∀ t ∈ Set.Icc x y, iteratedDeriv 2 f t ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 3 f t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 4 f t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ M₀) →
      (∀ t ∈ Set.Icc x y, |deriv φ t| ≤ M₁) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 φ t| ≤ M₂) →
      ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
            (((iteratedDeriv 2 f t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (M₀ * stationaryPhaseError A U (deriv f x) (deriv f y) +
          M₁ * (A + U * ((max (A ^ (-(1 / 2 : ℝ))) |deriv f x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv f y|)⁻¹)) +
          M₂ * A * U) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_integral_stdExp_sub_mainTerm_le_within hc₁ hC₂ hC₃ hC₄
  refine ⟨C, hC_pos, fun {x y U A M₀ M₁ M₂ t₀ f φ V} hxy hU hA hVo hVs hf hφ ht₀ hf'0
    hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ↦ ?_⟩
  obtain ⟨hf_it, hf_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 4) hxy hVo hVs hf
  obtain ⟨hφ_it, hφ_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 2) hxy hVo hVs hφ
  rw [← hf_it 2 (by omega) t₀ ht₀, ← hf_d (by omega) x ⟨le_rfl, hxy.le⟩,
    ← hf_d (by omega) y ⟨hxy.le, le_rfl⟩]
  exact hC hxy hU hA (hf.mono hVs) (hφ.mono hVs) ht₀ (by rw [hf_d (by omega) t₀ ht₀]; exact hf'0)
    (fun t ht ↦ by rw [hf_it 2 (by omega) t ht]; exact hlo t ht)
    (fun t ht ↦ by rw [hf_it 2 (by omega) t ht]; exact hhi t ht)
    (fun t ht ↦ by rw [hf_it 3 (by omega) t ht]; exact hf₃ t ht)
    (fun t ht ↦ by rw [hf_it 4 le_rfl t ht]; exact hf₄ t ht) hφ₀
    (fun t ht ↦ by rw [hφ_d (by omega) t ht]; exact hφ₁ t ht)
    (fun t ht ↦ by rw [hφ_it 2 le_rfl t ht]; exact hφ₂ t ht)

/-- Stationary-point oscillatory integral asymptotic on `[x, y]` in terms of
`H * stationaryPhaseError A U (f' x) (f' y)` when `|φ| ≤ B₀ * H`, `|φ'| ≤ B₁ * H * U⁻¹`,
`|φ''| ≤ B₂ * H * (U ^ 2)⁻¹`, `f'(t₀) = 0`, and `0 < f''(t)` on `[x, y]`. -/
theorem exists_stationary_phase_asymptotic_within
    {c₁ C₂ C₃ C₄ B₀ B₁ B₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H t₀ : ℝ} {f φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      ContDiffOn ℝ 4 f (Set.Icc x y) → ContDiffOn ℝ 2 φ (Set.Icc x y) →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDerivWithin 2 f (Set.Icc x y) t|) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 2 f (Set.Icc x y) t| ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 3 f (Set.Icc x y) t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 4 f (Set.Icc x y) t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 2 φ (Set.Icc x y) t| ≤ B₂ * H * (U ^ 2)⁻¹) →
      t₀ ∈ Set.Icc x y → derivWithin f (Set.Icc x y) t₀ = 0 →
      (∀ t ∈ Set.Icc x y, 0 < iteratedDerivWithin 2 f (Set.Icc x y) t) →
      ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
            (((iteratedDerivWithin 2 f (Set.Icc x y) t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * H * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
          (derivWithin f (Set.Icc x y) y) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_integral_stdExp_sub_mainTerm_le_within hc₁ hC₂ hC₃ hC₄
  refine ⟨C₀ * (B₀ + B₁ + B₂ + 1), mul_pos hC₀_pos (by positivity),
    fun {x y U A H t₀ f φ} hxy hU hA hH hf hφ hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ht₀ hf'0 hpos ↦ ?_⟩
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hlo' : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDerivWithin 2 f (Set.Icc x y) t :=
    fun t ht ↦ by have := hlo t ht; rwa [abs_of_pos (hpos t ht)] at this
  have hhi' : ∀ t ∈ Set.Icc x y, iteratedDerivWithin 2 f (Set.Icc x y) t ≤ C₂ * A⁻¹ :=
    fun t ht ↦ (le_abs_self _).trans (hhi t ht)
  refine (hC₀ hxy hU hA hf hφ ht₀ hf'0 hlo' hhi' hf₃ hf₄ hφ₀ hφ₁ hφ₂).trans ?_
  set E_end := (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
    (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹
  have hE_nn : 0 ≤ E_end := by positivity
  have hErr : stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
      (derivWithin f (Set.Icc x y) y) = A / U + E_end := by
    rw [stationaryPhaseError_def]; dsimp only [E_end]; ring
  rw [hErr]
  have h1 : (B₁ * H * U⁻¹) * (A + U * E_end) = B₁ * H * (A / U + E_end) := by
    field_simp [hU_pos.ne']
  have h2 : (B₂ * H * (U ^ 2)⁻¹) * A * U = B₂ * H * (A / U) := by
    field_simp [hU_pos.ne']
  rw [mul_assoc (B₂ * H * (U ^ 2)⁻¹) A U, ← mul_assoc _ A U, h1, h2]
  have hAU_nn : 0 ≤ A / U := by positivity
  have hErr_nn : 0 ≤ A / U + E_end := by positivity
  nlinarith [mul_nonneg (mul_nonneg hC₀_pos.le hH) hErr_nn,
    mul_nonneg (mul_nonneg hC₀_pos.le (mul_nonneg hB₂ hH)) hE_nn]

/-- Non-stationary oscillatory integral bound on `[x, y]` in terms of
`H * stationaryPhaseError A U (f' x) (f' y)` when `f'(t) ≠ 0` on `[x, y]`. -/
theorem exists_stationary_phase_bound_of_derivWithin_ne_zero
    {c₁ B₀ B₁ : ℝ} (hc₁ : 0 < c₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H : ℝ} {f φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      ContDiffOn ℝ 2 f (Set.Icc x y) → ContDiffOn ℝ 1 φ (Set.Icc x y) →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDerivWithin 2 f (Set.Icc x y) t|) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, derivWithin f (Set.Icc x y) t ≠ 0) →
      ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
        C * H * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
          (derivWithin f (Set.Icc x y) y) := by
  let K₀ : ℝ := max (1 / Real.pi) (4 / Real.sqrt (Real.pi * c₁))
  have hK₀_pos : 0 < K₀ := lt_max_of_lt_left (div_pos one_pos Real.pi_pos)
  refine ⟨K₀ * (B₀ + B₁ + 1), mul_pos hK₀_pos (by positivity),
    fun {x y U A H f φ} hxy hU hA hH hf hφ hcurv hφ₀ hφ₁ hne ↦ ?_⟩
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  refine (norm_integral_mul_stdExp_le_of_derivWithin_ne_zero hc₁ hxy hU hA hf hφ hcurv
    hφ₀ hφ₁ hne).trans ?_
  have hamp : B₀ * H + (B₁ * H * U⁻¹) * U = (B₀ + B₁) * H := by field_simp [hU_pos.ne']
  change K₀ * (B₀ * H + (B₁ * H * U⁻¹) * U) * _ ≤ _
  rw [hamp, stationaryPhaseError_def]
  set E_end := (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
    (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹
  have hE_nn : 0 ≤ E_end := by positivity
  have hAU_nn : 0 ≤ A / U := by positivity
  have : A / U + (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) x|)⁻¹ +
      (max (A ^ (-(1 / 2 : ℝ))) |derivWithin f (Set.Icc x y) y|)⁻¹ = A / U + E_end := by
    dsimp only [E_end]; ring
  rw [this]
  nlinarith [mul_nonneg (mul_nonneg hK₀_pos.le hH) hE_nn,
    mul_nonneg (mul_nonneg hK₀_pos.le (mul_nonneg (by positivity : 0 ≤ B₀ + B₁ + 1) hH)) hAU_nn]

/-- Combined stationary-phase and non-stationary oscillatory integral theorem on `[x, y]`,
yielding a single uniform constant `C > 0` for both the stationary-point asymptotic (`f'(t₀) = 0`,
`f''(t) > 0`) and the non-stationary bound (`∀ t ∈ [x, y], f'(t) ≠ 0`). -/
theorem exists_stationary_phase_within
    {c₁ C₂ C₃ C₄ B₀ B₁ B₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H : ℝ} {f φ : ℝ → ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      ContDiffOn ℝ 4 f (Set.Icc x y) → ContDiffOn ℝ 2 φ (Set.Icc x y) →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDerivWithin 2 f (Set.Icc x y) t|) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 2 f (Set.Icc x y) t| ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 3 f (Set.Icc x y) t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 4 f (Set.Icc x y) t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |derivWithin φ (Set.Icc x y) t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDerivWithin 2 φ (Set.Icc x y) t| ≤ B₂ * H * (U ^ 2)⁻¹) →
      (∀ t₀ ∈ Set.Icc x y, derivWithin f (Set.Icc x y) t₀ = 0 →
        (∀ t ∈ Set.Icc x y, 0 < iteratedDerivWithin 2 f (Set.Icc x y) t) →
        ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
            (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
              (((iteratedDerivWithin 2 f (Set.Icc x y) t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
          C * H * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
            (derivWithin f (Set.Icc x y) y)) ∧
      ((∀ t ∈ Set.Icc x y, derivWithin f (Set.Icc x y) t ≠ 0) →
        ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
          C * H * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
            (derivWithin f (Set.Icc x y) y)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_stationary_phase_asymptotic_within hc₁ hC₂ hC₃ hC₄ hB₀ hB₁ hB₂
  obtain ⟨C₂', hC₂'_pos, hC₂'⟩ := exists_stationary_phase_bound_of_derivWithin_ne_zero hc₁ hB₀ hB₁
  refine ⟨max C₁ C₂', lt_max_of_lt_left hC₁_pos,
    fun {x y U A H f φ} hxy hU hA hH hf hφ hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ↦ ?_⟩
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hErr_nn : 0 ≤ H * stationaryPhaseError A U (derivWithin f (Set.Icc x y) x)
      (derivWithin f (Set.Icc x y) y) := by
    rw [stationaryPhaseError_def]; positivity
  refine ⟨fun t₀ ht₀ hf'0 hpos ↦ ?_, fun hne ↦ ?_⟩
  · exact (hC₁ hxy hU hA hH hf hφ hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ht₀ hf'0 hpos).trans
      (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hErr_nn)
  · exact (hC₂' hxy hU hA hH (hf.of_le (by norm_num)) (hφ.of_le (by norm_num))
      hlo hφ₀ hφ₁ hne).trans
      (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hErr_nn)

/-- Open-neighborhood combined stationary-phase and non-stationary oscillatory integral theorem,
stated directly in terms of `deriv` and `iteratedDeriv` on an open set `V ⊇ [x, y]`. -/
theorem exists_stationary_phase
    {c₁ C₂ C₃ C₄ B₀ B₁ B₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H : ℝ} {f φ : ℝ → ℝ} {V : Set ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      IsOpen V → Set.Icc x y ⊆ V →
      ContDiffOn ℝ 4 f V → ContDiffOn ℝ 2 φ V →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 f t|) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 f t| ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 3 f t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 4 f t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |deriv φ t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 φ t| ≤ B₂ * H * (U ^ 2)⁻¹) →
      (∀ t₀ ∈ Set.Icc x y, deriv f t₀ = 0 →
        (∀ t ∈ Set.Icc x y, 0 < iteratedDeriv 2 f t) →
        ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
            (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
              (((iteratedDeriv 2 f t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
          C * H * stationaryPhaseError A U (deriv f x) (deriv f y)) ∧
      ((∀ t ∈ Set.Icc x y, deriv f t ≠ 0) →
        ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
          C * H * stationaryPhaseError A U (deriv f x) (deriv f y)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_stationary_phase_within hc₁ hC₂ hC₃ hC₄ hB₀ hB₁ hB₂
  refine ⟨C, hC_pos, fun {x y U A H f φ V} hxy hU hA hH hVo hVs hf hφ
    hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ↦ ?_⟩
  obtain ⟨hf_it, hf_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 4) hxy hVo hVs hf
  obtain ⟨hφ_it, hφ_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 2) hxy hVo hVs hφ
  obtain ⟨hstat, hnonstat⟩ := hC hxy hU hA hH (hf.mono hVs) (hφ.mono hVs)
    (fun t ht ↦ by rw [hf_it 2 (by omega) t ht]; exact hlo t ht)
    (fun t ht ↦ by rw [hf_it 2 (by omega) t ht]; exact hhi t ht)
    (fun t ht ↦ by rw [hf_it 3 (by omega) t ht]; exact hf₃ t ht)
    (fun t ht ↦ by rw [hf_it 4 le_rfl t ht]; exact hf₄ t ht) hφ₀
    (fun t ht ↦ by rw [hφ_d (by omega) t ht]; exact hφ₁ t ht)
    (fun t ht ↦ by rw [hφ_it 2 le_rfl t ht]; exact hφ₂ t ht)
  rw [← hf_d (by omega) x ⟨le_rfl, hxy.le⟩, ← hf_d (by omega) y ⟨hxy.le, le_rfl⟩]
  refine ⟨fun t₀ ht₀ hf'0 hpos ↦ ?_, fun hne ↦ hnonstat fun t ht ↦ ?_⟩
  · rw [← hf_it 2 (by omega) t₀ ht₀]
    exact hstat t₀ ht₀ (by rw [hf_d (by omega) t₀ ht₀]; exact hf'0)
      (fun t ht ↦ by rw [hf_it 2 (by omega) t ht]; exact hpos t ht)
  · rw [hf_d (by omega) t ht]; exact hne t ht

/-- Open-neighborhood stationary-point oscillatory integral asymptotic in terms of
`H * stationaryPhaseError A U (deriv f x) (deriv f y)`. -/
theorem exists_stationary_phase_asymptotic
    {c₁ C₂ C₃ C₄ B₀ B₁ B₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H t₀ : ℝ} {f φ : ℝ → ℝ} {V : Set ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      IsOpen V → Set.Icc x y ⊆ V →
      ContDiffOn ℝ 4 f V → ContDiffOn ℝ 2 φ V →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 f t|) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 f t| ≤ C₂ * A⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 3 f t| ≤ C₃ * (U * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 4 f t| ≤ C₄ * (U ^ 2 * A)⁻¹) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |deriv φ t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, |iteratedDeriv 2 φ t| ≤ B₂ * H * (U ^ 2)⁻¹) →
      t₀ ∈ Set.Icc x y → deriv f t₀ = 0 →
      (∀ t ∈ Set.Icc x y, 0 < iteratedDeriv 2 f t) →
      ‖(∫ t in x..y, (φ t : ℂ) * stdExp (f t)) -
          (Complex.exp ((Real.pi : ℂ) * I / 4) * (φ t₀ : ℂ) * stdExp (f t₀)) /
            (((iteratedDeriv 2 f t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * H * stationaryPhaseError A U (deriv f x) (deriv f y) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_stationary_phase hc₁ hC₂ hC₃ hC₄ hB₀ hB₁ hB₂
  exact ⟨C, hC_pos, fun hxy hU hA hH hVo hVs hf hφ hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂ ht₀ hf'0 hpos ↦
    (hC hxy hU hA hH hVo hVs hf hφ hlo hhi hf₃ hf₄ hφ₀ hφ₁ hφ₂).1 _ ht₀ hf'0 hpos⟩

/-- Open-neighborhood non-stationary oscillatory integral bound in terms of
`H * stationaryPhaseError A U (deriv f x) (deriv f y)` when `deriv f t ≠ 0` on `[x, y]`. -/
theorem exists_stationary_phase_bound_of_deriv_ne_zero
    {c₁ B₀ B₁ : ℝ} (hc₁ : 0 < c₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y U A H : ℝ} {f φ : ℝ → ℝ} {V : Set ℝ},
      x < y → y - x ≤ U → 0 < A → 0 ≤ H →
      IsOpen V → Set.Icc x y ⊆ V →
      ContDiffOn ℝ 2 f V → ContDiffOn ℝ 1 φ V →
      (∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ |iteratedDeriv 2 f t|) →
      (∀ t ∈ Set.Icc x y, |φ t| ≤ B₀ * H) →
      (∀ t ∈ Set.Icc x y, |deriv φ t| ≤ B₁ * H * U⁻¹) →
      (∀ t ∈ Set.Icc x y, deriv f t ≠ 0) →
      ‖∫ t in x..y, (φ t : ℂ) * stdExp (f t)‖ ≤
        C * H * stationaryPhaseError A U (deriv f x) (deriv f y) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_stationary_phase_bound_of_derivWithin_ne_zero hc₁ hB₀ hB₁
  refine ⟨C, hC_pos, fun {x y U A H f φ V} hxy hU hA hH hVo hVs hf hφ hcurv hφ₀ hφ₁ hne ↦ ?_⟩
  obtain ⟨hf_it, hf_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 2) hxy hVo hVs hf
  obtain ⟨_, hφ_d⟩ := eqOn_iteratedDerivWithin_of_isOpen (n := 1) hxy hVo hVs hφ
  rw [← hf_d (by omega) x ⟨le_rfl, hxy.le⟩, ← hf_d (by omega) y ⟨hxy.le, le_rfl⟩]
  exact hC hxy hU hA hH (hf.mono hVs) (hφ.mono hVs)
    (fun t ht ↦ by rw [hf_it 2 le_rfl t ht]; exact hcurv t ht) hφ₀
    (fun t ht ↦ by rw [hφ_d le_rfl t ht]; exact hφ₁ t ht)
    (fun t ht ↦ by rw [hf_d (by omega) t ht]; exact hne t ht)

end Papers.arxiv_2505_14228
