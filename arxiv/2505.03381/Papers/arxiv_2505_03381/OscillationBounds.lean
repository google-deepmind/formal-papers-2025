/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.KilpelainenMalyLemma
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.CubePoincare
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.StrongDifferentiation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quantitative Oscillation Bounds on Unit Cube (`\label{eq3.8}`--`\label{eq3.25}`)

This module formalizes Section 3.3 (`\label{eq3.8}`--`\label{eq3.9}`) and Section 3.6
(`\label{eq3.24}`--`\label{eq3.25}`) of Savchenko--Skrypnik--Yevgenieva (`arXiv:2505.03381`),
together with the explicit data-only constants `oscGamma0`, `oscConstC`, `oscConstStar`, and
`oscBeta` used in Proposition 3.1 (`\label{pr3.1}`):

1. **Measure dichotomy (`unitCube_measure_dichotomy`, `\label{eq3.8}`--`\label{eq3.9}`)**:
   When `essOscOn V u ≤ ω`, either `essOscOn V u ≤ ω / 2` or one of `ũ⁻`, `ũ⁺` is `≥ 1 / 4` on
   at least half of `B₁ = openCube 0 1` by volume, forcing `v = ((w + θ / ω)⁻¹ - 4)_+` to vanish
   on a subset of measure `≥ volume B₁ / 2`.
2. **Kilpeläinen--Malý summation and `essSupOn B_{1/2} v` (`essSupOn_shiftedInvW1p_half_le`)**:
   Sums `kilpelainenMalyLemma` over dyadic scales, bounds the dyadic `|f̃|` sum by
   `supCubeWolffPotential`, and applies
   `MeasureTheory.ae_le_zero_of_tendsto_setAverage_openBox_zero` to obtain `\label{eq3.25}`.

## Main declarations

* `oscLam`, `oscGamma0`, `one_lt_oscGamma0`, `oscSupPrefac`, `oscSupWolffConst`,
  `oscIntegralConst`, `oscConstC`, `oscConstC_pos`, `oscConstStar`, `one_lt_oscConstStar`,
  `oscBeta`, `half_le_oscBeta`, `oscBeta_pos`, `oscBeta_lt_one`.
* `zero_set_measure_of_quarter_measure`, `unitCube_measure_dichotomy`,
  `essSupOn_shiftedInvW1p_half_le`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Section 3.3 (`\label{eq3.8}`--`\label{eq3.9}`): `unitCube_measure_dichotomy`.
  * Section 3.6 (`\label{eq3.24}`--`\label{eq3.25}`): `essSupOn_shiftedInvW1p_half_le`.
  * Section 3.8 (`main.tex:619-632`): `oscGamma0`, `oscConstC`, `oscConstStar`, `oscBeta`.

## Formalization notes

See `Papers/arxiv-2505.03381/Errata.lean`: in Section 3.6 (`main.tex:559`), the exact rescaling
`setIntegral_abs_anisotropicRescaleSource` yields `ω^{1 - N}` rather than `ω^{-N}`, which
implies `\label{eq3.24}`--`\label{eq3.25}` because `0 < θ(ρ) ≤ ω` and `θ(ρ) ≤ 1`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Explicit Data-Only Constants for Sections 3.6--3.8 -/

section OscillationConstants

/-- Parameter `λ = (p_1 - 1) / 2` in Proposition 3.1 (`0 < λ < p_1 - 1`). -/
def oscLam (hN : 1 ≤ N) (p : Fin N → ℝ) : ℝ :=
  (pMin hN p - 1) / 2

/-- Strict positivity `0 < oscLam hN p`. -/
theorem oscLam_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    0 < oscLam hN p := by
  dsimp only [oscLam]; linarith [one_lt_pMin hN hp]

/-- Strict upper bound `oscLam hN p < pMin hN p - 1`. -/
theorem oscLam_lt (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    oscLam hN p < pMin hN p - 1 := by
  dsimp only [oscLam]; linarith [one_lt_pMin hN hp]

/-- Exponent `γ₀ > 1` in `\label{eq3.1}` and Section 3.8 (`main.tex:619`):
`max (γ₁ + (1 + λ)(p_N - 1) + N / p_1) ((γ₁ + N) / (N - 1))` with `λ = (p_1 - 1) / 2`. -/
def oscGamma0 (hN : 1 ≤ N) (p : Fin N → ℝ) : ℝ :=
  let lam := oscLam hN p
  max (kmGamma1 hN p lam + (1 + lam) * (pMax hN p - 1) + (N : ℝ) / pMin hN p)
    ((kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1))

/-- Definitional formula for `oscGamma0`. -/
theorem oscGamma0_def (hN : 1 ≤ N) (p : Fin N → ℝ) :
    oscGamma0 hN p =
      max (kmGamma1 hN p (oscLam hN p) + (1 + oscLam hN p) * (pMax hN p - 1) +
          (N : ℝ) / pMin hN p)
        ((kmGamma1 hN p (oscLam hN p) + (N : ℝ)) / ((N : ℝ) - 1)) := by rfl

/-- Strict lower bound `1 < oscGamma0 hN p` under `IsAnisotropicExponents p`. -/
theorem one_lt_oscGamma0 (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) :
    1 < oscGamma0 hN p := by
  have hlam := oscLam_pos hN hp
  have hlam_lt := oscLam_lt hN hp
  have hg1 := kmGamma1_pos hN hp hlam hlam_lt
  have hmul := one_lt_mul_pMax_sub_one hp.two_le_dim hp hlam
  have hp1_pos : 0 < pMin hN p := zero_lt_one.trans (one_lt_pMin hN hp)
  have hN_div : 1 ≤ (N : ℝ) / pMin hN p := (one_le_div hp1_pos).2 (pMin_le_natCast hN hp)
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  linarith

/-- Explicit prefactor on the Kilpeläinen--Malý `I_v` term in `\label{eq3.25}`. -/
def oscSupPrefac (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) : ℝ :=
  let lam := oscLam hN p
  let κ := kmKappa hN p K₁ K₂ M lam
  let c₀ := kmStepRatio hN p lam
  (1 + 2 * c₀) * (κ ^ (-(1 / kmDecayExp hN p lam)))

/-- Definitional formula for `oscSupPrefac`. -/
theorem oscSupPrefac_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    oscSupPrefac hN p K₁ K₂ M =
      (1 + 2 * kmStepRatio hN p (oscLam hN p)) *
        (kmKappa hN p K₁ K₂ M (oscLam hN p) ^ (-(1 / kmDecayExp hN p (oscLam hN p)))) := by rfl

/-- Explicit Wolff-potential prefactor in `\label{eq3.25}`. -/
def oscSupWolffConst (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) : ℝ :=
  2 * kmConst hN p K₁ K₂ M (oscLam hN p) / Real.log 2

/-- Definitional formula for `oscSupWolffConst`. -/
theorem oscSupWolffConst_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    oscSupWolffConst hN p K₁ K₂ M =
      2 * kmConst hN p K₁ K₂ M (oscLam hN p) / Real.log 2 := by rfl

/-- Explicit weighted-Poincaré integral constant in `\label{eq3.26}`. -/
def oscIntegralConst (hN : 1 ≤ N) (p : Fin N → ℝ) (M : ℝ) : ℝ :=
  let lam := oscLam hN p
  let hexp := (1 + lam) * (pMax hN p - 1)
  (max (1 : ℝ) (4 * M)) ^ (hexp + 1) * (cubePoincareConst N * (2 : ℝ) ^ (2 * N)) * (N : ℝ)

/-- Definitional formula for `oscIntegralConst`. -/
theorem oscIntegralConst_def (hN : 1 ≤ N) (p : Fin N → ℝ) (M : ℝ) :
    oscIntegralConst hN p M =
      (max (1 : ℝ) (4 * M)) ^ ((1 + oscLam hN p) * (pMax hN p - 1) + 1) *
        (cubePoincareConst N * (2 : ℝ) ^ (2 * N)) * (N : ℝ) := by rfl

/-- Strict positivity `0 < oscSupPrefac`. -/
theorem oscSupPrefac_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    0 < oscSupPrefac hN p K₁ K₂ M := by
  have hlam := oscLam_pos hN hp
  have hκ := kmKappa_pos hN hp hK₁ hK₂ hlam M
  have hc0 := one_lt_kmStepRatio hN hp hlam.le
  dsimp only [oscSupPrefac]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hκ _)

/-- Nonnegativity `0 ≤ oscSupWolffConst`. -/
theorem oscSupWolffConst_nonneg (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    0 ≤ oscSupWolffConst hN p K₁ K₂ M :=
  div_nonneg (mul_nonneg zero_le_two (kmConst_pos hN p K₁ K₂ M _).le)
    (Real.log_pos one_lt_two).le

/-- Nonnegativity `0 ≤ oscIntegralConst`. -/
theorem oscIntegralConst_nonneg (hN : 1 ≤ N) (p : Fin N → ℝ) (M : ℝ) :
    0 ≤ oscIntegralConst hN p M := by
  dsimp only [oscIntegralConst]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (mul_nonneg (cubePoincareConst_nonneg N) (pow_nonneg zero_le_two _)))
    (Nat.cast_nonneg N)

/-- Explicit uniform upper bound `C > 0` on `v` in `\label{eq3.28}` (`main.tex:624`). -/
def oscConstC (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) : ℝ :=
  let lam := oscLam hN p
  let c₀ := kmStepRatio hN p lam
  let s1 := oscSupPrefac hN p K₁ K₂ M
  let sw := oscSupWolffConst hN p K₁ K₂ M
  let ci := oscIntegralConst hN p M
  1 + 2 * c₀ + 2 * kmConst hN p K₁ K₂ M lam + s1 * (ci ^ (1 / kmDecayExp hN p lam)) + sw

/-- Definitional formula for `oscConstC`. -/
theorem oscConstC_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    oscConstC hN p K₁ K₂ M =
      1 + 2 * kmStepRatio hN p (oscLam hN p) + 2 * kmConst hN p K₁ K₂ M (oscLam hN p) +
        oscSupPrefac hN p K₁ K₂ M *
          (oscIntegralConst hN p M ^ (1 / kmDecayExp hN p (oscLam hN p))) +
        oscSupWolffConst hN p K₁ K₂ M := by rfl

/-- Strict positivity `0 < oscConstC`. -/
theorem oscConstC_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    0 < oscConstC hN p K₁ K₂ M := by
  have hlam := oscLam_pos hN hp
  have hc0 := one_lt_kmStepRatio hN hp hlam.le
  have hγ := kmConst_pos hN p K₁ K₂ M (oscLam hN p)
  have hs1 := oscSupPrefac_pos hN hp hK₁ hK₂ M
  have hsw := oscSupWolffConst_nonneg hN p K₁ K₂ M
  have hci := oscIntegralConst_nonneg hN p M
  have hp1 : 0 < 1 + 2 * kmStepRatio hN p (oscLam hN p) := by linarith
  dsimp only [oscConstC]
  positivity

/-- Threshold constant `C_* = 2 * (C + 4) > 8 > 1` in Proposition 3.1 (`main.tex:630`). -/
def oscConstStar (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) : ℝ :=
  2 * (oscConstC hN p K₁ K₂ M + 4)

/-- Definitional formula for `oscConstStar`. -/
theorem oscConstStar_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    oscConstStar hN p K₁ K₂ M = 2 * (oscConstC hN p K₁ K₂ M + 4) := by rfl

/-- Strict lower bound `1 < oscConstStar`. -/
theorem one_lt_oscConstStar (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    1 < oscConstStar hN p K₁ K₂ M := by
  have hC := oscConstC_pos hN hp hK₁ hK₂ M
  dsimp only [oscConstStar]; linarith

/-- Contraction factor `β = 1 - 1 / (2 * (C + 4)) ∈ [1 / 2, 1)` in Proposition 3.1
(`main.tex:632`). -/
def oscBeta (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) : ℝ :=
  1 - 1 / (2 * (oscConstC hN p K₁ K₂ M + 4))

/-- Definitional formula for `oscBeta`. -/
theorem oscBeta_def (hN : 1 ≤ N) (p : Fin N → ℝ) (K₁ K₂ M : ℝ) :
    oscBeta hN p K₁ K₂ M = 1 - 1 / (2 * (oscConstC hN p K₁ K₂ M + 4)) := by rfl

/-- Lower bound `1 / 2 ≤ oscBeta` (since `oscConstStar > 8 ≥ 2`). -/
theorem half_le_oscBeta (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    1 / 2 ≤ oscBeta hN p K₁ K₂ M := by
  have hC := oscConstC_pos hN hp hK₁ hK₂ M
  have h1 : 1 / (2 * (oscConstC hN p K₁ K₂ M + 4)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left one_pos.le two_pos (by linarith)
  dsimp only [oscBeta]; linarith

/-- Positivity `0 < oscBeta`. -/
theorem oscBeta_pos (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    0 < oscBeta hN p K₁ K₂ M :=
  lt_of_lt_of_le (by norm_num) (half_le_oscBeta hN hp hK₁ hK₂ M)

/-- Strict upper bound `oscBeta < 1`. -/
theorem oscBeta_lt_one (hN : 1 ≤ N) {p : Fin N → ℝ} (hp : IsAnisotropicExponents p)
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (M : ℝ) :
    oscBeta hN p K₁ K₂ M < 1 := by
  have hC := oscConstC_pos hN hp hK₁ hK₂ M
  have hpos : 0 < 1 / (2 * (oscConstC hN p K₁ K₂ M + 4)) := by positivity
  dsimp only [oscBeta]; linarith

end OscillationConstants

/-! ### Section 3.3: Measure Dichotomy on `B₁` (`\label{eq3.8}`--`\label{eq3.9}`) -/

section MeasureDichotomy

/-- On `{1 / 4 ≤ w}`, `v = shiftedInvW1p α hw_nonneg` vanishes a.e. on `B₁`, giving
`volume {x ∈ B₁ | W1p.value v x = 0} ≥ (1 / 2) * volume B₁`. -/
theorem zero_set_measure_of_quarter_measure {α : ℝ} (hα : 0 < α)
    {w : W1p (volume : Measure E) (openCube (0 : Fin N → ℝ) 1) 1}
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value w x)
    (hq : (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
      volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) | 1 / 4 ≤ W1p.value w x}) :
    (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
      volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) |
        W1p.value (shiftedInvW1p hα hw_nonneg) x = 0} := by
  let B₁ : Set E := openCube (0 : Fin N → ℝ) 1
  have hsub : {x ∈ B₁ | (1 / 4 : ℝ) ≤ W1p.value w x} ⊆
      {x ∈ B₁ | W1p.value (shiftedInvW1p hα hw_nonneg) x = 0} ∪
      {x ∈ B₁ | W1p.value (shiftedInvW1p hα hw_nonneg) x ≠
        shiftedInvVal α (W1p.value w x)} := by
    intro x ⟨hxB, hxw⟩
    by_cases heq : W1p.value (shiftedInvW1p hα hw_nonneg) x = shiftedInvVal α (W1p.value w x)
    · refine Or.inl ⟨hxB, ?_⟩
      have hpos : 0 < W1p.value w x + α := by linarith
      have hinv : (W1p.value w x + α)⁻¹ ≤ 4 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; linarith
      rw [heq, shiftedInvVal_def, max_eq_right (by linarith)]
    · exact Or.inr ⟨hxB, heq⟩
  have hnull : volume {x ∈ B₁ | W1p.value (shiftedInvW1p hα hw_nonneg) x ≠
      shiftedInvVal α (W1p.value w x)} = 0 := by
    have hae := (ae_restrict_iff' (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet).1
      (value_shiftedInvW1p_ae hα hw_nonneg)
    rw [ae_iff] at hae
    convert hae using 2; ext x; simp [B₁]
  have hle : volume {x ∈ B₁ | (1 / 4 : ℝ) ≤ W1p.value w x} ≤
      volume {x ∈ B₁ | W1p.value (shiftedInvW1p hα hw_nonneg) x = 0} :=
    (measure_mono (μ := (volume : Measure E)) hsub).trans
      ((measure_union_le (μ := (volume : Measure E)) _ _).trans (by rw [hnull, add_zero]))
  exact hq.trans hle

/-- **Section 3.3 Measure Dichotomy (`\label{eq3.8}`--`\label{eq3.9}`).**
On `V = anisotropicBox hN p ω x₀ ρ ⊆ Ω`, either `essOscOn V u ≤ ω / 2` or at least one of
`ũ⁻` or `ũ⁺` is `≥ 1 / 4` on a subset of `B₁ = openCube 0 1` of volume `≥ volume B₁ / 2`. -/
theorem unitCube_measure_dichotomy (hN : 1 ≤ N) {Ω : Opens E} (p : Fin N → ℝ)
    {u : W1p (volume : Measure E) Ω 1} {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) :
    essOscOn (anisotropicBox hN p ω x₀ ρ : Set E) (W1p.value u) ≤ ω / 2 ∨
      (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
        volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) |
          1 / 4 ≤ W1p.value (anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u) x} ∨
      (1 / 2 : ℝ≥0∞) * volume (openCube (0 : Fin N → ℝ) 1 : Set E) ≤
        volume {x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) |
          1 / 4 ≤ W1p.value (anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u) x} := by
  let V : Set E := (anisotropicBox hN p ω x₀ ρ : Set E)
  let B₁ : Set E := (openCube (0 : Fin N → ℝ) 1 : Set E)
  by_cases hhalf : essOscOn V (W1p.value u) ≤ ω / 2
  · exact Or.inl hhalf
  · right
    push Not at hhalf
    let uM := anisotropicRescaleMinus hN p ω hω x₀ ρ hρ hVΩ u
    let uP := anisotropicRescalePlus hN p ω hω x₀ ρ hρ hVΩ u
    let AM := {x ∈ B₁ | (1 / 4 : ℝ) ≤ W1p.value uM x}
    let AP := {x ∈ B₁ | (1 / 4 : ℝ) ≤ W1p.value uP x}
    have hsum_ae : ∀ᵐ x ∂(volume : Measure E).restrict B₁,
        1 / 2 ≤ W1p.value uM x + W1p.value uP x := by
      filter_upwards [value_anisotropicRescaleMinus_ae hN p ω hω x₀ ρ hρ hVΩ u,
        value_anisotropicRescalePlus_ae hN p ω hω x₀ ρ hρ hVΩ u] with x hm hp
      have heq : W1p.value uM x + W1p.value uP x = essOscOn V (W1p.value u) / ω := by
        rw [hm, hp, essOscOn_def]; ring
      rw [heq]; exact (le_div_iff₀ hω).2 (by linarith)
    have hnull_bad : volume {x ∈ B₁ | W1p.value uM x + W1p.value uP x < 1 / 2} = 0 := by
      have h1 : ∀ᵐ x, x ∈ B₁ → 1 / 2 ≤ W1p.value uM x + W1p.value uP x :=
        (ae_restrict_iff' (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet).1 hsum_ae
      rw [ae_iff] at h1
      convert h1 using 2; ext x; simp [B₁, not_le]
    have hB1_sub : B₁ ⊆ AM ∪ AP ∪ {x ∈ B₁ | W1p.value uM x + W1p.value uP x < 1 / 2} := by
      intro x hxB
      by_cases hlt : W1p.value uM x + W1p.value uP x < 1 / 2
      · exact Or.inr ⟨hxB, hlt⟩
      · left
        have hge : 1 / 2 ≤ W1p.value uM x + W1p.value uP x := not_lt.1 hlt
        by_cases hqm : (1 / 4 : ℝ) ≤ W1p.value uM x
        · exact Or.inl ⟨hxB, hqm⟩
        · exact Or.inr ⟨hxB, by linarith⟩
    have hvol_sum : (volume : Measure E) B₁ ≤ volume AM + volume AP := by
      have h1 := measure_mono (μ := (volume : Measure E)) hB1_sub
      have h2 := measure_union_le (μ := (volume : Measure E)) (AM ∪ AP)
        {x ∈ B₁ | W1p.value uM x + W1p.value uP x < 1 / 2}
      have h3 := measure_union_le (μ := (volume : Measure E)) AM AP
      rw [hnull_bad, add_zero] at h2
      exact h1.trans (h2.trans h3)
    by_contra! hboth
    have h_sum_lt : volume AM + volume AP < volume B₁ := by
      have h1 : volume AM + volume AP <
          (1 / 2 : ℝ≥0∞) * volume B₁ + (1 / 2 : ℝ≥0∞) * volume B₁ :=
        ENNReal.add_lt_add hboth.1 hboth.2
      have hhalf2 : (1 / 2 : ℝ≥0∞) * volume B₁ + (1 / 2 : ℝ≥0∞) * volume B₁ = volume B₁ := by
        rw [← add_mul, ENNReal.add_halves, one_mul]
      rwa [hhalf2] at h1
    exact (hvol_sum.trans_lt h_sum_lt).false

end MeasureDichotomy

/-! ### Section 3.6: Summing Lemma 3.2 and Essential Supremum Bound on `B_{1/2}` -/

section UpperBoundSection36

private lemma openCube_mono_local (c : Fin N → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (openCube c r₁ : Set E) ⊆ (openCube c r₂ : Set E) := by
  rw [openCube_def, openCube_def]; exact preimage_mono (Metric.ball_subset_ball hr)

private lemma openCube_sub_unitCube_local {y : E}
    (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    (openCube y.ofLp r : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) := fun x hx ↦ by
  have hx' := (mem_openCube_iff_forall hr0).1 hx
  have hy' := (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).1 hy
  refine (mem_openCube_iff_forall one_pos).2 fun i ↦ ?_
  have h1 := abs_sub_lt_iff.1 (hx' i)
  have h2 := abs_lt.1 (by simpa using hy' i)
  simpa using abs_lt.2 ⟨by linarith, by linarith⟩

private lemma anisotropicBox_kmRadius_sub_unitCube_local (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {y : E} (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2))
    (j : ℕ) {d : ℝ} (hd : kmRadius j ≤ d) :
    (anisotropicBox hN p d y (kmRadius j) : Set E) ⊆ (openCube (0 : Fin N → ℝ) 1 : Set E) :=
  (SetLike.coe_subset_coe.2 (anisotropicBox_subset_openCube hN hp y (kmRadius_pos j) hd)).trans
    (openCube_sub_unitCube_local hy (kmRadius_pos j) (kmRadius_le_half j))

private lemma halfSide_le_radius_of_le (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {ω ρ : ℝ} (hρ : 0 < ρ) (hρω : ρ ≤ ω) (i : Fin N) :
    anisotropicBoxHalfSide hN p ω ρ i ≤ ρ := by
  have hpi : 0 < p i := hp.pos i
  rw [anisotropicBoxHalfSide_def]
  have hpow : ρ ^ ((pMax hN p - p i) / p i) ≤ ω ^ ((pMax hN p - p i) / p i) :=
    Real.rpow_le_rpow hρ.le hρω
      (div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) hpi.le)
  calc ρ ^ (pMax hN p / p i) / ω ^ ((pMax hN p - p i) / p i)
      ≤ ρ ^ (pMax hN p / p i) / ρ ^ ((pMax hN p - p i) / p i) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le _) (Real.rpow_pos_of_pos hρ _) hpow
    _ = ρ := by
        rw [← Real.rpow_sub hρ, show pMax hN p / p i - (pMax hN p - p i) / p i = 1 by
          field_simp [hpi.ne']; ring, Real.rpow_one]

private lemma dyadic_rescale_box_subset (hN : 1 ≤ N) {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {Ω : Opens E} {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ)
    (hρω : ρ ≤ ω) {x₀ : E} (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω) {y : E}
    (hy : y ∈ openCube (0 : Fin N → ℝ) (1 / 2)) (j : ℕ) :
    let y_orig := anisotropicRescaleMap hN p ω x₀ ρ y
    anisotropicRescaleMap hN p ω x₀ ρ '' (openCube y.ofLp (kmRadius j) : Set E) ⊆
      (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ (j + 1)) : Set E) ∩ (Ω : Set E) := by
  intro y_orig z hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' : ∀ i : Fin N, |x.ofLp i - y.ofLp i| < kmRadius j :=
    (mem_openCube_iff_forall (kmRadius_pos j)).1 hx
  have hy' : ∀ i : Fin N, |y.ofLp i| < 1 / 2 := by
    have h := (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).1 hy
    simpa only [Pi.zero_apply, sub_zero] using h
  have hxB1 : x ∈ (openCube (0 : Fin N → ℝ) 1 : Set E) := by
    refine (mem_openCube_iff_forall one_pos).2 fun i ↦ ?_
    have h1 := abs_lt.1 (hx' i)
    have h2 := abs_lt.1 (hy' i)
    have hr := kmRadius_le_half j
    simpa only [Pi.zero_apply, sub_zero] using abs_lt.2 ⟨by linarith, by linarith⟩
  have hΦxΩ : anisotropicRescaleMap hN p ω x₀ ρ x ∈ (Ω : Set E) :=
    hVΩ (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ hxB1)
  refine ⟨(mem_openCube_iff_forall (by positivity)).2 fun i ↦ ?_, hΦxΩ⟩
  have hhalf_le := halfSide_le_radius_of_le hN hp hρ hρω i
  change |(anisotropicRescaleMap hN p ω x₀ ρ x) i -
      (anisotropicRescaleMap hN p ω x₀ ρ y) i| < ρ / (2 : ℝ) ^ (j + 1)
  rw [anisotropicRescaleMap_apply, anisotropicRescaleMap_apply,
    show (x₀ i + anisotropicBoxHalfSide hN p ω ρ i * x i) -
      (x₀ i + anisotropicBoxHalfSide hN p ω ρ i * y i) =
      anisotropicBoxHalfSide hN p ω ρ i * (x i - y i) by ring,
    abs_mul, abs_of_pos (anisotropicBoxHalfSide_pos hN p hω hρ i)]
  have hkm : anisotropicBoxHalfSide hN p ω ρ i * |x i - y i| < ρ * kmRadius j :=
    (mul_lt_mul_of_pos_left (hx' i) (anisotropicBoxHalfSide_pos hN p hω hρ i)).trans_le
      (mul_le_mul_of_nonneg_right hhalf_le (kmRadius_pos j).le)
  refine hkm.trans_eq ?_
  rw [kmRadius_def, one_div, inv_pow, ← div_eq_mul_inv]

private lemma dyadic_wolff_sum_le (hN : 2 ≤ N) {Ω : Opens E} {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {x₀ : E} (hx₀ : x₀ ∈ (Ω : Set E)) {ρ : ℝ}
    (hρ : 0 < ρ) (htop : supCubeWolffPotential Ω f (2 * ρ) < ⊤) (J : ℕ) :
    ∑ j ∈ Finset.range J,
      ((zeroExtAbsMeasure Ω f (openCube x₀.ofLp (ρ / (2 : ℝ) ^ (j + 1)) : Set E)).toReal) ^
        (1 / ((N : ℝ) - 1)) ≤
      (Real.log 2)⁻¹ * (supCubeWolffPotential Ω f (2 * ρ)).toReal := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let μ := zeroExtAbsMeasure Ω f
  have hμ_fin : ∀ r : ℝ, μ (openCube x₀.ofLp r : Set E) ≠ ⊤ := fun r ↦ by
    rw [zeroExtAbsMeasure_apply_eq_ofReal (openCube x₀.ofLp r).isOpen.measurableSet
      (hf.mono_set inter_subset_right)]
    exact ENNReal.ofReal_ne_top
  let a : ℕ → ℝ := fun j ↦ ρ / (2 : ℝ) ^ (j + 1)
  let b : ℕ → ℝ := fun j ↦ ρ / (2 : ℝ) ^ j
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by dsimp [a]; positivity
  have hb_eq : ∀ j, b j = 2 * a j := fun j ↦ by dsimp [a, b]; rw [pow_succ']; ring
  have hstep_enn : ∀ j : ℕ,
      ENNReal.ofReal (Real.log 2) *
          ((μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1))) ≤
        ∫⁻ r in Ioc (a j) (b j), cubeWolffIntegrand μ x₀ r := by
    intro j
    have hlog_eq : ENNReal.ofReal (Real.log 2) =
        ∫⁻ r in Ioc (a j) (b j), (ENNReal.ofReal r)⁻¹ := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc (a j) (b j)) :=
        continuousOn_id.inv₀ fun r hr ↦ (lt_of_lt_of_le (ha_pos j) hr.1).ne'
      have hint_eq : ∫ r in Ioc (a j) (b j), r⁻¹ ∂volume = Real.log 2 := by
        rw [← intervalIntegral.integral_of_le (by linarith [ha_pos j, hb_eq j] : a j ≤ b j),
          integral_inv_of_pos (ha_pos j) (by rw [hb_eq j]; linarith [ha_pos j]),
          hb_eq j, mul_div_cancel_right₀ _ (ha_pos j).ne']
      have hmeas : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc (a j) (b j)) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hmeas
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          inv_nonneg.2 ((ha_pos j).trans hr.1).le)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [ENNReal.ofReal_inv_of_pos ((ha_pos j).trans hr.1)]
    calc ENNReal.ofReal (Real.log 2) *
          ((μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1)))
        = (μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1)) *
            ∫⁻ r in Ioc (a j) (b j), (ENNReal.ofReal r)⁻¹ := by rw [hlog_eq, mul_comm]
      _ = ∫⁻ r in Ioc (a j) (b j),
            (μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1)) / ENNReal.ofReal r := by
          rw [← lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hN1.le) (hμ_fin (a j)))]
          refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
          simp only [div_eq_mul_inv, mul_comm]
      _ ≤ ∫⁻ r in Ioc (a j) (b j), cubeWolffIntegrand μ x₀ r := by
          refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun r hr ↦ ?_)
          rw [cubeWolffIntegrand_def]
          refine ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (measure_mono ?_)
            (div_nonneg zero_le_one hN1.le)) _
          rw [openCube_def, openCube_def]; exact preimage_mono (Metric.ball_subset_ball hr.1.le)
  have hsum_enn : ENNReal.ofReal (Real.log 2) *
      ∑ j ∈ Finset.range J, (μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1)) ≤
      cubeWolffPotential μ (2 * ρ) x₀ := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) ↦ hstep_enn j
    have hdisj : PairwiseDisjoint (Finset.range J : Set ℕ) fun j ↦ Ioc (a j) (b j) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_iff_forall_ne]
      rintro r hri _ hrij rfl
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hpow_le : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hlt
        have hb_le_a : b j ≤ a i := div_le_div_of_nonneg_left hρ.le (by positivity) hpow_le
        linarith [hri.1, hrij.2]
      · exact hij rfl
      · have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two hgt
        have hb_le_a : b i ≤ a j := div_le_div_of_nonneg_left hρ.le (by positivity) hpow_le
        linarith [hri.2, hrij.1]
    have hsub_tot : (⋃ j ∈ Finset.range J, Ioc (a j) (b j)) ⊆ Ioc (0 : ℝ) (2 * ρ) := by
      intro r hr
      simp only [mem_iUnion, mem_Ioc] at hr
      obtain ⟨j, _, hrj⟩ := hr
      have hb_le : b j ≤ 2 * ρ := by
        dsimp only [b]
        calc ρ / (2 : ℝ) ^ j ≤ ρ / 1 :=
              div_le_div_of_nonneg_left hρ.le one_pos (one_le_pow₀ one_le_two)
          _ = ρ := div_one ρ
          _ ≤ 2 * ρ := by linarith
      exact ⟨(ha_pos j).trans hrj.1, hrj.2.trans hb_le⟩
    have hsum_union : ∑ j ∈ Finset.range J, ∫⁻ r in Ioc (a j) (b j), cubeWolffIntegrand μ x₀ r =
        ∫⁻ r in (⋃ j ∈ Finset.range J, Ioc (a j) (b j)), cubeWolffIntegrand μ x₀ r :=
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
    exact h1.trans (hsum_union.le.trans (lintegral_mono_set hsub_tot))
  have hreal := ENNReal.toReal_mono htop.ne
    (hsum_enn.trans (cubeWolffPotential_le_supCubeWolffPotential f hx₀ (2 * ρ)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog2.le,
    ENNReal.toReal_sum fun j _ ↦ (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hN1.le)
      (hμ_fin (a j)))] at hreal
  have htoReal : ∑ j ∈ Finset.range J,
      ((μ (openCube x₀.ofLp (a j) : Set E)).toReal) ^ (1 / ((N : ℝ) - 1)) =
      ∑ j ∈ Finset.range J,
        ((μ (openCube x₀.ofLp (a j) : Set E)) ^ (1 / ((N : ℝ) - 1))).toReal :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← ENNReal.toReal_rpow (μ (openCube x₀.ofLp (a j) : Set E)) (1 / ((N : ℝ) - 1))]
  rw [← htoReal] at hreal
  exact (le_inv_mul_iff₀ hlog2).2 hreal

private lemma sum_Ico_one_shift {α : Type*} [AddCommMonoid α] (g : ℕ → α) (J : ℕ) :
    ∑ j ∈ Finset.Ico 1 J, g (j - 1) = ∑ m ∈ Finset.range (J - 1), g m := by
  induction J with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · rw [Nat.succ_sub_one, Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
      simp

/-- **Section 3.6 Essential Supremum Estimate on `B_{1/2}` (`\label{eq3.24}`--`\label{eq3.25}`).**
For any nonnegative bounded rescaled solution `w` (`s ∈ {1, -1}`, `0 ≤ w ≤ 1` a.e. on `B₁`) with
`0 < θ ≤ ω ≤ max 1 (4 * M)`, `θ ≤ 1`, and `ρ ≤ ω`, `v = ((w + θ / ω)⁻¹ - 4)_+` satisfies
`essSupOn (openCube 0 (1 / 2)) (W1p.value v) ≤ K_max`. -/
theorem essSupOn_shiftedInvW1p_half_le (hN : 1 ≤ N) {Ω : Opens E}
    {a : Fin N → E → E → ℝ} {p : Fin N → ℝ} {K₁ K₂ M : ℝ}
    (ha : IsAnisotropicEllipticCoeff Ω a p K₁ K₂) {f : E → ℝ}
    (hf : IntegrableOn f (Ω : Set E) volume) {u : W1p (volume : Measure E) Ω 1}
    {ω : ℝ} (hω : 0 < ω) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : anisotropicBox hN p ω x₀ ρ ≤ Ω)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (μ : ℝ)
    (hw_sol : IsWeakSolution (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ s) p
      (anisotropicRescaleSource hN p ω x₀ ρ s f)
      (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u))
    (hw_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      0 ≤ W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x)
    (hw_le_one : ∀ᵐ x ∂(volume : Measure E).restrict (openCube (0 : Fin N → ℝ) 1 : Set E),
      W1p.value (anisotropicRescale hN p ω hω x₀ ρ hρ hVΩ s μ u) x ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ 1) (hρω : ρ ≤ ω) (hθω : θ ≤ ω)
    (hωM : ω ≤ max 1 (4 * M)) (htop : supCubeWolffPotential Ω f (2 * ρ) < ⊤) :
    let lam := oscLam hN p
    let γ := kmConst hN p K₁ K₂ M lam
    let v := shiftedInvW1p (div_pos hθ (hθ.trans_le hθω)) hw_nonneg
    essSupOn (openCube (0 : Fin N → ℝ) (1 / 2) : Set E) (W1p.value v) ≤
      1 + 2 * kmStepRatio hN p lam + 2 * γ + oscSupPrefac hN p K₁ K₂ M *
        (θ ^ (-kmGamma1 hN p lam) * ∫ x in (openCube (0 : Fin N → ℝ) 1 : Set E),
          W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))) ^ (1 / kmDecayExp hN p lam) +
      oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
        (supCubeWolffPotential Ω f (2 * ρ)).toReal := by
  dsimp only
  have hp := ha.exponents
  have hK₁ := ha.k1_pos
  have hK₂ := ha.k2_pos
  have hN2 : 2 ≤ N := hp.two_le_dim
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hlam := oscLam_pos hN hp
  have hlam_lt := oscLam_lt hN hp
  have hdec_pos := kmDecayExp_pos hN hp hlam.le
  let lam := oscLam hN p
  let κ := kmKappa hN p K₁ K₂ M lam
  let γ := kmConst hN p K₁ K₂ M lam
  let c₀ := kmStepRatio hN p lam
  have hκ_pos : 0 < κ := kmKappa_pos hN hp hK₁ hK₂ hlam M
  have hγ_pos : 0 < γ := kmConst_pos hN p K₁ K₂ M lam
  let α : ℝ := θ / ω
  have hα_pos : 0 < α := div_pos hθ (hθ.trans_le hθω)
  let v := shiftedInvW1p hα_pos hw_nonneg
  let B₁ : Set E := openCube (0 : Fin N → ℝ) 1
  let B_half : Set E := openCube (0 : Fin N → ℝ) (1 / 2)
  have hB1_meas : MeasurableSet B₁ := (openCube (0 : Fin N → ℝ) 1).isOpen.measurableSet
  have hv_meas : Measurable (W1p.value v : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hv_nonneg : ∀ᵐ x ∂(volume : Measure E).restrict B₁, 0 ≤ W1p.value v x := by
    filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg] with x hx
    rw [hx]; exact shiftedInvVal_nonneg _ _
  have hv_bdd_alpha : ∀ᵐ x ∂(volume : Measure E).restrict B₁, |W1p.value v x| ≤ α⁻¹ := by
    filter_upwards [value_shiftedInvW1p_ae hα_pos hw_nonneg, hw_nonneg] with x hx hwn
    rw [hx, abs_of_nonneg (shiftedInvVal_nonneg _ _)]
    exact shiftedInvVal_le hα_pos hwn
  have hexp_pos : 0 < (1 + lam) * (pMax hN p - 1) :=
    zero_lt_one.trans (one_lt_mul_pMax_sub_one hN2 hp hlam)
  have hv_int_B1 : IntegrableOn (fun x ↦ W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)))
      B₁ volume := by
    have hB1_fin : volume B₁ < ⊤ := (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top
    refine (integrableOn_const (C := α⁻¹ ^ ((1 + lam) * (pMax hN p - 1))) hB1_fin.ne).mono'
      ((hv_meas.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hv_bdd_alpha, hv_nonneg] with x hxb hxn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hxn _)]
    rw [abs_of_nonneg hxn] at hxb
    exact Real.rpow_le_rpow hxn hxb hexp_pos.le
  let I_v : ℝ := ∫ x in B₁, W1p.value v x ^ ((1 + lam) * (pMax hN p - 1)) ∂volume
  have hI_v_nn : 0 ≤ I_v := by
    have hnonneg_eq : (fun x ↦ W1p.value v x ^ ((1 + lam) * (pMax hN p - 1))) =ᵐ[
        (volume : Measure E).restrict B₁]
        fun x ↦ max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
      filter_upwards [hv_nonneg] with x hxn; rw [max_eq_left hxn]
    dsimp only [I_v]
    rw [integral_congr_ae hnonneg_eq]
    exact setIntegral_nonneg hB1_meas fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  let K_max : ℝ :=
    1 + 2 * kmStepRatio hN p lam + 2 * γ + oscSupPrefac hN p K₁ K₂ M *
      (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) +
      oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
        (supCubeWolffPotential Ω f (2 * ρ)).toReal
  have ha_B1 : IsAnisotropicEllipticCoeff (openCube (0 : Fin N → ℝ) 1)
      (anisotropicRescaleCoeff hN a p ω x₀ ρ s) p K₁ K₂ :=
    isAnisotropicEllipticCoeff_anisotropicRescaleCoeff hN ha hω x₀ hρ hVΩ hs
  have hf_B1 : IntegrableOn (anisotropicRescaleSource hN p ω x₀ ρ s f) B₁ volume :=
    integrableOn_anisotropicRescaleSource hN p hf hω x₀ hρ hVΩ s
  have hv_max_B1 : IntegrableOn
      (fun x ↦ max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1))) B₁ volume :=
    hv_int_B1.congr_fun_ae (hv_nonneg.mono fun x hxn ↦ by dsimp only; rw [max_eq_left hxn])
  have hy_bound : ∀ y ∈ B_half, ∀ J : ℕ, 1 ≤ J →
      kmLevel hN p lam κ θ (W1p.value v) y J ≤ K_max := by
    intro y hy J hJ
    let k := kmLevel hN p lam κ θ (W1p.value v) y
    let δ := kmDelta hN p lam κ θ (W1p.value v) y
    have hstep : ∀ j : ℕ, 1 ≤ j → δ j ≤ (1 / 2 : ℝ) * δ (j - 1) + γ * kmRadius j +
        γ * (θ ^ (-kmGamma1 hN p lam) *
          ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
            |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) :=
      fun j hj ↦ kilpelainenMalyLemma hN ha_B1 hf_B1 hw_sol hw_nonneg hw_le_one hlam hlam_lt
        hθ hθω hωM hy hj
    have hI_y_le : kmInitI hN p lam κ θ (W1p.value v) y ≤
        κ ^ (-(1 / kmDecayExp hN p lam)) *
          (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) := by
      have hQ_sub : (openCube y.ofLp (1 / 2) : Set E) ⊆ B₁ :=
        openCube_sub_unitCube_local hy (by norm_num) le_rfl
      have hint_mono : ∫ x in (openCube y.ofLp (1 / 2) : Set E),
            max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) ∂volume ≤ I_v := by
        have h1 := setIntegral_mono_set hv_max_B1
          (Eventually.of_forall fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
          (Eventually.of_forall hQ_sub)
        refine h1.trans_eq ?_
        dsimp only [I_v]
        refine integral_congr_ae ?_
        filter_upwards [hv_nonneg] with x hxn
        rw [max_eq_left hxn]
      have harg_le : θ ^ (-kmGamma1 hN p lam) / κ *
            ∫ x in (openCube y.ofLp (1 / 2) : Set E),
              max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) ∂volume ≤
          κ⁻¹ * (θ ^ (-kmGamma1 hN p lam) * I_v) := by
        calc θ ^ (-kmGamma1 hN p lam) / κ *
              ∫ x in (openCube y.ofLp (1 / 2) : Set E),
                max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1)) ∂volume
            ≤ θ ^ (-kmGamma1 hN p lam) / κ * I_v :=
              mul_le_mul_of_nonneg_left hint_mono (div_nonneg (Real.rpow_nonneg hθ.le _) hκ_pos.le)
          _ = κ⁻¹ * (θ ^ (-kmGamma1 hN p lam) * I_v) := by ring
      rw [kmInitI_def]
      calc (θ ^ (-kmGamma1 hN p lam) / κ *
            ∫ x in (openCube y.ofLp (1 / 2) : Set E),
              max (W1p.value v x) 0 ^ ((1 + lam) * (pMax hN p - 1))) ^
              (1 / kmDecayExp hN p lam)
          ≤ (κ⁻¹ * (θ ^ (-kmGamma1 hN p lam) * I_v)) ^ (1 / kmDecayExp hN p lam) :=
            Real.rpow_le_rpow (mul_nonneg (div_nonneg (Real.rpow_nonneg hθ.le _) hκ_pos.le)
              (setIntegral_nonneg (openCube y.ofLp (1 / 2)).isOpen.measurableSet fun _ _ ↦
                Real.rpow_nonneg (le_max_right _ _) _)) harg_le (one_div_nonneg.2 hdec_pos.le)
        _ = κ ^ (-(1 / kmDecayExp hN p lam)) *
              (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) := by
            rw [Real.mul_rpow (inv_nonneg.2 hκ_pos.le)
              (mul_nonneg (Real.rpow_nonneg hθ.le _) hI_v_nn),
              ← Real.rpow_neg_one κ, ← Real.rpow_mul hκ_pos.le, neg_one_mul]
    have hsum_step : ∑ j ∈ Finset.Ico 1 J, δ j ≤
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 J, δ (j - 1) +
        γ * ∑ j ∈ Finset.Ico 1 J, kmRadius j +
        γ * ∑ j ∈ Finset.Ico 1 J, (θ ^ (-kmGamma1 hN p lam) *
          ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
            |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) := by
      have h1 := Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_Ico (b := J).1 hj).1
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h1
    have hsum_shift : ∑ j ∈ Finset.Ico 1 J, δ (j - 1) =
        δ 0 + ∑ j ∈ Finset.Ico 1 J, δ j - δ (J - 1) := by
      rcases eq_or_lt_of_le hJ with rfl | hJ1
      · simp
      · have hL : ∑ j ∈ Finset.Ico 1 J, δ (j - 1) = ∑ m ∈ Finset.range (J - 1), δ m :=
          sum_Ico_one_shift δ J
        have hR : ∑ j ∈ Finset.Ico 1 J, δ j = ∑ m ∈ Finset.Ico 1 (J - 1), δ m + δ (J - 1) := by
          rw [← Finset.sum_Ico_succ_top (by omega : 1 ≤ J - 1), Nat.sub_add_cancel hJ]
        have h0 : ∑ m ∈ Finset.range (J - 1), δ m = δ 0 + ∑ m ∈ Finset.Ico 1 (J - 1), δ m := by
          rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < J - 1)]
        linarith
    have hsum_rad : ∑ j ∈ Finset.Ico 1 J, kmRadius j ≤ 1 := by
      have hle : ∑ j ∈ Finset.Ico 1 J, kmRadius j ≤ ∑ j ∈ Finset.range J, kmRadius j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico_left (Nat.zero_le 1))
          fun _ _ _ ↦ (kmRadius_pos _).le
      have hgeom : ∀ n, ∑ j ∈ Finset.range n, kmRadius j = 1 - (1 / 2 : ℝ) ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, kmRadius_def, pow_succ]
          ring
      have hgeomJ := hgeom J
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
      linarith
    let y_orig : E := anisotropicRescaleMap hN p ω x₀ ρ y
    have hy_orig_mem : y_orig ∈ (Ω : Set E) :=
      hVΩ (mapsTo_anisotropicRescaleMap hN p hω x₀ hρ
        (openCube_mono_local (0 : Fin N → ℝ) (by norm_num : (1 / 2 : ℝ) ≤ 1) hy))
    have hsum_f : ∑ j ∈ Finset.Ico 1 J, (θ ^ (-kmGamma1 hN p lam) *
          ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
            |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) ≤
        (Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
          (supCubeWolffPotential Ω f (2 * ρ)).toReal := by
      have hterm_le : ∀ j ∈ Finset.Ico 1 J,
          (θ ^ (-kmGamma1 hN p lam) *
            ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
              |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) ≤
            θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
              ((zeroExtAbsMeasure Ω f
                (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ ((j - 1) + 1)) : Set E)).toReal) ^
                (1 / ((N : ℝ) - 1)) := by
        intro j _
        let Qj : Set E := openCube y.ofLp (kmRadius (j - 1))
        let Bj' : Set E := openCube y_orig.ofLp (ρ / (2 : ℝ) ^ ((j - 1) + 1))
        have hQj_meas : MeasurableSet Qj :=
          (openCube y.ofLp (kmRadius (j - 1))).isOpen.measurableSet
        have hBj'_meas : MeasurableSet Bj' :=
          (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ ((j - 1) + 1))).isOpen.measurableSet
        have hrescale := setIntegral_abs_anisotropicRescaleSource (hN := hN) hp hω x₀ hρ hs f
          hQj_meas
        have hsub : anisotropicRescaleMap hN p ω x₀ ρ '' Qj ⊆ Bj' ∩ (Ω : Set E) :=
          dyadic_rescale_box_subset hN hp hω hρ hρω hVΩ hy (j - 1)
        have hf_Bj' : IntegrableOn (fun z ↦ |f z|) (Bj' ∩ (Ω : Set E)) volume :=
          (hf.mono_set inter_subset_right).abs
        have hint_le : ∫ z in anisotropicRescaleMap hN p ω x₀ ρ '' Qj, |f z| ∂volume ≤
            (zeroExtAbsMeasure Ω f Bj').toReal := by
          rw [zeroExtAbsMeasure_apply_eq_ofReal hBj'_meas (hf.mono_set inter_subset_right),
            ENNReal.toReal_ofReal (setIntegral_nonneg (hBj'_meas.inter Ω.isOpen.measurableSet)
              fun _ _ ↦ abs_nonneg _)]
          exact setIntegral_mono_set hf_Bj' (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall hsub)
        have hμ_nn : 0 ≤ (zeroExtAbsMeasure Ω f Bj').toReal := ENNReal.toReal_nonneg
        have hsrc_le : ∫ x in Qj, |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume ≤
            ω ^ (1 - (N : ℝ)) * (zeroExtAbsMeasure Ω f Bj').toReal := by
          rw [hrescale]
          exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hω.le _)
        have hcomb : θ ^ (-kmGamma1 hN p lam) *
              ∫ x in Qj, |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume ≤
            θ ^ (-kmGamma1 hN p lam) * (ω ^ (1 - (N : ℝ)) * (zeroExtAbsMeasure Ω f Bj').toReal) :=
          mul_le_mul_of_nonneg_left hsrc_le (Real.rpow_nonneg hθ.le _)
        have hpow_le := Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg hθ.le _)
            (setIntegral_nonneg hQj_meas fun _ _ ↦ abs_nonneg _))
          hcomb (div_nonneg zero_le_one hN1.le)
        have hω_pow : (ω ^ (1 - (N : ℝ))) ^ (1 / ((N : ℝ) - 1)) = ω⁻¹ := by
          rw [← Real.rpow_mul hω.le,
            show (1 - (N : ℝ)) * (1 / ((N : ℝ) - 1)) = -1 by field_simp [hN1.ne']; ring,
            Real.rpow_neg_one]
        have hω_θ : ω⁻¹ ≤ θ ^ (-(N : ℝ) / ((N : ℝ) - 1)) := by
          have h1 : ω⁻¹ ≤ θ⁻¹ := (inv_le_inv₀ (hθ.trans_le hθω) hθ).2 hθω
          have h2 : θ⁻¹ ≤ θ ^ (-(N : ℝ) / ((N : ℝ) - 1)) := by
            rw [← Real.rpow_neg_one θ]
            exact Real.rpow_le_rpow_of_exponent_ge hθ hθ_le
              (by rw [neg_div, le_neg, neg_neg]; exact (one_le_div hN1).2 (by linarith))
          exact h1.trans h2
        have hθ_comb : (θ ^ (-kmGamma1 hN p lam)) ^ (1 / ((N : ℝ) - 1)) *
              θ ^ (-(N : ℝ) / ((N : ℝ) - 1)) =
            θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) := by
          rw [← Real.rpow_mul hθ.le, ← Real.rpow_add hθ]; congr 1; ring
        calc (θ ^ (-kmGamma1 hN p lam) *
                ∫ x in Qj, |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^
                  (1 / ((N : ℝ) - 1))
            ≤ (θ ^ (-kmGamma1 hN p lam) * (ω ^ (1 - (N : ℝ)) *
                (zeroExtAbsMeasure Ω f Bj').toReal)) ^ (1 / ((N : ℝ) - 1)) := hpow_le
          _ = (θ ^ (-kmGamma1 hN p lam)) ^ (1 / ((N : ℝ) - 1)) *
                ((ω ^ (1 - (N : ℝ))) ^ (1 / ((N : ℝ) - 1)) *
                  ((zeroExtAbsMeasure Ω f Bj').toReal) ^ (1 / ((N : ℝ) - 1))) := by
              rw [Real.mul_rpow (Real.rpow_nonneg hθ.le _)
                (mul_nonneg (Real.rpow_nonneg hω.le _) hμ_nn),
                Real.mul_rpow (Real.rpow_nonneg hω.le _) hμ_nn]
          _ = (θ ^ (-kmGamma1 hN p lam)) ^ (1 / ((N : ℝ) - 1)) *
                (ω⁻¹ * ((zeroExtAbsMeasure Ω f Bj').toReal) ^ (1 / ((N : ℝ) - 1))) := by rw [hω_pow]
          _ ≤ (θ ^ (-kmGamma1 hN p lam)) ^ (1 / ((N : ℝ) - 1)) *
                (θ ^ (-(N : ℝ) / ((N : ℝ) - 1)) *
                  ((zeroExtAbsMeasure Ω f Bj').toReal) ^ (1 / ((N : ℝ) - 1))) := by
              gcongr
          _ = θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
                ((zeroExtAbsMeasure Ω f Bj').toReal) ^ (1 / ((N : ℝ) - 1)) := by
              rw [← mul_assoc, hθ_comb]
      have hsum1 := Finset.sum_le_sum hterm_le
      rw [← Finset.mul_sum] at hsum1
      have hshift : ∑ j ∈ Finset.Ico 1 J,
            ((zeroExtAbsMeasure Ω f
              (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ ((j - 1) + 1)) : Set E)).toReal) ^
              (1 / ((N : ℝ) - 1)) ≤
          ∑ m ∈ Finset.range J,
            ((zeroExtAbsMeasure Ω f
              (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ (m + 1)) : Set E)).toReal) ^
              (1 / ((N : ℝ) - 1)) := by
        rw [sum_Ico_one_shift (fun m ↦ ((zeroExtAbsMeasure Ω f
          (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ (m + 1)) : Set E)).toReal) ^
          (1 / ((N : ℝ) - 1))) J]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le J 1))
          fun _ _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hwolff := dyadic_wolff_sum_le hN2 hf hy_orig_mem hρ htop J
      calc ∑ j ∈ Finset.Ico 1 J, (θ ^ (-kmGamma1 hN p lam) *
              ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
                |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1))
          ≤ θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
              ∑ m ∈ Finset.range J,
                ((zeroExtAbsMeasure Ω f
                  (openCube y_orig.ofLp (ρ / (2 : ℝ) ^ (m + 1)) : Set E)).toReal) ^
                  (1 / ((N : ℝ) - 1)) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hshift (Real.rpow_nonneg hθ.le _))
        _ ≤ θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
              ((Real.log 2)⁻¹ * (supCubeWolffPotential Ω f (2 * ρ)).toReal) :=
            mul_le_mul_of_nonneg_left hwolff (Real.rpow_nonneg hθ.le _)
        _ = (Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
              (supCubeWolffPotential Ω f (2 * ρ)).toReal := by ring
    have hδJ_nn : 0 ≤ δ (J - 1) := (kmDelta_pos hN hp hlam.le κ θ (W1p.value v) y (J - 1)).le
    have hsum_J : ∑ j ∈ Finset.Ico 1 J, δ j ≤ δ 0 + 2 * γ * 1 +
        2 * γ * ((Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
          (supCubeWolffPotential Ω f (2 * ρ)).toReal) := by
      have h2 : (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 J, δ j ≤ (1 / 2 : ℝ) * δ 0 +
          γ * 1 + γ * ((Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
            (supCubeWolffPotential Ω f (2 * ρ)).toReal) := by
        have hmul1 : γ * ∑ j ∈ Finset.Ico 1 J, kmRadius j ≤ γ * 1 :=
          mul_le_mul_of_nonneg_left hsum_rad hγ_pos.le
        have hmul2 : γ * ∑ j ∈ Finset.Ico 1 J, (θ ^ (-kmGamma1 hN p lam) *
              ∫ x in (openCube y.ofLp (kmRadius (j - 1)) : Set E),
                |anisotropicRescaleSource hN p ω x₀ ρ s f x| ∂volume) ^ (1 / ((N : ℝ) - 1)) ≤
            γ * ((Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
              (supCubeWolffPotential Ω f (2 * ρ)).toReal) :=
          mul_le_mul_of_nonneg_left hsum_f hγ_pos.le
        linarith
      linarith
    have hkJ_eq : k J = k 0 + δ 0 + ∑ j ∈ Finset.Ico 1 J, δ j := by
      have hk1 : k 1 = k 0 + δ 0 := kmLevel_succ hN p lam κ θ (W1p.value v) y 0
      have hrec : ∀ n, 1 ≤ n → k n = k 1 + ∑ j ∈ Finset.Ico 1 n, δ j := fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        induction m with
        | zero => simp
        | succ m ih =>
          have ih' := ih (by omega)
          have hstep_k : k (m + 1 + 1) = k (m + 1) + δ (m + 1) :=
            kmLevel_succ hN p lam κ θ (W1p.value v) y (m + 1)
          rw [hstep_k, ih', show m + 1 + 1 = (m + 1) + 1 from rfl,
            Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1) (f := δ), add_assoc]
      rw [hrec J hJ, hk1, add_assoc]
    have hδ0_le : δ 0 ≤ c₀ * k 0 := kmDelta_zero_le hN hp hlam.le κ θ (W1p.value v) y
    have hk0_le : k 0 ≤ 1 + κ ^ (-(1 / kmDecayExp hN p lam)) *
        (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) := by
      dsimp only [k]
      rw [kmLevel_zero]
      exact max_le (le_add_of_nonneg_of_le zero_le_one hI_y_le) (le_add_of_nonneg_right
        (mul_nonneg (Real.rpow_nonneg hκ_pos.le _) (Real.rpow_nonneg (mul_nonneg
          (Real.rpow_nonneg hθ.le _) hI_v_nn) _)))
    have hpre_bound : k 0 + 2 * δ 0 + 2 * γ * 1 ≤
        1 + 2 * kmStepRatio hN p lam + 2 * γ + oscSupPrefac hN p K₁ K₂ M *
          (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) := by
      have hc0_nn : 0 ≤ 1 + 2 * c₀ := by linarith [one_lt_kmStepRatio hN hp hlam.le]
      have hcomb : k 0 + 2 * δ 0 ≤ (1 + 2 * c₀) * k 0 := by linarith
      calc k 0 + 2 * δ 0 + 2 * γ * 1
          ≤ (1 + 2 * c₀) * k 0 + 2 * γ := by linarith
        _ ≤ (1 + 2 * c₀) * (1 + κ ^ (-(1 / kmDecayExp hN p lam)) *
              (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam)) + 2 * γ := by gcongr
        _ = 1 + 2 * kmStepRatio hN p lam + 2 * γ + oscSupPrefac hN p K₁ K₂ M *
              (θ ^ (-kmGamma1 hN p lam) * I_v) ^ (1 / kmDecayExp hN p lam) := by
            simp only [oscSupPrefac, lam, κ, γ, c₀]; ring
    have hwolf_eq : 2 * γ * ((Real.log 2)⁻¹ * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
          (supCubeWolffPotential Ω f (2 * ρ)).toReal) =
        oscSupWolffConst hN p K₁ K₂ M * θ ^ (-(kmGamma1 hN p lam + (N : ℝ)) / ((N : ℝ) - 1)) *
          (supCubeWolffPotential Ω f (2 * ρ)).toReal := by
      dsimp only [oscSupWolffConst, lam, γ]; ring
    change k J ≤ K_max
    rw [hkJ_eq]; linarith
  have hg_memLp : MemLp (fun x ↦ B₁.indicator
      (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) x)
      (ENNReal.ofReal 2) volume := by
    let g : E → ℝ := B₁.indicator
      (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1)))
    have hg_meas : AEStronglyMeasurable g volume :=
      (((hv_meas.sub measurable_const).max measurable_const).pow_const _).indicator
        hB1_meas |>.aestronglyMeasurable
    have hK_nn : 0 ≤ K_max := by
      have hy0 : (0 : E) ∈ B_half :=
        (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).2 fun _ ↦ by
          simp only [PiLp.zero_apply, Pi.zero_apply, sub_zero, abs_zero]; norm_num
      have h1 := hy_bound 0 hy0 1 le_rfl
      exact (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) 0 1)).trans h1
    have hvol_B1 : volume B₁ ≠ ⊤ := (isBounded_openCube (0 : Fin N → ℝ) 1).measure_lt_top.ne
    have hbound_C : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure E).restrict B₁, |g x| ≤ C := by
      refine ⟨α⁻¹ ^ ((1 + lam) * (pMax hN p - 1)), ?_⟩
      filter_upwards [hv_bdd_alpha, hv_nonneg, ae_restrict_mem hB1_meas] with x hxb hxn hxB
      rw [abs_of_nonneg hxn] at hxb
      have hmax : max (W1p.value v x - K_max) 0 ≤ α⁻¹ :=
        max_le (by linarith) (inv_nonneg.2 hα_pos.le)
      dsimp only [g]
      rw [indicator_of_mem hxB, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact Real.rpow_le_rpow (le_max_right _ _) hmax hexp_pos.le
    obtain ⟨C, hC⟩ := hbound_C
    have hC_nn : 0 ≤ C := by
      have hB1_ne : volume B₁ ≠ 0 :=
        ((openCube (0 : Fin N → ℝ) 1).isOpen.measure_pos volume
          ((openCube_nonempty_iff).2 one_pos)).ne'
      have _ : (ae (volume.restrict B₁)).NeBot := ae_restrict_neBot.2 hB1_ne
      obtain ⟨_, hx⟩ := hC.exists
      exact (abs_nonneg _).trans hx
    have hg_const : MemLp (B₁.indicator (fun _ : E ↦ C)) (ENNReal.ofReal 2) volume := by
      simpa using memLp_indicator_const (ENNReal.ofReal 2)
        hB1_meas.nullMeasurableSet C (Or.inr hvol_B1)
    refine hg_const.mono' hg_meas ?_
    have hae_B1 : ∀ᵐ x ∂volume, x ∈ B₁ → |g x| ≤ C := (ae_restrict_iff' hB1_meas).1 hC
    filter_upwards [hae_B1] with x hx
    by_cases hxB : x ∈ B₁
    · simp only [Real.norm_eq_abs, indicator_of_mem hxB]
      have h1 := hx hxB
      dsimp only [g] at h1
      rw [indicator_of_mem hxB] at h1
      exact h1
    · simp [indicator_of_notMem hxB]
  have hB_half_ae_le : ∀ᵐ y ∂(volume : Measure E).restrict B_half,
      B₁.indicator
        (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) y ≤ 0 := by
    refine ae_le_zero_of_tendsto_setAverage_openBox_zero (by norm_num : (1 : ℝ) < 2) hg_memLp
      fun y hy ↦ ?_
    let δ := kmDelta hN p lam κ θ (W1p.value v) y
    let k := kmLevel hN p lam κ θ (W1p.value v) y
    let r : ℕ → Fin N → ℝ := fun j ↦ anisotropicBoxHalfSide hN p (δ j) (kmRadius j / 2)
    have hδ_pos : ∀ j, 0 < δ j := fun j ↦ kmDelta_pos hN hp hlam.le κ θ (W1p.value v) y j
    have hr_pos : ∀ j i, 0 < r j i := fun j i ↦
      anisotropicBoxHalfSide_pos hN p (hδ_pos j) (half_pos (kmRadius_pos j)) i
    have hδ_geom : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * δ 0 ≤ δ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := half_mul_kmDelta_le hN hp hlam.le κ θ (W1p.value v) y j
        rw [pow_succ', mul_assoc]; linarith
    have hr_zero : ∀ i : Fin N, Tendsto (fun j ↦ r j i) atTop (𝓝 0) := fun i ↦ by
      have hpi := hp.pos i
      let C_i : ℝ := (1 / 2 : ℝ) ^ (2 * pMax hN p / p i) *
        δ 0 ^ (-((pMax hN p - p i) / p i))
      have hle : ∀ j : ℕ, r j i ≤ C_i * (1 / 2 : ℝ) ^ j := fun j ↦ by
        dsimp only [r]; rw [anisotropicBoxHalfSide_def]
        have hexp_nn : 0 ≤ (pMax hN p - p i) / p i :=
          div_nonneg (sub_nonneg.2 (le_pMax hN hp.monotone i)) hpi.le
        have hδ_pow : ((1 / 2 : ℝ) ^ j * δ 0) ^ ((pMax hN p - p i) / p i) ≤
            (δ j) ^ ((pMax hN p - p i) / p i) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) (hδ_pos 0).le) (hδ_geom j) hexp_nn
        have hr_eq : kmRadius j / 2 = (1 / 2 : ℝ) ^ (j + 2) := by
          rw [kmRadius_def, pow_succ']; ring
        have hsub : (kmRadius j / 2) ^ (pMax hN p / p i) / (δ j) ^ ((pMax hN p - p i) / p i) ≤
            (kmRadius j / 2) ^ (pMax hN p / p i) /
              ((1 / 2 : ℝ) ^ j * δ 0) ^ ((pMax hN p - p i) / p i) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (half_pos (kmRadius_pos j)).le _)
            (Real.rpow_pos_of_pos (mul_pos (by positivity) (hδ_pos 0)) _) hδ_pow
        refine hsub.trans_eq ?_
        rw [hr_eq, Real.mul_rpow (by positivity) (hδ_pos 0).le,
          show ((1 / 2 : ℝ) ^ (j + 2)) = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j by ring,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (1 / 2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num),
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← Real.rpow_neg (hδ_pos 0).le]
        have hhalf : (1 / 2 : ℝ) ^ ((j : ℝ) * (pMax hN p / p i)) *
              (1 / 2 : ℝ) ^ (-((j : ℝ) * ((pMax hN p - p i) / p i))) =
            (1 / 2 : ℝ) ^ (j : ℝ) := by
          rw [← Real.rpow_add (by norm_num),
            show (j : ℝ) * (pMax hN p / p i) + -((j : ℝ) * ((pMax hN p - p i) / p i)) = (j : ℝ) by
              field_simp [hpi.ne']; ring]
        have h2eq : (1 / 2 : ℝ) ^ ((2 : ℕ) * (pMax hN p / p i)) =
            (1 / 2 : ℝ) ^ (2 * pMax hN p / p i) := by
          congr 1; norm_num; ring
        rw [h2eq]
        dsimp only [C_i]
        rw [show (1 / 2 : ℝ) ^ (2 * pMax hN p / p i) * (1 / 2 : ℝ) ^ ((j : ℝ) * (pMax hN p / p i)) *
              ((1 / 2 : ℝ) ^ (-((j : ℝ) * ((pMax hN p - p i) / p i))) *
                δ 0 ^ (-((pMax hN p - p i) / p i))) =
            (1 / 2 : ℝ) ^ (2 * pMax hN p / p i) * δ 0 ^ (-((pMax hN p - p i) / p i)) *
              ((1 / 2 : ℝ) ^ ((j : ℝ) * (pMax hN p / p i)) *
                (1 / 2 : ℝ) ^ (-((j : ℝ) * ((pMax hN p - p i) / p i)))) by ring,
          hhalf, Real.rpow_natCast]
      have ht : Tendsto (fun j : ℕ ↦ C_i * (1 / 2 : ℝ) ^ j) atTop (𝓝 (C_i * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1))
      rw [mul_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun j ↦ (hr_pos j i).le) hle
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have hsummable : Summable δ := by
        refine summable_of_sum_range_le (c := K_max) (fun j ↦ (hδ_pos j).le) fun n ↦ ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Finset.range_zero, Finset.sum_empty]
          have h1 := hy_bound y hy 1 le_rfl
          exact (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) y 1)).trans h1
        · have htel : ∑ j ∈ Finset.range n, δ j = k n - k 0 := by
            induction n with
            | zero => simp
            | succ m ih =>
              rcases Nat.eq_zero_or_pos m with rfl | hm
              · simp [k, δ]
              · rw [Finset.sum_range_succ, ih hm, show k (m + 1) = k m + δ m from
                  kmLevel_succ hN p lam κ θ (W1p.value v) y m]
                ring
          have hk0_nn : 0 ≤ k 0 :=
            (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) y 0))
          linarith [hy_bound y hy n hn]
      exact hsummable.tendsto_atTop_zero
    have havg_tendsto : Tendsto (fun j ↦
        ⨍ z in (openBox y.ofLp (r j) : Set E),
          B₁.indicator (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1)))
            z ∂volume) atTop (𝓝 0) := by
      let C_avg : ℝ := (2 : ℝ) ^ (pMax hN p - N) * θ ^ (kmGamma1 hN p lam) * κ
      have hexp_avg : 0 < kmDecayExp hN p lam + (pMax hN p - (N : ℝ)) :=
        add_pos_of_pos_of_nonneg hdec_pos (sub_nonneg.2 (natCast_le_pMax hN hp))
      have havg_le : ∀ j : ℕ, ⨍ z in (openBox y.ofLp (r j) : Set E),
            B₁.indicator (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1)))
              z ∂volume ≤
          C_avg * δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))) := fun j ↦ by
        let Bj' : Set E := openBox y.ofLp (r j)
        have hBj'_eq : Bj' = (anisotropicBox hN p (δ j) y (kmRadius j / 2) : Set E) := by
          dsimp only [Bj', r]; rw [anisotropicBox_eq_openBox_halfSide]
        have hr_le_d : kmRadius j ≤ δ j :=
          kmRadius_le_kmDelta hN hp hlam.le κ θ (W1p.value v) y j
        have hBj'_sub_Bj : Bj' ⊆ (anisotropicBox hN p (δ j) y (kmRadius j) : Set E) := by
          rw [hBj'_eq]
          exact anisotropicBox_mono_radius hN hp (hδ_pos j).le y (half_pos (kmRadius_pos j)).le
            (by linarith [kmRadius_pos j])
        have hBj_sub_B1 : (anisotropicBox hN p (δ j) y (kmRadius j) : Set E) ⊆ B₁ :=
          anisotropicBox_kmRadius_sub_unitCube_local hN hp hy j hr_le_d
        have hBj'_sub_B1 : Bj' ⊆ B₁ := hBj'_sub_Bj.trans hBj_sub_B1
        have hcut1 : ∀ z ∈ Bj', anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z = 1 :=
          fun z hz ↦ anisotropicBoxCutoffFun_eq_one_of_mem hp (hδ_pos j) y (kmRadius_pos j)
            (hBj'_eq ▸ hz)
        have hm_sub : 0 < kmCutoffPowerM hN p lam - pMax hN p :=
          sub_pos.2 (pMax_lt_kmCutoffPowerM hN hp hlam hlam_lt)
        have hk_le_Kmax : k j ≤ K_max := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact (kmLevel_strictMono hN hp hlam.le κ θ (W1p.value v) y zero_lt_one).le.trans
              (hy_bound y hy 1 le_rfl)
          · exact hy_bound y hy j hj
        have hvol_Bj' : volume.real Bj' =
            (2 : ℝ) ^ N * (kmRadius j / 2) ^ pMax hN p / δ j ^ (pMax hN p - (N : ℝ)) := by
          rw [hBj'_eq, measureReal_def,
            volume_anisotropicBox hN hp (hδ_pos j) y (half_pos (kmRadius_pos j)),
            ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
              (Real.rpow_nonneg (half_pos (kmRadius_pos j)).le _))
              (Real.rpow_nonneg (hδ_pos j).le _))]
        have hA_le : kmLevelIntegral hN p lam θ (W1p.value v) y j (k j) (k (j + 1)) ≤ κ :=
          kmLevelIntegral_le_kappa hN hp hlam hlam_lt hκ_pos hθ hv_meas.aestronglyMeasurable
            hv_max_B1 hy j
        have hk_succ_eq : k (j + 1) - k j = δ j := by
          dsimp only [k, δ]
          rw [kmLevel_succ, add_sub_cancel_left]
        rw [kmLevelIntegral_def, hk_succ_eq] at hA_le
        have hint_Bj' : ∫ z in Bj', B₁.indicator
              (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) z ∂volume ≤
            δ j ^ ((1 + lam) * (pMax hN p - 1)) *
              ∫ z in (anisotropicBox hN p (δ j) y (kmRadius j) : Set E),
                max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                  anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p) ∂volume := by
          have hint_B1_sub : IntegrableOn
              (fun z ↦ B₁.indicator (fun z ↦
                max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) z) Bj' volume := by
            have h1 : IntegrableOn
                (fun z ↦ max (W1p.value v z) 0 ^ ((1 + lam) * (pMax hN p - 1))) Bj' volume :=
              hv_max_B1.mono_set hBj'_sub_B1
            have hK_nn' : 0 ≤ K_max := by
              have hy0 : (0 : E) ∈ B_half :=
                (mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).2 fun _ ↦ by
                  simp only [PiLp.zero_apply, Pi.zero_apply, sub_zero, abs_zero]; norm_num
              exact (zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) 0 1)).trans
                (hy_bound 0 hy0 1 le_rfl)
            refine h1.mono'
              ((((hv_meas.sub measurable_const).max measurable_const).pow_const _).indicator
                hB1_meas).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem (openBox y.ofLp (r j)).isOpen.measurableSet] with z hzB'
            rw [indicator_of_mem (hBj'_sub_B1 hzB'),
              Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
            exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith))
              hexp_pos.le
          have hint_Bj_sub : IntegrableOn
              (fun z ↦ δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                  anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p)))
              (anisotropicBox hN p (δ j) y (kmRadius j) : Set E) volume := by
            have h1 : IntegrableOn
                (fun z ↦ max (W1p.value v z) 0 ^ ((1 + lam) * (pMax hN p - 1)))
                (anisotropicBox hN p (δ j) y (kmRadius j) : Set E) volume :=
              hv_max_B1.mono_set hBj_sub_B1
            have hm_cut : Continuous fun z ↦
                anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                  (kmCutoffPowerM hN p lam - pMax hN p) := by
              have heq : (fun z ↦ anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p)) =
                  fun z ↦ |anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z| ^
                    (kmCutoffPowerM hN p lam - pMax hN p) := funext fun z ↦ by
                rw [abs_of_nonneg (anisotropicBoxCutoffFun_nonneg hN p (δ j) y (kmRadius j) z)]
              rw [heq]
              exact (contDiff_anisotropicBoxCutoffFun hN p (δ j) y
                (kmRadius j)).continuous.abs.rpow_const fun _ ↦ Or.inr hm_sub.le
            refine h1.mono' (((((hv_meas.sub measurable_const).div_const _).max
              measurable_const).pow_const _).mul hm_cut.measurable |>.const_mul
                _).aestronglyMeasurable ?_
            filter_upwards with z
            have hcut_nn := anisotropicBoxCutoffFun_nonneg hN p (δ j) y (kmRadius j) z
            have hcut_le := Real.rpow_le_one hcut_nn
              (anisotropicBoxCutoffFun_le_one hN p (δ j) y (kmRadius j) z) hm_sub.le
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hδ_pos j).le _)
              (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
                (Real.rpow_nonneg hcut_nn _)))]
            calc δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                  (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                    anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                      (kmCutoffPowerM hN p lam - pMax hN p))
                ≤ δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                    (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut_le
                    (Real.rpow_nonneg (le_max_right _ _) _)) (Real.rpow_nonneg (hδ_pos j).le _)
              _ = max (W1p.value v z - k j) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
                  rw [mul_one, ← Real.mul_rpow (hδ_pos j).le (le_max_right _ _),
                    mul_max_of_nonneg _ _ (hδ_pos j).le, mul_zero,
                    mul_div_cancel₀ _ (hδ_pos j).ne']
              _ ≤ max (W1p.value v z) 0 ^ ((1 + lam) * (pMax hN p - 1)) := by
                  have hk_nn :=
                    zero_le_one.trans (one_le_kmLevel hN hp hlam.le κ θ (W1p.value v) y j)
                  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith))
                    hexp_pos.le
          have hmono1 : ∫ z in Bj', B₁.indicator
                (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) z ∂volume ≤
              ∫ z in Bj', δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                  anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p)) ∂volume := by
            refine setIntegral_mono_on hint_B1_sub (hint_Bj_sub.mono_set hBj'_sub_Bj)
              (openBox y.ofLp (r j)).isOpen.measurableSet fun z hzB' ↦ ?_
            rw [indicator_of_mem (hBj'_sub_B1 hzB'), hcut1 z hzB', Real.one_rpow, mul_one,
              ← Real.mul_rpow (hδ_pos j).le (le_max_right _ _),
              mul_max_of_nonneg _ _ (hδ_pos j).le, mul_zero,
              mul_div_cancel₀ _ (hδ_pos j).ne']
            exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith))
              hexp_pos.le
          have hmono2 : ∫ z in Bj', δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                  anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p)) ∂volume ≤
              ∫ z in (anisotropicBox hN p (δ j) y (kmRadius j) : Set E),
                δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                  (max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                    anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                      (kmCutoffPowerM hN p lam - pMax hN p)) ∂volume :=
            setIntegral_mono_set hint_Bj_sub (Eventually.of_forall fun z ↦
              mul_nonneg (Real.rpow_nonneg (hδ_pos j).le _) (mul_nonneg
                (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg
                  (anisotropicBoxCutoffFun_nonneg hN p (δ j) y (kmRadius j) z) _)))
              (Eventually.of_forall hBj'_sub_Bj)
          exact (hmono1.trans hmono2).trans_eq (integral_const_mul _ _)
        have hI_le : ∫ z in (anisotropicBox hN p (δ j) y (kmRadius j) : Set E),
              max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                  (kmCutoffPowerM hN p lam - pMax hN p) ∂volume ≤
            θ ^ kmGamma1 hN p lam * kmRadius j ^ pMax hN p *
              δ j ^ ((N : ℝ) - pMax hN p) * κ := by
          have hpos1 : 0 < θ ^ (-kmGamma1 hN p lam) := Real.rpow_pos_of_pos hθ _
          have hpos2 : 0 < δ j ^ (pMax hN p - (N : ℝ)) / kmRadius j ^ pMax hN p :=
            div_pos (Real.rpow_pos_of_pos (hδ_pos j) _)
              (Real.rpow_pos_of_pos (kmRadius_pos j) _)
          have hA_le' : (θ ^ (-kmGamma1 hN p lam) * (δ j ^ (pMax hN p - (N : ℝ)) /
              kmRadius j ^ pMax hN p)) * ∫ z in (anisotropicBox hN p (δ j) y (kmRadius j) : Set E),
                max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                  anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                    (kmCutoffPowerM hN p lam - pMax hN p) ≤ κ := hA_le
          have h1 : ∫ z in (anisotropicBox hN p (δ j) y (kmRadius j) : Set E),
              max ((W1p.value v z - k j) / δ j) 0 ^ ((1 + lam) * (pMax hN p - 1)) *
                anisotropicBoxCutoffFun hN p (δ j) y (kmRadius j) z ^
                  (kmCutoffPowerM hN p lam - pMax hN p) ≤
              κ / (θ ^ (-kmGamma1 hN p lam) * (δ j ^ (pMax hN p - (N : ℝ)) /
                kmRadius j ^ pMax hN p)) :=
            (le_div_iff₀' (mul_pos hpos1 hpos2)).2 hA_le'
          refine h1.trans_eq ?_
          rw [div_eq_mul_inv, mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_neg hθ.le,
            ← Real.rpow_neg (hδ_pos j).le, neg_neg,
            show -(pMax hN p - (N : ℝ)) = (N : ℝ) - pMax hN p by ring]
          ring
        have hvol_pos : 0 < volume.real Bj' := by
          rw [hvol_Bj']
          exact div_pos
            (mul_pos (by positivity) (Real.rpow_pos_of_pos (half_pos (kmRadius_pos j)) _))
            (Real.rpow_pos_of_pos (hδ_pos j) _)
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos, mul_comm (volume.real Bj')]
        calc ∫ z in Bj', B₁.indicator
              (fun z ↦ max (W1p.value v z - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1))) z ∂volume
            ≤ δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                (θ ^ kmGamma1 hN p lam * kmRadius j ^ pMax hN p *
                  δ j ^ ((N : ℝ) - pMax hN p) * κ) :=
              hint_Bj'.trans (mul_le_mul_of_nonneg_left hI_le
                (Real.rpow_nonneg (hδ_pos j).le _))
          _ = C_avg * δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))) * volume.real Bj' := by
              rw [hvol_Bj', show kmRadius j / 2 = (1 / 2 : ℝ) * kmRadius j by ring,
                Real.mul_rpow (by norm_num) (kmRadius_pos j).le]
              have hrpow_comb : δ j ^ ((1 + lam) * (pMax hN p - 1)) * δ j ^ ((N : ℝ) - pMax hN p) =
                  δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))) *
                    (δ j ^ (pMax hN p - (N : ℝ)))⁻¹ := by
                rw [← Real.rpow_neg (hδ_pos j).le, ← Real.rpow_add (hδ_pos j),
                  ← Real.rpow_add (hδ_pos j), kmDecayExp_def]
                congr 1; ring
              have h2_comb : (2 : ℝ) ^ (pMax hN p - (N : ℝ)) *
                  ((2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ pMax hN p * kmRadius j ^ pMax hN p)) =
                  kmRadius j ^ pMax hN p := by
                rw [one_div, Real.inv_rpow zero_le_two]
                have he1 : (2 : ℝ) ^ (pMax hN p - (N : ℝ)) * (2 : ℝ) ^ N = (2 : ℝ) ^ pMax hN p := by
                  rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_add two_pos, sub_add_cancel]
                calc (2 : ℝ) ^ (pMax hN p - (N : ℝ)) *
                      ((2 : ℝ) ^ N * (((2 : ℝ) ^ pMax hN p)⁻¹ * kmRadius j ^ pMax hN p))
                    = ((2 : ℝ) ^ (pMax hN p - (N : ℝ)) * (2 : ℝ) ^ N) *
                        ((2 : ℝ) ^ pMax hN p)⁻¹ * kmRadius j ^ pMax hN p := by ring
                  _ = kmRadius j ^ pMax hN p := by
                      rw [he1, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne', one_mul]
              dsimp only [C_avg]
              calc δ j ^ ((1 + lam) * (pMax hN p - 1)) *
                    (θ ^ kmGamma1 hN p lam * kmRadius j ^ pMax hN p *
                      δ j ^ ((N : ℝ) - pMax hN p) * κ)
                  = (δ j ^ ((1 + lam) * (pMax hN p - 1)) * δ j ^ ((N : ℝ) - pMax hN p)) *
                      θ ^ kmGamma1 hN p lam * kmRadius j ^ pMax hN p * κ := by ring
                _ = (δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))) *
                      (δ j ^ (pMax hN p - (N : ℝ)))⁻¹) *
                      θ ^ kmGamma1 hN p lam *
                      ((2 : ℝ) ^ (pMax hN p - (N : ℝ)) *
                        ((2 : ℝ) ^ N *
                          ((1 / 2 : ℝ) ^ pMax hN p * kmRadius j ^ pMax hN p))) * κ := by
                      rw [hrpow_comb, h2_comb]
                _ = C_avg * δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))) *
                      ((2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ pMax hN p * kmRadius j ^ pMax hN p) /
                        δ j ^ (pMax hN p - (N : ℝ))) := by dsimp only [C_avg]; ring
      have ht_rhs : Tendsto (fun j ↦ C_avg * δ j ^ (kmDecayExp hN p lam +
          (pMax hN p - (N : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ δ j ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ)))) atTop
            (𝓝 ((0 : ℝ) ^ (kmDecayExp hN p lam + (pMax hN p - (N : ℝ))))) :=
          (Real.continuous_rpow_const hexp_avg.le).continuousAt.tendsto.comp hδ_tendsto
        rw [Real.zero_rpow hexp_avg.ne'] at h1
        simpa using tendsto_const_nhds.mul h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
        (fun j ↦ ?_) havg_le
      dsimp only
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun z ↦ Set.indicator_nonneg
          (fun _ _ ↦ Real.rpow_nonneg (le_max_right _ _) _) z)
    exact ⟨r, hr_pos, hr_zero, havg_tendsto⟩
  rw [essSupOn_def]
  have hB_half_ne : (volume : Measure E) B_half ≠ 0 :=
    ((openCube (0 : Fin N → ℝ) (1 / 2)).isOpen.measure_pos volume
      ((openCube_nonempty_iff).2 (by norm_num))).ne'
  have _ : (ae ((volume : Measure E).restrict B_half)).NeBot := ae_restrict_neBot.2 hB_half_ne
  refine essSup_le_of_ae_le K_max ?_ (Filter.isCoboundedUnder_le_of_eventually_le _ (x := 0)
    (ae_restrict_of_ae_restrict_of_subset
      (openCube_mono_local (0 : Fin N → ℝ) (by norm_num)) hv_nonneg))
  have hB_half_sub_B1 : B_half ⊆ B₁ := openCube_mono_local (0 : Fin N → ℝ) (by norm_num)
  filter_upwards [hB_half_ae_le,
    ae_restrict_mem (openCube (0 : Fin N → ℝ) (1 / 2)).isOpen.measurableSet] with x hx hxBh
  rw [indicator_of_mem (hB_half_sub_B1 hxBh)] at hx
  by_contra! hgt
  have hpos : 0 < max (W1p.value v x - K_max) 0 ^ ((1 + lam) * (pMax hN p - 1)) :=
    Real.rpow_pos_of_pos (lt_max_of_lt_left (sub_pos.2 hgt)) _
  linarith

end UpperBoundSection36

end Papers.arxiv_2505_03381

end
