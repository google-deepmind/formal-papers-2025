module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments, Coefficients of Variation, and Thresholds for 1D Diffusion

Unconditional and conditional first-passage moments, coefficients of variation (`CV`, `CV⁺`,
`CV⁻`), resetting thresholds (`Λ⁺`, `Λ⁻`), reflection symmetries, algebraic moment-to-CV
identities, and the Section 3 unconditional optimization domain `(0, u₋) ∪ (u₊, 1)` for 1D
Brownian diffusion on `[0, l]` (`arXiv:2502.09127v2`).

## Main declarations

* `Papers.«arxiv-2502.09127».diffUncondMean`,
  `Papers.«arxiv-2502.09127».diffUncondSecondMoment`,
  `Papers.«arxiv-2502.09127».diffRightMean`,
  `Papers.«arxiv-2502.09127».diffRightSecondMoment`,
  `Papers.«arxiv-2502.09127».diffLeftMean`,
  `Papers.«arxiv-2502.09127».diffLeftSecondMoment`:
  unconditional and conditional first- and second-order first-passage moments.
* `Papers.«arxiv-2502.09127».diffUncondCV`,
  `Papers.«arxiv-2502.09127».diffRightCondCV`,
  `Papers.«arxiv-2502.09127».diffRightThreshold`,
  `Papers.«arxiv-2502.09127».diffLeftCondCV`,
  `Papers.«arxiv-2502.09127».diffLeftThreshold`:
  coefficients of variation and resetting thresholds.
* `Papers.«arxiv-2502.09127».diffUncondCritMinus`,
  `Papers.«arxiv-2502.09127».diffUncondCritPlus`,
  `Papers.«arxiv-2502.09127».one_lt_diffUncondCV_iff`,
  `Papers.«arxiv-2502.09127».diffUncondCV_lt_one_iff`,
  `Papers.«arxiv-2502.09127».diffUncondCV_eq_one_iff`:
  unconditional critical points `u_± = (5 ± √5) / 10` and `CV(u)` comparison trichotomy on `(0, 1)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09127

/-! ## 1. Moments, Coefficients of Variation, and Thresholds -/

/-- Unconditional mean first-passage time of 1D diffusion in `[0, l]` with diffusivity `D`
starting at scaled position `u = x₀ / l`. -/
def diffUncondMean (D l u : ℝ) : ℝ :=
  l ^ 2 / (2 * D) * (u * (1 - u))

theorem diffUncondMean_def :
    diffUncondMean = fun D l u ↦ l ^ 2 / (2 * D) * (u * (1 - u)) := by
  funext D l u
  rw [diffUncondMean]

@[simp]
theorem diffUncondMean_apply (D l u : ℝ) :
    diffUncondMean D l u = l ^ 2 / (2 * D) * (u * (1 - u)) := by
  rw [diffUncondMean]

/-- Unconditional second moment of the first-passage time for 1D diffusion in `[0, l]`. -/
def diffUncondSecondMoment (D l u : ℝ) : ℝ :=
  l ^ 4 / (12 * D ^ 2) * (u * (1 - 2 * u ^ 2 + u ^ 3))

theorem diffUncondSecondMoment_def :
    diffUncondSecondMoment = fun D l u ↦ l ^ 4 / (12 * D ^ 2) * (u * (1 - 2 * u ^ 2 + u ^ 3)) :=
  by
  funext D l u
  rw [diffUncondSecondMoment]

@[simp]
theorem diffUncondSecondMoment_apply (D l u : ℝ) :
    diffUncondSecondMoment D l u = l ^ 4 / (12 * D ^ 2) * (u * (1 - 2 * u ^ 2 + u ^ 3)) := by
  rw [diffUncondSecondMoment]

/-- Conditional mean first-passage time through the right boundary `x = l`. -/
def diffRightMean (D l u : ℝ) : ℝ :=
  l ^ 2 / (6 * D) * (1 - u ^ 2)

theorem diffRightMean_def :
    diffRightMean = fun D l u ↦ l ^ 2 / (6 * D) * (1 - u ^ 2) := by
  funext D l u
  rw [diffRightMean]

@[simp]
theorem diffRightMean_apply (D l u : ℝ) :
    diffRightMean D l u = l ^ 2 / (6 * D) * (1 - u ^ 2) := by
  rw [diffRightMean]

/-- Conditional second moment of the first-passage time through the right boundary `x = l`. -/
def diffRightSecondMoment (D l u : ℝ) : ℝ :=
  l ^ 4 / (180 * D ^ 2) * (7 - 10 * u ^ 2 + 3 * u ^ 4)

theorem diffRightSecondMoment_def :
    diffRightSecondMoment = fun D l u ↦ l ^ 4 / (180 * D ^ 2) * (7 - 10 * u ^ 2 + 3 * u ^ 4) :=
  by
  funext D l u
  rw [diffRightSecondMoment]

@[simp]
theorem diffRightSecondMoment_apply (D l u : ℝ) :
    diffRightSecondMoment D l u = l ^ 4 / (180 * D ^ 2) * (7 - 10 * u ^ 2 + 3 * u ^ 4) := by
  rw [diffRightSecondMoment]

/-- Conditional mean first-passage time through the left boundary `x = 0`. -/
def diffLeftMean (D l u : ℝ) : ℝ :=
  l ^ 2 / (6 * D) * (u * (2 - u))

theorem diffLeftMean_def :
    diffLeftMean = fun D l u ↦ l ^ 2 / (6 * D) * (u * (2 - u)) := by
  funext D l u
  rw [diffLeftMean]

@[simp]
theorem diffLeftMean_apply (D l u : ℝ) :
    diffLeftMean D l u = l ^ 2 / (6 * D) * (u * (2 - u)) := by
  rw [diffLeftMean]

/-- Conditional second moment of the first-passage time through the left boundary `x = 0`. -/
def diffLeftSecondMoment (D l u : ℝ) : ℝ :=
  l ^ 4 / (180 * D ^ 2) * (u * (2 - u) * (4 + 6 * u - 3 * u ^ 2))

theorem diffLeftSecondMoment_def :
    diffLeftSecondMoment =
      fun D l u ↦ l ^ 4 / (180 * D ^ 2) * (u * (2 - u) * (4 + 6 * u - 3 * u ^ 2)) := by
  funext D l u
  rw [diffLeftSecondMoment]

@[simp]
theorem diffLeftSecondMoment_apply (D l u : ℝ) :
    diffLeftSecondMoment D l u =
      l ^ 4 / (180 * D ^ 2) * (u * (2 - u) * (4 + 6 * u - 3 * u ^ 2)) := by
  rw [diffLeftSecondMoment]

/-- Unconditional coefficient of variation `CV(u)` for 1D diffusion in `[0, l]`. -/
def diffUncondCV (u : ℝ) : ℝ :=
  Real.sqrt ((1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2)))

theorem diffUncondCV_def :
    diffUncondCV = fun u ↦ Real.sqrt ((1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2))) := by
  funext u
  rw [diffUncondCV]

@[simp]
theorem diffUncondCV_apply (u : ℝ) :
    diffUncondCV u = Real.sqrt ((1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2))) := by
  rw [diffUncondCV]

/-- Conditional coefficient of variation `CV^+(u)` for exit through `x = l`. -/
def diffRightCondCV (u : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + u ^ 2) / (5 * (1 - u ^ 2)))

theorem diffRightCondCV_def :
    diffRightCondCV = fun u ↦ Real.sqrt (2 * (1 + u ^ 2) / (5 * (1 - u ^ 2))) := by
  funext u
  rw [diffRightCondCV]

@[simp]
theorem diffRightCondCV_apply (u : ℝ) :
    diffRightCondCV u = Real.sqrt (2 * (1 + u ^ 2) / (5 * (1 - u ^ 2))) := by
  rw [diffRightCondCV]

/-- Conditional resetting threshold `Λ^+(u)` for exit through `x = l`. -/
def diffRightThreshold (u : ℝ) : ℝ :=
  Real.sqrt (3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2))

theorem diffRightThreshold_def :
    diffRightThreshold =
      fun u ↦ Real.sqrt (3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2)) := by
  funext u
  rw [diffRightThreshold]

@[simp]
theorem diffRightThreshold_apply (u : ℝ) :
    diffRightThreshold u = Real.sqrt (3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2)) :=
  by rw [diffRightThreshold]

/-- Conditional coefficient of variation `CV^-(u)` for exit through `x = 0`. -/
def diffLeftCondCV (u : ℝ) : ℝ :=
  Real.sqrt (2 * (u ^ 2 - 2 * u + 2) / (5 * u * (2 - u)))

theorem diffLeftCondCV_def :
    diffLeftCondCV = fun u ↦ Real.sqrt (2 * (u ^ 2 - 2 * u + 2) / (5 * u * (2 - u))) := by
  funext u
  rw [diffLeftCondCV]

@[simp]
theorem diffLeftCondCV_apply (u : ℝ) :
    diffLeftCondCV u = Real.sqrt (2 * (u ^ 2 - 2 * u + 2) / (5 * u * (2 - u))) := by
  rw [diffLeftCondCV]

/-- Conditional resetting threshold `Λ^-(u)` for exit through `x = 0`. -/
def diffLeftThreshold (u : ℝ) : ℝ :=
  Real.sqrt (3 * (1 - 2 * u ^ 2 + u ^ 3) / (2 * u * (2 - u) ^ 2))

theorem diffLeftThreshold_def :
    diffLeftThreshold =
      fun u ↦ Real.sqrt (3 * (1 - 2 * u ^ 2 + u ^ 3) / (2 * u * (2 - u) ^ 2)) := by
  funext u
  rw [diffLeftThreshold]

@[simp]
theorem diffLeftThreshold_apply (u : ℝ) :
    diffLeftThreshold u = Real.sqrt (3 * (1 - 2 * u ^ 2 + u ^ 3) / (2 * u * (2 - u) ^ 2)) := by
  rw [diffLeftThreshold]

theorem diffUncondMean_one_sub (D l u : ℝ) :
    diffUncondMean D l (1 - u) = diffUncondMean D l u := by
  simp only [diffUncondMean_apply]
  ring

theorem diffUncondSecondMoment_one_sub (D l u : ℝ) :
    diffUncondSecondMoment D l (1 - u) = diffUncondSecondMoment D l u := by
  simp only [diffUncondSecondMoment_apply]
  ring

theorem diffLeftMean_eq_right (D l u : ℝ) :
    diffLeftMean D l u = diffRightMean D l (1 - u) := by
  simp only [diffLeftMean_apply, diffRightMean_apply]
  ring

theorem diffLeftSecondMoment_eq_right (D l u : ℝ) :
    diffLeftSecondMoment D l u = diffRightSecondMoment D l (1 - u) := by
  simp only [diffLeftSecondMoment_apply, diffRightSecondMoment_apply]
  ring

theorem diffUncondCV_one_sub (u : ℝ) :
    diffUncondCV (1 - u) = diffUncondCV u := by
  simp only [diffUncondCV_apply]
  congr 1
  ring

theorem diffLeftCondCV_eq_right (u : ℝ) :
    diffLeftCondCV u = diffRightCondCV (1 - u) := by
  simp only [diffLeftCondCV_apply, diffRightCondCV_apply]
  congr 1
  ring

theorem diffLeftThreshold_eq_right (u : ℝ) :
    diffLeftThreshold u = diffRightThreshold (1 - u) := by
  simp only [diffLeftThreshold_apply, diffRightThreshold_apply]
  congr 1
  ring

theorem diffUncondMean_pos {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) :
    0 < diffUncondMean D l u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffUncondMean_apply]
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  positivity

theorem diffRightMean_pos {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) :
    0 < diffRightMean D l u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffRightMean_apply]
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  positivity

theorem diffLeftMean_pos {D l u : ℝ} (hD : 0 < D) (hl : 0 < l) (hu : u ∈ Set.Ioo 0 1) :
    0 < diffLeftMean D l u := by
  rw [diffLeftMean_eq_right]
  exact diffRightMean_pos hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffUncondCV_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < diffUncondCV u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffUncondCV_apply]
  refine Real.sqrt_pos.mpr (div_pos ?_ ?_)
  · nlinarith [sq_nonneg (u - 1 / 2)]
  · nlinarith

theorem diffRightCondCV_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < diffRightCondCV u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffRightCondCV_apply]
  refine Real.sqrt_pos.mpr (div_pos (by positivity) (by nlinarith))

theorem diffRightThreshold_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < diffRightThreshold u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffRightThreshold_apply]
  have h1 : 0 < 1 + u - u ^ 2 := by nlinarith
  have h2 : 0 < 1 - u := sub_pos.mpr hu1
  have h3 : 0 < 1 + u := by linarith
  refine Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

theorem diffLeftCondCV_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < diffLeftCondCV u := by
  rw [diffLeftCondCV_eq_right]
  exact diffRightCondCV_pos ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffLeftThreshold_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < diffLeftThreshold u := by
  rw [diffLeftThreshold_eq_right]
  exact diffRightThreshold_pos ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffUncondCV_sq_eq {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0) (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hu_nonneg : 0 ≤ (1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2))) :
    (diffUncondSecondMoment D l u - diffUncondMean D l u ^ 2) / diffUncondMean D l u ^ 2 =
      diffUncondCV u ^ 2 := by
  simp only [diffUncondCV_apply, Real.sq_sqrt hu_nonneg, diffUncondSecondMoment_apply,
    diffUncondMean_apply]
  have hsub : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  field_simp
  ring

theorem diffUncondCV_eq_moments {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt ((diffUncondSecondMoment D l u - diffUncondMean D l u ^ 2) /
      diffUncondMean D l u ^ 2) = diffUncondCV u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffUncondCV_apply]
  congr 1
  have hsub : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  simp only [diffUncondSecondMoment_apply, diffUncondMean_apply]
  field_simp
  ring

theorem diffUncondSecondMoment_eq_cv {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    diffUncondMean D l u ^ 2 * (1 + diffUncondCV u ^ 2) = diffUncondSecondMoment D l u := by
  rcases hu with ⟨hu0, hu1⟩
  have hrad : 0 ≤ (1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2)) := by
    refine div_nonneg ?_ ?_ <;> nlinarith [sq_nonneg (u - 1 / 2)]
  simp only [diffUncondCV_apply, Real.sq_sqrt hrad, diffUncondMean_apply,
    diffUncondSecondMoment_apply]
  have hsub : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  field_simp
  ring

theorem diffRightCondCV_eq_moments {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt ((diffRightSecondMoment D l u - diffRightMean D l u ^ 2) /
      diffRightMean D l u ^ 2) = diffRightCondCV u := by
  rcases hu with ⟨hu0, hu1⟩
  simp only [diffRightCondCV_apply]
  congr 1
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  simp only [diffRightSecondMoment_apply, diffRightMean_apply]
  field_simp
  ring

theorem diffRightThreshold_eq_moments {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt (diffUncondMean D l u ^ 2 / (2 * diffRightMean D l u ^ 2) *
      (1 + diffUncondCV u ^ 2)) = diffRightThreshold u := by
  rcases hu with ⟨hu0, hu1⟩
  have hrad : 0 ≤ (1 - 2 * u + 2 * u ^ 2) / (3 * (u - u ^ 2)) := by
    refine div_nonneg ?_ ?_ <;> nlinarith [sq_nonneg (u - 1 / 2)]
  simp only [diffRightThreshold_apply, diffUncondCV_apply, Real.sq_sqrt hrad,
    diffUncondMean_apply, diffRightMean_apply]
  congr 1
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have h1pu : 1 + u ≠ 0 := by linarith
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem diffLeftCondCV_eq_moments {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt ((diffLeftSecondMoment D l u - diffLeftMean D l u ^ 2) /
      diffLeftMean D l u ^ 2) = diffLeftCondCV u := by
  rw [diffLeftSecondMoment_eq_right, diffLeftMean_eq_right, diffLeftCondCV_eq_right]
  exact diffRightCondCV_eq_moments hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffLeftThreshold_eq_moments {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    Real.sqrt (diffUncondMean D l u ^ 2 / (2 * diffLeftMean D l u ^ 2) *
      (1 + diffUncondCV u ^ 2)) = diffLeftThreshold u := by
  rw [← diffUncondMean_one_sub D l u, diffLeftMean_eq_right, ← diffUncondCV_one_sub u,
    diffLeftThreshold_eq_right]
  exact diffRightThreshold_eq_moments hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffUncondMean_div_diffRightMean {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    diffUncondMean D l u / diffRightMean D l u = 3 * u / (1 + u) := by
  rcases hu with ⟨hu0, hu1⟩
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h1pu : 1 + u ≠ 0 := by linarith
  simp only [diffUncondMean_apply, diffRightMean_apply]
  field_simp
  ring

theorem diffUncondMean_div_diffLeftMean {D l u : ℝ} (hD : D ≠ 0) (hl : l ≠ 0)
    (hu : u ∈ Set.Ioo 0 1) :
    diffUncondMean D l u / diffLeftMean D l u = 3 * (1 - u) / (2 - u) := by
  rw [← diffUncondMean_one_sub D l u, diffLeftMean_eq_right,
    diffUncondMean_div_diffRightMean hD hl ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩]
  ring_nf

/-! ## 2. Unconditional Optimization Domain `(0, u₋) ∪ (u₊, 1)` -/

/-- Lower unconditional critical point `u₋ = (5 - √5) / 10`. -/
def diffUncondCritMinus : ℝ :=
  (5 - Real.sqrt 5) / 10

theorem diffUncondCritMinus_def :
    diffUncondCritMinus = (5 - Real.sqrt 5) / 10 := by
  rw [diffUncondCritMinus]

/-- Upper unconditional critical point `u₊ = (5 + √5) / 10`. -/
def diffUncondCritPlus : ℝ :=
  (5 + Real.sqrt 5) / 10

theorem diffUncondCritPlus_def :
    diffUncondCritPlus = (5 + Real.sqrt 5) / 10 := by
  rw [diffUncondCritPlus]

theorem diffUncondCritPlus_eq_one_sub :
    diffUncondCritPlus = 1 - diffUncondCritMinus := by
  simp only [diffUncondCritPlus_def, diffUncondCritMinus_def]
  ring

private lemma sqrt_five_bounds : (2236 / 1000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

theorem diffUncondCritMinus_bounds :
    (276 / 1000 : ℝ) < diffUncondCritMinus ∧ diffUncondCritMinus < 277 / 1000 := by
  rcases sqrt_five_bounds with ⟨hlo, hhi⟩
  rw [diffUncondCritMinus_def]
  constructor <;> linarith

theorem diffUncondCritPlus_bounds :
    (723 / 1000 : ℝ) < diffUncondCritPlus ∧ diffUncondCritPlus < 724 / 1000 := by
  rcases diffUncondCritMinus_bounds with ⟨hlo, hhi⟩
  rw [diffUncondCritPlus_eq_one_sub]
  constructor <;> linarith

theorem diffUncondCritMinus_lt_plus : diffUncondCritMinus < diffUncondCritPlus := by
  have h0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [diffUncondCritMinus_def, diffUncondCritPlus_def]
  linarith

private lemma uncond_quad_factor (u : ℝ) :
    1 - 5 * u + 5 * u ^ 2 = 5 * (u - diffUncondCritMinus) * (u - diffUncondCritPlus) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [diffUncondCritMinus_def, diffUncondCritPlus_def]
  linear_combination hsq / 20

private lemma one_lt_diffUncondCV_iff_quad {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    1 < diffUncondCV u ↔ 0 < 1 - 5 * u + 5 * u ^ 2 := by
  rcases hu with ⟨hu0, hu1⟩
  have hden : 0 < 3 * (u - u ^ 2) := by nlinarith
  rw [diffUncondCV_apply, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

private lemma diffUncondCV_lt_one_iff_quad {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffUncondCV u < 1 ↔ 1 - 5 * u + 5 * u ^ 2 < 0 := by
  rcases hu with ⟨hu0, hu1⟩
  have hden : 0 < 3 * (u - u ^ 2) := by nlinarith
  have hnum : 0 ≤ 1 - 2 * u + 2 * u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  rw [diffUncondCV_apply, Real.sqrt_lt' (by norm_num), one_pow, div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- `CV(u) > 1` on `(0, 1)` iff `u ∈ (0, u₋) ∪ (u₊, 1)`. -/
theorem one_lt_diffUncondCV_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    1 < diffUncondCV u ↔
      u ∈ Set.Ioo 0 diffUncondCritMinus ∪ Set.Ioo diffUncondCritPlus 1 := by
  rw [one_lt_diffUncondCV_iff_quad hu, uncond_quad_factor]
  have hlt := diffUncondCritMinus_lt_plus
  rcases hu with ⟨hu0, hu1⟩
  constructor
  · intro h
    by_cases hm : u < diffUncondCritMinus
    · exact Or.inl ⟨hu0, hm⟩
    · by_cases hp : diffUncondCritPlus < u
      · exact Or.inr ⟨hp, hu1⟩
      · have hle : 5 * (u - diffUncondCritMinus) * (u - diffUncondCritPlus) ≤ 0 := by nlinarith
        linarith
  · rintro (⟨_, hm⟩ | ⟨hp, _⟩) <;> nlinarith

/-- `CV(u) < 1` on `(0, 1)` iff `u ∈ (u₋, u₊)`. -/
theorem diffUncondCV_lt_one_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffUncondCV u < 1 ↔ u ∈ Set.Ioo diffUncondCritMinus diffUncondCritPlus := by
  rw [diffUncondCV_lt_one_iff_quad hu, uncond_quad_factor]
  constructor
  · intro h
    by_contra hnot
    rw [Set.mem_Ioo, not_and_or] at hnot
    rcases hnot with hle | hge
    · have : 0 ≤ 5 * (u - diffUncondCritMinus) * (u - diffUncondCritPlus) := by
        nlinarith [diffUncondCritMinus_lt_plus]
      linarith
    · have : 0 ≤ 5 * (u - diffUncondCritMinus) * (u - diffUncondCritPlus) := by
        nlinarith [diffUncondCritMinus_lt_plus]
      linarith
  · rintro ⟨hm, hp⟩
    nlinarith

/-- `CV(u) = 1` on `(0, 1)` iff `u = u₋` or `u = u₊`. -/
theorem diffUncondCV_eq_one_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffUncondCV u = 1 ↔ u = diffUncondCritMinus ∨ u = diffUncondCritPlus := by
  rcases hu with ⟨hu0, hu1⟩
  have hden : 0 < 3 * (u - u ^ 2) := by nlinarith
  have hnum : 0 ≤ 1 - 2 * u + 2 * u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  rw [diffUncondCV_apply, Real.sqrt_eq_iff_eq_sq (div_nonneg hnum hden.le) zero_le_one,
    one_pow, div_eq_one_iff_eq hden.ne']
  have hfac : 1 - 2 * u + 2 * u ^ 2 = 3 * (u - u ^ 2) ↔
      5 * (u - diffUncondCritMinus) * (u - diffUncondCritPlus) = 0 := by
    rw [← uncond_quad_factor]
    constructor <;> intro h <;> linarith
  rw [hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact Or.inl (sub_eq_zero.mp (by linarith))
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> ring

end Papers.arxiv_2502_09127
