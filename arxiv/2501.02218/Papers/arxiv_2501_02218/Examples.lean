module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Matias, Pedro Miguel Santos, and Elvira
   Zappale, "Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$",
   arXiv:2501.02218v2 (2025-03-17), https://arxiv.org/abs/2501.02218v2. Original paper
   copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2501_02218.DiagonalSymmetry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Examples, Counterexamples, and Separate Submaximality Criteria

This module formalizes all items of Remark 3.5 (Section 3) of
Matias–Santos–Zappale (`arXiv:2501.02218v2`), together with a non-constant finite-valued intended
domain benchmark density satisfying all hypotheses of the main lower-semicontinuity theorem:

1. **Composition of submaximal and subadditive maps** (`sincRatio`, `sincSumDensity`):
   `g(x) = |sin x| / x` is submaximal on `(0, ∞)`, fails submaximality on `ℝ \ {0}`, and its
   additive composition `h(x, y) = |sin(x + y)| / (x + y)` (as well as `diagEnvelope h`) fails
   Cartesian submaximality at `x = y = w = π / 2`.
2. **Separate submaximality and positive-quadrant extension `h^\star`** (`IsSeparatelySubmaximal`,
   `IsSeparatelySubmaximalEReal`, `IsSeparatelySubmaximalAllEReal`, `posZeroTopExtend`):
   separate submaximality implies Cartesian submaximality; we give a counterexample
   (`aeAntitoneCounterexample`) to bare `a.e.` monotonicity without continuity, prove two sharp
   repaired criteria (`∀ y > 0` monotonicity, and `ContinuousOn` plus `∀ᵐ y > 0` monotonicity),
   instantiate `h(w, y) = 1 / (w + y)` (`invAddDensity`), and prove the subadditive-over-
   superadditive ratio criterion.
3. **Explicit `|sin x| / x` families and finite-valued benchmark witness** (`sincMaxDensity`,
   `sincConvDensity`, `boundedSincMaxDensity`): both extended-real examples from Remark 3.5 item 3
   and the finite-valued `essSup` extension `boundedSincMaxDensity : ℝ × ℝ → ℝ`.

## Main declarations

- `Papers.arxiv_2501_02218.sincRatio`, `Papers.arxiv_2501_02218.sincRatio_add_le_max_of_pos`,
  `Papers.arxiv_2501_02218.not_isSubmaximal1D_sincRatio`,
  `Papers.arxiv_2501_02218.sincSumDensity`,
  `Papers.arxiv_2501_02218.sincSumDensity_pi_div_two_triple`,
  `Papers.arxiv_2501_02218.not_isCartesianSubmaximal_sincSumDensity`,
  `Papers.arxiv_2501_02218.not_isCartesianSubmaximal_diagEnvelope_sincSumDensity`.
- `Papers.arxiv_2501_02218.IsSeparatelySubmaximal`,
  `Papers.arxiv_2501_02218.IsSeparatelySubmaximalEReal`,
  `Papers.arxiv_2501_02218.IsSeparatelySubmaximalAllEReal`,
  `Papers.arxiv_2501_02218.posZeroTopExtend`,
  `Papers.arxiv_2501_02218.aeAntitoneCounterexample`,
  `Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn`,
  `isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_continuousOn_ae_antitoneOn`,
  `Papers.arxiv_2501_02218.invAddDensity`,
  `isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_subadditive_div_superadditive`.
- `Papers.arxiv_2501_02218.sincMaxDensity`, `Papers.arxiv_2501_02218.sincConvDensity`,
  `Papers.arxiv_2501_02218.boundedSincMaxDensity`,
  `Papers.arxiv_2501_02218.isDiagDensity_boundedSincMaxDensity`,
  `Papers.arxiv_2501_02218.continuousOn_boundedSincMaxDensity`,
  `Papers.arxiv_2501_02218.isCartesianSubmaximal_boundedSincMaxDensity`.

## Source correspondence

- `arXiv:2501.02218v2`, Section 3, Remark 3.5:
  - First bullet: `Papers.arxiv_2501_02218.sincRatio`,
    `Papers.arxiv_2501_02218.sincRatio_add_le_max_of_pos`,
    `Papers.arxiv_2501_02218.not_isSubmaximal1D_sincRatio`,
    `Papers.arxiv_2501_02218.sincSumDensity`,
    `Papers.arxiv_2501_02218.sincSumDensity_pi_div_two_triple`,
    `Papers.arxiv_2501_02218.not_isCartesianSubmaximal_sincSumDensity`,
    `Papers.arxiv_2501_02218.not_isCartesianSubmaximal_diagEnvelope_sincSumDensity`.
  - Second bullet and Eq. (3.4): `Papers.arxiv_2501_02218.IsSeparatelySubmaximal`,
    `Papers.arxiv_2501_02218.IsSeparatelySubmaximalEReal`,
    `Papers.arxiv_2501_02218.IsSeparatelySubmaximalAllEReal`,
    `Papers.arxiv_2501_02218.posZeroTopExtend`,
    `Papers.arxiv_2501_02218.aeAntitoneCounterexample`,
    `Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn`,
    `isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_continuousOn_ae_antitoneOn`,
    `Papers.arxiv_2501_02218.invAddDensity`, and
    `isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_subadditive_div_superadditive`.
  - Third bullet and Remark 3.4 finite-valued specialization:
    `Papers.arxiv_2501_02218.sincMaxDensity`, `Papers.arxiv_2501_02218.sincConvDensity`,
    `Papers.arxiv_2501_02218.boundedSincMaxDensity`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2501_02218

private lemma ereal_coe_max' (x y : ℝ) : ((max x y : ℝ) : EReal) = max (x : EReal) (y : EReal) := by
  rcases le_total x y with h | h <;> simp [h]

/-! ### 1. Composition of Submaximal and Subadditive Maps -/

section SincSumCounterexample

/-- The one-dimensional ratio `g(x) = |sin x| / x`. -/
def sincRatio (x : ℝ) : ℝ := |Real.sin x| / x

theorem sincRatio_def (x : ℝ) : sincRatio x = |Real.sin x| / x := rfl

/-- On `(0, ∞)`, `sincRatio` satisfies the submaximality inequality
`sincRatio (x₁ + x₂) ≤ max (sincRatio x₁) (sincRatio x₂)`. -/
theorem sincRatio_add_le_max_of_pos {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    sincRatio (x₁ + x₂) ≤ max (sincRatio x₁) (sincRatio x₂) := by
  set M := max (sincRatio x₁) (sincRatio x₂)
  rw [sincRatio_def, div_le_iff₀ (add_pos hx₁ hx₂)]
  have h1 : |Real.sin x₁| ≤ M * x₁ := (div_le_iff₀ hx₁).mp (le_max_left _ _)
  have h2 : |Real.sin x₂| ≤ M * x₂ := (div_le_iff₀ hx₂).mp (le_max_right _ _)
  have hsin : |Real.sin (x₁ + x₂)| ≤ |Real.sin x₁| + |Real.sin x₂| := by
    rw [Real.sin_add]
    calc |Real.sin x₁ * Real.cos x₂ + Real.cos x₁ * Real.sin x₂|
      _ ≤ |Real.sin x₁ * Real.cos x₂| + |Real.cos x₁ * Real.sin x₂| := abs_add_le _ _
      _ = |Real.sin x₁| * |Real.cos x₂| + |Real.cos x₁| * |Real.sin x₂| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin x₁| * 1 + 1 * |Real.sin x₂| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x₂) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x₁) (abs_nonneg _))
      _ = |Real.sin x₁| + |Real.sin x₂| := by ring
  linarith

/-- `sincRatio` is not submaximal on all of `ℝ \ {0}` (witnessed at `x₁ = -3π / 2` and
`x₂ = 2π`, where `x₁ + x₂ = π / 2`). -/
theorem not_isSubmaximal1D_sincRatio : ¬ IsSubmaximal1D sincRatio := by
  rw [isSubmaximal1D_iff]
  intro hsub
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle := hsub (-3 * Real.pi / 2) (2 * Real.pi) (by linarith) (by linarith) (by linarith)
  have hsum : -3 * Real.pi / 2 + 2 * Real.pi = Real.pi / 2 := by ring
  rw [hsum] at hle
  have hpos : 0 < sincRatio (Real.pi / 2) := by
    rw [sincRatio_def, Real.sin_pi_div_two, abs_one]
    exact div_pos one_pos (half_pos hpi)
  have hx₁ : sincRatio (-3 * Real.pi / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith)
  have hx₂ : sincRatio (2 * Real.pi) = 0 := by
    rw [sincRatio_def, Real.sin_two_pi, abs_zero, zero_div]
  have hmax : max (sincRatio (-3 * Real.pi / 2)) (sincRatio (2 * Real.pi)) ≤ 0 :=
    max_le hx₁ hx₂.le
  linarith

/-- The composition density `h(x, y) = |sin(x + y)| / (x + y)` of `sincRatio` with addition. -/
def sincSumDensity (p : ℝ × ℝ) : ℝ := sincRatio (p.1 + p.2)

theorem sincSumDensity_def (p : ℝ × ℝ) : sincSumDensity p = sincRatio (p.1 + p.2) := rfl

/-- Explicit values of `sincSumDensity` at `(π / 2 + π / 2, π / 2)` and `(π / 2, π / 2)`:
`sincSumDensity (π / 2 + π / 2, π / 2) = 2 / (3π)` and `sincSumDensity (π / 2, π / 2) = 0`. -/
theorem sincSumDensity_pi_div_two_triple :
    sincSumDensity (Real.pi / 2 + Real.pi / 2, Real.pi / 2) = 2 / (3 * Real.pi) ∧
      sincSumDensity (Real.pi / 2, Real.pi / 2) = 0 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rw [sincSumDensity_def, sincRatio_def]
    dsimp only
    have harg : Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, abs_neg, abs_one]
    field_simp
    ring
  · rw [sincSumDensity_def, sincRatio_def]
    dsimp only
    rw [add_halves, Real.sin_pi, abs_zero, zero_div]

/-- `sincSumDensity` is not Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem not_isCartesianSubmaximal_sincSumDensity : ¬ IsCartesianSubmaximal sincSumDensity := by
  rw [isCartesianSubmaximal_iff]
  intro hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle := hc (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hlhs, hrhs⟩ := sincSumDensity_pi_div_two_triple
  rw [hlhs, hrhs, max_self, max_self] at hle
  have hpos : 0 < 2 / (3 * Real.pi) := div_pos zero_lt_two (by linarith)
  linarith

/-- The diagonal envelope `diagEnvelope sincSumDensity` is also not Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem not_isCartesianSubmaximal_diagEnvelope_sincSumDensity :
    ¬ IsCartesianSubmaximal (diagEnvelope sincSumDensity) := by
  rw [isCartesianSubmaximal_iff]
  intro hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle := hc (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hlhs, hrhs⟩ := sincSumDensity_pi_div_two_triple
  have hdiag_zero : diagEnvelope sincSumDensity (Real.pi / 2, Real.pi / 2) = 0 := by
    rw [diagEnvelope_eq_max, hrhs, max_self, max_self]
  rw [hdiag_zero, max_self, max_self] at hle
  have hlow : 2 / (3 * Real.pi) ≤
      diagEnvelope sincSumDensity (Real.pi / 2 + Real.pi / 2, Real.pi / 2) :=
    hlhs ▸ le_diagEnvelope sincSumDensity (Real.pi / 2 + Real.pi / 2, Real.pi / 2)
  have hpos : 0 < 2 / (3 * Real.pi) := div_pos zero_lt_two (by linarith)
  linarith

end SincSumCounterexample

/-! ### 2. Separate Submaximality, Positive-Quadrant `0`/`⊤` Extension, and Monotonicity Criteria -/

section SeparateSubmaximality

/-- A real-valued density `h : ℝ × ℝ → ℝ` is separately submaximal on `(ℝ \ {0}) × (ℝ \ {0})` if
it is submaximal in each coordinate while holding the other nonzero coordinate fixed. -/
def IsSeparatelySubmaximal (h : ℝ × ℝ → ℝ) : Prop :=
  (∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
    h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
  (∀ y w₁ w₂ : ℝ, y ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 → w₁ + w₂ ≠ 0 →
    h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂)))

theorem isSeparatelySubmaximal_iff {h : ℝ × ℝ → ℝ} :
    IsSeparatelySubmaximal h ↔
      (∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
        h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
      (∀ y w₁ w₂ : ℝ, y ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 → w₁ + w₂ ≠ 0 →
        h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂))) := Iff.rfl

/-- An extended-real density `h : ℝ × ℝ → EReal` is separately submaximal on
`(ℝ \ {0}) × (ℝ \ {0})` if it is submaximal in each coordinate for nonzero arguments. -/
def IsSeparatelySubmaximalEReal (h : ℝ × ℝ → EReal) : Prop :=
  (∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
    h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
  (∀ y w₁ w₂ : ℝ, y ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 → w₁ + w₂ ≠ 0 →
    h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂)))

theorem isSeparatelySubmaximalEReal_iff {h : ℝ × ℝ → EReal} :
    IsSeparatelySubmaximalEReal h ↔
      (∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
        h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
      (∀ y w₁ w₂ : ℝ, y ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 → w₁ + w₂ ≠ 0 →
        h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂))) := Iff.rfl

/-- Global separate submaximality of `h : ℝ × ℝ → EReal` across all `w₁, w₂, y : ℝ`. -/
def IsSeparatelySubmaximalAllEReal (h : ℝ × ℝ → EReal) : Prop :=
  (∀ w₁ w₂ y : ℝ, h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
  (∀ y w₁ w₂ : ℝ, h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂)))

theorem isSeparatelySubmaximalAllEReal_iff {h : ℝ × ℝ → EReal} :
    IsSeparatelySubmaximalAllEReal h ↔
      (∀ w₁ w₂ y : ℝ, h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y))) ∧
      (∀ y w₁ w₂ : ℝ, h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂))) := Iff.rfl

/-- Separate submaximality on `(ℝ \ {0}) × (ℝ \ {0})` implies Cartesian submaximality. -/
theorem IsSeparatelySubmaximal.isCartesianSubmaximal {h : ℝ × ℝ → ℝ}
    (hs : IsSeparatelySubmaximal h) : IsCartesianSubmaximal h := by
  rw [isCartesianSubmaximal_iff]
  exact fun w₁ w₂ y hw₁ hw₂ hy hsum ↦ (hs.1 w₁ w₂ y hw₁ hw₂ hy hsum).trans (le_max_left _ _)

/-- Extended-real separate submaximality on `(ℝ \ {0}) × (ℝ \ {0})` implies Cartesian
submaximality. -/
theorem IsSeparatelySubmaximalEReal.isCartesianSubmaximalEReal {h : ℝ × ℝ → EReal}
    (hs : IsSeparatelySubmaximalEReal h) : IsCartesianSubmaximalEReal h := by
  rw [isCartesianSubmaximalEReal_iff]
  exact fun w₁ w₂ y hw₁ hw₂ hy hsum ↦ (hs.1 w₁ w₂ y hw₁ hw₂ hy hsum).trans (le_max_left _ _)

/-- Global separate submaximality on `ℝ × ℝ` implies separate submaximality on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem IsSeparatelySubmaximalAllEReal.isSeparatelySubmaximalEReal {h : ℝ × ℝ → EReal}
    (hs : IsSeparatelySubmaximalAllEReal h) : IsSeparatelySubmaximalEReal h :=
  ⟨fun w₁ w₂ y _ _ _ _ ↦ hs.1 w₁ w₂ y, fun y w₁ w₂ _ _ _ _ ↦ hs.2 y w₁ w₂⟩

/-- Global separate submaximality on `ℝ × ℝ` implies Cartesian submaximality on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem IsSeparatelySubmaximalAllEReal.isCartesianSubmaximalEReal {h : ℝ × ℝ → EReal}
    (hs : IsSeparatelySubmaximalAllEReal h) : IsCartesianSubmaximalEReal h :=
  hs.isSeparatelySubmaximalEReal.isCartesianSubmaximalEReal

/-- For a symmetric real-valued density `h`, submaximality in the second variable on
`(ℝ \ {0}) × (ℝ \ {0})` implies `IsSeparatelySubmaximal h`. -/
theorem isSeparatelySubmaximal_of_symm_right {h : ℝ × ℝ → ℝ} (hsym : IsSymmDensity h)
    (hright : ∀ y w₁ w₂ : ℝ, y ≠ 0 → w₁ ≠ 0 → w₂ ≠ 0 → w₁ + w₂ ≠ 0 →
      h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂))) :
    IsSeparatelySubmaximal h := by
  rw [isSymmDensity_iff] at hsym
  refine ⟨fun w₁ w₂ y hw₁ hw₂ hy hsum ↦ ?_, hright⟩
  rw [hsym (w₁ + w₂) y hsum hy, hsym w₁ y hw₁ hy, hsym w₂ y hw₂ hy]
  exact hright y w₁ w₂ hy hw₁ hw₂ hsum

/-- For a globally symmetric extended-real density `h`, submaximality in the second variable across
`ℝ × ℝ` implies `IsSeparatelySubmaximalAllEReal h`. -/
theorem isSeparatelySubmaximalAllEReal_of_symm_right {h : ℝ × ℝ → EReal}
    (hsym : ∀ x y : ℝ, h (x, y) = h (y, x))
    (hright : ∀ y w₁ w₂ : ℝ, h (y, w₁ + w₂) ≤ max (h (y, w₁)) (h (y, w₂))) :
    IsSeparatelySubmaximalAllEReal h :=
  ⟨fun w₁ w₂ y ↦ by rw [hsym (w₁ + w₂) y, hsym w₁ y, hsym w₂ y]; exact hright y w₁ w₂, hright⟩

/-- Extended-real extension `h^\star : ℝ × ℝ → EReal` of a positive-quadrant function
`h : ℝ × ℝ → ℝ`: agrees with `h` on `ℝ⁺ × ℝ⁺`, takes `0` whenever either coordinate vanishes,
and takes `⊤` (`+∞`) elsewhere. -/
def posZeroTopExtend (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EReal :=
  if 0 < p.1 ∧ 0 < p.2 then (h p : EReal)
  else if p.1 = 0 ∨ p.2 = 0 then 0
  else ⊤

theorem posZeroTopExtend_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    posZeroTopExtend h p =
      if 0 < p.1 ∧ 0 < p.2 then (h p : EReal)
      else if p.1 = 0 ∨ p.2 = 0 then 0
      else ⊤ := rfl

@[simp, grind =]
theorem posZeroTopExtend_of_pos (h : ℝ × ℝ → ℝ) {w y : ℝ} (hw : 0 < w) (hy : 0 < y) :
    posZeroTopExtend h (w, y) = (h (w, y) : EReal) := by
  simp [posZeroTopExtend, hw, hy]

theorem posZeroTopExtend_of_eq_zero_left (h : ℝ × ℝ → ℝ) (y : ℝ) :
    posZeroTopExtend h (0, y) = 0 := by simp [posZeroTopExtend]

theorem posZeroTopExtend_of_eq_zero_right (h : ℝ × ℝ → ℝ) (w : ℝ) :
    posZeroTopExtend h (w, 0) = 0 := by simp [posZeroTopExtend]

theorem posZeroTopExtend_of_not_pos_ne_zero (h : ℝ × ℝ → ℝ) {w y : ℝ}
    (hnot : ¬ (0 < w ∧ 0 < y)) (hw : w ≠ 0) (hy : y ≠ 0) :
    posZeroTopExtend h (w, y) = ⊤ := by
  simp [posZeroTopExtend, hnot, hw, hy]

private lemma posZeroTopExtend_swap {h : ℝ × ℝ → ℝ}
    (hsym : ∀ w > 0, ∀ y > 0, h (w, y) = h (y, w)) (x y : ℝ) :
    posZeroTopExtend h (x, y) = posZeroTopExtend h (y, x) := by
  by_cases hpos : 0 < x ∧ 0 < y
  · rw [posZeroTopExtend_of_pos h hpos.1 hpos.2, posZeroTopExtend_of_pos h hpos.2 hpos.1,
      hsym x hpos.1 y hpos.2]
  · by_cases hx0 : x = 0
    · subst hx0; rw [posZeroTopExtend_of_eq_zero_left, posZeroTopExtend_of_eq_zero_right]
    · by_cases hy0 : y = 0
      · subst hy0; rw [posZeroTopExtend_of_eq_zero_right, posZeroTopExtend_of_eq_zero_left]
      · rw [posZeroTopExtend_of_not_pos_ne_zero h hpos hx0 hy0,
          posZeroTopExtend_of_not_pos_ne_zero h (fun hp ↦ hpos ⟨hp.2, hp.1⟩) hy0 hx0]

private lemma posZeroTopExtend_add_left_le_max {h : ℝ × ℝ → ℝ}
    (hsub : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, h (w₁ + w₂, y) ≤ max (h (w₁, y)) (h (w₂, y)))
    (w₁ w₂ y : ℝ) :
    posZeroTopExtend h (w₁ + w₂, y) ≤
      max (posZeroTopExtend h (w₁, y)) (posZeroTopExtend h (w₂, y)) := by
  by_cases hy0 : y = 0
  · subst hy0; simp [posZeroTopExtend_of_eq_zero_right]
  · by_cases hw₁0 : w₁ = 0
    · subst hw₁0; rw [zero_add]; exact le_max_right _ _
    · by_cases hw₂0 : w₂ = 0
      · subst hw₂0; rw [add_zero]; exact le_max_left _ _
      · by_cases hyp : 0 < y
        · by_cases hw₁p : 0 < w₁
          · by_cases hw₂p : 0 < w₂
            · rw [posZeroTopExtend_of_pos h (add_pos hw₁p hw₂p) hyp,
                posZeroTopExtend_of_pos h hw₁p hyp, posZeroTopExtend_of_pos h hw₂p hyp,
                ← ereal_coe_max', EReal.coe_le_coe_iff]
              exact hsub w₁ hw₁p w₂ hw₂p y hyp
            · rw [posZeroTopExtend_of_not_pos_ne_zero h (fun hp ↦ hw₂p hp.1) hw₂0 hy0]
              exact le_top.trans (le_max_right _ _)
          · rw [posZeroTopExtend_of_not_pos_ne_zero h (fun hp ↦ hw₁p hp.1) hw₁0 hy0]
            exact le_top.trans (le_max_left _ _)
        · rw [posZeroTopExtend_of_not_pos_ne_zero h (fun hp ↦ hyp hp.2) hw₁0 hy0]
          exact le_top.trans (le_max_left _ _)

private lemma lowerSemicontinuousOn_posZeroTopExtend_of_continuousOn {h : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn h (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
    LowerSemicontinuousOn (posZeroTopExtend h) ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) := by
  intro ⟨ξ, η⟩ ⟨hξ, hη⟩ b hb
  apply nhdsWithin_le_nhds
  by_cases hpos : 0 < ξ ∧ 0 < η
  · have hopenQ : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    have hcat : ContinuousAt (fun q : ℝ × ℝ ↦ (h q : EReal)) (ξ, η) :=
      continuous_coe_real_ereal.continuousAt.comp (hcont.continuousAt (hopenQ.mem_nhds hpos))
    rw [posZeroTopExtend_of_pos h hpos.1 hpos.2] at hb
    filter_upwards [hopenQ.mem_nhds hpos, hcat.lowerSemicontinuousAt b hb] with ⟨w, y⟩ hwy hlt
    rwa [posZeroTopExtend_of_pos h hwy.1 hwy.2]
  · have hneg : ξ < 0 ∨ η < 0 := by
      rcases lt_or_gt_of_ne hξ with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne hη with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ hpos
    let U : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | q.1 < 0 ∨ q.2 < 0} ∩ ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0})
    have hopenU : IsOpen U :=
      ((isOpen_lt continuous_fst continuous_const).union
        (isOpen_lt continuous_snd continuous_const)).inter (isOpen_ne.prod isOpen_ne)
    rw [posZeroTopExtend_of_not_pos_ne_zero h hpos hξ hη] at hb
    filter_upwards [hopenU.mem_nhds ⟨hneg, hξ, hη⟩] with ⟨w, y⟩ ⟨hwy_neg, hw0, hy0⟩
    have hnot' : ¬ (0 < w ∧ 0 < y) := by
      rintro ⟨hw, hy⟩; rcases hwy_neg with h | h <;> linarith
    rwa [posZeroTopExtend_of_not_pos_ne_zero h hnot' hw0 hy0]

/-- Symmetric positive density equal to `1 / 4` at `(1, 1)` and `max (1 / (2 * w)) (1 / (2 * y))`
elsewhere, witnessing that almost-everywhere slice antitonicity of `h(·, y)` on `(0, ∞)` without
continuity does not imply separate or Cartesian submaximality of `posZeroTopExtend h`. -/
def aeAntitoneCounterexample (p : ℝ × ℝ) : ℝ :=
  if p = (1, 1) then (1 : ℝ) / 4 else max (1 / (2 * p.1)) (1 / (2 * p.2))

theorem aeAntitoneCounterexample_def (p : ℝ × ℝ) :
    aeAntitoneCounterexample p =
      if p = (1, 1) then (1 : ℝ) / 4 else max (1 / (2 * p.1)) (1 / (2 * p.2)) := rfl

/-- `aeAntitoneCounterexample (w, y)` is strictly positive whenever `0 < w` or `0 < y` (in
particular on all of `ℝ⁺ × ℝ⁺`). -/
theorem aeAntitoneCounterexample_pos {w y : ℝ} (hpos : 0 < w ∨ 0 < y) :
    0 < aeAntitoneCounterexample (w, y) := by
  rw [aeAntitoneCounterexample_def]
  split_ifs
  · norm_num
  · rcases hpos with hw | hy
    · exact (div_pos one_pos (by linarith)).trans_le (le_max_left _ _)
    · exact (div_pos one_pos (by linarith)).trans_le (le_max_right _ _)

/-- `aeAntitoneCounterexample` is symmetric across all `(w, y) ∈ ℝ × ℝ` (in particular on
`ℝ⁺ × ℝ⁺`). -/
theorem aeAntitoneCounterexample_symm (w y : ℝ) :
    aeAntitoneCounterexample (w, y) = aeAntitoneCounterexample (y, w) := by
  simp only [aeAntitoneCounterexample_def, Prod.mk.injEq]
  by_cases h1 : w = 1 ∧ y = 1
  · simp [h1.1, h1.2]
  · have h2 : ¬ (y = 1 ∧ w = 1) := fun h ↦ h1 ⟨h.2, h.1⟩
    simp [h1, h2, max_comm]

/-- `posZeroTopExtend aeAntitoneCounterexample` is symmetric and diagonal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensityEReal_posZeroTopExtend_aeAntitoneCounterexample :
    IsDiagDensityEReal (posZeroTopExtend aeAntitoneCounterexample) := by
  rw [isDiagDensityEReal_iff]
  refine ⟨?_, fun ξ η hξ hη ↦ ?_⟩
  · rw [isSymmDensity_iff]
    exact fun ξ η _ _ ↦ posZeroTopExtend_swap
      (fun w _ y _ ↦ aeAntitoneCounterexample_symm w y) ξ η
  · by_cases hpos : 0 < ξ ∧ 0 < η
    · rw [posZeroTopExtend_of_pos _ hpos.1 hpos.1, posZeroTopExtend_of_pos _ hpos.1 hpos.2,
        EReal.coe_le_coe_iff, aeAntitoneCounterexample_def, aeAntitoneCounterexample_def]
      by_cases hξ1 : ξ = 1
      · subst hξ1
        by_cases hη1 : η = 1
        · subst hη1; simp
        · have hne : ((1 : ℝ), η) ≠ (1, 1) := fun h ↦ hη1 (Prod.mk.inj h).2
          simp only [↓reduceIte, hne]
          exact (by norm_num : (1 : ℝ) / 4 ≤ 1 / (2 * 1)).trans (le_max_left _ _)
      · have hne1 : (ξ, ξ) ≠ (1, 1) := fun h ↦ hξ1 (Prod.mk.inj h).1
        have hne2 : (ξ, η) ≠ (1, 1) := fun h ↦ hξ1 (Prod.mk.inj h).1
        simp only [hne1, hne2, ↓reduceIte, max_self]
        exact le_max_left _ _
    · rw [posZeroTopExtend_of_not_pos_ne_zero _ hpos hξ hη]
      exact le_top

/-- `posZeroTopExtend aeAntitoneCounterexample` is lower semicontinuous on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuousOn_posZeroTopExtend_aeAntitoneCounterexample :
    LowerSemicontinuousOn (posZeroTopExtend aeAntitoneCounterexample)
      ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) := by
  intro ⟨ξ, η⟩ ⟨hξ, hη⟩ b hb
  apply nhdsWithin_le_nhds
  by_cases h11 : (ξ, η) = (1, 1)
  · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
    rw [posZeroTopExtend_of_pos _ zero_lt_one zero_lt_one, aeAntitoneCounterexample_def] at hb
    simp only [↓reduceIte] at hb
    have hnhds : Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 2 ∈ 𝓝 ((1 : ℝ), (1 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨zero_lt_one, one_lt_two⟩, ⟨zero_lt_one, one_lt_two⟩⟩
    filter_upwards [hnhds] with ⟨w, y⟩ ⟨⟨hw0, hw2⟩, ⟨hy0, _⟩⟩
    rw [posZeroTopExtend_of_pos _ hw0 hy0, aeAntitoneCounterexample_def]
    refine hb.trans_le (EReal.coe_le_coe_iff.mpr ?_)
    split_ifs
    · exact le_rfl
    · have hquarter : (1 : ℝ) / 4 ≤ 1 / (2 * w) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      exact hquarter.trans (le_max_left _ _)
  · let g : ℝ × ℝ → ℝ := fun q ↦ max (1 / (2 * q.1)) (1 / (2 * q.2))
    have hg_cont : ContinuousOn g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      refine ContinuousOn.sup ?_ ?_
      · exact continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
          fun q hq ↦ ne_of_gt (mul_pos zero_lt_two hq.1)
      · exact continuousOn_const.div (continuousOn_const.mul continuous_snd.continuousOn)
          fun q hq ↦ ne_of_gt (mul_pos zero_lt_two hq.2)
    have hlsc_g := lowerSemicontinuousOn_posZeroTopExtend_of_continuousOn hg_cont
    have heq_p : posZeroTopExtend aeAntitoneCounterexample (ξ, η) = posZeroTopExtend g (ξ, η) := by
      by_cases hp : 0 < ξ ∧ 0 < η
      · simp [posZeroTopExtend_of_pos _ hp.1 hp.2, aeAntitoneCounterexample_def, h11, g]
      · rw [posZeroTopExtend_of_not_pos_ne_zero _ hp hξ hη,
          posZeroTopExtend_of_not_pos_ne_zero _ hp hξ hη]
    rw [heq_p] at hb
    have hV : ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) \ {(1, 1)} ∈ 𝓝 (ξ, η) :=
      ((isOpen_ne.prod isOpen_ne).sdiff isClosed_singleton).mem_nhds ⟨⟨hξ, hη⟩, h11⟩
    have h1 := (isOpen_ne.prod isOpen_ne).nhdsWithin_eq ⟨hξ, hη⟩ ▸ hlsc_g (ξ, η) ⟨hξ, hη⟩ b hb
    filter_upwards [hV, h1] with ⟨w, y⟩ ⟨⟨hw0, hy0⟩, hne11⟩ hbg
    have heq_q : posZeroTopExtend aeAntitoneCounterexample (w, y) = posZeroTopExtend g (w, y) := by
      by_cases hq : 0 < w ∧ 0 < y
      · simp [posZeroTopExtend_of_pos _ hq.1 hq.2, aeAntitoneCounterexample_def,
          show (w, y) ≠ (1, 1) from hne11, g]
      · rw [posZeroTopExtend_of_not_pos_ne_zero _ hq hw0 hy0,
          posZeroTopExtend_of_not_pos_ne_zero _ hq hw0 hy0]
    rwa [heq_q]

/-- For Lebesgue-almost every `y ∈ (0, ∞)` (namely every `y > 0` with `y ≠ 1`), the slice
`w ↦ aeAntitoneCounterexample (w, y)` is nonincreasing on `(0, ∞)`. -/
theorem ae_antitoneOn_aeAntitoneCounterexample :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      AntitoneOn (fun w ↦ aeAntitoneCounterexample (w, y)) (Ioi 0) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hne1 : ∀ᵐ y : ℝ ∂volume, y ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [hne1] with y hy1 hy0 w₁ hw₁ w₂ _ hw₁₂
  have hne_w₁ : (w₁, y) ≠ (1, 1) := fun h ↦ hy1 (Prod.mk.inj h).2
  have hne_w₂ : (w₂, y) ≠ (1, 1) := fun h ↦ hy1 (Prod.mk.inj h).2
  simp only [aeAntitoneCounterexample_def, hne_w₁, hne_w₂, ↓reduceIte]
  exact max_le_max_right _ (one_div_le_one_div_of_le (by linarith [mem_Ioi.mp hw₁]) (by linarith))

/-- `posZeroTopExtend aeAntitoneCounterexample` is not Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem not_isCartesianSubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample :
    ¬ IsCartesianSubmaximalEReal (posZeroTopExtend aeAntitoneCounterexample) := by
  rw [isCartesianSubmaximalEReal_iff]
  intro hc
  have hle := hc 1 1 1 one_ne_zero one_ne_zero one_ne_zero (by norm_num)
  have h11 : posZeroTopExtend aeAntitoneCounterexample (1, 1) = ((1 / 4 : ℝ) : EReal) := by
    rw [posZeroTopExtend_of_pos _ zero_lt_one zero_lt_one, aeAntitoneCounterexample_def]
    simp
  have h21 : posZeroTopExtend aeAntitoneCounterexample (1 + 1, 1) = ((1 / 2 : ℝ) : EReal) := by
    rw [posZeroTopExtend_of_pos _ (by norm_num) zero_lt_one, aeAntitoneCounterexample_def]
    have hne : ((1 : ℝ) + 1, (1 : ℝ)) ≠ (1, 1) := by intro h; norm_num at h
    simp only [hne, ↓reduceIte]
    norm_num
  rw [h21, h11, max_self, max_self, EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- `posZeroTopExtend aeAntitoneCounterexample` is not separately submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem not_isSeparatelySubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample :
    ¬ IsSeparatelySubmaximalEReal (posZeroTopExtend aeAntitoneCounterexample) :=
  fun hs ↦ not_isCartesianSubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample
    hs.isCartesianSubmaximalEReal

/-- Repaired monotonicity criterion (pointwise in `y > 0`): if `h : ℝ × ℝ → ℝ` is symmetric on
`ℝ⁺ × ℝ⁺` and `w ↦ h (w, y)` is nonincreasing on `(0, ∞)` for every `y > 0`, then
`posZeroTopExtend h` is globally separately submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn {h : ℝ × ℝ → ℝ}
    (hsym : ∀ w > 0, ∀ y > 0, h (w, y) = h (y, w))
    (hant : ∀ y > 0, AntitoneOn (fun w ↦ h (w, y)) (Ioi 0)) :
    IsSeparatelySubmaximalAllEReal (posZeroTopExtend h) := by
  have hleft : ∀ w₁ w₂ y : ℝ, posZeroTopExtend h (w₁ + w₂, y) ≤
      max (posZeroTopExtend h (w₁, y)) (posZeroTopExtend h (w₂, y)) :=
    posZeroTopExtend_add_left_le_max fun w₁ hw₁ w₂ hw₂ y hy ↦
      (hant y hy hw₁ (add_pos hw₁ hw₂) (by linarith)).trans (le_max_left _ _)
  exact ⟨hleft, fun y w₁ w₂ ↦ by
    rw [posZeroTopExtend_swap hsym y (w₁ + w₂), posZeroTopExtend_swap hsym y w₁,
      posZeroTopExtend_swap hsym y w₂]
    exact hleft w₁ w₂ y⟩

/-- Repaired monotonicity criterion (continuous on `ℝ⁺ × ℝ⁺` and `a.e.` nonincreasing): if
`h : ℝ × ℝ → ℝ` is symmetric and continuous on `ℝ⁺ × ℝ⁺`, and `w ↦ h (w, y)` is nonincreasing on
`(0, ∞)` for Lebesgue-almost every `y > 0`, then `posZeroTopExtend h` is globally separately
submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_continuousOn_ae_antitoneOn
    {h : ℝ × ℝ → ℝ} (hsym : ∀ w > 0, ∀ y > 0, h (w, y) = h (y, w))
    (hcont : ContinuousOn h (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (hae : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), AntitoneOn (fun w ↦ h (w, y)) (Ioi 0)) :
    IsSeparatelySubmaximalAllEReal (posZeroTopExtend h) := by
  refine isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn hsym fun y₀ hy₀ ↦ ?_
  let G : Set ℝ := {y ∈ Ioi (0 : ℝ) | AntitoneOn (fun w ↦ h (w, y)) (Ioi 0)}
  have hnull : volume (Ioi (0 : ℝ) \ G) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    have heq : Ioi (0 : ℝ) \ G = {y : ℝ | ¬ (y ∈ Ioi (0 : ℝ) →
        AntitoneOn (fun w ↦ h (w, y)) (Ioi 0))} := by
      ext y; simp only [G, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact ae_iff.mp hae
  have hclos : y₀ ∈ closure G := by
    rw [mem_closure_iff]
    intro U hU hyU
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ∩ Ioi (0 : ℝ) ⊆ Ioi (0 : ℝ) \ G := fun y ⟨hyU', hyI⟩ ↦
      ⟨hyI, fun hyG ↦ Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyU', hyG⟩⟩
    exact (hU.inter isOpen_Ioi).measure_ne_zero volume ⟨y₀, hyU, hy₀⟩
      (measure_mono_null hsub hnull)
  have hneBot : (𝓝[G] y₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  have hopenQ : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hp₁ : (w₁, y₀) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hw₁, hy₀⟩
  have hp₂ : (w₂, y₀) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hw₂, hy₀⟩
  have ht₁ : Tendsto (fun y ↦ h (w₁, y)) (𝓝[G] y₀) (𝓝 (h (w₁, y₀))) :=
    ((hcont.continuousAt (hopenQ.mem_nhds hp₁)).comp
      (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have ht₂ : Tendsto (fun y ↦ h (w₂, y)) (𝓝[G] y₀) (𝓝 (h (w₂, y₀))) :=
    ((hcont.continuousAt (hopenQ.mem_nhds hp₂)).comp
      (continuous_const.prodMk continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ y in 𝓝[G] y₀, h (w₂, y) ≤ h (w₁, y) := by
    filter_upwards [self_mem_nhdsWithin] with y hyG
    exact hyG.2 hw₁ hw₂ hw₁₂
  exact le_of_tendsto_of_tendsto ht₂ ht₁ hle_ev

/-- The positive-quadrant density `h(w, y) = 1 / (w + y)`. -/
def invAddDensity (p : ℝ × ℝ) : ℝ := 1 / (p.1 + p.2)

theorem invAddDensity_def (p : ℝ × ℝ) : invAddDensity p = 1 / (p.1 + p.2) := rfl

/-- `posZeroTopExtend invAddDensity` is globally separately submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_posZeroTopExtend_invAddDensity :
    IsSeparatelySubmaximalAllEReal (posZeroTopExtend invAddDensity) :=
  isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn
    (fun w _ y _ ↦ by simp [invAddDensity_def, add_comm])
    (fun y (hy : 0 < y) w₁ hw₁ _ _ hw₁₂ ↦
      one_div_le_one_div_of_le (add_pos hw₁ hy) (by dsimp only; linarith))

/-- `posZeroTopExtend invAddDensity` is Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximalEReal_posZeroTopExtend_invAddDensity :
    IsCartesianSubmaximalEReal (posZeroTopExtend invAddDensity) :=
  isSeparatelySubmaximalAllEReal_posZeroTopExtend_invAddDensity.isCartesianSubmaximalEReal

/-- Ratio criterion: if `h(w, y) = num(w, y) / den(w, y)` on `ℝ⁺ × ℝ⁺` where `num ≥ 0` is
separately subadditive in each variable and `den > 0` is separately superadditive in each variable
on `(0, ∞)`, then `posZeroTopExtend h` is globally separately submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_subadditive_div_superadditive
    {h num den : ℝ × ℝ → ℝ}
    (hratio : ∀ w > 0, ∀ y > 0, h (w, y) = num (w, y) / den (w, y))
    (hnum_nonneg : ∀ w > 0, ∀ y > 0, 0 ≤ num (w, y))
    (hnum_sub₁ : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, num (w₁ + w₂, y) ≤ num (w₁, y) + num (w₂, y))
    (hnum_sub₂ : ∀ y > 0, ∀ w₁ > 0, ∀ w₂ > 0, num (y, w₁ + w₂) ≤ num (y, w₁) + num (y, w₂))
    (hden_pos : ∀ w > 0, ∀ y > 0, 0 < den (w, y))
    (hden_sup₁ : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, den (w₁, y) + den (w₂, y) ≤ den (w₁ + w₂, y))
    (hden_sup₂ : ∀ y > 0, ∀ w₁ > 0, ∀ w₂ > 0, den (y, w₁) + den (y, w₂) ≤ den (y, w₁ + w₂)) :
    IsSeparatelySubmaximalAllEReal (posZeroTopExtend h) := by
  have haux : ∀ {F N D : ℝ × ℝ → ℝ},
      (∀ w > 0, ∀ y > 0, F (w, y) = N (w, y) / D (w, y)) →
      (∀ w > 0, ∀ y > 0, 0 ≤ N (w, y)) →
      (∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, N (w₁ + w₂, y) ≤ N (w₁, y) + N (w₂, y)) →
      (∀ w > 0, ∀ y > 0, 0 < D (w, y)) →
      (∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, D (w₁, y) + D (w₂, y) ≤ D (w₁ + w₂, y)) →
      ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, F (w₁ + w₂, y) ≤ max (F (w₁, y)) (F (w₂, y)) := by
    intro F N D hF hN0 hNsub hDpos hDsup w₁ hw₁ w₂ hw₂ y hy
    rw [hF (w₁ + w₂) (add_pos hw₁ hw₂) y hy, hF w₁ hw₁ y hy, hF w₂ hw₂ y hy]
    set M := max (N (w₁, y) / D (w₁, y)) (N (w₂, y) / D (w₂, y))
    have hM0 : 0 ≤ M :=
      (div_nonneg (hN0 w₁ hw₁ y hy) (hDpos w₁ hw₁ y hy).le).trans (le_max_left _ _)
    have h1 : N (w₁, y) ≤ M * D (w₁, y) := (div_le_iff₀ (hDpos w₁ hw₁ y hy)).mp (le_max_left _ _)
    have h2 : N (w₂, y) ≤ M * D (w₂, y) := (div_le_iff₀ (hDpos w₂ hw₂ y hy)).mp (le_max_right _ _)
    rw [div_le_iff₀ (hDpos (w₁ + w₂) (add_pos hw₁ hw₂) y hy)]
    calc N (w₁ + w₂, y)
      _ ≤ N (w₁, y) + N (w₂, y) := hNsub w₁ hw₁ w₂ hw₂ y hy
      _ ≤ M * (D (w₁, y) + D (w₂, y)) := by linarith
      _ ≤ M * D (w₁ + w₂, y) := mul_le_mul_of_nonneg_left (hDsup w₁ hw₁ w₂ hw₂ y hy) hM0
  refine ⟨posZeroTopExtend_add_left_le_max (haux hratio hnum_nonneg hnum_sub₁ hden_pos hden_sup₁),
    fun y w₁ w₂ ↦ ?_⟩
  have hswap : ∀ p : ℝ × ℝ, posZeroTopExtend h (p.2, p.1) = posZeroTopExtend (h ∘ Prod.swap) p := by
    rintro ⟨a, b⟩
    simp only [posZeroTopExtend_def, Function.comp_apply, Prod.swap_prod_mk, and_comm, or_comm]
  rw [hswap (w₁ + w₂, y), hswap (w₁, y), hswap (w₂, y)]
  exact posZeroTopExtend_add_left_le_max
    (haux (F := h ∘ Prod.swap) (N := num ∘ Prod.swap) (D := den ∘ Prod.swap)
      (fun w hw y hy ↦ hratio y hy w hw) (fun w hw y hy ↦ hnum_nonneg y hy w hw)
      (fun w₁ hw₁ w₂ hw₂ y hy ↦ hnum_sub₂ y hy w₁ hw₁ w₂ hw₂)
      (fun w hw y hy ↦ hden_pos y hy w hw)
      (fun w₁ hw₁ w₂ hw₂ y hy ↦ hden_sup₂ y hy w₁ hw₁ w₂ hw₂))
    w₁ w₂ y

end SeparateSubmaximality

/-! ### 3. Explicit `sincRatio` Families and Finite-Valued Benchmark Witness -/

section SincFamilies

/-- Extended-real maximum density `sincMaxDensity` agreeing with `max (|sin w| / w) (|sin y| / y)`
on `ℝ⁺ × ℝ⁺`, `0` on the coordinate axes, and `⊤` elsewhere. -/
def sincMaxDensity : ℝ × ℝ → EReal :=
  posZeroTopExtend (fun p ↦ max (sincRatio p.1) (sincRatio p.2))

theorem sincMaxDensity_def :
    sincMaxDensity = posZeroTopExtend (fun p ↦ max (sincRatio p.1) (sincRatio p.2)) := rfl

private lemma continuousOn_sincRatio_Ioi : ContinuousOn sincRatio (Ioi (0 : ℝ)) :=
  (Real.continuous_sin.abs.continuousOn).div continuousOn_id fun _ hx ↦ ne_of_gt hx

/-- `sincMaxDensity` is symmetric and diagonal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensityEReal_sincMaxDensity : IsDiagDensityEReal sincMaxDensity := by
  rw [isDiagDensityEReal_iff, sincMaxDensity_def]
  refine ⟨?_, fun ξ η hξ hη ↦ ?_⟩
  · rw [isSymmDensity_iff]
    exact fun ξ η _ _ ↦ posZeroTopExtend_swap (fun _ _ _ _ ↦ max_comm _ _) ξ η
  · by_cases hpos : 0 < ξ ∧ 0 < η
    · rw [posZeroTopExtend_of_pos _ hpos.1 hpos.1, posZeroTopExtend_of_pos _ hpos.1 hpos.2,
        EReal.coe_le_coe_iff, max_self]
      exact le_max_left _ _
    · rw [posZeroTopExtend_of_not_pos_ne_zero _ hpos hξ hη]
      exact le_top

/-- `sincMaxDensity` is lower semicontinuous on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuousOn_sincMaxDensity :
    LowerSemicontinuousOn sincMaxDensity ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) :=
  lowerSemicontinuousOn_posZeroTopExtend_of_continuousOn
    ((continuousOn_sincRatio_Ioi.comp continuous_fst.continuousOn
      fun _ (h : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ h.1).sup
      (continuousOn_sincRatio_Ioi.comp continuous_snd.continuousOn
        fun _ (h : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ h.2))

/-- `sincMaxDensity` is globally separately submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_sincMaxDensity :
    IsSeparatelySubmaximalAllEReal sincMaxDensity := by
  rw [sincMaxDensity_def]
  have hsub : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      max (sincRatio (w₁ + w₂)) (sincRatio y) ≤
        max (max (sincRatio w₁) (sincRatio y)) (max (sincRatio w₂) (sincRatio y)) := by
    intro w₁ hw₁ w₂ hw₂ y _
    refine max_le ?_ ((le_max_right _ _).trans (le_max_left _ _))
    exact (sincRatio_add_le_max_of_pos hw₁ hw₂).trans
      (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
  have hleft := posZeroTopExtend_add_left_le_max
    (h := fun p ↦ max (sincRatio p.1) (sincRatio p.2)) hsub
  exact ⟨hleft, fun y w₁ w₂ ↦ by
    rw [posZeroTopExtend_swap (fun _ _ _ _ ↦ max_comm _ _) y (w₁ + w₂),
      posZeroTopExtend_swap (fun _ _ _ _ ↦ max_comm _ _) y w₁,
      posZeroTopExtend_swap (fun _ _ _ _ ↦ max_comm _ _) y w₂]
    exact hleft w₁ w₂ y⟩

/-- `sincMaxDensity` is Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximalEReal_sincMaxDensity : IsCartesianSubmaximalEReal sincMaxDensity :=
  isSeparatelySubmaximalAllEReal_sincMaxDensity.isCartesianSubmaximalEReal

/-- Convex-combination extended-real density `sincConvDensity α` (`α ∈ (0, 1)`), agreeing with
`α * (|sin w| / w) + (1 - α) * (|sin y| / y)` on `ℝ⁺ × ℝ⁺`, `0` on the coordinate axes, and `⊤`
elsewhere. -/
def sincConvDensity (α : ℝ) : ℝ × ℝ → EReal :=
  posZeroTopExtend (fun p ↦ α * sincRatio p.1 + (1 - α) * sincRatio p.2)

theorem sincConvDensity_def (α : ℝ) :
    sincConvDensity α = posZeroTopExtend (fun p ↦ α * sincRatio p.1 + (1 - α) * sincRatio p.2) :=
  rfl

/-- For every `α ∈ (0, 1)`, `sincConvDensity α` is globally separately submaximal on `ℝ × ℝ`. -/
theorem isSeparatelySubmaximalAllEReal_sincConvDensity {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsSeparatelySubmaximalAllEReal (sincConvDensity α) := by
  rcases hα with ⟨hα0, hα1⟩
  rw [sincConvDensity_def]
  refine ⟨posZeroTopExtend_add_left_le_max fun w₁ hw₁ w₂ hw₂ y _ ↦ ?_, fun y w₁ w₂ ↦ ?_⟩
  · rcases le_max_iff.mp (sincRatio_add_le_max_of_pos hw₁ hw₂) with h | h
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left h hα0.le) _).trans (le_max_left _ _)
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left h hα0.le) _).trans (le_max_right _ _)
  · let g : ℝ × ℝ → ℝ := fun p ↦ (1 - α) * sincRatio p.1 + α * sincRatio p.2
    have hswap : ∀ a b : ℝ,
        posZeroTopExtend (fun p ↦ α * sincRatio p.1 + (1 - α) * sincRatio p.2) (a, b) =
          posZeroTopExtend g (b, a) := fun a b ↦ by
      simp only [posZeroTopExtend_def, g, and_comm, or_comm, add_comm]
    rw [hswap y (w₁ + w₂), hswap y w₁, hswap y w₂]
    refine posZeroTopExtend_add_left_le_max (fun u₁ hu₁ u₂ hu₂ z _ ↦ ?_) w₁ w₂ y
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    rcases le_max_iff.mp (sincRatio_add_le_max_of_pos hu₁ hu₂) with h | h
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left h h1α) _).trans (le_max_left _ _)
    · exact (add_le_add_left (mul_le_mul_of_nonneg_left h h1α) _).trans (le_max_right _ _)

/-- For every `α ∈ (0, 1)`, `sincConvDensity α` is Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximalEReal_sincConvDensity {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsCartesianSubmaximalEReal (sincConvDensity α) :=
  (isSeparatelySubmaximalAllEReal_sincConvDensity hα).isCartesianSubmaximalEReal

/-- Finite-valued non-constant benchmark density `boundedSincMaxDensity : ℝ × ℝ → ℝ`, obtained by
applying `posQuadrantExtend` (Lebesgue `essSup` outside `ℝ⁺ × ℝ⁺`) to
`(w, y) ↦ max (sincRatio w) (sincRatio y)`. -/
def boundedSincMaxDensity : ℝ × ℝ → ℝ :=
  posQuadrantExtend (fun p ↦ max (sincRatio p.1) (sincRatio p.2))

theorem boundedSincMaxDensity_def :
    boundedSincMaxDensity = posQuadrantExtend (fun p ↦ max (sincRatio p.1) (sincRatio p.2)) := rfl

private lemma sincRatio_eq_abs_sinc {x : ℝ} (hx : 0 < x) : sincRatio x = |Real.sinc x| := by
  rw [sincRatio_def, Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx]

private lemma sincRatio_le_one {x : ℝ} (hx : 0 < x) : sincRatio x ≤ 1 := by
  rw [sincRatio_eq_abs_sinc hx]
  exact Real.abs_sinc_le_one x

private lemma bddAbove_sincMax_posQuadrant :
    BddAbove ((fun p : ℝ × ℝ ↦ max (sincRatio p.1) (sincRatio p.2)) ''
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
  exact max_le (sincRatio_le_one hw) (sincRatio_le_one hy)

private lemma sincMax_posQuadrant_cart_submax :
    ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      max (sincRatio (w₁ + w₂)) (sincRatio y) ≤
        max (max (max (sincRatio w₁) (sincRatio y)) (max (sincRatio w₂) (sincRatio y)))
          (max (sincRatio w₁) (sincRatio w₂)) := by
  intro w₁ hw₁ w₂ hw₂ y _
  refine (max_le ?_ ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_left _ _)
  exact (sincRatio_add_le_max_of_pos hw₁ hw₂).trans
    (max_le ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))

private lemma sSup_sincMax_posQuadrant_eq_one :
    sSup ((fun p : ℝ × ℝ ↦ max (sincRatio p.1) (sincRatio p.2)) ''
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) = 1 := by
  let f0 : ℝ × ℝ → ℝ := fun p ↦ max (sincRatio p.1) (sincRatio p.2)
  let Q : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f0 (1, 1), (1, 1), ⟨zero_lt_one, zero_lt_one⟩, rfl⟩ ?_
    rintro _ ⟨⟨w, y⟩, ⟨hw, hy⟩, rfl⟩
    exact max_le (sincRatio_le_one hw) (sincRatio_le_one hy)
  · by_contra hlt
    push Not at hlt
    have htend : Tendsto sincRatio (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto (fun x ↦ |Real.sinc x|) (𝓝[>] 0) (𝓝 |Real.sinc 0|) :=
        Real.continuous_sinc.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.sinc_zero, abs_one] at hc
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (sincRatio_eq_abs_sinc hx).symm
    have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), sSup (f0 '' Q) < sincRatio x :=
      htend.eventually (Ioi_mem_nhds hlt)
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨x, hx_gt, hx_pos⟩ := (hmem.and self_mem_nhdsWithin).exists
    have hle : f0 (x, x) ≤ sSup (f0 '' Q) :=
      le_csSup bddAbove_sincMax_posQuadrant ⟨(x, x), ⟨hx_pos, hx_pos⟩, rfl⟩
    simp only [f0, max_self] at hle
    exact hx_gt.not_ge hle

/-- Outside `ℝ⁺ × ℝ⁺`, `boundedSincMaxDensity` takes the constant essential-supremum value `1`. -/
theorem boundedSincMaxDensity_of_not_pos {p : ℝ × ℝ} (hnot : ¬ (0 < p.1 ∧ 0 < p.2)) :
    boundedSincMaxDensity p = 1 := by
  rcases p with ⟨w, y⟩
  rw [boundedSincMaxDensity_def, posQuadrantExtend_of_not_pos _ hnot,
    essSup_real_posQuadrant_eq_sSup bddAbove_sincMax_posQuadrant
      (fun _ _ _ _ ↦ max_comm _ _) sincMax_posQuadrant_cart_submax,
    sSup_sincMax_posQuadrant_eq_one]

/-- `boundedSincMaxDensity` is symmetric and diagonal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensity_boundedSincMaxDensity : IsDiagDensity boundedSincMaxDensity := by
  rw [boundedSincMaxDensity_def]
  exact isDiagDensity_posQuadrantExtend bddAbove_sincMax_posQuadrant
    (fun _ _ _ _ ↦ max_comm _ _) sincMax_posQuadrant_cart_submax
    (fun x _ y _ ↦ by rw [max_self]; exact le_max_left _ _)

/-- `boundedSincMaxDensity` is continuous on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem continuousOn_boundedSincMaxDensity :
    ContinuousOn boundedSincMaxDensity ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) := by
  intro ⟨ξ, η⟩ ⟨hξ, hη⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hpos : 0 < ξ ∧ 0 < η
  · let f0 : ℝ × ℝ → ℝ := fun q ↦ max (sincRatio q.1) (sincRatio q.2)
    have hf0_cont : ContinuousOn f0 (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      (continuousOn_sincRatio_Ioi.comp continuous_fst.continuousOn
        fun _ (h : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ h.1).sup
        (continuousOn_sincRatio_Ioi.comp continuous_snd.continuousOn
          fun _ (h : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ h.2)
    have hopenQ : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    refine (hf0_cont.continuousAt (hopenQ.mem_nhds hpos)).congr ?_
    filter_upwards [hopenQ.mem_nhds hpos] with ⟨w, y⟩ hwy
    rw [boundedSincMaxDensity_def, posQuadrantExtend_of_pos _ hwy.1 hwy.2]
  · have hneg : ξ < 0 ∨ η < 0 := by
      rcases lt_or_gt_of_ne hξ with h | h
      · exact Or.inl h
      · rcases lt_or_gt_of_ne hη with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ hpos
    have hopenU : IsOpen {q : ℝ × ℝ | q.1 < 0 ∨ q.2 < 0} :=
      (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_snd continuous_const)
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hopenU.mem_nhds hneg] with ⟨w, y⟩ hwy
    have hnot' : ¬ (0 < w ∧ 0 < y) := by rintro ⟨hw, hy⟩; rcases hwy with h | h <;> linarith
    exact (boundedSincMaxDensity_of_not_pos hnot').symm

/-- `boundedSincMaxDensity` is lower semicontinuous on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem lowerSemicontinuousOn_boundedSincMaxDensity :
    LowerSemicontinuousOn boundedSincMaxDensity ({x : ℝ | x ≠ 0} ×ˢ {x : ℝ | x ≠ 0}) :=
  continuousOn_boundedSincMaxDensity.lowerSemicontinuousOn

/-- `boundedSincMaxDensity` is Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximal_boundedSincMaxDensity :
    IsCartesianSubmaximal boundedSincMaxDensity := by
  rw [boundedSincMaxDensity_def]
  exact isCartesianSubmaximal_posQuadrantExtend bddAbove_sincMax_posQuadrant
    (fun _ _ _ _ ↦ max_comm _ _) sincMax_posQuadrant_cart_submax

/-- Value of `boundedSincMaxDensity` at `(π, π)`: `boundedSincMaxDensity (π, π) = 0`. -/
theorem boundedSincMaxDensity_pi_pi : boundedSincMaxDensity (Real.pi, Real.pi) = 0 := by
  rw [boundedSincMaxDensity_def, posQuadrantExtend_of_pos _ Real.pi_pos Real.pi_pos, max_self,
    sincRatio_def, Real.sin_pi, abs_zero, zero_div]

/-- Value of `boundedSincMaxDensity` at `(π / 2, π / 2)`:
`boundedSincMaxDensity (π / 2, π / 2) = 2 / π` (showing `boundedSincMaxDensity` is non-constant on
`ℝ⁺ × ℝ⁺`). -/
theorem boundedSincMaxDensity_pi_div_two :
    boundedSincMaxDensity (Real.pi / 2, Real.pi / 2) = 2 / Real.pi := by
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  rw [boundedSincMaxDensity_def, posQuadrantExtend_of_pos _ hpi2 hpi2, max_self, sincRatio_def,
    Real.sin_pi_div_two, abs_one, one_div_div]

end SincFamilies

end Papers.arxiv_2501_02218
