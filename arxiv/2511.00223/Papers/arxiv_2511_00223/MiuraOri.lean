module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Miura-ori Tessellation: 3D Unit-Cell Geometry and Rigid-Folding Kinematics

Concrete 3D Euclidean geometry and rigid-folding membrane kinematics of a standard
four-parallelogram-panel Miura-ori origami tessellation on `EuclideanSpace ℝ (Fin 3)`.

A Miura-ori unit cell has crease lengths `a, b > 0`, fold elevation angle `φ ∈ (0, π / 2)`,
and zigzag half-angle `ψ ∈ (0, π / 2)`. Placing the central interior vertex at the origin
`0 : EuclideanSpace ℝ (Fin 3)`, the four incident crease vectors `edgeUPlus`, `edgeUMinus`,
`edgeVPlus`, `edgeVMinus` span four congruent parallelogram panels whose interior sector
angle `γ` satisfies `cos γ = cos φ * cos ψ`. Along any smooth rigid folding preserving `γ`,
the orthogonal lattice period vectors `periodVec1` and `periodVec2` deform with zero
effective shear (`rigidStrain12 = 0`) and negative (auxetic) in-plane Poisson's ratio
`ν_in = -(rigidStrain22 / rigidStrain11) = -(1 / tan² ψ) < 0`.

## Main declarations

- **Unit-cell crease and lattice vectors**:
  - `Papers.arxiv_2511_00223.MiuraOri.edgeUPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.edgeUMinus`,
    `Papers.arxiv_2511_00223.MiuraOri.edgeVPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.edgeVMinus`.
  - `Papers.arxiv_2511_00223.MiuraOri.periodVec1`,
    `Papers.arxiv_2511_00223.MiuraOri.periodVec2`.
  - `Papers.arxiv_2511_00223.MiuraOri.norm_edgeUPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_edgeUMinus`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_edgeVPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_edgeVMinus`.
  - `Papers.arxiv_2511_00223.MiuraOri.inner_edgeUPlus_edgeVPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_edgeUPlus_edgeVMinus`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_edgeUMinus_edgeVPlus`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_edgeUMinus_edgeVMinus`.
  - `Papers.arxiv_2511_00223.MiuraOri.periodVec1_eq`,
    `Papers.arxiv_2511_00223.MiuraOri.periodVec2_eq`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_periodVec1_periodVec2`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_periodVec1`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_periodVec2`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_periodVec1_pos`,
    `Papers.arxiv_2511_00223.MiuraOri.norm_periodVec2_pos`,
    `Papers.arxiv_2511_00223.MiuraOri.hasDerivAt_periodVec1`,
    `Papers.arxiv_2511_00223.MiuraOri.hasDerivAt_periodVec2`.
- **Effective membrane strains and auxetic Poisson's ratio**:
  - `Papers.arxiv_2511_00223.MiuraOri.rigidStrain11`,
    `Papers.arxiv_2511_00223.MiuraOri.rigidStrain22`,
    `Papers.arxiv_2511_00223.MiuraOri.rigidStrain12`,
    `Papers.arxiv_2511_00223.MiuraOri.inPlanePoissonRatio`.
  - `Papers.arxiv_2511_00223.MiuraOri.rigidFold_deriv_relation`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_periodVec1_deriv_periodVec2`,
    `Papers.arxiv_2511_00223.MiuraOri.inner_periodVec2_deriv_periodVec1`,
    `Papers.arxiv_2511_00223.MiuraOri.rigidStrain12_eq_zero`,
    `Papers.arxiv_2511_00223.MiuraOri.rigidStrain11_eq`,
    `Papers.arxiv_2511_00223.MiuraOri.rigidStrain22_eq`,
    `Papers.arxiv_2511_00223.MiuraOri.inPlanePoissonRatio_eq`,
    `Papers.arxiv_2511_00223.MiuraOri.inPlanePoissonRatio_neg`.
- **Concrete rigid-folding witness**:
  - `Papers.arxiv_2511_00223.MiuraOri.witnessPhi`,
    `Papers.arxiv_2511_00223.MiuraOri.witnessPsi`,
    `Papers.arxiv_2511_00223.MiuraOri.witnessPsi_at_pi_div_four`,
    `Papers.arxiv_2511_00223.MiuraOri.hasDerivAt_witnessPhi`,
    `Papers.arxiv_2511_00223.MiuraOri.hasDerivAt_witnessPsi`,
    `Papers.arxiv_2511_00223.MiuraOri.witness_rigidFold_eventually`,
    `Papers.arxiv_2511_00223.MiuraOri.witness_miuraOri_kinematics`.

## Source correspondence

Corresponds to the Miura-ori discussion in `main.tex`
(`arXiv:2511.00223v1`), Section 2 (line 164, in-plane Poisson's ratio of the Miura-ori) and
Section 3, Example 4 (lines 202–204, shearless effective membrane deformation `E₁₂ = 0`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_00223.MiuraOri

open scoped InnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Euclidean Helpers -/

private lemma norm_eq_of_coord_sq {v : ℝ³} {r : ℝ} (hr : 0 ≤ r)
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = r ^ 2) : ‖v‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_sq hr]

private lemma inner_three_eq (u v : ℝ³) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma smul_basisX (c : ℝ) :
    c • (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : ℝ³) = WithLp.toLp 2 ![c, 0, 0] := by
  ext i
  fin_cases i <;> simp

private lemma smul_basisY (c : ℝ) :
    c • (WithLp.toLp 2 ![(0 : ℝ), 1, 0] : ℝ³) = WithLp.toLp 2 ![0, c, 0] := by
  ext i
  fin_cases i <;> simp

private lemma cos_pos_of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₁⟩

private lemma sin_pos_of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith [Real.pi_pos])

private lemma tan_pos_of_mem_Ioo_zero_pi_div_two {θ : ℝ}
    (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2) : 0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_of_mem_Ioo_zero_pi_div_two h₀ h₁)
    (cos_pos_of_mem_Ioo_zero_pi_div_two h₀ h₁)

/-! ### Crease Edge Vectors and Panel Geometry -/

/-- Forward ridge/valley crease vector `(a cos φ, 0, a sin φ)` emanating from the central
interior vertex of a Miura-ori unit cell with crease length `a` and elevation angle `φ`. -/
@[nolint defsWithUnderscore]
def edgeUPlus (a φ : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![a * Real.cos φ, 0, a * Real.sin φ]

/-- Backward ridge/valley crease vector `(-a cos φ, 0, a sin φ)` emanating from the central
interior vertex of a Miura-ori unit cell with crease length `a` and elevation angle `φ`. -/
@[nolint defsWithUnderscore]
def edgeUMinus (a φ : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![-a * Real.cos φ, 0, a * Real.sin φ]

/-- Positive-`y` zigzag crease vector `(b cos ψ, b sin ψ, 0)` emanating from the central
interior vertex of a Miura-ori unit cell with crease length `b` and zigzag half-angle `ψ`. -/
@[nolint defsWithUnderscore]
def edgeVPlus (b ψ : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![b * Real.cos ψ, b * Real.sin ψ, 0]

/-- Negative-`y` zigzag crease vector `(b cos ψ, -b sin ψ, 0)` emanating from the central
interior vertex of a Miura-ori unit cell with crease length `b` and zigzag half-angle `ψ`. -/
@[nolint defsWithUnderscore]
def edgeVMinus (b ψ : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![b * Real.cos ψ, -b * Real.sin ψ, 0]

/-- First lattice period vector of the Miura-ori unit cell, `edgeUPlus a φ - edgeUMinus a φ`. -/
@[nolint defsWithUnderscore]
def periodVec1 (a φ : ℝ) : ℝ³ :=
  edgeUPlus a φ - edgeUMinus a φ

/-- Second lattice period vector of the Miura-ori unit cell, `edgeVPlus b ψ - edgeVMinus b ψ`. -/
@[nolint defsWithUnderscore]
def periodVec2 (b ψ : ℝ) : ℝ³ :=
  edgeVPlus b ψ - edgeVMinus b ψ

/-- Definitional unfolding of `edgeUPlus`. -/
theorem edgeUPlus_def (a φ : ℝ) :
    edgeUPlus a φ = WithLp.toLp 2 ![a * Real.cos φ, 0, a * Real.sin φ] := by
  rfl

/-- Definitional unfolding of `edgeUMinus`. -/
theorem edgeUMinus_def (a φ : ℝ) :
    edgeUMinus a φ = WithLp.toLp 2 ![-a * Real.cos φ, 0, a * Real.sin φ] := by
  rfl

/-- Definitional unfolding of `edgeVPlus`. -/
theorem edgeVPlus_def (b ψ : ℝ) :
    edgeVPlus b ψ = WithLp.toLp 2 ![b * Real.cos ψ, b * Real.sin ψ, 0] := by
  rfl

/-- Definitional unfolding of `edgeVMinus`. -/
theorem edgeVMinus_def (b ψ : ℝ) :
    edgeVMinus b ψ = WithLp.toLp 2 ![b * Real.cos ψ, -b * Real.sin ψ, 0] := by
  rfl

/-- Definitional unfolding of `periodVec1`. -/
theorem periodVec1_def (a φ : ℝ) :
    periodVec1 a φ = edgeUPlus a φ - edgeUMinus a φ := by
  rfl

/-- Definitional unfolding of `periodVec2`. -/
theorem periodVec2_def (b ψ : ℝ) :
    periodVec2 b ψ = edgeVPlus b ψ - edgeVMinus b ψ := by
  rfl

@[simp]
theorem edgeUPlus_apply_zero (a φ : ℝ) : edgeUPlus a φ 0 = a * Real.cos φ := by
  rfl

@[simp]
theorem edgeUPlus_apply_one (a φ : ℝ) : edgeUPlus a φ 1 = 0 := by
  rfl

@[simp]
theorem edgeUPlus_apply_two (a φ : ℝ) : edgeUPlus a φ 2 = a * Real.sin φ := by
  rfl

@[simp]
theorem edgeUMinus_apply_zero (a φ : ℝ) : edgeUMinus a φ 0 = -a * Real.cos φ := by
  rfl

@[simp]
theorem edgeUMinus_apply_one (a φ : ℝ) : edgeUMinus a φ 1 = 0 := by
  rfl

@[simp]
theorem edgeUMinus_apply_two (a φ : ℝ) : edgeUMinus a φ 2 = a * Real.sin φ := by
  rfl

@[simp]
theorem edgeVPlus_apply_zero (b ψ : ℝ) : edgeVPlus b ψ 0 = b * Real.cos ψ := by
  rfl

@[simp]
theorem edgeVPlus_apply_one (b ψ : ℝ) : edgeVPlus b ψ 1 = b * Real.sin ψ := by
  rfl

@[simp]
theorem edgeVPlus_apply_two (b ψ : ℝ) : edgeVPlus b ψ 2 = 0 := by
  rfl

@[simp]
theorem edgeVMinus_apply_zero (b ψ : ℝ) : edgeVMinus b ψ 0 = b * Real.cos ψ := by
  rfl

@[simp]
theorem edgeVMinus_apply_one (b ψ : ℝ) : edgeVMinus b ψ 1 = -b * Real.sin ψ := by
  rfl

@[simp]
theorem edgeVMinus_apply_two (b ψ : ℝ) : edgeVMinus b ψ 2 = 0 := by
  rfl

@[simp]
theorem periodVec1_apply_zero (a φ : ℝ) : periodVec1 a φ 0 = 2 * a * Real.cos φ := by
  change edgeUPlus a φ 0 - edgeUMinus a φ 0 = 2 * a * Real.cos φ
  simp only [edgeUPlus_apply_zero, edgeUMinus_apply_zero]
  ring

@[simp]
theorem periodVec1_apply_one (a φ : ℝ) : periodVec1 a φ 1 = 0 := by
  change edgeUPlus a φ 1 - edgeUMinus a φ 1 = 0
  simp only [edgeUPlus_apply_one, edgeUMinus_apply_one, sub_self]

@[simp]
theorem periodVec1_apply_two (a φ : ℝ) : periodVec1 a φ 2 = 0 := by
  change edgeUPlus a φ 2 - edgeUMinus a φ 2 = 0
  simp only [edgeUPlus_apply_two, edgeUMinus_apply_two, sub_self]

@[simp]
theorem periodVec2_apply_zero (b ψ : ℝ) : periodVec2 b ψ 0 = 0 := by
  change edgeVPlus b ψ 0 - edgeVMinus b ψ 0 = 0
  simp only [edgeVPlus_apply_zero, edgeVMinus_apply_zero, sub_self]

@[simp]
theorem periodVec2_apply_one (b ψ : ℝ) : periodVec2 b ψ 1 = 2 * b * Real.sin ψ := by
  change edgeVPlus b ψ 1 - edgeVMinus b ψ 1 = 2 * b * Real.sin ψ
  simp only [edgeVPlus_apply_one, edgeVMinus_apply_one]
  ring

@[simp]
theorem periodVec2_apply_two (b ψ : ℝ) : periodVec2 b ψ 2 = 0 := by
  change edgeVPlus b ψ 2 - edgeVMinus b ψ 2 = 0
  simp only [edgeVPlus_apply_two, edgeVMinus_apply_two, sub_self]

/-- For `0 ≤ a`, the Euclidean norm of `edgeUPlus a φ` equals `a` for every elevation angle `φ`. -/
theorem norm_edgeUPlus {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) : ‖edgeUPlus a φ‖ = a := by
  refine norm_eq_of_coord_sq ha ?_
  simp only [edgeUPlus_apply_zero, edgeUPlus_apply_one, edgeUPlus_apply_two]
  calc
    (a * Real.cos φ) ^ 2 + 0 ^ 2 + (a * Real.sin φ) ^ 2 =
        a ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- For `0 ≤ a`, the Euclidean norm of `edgeUMinus a φ` equals `a` for every angle `φ`. -/
theorem norm_edgeUMinus {a : ℝ} (ha : 0 ≤ a) (φ : ℝ) : ‖edgeUMinus a φ‖ = a := by
  refine norm_eq_of_coord_sq ha ?_
  simp only [edgeUMinus_apply_zero, edgeUMinus_apply_one, edgeUMinus_apply_two]
  calc
    (-a * Real.cos φ) ^ 2 + 0 ^ 2 + (a * Real.sin φ) ^ 2 =
        a ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- For `0 ≤ b`, the Euclidean norm of `edgeVPlus b ψ` equals `b` for every zigzag angle `ψ`. -/
theorem norm_edgeVPlus {b : ℝ} (hb : 0 ≤ b) (ψ : ℝ) : ‖edgeVPlus b ψ‖ = b := by
  refine norm_eq_of_coord_sq hb ?_
  simp only [edgeVPlus_apply_zero, edgeVPlus_apply_one, edgeVPlus_apply_two]
  calc
    (b * Real.cos ψ) ^ 2 + (b * Real.sin ψ) ^ 2 + 0 ^ 2 =
        b ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- For `0 ≤ b`, the Euclidean norm of `edgeVMinus b ψ` equals `b` for every zigzag angle `ψ`. -/
theorem norm_edgeVMinus {b : ℝ} (hb : 0 ≤ b) (ψ : ℝ) : ‖edgeVMinus b ψ‖ = b := by
  refine norm_eq_of_coord_sq hb ?_
  simp only [edgeVMinus_apply_zero, edgeVMinus_apply_one, edgeVMinus_apply_two]
  calc
    (b * Real.cos ψ) ^ 2 + (-b * Real.sin ψ) ^ 2 + 0 ^ 2 =
        b ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    _ = b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Inner product between the crease vectors `edgeUPlus a φ` and `edgeVPlus b ψ`, determining
the cosine `cos φ * cos ψ` of the corresponding parallelogram panel interior angle. -/
theorem inner_edgeUPlus_edgeVPlus (a b φ ψ : ℝ) :
    ⟪edgeUPlus a φ, edgeVPlus b ψ⟫_ℝ = a * b * (Real.cos φ * Real.cos ψ) := by
  rw [inner_three_eq]
  simp only [edgeUPlus_apply_zero, edgeUPlus_apply_one, edgeUPlus_apply_two,
    edgeVPlus_apply_zero, edgeVPlus_apply_one, edgeVPlus_apply_two]
  ring

/-- Inner product between the crease vectors `edgeUPlus a φ` and `edgeVMinus b ψ`, equal to
`a * b * (cos φ * cos ψ)`. -/
theorem inner_edgeUPlus_edgeVMinus (a b φ ψ : ℝ) :
    ⟪edgeUPlus a φ, edgeVMinus b ψ⟫_ℝ = a * b * (Real.cos φ * Real.cos ψ) := by
  rw [inner_three_eq]
  simp only [edgeUPlus_apply_zero, edgeUPlus_apply_one, edgeUPlus_apply_two,
    edgeVMinus_apply_zero, edgeVMinus_apply_one, edgeVMinus_apply_two]
  ring

/-- Inner product between the crease vectors `edgeUMinus a φ` and `edgeVPlus b ψ`, equal to
`-(a * b * (cos φ * cos ψ))` (supplementary parallelogram sector angle). -/
theorem inner_edgeUMinus_edgeVPlus (a b φ ψ : ℝ) :
    ⟪edgeUMinus a φ, edgeVPlus b ψ⟫_ℝ = -(a * b * (Real.cos φ * Real.cos ψ)) := by
  rw [inner_three_eq]
  simp only [edgeUMinus_apply_zero, edgeUMinus_apply_one, edgeUMinus_apply_two,
    edgeVPlus_apply_zero, edgeVPlus_apply_one, edgeVPlus_apply_two]
  ring

/-- Inner product between the crease vectors `edgeUMinus a φ` and `edgeVMinus b ψ`, equal to
`-(a * b * (cos φ * cos ψ))` (supplementary parallelogram sector angle). -/
theorem inner_edgeUMinus_edgeVMinus (a b φ ψ : ℝ) :
    ⟪edgeUMinus a φ, edgeVMinus b ψ⟫_ℝ = -(a * b * (Real.cos φ * Real.cos ψ)) := by
  rw [inner_three_eq]
  simp only [edgeUMinus_apply_zero, edgeUMinus_apply_one, edgeUMinus_apply_two,
    edgeVMinus_apply_zero, edgeVMinus_apply_one, edgeVMinus_apply_two]
  ring

/-! ### Unit-Cell Period Vectors and Derivatives -/

/-- Explicit coordinate formula `(2 * a * cos φ, 0, 0)` for `periodVec1 a φ`. -/
theorem periodVec1_eq (a φ : ℝ) :
    periodVec1 a φ = WithLp.toLp 2 ![2 * a * Real.cos φ, 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Explicit coordinate formula `(0, 2 * b * sin ψ, 0)` for `periodVec2 b ψ`. -/
theorem periodVec2_eq (b ψ : ℝ) :
    periodVec2 b ψ = WithLp.toLp 2 ![0, 2 * b * Real.sin ψ, 0] := by
  ext i
  fin_cases i <;> simp

/-- The two lattice period vectors of a Miura-ori unit cell are orthogonal in `ℝ³`. -/
theorem inner_periodVec1_periodVec2 (a b φ ψ : ℝ) :
    ⟪periodVec1 a φ, periodVec2 b ψ⟫_ℝ = 0 := by
  rw [inner_three_eq]
  simp only [periodVec1_apply_zero, periodVec1_apply_one, periodVec1_apply_two,
    periodVec2_apply_zero, periodVec2_apply_one, periodVec2_apply_two]
  ring

/-- Euclidean length `2 * a * cos φ` of `periodVec1 a φ` for `0 < a` and `φ ∈ (0, π / 2)`. -/
theorem norm_periodVec1 {a φ : ℝ} (ha : 0 < a) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    ‖periodVec1 a φ‖ = 2 * a * Real.cos φ := by
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Ioo_zero_pi_div_two hφ₀ hφ₁
  refine norm_eq_of_coord_sq (by positivity) ?_
  simp only [periodVec1_apply_zero, periodVec1_apply_one, periodVec1_apply_two]
  ring

/-- Euclidean length `2 * b * sin ψ` of `periodVec2 b ψ` for `0 < b` and `ψ ∈ (0, π / 2)`. -/
theorem norm_periodVec2 {b ψ : ℝ} (hb : 0 < b) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    ‖periodVec2 b ψ‖ = 2 * b * Real.sin ψ := by
  have hsin : 0 < Real.sin ψ := sin_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁
  refine norm_eq_of_coord_sq (by positivity) ?_
  simp only [periodVec2_apply_zero, periodVec2_apply_one, periodVec2_apply_two]
  ring

/-- Strict positivity of `‖periodVec1 a φ‖` for `0 < a` and `φ ∈ (0, π / 2)`. -/
theorem norm_periodVec1_pos {a φ : ℝ} (ha : 0 < a) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    0 < ‖periodVec1 a φ‖ := by
  rw [norm_periodVec1 ha hφ₀ hφ₁]
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Ioo_zero_pi_div_two hφ₀ hφ₁
  positivity

/-- Strict positivity of `‖periodVec2 b ψ‖` for `0 < b` and `ψ ∈ (0, π / 2)`. -/
theorem norm_periodVec2_pos {b ψ : ℝ} (hb : 0 < b) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    0 < ‖periodVec2 b ψ‖ := by
  rw [norm_periodVec2 hb hψ₀ hψ₁]
  have hsin : 0 < Real.sin ψ := sin_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁
  positivity

/-- Derivative of the first period vector `t ↦ periodVec1 a (φ t)` along a differentiable
angle trajectory `φ` with `HasDerivAt φ φ' t₀`. -/
theorem hasDerivAt_periodVec1 (a : ℝ) {φ : ℝ → ℝ} {φ' t₀ : ℝ} (hφ : HasDerivAt φ φ' t₀) :
    HasDerivAt (fun t ↦ periodVec1 a (φ t))
      (WithLp.toLp 2 ![-2 * a * Real.sin (φ t₀) * φ', 0, 0]) t₀ := by
  have hscalar :
      HasDerivAt (fun t ↦ 2 * a * Real.cos (φ t)) (-2 * a * Real.sin (φ t₀) * φ') t₀ := by
    have h : HasDerivAt (fun t ↦ 2 * a * Real.cos (φ t)) (2 * a * (-Real.sin (φ t₀) * φ')) t₀ :=
      ((Real.hasDerivAt_cos (φ t₀)).comp t₀ hφ).const_mul (2 * a)
    have hval : 2 * a * (-Real.sin (φ t₀) * φ') = -2 * a * Real.sin (φ t₀) * φ' := by ring
    rwa [hval] at h
  have hvec := hscalar.smul_const (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : ℝ³)
  rw [smul_basisX] at hvec
  have hfun : (fun t ↦ (2 * a * Real.cos (φ t)) • (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : ℝ³)) =
      fun t ↦ periodVec1 a (φ t) := by
    funext t
    rw [smul_basisX, periodVec1_eq]
  rwa [hfun] at hvec

/-- Derivative of the second period vector `t ↦ periodVec2 b (ψ t)` along a differentiable
angle trajectory `ψ` with `HasDerivAt ψ ψ' t₀`. -/
theorem hasDerivAt_periodVec2 (b : ℝ) {ψ : ℝ → ℝ} {ψ' t₀ : ℝ} (hψ : HasDerivAt ψ ψ' t₀) :
    HasDerivAt (fun t ↦ periodVec2 b (ψ t))
      (WithLp.toLp 2 ![0, 2 * b * Real.cos (ψ t₀) * ψ', 0]) t₀ := by
  have hscalar :
      HasDerivAt (fun t ↦ 2 * b * Real.sin (ψ t)) (2 * b * Real.cos (ψ t₀) * ψ') t₀ := by
    have h : HasDerivAt (fun t ↦ 2 * b * Real.sin (ψ t)) (2 * b * (Real.cos (ψ t₀) * ψ')) t₀ :=
      ((Real.hasDerivAt_sin (ψ t₀)).comp t₀ hψ).const_mul (2 * b)
    have hval : 2 * b * (Real.cos (ψ t₀) * ψ') = 2 * b * Real.cos (ψ t₀) * ψ' := by ring
    rwa [hval] at h
  have hvec := hscalar.smul_const (WithLp.toLp 2 ![(0 : ℝ), 1, 0] : ℝ³)
  rw [smul_basisY] at hvec
  have hfun : (fun t ↦ (2 * b * Real.sin (ψ t)) • (WithLp.toLp 2 ![(0 : ℝ), 1, 0] : ℝ³)) =
      fun t ↦ periodVec2 b (ψ t) := by
    funext t
    rw [smul_basisY, periodVec2_eq]
  rwa [hfun] at hvec

/-! ### Effective Strains, Zero Shear, and Auxetic In-Plane Poisson's Ratio -/

/-- Effective axial strain `⟪p₁, p₁'⟫_ℝ / ‖p₁‖ ^ 2` along the first lattice vector `p₁`
under infinitesimal deflection `p₁'`. -/
@[nolint defsWithUnderscore]
def rigidStrain11 (p₁ p₁' : ℝ³) : ℝ :=
  ⟪p₁, p₁'⟫_ℝ / ‖p₁‖ ^ 2

/-- Effective axial strain `⟪p₂, p₂'⟫_ℝ / ‖p₂‖ ^ 2` along the second lattice vector `p₂`
under infinitesimal deflection `p₂'`. -/
@[nolint defsWithUnderscore]
def rigidStrain22 (p₂ p₂' : ℝ³) : ℝ :=
  ⟪p₂, p₂'⟫_ℝ / ‖p₂‖ ^ 2

/-- Effective shear strain `(⟪p₁, p₂'⟫_ℝ + ⟪p₂, p₁'⟫_ℝ) / (2 * ‖p₁‖ * ‖p₂‖)` of a
unit cell with period vectors `p₁, p₂` and infinitesimal deflections `p₁', p₂'`. -/
@[nolint defsWithUnderscore]
def rigidStrain12 (p₁ p₂ p₁' p₂' : ℝ³) : ℝ :=
  (⟪p₁, p₂'⟫_ℝ + ⟪p₂, p₁'⟫_ℝ) / (2 * ‖p₁‖ * ‖p₂‖)

/-- In-plane Poisson's ratio `-(rigidStrain22 p₂ p₂' / rigidStrain11 p₁ p₁')` for unit-cell
period vectors `p₁, p₂` and infinitesimal deflections `p₁', p₂'`. -/
@[nolint defsWithUnderscore]
def inPlanePoissonRatio (p₁ p₂ p₁' p₂' : ℝ³) : ℝ :=
  -(rigidStrain22 p₂ p₂' / rigidStrain11 p₁ p₁')

/-- Definitional unfolding of `rigidStrain11`. -/
theorem rigidStrain11_def (p₁ p₁' : ℝ³) :
    rigidStrain11 p₁ p₁' = ⟪p₁, p₁'⟫_ℝ / ‖p₁‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `rigidStrain22`. -/
theorem rigidStrain22_def (p₂ p₂' : ℝ³) :
    rigidStrain22 p₂ p₂' = ⟪p₂, p₂'⟫_ℝ / ‖p₂‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `rigidStrain12`. -/
theorem rigidStrain12_def (p₁ p₂ p₁' p₂' : ℝ³) :
    rigidStrain12 p₁ p₂ p₁' p₂' =
      (⟪p₁, p₂'⟫_ℝ + ⟪p₂, p₁'⟫_ℝ) / (2 * ‖p₁‖ * ‖p₂‖) := by
  rfl

/-- Definitional unfolding of `inPlanePoissonRatio`. -/
theorem inPlanePoissonRatio_def (p₁ p₂ p₁' p₂' : ℝ³) :
    inPlanePoissonRatio p₁ p₂ p₁' p₂' =
      -(rigidStrain22 p₂ p₂' / rigidStrain11 p₁ p₁') := by
  rfl

/-- Differentiating the rigid-panel sector-angle constraint `cos (φ t) * cos (ψ t) = cos γ`
near `t₀` yields `-sin (φ t₀) * cos (ψ t₀) * φ' - cos (φ t₀) * sin (ψ t₀) * ψ' = 0`. -/
theorem rigidFold_deriv_relation {γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ}
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ) :
    -Real.sin (φ t₀) * Real.cos (ψ t₀) * φ' - Real.cos (φ t₀) * Real.sin (ψ t₀) * ψ' = 0 := by
  have hprod :
      HasDerivAt (fun t ↦ Real.cos (φ t) * Real.cos (ψ t))
        ((-Real.sin (φ t₀) * φ') * Real.cos (ψ t₀) +
          Real.cos (φ t₀) * (-Real.sin (ψ t₀) * ψ')) t₀ :=
    ((Real.hasDerivAt_cos (φ t₀)).comp t₀ hφ).mul ((Real.hasDerivAt_cos (ψ t₀)).comp t₀ hψ)
  have hconst : HasDerivAt (fun t ↦ Real.cos (φ t) * Real.cos (ψ t)) 0 t₀ :=
    (hasDerivAt_const t₀ (Real.cos γ)).congr_of_eventuallyEq hfold
  have heq := hprod.unique hconst
  linarith

/-- Cross inner product `⟪periodVec1 a (φ t₀), p₂'⟫_ℝ` vanishes identically along any
differentiable folding. -/
theorem inner_periodVec1_deriv_periodVec2 {a b : ℝ} {φ ψ : ℝ → ℝ} {ψ' t₀ : ℝ} {p₂' : ℝ³}
    (hψ : HasDerivAt ψ ψ' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    ⟪periodVec1 a (φ t₀), p₂'⟫_ℝ = 0 := by
  have hp₂_eq : p₂' = WithLp.toLp 2 ![0, 2 * b * Real.cos (ψ t₀) * ψ', 0] :=
    hp₂'.unique (hasDerivAt_periodVec2 b hψ)
  rw [hp₂_eq, inner_three_eq]
  simp only [periodVec1_apply_zero, periodVec1_apply_one, periodVec1_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

/-- Cross inner product `⟪periodVec2 b (ψ t₀), p₁'⟫_ℝ` vanishes identically along any
differentiable folding. -/
theorem inner_periodVec2_deriv_periodVec1 {a b : ℝ} {φ ψ : ℝ → ℝ} {φ' t₀ : ℝ} {p₁' : ℝ³}
    (hφ : HasDerivAt φ φ' t₀)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀) :
    ⟪periodVec2 b (ψ t₀), p₁'⟫_ℝ = 0 := by
  have hp₁_eq : p₁' = WithLp.toLp 2 ![-2 * a * Real.sin (φ t₀) * φ', 0, 0] :=
    hp₁'.unique (hasDerivAt_periodVec1 a hφ)
  rw [hp₁_eq, inner_three_eq]
  simp only [periodVec2_apply_zero, periodVec2_apply_one, periodVec2_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

/-- Any differentiable folding of a Miura-ori unit cell has zero effective shear strain
`rigidStrain12 = 0`, because both cross inner products `⟪p₁, p₂'⟫_ℝ` and `⟪p₂, p₁'⟫_ℝ`
vanish identically (and on `a, b > 0`, `φ t₀, ψ t₀ ∈ (0, π / 2)` the denominator is positive
by `norm_periodVec1_pos` and `norm_periodVec2_pos`). -/
theorem rigidStrain12_eq_zero {a b : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    rigidStrain12 (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂' = 0 := by
  rw [rigidStrain12_def,
    inner_periodVec1_deriv_periodVec2 hψ hp₂',
    inner_periodVec2_deriv_periodVec1 hφ hp₁',
    add_zero, zero_div]

/-- Along a differentiable folding at `t₀` with `0 < a` and `0 < φ t₀ < π / 2`, the effective
axial strain along the first lattice direction equals `-tan (φ t₀) * φ'`. -/
theorem rigidStrain11_eq {a : ℝ} {φ : ℝ → ℝ} {φ' t₀ : ℝ} {p₁' : ℝ³}
    (ha : 0 < a) (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀) :
    rigidStrain11 (periodVec1 a (φ t₀)) p₁' = -Real.tan (φ t₀) * φ' := by
  have hp₁_eq : p₁' = WithLp.toLp 2 ![-2 * a * Real.sin (φ t₀) * φ', 0, 0] :=
    hp₁'.unique (hasDerivAt_periodVec1 a hφ)
  have hcos : Real.cos (φ t₀) ≠ 0 := (cos_pos_of_mem_Ioo_zero_pi_div_two hφ₀ hφ₁).ne'
  have ha' : a ≠ 0 := ha.ne'
  rw [rigidStrain11_def, norm_periodVec1 ha hφ₀ hφ₁, hp₁_eq, inner_three_eq,
    Real.tan_eq_sin_div_cos]
  simp only [periodVec1_apply_zero, periodVec1_apply_one, periodVec1_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [ha', hcos]
  ring

/-- Along a rigid folding `cos (φ t) * cos (ψ t) = cos γ` near `t₀` with `0 < b` and
`φ t₀, ψ t₀ ∈ (0, π / 2)`, the effective axial strain along the second lattice direction
equals `-(tan (φ t₀) / tan (ψ t₀) ^ 2) * φ'`. -/
theorem rigidStrain22_eq {b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₂' : ℝ³}
    (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    rigidStrain22 (periodVec2 b (ψ t₀)) p₂' =
      -(Real.tan (φ t₀) / Real.tan (ψ t₀) ^ 2) * φ' := by
  have hp₂_eq : p₂' = WithLp.toLp 2 ![0, 2 * b * Real.cos (ψ t₀) * ψ', 0] :=
    hp₂'.unique (hasDerivAt_periodVec2 b hψ)
  have hrel := rigidFold_deriv_relation hφ hψ hfold
  have hcosφ : Real.cos (φ t₀) ≠ 0 := (cos_pos_of_mem_Ioo_zero_pi_div_two hφ₀ hφ₁).ne'
  have hsinψ : Real.sin (ψ t₀) ≠ 0 := (sin_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁).ne'
  have hcosψ : Real.cos (ψ t₀) ≠ 0 := (cos_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁).ne'
  have hb' : b ≠ 0 := hb.ne'
  have hψ' :
      ψ' = -(Real.sin (φ t₀) * Real.cos (ψ t₀) * φ') / (Real.cos (φ t₀) * Real.sin (ψ t₀)) := by
    field_simp [hcosφ, hsinψ]
    linarith
  rw [rigidStrain22_def, norm_periodVec2 hb hψ₀ hψ₁, hp₂_eq, inner_three_eq,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  simp only [periodVec2_apply_zero, periodVec2_apply_one, periodVec2_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [hψ']
  field_simp [hb', hcosφ, hsinψ, hcosψ]
  ring

/-- Along a nontrivial (`φ' ≠ 0`) rigid folding of a Miura-ori unit cell with `0 < a, b` and
`φ t₀, ψ t₀ ∈ (0, π / 2)`, the in-plane Poisson's ratio equals `-(1 / tan (ψ t₀) ^ 2)`. -/
theorem inPlanePoissonRatio_eq {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀) (hφ' : φ' ≠ 0)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    inPlanePoissonRatio (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂' =
      -(1 / Real.tan (ψ t₀) ^ 2) := by
  rw [inPlanePoissonRatio_def,
    rigidStrain11_eq ha hφ₀ hφ₁ hφ hp₁',
    rigidStrain22_eq hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₂']
  have htanφ : Real.tan (φ t₀) ≠ 0 := (tan_pos_of_mem_Ioo_zero_pi_div_two hφ₀ hφ₁).ne'
  have htanψ : Real.tan (ψ t₀) ≠ 0 := (tan_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁).ne'
  field_simp [htanφ, htanψ, hφ']

/-- Every nontrivial (`φ' ≠ 0`) rigid folding of a Miura-ori unit cell with `0 < a, b` and
`φ t₀, ψ t₀ ∈ (0, π / 2)` is strictly auxetic: its in-plane Poisson's ratio is negative. -/
theorem inPlanePoissonRatio_neg {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀) (hφ' : φ' ≠ 0)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    inPlanePoissonRatio (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂' < 0 := by
  rw [inPlanePoissonRatio_eq ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂']
  have htanψ : 0 < Real.tan (ψ t₀) := tan_pos_of_mem_Ioo_zero_pi_div_two hψ₀ hψ₁
  have hpos : 0 < 1 / Real.tan (ψ t₀) ^ 2 := by positivity
  linarith

/-! ### Concrete Non-Vacuity Witness -/

/-- Elevation angle trajectory `t ↦ t` for the explicit rigid-folding witness near `π / 4`. -/
@[nolint defsWithUnderscore]
def witnessPhi (t : ℝ) : ℝ := t

/-- Zigzag half-angle trajectory `t ↦ arccos (cos (π / 3) / cos t)` maintaining panel sector
angle `γ = π / 3` along `witnessPhi` near `t₀ = π / 4`. -/
@[nolint defsWithUnderscore]
def witnessPsi (t : ℝ) : ℝ :=
  Real.arccos (Real.cos (Real.pi / 3) / Real.cos t)

/-- Definitional unfolding of `witnessPhi`. -/
theorem witnessPhi_def (t : ℝ) : witnessPhi t = t := by
  rfl

/-- Definitional unfolding of `witnessPsi`. -/
theorem witnessPsi_def (t : ℝ) :
    witnessPsi t = Real.arccos (Real.cos (Real.pi / 3) / Real.cos t) := by
  rfl

private lemma sqrt_two_lt_two : (√2 : ℝ) < 2 := by
  have h : (√2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- At `t₀ = π / 4`, `cos (π / 3) / cos (π / 4) = √2 / 2`. -/
private lemma cos_pi_div_three_div_cos_pi_div_four :
    Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4) = √2 / 2 := by
  rw [Real.cos_pi_div_three, Real.cos_pi_div_four]
  have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Evaluation of `witnessPsi` at `t₀ = π / 4`: `witnessPsi (π / 4) = π / 4`. -/
theorem witnessPsi_at_pi_div_four : witnessPsi (Real.pi / 4) = Real.pi / 4 := by
  rw [witnessPsi_def, cos_pi_div_three_div_cos_pi_div_four, ← Real.cos_pi_div_four]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Derivative of `witnessPhi` at `π / 4` equals `1`. -/
theorem hasDerivAt_witnessPhi : HasDerivAt witnessPhi 1 (Real.pi / 4) := by
  change HasDerivAt (fun t ↦ t) 1 (Real.pi / 4)
  exact hasDerivAt_id (Real.pi / 4)

/-- Derivative of `witnessPsi` at `π / 4` equals `-1`. -/
theorem hasDerivAt_witnessPsi : HasDerivAt witnessPsi (-1) (Real.pi / 4) := by
  have hcos_ne : Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]
    positivity
  have hquot :
      HasDerivAt (fun t ↦ Real.cos (Real.pi / 3) / Real.cos t) (√2 / 2) (Real.pi / 4) := by
    have h := (hasDerivAt_const (Real.pi / 4) (Real.cos (Real.pi / 3))).div
      (Real.hasDerivAt_cos (Real.pi / 4)) hcos_ne
    have hval :
        (0 * Real.cos (Real.pi / 4) - Real.cos (Real.pi / 3) * -Real.sin (Real.pi / 4)) /
            Real.cos (Real.pi / 4) ^ 2 =
          √2 / 2 := by
      rw [Real.cos_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
      field_simp [hsqrt]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [hval] at h
  have hval_ne_neg_one : Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4) ≠ -1 := by
    rw [cos_pi_div_three_div_cos_pi_div_four]
    have hpos : (0 : ℝ) < √2 / 2 := by positivity
    linarith
  have hval_ne_one : Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4) ≠ 1 := by
    rw [cos_pi_div_three_div_cos_pi_div_four]
    linarith [sqrt_two_lt_two]
  have hcomp :
      HasDerivAt witnessPsi
        (-(1 / √(1 - (Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4)) ^ 2)) * (√2 / 2))
        (Real.pi / 4) :=
    (Real.hasDerivAt_arccos hval_ne_neg_one hval_ne_one).comp (Real.pi / 4) hquot
  have hval :
      -(1 / √(1 - (Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4)) ^ 2)) * (√2 / 2) = -1 := by
    rw [cos_pi_div_three_div_cos_pi_div_four]
    have hsq : 1 - (√2 / 2) ^ 2 = (√2 / 2) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √2 / 2)]
    have hpos : (√2 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  rwa [hval] at hcomp

/-- On a neighborhood of `π / 4`, the explicit trajectory `(witnessPhi, witnessPsi)` satisfies
the exact rigid-folding constraint `cos (witnessPhi t) * cos (witnessPsi t) = cos (π / 3)`. -/
theorem witness_rigidFold_eventually :
    ∀ᶠ t in 𝓝 (Real.pi / 4),
      Real.cos (witnessPhi t) * Real.cos (witnessPsi t) = Real.cos (Real.pi / 3) := by
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hcont_cos : ContinuousAt Real.cos (Real.pi / 4) := Real.continuous_cos.continuousAt
  have hcont_q :
      ContinuousAt (fun t ↦ Real.cos (Real.pi / 3) / Real.cos t) (Real.pi / 4) :=
    continuousAt_const.div hcont_cos hcos_pos.ne'
  have hmem_Ioo :
      Real.cos (Real.pi / 3) / Real.cos (Real.pi / 4) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [cos_pi_div_three_div_cos_pi_div_four]
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < √2 / 2 := by positivity
      linarith
    · linarith [sqrt_two_lt_two]
  have hnhds_pos : ∀ᶠ t in 𝓝 (Real.pi / 4), 0 < Real.cos t :=
    hcont_cos.eventually (isOpen_Ioi.mem_nhds hcos_pos)
  have hnhds_Ioo :
      ∀ᶠ t in 𝓝 (Real.pi / 4),
        Real.cos (Real.pi / 3) / Real.cos t ∈ Set.Ioo (-1 : ℝ) 1 :=
    hcont_q.eventually (isOpen_Ioo.mem_nhds hmem_Ioo)
  filter_upwards [hnhds_pos, hnhds_Ioo] with t ht_pos ht_Ioo
  rw [witnessPhi_def, witnessPsi_def, Real.cos_arccos ht_Ioo.1.le ht_Ioo.2.le]
  exact mul_div_cancel₀ (Real.cos (Real.pi / 3)) ht_pos.ne'

/-- Complete non-vacuity witness for the Miura-ori rigid-folding theorems at `a = 1`, `b = 1`,
`γ = π / 3`, and `t₀ = π / 4`: every hypothesis of `rigidStrain12_eq_zero`, `rigidStrain11_eq`,
`rigidStrain22_eq`, `inPlanePoissonRatio_eq`, and `inPlanePoissonRatio_neg` holds
simultaneously with strictly positive period vector norms, yielding `rigidStrain12 = 0`,
`rigidStrain11 = -1`, `rigidStrain22 = -1`, and `inPlanePoissonRatio = -1 < 0`. -/
theorem witness_miuraOri_kinematics :
    ∃ (p₁' p₂' : ℝ³),
      (0 < (1 : ℝ)) ∧
      (0 < witnessPhi (Real.pi / 4) ∧ witnessPhi (Real.pi / 4) < Real.pi / 2) ∧
      (0 < witnessPsi (Real.pi / 4) ∧ witnessPsi (Real.pi / 4) < Real.pi / 2) ∧
      0 < ‖periodVec1 1 (witnessPhi (Real.pi / 4))‖ ∧
      0 < ‖periodVec2 1 (witnessPsi (Real.pi / 4))‖ ∧
      HasDerivAt witnessPhi 1 (Real.pi / 4) ∧
      ((1 : ℝ) ≠ 0) ∧
      HasDerivAt witnessPsi (-1) (Real.pi / 4) ∧
      (∀ᶠ t in 𝓝 (Real.pi / 4),
        Real.cos (witnessPhi t) * Real.cos (witnessPsi t) = Real.cos (Real.pi / 3)) ∧
      HasDerivAt (fun t ↦ periodVec1 1 (witnessPhi t)) p₁' (Real.pi / 4) ∧
      HasDerivAt (fun t ↦ periodVec2 1 (witnessPsi t)) p₂' (Real.pi / 4) ∧
      rigidStrain12 (periodVec1 1 (witnessPhi (Real.pi / 4)))
        (periodVec2 1 (witnessPsi (Real.pi / 4))) p₁' p₂' = 0 ∧
      rigidStrain11 (periodVec1 1 (witnessPhi (Real.pi / 4))) p₁' = -1 ∧
      rigidStrain22 (periodVec2 1 (witnessPsi (Real.pi / 4))) p₂' = -1 ∧
      inPlanePoissonRatio (periodVec1 1 (witnessPhi (Real.pi / 4)))
        (periodVec2 1 (witnessPsi (Real.pi / 4))) p₁' p₂' = -1 ∧
      inPlanePoissonRatio (periodVec1 1 (witnessPhi (Real.pi / 4)))
        (periodVec2 1 (witnessPsi (Real.pi / 4))) p₁' p₂' < 0 := by
  have ha : (0 : ℝ) < 1 := zero_lt_one
  have hφ₀ : 0 < witnessPhi (Real.pi / 4) := by
    rw [witnessPhi_def]
    linarith [Real.pi_pos]
  have hφ₁ : witnessPhi (Real.pi / 4) < Real.pi / 2 := by
    rw [witnessPhi_def]
    linarith [Real.pi_pos]
  have hψ₀ : 0 < witnessPsi (Real.pi / 4) := by
    rw [witnessPsi_at_pi_div_four]
    linarith [Real.pi_pos]
  have hψ₁ : witnessPsi (Real.pi / 4) < Real.pi / 2 := by
    rw [witnessPsi_at_pi_div_four]
    linarith [Real.pi_pos]
  have hp₁_pos := norm_periodVec1_pos ha hφ₀ hφ₁
  have hp₂_pos := norm_periodVec2_pos ha hψ₀ hψ₁
  have hφ := hasDerivAt_witnessPhi
  have hψ := hasDerivAt_witnessPsi
  have hφ' : (1 : ℝ) ≠ 0 := one_ne_zero
  have hfold := witness_rigidFold_eventually
  have hp₁' := hasDerivAt_periodVec1 1 hφ
  have hp₂' := hasDerivAt_periodVec2 1 hψ
  refine ⟨_, _, ha, ⟨hφ₀, hφ₁⟩, ⟨hψ₀, hψ₁⟩, hp₁_pos, hp₂_pos,
    hφ, hφ', hψ, hfold, hp₁', hp₂', ?_, ?_, ?_, ?_, ?_⟩
  · exact rigidStrain12_eq_zero hφ hψ hp₁' hp₂'
  · rw [rigidStrain11_eq ha hφ₀ hφ₁ hφ hp₁', witnessPhi_def, Real.tan_pi_div_four]
    norm_num
  · rw [rigidStrain22_eq ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₂',
      witnessPhi_def, witnessPsi_at_pi_div_four, Real.tan_pi_div_four]
    norm_num
  · rw [inPlanePoissonRatio_eq ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂',
      witnessPsi_at_pi_div_four, Real.tan_pi_div_four]
    norm_num
  · exact inPlanePoissonRatio_neg ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂'

end Papers.arxiv_2511_00223.MiuraOri

end

end
