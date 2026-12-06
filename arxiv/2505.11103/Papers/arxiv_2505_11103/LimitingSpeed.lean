module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Apetrii, Emilian Bulgariu,
   Ionel-Dumitrel Ghiba, Hassam Khan, Patrizio Neff, "Propagation of Love waves in linear
   elastic isotropic Cosserat materials", arXiv:2505.11103, https://arxiv.org/abs/2505.11103,
   DOI: https://doi.org/10.1098/rspa.2025.0433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.StrohPencil
public import Papers.arxiv_2505_11103.CosseratModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Love-Wave Ansatz, Depth-Profile ODEs, and the Limiting Speed

Formalizes Section 4 (through Subsection 4.1) of `arXiv:2505.11103v2` under standard Lean axioms:
the unrescaled and inertia-normalized depth-profile matrix triples `(X, Y, Z)` and
`(𝒳, 𝒴, 𝒵)`, the equivalence between the complex depth ODE systems and the reduced Love-wave
PDE/BC system, Lemma 4.1 (symmetry and positive definiteness of `𝒳` and `𝒵`), Definition 4.2
(the limiting speed `v̂`), Proposition 4.3 (existence, uniqueness, positivity,
and subsonic directional positive definiteness), and the rotational positive-definiteness bridge
`Matrix.IsRotationalPosDef (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)` for
`0 ≤ v < v̂`.

## Main declarations

- **Depth-profile matrix triples (Eqs. (4.4), (4.6), (4.31))**:
  `loveRawX`, `loveRawY`, `loveRawZ`, `loveMatrixX`, `loveMatrixY`, `loveMatrixZ`, `loveShiftedZ`,
  and inertia congruence identities `loveMatrix{X,Y,Z}_eq_congruence`.
- **Ansatz & depth ODE equivalence (Eqs. (4.1), (4.3), (4.7))**:
  `SatisfiesRawDepthSystem`, `SatisfiesRescaledDepthSystem`,
  `rescaledDepthSystem_iff_rawDepthSystem`, `loveAnsatzU3`, `loveAnsatzTheta1`,
  `loveAnsatzTheta2`, `satisfiesLovePDE_and_BC_of_rawDepthSystem`.
- **Lemma 4.1**:
  `loveRaw{X,Z}_det`, `loveRaw{X,Z}_minor2`, `lemma_loveMatrixX_posDef`,
  `lemma_loveMatrixZ_posDef`, `acousticMatrixQ2_posDef_of_unit`,
  `acousticMatrixTildeQ2_posDef_of_unit`.
- **Definition 4.2 & Proposition 4.3 (Eqs. (4.12), (4.18))**:
  `loveCharMatrix`, `IsLimitingSpeed`, `isLimitingSpeed_unique`, `loveDirectionalZ`,
  `loveDirectionalShiftedZ`, `loveDirectionalZ_eq_cos_sq_smul_acousticMatrixTildeQ2`,
  `prop_loveDirectionalZ_posDef`, `limitingSpeed`, `limitingSpeed_pos_and_attained`,
  `prop_limitingSpeed_exists_and_real_root_ge`, `prop_loveDirectionalShiftedZ_posDef`,
  `isRotationalPosDef_love_of_lt_limitingSpeed`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Section 4 (Eqs. (4.1)–(4.7), Lemma 4.1), Subsection 4.1
  (Eqs. (4.10)–(4.22), Definition 4.2, Proposition 4.3), and Subsection 4.2 (Eq. (4.31)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11103

open Matrix

/-! ### Section 4 (Eqs. (4.4), (4.6)): Unrescaled & Rescaled Depth-Profile Matrices -/

/-- Unrescaled `3 × 3` second-order depth matrix `X` in ordering `(z₃, z₁, z₂)`. -/
@[nolint defsWithUnderscore]
def loveRawX (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![k ^ 2 * (M.μ_e + M.μ_c), k ^ 2 * (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)),
    k ^ 2 * (M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃))]
theorem loveRawX_def (M : CosseratMaterial) (k : ℝ) : loveRawX M k =
    Matrix.diagonal ![k ^ 2 * (M.μ_e + M.μ_c), k ^ 2 * (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)),
      k ^ 2 * (M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃))] := by rfl
@[simp, grind =] theorem loveRawX_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveRawX M k 0 0 = k ^ 2 * (M.μ_e + M.μ_c) := by rfl
@[simp, grind =] theorem loveRawX_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveRawX M k 1 1 = k ^ 2 * (M.μ_e * M.L_c ^ 2 * (M.α₁ + M.α₂)) := by rfl
@[simp, grind =] theorem loveRawX_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveRawX M k 2 2 = k ^ 2 * (M.μ_e * M.L_c ^ 2 * (2 * M.α₁ + M.α₃)) := by rfl
theorem loveRawX_apply_of_ne (M : CosseratMaterial) (k : ℝ) {i j : Fin 3} (h : i ≠ j) :
    loveRawX M k i j = 0 := by rw [loveRawX_def M]; exact diagonal_apply_ne _ h
theorem isSymm_loveRawX (M : CosseratMaterial) (k : ℝ) : (loveRawX M k).IsSymm := by
  rw [loveRawX_def M]; exact isSymm_diagonal _

/-- Unrescaled `3 × 3` first-order coupling matrix `Y` in ordering `(z₃, z₁, z₂)`. -/
@[nolint defsWithUnderscore]
def loveRawY (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![-2 * k * M.μ_c, 0, k ^ 2 * M.μ_e * M.L_c ^ 2 * M.α₃],
    ![0, k ^ 2 * M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂), 0]]
theorem loveRawY_def (M : CosseratMaterial) (k : ℝ) : loveRawY M k =
    Matrix.of ![![0, 0, 0], ![-2 * k * M.μ_c, 0, k ^ 2 * M.μ_e * M.L_c ^ 2 * M.α₃],
      ![0, k ^ 2 * M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂), 0]] := by rfl
@[simp, grind =] theorem loveRawY_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 0 0 = 0 := by rfl
@[simp, grind =] theorem loveRawY_apply_01 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 0 1 = 0 := by rfl
@[simp, grind =] theorem loveRawY_apply_02 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 0 2 = 0 := by rfl
@[simp, grind =] theorem loveRawY_apply_10 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 1 0 = -2 * k * M.μ_c := by rfl
@[simp, grind =] theorem loveRawY_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 1 1 = 0 := by rfl
@[simp, grind =] theorem loveRawY_apply_12 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 1 2 = k ^ 2 * M.μ_e * M.L_c ^ 2 * M.α₃ := by rfl
@[simp, grind =] theorem loveRawY_apply_20 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 2 0 = 0 := by rfl
@[simp, grind =] theorem loveRawY_apply_21 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 2 1 = k ^ 2 * M.μ_e * M.L_c ^ 2 * (M.α₁ - M.α₂) := by rfl
@[simp, grind =] theorem loveRawY_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveRawY M k 2 2 = 0 := by rfl

/-- Unrescaled `3 × 3` zero-order stiffness matrix `Z` in ordering `(z₃, z₁, z₂)`. -/
@[nolint defsWithUnderscore]
def loveRawZ (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![k ^ 2 * (M.μ_e + M.μ_c), 0, 2 * k * M.μ_c],
    ![0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c, 0],
    ![2 * k * M.μ_c, 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c]]
theorem loveRawZ_def (M : CosseratMaterial) (k : ℝ) : loveRawZ M k =
    Matrix.of ![![k ^ 2 * (M.μ_e + M.μ_c), 0, 2 * k * M.μ_c],
      ![0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c, 0],
      ![2 * k * M.μ_c, 0, M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c]] := by rfl
@[simp, grind =] theorem loveRawZ_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 0 0 = k ^ 2 * (M.μ_e + M.μ_c) := by rfl
@[simp, grind =] theorem loveRawZ_apply_01 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 0 1 = 0 := by rfl
@[simp, grind =] theorem loveRawZ_apply_02 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 0 2 = 2 * k * M.μ_c := by rfl
@[simp, grind =] theorem loveRawZ_apply_10 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 1 0 = 0 := by rfl
@[simp, grind =] theorem loveRawZ_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 1 1 = M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c := by rfl
@[simp, grind =] theorem loveRawZ_apply_12 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 1 2 = 0 := by rfl
@[simp, grind =] theorem loveRawZ_apply_20 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 2 0 = 2 * k * M.μ_c := by rfl
@[simp, grind =] theorem loveRawZ_apply_21 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 2 1 = 0 := by rfl
@[simp, grind =] theorem loveRawZ_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 2 2 = M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c := by rfl
theorem isSymm_loveRawZ (M : CosseratMaterial) (k : ℝ) : (loveRawZ M k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inertia-normalized `3 × 3` second-order matrix `𝒳 = Î^{-1/2} X Î^{-1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def loveMatrixX (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![k ^ 2 * ((M.μ_e + M.μ_c) / M.ρ),
    k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)),
    k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2))]
theorem loveMatrixX_def (M : CosseratMaterial) (k : ℝ) : loveMatrixX M k =
    Matrix.diagonal ![k ^ 2 * ((M.μ_e + M.μ_c) / M.ρ),
      k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)),
      k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2))] := by rfl
@[simp, grind =] theorem loveMatrixX_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixX M k 0 0 = k ^ 2 * ((M.μ_e + M.μ_c) / M.ρ) := by rfl
@[simp, grind =] theorem loveMatrixX_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixX M k 1 1 = k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)) := by rfl
@[simp, grind =] theorem loveMatrixX_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixX M k 2 2 =
      k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2)) := by rfl
theorem loveMatrixX_apply_of_ne (M : CosseratMaterial) (k : ℝ) {i j : Fin 3} (h : i ≠ j) :
    loveMatrixX M k i j = 0 := by rw [loveMatrixX_def M]; exact diagonal_apply_ne _ h
theorem isSymm_loveMatrixX (M : CosseratMaterial) (k : ℝ) : (loveMatrixX M k).IsSymm := by
  rw [loveMatrixX_def M]; exact isSymm_diagonal _

/-- Inertia-normalized `3 × 3` first-order coupling matrix `𝒴 = Î^{-1/2} Y Î^{-1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def loveMatrixY (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0],
    ![-2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)), 0,
      k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2)],
    ![0, k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2), 0]]
theorem loveMatrixY_def (M : CosseratMaterial) (k : ℝ) : loveMatrixY M k =
    Matrix.of ![![0, 0, 0],
      ![-2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)), 0,
        k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2)],
      ![0, k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2), 0]] := by rfl
@[simp, grind =] theorem loveMatrixY_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 0 0 = 0 := by rfl
@[simp, grind =] theorem loveMatrixY_apply_01 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 0 1 = 0 := by rfl
@[simp, grind =] theorem loveMatrixY_apply_02 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 0 2 = 0 := by rfl
@[simp, grind =] theorem loveMatrixY_apply_10 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 1 0 = -2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)) := by rfl
@[simp, grind =] theorem loveMatrixY_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 1 1 = 0 := by rfl
@[simp, grind =] theorem loveMatrixY_apply_12 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 1 2 = k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem loveMatrixY_apply_20 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 2 0 = 0 := by rfl
@[simp, grind =] theorem loveMatrixY_apply_21 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 2 1 = k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem loveMatrixY_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixY M k 2 2 = 0 := by rfl

/-- Inertia-normalized `3 × 3` zero-order stiffness matrix `𝒵 = Î^{-1/2} Z Î^{-1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def loveMatrixZ (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![k ^ 2 * (M.μ_e + M.μ_c) / M.ρ, 0, 2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e))],
    ![0, (M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
      (M.ρ * M.j * M.μ_e * M.τ_c ^ 2), 0],
    ![2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)), 0,
      (M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) /
        (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)]]
theorem loveMatrixZ_def (M : CosseratMaterial) (k : ℝ) : loveMatrixZ M k =
    Matrix.of ![![k ^ 2 * (M.μ_e + M.μ_c) / M.ρ, 0,
        2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e))],
      ![0, (M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
        (M.ρ * M.j * M.μ_e * M.τ_c ^ 2), 0],
      ![2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)), 0,
        (M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) /
          (M.ρ * M.j * M.μ_e * M.τ_c ^ 2)]] := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_00 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 0 0 = k ^ 2 * (M.μ_e + M.μ_c) / M.ρ := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_01 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 0 1 = 0 := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_02 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 0 2 = 2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)) := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_10 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 1 0 = 0 := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_11 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 1 1 = (M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) /
      (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_12 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 1 2 = 0 := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_20 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 2 0 = 2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e)) := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_21 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 2 1 = 0 := by rfl
@[simp, grind =] theorem loveMatrixZ_apply_22 (M : CosseratMaterial) (k : ℝ) :
    loveMatrixZ M k 2 2 = (M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) + 4 * M.μ_c) /
      (M.ρ * M.j * M.μ_e * M.τ_c ^ 2) := by rfl
theorem isSymm_loveMatrixZ (M : CosseratMaterial) (k : ℝ) : (loveMatrixZ M k).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Velocity-shifted stiffness matrix `𝒵̃(k, v) = 𝒵(k) - k² v² 1`. -/
@[nolint defsWithUnderscore]
noncomputable def loveShiftedZ (M : CosseratMaterial) (k v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem loveShiftedZ_def (M : CosseratMaterial) (k v : ℝ) : loveShiftedZ M k v =
    loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem loveShiftedZ_apply (M : CosseratMaterial) (k v : ℝ) (i j : Fin 3) :
    loveShiftedZ M k v i j =
      loveMatrixZ M k i j - (k ^ 2 * v ^ 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [loveShiftedZ_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
theorem isSymm_loveShiftedZ (M : CosseratMaterial) (k v : ℝ) : (loveShiftedZ M k v).IsSymm :=
  (isSymm_loveMatrixZ M k).sub ((isSymm_one (n := Fin 3) (α := ℝ)).smul _)

private lemma inertia_inv_sqrt_diag_mul (M : CosseratMaterial) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : (inertiaInvSqrtMatrix M * A * inertiaInvSqrtMatrix M) i j =
      inertiaInvSqrtMatrix M i i * A i j * inertiaInvSqrtMatrix M j j := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single j (fun b _ hb ↦ by rw [inertiaInvSqrtMatrix_apply_of_ne M hb, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Matrix.mul_apply,
    Finset.sum_eq_single i
      (fun a _ ha ↦ by rw [inertiaInvSqrtMatrix_apply_of_ne M ha.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]

private lemma inv_sqrt_rho_mul_inv_sqrt_J {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) :
    (√M.ρ)⁻¹ * (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ = (M.ρ * M.τ_c * √(M.j * M.μ_e))⁻¹ := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have h1 : √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) = √M.ρ * M.τ_c * √(M.j * M.μ_e) := by
    rw [show M.ρ * M.j * M.μ_e * M.τ_c ^ 2 = (M.j * M.μ_e) * (M.ρ * M.τ_c ^ 2) by ring,
      Real.sqrt_mul (mul_nonneg hj.le hμ.le), Real.sqrt_mul hρ.le, Real.sqrt_sq hτ.le]; ring
  rw [h1, ← mul_inv,
    show √M.ρ * (√M.ρ * M.τ_c * √(M.j * M.μ_e)) = (√M.ρ * √M.ρ) * M.τ_c * √(M.j * M.μ_e) by ring,
    Real.mul_self_sqrt hρ.le]

/-- Exact inertia congruence `𝒳 = Î^{-1/2} X Î^{-1/2}`. -/
theorem loveMatrixX_eq_congruence {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) (k : ℝ) :
    loveMatrixX M k = inertiaInvSqrtMatrix M * loveRawX M k * inertiaInvSqrtMatrix M := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hρ0 : M.ρ ≠ 0 := hρ.ne'
  have hμ0 : M.μ_e ≠ 0 := hμ.ne'
  have hJ0 : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 ≠ 0 := by positivity
  ext i j; rw [inertia_inv_sqrt_diag_mul]; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, loveMatrixX_apply_00, inertiaInvSqrtMatrix_apply_00,
      loveRawX_apply_00]; field_simp [hρ0]; rw [Real.sq_sqrt hρ.le]
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp only [Fin.mk_one, Fin.isValue, loveMatrixX_apply_11, inertiaInvSqrtMatrix_apply_11,
      loveRawX_apply_11]; field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.ρ * M.j * M.τ_c ^ 2 * M.μ_e)]; ring
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp [loveMatrixX_apply_of_ne, loveRawX_apply_of_ne]
  · simp only [Fin.reduceFinMk, loveMatrixX_apply_22, inertiaInvSqrtMatrix_apply_22,
      loveRawX_apply_22]; field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.ρ * M.j * M.τ_c ^ 2 * M.μ_e)]; ring

/-- Exact inertia congruence `𝒴 = Î^{-1/2} Y Î^{-1/2}`. -/
theorem loveMatrixY_eq_congruence {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) (k : ℝ) :
    loveMatrixY M k = inertiaInvSqrtMatrix M * loveRawY M k * inertiaInvSqrtMatrix M := by
  have hcross := inv_sqrt_rho_mul_inv_sqrt_J hI hμ
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hμ0 : M.μ_e ≠ 0 := hμ.ne'
  have hJ0 : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 ≠ 0 := by positivity
  ext i j; rw [inertia_inv_sqrt_diag_mul]; fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, loveMatrixY_apply_10, neg_mul,
      inertiaInvSqrtMatrix_apply_11, loveRawY_apply_10, mul_neg, inertiaInvSqrtMatrix_apply_00]
    calc -(2 * k * M.μ_c) / (M.ρ * M.τ_c * √(M.j * M.μ_e))
        = -(2 * k * M.μ_c) * ((√M.ρ)⁻¹ * (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹) := by
          rw [div_eq_mul_inv, hcross]
      _ = -((√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ * (2 * k * M.μ_c) * (√M.ρ)⁻¹) := by ring
  · simp
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, loveMatrixY_apply_12,
      inertiaInvSqrtMatrix_apply_11, loveRawY_apply_12, inertiaInvSqrtMatrix_apply_22]
    field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.ρ * M.j * M.τ_c ^ 2 * M.μ_e)]; ring
  · simp
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, loveMatrixY_apply_21,
      inertiaInvSqrtMatrix_apply_22, loveRawY_apply_21, inertiaInvSqrtMatrix_apply_11]
    field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.ρ * M.j * M.τ_c ^ 2 * M.μ_e)]; ring
  · simp

/-- Exact inertia congruence `𝒵 = Î^{-1/2} Z Î^{-1/2}`. -/
theorem loveMatrixZ_eq_congruence {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) (k : ℝ) :
    loveMatrixZ M k = inertiaInvSqrtMatrix M * loveRawZ M k * inertiaInvSqrtMatrix M := by
  have hcross := inv_sqrt_rho_mul_inv_sqrt_J hI hμ
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hρ0 : M.ρ ≠ 0 := hρ.ne'
  have hμ0 : M.μ_e ≠ 0 := hμ.ne'
  have hJ0 : M.ρ * M.j * M.μ_e * M.τ_c ^ 2 ≠ 0 := by positivity
  ext i j; rw [inertia_inv_sqrt_diag_mul]; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, loveMatrixZ_apply_00, inertiaInvSqrtMatrix_apply_00,
      loveRawZ_apply_00]; field_simp [hρ0]; rw [Real.sq_sqrt hρ.le]
  · simp
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, loveMatrixZ_apply_02,
      inertiaInvSqrtMatrix_apply_00, loveRawZ_apply_02, inertiaInvSqrtMatrix_apply_22]
    calc 2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e))
        = 2 * k * M.μ_c * ((√M.ρ)⁻¹ * (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹) := by
          rw [div_eq_mul_inv, hcross]
      _ = (√M.ρ)⁻¹ * (2 * k * M.μ_c) * (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ := by ring
  · simp
  · simp only [Fin.mk_one, Fin.isValue, loveMatrixZ_apply_11, inertiaInvSqrtMatrix_apply_11,
      loveRawZ_apply_11]; field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.μ_e * M.ρ * M.j * M.τ_c ^ 2)]; ring
  · simp
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, loveMatrixZ_apply_20,
      inertiaInvSqrtMatrix_apply_22, loveRawZ_apply_20, inertiaInvSqrtMatrix_apply_00]
    calc 2 * k * M.μ_c / (M.ρ * M.τ_c * √(M.j * M.μ_e))
        = 2 * k * M.μ_c * ((√M.ρ)⁻¹ * (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹) := by
          rw [div_eq_mul_inv, hcross]
      _ = (√(M.ρ * M.j * M.μ_e * M.τ_c ^ 2))⁻¹ * (2 * k * M.μ_c) * (√M.ρ)⁻¹ := by ring
  · simp
  · simp only [Fin.reduceFinMk, loveMatrixZ_apply_22, inertiaInvSqrtMatrix_apply_22,
      loveRawZ_apply_22]; field_simp [hμ0, hJ0]
    rw [Real.sq_sqrt (by positivity : 0 ≤ M.μ_e * M.ρ * M.j * M.τ_c ^ 2)]; ring

/-- For propagation along `e₁ = (1, 0, 0)`, `loveRawZ M k = acousticMatrixQ2 M ![1, 0, 0] k`. -/
theorem loveRawZ_eq_acousticMatrixQ2 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k = acousticMatrixQ2 M ![1, 0, 0] k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, loveRawZ_apply_00,
      loveRawZ_apply_01, loveRawZ_apply_02, loveRawZ_apply_10, loveRawZ_apply_11,
      loveRawZ_apply_12, loveRawZ_apply_20, loveRawZ_apply_21, loveRawZ_apply_22,
      acousticMatrixQ2_apply_00, acousticMatrixQ2_apply_01, acousticMatrixQ2_apply_02,
      acousticMatrixQ2_apply_10, acousticMatrixQ2_apply_11, acousticMatrixQ2_apply_12,
      acousticMatrixQ2_apply_20, acousticMatrixQ2_apply_21, acousticMatrixQ2_apply_22,
      cons_val_zero, cons_val_one] <;> ring

/-- For propagation along `e₁ = (1, 0, 0)`,
`loveMatrixZ M k = acousticMatrixTildeQ2 M ![1, 0, 0] k`. -/
theorem loveMatrixZ_eq_acousticMatrixTildeQ2 {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) (k : ℝ) :
    loveMatrixZ M k = acousticMatrixTildeQ2 M ![1, 0, 0] k := by
  rw [loveMatrixZ_eq_congruence hI hμ k, loveRawZ_eq_acousticMatrixQ2]
  ext i j; rw [acousticMatrixTildeQ2_apply, inertia_inv_sqrt_diag_mul]

/-! ### Section 4 (Eqs. (4.1), (4.3), (4.7)): Depth ODE Systems & Love Ansatz -/

/-- Unrescaled second-order complex depth ODE system and surface boundary condition. -/
@[nolint defsWithUnderscore]
def SatisfiesRawDepthSystem (M : CosseratMaterial) (k v : ℝ)
    (z : ℝ → (Fin 3 → ℂ)) : Prop :=
  (∀ x₂ : ℝ, 0 ≤ x₂ →
    ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv z) x₂ +
      ((Complex.I / k) • (loveRawY M k + (loveRawY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
        deriv z x₂ -
      ((loveRawZ M k).map (algebraMap ℝ ℂ)) *ᵥ z x₂ +
      ((k ^ 2 * v ^ 2 : ℂ) • (inertiaMatrixHat M).map (algebraMap ℝ ℂ)) *ᵥ z x₂ = 0) ∧
  ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv z 0 +
    ((Complex.I / k) • (loveRawY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ z 0 = 0

theorem satisfiesRawDepthSystem_def (M : CosseratMaterial) (k v : ℝ) (z : ℝ → (Fin 3 → ℂ)) :
    SatisfiesRawDepthSystem M k v z =
      ((∀ x₂ : ℝ, 0 ≤ x₂ →
        ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv z) x₂ +
          ((Complex.I / k) • (loveRawY M k + (loveRawY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
            deriv z x₂ -
          ((loveRawZ M k).map (algebraMap ℝ ℂ)) *ᵥ z x₂ +
          ((k ^ 2 * v ^ 2 : ℂ) • (inertiaMatrixHat M).map (algebraMap ℝ ℂ)) *ᵥ z x₂ = 0) ∧
      ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv z 0 +
        ((Complex.I / k) • (loveRawY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ z 0 = 0) := by rfl

@[simp, grind =] theorem satisfiesRawDepthSystem_iff (M : CosseratMaterial) (k v : ℝ)
    (z : ℝ → (Fin 3 → ℂ)) :
    SatisfiesRawDepthSystem M k v z ↔
      ((∀ x₂ : ℝ, 0 ≤ x₂ →
        ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv z) x₂ +
          ((Complex.I / k) • (loveRawY M k + (loveRawY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
            deriv z x₂ -
          ((loveRawZ M k).map (algebraMap ℝ ℂ)) *ᵥ z x₂ +
          ((k ^ 2 * v ^ 2 : ℂ) • (inertiaMatrixHat M).map (algebraMap ℝ ℂ)) *ᵥ z x₂ = 0) ∧
      ((1 / k ^ 2 : ℂ) • (loveRawX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv z 0 +
        ((Complex.I / k) • (loveRawY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ z 0 = 0) := by rfl

/-- Inertia-normalized second-order complex depth ODE system and surface boundary condition. -/
@[nolint defsWithUnderscore]
def SatisfiesRescaledDepthSystem (M : CosseratMaterial) (k v : ℝ)
    (y : ℝ → (Fin 3 → ℂ)) : Prop :=
  (∀ x₂ : ℝ, 0 ≤ x₂ →
    ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv y) x₂ +
      ((Complex.I / k) • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
        deriv y x₂ -
      ((loveMatrixZ M k).map (algebraMap ℝ ℂ)) *ᵥ y x₂ +
      ((k ^ 2 * v ^ 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ y x₂ = 0) ∧
  ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv y 0 +
    ((Complex.I / k) • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ y 0 = 0

theorem satisfiesRescaledDepthSystem_def (M : CosseratMaterial) (k v : ℝ) (y : ℝ → (Fin 3 → ℂ)) :
    SatisfiesRescaledDepthSystem M k v y =
      ((∀ x₂ : ℝ, 0 ≤ x₂ →
        ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv y) x₂ +
          ((Complex.I / k) • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
            deriv y x₂ -
          ((loveMatrixZ M k).map (algebraMap ℝ ℂ)) *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ y x₂ = 0) ∧
      ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv y 0 +
        ((Complex.I / k) • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ y 0 = 0) := by rfl

@[simp, grind =] theorem satisfiesRescaledDepthSystem_iff (M : CosseratMaterial) (k v : ℝ)
    (y : ℝ → (Fin 3 → ℂ)) :
    SatisfiesRescaledDepthSystem M k v y ↔
      ((∀ x₂ : ℝ, 0 ≤ x₂ →
        ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv (deriv y) x₂ +
          ((Complex.I / k) • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ)) *ᵥ
            deriv y x₂ -
          ((loveMatrixZ M k).map (algebraMap ℝ ℂ)) *ᵥ y x₂ +
          ((k ^ 2 * v ^ 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ y x₂ = 0) ∧
      ((1 / k ^ 2 : ℂ) • (loveMatrixX M k).map (algebraMap ℝ ℂ)) *ᵥ deriv y 0 +
        ((Complex.I / k) • (loveMatrixY M k)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ y 0 = 0) := by rfl

private noncomputable def mulVecRCLM (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) where
  toFun v := A *ᵥ v
  map_add' u v := Matrix.mulVec_add A u v
  map_smul' c v := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  cont := by
    rw [continuous_pi_iff]; intro i
    simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma deriv_mulVecRCLM (A : Matrix (Fin 3) (Fin 3) ℂ) {f : ℝ → (Fin 3 → ℂ)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) : deriv (fun s ↦ A *ᵥ f s) x = A *ᵥ deriv f x :=
  ((mulVecRCLM A).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

private lemma differentiableAt_mulVecRCLM (A : Matrix (Fin 3) (Fin 3) ℂ) {f : ℝ → (Fin 3 → ℂ)}
    {x : ℝ} (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun s ↦ A *ᵥ f s) x :=
  ((mulVecRCLM A).hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).differentiableAt

private lemma deriv_pi_complex {z : ℝ → (Fin 3 → ℂ)} {x₂ : ℝ} (hz : DifferentiableAt ℝ z x₂)
    (i : Fin 3) : deriv z x₂ i = deriv (fun s ↦ z s i) x₂ :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).hasFDerivAt.comp_hasDerivAt
    x₂ hz.hasDerivAt).deriv).symm

private lemma differentiableAt_deriv_of_contDiffAt2 {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {z : ℝ → F} {x : ℝ} (hz : ContDiffAt ℝ 2 z x) :
    DifferentiableAt ℝ (deriv z) x := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt (n := 1).mp hz
  have hev : deriv z =ᶠ[nhds x] fun y ↦ f' y 1 :=
    Filter.eventuallyEq_of_mem hu fun y hy ↦ (hff' y hy).hasDerivAt.deriv
  exact ((hf'.differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq hev

/-- Equivalence between the inertia-normalized system for `y = Î^{1/2} z` and the unrescaled
system for `z` for `C²` depth profiles. -/
theorem rescaledDepthSystem_iff_rawDepthSystem {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) (k v : ℝ) {z : ℝ → (Fin 3 → ℂ)} (hz : ∀ x₂ : ℝ, ContDiffAt ℝ 2 z x₂) :
    SatisfiesRescaledDepthSystem M k v
        (fun x₂ ↦ (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *ᵥ z x₂) ↔
      SatisfiesRawDepthSystem M k v z := by
  set S : Matrix (Fin 3) (Fin 3) ℂ := (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ)
  set Sinv : Matrix (Fin 3) (Fin 3) ℂ := (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ)
  have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hS_Sinv : S * Sinv = 1 := by
    change (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) *
      (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) = 1
    rw [← hmap_mul, inertiaSqrtMatrix_mul_invSqrt hI hμ]
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hSinv_S : Sinv * S = 1 := by
    change (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *
      (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ) = 1
    rw [← hmap_mul, inertiaInvSqrtMatrix_mul_sqrt hI hμ]
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hSinv_Ihat : Sinv * (inertiaMatrixHat M).map (algebraMap ℝ ℂ) = S := by
    change (inertiaInvSqrtMatrix M).map (algebraMap ℝ ℂ) *
      (inertiaMatrixHat M).map (algebraMap ℝ ℂ) = (inertiaSqrtMatrix M).map (algebraMap ℝ ℂ)
    rw [← inertiaSqrtMatrix_mul_self hI hμ, hmap_mul, ← Matrix.mul_assoc, ← hmap_mul,
      inertiaInvSqrtMatrix_mul_sqrt hI hμ]
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ) = 1 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [h1, Matrix.one_mul]
  have hS_inj : ∀ w : Fin 3 → ℂ, Sinv *ᵥ w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h ↦ by
      have h1 : S *ᵥ (Sinv *ᵥ w) = 0 := by rw [h, mulVec_zero]
      rwa [mulVec_mulVec, hS_Sinv, one_mulVec] at h1, fun h ↦ by rw [h, mulVec_zero]⟩
  have hz₁ : ∀ x₂ : ℝ, DifferentiableAt ℝ z x₂ := fun x₂ ↦
    (hz x₂).differentiableAt (by norm_num)
  have hz₂ : ∀ x₂ : ℝ, DifferentiableAt ℝ (deriv z) x₂ := fun x₂ ↦
    differentiableAt_deriv_of_contDiffAt2 (hz x₂)
  have hy₁ : ∀ x₂ : ℝ, deriv (fun s ↦ S *ᵥ z s) x₂ = S *ᵥ deriv z x₂ := fun x₂ ↦
    deriv_mulVecRCLM S (hz₁ x₂)
  have hy₂ : ∀ x₂ : ℝ, deriv (deriv (fun s ↦ S *ᵥ z s)) x₂ = S *ᵥ deriv (deriv z) x₂ := by
    intro x₂
    have hfun : deriv (fun s ↦ S *ᵥ z s) = fun s ↦ S *ᵥ deriv z s := funext hy₁
    rw [hfun]; exact deriv_mulVecRCLM S (hz₂ x₂)
  have hcong : ∀ (Araw Ares : Matrix (Fin 3) (Fin 3) ℝ),
      Ares = inertiaInvSqrtMatrix M * Araw * inertiaInvSqrtMatrix M →
      ∀ w : Fin 3 → ℂ, Ares.map (algebraMap ℝ ℂ) *ᵥ (S *ᵥ w) =
        Sinv *ᵥ (Araw.map (algebraMap ℝ ℂ) *ᵥ w) := by
    intro Araw Ares hA w
    have hM : Ares.map (algebraMap ℝ ℂ) = Sinv * Araw.map (algebraMap ℝ ℂ) * Sinv := by
      rw [hA, hmap_mul, hmap_mul]
    rw [hM, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hSinv_S, Matrix.mul_one,
      ← mulVec_mulVec]
  have hX := hcong (loveRawX M k) (loveMatrixX M k) (loveMatrixX_eq_congruence hI hμ k)
  have hY_sym : loveMatrixY M k + (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M * (loveRawY M k + (loveRawY M k)ᵀ) * inertiaInvSqrtMatrix M := by
    rw [loveMatrixY_eq_congruence hI hμ k, transpose_mul, transpose_mul,
      (isSymm_inertiaInvSqrtMatrix M).eq, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
      Matrix.mul_assoc]
  have hY := hcong (loveRawY M k + (loveRawY M k)ᵀ) (loveMatrixY M k + (loveMatrixY M k)ᵀ) hY_sym
  have hYt_eq : (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M * (loveRawY M k)ᵀ * inertiaInvSqrtMatrix M := by
    rw [loveMatrixY_eq_congruence hI hμ k, transpose_mul, transpose_mul,
      (isSymm_inertiaInvSqrtMatrix M).eq, Matrix.mul_assoc]
  have hYt := hcong (loveRawY M k)ᵀ (loveMatrixY M k)ᵀ hYt_eq
  have hZ := hcong (loveRawZ M k) (loveMatrixZ M k) (loveMatrixZ_eq_congruence hI hμ k)
  have hI_term : ∀ w : Fin 3 → ℂ,
      (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ (S *ᵥ w) =
        Sinv *ᵥ ((inertiaMatrixHat M).map (algebraMap ℝ ℂ) *ᵥ w) := by
    intro w; rw [one_mulVec, mulVec_mulVec, hSinv_Ihat]
  rw [satisfiesRescaledDepthSystem_iff, satisfiesRawDepthSystem_iff]
  refine and_congr (forall₂_congr fun x₂ _ ↦ ?_) ?_
  · simp only [hy₂ x₂, hy₁ x₂, smul_mulVec, hX, hY, hZ, hI_term, ← mulVec_smul, ← mulVec_add,
      ← mulVec_sub, hS_inj]
  · simp only [hy₁ 0, smul_mulVec, hX, hYt, ← mulVec_smul, ← mulVec_add, hS_inj]

/-- Real Love-wave displacement `u₃(x₁, x₂, t) = Re(i z₃(x₂) exp(i k (x₁ - v t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def loveAnsatzU3 (k v : ℝ) (z : ℝ → (Fin 3 → ℂ)) (x₁ x₂ t : ℝ) : ℝ :=
  (Complex.I * z x₂ 0 * Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

/-- Real Love-wave microrotation `ϑ₁(x₁, x₂, t) = Re(z₁(x₂) exp(i k (x₁ - v t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def loveAnsatzTheta1 (k v : ℝ) (z : ℝ → (Fin 3 → ℂ)) (x₁ x₂ t : ℝ) : ℝ :=
  (z x₂ 1 * Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

/-- Real Love-wave microrotation `ϑ₂(x₁, x₂, t) = Re(z₂(x₂) exp(i k (x₁ - v t)))`. -/
@[nolint defsWithUnderscore]
noncomputable def loveAnsatzTheta2 (k v : ℝ) (z : ℝ → (Fin 3 → ℂ)) (x₁ x₂ t : ℝ) : ℝ :=
  (z x₂ 2 * Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))).re

private noncomputable def lovePhase (k v x₁ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ)))

private lemma lovePhase_eq (k v x₁ t : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (t : ℂ))) = lovePhase k v x₁ t := rfl

private lemma real_mul_re (a : ℝ) (w : ℂ) : a * w.re = ((a : ℂ) * w).re := by simp

private lemma deriv_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    deriv (fun s ↦ (f s).re) x = f'.re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).deriv

private lemma hasDerivAt_lovePhase_x1 (k v x₁ t : ℝ) :
    HasDerivAt (fun s ↦ lovePhase k v s t) ((Complex.I * (k : ℂ)) * lovePhase k v x₁ t) x₁ := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * ((s : ℂ) - (v : ℂ) * (t : ℂ)))
      (Complex.I * (k : ℂ)) x₁ := by
    have h1 := (((hasDerivAt_id' x₁).ofReal_comp.sub_const
      ((v : ℂ) * (t : ℂ))).const_mul (Complex.I * (k : ℂ)))
    simpa [mul_one] using h1
  have hexp := harg.cexp
  dsimp [Function.comp_def, lovePhase] at hexp ⊢
  convert hexp using 1; ring

private lemma hasDerivAt_lovePhase_t (k v x₁ t : ℝ) :
    HasDerivAt (fun τ ↦ lovePhase k v x₁ τ)
      ((-Complex.I * (k : ℂ) * (v : ℂ)) * lovePhase k v x₁ t) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ Complex.I * (k : ℂ) * ((x₁ : ℂ) - (v : ℂ) * (τ : ℂ)))
      (-Complex.I * (k : ℂ) * (v : ℂ)) t := by
    have h1 := (((hasDerivAt_id' t).ofReal_comp.const_mul (v : ℂ)).const_sub
      (x₁ : ℂ)).const_mul (Complex.I * (k : ℂ))
    convert h1 using 1; push_cast; ring
  have hexp := harg.cexp
  dsimp [Function.comp_def, lovePhase] at hexp ⊢
  convert hexp using 1; ring

private lemma deriv_re_mul_lovePhase_x1 (c : ℂ) (k v x₁ t : ℝ) :
    deriv (fun s ↦ (c * lovePhase k v s t).re) x₁ =
      ((Complex.I * (k : ℂ) * c) * lovePhase k v x₁ t).re := by
  have hd := (hasDerivAt_lovePhase_x1 k v x₁ t).const_mul c
  rw [deriv_re_of_hasDerivAt hd]; congr 1; ring

private lemma deriv_re_mul_lovePhase_t (c : ℂ) (k v x₁ t : ℝ) :
    deriv (fun τ ↦ (c * lovePhase k v x₁ τ).re) t =
      ((-Complex.I * (k : ℂ) * (v : ℂ) * c) * lovePhase k v x₁ t).re := by
  have hd := (hasDerivAt_lovePhase_t k v x₁ t).const_mul c
  rw [deriv_re_of_hasDerivAt hd]; congr 1; ring

private lemma deriv2_re_mul_lovePhase_x1 (c : ℂ) (k v x₁ t : ℝ) :
    deriv (deriv (fun s ↦ (c * lovePhase k v s t).re)) x₁ =
      ((-(k : ℂ) ^ 2 * c) * lovePhase k v x₁ t).re := by
  have hfun : deriv (fun s ↦ (c * lovePhase k v s t).re) =
      fun s ↦ ((Complex.I * (k : ℂ) * c) * lovePhase k v s t).re :=
    funext fun s ↦ deriv_re_mul_lovePhase_x1 c k v s t
  rw [hfun, deriv_re_mul_lovePhase_x1]
  congr 1; calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * c) * lovePhase k v x₁ t =
      ((Complex.I * Complex.I) * (k : ℂ) ^ 2 * c) * lovePhase k v x₁ t := by ring
    _ = (-(k : ℂ) ^ 2 * c) * lovePhase k v x₁ t := by rw [Complex.I_mul_I]; ring

private lemma deriv2_re_mul_lovePhase_t (c : ℂ) (k v x₁ t : ℝ) :
    deriv (deriv (fun τ ↦ (c * lovePhase k v x₁ τ).re)) t =
      ((-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * lovePhase k v x₁ t).re := by
  have hfun : deriv (fun τ ↦ (c * lovePhase k v x₁ τ).re) =
      fun τ ↦ ((-Complex.I * (k : ℂ) * (v : ℂ) * c) * lovePhase k v x₁ τ).re :=
    funext fun τ ↦ deriv_re_mul_lovePhase_t c k v x₁ τ
  rw [hfun, deriv_re_mul_lovePhase_t]
  congr 1
  calc (-Complex.I * (k : ℂ) * (v : ℂ) * (-Complex.I * (k : ℂ) * (v : ℂ) * c)) *
        lovePhase k v x₁ t
      = ((Complex.I * Complex.I) * (k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * lovePhase k v x₁ t := by ring
    _ = (-(k : ℂ) ^ 2 * (v : ℂ) ^ 2 * c) * lovePhase k v x₁ t := by rw [Complex.I_mul_I]; ring

private lemma deriv_re_comp_mul_const {g : ℝ → ℂ} {x₂ : ℝ} (hg : DifferentiableAt ℝ g x₂)
    (c : ℂ) : deriv (fun s ↦ (g s * c).re) x₂ = (deriv g x₂ * c).re :=
  deriv_re_of_hasDerivAt (hg.hasDerivAt.mul_const c)

private lemma deriv2_re_comp_mul_const {g : ℝ → ℂ} (hg₁ : ∀ s : ℝ, DifferentiableAt ℝ g s)
    {x₂ : ℝ} (hg₂ : DifferentiableAt ℝ (deriv g) x₂) (c : ℂ) :
    deriv (deriv (fun s ↦ (g s * c).re)) x₂ = (deriv (deriv g) x₂ * c).re := by
  have hfun : deriv (fun s ↦ (g s * c).re) = fun s ↦ (deriv g s * c).re :=
    funext fun s ↦ deriv_re_comp_mul_const (hg₁ s) c
  rw [hfun, deriv_re_comp_mul_const hg₂ c]

/-- If `z : ℝ → (Fin 3 → ℂ)` is `C²` and solves `SatisfiesRawDepthSystem M k v z` (`k ≠ 0`),
then the Love-wave ansatz `(loveAnsatzU3, loveAnsatzTheta1, loveAnsatzTheta2)` satisfies both
`SatisfiesLovePDE` and `SatisfiesLoveBC`. -/
theorem satisfiesLovePDE_and_BC_of_rawDepthSystem {M : CosseratMaterial} {k v : ℝ} (hk : k ≠ 0)
    {z : ℝ → (Fin 3 → ℂ)} (hz : ∀ x₂ : ℝ, ContDiffAt ℝ 2 z x₂)
    (hode : SatisfiesRawDepthSystem M k v z) :
    SatisfiesLovePDE M (loveAnsatzU3 k v z) (loveAnsatzTheta1 k v z) (loveAnsatzTheta2 k v z) ∧
      SatisfiesLoveBC M (loveAnsatzU3 k v z) (loveAnsatzTheta1 k v z)
        (loveAnsatzTheta2 k v z) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hz₁ : ∀ x₂ : ℝ, DifferentiableAt ℝ z x₂ := fun x₂ ↦
    (hz x₂).differentiableAt (by norm_num)
  have hz₂ : ∀ x₂ : ℝ, DifferentiableAt ℝ (deriv z) x₂ := fun x₂ ↦
    differentiableAt_deriv_of_contDiffAt2 (hz x₂)
  have hcoord₁ : ∀ (i : Fin 3) (x₂ : ℝ), DifferentiableAt ℝ (fun s ↦ z s i) x₂ := fun i x₂ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
      i).hasFDerivAt.comp_hasDerivAt x₂ (hz₁ x₂).hasDerivAt).differentiableAt
  have hcoord₂ : ∀ (i : Fin 3) (x₂ : ℝ),
      DifferentiableAt ℝ (deriv (fun s ↦ z s i)) x₂ := by
    intro i x₂
    have hfun : deriv (fun s ↦ z s i) = fun s ↦ deriv z s i :=
      funext fun s ↦ (deriv_pi_complex (hz₁ s) i).symm
    rw [hfun]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ)
      i).hasFDerivAt.comp_hasDerivAt x₂ (hz₂ x₂).hasDerivAt).differentiableAt
  have hIz₁ : ∀ x₂ : ℝ, DifferentiableAt ℝ (fun s ↦ Complex.I * z s 0) x₂ := fun x₂ ↦
    (hcoord₁ 0 x₂).const_mul Complex.I
  have hIz₂ : ∀ x₂ : ℝ, DifferentiableAt ℝ (deriv (fun s ↦ Complex.I * z s 0)) x₂ := by
    intro x₂
    have hfun : deriv (fun s ↦ Complex.I * z s 0) = fun s ↦ Complex.I * deriv (fun r ↦ z r 0) s :=
      funext fun s ↦ deriv_const_mul Complex.I (hcoord₁ 0 s)
    rw [hfun]; exact (hcoord₂ 0 x₂).const_mul Complex.I
  have hderiv_Iz : ∀ x₂ : ℝ,
      deriv (fun s ↦ Complex.I * z s 0) x₂ = Complex.I * deriv z x₂ 0 := fun x₂ ↦ by
    rw [deriv_const_mul Complex.I (hcoord₁ 0 x₂), deriv_pi_complex (hz₁ x₂) 0]
  have hderiv2_coord : ∀ (i : Fin 3) (x₂ : ℝ),
      deriv (deriv (fun s ↦ z s i)) x₂ = deriv (deriv z) x₂ i := by
    intro i x₂
    have hfun : deriv (fun s ↦ z s i) = fun s ↦ deriv z s i :=
      funext fun s ↦ (deriv_pi_complex (hz₁ s) i).symm
    rw [hfun]; exact (deriv_pi_complex (hz₂ x₂) i).symm
  have hderiv2_Iz : ∀ x₂ : ℝ,
      deriv (deriv (fun s ↦ Complex.I * z s 0)) x₂ = Complex.I * deriv (deriv z) x₂ 0 := by
    intro x₂
    have hfun : deriv (fun s ↦ Complex.I * z s 0) = fun s ↦ Complex.I * deriv (fun r ↦ z r 0) s :=
      funext fun s ↦ deriv_const_mul Complex.I (hcoord₁ 0 s)
    rw [hfun, deriv_const_mul Complex.I (hcoord₂ 0 x₂), hderiv2_coord 0 x₂]
  have hmix : ∀ (i : Fin 3) (x₁ x₂ t : ℝ),
      deriv (fun s₁ ↦ deriv (fun s₂ ↦ (z s₂ i * lovePhase k v s₁ t).re) x₂) x₁ =
        ((Complex.I * (k : ℂ) * deriv z x₂ i) * lovePhase k v x₁ t).re := by
    intro i x₁ x₂ t
    have hfun : (fun s₁ ↦ deriv (fun s₂ ↦ (z s₂ i * lovePhase k v s₁ t).re) x₂) =
        fun s₁ ↦ (deriv z x₂ i * lovePhase k v s₁ t).re := by
      ext s₁; rw [deriv_re_comp_mul_const (hcoord₁ i x₂), deriv_pi_complex (hz₁ x₂) i]
    rw [hfun, deriv_re_mul_lovePhase_x1]
  have hre_sub_zero : ∀ {a b : ℂ}, a - b = 0 → a.re = b.re := fun h ↦
    sub_eq_zero.mp (by rw [← Complex.sub_re, h, Complex.zero_re])
  refine ⟨?_, ?_⟩
  · rw [satisfiesLovePDE_iff]
    intro x₁ x₂ t hx₂
    have hrow0 := congrFun (hode.1 x₂ hx₂) 0
    have hrow1 := congrFun (hode.1 x₂ hx₂) 1
    have hrow2 := congrFun (hode.1 x₂ hx₂) 2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, smul_mulVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.map_apply, Complex.coe_algebraMap, Matrix.add_apply,
      transpose_apply, loveRawX_apply_00, loveRawX_apply_11, loveRawX_apply_22,
      loveRawX_apply_of_ne, loveRawY_apply_00, loveRawY_apply_01, loveRawY_apply_02,
      loveRawY_apply_10, loveRawY_apply_11, loveRawY_apply_12, loveRawY_apply_20,
      loveRawY_apply_21, loveRawY_apply_22, loveRawZ_apply_00, loveRawZ_apply_01,
      loveRawZ_apply_02, loveRawZ_apply_10, loveRawZ_apply_11, loveRawZ_apply_12,
      loveRawZ_apply_20, loveRawZ_apply_21, loveRawZ_apply_22, inertiaMatrixHat_apply_00,
      inertiaMatrixHat_apply_11, inertiaMatrixHat_apply_22, inertiaMatrixHat_apply_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Pi.smul_apply, smul_eq_mul] at hrow0 hrow1 hrow2
    push_cast at hrow0 hrow1 hrow2
    simp only [zero_mul, add_zero, zero_add] at hrow0 hrow1 hrow2
    dsimp only [loveAnsatzU3, loveAnsatzTheta1, loveAnsatzTheta2]
    simp only [lovePhase_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv2_re_mul_lovePhase_t, deriv2_re_mul_lovePhase_x1,
        deriv2_re_comp_mul_const hIz₁ (hIz₂ x₂), hderiv2_Iz, deriv_re_mul_lovePhase_x1,
        deriv_re_comp_mul_const (hcoord₁ 1 x₂), ← deriv_pi_complex (hz₁ x₂) 1]
      simp only [real_mul_re, ← Complex.add_re, ← Complex.sub_re]
      push_cast
      refine hre_sub_zero ?_
      have hmul := mul_eq_zero_of_right (-Complex.I * lovePhase k v x₁ t) hrow0
      rw [← hmul]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
    · rw [deriv2_re_mul_lovePhase_t, deriv2_re_mul_lovePhase_x1,
        deriv2_re_comp_mul_const (hcoord₁ 1) (hcoord₂ 1 x₂), hderiv2_coord 1, hmix 2,
        deriv_re_comp_mul_const (hIz₁ x₂), hderiv_Iz]
      simp only [real_mul_re, ← Complex.add_re, ← Complex.sub_re]
      push_cast
      refine hre_sub_zero ?_
      have hmul := mul_eq_zero_of_right (-lovePhase k v x₁ t) hrow1
      rw [← hmul]; field_simp [hkC]; ring
    · rw [deriv2_re_mul_lovePhase_t, deriv2_re_mul_lovePhase_x1,
        deriv2_re_comp_mul_const (hcoord₁ 2) (hcoord₂ 2 x₂), hderiv2_coord 2, hmix 1,
        deriv_re_mul_lovePhase_x1]
      simp only [real_mul_re, ← Complex.add_re, ← Complex.sub_re]
      push_cast
      refine hre_sub_zero ?_
      have hmul := mul_eq_zero_of_right (-lovePhase k v x₁ t) hrow2
      rw [← hmul]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
  · rw [satisfiesLoveBC_iff]
    intro x₁ t
    have hbc0 := congrFun hode.2 0
    have hbc1 := congrFun hode.2 1
    have hbc2 := congrFun hode.2 2
    simp only [Pi.add_apply, Pi.zero_apply, smul_mulVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.map_apply, Complex.coe_algebraMap,
      loveRawX_apply_00, loveRawX_apply_11, loveRawX_apply_22, loveRawX_apply_of_ne,
      loveRawY_apply_00, loveRawY_apply_01, loveRawY_apply_02, loveRawY_apply_10,
      loveRawY_apply_11, loveRawY_apply_12, loveRawY_apply_20, loveRawY_apply_21,
      loveRawY_apply_22, transpose_apply, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.smul_apply,
      smul_eq_mul] at hbc0 hbc1 hbc2
    push_cast at hbc0 hbc1 hbc2
    simp only [zero_mul, add_zero, zero_add] at hbc0 hbc1 hbc2
    dsimp only [loveAnsatzU3, loveAnsatzTheta1, loveAnsatzTheta2]
    simp only [lovePhase_eq]
    rw [deriv_re_comp_mul_const (hIz₁ 0), hderiv_Iz,
      deriv_re_comp_mul_const (hcoord₁ 1 0), ← deriv_pi_complex (hz₁ 0) 1,
      deriv_re_comp_mul_const (hcoord₁ 2 0), ← deriv_pi_complex (hz₁ 0) 2,
      deriv_re_mul_lovePhase_x1, deriv_re_mul_lovePhase_x1]
    simp only [real_mul_re, ← Complex.add_re]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · have hmul := mul_eq_zero_of_right (Complex.I * lovePhase k v x₁ t) hbc0
      have heq : ((M.μ_e : ℂ) + (M.μ_c : ℂ)) * (Complex.I * deriv z 0 0 * lovePhase k v x₁ t) +
          2 * (M.μ_c : ℂ) * (z 0 1 * lovePhase k v x₁ t) = 0 := by
        rw [← hmul]; field_simp [hkC]; ring_nf; rw [Complex.I_sq]; ring
      rw [heq, Complex.zero_re]
    · have hmul := mul_eq_zero_of_right (lovePhase k v x₁ t) hbc1
      have heq : (M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * ((M.α₁ : ℂ) + (M.α₂ : ℂ)) *
          (deriv z 0 1 * lovePhase k v x₁ t) +
          (M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * ((M.α₁ : ℂ) - (M.α₂ : ℂ)) *
            (Complex.I * (k : ℂ) * z 0 2 * lovePhase k v x₁ t) = 0 := by
        rw [← hmul]; field_simp [hkC]
      rw [heq, Complex.zero_re]
    · have hmul := mul_eq_zero_of_right (lovePhase k v x₁ t) hbc2
      have heq : (M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * (M.α₃ : ℂ) *
          (Complex.I * (k : ℂ) * z 0 1 * lovePhase k v x₁ t) +
          (M.μ_e : ℂ) * (M.L_c : ℂ) ^ 2 * (2 * (M.α₁ : ℂ) + (M.α₃ : ℂ)) *
            (deriv z 0 2 * lovePhase k v x₁ t) = 0 := by
        rw [← hmul]; field_simp [hkC]; ring
      rw [heq, Complex.zero_re]

/-! ### Lemma 4.1: Symmetry & Positive Definiteness of `𝒳` and `𝒵` -/

/-- Second principal minor formula for `loveRawX M k`. -/
theorem loveRawX_minor2 (M : CosseratMaterial) (k : ℝ) :
    loveRawX M k 0 0 * loveRawX M k 1 1 - loveRawX M k 0 1 * loveRawX M k 1 0 =
      k ^ 4 * M.μ_e * M.L_c ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) := by
  rw [loveRawX_apply_00, loveRawX_apply_11, loveRawX_apply_of_ne M k (by decide), zero_mul]; ring

/-- Determinant formula for `loveRawX M k`. -/
theorem loveRawX_det (M : CosseratMaterial) (k : ℝ) :
    (loveRawX M k).det =
      k ^ 6 * M.μ_e ^ 2 * M.L_c ^ 4 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) * (2 * M.α₁ + M.α₃) := by
  simp only [loveRawX_def M, Matrix.det_diagonal, Fin.prod_univ_three, Fin.isValue, cons_val_zero,
    cons_val_one, cons_val]; ring

/-- Second principal minor formula for `loveRawZ M k`. -/
theorem loveRawZ_minor2 (M : CosseratMaterial) (k : ℝ) :
    loveRawZ M k 0 0 * loveRawZ M k 1 1 - loveRawZ M k 0 1 * loveRawZ M k 1 0 =
      k ^ 2 * (M.μ_e + M.μ_c) * (M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) := by
  rw [loveRawZ_apply_00 M, loveRawZ_apply_11 M, loveRawZ_apply_01 M, zero_mul, sub_zero]

/-- Determinant formula for `loveRawZ M k`. -/
theorem loveRawZ_det (M : CosseratMaterial) (k : ℝ) :
    (loveRawZ M k).det =
      M.μ_e * k ^ 2 * (M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) + 4 * M.μ_c) *
        (M.L_c ^ 2 * k ^ 2 * (M.μ_e + M.μ_c) * (M.α₁ + M.α₂) + 4 * M.μ_c) := by
  simp only [Matrix.det_fin_three, loveRawZ_apply_00 M, loveRawZ_apply_01 M, loveRawZ_apply_02 M,
    loveRawZ_apply_10 M, loveRawZ_apply_11 M, loveRawZ_apply_12 M, loveRawZ_apply_20 M,
    loveRawZ_apply_21 M, loveRawZ_apply_22 M]; ring

private lemma posDef_congruence_of_isSymm_isUnit {A P : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) (hP : P.IsSymm) (hPu : IsUnit P) : (P * A * P).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by rw [IsSymm, transpose_mul, transpose_mul, hP.eq,
      (isHermitian_iff_isSymm.mp hA.isHermitian).eq, Matrix.mul_assoc]))
    fun x hx ↦ ?_
  have hPx_ne : P *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have hinv : P⁻¹ *ᵥ (P *ᵥ x) = 0 := by rw [h0, mulVec_zero]
    rwa [mulVec_mulVec, nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hPu),
      one_mulVec] at hinv)
  have hquad : x ⬝ᵥ (P * A * P) *ᵥ x = (P *ᵥ x) ⬝ᵥ A *ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hP.eq]
  simpa only [star_trivial, hquad] using hA.dotProduct_mulVec_pos hPx_ne

private lemma isUnit_inertiaInvSqrtMatrix {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμ : 0 < M.μ_e) : IsUnit (inertiaInvSqrtMatrix M) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hρs : √M.ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hJs : √(M.ρ * M.j * M.μ_e * M.τ_c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [Matrix.isUnit_iff_isUnit_det, inertiaInvSqrtMatrix_def, Matrix.det_diagonal,
    Fin.prod_univ_three, isUnit_iff_ne_zero]
  simp [hρs, hJs]

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `loveRawX M k` is symmetric
positive definite. -/
theorem lemma_loveRawX_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) : (loveRawX M k).PosDef := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨_, _, hL, _⟩
  rcases (CosseratMaterial.hasWaveConditions_iff M).mp hW with ⟨hμe, hμc, hα₁₂, hα₁₃⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL2 : 0 < M.L_c ^ 2 := sq_pos_of_ne_zero hL.ne'
  rw [loveRawX_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · dsimp; positivity
  · dsimp; positivity
  · dsimp; positivity

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `loveMatrixX M k` is symmetric
positive definite. -/
theorem lemma_loveMatrixX_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) : (loveMatrixX M k).PosDef := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  rw [loveMatrixX_eq_congruence hI hμe k]
  exact posDef_congruence_of_isSymm_isUnit (lemma_loveRawX_posDef hI hW hk)
    (isSymm_inertiaInvSqrtMatrix M) (isUnit_inertiaInvSqrtMatrix hI hμe)

/-- For every planar unit direction `ξ = (ξ₀, ξ₁, 0)` with `ξ₀² + ξ₁² = 1` and `k ≠ 0`,
`acousticMatrixQ2 M ξ k` is symmetric positive definite under `HasPositiveInertia` and
`HasWaveConditions`. -/
theorem acousticMatrixQ2_posDef_of_unit {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {ξ : Fin 3 → ℝ} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1) {k : ℝ} (hk : k ≠ 0) :
    (acousticMatrixQ2 M ξ k).PosDef := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨_, _, hL, _⟩
  rcases (CosseratMaterial.hasWaveConditions_iff M).mp hW with ⟨hμe, hμc, hα₁₂, hα₁₃⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL2 : 0 < M.L_c ^ 2 := sq_pos_of_ne_zero hL.ne'
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_acousticMatrixQ2 M ξ k)) fun w hw ↦ ?_
  rw [star_trivial]
  have hid : w ⬝ᵥ acousticMatrixQ2 M ξ k *ᵥ w =
      k ^ 2 * M.μ_e * w 0 ^ 2 +
      M.μ_c * (k * w 0 + 2 * (ξ 0 * w 2 - ξ 1 * w 1)) ^ 2 +
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) * (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 +
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) * (ξ 0 * w 2 - ξ 1 * w 1) ^ 2 +
      4 * M.μ_c * (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      acousticMatrixQ2_apply_00, acousticMatrixQ2_apply_01, acousticMatrixQ2_apply_02,
      acousticMatrixQ2_apply_10, acousticMatrixQ2_apply_11, acousticMatrixQ2_apply_12,
      acousticMatrixQ2_apply_20, acousticMatrixQ2_apply_21, acousticMatrixQ2_apply_22]
    linear_combination (-4 * M.μ_c * (w 1 ^ 2 + w 2 ^ 2)) * hξ
  rw [hid]
  have h1 : 0 ≤ k ^ 2 * M.μ_e * w 0 ^ 2 := by positivity
  have h2 : 0 ≤ M.μ_c * (k * w 0 + 2 * (ξ 0 * w 2 - ξ 1 * w 1)) ^ 2 := by positivity
  have h3 : 0 ≤ M.μ_e * M.L_c ^ 2 * k ^ 2 * (2 * M.α₁ + M.α₃) * (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 := by
    positivity
  have h4 : 0 ≤ M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) * (ξ 0 * w 2 - ξ 1 * w 1) ^ 2 := by
    positivity
  have h5 : 0 ≤ 4 * M.μ_c * (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 := by positivity
  by_contra! hle
  have hw0_sq : w 0 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : k ^ 2 * M.μ_e * w 0 ^ 2 = 0)).resolve_left (by positivity)
  have hw0 : w 0 = 0 := sq_eq_zero_iff.mp hw0_sq
  have hcross_sq : (ξ 0 * w 2 - ξ 1 * w 1) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith :
      M.μ_e * M.L_c ^ 2 * k ^ 2 * (M.α₁ + M.α₂) * (ξ 0 * w 2 - ξ 1 * w 1) ^ 2 = 0)).resolve_left
      (by positivity)
  have hdot_sq : (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : 4 * M.μ_c * (ξ 0 * w 1 + ξ 1 * w 2) ^ 2 = 0)).resolve_left
      (by positivity)
  have hcross : ξ 0 * w 2 - ξ 1 * w 1 = 0 := sq_eq_zero_iff.mp hcross_sq
  have hdot : ξ 0 * w 1 + ξ 1 * w 2 = 0 := sq_eq_zero_iff.mp hdot_sq
  have hw1 : w 1 = 0 := by
    have : (ξ 0 ^ 2 + ξ 1 ^ 2) * w 1 = 0 := by
      linear_combination ξ 0 * hdot - ξ 1 * hcross
    rwa [hξ, one_mul] at this
  have hw2 : w 2 = 0 := by
    have : (ξ 0 ^ 2 + ξ 1 ^ 2) * w 2 = 0 := by
      linear_combination ξ 1 * hdot + ξ 0 * hcross
    rwa [hξ, one_mul] at this
  exact hw (by ext i; fin_cases i <;> simp [hw0, hw1, hw2])

/-- For every planar unit direction `ξ = (ξ₀, ξ₁, 0)` with `ξ₀² + ξ₁² = 1` and `k ≠ 0`,
`acousticMatrixTildeQ2 M ξ k` is symmetric positive definite. -/
theorem acousticMatrixTildeQ2_posDef_of_unit {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {ξ : Fin 3 → ℝ} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1) {k : ℝ} (hk : k ≠ 0) :
    (acousticMatrixTildeQ2 M ξ k).PosDef := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hmat : acousticMatrixTildeQ2 M ξ k =
      inertiaInvSqrtMatrix M * acousticMatrixQ2 M ξ k * inertiaInvSqrtMatrix M := by
    ext i j; rw [acousticMatrixTildeQ2_apply, inertia_inv_sqrt_diag_mul]
  rw [hmat]
  exact posDef_congruence_of_isSymm_isUnit (acousticMatrixQ2_posDef_of_unit hI hW hξ hk)
    (isSymm_inertiaInvSqrtMatrix M) (isUnit_inertiaInvSqrtMatrix hI hμe)

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `loveRawZ M k` is symmetric
positive definite. -/
theorem lemma_loveRawZ_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) : (loveRawZ M k).PosDef := by
  rw [loveRawZ_eq_acousticMatrixQ2]; exact acousticMatrixQ2_posDef_of_unit hI hW (by norm_num) hk

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `loveMatrixZ M k` is symmetric
positive definite. -/
theorem lemma_loveMatrixZ_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) : (loveMatrixZ M k).PosDef := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  rw [loveMatrixZ_eq_acousticMatrixTildeQ2 hI hμe k]
  exact acousticMatrixTildeQ2_posDef_of_unit hI hW (by norm_num) hk

/-! ### Section 4.1: Characteristic Pencil, Definition 4.2 & Proposition 4.3
-/

/-- Characteristic quadratic pencil `r² 𝒳 + r (𝒴 + 𝒴ᵀ) + 𝒵 - k² v² 1`. -/
@[nolint defsWithUnderscore]
noncomputable def loveCharMatrix (M : CosseratMaterial) (k v : ℝ) (r : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  r ^ 2 • (loveMatrixX M k).map (algebraMap ℝ ℂ) +
    r • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ) +
    (loveMatrixZ M k).map (algebraMap ℝ ℂ) - ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • 1
theorem loveCharMatrix_def (M : CosseratMaterial) (k v : ℝ) (r : ℂ) : loveCharMatrix M k v r =
    r ^ 2 • (loveMatrixX M k).map (algebraMap ℝ ℂ) +
      r • (loveMatrixY M k + (loveMatrixY M k)ᵀ).map (algebraMap ℝ ℂ) +
      (loveMatrixZ M k).map (algebraMap ℝ ℂ) - ((k : ℂ) ^ 2 * (v : ℂ) ^ 2) • 1 := by rfl

private lemma loveCharMatrix_ofReal (M : CosseratMaterial) (k v r : ℝ) :
    loveCharMatrix M k v (r : ℂ) =
      (r ^ 2 • loveMatrixX M k + r • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
        loveMatrixZ M k - (k ^ 2 * v ^ 2) • 1).map (algebraMap ℝ ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [loveCharMatrix_def]

/-- `vHat > 0` is the limiting speed at wavenumber `k` if for all `v ≥ 0`, the characteristic
equation `det(loveCharMatrix M k v r) = 0` has no real roots `r` iff `v < vHat`. -/
@[nolint defsWithUnderscore]
def IsLimitingSpeed (M : CosseratMaterial) (k vHat : ℝ) : Prop :=
  0 < vHat ∧ ∀ v : ℝ, 0 ≤ v → ((∀ r : ℝ, (loveCharMatrix M k v (r : ℂ)).det ≠ 0) ↔ v < vHat)
theorem isLimitingSpeed_def (M : CosseratMaterial) (k vHat : ℝ) : IsLimitingSpeed M k vHat =
    (0 < vHat ∧
      ∀ v : ℝ, 0 ≤ v → ((∀ r : ℝ, (loveCharMatrix M k v (r : ℂ)).det ≠ 0) ↔ v < vHat)) := by rfl
@[simp, grind =] theorem isLimitingSpeed_iff (M : CosseratMaterial) (k vHat : ℝ) :
    IsLimitingSpeed M k vHat ↔ 0 < vHat ∧
      ∀ v : ℝ, 0 ≤ v → ((∀ r : ℝ, (loveCharMatrix M k v (r : ℂ)).det ≠ 0) ↔ v < vHat) := by rfl

/-- Uniqueness of the limiting speed `v̂`. -/
theorem isLimitingSpeed_unique {M : CosseratMaterial} {k v₁ v₂ : ℝ}
    (h₁ : IsLimitingSpeed M k v₁) (h₂ : IsLimitingSpeed M k v₂) : v₁ = v₂ := by
  by_contra hne
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact (lt_irrefl v₁) ((h₁.2 v₁ h₁.1.le).mp ((h₂.2 v₁ h₁.1.le).mpr hlt))
  · exact hne rfl
  · exact (lt_irrefl v₂) ((h₂.2 v₂ h₂.1.le).mp ((h₁.2 v₂ h₂.1.le).mpr hgt))

/-- Directional acoustic matrix `𝒵_θ = sin² θ 𝒳 + sin θ cos θ (𝒴 + 𝒴ᵀ) + cos² θ 𝒵`. -/
@[nolint defsWithUnderscore]
noncomputable def loveDirectionalZ (M : CosseratMaterial) (k θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sin θ ^ 2 • loveMatrixX M k +
    (Real.sin θ * Real.cos θ) • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
    Real.cos θ ^ 2 • loveMatrixZ M k
theorem loveDirectionalZ_def (M : CosseratMaterial) (k θ : ℝ) : loveDirectionalZ M k θ =
    Real.sin θ ^ 2 • loveMatrixX M k +
      (Real.sin θ * Real.cos θ) • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
      Real.cos θ ^ 2 • loveMatrixZ M k := by rfl
@[simp, grind =] theorem loveDirectionalZ_apply (M : CosseratMaterial) (k θ : ℝ) (i j : Fin 3) :
    loveDirectionalZ M k θ i j = Real.sin θ ^ 2 * loveMatrixX M k i j +
      Real.sin θ * Real.cos θ * (loveMatrixY M k i j + loveMatrixY M k j i) +
      Real.cos θ ^ 2 * loveMatrixZ M k i j := by
  simp only [loveDirectionalZ_def, Matrix.add_apply, Matrix.smul_apply, transpose_apply,
    smul_eq_mul]
theorem isSymm_loveDirectionalZ (M : CosseratMaterial) (k θ : ℝ) :
    (loveDirectionalZ M k θ).IsSymm := by
  ext i j; simp only [transpose_apply, loveDirectionalZ_apply, (isSymm_loveMatrixX M k).apply,
    (isSymm_loveMatrixZ M k).apply, add_comm (loveMatrixY M k j i)]
@[simp] theorem loveDirectionalZ_pi_div_two (M : CosseratMaterial) (k : ℝ) :
    loveDirectionalZ M k (Real.pi / 2) = loveMatrixX M k := by
  ext i j; simp [loveDirectionalZ_apply]
@[simp] theorem loveDirectionalZ_neg_pi_div_two (M : CosseratMaterial) (k : ℝ) :
    loveDirectionalZ M k (-Real.pi / 2) = loveMatrixX M k := by
  ext i j; simp [loveDirectionalZ_apply, neg_div]

/-- Shifted directional matrix `𝒵̃_θ = 𝒵_θ - k² v² cos² θ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def loveDirectionalShiftedZ (M : CosseratMaterial) (k v θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  loveDirectionalZ M k θ - (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem loveDirectionalShiftedZ_def (M : CosseratMaterial) (k v θ : ℝ) :
    loveDirectionalShiftedZ M k v θ = loveDirectionalZ M k θ -
      (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem loveDirectionalShiftedZ_apply (M : CosseratMaterial) (k v θ : ℝ)
    (i j : Fin 3) : loveDirectionalShiftedZ M k v θ i j = loveDirectionalZ M k θ i j -
      (k ^ 2 * v ^ 2 * Real.cos θ ^ 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [loveDirectionalShiftedZ_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
theorem isSymm_loveDirectionalShiftedZ (M : CosseratMaterial) (k v θ : ℝ) :
    (loveDirectionalShiftedZ M k v θ).IsSymm :=
  (isSymm_loveDirectionalZ M k θ).sub ((isSymm_one (n := Fin 3) (α := ℝ)).smul _)

private lemma loveDirectionalShiftedZ_eq_cos_sq_smul_pencil (M : CosseratMaterial) (k v : ℝ)
    {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    loveDirectionalShiftedZ M k v θ =
      Real.cos θ ^ 2 • (Real.tan θ ^ 2 • loveMatrixX M k +
        Real.tan θ • (loveMatrixY M k + (loveMatrixY M k)ᵀ) + loveMatrixZ M k -
        (k ^ 2 * v ^ 2) • 1) := by
  rw [Real.tan_eq_sin_div_cos]
  ext i j
  simp only [loveDirectionalShiftedZ_def, loveDirectionalZ_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul]
  field_simp [hcos]

theorem loveDirectionalShiftedZ_eq_strohRotatedT (M : CosseratMaterial) (k v θ : ℝ) :
    loveDirectionalShiftedZ M k v θ =
      Matrix.strohRotatedT (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)
        (θ + Real.pi / 2) := by
  ext i j
  simp only [loveDirectionalShiftedZ_def, loveDirectionalZ_apply, loveShiftedZ_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.strohRotatedT_apply, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, smul_eq_mul]
  ring

/-- Key trigonometric identity: for `θ ∈ (-π/2, π/2)` and every `k : ℝ`,
`𝒵_θ = cos² θ • Q̃₂((cos θ, sin θ, 0), k / cos θ)`. -/
theorem loveDirectionalZ_eq_cos_sq_smul_acousticMatrixTildeQ2 {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hμ : 0 < M.μ_e) (k : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    loveDirectionalZ M k θ =
      Real.cos θ ^ 2 • acousticMatrixTildeQ2 M ![Real.cos θ, Real.sin θ, 0] (k / Real.cos θ) := by
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  have hYt : (loveMatrixY M k)ᵀ =
      inertiaInvSqrtMatrix M * (loveRawY M k)ᵀ * inertiaInvSqrtMatrix M := by
    rw [loveMatrixY_eq_congruence hI hμ k, transpose_mul, transpose_mul,
      (isSymm_inertiaInvSqrtMatrix M).eq, Matrix.mul_assoc]
  rw [loveDirectionalZ_def, hYt, loveMatrixX_eq_congruence hI hμ k,
    loveMatrixY_eq_congruence hI hμ k, loveMatrixZ_eq_congruence hI hμ k]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, acousticMatrixTildeQ2_apply,
    inertia_inv_sqrt_diag_mul, transpose_apply]
  suffices hraw : Real.sin θ ^ 2 * loveRawX M k i j +
      Real.sin θ * Real.cos θ * (loveRawY M k i j + loveRawY M k j i) +
      Real.cos θ ^ 2 * loveRawZ M k i j =
      Real.cos θ ^ 2 * acousticMatrixQ2 M ![Real.cos θ, Real.sin θ, 0] (k / Real.cos θ) i j by
    linear_combination inertiaInvSqrtMatrix M i i * inertiaInvSqrtMatrix M j j * hraw
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, loveRawX_apply_00,
      loveRawX_apply_11, loveRawX_apply_22, loveRawX_apply_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, loveRawY_apply_00, loveRawY_apply_01, loveRawY_apply_02,
      loveRawY_apply_10, loveRawY_apply_11, loveRawY_apply_12, loveRawY_apply_20,
      loveRawY_apply_21, loveRawY_apply_22, loveRawZ_apply_00, loveRawZ_apply_01,
      loveRawZ_apply_02, loveRawZ_apply_10, loveRawZ_apply_11, loveRawZ_apply_12,
      loveRawZ_apply_20, loveRawZ_apply_21, loveRawZ_apply_22, acousticMatrixQ2_apply_00,
      acousticMatrixQ2_apply_01, acousticMatrixQ2_apply_02, acousticMatrixQ2_apply_10,
      acousticMatrixQ2_apply_11, acousticMatrixQ2_apply_12, acousticMatrixQ2_apply_20,
      acousticMatrixQ2_apply_21, acousticMatrixQ2_apply_22, cons_val_zero, cons_val_one]
  · field_simp [hcos]
    linear_combination k ^ 2 * (M.μ_e + M.μ_c) * Real.sin_sq_add_cos_sq θ
  all_goals field_simp [hcos]; ring

/-- For all `θ ∈ (-π/2, π/2)` and `k ≠ 0`, `loveDirectionalZ M k θ` is symmetric positive definite
under `HasPositiveInertia` and `HasWaveConditions`. -/
theorem prop_loveDirectionalZ_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k θ : ℝ} (hk : k ≠ 0)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (loveDirectionalZ M k θ).PosDef := by
  have hμe : 0 < M.μ_e := ((CosseratMaterial.hasWaveConditions_iff M).mp hW).1
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne'
  rw [loveDirectionalZ_eq_cos_sq_smul_acousticMatrixTildeQ2 hI hμe k hθ]
  exact (acousticMatrixTildeQ2_posDef_of_unit hI hW (by simp) (div_ne_zero hk hcos)).smul
    (sq_pos_of_ne_zero hcos)

/-- Minimum eigenvalue `λ_min(𝒵_θ)` of the symmetric directional matrix
`loveDirectionalZ M k θ`. -/
@[nolint defsWithUnderscore]
noncomputable def directionalMinEig (M : CosseratMaterial) (k θ : ℝ) : ℝ :=
  (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ)).minEigenvalue
theorem directionalMinEig_def (M : CosseratMaterial) (k θ : ℝ) : directionalMinEig M k θ =
    (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ)).minEigenvalue := by rfl

/-- Directional bulk wave speed `v_θ = √(λ_min(𝒵_θ) / (k² cos² θ))`. -/
@[nolint defsWithUnderscore]
noncomputable def directionalPhaseSpeed (M : CosseratMaterial) (k θ : ℝ) : ℝ :=
  Real.sqrt (directionalMinEig M k θ / (k ^ 2 * Real.cos θ ^ 2))
theorem directionalPhaseSpeed_def (M : CosseratMaterial) (k θ : ℝ) :
    directionalPhaseSpeed M k θ =
      Real.sqrt (directionalMinEig M k θ / (k ^ 2 * Real.cos θ ^ 2)) := by rfl

/-- The limiting speed `v̂ = inf_{θ ∈ (-π/2, π/2)} v_θ`. -/
@[nolint defsWithUnderscore]
noncomputable def limitingSpeed (M : CosseratMaterial) (k : ℝ) : ℝ :=
  sInf (directionalPhaseSpeed M k '' Set.Ioo (-Real.pi / 2) (Real.pi / 2))
theorem limitingSpeed_def (M : CosseratMaterial) (k : ℝ) : limitingSpeed M k =
    sInf (directionalPhaseSpeed M k '' Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by rfl

private lemma continuous_directionalMinEig (M : CosseratMaterial) (k : ℝ) :
    Continuous (directionalMinEig M k) := by
  rw [Metric.continuous_iff]; intro θ₀ ε hε
  have hentry : ∀ i j : Fin 3, ContinuousAt (fun θ ↦ loveDirectionalZ M k θ i j) θ₀ :=
    fun i j ↦ by simp only [loveDirectionalZ_apply]; fun_prop
  have hδ : ∀ i j : Fin 3, ∃ δ > 0, ∀ θ, dist θ θ₀ < δ →
      |loveDirectionalZ M k θ i j - loveDirectionalZ M k θ₀ i j| < ε / 4 := fun i j ↦
    Metric.continuousAt_iff.mp (hentry i j) (ε / 4) (by positivity)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun p : Fin 3 × Fin 3 ↦ Classical.choose (hδ p.1 p.2)
  refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ ↦ (Classical.choose_spec (hδ p.1 p.2)).1,
    fun θ hθ ↦ ?_⟩
  have hle := Matrix.IsHermitian.abs_minEigenvalue_sub_le_of_entry_le
    (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ))
    (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ₀)) (ε := ε / 4) fun i j ↦
    ((Classical.choose_spec (hδ i j)).2 θ
      (hθ.trans_le (Finset.inf'_le _ (Finset.mem_univ (i, j))))).le
  have hbound : |directionalMinEig M k θ - directionalMinEig M k θ₀| ≤ 3 * (ε / 4) := by
    simpa only [directionalMinEig, Fintype.card_fin, Nat.cast_ofNat, Real.norm_eq_abs] using hle
  rw [Real.dist_eq]; exact hbound.trans_lt (by linarith)

private lemma directionalMinEig_pos_Icc {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 < directionalMinEig M k θ := by
  have hpd : (loveDirectionalZ M k θ).PosDef := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · rw [loveDirectionalZ_neg_pi_div_two]; exact lemma_loveMatrixX_posDef hI hW hk
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · rw [loveDirectionalZ_pi_div_two]; exact lemma_loveMatrixX_posDef hI hW hk
      · exact prop_loveDirectionalZ_posDef hI hW hk ⟨hgt, hlt⟩
  exact hpd.minEigenvalue_pos

private lemma continuousOn_directionalPhaseSpeed {M : CosseratMaterial} {k : ℝ} (hk : k ≠ 0)
    {s : Set ℝ} (hs : s ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ContinuousOn (directionalPhaseSpeed M k) s := by
  refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
  refine (continuous_directionalMinEig M k).continuousOn.div
    (continuous_const.mul (Real.continuous_cos.pow 2)).continuousOn fun θ hθ ↦ ?_
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hs hθ).1], (hs hθ).2⟩).ne'
  positivity

private lemma directionalPhaseSpeed_ge_of_cos_le {M : CosseratMaterial} {k c_min V θ : ℝ}
    (hk : k ≠ 0) (hc_min : 0 < c_min) (hV : 0 < V)
    (heig : c_min ≤ directionalMinEig M k θ)
    (hcos_pos : 0 < Real.cos θ) (hcos : Real.cos θ ≤ Real.sqrt c_min / (|k| * V)) :
    V ≤ directionalPhaseSpeed M k θ := by
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hmul : |k| * Real.cos θ ≤ Real.sqrt c_min / V :=
    (mul_le_mul_of_nonneg_left hcos hk_abs.le).trans_eq (by field_simp [hk_abs.ne'])
  have hsq : k ^ 2 * Real.cos θ ^ 2 ≤ c_min / V ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [mul_pow, sq_abs, div_pow, Real.sq_sqrt hc_min.le] at h1
  rw [← Real.sqrt_sq hV.le]
  refine Real.sqrt_le_sqrt ?_
  calc V ^ 2 = c_min / (c_min / V ^ 2) := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc_min.ne']
    _ ≤ c_min / (k ^ 2 * Real.cos θ ^ 2) :=
        div_le_div_of_nonneg_left hc_min.le (by positivity) hsq
    _ ≤ directionalMinEig M k θ / (k ^ 2 * Real.cos θ ^ 2) :=
        div_le_div_of_nonneg_right heig (by positivity)

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `limitingSpeed M k` is strictly
positive and is attained at some angle `θ_* ∈ (-π/2, π/2)`. -/
theorem limitingSpeed_pos_and_attained {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) :
    0 < limitingSpeed M k ∧
      ∃ θ_star ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
        directionalPhaseSpeed M k θ_star = limitingSpeed M k ∧
          ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
            limitingSpeed M k ≤ directionalPhaseSpeed M k θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  obtain ⟨θ_eig, hθ_eig_mem, hθ_eig_min⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-Real.pi / 2) (Real.pi / 2))).exists_isMinOn
      ⟨0, by linarith, by linarith⟩ (continuous_directionalMinEig M k).continuousOn
  set c_min : ℝ := directionalMinEig M k θ_eig
  have hc_min_pos : 0 < c_min := directionalMinEig_pos_Icc hI hW hk hθ_eig_mem
  have hlow_unif : ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      Real.sqrt (c_min / k ^ 2) ≤ directionalPhaseSpeed M k θ := fun θ hθ ↦ by
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hcos_le : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
    refine Real.sqrt_le_sqrt ?_
    calc c_min / k ^ 2 = c_min / (k ^ 2 * 1) := by ring
      _ ≤ c_min / (k ^ 2 * Real.cos θ ^ 2) :=
          div_le_div_of_nonneg_left hc_min_pos.le (by positivity) (by nlinarith)
      _ ≤ directionalMinEig M k θ / (k ^ 2 * Real.cos θ ^ 2) :=
          div_le_div_of_nonneg_right (hθ_eig_min ⟨hθ.1.le, hθ.2.le⟩) (by positivity)
  set M₀ : ℝ := directionalPhaseSpeed M k 0 + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀, directionalPhaseSpeed]; positivity
  set δ : ℝ := min (Real.pi / 4) (Real.sqrt c_min / (|k| * M₀))
  have hδ_pos : 0 < δ :=
    lt_min (by positivity)
      (div_pos (Real.sqrt_pos.mpr hc_min_pos) (mul_pos (abs_pos.mpr hk) hM₀_pos))
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  set a : ℝ := -Real.pi / 2 + δ
  set b : ℝ := Real.pi / 2 - δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := fun θ hθ ↦
    ⟨by dsimp [a] at hθ; linarith [hθ.1], by dsimp [b] at hθ; linarith [hθ.2]⟩
  obtain ⟨θ_star, hθ_star_ab, hθ_star_min⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc a b)).exists_isMinOn ⟨a, le_rfl, hab⟩
      (continuousOn_directionalPhaseSpeed hk hsub)
  have hθ_star_Ioo : θ_star ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := hsub hθ_star_ab
  have h0_ab : (0 : ℝ) ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hglobal : ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      directionalPhaseSpeed M k θ_star ≤ directionalPhaseSpeed M k θ := fun θ hθ ↦ by
    by_cases hmem : θ ∈ Set.Icc a b
    · exact hθ_star_min hmem
    · have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      have hcos_lt : Real.cos θ < δ := by
        rw [Set.mem_Icc, not_and_or] at hmem
        rcases hmem with hlt_a | hgt_b
        · push Not at hlt_a; rw [← Real.sin_add_pi_div_two]
          exact (Real.sin_lt (by linarith [hθ.1])).trans (by dsimp [a] at hlt_a; linarith)
        · push Not at hgt_b; rw [← Real.sin_pi_div_two_sub]
          exact (Real.sin_lt (by linarith [hθ.2])).trans (by dsimp [b] at hgt_b; linarith)
      have hM₀_le := directionalPhaseSpeed_ge_of_cos_le hk hc_min_pos hM₀_pos
        (hθ_eig_min ⟨hθ.1.le, hθ.2.le⟩) hcos_pos (hcos_lt.le.trans (min_le_right _ _))
      have hstar_le0 : directionalPhaseSpeed M k θ_star ≤ directionalPhaseSpeed M k 0 :=
        hθ_star_min h0_ab
      dsimp [M₀] at hM₀_le; linarith
  have hleast : IsLeast (directionalPhaseSpeed M k '' Set.Ioo (-Real.pi / 2) (Real.pi / 2))
      (directionalPhaseSpeed M k θ_star) :=
    ⟨⟨θ_star, hθ_star_Ioo, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hglobal θ hθ⟩
  have hlim_eq : limitingSpeed M k = directionalPhaseSpeed M k θ_star := hleast.csInf_eq
  refine ⟨?_, θ_star, hθ_star_Ioo, hlim_eq.symm, fun θ hθ ↦ hlim_eq ▸ hglobal θ hθ⟩
  rw [hlim_eq]
  exact (Real.sqrt_pos.mpr (div_pos hc_min_pos hk2)).trans_le (hlow_unif θ_star hθ_star_Ioo)

/-- For all `θ ∈ (-π/2, π/2)`, `k ≠ 0`, and `0 ≤ v < limitingSpeed M k`,
`loveDirectionalShiftedZ M k v θ` is symmetric positive definite. -/
theorem prop_loveDirectionalShiftedZ_posDef {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hW : M.HasWaveConditions) {k v θ : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v)
    (hv : v < limitingSpeed M k) (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (loveDirectionalShiftedZ M k v θ).PosDef := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  obtain ⟨_, _, _, _, hmin⟩ := limitingSpeed_pos_and_attained hI hW hk
  have hv_lt_speed : v < directionalPhaseSpeed M k θ := hv.trans_le (hmin θ hθ)
  have heig_pos : 0 < directionalMinEig M k θ :=
    (prop_loveDirectionalZ_posDef hI hW hk hθ).minEigenvalue_pos
  have hsq : v ^ 2 < directionalMinEig M k θ / (k ^ 2 * Real.cos θ ^ 2) := by
    have := pow_lt_pow_left₀ hv_lt_speed hv0 two_ne_zero
    rwa [directionalPhaseSpeed, Real.sq_sqrt (div_nonneg heig_pos.le (by positivity))] at this
  have hshift_eig : k ^ 2 * v ^ 2 * Real.cos θ ^ 2 < directionalMinEig M k θ := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < k ^ 2 * Real.cos θ ^ 2)).mp hsq; linarith
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalShiftedZ M k v θ)) fun x hx ↦ ?_
  rw [star_trivial, loveDirectionalShiftedZ_def, sub_mulVec, dotProduct_sub, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad :=
    (isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ)).minEigenvalue_mul_dotProduct_le x
  have hlt : k ^ 2 * v ^ 2 * Real.cos θ ^ 2 * (x ⬝ᵥ x) < directionalMinEig M k θ * (x ⬝ᵥ x) :=
    mul_lt_mul_of_pos_right hshift_eig (dotProduct_self_star_pos_iff.mpr hx)
  dsimp [directionalMinEig] at hlt; linarith

/-- Under `HasPositiveInertia`, `HasWaveConditions`, and `k ≠ 0`, `limitingSpeed M k` is the
unique limiting speed (`IsLimitingSpeed`), and every real root `r` of
`det(loveCharMatrix M k v r) = 0` (`0 ≤ v`) satisfies `limitingSpeed M k ≤ v`. -/
theorem prop_limitingSpeed_exists_and_real_root_ge {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k : ℝ} (hk : k ≠ 0) :
    IsLimitingSpeed M k (limitingSpeed M k) ∧ (∃! vHat, IsLimitingSpeed M k vHat) ∧
      ∀ v r : ℝ, 0 ≤ v → (loveCharMatrix M k v (r : ℂ)).det = 0 → limitingSpeed M k ≤ v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  obtain ⟨hlim_pos, θ_star, hθ_star_mem, hθ_star_eq, hmin⟩ :=
    limitingSpeed_pos_and_attained hI hW hk
  have hiff : ∀ v : ℝ, 0 ≤ v →
      ((∀ r : ℝ, (loveCharMatrix M k v (r : ℂ)).det ≠ 0) ↔ v < limitingSpeed M k) := by
    intro v hv0
    constructor
    · intro hno
      by_contra! hge
      obtain ⟨θ_eig, hθ_eig_mem, hθ_eig_min⟩ :=
        (isCompact_Icc : IsCompact (Set.Icc (-Real.pi / 2) (Real.pi / 2))).exists_isMinOn
          ⟨0, by linarith, by linarith⟩ (continuous_directionalMinEig M k).continuousOn
      set c_min := directionalMinEig M k θ_eig
      have hc_min_pos := directionalMinEig_pos_Icc hI hW hk hθ_eig_mem
      have hV_pos : 0 < v + 1 := by linarith
      set δ₁ : ℝ := min ((Real.pi / 2 - θ_star) / 2) (Real.sqrt c_min / (|k| * (v + 1)))
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [hθ_star_mem.2]) (by positivity)
      set θ₁ : ℝ := Real.pi / 2 - δ₁
      have hδ₁_le : δ₁ ≤ (Real.pi / 2 - θ_star) / 2 := min_le_left _ _
      have hθ₁_gt_star : θ_star ≤ θ₁ := by dsimp [θ₁]; linarith [hθ_star_mem.2]
      have hθ₁_Ioo : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
        dsimp [θ₁]; exact ⟨by linarith [hθ_star_mem.1, hθ_star_mem.2], by linarith⟩
      have hcos₁_pos : 0 < Real.cos θ₁ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁_Ioo.1], hθ₁_Ioo.2⟩
      have hsub₁ : Set.Icc θ_star θ₁ ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := fun θ hθ ↦
        ⟨hθ_star_mem.1.trans_le hθ.1, hθ.2.trans_lt hθ₁_Ioo.2⟩
      have hθ₁_cos : Real.cos θ₁ < Real.sqrt c_min / (|k| * (v + 1)) := by
        have hsin : Real.cos θ₁ = Real.sin δ₁ := by
          dsimp [θ₁]; rw [← Real.sin_pi_div_two_sub]; ring_nf
        rw [hsin]; exact (Real.sin_lt hδ₁_pos).trans_le (min_le_right _ _)
      have hv1_le : v + 1 ≤ directionalPhaseSpeed M k θ₁ :=
        directionalPhaseSpeed_ge_of_cos_le hk hc_min_pos hV_pos
          (hθ_eig_min ⟨hθ₁_Ioo.1.le, hθ₁_Ioo.2.le⟩) hcos₁_pos hθ₁_cos.le
      obtain ⟨θ_v, hθ_v_mem, hθ_v_eq⟩ :=
        intermediate_value_Icc hθ₁_gt_star (continuousOn_directionalPhaseSpeed hk hsub₁)
          ⟨hθ_star_eq.trans_le hge, by linarith⟩
      have hθ_v_Ioo := hsub₁ hθ_v_mem
      have hcos_v : Real.cos θ_v ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_v_Ioo.1], hθ_v_Ioo.2⟩).ne'
      have heig_v_nn : 0 ≤ directionalMinEig M k θ_v :=
        (directionalMinEig_pos_Icc hI hW hk ⟨hθ_v_Ioo.1.le, hθ_v_Ioo.2.le⟩).le
      have hsq_v : directionalMinEig M k θ_v = k ^ 2 * v ^ 2 * Real.cos θ_v ^ 2 := by
        have h1 := congrArg (fun x ↦ x ^ 2) hθ_v_eq
        rw [directionalPhaseSpeed, Real.sq_sqrt (div_nonneg heig_v_nn (by positivity))] at h1
        linarith [(div_eq_iff (by positivity : k ^ 2 * Real.cos θ_v ^ 2 ≠ 0)).mp h1]
      let hZ := isHermitian_iff_isSymm.mpr (isSymm_loveDirectionalZ M k θ_v)
      obtain ⟨j₀, hj₀⟩ := hZ.isLeast_range_eigenvalues_minEigenvalue.1
      let w : Fin 3 → ℝ := ⇑(hZ.eigenvectorBasis j₀)
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have := hZ.eigenvectorBasis.norm_eq_one j₀
        rw [show hZ.eigenvectorBasis j₀ = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at this
        exact zero_ne_one this
      have hZw : loveDirectionalZ M k θ_v *ᵥ w = (k ^ 2 * v ^ 2 * Real.cos θ_v ^ 2) • w := by
        have hv := hZ.mulVec_eigenvectorBasis j₀
        change loveDirectionalZ M k θ_v *ᵥ w = (hZ.eigenvalues j₀) • w at hv
        rw [hj₀] at hv
        change loveDirectionalZ M k θ_v *ᵥ w = directionalMinEig M k θ_v • w at hv
        rwa [hsq_v] at hv
      let r₀ : ℝ := Real.tan θ_v
      have hchar_real : (r₀ ^ 2 • loveMatrixX M k + r₀ • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
          loveMatrixZ M k - (k ^ 2 * v ^ 2) • 1) *ᵥ w = 0 := by
        have hsub0 : loveDirectionalShiftedZ M k v θ_v *ᵥ w = 0 := by
          rw [loveDirectionalShiftedZ_def, sub_mulVec, smul_mulVec, one_mulVec, hZw, sub_self]
        rw [loveDirectionalShiftedZ_eq_cos_sq_smul_pencil M k v hcos_v, smul_mulVec,
          smul_eq_zero] at hsub0
        exact hsub0.resolve_left (pow_ne_zero 2 hcos_v)
      let wC : Fin 3 → ℂ := fun i ↦ (w i : ℂ)
      have hchar_complex : loveCharMatrix M k v (r₀ : ℂ) *ᵥ wC = 0 := by
        rw [loveCharMatrix_ofReal]; ext i
        have hi : ((r₀ ^ 2 • loveMatrixX M k + r₀ • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
            loveMatrixZ M k - (k ^ 2 * v ^ 2) • 1) *ᵥ w) i = 0 := congrFun hchar_real i
        have hiC : (algebraMap ℝ ℂ)
            (((r₀ ^ 2 • loveMatrixX M k + r₀ • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
              loveMatrixZ M k - (k ^ 2 * v ^ 2) • 1) *ᵥ w) i) = 0 := by rw [hi, map_zero]
        simpa [wC, Matrix.mulVec, dotProduct, Matrix.map_apply] using hiC
      have hwC_ne : wC ≠ 0 := fun h0 ↦ hw_ne (by
        ext i; have := congrFun h0 i; simpa [wC] using this)
      exact hno r₀ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wC, hwC_ne, hchar_complex⟩)
    · intro hv r hdet0
      obtain ⟨u, hu_ne, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let θ : ℝ := Real.arctan r
      have hθ' : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
      have hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ'.1], hθ'.2⟩
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ').ne'
      have hpd := prop_loveDirectionalShiftedZ_posDef hI hW hk hv0 hv hθ
      have hscale :
          (loveDirectionalShiftedZ M k v θ).map (algebraMap ℝ ℂ) =
            ((Real.cos θ : ℂ) ^ 2) • loveCharMatrix M k v (r : ℂ) := by
        rw [loveDirectionalShiftedZ_eq_cos_sq_smul_pencil M k v hcos, Real.tan_arctan,
          loveCharMatrix_ofReal]
        ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
      have hdet_dir : ((loveDirectionalShiftedZ M k v θ).map (algebraMap ℝ ℂ)).det = 0 := by
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, ?_⟩
        rw [hscale, smul_mulVec, hu, smul_zero]
      have hdet_map :
          ((loveDirectionalShiftedZ M k v θ).map (algebraMap ℝ ℂ)).det =
            (algebraMap ℝ ℂ) (loveDirectionalShiftedZ M k v θ).det := by
        rw [RingHom.map_det]; rfl
      rw [hdet_map, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at hdet_dir
      exact hpd.det_pos.ne' hdet_dir
  have hlim : IsLimitingSpeed M k (limitingSpeed M k) := ⟨hlim_pos, hiff⟩
  refine ⟨hlim, ⟨limitingSpeed M k, hlim, fun v' hv' ↦ isLimitingSpeed_unique hv' hlim⟩, ?_⟩
  intro v r hv0 hdet0
  by_contra! hlt
  exact ((hiff v hv0).mpr hlt r) hdet0

/-- For every `k ≠ 0` and every subsonic wave speed `0 ≤ v < limitingSpeed M k`, the triple
`(𝒳, 𝒴, 𝒵̃)` is rotationally positive definite (`Matrix.IsRotationalPosDef`) on `[0, π]`. -/
theorem isRotationalPosDef_love_of_lt_limitingSpeed {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hW : M.HasWaveConditions) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v)
    (hv : v < limitingSpeed M k) :
    Matrix.IsRotationalPosDef (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) := by
  rw [Matrix.isRotationalPosDef_iff_Ioo_neg_pi_div_two]
  refine ⟨lemma_loveMatrixX_posDef hI hW hk, fun θ hθ ↦ ?_⟩
  have hpd := prop_loveDirectionalShiftedZ_posDef hI hW hk hv0 hv hθ
  have heq : Real.sin θ ^ 2 • loveMatrixX M k +
      (Real.sin θ * Real.cos θ) • (loveMatrixY M k + (loveMatrixY M k)ᵀ) +
      Real.cos θ ^ 2 • loveShiftedZ M k v = loveDirectionalShiftedZ M k v θ := by
    ext i j
    simp only [loveDirectionalShiftedZ_def, loveDirectionalZ_apply, loveShiftedZ_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul]
    ring
  rwa [heq]

end Papers.arxiv_2505_11103
