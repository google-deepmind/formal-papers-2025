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

public import PaperLib.Analysis.Matrix.ImpedanceMonotonicity
public import PaperLib.Analysis.Matrix.StrohPencil
public import PaperLib.Analysis.Matrix.SurfaceImpedance
public import Papers.arxiv_2505_11103.CosseratModel
public import Papers.arxiv_2505_11103.LimitingSpeed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoupled Limiting Speed and Closed-Form Surface Impedance at `μ_c = 0`

Formalizes the first part of Subsection 6.2 (lines 1011–1195) of
`arXiv:2505.11103v2` under standard Lean axioms: the explicit decoupled limiting speed
`decoupledLimitingSpeed` and its bound by `classicShearSpeed`, the `1 ⊕ 2` block-diagonal
factorization of `Matrix.surfaceImpedance` at `μ_c = 0`, and the exact closed-form expressions for
the macroscopic `(1,1)` block and the `2 × 2` microrotation impedance `decoupledMicroImpedanceN`
via Fu–Mielke quadratic uniqueness (together with the Eq. (6.19) counterexample).

## Main declarations

- **Decoupled bulk speeds and limiting speed (Eqs. (6.6)–(6.18))**:
  `classicShearSpeed`, `CosseratMaterial.HasDecoupledWaveConditions`, `decoupledMicroSpeedC`,
  `decoupledLimitingSpeed`, `loveCharMatrix_det_of_μ_c_eq_zero`,
  `isLimitingSpeed_decoupledLimitingSpeed`.
- **`1 ⊕ 2` block factorization & rotational positivity (Eqs. (6.7)–(6.8), (6.17)–(6.18))**:
  `blockDiag12`, `decoupledMacroT`, `decoupledMacroQ`, `decoupledMicroT`, `decoupledMicroR`,
  `decoupledMicroQ`, `decoupledMicroImpedanceN`, `isRotationalPosDef_decoupledMacro`,
  `isRotationalPosDef_decoupledMicro`, `isRotationalPosDef_love_of_lt_decoupledLimitingSpeed`,
  `surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero`,
  `surfaceDecayGenerator_love_eq_blockDiag12_of_μ_c_eq_zero`.
- **Exact closed-form blocks (Eqs. (6.19), (6.21) repaired) & secular criterion**:
  `surfaceImpedance_decoupledMacro_eq`, `surfaceImpedance_love_apply_00_of_μ_c_eq_zero`,
  `surfaceImpedance_love_det_eq_zero_iff_of_μ_c_eq_zero`,
  `surfaceImpedance_love_mulVec_eq_zero_apply_zero_of_μ_c_eq_zero`,
  `thm_decoupled_secular_unique_and_iff`, `counterexample_printed_notz_formula`,
  `decoupledMicroRadA`, `decoupledMicroRadB`, `decoupledMicroDenom`,
  `decoupledMicroRadicands_pos_and_prod_lt`, `decoupledMicroImpedanceN_eq_closedForm`.

## Source correspondence

- `Revised-Nou-Love_waves-CosseratMilkeMethod.tex` (`arXiv:2505.11103v2`):
  Section 6 (Eqs. (6.6), (6.8), (6.14), (6.18), (6.19), (6.20), (6.21), lines 1011–1170).

## Formalization Notes

1. **Equation (6.19) (`arXiv:2505.11103v2`, Section 6, lines 1153–1155)**: For
   `0 ≤ v < classicShearSpeed M`, the `(1,1)` surface-impedance entry equals
   `(k ^ 2 / M.ρ) * √(M.μ_e * (M.μ_e - M.ρ * v ^ 2))` rather than the printed fraction
   `(2 i k^2 √μ_e √(ρ v^2 - μ_e)) / (ρ (2 μ_e - ρ v^2 + 2 π))`
   (`counterexample_printed_notz_formula`).
2. **Displayed matrix (6.21) (`arXiv:2505.11103v2`, Section 6, lines 1163–1170)**: Entry
   `(1,2)` places `2 α₁` outside `(c^2 - √(...) - v^2)` rather than multiplying `c^2 - √(...)`
   alone (with `k = 1`); the repaired Hermitian matrix is proved in
   `decoupledMicroImpedanceN_eq_closedForm` (see `DecoupledSecularLimit` for the non-Hermiticity
   witness).
3. **Decoupled secular existence & macro-displacement vanishing (`arXiv:2505.11103v2`, Section 6,
   lines 1104, 1156–1160, 1210)**: `thm_decoupled_secular_unique_and_iff` establishes uniqueness
   and the exact sign-change existence `iff` at `μ_c = 0`, while
   `surfaceImpedance_love_mulVec_eq_zero_apply_zero_of_μ_c_eq_zero` shows `y₀ 0 = 0` for any
   subsonic kernel vector `y₀`.
-/

public section

namespace Papers.arxiv_2505_11103

open Matrix
open scoped ComplexOrder

/-! ### 1. Decoupled Wave-Condition Primitives & Characteristic Speeds -/

/-- Classical isotropic shear-wave speed `c_T = √(μ_e / ρ)`. -/
@[nolint defsWithUnderscore]
noncomputable def classicShearSpeed (M : CosseratMaterial) : ℝ := Real.sqrt (M.μ_e / M.ρ)
theorem classicShearSpeed_def (M : CosseratMaterial) :
    classicShearSpeed M = Real.sqrt (M.μ_e / M.ρ) := by rfl
theorem classicShearSpeed_pos {M : CosseratMaterial} (hμ : 0 < M.μ_e) (hρ : 0 < M.ρ) :
    0 < classicShearSpeed M := Real.sqrt_pos.mpr (div_pos hμ hρ)
theorem classicShearSpeed_sq {M : CosseratMaterial} (hμ : 0 ≤ M.μ_e) (hρ : 0 ≤ M.ρ) :
    classicShearSpeed M ^ 2 = M.μ_e / M.ρ := Real.sq_sqrt (div_nonneg hμ hρ)

namespace CosseratMaterial

/-- Constitutive conditions (Eq. (6.14)) (`2 α₁ + α₃ > 0`, `μ_e > 0`, `α₁ + α₂ > 0`) for real
bulk plane-wave propagation in the decoupled (`μ_c = 0`) Cosserat system. -/
@[nolint defsWithUnderscore]
def HasDecoupledWaveConditions (M : CosseratMaterial) : Prop :=
  0 < 2 * M.α₁ + M.α₃ ∧ 0 < M.μ_e ∧ 0 < M.α₁ + M.α₂
theorem hasDecoupledWaveConditions_def (M : CosseratMaterial) :
    M.HasDecoupledWaveConditions = (0 < 2 * M.α₁ + M.α₃ ∧ 0 < M.μ_e ∧ 0 < M.α₁ + M.α₂) := by rfl
@[simp, grind =] theorem hasDecoupledWaveConditions_iff (M : CosseratMaterial) :
    M.HasDecoupledWaveConditions ↔ 0 < 2 * M.α₁ + M.α₃ ∧ 0 < M.μ_e ∧ 0 < M.α₁ + M.α₂ := by rfl

theorem HasWaveConditions.hasDecoupledWaveConditions {M : CosseratMaterial}
    (h : M.HasWaveConditions) : M.HasDecoupledWaveConditions := by
  rcases (hasWaveConditions_iff M).mp h with ⟨hμe, _, hα₁₂, hα₁₃⟩
  exact (hasDecoupledWaveConditions_iff M).mpr ⟨hα₁₃, hμe, hα₁₂⟩

theorem HasPlanarStaticPositivity.hasDecoupledWaveConditions {M : CosseratMaterial}
    (h : M.HasPlanarStaticPositivity) : M.HasDecoupledWaveConditions :=
  h.hasWaveConditions.hasDecoupledWaveConditions

theorem HasPositiveEnergy.hasDecoupledWaveConditions {M : CosseratMaterial}
    (h : M.HasPositiveEnergy) : M.HasDecoupledWaveConditions :=
  h.hasWaveConditions.hasDecoupledWaveConditions

end CosseratMaterial

/-- Characteristic microrotation speed scale `c = √(L_c² / (ρ j τ_c²))` (cf. line 1070). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroSpeedC (M : CosseratMaterial) : ℝ :=
  Real.sqrt (M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2))
theorem decoupledMicroSpeedC_def (M : CosseratMaterial) :
    decoupledMicroSpeedC M = Real.sqrt (M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2)) := by rfl
theorem decoupledMicroSpeedC_nonneg (M : CosseratMaterial) : 0 ≤ decoupledMicroSpeedC M := by
  rw [decoupledMicroSpeedC_def M]
  exact Real.sqrt_nonneg _

theorem decoupledMicroSpeedC_pos {M : CosseratMaterial} (hI : M.HasPositiveInertia) :
    0 < decoupledMicroSpeedC M := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, hL, hτ⟩
  exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hL.ne') (by positivity))

theorem decoupledMicroSpeedC_sq {M : CosseratMaterial} (hI : M.HasPositiveInertia) :
    decoupledMicroSpeedC M ^ 2 = M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  exact Real.sq_sqrt (div_nonneg (sq_nonneg _) (by positivity))

/-- Explicit limiting speed `\hat{v} = min(c_T, c √(α₁ + α₂), c √(2 α₁ + α₃))` of the decoupled
Cosserat system at `μ_c = 0` (lines 1124–1128). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledLimitingSpeed (M : CosseratMaterial) : ℝ :=
  min (classicShearSpeed M)
    (min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃)))
theorem decoupledLimitingSpeed_def (M : CosseratMaterial) :
    decoupledLimitingSpeed M =
      min (classicShearSpeed M)
        (min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
          (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) := by rfl
theorem decoupledLimitingSpeed_le_classicShearSpeed (M : CosseratMaterial) :
    decoupledLimitingSpeed M ≤ classicShearSpeed M := by
  rw [decoupledLimitingSpeed_def M]
  exact min_le_left _ _

theorem decoupledLimitingSpeed_pos {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hDW : M.HasDecoupledWaveConditions) : 0 < decoupledLimitingSpeed M := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  rcases (CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW with ⟨hα₁₃, hμe, hα₁₂⟩
  have hc := decoupledMicroSpeedC_pos hI
  rw [decoupledLimitingSpeed_def, lt_min_iff, lt_min_iff]
  exact ⟨classicShearSpeed_pos hμe hρ, mul_pos hc (Real.sqrt_pos.mpr hα₁₂),
    mul_pos hc (Real.sqrt_pos.mpr hα₁₃)⟩

/-! ### 2. Decoupled Characteristic Determinant & Limiting Speed Equivalence -/

/-- Exact factored form of `det(loveCharMatrix M k v r)` at `M.μ_c = 0` (Eq. (6.6)). -/
theorem loveCharMatrix_det_of_μ_c_eq_zero {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hμe : M.μ_e ≠ 0) (hμc : M.μ_c = 0) (k v : ℝ) (r : ℂ) :
    (loveCharMatrix M k v r).det =
      (k : ℂ) ^ 6 *
        (((M.μ_e / M.ρ : ℝ) : ℂ) * (r ^ 2 + 1) - (v : ℂ) ^ 2) *
        (((decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂) : ℝ) : ℂ) * (r ^ 2 + 1) - (v : ℂ) ^ 2) *
        (((decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃) : ℝ) : ℂ) * (r ^ 2 + 1) -
          (v : ℂ) ^ 2) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hc2 := decoupledMicroSpeedC_sq hI
  have hx00 : loveMatrixX M k 0 0 = k ^ 2 * (M.μ_e / M.ρ) := by
    rw [loveMatrixX_apply_00, hμc, add_zero]
  have hx11 : loveMatrixX M k 1 1 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂)) := by
    rw [loveMatrixX_apply_11, hc2]; ring
  have hx22 : loveMatrixX M k 2 2 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃)) := by
    rw [loveMatrixX_apply_22, hc2]; ring
  have hz00 : loveMatrixZ M k 0 0 = k ^ 2 * (M.μ_e / M.ρ) := by
    rw [loveMatrixZ_apply_00, hμc, add_zero]; ring
  have hz11 : loveMatrixZ M k 1 1 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃)) := by
    rw [loveMatrixZ_apply_11, hμc, mul_zero, add_zero, hc2]
    field_simp [hρ.ne', hj.ne', hτ.ne', hμe]
  have hz22 : loveMatrixZ M k 2 2 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂)) := by
    rw [loveMatrixZ_apply_22, hμc, mul_zero, add_zero, hc2]
    field_simp [hρ.ne', hj.ne', hτ.ne', hμe]
  have hy12 : loveMatrixY M k 1 2 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * M.α₃) := by
    rw [loveMatrixY_apply_12, hc2]; ring
  have hy21 : loveMatrixY M k 2 1 = k ^ 2 * (decoupledMicroSpeedC M ^ 2 * (M.α₁ - M.α₂)) := by
    rw [loveMatrixY_apply_21, hc2]; ring
  have hc00 : loveCharMatrix M k v r 0 0 =
      (k : ℂ) ^ 2 * (((M.μ_e / M.ρ : ℝ) : ℂ) * (r ^ 2 + 1) - (v : ℂ) ^ 2) := by
    simp [loveCharMatrix_def, hx00, hz00]; ring
  have hc01 : loveCharMatrix M k v r 0 1 = 0 := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (0 : Fin 3) ≠ 1), hμc]
  have hc02 : loveCharMatrix M k v r 0 2 = 0 := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (0 : Fin 3) ≠ 2), hμc]
  have hc10 : loveCharMatrix M k v r 1 0 = 0 := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (1 : Fin 3) ≠ 0), hμc]
  have hc20 : loveCharMatrix M k v r 2 0 = 0 := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (2 : Fin 3) ≠ 0), hμc]
  have hc11 : loveCharMatrix M k v r 1 1 = (k : ℂ) ^ 2 *
      (((decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂) : ℝ) : ℂ) * r ^ 2 +
        ((decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃) : ℝ) : ℂ) - (v : ℂ) ^ 2) := by
    simp [loveCharMatrix_def, hx11, hz11]; ring
  have hc22 : loveCharMatrix M k v r 2 2 = (k : ℂ) ^ 2 *
      (((decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃) : ℝ) : ℂ) * r ^ 2 +
        ((decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂) : ℝ) : ℂ) - (v : ℂ) ^ 2) := by
    simp [loveCharMatrix_def, hx22, hz22]; ring
  have hc12 : loveCharMatrix M k v r 1 2 = (k : ℂ) ^ 2 * r *
      ((decoupledMicroSpeedC M ^ 2 * (M.α₁ - M.α₂ + M.α₃) : ℝ) : ℂ) := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (1 : Fin 3) ≠ 2),
      Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2), hy12, hy21]; ring
  have hc21 : loveCharMatrix M k v r 2 1 = (k : ℂ) ^ 2 * r *
      ((decoupledMicroSpeedC M ^ 2 * (M.α₁ - M.α₂ + M.α₃) : ℝ) : ℂ) := by
    simp [loveCharMatrix_def, loveMatrixX_apply_of_ne M k (by decide : (2 : Fin 3) ≠ 1),
      Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1), hy12, hy21]; ring
  rw [Matrix.det_fin_three, hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22]
  push_cast; ring

/-- At `M.μ_c = 0`, under `M.HasPositiveInertia`, `M.HasDecoupledWaveConditions`, and `k ≠ 0`,
`decoupledLimitingSpeed M` is the exact limiting speed (`IsLimitingSpeed`) of `M` at wavenumber
`k`. -/
theorem isLimitingSpeed_decoupledLimitingSpeed {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k : ℝ} (hk : k ≠ 0) :
    IsLimitingSpeed M k (decoupledLimitingSpeed M) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  rcases (CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW with ⟨hα₁₃, hμe, hα₁₂⟩
  have hc := decoupledMicroSpeedC_pos hI
  set s₀ := classicShearSpeed M
  set s₁ := decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂)
  set s₂ := decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃)
  have hs₀_pos : 0 < s₀ := classicShearSpeed_pos hμe hρ
  have hs₁_pos : 0 < s₁ := mul_pos hc (Real.sqrt_pos.mpr hα₁₂)
  have hs₂_pos : 0 < s₂ := mul_pos hc (Real.sqrt_pos.mpr hα₁₃)
  have hs₀_sq : s₀ ^ 2 = M.μ_e / M.ρ := classicShearSpeed_sq hμe.le hρ.le
  have hs₁_sq : s₁ ^ 2 = decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂) := by
    rw [mul_pow, Real.sq_sqrt hα₁₂.le]
  have hs₂_sq : s₂ ^ 2 = decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃) := by
    rw [mul_pow, Real.sq_sqrt hα₁₃.le]
  rw [isLimitingSpeed_iff]
  refine ⟨decoupledLimitingSpeed_pos hI hDW, fun v hv0 ↦ ?_⟩
  have hdet_real : ∀ r : ℝ, (loveCharMatrix M k v (r : ℂ)).det =
      ((k ^ 6 * (s₀ ^ 2 * (r ^ 2 + 1) - v ^ 2) * (s₁ ^ 2 * (r ^ 2 + 1) - v ^ 2) *
        (s₂ ^ 2 * (r ^ 2 + 1) - v ^ 2) : ℝ) : ℂ) := fun r ↦ by
    rw [loveCharMatrix_det_of_μ_c_eq_zero hI hμe.ne' hμc, ← hs₀_sq, ← hs₁_sq, ← hs₂_sq]
    push_cast; ring
  constructor
  · intro hno
    by_contra! hge
    rw [decoupledLimitingSpeed_def, min_le_iff, min_le_iff] at hge
    have hmk_root : ∀ {s : ℝ}, 0 < s → s ≤ v →
        ∃ r : ℝ, s ^ 2 * (r ^ 2 + 1) - v ^ 2 = 0 := fun {s} hs hsv ↦ by
      have hsq : s ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hs.le hsv 2
      refine ⟨Real.sqrt (v ^ 2 / s ^ 2 - 1), ?_⟩
      have hdiv : 1 ≤ v ^ 2 / s ^ 2 := (one_le_div (sq_pos_of_pos hs)).mpr hsq
      rw [Real.sq_sqrt (by linarith), sub_add_cancel, mul_div_cancel₀ _ (sq_pos_of_pos hs).ne',
        sub_self]
    rcases hge with h0 | h1 | h2
    · obtain ⟨r, hr⟩ := hmk_root hs₀_pos h0; exact hno r (by rw [hdet_real, hr]; simp)
    · obtain ⟨r, hr⟩ := hmk_root hs₁_pos h1; exact hno r (by rw [hdet_real, hr]; simp)
    · obtain ⟨r, hr⟩ := hmk_root hs₂_pos h2; exact hno r (by rw [hdet_real, hr]; simp)
  · intro hv r
    rw [decoupledLimitingSpeed_def, lt_min_iff, lt_min_iff] at hv
    rcases hv with ⟨hv₀, hv₁, hv₂⟩
    have hlt_sq : ∀ {s : ℝ}, v < s → 0 < s ^ 2 * (r ^ 2 + 1) - v ^ 2 := fun {s} hvs ↦ by
      have hv_sq : v ^ 2 < s ^ 2 := pow_lt_pow_left₀ hvs hv0 (by norm_num : 2 ≠ 0)
      have hs_pos : 0 < s ^ 2 := sq_pos_of_pos (hv0.trans_lt hvs)
      have hr_ge : s ^ 2 ≤ s ^ 2 * (r ^ 2 + 1) :=
        le_mul_of_one_le_right hs_pos.le (by linarith [sq_nonneg r])
      linarith
    rw [hdet_real, Complex.ofReal_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hk) (hlt_sq hv₀).ne')
      (hlt_sq hv₁).ne') (hlt_sq hv₂).ne'

/-! ### 3. `1 ⊕ 2` Block Splitting of `(𝒳, 𝒴, 𝒵̃)` and `surfaceImpedance` -/

/-- `1 ⊕ 2` block-diagonal `3 × 3` matrix assembling a `1 × 1` scalar block `A` and a `2 × 2`
block `B` along the diagonal in coordinate ordering `(0, (1, 2))`. -/
@[nolint defsWithUnderscore]
def blockDiag12 {α : Type*} [Zero α] (A : Matrix (Fin 1) (Fin 1) α)
    (B : Matrix (Fin 2) (Fin 2) α) : Matrix (Fin 3) (Fin 3) α :=
  Matrix.of ![![A 0 0, 0, 0], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]]
theorem blockDiag12_def {α : Type*} [Zero α] (A : Matrix (Fin 1) (Fin 1) α)
    (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B = Matrix.of ![![A 0 0, 0, 0], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]] := by
  rfl
@[simp, grind =] theorem blockDiag12_apply_00 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 0 0 = A 0 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_01 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 0 1 = 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_02 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 0 2 = 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_10 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 1 0 = 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_11 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 1 1 = B 0 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_12 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 1 2 = B 0 1 := by rfl
@[simp, grind =] theorem blockDiag12_apply_20 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 2 0 = 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_21 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 2 1 = B 1 0 := by rfl
@[simp, grind =] theorem blockDiag12_apply_22 {α : Type*} [Zero α]
    (A : Matrix (Fin 1) (Fin 1) α) (B : Matrix (Fin 2) (Fin 2) α) :
    blockDiag12 A B 2 2 = B 1 1 := by rfl

@[simp, grind =]
theorem blockDiag12_det {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R)
    (B : Matrix (Fin 2) (Fin 2) R) : (blockDiag12 A B).det = A.det * B.det := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two]; ring

private lemma blockDiag12_zero {R : Type*} [Zero R] :
    blockDiag12 (0 : Matrix (Fin 1) (Fin 1) R) (0 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma blockDiag12_one {R : Type*} [Zero R] [One R] :
    blockDiag12 (1 : Matrix (Fin 1) (Fin 1) R) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma blockDiag12_add {R : Type*} [AddZeroClass R]
    (A₁ A₂ : Matrix (Fin 1) (Fin 1) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiag12 (A₁ + A₂) (B₁ + B₂) = blockDiag12 A₁ B₁ + blockDiag12 A₂ B₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma blockDiag12_sub {R : Type*} [SubNegZeroMonoid R]
    (A₁ A₂ : Matrix (Fin 1) (Fin 1) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiag12 (A₁ - A₂) (B₁ - B₂) = blockDiag12 A₁ B₁ - blockDiag12 A₂ B₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma blockDiag12_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin 2) (Fin 2) R) :
    blockDiag12 (c • A) (c • B) = c • blockDiag12 A B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma blockDiag12_transpose {R : Type*} [Zero R]
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (blockDiag12 A B)ᵀ = blockDiag12 Aᵀ Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma blockDiag12_map {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (blockDiag12 A B).map f = blockDiag12 (A.map f) (B.map f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hf]
private lemma blockDiag12_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ A₂ : Matrix (Fin 1) (Fin 1) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiag12 A₁ B₁ * blockDiag12 A₂ B₂ = blockDiag12 (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
private lemma blockDiag12_sq {R : Type*} [Semiring R]
    (A : Matrix (Fin 1) (Fin 1) R) (B : Matrix (Fin 2) (Fin 2) R) :
    blockDiag12 A B ^ 2 = blockDiag12 (A ^ 2) (B ^ 2) := by rw [sq, sq, sq, blockDiag12_mul]

private lemma mem_spectrum_matrix_iff_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ • (1 : Matrix n n ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

private lemma mem_spectrum_blockDiag12_iff (A : Matrix (Fin 1) (Fin 1) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (blockDiag12 A B) ↔ μ ∈ spectrum ℂ A ∨ μ ∈ spectrum ℂ B := by
  rw [mem_spectrum_matrix_iff_det_eq_zero, mem_spectrum_matrix_iff_det_eq_zero,
    mem_spectrum_matrix_iff_det_eq_zero, ← blockDiag12_one, ← blockDiag12_smul,
    ← blockDiag12_sub, blockDiag12_det, mul_eq_zero]

private lemma posDef_blockDiag12 {A : Matrix (Fin 1) (Fin 1) ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (blockDiag12 A B).PosDef := by
  have hsymm : (blockDiag12 A B).IsSymm := by
    rw [IsSymm, blockDiag12_transpose, (isHermitian_iff_isSymm.mp hA.1).eq,
      (isHermitian_iff_isSymm.mp hB.1).eq]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun w hw ↦ ?_
  rw [star_trivial]
  let w₁ : Fin 1 → ℝ := ![w 0]
  let w₂ : Fin 2 → ℝ := ![w 1, w 2]
  have hsplit : w ⬝ᵥ blockDiag12 A B *ᵥ w = w₁ ⬝ᵥ A *ᵥ w₁ + w₂ ⬝ᵥ B *ᵥ w₂ := by
    simp only [w₁, w₂, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue, cons_val_zero, cons_val_one, blockDiag12_apply_00,
      blockDiag12_apply_01, blockDiag12_apply_02, blockDiag12_apply_10, blockDiag12_apply_11,
      blockDiag12_apply_12, blockDiag12_apply_20, blockDiag12_apply_21, blockDiag12_apply_22]
    ring
  rw [hsplit]
  have hne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
    by_contra! h0
    have hw0 : w 0 = 0 := congrFun h0.1 0
    have hw1 : w 1 = 0 := congrFun h0.2 0
    have hw2 : w 2 = 0 := congrFun h0.2 1
    exact hw (by ext i; fin_cases i <;> assumption)
  have h1_pos : w₁ ≠ 0 → 0 < w₁ ⬝ᵥ A *ᵥ w₁ := fun h1 ↦ by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos h1
  have h2_pos : w₂ ≠ 0 → 0 < w₂ ⬝ᵥ B *ᵥ w₂ := fun h2 ↦ by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos h2
  have h1_nn : 0 ≤ w₁ ⬝ᵥ A *ᵥ w₁ := by
    by_cases h1 : w₁ = 0; · simp [h1]
    · exact (h1_pos h1).le
  have h2_nn : 0 ≤ w₂ ⬝ᵥ B *ᵥ w₂ := by
    by_cases h2 : w₂ = 0; · simp [h2]
    · exact (h2_pos h2).le
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (h1_pos h1) h2_nn
  · exact add_pos_of_nonneg_of_pos h1_nn (h2_pos h2)

private lemma isRotationalPosDef_blockDiag12
    {T₁ R₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ} {T₂ R₂ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Matrix.IsRotationalPosDef T₁ R₁ Q₁) (h₂ : Matrix.IsRotationalPosDef T₂ R₂ Q₂) :
    Matrix.IsRotationalPosDef (blockDiag12 T₁ T₂) (blockDiag12 R₁ R₂) (blockDiag12 Q₁ Q₂) := by
  rw [Matrix.isRotationalPosDef_iff]
  intro θ hθ
  have hrotT : Matrix.strohRotatedT (blockDiag12 T₁ T₂) (blockDiag12 R₁ R₂)
      (blockDiag12 Q₁ Q₂) θ =
      blockDiag12 (Matrix.strohRotatedT T₁ R₁ Q₁ θ) (Matrix.strohRotatedT T₂ R₂ Q₂ θ) := by
    rw [Matrix.strohRotatedT_def, Matrix.strohRotatedT_def, Matrix.strohRotatedT_def,
      blockDiag12_transpose, ← blockDiag12_add, ← blockDiag12_smul, ← blockDiag12_smul,
      ← blockDiag12_smul, ← blockDiag12_sub, ← blockDiag12_add]
  rw [hrotT]
  exact posDef_blockDiag12 (Matrix.isRotationalPosDef_iff.mp h₁ θ hθ)
    (Matrix.isRotationalPosDef_iff.mp h₂ θ hθ)

private lemma surfaceDecayGenerator_blockDiag12
    {T₁ R₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ} {T₂ R₂ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Matrix.IsRotationalPosDef T₁ R₁ Q₁) (h₂ : Matrix.IsRotationalPosDef T₂ R₂ Q₂) :
    Matrix.surfaceDecayGenerator (blockDiag12 T₁ T₂) (blockDiag12 R₁ R₂) (blockDiag12 Q₁ Q₂) =
      blockDiag12 (Matrix.surfaceDecayGenerator T₁ R₁ Q₁)
        (Matrix.surfaceDecayGenerator T₂ R₂ Q₂) := by
  have hrot := isRotationalPosDef_blockDiag12 h₁ h₂
  set E₁ := Matrix.surfaceDecayGenerator T₁ R₁ Q₁
  set E₂ := Matrix.surfaceDecayGenerator T₂ R₂ Q₂
  symm
  refine hrot.eq_surfaceDecayGenerator_of_quadratic_eq (fun μ hμ ↦ ?_) ?_
  · rcases (mem_spectrum_blockDiag12_iff E₁ E₂ μ).mp hμ with hμ₁ | hμ₂
    · exact h₁.re_pos_of_mem_spectrum_surfaceDecayGenerator μ hμ₁
    · exact h₂.re_pos_of_mem_spectrum_surfaceDecayGenerator μ hμ₂
  · rw [blockDiag12_map _ (map_zero _), blockDiag12_transpose, ← blockDiag12_add,
      blockDiag12_map _ (map_zero _), blockDiag12_map _ (map_zero _), blockDiag12_sq,
      blockDiag12_mul, ← blockDiag12_smul, blockDiag12_mul, ← blockDiag12_sub,
      ← blockDiag12_sub, h₁.quadratic_eq_surfaceDecayGenerator,
      h₂.quadratic_eq_surfaceDecayGenerator, blockDiag12_zero]

private lemma surfaceImpedance_blockDiag12
    {T₁ R₁ Q₁ : Matrix (Fin 1) (Fin 1) ℝ} {T₂ R₂ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Matrix.IsRotationalPosDef T₁ R₁ Q₁) (h₂ : Matrix.IsRotationalPosDef T₂ R₂ Q₂) :
    Matrix.surfaceImpedance (blockDiag12 T₁ T₂) (blockDiag12 R₁ R₂) (blockDiag12 Q₁ Q₂) =
      blockDiag12 (Matrix.surfaceImpedance T₁ R₁ Q₁) (Matrix.surfaceImpedance T₂ R₂ Q₂) := by
  have hrot := isRotationalPosDef_blockDiag12 h₁ h₂
  rw [Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left,
    surfaceDecayGenerator_blockDiag12 h₁ h₂,
    Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator h₁.posDef_left,
    Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator h₂.posDef_left,
    blockDiag12_map _ (map_zero _), blockDiag12_mul, blockDiag12_transpose,
    blockDiag12_map _ (map_zero _), ← blockDiag12_smul, ← blockDiag12_sub]

/-- Decoupled `1 × 1` macroscopic second-order coefficient `T_macro = [k² μ_e / ρ]`. -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMacroT (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![k ^ 2 * (M.μ_e / M.ρ)]]
theorem decoupledMacroT_def (M : CosseratMaterial) (k : ℝ) :
    decoupledMacroT M k = Matrix.of ![![k ^ 2 * (M.μ_e / M.ρ)]] := by rfl
@[simp, grind =] theorem decoupledMacroT_apply_00 (M : CosseratMaterial) (k : ℝ) :
    decoupledMacroT M k 0 0 = k ^ 2 * (M.μ_e / M.ρ) := by rfl

/-- Decoupled `1 × 1` macroscopic shifted stiffness `Q_macro = [k² (μ_e / ρ - v²)]`. -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMacroQ (M : CosseratMaterial) (k v : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![k ^ 2 * (M.μ_e / M.ρ - v ^ 2)]]
theorem decoupledMacroQ_def (M : CosseratMaterial) (k v : ℝ) :
    decoupledMacroQ M k v = Matrix.of ![![k ^ 2 * (M.μ_e / M.ρ - v ^ 2)]] := by rfl
@[simp, grind =] theorem decoupledMacroQ_apply_00 (M : CosseratMaterial) (k v : ℝ) :
    decoupledMacroQ M k v 0 0 = k ^ 2 * (M.μ_e / M.ρ - v ^ 2) := by rfl

/-- Decoupled `2 × 2` microrotation second-order matrix `T_micro` (Eq. (6.8), lines 1055–1061). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroT (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)),
    k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2))]
theorem decoupledMicroT_def (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroT M k =
      Matrix.diagonal ![k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)),
        k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2))] := by rfl
@[simp, grind =] theorem decoupledMicroT_apply_00 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroT M k 0 0 =
      k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2)) := by rfl
@[simp, grind =] theorem decoupledMicroT_apply_01 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroT M k 0 1 = 0 := by rfl
@[simp, grind =] theorem decoupledMicroT_apply_10 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroT M k 1 0 = 0 := by rfl
@[simp, grind =] theorem decoupledMicroT_apply_11 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroT M k 1 1 =
      k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2)) := by rfl

/-- Decoupled `2 × 2` microrotation first-order coupling matrix `R_micro` (Eq. (6.6)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroR (M : CosseratMaterial) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2)],
    ![k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2), 0]]
theorem decoupledMicroR_def (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroR M k =
      Matrix.of ![![0, k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2)],
        ![k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2), 0]] := by rfl
@[simp, grind =] theorem decoupledMicroR_apply_00 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroR M k 0 0 = 0 := by rfl
@[simp, grind =] theorem decoupledMicroR_apply_01 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroR M k 0 1 = k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem decoupledMicroR_apply_10 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroR M k 1 0 =
      k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) := by rfl
@[simp, grind =] theorem decoupledMicroR_apply_11 (M : CosseratMaterial) (k : ℝ) :
    decoupledMicroR M k 1 1 = 0 := by rfl

/-- Decoupled `2 × 2` microrotation velocity-shifted stiffness `Q_micro` (Eq. (6.6)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroQ (M : CosseratMaterial) (k v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal
    ![k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2),
      k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2)]
theorem decoupledMicroQ_def (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroQ M k v =
      Matrix.diagonal
        ![k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2),
          k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2)] := by rfl
@[simp, grind =] theorem decoupledMicroQ_apply_00 (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroQ M k v 0 0 =
      k ^ 2 * (M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2) := by rfl
@[simp, grind =] theorem decoupledMicroQ_apply_01 (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroQ M k v 0 1 = 0 := by rfl
@[simp, grind =] theorem decoupledMicroQ_apply_10 (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroQ M k v 1 0 = 0 := by rfl
@[simp, grind =] theorem decoupledMicroQ_apply_11 (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroQ M k v 1 1 =
      k ^ 2 * (M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) - v ^ 2) := by rfl

/-- `2 × 2` microrotation surface-impedance block `\boldsymbol{\mathcal{N}}(v)` (Eq. (6.18)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroImpedanceN (M : CosseratMaterial) (k v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.surfaceImpedance (decoupledMicroT M k) (decoupledMicroR M k) (decoupledMicroQ M k v)
theorem decoupledMicroImpedanceN_def (M : CosseratMaterial) (k v : ℝ) :
    decoupledMicroImpedanceN M k v =
      Matrix.surfaceImpedance (decoupledMicroT M k) (decoupledMicroR M k)
        (decoupledMicroQ M k v) := by rfl

theorem loveMatrixX_eq_blockDiag12_of_μ_c_eq_zero {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (k : ℝ) :
    loveMatrixX M k = blockDiag12 (decoupledMacroT M k) (decoupledMicroT M k) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [loveMatrixX_def, hμc]

theorem loveMatrixY_eq_blockDiag12_of_μ_c_eq_zero {M : CosseratMaterial} (hμc : M.μ_c = 0)
    (k : ℝ) :
    loveMatrixY M k = blockDiag12 0 (decoupledMicroR M k) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hμc]

theorem loveShiftedZ_eq_blockDiag12_of_μ_c_eq_zero {M : CosseratMaterial} (hμe : M.μ_e ≠ 0)
    (hμc : M.μ_c = 0) (k v : ℝ) :
    loveShiftedZ M k v = blockDiag12 (decoupledMacroQ M k v) (decoupledMicroQ M k v) := by
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · simp [hμc]; ring
  · simp
  · simp [hμc]
  · simp
  · simp only [loveShiftedZ_apply, loveMatrixZ_apply_11, blockDiag12_apply_11,
      decoupledMicroQ_apply_00, Matrix.one_apply_eq, hμc, mul_zero, add_zero, mul_one]
    by_cases hd : M.ρ * M.j * M.τ_c ^ 2 = 0
    · simp [show M.ρ * M.j * M.μ_e * M.τ_c ^ 2 = M.μ_e * (M.ρ * M.j * M.τ_c ^ 2) by ring, hd]
    · field_simp [hμe, hd]
  · simp
  · simp [hμc]
  · simp
  · simp only [loveShiftedZ_apply, loveMatrixZ_apply_22, blockDiag12_apply_22,
      decoupledMicroQ_apply_11, Matrix.one_apply_eq, hμc, mul_zero, add_zero, mul_one]
    by_cases hd : M.ρ * M.j * M.τ_c ^ 2 = 0
    · simp [show M.ρ * M.j * M.μ_e * M.τ_c ^ 2 = M.μ_e * (M.ρ * M.j * M.τ_c ^ 2) by ring, hd]
    · field_simp [hμe, hd]

/-- Rotational positive definiteness of the `1 × 1` macroscopic SH block for
`0 ≤ v < classicShearSpeed M` and `k ≠ 0`. -/
theorem isRotationalPosDef_decoupledMacro {M : CosseratMaterial} (hμe : 0 < M.μ_e)
    (hρ : 0 < M.ρ) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < classicShearSpeed M) :
    Matrix.IsRotationalPosDef (decoupledMacroT M k) 0 (decoupledMacroQ M k v) := by
  have hv_sq : v ^ 2 < M.μ_e / M.ρ := by
    have h := pow_lt_pow_left₀ hv hv0 (by norm_num : 2 ≠ 0)
    rwa [classicShearSpeed_sq hμe.le hρ.le] at h
  rw [Matrix.isRotationalPosDef_iff]
  intro θ _
  have hsymm : (Matrix.strohRotatedT (decoupledMacroT M k) 0 (decoupledMacroQ M k v) θ).IsSymm :=
    Matrix.isSymm_strohRotatedT (by ext i j; fin_cases i; fin_cases j; rfl)
      (by ext i j; fin_cases i; fin_cases j; rfl) θ
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun w hw ↦ ?_
  rw [star_trivial]
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by ext i; fin_cases i; exact h0)
  have hentry : Matrix.strohRotatedT (decoupledMacroT M k) 0 (decoupledMacroQ M k v) θ 0 0 =
      k ^ 2 * (M.μ_e / M.ρ - v ^ 2 * Real.sin θ ^ 2) := by
    simp only [Matrix.strohRotatedT_apply, decoupledMacroT_apply_00, decoupledMacroQ_apply_00,
      Matrix.zero_apply, add_zero, mul_zero, sub_zero]
    linear_combination k ^ 2 * (M.μ_e / M.ρ) * Real.cos_sq_add_sin_sq θ
  have hv_sin : v ^ 2 * Real.sin θ ^ 2 ≤ v ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg v) (Real.sin_sq_le_one θ)
  have hpos : 0 < k ^ 2 * (M.μ_e / M.ρ - v ^ 2 * Real.sin θ ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hk) (by linarith)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hentry]
  have hprod : w 0 * (k ^ 2 * (M.μ_e / M.ρ - v ^ 2 * Real.sin θ ^ 2) * w 0) =
      k ^ 2 * (M.μ_e / M.ρ - v ^ 2 * Real.sin θ ^ 2) * w 0 ^ 2 := by ring
  rw [hprod]
  exact mul_pos hpos (sq_pos_of_ne_zero hw0)

/-- Rotational positive definiteness of the `2 × 2` microrotation block for
`0 ≤ v < min (c √(α₁ + α₂)) (c √(2 α₁ + α₃))` and `k ≠ 0`. -/
theorem isRotationalPosDef_decoupledMicro {M : CosseratMaterial} (hI : M.HasPositiveInertia)
    (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v)
    (hv : v < min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) :
    Matrix.IsRotationalPosDef (decoupledMicroT M k) (decoupledMicroR M k)
      (decoupledMicroQ M k v) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hden : M.ρ * M.j * M.τ_c ^ 2 ≠ 0 := by positivity
  have hc2 := decoupledMicroSpeedC_sq hI
  set A := decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂)
  set B := decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃)
  rcases lt_min_iff.mp hv with ⟨hvA, hvB⟩
  have hvA_sq : v ^ 2 < A := by
    have h := pow_lt_pow_left₀ hvA hv0 (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hα₁₂.le] at h
  have hvB_sq : v ^ 2 < B := by
    have h := pow_lt_pow_left₀ hvB hv0 (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hα₁₃.le] at h
  have hTsymm : (decoupledMicroT M k).IsSymm := by
    rw [decoupledMicroT_def]; exact isSymm_diagonal _
  have hQsymm : (decoupledMicroQ M k v).IsSymm := by
    rw [decoupledMicroQ_def]; exact isSymm_diagonal _
  rw [Matrix.isRotationalPosDef_iff]
  intro θ _
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (Matrix.isSymm_strohRotatedT hTsymm hQsymm θ)) fun w hw ↦ ?_
  rw [star_trivial]
  have hquad : w ⬝ᵥ Matrix.strohRotatedT (decoupledMicroT M k) (decoupledMicroR M k)
        (decoupledMicroQ M k v) θ *ᵥ w =
      k ^ 2 * ((A - v ^ 2 * Real.sin θ ^ 2) * (w 0 * Real.cos θ + w 1 * Real.sin θ) ^ 2 +
        (B - v ^ 2 * Real.sin θ ^ 2) * (w 0 * Real.sin θ - w 1 * Real.cos θ) ^ 2) := by
    have hA_eq : M.L_c ^ 2 * (M.α₁ + M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) = A := by
      dsimp [A]; rw [hc2]; ring
    have hB_eq : M.L_c ^ 2 * (2 * M.α₁ + M.α₃) / (M.ρ * M.j * M.τ_c ^ 2) = B := by
      dsimp [B]; rw [hc2]; ring
    have hR_sum : k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2) +
        k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) = k ^ 2 * (B - A) := by
      dsimp [A, B]; rw [hc2]; field_simp [hden]; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.strohRotatedT_apply, decoupledMicroT_apply_00, decoupledMicroT_apply_01,
      decoupledMicroT_apply_10, decoupledMicroT_apply_11, decoupledMicroR_apply_00,
      decoupledMicroR_apply_01, decoupledMicroR_apply_10, decoupledMicroR_apply_11,
      decoupledMicroQ_apply_00, decoupledMicroQ_apply_01, decoupledMicroQ_apply_10,
      decoupledMicroQ_apply_11, hA_eq, hB_eq]
    have hR_sum' : k ^ 2 * M.L_c ^ 2 * (M.α₁ - M.α₂) / (M.ρ * M.j * M.τ_c ^ 2) +
        k ^ 2 * M.L_c ^ 2 * M.α₃ / (M.ρ * M.j * M.τ_c ^ 2) = k ^ 2 * (B - A) := by
      linarith [hR_sum]
    rw [hR_sum, hR_sum']
    linear_combination (-k ^ 2 * v ^ 2 * Real.sin θ ^ 2 * (w 0 ^ 2 + w 1 ^ 2)) *
      (Real.cos_sq_add_sin_sq θ).symm
  rw [hquad]
  have hv_sin : v ^ 2 * Real.sin θ ^ 2 ≤ v ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg v) (Real.sin_sq_le_one θ)
  have hA_pos : 0 < A - v ^ 2 * Real.sin θ ^ 2 := by linarith
  have hB_pos : 0 < B - v ^ 2 * Real.sin θ ^ 2 := by linarith
  set u₁ := w 0 * Real.cos θ + w 1 * Real.sin θ
  set u₂ := w 0 * Real.sin θ - w 1 * Real.cos θ
  have hnorm : u₁ ^ 2 + u₂ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    dsimp [u₁, u₂]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  have hu_ne : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra! hu0
    have hw_sum : w 0 ^ 2 + w 1 ^ 2 = 0 := by rw [← hnorm, hu0.1, hu0.2]; ring
    have h0 : w 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    have h1 : w 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    exact hw (by ext i; fin_cases i <;> assumption)
  have hinner : 0 < (A - v ^ 2 * Real.sin θ ^ 2) * u₁ ^ 2 +
      (B - v ^ 2 * Real.sin θ ^ 2) * u₂ ^ 2 := by
    rcases hu_ne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_pos hA_pos (sq_pos_of_ne_zero h1))
        (mul_nonneg hB_pos.le (sq_nonneg u₂))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hA_pos.le (sq_nonneg u₁))
        (mul_pos hB_pos (sq_pos_of_ne_zero h2))
  exact mul_pos (sq_pos_of_ne_zero hk) hinner

private lemma decoupled_blockDiag12_rotPosDef {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    loveMatrixX M k = blockDiag12 (decoupledMacroT M k) (decoupledMicroT M k) ∧
      loveMatrixY M k = blockDiag12 0 (decoupledMicroR M k) ∧
      loveShiftedZ M k v = blockDiag12 (decoupledMacroQ M k v) (decoupledMicroQ M k v) ∧
      Matrix.IsRotationalPosDef (decoupledMacroT M k) 0 (decoupledMacroQ M k v) ∧
      Matrix.IsRotationalPosDef (decoupledMicroT M k) (decoupledMicroR M k)
        (decoupledMicroQ M k v) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  rcases (CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW with ⟨hα₁₃, hμe, hα₁₂⟩
  rw [decoupledLimitingSpeed_def, lt_min_iff] at hv
  exact ⟨loveMatrixX_eq_blockDiag12_of_μ_c_eq_zero hμc k,
    loveMatrixY_eq_blockDiag12_of_μ_c_eq_zero hμc k,
    loveShiftedZ_eq_blockDiag12_of_μ_c_eq_zero hμe.ne' hμc k v,
    isRotationalPosDef_decoupledMacro hμe hρ hk hv0 hv.1,
    isRotationalPosDef_decoupledMicro hI hα₁₂ hα₁₃ hk hv0 hv.2⟩

/-- Rotational positive definiteness of `(loveMatrixX M k, loveMatrixY M k, loveShiftedZ M k v)` at
`M.μ_c = 0` for `0 ≤ v < decoupledLimitingSpeed M` and `k ≠ 0`. -/
theorem isRotationalPosDef_love_of_lt_decoupledLimitingSpeed {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    Matrix.IsRotationalPosDef (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) := by
  obtain ⟨hX, hY, hZ, hmacro, hmicro⟩ := decoupled_blockDiag12_rotPosDef hI hDW hμc hk hv0 hv
  rw [hX, hY, hZ]
  exact isRotationalPosDef_blockDiag12 hmacro hmicro

/-- `1 ⊕ 2` block-diagonal factorization of `Matrix.surfaceImpedance` at `M.μ_c = 0`
(Eq. (6.17)). -/
theorem surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) =
      blockDiag12 (Matrix.surfaceImpedance (decoupledMacroT M k) 0 (decoupledMacroQ M k v))
        (decoupledMicroImpedanceN M k v) := by
  obtain ⟨hX, hY, hZ, hmacro, hmicro⟩ := decoupled_blockDiag12_rotPosDef hI hDW hμc hk hv0 hv
  rw [hX, hY, hZ, decoupledMicroImpedanceN_def]
  exact surfaceImpedance_blockDiag12 hmacro hmicro

/-- `1 ⊕ 2` block-diagonal factorization of `Matrix.surfaceDecayGenerator` at `M.μ_c = 0`. -/
theorem surfaceDecayGenerator_love_eq_blockDiag12_of_μ_c_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    Matrix.surfaceDecayGenerator (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) =
      blockDiag12
        (Matrix.surfaceDecayGenerator (decoupledMacroT M k) 0 (decoupledMacroQ M k v))
        (Matrix.surfaceDecayGenerator (decoupledMicroT M k) (decoupledMicroR M k)
          (decoupledMicroQ M k v)) := by
  obtain ⟨hX, hY, hZ, hmacro, hmicro⟩ := decoupled_blockDiag12_rotPosDef hI hDW hμc hk hv0 hv
  rw [hX, hY, hZ]
  exact surfaceDecayGenerator_blockDiag12 hmacro hmicro

/-! ### 4. Closed-Form `\mathcal{M}_{11}(v)` and `\boldsymbol{\mathcal{N}}(v)` -/

/-- Exact closed form of the `1 × 1` macroscopic surface-impedance block (Eq. (6.19)
repaired): `M₁₁(v) = (k² / ρ) √(μ_e (μ_e - ρ v²)) > 0`. -/
theorem surfaceImpedance_decoupledMacro_eq {M : CosseratMaterial} (hμe : 0 < M.μ_e)
    (hρ : 0 < M.ρ) {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < classicShearSpeed M) :
    Matrix.surfaceImpedance (decoupledMacroT M k) 0 (decoupledMacroQ M k v) =
      Matrix.of ![![(((k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) : ℝ) : ℂ)]] := by
  have hrot := isRotationalPosDef_decoupledMacro hμe hρ hk hv0 hv
  have hv_sq : v ^ 2 < M.μ_e / M.ρ := by
    have h := pow_lt_pow_left₀ hv hv0 (by norm_num : 2 ≠ 0)
    rwa [classicShearSpeed_sq hμe.le hρ.le] at h
  have hμv_pos : 0 < M.μ_e - M.ρ * v ^ 2 := by
    have := (lt_div_iff₀ hρ).mp hv_sq; linarith
  set e₀ : ℝ := Real.sqrt ((M.μ_e - M.ρ * v ^ 2) / M.μ_e)
  have he₀_pos : 0 < e₀ := Real.sqrt_pos.mpr (div_pos hμv_pos hμe)
  have he₀_sq : e₀ ^ 2 = (M.μ_e - M.ρ * v ^ 2) / M.μ_e := Real.sq_sqrt (div_pos hμv_pos hμe).le
  let E : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![(e₀ : ℂ)]]
  have hE : E = Matrix.surfaceDecayGenerator (decoupledMacroT M k) 0 (decoupledMacroQ M k v) := by
    refine hrot.eq_surfaceDecayGenerator_of_quadratic_eq (fun μ hμ ↦ ?_) ?_
    · rw [mem_spectrum_matrix_iff_det_eq_zero, Matrix.det_fin_one] at hμ
      have hμ_eq : μ = (e₀ : ℂ) := sub_eq_zero.mp (by simpa [E] using hμ)
      rw [hμ_eq, Complex.ofReal_re]; exact he₀_pos
    · ext i j; fin_cases i; fin_cases j
      have hreal : k ^ 2 * (M.μ_e / M.ρ) * (e₀ * e₀) - k ^ 2 * (M.μ_e / M.ρ - v ^ 2) = 0 := by
        rw [← sq, he₀_sq]; field_simp [hμe.ne', hρ.ne']; ring
      have hc_eq : ((k ^ 2 * (M.μ_e / M.ρ) * (e₀ * e₀) - k ^ 2 * (M.μ_e / M.ρ - v ^ 2) : ℝ) : ℂ) =
          0 := by exact_mod_cast hreal
      push_cast at hc_eq
      simp [E, sq, Matrix.mul_apply]
      linear_combination hc_eq
  rw [Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left, ← hE]
  have hprod : k ^ 2 * (M.μ_e / M.ρ) * e₀ =
      (k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) := by
    have hsqrt : M.μ_e * e₀ = Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) := by
      calc M.μ_e * e₀
          = Real.sqrt (M.μ_e ^ 2) * Real.sqrt ((M.μ_e - M.ρ * v ^ 2) / M.μ_e) := by
            rw [Real.sqrt_sq hμe.le]
        _ = Real.sqrt (M.μ_e ^ 2 * ((M.μ_e - M.ρ * v ^ 2) / M.μ_e)) := by
            rw [← Real.sqrt_mul (sq_nonneg _)]
        _ = Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) := by congr 1; field_simp [hμe.ne']
    calc k ^ 2 * (M.μ_e / M.ρ) * e₀ = (k ^ 2 / M.ρ) * (M.μ_e * e₀) := by ring
      _ = (k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) := by rw [hsqrt]
  have hc_eq : ((k ^ 2 * (M.μ_e / M.ρ) * e₀ : ℝ) : ℂ) =
      (((k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) : ℝ) : ℂ) := by
    exact_mod_cast hprod
  push_cast at hc_eq
  ext i j; fin_cases i; fin_cases j
  simp [E, Matrix.mul_apply, hc_eq]

/-- Exact `(0, 0)` entry of `Matrix.surfaceImpedance` at `M.μ_c = 0` (Eq. (6.19) repaired). -/
theorem surfaceImpedance_love_apply_00_of_μ_c_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) 0 0 =
      (((k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) : ℝ) : ℂ) := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  have hμe := ((CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW).2.1
  rw [surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW hμc hk hv0 hv,
    blockDiag12_apply_00,
    surfaceImpedance_decoupledMacro_eq hμe hρ hk hv0
      (hv.trans_le (decoupledLimitingSpeed_le_classicShearSpeed M))]
  rfl

/-- At `M.μ_c = 0` and `0 ≤ v < decoupledLimitingSpeed M`, the `3 × 3` secular equation
`det M_v = 0` reduces to `det(decoupledMicroImpedanceN M k v) = 0` (Eq. (6.20)). -/
theorem surfaceImpedance_love_det_eq_zero_iff_of_μ_c_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M) :
    (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)).det = 0 ↔
      (decoupledMicroImpedanceN M k v).det = 0 := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  have hμe := ((CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW).2.1
  have hv_cT := hv.trans_le (decoupledLimitingSpeed_le_classicShearSpeed M)
  have hv_sq : v ^ 2 < M.μ_e / M.ρ := by
    have h := pow_lt_pow_left₀ hv_cT hv0 (by norm_num : 2 ≠ 0)
    rwa [classicShearSpeed_sq hμe.le hρ.le] at h
  have hμv_pos : 0 < M.μ_e - M.ρ * v ^ 2 := by
    have := (lt_div_iff₀ hρ).mp hv_sq; linarith
  have hm11_pos : 0 < (k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) :=
    mul_pos (div_pos (sq_pos_of_ne_zero hk) hρ) (Real.sqrt_pos.mpr (mul_pos hμe hμv_pos))
  rw [surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW hμc hk hv0 hv, blockDiag12_det,
    surfaceImpedance_decoupledMacro_eq hμe hρ hk hv0 hv_cT, Matrix.det_fin_one, Matrix.of_apply,
    cons_val_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (Complex.ofReal_ne_zero.mpr hm11_pos.ne'), fun h ↦ Or.inr h⟩

/-- **Macro-amplitude vanishing at `M.μ_c = 0` (`lines 1104, 1160, 1210`)**: for any subsonic speed
`0 ≤ v < decoupledLimitingSpeed M` (`k ≠ 0`), any kernel vector `y₀` of the surface-impedance
matrix satisfies `y₀ 0 = 0`, because `M_{00}(v) > 0` decouples from the microrotation block. -/
theorem surfaceImpedance_love_mulVec_eq_zero_apply_zero_of_μ_c_eq_zero {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 ≤ v) (hv : v < decoupledLimitingSpeed M)
    {y₀ : Fin 3 → ℂ}
    (hker : Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) *ᵥ
      y₀ = 0) :
    y₀ 0 = 0 := by
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  have hμe := ((CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW).2.1
  have hv_cT := hv.trans_le (decoupledLimitingSpeed_le_classicShearSpeed M)
  have hv_sq : v ^ 2 < M.μ_e / M.ρ := by
    have h := pow_lt_pow_left₀ hv_cT hv0 (by norm_num : 2 ≠ 0)
    rwa [classicShearSpeed_sq hμe.le hρ.le] at h
  have hμv_pos : 0 < M.μ_e - M.ρ * v ^ 2 := by
    have := (lt_div_iff₀ hρ).mp hv_sq; linarith
  have hm11_pos : 0 < (k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)) :=
    mul_pos (div_pos (sq_pos_of_ne_zero hk) hρ) (Real.sqrt_pos.mpr (mul_pos hμe hμv_pos))
  have hrow0 := congrFun hker 0
  rw [surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW hμc hk hv0 hv,
    surfaceImpedance_decoupledMacro_eq hμe hρ hk hv0 hv_cT] at hrow0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, blockDiag12_apply_00,
    blockDiag12_apply_01, blockDiag12_apply_02, Matrix.of_apply, cons_val_zero, zero_mul,
    add_zero, Pi.zero_apply, mul_eq_zero] at hrow0
  exact hrow0.resolve_left (Complex.ofReal_ne_zero.mpr hm11_pos.ne')

/-- **Secular uniqueness and sharp sign-change criterion at `M.μ_c = 0` (`lines 1156–1160`)**:
under `M.HasPositiveInertia`, `M.HasDecoupledWaveConditions`, `M.μ_c = 0`, and `0 < k`, there is at
most one subsonic root `v ∈ [0, decoupledLimitingSpeed M)` of `det M_v = 0` (equivalently
`det N_v = 0`), and a root exists if and only if `Re det N_0 ≥ 0` and `Re det N_{v₁} ≤ 0` for
some `v₁ ∈ [0, decoupledLimitingSpeed M)`. -/
theorem thm_decoupled_secular_unique_and_iff {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hDW : M.HasDecoupledWaveConditions) (hμc : M.μ_c = 0)
    {k : ℝ} (hk : 0 < k) :
    let M_imp := fun v : ℝ ↦
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)
    (∀ u ∈ Set.Ico 0 (decoupledLimitingSpeed M), ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M),
      (M_imp u).det = 0 → (M_imp v).det = 0 → u = v) ∧
    ((∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧ (M_imp v).det = 0) ↔
      0 ≤ ((M_imp 0).det).re ∧
        ∃ v₁ ∈ Set.Ico 0 (decoupledLimitingSpeed M), ((M_imp v₁).det).re ≤ 0) ∧
    ((∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧
        (decoupledMicroImpedanceN M k v).det = 0) ↔
      0 ≤ ((decoupledMicroImpedanceN M k 0).det).re ∧
        ∃ v₁ ∈ Set.Ico 0 (decoupledLimitingSpeed M),
          ((decoupledMicroImpedanceN M k v₁).det).re ≤ 0) ∧
    (∀ vStar ∈ Set.Ico 0 (decoupledLimitingSpeed M), (M_imp vStar).det = 0 →
      ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M),
        ((M_imp v).PosDef ↔ v < vStar) ∧ (vStar < v → ((M_imp v).det).re < 0)) := by
  dsimp only
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, _, _, _⟩
  have hμe := ((CosseratMaterial.hasDecoupledWaveConditions_iff M).mp hDW).2.1
  have hvHat : 0 < decoupledLimitingSpeed M := decoupledLimitingSpeed_pos hI hDW
  have hrot : ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M),
      Matrix.IsRotationalPosDef (loveMatrixX M k) (loveMatrixY M k)
        (loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun v hv ↦ by
    rw [← loveShiftedZ_def]
    exact isRotationalPosDef_love_of_lt_decoupledLimitingSpeed hI hDW hμc hk.ne' hv.1 hv.2
  have hM_eq : ∀ v : ℝ,
      Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v) =
        Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
          (loveMatrixZ M k - (k ^ 2 * v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun v ↦ by
    rw [loveShiftedZ_def]
  have huniq : ∀ u ∈ Set.Ico 0 (decoupledLimitingSpeed M),
      ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M),
      (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k u)).det = 0 →
      (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k) (loveShiftedZ M k v)).det = 0 →
      u = v := by
    intro u hu v hv hdu hdv
    rw [hM_eq] at hdu hdv
    exact Matrix.subsingleton_secular_roots_fin3 hk.ne' Matrix.PosDef.one hrot hu hv hdu hdv
  have hiff_M :
      (∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧
        (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
          (loveShiftedZ M k v)).det = 0) ↔
      0 ≤ ((Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
        (loveShiftedZ M k 0)).det).re ∧
      ∃ v₁ ∈ Set.Ico 0 (decoupledLimitingSpeed M),
        ((Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
          (loveShiftedZ M k v₁)).det).re ≤ 0 := by
    simp_rw [hM_eq]
    exact Matrix.existsUnique_secular_root_fin3_iff hvHat hk.ne' Matrix.PosDef.one hrot
  have hre_rel : ∀ v ∈ Set.Ico 0 (decoupledLimitingSpeed M),
      ∃ s : ℝ, 0 < s ∧
        ((Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
          (loveShiftedZ M k v)).det).re = s * ((decoupledMicroImpedanceN M k v).det).re := by
    intro v hv
    have hv_cT := hv.2.trans_le (decoupledLimitingSpeed_le_classicShearSpeed M)
    have hv_sq : v ^ 2 < M.μ_e / M.ρ := by
      have h := pow_lt_pow_left₀ hv_cT hv.1 (by norm_num : 2 ≠ 0)
      rwa [classicShearSpeed_sq hμe.le hρ.le] at h
    have hμv_pos : 0 < M.μ_e - M.ρ * v ^ 2 := by
      have := (lt_div_iff₀ hρ).mp hv_sq; linarith
    refine ⟨(k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)),
      mul_pos (div_pos (sq_pos_of_ne_zero hk.ne') hρ) (Real.sqrt_pos.mpr (mul_pos hμe hμv_pos)),
      ?_⟩
    rw [surfaceImpedance_love_eq_blockDiag12_of_μ_c_eq_zero hI hDW hμc hk.ne' hv.1 hv.2,
      blockDiag12_det, surfaceImpedance_decoupledMacro_eq hμe hρ hk.ne' hv.1 hv_cT,
      Matrix.det_fin_one, Matrix.of_apply]
    exact Complex.re_ofReal_mul
      ((k ^ 2 / M.ρ) * Real.sqrt (M.μ_e * (M.μ_e - M.ρ * v ^ 2)))
      (decoupledMicroImpedanceN M k v).det
  have hiff_N :
      (∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧
        (decoupledMicroImpedanceN M k v).det = 0) ↔
      0 ≤ ((decoupledMicroImpedanceN M k 0).det).re ∧
      ∃ v₁ ∈ Set.Ico 0 (decoupledLimitingSpeed M),
        ((decoupledMicroImpedanceN M k v₁).det).re ≤ 0 := by
    have hex_congr :
        (∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧
          (decoupledMicroImpedanceN M k v).det = 0) ↔
        (∃! v : ℝ, v ∈ Set.Ico 0 (decoupledLimitingSpeed M) ∧
          (Matrix.surfaceImpedance (loveMatrixX M k) (loveMatrixY M k)
            (loveShiftedZ M k v)).det = 0) := by
      refine existsUnique_congr fun v ↦ and_congr_right fun hv ↦ ?_
      exact (surfaceImpedance_love_det_eq_zero_iff_of_μ_c_eq_zero hI hDW hμc hk.ne' hv.1 hv.2).symm
    rw [hex_congr, hiff_M]
    obtain ⟨s₀, hs₀_pos, hs₀_eq⟩ := hre_rel 0 ⟨le_rfl, hvHat⟩
    refine and_congr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ ⟨?_, ?_⟩
    · rw [hs₀_eq] at h0; exact nonneg_of_mul_nonneg_right h0 hs₀_pos
    · rw [hs₀_eq]; exact mul_nonneg hs₀_pos.le h0
    · rintro ⟨v₁, hv₁, hle⟩
      obtain ⟨s₁, hs₁_pos, hs₁_eq⟩ := hre_rel v₁ hv₁
      rw [hs₁_eq] at hle
      exact ⟨v₁, hv₁, nonpos_of_mul_nonpos_right hle hs₁_pos⟩
    · rintro ⟨v₁, hv₁, hle⟩
      obtain ⟨s₁, hs₁_pos, hs₁_eq⟩ := hre_rel v₁ hv₁
      exact ⟨v₁, hv₁, hs₁_eq.symm ▸ mul_nonpos_of_nonneg_of_nonpos hs₁_pos.le hle⟩
  refine ⟨huniq, hiff_M, hiff_N, fun vStar hvStar hdetStar v hv ↦ ?_⟩
  rw [hM_eq vStar] at hdetStar
  rw [hM_eq v]
  exact ⟨Matrix.posDef_surfaceImpedance_iff_lt_secular_root_fin3 hk.ne' Matrix.PosDef.one hrot
      hvStar hdetStar hv,
    Matrix.re_det_surfaceImpedance_lt_zero_of_gt_secular_root_fin3 hk.ne' Matrix.PosDef.one hrot
      hvStar hdetStar hv⟩

/-- **Witness for Eq. (6.19) (`arXiv:2505.11103v2`, Section 6, lines 1153–1155)**: at
`μ_e = 4`, `μ_c = 0`, `ρ = 1`, `k = 2`, `v = 1` (`0 ≤ 1 < classicShearSpeed = 2`), the `(0, 0)`
surface-impedance entry disagrees with the printed formula in Eq. (6.19) for every complex
square root `z` of `ρ v² - μ_e`. -/
theorem counterexample_printed_notz_formula :
    let M₀ : CosseratMaterial := { unitCosseratMaterial with μ_e := 4, μ_c := 0, ρ := 1 }
    M₀.HasPositiveInertia ∧ M₀.HasDecoupledWaveConditions ∧ (1 : ℝ) < decoupledLimitingSpeed M₀ ∧
    ∀ z : ℂ, z ^ 2 = ((M₀.ρ * (1 : ℝ) ^ 2 - M₀.μ_e : ℝ) : ℂ) →
      Matrix.surfaceImpedance (loveMatrixX M₀ 2) (loveMatrixY M₀ 2) (loveShiftedZ M₀ 2 1) 0 0 ≠
        (2 * Complex.I * (2 : ℂ) ^ 2 * (Real.sqrt M₀.μ_e : ℂ) * z) /
          ((M₀.ρ : ℂ) * (2 * (M₀.μ_e : ℂ) - (M₀.ρ : ℂ) * (1 : ℂ) ^ 2 + 2 * (Real.pi : ℂ))) := by
  dsimp only
  set M₀ : CosseratMaterial := { unitCosseratMaterial with μ_e := 4, μ_c := 0, ρ := 1 }
  have hI : M₀.HasPositiveInertia := by norm_num [M₀, CosseratMaterial.hasPositiveInertia_iff]
  have hDW : M₀.HasDecoupledWaveConditions := by
    norm_num [M₀, CosseratMaterial.hasDecoupledWaveConditions_iff]
  have hlim : (1 : ℝ) < decoupledLimitingSpeed M₀ := by
    rw [decoupledLimitingSpeed_def, classicShearSpeed_def, decoupledMicroSpeedC_def]
    simp only [M₀, unitCosseratMaterial_L_c, unitCosseratMaterial_j, unitCosseratMaterial_τ_c,
      unitCosseratMaterial_α₁, unitCosseratMaterial_α₂, unitCosseratMaterial_α₃]
    have h4 : (1 : ℝ) < Real.sqrt (4 / 1) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have h4' : (1 : ℝ) < Real.sqrt (1 ^ 2 / (1 * 1 * 1 ^ 2)) * Real.sqrt (2 + 2) := by
      norm_num; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have h5' : (1 : ℝ) < Real.sqrt (1 ^ 2 / (1 * 1 * 1 ^ 2)) * Real.sqrt (2 * 2 + 1) := by
      norm_num; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact lt_min h4 (lt_min h4' h5')
  refine ⟨hI, hDW, hlim, fun z hz heq ↦ ?_⟩
  rw [surfaceImpedance_love_apply_00_of_μ_c_eq_zero hI hDW rfl (by norm_num) zero_le_one hlim]
    at heq
  have hd_pos : (0 : ℝ) < 7 + 2 * Real.pi := by linarith [Real.pi_pos]
  have hd_ne : ((7 + 2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hz' : z ^ 2 = -3 := by norm_num [M₀] at hz; exact hz
  have hmul : (((4 * Real.sqrt 12 * (7 + 2 * Real.pi) : ℝ) : ℂ)) = 16 * Complex.I * z := by
    have hsqrt4 : Real.sqrt M₀.μ_e = 2 := by
      change Real.sqrt 4 = 2
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4] at heq
    have hden_eq : (M₀.ρ : ℂ) *
        (2 * (M₀.μ_e : ℂ) - (M₀.ρ : ℂ) * (1 : ℂ) ^ 2 + 2 * (Real.pi : ℂ)) =
        ((7 + 2 * Real.pi : ℝ) : ℂ) := by simp [M₀]; ring
    have hlhs_eq : (((2 ^ 2 / M₀.ρ) * Real.sqrt (M₀.μ_e * (M₀.μ_e - M₀.ρ * 1 ^ 2)) : ℝ) : ℂ) =
        ((4 * Real.sqrt 12 : ℝ) : ℂ) := by norm_num [M₀]
    rw [hden_eq, hlhs_eq] at heq
    have h1 := (eq_div_iff hd_ne).mp heq
    push_cast at h1 ⊢; linear_combination h1
  have hsq_c := congrArg (· ^ 2) hmul
  have hrhs_sq : (16 * Complex.I * z) ^ 2 = (768 : ℂ) := by
    calc (16 * Complex.I * z) ^ 2 = 256 * Complex.I ^ 2 * z ^ 2 := by ring
      _ = 768 := by rw [Complex.I_sq, hz']; norm_num
  rw [hrhs_sq] at hsq_c
  have hlhs_sq : (4 * Real.sqrt 12 * (7 + 2 * Real.pi)) ^ 2 = 768 := by
    have h := congrArg Complex.re hsq_c; norm_cast at h
  have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hpi_lb : 7 < 7 + 2 * Real.pi := by linarith [Real.pi_pos]
  nlinarith [sq_nonneg (7 + 2 * Real.pi - 7)]

/-- First microrotation decay radicand root `rA = √(c² - v² / (α₁ + α₂))` (Eq. (6.21)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroRadA (M : CosseratMaterial) (v : ℝ) : ℝ :=
  Real.sqrt (decoupledMicroSpeedC M ^ 2 - v ^ 2 / (M.α₁ + M.α₂))
theorem decoupledMicroRadA_def (M : CosseratMaterial) (v : ℝ) :
    decoupledMicroRadA M v =
      Real.sqrt (decoupledMicroSpeedC M ^ 2 - v ^ 2 / (M.α₁ + M.α₂)) := by rfl

/-- Second microrotation decay radicand root `rB = √(c² - v² / (2 α₁ + α₃))` (Eq. (6.21)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroRadB (M : CosseratMaterial) (v : ℝ) : ℝ :=
  Real.sqrt (decoupledMicroSpeedC M ^ 2 - v ^ 2 / (2 * M.α₁ + M.α₃))
theorem decoupledMicroRadB_def (M : CosseratMaterial) (v : ℝ) :
    decoupledMicroRadB M v =
      Real.sqrt (decoupledMicroSpeedC M ^ 2 - v ^ 2 / (2 * M.α₁ + M.α₃)) := by rfl

/-- Denominator `d = c² - rA rB` entering the closed-form microrotation impedance
(Eq. (6.21)). -/
@[nolint defsWithUnderscore]
noncomputable def decoupledMicroDenom (M : CosseratMaterial) (v : ℝ) : ℝ :=
  decoupledMicroSpeedC M ^ 2 - decoupledMicroRadA M v * decoupledMicroRadB M v
theorem decoupledMicroDenom_def (M : CosseratMaterial) (v : ℝ) :
    decoupledMicroDenom M v =
      decoupledMicroSpeedC M ^ 2 - decoupledMicroRadA M v * decoupledMicroRadB M v := by rfl

/-- Positivity of the radicands in Eq. (6.23) and strict positivity of
`decoupledMicroDenom M v = c² - rA rB` for `0 < v < min (c √(α₁ + α₂)) (c √(2 α₁ + α₃))`
(confirming that the third inequality in Eq. (6.23) is redundant). -/
theorem decoupledMicroRadicands_pos_and_prod_lt {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃)
    {v : ℝ} (hv0 : 0 < v)
    (hv : v < min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) :
    0 < (2 * M.α₁ + M.α₃) * decoupledMicroSpeedC M ^ 2 - v ^ 2 ∧
    0 < (M.α₁ + M.α₂) * decoupledMicroSpeedC M ^ 2 - v ^ 2 ∧
    0 < decoupledMicroRadA M v ∧ 0 < decoupledMicroRadB M v ∧
    0 < decoupledMicroDenom M v := by
  have hc := decoupledMicroSpeedC_pos hI
  rcases lt_min_iff.mp hv with ⟨hvA, hvB⟩
  have hvA_sq : v ^ 2 < decoupledMicroSpeedC M ^ 2 * (M.α₁ + M.α₂) := by
    have h := pow_lt_pow_left₀ hvA hv0.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hα₁₂.le] at h
  have hvB_sq : v ^ 2 < decoupledMicroSpeedC M ^ 2 * (2 * M.α₁ + M.α₃) := by
    have h := pow_lt_pow_left₀ hvB hv0.le (by norm_num : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hα₁₃.le] at h
  have hrA_rad : 0 < decoupledMicroSpeedC M ^ 2 - v ^ 2 / (M.α₁ + M.α₂) :=
    sub_pos.mpr ((div_lt_iff₀ hα₁₂).mpr hvA_sq)
  have hrB_rad : 0 < decoupledMicroSpeedC M ^ 2 - v ^ 2 / (2 * M.α₁ + M.α₃) :=
    sub_pos.mpr ((div_lt_iff₀ hα₁₃).mpr hvB_sq)
  have hrA_pos : 0 < decoupledMicroRadA M v := Real.sqrt_pos.mpr hrA_rad
  have hrB_pos : 0 < decoupledMicroRadB M v := Real.sqrt_pos.mpr hrB_rad
  have hrA_lt : decoupledMicroRadA M v < decoupledMicroSpeedC M :=
    calc decoupledMicroRadA M v
        < Real.sqrt (decoupledMicroSpeedC M ^ 2) :=
          Real.sqrt_lt_sqrt hrA_rad.le (sub_lt_self _ (div_pos (sq_pos_of_pos hv0) hα₁₂))
      _ = decoupledMicroSpeedC M := Real.sqrt_sq hc.le
  have hrB_lt : decoupledMicroRadB M v < decoupledMicroSpeedC M :=
    calc decoupledMicroRadB M v
        < Real.sqrt (decoupledMicroSpeedC M ^ 2) :=
          Real.sqrt_lt_sqrt hrB_rad.le (sub_lt_self _ (div_pos (sq_pos_of_pos hv0) hα₁₃))
      _ = decoupledMicroSpeedC M := Real.sqrt_sq hc.le
  have hprod : decoupledMicroRadA M v * decoupledMicroRadB M v < decoupledMicroSpeedC M ^ 2 := by
    rw [sq]; exact mul_lt_mul'' hrA_lt hrB_lt hrA_pos.le hrB_pos.le
  exact ⟨by linarith, by linarith, hrA_pos, hrB_pos, sub_pos.mpr hprod⟩

/-- **Exact closed-form `2 × 2` microrotation surface impedance** (Eq. (6.21) repaired): for
`k ≠ 0` and `0 < v < min (c √(α₁ + α₂)) (c √(2 α₁ + α₃))`, `decoupledMicroImpedanceN M k v` is
given explicitly in terms of `c`, `rA`, `rB`, and `d = c² - rA rB` via Fu–Mielke quadratic
uniqueness. -/
theorem decoupledMicroImpedanceN_eq_closedForm {M : CosseratMaterial}
    (hI : M.HasPositiveInertia) (hα₁₂ : 0 < M.α₁ + M.α₂) (hα₁₃ : 0 < 2 * M.α₁ + M.α₃)
    {k v : ℝ} (hk : k ≠ 0) (hv0 : 0 < v)
    (hv : v < min (decoupledMicroSpeedC M * Real.sqrt (M.α₁ + M.α₂))
      (decoupledMicroSpeedC M * Real.sqrt (2 * M.α₁ + M.α₃))) :
    decoupledMicroImpedanceN M k v =
      ((k ^ 2 / decoupledMicroDenom M v : ℝ) : ℂ) •
        Matrix.of
          ![![((decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadB M v : ℝ) : ℂ),
              -Complex.I *
                ((decoupledMicroSpeedC M ^ 2 *
                  (2 * M.α₁ * decoupledMicroDenom M v - v ^ 2) : ℝ) : ℂ)],
            ![Complex.I *
                ((decoupledMicroSpeedC M ^ 2 *
                  (2 * M.α₁ * decoupledMicroDenom M v - v ^ 2) : ℝ) : ℂ),
              ((decoupledMicroSpeedC M * v ^ 2 * decoupledMicroRadA M v : ℝ) : ℂ)]] := by
  have hrot := isRotationalPosDef_decoupledMicro hI hα₁₂ hα₁₃ hk hv0.le hv
  obtain ⟨hB_pos, hA_pos, hrA_pos, hrB_pos, hd_pos⟩ :=
    decoupledMicroRadicands_pos_and_prod_lt hI hα₁₂ hα₁₃ hv0 hv
  rcases (CosseratMaterial.hasPositiveInertia_iff M).mp hI with ⟨hρ, hj, _, hτ⟩
  have hden_inertia : M.ρ * M.j * M.τ_c ^ 2 ≠ 0 := by positivity
  set c := decoupledMicroSpeedC M
  set rA := decoupledMicroRadA M v
  set rB := decoupledMicroRadB M v
  set d := decoupledMicroDenom M v
  have hc_pos : 0 < c := decoupledMicroSpeedC_pos hI
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hc2 : c ^ 2 = M.L_c ^ 2 / (M.ρ * M.j * M.τ_c ^ 2) := decoupledMicroSpeedC_sq hI
  have hd_eq : d = c ^ 2 - rA * rB := rfl
  have hrA_sq : (M.α₁ + M.α₂) * (c ^ 2 - rA ^ 2) = v ^ 2 := by
    have hlt : v ^ 2 / (M.α₁ + M.α₂) < c ^ 2 := (div_lt_iff₀ hα₁₂).mpr (by linarith)
    rw [show rA ^ 2 = c ^ 2 - v ^ 2 / (M.α₁ + M.α₂) from Real.sq_sqrt (by linarith)]
    field_simp [hα₁₂.ne']; ring
  have hrB_sq : (2 * M.α₁ + M.α₃) * (c ^ 2 - rB ^ 2) = v ^ 2 := by
    have hlt : v ^ 2 / (2 * M.α₁ + M.α₃) < c ^ 2 := (div_lt_iff₀ hα₁₃).mpr (by linarith)
    rw [show rB ^ 2 = c ^ 2 - v ^ 2 / (2 * M.α₁ + M.α₃) from Real.sq_sqrt (by linarith)]
    field_simp [hα₁₃.ne']; ring
  let E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of
      ![![(((c ^ 2 - rA ^ 2) * rB / (c * d) : ℝ) : ℂ),
          Complex.I * ((rA * (rB - rA) / d : ℝ) : ℂ)],
        ![Complex.I * ((rB * (rB - rA) / d : ℝ) : ℂ),
          (((c ^ 2 - rB ^ 2) * rA / (c * d) : ℝ) : ℂ)]]
  have hE_tr : E 0 0 + E 1 1 = (((rA + rB) / c : ℝ) : ℂ) := by
    have htr_r : (c ^ 2 - rA ^ 2) * rB / (c * d) + (c ^ 2 - rB ^ 2) * rA / (c * d) =
        (rA + rB) / c := by field_simp [hc_pos.ne', hd_pos.ne']; rw [hd_eq]; ring
    dsimp [E]; exact_mod_cast htr_r
  have hE_det : E 0 0 * E 1 1 - E 0 1 * E 1 0 = (((rA * rB) / c ^ 2 : ℝ) : ℂ) := by
    have hdet_r : (c ^ 2 - rA ^ 2) * rB / (c * d) * ((c ^ 2 - rB ^ 2) * rA / (c * d)) +
        (rA * (rB - rA) / d) * (rB * (rB - rA) / d) = (rA * rB) / c ^ 2 := by
      field_simp [hc_pos.ne', hd_pos.ne']; rw [hd_eq]; ring
    dsimp [E]
    rw [show (Complex.I * ((rA * (rB - rA) / d : ℝ) : ℂ)) *
        (Complex.I * ((rB * (rB - rA) / d : ℝ) : ℂ)) =
        -(((rA * (rB - rA) / d : ℝ) : ℂ) * ((rB * (rB - rA) / d : ℝ) : ℂ)) by
      linear_combination ((rA * (rB - rA) / d : ℝ) : ℂ) *
        ((rB * (rB - rA) / d : ℝ) : ℂ) * Complex.I_sq, sub_neg_eq_add]
    exact_mod_cast hdet_r
  have hE_cayley : E ^ 2 =
      (((rA + rB) / c : ℝ) : ℂ) • E - (((rA * rB) / c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [← hE_tr, ← hE_det]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hT00 : decoupledMicroT M k 0 0 = k ^ 2 * c ^ 2 * (M.α₁ + M.α₂) := by
    rw [decoupledMicroT_apply_00, hc2]; ring
  have hT11 : decoupledMicroT M k 1 1 = k ^ 2 * c ^ 2 * (2 * M.α₁ + M.α₃) := by
    rw [decoupledMicroT_apply_11, hc2]; ring
  have hQ00 : decoupledMicroQ M k v 0 0 = k ^ 2 * (c ^ 2 * (2 * M.α₁ + M.α₃) - v ^ 2) := by
    rw [decoupledMicroQ_apply_00, hc2]; ring
  have hQ11 : decoupledMicroQ M k v 1 1 = k ^ 2 * (c ^ 2 * (M.α₁ + M.α₂) - v ^ 2) := by
    rw [decoupledMicroQ_apply_11, hc2]; ring
  have hR01 : decoupledMicroR M k 0 1 = k ^ 2 * c ^ 2 * M.α₃ := by
    rw [decoupledMicroR_apply_01, hc2]; field_simp [hden_inertia]
  have hR10 : decoupledMicroR M k 1 0 = k ^ 2 * c ^ 2 * (M.α₁ - M.α₂) := by
    rw [decoupledMicroR_apply_10, hc2]; field_simp [hden_inertia]
  have haC : ((M.α₁ + M.α₂ : ℝ) : ℂ) * ((c ^ 2 - rA ^ 2 : ℝ) : ℂ) = (v : ℂ) ^ 2 := by
    exact_mod_cast hrA_sq
  have hbC : ((2 * M.α₁ + M.α₃ : ℝ) : ℂ) * ((c ^ 2 - rB ^ 2 : ℝ) : ℂ) = (v : ℂ) ^ 2 := by
    exact_mod_cast hrB_sq
  push_cast at haC hbC
  have hI_mul : ∀ x y : ℂ, Complex.I * (x * (Complex.I * y)) = -(x * y) := fun x y ↦ by
    linear_combination x * y * Complex.I_sq
  have hE_gen : E =
      Matrix.surfaceDecayGenerator (decoupledMicroT M k) (decoupledMicroR M k)
        (decoupledMicroQ M k v) := by
    refine hrot.eq_surfaceDecayGenerator_of_quadratic_eq (fun μ hμ ↦ ?_) ?_
    · rw [mem_spectrum_matrix_iff_det_eq_zero, Matrix.det_fin_two] at hμ
      have hpoly : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 0 0 *
            (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 1 1 -
          (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 0 1 *
            (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 1 0 =
          (μ - ((rA / c : ℝ) : ℂ)) * (μ - ((rB / c : ℝ) : ℂ)) := by
        calc (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 0 0 *
              (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 1 1 -
            (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 0 1 *
              (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - E) 1 0
            = (μ - E 0 0) * (μ - E 1 1) - (-E 0 1) * (-E 1 0) := by simp
          _ = μ ^ 2 - (E 0 0 + E 1 1) * μ + (E 0 0 * E 1 1 - E 0 1 * E 1 0) := by ring
          _ = (μ - ((rA / c : ℝ) : ℂ)) * (μ - ((rB / c : ℝ) : ℂ)) := by
            rw [hE_tr, hE_det]; push_cast; ring
      rw [hpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl <;> rw [Complex.ofReal_re]
      · exact div_pos hrA_pos hc_pos
      · exact div_pos hrB_pos hc_pos
    · rw [hE_cayley]
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hT00, hQ00, hR01, hR10, hI_mul, E]
        field_simp [hc_ne, hd_ne]; rw [hd_eq]; push_cast
        linear_combination (k : ℂ) ^ 2 * (rA : ℂ) * (rB : ℂ) * haC -
          (k : ℂ) ^ 2 * (c : ℂ) ^ 2 * hbC
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hT00, hR01, hR10, E]
        field_simp [hc_ne, hd_ne]; rw [hd_eq]; push_cast
        linear_combination (k : ℂ) ^ 2 * (c : ℂ) * (rA : ℂ) * Complex.I * (haC - hbC)
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hT11, hR01, hR10, E]
        field_simp [hc_ne, hd_ne]; rw [hd_eq]; push_cast
        linear_combination (k : ℂ) ^ 2 * (c : ℂ) * (rB : ℂ) * Complex.I * (haC - hbC)
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hT11, hQ11, hR01, hR10, hI_mul, E]
        field_simp [hc_ne, hd_ne]; rw [hd_eq]; push_cast
        linear_combination (k : ℂ) ^ 2 * (rA : ℂ) * (rB : ℂ) * hbC -
          (k : ℂ) ^ 2 * (c : ℂ) ^ 2 * haC
  rw [decoupledMicroImpedanceN_def,
    Matrix.surfaceImpedance_eq_mul_surfaceDecayGenerator hrot.posDef_left, ← hE_gen]
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hT00, E]
    field_simp [hc_ne, hd_ne]
    linear_combination haC
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hT00, hR10, E]
    field_simp [hd_ne]; rw [hd_eq]; push_cast
    linear_combination haC
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hT11, hR01, E]
    field_simp [hd_ne]; rw [hd_eq]; push_cast
    linear_combination -hbC
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hT11, E]
    field_simp [hc_ne, hd_ne]
    linear_combination hbC

end Papers.arxiv_2505_11103
