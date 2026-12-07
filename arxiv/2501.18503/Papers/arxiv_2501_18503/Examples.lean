module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulan Zhang, Kamil A. Khan, "New
   complementarity formulations for root-finding and optimization of piecewise-affine functions
   in abs-normal form", arXiv:2501.18503, https://arxiv.org/abs/2501.18503v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18503.Horizon
public import Papers.arxiv_2501_18503.Optimization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Root-Finding, Optimization, and Horizon Examples in Abs-Normal Form

This module formalizes and verifies the concrete worked examples from the source paper:

1. **Abs-normal form construction, auxiliary matrices, and global-minimum verification
   (Examples 1 and 2, and Section 4.2 illustration)**:
   `exConstructionANF` for `f(x) = x + |2|3x + 4| - 5| + 6|7x - 8|`, verifying its exact
   evaluation, its auxiliary vectors and matrices
   (`c̃`, `Z̃`, `L̃`, `b̃`, `J̃`, `Ỹ`, `č`, `Š`), and infeasibility of its auxiliary MLCP
   (certifying existence of a global minimum).
2. **Horizon function illustration (Equation (10) / Figure 1)**:
   `horizonIllustrationANF` for `f(x) = x + |2|x - 2| - 10| + 20`, verifying
   `f^∞(ξ) = ξ + 2|ξ|`.
3. **Two-dimensional root-finding example (Example 3)**:
   `exRootFindingANF` for `f₁(x₁, x₂) = ||x₁ + 2| + x₂ - 1| - x₂ - 1`,
   `f₂(x₁, x₂) = |x₁ + 2| + 2x₂ - 1`, verifying the root `(x₁, x₂) = (0, -1/2)`.
4. **Three-dimensional optimization example (Example 4)**:
   `exOptimizationANF` for `f(x₁, x₂, x₃) = |x₁ + |2x₂ - 1|| + |3 + x₃|`, verifying the
   global minimum `x* = (0, 1/2, -3)`.
5. **Scalable nested absolute-value optimization family (Example 7)**:
   `scalableOptANF n` for `f_n(x) = ||⋯||1000 x₁| + 1000 x₂| + ⋯ + 1000 x_n| + 1`,
   verifying that `0 : Fin n → ℝ` is a global minimum for every `n : ℕ`.

## Main declarations

- `Papers.arxiv_2501_18503.exConstructionANF`, `exConstructionANF_apply`,
  `exConstructionANF_tilde`, `exConstructionANF_check`, `exConstructionANF_exists_global_min`.
- `Papers.arxiv_2501_18503.horizonIllustrationANF`, `horizonIllustrationANF_apply`,
  `horizonIllustrationANF_horizonFun`.
- `Papers.arxiv_2501_18503.exRootFindingANF`, `exRootFindingANF_apply`, `exRootFindingANF_root`.
- `Papers.arxiv_2501_18503.exOptimizationANF`, `exOptimizationANF_apply`,
  `exOptimizationANF_global_min`.
- `Papers.arxiv_2501_18503.scalableOptANF`, `scalableOptANF_global_min`.

## Source correspondence

- `main.tex` (`arXiv:2501.18503v1`), Sections 2.2, 3, 4.2, and 6:
  - Example 1 (`main.tex:199-254`), Example 2 (`main.tex:330-367`), and Section 4.2
    (`main.tex:852-870`): `exConstructionANF`, `exConstructionANF_apply`, `exConstructionANF_tilde`,
    `exConstructionANF_check`, `exConstructionANF_exists_global_min`.
  - Equation (10), Figure 1 (`main.tex:695-705`): `horizonIllustrationANF`,
    `horizonIllustrationANF_apply`, `horizonIllustrationANF_horizonFun`.
  - Example 3 (`main.tex:891-927`): `exRootFindingANF`, `exRootFindingANF_apply`,
    `exRootFindingANF_root`.
  - Example 4 (`main.tex:931-964`): `exOptimizationANF`, `exOptimizationANF_apply`,
    `exOptimizationANF_global_min`.
  - Example 7 (`main.tex:999-1016`): `scalableOptANF`, `scalableOptANF_global_min`.

## Formalization Notes

None.
-/

public section

open Matrix Set

namespace Papers.arxiv_2501_18503

/-! ### Examples 1 and 2: Construction and auxiliary matrices -/

section ExampleConstruction

/-- Abs-normal form of `f(x) = x + |2|3x + 4| - 5| + 6|7x - 8|` (`n = 1, m = 1, s = 3`). -/
def exConstructionANF : AbsNormalForm 1 1 3 :=
  AbsNormalForm.ofMatrices
    ![4, -5, -8]
    ![0]
    (Matrix.of ![![3], ![0], ![7]])
    (Matrix.of ![![0, 0, 0], ![2, 0, 0], ![0, 0, 0]])
    (Matrix.of ![![1]])
    (Matrix.of ![![0, 1, 6]])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private theorem exConstructionANF_c : exConstructionANF.c = ![4, -5, -8] := rfl
private theorem exConstructionANF_b : exConstructionANF.b = ![0] := rfl
private theorem exConstructionANF_Z : exConstructionANF.Z = Matrix.of ![![3], ![0], ![7]] := rfl
private theorem exConstructionANF_L :
    exConstructionANF.L = Matrix.of ![![0, 0, 0], ![2, 0, 0], ![0, 0, 0]] := rfl
private theorem exConstructionANF_J : exConstructionANF.J = Matrix.of ![![1]] := rfl
private theorem exConstructionANF_Y : exConstructionANF.Y = Matrix.of ![![0, 1, 6]] := rfl

/-- Exact evaluation `exConstructionANF.f ![x] 0 = x + |2|3x + 4| - 5| + 6|7x - 8|`. -/
theorem exConstructionANF_apply (x : ℝ) :
    exConstructionANF.f ![x] 0 = x + |2 * |3 * x + 4| - 5| + 6 * |7 * x - 8| := by
  have hz : exConstructionANF.z ![x] = ![3 * x + 4, 2 * |3 * x + 4| - 5, 7 * x - 8] := by
    refine (exConstructionANF.z_unique ?_).symm
    ext i
    simp only [exConstructionANF_c, exConstructionANF_Z, exConstructionANF_L, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring
  rw [exConstructionANF.f_eq ![x], hz]
  simp only [exConstructionANF_b, exConstructionANF_J, exConstructionANF_Y, Pi.add_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_three]
  simp
  ring

private lemma exConstructionANF_inv_one_sub_L :
    (1 - exConstructionANF.L)⁻¹ = Matrix.of ![![1, 0, 0], ![2, 1, 0], ![0, 0, 1]] := by
  have hmul : (1 - exConstructionANF.L) * Matrix.of ![![1, 0, 0], ![2, 1, 0], ![0, 0, 1]] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exConstructionANF_L, Matrix.mul_apply, Fin.sum_univ_three]
  exact Matrix.inv_eq_right_inv hmul

/-- Exact auxiliary vectors and matrices `c̃, Z̃, L̃, b̃, J̃, Ỹ` for `exConstructionANF`. -/
theorem exConstructionANF_tilde :
    exConstructionANF.tildeC = ![4, 3, -8] ∧
    exConstructionANF.tildeZ = Matrix.of ![![3], ![6], ![7]] ∧
    exConstructionANF.tildeL = Matrix.of ![![1, 0, 0], ![4, 1, 0], ![0, 0, 1]] ∧
    exConstructionANF.tildeB = ![-45] ∧
    exConstructionANF.tildeJ = Matrix.of ![![49]] ∧
    exConstructionANF.tildeY = Matrix.of ![![4, 2, 12]] := by
  have hinv := exConstructionANF_inv_one_sub_L
  have hc : exConstructionANF.tildeC = ![4, 3, -8] := by
    ext i
    simp only [AbsNormalForm.tildeC_def, hinv]
    fin_cases i <;>
      simp [exConstructionANF_c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hZ : exConstructionANF.tildeZ = Matrix.of ![![3], ![6], ![7]] := by
    ext i j
    simp only [AbsNormalForm.tildeZ_def, hinv]
    fin_cases i <;> fin_cases j <;>
      simp [exConstructionANF_Z, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hL : exConstructionANF.tildeL = Matrix.of ![![1, 0, 0], ![4, 1, 0], ![0, 0, 1]] := by
    ext i j
    simp only [AbsNormalForm.tildeL_def, hinv]
    fin_cases i <;> fin_cases j <;>
      simp [exConstructionANF_L, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hb : exConstructionANF.tildeB = ![-45] := by
    ext i
    simp only [AbsNormalForm.tildeB_def, hc]
    fin_cases i
    simp [exConstructionANF_b, exConstructionANF_Y]
    norm_num
  have hJ : exConstructionANF.tildeJ = Matrix.of ![![49]] := by
    ext i j
    simp only [AbsNormalForm.tildeJ_def, hZ]
    fin_cases i; fin_cases j
    simp [exConstructionANF_J, exConstructionANF_Y]
    norm_num
  have hY : exConstructionANF.tildeY = Matrix.of ![![4, 2, 12]] := by
    ext i j
    simp only [AbsNormalForm.tildeY_def, hL]
    fin_cases i; fin_cases j <;>
      simp [exConstructionANF_Y, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  exact ⟨hc, hZ, hL, hb, hJ, hY⟩

/-- Exact rational LCP vector `č` and matrix `Š` for `exConstructionANF`. -/
theorem exConstructionANF_check :
    exConstructionANF.checkC = ![331 / 49, 417 / 49, -77 / 49] ∧
    exConstructionANF.checkS =
      Matrix.of ![![37 / 49, -6 / 49, -36 / 49],
                  ![172 / 49, 37 / 49, -72 / 49],
                  ![-28 / 49, -14 / 49, -35 / 49]] := by
  obtain ⟨hc, hZ, hL, hb, hJ, hY⟩ := exConstructionANF_tilde
  have hJinv : exConstructionANF.tildeJ⁻¹ = Matrix.of ![![(49 : ℝ)⁻¹]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp [hJ, Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
      (simp [AbsNormalForm.checkC_def, hc, hZ, hb, hJinv, dotProduct]; norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [AbsNormalForm.checkS_def, hL, hZ, hY, hJinv]; norm_num)

/-- Verification via the auxiliary MLCP that `f(x) = x + |2|3x + 4| - 5| + 6|7x - 8|` admits a
global minimum on `ℝ`. -/
theorem exConstructionANF_exists_global_min :
    ∃ xStar : Fin 1 → ℝ, IsMinOn (fun x ↦ exConstructionANF.f x 0) Set.univ xStar := by
  rw [exConstructionANF.exists_isMinOn_iff_not_exists_auxMLCP]
  obtain ⟨_, hZ, hL, _, hJ, hY⟩ := exConstructionANF_tilde
  rintro ⟨ξ, ω, heq, hncp⟩
  rw [Complementarity.isNCPSolution_iff] at hncp
  obtain ⟨hω0, hu0, _⟩ := hncp
  have heq' : 1 + (49 * ξ 0 + (4 * ω 0 + 2 * ω 1 + 12 * ω 2)) = 0 := by
    simpa [hJ, hY, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using heq
  have hu_0 : 0 ≤ 3 * ξ 0 + ω 0 := by
    simpa [hZ, hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hu0 0
  have hu_1 : 0 ≤ 6 * ξ 0 + (4 * ω 0 + ω 1) := by
    simpa [hZ, hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hu0 1
  have hu_2 : 0 ≤ 7 * ξ 0 + ω 2 := by
    simpa [hZ, hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hu0 2
  have hω_0 := hω0 0
  have hω_1 := hω0 1
  have hω_2 := hω0 2
  linarith

end ExampleConstruction

/-! ### Equation (10) / Figure 1: Horizon function illustration -/

section HorizonIllustration

/-- Abs-normal form of `f(x) = x + |2|x - 2| - 10| + 20` (`n = 1, m = 1, s = 2`). -/
def horizonIllustrationANF : AbsNormalForm 1 1 2 :=
  AbsNormalForm.ofMatrices
    ![-2, -10]
    ![20]
    (Matrix.of ![![1], ![0]])
    (Matrix.of ![![0, 0], ![2, 0]])
    (Matrix.of ![![1]])
    (Matrix.of ![![0, 1]])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private theorem horizonIllustrationANF_c : horizonIllustrationANF.c = ![-2, -10] := rfl
private theorem horizonIllustrationANF_b : horizonIllustrationANF.b = ![20] := rfl
private theorem horizonIllustrationANF_Z : horizonIllustrationANF.Z = Matrix.of ![![1], ![0]] := rfl
private theorem horizonIllustrationANF_L :
    horizonIllustrationANF.L = Matrix.of ![![0, 0], ![2, 0]] := rfl
private theorem horizonIllustrationANF_J : horizonIllustrationANF.J = Matrix.of ![![1]] := rfl
private theorem horizonIllustrationANF_Y : horizonIllustrationANF.Y = Matrix.of ![![0, 1]] := rfl

/-- Exact evaluation `horizonIllustrationANF.f ![x] 0 = x + |2|x - 2| - 10| + 20`. -/
theorem horizonIllustrationANF_apply (x : ℝ) :
    horizonIllustrationANF.f ![x] 0 = x + |2 * |x - 2| - 10| + 20 := by
  have hz : horizonIllustrationANF.z ![x] = ![x - 2, 2 * |x - 2| - 10] := by
    refine (horizonIllustrationANF.z_unique ?_).symm
    ext i
    simp only [horizonIllustrationANF_c, horizonIllustrationANF_Z, horizonIllustrationANF_L,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases i <;> simp <;> ring
  rw [horizonIllustrationANF.f_eq ![x], hz]
  simp only [horizonIllustrationANF_b, horizonIllustrationANF_J, horizonIllustrationANF_Y,
    Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
  simp
  ring

/-- Explicit formula `f^∞(ξ) = ξ + 2|ξ|` for `f(x) = x + |2|x - 2| - 10| + 20`. -/
theorem horizonIllustrationANF_horizonFun (ξ : ℝ) :
    horizonFun (fun x ↦ horizonIllustrationANF.f x 0) ![ξ] =
      ((ξ + 2 * |ξ| : ℝ) : EReal) := by
  rw [horizonIllustrationANF.horizonFun_eq_horizonANF ![ξ]]
  congr 1
  have hz : horizonIllustrationANF.horizonANF.z ![ξ] = ![ξ, 2 * |ξ|] := by
    refine (horizonIllustrationANF.horizonANF.z_unique ?_).symm
    ext i
    simp only [AbsNormalForm.horizonANF_c, AbsNormalForm.horizonANF_Z, AbsNormalForm.horizonANF_L,
      horizonIllustrationANF_Z, horizonIllustrationANF_L, Pi.add_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases i <;> simp
  rw [horizonIllustrationANF.horizonANF.f_eq ![ξ], hz]
  simp only [AbsNormalForm.horizonANF_b, AbsNormalForm.horizonANF_J, AbsNormalForm.horizonANF_Y,
    horizonIllustrationANF_J, horizonIllustrationANF_Y, Pi.add_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
  simp

end HorizonIllustration

/-! ### Example 3: Root-finding in two variables -/

section ExampleRootFinding

/-- Abs-normal form of `f₁(x₁, x₂) = ||x₁ + 2| + x₂ - 1| - x₂ - 1`,
`f₂(x₁, x₂) = |x₁ + 2| + 2x₂ - 1` (`n = 2, m = 2, s = 2`). -/
def exRootFindingANF : AbsNormalForm 2 2 2 :=
  AbsNormalForm.ofMatrices
    ![2, -1]
    ![-1, -1]
    (Matrix.of ![![1, 0], ![0, 1]])
    (Matrix.of ![![0, 0], ![1, 0]])
    (Matrix.of ![![0, -1], ![0, 2]])
    (Matrix.of ![![0, 1], ![1, 0]])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private theorem exRootFindingANF_c : exRootFindingANF.c = ![2, -1] := rfl
private theorem exRootFindingANF_b : exRootFindingANF.b = ![-1, -1] := rfl
private theorem exRootFindingANF_Z : exRootFindingANF.Z = Matrix.of ![![1, 0], ![0, 1]] := rfl
private theorem exRootFindingANF_L : exRootFindingANF.L = Matrix.of ![![0, 0], ![1, 0]] := rfl
private theorem exRootFindingANF_J : exRootFindingANF.J = Matrix.of ![![0, -1], ![0, 2]] := rfl
private theorem exRootFindingANF_Y : exRootFindingANF.Y = Matrix.of ![![0, 1], ![1, 0]] := rfl

/-- Exact evaluation of `exRootFindingANF.f ![x₁, x₂]`. -/
theorem exRootFindingANF_apply (x₁ x₂ : ℝ) :
    exRootFindingANF.f ![x₁, x₂] 0 = |(|x₁ + 2| + x₂ - 1)| - x₂ - 1 ∧
    exRootFindingANF.f ![x₁, x₂] 1 = |x₁ + 2| + 2 * x₂ - 1 := by
  have hz : exRootFindingANF.z ![x₁, x₂] = ![x₁ + 2, |x₁ + 2| + x₂ - 1] := by
    refine (exRootFindingANF.z_unique ?_).symm
    ext i
    simp only [exRootFindingANF_c, exRootFindingANF_Z, exRootFindingANF_L, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp <;> ring
  rw [exRootFindingANF.f_eq ![x₁, x₂], hz]
  simp only [exRootFindingANF_b, exRootFindingANF_J, exRootFindingANF_Y, Pi.add_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩ <;> simp <;> ring

/-- Verification that `(x₁, x₂) = (0, -1/2)` is a root of `exRootFindingANF.f`. -/
theorem exRootFindingANF_root : exRootFindingANF.f ![0, -1 / 2] = 0 := by
  obtain ⟨h0, h1⟩ := exRootFindingANF_apply 0 (-1 / 2)
  ext i
  fin_cases i
  · change exRootFindingANF.f ![0, -1 / 2] 0 = 0
    rw [h0]
    norm_num
  · change exRootFindingANF.f ![0, -1 / 2] 1 = 0
    rw [h1]
    norm_num

end ExampleRootFinding

/-! ### Example 4: Three-variable global optimization -/

section ExampleOptimization

/-- Abs-normal form of `f(x₁, x₂, x₃) = |x₁ + |2x₂ - 1|| + |3 + x₃|`
(`n = 3, m = 1, s = 3`). -/
def exOptimizationANF : AbsNormalForm 3 1 3 :=
  AbsNormalForm.ofMatrices
    ![-1, 0, 3]
    ![0]
    (Matrix.of ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1]])
    (Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]])
    (Matrix.of ![![0, 0, 0]])
    (Matrix.of ![![0, 1, 1]])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

private theorem exOptimizationANF_c : exOptimizationANF.c = ![-1, 0, 3] := rfl
private theorem exOptimizationANF_b : exOptimizationANF.b = ![0] := rfl
private theorem exOptimizationANF_Z :
    exOptimizationANF.Z = Matrix.of ![![0, 2, 0], ![1, 0, 0], ![0, 0, 1]] := rfl
private theorem exOptimizationANF_L :
    exOptimizationANF.L = Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]] := rfl
private theorem exOptimizationANF_J : exOptimizationANF.J = Matrix.of ![![0, 0, 0]] := rfl
private theorem exOptimizationANF_Y : exOptimizationANF.Y = Matrix.of ![![0, 1, 1]] := rfl

/-- Exact evaluation `exOptimizationANF.f ![x₁, x₂, x₃] 0 = |x₁ + |2x₂ - 1|| + |3 + x₃|`.
-/
theorem exOptimizationANF_apply (x₁ x₂ x₃ : ℝ) :
    exOptimizationANF.f ![x₁, x₂, x₃] 0 = |x₁ + (|2 * x₂ - 1|)| + |3 + x₃| := by
  have hz :
      exOptimizationANF.z ![x₁, x₂, x₃] = ![2 * x₂ - 1, x₁ + (|2 * x₂ - 1|), 3 + x₃] := by
    refine (exOptimizationANF.z_unique ?_).symm
    ext i
    simp only [exOptimizationANF_c, exOptimizationANF_Z, exOptimizationANF_L, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp; ring
  rw [exOptimizationANF.f_eq ![x₁, x₂, x₃], hz]
  simp only [exOptimizationANF_b, exOptimizationANF_J, exOptimizationANF_Y, Pi.add_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp

/-- Verification that `x* = (0, 1/2, -3)` is a global minimum of `exOptimizationANF` with
optimal value `0`. -/
theorem exOptimizationANF_global_min :
    IsMinOn (fun x ↦ exOptimizationANF.f x 0) Set.univ ![0, 1 / 2, -3] := by
  rw [isMinOn_univ_iff]
  intro x
  have hx : x = ![x 0, x 1, x 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hx, exOptimizationANF_apply, exOptimizationANF_apply]
  have h1 : 0 ≤ |x 0 + (|2 * x 1 - 1|)| := abs_nonneg _
  have h2 : 0 ≤ |3 + x 2| := abs_nonneg _
  norm_num
  linarith

end ExampleOptimization

/-! ### Example 7: Scalable nested absolute-value optimization family -/

section ExampleScalableOptimization

/-- `n`-dimensional abs-normal form (`s = n, m = 1`) for the nested absolute-value objective
`f_n(x) = ||⋯||1000 x₁| + 1000 x₂| + ⋯ + 1000 x_n| + 1`. -/
def scalableOptANF (n : ℕ) : AbsNormalForm n 1 n :=
  AbsNormalForm.ofMatrices
    0
    ![1]
    (Matrix.diagonal fun _ ↦ 1000)
    (Matrix.of fun i j ↦ if j.1 + 1 = i.1 then 1 else 0)
    0
    (Matrix.of fun _ j ↦ if j.1 + 1 = n then 1 else 0)
    (fun i j hij ↦ by
      simp only [Matrix.of_apply]
      split_ifs with h
      · omega
      · rfl)

private theorem scalableOptANF_c (n : ℕ) : (scalableOptANF n).c = 0 := rfl
private theorem scalableOptANF_b (n : ℕ) : (scalableOptANF n).b = ![1] := rfl
private theorem scalableOptANF_Z (n : ℕ) :
    (scalableOptANF n).Z = Matrix.diagonal fun _ ↦ 1000 := rfl
private theorem scalableOptANF_L (n : ℕ) :
    (scalableOptANF n).L = Matrix.of fun i j ↦ if j.1 + 1 = i.1 then 1 else 0 := rfl
private theorem scalableOptANF_J (n : ℕ) : (scalableOptANF n).J = 0 := rfl
private theorem scalableOptANF_Y (n : ℕ) :
    (scalableOptANF n).Y = Matrix.of fun _ j ↦ if j.1 + 1 = n then 1 else 0 := rfl

/-- For every `n : ℕ`, `0 : Fin n → ℝ` is a global minimum of `scalableOptANF n` with value
`1`. -/
theorem scalableOptANF_global_min (n : ℕ) :
    IsMinOn (fun x ↦ (scalableOptANF n).f x 0) Set.univ 0 := by
  rw [isMinOn_univ_iff]
  intro x
  set M := scalableOptANF n
  have hz0 : M.z 0 = 0 := by
    refine (M.z_unique ?_).symm
    ext i
    simp [M, scalableOptANF_c, scalableOptANF_Z, scalableOptANF_L, Matrix.mulVec, dotProduct]
  have hf0 : M.f 0 0 = 1 := by
    rw [M.f_eq 0, hz0]
    simp [M, scalableOptANF_b, scalableOptANF_J, scalableOptANF_Y, Matrix.mulVec, dotProduct]
  rw [hf0, M.f_eq x]
  have hval : (M.b + M.J *ᵥ x + M.Y *ᵥ fun j ↦ |M.z x j|) 0 =
      1 + ∑ j : Fin n, (if j.1 + 1 = n then (1 : ℝ) else 0) * |M.z x j| := by
    simp only [M, scalableOptANF_b, scalableOptANF_J, scalableOptANF_Y, Pi.add_apply,
      Matrix.zero_mulVec, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero]
  rw [hval]
  have hsum_nonneg :
      0 ≤ ∑ j : Fin n, (if j.1 + 1 = n then (1 : ℝ) else 0) * |M.z x j| := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (abs_nonneg _)
    split_ifs <;> norm_num
  linarith

end ExampleScalableOptimization

end Papers.arxiv_2501_18503
