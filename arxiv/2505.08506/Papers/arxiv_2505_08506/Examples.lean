module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, Trygve Johnsen, "On the
   hull-variation problem of equivalent vector rank metric codes", arXiv:2505.08506 (v2),
   https://arxiv.org/abs/2505.08506v2, DOI: https://doi.org/10.3934/amc.2026005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08506.SelfDualBases
public import Papers.arxiv_2505_08506.HullVariation

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Finite-Field Examples, Matroid Contrast, and Domain Non-Vacuity

This module formalizes the worked finite-field examples, the rank-metric versus Hamming-metric
hull-variation contrast, and joint intended-domain non-vacuity checks from Sections 3 and 4 of
Duy Ho and Trygve Johnsen, *On the hull-variation problem of equivalent vector rank-metric codes*
(`arXiv:2505.08506v2`), under standard Lean axioms:

1. **Worked `[4, 2]_{2^2/2}` hull-`2` to LCD example**: `example1Code` (`C.hullDim = 2`) mapped via
   `M = \mathrm{diag}(Z_2, I_2)` to the equivalent LCD code `example1Code'`.
2. **Worked `[4, 2]_{2^2/2}` hull-`1` to LCD example**: `example2Code` (`C.hullDim = 1`),
   projection-like matrices `P = B^\top (B B^\top)^{-1} B` and `Q = I_3 - P`, scalar evaluation
   `v Q v^\top = 1 + \omega \neq 0`, and upper-unitriangular shear `M` yielding the LCD code
   `example2Code'`.
3. **Rank/matrix hull variation versus binary Hamming invariance**: associated binary matrix codes
   and extended block codes of `example1Code` whose hull dimension drops from `4` to `0` under
   matrix equivalence while staying `4` under every binary monomial equivalence.
4. **Joint-hypothesis witnesses for Sections 3 and 4**: explicit non-degenerate realizations of the
   hypotheses of `exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card` (`F16 / F4`),
   `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim` (`F4 / ZMod 2`),
   `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one`, and the self-dual basis corollaries
   over `F4 / ZMod 2` and `F27 / ZMod 3`.

## Main declarations

* `example1A`, `example1G`, `example1Code`, `example1M`, `example1G'`, `example1Code'`,
  `example1A_mul_transpose`, `finrank_example1Code`, `hullDim_example1Code`,
  `example1G_mul_example1M`, `example1G'_mul_transpose`, `rank_example1G'_mul_transpose`,
  `isVectorRankEquivalent_example1Code`, `hullDim_example1Code'`, `isLCD_example1Code'`: Section 3
  Example 1.
* `example2A`, `example2B`, `example2G`, `example2Code`, `example2M`, `example2P`, `example2Q`,
  `example2v`, `example2G'`, `example2Code'`, `example2A_mul_transpose_add_one`,
  `example2A_mul_example2B_transpose`, `example2B_mul_transpose`, `finrank_example2Code`,
  `hullDim_example2Code`, `example2_proj_P_eq`, `example2_proj_Q_eq`, `example2_quad_eval`,
  `example2G_mul_example2M`, `example2G'_mul_transpose`, `det_example2G'_mul_transpose`,
  `rank_example2G'_mul_transpose`, `isVectorRankEquivalent_example2Code`,
  `hullDim_example2Code'`, `isLCD_example2Code'`: Section 3 Example 2.
* `example1AssocMatrixCode`, `example1AssocMatrixCode'`, `example1AssocBlockCode`,
  `example1AssocBlockCode'`, `isMatrixCodeEquivalent_example1AssocMatrixCode`,
  `matrixHullDim_example1AssocMatrixCode`, `matrixHullDim_example1AssocMatrixCode'`,
  `isMatrixLCD_example1AssocMatrixCode'`, `isLinearMatrixEquivalent_example1AssocBlockCode`,
  `hullDim_example1AssocBlockCode`, `hullDim_example1AssocBlockCode'`,
  `hullDim_eq_four_of_isMonomialEquivalent_example1AssocBlockCode`,
  `example1_matrix_vs_hamming_hullDim_contrast`: Remark 4.2 contrast.
* `example1_hullDim_eq_zero_via_main_theorem`,
  `example1_associated_codes_hullDim_zero_via_corollaries`,
  `example2_isLCD_via_hullDim_one_theorem`, `f16_q_gt_3_hull_variation_witness`,
  `f27_odd_char_selfDual_lcd_witness`: joint-hypothesis non-vacuity checks.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 3, Example 1 (lines 585–664): `example1A` through `isLCD_example1Code'`.
  * Section 3, Example 2 (lines 843–943): `example2A` through `isLCD_example2Code'`.
  * Section 4, Remark 4.2 (lines 1047–1054): `example1AssocMatrixCode` through
    `example1_matrix_vs_hamming_hullDim_contrast`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. Worked `[4, 2]_{2^2/2}` hull-`2` to LCD example -/

/-- Symmetric `2 × 2` block `A = [\omega, \omega^2; \omega^2, \omega]` over `F4`. -/
def example1A : Matrix (Fin 2) (Fin 2) F4 :=
  Matrix.of ![![f4Omega, f4Omega ^ 2], ![f4Omega ^ 2, f4Omega]]

/-- Generator matrix `G = [I_2 \mid A]` of the `[4, 2]_{2^2/2}` code `example1Code`. -/
def example1G : Matrix (Fin 2) (Fin 4) F4 :=
  Matrix.of ![![1, 0, f4Omega, f4Omega ^ 2], ![0, 1, f4Omega ^ 2, f4Omega]]

/-- The `[4, 2]_{2^2/2}` vector rank-metric code generated by `example1G`. -/
def example1Code : TauCeti.LinearCode F4 (Fin 4) :=
  example1G.generatedBy

/-- Block-diagonal matrix `M = \mathrm{diag}(Z_2, I_2) \in \mathrm{GL}_4(ZMod 2)`. -/
def example1M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Transformed generator matrix `G' = G M = [Z_2 \mid A]` over `F4`. -/
def example1G' : Matrix (Fin 2) (Fin 4) F4 :=
  Matrix.of ![![1, 0, f4Omega, f4Omega ^ 2], ![1, 1, f4Omega ^ 2, f4Omega]]

/-- The transformed `[4, 2]_{2^2/2}` vector rank-metric code generated by `example1G'`. -/
def example1Code' : TauCeti.LinearCode F4 (Fin 4) :=
  example1G'.generatedBy

private lemma f4_mul_two_eq_zero (x : F4) : 2 * x = 0 := by
  rw [f4_two_eq_zero, zero_mul]

private lemma f4_zero_sub (x : F4) : 0 - x = x := by
  calc 0 - x = x - 2 * x := by ring
    _ = x := by rw [f4_mul_two_eq_zero, sub_zero]

private lemma f4_one_sub (x : F4) : 1 - x = 1 + x := by
  calc 1 - x = 1 + x - 2 * x := by ring
    _ = 1 + x := by rw [f4_mul_two_eq_zero, sub_zero]

/-- Orthogonality relation `A A^\top = I_2` for `example1A`. -/
theorem example1A_mul_transpose : example1A * example1Aᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example1A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  · calc f4Omega * f4Omega + f4Omega ^ 2 * f4Omega ^ 2
        = f4Omega ^ 2 + (f4Omega ^ 2) ^ 2 := by ring
      _ = (f4Omega + 1) + (f4Omega + 1) ^ 2 := by rw [f4Omega_sq]
      _ = (f4Omega + 1) + (f4Omega ^ 2 + 2 * f4Omega + 1) := by ring
      _ = 1 + 2 * (f4Omega + 1) + 2 * f4Omega := by rw [f4Omega_sq]; ring
      _ = 1 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring
  · calc f4Omega * f4Omega ^ 2 + f4Omega ^ 2 * f4Omega
        = 2 * f4Omega ^ 3 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc f4Omega ^ 2 * f4Omega + f4Omega * f4Omega ^ 2
        = 2 * f4Omega ^ 3 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc f4Omega ^ 2 * f4Omega ^ 2 + f4Omega * f4Omega
        = (f4Omega ^ 2) ^ 2 + f4Omega ^ 2 := by ring
      _ = (f4Omega + 1) ^ 2 + (f4Omega + 1) := by rw [f4Omega_sq]
      _ = (f4Omega ^ 2 + 2 * f4Omega + 1) + (f4Omega + 1) := by ring
      _ = 1 + 2 * (f4Omega + 1) + 2 * f4Omega := by rw [f4Omega_sq]; ring
      _ = 1 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring

private lemma linearIndependent_row_example1G : LinearIndependent F4 example1G.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · simpa [example1G, Fin.sum_univ_two] using congrFun hc 0
  · simpa [example1G, Fin.sum_univ_two] using congrFun hc 1

/-- `example1Code` has `F4`-dimension `2`. -/
theorem finrank_example1Code : Module.finrank F4 example1Code = 2 := by
  rw [example1Code,
    ← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy example1G) linearIndependent_row_example1G,
    Fintype.card_fin]

private lemma example1G_mul_transpose : example1G * example1Gᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example1G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.zero_apply, Fin.sum_univ_four, Fin.isValue] <;>
    dsimp
  · calc 1 * 1 + 0 * 0 + f4Omega * f4Omega + f4Omega ^ 2 * f4Omega ^ 2
        = 1 + f4Omega ^ 2 + (f4Omega ^ 2) ^ 2 := by ring
      _ = 1 + (f4Omega + 1) + (f4Omega + 1) ^ 2 := by rw [f4Omega_sq]
      _ = 1 + (f4Omega + 1) + (f4Omega ^ 2 + 2 * f4Omega + 1) := by ring
      _ = 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
      _ = 0 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring
  · calc 1 * 0 + 0 * 1 + f4Omega * f4Omega ^ 2 + f4Omega ^ 2 * f4Omega
        = 2 * f4Omega ^ 3 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc 0 * 1 + 1 * 0 + f4Omega ^ 2 * f4Omega + f4Omega * f4Omega ^ 2
        = 2 * f4Omega ^ 3 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc 0 * 0 + 1 * 1 + f4Omega ^ 2 * f4Omega ^ 2 + f4Omega * f4Omega
        = 1 + (f4Omega ^ 2) ^ 2 + f4Omega ^ 2 := by ring
      _ = 1 + (f4Omega + 1) ^ 2 + (f4Omega + 1) := by rw [f4Omega_sq]
      _ = 1 + (f4Omega ^ 2 + 2 * f4Omega + 1) + (f4Omega + 1) := by ring
      _ = 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
      _ = 0 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring

/-- `example1Code` is self-orthogonal of Euclidean hull dimension `2`. -/
theorem hullDim_example1Code : example1Code.hullDim = 2 := by
  have hhull := hullDim_eq_sub_rank_mul_transpose
    (Matrix.isGeneratorMatrix_generatedBy example1G) linearIndependent_row_example1G
  rw [example1G_mul_transpose, Matrix.rank_zero, Fintype.card_fin] at hhull
  exact hhull

private lemma example1M_mul_self : example1M * example1M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example1M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.isValue] <;>
    decide

private def example1MGL : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) :=
  ⟨example1M, example1M, example1M_mul_self, example1M_mul_self⟩

/-- Right-multiplying `example1G` by `example1M` over `F4` yields `example1G'`. -/
theorem example1G_mul_example1M :
    example1G * example1M.map (algebraMap (ZMod 2) F4) = example1G' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example1G, example1M, example1G', Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit Gram matrix `G' G'^\top = [0, 1; 1, 1]` of `example1G'`. -/
theorem example1G'_mul_transpose :
    example1G' * example1G'ᵀ = Matrix.of ![![0, 1], ![1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example1G', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_four, Fin.isValue] <;>
    dsimp
  · calc 1 * 1 + 0 * 0 + f4Omega * f4Omega + f4Omega ^ 2 * f4Omega ^ 2
        = 1 + f4Omega ^ 2 + (f4Omega ^ 2) ^ 2 := by ring
      _ = 1 + (f4Omega + 1) + (f4Omega + 1) ^ 2 := by rw [f4Omega_sq]
      _ = 1 + (f4Omega + 1) + (f4Omega ^ 2 + 2 * f4Omega + 1) := by ring
      _ = 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
      _ = 0 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring
  · calc 1 * 1 + 0 * 1 + f4Omega * f4Omega ^ 2 + f4Omega ^ 2 * f4Omega
        = 1 + 2 * f4Omega ^ 3 := by ring
      _ = 1 := by rw [f4_mul_two_eq_zero, add_zero]
  · calc 1 * 1 + 1 * 0 + f4Omega ^ 2 * f4Omega + f4Omega * f4Omega ^ 2
        = 1 + 2 * f4Omega ^ 3 := by ring
      _ = 1 := by rw [f4_mul_two_eq_zero, add_zero]
  · calc 1 * 1 + 1 * 1 + f4Omega ^ 2 * f4Omega ^ 2 + f4Omega * f4Omega
        = 2 * 1 + (f4Omega ^ 2) ^ 2 + f4Omega ^ 2 := by ring
      _ = 2 * 1 + (f4Omega + 1) ^ 2 + (f4Omega + 1) := by rw [f4Omega_sq]
      _ = 2 * 1 + (f4Omega ^ 2 + 2 * f4Omega + 1) + (f4Omega + 1) := by ring
      _ = 1 + 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
      _ = 1 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring

/-- The Gram matrix `example1G' * example1G'ᵀ` has full rank `2`. -/
theorem rank_example1G'_mul_transpose : (example1G' * example1G'ᵀ).rank = 2 := by
  rw [example1G'_mul_transpose]
  have hunit : IsUnit (Matrix.of ![![(0 : F4), 1], ![1, 1]]) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp
  rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]

/-- `example1Code` and `example1Code'` are vector rank-equivalent over `ZMod 2`. -/
theorem isVectorRankEquivalent_example1Code :
    IsVectorRankEquivalent (ZMod 2) example1Code example1Code' :=
  isVectorRankEquivalent_of_generatorMatrix_mul (A := example1MGL)
    (Matrix.isGeneratorMatrix_generatedBy example1G)
    (Matrix.isGeneratorMatrix_generatedBy example1G')
    example1G_mul_example1M.symm

private lemma linearIndependent_row_example1G' : LinearIndependent F4 example1G'.row := by
  have hli := (linearIndependent_row_mul_map_algebraMap_iff example1G example1MGL).mpr
    linearIndependent_row_example1G
  rwa [show example1MGL.1 = example1M from rfl, example1G_mul_example1M] at hli

/-- `example1Code'` has Euclidean hull dimension `0`. -/
theorem hullDim_example1Code' : example1Code'.hullDim = 0 := by
  have hhull := hullDim_eq_sub_rank_mul_transpose
    (Matrix.isGeneratorMatrix_generatedBy example1G') linearIndependent_row_example1G'
  rw [rank_example1G'_mul_transpose, Fintype.card_fin] at hhull
  exact hhull

/-- `example1Code'` is a linear complementary dual (LCD) code. -/
theorem isLCD_example1Code' : example1Code'.IsLCD :=
  (Submodule.isLCD_iff_hullDim_eq_zero example1Code').mpr hullDim_example1Code'

/-! ### 2. Worked `[4, 2]_{2^2/2}` hull-`1` to LCD example -/

/-- Top-right `1 × 3` block `A = [\omega, 0, \omega^2]` of `example2G`. -/
def example2A : Matrix (Fin 1) (Fin 3) F4 :=
  Matrix.of ![![f4Omega, 0, f4Omega ^ 2]]

/-- Bottom-right `1 × 3` block `B = [\omega, 0, 1]` of `example2G`. -/
def example2B : Matrix (Fin 1) (Fin 3) F4 :=
  Matrix.of ![![f4Omega, 0, 1]]

/-- Generator matrix `G = [1, \omega, 0, \omega^2; 0, \omega, 0, 1]` of `example2Code`. -/
def example2G : Matrix (Fin 2) (Fin 4) F4 :=
  Matrix.of ![![1, f4Omega, 0, f4Omega ^ 2], ![0, f4Omega, 0, 1]]

/-- The `[4, 2]_{2^2/2}` vector rank-metric code generated by `example2G`. -/
def example2Code : TauCeti.LinearCode F4 (Fin 4) :=
  example2G.generatedBy

/-- Upper unitriangular matrix `M = [1, v; 0, I_3] \in \mathrm{GL}_4(ZMod 2)`
with `v = [1, 0, 0]`. -/
def example2M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Symmetric projection-like matrix `P = B^\top (B B^\top)^{-1} B` over `F4`. -/
def example2P : Matrix (Fin 3) (Fin 3) F4 :=
  Matrix.of ![![f4Omega, 0, 1], ![0, 0, 0], ![1, 0, f4Omega ^ 2]]

/-- Complementary matrix `Q = I_3 - P` over `F4`. -/
def example2Q : Matrix (Fin 3) (Fin 3) F4 :=
  Matrix.of ![![1 + f4Omega, 0, 1], ![0, 1, 0], ![1, 0, 1 + f4Omega ^ 2]]

/-- Binary row vector `v = [1, 0, 0] \in (ZMod 2)^{1 × 3}` witnessing `v Q v^\top \neq 0`. -/
def example2v : Matrix (Fin 1) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 0]]

/-- Transformed generator matrix `G' = G M` of `example2Code'`. -/
def example2G' : Matrix (Fin 2) (Fin 4) F4 :=
  Matrix.of ![![1, f4Omega ^ 2, 0, f4Omega ^ 2], ![0, f4Omega, 0, 1]]

/-- The transformed `[4, 2]_{2^2/2}` vector rank-metric code generated by `example2G'`. -/
def example2Code' : TauCeti.LinearCode F4 (Fin 4) :=
  example2G'.generatedBy

/-- Hull block identity `A A^\top + I_1 = 0` for `example2A`. -/
theorem example2A_mul_transpose_add_one : example2A * example2Aᵀ + 1 = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [example2A, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply, Fin.sum_univ_three, Fin.zero_eta,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
  calc f4Omega * f4Omega + 0 * 0 + f4Omega ^ 2 * f4Omega ^ 2 + 1
      = f4Omega ^ 2 + (f4Omega ^ 2) ^ 2 + 1 := by ring
    _ = (f4Omega + 1) + (f4Omega + 1) ^ 2 + 1 := by rw [f4Omega_sq]
    _ = 1 + (f4Omega ^ 2 + 2 * f4Omega + 1) + (f4Omega + 1) := by ring
    _ = 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
    _ = 0 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring

/-- Block orthogonality `A B^\top = 0` between `example2A` and `example2B`. -/
theorem example2A_mul_example2B_transpose : example2A * example2Bᵀ = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [example2A, example2B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.zero_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc f4Omega * f4Omega + 0 * 0 + f4Omega ^ 2 * 1
      = 2 * f4Omega ^ 2 := by ring
    _ = 0 := f4_mul_two_eq_zero _

/-- Evaluation `B B^\top = [\omega]` for `example2B`. -/
theorem example2B_mul_transpose :
    example2B * example2Bᵀ = Matrix.of ![![f4Omega]] := by
  ext i j
  fin_cases i; fin_cases j
  simp only [example2B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_three, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  calc f4Omega * f4Omega + 0 * 0 + 1 * 1
      = f4Omega ^ 2 + 1 := by ring
    _ = (f4Omega + 1) + 1 := by rw [f4Omega_sq]
    _ = f4Omega + 2 * 1 := by ring
    _ = f4Omega := by rw [f4_mul_two_eq_zero, add_zero]

private lemma linearIndependent_row_example2G : LinearIndependent F4 example2G.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 : c 0 = 0 := by simpa [example2G, Fin.sum_univ_two] using congrFun hc 0
  fin_cases i
  · exact hc0
  · simpa [example2G, Fin.sum_univ_two, hc0] using congrFun hc 3

/-- `example2Code` has `F4`-dimension `2`. -/
theorem finrank_example2Code : Module.finrank F4 example2Code = 2 := by
  rw [example2Code,
    ← TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy example2G) linearIndependent_row_example2G,
    Fintype.card_fin]

private lemma example2G_mul_transpose :
    example2G * example2Gᵀ = Matrix.of ![![0, 0], ![0, f4Omega]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_four, Fin.isValue] <;>
    dsimp
  · calc 1 * 1 + f4Omega * f4Omega + 0 * 0 + f4Omega ^ 2 * f4Omega ^ 2
        = 1 + f4Omega ^ 2 + (f4Omega ^ 2) ^ 2 := by ring
      _ = 1 + (f4Omega + 1) + (f4Omega + 1) ^ 2 := by rw [f4Omega_sq]
      _ = 1 + (f4Omega ^ 2 + 2 * f4Omega + 1) + (f4Omega + 1) := by ring
      _ = 2 * (f4Omega + 1) + 2 * f4Omega + 2 * 1 := by rw [f4Omega_sq]; ring
      _ = 0 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring
  · calc 1 * 0 + f4Omega * f4Omega + 0 * 0 + f4Omega ^ 2 * 1
        = 2 * f4Omega ^ 2 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc 0 * 1 + f4Omega * f4Omega + 0 * 0 + 1 * f4Omega ^ 2
        = 2 * f4Omega ^ 2 := by ring
      _ = 0 := f4_mul_two_eq_zero _
  · calc 0 * 0 + f4Omega * f4Omega + 0 * 0 + 1 * 1
        = f4Omega ^ 2 + 1 := by ring
      _ = (f4Omega + 1) + 1 := by rw [f4Omega_sq]
      _ = f4Omega + 2 * 1 := by ring
      _ = f4Omega := by rw [f4_mul_two_eq_zero, add_zero]

private lemma rank_example2G_mul_transpose : (example2G * example2Gᵀ).rank = 1 := by
  rw [example2G_mul_transpose, Matrix.rank]
  let S : Matrix (Fin 2) (Fin 2) F4 := Matrix.of ![![0, 0], ![0, f4Omega]]
  let e₁ : Fin 2 → F4 := ![0, 1]
  have hrange : LinearMap.range S.mulVecLin = Submodule.span F4 {e₁} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : S.mulVecLin x = (f4Omega * x 1) • e₁ := by
        ext i; fin_cases i <;> simp [S, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![0, f4Omega ^ 2], ?_⟩
      ext i; fin_cases i
      · simp [S, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [S, e₁, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (0 : F4) * 0 + f4Omega * f4Omega ^ 2 = f4Omega ^ 3 := by ring
          _ = 1 := f4Omega_cube
  change Module.finrank F4 (LinearMap.range S.mulVecLin) = 1
  rw [hrange]
  exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 1))

/-- `example2Code` has Euclidean hull dimension `1`. -/
theorem hullDim_example2Code : example2Code.hullDim = 1 := by
  have hhull := hullDim_eq_sub_rank_mul_transpose
    (Matrix.isGeneratorMatrix_generatedBy example2G) linearIndependent_row_example2G
  rw [rank_example2G_mul_transpose, Fintype.card_fin] at hhull
  exact hhull

/-- Explicit evaluation `B^\top (B B^\top)^{-1} B = P` in `example2Code`. -/
theorem example2_proj_P_eq :
    example2Bᵀ * (example2B * example2Bᵀ)⁻¹ * example2B = example2P := by
  rw [example2B_mul_transpose]
  have hinv : (Matrix.of ![![f4Omega]])⁻¹ = Matrix.of ![![f4Omega ^ 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_one,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte]
    calc f4Omega * f4Omega ^ 2 = f4Omega ^ 3 := by ring
      _ = 1 := f4Omega_cube
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2B, example2P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_one, Fin.isValue] <;>
    dsimp
  · calc f4Omega * f4Omega ^ 2 * f4Omega = f4Omega ^ 3 * f4Omega := by ring
      _ = f4Omega := by rw [f4Omega_cube, one_mul]
  · ring
  · calc f4Omega * f4Omega ^ 2 * 1 = f4Omega ^ 3 := by ring
      _ = 1 := f4Omega_cube
  · ring
  · ring
  · ring
  · calc 1 * f4Omega ^ 2 * f4Omega = f4Omega ^ 3 := by ring
      _ = 1 := f4Omega_cube
  · simp
  · simp

/-- Explicit evaluation `I_3 - P = Q` over `F4`. -/
theorem example2_proj_Q_eq : 1 - example2P = example2Q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2P, example2Q, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply] <;>
    dsimp
  · exact f4_one_sub _
  · exact f4_zero_sub _
  · exact f4_zero_sub _
  · exact f4_zero_sub _
  · exact sub_zero _
  · exact f4_zero_sub _
  · exact f4_zero_sub _
  · exact f4_zero_sub _
  · exact f4_one_sub _

/-- Quadratic evaluation `v Q v^\top = [1 + \omega]` with nonzero entry `1 + \omega \neq 0`. -/
theorem example2_quad_eval :
    (example2v.map (algebraMap (ZMod 2) F4) * example2Q *
      (example2v.map (algebraMap (ZMod 2) F4))ᵀ) 0 0 = 1 + f4Omega ∧
      (1 : F4) + f4Omega ≠ 0 := by
  refine ⟨?_, one_add_f4Omega_ne_zero⟩
  simp [example2v, example2Q, Matrix.mul_apply, Fin.sum_univ_three]

private lemma example2M_mul_self : example2M * example2M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_four, Fin.isValue] <;>
    decide

private def example2MGL : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) :=
  ⟨example2M, example2M, example2M_mul_self, example2M_mul_self⟩

/-- Right-multiplying `example2G` by `example2M` over `F4` yields `example2G'`. -/
theorem example2G_mul_example2M :
    example2G * example2M.map (algebraMap (ZMod 2) F4) = example2G' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example2G, example2M, example2G', Matrix.mul_apply, Fin.sum_univ_four, f4Omega_sq,
      add_comm]

/-- Explicit Gram matrix `G' G'^\top = [1, \omega; \omega, \omega]` of `example2G'`. -/
theorem example2G'_mul_transpose :
    example2G' * example2G'ᵀ = Matrix.of ![![1, f4Omega], ![f4Omega, f4Omega]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [example2G', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_four, Fin.isValue] <;>
    dsimp
  · calc 1 * 1 + f4Omega ^ 2 * f4Omega ^ 2 + 0 * 0 + f4Omega ^ 2 * f4Omega ^ 2
        = 1 + 2 * f4Omega ^ 4 := by ring
      _ = 1 := by rw [f4_mul_two_eq_zero, add_zero]
  · calc 1 * 0 + f4Omega ^ 2 * f4Omega + 0 * 0 + f4Omega ^ 2 * 1
        = f4Omega ^ 3 + f4Omega ^ 2 := by ring
      _ = 1 + (f4Omega + 1) := by rw [f4Omega_cube, f4Omega_sq]
      _ = f4Omega + 2 * 1 := by ring
      _ = f4Omega := by rw [f4_mul_two_eq_zero, add_zero]
  · calc 0 * 1 + f4Omega * f4Omega ^ 2 + 0 * 0 + 1 * f4Omega ^ 2
        = f4Omega ^ 3 + f4Omega ^ 2 := by ring
      _ = 1 + (f4Omega + 1) := by rw [f4Omega_cube, f4Omega_sq]
      _ = f4Omega + 2 * 1 := by ring
      _ = f4Omega := by rw [f4_mul_two_eq_zero, add_zero]
  · calc 0 * 0 + f4Omega * f4Omega + 0 * 0 + 1 * 1
        = f4Omega ^ 2 + 1 := by ring
      _ = (f4Omega + 1) + 1 := by rw [f4Omega_sq]
      _ = f4Omega + 2 * 1 := by ring
      _ = f4Omega := by rw [f4_mul_two_eq_zero, add_zero]

/-- Determinant identity `\det(G' G'^\top) = 1` for `example2G'`. -/
theorem det_example2G'_mul_transpose : (example2G' * example2G'ᵀ).det = 1 := by
  rw [example2G'_mul_transpose, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  calc f4Omega - f4Omega * f4Omega
      = f4Omega - f4Omega ^ 2 := by ring
    _ = f4Omega - (f4Omega + 1) := by rw [f4Omega_sq]
    _ = 1 - 2 * (1 + f4Omega) + 2 * f4Omega := by ring
    _ = 1 := by rw [f4_mul_two_eq_zero, f4_mul_two_eq_zero]; ring

/-- The Gram matrix `example2G' * example2G'ᵀ` has full rank `2`. -/
theorem rank_example2G'_mul_transpose : (example2G' * example2G'ᵀ).rank = 2 := by
  have hunit : IsUnit (example2G' * example2G'ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_example2G'_mul_transpose]; exact isUnit_one
  rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]

/-- `example2Code` and `example2Code'` are vector rank-equivalent over `ZMod 2`. -/
theorem isVectorRankEquivalent_example2Code :
    IsVectorRankEquivalent (ZMod 2) example2Code example2Code' :=
  isVectorRankEquivalent_of_generatorMatrix_mul (A := example2MGL)
    (Matrix.isGeneratorMatrix_generatedBy example2G)
    (Matrix.isGeneratorMatrix_generatedBy example2G')
    example2G_mul_example2M.symm

private lemma linearIndependent_row_example2G' : LinearIndependent F4 example2G'.row := by
  have hli := (linearIndependent_row_mul_map_algebraMap_iff example2G example2MGL).mpr
    linearIndependent_row_example2G
  rwa [show example2MGL.1 = example2M from rfl, example2G_mul_example2M] at hli

/-- `example2Code'` has Euclidean hull dimension `0`. -/
theorem hullDim_example2Code' : example2Code'.hullDim = 0 := by
  have hhull := hullDim_eq_sub_rank_mul_transpose
    (Matrix.isGeneratorMatrix_generatedBy example2G') linearIndependent_row_example2G'
  rw [rank_example2G'_mul_transpose, Fintype.card_fin] at hhull
  exact hhull

/-- `example2Code'` is a linear complementary dual (LCD) code. -/
theorem isLCD_example2Code' : example2Code'.IsLCD :=
  (Submodule.isLCD_iff_hullDim_eq_zero example2Code').mpr hullDim_example2Code'

/-! ### 3. Rank/matrix hull variation versus binary Hamming invariance (Remark 4.2) -/

/-- Binary `4 × 2` matrix code associated with `example1Code` under `f4SelfDualBasis`. -/
def example1AssocMatrixCode : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 2) (ZMod 2)) :=
  assocMatrixCode f4SelfDualBasis example1Code

/-- Binary `4 × 2` matrix code associated with `example1Code'` under `f4SelfDualBasis`. -/
def example1AssocMatrixCode' : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 2) (ZMod 2)) :=
  assocMatrixCode f4SelfDualBasis example1Code'

/-- Binary extended block code of length `8` associated with `example1Code`. -/
def example1AssocBlockCode : TauCeti.LinearCode (ZMod 2) (Fin (4 * 2)) :=
  assocExtendedBlockCode f4SelfDualBasis example1Code

/-- Binary extended block code of length `8` associated with `example1Code'`. -/
def example1AssocBlockCode' : TauCeti.LinearCode (ZMod 2) (Fin (4 * 2)) :=
  assocExtendedBlockCode f4SelfDualBasis example1Code'

/-- `example1AssocMatrixCode` and `example1AssocMatrixCode'` are equivalent matrix codes. -/
theorem isMatrixCodeEquivalent_example1AssocMatrixCode :
    IsMatrixCodeEquivalent example1AssocMatrixCode example1AssocMatrixCode' :=
  isVectorRankEquivalent_example1Code.isMatrixCodeEquivalent_assocMatrixCode f4SelfDualBasis

/-- `example1AssocMatrixCode` has binary matrix hull dimension `4`. -/
theorem matrixHullDim_example1AssocMatrixCode :
    matrixHullDim example1AssocMatrixCode = 4 := by
  change matrixHullDim (assocMatrixCode f4SelfDualBasis example1Code) = 4
  rw [matrixHullDim_assocMatrixCode_of_isSelfDualBasis isSelfDualBasis_f4SelfDualBasis,
    hullDim_example1Code]

/-- `example1AssocMatrixCode'` has binary matrix hull dimension `0`. -/
theorem matrixHullDim_example1AssocMatrixCode' :
    matrixHullDim example1AssocMatrixCode' = 0 := by
  change matrixHullDim (assocMatrixCode f4SelfDualBasis example1Code') = 0
  rw [matrixHullDim_assocMatrixCode_of_isSelfDualBasis isSelfDualBasis_f4SelfDualBasis,
    hullDim_example1Code']

/-- `example1AssocMatrixCode'` is a matrix-LCD code over `ZMod 2`. -/
theorem isMatrixLCD_example1AssocMatrixCode' :
    IsMatrixLCD example1AssocMatrixCode' :=
  (isMatrixLCD_iff_matrixHullDim_eq_zero example1AssocMatrixCode').mpr
    matrixHullDim_example1AssocMatrixCode'

/-- `example1AssocBlockCode` and `example1AssocBlockCode'` are linearly `4 × 2` matrix-equivalent
over `ZMod 2`. -/
theorem isLinearMatrixEquivalent_example1AssocBlockCode :
    IsLinearMatrixEquivalent example1AssocBlockCode example1AssocBlockCode' :=
  isVectorRankEquivalent_example1Code.isLinearMatrixEquivalent_assocExtendedBlockCode
    f4SelfDualBasis

/-- `example1AssocBlockCode` has Euclidean hull dimension `4` over `ZMod 2`. -/
theorem hullDim_example1AssocBlockCode :
    example1AssocBlockCode.hullDim = 4 := by
  change (assocExtendedBlockCode f4SelfDualBasis example1Code).hullDim = 4
  rw [hullDim_assocExtendedBlockCode_of_isSelfDualBasis isSelfDualBasis_f4SelfDualBasis,
    hullDim_example1Code]

/-- `example1AssocBlockCode'` has Euclidean hull dimension `0` over `ZMod 2` and is LCD. -/
theorem hullDim_example1AssocBlockCode' :
    example1AssocBlockCode'.hullDim = 0 ∧ example1AssocBlockCode'.IsLCD := by
  have hhull : example1AssocBlockCode'.hullDim = 0 := by
    change (assocExtendedBlockCode f4SelfDualBasis example1Code').hullDim = 0
    rw [hullDim_assocExtendedBlockCode_of_isSelfDualBasis isSelfDualBasis_f4SelfDualBasis,
      hullDim_example1Code']
  exact ⟨hhull, (Submodule.isLCD_iff_hullDim_eq_zero _).mpr hhull⟩

/-- Every binary linear code monomially (Hamming) equivalent to `example1AssocBlockCode` has
hull dimension `4`. -/
theorem hullDim_eq_four_of_isMonomialEquivalent_example1AssocBlockCode
    (B' : TauCeti.LinearCode (ZMod 2) (Fin (4 * 2)))
    (hEq : TauCeti.IsMonomialEquivalent example1AssocBlockCode B') :
    B'.hullDim = 4 := by
  rw [← Submodule.hullDim_eq_of_isMonomialEquivalent_zmod_two hEq, hullDim_example1AssocBlockCode]

/-- Contrast between rank/matrix equivalence and binary Hamming equivalence: the binary extended
block codes `example1AssocBlockCode` and `example1AssocBlockCode'` are linearly `4 × 2`
matrix-equivalent with hull dimensions `4` and `0`, whereas every binary Hamming-equivalent code
to `example1AssocBlockCode` retains hull dimension `4`. -/
theorem example1_matrix_vs_hamming_hullDim_contrast :
    IsLinearMatrixEquivalent example1AssocBlockCode example1AssocBlockCode' ∧
      example1AssocBlockCode.hullDim = 4 ∧
      example1AssocBlockCode'.hullDim = 0 ∧
      (∀ B' : TauCeti.LinearCode (ZMod 2) (Fin (4 * 2)),
        TauCeti.IsMonomialEquivalent example1AssocBlockCode B' → B'.hullDim = 4) ∧
      ¬ TauCeti.IsMonomialEquivalent example1AssocBlockCode example1AssocBlockCode' := by
  refine ⟨isLinearMatrixEquivalent_example1AssocBlockCode, hullDim_example1AssocBlockCode,
    hullDim_example1AssocBlockCode'.1,
    hullDim_eq_four_of_isMonomialEquivalent_example1AssocBlockCode, fun hmon ↦ ?_⟩
  have h4 := hullDim_eq_four_of_isMonomialEquivalent_example1AssocBlockCode _ hmon
  rw [hullDim_example1AssocBlockCode'.1] at h4
  omega

/-! ### 4. Joint intended-domain non-vacuity checks across Sections 3 and 4 -/

/-- Applying `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim` to `example1Code`
(`q = 2`, `h = 2`, `\ell = 0`) produces a non-degenerate equivalent LCD code over `F4 / ZMod 2`. -/
theorem example1_hullDim_eq_zero_via_main_theorem :
    ∃ C' : TauCeti.LinearCode F4 (Fin 4),
      IsVectorRankEquivalent (ZMod 2) example1Code C' ∧ C'.hullDim = 0 :=
  exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim (ZMod 2) example1Code
    (by rw [hullDim_example1Code]) (by rw [hullDim_example1Code])

/-- Applying the Section 4 associated-code corollaries to `example1Code` and `f4SelfDualBasis`
yields matrix and extended-block equivalent codes of hull dimension `0`. -/
theorem example1_associated_codes_hullDim_zero_via_corollaries :
    (∃ D' : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 2) (ZMod 2)),
      IsMatrixCodeEquivalent example1AssocMatrixCode D' ∧ matrixHullDim D' = 0) ∧
      (∃ B' : TauCeti.LinearCode (ZMod 2) (Fin (4 * 2)),
        IsLinearMatrixEquivalent example1AssocBlockCode B' ∧ B'.hullDim = 0) :=
  ⟨exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_two_le_hullDim (ℓ := 0)
      isSelfDualBasis_f4SelfDualBasis example1Code
      (by rw [hullDim_example1Code]) (by rw [hullDim_example1Code]),
    exists_isLinearMatrixEquivalent_hullDim_eq_of_two_le_hullDim (ℓ := 0)
      isSelfDualBasis_f4SelfDualBasis example1Code
      (by rw [hullDim_example1Code]) (by rw [hullDim_example1Code])⟩

/-- Applying `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one` to `example2Code` (`q = 2`,
`h = 1`) produces an equivalent LCD code over `F4 / ZMod 2`. -/
theorem example2_isLCD_via_hullDim_one_theorem :
    ∃ C' : TauCeti.LinearCode F4 (Fin 4),
      IsVectorRankEquivalent (ZMod 2) example2Code C' ∧ C'.IsLCD :=
  exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one (ZMod 2) example2Code hullDim_example2Code

/-- Non-degenerate `|F| > 3` self-dual basis witness over `F16 / F4` (`q = 4 > 3`, `m = 2`) with
hull-`1` code `(1, \beta, \beta + 1)` realizing every Section 3 (`q > 3`) and Section 4 claim. -/
theorem f16_q_gt_3_hull_variation_witness :
    let C : TauCeti.LinearCode F16 (Fin 3) :=
      (Matrix.of ![![1, f16Beta, f16Beta + 1]]).generatedBy
    C.hullDim = 1 ∧
      (∃ C' : TauCeti.LinearCode F16 (Fin 3),
        IsVectorRankEquivalent F4 C C' ∧ C'.hullDim = 0) ∧
      (∃ D' : Submodule F4 (Matrix (Fin 3) (Fin 2) F4),
        IsMatrixCodeEquivalent (assocMatrixCode f16SelfDualBasis C) D' ∧
          matrixHullDim D' = 0) := by
  let G : Matrix (Fin 1) (Fin 3) F16 := Matrix.of ![![1, f16Beta, f16Beta + 1]]
  let C : TauCeti.LinearCode F16 (Fin 3) := G.generatedBy
  have hli : LinearIndependent F16 G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i
    simpa [G] using congrFun hc 0
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hmul2 : ∀ x : F16, 2 * x = 0 := fun x ↦ by rw [f16_two_eq_zero, zero_mul]
  have hGG : G * Gᵀ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Fin.sum_univ_three, Fin.isValue]
    dsimp
    calc 1 * 1 + f16Beta * f16Beta + (f16Beta + 1) * (f16Beta + 1)
        = 2 * f16Beta ^ 2 + 2 * f16Beta + 2 * 1 := by ring
      _ = 0 := by rw [hmul2, hmul2, hmul2]; ring
  have hhull : C.hullDim = 1 := by
    have h := hullDim_eq_sub_rank_mul_transpose hG hli
    rw [hGG, Matrix.rank_zero, Fintype.card_fin] at h
    exact h
  exact ⟨hhull,
    exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card three_lt_card_f4 C
      (by rw [hhull]; omega),
    exists_isMatrixCodeEquivalent_matrixHullDim_eq_of_three_lt_card (ℓ := 0) three_lt_card_f4
      isSelfDualBasis_f16SelfDualBasis C (by rw [hhull]; omega)⟩

/-- Non-degenerate odd-characteristic witness over `F27 / ZMod 3` (`q = 3`, `m = 3`) with a `[3, 1]`
self-orthogonal code `(1, 1, 1)` realizing Section 4 LCD equivalence in odd characteristic. -/
theorem f27_odd_char_selfDual_lcd_witness :
    let C : TauCeti.LinearCode F27 (Fin 3) := (Matrix.of ![![1, 1, 1]]).generatedBy
    C.hullDim = 1 ∧
      (∃ D' : Submodule (ZMod 3) (Matrix (Fin 3) (Fin 3) (ZMod 3)),
        IsMatrixCodeEquivalent (assocMatrixCode f27SelfDualBasis C) D' ∧ IsMatrixLCD D') ∧
      (∃ B' : TauCeti.LinearCode (ZMod 3) (Fin (3 * 3)),
        IsLinearMatrixEquivalent (assocExtendedBlockCode f27SelfDualBasis C) B' ∧ B'.IsLCD) := by
  let G : Matrix (Fin 1) (Fin 3) F27 := Matrix.of ![![1, 1, 1]]
  let C : TauCeti.LinearCode F27 (Fin 3) := G.generatedBy
  have hli : LinearIndependent F27 G.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i
    simpa [G] using congrFun hc 0
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hGG : G * Gᵀ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Fin.sum_univ_three, Fin.isValue]
    dsimp
    calc 1 * 1 + 1 * 1 + 1 * 1 = (3 : F27) := by ring
      _ = 0 := f27_three_eq_zero
  have hhull : C.hullDim = 1 := by
    have h := hullDim_eq_sub_rank_mul_transpose hG hli
    rw [hGG, Matrix.rank_zero, Fintype.card_fin] at h
    exact h
  exact ⟨hhull,
    exists_isMatrixCodeEquivalent_isMatrixLCD_of_hullDim_eq_one isSelfDualBasis_f27SelfDualBasis C
      hhull,
    exists_isLinearMatrixEquivalent_isLCD_of_hullDim_eq_one isSelfDualBasis_f27SelfDualBasis C
      hhull⟩

end Papers.arxiv_2505_08506
