module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multifrontal `LDLᵀ` Factorisation, Modified Bunch–Kaufman Pivoting, and Backward Error

This module formalizes under standard Lean axioms the numerical linear algebra, stability
analysis, and solve-cost heuristics from Section 4 of Filippo Zanetti and Jacek Gondzio,
*"A factorisation-based regularised interior point method using the augmented system"*,
`arXiv:2508.04370v1` (Subsections 4.1, 4.4, 4.5, and 4.7, lines 276–287, 331–378, 386–429,
586–596):

1. **Three-stage `LDLᵀ` solves and blocked frontal Schur updates**: unit lower-triangular
   invertibility (`isUnit_of_unitLowerTriangular`), forward, block-diagonal, and backward solves
   (`ldltSolve`), unique solvability of `(L * D * Lᵀ) *ᵥ d = f`, and dense frontal Schur/panel
   updates (`frontalDiagUpdate`, `frontalSubdiagUpdate`, `frontalPanelTrsm`,
   `frontalSubdiagFactor`) with the `3 × 3` symmetric blocked `LDLᵀ` factorization identity.
2. **Modified Bunch–Kaufman pivoting and dynamic perturbation**: `bunchKaufmanAlpha = (√17 + 1)/8`
   (with `one_sub_bunchKaufmanAlpha_sq_div`), guarded `matrixOneNorm`, off-diagonal column supremum
   `colOffDiagSup` and `IsMaxOffDiagInCol`, inertia-preserving `liftPivot`, five-branch
   `selectBunchKaufmanPivot`, `1 × 1` perturbation, multiplier, and Branch-3 Schur-update bounds
   (`abs_liftPivot_sub_le_of_liftPivot1x1`, `abs_col_multiplier_le_inv_alpha_of_acceptRow1x1`,
   `abs_col_multiplier_and_schur_update_le_of_acceptCand1x1_branch3`), and `2 × 2` pivot negative
   determinant, invertibility, and hyperbolic eigenpair certificates on `pivot2x2Matrix`
   (`det_pivot2x2Matrix_lt_of_accept2x2`, `isUnit_pivot2x2Matrix_of_accept2x2`,
   `pivot2x2Matrix_pos_neg_eigenvalues_of_accept2x2`), witnessed on `bkWitness3x3`.
3. **Iterative refinement and Arioli–Demmel–Duff sparse backward error**: residual and error
   recurrences for `refineStep`, `ℓ∞` norm `vecInfNorm`, standard and safeguarded denominators
   (`addDenom`, `safeguardedDenom`, `addDenom_le_safeguardedDenom`, `compBackwardError`), and the
   exact sparse Oettli–Prager equivalence
   (`abs_residual_le_mul_addDenom_iff_exists_sparse_perturbation`).
4. **Solve-cost estimation and corrector selection**: `minSolvesPerIter`, `estSolvesPerIter`,
   `maxSolvesPerIter`, effort-balance thresholds, clamped `selectCorrectorCount`, and
   `nonvacuity_ldlt_backwardError_corrector`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`):
- Section 4 intro & Subsection 4.1 (`main.tex:276-287`): 3-stage `LDLᵀ`
  factorisation and solve.
- Subsection 4.4 (Dense matrices, `main.tex:331-378`): blocked frontal Schur
  complement updates and `3 × 3` symmetric `LDLᵀ` reconstruction.
- Subsection 4.5 (Pivoting and regularisation, `main.tex:386-429`): modified
  5-branch Bunch–Kaufman pivoting, dynamic pivot lifting, iterative refinement, and
  Arioli–Demmel–Duff / Oettli–Prager sparse componentwise backward error.
- Subsection 4.7 (Cost of solves, `main.tex:586-596`): effort-balanced
  centrality corrector count selection.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### 1. Three-stage `LDLᵀ` linear system solve and blocked frontal Schur updates -/

section LDLTSolve

/-- Symmetry of `L * D * Lᵀ` whenever the middle block factor `D` is symmetric. -/
theorem isSymm_ldlt {n R : Type*} [Fintype n] [CommRing R] (L : Matrix n n R)
    {D : Matrix n n R} (hD : D.IsSymm) : (L * D * Lᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hD.eq, Matrix.mul_assoc]

/-- Any unit lower-triangular matrix over a commutative ring has determinant `1` and is therefore
invertible (`IsUnit`). -/
theorem isUnit_of_unitLowerTriangular {n R : Type*} [Fintype n] [LinearOrder n] [CommRing R]
    {L : Matrix n n R} (hlow : L.IsLowerTriangular) (hdiag : ∀ i : n, L i i = 1) : IsUnit L := by
  rw [L.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hlow]; simp [hdiag]

section WithDecidableEq

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Forward substitution stage `L⁻¹ *ᵥ f` of a three-stage `LDLᵀ` linear system solve. -/
@[nolint defsWithUnderscore]
noncomputable def ldltForwardSolve (L : Matrix n n R) (f : n → R) : n → R := L⁻¹ *ᵥ f
theorem ldltForwardSolve_def (L : Matrix n n R) (f : n → R) :
    ldltForwardSolve L f = L⁻¹ *ᵥ f := by rfl

/-- Block-diagonal solve stage `D⁻¹ *ᵥ y` of a three-stage `LDLᵀ` linear system solve. -/
@[nolint defsWithUnderscore]
noncomputable def ldltDiagSolve (D : Matrix n n R) (y : n → R) : n → R := D⁻¹ *ᵥ y
theorem ldltDiagSolve_def (D : Matrix n n R) (y : n → R) :
    ldltDiagSolve D y = D⁻¹ *ᵥ y := by rfl

/-- Backward substitution stage `(Lᵀ)⁻¹ *ᵥ z` of a three-stage `LDLᵀ` linear system solve. -/
@[nolint defsWithUnderscore]
noncomputable def ldltBackwardSolve (L : Matrix n n R) (z : n → R) : n → R := (Lᵀ)⁻¹ *ᵥ z
theorem ldltBackwardSolve_def (L : Matrix n n R) (z : n → R) :
    ldltBackwardSolve L z = (Lᵀ)⁻¹ *ᵥ z := by rfl

/-- Three-stage `LDLᵀ` linear system solve `(Lᵀ)⁻¹ *ᵥ (D⁻¹ *ᵥ (L⁻¹ *ᵥ f))`. -/
@[nolint defsWithUnderscore]
noncomputable def ldltSolve (L D : Matrix n n R) (f : n → R) : n → R :=
  (Lᵀ)⁻¹ *ᵥ (D⁻¹ *ᵥ (L⁻¹ *ᵥ f))
theorem ldltSolve_def (L D : Matrix n n R) (f : n → R) :
    ldltSolve L D f = (Lᵀ)⁻¹ *ᵥ (D⁻¹ *ᵥ (L⁻¹ *ᵥ f)) := by rfl

/-- Decomposition of `ldltSolve` into forward, block-diagonal, and backward solve stages. -/
theorem ldltSolve_eq_three_stages (L D : Matrix n n R) (f : n → R) :
    ldltSolve L D f = ldltBackwardSolve L (ldltDiagSolve D (ldltForwardSolve L f)) := by rfl

@[simp, grind =] theorem ldltSolve_zero (L D : Matrix n n R) : ldltSolve L D 0 = 0 := by
  simp [ldltSolve]

/-- For invertible `L`, the factored matrix `L * D * Lᵀ` is invertible if and only if `D` is. -/
theorem isUnit_ldlt_iff {L : Matrix n n R} (hL : IsUnit L) (D : Matrix n n R) :
    IsUnit (L * D * Lᵀ) ↔ IsUnit D := by
  have hLdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hL
  have hLTdet : IsUnit (Lᵀ).det := by simpa [Matrix.det_transpose] using hLdet
  rw [(L * D * Lᵀ).isUnit_iff_isUnit_det, D.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
    IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1.2, fun hD ↦ ⟨⟨hLdet, hD⟩, hLTdet⟩⟩

/-- Explicit matrix inverse `(L * D * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * D⁻¹ * L⁻¹` for invertible `L` and `D`. -/
theorem ldlt_inv {L D : Matrix n n R} (hL : IsUnit L) (hD : IsUnit D) :
    (L * D * Lᵀ)⁻¹ = (Lᵀ)⁻¹ * D⁻¹ * L⁻¹ := by
  have hLdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hL
  have hLTdet : IsUnit (Lᵀ).det := by simpa [Matrix.det_transpose] using hLdet
  refine Matrix.inv_eq_right_inv ?_
  calc (L * D * Lᵀ) * ((Lᵀ)⁻¹ * D⁻¹ * L⁻¹)
      = L * D * (Lᵀ * (Lᵀ)⁻¹) * D⁻¹ * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L * (D * D⁻¹) * L⁻¹ := by
          rw [Matrix.mul_nonsing_inv Lᵀ hLTdet, Matrix.mul_one, Matrix.mul_assoc L D D⁻¹]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD), Matrix.mul_one,
            Matrix.mul_nonsing_inv L hLdet]

/-- Agreement of the three-stage `ldltSolve` operator with multiplication by `(L * D * Lᵀ)⁻¹`. -/
theorem ldltSolve_eq_inv_mulVec {L D : Matrix n n R} (hL : IsUnit L) (hD : IsUnit D)
    (f : n → R) : ldltSolve L D f = (L * D * Lᵀ)⁻¹ *ᵥ f := by
  rw [ldlt_inv hL hD, ldltSolve, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Right-inverse property `(L * D * Lᵀ) *ᵥ ldltSolve L D f = f` for invertible `L` and `D`. -/
@[simp, grind =] theorem mulVec_ldltSolve {L D : Matrix n n R} (hL : IsUnit L) (hD : IsUnit D)
    (f : n → R) : (L * D * Lᵀ) *ᵥ ldltSolve L D f = f := by
  have hdet : IsUnit (L * D * Lᵀ).det :=
    (L * D * Lᵀ).isUnit_iff_isUnit_det.mp ((isUnit_ldlt_iff hL D).mpr hD)
  rw [ldltSolve_eq_inv_mulVec hL hD, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Left-inverse property `ldltSolve L D ((L * D * Lᵀ) *ᵥ d) = d` for invertible `L` and `D`. -/
@[simp, grind =] theorem ldltSolve_mulVec {L D : Matrix n n R} (hL : IsUnit L) (hD : IsUnit D)
    (d : n → R) : ldltSolve L D ((L * D * Lᵀ) *ᵥ d) = d := by
  have hdet : IsUnit (L * D * Lᵀ).det :=
    (L * D * Lᵀ).isUnit_iff_isUnit_det.mp ((isUnit_ldlt_iff hL D).mpr hD)
  rw [ldltSolve_eq_inv_mulVec hL hD, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Unique solvability of the factored linear system `(L * D * Lᵀ) *ᵥ d = f` via `ldltSolve`. -/
theorem mulVec_eq_iff_eq_ldltSolve {L D : Matrix n n R} (hL : IsUnit L) (hD : IsUnit D)
    (d f : n → R) : (L * D * Lᵀ) *ᵥ d = f ↔ d = ldltSolve L D f :=
  ⟨fun h ↦ by rw [← h, ldltSolve_mulVec hL hD], fun h ↦ by rw [h, mulVec_ldltSolve hL hD]⟩

end WithDecidableEq

end LDLTSolve

section BlockedFrontalUpdate

/-- Blocked frontal diagonal Schur update `B_D - B_V * D_V * B_Vᵀ`. -/
@[nolint defsWithUnderscore]
def frontalDiagUpdate {v d R : Type*} [Fintype v] [CommRing R]
    (B_D : Matrix d d R) (B_V : Matrix d v R) (D_V : Matrix v v R) : Matrix d d R :=
  B_D - B_V * D_V * B_Vᵀ
theorem frontalDiagUpdate_def {v d R : Type*} [Fintype v] [CommRing R]
    (B_D : Matrix d d R) (B_V : Matrix d v R) (D_V : Matrix v v R) :
    frontalDiagUpdate B_D B_V D_V = B_D - B_V * D_V * B_Vᵀ := by rfl

/-- Blocked frontal subdiagonal Schur update `B_P - B_U * D_V * B_Vᵀ` on the panel below `B_D`. -/
@[nolint defsWithUnderscore]
def frontalSubdiagUpdate {v d p R : Type*} [Fintype v] [CommRing R]
    (B_P : Matrix p d R) (B_U : Matrix p v R) (B_V : Matrix d v R) (D_V : Matrix v v R) :
    Matrix p d R := B_P - B_U * D_V * B_Vᵀ
theorem frontalSubdiagUpdate_def {v d p R : Type*} [Fintype v] [CommRing R]
    (B_P : Matrix p d R) (B_U : Matrix p v R) (B_V : Matrix d v R) (D_V : Matrix v v R) :
    frontalSubdiagUpdate B_P B_U B_V D_V = B_P - B_U * D_V * B_Vᵀ := by rfl

/-- Symmetry preservation of the diagonal frontal Schur update `B_D - B_V * D_V * B_Vᵀ`. -/
theorem isSymm_frontalDiagUpdate {v d R : Type*} [Fintype v] [CommRing R]
    {B_D : Matrix d d R} {D_V : Matrix v v R}
    (hBD : B_D.IsSymm) (hDV : D_V.IsSymm) (B_V : Matrix d v R) :
    (frontalDiagUpdate B_D B_V D_V).IsSymm := by
  rw [Matrix.IsSymm, frontalDiagUpdate, Matrix.transpose_sub, hBD.eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hDV.eq, Matrix.mul_assoc]

/-- Triangular right-solve panel update `B_P' * (L_BDᵀ)⁻¹` (`dtrsm`). -/
@[nolint defsWithUnderscore]
noncomputable def frontalPanelTrsm {d p R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (B_P' : Matrix p d R) (L_BD : Matrix d d R) : Matrix p d R := B_P' * (L_BDᵀ)⁻¹
theorem frontalPanelTrsm_def {d p R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (B_P' : Matrix p d R) (L_BD : Matrix d d R) :
    frontalPanelTrsm B_P' L_BD = B_P' * (L_BDᵀ)⁻¹ := by rfl

/-- Complete subdiagonal `LDLᵀ` factor block `(B_P - B_U * D_V * B_Vᵀ) * (L_BDᵀ)⁻¹ * D_BD⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def frontalSubdiagFactor {v d p R : Type*} [Fintype v] [Fintype d] [DecidableEq d]
    [CommRing R] (B_P : Matrix p d R) (B_U : Matrix p v R) (B_V : Matrix d v R)
    (D_V : Matrix v v R) (L_BD D_BD : Matrix d d R) : Matrix p d R :=
  frontalPanelTrsm (frontalSubdiagUpdate B_P B_U B_V D_V) L_BD * D_BD⁻¹
theorem frontalSubdiagFactor_def {v d p R : Type*} [Fintype v] [Fintype d] [DecidableEq d]
    [CommRing R] (B_P : Matrix p d R) (B_U : Matrix p v R) (B_V : Matrix d v R)
    (D_V : Matrix v v R) (L_BD D_BD : Matrix d d R) :
    frontalSubdiagFactor B_P B_U B_V D_V L_BD D_BD =
      (B_P - B_U * D_V * B_Vᵀ) * (L_BDᵀ)⁻¹ * D_BD⁻¹ := by rfl

/-- Exact panel recovery after `frontalPanelTrsm` for invertible `L_BD`. -/
theorem frontalPanelTrsm_mul_transpose_add {v d p R : Type*} [Fintype v] [Fintype d]
    [DecidableEq d] [CommRing R] (B_P : Matrix p d R) (B_U : Matrix p v R)
    (B_V : Matrix d v R) (D_V : Matrix v v R) {L_BD : Matrix d d R} (hL : IsUnit L_BD) :
    frontalPanelTrsm (frontalSubdiagUpdate B_P B_U B_V D_V) L_BD * L_BDᵀ +
      B_U * D_V * B_Vᵀ = B_P := by
  have hLTdet : IsUnit (L_BDᵀ).det := by
    simpa [Matrix.det_transpose] using L_BD.isUnit_iff_isUnit_det.mp hL
  rw [frontalPanelTrsm, frontalSubdiagUpdate, Matrix.mul_assoc _ (L_BDᵀ)⁻¹ L_BDᵀ,
    Matrix.nonsing_inv_mul L_BDᵀ hLTdet, Matrix.mul_one, sub_add_cancel]

/-- Exact `LDLᵀ` panel identity: `L_P * D_BD * L_BDᵀ + B_U * D_V * B_Vᵀ = B_P` when `L_BD` and
`D_BD` are invertible. -/
theorem frontalSubdiagFactor_mul_diag_mul_transpose_add {v d p R : Type*} [Fintype v] [Fintype d]
    [DecidableEq d] [CommRing R] (B_P : Matrix p d R) (B_U : Matrix p v R)
    (B_V : Matrix d v R) (D_V : Matrix v v R) {L_BD D_BD : Matrix d d R}
    (hL : IsUnit L_BD) (hD : IsUnit D_BD) :
    frontalSubdiagFactor B_P B_U B_V D_V L_BD D_BD * D_BD * L_BDᵀ +
      B_U * D_V * B_Vᵀ = B_P := by
  rw [frontalSubdiagFactor, Matrix.mul_assoc _ D_BD⁻¹ D_BD,
    Matrix.nonsing_inv_mul D_BD (D_BD.isUnit_iff_isUnit_det.mp hD), Matrix.mul_one]
  exact frontalPanelTrsm_mul_transpose_add B_P B_U B_V D_V hL

/-- Three-block lower-triangular frontal factor on `v ⊕ (d ⊕ p)`. -/
@[nolint defsWithUnderscore]
def frontalBlockL {v d p R : Type*} [Zero R] (L_V : Matrix v v R) (B_V : Matrix d v R)
    (B_U : Matrix p v R) (L_BD : Matrix d d R) (L_P : Matrix p d R) (L_R : Matrix p p R) :
    Matrix (v ⊕ (d ⊕ p)) (v ⊕ (d ⊕ p)) R :=
  Matrix.fromBlocks L_V 0 (Matrix.of (Sum.elim B_V B_U)) (Matrix.fromBlocks L_BD 0 L_P L_R)

/-- Three-block diagonal pivot factor `diag(D_V, D_BD, D_R)` on `v ⊕ (d ⊕ p)`. -/
@[nolint defsWithUnderscore]
def frontalBlockD {v d p R : Type*} [Zero R] (D_V : Matrix v v R) (D_BD : Matrix d d R)
    (D_R : Matrix p p R) : Matrix (v ⊕ (d ⊕ p)) (v ⊕ (d ⊕ p)) R :=
  Matrix.fromBlocks D_V 0 0 (Matrix.fromBlocks D_BD 0 0 D_R)

/-- Full `3 × 3` symmetric frontal matrix on `v ⊕ (d ⊕ p)`. -/
@[nolint defsWithUnderscore]
def frontalMatrix {v d p R : Type*} [Fintype v] [CommRing R] (L_V D_V : Matrix v v R)
    (B_V : Matrix d v R) (B_U : Matrix p v R) (B_D : Matrix d d R) (B_P : Matrix p d R)
    (B_R : Matrix p p R) : Matrix (v ⊕ (d ⊕ p)) (v ⊕ (d ⊕ p)) R :=
  Matrix.fromBlocks (L_V * D_V * L_Vᵀ) (Matrix.of (Sum.elim B_V B_U) * D_Vᵀ * L_Vᵀ)ᵀ
    (Matrix.of (Sum.elim B_V B_U) * D_V * L_Vᵀ) (Matrix.fromBlocks B_D B_Pᵀ B_P B_R)

private theorem sum_elim_mul_transpose_blocks {v d p R : Type*} [Fintype v] [CommRing R]
    (B_V : Matrix d v R) (B_U : Matrix p v R) (D_V : Matrix v v R) :
    Matrix.of (Sum.elim B_V B_U) * D_V * (Matrix.of (Sum.elim B_V B_U))ᵀ =
      Matrix.fromBlocks (B_V * D_V * B_Vᵀ) (B_V * D_V * B_Uᵀ)
        (B_U * D_V * B_Vᵀ) (B_U * D_V * B_Uᵀ) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Finset.sum_mul, mul_assoc, Sum.elim, Function.swap]

/-- Exact `3 × 3` blocked frontal `LDLᵀ` factorization theorem reproducing `frontalMatrix`. -/
theorem frontalBlockL_mul_frontalBlockD_mul_transpose {v d p R : Type*} [Fintype v] [Fintype d]
    [Fintype p] [DecidableEq d] [CommRing R]
    (L_V D_V : Matrix v v R) (B_V : Matrix d v R) (B_U : Matrix p v R)
    (B_D : Matrix d d R) (B_P : Matrix p d R) (B_R : Matrix p p R)
    (L_BD D_BD : Matrix d d R) (L_R D_R : Matrix p p R)
    (hDV : D_V.IsSymm) (hDBD : D_BD.IsSymm) (hLBD : IsUnit L_BD) (hUnitDBD : IsUnit D_BD)
    (hDiag : frontalDiagUpdate B_D B_V D_V = L_BD * D_BD * L_BDᵀ)
    (hTrail : B_R - B_U * D_V * B_Uᵀ -
      frontalSubdiagFactor B_P B_U B_V D_V L_BD D_BD * D_BD *
        (frontalSubdiagFactor B_P B_U B_V D_V L_BD D_BD)ᵀ = L_R * D_R * L_Rᵀ) :
    let L_P := frontalSubdiagFactor B_P B_U B_V D_V L_BD D_BD
    frontalBlockL L_V B_V B_U L_BD L_P L_R * frontalBlockD D_V D_BD D_R *
        (frontalBlockL L_V B_V B_U L_BD L_P L_R)ᵀ =
      frontalMatrix L_V D_V B_V B_U B_D B_P B_R := by
  intro L_P
  have hBD_eq : B_V * D_V * B_Vᵀ + L_BD * D_BD * L_BDᵀ = B_D := by
    rw [← hDiag, frontalDiagUpdate, add_sub_cancel]
  have hBP_eq : B_U * D_V * B_Vᵀ + L_P * D_BD * L_BDᵀ = B_P := by
    rw [add_comm]
    exact frontalSubdiagFactor_mul_diag_mul_transpose_add B_P B_U B_V D_V hLBD hUnitDBD
  have hBPT_eq : B_V * D_V * B_Uᵀ + L_BD * D_BD * L_Pᵀ = B_Pᵀ := by
    calc B_V * D_V * B_Uᵀ + L_BD * D_BD * L_Pᵀ
        = (B_U * D_Vᵀ * B_Vᵀ + L_P * D_BDᵀ * L_BDᵀ)ᵀ := by
            simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B_Pᵀ := by rw [hDV.eq, hDBD.eq, hBP_eq]
  have hBR_eq : B_U * D_V * B_Uᵀ + (L_P * D_BD * L_Pᵀ + L_R * D_R * L_Rᵀ) = B_R := by
    rw [← hTrail]; abel
  simp only [frontalBlockL, frontalBlockD, frontalMatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  rw [sum_elim_mul_transpose_blocks, Matrix.fromBlocks_add, hBD_eq, hBP_eq, hBPT_eq, hBR_eq,
    hDV.eq]
  congr 1; simp [Matrix.transpose_mul, Matrix.mul_assoc, hDV.eq]

end BlockedFrontalUpdate

/-! ### 2. Modified Bunch–Kaufman pivoting and dynamic pivot perturbation -/

section BunchKaufmanPivoting

/-- Canonical Bunch–Kaufman pivot threshold parameter `α = (√17 + 1) / 8 ≈ 0.6404`. -/
@[nolint defsWithUnderscore]
noncomputable def bunchKaufmanAlpha : ℝ := (Real.sqrt 17 + 1) / 8
theorem bunchKaufmanAlpha_def : bunchKaufmanAlpha = (Real.sqrt 17 + 1) / 8 := by rfl

/-- Exact quadratic equation `4 α² - α - 1 = 0` satisfied by `bunchKaufmanAlpha`. -/
theorem bunchKaufmanAlpha_quad_eq : 4 * bunchKaufmanAlpha ^ 2 - bunchKaufmanAlpha - 1 = 0 := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  rw [bunchKaufmanAlpha]; linear_combination (1 / 16 : ℝ) * hsq

/-- Sharp lower rational bound `5 / 8 < bunchKaufmanAlpha`. -/
theorem five_eighths_lt_bunchKaufmanAlpha : (5 : ℝ) / 8 < bunchKaufmanAlpha := by
  have h4 : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [bunchKaufmanAlpha]; linarith

/-- Sharp upper rational bound `bunchKaufmanAlpha < 3 / 4`. -/
theorem bunchKaufmanAlpha_lt_three_quarters : bunchKaufmanAlpha < (3 : ℝ) / 4 := by
  have h5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [bunchKaufmanAlpha]; linarith

theorem bunchKaufmanAlpha_pos : 0 < bunchKaufmanAlpha :=
  lt_trans (by norm_num) five_eighths_lt_bunchKaufmanAlpha

theorem bunchKaufmanAlpha_lt_one : bunchKaufmanAlpha < 1 :=
  lt_trans bunchKaufmanAlpha_lt_three_quarters (by norm_num)

/-- Matrix `1`-norm `‖M‖₁ = max_j ∑_i |M_{ij}|` (defaulting to `0` on an empty column index type).
-/
@[nolint defsWithUnderscore]
noncomputable def matrixOneNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then Finset.univ.sup' h fun j ↦ ∑ i, |M i j| else 0
theorem matrixOneNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixOneNorm M =
      if h : (Finset.univ : Finset n).Nonempty then
        Finset.univ.sup' h fun j ↦ ∑ i, |M i j|
      else 0 := by rfl

theorem colOneNorm_le_matrixOneNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (j : n) : (∑ i, |M i j|) ≤ matrixOneNorm M := by
  have h : (Finset.univ : Finset n).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [matrixOneNorm, h, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ ∑ i, |M i k|) (Finset.mem_univ j)

/-- Entrywise bound `|M i j| ≤ matrixOneNorm M`. -/
theorem abs_entry_le_matrixOneNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ matrixOneNorm M :=
  (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (M i' j)) (Finset.mem_univ i)).trans
    (colOneNorm_le_matrixOneNorm M j)

theorem matrixOneNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ matrixOneNorm M := by
  by_cases h : (Finset.univ : Finset n).Nonempty
  · obtain ⟨j₀, _⟩ := h
    exact (Finset.sum_nonneg fun i _ ↦ abs_nonneg (M i j₀)).trans (colOneNorm_le_matrixOneNorm M j₀)
  · simp [matrixOneNorm, h]

@[simp, grind =] theorem matrixOneNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixOneNorm (0 : Matrix m n ℝ) = 0 := by
  refine le_antisymm ?_ (matrixOneNorm_nonneg 0)
  by_cases h : (Finset.univ : Finset n).Nonempty
  · simp only [matrixOneNorm, h, ↓reduceDIte, Finset.sup'_le_iff]; intro j _; simp
  · simp [matrixOneNorm, h]

/-- Definiteness of the matrix `1`-norm: `matrixOneNorm M = 0 ↔ M = 0`. -/
@[simp, grind =] theorem matrixOneNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : matrixOneNorm M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixOneNorm_zero⟩
  ext i j; exact abs_nonpos_iff.mp ((abs_entry_le_matrixOneNorm M i j).trans (le_of_eq h))

theorem matrixOneNorm_pos_iff {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 < matrixOneNorm M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (matrixOneNorm_nonneg M), ne_comm, Ne,
    matrixOneNorm_eq_zero_iff]

/-- Off-diagonal column supremum `max_{j ≠ p} |M j p|` on a nontrivial finite index type. -/
@[nolint defsWithUnderscore]
noncomputable def colOffDiagSup {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    (M : Matrix n n ℝ) (p : n) : ℝ :=
  (Finset.univ.erase p).sup'
    (let ⟨q, hq⟩ := exists_ne p; ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩⟩)
    fun j ↦ |M j p|

theorem colOffDiagSup_def {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    (M : Matrix n n ℝ) (p : n) :
    colOffDiagSup M p = (Finset.univ.erase p).sup'
      (let ⟨q, hq⟩ := exists_ne p; ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩⟩)
      fun j ↦ |M j p| := by rfl

theorem abs_le_colOffDiagSup {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    (M : Matrix n n ℝ) {p j : n} (hjp : j ≠ p) : |M j p| ≤ colOffDiagSup M p :=
  Finset.le_sup' (fun k ↦ |M k p|) (Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩)

theorem colOffDiagSup_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    (M : Matrix n n ℝ) (p : n) : 0 ≤ colOffDiagSup M p := by
  obtain ⟨q, hq⟩ := exists_ne p
  exact (abs_nonneg (M q p)).trans (abs_le_colOffDiagSup M hq)

/-- Off-diagonal column-maximum specification: `r ≠ p` and `|M r p|` attains the maximum
off-diagonal entry magnitude in column `p` of `M`. -/
@[nolint defsWithUnderscore]
def IsMaxOffDiagInCol {n : Type*} (M : Matrix n n ℝ) (p r : n) : Prop :=
  r ≠ p ∧ ∀ j ≠ p, |M j p| ≤ |M r p|

theorem isMaxOffDiagInCol_def {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    IsMaxOffDiagInCol M p r ↔ r ≠ p ∧ ∀ j ≠ p, |M j p| ≤ |M r p| := Iff.rfl

@[grind =] theorem isMaxOffDiagInCol_iff {n : Type*} {M : Matrix n n ℝ} {p r : n} :
    IsMaxOffDiagInCol M p r ↔ r ≠ p ∧ ∀ j ≠ p, |M j p| ≤ |M r p| := Iff.rfl

theorem colOffDiagSup_eq_abs_of_isMaxOffDiagInCol {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] {M : Matrix n n ℝ} {p r : n} (hr : IsMaxOffDiagInCol M p r) :
    colOffDiagSup M p = |M r p| := by
  refine le_antisymm ?_ (abs_le_colOffDiagSup M hr.1)
  rw [colOffDiagSup, Finset.sup'_le_iff]
  exact fun j hj ↦ hr.2 j (Finset.mem_erase.mp hj).1

/-- Target sign of a regularized `1 × 1` pivot: negative on the primal `(1, 1)` block and
positive on the dual `(2, 2)` block (and normal equations). -/
inductive PivotSign : Type where | neg | pos deriving DecidableEq, Repr
attribute [nolint defsWithUnderscore]
  Papers.arxiv_2508_04370.instDecidableEqPivotSign
  Papers.arxiv_2508_04370.instReprPivotSign
  Papers.arxiv_2508_04370.instReprPivotSign.repr

instance : Nontrivial PivotSign := ⟨⟨.neg, .pos, PivotSign.noConfusion⟩⟩

/-- Sign-preserving dynamic pivot perturbation lifting a small pivot candidate to `±(δ * norm1)`. -/
@[nolint defsWithUnderscore]
def liftPivot (sgn : PivotSign) (δ norm1 : ℝ) : ℝ :=
  match sgn with | .neg => -(δ * norm1) | .pos => δ * norm1
theorem liftPivot_def (sgn : PivotSign) (δ norm1 : ℝ) :
    liftPivot sgn δ norm1 = match sgn with | .neg => -(δ * norm1) | .pos => δ * norm1 := by rfl
@[simp, grind =] theorem liftPivot_neg (δ norm1 : ℝ) : liftPivot .neg δ norm1 = -(δ * norm1) := by
  rfl
@[simp, grind =] theorem liftPivot_pos (δ norm1 : ℝ) : liftPivot .pos δ norm1 = δ * norm1 := by rfl

/-- Exact magnitude `|liftPivot sgn δ norm1| = δ * norm1` for nonnegative `δ` and `norm1`. -/
@[simp, grind =] theorem abs_liftPivot (sgn : PivotSign) {δ norm1 : ℝ}
    (hδ : 0 ≤ δ) (hnorm : 0 ≤ norm1) : |liftPivot sgn δ norm1| = δ * norm1 := by
  cases sgn <;> simp [abs_of_nonneg (mul_nonneg hδ hnorm)]

/-- Strict inertia preservation on the `(1, 1)` and `(2, 2)` blocks when `0 < δ` and `0 < norm1`. -/
theorem liftPivot_strict_sign {δ norm1 : ℝ} (hδ : 0 < δ) (hnorm : 0 < norm1) :
    liftPivot .neg δ norm1 < 0 ∧ 0 < liftPivot .pos δ norm1 :=
  ⟨neg_lt_zero.mpr (mul_pos hδ hnorm), mul_pos hδ hnorm⟩

/-- Perturbation bound `|liftPivot sgn δ (matrixOneNorm M) - M p p| ≤ 2 * (δ * matrixOneNorm M)`
when `|M p p| ≤ δ * matrixOneNorm M`, sharpening to `δ * matrixOneNorm M` on same sign. -/
theorem abs_liftPivot_sub_le {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (p : n) (sgn : PivotSign) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : |M p p| ≤ δ * matrixOneNorm M) :
    |liftPivot sgn δ (matrixOneNorm M) - M p p| ≤ 2 * (δ * matrixOneNorm M) := by
  calc |liftPivot sgn δ (matrixOneNorm M) - M p p|
      ≤ |liftPivot sgn δ (matrixOneNorm M)| + |M p p| := abs_sub _ _
    _ = δ * matrixOneNorm M + |M p p| := by rw [abs_liftPivot sgn hδ (matrixOneNorm_nonneg M)]
    _ ≤ 2 * (δ * matrixOneNorm M) := by linarith

theorem abs_liftPivot_sub_le_of_same_sign {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (p : n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : |M p p| ≤ δ * matrixOneNorm M) :
    (M p p ≤ 0 → |liftPivot .neg δ (matrixOneNorm M) - M p p| ≤ δ * matrixOneNorm M) ∧
    (0 ≤ M p p → |liftPivot .pos δ (matrixOneNorm M) - M p p| ≤ δ * matrixOneNorm M) := by
  have hprod : 0 ≤ δ * matrixOneNorm M := mul_nonneg hδ (matrixOneNorm_nonneg M)
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  exact ⟨fun _ ↦ abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩,
    fun _ ↦ abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩

/-- Outcome of the five-branch modified Bunch–Kaufman pivoting decision at `(p, r)`. -/
inductive PivotAction (n : Type*) : Type _ where
  | liftPivot1x1 (p : n)
  | acceptCand1x1 (p : n)
  | acceptRow1x1 (r : n)
  | accept2x2 (p r : n)
  deriving DecidableEq, Repr
attribute [nolint defsWithUnderscore]
  Papers.arxiv_2508_04370.instDecidableEqPivotAction
  Papers.arxiv_2508_04370.instDecidableEqPivotAction.decEq
  Papers.arxiv_2508_04370.instReprPivotAction
  Papers.arxiv_2508_04370.instReprPivotAction.repr

/-- Five-branch modified Bunch–Kaufman pivot selection rule combining dynamic pivot lifting at
threshold `δ * matrixOneNorm M` with `1 × 1` vs. `2 × 2` Bunch–Kaufman tests at parameter `α`. -/
@[nolint defsWithUnderscore]
noncomputable def selectBunchKaufmanPivot {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (M : Matrix n n ℝ) (p r : n) (α δ : ℝ) : PivotAction n :=
  let γ_p := |M r p|
  let γ_r := colOffDiagSup M r
  if max |M p p| γ_p ≤ δ * matrixOneNorm M then .liftPivot1x1 p
  else if α * γ_p ≤ |M p p| then .acceptCand1x1 p
  else if α * γ_p ^ 2 / γ_r ≤ |M p p| then .acceptCand1x1 p
  else if α * γ_r ≤ |M r r| then .acceptRow1x1 r
  else .accept2x2 p r

theorem selectBunchKaufmanPivot_def {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    (M : Matrix n n ℝ) (p r : n) (α δ : ℝ) :
    selectBunchKaufmanPivot M p r α δ =
      if max |M p p| |M r p| ≤ δ * matrixOneNorm M then .liftPivot1x1 p
      else if α * |M r p| ≤ |M p p| then .acceptCand1x1 p
      else if α * |M r p| ^ 2 / colOffDiagSup M r ≤ |M p p| then .acceptCand1x1 p
      else if α * colOffDiagSup M r ≤ |M r r| then .acceptRow1x1 r
      else .accept2x2 p r := by rfl

private theorem max_le_of_selectBunchKaufmanPivot_eq_liftPivot1x1
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} {p r : n} {α δ : ℝ}
    (hsel : selectBunchKaufmanPivot M p r α δ = .liftPivot1x1 p) :
    max |M p p| |M r p| ≤ δ * matrixOneNorm M := by
  rw [selectBunchKaufmanPivot_def] at hsel; split_ifs at hsel with h1; exact h1

/-- Perturbation bound `|liftPivot sgn δ (matrixOneNorm M) - M p p| ≤ 2 * (δ * matrixOneNorm M)`
when `selectBunchKaufmanPivot` selects `.liftPivot1x1 p`. -/
theorem abs_liftPivot_sub_le_of_liftPivot1x1 {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] {M : Matrix n n ℝ} {p r : n} {α δ : ℝ} (sgn : PivotSign)
    (hδ : 0 ≤ δ) (hsel : selectBunchKaufmanPivot M p r α δ = .liftPivot1x1 p) :
    |liftPivot sgn δ (matrixOneNorm M) - M p p| ≤ 2 * (δ * matrixOneNorm M) :=
  abs_liftPivot_sub_le M p sgn hδ
    ((le_max_left _ _).trans (max_le_of_selectBunchKaufmanPivot_eq_liftPivot1x1 hsel))

/-- Same-sign sharpening `|liftPivot sgn δ (matrixOneNorm M) - M p p| ≤ δ * matrixOneNorm M` when
`selectBunchKaufmanPivot` selects `.liftPivot1x1 p`. -/
theorem abs_liftPivot_sub_le_of_liftPivot1x1_of_same_sign {n : Type*} [Fintype n]
    [DecidableEq n] [Nontrivial n] {M : Matrix n n ℝ} {p r : n} {α δ : ℝ}
    (hδ : 0 ≤ δ) (hsel : selectBunchKaufmanPivot M p r α δ = .liftPivot1x1 p) :
    (M p p ≤ 0 → |liftPivot .neg δ (matrixOneNorm M) - M p p| ≤ δ * matrixOneNorm M) ∧
    (0 ≤ M p p → |liftPivot .pos δ (matrixOneNorm M) - M p p| ≤ δ * matrixOneNorm M) :=
  abs_liftPivot_sub_le_of_same_sign M p hδ
    ((le_max_left _ _).trans (max_le_of_selectBunchKaufmanPivot_eq_liftPivot1x1 hsel))

/-- Whenever `α * |M r p| ≤ |M p p|` fails (`0 ≤ α`), both `α` and `|M r p|` are strictly
positive. -/
theorem pos_of_not_cand_threshold {n : Type*} (M : Matrix n n ℝ) (p r : n) {α : ℝ}
    (hα : 0 ≤ α) (hfail : ¬ (α * |M r p| ≤ |M p p|)) :
    0 < α ∧ 0 < |M r p| := by
  have hprod : 0 < α * |M r p| := lt_of_le_of_lt (abs_nonneg _) (not_le.mp hfail)
  refine ⟨lt_of_le_of_ne hα ?_, lt_of_le_of_ne (abs_nonneg (M r p)) ?_⟩
  · rintro rfl; simp at hprod
  · intro h0; rw [← h0, mul_zero] at hprod; exact lt_irrefl 0 hprod

/-- Denominator positivity guard: for symmetric `M` with `r ≠ p`, if `α * |M r p| ≤ |M p p|` fails
(`0 ≤ α`), then `0 < |M r p| ≤ colOffDiagSup M r`. -/
theorem rowMax_pos_of_not_cand_threshold {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hrp : r ≠ p) {α : ℝ} (hα : 0 ≤ α)
    (hfail : ¬ (α * |M r p| ≤ |M p p|)) :
    0 < |M r p| ∧ |M r p| ≤ colOffDiagSup M r ∧ 0 < colOffDiagSup M r := by
  have hγp_pos : 0 < |M r p| := (pos_of_not_cand_threshold M p r hα hfail).2
  have hsym : M r p = M p r := by simpa [Matrix.transpose_apply] using congr_fun₂ hM p r
  have hle : |M r p| ≤ colOffDiagSup M r := by
    rw [hsym]; exact abs_le_colOffDiagSup M hrp.symm
  exact ⟨hγp_pos, hle, lt_of_lt_of_le hγp_pos hle⟩

private theorem multiplier_ratio_le_inv_alpha {γ d α : ℝ} (hα : 0 < α) (hd : 0 < |d|)
    (hacc : α * γ ≤ |d|) : γ / |d| ≤ α⁻¹ := by
  rw [div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀ hα]; linarith

/-- Entrywise `1 × 1` column multiplier bound `|M j p / M p p| ≤ α⁻¹` when `α * |M r p| ≤ |M p p|`.
-/
theorem abs_col_multiplier_le_inv_alpha {n : Type*} (M : Matrix n n ℝ) (p r j : n) {α : ℝ}
    (hα : 0 < α) (hp : M p p ≠ 0) (hj : |M j p| ≤ |M r p|)
    (hacc : α * |M r p| ≤ |M p p|) : |M j p / M p p| ≤ α⁻¹ := by
  rw [abs_div]
  exact (div_le_div_of_nonneg_right hj (abs_nonneg _)).trans
    (multiplier_ratio_le_inv_alpha hα (abs_pos.mpr hp) hacc)

/-- Entrywise `1 × 1` column `r` multiplier bound `|M j r / M r r| ≤ α⁻¹` and pivot nonzeroness
`M r r ≠ 0` when `selectBunchKaufmanPivot` selects `.acceptRow1x1 r`. -/
theorem abs_col_multiplier_le_inv_alpha_of_acceptRow1x1
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hr : IsMaxOffDiagInCol M p r)
    {α δ : ℝ} (hα : 0 < α)
    (hsel : selectBunchKaufmanPivot M p r α δ = .acceptRow1x1 r) :
    M r r ≠ 0 ∧ ∀ j ≠ r, |M j r / M r r| ≤ α⁻¹ := by
  rw [selectBunchKaufmanPivot_def] at hsel
  split_ifs at hsel with h1 h2 h3 h4
  have hγp_pos : 0 < |M r p| := (pos_of_not_cand_threshold M p r hα.le h2).2
  have hsym : M r p = M p r := by simpa [Matrix.transpose_apply] using congr_fun₂ hM p r
  have hγr_pos : 0 < colOffDiagSup M r :=
    lt_of_lt_of_le (by rwa [hsym] at hγp_pos) (abs_le_colOffDiagSup M hr.1.symm)
  have hrr_pos : 0 < |M r r| := lt_of_lt_of_le (mul_pos hα hγr_pos) h4
  refine ⟨abs_pos.mp hrr_pos, fun j hj ↦ ?_⟩
  rw [abs_div]
  exact (div_le_div_of_nonneg_right (abs_le_colOffDiagSup M hj) (abs_nonneg _)).trans
    (multiplier_ratio_le_inv_alpha hα hrr_pos h4)

/-- Exact algebraic identity `(1 - α²) / α = 3 α - 1` for `α = bunchKaufmanAlpha`. -/
theorem one_sub_bunchKaufmanAlpha_sq_div :
    (1 - bunchKaufmanAlpha ^ 2) / bunchKaufmanAlpha = 3 * bunchKaufmanAlpha - 1 := by
  have hq := bunchKaufmanAlpha_quad_eq
  rw [div_eq_iff bunchKaufmanAlpha_pos.ne']
  linear_combination -hq

/-- **Bunch–Kaufman Branch-3 `1 × 1` column-multiplier and Schur-update bound**: when `M` is
symmetric, `hr : IsMaxOffDiagInCol M p r`, `0 < α`, and
`selectBunchKaufmanPivot M p r α δ = .acceptCand1x1 p` via Branch 3 (`¬ (α * |M r p| ≤ |M p p|)`),
the pivot `M p p` is nonzero, every column-`p` multiplier satisfies
`|M j p / M p p| ≤ colOffDiagSup M r / (α * |M r p|)` for `j ≠ p`, and the `(r, r)` Schur-complement
perturbation satisfies `|M r p ^ 2 / M p p| ≤ colOffDiagSup M r / α` (hence
`|M r r - M r p ^ 2 / M p p| ≤ |M r r| + colOffDiagSup M r / α`). -/
theorem abs_col_multiplier_and_schur_update_le_of_acceptCand1x1_branch3
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hr : IsMaxOffDiagInCol M p r)
    {α δ : ℝ} (hα0 : 0 < α)
    (hsel : selectBunchKaufmanPivot M p r α δ = .acceptCand1x1 p)
    (hnot2 : ¬ (α * |M r p| ≤ |M p p|)) :
    M p p ≠ 0 ∧
      (∀ j ≠ p, |M j p / M p p| ≤ colOffDiagSup M r / (α * |M r p|)) ∧
      |M r p ^ 2 / M p p| ≤ colOffDiagSup M r / α ∧
      |M r r - M r p ^ 2 / M p p| ≤ |M r r| + colOffDiagSup M r / α := by
  rw [selectBunchKaufmanPivot_def] at hsel
  split_ifs at hsel with h1 h3
  set γ_p := |M r p|
  set γ_r := colOffDiagSup M r
  obtain ⟨hγp_pos, _, hγr_pos⟩ := rowMax_pos_of_not_cand_threshold hM hr.1 hα0.le hnot2
  have hpos3 : 0 < α * γ_p ^ 2 / γ_r := div_pos (mul_pos hα0 (sq_pos_of_pos hγp_pos)) hγr_pos
  have hpp_pos : 0 < |M p p| := lt_of_lt_of_le hpos3 h3
  have hpp_ne : M p p ≠ 0 := abs_pos.mp hpp_pos
  have hmul3 : α * γ_p ^ 2 ≤ |M p p| * γ_r := (div_le_iff₀ hγr_pos).mp h3
  have hschur_ub : |M r p ^ 2 / M p p| ≤ colOffDiagSup M r / α := by
    rw [abs_div, abs_pow, div_le_div_iff₀ hpp_pos hα0]
    calc γ_p ^ 2 * α = α * γ_p ^ 2 := mul_comm _ _
      _ ≤ |M p p| * γ_r := hmul3
      _ = γ_r * |M p p| := mul_comm _ _
  refine ⟨hpp_ne, fun j hj ↦ ?_, hschur_ub, ?_⟩
  · rw [abs_div]
    refine (div_le_div_of_nonneg_right (hr.2 j hj) (abs_nonneg _)).trans ?_
    rw [div_le_div_iff₀ hpp_pos (mul_pos hα0 hγp_pos)]
    calc γ_p * (α * γ_p) = α * γ_p ^ 2 := by ring
      _ ≤ |M p p| * γ_r := hmul3
      _ = γ_r * |M p p| := mul_comm _ _
  · exact (abs_sub _ _).trans (add_le_add_right hschur_ub _)

/-- Two-element index map `0 ↦ p`, `1 ↦ r` extracting the `2 × 2` Bunch–Kaufman pivot block. -/
@[nolint defsWithUnderscore]
def pivot2x2Index {n : Type*} (p r : n) : Fin 2 → n | 0 => p | 1 => r

/-- The `2 × 2` principal pivot submatrix `[[M p p, M p r], [M r p, M r r]]` on `Fin 2`. -/
@[nolint defsWithUnderscore]
def pivot2x2Matrix {n : Type*} (M : Matrix n n ℝ) (p r : n) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix (pivot2x2Index p r) (pivot2x2Index p r)
theorem pivot2x2Matrix_def {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    pivot2x2Matrix M p r = M.submatrix (pivot2x2Index p r) (pivot2x2Index p r) := by rfl
@[simp, grind =] theorem pivot2x2Matrix_zero_zero {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    pivot2x2Matrix M p r 0 0 = M p p := by rfl
@[simp, grind =] theorem pivot2x2Matrix_zero_one {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    pivot2x2Matrix M p r 0 1 = M p r := by rfl
@[simp, grind =] theorem pivot2x2Matrix_one_zero {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    pivot2x2Matrix M p r 1 0 = M r p := by rfl
@[simp, grind =] theorem pivot2x2Matrix_one_one {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    pivot2x2Matrix M p r 1 1 = M r r := by rfl

theorem isSymm_pivot2x2Matrix {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) (p r : n) :
    (pivot2x2Matrix M p r).IsSymm := hM.submatrix (pivot2x2Index p r)

theorem det_pivot2x2Matrix {n : Type*} (M : Matrix n n ℝ) (p r : n) :
    (pivot2x2Matrix M p r).det = M p p * M r r - M p r * M r p := by
  rw [Matrix.det_fin_two]; rfl

/-- **Bunch–Kaufman `2 × 2` pivot negative-determinant bound**: when `M` is symmetric,
`hr : IsMaxOffDiagInCol M p r`, `0 < α < 1`, and `selectBunchKaufmanPivot M p r α δ = .accept2x2 p
r`, `pivot2x2Matrix M p r` has strictly negative determinant `< (α ^ 2 - 1) * |M r p| ^ 2 < 0`. -/
theorem det_pivot2x2Matrix_lt_of_accept2x2
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hr : IsMaxOffDiagInCol M p r)
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsel : selectBunchKaufmanPivot M p r α δ = .accept2x2 p r) :
    (pivot2x2Matrix M p r).det < (α ^ 2 - 1) * |M r p| ^ 2 ∧
      (α ^ 2 - 1) * |M r p| ^ 2 < 0 := by
  rw [selectBunchKaufmanPivot_def] at hsel
  split_ifs at hsel with h1 h2 h3 h4
  set γ_p := |M r p|
  set γ_r := colOffDiagSup M r
  obtain ⟨hγp_pos, _, hγr_pos⟩ := rowMax_pos_of_not_cand_threshold hM hr.1 hα0.le h2
  have hlt3 : |M p p| < α * γ_p ^ 2 / γ_r := not_le.mp h3
  have hlt4 : |M r r| < α * γ_r := not_le.mp h4
  have hprod_lt : |M p p| * |M r r| < (α * γ_p ^ 2 / γ_r) * (α * γ_r) := by
    nlinarith [abs_nonneg (M p p), mul_pos hα0 hγr_pos]
  have hcancel : (α * γ_p ^ 2 / γ_r) * (α * γ_r) = α ^ 2 * γ_p ^ 2 := by
    calc (α * γ_p ^ 2 / γ_r) * (α * γ_r) = α ^ 2 * γ_p ^ 2 * (γ_r / γ_r) := by ring
      _ = α ^ 2 * γ_p ^ 2 := by rw [div_self (ne_of_gt hγr_pos), mul_one]
  have hdiag_le : M p p * M r r ≤ |M p p| * |M r r| := by rw [← abs_mul]; exact le_abs_self _
  have hsym : M p r = M r p := by simpa [Matrix.transpose_apply] using congr_fun₂ hM r p
  have hoff_sq : M p r * M r p = γ_p ^ 2 := by rw [hsym, ← sq, ← sq_abs]
  exact ⟨by rw [det_pivot2x2Matrix, hoff_sq]; linarith,
    mul_neg_of_neg_of_pos (sub_neg.mpr (by nlinarith)) (sq_pos_of_pos hγp_pos)⟩

/-- **Bunch–Kaufman `2 × 2` pivot nonsingularity** wired directly to
`selectBunchKaufmanPivot M p r α δ = .accept2x2 p r`. -/
theorem isUnit_pivot2x2Matrix_of_accept2x2
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hr : IsMaxOffDiagInCol M p r)
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsel : selectBunchKaufmanPivot M p r α δ = .accept2x2 p r) :
    IsUnit (pivot2x2Matrix M p r) := by
  obtain ⟨h1, h2⟩ := det_pivot2x2Matrix_lt_of_accept2x2 hM hr hα0 hα1 hsel
  rw [(pivot2x2Matrix M p r).isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ne_of_lt (lt_trans h1 h2)

/-- **Strict indefiniteness (hyperbolic inertia `(1, 1, 0)`) of the `2 × 2` Bunch–Kaufman pivot**
wired directly to `selectBunchKaufmanPivot M p r α δ = .accept2x2 p r`. -/
theorem pivot2x2Matrix_pos_neg_eigenvalues_of_accept2x2
    {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {p r : n} (hr : IsMaxOffDiagInCol M p r)
    {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hsel : selectBunchKaufmanPivot M p r α δ = .accept2x2 p r) :
    let P := pivot2x2Matrix M p r
    ∃ (eigPos eigNeg : ℝ) (vPos vNeg : Fin 2 → ℝ),
      0 < eigPos ∧ eigNeg < 0 ∧ vPos ≠ 0 ∧ vNeg ≠ 0 ∧
      eigPos + eigNeg = P.trace ∧ eigPos * eigNeg = P.det ∧
      P *ᵥ vPos = eigPos • vPos ∧ P *ᵥ vNeg = eigNeg • vNeg := by
  intro P
  obtain ⟨hdet1, hdet2⟩ := det_pivot2x2Matrix_lt_of_accept2x2 hM hr hα0 hα1 hsel
  rw [selectBunchKaufmanPivot_def] at hsel; split_ifs at hsel with h1 h2 h3 h4
  have hdet_neg : P.det < 0 := lt_trans hdet1 hdet2
  have hsym : M p r = M r p := by simpa [Matrix.transpose_apply] using congr_fun₂ hM r p
  have hb_ne : P 0 1 ≠ 0 := by
    change M p r ≠ 0; rw [hsym]; exact abs_pos.mp (pos_of_not_cand_threshold M p r hα0.le h2).2
  have htr : P.trace = P 0 0 + P 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : P.det = P 0 0 * P 1 1 - P 0 1 * P 1 0 := Matrix.det_fin_two P
  set tr := P.trace
  set disc := tr ^ 2 - 4 * P.det
  have hdisc_gt : tr ^ 2 < disc := by linarith
  have hsq_disc : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_trans (sq_nonneg tr) hdisc_gt.le)
  have habs_lt : |tr| < Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg tr) hdisc_gt
  obtain ⟨htr_lo, htr_hi⟩ := abs_lt.mp habs_lt
  let eigPos := (tr + Real.sqrt disc) / 2
  let eigNeg := (tr - Real.sqrt disc) / 2
  have hmul_eig : eigPos * eigNeg = P.det := by
    dsimp [eigPos, eigNeg, disc] at hsq_disc ⊢; linear_combination (-1 / 4 : ℝ) * hsq_disc
  have hsum_eig : eigPos + eigNeg = tr := by dsimp [eigPos, eigNeg]; ring
  have heig_vec : ∀ μ : ℝ, μ ^ 2 - tr * μ + P.det = 0 →
      P *ᵥ ![P 0 1, μ - P 0 0] = μ • ![P 0 1, μ - P 0 0] := by
    intro μ hchar; ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [htr, hdet] at hchar; linear_combination -hchar
  exact ⟨eigPos, eigNeg, ![P 0 1, eigPos - P 0 0], ![P 0 1, eigNeg - P 0 0],
    by dsimp [eigPos]; linarith, by dsimp [eigNeg]; linarith,
    fun h ↦ hb_ne (by simpa using congr_fun h 0), fun h ↦ hb_ne (by simpa using congr_fun h 0),
    hsum_eig, hmul_eig, heig_vec eigPos (by rw [← hsum_eig, ← hmul_eig]; ring),
    heig_vec eigNeg (by rw [← hsum_eig, ← hmul_eig]; ring)⟩

/-- Concrete `3 × 3` symmetric test matrix with nonzero diagonal entries `1 / 10` and `1` whose
modified Bunch–Kaufman evaluation at `α = bunchKaufmanAlpha` and `δ = 1 / 10` reaches Branch 5. -/
@[nolint defsWithUnderscore]
noncomputable def bkWitness3x3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 10
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
    else 0

theorem isSymm_bkWitness3x3 : bkWitness3x3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bkWitness3x3]

/-- Non-vacuity witness: `bkWitness3x3` is symmetric, satisfies `IsMaxOffDiagInCol bkWitness3x3 0
1`, has `matrixOneNorm bkWitness3x3 = 4` and `colOffDiagSup bkWitness3x3 1 = 2`, triggers
`.accept2x2 0 1` at `bunchKaufmanAlpha` and `δ = 1 / 10`, and has invertible `2 × 2` pivot. -/
theorem selectBunchKaufmanPivot_bkWitness3x3 :
    bkWitness3x3.IsSymm ∧ IsMaxOffDiagInCol bkWitness3x3 0 1 ∧ matrixOneNorm bkWitness3x3 = 4 ∧
      colOffDiagSup bkWitness3x3 1 = 2 ∧
      selectBunchKaufmanPivot bkWitness3x3 0 1 bunchKaufmanAlpha (1 / 10) = .accept2x2 0 1 ∧
      IsUnit (pivot2x2Matrix bkWitness3x3 0 1) := by
  have hmax : IsMaxOffDiagInCol bkWitness3x3 0 1 := by
    refine ⟨by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> first | exact absurd rfl hj | norm_num [bkWitness3x3]
  have hnorm : matrixOneNorm bkWitness3x3 = 4 := by
    refine le_antisymm ?_ (le_trans (by norm_num [bkWitness3x3, Fin.sum_univ_three])
      (colOneNorm_le_matrixOneNorm bkWitness3x3 1))
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
    simp only [matrixOneNorm, hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro j _; fin_cases j <;> norm_num [bkWitness3x3, Fin.sum_univ_three]
  have hγr : colOffDiagSup bkWitness3x3 1 = 2 := by
    refine le_antisymm ?_ (le_trans (by norm_num [bkWitness3x3])
      (abs_le_colOffDiagSup bkWitness3x3 (j := 2) (by decide)))
    rw [colOffDiagSup, Finset.sup'_le_iff]
    intro j hj; have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
    fin_cases j <;> first | exact absurd rfl hj1 | norm_num [bkWitness3x3]
  have hsel :
      selectBunchKaufmanPivot bkWitness3x3 0 1 bunchKaufmanAlpha (1 / 10) = .accept2x2 0 1 := by
    have hα_lo : (5 : ℝ) / 8 < bunchKaufmanAlpha := five_eighths_lt_bunchKaufmanAlpha
    have h00 : bkWitness3x3 0 0 = 1 / 10 := by norm_num [bkWitness3x3]
    have h10 : bkWitness3x3 1 0 = 1 := by norm_num [bkWitness3x3]
    have h11 : bkWitness3x3 1 1 = 1 := by norm_num [bkWitness3x3]
    rw [selectBunchKaufmanPivot_def, hnorm, hγr, h00, h10, h11]
    split_ifs <;> norm_num at * <;> linarith
  exact ⟨isSymm_bkWitness3x3, hmax, hnorm, hγr, hsel,
    isUnit_pivot2x2Matrix_of_accept2x2 isSymm_bkWitness3x3 hmax
      bunchKaufmanAlpha_pos bunchKaufmanAlpha_lt_one hsel⟩

end BunchKaufmanPivoting

/-! ### 3. Iterative refinement and Arioli–Demmel–Duff sparse backward error -/

section IterativeRefinement

/-- Single step `d + invM *ᵥ (f - M *ᵥ d)` of iterative refinement for `M *ᵥ d = f`. -/
@[nolint defsWithUnderscore]
def refineStep {n R : Type*} [Fintype n] [CommRing R]
    (M invM : Matrix n n R) (f d : n → R) : n → R := d + invM *ᵥ (f - M *ᵥ d)
theorem refineStep_def {n R : Type*} [Fintype n] [CommRing R]
    (M invM : Matrix n n R) (f d : n → R) :
    refineStep M invM f d = d + invM *ᵥ (f - M *ᵥ d) := by rfl

section WithDecidableEq

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Single-step residual recurrence `f - M *ᵥ refineStep M invM f d = (1 - M * invM) *ᵥ (f - M *ᵥ
d)`. -/
theorem refineStep_residual (M invM : Matrix n n R) (f d : n → R) :
    f - M *ᵥ refineStep M invM f d = (1 - M * invM) *ᵥ (f - M *ᵥ d) := by
  rw [refineStep_def, Matrix.mulVec_add, sub_add_eq_sub_sub, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Closed-form `k`-step residual recurrence for iterated refinement. -/
theorem refineStep_iterate_residual (M invM : Matrix n n R) (f d₀ : n → R) (k : ℕ) :
    f - M *ᵥ (refineStep M invM f)^[k] d₀ = (1 - M * invM) ^ k *ᵥ (f - M *ᵥ d₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', refineStep_residual, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Single-step forward-error recurrence relative to any exact solution `M *ᵥ dStar = f`. -/
theorem refineStep_error (M invM : Matrix n n R) {f dStar : n → R} (hdStar : M *ᵥ dStar = f)
    (d : n → R) : dStar - refineStep M invM f d = (1 - invM * M) *ᵥ (dStar - d) := by
  rw [refineStep_def, ← hdStar, sub_add_eq_sub_sub, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Closed-form `k`-step forward-error recurrence for iterated refinement. -/
theorem refineStep_iterate_error (M invM : Matrix n n R) {f dStar : n → R}
    (hdStar : M *ᵥ dStar = f) (d₀ : n → R) (k : ℕ) :
    dStar - (refineStep M invM f)^[k] d₀ = (1 - invM * M) ^ k *ᵥ (dStar - d₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', refineStep_error M invM hdStar, ih, Matrix.mulVec_mulVec,
        ← pow_succ']

/-- One-step exactness of iterative refinement when `invM` is a left inverse (`invM * M = 1`). -/
theorem refineStep_eq_sol_of_left_inv {M invM : Matrix n n R} (hinv : invM * M = 1)
    {f dStar : n → R} (hdStar : M *ᵥ dStar = f) (d : n → R) :
    refineStep M invM f d = dStar := by
  have h := refineStep_error M invM hdStar d
  rw [hinv, sub_self, Matrix.zero_mulVec, sub_eq_zero] at h; exact h.symm

/-- One-step zero residual when `invM` is a right inverse (`M * invM = 1`). -/
theorem mulVec_refineStep_of_right_inv {M invM : Matrix n n R} (hinv : M * invM = 1)
    (f d : n → R) : M *ᵥ refineStep M invM f d = f := by
  have h := refineStep_residual M invM f d
  rw [hinv, sub_self, Matrix.zero_mulVec, sub_eq_zero] at h; exact h.symm

end WithDecidableEq

end IterativeRefinement

section BackwardError

/-- Entrywise absolute value `|M|` of a real matrix `M : Matrix m n ℝ`. -/
@[nolint defsWithUnderscore]
def absMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ |M i j|
theorem absMatrix_def {m n : Type*} (M : Matrix m n ℝ) :
    absMatrix M = Matrix.of fun i j ↦ |M i j| := by rfl
@[simp, grind =] theorem absMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    absMatrix M i j = |M i j| := by rfl

/-- Entrywise absolute value `|v|` of a real vector `v : m → ℝ`. -/
@[nolint defsWithUnderscore]
def absVec {m : Type*} (v : m → ℝ) : m → ℝ := fun i ↦ |v i|
theorem absVec_def {m : Type*} (v : m → ℝ) : absVec v = fun i ↦ |v i| := by rfl
@[simp, grind =] theorem absVec_apply {m : Type*} (v : m → ℝ) (i : m) :
    absVec v i = |v i| := by rfl

private theorem eq_zero_of_abs_le_mul_abs {m n : Type*} {ΔM M : Matrix m n ℝ} {ε : ℝ}
    (hΔM : ∀ i j, |ΔM i j| ≤ ε * |M i j|) {i : m} {j : n} (h0 : M i j = 0) : ΔM i j = 0 :=
  abs_nonpos_iff.mp ((hΔM i j).trans (by simp [h0]))

section FiniteCols

variable {m n : Type*} [Fintype n]

/-- `ℓ∞` vector norm `‖d‖_∞ = max_j |d_j|` (defaulting to `0` on an empty index type). -/
@[nolint defsWithUnderscore]
noncomputable def vecInfNorm (d : n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then Finset.univ.sup' h fun j ↦ |d j| else 0
theorem vecInfNorm_def (d : n → ℝ) :
    vecInfNorm d =
      if h : (Finset.univ : Finset n).Nonempty then
        Finset.univ.sup' h fun j ↦ |d j|
      else 0 := by rfl

theorem abs_le_vecInfNorm (d : n → ℝ) (j : n) : |d j| ≤ vecInfNorm d := by
  have h : (Finset.univ : Finset n).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [vecInfNorm, h, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ j)

theorem vecInfNorm_nonneg (d : n → ℝ) : 0 ≤ vecInfNorm d := by
  by_cases h : (Finset.univ : Finset n).Nonempty
  · obtain ⟨j₀, _⟩ := h
    exact (abs_nonneg (d j₀)).trans (abs_le_vecInfNorm d j₀)
  · simp [vecInfNorm, h]

@[simp, grind =] theorem vecInfNorm_eq_zero_iff (d : n → ℝ) :
    vecInfNorm d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ abs_nonpos_iff.mp ((abs_le_vecInfNorm d j).trans h.le), ?_⟩
  rintro rfl; refine le_antisymm ?_ (vecInfNorm_nonneg 0)
  by_cases h : (Finset.univ : Finset n).Nonempty
  · simp only [vecInfNorm, h, ↓reduceDIte, Finset.sup'_le_iff]; intro j _; simp
  · simp [vecInfNorm, h]

/-- Standard Arioli–Demmel–Duff componentwise backward-error denominator `|M| |d| + |f|`. -/
@[nolint defsWithUnderscore]
def addDenom (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) : m → ℝ :=
  absMatrix M *ᵥ absVec d + absVec f
theorem addDenom_def (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) :
    addDenom M f d = absMatrix M *ᵥ absVec d + absVec f := by rfl
@[simp, grind =] theorem addDenom_apply (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    addDenom M f d i = (∑ j, |M i j| * |d j|) + |f i| := by
  simp [addDenom, Matrix.mulVec, dotProduct]

/-- Safeguarded Arioli–Demmel–Duff denominator `|M| |d| + ‖d‖_∞ • (|M| e)`. -/
@[nolint defsWithUnderscore]
noncomputable def safeguardedDenom (M : Matrix m n ℝ) (d : n → ℝ) : m → ℝ :=
  absMatrix M *ᵥ absVec d + vecInfNorm d • (absMatrix M *ᵥ fun _ ↦ 1)
theorem safeguardedDenom_def (M : Matrix m n ℝ) (d : n → ℝ) :
    safeguardedDenom M d =
      absMatrix M *ᵥ absVec d + vecInfNorm d • (absMatrix M *ᵥ fun _ ↦ 1) := by rfl
@[simp, grind =] theorem safeguardedDenom_apply
    (M : Matrix m n ℝ) (d : n → ℝ) (i : m) :
    safeguardedDenom M d i = (∑ j, |M i j| * |d j|) + vecInfNorm d * ∑ j, |M i j| := by
  simp [safeguardedDenom, Matrix.mulVec, dotProduct]

/-- Componentwise Arioli–Demmel–Duff backward-error ratio `|(M *ᵥ d - f) i| / addDenom M f d i`. -/
@[nolint defsWithUnderscore]
noncomputable def compBackwardError (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) : ℝ :=
  |(M *ᵥ d - f) i| / addDenom M f d i
theorem compBackwardError_def (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    compBackwardError M f d i = |(M *ᵥ d - f) i| / addDenom M f d i := by rfl

theorem addDenom_nonneg (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    0 ≤ addDenom M f d i := by
  rw [addDenom_apply]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)

/-- Triangle inequality bound `|(M *ᵥ d - f) i| ≤ addDenom M f d i`. -/
theorem abs_residual_le_addDenom (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    |(M *ᵥ d - f) i| ≤ addDenom M f d i := by
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct, addDenom_apply]
  calc |(∑ j, M i j * d j) - f i| ≤ |∑ j, M i j * d j| + |f i| := abs_sub _ _
    _ ≤ (∑ j, |M i j| * |d j|) + |f i| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ abs_mul (M i j) (d j))

/-- Automatic vanishing of `(M *ᵥ d - f) i` whenever `addDenom M f d i = 0`. -/
theorem residual_eq_zero_of_addDenom_eq_zero {M : Matrix m n ℝ} {f : m → ℝ} {d : n → ℝ} {i : m}
    (h0 : addDenom M f d i = 0) : (M *ᵥ d - f) i = 0 :=
  abs_nonpos_iff.mp ((abs_residual_le_addDenom M f d i).trans h0.le)

theorem compBackwardError_nonneg (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    0 ≤ compBackwardError M f d i := div_nonneg (abs_nonneg _) (addDenom_nonneg M f d i)

theorem compBackwardError_le_one (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) (i : m) :
    compBackwardError M f d i ≤ 1 := by
  rw [compBackwardError]
  rcases (addDenom_nonneg M f d i).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (abs_residual_le_addDenom M f d i)

/-- Strict positivity of `safeguardedDenom M d i` on every non-empty row `i` when `d ≠ 0`. -/
theorem safeguardedDenom_pos_of_row_ne_zero {M : Matrix m n ℝ} {d : n → ℝ}
    (hd : d ≠ 0) {i : m} (hrow : ∃ j : n, M i j ≠ 0) :
    0 < safeguardedDenom M d i := by
  obtain ⟨j₀, hj₀⟩ := hrow
  have hd_pos : 0 < vecInfNorm d :=
    lt_of_le_of_ne (vecInfNorm_nonneg d) (Ne.symm ((vecInfNorm_eq_zero_iff d).not.mpr hd))
  rw [safeguardedDenom_apply]
  have hsum_nn : 0 ≤ ∑ j, |M i j| * |d j| :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrow_pos : 0 < ∑ j, |M i j| :=
    lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (M i j)) (Finset.mem_univ j₀))
  exact add_pos_of_nonneg_of_pos hsum_nn (mul_pos hd_pos hrow_pos)

/-- Upper bound `safeguardedDenom M d i ≤ 2 * vecInfNorm d * ∑ j, |M i j|`. -/
theorem safeguardedDenom_le_two_mul (M : Matrix m n ℝ) (d : n → ℝ) (i : m) :
    safeguardedDenom M d i ≤ 2 * vecInfNorm d * ∑ j, |M i j| := by
  rw [safeguardedDenom_apply]
  have h1 : (∑ j, |M i j| * |d j|) ≤ ∑ j, |M i j| * vecInfNorm d :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (abs_le_vecInfNorm d j) (abs_nonneg _)
  rw [← Finset.sum_mul, mul_comm _ (vecInfNorm d)] at h1; linarith

/-- Whenever `|f i| ≤ ‖d‖_∞ * ∑ j, |M i j|`, the standard Arioli–Demmel–Duff denominator
`addDenom M f d i` is bounded above by the safeguarded denominator `safeguardedDenom M d i`. -/
theorem addDenom_le_safeguardedDenom (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ)
    (i : m) (hf : |f i| ≤ vecInfNorm d * ∑ j, |M i j|) :
    addDenom M f d i ≤ safeguardedDenom M d i := by
  rw [addDenom_apply, safeguardedDenom_apply]
  linarith

private noncomputable def unitSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
private theorem abs_unitSign (x : ℝ) : |unitSign x| = 1 := by unfold unitSign; split_ifs <;> simp
private theorem unitSign_mul_self (x : ℝ) : unitSign x * x = |x| := by
  unfold unitSign; split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_one_mul, abs_of_neg (not_le.mp hx)]

/-- **Exact Arioli–Demmel–Duff / Oettli–Prager sparse backward-error theorem**: for any `ε ≥ 0`,
`∀ i, |(M *ᵥ d - f) i| ≤ ε * addDenom M f d i` holds if and only if `d` solves a perturbed system
`(M + ΔM) *ᵥ d = f + Δf` with `|ΔM i j| ≤ ε * |M i j|` and `|Δf i| ≤ ε * |f i|`. -/
theorem abs_residual_le_mul_addDenom_iff_exists_sparse_perturbation
    (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i : m, |(M *ᵥ d - f) i| ≤ ε * addDenom M f d i) ↔
      ∃ (ΔM : Matrix m n ℝ) (Δf : m → ℝ),
        (∀ i j, |ΔM i j| ≤ ε * |M i j|) ∧ (∀ i, |Δf i| ≤ ε * |f i|) ∧
          (M + ΔM) *ᵥ d = f + Δf := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let s : m → ℝ := fun i ↦
      if addDenom M f d i = 0 then 0 else (f i - (M *ᵥ d) i) / addDenom M f d i
    have hs_abs : ∀ i : m, |s i| ≤ ε := by
      intro i; dsimp [s]; split_ifs with h0
      · simpa using hε
      · have hpos : 0 < addDenom M f d i :=
          lt_of_le_of_ne (addDenom_nonneg M f d i) (Ne.symm h0)
        rw [abs_div, abs_of_pos hpos, abs_sub_comm, div_le_iff₀ hpos]; exact h i
    let ΔM : Matrix m n ℝ := Matrix.of fun i j ↦ s i * |M i j| * unitSign (d j)
    let Δf : m → ℝ := fun i ↦ -s i * |f i|
    refine ⟨ΔM, Δf, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
    · dsimp [ΔM]; rw [abs_mul, abs_mul, abs_abs, abs_unitSign, mul_one]
      exact mul_le_mul_of_nonneg_right (hs_abs i) (abs_nonneg (M i j))
    · dsimp [Δf]; rw [abs_mul, abs_neg, abs_abs]
      exact mul_le_mul_of_nonneg_right (hs_abs i) (abs_nonneg (f i))
    · ext i
      have hsum_eq :
          (∑ j, s i * |M i j| * unitSign (d j) * d j) = s i * ∑ j, |M i j| * |d j| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← unitSign_mul_self (d j)]; ring
      have hpert : (ΔM *ᵥ d) i - Δf i = s i * addDenom M f d i := by
        simp only [ΔM, Δf, Matrix.mulVec, dotProduct, Matrix.of_apply, addDenom_apply,
          hsum_eq]; ring
      have hs_mul : s i * addDenom M f d i = f i - (M *ᵥ d) i := by
        dsimp [s]; split_ifs with h0
        · have hr0 := residual_eq_zero_of_addDenom_eq_zero h0
          rw [Pi.sub_apply, sub_eq_zero] at hr0; simp [hr0]
        · exact div_mul_cancel₀ (f i - (M *ᵥ d) i) h0
      simp only [Matrix.add_mulVec, Pi.add_apply]; linarith [hpert.trans hs_mul]
  · rintro ⟨ΔM, Δf, hΔM, hΔf, hsol⟩ i
    have hi := congr_fun hsol i
    simp only [Matrix.add_mulVec, Pi.add_apply] at hi
    have hres : (M *ᵥ d - f) i = Δf i - (ΔM *ᵥ d) i := by rw [Pi.sub_apply]; linarith
    rw [hres, Matrix.mulVec, dotProduct, addDenom_apply]
    calc |Δf i - ∑ j, ΔM i j * d j| ≤ |Δf i| + |∑ j, ΔM i j * d j| := abs_sub _ _
      _ ≤ ε * |f i| + ∑ j, |ΔM i j| * |d j| :=
            add_le_add (hΔf i) ((Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun j _ ↦ abs_mul (ΔM i j) (d j)))
      _ ≤ ε * |f i| + ∑ j, (ε * |M i j|) * |d j| := by gcongr with j _; exact hΔM i j
      _ = ε * ((∑ j, |M i j| * |d j|) + |f i|) := by simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- Divided Arioli–Demmel–Duff backward-error characterization when `∀ i, 0 < addDenom M f d i`. -/
theorem compBackwardError_le_iff_exists_sparse_perturbation
    (M : Matrix m n ℝ) (f : m → ℝ) (d : n → ℝ)
    (hpos : ∀ i : m, 0 < addDenom M f d i) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i : m, compBackwardError M f d i ≤ ε) ↔
      ∃ (ΔM : Matrix m n ℝ) (Δf : m → ℝ),
        (∀ i j, |ΔM i j| ≤ ε * |M i j|) ∧ (∀ i, |Δf i| ≤ ε * |f i|) ∧
          (M + ΔM) *ᵥ d = f + Δf := by
  rw [← abs_residual_le_mul_addDenom_iff_exists_sparse_perturbation M f d hε]
  exact forall_congr' fun i ↦ by rw [compBackwardError, div_le_iff₀ (hpos i)]

end FiniteCols

end BackwardError

/-! ### 4. Cost of solves and multiple centrality corrector count selection -/

section CorrectorSelection

/-- Minimum solves per interior-point iteration `1 + k`. -/
@[nolint defsWithUnderscore]
def minSolvesPerIter (k : ℝ) : ℝ := 1 + k
theorem minSolvesPerIter_def (k : ℝ) : minSolvesPerIter k = 1 + k := by rfl

/-- Estimated solves per interior-point iteration `(1 + k) * (1 + f / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def estSolvesPerIter (k f : ℝ) : ℝ := (1 + k) * (1 + f / 2)
theorem estSolvesPerIter_def (k f : ℝ) : estSolvesPerIter k f = (1 + k) * (1 + f / 2) := by rfl

/-- Maximum solves per interior-point iteration `(1 + k) * (1 + f)`. -/
@[nolint defsWithUnderscore]
def maxSolvesPerIter (k f : ℝ) : ℝ := (1 + k) * (1 + f)
theorem maxSolvesPerIter_def (k f : ℝ) : maxSolvesPerIter k f = (1 + k) * (1 + f) := by rfl

theorem estSolvesPerIter_eq_avg (k f : ℝ) :
    estSolvesPerIter k f = (minSolvesPerIter k + maxSolvesPerIter k f) / 2 := by
  rw [estSolvesPerIter, minSolvesPerIter, maxSolvesPerIter]; ring

/-- Enclosure `minSolvesPerIter k ≤ estSolvesPerIter k f ≤ maxSolvesPerIter k f` for `0 ≤ k, f`. -/
theorem solvesPerIter_bounds {k f : ℝ} (hk : 0 ≤ k) (hf : 0 ≤ f) :
    minSolvesPerIter k ≤ estSolvesPerIter k f ∧ estSolvesPerIter k f ≤ maxSolvesPerIter k f := by
  rw [minSolvesPerIter, estSolvesPerIter, maxSolvesPerIter]; exact ⟨by nlinarith, by nlinarith⟩

/-- Strict enclosure when `0 ≤ k` and `0 < f`. -/
theorem solvesPerIter_strict_bounds {k f : ℝ} (hk : 0 ≤ k) (hf : 0 < f) :
    minSolvesPerIter k < estSolvesPerIter k f ∧ estSolvesPerIter k f < maxSolvesPerIter k f := by
  rw [minSolvesPerIter, estSolvesPerIter, maxSolvesPerIter]; exact ⟨by nlinarith, by nlinarith⟩

/-- Effort-balance threshold equivalence: for `0 ≤ f` and `0 < Es`, `(1 + k) * (1 + f / 2) * Es ≤
Ef * αF ↔ k ≤ Ef * αF / ((1 + f / 2) * Es) - 1`. -/
theorem estSolvesPerIter_mul_le_iff {k f Es Ef αF : ℝ} (hf : 0 ≤ f) (hEs : 0 < Es) :
    (1 + k) * (1 + f / 2) * Es ≤ Ef * αF ↔ k ≤ Ef * αF / ((1 + f / 2) * Es) - 1 := by
  have hden : 0 < (1 + f / 2) * Es := mul_pos (by linarith) hEs
  rw [mul_assoc, ← le_div_iff₀ hden]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact effort-balance equation for `0 ≤ f` and `0 < Es`. -/
theorem estSolvesPerIter_mul_eq_iff {k f Es Ef αF : ℝ} (hf : 0 ≤ f) (hEs : 0 < Es) :
    (1 + k) * (1 + f / 2) * Es = Ef * αF ↔ k = Ef * αF / ((1 + f / 2) * Es) - 1 := by
  have hden : (1 + f / 2) * Es ≠ 0 := ne_of_gt (mul_pos (by linarith) hEs)
  rw [mul_assoc, ← eq_div_iff hden]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Clamped integer corrector selector `min kMax (max 1 ⌊Ef * αF / ((1 + f / 2) * Es) - 1⌋₊)`. -/
@[nolint defsWithUnderscore]
noncomputable def selectCorrectorCount (f Es Ef αF : ℝ) (kMax : ℕ) : ℕ :=
  min kMax (max 1 ⌊Ef * αF / ((1 + f / 2) * Es) - 1⌋₊)
theorem selectCorrectorCount_def (f Es Ef αF : ℝ) (kMax : ℕ) :
    selectCorrectorCount f Es Ef αF kMax =
      min kMax (max 1 ⌊Ef * αF / ((1 + f / 2) * Es) - 1⌋₊) := by rfl

/-- When `1 ≤ kMax`, `selectCorrectorCount` always selects between `1` and `kMax` correctors. -/
theorem selectCorrectorCount_bounds (f Es Ef αF : ℝ) {kMax : ℕ} (hkMax : 1 ≤ kMax) :
    1 ≤ selectCorrectorCount f Es Ef αF kMax ∧ selectCorrectorCount f Es Ef αF kMax ≤ kMax := by
  rw [selectCorrectorCount]; exact ⟨le_min hkMax (le_max_left 1 _), min_le_left _ _⟩

/-- Effort-balance guarantee when `2 * (1 + f / 2) * Es ≤ Ef * αF`. -/
theorem estSolvesPerIter_selectCorrectorCount_le {f Es Ef αF : ℝ} (hf : 0 ≤ f) (hEs : 0 < Es)
    (hcov : 2 * (1 + f / 2) * Es ≤ Ef * αF) (kMax : ℕ) :
    estSolvesPerIter (selectCorrectorCount f Es Ef αF kMax : ℝ) f * Es ≤ Ef * αF := by
  rw [estSolvesPerIter, estSolvesPerIter_mul_le_iff hf hEs]
  set target := Ef * αF / ((1 + f / 2) * Es) - 1
  have hden : 0 < (1 + f / 2) * Es := mul_pos (by linarith) hEs
  have h1_le_target : 1 ≤ target := by
    have h2 : (2 : ℝ) ≤ Ef * αF / ((1 + f / 2) * Es) := by rw [le_div_iff₀ hden]; linarith
    dsimp [target]; linarith
  have h1_le_floor : 1 ≤ ⌊target⌋₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    linarith [Nat.floor_eq_zero.mp h0]
  calc (selectCorrectorCount f Es Ef αF kMax : ℝ)
      ≤ (max 1 ⌊target⌋₊ : ℕ) := by exact_mod_cast min_le_right kMax _
    _ = (⌊target⌋₊ : ℝ) := by rw [max_eq_right h1_le_floor]
    _ ≤ target := Nat.floor_le (by linarith)

end CorrectorSelection

/-- Non-vacuity witness on `Fin 2` for unit lower-triangular `LDLᵀ` solve, sparse Arioli–Demmel–Duff
backward error, safeguarded denominator positivity, and effort-balanced corrector selection. -/
theorem nonvacuity_ldlt_backwardError_corrector :
    (∃ L D : Matrix (Fin 2) (Fin 2) ℝ,
      L.IsLowerTriangular ∧ L 1 0 ≠ 0 ∧ D.IsSymm ∧ IsUnit L ∧ IsUnit D ∧
        (L * D * Lᵀ) *ᵥ ldltSolve L D ![5, 7] = ![5, 7]) ∧
    (∃ (M ΔM : Matrix (Fin 2) (Fin 2) ℝ) (f d Δf : Fin 2 → ℝ),
      M 0 1 = 0 ∧ ΔM 0 1 = 0 ∧ M *ᵥ d ≠ f ∧ 0 < safeguardedDenom M d 0 ∧
        (∀ i j, |ΔM i j| ≤ (1 / 2 : ℝ) * |M i j|) ∧
        (∀ i, |Δf i| ≤ (1 / 2 : ℝ) * |f i|) ∧ (M + ΔM) *ᵥ d = f + Δf) ∧
    (selectCorrectorCount 2 1 20 (1 / 2) 5 = 4 ∧
      estSolvesPerIter (selectCorrectorCount 2 1 20 (1 / 2) 5 : ℝ) 2 * 1 ≤ 20 * (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 2 else 0
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 3]
    have hlow : L.IsLowerTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
    have hL : IsUnit L := isUnit_of_unitLowerTriangular hlow fun i ↦ by fin_cases i <;> simp [L]
    have hD : IsUnit D := by
      rw [D.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num [D]
    exact ⟨L, D, hlow, by norm_num [L], Matrix.isSymm_diagonal _, hL, hD,
      mulVec_ldltSolve hL hD ![5, 7]⟩
  · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 2
    let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 5
    let d : Fin 2 → ℝ := fun _ ↦ 1
    have hres : ∀ i : Fin 2, |(M *ᵥ d - f) i| ≤ (1 / 2 : ℝ) * addDenom M f d i := fun i ↦ by
      fin_cases i <;>
        norm_num [M, f, d, addDenom_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨ΔM, Δf, hΔM, hΔf, hsol⟩ :=
      (abs_residual_le_mul_addDenom_iff_exists_sparse_perturbation M f d (by norm_num)).mp hres
    have hne : M *ᵥ d ≠ f := fun h ↦ by
      have h0 := congr_fun h 0
      norm_num [M, f, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hsafe : 0 < safeguardedDenom M d 0 :=
      safeguardedDenom_pos_of_row_ne_zero (fun h ↦ by simpa [d] using congr_fun h 0)
        ⟨0, by norm_num [M]⟩
    exact ⟨M, ΔM, f, d, Δf, by simp [M], eq_zero_of_abs_le_mul_abs hΔM (by simp [M]),
      hne, hsafe, hΔM, hΔf, hsol⟩
  · have hsel : selectCorrectorCount 2 1 20 (1 / 2) 5 = 4 := by
      rw [selectCorrectorCount_def]
      have harg : (20 : ℝ) * (1 / 2) / ((1 + 2 / 2) * 1) - 1 = (4 : ℕ) := by norm_num
      rw [harg, Nat.floor_natCast]; decide
    exact ⟨hsel, estSolvesPerIter_selectCorrectorCount_le (by norm_num) (by norm_num)
      (by norm_num) 5⟩

end Papers.arxiv_2508_04370
