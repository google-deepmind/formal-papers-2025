module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Reduction Multigrid Block Operators, Exact V-Cycle, and Cyclic Reduction

Lean 4 formalization (under standard Lean axioms) of the algebraic reduction multigrid framework
from Section 2 (`sec:reduction`) of Dargaville, Smedley-Stevenson, Smith, and Pain,
"Solving advection equations with reduction multigrids on GPUs" (`arXiv:2508.17517v3`).

## Main declarations

1. **CF block operators and Galerkin–Schur identities** (`eq:air_two`, `eq:prolong`, `eq:z`):
   * `cfMatrix`, `prolongationOp`, `onePointProlongation`, `restrictionOp`,
     `idealRestrictionBlock`, `idealProlongationBlock`, `approxIdealRestrictionBlock`,
     `coarseGalerkinOp` and their `_def` / `_apply` / `_mulVec` APIs.
   * `coarseGalerkinOp_eq_amgCoarseMatrix`, `coarseGalerkinOp_eq`,
     `coarseGalerkinOp_onePointProlongation`.
   * `restrictionOp_mul_cfMatrix_of_mul_eq`, `coarseGalerkinOp_eq_of_mul_eq_left`,
     `coarseGalerkinOp_idealRestrictionBlock`, `coarseGalerkinOp_onePoint_idealRestrictionBlock`,
     `cfMatrix_mul_prolongationOp_of_mul_eq`, `coarseGalerkinOp_eq_of_mul_eq_right`,
     `coarseGalerkinOp_idealProlongationBlock`.
   * Reindexing bridge to `Matrix.idealProlongation` and `Matrix.genSchurComplement₂₂` via
     `Equiv.sumComm`: `cfMatrix_reindex_sumComm`,
     `prolongationOp_idealProlongationBlock_reindex`,
     `genSchurComplement₁₁_eq_genSchurComplement₂₂`,
     `coarseGalerkinOp_idealRestrictionBlock_eq_idealProlongation_symm`.
2. **Up F-point smoothing (`eq:f_point`) and two-grid exactness**:
   * `fPointSmoothStep`, `fPointSmoothIter`, `fPointSmootherMatrix`, `fPointFullSmoothStep`,
     `fPointFullSmoothIter`, `coarseGridCorrectionOp`, `twoGridReductionProp`.
   * `fPointFullSmoothIter_inr_invariant`, `fPointFullSmoothIter_mulVec_inr_invariant`,
     `fPointFullSmoothIter_inl_eq`, `fPointSmoothIter_sub_eq_pow`,
     `fPointSmoothIter_sub_inv_eq_pow`, `fPointSmoothIter_zero_rhs`.
   * `coarseGridCorrectionOp_eq_amgErrorPropagation`, `coarseGridCorrectionOp_idealRestriction`,
     `coarseGridCorrectionOp_idealRestriction_mulVec_inr`, `fPointSmoothStep_postCoarse_exact`,
     `twoGridReductionProp_ideal_eq`, `twoGridReductionProp_exact_eq_zero`.
3. **Multi-level reduction hierarchy and exact V-cycle solver**:
   * `ReductionHierarchy`, `vCycleCorrection`, `IsExactReduction`, `IsExactReduction.isUnit`,
     `vCycleCorrection_eq_inv_mulVec`.
4. **Special cases and non-vacuity witnesses**:
   * Cyclic reduction for tridiagonal systems (`Matrix.IsTridiagonal`): `evenOddEquiv`,
     `oddEvenEquiv`, `evenOdd_toBlocks₁₁_isDiag_of_isTridiagonal`,
     `evenOdd_toBlocks₂₂_isDiag_of_isTridiagonal`, `evenOdd_schurComplement_isTridiagonal`,
     `oddEven_toBlocks₁₁_isDiag_of_isTridiagonal`, `oddEven_toBlocks₂₂_isDiag_of_isTridiagonal`,
     `oddEven_schurComplement_isTridiagonal`.
   * Threshold-0 independent set F-splitting: `isDiag_toBlocks₁₁_of_independent`,
     `isDiag_toSquareBlockProp_of_supportGraph_indep`,
     `exists_independent_F_diag_C_not_diag_fin_three`.
   * Concrete 3-level asymmetric non-vacuity witness: `exists_exact_twoGrid_and_vCycle_witness`.

## Source correspondence

Corresponds to `paper.tex`, Section 2 (`sec:reduction`,
lines 232–286), equations `eq:air_two`, `eq:prolong`, `eq:z`, and `eq:f_point`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_17517

/-! ### 1. CF Block Operators and Galerkin–Schur Identities -/

section CFBlockDefs

variable {F C R : Type*}

/-- Block `2 × 2` system matrix on the coarse/fine partitioned index space `F ⊕ C`. -/
def cfMatrix (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) : Matrix (F ⊕ C) (F ⊕ C) R :=
  Matrix.fromBlocks A_ff A_fc A_cf A_cc

/-- Definitional expansion of `cfMatrix`. -/
theorem cfMatrix_def (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) :
    cfMatrix A_ff A_fc A_cf A_cc = Matrix.fromBlocks A_ff A_fc A_cf A_cc :=
  by rfl

@[simp, grind =]
theorem cfMatrix_apply₁₁ (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) (i j : F) :
    cfMatrix A_ff A_fc A_cf A_cc (Sum.inl i) (Sum.inl j) = A_ff i j :=
  by rfl

@[simp, grind =]
theorem cfMatrix_apply₁₂ (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) (i : F) (j : C) :
    cfMatrix A_ff A_fc A_cf A_cc (Sum.inl i) (Sum.inr j) = A_fc i j :=
  by rfl

@[simp, grind =]
theorem cfMatrix_apply₂₁ (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) (i : C) (j : F) :
    cfMatrix A_ff A_fc A_cf A_cc (Sum.inr i) (Sum.inl j) = A_cf i j :=
  by rfl

@[simp, grind =]
theorem cfMatrix_apply₂₂ (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) (i j : C) :
    cfMatrix A_ff A_fc A_cf A_cc (Sum.inr i) (Sum.inr j) = A_cc i j :=
  by rfl

/-- Block prolongation operator `[W; I]` mapping coarse vectors `C → R` to `F ⊕ C → R`. -/
def prolongationOp [DecidableEq C] [Zero R] [One R] (W : Matrix F C R) :
    Matrix (F ⊕ C) C R :=
  Matrix.fromRows W 1

/-- Definitional expansion of `prolongationOp`. -/
theorem prolongationOp_def [DecidableEq C] [Zero R] [One R] (W : Matrix F C R) :
    prolongationOp W = Matrix.fromRows W 1 :=
  by rfl

@[simp, grind =]
theorem prolongationOp_apply_inl [DecidableEq C] [Zero R] [One R] (W : Matrix F C R)
    (f : F) (c : C) :
    prolongationOp W (Sum.inl f) c = W f c :=
  by rfl

@[simp, grind =]
theorem prolongationOp_apply_inr [DecidableEq C] [Zero R] [One R] (W : Matrix F C R)
    (c c' : C) :
    prolongationOp W (Sum.inr c) c' = (1 : Matrix C C R) c c' :=
  by rfl

/-- Classical one-point prolongation `[0; I]` extending coarse vectors by zero at F-points. -/
def onePointProlongation (F C R : Type*) [DecidableEq C] [Zero R] [One R] :
    Matrix (F ⊕ C) C R :=
  prolongationOp (0 : Matrix F C R)

/-- Definitional expansion of `onePointProlongation`. -/
theorem onePointProlongation_def (F C R : Type*) [DecidableEq C] [Zero R] [One R] :
    onePointProlongation F C R = prolongationOp (0 : Matrix F C R) :=
  by rfl

@[simp, grind =]
theorem onePointProlongation_apply_inl (F C R : Type*) [DecidableEq C] [Zero R] [One R]
    (f : F) (c : C) :
    onePointProlongation F C R (Sum.inl f) c = 0 :=
  by rfl

@[simp, grind =]
theorem onePointProlongation_apply_inr (F C R : Type*) [DecidableEq C] [Zero R] [One R]
    (c c' : C) :
    onePointProlongation F C R (Sum.inr c) c' = (1 : Matrix C C R) c c' :=
  by rfl

/-- Block restriction operator `[Z I]` mapping `F ⊕ C → R` to coarse vectors `C → R`. -/
def restrictionOp [DecidableEq C] [Zero R] [One R] (Z : Matrix C F R) :
    Matrix C (F ⊕ C) R :=
  Matrix.fromCols Z 1

/-- Definitional expansion of `restrictionOp`. -/
theorem restrictionOp_def [DecidableEq C] [Zero R] [One R] (Z : Matrix C F R) :
    restrictionOp Z = Matrix.fromCols Z 1 :=
  by rfl

@[simp, grind =]
theorem restrictionOp_apply_inl [DecidableEq C] [Zero R] [One R] (Z : Matrix C F R)
    (c : C) (f : F) :
    restrictionOp Z c (Sum.inl f) = Z c f :=
  by rfl

@[simp, grind =]
theorem restrictionOp_apply_inr [DecidableEq C] [Zero R] [One R] (Z : Matrix C F R)
    (c c' : C) :
    restrictionOp Z c (Sum.inr c') = (1 : Matrix C C R) c c' :=
  by rfl

end CFBlockDefs

section CFBlockActions

variable {F C R : Type*}

@[simp, grind =]
theorem cfMatrix_mulVec [Fintype F] [Fintype C] [NonUnitalNonAssocSemiring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (x : F ⊕ C → R) :
    cfMatrix A_ff A_fc A_cf A_cc *ᵥ x =
      Sum.elim (A_ff *ᵥ (x ∘ Sum.inl) + A_fc *ᵥ (x ∘ Sum.inr))
        (A_cf *ᵥ (x ∘ Sum.inl) + A_cc *ᵥ (x ∘ Sum.inr)) := by
  rw [cfMatrix_def, Matrix.fromBlocks_mulVec]

@[simp, grind =]
theorem prolongationOp_mulVec [Fintype C] [DecidableEq C] [Semiring R] (W : Matrix F C R)
    (x_c : C → R) :
    prolongationOp W *ᵥ x_c = Sum.elim (W *ᵥ x_c) x_c := by
  rw [prolongationOp_def, Matrix.fromRows_mulVec, Matrix.one_mulVec]

/-- Prolongation `[W; I]` is injective on coarse vectors. -/
theorem prolongationOp_mulVec_injective [Fintype C] [DecidableEq C] [Semiring R]
    (W : Matrix F C R) :
    Function.Injective (prolongationOp W).mulVec := by
  intro u v huv
  change prolongationOp W *ᵥ u = prolongationOp W *ᵥ v at huv
  ext c
  simpa [prolongationOp_mulVec] using congr_fun huv (Sum.inr c)

@[simp, grind =]
theorem onePointProlongation_mulVec [Fintype C] [DecidableEq C] [Semiring R]
    (x_c : C → R) :
    onePointProlongation F C R *ᵥ x_c = Sum.elim (0 : F → R) x_c := by
  rw [onePointProlongation_def, prolongationOp_mulVec, Matrix.zero_mulVec]

@[simp, grind =]
theorem restrictionOp_mulVec [Fintype F] [Fintype C] [DecidableEq C] [Semiring R]
    (Z : Matrix C F R) (x : F ⊕ C → R) :
    restrictionOp Z *ᵥ x = Z *ᵥ (x ∘ Sum.inl) + x ∘ Sum.inr := by
  rw [restrictionOp_def, Matrix.fromCols_mulVec, Matrix.one_mulVec]

end CFBlockActions

section IdealAndApproxBlocks

/-- Ideal restriction block `-A_cf * A_ff⁻¹`. -/
noncomputable def idealRestrictionBlock {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    (A_ff : Matrix F F R) (A_cf : Matrix C F R) : Matrix C F R :=
  -(A_cf * A_ff⁻¹)

/-- Definitional expansion of `idealRestrictionBlock`. -/
theorem idealRestrictionBlock_def {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    (A_ff : Matrix F F R) (A_cf : Matrix C F R) :
    idealRestrictionBlock A_ff A_cf = -(A_cf * A_ff⁻¹) :=
  by rfl

/-- Ideal prolongation block `-A_ff⁻¹ * A_fc`. -/
noncomputable def idealProlongationBlock {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) : Matrix F C R :=
  -(A_ff⁻¹ * A_fc)

/-- Definitional expansion of `idealProlongationBlock`. -/
theorem idealProlongationBlock_def {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) :
    idealProlongationBlock A_ff A_fc = -(A_ff⁻¹ * A_fc) :=
  by rfl

/-- Approximate ideal restriction block `-A_cf * B_ff` for a sparse inverse `B_ff ≈ A_ff⁻¹`. -/
def approxIdealRestrictionBlock {F C R : Type*} [Fintype F] [Ring R]
    (A_cf : Matrix C F R) (B_ff : Matrix F F R) : Matrix C F R :=
  -(A_cf * B_ff)

/-- Definitional expansion of `approxIdealRestrictionBlock`. -/
theorem approxIdealRestrictionBlock_def {F C R : Type*} [Fintype F] [Ring R]
    (A_cf : Matrix C F R) (B_ff : Matrix F F R) :
    approxIdealRestrictionBlock A_cf B_ff = -(A_cf * B_ff) :=
  by rfl

/-- When the approximate inverse equals `A_ff⁻¹`, `approxIdealRestrictionBlock` coincides with
`idealRestrictionBlock`. -/
theorem approxIdealRestrictionBlock_eq_ideal {F C R : Type*} [Fintype F] [DecidableEq F]
    [CommRing R] (A_ff : Matrix F F R) (A_cf : Matrix C F R) :
    approxIdealRestrictionBlock A_cf A_ff⁻¹ = idealRestrictionBlock A_ff A_cf :=
  by rfl

/-- When `A_ff` is a unit, `idealRestrictionBlock A_ff A_cf` solves `Z * A_ff = -A_cf`. -/
theorem idealRestrictionBlock_mul {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    {A_ff : Matrix F F R} (A_cf : Matrix C F R) (hff : IsUnit A_ff) :
    idealRestrictionBlock A_ff A_cf * A_ff = -A_cf := by
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det A_ff).mp hff
  rw [idealRestrictionBlock_def, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- When `A_ff` is a unit, `idealProlongationBlock A_ff A_fc` solves `A_ff * W = -A_fc`. -/
theorem mul_idealProlongationBlock {F C R : Type*} [Fintype F] [DecidableEq F] [CommRing R]
    {A_ff : Matrix F F R} (A_fc : Matrix F C R) (hff : IsUnit A_ff) :
    A_ff * idealProlongationBlock A_ff A_fc = -A_fc := by
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det A_ff).mp hff
  rw [idealProlongationBlock_def, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

end IdealAndApproxBlocks

section CoarseGalerkin

variable {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq C]

/-- Petrov–Galerkin coarse-grid matrix `R * A * P` for CF block system `A`, prolongator `P`,
and restrictor `R`. -/
def coarseGalerkinOp [Semiring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R) :
    Matrix C C R :=
  restrictionOp Z * cfMatrix A_ff A_fc A_cf A_cc * prolongationOp W

/-- Definitional expansion of `coarseGalerkinOp`. -/
theorem coarseGalerkinOp_def [Semiring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W Z =
      restrictionOp Z * cfMatrix A_ff A_fc A_cf A_cc * prolongationOp W :=
  by rfl

/-- Bridge to `Matrix.amgCoarseMatrix`. -/
theorem coarseGalerkinOp_eq_amgCoarseMatrix [Semiring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (Z : Matrix C F R) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W Z =
      Matrix.amgCoarseMatrix (restrictionOp Z) (cfMatrix A_ff A_fc A_cf A_cc)
        (prolongationOp W) := by
  rw [coarseGalerkinOp_def, Matrix.amgCoarseMatrix_def]

/-- Algebraic block expansion of `coarseGalerkinOp`:
`Z * A_ff * W + Z * A_fc + A_cf * W + A_cc`. -/
theorem coarseGalerkinOp_eq [Semiring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W Z =
      Z * A_ff * W + Z * A_fc + A_cf * W + A_cc := by
  rw [coarseGalerkinOp_def, restrictionOp_def, cfMatrix_def, prolongationOp_def,
    Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.one_mul, Matrix.fromCols_mul_fromRows,
    Matrix.add_mul, Matrix.mul_one]
  abel

/-- Specialization of `coarseGalerkinOp` to one-point prolongation (`W = 0`). -/
@[simp, grind =]
theorem coarseGalerkinOp_onePointProlongation [Semiring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (Z : Matrix C F R) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc 0 Z = Z * A_fc + A_cc := by
  simp [coarseGalerkinOp_eq]

/-- If `Z * A_ff = -A_cf`, left-multiplying the CF block system by `[Z I]` annihilates the F
columns and produces `A_cc + Z * A_fc` on the C columns. -/
theorem restrictionOp_mul_cfMatrix_of_mul_eq [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) {Z : Matrix C F R} (hZ : Z * A_ff = -A_cf) :
    restrictionOp Z * cfMatrix A_ff A_fc A_cf A_cc =
      Matrix.fromCols (0 : Matrix C F R) (A_cc + Z * A_fc) := by
  rw [restrictionOp_def, cfMatrix_def, Matrix.fromCols_mul_fromBlocks, Matrix.one_mul,
    Matrix.one_mul, hZ, neg_add_cancel, add_comm (Z * A_fc) A_cc]

/-- **One-sided Galerkin–Schur theorem (ideal restriction)**: if `Z * A_ff = -A_cf`, then for
every prolongator weight `W`, the coarse Galerkin operator equals `A_cc + Z * A_fc`. -/
theorem coarseGalerkinOp_eq_of_mul_eq_left [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) {Z : Matrix C F R}
    (hZ : Z * A_ff = -A_cf) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W Z = A_cc + Z * A_fc := by
  rw [coarseGalerkinOp_def, restrictionOp_mul_cfMatrix_of_mul_eq A_ff A_fc A_cf A_cc hZ,
    prolongationOp_def, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.mul_one]

/-- **Galerkin–Schur theorem with `idealRestrictionBlock`**: if `A_ff` is a unit, then for
every prolongator weight `W`, `coarseGalerkinOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock ...)`
equals the Schur complement `Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹`. -/
theorem coarseGalerkinOp_idealRestrictionBlock [DecidableEq F] [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (hff : IsUnit A_ff) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf) =
      Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ := by
  rw [coarseGalerkinOp_eq_of_mul_eq_left A_ff A_fc A_cf A_cc W (idealRestrictionBlock_mul A_cf hff),
    idealRestrictionBlock_def, Matrix.neg_mul, ← sub_eq_add_neg,
    Matrix.genSchurComplement₁₁_def]

/-- One-point prolongation (`W = 0`) paired with `idealRestrictionBlock` yields the exact Schur
complement when `A_ff` is a unit. -/
theorem coarseGalerkinOp_onePoint_idealRestrictionBlock [DecidableEq F] [CommRing R]
    {A_ff : Matrix F F R} (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (hff : IsUnit A_ff) :
    restrictionOp (idealRestrictionBlock A_ff A_cf) * cfMatrix A_ff A_fc A_cf A_cc *
        onePointProlongation F C R =
      Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ := by
  rw [onePointProlongation_def, ← coarseGalerkinOp_def,
    coarseGalerkinOp_idealRestrictionBlock A_fc A_cf A_cc 0 hff]

/-- Dual column-block elimination: if `A_ff * W = -A_fc`, right-multiplying the CF system by
`[W; I]` annihilates the F rows and leaves `A_cc + A_cf * W` in the C rows. -/
theorem cfMatrix_mul_prolongationOp_of_mul_eq [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) {W : Matrix F C R} (hW : A_ff * W = -A_fc) :
    cfMatrix A_ff A_fc A_cf A_cc * prolongationOp W =
      Matrix.fromRows (0 : Matrix F C R) (A_cc + A_cf * W) := by
  rw [cfMatrix_def, prolongationOp_def, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one,
    Matrix.mul_one, hW, neg_add_cancel, add_comm (A_cf * W) A_cc]

/-- **Dual one-sided Galerkin–Schur theorem (ideal prolongation)**: if `A_ff * W = -A_fc`, then
for every restrictor weight `Z`, the coarse Galerkin operator equals `A_cc + A_cf * W`. -/
theorem coarseGalerkinOp_eq_of_mul_eq_right [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) {W : Matrix F C R} (Z : Matrix C F R)
    (hW : A_ff * W = -A_fc) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc W Z = A_cc + A_cf * W := by
  rw [coarseGalerkinOp_def, Matrix.mul_assoc,
    cfMatrix_mul_prolongationOp_of_mul_eq A_ff A_fc A_cf A_cc hW, restrictionOp_def,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.one_mul]

/-- **Galerkin–Schur theorem with `idealProlongationBlock`**: if `A_ff` is a unit, then for
every restrictor weight `Z`, `coarseGalerkinOp A_ff A_fc A_cf A_cc (idealProlongationBlock ...) Z`
equals the Schur complement `Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹`. -/
theorem coarseGalerkinOp_idealProlongationBlock [DecidableEq F] [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (Z : Matrix C F R)
    (hff : IsUnit A_ff) :
    coarseGalerkinOp A_ff A_fc A_cf A_cc (idealProlongationBlock A_ff A_fc) Z =
      Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ := by
  rw [coarseGalerkinOp_eq_of_mul_eq_right A_ff A_fc A_cf A_cc Z
      (mul_idealProlongationBlock A_fc hff),
    idealProlongationBlock_def, Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg,
    Matrix.genSchurComplement₁₁_def]

end CoarseGalerkin

section SchurMultigridBridge

variable {F C R : Type*}

/-- Reindexing `cfMatrix A_ff A_fc A_cf A_cc` via `Equiv.sumComm F C` yields the `C ⊕ F` block
matrix `Matrix.fromBlocks A_cc A_cf A_fc A_ff` used in `Matrix.idealProlongation`. -/
theorem cfMatrix_reindex_sumComm (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) :
    (cfMatrix A_ff A_fc A_cf A_cc).reindex (Equiv.sumComm F C) (Equiv.sumComm F C) =
      Matrix.fromBlocks A_cc A_cf A_fc A_ff := by
  ext (i | i) (j | j) <;> rfl

/-- `prolongationOp (idealProlongationBlock A_ff A_fc)` reindexed by `Equiv.sumComm F C` coincides
with `Matrix.idealProlongation A_fc A_ff`. -/
theorem prolongationOp_idealProlongationBlock_reindex [Fintype F] [DecidableEq F] [DecidableEq C]
    [CommRing R] (A_ff : Matrix F F R) (A_fc : Matrix F C R) :
    (prolongationOp (idealProlongationBlock A_ff A_fc)).reindex (Equiv.sumComm F C)
        (Equiv.refl C) =
      Matrix.idealProlongation A_fc A_ff := by
  rw [Matrix.idealProlongation_def]
  ext (i | i) j <;> rfl

/-- `(1,1)` Schur complement on `F ⊕ C` coincides with the `(2,2)` Schur complement on `C ⊕ F`. -/
theorem genSchurComplement₁₁_eq_genSchurComplement₂₂ [Fintype F] [Ring R]
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (G : Matrix F F R) :
    Matrix.genSchurComplement₁₁ A_fc A_cf A_cc G =
      Matrix.genSchurComplement₂₂ A_cc A_cf A_fc G := by
  rw [Matrix.genSchurComplement₁₁_def, Matrix.genSchurComplement₂₂_def]

/-- Bridge connecting `coarseGalerkinOp` using `idealRestrictionBlock` to the `C ⊕ F` Galerkin
product of `Matrix.idealProlongation`. -/
theorem coarseGalerkinOp_idealRestrictionBlock_eq_idealProlongation_symm [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] {A_ff : Matrix F F R} (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (hff : IsUnit A_ff) :
    (Matrix.idealProlongation A_fc A_ff)ᵀ * Matrix.fromBlocks A_cc A_cf A_fc A_ff *
        Matrix.idealProlongation A_fc A_ff =
      coarseGalerkinOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf) := by
  rw [Matrix.idealProlongation_transpose_mul_idealProlongation A_cc A_cf hff,
    ← genSchurComplement₁₁_eq_genSchurComplement₂₂,
    coarseGalerkinOp_idealRestrictionBlock A_fc A_cf A_cc W hff]

end SchurMultigridBridge

/-! ### 2. Up F-Point Smoothing and Two-Grid Exactness -/

section FPointSmoothing

variable {F C R : Type*}

/-- One up F-point smoothing update on `A * e = r` holding `e_c` fixed:
`e_f + B_ff *ᵥ (r_f - A_fc *ᵥ e_c - A_ff *ᵥ e_f)`. -/
def fPointSmoothStep [Fintype F] [Fintype C] [Ring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R) (e_c : C → R)
    (e_f : F → R) : F → R :=
  e_f + B_ff *ᵥ (r_f - A_fc *ᵥ e_c - A_ff *ᵥ e_f)

/-- Definitional expansion of `fPointSmoothStep`. -/
theorem fPointSmoothStep_def [Fintype F] [Fintype C] [Ring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R) (e_c : C → R)
    (e_f : F → R) :
    fPointSmoothStep A_ff A_fc B_ff r_f e_c e_f =
      e_f + B_ff *ᵥ (r_f - A_fc *ᵥ e_c - A_ff *ᵥ e_f) :=
  by rfl

/-- `k` consecutive up F-point smoothing steps holding `e_c` fixed. -/
def fPointSmoothIter [Fintype F] [Fintype C] [Ring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R) (e_c : C → R) :
    ℕ → (F → R) → (F → R)
  | 0, e_f => e_f
  | k + 1, e_f => fPointSmoothStep A_ff A_fc B_ff r_f e_c
      (fPointSmoothIter A_ff A_fc B_ff r_f e_c k e_f)

@[simp, grind =]
theorem fPointSmoothIter_zero [Fintype F] [Fintype C] [Ring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R) (e_c : C → R) (e_f : F → R) :
    fPointSmoothIter A_ff A_fc B_ff r_f e_c 0 e_f = e_f :=
  by rfl

@[simp, grind =]
theorem fPointSmoothIter_succ [Fintype F] [Fintype C] [Ring R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R) (e_c : C → R) (k : ℕ)
    (e_f : F → R) :
    fPointSmoothIter A_ff A_fc B_ff r_f e_c (k + 1) e_f =
      fPointSmoothStep A_ff A_fc B_ff r_f e_c
        (fPointSmoothIter A_ff A_fc B_ff r_f e_c k e_f) :=
  by rfl

/-- Block smoother matrix `fromBlocks B_ff 0 0 0` acting solely on F-points. -/
def fPointSmootherMatrix (C : Type*) [Zero R] (B_ff : Matrix F F R) :
    Matrix (F ⊕ C) (F ⊕ C) R :=
  Matrix.fromBlocks B_ff 0 0 0

/-- Definitional expansion of `fPointSmootherMatrix`. -/
theorem fPointSmootherMatrix_def (C : Type*) [Zero R] (B_ff : Matrix F F R) :
    fPointSmootherMatrix C B_ff = Matrix.fromBlocks B_ff 0 0 0 :=
  by rfl

@[simp, grind =]
theorem fPointSmootherMatrix_apply₁₁ (C : Type*) [Zero R] (B_ff : Matrix F F R)
    (i j : F) :
    fPointSmootherMatrix C B_ff (Sum.inl i) (Sum.inl j) = B_ff i j :=
  by rfl

@[simp, grind =]
theorem fPointSmootherMatrix_apply₁₂ (C : Type*) [Zero R] (B_ff : Matrix F F R)
    (i : F) (j : C) :
    fPointSmootherMatrix C B_ff (Sum.inl i) (Sum.inr j) = 0 :=
  by rfl

@[simp, grind =]
theorem fPointSmootherMatrix_apply₂₁ (C : Type*) [Zero R] (B_ff : Matrix F F R)
    (i : C) (j : F) :
    fPointSmootherMatrix C B_ff (Sum.inr i) (Sum.inl j) = 0 :=
  by rfl

@[simp, grind =]
theorem fPointSmootherMatrix_apply₂₂ (C : Type*) [Zero R] (B_ff : Matrix F F R)
    (i j : C) :
    fPointSmootherMatrix C B_ff (Sum.inr i) (Sum.inr j) = 0 :=
  by rfl

/-- Full-vector up F-point smoothing step `e + fPointSmootherMatrix C B_ff *ᵥ (r - A *ᵥ e)` on
`F ⊕ C`. -/
def fPointFullSmoothStep [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) : F ⊕ C → R :=
  e + fPointSmootherMatrix C B_ff *ᵥ (r - cfMatrix A_ff A_fc A_cf A_cc *ᵥ e)

/-- Definitional expansion of `fPointFullSmoothStep`. -/
theorem fPointFullSmoothStep_def [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) :
    fPointFullSmoothStep A_ff A_fc A_cf A_cc B_ff r e =
      e + fPointSmootherMatrix C B_ff *ᵥ (r - cfMatrix A_ff A_fc A_cf A_cc *ᵥ e) :=
  by rfl

/-- `k` consecutive full-vector up F-point smoothing steps on `F ⊕ C`. -/
def fPointFullSmoothIter [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r : F ⊕ C → R) : ℕ → (F ⊕ C → R) → (F ⊕ C → R)
  | 0, e => e
  | k + 1, e => fPointFullSmoothStep A_ff A_fc A_cf A_cc B_ff r
      (fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r k e)

@[simp, grind =]
theorem fPointFullSmoothIter_zero [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) :
    fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r 0 e = e :=
  by rfl

@[simp, grind =]
theorem fPointFullSmoothIter_succ [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) (k : ℕ) :
    fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r (k + 1) e =
      fPointFullSmoothStep A_ff A_fc A_cf A_cc B_ff r
        (fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r k e) :=
  by rfl

@[simp, grind =]
theorem fPointFullSmoothStep_inr [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) (c : C) :
    fPointFullSmoothStep A_ff A_fc A_cf A_cc B_ff r e (Sum.inr c) = e (Sum.inr c) := by
  rw [fPointFullSmoothStep_def, fPointSmootherMatrix_def, Pi.add_apply, Matrix.fromBlocks_mulVec,
    Sum.elim_inr, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, Pi.zero_apply, add_zero]

@[simp, grind =]
theorem fPointFullSmoothStep_inl [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) (f : F) :
    fPointFullSmoothStep A_ff A_fc A_cf A_cc B_ff r e (Sum.inl f) =
      fPointSmoothStep A_ff A_fc B_ff (r ∘ Sum.inl) (e ∘ Sum.inr) (e ∘ Sum.inl) f := by
  rw [fPointFullSmoothStep_def, fPointSmootherMatrix_def, fPointSmoothStep_def, Pi.add_apply,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl, cfMatrix_mulVec]
  congr 2
  ext i
  simp [sub_sub, add_comm]

/-- Full-vector F-point smoothing preserves C-point values across all iterations. -/
theorem fPointFullSmoothIter_inr_invariant [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) (k : ℕ) :
    fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r k e ∘ Sum.inr = e ∘ Sum.inr := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext c
      rw [fPointFullSmoothIter_succ, Function.comp_apply, fPointFullSmoothStep_inr]
      exact congr_fun ih c

/-- The C-point contribution `A_fc *ᵥ e_c` is invariant across multiple F-point smoothing steps. -/
theorem fPointFullSmoothIter_mulVec_inr_invariant [Fintype F] [Fintype C]
    [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R)
    (A_cc : Matrix C C R) (B_ff : Matrix F F R) (r e : F ⊕ C → R) (k : ℕ) :
    A_fc *ᵥ (fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r k e ∘ Sum.inr) =
      A_fc *ᵥ (e ∘ Sum.inr) := by
  rw [fPointFullSmoothIter_inr_invariant]

/-- On F-points, `k` full-vector F-point smoothing steps coincide with `fPointSmoothIter`. -/
theorem fPointFullSmoothIter_inl_eq [Fintype F] [Fintype C] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R)
    (B_ff : Matrix F F R) (r e : F ⊕ C → R) (k : ℕ) :
    fPointFullSmoothIter A_ff A_fc A_cf A_cc B_ff r k e ∘ Sum.inl =
      fPointSmoothIter A_ff A_fc B_ff (r ∘ Sum.inl) (e ∘ Sum.inr) k (e ∘ Sum.inl) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext f
      rw [fPointFullSmoothIter_succ, Function.comp_apply, fPointFullSmoothStep_inl,
        fPointFullSmoothIter_inr_invariant, ih, fPointSmoothIter_succ]

private theorem fPointSmoothStep_sub_eq [Fintype F] [Fintype C] [DecidableEq F] [Ring R]
    {A_ff : Matrix F F R} {A_fc : Matrix F C R} (B_ff : Matrix F F R) {r_f : F → R}
    {e_c : C → R} {e_f e_f_star : F → R} (hstar : A_ff *ᵥ e_f_star + A_fc *ᵥ e_c = r_f) :
    fPointSmoothStep A_ff A_fc B_ff r_f e_c e_f - e_f_star =
      (1 - B_ff * A_ff) *ᵥ (e_f - e_f_star) := by
  have hr : r_f - A_fc *ᵥ e_c - A_ff *ᵥ e_f = A_ff *ᵥ (e_f_star - e_f) := by
    rw [← hstar, Matrix.mulVec_sub]
    abel
  rw [fPointSmoothStep_def, hr, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    show e_f_star - e_f = -(e_f - e_f_star) by abel, Matrix.mulVec_neg]
  abel

/-- Closed-form error reduction `(1 - B_ff * A_ff) ^ k` across `k` F-point smoothing steps
relative to any fixed-`e_c` F-block solution `e_f_star`. -/
theorem fPointSmoothIter_sub_eq_pow [Fintype F] [Fintype C] [DecidableEq F] [Ring R]
    {A_ff : Matrix F F R} {A_fc : Matrix F C R} (B_ff : Matrix F F R) {r_f : F → R}
    {e_c : C → R} (e_f : F → R) {e_f_star : F → R}
    (hstar : A_ff *ᵥ e_f_star + A_fc *ᵥ e_c = r_f) (k : ℕ) :
    fPointSmoothIter A_ff A_fc B_ff r_f e_c k e_f - e_f_star =
      (1 - B_ff * A_ff) ^ k *ᵥ (e_f - e_f_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [fPointSmoothIter_succ, fPointSmoothStep_sub_eq B_ff hstar, ih, pow_succ',
        Matrix.mulVec_mulVec]

/-- Closed-form error reduction `(1 - B_ff * A_ff) ^ k` when `A_ff` is a unit, relative to
`A_ff⁻¹ *ᵥ (r_f - A_fc *ᵥ e_c)`. -/
theorem fPointSmoothIter_sub_inv_eq_pow [Fintype F] [Fintype C] [DecidableEq F] [CommRing R]
    {A_ff : Matrix F F R} (A_fc : Matrix F C R) (B_ff : Matrix F F R) (r_f : F → R)
    (e_c : C → R) (e_f : F → R) (hff : IsUnit A_ff) (k : ℕ) :
    fPointSmoothIter A_ff A_fc B_ff r_f e_c k e_f - A_ff⁻¹ *ᵥ (r_f - A_fc *ᵥ e_c) =
      (1 - B_ff * A_ff) ^ k *ᵥ (e_f - A_ff⁻¹ *ᵥ (r_f - A_fc *ᵥ e_c)) := by
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det A_ff).mp hff
  refine fPointSmoothIter_sub_eq_pow B_ff e_f ?_ k
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_add_cancel]

/-- Homogeneous F-point smoothing error propagation with `r_f = 0` and `e_c = 0`. -/
theorem fPointSmoothIter_zero_rhs [Fintype F] [Fintype C] [DecidableEq F] [Ring R]
    (A_ff : Matrix F F R) (A_fc : Matrix F C R) (B_ff : Matrix F F R) (e_f : F → R) (k : ℕ) :
    fPointSmoothIter A_ff A_fc B_ff 0 0 k e_f = (1 - B_ff * A_ff) ^ k *ᵥ e_f := by
  simpa using fPointSmoothIter_sub_eq_pow (A_ff := A_ff) (A_fc := A_fc) B_ff e_f
    (e_f_star := 0) (by simp) k

end FPointSmoothing

section TwoGridExactness

variable {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

/-- Two-grid coarse-grid correction error propagator `1 - P * A_coarse_inv * R * A`. -/
def coarseGridCorrectionOp [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R)
    (A_coarse_inv : Matrix C C R) : Matrix (F ⊕ C) (F ⊕ C) R :=
  1 - prolongationOp W * A_coarse_inv * restrictionOp Z * cfMatrix A_ff A_fc A_cf A_cc

/-- Definitional expansion of `coarseGridCorrectionOp`. -/
theorem coarseGridCorrectionOp_def [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R)
    (A_coarse_inv : Matrix C C R) :
    coarseGridCorrectionOp A_ff A_fc A_cf A_cc W Z A_coarse_inv =
      1 - prolongationOp W * A_coarse_inv * restrictionOp Z * cfMatrix A_ff A_fc A_cf A_cc :=
  by rfl

/-- Bridge from `coarseGridCorrectionOp` to `Matrix.amgErrorPropagation` when using the exact
inverse of `coarseGalerkinOp`. -/
theorem coarseGridCorrectionOp_eq_amgErrorPropagation [CommRing R] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (Z : Matrix C F R) :
    coarseGridCorrectionOp A_ff A_fc A_cf A_cc W Z
        (coarseGalerkinOp A_ff A_fc A_cf A_cc W Z)⁻¹ =
      Matrix.amgErrorPropagation (restrictionOp Z) (cfMatrix A_ff A_fc A_cf A_cc)
        (prolongationOp W) := by
  rw [coarseGridCorrectionOp_def, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
    coarseGalerkinOp_eq_amgCoarseMatrix]

/-- Two-grid reduction multigrid error propagator combining coarse-grid correction with up
F-point smoothing: `(1 - M_f * A) * (1 - P * A_coarse_inv * R * A)`. -/
def twoGridReductionProp [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R)
    (A_coarse_inv : Matrix C C R) (B_ff_smooth : Matrix F F R) : Matrix (F ⊕ C) (F ⊕ C) R :=
  (1 - fPointSmootherMatrix C B_ff_smooth * cfMatrix A_ff A_fc A_cf A_cc) *
    coarseGridCorrectionOp A_ff A_fc A_cf A_cc W Z A_coarse_inv

/-- Definitional expansion of `twoGridReductionProp`. -/
theorem twoGridReductionProp_def [Ring R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) (Z : Matrix C F R)
    (A_coarse_inv : Matrix C C R) (B_ff_smooth : Matrix F F R) :
    twoGridReductionProp A_ff A_fc A_cf A_cc W Z A_coarse_inv B_ff_smooth =
      (1 - fPointSmootherMatrix C B_ff_smooth * cfMatrix A_ff A_fc A_cf A_cc) *
        coarseGridCorrectionOp A_ff A_fc A_cf A_cc W Z A_coarse_inv :=
  by rfl

/-- Under ideal restriction (`Z * A_ff = -A_cf`) and invertible `A_coarse = A_cc + Z * A_fc`,
the coarse-grid correction operator simplifies to `fromBlocks 1 (-W) 0 0` for every `W`. -/
theorem coarseGridCorrectionOp_of_mul_eq [CommRing R] (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R) {Z : Matrix C F R}
    (hZ : Z * A_ff = -A_cf) (hc : IsUnit (A_cc + Z * A_fc)) :
    coarseGridCorrectionOp A_ff A_fc A_cf A_cc W Z (A_cc + Z * A_fc)⁻¹ =
      Matrix.fromBlocks 1 (-W) 0 0 := by
  have hcdet : IsUnit (A_cc + Z * A_fc).det := (Matrix.isUnit_iff_isUnit_det _).mp hc
  rw [coarseGridCorrectionOp_def, Matrix.mul_assoc (prolongationOp W * (A_cc + Z * A_fc)⁻¹),
    restrictionOp_mul_cfMatrix_of_mul_eq A_ff A_fc A_cf A_cc hZ, prolongationOp_def,
    Matrix.fromRows_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_zero,
    Matrix.mul_zero, Matrix.mul_assoc W, Matrix.nonsing_inv_mul _ hcdet, Matrix.mul_one,
    ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, neg_zero,
    Matrix.fromBlocks_add, add_zero, zero_add]
  simp only [← sub_eq_add_neg, sub_self]

/-- **Ideal-restriction coarse-grid block formula**: if `A_ff` and
`A_coarse := genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹` are units, then for every `W`,
`coarseGridCorrectionOp` with `Z = idealRestrictionBlock A_ff A_cf` and `A_coarse⁻¹` equals
`fromBlocks 1 (-W) 0 0`. -/
theorem coarseGridCorrectionOp_idealRestriction [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (hff : IsUnit A_ff)
    (hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)) :
    coarseGridCorrectionOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
        (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ =
      Matrix.fromBlocks 1 (-W) 0 0 := by
  have hS : A_cc + idealRestrictionBlock A_ff A_cf * A_fc =
      Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ := by
    rw [idealRestrictionBlock_def, Matrix.neg_mul, ← sub_eq_add_neg,
      Matrix.genSchurComplement₁₁_def]
  have hc' : IsUnit (A_cc + idealRestrictionBlock A_ff A_cf * A_fc) := hS ▸ hc
  simpa only [hS] using
    coarseGridCorrectionOp_of_mul_eq A_ff A_fc A_cf A_cc W (idealRestrictionBlock_mul A_cf hff) hc'

/-- **Exact C-point error annihilation**: with ideal restriction
`Z = idealRestrictionBlock A_ff A_cf`, for any prolongator `W` and any initial error `e₀`, the
post-coarse-correction error `e₁` vanishes identically on all C-points. -/
theorem coarseGridCorrectionOp_idealRestriction_mulVec_inr [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (hff : IsUnit A_ff)
    (hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)) (e₀ : F ⊕ C → R) :
    let e₁ := coarseGridCorrectionOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
      (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ *ᵥ e₀
    ∀ c : C, e₁ (Sum.inr c) = 0 := by
  intro e₁ c
  change (coarseGridCorrectionOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
    (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ *ᵥ e₀) (Sum.inr c) = 0
  rw [coarseGridCorrectionOp_idealRestriction A_fc A_cf A_cc W hff hc, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inr, Pi.zero_apply]

/-- **Exact F-point smoothing on post-coarse-correction error**: starting from `0` correction on
the residual `(A *ᵥ e₁)_f = A_ff *ᵥ (e₁ ∘ Sum.inl) + A_fc *ᵥ (e₁ ∘ Sum.inr)`, one exact F-point
smoothing step with `B_ff = A_ff⁻¹` recovers `e₁ ∘ Sum.inl` exactly. -/
theorem fPointSmoothStep_postCoarse_exact [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (hff : IsUnit A_ff)
    (hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)) (e₀ : F ⊕ C → R) :
    let e₁ := coarseGridCorrectionOp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
      (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ *ᵥ e₀
    fPointSmoothStep A_ff A_fc A_ff⁻¹
      (A_ff *ᵥ (e₁ ∘ Sum.inl) + A_fc *ᵥ (e₁ ∘ Sum.inr)) 0 0 = e₁ ∘ Sum.inl := by
  intro e₁
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det A_ff).mp hff
  have hce : e₁ ∘ Sum.inr = 0 :=
    funext (coarseGridCorrectionOp_idealRestriction_mulVec_inr A_fc A_cf A_cc W hff hc e₀)
  rw [fPointSmoothStep_def, hce, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero, sub_zero,
    sub_zero, zero_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Explicit block form of `twoGridReductionProp` with ideal restriction and arbitrary smoother
`B_ff_smooth`. -/
theorem twoGridReductionProp_ideal_eq [CommRing R] {A_ff : Matrix F F R} (A_fc : Matrix F C R)
    (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (B_ff_smooth : Matrix F F R) (hff : IsUnit A_ff)
    (hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)) :
    twoGridReductionProp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
        (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ B_ff_smooth =
      Matrix.fromBlocks (1 - B_ff_smooth * A_ff) (-((1 - B_ff_smooth * A_ff) * W)) 0 0 := by
  rw [twoGridReductionProp_def, coarseGridCorrectionOp_idealRestriction A_fc A_cf A_cc W hff hc,
    fPointSmootherMatrix_def, cfMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero]
  rw [← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, neg_zero,
    Matrix.fromBlocks_add, add_zero, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg,
    neg_zero]
  congr 1
  · rw [← sub_eq_add_neg]
  · rw [← sub_eq_add_neg, Matrix.sub_mul]

/-- **Two-grid exactness theorem**: with ideal restriction `idealRestrictionBlock A_ff A_cf`,
invertible `A_ff` and Schur complement `A_coarse`, and exact F-point smoother
`B_ff_smooth = A_ff⁻¹`, the two-grid reduction multigrid error propagator vanishes identically for
every `W`. -/
theorem twoGridReductionProp_exact_eq_zero [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cf : Matrix C F R) (A_cc : Matrix C C R) (W : Matrix F C R)
    (hff : IsUnit A_ff)
    (hc : IsUnit (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)) :
    twoGridReductionProp A_ff A_fc A_cf A_cc W (idealRestrictionBlock A_ff A_cf)
        (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹)⁻¹ A_ff⁻¹ = 0 := by
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det A_ff).mp hff
  rw [twoGridReductionProp_ideal_eq A_fc A_cf A_cc W A_ff⁻¹ hff hc,
    Matrix.nonsing_inv_mul _ hdet, sub_self, Matrix.zero_mul, neg_zero, Matrix.fromBlocks_zero]

end TwoGridExactness

/-! ### 3. Multi-Level Reduction Hierarchy and Exact V-Cycle Solver -/

section MultilevelHierarchy

/-- Inductive multi-level reduction multigrid hierarchy parameterized explicitly by the index type
and matrix at each level, storing the CF splitting equivalence `F ⊕ C ≃ n`, prolongation block `W`,
restriction block `Z`, and F-point smoother `B_ff` at every refinement level. -/
inductive ReductionHierarchy.{u, v} (R : Type u) [Semiring R] :
    ∀ {n : Type v}, Matrix n n R → Type (max u (v + 1))
  | coarsest {n : Type v} (A : Matrix n n R) (A_inv : Matrix n n R) :
      ReductionHierarchy R A
  | refine {n F C : Type v} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
      (A : Matrix n n R) (e : F ⊕ C ≃ n)
      (W : Matrix F C R) (Z : Matrix C F R) (B_ff : Matrix F F R)
      (coarse : ReductionHierarchy R
        (let B := A.submatrix e e
         coarseGalerkinOp B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W Z)) :
      ReductionHierarchy R A

/-- One recursive V-cycle reduction multigrid solve step on a `ReductionHierarchy R A` starting
from initial guess `x₀` for `A * x = b`: recursive coarse solve on `A_coarse`, prolongation,
residual recomputation, and one up F-point smoothing step. -/
def vCycleCorrection.{u, v} {R : Type u} [Ring R] :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n R},
      ReductionHierarchy R A → (n → R) → (n → R) → (n → R)
  | _, _, _, A, .coarsest _ A_inv, b, x₀ =>
      x₀ + A_inv *ᵥ (b - A *ᵥ x₀)
  | _, _, _, A,
      @ReductionHierarchy.refine _ _ _ F C instFF instDF instFC instDC _ e W Z B_ff coarse,
      b, x₀ =>
      let : Fintype F := instFF
      let : DecidableEq F := instDF
      let : Fintype C := instFC
      let : DecidableEq C := instDC
      let B := A.submatrix e e
      let r₀_fc := (b - A *ᵥ x₀) ∘ e
      let b_c := restrictionOp Z *ᵥ r₀_fc
      let δ_c := vCycleCorrection coarse b_c 0
      let x₁_fc := x₀ ∘ e + prolongationOp W *ᵥ δ_c
      let r₁_fc := b ∘ e - B *ᵥ x₁_fc
      let x₂_fc := x₁_fc + fPointSmootherMatrix _ B_ff *ᵥ r₁_fc
      x₂_fc ∘ e.symm

@[simp]
theorem vCycleCorrection_coarsest.{u, v} {R : Type u} [Ring R] {n : Type v} [Fintype n]
    [DecidableEq n] (A A_inv : Matrix n n R) (b x₀ : n → R) :
    vCycleCorrection (ReductionHierarchy.coarsest A A_inv) b x₀ = x₀ + A_inv *ᵥ (b - A *ᵥ x₀) :=
  by rfl

/-- Exactness predicate on a `ReductionHierarchy R A`: at the coarsest level `A` is a unit with
exact inverse `A_inv = A⁻¹`, and at each refinement level `A_ff` is a unit, `Z` is the ideal
restrictor, `B_ff = A_ff⁻¹`, and the Schur complement is a unit. -/
def IsExactReduction.{u, v} {R : Type u} [CommRing R] :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n R},
      ReductionHierarchy R A → Prop
  | _, _, _, A, .coarsest _ A_inv => IsUnit A ∧ A_inv = A⁻¹
  | _, _, _, A,
      @ReductionHierarchy.refine _ _ _ F C instFF instDF instFC instDC _ e _ Z B_ff coarse =>
      let : Fintype F := instFF
      let : DecidableEq F := instDF
      let : Fintype C := instFC
      let : DecidableEq C := instDC
      let B := A.submatrix e e
      IsUnit B.toBlocks₁₁ ∧
        Z = idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁ ∧
        B_ff = B.toBlocks₁₁⁻¹ ∧
        IsUnit (Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
          B.toBlocks₁₁⁻¹) ∧
        IsExactReduction coarse

@[simp]
theorem isExactReduction_coarsest_iff.{u, v} {R : Type u} [CommRing R] {n : Type v} [Fintype n]
    [DecidableEq n] (A A_inv : Matrix n n R) :
    IsExactReduction (ReductionHierarchy.coarsest A A_inv) ↔ IsUnit A ∧ A_inv = A⁻¹ :=
  Iff.rfl

@[simp]
theorem isExactReduction_refine_iff.{u, v} {R : Type u} [CommRing R] {n F C : Type v} [Fintype n]
    [DecidableEq n] [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C]
    (A : Matrix n n R) (e : F ⊕ C ≃ n) (W : Matrix F C R) (Z : Matrix C F R)
    (B_ff : Matrix F F R)
    (coarse : ReductionHierarchy R
      (let B := A.submatrix e e
       coarseGalerkinOp B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W Z)) :
    IsExactReduction (ReductionHierarchy.refine A e W Z B_ff coarse) ↔
      let B := A.submatrix e e
      IsUnit B.toBlocks₁₁ ∧
        Z = idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁ ∧
        B_ff = B.toBlocks₁₁⁻¹ ∧
        IsUnit (Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
          B.toBlocks₁₁⁻¹) ∧
        IsExactReduction coarse :=
  Iff.rfl

private theorem submatrix_mulVec_comp {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : Matrix n n R) (e : m ≃ n) (x : n → R) :
    A.submatrix e e *ᵥ (x ∘ e) = (A *ᵥ x) ∘ e := by
  ext i
  exact Equiv.sum_comp e (fun k ↦ A (e i) k * x k)

/-- An exact reduction hierarchy guarantees invertibility of the top-level matrix `A`. -/
theorem IsExactReduction.isUnit.{u, v} {R : Type u} [CommRing R] {n : Type v} [Fintype n]
    [DecidableEq n] {A : Matrix n n R} {h : ReductionHierarchy R A} (hex : IsExactReduction h) :
    IsUnit A := by
  cases h with
  | coarsest A A_inv => exact hex.1
  | refine A e W Z B_ff coarse =>
      rcases hex with ⟨hff, _, _, hc, _⟩
      let B := A.submatrix e e
      have hff_det : IsUnit B.toBlocks₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hff
      let : Invertible B.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet _ hff_det
      have hB_unit : IsUnit B := by
        rw [← Matrix.fromBlocks_toBlocks B, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
        simpa [B, Matrix.genSchurComplement₁₁_def] using hc
      exact (Matrix.isUnit_submatrix_equiv e e).mp hB_unit

/-- **Multi-level exact V-cycle theorem**: if `h` satisfies `IsExactReduction`, then a single
V-cycle `vCycleCorrection h b x₀` produces the exact solution `A⁻¹ *ᵥ b` for every right-hand
side `b` and every initial guess `x₀`. -/
theorem vCycleCorrection_eq_inv_mulVec.{u, v} {R : Type u} [CommRing R] :
    ∀ {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n R}
      (h : ReductionHierarchy R A), IsExactReduction h → ∀ (b x₀ : n → R),
      vCycleCorrection h b x₀ = A⁻¹ *ᵥ b
  | _, _, _, A, .coarsest _ A_inv, hex, b, x₀ => by
      rcases hex with ⟨hA, rfl⟩
      have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
      rw [vCycleCorrection_coarsest, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      abel
  | _, _, _, A,
      @ReductionHierarchy.refine _ _ _ F C instFF instDF instFC instDC _ e W Z B_ff coarse,
      hex, b, x₀ => by
      let : Fintype F := instFF
      let : DecidableEq F := instDF
      let : Fintype C := instFC
      let : DecidableEq C := instDC
      rcases hex with ⟨hff, hZ, hBff, hc, hcoarse⟩
      have ih := vCycleCorrection_eq_inv_mulVec coarse hcoarse
      subst hZ
      subst hBff
      have hA : IsUnit A :=
        (isExactReduction_refine_iff A e W (idealRestrictionBlock _ _) _ coarse |>.mpr
          ⟨hff, rfl, rfl, hc, hcoarse⟩).isUnit
      let B := A.submatrix e e
      have hB_unit : IsUnit B := (Matrix.isUnit_submatrix_equiv e e).mpr hA
      have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB_unit
      let A_c := Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
        B.toBlocks₁₁⁻¹
      have hgal : coarseGalerkinOp B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W
          (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) = A_c :=
        coarseGalerkinOp_idealRestrictionBlock B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W hff
      let b_fc := b ∘ e
      let x₀_fc := x₀ ∘ e
      let x_star_fc := B⁻¹ *ᵥ b_fc
      let e₀_fc := x_star_fc - x₀_fc
      have hB_eq : cfMatrix B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ = B := by
        rw [cfMatrix_def, Matrix.fromBlocks_toBlocks]
      have hBx : B *ᵥ x_star_fc = b_fc := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mulVec]
      have hr₀ : (b - A *ᵥ x₀) ∘ e = B *ᵥ e₀_fc := by
        change b_fc - (A *ᵥ x₀) ∘ e = B *ᵥ (x_star_fc - x₀_fc)
        rw [← submatrix_mulVec_comp A e x₀, Matrix.mulVec_sub, hBx]
      have hδ : vCycleCorrection coarse
          (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
            ((b - A *ᵥ x₀) ∘ e)) 0 =
          A_c⁻¹ *ᵥ (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
            (B *ᵥ e₀_fc)) := by
        rw [ih _ 0, hgal, hr₀]
      have hx₁ : x_star_fc - (x₀_fc + prolongationOp W *ᵥ
          (A_c⁻¹ *ᵥ (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
            (B *ᵥ e₀_fc)))) =
          coarseGridCorrectionOp B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W
            (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) A_c⁻¹ *ᵥ e₀_fc := by
        rw [coarseGridCorrectionOp_def, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB_eq]
        dsimp only [e₀_fc]
        abel
      have hx₂ : x_star_fc -
          ((x₀_fc + prolongationOp W *ᵥ
            (A_c⁻¹ *ᵥ (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
              (B *ᵥ e₀_fc)))) +
            fPointSmootherMatrix _ B.toBlocks₁₁⁻¹ *ᵥ
              (b_fc - B *ᵥ (x₀_fc + prolongationOp W *ᵥ
                (A_c⁻¹ *ᵥ (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
                  (B *ᵥ e₀_fc)))))) = 0 := by
        set x₁_fc := x₀_fc + prolongationOp W *ᵥ
          (A_c⁻¹ *ᵥ (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
            (B *ᵥ e₀_fc)))
        have hr₁ : b_fc - B *ᵥ x₁_fc = B *ᵥ (x_star_fc - x₁_fc) := by
          rw [Matrix.mulVec_sub, hBx]
        have hstep :
            x_star_fc -
                (x₁_fc + fPointSmootherMatrix _ B.toBlocks₁₁⁻¹ *ᵥ (b_fc - B *ᵥ x₁_fc)) =
              (1 - fPointSmootherMatrix _ B.toBlocks₁₁⁻¹ * B) *ᵥ (x_star_fc - x₁_fc) := by
          rw [hr₁, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
          abel
        have h2g := twoGridReductionProp_exact_eq_zero B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ W hff
          hc
        rw [twoGridReductionProp_def, hB_eq] at h2g
        rw [hstep, hx₁, Matrix.mulVec_mulVec, h2g, Matrix.zero_mulVec]
      have hx_fc_eq :
          (x₀_fc + prolongationOp W *ᵥ vCycleCorrection coarse
            (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
              ((b - A *ᵥ x₀) ∘ e)) 0) +
            fPointSmootherMatrix _ B.toBlocks₁₁⁻¹ *ᵥ
              (b_fc - B *ᵥ (x₀_fc + prolongationOp W *ᵥ vCycleCorrection coarse
                (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
                  ((b - A *ᵥ x₀) ∘ e)) 0)) =
            x_star_fc := by
        rw [hδ]
        exact (sub_eq_zero.mp hx₂).symm
      change ((x₀_fc + prolongationOp W *ᵥ vCycleCorrection coarse
        (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
          ((b - A *ᵥ x₀) ∘ e)) 0) +
        fPointSmootherMatrix _ B.toBlocks₁₁⁻¹ *ᵥ
          (b_fc - B *ᵥ (x₀_fc + prolongationOp W *ᵥ vCycleCorrection coarse
            (restrictionOp (idealRestrictionBlock B.toBlocks₁₁ B.toBlocks₂₁) *ᵥ
              ((b - A *ᵥ x₀) ∘ e)) 0))) ∘ e.symm = A⁻¹ *ᵥ b
      rw [hx_fc_eq]
      have hx_inv : x_star_fc = (A⁻¹ *ᵥ b) ∘ e := by
        change B⁻¹ *ᵥ b_fc = (A⁻¹ *ᵥ b) ∘ e
        rw [show B⁻¹ = A⁻¹.submatrix e e from Matrix.inv_submatrix_equiv A e e,
          submatrix_mulVec_comp]
      rw [hx_inv]
      ext i
      simp

end MultilevelHierarchy

/-! ### 4. Special Cases: Cyclic Reduction, Independent Sets, and Non-Vacuity -/

section TridiagonalCyclicReduction

/-- Red-black (even/odd) index bijection `Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n` sending
`Sum.inl k ↦ 2 * k` and `Sum.inr k ↦ 2 * k + 1`. -/
def evenOddEquiv (n : ℕ) : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  left_inv
    | Sum.inl i => by
        have hmod : (2 * i.val) % 2 = 0 := by omega
        simp only [hmod, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    | Sum.inr j => by
        have hmod : ¬ (2 * j.val + 1) % 2 = 0 := by omega
        simp only [hmod, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    by_cases h : k.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)

@[simp]
theorem evenOddEquiv_inl (n : ℕ) (i : Fin ((n + 1) / 2)) :
    (evenOddEquiv n (Sum.inl i) : ℕ) = 2 * i.val :=
  by rfl

@[simp]
theorem evenOddEquiv_inr (n : ℕ) (j : Fin (n / 2)) :
    (evenOddEquiv n (Sum.inr j) : ℕ) = 2 * j.val + 1 :=
  by rfl

/-- Odd/even red-black index bijection `Fin (n / 2) ⊕ Fin ((n + 1) / 2) ≃ Fin n` placing the
odd points in `F` and the even points in `C`. -/
def oddEvenEquiv (n : ℕ) : Fin (n / 2) ⊕ Fin ((n + 1) / 2) ≃ Fin n :=
  (Equiv.sumComm (Fin (n / 2)) (Fin ((n + 1) / 2))).trans (evenOddEquiv n)

@[simp]
theorem oddEvenEquiv_inl (n : ℕ) (i : Fin (n / 2)) :
    (oddEvenEquiv n (Sum.inl i) : ℕ) = 2 * i.val + 1 :=
  by rfl

@[simp]
theorem oddEvenEquiv_inr (n : ℕ) (j : Fin ((n + 1) / 2)) :
    (oddEvenEquiv n (Sum.inr j) : ℕ) = 2 * j.val :=
  by rfl

private theorem isDiag_of_even_step {n m : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTridiagonal) (f : Fin m → Fin n) (p : ℕ)
    (hf : ∀ i : Fin m, (f i : ℕ) = 2 * i.val + p) :
    (A.submatrix f f).IsDiag := by
  intro i j hij
  apply hA
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hi := hf i
  have hj := hf j
  omega

private theorem isTridiagonal_schur_of_parity {n nf nc : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal)
    (eF : Fin nf → Fin n) (eC : Fin nc → Fin n) (pF pC : ℕ)
    (hF : ∀ k : Fin nf, (eF k : ℕ) = 2 * k.val + pF)
    (hC : ∀ i : Fin nc, (eC i : ℕ) = 2 * i.val + pC)
    (_hdiff : pF = pC + 1 ∨ pC = pF + 1) :
    let A_ff := A.submatrix eF eF
    let A_fc := A.submatrix eF eC
    let A_cf := A.submatrix eC eF
    let A_cc := A.submatrix eC eC
    (Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹).IsTridiagonal := by
  intro A_ff A_fc A_cf A_cc i j hij
  have hCC_diag : A_cc.IsDiag := isDiag_of_even_step hA eC pC hC
  have hFF_diag : A_ff.IsDiag := isDiag_of_even_step hA eF pF hF
  have hFF_inv_diag : A_ff⁻¹.IsDiag := by
    rw [← hFF_diag.diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _
  have hcc_zero : A_cc i j = 0 := by
    apply hCC_diag
    intro heq
    subst heq
    omega
  rw [Matrix.genSchurComplement₁₁_apply, hcc_zero, zero_sub, neg_eq_zero,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  have hprod : (∑ x : Fin nf, A_cf i x * A_ff⁻¹ x k) * A_fc k j =
      (A_cf i k * A_ff⁻¹ k k) * A_fc k j := by
    rw [Finset.sum_eq_single k]
    · intro x _ hxk
      rw [hFF_inv_diag hxk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hprod]
  have hi := hC i
  have hj := hC j
  have hk := hF k
  by_cases h1 : (eC i : ℕ) + 1 < eF k ∨ (eF k : ℕ) + 1 < eC i
  · have hzero : A_cf i k = 0 := hA (eC i) (eF k) h1
    rw [hzero, zero_mul, zero_mul]
  · have h2 : (eF k : ℕ) + 1 < eC j ∨ (eC j : ℕ) + 1 < eF k := by omega
    have hzero : A_fc k j = 0 := hA (eF k) (eC j) h2
    rw [hzero, mul_zero]

/-- Under the even/odd red-black splitting `evenOddEquiv n`, the F-F block `A_ff` of a
tridiagonal matrix is diagonal. -/
theorem evenOdd_toBlocks₁₁_isDiag_of_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    (A.submatrix (evenOddEquiv n) (evenOddEquiv n)).toBlocks₁₁.IsDiag :=
  isDiag_of_even_step hA (fun i ↦ evenOddEquiv n (Sum.inl i)) 0 (fun _ ↦ rfl)

/-- Under the even/odd red-black splitting `evenOddEquiv n`, the C-C block `A_cc` of a
tridiagonal matrix is diagonal. -/
theorem evenOdd_toBlocks₂₂_isDiag_of_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    (A.submatrix (evenOddEquiv n) (evenOddEquiv n)).toBlocks₂₂.IsDiag :=
  isDiag_of_even_step hA (fun j ↦ evenOddEquiv n (Sum.inr j)) 1 (fun _ ↦ rfl)

/-- Under `evenOddEquiv n`, the cyclic-reduction Schur complement on `Fin (n / 2)` is again
tridiagonal (`Matrix.IsTridiagonal`). -/
theorem evenOdd_schurComplement_isTridiagonal {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    let B := A.submatrix (evenOddEquiv n) (evenOddEquiv n)
    (Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
      B.toBlocks₁₁⁻¹).IsTridiagonal :=
  isTridiagonal_schur_of_parity hA
    (fun k ↦ evenOddEquiv n (Sum.inl k)) (fun i ↦ evenOddEquiv n (Sum.inr i)) 0 1
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr rfl)

/-- Under the odd/even red-black splitting `oddEvenEquiv n`, the F-F block `A_ff` of a
tridiagonal matrix is diagonal. -/
theorem oddEven_toBlocks₁₁_isDiag_of_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    (A.submatrix (oddEvenEquiv n) (oddEvenEquiv n)).toBlocks₁₁.IsDiag :=
  isDiag_of_even_step hA (fun i ↦ oddEvenEquiv n (Sum.inl i)) 1 (fun _ ↦ rfl)

/-- Under the odd/even red-black splitting `oddEvenEquiv n`, the C-C block `A_cc` of a
tridiagonal matrix is diagonal. -/
theorem oddEven_toBlocks₂₂_isDiag_of_isTridiagonal {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    (A.submatrix (oddEvenEquiv n) (oddEvenEquiv n)).toBlocks₂₂.IsDiag :=
  isDiag_of_even_step hA (fun j ↦ oddEvenEquiv n (Sum.inr j)) 0 (fun _ ↦ rfl)

/-- Under `oddEvenEquiv n`, the cyclic-reduction Schur complement on `Fin ((n + 1) / 2)` is again
tridiagonal (`Matrix.IsTridiagonal`). -/
theorem oddEven_schurComplement_isTridiagonal {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) :
    let B := A.submatrix (oddEvenEquiv n) (oddEvenEquiv n)
    (Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
      B.toBlocks₁₁⁻¹).IsTridiagonal :=
  isTridiagonal_schur_of_parity hA
    (fun k ↦ oddEvenEquiv n (Sum.inl k)) (fun i ↦ oddEvenEquiv n (Sum.inr i)) 1 0
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inl rfl)

end TridiagonalCyclicReduction

section IndependentSetSplitting

/-- If `F` has no nonzero off-diagonal entries under a CF splitting `e : F ⊕ C ≃ n`, then `A_ff`
is diagonal. -/
theorem isDiag_toBlocks₁₁_of_independent {n F C R : Type*} [Zero R] (A : Matrix n n R)
    (e : F ⊕ C ≃ n) (hind : ∀ i j : F, i ≠ j → A (e (Sum.inl i)) (e (Sum.inl j)) = 0) :
    (A.submatrix e e).toBlocks₁₁.IsDiag :=
  fun i j hij ↦ hind i j hij

/-- If `S : Set n` is an independent set in `Matrix.symmSupportGraph A`, then the principal
submatrix `Matrix.toSquareBlockProp A (· ∈ S)` is diagonal. -/
theorem isDiag_toSquareBlockProp_of_supportGraph_indep {n R : Type*} [Zero R] (A : Matrix n n R)
    (S : Set n) (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (Matrix.symmSupportGraph A).Adj i j) :
    (Matrix.toSquareBlockProp A (· ∈ S)).IsDiag := by
  intro i j hij
  have hne : (i : n) ≠ (j : n) := Subtype.coe_ne_coe.mpr hij
  have hnadj := hind i.1 i.2 j.1 j.2
  rw [Matrix.symmSupportGraph_adj] at hnadj
  by_contra hnz
  exact hnadj ⟨hne, Or.inl hnz⟩

/-- **Threshold-0 independent set witness on `Fin 3`**: an invertible asymmetric matrix `A` with
maximal independent set `F = {0}` in `Matrix.symmSupportGraph A` and `C = {1, 2}` has diagonal
invertible `A_ff`, whereas `A_cc` is not diagonal. -/
theorem exists_independent_F_diag_C_not_diag_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 1 ⊕ Fin 2 ≃ Fin 3),
      let B := A.submatrix e e
      IsUnit A ∧
        (∀ j : Fin 3, j ≠ 0 → (Matrix.symmSupportGraph A).Adj 0 j) ∧
        B.toBlocks₁₁.IsDiag ∧ IsUnit B.toBlocks₁₁ ∧ ¬ B.toBlocks₂₂.IsDiag := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, -1; 0, 2, -1; 0, 0, 2]
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
    { toFun := fun
        | Sum.inl _ => 0
        | Sum.inr 0 => 1
        | Sum.inr 1 => 2
      invFun := fun
        | 0 => Sum.inl 0
        | 1 => Sum.inr 0
        | 2 => Sum.inr 1
      left_inv := fun
        | Sum.inl i => by fin_cases i; rfl
        | Sum.inr j => by fin_cases j <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  refine ⟨A, e, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Matrix.isUnit_iff_isUnit_det A).mpr ?_
    have hdet : A.det = 8 := by
      simp [A, Matrix.det_fin_three]
      norm_num
    rw [hdet]
    exact IsUnit.mk0 8 (by norm_num)
  · intro j hj
    rw [Matrix.symmSupportGraph_adj]
    refine ⟨hj.symm, Or.inl ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · norm_num [A]
    · norm_num [A]
  · exact Matrix.isDiag_of_subsingleton _
  · refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have hdet : (A.submatrix e e).toBlocks₁₁.det = 2 := by
      rw [Matrix.det_fin_one]
      rfl
    rw [hdet]
    exact IsUnit.mk0 2 (by norm_num)
  · intro hdiag
    have h12 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    change A 1 2 = 0 at h12
    norm_num [A] at h12

end IndependentSetSplitting

section NonVacuityWitness

/-- **Active asymmetric two-grid and 3-level V-cycle witness**: concrete `Fin 2 ⊕ Fin 2`
invertible asymmetric block matrix over `ℝ` (`4 × 4` → `2 × 2` → `1 × 1`) with non-diagonal
asymmetric blocks `A_ff`, `A_cc`, and Schur complement `A_coarse`, verifying vanishing two-grid
error propagation for both one-point and nontrivial prolongations and exact 1-V-cycle solution
via `vCycleCorrection`. -/
theorem exists_exact_twoGrid_and_vCycle_witness :
    let A_ff : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A_fc : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let A_cf : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let A_cc : Matrix (Fin 2) (Fin 2) ℝ := !![3, 2; -1, 1]
    let A := cfMatrix A_ff A_fc A_cf A_cc
    let A_coarse := Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹
    let W_nonzero : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let b_sample : Fin 2 ⊕ Fin 2 → ℝ := fun
      | Sum.inl 0 => 1
      | Sum.inl 1 => 2
      | Sum.inr 0 => 3
      | Sum.inr 1 => 4
    IsUnit A ∧ ¬ A.IsSymm ∧
      IsUnit A_ff ∧ ¬ A_ff.IsDiag ∧
      IsUnit A_coarse ∧ ¬ A_coarse.IsDiag ∧
      twoGridReductionProp A_ff A_fc A_cf A_cc 0
        (idealRestrictionBlock A_ff A_cf) A_coarse⁻¹ A_ff⁻¹ = 0 ∧
      twoGridReductionProp A_ff A_fc A_cf A_cc W_nonzero
        (idealRestrictionBlock A_ff A_cf) A_coarse⁻¹ A_ff⁻¹ = 0 ∧
      ∃ h : ReductionHierarchy ℝ A,
        IsExactReduction h ∧
        (∀ b x₀ : Fin 2 ⊕ Fin 2 → ℝ, vCycleCorrection h b x₀ = A⁻¹ *ᵥ b) ∧
        (∀ x₀ : Fin 2 ⊕ Fin 2 → ℝ, A *ᵥ vCycleCorrection h b_sample x₀ = b_sample) := by
  intro A_ff A_fc A_cf A_cc A A_coarse W_nonzero b_sample
  have hff_inv : A_ff⁻¹ = !![1, -1; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A_ff, Matrix.mul_apply, Fin.sum_univ_two]
  have hff_det : A_ff.det = 1 := by
    simp [A_ff, Matrix.det_fin_two]
  have hff : IsUnit A_ff :=
    (Matrix.isUnit_iff_isUnit_det A_ff).mpr (hff_det ▸ isUnit_one)
  have hff_not_diag : ¬ A_ff.IsDiag := by
    intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    norm_num [A_ff] at h01
  have hAc_eq : A_coarse = !![2, 1; -1, 0] := by
    rw [show A_coarse = Matrix.genSchurComplement₁₁ A_fc A_cf A_cc A_ff⁻¹ from rfl,
      Matrix.genSchurComplement₁₁_def, hff_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_cc, A_cf, A_fc] <;> norm_num
  have hc : IsUnit A_coarse := by
    refine (Matrix.isUnit_iff_isUnit_det A_coarse).mpr ?_
    rw [hAc_eq]
    have hdet : (!![(2 : ℝ), 1; -1, 0]).det = 1 := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  have hc_not_diag : ¬ A_coarse.IsDiag := by
    intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    rw [hAc_eq] at h01
    norm_num at h01
  have hA : IsUnit A := by
    let : Invertible A_ff := Matrix.invertibleOfIsUnitDet A_ff (hff_det ▸ isUnit_one)
    rw [show A = Matrix.fromBlocks A_ff A_fc A_cf A_cc from rfl,
      Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
    simpa [A_coarse, Matrix.genSchurComplement₁₁_def] using hc
  have hA_not_symm : ¬ A.IsSymm := by
    intro hs
    have h12 := congr_fun (congr_fun hs.eq (Sum.inl 0)) (Sum.inr 0)
    change A_cf 0 0 = A_fc 0 0 at h12
    norm_num [A_cf, A_fc] at h12
  have h2g0 := twoGridReductionProp_exact_eq_zero A_fc A_cf A_cc 0 hff hc
  have h2gW := twoGridReductionProp_exact_eq_zero A_fc A_cf A_cc W_nonzero hff hc
  -- Construct an explicit 3-level hierarchy: Fin 2 ⊕ Fin 2 → Fin 2 → Fin 1
  let e2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 := evenOddEquiv 2
  let B2 := A_coarse.submatrix e2 e2
  let Z2 := idealRestrictionBlock B2.toBlocks₁₁ B2.toBlocks₂₁
  let A1 := coarseGalerkinOp B2.toBlocks₁₁ B2.toBlocks₁₂ B2.toBlocks₂₁ B2.toBlocks₂₂ 0 Z2
  have hB2_11 : B2.toBlocks₁₁ = !![2] := by
    ext i j; fin_cases i; fin_cases j
    change A_coarse (e2 (Sum.inl 0)) (e2 (Sum.inl 0)) = 2
    rw [hAc_eq]; rfl
  have hB2_12 : B2.toBlocks₁₂ = !![1] := by
    ext i j; fin_cases i; fin_cases j
    change A_coarse (e2 (Sum.inl 0)) (e2 (Sum.inr 0)) = 1
    rw [hAc_eq]; rfl
  have hB2_21 : B2.toBlocks₂₁ = !![-1] := by
    ext i j; fin_cases i; fin_cases j
    change A_coarse (e2 (Sum.inr 0)) (e2 (Sum.inl 0)) = -1
    rw [hAc_eq]; rfl
  have hB2_22 : B2.toBlocks₂₂ = !![0] := by
    ext i j; fin_cases i; fin_cases j
    change A_coarse (e2 (Sum.inr 0)) (e2 (Sum.inr 0)) = 0
    rw [hAc_eq]; rfl
  have hB2_11_unit : IsUnit B2.toBlocks₁₁ := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [hB2_11, Matrix.det_fin_one]
    exact IsUnit.mk0 2 (by norm_num)
  have hA1_eq : A1 = !![(1 / 2 : ℝ)] := by
    dsimp [A1]
    rw [coarseGalerkinOp_idealRestrictionBlock _ _ _ _ hB2_11_unit,
      Matrix.genSchurComplement₁₁_def, hB2_11, hB2_12, hB2_21, hB2_22]
    have hinv2 : (!![(2 : ℝ)])⁻¹ = !![(1 / 2 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [hinv2]
    ext i j; fin_cases i; fin_cases j; simp
  have hA1_unit : IsUnit A1 := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [hA1_eq, Matrix.det_fin_one]
    exact IsUnit.mk0 (1 / 2 : ℝ) (by norm_num)
  let h_level1 : ReductionHierarchy ℝ A1 := ReductionHierarchy.coarsest A1 A1⁻¹
  let h_level2 : ReductionHierarchy ℝ A_coarse :=
    ReductionHierarchy.refine A_coarse e2 0 Z2 B2.toBlocks₁₁⁻¹ h_level1
  let e1 : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 ⊕ Fin 2) := Equiv.refl _
  have hB1_11 : (A.submatrix e1 e1).toBlocks₁₁ = A_ff := rfl
  have hB1_12 : (A.submatrix e1 e1).toBlocks₁₂ = A_fc := rfl
  have hB1_21 : (A.submatrix e1 e1).toBlocks₂₁ = A_cf := rfl
  have hB1_22 : (A.submatrix e1 e1).toBlocks₂₂ = A_cc := rfl
  have hgal1 : coarseGalerkinOp (A.submatrix e1 e1).toBlocks₁₁
      (A.submatrix e1 e1).toBlocks₁₂ (A.submatrix e1 e1).toBlocks₂₁
      (A.submatrix e1 e1).toBlocks₂₂ 0 (idealRestrictionBlock A_ff A_cf) = A_coarse := by
    rw [hB1_11, hB1_12, hB1_21, hB1_22]
    exact coarseGalerkinOp_idealRestrictionBlock A_fc A_cf A_cc 0 hff
  let h_top : ReductionHierarchy ℝ A :=
    ReductionHierarchy.refine A e1 0 (idealRestrictionBlock A_ff A_cf) A_ff⁻¹
      (hgal1 ▸ h_level2)
  have hex2 : IsExactReduction h_level2 := by
    rw [isExactReduction_refine_iff]
    refine ⟨hB2_11_unit, rfl, rfl, ?_, ?_⟩
    · have hS2 : Matrix.genSchurComplement₁₁ B2.toBlocks₁₂ B2.toBlocks₂₁ B2.toBlocks₂₂
          B2.toBlocks₁₁⁻¹ = A1 := by
        simpa [A1] using
          (coarseGalerkinOp_idealRestrictionBlock B2.toBlocks₁₂ B2.toBlocks₂₁ B2.toBlocks₂₂ 0
            hB2_11_unit).symm
      rw [hS2]
      exact hA1_unit
    · rw [isExactReduction_coarsest_iff]
      exact ⟨hA1_unit, rfl⟩
  have hex_top : IsExactReduction h_top := by
    dsimp [h_top]
    rw [isExactReduction_refine_iff]
    refine ⟨hff, rfl, rfl, hc, ?_⟩
    clear h_top
    revert hgal1
    generalize coarseGalerkinOp (A.submatrix e1 e1).toBlocks₁₁
      (A.submatrix e1 e1).toBlocks₁₂ (A.submatrix e1 e1).toBlocks₂₁
      (A.submatrix e1 e1).toBlocks₂₂ 0 (idealRestrictionBlock A_ff A_cf) = M
    rintro rfl
    exact hex2
  have hv_all : ∀ b x₀ : Fin 2 ⊕ Fin 2 → ℝ, vCycleCorrection h_top b x₀ = A⁻¹ *ᵥ b :=
    vCycleCorrection_eq_inv_mulVec h_top hex_top
  refine ⟨hA, hA_not_symm, hff, hff_not_diag, hc, hc_not_diag, h2g0, h2gW, h_top, hex_top,
    hv_all, fun x₀ ↦ ?_⟩
  rw [hv_all b_sample x₀, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

end NonVacuityWitness

end Papers.arxiv_2508_17517
