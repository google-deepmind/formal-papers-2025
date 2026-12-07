module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symmetric Matrix Field Fiber, Matrix Inversion, and Contravariant Inverse Metric

Uses `TauCeti`'s canonical Frobenius inner-product symmetric-matrix space
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` as the field fiber `SymMatrix n`,
establishes matrix inversion smoothness on `invertibleSymMatrixSet n`, and defines the
intrinsic contravariant inverse metric `inverseMetric` on `T*ₓ M`.

## Main declarations

* `SymMatrix`: shorthand for `↥(selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))`.
* `toMatrix`, `ofMatrix`, `symmetrizeMatrix`, `symMatrixEntryCLM`, `inner_eq_trace_mul`.
* `invertibleSymMatrixSet`, `isOpen_invertibleSymMatrixSet`, `invSymMatrix`,
  `contDiffOn_invSymMatrix`.
* `inverseMetric`, `inverseMetric_comm`, `inverseMetric_nondegenerate`.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 140, 204--211, 325--346:
  nondegenerate symmetric metric and inverse metric field spaces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Bundle Filter Manifold Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

section SymMatrixFiber

/-- Canonical finite-dimensional real inner-product space of symmetric `n × n` real matrices,
reusing `TauCeti`'s Frobenius structure on `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
abbrev SymMatrix (n : ℕ) : Type := ↥(selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

/-- View a `SymMatrix n` as an ordinary `Matrix (Fin n) (Fin n) ℝ`. -/
def toMatrix {n : ℕ} (H : SymMatrix n) : Matrix (Fin n) (Fin n) ℝ := H.1

theorem toMatrix_def {n : ℕ} (H : SymMatrix n) : toMatrix H = H.1 := by rfl

@[simp] theorem toMatrix_apply {n : ℕ} (H : SymMatrix n) (i j : Fin n) :
    toMatrix H i j = H.1 i j := by rfl

/-- Every `SymMatrix n` has symmetric underlying matrix. -/
theorem toMatrix_symm {n : ℕ} (H : SymMatrix n) : (toMatrix H).IsSymm := by
  ext i j; exact selfAdjoint.coe_apply_comm H j i

/-- `toMatrix` is injective on `SymMatrix n`. -/
theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) :=
  fun _ _ h ↦ Subtype.ext h

@[simp] theorem toMatrix_zero {n : ℕ} : toMatrix (0 : SymMatrix n) = 0 := by rfl

@[simp] theorem toMatrix_add {n : ℕ} (A B : SymMatrix n) :
    toMatrix (A + B) = toMatrix A + toMatrix B := by rfl

@[simp] theorem toMatrix_sub {n : ℕ} (A B : SymMatrix n) :
    toMatrix (A - B) = toMatrix A - toMatrix B := by rfl

@[simp] theorem toMatrix_smul {n : ℕ} (c : ℝ) (A : SymMatrix n) :
    toMatrix (c • A) = c • toMatrix A := by rfl

/-- Construct a `SymMatrix n` from a symmetric `Matrix (Fin n) (Fin n) ℝ`. -/
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : SymMatrix n :=
  ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2 hA)⟩

@[simp] theorem toMatrix_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    toMatrix (ofMatrix A hA) = A := by rfl

@[simp] theorem ofMatrix_toMatrix {n : ℕ} (H : SymMatrix n) :
    ofMatrix (toMatrix H) (toMatrix_symm H) = H := toMatrix_injective (toMatrix_ofMatrix _ _)

/-- Symmetrize a square real matrix: `2⁻¹ * (A + Aᵀ)`. -/
def symmetrizeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 2⁻¹ * (A i j + A j i)

theorem symmetrizeMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizeMatrix A = Matrix.of fun i j ↦ 2⁻¹ * (A i j + A j i) := by rfl

@[simp] theorem symmetrizeMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmetrizeMatrix A i j = 2⁻¹ * (A i j + A j i) := by rfl

/-- The symmetrization of any square matrix is symmetric. -/
theorem isSymm_symmetrizeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeMatrix A).IsSymm := by ext i j; simp [symmetrizeMatrix]; ring

/-- Symmetrization fixes symmetric matrices. -/
theorem symmetrizeMatrix_eq_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmetrizeMatrix A = A := by ext i j; simp [symmetrizeMatrix, hA.apply i j]; ring

/-- The Frobenius inner product `⟪A, B⟫_ℝ = tr(A * B)` on `SymMatrix n`. -/
theorem inner_eq_trace_mul {n : ℕ} (A B : SymMatrix n) :
    ⟪A, B⟫_ℝ = (toMatrix A * toMatrix B).trace := by
  rw [selfAdjoint.inner_eq_trace_mul A B, Matrix.trace_mul_comm]; rfl

/-- The open subset of invertible symmetric `n × n` real matrices. -/
def invertibleSymMatrixSet (n : ℕ) : Set (SymMatrix n) := { H | (toMatrix H).det ≠ 0 }

theorem invertibleSymMatrixSet_def (n : ℕ) :
    invertibleSymMatrixSet n = { H | (toMatrix H).det ≠ 0 } := by rfl

@[simp] theorem mem_invertibleSymMatrixSet_iff {n : ℕ} (H : SymMatrix n) :
    H ∈ invertibleSymMatrixSet n ↔ (toMatrix H).det ≠ 0 := by rfl

/-- Entry evaluation `(H : Matrix (Fin n) (Fin n) ℝ) i j` as a continuous linear map. -/
def symMatrixEntryCLM {n : ℕ} (i j : Fin n) : SymMatrix n →L[ℝ] ℝ where
  toFun H := toMatrix H i j
  map_add' A B := by simp
  map_smul' c A := by simp
  cont := selfAdjoint.continuous_coe_apply i j

@[simp] theorem symMatrixEntryCLM_apply {n : ℕ} (i j : Fin n) (H : SymMatrix n) :
    symMatrixEntryCLM i j H = toMatrix H i j := by rfl

/-- Smoothness of the determinant of a matrix-valued map with smooth entries. -/
theorem contDiffOn_matrix_det_entries {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : Set X} {A : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x).det) s := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA _ _)

/-- Smoothness of the entries of the matrix inverse on a nonvanishing-determinant set. -/
theorem contDiffOn_matrix_inv_entries {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {s : Set X} {A : X → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0)
    (i j : Fin n) : ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹ i j) s := by
  have hd := (contDiffOn_matrix_det_entries hA).inv hdet
  have hadj : ContDiffOn ℝ ∞ (fun x ↦ (A x).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]; refine contDiffOn_matrix_det_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simpa [Matrix.updateRow_self] using contDiffOn_const
    · simpa [Matrix.updateRow_ne hr] using hA r c
  exact (hd.mul hadj).congr fun x _ ↦ by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Pi.inv_apply]

/-- Smoothness of a `SymMatrix n`-valued map from smoothness of its matrix entries. -/
theorem contDiffOn_ofMatrix_entries {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → Matrix (Fin n) (Fin n) ℝ} (hAs : ∀ x, (A x).IsSymm)
    {s : Set X} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) :
    ContDiffOn ℝ ∞ (fun x ↦ ofMatrix (A x) (hAs x)) s := by
  have hcoord : ContDiffOn ℝ ∞ (fun x (ij : TauCeti.upperTriangle n) ↦ A x ij.1.1 ij.1.2) s :=
    contDiffOn_pi.2 fun ij ↦ hA ij.1.1 ij.1.2
  refine ((TauCeti.symmetricCoordinates n).symm.contDiff.comp_contDiffOn hcoord).congr
    fun x _ ↦ toMatrix_injective ?_
  ext i j; simp only [Function.comp_apply, toMatrix_apply]
  change (A x) i j = ((TauCeti.symmetricCoordinates n).symm (fun ij ↦ A x ij.1.1 ij.1.2)).1 i j
  rcases le_total i j with hij | hji
  · exact (TauCeti.coe_symmetricCoordinates_symm_apply_of_le n
      (fun ij ↦ A x ij.1.1 ij.1.2) hij).symm
  · rw [TauCeti.coe_symmetricCoordinates_symm_apply_of_ge n
      (fun ij ↦ A x ij.1.1 ij.1.2) hji]
    exact ((hAs x).apply i j).symm

/-- `invertibleSymMatrixSet n` is open in `SymMatrix n`. -/
theorem isOpen_invertibleSymMatrixSet (n : ℕ) : IsOpen (invertibleSymMatrixSet n) :=
  isOpen_ne.preimage (contDiffOn_univ.mp
    (contDiffOn_matrix_det_entries fun i j ↦ (symMatrixEntryCLM i j).contDiff.contDiffOn)
    ).continuous

/-- `invertibleSymMatrixSet n` is closed under nonzero real scalar multiplication. -/
theorem smul_mem_invertibleSymMatrixSet {n : ℕ} {u : ℝ} (hu : u ≠ 0) {H : SymMatrix n}
    (hH : H ∈ invertibleSymMatrixSet n) : u • H ∈ invertibleSymMatrixSet n := by
  rw [mem_invertibleSymMatrixSet_iff, toMatrix_smul, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero n hu) hH

/-- Matrix inversion scales homogeneously of degree `-1` under nonzero scalars. -/
theorem matrix_smul_inv {n : ℕ} {c : ℝ} (hc : c ≠ 0) (G : Matrix (Fin n) (Fin n) ℝ) :
    (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
  by_cases hG : G.det = 0
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hG]),
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hG]), smul_zero]
  · exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul _ (Ne.isUnit hG)])

/-- Matrix inversion on `SymMatrix n`. -/
def invSymMatrix {n : ℕ} (H : SymMatrix n) : SymMatrix n :=
  ofMatrix (toMatrix H)⁻¹ (toMatrix_symm H).inv

@[simp] theorem toMatrix_invSymMatrix {n : ℕ} (H : SymMatrix n) :
    toMatrix (invSymMatrix H) = (toMatrix H)⁻¹ := by rfl

/-- Matrix inversion preserves `invertibleSymMatrixSet n`. -/
theorem invSymMatrix_mem_invertibleSymMatrixSet {n : ℕ} {H : SymMatrix n}
    (hH : H ∈ invertibleSymMatrixSet n) : invSymMatrix H ∈ invertibleSymMatrixSet n := by
  rw [mem_invertibleSymMatrixSet_iff, toMatrix_invSymMatrix, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']; exact inv_ne_zero hH

/-- `invSymMatrix` is an involution on `invertibleSymMatrixSet n`. -/
theorem invSymMatrix_invSymMatrix {n : ℕ} {H : SymMatrix n}
    (hH : H ∈ invertibleSymMatrixSet n) : invSymMatrix (invSymMatrix H) = H :=
  toMatrix_injective (by simp [Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit hH)])

/-- `invSymMatrix` scales homogeneously of degree `-1` under nonzero scalars. -/
theorem invSymMatrix_smul {n : ℕ} {u : ℝ} (hu : u ≠ 0) (H : SymMatrix n) :
    invSymMatrix (u • H) = u⁻¹ • invSymMatrix H :=
  toMatrix_injective (by simp [matrix_smul_inv hu])

/-- Inversion on `SymMatrix n` is smooth on `invertibleSymMatrixSet n`. -/
theorem contDiffOn_invSymMatrix (n : ℕ) :
    ContDiffOn ℝ ∞ (invSymMatrix (n := n)) (invertibleSymMatrixSet n) :=
  contDiffOn_ofMatrix_entries (fun H ↦ (toMatrix_symm H).inv) <|
    contDiffOn_matrix_inv_entries (fun i j ↦ (symMatrixEntryCLM i j).contDiff.contDiffOn)
      fun _ hH ↦ hH

end SymMatrixFiber

section ManifoldInverseMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **contravariant inverse metric** `g⁻¹` on `T*ₓ M`, defined by `g⁻¹(α, β) = α(g♯ β)`. -/
def inverseMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    StrongDual ℝ (TangentSpace I x) →L[ℝ] StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun α β : StrongDual ℝ (TangentSpace I x) ↦ α (g.sharp x β.toLinearMap))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add])
    (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul])
    ).toContinuousBilinearMap

theorem inverseMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    inverseMetric g x =
      (LinearMap.mk₂ ℝ (fun α β : StrongDual ℝ (TangentSpace I x) ↦ α (g.sharp x β.toLinearMap))
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add])
        (fun _ _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul])
        ).toContinuousBilinearMap := by rfl

@[simp] theorem inverseMetric_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α β : StrongDual ℝ (TangentSpace I x)) :
    inverseMetric g x α β = α (g.sharp x β.toLinearMap) := by rfl

/-- The contravariant inverse metric is symmetric. -/
theorem inverseMetric_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α β : StrongDual ℝ (TangentSpace I x)) :
    inverseMetric g x α β = inverseMetric g x β α := by
  simp only [inverseMetric_apply]
  rw [show α (g.sharp x β.toLinearMap) = α.toLinearMap (g.sharp x β.toLinearMap) from rfl,
    ← g.apply_sharp_apply x α.toLinearMap, g.apply_comm x, g.apply_sharp_apply x β.toLinearMap]
  rfl

/-- The contravariant inverse metric is nondegenerate on `T*ₓ M`. -/
theorem inverseMetric_nondegenerate (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) : (inverseMetric g x).toBilinForm.Nondegenerate := by
  have hsep : (inverseMetric g x).toBilinForm.SeparatingLeft := fun α hα ↦ by
    ext v; have hv := hα (g.flat x v).toContinuousLinearMap
    simpa [ContinuousLinearMap.toBilinForm_apply, g.sharp_flat_apply] using hv
  exact ⟨hsep, fun β hβ ↦ hsep β fun α ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, inverseMetric_comm]; exact hβ α⟩

end ManifoldInverseMetric

end

end Papers.arxiv_2509_02490
