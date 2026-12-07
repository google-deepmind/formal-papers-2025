module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Topology.Grassmannian.Basic
public import TauCeti.Topology.Grassmannian.Orthonormal

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic
import PaperLib.Analysis.Matrix.MatrixQR

/-!
# Core Definitions and Carrier Bridges for Subspace Regression

This module defines the shared mathematical objects for `Papers.arxiv_2509_23249`
("Deep Learning for Subspace Regression", `arXiv:2509.23249v4`), bridging tall full-rank
matrices in `ℝ^{n × k}` to `TauCeti.finiteFullRankFrame`, `TauCeti.finiteOrthonormalFrame`,
and `TauCeti.finiteGrassmannian`.

## Main declarations

* Tall full-rank matrices and Grassmannian equivalence classes:
  `subspaceOfMatrix`, `IsRightGLEquiv`, `fullRankFrameOfMatrix`, `grassmannianOfMatrix`,
  `orthonormalColsSubspace`.
* Matrix Frobenius norm squared, orthogonal projectors, reduced QR decompositions, and subspace
  regression losses: `frobeniusSq`, `orthProjector`, `IsReducedQR`, `exists_isReducedQR`,
  `canonicalReducedQ`, `loss1OfQR`, `loss1`, `loss2`.
* Parametric constant-coefficient Dirichlet eigenproblem objects:
  `ModeIndex`, `IsPosCoeffs`, `eigenfun`, `eigenEnergy`, `latticeEnergy`,
  `IsEigenOrdering`, `IsValidOrderingSelector`, `canonicalEigenOrder`, `eligibleModes`,
  `eigenvectorAt`, `eigenspaceUpTo`, `setFk`, `setGk`, `countFk`, `countGk`,
  `unionBasisModes`, `unionSubspaceW`, `divisorSum`.

## Source correspondence

- Section 2.1 (`subreg.tex:63-77`): `subspaceOfMatrix`, `IsRightGLEquiv`,
  `grassmannianOfMatrix`.
- Section 2.2.1 (`subreg.tex:123-131`, Theorem 1 & footnote): `IsReducedQR`,
  `frobeniusSq`, `orthProjector`, `loss1OfQR`, `loss1`, `loss2`.
- Section 2.3 (`subreg.tex:149-168`, (7) & Theorem 3): `ModeIndex`, `IsPosCoeffs`,
  `eigenfun`, `eigenEnergy`, `IsEigenOrdering`, `eigenvectorAt`, `eigenspaceUpTo`,
  `countFk`, `countGk`, `unionSubspaceW`.

## Formalization notes

None in this core definitions file; compiled statement discrepancies are tracked in
`README.md#formalization-notes` and proved in `LossFunctions.lean` and
`ParametricEigenproblemRefutations.lean`.
-/

public section

open scoped Matrix
open Module Submodule

namespace Papers.arxiv_2509_23249

/-! ### 1. Tall Full-Rank Matrices, Equivalence Classes, and Grassmannian Bridges -/

section Subspaces

/-- The column space `S(A) = {A *ᵥ α | α ∈ ℝ^k}` of a matrix `A : Matrix (Fin n) (Fin k) ℝ`. -/
noncomputable def subspaceOfMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range A.mulVecLin

/-- Definitional expansion of `subspaceOfMatrix`. -/
theorem subspaceOfMatrix_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    subspaceOfMatrix A = LinearMap.range A.mulVecLin := (rfl)

/-- Membership characterization for `subspaceOfMatrix`. -/
@[simp] theorem mem_subspaceOfMatrix_iff {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    {v : Fin n → ℝ} :
    v ∈ subspaceOfMatrix A ↔ ∃ α : Fin k → ℝ, A *ᵥ α = v :=
  Iff.rfl

/-- `subspaceOfMatrix A` equals the span of the columns of `A`. -/
theorem subspaceOfMatrix_eq_span_cols {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    subspaceOfMatrix A = Submodule.span ℝ (Set.range A.col) := by
  rw [subspaceOfMatrix_def, Matrix.range_mulVecLin]

/-- Right multiplication by an invertible `k × k` matrix preserves `subspaceOfMatrix`. -/
theorem subspaceOfMatrix_mul_unit {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (G : GL (Fin k) ℝ) :
    subspaceOfMatrix (A * (G : Matrix (Fin k) (Fin k) ℝ)) = subspaceOfMatrix A := by
  ext v
  simp only [mem_subspaceOfMatrix_iff]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨(G : Matrix (Fin k) (Fin k) ℝ) *ᵥ α, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨α, rfl⟩
    refine ⟨(G⁻¹ : GL (Fin k) ℝ).1 *ᵥ α, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp

/-- Two `n × k` matrices lie in the same right `GL(k)` equivalence class `⌈A⌉` if `A₁ = A₂ * G`
for some `G : GL (Fin k) ℝ`. -/
def IsRightGLEquiv {n k : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∃ G : GL (Fin k) ℝ, A₁ = A₂ * (G : Matrix (Fin k) (Fin k) ℝ)

/-- Definitional expansion of `IsRightGLEquiv`. -/
theorem isRightGLEquiv_def {n k : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin k) ℝ) :
    IsRightGLEquiv A₁ A₂ ↔ ∃ G : GL (Fin k) ℝ, A₁ = A₂ * (G : Matrix (Fin k) (Fin k) ℝ) :=
  Iff.rfl

/-- Right `GL(k)` equivalence is reflexive. -/
theorem isRightGLEquiv_refl {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    IsRightGLEquiv A A :=
  ⟨1, by simp⟩

/-- Right `GL(k)` equivalence is symmetric. -/
theorem isRightGLEquiv_symm {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h : IsRightGLEquiv A₁ A₂) : IsRightGLEquiv A₂ A₁ := by
  rcases h with ⟨G, rfl⟩
  exact ⟨G⁻¹, by simp [Matrix.mul_assoc]⟩

/-- Right `GL(k)` equivalence is transitive. -/
theorem isRightGLEquiv_trans {n k : ℕ} {A₁ A₂ A₃ : Matrix (Fin n) (Fin k) ℝ}
    (h₁₂ : IsRightGLEquiv A₁ A₂) (h₂₃ : IsRightGLEquiv A₂ A₃) :
    IsRightGLEquiv A₁ A₃ := by
  rcases h₁₂ with ⟨G₁, rfl⟩
  rcases h₂₃ with ⟨G₂, rfl⟩
  exact ⟨G₂ * G₁, by simp [Matrix.mul_assoc]⟩

/-- Right `GL(k)` equivalence implies equality of column spaces. -/
theorem subspaceOfMatrix_eq_of_isRightGLEquiv {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h : IsRightGLEquiv A₁ A₂) : subspaceOfMatrix A₁ = subspaceOfMatrix A₂ := by
  rcases h with ⟨G, rfl⟩
  exact subspaceOfMatrix_mul_unit A₂ G

private lemma rank_eq_iff_mulVec_injective {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    A.rank = k ↔ Function.Injective A.mulVec := by
  simpa using Matrix.rank_eq_card_iff_mulVec_injective A

private lemma cols_le_rows_of_rank_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k) :
    k ≤ n := by
  simpa [hA] using Matrix.rank_le_height A

/-- Full column rank implies the columns of `A` are linearly independent. -/
theorem linearIndependent_cols_of_rank_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.rank = k) : LinearIndependent ℝ A.col := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro α β hαβ
  apply (rank_eq_iff_mulVec_injective A).mp hA
  ext i
  have := congrFun hαβ i
  simpa [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, mul_comm] using this

/-- Full column rank of an orthonormal-column matrix (`Qᵀ * Q = 1`). -/
theorem rank_eq_of_transpose_mul_self_eq_one {n k : ℕ} {Q : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : Q.rank = k := by
  rw [rank_eq_iff_mulVec_injective]
  intro x y hxy
  have h1 : (Qᵀ * Q) *ᵥ x = (Qᵀ * Q) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa [hQ] using h1

/-- The Gram matrix `Aᵀ * A` of a full-column-rank matrix is positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.rank = k) : (Aᵀ * A).PosDef := by
  have hsymm : (Aᵀ * A).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx ((rank_eq_iff_mulVec_injective A).mp hA (by simpa using h0))
  have hdot : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = ∑ i : Fin n, (A *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [hdot]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx
  exact Finset.sum_pos' (fun r _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- The Gram matrix `Aᵀ * A` of a full-column-rank matrix is a unit. -/
theorem isUnit_transpose_mul_self_of_rank_eq {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : A.rank = k) : IsUnit (Aᵀ * A) :=
  (posDef_transpose_mul_self_of_rank_eq hA).isUnit

/-- Convert a full-column-rank matrix `A : Matrix (Fin n) (Fin k) ℝ` into a canonical
`TauCeti.finiteFullRankFrame ℝ k n`. -/
noncomputable def fullRankFrameOfMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) : TauCeti.finiteFullRankFrame ℝ k n :=
  ⟨A.col, linearIndependent_cols_of_rank_eq hA⟩

/-- Column-vector evaluation of `fullRankFrameOfMatrix`. -/
@[simp] theorem coe_fullRankFrameOfMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) :
    (fullRankFrameOfMatrix A hA : Fin k → Fin n → ℝ) = A.col := (rfl)

/-- Convert a full-column-rank matrix `A : Matrix (Fin n) (Fin k) ℝ` into its Grassmannian
element in `TauCeti.finiteGrassmannian ℝ k n`. -/
noncomputable def grassmannianOfMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) : TauCeti.finiteGrassmannian ℝ k n :=
  TauCeti.finiteGrassmannian.frameSpan (fullRankFrameOfMatrix A hA)

/-- Definitional expansion of `grassmannianOfMatrix`. -/
theorem grassmannianOfMatrix_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (hA : A.rank = k) :
    grassmannianOfMatrix A hA = TauCeti.finiteGrassmannian.frameSpan (fullRankFrameOfMatrix A hA) :=
  (rfl)

/-- The underlying submodule of `grassmannianOfMatrix A hA` is `subspaceOfMatrix A`. -/
@[simp] theorem coe_grassmannianOfMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) :
    (grassmannianOfMatrix A hA : Submodule ℝ (Fin n → ℝ)) = subspaceOfMatrix A := by
  rw [grassmannianOfMatrix_def, TauCeti.finiteGrassmannian.coe_frameSpan,
    coe_fullRankFrameOfMatrix, subspaceOfMatrix_eq_span_cols]

/-- Right `GL(k)`-equivalent full-column-rank matrices represent the same point in
`TauCeti.finiteGrassmannian ℝ k n`. -/
theorem grassmannianOfMatrix_eq_of_isRightGLEquiv {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h₁ : A₁.rank = k) (h₂ : A₂.rank = k) (heq : IsRightGLEquiv A₁ A₂) :
    grassmannianOfMatrix A₁ h₁ = grassmannianOfMatrix A₂ h₂ := by
  apply Subtype.ext
  rw [coe_grassmannianOfMatrix, coe_grassmannianOfMatrix]
  exact subspaceOfMatrix_eq_of_isRightGLEquiv heq

/-- Two full-column-rank matrices represent the same Grassmannian point if and only if they
are right `GL(k)`-equivalent. -/
theorem isRightGLEquiv_iff_grassmannianOfMatrix_eq {n k : ℕ} {A₁ A₂ : Matrix (Fin n) (Fin k) ℝ}
    (h₁ : A₁.rank = k) (h₂ : A₂.rank = k) :
    IsRightGLEquiv A₁ A₂ ↔ grassmannianOfMatrix A₁ h₁ = grassmannianOfMatrix A₂ h₂ := by
  refine ⟨grassmannianOfMatrix_eq_of_isRightGLEquiv h₁ h₂, fun hgr ↦ ?_⟩
  rw [grassmannianOfMatrix_def, grassmannianOfMatrix_def,
    TauCeti.finiteGrassmannian.frameSpan_eq_frameSpan_iff] at hgr
  rcases hgr with ⟨G, hG⟩
  let H : GL (Fin k) ℝ :=
    ⟨(G⁻¹ : GL (Fin k) ℝ).1ᵀ, G.1ᵀ,
      by rw [← Matrix.transpose_mul]; simp,
      by rw [← Matrix.transpose_mul]; simp⟩
  refine ⟨H, ?_⟩
  have hA2 : A₂ = A₁ * G.1ᵀ := by
    ext r c
    have hc := congrFun (congrFun (congrArg Subtype.val hG) c) r
    simpa [TauCeti.finiteFullRankFrame.coe_smul, coe_fullRankFrameOfMatrix,
      Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hc.symm
  have hA1 : A₁ = A₂ * (G⁻¹ : GL (Fin k) ℝ).1ᵀ := by
    rw [hA2, Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp
  exact hA1

/-- Bridge between orthonormal-column matrices `Uᵀ * U = 1` and
`TauCeti.finiteGrassmannian.ofOrthonormalCols`. -/
noncomputable def orthonormalColsSubspace {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) : TauCeti.finiteGrassmannian ℝ k n :=
  TauCeti.finiteGrassmannian.ofOrthonormalCols U (by simpa using hU)

/-- Definitional expansion of `orthonormalColsSubspace`. -/
theorem orthonormalColsSubspace_def {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) :
    orthonormalColsSubspace U hU =
      TauCeti.finiteGrassmannian.ofOrthonormalCols U (by simpa using hU) := (rfl)

/-- `orthonormalColsSubspace U hU` agrees with `grassmannianOfMatrix U`. -/
@[simp] theorem orthonormalColsSubspace_eq_grassmannianOfMatrix {n k : ℕ}
    (U : Matrix (Fin n) (Fin k) ℝ) (hU : Uᵀ * U = 1) :
    orthonormalColsSubspace U hU =
      grassmannianOfMatrix U (rank_eq_of_transpose_mul_self_eq_one hU) := by
  apply Subtype.ext
  ext x
  have hx :
      x ∈ (orthonormalColsSubspace U hU : Submodule ℝ (Fin n → ℝ)) ↔
        WithLp.toLp 2 x ∈ (orthonormalColsSubspace U hU).toEuclidean :=
    (TauCeti.finiteGrassmannian.mem_toEuclidean (V := orthonormalColsSubspace U hU)
      (x := WithLp.toLp 2 x)).symm
  rw [hx, orthonormalColsSubspace_def, TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols,
    coe_grassmannianOfMatrix, subspaceOfMatrix_eq_span_cols]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hmap :
      Submodule.span ℝ (Set.range fun j : Fin k ↦ (WithLp.toLp 2 (U.col j))) =
        Submodule.map e.toLinearMap (Submodule.span ℝ (Set.range U.col)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

end Subspaces

/-! ### 2. Frobenius Norm, Projectors, Reduced QR, and Subspace Regression Losses -/

section Losses

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i j, (A i j)^2`. -/
noncomputable def frobeniusSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- Definitional expansion of `frobeniusSq`. -/
theorem frobeniusSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusSq A = ∑ i : m, ∑ j : n, (A i j) ^ 2 := (rfl)

/-- `frobeniusSq A` equals `‖A‖ ^ 2` under `Matrix.Norms.Frobenius`. -/
theorem frobeniusSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    frobeniusSq A = ‖A‖ ^ 2 := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg, frobeniusSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq_abs]

/-- `frobeniusSq A` is always nonnegative. -/
theorem frobeniusSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusSq A` equals `(Aᵀ * A).trace`. -/
theorem frobeniusSq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusSq A = (Aᵀ * A).trace := by
  rw [frobeniusSq_def, Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- `frobeniusSq A` equals `(A * Aᵀ).trace`. -/
theorem frobeniusSq_eq_trace_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusSq A = (A * Aᵀ).trace := by
  rw [frobeniusSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Orthogonal projector `P_A = A * (Aᵀ * A)⁻¹ * Aᵀ` onto the column space of `A`. -/
noncomputable def orthProjector {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Definitional expansion of `orthProjector`. -/
theorem orthProjector_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    orthProjector A = A * (Aᵀ * A)⁻¹ * Aᵀ := (rfl)

/-- Reduced QR decomposition of a tall matrix `A : Matrix (Fin n) (Fin k) ℝ`:
`Q ∈ ℝ^{n × k}` has orthonormal columns (`Qᵀ * Q = 1`), `R ∈ ℝ^{k × k}` is upper triangular
with nonzero diagonal entries, and `A = Q * R`. -/
def IsReducedQR {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ (∀ i : Fin k, R i i ≠ 0) ∧ A = Q * R

/-- Definitional expansion of `IsReducedQR`. -/
theorem isReducedQR_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    IsReducedQR A Q R ↔
      Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ (∀ i : Fin k, R i i ≠ 0) ∧ A = Q * R :=
  Iff.rfl

/-- Every tall full-column-rank matrix `A` admits a reduced QR decomposition `A = Q * R`. -/
theorem exists_isReducedQR {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} (hA : A.rank = k) :
    ∃ Q : Matrix (Fin n) (Fin k) ℝ, ∃ R : Matrix (Fin k) (Fin k) ℝ, IsReducedQR A Q R := by
  have hk : k ≤ n := cols_le_rows_of_rank_eq hA
  obtain ⟨Q_full, hQ_orth, R_rect, hR_rect, _, hA_eq⟩ :=
    Matrix.exists_orthogonal_mul_isUpperTriangularRect hk A
  let Q : Matrix (Fin n) (Fin k) ℝ := Q_full.submatrix id (Fin.castLE hk)
  let R : Matrix (Fin k) (Fin k) ℝ := R_rect.submatrix (Fin.castLE hk) id
  have hQQ : Qᵀ * Q = 1 := by
    have hfull : Q_fullᵀ * Q_full = 1 :=
      mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ_orth)
    ext i j
    have hij := congrFun (congrFun hfull (Fin.castLE hk i)) (Fin.castLE hk j)
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using hij
  have hR_ut : R.IsUpperTriangular := by
    intro i j hij
    exact hR_rect.apply (Fin.lt_def.mp hij)
  have hAR : A = Q * R := by
    ext r m
    rw [hA_eq, Matrix.mul_apply, Matrix.mul_apply]
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv
    rw [← Fintype.sum_equiv e _ (fun l ↦ Q_full r l * R_rect l m) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have hleft :
        (∑ i : Fin k, Q_full r (e (Sum.inl i)) * R_rect (e (Sum.inl i)) m) =
          ∑ i : Fin k, Q r i * R i m := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he : e (Sum.inl i) = Fin.castLE hk i := Fin.ext (by simp [e])
      simp [Q, R, he]
    have hright :
        (∑ s : Fin (n - k), Q_full r (e (Sum.inr s)) * R_rect (e (Sum.inr s)) m) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hlt : (m : ℕ) < (e (Sum.inr s) : ℕ) := by
        simp [e]
        omega
      simp [hR_rect.apply hlt]
    rw [hleft, hright, add_zero]
  have hR_rank : R.rank = k := by
    have hle : k ≤ R.rank := by
      calc k = A.rank := hA.symm
        _ = (Q * R).rank := by rw [hAR]
        _ ≤ R.rank := Matrix.rank_mul_le_right Q R
    exact le_antisymm (by simpa using Matrix.rank_le_width R) hle
  have hR_det : R.det ≠ 0 := by
    have hpos : 0 < (Rᵀ * R).det := (posDef_transpose_mul_self_of_rank_eq hR_rank).det_pos
    rw [Matrix.det_mul, Matrix.det_transpose] at hpos
    intro h0
    simp [h0] at hpos
  have hdiag : ∀ i : Fin k, R i i ≠ 0 := by
    intro i hi
    apply hR_det
    rw [Matrix.det_of_isUpperTriangular hR_ut]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  exact ⟨Q, R, hQQ, hR_ut, hdiag, hAR⟩

/-- Canonical reduced `Q` factor for a tall full-column-rank matrix `A`. -/
noncomputable def canonicalReducedQ {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) : Matrix (Fin n) (Fin k) ℝ :=
  (exists_isReducedQR hA).choose

/-- Canonical reduced `R` factor for a tall full-column-rank matrix `A`. -/
noncomputable def canonicalReducedR {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (hA : A.rank = k) : Matrix (Fin k) (Fin k) ℝ :=
  (exists_isReducedQR hA).choose_spec.choose

/-- Specification of `canonicalReducedQ` and `canonicalReducedR`. -/
theorem canonicalReducedQR_spec {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (hA : A.rank = k) :
    IsReducedQR A (canonicalReducedQ A hA) (canonicalReducedR A hA) :=
  (exists_isReducedQR hA).choose_spec.choose_spec

/-- QR-form loss function `L_1(Q_A, Q_B) = p - ‖Q_Bᵀ * Q_A‖_F^2`. -/
noncomputable def loss1OfQR {n k p : ℕ} (Q_A : Matrix (Fin n) (Fin k) ℝ)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (p : ℝ) - frobeniusSq (Q_Bᵀ * Q_A)

/-- Definitional expansion of `loss1OfQR`. -/
theorem loss1OfQR_def {n k p : ℕ} (Q_A : Matrix (Fin n) (Fin k) ℝ)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) :
    loss1OfQR Q_A Q_B = (p : ℝ) - frobeniusSq (Q_Bᵀ * Q_A) := (rfl)

/-- Projector-based loss function `L_1(A, B) = (1/2) * ‖P_B - P_A‖_F^2 - (k - p)/2`. -/
noncomputable def loss1 {n k p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusSq (orthProjector B - orthProjector A) - ((k : ℝ) - (p : ℝ)) / 2

/-- Definitional expansion of `loss1`. -/
theorem loss1_def {n k p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    loss1 A B =
      (1 / 2 : ℝ) * frobeniusSq (orthProjector B - orthProjector A) - ((k : ℝ) - (p : ℝ)) / 2 :=
  (rfl)

/-- Stochastic least-squares loss function
`L_2(A, Q_B; z) = inf_{u ∈ ℝ^k} ‖A *ᵥ u - Q_B *ᵥ z‖_2^2`. -/
noncomputable def loss2 {n k p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (Q_B : Matrix (Fin n) (Fin p) ℝ) (z : Fin p → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ u : Fin k → ℝ,
    d = ‖(WithLp.toLp 2 (A *ᵥ u - Q_B *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2}

/-- Definitional expansion of `loss2`. -/
theorem loss2_def {n k p : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (Q_B : Matrix (Fin n) (Fin p) ℝ)
    (z : Fin p → ℝ) :
    loss2 A Q_B z = sInf {d : ℝ | ∃ u : Fin k → ℝ,
      d = ‖(WithLp.toLp 2 (A *ᵥ u - Q_B *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2} := (rfl)

end Losses

/-! ### 3. Parametric Elliptic Eigenproblem Objects (Section 2.3) -/

section ParametricEigenproblem

/-- Positive multi-index `(i_1, ..., i_D) ∈ (ℕ_+)^D` indexing Dirichlet sine eigenmodes. -/
abbrev ModeIndex (D : ℕ) : Type := Fin D → ℕ+

/-- Positivity predicate for diffusion coefficients `a_1, ..., a_D > 0`. -/
def IsPosCoeffs {D : ℕ} (a : Fin D → ℝ) : Prop :=
  ∀ j : Fin D, 0 < a j

/-- Definitional expansion of `IsPosCoeffs`. -/
theorem isPosCoeffs_def {D : ℕ} (a : Fin D → ℝ) :
    IsPosCoeffs a ↔ ∀ j : Fin D, 0 < a j := Iff.rfl

/-- Dirichlet eigenfunction `φ_{i₁,...,i_D}(x) = ∏ j, sin (π * i_j * x_j)` on `[0, 1]^D`. -/
noncomputable def eigenfun (D : ℕ) (i : ModeIndex D) (x : Fin D → ℝ) : ℝ :=
  ∏ j : Fin D, Real.sin (Real.pi * (i j : ℝ) * x j)

/-- Definitional expansion of `eigenfun`. -/
theorem eigenfun_def (D : ℕ) (i : ModeIndex D) (x : Fin D → ℝ) :
    eigenfun D i x = ∏ j : Fin D, Real.sin (Real.pi * (i j : ℝ) * x j) := (rfl)

/-- Eigenvalue `λ_{i₁,...,i_D}(a) = ∑ j, a_j * (π * i_j)^2` of (7). -/
noncomputable def eigenEnergy (D : ℕ) (a : Fin D → ℝ) (i : ModeIndex D) : ℝ :=
  ∑ j : Fin D, a j * (Real.pi * (i j : ℝ)) ^ 2

/-- Definitional expansion of `eigenEnergy`. -/
theorem eigenEnergy_def (D : ℕ) (a : Fin D → ℝ) (i : ModeIndex D) :
    eigenEnergy D a i = ∑ j : Fin D, a j * (Real.pi * (i j : ℝ)) ^ 2 := (rfl)

/-- Normalized lattice energy `E(i₁,...,i_D) = ∑ j, a_j * i_j^2 = λ / π^2`. -/
def latticeEnergy (D : ℕ) (a : Fin D → ℝ) (i : ModeIndex D) : ℝ :=
  ∑ j : Fin D, a j * (i j : ℝ) ^ 2

/-- Definitional expansion of `latticeEnergy`. -/
theorem latticeEnergy_def (D : ℕ) (a : Fin D → ℝ) (i : ModeIndex D) :
    latticeEnergy D a i = ∑ j : Fin D, a j * (i j : ℝ) ^ 2 := (rfl)

/-- `eigenEnergy` equals `π^2 * latticeEnergy`. -/
theorem eigenEnergy_eq_pi_sq_mul_latticeEnergy (D : ℕ) (a : Fin D → ℝ) (i : ModeIndex D) :
    eigenEnergy D a i = Real.pi ^ 2 * latticeEnergy D a i := by
  rw [eigenEnergy_def, latticeEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Order equivalence between `eigenEnergy` and `latticeEnergy`. -/
theorem eigenEnergy_le_iff_latticeEnergy_le {D : ℕ} {a : Fin D → ℝ} {i₁ i₂ : ModeIndex D} :
    eigenEnergy D a i₁ ≤ eigenEnergy D a i₂ ↔ latticeEnergy D a i₁ ≤ latticeEnergy D a i₂ := by
  rw [eigenEnergy_eq_pi_sq_mul_latticeEnergy, eigenEnergy_eq_pi_sq_mul_latticeEnergy]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact mul_le_mul_iff_right₀ hpi

/-- Strict order equivalence between `eigenEnergy` and `latticeEnergy`. -/
theorem eigenEnergy_lt_iff_latticeEnergy_lt {D : ℕ} {a : Fin D → ℝ} {i₁ i₂ : ModeIndex D} :
    eigenEnergy D a i₁ < eigenEnergy D a i₂ ↔ latticeEnergy D a i₁ < latticeEnergy D a i₂ := by
  rw [eigenEnergy_eq_pi_sq_mul_latticeEnergy, eigenEnergy_eq_pi_sq_mul_latticeEnergy]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact mul_lt_mul_iff_right₀ hpi

/-- An ordering `σ : ℕ → ModeIndex D` is eigenvalue-valid for `a` if it is a bijection onto all
mode indices with nondecreasing eigenvalues. -/
def IsEigenOrdering (D : ℕ) (a : Fin D → ℝ) (σ : ℕ → ModeIndex D) : Prop :=
  Function.Bijective σ ∧ Monotone (fun m ↦ eigenEnergy D a (σ m))

/-- Definitional expansion of `IsEigenOrdering`. -/
theorem isEigenOrdering_def (D : ℕ) (a : Fin D → ℝ) (σ : ℕ → ModeIndex D) :
    IsEigenOrdering D a σ ↔
      Function.Bijective σ ∧ Monotone (fun m ↦ eigenEnergy D a (σ m)) :=
  Iff.rfl

/-- An ordering selector `ord : (Fin D → ℝ) → ℕ → ModeIndex D` is valid if it assigns an
eigenvalue-nondecreasing bijection to every positive coefficient vector `a`. -/
def IsValidOrderingSelector (D : ℕ) (ord : (Fin D → ℝ) → ℕ → ModeIndex D) : Prop :=
  ∀ a : Fin D → ℝ, IsPosCoeffs a → IsEigenOrdering D a (ord a)

/-- Definitional expansion of `IsValidOrderingSelector`. -/
theorem isValidOrderingSelector_def (D : ℕ) (ord : (Fin D → ℝ) → ℕ → ModeIndex D) :
    IsValidOrderingSelector D ord ↔
      ∀ a : Fin D → ℝ, IsPosCoeffs a → IsEigenOrdering D a (ord a) :=
  Iff.rfl

private lemma finite_sublevel_latticeEnergy {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (M : ℝ) : {i : ModeIndex D | latticeEnergy D a i ≤ M}.Finite := by
  have hbound : ∀ j : Fin D, ∃ B : ℕ, ∀ i : ModeIndex D,
      latticeEnergy D a i ≤ M → (i j : ℕ) ≤ B := by
    intro j
    refine ⟨Nat.floor (Real.sqrt (max M 0 / a j)) + 1, fun i hi ↦ ?_⟩
    have hterm : a j * (i j : ℝ) ^ 2 ≤ latticeEnergy D a i := by
      refine Finset.single_le_sum (f := fun r ↦ a r * (i r : ℝ) ^ 2) (fun r _ ↦ ?_)
        (Finset.mem_univ j)
      exact mul_nonneg (ha r).le (sq_nonneg _)
    have hsq : (i j : ℝ) ^ 2 ≤ max M 0 / a j := by
      rw [le_div_iff₀ (ha j)]
      calc (i j : ℝ) ^ 2 * a j = a j * (i j : ℝ) ^ 2 := mul_comm _ _
        _ ≤ M := hterm.trans hi
        _ ≤ max M 0 := le_max_left _ _
    have hreal : (i j : ℝ) ≤ Real.sqrt (max M 0 / a j) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (i j : ℕ))]
      exact Real.sqrt_le_sqrt hsq
    have hnat : ((i j : ℕ) : ℝ) < (Nat.floor (Real.sqrt (max M 0 / a j)) : ℝ) + 1 :=
      lt_of_le_of_lt hreal (Nat.lt_floor_add_one _)
    exact le_of_lt (by exact_mod_cast hnat)
  choose B hB using hbound
  let Bmax : ℕ := Finset.univ.sup B
  let embed : {i : ModeIndex D | latticeEnergy D a i ≤ M} → (Fin D → Fin (Bmax + 1)) :=
    fun i j ↦ ⟨(i.1 j : ℕ),
      Nat.lt_succ_of_le (le_trans (hB j i.1 i.2) (Finset.le_sup (Finset.mem_univ j)))⟩
  have hinj : Function.Injective embed := by
    intro x y hxy
    ext j
    have := congrArg Fin.val (congrFun hxy j)
    simpa [embed, PNat.coe_inj] using this
  have hfin : Finite {i : ModeIndex D | latticeEnergy D a i ≤ M} :=
    Finite.of_injective embed hinj
  exact Set.toFinite _

/-- For `1 ≤ D` and every `a` with positive entries, there exists an eigenvalue-valid ordering
`σ : ℕ → ModeIndex D`. -/
theorem exists_isEigenOrdering {D : ℕ} (hD : 1 ≤ D) {a : Fin D → ℝ} (ha : IsPosCoeffs a) :
    ∃ σ : ℕ → ModeIndex D, IsEigenOrdering D a σ := by
  let r : ModeIndex D → ModeIndex D → Prop := fun x y ↦
    latticeEnergy D a x < latticeEnergy D a y ∨
      (latticeEnergy D a x = latticeEnergy D a y ∧ toLex x < toLex y)
  have hr_irrefl : ∀ x, ¬ r x x := by
    intro x h
    rcases h with hlt | ⟨_, hlex⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl (toLex x) hlex
  have hr_trans : ∀ x y z, r x y → r y z → r x z := by
    intro x y z hxy hyz
    rcases hxy with h1 | ⟨e1, l1⟩ <;> rcases hyz with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, lt_trans l1 l2⟩
  have hr_total : ∀ x y, x ≠ y → r x y ∨ r y x := by
    intro x y hne
    rcases lt_trichotomy (latticeEnergy D a x) (latticeEnergy D a y) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy (toLex x) (toLex y) with hl | he | hg
      · exact Or.inl (Or.inr ⟨heq, hl⟩)
      · exact (hne (toLex.injective he)).elim
      · exact Or.inr (Or.inr ⟨heq.symm, hg⟩)
    · exact Or.inr (Or.inl hgt)
  have hfin_pred : ∀ y : ModeIndex D, {x : ModeIndex D | r x y}.Finite := by
    intro y
    refine (finite_sublevel_latticeEnergy ha (latticeEnergy D a y)).subset fun x hx ↦ ?_
    rcases hx with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hr_wf : WellFounded r := by
    refine WellFounded.intro fun x ↦ ?_
    have hrec : ∀ n : ℕ, ∀ x : ModeIndex D, {z | r z x}.ncard ≤ n → Acc r x := by
      intro n
      induction n with
      | zero =>
        intro x hx
        refine Acc.intro x fun z hzx ↦ ?_
        have hpos : 0 < {w | r w x}.ncard :=
          (Set.ncard_pos (hfin_pred x)).mpr ⟨z, hzx⟩
        omega
      | succ n ih =>
        intro x hx
        refine Acc.intro x fun z hzx ↦ ih z ?_
        have hsub : {w | r w z} ⊂ {w | r w x} := by
          refine ⟨fun w hw ↦ hr_trans w z x hw hzx, fun hsub' ↦ ?_⟩
          exact hr_irrefl z (hsub' hzx)
        have hlt_card : {w | r w z}.ncard < {w | r w x}.ncard :=
          Set.ncard_lt_ncard hsub (hfin_pred x)
        omega
    exact hrec {z | r z x}.ncard x le_rfl
  let rank : ModeIndex D → ℕ := fun x ↦ {z : ModeIndex D | r z x}.ncard
  have hrank_strictMono : ∀ x y, r x y → rank x < rank y := fun x y hxy ↦
    Set.ncard_lt_ncard ⟨fun z hz ↦ hr_trans z x y hz hxy, fun hsub ↦ hr_irrefl x (hsub hxy)⟩
      (hfin_pred y)
  have hrank_inj : Function.Injective rank := by
    intro x y heq
    by_contra hne
    rcases hr_total x y hne with hxy | hyx
    · exact absurd heq (ne_of_lt (hrank_strictMono x y hxy))
    · exact absurd heq.symm (ne_of_lt (hrank_strictMono y x hyx))
  have hinf : Infinite (ModeIndex D) := by
    let j0 : Fin D := ⟨0, by omega⟩
    refine Infinite.of_injective
      (fun n : ℕ ↦ fun j ↦ if j = j0 then ⟨n + 1, Nat.succ_pos n⟩ else 1) ?_
    intro m n hmn
    have h1 : m + 1 = n + 1 := by
      have := congrArg PNat.val (congrFun hmn j0)
      simpa using this
    omega
  have hrank_surj : Function.Surjective rank := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let U : Set (ModeIndex D) := {x : ModeIndex D | rank x < n}
      have hU_fin : U.Finite := by
        have hsub : U ⊆ (Finset.range n).image (fun m ↦ if h : m < n then (ih m h).choose else
            fun _ ↦ 1) := by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
          refine ⟨rank x, hx, ?_⟩
          split_ifs with hcond
          · exact hrank_inj (ih (rank x) hx).choose_spec
          · exact absurd hx hcond
        exact (Finset.finite_toSet _).subset hsub
      have hne : Uᶜ.Nonempty := hU_fin.infinite_compl.nonempty
      let y : ModeIndex D := hr_wf.min Uᶜ hne
      have hy_not : y ∉ U := hr_wf.min_mem Uᶜ hne
      have hsub_pred : {z : ModeIndex D | r z y} ⊆ U := by
        intro z hz
        by_contra hzU
        exact hr_wf.not_lt_min Uᶜ hzU hz
      have hcard_U : U.ncard ≤ n := by
        let S : Finset (ModeIndex D) :=
          (Finset.range n).image (fun m ↦ if h : m < n then (ih m h).choose else fun _ ↦ 1)
        have hsub' : U ⊆ (S : Set (ModeIndex D)) := by
          intro x hx
          simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
          refine ⟨rank x, hx, ?_⟩
          split_ifs with hcond
          · exact hrank_inj (ih (rank x) hx).choose_spec
          · exact absurd hx hcond
        calc U.ncard ≤ (S : Set (ModeIndex D)).ncard := Set.ncard_le_ncard hsub' S.finite_toSet
          _ = S.card := Set.ncard_coe_finset S
          _ ≤ (Finset.range n).card := Finset.card_image_le
          _ = n := Finset.card_range n
      have hrank_le : rank y ≤ n :=
        (Set.ncard_le_ncard hsub_pred hU_fin).trans hcard_U
      have hrank_ge : ¬ (rank y < n) := hy_not
      exact ⟨y, by omega⟩
  let σ : ℕ → ModeIndex D := Function.surjInv hrank_surj
  have hσ_right : Function.RightInverse σ rank := Function.rightInverse_surjInv hrank_surj
  have hσ_bij : Function.Bijective σ :=
    ⟨hσ_right.injective, fun x ↦ ⟨rank x, hrank_inj (hσ_right (rank x))⟩⟩
  refine ⟨σ, hσ_bij, fun m n hmn ↦ ?_⟩
  rw [eigenEnergy_le_iff_latticeEnergy_le]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    rw [not_le] at hgt
    have hrnm : r (σ n) (σ m) := Or.inl hgt
    have hlt_rank : rank (σ n) < rank (σ m) := hrank_strictMono _ _ hrnm
    rw [hσ_right n, hσ_right m] at hlt_rank
    omega

/-- Canonical eigenvalue-nondecreasing ordering for `1 ≤ D` and `IsPosCoeffs a`. -/
noncomputable def canonicalEigenOrder (D : ℕ) (hD : 1 ≤ D) (a : Fin D → ℝ) : ℕ → ModeIndex D :=
  by classical
     exact if ha : IsPosCoeffs a then (exists_isEigenOrdering hD ha).choose else fun _ _ ↦ 1

/-- `canonicalEigenOrder D hD` is a valid ordering selector. -/
theorem isValidOrderingSelector_canonicalEigenOrder (D : ℕ) (hD : 1 ≤ D) :
    IsValidOrderingSelector D (canonicalEigenOrder D hD) := by
  intro a ha
  classical
  dsimp only [canonicalEigenOrder]
  split_ifs
  exact (exists_isEigenOrdering hD ha).choose_spec

/-- Explicit finset of mode indices `i : ModeIndex D` satisfying `∏ j, i_j ≤ k`. -/
def eligibleModes (k D : ℕ) : Finset (ModeIndex D) :=
  let S : Finset ℕ+ :=
    (Finset.Icc 1 k).attach.image fun x ↦ (⟨x.1, (Finset.mem_Icc.mp x.2).1⟩ : ℕ+)
  (Fintype.piFinset fun _ : Fin D ↦ S).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) ≤ k

/-- Definitional characterization of `eligibleModes`. -/
@[simp] theorem mem_eligibleModes_iff {k D : ℕ} {i : ModeIndex D} :
    i ∈ eligibleModes k D ↔ (∏ j : Fin D, (i j : ℕ)) ≤ k := by
  rw [eligibleModes, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, hprod⟩
    exact hprod
  · intro hprod
    refine ⟨fun j ↦ Finset.mem_image.mpr ⟨⟨(i j : ℕ), Finset.mem_Icc.mpr ⟨(i j).pos, ?_⟩⟩,
      Finset.mem_attach _ _, PNat.coe_inj.mp rfl⟩, hprod⟩
    have hj : (i j : ℕ) ≤ ∏ r : Fin D, (i r : ℕ) :=
      Nat.le_of_dvd (Finset.prod_pos fun r _ ↦ (i r).pos)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    exact hj.trans hprod

/-- Piltz divisor sum `D_D(k) = #{(i_1, ..., i_D) ∈ (ℕ_+)^D | ∏ j, i_j ≤ k}`. -/
def divisorSum (D k : ℕ) : ℕ :=
  (eligibleModes k D).card

/-- Definitional expansion of `divisorSum`. -/
theorem divisorSum_def (D k : ℕ) : divisorSum D k = (eligibleModes k D).card := (rfl)

/-- The `k`-th eigenvector `F_k(a) = φ_{ord(a)(k - 1)}` (`1 ≤ k`). -/
noncomputable def eigenvectorAt {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D)
    (k : ℕ) (a : Fin D → ℝ) : (Fin D → ℝ) → ℝ :=
  eigenfun D (ord a (k - 1))

/-- Definitional expansion of `eigenvectorAt`. -/
theorem eigenvectorAt_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D)
    (k : ℕ) (a : Fin D → ℝ) :
    eigenvectorAt ord k a = eigenfun D (ord a (k - 1)) := (rfl)

/-- The top-`k` eigenspace `V_k(a) = span {φ_{ord(a)(m)} | m < k}`. -/
noncomputable def eigenspaceUpTo {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D)
    (k : ℕ) (a : Fin D → ℝ) : Submodule ℝ ((Fin D → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.image (eigenfun D) (Set.image (ord a) {m : ℕ | m < k}))

/-- Definitional expansion of `eigenspaceUpTo`. -/
theorem eigenspaceUpTo_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D)
    (k : ℕ) (a : Fin D → ℝ) :
    eigenspaceUpTo ord k a =
      Submodule.span ℝ (Set.image (eigenfun D) (Set.image (ord a) {m : ℕ | m < k})) := (rfl)

/-- Set `S_{F_k}` of distinct `k`-th eigenvectors achieved across positive coefficients `a`. -/
def setFk {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) : Set ((Fin D → ℝ) → ℝ) :=
  {φ | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ φ = eigenvectorAt ord k a}

/-- Set `S_{G_k}` of distinct `k`-dimensional eigenspaces achieved across positive `a`. -/
def setGk {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    Set (Submodule ℝ ((Fin D → ℝ) → ℝ)) :=
  {V | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ V = eigenspaceUpTo ord k a}

/-- Definitional expansion of `setFk`. -/
theorem setFk_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    setFk ord k = {φ | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ φ = eigenvectorAt ord k a} := (rfl)

/-- Definitional expansion of `setGk`. -/
theorem setGk_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    setGk ord k = {V | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ V = eigenspaceUpTo ord k a} := (rfl)

/-- Number `#_F(k, D)` of distinct `k`-th eigenvectors. -/
noncomputable def countFk {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) : ℕ :=
  (setFk ord k).ncard

/-- Number `#_G(k, D)` of distinct top-`k` eigenspaces. -/
noncomputable def countGk {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) : ℕ :=
  (setGk ord k).ncard

/-- Definitional expansion of `countFk`. -/
theorem countFk_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    countFk ord k = (setFk ord k).ncard := (rfl)

/-- Definitional expansion of `countGk`. -/
theorem countGk_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (k : ℕ) :
    countGk ord k = (setGk ord k).ncard := (rfl)

/-- Mode indices occurring in position `< l` for at least one positive coefficient vector `a`. -/
def unionBasisModes {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (l : ℕ) : Set (ModeIndex D) :=
  {i : ModeIndex D | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ ∃ m < l, ord a m = i}

/-- Definitional expansion of `unionBasisModes`. -/
theorem unionBasisModes_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (l : ℕ) :
    unionBasisModes ord l =
      {i : ModeIndex D | ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ ∃ m < l, ord a m = i} := (rfl)

/-- Subspace `W_l` generated by the union of `V_l(a)` over all positive `a`. -/
noncomputable def unionSubspaceW {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (l : ℕ) :
    Submodule ℝ ((Fin D → ℝ) → ℝ) :=
  ⨆ a : {a : Fin D → ℝ // IsPosCoeffs a}, eigenspaceUpTo ord l a.1

/-- Definitional expansion of `unionSubspaceW`. -/
theorem unionSubspaceW_def {D : ℕ} (ord : (Fin D → ℝ) → ℕ → ModeIndex D) (l : ℕ) :
    unionSubspaceW ord l =
      ⨆ a : {a : Fin D → ℝ // IsPosCoeffs a}, eigenspaceUpTo ord l a.1 := (rfl)

end ParametricEigenproblem

end Papers.arxiv_2509_23249
