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

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Data.Fintype.Prod

/-!
# Rank Distances, Matrix Codes, and Extended Block Codes

This module formalizes the foundational metric, duality, hull, and row-flattening constructions
from Section 2.1, Section 2.2, Section 2.4, and Section 4 of Duy Ho and Trygve Johnsen,
*On the hull-variation problem of equivalent vector rank-metric codes* (`arXiv:2505.08506v2`):

1. **Rank weights and rank distances**: the vector rank weight `vectorRankWeight F u` and rank
   distance `vectorRankDist F u v` on `Fin n → L` over a field extension `L / F`, together with
   the matrix rank weight `matrixRankWeight M` and matrix rank distance `matrixRankDist M N` on
   `Matrix (Fin n) (Fin m) F`.
2. **Matrix codes and trace duality**: for a matrix code `D ≤ Matrix (Fin n) (Fin m) F`, the trace
   inner product `matrixTraceInner M N = (M * Nᵀ).trace`, trace-dual matrix code `matrixDual D`,
   matrix hull `matrixHull D = D ⊓ matrixDual D`, hull dimension `matrixHullDim D`, and matrix LCD
   predicate `IsMatrixLCD D`.
3. **Extended row vectors and extended block codes**: the row-major vectorization linear
   equivalence `extendedRowEquiv : Matrix (Fin n) (Fin m) F ≃ₗ[F] (Fin (n * m) → F)` (`\rho`) and
   the extended block code `extendedBlockCode D = D.map extendedRowEquiv`, satisfying Equation (1)
   (`extendedBlockCode_matrixDual`) and intersection preservation
   (`extendedBlockCode_inf`).
4. **Gram-rank hull formula**: the dimension identity `hullDim_eq_sub_rank_mul_transpose`
expressing `\dim(H(C)) = k - \mathrm{rank}(G G^\top)` for any full-row-rank
   generator matrix `G` of a linear code `C`.

## Main declarations

* `vectorRankWeight`, `vectorRankDist`, `matrixRankWeight`, `matrixRankDist`: vector and matrix
  rank weights and distances.
* `matrixTraceInner`, `matrixDual`, `matrixHull`, `matrixHullDim`, `IsMatrixLCD`: trace inner
  product, dual, hull, hull dimension, and LCD predicate for matrix codes.
* `extendedRowEquiv`, `extendedBlockCode`, `extendedBlockCode_matrixDual`,
  `extendedBlockCode_inf`, `extendedBlockCode_matrixHull`, `hullDim_extendedBlockCode`,
  `isLCD_extendedBlockCode_iff`: extended row flattening, Equation (1), and
  `\label{hulltransferblock}`.
* `hullDim_eq_sub_rank_mul_transpose`: Gram-rank hull dimension formula.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 2.1, 2.4 (`vectorRankDist`, `matrixRankDist`, `matrixTraceInner`, `matrixDual`,
    `matrixHull`, `IsMatrixLCD`).
  * Equation (1) (`\label{rhocom}`, lines 224–226): `extendedBlockCode_matrixDual`.
  * Lemma 2.4 (`\label{rankhull}`, lines 337–339): `hullDim_eq_sub_rank_mul_transpose`.
  * Lemma 4.2 (`\label{hulltransferblock}`, lines 1001–1002): `extendedBlockCode_inf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

/-! ### 1. Rank weights and rank distances on vectors and matrices -/

section VectorRankDistance

/-- The `F`-rank weight of a vector `u : Fin n → L`, defined as the `F`-dimension of the `F`-span
of its coordinates `\langle u_1, \dots, u_n \rangle_F`. -/
def vectorRankWeight (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (u : Fin n → L) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range u))

/-- The rank distance `d_R(u, v) = \dim_F \langle u_1 - v_1, \dots, u_n - v_n \rangle_F` between
two vectors `u, v : Fin n → L`. -/
def vectorRankDist (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] {n : ℕ}
    (u v : Fin n → L) : ℕ :=
  vectorRankWeight F (u - v)

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}

/-- Definitional unfolding of `vectorRankWeight`. -/
theorem vectorRankWeight_def (u : Fin n → L) :
    vectorRankWeight F u = Module.finrank F (Submodule.span F (Set.range u)) := by
  rfl

@[simp]
theorem vectorRankWeight_zero : vectorRankWeight F (0 : Fin n → L) = 0 := by
  rw [vectorRankWeight_def]
  have hsub : Submodule.span F (Set.range (0 : Fin n → L)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  rw [hsub, finrank_bot]

/-- A vector has zero `F`-rank weight if and only if it is the zero vector. -/
@[simp]
theorem vectorRankWeight_eq_zero_iff {u : Fin n → L} :
    vectorRankWeight F u = 0 ↔ u = 0 := by
  have : Module.Finite F (Submodule.span F (Set.range u)) :=
    Module.Finite.span_of_finite F (Set.finite_range u)
  rw [vectorRankWeight_def, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h
    ext i
    exact h (u i) ⟨i, rfl⟩
  · rintro rfl _ ⟨i, rfl⟩
    rfl

@[simp]
theorem vectorRankWeight_neg (u : Fin n → L) :
    vectorRankWeight F (-u) = vectorRankWeight F u := by
  rw [vectorRankWeight_def, vectorRankWeight_def]
  have hspan : Submodule.span F (Set.range (-u)) = Submodule.span F (Set.range u) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · change -(u i) ∈ Submodule.span F (Set.range u)
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · have hmem : (-u) i ∈ Submodule.span F (Set.range (-u)) :=
        Submodule.subset_span ⟨i, rfl⟩
      simpa using Submodule.neg_mem _ hmem
  rw [hspan]

/-- Definitional unfolding of `vectorRankDist`. -/
theorem vectorRankDist_def (u v : Fin n → L) :
    vectorRankDist F u v = vectorRankWeight F (u - v) := by
  rfl

@[simp]
theorem vectorRankDist_self (u : Fin n → L) : vectorRankDist F u u = 0 := by
  rw [vectorRankDist_def, sub_self, vectorRankWeight_zero]

/-- Two vectors have rank distance `0` if and only if they are equal. -/
@[simp]
theorem vectorRankDist_eq_zero_iff {u v : Fin n → L} :
    vectorRankDist F u v = 0 ↔ u = v := by
  rw [vectorRankDist_def, vectorRankWeight_eq_zero_iff, sub_eq_zero]

/-- Symmetry of the vector rank distance. -/
theorem vectorRankDist_comm (u v : Fin n → L) :
    vectorRankDist F u v = vectorRankDist F v u := by
  rw [vectorRankDist_def, vectorRankDist_def, ← neg_sub, vectorRankWeight_neg]

end VectorRankDistance

section RankDistance

variable {F : Type*} [Field F] {n m : ℕ}

/-- The rank weight `\mathrm{wt}_R(M) = \mathrm{rank}(M)` of an `n \times m` matrix over `F`. -/
def matrixRankWeight (M : Matrix (Fin n) (Fin m) F) : ℕ :=
  M.rank

/-- Definitional unfolding of `matrixRankWeight`. -/
theorem matrixRankWeight_def (M : Matrix (Fin n) (Fin m) F) :
    matrixRankWeight M = M.rank := by
  rfl

@[simp]
theorem matrixRankWeight_zero : matrixRankWeight (0 : Matrix (Fin n) (Fin m) F) = 0 := by
  simp [matrixRankWeight_def]

/-- A matrix over a field has rank weight `0` if and only if it is `0`. -/
@[simp]
theorem matrixRankWeight_eq_zero_iff {M : Matrix (Fin n) (Fin m) F} :
    matrixRankWeight M = 0 ↔ M = 0 := by
  rw [matrixRankWeight_def, ← Matrix.finrank_generatedBy, Submodule.finrank_eq_zero,
    Matrix.generatedBy_eq_span_rows, Submodule.span_eq_bot]
  constructor
  · intro h
    ext i j
    exact congrFun (h (M.row i) ⟨i, rfl⟩) j
  · rintro rfl _ ⟨i, rfl⟩
    rfl

/-- The rank distance `d_R(M, N) = \mathrm{rank}(M - N)` between two `n \times m` matrices. -/
def matrixRankDist (M N : Matrix (Fin n) (Fin m) F) : ℕ :=
  (M - N).rank

/-- Definitional unfolding of `matrixRankDist`. -/
theorem matrixRankDist_def (M N : Matrix (Fin n) (Fin m) F) :
    matrixRankDist M N = (M - N).rank := by
  rfl

@[simp]
theorem matrixRankDist_self (M : Matrix (Fin n) (Fin m) F) : matrixRankDist M M = 0 := by
  simp [matrixRankDist_def]

/-- Two matrices over a field have rank distance `0` if and only if they are equal. -/
@[simp]
theorem matrixRankDist_eq_zero_iff {M N : Matrix (Fin n) (Fin m) F} :
    matrixRankDist M N = 0 ↔ M = N := by
  rw [matrixRankDist_def, ← matrixRankWeight_def, matrixRankWeight_eq_zero_iff, sub_eq_zero]

/-- Symmetry of the matrix rank distance. -/
theorem matrixRankDist_comm (M N : Matrix (Fin n) (Fin m) F) :
    matrixRankDist M N = matrixRankDist N M := by
  rw [matrixRankDist_def, matrixRankDist_def, ← neg_sub]
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors (N - M)
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero (α := F))))

end RankDistance

/-! ### 2. Matrix codes, trace inner product, and matrix hull -/

section MatrixCodes

variable {F : Type*} [Field F] {n m : ℕ}

/-- The trace inner product `\langle M, N \rangle = \mathrm{Tr}(M N^\top)` on `n \times m` matrices
over a field `F`. -/
def matrixTraceInner (M N : Matrix (Fin n) (Fin m) F) : F :=
  (M * Nᵀ).trace

/-- Definitional unfolding of `matrixTraceInner`. -/
theorem matrixTraceInner_def (M N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M N = (M * Nᵀ).trace := by
  rfl

/-- Explicit expansion of `matrixTraceInner` as a double sum of entrywise products. -/
theorem matrixTraceInner_eq_sum (M N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M N = ∑ i : Fin n, ∑ j : Fin m, M i j * N i j := by
  simp [matrixTraceInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Symmetry of the matrix trace inner product. -/
theorem matrixTraceInner_comm (M N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M N = matrixTraceInner N M := by
  rw [matrixTraceInner_eq_sum, matrixTraceInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
theorem matrixTraceInner_add_left (M₁ M₂ N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner (M₁ + M₂) N = matrixTraceInner M₁ N + matrixTraceInner M₂ N := by
  simp [matrixTraceInner, Matrix.add_mul, Matrix.trace_add]

@[simp]
theorem matrixTraceInner_add_right (M N₁ N₂ : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M (N₁ + N₂) = matrixTraceInner M N₁ + matrixTraceInner M N₂ := by
  rw [matrixTraceInner_comm, matrixTraceInner_add_left, matrixTraceInner_comm N₁,
    matrixTraceInner_comm N₂]

@[simp]
theorem matrixTraceInner_smul_left (c : F) (M N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner (c • M) N = c * matrixTraceInner M N := by
  simp [matrixTraceInner, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

@[simp]
theorem matrixTraceInner_smul_right (c : F) (M N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M (c • N) = c * matrixTraceInner M N := by
  rw [matrixTraceInner_comm, matrixTraceInner_smul_left, matrixTraceInner_comm]

@[simp]
theorem matrixTraceInner_zero_left (N : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner 0 N = 0 := by
  simp [matrixTraceInner]

@[simp]
theorem matrixTraceInner_zero_right (M : Matrix (Fin n) (Fin m) F) :
    matrixTraceInner M 0 = 0 := by
  simp [matrixTraceInner]

/-- The trace-dual matrix code `D^\perp` of a matrix code
`D \le \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,F`. -/
def matrixDual (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    Submodule F (Matrix (Fin n) (Fin m) F) where
  carrier := {N | ∀ M ∈ D, matrixTraceInner M N = 0}
  zero_mem' M _ := matrixTraceInner_zero_right M
  add_mem' {N₁ N₂} h₁ h₂ M hM := by
    rw [matrixTraceInner_add_right, h₁ M hM, h₂ M hM, add_zero]
  smul_mem' c {N} hN M hM := by
    rw [matrixTraceInner_smul_right, hN M hM, mul_zero]

@[simp, grind =]
theorem mem_matrixDual {D : Submodule F (Matrix (Fin n) (Fin m) F)}
    {N : Matrix (Fin n) (Fin m) F} :
    N ∈ matrixDual D ↔ ∀ M ∈ D, matrixTraceInner M N = 0 := by
  rfl

/-- The Euclidean hull `H(D) = D \cap D^\perp` of a matrix code `D`. -/
def matrixHull (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    Submodule F (Matrix (Fin n) (Fin m) F) :=
  D ⊓ matrixDual D

/-- Definitional unfolding of `matrixHull`. -/
theorem matrixHull_def (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    matrixHull D = D ⊓ matrixDual D := by
  rfl

@[simp, grind =]
theorem mem_matrixHull {D : Submodule F (Matrix (Fin n) (Fin m) F)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ matrixHull D ↔ M ∈ D ∧ M ∈ matrixDual D := by
  rfl

/-- The `F`-dimension of the Euclidean hull of a matrix code `D`. -/
def matrixHullDim (D : Submodule F (Matrix (Fin n) (Fin m) F)) : ℕ :=
  Module.finrank F (matrixHull D)

/-- Definitional unfolding of `matrixHullDim`. -/
theorem matrixHullDim_def (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    matrixHullDim D = Module.finrank F (matrixHull D) := by
  rfl

/-- A matrix code `D` is linear complementary dual (LCD) when `D \cap D^\perp = \{0\}`. -/
def IsMatrixLCD (D : Submodule F (Matrix (Fin n) (Fin m) F)) : Prop :=
  matrixHull D = ⊥

/-- Definitional unfolding of `IsMatrixLCD`. -/
theorem isMatrixLCD_def {D : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsMatrixLCD D ↔ matrixHull D = ⊥ := by
  rfl

@[simp, grind =]
theorem isMatrixLCD_iff_matrixHull_eq_bot {D : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsMatrixLCD D ↔ matrixHull D = ⊥ := by
  rfl

/-- A matrix code over a field is LCD if and only if its hull dimension is `0`. -/
theorem isMatrixLCD_iff_matrixHullDim_eq_zero (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    IsMatrixLCD D ↔ matrixHullDim D = 0 := by
  rw [isMatrixLCD_iff_matrixHull_eq_bot, matrixHullDim_def, Submodule.finrank_eq_zero]

end MatrixCodes

/-! ### 3. Extended row vectors and extended block codes -/

section ExtendedBlockCodes

variable {F : Type*} [Field F] {n m : ℕ}

/-- The row-major extended row vector (vectorization / flattening) equivalence
`\rho : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,F \simeqₗ[F]
(\mathrm{Fin}\,(n \cdot m) \to F)` sending `[x_{ij}]` to
`(x_{11}, \dots, x_{1m}, \dots, x_{n1}, \dots, x_{nm})`. -/
def extendedRowEquiv : Matrix (Fin n) (Fin m) F ≃ₗ[F] (Fin (n * m) → F) where
  toFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv X := by
    ext i j
    simp
  right_inv v := by
    ext k
    simpa using congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem extendedRowEquiv_apply_finProdFinEquiv (X : Matrix (Fin n) (Fin m) F)
    (i : Fin n) (j : Fin m) :
    extendedRowEquiv X (finProdFinEquiv (i, j)) = X i j := by
  change X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
  rw [finProdFinEquiv.symm_apply_apply]

@[simp, grind =]
theorem extendedRowEquiv_symm_apply (v : Fin (n * m) → F) (i : Fin n) (j : Fin m) :
    extendedRowEquiv.symm v i j = v (finProdFinEquiv (i, j)) := by
  rfl

/-- The extended row flattening `\rho` intertwines the matrix trace inner product with the
standard Euclidean dot product on `F^{nm}`. -/
theorem extendedRowEquiv_dotProduct_extendedRowEquiv (X Y : Matrix (Fin n) (Fin m) F) :
    (extendedRowEquiv X) ⬝ᵥ (extendedRowEquiv Y) = matrixTraceInner X Y := by
  rw [dotProduct, matrixTraceInner_eq_sum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The extended block code `\rho(D) \le (\mathrm{Fin}\,(n \cdot m) \to F)` associated with a
matrix code `D \le \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,F`. -/
def extendedBlockCode (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    TauCeti.LinearCode F (Fin (n * m)) :=
  D.map extendedRowEquiv.toLinearMap

/-- Definitional unfolding of `extendedBlockCode`. -/
theorem extendedBlockCode_def (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    extendedBlockCode D = D.map extendedRowEquiv.toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_extendedBlockCode {D : Submodule F (Matrix (Fin n) (Fin m) F)}
    {v : Fin (n * m) → F} :
    v ∈ extendedBlockCode D ↔ extendedRowEquiv.symm v ∈ D := by
  rw [extendedBlockCode, Submodule.mem_map_equiv]

/-- `extendedBlockCode` preserves `F`-dimension. -/
@[simp]
theorem finrank_extendedBlockCode (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    Module.finrank F (extendedBlockCode D) = Module.finrank F D :=
  LinearEquiv.finrank_map_eq extendedRowEquiv D

/-- `extendedBlockCode` is injective on matrix codes. -/
theorem extendedBlockCode_injective :
    Function.Injective (extendedBlockCode (F := F) (n := n) (m := m)) :=
  Submodule.map_injective_of_injective extendedRowEquiv.injective

/-- **Equation (1)**: the extended block code of the dual matrix code equals
the Euclidean dual of the extended block code, `\rho(D^\perp) = \rho(D)^\perp`. -/
theorem extendedBlockCode_matrixDual (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    extendedBlockCode (matrixDual D) = (extendedBlockCode D).euclideanDual := by
  ext v
  rw [mem_extendedBlockCode, mem_matrixDual, Submodule.mem_euclideanDual]
  constructor
  · intro hv w hw
    obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hw
    have hdot := extendedRowEquiv_dotProduct_extendedRowEquiv X (extendedRowEquiv.symm v)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hdot ⊢
    rw [hdot, hv X hX]
  · intro hv X hX
    have hdot := extendedRowEquiv_dotProduct_extendedRowEquiv X (extendedRowEquiv.symm v)
    simp only [LinearEquiv.apply_symm_apply] at hdot
    rw [← hdot]
    exact hv (extendedRowEquiv X) (Submodule.mem_map_of_mem hX)

/-- Double dual of a matrix code equals the original matrix code over a field. -/
@[simp]
theorem matrixDual_matrixDual (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    matrixDual (matrixDual D) = D := by
  apply extendedBlockCode_injective
  rw [extendedBlockCode_matrixDual, extendedBlockCode_matrixDual,
    Submodule.euclideanDual_euclideanDual]

/-- Dimension identity `\dim_F(D) + \dim_F(D^\perp) = n m` for matrix codes over a field. -/
theorem finrank_add_finrank_matrixDual (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    Module.finrank F D + Module.finrank F (matrixDual D) = n * m := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (extendedBlockCode D)
  rw [← extendedBlockCode_matrixDual, finrank_extendedBlockCode, finrank_extendedBlockCode,
    Fintype.card_fin] at hsum
  exact hsum

/-- **Flattening preserves intersections**: for any two matrix codes
`D, D' \le \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,F`,
`\rho(D \cap D') = \rho(D) \cap \rho(D')`. -/
theorem extendedBlockCode_inf (D D' : Submodule F (Matrix (Fin n) (Fin m) F)) :
    extendedBlockCode (D ⊓ D') = extendedBlockCode D ⊓ extendedBlockCode D' :=
  Submodule.map_inf extendedRowEquiv.toLinearMap extendedRowEquiv.injective

/-- Extended row flattening carries the matrix hull to the Euclidean hull:
`\rho(H(D)) = H(\rho(D))`. -/
theorem extendedBlockCode_matrixHull (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    extendedBlockCode (matrixHull D) = (extendedBlockCode D).euclideanHull := by
  rw [matrixHull_def, extendedBlockCode_inf, extendedBlockCode_matrixDual,
    Submodule.euclideanHull_def]

/-- The hull dimension of `\rho(D)` equals the matrix hull dimension of `D`. -/
@[simp]
theorem hullDim_extendedBlockCode (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (extendedBlockCode D).hullDim = matrixHullDim D := by
  rw [Submodule.hullDim_def, ← extendedBlockCode_matrixHull, finrank_extendedBlockCode,
    matrixHullDim_def]

/-- `\rho(D)` is an LCD block code if and only if `D` is an LCD matrix code. -/
@[simp]
theorem isLCD_extendedBlockCode_iff (D : Submodule F (Matrix (Fin n) (Fin m) F)) :
    (extendedBlockCode D).IsLCD ↔ IsMatrixLCD D := by
  rw [Submodule.isLCD_iff_hullDim_eq_zero, hullDim_extendedBlockCode,
    isMatrixLCD_iff_matrixHullDim_eq_zero]

end ExtendedBlockCodes

/-! ### 4. Gram-rank hull dimension formula -/

section RankHull

variable {L : Type*} [Field L] {n : ℕ}

/-- **Gram-rank hull dimension formula**: for any full-row-rank generator
matrix `G : Matrix κ (Fin n) L` of `C`, `\dim(H(C)) = |\kappa| - \mathrm{rank}(G G^\top)`. -/
theorem hullDim_eq_sub_rank_mul_transpose {κ : Type*} [Fintype κ]
    {C : TauCeti.LinearCode L (Fin n)} {G : Matrix κ (Fin n) L}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent L G.row) :
    C.hullDim = Fintype.card κ - (G * Gᵀ).rank := by
  have h := Matrix.rank_mul_transpose_add_hullDim_generatedBy hli
  rw [(TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG] at h
  omega

end RankHull

end Papers.arxiv_2505_08506
