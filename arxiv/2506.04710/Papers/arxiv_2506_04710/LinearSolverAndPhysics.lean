module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2506_04710.EFIE
public import Papers.arxiv_2506_04710.SubdomainPartition
public import Papers.arxiv_2506_04710.ArrayGeometry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur Complement Linear Solver, Far-Field Radiation, Surface Currents, and Multiport Parameters

This module formalizes under standard Lean axioms the block Schur complement solver, far-field
radiation integral and nine-component tensor contraction, subdomain surface-current reconstruction,
multiport admittance/impedance/scattering parameters, total active reflection coefficient (TARC),
and two-level block-Toeplitz dual-array coupling from Sections II.D–II.F and III.A–III.C of
Åkerstedt, Hultin, and Jonsson (arXiv:2506.04710v1):

1. **Block Schur complement solver**: port excitation matrix `portExcitationMatrix`, Schur
   complement `admSchurComplement`, forward solver identities `schur_block_solve` and
   `schur_block_mulVec`, and uniqueness theorems `schur_block_solve_unique` and
   `schur_block_mulVec_unique`.
2. **Far-field radiation integral and tensor contraction**: complex 3-vector embedding `toC3` and
   cross product `cross3`, BAC-CAB orthogonality reduction `dotProduct_cross3_cross3_of_ortho`,
   spatial Fourier transform `radiationIntegral`, repaired scattered far field `scatteredFarField`,
   far-field amplitude `farFieldVector`, polarization component `farFieldPolarization`
   (`scatteredFarField_eq_farFieldVector`, `farFieldPolarization_eq`), single-basis tensor
   `basisFarFieldTensor` (`basisFarFieldTensor_translate`), and nine-component tensor contraction
   `farFieldPolarization_tensorContraction`.
3. **Surface current visualization and shared-triangle sum**: `globalSurfaceCurrent`,
   `partSurfaceCurrent`, `partSurfaceCurrentOnTri`, partition of unity
   `sum_partSurfaceCurrent_eq_global`, support vanishing `partSurfaceCurrent_eq_zero_outside_tris`,
   and shared-triangle recovery `sum_partSurfaceCurrentOnTri_eq_global`.
4. **Multiport network parameters, TARC, and dual-array coupling**: `portCurrentMatrix`,
   `edgeLengthDiagInv`, `admittanceMatrix`, `portImpedanceMatrix`, Kurokawa power-wave scattering
   matrix `scatteringMatrix` (`scatteringMatrix_uniform`), TARC `tarc` (`tarc_nonneg`, `tarc_smul`,
   `tarc_fin_one`, `tarc_eq_one_of_unitary`), and two-level block-Toeplitz structure of the
   off-diagonal mutual coupling matrix `dualArrayCouplingBlock`
   (`isBlockToeplitz_dualArrayCoupling`, `isBlockToeplitz_dualArrayCouplingInner`).
5. **Concrete non-degenerate intended-domain benchmarks**: explicit verification on 2-port Schur
   systems, `unitBowtieRWG` far-field translation, `twoSubdomainPart` shared-triangle currents,
   1-port and 2-port lossless scattering networks, and displaced $2 \times 2$ arrays.

## Main declarations

* `Papers.«arxiv-2506.04710».portExcitationMatrix`,
  `Papers.«arxiv-2506.04710».admSchurComplement`,
  `Papers.«arxiv-2506.04710».schur_block_solve`,
  `Papers.«arxiv-2506.04710».schur_block_mulVec`,
  `Papers.«arxiv-2506.04710».schur_block_solve_unique`,
  `Papers.«arxiv-2506.04710».schur_block_solve_existsUnique`,
  `Papers.«arxiv-2506.04710».schur_block_mulVec_unique`.
* `Papers.«arxiv-2506.04710».toC3`, `Papers.«arxiv-2506.04710».cross3`,
  `Papers.«arxiv-2506.04710».dotProduct_cross3_cross3`,
  `Papers.«arxiv-2506.04710».dotProduct_cross3_cross3_of_ortho`,
  `Papers.«arxiv-2506.04710».radiationIntegral`,
  `Papers.«arxiv-2506.04710».scatteredFarField`,
  `Papers.«arxiv-2506.04710».farFieldVector`,
  `Papers.«arxiv-2506.04710».farFieldPolarization`,
  `Papers.«arxiv-2506.04710».scatteredFarField_eq_farFieldVector`,
  `Papers.«arxiv-2506.04710».farFieldPolarization_eq`,
  `Papers.«arxiv-2506.04710».basisFarFieldTensor`,
  `Papers.«arxiv-2506.04710».basisFarFieldTensor_translate`,
  `Papers.«arxiv-2506.04710».farFieldPolarization_tensorContraction`,
  `Papers.«arxiv-2506.04710».farFieldPolarization_tensorContraction_union`.
* `Papers.«arxiv-2506.04710».globalSurfaceCurrent`,
  `Papers.«arxiv-2506.04710».partSurfaceCurrent`,
  `Papers.«arxiv-2506.04710».partSurfaceCurrentOnTri`,
  `Papers.«arxiv-2506.04710».sum_partSurfaceCurrent_eq_global`,
  `Papers.«arxiv-2506.04710».partSurfaceCurrent_eq_zero_outside_tris`,
  `Papers.«arxiv-2506.04710».sum_partSurfaceCurrentOnTri_eq_global`.
* `Papers.«arxiv-2506.04710».portCurrentMatrix`,
  `Papers.«arxiv-2506.04710».edgeLengthDiagInv`,
  `Papers.«arxiv-2506.04710».admittanceMatrix`,
  `Papers.«arxiv-2506.04710».admittanceMatrix_transpose`,
  `Papers.«arxiv-2506.04710».portImpedanceMatrix`,
  `Papers.«arxiv-2506.04710».scatteringMatrix`,
  `Papers.«arxiv-2506.04710».scatteringMatrix_uniform`,
  `Papers.«arxiv-2506.04710».tarc`, `Papers.«arxiv-2506.04710».tarc_nonneg`,
  `Papers.«arxiv-2506.04710».tarc_smul`, `Papers.«arxiv-2506.04710».tarc_fin_one`,
  `Papers.«arxiv-2506.04710».tarc_eq_one_of_unitary`,
  `Papers.«arxiv-2506.04710».dualArrayCouplingBlock`,
  `Papers.«arxiv-2506.04710».isBlockToeplitz_dualArrayCoupling`,
  `Papers.«arxiv-2506.04710».isBlockToeplitz_dualArrayCouplingInner`.

## Source correspondence

* `main.tex`:
  * Lines 1087–1140 (`eq:solveEqSystem1`–`eq:solveEqSystem2`, Section II.D): Schur complement block
    linear solver (`portExcitationMatrix`, `admSchurComplement`, `schur_block_solve`,
    `schur_block_mulVec`, `schur_block_solve_unique`).
  * Lines 1141–1246 (`sec:farfield`, `eq:efieldFF`–`eq:tensorProd`, Section II.E): far-field
    radiation integral, polarization projection, translation phase factor, and nine-component
    tensor contraction.
  * Lines 1248–1298 (Section II.F and Section III.A): subdomain surface current decomposition
    and shared-triangle summation.
  * Lines 1299–1396 (Section III.B): port admittance, port impedance, Kurokawa scattering
    matrix, and two-level block-Toeplitz dual-array coupling block.
  * Lines 1453–1470 (`eq:TARC`, Section III.C): total active reflection coefficient `tarc` and
    its invariance and unitarity properties.

## Formalization notes

* In `main.tex` (arXiv:2506.04710v1), Section II.E, line 1149, the
  far-field scattered electric field formula writes the outgoing spherical propagation phase factor
  as `\exp(\mathrm{j}kr) / (4\pi r)` with a positive exponent, whereas the time-harmonic
  convention used throughout the paper (`\exp(-\mathrm{j}k|\bm{r}-\bm{r}'|) /
  (4\pi|\bm{r}-\bm{r}'|)` in Section II and `\exp(-\mathrm{j}kr) / (4\pi r)` in the immediately
  following far-field amplitude equation at line 1163) requires `\exp(-\mathrm{j}kr) / (4\pi r)`.
  The definition `scatteredFarField` uses the corrected factor `Complex.exp (-Complex.I * k * r)`.
* `admittanceMatrix` transcribes the paper's literal formula $Y = L \hat{I} L$ with
  $L = \mathrm{diag}(1/\ell_{i_k})$ from Section III.B (which assumes unscaled-by-$\ell_n$ basis
  normalization relative to standard RWG).
-/

open MeasureTheory
open scoped Matrix RealInnerProductSpace

public section

namespace Papers.arxiv_2506_04710

/-! ### Section 1: Schur Complement Block Linear System Solver (Section II.D) -/

/-- Port excitation matrix `V_1 = [\hat{e}_{i_1}, \dots, \hat{e}_{i_p}] \in \mathbb{C}^{N \times p}`
having `1` at `(portEdges k, k)` and `0` elsewhere. -/
@[expose]
def portExcitationMatrix {N p : ℕ} (portEdges : Fin p → Fin N) : Matrix (Fin N) (Fin p) ℂ :=
  Matrix.of fun m k ↦ if m = portEdges k then (1 : ℂ) else 0

/-- Unfolding lemma for `portExcitationMatrix`. -/
theorem portExcitationMatrix_def {N p : ℕ} (portEdges : Fin p → Fin N) :
    portExcitationMatrix portEdges =
      Matrix.of fun m k ↦ if m = portEdges k then (1 : ℂ) else 0 :=
  rfl

/-- Entry evaluation of `portExcitationMatrix`. -/
@[simp]
theorem portExcitationMatrix_apply {N p : ℕ} (portEdges : Fin p → Fin N)
    (m : Fin N) (k : Fin p) :
    portExcitationMatrix portEdges m k = if m = portEdges k then 1 else 0 :=
  rfl

/-- Right multiplication by `portExcitationMatrix portEdges` selects the columns indexed by
`portEdges`. -/
@[simp]
theorem mul_portExcitationMatrix_apply {N p q : ℕ} (M : Matrix (Fin q) (Fin N) ℂ)
    (portEdges : Fin p → Fin N) (m : Fin q) (k : Fin p) :
    (M * portExcitationMatrix portEdges) m k = M m (portEdges k) := by
  rw [Matrix.mul_apply]
  simp [portExcitationMatrix_apply]

/-- Schur complement `C - B * ⅟A * Bᵀ` of the interior block `A` in the partitioned impedance
matrix `[A, Bᵀ; B, C]`. -/
@[expose]
def admSchurComplement {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ) [Invertible A] : Matrix n n ℂ :=
  C - B * ⅟A * Bᵀ

/-- Unfolding lemma for `admSchurComplement`. -/
theorem admSchurComplement_def {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ) [Invertible A] :
    admSchurComplement A B C = C - B * ⅟A * Bᵀ :=
  rfl

/-- **Block Schur Complement Solver Identity**: if `A * U = V1`, `A * F = Bᵀ`,
`(C - B * F) * I2 = -(B * U)`, and `I1 = U - F * I2`, then `[I1, 0; I2, 0]` solves
`[A, Bᵀ; B, C] * X = [V1, 0; 0, 0]`. -/
theorem schur_block_solve {m n p q : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ)
    (V1 U I1 : Matrix m p ℂ) (F : Matrix m n ℂ) (I2 : Matrix n p ℂ)
    (hU : A * U = V1) (hF : A * F = Bᵀ)
    (hI2 : (C - B * F) * I2 = -(B * U)) (hI1 : I1 = U - F * I2) :
    Matrix.fromBlocks A Bᵀ B C * Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0 =
      Matrix.fromBlocks V1 (0 : Matrix m q ℂ) 0 0 := by
  rw [Matrix.fromBlocks_multiply]
  have h11 : A * I1 + Bᵀ * I2 = V1 := by
    rw [hI1, Matrix.mul_sub, ← Matrix.mul_assoc, hF, hU, sub_add_cancel]
  have h21 : B * I1 + C * I2 = 0 := by
    calc
      B * I1 + C * I2
          = B * (U - F * I2) + C * I2 := by rw [hI1]
      _ = B * U + (C - B * F) * I2 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_mul]
          abel
      _ = B * U + -(B * U) := by rw [hI2]
      _ = 0 := add_neg_cancel _
  simp only [Matrix.mul_zero, add_zero, h11, h21]

private theorem fromBlocks_mulVec_elim {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (x : m → ℂ) (y : n → ℂ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  ext z
  rcases z with i | j
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Column-Vector Schur Complement Solver Identity**: if `A *ᵥ u = v1`, `A * F = Bᵀ`,
`(C - B * F) *ᵥ i2 = -(B *ᵥ u)`, and `i1 = u - F *ᵥ i2`, then `Sum.elim i1 i2` solves
`[A, Bᵀ; B, C] *ᵥ x = Sum.elim v1 0`. -/
theorem schur_block_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ)
    (v1 u i1 : m → ℂ) (F : Matrix m n ℂ) (i2 : n → ℂ)
    (hu : A *ᵥ u = v1) (hF : A * F = Bᵀ)
    (hi2 : (C - B * F) *ᵥ i2 = -(B *ᵥ u)) (hi1 : i1 = u - F *ᵥ i2) :
    Matrix.fromBlocks A Bᵀ B C *ᵥ Sum.elim i1 i2 = Sum.elim v1 0 := by
  rw [fromBlocks_mulVec_elim]
  have h1 : A *ᵥ i1 + Bᵀ *ᵥ i2 = v1 := by
    rw [hi1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hF, hu, sub_add_cancel]
  have h2 : B *ᵥ i1 + C *ᵥ i2 = 0 := by
    calc
      B *ᵥ i1 + C *ᵥ i2
          = B *ᵥ (u - F *ᵥ i2) + C *ᵥ i2 := by rw [hi1]
      _ = B *ᵥ u + (C - B * F) *ᵥ i2 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec]
          abel
      _ = B *ᵥ u + -(B *ᵥ u) := by rw [hi2]
      _ = 0 := add_neg_cancel _
  rw [h1, h2]

/-- **Uniqueness of the Schur Complement Block Solution**: when `A` and the Schur complement
`C - B * (⅟A * Bᵀ)` are invertible, the explicit Schur formula gives the unique solution `X` to
`[A, Bᵀ; B, C] * X = [V1, 0; 0, 0]`. -/
theorem schur_block_solve_unique {m n p q : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ)
    [Invertible A] [Invertible (C - B * (⅟A * Bᵀ))]
    (V1 : Matrix m p ℂ) (X : Matrix (m ⊕ n) (p ⊕ q) ℂ) :
    let U := ⅟A * V1
    let F := ⅟A * Bᵀ
    let I2 := -(⅟(C - B * F)) * (B * U)
    let I1 := U - F * I2
    Matrix.fromBlocks A Bᵀ B C * X = Matrix.fromBlocks V1 (0 : Matrix m q ℂ) 0 0 ↔
      X = Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0 := by
  intro U F I2 I1
  have hU : A * U = V1 := Matrix.mul_invOf_cancel_left A V1
  have hF : A * F = Bᵀ := Matrix.mul_invOf_cancel_left A Bᵀ
  have hI2 : (C - B * F) * I2 = -(B * U) := by
    dsimp only [I2, F]
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_invOf_cancel_left (C - B * (⅟A * Bᵀ)) (B * U)]
  have hsol :
      Matrix.fromBlocks A Bᵀ B C * Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0 =
        Matrix.fromBlocks V1 (0 : Matrix m q ℂ) 0 0 :=
    schur_block_solve A B C V1 U I1 F I2 hU hF hI2 rfl
  have hSchurInv : Invertible (C - B * ⅟A * Bᵀ) :=
    Invertible.copy ‹_› _ (by rw [Matrix.mul_assoc])
  have hBlockInv : Invertible (Matrix.fromBlocks A Bᵀ B C) :=
    Matrix.fromBlocks₁₁Invertible A Bᵀ B C
  constructor
  · intro hX
    calc
      X = ⅟(Matrix.fromBlocks A Bᵀ B C) * (Matrix.fromBlocks A Bᵀ B C * X) :=
          (Matrix.invOf_mul_cancel_left (Matrix.fromBlocks A Bᵀ B C) X).symm
      _ = ⅟(Matrix.fromBlocks A Bᵀ B C) *
            (Matrix.fromBlocks A Bᵀ B C * Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0) := by
          rw [hX, hsol]
      _ = Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0 :=
          Matrix.invOf_mul_cancel_left (Matrix.fromBlocks A Bᵀ B C) _
  · rintro rfl
    exact hsol

/-- Existential uniqueness form (`∃!`) of `schur_block_solve_unique`. -/
theorem schur_block_solve_existsUnique {m n p q : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ)
    [Invertible A] [Invertible (C - B * (⅟A * Bᵀ))]
    (V1 : Matrix m p ℂ) :
    ∃! X : Matrix (m ⊕ n) (p ⊕ q) ℂ,
      Matrix.fromBlocks A Bᵀ B C * X = Matrix.fromBlocks V1 (0 : Matrix m q ℂ) 0 0 := by
  let U := ⅟A * V1
  let F := ⅟A * Bᵀ
  let I2 := -(⅟(C - B * F)) * (B * U)
  let I1 := U - F * I2
  refine ⟨Matrix.fromBlocks I1 (0 : Matrix m q ℂ) I2 0, ?_, ?_⟩
  · exact (schur_block_solve_unique A B C V1 _).mpr rfl
  · intro X hX
    exact (schur_block_solve_unique A B C V1 X).mp hX

private theorem mulVec_invOf_cancel_left' {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) [Invertible M] (v : m → ℂ) :
    M *ᵥ (⅟M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]

private theorem invOf_mulVec_cancel_left' {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) [Invertible M] (v : m → ℂ) :
    ⅟M *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]

/-- **Uniqueness of the Column-Vector Schur Complement Solution**: when `A` and the Schur
complement `C - B * (⅟A * Bᵀ)` are invertible, `Sum.elim i1 i2` is the unique solution `x` to
`[A, Bᵀ; B, C] *ᵥ x = Sum.elim v1 0`. -/
theorem schur_block_mulVec_unique {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n m ℂ) (C : Matrix n n ℂ)
    [Invertible A] [Invertible (C - B * (⅟A * Bᵀ))]
    (v1 : m → ℂ) (x : m ⊕ n → ℂ) :
    let u := ⅟A *ᵥ v1
    let F := ⅟A * Bᵀ
    let i2 := -(⅟(C - B * F)) *ᵥ (B *ᵥ u)
    let i1 := u - F *ᵥ i2
    Matrix.fromBlocks A Bᵀ B C *ᵥ x = Sum.elim v1 0 ↔ x = Sum.elim i1 i2 := by
  intro u F i2 i1
  have hu : A *ᵥ u = v1 := mulVec_invOf_cancel_left' A v1
  have hF : A * F = Bᵀ := Matrix.mul_invOf_cancel_left A Bᵀ
  have hi2 : (C - B * F) *ᵥ i2 = -(B *ᵥ u) := by
    dsimp only [i2, F]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg,
      mulVec_invOf_cancel_left' (C - B * (⅟A * Bᵀ)) (B *ᵥ u)]
  have hsol : Matrix.fromBlocks A Bᵀ B C *ᵥ Sum.elim i1 i2 = Sum.elim v1 0 :=
    schur_block_mulVec A B C v1 u i1 F i2 hu hF hi2 rfl
  have hSchurInv : Invertible (C - B * ⅟A * Bᵀ) :=
    Invertible.copy ‹_› _ (by rw [Matrix.mul_assoc])
  have hBlockInv : Invertible (Matrix.fromBlocks A Bᵀ B C) :=
    Matrix.fromBlocks₁₁Invertible A Bᵀ B C
  constructor
  · intro hx
    calc
      x = ⅟(Matrix.fromBlocks A Bᵀ B C) *ᵥ (Matrix.fromBlocks A Bᵀ B C *ᵥ x) :=
          (invOf_mulVec_cancel_left' (Matrix.fromBlocks A Bᵀ B C) x).symm
      _ = ⅟(Matrix.fromBlocks A Bᵀ B C) *ᵥ (Matrix.fromBlocks A Bᵀ B C *ᵥ Sum.elim i1 i2) := by
          rw [hx, hsol]
      _ = Sum.elim i1 i2 :=
          invOf_mulVec_cancel_left' (Matrix.fromBlocks A Bᵀ B C) _
  · rintro rfl
    exact hsol

/-! ### Section 2: Far-Field Radiation Integral and Tensor Contraction (Section II.E) -/

/-- Canonical embedding of a real 3-vector `v : Point3` into `Fin 3 → ℂ`. -/
@[expose]
def toC3 (v : Point3) : Fin 3 → ℂ := fun i ↦ (v i : ℂ)

/-- Unfolding lemma for `toC3`. -/
theorem toC3_def (v : Point3) : toC3 v = fun i ↦ (v i : ℂ) :=
  rfl

/-- Coordinate evaluation of `toC3`. -/
@[simp]
theorem toC3_apply (v : Point3) (i : Fin 3) : toC3 v i = (v i : ℂ) :=
  rfl

@[simp]
theorem toC3_zero : toC3 (0 : Point3) = 0 := by
  ext i
  simp

@[simp]
theorem toC3_add (u v : Point3) : toC3 (u + v) = toC3 u + toC3 v := by
  ext i
  simp

@[simp]
theorem toC3_sub (u v : Point3) : toC3 (u - v) = toC3 u - toC3 v := by
  ext i
  simp

@[simp]
theorem toC3_smul (c : ℝ) (v : Point3) : toC3 (c • v) = (c : ℂ) • toC3 v := by
  ext i
  simp

/-- Complex dot product of `toC3 u` and `toC3 v` equals the complexified real inner product
`⟪u, v⟫`. -/
theorem dotProduct_toC3 (u v : Point3) :
    dotProduct (toC3 u) (toC3 v) = (⟪u, v⟫ : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, toC3_apply, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complex three-dimensional vector cross product `u × v` on `Fin 3 → ℂ`. -/
@[expose]
def cross3 (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Unfolding lemma for `cross3`. -/
theorem cross3_def (u v : Fin 3 → ℂ) :
    cross3 u v = ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
  rfl

@[simp]
theorem cross3_zero (u v : Fin 3 → ℂ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 :=
  rfl

@[simp]
theorem cross3_one (u v : Fin 3 → ℂ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 :=
  rfl

@[simp]
theorem cross3_two (u v : Fin 3 → ℂ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 :=
  rfl

/-- **BAC-CAB Vector Triple Product Identity** in `Fin 3 → ℂ`:
`a · (b × (c × d)) = (a · c)(b · d) - (a · d)(b · c)`. -/
theorem dotProduct_cross3_cross3 (a b c d : Fin 3 → ℂ) :
    dotProduct a (cross3 b (cross3 c d)) =
      dotProduct a c * dotProduct b d - dotProduct a d * dotProduct b c := by
  simp [dotProduct, cross3, Fin.sum_univ_three]
  ring

/-- Transverse polarization identity: for unit direction `rHat`
(`dotProduct (toC3 rHat) (toC3 rHat) = 1`) and transverse vector `eTau`
(`dotProduct eTau (toC3 rHat) = 0`), `eTau · (rHat × (rHat × J)) = -(eTau · J)`. -/
theorem dotProduct_cross3_cross3_of_ortho (rHat : Point3) (eTau J : Fin 3 → ℂ)
    (hr : dotProduct (toC3 rHat) (toC3 rHat) = 1)
    (he : dotProduct eTau (toC3 rHat) = 0) :
    dotProduct eTau (cross3 (toC3 rHat) (cross3 (toC3 rHat) J)) = -dotProduct eTau J := by
  rw [dotProduct_cross3_cross3, he, hr]
  ring

/-- Spatial Fourier transform radiation integral
`∫_{S} J(r') exp(j k rHat · r') dS'` over surface `S ⊆ ℝ^3` with respect to `μHE[2]`. -/
@[expose]
noncomputable def radiationIntegral (k : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  ∫ r' in S, (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • J r' ∂μHE[2]

/-- Unfolding lemma for `radiationIntegral`. -/
theorem radiationIntegral_def (k : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) :
    radiationIntegral k rHat S J =
      ∫ r' in S, (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • J r' ∂μHE[2] :=
  rfl

/-- Far-field vector amplitude
`F(rHat) = j k η rHat × (rHat × ∫_{S} J(r') exp(j k rHat · r') dS')`. -/
@[expose]
noncomputable def farFieldVector (k η : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  (Complex.I * (k : ℂ) * (η : ℂ)) •
    cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J))

/-- Unfolding lemma for `farFieldVector`. -/
theorem farFieldVector_def (k η : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) :
    farFieldVector k η rHat S J =
      (Complex.I * (k : ℂ) * (η : ℂ)) •
        cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J)) :=
  rfl

/-- Far-field scattered electric field `E^s(r)` with outgoing spherical phase factor
`exp(-j k r) / (4 π r)`. -/
@[expose]
noncomputable def scatteredFarField (k η r : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) : Fin 3 → ℂ :=
  ((Complex.I * (k : ℂ) * (η : ℂ)) *
    (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ)))) •
    cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J))

/-- Unfolding lemma for `scatteredFarField`. -/
theorem scatteredFarField_def (k η r : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) :
    scatteredFarField k η r rHat S J =
      ((Complex.I * (k : ℂ) * (η : ℂ)) *
        (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ)))) •
        cross3 (toC3 rHat) (cross3 (toC3 rHat) (radiationIntegral k rHat S J)) :=
  rfl

/-- Equivalence between `scatteredFarField` and the leading-order far-field amplitude relation
`E^s(r) = (exp(-j k r) / (4 π r)) F(rHat)`. -/
theorem scatteredFarField_eq_farFieldVector (k η r : ℝ) (rHat : Point3) (S : Set Point3)
    (J : Point3 → Fin 3 → ℂ) :
    scatteredFarField k η r rHat S J =
      (Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) / (4 * (Real.pi : ℂ) * (r : ℂ))) •
        farFieldVector k η rHat S J := by
  rw [scatteredFarField_def, farFieldVector_def, smul_smul, mul_comm]

/-- Scalar far-field polarization component `F_τ(rHat) = e_τ^* · F(rHat)`. -/
@[expose]
noncomputable def farFieldPolarization (k η : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (S : Set Point3) (J : Point3 → Fin 3 → ℂ) : ℂ :=
  dotProduct (star eTau) (farFieldVector k η rHat S J)

/-- Unfolding lemma for `farFieldPolarization`. -/
theorem farFieldPolarization_def (k η : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (S : Set Point3) (J : Point3 → Fin 3 → ℂ) :
    farFieldPolarization k η rHat eTau S J =
      dotProduct (star eTau) (farFieldVector k η rHat S J) :=
  rfl

/-- **Far-Field Polarization Formula**: for unit `rHat` and transverse polarization vector
`eTau` (`dotProduct eTau (toC3 rHat) = 0`),
`F_τ(rHat) = -j k η * (e_τ^* · ∫_S J(r') exp(j k rHat · r') dS')`. -/
theorem farFieldPolarization_eq (k η : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (S : Set Point3) (J : Point3 → Fin 3 → ℂ)
    (hr : dotProduct (toC3 rHat) (toC3 rHat) = 1)
    (he : dotProduct eTau (toC3 rHat) = 0) :
    farFieldPolarization k η rHat eTau S J =
      -(Complex.I * (k : ℂ) * (η : ℂ)) *
        dotProduct (star eTau) (radiationIntegral k rHat S J) := by
  have heStar : dotProduct (star eTau) (toC3 rHat) = 0 := by
    have hconj : dotProduct (star eTau) (toC3 rHat) = star (dotProduct eTau (toC3 rHat)) := by
      simp [dotProduct, Fin.sum_univ_three, toC3_apply]
    rw [hconj, he, star_zero]
  rw [farFieldPolarization_def, farFieldVector_def, dotProduct_smul, smul_eq_mul,
    dotProduct_cross3_cross3_of_ortho rHat (star eTau) (radiationIntegral k rHat S J) hr heStar]
  ring

/-- Single-basis far-field tensor entry
`\hat{F}_{m, τ, n} = e_τ^* · ∫_{supp f} f(r') exp(j k rHat · r') dS'`. -/
@[expose]
noncomputable def basisFarFieldTensor (k : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (f : RWGElement) : ℂ :=
  dotProduct (star eTau) (radiationIntegral k rHat f.support (fun r' ↦ toC3 (f.eval r')))

/-- Unfolding lemma for `basisFarFieldTensor`. -/
theorem basisFarFieldTensor_def (k : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (f : RWGElement) :
    basisFarFieldTensor k rHat eTau f =
      dotProduct (star eTau) (radiationIntegral k rHat f.support (fun r' ↦ toC3 (f.eval r'))) :=
  rfl

/-- **Far-Field Translation Phase Shift**: displacing an RWG basis element by `d` multiplies its
far-field tensor entry by `exp(j k rHat · d)`. -/
theorem basisFarFieldTensor_translate (k : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (d : Point3) (f : RWGElement) :
    basisFarFieldTensor k rHat eTau (translateRWG d f) =
      Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d⟫ : ℂ)) *
        basisFarFieldTensor k rHat eTau f := by
  let φ : Point3 ≃ᵢ Point3 := IsometryEquiv.vaddConst d
  have hmp : MeasurePreserving φ μHE[2] μHE[2] :=
    φ.measurePreserving_euclideanHausdorffMeasure 2
  have hemb : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  have hφ : ∀ x : Point3, φ x = d + x := fun x ↦ add_comm x d
  have himg : (fun x ↦ d + x) '' f.support = φ '' f.support := by
    ext x
    simp [hφ]
  rw [basisFarFieldTensor_def, radiationIntegral_def, translateRWG_support, himg,
    hmp.setIntegral_image_emb hemb]
  have hcongr :
      (∫ r' in f.support,
        (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, φ r'⟫ : ℂ))) •
          toC3 ((translateRWG d f).eval (φ r')) ∂μHE[2]) =
      (∫ r' in f.support,
        (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d⟫ : ℂ))) •
          ((Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) •
            toC3 (f.eval r')) ∂μHE[2]) := by
    refine setIntegral_congr_fun f.measurableSet_support fun r' _ ↦ ?_
    rw [hφ, translateRWG_eval, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add,
      mul_smul]
  rw [hcongr, integral_smul, dotProduct_smul, smul_eq_mul]
  rfl

private theorem norm_toC3_le (v : Point3) : ‖toC3 v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
  rw [toC3_apply, Complex.norm_real]
  exact PiLp.norm_apply_le v i

private theorem exists_bound_norm_rwg_eval (e : RWGElement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Point3, ‖e.eval r‖ ≤ C := by
  obtain ⟨Cp, hCp⟩ := e.triPlus.isCompact_closedInterior.exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn
      (fun r : Point3 ↦ (e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus))
      e.triPlus.closedInterior)
  obtain ⟨Cm, hCm⟩ := e.triMinus.isCompact_closedInterior.exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn
      (fun r : Point3 ↦ (e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r))
      e.triMinus.closedInterior)
  refine ⟨max 0 (max Cp Cm), le_max_left _ _, fun r ↦ ?_⟩
  classical
  rw [e.eval_def]
  split_ifs with h1 h2
  · exact le_trans (hCp r h1) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hCm r h2) (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp only [norm_zero, le_max_left]

private theorem integrableOn_phase_smul_eval (k : ℝ) (rHat : Point3) (e : RWGElement) :
    IntegrableOn
      (fun r' ↦ (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • toC3 (e.eval r'))
      e.support μHE[2] := by
  have hmeas_phase : Measurable fun r' : Point3 ↦
      Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ)) := by
    fun_prop
  have hmeas_toC3 : Continuous (toC3 : Point3 → Fin 3 → ℂ) :=
    continuous_pi fun i ↦
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
  have hmeas : Measurable fun r' : Point3 ↦
      (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • toC3 (e.eval r') :=
    hmeas_phase.smul (hmeas_toC3.measurable.comp e.measurable_eval)
  obtain ⟨C, _, hC⟩ := exists_bound_norm_rwg_eval e
  refine IntegrableOn.of_bound e.euclideanHausdorffMeasure_support_lt_top
    hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun r' ↦ ?_)
  rw [norm_smul]
  have hphase_norm : ‖Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))‖ = 1 := by
    rw [show Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ) =
        (((k * ⟪rHat, r'⟫ : ℝ) : ℂ)) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I (k * ⟪rHat, r'⟫)
  rw [hphase_norm, one_mul]
  exact le_trans (norm_toC3_le (e.eval r')) (hC r')

private theorem radiationIntegral_eq_support (k : ℝ) (rHat : Point3) (S : Set Point3)
    (hS : MeasurableSet S) (e : RWGElement) (heS : e.support ⊆ S) :
    radiationIntegral k rHat S (fun r' ↦ toC3 (e.eval r')) =
      radiationIntegral k rHat e.support (fun r' ↦ toC3 (e.eval r')) := by
  rw [radiationIntegral_def, radiationIntegral_def]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS heS fun r' hr' ↦ ?_
  rw [e.eval_of_notMem_support hr'.2, toC3_zero, smul_zero]

private theorem integrableOn_phase_smul_eval_superset (k : ℝ) (rHat : Point3) (S : Set Point3)
    (hS : MeasurableSet S) (e : RWGElement) (heS : e.support ⊆ S) :
    IntegrableOn
      (fun r' ↦ (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • toC3 (e.eval r'))
      S μHE[2] := by
  have hind :
      S.indicator (fun r' ↦
        (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • toC3 (e.eval r')) =
      e.support.indicator (fun r' ↦
        (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) • toC3 (e.eval r')) := by
    ext r'
    by_cases h1 : r' ∈ e.support
    · simp [Set.indicator_of_mem h1, Set.indicator_of_mem (heS h1)]
    · by_cases h2 : r' ∈ S
      · simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1,
          e.eval_of_notMem_support h1]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [← integrable_indicator_iff hS, hind, integrable_indicator_iff e.measurableSet_support]
  exact integrableOn_phase_smul_eval k rHat e

private theorem integrable_finset_sum_local {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α}
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_local {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha, integral_add hfa (integrable_finset_sum_local s f hfs),
        ih hfs]

/-- **Nine-Component Far-Field Tensor Contraction**: for an array decomposed into `9` components
with `P i` translated parts and `N i` basis elements per component, the polarized far-field
factorizes into a sum over `i : Fin 9`, `p : Fin (P i)`, and `n : Fin (N i)` of phase-shifted
tensor contractions against `basisFarFieldTensor k rHat eTau (f i n)`. -/
theorem farFieldPolarization_tensorContraction (k η : ℝ) (rHat : Point3) (eTau : Fin 3 → ℂ)
    (hr : dotProduct (toC3 rHat) (toC3 rHat) = 1)
    (he : dotProduct eTau (toC3 rHat) = 0)
    (P N : Fin 9 → ℕ)
    (d : ∀ i : Fin 9, Fin (P i) → Point3)
    (f : ∀ i : Fin 9, Fin (N i) → RWGElement)
    (I : ∀ i : Fin 9, Fin (N i) → Fin (P i) → ℂ)
    (S : Set Point3) (hS_meas : MeasurableSet S)
    (hS : ∀ (i : Fin 9) (p : Fin (P i)) (n : Fin (N i)),
      (translateRWG (d i p) (f i n)).support ⊆ S) :
    farFieldPolarization k η rHat eTau S
        (fun r' ↦ ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
          I i n p • toC3 ((translateRWG (d i p) (f i n)).eval r')) =
      ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
        -(Complex.I * (k : ℂ) * (η : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d i p⟫ : ℂ)) *
          I i n p * basisFarFieldTensor k rHat eTau (f i n) := by
  let g : (i : Fin 9) → Fin (P i) → Fin (N i) → Point3 → Fin 3 → ℂ := fun i p n r' ↦
    (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) •
      toC3 ((translateRWG (d i p) (f i n)).eval r')
  have hgInt : ∀ (i : Fin 9) (p : Fin (P i)) (n : Fin (N i)),
      IntegrableOn (fun r' ↦ I i n p • g i p n r') S μHE[2] :=
    fun i p n ↦ (integrableOn_phase_smul_eval_superset k rHat S hS_meas
      (translateRWG (d i p) (f i n)) (hS i p n)).smul (I i n p)
  have hrad :
      radiationIntegral k rHat S
          (fun r' ↦ ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
            I i n p • toC3 ((translateRWG (d i p) (f i n)).eval r')) =
        ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
          I i n p • radiationIntegral k rHat
            (translateRWG (d i p) (f i n)).support
            (fun r' ↦ toC3 ((translateRWG (d i p) (f i n)).eval r')) := by
    rw [radiationIntegral_def]
    have hrew :
        (fun r' : Point3 ↦
          (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) •
            ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
              I i n p • toC3 ((translateRWG (d i p) (f i n)).eval r')) =
        (fun r' : Point3 ↦
          ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i), I i n p • g i p n r') := by
      funext r'
      simp only [g, Finset.smul_sum]
      exact Finset.sum_congr (M := Fin 3 → ℂ) rfl fun i _ ↦
        Finset.sum_congr (M := Fin 3 → ℂ) rfl fun p _ ↦
          Finset.sum_congr (M := Fin 3 → ℂ) rfl fun n _ ↦
            smul_comm (Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, r'⟫ : ℂ))) (I i n p) _
    rw [hrew, integral_finset_sum_local _ _ fun i _ ↦
      integrable_finset_sum_local _ _ fun p _ ↦
        integrable_finset_sum_local _ _ fun n _ ↦ hgInt i p n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_local _ _ fun p _ ↦
      integrable_finset_sum_local _ _ fun n _ ↦ hgInt i p n]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finset_sum_local _ _ fun n _ ↦ hgInt i p n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsmul :
        (∫ r' in S, I i n p • g i p n r' ∂μHE[2]) =
          I i n p • ∫ r' in S, g i p n r' ∂μHE[2] :=
      integral_smul (I i n p) (g i p n)
    rw [hsmul, ← radiationIntegral_def,
      radiationIntegral_eq_support k rHat S hS_meas (translateRWG (d i p) (f i n)) (hS i p n)]
  rw [farFieldPolarization_eq k η rHat eTau S _ hr he, hrad]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← basisFarFieldTensor_def k rHat eTau (translateRWG (d i p) (f i n)),
    basisFarFieldTensor_translate]
  ring

/-- Nine-component far-field tensor contraction specialized to the union aperture
`S = ⋃ i p n, (translateRWG (d i p) (f i n)).support`. -/
theorem farFieldPolarization_tensorContraction_union (k η : ℝ) (rHat : Point3)
    (eTau : Fin 3 → ℂ)
    (hr : dotProduct (toC3 rHat) (toC3 rHat) = 1)
    (he : dotProduct eTau (toC3 rHat) = 0)
    (P N : Fin 9 → ℕ)
    (d : ∀ i : Fin 9, Fin (P i) → Point3)
    (f : ∀ i : Fin 9, Fin (N i) → RWGElement)
    (I : ∀ i : Fin 9, Fin (N i) → Fin (P i) → ℂ) :
    let S := ⋃ (i : Fin 9) (p : Fin (P i)) (n : Fin (N i)),
      (translateRWG (d i p) (f i n)).support
    farFieldPolarization k η rHat eTau S
        (fun r' ↦ ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
          I i n p • toC3 ((translateRWG (d i p) (f i n)).eval r')) =
      ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
        -(Complex.I * (k : ℂ) * (η : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d i p⟫ : ℂ)) *
          I i n p * basisFarFieldTensor k rHat eTau (f i n) := by
  intro S
  refine farFieldPolarization_tensorContraction k η rHat eTau hr he P N d f I S ?_ ?_
  · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun n ↦ (translateRWG (d i p) (f i n)).measurableSet_support
  · intro i p n
    exact Set.subset_iUnion_of_subset i
      (Set.subset_iUnion_of_subset p
        (Set.subset_iUnion (fun n ↦ (translateRWG (d i p) (f i n)).support) n))

/-- Spherical radial unit propagation vector
`rHat(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` in `Point3`. -/
@[expose]
noncomputable def sphericalRadialUnit (θ φ : ℝ) : Point3 :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Unfolding lemma for `sphericalRadialUnit`. -/
theorem sphericalRadialUnit_def (θ φ : ℝ) :
    sphericalRadialUnit θ φ = !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] :=
  rfl

/-- Ludwig's third co-polarization unit vector
`e_co(θ, φ) = sin φ θHat(θ, φ) + cos φ φHat(θ, φ)` in `Fin 3 → ℂ`. -/
@[expose]
noncomputable def ludwig3CoPolar (θ φ : ℝ) : Fin 3 → ℂ :=
  ![((Real.sin φ * Real.cos θ * Real.cos φ - Real.cos φ * Real.sin φ : ℝ) : ℂ),
    ((Real.sin φ * Real.cos θ * Real.sin φ + Real.cos φ * Real.cos φ : ℝ) : ℂ),
    ((-Real.sin φ * Real.sin θ : ℝ) : ℂ)]

/-- Unfolding lemma for `ludwig3CoPolar`. -/
theorem ludwig3CoPolar_def (θ φ : ℝ) :
    ludwig3CoPolar θ φ =
      ![((Real.sin φ * Real.cos θ * Real.cos φ - Real.cos φ * Real.sin φ : ℝ) : ℂ),
        ((Real.sin φ * Real.cos θ * Real.sin φ + Real.cos φ * Real.cos φ : ℝ) : ℂ),
        ((-Real.sin φ * Real.sin θ : ℝ) : ℂ)] :=
  rfl

/-- Ludwig's third cross-polarization unit vector
`e_cx(θ, φ) = cos φ θHat(θ, φ) - sin φ φHat(θ, φ)` in `Fin 3 → ℂ`. -/
@[expose]
noncomputable def ludwig3CrossPolar (θ φ : ℝ) : Fin 3 → ℂ :=
  ![((Real.cos φ * Real.cos θ * Real.cos φ + Real.sin φ * Real.sin φ : ℝ) : ℂ),
    ((Real.cos φ * Real.cos θ * Real.sin φ - Real.sin φ * Real.cos φ : ℝ) : ℂ),
    ((-Real.cos φ * Real.sin θ : ℝ) : ℂ)]

/-- Unfolding lemma for `ludwig3CrossPolar`. -/
theorem ludwig3CrossPolar_def (θ φ : ℝ) :
    ludwig3CrossPolar θ φ =
      ![((Real.cos φ * Real.cos θ * Real.cos φ + Real.sin φ * Real.sin φ : ℝ) : ℂ),
        ((Real.cos φ * Real.cos θ * Real.sin φ - Real.sin φ * Real.cos φ : ℝ) : ℂ),
        ((-Real.cos φ * Real.sin θ : ℝ) : ℂ)] :=
  rfl

/-- Orthonormality of Ludwig's third polarization triad
`(ludwig3CoPolar θ φ, ludwig3CrossPolar θ φ, sphericalRadialUnit θ φ)` for all `(θ, φ)`. -/
theorem ludwig3_orthonormal (θ φ : ℝ) :
    dotProduct (toC3 (sphericalRadialUnit θ φ)) (toC3 (sphericalRadialUnit θ φ)) = 1 ∧
      dotProduct (ludwig3CoPolar θ φ) (toC3 (sphericalRadialUnit θ φ)) = 0 ∧
      dotProduct (ludwig3CrossPolar θ φ) (toC3 (sphericalRadialUnit θ φ)) = 0 ∧
      dotProduct (ludwig3CoPolar θ φ) (ludwig3CoPolar θ φ) = 1 ∧
      dotProduct (ludwig3CrossPolar θ φ) (ludwig3CrossPolar θ φ) = 1 ∧
      dotProduct (ludwig3CoPolar θ φ) (ludwig3CrossPolar θ φ) = 0 := by
  have hsθ : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hsφ : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  simp only [sphericalRadialUnit_def, ludwig3CoPolar_def, ludwig3CrossPolar_def,
    dotProduct, Fin.sum_univ_three, toC3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  push_cast
  push_cast at hsθ hsφ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination Complex.sin θ ^ 2 * hsφ + hsθ
  · linear_combination Complex.sin φ * Complex.sin θ * Complex.cos θ * hsφ
  · linear_combination Complex.cos φ * Complex.sin θ * Complex.cos θ * hsφ
  · linear_combination
      (Complex.sin φ ^ 2 * Complex.cos θ ^ 2 + Complex.cos φ ^ 2 + 1) * hsφ +
        Complex.sin φ ^ 2 * hsθ
  · linear_combination
      (Complex.cos φ ^ 2 * Complex.cos θ ^ 2 + Complex.sin φ ^ 2 + 1) * hsφ +
        Complex.cos φ ^ 2 * hsθ
  · linear_combination
      Complex.sin φ * Complex.cos φ * (Complex.cos θ ^ 2 - 1) * hsφ +
        Complex.sin φ * Complex.cos φ * hsθ

/-- Far-field co- and cross-polarization tensor contraction under Ludwig's third definition. -/
theorem farFieldPolarization_ludwig3 (k η θ φ : ℝ)
    (P N : Fin 9 → ℕ)
    (d : ∀ i : Fin 9, Fin (P i) → Point3)
    (f : ∀ i : Fin 9, Fin (N i) → RWGElement)
    (I : ∀ i : Fin 9, Fin (N i) → Fin (P i) → ℂ) :
    let rHat := sphericalRadialUnit θ φ
    let S := ⋃ (i : Fin 9) (p : Fin (P i)) (n : Fin (N i)),
      (translateRWG (d i p) (f i n)).support
    let J : Point3 → Fin 3 → ℂ := fun r' ↦
      ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
        I i n p • toC3 ((translateRWG (d i p) (f i n)).eval r')
    farFieldPolarization k η rHat (ludwig3CoPolar θ φ) S J =
        ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
          -(Complex.I * (k : ℂ) * (η : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d i p⟫ : ℂ)) *
            I i n p * basisFarFieldTensor k rHat (ludwig3CoPolar θ φ) (f i n) ∧
      farFieldPolarization k η rHat (ludwig3CrossPolar θ φ) S J =
        ∑ i : Fin 9, ∑ p : Fin (P i), ∑ n : Fin (N i),
          -(Complex.I * (k : ℂ) * (η : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d i p⟫ : ℂ)) *
            I i n p * basisFarFieldTensor k rHat (ludwig3CrossPolar θ φ) (f i n) := by
  obtain ⟨hr, hco, hcx, _, _, _⟩ := ludwig3_orthonormal θ φ
  exact ⟨farFieldPolarization_tensorContraction_union k η _ _ hr hco P N d f I,
    farFieldPolarization_tensorContraction_union k η _ _ hr hcx P N d f I⟩

/-! ### Section 3: Surface Current Visualization and Shared-Triangle Sum (Section II.F & III.A) -/

/-- Global surface current `J(r) = ∑_{n=1}^N I_n f_n(r)` on an RWG surface mesh. -/
@[expose]
noncomputable def globalSurfaceCurrent {N NT : ℕ} (mesh : RWGMesh N NT)
    (I : Fin N → ℂ) (r : Point3) : Fin 3 → ℂ :=
  ∑ n : Fin N, I n • toC3 ((mesh.edges n).eval r)

/-- Unfolding lemma for `globalSurfaceCurrent`. -/
theorem globalSurfaceCurrent_def {N NT : ℕ} (mesh : RWGMesh N NT)
    (I : Fin N → ℂ) (r : Point3) :
    globalSurfaceCurrent mesh I r = ∑ n : Fin N, I n • toC3 ((mesh.edges n).eval r) :=
  rfl

/-- Subdomain (array part) surface current `J_i(r) = ∑_{k ∈ E_i} I_k f_k(r)`. -/
@[expose]
noncomputable def partSurfaceCurrent {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (i : Fin P) (r : Point3) :
    Fin 3 → ℂ :=
  ∑ k : Fin (part.numEdges i), I (part.edgeIdx i k) • toC3 ((mesh.edges (part.edgeIdx i k)).eval r)

/-- Unfolding lemma for `partSurfaceCurrent`. -/
theorem partSurfaceCurrent_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (i : Fin P) (r : Point3) :
    partSurfaceCurrent part I i r =
      ∑ k : Fin (part.numEdges i),
        I (part.edgeIdx i k) • toC3 ((mesh.edges (part.edgeIdx i k)).eval r) :=
  rfl

/-- Triangle-restricted surface current of part `i` on global triangle `t`. -/
@[expose]
noncomputable def partSurfaceCurrentOnTri {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (i : Fin P) (t : Fin NT)
    (r : Point3) : Fin 3 → ℂ :=
  @ite _ (t ∈ part.triSet i ∧ r ∈ (mesh.triangles t).closedInterior)
    (Classical.propDecidable _) (partSurfaceCurrent part I i r) 0

/-- Unfolding lemma for `partSurfaceCurrentOnTri`. -/
theorem partSurfaceCurrentOnTri_def {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (i : Fin P) (t : Fin NT)
    (r : Point3) :
    partSurfaceCurrentOnTri part I i t r =
      @ite _ (t ∈ part.triSet i ∧ r ∈ (mesh.triangles t).closedInterior)
        (Classical.propDecidable _) (partSurfaceCurrent part I i r) 0 :=
  rfl

/-- **Partition of Unity for Subdomain Surface Currents**: summing `partSurfaceCurrent` over all
`P` subdomains recovers `globalSurfaceCurrent` at every point `r : Point3`. -/
theorem sum_partSurfaceCurrent_eq_global {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (r : Point3) :
    ∑ i : Fin P, partSurfaceCurrent part I i r = globalSurfaceCurrent mesh I r := by
  simp only [partSurfaceCurrent_def, globalSurfaceCurrent_def]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv part.translationEquiv
    (fun p ↦ I (part.edgeIdx p.1 p.2) • toC3 ((mesh.edges (part.edgeIdx p.1 p.2)).eval r))
    (fun n ↦ I n • toC3 ((mesh.edges n).eval r))
    (fun _ ↦ rfl)

/-- Vanishing of `partSurfaceCurrent` outside the union of supporting triangles of subdomain `i`. -/
theorem partSurfaceCurrent_eq_zero_outside_tris {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (i : Fin P) (r : Point3)
    (hr : r ∉ ⋃ t ∈ part.triSet i, (mesh.triangles t).closedInterior) :
    partSurfaceCurrent part I i r = 0 := by
  rw [partSurfaceCurrent_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot_supp : r ∉ (mesh.edges (part.edgeIdx i k)).support := by
    rw [RWGElement.support_def, mesh.triPlus_eq, mesh.triMinus_eq, Set.mem_union, not_or]
    refine ⟨fun hp ↦ hr ?_, fun hm ↦ hr ?_⟩
    · exact Set.mem_biUnion (part.plusTri_mem_triSet i k) hp
    · exact Set.mem_biUnion (part.minusTri_mem_triSet i k) hm
  rw [(mesh.edges (part.edgeIdx i k)).eval_of_notMem_support hnot_supp, toC3_zero, smul_zero]

/-- Shared-triangle current recovery when every part whose edge support contains `r` includes
triangle `t` (covering shared boundary edges between parts). -/
theorem sum_partSurfaceCurrentOnTri_eq_global_of_covered {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (t : Fin NT) (r : Point3)
    (hr : r ∈ (mesh.triangles t).closedInterior)
    (hcov : ∀ i : Fin P,
      (∃ k : Fin (part.numEdges i), r ∈ (mesh.edges (part.edgeIdx i k)).support) →
        t ∈ part.triSet i) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ t ∈ part.triSet i),
      partSurfaceCurrentOnTri part I i t r = globalSurfaceCurrent mesh I r := by
  classical
  rw [← sum_partSurfaceCurrent_eq_global part I r, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin P)) (fun i ↦ t ∈ part.triSet i)]
  have hfilt :
      ∑ i ∈ Finset.univ.filter (fun i ↦ t ∈ part.triSet i),
        partSurfaceCurrentOnTri part I i t r =
      ∑ i ∈ Finset.univ.filter (fun i ↦ t ∈ part.triSet i),
        partSurfaceCurrent part I i r := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [partSurfaceCurrentOnTri_def]
    split_ifs with h
    · rfl
    · exact False.elim (h ⟨(Finset.mem_filter.mp hi).2, hr⟩)
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (t ∈ part.triSet i)),
        partSurfaceCurrent part I i r = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot_mem : ¬ (t ∈ part.triSet i) := (Finset.mem_filter.mp hi).2
    rw [partSurfaceCurrent_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnot_supp : r ∉ (mesh.edges (part.edgeIdx i k)).support :=
      fun hsupp ↦ hnot_mem (hcov i ⟨k, hsupp⟩)
    rw [(mesh.edges (part.edgeIdx i k)).eval_of_notMem_support hnot_supp, toC3_zero, smul_zero]
  rw [hfilt, hzero, add_zero]

/-- **Shared-Triangle Surface Current Sum**: summing `partSurfaceCurrentOnTri` over all parts
containing triangle `t` recovers `globalSurfaceCurrent` on `t.closedInterior` (away from other
triangles `s ≠ t`). -/
theorem sum_partSurfaceCurrentOnTri_eq_global {N NT P : ℕ} {mesh : RWGMesh N NT}
    (part : SubdomainPartition mesh P) (I : Fin N → ℂ) (t : Fin NT) (r : Point3)
    (hr : r ∈ (mesh.triangles t).closedInterior)
    (hint : ∀ s : Fin NT, s ≠ t → r ∉ (mesh.triangles s).closedInterior) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ t ∈ part.triSet i),
      partSurfaceCurrentOnTri part I i t r = globalSurfaceCurrent mesh I r := by
  refine sum_partSurfaceCurrentOnTri_eq_global_of_covered part I t r hr fun i ⟨k, hsupp⟩ ↦ ?_
  rw [RWGElement.support_def, mesh.triPlus_eq, mesh.triMinus_eq, Set.mem_union] at hsupp
  rcases hsupp with hp | hm
  · by_cases hpt : mesh.plusTri (part.edgeIdx i k) = t
    · exact hpt ▸ part.plusTri_mem_triSet i k
    · exact False.elim (hint _ hpt hp)
  · by_cases hmt : mesh.minusTri (part.edgeIdx i k) = t
    · exact hmt ▸ part.minusTri_mem_triSet i k
    · exact False.elim (hint _ hmt hm)

/-! ### Section 4: Multiport Parameters, TARC, and Dual-Array Coupling (Section III.B–C) -/

/-- Port current matrix `\hat{I} \in \mathbb{C}^{p \times p}` obtained by extracting the rows of
`I \in \mathbb{C}^{N \times p}` indexed by `portEdges`. -/
@[expose]
def portCurrentMatrix {N p : ℕ} (I : Matrix (Fin N) (Fin p) ℂ)
    (portEdges : Fin p → Fin N) : Matrix (Fin p) (Fin p) ℂ :=
  I.submatrix portEdges id

/-- Unfolding lemma for `portCurrentMatrix`. -/
theorem portCurrentMatrix_def {N p : ℕ} (I : Matrix (Fin N) (Fin p) ℂ)
    (portEdges : Fin p → Fin N) :
    portCurrentMatrix I portEdges = I.submatrix portEdges id :=
  rfl

/-- Entry evaluation of `portCurrentMatrix`. -/
@[simp]
theorem portCurrentMatrix_apply {N p : ℕ} (I : Matrix (Fin N) (Fin p) ℂ)
    (portEdges : Fin p → Fin N) (a b : Fin p) :
    portCurrentMatrix I portEdges a b = I (portEdges a) b :=
  rfl

/-- Extraction of `portCurrentMatrix` via left multiplication by
`(portExcitationMatrix portEdges)ᵀ`. -/
theorem portCurrentMatrix_eq_transpose_mul {N p : ℕ} (I : Matrix (Fin N) (Fin p) ℂ)
    (portEdges : Fin p → Fin N) :
    portCurrentMatrix I portEdges = (portExcitationMatrix portEdges)ᵀ * I := by
  ext a b
  rw [portCurrentMatrix_apply, Matrix.mul_apply]
  simp [portExcitationMatrix_apply]

/-- Diagonal matrix `L = \mathrm{diag}(1/\ell_{i_1}, \dots, 1/\ell_{i_p})` of inverse port edge
lengths. -/
@[expose]
noncomputable def edgeLengthDiagInv {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.diagonal fun k ↦ (((mesh.edges (portEdges k)).edgeLength : ℂ)⁻¹)

/-- Unfolding lemma for `edgeLengthDiagInv`. -/
theorem edgeLengthDiagInv_def {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) :
    edgeLengthDiagInv mesh portEdges =
      Matrix.diagonal fun k ↦ (((mesh.edges (portEdges k)).edgeLength : ℂ)⁻¹) :=
  rfl

/-- Multiport admittance matrix `Y = L \hat{I} L`. -/
@[expose]
noncomputable def admittanceMatrix {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) (I : Matrix (Fin N) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  edgeLengthDiagInv mesh portEdges * portCurrentMatrix I portEdges *
    edgeLengthDiagInv mesh portEdges

/-- Unfolding lemma for `admittanceMatrix`. -/
theorem admittanceMatrix_def {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) (I : Matrix (Fin N) (Fin p) ℂ) :
    admittanceMatrix mesh portEdges I =
      edgeLengthDiagInv mesh portEdges * portCurrentMatrix I portEdges *
        edgeLengthDiagInv mesh portEdges :=
  rfl

/-- Entry evaluation of `admittanceMatrix`. -/
@[simp]
theorem admittanceMatrix_apply {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) (I : Matrix (Fin N) (Fin p) ℂ) (a b : Fin p) :
    admittanceMatrix mesh portEdges I a b =
      ((mesh.edges (portEdges a)).edgeLength : ℂ)⁻¹ * I (portEdges a) b *
        ((mesh.edges (portEdges b)).edgeLength : ℂ)⁻¹ := by
  simp [admittanceMatrix_def mesh, edgeLengthDiagInv_def mesh]

/-- Multiport reciprocity: if `Z * I = portExcitationMatrix portEdges` and `Zᵀ = Z`, then the
admittance matrix `admittanceMatrix mesh portEdges I` is complex symmetric (`Yᵀ = Y`). -/
theorem admittanceMatrix_transpose {N NT p : ℕ} (mesh : RWGMesh N NT)
    (portEdges : Fin p → Fin N) (Z : Matrix (Fin N) (Fin N) ℂ) (I : Matrix (Fin N) (Fin p) ℂ)
    (hZI : Z * I = portExcitationMatrix portEdges) (hZ : Zᵀ = Z) :
    (admittanceMatrix mesh portEdges I)ᵀ = admittanceMatrix mesh portEdges I := by
  have hIhat : (portCurrentMatrix I portEdges)ᵀ = portCurrentMatrix I portEdges := by
    rw [portCurrentMatrix_eq_transpose_mul, ← hZI, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, hZ,
      Matrix.mul_assoc]
  rw [admittanceMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, hIhat]
  have hL : (edgeLengthDiagInv mesh portEdges)ᵀ = edgeLengthDiagInv mesh portEdges := by
    ext a b
    by_cases h : a = b <;> simp [edgeLengthDiagInv_def, h, eq_comm]
  rw [hL, Matrix.mul_assoc]

/-- Multiport impedance matrix `Z_{\mathrm{port}} = Y^{-1}`. -/
@[expose]
noncomputable def portImpedanceMatrix {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Y⁻¹

/-- Unfolding lemma for `portImpedanceMatrix`. -/
theorem portImpedanceMatrix_def {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℂ) :
    portImpedanceMatrix Y = Y⁻¹ :=
  rfl

/-- Kurokawa power-wave scattering matrix
`S = D^{-1} (Z_{\mathrm{port}} - Z_0) (Z_{\mathrm{port}} + Z_0)^{-1} D` for positive real
port reference impedances `z0 : Fin p → ℝ`, where `D = \mathrm{diag}(\sqrt{z_{0,k}})`. -/
@[expose]
noncomputable def scatteringMatrix {p : ℕ} (Zport : Matrix (Fin p) (Fin p) ℂ)
    (z0 : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  let D : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun k ↦ (Real.sqrt (z0 k) : ℂ)
  let Z0 : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun k ↦ (z0 k : ℂ)
  D⁻¹ * (Zport - Z0) * (Zport + Z0)⁻¹ * D

/-- Unfolding lemma for `scatteringMatrix`. -/
theorem scatteringMatrix_def {p : ℕ} (Zport : Matrix (Fin p) (Fin p) ℂ) (z0 : Fin p → ℝ) :
    scatteringMatrix Zport z0 =
      let D : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun k ↦ (Real.sqrt (z0 k) : ℂ)
      let Z0 : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun k ↦ (z0 k : ℂ)
      D⁻¹ * (Zport - Z0) * (Zport + Z0)⁻¹ * D :=
  rfl

private theorem diagonal_const_eq_smul_one {p : ℕ} (c : ℂ) :
    Matrix.diagonal (fun _ : Fin p ↦ c) = c • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  ext a b
  by_cases h : a = b <;> simp [h]

/-- For uniform positive reference impedance `z0 = fun _ ↦ r0` (`0 < r0`), the diagonal
normalization factors cancel and
`S = (Z_{\mathrm{port}} - r_0 I) (Z_{\mathrm{port}} + r_0 I)^{-1}`. -/
theorem scatteringMatrix_uniform {p : ℕ} (Zport : Matrix (Fin p) (Fin p) ℂ)
    {r0 : ℝ} (hr0 : 0 < r0) :
    scatteringMatrix Zport (fun _ ↦ r0) =
      (Zport - (r0 : ℂ) • 1) * (Zport + (r0 : ℂ) • 1)⁻¹ := by
  rw [scatteringMatrix_def]
  dsimp only
  have hne : (Real.sqrt r0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr0)
  have hinvD :
      (Matrix.diagonal fun _ : Fin p ↦ (Real.sqrt r0 : ℂ))⁻¹ =
        Matrix.diagonal fun _ : Fin p ↦ (Real.sqrt r0 : ℂ)⁻¹ := by
    rw [Matrix.inv_eq_left_inv]
    simp [Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ hne]
  rw [hinvD, diagonal_const_eq_smul_one (Real.sqrt r0 : ℂ),
    diagonal_const_eq_smul_one (Real.sqrt r0 : ℂ)⁻¹,
    diagonal_const_eq_smul_one (r0 : ℂ)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [mul_inv_cancel₀ hne, one_smul]

/-- **Total Active Reflection Coefficient (TARC)**
`\Gamma_a^t = (\sum_{i=1}^p |b_i|^2 / \sum_{i=1}^p |a_i|^2)^{1/2}` where `b = S *ᵥ a`. -/
@[expose]
noncomputable def tarc {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℂ) : ℝ :=
  Real.sqrt ((∑ i : Fin p, ‖(S *ᵥ a) i‖ ^ 2) / (∑ i : Fin p, ‖a i‖ ^ 2))

/-- Unfolding lemma for `tarc`. -/
theorem tarc_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℂ) :
    tarc S a = Real.sqrt ((∑ i : Fin p, ‖(S *ᵥ a) i‖ ^ 2) / (∑ i : Fin p, ‖a i‖ ^ 2)) :=
  rfl

/-- `tarc` is always nonnegative. -/
theorem tarc_nonneg {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℂ) :
    0 ≤ tarc S a :=
  Real.sqrt_nonneg _

/-- Scale invariance of `tarc` under nonzero complex scaling `c • a` of the excitation vector. -/
theorem tarc_smul {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ) (a : Fin p → ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    tarc S (c • a) = tarc S a := by
  rw [tarc_def, tarc_def]
  have hnum : (∑ i : Fin p, ‖(S *ᵥ (c • a)) i‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ i : Fin p, ‖(S *ᵥ a) i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hden : (∑ i : Fin p, ‖(c • a) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : Fin p, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hcnorm : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [hnum, hden, mul_div_mul_left _ _ hcnorm]

/-- For a 1-port network (`p = 1`) and nonzero excitation `a ≠ 0`, `tarc S a = ‖S 0 0‖`. -/
theorem tarc_fin_one (S : Matrix (Fin 1) (Fin 1) ℂ) (a : Fin 1 → ℂ) (ha : a ≠ 0) :
    tarc S a = ‖S 0 0‖ := by
  have ha0 : a 0 ≠ 0 := fun h ↦ ha (funext fun i ↦ Fin.eq_zero i ▸ h)
  have hden : ‖a 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
  rw [tarc_def]
  simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, norm_mul, mul_pow,
    mul_div_cancel_right₀ _ hden, Real.sqrt_sq (norm_nonneg _)]

private theorem sum_norm_sq_eq_star_dotProduct {p : ℕ} (v : Fin p → ℂ) :
    ((∑ i : Fin p, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm ((starRingEnd ℂ) (v i)) (v i), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- **Unitary Lossless TARC Identity**: for any unitary scattering matrix (`Sᴴ * S = 1`) and
nonzero excitation `a ≠ 0`, `tarc S a = 1`. -/
theorem tarc_eq_one_of_unitary {p : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (hS : Sᴴ * S = 1) (a : Fin p → ℂ) (ha : a ≠ 0) :
    tarc S a = 1 := by
  have hdot : star (S *ᵥ a) ⬝ᵥ (S *ᵥ a) = star a ⬝ᵥ a := by
    calc
      star (S *ᵥ a) ⬝ᵥ (S *ᵥ a)
          = (star a ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ a) := by rw [Matrix.star_mulVec]
      _ = star a ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ a)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star a ⬝ᵥ ((Sᴴ * S) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
      _ = star a ⬝ᵥ (1 *ᵥ a) := by rw [hS]
      _ = star a ⬝ᵥ a := by rw [Matrix.one_mulVec]
  have hnorm_eq : (∑ i : Fin p, ‖(S *ᵥ a) i‖ ^ 2) = ∑ i : Fin p, ‖a i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [sum_norm_sq_eq_star_dotProduct, sum_norm_sq_eq_star_dotProduct, hdot]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, a i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hden_pos : 0 < ∑ i : Fin p, ‖a i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖a i‖) (Finset.mem_univ i₀))
  rw [tarc_def, hnorm_eq, div_self hden_pos.ne', Real.sqrt_one]

private theorem translateTri_zero (T : Tri3) : translateTri 0 T = T := by
  ext i
  simp

private theorem translateTri_add (d₁ d₂ : Point3) (T : Tri3) :
    translateTri d₁ (translateTri d₂ T) = translateTri (d₁ + d₂) T := by
  ext i
  simp [add_assoc]

private theorem translateRWG_zero (e : RWGElement) : translateRWG 0 e = e := by
  ext <;> simp [translateTri_zero]

private theorem translateRWG_add (d₁ d₂ : Point3) (e : RWGElement) :
    translateRWG d₁ (translateRWG d₂ e) = translateRWG (d₁ + d₂) e := by
  ext <;> simp [translateTri_add, add_assoc]

private theorem efieImpedance_translateRWG_pair (k η : ℝ) (u v : Point3) (e₁ e₂ : RWGElement) :
    efieImpedance k η (translateRWG u e₁) (translateRWG v e₂) =
      efieImpedance k η e₁ (translateRWG (v - u) e₂) := by
  calc
    efieImpedance k η (translateRWG u e₁) (translateRWG v e₂)
        = efieImpedance k η (translateRWG (-u) (translateRWG u e₁))
            (translateRWG (-u) (translateRWG v e₂)) :=
          (efieImpedance_translate k η (-u) (translateRWG u e₁) (translateRWG v e₂)).symm
    _ = efieImpedance k η e₁ (translateRWG (v - u) e₂) := by
          rw [translateRWG_add, neg_add_cancel, translateRWG_zero, translateRWG_add,
            neg_add_eq_sub]

/-- Off-diagonal mutual coupling block `A_{12}` between two disjoint `N_x × N_y` nine-component
arrays with cell pitches `(dx₁, dy₁)` and `(dx₂, dy₂)`, relative array displacement `d12`, and
interior component-5 RWG element bases `f₁ : Fin M₁ → RWGElement` and `f₂ : Fin M₂ → RWGElement`. -/
@[expose]
noncomputable def dualArrayCouplingBlock {Nx Ny M₁ M₂ : ℕ} (k η dx₁ dy₁ dx₂ dy₂ : ℝ)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement) :
    Matrix (Fin Ny × (Fin Nx × Fin M₁)) (Fin Ny × (Fin Nx × Fin M₂)) ℂ :=
  Matrix.of fun ⟨r₁, c₁, e₁⟩ ⟨r₂, c₂, e₂⟩ ↦
    efieImpedance k η
      (translateRWG (partOffset dx₁ dy₁ (ArrayPartBlock.elem r₁ c₁)) (f₁ e₁))
      (translateRWG (d12 + partOffset dx₂ dy₂ (ArrayPartBlock.elem r₂ c₂)) (f₂ e₂))

/-- Unfolding lemma for `dualArrayCouplingBlock`. -/
theorem dualArrayCouplingBlock_def {Nx Ny M₁ M₂ : ℕ} (k η dx₁ dy₁ dx₂ dy₂ : ℝ)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement) :
    dualArrayCouplingBlock (Nx := Nx) (Ny := Ny) k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂ =
      Matrix.of fun ⟨r₁, c₁, e₁⟩ ⟨r₂, c₂, e₂⟩ ↦
        efieImpedance k η
          (translateRWG (partOffset dx₁ dy₁ (ArrayPartBlock.elem r₁ c₁)) (f₁ e₁))
          (translateRWG (d12 + partOffset dx₂ dy₂ (ArrayPartBlock.elem r₂ c₂)) (f₂ e₂)) :=
  rfl

/-- Entry evaluation of `dualArrayCouplingBlock`. -/
@[simp]
theorem dualArrayCouplingBlock_apply {Nx Ny M₁ M₂ : ℕ} (k η dx₁ dy₁ dx₂ dy₂ : ℝ)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement)
    (r₁ : Fin Ny) (c₁ : Fin Nx) (e₁ : Fin M₁)
    (r₂ : Fin Ny) (c₂ : Fin Nx) (e₂ : Fin M₂) :
    dualArrayCouplingBlock (Nx := Nx) (Ny := Ny) k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂
        (r₁, c₁, e₁) (r₂, c₂, e₂) =
      efieImpedance k η
        (translateRWG (partOffset dx₁ dy₁ (ArrayPartBlock.elem r₁ c₁)) (f₁ e₁))
        (translateRWG (d12 + partOffset dx₂ dy₂ (ArrayPartBlock.elem r₂ c₂)) (f₂ e₂)) :=
  rfl

private theorem dualArrayCouplingBlock_entry_eq_of_gridDiff_eq {Nx Ny M₁ M₂ : ℕ}
    (k η dx₁ dy₁ dx₂ dy₂ : ℝ) (hdx : dx₁ = dx₂) (hdy : dy₁ = dy₂)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement)
    {r₁ r₂ r₁' r₂' : Fin Ny} {c₁ c₂ c₁' c₂' : Fin Nx} (e₁ : Fin M₁) (e₂ : Fin M₂)
    (hcol : ((c₂ : ℕ) : ℤ) - c₁ = ((c₂' : ℕ) : ℤ) - c₁')
    (hrow : ((r₂ : ℕ) : ℤ) - r₁ = ((r₂' : ℕ) : ℤ) - r₁') :
    dualArrayCouplingBlock (Nx := Nx) (Ny := Ny) k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂
        (r₁, c₁, e₁) (r₂, c₂, e₂) =
      dualArrayCouplingBlock (Nx := Nx) (Ny := Ny) k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂
        (r₁', c₁', e₁) (r₂', c₂', e₂) := by
  subst hdx hdy
  simp only [dualArrayCouplingBlock_apply, efieImpedance_translateRWG_pair]
  have hdisp :
      (d12 + partOffset dx₁ dy₁ (ArrayPartBlock.elem r₂ c₂)) -
        partOffset dx₁ dy₁ (ArrayPartBlock.elem r₁ c₁) =
      (d12 + partOffset dx₁ dy₁ (ArrayPartBlock.elem r₂' c₂')) -
        partOffset dx₁ dy₁ (ArrayPartBlock.elem r₁' c₁') := by
    rw [add_sub_assoc, add_sub_assoc]
    congr 1
    apply partOffset_sub_eq_of_gridDiff_eq
    · simp only [partCol_elem]
      omega
    · simp only [partRow_elem]
      omega
  rw [hdisp]

/-- **Outer-Level Block Toeplitz Structure of Dual-Array Coupling**: when two displaced
`N_x × N_y` arrays have matched cell pitches (`dx₁ = dx₂`, `dy₁ = dy₂`), `dualArrayCouplingBlock`
is block Toeplitz along the `y`-row block level `Fin Ny`. -/
theorem isBlockToeplitz_dualArrayCoupling {Nx Ny M₁ M₂ : ℕ}
    (k η dx₁ dy₁ dx₂ dy₂ : ℝ) (hdx : dx₁ = dx₂) (hdy : dy₁ = dy₂)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement) :
    Matrix.IsBlockToeplitz
      (dualArrayCouplingBlock (Nx := Nx) (Ny := Ny) k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂) := by
  intro r₁ r₂ r₁' r₂' ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ heq
  exact dualArrayCouplingBlock_entry_eq_of_gridDiff_eq k η dx₁ dy₁ dx₂ dy₂ hdx hdy
    d12 f₁ f₂ e₁ e₂ rfl (by omega)

/-- **Inner-Level Block Toeplitz Structure of Dual-Array Coupling**: for any fixed `y`-row pair
`(r₁, r₂)`, the `(r₁, r₂)` subblock of `dualArrayCouplingBlock` is block Toeplitz along the
`x`-column block level `Fin Nx`. -/
theorem isBlockToeplitz_dualArrayCouplingInner {Nx Ny M₁ M₂ : ℕ}
    (k η dx₁ dy₁ dx₂ dy₂ : ℝ) (hdx : dx₁ = dx₂) (hdy : dy₁ = dy₂)
    (d12 : Point3) (f₁ : Fin M₁ → RWGElement) (f₂ : Fin M₂ → RWGElement)
    (r₁ r₂ : Fin Ny) :
    Matrix.IsBlockToeplitz
      (Matrix.of fun (p : Fin Nx × Fin M₁) (q : Fin Nx × Fin M₂) ↦
        dualArrayCouplingBlock (Nx := Nx) (Ny := Ny)
          k η dx₁ dy₁ dx₂ dy₂ d12 f₁ f₂ (r₁, p) (r₂, q)) := by
  intro c₁ c₂ c₁' c₂' e₁ e₂ heq
  exact dualArrayCouplingBlock_entry_eq_of_gridDiff_eq k η dx₁ dy₁ dx₂ dy₂ hdx hdy
    d12 f₁ f₂ e₁ e₂ (by omega) rfl

/-! ### Section 5: Concrete Non-Degenerate Intended-Domain Benchmarks -/

/-- Concrete 2-port Schur complement linear system witness over `ℂ`. -/
theorem benchmark_schur_solve_2port :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![4, 1; 1, 4]
    let B : Matrix (Fin 1) (Fin 2) ℂ := !![1, 2]
    let C : Matrix (Fin 1) (Fin 1) ℂ := !![3]
    let V1 : Matrix (Fin 2) (Fin 2) ℂ := portExcitationMatrix ![0, 1]
    let U : Matrix (Fin 2) (Fin 2) ℂ := (15 : ℂ)⁻¹ • !![4, -1; -1, 4]
    let F : Matrix (Fin 2) (Fin 1) ℂ := (15 : ℂ)⁻¹ • !![2; 7]
    let I2 : Matrix (Fin 1) (Fin 2) ℂ := !![-(2 / 29), -(7 / 29)]
    let I1 : Matrix (Fin 2) (Fin 2) ℂ := U - F * I2
    Matrix.fromBlocks A Bᵀ B C * Matrix.fromBlocks I1 (0 : Matrix (Fin 2) (Fin 2) ℂ) I2 0 =
      Matrix.fromBlocks V1 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  intro A B C V1 U F I2 I1
  apply schur_block_solve A B C V1 U I1 F I2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, A, U, V1, portExcitationMatrix_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, A, F, B, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  · ext i j
    fin_cases i
    fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, C, B, F, I2, U,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      norm_num
  · rfl

/-- Concrete far-field translation witness on `unitBowtieRWG` along the broadside `+z` axis. -/
theorem benchmark_unitBowtieRWG_farField (k : ℝ) (d : Point3) :
    let rHat : Point3 := !₂[(0 : ℝ), 0, 1]
    let eTau : Fin 3 → ℂ := ![1, 0, 0]
    dotProduct (toC3 rHat) (toC3 rHat) = 1 ∧
      dotProduct eTau (toC3 rHat) = 0 ∧
      basisFarFieldTensor k rHat eTau (translateRWG d unitBowtieRWG) =
        Complex.exp (Complex.I * (k : ℂ) * (⟪rHat, d⟫ : ℂ)) *
          basisFarFieldTensor k rHat eTau unitBowtieRWG := by
  intro rHat eTau
  refine ⟨?_, ?_, basisFarFieldTensor_translate k rHat eTau d unitBowtieRWG⟩
  · simp [rHat, dotProduct, Fin.sum_univ_three]
  · simp [rHat, eTau, dotProduct, Fin.sum_univ_three]

/-- Concrete shared-triangle current recovery on `twoSubdomainMesh` and `twoSubdomainPart` for
the shared middle triangle `1`, including points on the shared boundary edge `(0, 1/2, 0)`. -/
theorem benchmark_twoSubdomainPart_sharedCurrent (I : Fin 2 → ℂ) (r : Point3)
    (hr : r ∈ (twoSubdomainMesh.triangles 1).closedInterior) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ (1 : Fin 3) ∈ twoSubdomainPart.triSet i),
      partSurfaceCurrentOnTri twoSubdomainPart I i 1 r =
        globalSurfaceCurrent twoSubdomainMesh I r := by
  refine sum_partSurfaceCurrentOnTri_eq_global_of_covered twoSubdomainPart I 1 r hr fun i _ ↦ ?_
  fin_cases i
  · have h0 := twoSubdomainPart.minusTri_mem_triSet 0 0
    rw [twoSubdomainMesh_minusTri] at h0
    exact h0
  · have h1 := twoSubdomainPart.plusTri_mem_triSet 1 0
    rw [twoSubdomainMesh_plusTri] at h1
    exact h1

/-- Concrete 1-port reactive network witness verifying `scatteringMatrix_uniform` and
`tarc_eq_one_of_unitary`. -/
theorem benchmark_onePort_reactive_tarc :
    let Zport : Matrix (Fin 1) (Fin 1) ℂ := !![50 * Complex.I]
    let S := scatteringMatrix Zport (fun _ ↦ 50)
    S = !![(Complex.I - 1) / (Complex.I + 1)] ∧ tarc S ![1] = 1 := by
  intro Zport S
  have hS : S = !![(Complex.I - 1) / (Complex.I + 1)] := by
    rw [show S = scatteringMatrix Zport (fun _ ↦ 50) from rfl,
      scatteringMatrix_uniform Zport (by norm_num : (0 : ℝ) < 50)]
    have hinv : (Zport + ((50 : ℝ) : ℂ) • 1)⁻¹ = !![((50 * Complex.I + 50 : ℂ))⁻¹] := by
      rw [Matrix.inv_eq_left_inv]
      ext a b
      fin_cases a
      fin_cases b
      have hne : (50 * Complex.I + 50 : ℂ) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
      simp [Matrix.mul_apply, Zport, inv_mul_cancel₀ hne]
    rw [hinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Zport]
    have hne : (Complex.I + 1 : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
    field_simp [hne]
  refine ⟨hS, ?_⟩
  rw [hS, tarc_fin_one _ ![1] (by intro h; have h0 := congrFun h 0; simp at h0)]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, norm_div]
  have hnorm : ‖Complex.I - 1‖ = ‖Complex.I + 1‖ := by
    rw [← Complex.norm_conj, ← norm_neg]
    congr 1
    simp [sub_eq_add_neg, add_comm]
  have hne : ‖Complex.I + 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    have him := congrArg Complex.im h
    simp at him
  rw [hnorm, div_self hne]

/-- Concrete $2 \times 2$ dual-array coupling witness using `unitBowtieRWG` with matched pitches
`dx = 2`, `dy = 2` and array displacement `d12 = !₂[5, 0, 0]`. -/
theorem benchmark_dualArray_2x2_toeplitz (k η : ℝ) :
    let f : Fin 1 → RWGElement := ![unitBowtieRWG]
    let A12 := dualArrayCouplingBlock (Nx := 2) (Ny := 2) k η 2 2 2 2 !₂[5, 0, 0] f f
    Matrix.IsBlockToeplitz A12 ∧
      ∀ r₁ r₂ : Fin 2,
        Matrix.IsBlockToeplitz
          (Matrix.of fun (p : Fin 2 × Fin 1) (q : Fin 2 × Fin 1) ↦ A12 (r₁, p) (r₂, q)) :=
  ⟨isBlockToeplitz_dualArrayCoupling k η 2 2 2 2 rfl rfl !₂[5, 0, 0] _ _,
   fun r₁ r₂ ↦ isBlockToeplitz_dualArrayCouplingInner k η 2 2 2 2 rfl rfl !₂[5, 0, 0] _ _ r₁ r₂⟩

end Papers.arxiv_2506_04710

end
