module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Nemirovsky, Lee Peleg, Amit Ben
   Kish, Yotam Shapira, "Reduced constant-cost implementations of Clifford operations using
   global interactions", arXiv:2510.13761, https://arxiv.org/abs/2510.13761. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Papers.arxiv_2510_13761.TausskyFactorization

/-!
# Binary Symplectic Decompositions for CNOT and Clifford Circuits

This module formalizes the binary symplectic formalism over `ZMod 2` developed in
`arXiv:2510.13761` (`main.tex:105-225` and Supplemental Material Section 1, `main.tex:261-555`),
working directly in Mathlib's canonical symplectic group `Matrix.symplecticGroup (Fin n) (ZMod 2)`.

## Main definitions

- `Papers.arxiv_2510_13761.sympOmega`: the standard `2n × 2n` symplectic form matrix `Ω`
  (Eq. (4), `main.tex:107`), equal to `Matrix.J (Fin n) (ZMod 2)` over `ZMod 2`.
- `Papers.arxiv_2510_13761.sympZ`, `Papers.arxiv_2510_13761.sympX`: symplectic matrices of
  generalized `Z`-type and `X`-type multiqubit gates (Eq. (8), `main.tex:151-159`).
- `Papers.arxiv_2510_13761.sympCX`, `Papers.arxiv_2510_13761.sympCNOT`: block-diagonal
  symplectic matrices of linear reversible (`-CX-`) and `CNOT` gates (Eqs. (9)–(10),
  `main.tex:165-177`).
- `Papers.arxiv_2510_13761.sympHadLayer`: symplectic matrix of a single-qubit Hadamard layer
  acting on a subset `J : Finset (Fin n)` of qubits.

## Main results

- `Papers.arxiv_2510_13761.sympCX_mem_symplecticGroup_iff`: `sympCX A B` is symplectic iff
  `Bᵀ * A = 1 ∧ Aᵀ * B = 1` (Eq. (12), `main.tex:185`).
- `Papers.arxiv_2510_13761.sympCX_eq_five_XZXZX`: five-factor `X-Z-X-Z-X` symplectic identity
  (Eq. (13), `main.tex:194-195`; SM steps 1–6, `main.tex:295-413`).
- `Papers.arxiv_2510_13761.sympCX_eq_five_ZXZXZ`: five-factor `Z-X-Z-X-Z` symplectic identity
  (Eq. (14), `main.tex:202-203`; SM steps 1–6, `main.tex:427-555`).
- `Papers.arxiv_2510_13761.exists_sympCX_five_XZXZX` and
  `Papers.arxiv_2510_13761.exists_sympCX_five_ZXZXZ`: universal five-gate symplectic
  decompositions for every linear reversible layer via Taussky–Zassenhaus factorization.
- `Papers.arxiv_2510_13761.sympCX_eq_three_entangling_of_isSymm`: symmetric `B` reduction to
  three nontrivial multiqubit layers plus diagonal single-qubit layers (`main.tex:225`).
- `Papers.arxiv_2510_13761.exists_symp_bravyiMaslov_decomp`: Bruhat/Bravyi–Maslov normal form
  `-L-CX-CZ-L-CZ-L-` for every binary symplectic matrix (Eq. (2), `main.tex:91`).
- `Papers.arxiv_2510_13761.exists_symp_six_mq_decomp`: six-multiqubit-layer symplectic
  decomposition for every element of `Matrix.symplecticGroup (Fin n) (ZMod 2)` (`main.tex:93, 223`).
- `Papers.arxiv_2510_13761.main_text_order_B_eq_S1_S2_counterexample`,
  `Papers.arxiv_2510_13761.literal_eqMagic2_swapped_S2_counterexample`, and
  `Papers.arxiv_2510_13761.literal_eqMagic2_alter_swapped_S2_counterexample`: concrete `n = 2`
  counterexamples documenting the main-text factor-order typo (`main.tex:190`) and swapped `S₂`
  arguments in literal Eqs. (15) and (16) (`main.tex:209, 217`).
-/

public section

namespace Papers.arxiv_2510_13761

open scoped Matrix

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_neg (a : ZMod 2) : -a = a := by
  revert a; decide

private lemma matrix_zmod2_add_self {α β : Type*} (M : Matrix α β (ZMod 2)) : M + M = 0 := by
  ext i j; exact zmod2_add_self (M i j)

private lemma matrix_zmod2_neg {α β : Type*} (M : Matrix α β (ZMod 2)) : -M = M := by
  ext i j; exact zmod2_neg (M i j)

private lemma matrix_zmod2_add_cancel_left {α β : Type*} (A B : Matrix α β (ZMod 2)) :
    A + (A + B) = B := by
  rw [← add_assoc, matrix_zmod2_add_self, zero_add]

private lemma matrix_zmod2_add_cancel_right {α β : Type*} (A B : Matrix α β (ZMod 2)) :
    A + B + B = A := by
  rw [add_assoc, matrix_zmod2_add_self, add_zero]

private lemma isUnit_of_mul_eq_one_matrix {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : A * B = 1) : IsUnit A ∧ IsUnit B := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)),
    (Matrix.isUnit_iff_isUnit_det B).mpr
      (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet))⟩

private lemma matrix_inv_one {n : ℕ} : (1 : Matrix (Fin n) (Fin n) (ZMod 2))⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

section SymplecticDefinitions

/-- Standard symplectic form matrix `Ω = [[0, -I], [I, 0]]` over `ZMod 2` (`main.tex:107`). -/
def sympOmega (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Over `ZMod 2`, `sympOmega n` coincides with Mathlib's `Matrix.J (Fin n) (ZMod 2)`. -/
@[simp]
theorem sympOmega_eq_J (n : ℕ) : sympOmega n = Matrix.J (Fin n) (ZMod 2) := by
  rw [sympOmega, Matrix.J, matrix_zmod2_neg]

/-- `sympOmega n` is symmetric over `ZMod 2`. -/
theorem sympOmega_transpose (n : ℕ) : (sympOmega n)ᵀ = sympOmega n := by
  rw [sympOmega, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.transpose_neg, Matrix.transpose_one, matrix_zmod2_neg]

/-- `sympOmega n` is an involution over `ZMod 2`. -/
theorem sympOmega_mul_self (n : ℕ) : sympOmega n * sympOmega n = 1 := by
  rw [sympOmega, matrix_zmod2_neg, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Membership in `Matrix.symplecticGroup (Fin n) (ZMod 2)` is equivalent to the paper's symplectic
condition `Sᵀ * Ω * S = Ω` (Eq. (5), `main.tex:114`). -/
theorem mem_symplecticGroup_iff_transpose_mul_sympOmega_mul {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) :
    S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ↔ Sᵀ * sympOmega n * S = sympOmega n := by
  rw [← SymplecticGroup.transpose_mem_iff, SymplecticGroup.mem_iff, sympOmega_eq_J,
    Matrix.transpose_transpose]

/-- Symplectic matrix `[[I, 0], [ξ, I]]` of a `Z`-type multiqubit gate `GCZ(ξ)` (Eq. (8),
`main.tex:151`). -/
def sympZ {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 1 0 ξ 1

/-- Symplectic matrix `[[I, ξ], [0, I]]` of an `X`-type multiqubit gate `GCX(ξ)` (Eq. (8),
`main.tex:156`). -/
def sympX {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 1 ξ 0 1

/-- Block-diagonal symplectic matrix `[[A, 0], [0, B]]` of a linear reversible `-CX-` layer
(Eq. (10), `main.tex:173`). -/
def sympCX {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks A 0 0 B

/-- Symplectic matrix `[[I + E_{j,i}, 0], [0, I + E_{i,j}]]` of `CNOT_{i → j}` (Eq. (9),
`main.tex:165`). -/
def sympCNOT {n : ℕ} (i j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  sympCX (1 + Matrix.single j i (1 : ZMod 2)) (1 + Matrix.single i j (1 : ZMod 2))

/-- Diagonal indicator matrix of a qubit subset `J : Finset (Fin n)` over `ZMod 2`. -/
def diagMask {n : ℕ} (J : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.diagonal fun k ↦ if k ∈ J then 1 else 0

/-- Symplectic matrix of a single-qubit Hadamard layer acting on the qubits in `J`. -/
def sympHadLayer {n : ℕ} (J : Finset (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks (1 + diagMask J) (diagMask J) (diagMask J) (1 + diagMask J)

@[simp]
theorem sympZ_apply_inl_inl {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympZ ξ (.inl i) (.inl j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  simp [sympZ]

@[simp]
theorem sympZ_apply_inl_inr {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympZ ξ (.inl i) (.inr j) = 0 := by
  simp [sympZ]

@[simp]
theorem sympZ_apply_inr_inl {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympZ ξ (.inr i) (.inl j) = ξ i j := by
  simp [sympZ]

@[simp]
theorem sympZ_apply_inr_inr {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympZ ξ (.inr i) (.inr j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  simp [sympZ]

@[simp]
theorem sympX_apply_inl_inl {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympX ξ (.inl i) (.inl j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  simp [sympX]

@[simp]
theorem sympX_apply_inl_inr {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympX ξ (.inl i) (.inr j) = ξ i j := by
  simp [sympX]

@[simp]
theorem sympX_apply_inr_inl {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympX ξ (.inr i) (.inl j) = 0 := by
  simp [sympX]

@[simp]
theorem sympX_apply_inr_inr {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympX ξ (.inr i) (.inr j) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j := by
  simp [sympX]

@[simp]
theorem sympCX_apply_inl_inl {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympCX A B (.inl i) (.inl j) = A i j := by
  simp [sympCX]

@[simp]
theorem sympCX_apply_inl_inr {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympCX A B (.inl i) (.inr j) = 0 := by
  simp [sympCX]

@[simp]
theorem sympCX_apply_inr_inl {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympCX A B (.inr i) (.inl j) = 0 := by
  simp [sympCX]

@[simp]
theorem sympCX_apply_inr_inr {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    sympCX A B (.inr i) (.inr j) = B i j := by
  simp [sympCX]

/-- Explicit block-diagonal form of `sympCNOT i j`. -/
theorem sympCNOT_eq_sympCX {n : ℕ} (i j : Fin n) :
    sympCNOT i j =
      sympCX (1 + Matrix.single j i (1 : ZMod 2)) (1 + Matrix.single i j (1 : ZMod 2)) := by
  rfl

@[simp]
theorem diagMask_apply {n : ℕ} (J : Finset (Fin n)) (i j : Fin n) :
    diagMask J i j = if i = j then (if i ∈ J then 1 else 0) else 0 := by
  simp [diagMask, Matrix.diagonal_apply]

@[simp]
theorem sympHadLayer_apply_inl_inl {n : ℕ} (J : Finset (Fin n)) (i j : Fin n) :
    sympHadLayer J (.inl i) (.inl j) =
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j + diagMask J i j := by
  simp [sympHadLayer]

@[simp]
theorem sympHadLayer_apply_inl_inr {n : ℕ} (J : Finset (Fin n)) (i j : Fin n) :
    sympHadLayer J (.inl i) (.inr j) = diagMask J i j := by
  simp [sympHadLayer]

@[simp]
theorem sympHadLayer_apply_inr_inl {n : ℕ} (J : Finset (Fin n)) (i j : Fin n) :
    sympHadLayer J (.inr i) (.inl j) = diagMask J i j := by
  simp [sympHadLayer]

@[simp]
theorem sympHadLayer_apply_inr_inr {n : ℕ} (J : Finset (Fin n)) (i j : Fin n) :
    sympHadLayer J (.inr i) (.inr j) =
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j + diagMask J i j := by
  simp [sympHadLayer]

@[simp]
theorem sympZ_zero (n : ℕ) : sympZ (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp [sympZ, Matrix.fromBlocks_one]

@[simp]
theorem sympX_zero (n : ℕ) : sympX (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp [sympX, Matrix.fromBlocks_one]

/-- Merging two consecutive `Z`-type multiqubit symplectic matrices adds their coupling matrices
modulo 2 (`main.tex:408`). -/
@[simp]
theorem sympZ_mul {n : ℕ} (ξ₁ ξ₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympZ ξ₁ * sympZ ξ₂ = sympZ (ξ₁ + ξ₂) := by
  simp [sympZ, Matrix.fromBlocks_multiply]

/-- Merging two consecutive `X`-type multiqubit symplectic matrices adds their coupling matrices
modulo 2 (`main.tex:408`). -/
@[simp]
theorem sympX_mul {n : ℕ} (ξ₁ ξ₂ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympX ξ₁ * sympX ξ₂ = sympX (ξ₁ + ξ₂) := by
  simp [sympX, Matrix.fromBlocks_multiply, add_comm]

/-- Every `sympZ ξ` is its own inverse over `ZMod 2` (`main.tex:414`). -/
theorem sympZ_mul_self {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympZ ξ * sympZ ξ = 1 := by
  rw [sympZ_mul, matrix_zmod2_add_self, sympZ_zero]

/-- Every `sympX ξ` is its own inverse over `ZMod 2`. -/
theorem sympX_mul_self {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympX ξ * sympX ξ = 1 := by
  rw [sympX_mul, matrix_zmod2_add_self, sympX_zero]

/-- `sympZ ξ` belongs to `Matrix.symplecticGroup (Fin n) (ZMod 2)` iff `ξ` is symmetric. -/
theorem sympZ_mem_symplecticGroup_iff {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympZ ξ ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ↔ ξ.IsSymm := by
  rw [mem_symplecticGroup_iff_transpose_mul_sympOmega_mul, sympZ, sympOmega, matrix_zmod2_neg,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_inj, and_true]
  constructor
  · intro h
    calc ξᵀ = ξᵀ + (ξ + ξ) := by rw [matrix_zmod2_add_self, add_zero]
      _ = (ξᵀ + ξ) + ξ := (add_assoc _ _ _).symm
      _ = 0 + ξ := by rw [h]
      _ = ξ := zero_add ξ
  · intro h
    rw [h.eq, matrix_zmod2_add_self]

/-- `sympX ξ` belongs to `Matrix.symplecticGroup (Fin n) (ZMod 2)` iff `ξ` is symmetric. -/
theorem sympX_mem_symplecticGroup_iff {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympX ξ ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ↔ ξ.IsSymm := by
  rw [mem_symplecticGroup_iff_transpose_mul_sympOmega_mul, sympX, sympOmega, matrix_zmod2_neg,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_inj, true_and]
  constructor
  · intro h
    calc ξᵀ = ξᵀ + (ξ + ξ) := by rw [matrix_zmod2_add_self, add_zero]
      _ = (ξᵀ + ξ) + ξ := (add_assoc _ _ _).symm
      _ = 0 + ξ := by rw [add_comm ξᵀ ξ, h]
      _ = ξ := zero_add ξ
  · intro h
    rw [h.eq, matrix_zmod2_add_self]

/-- Characterization of block-diagonal symplectic matrices (Eq. (12),
`main.tex:185`): `sympCX A B` is symplectic iff `Bᵀ * A = 1` (equivalently `Aᵀ * B = 1`). -/
theorem sympCX_mem_symplecticGroup_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympCX A B ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) ↔ Bᵀ * A = 1 ∧ Aᵀ * B = 1 := by
  rw [mem_symplecticGroup_iff_transpose_mul_sympOmega_mul, sympCX, sympOmega, matrix_zmod2_neg,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_inj, and_comm]

/-- For `i ≠ j`, `sympCNOT i j` belongs to `Matrix.symplecticGroup (Fin n) (ZMod 2)`
(Eq. (9), `main.tex:165`). -/
theorem sympCNOT_mem_symplecticGroup {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    sympCNOT i j ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [sympCNOT, sympCX_mem_symplecticGroup_iff]
  have hsq : Matrix.single j i (1 : ZMod 2) * Matrix.single j i (1 : ZMod 2) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : j = a ∧ i = k
    · have hjk : j ≠ k := fun h ↦ hij (h1.2.trans h.symm)
      simp [hjk]
    · simp only [h1, ↓reduceIte, zero_mul]
  have hBA : (1 + Matrix.single i j (1 : ZMod 2))ᵀ * (1 + Matrix.single j i (1 : ZMod 2)) = 1 := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, mul_add, add_mul,
      add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq, add_zero, add_assoc,
      matrix_zmod2_add_self, add_zero]
  refine ⟨hBA, ?_⟩
  have := congrArg Matrix.transpose hBA
  simpa [Matrix.transpose_mul, Matrix.transpose_one] using this

@[simp]
theorem diagMask_transpose {n : ℕ} (J : Finset (Fin n)) : (diagMask J)ᵀ = diagMask J :=
  Matrix.diagonal_transpose _

@[simp]
theorem diagMask_mul_self {n : ℕ} (J : Finset (Fin n)) : diagMask J * diagMask J = diagMask J := by
  ext i j
  simp only [diagMask, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

@[simp]
theorem diagMask_univ (n : ℕ) : diagMask (Finset.univ : Finset (Fin n)) = 1 := by
  ext i j
  simp [diagMask, Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem sympHadLayer_univ (n : ℕ) :
    sympHadLayer (Finset.univ : Finset (Fin n)) = sympOmega n := by
  simp [sympHadLayer, sympOmega, matrix_zmod2_neg, matrix_zmod2_add_self]

/-- Every Hadamard layer matrix is symmetric and involutive, hence symplectic. -/
@[simp]
theorem sympHadLayer_transpose {n : ℕ} (J : Finset (Fin n)) :
    (sympHadLayer J)ᵀ = sympHadLayer J := by
  simp [sympHadLayer, Matrix.fromBlocks_transpose]

/-- Every Hadamard layer matrix is an involution over `ZMod 2`. -/
@[simp]
theorem sympHadLayer_mul_self {n : ℕ} (J : Finset (Fin n)) :
    sympHadLayer J * sympHadLayer J = 1 := by
  rw [sympHadLayer, Matrix.fromBlocks_multiply]
  have h1 : (1 + diagMask J) * (1 + diagMask J) + diagMask J * diagMask J = 1 := by
    simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, diagMask_mul_self]
    rw [add_assoc (1 + diagMask J), matrix_zmod2_add_self, zero_add, add_assoc,
      matrix_zmod2_add_self, add_zero]
  have h2 : (1 + diagMask J) * diagMask J + diagMask J * (1 + diagMask J) = 0 := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, diagMask_mul_self,
      matrix_zmod2_add_self, add_zero]
  rw [h1, h2, add_comm (diagMask J * (1 + diagMask J)), h2,
    add_comm (diagMask J * diagMask J), h1, Matrix.fromBlocks_one]

/-- Every Hadamard layer matrix belongs to `Matrix.symplecticGroup (Fin n) (ZMod 2)`. -/
theorem sympHadLayer_mem_symplecticGroup {n : ℕ} (J : Finset (Fin n)) :
    sympHadLayer J ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) := by
  rw [mem_symplecticGroup_iff_transpose_mul_sympOmega_mul, sympHadLayer_transpose, sympHadLayer,
    sympOmega, matrix_zmod2_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hdiag : (1 + diagMask J) * diagMask J = 0 := by
    rw [add_mul, Matrix.one_mul, diagMask_mul_self, matrix_zmod2_add_self]
  have hdiag' : diagMask J * (1 + diagMask J) = 0 := by
    rw [mul_add, Matrix.mul_one, diagMask_mul_self, matrix_zmod2_add_self]
  have h1 : (1 + diagMask J) * (1 + diagMask J) + diagMask J * diagMask J = 1 := by
    simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, diagMask_mul_self]
    rw [add_assoc (1 + diagMask J), matrix_zmod2_add_self, zero_add, add_assoc,
      matrix_zmod2_add_self, add_zero]
  have h1' : diagMask J * diagMask J + (1 + diagMask J) * (1 + diagMask J) = 1 := by
    rw [add_comm, h1]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add, hdiag, hdiag', h1, h1']

/-- Conjugating `sympZ ξ` by the all-qubit Hadamard layer `H^{⊗ n}` produces `sympX ξ`
(`main.tex:85`). -/
theorem sympHadLayer_univ_conj_sympZ {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympHadLayer Finset.univ * sympZ ξ * sympHadLayer Finset.univ = sympX ξ := by
  rw [sympHadLayer_univ, sympOmega, matrix_zmod2_neg, sympZ, sympX, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Conjugating `sympX ξ` by the all-qubit Hadamard layer `H^{⊗ n}` produces `sympZ ξ`. -/
theorem sympHadLayer_univ_conj_sympX {n : ℕ} (ξ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    sympHadLayer Finset.univ * sympX ξ * sympHadLayer Finset.univ = sympZ ξ := by
  rw [sympHadLayer_univ, sympOmega, matrix_zmod2_neg, sympZ, sympX, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Composition of two Hadamard layers is the Hadamard layer on the symmetric difference of their
qubit sets. -/
theorem sympHadLayer_mul {n : ℕ} (J₁ J₂ : Finset (Fin n)) :
    sympHadLayer J₁ * sympHadLayer J₂ = sympHadLayer (symmDiff J₁ J₂) := by
  rw [sympHadLayer, sympHadLayer, sympHadLayer, Matrix.fromBlocks_multiply]
  have hd : diagMask J₁ + diagMask J₂ = diagMask (symmDiff J₁ J₂) := by
    ext i j
    simp only [Matrix.add_apply, diagMask, Matrix.diagonal_apply, Finset.mem_symmDiff]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp [h1, h2, zmod2_add_self]
    · simp [hij]
  have hcomm : diagMask J₁ * diagMask J₂ = diagMask J₂ * diagMask J₁ := by
    ext i j
    simp only [diagMask, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, mul_comm]
  have hA : (1 + diagMask J₁) * (1 + diagMask J₂) + diagMask J₁ * diagMask J₂ =
      1 + diagMask (symmDiff J₁ J₂) := by
    simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one]
    rw [add_assoc (1 + diagMask J₁), add_assoc (diagMask J₂), matrix_zmod2_add_self, add_zero,
      add_assoc 1, hd]
  have hB : (1 + diagMask J₁) * diagMask J₂ + diagMask J₁ * (1 + diagMask J₂) =
      diagMask (symmDiff J₁ J₂) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, ← hd]
    rw [add_comm (diagMask J₂), add_assoc (diagMask J₁ * diagMask J₂),
      add_comm (diagMask J₂) (diagMask J₁ + _), ← add_assoc,
      add_comm (diagMask J₁ * diagMask J₂), add_assoc (diagMask J₁),
      matrix_zmod2_add_self, add_zero]
  rw [hA, hB, add_comm (diagMask J₁ * (1 + diagMask J₂)), hB,
    add_comm (diagMask J₁ * diagMask J₂), hA]

end SymplecticDefinitions

section FiveGateDecompositions

/-- **Eq. (13)** (`main.tex:194-195` and Supplemental Material steps 1–6,
`main.tex:295-413`): given invertible matrices `S₁, S₂` over `ZMod 2` with `B = S₂ * S₁` and
`S₁ * S₂ * A = 1`, the block-diagonal symplectic matrix `sympCX A B` equals the five-factor
`X-Z-X-Z-X` product
`sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹ * sympX S₁`. -/
theorem sympCX_eq_five_XZXZX {n : ℕ} {A B S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS₁_u : IsUnit S₁) (hS₂_u : IsUnit S₂) (hB : B = S₂ * S₁) (hS₁S₂A : S₁ * S₂ * A = 1) :
    sympCX A B =
      sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹ * sympX S₁ := by
  have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_u
  have hS₂_det : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_u
  have hS₁_inv_mul : S₁⁻¹ * S₁ = 1 := Matrix.nonsing_inv_mul S₁ hS₁_det
  have hS₁_mul_inv : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁ hS₁_det
  have hS₂_inv_mul : S₂⁻¹ * S₂ = 1 := Matrix.nonsing_inv_mul S₂ hS₂_det
  have hS₂_mul_inv : S₂ * S₂⁻¹ = 1 := Matrix.mul_nonsing_inv S₂ hS₂_det
  have hS₂A : S₂ * A = S₁⁻¹ := by
    calc S₂ * A = 1 * (S₂ * A) := (Matrix.one_mul _).symm
      _ = (S₁⁻¹ * S₁) * (S₂ * A) := by rw [hS₁_inv_mul]
      _ = S₁⁻¹ * (S₁ * S₂ * A) := by simp only [Matrix.mul_assoc]
      _ = S₁⁻¹ * 1 := by rw [hS₁S₂A]
      _ = S₁⁻¹ := Matrix.mul_one _
  have hA : A = S₂⁻¹ * S₁⁻¹ := by
    calc A = 1 * A := (Matrix.one_mul _).symm
      _ = (S₂⁻¹ * S₂) * A := by rw [hS₂_inv_mul]
      _ = S₂⁻¹ * (S₂ * A) := Matrix.mul_assoc _ _ _
      _ = S₂⁻¹ * S₁⁻¹ := by rw [hS₂A]
  -- Supplemental Material steps 2–6 (`main.tex:307-392`), reassembled via involutivity:
  have hstep2 : sympX S₂⁻¹ * sympCX A B = Matrix.fromBlocks A S₁ 0 (S₂ * S₁) := by
    rw [sympX, sympCX, hB, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      ← Matrix.mul_assoc, hS₂_inv_mul]
  have hstep3 : sympZ S₂ * (sympX S₂⁻¹ * sympCX A B) = Matrix.fromBlocks A S₁ S₁⁻¹ 0 := by
    rw [hstep2, sympZ, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, hS₂A,
      matrix_zmod2_add_self]
  have hstep4 : sympX S₂⁻¹ * (sympZ S₂ * (sympX S₂⁻¹ * sympCX A B)) =
      Matrix.fromBlocks 0 S₁ S₁⁻¹ 0 := by
    rw [hstep3, sympX, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← hA,
      matrix_zmod2_add_self]
  have hstep5 : sympX S₁ * (sympX S₂⁻¹ * (sympZ S₂ * (sympX S₂⁻¹ * sympCX A B))) =
      Matrix.fromBlocks 1 S₁ S₁⁻¹ 0 := by
    rw [hstep4, sympX, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hS₁_mul_inv]
  have hstep6 :
      sympZ S₁⁻¹ * (sympX S₁ * (sympX S₂⁻¹ * (sympZ S₂ * (sympX S₂⁻¹ * sympCX A B)))) =
        sympX S₁ := by
    rw [hstep5, sympZ, sympX, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero,
      matrix_zmod2_add_self, hS₁_inv_mul]
  -- Invert the left factors using `sympX_mul_self` and `sympZ_mul_self`:
  have hmerge : sympX S₁ * sympX S₂⁻¹ = sympX (S₂⁻¹ + S₁) := by
    rw [sympX_mul, add_comm]
  have hleft :
      sympZ S₁⁻¹ * sympX (S₂⁻¹ + S₁) * sympZ S₂ * sympX S₂⁻¹ * sympCX A B = sympX S₁ := by
    rw [← Matrix.mul_assoc (sympX S₁), hmerge] at hstep6
    simpa only [Matrix.mul_assoc] using hstep6
  calc sympCX A B
      = (sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹) *
          (sympZ S₁⁻¹ * sympX (S₂⁻¹ + S₁) * sympZ S₂ * sympX S₂⁻¹ * sympCX A B) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sympZ S₁⁻¹) (sympZ S₁⁻¹), sympZ_mul_self, Matrix.one_mul]
        rw [← Matrix.mul_assoc (sympX (S₂⁻¹ + S₁)) (sympX (S₂⁻¹ + S₁)), sympX_mul_self,
          Matrix.one_mul]
        rw [← Matrix.mul_assoc (sympZ S₂) (sympZ S₂), sympZ_mul_self, Matrix.one_mul]
        rw [← Matrix.mul_assoc (sympX S₂⁻¹) (sympX S₂⁻¹), sympX_mul_self, Matrix.one_mul]
    _ = sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹ * sympX S₁ := by
        rw [hleft]

/-- **Eq. (14)** (`main.tex:202-203` and Supplemental Material
right-multiplication steps 1–6, `main.tex:427-555`): given invertible matrices `S₁, S₂` over
`ZMod 2` with `B = S₂ * S₁` and `S₁ * S₂ * A = 1`, the block-diagonal symplectic matrix
`sympCX A B` equals the five-factor `Z-X-Z-X-Z` product
`sympZ S₂ * sympX S₂⁻¹ * sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹`. -/
theorem sympCX_eq_five_ZXZXZ {n : ℕ} {A B S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hS₁_u : IsUnit S₁) (hS₂_u : IsUnit S₂) (hB : B = S₂ * S₁) (hS₁S₂A : S₁ * S₂ * A = 1) :
    sympCX A B =
      sympZ S₂ * sympX S₂⁻¹ * sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹ := by
  have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_u
  have hS₂_det : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_u
  have hS₁_inv_mul : S₁⁻¹ * S₁ = 1 := Matrix.nonsing_inv_mul S₁ hS₁_det
  have hS₁_mul_inv : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv S₁ hS₁_det
  have hS₂_inv_mul : S₂⁻¹ * S₂ = 1 := Matrix.nonsing_inv_mul S₂ hS₂_det
  have hS₂_mul_inv : S₂ * S₂⁻¹ = 1 := Matrix.mul_nonsing_inv S₂ hS₂_det
  have hS₂A : S₂ * A = S₁⁻¹ := by
    calc S₂ * A = 1 * (S₂ * A) := (Matrix.one_mul _).symm
      _ = (S₁⁻¹ * S₁) * (S₂ * A) := by rw [hS₁_inv_mul]
      _ = S₁⁻¹ * (S₁ * S₂ * A) := by simp only [Matrix.mul_assoc]
      _ = S₁⁻¹ * 1 := by rw [hS₁S₂A]
      _ = S₁⁻¹ := Matrix.mul_one _
  have hA : A = S₂⁻¹ * S₁⁻¹ := by
    calc A = 1 * A := (Matrix.one_mul _).symm
      _ = (S₂⁻¹ * S₂) * A := by rw [hS₂_inv_mul]
      _ = S₂⁻¹ * (S₂ * A) := Matrix.mul_assoc _ _ _
      _ = S₂⁻¹ * S₁⁻¹ := by rw [hS₂A]
  have hAS₁ : A * S₁ = S₂⁻¹ := by
    rw [hA, Matrix.mul_assoc, hS₁_inv_mul, Matrix.mul_one]
  -- Supplemental Material right-multiplication steps 2–6 (`main.tex:439-524`):
  have hstep2 : sympCX A B * sympZ S₁⁻¹ = Matrix.fromBlocks A 0 S₂ (S₂ * S₁) := by
    rw [sympCX, sympZ, hB, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_assoc, hS₁_mul_inv]
  have hstep3 : sympCX A B * sympZ S₁⁻¹ * sympX S₁ = Matrix.fromBlocks A S₂⁻¹ S₂ 0 := by
    rw [hstep2, sympX, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hAS₁, matrix_zmod2_add_self]
  have hstep4 : sympCX A B * sympZ S₁⁻¹ * sympX S₁ * sympZ S₁⁻¹ =
      Matrix.fromBlocks 0 S₂⁻¹ S₂ 0 := by
    rw [hstep3, sympZ, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← hA,
      matrix_zmod2_add_self]
  have hstep5 : sympCX A B * sympZ S₁⁻¹ * sympX S₁ * sympZ S₁⁻¹ * sympZ S₂ =
      Matrix.fromBlocks 1 S₂⁻¹ S₂ 0 := by
    rw [hstep4, sympZ, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hS₂_inv_mul]
  have hstep6 : sympCX A B * sympZ S₁⁻¹ * sympX S₁ * sympZ S₁⁻¹ * sympZ S₂ * sympX S₂⁻¹ =
      sympZ S₂ := by
    rw [hstep5, sympX, sympZ, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero,
      matrix_zmod2_add_self, hS₂_mul_inv]
  have hmerge : sympZ S₁⁻¹ * sympZ S₂ = sympZ (S₂ + S₁⁻¹) := by
    rw [sympZ_mul, add_comm]
  have hright :
      sympCX A B * (sympZ S₁⁻¹ * sympX S₁ * sympZ (S₂ + S₁⁻¹) * sympX S₂⁻¹) = sympZ S₂ := by
    simpa only [Matrix.mul_assoc, ← hmerge] using hstep6
  calc sympCX A B
      = (sympCX A B * (sympZ S₁⁻¹ * sympX S₁ * sympZ (S₂ + S₁⁻¹) * sympX S₂⁻¹)) *
          (sympX S₂⁻¹ * sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sympX S₂⁻¹) (sympX S₂⁻¹), sympX_mul_self, Matrix.one_mul]
        rw [← Matrix.mul_assoc (sympZ (S₂ + S₁⁻¹)) (sympZ (S₂ + S₁⁻¹)), sympZ_mul_self,
          Matrix.one_mul]
        rw [← Matrix.mul_assoc (sympX S₁) (sympX S₁), sympX_mul_self, Matrix.one_mul]
        rw [sympZ_mul_self, Matrix.mul_one]
    _ = sympZ S₂ * sympX S₂⁻¹ * sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹ := by
        rw [hright]
        simp only [Matrix.mul_assoc]

/-- Every symplectic linear-reversible matrix `sympCX A B` (`Bᵀ * A = 1`) admits a five-factor
`X-Z-X-Z-X` decomposition with symmetric invertible parameters `S₁, S₂` (Eq. (13),
`main.tex:190-197`). -/
theorem exists_sympCX_five_XZXZX {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hBA : Bᵀ * A = 1) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      sympCX A B = sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹ * sympX S₁ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hB, hS₁S₂A, -⟩ :=
    exists_symm_factorization_zmod_two hBA
  exact ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, sympCX_eq_five_XZXZX hS₁_u hS₂_u hB hS₁S₂A⟩

/-- Every symplectic linear-reversible matrix `sympCX A B` (`Bᵀ * A = 1`) admits a five-factor
`Z-X-Z-X-Z` decomposition with symmetric invertible parameters `S₁, S₂` (Eq. (14),
`main.tex:199-205`). -/
theorem exists_sympCX_five_ZXZXZ {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hBA : Bᵀ * A = 1) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      sympCX A B = sympZ S₂ * sympX S₂⁻¹ * sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hB, hS₁S₂A, -⟩ :=
    exists_symm_factorization_zmod_two hBA
  exact ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, sympCX_eq_five_ZXZXZ hS₁_u hS₂_u hB hS₁S₂A⟩

/-- **Symmetric `B` case (`main.tex:225`)**: when `B` is symmetric (with `Bᵀ * A = 1`), choosing
`S₁ = 1` and `S₂ = B` reduces both five-factor decompositions to three nontrivial multiqubit
factors followed by the diagonal single-qubit factors `sympZ 1` and `sympX 1`. -/
theorem sympCX_eq_three_entangling_of_isSymm {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)} (hBA : Bᵀ * A = 1) (hB_symm : B.IsSymm) :
    sympCX A B = sympX B⁻¹ * sympZ B * sympX (B⁻¹ + 1) * sympZ 1 * sympX 1 ∧
      sympCX A B = sympZ B * sympX B⁻¹ * sympZ (B + 1) * sympX 1 * sympZ 1 := by
  have hB_u : IsUnit B := by
    have h1 := (isUnit_of_mul_eq_one_matrix hBA).1
    rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det] at h1
  have h1BA : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) * B * A = 1 := by
    rw [Matrix.one_mul, ← hB_symm.eq]; exact hBA
  have hinv1 : (1 : Matrix (Fin n) (Fin n) (ZMod 2))⁻¹ = 1 := matrix_inv_one
  refine ⟨?_, ?_⟩
  · simpa only [hinv1] using sympCX_eq_five_XZXZX isUnit_one hB_u (Matrix.mul_one B).symm h1BA
  · simpa only [hinv1] using sympCX_eq_five_ZXZXZ isUnit_one hB_u (Matrix.mul_one B).symm h1BA

end FiveGateDecompositions

section BravyiMaslovAndSixGate

private lemma symplectic_blocks {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    let A := S.toBlocks₁₁
    let B := S.toBlocks₁₂
    let C := S.toBlocks₂₁
    let D := S.toBlocks₂₂
    (Bᵀ * D = Dᵀ * B) ∧ (C * Dᵀ = D * Cᵀ) ∧ (A * Dᵀ + B * Cᵀ = 1) := by
  have h1 : Sᵀ * sympOmega n * S = sympOmega n :=
    (mem_symplecticGroup_iff_transpose_mul_sympOmega_mul S).mp hS
  have h2 : S * sympOmega n * Sᵀ = sympOmega n := by
    simpa [sympOmega_eq_J] using (SymplecticGroup.mem_iff.mp hS)
  have hS_eq : S = Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks S).symm
  have hBD : S.toBlocks₁₂ᵀ * S.toBlocks₂₂ = S.toBlocks₂₂ᵀ * S.toBlocks₁₂ := by
    rw [hS_eq, sympOmega, matrix_zmod2_neg, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h1
    have hbr := (Matrix.fromBlocks_inj.mp h1).2.2.2
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at hbr
    calc S.toBlocks₁₂ᵀ * S.toBlocks₂₂
        = S.toBlocks₁₂ᵀ * S.toBlocks₂₂ + (S.toBlocks₂₂ᵀ * S.toBlocks₁₂ +
            S.toBlocks₂₂ᵀ * S.toBlocks₁₂) := by
          rw [matrix_zmod2_add_self, add_zero]
      _ = (S.toBlocks₁₂ᵀ * S.toBlocks₂₂ + S.toBlocks₂₂ᵀ * S.toBlocks₁₂) +
            S.toBlocks₂₂ᵀ * S.toBlocks₁₂ := (add_assoc _ _ _).symm
      _ = 0 + S.toBlocks₂₂ᵀ * S.toBlocks₁₂ := by rw [add_comm (S.toBlocks₁₂ᵀ * _), hbr]
      _ = S.toBlocks₂₂ᵀ * S.toBlocks₁₂ := zero_add _
  have h2blocks :
      S.toBlocks₁₁ * S.toBlocks₂₂ᵀ + S.toBlocks₁₂ * S.toBlocks₂₁ᵀ = 1 ∧
        S.toBlocks₂₁ * S.toBlocks₂₂ᵀ = S.toBlocks₂₂ * S.toBlocks₂₁ᵀ := by
    rw [hS_eq, sympOmega, matrix_zmod2_neg, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h2
    have htr := (Matrix.fromBlocks_inj.mp h2).2.1
    have hbr := (Matrix.fromBlocks_inj.mp h2).2.2.2
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at htr hbr
    refine ⟨by rwa [add_comm], ?_⟩
    calc S.toBlocks₂₁ * S.toBlocks₂₂ᵀ
        = S.toBlocks₂₁ * S.toBlocks₂₂ᵀ + (S.toBlocks₂₂ * S.toBlocks₂₁ᵀ +
            S.toBlocks₂₂ * S.toBlocks₂₁ᵀ) := by
          rw [matrix_zmod2_add_self, add_zero]
      _ = (S.toBlocks₂₁ * S.toBlocks₂₂ᵀ + S.toBlocks₂₂ * S.toBlocks₂₁ᵀ) +
            S.toBlocks₂₂ * S.toBlocks₂₁ᵀ := (add_assoc _ _ _).symm
      _ = 0 + S.toBlocks₂₂ * S.toBlocks₂₁ᵀ := by rw [add_comm (S.toBlocks₂₁ * _), hbr]
      _ = S.toBlocks₂₂ * S.toBlocks₂₁ᵀ := zero_add _
  exact ⟨hBD, h2blocks.2, h2blocks.1⟩

/-- **Hadamard pivot lemma**: for every `S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)`, there
exists a qubit subset `J : Finset (Fin n)` such that the bottom-right `n × n` block of
`sympHadLayer J * S` is invertible. -/
theorem exists_hadLayer_mul_bottomRight_isUnit {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ J : Finset (Fin n), IsUnit (sympHadLayer J * S).toBlocks₂₂ := by
  classical
  let B := S.toBlocks₁₂
  let D := S.toBlocks₂₂
  let valid : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun K ↦ LinearIndependent (ZMod 2) (fun k : K ↦ D k)
  have hempty : (∅ : Finset (Fin n)) ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    exact linearIndependent_empty_type
  obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  have hK_li : LinearIndependent (ZMod 2) (fun k : K ↦ D k) := (Finset.mem_filter.mp hK_mem).2
  have hK_span : ∀ i : Fin n, D i ∈ Submodule.span (ZMod 2) (Set.range fun k : K ↦ D k) := by
    intro i
    by_contra hi_not
    have hi_notin : i ∉ K := fun hiK ↦ hi_not (Submodule.subset_span ⟨⟨i, hiK⟩, rfl⟩)
    have hK'_li : LinearIndependent (ZMod 2) (fun k : (insert i K : Finset (Fin n)) ↦ D k) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_split :
          g ⟨i, Finset.mem_insert_self i K⟩ • D i +
            ∑ k : K, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • D k.1 = 0 := by
        have hsum :
            ∑ x : (insert i K : Finset (Fin n)), g x • D x =
              g ⟨i, Finset.mem_insert_self i K⟩ • D i +
                ∑ k : K, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • D k.1 := by
          let f : Fin n → (Fin n → ZMod 2) := fun x ↦
            if hx : x ∈ insert i K then g ⟨x, hx⟩ • D x else 0
          have h1 : (∑ x : (insert i K : Finset (Fin n)), g x • D x) = ∑ x ∈ insert i K, f x := by
            rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i K) f]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp only [f]; split_ifs with hx
            · rfl
            · exact (hx x.2).elim
          have h2 : (∑ k : K, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • D k.1) = ∑ x ∈ K, f x := by
            rw [Finset.univ_eq_attach, ← Finset.sum_attach K f]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [f]; split_ifs with hx
            · rfl
            · exact (hx (Finset.mem_insert_of_mem k.2)).elim
          rw [h1, h2, Finset.sum_insert hi_notin]
          dsimp only [f]; split_ifs with hx
          · rfl
          · exact (hx (Finset.mem_insert_self i K)).elim
        rw [← hsum]
        exact hg
      have hgi : g ⟨i, Finset.mem_insert_self i K⟩ = 0 := by
        by_contra hne
        have h1 : g ⟨i, Finset.mem_insert_self i K⟩ = 1 := by
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g ⟨i, Finset.mem_insert_self i K⟩)
            with h0 | h1
          · exact (hne h0).elim
          · exact h1
        rw [h1, one_smul] at hg_split
        have hDi : D i = ∑ k : K, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • D k.1 := by
          have := congrArg (fun v ↦ v + ∑ k : K, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • D k.1)
            hg_split
          have hadd : ∀ v : Fin n → ZMod 2, v + v = 0 := fun v ↦ by
            ext m; exact zmod2_add_self (v m)
          simpa [add_assoc, hadd] using this
        apply hi_not
        rw [hDi]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [hgi, zero_smul, zero_add] at hg_split
      have hrest := Fintype.linearIndependent_iff.mp hK_li
        (fun k : K ↦ g ⟨k.1, Finset.mem_insert_of_mem k.2⟩) hg_split
      intro x
      by_cases hxi : x.1 = i
      · have hx_eq : x = ⟨i, Finset.mem_insert_self i K⟩ := Subtype.ext hxi
        rw [hx_eq, hgi]
      · have hxK : x.1 ∈ K := (Finset.mem_insert.mp x.2).resolve_left hxi
        exact hrest ⟨x.1, hxK⟩
    have hK'_mem : insert i K ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'_li⟩
    have hle := hK_max (insert i K) hK'_mem
    rw [Finset.card_insert_of_notMem hi_notin] at hle
    omega
  let J : Finset (Fin n) := Finset.univ \ K
  refine ⟨J, ?_⟩
  let D' := (sympHadLayer J * S).toBlocks₂₂
  have hD'_row : ∀ i : Fin n, D' i = if i ∈ J then B i else D i := by
    intro i
    ext j
    have hS_eq : S = Matrix.fromBlocks S.toBlocks₁₁ B S.toBlocks₂₁ D :=
      (Matrix.fromBlocks_toBlocks S).symm
    have hD'_eq : D' = diagMask J * B + (1 + diagMask J) * D := by
      change (sympHadLayer J * S).toBlocks₂₂ = _
      conv_lhs => rw [hS_eq, sympHadLayer, Matrix.fromBlocks_multiply]
      ext a b; rfl
    rw [hD'_eq, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [diagMask, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · by_cases hi : i ∈ J <;> simp [hi, zmod2_add_self]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hD'_inj : Function.Injective D'.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hK_zero : ∀ k ∈ K, D k ⬝ᵥ v = 0 := by
      intro k hk
      have hkJ : k ∉ J := by simp [J, hk]
      have hvk := congrFun hv k
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hD'_row k, hkJ] using hvk
    have hJ_zero : ∀ j ∈ J, B j ⬝ᵥ v = 0 := by
      intro j hj
      have hvj := congrFun hv j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hD'_row j, hj] using hvj
    have hDv : D *ᵥ v = 0 := by
      ext i
      rw [Matrix.mulVec, Pi.zero_apply]
      have hspan := hK_span i
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨k, rfl⟩; exact hK_zero k.1 k.2
      · simp
      · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]
    have hBD : Bᵀ * D = Dᵀ * B := (symplectic_blocks hS).1
    have hDTBv : Dᵀ *ᵥ (B *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hBD, ← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_zero]
    have hBv : B *ᵥ v = 0 := by
      let w : Fin n → ZMod 2 := B *ᵥ v
      have hw_J : ∀ j ∈ J, w j = 0 := fun j hj ↦ hJ_zero j hj
      have hw_sum : ∑ k : K, w k.1 • D k.1 = 0 := by
        ext m
        rw [Finset.sum_apply, Pi.zero_apply]
        have hm := congrFun hDTBv m
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hm
        rw [← hm]
        have hsplit : ∑ i : Fin n, Dᵀ m i * w i = ∑ i ∈ K, Dᵀ m i * w i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ K) fun i _ hiK ↦ ?_
          have hiJ : i ∈ J := by simp [J, hiK]
          rw [hw_J i hiJ, mul_zero]
        rw [hsplit, Finset.univ_eq_attach, ← Finset.sum_attach K]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Matrix.transpose_apply, mul_comm]
      have hw_K := Fintype.linearIndependent_iff.mp hK_li (fun k : K ↦ w k.1) hw_sum
      ext i
      by_cases hiK : i ∈ K
      · exact hw_K ⟨i, hiK⟩
      · exact hw_J i (by simp [J, hiK])
    have hSv : S *ᵥ (Sum.elim 0 v) = 0 := by
      have hS_eq : S = Matrix.fromBlocks S.toBlocks₁₁ B S.toBlocks₂₁ D :=
        (Matrix.fromBlocks_toBlocks S).symm
      rw [hS_eq, Matrix.fromBlocks_mulVec]
      simp [hBv, hDv]
    have hS_inv : sympOmega n * Sᵀ * sympOmega n * S = 1 := by
      have h1 := (mem_symplecticGroup_iff_transpose_mul_sympOmega_mul S).mp hS
      calc sympOmega n * Sᵀ * sympOmega n * S
          = sympOmega n * (Sᵀ * sympOmega n * S) := by simp only [Matrix.mul_assoc]
        _ = sympOmega n * sympOmega n := by rw [h1]
        _ = 1 := sympOmega_mul_self n
    have h0 : Sum.elim (0 : Fin n → ZMod 2) v = 0 := by
      calc Sum.elim (0 : Fin n → ZMod 2) v
          = 1 *ᵥ Sum.elim 0 v := (Matrix.one_mulVec _).symm
        _ = (sympOmega n * Sᵀ * sympOmega n * S) *ᵥ Sum.elim 0 v := by rw [hS_inv]
        _ = (sympOmega n * Sᵀ * sympOmega n) *ᵥ (S *ᵥ Sum.elim 0 v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hSv, Matrix.mulVec_zero]
    ext i
    exact congrFun h0 (Sum.inr i)
  have hD'_bij : Function.Bijective D'.mulVecLin :=
    ⟨hD'_inj, LinearMap.injective_iff_surjective.mp hD'_inj⟩
  let e := LinearEquiv.ofBijective D'.mulVecLin hD'_bij
  let E : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hDE : D' * E = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    change D'.mulVecLin (E.mulVecLin (Pi.single j 1)) = Pi.single j 1
    have hE : E.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' e.symm.toLinearMap
    rw [hE]
    exact e.apply_symm_apply (Pi.single j 1)
  exact (isUnit_of_mul_eq_one_matrix hDE).1

/-- **Symplectic Bruhat / Bravyi–Maslov normal form (Eq. (2), `main.tex:91`)**: every binary
symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)` factors as
`sympHadLayer J₃ * sympZ Γ₂ * sympHadLayer Finset.univ * sympZ Γ₁ * sympCX A B`
(equivalently `sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B`), with symmetric `Γ₁, Γ₂` and
`Bᵀ * A = 1`. -/
theorem exists_symp_bravyiMaslov_decomp {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ (J : Finset (Fin n)) (Γ₁ Γ₂ A B : Matrix (Fin n) (Fin n) (ZMod 2)),
      Γ₁.IsSymm ∧ Γ₂.IsSymm ∧ Bᵀ * A = 1 ∧
      S = sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B ∧
      S = sympHadLayer (symmDiff J Finset.univ) * sympZ Γ₂ *
            sympHadLayer Finset.univ * sympZ Γ₁ * sympCX A B := by
  obtain ⟨J, hD_u⟩ := exists_hadLayer_mul_bottomRight_isUnit hS
  let S' := sympHadLayer J * S
  have hS'_mem : S' ∈ Matrix.symplecticGroup (Fin n) (ZMod 2) :=
    Submonoid.mul_mem (Matrix.symplecticGroup (Fin n) (ZMod 2))
      (sympHadLayer_mem_symplecticGroup J) hS
  let A₀ := S'.toBlocks₁₁
  let B₀ := S'.toBlocks₁₂
  let C₀ := S'.toBlocks₂₁
  let D₀ := S'.toBlocks₂₂
  obtain ⟨hBD, hCD, hADBC⟩ := symplectic_blocks hS'_mem
  have hD_det : IsUnit D₀.det := (Matrix.isUnit_iff_isUnit_det D₀).mp hD_u
  have hDT_det : IsUnit D₀ᵀ.det := by rwa [Matrix.det_transpose]
  let Γ₁ : Matrix (Fin n) (Fin n) (ZMod 2) := C₀ * D₀ᵀ
  let Γ₂ : Matrix (Fin n) (Fin n) (ZMod 2) := B₀ * D₀⁻¹
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := D₀ᵀ⁻¹
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := D₀
  have hΓ₁_symm : Γ₁.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact hCD.symm
  have hΓ₂_symm : Γ₂.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc D₀ᵀ⁻¹ * B₀ᵀ = D₀ᵀ⁻¹ * (B₀ᵀ * 1) := by rw [Matrix.mul_one]
      _ = D₀ᵀ⁻¹ * (B₀ᵀ * (D₀ * D₀⁻¹)) := by rw [Matrix.mul_nonsing_inv D₀ hD_det]
      _ = D₀ᵀ⁻¹ * ((B₀ᵀ * D₀) * D₀⁻¹) := by rw [Matrix.mul_assoc]
      _ = D₀ᵀ⁻¹ * ((D₀ᵀ * B₀) * D₀⁻¹) := by rw [hBD]
      _ = (D₀ᵀ⁻¹ * D₀ᵀ) * (B₀ * D₀⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * (B₀ * D₀⁻¹) := by rw [Matrix.nonsing_inv_mul D₀ᵀ hDT_det]
      _ = B₀ * D₀⁻¹ := Matrix.one_mul _
  have hBA : Bᵀ * A = 1 := Matrix.mul_nonsing_inv D₀ᵀ hDT_det
  have hS'_eq : S' = sympX Γ₂ * sympZ Γ₁ * sympCX A B := by
    have hDinvC : D₀⁻¹ * C₀ = C₀ᵀ * D₀ᵀ⁻¹ := by
      calc D₀⁻¹ * C₀ = D₀⁻¹ * (C₀ * (D₀ᵀ * D₀ᵀ⁻¹)) := by
            rw [Matrix.mul_nonsing_inv D₀ᵀ hDT_det, Matrix.mul_one]
        _ = D₀⁻¹ * ((C₀ * D₀ᵀ) * D₀ᵀ⁻¹) := by rw [Matrix.mul_assoc]
        _ = D₀⁻¹ * ((D₀ * C₀ᵀ) * D₀ᵀ⁻¹) := by rw [hCD]
        _ = (D₀⁻¹ * D₀) * (C₀ᵀ * D₀ᵀ⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 * (C₀ᵀ * D₀ᵀ⁻¹) := by rw [Matrix.nonsing_inv_mul D₀ hD_det]
        _ = C₀ᵀ * D₀ᵀ⁻¹ := Matrix.one_mul _
    have hTL : A + Γ₂ * (Γ₁ * A) = A₀ := by
      have hΓ₁A : Γ₁ * A = C₀ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D₀ᵀ hDT_det, Matrix.mul_one]
      rw [hΓ₁A]
      calc D₀ᵀ⁻¹ + B₀ * D₀⁻¹ * C₀
          = D₀ᵀ⁻¹ + B₀ * (D₀⁻¹ * C₀) := by rw [Matrix.mul_assoc]
        _ = D₀ᵀ⁻¹ + B₀ * (C₀ᵀ * D₀ᵀ⁻¹) := by rw [hDinvC]
        _ = (1 + B₀ * C₀ᵀ) * D₀ᵀ⁻¹ := by rw [add_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (A₀ * D₀ᵀ) * D₀ᵀ⁻¹ := by
            have h1BC : 1 + B₀ * C₀ᵀ = A₀ * D₀ᵀ := by
              rw [← hADBC, matrix_zmod2_add_cancel_right]
            rw [h1BC]
        _ = A₀ * (D₀ᵀ * D₀ᵀ⁻¹) := Matrix.mul_assoc _ _ _
        _ = A₀ * 1 := by rw [Matrix.mul_nonsing_inv D₀ᵀ hDT_det]
        _ = A₀ := Matrix.mul_one _
    have hTR : Γ₂ * B = B₀ := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul D₀ hD_det, Matrix.mul_one]
    have hBL : Γ₁ * A = C₀ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D₀ᵀ hDT_det, Matrix.mul_one]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S']
    rw [sympX, sympZ, sympCX, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      add_mul, Matrix.mul_assoc]
    change Matrix.fromBlocks A₀ B₀ C₀ D₀ =
      Matrix.fromBlocks (A + Γ₂ * (Γ₁ * A)) (Γ₂ * B) (Γ₁ * A) B
    rw [hTL, hTR, hBL]
  have hS_eq1 : S = sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B := by
    calc S = 1 * S := (Matrix.one_mul S).symm
      _ = (sympHadLayer J * sympHadLayer J) * S := by rw [sympHadLayer_mul_self]
      _ = sympHadLayer J * S' := Matrix.mul_assoc _ _ _
      _ = sympHadLayer J * sympX Γ₂ * sympZ Γ₁ * sympCX A B := by
          rw [hS'_eq]; simp only [Matrix.mul_assoc]
  have hS_eq2 :
      S = sympHadLayer (symmDiff J Finset.univ) * sympZ Γ₂ *
            sympHadLayer Finset.univ * sympZ Γ₁ * sympCX A B := by
    rw [hS_eq1, ← sympHadLayer_univ_conj_sympZ Γ₂, ← sympHadLayer_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨J, Γ₁, Γ₂, A, B, hΓ₁_symm, hΓ₂_symm, hBA, hS_eq1, hS_eq2⟩

/-- **Six-multiqubit-layer binary symplectic decomposition (`main.tex:93, 223`)**: every binary
symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)` factors as a single-qubit Hadamard
layer followed by at most six alternating `X`/`Z` multiqubit layers, obtained by merging the
outer `sympZ` gate of Eq. (14) with the adjacent `sympZ` layer of Eq. (2). -/
theorem exists_symp_six_mq_decomp {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) (ZMod 2)) :
    ∃ (J : Finset (Fin n)) (Γ₁ Γ₂ S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2)),
      Γ₁.IsSymm ∧ Γ₂.IsSymm ∧ S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      S = sympHadLayer J * sympX Γ₂ * sympZ (Γ₁ + S₂) * sympX S₂⁻¹ *
            sympZ (S₂ + S₁⁻¹) * sympX S₁ * sympZ S₁⁻¹ := by
  obtain ⟨J, Γ₁, Γ₂, A, B, hΓ₁, hΓ₂, hBA, hS_eq, -⟩ := exists_symp_bravyiMaslov_decomp hS
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hCX⟩ := exists_sympCX_five_ZXZXZ hBA
  refine ⟨J, Γ₁, Γ₂, S₁, S₂, hΓ₁, hΓ₂, hS₁, hS₂, hS₁_u, hS₂_u, ?_⟩
  rw [hS_eq, hCX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sympZ Γ₁) (sympZ S₂), sympZ_mul]

end BravyiMaslovAndSixGate

section SourceNoteCounterexamples

/-- Concrete `n = 2` counterexample documenting the factor-order discrepancy between main text
`main.tex:190` (`B = S₁ * S₂`) and Supplemental Material `main.tex:287` (`B = S₂ * S₁`):
for invertible symmetric `S₁, S₂` with `S₁ * S₂ ≠ S₂ * S₁`, the RHS of Eq. (13)
(`main.tex:194-195`) equals `sympCX ((S₂ * S₁)ᵀ)⁻¹ (S₂ * S₁)`, not
`sympCX ((S₁ * S₂)ᵀ)⁻¹ (S₁ * S₂)`. -/
theorem main_text_order_B_eq_S1_S2_counterexample :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      sympCX ((S₁ * S₂)ᵀ)⁻¹ (S₁ * S₂) ≠
        sympX S₂⁻¹ * sympZ S₂ * sympX (S₂⁻¹ + S₁) * sympZ S₁⁻¹ * sympX S₁ := by
  let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![1, 0]]
  let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 0]]
  have hS₁_symm : S₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hS₂_symm : S₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hS₁_u : IsUnit S₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : S₁.det = 1 := by decide
    rw [hdet]; exact isUnit_one
  have hS₂_u : IsUnit S₂ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : S₂.det = 1 := by decide
    rw [hdet]; exact isUnit_one
  refine ⟨S₁, S₂, hS₁_symm, hS₂_symm, hS₁_u, hS₂_u, ?_⟩
  have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_u
  have hS₂_det : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_u
  have hRHS := sympCX_eq_five_XZXZX (A := S₂⁻¹ * S₁⁻¹) (B := S₂ * S₁) hS₁_u hS₂_u rfl (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S₂ S₂⁻¹, Matrix.mul_nonsing_inv S₂ hS₂_det,
      Matrix.one_mul, Matrix.mul_nonsing_inv S₁ hS₁_det])
  rw [← hRHS]
  intro hEq
  have hB : S₁ * S₂ = S₂ * S₁ := (Matrix.fromBlocks_inj.mp hEq).2.2.2
  have h01 := congrFun₂ hB 0 1
  revert h01; decide

/-- Concrete `n = 2` counterexample to the literal argument order in Eq. (15)
(`main.tex:209`), where `S₂` and `S₂⁻¹` are transposed relative to Eq. (13)
(`main.tex:194`): taking `S₁ = I₂` and symmetric `S₂ = [[1, 1], [1, 0]]` (`S₂² ≠ I₂`), the
literal product `sympX S₂ * sympZ S₂⁻¹ * sympX (S₁ + S₂⁻¹) * sympZ S₁⁻¹ * sympX S₁` has a
nonzero lower-left block and therefore is not block-diagonal (`sympCX`). -/
theorem literal_eqMagic2_swapped_S2_counterexample :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
        sympCX A B ≠ sympX S₂ * sympZ S₂⁻¹ * sympX (S₁ + S₂⁻¹) * sympZ S₁⁻¹ * sympX S₁ := by
  let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![1, 0]]
  let S₂inv : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 1]]
  have hS₂_mul : S₂ * S₂inv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hS₂_u : IsUnit S₂ := (isUnit_of_mul_eq_one_matrix hS₂_mul).1
  have hS₂_inv_eq : S₂⁻¹ = S₂inv := Matrix.inv_eq_right_inv hS₂_mul
  refine ⟨S₁, S₂, Matrix.isSymm_one, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    isUnit_one, hS₂_u, ?_⟩
  intro A B hEq
  have hcalc : (sympX S₂ * sympZ S₂⁻¹ * sympX (S₁ + S₂⁻¹) * sympZ S₁⁻¹ * sympX S₁).toBlocks₂₁ 0 1 =
      1 := by
    rw [hS₂_inv_eq, show S₁⁻¹ = 1 from matrix_inv_one]
    decide
  have hzero : (sympCX A B).toBlocks₂₁ 0 1 = 0 := rfl
  have : (0 : ZMod 2) = 1 := by
    rw [← hzero, hEq, hcalc]
  revert this; decide

/-- Concrete `n = 2` counterexample to the literal argument order in Eq. (16)
(`main.tex:217`), where `S₂⁻¹` and `S₂` are transposed relative to Eq. (14)
(`main.tex:202`): taking `S₁ = I₂` and symmetric `S₂ = [[1, 1], [1, 0]]` (`S₂² ≠ I₂`), the
literal product `sympZ S₂⁻¹ * sympX S₂ * sympZ (S₁⁻¹ + S₂) * sympX S₁ * sympZ S₁⁻¹` has a
nonzero upper-right block and therefore is not block-diagonal (`sympCX`). -/
theorem literal_eqMagic2_alter_swapped_S2_counterexample :
    ∃ S₁ S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2),
        sympCX A B ≠ sympZ S₂⁻¹ * sympX S₂ * sympZ (S₁⁻¹ + S₂) * sympX S₁ * sympZ S₁⁻¹ := by
  let S₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let S₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![1, 0]]
  let S₂inv : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 1]]
  have hS₂_mul : S₂ * S₂inv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hS₂_u : IsUnit S₂ := (isUnit_of_mul_eq_one_matrix hS₂_mul).1
  have hS₂_inv_eq : S₂⁻¹ = S₂inv := Matrix.inv_eq_right_inv hS₂_mul
  refine ⟨S₁, S₂, Matrix.isSymm_one, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    isUnit_one, hS₂_u, ?_⟩
  intro A B hEq
  have hcalc : (sympZ S₂⁻¹ * sympX S₂ * sympZ (S₁⁻¹ + S₂) * sympX S₁ * sympZ S₁⁻¹).toBlocks₁₂ 0 1 =
      1 := by
    rw [hS₂_inv_eq, show S₁⁻¹ = 1 from matrix_inv_one]
    decide
  have hzero : (sympCX A B).toBlocks₁₂ 0 1 = 0 := rfl
  have : (0 : ZMod 2) = 1 := by
    rw [← hzero, hEq, hcalc]
  revert this; decide

end SourceNoteCounterexamples

end Papers.arxiv_2510_13761
