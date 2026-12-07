module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Complex tridiagonal
   quantum Hamiltonians and matrix continued fractions", arXiv:2504.16424,
   https://arxiv.org/abs/2504.16424, DOI: https://doi.org/10.1016/j.physleta.2025.130604.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Hermitian Block-Tridiagonal Partner and Singular Values

Complex-symmetric tridiagonal Hamiltonians $H$, $2 \times 2$ Hermitian blocks $A_k, B_k$, Wielandt
descendant $\widetilde{\mathbb{H}}$, Pushnitski–Štampach permutation, and equivalence of singular
values of $H$ with nonnegative eigenvalues of $\mathbb{H}$ for $N < \infty$ and $N = \infty$.

## Main declarations

* `diagBlock2`, `offDiagBlock2`, `complexSymTridiag`, `wielandtDescendant`, `blockPartnerBlocks`,
  `blockHermitianPartner`, `finSumTwoEquivProd`, `charpoly_wielandtDescendant`,
  `charpoly_blockHermitianPartner`,
  `hasEigenvalue_blockHermitianPartner_iff_exists_singularValues_eq`.
* `complexJacobiFormalDiff`, `minimalComplexJacobi`, `maximalComplexJacobi`,
  `adjoint_minimalComplexJacobi`, `minimalWielandtJacobi`, `maximalWielandtJacobi`,
  `adjoint_minimalWielandtJacobi`, `pushnitskiStampachEquiv`, `blockPartnerFormalDiff`,
  `minimalBlockPartnerJacobi`, `maximalBlockPartnerJacobi`,
  `unitaryConj_pushnitskiStampachEquiv_minimalWielandtJacobi`,
  `unitaryConj_pushnitskiStampachEquiv_maximalWielandtJacobi`,
  `exists_maximalBlockPartnerJacobi_eigenvector_iff`.

## Source correspondence

M. Znojil, `arXiv:2504.16424v2` (Phys. Lett. A 551, 2025, 130604): Subsection 3.2 and Section 4
(`\label{ch4}`, Lemma 1).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap Matrix Polynomial

namespace Papers.arxiv_2504_16424

local notation "ℓ²Seq" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ²Prod" => WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)
local notation "ℓ²Block" => lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 2)) 2

/-! ### `2 × 2` Hermitian Input Blocks -/

/-- The $2 \times 2$ Hermitian diagonal input block $A_k$ with off-diagonal $\beta \pm i\gamma$. -/
def diagBlock2 (β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => (β : ℂ) + Complex.I * (γ : ℂ)
  | ⟨1, _⟩, ⟨0, _⟩ => (β : ℂ) - Complex.I * (γ : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => 0
/-- Definitional formula for `diagBlock2`. -/
lemma diagBlock2_def (β γ : ℝ) : diagBlock2 β γ = Matrix.of fun i j : Fin 2 ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => (β : ℂ) + Complex.I * (γ : ℂ)
  | ⟨1, _⟩, ⟨0, _⟩ => (β : ℂ) - Complex.I * (γ : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => 0 := by rfl
@[simp, grind =] lemma diagBlock2_zero_zero (β γ : ℝ) : diagBlock2 β γ 0 0 = 0 := by rfl
@[simp, grind =] lemma diagBlock2_zero_one (β γ : ℝ) :
    diagBlock2 β γ 0 1 = (β : ℂ) + Complex.I * (γ : ℂ) := by rfl
@[simp, grind =] lemma diagBlock2_one_zero (β γ : ℝ) :
    diagBlock2 β γ 1 0 = (β : ℂ) - Complex.I * (γ : ℂ) := by rfl
@[simp, grind =] lemma diagBlock2_one_one (β γ : ℝ) : diagBlock2 β γ 1 1 = 0 := by rfl
@[simp] lemma diagBlock2_conjTranspose (β γ : ℝ) : (diagBlock2 β γ)ᴴ = diagBlock2 β γ := by
  ext ⟨i, _⟩ ⟨j, _⟩; match i, j with
  | 0, 0 | 1, 1 => simp [Matrix.conjTranspose_apply]
  | 0, 1 => change star (diagBlock2 β γ 1 0) = diagBlock2 β γ 0 1; simp [sub_eq_add_neg]
  | 1, 0 => change star (diagBlock2 β γ 0 1) = diagBlock2 β γ 1 0; simp [sub_eq_add_neg]
/-- Every $2 \times 2$ diagonal input block `diagBlock2 β γ` is Hermitian. -/
theorem diagBlock2_isHermitian (β γ : ℝ) : (diagBlock2 β γ).IsHermitian :=
  diagBlock2_conjTranspose β γ
/-- Determinant of the $2 \times 2$ diagonal block: $\det A_k = -(\beta^2 + \gamma^2)$. -/
@[simp, grind =] theorem det_diagBlock2 (β γ : ℝ) :
    (diagBlock2 β γ).det = -((β : ℂ) ^ 2 + (γ : ℂ) ^ 2) := by
  rw [Matrix.det_fin_two, diagBlock2_zero_zero, diagBlock2_one_one, diagBlock2_zero_one,
    diagBlock2_one_zero, mul_zero, zero_sub]
  calc -(((β : ℂ) + Complex.I * (γ : ℂ)) * ((β : ℂ) - Complex.I * (γ : ℂ)))
      = -((β : ℂ) ^ 2 - Complex.I ^ 2 * (γ : ℂ) ^ 2) := by ring
    _ = -((β : ℂ) ^ 2 + (γ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring

/-- The $2 \times 2$ Hermitian off-diagonal input block $B_k = C_{k+1}$ with entries $\alpha$. -/
def offDiagBlock2 (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => (α : ℂ)
  | ⟨1, _⟩, ⟨0, _⟩ => (α : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => 0
/-- Definitional formula for `offDiagBlock2`. -/
lemma offDiagBlock2_def (α : ℝ) : offDiagBlock2 α = Matrix.of fun i j : Fin 2 ↦ match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => (α : ℂ)
  | ⟨1, _⟩, ⟨0, _⟩ => (α : ℂ) | ⟨1, _⟩, ⟨1, _⟩ => 0 := by rfl
@[simp, grind =] lemma offDiagBlock2_zero_zero (α : ℝ) : offDiagBlock2 α 0 0 = 0 := by rfl
@[simp, grind =] lemma offDiagBlock2_zero_one (α : ℝ) : offDiagBlock2 α 0 1 = (α : ℂ) := by rfl
@[simp, grind =] lemma offDiagBlock2_one_zero (α : ℝ) : offDiagBlock2 α 1 0 = (α : ℂ) := by rfl
@[simp, grind =] lemma offDiagBlock2_one_one (α : ℝ) : offDiagBlock2 α 1 1 = 0 := by rfl
@[simp] lemma diagBlock2_zero_right (β : ℝ) : diagBlock2 β 0 = offDiagBlock2 β := by
  ext ⟨i, _⟩ ⟨j, _⟩; match i, j with
  | 0, 0 | 1, 1 => rfl
  | 0, 1 => simp [diagBlock2_zero_one, offDiagBlock2_zero_one]
  | 1, 0 => simp [diagBlock2_one_zero, offDiagBlock2_one_zero]
@[simp] lemma offDiagBlock2_conjTranspose (α : ℝ) : (offDiagBlock2 α)ᴴ = offDiagBlock2 α := by
  rw [← diagBlock2_zero_right, diagBlock2_conjTranspose]
/-- Every $2 \times 2$ off-diagonal input block `offDiagBlock2 α` is Hermitian. -/
theorem offDiagBlock2_isHermitian (α : ℝ) : (offDiagBlock2 α).IsHermitian :=
  offDiagBlock2_conjTranspose α
/-- Determinant of the $2 \times 2$ off-diagonal block: $\det B_k = -\alpha^2$. -/
@[simp, grind =] theorem det_offDiagBlock2 (α : ℝ) : (offDiagBlock2 α).det = -((α : ℂ) ^ 2) := by
  rw [← diagBlock2_zero_right, det_diagBlock2]; simp

private lemma charpoly_offDiagBlock2 (α : ℝ) :
    (offDiagBlock2 α).charpoly = Polynomial.X ^ 2 - Polynomial.C ((α : ℂ) ^ 2) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ h01, Matrix.charmatrix_apply_ne _ _ _ h01.symm,
    offDiagBlock2_zero_zero, offDiagBlock2_one_one, offDiagBlock2_zero_one, offDiagBlock2_one_zero,
    map_zero, sub_zero, neg_mul_neg, ← map_mul, ← sq, ← sq]

/-! ### Finite-Dimensional Complex-Symmetric Tridiagonal Hamiltonian and Block Partner -/

/-- The $N \times N$ complex-symmetric tridiagonal Hamiltonian $H$ with diagonal
$\beta_k + i\gamma_k$ and off-diagonal $\alpha_k$. -/
def complexSymTridiag (N : ℕ) (α β γ : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦ if (i : ℕ) = j then (β i : ℂ) + Complex.I * (γ i : ℂ)
    else if (i : ℕ) + 1 = j then (α i : ℂ) else if (j : ℕ) + 1 = i then (α j : ℂ) else 0
/-- Definitional formula for `complexSymTridiag`. -/
lemma complexSymTridiag_def (N : ℕ) (α β γ : ℕ → ℝ) :
    complexSymTridiag N α β γ = Matrix.of fun i j : Fin N ↦
      if (i : ℕ) = j then (β i : ℂ) + Complex.I * (γ i : ℂ)
      else if (i : ℕ) + 1 = j then (α i : ℂ) else if (j : ℕ) + 1 = i then (α j : ℂ) else 0 := by rfl
@[simp, grind =] lemma complexSymTridiag_apply_self (N : ℕ) (α β γ : ℕ → ℝ) (i : Fin N) :
    complexSymTridiag N α β γ i i = (β i : ℂ) + Complex.I * (γ i : ℂ) := by
  simp [complexSymTridiag_def]
@[simp] theorem complexSymTridiag_transpose (N : ℕ) (α β γ : ℕ → ℝ) :
    (complexSymTridiag N α β γ)ᵀ = complexSymTridiag N α β γ := by
  ext i j; simp only [Matrix.transpose_apply, complexSymTridiag_def, Matrix.of_apply]
  by_cases h0 : (i : ℕ) = j
  · obtain rfl : i = j := Fin.ext h0; simp
  · have hji : (j : ℕ) ≠ i := fun h ↦ h0 h.symm
    by_cases h1 : (i : ℕ) + 1 = j
    · simp [h0, hji, h1, show (j : ℕ) + 1 ≠ i by omega]
    · by_cases h2 : (j : ℕ) + 1 = i <;> simp [h0, hji, h1, h2]
/-- The complex tridiagonal Hamiltonian `complexSymTridiag N α β γ` is complex-symmetric. -/
theorem complexSymTridiag_isSymm (N : ℕ) (α β γ : ℕ → ℝ) :
    (complexSymTridiag N α β γ).IsSymm := complexSymTridiag_transpose N α β γ
@[simp] theorem complexSymTridiag_conjTranspose (N : ℕ) (α β γ : ℕ → ℝ) :
    (complexSymTridiag N α β γ)ᴴ = complexSymTridiag N α β (-γ) := by
  ext i j; have htr : complexSymTridiag N α β γ j i = complexSymTridiag N α β γ i j :=
    congrFun (congrFun (complexSymTridiag_transpose N α β γ) i) j
  rw [Matrix.conjTranspose_apply, htr]
  simp only [complexSymTridiag_def, Matrix.of_apply, Pi.neg_apply, Complex.ofReal_neg]
  split_ifs <;> simp [mul_neg]
/-- `complexSymTridiag N α β γ` is Hermitian if and only if $\gamma_i = 0$ for every $i < N$. -/
@[simp, grind =] theorem complexSymTridiag_isHermitian_iff (N : ℕ) (α β γ : ℕ → ℝ) :
    (complexSymTridiag N α β γ).IsHermitian ↔ ∀ i : Fin N, γ i = 0 := by
  rw [Matrix.IsHermitian, complexSymTridiag_conjTranspose]; refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (M i i).im) h
    simp only [complexSymTridiag_apply_self, Pi.neg_apply, Complex.ofReal_neg, mul_neg,
      Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at hi; linarith
  · ext i j; simp only [complexSymTridiag_def, Matrix.of_apply, Pi.neg_apply, h i, neg_zero]

/-- The Hermitian Wielandt descendant $\widetilde{\mathbb{H}}$ of $H$. -/
def wielandtDescendant {ι : Type*} (H : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 H Hᴴ 0
/-- Definitional formula for `wielandtDescendant`. -/
lemma wielandtDescendant_def {ι : Type*} (H : Matrix ι ι ℂ) :
    wielandtDescendant H = Matrix.fromBlocks 0 H Hᴴ 0 := by rfl
@[simp, grind =] lemma wielandtDescendant_inl_inl {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    wielandtDescendant H (Sum.inl i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] lemma wielandtDescendant_inl_inr {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    wielandtDescendant H (Sum.inl i) (Sum.inr j) = H i j := by rfl
@[simp, grind =] lemma wielandtDescendant_inr_inl {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    wielandtDescendant H (Sum.inr i) (Sum.inl j) = Hᴴ i j := by rfl
@[simp, grind =] lemma wielandtDescendant_inr_inr {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    wielandtDescendant H (Sum.inr i) (Sum.inr j) = 0 := by rfl
@[simp] theorem wielandtDescendant_conjTranspose {ι : Type*} (H : Matrix ι ι ℂ) :
    (wielandtDescendant H)ᴴ = wielandtDescendant H := by
  rw [wielandtDescendant_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose]
/-- Every Wielandt descendant $\widetilde{\mathbb{H}}$ is Hermitian. -/
theorem wielandtDescendant_isHermitian {ι : Type*} (H : Matrix ι ι ℂ) :
    (wielandtDescendant H).IsHermitian := wielandtDescendant_conjTranspose H

/-- The $N \times N$ block-tridiagonal matrix of $2 \times 2$ blocks $A_k$ and $B_k$. -/
def blockPartnerBlocks (N : ℕ) (α β γ : ℕ → ℝ) :
    Matrix (Fin N) (Fin N) (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.of fun i j : Fin N ↦
  if (i : ℕ) = j then diagBlock2 (β i) (γ i) else if (i : ℕ) + 1 = j then offDiagBlock2 (α i)
  else if (j : ℕ) + 1 = i then offDiagBlock2 (α j) else 0
/-- Definitional formula for `blockPartnerBlocks`. -/
lemma blockPartnerBlocks_def (N : ℕ) (α β γ : ℕ → ℝ) :
    blockPartnerBlocks N α β γ = Matrix.of fun i j : Fin N ↦
      if (i : ℕ) = j then diagBlock2 (β i) (γ i) else if (i : ℕ) + 1 = j then offDiagBlock2 (α i)
      else if (j : ℕ) + 1 = i then offDiagBlock2 (α j) else 0 := by rfl
@[simp, grind =] lemma blockPartnerBlocks_apply_self (N : ℕ) (α β γ : ℕ → ℝ) (i : Fin N) :
    blockPartnerBlocks N α β γ i i = diagBlock2 (β i) (γ i) := by simp [blockPartnerBlocks_def]

/-- The $2N \times 2N$ Hermitian block-tridiagonal partner $\mathbb{H}$. -/
def blockHermitianPartner (N : ℕ) (α β γ : ℕ → ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.comp (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ (blockPartnerBlocks N α β γ)
/-- Definitional formula for `blockHermitianPartner`. -/
lemma blockHermitianPartner_def (N : ℕ) (α β γ : ℕ → ℝ) : blockHermitianPartner N α β γ =
    Matrix.comp (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ (blockPartnerBlocks N α β γ) := by rfl
@[simp, grind =] lemma blockHermitianPartner_apply (N : ℕ) (α β γ : ℕ → ℝ) (p q : Fin N × Fin 2) :
    blockHermitianPartner N α β γ p q = blockPartnerBlocks N α β γ p.1 q.1 p.2 q.2 := by rfl

/-- The Pushnitski–Štampach basis renumbering `Fin N ⊕ Fin N ≃ Fin N × Fin 2`. -/
def finSumTwoEquivProd (N : ℕ) : Fin N ⊕ Fin N ≃ Fin N × Fin 2 where
  toFun | Sum.inl i => (i, 0) | Sum.inr i => (i, 1)
  invFun p := match p.2 with | ⟨0, _⟩ => Sum.inl p.1 | ⟨1, _⟩ => Sum.inr p.1
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨_, ⟨k, _⟩⟩ ↦ by match k with | 0 | 1 => rfl
@[simp, grind =] lemma finSumTwoEquivProd_inl (N : ℕ) (i : Fin N) :
    finSumTwoEquivProd N (Sum.inl i) = (i, 0) := by rfl
@[simp, grind =] lemma finSumTwoEquivProd_inr (N : ℕ) (i : Fin N) :
    finSumTwoEquivProd N (Sum.inr i) = (i, 1) := by rfl
@[simp, grind =] lemma finSumTwoEquivProd_symm_zero (N : ℕ) (i : Fin N) :
    (finSumTwoEquivProd N).symm (i, 0) = Sum.inl i := by rfl
@[simp, grind =] lemma finSumTwoEquivProd_symm_one (N : ℕ) (i : Fin N) :
    (finSumTwoEquivProd N).symm (i, 1) = Sum.inr i := by rfl

/-- **Pushnitski–Štampach permutation identity (finite $N$).** -/
theorem blockHermitianPartner_eq_submatrix_wielandtDescendant (N : ℕ) (α β γ : ℕ → ℝ) :
    blockHermitianPartner N α β γ = (wielandtDescendant (complexSymTridiag N α β γ)).submatrix
      (finSumTwoEquivProd N).symm (finSumTwoEquivProd N).symm := by
  ext ⟨i, ⟨a, ha⟩⟩ ⟨j, ⟨b, hb⟩⟩; dsimp only [blockHermitianPartner_apply, Matrix.submatrix_apply]
  have hdiag (r : Fin 2) (hr : r = 0 ∨ r = 1) : blockPartnerBlocks N α β γ i j r r = 0 := by
    rcases hr with rfl | rfl <;> {
      simp only [blockPartnerBlocks_def, Matrix.of_apply]; split_ifs <;> simp }
  match a, b with
  | 0, 0 => exact hdiag 0 (Or.inl rfl)
  | 0, 1 =>
    change blockPartnerBlocks N α β γ i j 0 1 = complexSymTridiag N α β γ i j
    simp only [blockPartnerBlocks_def, complexSymTridiag_def, Matrix.of_apply]; split_ifs <;> simp
  | 1, 0 =>
    change blockPartnerBlocks N α β γ i j 1 0 = (complexSymTridiag N α β γ)ᴴ i j
    rw [complexSymTridiag_conjTranspose]; simp only [blockPartnerBlocks_def, complexSymTridiag_def,
      Matrix.of_apply, Pi.neg_apply, Complex.ofReal_neg]
    split_ifs <;> simp [sub_eq_add_neg, mul_neg]
  | 1, 1 => exact hdiag 1 (Or.inr rfl)

/-- The flattened block-tridiagonal partner $\mathbb{H}$ is Hermitian. -/
theorem blockHermitianPartner_isHermitian (N : ℕ) (α β γ : ℕ → ℝ) :
    (blockHermitianPartner N α β γ).IsHermitian := by
  rw [Matrix.IsHermitian, blockHermitianPartner_eq_submatrix_wielandtDescendant,
    Matrix.conjTranspose_submatrix, wielandtDescendant_conjTranspose]

/-- `blockHermitianPartner` and `wielandtDescendant (complexSymTridiag N α β γ)` share the same
characteristic polynomial. -/
theorem charpoly_blockHermitianPartner_eq_wielandtDescendant (N : ℕ) (α β γ : ℕ → ℝ) :
    (blockHermitianPartner N α β γ).charpoly =
      (wielandtDescendant (complexSymTridiag N α β γ)).charpoly := by
  rw [blockHermitianPartner_eq_submatrix_wielandtDescendant]
  exact Matrix.charpoly_reindex (finSumTwoEquivProd N) _

private lemma charpoly_comp_diagonal_fin2 {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.comp (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ (Matrix.diagonal B)).charpoly =
      ∏ i : Fin N, (B i).charpoly := by
  let M := Matrix.comp (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ (Matrix.diagonal B)
  have hbt : M.BlockTriangular Prod.fst := fun p q hpq ↦ by simp [M, ne_of_gt hpq]
  change M.charmatrix.det = ∏ i : Fin N, (B i).charpoly
  rw [hbt.charmatrix.det_fintype]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Matrix.charmatrix_toSquareBlock]
  let e : Fin 2 ≃ {p : Fin N × Fin 2 // p.1 = i} :=
    ⟨fun k ↦ ⟨(i, k), rfl⟩, fun p ↦ p.1.2, fun _ ↦ rfl, fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl)⟩
  have hsub : Matrix.reindex e.symm e.symm (M.toSquareBlock Prod.fst i) = B i := by
    ext k l; simp [M, e, Matrix.toSquareBlock_def]
  change (M.toSquareBlock Prod.fst i).charpoly = (B i).charpoly
  rw [← hsub, Matrix.charpoly_reindex]

private lemma submatrix_wielandtDescendant_diagonal {N : ℕ} (d : Fin N → ℝ) :
    (wielandtDescendant (Matrix.diagonal fun i : Fin N ↦ (d i : ℂ))).submatrix
        (finSumTwoEquivProd N).symm (finSumTwoEquivProd N).symm =
      Matrix.comp (Fin N) (Fin N) (Fin 2) (Fin 2) ℂ
        (Matrix.diagonal fun i : Fin N ↦ offDiagBlock2 (d i)) := by
  let β : ℕ → ℝ := fun k ↦ if h : k < N then d ⟨k, h⟩ else 0
  have hH : complexSymTridiag N 0 β 0 = Matrix.diagonal fun i : Fin N ↦ (d i : ℂ) := by
    ext i j; by_cases h : i = j
    · subst h; simp [β]
    · simp [complexSymTridiag_def, h, Fin.val_ne_of_ne h]
  have hB : blockPartnerBlocks N 0 β 0 = Matrix.diagonal fun i : Fin N ↦ offDiagBlock2 (d i) := by
    ext i j ⟨r, hr⟩ ⟨s, hs⟩; by_cases h : i = j
    · subst h; simp [β]
    · simp only [blockPartnerBlocks_def, Matrix.of_apply, Matrix.diagonal_apply_ne _ h,
        Fin.val_ne_of_ne h, ↓reduceIte]
      match r, s with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => split_ifs <;> simp
  rw [← hH, ← blockHermitianPartner_eq_submatrix_wielandtDescendant, blockHermitianPartner_def, hB]

/-- **Characteristic polynomial of the Wielandt descendant.** -/
theorem charpoly_wielandtDescendant {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    (wielandtDescendant H).charpoly = ∏ i : Fin N,
      (Polynomial.X ^ 2 - Polynomial.C (((Matrix.toEuclideanLin H).singularValues i : ℂ) ^ 2)) := by
  obtain ⟨U, V, hH⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary H
  let d : Fin N → ℝ := fun i ↦ (Matrix.toEuclideanLin H).singularValues i
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i : Fin N ↦ (d i : ℂ)
  let P := Matrix.fromBlocks (U : Matrix (Fin N) (Fin N) ℂ) 0 0 ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ)
  let Q := Matrix.fromBlocks ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ) 0 0 (V : Matrix (Fin N) (Fin N) ℂ)
  have hU : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have hV : (V : Matrix (Fin N) (Fin N) ℂ) * ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  have hQP : Q * P = 1 := by simp only [Q, P, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hU, hV, Matrix.fromBlocks_one]
  have hW : P * (wielandtDescendant D * Q) = wielandtDescendant H := by
    have hH' : (U : Matrix (Fin N) (Fin N) ℂ) * (D * (V : Matrix (Fin N) (Fin N) ℂ)) = H := by
      rw [← Matrix.mul_assoc]; exact hH.symm
    have hHc : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Dᴴ * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Hᴴ := by
      rw [← hH', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [P, Q, wielandtDescendant_def, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, hH', hHc]
  rw [show (wielandtDescendant H).charpoly = (wielandtDescendant D).charpoly by
      rw [← hW, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one],
    ← Matrix.charpoly_reindex (finSumTwoEquivProd N) (wielandtDescendant D)]
  change ((wielandtDescendant D).submatrix
    (finSumTwoEquivProd N).symm (finSumTwoEquivProd N).symm).charpoly = _
  rw [submatrix_wielandtDescendant_diagonal d, charpoly_comp_diagonal_fin2]
  exact Finset.prod_congr rfl fun i _ ↦ charpoly_offDiagBlock2 (d i)

/-- **Characteristic polynomial of the Hermitian block partner (finite $N$).** -/
theorem charpoly_blockHermitianPartner (N : ℕ) (α β γ : ℕ → ℝ) :
    (blockHermitianPartner N α β γ).charpoly = ∏ i : Fin N, (Polynomial.X ^ 2 - Polynomial.C
      (((Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues i : ℂ) ^ 2)) := by
  rw [charpoly_blockHermitianPartner_eq_wielandtDescendant, charpoly_wielandtDescendant]

private lemma isRoot_charpoly_blockHermitianPartner_iff_sq_eq (N : ℕ) (α β γ : ℕ → ℝ) (z : ℂ) :
    (blockHermitianPartner N α β γ).charpoly.IsRoot z ↔ ∃ i : Fin N,
      ((Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues i : ℂ) ^ 2 = z ^ 2 := by
  rw [Polynomial.IsRoot.def, charpoly_blockHermitianPartner, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]; simp only [Finset.mem_univ, true_and, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

/-- **Chiral symmetry of eigenvalues (complex form).** -/
@[simp, grind =] theorem hasEigenvalue_blockHermitianPartner_neg_iff
    (N : ℕ) (α β γ : ℕ → ℝ) (z : ℂ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockHermitianPartner N α β γ)) (-z) ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockHermitianPartner N α β γ)) z := by
  simp only [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin,
    isRoot_charpoly_blockHermitianPartner_iff_sq_eq, neg_sq]
/-- **Chiral symmetry of eigenvalues (real form).** -/
theorem hasEigenvalue_blockHermitianPartner_neg_ofReal_iff (N : ℕ) (α β γ : ℕ → ℝ) (σ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockHermitianPartner N α β γ)) (-σ : ℂ) ↔
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockHermitianPartner N α β γ)) (σ : ℂ) :=
  hasEigenvalue_blockHermitianPartner_neg_iff N α β γ (σ : ℂ)
/-- **Singular values as characteristic roots of the block partner (finite $N$).** -/
theorem isRoot_charpoly_blockHermitianPartner_iff_exists_singularValues_eq
    (N : ℕ) (α β γ : ℕ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (blockHermitianPartner N α β γ).charpoly.IsRoot (σ : ℂ) ↔
      ∃ i : Fin N, (Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues i = σ := by
  rw [isRoot_charpoly_blockHermitianPartner_iff_sq_eq]; refine exists_congr fun i ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj]
  exact sq_eq_sq₀ ((Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues_nonneg i) hσ
/-- **Singular values as eigenvalues of the Hermitian block partner (finite $N$).** -/
theorem hasEigenvalue_blockHermitianPartner_iff_exists_singularValues_eq
    (N : ℕ) (α β γ : ℕ → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (blockHermitianPartner N α β γ)) (σ : ℂ) ↔
      ∃ i : Fin N, (Matrix.toEuclideanLin (complexSymTridiag N α β γ)).singularValues i = σ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin,
    isRoot_charpoly_blockHermitianPartner_iff_exists_singularValues_eq N α β γ hσ]

/-! ### Infinite-Dimensional Unbounded Complex-Symmetric Jacobi Operator -/

/-- The formal half-line complex-symmetric Jacobi difference expression. -/
def complexJacobiFormalDiff (α β γ : ℕ → ℝ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => ((β 0 : ℂ) + Complex.I * (γ 0 : ℂ)) * f 0 + (α 0 : ℂ) * f 1
  | n + 1 => (α n : ℂ) * f n + ((β (n + 1) : ℂ) + Complex.I * (γ (n + 1) : ℂ)) * f (n + 1) +
      (α (n + 1) : ℂ) * f (n + 2)
@[simp, grind =] lemma complexJacobiFormalDiff_zero (α β γ : ℕ → ℝ) (f : ℕ → ℂ) :
    complexJacobiFormalDiff α β γ f 0 =
      ((β 0 : ℂ) + Complex.I * (γ 0 : ℂ)) * f 0 + (α 0 : ℂ) * f 1 := by rfl
@[simp, grind =] lemma complexJacobiFormalDiff_succ (α β γ : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    complexJacobiFormalDiff α β γ f (n + 1) =
      (α n : ℂ) * f n + ((β (n + 1) : ℂ) + Complex.I * (γ (n + 1) : ℂ)) * f (n + 1) +
        (α (n + 1) : ℂ) * f (n + 2) := by rfl
@[simp] lemma complexJacobiFormalDiff_zero_fun (α β γ : ℕ → ℝ) (n : ℕ) :
    complexJacobiFormalDiff α β γ 0 n = 0 := by cases n <;> simp
@[simp] lemma complexJacobiFormalDiff_add (α β γ : ℕ → ℝ) (f g : ℕ → ℂ) (n : ℕ) :
    complexJacobiFormalDiff α β γ (f + g) n =
      complexJacobiFormalDiff α β γ f n + complexJacobiFormalDiff α β γ g n := by
  cases n <;>
    simp only [complexJacobiFormalDiff_zero, complexJacobiFormalDiff_succ, Pi.add_apply] <;> ring
@[simp] lemma complexJacobiFormalDiff_smul (α β γ : ℕ → ℝ) (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    complexJacobiFormalDiff α β γ (c • f) n = c * complexJacobiFormalDiff α β γ f n := by
  cases n <;> simp only [complexJacobiFormalDiff_zero, complexJacobiFormalDiff_succ, Pi.smul_apply,
    smul_eq_mul] <;> ring
/-- Complex conjugation intertwines `complexJacobiFormalDiff` with negated imaginary part. -/
lemma complexJacobiFormalDiff_conj (α β γ : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    complexJacobiFormalDiff α β γ (fun k ↦ star (f k)) n =
      star (complexJacobiFormalDiff α β (-γ) f n) := by
  cases n <;> simp only [complexJacobiFormalDiff_zero, complexJacobiFormalDiff_succ, Pi.neg_apply,
    Complex.ofReal_neg, map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    map_neg] <;> ring

private lemma memℓp_complexJacobiFormalDiff_of_mem_finiteSupport (α β γ : ℕ → ℝ)
    {f : ℓ²Seq} (hf : f ∈ JacobiOperator.finiteSupportSubmodule) :
    Memℓp (complexJacobiFormalDiff α β γ (f : ℕ → ℂ)) 2 := by
  have h1 := (JacobiOperator.mem_maximalHalfLineJacobi_domain_iff α β f).mp
    ((JacobiOperator.minimalHalfLineJacobi_le_maximalHalfLineJacobi α β).1
      ((JacobiOperator.minimalHalfLineJacobi_domain α β).symm ▸ hf))
  have hs := (JacobiOperator.mem_finiteSupportSubmodule_iff f).mp hf
  have h2 : Memℓp (fun n : ℕ ↦ Complex.I * (γ n : ℂ) * (f : ℕ → ℂ) n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := hs.toFinset) fun n hn ↦ ?_
    have hfn : (f : ℕ → ℂ) n = 0 := by simpa [Set.Finite.mem_toFinset] using hn
    simp [hfn]
  have heq : complexJacobiFormalDiff α β γ (f : ℕ → ℂ) =
      JacobiOperator.halfLineFormalDiff α β (f : ℕ → ℂ) +
        fun n ↦ Complex.I * (γ n : ℂ) * (f : ℕ → ℂ) n := by
    ext n; cases n <;> simp only [complexJacobiFormalDiff_zero, complexJacobiFormalDiff_succ,
      JacobiOperator.halfLineFormalDiff_zero, JacobiOperator.halfLineFormalDiff_succ,
      Pi.add_apply] <;> ring
  rw [heq]; exact h1.add h2

private def seqSubmodulePMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Submodule ℂ (lp (fun _ : ℕ ↦ E) 2)) (τ : (ℕ → E) → (ℕ → E))
    (hmem : ∀ {f : lp (fun _ : ℕ ↦ E) 2}, f ∈ D → Memℓp (τ (f : ℕ → E)) 2)
    (hadd : ∀ f g n, τ (f + g) n = τ f n + τ g n)
    (hsmul : ∀ (c : ℂ) f n, τ (c • f) n = c • τ f n) :
    lp (fun _ : ℕ ↦ E) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ E) 2 where
  domain := D
  toFun := { toFun := fun f ↦ ⟨τ (f : ℕ → E), hmem f.2⟩
             map_add' := fun f g ↦ lp.ext (funext (hadd (f : ℕ → E) (g : ℕ → E)))
             map_smul' := fun c f ↦ lp.ext (funext (hsmul c (f : ℕ → E))) }

private def seqMaximalPMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (τ : (ℕ → E) → (ℕ → E)) (h0 : ∀ n, τ 0 n = 0) (hadd : ∀ f g n, τ (f + g) n = τ f n + τ g n)
    (hsmul : ∀ (c : ℂ) f n, τ (c • f) n = c • τ f n) :
    lp (fun _ : ℕ ↦ E) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ E) 2 :=
  seqSubmodulePMap
    { carrier := {f : lp (fun _ : ℕ ↦ E) 2 | Memℓp (τ (f : ℕ → E)) 2}
      zero_mem' := by rw [Set.mem_ofPred_eq, show τ ((0 : lp _ 2) : ℕ → E) = 0 from funext h0];
                      exact (0 : lp (fun _ : ℕ ↦ E) 2).2
      add_mem' := fun {f g} hf hg ↦ by
        rw [Set.mem_ofPred_eq, show τ ((f + g : lp _ 2) : ℕ → E) = τ f + τ g from funext (hadd _ _)]
        exact hf.add hg
      smul_mem' := fun c {f} hf ↦ by
        rw [Set.mem_ofPred_eq, show τ ((c • f : lp _ 2) : ℕ → E) = c • τ f from funext (hsmul c _)]
        exact hf.const_smul c } τ id hadd hsmul

/-- The minimal complex-symmetric Jacobi operator $H_{\min}(\alpha, \beta, \gamma)$ on $\ell^2$. -/
def minimalComplexJacobi (α β γ : ℕ → ℝ) : ℓ²Seq →ₗ.[ℂ] ℓ²Seq :=
  seqSubmodulePMap JacobiOperator.finiteSupportSubmodule (complexJacobiFormalDiff α β γ)
    (memℓp_complexJacobiFormalDiff_of_mem_finiteSupport α β γ)
    (complexJacobiFormalDiff_add α β γ) (fun c f n ↦ complexJacobiFormalDiff_smul α β γ c f n)
@[simp] lemma minimalComplexJacobi_domain (α β γ : ℕ → ℝ) :
    (minimalComplexJacobi α β γ).domain = JacobiOperator.finiteSupportSubmodule := by rfl
@[simp, grind =] lemma minimalComplexJacobi_apply (α β γ : ℕ → ℝ)
    (f : (minimalComplexJacobi α β γ).domain) (n : ℕ) :
    minimalComplexJacobi α β γ f n = complexJacobiFormalDiff α β γ (f : ℕ → ℂ) n := by rfl

private lemma dense_minimalComplexJacobi_domain (α β γ : ℕ → ℝ) :
    Dense ((minimalComplexJacobi α β γ).domain : Set ℓ²Seq) :=
  JacobiOperator.dense_finiteSupportSubmodule

private lemma inner_minimalComplexJacobi_single (α β γ : ℕ → ℝ) (n : ℕ)
    (hn : lp.single 2 n (1 : ℂ) ∈ (minimalComplexJacobi α β γ).domain) (g : ℓ²Seq) :
    ⟪minimalComplexJacobi α β γ ⟨lp.single 2 n (1 : ℂ), hn⟩, g⟫_ℂ =
      complexJacobiFormalDiff α β (-γ) (g : ℕ → ℂ) n := by
  have hsingle : minimalComplexJacobi α β γ ⟨lp.single 2 n (1 : ℂ), hn⟩ = match n with
      | 0 => ((β 0 : ℂ) + Complex.I * (γ 0 : ℂ)) • lp.single 2 0 1 + (α 0 : ℂ) • lp.single 2 1 1
      | k + 1 => (α k : ℂ) • lp.single 2 k 1 +
          ((β (k + 1) : ℂ) + Complex.I * (γ (k + 1) : ℂ)) • lp.single 2 (k + 1) 1 +
          (α (k + 1) : ℂ) • lp.single 2 (k + 2) 1 := by
    cases n <;> apply lp.ext <;> funext m <;> cases m <;>
      simp only [minimalComplexJacobi_apply, complexJacobiFormalDiff_zero,
        complexJacobiFormalDiff_succ, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, lp.single_apply, Pi.single_apply] <;>
      split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add] <;>
      first | contradiction | omega | congr
  rw [hsingle]; cases n <;> simp only [inner_add_left, inner_smul_left, lp.inner_single_left,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, RCLike.inner_apply, map_one, mul_one,
    complexJacobiFormalDiff_zero, complexJacobiFormalDiff_succ, Pi.neg_apply, Complex.ofReal_neg,
    mul_neg, neg_mul]

/-- The maximal complex-symmetric Jacobi operator $H_{\max}(\alpha, \beta, \gamma)$ on $\ell^2$. -/
def maximalComplexJacobi (α β γ : ℕ → ℝ) : ℓ²Seq →ₗ.[ℂ] ℓ²Seq :=
  seqMaximalPMap (complexJacobiFormalDiff α β γ) (complexJacobiFormalDiff_zero_fun α β γ)
    (complexJacobiFormalDiff_add α β γ) (fun c f n ↦ complexJacobiFormalDiff_smul α β γ c f n)
@[simp, grind =] lemma mem_maximalComplexJacobi_domain_iff (α β γ : ℕ → ℝ) (f : ℓ²Seq) :
    f ∈ (maximalComplexJacobi α β γ).domain ↔
      Memℓp (complexJacobiFormalDiff α β γ (f : ℕ → ℂ)) 2 := by rfl
@[simp, grind =] lemma maximalComplexJacobi_apply (α β γ : ℕ → ℝ)
    (f : (maximalComplexJacobi α β γ).domain) (n : ℕ) :
    maximalComplexJacobi α β γ f n = complexJacobiFormalDiff α β γ (f : ℕ → ℂ) n := by rfl
/-- `minimalComplexJacobi` is a restriction of `maximalComplexJacobi`. -/
theorem minimalComplexJacobi_le_maximalComplexJacobi (α β γ : ℕ → ℝ) :
    minimalComplexJacobi α β γ ≤ maximalComplexJacobi α β γ :=
  ⟨fun _ hf ↦ memℓp_complexJacobiFormalDiff_of_mem_finiteSupport α β γ hf,
    fun _ _ hxy ↦ lp.ext (funext fun n ↦ by
      rw [minimalComplexJacobi_apply, maximalComplexJacobi_apply, hxy])⟩

private lemma isFormalAdjoint_minimal_maximalComplexJacobi (α β γ : ℕ → ℝ) :
    (minimalComplexJacobi α β γ).IsFormalAdjoint (maximalComplexJacobi α β (-γ)) := by
  intro f g; let x0 : ℓ²Seq := f.1
  have hxs : x0 ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    have hf : x0 ∈ (minimalComplexJacobi α β γ).domain := f.2
    rwa [minimalComplexJacobi_domain, JacobiOperator.finiteSupportSubmodule_def] at hf
  have hmem (y) (hy : y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ))) :
      y ∈ (minimalComplexJacobi α β γ).domain := by
    rwa [minimalComplexJacobi_domain, JacobiOperator.finiteSupportSubmodule_def]
  exact Submodule.span_induction
    (p := fun y hy ↦ ⟪minimalComplexJacobi α β γ ⟨y, hmem y hy⟩, g.val⟫_ℂ =
      ⟪y, maximalComplexJacobi α β (-γ) g⟫_ℂ)
    (fun _ ⟨n, h⟩ ↦ by subst h; rw [inner_minimalComplexJacobi_single]; simp [lp.inner_single_left])
    (by change ⟪minimalComplexJacobi α β γ 0, _⟫_ℂ = ⟪0, _⟫_ℂ; simp)
    (fun x₁ x₂ hx₁ hx₂ ih₁ ih₂ ↦ by
      rw [show (⟨x₁ + x₂, hmem _ (Submodule.add_mem _ hx₁ hx₂)⟩ :
          (minimalComplexJacobi α β γ).domain) = ⟨x₁, hmem _ hx₁⟩ + ⟨x₂, hmem _ hx₂⟩ from rfl,
        LinearPMap.map_add, inner_add_left, inner_add_left, ih₁, ih₂])
    (fun c x₁ hx₁ ih₁ ↦ by
      rw [show (⟨c • x₁, hmem _ (Submodule.smul_mem _ c hx₁)⟩ :
          (minimalComplexJacobi α β γ).domain) = c • ⟨x₁, hmem _ hx₁⟩ from rfl,
        LinearPMap.map_smul, inner_smul_left, inner_smul_left, ih₁]) hxs

/-- **Adjoint of the minimal complex-symmetric Jacobi operator.** -/
theorem adjoint_minimalComplexJacobi (α β γ : ℕ → ℝ) :
    LinearPMap.adjoint (minimalComplexJacobi α β γ) = maximalComplexJacobi α β (-γ) := by
  have hdense := dense_minimalComplexJacobi_domain α β γ
  refine le_antisymm ?_ ((isFormalAdjoint_minimal_maximalComplexJacobi α β γ).le_adjoint hdense)
  have hcoord (g : (minimalComplexJacobi α β γ)†.domain) (n : ℕ) :
      ((minimalComplexJacobi α β γ)† g) n = complexJacobiFormalDiff α β (-γ) (g : ℕ → ℂ) n := by
    have hn : lp.single 2 n (1 : ℂ) ∈ (minimalComplexJacobi α β γ).domain :=
      (minimalComplexJacobi_domain α β γ).symm ▸ JacobiOperator.single_mem_finiteSupportSubmodule n
    have hadj := LinearPMap.adjoint_isFormalAdjoint hdense g ⟨lp.single 2 n (1 : ℂ), hn⟩
    have h1 : ⟪lp.single 2 n (1 : ℂ), (minimalComplexJacobi α β γ)† g⟫_ℂ =
        ⟪minimalComplexJacobi α β γ ⟨lp.single 2 n (1 : ℂ), hn⟩, g.val⟫_ℂ := by
      rw [← inner_conj_symm, hadj, inner_conj_symm]
    rw [inner_minimalComplexJacobi_single] at h1; simpa [lp.inner_single_left] using h1
  refine ⟨fun g hg ↦ ?_,
    fun x y hxy ↦ lp.ext (funext fun n ↦ by rw [hcoord x n, maximalComplexJacobi_apply, hxy])⟩
  rw [mem_maximalComplexJacobi_domain_iff,
    show complexJacobiFormalDiff α β (-γ) (g : ℕ → ℂ) =
      (((minimalComplexJacobi α β γ)† ⟨g, hg⟩ : ℓ²Seq) : ℕ → ℂ) from
      funext fun n ↦ (hcoord ⟨g, hg⟩ n).symm]
  exact ((minimalComplexJacobi α β γ)† ⟨g, hg⟩).2

/-! ### Infinite-Dimensional Unbounded Wielandt Descendant and Block-Tridiagonal Partner -/

section Aux
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def offDiagProdPMap (A B : H →ₗ.[ℂ] H) : WithLp 2 (H × H) →ₗ.[ℂ] WithLp 2 (H × H) where
  domain := { carrier := {x : WithLp 2 (H × H) | x.fst ∈ B.domain ∧ x.snd ∈ A.domain}
              zero_mem' := ⟨B.domain.zero_mem, A.domain.zero_mem⟩
              add_mem' := fun {_ _} hx hy ↦ ⟨B.domain.add_mem hx.1 hy.1, A.domain.add_mem hx.2 hy.2⟩
              smul_mem' := fun c {_} hx ↦ ⟨B.domain.smul_mem c hx.1, A.domain.smul_mem c hx.2⟩ }
  toFun := { toFun := fun x ↦ WithLp.toLp 2 (A ⟨x.val.snd, x.2.2⟩, B ⟨x.val.fst, x.2.1⟩)
             map_add' := fun x y ↦ (WithLp.ofLp_injective 2) (Prod.ext
               (by exact A.map_add ⟨x.val.snd, x.2.2⟩ ⟨y.val.snd, y.2.2⟩)
               (by exact B.map_add ⟨x.val.fst, x.2.1⟩ ⟨y.val.fst, y.2.1⟩))
             map_smul' := fun c x ↦ (WithLp.ofLp_injective 2) (Prod.ext
               (by exact A.map_smul c ⟨x.val.snd, x.2.2⟩)
               (by exact B.map_smul c ⟨x.val.fst, x.2.1⟩)) }

private lemma dense_offDiagProdPMap [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hdA : Dense (A.domain : Set H)) (hdB : Dense (B.domain : Set H)) :
    Dense ((offDiagProdPMap A B).domain : Set (WithLp 2 (H × H))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro y hy
  have hf : y.fst ∈ B.domainᗮ := (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
    simpa [WithLp.prod_inner_apply] using (Submodule.mem_orthogonal _ y).mp hy
      (WithLp.toLp 2 (u, (0 : H))) ⟨hu, A.domain.zero_mem⟩
  have hs : y.snd ∈ A.domainᗮ := (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ by
    simpa [WithLp.prod_inner_apply] using (Submodule.mem_orthogonal _ y).mp hy
      (WithLp.toLp 2 ((0 : H), v)) ⟨B.domain.zero_mem, hv⟩
  have hB0 := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdB)
  have hA0 := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdA)
  exact (WithLp.ofLp_injective 2) (Prod.ext
    ((Submodule.mem_bot ℂ).mp (hB0 ▸ hf)) ((Submodule.mem_bot ℂ).mp (hA0 ▸ hs)))

private lemma isFormalAdjoint_offDiagProdPMap {A₁ B₁ A₂ B₂ : H →ₗ.[ℂ] H}
    (hAB : A₁.IsFormalAdjoint B₂) (hBA : B₁.IsFormalAdjoint A₂) :
    (offDiagProdPMap A₁ B₁).IsFormalAdjoint (offDiagProdPMap A₂ B₂) := fun x y ↦ by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪A₁ ⟨x.val.snd, x.2.2⟩, y.val.fst⟫_ℂ + ⟪B₁ ⟨x.val.fst, x.2.1⟩, y.val.snd⟫_ℂ =
    ⟪x.val.fst, A₂ ⟨y.val.snd, y.2.2⟩⟫_ℂ + ⟪x.val.snd, B₂ ⟨y.val.fst, y.2.1⟩⟫_ℂ
  rw [hAB ⟨x.val.snd, x.2.2⟩ ⟨y.val.fst, y.2.1⟩, hBA ⟨x.val.fst, x.2.1⟩ ⟨y.val.snd, y.2.2⟩,
    add_comm]

private lemma adjoint_offDiagProdPMap [CompleteSpace H] {A B : H →ₗ.[ℂ] H}
    (hdA : Dense (A.domain : Set H)) (hdB : Dense (B.domain : Set H)) :
    (offDiagProdPMap A B)† = offDiagProdPMap B† A† := by
  have hdense := dense_offDiagProdPMap hdA hdB
  refine le_antisymm ?_ ((isFormalAdjoint_offDiagProdPMap
    (LinearPMap.adjoint_isFormalAdjoint hdA).symm
    (LinearPMap.adjoint_isFormalAdjoint hdB).symm).le_adjoint hdense)
  have hA0 : A ⟨0, A.domain.zero_mem⟩ = 0 := A.map_zero
  have hB0 : B ⟨0, B.domain.zero_mem⟩ = 0 := B.map_zero
  have hsub (y : (offDiagProdPMap A B)†.domain) :
      ∃ (hf : y.val.fst ∈ A†.domain) (hs : y.val.snd ∈ B†.domain),
        (offDiagProdPMap A B)† y = WithLp.toLp 2 (B† ⟨y.val.snd, hs⟩, A† ⟨y.val.fst, hf⟩) := by
    let z := (offDiagProdPMap A B)† y
    have hp1 (u : B.domain) : ⟪z.fst, u.val⟫_ℂ = ⟪y.val.snd, B u⟫_ℂ := by
      simpa [z, offDiagProdPMap, WithLp.prod_inner_apply, hA0] using
        LinearPMap.adjoint_isFormalAdjoint hdense y ⟨WithLp.toLp 2 (u.val, 0),
          ⟨u.2, A.domain.zero_mem⟩⟩
    have hp2 (v : A.domain) : ⟪z.snd, v.val⟫_ℂ = ⟪y.val.fst, A v⟫_ℂ := by
      simpa [z, offDiagProdPMap, WithLp.prod_inner_apply, hB0] using
        LinearPMap.adjoint_isFormalAdjoint hdense y ⟨WithLp.toLp 2 (0, v.val),
          ⟨B.domain.zero_mem, v.2⟩⟩
    have hs := LinearPMap.mem_adjoint_domain_of_exists y.val.snd ⟨z.fst, hp1⟩
    have hf := LinearPMap.mem_adjoint_domain_of_exists y.val.fst ⟨z.snd, hp2⟩
    exact ⟨hf, hs, (WithLp.ofLp_injective 2) (Prod.ext
      (LinearPMap.adjoint_apply_eq hdB ⟨y.val.snd, hs⟩ hp1).symm
      (LinearPMap.adjoint_apply_eq hdA ⟨y.val.fst, hf⟩ hp2).symm)⟩
  refine ⟨fun y hy ↦ let ⟨hf, hs, _⟩ := hsub ⟨y, hy⟩; ⟨hf, hs⟩, fun x y hxy ↦ ?_⟩
  obtain ⟨_, _, heq⟩ := hsub x; rw [heq]
  exact (WithLp.ofLp_injective 2) (Prod.ext (congrArg B† (Subtype.ext (congrArg WithLp.snd hxy)))
    (congrArg A† (Subtype.ext (congrArg WithLp.fst hxy))))

private lemma exists_offDiagProdPMap_eigenvector_iff (A B : H →ₗ.[ℂ] H)
    (hker : (∃ u : B.domain, u.val ≠ 0 ∧ B u = 0) → ∃ v : A.domain, v.val ≠ 0 ∧ A v = 0) (σ : ℝ) :
    (∃ x : (offDiagProdPMap A B).domain, x.val ≠ 0 ∧ offDiagProdPMap A B x = (σ : ℂ) • x.val) ↔
      (∃ v : A.domain, v.val ≠ 0 ∧ ∃ hv : A v ∈ B.domain,
        B ⟨A v, hv⟩ = ((σ ^ 2 : ℝ) : ℂ) • v.val) := by
  refine ⟨fun ⟨x, hx_ne, hx_eq⟩ ↦ ?_, fun ⟨v, hv_ne, hv_dom, hv_eq⟩ ↦ ?_⟩
  · let u : B.domain := ⟨x.val.fst, x.2.1⟩; let v : A.domain := ⟨x.val.snd, x.2.2⟩
    have h1 : A v = (σ : ℂ) • u.val := congrArg WithLp.fst hx_eq
    have h2 : B u = (σ : ℂ) • v.val := congrArg WithLp.snd hx_eq
    by_cases hv0 : v.val = 0
    · have hu_ne : u.val ≠ 0 := fun hu0 ↦ hx_ne ((WithLp.ofLp_injective 2) (Prod.ext hu0 hv0))
      have hσ0 : (σ : ℂ) = 0 := (smul_eq_zero.mp (by
        rw [← h1, show v = 0 from Subtype.ext hv0, A.map_zero])).resolve_right hu_ne
      obtain ⟨v', hv'_ne, hv'_ker⟩ := hker ⟨u, hu_ne, by rw [h2, hv0, smul_zero]⟩
      refine ⟨v', hv'_ne, hv'_ker.symm ▸ B.domain.zero_mem, ?_⟩
      rw [show (⟨A v', hv'_ker.symm ▸ B.domain.zero_mem⟩ : B.domain) = 0 from Subtype.ext hv'_ker,
        B.map_zero, Complex.ofReal_eq_zero.mp hσ0]; simp
    · have hv_dom : A v ∈ B.domain := h1 ▸ B.domain.smul_mem (σ : ℂ) u.2
      exact ⟨v, hv0, hv_dom, by rw [show (⟨A v, hv_dom⟩ : B.domain) = (σ : ℂ) • u from
        Subtype.ext h1, B.map_smul, h2, smul_smul, Complex.ofReal_pow, sq]⟩
  · by_cases hσ : σ = 0
    · subst hσ; simp only [sq, mul_zero, Complex.ofReal_zero, zero_smul] at hv_eq ⊢
      by_cases hAv : A v = 0
      · exact ⟨⟨WithLp.toLp 2 (0, v.val), ⟨B.domain.zero_mem, v.2⟩⟩,
          fun h0 ↦ hv_ne (congrArg WithLp.snd h0),
          (WithLp.ofLp_injective 2) (Prod.ext hAv (by exact B.map_zero))⟩
      · exact ⟨⟨WithLp.toLp 2 (A v, 0), ⟨hv_dom, A.domain.zero_mem⟩⟩,
          fun h0 ↦ hAv (congrArg WithLp.fst h0),
          (WithLp.ofLp_injective 2) (Prod.ext (by exact A.map_zero) hv_eq)⟩
    · have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      have hu_mem : (σ : ℂ)⁻¹ • A v ∈ B.domain := B.domain.smul_mem (σ : ℂ)⁻¹ hv_dom
      refine ⟨⟨WithLp.toLp 2 ((σ : ℂ)⁻¹ • A v, v.val), ⟨hu_mem, v.2⟩⟩,
        fun h0 ↦ hv_ne (congrArg WithLp.snd h0), (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)⟩
      · change A v = (σ : ℂ) • ((σ : ℂ)⁻¹ • A v); rw [smul_smul, mul_inv_cancel₀ hσC, one_smul]
      · change B ((σ : ℂ)⁻¹ • ⟨A v, hv_dom⟩) = (σ : ℂ) • v.val
        rw [B.map_smul, hv_eq, smul_smul, Complex.ofReal_pow, sq, inv_mul_cancel_left₀ hσC]

private lemma exists_unitaryConj_eigenvector_iff [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (c : ℂ) :
    (∃ Ψ : (LinearPMap.unitaryConj U T).domain,
      Ψ.val ≠ 0 ∧ LinearPMap.unitaryConj U T Ψ = c • Ψ.val) ↔
      (∃ x : T.domain, x.val ≠ 0 ∧ T x = c • x.val) :=
  ⟨fun ⟨Ψ, hΨ_ne, hΨ_eq⟩ ↦ ⟨⟨U.symm Ψ.val,
      (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := T)).mp Ψ.2⟩,
    fun h0 ↦ hΨ_ne (by simpa using congrArg U h0), by
      rw [LinearPMap.unitaryConj_apply] at hΨ_eq
      simpa only [LinearIsometryEquiv.symm_apply_apply, map_smul] using congrArg U.symm hΨ_eq⟩,
   fun ⟨x, hx_ne, hx_eq⟩ ↦ ⟨⟨U x.val, LinearPMap.map_mem_unitaryConj_domain U T x⟩,
    fun h0 ↦ hx_ne (by simpa using congrArg U.symm h0), by
      rw [LinearPMap.unitaryConj_apply_map, hx_eq, map_smul]⟩⟩
end Aux

/-- The unbounded minimal Wielandt descendant on $\ell^2 \oplus_2 \ell^2$. -/
def minimalWielandtJacobi (α β γ : ℕ → ℝ) : ℓ²Prod →ₗ.[ℂ] ℓ²Prod :=
  offDiagProdPMap (minimalComplexJacobi α β γ) (minimalComplexJacobi α β (-γ))
@[simp, grind =] lemma mem_minimalWielandtJacobi_domain_iff (α β γ : ℕ → ℝ) (x : ℓ²Prod) :
    x ∈ (minimalWielandtJacobi α β γ).domain ↔
      x.fst ∈ JacobiOperator.finiteSupportSubmodule ∧
        x.snd ∈ JacobiOperator.finiteSupportSubmodule := by
  change x.fst ∈ (minimalComplexJacobi α β (-γ)).domain ∧
    x.snd ∈ (minimalComplexJacobi α β γ).domain ↔ _
  rw [minimalComplexJacobi_domain, minimalComplexJacobi_domain]

/-- The unbounded maximal Wielandt descendant on $\ell^2 \oplus_2 \ell^2$. -/
def maximalWielandtJacobi (α β γ : ℕ → ℝ) : ℓ²Prod →ₗ.[ℂ] ℓ²Prod :=
  offDiagProdPMap (maximalComplexJacobi α β γ) (maximalComplexJacobi α β (-γ))
@[simp, grind =] lemma mem_maximalWielandtJacobi_domain_iff (α β γ : ℕ → ℝ) (x : ℓ²Prod) :
    x ∈ (maximalWielandtJacobi α β γ).domain ↔
      x.fst ∈ (maximalComplexJacobi α β (-γ)).domain ∧
        x.snd ∈ (maximalComplexJacobi α β γ).domain := by rfl
/-- The minimal Wielandt descendant is formally self-adjoint (symmetric). -/
theorem isFormalAdjoint_minimalWielandtJacobi (α β γ : ℕ → ℝ) :
    (minimalWielandtJacobi α β γ).IsFormalAdjoint (minimalWielandtJacobi α β γ) :=
  isFormalAdjoint_offDiagProdPMap
    ((isFormalAdjoint_minimal_maximalComplexJacobi α β γ).mono le_rfl
      (minimalComplexJacobi_le_maximalComplexJacobi α β (-γ)))
    ((isFormalAdjoint_minimal_maximalComplexJacobi α β (-γ)).mono le_rfl
      (by simpa only [neg_neg] using minimalComplexJacobi_le_maximalComplexJacobi α β γ))
/-- **Adjoint of the minimal Wielandt descendant.** -/
theorem adjoint_minimalWielandtJacobi (α β γ : ℕ → ℝ) :
    LinearPMap.adjoint (minimalWielandtJacobi α β γ) = maximalWielandtJacobi α β γ := by
  change (offDiagProdPMap (minimalComplexJacobi α β γ) (minimalComplexJacobi α β (-γ)))† =
    offDiagProdPMap (maximalComplexJacobi α β γ) (maximalComplexJacobi α β (-γ))
  rw [adjoint_offDiagProdPMap (dense_minimalComplexJacobi_domain α β γ)
    (dense_minimalComplexJacobi_domain α β (-γ)), adjoint_minimalComplexJacobi,
    adjoint_minimalComplexJacobi, neg_neg]

private def pairEuclidean2 (u v : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => v
private lemma norm_pairEuclidean2_sq (u v : ℂ) : ‖pairEuclidean2 u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
private lemma memℓp_two_iff_summable_norm_sq {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) :
    Memℓp f 2 ↔ Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
private lemma memℓp_euclidean2_iff (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) :
    Memℓp Ψ 2 ↔ Memℓp (fun k ↦ Ψ k 0) 2 ∧ Memℓp (fun k ↦ Ψ k 1) 2 := by
  simp only [memℓp_two_iff_summable_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun h ↦ ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)) h,
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)) h⟩, fun ⟨h0, h1⟩ ↦ h0.add h1⟩

private lemma hasSum_norm_sq_lp_gen {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : HasSum (fun n : ℕ ↦ ‖f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f

/-- **Pushnitski–Štampach Hilbert-space unitary isomorphism ($N = \infty$).** -/
def pushnitskiStampachEquiv : ℓ²Prod ≃ₗᵢ[ℂ] ℓ²Block where
  toFun x := ⟨fun k ↦ pairEuclidean2 (x.fst k) (x.snd k),
    (memℓp_euclidean2_iff _).mpr ⟨x.fst.2, x.snd.2⟩⟩
  invFun Ψ := WithLp.toLp 2 (⟨fun k ↦ Ψ k 0, ((memℓp_euclidean2_iff _).mp Ψ.2).1⟩,
    ⟨fun k ↦ Ψ k 1, ((memℓp_euclidean2_iff _).mp Ψ.2).2⟩)
  left_inv _ := (WithLp.ofLp_injective 2) (Prod.ext (lp.ext rfl) (lp.ext rfl))
  right_inv _ := lp.ext (funext fun _ ↦ (WithLp.ofLp_injective 2)
    (funext fun ⟨i, _⟩ ↦ by match i with | 0 | 1 => rfl))
  map_add' _ _ := lp.ext (funext fun _ ↦ (WithLp.ofLp_injective 2)
    (funext fun ⟨i, _⟩ ↦ by match i with | 0 | 1 => rfl))
  map_smul' _ _ := lp.ext (funext fun _ ↦ (WithLp.ofLp_injective 2)
    (funext fun ⟨i, _⟩ ↦ by match i with | 0 | 1 => rfl))
  norm_map' x := by
    let Ψ : ℓ²Block := ⟨fun k ↦ pairEuclidean2 (x.fst k) (x.snd k),
      (memℓp_euclidean2_iff _).mpr ⟨x.fst.2, x.snd.2⟩⟩
    change ‖Ψ‖ = ‖x‖
    have hx : HasSum (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) (‖x‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact ((hasSum_norm_sq_lp_gen x.fst).add (hasSum_norm_sq_lp_gen x.snd)).congr_fun fun n ↦
        norm_pairEuclidean2_sq (x.fst n) (x.snd n)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hasSum_norm_sq_lp_gen Ψ).unique hx)
@[simp, grind =] lemma pushnitskiStampachEquiv_apply_zero (x : ℓ²Prod) (k : ℕ) :
    pushnitskiStampachEquiv x k 0 = x.fst k := by rfl
@[simp, grind =] lemma pushnitskiStampachEquiv_apply_one (x : ℓ²Prod) (k : ℕ) :
    pushnitskiStampachEquiv x k 1 = x.snd k := by rfl
@[simp, grind =] lemma pushnitskiStampachEquiv_symm_fst (Ψ : ℓ²Block) (k : ℕ) :
    (pushnitskiStampachEquiv.symm Ψ).fst k = Ψ k 0 := by rfl
@[simp, grind =] lemma pushnitskiStampachEquiv_symm_snd (Ψ : ℓ²Block) (k : ℕ) :
    (pushnitskiStampachEquiv.symm Ψ).snd k = Ψ k 1 := by rfl

/-- The formal half-line $2 \times 2$ block-tridiagonal difference expression on $\mathbb{C}^2$. -/
def blockPartnerFormalDiff (α β γ : ℕ → ℝ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) : ℕ → EuclideanSpace ℂ (Fin 2)
  | 0 => Matrix.toEuclideanLin (diagBlock2 (β 0) (γ 0)) (Ψ 0) +
      Matrix.toEuclideanLin (offDiagBlock2 (α 0)) (Ψ 1)
  | n + 1 => Matrix.toEuclideanLin (offDiagBlock2 (α n)) (Ψ n) +
      Matrix.toEuclideanLin (diagBlock2 (β (n + 1)) (γ (n + 1))) (Ψ (n + 1)) +
      Matrix.toEuclideanLin (offDiagBlock2 (α (n + 1))) (Ψ (n + 2))
@[simp, grind =] lemma blockPartnerFormalDiff_zero (α β γ : ℕ → ℝ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) : blockPartnerFormalDiff α β γ Ψ 0 =
      Matrix.toEuclideanLin (diagBlock2 (β 0) (γ 0)) (Ψ 0) +
        Matrix.toEuclideanLin (offDiagBlock2 (α 0)) (Ψ 1) := by rfl
@[simp, grind =] lemma blockPartnerFormalDiff_succ (α β γ : ℕ → ℝ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) : blockPartnerFormalDiff α β γ Ψ (n + 1) =
      Matrix.toEuclideanLin (offDiagBlock2 (α n)) (Ψ n) +
        Matrix.toEuclideanLin (diagBlock2 (β (n + 1)) (γ (n + 1))) (Ψ (n + 1)) +
        Matrix.toEuclideanLin (offDiagBlock2 (α (n + 1))) (Ψ (n + 2)) := by rfl
private lemma toEuclideanLin_fin2_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (w : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanLin M w i = M i 0 * w 0 + M i 1 * w 1 := by
  change (M *ᵥ w.ofLp) i = M i 0 * w 0 + M i 1 * w 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] theorem blockPartnerFormalDiff_apply_zero (α β γ : ℕ → ℝ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    blockPartnerFormalDiff α β γ Ψ n 0 = complexJacobiFormalDiff α β γ (fun k ↦ Ψ k 1) n := by
  cases n <;> simp [blockPartnerFormalDiff_zero, blockPartnerFormalDiff_succ,
    toEuclideanLin_fin2_apply]
@[simp, grind =] theorem blockPartnerFormalDiff_apply_one (α β γ : ℕ → ℝ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    blockPartnerFormalDiff α β γ Ψ n 1 = complexJacobiFormalDiff α β (-γ) (fun k ↦ Ψ k 0) n := by
  cases n <;> simp [blockPartnerFormalDiff_zero, blockPartnerFormalDiff_succ,
    toEuclideanLin_fin2_apply, sub_eq_add_neg, mul_neg]
private lemma blockPartnerFormalDiff_add (α β γ : ℕ → ℝ)
    (Ψ Φ : ℕ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    blockPartnerFormalDiff α β γ (Ψ + Φ) n =
      blockPartnerFormalDiff α β γ Ψ n + blockPartnerFormalDiff α β γ Φ n := by
  cases n <;>
    simp only [blockPartnerFormalDiff_zero, blockPartnerFormalDiff_succ, Pi.add_apply, map_add] <;>
    abel
private lemma blockPartnerFormalDiff_smul (α β γ : ℕ → ℝ) (c : ℂ)
    (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    blockPartnerFormalDiff α β γ (c • Ψ) n = c • blockPartnerFormalDiff α β γ Ψ n := by
  cases n <;> simp only [blockPartnerFormalDiff_zero, blockPartnerFormalDiff_succ, Pi.smul_apply,
    map_smul, smul_add]

/-- The submodule of finitely supported sequences in $\ell^2(\mathbb{N}; \mathbb{C}^2)$. -/
def finiteSupportBlockSubmodule : Submodule ℂ ℓ²Block :=
  (minimalWielandtJacobi 0 0 0).domain.comap pushnitskiStampachEquiv.symm.toLinearMap
private lemma memℓp_blockPartnerFormalDiff_of_mem_finiteSupport (α β γ : ℕ → ℝ)
    {Ψ : ℓ²Block} (hΨ : Ψ ∈ finiteSupportBlockSubmodule) :
    Memℓp (blockPartnerFormalDiff α β γ (Ψ : ℕ → EuclideanSpace ℂ (Fin 2))) 2 := by
  let x := pushnitskiStampachEquiv.symm Ψ
  have hx := (mem_minimalWielandtJacobi_domain_iff 0 0 0 x).mp hΨ
  rw [memℓp_euclidean2_iff, show (fun k ↦ blockPartnerFormalDiff α β γ (Ψ : ℕ → _) k 0) =
      complexJacobiFormalDiff α β γ (x.snd : ℕ → ℂ) from
      funext (blockPartnerFormalDiff_apply_zero α β γ _),
    show (fun k ↦ blockPartnerFormalDiff α β γ (Ψ : ℕ → _) k 1) =
      complexJacobiFormalDiff α β (-γ) (x.fst : ℕ → ℂ) from
      funext (blockPartnerFormalDiff_apply_one α β γ _)]
  exact ⟨memℓp_complexJacobiFormalDiff_of_mem_finiteSupport α β γ hx.2,
    memℓp_complexJacobiFormalDiff_of_mem_finiteSupport α β (-γ) hx.1⟩

/-- The minimal $2 \times 2$ block-tridiagonal Hermitian partner on $\ell^2$. -/
def minimalBlockPartnerJacobi (α β γ : ℕ → ℝ) : ℓ²Block →ₗ.[ℂ] ℓ²Block :=
  seqSubmodulePMap finiteSupportBlockSubmodule (blockPartnerFormalDiff α β γ)
    (memℓp_blockPartnerFormalDiff_of_mem_finiteSupport α β γ)
    (blockPartnerFormalDiff_add α β γ) (blockPartnerFormalDiff_smul α β γ)
@[simp] lemma minimalBlockPartnerJacobi_domain (α β γ : ℕ → ℝ) :
    (minimalBlockPartnerJacobi α β γ).domain = finiteSupportBlockSubmodule := by rfl
@[simp, grind =] lemma minimalBlockPartnerJacobi_apply (α β γ : ℕ → ℝ)
    (Ψ : (minimalBlockPartnerJacobi α β γ).domain) (n : ℕ) :
    minimalBlockPartnerJacobi α β γ Ψ n =
      blockPartnerFormalDiff α β γ (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) n := by rfl

/-- The maximal $2 \times 2$ block-tridiagonal Hermitian partner on $\ell^2$. -/
def maximalBlockPartnerJacobi (α β γ : ℕ → ℝ) : ℓ²Block →ₗ.[ℂ] ℓ²Block :=
  seqMaximalPMap (blockPartnerFormalDiff α β γ) (fun n ↦ by cases n <;> simp)
    (blockPartnerFormalDiff_add α β γ) (blockPartnerFormalDiff_smul α β γ)
@[simp, grind =] lemma mem_maximalBlockPartnerJacobi_domain_iff (α β γ : ℕ → ℝ) (Ψ : ℓ²Block) :
    Ψ ∈ (maximalBlockPartnerJacobi α β γ).domain ↔
      Memℓp (blockPartnerFormalDiff α β γ (Ψ : ℕ → EuclideanSpace ℂ (Fin 2))) 2 := by rfl
@[simp, grind =] lemma maximalBlockPartnerJacobi_apply (α β γ : ℕ → ℝ)
    (Ψ : (maximalBlockPartnerJacobi α β γ).domain) (n : ℕ) :
    maximalBlockPartnerJacobi α β γ Ψ n =
      blockPartnerFormalDiff α β γ (Ψ : ℕ → EuclideanSpace ℂ (Fin 2)) n := by rfl

private lemma unitaryConj_offDiagProdPMap_eq (α β γ : ℕ → ℝ)
    (A B : ℓ²Seq →ₗ.[ℂ] ℓ²Seq) (S : ℓ²Block →ₗ.[ℂ] ℓ²Block)
    (hdom : (LinearPMap.unitaryConj pushnitskiStampachEquiv (offDiagProdPMap A B)).domain =
      S.domain)
    (hA : ∀ f n, A f n = complexJacobiFormalDiff α β γ (f : ℕ → ℂ) n)
    (hB : ∀ f n, B f n = complexJacobiFormalDiff α β (-γ) (f : ℕ → ℂ) n)
    (hS : ∀ Ψ n, S Ψ n = blockPartnerFormalDiff α β γ (Ψ : ℕ → _) n) :
    LinearPMap.unitaryConj pushnitskiStampachEquiv (offDiagProdPMap A B) = S := by
  refine LinearPMap.ext hdom fun Ψ hΨ₁ hΨ₂ ↦ lp.ext (funext fun n ↦
    (WithLp.ofLp_injective 2) (funext fun ⟨i, hi⟩ ↦ ?_))
  change (LinearPMap.unitaryConj pushnitskiStampachEquiv (offDiagProdPMap A B) ⟨Ψ, hΨ₁⟩) n ⟨i, hi⟩ =
    S ⟨Ψ, hΨ₂⟩ n ⟨i, hi⟩
  rw [LinearPMap.unitaryConj_apply, hS]; match i with
  | 0 => change pushnitskiStampachEquiv _ n 0 = blockPartnerFormalDiff α β γ _ n 0
         rw [pushnitskiStampachEquiv_apply_zero, blockPartnerFormalDiff_apply_zero]; exact hA _ n
  | 1 => change pushnitskiStampachEquiv _ n 1 = blockPartnerFormalDiff α β γ _ n 1
         rw [pushnitskiStampachEquiv_apply_one, blockPartnerFormalDiff_apply_one]; exact hB _ n

/-- **Unitary conjugation of the minimal Wielandt descendant ($N = \infty$).** -/
theorem unitaryConj_pushnitskiStampachEquiv_minimalWielandtJacobi (α β γ : ℕ → ℝ) :
    LinearPMap.unitaryConj pushnitskiStampachEquiv (minimalWielandtJacobi α β γ) =
      minimalBlockPartnerJacobi α β γ :=
  unitaryConj_offDiagProdPMap_eq α β γ _ _ _
    (by ext Ψ; rw [LinearPMap.mem_unitaryConj_domain_iff,
      show pushnitskiStampachEquiv.symm Ψ ∈ (offDiagProdPMap _ _).domain ↔ _ from
        mem_minimalWielandtJacobi_domain_iff α β γ _,
      minimalBlockPartnerJacobi_domain]; exact (mem_minimalWielandtJacobi_domain_iff 0 0 0 _).symm)
    (minimalComplexJacobi_apply α β γ) (minimalComplexJacobi_apply α β (-γ))
    (minimalBlockPartnerJacobi_apply α β γ)

/-- **Unitary conjugation of the maximal Wielandt descendant ($N = \infty$).** -/
theorem unitaryConj_pushnitskiStampachEquiv_maximalWielandtJacobi (α β γ : ℕ → ℝ) :
    LinearPMap.unitaryConj pushnitskiStampachEquiv (maximalWielandtJacobi α β γ) =
      maximalBlockPartnerJacobi α β γ :=
  unitaryConj_offDiagProdPMap_eq α β γ _ _ _
    (by ext Ψ; rw [LinearPMap.mem_unitaryConj_domain_iff,
      show pushnitskiStampachEquiv.symm Ψ ∈ (offDiagProdPMap _ _).domain ↔ _ from
        mem_maximalWielandtJacobi_domain_iff α β γ _,
      mem_maximalComplexJacobi_domain_iff, mem_maximalComplexJacobi_domain_iff,
      mem_maximalBlockPartnerJacobi_domain_iff, memℓp_euclidean2_iff,
      show (fun k ↦ blockPartnerFormalDiff α β γ (Ψ : ℕ → _) k 0) =
        complexJacobiFormalDiff α β γ (fun k ↦ Ψ k 1) from
        funext (blockPartnerFormalDiff_apply_zero α β γ _),
      show (fun k ↦ blockPartnerFormalDiff α β γ (Ψ : ℕ → _) k 1) =
        complexJacobiFormalDiff α β (-γ) (fun k ↦ Ψ k 0) from
        funext (blockPartnerFormalDiff_apply_one α β γ _)]; exact and_comm)
    (maximalComplexJacobi_apply α β γ) (maximalComplexJacobi_apply α β (-γ))
    (maximalBlockPartnerJacobi_apply α β γ)

/-- `minimalBlockPartnerJacobi α β γ` is formally self-adjoint. -/
theorem isFormalAdjoint_minimalBlockPartnerJacobi (α β γ : ℕ → ℝ) :
    (minimalBlockPartnerJacobi α β γ).IsFormalAdjoint (minimalBlockPartnerJacobi α β γ) := by
  rw [← unitaryConj_pushnitskiStampachEquiv_minimalWielandtJacobi]
  exact (isFormalAdjoint_minimalWielandtJacobi α β γ).unitaryConj

/-- **Point singular values via the Hermitian block partner ($N = \infty$).** For arbitrary real
sequences $\alpha, \beta, \gamma : \mathbb{N} \to \mathbb{R}$ and any $\sigma \in \mathbb{R}$,
$(\sigma : \mathbb{C})$ is an eigenvalue of `maximalBlockPartnerJacobi α β γ` iff $\sigma^2$ is an
eigenvalue of $H_{\max}(-\gamma) H_{\max}(\gamma)$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem exists_maximalBlockPartnerJacobi_eigenvector_iff (α β γ : ℕ → ℝ) (σ : ℝ) :
    (∃ Ψ : (maximalBlockPartnerJacobi α β γ).domain,
      (Ψ : ℓ²Block) ≠ 0 ∧ maximalBlockPartnerJacobi α β γ Ψ = (σ : ℂ) • (Ψ : ℓ²Block)) ↔
      (∃ v : (maximalComplexJacobi α β γ).domain, (v : ℓ²Seq) ≠ 0 ∧
        ∃ hv : maximalComplexJacobi α β γ v ∈ (maximalComplexJacobi α β (-γ)).domain,
          maximalComplexJacobi α β (-γ) ⟨maximalComplexJacobi α β γ v, hv⟩ =
            ((σ ^ 2 : ℝ) : ℂ) • (v : ℓ²Seq)) := by
  have hW : maximalWielandtJacobi α β γ =
      offDiagProdPMap (maximalComplexJacobi α β γ) (maximalComplexJacobi α β (-γ)) := rfl
  rw [← unitaryConj_pushnitskiStampachEquiv_maximalWielandtJacobi,
    exists_unitaryConj_eigenvector_iff, hW]
  refine exists_offDiagProdPMap_eigenvector_iff (maximalComplexJacobi α β γ)
    (maximalComplexJacobi α β (-γ)) (fun ⟨u, hu_ne, hu_ker⟩ ↦ ?_) σ
  let v' : ℓ²Seq := ⟨fun k : ℕ ↦ star (u.val k), by
    change Memℓp (fun k : ℕ ↦ star (u.val k)) 2; have hu2 : Memℓp (u.val : ℕ → ℂ) 2 := u.val.2
    rw [memℓp_two_iff_summable_norm_sq] at hu2 ⊢; simpa only [norm_star] using hu2⟩
  have hdiff : complexJacobiFormalDiff α β γ (v' : ℕ → ℂ) = 0 := by
    ext n; change complexJacobiFormalDiff α β γ (fun k ↦ star (u.val k)) n = 0
    rw [complexJacobiFormalDiff_conj, ← maximalComplexJacobi_apply,
      show maximalComplexJacobi α β (-γ) u n = 0 from
        congrArg (fun f : ℓ²Seq ↦ f n) hu_ker, star_zero]
  have hmem : v' ∈ (maximalComplexJacobi α β γ).domain := by
    rw [mem_maximalComplexJacobi_domain_iff, hdiff]; exact (0 : ℓ²Seq).2
  exact ⟨⟨v', hmem⟩, fun h0 ↦ hu_ne (lp.ext (funext fun k ↦
    star_eq_zero.mp (congrArg (fun f : ℓ²Seq ↦ f k) h0))),
    lp.ext (funext fun n ↦ by rw [maximalComplexJacobi_apply]; exact congrFun hdiff n)⟩

/-- **Chiral symmetry of eigenvalues ($N = \infty$).** -/
theorem exists_maximalBlockPartnerJacobi_eigenvector_neg_iff (α β γ : ℕ → ℝ) (σ : ℝ) :
    (∃ Ψ : (maximalBlockPartnerJacobi α β γ).domain,
      (Ψ : ℓ²Block) ≠ 0 ∧ maximalBlockPartnerJacobi α β γ Ψ = (-σ : ℂ) • (Ψ : ℓ²Block)) ↔
      (∃ Ψ : (maximalBlockPartnerJacobi α β γ).domain,
        (Ψ : ℓ²Block) ≠ 0 ∧ maximalBlockPartnerJacobi α β γ Ψ = (σ : ℂ) • (Ψ : ℓ²Block)) := by
  rw [show (-σ : ℂ) = ((-σ : ℝ) : ℂ) from (Complex.ofReal_neg σ).symm,
    exists_maximalBlockPartnerJacobi_eigenvector_iff,
    exists_maximalBlockPartnerJacobi_eigenvector_iff, neg_sq]

end Papers.arxiv_2504_16424

end
