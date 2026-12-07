module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact

/-!
# Pivoted Cholesky Kernels, Schur-Complement Residuals, and Diagonal Lipschitz Regularity

Core definitions and structural identities for the continuous pivoted Cholesky algorithm of
Jeong, Townsend, and Wang (`arXiv:2509.13582v3`):

1. **Iterative pivoted Cholesky (`choleskyResidual`, `choleskyApprox`)**: recursive rank-one
   updates $R_0 = K$, $R_{k+1}(x, y) = R_k(x, y) - R_k(x, z_k) R_k(z_k, y) / R_k(z_k, z_k)$.
2. **Schur-complement / Nyström residual (`kernelGramMatrix`, `nystromApprox`, `schurResidual`)**:
   $R_Z(x, y) = K(x, y) - k_Z(x)^\top K_Z^{-1} k_Z(y)$ and its single-pivot block-inverse update
   `schurResidual_snoc`.
3. **Equivalence & structural properties (`choleskyResidual_eq_schurResidual`)**: equality of the
   iterative Cholesky residual and the Schur-complement residual on pairwise distinct pivots,
   yielding positive semidefiniteness, diagonal nonnegativity, off-diagonal Cauchy--Schwarz
   control, diagonal monotonicity, nodal vanishing, and pivot-order invariance.
4. **Diagonal Lipschitz regularity, residual supremum norm, and complete pivoting**:
   `IsDiagonalLipschitz`, `residualSupNorm`, diagonal-maximization `IsCompletePivoting`,
   domain-restricted SPD lifting lemmas (`DomainRestrictedSPD`), and existence of complete
   pivoting on compact domains (`exists_isCompletePivoting_of_isCompact`).

## Main declarations

* `Papers.arxiv_2509_13582.choleskyResidual`, `Papers.arxiv_2509_13582.choleskyApprox`
* `Papers.arxiv_2509_13582.kernelGramMatrix`, `Papers.arxiv_2509_13582.nystromApprox`,
  `Papers.arxiv_2509_13582.schurResidual`
* `Papers.arxiv_2509_13582.schurResidual_snoc`,
  `Papers.arxiv_2509_13582.choleskyResidual_eq_schurResidual`
* `Papers.arxiv_2509_13582.choleskyResidual_posSemidef`,
  `Papers.arxiv_2509_13582.choleskyResidual_diag_nonneg`,
  `Papers.arxiv_2509_13582.abs_choleskyResidual_le_sqrt_mul`,
  `Papers.arxiv_2509_13582.choleskyResidual_diag_anti`,
  `Papers.arxiv_2509_13582.choleskyResidual_perm_invariant`
* `Papers.arxiv_2509_13582.IsDiagonalLipschitz`, `Papers.arxiv_2509_13582.residualSupNorm`,
  `Papers.arxiv_2509_13582.IsCompletePivoting`,
  `Papers.arxiv_2509_13582.exists_isCompletePivoting_of_isCompact`

## Source correspondence

`main.tex` (`arXiv:2509.13582v3`):
* Section 1:
  `choleskyApprox`, `choleskyResidual`, `IsDiagonalLipschitz`, `IsCompletePivoting`.
* Section 2 (order invariance and diagonal monotonicity used in
  `\label{lem:MultiStepLipschitzControl}` and `\label{thm:filldistancebound}`):
  `choleskyResidual_perm_invariant`, `choleskyResidual_diag_anti`,
  `abs_choleskyResidual_le_sqrt_mul`.
* Section 6.3: `nystromApprox`, `schurResidual`,
  `choleskyResidual_eq_schurResidual`.

## Formalization notes

None.
-/

public section

open Matrix Set Function

namespace Papers.arxiv_2509_13582

/-! ### 1. Iterative Pivoted Cholesky Algorithm -/

section IterativeCholesky

variable {Ω : Type*}

/-- The rank-$n$ pivoted Cholesky residual $R_n : \Omega \times \Omega \to \mathbb{R}$
associated to a kernel $K$ and a pivot sequence $z : \mathbb{N} \to \Omega$, defined recursively
by $R_0 = K$ and
$R_{k+1}(x, y) = R_k(x, y) - R_k(x, z_k) R_k(z_k, y) / R_k(z_k, z_k)$. -/
@[expose] noncomputable def choleskyResidual (K : Ω → Ω → ℝ) (z : ℕ → Ω) : ℕ → Ω → Ω → ℝ
  | 0 => K
  | n + 1 => fun x y ↦
      let R := choleskyResidual K z n
      R x y - R x (z n) * R (z n) y / R (z n) (z n)

/-- Base case $R_0 = K$ of `choleskyResidual`. -/
@[simp, grind =]
theorem choleskyResidual_zero (K : Ω → Ω → ℝ) (z : ℕ → Ω) :
    choleskyResidual K z 0 = K := rfl

/-- Recursive step of `choleskyResidual`. -/
@[simp, grind =]
theorem choleskyResidual_succ (K : Ω → Ω → ℝ) (z : ℕ → Ω) (n : ℕ) (x y : Ω) :
    choleskyResidual K z (n + 1) x y =
      choleskyResidual K z n x y -
        choleskyResidual K z n x (z n) * choleskyResidual K z n (z n) y /
          choleskyResidual K z n (z n) (z n) := rfl

/-- The rank-$n$ pivoted Cholesky approximant $K_n(x, y) = K(x, y) - R_n(x, y)$ of a kernel $K$
along a pivot sequence $z : \mathbb{N} \to \Omega$. -/
@[expose] noncomputable def choleskyApprox (K : Ω → Ω → ℝ) (z : ℕ → Ω) (n : ℕ) (x y : Ω) : ℝ :=
  K x y - choleskyResidual K z n x y

/-- Definitional unfolding of `choleskyApprox`. -/
theorem choleskyApprox_def (K : Ω → Ω → ℝ) (z : ℕ → Ω) (n : ℕ) (x y : Ω) :
    choleskyApprox K z n x y = K x y - choleskyResidual K z n x y := rfl

/-- Base case $K_0(x, y) = 0$ of `choleskyApprox`. -/
@[simp, grind =]
theorem choleskyApprox_zero (K : Ω → Ω → ℝ) (z : ℕ → Ω) (x y : Ω) :
    choleskyApprox K z 0 x y = 0 :=
  sub_self (K x y)

/-- Recursive rank-one update of `choleskyApprox`. -/
theorem choleskyApprox_succ (K : Ω → Ω → ℝ) (z : ℕ → Ω) (n : ℕ) (x y : Ω) :
    choleskyApprox K z (n + 1) x y =
      choleskyApprox K z n x y +
        choleskyResidual K z n x (z n) * choleskyResidual K z n (z n) y /
          choleskyResidual K z n (z n) (z n) := by
  simp only [choleskyApprox_def, choleskyResidual_succ]
  ring

/-- Decomposition $K_n(x, y) + R_n(x, y) = K(x, y)$. -/
@[simp]
theorem choleskyApprox_add_choleskyResidual (K : Ω → Ω → ℝ) (z : ℕ → Ω) (n : ℕ) (x y : Ω) :
    choleskyApprox K z n x y + choleskyResidual K z n x y = K x y :=
  sub_add_cancel _ _

/-- Symmetry is preserved at every step of `choleskyResidual`. -/
theorem choleskyResidual_symm {K : Ω → Ω → ℝ} (hK : ∀ x y, K x y = K y x)
    (z : ℕ → Ω) (n : ℕ) (x y : Ω) :
    choleskyResidual K z n x y = choleskyResidual K z n y x := by
  induction n generalizing x y with
  | zero => exact hK x y
  | succ n ih =>
    simp only [choleskyResidual_succ, ih x y, ih x (z n), ih (z n) y]
    ring

/-- `choleskyResidual K z n` depends only on the first $n$ pivots $z_0, \dots, z_{n-1}$. -/
theorem choleskyResidual_congr_pivots {K : Ω → Ω → ℝ} {z₁ z₂ : ℕ → Ω} {n : ℕ}
    (hz : ∀ k < n, z₁ k = z₂ k) :
    choleskyResidual K z₁ n = choleskyResidual K z₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x y
    have hprev := ih fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    simp only [choleskyResidual_succ, hprev, hz n (Nat.lt_succ_self n)]

end IterativeCholesky

/-! ### 2. Schur-Complement / Nyström Residual and Equivalence -/

section SchurResidual

variable {Ω : Type*}

/-- The finite collocation matrix $K_Z = [K(z_i, z_j)]_{i,j \in \iota}$ of a scalar kernel $K$
at a pivot tuple $z : \iota \to \Omega$. -/
@[expose] def kernelGramMatrix {ι : Type*} (K : Ω → Ω → ℝ) (z : ι → Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K (z i) (z j)

/-- Definitional entry formula for `kernelGramMatrix`. -/
@[simp, grind =]
theorem kernelGramMatrix_apply {ι : Type*} (K : Ω → Ω → ℝ) (z : ι → Ω) (i j : ι) :
    kernelGramMatrix K z i j = K (z i) (z j) := rfl

/-- Symmetry of `kernelGramMatrix` for a symmetric kernel. -/
theorem isSymm_kernelGramMatrix {ι : Type*} {K : Ω → Ω → ℝ}
    (hK : ∀ x y, K x y = K y x) (z : ι → Ω) :
    (kernelGramMatrix K z).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hK (z j) (z i)

/-- The Nyström approximant $\widehat{K}_Z(x, y) = k_Z(x)^\top K_Z^{-1} k_Z(y)$ of a scalar
kernel $K$ at a pivot tuple $z : \iota \to \Omega$. -/
@[expose] noncomputable def nystromApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x y : Ω) : ℝ :=
  dotProduct (fun i ↦ K x (z i)) ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ K (z i) y)

/-- Definitional unfolding of `nystromApprox`. -/
theorem nystromApprox_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x y : Ω) :
    nystromApprox K z x y =
      dotProduct (fun i ↦ K x (z i)) ((kernelGramMatrix K z)⁻¹ *ᵥ fun i ↦ K (z i) y) := rfl

/-- The Schur-complement residual $R_Z(x, y) = K(x, y) - k_Z(x)^\top K_Z^{-1} k_Z(y)$ of a
scalar kernel $K$ at a pivot tuple $z : \iota \to \Omega$. -/
@[expose] noncomputable def schurResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x y : Ω) : ℝ :=
  K x y - nystromApprox K z x y

/-- Definitional unfolding of `schurResidual`. -/
theorem schurResidual_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x y : Ω) :
    schurResidual K z x y = K x y - nystromApprox K z x y := rfl

/-- Over an empty pivot index set, `schurResidual` equals `K`. -/
@[simp]
theorem schurResidual_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (K : Ω → Ω → ℝ) (z : ι → Ω) (x y : Ω) :
    schurResidual K z x y = K x y := by
  simp [schurResidual_def, nystromApprox_def]

private lemma submatrix_inv_of_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (M : Matrix ι ι ℝ) (e : ι' ≃ ι) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  by_cases hunit : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    ext i' j'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp fun j ↦ M (e i') j * M⁻¹ j (e j')]
    have hmul : (M * M⁻¹) (e i') (e j') = (1 : Matrix ι ι ℝ) (e i') (e j') := by
      rw [Matrix.mul_nonsing_inv M hunit]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hmul
  · have hunit' : ¬ IsUnit (M.submatrix e e).det := by
      simpa [Matrix.det_submatrix_equiv_self e] using hunit
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hunit', Matrix.nonsing_inv_apply_not_isUnit _ hunit]
    ext i' j'
    simp

/-- Reindexing pivots along an equivalence `e : ι' ≃ ι` leaves `schurResidual` unchanged. -/
theorem schurResidual_comp_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (K : Ω → Ω → ℝ) (z : ι → Ω) (e : ι' ≃ ι) (x y : Ω) :
    schurResidual K (z ∘ e) x y = schurResidual K z x y := by
  simp only [schurResidual_def, nystromApprox_def]
  congr 1
  have hsub : kernelGramMatrix K (z ∘ e) = (kernelGramMatrix K z).submatrix e e := by
    ext i j; rfl
  rw [hsub, submatrix_inv_of_equiv, dotProduct, dotProduct, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← e.sum_comp]

/-- Symmetry of `schurResidual` for a symmetric kernel. -/
theorem schurResidual_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Ω → Ω → ℝ}
    (hK : ∀ x y, K x y = K y x) (z : ι → Ω) (x y : Ω) :
    schurResidual K z x y = schurResidual K z y x := by
  simp only [schurResidual_def, nystromApprox_def, hK x y]
  congr 1
  have hrow : (fun i ↦ K x (z i)) = fun i ↦ K (z i) x := funext fun i ↦ hK x (z i)
  have hcol : (fun i ↦ K (z i) y) = fun i ↦ K y (z i) := funext fun i ↦ hK (z i) y
  rw [hrow, hcol, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_kernelGramMatrix hK z).eq, dotProduct_comm]

/-- `schurResidual` vanishes when its right argument is a pivot `z i` (provided $K_Z$ is
positive definite). -/
theorem schurResidual_pivot_right {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Ω → Ω → ℝ}
    {z : ι → Ω} (hKz : (kernelGramMatrix K z).PosDef) (x : Ω) (i : ι) :
    schurResidual K z x (z i) = 0 := by
  classical
  have hcol : (fun j ↦ K (z j) (z i)) = kernelGramMatrix K z *ᵥ Pi.single i 1 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hinv : (kernelGramMatrix K z)⁻¹ *ᵥ (fun j ↦ K (z j) (z i)) = Pi.single i 1 := by
    rw [hcol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hKz.isUnit),
      Matrix.one_mulVec]
  simp [schurResidual_def, nystromApprox_def, hinv, dotProduct, Pi.single_apply]

/-- `schurResidual` vanishes when its left argument is a pivot `z i` (provided $K$ is symmetric
and $K_Z$ is positive definite). -/
theorem schurResidual_pivot_left {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Ω → Ω → ℝ}
    (hK : ∀ x y, K x y = K y x) {z : ι → Ω} (hKz : (kernelGramMatrix K z).PosDef)
    (i : ι) (y : Ω) :
    schurResidual K z (z i) y = 0 := by
  rw [schurResidual_symm hK, schurResidual_pivot_right hKz]

/-- Any finite principal submatrix of `schurResidual K z` is positive semidefinite when $K$ is
positive semidefinite and $K_Z$ is positive definite. -/
theorem posSemidef_submatrix_schurResidual {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {K : Ω → Ω → ℝ} (hK_psd : Matrix.PosSemidef K) {z : ι → Ω}
    (hKz : (kernelGramMatrix K z).PosDef) (u : κ → Ω) :
    (Matrix.of fun a b : κ ↦ schurResidual K z (u a) (u b)).PosSemidef := by
  let A : Matrix κ κ ℝ := Matrix.of fun a b ↦ K (u a) (u b)
  let B : Matrix κ ι ℝ := Matrix.of fun a i ↦ K (u a) (z i)
  let D : Matrix ι ι ℝ := kernelGramMatrix K z
  let uz : κ ⊕ ι → Ω := Sum.elim u z
  have hblock : fromBlocks A B Bᴴ D = Matrix.of fun p q ↦ K (uz p) (uz q) := by
    ext (a | i) (b | j)
    · rfl
    · rfl
    · simp only [fromBlocks_apply₂₁, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
        Sum.elim_inr, Sum.elim_inl, B, uz]
      simpa using hK_psd.isHermitian.apply (z i) (u b)
    · rfl
  have hblock_psd : (fromBlocks A B Bᴴ D).PosSemidef := by
    rw [hblock]
    exact hK_psd.submatrix uz
  have hP_herm : D⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hKz.isHermitian.eq]
  have hPDP : D⁻¹ * D * D⁻¹ = D⁻¹ := by
    have hunit : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hKz.isUnit
    rw [Matrix.nonsing_inv_mul D hunit, Matrix.one_mul]
  have hsc := hblock_psd.schur_complement₂₂ hP_herm hPDP
  have heq : (Matrix.of fun a b : κ ↦ schurResidual K z (u a) (u b)) = A - B * D⁻¹ * Bᴴ := by
    ext a b
    simp only [Matrix.of_apply, schurResidual_def, nystromApprox_def, A, B, D, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, star_trivial]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsymm : K (z j) (u b) = K (u b) (z j) := by
      simpa using hK_psd.isHermitian.apply (u b) (z j)
    rw [hsymm]
    ring
  rw [heq]
  exact hsc

/-- `schurResidual K z` is positive semidefinite as a kernel on `Ω`. -/
theorem posSemidef_schurResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Ω → Ω → ℝ} (hK_psd : Matrix.PosSemidef K) {z : ι → Ω}
    (hKz : (kernelGramMatrix K z).PosDef) :
    Matrix.PosSemidef (schurResidual K z) := by
  change (Matrix.of fun a b ↦ schurResidual K z a b).PosSemidef
  exact posSemidef_submatrix_schurResidual hK_psd hKz id

section SnocUpdate

private noncomputable def blockBordered {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases c (fun q ↦ b q))
      (fun p ↦ Fin.lastCases (b p) (fun q ↦ M p q))
      i j

private noncomputable def blockBorderedInv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (s : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases s⁻¹ (fun q ↦ -(s⁻¹ * (M⁻¹ *ᵥ b) q)))
      (fun p ↦ Fin.lastCases (-(s⁻¹ * (M⁻¹ *ᵥ b) p))
        (fun q ↦ M⁻¹ p q + s⁻¹ * (M⁻¹ *ᵥ b) p * (M⁻¹ *ᵥ b) q))
      i j

private lemma dotProduct_mulVec_symm_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (u v : Fin n → ℝ) :
    dotProduct u (M⁻¹ *ᵥ v) = dotProduct v (M⁻¹ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    hM.eq, dotProduct_comm]

private lemma mulVec_symm_eq_vecMul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (v : Fin n → ℝ) :
    M⁻¹ *ᵥ v = v ᵥ* M⁻¹ := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hM.eq]

private lemma blockBordered_mul_blockBorderedInv {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM_symm : M.IsSymm) (hM_unit : IsUnit M.det)
    (b : Fin n → ℝ) (c : ℝ) (hs : c - dotProduct b (M⁻¹ *ᵥ b) ≠ 0) :
    blockBordered M b c * blockBorderedInv M b (c - dotProduct b (M⁻¹ *ᵥ b)) = 1 := by
  set s : ℝ := c - dotProduct b (M⁻¹ *ᵥ b)
  set w : Fin n → ℝ := M⁻¹ *ᵥ b
  have hM_mul_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hMw : M *ᵥ w = b := by
    simp only [w, Matrix.mulVec_mulVec, hM_mul_Minv, Matrix.one_mulVec]
  have hbw : (∑ k : Fin n, b k * w k) = dotProduct b w := rfl
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> refine Fin.lastCases ?_ (fun q ↦ ?_) j
  · -- (last, last)
    simp only [blockBordered, blockBorderedInv, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Matrix.one_apply_eq]
    have hrow : (∑ k : Fin n, b k * -(s⁻¹ * w k)) = -(s⁻¹ * dotProduct b w) := by
      rw [← hbw, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change b k * -(s⁻¹ * w k) = -(s⁻¹ * (b k * w k))
      ring
    rw [hrow]
    have h1 : -(s⁻¹ * dotProduct b w) + c * s⁻¹ = s * s⁻¹ := by simp only [s]; ring
    rw [h1, mul_inv_cancel₀ (G₀ := ℝ) hs]
  · -- (last, castSucc q)
    simp only [blockBordered, blockBorderedInv, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last q).symm]
    have h1 : dotProduct b (fun k ↦ M⁻¹ k q) = w q := by
      change (b ᵥ* M⁻¹ : Fin n → ℝ) q = (M⁻¹ *ᵥ b) q
      rw [← mulVec_symm_eq_vecMul hM_symm b]
    have hrow : (∑ k : Fin n, b k * (M⁻¹ k q + s⁻¹ * w k * w q)) =
        w q + s⁻¹ * dotProduct b w * w q := by
      calc
        (∑ k : Fin n, b k * (M⁻¹ k q + s⁻¹ * w k * w q))
          = dotProduct b (fun k ↦ M⁻¹ k q) + s⁻¹ * (∑ k : Fin n, b k * w k) * w q := by
            simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change b k * (M⁻¹ k q + s⁻¹ * w k * w q) =
              b k * M⁻¹ k q + s⁻¹ * (b k * w k) * w q
            ring
        _ = w q + s⁻¹ * dotProduct b w * w q := by rw [h1, hbw]
    rw [hrow]
    have h2 : (w q + s⁻¹ * dotProduct b w * w q) + c * -(s⁻¹ * (M⁻¹ *ᵥ b) q) =
        w q * (1 - s * s⁻¹) := by simp only [s, w]; ring
    rw [h2, mul_inv_cancel₀ (G₀ := ℝ) hs, sub_self, mul_zero]
  · -- (castSucc p, last)
    simp only [blockBordered, blockBorderedInv, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc, Matrix.one_apply_ne (Fin.castSucc_ne_last p)]
    have hrow : (∑ k : Fin n, M p k * -(s⁻¹ * w k)) = -(s⁻¹ * (M *ᵥ w) p) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change M p k * -(s⁻¹ * w k) = -(s⁻¹ * (M p k * w k))
      ring
    rw [hrow, hMw]
    ring
  · -- (castSucc p, castSucc q)
    simp only [blockBordered, blockBorderedInv, Matrix.of_apply, Fin.lastCases_last,
      Fin.lastCases_castSucc]
    have hrow : (∑ k : Fin n, M p k * (M⁻¹ k q + s⁻¹ * w k * w q)) =
        (M * M⁻¹) p q + s⁻¹ * (M *ᵥ w) p * w q := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change M p k * (M⁻¹ k q + s⁻¹ * w k * w q) = M p k * M⁻¹ k q + s⁻¹ * (M p k * w k) * w q
      ring
    rw [hrow, hM_mul_Minv, hMw]
    have hone : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.castSucc p) (Fin.castSucc q) =
        (1 : Matrix (Fin n) (Fin n) ℝ) p q := by
      simp [Matrix.one_apply, Fin.castSucc_inj]
    rw [hone]
    simp only [w]
    ring

private lemma kernelGramMatrix_snoc_eq_blockBordered {n : ℕ} {K : Ω → Ω → ℝ}
    (hK_symm : ∀ x y, K x y = K y x) (z : Fin (n + 1) → Ω) :
    kernelGramMatrix K z =
      blockBordered (kernelGramMatrix K (Fin.init z))
        (fun i ↦ K (z (Fin.castSucc i)) (z (Fin.last n)))
        (K (z (Fin.last n)) (z (Fin.last n))) := by
  ext i j
  refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> refine Fin.lastCases ?_ (fun q ↦ ?_) j
  · simp [blockBordered]
  · simpa [blockBordered] using hK_symm (z (Fin.last n)) (z (Fin.castSucc q))
  · simp [blockBordered]
  · simp [blockBordered, Fin.init]

/-- **Single-pivot Schur-complement update**: appending a pivot $w = z_n$ to
$z' = (z_0, \dots, z_{n-1})$ updates `schurResidual` by subtracting the rank-one Cholesky term
$R_{z'}(x, w) R_{z'}(w, y) / R_{z'}(w, w)$. -/
theorem schurResidual_snoc {n : ℕ} {K : Ω → Ω → ℝ}
    (hK_psd : Matrix.PosSemidef K) (z : Fin (n + 1) → Ω)
    (hKz : (kernelGramMatrix K z).PosDef) (x y : Ω) :
    0 < schurResidual K (Fin.init z) (z (Fin.last n)) (z (Fin.last n)) ∧
      schurResidual K z x y =
        schurResidual K (Fin.init z) x y -
          schurResidual K (Fin.init z) x (z (Fin.last n)) *
            schurResidual K (Fin.init z) (z (Fin.last n)) y /
            schurResidual K (Fin.init z) (z (Fin.last n)) (z (Fin.last n)) := by
  have hK_symm : ∀ a b, K a b = K b a := fun a b ↦ by
    simpa using hK_psd.isHermitian.apply b a
  set z' : Fin n → Ω := Fin.init z
  set w : Ω := z (Fin.last n)
  set M : Matrix (Fin n) (Fin n) ℝ := kernelGramMatrix K z'
  set b : Fin n → ℝ := fun i ↦ K (z' i) w
  set s : ℝ := schurResidual K z' w w
  have hKz' : M.PosDef := hKz.submatrix (Fin.castSucc_injective n)
  have hM_symm : M.IsSymm := isSymm_kernelGramMatrix hK_symm z'
  have hM_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hKz'.isUnit
  have hs_eq : s = K w w - dotProduct b (M⁻¹ *ᵥ b) := by
    simp only [s, schurResidual_def, nystromApprox_def, M, b, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hK_symm w (z' i)]
  have hs_nonneg : 0 ≤ s := (posSemidef_schurResidual hK_psd hKz').diag_nonneg (i := w)
  have hs_ne : s ≠ 0 := by
    intro hs0
    let c : Fin (n + 1) → ℝ := Fin.lastCases 1 (fun i ↦ -(M⁻¹ *ᵥ b) i)
    have hc : c ≠ 0 := fun h0 ↦
      one_ne_zero (α := ℝ) (by simpa [c] using congrFun h0 (Fin.last n))
    have hMb : M *ᵥ (M⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hquad : star c ⬝ᵥ (kernelGramMatrix K z *ᵥ c) = 0 := by
      have hinner : ∀ p : Fin n, (kernelGramMatrix K z *ᵥ c) (Fin.castSucc p) = 0 := by
        intro p
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc]
        have hp : (∑ k : Fin n, kernelGramMatrix K z (Fin.castSucc p) (Fin.castSucc k) *
            -(M⁻¹ *ᵥ b) k) = -(M *ᵥ (M⁻¹ *ᵥ b)) p := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          change M p k * -(M⁻¹ k x * b x) = -(M p k * (M⁻¹ k x * b x))
          ring
        rw [hp, hMb]
        change -b p + b p * 1 = 0
        ring
      have hlast : (kernelGramMatrix K z *ᵥ c) (Fin.last n) = 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc]
        have h1 : (∑ k : Fin n, kernelGramMatrix K z (Fin.last n) (Fin.castSucc k) *
            -(M⁻¹ *ᵥ b) k) = -dotProduct b (M⁻¹ *ᵥ b) := by
          simp only [dotProduct, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : kernelGramMatrix K z (Fin.last n) (Fin.castSucc k) = b k := hK_symm w (z' k)
          rw [hk]; ring
        rw [h1]
        change -dotProduct b (M⁻¹ *ᵥ b) + K w w * 1 = 0
        linarith
      simp only [dotProduct, star_trivial, Fin.sum_univ_castSucc, hinner, hlast,
        mul_zero, Finset.sum_const_zero, add_zero]
    linarith [(Matrix.posDef_iff_dotProduct_mulVec.mp hKz).2 hc]
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs_ne)
  refine ⟨hs_pos, ?_⟩
  have hborder : kernelGramMatrix K z = blockBordered M b (K w w) :=
    kernelGramMatrix_snoc_eq_blockBordered hK_symm z
  have hmul_inv : blockBordered M b (K w w) * blockBorderedInv M b s = 1 := by
    rw [hs_eq]
    exact blockBordered_mul_blockBorderedInv hM_symm hM_unit b (K w w) (hs_eq ▸ hs_ne)
  have hinv_eq : (kernelGramMatrix K z)⁻¹ = blockBorderedInv M b s := by
    rw [hborder]
    exact Matrix.inv_eq_right_inv hmul_inv
  set u : Fin n → ℝ := M⁻¹ *ᵥ b
  set kx : Fin n → ℝ := fun i ↦ K x (z' i)
  set ky : Fin n → ℝ := fun i ↦ K (z' i) y
  have hby : dotProduct b (M⁻¹ *ᵥ ky) = dotProduct ky u :=
    dotProduct_mulVec_symm_eq hM_symm b ky
  have hrxw : schurResidual K z' x w = K x w - dotProduct kx u := rfl
  have hrwy : schurResidual K z' w y = K w y - dotProduct b (M⁻¹ *ᵥ ky) := by
    simp only [schurResidual_def, nystromApprox_def, M, b, ky, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hK_symm w (z' i)]
  simp only [schurResidual_def, nystromApprox_def, hinv_eq, dotProduct, Matrix.mulVec,
    Fin.sum_univ_castSucc, blockBorderedInv, Matrix.of_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  have h1 : (∑ p : Fin n, kx p * ∑ q : Fin n, M⁻¹ p q * ky q) = dotProduct kx (M⁻¹ *ᵥ ky) := rfl
  have h2 : (∑ p : Fin n, kx p * u p) = dotProduct kx u := rfl
  have h3 : (∑ q : Fin n, u q * ky q) = dotProduct ky u := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have hsum_cast : (∑ p : Fin n, K x (z' p) *
      ((∑ q : Fin n, (M⁻¹ p q + s⁻¹ * u p * u q) * K (z' q) y) +
        -(s⁻¹ * u p) * K w y)) =
      dotProduct kx (M⁻¹ *ᵥ ky) + s⁻¹ * dotProduct kx u * dotProduct ky u -
        s⁻¹ * dotProduct kx u * K w y := by
    have hstep : ∀ p : Fin n,
        K x (z' p) * ((∑ q : Fin n, (M⁻¹ p q + s⁻¹ * u p * u q) * K (z' q) y) +
          -(s⁻¹ * u p) * K w y) =
        (kx p * ∑ q : Fin n, M⁻¹ p q * ky q) +
          s⁻¹ * (kx p * u p) * (∑ q : Fin n, u q * ky q) -
          s⁻¹ * (kx p * u p) * K w y := by
      intro p
      have hq : (∑ q : Fin n, (M⁻¹ p q + s⁻¹ * u p * u q) * K (z' q) y) =
          (∑ q : Fin n, M⁻¹ p q * ky q) + s⁻¹ * u p * (∑ q : Fin n, u q * ky q) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ky]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hq]
      dsimp only [kx]
      ring
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, h2, h3]
  have hsum_last : K x w * ((∑ q : Fin n, -(s⁻¹ * u q) * K (z' q) y) + s⁻¹ * K w y) =
      -(s⁻¹ * dotProduct ky u * K x w) + s⁻¹ * K x w * K w y := by
    rw [← h3, mul_add]
    have h4 : K x w * ∑ q : Fin n, -(s⁻¹ * u q) * K (z' q) y =
        -(s⁻¹ * (∑ q : Fin n, u q * ky q) * K x w) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [ky]; ring
    rw [h4]
    ring
  change K x y - ((∑ p : Fin n, K x (z' p) *
      ((∑ q : Fin n, (M⁻¹ p q + s⁻¹ * u p * u q) * K (z' q) y) +
        -(s⁻¹ * u p) * K w y)) +
    K x w * ((∑ q : Fin n, -(s⁻¹ * u q) * K (z' q) y) + s⁻¹ * K w y)) =
    (K x y - dotProduct kx (M⁻¹ *ᵥ ky)) -
      schurResidual K z' x w * schurResidual K z' w y / s
  rw [hsum_cast, hsum_last, hrxw, hrwy, hby, div_eq_mul_inv]
  ring

end SnocUpdate

/-- **Equivalence of iterative pivoted Cholesky and Schur-complement residuals**:
for any strictly positive definite kernel $K$ and pairwise distinct pivots $z_0, \dots, z_{n-1}$,
the $n$th Cholesky residual equals `schurResidual K (fun i : Fin n ↦ z i)`. -/
theorem choleskyResidual_eq_schurResidual {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) :
    choleskyResidual K z n = schurResidual K (fun i : Fin n ↦ z i) := by
  induction n with
  | zero =>
    ext x y
    simp
  | succ n ih =>
    have hinj_n : Set.InjOn z (Finset.range n) :=
      hinj.mono (Finset.range_mono (Nat.le_succ n))
    have hinj_fin : Function.Injective (fun i : Fin (n + 1) ↦ z i) := by
      intro i j hij
      have hi : (i : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr i.isLt
      have hj : (j : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr j.isLt
      exact Fin.ext (hinj hi hj hij)
    have hKz : (kernelGramMatrix K (fun i : Fin (n + 1) ↦ z i)).PosDef :=
      hK.posDef_of_injective hinj_fin
    have hsnoc := schurResidual_snoc hK.posSemidef (fun i : Fin (n + 1) ↦ z i) hKz
    ext x y
    rw [choleskyResidual_succ, ih hinj_n, (hsnoc x y).2]
    rfl

/-- Along pairwise distinct pivots of a strictly positive definite kernel, every intermediate
pivot diagonal entry $R_k(z_k, z_k)$ ($k < n$) is strictly positive. -/
theorem choleskyResidual_pivot_diag_pos {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) {k : ℕ} (hk : k < n) :
    0 < choleskyResidual K z k (z k) (z k) := by
  have hinj_succ : Set.InjOn z (Finset.range (k + 1)) :=
    hinj.mono (Finset.range_mono (Nat.succ_le_of_lt hk))
  have hinj_k : Set.InjOn z (Finset.range k) :=
    hinj.mono (Finset.range_mono (Nat.le_of_lt hk))
  have hinj_fin : Function.Injective (fun i : Fin (k + 1) ↦ z i) := by
    intro i j hij
    exact Fin.ext (hinj_succ (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hij)
  have hKz : (kernelGramMatrix K (fun i : Fin (k + 1) ↦ z i)).PosDef :=
    hK.posDef_of_injective hinj_fin
  rw [choleskyResidual_eq_schurResidual hK z k hinj_k]
  exact (schurResidual_snoc hK.posSemidef (fun i : Fin (k + 1) ↦ z i) hKz (z k) (z k)).1

/-- Any finite principal submatrix of `choleskyResidual K z n` is positive semidefinite when $K$
is strictly positive definite and $z_0, \dots, z_{n-1}$ are pairwise distinct. -/
theorem posSemidef_submatrix_choleskyResidual {κ : Type*} {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (u : κ → Ω) :
    (Matrix.of fun a b : κ ↦ choleskyResidual K z n (u a) (u b)).PosSemidef := by
  rw [choleskyResidual_eq_schurResidual hK z n hinj]
  have hinj_fin : Function.Injective (fun i : Fin n ↦ z i) := by
    intro i j hij
    exact Fin.ext (hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hij)
  exact posSemidef_submatrix_schurResidual hK.posSemidef (hK.posDef_of_injective hinj_fin) u

/-- `choleskyResidual K z n` is positive semidefinite as a kernel on `Ω`. -/
theorem choleskyResidual_posSemidef {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) :
    Matrix.PosSemidef (choleskyResidual K z n) := by
  change (Matrix.of fun a b ↦ choleskyResidual K z n a b).PosSemidef
  exact posSemidef_submatrix_choleskyResidual hK z n hinj id

/-- Nonnegativity of the diagonal $0 \le R_n(x, x)$ of the pivoted Cholesky residual. -/
theorem choleskyResidual_diag_nonneg {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (x : Ω) :
    0 ≤ choleskyResidual K z n x x :=
  (choleskyResidual_posSemidef hK z n hinj).diag_nonneg (i := x)

private lemma abs_sq_le_diag_mul_diag_of_posSemidef {R : Ω → Ω → ℝ}
    (hR : Matrix.PosSemidef R) (x y : Ω) :
    |R x y| ^ 2 ≤ R x x * R y y := by
  classical
  have hsymm : R y x = R x y := by simpa using hR.isHermitian.apply x y
  have ha : 0 ≤ R x x := hR.diag_nonneg (i := x)
  have hc : 0 ≤ R y y := hR.diag_nonneg (i := y)
  have hquad : ∀ t : ℝ, 0 ≤ R x x * t ^ 2 + 2 * R x y * t + R y y := by
    intro t
    by_cases hxy : x = y
    · subst hxy
      have hsq : 0 ≤ R x x * (t + 1) ^ 2 := mul_nonneg ha (sq_nonneg _)
      linarith
    · let f : Ω →₀ ℝ := Finsupp.single x t + Finsupp.single y 1
      have hf := hR.2 f
      have hsupp : f.support ⊆ ({x, y} : Finset Ω) := by
        intro a ha_mem
        have hne : f a ≠ 0 := Finsupp.mem_support_iff.mp ha_mem
        simp only [f, Finsupp.add_apply] at hne
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hax : a = x
        · exact Or.inl hax
        · by_cases hay : a = y
          · exact Or.inr hay
          · simp [Ne.symm hax, Ne.symm hay] at hne
      have hsum : (f.sum fun a fa ↦ f.sum fun b fb ↦ star fa * R a b * fb) =
          R x x * t ^ 2 + 2 * R x y * t + R y y := by
        have hinner_sum : ∀ a : Ω,
            (∑ b ∈ f.support, star (f a) * R a b * f b) =
              star (f a) * R a x * f x + star (f a) * R a y * f y := by
          intro a
          rw [Finset.sum_subset hsupp fun b _ hb' ↦ by
            rw [Finsupp.notMem_support_iff.mp hb']; simp]
          exact Finset.sum_pair hxy
        simp only [Finsupp.sum]
        simp_rw [hinner_sum]
        rw [Finset.sum_subset hsupp fun a _ ha' ↦ by
          rw [Finsupp.notMem_support_iff.mp ha']; simp]
        rw [Finset.sum_pair hxy]
        simp only [f, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne (Ne.symm hxy),
          add_zero, zero_add, star_trivial, hsymm]
        ring
      rw [hsum] at hf
      exact hf
  rw [sq_abs]
  by_cases ha0 : R x x = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * R x y * t + R y y := fun t ↦ by
      have := hquad t; rw [ha0] at this; linarith
    by_cases hb0 : R x y = 0
    · simp [ha0, hb0]
    · exfalso
      have hbad := hlin (-(R y y + 1) / (2 * R x y))
      have h2b : 2 * R x y ≠ 0 := mul_ne_zero two_ne_zero hb0
      have hcalc : 2 * R x y * (-(R y y + 1) / (2 * R x y)) + R y y = -1 := by
        field_simp; ring
      linarith
  · have ha_pos : 0 < R x x := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmin := hquad (-R x y / R x x)
    have hcalc : R x x * (-R x y / R x x) ^ 2 + 2 * R x y * (-R x y / R x x) + R y y =
        (R x x * R y y - R x y * R x y) / R x x := by
      field_simp; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- Off-diagonal Cauchy--Schwarz bound $|R_n(x, y)| \le \sqrt{R_n(x, x) R_n(y, y)}$ for the
pivoted Cholesky residual. -/
theorem abs_choleskyResidual_le_sqrt_mul {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (x y : Ω) :
    |choleskyResidual K z n x y| ≤
      Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) :=
  Real.le_sqrt_of_sq_le
    (abs_sq_le_diag_mul_diag_of_posSemidef (choleskyResidual_posSemidef hK z n hinj) x y)

/-- Single-step diagonal monotonicity $R_{k+1}(x, x) \le R_k(x, x)$ of the Cholesky residual. -/
theorem choleskyResidual_diag_step_le {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (k : ℕ)
    (hinj : Set.InjOn z (Finset.range k)) (x : Ω) :
    choleskyResidual K z (k + 1) x x ≤ choleskyResidual K z k x x := by
  rw [choleskyResidual_succ, choleskyResidual_symm hK.symm z k (z k) x]
  have hdiag : 0 ≤ choleskyResidual K z k (z k) (z k) :=
    choleskyResidual_diag_nonneg hK z k hinj (z k)
  have hnum : 0 ≤ choleskyResidual K z k x (z k) * choleskyResidual K z k x (z k) :=
    mul_self_nonneg _
  linarith [div_nonneg hnum hdiag]

/-- Multi-step diagonal monotonicity $R_n(x, x) \le R_m(x, x)$ for $m \le n$. -/
theorem choleskyResidual_diag_anti {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) {m n : ℕ} (hmn : m ≤ n)
    (hinj : Set.InjOn z (Finset.range n)) (x : Ω) :
    choleskyResidual K z n x x ≤ choleskyResidual K z m x x := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hinj_k : Set.InjOn z (Finset.range k) :=
      hinj.mono (Finset.range_mono (Nat.le_succ k))
    exact (choleskyResidual_diag_step_le hK z k hinj_k x).trans (ih hinj_k)

/-- Nodal vanishing $R_n(x, z_i) = 0$ at any chosen pivot $i < n$. -/
theorem choleskyResidual_pivot_right {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (x : Ω) {i : ℕ} (hi : i < n) :
    choleskyResidual K z n x (z i) = 0 := by
  rw [choleskyResidual_eq_schurResidual hK z n hinj]
  have hinj_fin : Function.Injective (fun j : Fin n ↦ z j) := by
    intro a b hab
    exact Fin.ext (hinj (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) hab)
  exact schurResidual_pivot_right (hK.posDef_of_injective hinj_fin) x ⟨i, hi⟩

/-- Nodal vanishing $R_n(z_i, y) = 0$ at any chosen pivot $i < n$. -/
theorem choleskyResidual_pivot_left {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) {i : ℕ} (hi : i < n) (y : Ω) :
    choleskyResidual K z n (z i) y = 0 := by
  rw [choleskyResidual_symm hK.symm, choleskyResidual_pivot_right hK z n hinj y hi]

/-- Nodal interpolation $K_n(x, z_i) = K(x, z_i)$ at any chosen pivot $i < n$
(`main.tex:65`). -/
theorem choleskyApprox_pivot_right {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) (x : Ω) {i : ℕ} (hi : i < n) :
    choleskyApprox K z n x (z i) = K x (z i) := by
  rw [choleskyApprox_def, choleskyResidual_pivot_right hK z n hinj x hi, sub_zero]

/-- Nodal interpolation $K_n(z_i, y) = K(z_i, y)$ at any chosen pivot $i < n$
(`main.tex:65`). -/
theorem choleskyApprox_pivot_left {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → Ω) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) {i : ℕ} (hi : i < n) (y : Ω) :
    choleskyApprox K z n (z i) y = K (z i) y := by
  rw [choleskyApprox_def, choleskyResidual_pivot_left hK z n hinj hi y, sub_zero]

/-- **Pivot-order invariance**: permuting the first $n$ pivots along any equivalence
`e : Fin n ≃ Fin n` produces the exact same $n$th Cholesky residual. -/
theorem choleskyResidual_perm_invariant {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z₁ z₂ : ℕ → Ω) (n : ℕ)
    (hinj₁ : Set.InjOn z₁ (Finset.range n))
    (e : Fin n ≃ Fin n) (he : ∀ i : Fin n, z₁ (e i) = z₂ i) :
    choleskyResidual K z₁ n = choleskyResidual K z₂ n := by
  have hinj₂ : Set.InjOn z₂ (Finset.range n) := by
    intro a ha b hb hab
    let ia : Fin n := ⟨a, Finset.mem_range.mp ha⟩
    let ib : Fin n := ⟨b, Finset.mem_range.mp hb⟩
    have h1 : z₁ (e ia) = z₁ (e ib) := by rw [he ia, he ib]; exact hab
    have h2 : (e ia : ℕ) = (e ib : ℕ) :=
      hinj₁ (Finset.mem_range.mpr (e ia).isLt) (Finset.mem_range.mpr (e ib).isLt) h1
    exact congrArg Fin.val (e.injective (Fin.ext h2))
  rw [choleskyResidual_eq_schurResidual hK z₁ n hinj₁,
    choleskyResidual_eq_schurResidual hK z₂ n hinj₂]
  have hfun : (fun i : Fin n ↦ z₂ i) = (fun i : Fin n ↦ z₁ i) ∘ e := by
    ext i; exact (he i).symm
  rw [hfun]
  ext x y
  exact (schurResidual_comp_equiv K (fun i : Fin n ↦ z₁ i) e x y).symm

end SchurResidual

/-! ### 3. Diagonal Lipschitz Regularity, Residual Supremum Norm, and Complete Pivoting -/

section MetricRegularity

variable {E : Type*} [PseudoMetricSpace E]

/-- A scalar kernel $K : E \times E \to \mathbb{R}$ is *Lipschitz along the diagonal* on
$\Omega \subseteq E$ with constant $L > 0$ if $0 < L$ and
$|K(x, x) - K(x, y)| \le L\,\mathrm{dist}(x, y)$ for all $x, y \in \Omega$. -/
@[expose] def IsDiagonalLipschitz (Ω : Set E) (K : E → E → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, |K x x - K x y| ≤ L * dist x y

/-- Definitional unfolding of `IsDiagonalLipschitz`. -/
theorem isDiagonalLipschitz_def (Ω : Set E) (K : E → E → ℝ) (L : ℝ) :
    IsDiagonalLipschitz Ω K L ↔
      0 < L ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, |K x x - K x y| ≤ L * dist x y :=
  Iff.rfl

/-- Characterization of `IsDiagonalLipschitz`. -/
@[simp, grind =]
theorem isDiagonalLipschitz_iff {Ω : Set E} {K : E → E → ℝ} {L : ℝ} :
    IsDiagonalLipschitz Ω K L ↔
      0 < L ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, |K x x - K x y| ≤ L * dist x y :=
  Iff.rfl

end MetricRegularity

section SupNormSection

variable {E : Type*}

/-- The uniform supremum norm $\|R\|_\infty = \sup_{x, y \in \Omega} |R(x, y)|$ of a bivariate
residual kernel $R : E \times E \to \mathbb{R}$ on $\Omega \subseteq E$. -/
@[expose] noncomputable def residualSupNorm (Ω : Set E) (R : E → E → ℝ) : ℝ :=
  sSup ((fun p : E × E ↦ |R p.1 p.2|) '' (Ω ×ˢ Ω))

/-- Definitional unfolding of `residualSupNorm`. -/
theorem residualSupNorm_def (Ω : Set E) (R : E → E → ℝ) :
    residualSupNorm Ω R = sSup ((fun p : E × E ↦ |R p.1 p.2|) '' (Ω ×ˢ Ω)) := rfl

/-- `residualSupNorm` over an empty domain is $0$. -/
@[simp, grind =]
theorem residualSupNorm_empty (R : E → E → ℝ) : residualSupNorm (∅ : Set E) R = 0 := by
  simp [residualSupNorm_def]

/-- Nonnegativity of `residualSupNorm`. -/
theorem residualSupNorm_nonneg (Ω : Set E) (R : E → E → ℝ) : 0 ≤ residualSupNorm Ω R := by
  rw [residualSupNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, -, rfl⟩
  exact abs_nonneg _

/-- On a nonempty domain $\Omega$ where $|R|$ is bounded above on $\Omega \times \Omega$,
`residualSupNorm Ω R ≤ M` if and only if $|R(x, y)| \le M$ for all $x, y \in \Omega$. -/
theorem residualSupNorm_le_iff {Ω : Set E} {R : E → E → ℝ} {M : ℝ}
    (hΩ : Ω.Nonempty)
    (hbdd : BddAbove ((fun p : E × E ↦ |R p.1 p.2|) '' (Ω ×ˢ Ω))) :
    residualSupNorm Ω R ≤ M ↔ ∀ x ∈ Ω, ∀ y ∈ Ω, |R x y| ≤ M := by
  rw [residualSupNorm_def]
  refine ⟨fun h x hx y hy ↦ (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩).trans h, fun h ↦ ?_⟩
  refine csSup_le ((hΩ.prod hΩ).image _) ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact h x hx y hy

/-- Pointwise bound $|R(x, y)| \le \mathrm{residualSupNorm}\,\Omega\,R$ when the image is bounded
above. -/
theorem abs_apply_le_residualSupNorm {Ω : Set E} {R : E → E → ℝ}
    (hbdd : BddAbove ((fun p : E × E ↦ |R p.1 p.2|) '' (Ω ×ˢ Ω)))
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |R x y| ≤ residualSupNorm Ω R :=
  le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- If $|R_2(x, y)| \le |R_1(x, y)|$ pointwise on $\Omega \times \Omega$, then
`residualSupNorm Ω R₂ ≤ residualSupNorm Ω R₁`. -/
theorem residualSupNorm_mono_of_abs_le {Ω : Set E} {R₁ R₂ : E → E → ℝ}
    (hbdd₁ : BddAbove ((fun p : E × E ↦ |R₁ p.1 p.2|) '' (Ω ×ˢ Ω)))
    (hle : ∀ x ∈ Ω, ∀ y ∈ Ω, |R₂ x y| ≤ |R₁ x y|) :
    residualSupNorm Ω R₂ ≤ residualSupNorm Ω R₁ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp
  · have hbdd₂ : BddAbove ((fun p : E × E ↦ |R₂ p.1 p.2|) '' (Ω ×ˢ Ω)) := by
      refine ⟨residualSupNorm Ω R₁, ?_⟩
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact (hle x hx y hy).trans (abs_apply_le_residualSupNorm hbdd₁ hx hy)
    rw [residualSupNorm_le_iff hΩ hbdd₂]
    intro x hx y hy
    exact (hle x hx y hy).trans (abs_apply_le_residualSupNorm hbdd₁ hx hy)

/-- For a strictly positive definite kernel $K$ with bounded diagonal on $\Omega$, all entries of
$R_n$ are uniformly bounded above on $\Omega \times \Omega$. -/
theorem choleskyResidual_bddAbove_of_diag_bddAbove {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) (z : ℕ → E) (n : ℕ)
    (hinj : Set.InjOn z (Finset.range n)) {Ω : Set E}
    (hdiag : BddAbove ((fun x ↦ K x x) '' Ω)) :
    BddAbove ((fun p : E × E ↦ |choleskyResidual K z n p.1 p.2|) '' (Ω ×ˢ Ω)) := by
  obtain ⟨C, hC⟩ := hdiag
  let C' := max C 0
  refine ⟨C', ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  dsimp only
  have hcs := abs_choleskyResidual_le_sqrt_mul hK z n hinj x y
  have hx_nonneg : 0 ≤ choleskyResidual K z n x x :=
    choleskyResidual_diag_nonneg hK z n hinj x
  have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
    choleskyResidual_diag_nonneg hK z n hinj y
  have hx_le : choleskyResidual K z n x x ≤ C' :=
    (choleskyResidual_diag_anti hK z (Nat.zero_le n) hinj x).trans
      ((hC ⟨x, hx, rfl⟩).trans (le_max_left C 0))
  have hy_le : choleskyResidual K z n y y ≤ C' :=
    (choleskyResidual_diag_anti hK z (Nat.zero_le n) hinj y).trans
      ((hC ⟨y, hy, rfl⟩).trans (le_max_left C 0))
  calc
    |choleskyResidual K z n x y|
      ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) := hcs
    _ ≤ Real.sqrt (C' * C') :=
      Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg (le_max_right C 0))
    _ = C' := Real.sqrt_mul_self (le_max_right C 0)

/-- The first $n$ pivots $z_0, \dots, z_{n-1}$ satisfy *complete pivoting* on $\Omega$ for the
kernel $K$ if every $z_k \in \Omega$ maximizes the residual diagonal $R_k(x, x)$ over
$x \in \Omega$, matching $z_{k+1} = \arg\max_{x \in \Omega} R_k(x, x)$. -/
@[expose] def IsCompletePivoting (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, z k ∈ Ω) ∧
    ∀ k < n, ∀ x ∈ Ω, choleskyResidual K z k x x ≤ choleskyResidual K z k (z k) (z k)

/-- Definitional unfolding of `IsCompletePivoting`. -/
theorem isCompletePivoting_def (Ω : Set E) (K : E → E → ℝ) (z : ℕ → E) (n : ℕ) :
    IsCompletePivoting Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ k < n, ∀ x ∈ Ω, choleskyResidual K z k x x ≤ choleskyResidual K z k (z k) (z k) :=
  Iff.rfl

/-- Characterization of `IsCompletePivoting`. -/
@[simp, grind =]
theorem isCompletePivoting_iff {Ω : Set E} {K : E → E → ℝ} {z : ℕ → E} {n : ℕ} :
    IsCompletePivoting Ω K z n ↔
      (∀ k < n, z k ∈ Ω) ∧
        ∀ k < n, ∀ x ∈ Ω, choleskyResidual K z k x x ≤ choleskyResidual K z k (z k) (z k) :=
  Iff.rfl

private lemma completePivoting_ne_of_lt {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) {z : ℕ → E} {n : ℕ}
    (hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)) :
    ∀ b < n, ∀ a < b, z a ≠ z b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb a ha heq
    have hinj_b : Set.InjOn z (Finset.range b) := by
      intro u hu v hv huv
      have hu' : u < b := Finset.mem_range.mp hu
      have hv' : v < b := Finset.mem_range.mp hv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact (ih v hv' (Nat.lt_trans hv' hb) u hlt huv).elim
      · rfl
      · exact (ih u hu' (Nat.lt_trans hu' hb) v hgt huv.symm).elim
    have hzero := choleskyResidual_pivot_left hK z b hinj_b ha (z b)
    rw [heq] at hzero
    linarith [hpos b hb]

/-- Under complete pivoting, if all steps up to $n$ have strictly positive pivot diagonal
$R_k(z_k, z_k) > 0$, then the pivots $z_0, \dots, z_{n-1}$ are pairwise distinct. -/
theorem IsCompletePivoting.injOn_of_diag_pos {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) {z : ℕ → E} {n : ℕ}
    (hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)) :
    Set.InjOn z (Finset.range n) := by
  intro a ha b hb hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (completePivoting_ne_of_lt hK hpos b (Finset.mem_range.mp hb) a hlt hab).elim
  · rfl
  · exact (completePivoting_ne_of_lt hK hpos a (Finset.mem_range.mp ha) b hgt hab.symm).elim

end SupNormSection

/-! ### 4. Domain-Restricted Strictly Positive Definite Lifting Lemmas -/

section DomainRestrictedSPD

variable {E : Type*} {Ω : Set E} {K : E → E → ℝ}

/-- Restricting the kernel $K$ and the first $n$ pivots to the subtype `Ω` leaves `choleskyResidual`
unchanged on pairs `(x, y)` in `Ω × Ω`. -/
theorem choleskyResidual_eq_restrict {z : ℕ → E} {n : ℕ}
    (hz : ∀ k < n, z k ∈ Ω) {z' : ℕ → Ω} (hz' : ∀ k < n, (z' k : E) = z k)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    choleskyResidual K z n x y =
      choleskyResidual (fun a b : Ω ↦ K a b) z' n ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have hz_n : ∀ k < n, z k ∈ Ω := fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    have hz'_n : ∀ k < n, (z' k : E) = z k := fun k hk ↦ hz' k (Nat.lt_succ_of_lt hk)
    have hzn : z n ∈ Ω := hz n (Nat.lt_succ_self n)
    have hz'n : z' n = ⟨z n, hzn⟩ := Subtype.ext (hz' n (Nat.lt_succ_self n))
    simp only [choleskyResidual_succ, hz'n, ih hz_n hz'_n hx hy, ih hz_n hz'_n hx hzn,
      ih hz_n hz'_n hzn hy, ih hz_n hz'_n hzn hzn]

private def restrictPivots (z : ℕ → E) (n : ℕ) (hz : ∀ k < n, z k ∈ Ω) (d : Ω) : ℕ → Ω :=
  fun k ↦ if hk : k < n then ⟨z k, hz k hk⟩ else d

private lemma restrictPivots_coe (z : ℕ → E) (n : ℕ) (hz : ∀ k < n, z k ∈ Ω) (d : Ω)
    {k : ℕ} (hk : k < n) : (restrictPivots z n hz d k : E) = z k := by
  simp [restrictPivots, hk]

private lemma restrictPivots_injOn {z : ℕ → E} {n : ℕ}
    (hinj : Set.InjOn z (Finset.range n)) (hz : ∀ k < n, z k ∈ Ω) (d : Ω) :
    Set.InjOn (restrictPivots z n hz d) (Finset.range n) := by
  intro a ha b hb hab
  have ha' : a < n := Finset.mem_range.mp ha
  have hb' : b < n := Finset.mem_range.mp hb
  apply hinj ha hb
  have hcoe := congrArg Subtype.val hab
  simpa [restrictPivots, ha', hb'] using hcoe

/-- Domain-restricted symmetry of `choleskyResidual` for a kernel strictly positive definite
on `Ω`. -/
theorem choleskyResidual_symm_on (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hz : ∀ k < n, z k ∈ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    choleskyResidual K z n x y = choleskyResidual K z n y x := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨x, hx⟩
  have hz' : ∀ k < n, (z' k : E) = z k := fun k hk ↦ restrictPivots_coe z n hz ⟨x, hx⟩ hk
  rw [choleskyResidual_eq_restrict hz hz' hx hy, choleskyResidual_eq_restrict hz hz' hy hx]
  exact choleskyResidual_symm hK.symm z' n ⟨x, hx⟩ ⟨y, hy⟩

/-- Domain-restricted strict positivity of every intermediate pivot diagonal $R_k(z_k, z_k) > 0$
($k < n$) along pairwise distinct pivots in `Ω`. -/
theorem choleskyResidual_pivot_diag_pos_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {k : ℕ} (hk : k < n) :
    0 < choleskyResidual K z k (z k) (z k) := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨z k, hz k hk⟩
  have hz' : ∀ j < k, (z' j : E) = z j :=
    fun j hj ↦ restrictPivots_coe z n hz ⟨z k, hz k hk⟩ (hj.trans hk)
  have hzk : z' k = ⟨z k, hz k hk⟩ := by simp [z', restrictPivots, hk]
  rw [choleskyResidual_eq_restrict (fun j hj ↦ hz j (hj.trans hk)) hz' (hz k hk) (hz k hk), ← hzk]
  exact choleskyResidual_pivot_diag_pos hK z' n (restrictPivots_injOn hinj hz _) hk

/-- Domain-restricted diagonal nonnegativity $0 \le R_n(x, x)$ for $x \in \Omega$. -/
theorem choleskyResidual_diag_nonneg_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {x : E} (hx : x ∈ Ω) :
    0 ≤ choleskyResidual K z n x x := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨x, hx⟩
  have hz' : ∀ j < n, (z' j : E) = z j := fun j hj ↦ restrictPivots_coe z n hz ⟨x, hx⟩ hj
  rw [choleskyResidual_eq_restrict hz hz' hx hx]
  exact choleskyResidual_diag_nonneg hK z' n (restrictPivots_injOn hinj hz _) ⟨x, hx⟩

/-- Domain-restricted Cauchy--Schwarz bound $|R_n(x, y)| \le \sqrt{R_n(x, x) R_n(y, y)}$ for
$x, y \in \Omega$. -/
theorem abs_choleskyResidual_le_sqrt_mul_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |choleskyResidual K z n x y| ≤
      Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨x, hx⟩
  have hz' : ∀ j < n, (z' j : E) = z j := fun j hj ↦ restrictPivots_coe z n hz ⟨x, hx⟩ hj
  rw [choleskyResidual_eq_restrict hz hz' hx hy, choleskyResidual_eq_restrict hz hz' hx hx,
    choleskyResidual_eq_restrict hz hz' hy hy]
  exact abs_choleskyResidual_le_sqrt_mul hK z' n (restrictPivots_injOn hinj hz _) ⟨x, hx⟩ ⟨y, hy⟩

/-- Domain-restricted single-step diagonal monotonicity $R_{k+1}(x, x) \le R_k(x, x)$ for
$x \in \Omega$. -/
theorem choleskyResidual_diag_step_le_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (k : ℕ) (hinj : Set.InjOn z (Finset.range k))
    (hz : ∀ j ≤ k, z j ∈ Ω) {x : E} (hx : x ∈ Ω) :
    choleskyResidual K z (k + 1) x x ≤ choleskyResidual K z k x x := by
  have hz_k : ∀ j < k, z j ∈ Ω := fun j hj ↦ hz j (Nat.le_of_lt hj)
  rw [choleskyResidual_succ, choleskyResidual_symm_on hK z k hz_k (hz k le_rfl) hx]
  have hdiag : 0 ≤ choleskyResidual K z k (z k) (z k) :=
    choleskyResidual_diag_nonneg_on hK z k hinj hz_k (hz k le_rfl)
  linarith [div_nonneg (mul_self_nonneg (choleskyResidual K z k x (z k))) hdiag]

/-- Domain-restricted multi-step diagonal monotonicity $R_n(x, x) \le R_m(x, x)$ for $m \le n$
and $x \in \Omega$. -/
theorem choleskyResidual_diag_anti_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) {m n : ℕ} (hmn : m ≤ n) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {x : E} (hx : x ∈ Ω) :
    choleskyResidual K z n x x ≤ choleskyResidual K z m x x := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨x, hx⟩
  have hz' : ∀ j < n, (z' j : E) = z j := fun j hj ↦ restrictPivots_coe z n hz ⟨x, hx⟩ hj
  rw [choleskyResidual_eq_restrict hz hz' hx hx,
    choleskyResidual_eq_restrict (fun j hj ↦ hz j (hj.trans_le hmn))
      (fun j hj ↦ hz' j (hj.trans_le hmn)) hx hx]
  exact choleskyResidual_diag_anti hK z' hmn (restrictPivots_injOn hinj hz _) ⟨x, hx⟩

/-- Domain-restricted nodal vanishing $R_n(x, z_i) = 0$ for $x \in \Omega$ and $i < n$. -/
theorem choleskyResidual_pivot_right_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {x : E} (hx : x ∈ Ω) {i : ℕ} (hi : i < n) :
    choleskyResidual K z n x (z i) = 0 := by
  let z' : ℕ → Ω := restrictPivots z n hz ⟨x, hx⟩
  have hz' : ∀ j < n, (z' j : E) = z j := fun j hj ↦ restrictPivots_coe z n hz ⟨x, hx⟩ hj
  have hzi : z' i = ⟨z i, hz i hi⟩ := by simp [z', restrictPivots, hi]
  rw [choleskyResidual_eq_restrict hz hz' hx (hz i hi), ← hzi]
  exact choleskyResidual_pivot_right hK z' n (restrictPivots_injOn hinj hz _) ⟨x, hx⟩ hi

/-- Domain-restricted nodal vanishing $R_n(z_i, y) = 0$ for $i < n$ and $y \in \Omega$. -/
theorem choleskyResidual_pivot_left_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ j < n, z j ∈ Ω) {i : ℕ} (hi : i < n) {y : E} (hy : y ∈ Ω) :
    choleskyResidual K z n (z i) y = 0 := by
  rw [choleskyResidual_symm_on hK z n hz (hz i hi) hy,
    choleskyResidual_pivot_right_on hK z n hinj hz hy hi]

/-- Domain-restricted pivot-order invariance of `choleskyResidual` on `Ω × Ω`. -/
theorem choleskyResidual_perm_invariant_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z₁ z₂ : ℕ → E) (n : ℕ) (hinj₁ : Set.InjOn z₁ (Finset.range n))
    (hz₁ : ∀ k < n, z₁ k ∈ Ω) (e : Fin n ≃ Fin n)
    (he : ∀ i : Fin n, z₁ (e i) = z₂ i) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    choleskyResidual K z₁ n x y = choleskyResidual K z₂ n x y := by
  have hz₂ : ∀ k < n, z₂ k ∈ Ω := fun k hk ↦ by
    rw [← he ⟨k, hk⟩]
    exact hz₁ (e ⟨k, hk⟩) (e ⟨k, hk⟩).isLt
  let z₁' : ℕ → Ω := restrictPivots z₁ n hz₁ ⟨x, hx⟩
  let z₂' : ℕ → Ω := restrictPivots z₂ n hz₂ ⟨x, hx⟩
  have hz₁' : ∀ k < n, (z₁' k : E) = z₁ k := fun k hk ↦ restrictPivots_coe z₁ n hz₁ ⟨x, hx⟩ hk
  have hz₂' : ∀ k < n, (z₂' k : E) = z₂ k := fun k hk ↦ restrictPivots_coe z₂ n hz₂ ⟨x, hx⟩ hk
  have he' : ∀ i : Fin n, z₁' (e i) = z₂' i := fun i ↦
    Subtype.ext (by rw [hz₁' (e i) (e i).isLt, hz₂' i i.isLt, he i])
  rw [choleskyResidual_eq_restrict hz₁ hz₁' hx hy, choleskyResidual_eq_restrict hz₂ hz₂' hx hy]
  have hperm :=
    choleskyResidual_perm_invariant hK z₁' z₂' n (restrictPivots_injOn hinj₁ hz₁ _) e he'
  exact congrFun (congrFun hperm ⟨x, hx⟩) ⟨y, hy⟩

/-- Domain-restricted uniform upper bound on `|R_n|` from a bounded diagonal on `Ω`. -/
theorem choleskyResidual_bddAbove_of_diag_bddAbove_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (z : ℕ → E) (n : ℕ) (hinj : Set.InjOn z (Finset.range n))
    (hz : ∀ k < n, z k ∈ Ω) (hdiag : BddAbove ((fun x ↦ K x x) '' Ω)) :
    BddAbove ((fun p : E × E ↦ |choleskyResidual K z n p.1 p.2|) '' (Ω ×ˢ Ω)) := by
  obtain ⟨C, hC⟩ := hdiag
  let C' := max C 0
  refine ⟨C', ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  dsimp only
  have hcs := abs_choleskyResidual_le_sqrt_mul_on hK z n hinj hz hx hy
  have hy_nonneg : 0 ≤ choleskyResidual K z n y y :=
    choleskyResidual_diag_nonneg_on hK z n hinj hz hy
  have hx_le : choleskyResidual K z n x x ≤ C' :=
    (choleskyResidual_diag_anti_on hK z (Nat.zero_le n) hinj hz hx).trans
      ((hC ⟨x, hx, rfl⟩).trans (le_max_left C 0))
  have hy_le : choleskyResidual K z n y y ≤ C' :=
    (choleskyResidual_diag_anti_on hK z (Nat.zero_le n) hinj hz hy).trans
      ((hC ⟨y, hy, rfl⟩).trans (le_max_left C 0))
  calc
    |choleskyResidual K z n x y|
      ≤ Real.sqrt (choleskyResidual K z n x x * choleskyResidual K z n y y) := hcs
    _ ≤ Real.sqrt (C' * C') :=
      Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg (le_max_right C 0))
    _ = C' := Real.sqrt_mul_self (le_max_right C 0)

/-- If the Cholesky residual vanishes identically on `Ω × Ω` at step `m`, and all pivots up to
`n ≥ m` lie in `Ω`, then the residual vanishes identically on `Ω × Ω` at step `n`. -/
theorem choleskyResidual_eq_zero_of_step_eq_zero {z : ℕ → E} {m n : ℕ} (hmn : m ≤ n)
    (hz : ∀ k < n, z k ∈ Ω)
    (hzero : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z m x y = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z n x y = 0 := by
  induction hmn with
  | refl => exact hzero
  | @step k _ ih =>
    intro x hx y hy
    have hzk : z k ∈ Ω := hz k (Nat.lt_succ_self k)
    have ih' := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    rw [choleskyResidual_succ, ih' x hx y hy, ih' x hx (z k) hzk,
      ih' (z k) hzk y hy, ih' (z k) hzk (z k) hzk]
    simp

/-- Domain-restricted injectivity of pivots when every intermediate pivot diagonal $R_k(z_k, z_k)$
is strictly positive. -/
theorem IsCompletePivoting.injOn_of_diag_pos_on
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    {z : ℕ → E} {n : ℕ} (hz : ∀ k < n, z k ∈ Ω)
    (hpos : ∀ k < n, 0 < choleskyResidual K z k (z k) (z k)) :
    Set.InjOn z (Finset.range n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let z' : ℕ → Ω := restrictPivots z n hz ⟨z 0, hz 0 hn⟩
    have hpos' : ∀ k < n,
        0 < choleskyResidual (fun a b : Ω ↦ K a b) z' k (z' k) (z' k) := by
      intro k hk
      have hzk : z' k = ⟨z k, hz k hk⟩ := by simp [z', restrictPivots, hk]
      rw [hzk, ← choleskyResidual_eq_restrict (fun j hj ↦ hz j (hj.trans hk))
        (fun j hj ↦ restrictPivots_coe z n hz ⟨z 0, hz 0 hn⟩ (hj.trans hk))
        (hz k hk) (hz k hk)]
      exact hpos k hk
    have hinj' : Set.InjOn z' (Finset.range n) := IsCompletePivoting.injOn_of_diag_pos hK hpos'
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    exact hinj' ha hb (Subtype.ext (by simp [z', restrictPivots, ha', hb', hab]))

/-- Under diagonal-maximization complete pivoting for a kernel strictly positive definite on `Ω`,
every entry of $R_k$ on `Ω × Ω` satisfies $|R_k(x, y)| \le R_k(z_k, z_k)$. -/
theorem IsCompletePivoting.abs_le_pivot_diag {z : ℕ → E} {n : ℕ}
    (hcp : IsCompletePivoting Ω K z n)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    {k : ℕ} (hk : k < n) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |choleskyResidual K z k x y| ≤ choleskyResidual K z k (z k) (z k) := by
  classical
  by_cases hpos : ∀ j < k, 0 < choleskyResidual K z j (z j) (z j)
  · have hz_k : ∀ j < k, z j ∈ Ω := fun j hj ↦ hcp.1 j (hj.trans hk)
    have hinj : Set.InjOn z (Finset.range k) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hz_k hpos
    have hx_nonneg : 0 ≤ choleskyResidual K z k x x :=
      choleskyResidual_diag_nonneg_on hK z k hinj hz_k hx
    have hy_nonneg : 0 ≤ choleskyResidual K z k y y :=
      choleskyResidual_diag_nonneg_on hK z k hinj hz_k hy
    have hx_le : choleskyResidual K z k x x ≤ choleskyResidual K z k (z k) (z k) :=
      hcp.2 k hk x hx
    have hy_le : choleskyResidual K z k y y ≤ choleskyResidual K z k (z k) (z k) :=
      hcp.2 k hk y hy
    have hz_nonneg : 0 ≤ choleskyResidual K z k (z k) (z k) := hx_nonneg.trans hx_le
    calc
      |choleskyResidual K z k x y|
        ≤ Real.sqrt (choleskyResidual K z k x x * choleskyResidual K z k y y) :=
          abs_choleskyResidual_le_sqrt_mul_on hK z k hinj hz_k hx hy
      _ ≤ Real.sqrt (choleskyResidual K z k (z k) (z k) * choleskyResidual K z k (z k) (z k)) :=
          Real.sqrt_le_sqrt (mul_le_mul hx_le hy_le hy_nonneg hz_nonneg)
      _ = choleskyResidual K z k (z k) (z k) := Real.sqrt_mul_self hz_nonneg
  · push Not at hpos
    let j₀ : ℕ := Nat.find hpos
    have hj₀ : j₀ < k ∧ choleskyResidual K z j₀ (z j₀) (z j₀) ≤ 0 := Nat.find_spec hpos
    have hpos_lt : ∀ i < j₀, 0 < choleskyResidual K z i (z i) (z i) := by
      intro i hi
      by_contra hle
      push Not at hle
      exact Nat.find_min hpos hi ⟨hi.trans hj₀.1, hle⟩
    have hz_j₀ : ∀ i < j₀, z i ∈ Ω := fun i hi ↦ hcp.1 i ((hi.trans hj₀.1).trans hk)
    have hinj_j₀ : Set.InjOn z (Finset.range j₀) :=
      IsCompletePivoting.injOn_of_diag_pos_on hK hz_j₀ hpos_lt
    have hzero_j₀ : ∀ a ∈ Ω, ∀ b ∈ Ω, choleskyResidual K z j₀ a b = 0 := by
      intro a ha b hb
      have ha0 : choleskyResidual K z j₀ a a = 0 :=
        le_antisymm ((hcp.2 j₀ (hj₀.1.trans hk) a ha).trans hj₀.2)
          (choleskyResidual_diag_nonneg_on hK z j₀ hinj_j₀ hz_j₀ ha)
      have hb0 : choleskyResidual K z j₀ b b = 0 :=
        le_antisymm ((hcp.2 j₀ (hj₀.1.trans hk) b hb).trans hj₀.2)
          (choleskyResidual_diag_nonneg_on hK z j₀ hinj_j₀ hz_j₀ hb)
      have hcs := abs_choleskyResidual_le_sqrt_mul_on hK z j₀ hinj_j₀ hz_j₀ ha hb
      rw [ha0, hb0, mul_zero, Real.sqrt_zero] at hcs
      exact abs_nonpos_iff.mp hcs
    have hzero_k := choleskyResidual_eq_zero_of_step_eq_zero hj₀.1.le
      (fun j hj ↦ hcp.1 j (hj.trans hk)) hzero_j₀
    rw [hzero_k x hx y hy, hzero_k (z k) (hcp.1 k hk) (z k) (hcp.1 k hk), abs_zero]

/-- Under complete pivoting for a kernel strictly positive definite on `Ω`, if $R_m(z_m, z_m) = 0$
at some step $m < n$, then $R_m$ vanishes identically on $\Omega \times \Omega$. -/
theorem IsCompletePivoting.eq_zero_of_pivot_diag_eq_zero {z : ℕ → E} {n : ℕ}
    (hcp : IsCompletePivoting Ω K z n)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    {m : ℕ} (hm : m < n) (hzero : choleskyResidual K z m (z m) (z m) = 0)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    choleskyResidual K z m x y = 0 := by
  have hle := hcp.abs_le_pivot_diag hK hm hx hy
  rw [hzero] at hle
  exact abs_nonpos_iff.mp hle

/-- On an infinite domain `Ω`, every pivot diagonal entry under complete pivoting for a kernel
strictly positive definite on `Ω` is strictly positive. -/
theorem IsCompletePivoting.diag_pos_of_infinite {z : ℕ → E} {n : ℕ}
    (hcp : IsCompletePivoting Ω K z n) (hΩ_inf : Ω.Infinite)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) :
    ∀ k < n, 0 < choleskyResidual K z k (z k) (z k) := by
  classical
  by_contra hnot
  push Not at hnot
  let m : ℕ := Nat.find hnot
  have hm : m < n ∧ choleskyResidual K z m (z m) (z m) ≤ 0 := Nat.find_spec hnot
  have hpos_lt : ∀ j < m, 0 < choleskyResidual K z j (z j) (z j) := by
    intro j hj
    by_contra hle
    push Not at hle
    exact Nat.find_min hnot hj ⟨hj.trans hm.1, hle⟩
  have hz_m : ∀ j < m, z j ∈ Ω := fun j hj ↦ hcp.1 j (hj.trans hm.1)
  have hinj_m : Set.InjOn z (Finset.range m) :=
    IsCompletePivoting.injOn_of_diag_pos_on hK hz_m hpos_lt
  obtain ⟨x, hx, hx_not⟩ := hΩ_inf.exists_notMem_finite ((Finset.range m).finite_toSet.image z)
  let w : ℕ → E := fun j ↦ if j < m then z j else x
  have hw_mem : ∀ j < m + 1, w j ∈ Ω := by
    intro j hj
    dsimp only [w]
    split_ifs with hjm
    · exact hz_m j hjm
    · exact hx
  have hw_inj : Set.InjOn w (Finset.range (m + 1)) := by
    intro a ha b hb hab
    have ha' : a < m + 1 := Finset.mem_range.mp ha
    have hb' : b < m + 1 := Finset.mem_range.mp hb
    dsimp only [w] at hab
    split_ifs at hab with ham hbm hbm
    · exact hinj_m (Finset.mem_range.mpr ham) (Finset.mem_range.mpr hbm) hab
    · exact (hx_not ⟨a, Finset.mem_range.mpr ham, hab⟩).elim
    · exact (hx_not ⟨b, Finset.mem_range.mpr hbm, hab.symm⟩).elim
    · omega
  have hw_pos : 0 < choleskyResidual K w m (w m) (w m) :=
    choleskyResidual_pivot_diag_pos_on hK w (m + 1) hw_inj hw_mem (Nat.lt_succ_self m)
  have hcongr : choleskyResidual K w m = choleskyResidual K z m :=
    choleskyResidual_congr_pivots fun j hj ↦ by simp [w, hj]
  have hwm : w m = x := by simp [w]
  rw [hcongr, hwm] at hw_pos
  linarith [hcp.2 m hm.1 x hx, hm.2]

/-- On an infinite domain `Ω`, the pivots chosen by complete pivoting for a kernel strictly
positive definite on `Ω` are pairwise distinct. -/
theorem IsCompletePivoting.injOn_of_infinite {z : ℕ → E} {n : ℕ}
    (hcp : IsCompletePivoting Ω K z n) (hΩ_inf : Ω.Infinite)
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b)) :
    Set.InjOn z (Finset.range n) :=
  IsCompletePivoting.injOn_of_diag_pos_on hK hcp.1 (hcp.diag_pos_of_infinite hΩ_inf hK)

end DomainRestrictedSPD

/-! ### 5. Existence of Complete Pivoting on Compact Domains -/

section CompletePivotingExistence

private lemma continuousOn_choleskyResidual_of_isCompletePivoting {E : Type*} [TopologicalSpace E]
    {Ω : Set E} {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hK_cont : ContinuousOn (Function.uncurry K) (Ω ×ˢ Ω))
    {z : ℕ → E} {n : ℕ} (hcp : IsCompletePivoting Ω K z n) :
    ContinuousOn (Function.uncurry (choleskyResidual K z n)) (Ω ×ˢ Ω) := by
  induction n with
  | zero => exact hK_cont
  | succ n ih =>
    have hcp_n : IsCompletePivoting Ω K z n :=
      ⟨fun k hk ↦ hcp.1 k (Nat.lt_succ_of_lt hk), fun k hk ↦ hcp.2 k (Nat.lt_succ_of_lt hk)⟩
    have hR : ContinuousOn (Function.uncurry (choleskyResidual K z n)) (Ω ×ˢ Ω) := ih hcp_n
    by_cases h0 : choleskyResidual K z n (z n) (z n) = 0
    · have hzero_n : ∀ x ∈ Ω, ∀ y ∈ Ω, choleskyResidual K z n x y = 0 :=
        fun x hx y hy ↦ hcp.eq_zero_of_pivot_diag_eq_zero hK (Nat.lt_succ_self n) h0 hx hy
      have hzero_succ := choleskyResidual_eq_zero_of_step_eq_zero (Nat.le_succ n) hcp.1 hzero_n
      refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
      exact hzero_succ p.1 hp.1 p.2 hp.2
    · have hzn : z n ∈ Ω := hcp.1 n (Nat.lt_succ_self n)
      have hleft : ContinuousOn (fun p : E × E ↦ choleskyResidual K z n p.1 (z n)) (Ω ×ˢ Ω) :=
        hR.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, hzn⟩
      have hright : ContinuousOn (fun p : E × E ↦ choleskyResidual K z n (z n) p.2) (Ω ×ˢ Ω) :=
        hR.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦ ⟨hzn, hp.2⟩
      refine (hR.sub ((hleft.mul hright).div₀ continuousOn_const fun _ _ ↦ h0)).congr ?_
      intro ⟨x, y⟩ _
      rfl

/-- **Existence of complete pivoting on compact domains**: for any nonempty compact domain
$\Omega \subseteq E$ and any kernel $K$ that is strictly positive definite and continuous on
$\Omega \times \Omega$, there exists a pivot sequence $z : \mathbb{N} \to E$ satisfying
`IsCompletePivoting Ω K z n` for every $n \in \mathbb{N}$. -/
theorem exists_isCompletePivoting_of_isCompact {E : Type*} [TopologicalSpace E]
    {Ω : Set E} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {K : E → E → ℝ} (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ K a b))
    (hK_cont : ContinuousOn (Function.uncurry K) (Ω ×ˢ Ω)) :
    ∃ z : ℕ → E, ∀ n : ℕ, IsCompletePivoting Ω K z n := by
  classical
  let x₀ : E := hΩ_ne.some
  let nextPivot : ∀ n : ℕ, { f : ℕ → E // IsCompletePivoting Ω K f n } →
      { f : ℕ → E // IsCompletePivoting Ω K f (n + 1) } := fun n p ↦
    let hR : ContinuousOn (Function.uncurry (choleskyResidual K p.1 n)) (Ω ×ˢ Ω) :=
      continuousOn_choleskyResidual_of_isCompletePivoting hK hK_cont p.2
    let hdiag : ContinuousOn (fun x : E ↦ choleskyResidual K p.1 n x x) Ω :=
      hR.comp (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx, hx⟩
    let hex : ∃ y ∈ Ω, IsMaxOn (fun x : E ↦ choleskyResidual K p.1 n x x) Ω y :=
      hΩ_comp.exists_isMaxOn hΩ_ne hdiag
    let y : E := Classical.choose hex
    let hy : y ∈ Ω ∧ IsMaxOn (fun x : E ↦ choleskyResidual K p.1 n x x) Ω y :=
      Classical.choose_spec hex
    let f' : ℕ → E := fun k ↦ if k < n then p.1 k else y
    have hf'_agree : ∀ k < n, f' k = p.1 k := fun k hk ↦ by simp [f', hk]
    have hf'_n : f' n = y := by simp [f']
    have hf'_cp : IsCompletePivoting Ω K f' (n + 1) := by
      refine ⟨?_, ?_⟩
      · intro k hk
        by_cases hkn : k < n
        · rw [hf'_agree k hkn]; exact p.2.1 k hkn
        · have hkeq : k = n := by omega
          rw [hkeq, hf'_n]; exact hy.1
      · intro k hk x hx
        by_cases hkn : k < n
        · have hcongr : choleskyResidual K f' k = choleskyResidual K p.1 k :=
            choleskyResidual_congr_pivots fun j hj ↦ hf'_agree j (hj.trans hkn)
          rw [hcongr, hf'_agree k hkn]
          exact p.2.2 k hkn x hx
        · have hkeq : k = n := by omega
          have hcongr : choleskyResidual K f' n = choleskyResidual K p.1 n :=
            choleskyResidual_congr_pivots hf'_agree
          rw [hkeq, hcongr, hf'_n]
          exact isMaxOn_iff.mp hy.2 x hx
    ⟨f', hf'_cp⟩
  let seq : (n : ℕ) → { f : ℕ → E // IsCompletePivoting Ω K f n } :=
    Nat.rec ⟨fun _ ↦ x₀, ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩ nextPivot
  have hstep_agree : ∀ n k, k < n → (seq (n + 1)).1 k = (seq n).1 k := by
    intro n k hk
    change (if k < n then (seq n).1 k else _) = (seq n).1 k
    simp [hk]
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ k < m, (seq n).1 k = (seq m).1 k := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step n' hmn' ih =>
      intro k hk
      rw [hstep_agree n' k (hk.trans_le hmn'), ih k hk]
  let z : ℕ → E := fun k ↦ (seq (k + 1)).1 k
  have hz_eq : ∀ n k, k < n → z k = (seq n).1 k := fun n k hk ↦
    (hseq_agree hk k (Nat.lt_succ_self k)).symm
  refine ⟨z, fun n ↦ ?_⟩
  refine ⟨fun k hk ↦ ?_, fun k hk x hx ↦ ?_⟩
  · rw [hz_eq n k hk]
    exact (seq n).2.1 k hk
  · have hcongr : choleskyResidual K z k = choleskyResidual K (seq n).1 k :=
      choleskyResidual_congr_pivots fun j hj ↦ hz_eq n j (hj.trans hk)
    rw [hcongr, hz_eq n k hk]
    exact (seq n).2.2 k hk x hx

end CompletePivotingExistence

end Papers.arxiv_2509_13582
