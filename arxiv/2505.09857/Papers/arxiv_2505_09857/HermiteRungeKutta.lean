module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09857.HermiteInterpolation
public import Papers.arxiv_2505_09857.QuantumGateFidelity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hermite Runge–Kutta Methods, Stability, and Matrix-Free Jet Recursion

Real-valued block formulation of closed-system Schrödinger dynamics, Birkhoff–Varga `A`-stability
and `L`-stability of Padé stability functions, recursive Leibniz state-derivative operators and
matrix-free forward timestepping (Algorithm 1), and unconditional invertibility of the diagonal and
Hermitian drift preconditioners.

## Main declarations
* `complexToRealVec`, `realSchrodingerMatrix`, `IsRealLinearODEOn`, `IsRealLinearODE`,
  `uniformGrid`: real state-space equivalence `(ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ)`, block generator
  `[S, K; -K, S]`, Hermitian-to-skew-symmetric bridge, Schrödinger equivalence, norm conservation,
  and uniform time grid.
* `hermiteStabilityNum`, `hermiteStabilityDenom`, `hermiteStabilityFun`: Padé rational stability
  functions over `ℂ`, coprimality, unconditional `A`-stability, imaginary-axis unitarity, strict
  left-half-plane contractivity, and `L`-stability decay.
* `derivMatrix`, `hermiteLeftOp`, `hermiteRightOp`, `scaledStateDeriv`, `constMatrixDeriv`,
  `diagDriftPreconditionerInv`: recursive Leibniz jet matrices `D_{n,j}`, timestepping operators
  `L_{n+1,q}` and `R_{n,p}`, Algorithm 1 recursion and `q(q+1)/2` matvec count, and explicit `O(N)`
  block-diagonal and general Hermitian drift preconditioner invertibility.

## Source correspondence
Corresponds to Section 3 preamble, Section 3.1 (stability), Section 3.2, and Section 3.5 of
`arXiv:2505.09857` (`revised_manuscript.tex`, with coefficients, Darboux remainder, and two-point
Hermite basis polynomials formalized in `HermiteInterpolation.lean`):
* Section 3 preamble, Eqs. (10)–(11):
  `complexToRealVec`, `sum_sq_complexToRealVec`, `realSchrodingerMatrix`,
  `realSchrodingerMatrix_mulVec`, `isHermitian_iff_re_isSymm_and_im_transpose_eq_neg`,
  `realSchrodingerMatrix_transpose_eq_neg_iff`, `IsRealLinearODEOn`, `IsRealLinearODE`,
  `isSchrodingerStateOn_iff_isRealLinearODEOn`, `isSchrodingerState_iff_isRealLinearODE`,
  `sum_sq_eq_of_isRealLinearODEOn_Icc`, `uniformGrid`, `uniformGrid_div_self`.
* Section 3.1 (Eq. (12) stability, lines 397–402): `hermiteStabilityNum`,
  `hermiteStabilityDenom`, `hermiteStabilityFun`, `hermite_method_scalar_test_eq`,
  `not_eval_hermiteStabilityNum_and_denom_eq_zero`,
  `hermiteStabilityDenom_eval_ne_zero_of_re_le_zero`,
  `norm_hermiteStabilityFun_le_one_of_re_le_zero`,
  `norm_hermiteStabilityFun_eq_one_of_re_eq_zero`,
  `norm_hermiteStabilityFun_lt_one_of_re_lt_zero`,
  `tendsto_hermiteStabilityFun_cobounded_zero_iff`.
* Section 3.2, Eqs. (13)–(17), Algorithm 1: `derivMatrix`, `contDiff_of_isRealLinearODE`,
  `iteratedDeriv_succ_of_isRealLinearODE`, `iteratedDeriv_eq_derivMatrix_mulVec`, `hermiteLeftOp`,
  `hermiteRightOp`, `one_sub_hermiteLeftOp_eq_sum`, `one_add_hermiteRightOp_eq_sum`,
  `hermite_timestep_iff_one_sub_mulVec`, `scaledStateDeriv`,
  `scaledStateDeriv_eq_inv_factorial_smul_derivMatrix`, `sum_alg1_left_eq_neg_hermiteLeftOp`,
  `sum_alg1_right_eq_hermiteRightOp`, `sum_matvec_count_Icc`.
* Section 3.5 (lines 794–797): `constMatrixDeriv`, `derivMatrix_constMatrixDeriv`,
  `diagDriftPreconditionerInv`, `mul_diagDriftPreconditionerInv`,
  `diagDriftPreconditionerInv_mul`, `isUnit_one_sub_hermiteLeftOp_diagonal_drift`,
  `isUnit_one_sub_hermiteLeftOp_of_skewSymm`, `isUnit_one_sub_hermiteLeftOp_of_isHermitian`,
  `sum_sq_eq_of_const_hermite_step_skewSymm`.
-/

public section
noncomputable section

open scoped Matrix Nat Polynomial

namespace Papers.arxiv_2505_09857

/-! ### 1. Real-valued formulation of Schrödinger's equation and uniform time grid -/
section RealFormulation
/-- Real linear equivalence `(ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ)` stacking `Re(ψ)` above `Im(ψ)`. -/
def complexToRealVec (ι : Type*) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun ψ := Sum.elim (fun i ↦ (ψ i).re) (fun i ↦ (ψ i).im)
  map_add' _ _ := by ext (i | i) <;> simp
  map_smul' _ _ := by ext (i | i) <;> simp
  invFun w i := ⟨w (Sum.inl i), w (Sum.inr i)⟩
  left_inv _ := by ext i; apply Complex.ext <;> rfl
  right_inv _ := by ext (i | i) <;> rfl
/-- Definitional expansion of `complexToRealVec`. -/
theorem complexToRealVec_def (ι : Type*) (ψ : ι → ℂ) :
    complexToRealVec ι ψ = Sum.elim (fun i ↦ (ψ i).re) (fun i ↦ (ψ i).im) := by rfl
@[simp, grind =] theorem complexToRealVec_apply_inl {ι : Type*} (ψ : ι → ℂ) (i : ι) :
    complexToRealVec ι ψ (Sum.inl i) = (ψ i).re := by rfl
@[simp, grind =] theorem complexToRealVec_apply_inr {ι : Type*} (ψ : ι → ℂ) (i : ι) :
    complexToRealVec ι ψ (Sum.inr i) = (ψ i).im := by rfl
@[simp, grind =] theorem complexToRealVec_symm_apply {ι : Type*} (w : ι ⊕ ι → ℝ) (i : ι) :
    (complexToRealVec ι).symm w i = ⟨w (Sum.inl i), w (Sum.inr i)⟩ := by rfl
/-- Euclidean squared-norm preservation under `complexToRealVec`. -/
theorem sum_sq_complexToRealVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    ∑ k : ι ⊕ ι, (complexToRealVec ι ψ k) ^ 2 = ∑ i : ι, Complex.normSq (ψ i) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_apply, sq]
private def realBlockOfComplex {ι : Type*} (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im) (M.map Complex.re)
private lemma realBlockOfComplex_one {ι : Type*} [DecidableEq ι] :
    realBlockOfComplex (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realBlockOfComplex, Matrix.one_apply, h]
private lemma realBlockOfComplex_add {ι : Type*} (M₁ M₂ : Matrix ι ι ℂ) :
    realBlockOfComplex (M₁ + M₂) = realBlockOfComplex M₁ + realBlockOfComplex M₂ := by
  ext (i | i) (j | j) <;> simp [realBlockOfComplex]; ring
private lemma realBlockOfComplex_smul {ι : Type*} (c : ℝ) (M : Matrix ι ι ℂ) :
    realBlockOfComplex (c • M) = c • realBlockOfComplex M := by
  ext (i | i) (j | j) <;> simp [realBlockOfComplex, Complex.real_smul]
private lemma realBlockOfComplex_mul {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℂ) :
    realBlockOfComplex (M₁ * M₂) = realBlockOfComplex M₁ * realBlockOfComplex M₂ := by
  ext (i | i) (j | j)
  · simp only [realBlockOfComplex, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply,
      Complex.re_sum, Fintype.sum_sum_type, Complex.mul_re, neg_mul]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [realBlockOfComplex, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply,
      Complex.im_sum, Fintype.sum_sum_type, Complex.mul_im, mul_neg, neg_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [realBlockOfComplex, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.mul_apply, Complex.im_sum,
      Fintype.sum_sum_type, Complex.mul_im]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [realBlockOfComplex, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply,
      Complex.re_sum, Fintype.sum_sum_type, Complex.mul_re, mul_neg]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma realBlockOfComplex_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    realBlockOfComplex M *ᵥ complexToRealVec ι ψ = complexToRealVec ι (M *ᵥ ψ) := by
  ext (i | i)
  · simp only [realBlockOfComplex, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.neg_apply,
      complexToRealVec_apply_inl, complexToRealVec_apply_inr, Complex.re_sum, Complex.mul_re,
      neg_mul]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [realBlockOfComplex, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      complexToRealVec_apply_inl, complexToRealVec_apply_inr, Complex.im_sum, Complex.mul_im]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Real `(ι ⊕ ι) × (ι ⊕ ι)` Schrödinger generator `A = [S, K; -K, S]` (`K = Re H`, `S = Im H`). -/
def realSchrodingerMatrix {ι : Type*} (H : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (H.map Complex.im) (H.map Complex.re) (-H.map Complex.re) (H.map Complex.im)
/-- Definitional expansion of `realSchrodingerMatrix`. -/
theorem realSchrodingerMatrix_def {ι : Type*} (H : Matrix ι ι ℂ) :
    realSchrodingerMatrix H = Matrix.fromBlocks (H.map Complex.im) (H.map Complex.re)
      (-H.map Complex.re) (H.map Complex.im) := by rfl
@[simp, grind =] theorem realSchrodingerMatrix_inl_inl {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    realSchrodingerMatrix H (Sum.inl i) (Sum.inl j) = (H i j).im := by rfl
@[simp, grind =] theorem realSchrodingerMatrix_inl_inr {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    realSchrodingerMatrix H (Sum.inl i) (Sum.inr j) = (H i j).re := by rfl
@[simp, grind =] theorem realSchrodingerMatrix_inr_inl {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    realSchrodingerMatrix H (Sum.inr i) (Sum.inl j) = -(H i j).re := by rfl
@[simp, grind =] theorem realSchrodingerMatrix_inr_inr {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) :
    realSchrodingerMatrix H (Sum.inr i) (Sum.inr j) = (H i j).im := by rfl
private lemma realSchrodingerMatrix_eq_realBlockOfComplex {ι : Type*} (H : Matrix ι ι ℂ) :
    realSchrodingerMatrix H = realBlockOfComplex ((-Complex.I) • H) := by
  ext (i | i) (j | j) <;> simp [realBlockOfComplex]
@[simp] theorem realSchrodingerMatrix_zero {ι : Type*} :
    realSchrodingerMatrix (0 : Matrix ι ι ℂ) = 0 := by ext (i | i) (j | j) <;> simp
/-- Additivity of `realSchrodingerMatrix`. -/
theorem realSchrodingerMatrix_add {ι : Type*} (H₁ H₂ : Matrix ι ι ℂ) :
    realSchrodingerMatrix (H₁ + H₂) = realSchrodingerMatrix H₁ + realSchrodingerMatrix H₂ := by
  ext (i | i) (j | j) <;> simp; ring
/-- Subtraction compatibility of `realSchrodingerMatrix`. -/
theorem realSchrodingerMatrix_sub {ι : Type*} (H₁ H₂ : Matrix ι ι ℂ) :
    realSchrodingerMatrix (H₁ - H₂) = realSchrodingerMatrix H₁ - realSchrodingerMatrix H₂ := by
  ext (i | i) (j | j) <;> simp; ring
/-- Negation compatibility of `realSchrodingerMatrix`. -/
theorem realSchrodingerMatrix_neg {ι : Type*} (H : Matrix ι ι ℂ) :
    realSchrodingerMatrix (-H) = -realSchrodingerMatrix H := by ext (i | i) (j | j) <;> simp
/-- Real scalar multiplication compatibility of `realSchrodingerMatrix`. -/
theorem realSchrodingerMatrix_smul {ι : Type*} (c : ℝ) (H : Matrix ι ι ℂ) :
    realSchrodingerMatrix (c • H) = c • realSchrodingerMatrix H := by
  ext (i | i) (j | j) <;> simp [Complex.real_smul]
/-- Action of `realSchrodingerMatrix H` on `complexToRealVec ι ψ` equals `complexToRealVec` of
`-i H ψ`. -/
theorem realSchrodingerMatrix_mulVec {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    realSchrodingerMatrix H *ᵥ complexToRealVec ι ψ =
      complexToRealVec ι ((-Complex.I) • (H *ᵥ ψ)) := by
  rw [realSchrodingerMatrix_eq_realBlockOfComplex, realBlockOfComplex_mulVec, Matrix.smul_mulVec]
private lemma realSchrodingerMatrix_pow_eq_realBlockOfComplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι ℂ) (j : ℕ) :
    realSchrodingerMatrix H ^ j = realBlockOfComplex (((-Complex.I) ^ j) • (H ^ j)) := by
  induction j with
  | zero => simp [realBlockOfComplex_one]
  | succ j ih =>
    rw [pow_succ, ih, realSchrodingerMatrix_eq_realBlockOfComplex, ← realBlockOfComplex_mul,
      smul_mul_smul_comm, ← pow_succ, ← pow_succ]
/-- `H` is Hermitian iff `Re(H)` is symmetric and `Im(H)` is skew-symmetric (`(Im H)ᵀ = -Im H`). -/
theorem isHermitian_iff_re_isSymm_and_im_transpose_eq_neg {ι : Type*} (H : Matrix ι ι ℂ) :
    H.IsHermitian ↔ (H.map Complex.re).IsSymm ∧ (H.map Complex.im)ᵀ = -H.map Complex.im := by
  rw [Matrix.IsHermitian, Matrix.IsSymm, ← Matrix.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.neg_apply, Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ by linarith [(h i j).2]⟩,
    fun ⟨hre, him⟩ i j ↦ ⟨hre i j, by linarith [him i j]⟩⟩
/-- `realSchrodingerMatrix H` is skew-symmetric (`Aᵀ = -A`) if and only if `H` is Hermitian. -/
theorem realSchrodingerMatrix_transpose_eq_neg_iff {ι : Type*} (H : Matrix ι ι ℂ) :
    (realSchrodingerMatrix H)ᵀ = -realSchrodingerMatrix H ↔ H.IsHermitian := by
  rw [isHermitian_iff_re_isSymm_and_im_transpose_eq_neg, Matrix.IsSymm]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · ext i j; simpa using congr_fun (congr_fun h (Sum.inr i)) (Sum.inl j)
  · ext i j; exact congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
  · ext (i | i) (j | j)
    · exact congr_fun (congr_fun him i) j
    · have hij := congr_fun (congr_fun hre i) j
      simp only [Matrix.transpose_apply, Matrix.map_apply] at hij; simp [hij]
    · have hij := congr_fun (congr_fun hre i) j
      simp only [Matrix.transpose_apply, Matrix.map_apply] at hij; simp [hij]
    · exact congr_fun (congr_fun him i) j
end RealFormulation

section RealLinearODE
/-- Real variable-coefficient linear ODE `dw/dt = A(t) w(t)` on `S ⊆ ℝ`. -/
def IsRealLinearODEOn {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ) (w : ℝ → (α → ℝ))
    (S : Set ℝ) : Prop := ∀ t ∈ S, HasDerivAt w (A t *ᵥ w t) t
/-- Definitional expansion of `IsRealLinearODEOn`. -/
theorem isRealLinearODEOn_def {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ) (w : ℝ → (α → ℝ))
    (S : Set ℝ) : IsRealLinearODEOn A w S = ∀ t ∈ S, HasDerivAt w (A t *ᵥ w t) t := by rfl
@[grind =] theorem isRealLinearODEOn_iff {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ)
    (w : ℝ → (α → ℝ)) (S : Set ℝ) :
    IsRealLinearODEOn A w S ↔ ∀ t ∈ S, HasDerivAt w (A t *ᵥ w t) t := by exact Iff.rfl
/-- Global real variable-coefficient linear ODE `dw/dt = A(t) w(t)` for all `t : ℝ`. -/
def IsRealLinearODE {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ) (w : ℝ → (α → ℝ)) : Prop :=
  ∀ t, HasDerivAt w (A t *ᵥ w t) t
/-- Definitional expansion of `IsRealLinearODE`. -/
theorem isRealLinearODE_def {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ) (w : ℝ → (α → ℝ)) :
    IsRealLinearODE A w = ∀ t, HasDerivAt w (A t *ᵥ w t) t := by rfl
@[grind =] theorem isRealLinearODE_iff {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ)
    (w : ℝ → (α → ℝ)) : IsRealLinearODE A w ↔ ∀ t, HasDerivAt w (A t *ᵥ w t) t := by exact Iff.rfl
/-- Real linear ODE evolution on `Set.univ` coincides with global evolution. -/
theorem isRealLinearODEOn_univ_iff {α : Type*} [Fintype α] (A : ℝ → Matrix α α ℝ)
    (w : ℝ → (α → ℝ)) : IsRealLinearODEOn A w Set.univ ↔ IsRealLinearODE A w := by
  simp [isRealLinearODEOn_iff, isRealLinearODE_iff]
/-- Global real linear ODE evolution restricts to any subset `S ⊆ ℝ`. -/
theorem IsRealLinearODE.isRealLinearODEOn {α : Type*} [Fintype α] {A : ℝ → Matrix α α ℝ}
    {w : ℝ → (α → ℝ)} (h : IsRealLinearODE A w) (S : Set ℝ) : IsRealLinearODEOn A w S :=
  fun t _ ↦ h t
private lemma hasDerivAt_complex_iff_re_im {f : ℝ → ℂ} {d : ℂ} {t : ℝ} :
    HasDerivAt f d t ↔
      HasDerivAt (fun s ↦ (f s).re) d.re t ∧ HasDerivAt (fun s ↦ (f s).im) d.im t := by
  refine ⟨fun hf ↦ ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ ((f s).re : ℂ)) (d.re : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
  have h2 : HasDerivAt (fun s ↦ ((f s).im : ℂ) * Complex.I) ((d.im : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him).mul_const Complex.I
  have hsum := h1.add h2; rw [Complex.re_add_im] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Complex.re_add_im (f s)).symm)
/-- Equivalence between complex Schrödinger state evolution on `S` and its real-valued block ODE
formulation `dw/dt = A(t) w(t)` on `S`. -/
theorem isSchrodingerStateOn_iff_isRealLinearODEOn {ι : Type*} [Fintype ι]
    (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) (S : Set ℝ) :
    IsSchrodingerStateOn H ψ S ↔
      IsRealLinearODEOn (fun t ↦ realSchrodingerMatrix (H t))
        (fun t ↦ complexToRealVec ι (ψ t)) S := by
  simp only [isSchrodingerStateOn_iff, isRealLinearODEOn_iff, realSchrodingerMatrix_mulVec]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivAt_pi, hasDerivAt_pi, Sum.forall]
  simp only [hasDerivAt_complex_iff_re_im, forall_and, complexToRealVec_apply_inl,
    complexToRealVec_apply_inr]
/-- Global equivalence between complex Schrödinger state evolution and its real-valued block ODE
formulation. -/
theorem isSchrodingerState_iff_isRealLinearODE {ι : Type*} [Fintype ι]
    (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) :
    IsSchrodingerState H ψ ↔
      IsRealLinearODE (fun t ↦ realSchrodingerMatrix (H t))
        (fun t ↦ complexToRealVec ι (ψ t)) := by
  rw [← isSchrodingerStateOn_univ_iff, ← isRealLinearODEOn_univ_iff,
    isSchrodingerStateOn_iff_isRealLinearODEOn]
private lemma dotProduct_mulVec_eq_zero_of_skewSymm {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : Mᵀ = -M) (x : α → ℝ) : x ⬝ᵥ (M *ᵥ x) = 0 := by
  have h1 : x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ b, x a * (M a b * x b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h2 : ∑ a, ∑ b, x a * (M a b * x b) = -∑ b, ∑ a, x a * (M b a * x b) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hba : M a b = -M b a := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hM b) a
    rw [hba]; ring
  have h3 : ∑ b, ∑ a, x a * (M b a * x b) = ∑ b, ∑ a, x b * (M b a * x a) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Along any solution of `dw/dt = A(t) w(t)` on `S` with skew-symmetric generator `A(t)ᵀ = -A(t)`,
the squared Euclidean norm `∑ a, w(t)_a²` has zero derivative on `S`. -/
theorem hasDerivAt_sum_sq_of_isRealLinearODEOn {α : Type*} [Fintype α]
    {A : ℝ → Matrix α α ℝ} {w : ℝ → (α → ℝ)} {S : Set ℝ}
    (hw : IsRealLinearODEOn A w S) (hA : ∀ t ∈ S, (A t)ᵀ = -A t) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ ∑ a : α, (w s a) ^ 2) 0 t := by
  have hcoord := hasDerivAt_pi.mp (hw t ht)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ (hcoord a).pow 2
  have hzero : ∑ a : α, ((2 : ℕ) : ℝ) * w t a ^ (2 - 1) * (A t *ᵥ w t) a = 0 := by
    have h2 : ∑ a : α, ((2 : ℕ) : ℝ) * w t a ^ (2 - 1) * (A t *ᵥ w t) a =
        2 * (w t ⬝ᵥ (A t *ᵥ w t)) := by
      simp only [dotProduct, Finset.mul_sum, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2, dotProduct_mulVec_eq_zero_of_skewSymm (hA t ht) (w t), mul_zero]
  rwa [hzero] at hsum
private lemma eq_of_hasDerivAt_zero_real_on_convex {f : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ t ∈ S, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hnorm : ‖f x - f y‖ ≤ 0 * ‖x - y‖ :=
    hS.norm_image_sub_le_of_norm_deriv_le (fun t ht ↦ (hf t ht).differentiableAt)
      (fun t ht ↦ by simp [(hf t ht).deriv]) hy hx
  rw [zero_mul] at hnorm; exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
/-- Euclidean squared-norm conservation on `[0, T]` (`0 ≤ T`) for `dw/dt = A(t) w(t)` when `A(t)`
is skew-symmetric on `[0, T]`. -/
theorem sum_sq_eq_of_isRealLinearODEOn_Icc {α : Type*} [Fintype α]
    {A : ℝ → Matrix α α ℝ} {w : ℝ → (α → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (hw : IsRealLinearODEOn A w (Set.Icc 0 T)) (hA : ∀ t ∈ Set.Icc 0 T, (A t)ᵀ = -A t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ∑ a : α, (w t a) ^ 2 = ∑ a : α, (w 0 a) ^ 2 :=
  eq_of_hasDerivAt_zero_real_on_convex (convex_Icc 0 T)
    (fun _ hs ↦ hasDerivAt_sum_sq_of_isRealLinearODEOn hw hA hs) ht ⟨le_rfl, hT⟩
/-- Global Euclidean squared-norm conservation for `dw/dt = A(t) w(t)` when `A(t)` is
skew-symmetric for all `t : ℝ`. -/
theorem sum_sq_eq_of_isRealLinearODE {α : Type*} [Fintype α]
    {A : ℝ → Matrix α α ℝ} {w : ℝ → (α → ℝ)}
    (hw : IsRealLinearODE A w) (hA : ∀ t, (A t)ᵀ = -A t) (t : ℝ) :
    ∑ a : α, (w t a) ^ 2 = ∑ a : α, (w 0 a) ^ 2 :=
  eq_of_hasDerivAt_zero_real_on_convex convex_univ
    (fun s _ ↦ hasDerivAt_sum_sq_of_isRealLinearODEOn (hw.isRealLinearODEOn Set.univ)
      (fun r _ ↦ hA r) (Set.mem_univ s)) (Set.mem_univ t) (Set.mem_univ 0)
/-- Equidistant time grid `t_n = n Δt` for uniform one-step time integration. -/
def uniformGrid (Δt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Δt
/-- Definitional expansion of `uniformGrid`. -/
theorem uniformGrid_def (Δt : ℝ) (n : ℕ) : uniformGrid Δt n = (n : ℝ) * Δt := by rfl
@[simp, grind =] theorem uniformGrid_zero (Δt : ℝ) : uniformGrid Δt 0 = 0 := by
  simp [uniformGrid_def]
@[simp, grind =] theorem uniformGrid_one (Δt : ℝ) : uniformGrid Δt 1 = Δt := by
  simp [uniformGrid_def]
/-- Step relation `t_{n+1} = t_n + Δt` on the uniform time grid. -/
theorem uniformGrid_succ (Δt : ℝ) (n : ℕ) :
    uniformGrid Δt (n + 1) = uniformGrid Δt n + Δt := by
  simp only [uniformGrid_def, Nat.cast_add, Nat.cast_one]; ring
/-- Terminal grid point `t_{N_T} = T` when `Δt = T / N_T` and `N_T ≠ 0`. -/
@[simp] theorem uniformGrid_div_self {N_T : ℕ} (T : ℝ) (hN : N_T ≠ 0) :
    uniformGrid (T / (N_T : ℝ)) N_T = T := by
  rw [uniformGrid_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)]
end RealLinearODE

/-! ### 2. Padé stability function, Birkhoff–Varga `A`-stability, and `L`-stability -/
section Stability
open PaperLib.NumericalAnalysis.Approximation (padeExpNum padeExpDenom coeff_padeExpNum
  coeff_padeExpDenom natDegree_padeExpNum natDegree_padeExpDenom padeExpNum_ne_zero
  padeExpDenom_ne_zero)
/-- Numerator polynomial `p_{p,q}(z) ∈ ℂ[X]` of the `(p, q)` Hermite Runge–Kutta stability
function. -/
def hermiteStabilityNum (p q : ℕ) : ℂ[X] := (padeExpNum p q).map (algebraMap ℚ ℂ)
/-- Definitional expansion of `hermiteStabilityNum`. -/
theorem hermiteStabilityNum_def (p q : ℕ) :
    hermiteStabilityNum p q = (padeExpNum p q).map (algebraMap ℚ ℂ) := by rfl
/-- Denominator polynomial `q_{p,q}(z) ∈ ℂ[X]` of the `(p, q)` Hermite Runge–Kutta stability
function. -/
def hermiteStabilityDenom (p q : ℕ) : ℂ[X] := (padeExpDenom p q).map (algebraMap ℚ ℂ)
/-- Definitional expansion of `hermiteStabilityDenom`. -/
theorem hermiteStabilityDenom_def (p q : ℕ) :
    hermiteStabilityDenom p q = (padeExpDenom p q).map (algebraMap ℚ ℂ) := by rfl
/-- Rational stability function `R_{p,q}(z) = p_{p,q}(z) / q_{p,q}(z)` on `ℂ`. -/
def hermiteStabilityFun (p q : ℕ) (z : ℂ) : ℂ :=
  (hermiteStabilityNum p q).eval z / (hermiteStabilityDenom p q).eval z
/-- Definitional expansion of `hermiteStabilityFun`. -/
theorem hermiteStabilityFun_def (p q : ℕ) (z : ℂ) :
    hermiteStabilityFun p q z =
      (hermiteStabilityNum p q).eval z / (hermiteStabilityDenom p q).eval z := by rfl
@[simp, grind =] theorem coeff_hermiteStabilityNum (p q j : ℕ) :
    (hermiteStabilityNum p q).coeff j = ((hermiteCoeff p q j / (j ! : ℝ) : ℝ) : ℂ) := by
  rw [hermiteStabilityNum_def, Polynomial.coeff_map, coeff_padeExpNum,
    hermiteCoeff_div_factorial_eq_padeExpOmega]; simp
@[simp, grind =] theorem coeff_hermiteStabilityDenom (p q j : ℕ) :
    (hermiteStabilityDenom p q).coeff j =
      (-1 : ℂ) ^ j * ((hermiteCoeff q p j / (j ! : ℝ) : ℝ) : ℂ) := by
  rw [hermiteStabilityDenom_def, Polynomial.coeff_map, coeff_padeExpDenom,
    hermiteCoeff_div_factorial_eq_padeExpOmega]; simp
@[simp] theorem eval_zero_hermiteStabilityNum (p q : ℕ) : (hermiteStabilityNum p q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hermiteStabilityNum]; simp
@[simp] theorem eval_zero_hermiteStabilityDenom (p q : ℕ) :
    (hermiteStabilityDenom p q).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hermiteStabilityDenom]; simp
@[simp] theorem hermiteStabilityFun_zero (p q : ℕ) : hermiteStabilityFun p q 0 = 1 := by
  simp [hermiteStabilityFun_def]
@[simp] theorem natDegree_hermiteStabilityNum (p q : ℕ) :
    (hermiteStabilityNum p q).natDegree = p := by
  rw [hermiteStabilityNum_def, Polynomial.natDegree_map_eq_of_injective
    (algebraMap ℚ ℂ).injective, natDegree_padeExpNum]
@[simp] theorem natDegree_hermiteStabilityDenom (p q : ℕ) :
    (hermiteStabilityDenom p q).natDegree = q := by
  rw [hermiteStabilityDenom_def, Polynomial.natDegree_map_eq_of_injective
    (algebraMap ℚ ℂ).injective, natDegree_padeExpDenom]
/-- `hermiteStabilityNum p q` is never the zero polynomial. -/
theorem hermiteStabilityNum_ne_zero (p q : ℕ) : hermiteStabilityNum p q ≠ 0 :=
  Polynomial.map_ne_zero (padeExpNum_ne_zero p q)
/-- `hermiteStabilityDenom p q` is never the zero polynomial. -/
theorem hermiteStabilityDenom_ne_zero (p q : ℕ) : hermiteStabilityDenom p q ≠ 0 :=
  Polynomial.map_ne_zero (padeExpDenom_ne_zero p q)
/-- On Dahlquist's scalar test equation `w'(t) = λ w(t)`, the `(p, q)` Hermite Runge–Kutta step
reduces to `q_{p,q}(λ Δt) w_{n+1} = p_{p,q}(λ Δt) w_n`. -/
theorem hermite_method_scalar_test_eq (p q : ℕ) (lam : ℂ) (Δt : ℝ) (w_curr w_next : ℂ) :
    (∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * (hermiteCoeff q p j : ℂ) *
        ((Δt : ℂ) ^ j / (j ! : ℂ)) * (lam ^ j * w_next) =
      ∑ j ∈ Finset.range (p + 1), (hermiteCoeff p q j : ℂ) *
        ((Δt : ℂ) ^ j / (j ! : ℂ)) * (lam ^ j * w_curr)) ↔
      (hermiteStabilityDenom p q).eval (lam * Δt) * w_next =
        (hermiteStabilityNum p q).eval (lam * Δt) * w_curr := by
  have hlhs : (hermiteStabilityDenom p q).eval (lam * Δt) * w_next =
      ∑ j ∈ Finset.range (q + 1), (-1 : ℂ) ^ j * (hermiteCoeff q p j : ℂ) *
        ((Δt : ℂ) ^ j / (j ! : ℂ)) * (lam ^ j * w_next) := by
    rw [(hermiteStabilityDenom p q).eval_eq_sum_range, natDegree_hermiteStabilityDenom,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_hermiteStabilityDenom, Complex.ofReal_div, Complex.ofReal_natCast, mul_pow]; ring
  have hrhs : (hermiteStabilityNum p q).eval (lam * Δt) * w_curr =
      ∑ j ∈ Finset.range (p + 1), (hermiteCoeff p q j : ℂ) *
        ((Δt : ℂ) ^ j / (j ! : ℂ)) * (lam ^ j * w_curr) := by
    rw [(hermiteStabilityNum p q).eval_eq_sum_range, natDegree_hermiteStabilityNum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_hermiteStabilityNum, Complex.ofReal_div, Complex.ofReal_natCast, mul_pow]; ring
  rw [hlhs, hrhs]
/-- Coprimality (no common complex roots) of the Padé stability numerator and denominator for all
`p, q : ℕ`. -/
theorem not_eval_hermiteStabilityNum_and_denom_eq_zero (p q : ℕ) (z : ℂ) :
    ¬ ((hermiteStabilityNum p q).eval z = 0 ∧ (hermiteStabilityDenom p q).eval z = 0) := by
  rintro ⟨hN, hD⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · have hdeg := natDegree_hermiteStabilityNum 0 q
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C] at hN
    have h0 := eval_zero_hermiteStabilityNum 0 q
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C] at h0
    exact one_ne_zero (h0.symm.trans hN)
  rcases eq_or_ne q 0 with rfl | hq0
  · have hdeg := natDegree_hermiteStabilityDenom p 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C] at hD
    have h0 := eval_zero_hermiteStabilityDenom p 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C] at h0
    exact one_ne_zero (h0.symm.trans hD)
  set N := hermiteStabilityNum p q; set D := hermiteStabilityDenom p q
  let G : ℂ[X] := Polynomial.X - Polynomial.C z
  have hGN : G ∣ N := Polynomial.dvd_iff_isRoot.mpr hN
  have hGD : G ∣ D := Polynomial.dvd_iff_isRoot.mpr hD
  have hG_monic : G.Monic := Polynomial.monic_X_sub_C z
  have hord : Polynomial.IsExpRationalOrder N D (p + q) := Polynomial.isExpRationalOrder_padeExp p q
  have hbar := (hord.div_of_dvd hGN hGD).le_add_natDegree
  have hN_div0 : N / G ≠ 0 := fun h0 ↦ hermiteStabilityNum_ne_zero p q
    (by have hm := EuclideanDomain.mul_div_cancel' hG_monic.ne_zero hGN
        rw [h0, mul_zero] at hm; exact hm.symm)
  have hD_div0 : D / G ≠ 0 := fun h0 ↦ hermiteStabilityDenom_ne_zero p q
    (by have hm := EuclideanDomain.mul_div_cancel' hG_monic.ne_zero hGD
        rw [h0, mul_zero] at hm; exact hm.symm)
  have hN_deg : p = 1 + (N / G).natDegree := by
    have := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hG_monic.ne_zero hGN)
    rw [Polynomial.natDegree_mul hG_monic.ne_zero hN_div0, Polynomial.natDegree_X_sub_C,
      natDegree_hermiteStabilityNum] at this; exact this.symm
  have hD_deg : q = 1 + (D / G).natDegree := by
    have := congrArg Polynomial.natDegree (EuclideanDomain.mul_div_cancel' hG_monic.ne_zero hGD)
    rw [Polynomial.natDegree_mul hG_monic.ne_zero hD_div0, Polynomial.natDegree_X_sub_C,
      natDegree_hermiteStabilityDenom] at this; exact this.symm
  omega
private def shiftedLegendre (p : ℕ) : ℝ[X] :=
  Polynomial.C ((p ! : ℝ)⁻¹) * Polynomial.derivative^[p] (Polynomial.X ^ p * (Polynomial.X - 1) ^ p)
private lemma shiftedLegendre_natDegree (p : ℕ) : (shiftedLegendre p).natDegree = p := by
  let B : ℝ[X] := Polynomial.X ^ p * (Polynomial.X - 1) ^ p
  have hB_monic : B.Monic := by
    dsimp [B]; rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp]
    exact (Polynomial.monic_X_pow p).mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow p)
  have hB_deg : B.natDegree = 2 * p := by
    dsimp [B]; rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
      (Polynomial.monic_X_pow p).natDegree_mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow p),
      Polynomial.natDegree_X_pow, (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one, two_mul]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [shiftedLegendre, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hB_deg]; omega), smul_zero, mul_zero]
  · rw [shiftedLegendre, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
      ← two_mul, ← hB_deg, Polynomial.coeff_natDegree, hB_monic.leadingCoeff, nsmul_eq_mul, mul_one]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
      (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne')
private lemma integral_shiftedLegendre_mul_eq_zero {p : ℕ} {Q : ℝ[X]}
    (hQ : Q ∈ Polynomial.degreeLT ℝ p) :
    ∫ s in (0 : ℝ)..1, (shiftedLegendre p).eval s * Q.eval s = 0 := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  have hQ_deg : Q.natDegree < p := by
    have h := Polynomial.mem_degreeLT.mp hQ
    rwa [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt] at h
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  let B : ℝ[X] := Polynomial.X ^ (m + 1) * (Polynomial.X - 1) ^ (m + 1)
  let g : ℝ → ℝ := fun s ↦ (((m + 1)! : ℝ)⁻¹) * B.eval s
  have hg_c : ContDiff ℝ (m + 1 : ℕ) g := contDiff_const.mul (poly_contDiff B _)
  have hg_top : ∀ s, iteratedDeriv (m + 1) g s = (shiftedLegendre (m + 1)).eval s := fun s ↦ by
    change iteratedDeriv (m + 1) (fun u ↦ (((m + 1)! : ℝ)⁻¹) * B.eval u) s =
      (Polynomial.C (((m + 1)! : ℝ)⁻¹) * Polynomial.derivative^[m + 1] B).eval s
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_eval_poly, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hg0 : ∀ j ≤ m, iteratedDeriv j g 0 = 0 := fun j hj ↦ by
    dsimp [g]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_eval_poly_zero]
    rw [(Polynomial.X_pow_dvd_iff.mp (dvd_mul_right (Polynomial.X ^ (m + 1)) _)) j (by omega),
      mul_zero, mul_zero]
  have hg1 : ∀ j ≤ m, iteratedDeriv j g 1 = 0 := fun j hj ↦ by
    dsimp [g]; rw [iteratedDeriv_const_mul_field]
    let E : ℝ[X] := B.comp (Polynomial.C 1 + Polynomial.C 1 * Polynomial.X)
    have heq : iteratedDeriv j (fun s ↦ B.eval s) 1 = iteratedDeriv j (fun s ↦ E.eval s) 0 := by
      rw [iteratedDeriv_eval_poly, iteratedDeriv_eval_poly]
      dsimp [E]; rw [derivative_iterate_comp_linear]; simp
    have hdvd : Polynomial.X ^ (m + 1) ∣ E := by
      dsimp [E, B]; simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      rw [show Polynomial.C (1 : ℝ) + Polynomial.C 1 * Polynomial.X - 1 = Polynomial.X by simp]
      exact dvd_mul_left _ _
    rw [heq, iteratedDeriv_eval_poly_zero, (Polynomial.X_pow_dvd_iff.mp hdvd) j (by omega),
      mul_zero, mul_zero]
  have hibp := integral_poly_mul_iteratedDeriv (Nat.lt_succ_iff.mp hQ_deg) hg_c
  rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [hg1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero],
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hg0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero], sub_zero] at hibp
  have hcongr : (fun s ↦ (shiftedLegendre (m + 1)).eval s * Q.eval s) =
      fun s ↦ Q.eval s * iteratedDeriv (m + 1) g s := funext fun s ↦ by rw [hg_top, mul_comm]
  rw [hcongr, hibp]
private def birkhoffWave (p : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (p + 1),
    z ^ k * (((Polynomial.derivative^[p - k] (shiftedLegendre p)).eval s : ℝ) : ℂ)
private def birkhoffWaveDeriv (p : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  ∑ m ∈ Finset.range p,
    z ^ (m + 1) * (((Polynomial.derivative^[p - m] (shiftedLegendre p)).eval s : ℝ) : ℂ)
private lemma shiftedLegendre_iter_deriv_eq (p k : ℕ) (hk : k ≤ p) :
    Polynomial.derivative^[p - k] (shiftedLegendre p) =
      Polynomial.C ((-1 : ℝ) ^ p * ((p ! : ℝ)⁻¹)) *
        Polynomial.derivative^[2 * p - k] ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p) := by
  have hB : ((Polynomial.X : ℝ[X]) ^ p * (Polynomial.X - 1) ^ p) =
      Polynomial.C ((-1 : ℝ) ^ p) * (Polynomial.X ^ p * (1 - Polynomial.X) ^ p) := by
    have h1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.C (-1 : ℝ) * (1 - Polynomial.X) := by
      ext m; rcases m with _ | _ | m <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [h1, mul_pow, ← Polynomial.C_pow, mul_left_comm (Polynomial.X ^ p)]
  rw [shiftedLegendre, derivative_iterate_C_mul, ← Function.iterate_add_apply, hB,
    derivative_iterate_C_mul, ← mul_assoc, ← Polynomial.C_mul, mul_comm ((p ! : ℝ)⁻¹),
    show p - k + p = 2 * p - k by omega]
private lemma birkhoffWave_zero (p : ℕ) (z : ℂ) :
    birkhoffWave p z 0 = (((2 * p)! : ℂ) / (p ! : ℂ)) * (hermiteStabilityDenom p p).eval z := by
  rw [birkhoffWave, (hermiteStabilityDenom p p).eval_eq_sum_range,
    natDegree_hermiteStabilityDenom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h0 := darboux_kernel_eval_zero p p k (by omega)
  rw [show p + p = 2 * p by omega, ite_eq_left hkp] at h0
  have hf2 : ((2 * p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hev : (Polynomial.derivative^[p - k] (shiftedLegendre p)).eval 0 =
      (((2 * p)! : ℝ) / (p ! : ℝ)) * ((-1 : ℝ) ^ k * (hermiteCoeff p p k / (k ! : ℝ))) := by
    rw [shiftedLegendre_iter_deriv_eq p k hkp, Polynomial.eval_mul, Polynomial.eval_C]
    have h0' := congrArg (· * ((2 * p)! : ℝ)) h0; rw [div_mul_cancel₀ _ hf2] at h0'
    have hval : (Polynomial.derivative^[2 * p - k]
        ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 0 =
        (-1 : ℝ) ^ (2 * p - k) * ((2 * p)! : ℝ) *
          ((-1 : ℝ) ^ p * (hermiteCoeff p p k / (k ! : ℝ))) := by
      calc (Polynomial.derivative^[2 * p - k]
            ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 0
          = (-1 : ℝ) ^ (2 * p - k) * ((-1 : ℝ) ^ (2 * p - k) *
              (Polynomial.derivative^[2 * p - k]
                ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 0) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        _ = _ := by rw [h0']; ring
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (2 * p - k) * (-1 : ℝ) ^ p = (-1 : ℝ) ^ k := by
      have hsq : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      calc (-1 : ℝ) ^ p * (-1 : ℝ) ^ (2 * p - k) * (-1 : ℝ) ^ p
          = (-1 : ℝ) ^ (4 * p - k) * (-1 : ℝ) ^ (2 * k) := by
            rw [hsq, mul_one, ← pow_add, ← pow_add, show p + (2 * p - k) + p = 4 * p - k by omega]
        _ = (-1 : ℝ) ^ (2 * (2 * p)) * (-1 : ℝ) ^ k := by
            rw [← pow_add, show 4 * p - k + 2 * k = 2 * (2 * p) + k by omega, pow_add]
        _ = (-1 : ℝ) ^ k := by rw [pow_mul]; norm_num
    rw [hval, div_eq_mul_inv, ← hsign]; ring
  rw [hev, coeff_hermiteStabilityDenom]; push_cast; ring
private lemma birkhoffWave_one (p : ℕ) (z : ℂ) :
    birkhoffWave p z 1 = (((2 * p)! : ℂ) / (p ! : ℂ)) * (hermiteStabilityNum p p).eval z := by
  rw [birkhoffWave, (hermiteStabilityNum p p).eval_eq_sum_range,
    natDegree_hermiteStabilityNum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := darboux_kernel_eval_one p p k (by omega)
  rw [show p + p = 2 * p by omega, ite_eq_left hkp] at h1
  have hf2 : ((2 * p)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hev : (Polynomial.derivative^[p - k] (shiftedLegendre p)).eval 1 =
      (((2 * p)! : ℝ) / (p ! : ℝ)) * (hermiteCoeff p p k / (k ! : ℝ)) := by
    rw [shiftedLegendre_iter_deriv_eq p k hkp, Polynomial.eval_mul, Polynomial.eval_C]
    have h1' := congrArg (· * ((2 * p)! : ℝ)) h1; rw [div_mul_cancel₀ _ hf2] at h1'
    have hval : (Polynomial.derivative^[2 * p - k]
        ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 1 =
        (-1 : ℝ) ^ (2 * p - k) * ((2 * p)! : ℝ) *
          ((-1 : ℝ) ^ p * (-1 : ℝ) ^ k * (hermiteCoeff p p k / (k ! : ℝ))) := by
      calc (Polynomial.derivative^[2 * p - k]
            ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 1
          = (-1 : ℝ) ^ (2 * p - k) * ((-1 : ℝ) ^ (2 * p - k) *
              (Polynomial.derivative^[2 * p - k]
                ((Polynomial.X : ℝ[X]) ^ p * (1 - Polynomial.X) ^ p)).eval 1) := by
            rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        _ = _ := by rw [h1']; ring
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (2 * p - k) * (-1 : ℝ) ^ p * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add,
        show p + (2 * p - k) + p + k = 2 * (2 * p) by omega, pow_mul]; norm_num
    rw [hval, div_eq_mul_inv]
    calc ((-1 : ℝ) ^ p * (p ! : ℝ)⁻¹) * ((-1 : ℝ) ^ (2 * p - k) * ((2 * p)! : ℝ) *
          ((-1 : ℝ) ^ p * (-1 : ℝ) ^ k * (hermiteCoeff p p k / (k ! : ℝ))))
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ (2 * p - k) * (-1 : ℝ) ^ p * (-1 : ℝ) ^ k) *
            ((((2 * p)! : ℝ) * (p ! : ℝ)⁻¹) * (hermiteCoeff p p k / (k ! : ℝ))) := by ring
      _ = (((2 * p)! : ℝ) * (p ! : ℝ)⁻¹) * (hermiteCoeff p p k / (k ! : ℝ)) := by
          rw [hsign, one_mul]
  rw [hev, coeff_hermiteStabilityNum]; push_cast; ring
private lemma hasDerivAt_birkhoffWave (p : ℕ) (z : ℂ) (s : ℝ) :
    HasDerivAt (birkhoffWave p z) (birkhoffWaveDeriv p z s) s := by
  have hsum : HasDerivAt (birkhoffWave p z)
      (∑ k ∈ Finset.range (p + 1),
        z ^ k * (((Polynomial.derivative^[p - k + 1] (shiftedLegendre p)).eval s : ℝ) : ℂ)) s := by
    unfold birkhoffWave; refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hp : HasDerivAt (fun u ↦ (Polynomial.derivative^[p - k] (shiftedLegendre p)).eval u)
        ((Polynomial.derivative^[p - k + 1] (shiftedLegendre p)).eval s) s := by
      rw [Function.iterate_succ_apply']
      exact (Polynomial.derivative^[p - k] (shiftedLegendre p)).hasDerivAt s
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hp).const_mul (z ^ k)
  have htop : Polynomial.derivative^[p + 1] (shiftedLegendre p) = 0 := by
    ext m; rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [shiftedLegendre_natDegree]; omega),
      smul_zero]
  have heq : (∑ k ∈ Finset.range (p + 1),
      z ^ k * (((Polynomial.derivative^[p - k + 1] (shiftedLegendre p)).eval s : ℝ) : ℂ)) =
      birkhoffWaveDeriv p z s := by
    rw [Finset.sum_range_succ', birkhoffWaveDeriv]
    simp only [Nat.sub_zero, htop, Polynomial.eval_zero, Complex.ofReal_zero, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have := Finset.mem_range.mp hm; rw [show p - (m + 1) + 1 = p - m by omega]
  rwa [heq] at hsum
private lemma birkhoffWave_ode (p : ℕ) (z : ℂ) (s : ℝ) :
    z * birkhoffWave p z s =
      birkhoffWaveDeriv p z s + z ^ (p + 1) * (((shiftedLegendre p).eval s : ℝ) : ℂ) := by
  rw [birkhoffWave, Finset.mul_sum, Finset.sum_range_succ, birkhoffWaveDeriv]
  simp only [Nat.sub_self, Function.iterate_zero_apply]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← pow_succ']
  · rw [← mul_assoc, ← pow_succ']
private lemma birkhoffWave_energy_eq (p : ℕ) (z : ℂ) :
    Complex.normSq z *
        (Complex.normSq (birkhoffWave p z 1) - Complex.normSq (birkhoffWave p z 0)) =
      2 * z.re * ∫ s in (0 : ℝ)..1, Complex.normSq (birkhoffWaveDeriv p z s) := by
  let Qz : ℝ[X] := ∑ m ∈ Finset.range p,
    Polynomial.C ((star z * z ^ (p + 1) * star (z ^ (m + 1))).re) *
      (Polynomial.derivative^[p - m] (shiftedLegendre p))
  have hQz_deg : Qz ∈ Polynomial.degreeLT ℝ p := by
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hmp : m < p := Finset.mem_range.mp hm
    rw [Polynomial.mem_degreeLT]
    set R := Polynomial.C ((star z * z ^ (p + 1) * star (z ^ (m + 1))).re) *
      (Polynomial.derivative^[p - m] (shiftedLegendre p))
    rcases eq_or_ne R 0 with h0 | h0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe p
    · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
      have hle : R.natDegree ≤ m := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
        dsimp [R]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [shiftedLegendre_natDegree]; omega), smul_zero, mul_zero]
      omega
  have hQz_eval : ∀ s : ℝ, Qz.eval s =
      (star z * z ^ (p + 1) * star (birkhoffWaveDeriv p z s)).re := fun s ↦ by
    rw [birkhoffWaveDeriv, star_sum, Finset.mul_sum, Complex.re_sum]
    dsimp [Qz]; rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]; ring
  let E : ℝ → ℝ := fun s ↦ Complex.normSq z * Complex.normSq (birkhoffWave p z s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E
      (2 * z.re * Complex.normSq (birkhoffWaveDeriv p z s) +
        2 * ((shiftedLegendre p).eval s * Qz.eval s)) s := fun s ↦ by
    obtain ⟨hre, him⟩ := hasDerivAt_complex_iff_re_im.mp (hasDerivAt_birkhoffWave p z s)
    have hnsq : HasDerivAt (fun t ↦ Complex.normSq (birkhoffWave p z t))
        (2 * ((birkhoffWave p z s).re * (birkhoffWaveDeriv p z s).re +
          (birkhoffWave p z s).im * (birkhoffWaveDeriv p z s).im)) s := by
      have h1 := (hre.pow 2).add (him.pow 2)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [Complex.normSq_apply, sq]
      · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine (hnsq.const_mul (Complex.normSq z)).congr_deriv ?_
    have halg : Complex.normSq z * (2 * ((birkhoffWave p z s).re * (birkhoffWaveDeriv p z s).re +
          (birkhoffWave p z s).im * (birkhoffWaveDeriv p z s).im)) =
        2 * (star z * (z * birkhoffWave p z s) * star (birkhoffWaveDeriv p z s)).re := by
      simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [halg, birkhoffWave_ode p z s, hQz_eval s]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hc_bwd : Continuous (birkhoffWaveDeriv p z) := by
    unfold birkhoffWaveDeriv
    exact (ContDiff.sum fun m _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (poly_contDiff _ ⊤))).continuous
  have hint1 : IntervalIntegrable
      (fun s ↦ 2 * z.re * Complex.normSq (birkhoffWaveDeriv p z s)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (Complex.continuous_normSq.comp hc_bwd)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s ↦ 2 * ((shiftedLegendre p).eval s * Qz.eval s)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((shiftedLegendre p).continuous.mul Qz.continuous)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hE_deriv s)
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_shiftedLegendre_mul_eq_zero hQz_deg,
    mul_zero, add_zero] at hftc
  dsimp [E] at hftc; linarith
/-- Denominator non-vanishing on the closed left half-plane (`Re z ≤ 0`) for all diagonal `(p, p)`
Hermite Runge–Kutta methods. -/
theorem hermiteStabilityDenom_eval_ne_zero_of_re_le_zero {p : ℕ} {z : ℂ} (hz : z.re ≤ 0) :
    (hermiteStabilityDenom p p).eval z ≠ 0 := by
  intro hD0
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hD0
  have hen := birkhoffWave_energy_eq p z
  rw [birkhoffWave_zero, hD0, mul_zero, map_zero, sub_zero] at hen
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, Complex.normSq (birkhoffWaveDeriv p z s) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ Complex.normSq_nonneg _
  have hrhs_le : 2 * z.re * ∫ s in (0 : ℝ)..1, Complex.normSq (birkhoffWaveDeriv p z s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_nn
  have hU1_le : Complex.normSq (birkhoffWave p z 1) ≤ 0 := by nlinarith [Complex.normSq_pos.mpr hz0]
  have hU1_zero : birkhoffWave p z 1 = 0 :=
    Complex.normSq_eq_zero.mp (le_antisymm hU1_le (Complex.normSq_nonneg _))
  rw [birkhoffWave_one] at hU1_zero
  have hc_ne : (((2 * p)! : ℂ) / (p ! : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact not_eval_hermiteStabilityNum_and_denom_eq_zero p p z
    ⟨(mul_eq_zero.mp hU1_zero).resolve_left hc_ne, hD0⟩
/-- **Birkhoff–Varga Unconditional `A`-Stability**: for all `p : ℕ` and all `z ∈ ℂ` with
`Re z ≤ 0`, `‖hermiteStabilityFun p p z‖ ≤ 1`. -/
theorem norm_hermiteStabilityFun_le_one_of_re_le_zero {p : ℕ} {z : ℂ} (hz : z.re ≤ 0) :
    ‖hermiteStabilityFun p p z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hD_ne := hermiteStabilityDenom_eval_ne_zero_of_re_le_zero (p := p) hz
  have hen := birkhoffWave_energy_eq p z
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, Complex.normSq (birkhoffWaveDeriv p z s) :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ Complex.normSq_nonneg _
  have hdiff_le : Complex.normSq (birkhoffWave p z 1) ≤ Complex.normSq (birkhoffWave p z 0) := by
    have : Complex.normSq z *
        (Complex.normSq (birkhoffWave p z 1) - Complex.normSq (birkhoffWave p z 0)) ≤ 0 := by
      rw [hen]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_nn
    nlinarith [Complex.normSq_pos.mpr hz0]
  rw [birkhoffWave_one, birkhoffWave_zero, map_mul, map_mul] at hdiff_le
  have hc_pos : 0 < Complex.normSq (((2 * p)! : ℂ) / (p ! : ℂ)) :=
    Complex.normSq_pos.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hND_sq : ‖(hermiteStabilityNum p p).eval z‖ ^ 2 ≤
      ‖(hermiteStabilityDenom p p).eval z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq]; nlinarith
  rw [hermiteStabilityFun_def, norm_div, div_le_one (norm_pos_iff.mpr hD_ne)]
  exact le_of_sq_le_sq hND_sq (norm_nonneg _)
/-- **Imaginary-Axis Unitarity**: for all `p : ℕ` and purely imaginary `z ∈ ℂ` (`Re z = 0`),
`‖hermiteStabilityFun p p z‖ = 1`. -/
theorem norm_hermiteStabilityFun_eq_one_of_re_eq_zero {p : ℕ} {z : ℂ} (hz : z.re = 0) :
    ‖hermiteStabilityFun p p z‖ = 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hD_ne := hermiteStabilityDenom_eval_ne_zero_of_re_le_zero (p := p) hz.le
  have hen := birkhoffWave_energy_eq p z; rw [hz, mul_zero, zero_mul] at hen
  have hdiff_eq : Complex.normSq (birkhoffWave p z 1) = Complex.normSq (birkhoffWave p z 0) := by
    nlinarith [Complex.normSq_pos.mpr hz0]
  rw [birkhoffWave_one, birkhoffWave_zero, map_mul, map_mul] at hdiff_eq
  have hc_pos : 0 < Complex.normSq (((2 * p)! : ℂ) / (p ! : ℂ)) :=
    Complex.normSq_pos.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hND_sq : ‖(hermiteStabilityNum p p).eval z‖ ^ 2 =
      ‖(hermiteStabilityDenom p p).eval z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq]; nlinarith
  have hND : ‖(hermiteStabilityNum p p).eval z‖ = ‖(hermiteStabilityDenom p p).eval z‖ :=
    le_antisymm (le_of_sq_le_sq hND_sq.le (norm_nonneg _))
      (le_of_sq_le_sq hND_sq.ge (norm_nonneg _))
  rw [hermiteStabilityFun_def, norm_div, hND, div_self (norm_ne_zero_iff.mpr hD_ne)]
private lemma integral_pos_of_cont_nonneg_exists_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < f s₀) : 0 < ∫ s in (0 : ℝ)..1, f s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f s₀ / 2) (half_pos hpos)
  set a := max (0 : ℝ) (s₀ - δ / 2); set b := min (1 : ℝ) (s₀ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _; have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := lt_min (max_lt zero_lt_one (by linarith [hs₀.2]))
    (max_lt (by linarith [hs₀.1]) (by linarith))
  have hsub1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
    (hf.intervalIntegrable (μ := MeasureTheory.volume) a 1)
  have hsub2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hf.intervalIntegrable (μ := MeasureTheory.volume) b 1)
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..a, f s :=
    intervalIntegral.integral_nonneg ha0 fun s hs ↦ hnn s ⟨hs.1, hs.2.trans (hab.le.trans hb1)⟩
  have h3 : 0 ≤ ∫ s in b..1, f s :=
    intervalIntegral.integral_nonneg hb1 fun s hs ↦ hnn s ⟨(ha0.trans hab.le).trans hs.1, hs.2⟩
  have h2 : (b - a) * (f s₀ / 2) ≤ ∫ s in a..b, f s := by
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le
      ((continuous_const (y := f s₀ / 2)).intervalIntegrable a b) (hf.intervalIntegrable a b)
      fun s hs ↦ by
        have hdist : dist s s₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (s₀ - δ / 2), hs.1],
            by linarith [min_le_right (1 : ℝ) (s₀ + δ / 2), hs.2]⟩
        have := hball hdist; rw [Real.dist_eq, abs_lt] at this; linarith
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hpos_mid : 0 < (b - a) * (f s₀ / 2) := mul_pos (by linarith) (half_pos hpos)
  linarith
/-- **Strict Left-Half-Plane Contractivity**: for `p ≥ 1` and `Re z < 0`,
`‖hermiteStabilityFun p p z‖ < 1`. -/
theorem norm_hermiteStabilityFun_lt_one_of_re_lt_zero {p : ℕ} {z : ℂ} (hp : 1 ≤ p)
    (hz : z.re < 0) : ‖hermiteStabilityFun p p z‖ < 1 := by
  have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz
  have hD_ne := hermiteStabilityDenom_eval_ne_zero_of_re_le_zero (p := p) hz.le
  have hc_deriv : Continuous (fun s ↦ Complex.normSq (birkhoffWaveDeriv p z s)) := by
    unfold birkhoffWaveDeriv
    exact Complex.continuous_normSq.comp ((ContDiff.sum fun m _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (poly_contDiff _ ⊤))).continuous)
  have hex_pos : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, 0 < Complex.normSq (birkhoffWaveDeriv p z s₀) := by
    by_contra! hall
    have hzero_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, birkhoffWaveDeriv p z s = 0 := fun s hs ↦
      Complex.normSq_eq_zero.mp (le_antisymm (hall s hs) (Complex.normSq_nonneg _))
    have hU_const : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        birkhoffWave p z s = birkhoffWave p z 0 := fun s hs ↦ by
      have hre_eq := eq_of_hasDerivAt_zero_real_on_convex (convex_Icc 0 1)
        (fun t ht ↦ by
          have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_birkhoffWave p z t)
          rwa [hzero_d t ht, Complex.reCLM_apply, Complex.zero_re] at hr) hs ⟨le_rfl, zero_le_one⟩
      have him_eq := eq_of_hasDerivAt_zero_real_on_convex (convex_Icc 0 1)
        (fun t ht ↦ by
          have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_birkhoffWave p z t)
          rwa [hzero_d t ht, Complex.imCLM_apply, Complex.zero_im] at hi) hs ⟨le_rfl, zero_le_one⟩
      exact Complex.ext hre_eq him_eq
    have hP_const : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (shiftedLegendre p).eval s = (shiftedLegendre p).eval 0 := fun s hs ↦ by
      have h1 := birkhoffWave_ode p z s; have h0 := birkhoffWave_ode p z 0
      rw [hzero_d s hs, zero_add, hU_const s hs] at h1
      rw [hzero_d 0 ⟨le_rfl, zero_le_one⟩, zero_add] at h0
      exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero (p + 1) hz0) (h1.symm.trans h0))
    let R : ℝ[X] := shiftedLegendre p - Polynomial.C ((shiftedLegendre p).eval 0)
    have hR_ne : R ≠ 0 := fun hR0 ↦ by
      have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp hR0)
      rw [shiftedLegendre_natDegree, Polynomial.natDegree_C] at hdeg; omega
    have hR_deg : R.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans
      (by rw [shiftedLegendre_natDegree, Polynomial.natDegree_C]; omega)
    let pts : Finset ℝ := Finset.univ.image fun k : Fin (p + 1) ↦ (k.1 : ℝ) / (p : ℝ)
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpts_card : pts.card = p + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_fin]
      intro i j hij; ext; exact_mod_cast (div_left_inj₀ hp_ne).mp hij
    have hpts_roots : pts ⊆ R.roots.toFinset := fun x hx ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      have hmem_Icc : (k.1 : ℝ) / (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.2)⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_C, hP_const _ hmem_Icc, sub_self]
    have h1 := hpts_card ▸ Finset.card_le_card hpts_roots
    have h2 := Multiset.toFinset_card_le R.roots
    have h3 := (Polynomial.card_roots' R).trans hR_deg
    omega
  obtain ⟨s₀, hs₀, hpos⟩ := hex_pos
  have hint_pos := integral_pos_of_cont_nonneg_exists_pos hc_deriv
    (fun s _ ↦ Complex.normSq_nonneg _) hs₀ hpos
  have hen := birkhoffWave_energy_eq p z
  have hdiff_lt : Complex.normSq (birkhoffWave p z 1) < Complex.normSq (birkhoffWave p z 0) := by
    have : Complex.normSq z *
        (Complex.normSq (birkhoffWave p z 1) - Complex.normSq (birkhoffWave p z 0)) < 0 := by
      rw [hen]; exact mul_neg_of_neg_of_pos (by linarith) hint_pos
    nlinarith [Complex.normSq_pos.mpr hz0]
  rw [birkhoffWave_one, birkhoffWave_zero, map_mul, map_mul] at hdiff_lt
  have hc_pos : 0 < Complex.normSq (((2 * p)! : ℂ) / (p ! : ℂ)) :=
    Complex.normSq_pos.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hND_sq : ‖(hermiteStabilityNum p p).eval z‖ ^ 2 <
      ‖(hermiteStabilityDenom p p).eval z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq]; nlinarith
  have hND : ‖(hermiteStabilityNum p p).eval z‖ < ‖(hermiteStabilityDenom p p).eval z‖ := by
    nlinarith [norm_nonneg ((hermiteStabilityNum p p).eval z),
      norm_nonneg ((hermiteStabilityDenom p p).eval z)]
  rw [hermiteStabilityFun_def, norm_div, div_lt_one (norm_pos_iff.mpr hD_ne)]
  exact hND
/-- **`L`-Stability Decay Characterization**: `hermiteStabilityFun p q z → 0` as `|z| → ∞` in `ℂ`
if and only if `p < q`. -/
theorem tendsto_hermiteStabilityFun_cobounded_zero_iff (p q : ℕ) :
    Filter.Tendsto (hermiteStabilityFun p q) (Bornology.cobounded ℂ) (nhds 0) ↔ p < q := by
  let Nr : ℝ[X] := (padeExpNum p q).map (algebraMap ℚ ℝ)
  let Dr : ℝ[X] := (padeExpDenom p q).map (algebraMap ℚ ℝ)
  have hNr0 : Nr ≠ 0 := Polynomial.map_ne_zero (padeExpNum_ne_zero p q)
  have hDr0 : Dr ≠ 0 := Polynomial.map_ne_zero (padeExpDenom_ne_zero p q)
  have hN_deg : Nr.natDegree = p := by
    dsimp [Nr]; rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      natDegree_padeExpNum]
  have hD_deg : Dr.natDegree = q := by
    dsimp [Dr]; rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      natDegree_padeExpDenom]
  have heq : hermiteStabilityFun p q =
      fun z : ℂ ↦ Polynomial.aeval z Nr / Polynomial.aeval z Dr := by
    ext z
    have h1 : Nr.map (algebraMap ℝ ℂ) = hermiteStabilityNum p q := by
      dsimp [Nr, hermiteStabilityNum]
      rw [Polynomial.map_map, Subsingleton.elim ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ))
        (algebraMap ℚ ℂ)]
    have h2 : Dr.map (algebraMap ℝ ℂ) = hermiteStabilityDenom p q := by
      dsimp [Dr, hermiteStabilityDenom]
      rw [Polynomial.map_map, Subsingleton.elim ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ))
        (algebraMap ℚ ℂ)]
    rw [hermiteStabilityFun_def, ← h1, ← h2, Polynomial.aeval_def, Polynomial.eval_map,
      Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq, Polynomial.tendsto_aeval_div_cobounded_zero_iff hNr0 hDr0, hN_deg, hD_deg]
end Stability

/-! ### 3. Recursive derivative operators, Algorithm 1, and Section 3.5 drift preconditioner -/
section JetAndPreconditioner
/-- Recursive state-derivative operator `D_{n,j}` satisfying `D_{n,0} = I` and
`D_{n,j+1} = ∑_{i=0}^j \binom{j}{i} A_n^{(j-i)} D_{n,i}`. -/
def derivMatrix {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A_deriv : ℕ → Matrix α α R) : ℕ → Matrix α α R
  | 0 => 1
  | j + 1 => (Finset.range (j + 1)).attach.sum fun i ↦
      (j.choose i.1 : R) • (A_deriv (j - i.1) * derivMatrix A_deriv i.1)
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem derivMatrix_zero {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A_deriv : ℕ → Matrix α α R) : derivMatrix A_deriv 0 = 1 := by simp [derivMatrix]
@[simp, grind =] theorem derivMatrix_succ {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A_deriv : ℕ → Matrix α α R) (j : ℕ) :
    derivMatrix A_deriv (j + 1) = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : R) • (A_deriv (j - i) * derivMatrix A_deriv i) := by
  conv_lhs => rw [derivMatrix]
  exact Finset.sum_attach (Finset.range (j + 1))
    fun i ↦ (j.choose i : R) • (A_deriv (j - i) * derivMatrix A_deriv i)
/-- First-order jet matrix `D_{n,1} = A_n^{(0)}`. -/
theorem derivMatrix_one {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A_deriv : ℕ → Matrix α α R) : derivMatrix A_deriv 1 = A_deriv 0 := by simp
/-- Transpose base case `(D_{n,0})ᵀ = I`. -/
theorem derivMatrix_transpose_zero {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (A_deriv : ℕ → Matrix α α R) : (derivMatrix A_deriv 0)ᵀ = 1 := by simp
/-- Transpose recursion `(D_{n,j+1})ᵀ = ∑_{i=0}^j \binom{j}{i} (D_{n,i})ᵀ (A_n^{(j-i)})ᵀ`. -/
theorem derivMatrix_transpose_succ {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (A_deriv : ℕ → Matrix α α R) (j : ℕ) :
    (derivMatrix A_deriv (j + 1))ᵀ = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : R) • ((derivMatrix A_deriv i)ᵀ * (A_deriv (j - i))ᵀ) := by
  rw [derivMatrix_succ, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, Matrix.transpose_mul]
section SmoothJet
open scoped Matrix.Norms.Frobenius
private def realMatrixEntryCLM (α : Type*) (a b : α) : Matrix α α ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrix_elem a b }
private def vecCoordCLM (α : Type*) (a : α) : (α → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj a
private lemma iteratedDeriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {N : ℕ} (hf : ContDiff ℝ (N : ℕ) f) :
    ∀ {k : ℕ}, k ≤ N → ∀ s : ℝ, iteratedDeriv k (fun u ↦ L (f u)) s = L (iteratedDeriv k f s) := by
  intro k; induction k generalizing f N with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk s
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
    have hf' := hf; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf'
    obtain ⟨hdf, -, hcf'⟩ := hf'
    have hd : deriv (fun u ↦ L (f u)) = fun u ↦ L (deriv f u) :=
      funext fun u ↦ (L.hasFDerivAt.comp_hasDerivAt u hdf.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ', hd, ih hcf' (by omega), ← iteratedDeriv_succ']
/-- Automatic `C^{m+1}` smoothness of any global solution `w` of `dw/dt = A(t) w(t)` when
`A ∈ C^m`. -/
theorem contDiff_of_isRealLinearODE {α : Type*} [Fintype α] {m : ℕ} {A : ℝ → Matrix α α ℝ}
    {w : ℝ → (α → ℝ)} (hA : ContDiff ℝ (m : ℕ) A) (hw : IsRealLinearODE A w) :
    ContDiff ℝ ((m + 1 : ℕ)) w := by
  have hdiff : Differentiable ℝ w := fun t ↦ (hw t).differentiableAt
  have hderiv_eq : deriv w = fun t ↦ A t *ᵥ w t := funext fun t ↦ (hw t).deriv
  have hboot : ∀ k ≤ m, ContDiff ℝ ((k + 1 : ℕ)) w := by
    intro k hk; induction k with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, contDiff_one_iff_deriv]
      refine ⟨hdiff, hderiv_eq ▸ continuous_pi fun a ↦ ?_⟩
      have hc0 : ContDiff ℝ 0 (fun t ↦ ∑ b : α, A t a b * w t b) :=
        ContDiff.sum fun b _ ↦
          (((realMatrixEntryCLM α a b).contDiff.comp (hA.of_le (Nat.cast_le.mpr (by omega)))).mul
            ((vecCoordCLM α b).contDiff.comp (contDiff_zero.mpr hdiff.continuous)))
      exact hc0.continuous
    | succ k ih =>
      have ihk := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv_eq, contDiff_pi]; intro a
      exact ContDiff.sum fun b _ ↦
        (((realMatrixEntryCLM α a b).contDiff.comp (hA.of_le (Nat.cast_le.mpr (by omega)))).mul
          ((vecCoordCLM α b).contDiff.comp ihk))
  exact hboot m le_rfl
/-- **Generalized Leibniz ODE Jet Recursion**: if `A ∈ C^m` and `dw/dt = A(t) w(t)`, then
`w^{(j+1)}(t) = ∑_{i=0}^j \binom{j}{i} A^{(j-i)}(t) w^{(i)}(t)` for all `j ≤ m`. -/
theorem iteratedDeriv_succ_of_isRealLinearODE {α : Type*} [Fintype α] {m : ℕ}
    {A : ℝ → Matrix α α ℝ} {w : ℝ → (α → ℝ)} (hA : ContDiff ℝ (m : ℕ) A)
    (hw : IsRealLinearODE A w) {j : ℕ} (hj : j ≤ m) (t : ℝ) :
    iteratedDeriv (j + 1) w t = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) • (iteratedDeriv (j - i) A t *ᵥ iteratedDeriv i w t) := by
  have hwc1 : ContDiff ℝ ((m + 1 : ℕ)) w := contDiff_of_isRealLinearODE hA hw
  have hwc : ContDiff ℝ (m : ℕ) w := hwc1.of_le (Nat.cast_le.mpr (Nat.le_succ m))
  have hderiv_eq : deriv w = fun s ↦ A s *ᵥ w s := funext fun s ↦ (hw s).deriv
  have hdw_c : ContDiff ℝ (m : ℕ) (deriv w) := by
    have h := hwc1; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h; exact h.2.2
  ext a
  have hproj := (iteratedDeriv_clm_comp (vecCoordCLM α a) hdw_c hj t).symm
  change (iteratedDeriv j (deriv w) t) a = iteratedDeriv j (fun u ↦ deriv w u a) t at hproj
  rw [iteratedDeriv_succ', hproj, hderiv_eq]
  change iteratedDeriv j (fun u ↦ ∑ b : α, A u a b * w u b) t = _
  have hcA : ∀ b : α, ContDiffAt ℝ (j : ℕ) (fun u ↦ A u a b) t := fun b ↦
    ((realMatrixEntryCLM α a b).contDiff.comp (hA.of_le (Nat.cast_le.mpr hj))).contDiffAt
  have hcw : ∀ b : α, ContDiffAt ℝ (j : ℕ) (fun u ↦ w u b) t := fun b ↦
    ((vecCoordCLM α b).contDiff.comp (hwc.of_le (Nat.cast_le.mpr hj))).contDiffAt
  rw [iteratedDeriv_fun_sum (fun b _ ↦ (hcA b).mul (hcw b))]
  have hleib : ∀ b : α, iteratedDeriv j (fun u ↦ A u a b * w u b) t =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ((iteratedDeriv (j - i) A t) a b * (iteratedDeriv i w t) b) := fun b ↦ by
    change iteratedDeriv j ((fun u ↦ A u a b) * (fun u ↦ w u b)) t = _
    rw [iteratedDeriv_mul (hcA b) (hcw b), ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpA := iteratedDeriv_clm_comp (realMatrixEntryCLM α a b) hA (by omega : j - i ≤ m) t
    have hpw := iteratedDeriv_clm_comp (vecCoordCLM α b) hwc (by omega : i ≤ m) t
    change iteratedDeriv (j - i) (fun u ↦ A u a b) t = (iteratedDeriv (j - i) A t) a b at hpA
    change iteratedDeriv i (fun u ↦ w u b) t = (iteratedDeriv i w t) b at hpw
    rw [Nat.choose_symm hij, Nat.sub_sub_self hij, hpA, hpw, mul_assoc]
  simp_rw [hleib]
  rw [Finset.sum_comm]; simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, Finset.mul_sum]
/-- Closed linear operator representation `w^{(j)}(t) = D_{t,j} w(t)` for all `j ≤ m + 1`. -/
theorem iteratedDeriv_eq_derivMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {A : ℝ → Matrix α α ℝ} {w : ℝ → (α → ℝ)} (hA : ContDiff ℝ (m : ℕ) A)
    (hw : IsRealLinearODE A w) {j : ℕ} (hj : j ≤ m + 1) (t : ℝ) :
    iteratedDeriv j w t = derivMatrix (fun k ↦ iteratedDeriv k A t) j *ᵥ w t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [iteratedDeriv_succ_of_isRealLinearODE hA hw (by omega : j ≤ m) t, derivMatrix_succ,
        Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega) (by omega), Matrix.smul_mulVec, Matrix.mulVec_mulVec]
end SmoothJet
/-- Implicit left Hermite Runge–Kutta timestepping operator `L_{n+1,q}`. -/
def hermiteLeftOp {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) : Matrix α α ℝ :=
  -∑ j ∈ Finset.Icc 1 q,
    ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_deriv j
/-- Definitional expansion of `hermiteLeftOp`. -/
theorem hermiteLeftOp_def {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) :
    hermiteLeftOp p q Δt A_deriv = -∑ j ∈ Finset.Icc 1 q,
      ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_deriv j := by rfl
/-- Explicit right Hermite Runge–Kutta timestepping operator `R_{n,p}`. -/
def hermiteRightOp {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) : Matrix α α ℝ :=
  ∑ j ∈ Finset.Icc 1 p,
    ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_deriv j
/-- Definitional expansion of `hermiteRightOp`. -/
theorem hermiteRightOp_def {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) :
    hermiteRightOp p q Δt A_deriv = ∑ j ∈ Finset.Icc 1 p,
      ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_deriv j := by rfl
/-- Transpose formula for `hermiteLeftOp`. -/
theorem hermiteLeftOp_transpose {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) :
    (hermiteLeftOp p q Δt A_deriv)ᵀ = -∑ j ∈ Finset.Icc 1 q,
      ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) • (derivMatrix A_deriv j)ᵀ := by
  rw [hermiteLeftOp_def, Matrix.transpose_neg, Matrix.transpose_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Matrix.transpose_smul _ _)
/-- Transpose formula for `hermiteRightOp`. -/
theorem hermiteRightOp_transpose {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_deriv : ℕ → Matrix α α ℝ) :
    (hermiteRightOp p q Δt A_deriv)ᵀ = ∑ j ∈ Finset.Icc 1 p,
      ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • (derivMatrix A_deriv j)ᵀ := by
  rw [hermiteRightOp_def, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.transpose_smul _ _
private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (n + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 n, f j := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  refine Finset.sum_nbij (· + 1) (fun j hj ↦ ?_) (fun a _ b _ h ↦ by dsimp at h; omega)
    (fun j hj ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_Icc]; have := Finset.mem_range.mp hj; omega
  · rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
/-- Identity `I - L_{n+1,q} = ∑_{j=0}^q (-1)^j (c_j^{qp} / j!) Δt^j D_{n+1,j}` expanding the
implicit Hermite step matrix. -/
theorem one_sub_hermiteLeftOp_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_next : ℕ → Matrix α α ℝ) :
    1 - hermiteLeftOp p q Δt A_next = ∑ j ∈ Finset.range (q + 1),
      ((-1 : ℝ) ^ j * (hermiteCoeff q p j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_next j := by
  rw [hermiteLeftOp_def, sub_neg_eq_add, sum_range_succ_eq_zero_add_Icc]; simp
/-- Identity `I + R_{n,p} = ∑_{j=0}^p (c_j^{pq} / j!) Δt^j D_{n,j}` expanding the explicit
Hermite step matrix. -/
theorem one_add_hermiteRightOp_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) (Δt : ℝ)
    (A_curr : ℕ → Matrix α α ℝ) :
    1 + hermiteRightOp p q Δt A_curr = ∑ j ∈ Finset.range (p + 1),
      ((hermiteCoeff p q j / (j ! : ℝ)) * Δt ^ j) • derivMatrix A_curr j := by
  rw [hermiteRightOp_def, sum_range_succ_eq_zero_add_Icc]; simp
/-- Equivalence of the vector form `w_{n+1} - L_{n+1,q} w_{n+1} = w_n + R_{n,p} w_n` and
`(I - L_{n+1,q}) w_{n+1} = (I + R_{n,p}) w_n`. -/
theorem hermite_timestep_iff_one_sub_mulVec {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ)
    (Δt : ℝ) (A_curr A_next : ℕ → Matrix α α ℝ) (w_curr w_next : α → ℝ) :
    w_next - hermiteLeftOp p q Δt A_next *ᵥ w_next =
        w_curr + hermiteRightOp p q Δt A_curr *ᵥ w_curr ↔
      (1 - hermiteLeftOp p q Δt A_next) *ᵥ w_next =
        (1 + hermiteRightOp p q Δt A_curr) *ᵥ w_curr := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
/-- Matrix-free scaled state derivative sequence `w_n^{(j)} / j!` defined recursively from `w`. -/
def scaledStateDeriv {α : Type*} [Fintype α] (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) :
    ℕ → (α → ℝ)
  | 0 => w
  | j + 1 => ((j + 1 : ℝ)⁻¹) • (Finset.range (j + 1)).attach.sum fun i ↦
      (((j - i.1)! : ℝ)⁻¹) • (A_deriv (j - i.1) *ᵥ scaledStateDeriv A_deriv w i.1)
decreasing_by have := Finset.mem_range.mp i.2; omega
@[simp, grind =] theorem scaledStateDeriv_zero {α : Type*} [Fintype α]
    (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) : scaledStateDeriv A_deriv w 0 = w := by
  simp [scaledStateDeriv]
@[simp, grind =] theorem scaledStateDeriv_succ {α : Type*} [Fintype α]
    (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) (j : ℕ) :
    scaledStateDeriv A_deriv w (j + 1) = ((j + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (j + 1),
      (((j - i)! : ℝ)⁻¹) • (A_deriv (j - i) *ᵥ scaledStateDeriv A_deriv w i) := by
  conv_lhs => rw [scaledStateDeriv]
  congr 1; exact Finset.sum_attach (Finset.range (j + 1))
    fun i ↦ (((j - i)! : ℝ)⁻¹) • (A_deriv (j - i) *ᵥ scaledStateDeriv A_deriv w i)
/-- Exact agreement `scaledStateDeriv A_deriv w j = (j!)⁻¹ • (D_{n,j} w)` between the matrix-free
scaled recursion and `derivMatrix`. -/
theorem scaledStateDeriv_eq_inv_factorial_smul_derivMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) (j : ℕ) :
    scaledStateDeriv A_deriv w j = ((j ! : ℝ)⁻¹) • (derivMatrix A_deriv j *ᵥ w) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _ | j
    · simp
    · rw [scaledStateDeriv_succ, derivMatrix_succ, Matrix.sum_mulVec, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega), Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, smul_smul,
        smul_smul, smul_smul]
      congr 1
      have hch : (j.choose i : ℝ) * (i ! : ℝ) * ((j - i)! : ℝ) = (j ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
      have hf1 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((j - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((j + 1 : ℝ)) ≠ 0 := by positivity
      have hf4 : ((j ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.factorial_succ]; push_cast; field_simp [hf1, hf2, hf3, hf4]; linarith
/-- Matrix-free scaled-derivative evaluation of `-L_{n,q} w`. -/
theorem sum_alg1_left_eq_neg_hermiteLeftOp {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ)
    (Δt : ℝ) (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) :
    ∑ j ∈ Finset.Icc 1 q,
        ((-1 : ℝ) ^ j * hermiteCoeff q p j * Δt ^ j) • scaledStateDeriv A_deriv w j =
      -(hermiteLeftOp p q Δt A_deriv *ᵥ w) := by
  rw [hermiteLeftOp_def, Matrix.neg_mulVec, neg_neg, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledStateDeriv_eq_inv_factorial_smul_derivMatrix, Matrix.smul_mulVec, smul_smul]
  congr 1; rw [div_eq_mul_inv]; ring
/-- Matrix-free scaled-derivative evaluation of `R_{n,p} w`. -/
theorem sum_alg1_right_eq_hermiteRightOp {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ)
    (Δt : ℝ) (A_deriv : ℕ → Matrix α α ℝ) (w : α → ℝ) :
    ∑ j ∈ Finset.Icc 1 p, (hermiteCoeff p q j * Δt ^ j) • scaledStateDeriv A_deriv w j =
      hermiteRightOp p q Δt A_deriv *ᵥ w := by
  rw [hermiteRightOp_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledStateDeriv_eq_inv_factorial_smul_derivMatrix, Matrix.smul_mulVec, smul_smul]
  congr 1; rw [div_eq_mul_inv]; ring
/-- Quadratic matrix-vector multiplication count `∑_{j=1}^q j = q(q + 1)/2` for forward
scaled-derivative evaluation. -/
theorem sum_matvec_count_Icc (q : ℕ) : ∑ j ∈ Finset.Icc 1 q, j = q * (q + 1) / 2 := by
  have h2 : ∀ n : ℕ, 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]; ring
  rw [← h2 q, Nat.mul_div_cancel_left _ two_pos]
/-- Jet sequence `(A_d, 0, 0, ...)` of a time-independent drift generator `A_d`. -/
def constMatrixDeriv {α R : Type*} [Zero R] (A_d : Matrix α α R) : ℕ → Matrix α α R
  | 0 => A_d
  | _ + 1 => 0
@[simp, grind =] theorem constMatrixDeriv_zero {α R : Type*} [Zero R] (A_d : Matrix α α R) :
    constMatrixDeriv A_d 0 = A_d := by rfl
@[simp, grind =] theorem constMatrixDeriv_succ {α R : Type*} [Zero R] (A_d : Matrix α α R) (k : ℕ) :
    constMatrixDeriv A_d (k + 1) = 0 := by rfl
/-- For a time-independent matrix `A_d`, `derivMatrix (constMatrixDeriv A_d) j = A_d ^ j`. -/
@[simp, grind =] theorem derivMatrix_constMatrixDeriv {α R : Type*} [Fintype α] [DecidableEq α]
    [Semiring R] (A_d : Matrix α α R) (j : ℕ) :
    derivMatrix (constMatrixDeriv A_d) j = A_d ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [derivMatrix_succ, Finset.sum_eq_single j]
    · rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_smul, constMatrixDeriv_zero, ih,
        pow_succ']
    · intro i hi hij
      have hlt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hij
      obtain ⟨k, hk⟩ : ∃ k, j - i = k + 1 := ⟨j - i - 1, by omega⟩
      rw [hk, constMatrixDeriv_succ, zero_mul, smul_zero]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self j))
/-- Explicit `O(|ι|)` 4-diagonal-block inverse of the drift preconditioner `I - \tilde{L}_{n+1,p}`
for a real diagonal drift Hamiltonian `H_d = diag(d)`. -/
def diagDriftPreconditionerInv {ι : Type*} [DecidableEq ι] (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  let invD : ι → ℂ := fun i ↦ ((hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i))⁻¹
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ (invD i).re) (-Matrix.diagonal fun i ↦ (invD i).im)
    (Matrix.diagonal fun i ↦ (invD i).im) (Matrix.diagonal fun i ↦ (invD i).re)
/-- Definitional expansion of `diagDriftPreconditionerInv`. -/
theorem diagDriftPreconditionerInv_def {ι : Type*} [DecidableEq ι] (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    diagDriftPreconditionerInv p Δt d =
      let invD : ι → ℂ := fun i ↦ ((hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i))⁻¹
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ (invD i).re)
        (-Matrix.diagonal fun i ↦ (invD i).im)
        (Matrix.diagonal fun i ↦ (invD i).im) (Matrix.diagonal fun i ↦ (invD i).re) := by rfl
private lemma diagDriftPreconditioner_eq_realBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    1 - hermiteLeftOp p p Δt
        (constMatrixDeriv (realSchrodingerMatrix (Matrix.diagonal fun i ↦ (d i : ℂ)))) =
      realBlockOfComplex (Matrix.diagonal fun i ↦
        (hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i)) ∧
      diagDriftPreconditionerInv p Δt d =
        realBlockOfComplex (Matrix.diagonal fun i ↦
          ((hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i))⁻¹) := by
  have hsum_block : ∀ (m : ℕ) (f : ℕ → Matrix ι ι ℂ),
      realBlockOfComplex (∑ j ∈ Finset.range m, f j) =
        ∑ j ∈ Finset.range m, realBlockOfComplex (f j) := by
    intro m f; induction m with
    | zero => ext (i | i) (k | k) <;> simp [realBlockOfComplex]
    | succ m ih => rw [Finset.sum_range_succ, realBlockOfComplex_add, ih, Finset.sum_range_succ]
  refine ⟨?_, ?_⟩
  · rw [one_sub_hermiteLeftOp_eq_sum]
    have hlhs : ∑ j ∈ Finset.range (p + 1),
          ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) •
            derivMatrix (constMatrixDeriv
              (realSchrodingerMatrix (Matrix.diagonal fun i ↦ (d i : ℂ)))) j =
        ∑ j ∈ Finset.range (p + 1), realBlockOfComplex
          ((((-1 : ℂ) ^ j * ((hermiteCoeff p p j / (j ! : ℝ) : ℝ) : ℂ) *
            (-Complex.I * Δt) ^ j)) • (Matrix.diagonal fun i ↦ (d i : ℂ) ^ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [derivMatrix_constMatrixDeriv, realSchrodingerMatrix_pow_eq_realBlockOfComplex,
        Matrix.diagonal_pow, ← realBlockOfComplex_smul]
      congr 1; ext i k
      by_cases hik : i = k <;> simp [Complex.real_smul, hik]; ring
    rw [hlhs, ← hsum_block]; congr 1; ext i k
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
        (hermiteStabilityDenom p p).eval_eq_sum_range, natDegree_hermiteStabilityDenom]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_hermiteStabilityDenom]; ring
    · simp [Matrix.sum_apply, hik]
  · ext (i | i) (k | k) <;> by_cases hik : i = k <;>
      simp [diagDriftPreconditionerInv, realBlockOfComplex, hik]
/-- Right-inverse identity `(I - \tilde{L}_{n+1,p}) * diagDriftPreconditionerInv = I`. -/
@[simp] theorem mul_diagDriftPreconditionerInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    (1 - hermiteLeftOp p p Δt
      (constMatrixDeriv (realSchrodingerMatrix (Matrix.diagonal fun i ↦ (d i : ℂ))))) *
      diagDriftPreconditionerInv p Δt d = 1 := by
  obtain ⟨h1, h2⟩ := diagDriftPreconditioner_eq_realBlock p Δt d
  rw [h1, h2, ← realBlockOfComplex_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun i ↦
      (hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i) *
        ((hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i))⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (hermiteStabilityDenom_eval_ne_zero_of_re_le_zero (by simp))
  rw [hdiag, realBlockOfComplex_one]
/-- Left-inverse identity `diagDriftPreconditionerInv * (I - \tilde{L}_{n+1,p}) = I`. -/
@[simp] theorem diagDriftPreconditionerInv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    diagDriftPreconditionerInv p Δt d *
      (1 - hermiteLeftOp p p Δt
        (constMatrixDeriv (realSchrodingerMatrix (Matrix.diagonal fun i ↦ (d i : ℂ))))) = 1 := by
  obtain ⟨h1, h2⟩ := diagDriftPreconditioner_eq_realBlock p Δt d
  rw [h1, h2, ← realBlockOfComplex_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun i ↦
      ((hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i))⁻¹ *
        (hermiteStabilityDenom p p).eval (-Complex.I * Δt * d i)) = 1 := by
    rw [← Matrix.diagonal_one]; congr 1; ext i
    exact inv_mul_cancel₀ (hermiteStabilityDenom_eval_ne_zero_of_re_le_zero (by simp))
  rw [hdiag, realBlockOfComplex_one]
/-- Unconditional invertibility of the diagonal drift preconditioner `I - \tilde{L}_{n+1,p}`. -/
theorem isUnit_one_sub_hermiteLeftOp_diagonal_drift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (Δt : ℝ) (d : ι → ℝ) :
    IsUnit (1 - hermiteLeftOp p p Δt
      (constMatrixDeriv (realSchrodingerMatrix (Matrix.diagonal fun i ↦ (d i : ℂ))))) :=
  ⟨⟨_, diagDriftPreconditionerInv p Δt d, mul_diagDriftPreconditionerInv p Δt d,
    diagDriftPreconditionerInv_mul p Δt d⟩, rfl⟩
private lemma mulVec_eq_zero_of_skewHermitian_sub_smul {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : Bᴴ = -B) {r : ℂ} (hr : r.re ≠ 0) {v : α → ℂ}
    (hv : (B - r • 1) *ᵥ v = 0) : v = 0 := by
  have hBv : B *ᵥ v = r • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv; exact hv
  have hre_zero : (star v ⬝ᵥ (B *ᵥ v)).re = 0 := by
    have hconj : star (star v ⬝ᵥ (B *ᵥ v)) = -(star v ⬝ᵥ (B *ᵥ v)) := by
      have h1 : star (star v ⬝ᵥ (B *ᵥ v)) =
          ∑ a : α, ∑ b : α, v a * (star (B a b) * star (v b)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
          star_star, mul_comm, mul_left_comm, mul_assoc]
      have h2 : star v ⬝ᵥ (B *ᵥ v) = ∑ b : α, ∑ a : α, star (v b) * (B b a * v a) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [h1, h2, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hab : star (B a b) = -B b a := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB b) a
      rw [hab]; ring
    have := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
  have hre_eig : (star v ⬝ᵥ (B *ᵥ v)).re = r.re * ∑ a : α, Complex.normSq (v a) := by
    rw [hBv]
    have hsum : star v ⬝ᵥ (r • v) = r * ((∑ a : α, Complex.normSq (v a) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (v a)) r, mul_assoc,
        Complex.normSq_eq_conj_mul_self]
    rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_zero] at hre_eig
  have hsq_zero : ∑ a : α, Complex.normSq (v a) = 0 :=
    (mul_eq_zero.mp hre_eig.symm).resolve_left hr
  ext a
  exact Complex.normSq_eq_zero.mp (le_antisymm
    (Finset.single_le_sum (fun b _ ↦ Complex.normSq_nonneg (v b)) (Finset.mem_univ a) |>.trans_eq
      hsq_zero)
    (Complex.normSq_nonneg _))
private lemma aeval_skewHermitian_injective {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : Bᴴ = -B) :
    ∀ (d : ℕ) (P : ℂ[X]), P.natDegree = d → P ≠ 0 →
      (∀ z : ℂ, P.eval z = 0 → z.re ≠ 0) →
      ∀ v : α → ℂ, (Polynomial.aeval B P) *ᵥ v = 0 → v = 0 := by
  intro d; induction d with
  | zero =>
    intro P hdeg hP0 _ v hv
    have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP0
      ((Polynomial.eq_C_of_natDegree_eq_zero hdeg).trans (by simp [h0]))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    ext a; exact (mul_eq_zero.mp (congr_fun hv a)).resolve_left hc0
  | succ d ih =>
    intro P hdeg _ hroots v hv
    have hdeg_pos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hdeg), hdeg]
      exact_mod_cast Nat.succ_pos d
    obtain ⟨r, hr⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hPQ; simp [hPQ] at hdeg
    have hQ_deg : Q.natDegree = d := by
      rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0,
        Polynomial.natDegree_X_sub_C] at hdeg; omega
    have hQ_roots : ∀ z : ℂ, Q.eval z = 0 → z.re ≠ 0 := fun z hz ↦
      hroots z (by rw [hPQ, Polynomial.eval_mul, hz, mul_zero])
    rw [hPQ, map_mul, ← Matrix.mulVec_mulVec, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hv
    exact ih Q hQ_deg hQ0 hQ_roots v
      (mulVec_eq_zero_of_skewHermitian_sub_smul hB (hroots r hr) hv)
/-- Unconditional invertibility of `I - L_{n+1,p}` for **any** skew-symmetric constant matrix
`A_d : Matrix α α ℝ` (`A_dᵀ = -A_d`). -/
theorem isUnit_one_sub_hermiteLeftOp_of_skewSymm {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ) (Δt : ℝ) {A_d : Matrix α α ℝ} (hA : A_dᵀ = -A_d) :
    IsUnit (1 - hermiteLeftOp p p Δt (constMatrixDeriv A_d)) := by
  set M := 1 - hermiteLeftOp p p Δt (constMatrixDeriv A_d)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let B : Matrix α α ℂ := (Δt • A_d).map Complex.ofRealHom
  have hB : Bᴴ = -B := by
    ext a b
    have hab : A_d b a = -A_d a b := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA a) b
    simp [B, Matrix.conjTranspose_apply, hab]
  have hMc : M.map Complex.ofRealHom = Polynomial.aeval B (hermiteStabilityDenom p p) := by
    have hM_sum : M = ∑ j ∈ Finset.range (p + 1),
        ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) • A_d ^ j := by
      dsimp [M]; rw [one_sub_hermiteLeftOp_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [derivMatrix_constMatrixDeriv]
    conv_rhs => rw [Polynomial.aeval_eq_sum_range, natDegree_hermiteStabilityDenom]
    rw [hM_sum]; ext a b
    simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.sum_apply, Complex.ofReal_sum,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (B ^ j) a b = ((Δt ^ j : ℝ) : ℂ) * (((A_d ^ j) a b : ℝ) : ℂ) := by
      have hB_eq : B = (Δt : ℂ) • A_d.map Complex.ofRealHom := by ext; simp [B]
      rw [hB_eq, smul_pow, ← Matrix.map_pow]; simp [Matrix.smul_apply]
    rw [coeff_hermiteStabilityDenom, hpow]; push_cast; ring
  let vc : α → ℂ := fun a ↦ (v a : ℂ)
  have hvc0 : (Polynomial.aeval B (hermiteStabilityDenom p p)) *ᵥ vc = 0 := by
    rw [← hMc]; ext a
    have ha : ∑ i : α, M a i * v i = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv0 a
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe, vc,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, ha, Complex.ofReal_zero, Pi.zero_apply]
  have hvc_zero := aeval_skewHermitian_injective hB p (hermiteStabilityDenom p p)
    (natDegree_hermiteStabilityDenom p p) (hermiteStabilityDenom_ne_zero p p)
    (fun z hz hre0 ↦ hermiteStabilityDenom_eval_ne_zero_of_re_le_zero hre0.le hz) vc hvc0
  exact hv_ne (funext fun a ↦ Complex.ofReal_injective (congr_fun hvc_zero a))
/-- Unconditional invertibility of `I - \tilde{L}_{n+1,p}` for **any** Hermitian drift Hamiltonian
`H_d : Matrix ι ι ℂ`. -/
theorem isUnit_one_sub_hermiteLeftOp_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (Δt : ℝ) {H_d : Matrix ι ι ℂ} (hH : H_d.IsHermitian) :
    IsUnit (1 - hermiteLeftOp p p Δt (constMatrixDeriv (realSchrodingerMatrix H_d))) :=
  isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt
    ((realSchrodingerMatrix_transpose_eq_neg_iff H_d).mpr hH)
/-- Exact discrete Euclidean norm conservation in a single diagonal `(p, p)` Hermite Runge–Kutta
step for any constant skew-symmetric generator `A_d` (`A_dᵀ = -A_d`). -/
theorem sum_sq_eq_of_const_hermite_step_skewSymm {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ) (Δt : ℝ) {A_d : Matrix α α ℝ} (hA : A_dᵀ = -A_d) {w_curr w_next : α → ℝ}
    (hstep : (1 - hermiteLeftOp p p Δt (constMatrixDeriv A_d)) *ᵥ w_next =
      (1 + hermiteRightOp p p Δt (constMatrixDeriv A_d)) *ᵥ w_curr) :
    ∑ a : α, (w_next a) ^ 2 = ∑ a : α, (w_curr a) ^ 2 := by
  set D := 1 - hermiteLeftOp p p Δt (constMatrixDeriv A_d)
  set N := 1 + hermiteRightOp p p Δt (constMatrixDeriv A_d)
  have hD_sum : D = ∑ j ∈ Finset.range (p + 1),
      ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) • A_d ^ j := by
    dsimp [D]; rw [one_sub_hermiteLeftOp_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [derivMatrix_constMatrixDeriv]
  have hN_sum : N = ∑ j ∈ Finset.range (p + 1),
      ((hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) • A_d ^ j := by
    dsimp [N]; rw [one_add_hermiteRightOp_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [derivMatrix_constMatrixDeriv]
  have hDT : Dᵀ = N := by
    have hpowT : ∀ j : ℕ, (A_d ^ j)ᵀ = (-1 : ℝ) ^ j • A_d ^ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, Matrix.transpose_mul, ihk, hA, show (-A_d) = (-1 : ℝ) • A_d by simp,
          smul_mul_smul_comm, ← pow_succ', ← pow_succ', pow_succ A_d k]
    rw [hD_sum, hN_sum, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, hpowT j, smul_smul]; congr 1
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((-1 : ℝ) ^ j * (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) * (-1 : ℝ) ^ j
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j) := by ring
      _ = (hermiteCoeff p p j / (j ! : ℝ)) * Δt ^ j := by rw [hsq, one_mul]
  have hcomm : D * N = N * D := by
    rw [hD_sum, hN_sum]
    exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      ((Commute.pow_pow_self A_d i j).smul_left _).smul_right _
  obtain ⟨u, hu⟩ := isUnit_one_sub_hermiteLeftOp_of_skewSymm p Δt hA
  change (u : Matrix α α ℝ) = D at hu
  let y : α → ℝ := (↑u⁻¹ : Matrix α α ℝ) *ᵥ w_curr
  have hDy : D *ᵥ y = w_curr := by
    dsimp [y]; rw [← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hD_wnext : D *ᵥ w_next = D *ᵥ (Dᵀ *ᵥ y) := by
    calc D *ᵥ w_next = N *ᵥ w_curr := hstep
      _ = N *ᵥ (D *ᵥ y) := by rw [hDy]
      _ = (D * N) *ᵥ y := by rw [Matrix.mulVec_mulVec, hcomm]
      _ = D *ᵥ (Dᵀ *ᵥ y) := by rw [← hDT, ← Matrix.mulVec_mulVec]
  have hwnext : w_next = Dᵀ *ᵥ y := by
    calc w_next = (↑u⁻¹ * (u : Matrix α α ℝ)) *ᵥ w_next := by rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (↑u⁻¹ : Matrix α α ℝ) *ᵥ (D *ᵥ w_next) := by rw [hu, Matrix.mulVec_mulVec]
      _ = (↑u⁻¹ : Matrix α α ℝ) *ᵥ (D *ᵥ (Dᵀ *ᵥ y)) := by rw [hD_wnext]
      _ = ((↑u⁻¹ * (u : Matrix α α ℝ)) * Dᵀ) *ᵥ y := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hu]
      _ = Dᵀ *ᵥ y := by rw [Units.inv_mul, Matrix.one_mul]
  have hdot : ∀ v : α → ℝ, ∑ a : α, (v a) ^ 2 = v ⬝ᵥ v := fun v ↦ by
    simp only [dotProduct, sq]
  rw [hdot, hdot, hwnext, ← hDy]
  calc (Dᵀ *ᵥ y) ⬝ᵥ (Dᵀ *ᵥ y) = (Dᵀ *ᵥ y) ᵥ* Dᵀ ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
    _ = (D *ᵥ (Dᵀ *ᵥ y)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = ((Dᵀ * D) *ᵥ y) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec, hDT, hcomm, ← hDT]
    _ = (Dᵀ *ᵥ (D *ᵥ y)) ⬝ᵥ y := by rw [← Matrix.mulVec_mulVec]
    _ = ((D *ᵥ y) ᵥ* D) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = (D *ᵥ y) ⬝ᵥ (D *ᵥ y) := (Matrix.dotProduct_mulVec _ _ _).symm
end JetAndPreconditioner

end Papers.arxiv_2505_09857
