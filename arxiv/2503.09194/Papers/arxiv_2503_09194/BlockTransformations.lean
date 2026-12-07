module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2503_09194.ImplicitExplicitSEM

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Block Congruence Transformations and Similarity Equivariance

This module formalizes Appendix D.1 of Xudong Sun, Alex Markham, Pratik Misra, and Carsten Marr,
*"Addressing pitfalls in implicit unobserved confounding synthesis using explicit block
hierarchical ancestral sampling"* (`arXiv:2503.09194v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09194.congruentTransformTopLeft`,
  `Papers.arxiv_2503_09194.congruentTransformTopLeft_eq_iff`,
  `Papers.arxiv_2503_09194.congruentTransformTopLeft_upperTriangular`:
  algebraic invariance characterization $[Q^T \Sigma' Q]_{11} = \Sigma_{11}$ and block
  upper-triangular solutions.
* `Papers.arxiv_2503_09194.schurComplement`,
  `Papers.arxiv_2503_09194.schurCongruenceQ`,
  `Papers.arxiv_2503_09194.schurCongruenceQInv`,
  `Papers.arxiv_2503_09194.schurComplement_congruence_transform`,
  `Papers.arxiv_2503_09194.schurCongruenceQ_congruence_toBlocks₂₂`,
  `Papers.arxiv_2503_09194.schurComplement_inv_congruence`:
  Schur complement block diagonalization built on `Matrix.genSchurComplement₁₁` and
  `Matrix.blockUpperShear` / `Matrix.blockLowerShear`, plus the precision-matrix congruence
  remark $(\Sigma'')^{-1} = Q (\Sigma')^{-1} Q^T$.
* `Papers.arxiv_2503_09194.multivariateGaussian_map_toEuclideanCLM`,
  `Papers.arxiv_2503_09194.multivariateGaussian_upperTriangular_preserves_obsMarginal`,
  `Papers.arxiv_2503_09194.multivariateGaussian_schurTransform_preserves_obsMarginal`:
  pushforward of `ProbabilityTheory.multivariateGaussian` by block linear transformations
  preserving the observable Gaussian marginal distribution and zeroing observable-latent
  cross-covariance under the Schur transform $(Q^{-1})^T$.
* `Papers.arxiv_2503_09194.transformedAdjW₁`, `Papers.arxiv_2503_09194.transformedAdjW₁_def`,
  `Papers.arxiv_2503_09194.transformedAdjW₂`, `Papers.arxiv_2503_09194.transformedAdjW₂_def`,
  `Papers.arxiv_2503_09194.transformedAdjW₁_eq_mul`,
  `Papers.arxiv_2503_09194.transformedAdjW₂_eq_mul`,
  `Papers.arxiv_2503_09194.trueSimilarAdjW₁_eq`, `Papers.arxiv_2503_09194.trueSimilarAdjW₂_eq`,
  `Papers.arxiv_2503_09194.trueSimilarAdjW₁_sem_iff`,
  `Papers.arxiv_2503_09194.trueSimilarAdjW₂_sem_iff`,
  `Papers.arxiv_2503_09194.trueSimilarAdjW₁_obsCov_eq`,
  `Papers.arxiv_2503_09194.trueSimilarAdjW₂_obsCov_eq`,
  `Papers.arxiv_2503_09194.thm_w_transform_counterexample`:
  block adjacency similarity transformations, exact transpose-corrected similarity formulas, SEM
  equivalences, observable covariance invariance, and a 2-observable / 1-confounder counterexample
  satisfying `IsConfounderLoading` and the Theorem 1 covariance equations refuting the paper's
  literal `transformedAdjW₁` and `transformedAdjW₂`.
* `Papers.arxiv_2503_09194.congruent_diagonal_offDiag_zero_iff`,
  `Papers.arxiv_2503_09194.congruent_diagonal_isDiag_iff`,
  `Papers.arxiv_2503_09194.congruent_diagonal_isDiag_iff_left_scaled_orthogonal_columns`,
  `Papers.arxiv_2503_09194.congruent_diagonal_eq_diagonal_of_left_scaled_orthogonal`,
  `Papers.arxiv_2503_09194.congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal`,
  `Papers.arxiv_2503_09194.coro9_right_scaled_orthogonal_counterexample`,
  `Papers.arxiv_2503_09194.orthogonal_shift_Q21_solution`,
  `Papers.arxiv_2503_09194.congruentTransformTopLeft_orthogonal_shift`,
  `Papers.arxiv_2503_09194.ExistsGeneralDiagonalNoiseSimilarTransform`:
  diagonal noise covariance preservation, exact necessary-and-sufficient characterizations for
  Corollary 9 with `Fin 2` counterexamples to the literal right-scaled orthogonality condition,
  orthogonal-shift solutions $Q_{21} = (S - I)\Sigma_{21}$, and Conjecture 1 as a proposition.

## Source correspondence

* Appendix D.1 (`subsec_connect_explicit2implicit.tex`,
  `prop_alg_eq_invariance_sigma_transform.tex`, `thm_w_transform.tex`):
  `congruentTransformTopLeft_eq_iff`, `congruentTransformTopLeft_upperTriangular`,
  `schurComplement_congruence_transform`, `schurCongruenceQ_congruence_toBlocks₂₂`,
  `schurComplement_inv_congruence`, `multivariateGaussian_upperTriangular_preserves_obsMarginal`,
  `multivariateGaussian_schurTransform_preserves_obsMarginal`, `transformedAdjW₁_eq_mul`,
  `transformedAdjW₂_eq_mul`, `trueSimilarAdjW₁_eq`, `trueSimilarAdjW₂_eq`,
  `trueSimilarAdjW₁_sem_iff`, `trueSimilarAdjW₂_sem_iff`, `trueSimilarAdjW₁_obsCov_eq`,
  `trueSimilarAdjW₂_obsCov_eq`, `thm_w_transform_counterexample`,
  `congruent_diagonal_isDiag_iff`,
  `congruent_diagonal_isDiag_iff_left_scaled_orthogonal_columns`,
  `congruent_diagonal_eq_diagonal_of_left_scaled_orthogonal`,
  `congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal`,
  `coro9_right_scaled_orthogonal_counterexample`, `completion_of_squares_Q21`,
  `orthogonal_shift_Q21_solution`, `congruentTransformTopLeft_orthogonal_shift`,
  `ExistsGeneralDiagonalNoiseSimilarTransform`.

## Formalization Notes

1. **Inverse transpose factor in similarity transforms
   (`subsec_connect_explicit2implicit.tex:199`)**:
   In Appendix D.1 of `arXiv:2503.09194v2`, lines 199, 251, and 296 write $Q^{-1}$ in place of
   $(Q^T)^{-1} = (Q^{-1})^T$. We formalize both the literal block products
   (`transformedAdjW₁_eq_mul`, `transformedAdjW₂_eq_mul`), the transpose-corrected similarity
   transforms $Q^T W' (Q^{-1})^T$ and $(Q^{-1})^T W' Q^T$ (`trueSimilarAdjW₁_eq`,
   `trueSimilarAdjW₂_eq`, `trueSimilarAdjW₁_sem_iff`, `trueSimilarAdjW₂_sem_iff`,
   `trueSimilarAdjW₁_obsCov_eq`, `trueSimilarAdjW₂_obsCov_eq`), and an explicit counterexample
   (`thm_w_transform_counterexample`).
2. **Left vs. right scaling and column norms in Corollary 9
   (`subsec_connect_explicit2implicit.tex:324--349`)**:
   The diagonal-preservation condition $Q^T \mathrm{diag}(d) Q$ diagonal is equivalent to
   left-scaled column orthogonality of $\mathrm{diag}(\sqrt{d}) Q$ (so
   $Q = \mathrm{diag}(\sqrt{d})^{-1} U \mathrm{diag}(\sigma)$ with $U^T U = I$ and $\sigma > 0$
   when $d > 0$ and $Q$ is invertible), rather than right-scaled orthogonality of
   $Q \mathrm{diag}(\sqrt{d})$ or unit column norms. Both the exact characterization
   (`congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal`) and `Fin 2` counterexamples
   (`coro9_right_scaled_orthogonal_counterexample`) are proved below.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09194

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Appendix D.1: Existence of O-Markov Equivalent Adjacency Matrices -/

/-- The top-left observable block $[Q^T \Sigma' Q]_{11}$ of a block congruence transformation
$Q^T \Sigma' Q$ equals
$Q_{11}^T \Sigma_{11} Q_{11} + Q_{21}^T \Sigma_{21} Q_{11} +
Q_{11}^T \Sigma_{12} Q_{21} + Q_{21}^T \Sigma_{22} Q_{21}$. -/
theorem congruentTransformTopLeft {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (Q₁₁ : Matrix J_O J_O ℝ) (Q₁₂ : Matrix J_O J_U ℝ)
    (Q₂₁ : Matrix J_U J_O ℝ) (Q₂₂ : Matrix J_U J_U ℝ) :
    ((Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
      Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).toBlocks₁₁ =
      Q₁₁ᵀ * S₁₁ * Q₁₁ + Q₂₁ᵀ * S₂₁ * Q₁₁ + Q₁₁ᵀ * S₁₂ * Q₂₁ + Q₂₁ᵀ * S₂₂ * Q₂₁ := by
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.add_mul]
  abel

/-- A block congruence transformation $Q^T \Sigma' Q$ leaves $\Sigma_{11}$ invariant iff
$\Sigma_{11} = Q_{11}^T \Sigma_{11} Q_{11} + Q_{21}^T \Sigma_{21} Q_{11} +
Q_{11}^T \Sigma_{12} Q_{21} + Q_{21}^T \Sigma_{22} Q_{21}$. -/
theorem congruentTransformTopLeft_eq_iff {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (Q₁₁ : Matrix J_O J_O ℝ) (Q₁₂ : Matrix J_O J_U ℝ)
    (Q₂₁ : Matrix J_U J_O ℝ) (Q₂₂ : Matrix J_U J_U ℝ) :
    ((Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
      Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂).toBlocks₁₁ = S₁₁ ↔
      S₁₁ = Q₁₁ᵀ * S₁₁ * Q₁₁ + Q₂₁ᵀ * S₂₁ * Q₁₁ +
        Q₁₁ᵀ * S₁₂ * Q₂₁ + Q₂₁ᵀ * S₂₂ * Q₂₁ := by
  rw [congruentTransformTopLeft, eq_comm]

/-- Any block upper-triangular transformation matrix $Q$ with $Q_{11} = I$ and $Q_{21} = 0$
preserves $\Sigma_{11}$ under congruence $Q^T \Sigma' Q$. -/
theorem congruentTransformTopLeft_upperTriangular {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O]
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (Q₁₂ : Matrix J_O J_U ℝ) (Q₂₂ : Matrix J_U J_U ℝ) :
    ((Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) Q₁₂ 0 Q₂₂)ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
      Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) Q₁₂ 0 Q₂₂).toBlocks₁₁ = S₁₁ := by
  rw [congruentTransformTopLeft]; simp

/-- The Schur complement
$[\Sigma / \Sigma_{11}] = \Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12}$ of $\Sigma_{11}$ in
$\Sigma'$, defined via `Matrix.genSchurComplement₁₁`. -/
def schurComplement {J_O J_U : Type*} [Fintype J_O]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ) : Matrix J_U J_U ℝ :=
  Matrix.genSchurComplement₁₁ S₁₂ S₂₁ S₂₂ S₁₁_inv

theorem schurComplement_def {J_O J_U : Type*} [Fintype J_O]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ) :
    schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂ = S₂₂ - S₂₁ * S₁₁_inv * S₁₂ := by rfl

/-- The block upper-triangular Schur congruence matrix
$Q = \begin{bmatrix} I & \Sigma_{11}^{-1}\Sigma_{12} \\ 0 & I \end{bmatrix}$,
defined via `Matrix.blockUpperShear`. -/
def schurCongruenceQ {J_O J_U : Type*}
    [Fintype J_O] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ :=
  Matrix.blockUpperShear (S₁₁_inv * S₁₂)

theorem schurCongruenceQ_def {J_O J_U : Type*}
    [Fintype J_O] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    schurCongruenceQ S₁₁_inv S₁₂ = Matrix.fromBlocks 1 (S₁₁_inv * S₁₂) 0 1 := by rfl

/-- The explicit inverse
$Q^{-1} = \begin{bmatrix} I & -\Sigma_{11}^{-1}\Sigma_{12} \\ 0 & I \end{bmatrix}$ of $Q$,
defined via `Matrix.blockUpperShear`. -/
def schurCongruenceQInv {J_O J_U : Type*}
    [Fintype J_O] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ :=
  Matrix.blockUpperShear (-(S₁₁_inv * S₁₂))

theorem schurCongruenceQInv_def {J_O J_U : Type*}
    [Fintype J_O] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    schurCongruenceQInv S₁₁_inv S₁₂ = Matrix.fromBlocks 1 (-(S₁₁_inv * S₁₂)) 0 1 := by rfl

@[simp]
theorem schurCongruenceQ_mul_inv {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    schurCongruenceQ S₁₁_inv S₁₂ * schurCongruenceQInv S₁₁_inv S₁₂ = 1 := by
  change Matrix.blockUpperShear (S₁₁_inv * S₁₂) * Matrix.blockUpperShear (-(S₁₁_inv * S₁₂)) = 1
  rw [← Matrix.blockUpperShear_add, add_neg_cancel, Matrix.blockUpperShear_zero]

@[simp]
theorem schurCongruenceQInv_mul {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) :
    schurCongruenceQInv S₁₁_inv S₁₂ * schurCongruenceQ S₁₁_inv S₁₂ = 1 := by
  change Matrix.blockUpperShear (-(S₁₁_inv * S₁₂)) * Matrix.blockUpperShear (S₁₁_inv * S₁₂) = 1
  rw [← Matrix.blockUpperShear_add, neg_add_cancel, Matrix.blockUpperShear_zero]

/-- Schur complement congruence transformation:
$(Q^{-1})^T \Sigma' Q^{-1} = \begin{bmatrix} \Sigma_{11} & 0 \\ 0 &
\Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12} \end{bmatrix}$. -/
theorem schurComplement_congruence_transform {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁ S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (h_mul : S₁₁ * S₁₁_inv = 1) (h_inv_mul : S₁₁_inv * S₁₁ = 1)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
      schurCongruenceQInv S₁₁_inv S₁₂ =
      Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂) := by
  have hT : (-(S₁₁_inv * S₁₂))ᵀ = -(S₂₁ * S₁₁_inv) := by
    rw [transpose_neg, transpose_mul, h_symm, h₂₁]
  have hC : S₂₁ * S₁₁_inv * S₁₁ = S₂₁ := by rw [Matrix.mul_assoc, h_inv_mul, Matrix.mul_one]
  have hB : S₁₁ * S₁₁_inv * S₁₂ = S₁₂ := by rw [h_mul, Matrix.one_mul]
  change (Matrix.blockUpperShear (-(S₁₁_inv * S₁₂)))ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
      Matrix.blockUpperShear (-(S₁₁_inv * S₁₂)) =
    Matrix.fromBlocks S₁₁ 0 0 (Matrix.genSchurComplement₁₁ S₁₂ S₂₁ S₂₂ S₁₁_inv)
  rw [Matrix.transpose_blockUpperShear, hT]
  exact Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear S₂₂ hC hB

/-- Non-orthogonality of the Schur congruence matrix $Q$:
$Q^T Q = \begin{bmatrix} I & \Sigma_{11}^{-1}\Sigma_{12} \\
\Sigma_{21}\Sigma_{11}^{-1} & \Sigma_{21}\Sigma_{11}^{-2}\Sigma_{12} + I \end{bmatrix}$. -/
theorem schurCongruenceQ_transpose_mul_self {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    (schurCongruenceQ S₁₁_inv S₁₂)ᵀ * schurCongruenceQ S₁₁_inv S₁₂ =
      Matrix.fromBlocks 1 (S₁₁_inv * S₁₂) (S₂₁ * S₁₁_inv)
        (S₂₁ * S₁₁_inv * (S₁₁_inv * S₁₂) + 1) := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hT]

/-- When $\Sigma_{11}^{-1}\Sigma_{12} \ne 0$, $Q$ is not orthogonal: $Q^{-1} \ne Q^T$. -/
theorem schurCongruenceQInv_ne_transpose {J_O J_U : Type*}
    [Fintype J_O] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (hne : S₁₁_inv * S₁₂ ≠ 0) :
    schurCongruenceQInv S₁₁_inv S₁₂ ≠ (schurCongruenceQ S₁₁_inv S₁₂)ᵀ := by
  intro h
  have h12 := congr_arg Matrix.toBlocks₁₂ h
  rw [schurCongruenceQInv_def, schurCongruenceQ_def] at h12
  simp only [Matrix.fromBlocks_transpose, Matrix.toBlocks_fromBlocks₁₂, transpose_zero,
    neg_eq_zero] at h12
  exact hne h12

/-- Using $Q^T$ as a congruence operator preserves the lower-right block
$[Q M Q^T]_{22} = M_{22}$. -/
@[simp]
theorem schurCongruenceQ_congruence_toBlocks₂₂ {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (M₁₁ : Matrix J_O J_O ℝ) (M₁₂ : Matrix J_O J_U ℝ)
    (M₂₁ : Matrix J_U J_O ℝ) (M₂₂ : Matrix J_U J_U ℝ) :
    (schurCongruenceQ S₁₁_inv S₁₂ *
      Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *
      (schurCongruenceQ S₁₁_inv S₁₂)ᵀ).toBlocks₂₂ = M₂₂ := by
  rw [schurCongruenceQ_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Precision-matrix inverse remark: for $\Sigma' = \begin{bmatrix} \Sigma_{11} & \Sigma_{12} \\
\Sigma_{21} & \Sigma_{22} \end{bmatrix}$ with invertible $\Sigma_{11}$ and invertible Schur
complement $S = [\Sigma / \Sigma_{11}]$, the transformed precision matrix satisfies
$Q (\Sigma')^{-1} Q^T = \mathrm{diag}(\Sigma_{11}^{-1}, S^{-1})$ and the lower-right block of
$(\Sigma')^{-1}$ equals $S^{-1}$. -/
theorem schurComplement_inv_congruence {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁ S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (SC_inv : Matrix J_U J_U ℝ) (S_inv : Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ)
    (h_mul : S₁₁ * S₁₁_inv = 1) (h_inv_mul : S₁₁_inv * S₁₁ = 1)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ)
    (hSC_mul : schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂ * SC_inv = 1)
    (hS_mul : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * S_inv = 1) :
    schurCongruenceQ S₁₁_inv S₁₂ * S_inv * (schurCongruenceQ S₁₁_inv S₁₂)ᵀ =
      Matrix.fromBlocks S₁₁_inv 0 0 SC_inv ∧
    S_inv.toBlocks₂₂ = SC_inv := by
  let Q := schurCongruenceQ S₁₁_inv S₁₂
  let Q_inv := schurCongruenceQInv S₁₁_inv S₁₂
  let S_blk := Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂
  let S_diag := Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂)
  have hQ_inv_T : Q_invᵀ * Qᵀ = 1 := by
    rw [← transpose_mul, schurCongruenceQ_mul_inv, transpose_one]
  have hS_diag_eq : Q_invᵀ * S_blk * Q_inv = S_diag :=
    schurComplement_congruence_transform S₁₁ S₁₁_inv S₁₂ S₂₁ S₂₂ h_mul h_inv_mul h_symm h₂₁
  have hS_diag_mul_left : S_diag * (Q * S_inv * Qᵀ) = 1 := by
    calc
      S_diag * (Q * S_inv * Qᵀ)
          = Q_invᵀ * S_blk * (Q_inv * Q) * S_inv * Qᵀ := by
            rw [← hS_diag_eq]; simp only [Matrix.mul_assoc]
      _ = Q_invᵀ * (S_blk * S_inv) * Qᵀ := by
            rw [schurCongruenceQInv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul, Matrix.mul_one, hQ_inv_T]
  have hdiag_mul_S_diag : Matrix.fromBlocks S₁₁_inv 0 0 SC_inv * S_diag = 1 := by
    have hSC_inv_mul : SC_inv * schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂ = 1 :=
      mul_eq_one_comm.mp hSC_mul
    dsimp [S_diag]
    rw [Matrix.fromBlocks_multiply]
    simp [h_inv_mul, hSC_inv_mul, ← Matrix.fromBlocks_one]
  have hcong : Q * S_inv * Qᵀ = Matrix.fromBlocks S₁₁_inv 0 0 SC_inv := by
    calc
      Q * S_inv * Qᵀ
          = (Matrix.fromBlocks S₁₁_inv 0 0 SC_inv * S_diag) * (Q * S_inv * Qᵀ) := by
            rw [hdiag_mul_S_diag, Matrix.one_mul]
      _ = Matrix.fromBlocks S₁₁_inv 0 0 SC_inv * (S_diag * (Q * S_inv * Qᵀ)) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.fromBlocks S₁₁_inv 0 0 SC_inv := by rw [hS_diag_mul_left, Matrix.mul_one]
  refine ⟨hcong, ?_⟩
  have h22 := congr_arg Matrix.toBlocks₂₂ hcong
  rw [← Matrix.fromBlocks_toBlocks S_inv] at h22
  simpa [Q, schurCongruenceQ_congruence_toBlocks₂₂] using h22

/-! #### Multivariate Gaussian Linear Transformation Invariance (Appendix D.1 Corollary) -/

/-- Continuous linear map projecting `EuclideanSpace ℝ (J_O ⊕ J_U)` onto its observable coordinates
`EuclideanSpace ℝ J_O`. -/
def obsProjCLM {J_O J_U : Type*} [Fintype J_O] [Fintype J_U] :
    EuclideanSpace ℝ (J_O ⊕ J_U) →L[ℝ] EuclideanSpace ℝ J_O :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (Sum.inl i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem obsProjCLM_apply {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (x : EuclideanSpace ℝ (J_O ⊕ J_U)) (i : J_O) :
    obsProjCLM x i = x (Sum.inl i) := by rfl

/-- Pushing forward a centered multivariate Gaussian measure `multivariateGaussian 0 S` by a linear
map `Matrix.toEuclideanCLM A` produces `multivariateGaussian 0 (A * S * Aᵀ)`. -/
theorem multivariateGaussian_map_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  · ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hASA]
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
      refine ((ContinuousLinearMap.eq_adjoint_iff
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A)).mpr fun u v ↦ ?_).symm
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change v.ofLp ⬝ᵥ (Aᵀ *ᵥ u.ofLp) = (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hadj]
    change (Aᵀ *ᵥ x.ofLp) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ y.ofLp) = x.ofLp ⬝ᵥ (A * S * Aᵀ) *ᵥ y.ofLp
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]

/-- Marginalizing `multivariateGaussian 0 (fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)` onto the observable block
`J_O` via `obsProjCLM` yields `multivariateGaussian 0 S₁₁`. -/
theorem multivariateGaussian_map_obsProjCLM {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {S₁₁ : Matrix J_O J_O ℝ} {S₁₂ : Matrix J_O J_U ℝ}
    {S₂₁ : Matrix J_U J_O ℝ} {S₂₂ : Matrix J_U J_U ℝ}
    (hCov : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (multivariateGaussian 0 (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map obsProjCLM =
      multivariateGaussian 0 S₁₁ := by
  have hS₁₁ : S₁₁.PosSemidef := by
    have hsub := hCov.submatrix (Sum.inl : J_O → J_O ⊕ J_U)
    have heq : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).submatrix Sum.inl Sum.inl = S₁₁ := by
      ext i j; rfl
    rwa [heq] at hsub
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J_O ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
    have hcomp : ∀ k : J_O,
        (fun u : EuclideanSpace ℝ J_O ↦
          inner ℝ ((EuclideanSpace.basisFun J_O ℝ).toBasis k) u) ∘ obsProjCLM =
          fun u : EuclideanSpace ℝ (J_O ⊕ J_U) ↦ u (Sum.inl k) := by
      intro k; ext u; simp [PiLp.inner_apply]
    simp_rw [hcomp, covariance_eval_multivariateGaussian hCov,
      covarianceBilin_multivariateGaussian hS₁₁]
    simp

/-- Appendix D.1 Corollary (general block upper-triangular form): for any multivariate Gaussian
vector with block covariance $\Sigma' = \begin{bmatrix} \Sigma_{11} & \Sigma_{12} \\
\Sigma_{21} & \Sigma_{22} \end{bmatrix} \succeq 0$ and any block upper-triangular matrix
$Q = \begin{bmatrix} I & Q_{12} \\ 0 & Q_{22} \end{bmatrix}$, the linear transformation $Q^T X$
has covariance $Q^T \Sigma' Q$ and identical observable Gaussian marginal
$\mathcal{N}(0, \Sigma_{11})$. -/
theorem multivariateGaussian_upperTriangular_preserves_obsMarginal {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {S₁₁ : Matrix J_O J_O ℝ} {S₁₂ : Matrix J_O J_U ℝ}
    {S₂₁ : Matrix J_U J_O ℝ} {S₂₂ : Matrix J_U J_U ℝ}
    (Q₁₂ : Matrix J_O J_U ℝ) (Q₂₂ : Matrix J_U J_U ℝ)
    (hCov : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    let Q := Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) Q₁₂ 0 Q₂₂
    let μ' := (multivariateGaussian 0 (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Qᵀ)
    μ' = multivariateGaussian 0 (Qᵀ * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * Q) ∧
    μ'.map obsProjCLM = multivariateGaussian 0 S₁₁ := by
  intro Q μ'
  let M := Qᵀ * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * Q
  have hmap : μ' = multivariateGaussian 0 M := by
    simpa [μ', M] using multivariateGaussian_map_toEuclideanCLM Qᵀ hCov
  have hPSD : M.PosSemidef := by
    simpa [M, conjTranspose_eq_transpose_of_trivial] using hCov.mul_mul_conjTranspose_same Qᵀ
  refine ⟨hmap, ?_⟩
  have h11 : M.toBlocks₁₁ = S₁₁ :=
    congruentTransformTopLeft_upperTriangular S₁₁ S₁₂ S₂₁ S₂₂ Q₁₂ Q₂₂
  have hM_eq : M = Matrix.fromBlocks S₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    rw [← h11, Matrix.fromBlocks_toBlocks]
  have hM_psd : (Matrix.fromBlocks S₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).PosSemidef := by
    rwa [← hM_eq]
  rw [hmap, hM_eq]
  exact multivariateGaussian_map_obsProjCLM hM_psd

/-- Appendix D.1 Corollary (Schur transformation $Q^{-T} X$): applying $(Q^{-1})^T$ to a centered
multivariate Gaussian with block covariance $\Sigma' \succeq 0$ yields the block-diagonal Gaussian
$\mathcal{N}(0, \mathrm{diag}(\Sigma_{11}, [\Sigma / \Sigma_{11}]))$, preserving the observable
marginal $\mathcal{N}(0, \Sigma_{11})$ and eliminating all observable-latent cross-covariances. -/
theorem multivariateGaussian_schurTransform_preserves_obsMarginal {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {S₁₁ S₁₁_inv : Matrix J_O J_O ℝ} {S₁₂ : Matrix J_O J_U ℝ}
    {S₂₁ : Matrix J_U J_O ℝ} {S₂₂ : Matrix J_U J_U ℝ}
    (hCov : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef)
    (h_mul : S₁₁ * S₁₁_inv = 1) (h_inv_mul : S₁₁_inv * S₁₁ = 1)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    let μ'' := (multivariateGaussian 0 (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ)
    μ'' = multivariateGaussian 0
      (Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂)) ∧
    μ''.map obsProjCLM = multivariateGaussian 0 S₁₁ ∧
    ∀ (i : J_O) (u : J_U),
      cov[fun x : EuclideanSpace ℝ (J_O ⊕ J_U) ↦ x (Sum.inl i),
          fun x : EuclideanSpace ℝ (J_O ⊕ J_U) ↦ x (Sum.inr u); μ''] = 0 := by
  intro μ''
  have hschur := schurComplement_congruence_transform S₁₁ S₁₁_inv S₁₂ S₂₁ S₂₂
    h_mul h_inv_mul h_symm h₂₁
  have hmap : μ'' = multivariateGaussian 0
      (Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂)) := by
    have h1 := multivariateGaussian_map_toEuclideanCLM (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ hCov
    simpa [μ'', hschur] using h1
  have hPSD : (Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂)).PosSemidef := by
    rw [← hschur]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hCov.mul_mul_conjTranspose_same (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ
  refine ⟨hmap, ?_, ?_⟩
  · rw [hmap]; exact multivariateGaussian_map_obsProjCLM hPSD
  · intro i u
    rw [hmap, covariance_eval_multivariateGaussian hPSD]
    rfl

/-! #### Theorem 1: Similarity Transformations of the Block Adjacency Matrix -/

/-- The first transformed block adjacency matrix
$W_1'' = \begin{bmatrix} W_o & \Lambda - W_o \Sigma_{11}^{-1}\Sigma_{12} \\
\Sigma_{21}\Sigma_{11}^{-1} W_o &
\Sigma_{21}\Sigma_{11}^{-1}(\Lambda - W_o \Sigma_{11}^{-1}\Sigma_{12}) \end{bmatrix}$. -/
def transformedAdjW₁ {J_O J_U : Type*} [Fintype J_O]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ) :
    Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ :=
  Matrix.fromBlocks
    W_o
    (Λ - W_o * S₁₁_inv * S₁₂)
    (S₂₁ * S₁₁_inv * W_o)
    (S₂₁ * S₁₁_inv * (Λ - W_o * S₁₁_inv * S₁₂))

theorem transformedAdjW₁_def {J_O J_U : Type*} [Fintype J_O]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ) :
    transformedAdjW₁ W_o Λ S₁₁_inv S₁₂ S₂₁ =
      Matrix.fromBlocks W_o (Λ - W_o * S₁₁_inv * S₁₂) (S₂₁ * S₁₁_inv * W_o)
        (S₂₁ * S₁₁_inv * (Λ - W_o * S₁₁_inv * S₁₂)) := by rfl

/-- The second transformed block adjacency matrix
$W_2'' = \begin{bmatrix} W_o + \Lambda \Sigma_{21}\Sigma_{11}^{-1} & \Lambda \\
0 & 0 \end{bmatrix}$. -/
def transformedAdjW₂ {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₂₁ : Matrix J_U J_O ℝ) :
    Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ :=
  Matrix.fromBlocks (W_o + Λ * S₂₁ * S₁₁_inv) Λ 0 0

theorem transformedAdjW₂_def {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₂₁ : Matrix J_U J_O ℝ) :
    transformedAdjW₂ W_o Λ S₁₁_inv S₂₁ =
      Matrix.fromBlocks (W_o + Λ * S₂₁ * S₁₁_inv) Λ 0 0 := by rfl

/-- Exact matrix product identity corresponding to the block multiplication
$Q^T W' Q^{-1} = W_1''$. -/
theorem transformedAdjW₁_eq_mul {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    (schurCongruenceQ S₁₁_inv S₁₂)ᵀ *
      explicitBlockAdj W_o Λ *
      schurCongruenceQInv S₁₁_inv S₁₂ =
      transformedAdjW₁ W_o Λ S₁₁_inv S₁₂ S₂₁ := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def, schurCongruenceQInv_def, explicitBlockAdj_def, transformedAdjW₁_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hT, transpose_one,
    transpose_zero]
  rw [Matrix.fromBlocks_inj]
  refine ⟨by simp, ?_, by simp [Matrix.mul_assoc], ?_⟩
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_neg,
      Matrix.mul_assoc]; abel
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_sub,
      Matrix.mul_assoc]; abel

/-- Exact matrix product identity corresponding to the block multiplication
$Q^{-1} W' Q^T = W_2''$. -/
theorem transformedAdjW₂_eq_mul {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    schurCongruenceQInv S₁₁_inv S₁₂ *
      explicitBlockAdj W_o Λ *
      (schurCongruenceQ S₁₁_inv S₁₂)ᵀ =
      transformedAdjW₂ W_o Λ S₁₁_inv S₂₁ := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def, schurCongruenceQInv_def, explicitBlockAdj_def, transformedAdjW₂_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hT, transpose_one,
    transpose_zero]
  rw [Matrix.fromBlocks_inj]
  refine ⟨by simp [Matrix.mul_assoc], by simp, by simp, by simp⟩

/-- The true similarity transformation $Q^T W' (Q^{-1})^T$ of the block adjacency matrix
$W' = \begin{bmatrix} W_o & \Lambda \\ 0 & 0 \end{bmatrix}$ by $Q^T$. -/
theorem trueSimilarAdjW₁_eq {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    (schurCongruenceQ S₁₁_inv S₁₂)ᵀ *
      explicitBlockAdj W_o Λ *
      (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ =
      Matrix.fromBlocks
        (W_o - Λ * S₂₁ * S₁₁_inv)
        Λ
        (S₂₁ * S₁₁_inv * (W_o - Λ * S₂₁ * S₁₁_inv))
        (S₂₁ * S₁₁_inv * Λ) := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def, schurCongruenceQInv_def, explicitBlockAdj_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hT, transpose_one,
    transpose_zero, transpose_neg]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, by simp, ?_, by simp [Matrix.mul_assoc]⟩
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_neg,
      Matrix.mul_assoc, sub_eq_add_neg]
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_sub,
      Matrix.mul_assoc]; abel

/-- The true similarity transformation $(Q^{-1})^T W' Q^T$ of the block adjacency matrix
$W' = \begin{bmatrix} W_o & \Lambda \\ 0 & 0 \end{bmatrix}$ by $(Q^{-1})^T$. -/
theorem trueSimilarAdjW₂_eq {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ) :
    (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ *
      explicitBlockAdj W_o Λ *
      (schurCongruenceQ S₁₁_inv S₁₂)ᵀ =
      Matrix.fromBlocks
        (W_o + Λ * S₂₁ * S₁₁_inv)
        Λ
        (-(S₂₁ * S₁₁_inv * (W_o + Λ * S₂₁ * S₁₁_inv)))
        (-(S₂₁ * S₁₁_inv * Λ)) := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def, schurCongruenceQInv_def, explicitBlockAdj_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hT, transpose_one,
    transpose_zero, transpose_neg]
  rw [Matrix.fromBlocks_inj]
  refine ⟨by simp [Matrix.mul_assoc], by simp, ?_, by simp [Matrix.mul_assoc]⟩
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_add,
    Matrix.mul_assoc, neg_add_rev]; abel

/-- Under any invertible linear transformation $Y'' = P Y'$, $\epsilon'' = P \epsilon'$ with
$P^{-1} P = I$, the structural equation $Y' = W' Y' + \epsilon'$ is equivalent
to the similarity-transformed structural equation $Y'' = (P W' P^{-1}) Y'' + \epsilon''$. -/
theorem similarTransform_sem_iff {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {P P_inv : Matrix Idx Idx ℝ} (hP_inv : P_inv * P = 1)
    (W' : Matrix Idx Idx ℝ) (Y' ε' : Idx → ℝ) :
    Y' = W' *ᵥ Y' + ε' ↔
      P *ᵥ Y' = (P * W' * P_inv) *ᵥ (P *ᵥ Y') + P *ᵥ ε' := by
  have hcancel : (P * W' * P_inv) *ᵥ (P *ᵥ Y') = P *ᵥ (W' *ᵥ Y') := by
    rw [mulVec_mulVec, Matrix.mul_assoc (P * W') P_inv P, hP_inv, Matrix.mul_one, ← mulVec_mulVec]
  rw [hcancel, ← mulVec_add]
  constructor
  · intro h; exact congr_arg (P *ᵥ ·) h
  · intro h
    calc
      Y' = (P_inv * P) *ᵥ Y' := by rw [hP_inv, one_mulVec]
      _ = P_inv *ᵥ (P *ᵥ Y') := by rw [← mulVec_mulVec]
      _ = P_inv *ᵥ (P *ᵥ (W' *ᵥ Y' + ε')) := by rw [h]
      _ = (P_inv * P) *ᵥ (W' *ᵥ Y' + ε') := by rw [mulVec_mulVec]
      _ = W' *ᵥ Y' + ε' := by rw [hP_inv, one_mulVec]

/-- Both $Q^T$ and $(Q^{-1})^T$ preserve the observable subvector $Y_O$ in the first block:
$Y'' = \begin{pmatrix} Y_O \\ \Sigma_{21}\Sigma_{11}^{-1} Y_O + \xi \end{pmatrix}$ and
$Y'' = \begin{pmatrix} Y_O \\ \xi - \Sigma_{21}\Sigma_{11}^{-1} Y_O \end{pmatrix}$. -/
theorem schurCongruenceQ_transpose_mulVec {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ)
    (Y_O : J_O → ℝ) (ξ : J_U → ℝ) :
    (schurCongruenceQ S₁₁_inv S₁₂)ᵀ *ᵥ Sum.elim Y_O ξ =
      Sum.elim Y_O ((S₂₁ * S₁₁_inv) *ᵥ Y_O + ξ) ∧
    (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ *ᵥ Sum.elim Y_O ξ =
      Sum.elim Y_O (ξ - (S₂₁ * S₁₁_inv) *ᵥ Y_O) := by
  have hT : (S₁₁_inv * S₁₂)ᵀ = S₂₁ * S₁₁_inv := by rw [transpose_mul, h_symm, h₂₁]
  rw [schurCongruenceQ_def, schurCongruenceQInv_def]
  constructor
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, hT]
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, hT, Matrix.neg_mulVec,
      sub_eq_neg_add]

/-- Structural equation equivalence for the first true similarity transformation $P = Q^T$:
$Y' = W' Y' + \epsilon'$ iff $Q^T Y' = (Q^T W' (Q^{-1})^T)(Q^T Y') + Q^T \epsilon'$. -/
theorem trueSimilarAdjW₁_sem_iff {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ)
    (Y' ε' : J_O ⊕ J_U → ℝ) :
    let P := (schurCongruenceQ S₁₁_inv S₁₂)ᵀ
    Y' = explicitBlockAdj W_o Λ *ᵥ Y' + ε' ↔
      P *ᵥ Y' = Matrix.fromBlocks (W_o - Λ * S₂₁ * S₁₁_inv) Λ
        (S₂₁ * S₁₁_inv * (W_o - Λ * S₂₁ * S₁₁_inv)) (S₂₁ * S₁₁_inv * Λ) *ᵥ (P *ᵥ Y') +
        P *ᵥ ε' := by
  intro P
  have hP_inv : (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ * P = 1 := by
    rw [← transpose_mul, schurCongruenceQ_mul_inv, transpose_one]
  have hsim := similarTransform_sem_iff hP_inv (explicitBlockAdj W_o Λ) Y' ε'
  rwa [trueSimilarAdjW₁_eq W_o Λ S₁₁_inv S₁₂ S₂₁ h_symm h₂₁] at hsim

/-- Structural equation equivalence for the second true similarity transformation
$P = (Q^{-1})^T$: $Y' = W' Y' + \epsilon'$ iff
$(Q^{-1})^T Y' = ((Q^{-1})^T W' Q^T)((Q^{-1})^T Y') + (Q^{-1})^T \epsilon'$. -/
theorem trueSimilarAdjW₂_sem_iff {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ)
    (Y' ε' : J_O ⊕ J_U → ℝ) :
    let P := (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ
    Y' = explicitBlockAdj W_o Λ *ᵥ Y' + ε' ↔
      P *ᵥ Y' = Matrix.fromBlocks (W_o + Λ * S₂₁ * S₁₁_inv) Λ
        (-(S₂₁ * S₁₁_inv * (W_o + Λ * S₂₁ * S₁₁_inv))) (-(S₂₁ * S₁₁_inv * Λ)) *ᵥ (P *ᵥ Y') +
        P *ᵥ ε' := by
  intro P
  have hP_inv : (schurCongruenceQ S₁₁_inv S₁₂)ᵀ * P = 1 := by
    rw [← transpose_mul, schurCongruenceQInv_mul, transpose_one]
  have hsim := similarTransform_sem_iff hP_inv (explicitBlockAdj W_o Λ) Y' ε'
  rwa [trueSimilarAdjW₂_eq W_o Λ S₁₁_inv S₁₂ S₂₁ h_symm h₂₁] at hsim

private theorem isUnit_one_sub_explicitBlockAdj {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ) (hWo : IsUnit (1 - W_o)) :
    IsUnit (1 - explicitBlockAdj W_o Λ) := by
  have hmul : (1 - W_o) * (1 - W_o)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - W_o) ((Matrix.isUnit_iff_isUnit_det _).mp hWo)
  have h11 : (1 - W_o)⁻¹ - W_o * (1 - W_o)⁻¹ = 1 := by
    simpa [Matrix.sub_mul, Matrix.one_mul] using hmul
  have h12 : (1 - W_o)⁻¹ * Λ - (W_o * ((1 - W_o)⁻¹ * Λ) + Λ) = 0 := by
    have h := congr_arg (· * Λ) h11
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h
    rw [← sub_sub, h, sub_self]
  have hR : (1 - explicitBlockAdj W_o Λ) *
      Matrix.fromBlocks (1 - W_o)⁻¹ ((1 - W_o)⁻¹ * Λ) 0 1 = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, explicitBlockAdj_def, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, neg_zero,
      ← sub_eq_add_neg, h11, h12, Matrix.fromBlocks_one]
  exact isUnit_iff_exists.mpr ⟨_, hR, mul_eq_one_comm.mp hR⟩

private theorem similarTransform_obsCov {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {P P_inv W' S_ε : Matrix Idx Idx ℝ}
    (hPP : P * P_inv = 1) (hP_inv : P_inv * P = 1) (hW' : IsUnit (1 - W')) :
    let W'' := P * W' * P_inv
    IsUnit (1 - W'') ∧
    (1 - W'')⁻¹ * (P * S_ε * Pᵀ) * ((1 - W'')⁻¹)ᵀ =
      P * ((1 - W')⁻¹ * S_ε * ((1 - W')⁻¹)ᵀ) * Pᵀ := by
  intro W''
  have h1W : 1 - W'' = P * (1 - W') * P_inv := by
    simp only [W'', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP]
  have hW_mul : (1 - W') * (1 - W')⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW')
  have hmul : (1 - W'') * (P * (1 - W')⁻¹ * P_inv) = 1 := by
    rw [h1W]
    calc P * (1 - W') * P_inv * (P * (1 - W')⁻¹ * P_inv)
        = P * (1 - W') * (P_inv * P) * (1 - W')⁻¹ * P_inv := by simp only [Matrix.mul_assoc]
      _ = P * ((1 - W') * (1 - W')⁻¹) * P_inv := by
          rw [hP_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW_mul, Matrix.mul_one, hPP]
  have hinv : (1 - W'')⁻¹ = P * (1 - W')⁻¹ * P_inv := Matrix.inv_eq_right_inv hmul
  refine ⟨isUnit_iff_exists.mpr ⟨_, hmul, mul_eq_one_comm.mp hmul⟩, ?_⟩
  have hP_T : Pᵀ * P_invᵀ = 1 := by rw [← transpose_mul, hP_inv, transpose_one]
  rw [hinv, transpose_mul, transpose_mul]
  calc P * (1 - W')⁻¹ * P_inv * (P * S_ε * Pᵀ) * (P_invᵀ * (((1 - W')⁻¹)ᵀ * Pᵀ))
      = P * (1 - W')⁻¹ * (P_inv * P) * S_ε * (Pᵀ * P_invᵀ) * (((1 - W')⁻¹)ᵀ * Pᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = P * ((1 - W')⁻¹ * S_ε * ((1 - W')⁻¹)ᵀ) * Pᵀ := by
        rw [hP_inv, hP_T, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Observable covariance invariance for the first true similarity transformation $P = Q^T$:
$I - P W' P^{-1}$ is invertible and the transformed SEM preserves the top-left observable
covariance block $\Sigma_{11}$. -/
theorem trueSimilarAdjW₁_obsCov_eq {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ)
    (S_ε : Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ)
    (S₁₁ S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (hWo : IsUnit (1 - W_o))
    (hCov : (1 - explicitBlockAdj W_o Λ)⁻¹ * S_ε * ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ =
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) :
    let P := (schurCongruenceQ S₁₁_inv S₁₂)ᵀ
    let W₁'' := P * explicitBlockAdj W_o Λ * (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ
    IsUnit (1 - W₁'') ∧
    ((1 - W₁'')⁻¹ * (P * S_ε * Pᵀ) * ((1 - W₁'')⁻¹)ᵀ).toBlocks₁₁ = S₁₁ := by
  intro P W₁''
  have hPP : P * (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ = 1 := by
    rw [← transpose_mul, schurCongruenceQInv_mul, transpose_one]
  have hP_inv : (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ * P = 1 := by
    rw [← transpose_mul, schurCongruenceQ_mul_inv, transpose_one]
  obtain ⟨hu, hS⟩ :=
    similarTransform_obsCov (S_ε := S_ε) hPP hP_inv (isUnit_one_sub_explicitBlockAdj Λ hWo)
  refine ⟨hu, ?_⟩
  rw [hS, hCov]
  simpa [P, schurCongruenceQ_def] using
    congruentTransformTopLeft_upperTriangular S₁₁ S₁₂ S₂₁ S₂₂ (S₁₁_inv * S₁₂) (1 : Matrix J_U J_U ℝ)

/-- Observable covariance invariance and Schur block diagonalization for the second true similarity
transformation $P = (Q^{-1})^T$: $I - P W' P^{-1}$ is invertible, the transformed block covariance
equals $\mathrm{diag}(\Sigma_{11}, [\Sigma / \Sigma_{11}])$, and its top-left block is
$\Sigma_{11}$. -/
theorem trueSimilarAdjW₂_obsCov_eq {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ)
    (S_ε : Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ)
    (S₁₁ S₁₁_inv : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (hWo : IsUnit (1 - W_o))
    (h_mul : S₁₁ * S₁₁_inv = 1) (h_inv_mul : S₁₁_inv * S₁₁ = 1)
    (h_symm : S₁₁_invᵀ = S₁₁_inv) (h₂₁ : S₂₁ = S₁₂ᵀ)
    (hCov : (1 - explicitBlockAdj W_o Λ)⁻¹ * S_ε * ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ =
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) :
    let P := (schurCongruenceQInv S₁₁_inv S₁₂)ᵀ
    let W₂'' := P * explicitBlockAdj W_o Λ * (schurCongruenceQ S₁₁_inv S₁₂)ᵀ
    IsUnit (1 - W₂'') ∧
    (1 - W₂'')⁻¹ * (P * S_ε * Pᵀ) * ((1 - W₂'')⁻¹)ᵀ =
      Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂) ∧
    ((1 - W₂'')⁻¹ * (P * S_ε * Pᵀ) * ((1 - W₂'')⁻¹)ᵀ).toBlocks₁₁ = S₁₁ := by
  intro P W₂''
  have hPP : P * (schurCongruenceQ S₁₁_inv S₁₂)ᵀ = 1 := by
    rw [← transpose_mul, schurCongruenceQ_mul_inv, transpose_one]
  have hP_inv : (schurCongruenceQ S₁₁_inv S₁₂)ᵀ * P = 1 := by
    rw [← transpose_mul, schurCongruenceQInv_mul, transpose_one]
  obtain ⟨hu, hS⟩ :=
    similarTransform_obsCov (S_ε := S_ε) hPP hP_inv (isUnit_one_sub_explicitBlockAdj Λ hWo)
  have hdiag : (1 - W₂'')⁻¹ * (P * S_ε * Pᵀ) * ((1 - W₂'')⁻¹)ᵀ =
      Matrix.fromBlocks S₁₁ 0 0 (schurComplement S₁₁_inv S₁₂ S₂₁ S₂₂) := by
    rw [hS, hCov]
    simpa [P] using schurComplement_congruence_transform S₁₁ S₁₁_inv S₁₂ S₂₁ S₂₂
      h_mul h_inv_mul h_symm h₂₁
  exact ⟨hu, hdiag, by rw [hdiag, Matrix.toBlocks_fromBlocks₁₁]⟩

/-- Counterexample for the literal adjacency formulas in Theorem 1:
for $J_O = \mathrm{Fin}\,2$, $J_U = \mathrm{Fin}\,1$, $W_o = 0$, $\Lambda = \begin{pmatrix} 1 \\
1 \end{pmatrix}$, and $\Sigma_\epsilon = I_2$, $\Sigma_\xi = I_1$, all standing hypotheses hold
(`IsConfounderLoading Λ`, `IsDAGWeightMatrix W_o`, exact Theorem 1 block covariance
$\Sigma_{11} = I + \Lambda\Lambda^T = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$,
$\Sigma_{12} = \Lambda$, $\Sigma_{21} = \Lambda^T$, $\Sigma_{22} = I_1$), yet the paper's literal
`transformedAdjW₁` and `transformedAdjW₂` differ from the true similarity transforms
$Q^T W' (Q^{-1})^T$ and $(Q^{-1})^T W' Q^T$, and `transformedAdjW₁` with noise covariance
$Q^T I Q$ fails to preserve the observable covariance block $\Sigma_{11}$. -/
theorem thm_w_transform_counterexample :
    let W_o : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let S₁₁_inv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 3 : ℝ) • !![2, -1; -1, 2]
    let S₁₂ : Matrix (Fin 2) (Fin 1) ℝ := Λ
    let S₂₁ : Matrix (Fin 1) (Fin 2) ℝ := Λᵀ
    let Q := schurCongruenceQ S₁₁_inv S₁₂
    let Q_inv := schurCongruenceQInv S₁₁_inv S₁₂
    let W₁'' := transformedAdjW₁ W_o Λ S₁₁_inv S₁₂ S₂₁
    IsConfounderLoading Λ ∧
    IsDAGWeightMatrix W_o ∧
    (1 - explicitBlockAdj W_o Λ)⁻¹ *
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ = Matrix.fromBlocks S₁₁ S₁₂ S₂₁ 1 ∧
    S₁₁ * S₁₁_inv = 1 ∧ S₁₁_inv * S₁₁ = 1 ∧ S₁₁_invᵀ = S₁₁_inv ∧
    Qᵀ * explicitBlockAdj W_o Λ * Q_invᵀ ≠ W₁'' ∧
    Q_invᵀ * explicitBlockAdj W_o Λ * Qᵀ ≠ transformedAdjW₂ W_o Λ S₁₁_inv S₂₁ ∧
    ((1 - W₁'')⁻¹ * (Qᵀ * 1 * Q) * ((1 - W₁'')⁻¹)ᵀ).toBlocks₁₁ ≠ S₁₁ := by
  intro W_o Λ S₁₁ S₁₁_inv S₁₂ S₂₁ Q Q_inv W₁''
  have hload : IsConfounderLoading Λ := by
    rw [isConfounderLoading_def]
    intro u; fin_cases u
    exact ⟨0, 1, by decide, by simp [Λ], by simp [Λ]⟩
  have hdag : IsDAGWeightMatrix W_o :=
    (isStrictlyLowerTriangular_def W_o |>.mpr fun _ _ _ ↦ rfl).isDAGWeightMatrix
  have hWo : IsUnit (1 - W_o) := by simp [W_o]
  have hcov : (1 - explicitBlockAdj W_o Λ)⁻¹ *
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ = Matrix.fromBlocks S₁₁ S₁₂ S₂₁ 1 := by
    rw [explicitBlockCov_blocks Λ hWo]
    have hinv1 : (1 - W_o)⁻¹ = 1 := by simp [W_o]
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + Λ * Λᵀ = S₁₁ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Λ, S₁₁, Matrix.vecHead] <;> norm_num
    rw [hinv1, Matrix.one_mul, transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, h11]
  have hmul : S₁₁ * S₁₁_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₁₁, S₁₁_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv_mul : S₁₁_inv * S₁₁ = 1 := mul_eq_one_comm.mp hmul
  have hsymm : S₁₁_invᵀ = S₁₁_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁₁_inv]
  have hS21_inv : S₂₁ * S₁₁_inv = !![(1 / 3 : ℝ), 1 / 3] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [S₂₁, Λ, S₁₁_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS11_inv_S12 : S₁₁_inv * S₁₂ = !![(1 / 3 : ℝ); 1 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S₁₁_inv, S₁₂, Λ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hne1 : Qᵀ * explicitBlockAdj W_o Λ * Q_invᵀ ≠ W₁'' := by
    intro h
    have h00 := congr_arg (fun M ↦ Matrix.toBlocks₁₁ M 0 0) h
    rw [trueSimilarAdjW₁_eq W_o Λ S₁₁_inv S₁₂ S₂₁ hsymm rfl] at h00
    simp only [W₁'', transformedAdjW₁_def, Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_assoc] at h00
    rw [← Matrix.mul_assoc Λ S₂₁ S₁₁_inv, Matrix.mul_assoc Λ S₂₁ S₁₁_inv, hS21_inv] at h00
    simp [W_o, Λ] at h00
  have hne2 : Q_invᵀ * explicitBlockAdj W_o Λ * Qᵀ ≠ transformedAdjW₂ W_o Λ S₁₁_inv S₂₁ := by
    intro h
    have h00 := congr_arg (fun M ↦ Matrix.toBlocks₂₂ M 0 0) h
    rw [trueSimilarAdjW₂_eq W_o Λ S₁₁_inv S₁₂ S₂₁ hsymm rfl] at h00
    simp [transformedAdjW₂_def, W_o, Λ, S₁₁_inv, S₂₁, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
    norm_num at h00
  have hneCov : ((1 - W₁'')⁻¹ * (Qᵀ * 1 * Q) * ((1 - W₁'')⁻¹)ᵀ).toBlocks₁₁ ≠ S₁₁ := by
    have hS21_inv_Λ : S₂₁ * S₁₁_inv * Λ = !![(2 / 3 : ℝ)] := by
      rw [hS21_inv]; ext i j; fin_cases i; fin_cases j
      simp [Λ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hW₁_eq : W₁'' = Matrix.fromBlocks 0 Λ 0 !![(2 / 3 : ℝ)] := by
      rw [show W₁'' = transformedAdjW₁ W_o Λ S₁₁_inv S₁₂ S₂₁ from rfl, transformedAdjW₁_def]
      simp [W_o, hS21_inv_Λ]
    have hinvW₁ : (1 - W₁'')⁻¹ = Matrix.fromBlocks 1 ((3 : ℝ) • Λ) 0 !![(3 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hW₁_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.fromBlocks_multiply, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_inj]
      refine ⟨by simp, ?_, by simp, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Λ]
      · ext i j; fin_cases i; fin_cases j; simp; norm_num
    have hS22_q : S₂₁ * S₁₁_inv * (S₁₁_inv * S₁₂) + 1 = !![(11 / 9 : ℝ)] := by
      rw [hS21_inv, hS11_inv_S12]; ext i j; fin_cases i; fin_cases j
      simp; norm_num
    have hQQ : Qᵀ * 1 * Q = Matrix.fromBlocks 1 !![(1 / 3 : ℝ); 1 / 3] !![(1 / 3 : ℝ), 1 / 3]
        !![(11 / 9 : ℝ)] := by
      rw [Matrix.mul_one, schurCongruenceQ_transpose_mul_self S₁₁_inv S₁₂ S₂₁ hsymm rfl,
        hS22_q, hS11_inv_S12, hS21_inv]
    intro heq
    have h00 := congr_arg (fun M ↦ M 0 0) heq
    rw [hinvW₁, hQQ] at h00
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁, transpose_one, transpose_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, zero_add] at h00
    simp [Λ, S₁₁, Matrix.vecHead] at h00
    norm_num at h00
  exact ⟨hload, hdag, hcov, hmul, hinv_mul, hsymm, hne1, hne2, hneCov⟩

/-! #### Diagonal Noise Preservation, Orthogonal-Shift Solutions, and Conjecture 1 -/

/-- For a diagonal idiosyncratic covariance matrix $\mathrm{diag}(d)$, the $(i, j)$ entry of
$Q^T\,\mathrm{diag}(d)\,Q$ is the weighted inner product $\sum_k Q_{k,i}\, d_k\, Q_{k,j}$. -/
theorem congruent_diagonal_apply {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (Q : Matrix Idx Idx ℝ) (d : Idx → ℝ) (i j : Idx) :
    (Qᵀ * Matrix.diagonal d * Q) i j = ∑ k : Idx, Q k i * d k * Q k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]; rfl

/-- $Q^T\,\mathrm{diag}(d)\,Q$ has zero off-diagonal entries iff all distinct columns $i \ne j$ of
$Q$ satisfy $\sum_k Q_{k,i}\, d_k\, Q_{k,j} = 0$. -/
theorem congruent_diagonal_offDiag_zero_iff {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (Q : Matrix Idx Idx ℝ) (d : Idx → ℝ) :
    (∀ i j : Idx, i ≠ j → (Qᵀ * Matrix.diagonal d * Q) i j = 0) ↔
      ∀ i j : Idx, i ≠ j → ∑ k : Idx, Q k i * d k * Q k j = 0 := by
  simp_rw [congruent_diagonal_apply]

/-- If $Q = \mathrm{diag}(q)$ is diagonal, then $Q^T\,\mathrm{diag}(d)\,Q$ has zero off-diagonal
entries. -/
theorem congruent_diagonal_offDiag_zero_of_diagonal {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (q d : Idx → ℝ) {i j : Idx} (hne : i ≠ j) :
    ((Matrix.diagonal q)ᵀ * Matrix.diagonal d * Matrix.diagonal q) i j = 0 := by
  rw [congruent_diagonal_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [Matrix.diagonal_apply_ne _ hne]
  · simp [Matrix.diagonal_apply_ne _ hki]

/-- If $d_k \ge 0$ and $(\mathrm{diag}(\sqrt{d})\, Q)^T (\mathrm{diag}(\sqrt{d})\, Q) = I$, then
$Q^T\,\mathrm{diag}(d)\,Q = I$. -/
theorem congruent_diagonal_eq_one_of_scaled_orthogonal {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx]
    (Q : Matrix Idx Idx ℝ) (d : Idx → ℝ) (hd : ∀ k : Idx, 0 ≤ d k)
    (horth :
      (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
        (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q) = 1) :
    Qᵀ * Matrix.diagonal d * Q = 1 := by
  have hsq :
      Matrix.diagonal (fun k ↦ Real.sqrt (d k)) *
        Matrix.diagonal (fun k ↦ Real.sqrt (d k)) = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact Real.mul_self_sqrt (hd k)
  calc
    Qᵀ * Matrix.diagonal d * Q
        = Qᵀ * (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) *
            Matrix.diagonal (fun k ↦ Real.sqrt (d k))) * Q := by rw [hsq]
    _ = (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
          (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q) := by
          rw [transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
    _ = 1 := horth

private theorem left_scaled_gram_eq {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (Q : Matrix Idx Idx ℝ) {d : Idx → ℝ} (hd : ∀ k : Idx, 0 ≤ d k) :
    (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
      (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q) = Qᵀ * Matrix.diagonal d * Q := by
  have hsq : Matrix.diagonal (fun k ↦ Real.sqrt (d k)) *
      Matrix.diagonal (fun k ↦ Real.sqrt (d k)) = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact Real.mul_self_sqrt (hd k)
  calc (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
        (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)
      = Qᵀ * (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) *
          Matrix.diagonal (fun k ↦ Real.sqrt (d k))) * Q := by
        rw [transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
    _ = Qᵀ * Matrix.diagonal d * Q := by rw [hsq]

/-- $Q^T\,\mathrm{diag}(d)\,Q$ is diagonal iff distinct columns of $Q$ are $d$-orthogonal. -/
theorem congruent_diagonal_isDiag_iff {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (Q : Matrix Idx Idx ℝ) (d : Idx → ℝ) :
    (Qᵀ * Matrix.diagonal d * Q).IsDiag ↔
      ∀ i j : Idx, i ≠ j → ∑ k : Idx, Q k i * d k * Q k j = 0 := by
  exact congruent_diagonal_offDiag_zero_iff Q d

/-- For $d \ge 0$, $Q^T\,\mathrm{diag}(d)\,Q$ is diagonal iff the left-scaled matrix
$\mathrm{diag}(\sqrt{d})\,Q$ has pairwise orthogonal columns. -/
theorem congruent_diagonal_isDiag_iff_left_scaled_orthogonal_columns {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] (Q : Matrix Idx Idx ℝ) {d : Idx → ℝ}
    (hd : ∀ k : Idx, 0 ≤ d k) :
    (Qᵀ * Matrix.diagonal d * Q).IsDiag ↔
      ∀ i j : Idx, i ≠ j →
        ((Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
          (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)) i j = 0 := by
  rw [left_scaled_gram_eq Q hd]; rfl

/-- If $d > 0$, $U^T U = I$, and $Q = \mathrm{diag}(\sqrt{d})^{-1}\,U\,\mathrm{diag}(\sigma)$,
then $Q^T\,\mathrm{diag}(d)\,Q = \mathrm{diag}(\sigma^2)$ (and hence is diagonal). -/
theorem congruent_diagonal_eq_diagonal_of_left_scaled_orthogonal {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] {Q U : Matrix Idx Idx ℝ} {d σ : Idx → ℝ}
    (hd : ∀ k : Idx, 0 < d k) (hU : Uᵀ * U = 1)
    (hQ : Q = Matrix.diagonal (fun k ↦ (Real.sqrt (d k))⁻¹) * U * Matrix.diagonal σ) :
    Qᵀ * Matrix.diagonal d * Q = Matrix.diagonal (fun i ↦ (σ i) ^ 2) ∧
    (Qᵀ * Matrix.diagonal d * Q).IsDiag := by
  have hmul : Matrix.diagonal (fun k ↦ Real.sqrt (d k)) *
      Matrix.diagonal (fun k ↦ (Real.sqrt (d k))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd k)).ne'
  have hDQ : Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q = U * Matrix.diagonal σ := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have heq : Qᵀ * Matrix.diagonal d * Q = Matrix.diagonal (fun i ↦ (σ i) ^ 2) := by
    rw [← left_scaled_gram_eq Q (fun k ↦ (hd k).le), hDQ, transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact (sq (σ i)).symm
  exact ⟨heq, heq ▸ Matrix.isDiag_diagonal _⟩

/-- Exact characterization of diagonal-preserving invertible congruences (Corollary 9): for
$d > 0$ and invertible $Q$, $Q^T\,\mathrm{diag}(d)\,Q$ is diagonal iff
$Q = \mathrm{diag}(\sqrt{d})^{-1}\,U\,\mathrm{diag}(\sigma)$ for some orthogonal $U$ and
$\sigma > 0$. -/
theorem congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] {Q : Matrix Idx Idx ℝ} {d : Idx → ℝ}
    (hd : ∀ k : Idx, 0 < d k) (hQ : IsUnit Q) :
    (Qᵀ * Matrix.diagonal d * Q).IsDiag ↔
      ∃ (U : Matrix Idx Idx ℝ) (σ : Idx → ℝ),
        Uᵀ * U = 1 ∧ (∀ i : Idx, 0 < σ i) ∧
        Q = Matrix.diagonal (fun k ↦ (Real.sqrt (d k))⁻¹) * U * Matrix.diagonal σ := by
  constructor
  · intro hdiag
    let c : Idx → ℝ := fun i ↦ (Qᵀ * Matrix.diagonal d * Q) i i
    have hc_pos : ∀ i : Idx, 0 < c i := fun i ↦ by
      have hne : ∃ k : Idx, Q k i ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨Q_inv, _, hinv⟩ := isUnit_iff_exists.mp hQ
        have h0 : Q *ᵥ Pi.single i (1 : ℝ) = 0 := by
          ext k; simp [Matrix.mulVec_single, hall k]
        have h1 := congr_fun (congr_arg (Q_inv *ᵥ ·) h0) i
        rw [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] at h1
        simp at h1
      obtain ⟨k₀, hk₀⟩ := hne
      dsimp [c]; rw [congruent_diagonal_apply]
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · have : Q k i * d k * Q k i = d k * (Q k i) ^ 2 := by ring
        rw [this]; exact mul_nonneg (hd k).le (sq_nonneg _)
      · have : Q k₀ i * d k₀ * Q k₀ i = d k₀ * (Q k₀ i) ^ 2 := by ring
        rw [this]; exact mul_pos (hd k₀) (sq_pos_of_ne_zero hk₀)
    let σ : Idx → ℝ := fun i ↦ Real.sqrt (c i)
    have hσ_pos : ∀ i : Idx, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hc_pos i)
    let U := Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q * Matrix.diagonal (fun i ↦ (σ i)⁻¹)
    refine ⟨U, σ, ?_, hσ_pos, ?_⟩
    · have hUTU : Uᵀ * U = Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
          (Qᵀ * Matrix.diagonal d * Q) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
        dsimp [U]
        calc (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q * Matrix.diagonal (fun i ↦ (σ i)⁻¹))ᵀ *
              (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q * Matrix.diagonal (fun i ↦ (σ i)⁻¹))
            = Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
                ((Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)ᵀ *
                  (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q)) *
                Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
              rw [transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ (σ i)⁻¹) *
                (Qᵀ * Matrix.diagonal d * Q) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := by
              rw [left_scaled_gram_eq Q (fun k ↦ (hd k).le)]
      rw [hUTU]; ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsq : σ i * σ i = c i := Real.mul_self_sqrt (hc_pos i).le
        have hne : σ i ≠ 0 := (hσ_pos i).ne'
        change (σ i)⁻¹ * c i * (σ i)⁻¹ = 1
        rw [← hsq]; field_simp [hne]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hdiag hij, mul_zero, zero_mul]
    · have hds : Matrix.diagonal (fun k ↦ (Real.sqrt (d k))⁻¹) *
          Matrix.diagonal (fun k ↦ Real.sqrt (d k)) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with k
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd k)).ne'
      have hss : Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with i
        exact inv_mul_cancel₀ (hσ_pos i).ne'
      dsimp [U]
      calc Q = 1 * Q * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Matrix.diagonal (fun k ↦ (Real.sqrt (d k))⁻¹) *
              Matrix.diagonal (fun k ↦ Real.sqrt (d k))) * Q *
            (Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ) := by rw [hds, hss]
        _ = _ := by simp only [Matrix.mul_assoc]
  · rintro ⟨U, σ, hU, _, hQeq⟩
    exact (congruent_diagonal_eq_diagonal_of_left_scaled_orthogonal hd hU hQeq).2

/-- `Fin 2` counterexamples to the literal right-scaled orthogonality wording of Corollary 9:
with $d = (1, 4)$, $Q_1$ preserves diagonality without being diagonal or making either
$Q_1 \mathrm{diag}(\sqrt{d})$ or $\mathrm{diag}(\sqrt{d}) Q_1$ orthogonal, while $Q_2$ makes
$Q_2 \mathrm{diag}(\sqrt{d})$ orthogonal yet fails to keep $Q_2^T \mathrm{diag}(d) Q_2$
diagonal. -/
theorem coro9_right_scaled_orthogonal_counterexample :
    let d : Fin 2 → ℝ := ![1, 4]
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![1, (1 : ℝ) / 2] * ((1 / Real.sqrt 2 : ℝ) • !![1, 1; 1, -1]) *
        Matrix.diagonal ![2, 3]
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      ((1 / Real.sqrt 2 : ℝ) • !![1, 1; 1, -1]) * Matrix.diagonal ![1, (1 : ℝ) / 2]
    IsUnit Q₁ ∧ (Q₁ᵀ * Matrix.diagonal d * Q₁).IsDiag ∧ ¬ Q₁.IsDiag ∧
    ¬ ((Q₁ * Matrix.diagonal (fun k ↦ Real.sqrt (d k)))ᵀ *
        (Q₁ * Matrix.diagonal (fun k ↦ Real.sqrt (d k))) = 1) ∧
    ¬ ((Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q₁)ᵀ *
        (Matrix.diagonal (fun k ↦ Real.sqrt (d k)) * Q₁) = 1) ∧
    IsUnit Q₂ ∧
    (Q₂ * Matrix.diagonal (fun k ↦ Real.sqrt (d k)))ᵀ *
      (Q₂ * Matrix.diagonal (fun k ↦ Real.sqrt (d k))) = 1 ∧
    ¬ (Q₂ᵀ * Matrix.diagonal d * Q₂).IsDiag := by
  intro d Q₁ Q₂
  let H : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2 : ℝ) • !![1, 1; 1, -1]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, hsq2]; norm_num
  have hHT : Hᵀ = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hHH : Hᵀ * H = 1 := by
    rw [hHT]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hsq2_ne] <;> nlinarith
  have huH : IsUnit H := isUnit_iff_exists.mpr ⟨H, by rwa [hHT] at hHH, by rwa [hHT] at hHH⟩
  have huD1 : IsUnit (Matrix.diagonal ![1, (1 : ℝ) / 2]) :=
    isUnit_iff_exists.mpr ⟨Matrix.diagonal ![1, (2 : ℝ)],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have huD2 : IsUnit (Matrix.diagonal ![(2 : ℝ), 3]) :=
    isUnit_iff_exists.mpr ⟨Matrix.diagonal ![(1 : ℝ) / 2, 1 / 3],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hd_pos : ∀ k : Fin 2, 0 < d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hsqrt_d : (fun k : Fin 2 ↦ Real.sqrt (d k)) = ![1, 2] := by
    ext k; fin_cases k
    · norm_num [d]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, d]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_sqrt_d : (fun k : Fin 2 ↦ (Real.sqrt (d k))⁻¹) = ![1, (1 : ℝ) / 2] := by
    ext k
    have hk : Real.sqrt (d k) = (![1, 2] : Fin 2 → ℝ) k := congr_fun hsqrt_d k
    rw [hk]; fin_cases k <;> norm_num
  have hQ1_diag := congruent_diagonal_eq_diagonal_of_left_scaled_orthogonal
    (Q := Q₁) (U := H) (σ := ![2, 3]) hd_pos hHH (by simp [Q₁, H, hinv_sqrt_d])
  refine ⟨(huD1.mul huH).mul huD2, hQ1_diag.2, ?_, ?_, ?_, huH.mul huD1, ?_, ?_⟩
  · intro h
    have h01 := h (by decide : (0 : Fin 2) ≠ 1)
    simp [Q₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [hsqrt_d] at h00
    simp [Q₁, Matrix.mul_apply, Fin.sum_univ_two] at h00
    nlinarith
  · intro h
    rw [left_scaled_gram_eq Q₁ (fun k ↦ (hd_pos k).le), hQ1_diag.1] at h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  · have hmul : Matrix.diagonal ![1, (1 : ℝ) / 2] * Matrix.diagonal (fun k ↦ Real.sqrt (d k)) = 1 :=
      by rw [hsqrt_d]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hQ2D : Q₂ * Matrix.diagonal (fun k ↦ Real.sqrt (d k)) = H := by
      dsimp [Q₂, H]; rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [hQ2D, hHH]
  · intro h
    have h01 : (Q₂ᵀ * Matrix.diagonal d * Q₂) 0 1 = 0 := h (by decide : (0 : Fin 2) ≠ 1)
    rw [congruent_diagonal_apply] at h01
    simp [Q₂, d, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01
    nlinarith

/-- Completion of squares for $Q_{21}$ when $\Sigma_{12} = \Sigma_{21}^T$:
$(Q_{21} + \Sigma_{21})^T (Q_{21} + \Sigma_{21}) = \Sigma_{21}^T \Sigma_{21} +
(Q_{21}^T \Sigma_{21} + \Sigma_{12} Q_{21} + Q_{21}^T Q_{21})$. -/
theorem completion_of_squares_Q21 {J_O J_U : Type*} [Fintype J_U]
    (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ) (Q₂₁ : Matrix J_U J_O ℝ)
    (h₁₂ : S₁₂ = S₂₁ᵀ) :
    (Q₂₁ + S₂₁)ᵀ * (Q₂₁ + S₂₁) =
      S₂₁ᵀ * S₂₁ + (Q₂₁ᵀ * S₂₁ + S₁₂ * Q₂₁ + Q₂₁ᵀ * Q₂₁) := by
  rw [h₁₂, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel

/-- Orthogonal-shift solution: when $\Sigma_{12} = \Sigma_{21}^T$ and $S^T S = I$,
$Q_{21} = (S - I)\Sigma_{21}$ solves
$Q_{21}^T \Sigma_{21} + \Sigma_{12} Q_{21} + Q_{21}^T Q_{21} = 0$. -/
theorem orthogonal_shift_Q21_solution {J_O J_U : Type*} [Fintype J_U] [DecidableEq J_U]
    (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ) (S : Matrix J_U J_U ℝ)
    (h₁₂ : S₁₂ = S₂₁ᵀ) (hS : Sᵀ * S = 1) :
    let Q₂₁ := (S - 1) * S₂₁
    Q₂₁ᵀ * S₂₁ + S₁₂ * Q₂₁ + Q₂₁ᵀ * Q₂₁ = 0 := by
  dsimp only
  have hsum : (S - 1) * S₂₁ + S₂₁ = S * S₂₁ := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
  have hsq := completion_of_squares_Q21 S₁₂ S₂₁ ((S - 1) * S₂₁) h₁₂
  rw [hsum, transpose_mul] at hsq
  have hLHS : S₂₁ᵀ * Sᵀ * (S * S₂₁) = S₂₁ᵀ * S₂₁ := by
    calc
      S₂₁ᵀ * Sᵀ * (S * S₂₁) = S₂₁ᵀ * (Sᵀ * S) * S₂₁ := by simp only [Matrix.mul_assoc]
      _ = S₂₁ᵀ * S₂₁ := by rw [hS, Matrix.mul_one]
  rw [hLHS] at hsq
  simpa using sub_eq_zero.mpr hsq.symm

/-- Non-triangular block congruence solution: when $\Sigma_{22} = I$, $\Sigma_{12} = \Sigma_{21}^T$,
and $S^T S = I$, $Q = \begin{bmatrix} I & Q_{12} \\ (S - I)\Sigma_{21} & Q_{22} \end{bmatrix}$
preserves $[Q^T \Sigma' Q]_{11} = \Sigma_{11}$. -/
theorem congruentTransformTopLeft_orthogonal_shift {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ) (S₂₁ : Matrix J_U J_O ℝ)
    (S : Matrix J_U J_U ℝ) (Q₁₂ : Matrix J_O J_U ℝ) (Q₂₂ : Matrix J_U J_U ℝ)
    (h₁₂ : S₁₂ = S₂₁ᵀ) (hS : Sᵀ * S = 1) :
    ((Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) Q₁₂ ((S - 1) * S₂₁) Q₂₂)ᵀ *
      Matrix.fromBlocks S₁₁ S₁₂ S₂₁ 1 *
      Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) Q₁₂ ((S - 1) * S₂₁) Q₂₂).toBlocks₁₁ = S₁₁ := by
  rw [congruentTransformTopLeft]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hsol := orthogonal_shift_Q21_solution S₁₂ S₂₁ S h₁₂ hS
  dsimp only at hsol
  calc
    S₁₁ + ((S - 1) * S₂₁)ᵀ * S₂₁ + S₁₂ * ((S - 1) * S₂₁) +
        ((S - 1) * S₂₁)ᵀ * ((S - 1) * S₂₁)
      = S₁₁ + (((S - 1) * S₂₁)ᵀ * S₂₁ + S₁₂ * ((S - 1) * S₂₁) +
          ((S - 1) * S₂₁)ᵀ * ((S - 1) * S₂₁)) := by abel
    _ = S₁₁ + 0 := by rw [hsol]
    _ = S₁₁ := add_zero S₁₁

/-- Statement of the open problem (Conjecture 1) in Appendix D.1.3 asking whether there exists an
invertible block transformation $Q$ of $W' = \mathrm{explicitBlockAdj}\, W_o\, \Lambda$ producing
$W'' = Q W' Q^{-1}$ with nonvanishing lower blocks ($W''_{21} \ne 0$ and $W''_{22} \ne 0$) that
preserves $\Sigma_{11}$ and keeps $Q^T\,\mathrm{diag}(d)\,Q$ diagonal. -/
def ExistsGeneralDiagonalNoiseSimilarTransform {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (d : J_O ⊕ J_U → ℝ) : Prop :=
  ∃ (Q Q_inv : Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ),
    Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
    (Q * explicitBlockAdj W_o Λ * Q_inv).toBlocks₂₁ ≠ 0 ∧
    (Q * explicitBlockAdj W_o Λ * Q_inv).toBlocks₂₂ ≠ 0 ∧
    (Qᵀ * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * Q).toBlocks₁₁ = S₁₁ ∧
    ∀ i j : J_O ⊕ J_U, i ≠ j → (Qᵀ * Matrix.diagonal d * Q) i j = 0

theorem existsGeneralDiagonalNoiseSimilarTransform_def {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (S₁₁ : Matrix J_O J_O ℝ) (S₁₂ : Matrix J_O J_U ℝ)
    (S₂₁ : Matrix J_U J_O ℝ) (S₂₂ : Matrix J_U J_U ℝ)
    (d : J_O ⊕ J_U → ℝ) :
    ExistsGeneralDiagonalNoiseSimilarTransform W_o Λ S₁₁ S₁₂ S₂₁ S₂₂ d ↔
      ∃ (Q Q_inv : Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ),
        Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
        (Q * explicitBlockAdj W_o Λ * Q_inv).toBlocks₂₁ ≠ 0 ∧
        (Q * explicitBlockAdj W_o Λ * Q_inv).toBlocks₂₂ ≠ 0 ∧
        (Qᵀ * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * Q).toBlocks₁₁ = S₁₁ ∧
        ∀ i j : J_O ⊕ J_U, i ≠ j → (Qᵀ * Matrix.diagonal d * Q) i j = 0 := Iff.rfl

end Papers.arxiv_2503_09194

end
