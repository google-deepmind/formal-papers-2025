module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall Vyas, Disha Hegde, Jon Cockayne,
   "Randomised Postiterations for Calibrated BayesCG", arXiv:2504.04247 (v2),
   https://arxiv.org/abs/2504.04247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ArnoldiProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Block
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Bayesian Conjugate Gradient Framework, Inverse Prior, and Krylov Grade

This module formalizes the Bayesian Conjugate Gradient (BayesCG) Gaussian conditioning framework
under linear information operators, the inverse-prior posterior simplification, spectral
characterizations of full Krylov grade for `Module.End.krylovSubspace` and
`Module.End.krylovGrade`, and almost-everywhere full Krylov grade under non-degenerate Gaussian
priors when the system matrix has simple spectrum.

## Main declarations

- `bayesInformationOp`, `bayesGramMatrix`, `bayesPosteriorMean`, `bayesPosteriorCov`,
  `bayesPosterior`, `condDistrib_bayesInformationOp`, `bayesPosterior_eq_condGaussian_at_obs`:
  BayesCG linear information operator and Gaussian posterior conditioning formula.
- `invPriorPosteriorMean`, `invPriorPosteriorCov`, `invPriorPosterior`, `bayesPosteriorMean_inv`,
  `bayesPosteriorCov_inv`, `bayesPosterior_inv`, `posSemidef_invPriorPosteriorCov`: inverse-prior
  posterior mean and covariance identities and positive semidefiniteness.
- `map_krylovSubspace_le`, `finrank_krylovSubspace_of_krylovGrade_eq`,
  `krylovGrade_eq_iff_finrank`, `krylovGrade_eq_iff_linearIndependent`,
  `apply_not_mem_krylovSubspace`, `isOpen_krylovGrade_eq`, `measurableSet_krylovGrade_eq`,
  `krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero`,
  `exists_krylovGrade_eq_iff_injective_eigenvalues`, `ae_krylovGrade_sub_eq_of_posDef`,
  `ae_krylovGrade_invPrior`: dimension, spectral characterization, openness, and almost-everywhere
  full Krylov grade under Gaussian priors.

## Source correspondence

- `randomised_postiterations.tex`, Section `\label{sec:bayescg}`:
  - Equations `\label{eq:bayes_posterior}`: `bayesInformationOp`, `bayesGramMatrix`,
    `bayesPosteriorMean`, `bayesPosteriorCov`, `bayesPosterior`,
    `condDistrib_bayesInformationOp`, `bayesPosterior_eq_condGaussian_at_obs`.
  - Equations `\label{eq:inverse_prior_posterior}` (`\label{eq:cg_posterior_mean}`,
    `\label{eq:cg_posterior_cov}`): `invPriorPosteriorMean`, `invPriorPosteriorCov`,
    `invPriorPosterior`, `bayesPosteriorMean_inv`, `bayesPosteriorCov_inv`, `bayesPosterior_inv`,
    `posSemidef_invPriorPosteriorCov`.
  - Krylov space and full-grade standing assumption (lines 164–170, using upstream
    `Module.End.krylovSubspace` and `Module.End.krylovGrade`): `map_krylovSubspace_le`,
    `finrank_krylovSubspace_of_krylovGrade_eq`, `krylovGrade_eq_iff_finrank`,
    `krylovGrade_eq_iff_linearIndependent`, `apply_not_mem_krylovSubspace`,
    `isOpen_krylovGrade_eq`, `measurableSet_krylovGrade_eq`,
    `krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero`,
    `exists_krylovGrade_eq_iff_injective_eigenvalues`, `ae_krylovGrade_sub_eq_of_posDef`,
    `ae_krylovGrade_invPrior`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_04247

/-! ### Matrix and Euclidean-Space Helpers -/

private lemma toEuclideanLin_mul {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_mul_apply {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  DFunLike.congr_fun (toEuclideanLin_mul A B) x

private lemma posDef_inner_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hne : A.energyNorm v ≠ 0 := (Matrix.energyNorm_eq_zero_iff hA).not.mpr hv
  have hsq : 0 < A.energyNorm v ^ 2 := sq_pos_of_ne_zero hne
  have hnn : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  simpa [Matrix.energyNorm_def, Real.sq_sqrt hnn] using hsq

/-! ### BayesCG Information Operator and General Posterior -/

/-- The BayesCG linear information operator $x \mapsto S^\top A x$ mapping $\mathbb{R}^d$ to
$\mathbb{R}^m$. -/
noncomputable def bayesInformationOp {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Sᵀ * A).toEuclideanLin

/-- Definitional expansion of `bayesInformationOp`. -/
theorem bayesInformationOp_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesInformationOp A S = (Sᵀ * A).toEuclideanLin := by rfl

/-- Evaluation of `bayesInformationOp` on a vector as $S^\top (A x)$. -/
@[simp, grind =]
theorem bayesInformationOp_apply {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bayesInformationOp A S x = Sᵀ.toEuclideanLin (A.toEuclideanLin x) :=
  toEuclideanLin_mul_apply Sᵀ A x

/-- The BayesCG information Gram matrix $\Lambda_m = S^\top A \Sigma_0 A^\top S$. -/
noncomputable def bayesGramMatrix {d m : ℕ} (A Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Sᵀ * A * Sigma₀ * Aᵀ * S

/-- Definitional expansion of `bayesGramMatrix`. -/
theorem bayesGramMatrix_def {d m : ℕ} (A Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesGramMatrix A Sigma₀ S = Sᵀ * A * Sigma₀ * Aᵀ * S := by rfl

/-- The BayesCG posterior mean $x_0 + \Sigma_0 A^\top S \Lambda^{-1} S^\top (b - A x_0)$. -/
noncomputable def bayesPosteriorMean {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : EuclideanSpace ℝ (Fin d) :=
  x₀ + (Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹ * Sᵀ).toEuclideanLin
    (b - A.toEuclideanLin x₀)

/-- Definitional expansion of `bayesPosteriorMean`. -/
theorem bayesPosteriorMean_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesPosteriorMean A b x₀ Sigma₀ S =
      x₀ + (Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹ * Sᵀ).toEuclideanLin
        (b - A.toEuclideanLin x₀) := by rfl

/-- The BayesCG posterior covariance
$\Sigma_0 - \Sigma_0 A^\top S \Lambda^{-1} S^\top A \Sigma_0$. -/
noncomputable def bayesPosteriorCov {d m : ℕ} (A Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Sigma₀ - Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹ * Sᵀ * A * Sigma₀

/-- Definitional expansion of `bayesPosteriorCov`. -/
theorem bayesPosteriorCov_def {d m : ℕ} (A Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesPosteriorCov A Sigma₀ S =
      Sigma₀ - Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹ * Sᵀ * A * Sigma₀ := by rfl

/-- The BayesCG Gaussian posterior distribution $\mathcal{N}(x_m, \Sigma_m)$. -/
noncomputable def bayesPosterior {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (bayesPosteriorMean A b x₀ Sigma₀ S) (bayesPosteriorCov A Sigma₀ S)

/-- Definitional expansion of `bayesPosterior`. -/
theorem bayesPosterior_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesPosterior A b x₀ Sigma₀ S =
      multivariateGaussian (bayesPosteriorMean A b x₀ Sigma₀ S)
        (bayesPosteriorCov A Sigma₀ S) := by rfl

private lemma sumEquivProd_fromRows_one {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace.sumEquivProd
        ((Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℝ) B).toEuclideanLin x)).1 = x ∧
      (EuclideanSpace.sumEquivProd
        ((Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℝ) B).toEuclideanLin x)).2 =
        B.toEuclideanLin x := by
  constructor <;> ext i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Conditioning a Gaussian prior $\mathcal{N}(x_0, \Sigma_0)$ on the linear information
$y = S^\top A X$ yields the BayesCG Gaussian posterior kernel almost everywhere when the information
Gram matrix $S^\top A \Sigma_0 A^\top S$ is positive definite. -/
theorem condDistrib_bayesInformationOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) (X : Ω → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {Sigma₀ : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian x₀ Sigma₀) P) (hSigma₀ : Sigma₀.PosSemidef)
    (hGram : (bayesGramMatrix A Sigma₀ S).PosDef) :
    ∀ᵐ y ∂P.map (fun ω ↦ bayesInformationOp A S (X ω)),
      condDistrib X (fun ω ↦ bayesInformationOp A S (X ω)) P y =
        multivariateGaussian
          (x₀ + (Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹).toEuclideanLin
            (y - Sᵀ.toEuclideanLin (A.toEuclideanLin x₀)))
          (bayesPosteriorCov A Sigma₀ S) := by
  let L : Matrix (Fin d ⊕ Fin m) (Fin d) ℝ :=
    Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℝ) (Sᵀ * A)
  let M : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ := L * Sigma₀ * Lᵀ
  have hL_law : HasLaw (fun x ↦ L.toEuclideanLin x)
      (multivariateGaussian (L.toEuclideanLin x₀) M) (multivariateGaussian x₀ Sigma₀) :=
    ⟨by fun_prop, by
      simpa [M] using TauCeti.Probability.map_affine_multivariateGaussian x₀ hSigma₀ L 0⟩
  have hZ : HasLaw (fun ω ↦ L.toEuclideanLin (X ω))
      (multivariateGaussian (L.toEuclideanLin x₀) M) P := hL_law.comp hX
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma₀.mul_mul_conjTranspose_same L
  have hcd := TauCeti.Probability.condDistrib_multivariateGaussian
    (fun ω ↦ L.toEuclideanLin (X ω)) (L.toEuclideanLin x₀) hZ hM
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (X ω))).1) = X := by
    funext ω; exact (sumEquivProd_fromRows_one (Sᵀ * A) (X ω)).1
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (L.toEuclideanLin (X ω))).2) =
      fun ω ↦ bayesInformationOp A S (X ω) := by
    funext ω; rw [(sumEquivProd_fromRows_one (Sᵀ * A) (X ω)).2, bayesInformationOp_def]
  have hM_blocks : M = Matrix.fromBlocks Sigma₀ (Sigma₀ * Aᵀ * S) (Sᵀ * A * Sigma₀)
      (bayesGramMatrix A Sigma₀ S) := by
    dsimp [M, L, bayesGramMatrix]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hM11 : M.submatrix Sum.inl Sum.inl = Sigma₀ := by rw [hM_blocks]; ext i j; simp
  have hM12 : M.submatrix Sum.inl Sum.inr = Sigma₀ * Aᵀ * S := by rw [hM_blocks]; ext i j; simp
  have hM21 : M.submatrix Sum.inr Sum.inl = Sᵀ * A * Sigma₀ := by rw [hM_blocks]; ext i j; simp
  have hM22 : M.submatrix Sum.inr Sum.inr = bayesGramMatrix A Sigma₀ S := by
    rw [hM_blocks]; ext i j; simp
  have hM22_pd : (M.submatrix Sum.inr Sum.inr).PosDef := hM22 ▸ hGram
  rw [hfst, hsnd] at hcd
  filter_upwards [hcd] with y hy
  rw [hy, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hM22_pd y,
    Matrix.gaussianCondCov_of_posDef hM22_pd,
    (sumEquivProd_fromRows_one (Sᵀ * A) x₀).1, (sumEquivProd_fromRows_one (Sᵀ * A) x₀).2,
    hM11, hM12, hM21, hM22, ← toEuclideanLin_mul_apply, toEuclideanLin_mul_apply Sᵀ A x₀]
  simp only [bayesPosteriorCov_def, Matrix.mul_assoc]

/-- Evaluating the conditional BayesCG Gaussian kernel at $y = S^\top b$ recovers
`bayesPosterior`. -/
theorem bayesPosterior_eq_condGaussian_at_obs {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (Sigma₀ : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    multivariateGaussian
      (x₀ + (Sigma₀ * Aᵀ * S * (bayesGramMatrix A Sigma₀ S)⁻¹).toEuclideanLin
        (Sᵀ.toEuclideanLin b - Sᵀ.toEuclideanLin (A.toEuclideanLin x₀)))
      (bayesPosteriorCov A Sigma₀ S) = bayesPosterior A b x₀ Sigma₀ S := by
  rw [bayesPosterior_def, bayesPosteriorMean_def, ← map_sub, ← toEuclideanLin_mul_apply]

/-! ### Inverse-Prior BayesCG Posterior -/

/-- The inverse-prior BayesCG posterior mean $x_0 + S (S^\top A S)^{-1} S^\top (b - A x_0)$. -/
noncomputable def invPriorPosteriorMean {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + (S * (Sᵀ * A * S)⁻¹ * Sᵀ).toEuclideanLin (b - A.toEuclideanLin x₀)

/-- Definitional expansion of `invPriorPosteriorMean`. -/
theorem invPriorPosteriorMean_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    invPriorPosteriorMean A b x₀ S =
      x₀ + (S * (Sᵀ * A * S)⁻¹ * Sᵀ).toEuclideanLin (b - A.toEuclideanLin x₀) := by rfl

/-- The inverse-prior BayesCG posterior covariance $A^{-1} - S (S^\top A S)^{-1} S^\top$. -/
noncomputable def invPriorPosteriorCov {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A⁻¹ - S * (Sᵀ * A * S)⁻¹ * Sᵀ

/-- Definitional expansion of `invPriorPosteriorCov`. -/
theorem invPriorPosteriorCov_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin d) (Fin m) ℝ) :
    invPriorPosteriorCov A S = A⁻¹ - S * (Sᵀ * A * S)⁻¹ * Sᵀ := by rfl

/-- The inverse-prior BayesCG posterior distribution. -/
noncomputable def invPriorPosterior {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (invPriorPosteriorMean A b x₀ S) (invPriorPosteriorCov A S)

/-- Definitional expansion of `invPriorPosterior`. -/
theorem invPriorPosterior_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    invPriorPosterior A b x₀ S =
      multivariateGaussian (invPriorPosteriorMean A b x₀ S) (invPriorPosteriorCov A S) := by rfl

private lemma bayesGramMatrix_inv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (S : Matrix (Fin d) (Fin m) ℝ) : bayesGramMatrix A A⁻¹ S = Sᵀ * A * S := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hAT : Aᵀ = A := hA.isHermitian.eq
  rw [bayesGramMatrix_def, hAT, Matrix.mul_assoc Sᵀ A A⁻¹, Matrix.mul_nonsing_inv A hdet,
    Matrix.mul_one]

/-- Substituting the inverse prior $\Sigma_0 = A^{-1}$ into `bayesPosteriorMean` yields
`invPriorPosteriorMean`. -/
theorem bayesPosteriorMean_inv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesPosteriorMean A b x₀ A⁻¹ S = invPriorPosteriorMean A b x₀ S := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hAT : Aᵀ = A := hA.isHermitian.eq
  rw [bayesPosteriorMean_def, invPriorPosteriorMean_def, bayesGramMatrix_inv hA, hAT,
    Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-- Substituting the inverse prior $\Sigma_0 = A^{-1}$ into `bayesPosteriorCov` yields
`invPriorPosteriorCov`. -/
theorem bayesPosteriorCov_inv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (S : Matrix (Fin d) (Fin m) ℝ) : bayesPosteriorCov A A⁻¹ S = invPriorPosteriorCov A S := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hAT : Aᵀ = A := hA.isHermitian.eq
  rw [bayesPosteriorCov_def, invPriorPosteriorCov_def, bayesGramMatrix_inv hA, hAT]
  have hL : A⁻¹ * A * S = S := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  have hR : Sᵀ * A * A⁻¹ = Sᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
  calc
    A⁻¹ - A⁻¹ * A * S * (Sᵀ * A * S)⁻¹ * Sᵀ * A * A⁻¹
        = A⁻¹ - (A⁻¹ * A * S) * (Sᵀ * A * S)⁻¹ * (Sᵀ * A * A⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = A⁻¹ - S * (Sᵀ * A * S)⁻¹ * Sᵀ := by rw [hL, hR]

/-- Substituting the inverse prior $\Sigma_0 = A^{-1}$ into `bayesPosterior` yields
`invPriorPosterior`. -/
theorem bayesPosterior_inv {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin m) ℝ) :
    bayesPosterior A b x₀ A⁻¹ S = invPriorPosterior A b x₀ S := by
  rw [bayesPosterior_def, invPriorPosterior_def, bayesPosteriorMean_inv hA,
    bayesPosteriorCov_inv hA]

/-- For a positive definite matrix $A$, the inverse-prior posterior covariance
$A^{-1} - S (S^\top A S)^{-1} S^\top$ is positive semidefinite for every direction matrix $S$. -/
theorem posSemidef_invPriorPosteriorCov {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (S : Matrix (Fin d) (Fin m) ℝ) : (invPriorPosteriorCov A S).PosSemidef := by
  rw [invPriorPosteriorCov_def]
  by_cases hdet : (Sᵀ * A * S).det = 0
  · have hinv0 : (Sᵀ * A * S)⁻¹ = 0 := by rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    rw [hinv0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]; exact hA.inv.posSemidef
  · have hSAS_psd : (Sᵀ * A * S).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hA.posSemidef.mul_mul_conjTranspose_same Sᵀ
    have hSAS : (Sᵀ * A * S).PosDef := hSAS_psd.posDef_iff_det_ne_zero.mpr hdet
    let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
    have hR0 : 0 ≤ R := CFC.sqrt_nonneg A
    have hR_herm : R.IsHermitian := by simpa using hR0.1
    have hRT : Rᵀ = R := hR_herm.eq
    have hR_sq : R * R = A := by rw [← sq, CFC.sq_sqrt A]
    have hR_det : R.det ≠ 0 := by
      simpa [R, hA.posSemidef.det_sqrt] using (Real.sqrt_pos.mpr hA.det_pos).ne'
    have hR_unit : IsUnit R.det := hR_det.isUnit
    have hR_invT : R⁻¹ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRT]
    let M : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ := Matrix.fromCols R⁻¹ (R * S)
    have hM_psd : (Mᵀ * M).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self M
    have hM_blocks : Mᵀ * M = Matrix.fromBlocks A⁻¹ S Sᵀ (Sᵀ * A * S) := by
      dsimp [M]; rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
      have h11 : R⁻¹ᵀ * R⁻¹ = A⁻¹ := by rw [hR_invT, ← hR_sq, Matrix.mul_inv_rev]
      have h12 : R⁻¹ᵀ * (R * S) = S := by
        rw [hR_invT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mul]
      have h21 : (R * S)ᵀ * R⁻¹ = Sᵀ := by
        rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit,
          Matrix.mul_one]
      have h22 : (R * S)ᵀ * (R * S) = Sᵀ * A * S := by
        rw [Matrix.transpose_mul, hRT, Matrix.mul_assoc Sᵀ R (R * S), ← Matrix.mul_assoc R R S,
          hR_sq, ← Matrix.mul_assoc]
      rw [h11, h12, h21, h22]
    have hblocks_psd : (Matrix.fromBlocks A⁻¹ S Sᴴ (Sᵀ * A * S)).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_blocks ▸ hM_psd
    let _ := hSAS.isUnit.invertible
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.fromBlocks₂₂ A⁻¹ S hSAS).mp hblocks_psd

/-! ### Krylov Subspaces and Krylov Grade -/

private lemma krylovSubspace_eq_span_fin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Module.End.krylovSubspace A.toEuclideanLin v m =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ (A.toEuclideanLin ^ (j : ℕ)) v) := by
  rw [Module.End.krylovSubspace_def]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.1, j.isLt, hx⟩⟩

private lemma krylovSubspace_succ_eq_sup {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    Module.End.krylovSubspace A.toEuclideanLin v (m + 1) =
      Module.End.krylovSubspace A.toEuclideanLin v m ⊔ (ℝ ∙ (A.toEuclideanLin ^ m) v) := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def]
  have hIio : Set.Iio (m + 1) = insert m (Set.Iio m) := by
    ext k; simp only [Set.mem_Iio, Set.mem_insert_iff, Nat.lt_succ_iff, le_iff_lt_or_eq, or_comm]
  rw [hIio, Set.image_insert_eq, Submodule.span_insert, sup_comm]

/-- Applying $A$ maps $K_m(A, v)$ into $K_{m+1}(A, v)$. -/
theorem map_krylovSubspace_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    (Module.End.krylovSubspace A.toEuclideanLin v m).map A.toEuclideanLin ≤
      Module.End.krylovSubspace A.toEuclideanLin v (m + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change A.toEuclideanLin ((A.toEuclideanLin ^ j) v) ∈
    Module.End.krylovSubspace A.toEuclideanLin v (m + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v (Nat.succ_lt_succ hj)

/-- When the Krylov grade equals $d$, every order-$m$ Krylov subspace with $m \le d$ has dimension
$m$. -/
theorem finrank_krylovSubspace_of_krylovGrade_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d)}
    (hgrade : Module.End.krylovGrade A.toEuclideanLin v = d) (m : ℕ) (hm : m ≤ d) :
    Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v m) = m := by
  rw [krylovSubspace_eq_span_fin]
  have hli := Module.End.linearIndependent_pow_apply_of_le_krylovGrade A.toEuclideanLin v
    (hm.trans_eq hgrade.symm)
  exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm.trans (Fintype.card_fin m)

/-- The Krylov grade equals $d$ if and only if $\dim_{\mathbb{R}} K_d(A, v) = d$. -/
theorem krylovGrade_eq_iff_finrank {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Module.End.krylovGrade A.toEuclideanLin v = d ↔
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v d) = d := by
  refine ⟨fun h ↦ finrank_krylovSubspace_of_krylovGrade_eq h d le_rfl, fun hfin ↦ ?_⟩
  have hle : Module.End.krylovGrade A.toEuclideanLin v ≤ d := by
    simpa using Module.End.krylovGrade_le_finrank A.toEuclideanLin v
  have hsub : Module.End.krylovSubspace A.toEuclideanLin v d ≤
      Module.End.krylovSubmodule A.toEuclideanLin v :=
    (le_iSup (fun k ↦ Module.End.krylovSubspace A.toEuclideanLin v k) d).trans_eq
      (Module.End.iSup_krylovSubspace_eq_krylovSubmodule A.toEuclideanLin v)
  have hge : d ≤ Module.End.krylovGrade A.toEuclideanLin v := by
    calc d = Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin v d) := hfin.symm
      _ ≤ Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin v) :=
        Submodule.finrank_mono hsub
      _ = Module.End.krylovGrade A.toEuclideanLin v := (Module.End.krylovGrade_def _ _).symm
  exact le_antisymm hle hge

/-- The Krylov grade equals $d$ if and only if the first $d$ Krylov vectors
$v, A v, \dots, A^{d-1} v$ are linearly independent. -/
theorem krylovGrade_eq_iff_linearIndependent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Module.End.krylovGrade A.toEuclideanLin v = d ↔
      LinearIndependent ℝ (fun j : Fin d ↦ (A.toEuclideanLin ^ (j : ℕ)) v) := by
  rw [krylovGrade_eq_iff_finrank, krylovSubspace_eq_span_fin,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact eq_comm

/-- For $k + 1 < \mathrm{krylovGrade}(A, v)$, any vector in $K_{k+1}(A, v) \setminus K_k(A, v)$ is
mapped outside $K_{k+1}(A, v)$ by $A$. -/
theorem apply_not_mem_krylovSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} (hk : k + 1 < Module.End.krylovGrade A.toEuclideanLin v)
    {w : EuclideanSpace ℝ (Fin d)} (hw1 : w ∈ Module.End.krylovSubspace A.toEuclideanLin v (k + 1))
    (hw0 : w ∉ Module.End.krylovSubspace A.toEuclideanLin v k) :
    A.toEuclideanLin w ∉ Module.End.krylovSubspace A.toEuclideanLin v (k + 1) := by
  rw [krylovSubspace_succ_eq_sup, Submodule.mem_sup] at hw1
  rcases hw1 with ⟨u, hu, z, hz, rfl⟩
  rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨c, rfl⟩
  have hc : c ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hw0; exact hw0 hu
  intro hAw
  have hAu : A.toEuclideanLin u ∈ Module.End.krylovSubspace A.toEuclideanLin v (k + 1) :=
    map_krylovSubspace_le A v k (Submodule.mem_map_of_mem hu)
  have hApow : A.toEuclideanLin ((A.toEuclideanLin ^ k) v) =
      (A.toEuclideanLin ^ (k + 1)) v := by
    rw [← mul_apply_eq_comp, ← pow_succ']
  have hsmul : c • (A.toEuclideanLin ^ (k + 1)) v ∈
      Module.End.krylovSubspace A.toEuclideanLin v (k + 1) := by
    rw [← hApow, ← map_smul,
      show A.toEuclideanLin (c • (A.toEuclideanLin ^ k) v) =
        A.toEuclideanLin (u + c • (A.toEuclideanLin ^ k) v) - A.toEuclideanLin u by
        rw [map_add, add_sub_cancel_left]]
    exact Submodule.sub_mem _ hAw hAu
  have hpow_mem : (A.toEuclideanLin ^ (k + 1)) v ∈
      Module.End.krylovSubspace A.toEuclideanLin v (k + 1) := by
    simpa [hc] using
      Submodule.smul_mem (Module.End.krylovSubspace A.toEuclideanLin v (k + 1)) c⁻¹ hsmul
  have hle : Module.End.krylovGrade A.toEuclideanLin v ≤ k + 1 :=
    (Module.End.pow_apply_mem_krylovSubspace_iff_krylovGrade_le A.toEuclideanLin v (k + 1)).mp
      hpow_mem
  omega

/-! ### Spectral Characterization and Almost-Everywhere Full Krylov Grade -/

private noncomputable def krylovMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ((A.toEuclideanLin ^ (j : ℕ)) v) i

private lemma linearIndependent_rows_iff_det_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    LinearIndependent ℝ (fun i : Fin d ↦ M i) ↔ M.det ≠ 0 := by
  refine ⟨fun hli ↦ ?_, Matrix.linearIndependent_rows_of_det_ne_zero⟩
  have hker : LinearMap.ker (Matrix.toLin' Mᵀ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [Fintype.linearIndependent_iff] at hli
    refine funext (hli x ?_)
    ext j
    have hxj := congr_fun hx j
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using hxj
  obtain ⟨u, hu⟩ := (Matrix.toLin' Mᵀ).isUnit_iff_ker_eq_bot.mpr hker
  have hu_mat : IsUnit Mᵀ := by
    refine ⟨⟨Mᵀ, Matrix.toLin'.symm ↑u⁻¹, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      simpa only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply, ← hu,
        Module.End.mul_eq_comp, Module.End.one_eq_id] using u.mul_inv
    · apply Matrix.toLin'.injective
      simpa only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearEquiv.apply_symm_apply, ← hu,
        Module.End.mul_eq_comp, Module.End.one_eq_id] using u.inv_mul
  rw [← Matrix.det_transpose]
  exact (Mᵀ.isUnit_iff_isUnit_det.mp hu_mat).ne_zero

private lemma krylovGrade_eq_iff_det_krylovMatrix_ne_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Module.End.krylovGrade A.toEuclideanLin v = d ↔ (krylovMatrix A v).det ≠ 0 := by
  rw [krylovGrade_eq_iff_linearIndependent]
  have hli : LinearIndependent ℝ (fun j : Fin d ↦ (A.toEuclideanLin ^ (j : ℕ)) v) ↔
      LinearIndependent ℝ
        (fun j : Fin d ↦ fun i : Fin d ↦ ((A.toEuclideanLin ^ (j : ℕ)) v) i) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).linearIndependent_iff (LinearEquiv.ker _)).symm
  rw [hli, ← Matrix.det_transpose]
  exact linearIndependent_rows_iff_det_ne_zero (krylovMatrix A v)ᵀ

private lemma continuous_pow_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (A.toEuclideanLin ^ k) v := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have hstep : (fun v ↦ (A.toEuclideanLin ^ (k + 1)) v) =
        fun v ↦ A.toEuclideanLin ((A.toEuclideanLin ^ k) v) := by
      funext v; rw [pow_succ', mul_apply_eq_comp]
    rw [hstep]
    exact A.toEuclideanLin.continuous_of_finiteDimensional.comp ih

/-- The set of vectors $v \in \mathbb{R}^d$ generating a full-grade Krylov space $K_d(A, v)$ is
open in $\mathbb{R}^d$. -/
theorem isOpen_krylovGrade_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsOpen {v : EuclideanSpace ℝ (Fin d) | Module.End.krylovGrade A.toEuclideanLin v = d} := by
  have hset : {v : EuclideanSpace ℝ (Fin d) | Module.End.krylovGrade A.toEuclideanLin v = d} =
      {v | (krylovMatrix A v).det ≠ 0} := by
    ext v; exact krylovGrade_eq_iff_det_krylovMatrix_ne_zero A v
  rw [hset]
  have hcont_mat : Continuous (krylovMatrix A) :=
    continuous_matrix fun i j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (continuous_pow_toEuclideanLin A j.1)
  exact isOpen_ne_fun hcont_mat.matrix_det continuous_const

/-- The set of vectors $v \in \mathbb{R}^d$ generating a full-grade Krylov space is Borel
measurable. -/
theorem measurableSet_krylovGrade_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet
      {v : EuclideanSpace ℝ (Fin d) | Module.End.krylovGrade A.toEuclideanLin v = d} :=
  (isOpen_krylovGrade_eq A).measurableSet

private lemma toEuclideanLin_eigenvectorBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    A.toEuclideanLin (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext k
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congr_fun (hA.mulVec_eigenvectorBasis i) k

private lemma inner_eigenvectorBasis_pow_toEuclideanLin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ⟪hA.eigenvectorBasis i, (A.toEuclideanLin ^ k) v⟫_ℝ =
      hA.eigenvalues i ^ k * ⟪hA.eigenvectorBasis i, v⟫_ℝ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hAT : Aᵀ = A := hA.eq
    have hsymm : ⟪hA.eigenvectorBasis i, A.toEuclideanLin ((A.toEuclideanLin ^ k) v)⟫_ℝ =
        ⟪A.toEuclideanLin (hA.eigenvectorBasis i), (A.toEuclideanLin ^ k) v⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hAT]
    rw [hsymm, toEuclideanLin_eigenvectorBasis hA i, inner_smul_left, starRingEnd_apply,
      star_trivial, ih, pow_succ', mul_assoc]

/-- For a symmetric matrix $A$, a vector $v$ has full Krylov grade $d$ if and only if the
eigenvalues of $A$ are distinct and $v$ has nonzero inner product with every eigenvector in
`hA.eigenvectorBasis`. -/
theorem krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    Module.End.krylovGrade A.toEuclideanLin v = d ↔
      Function.Injective hA.eigenvalues ∧
        ∀ i : Fin d, ⟪hA.eigenvectorBasis i, v⟫_ℝ ≠ 0 := by
  rw [krylovGrade_eq_iff_linearIndependent]
  let b := hA.eigenvectorBasis
  let e := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
  have hli : LinearIndependent ℝ (fun j : Fin d ↦ (A.toEuclideanLin ^ (j : ℕ)) v) ↔
      LinearIndependent ℝ
        (fun j : Fin d ↦ fun i : Fin d ↦ (b.repr ((A.toEuclideanLin ^ (j : ℕ)) v)) i) :=
    (e.linearIndependent_iff (LinearEquiv.ker e)).symm
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun j i ↦ (b.repr ((A.toEuclideanLin ^ (j : ℕ)) v)) i
  have hM_eq : Mᵀ = Matrix.diagonal (fun i : Fin d ↦ ⟪b i, v⟫_ℝ) *
      Matrix.vandermonde hA.eigenvalues := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, OrthonormalBasis.repr_apply_apply,
      Matrix.diagonal_mul, Matrix.vandermonde_apply, mul_comm]
    dsimp [b]
    rw [inner_eigenvectorBasis_pow_toEuclideanLin hA i v j.1]
  have hM_rows : (fun j : Fin d ↦ fun i : Fin d ↦ (b.repr ((A.toEuclideanLin ^ (j : ℕ)) v)) i) =
      fun j : Fin d ↦ M j := rfl
  rw [hli, hM_rows, linearIndependent_rows_iff_det_ne_zero M,
    ← Matrix.det_transpose, hM_eq, Matrix.det_mul, Matrix.det_diagonal, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun ⟨hp, hv⟩ ↦ ⟨hv, fun i ↦ hp i (Finset.mem_univ i)⟩,
    fun ⟨hv, hp⟩ ↦ ⟨fun i _hi ↦ hp i, hv⟩⟩

/-- A symmetric matrix $A \in \mathbb{R}^{d \times d}$ admits a vector of full Krylov grade $d$ if
and only if its eigenvalues are pairwise distinct. -/
theorem exists_krylovGrade_eq_iff_injective_eigenvalues {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (∃ v : EuclideanSpace ℝ (Fin d), Module.End.krylovGrade A.toEuclideanLin v = d) ↔
      Function.Injective hA.eigenvalues := by
  refine ⟨fun ⟨v, hv⟩ ↦
    ((krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero hA v).mp hv).1, fun hinj ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := ∑ j : Fin d, hA.eigenvectorBasis j
  refine ⟨v, (krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero hA v).mpr ⟨hinj, ?_⟩⟩
  intro i
  rw [inner_sum]
  have hsum : (∑ j : Fin d, ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j⟫_ℝ) = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    · intro j _ hji
      exact hA.eigenvectorBasis.orthonormal.2 hji.symm
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsum]
  exact one_ne_zero

private lemma eigenvalue_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (i : Fin d) : 0 < hA.isHermitian.eigenvalues i := by
  have hne : (hA.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  have hpos := posDef_inner_pos hA hne
  rw [toEuclideanLin_eigenvectorBasis hA.isHermitian i, inner_smul_right,
    real_inner_self_eq_norm_sq, hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow,
    mul_one] at hpos
  exact hpos

private lemma multivariateGaussian_hyperplane_null {d : ℕ} (x₀ u : EuclideanSpace ℝ (Fin d))
    {Sigma₀ : Matrix (Fin d) (Fin d) ℝ} (hSigma₀ : Sigma₀.PosDef) (hu : u ≠ 0) :
    multivariateGaussian x₀ Sigma₀ {x | ⟪u, x - x₀⟫_ℝ = 0} = 0 := by
  let L : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ u j
  let c : EuclideanSpace ℝ (Fin 1) := -L.toEuclideanLin x₀
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian x₀ hSigma₀.posSemidef L c
  have hmean : L.toEuclideanLin x₀ + c = 0 := add_neg_cancel _
  rw [hmean] at hmap
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := L * Sigma₀ * Lᵀ
  have hS₁_psd : S₁.PosSemidef := by
    simpa [S₁, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma₀.posSemidef.mul_mul_conjTranspose_same L
  have hS₁_entry : S₁ 0 0 = ⟪u, Sigma₀.toEuclideanLin u⟫_ℝ := by
    simp only [S₁, L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun q _hq ↦ by ring
  have hS₁_pos : 0 < S₁ 0 0 := hS₁_entry ▸ posDef_inner_pos hSigma₀ hu
  have hv_ne : (S₁ 0 0).toNNReal ≠ 0 := by simp [hS₁_pos]
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 1))) hS₁_psd (i := (0 : Fin 1))
  have hLx : ∀ w : EuclideanSpace ℝ (Fin d), (L.toEuclideanLin w).ofLp 0 = ⟪u, w⟫_ℝ := fun w ↦ by
    simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hproj : ∀ x : EuclideanSpace ℝ (Fin d),
      (L.toEuclideanLin x + c) 0 = ⟪u, x - x₀⟫_ℝ := by
    intro x
    dsimp [c]
    change (L.toEuclideanLin x).ofLp 0 + (-(L.toEuclideanLin x₀)).ofLp 0 = ⟪u, x - x₀⟫_ℝ
    rw [WithLp.ofLp_neg, Pi.neg_apply, hLx x, hLx x₀, inner_sub_right, sub_eq_add_neg]
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ⟪u, x - x₀⟫_ℝ = 0} =
      (fun x ↦ L.toEuclideanLin x + c) ⁻¹' ((fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' {0}) := by
    ext x; simp [hproj x]
  have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin x + c) := by fun_prop
  have hm2 : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 |>.measurable
  rw [hpre, ← Measure.map_apply hm1 (hm2 (measurableSet_singleton 0)), hmap,
    ← Measure.map_apply hm2 (measurableSet_singleton 0), hmp.map_eq]
  have : NullSingletonClass (gaussianReal (0 : ℝ) (S₁ 0 0).toNNReal) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  simp

/-- When $A$ is symmetric positive definite and admits a vector of full Krylov grade $d$, the
initial residual $A(x - x_0)$ has full Krylov grade $d$ for $\mathcal{N}(x_0, \Sigma_0)$-almost
every $x \in \mathbb{R}^d$ under any positive definite prior covariance $\Sigma_0$. -/
theorem ae_krylovGrade_sub_eq_of_posDef {d : ℕ} {A Sigma₀ : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hSigma₀ : Sigma₀.PosDef)
    (hfull : ∃ v : EuclideanSpace ℝ (Fin d), Module.End.krylovGrade A.toEuclideanLin v = d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x ∂multivariateGaussian x₀ Sigma₀,
      Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d := by
  have hinj : Function.Injective hA.isHermitian.eigenvalues :=
    (exists_krylovGrade_eq_iff_injective_eigenvalues hA.isHermitian).mp hfull
  let u := hA.isHermitian.eigenvectorBasis
  have hcompl : {x : EuclideanSpace ℝ (Fin d) |
      Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) ≠ d} =
      ⋃ i : Fin d, {x | ⟪u i, x - x₀⟫_ℝ = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq,
      krylovGrade_eq_iff_injective_eigenvalues_and_inner_ne_zero hA.isHermitian,
      hinj, true_and, not_forall, not_not]
    refine exists_congr fun i ↦ ?_
    have hsymm : ⟪u i, A.toEuclideanLin (x - x₀)⟫_ℝ =
        hA.isHermitian.eigenvalues i * ⟪u i, x - x₀⟫_ℝ := by
      simpa [u] using inner_eigenvectorBasis_pow_toEuclideanLin hA.isHermitian i (x - x₀) 1
    rw [hsymm, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (eigenvalue_pos_of_posDef hA i).ne', fun h ↦ Or.inr h⟩
  rw [ae_iff,
    show {x | ¬Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d} =
      {x | Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) ≠ d} from rfl,
    hcompl]
  exact measure_iUnion_null fun i ↦
    multivariateGaussian_hyperplane_null x₀ (u i) hSigma₀ (u.orthonormal.ne_zero i)

/-- Under the inverse prior $\mu_0 = \mathcal{N}(x_0, A^{-1})$, the initial residual $A(x - x_0)$
has full Krylov grade $d$ almost everywhere whenever $A$ is positive definite with simple
spectrum. -/
theorem ae_krylovGrade_invPrior {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (hfull : ∃ v : EuclideanSpace ℝ (Fin d), Module.End.krylovGrade A.toEuclideanLin v = d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ x ∂multivariateGaussian x₀ A⁻¹,
      Module.End.krylovGrade A.toEuclideanLin (A.toEuclideanLin (x - x₀)) = d :=
  ae_krylovGrade_sub_eq_of_posDef hA hA.inv hfull x₀

end Papers.arxiv_2504_04247
