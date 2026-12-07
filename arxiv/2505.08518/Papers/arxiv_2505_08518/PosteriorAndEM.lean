module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08518.Defs
public import PaperLib.Statistics.Bayesian.AnisotropicGaussian

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Space-Power Prior Sparse Bayesian Learning (SPP-SBL): Posterior, Moments & Noise Precision

Formalizes the conjugate Gaussian posterior and MAP optimality (Section III.B), the Woodbury
covariance and posterior mean identities (Remark 5 and Appendix B), complete-data log-joint
decoupling (`\eqref{prop}`), exact Gaussian posterior moments and E-step derivations for both
`qAlphaBeta` (`\eqref{Q_split1}`–`\eqref{Q1 final}`) and `qGammaTrue` (`\eqref{Q2}`), and the
noise-precision `γ`-update with a non-degenerate counterexample to `\eqref{Q2}` and
`\eqref{update gamma}`. General measure-theoretic EM ELBO/monotonicity, continuous SPP-SBL EM
monotonicity, and the `\eqref{Q1}` counterexamples live in `Papers.arxiv_2505_08518.EMDerivation`.

## Main declarations
* `Papers.arxiv_2505_08518.posteriorPrecision_posDef`, `posteriorCov_posDef`,
  `posteriorCov_isSymm`, `posteriorCov_diag_pos`: positive definiteness and symmetry of the
  conjugate Gaussian posterior precision and covariance.
* `Papers.arxiv_2505_08518.posterior_completion_of_square`,
  `posterior_density_proportional`, `gibbsPosterior_sppPrior_eq_multivariateGaussian`:
  exact completion of the square, density proportionality, and measure-theoretic Bayes conjugacy.
* `Papers.arxiv_2505_08518.multivariateGaussianPDFReal_le_at_mean`,
  `posteriorMean_is_unique_MAP`: uniqueness of the posterior mean as the MAP estimator.
* `Papers.arxiv_2505_08518.posteriorCov_eq_woodbury`, `posteriorMean_eq_woodbury`,
  `posteriorMean_eq_woodbury_capacitance`: Woodbury covariance and posterior mean identities.
* `Papers.arxiv_2505_08518.sppCompleteJointPDFReal`, `log_sppCompleteJointPDFReal_decouple`,
  `integral_sq_coord_multivariateGaussian`, `integral_log_sppPriorPDFReal`,
  `integral_log_sppPrior_add_alphaBetaPrior`, `integral_norm_sq_sub_mulVec_multivariateGaussian`,
  `integral_log_gammaPrior_add_obsLikelihood`: complete-data joint density, log-joint decoupling
  (`\eqref{prop}`), and exact Gaussian E-step expectations deriving both `\eqref{Q1 final}` and
  `\eqref{Q2}`.
* `Papers.arxiv_2505_08518.qGammaTrue_le_at_gammaUpdateTrue`,
  `qGammaTrue_eq_at_gammaUpdateTrue_iff`, `qGammaPaper_le_at_gammaUpdatePaper`,
  `qGammaPaper_eq_at_gammaUpdatePaper_iff`, `erratum_qGamma_and_updateGamma`: M-step optimality
  for `γ` and non-degenerate counterexample to `\eqref{Q2}` and `\eqref{update gamma}`.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Section III.B (L445–471, eqs. `\eqref{posterior_x}`–`\eqref{MAP}`),
  Section IV (L496–541, 685–692, eqs. `\eqref{prop}`–`\eqref{Q2}`, `\eqref{update gamma}`),
  Remark 5 (L722–726), Appendix B (L1332–1361).

## Formalization notes
Formalizes the non-degenerate counterexample `erratum_qGamma_and_updateGamma` for the Section IV
`\eqref{Q2}` and `\eqref{update gamma}` discrepancy documented in
`Papers/arxiv_2505_08518/README.md` (`## Formalization Notes`). All results are proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_08518

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal InnerProductSpace

/-! ### Local Euclidean-Matrix Bridge Helpers -/

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl

private lemma toEuclideanLin_mul_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul_apply (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis A B v

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, Φᵀ.toEuclideanLin v⟫_ℝ = ⟪Φ.toEuclideanLin u, v⟫_ℝ := by
  have hadj : Φᵀ.toEuclideanLin = Φ.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint Φ
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_mul {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (Φᵀ * Φ).toEuclideanLin v⟫_ℝ = ⟪Φ.toEuclideanLin u, Φ.toEuclideanLin v⟫_ℝ := by
  rw [toEuclideanLin_mul_apply, inner_toEuclideanLin_transpose]

private lemma inv_smul_one_fin {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin m) (Fin m) ℝ) (Units.mk0 c hc)
    (by simp : IsUnit (1 : Matrix (Fin m) (Fin m) ℝ).det)

private lemma inner_toEuclideanLin_diagonal {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = ∑ i : Fin n, d i * (x i) ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have h : ((Matrix.diagonal d).toEuclideanLin x).ofLp i = d i * x.ofLp i := by
    change (Matrix.diagonal d *ᵥ x.ofLp) i = d i * x.ofLp i; simp [Matrix.mulVec_diagonal]
  rw [h]; change (d i * x i) * x i = d i * (x i) ^ 2; ring

/-! ### Section III.B: Conjugate Gaussian Posterior, MAP Optimality & Woodbury Identity -/

/-- The posterior precision matrix `Σ⁻¹ = γ Φᵀ Φ + Λ` is positive definite whenever
`α_i > 0`, `β_j ≥ 0`, and `γ > 0`. -/
theorem posteriorPrecision_posDef {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    (posteriorPrecision Φ α β γ).PosDef := by
  rw [posteriorPrecision_def, add_comm]
  have heq : sppLambda α β + γ • (Φᵀ * Φ) =
      sppLambda α β + Φᴴ * (γ • (1 : Matrix (Fin m) (Fin m) ℝ)) * Φ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]
  exact (sppLambda_posDef hα hβ).woodbury_posDef (Matrix.PosDef.one.smul hγ) Φ

/-- The posterior covariance matrix `Σ = (γ Φᵀ Φ + Λ)⁻¹` is positive definite. -/
theorem posteriorCov_posDef {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    (posteriorCov Φ α β γ).PosDef := by
  rw [posteriorCov_def]; exact (posteriorPrecision_posDef Φ hα hβ hγ).inv

/-- The posterior covariance matrix `Σ` is symmetric. -/
theorem posteriorCov_isSymm {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    (posteriorCov Φ α β γ).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posteriorCov_posDef Φ hα hβ hγ).isHermitian

/-- Every diagonal entry `Σ_{ii}` of the posterior covariance matrix is strictly positive. -/
theorem posteriorCov_diag_pos {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) (i : Fin n) :
    0 < posteriorCov Φ α β γ i i :=
  (posteriorCov_posDef Φ hα hβ hγ).diag_pos

/-- Exact completion of the square for the Gaussian log-likelihood plus SPP log-prior quadratic
exponent. -/
theorem posterior_completion_of_square {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    γ * ‖y - Φ.toEuclideanLin x‖ ^ 2 + ⟪x, (sppLambda α β).toEuclideanLin x⟫_ℝ =
      ⟪x - posteriorMean Φ y α β γ,
        (posteriorPrecision Φ α β γ).toEuclideanLin (x - posteriorMean Φ y α β γ)⟫_ℝ +
        (γ * ‖y‖ ^ 2 -
          ⟪posteriorMean Φ y α β γ,
            (posteriorPrecision Φ α β γ).toEuclideanLin (posteriorMean Φ y α β γ)⟫_ℝ) := by
  set P := posteriorPrecision Φ α β γ
  set μ := posteriorMean Φ y α β γ
  have hP : P.PosDef := posteriorPrecision_posDef Φ hα hβ hγ
  have hPsym : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hPmul : P * posteriorCov Φ α β γ = 1 := by
    rw [posteriorCov_def]
    exact Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hPμ : P.toEuclideanLin μ = γ • Φᵀ.toEuclideanLin y := by
    rw [show μ = γ • (posteriorCov Φ α β γ * Φᵀ).toEuclideanLin y from posteriorMean_def ..,
      map_smul, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hPmul, Matrix.one_mul]
  have hnorm : ‖y - Φ.toEuclideanLin x‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪Φ.toEuclideanLin x, y⟫_ℝ + ‖Φ.toEuclideanLin x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hquad_P : ⟪x, P.toEuclideanLin x⟫_ℝ =
      γ * ‖Φ.toEuclideanLin x‖ ^ 2 + ⟪x, (sppLambda α β).toEuclideanLin x⟫_ℝ := by
    rw [show P = γ • (Φᵀ * Φ) + sppLambda α β from posteriorPrecision_def ..,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, inner_toEuclideanLin_mul, real_inner_self_eq_norm_sq]
  have hcross_eq : ⟪x, P.toEuclideanLin μ⟫_ℝ = γ * ⟪Φ.toEuclideanLin x, y⟫_ℝ := by
    rw [hPμ, inner_smul_right, inner_toEuclideanLin_transpose]
  have hsym_cross : ⟪μ, P.toEuclideanLin x⟫_ℝ = ⟪x, P.toEuclideanLin μ⟫_ℝ :=
    (real_inner_comm _ _).trans (hPsym x μ)
  have hexp : ⟪x - μ, P.toEuclideanLin (x - μ)⟫_ℝ =
      ⟪x, P.toEuclideanLin x⟫_ℝ - 2 * ⟪x, P.toEuclideanLin μ⟫_ℝ + ⟪μ, P.toEuclideanLin μ⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_cross]; ring
  rw [hnorm, hexp, hquad_P, hcross_eq]; ring

/-- Bayes proportionality: the product of the Gaussian observation likelihood and SPP prior
density equals a positive `x`-independent constant times the conjugate multivariate Gaussian
posterior density `N(μ, Σ)`. -/
theorem posterior_density_proportional {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      obsLikelihoodPDFReal Φ γ x y * sppPriorPDFReal α β x =
        Z * multivariateGaussianPDFReal (posteriorMean Φ y α β γ)
          (posteriorCov Φ α β γ) x := by
  set P := posteriorPrecision Φ α β γ; set S := posteriorCov Φ α β γ
  set μ := posteriorMean Φ y α β γ; set Λ := sppLambda α β
  have hP : P.PosDef := posteriorPrecision_posDef Φ hα hβ hγ
  have hS : S.PosDef := posteriorCov_posDef Φ hα hβ hγ
  have hΛ : Λ.PosDef := sppLambda_posDef hα hβ
  have hSinv : S⁻¹ = P := by
    rw [show S = P⁻¹ from posteriorCov_def ..,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  have hΛinv_eq : Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α)) = Λ⁻¹ :=
    (inv_sppLambda_eq_diagonal_vecInv hα hβ).symm
  have hΛinv_inv : Λ⁻¹⁻¹ = Λ :=
    Matrix.nonsing_inv_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  have hdetΛinv_pos : 0 < Λ⁻¹.det := hΛ.inv.det_pos
  have hdetS_pos : 0 < S.det := hS.det_pos
  set c_obs : ℝ := (2 * Real.pi * γ⁻¹) ^ (-(m : ℝ) / 2)
  set c_prior : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Λ⁻¹.det ^ (-(1 : ℝ) / 2)
  set c_post : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_obs : 0 < c_obs := by positivity
  have hc_prior : 0 < c_prior := by positivity
  have hc_post : 0 < c_post := by positivity
  set E₀ : ℝ := -(γ * ‖y‖ ^ 2 - ⟪μ, P.toEuclideanLin μ⟫_ℝ) / 2
  refine ⟨c_obs * c_prior * Real.exp E₀ / c_post, by positivity, fun x ↦ ?_⟩
  have hobs : obsLikelihoodPDFReal Φ γ x y =
      c_obs * Real.exp (-(γ * ‖y - Φ.toEuclideanLin x‖ ^ 2) / 2) := by
    rw [obsLikelihoodPDFReal_def,
      multivariateGaussianPDFReal_smul_one (Φ.toEuclideanLin x) (inv_pos.mpr hγ) y]
    simp only [Fintype.card_fin]; congr 2; field_simp [hγ.ne']
  have hprior : sppPriorPDFReal α β x =
      c_prior * Real.exp (-⟪x, Λ.toEuclideanLin x⟫_ℝ / 2) := by
    rw [sppPriorPDFReal_def, hΛinv_eq, multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, sub_zero, hΛinv_inv, c_prior]
  have hpost : multivariateGaussianPDFReal μ S x =
      c_post * Real.exp (-⟪x - μ, P.toEuclideanLin (x - μ)⟫_ℝ / 2) := by
    rw [multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, hSinv, c_post]
  have hexp_eq :
      -(γ * ‖y - Φ.toEuclideanLin x‖ ^ 2) / 2 + -⟪x, Λ.toEuclideanLin x⟫_ℝ / 2 =
        E₀ + -⟪x - μ, P.toEuclideanLin (x - μ)⟫_ℝ / 2 := by
    have hsq := posterior_completion_of_square Φ y hα hβ hγ x
    dsimp only [E₀]; linarith
  rw [hobs, hprior, hpost]
  calc c_obs * Real.exp (-(γ * ‖y - Φ.toEuclideanLin x‖ ^ 2) / 2) *
        (c_prior * Real.exp (-⟪x, Λ.toEuclideanLin x⟫_ℝ / 2))
      = c_obs * c_prior *
          (Real.exp (-(γ * ‖y - Φ.toEuclideanLin x‖ ^ 2) / 2) *
            Real.exp (-⟪x, Λ.toEuclideanLin x⟫_ℝ / 2)) := by ring
    _ = c_obs * c_prior *
          (Real.exp E₀ * Real.exp (-⟪x - μ, P.toEuclideanLin (x - μ)⟫_ℝ / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
    _ = c_obs * c_prior * Real.exp E₀ / c_post *
          (c_post * Real.exp (-⟪x - μ, P.toEuclideanLin (x - μ)⟫_ℝ / 2)) := by
        field_simp [hc_post.ne']

/-- Measure-theoretic Bayes conjugacy: the Gibbs posterior of the SPP Gaussian prior under the
anisotropic Gaussian potential with covariance `γ⁻¹ I_m` and forward map `Φ` equals
`multivariateGaussian (posteriorMean Φ y α β γ) (posteriorCov Φ α β γ)`. -/
theorem gibbsPosterior_sppPrior_eq_multivariateGaussian {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    ProbabilityTheory.gibbsPosterior (sppPriorMeasure α β)
        (ProbabilityTheory.anisotropicGaussianPotential
          (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) Φ.toEuclideanLin y) =
      ProbabilityTheory.multivariateGaussian
        (posteriorMean Φ y α β γ) (posteriorCov Φ α β γ) := by
  set R : Matrix (Fin m) (Fin m) ℝ := γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)
  set V : EuclideanSpace ℝ (Fin n) → ℝ := anisotropicGaussianPotential R Φ.toEuclideanLin y
  set π₀ : Measure (EuclideanSpace ℝ (Fin n)) := sppPriorMeasure α β
  set Λ := sppLambda α β; set S := posteriorCov Φ α β γ; set μ := posteriorMean Φ y α β γ
  have hR : R.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hγ)
  have hΛinv : Λ⁻¹.PosDef := (sppLambda_posDef hα hβ).inv
  have hS : S.PosDef := posteriorCov_posDef Φ hα hβ hγ
  have hΛinv_eq : Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α)) = Λ⁻¹ :=
    (inv_sppLambda_eq_diagonal_vecInv hα hβ).symm
  have hπ₀_eq : π₀ = multivariateGaussian 0 Λ⁻¹ := by
    rw [show π₀ = sppPriorMeasure α β from rfl, sppPriorMeasure_def, hΛinv_eq]
  have hΦ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Φ.toEuclideanLin x) :=
    (LinearMap.continuous_of_finiteDimensional Φ.toEuclideanLin).measurable
  have hV_meas : Measurable V := measurable_anisotropicGaussianPotential R hΦ_meas y
  have hprob_π₀ : IsProbabilityMeasure π₀ := by rw [hπ₀_eq]; infer_instance
  have : IsProbabilityMeasure (gibbsPosterior π₀ V) :=
    isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hR.posSemidef hΦ_meas y
  have hZ_pos : 0 < gibbsPartition π₀ V :=
    gibbsPartition_anisotropicGaussianPotential_pos hR.posSemidef hΦ_meas y
  obtain ⟨Z, hZ_prop_pos, hprop⟩ := posterior_density_proportional Φ y hα hβ hγ
  set c_obs : ℝ := (2 * Real.pi * γ⁻¹) ^ (-(m : ℝ) / 2)
  have hc_obs : 0 < c_obs := by positivity
  set c : ℝ := (gibbsPartition π₀ V)⁻¹ * c_obs⁻¹ * Z
  have hc_nn : 0 ≤ c := by positivity
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      V x = γ * ‖y - Φ.toEuclideanLin x‖ ^ 2 / 2 := fun x ↦ by
    rw [show V x = 2⁻¹ * ⟪y - Φ.toEuclideanLin x,
      R⁻¹.toEuclideanLin (y - Φ.toEuclideanLin x)⟫_ℝ from
        anisotropicGaussianPotential_apply R Φ.toEuclideanLin y x]
    have hRinv : R⁻¹ = γ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [show R = γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) from rfl,
        inv_smul_one_fin (inv_ne_zero hγ.ne'), inv_inv]
    rw [hRinv, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hdens_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF 0 Λ⁻¹ x * ENNReal.ofReal (gibbsDensity π₀ V x) =
        ENNReal.ofReal c * multivariateGaussianPDF μ S x := fun x ↦ by
    have hp_nn : 0 ≤ multivariateGaussianPDFReal 0 Λ⁻¹ x :=
      multivariateGaussianPDFReal_nonneg _ _ _
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only; rw [← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hc_nn]; congr 1
    have hobs : obsLikelihoodPDFReal Φ γ x y = c_obs * Real.exp (-V x) := by
      rw [obsLikelihoodPDFReal_def,
        multivariateGaussianPDFReal_smul_one (Φ.toEuclideanLin x) (inv_pos.mpr hγ) y, hV_eq]
      simp only [Fintype.card_fin]; congr 2; field_simp [hγ.ne']
    have hpx := hprop x
    rw [hobs, sppPriorPDFReal_def, hΛinv_eq] at hpx
    rw [gibbsDensity_apply]
    calc multivariateGaussianPDFReal 0 Λ⁻¹ x * ((gibbsPartition π₀ V)⁻¹ * Real.exp (-V x))
        = (gibbsPartition π₀ V)⁻¹ * c_obs⁻¹ *
            (c_obs * Real.exp (-V x) * multivariateGaussianPDFReal 0 Λ⁻¹ x) := by
          field_simp [hc_obs.ne']
      _ = c * multivariateGaussianPDFReal μ S x := by rw [hpx]; dsimp only [c]; ring
  have hπ₀_wd : π₀ = volume.withDensity (multivariateGaussianPDF 0 Λ⁻¹) := by
    rw [hπ₀_eq]; exact multivariateGaussian_eq_withDensity hΛinv 0
  have hmeas_eq : gibbsPosterior π₀ V = ENNReal.ofReal c • multivariateGaussian μ S := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    calc π₀.withDensity (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ V x))
        = (volume.withDensity (multivariateGaussianPDF 0 Λ⁻¹)).withDensity
            (fun x ↦ ENNReal.ofReal (gibbsDensity π₀ V x)) := by rw [hπ₀_wd]
      _ = volume.withDensity (fun x ↦
            multivariateGaussianPDF 0 Λ⁻¹ x * ENNReal.ofReal (gibbsDensity π₀ V x)) :=
          (withDensity_mul _ (measurable_multivariateGaussianPDF _ _)
            (measurable_gibbsDensity π₀ hV_meas).ennreal_ofReal).symm
      _ = volume.withDensity (fun x ↦ ENNReal.ofReal c * multivariateGaussianPDF μ S x) :=
          withDensity_congr_ae (ae_of_all _ fun x ↦ hdens_eq x)
      _ = ENNReal.ofReal c • multivariateGaussian μ S := by
          rw [multivariateGaussian_eq_withDensity hS μ]
          ext s hs
          rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
            lintegral_const_mul _ (measurable_multivariateGaussianPDF μ S)]
  have huniv : ENNReal.ofReal c = 1 := by
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν Set.univ) hmeas_eq
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using h1.symm
  rw [hmeas_eq, huniv, one_smul]

/-- Every nondegenerate multivariate Gaussian density attains its global maximum uniquely at its
mean `m`. -/
theorem multivariateGaussianPDFReal_le_at_mean {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal m S x ≤ multivariateGaussianPDFReal m S m ∧
      (multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal m S m ↔ x = m) := by
  have hSinv : S⁻¹.PosDef := hS.inv
  have hdet : 0 < S.det := hS.det_pos
  have hc : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by positivity
  have hdot : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ =
      star (x - m).ofLp ⬝ᵥ S⁻¹ *ᵥ (x - m).ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, star_trivial]
    change (S⁻¹ *ᵥ (x - m).ofLp) i * (x - m).ofLp i =
      (x - m).ofLp i * (S⁻¹ *ᵥ (x - m).ofLp) i
    ring
  have hinner_nn : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ := by
    rw [hdot]
    exact hSinv.posSemidef.dotProduct_mulVec_nonneg (x - m).ofLp
  have hinner_eq_zero : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ = 0 ↔ x = m := by
    constructor
    · intro h
      by_contra hne
      have hsub : (x - m).ofLp ≠ 0 :=
        fun h0 ↦ hne (sub_eq_zero.mp (by ext i; exact congr_fun h0 i))
      have hpos := hSinv.dotProduct_mulVec_pos hsub
      rw [hdot] at h
      exact hpos.ne' h
    · intro h
      subst h
      simp
  rw [multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_self, map_zero, inner_zero_right, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  refine ⟨mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  rw [mul_eq_left₀ hc.ne', Real.exp_eq_one_iff]
  constructor
  · intro h
    exact hinner_eq_zero.mp (by linarith)
  · intro h
    rw [hinner_eq_zero.mpr h]
    ring

/-- MAP optimality: the posterior mean `μ = γ Σ Φᵀ y` is the unique global maximizer of the
unnormalized posterior density `p(y | x, γ) p(x | α, β)`. -/
theorem posteriorMean_is_unique_MAP {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    obsLikelihoodPDFReal Φ γ x y * sppPriorPDFReal α β x ≤
        obsLikelihoodPDFReal Φ γ (posteriorMean Φ y α β γ) y *
          sppPriorPDFReal α β (posteriorMean Φ y α β γ) ∧
      (obsLikelihoodPDFReal Φ γ x y * sppPriorPDFReal α β x =
        obsLikelihoodPDFReal Φ γ (posteriorMean Φ y α β γ) y *
          sppPriorPDFReal α β (posteriorMean Φ y α β γ) ↔
        x = posteriorMean Φ y α β γ) := by
  obtain ⟨Z, hZ, hprop⟩ := posterior_density_proportional Φ y hα hβ hγ
  have hS : (posteriorCov Φ α β γ).PosDef := posteriorCov_posDef Φ hα hβ hγ
  have hmax := multivariateGaussianPDFReal_le_at_mean (posteriorMean Φ y α β γ) hS x
  rw [hprop x, hprop (posteriorMean Φ y α β γ)]
  exact ⟨mul_le_mul_of_nonneg_left hmax.1 hZ.le, by rw [mul_right_inj' hZ.ne', hmax.2]⟩

/-- Woodbury covariance identity:
`(γ Φᵀ Φ + Λ)⁻¹ = Λ⁻¹ - Λ⁻¹ Φᵀ (γ⁻¹ I_m + Φ Λ⁻¹ Φᵀ)⁻¹ Φ Λ⁻¹`. -/
theorem posteriorCov_eq_woodbury {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    posteriorCov Φ α β γ =
      (sppLambda α β)⁻¹ -
        (sppLambda α β)⁻¹ * Φᵀ *
          (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Φ * (sppLambda α β)⁻¹ * Φᵀ)⁻¹ *
            Φ * (sppLambda α β)⁻¹ := by
  have hΛ : (sppLambda α β).PosDef := sppLambda_posDef hα hβ
  have hQ : (γ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
  have hQinv : (γ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := inv_smul_one_fin hγ.ne'
  have hP_eq : posteriorPrecision Φ α β γ =
      sppLambda α β + Φᴴ * (γ • (1 : Matrix (Fin m) (Fin m) ℝ)) * Φ := by
    rw [posteriorPrecision_def, add_comm]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
  rw [posteriorCov_def, hP_eq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hQinv] using hΛ.woodbury_inv_eq_sub hQ Φ

/-- Woodbury posterior mean identity (direct substitution of the Woodbury covariance into
`μ = γ Σ Φᵀ y`):
`μ = γ (Λ⁻¹ - Λ⁻¹ Φᵀ (γ⁻¹ I_m + Φ Λ⁻¹ Φᵀ)⁻¹ Φ Λ⁻¹) Φᵀ y`. -/
theorem posteriorMean_eq_woodbury {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    posteriorMean Φ y α β γ =
      γ • (((sppLambda α β)⁻¹ -
        (sppLambda α β)⁻¹ * Φᵀ *
          (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Φ * (sppLambda α β)⁻¹ * Φᵀ)⁻¹ *
            Φ * (sppLambda α β)⁻¹) * Φᵀ).toEuclideanLin y := by
  rw [posteriorMean_def, posteriorCov_eq_woodbury Φ hα hβ hγ]

/-- Simplified Woodbury capacitance form of the posterior mean:
`μ = Λ⁻¹ Φᵀ (γ⁻¹ I_m + Φ Λ⁻¹ Φᵀ)⁻¹ y`, showing that computing the posterior mean requires
inverting only the `m × m` capacitance matrix `γ⁻¹ I_m + Φ Λ⁻¹ Φᵀ`. -/
theorem posteriorMean_eq_woodbury_capacitance {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (hγ : 0 < γ) :
    posteriorMean Φ y α β γ =
      ((sppLambda α β)⁻¹ * Φᵀ *
        (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
          Φ * (sppLambda α β)⁻¹ * Φᵀ)⁻¹).toEuclideanLin y := by
  set Λ := sppLambda α β
  set C : Matrix (Fin m) (Fin m) ℝ :=
    γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Φ * Λ⁻¹ * Φᵀ
  have hΛ : Λ.PosDef := sppLambda_posDef hα hβ
  have hQ : (γ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
  have hQinv : (γ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := inv_smul_one_fin hγ.ne'
  have hC_pos : C.PosDef := by
    simpa only [C, hQinv, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΛ.woodbury_capacitance_posDef hQ Φ
  have hC_mul : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_pos.det_pos.ne')
  have hΛ_mul : Λ * Λ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  have hP_pos : (posteriorPrecision Φ α β γ).PosDef := posteriorPrecision_posDef Φ hα hβ hγ
  have hS_mul_P : posteriorCov Φ α β γ * posteriorPrecision Φ α β γ = 1 := by
    rw [posteriorCov_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP_pos.det_pos.ne')
  have hP_mul : posteriorPrecision Φ α β γ * (Λ⁻¹ * Φᵀ * C⁻¹) = γ • Φᵀ := by
    rw [posteriorPrecision_def, Matrix.add_mul]
    change (γ • (Φᵀ * Φ)) * (Λ⁻¹ * Φᵀ * C⁻¹) + Λ * (Λ⁻¹ * Φᵀ * C⁻¹) = γ • Φᵀ
    have h1 : Λ * (Λ⁻¹ * Φᵀ * C⁻¹) = Φᵀ * C⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hΛ_mul, Matrix.one_mul]
    have h2 : (γ • (Φᵀ * Φ)) * (Λ⁻¹ * Φᵀ * C⁻¹) =
        γ • (Φᵀ * (Φ * Λ⁻¹ * Φᵀ) * C⁻¹) := by
      rw [Matrix.smul_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    have h3 : Φᵀ * C⁻¹ = γ • (Φᵀ * (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C⁻¹) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hγ.ne',
        one_smul]
    rw [h2, h1, h3, ← smul_add]
    congr 1
    calc Φᵀ * (Φ * Λ⁻¹ * Φᵀ) * C⁻¹ + Φᵀ * (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C⁻¹
        = Φᵀ * ((γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Φ * Λ⁻¹ * Φᵀ) * C⁻¹) := by
          rw [add_comm, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_assoc]
      _ = Φᵀ := by
          rw [show γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + Φ * Λ⁻¹ * Φᵀ = C from rfl,
            hC_mul, Matrix.mul_one]
  have hmat : γ • (posteriorCov Φ α β γ * Φᵀ) = Λ⁻¹ * Φᵀ * C⁻¹ := by
    calc γ • (posteriorCov Φ α β γ * Φᵀ)
        = posteriorCov Φ α β γ * (γ • Φᵀ) := by rw [Matrix.mul_smul]
      _ = posteriorCov Φ α β γ * (posteriorPrecision Φ α β γ * (Λ⁻¹ * Φᵀ * C⁻¹)) := by
          rw [hP_mul]
      _ = (posteriorCov Φ α β γ * posteriorPrecision Φ α β γ) * (Λ⁻¹ * Φᵀ * C⁻¹) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Λ⁻¹ * Φᵀ * C⁻¹ := by rw [hS_mul_P, Matrix.one_mul]
  rw [posteriorMean_def, ← LinearMap.smul_apply, ← map_smul, hmat]

/-! ### Section IV: Complete-Data Joint Decoupling & Exact Gaussian E-Step Expectations -/

/-- Complete-data SPP-SBL joint density
`p(y, x, α, β, γ) = p(y | x, γ) p(x | α, β) p(α) p(β) p(γ)`. -/
noncomputable def sppCompleteJointPDFReal {m n : ℕ} (a b c d g h : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (θ : (Fin n → ℝ) × (Fin (n - 1) → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  obsLikelihoodPDFReal Φ θ.2.2 x y * sppPriorPDFReal θ.1 θ.2.1 x *
    alphaPriorPDFReal a b θ.1 * betaPriorPDFReal c d θ.2.1 * gammaPriorPDFReal g h θ.2.2

/-- Definitional unfolding of `sppCompleteJointPDFReal`. -/
theorem sppCompleteJointPDFReal_def {m n : ℕ} (a b c d g h : ℝ)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sppCompleteJointPDFReal a b c d g h Φ y (α, β, γ) x =
      obsLikelihoodPDFReal Φ γ x y * sppPriorPDFReal α β x *
        alphaPriorPDFReal a b α * betaPriorPDFReal c d β * gammaPriorPDFReal g h γ := by rfl

/-- Additive decoupling of the complete-data log-joint density (`\eqref{prop}`):
`log p(y, x, α, β, γ)` splits into an `(α, β)`-dependent term
`log p(x | α, β) + log p(α) + log p(β)` and a `γ`-dependent term
`log p(γ) + log p(y | x, γ)`. -/
theorem log_sppCompleteJointPDFReal_decouple {m n : ℕ} {a b c d g h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h)
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ} {γ : ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.log (sppCompleteJointPDFReal a b c d g h Φ y (α, β, γ) x) =
      (Real.log (sppPriorPDFReal α β x) + Real.log (alphaPriorPDFReal a b α) +
        Real.log (betaPriorPDFReal c d β)) +
      (Real.log (gammaPriorPDFReal g h γ) + Real.log (obsLikelihoodPDFReal Φ γ x y)) := by
  have hobs : 0 < obsLikelihoodPDFReal Φ γ x y := by
    rw [obsLikelihoodPDFReal_def]
    exact multivariateGaussianPDFReal_pos ((Matrix.PosDef.one.smul (inv_pos.mpr hγ)).det_pos) _ _
  have hspp : 0 < sppPriorPDFReal α β x := by
    rw [sppPriorPDFReal_def]
    have hdiag : (Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α))).PosDef := by
      rw [← inv_sppLambda_eq_diagonal_vecInv hα (fun j ↦ (hβ j).le)]
      exact (sppLambda_posDef hα (fun j ↦ (hβ j).le)).inv
    exact multivariateGaussianPDFReal_pos hdiag.det_pos _ _
  have hαp : 0 < alphaPriorPDFReal a b α := by
    rw [alphaPriorPDFReal_def]
    exact Finset.prod_pos fun i _ ↦ gammaPDFReal_pos ha hb (hα i)
  have hβp : 0 < betaPriorPDFReal c d β := by
    rw [betaPriorPDFReal_def]
    exact Finset.prod_pos fun j _ ↦ gammaPDFReal_pos hc hd (hβ j)
  have hγp : 0 < gammaPriorPDFReal g h γ := by
    rw [gammaPriorPDFReal_def]
    exact gammaPDFReal_pos hg hh hγ
  rw [sppCompleteJointPDFReal_def,
    Real.log_mul (mul_pos (mul_pos (mul_pos hobs hspp) hαp) hβp).ne' hγp.ne',
    Real.log_mul (mul_pos (mul_pos hobs hspp) hαp).ne' hβp.ne',
    Real.log_mul (mul_pos hobs hspp).ne' hαp.ne',
    Real.log_mul hobs.ne' hspp.ne']
  ring

/-- Second-order coordinate moment under `N(μ, S)` with `S` positive semidefinite:
`E[x_i²] = μ_i² + S_{ii}`. -/
theorem integral_sq_coord_multivariateGaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n), (x i) ^ 2 ∂multivariateGaussian μ S =
      (μ i) ^ 2 + S i i := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.single i i (1 : ℝ)
  have hB : B.IsHermitian := by
    ext j k
    simp only [B, Matrix.conjTranspose_apply, star_trivial, Matrix.single_apply]
    by_cases h1 : i = k ∧ i = j
    · simp [h1.1, h1.2.symm]
    · have h2 : ¬ (i = j ∧ i = k) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      (x i) ^ 2 = ⟪x - 0, B.toEuclideanLin (x - 0)⟫_ℝ := fun x ↦ by
    rw [sub_zero, PiLp.inner_apply]
    have hlin : ∀ j : Fin n, (B.toEuclideanLin x).ofLp j = if j = i then x.ofLp i else 0 := by
      intro j
      change (B *ᵥ x.ofLp) j = if j = i then x.ofLp i else 0
      rw [Matrix.mulVec, dotProduct]
      by_cases hji : j = i
      · subst hji; simp [B, Matrix.single_apply]
      · simp [B, hji, Ne.symm hji]
    simp only [RCLike.inner_apply, conj_trivial]
    simp_rw [hlin]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (x i) ^ 2 = x i * x i; ring
  have htr : (B * S).trace = S i i := by
    rw [Matrix.trace]
    have hmul : ∀ j : Fin n, Matrix.diag (B * S) j = if j = i then S i i else 0 := fun j ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      by_cases hji : j = i
      · subst hji; simp [B, Matrix.single_apply]
      · simp [B, hji, Ne.symm hji]
    simp_rw [hmul]; simp
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  rw [integral_congr_ae (Filter.Eventually.of_forall hquad),
    integral_inner_toEuclideanLin_sub_eq_trace_add hmem hB 0,
    covMatrix_multivariateGaussian μ hS, integral_id_multivariateGaussian, htr, ← hquad μ]
  ring

/-- Expected log SPP prior density under `N(μ, S)`:
`E[log p(x | α, β)] = (1/2) ∑_i (log (T_SPP α)_i - (T_SPP α)_i (μ_i² + S_{ii})) - (n/2) log(2π)`. -/
theorem integral_log_sppPriorPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.log (sppPriorPDFReal α β x) ∂multivariateGaussian μ S =
      (1 / 2 : ℝ) * ∑ i : Fin n,
          (Real.log (sppPrecision α β i) - sppPrecision α β i * ((μ i) ^ 2 + S i i)) -
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) := by
  set Λ := sppLambda α β
  have hΛ : Λ.PosDef := sppLambda_posDef hα hβ
  have hΛinv_eq : Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α)) = Λ⁻¹ :=
    (inv_sppLambda_eq_diagonal_vecInv hα hβ).symm
  have hΛinv_inv : Λ⁻¹⁻¹ = Λ :=
    Matrix.nonsing_inv_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  have hdet_eq : Λ⁻¹.det = ∏ i : Fin n, (sppPrecision α β i)⁻¹ := by
    rw [← hΛinv_eq, Matrix.det_diagonal]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [vecInv_apply, couplingMatrixSPP_mulVec]
  have hlog_det : Real.log (Λ⁻¹.det) = -∑ i : Fin n, Real.log (sppPrecision α β i) := by
    rw [hdet_eq, Real.log_prod (fun i _ ↦ inv_ne_zero (sppPrecision_pos hα hβ i).ne')]
    simp_rw [Real.log_inv, Finset.sum_neg_distrib]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.log (sppPriorPDFReal α β x) =
        (-(n : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (sppPrecision α β i)) -
        (1 / 2 : ℝ) * ⟪x - 0, Λ.toEuclideanLin (x - 0)⟫_ℝ := fun x ↦ by
    rw [sppPriorPDFReal_def, hΛinv_eq, multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, sub_zero, hΛinv_inv]
    have h1 : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
    have h2 : 0 < Λ⁻¹.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hΛ.inv.det_pos _
    have h3 : 0 < Real.exp (-⟪x, Λ.toEuclideanLin x⟫_ℝ / 2) := Real.exp_pos _
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_rpow (by positivity), Real.log_rpow hΛ.inv.det_pos, Real.log_exp, hlog_det]; ring
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ⟪x - 0, Λ.toEuclideanLin (x - 0)⟫_ℝ) (multivariateGaussian μ S) :=
    (integrable_inner_toEuclideanLin_sub_of_memLp_two hmem Λ 0).const_mul _
  have htr : (Λ * S).trace = ∑ i : Fin n, sppPrecision α β i * S i i := by
    rw [show Λ = Matrix.diagonal (sppPrecision α β) from sppLambda_eq_diagonal_sppPrecision α β,
      Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hquad_μ : ⟪μ - 0, Λ.toEuclideanLin (μ - 0)⟫_ℝ =
      ∑ i : Fin n, sppPrecision α β i * (μ i) ^ 2 := by
    rw [sub_zero, show Λ = Matrix.diagonal (sppPrecision α β) from
      sppLambda_eq_diagonal_sppPrecision α β, inner_toEuclideanLin_diagonal]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_inner_toEuclideanLin_sub_eq_trace_add hmem hΛ.isHermitian 0,
    covMatrix_multivariateGaussian μ hS, integral_id_multivariateGaussian, htr, hquad_μ]
  have hsum_eq : ∑ i : Fin n,
      (Real.log (sppPrecision α β i) - sppPrecision α β i * ((μ i) ^ 2 + S i i)) =
      (∑ i : Fin n, Real.log (sppPrecision α β i)) -
        ((∑ i : Fin n, sppPrecision α β i * S i i) +
          ∑ i : Fin n, sppPrecision α β i * (μ i) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum_eq]; ring

private lemma log_gammaPDFReal_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (gammaPDFReal a b x) =
      a * Real.log b - Real.log (Real.Gamma a) + (a - 1) * Real.log x - b * x := by
  rw [gammaPDFReal_of_nonneg hx.le]
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have h1 : 0 < b ^ a / Real.Gamma a := by positivity
  have h2 : 0 < x ^ (a - 1) := Real.rpow_pos_of_pos hx _
  have h3 : 0 < Real.exp (-(b * x)) := Real.exp_pos _
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_div (Real.rpow_pos_of_pos hb a).ne' hΓ.ne',
    Real.log_rpow hb, Real.log_rpow hx, Real.log_exp]
  ring

/-- Integrability of `x ↦ log p(x | α, β)` under any multivariate Gaussian measure `N(μ, S)`. -/
theorem integrable_log_sppPriorPDFReal {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (sppPriorPDFReal α β x))
      (multivariateGaussian μ S) := by
  set Λ := sppLambda α β
  have hΛ : Λ.PosDef := sppLambda_posDef hα hβ
  have hΛinv_eq : Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α)) = Λ⁻¹ :=
    (inv_sppLambda_eq_diagonal_vecInv hα hβ).symm
  have hΛinv_inv : Λ⁻¹⁻¹ = Λ :=
    Matrix.nonsing_inv_nonsing_inv Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (sppPriorPDFReal α β x)) =
      fun x ↦ (-(n : ℝ) / 2 * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log Λ⁻¹.det) -
        (1 / 2 : ℝ) * ⟪x - 0, Λ.toEuclideanLin (x - 0)⟫_ℝ := funext fun x ↦ by
    rw [sppPriorPDFReal_def, hΛinv_eq, multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, sub_zero, hΛinv_inv]
    have h1 : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := by positivity
    have h2 : 0 < Λ⁻¹.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hΛ.inv.det_pos _
    have h3 : 0 < Real.exp (-⟪x, Λ.toEuclideanLin x⟫_ℝ / 2) := Real.exp_pos _
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_rpow (by positivity), Real.log_rpow hΛ.inv.det_pos, Real.log_exp]; ring
  rw [hpt]
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  exact (integrable_const _).sub
    ((integrable_inner_toEuclideanLin_sub_of_memLp_two hmem Λ 0).const_mul _)

/-- Exact derivation of `qAlphaBeta` (`\eqref{Q_split1}` to `\eqref{Q1 final}`):
under `N(μ, S)`, `E[log p(x | α, β) + log p(α) + log p(β)]` equals
`qAlphaBeta a b c d (fun i ↦ (μ i)² + S_{ii}) α β` plus an explicit `(α, β)`-independent
normalizing constant. -/
theorem integral_log_sppPrior_add_alphaBetaPrior {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        (Real.log (sppPriorPDFReal α β x) + Real.log (alphaPriorPDFReal a b α) +
          Real.log (betaPriorPDFReal c d β)) ∂multivariateGaussian μ S =
      qAlphaBeta a b c d (fun i ↦ (μ i) ^ 2 + S i i) α β +
        ((n : ℝ) * (a * Real.log b - Real.log (Real.Gamma a)) +
          ((n - 1 : ℕ) : ℝ) * (c * Real.log d - Real.log (Real.Gamma c)) -
          ((n : ℝ) / 2) * Real.log (2 * Real.pi)) := by
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hβ j).le
  have hlog_α : Real.log (alphaPriorPDFReal a b α) =
      (n : ℝ) * (a * Real.log b - Real.log (Real.Gamma a)) +
        ∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i) := by
    rw [alphaPriorPDFReal_def, Real.log_prod (fun i _ ↦ (gammaPDFReal_pos ha hb (hα i)).ne')]
    simp_rw [log_gammaPDFReal_eq ha hb (hα _)]
    have hsplit : ∑ i : Fin n,
        (a * Real.log b - Real.log (Real.Gamma a) + (a - 1) * Real.log (α i) - b * α i) =
        (∑ _i : Fin n, (a * Real.log b - Real.log (Real.Gamma a))) +
          ∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hlog_β : Real.log (betaPriorPDFReal c d β) =
      ((n - 1 : ℕ) : ℝ) * (c * Real.log d - Real.log (Real.Gamma c)) +
        ∑ j : Fin (n - 1), ((c - 1) * Real.log (β j) - d * β j) := by
    rw [betaPriorPDFReal_def, Real.log_prod (fun j _ ↦ (gammaPDFReal_pos hc hd (hβ j)).ne')]
    simp_rw [log_gammaPDFReal_eq hc hd (hβ _)]
    have hsplit : ∑ j : Fin (n - 1),
        (c * Real.log d - Real.log (Real.Gamma c) + (c - 1) * Real.log (β j) - d * β j) =
        (∑ _j : Fin (n - 1), (c * Real.log d - Real.log (Real.Gamma c))) +
          ∑ j : Fin (n - 1), ((c - 1) * Real.log (β j) - d * β j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (sppPriorPDFReal α β x))
      (multivariateGaussian μ S) := integrable_log_sppPriorPDFReal μ S hα hβ_nn
  have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.log (sppPriorPDFReal α β x) + Real.log (alphaPriorPDFReal a b α) +
        Real.log (betaPriorPDFReal c d β)) =
      fun x ↦ Real.log (sppPriorPDFReal α β x) +
        (Real.log (alphaPriorPDFReal a b α) + Real.log (betaPriorPDFReal c d β)) :=
    funext fun _ ↦ by ring
  rw [hpt, integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_log_sppPriorPDFReal μ hS hα hβ_nn, hlog_α, hlog_β, qAlphaBeta_def]
  have hcomb : (1 / 2 : ℝ) * ∑ i : Fin n,
        (Real.log (sppPrecision α β i) - sppPrecision α β i * ((μ i) ^ 2 + S i i)) +
      ∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i) =
      ∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i -
        (1 / 2 : ℝ) * sppPrecision α β i * ((μ i) ^ 2 + S i i) +
        (1 / 2 : ℝ) * Real.log (sppPrecision α β i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma norm_sq_sub_toEuclideanLin_eq {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖y - Φ.toEuclideanLin x‖ ^ 2 =
      ‖y‖ ^ 2 - (2 : ℝ) * ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ +
        ⟪x - 0, (Φᵀ * Φ).toEuclideanLin (x - 0)⟫_ℝ := by
  have hcross : ⟪y, Φ.toEuclideanLin x⟫_ℝ = ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]
  rw [norm_sub_sq_real, sub_zero, inner_toEuclideanLin_mul, real_inner_self_eq_norm_sq, hcross]

/-- Expected squared residual norm under `N(μ, S)`:
`E[‖y - Φ x‖²] = ‖y - Φ μ‖² + tr(S Φᵀ Φ)`. -/
theorem integral_norm_sq_sub_mulVec_multivariateGaussian {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖y - Φ.toEuclideanLin x‖ ^ 2 ∂multivariateGaussian μ S =
      ‖y - Φ.toEuclideanLin μ‖ ^ 2 + (S * (Φᵀ * Φ)).trace := by
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  have hGram : (Φᵀ * Φ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Φ).isHermitian
  have hlin_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) * ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ) (multivariateGaussian μ S) :=
    ((hmem.integrable one_le_two).const_inner (𝕜 := ℝ) (Φᵀ.toEuclideanLin y)).const_mul (2 : ℝ)
  have hquad_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ⟪x - 0, (Φᵀ * Φ).toEuclideanLin (x - 0)⟫_ℝ) (multivariateGaussian μ S) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hmem (Φᵀ * Φ) 0
  have hlin_val : ∫ x : EuclideanSpace ℝ (Fin n), ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ
      ∂multivariateGaussian μ S = ⟪Φ.toEuclideanLin μ, y⟫_ℝ := by
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (multivariateGaussian μ S) :=
      hmem.integrable one_le_two
    rw [integral_inner hi, integral_id_multivariateGaussian,
      real_inner_comm, inner_toEuclideanLin_transpose]
  rw [integral_congr_ae (Filter.Eventually.of_forall (norm_sq_sub_toEuclideanLin_eq Φ y)),
    integral_add (f := fun x ↦ ‖y‖ ^ 2 - (2 : ℝ) * ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ)
      ((integrable_const _).sub hlin_int) hquad_int,
    integral_sub (f := fun _ ↦ ‖y‖ ^ 2) (integrable_const _) hlin_int,
    integral_const, probReal_univ, one_smul, integral_const_mul, hlin_val,
    integral_inner_toEuclideanLin_sub_eq_trace_add hmem hGram 0,
    covMatrix_multivariateGaussian μ hS, integral_id_multivariateGaussian, sub_zero,
    inner_toEuclideanLin_mul, real_inner_self_eq_norm_sq, Matrix.trace_mul_comm,
    norm_sub_sq_real, real_inner_comm y (Φ.toEuclideanLin μ)]
  ring

/-- Integrability of `x ↦ log p(y | x, γ)` under any multivariate Gaussian measure `N(μ, S)`. -/
theorem integrable_log_obsLikelihoodPDFReal {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (obsLikelihoodPDFReal Φ γ x y))
      (multivariateGaussian μ S) := by
  have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (obsLikelihoodPDFReal Φ γ x y)) =
      fun x ↦ ((m : ℝ) / 2 * Real.log γ - ((m : ℝ) / 2) * Real.log (2 * Real.pi)) -
        (γ / 2) * ‖y - Φ.toEuclideanLin x‖ ^ 2 := funext fun x ↦ by
    rw [obsLikelihoodPDFReal_def,
      multivariateGaussianPDFReal_smul_one (Φ.toEuclideanLin x) (inv_pos.mpr hγ) y]
    simp only [Fintype.card_fin]
    have h1 : 0 < (2 * Real.pi * γ⁻¹) ^ (-(m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.exp (-‖y - Φ.toEuclideanLin x‖ ^ 2 / (2 * γ⁻¹)) := Real.exp_pos _
    rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (inv_pos.mpr hγ).ne', Real.log_inv, Real.log_exp]
    have hdiv : -‖y - Φ.toEuclideanLin x‖ ^ 2 / (2 * γ⁻¹) =
        -(γ / 2) * ‖y - Φ.toEuclideanLin x‖ ^ 2 := by field_simp [hγ.ne']
    rw [hdiv]; ring
  rw [hpt]
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖y - Φ.toEuclideanLin x‖ ^ 2) (multivariateGaussian μ S) := by
    rw [show (fun x ↦ ‖y - Φ.toEuclideanLin x‖ ^ 2) = fun x ↦
      ‖y‖ ^ 2 - (2 : ℝ) * ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ +
        ⟪x - 0, (Φᵀ * Φ).toEuclideanLin (x - 0)⟫_ℝ from
      funext (norm_sq_sub_toEuclideanLin_eq Φ y)]
    exact ((integrable_const _).sub
      (((hmem.integrable one_le_two).const_inner (𝕜 := ℝ) (Φᵀ.toEuclideanLin y)).const_mul
        (2 : ℝ))).add (integrable_inner_toEuclideanLin_sub_of_memLp_two hmem (Φᵀ * Φ) 0)
  exact (integrable_const _).sub (hnorm_int.const_mul _)

/-! ### Section IV: Noise Precision `γ`-Update & Formalization Notes -/

/-- Exact expected noise-precision log-joint `E[log p(γ) + log p(y | x, γ)]` under `N(μ, S)`:
equals `qGammaTrue m g h (‖y - Φ μ‖² + tr(S Φᵀ Φ)) γ` plus a `γ`-independent constant. -/
theorem integral_log_gammaPrior_add_obsLikelihood {m n : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {g h γ : ℝ} (hg : 0 < g) (hh : 0 < h) (hγ : 0 < γ) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        (Real.log (gammaPriorPDFReal g h γ) + Real.log (obsLikelihoodPDFReal Φ γ x y))
        ∂multivariateGaussian μ S =
      qGammaTrue m g h (‖y - Φ.toEuclideanLin μ‖ ^ 2 + (S * (Φᵀ * Φ)).trace) γ +
        (g * Real.log h - Real.log (Real.Gamma g) - ((m : ℝ) / 2) * Real.log (2 * Real.pi)) := by
  have hlog_gamma : Real.log (gammaPriorPDFReal g h γ) =
      g * Real.log h - Real.log (Real.Gamma g) + (g - 1) * Real.log γ - h * γ := by
    rw [gammaPriorPDFReal_def]; exact log_gammaPDFReal_eq hg hh hγ
  have hlog_obs : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.log (obsLikelihoodPDFReal Φ γ x y) =
        ((m : ℝ) / 2 * Real.log γ - ((m : ℝ) / 2) * Real.log (2 * Real.pi)) -
          (γ / 2) * ‖y - Φ.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    rw [obsLikelihoodPDFReal_def,
      multivariateGaussianPDFReal_smul_one (Φ.toEuclideanLin x) (inv_pos.mpr hγ) y]
    simp only [Fintype.card_fin]
    have h1 : 0 < (2 * Real.pi * γ⁻¹) ^ (-(m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.exp (-‖y - Φ.toEuclideanLin x‖ ^ 2 / (2 * γ⁻¹)) := Real.exp_pos _
    rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (inv_pos.mpr hγ).ne', Real.log_inv, Real.log_exp]
    have hdiv : -‖y - Φ.toEuclideanLin x‖ ^ 2 / (2 * γ⁻¹) =
        -(γ / 2) * ‖y - Φ.toEuclideanLin x‖ ^ 2 := by field_simp [hγ.ne']
    rw [hdiv]; ring
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian μ S) := IsGaussian.memLp_two_id
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖y - Φ.toEuclideanLin x‖ ^ 2) (multivariateGaussian μ S) := by
    rw [show (fun x ↦ ‖y - Φ.toEuclideanLin x‖ ^ 2) = fun x ↦
      ‖y‖ ^ 2 - (2 : ℝ) * ⟪Φᵀ.toEuclideanLin y, x⟫_ℝ +
        ⟪x - 0, (Φᵀ * Φ).toEuclideanLin (x - 0)⟫_ℝ from
      funext (norm_sq_sub_toEuclideanLin_eq Φ y)]
    exact ((integrable_const _).sub
      (((hmem.integrable one_le_two).const_inner (𝕜 := ℝ) (Φᵀ.toEuclideanLin y)).const_mul
        (2 : ℝ))).add (integrable_inner_toEuclideanLin_sub_of_memLp_two hmem (Φᵀ * Φ) 0)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.log (gammaPriorPDFReal g h γ) + Real.log (obsLikelihoodPDFReal Φ γ x y) =
        (g * Real.log h - Real.log (Real.Gamma g) + ((m : ℝ) / 2 + (g - 1)) * Real.log γ -
          h * γ - ((m : ℝ) / 2) * Real.log (2 * Real.pi)) -
        (γ / 2) * ‖y - Φ.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    rw [hlog_gamma, hlog_obs x]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (integrable_const _) (hnorm_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_norm_sq_sub_mulVec_multivariateGaussian Φ y μ hS, qGammaTrue_def]
  ring

private lemma log_linear_le_at_ratio {A B γ : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ) :
    A * Real.log γ - B * γ ≤ A * Real.log (A / B) - B * (A / B) ∧
      (A * Real.log γ - B * γ = A * Real.log (A / B) - B * (A / B) ↔ γ = A / B) := by
  set γStar : ℝ := A / B
  have hγStar : 0 < γStar := div_pos hA hB
  have hratio : 0 < γ / γStar := div_pos hγ hγStar
  have hdiff : A * Real.log γ - B * γ - (A * Real.log γStar - B * γStar) =
      A * (Real.log (γ / γStar) - (γ / γStar - 1)) := by
    rw [Real.log_div hγ.ne' hγStar.ne']
    dsimp only [γStar]; field_simp [hA.ne', hB.ne']; ring
  have hle_log := Real.log_le_sub_one_of_pos hratio
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  by_contra hne
  have hlt_log := Real.log_lt_sub_one_of_pos hratio
    (fun h1 ↦ hne ((div_eq_one_iff_eq hγStar.ne').mp h1))
  nlinarith

private lemma qGammaTrue_optimality (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * (g - 1)) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaTrue m g h residSq γ ≤ qGammaTrue m g h residSq (gammaUpdateTrue m g h residSq) ∧
      (qGammaTrue m g h residSq γ = qGammaTrue m g h residSq (gammaUpdateTrue m g h residSq) ↔
        γ = gammaUpdateTrue m g h residSq) := by
  have hratio : ((m : ℝ) / 2 + (g - 1)) / (residSq / 2 + h) = gammaUpdateTrue m g h residSq := by
    rw [gammaUpdateTrue_def]; field_simp
  have hrew : ∀ t : ℝ, qGammaTrue m g h residSq t =
      ((m : ℝ) / 2 + (g - 1)) * Real.log t - (residSq / 2 + h) * t := fun t ↦ by
    rw [qGammaTrue_def]; ring
  rw [hrew γ, hrew (gammaUpdateTrue m g h residSq), ← hratio]
  exact log_linear_le_at_ratio (by linarith) (by linarith) hγ

/-- Global optimality of the exact M-step noise-precision update `gammaUpdateTrue` for
`qGammaTrue` on `(0, ∞)`. -/
theorem qGammaTrue_le_at_gammaUpdateTrue (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * (g - 1)) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaTrue m g h residSq γ ≤
      qGammaTrue m g h residSq (gammaUpdateTrue m g h residSq) :=
  (qGammaTrue_optimality m hnum hden hγ).1

/-- Uniqueness of the global maximizer `gammaUpdateTrue` of `qGammaTrue` on `(0, ∞)`. -/
theorem qGammaTrue_eq_at_gammaUpdateTrue_iff (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * (g - 1)) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaTrue m g h residSq γ =
        qGammaTrue m g h residSq (gammaUpdateTrue m g h residSq) ↔
      γ = gammaUpdateTrue m g h residSq :=
  (qGammaTrue_optimality m hnum hden hγ).2

private lemma qGammaPaper_optimality (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * g) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaPaper m g h residSq γ ≤ qGammaPaper m g h residSq (gammaUpdatePaper m g h residSq) ∧
      (qGammaPaper m g h residSq γ = qGammaPaper m g h residSq (gammaUpdatePaper m g h residSq) ↔
        γ = gammaUpdatePaper m g h residSq) := by
  have hratio : ((m : ℝ) / 2 + g) / (residSq / 2 + h) = gammaUpdatePaper m g h residSq := by
    rw [gammaUpdatePaper_def]; field_simp
  have hrew : ∀ t : ℝ, qGammaPaper m g h residSq t =
      ((m : ℝ) / 2 + g) * Real.log t - (residSq / 2 + h) * t := fun t ↦ by
    rw [qGammaPaper_def]; ring
  rw [hrew γ, hrew (gammaUpdatePaper m g h residSq), ← hratio]
  exact log_linear_le_at_ratio (by linarith) (by linarith) hγ

/-- Global optimality of the written noise-precision update `gammaUpdatePaper` for `qGammaPaper`
on `(0, ∞)`. -/
theorem qGammaPaper_le_at_gammaUpdatePaper (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * g) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaPaper m g h residSq γ ≤
      qGammaPaper m g h residSq (gammaUpdatePaper m g h residSq) :=
  (qGammaPaper_optimality m hnum hden hγ).1

/-- Uniqueness of the global maximizer `gammaUpdatePaper` of `qGammaPaper` on `(0, ∞)`. -/
theorem qGammaPaper_eq_at_gammaUpdatePaper_iff (m : ℕ) {g h residSq γ : ℝ}
    (hnum : 0 < (m : ℝ) + 2 * g) (hden : 0 < residSq + 2 * h) (hγ : 0 < γ) :
    qGammaPaper m g h residSq γ =
        qGammaPaper m g h residSq (gammaUpdatePaper m g h residSq) ↔
      γ = gammaUpdatePaper m g h residSq :=
  (qGammaPaper_optimality m hnum hden hγ).2

/-- Non-degenerate counterexample showing the discrepancy between `qGammaPaper`/`gammaUpdatePaper`
and `qGammaTrue`/`gammaUpdateTrue`: (1) `qGammaPaper` and `qGammaTrue` differ by the non-constant
term `Real.log γ`, and (2) for the non-degenerate strictly positive expected squared residual
`residSq = 2` with `m = 2`, `g = 1`, `h = 1` (realized by a concrete nonzero `(Φ, y)` Gaussian
posterior), `gammaUpdateTrue 2 1 1 2 = 1/2` whereas `gammaUpdatePaper 2 1 1 2 = 1 ≠ 1/2`,
and the written update strictly fails to maximize the exact `Gamma(g, h)` EM objective
`qGammaTrue`, together with a concrete `M = 2 < N = 3` compressed-sensing Gaussian posterior
realization exhibiting the strict gap in expected log-joint density. -/
theorem erratum_qGamma_and_updateGamma :
    (∀ (m : ℕ) (g h residSq γ : ℝ),
      qGammaPaper m g h residSq γ - qGammaTrue m g h residSq γ = Real.log γ) ∧
      (0 : ℝ) < 2 ∧
      gammaUpdateTrue 2 1 1 2 = 1 / 2 ∧
      gammaUpdatePaper 2 1 1 2 = 1 ∧
      gammaUpdatePaper 2 1 1 2 ≠ gammaUpdateTrue 2 1 1 2 ∧
      qGammaTrue 2 1 1 2 (gammaUpdatePaper 2 1 1 2) <
        qGammaTrue 2 1 1 2 (gammaUpdateTrue 2 1 1 2) ∧
      ∃ (Φ : Matrix (Fin 2) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 2))
        (α : Fin 3 → ℝ) (β : Fin 2 → ℝ) (γ₀ : ℝ),
        Φ ≠ 0 ∧ y ≠ 0 ∧ (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧ 0 < γ₀ ∧
        (∫ x : EuclideanSpace ℝ (Fin 3), ‖y - Φ.toEuclideanLin x‖ ^ 2
            ∂multivariateGaussian (posteriorMean Φ y α β γ₀) (posteriorCov Φ α β γ₀)) = 2 ∧
        (∫ x : EuclideanSpace ℝ (Fin 3),
            (Real.log (gammaPriorPDFReal 1 1 (gammaUpdatePaper 2 1 1 2)) +
              Real.log (obsLikelihoodPDFReal Φ (gammaUpdatePaper 2 1 1 2) x y))
            ∂multivariateGaussian (posteriorMean Φ y α β γ₀) (posteriorCov Φ α β γ₀)) <
          (∫ x : EuclideanSpace ℝ (Fin 3),
            (Real.log (gammaPriorPDFReal 1 1 (gammaUpdateTrue 2 1 1 2)) +
              Real.log (obsLikelihoodPDFReal Φ (gammaUpdateTrue 2 1 1 2) x y))
            ∂multivariateGaussian (posteriorMean Φ y α β γ₀) (posteriorCov Φ α β γ₀)) := by
  have hdiff : ∀ (m : ℕ) (g h residSq γ : ℝ),
      qGammaPaper m g h residSq γ - qGammaTrue m g h residSq γ = Real.log γ := fun m g h r γ ↦ by
    rw [qGammaPaper_def, qGammaTrue_def]; ring
  have htrue : gammaUpdateTrue 2 1 1 2 = 1 / 2 := by rw [gammaUpdateTrue_def]; norm_num
  have hpaper : gammaUpdatePaper 2 1 1 2 = 1 := by rw [gammaUpdatePaper_def]; norm_num
  have hlt : qGammaTrue 2 1 1 2 1 < qGammaTrue 2 1 1 2 (1 / 2) := by
    rw [qGammaTrue_def, qGammaTrue_def]
    have hlog2 := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
    rw [Real.log_one, hlog_half]; norm_num; linarith
  refine ⟨hdiff, by norm_num, htrue, hpaper, ?_, ?_, ?_⟩
  · rw [hpaper, htrue]; norm_num
  · rw [hpaper, htrue]; exact hlt
  · let Φ : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 3 : ℝ), 0]
    let α : Fin 3 → ℝ := ![(5 / 4 : ℝ), 1 / 2, 1]
    let β : Fin 2 → ℝ := ![(1 / 2 : ℝ), 3 / 8]
    let γ₀ : ℝ := 1 / 2
    have hα : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
    have hβ : ∀ j, 0 < β j := fun j ↦ by fin_cases j <;> norm_num [β]
    have hγ : 0 < γ₀ := by norm_num [γ₀]
    have hS : (posteriorCov Φ α β γ₀).PosSemidef :=
      (posteriorCov_posDef Φ hα (fun j ↦ (hβ j).le) hγ).posSemidef
    have hspp : sppPrecision α β = ![(3 / 2 : ℝ), 3 / 2, 19 / 16] := by
      ext i; fin_cases i <;> (
        simp [sppPrecision_def, leftCoupling_def, rightCoupling_def,
          leftNeighbor_def, rightNeighbor_def, α, β]; norm_num)
    have hgram : Φᵀ * Φ = Matrix.diagonal ![(1 : ℝ), 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    have hprec : posteriorPrecision Φ α β γ₀ = Matrix.diagonal ![(2 : ℝ), 2, 19 / 16] := by
      rw [posteriorPrecision_def, hgram, sppLambda_eq_diagonal_sppPrecision, hspp,
        ← Matrix.diagonal_smul, Matrix.diagonal_add]
      congr 1; ext i; fin_cases i
      · simp [γ₀]; norm_num
      · simp [γ₀]; norm_num
      · simp [γ₀]
    have hcov : posteriorCov Φ α β γ₀ = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 16 / 19] := by
      rw [posteriorCov_def, hprec,
        inv_diagonal_eq_diagonal_vecInv (fun i ↦ by fin_cases i <;> norm_num)]
      congr 1; ext i; fin_cases i <;> simp [vecInv_apply]
    have hmean : posteriorMean Φ y α β γ₀ = WithLp.toLp 2 ![(1 / 3 : ℝ), 0, 0] := by
      rw [posteriorMean_def, hcov]
      ext i
      change γ₀ * Matrix.mulVec
          (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 16 / 19] * Φᵀ) y.ofLp i =
        (WithLp.toLp 2 ![(1 / 3 : ℝ), 0, 0]) i
      fin_cases i
      · simp [Φ, y, γ₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
      · simp [Φ, y, γ₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [Φ, y, γ₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hres : ‖y - Φ.toEuclideanLin (posteriorMean Φ y α β γ₀)‖ ^ 2 +
        (posteriorCov Φ α β γ₀ * (Φᵀ * Φ)).trace = 2 := by
      rw [hcov, hmean, hgram, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      have hnorm : ‖y - Φ.toEuclideanLin (WithLp.toLp 2 ![(1 / 3 : ℝ), 0, 0])‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (y - Φ.toEuclideanLin (WithLp.toLp 2 ![(1 / 3 : ℝ), 0, 0])).ofLp 0 = 1 := by
          change y.ofLp 0 - Matrix.mulVec Φ (![(1 / 3 : ℝ), 0, 0]) 0 = 1
          simp [Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
        have h1 : (y - Φ.toEuclideanLin (WithLp.toLp 2 ![(1 / 3 : ℝ), 0, 0])).ofLp 1 = 0 := by
          change y.ofLp 1 - Matrix.mulVec Φ (![(1 / 3 : ℝ), 0, 0]) 1 = 0
          simp [Φ, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [h0, h1]; norm_num
      rw [hnorm, Fin.sum_univ_three]; norm_num
    refine ⟨Φ, y, α, β, γ₀, ?_, ?_, hα, hβ, hγ, ?_, ?_⟩
    · intro h; have := congrArg (fun M ↦ M 0 0) h; norm_num [Φ] at this
    · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [y] at this
    · rw [integral_norm_sq_sub_mulVec_multivariateGaussian Φ y _ hS]; exact hres
    · rw [hpaper, htrue,
        integral_log_gammaPrior_add_obsLikelihood Φ y _ hS
          (by norm_num) (by norm_num) (by norm_num),
        integral_log_gammaPrior_add_obsLikelihood Φ y _ hS
          (by norm_num) (by norm_num) (by norm_num),
        hres]
      linarith

end Papers.arxiv_2505_08518
