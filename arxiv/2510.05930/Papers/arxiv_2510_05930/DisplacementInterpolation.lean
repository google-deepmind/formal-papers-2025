module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Bamberger, Iolo Jones, Dennis Duncan,
   Michael M. Bronstein, Pierre Vandergheynst, Adam Gosztolai, "Carré du champ flow matching:
   better quality-generalisation tradeoff in generative models", arXiv:2510.05930 (v2),
   https://arxiv.org/abs/2510.05930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_05930.FlowMatching
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Barycenter
public import TauCeti.Probability.Distributions.Gaussian.PosDefMap

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.GeometricMean
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.MapInterpolation
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Unique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Displacement Interpolation Between Arbitrary Gaussians and CDC-FM Geodesics

This module formalizes Appendix A Proposition 1 and the optimal
transport displacement-interpolation geometry of Section 3.1 of `arXiv:2510.05930v2`:

1. **Bures optimal transport matrix and interpolated covariance**: for source covariance `S₀` and
   target covariance `S₁`, defines `buresTransportMatrix S₀ S₁`
   (`S₀^{-1/2} (S₀^{1/2} S₁ S₀^{1/2})^{1/2} S₀^{-1/2}`), `genCondMat S₀ S₁ t`, and
   `genCondCov S₀ S₁ t`, linking them to `TauCeti.geometricMean`,
   `TauCeti.gaussianInterpolationMatrix`, and `TauCeti.gaussianInterpolationCovariance`, and
   specializing at `(x₀, S₀) = (0, \mathbf{I})` to `cdcSqrtFactor` and `cdcCondCov`.
2. **Generalized conditional flow and Gaussian pushforward**: defines `genCondFlow` and
   `genCondPath`, proves the exact time derivative `hasDerivAt_genCondFlow`, matches
   `TauCeti.Probability.affineGeometricMean` interpolation, and proves the pushforward law
   `map_genCondFlow_gaussian`.
3. **Displacement geodesic, uniqueness, Bures–Wasserstein distance, and continuity equation**:
   proves Appendix A Proposition 1 (`arbitraryGaussian_isGeodesicSegment`,
   `arbitraryGaussian_displacement_geodesic`), uniqueness of the $W_2$-geodesic segment on
   `[0, 1]` (`arbitraryGaussian_displacement_geodesic_unique`), the closed-form squared
   Bures–Wasserstein distance (`wassersteinEDist_two_arbitraryGaussian_bures`,
   `dist_gaussianWassersteinLaw_sq_bures`), and the continuity equation
   (`genCondPath_continuityEquation`).
4. **CDC-FM specialization and non-trivial `Fin 2` witnesses**: establishes that `cdcCondPath` is
   the unique $W_2$-geodesic segment from `\mathcal{N}(0, \mathbf{I})` to
   `\mathcal{N}(x₁, \Gamma)` for every positive semidefinite `\Gamma`, together with concrete
   non-commuting and rank-1 singular witnesses on `Fin 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_05930.buresTransportMatrix`, `genCondMat`, `genCondCov`, `genCondFlow`,
  `genCondPath`: generalized Gaussian optimal transport map, covariance, flow, and path.
- `Papers.arxiv_2510_05930.arbitraryGaussian_isGeodesicSegment`,
  `arbitraryGaussian_displacement_geodesic`, `arbitraryGaussian_displacement_geodesic_unique`:
  Appendix A Proposition 1 and $W_2$-geodesic uniqueness.
- `Papers.arxiv_2510_05930.wassersteinEDist_two_arbitraryGaussian_bures`,
  `dist_gaussianWassersteinLaw_sq_bures`, `genCondPath_continuityEquation`:
  Bures–Wasserstein distance and continuity equation.
- `Papers.arxiv_2510_05930.cdcCondPath_isGeodesicSegment`,
  `cdcCondPath_isGeodesicSegment_unique`, `cdcCondPath_wassersteinEDist_sq_bures`:
  CDC-FM geodesic optimality and uniqueness specialization.

## Source correspondence

- `\label{sec:any-dist}` (L603–633), Proposition 1 (`\label{arbitrarymunu}`, L613–633):
  `buresTransportMatrix`, `genCondMat`, `genCondCov`, `genCondFlow`, `genCondPath`,
  `map_genCondFlow_gaussian`, `arbitraryGaussian_isGeodesicSegment`,
  `arbitraryGaussian_displacement_geodesic`, `arbitraryGaussian_displacement_geodesic_unique`.
- Section 3.1 (`\label{eq:CDC-FM_flowpath}`, L235–246):
  `genCondMat_one_left`, `genCondCov_one_left`, `genCondFlow_one_left`, `genCondPath_one_left`,
  `cdcCondPath_isGeodesicSegment`, `cdcCondPath_isGeodesicSegment_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Ring
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

/-! ### 1. Bures Optimal Transport Matrix and Interpolated Covariance -/

section BuresMatrixAndCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bures optimal transport matrix
`\mathbf{B} = S_0^{-1/2} (S_0^{1/2} S_1 S_0^{1/2})^{1/2} S_0^{-1/2}`
between Gaussian covariances `S₀` and `S₁` (Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
def buresTransportMatrix (S₀ S₁ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt S₀)⁻¹ * CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * (CFC.sqrt S₀)⁻¹

theorem buresTransportMatrix_def (S₀ S₁ : Matrix ι ι ℝ) :
    buresTransportMatrix S₀ S₁ =
      (CFC.sqrt S₀)⁻¹ * CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * (CFC.sqrt S₀)⁻¹ := by
  rw [buresTransportMatrix]

/-- When `S₀ \succ 0`, `buresTransportMatrix S₀ S₁` coincides with
`TauCeti.geometricMean S₀⁻¹ʳ S₁`. -/
theorem buresTransportMatrix_eq_geometricMean {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) :
    buresTransportMatrix S₀ S₁ = TauCeti.geometricMean S₀⁻¹ʳ S₁ := by
  rw [buresTransportMatrix_def, hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- At `S₀ = \mathbf{I}`, `buresTransportMatrix 1 S₁ = S₁^{1/2}`. -/
@[simp]
theorem buresTransportMatrix_one_left (S₁ : Matrix ι ι ℝ) :
    buresTransportMatrix 1 S₁ = CFC.sqrt S₁ := by
  simp [buresTransportMatrix_def, CFC.sqrt_one]

/-- When `S₀ \succ 0`, `buresTransportMatrix S₀ S₀ = \mathbf{I}`. -/
@[simp]
theorem buresTransportMatrix_self {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    buresTransportMatrix S₀ S₀ = 1 := by
  rw [buresTransportMatrix_eq_geometricMean hS₀]
  exact (TauCeti.eq_geometricMean_ringInverse_of_mul_mul (by rw [one_mul, mul_one])
    hS₀.isStrictlyPositive zero_le_one).symm

/-- `buresTransportMatrix S₀ S₁` is Hermitian (symmetric over `\mathbb{R}`). -/
theorem isHermitian_buresTransportMatrix (S₀ S₁ : Matrix ι ι ℝ) :
    (buresTransportMatrix S₀ S₁).IsHermitian := by
  have hinv : ((CFC.sqrt S₀)⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S₀)).isHermitian.inv
  have hmid : (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian
  rw [buresTransportMatrix_def]
  simpa only [hinv.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt S₀)⁻¹ hmid

/-- When `S₀ \succ 0`, `buresTransportMatrix S₀ S₁` is positive semidefinite. -/
theorem posSemidef_buresTransportMatrix {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) : (buresTransportMatrix S₀ S₁).PosSemidef := by
  rw [buresTransportMatrix_eq_geometricMean hS₀]
  exact Matrix.nonneg_iff_posSemidef.1 (TauCeti.geometricMean_nonneg S₀⁻¹ʳ S₁)

/-- When `S₀ \succ 0` and `S₁ \succ 0`, `buresTransportMatrix S₀ S₁` is positive definite. -/
theorem posDef_buresTransportMatrix {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (buresTransportMatrix S₀ S₁).PosDef := by
  rw [buresTransportMatrix_eq_geometricMean hS₀]
  exact hS₀.posDef_geometricMean_ringInverse hS₁

/-- `buresTransportMatrix S₀ S₁` solves the covariance transport congruence `B S₀ B^\top = S₁`
whenever `S₀ \succ 0` and `S₁ \succeq 0`. -/
theorem buresTransportMatrix_mul_mul_transpose {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hS₁ : S₁.PosSemidef) :
    buresTransportMatrix S₀ S₁ * S₀ * (buresTransportMatrix S₀ S₁)ᵀ = S₁ := by
  rw [buresTransportMatrix_eq_geometricMean hS₀, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS₀.mul_mul_conjTranspose_geometricMean hS₁

/-- Linear interpolation factor `\mathbf{A}_t = (1 - t)\mathbf{I} + t \mathbf{B}` of the
generalized Gaussian displacement interpolant (Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
def genCondMat (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 - t) • (1 : Matrix ι ι ℝ) + t • buresTransportMatrix S₀ S₁

theorem genCondMat_def (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondMat S₀ S₁ t = (1 - t) • (1 : Matrix ι ι ℝ) + t • buresTransportMatrix S₀ S₁ := by
  rw [genCondMat]

@[simp]
theorem genCondMat_zero (S₀ S₁ : Matrix ι ι ℝ) : genCondMat S₀ S₁ 0 = 1 := by
  simp [genCondMat_def]

@[simp]
theorem genCondMat_one (S₀ S₁ : Matrix ι ι ℝ) :
    genCondMat S₀ S₁ 1 = buresTransportMatrix S₀ S₁ := by
  simp [genCondMat_def]

/-- When `S₀ \succ 0`, `genCondMat S₀ S₁ t` matches `TauCeti.gaussianInterpolationMatrix`. -/
theorem genCondMat_eq_gaussianInterpolationMatrix {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondMat S₀ S₁ t = TauCeti.gaussianInterpolationMatrix S₀ S₁ t := by
  rw [genCondMat_def, TauCeti.gaussianInterpolationMatrix_def,
    buresTransportMatrix_eq_geometricMean hS₀]

/-- At `S₀ = \mathbf{I}`, `genCondMat 1 S₁ t` specializes to `cdcSqrtFactor S₁ t`. -/
@[simp]
theorem genCondMat_one_left (S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondMat 1 S₁ t = cdcSqrtFactor S₁ t := by
  rw [genCondMat_def, cdcSqrtFactor_def, buresTransportMatrix_one_left]

/-- `genCondMat S₀ S₁ t` is Hermitian for every `S₀`, `S₁`, and `t`. -/
theorem isHermitian_genCondMat (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) :
    (genCondMat S₀ S₁ t).IsHermitian := by
  rw [genCondMat_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - t))).add
    ((isHermitian_buresTransportMatrix S₀ S₁).smul (IsSelfAdjoint.all t))

/-- For `S₀ \succ 0` and `t \in [0, 1]`, `genCondMat S₀ S₁ t` is positive semidefinite. -/
theorem posSemidef_genCondMat {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (S₁ : Matrix ι ι ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (genCondMat S₀ S₁ t).PosSemidef := by
  rw [genCondMat_def]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht1)).add
    ((posSemidef_buresTransportMatrix hS₀ S₁).smul ht0)

/-- For `S₀ \succ 0` and `t \in [0, 1)`, `genCondMat S₀ S₁ t` is positive definite. -/
theorem posDef_genCondMat_of_mem_Ico {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (S₁ : Matrix ι ι ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (genCondMat S₀ S₁ t).PosDef := by
  rw [genCondMat_def]
  exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul (sub_pos.mpr ht1))
    ((posSemidef_buresTransportMatrix hS₀ S₁).smul ht0)

/-- For `S₀ \succ 0`, `S₁ \succ 0`, and `t \in [0, 1]`, `genCondMat S₀ S₁ t` is
positive definite. -/
theorem posDef_genCondMat_of_posDef {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (genCondMat S₀ S₁ t).PosDef := by
  by_cases ht : t < 1
  · exact posDef_genCondMat_of_mem_Ico hS₀ S₁ ht0 ht
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp ht)
    subst ht_eq
    rw [genCondMat_one]
    exact posDef_buresTransportMatrix hS₀ hS₁

/-- Interpolated covariance `\Sigma_t = \mathbf{A}_t S_0 \mathbf{A}_t^\top` of the generalized
Gaussian displacement interpolant (Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
def genCondCov (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  genCondMat S₀ S₁ t * S₀ * (genCondMat S₀ S₁ t)ᵀ

theorem genCondCov_def (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondCov S₀ S₁ t = genCondMat S₀ S₁ t * S₀ * (genCondMat S₀ S₁ t)ᵀ := by
  rw [genCondCov]

@[simp]
theorem genCondCov_zero (S₀ S₁ : Matrix ι ι ℝ) : genCondCov S₀ S₁ 0 = S₀ := by
  simp [genCondCov_def]

/-- When `S₀ \succ 0`, `genCondCov S₀ S₁ t` coincides with
`TauCeti.gaussianInterpolationCovariance S₀ S₁ t`. -/
theorem genCondCov_eq_gaussianInterpolationCovariance {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondCov S₀ S₁ t = TauCeti.gaussianInterpolationCovariance S₀ S₁ t := by
  rw [genCondCov_def, TauCeti.gaussianInterpolationCovariance_def,
    genCondMat_eq_gaussianInterpolationMatrix hS₀]

/-- When `S₀ \succ 0` and `S₁ \succeq 0`, the target covariance is recovered at `t = 1`. -/
@[simp]
theorem genCondCov_one {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    genCondCov S₀ S₁ 1 = S₁ := by
  rw [genCondCov_def, genCondMat_one]
  exact buresTransportMatrix_mul_mul_transpose hS₀ hS₁

/-- At `S₀ = \mathbf{I}`, `genCondCov 1 S₁ t` specializes to `cdcCondCov S₁ t`. -/
@[simp]
theorem genCondCov_one_left (S₁ : Matrix ι ι ℝ) (t : ℝ) :
    genCondCov 1 S₁ t = cdcCondCov S₁ t := by
  have hh := isHermitian_cdcSqrtFactor S₁ t
  rw [genCondCov_def, genCondMat_one_left, Matrix.mul_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, hh.eq, cdcCondCov_def]

/-- Whenever `S₀ \succeq 0`, `genCondCov S₀ S₁ t` is positive semidefinite for all
`t \in \mathbb{R}`. -/
theorem posSemidef_genCondCov {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (S₁ : Matrix ι ι ℝ)
    (t : ℝ) : (genCondCov S₀ S₁ t).PosSemidef := by
  rw [genCondCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS₀.mul_mul_conjTranspose_same (genCondMat S₀ S₁ t)

/-- For `S₀ \succ 0` and `t \in [0, 1)`, `genCondCov S₀ S₁ t` is strictly positive definite, even
when `S₁` is singular. -/
theorem posDef_genCondCov_of_mem_Ico {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (S₁ : Matrix ι ι ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (genCondCov S₀ S₁ t).PosDef := by
  have hpd := posDef_genCondMat_of_mem_Ico hS₀ S₁ ht0 ht1
  rw [genCondCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS₀.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hpd.isUnit)

/-- For `S₀ \succ 0`, `S₁ \succ 0`, and `t \in [0, 1]`, `genCondCov S₀ S₁ t` is
positive definite. -/
theorem posDef_genCondCov_of_posDef {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (genCondCov S₀ S₁ t).PosDef := by
  have hpd := posDef_genCondMat_of_posDef hS₀ hS₁ ht0 ht1
  rw [genCondCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS₀.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hpd.isUnit)

end BuresMatrixAndCov

/-! ### 2. Generalized Conditional Flow, Time Derivative, and Gaussian Pushforward -/

section FlowAndPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one :
    (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (1 : Matrix ι ι ℝ), map_one]
  rfl

/-- Generalized conditional flow
`\psi_t(x \mid x_1, x_0) = (1 - t) x_0 + t x_1 + \mathbf{A}_t (x - x_0)`
between arbitrary Gaussian distributions (Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
def genCondFlow (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - t) • x₀ + t • x₁ + (genCondMat S₀ S₁ t).toEuclideanLin (x - x₀)

theorem genCondFlow_def (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    genCondFlow S₀ S₁ t x₀ x₁ =
      fun x ↦ (1 - t) • x₀ + t • x₁ + (genCondMat S₀ S₁ t).toEuclideanLin (x - x₀) := by
  funext x; rw [genCondFlow]

@[simp]
theorem genCondFlow_apply (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ x : EuclideanSpace ℝ ι) :
    genCondFlow S₀ S₁ t x₀ x₁ x =
      (1 - t) • x₀ + t • x₁ + (genCondMat S₀ S₁ t).toEuclideanLin (x - x₀) := by
  rw [genCondFlow]

theorem genCondFlow_zero (S₀ S₁ : Matrix ι ι ℝ) (x₀ x₁ x : EuclideanSpace ℝ ι) :
    genCondFlow S₀ S₁ 0 x₀ x₁ x = x := by
  simp [genCondFlow_apply]

/-- At `t = 1` and `S₀ \succ 0`, `genCondFlow` equals `TauCeti.Probability.affineGeometricMean`. -/
theorem genCondFlow_one_eq_affineGeometricMean {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) (x₀ x₁ x : EuclideanSpace ℝ ι) :
    genCondFlow S₀ S₁ 1 x₀ x₁ x =
      TauCeti.Probability.affineGeometricMean S₀ S₁ x₀ x₁ x := by
  rw [genCondFlow_apply, genCondMat_one, buresTransportMatrix_eq_geometricMean hS₀,
    TauCeti.Probability.affineGeometricMean_sub]
  simp only [sub_self, zero_smul, one_smul, zero_add]
  rw [add_comm]

/-- When `S₀ \succ 0`, `genCondFlow` is the linear interpolation between the identity and the
Brenier map `TauCeti.Probability.affineGeometricMean S₀ S₁ x₀ x₁`. -/
theorem genCondFlow_eq_affineInterpolation {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    genCondFlow S₀ S₁ t x₀ x₁ =
      fun x ↦ (1 - t) • x + t • TauCeti.Probability.affineGeometricMean S₀ S₁ x₀ x₁ x := by
  funext x
  rw [genCondFlow_apply, genCondMat_def, buresTransportMatrix_eq_geometricMean hS₀,
    TauCeti.Probability.affineGeometricMean_sub, map_add, map_smul, map_smul, toEuclideanLin_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_sub]
  module

/-- At `(x₀, S₀) = (0, \mathbf{I})`, `genCondFlow` specializes to `cdcAffineFlow`. -/
theorem genCondFlow_one_left (S₁ : Matrix ι ι ℝ) (t : ℝ) (x₁ x : EuclideanSpace ℝ ι) :
    genCondFlow 1 S₁ t 0 x₁ x = cdcAffineFlow S₁ t x₁ x := by
  simp [genCondFlow_apply, cdcAffineFlow_apply]

/-- Exact time derivative of `genCondFlow S₀ S₁ t x₀ x₁ x` with respect to `t`. -/
theorem hasDerivAt_genCondFlow (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ genCondFlow S₀ S₁ s x₀ x₁ x)
      ((x₁ - x₀) + (buresTransportMatrix S₀ S₁ - 1).toEuclideanLin (x - x₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁)
      ((-1 : ℝ) • x₀ + (1 : ℝ) • x₁) t := by
    have hs1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀) ((0 - 1 : ℝ) • x₀) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const x₀
    have hs2 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
      (hasDerivAt_id t).smul_const x₁
    simpa only [zero_sub] using hs1.fun_add hs2
  have hlin : (fun s : ℝ ↦ (genCondMat S₀ S₁ s).toEuclideanLin (x - x₀)) =
      fun s ↦ (1 - s) • (x - x₀) + s • (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀) := by
    funext s
    simp only [genCondMat_def, map_add, map_smul, toEuclideanLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  have h2 : HasDerivAt (fun s : ℝ ↦ (genCondMat S₀ S₁ s).toEuclideanLin (x - x₀))
      ((-1 : ℝ) • (x - x₀) + (1 : ℝ) • (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀)) t := by
    rw [hlin]
    have hs1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • (x - x₀)) ((0 - 1 : ℝ) • (x - x₀)) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const (x - x₀)
    have hs2 : HasDerivAt (fun s : ℝ ↦ s • (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀))
        ((1 : ℝ) • (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀)) t :=
      (hasDerivAt_id t).smul_const _
    simpa only [zero_sub] using hs1.fun_add hs2
  have hsum : (fun s ↦ genCondFlow S₀ S₁ s x₀ x₁ x) =
      fun s ↦ ((1 - s) • x₀ + s • x₁) + (genCondMat S₀ S₁ s).toEuclideanLin (x - x₀) := by
    funext s; exact genCondFlow_apply S₀ S₁ s x₀ x₁ x
  rw [hsum]
  refine (h1.fun_add h2).congr_deriv ?_
  have hsub : (buresTransportMatrix S₀ S₁ - 1).toEuclideanLin (x - x₀) =
      (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀) - (x - x₀) := by
    simp [map_sub]
    abel
  rw [hsub]
  module

/-- Generalized conditional Gaussian probability path
`p_t(\cdot \mid x_0, x_1) = \mathcal{N}((1 - t) x_0 + t x_1, \Sigma_t)`
(Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
def genCondPath (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t)

theorem genCondPath_def (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    genCondPath S₀ S₁ t x₀ x₁ =
      multivariateGaussian ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t) := by
  rw [genCondPath]

instance instIsProbabilityMeasureGenCondPath (S₀ S₁ : Matrix ι ι ℝ) (t : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ ι) : IsProbabilityMeasure (genCondPath S₀ S₁ t x₀ x₁) := by
  rw [genCondPath_def]
  infer_instance

@[simp]
theorem genCondPath_zero (S₀ S₁ : Matrix ι ι ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    genCondPath S₀ S₁ 0 x₀ x₁ = multivariateGaussian x₀ S₀ := by
  simp [genCondPath_def]

@[simp]
theorem genCondPath_one {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef)
    (x₀ x₁ : EuclideanSpace ℝ ι) :
    genCondPath S₀ S₁ 1 x₀ x₁ = multivariateGaussian x₁ S₁ := by
  simp [genCondPath_def, genCondCov_one hS₀ hS₁]

/-- At `(x₀, S₀) = (0, \mathbf{I})`, `genCondPath` specializes to `cdcCondPath`. -/
@[simp]
theorem genCondPath_one_left (S₁ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    genCondPath 1 S₁ t 0 x₁ = cdcCondPath S₁ t x₁ := by
  simp [genCondPath_def, cdcCondPath_def]

/-- Pushing `\mathcal{N}(x_0, S_0)` forward along `genCondFlow` yields `genCondPath`
(Appendix A, Proposition 1, `\ref{arbitrarymunu}`). -/
theorem map_genCondFlow_gaussian {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (S₁ : Matrix ι ι ℝ)
    (t : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    (multivariateGaussian x₀ S₀).map (genCondFlow S₀ S₁ t x₀ x₁) =
      genCondPath S₀ S₁ t x₀ x₁ := by
  let A := genCondMat S₀ S₁ t
  let c := (1 - t) • x₀ + t • x₁ - A.toEuclideanLin x₀
  have hfun : genCondFlow S₀ S₁ t x₀ x₁ = fun x ↦ A.toEuclideanLin x + c := by
    funext x
    rw [genCondFlow_apply]
    dsimp only [A, c]
    rw [map_sub]
    module
  rw [genCondPath_def, hfun, TauCeti.Probability.map_affine_multivariateGaussian x₀ hS₀ A c]
  congr 1
  dsimp only [A, c]
  module

end FlowAndPath

/-! ### 3. Displacement Geodesic, Uniqueness, Bures Distance, and Continuity Equation -/

section GeodesicAndBures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Appendix A Proposition 1**: for `S₀ \succ 0` and `S₁ \succeq 0`,
the generalized Gaussian path `t \mapsto \mathcal{N}((1 - t)x_0 + t x_1, \Sigma_t)` is a
constant-speed `W_2`-geodesic segment from `\mathcal{N}(x_0, S_0)` to `\mathcal{N}(x_1, S_1)`. -/
theorem arbitraryGaussian_isGeodesicSegment (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    TauCeti.IsGeodesicSegment
      (fun t ↦ TauCeti.Probability.gaussianWassersteinLaw
        ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t))
      (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
      (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁) := by
  obtain ⟨γ, hγ, hγlaw⟩ :=
    TauCeti.Probability.exists_isGeodesicSegment_multivariateGaussian x₀ x₁ hS₀ hS₁
  refine hγ.congr fun t ht ↦ ?_
  rw [hγlaw t ht, genCondCov_eq_gaussianInterpolationCovariance hS₀]

/-- Existential geodesic-segment formulation of Appendix A Proposition 1,
giving both the `WassersteinSpace 2` law and the underlying `genCondPath` measure on `[0, 1]`. -/
theorem arbitraryGaussian_displacement_geodesic (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι),
      TauCeti.IsGeodesicSegment γ
        (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
        (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ t = TauCeti.Probability.gaussianWassersteinLaw
          ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t) ∧
        ((γ t).toProbabilityMeasure : Measure (EuclideanSpace ℝ ι)) =
          genCondPath S₀ S₁ t x₀ x₁ := by
  refine ⟨fun t ↦ TauCeti.Probability.gaussianWassersteinLaw
      ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t),
    arbitraryGaussian_isGeodesicSegment x₀ x₁ hS₀ hS₁, fun t _ ↦ ⟨rfl, ?_⟩⟩
  rw [TauCeti.Probability.gaussianWassersteinLaw_coe, genCondPath_def]

/-- **Uniqueness of the Gaussian displacement geodesic**: since `\mathcal{N}(x_0, S_0)` with
`S₀ \succ 0` is absolutely continuous with respect to Lebesgue measure, any `W_2`-geodesic segment
from `\mathcal{N}(x_0, S_0)` to `\mathcal{N}(x_1, S_1)` agrees on `[0, 1]` with `genCondPath`. -/
theorem arbitraryGaussian_displacement_geodesic_unique (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef)
    {γ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hγ' : TauCeti.IsGeodesicSegment γ'
      (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
      (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ' t = TauCeti.Probability.gaussianWassersteinLaw
        ((1 - t) • x₀ + t • x₁) (genCondCov S₀ S₁ t) := by
  have hac :
      ((TauCeti.Probability.gaussianWassersteinLaw x₀ S₀ :
        ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ≪ volume := by
    rw [TauCeti.Probability.gaussianWassersteinLaw_coe,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀]
    exact withDensity_absolutelyContinuous _ _
  exact TauCeti.WassersteinSpace.eqOn_of_isGeodesicSegment_of_absolutelyContinuous hac hγ'
    (arbitraryGaussian_isGeodesicSegment x₀ x₁ hS₀ hS₁)

/-- Measure-level uniqueness of the Gaussian displacement geodesic on `[0, 1]`. -/
theorem arbitraryGaussian_displacement_geodesic_unique_path (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef)
    {γ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hγ' : TauCeti.IsGeodesicSegment γ'
      (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
      (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((γ' t).toProbabilityMeasure : Measure (EuclideanSpace ℝ ι)) =
        genCondPath S₀ S₁ t x₀ x₁ := by
  intro t ht
  rw [arbitraryGaussian_displacement_geodesic_unique x₀ x₁ hS₀ hS₁ hγ' t ht,
    TauCeti.Probability.gaussianWassersteinLaw_coe, genCondPath_def]

/-- **Bures–Wasserstein squared distance** between arbitrary positive semidefinite Gaussian laws
`\mathcal{N}(x_0, S_0)` and `\mathcal{N}(x_1, S_1)` (Bhatia et al., 2019). -/
theorem wassersteinEDist_two_arbitraryGaussian_bures (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian x₀ S₀) (multivariateGaussian x₁ S₁) ^
        (2 : ℝ) =
      ENNReal.ofReal (‖x₀ - x₁‖ ^ 2 + Matrix.trace S₀ + Matrix.trace S₁ -
        2 * Matrix.trace (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀))) := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₀ hS₁,
    TauCeti.gaussianWassersteinSq_def]

/-- Real squared `W_2` metric distance between Gaussian laws in `WassersteinSpace 2`. -/
theorem dist_gaussianWassersteinLaw_sq_bures (x₀ x₁ : EuclideanSpace ℝ ι)
    {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef) :
    dist (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
        (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁) ^ 2 =
      ‖x₀ - x₁‖ ^ 2 + Matrix.trace S₀ + Matrix.trace S₁ -
        2 * Matrix.trace (CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)) := by
  rw [TauCeti.WassersteinSpace.dist_def,
    TauCeti.Probability.gaussianWassersteinLaw_coe,
    TauCeti.Probability.gaussianWassersteinLaw_coe,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₀ hS₁,
    TauCeti.gaussianWassersteinSq_def]

/-- The generalized conditional Gaussian path `genCondPath S₀ S₁ t x₀ x₁` solves the continuity
equation on `[0, 1]` whenever `S₀ \succeq 0`. -/
theorem genCondPath_continuityEquation {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    (S₁ : Matrix ι ι ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    ∃ v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      TauCeti.IsContinuityEquation (fun t ↦ genCondPath S₀ S₁ t x₀ x₁) v 0 1 := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ x₁ + (buresTransportMatrix S₀ S₁).toEuclideanLin (x - x₀)
  have hT_cont : Continuous T :=
    continuous_const.add
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (buresTransportMatrix S₀ S₁)).continuous.comp
        (continuous_id.sub continuous_const))
  have hT_mem : MemLp (fun x ↦ T x - x) 2 (multivariateGaussian x₀ S₀) := by
    let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (buresTransportMatrix S₀ S₁ - 1)
    have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - x₀) 2 (multivariateGaussian x₀ S₀) :=
      IsGaussian.memLp_two_id.sub (memLp_const x₀)
    have hL : MemLp (fun x : EuclideanSpace ℝ ι ↦ B (x - x₀)) 2 (multivariateGaussian x₀ S₀) :=
      hsub.continuousLinearMap_comp B
    have heq : (fun x ↦ T x - x) = fun x ↦ (x₁ - x₀) + B (x - x₀) := by
      funext x
      rw [Matrix.toEuclideanCLM_apply]
      simp only [T, map_sub, toEuclideanLin_one, LinearMap.sub_apply, LinearMap.id_coe, id_eq]
      module
    rw [heq]
    exact (memLp_const (x₁ - x₀)).add hL
  have hint : ∫⁻ x, ‖T x - x‖ₑ ∂(multivariateGaussian x₀ S₀) < ∞ :=
    (hT_mem.integrable one_le_two).2
  obtain ⟨v, hv, _⟩ := TauCeti.exists_isContinuityEquation_map_smul_add_smul
    (multivariateGaussian x₀ S₀) hT_cont.measurable hint
  refine ⟨v, ?_⟩
  have hpath : ∀ t, (multivariateGaussian x₀ S₀).map (fun x ↦ (1 - t) • x + t • T x) =
      genCondPath S₀ S₁ t x₀ x₁ := fun t ↦ by
    rw [← map_genCondFlow_gaussian hS₀ S₁ t x₀ x₁]
    congr 1
    funext x
    simp only [T, genCondFlow_apply, genCondMat_def, map_add, map_smul, smul_add,
      toEuclideanLin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    module
  simpa only [hpath] using hv

end GeodesicAndBures

/-! ### 4. CDC-FM Geodesic Specialization and Non-Trivial `Fin 2` Witnesses -/

section CdcSpecializationAndWitness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 3.1**: for any positive
semidefinite `\Gamma`, `t \mapsto \mathcal{N}(t x_1, \Sigma_t^\Gamma)` is a constant-speed
`W_2`-geodesic segment from `\mathcal{N}(0, \mathbf{I})` to `\mathcal{N}(x_1, \Gamma)`. -/
theorem cdcCondPath_isGeodesicSegment {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (x₁ : EuclideanSpace ℝ ι) :
    TauCeti.IsGeodesicSegment
      (fun t ↦ TauCeti.Probability.gaussianWassersteinLaw (t • x₁) (cdcCondCov Γ t))
      (TauCeti.Probability.gaussianWassersteinLaw 0 (1 : Matrix ι ι ℝ))
      (TauCeti.Probability.gaussianWassersteinLaw x₁ Γ) := by
  have h := arbitraryGaussian_isGeodesicSegment (0 : EuclideanSpace ℝ ι) x₁ Matrix.PosDef.one hΓ
  simpa only [smul_zero, zero_add, genCondCov_one_left] using h

/-- **Uniqueness of the CDC-FM displacement geodesic**: any `W_2`-geodesic segment from
`\mathcal{N}(0, \mathbf{I})` to `\mathcal{N}(x_1, \Gamma)` (`\Gamma \succeq 0`) agrees on `[0, 1]`
with `cdcCondPath \Gamma t x_1`. -/
theorem cdcCondPath_isGeodesicSegment_unique {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (x₁ : EuclideanSpace ℝ ι) {γ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hγ' : TauCeti.IsGeodesicSegment γ'
      (TauCeti.Probability.gaussianWassersteinLaw 0 (1 : Matrix ι ι ℝ))
      (TauCeti.Probability.gaussianWassersteinLaw x₁ Γ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ' t = TauCeti.Probability.gaussianWassersteinLaw (t • x₁) (cdcCondCov Γ t) ∧
      ((γ' t).toProbabilityMeasure : Measure (EuclideanSpace ℝ ι)) = cdcCondPath Γ t x₁ := by
  intro t ht
  have h := arbitraryGaussian_displacement_geodesic_unique (0 : EuclideanSpace ℝ ι) x₁
    Matrix.PosDef.one hΓ hγ' t ht
  simp only [smul_zero, zero_add, genCondCov_one_left] at h
  refine ⟨h, ?_⟩
  rw [h, TauCeti.Probability.gaussianWassersteinLaw_coe, cdcCondPath_def]

/-- Closed-form squared Bures–Wasserstein distance between `\mathcal{N}(0, \mathbf{I})` and
`\mathcal{N}(x_1, \Gamma)` for `\Gamma \succeq 0`. -/
theorem cdcCondPath_wassersteinEDist_sq_bures {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (x₁ : EuclideanSpace ℝ ι) :
    TauCeti.wassersteinEDist 2 (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian x₁ Γ) ^
        (2 : ℝ) =
      ENNReal.ofReal (‖x₁‖ ^ 2 + (Fintype.card ι : ℝ) + Matrix.trace Γ -
        2 * Matrix.trace (CFC.sqrt Γ)) := by
  rw [← multivariateGaussian_zero_one,
    wassersteinEDist_two_arbitraryGaussian_bures 0 x₁ Matrix.PosSemidef.one hΓ]
  simp [CFC.sqrt_one, Matrix.trace_one]

/-- **Non-trivial `Fin 2` witness (general non-commuting / singular covariances)**:
with non-diagonal `S₀ = [[2, 1], [1, 2]] \succ 0` and singular rank-1 `S₁ = diag(1, 0) \succeq 0`,
`S₀` and `S₁` do not commute (`S₀ S₁ \ne S₁ S₀`), `S₁` is not positive definite, and the joint
hypotheses of `arbitraryGaussian_displacement_geodesic`,
`arbitraryGaussian_displacement_geodesic_unique`, and endpoint recovery hold nontrivially. -/
theorem arbitraryGaussian_displacement_noncomm_singular_fin_two :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1 + B * Bᵀ
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    S₀.PosDef ∧ S₁.PosSemidef ∧ ¬ S₁.PosDef ∧ S₀ * S₁ ≠ S₁ * S₀ ∧ x₀ ≠ x₁ ∧
      (∃ γ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
        TauCeti.IsGeodesicSegment γ
          (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
          (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁) ∧
        (∀ γ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
          TauCeti.IsGeodesicSegment γ'
            (TauCeti.Probability.gaussianWassersteinLaw x₀ S₀)
            (TauCeti.Probability.gaussianWassersteinLaw x₁ S₁) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            γ' t = γ t ∧
            ((γ' t).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin 2))) =
              genCondPath S₀ S₁ t x₀ x₁) ∧
        genCondPath S₀ S₁ 0 x₀ x₁ = multivariateGaussian x₀ S₀ ∧
        genCondPath S₀ S₁ 1 x₀ x₁ = multivariateGaussian x₁ S₁) := by
  intro B S₀ S₁ x₀ x₁
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hS₀ : S₀.PosDef := Matrix.PosDef.one.add_posSemidef hBB
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₁_not_pd : ¬ S₁.PosDef := fun h ↦ by
    have hdet := h.det_pos
    simp [S₁, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  have hnoncomm : S₀ * S₁ ≠ S₁ * S₀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [S₀, S₁, B, Matrix.mul_apply] at h01
  have hxne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x₀, x₁] at h0
  obtain ⟨γ, hγ, hγt⟩ := arbitraryGaussian_displacement_geodesic x₀ x₁ hS₀ hS₁
  refine ⟨hS₀, hS₁, hS₁_not_pd, hnoncomm, hxne, γ, hγ, ?_,
    genCondPath_zero S₀ S₁ x₀ x₁, genCondPath_one hS₀ hS₁ x₀ x₁⟩
  intro γ' hγ' t ht
  have huniq := arbitraryGaussian_displacement_geodesic_unique x₀ x₁ hS₀ hS₁ hγ' t ht
  exact ⟨huniq.trans (hγt t ht).1.symm, by
    rw [huniq, ← (hγt t ht).1]; exact (hγt t ht).2⟩

/-- **Non-trivial `Fin 2` witness (CDC-FM rank-1 orthogonal projection `\Gamma`)**:
for the non-diagonal rank-1 projection
`\Gamma = \frac{1}{2}\begin{pmatrix}1&1\\1&1\end{pmatrix}`, `\Gamma \succeq 0`,
`\Gamma \not\succ 0`, `\Gamma^2 = \Gamma`, and `cdcCondPath \Gamma t x₁` is the unique
`W_2`-geodesic segment from `\mathcal{N}(0, \mathbf{I})` to `\mathcal{N}(x_1, \Gamma)`. -/
theorem cdcCondPath_rankOne_proj_fin_two :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (B * Bᵀ)
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    Γ.PosSemidef ∧ ¬ Γ.PosDef ∧ Γ * Γ = Γ ∧ Γ 0 1 ≠ 0 ∧
      TauCeti.IsGeodesicSegment
        (fun t ↦ TauCeti.Probability.gaussianWassersteinLaw (t • x₁) (cdcCondCov Γ t))
        (TauCeti.Probability.gaussianWassersteinLaw 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (TauCeti.Probability.gaussianWassersteinLaw x₁ Γ) ∧
      (∀ γ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)),
        TauCeti.IsGeodesicSegment γ'
          (TauCeti.Probability.gaussianWassersteinLaw 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (TauCeti.Probability.gaussianWassersteinLaw x₁ Γ) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ((γ' t).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin 2))) =
            cdcCondPath Γ t x₁) := by
  intro B Γ x₁
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hΓ : Γ.PosSemidef := hBB.smul (by norm_num)
  have hΓ_not_pd : ¬ Γ.PosDef := fun h ↦ by
    let v : Fin 2 → ℝ := ![1, -1]
    have hv : v ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      simp [v] at h00
    have hpos := h.re_dotProduct_pos hv
    simp [Γ, B, v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at hpos
  have hΓ_idem : Γ * Γ = Γ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ, B, Matrix.mul_apply]
  have hΓ01 : Γ 0 1 ≠ 0 := by
    simp [Γ, B, Matrix.mul_apply]
  refine ⟨hΓ, hΓ_not_pd, hΓ_idem, hΓ01, cdcCondPath_isGeodesicSegment hΓ x₁, ?_⟩
  intro γ' hγ' t ht
  exact (cdcCondPath_isGeodesicSegment_unique hΓ x₁ hγ' t ht).2

end CdcSpecializationAndWitness

end Papers.arxiv_2510_05930

end
