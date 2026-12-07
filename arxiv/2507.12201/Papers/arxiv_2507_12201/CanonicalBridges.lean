module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tian, Pengfei Jin, Mingze Yuan, Na Li,
   Bo Zeng, Quanzheng Li, "RODS: Robust Optimization Inspired Diffusion Sampling for Detecting
   and Reducing Hallucination in Generative Models", arXiv:2507.12201 (v2),
   https://arxiv.org/abs/2507.12201v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.Basic
public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.FokkerPlanck
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2507_12201.CurvatureDetection
public import Papers.arxiv_2507_12201.DiffusionFoundations
public import Papers.arxiv_2507_12201.ProximalContinuation
public import Papers.arxiv_2507_12201.RobustSampling
public import Papers.arxiv_2507_12201.WitnessesAndErrata
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Canonical Library Bridges and Additional Witnesses for RODS

This module connects the core definitions in `Papers.arxiv_2507_12201` to canonical carriers in
`Mathlib`, `TauCeti`, and `PaperLib`, and provides supplementary non-vacuity witnesses and a
two-dimensional counterexample for the missing dimension factor in the continuation log-density
shift:

1. **Multivariate Gaussian & mixture densities** (`TauCeti.Probability`): bridges
   `isoGaussianDensity` and `gaussianMixtureDensity` on `EuclideanSpace ℝ (Fin d)` to
   `TauCeti.Probability.multivariateGaussianPDFReal`,
   `TauCeti.Probability.multivariateGaussianMixturePDFReal`, and
   `TauCeti.Probability.multivariateGaussianMixtureMeasure`, including Gaussian convolution
   (`integral_multivariateGaussianMixturePDFReal_conv`) and Theorem 1 continuation equivalence
   (`neg_log_multivariateGaussianMixturePDFReal_eq_continuationObj_add`,
   `isMinOn_continuationObj_iff_multivariateGaussianMixturePDFReal`).
2. **Probability flow ODE velocity, score, & Bayes MMSE denoiser**
   (`PaperLib.InformationTheory`): bridges `pfOdeVelocity`, `edmPfOdeVelocity`,
   `gaussianMixtureDensity`, and `mmseDenoiser` to `InformationTheory.probFlowVelocity`,
   `InformationTheory.densityScore`, the normalized Bayes posterior expectation
   (`mmseDenoiser_eq_bayes_posterior_expectation`), and the EDM parameterizations
   (`edm_parameterizations_mmseDenoiser_eq`).
3. **Moreau–Yosida resolvent & proximal operator** (`TauCeti` & `VariationalAnalysis`): bridges
   `proxSubproblem` and `proxPoint` to `TauCeti.moreauYosidaResolvent` and
   `VariationalAnalysis.proximalOp` for both Lipschitz-gradient and general convex objectives
   (`proxPoint_eq_proximalOp_of_convexOn`).
4. **Full vs. practical RODS curvature detector & empirical ROC bridge** (`ProbabilityTheory`):
   introduces `rodsFullCurvatureDetector`, bounds `rodsCurvatureDetector` above by it, and relates
   `empiricalTPR` / `empiricalFPR` to `ProbabilityTheory.empiricalTpr` / `empiricalFpr` and
   strict-threshold ROC monotonicity (`empiricalROC_strict_monotone`).
5. **Non-vacuity witnesses** for the continuation method, Euler trajectory equivalence, and an
   end-to-end Gaussian-mixture MMSE-RODS step (`exists_genuine_mmse_rods_witness`).
6. **Two-dimensional counterexample** showing that replacing the exact `d / 2` log-variance shift
   by `1 / 2` fails in dimension `d = 2`.

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2507_12201

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

/-! ## 1. Canonical Multivariate Gaussian and Mixture Density Bridges -/

private lemma posDef_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hv

private lemma inv_smul_one {d : ℕ} {v : ℝ} (hv : v ≠ 0) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv, one_mul, one_smul]

private lemma simplex_weights_nonneg {K : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin K)) :
    ∀ i : Fin K, 0 ≤ (p.weights i : ℝ) := fun i ↦ (p.weights i).coe_nonneg

private lemma sum_simplex_weights {K : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin K)) :
    ∑ i : Fin K, (p.weights i : ℝ) = 1 := by
  have hnn : ∑ i : Fin K, p.weights i = 1 := by
    have ht := p.total
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
  exact_mod_cast hnn

/-- On `EuclideanSpace ℝ (Fin d)`, `isoGaussianDensity` with scalar variance `v > 0` equals the
canonical multivariate Gaussian PDF `TauCeti.Probability.multivariateGaussianPDFReal` with
isotropic covariance `v • 1`. -/
theorem isoGaussianDensity_eq_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    isoGaussianDensity (EuclideanSpace ℝ (Fin d)) μ v x =
      TauCeti.Probability.multivariateGaussianPDFReal μ
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [isoGaussianDensity_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ
      (v • (1 : Matrix (Fin d) (Fin d) ℝ))) x]
  simp only [finrank_euclideanSpace_fin, Fintype.card_fin]
  have hdet : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det = v ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpref : (2 * Real.pi * v) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (v ^ d) ^ (-(1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_natCast v d, ← Real.rpow_mul hv.le]
    congr 2; ring
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x - μ) = x - μ := by
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hinner : ⟪x - μ, ((v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (x - μ)⟫ =
      v⁻¹ * ‖x - μ‖ ^ 2 := by
    rw [inv_smul_one hv.ne', map_smul, LinearMap.smul_apply, hone,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hexp : -‖x - μ‖ ^ 2 / (2 * v) = -(v⁻¹ * ‖x - μ‖ ^ 2) / 2 := by
    have hv_ne : v ≠ 0 := hv.ne'; field_simp
  rw [hdet, hpref, hinner, hexp]

/-- On `EuclideanSpace ℝ (Fin d)`, `gaussianMixtureDensity` with simplex weights `p` and positive
isotropic variance `v` equals `TauCeti.Probability.multivariateGaussianMixturePDFReal`. -/
theorem gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMixtureDensity (fun i ↦ (p.weights i : ℝ)) μ v x =
      TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
        (fun _ ↦ v • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [gaussianMixtureDensity_apply,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
      (fun _ _ ↦ posDef_smul_one hv) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [isoGaussianDensity_eq_multivariateGaussianPDFReal (μ i) hv x]

/-- The canonical isotropic Gaussian mixture probability measure
`TauCeti.Probability.multivariateGaussianMixtureMeasure` equals Lebesgue measure with density
`ENNReal.ofReal ∘ gaussianMixtureDensity`. -/
theorem multivariateGaussianMixtureMeasure_eq_withDensity_gaussianMixtureDensity {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {v : ℝ} (hv : 0 < v) :
    TauCeti.Probability.multivariateGaussianMixtureMeasure p μ
        (fun _ ↦ v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      MeasureTheory.volume.withDensity
        (fun x ↦ ENNReal.ofReal
          (gaussianMixtureDensity (fun i ↦ (p.weights i : ℝ)) μ v x)) := by
  rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity
    (fun _ _ ↦ posDef_smul_one hv)]
  congr 1; funext x
  rw [TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal,
    gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal p μ hv x]

/-- Gaussian convolution `p_t = p_0 * N(0, t^2 I)` stated directly on the canonical
`TauCeti.Probability.multivariateGaussianMixturePDFReal` and
`TauCeti.Probability.multivariateGaussianPDFReal` densities over `Convexity.StdSimplex`. -/
theorem integral_multivariateGaussianMixturePDFReal_conv {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
        (fun _ ↦ σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) y *
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) (x - y) =
    TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
      (fun _ ↦ (σ₀ ^ 2 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  simp_rw [← gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal p μ (sq_pos_of_pos hσ₀),
    ← isoGaussianDensity_eq_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d))
      (sq_pos_of_ne_zero ht),
    ← gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal p μ
      (by positivity : 0 < σ₀ ^ 2 + t ^ 2)]
  exact integral_gaussianMixtureDensity_conv (fun i ↦ (p.weights i : ℝ)) μ hσ₀ ht x

/-- Exact Theorem 1 (`thm:equivalence`) log-density shift bridge stated directly on
`TauCeti.Probability.multivariateGaussianMixturePDFReal` and `Convexity.StdSimplex`. -/
theorem neg_log_multivariateGaussianMixturePDFReal_eq_continuationObj_add {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
      (fun _ ↦ (σ₀ ^ 2 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
      continuationObj (fun i ↦ (p.weights i : ℝ)) μ σ₀ t x -
        (d : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) := by
  rw [← gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal p μ
      (by positivity : 0 < σ₀ ^ 2 + t ^ 2) x,
    neg_log_gaussianMixtureDensity_eq_continuationObj_add
      (fun i ↦ (p.weights i : ℝ)) μ hσ₀ (simplex_weights_nonneg p) (sum_simplex_weights p) t x,
    finrank_euclideanSpace_fin]

/-- Theorem 1 (`thm:equivalence`) global/constrained minimizer equivalence stated directly on
`continuationObj` and `-Real.log ∘ TauCeti.Probability.multivariateGaussianMixturePDFReal`. -/
theorem isMinOn_continuationObj_iff_multivariateGaussianMixturePDFReal {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (t : ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (continuationObj (fun i ↦ (p.weights i : ℝ)) μ σ₀ t) S xStar ↔
      IsMinOn (fun x ↦ -Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
        (fun _ ↦ (σ₀ ^ 2 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) S xStar := by
  have hfun : (fun x ↦ -Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal p μ
      (fun _ ↦ (σ₀ ^ 2 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) =
      fun x ↦ -Real.log (gaussianMixtureDensity (fun i ↦ (p.weights i : ℝ)) μ
        (σ₀ ^ 2 + t ^ 2) x) := funext fun x ↦ by
    rw [gaussianMixtureDensity_eq_multivariateGaussianMixturePDFReal p μ
      (by positivity : 0 < σ₀ ^ 2 + t ^ 2) x]
  rw [hfun]
  exact isMinOn_continuationObj_iff (fun i ↦ (p.weights i : ℝ)) μ hσ₀
    (simplex_weights_nonneg p) (sum_simplex_weights p) t S xStar

/-- Existence of a minimizer on `S` for `continuationObj` is equivalent to existence of a
minimizer on `S` for `-Real.log ∘ TauCeti.Probability.multivariateGaussianMixturePDFReal`. -/
theorem exists_isMinOn_continuationObj_iff_multivariateGaussianMixturePDFReal {d K : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (t : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    (∃ xStar, IsMinOn (continuationObj (fun i ↦ (p.weights i : ℝ)) μ σ₀ t) S xStar) ↔
      (∃ xStar, IsMinOn (fun x ↦ -Real.log (TauCeti.Probability.multivariateGaussianMixturePDFReal
        p μ (fun _ ↦ (σ₀ ^ 2 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) S xStar) :=
  exists_congr fun xStar ↦
    isMinOn_continuationObj_iff_multivariateGaussianMixturePDFReal p μ hσ₀ t S xStar

/-! ## 2. Canonical PF-ODE Velocity, Score, and Bayes MMSE Denoiser Bridges -/

/-- `pfOdeVelocity` coincides with `PaperLib.InformationTheory.probFlowVelocity` for
scalar-multiple identity diffusion `diffCoeff τ • ContinuousLinearMap.id ℝ E`. -/
theorem pfOdeVelocity_eq_probFlowVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (drift : E → ℝ → E) (diffCoeff : ℝ → ℝ) (score : E → ℝ → E) (x : E) (t : ℝ) :
    pfOdeVelocity drift diffCoeff score x t =
      PaperLib.InformationTheory.probFlowVelocity drift
        (fun _ τ ↦ diffCoeff τ • ContinuousLinearMap.id ℝ E) score x t := by
  rw [pfOdeVelocity_apply, PaperLib.InformationTheory.probFlowVelocity_def]
  simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_id, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  congr 1; ring_nf

/-- For `0 ≤ t`, `edmPfOdeVelocity` coincides with `PaperLib.InformationTheory.probFlowVelocity`
with zero drift and diffusion operator `√(2 * τ) • ContinuousLinearMap.id ℝ E`. -/
theorem edmPfOdeVelocity_eq_probFlowVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (score : E → ℝ → E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    edmPfOdeVelocity score x t =
      PaperLib.InformationTheory.probFlowVelocity (fun _ _ ↦ (0 : E))
        (fun _ τ ↦ √(2 * τ) • ContinuousLinearMap.id ℝ E) score x t := by
  rw [← pfOdeVelocity_edm_eq score x ht, pfOdeVelocity_eq_probFlowVelocity]

/-- Fokker–Planck continuity equation bridge for `pfOdeVelocity`: for a `C^2` spatial density `p`
with `0 < p x t` and spatially differentiable `drift`,
`PaperLib.InformationTheory.fokkerPlanckRhs` with scalar-multiple identity diffusion equals
`-divVec (p(·, t) • pfOdeVelocity ...)`. -/
theorem fokkerPlanckRhs_eq_neg_divVec_pfOdeVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (drift : E → ℝ → E) (diffCoeff : ℝ → ℝ) (p : E → ℝ → ℝ) (x : E) (t : ℝ)
    (hp_pos : 0 < p x t) (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x)
    (hdrift : DifferentiableAt ℝ (fun y ↦ drift y t) x) :
    PaperLib.InformationTheory.fokkerPlanckRhs drift
        (fun _ τ ↦ diffCoeff τ • ContinuousLinearMap.id ℝ E) p x t =
      -PaperLib.InformationTheory.divVec
        (fun y ↦ p y t • pfOdeVelocity drift diffCoeff
          (fun z τ ↦ PaperLib.InformationTheory.densityScore (fun u ↦ p u τ) z) y t) x := by
  have hfp := PaperLib.InformationTheory.fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity
    (G := fun _ τ ↦ diffCoeff τ • ContinuousLinearMap.id ℝ E)
    hp_pos hp contDiffAt_const hdrift
  have hdrift_eq : PaperLib.InformationTheory.driftCorrected drift
      (fun _ τ ↦ diffCoeff τ • ContinuousLinearMap.id ℝ E) = drift := by
    ext y τ; exact PaperLib.InformationTheory.driftCorrected_const_diffusion drift _ y τ
  rw [hdrift_eq] at hfp
  simpa only [← pfOdeVelocity_eq_probFlowVelocity] using hfp

/-- EDM Fokker–Planck continuity equation bridge for `edmPfOdeVelocity` at `0 ≤ t`. -/
theorem edm_fokkerPlanckRhs_eq_neg_divVec_edmPfOdeVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E → ℝ → ℝ) (x : E) {t : ℝ} (ht : 0 ≤ t)
    (hp_pos : 0 < p x t) (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) :
    PaperLib.InformationTheory.fokkerPlanckRhs (fun _ _ ↦ (0 : E))
        (fun _ τ ↦ √(2 * τ) • ContinuousLinearMap.id ℝ E) p x t =
      -PaperLib.InformationTheory.divVec
        (fun y ↦ p y t • edmPfOdeVelocity
          (fun z τ ↦ PaperLib.InformationTheory.densityScore (fun u ↦ p u τ) z) y t) x := by
  rw [fokkerPlanckRhs_eq_neg_divVec_pfOdeVelocity (fun _ _ ↦ (0 : E)) (fun τ ↦ √(2 * τ))
    p x t hp_pos hp (differentiableAt_const (0 : E))]
  simp_rw [pfOdeVelocity_edm_eq _ _ ht]

/-- `PaperLib.InformationTheory.densityScore` of a positive isotropic Gaussian mixture equals the
negation of the gradient of the negative log-density. -/
theorem densityScore_gaussianMixtureDensity_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E)
    {v : ℝ} (hv : 0 < v) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    PaperLib.InformationTheory.densityScore (gaussianMixtureDensity w μ v) x =
      -gradient (fun y ↦ -Real.log (gaussianMixtureDensity w μ v y)) x := by
  have hgrad := hasGradientAt_neg_log_gaussianMixtureDensity w μ hv hw_nonneg hw_sum x
  have hneg : HasGradientAt (fun y ↦ Real.log (gaussianMixtureDensity w μ v y))
      (-((1 / v) • (x - ∑ i : Fin K, posteriorWeight w μ v x i • μ i))) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    convert hgrad.hasFDerivAt.neg using 1
    ext y
    exact (neg_neg (Real.log (gaussianMixtureDensity w μ v y))).symm
  rw [PaperLib.InformationTheory.densityScore_apply, hneg.gradient, hgrad.gradient]

/-- Tweedie's denoiser identity phrased directly in terms of
`PaperLib.InformationTheory.densityScore`. -/
theorem tweedie_denoiser_eq_neg_smul_densityScore {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E)
    {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    (1 / t) • (x - mmseDenoiser w μ σ₀ t x) =
      (-t) • PaperLib.InformationTheory.densityScore
        (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2)) x := by
  rw [tweedie_denoiser_eq_smul_gradient w μ hσ₀ ht hw_nonneg hw_sum x,
    densityScore_gaussianMixtureDensity_eq w μ (by positivity) hw_nonneg hw_sum x,
    neg_smul, smul_neg, neg_neg]

/-- Instantiation of Eq. (3) (`edm_parameterizations_eq`) for the Gaussian-mixture score
`PaperLib.InformationTheory.densityScore`, noise prediction `t • score`, and Bayes denoiser
`mmseDenoiser w μ σ₀` when `0 < σ₀` and `t ≠ 0`. -/
theorem edm_parameterizations_mmseDenoiser_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ) (μ : Fin K → E)
    {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : E) :
    let score : E → ℝ → E := fun y s ↦
      PaperLib.InformationTheory.densityScore (gaussianMixtureDensity w μ (σ₀ ^ 2 + s ^ 2)) y
    let eps : E → ℝ → E := fun y s ↦ s • score y s
    edmPfOdeVelocity score x t = -eps x t ∧
      edmPfOdeVelocity score x t = (1 / t) • (x - mmseDenoiser w μ σ₀ t x) := by
  intro score eps
  refine edm_parameterizations_eq score eps (fun y s ↦ mmseDenoiser w μ σ₀ s y) x ht rfl ?_
  have hmul := congrArg (t • ·)
    (tweedie_denoiser_eq_neg_smul_densityScore w μ hσ₀ ht hw_nonneg hw_sum x)
  rw [smul_smul, mul_one_div_cancel ht, one_smul, smul_smul] at hmul
  have hsub : x - mmseDenoiser w μ σ₀ t x = -((t ^ 2) • score x t) := by
    calc x - mmseDenoiser w μ σ₀ t x = (t * -t) • score x t := hmul
      _ = -(t ^ 2) • score x t := by congr 1; ring
      _ = -((t ^ 2) • score x t) := neg_smul (t ^ 2) (score x t)
  rw [sub_eq_iff_eq_add] at hsub
  calc mmseDenoiser w μ σ₀ t x
      = (t ^ 2) • score x t + (-((t ^ 2) • score x t) + mmseDenoiser w μ σ₀ t x) :=
        (add_neg_cancel_left ((t ^ 2) • score x t) (mmseDenoiser w μ σ₀ t x)).symm
    _ = (t ^ 2) • score x t + x := congrArg ((t ^ 2) • score x t + ·) hsub.symm
    _ = x + (t ^ 2) • score x t := add_comm _ _

private lemma isoGaussianDensity_mul_zero_eq {d : ℕ}
    (m x y : EuclideanSpace ℝ (Fin d)) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y) =
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m (v₁ + v₂) x *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d))
          ((v₂ / (v₁ + v₂)) • m + (v₁ / (v₁ + v₂)) • x) (v₁ * v₂ / (v₁ + v₂)) y := by
  set v : ℝ := v₁ + v₂
  set vTilde : ℝ := v₁ * v₂ / v
  set mPost : EuclideanSpace ℝ (Fin d) := (v₂ / v) • m + (v₁ / v) • x
  have hv : 0 < v := by positivity
  have hvTilde : 0 < vTilde := by positivity
  rw [isoGaussianDensity_apply, isoGaussianDensity_apply,
    isoGaussianDensity_apply, isoGaussianDensity_apply, sub_zero]
  have hpref : (2 * Real.pi * v₁) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
      (2 * Real.pi * v₂) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
      (2 * Real.pi * vTilde) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; simp only [vTilde]; field_simp
  have hexp : -‖y - m‖ ^ 2 / (2 * v₁) + -‖x - y‖ ^ 2 / (2 * v₂) =
      -‖x - m‖ ^ 2 / (2 * v) + -‖y - mPost‖ ^ 2 / (2 * vTilde) := by
    set u : EuclideanSpace ℝ (Fin d) := y - mPost
    set z : EuclideanSpace ℝ (Fin d) := x - m
    have hsum1 : v₂ / v + v₁ / v = 1 := by simp only [v]; field_simp; ring
    have hym : y - m = u + (v₁ / v) • z := by
      have hm1 : m = (v₂ / v + v₁ / v) • m := by rw [hsum1, one_smul]
      calc y - m = u + (mPost - (v₂ / v + v₁ / v) • m) := by
            dsimp only [u]
            conv_lhs => rw [hm1]
            abel
        _ = u + (v₁ / v) • z := by
            dsimp only [mPost, z]
            rw [add_smul, smul_sub]
            abel
    have hxy : x - y = (v₂ / v) • z - u := by
      have hx1 : x = (v₂ / v + v₁ / v) • x := by rw [hsum1, one_smul]
      calc x - y = ((v₂ / v + v₁ / v) • x - mPost) - u := by
            dsimp only [u]
            conv_lhs => rw [hx1]
            abel
        _ = (v₂ / v) • z - u := by
            dsimp only [mPost, z]
            rw [add_smul, smul_sub]
            abel
    clear_value u z
    rw [hym, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity),
      hxy, norm_sub_sq_real, real_inner_smul_left, real_inner_comm z u, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
    simp only [vTilde, v]; field_simp; ring
  rw [mul_mul_mul_comm, hpref, ← Real.exp_add, hexp, Real.exp_add, mul_mul_mul_comm]

private lemma isoGaussianDensity_zero_toLp_eq {d : ℕ} {v : ℝ} (hv : 0 < v) (z : Fin d → ℝ) :
    isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (WithLp.toLp 2 z) =
      ∏ k : Fin d, (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((2 * v)⁻¹ * (z k) ^ 2)) := by
  rw [isoGaussianDensity_apply, finrank_euclideanSpace_fin, sub_zero,
    EuclideanSpace.real_norm_sq_eq, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  congr 1
  · rw [← Real.rpow_natCast ((2 * Real.pi * v) ^ (-(1 : ℝ) / 2)) d,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_isoGaussianDensity_eq_one {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v) :
    Integrable (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v) ∧
      ∫ y : EuclideanSpace ℝ (Fin d), isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v y = 1 := by
  let c : ℝ := (2 * Real.pi * v) ^ (-(1 : ℝ) / 2)
  let b : ℝ := (2 * v)⁻¹
  have hb_pos : 0 < b := by positivity
  let g1 : Fin d → ℝ → ℝ := fun _ r ↦ c * Real.exp (-b * r ^ 2)
  have h1d_int : Integrable (fun r : ℝ ↦ c * Real.exp (-b * r ^ 2)) :=
    (integrable_exp_neg_mul_sq hb_pos).const_mul c
  have h1d_val : ∫ r : ℝ, c * Real.exp (-b * r ^ 2) = 1 := by
    rw [integral_const_mul, integral_gaussian b]
    have hc : c = (√(2 * Real.pi * v))⁻¹ := by
      dsimp only [c]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; ring_nf
    rw [hc]
    refine (sq_eq_sq₀ (by positivity) zero_le_one).1 ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), one_pow]
    simp only [b]; field_simp
  have hp := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    simpa only [MeasurableEquiv.coe_toLp] using
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hint0 : Integrable (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v) := by
    rw [← hp.integrable_comp_emb hemb, MeasureTheory.volume_pi]
    simpa only [Function.comp_def, isoGaussianDensity_zero_toLp_eq hv, neg_mul] using
      MeasureTheory.Integrable.fintype_prod fun _ : Fin d ↦ h1d_int
  have hval0 : ∫ u : EuclideanSpace ℝ (Fin d), isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u =
      1 := by
    have hint_map : AEStronglyMeasurable (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v)
        ((volume : Measure (Fin d → ℝ)).map (WithLp.toLp 2)) := by
      rw [hp.map_eq]; exact hint0.aestronglyMeasurable
    conv_lhs =>
      rw [← hp.map_eq, integral_map hemb.measurable.aemeasurable hint_map]
    have hcomp_val : ∀ z : Fin d → ℝ,
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (WithLp.toLp 2 z) =
          ∏ k : Fin d, g1 k (z k) := fun z ↦ by
      rw [isoGaussianDensity_zero_toLp_eq hv]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [g1, c, b]; ring_nf
    simp_rw [hcomp_val]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp only [g1, h1d_val, Finset.prod_const_one]
  have hshift : isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v =
      fun y ↦ isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (y - m) := funext fun y ↦ by
    simp only [isoGaussianDensity_apply, sub_zero]
  rw [hshift]
  exact ⟨hint0.comp_sub_right m,
    (integral_sub_right_eq_self (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v) m).trans hval0⟩

private lemma integrable_and_integral_finset_sum' {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact (ha_int.add hs_int).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hs_int, hs_eq]

private lemma integral_isoGaussianDensity_smul_self {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v y • y) ∧
    ∫ y : EuclideanSpace ℝ (Fin d),
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v y • y = m := by
  let c : ℝ := (2 * Real.pi * v) ^ (-(1 : ℝ) / 2)
  let b : ℝ := (2 * v)⁻¹
  have hb : 0 < b := by positivity
  have hp := PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    simpa only [MeasurableEquiv.coe_toLp] using
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hcoord_int : ∀ j : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u * u j) := fun j ↦ by
    let g : Fin d → ℝ → ℝ := fun k r ↦
      if k = j then c * (r * Real.exp (-b * r ^ 2)) else c * Real.exp (-b * r ^ 2)
    have hg_int : ∀ k : Fin d, Integrable (g k) := fun k ↦ by
      dsimp only [g]; split_ifs
      · exact (integrable_mul_exp_neg_mul_sq hb).const_mul c
      · exact (integrable_exp_neg_mul_sq hb).const_mul c
    have hcomp : ∀ z : Fin d → ℝ, (∏ k : Fin d, g k (z k)) =
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (WithLp.toLp 2 z) *
          (WithLp.toLp 2 z) j := fun z ↦ by
      rw [isoGaussianDensity_zero_toLp_eq hv, WithLp.ofLp_toLp]
      have hfactor : (∏ k : Fin d, (if k = j then z k else 1)) = z j := by simp
      rw [← hfactor, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [g, c, b]; split_ifs <;> ring_nf
    rw [← hp.integrable_comp_emb hemb, MeasureTheory.volume_pi]
    simpa only [Function.comp_def, ← hcomp] using MeasureTheory.Integrable.fintype_prod hg_int
  have hint0 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u) := by
    have hdecomp : (fun u : EuclideanSpace ℝ (Fin d) ↦
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d,
          (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u * u j) •
            EuclideanSpace.single j (1 : ℝ) := by
      ext u i; simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply, mul_comm]
    rw [hdecomp]
    exact (integrable_and_integral_finset_sum' Finset.univ fun j _ ↦
      (hcoord_int j).smul_const _).1
  have hval0 : ∫ u : EuclideanSpace ℝ (Fin d),
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u = 0 := by
    set I₀ : EuclideanSpace ℝ (Fin d) :=
      ∫ u : EuclideanSpace ℝ (Fin d), isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u
    have hneg_eq : I₀ = -I₀ := by
      calc I₀ = ∫ u : EuclideanSpace ℝ (Fin d),
              isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (-u) • (-u) :=
            (integral_neg_eq_self
              (fun u : EuclideanSpace ℝ (Fin d) ↦
                isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u) volume).symm
        _ = ∫ u : EuclideanSpace ℝ (Fin d),
              -(isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • u) :=
            integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
              simp [isoGaussianDensity_apply])
        _ = -I₀ := integral_neg _
    have htwo : (2 : ℝ) • I₀ = 0 := by
      rw [two_smul]
      conv_lhs => arg 2; rw [hneg_eq]
      exact add_neg_cancel I₀
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  obtain ⟨hint_one, hval_one⟩ :=
    integral_isoGaussianDensity_eq_one (0 : EuclideanSpace ℝ (Fin d)) hv
  have hint_shift : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • (u + m)) :=
    (hint0.add (hint_one.smul_const m)).congr
      (Filter.Eventually.of_forall fun u ↦ (smul_add _ _ _).symm)
  have hshift_fun : (fun y : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) m v y • y) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v (y - m) • ((y - m) + m) := by
    ext y; simp [isoGaussianDensity_apply]
  rw [hshift_fun]
  refine ⟨hint_shift.comp_sub_right m, ?_⟩
  rw [integral_sub_right_eq_self
    (fun u : EuclideanSpace ℝ (Fin d) ↦
      isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v u • (u + m)) m]
  simp_rw [smul_add]
  rw [integral_add hint0 (hint_one.smul_const m), integral_smul_const, hval0, hval_one,
    zero_add, one_smul]

/-- First-principles Bayes posterior expectation formula on `EuclideanSpace ℝ (Fin d)`:
`mmseDenoiser w μ σ₀ t x` equals the normalized posterior expectation
`(p_t(x))⁻¹ • ∫ y, (p_0(y) * N(x - y | 0, t^2 I)) • y` for `0 < σ₀`, `t ≠ 0`, and simplex
weights `w`. -/
theorem mmseDenoiser_eq_bayes_posterior_expectation {d K : ℕ}
    (w : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    {σ₀ t : ℝ} (hσ₀ : 0 < σ₀) (ht : t ≠ 0)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (x : EuclideanSpace ℝ (Fin d)) :
    mmseDenoiser w μ σ₀ t x =
      (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x)⁻¹ •
        ∫ y : EuclideanSpace ℝ (Fin d),
          (gaussianMixtureDensity w μ (σ₀ ^ 2) y *
            isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 (t ^ 2) (x - y)) • y := by
  set v₁ : ℝ := σ₀ ^ 2
  set v₂ : ℝ := t ^ 2
  set v : ℝ := v₁ + v₂
  set vTilde : ℝ := v₁ * v₂ / v
  have hv₁ : 0 < v₁ := sq_pos_of_pos hσ₀
  have hv₂ : 0 < v₂ := sq_pos_of_ne_zero ht
  have hv : 0 < v := by positivity
  have hvTilde : 0 < vTilde := by positivity
  have hmix_pos : 0 < gaussianMixtureDensity w μ v x :=
    gaussianMixtureDensity_pos w μ v x hw_nonneg hw_sum hv
  let mPost : Fin K → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (v₂ / v) • μ i + (v₁ / v) • x
  let coeff : Fin K → ℝ :=
    fun i ↦ w i * isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (μ i) v x
  have hterm_eq : ∀ y : EuclideanSpace ℝ (Fin d), ∀ i : Fin K,
      (w i * isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (μ i) v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y)) • y =
      coeff i • (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (mPost i) vTilde y • y) := by
    intro y i
    dsimp only [coeff, mPost]
    rw [mul_assoc (w i), isoGaussianDensity_mul_zero_eq (μ i) x y hv₁ hv₂, ← mul_assoc, mul_smul]
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (gaussianMixtureDensity w μ v₁ y *
        isoGaussianDensity (EuclideanSpace ℝ (Fin d)) 0 v₂ (x - y)) • y) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin K,
        coeff i • (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (mPost i) vTilde y • y) := by
    ext y
    rw [gaussianMixtureDensity_apply, Finset.sum_mul, Finset.sum_smul]
    simp_rw [hterm_eq y]
  have hterm : ∀ i : Fin K,
      ∫ y : EuclideanSpace ℝ (Fin d),
        coeff i • (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (mPost i) vTilde y • y) =
      coeff i • mPost i := fun i ↦ by
    rw [integral_smul, (integral_isoGaussianDensity_smul_self (mPost i) hvTilde).2]
  rw [hrew, (integrable_and_integral_finset_sum'
    (f := fun i (y : EuclideanSpace ℝ (Fin d)) ↦
      coeff i • (isoGaussianDensity (EuclideanSpace ℝ (Fin d)) (mPost i) vTilde y • y))
    Finset.univ fun i _ ↦
      (integral_isoGaussianDensity_smul_self (mPost i) hvTilde).1.smul (coeff i)).2]
  simp_rw [hterm]
  rw [Finset.smul_sum, mmseDenoiser_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, posteriorWeight_apply]
  congr 1
  · dsimp only [coeff, v]; ring
  · dsimp only [mPost, v, v₁, v₂]; exact add_comm _ _

/-! ## 3. Canonical Moreau–Yosida Resolvent and Proximal Operator Bridges -/

/-- Membership in `TauCeti.moreauYosidaResolvent` for the lifted real-valued objective
`z ↦ (f z : EReal)` is equivalent to global minimality of `proxSubproblem f (τ : ℝ) x`. -/
theorem mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem {E : Type*}
    [NormedAddCommGroup E] (f : E → ℝ) {τ : ℝ≥0} (hτ : 0 < τ) (x y : E) :
    y ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x ↔
      IsMinOn (proxSubproblem f (τ : ℝ) x) Set.univ y := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
  have hfun : (fun z : E ↦ (f z : EReal) + ((edist x z ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)) =
      fun z : E ↦ (proxSubproblem f (τ : ℝ) x z : EReal) := funext fun z ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, ← EReal.coe_add,
      proxSubproblem_apply, dist_comm, dist_eq_norm]
    congr 1; ring
  rw [hfun]
  exact ⟨fun hy _ hz ↦ EReal.coe_le_coe_iff.mp (hy hz),
    fun hy _ hz ↦ EReal.coe_le_coe_iff.mpr (hy hz)⟩

/-- When `∇ f` is `L`-Lipschitz and `(L : ℝ) * (τ : ℝ) < 1`, `proxPoint f (τ : ℝ) x` coincides
with the canonical proximal operator `VariationalAnalysis.proximalOp`. -/
theorem proxPoint_eq_proximalOp_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ≥0}
    (hf : ∀ u, DifferentiableAt ℝ f u) (hL : LipschitzWith L (gradient f))
    {τ : ℝ≥0} (hτ : 0 < τ) (hLτ : (L : ℝ) * (τ : ℝ) < 1) (x : E) :
    proxPoint f (τ : ℝ) x = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x := by
  have hτ' : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hne : (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x).Nonempty :=
    ⟨proxPoint f (τ : ℝ) x, (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem f hτ x _).mpr
      (isMinOn_proxPoint_of_lipschitzGrad hf hL hτ' hLτ x)⟩
  exact (proxPoint_eq_iff_isMinOn_of_lipschitzGrad hf hL hτ' hLτ x _).mpr
    ((mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem f hτ x _).mp
      (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hne))

/-- For any convex function `f` on `Set.univ`, `0 < τ`, and differentiable fixed point
`yStar = x - (τ : ℝ) • gradient f yStar`, `proxPoint f (τ : ℝ) x` coincides with
`VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x`. -/
theorem proxPoint_eq_proximalOp_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {τ : ℝ≥0} (hτ : 0 < τ) {x yStar : E} (hd : DifferentiableAt ℝ f yStar)
    (hy : yStar = x - (τ : ℝ) • gradient f yStar) :
    proxPoint f (τ : ℝ) x = VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x := by
  have hτ' : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hmin : IsMinOn (proxSubproblem f (τ : ℝ) x) Set.univ yStar :=
    (isMinOn_proxSubproblem_iff_of_convexOn
      (convexOn_proxSubproblem_of_convexOn hf hτ' x) hd hτ'.ne').mpr hy
  have hne : (TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) τ x).Nonempty :=
    ⟨yStar, (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem f hτ x yStar).mpr hmin⟩
  have hmin_op : IsMinOn (proxSubproblem f (τ : ℝ) x) Set.univ
      (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x) :=
    (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem f hτ x _).mp
      (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hne)
  rw [proxPoint_eq_of_convexOn hf hτ' hd hy]
  by_contra hne_xy
  have hmid := (strictConvexOn_proxSubproblem_of_convexOn hf hτ' x).2
    (Set.mem_univ yStar) (Set.mem_univ _) hne_xy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : proxSubproblem f (τ : ℝ) x yStar =
      proxSubproblem f (τ : ℝ) x (VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x) :=
    le_antisymm (hmin (Set.mem_univ _)) (hmin_op (Set.mem_univ _))
  simp only [smul_eq_mul, ← heq] at hmid
  have hle : proxSubproblem f (τ : ℝ) x yStar ≤
      proxSubproblem f (τ : ℝ) x
        ((1 / 2 : ℝ) • yStar +
          (1 / 2 : ℝ) • VariationalAnalysis.proximalOp (fun z ↦ (f z : EReal)) τ x) :=
    hmin (Set.mem_univ _)
  linarith

private lemma strongConvexOn_proxSubproblem_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ} (hR : ∀ i, ‖μ i - m‖ ≤ R)
    (t : ℝ) {η : ℝ} (hη : 0 < η)
    (hη_le : R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) (x : E) :
    StrongConvexOn Set.univ (1 / (σ₀ ^ 2 + t ^ 2))
      (proxSubproblem (continuationObj w μ σ₀ t) η x) := by
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  have hv : 0 < v := by positivity
  have hRη : R ^ 2 * η ≤ v ^ 2 := by
    rcases hη_le with rfl | hle
    · rw [zero_pow two_ne_zero, zero_mul]; positivity
    · by_cases hR0 : R = 0
      · subst hR0; rw [zero_pow two_ne_zero, zero_mul]; positivity
      · exact mul_comm η (R ^ 2) ▸ (le_div_iff₀ (sq_pos_of_ne_zero hR0)).mp hle
  let f : E → ℝ := continuationObj w μ σ₀ t
  let g : E → ℝ := proxSubproblem f η x
  let κ : ℝ := 1 / v
  let h : E → ℝ := fun y ↦ g y - κ / 2 * ‖y‖ ^ 2
  let H : E → E →L[ℝ] E := fun y ↦
    ((1 / v) • ContinuousLinearMap.id ℝ E - (1 / v ^ 2) • posteriorCovCLM w μ v y) +
      (1 / η - κ) • ContinuousLinearMap.id ℝ E
  have hg_grad : ∀ y : E, HasGradientAt g (gradient f y + (1 / η) • (y - x)) y := fun y ↦ by
    have hf' := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum t y
    have hq := hasGradientAt_proxSubproblem (x := x) hf' hη.ne'
    rwa [← hf'.gradient] at hq
  have hh_grad : ∀ y : E, HasGradientAt h (gradient g y - κ • y) y := fun y ↦ by
    have hq : HasGradientAt (fun z : E ↦ κ / 2 * ‖z‖ ^ 2) (κ • y) y := by
      simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add κ 0 y
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    have hgd := (hg_grad y).hasFDerivAt
    rw [← (hg_grad y).gradient] at hgd
    exact hgd.sub hq.hasFDerivAt
  have hh_hess : ∀ y ∈ (Set.univ : Set E), HasFDerivAt (gradient h) (H y) y := fun y _ ↦ by
    have hgrad_eq : gradient h = fun z ↦ gradient f z + (1 / η) • (z - x) - κ • z :=
      funext fun z ↦ by rw [(hh_grad z).gradient, (hg_grad z).gradient]
    rw [hgrad_eq]
    have h1 := (hasFDerivAt_gradient_continuationObj w μ hσ₀ hw_nonneg hw_sum t y).add
      (((hasFDerivAt_id y).sub_const x).const_smul (1 / η))
    have h2 : HasFDerivAt (fun z : E ↦ gradient f z + (1 / η) • (z - x) - κ • z)
        (((1 / v) • ContinuousLinearMap.id ℝ E - (1 / v ^ 2) • posteriorCovCLM w μ v y) +
          (1 / η) • ContinuousLinearMap.id ℝ E - κ • ContinuousLinearMap.id ℝ E) y :=
      h1.sub ((hasFDerivAt_id y).const_smul κ)
    convert h2 using 1; ext z; simp only [H, add_apply, sub_apply, smul_apply]; module
  have hh_pos : ∀ y ∈ (Set.univ : Set E), ∀ u : E, 0 ≤ ⟪H y u, u⟫ := fun y _ u ↦ by
    rw [real_inner_comm]
    simp only [H, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcov := inner_posteriorCovCLM_le w μ hv hw_nonneg hw_sum hR y u
    have hcov_scaled : (1 / v ^ 2) * ⟪u, posteriorCovCLM w μ v y u⟫ ≤
        (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hcov (by positivity)
    have hcoeff_nonneg : 0 ≤ (1 / v - R ^ 2 / v ^ 2 + (1 / η - κ)) * ‖u‖ ^ 2 := by
      have hcoeff_eq : (1 / v - R ^ 2 / v ^ 2 + (1 / η - κ)) * ‖u‖ ^ 2 =
          ((v ^ 2 - R ^ 2 * η) / (v ^ 2 * η)) * ‖u‖ ^ 2 := by simp only [κ]; field_simp; ring
      rw [hcoeff_eq]; have : 0 ≤ v ^ 2 - R ^ 2 * η := sub_nonneg.mpr hRη; positivity
    have hexp : (1 / v - R ^ 2 / v ^ 2 + (1 / η - κ)) * ‖u‖ ^ 2 =
        (1 / v) * ‖u‖ ^ 2 - (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) + (1 / η - κ) * ‖u‖ ^ 2 := by ring
    linarith
  exact strongConvexOn_iff_convex.mpr
    (TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun y _ ↦ (hh_grad y).differentiableAt) hh_hess hh_pos)

private lemma existsUnique_isMinOn_proxSubproblem_continuationObj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
    (w : Fin K → ℝ) (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ}
    (hR : ∀ i, ‖μ i - m‖ ≤ R) (t : ℝ) {η : ℝ} (hη : 0 < η)
    (hη_le : R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) (x : E) :
    ∃! yStar : E, IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) η x) Set.univ yStar := by
  let g : E → ℝ := proxSubproblem (continuationObj w μ σ₀ t) η x
  let κ : ℝ := 1 / (σ₀ ^ 2 + t ^ 2)
  have hκ : 0 < κ := by positivity
  have hstrong : StrongConvexOn Set.univ κ g :=
    strongConvexOn_proxSubproblem_continuationObj w μ hσ₀ hw_nonneg hw_sum hR t hη hη_le x
  have hg_cont : Continuous g :=
    ((continuous_continuationObj w μ hσ₀ hw_nonneg hw_sum).comp
      (continuous_const.prodMk continuous_id)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hg_grad0 : HasGradientAt g (gradient g 0) 0 := by
    have hf' := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum t 0
    have hq := hasGradientAt_proxSubproblem (x := x) hf' hη.ne'
    rwa [hq.gradient]
  have hcoerc : TauCeti.IsNormCoerciveOn (fun z : E ↦ (g z : EReal)) Set.univ := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (by positivity : 0 < κ / 4)
      (by norm_num : (1 : ℝ) ≤ 2) (β := ‖gradient g 0‖ ^ 2 / κ - g 0) fun y _ ↦ ?_
    rw [Real.rpow_two, EReal.coe_le_coe_iff]
    have hsub := hstrong.add_inner_add_half_le_of_hasFDerivAt hg_grad0.hasFDerivAt y
    rw [sub_zero] at hsub
    have hcs : -‖gradient g 0‖ * ‖y‖ ≤ ⟪gradient g 0, y⟫ := by
      linarith [neg_abs_le ⟪gradient g 0, y⟫, abs_real_inner_le_norm (gradient g 0) y]
    have hsq : 0 ≤ κ / 4 * (‖y‖ - 2 * ‖gradient g 0‖ / κ) ^ 2 := by positivity
    have hid : g 0 - ‖gradient g 0‖ * ‖y‖ + κ / 2 * ‖y‖ ^ 2 =
        κ / 4 * ‖y‖ ^ 2 - (‖gradient g 0‖ ^ 2 / κ - g 0) +
          κ / 4 * (‖y‖ - 2 * ‖gradient g 0‖ / κ) ^ 2 := by
      field_simp; ring
    linarith [neg_mul ‖gradient g 0‖ ‖y‖]
  obtain ⟨yStar, ⟨_, hyStar⟩, hyStar_uniq⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace Set.univ_nonempty isClosed_univ
    (hstrong.strictConvexOn hκ) (hg_cont.lowerSemicontinuous.lowerSemicontinuousOn Set.univ)
    (Or.inr hcoerc)
  exact ⟨yStar, hyStar, fun y hy ↦ hyStar_uniq y ⟨Set.mem_univ y, hy⟩⟩

/-- Under the sharp convexity step-size condition `R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2`,
`proxPoint (continuationObj w μ σ₀ t) (η : ℝ) x` coincides with
`VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x`. -/
theorem proxPoint_continuationObj_eq_proximalOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ} (hR : ∀ i, ‖μ i - m‖ ≤ R)
    (t : ℝ) {η : ℝ≥0} (hη : 0 < η)
    (hη_le : R = 0 ∨ (η : ℝ) ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) {x yStar : E}
    (hy : yStar = x - (η : ℝ) • gradient (continuationObj w μ σ₀ t) yStar) :
    proxPoint (continuationObj w μ σ₀ t) (η : ℝ) x =
      VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x := by
  have hη' : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_isMinOn_proxSubproblem_continuationObj
    w μ hσ₀ hw_nonneg hw_sum hR t hη' hη_le x
  have hmin : IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) (η : ℝ) x) Set.univ yStar :=
    (isMinOn_proxSubproblem_continuationObj_iff w μ hσ₀ hw_nonneg hw_sum hR t hη' hη_le x
      yStar).mpr hy
  have hprox_min : IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) (η : ℝ) x) Set.univ
      (proxPoint (continuationObj w μ σ₀ t) (η : ℝ) x) :=
    Classical.epsilon_spec ⟨yStar, hmin⟩
  have hne : (TauCeti.moreauYosidaResolvent
      (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x).Nonempty :=
    ⟨yStar, (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem _ hη x yStar).mpr hmin⟩
  have hop_min : IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) (η : ℝ) x) Set.univ
      (VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x) :=
    (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem _ hη x _).mp
      (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hne)
  exact (hu_uniq _ hprox_min).trans (hu_uniq _ hop_min).symm

/-- Under the sharp convexity step-size condition `R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2`,
`VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x = yStar` iff
`yStar = x - (η : ℝ) • gradient (continuationObj w μ σ₀ t) yStar`. -/
theorem proximalOp_continuationObj_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ} (hR : ∀ i, ‖μ i - m‖ ≤ R)
    (t : ℝ) {η : ℝ≥0} (hη : 0 < η)
    (hη_le : R = 0 ∨ (η : ℝ) ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) (x yStar : E) :
    VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x = yStar ↔
      yStar = x - (η : ℝ) • gradient (continuationObj w μ σ₀ t) yStar := by
  have hη' : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  obtain ⟨u, hu_min, hu_uniq⟩ := existsUnique_isMinOn_proxSubproblem_continuationObj
    w μ hσ₀ hw_nonneg hw_sum hR t hη' hη_le x
  have hne : (TauCeti.moreauYosidaResolvent
      (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x).Nonempty :=
    ⟨u, (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem _ hη x u).mpr hu_min⟩
  have hop_min : IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) (η : ℝ) x) Set.univ
      (VariationalAnalysis.proximalOp (fun z ↦ (continuationObj w μ σ₀ t z : EReal)) η x) :=
    (mem_moreauYosidaResolvent_iff_isMinOn_proxSubproblem _ hη x _).mp
      (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hne)
  rw [← isMinOn_proxSubproblem_continuationObj_iff w μ hσ₀ hw_nonneg hw_sum hR t hη' hη_le x yStar]
  refine ⟨fun h ↦ h ▸ hop_min, fun hy ↦ (hu_uniq _ hop_min).trans (hu_uniq _ hy).symm⟩

/-! ## 4. Full vs. Practical RODS Detector and Canonical ROC Bridge -/


/-- Full sphere-supremum RODS curvature detector `fullCurvatureIndex (rodsScoreField D t) ρ x`
at radius `ρ`, state `x`, and noise level `t`. -/
@[expose] noncomputable def rodsFullCurvatureDetector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : E → ℝ → E) (ρ : ℝ) (x : E) (t : ℝ) : ℝ :=
  fullCurvatureIndex (rodsScoreField D t) ρ x

/-- Definitional formula for `rodsFullCurvatureDetector`. -/
lemma rodsFullCurvatureDetector_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : E → ℝ → E) (ρ : ℝ) :
    rodsFullCurvatureDetector D ρ = fun x t ↦ fullCurvatureIndex (rodsScoreField D t) ρ x := rfl

/-- Pointwise evaluation of `rodsFullCurvatureDetector`. -/
@[simp, grind =]
lemma rodsFullCurvatureDetector_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : E → ℝ → E) (ρ : ℝ) (x : E) (t : ℝ) :
    rodsFullCurvatureDetector D ρ x t = fullCurvatureIndex (rodsScoreField D t) ρ x := rfl

/-- `rodsFullCurvatureDetector D ρ x t` is unconditionally nonnegative. -/
theorem rodsFullCurvatureDetector_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (D : E → ℝ → E) (ρ : ℝ) (x : E) (t : ℝ) :
    0 ≤ rodsFullCurvatureDetector D ρ x t :=
  fullCurvatureIndex_nonneg (rodsScoreField D t) ρ x

/-- The practical single-perturbation RODS curvature detector is bounded above by the full
sphere-supremum RODS curvature detector on finite-dimensional nontrivial spaces. -/
theorem rodsCurvatureDetector_le_rodsFullCurvatureDetector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (D : E → ℝ → E) (ρ : ℝ) (x : E) (t : ℝ) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm (rodsScoreField D t) (x + δ)) (Metric.sphere 0 ρ))
    (hgrad : ContinuousOn (fun δ ↦ gradient (scoreNorm (rodsScoreField D t)) (x + δ))
      (Metric.sphere 0 ρ)) :
    rodsCurvatureDetector D ρ x t ≤ rodsFullCurvatureDetector D ρ x t :=
  approxCurvatureIndex_le_fullCurvatureIndex (rodsScoreField D t) ρ x hρ hcont hgrad

/-- Second-order Taylor remainder bridge for `scoreNorm v` via `Optimization.quadraticModel`
and `Optimization.segmentOscillation` on `Metric.closedBall x ρ`. -/
theorem abs_scoreNorm_sub_quadraticModel_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x δ : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : δ ∈ Metric.closedBall (0 : E) ρ)
    (hH : ContinuousOn (scoreNormHessian v) (Metric.closedBall x ρ))
    (hdiff : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (scoreNorm v) y)
    (hgrad : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (gradient (scoreNorm v)) y) :
    |scoreNorm v (x + δ) -
        Optimization.quadraticModel (scoreNorm v x) (gradient (scoreNorm v) x)
          (scoreNormHessian v x) x (x + δ)| ≤
      (1 / 2 : ℝ) * Optimization.segmentOscillation (scoreNormHessian v) x δ * ‖δ‖ ^ 2 := by
  have hδ_norm : ‖δ‖ ≤ ρ := mem_closedBall_zero_iff.mp hδ
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • δ ∈ Metric.closedBall x ρ := fun τ hτ ↦ by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
    exact (mul_le_mul hτ.2 hδ_norm (norm_nonneg δ) zero_le_one).trans_eq (one_mul ρ)
  have hxp : x + δ ∈ Metric.closedBall x ρ := by
    simpa only [one_smul] using hmem 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hH_eq : scoreNormHessian v = Optimization.gradHessian (scoreNorm v) :=
    funext fun y ↦ scoreNormHessian_def v y
  rw [hH_eq] at hH ⊢
  exact Optimization.abs_sub_quadraticModel_gradHessian_le_half_segmentOscillation
    (convex_closedBall x ρ) (Metric.mem_closedBall_self hρ) hxp hH
    (fun τ hτ ↦ hdiff _ (hmem τ hτ)) (fun τ hτ ↦ hgrad _ (hmem τ hτ))

private lemma card_subtype_filter_eq {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter fun x : {y // y ∈ S.filter p} ↦ q x.1).card =
      (S.filter fun y ↦ p y ∧ q y).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun y hy ↦ ?_
  · rw [Finset.mem_filter] at hx ⊢; exact ⟨(Finset.mem_filter.mp x.2).1,
    (Finset.mem_filter.mp x.2).2, hx.2⟩
  · rw [Finset.mem_filter] at hy
    exact ⟨⟨y, Finset.mem_filter.mpr ⟨hy.1, hy.2.1⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hy.2.2⟩, rfl⟩

private lemma subtype_rate_le {α : Type*} (S : Finset α) (isHall : α → Bool) (b : Bool)
    (index : α → ℝ) (ε : ℝ) :
    ((Finset.univ.filter fun x : {y // y ∈ S.filter (fun z ↦ isHall z = b)} ↦
        ε < index x.1).card : ℝ) / Fintype.card {y // y ∈ S.filter (fun z ↦ isHall z = b)} ≤
    (if (S.filter fun y ↦ isHall y = b).card = 0 then (0 : ℝ) else
      ((S.filter fun y ↦ isHall y = b ∧ ε ≤ index y).card : ℝ) /
        (S.filter fun y ↦ isHall y = b).card) := by
  rw [Fintype.card_coe, card_subtype_filter_eq S (fun y ↦ isHall y = b) (fun y ↦ ε < index y)]
  split_ifs with h0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((S.filter fun y ↦ isHall y = b).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsub : S.filter (fun y ↦ isHall y = b ∧ ε < index y) ⊆
        S.filter (fun y ↦ isHall y = b ∧ ε ≤ index y) := fun y hy ↦ by
      rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.1, hy.2.2.le⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hpos.le

private lemma subtype_rate_eq_of_ne {α : Type*} (S : Finset α) (isHall : α → Bool) (b : Bool)
    (index : α → ℝ) (ε : ℝ) (hne : ∀ x ∈ S, isHall x = b → index x ≠ ε) :
    ((Finset.univ.filter fun x : {y // y ∈ S.filter (fun z ↦ isHall z = b)} ↦
        ε < index x.1).card : ℝ) / Fintype.card {y // y ∈ S.filter (fun z ↦ isHall z = b)} =
    (if (S.filter fun y ↦ isHall y = b).card = 0 then (0 : ℝ) else
      ((S.filter fun y ↦ isHall y = b ∧ ε ≤ index y).card : ℝ) /
        (S.filter fun y ↦ isHall y = b).card) := by
  classical
  rw [Fintype.card_coe, card_subtype_filter_eq S (fun y ↦ isHall y = b) (fun y ↦ ε < index y)]
  split_ifs with h0
  · simp [h0]
  · exact congrArg (fun n : ℕ ↦ (n : ℝ) / ((S.filter fun y ↦ isHall y = b).card : ℝ))
      (congrArg Finset.card (Finset.filter_congr (p := fun y ↦ isHall y = b ∧ ε < index y)
        (q := fun y ↦ isHall y = b ∧ ε ≤ index y) fun y hy ↦
        ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 (hne y hy h.1).symm⟩⟩))

/-- The canonical strict-threshold `ProbabilityTheory.empiricalTpr` on the positive subtype
`{y // y ∈ S.filter (fun z ↦ isHall z = true)}` is bounded above by the nonstrict-threshold
`empiricalTPR`. -/
theorem empiricalTpr_le_empiricalTPR {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    ProbabilityTheory.empiricalTpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = true)} ↦ index x.1) ε ≤
      empiricalTPR S isHall index ε := by
  rw [ProbabilityTheory.empiricalTpr_def, empiricalTPR_def]
  exact subtype_rate_le S isHall true index ε

/-- When no positive sample achieves exact score `ε`, `ProbabilityTheory.empiricalTpr` and
`empiricalTPR` coincide. -/
theorem empiricalTpr_eq_empiricalTPR_of_ne {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) (hne : ∀ x ∈ S, isHall x = true → index x ≠ ε) :
    ProbabilityTheory.empiricalTpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = true)} ↦ index x.1) ε =
      empiricalTPR S isHall index ε := by
  rw [ProbabilityTheory.empiricalTpr_def, empiricalTPR_def]
  exact subtype_rate_eq_of_ne S isHall true index ε hne

/-- The canonical strict-threshold `ProbabilityTheory.empiricalFpr` on the negative subtype
`{y // y ∈ S.filter (fun z ↦ isHall z = false)}` is bounded above by the nonstrict-threshold
`empiricalFPR`. -/
theorem empiricalFpr_le_empiricalFPR {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    ProbabilityTheory.empiricalFpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = false)} ↦ index x.1) ε ≤
      empiricalFPR S isHall index ε := by
  rw [ProbabilityTheory.empiricalFpr_def, empiricalFPR_def]
  exact subtype_rate_le S isHall false index ε

/-- When no negative sample achieves exact score `ε`, `ProbabilityTheory.empiricalFpr` and
`empiricalFPR` coincide. -/
theorem empiricalFpr_eq_empiricalFPR_of_ne {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) (hne : ∀ x ∈ S, isHall x = false → index x ≠ ε) :
    ProbabilityTheory.empiricalFpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = false)} ↦ index x.1) ε =
      empiricalFPR S isHall index ε := by
  rw [ProbabilityTheory.empiricalFpr_def, empiricalFPR_def]
  exact subtype_rate_eq_of_ne S isHall false index ε hne

/-- Strict-threshold ROC monotonicity (`> ε`, Section 4.1) on the canonical positive and negative
subtypes of `(S, isHall, index)`: lowering `ε₁ ≤ ε₂` weakly increases both
`ProbabilityTheory.empiricalFpr` and `ProbabilityTheory.empiricalTpr`. -/
theorem empiricalROC_strict_monotone {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ProbabilityTheory.empiricalFpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = false)} ↦ index x.1) ε₂ ≤
      ProbabilityTheory.empiricalFpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = false)} ↦ index x.1) ε₁ ∧
    ProbabilityTheory.empiricalTpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = true)} ↦ index x.1) ε₂ ≤
      ProbabilityTheory.empiricalTpr
        (fun x : {y // y ∈ S.filter (fun z ↦ isHall z = true)} ↦ index x.1) ε₁ :=
  ⟨ProbabilityTheory.empiricalFpr_antitone _ hε,
    ProbabilityTheory.empiricalTpr_antitone _ hε⟩

/-! ## 5. Non-Vacuity Witnesses for Continuation, Euler Equivalence, and RODS -/

/-- Non-degenerate 1D witness for the continuation method: on `ℝ`, `f x = (x - 1) ^ 2` with
regularizer `R x = x ^ 2` and geometric schedule `λ_k = (1 / 2) ^ k` has exact minimizers
`x k = 1 / (1 + (1 / 2) ^ k)` with strictly evolving regularizer `R (x 0) < R (x 1)` and
objective values converging to `f 1`. -/
theorem exists_continuationMethod_witness :
    ∃ (f R : ℝ → ℝ) (lam₀ α : ℝ) (x : ℕ → ℝ) (xStar : ℝ),
      0 < lam₀ ∧ 0 < α ∧ α < 1 ∧
      (∀ k, IsMinOn (continuationSubproblem f R (continuationSchedule lam₀ α k)) Set.univ (x k)) ∧
      IsMinOn f Set.univ xStar ∧
      R (x 0) < R (x 1) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
  let f : ℝ → ℝ := fun y ↦ (y - 1) ^ 2
  let R : ℝ → ℝ := fun y ↦ y ^ 2
  let x : ℕ → ℝ := fun k ↦ 1 / (1 + (1 / 2 : ℝ) ^ k)
  have hmin : ∀ k : ℕ,
      IsMinOn (continuationSubproblem f R (continuationSchedule 1 (1 / 2) k)) Set.univ (x k) := by
    intro k y _
    set lam : ℝ := (1 / 2 : ℝ) ^ k
    have hden : 0 < 1 + lam := by positivity
    have hdiff : ((y - 1) ^ 2 + lam * y ^ 2) -
        ((1 / (1 + lam) - 1) ^ 2 + lam * (1 / (1 + lam)) ^ 2) =
        (1 + lam) * (y - 1 / (1 + lam)) ^ 2 := by field_simp [hden.ne']; ring
    change (1 / (1 + lam) - 1) ^ 2 + (1 * lam) * (1 / (1 + lam)) ^ 2 ≤
      (y - 1) ^ 2 + (1 * lam) * y ^ 2
    linarith [mul_nonneg hden.le (sq_nonneg (y - 1 / (1 + lam)))]
  have hminStar : IsMinOn f Set.univ 1 := fun y _ ↦ by
    change (1 - 1 : ℝ) ^ 2 ≤ (y - 1) ^ 2; norm_num; exact sq_nonneg _
  exact ⟨f, R, 1, 1 / 2, x, 1, by norm_num, by norm_num, by norm_num, hmin, hminStar,
    by simp only [R, x]; norm_num,
    tendsto_continuation_objective (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ Set.mem_univ _) hmin hminStar (Set.mem_univ _) (fun y _ ↦ sq_nonneg y)⟩

/-- Non-degenerate 1-step witness for `continuationEulerIter_eq_edmScaledEulerIter` showing
strictly non-trivial movement along the EDM-scaled Euler trajectory. -/
theorem exists_continuationEulerIter_witness :
    ∃ (f : ℝ → ℝ → ℝ) (t : ℕ → ℝ) (x₀ : ℝ),
      t 1 < t 0 ∧
      continuationEulerIter (fun s y ↦ s * f s y) t x₀ 1 = edmScaledEulerIter f t x₀ 1 ∧
      edmScaledEulerIter f t x₀ 1 ≠ x₀ ∧
      f (t 1) (edmScaledEulerIter f t x₀ 1) < f (t 0) x₀ := by
  let f : ℝ → ℝ → ℝ := fun _ y ↦ (1 / 2 : ℝ) * (y - 1) ^ 2
  let t : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hgrad : gradient (f (t 0)) (2 : ℝ) = 1 := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 (2 : ℝ) := (hasDerivAt_id (2 : ℝ)).sub_const 1
    have hderiv : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - 1) ^ 2) 1 (2 : ℝ) := by
      convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; norm_num
    have hga : HasGradientAt (f (t 0)) (1 : ℝ) (2 : ℝ) := by
      rw [hasGradientAt_iff_hasFDerivAt]; convert hderiv.hasFDerivAt using 1; ext; simp
    exact hga.gradient
  have hstep : edmScaledEulerIter f t 2 1 = 3 / 2 := by
    simp only [edmScaledEulerIter_succ_apply, edmScaledEulerIter_zero, hgrad, t]; norm_num
  exact ⟨f, t, 2, by simp only [t]; norm_num,
    continuationEulerIter_eq_edmScaledEulerIter f t 2 1,
    by rw [hstep]; norm_num, by rw [hstep]; simp only [f]; norm_num⟩

private noncomputable def bimodalPhi (r : ℝ) : ℝ := r - 1 + 2 / (Real.exp r + 1)

private noncomputable def bimodalPhiDeriv (r : ℝ) : ℝ :=
  (Real.exp (2 * r) + 1) / (Real.exp r + 1) ^ 2

private lemma hasDerivAt_bimodalPhi (r : ℝ) : HasDerivAt bimodalPhi (bimodalPhiDeriv r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 r := (hasDerivAt_id r).sub_const 1
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp s + 1) (Real.exp r) r :=
    (Real.hasDerivAt_exp r).add_const 1
  have hinv : HasDerivAt (fun s : ℝ ↦ 2 / (Real.exp s + 1))
      (2 * (-Real.exp r / (Real.exp r + 1) ^ 2)) r := by
    convert (hden.inv (by positivity : Real.exp r + 1 ≠ 0)).const_mul (2 : ℝ) using 1
    ext s; exact div_eq_mul_inv 2 (Real.exp s + 1)
  refine (h1.add hinv).congr_deriv ?_
  dsimp only [bimodalPhiDeriv]
  rw [show Real.exp (2 * r) = Real.exp r ^ 2 by rw [two_mul, Real.exp_add, sq]]
  field_simp; ring

private lemma bimodalPhi_strictMono : StrictMono bimodalPhi :=
  strictMono_of_deriv_pos fun r ↦ by
    rw [(hasDerivAt_bimodalPhi r).deriv]; dsimp only [bimodalPhiDeriv]; positivity

private lemma bimodalPhi_pos {r : ℝ} (hr : 0 < r) : 0 < bimodalPhi r := by
  have h0 : bimodalPhi 0 = 0 := by simp only [bimodalPhi, Real.exp_zero]; norm_num
  simpa only [h0] using bimodalPhi_strictMono hr

private lemma bimodalPhiDeriv_strictMonoOn_Ioi :
    StrictMonoOn bimodalPhiDeriv (Set.Ioi (0 : ℝ)) := by
  have hderiv : ∀ r : ℝ, HasDerivAt bimodalPhiDeriv
      (2 * Real.exp r * (Real.exp r - 1) / (Real.exp r + 1) ^ 3) r := fun r ↦ by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) r := (hasDerivAt_id r).const_mul (2 : ℝ)
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) + 1)
        (Real.exp (2 * r) * (2 * 1)) r :=
      ((Real.hasDerivAt_exp (2 * r)).comp r h2s).add_const (1 : ℝ)
    have hden := ((Real.hasDerivAt_exp r).add_const (1 : ℝ)).pow 2
    refine (hnum.div hden (by positivity : (Real.exp r + 1) ^ 2 ≠ 0)).congr_deriv ?_
    dsimp only [Pi.div_apply, Pi.pow_apply]
    rw [show Real.exp (2 * r) = Real.exp r ^ 2 by rw [two_mul, Real.exp_add, sq]]
    simp only [Nat.cast_ofNat]; field_simp; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hr; rw [(hderiv r).deriv]
  have hexp : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr; positivity

private lemma bimodal1d_edmDirection_eq (y : EuclideanSpace ℝ (Fin 1)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
    edmDirection (fun z s ↦ mmseDenoiser w μ 1 s z) 1 y =
      ((1 / 2 : ℝ) * bimodalPhi (y 0)) • e₀ := by
  intro e₀ w μ
  set r : ℝ := y 0
  have hy_eq : y = r • e₀ := by ext i; fin_cases i; simp [e₀, r]
  have hn0 : ‖y - μ 0‖ ^ 2 = (r - 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [μ, e₀, r]
  have hn1 : ‖y - μ 1‖ ^ 2 = (r + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [μ, e₀, r]
  set A : ℝ := (1 / 2 : ℝ) *
    ((2 * Real.pi * 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(r ^ 2 + 1) / 4))
  have hA : 0 < A := by positivity
  have ht0 : w 0 * isoGaussianDensity (EuclideanSpace ℝ (Fin 1)) (μ 0) 2 y =
      A * Real.exp (r / 2) := by
    rw [isoGaussianDensity_apply, finrank_euclideanSpace_fin, Nat.cast_one, hn0]
    simp only [w, Matrix.cons_val_zero, A]
    rw [show (2 : ℝ) * 2 = 4 by norm_num,
      show -(r - 1) ^ 2 / 4 = -(r ^ 2 + 1) / 4 + r / 2 by ring, Real.exp_add]; ring
  have ht1 : w 1 * isoGaussianDensity (EuclideanSpace ℝ (Fin 1)) (μ 1) 2 y =
      A * Real.exp (-r / 2) := by
    rw [isoGaussianDensity_apply, finrank_euclideanSpace_fin, Nat.cast_one, hn1]
    simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero, A]
    rw [show (2 : ℝ) * 2 = 4 by norm_num,
      show -(r + 1) ^ 2 / 4 = -(r ^ 2 + 1) / 4 + -r / 2 by ring, Real.exp_add]; ring
  have hmix : gaussianMixtureDensity w μ 2 y = A * (Real.exp (r / 2) + Real.exp (-r / 2)) := by
    rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, ht0, ht1]; ring
  have hdiff_γ : posteriorWeight w μ 2 y 0 - posteriorWeight w μ 2 y 1 =
      1 - 2 / (Real.exp r + 1) := by
    rw [posteriorWeight_apply, posteriorWeight_apply, ht0, ht1, hmix,
      mul_div_mul_left _ _ hA.ne', mul_div_mul_left _ _ hA.ne', ← sub_div]
    have hmul : (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (r / 2) = Real.exp r - 1 := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add,
        show r / 2 + r / 2 = r by ring, show -r / 2 + r / 2 = 0 by ring, Real.exp_zero]
    have hden : (Real.exp (r / 2) + Real.exp (-r / 2)) * Real.exp (r / 2) = Real.exp r + 1 := by
      rw [add_mul, ← Real.exp_add, ← Real.exp_add,
        show r / 2 + r / 2 = r by ring, show -r / 2 + r / 2 = 0 by ring, Real.exp_zero]
    rw [← mul_div_mul_right _ _ (Real.exp_pos (r / 2)).ne', hmul, hden]; field_simp; ring
  have hsum_γ : posteriorWeight w μ 2 y 0 + posteriorWeight w μ 2 y 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_posteriorWeight_eq_one w μ 2 y
      (fun i ↦ by fin_cases i <;> norm_num [w])
      (by rw [Fin.sum_univ_two]; norm_num [w]) (by norm_num : (0 : ℝ) < 2)
  have h12 : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  have h2 : (1 : ℝ) ^ 2 + 1 ^ 2 = 2 := by norm_num
  have hmmse : mmseDenoiser w μ 1 1 y =
      ((1 / 2 : ℝ) * (r + (1 - 2 / (Real.exp r + 1)))) • e₀ := by
    rw [mmseDenoiser_apply, Fin.sum_univ_two]
    simp only [h2, h12, hy_eq, μ, Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, smul_smul]
    calc posteriorWeight w ![e₀, -e₀] 2 (r • e₀) 0 • ((1 / 2 * r) • e₀ + (1 / 2 : ℝ) • e₀) +
            posteriorWeight w ![e₀, -e₀] 2 (r • e₀) 1 • ((1 / 2 * r) • e₀ + -((1 / 2 : ℝ) • e₀))
        = ((1 / 2 : ℝ) * ((posteriorWeight w μ 2 y 0 + posteriorWeight w μ 2 y 1) * r +
            (posteriorWeight w μ 2 y 0 - posteriorWeight w μ 2 y 1))) • e₀ := by
            rw [← hy_eq]; simp only [μ, smul_add, smul_neg, smul_smul]; module
      _ = ((1 / 2 : ℝ) * (r + (1 - 2 / (Real.exp r + 1)))) • e₀ := by
            rw [hsum_γ, one_mul, hdiff_γ]
  rw [edmDirection_apply, one_div, inv_one, one_smul, hmmse]
  conv_lhs => rw [hy_eq]
  rw [← sub_smul]; congr 1; dsimp only [bimodalPhi]; ring

private lemma bimodal1d_scoreNorm_eq (z : EuclideanSpace ℝ (Fin 1)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
    let D : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun u s ↦ mmseDenoiser w μ 1 s u
    scoreNorm (rodsScoreField D 1) z = (1 / 2 : ℝ) * |bimodalPhi (z 0)| := by
  intro e₀ w μ D
  rw [scoreNorm_apply, rodsScoreField_apply, one_div, inv_one, one_smul,
    bimodal1d_edmDirection_eq z, norm_smul, (by simp [e₀] : ‖e₀‖ = 1), mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma bimodal1d_gradient_scoreNorm_of_pos {y : EuclideanSpace ℝ (Fin 1)} (hy : 0 < y 0) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
    let D : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun z s ↦ mmseDenoiser w μ 1 s z
    gradient (scoreNorm (rodsScoreField D 1)) y =
      ((1 / 2 : ℝ) * bimodalPhiDeriv (y 0)) • e₀ := by
  intro e₀ w μ D
  let hp : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcoord_grad : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0 : ℝ)) e₀ z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hp.hasFDerivAt.congr_fderiv ?_
    ext u; change u 0 = ⟪e₀, u⟫; simp [e₀, EuclideanSpace.inner_single_left]
  have hcomp : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ bimodalPhi (u 0 : ℝ))
      (bimodalPhiDeriv (y 0) • e₀) y :=
    HasDerivAt.comp_hasGradientAt (g := fun u : EuclideanSpace ℝ (Fin 1) ↦ (u 0 : ℝ))
      (hasDerivAt_bimodalPhi (y 0)) (hcoord_grad y)
  have hphi_grad : HasGradientAt
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * bimodalPhi (u 0 : ℝ))
      (((1 / 2 : ℝ) * bimodalPhiDeriv (y 0)) • e₀) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp.hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    rw [← map_smul, smul_smul]
  have hev : (fun u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * bimodalPhi (u 0 : ℝ)) =ᶠ[𝓝 y]
      scoreNorm (rodsScoreField D 1) := by
    filter_upwards [(hcoord_grad y).continuousAt.eventually (Ioi_mem_nhds hy)] with u hu
    rw [bimodal1d_scoreNorm_eq u, abs_of_pos (bimodalPhi_pos hu)]
  exact (hphi_grad.congr_of_eventuallyEq hev.symm).gradient

/-- End-to-end non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` using the actual Gaussian-mixture
`mmseDenoiser`, actual `rodsCurvatureDetector`, and actual `casSingleStep` on `continuationObj`
inside `rodsStep`, demonstrating non-zero curvature detection, non-zero CAS perturbation, strict
divergence from `edmEulerStep` at high-risk thresholds `ε ≤ detector x₀ 1`, and exact reduction
to `edmEulerStep` at low-risk thresholds `detector x₀ 1 < ε`. -/
theorem exists_genuine_mmse_rods_witness :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧
      μ 0 ≠ μ 1 ∧
      let D : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun y s ↦ mmseDenoiser w μ 1 s y
      let detector : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
        rodsCurvatureDetector D 1
      let perturb : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun y s ↦ casSingleStep (continuationObj w μ 1 s) 1 y
      0 < detector x₀ 1 ∧
      perturb x₀ 1 ≠ 0 ∧
      (∀ ε : ℝ, ε ≤ detector x₀ 1 →
        rodsStep D detector perturb ε 1 (1 / 2) x₀ ≠ edmEulerStep D 1 (1 / 2) x₀) ∧
      (∀ ε : ℝ, detector x₀ 1 < ε →
        rodsStep D detector perturb ε 1 (1 / 2) x₀ = edmEulerStep D 1 (1 / 2) x₀) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
  let x₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  let D : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y s ↦ mmseDenoiser w μ 1 s y
  let detector : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := rodsCurvatureDetector D 1
  let perturb : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun y s ↦ casSingleStep (continuationObj w μ 1 s) 1 y
  have he₀_0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by rw [Fin.sum_univ_two]; norm_num [w]
  have hμ_ne : μ 0 ≠ μ 1 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [μ, e₀] at h0; norm_num at h0
  have hx₀0 : x₀ 0 = 2 := by simp [x₀, e₀]
  have hscore_cont : Continuous (scoreNorm (rodsScoreField D 1)) := by
    rw [funext bimodal1d_scoreNorm_eq]
    exact continuous_const.mul ((continuous_iff_continuousAt.2 fun r ↦
      (hasDerivAt_bimodalPhi r).continuousAt).comp (EuclideanSpace.proj (0 : Fin 1)).continuous).abs
  have hdet_pos : 0 < detector x₀ 1 := by
    dsimp only [detector]
    rw [rodsCurvatureDetector_apply, approxCurvatureIndex_def, curvatureDiff_apply]
    set δ : EuclideanSpace ℝ (Fin 1) := approxCurvaturePerturb (rodsScoreField D 1) 1 x₀
    have hδ_sph : δ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      approxCurvaturePerturb_mem_sphere (rodsScoreField D 1) 1 x₀ zero_le_one
        (hscore_cont.comp (continuous_const.add continuous_id)).continuousOn
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs] at hδ_sph
    have hpos_xδ : 0 < (x₀ + δ) 0 := by
      have hle : -1 ≤ δ 0 :=
        (abs_le.mp hδ_sph.le).1; simp only [PiLp.add_apply, hx₀0] at *; linarith
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
    rw [bimodal1d_gradient_scoreNorm_of_pos hpos_xδ,
      bimodal1d_gradient_scoreNorm_of_pos (by linarith [hx₀0] : 0 < x₀ 0), hx₀0] at heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one] at hc
    have hcoord_eq : (x₀ + δ) 0 = 2 :=
      bimodalPhiDeriv_strictMonoOn_Ioi.injOn hpos_xδ (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
        (by linarith)
    simp only [PiLp.add_apply, hx₀0] at hcoord_eq
    have hδ0 : δ 0 = 0 := by linarith
    rw [hδ0, abs_zero] at hδ_sph; norm_num at hδ_sph
  have hgrad_cont_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ‖gradient (continuationObj w μ 1 1) y‖) = scoreNorm (rodsScoreField D 1) := by
    ext y
    rw [scoreNorm_apply, rodsScoreField_apply, one_div, inv_one, one_smul,
      ← one_smul ℝ (gradient (continuationObj w μ 1 1) y),
      ← edmDirection_mmseDenoiser_eq w μ one_pos hw_nn hw_sum 1 y]
  have hpert_eq : perturb x₀ 1 = e₀ := by
    dsimp only [perturb]
    rw [casSingleStep_apply, hgrad_cont_eq,
      bimodal1d_gradient_scoreNorm_of_pos (by linarith [hx₀0] : 0 < x₀ 0), hx₀0]
    have hc_pos : 0 < (1 / 2 : ℝ) * bimodalPhiDeriv 2 := by dsimp only [bimodalPhiDeriv]; positivity
    rw [normalizedPerturb_of_ne_zero 1 (smul_ne_zero hc_pos.ne' he₀_ne), norm_smul,
      Real.norm_of_nonneg hc_pos.le, he₀_norm, mul_one, smul_smul,
      one_div_mul_cancel hc_pos.ne', one_smul]
  refine ⟨w, μ, x₀, hw_nn, hw_sum, hμ_ne, hdet_pos,
    by change perturb x₀ 1 ≠ 0; rw [hpert_eq]; exact he₀_ne, ?_, ?_⟩
  · intro ε hε
    rw [rodsStep_of_isHighRiskStep D detector perturb 1 (1 / 2) ((isHighRiskStep_iff _ _).mpr hε),
      edmEulerStep_apply, hpert_eq, bimodal1d_edmDirection_eq (x₀ + e₀),
      bimodal1d_edmDirection_eq x₀]
    intro heq
    have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v - x₀) heq
    simp only [add_sub_cancel_left] at hsub
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (smul_right_injective (EuclideanSpace ℝ (Fin 1)) (by norm_num : (1 / 2 - 1 : ℝ) ≠ 0) hsub)
    simp only [PiLp.smul_apply, he₀_0, smul_eq_mul, mul_one] at hc
    have hx₀e₀ : (x₀ + e₀) 0 = 3 := by rw [PiLp.add_apply, hx₀0]; simp [e₀]; norm_num
    rw [hx₀e₀, hx₀0] at hc
    linarith [bimodalPhi_strictMono (by norm_num : (2 : ℝ) < 3)]
  · intro ε hε
    exact rodsStep_of_not_isHighRiskStep D detector perturb 1 (1 / 2)
      (by rw [isHighRiskStep_iff, not_le]; exact hε)

/-! ## 6. Two-Dimensional Counterexample for the Missing Dimension Factor -/

/-- On `EuclideanSpace ℝ (Fin 2)`, replacing the exact dimension factor `d / 2 = 1` in the
continuation log-density bridge by the 1D coefficient `1 / 2` fails for the symmetric bimodal
mixture with equal weights and means `±e₀` at `σ₀ = 1`, `t = 1`, `x = 0`. -/
theorem exists_2d_continuation_dim_factor_ne_half :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ₀ t : ℝ),
      0 < σ₀ ∧ 0 < t ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ μ 0 ≠ μ 1 ∧
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) 0) ≠
        continuationObj w μ σ₀ t 0 - (1 / 2 : ℝ) * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  have hw_nonneg : ∀ i : Fin 2, 0 ≤ w i := fun i ↦ by fin_cases i <;> simp [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hμ_ne : μ 0 ≠ μ 1 := by
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [μ, e₀] at h0; norm_num at h0
  refine ⟨w, μ, 1, 1, by norm_num, by norm_num, hw_nonneg, hw_sum, hμ_ne, ?_⟩
  rw [neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ (by norm_num : (0 : ℝ) < 1)
    hw_nonneg hw_sum 1 0]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  intro hEq
  have hlog_eq : Real.log ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1 ^ 2)) = 0 := by linarith
  rw [show (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 1 ^ 2) = 1 / 2 by norm_num] at hlog_eq
  linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]

end Papers.arxiv_2507_12201
