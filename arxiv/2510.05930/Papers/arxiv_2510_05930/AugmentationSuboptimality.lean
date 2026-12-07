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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_05930.FlowMatching
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Barycenter

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.GeometricMean
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Unique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Naive Data Augmentation Equivalence and Suboptimality

This module formalizes Appendix B (`\label{section:dataaugmentation}`, Theorem 1
`\label{naiveaugmentation}` / `\label{thm: augmentation is non OT}`) of `arXiv:2510.05930v2`,
comparing Flow Matching (FM) with Gaussian data augmentation against Carré du Champ Flow
Matching (CDC-FM) displacement interpolation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_05930.naiveAugCondCov`, `naiveAugCondPath`,
  `map_naiveAug_prod_gaussian`: covariance `(1 - t)^2 \mathbf{I} + t^2 \Gamma` and Gaussian
  conditional probability path `\tilde{p}_t(\cdot \mid x_1)` induced by `(1 - t) a + t b` for
  independent `a \sim \mathcal{N}(0, \mathbf{I})` and `b \sim \mathcal{N}(x_1, \Gamma)`.
- `Papers.arxiv_2510_05930.augLossSample`, `augPointMeasure`, `augPointLoss`,
  `augPointLoss_marginalization_eq`, `hasFDerivAt_augPointLoss_eq_marginal`,
  `fderiv_augPointLoss_eq_marginal`, `exists_marginalVel_augPoint`,
  `exists_fderiv_augPointLoss_eq_marginalPath`: single-target conditional-expectation
  marginalization (Lipman et al., 2023, Theorem 2) and exact Fréchet gradient equivalence on
  `naiveAugCondPath`.
- `Papers.arxiv_2510_05930.augCondMeasure`, `augLoss`,
  `augLoss_eq_integral_augPointLoss`, `augLoss_marginalization_eq`,
  `hasFDerivAt_augLoss_eq_marginal`, `fderiv_augLoss_eq_marginal`, `exists_marginalVel_augCond`,
  `hasFDerivAt_augLoss_eq_integral_fderiv_point`, `fderiv_augLoss_eq_integral_fderiv_point`,
  `exists_fderiv_augLoss_eq_marginalPath`, `integral_pushforward_naiveAugCondPath`:
  full data-augmentation objective over `x_1 \sim \nu`, Fubini disintegration, Leibniz
  parameter-gradient interchange, and equivalence to FM with `naiveAugCondPath`.
- `Papers.arxiv_2510_05930.cdcCondCov_sub_naiveAugCondCov`, `cdcCondCov_ne_naiveAugCondCov`,
  `naiveAugCondPath_ne_cdcCondPath`, `naiveAugCondPath_fun_ne_cdcCondPath`,
  `naiveAugCondPath_not_isGeodesicSegment`: exact covariance gap `2t(1-t)\Gamma^{1/2}`,
  strict path separation on `(0, 1)` whenever `\Gamma \neq 0`, non-geodesicity in quadratic
  Wasserstein space `P_2`, and collapse at `\Gamma = 0`.
- `Papers.arxiv_2510_05930.naiveAugCondPath_ne_cdcCondPath_fin2`,
  `naiveAugCondPath_not_isGeodesicSegment_fin2`, `map_naiveAug_swap_weights_gaussian`,
  `naiveAug_swap_weights_mean_ne`, `exists_naiveAug_swap_weights_ne`: rank-one `Fin 2`
  separation witness and check of the weight-order typo in the proof at L724.

## Source correspondence

- `\label{eq:augmentation equivalent path}` (L647–650), `\label{naiveaugmentation}`
  (L642–660): `naiveAugCondCov`, `naiveAugCondPath`, `map_naiveAug_prod_gaussian`,
  `naiveAugCondPath_ne_cdcCondPath`, `naiveAugCondPath_fun_ne_cdcCondPath`.
- `\label{eq:CFM loss augmentation}` (L667–680), `\label{eq:augmentation proof lemma}`
  (L685–714): `augLossSample`, `augPointMeasure`, `augPointLoss`,
  `augPointLoss_marginalization_eq`, `fderiv_augPointLoss_eq_marginal`,
  `exists_fderiv_augPointLoss_eq_marginalPath`, `augCondMeasure`, `augLoss`,
  `augLoss_eq_integral_augPointLoss`, `fderiv_augLoss_eq_integral_fderiv_point`,
  `fderiv_augLoss_eq_marginal`, `exists_fderiv_augLoss_eq_marginalPath`,
  `integral_pushforward_naiveAugCondPath`.
- Path comparison & non-OT conclusion (L716–735): `cdcCondCov_sub_naiveAugCondCov`,
  `cdcCondCov_ne_naiveAugCondCov`, `naiveAugCondPath_not_isGeodesicSegment`,
  `naiveAugCondPath_zero_matrix_eq_cdcCondPath`.
- Proof L724 weight-swap note: `map_naiveAug_swap_weights_gaussian`,
  `naiveAug_swap_weights_mean_ne`, `exists_naiveAug_swap_weights_ne`.

## Formalization Notes

- Proof L724 writes `X = t a + (1 - t) b` for `a \sim \mathcal{N}(0, \mathbf{I})` and
  `b \sim \mathcal{N}(x_1, \Gamma(x_1))`, swapping the weights relative to L669
  (`(1 - t) X_0 + t Z`) and L722 (`\mathcal{N}(t X_1, (1 - t)^2 \mathbf{I} + t^2 \Gamma(X_1))`);
  `naiveAug_swap_weights_mean_ne` verifies that `t a + (1 - t) b` has mean `(1 - t) x_1 \neq t x_1`
  whenever `t \neq 1/2` and `x_1 \neq 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Ring Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2510_05930

/-! ### 1. Naive Data Augmentation Covariance and Conditional Path -/

section NaiveAugmentationCov

variable {ι : Type*} [DecidableEq ι]

/-- Covariance matrix `(1 - t)^2 \mathbf{I} + t^2 \Gamma` of the naive data-augmentation
conditional Gaussian path (`\ref{eq:augmentation equivalent path}`). -/
def naiveAugCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) + t ^ 2 • Γ

theorem naiveAugCondCov_def (Γ : Matrix ι ι ℝ) (t : ℝ) :
    naiveAugCondCov Γ t = (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) + t ^ 2 • Γ := by
  rw [naiveAugCondCov]

@[simp]
theorem naiveAugCondCov_zero (Γ : Matrix ι ι ℝ) : naiveAugCondCov Γ 0 = 1 := by
  simp [naiveAugCondCov_def]

@[simp]
theorem naiveAugCondCov_one (Γ : Matrix ι ι ℝ) : naiveAugCondCov Γ 1 = Γ := by
  simp [naiveAugCondCov_def]

@[simp]
theorem naiveAugCondCov_zero_matrix (t : ℝ) :
    naiveAugCondCov (0 : Matrix ι ι ℝ) t = (1 - t) ^ 2 • (1 : Matrix ι ι ℝ) := by
  simp [naiveAugCondCov_def]

/-- `naiveAugCondCov \Gamma t` is Hermitian whenever `\Gamma` is Hermitian. -/
theorem isHermitian_naiveAugCondCov {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsHermitian) (t : ℝ) :
    (naiveAugCondCov Γ t).IsHermitian := by
  rw [naiveAugCondCov_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ((1 - t) ^ 2))).add
    (hΓ.smul (IsSelfAdjoint.all (t ^ 2)))

/-- `naiveAugCondCov \Gamma t` is positive semidefinite for all `t \in \mathbb{R}` whenever
`\Gamma \succeq 0`. -/
theorem posSemidef_naiveAugCondCov {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : ℝ) :
    (naiveAugCondCov Γ t).PosSemidef := by
  rw [naiveAugCondCov_def]
  exact (Matrix.PosSemidef.one.smul (sq_nonneg (1 - t))).add (hΓ.smul (sq_nonneg t))

end NaiveAugmentationCov

section NaiveAugmentationPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conditional probability path `\tilde{p}_t(\cdot \mid x_1) =
\mathcal{N}(t x_1, (1 - t)^2 \mathbf{I} + t^2 \Gamma)` induced by naive Gaussian augmentation. -/
def naiveAugCondPath (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (t • x₁) (naiveAugCondCov Γ t)

theorem naiveAugCondPath_def (Γ : Matrix ι ι ℝ) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath Γ t x₁ = multivariateGaussian (t • x₁) (naiveAugCondCov Γ t) := by
  rw [naiveAugCondPath]

instance instIsProbabilityMeasureNaiveAugCondPath (Γ : Matrix ι ι ℝ) (t : ℝ)
    (x₁ : EuclideanSpace ℝ ι) : IsProbabilityMeasure (naiveAugCondPath Γ t x₁) := by
  rw [naiveAugCondPath_def]
  infer_instance

@[simp]
theorem naiveAugCondPath_zero (Γ : Matrix ι ι ℝ) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath Γ 0 x₁ = stdGaussian (EuclideanSpace ℝ ι) := by
  simp [naiveAugCondPath_def, multivariateGaussian_zero_one]

@[simp]
theorem naiveAugCondPath_one (Γ : Matrix ι ι ℝ) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath Γ 1 x₁ = multivariateGaussian x₁ Γ := by
  simp [naiveAugCondPath_def]

@[simp]
theorem naiveAugCondPath_zero_matrix (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath (0 : Matrix ι ι ℝ) t x₁ = stdCondPath 0 t x₁ := by
  simp [naiveAugCondPath_def, stdCondPath_def, stdFlowScale_def]

/-- Closed-form law of `(1 - t) a + t b` for independent `a \sim \mathcal{N}(0, \mathbf{I})` and
`b \sim \mathcal{N}(x_1, \Gamma)` (`\ref{eq:augmentation equivalent path}`, L717–724). -/
theorem map_naiveAug_prod_gaussian {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : ℝ)
    (x₁ : EuclideanSpace ℝ ι) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ)).map
        (fun p ↦ (1 - t) • p.1 + t • p.2) =
      naiveAugCondPath Γ t x₁ := by
  let P := (stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ)
  have hind : IndepFun (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (1 - t) • p.1)
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ t • p.2) P :=
    indepFun_prod (measurable_id.const_smul (1 - t)) (measurable_id.const_smul t)
  have h1 : HasLaw (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (1 - t) • p.1)
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) ((1 - t) ^ 2 • (1 : Matrix ι ι ℝ))) P := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp :
        P.map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (1 - t) • p.1) =
          (stdGaussian (EuclideanSpace ℝ ι)).map (fun a ↦ (1 - t) • a) := by
      have hfn : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (1 - t) • p.1) =
          (fun a ↦ (1 - t) • a) ∘ Prod.fst := rfl
      rw [hfn, ← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq]
    rw [hcomp, ← multivariateGaussian_zero_one]
    simpa only [zero_add, smul_zero] using
      TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one 0 (1 - t)
  have h2 : HasLaw (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ t • p.2)
      (multivariateGaussian (t • x₁) (t ^ 2 • Γ)) P := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp :
        P.map (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ t • p.2) =
          (multivariateGaussian x₁ Γ).map (fun b ↦ t • b) := by
      have hfn : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ t • p.2) =
          (fun b ↦ t • b) ∘ Prod.snd := rfl
      rw [hfn, ← Measure.map_map (by fun_prop) measurable_snd, measurePreserving_snd.map_eq]
    rw [hcomp]
    simpa only [zero_add] using
      TauCeti.Probability.map_add_smul_multivariateGaussian x₁ hΓ 0 t
  have hsum := hind.hasLaw_add_multivariateGaussian h1 h2
    (Matrix.PosSemidef.one.smul (sq_nonneg (1 - t))) (hΓ.smul (sq_nonneg t))
  simpa only [Pi.add_def, zero_add, naiveAugCondPath_def, naiveAugCondCov_def] using hsum.map_eq

end NaiveAugmentationPath

/-! ### 2. Naive Augmentation Loss, Marginalization, and Gradient Equivalence -/

section AugmentationMarginalization

/-- Single-sample quadratic loss `\|v((1 - t) x_0 + t z, t) - (z - x_0)\|^2` for naive data
augmentation (`\ref{eq:CFM loss augmentation}`, L669). -/
def augLossSample {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → ℝ → E) (t : ℝ) (x₀ z : E) : ℝ :=
  ‖v ((1 - t) • x₀ + t • z) t - (z - x₀)‖ ^ 2

theorem augLossSample_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → ℝ → E) (t : ℝ) (x₀ z : E) :
    augLossSample v t x₀ z = ‖v ((1 - t) • x₀ + t • z) t - (z - x₀)‖ ^ 2 := by
  rw [augLossSample]

/-- Naive augmentation sample loss coincides with `fmLossSample` at `\sigma_{\min} = 0`. -/
theorem augLossSample_eq_fmLossSample {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → ℝ → E) (t : ℝ) (x₀ z : E) :
    augLossSample v t x₀ z = fmLossSample v 0 t x₀ z := by
  rw [augLossSample_def, fmLossSample_def, stdAffineFlow_apply, stdFlowScale_def,
    stdCondVel_def]
  simp only [mul_zero, add_zero, sub_zero, one_smul]
  rw [add_comm]

/-- Observation map `(t, x_0, z) \mapsto (t, (1 - t) x_0 + t z)` for fixed `x_1`. -/
def augPointObs {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℝ × E × E) : ℝ × E :=
  (q.1, (1 - q.1) • q.2.1 + q.1 • q.2.2)

theorem augPointObs_def {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℝ × E × E) :
    augPointObs q = (q.1, (1 - q.1) • q.2.1 + q.1 • q.2.2) := by
  rw [augPointObs]

/-- Joint observation map `(t, x_0, x_1, z) \mapsto (t, x_1, (1 - t) x_0 + t z)`. -/
def augCondObs {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℝ × E × E × E) : ℝ × E × E :=
  (q.1, q.2.2.1, (1 - q.1) • q.2.1 + q.1 • q.2.2.2)

theorem augCondObs_def {E : Type*} [AddCommGroup E] [Module ℝ E] (q : ℝ × E × E × E) :
    augCondObs q = (q.1, q.2.2.1, (1 - q.1) • q.2.1 + q.1 • q.2.2.2) := by
  rw [augCondObs]

private lemma continuous_augPointObs {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] :
    Continuous (augPointObs : ℝ × E × E → ℝ × E) :=
  continuous_fst.prodMk
    (((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))

private lemma continuous_augCondObs {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E] :
    Continuous (augCondObs : ℝ × E × E × E → ℝ × E × E) :=
  continuous_fst.prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
        (continuous_fst.smul (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

/-- Sub-`\sigma`-algebra generated by `(t, (1 - t) X_0 + t Z)`. -/
@[instance_reducible]
def augPointSigma (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    MeasurableSpace (ℝ × E × E) :=
  MeasurableSpace.comap augPointObs inferInstance

theorem augPointSigma_def (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    augPointSigma E =
      MeasurableSpace.comap (augPointObs : ℝ × E × E → ℝ × E) inferInstance := by
  rw [augPointSigma]

theorem augPointSigma_le (E : Type*) [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E]
    [Module ℝ E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    augPointSigma E ≤ (inferInstance : MeasurableSpace (ℝ × E × E)) :=
  (continuous_augPointObs.measurable).comap_le

/-- Sub-`\sigma`-algebra generated by `(t, X_1, (1 - t) X_0 + t Z)`. -/
@[instance_reducible]
def augCondSigma (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    MeasurableSpace (ℝ × E × E × E) :=
  MeasurableSpace.comap augCondObs inferInstance

theorem augCondSigma_def (E : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] :
    augCondSigma E =
      MeasurableSpace.comap (augCondObs : ℝ × E × E × E → ℝ × E × E) inferInstance := by
  rw [augCondSigma]

theorem augCondSigma_le (E : Type*) [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E]
    [Module ℝ E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    augCondSigma E ≤ (inferInstance : MeasurableSpace (ℝ × E × E × E)) :=
  (continuous_augCondObs.measurable).comap_le

section SingleTarget

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-target joint sampling measure `(t, (x_0, z)) \sim \mathcal{U}[0,1] \otimes
\mathcal{N}(0, \mathbf{I}) \otimes \mathcal{N}(x_1, \Gamma)` for fixed `x_1`. -/
def augPointMeasure (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ) :
    Measure (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  unitTimeMeasure.prod ((stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ))

theorem augPointMeasure_def (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ) :
    augPointMeasure x₁ Γ =
      unitTimeMeasure.prod
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ)) := by
  rw [augPointMeasure]

instance instIsProbabilityMeasureAugPointMeasure (x₁ : EuclideanSpace ℝ ι)
    (Γ : Matrix ι ι ℝ) : IsProbabilityMeasure (augPointMeasure x₁ Γ) := by
  rw [augPointMeasure_def]
  infer_instance

/-- Single-target data-augmentation loss
`\mathbb{E}_{t, X_0, Z}[\|v((1 - t)X_0 + t Z, t) - (Z - X_0)\|^2]`
for fixed `x_1` and covariance `\Gamma`. -/
def augPointLoss (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) : ℝ :=
  fmLoss (augPointMeasure x₁ Γ)
    (fun q ↦ v (augPointObs q).2 (augPointObs q).1) (fun q ↦ q.2.2 - q.2.1)

theorem augPointLoss_def (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    augPointLoss x₁ Γ v =
      fmLoss (augPointMeasure x₁ Γ)
        (fun q ↦ v (augPointObs q).2 (augPointObs q).1) (fun q ↦ q.2.2 - q.2.1) := by
  rw [augPointLoss]

theorem augPointLoss_eq_integral (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    augPointLoss x₁ Γ v =
      ∫ q, augLossSample v q.1 q.2.1 q.2.2 ∂(augPointMeasure x₁ Γ) := by
  rw [augPointLoss_def, fmLoss_def]
  simp_rw [augPointObs_def, augLossSample_def]

/-- The target conditional velocity `Z - X_0` lies in `L^2(augPointMeasure x_1 \Gamma)`. -/
theorem memLp_two_augPointVel (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2 - q.2.1)
      2 (augPointMeasure x₁ Γ) := by
  have hmp1 : MeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.1)
      (augPointMeasure x₁ Γ) (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [augPointMeasure_def]
    exact measurePreserving_fst.comp measurePreserving_snd
  have hmp2 : MeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2)
      (augPointMeasure x₁ Γ) (multivariateGaussian x₁ Γ) := by
    rw [augPointMeasure_def]
    exact measurePreserving_snd.comp measurePreserving_snd
  have h1 : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.1)
      2 (augPointMeasure x₁ Γ) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).comp_measurePreserving hmp1
  have h2 : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2)
      2 (augPointMeasure x₁ Γ) :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian x₁ Γ)).comp_measurePreserving hmp2
  exact h2.sub h1

private lemma aestronglyMeasurable_augPointObs_comp
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ) :
    AEStronglyMeasurable[augPointSigma (EuclideanSpace ℝ ι)]
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        v (augPointObs q).2 (augPointObs q).1) (augPointMeasure x₁ Γ) := by
  have hobs : Measurable[augPointSigma (EuclideanSpace ℝ ι), inferInstance]
      (augPointObs : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι) := by
    rw [augPointSigma_def]
    exact measurable_iff_comap_le.mpr le_rfl
  exact (hv.stronglyMeasurable.comp_measurable hobs).aestronglyMeasurable

/-- Disintegrating an integral of `F(t, (1 - t)X_0 + t Z)` under `augPointMeasure x_1 \Gamma`
yields the expectation over `t \sim \mathcal{U}[0,1]` and `x \sim naiveAugCondPath \Gamma t x_1`. -/
theorem integral_augPointObs {x₁ : EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    {F : ℝ × EuclideanSpace ℝ ι → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun q ↦ F (augPointObs q)) (augPointMeasure x₁ Γ)) :
    ∫ q, F (augPointObs q) ∂(augPointMeasure x₁ Γ) =
      ∫ t, (∫ x, F (t, x) ∂(naiveAugCondPath Γ t x₁)) ∂unitTimeMeasure := by
  rw [augPointMeasure_def] at hF ⊢
  rw [integral_prod _ hF]
  refine integral_congr_ae (ae_of_all unitTimeMeasure fun t ↦ ?_)
  dsimp only
  rw [← map_naiveAug_prod_gaussian hΓ t x₁]
  have hFt : Measurable (fun x : EuclideanSpace ℝ ι ↦ F (t, x)) :=
    hFm.comp (measurable_const.prodMk measurable_id)
  rw [integral_map (by fun_prop) hFt.aestronglyMeasurable]
  simp [augPointObs_def]

/-- **Step A (L682–689)**: For fixed `x_1`, the single-target data-augmentation loss decomposes
via Lipman et al. (2023) Theorem 2 with respect to `augPointSigma`. -/
theorem augPointLoss_marginalization_eq (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (hv_mem : MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      v (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ Γ)) :
    augPointLoss x₁ Γ v =
      fmLoss (augPointMeasure x₁ Γ)
          (fun q ↦ v (augPointObs q).2 (augPointObs q).1)
          ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
            augPointSigma (EuclideanSpace ℝ ι)]) +
        fmLoss (augPointMeasure x₁ Γ)
          ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
            augPointSigma (EuclideanSpace ℝ ι)])
          (fun q ↦ q.2.2 - q.2.1) := by
  rw [augPointLoss_def]
  exact fmLoss_marginalization_eq (augPointSigma_le (EuclideanSpace ℝ ι))
    (memLp_two_augPointVel x₁ Γ) (aestronglyMeasurable_augPointObs_comp hv_meas x₁ Γ) hv_mem

/-- Existence of a strongly measurable marginal velocity `u_tilde : \mathbb{R} \times E \to E`
representing `\mathbb{E}[Z - X_0 \mid (t, (1 - t) X_0 + t Z)]` along `naiveAugCondPath`. -/
theorem exists_marginalVel_augPoint (x₁ : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ}
    (hΓ : Γ.PosSemidef) :
    ∃ u_tilde : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      StronglyMeasurable u_tilde ∧
      (augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 | augPointSigma (EuclideanSpace ℝ ι)] =
        u_tilde ∘ augPointObs ∧
      ∀ {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι},
        Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1) →
        MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          v (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ Γ) →
        augPointLoss x₁ Γ v =
          (∫ t, (∫ x, ‖v x t - u_tilde (t, x)‖ ^ 2 ∂(naiveAugCondPath Γ t x₁))
            ∂unitTimeMeasure) +
          fmLoss (augPointMeasure x₁ Γ)
            ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
              augPointSigma (EuclideanSpace ℝ ι)])
            (fun q ↦ q.2.2 - q.2.1) := by
  have hsm : StronglyMeasurable[augPointSigma (EuclideanSpace ℝ ι)]
      ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
        augPointSigma (EuclideanSpace ℝ ι)]) :=
    stronglyMeasurable_condExp
  rw [augPointSigma_def] at hsm
  obtain ⟨u_tilde, hu_sm, hu_eq⟩ := hsm.exists_eq_measurable_comp
  rw [← augPointSigma_def] at hu_eq
  refine ⟨u_tilde, hu_sm, hu_eq, fun {v} hv_meas hv_mem ↦ ?_⟩
  rw [augPointLoss_marginalization_eq x₁ Γ hv_meas hv_mem]
  congr 1
  rw [hu_eq, fmLoss_def]
  have hcond_mem : MemLp (fun q ↦ u_tilde (augPointObs q)) 2 (augPointMeasure x₁ Γ) := by
    have h' := (memLp_two_augPointVel x₁ Γ).condExp
      (m := augPointSigma (EuclideanSpace ℝ ι)) one_le_two
    rwa [hu_eq] at h'
  have hint : Integrable (fun q ↦ ‖v (augPointObs q).2 (augPointObs q).1 -
      u_tilde (augPointObs q)‖ ^ 2) (augPointMeasure x₁ Γ) :=
    (hv_mem.sub hcond_mem).integrable_norm_pow two_ne_zero
  have hFm : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ‖v p.2 p.1 - u_tilde p‖ ^ 2) :=
    ((hv_meas.sub hu_sm.measurable).norm).pow_const 2
  simpa only [Function.comp_apply] using integral_augPointObs hΓ hFm hint

/-- Exact Fréchet derivative equivalence between the single-target data-augmentation loss and the
marginalized regression loss over `naiveAugCondPath`. -/
theorem hasFDerivAt_augPointLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ Γ))
    {θ₀ : Θ} {g : Θ →L[ℝ] ℝ} :
    HasFDerivAt (fun θ ↦ augPointLoss x₁ Γ (u θ)) g θ₀ ↔
      HasFDerivAt (fun θ ↦ fmLoss (augPointMeasure x₁ Γ)
        (fun q ↦ u θ (augPointObs q).2 (augPointObs q).1)
        ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
          augPointSigma (EuclideanSpace ℝ ι)])) g θ₀ := by
  simp_rw [augPointLoss_def]
  exact hasFDerivAt_fmLoss_eq_marginal (augPointSigma_le (EuclideanSpace ℝ ι))
    (memLp_two_augPointVel x₁ Γ)
    (fun θ ↦ aestronglyMeasurable_augPointObs_comp (hu_meas θ) x₁ Γ) hu_mem

/-- Exact equality of Fréchet parameter gradients for a fixed target point `x_1`
(`\ref{eq:augmentation proof lemma}`, L687–689). -/
theorem fderiv_augPointLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (x₁ : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ Γ))
    (θ₀ : Θ) :
    fderiv ℝ (fun θ ↦ augPointLoss x₁ Γ (u θ)) θ₀ =
      fderiv ℝ (fun θ ↦ fmLoss (augPointMeasure x₁ Γ)
        (fun q ↦ u θ (augPointObs q).2 (augPointObs q).1)
        ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
          augPointSigma (EuclideanSpace ℝ ι)])) θ₀ := by
  simp_rw [augPointLoss_def]
  exact fderiv_fmLoss_eq_marginal (augPointSigma_le (EuclideanSpace ℝ ι))
    (memLp_two_augPointVel x₁ Γ)
    (fun θ ↦ aestronglyMeasurable_augPointObs_comp (hu_meas θ) x₁ Γ) hu_mem θ₀

/-- Single-target Fréchet gradient equivalence expressed directly over `naiveAugCondPath`
(`\ref{eq:augmentation proof lemma}`, L687–689). -/
theorem exists_fderiv_augPointLoss_eq_marginalPath {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] (x₁ : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ Γ)) :
    ∃ u_tilde : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      StronglyMeasurable u_tilde ∧
      (augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
        augPointSigma (EuclideanSpace ℝ ι)] = u_tilde ∘ augPointObs ∧
      ∀ θ₀ : Θ,
        fderiv ℝ (fun θ ↦ augPointLoss x₁ Γ (u θ)) θ₀ =
          fderiv ℝ (fun θ ↦ ∫ t, (∫ x, ‖u θ x t - u_tilde (t, x)‖ ^ 2
            ∂(naiveAugCondPath Γ t x₁)) ∂unitTimeMeasure) θ₀ := by
  obtain ⟨u_tilde, hu_sm, hu_eq, hloss⟩ := exists_marginalVel_augPoint x₁ hΓ
  refine ⟨u_tilde, hu_sm, hu_eq, fun θ₀ ↦ ?_⟩
  have heq : (fun θ ↦ augPointLoss x₁ Γ (u θ)) =
      fun θ ↦ (∫ t, (∫ x, ‖u θ x t - u_tilde (t, x)‖ ^ 2
        ∂(naiveAugCondPath Γ t x₁)) ∂unitTimeMeasure) +
        fmLoss (augPointMeasure x₁ Γ)
          ((augPointMeasure x₁ Γ)[fun q ↦ q.2.2 - q.2.1 |
            augPointSigma (EuclideanSpace ℝ ι)])
          (fun q ↦ q.2.2 - q.2.1) := by
    funext θ
    exact hloss (hu_meas θ) (hu_mem θ)
  rw [heq]
  exact fderiv_add_const _

end SingleTarget

section FullObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma measurable_cfcSqrt_toEuclideanLin {α : Type*} [MeasurableSpace α]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {x₁ ε : α → EuclideanSpace ℝ ι} (hx₁ : Measurable x₁) (hε : Measurable ε) :
    Measurable (fun a ↦ (CFC.sqrt (Γ (x₁ a))).toEuclideanLin (ε a)) := by
  have hsqrtm : Measurable (fun a ↦ CFC.sqrt (Γ (x₁ a))) :=
    Matrix.measurable_cfc_sqrt.comp (hΓm.comp hx₁)
  have hfun : (fun a ↦ (CFC.sqrt (Γ (x₁ a))).toEuclideanLin (ε a)) =
      WithLp.toLp 2 ∘ fun a i ↦ ∑ j : ι, CFC.sqrt (Γ (x₁ a)) i j * ε a j := by
    funext a
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hsqrtm).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hε)

private abbrev augCondMap (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (p : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :
    ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (p.1.1, p.1.2.1, p.1.2.2, p.1.2.2 + (CFC.sqrt (Γ p.1.2.2)).toEuclideanLin p.2)

private lemma measurable_augCondMap {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hΓm : Measurable Γ) : Measurable (augCondMap Γ) := by
  have h1 : Measurable (fun p : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      EuclideanSpace ℝ ι ↦ p.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun p : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      EuclideanSpace ℝ ι ↦ p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable (fun p : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      EuclideanSpace ℝ ι ↦ p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have h4 := measurable_cfcSqrt_toEuclideanLin hΓm h3 measurable_snd
  exact h1.prodMk (h2.prodMk (h3.prodMk (h3.add h4)))

/-- Full naive data-augmentation joint sampling measure on `(t, x_0, x_1, z)` where
`t \sim \mathcal{U}[0,1]`, `x_0 \sim \mathcal{N}(0,\mathbf{I})`, `x_1 \sim \nu`, and
`z = x_1 + \Gamma(x_1)^{1/2} \varepsilon \sim \mathcal{N}(x_1, \Gamma(x_1))` (`L672`). -/
def augCondMeasure (ν : Measure (EuclideanSpace ℝ ι))
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    Measure (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  ((fmTrainingMeasure ν).prod (stdGaussian (EuclideanSpace ℝ ι))).map (augCondMap Γ)

theorem augCondMeasure_def (ν : Measure (EuclideanSpace ℝ ι))
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    augCondMeasure ν Γ =
      ((fmTrainingMeasure ν).prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun p ↦ (p.1.1, p.1.2.1, p.1.2.2,
          p.1.2.2 + (CFC.sqrt (Γ p.1.2.2)).toEuclideanLin p.2)) := by
  rw [augCondMeasure]

instance instIsFiniteMeasureAugCondMeasure (ν : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν] (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsFiniteMeasure (augCondMeasure ν Γ) := by
  rw [augCondMeasure, fmTrainingMeasure_def]
  infer_instance

theorem isProbabilityMeasure_augCondMeasure (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ) :
    IsProbabilityMeasure (augCondMeasure ν Γ) := by
  rw [augCondMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_augCondMap hΓm).aemeasurable).mpr
    inferInstance

/-- Full naive data-augmentation objective
`\mathcal{L}_{\text{aug}}(v) = \mathbb{E}_{t, X_0, X_1, Z}[\|v((1-t)X_0+tZ, t) - (Z-X_0)\|^2]`
(`\ref{eq:CFM loss augmentation}`, L669). -/
def augLoss (ν : Measure (EuclideanSpace ℝ ι)) (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) : ℝ :=
  fmLoss (augCondMeasure ν Γ)
    (fun q ↦ v (augCondObs q).2.2 (augCondObs q).1) (fun q ↦ q.2.2.2 - q.2.1)

theorem augLoss_def (ν : Measure (EuclideanSpace ℝ ι)) (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    augLoss ν Γ v =
      fmLoss (augCondMeasure ν Γ)
        (fun q ↦ v (augCondObs q).2.2 (augCondObs q).1) (fun q ↦ q.2.2.2 - q.2.1) := by
  rw [augLoss]

theorem augLoss_eq_integral (ν : Measure (EuclideanSpace ℝ ι))
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) :
    augLoss ν Γ v = ∫ q, augLossSample v q.1 q.2.1 q.2.2.2 ∂(augCondMeasure ν Γ) := by
  rw [augLoss_def, fmLoss_def]
  simp_rw [augCondObs_def, augLossSample_def]

private abbrev augReorderMap {E : Type*} (p : (ℝ × E × E) × E) : E × (ℝ × E × E) :=
  (p.1.2.2, (p.1.1, p.1.2.1, p.2))

private abbrev augReorderInv {E : Type*} (s : E × (ℝ × E × E)) : (ℝ × E × E) × E :=
  ((s.2.1, s.2.2.1, s.1), s.2.2.2)

omit [DecidableEq ι] in
private lemma measurePreserving_augReorder (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] :
    MeasurePreserving (augReorderMap : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
        EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((fmTrainingMeasure ν).prod (stdGaussian (EuclideanSpace ℝ ι)))
      (ν.prod (unitTimeMeasure.prod
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))) := by
  let A := unitTimeMeasure
  let B := stdGaussian (EuclideanSpace ℝ ι)
  let D := stdGaussian (EuclideanSpace ℝ ι)
  have h1 : MeasurePreserving
      (Prod.map (Prod.map id Prod.swap) id :
        (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
      ((A.prod (B.prod ν)).prod D) ((A.prod (ν.prod B)).prod D) :=
    ((MeasurePreserving.id A).prod (Measure.measurePreserving_swap (μ := B) (ν := ν))).prod
      (MeasurePreserving.id D)
  have h2 : MeasurePreserving
      (Prod.map MeasurableEquiv.prodAssoc.symm id :
        (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        ((ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
      ((A.prod (ν.prod B)).prod D) (((A.prod ν).prod B).prod D) :=
    (measurePreserving_prodAssoc A ν B).symm.prod (MeasurePreserving.id D)
  have h3 : MeasurePreserving
      (Prod.map (Prod.map Prod.swap id) id :
        ((ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        ((EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
      (((A.prod ν).prod B).prod D) (((ν.prod A).prod B).prod D) :=
    ((Measure.measurePreserving_swap (μ := A) (ν := ν)).prod (MeasurePreserving.id B)).prod
      (MeasurePreserving.id D)
  have h4 : MeasurePreserving
      (Prod.map MeasurableEquiv.prodAssoc id :
        ((EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
      (((ν.prod A).prod B).prod D) ((ν.prod (A.prod B)).prod D) :=
    (measurePreserving_prodAssoc ν A B).prod (MeasurePreserving.id D)
  have h5 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι)
      ((ν.prod (A.prod B)).prod D) (ν.prod ((A.prod B).prod D)) :=
    measurePreserving_prodAssoc ν (A.prod B) D
  have h6 : MeasurePreserving
      (Prod.map id MeasurableEquiv.prodAssoc :
        EuclideanSpace ℝ ι × (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (ν.prod ((A.prod B).prod D)) (ν.prod (A.prod (B.prod D))) :=
    (MeasurePreserving.id ν).prod (measurePreserving_prodAssoc A B D)
  have hcomp := h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
  have hfun :
      (Prod.map id (MeasurableEquiv.prodAssoc :
        (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ≃ᵐ
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∘
        (MeasurableEquiv.prodAssoc :
          (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ≃ᵐ
          EuclideanSpace ℝ ι × (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ∘
        Prod.map (MeasurableEquiv.prodAssoc :
          (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ≃ᵐ
          EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) id ∘
        Prod.map (Prod.map Prod.swap id) id ∘
        Prod.map (⇑(MeasurableEquiv.prodAssoc :
          (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ≃ᵐ
          ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι).symm) id ∘
        Prod.map (Prod.map id Prod.swap) id) =
      (augReorderMap : (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
    funext p
    rfl
  rw [hfun] at hcomp
  simpa only [fmTrainingMeasure_def] using hcomp

private lemma map_augPoint_stdGaussian {x₁ : EuclideanSpace ℝ ι} {Γ : Matrix ι ι ℝ}
    (hΓ : Γ.PosSemidef) :
    (unitTimeMeasure.prod
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))).map
        (fun r : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          (r.1, r.2.1, x₁ + (CFC.sqrt Γ).toEuclideanLin r.2.2)) =
      augPointMeasure x₁ Γ := by
  have hm : (fun r : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (r.1, r.2.1, x₁ + (CFC.sqrt Γ).toEuclideanLin r.2.2)) =
      Prod.map id (Prod.map id (fun ε ↦ x₁ + (CFC.sqrt Γ).toEuclideanLin ε)) := rfl
  have hε : (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ε ↦ x₁ + (CFC.sqrt Γ).toEuclideanLin ε) = multivariateGaussian x₁ Γ := by
    have hfun : (fun ε : EuclideanSpace ℝ ι ↦ x₁ + (CFC.sqrt Γ).toEuclideanLin ε) =
        fun ε ↦ (CFC.sqrt Γ).toEuclideanLin ε + x₁ := funext fun ε ↦ add_comm _ _
    have hcov : CFC.sqrt Γ * 1 * (CFC.sqrt Γ)ᵀ = Γ := by
      rw [Matrix.mul_one]
      exact hΓ.sqrt_mul_transpose_sqrt
    rw [hfun, ← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt Γ) x₁, hcov]
    simp
  rw [hm, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hε, augPointMeasure_def]

private lemma integrable_augReorder_comp {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    {F : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hFm : Measurable F) (hF : Integrable F (augCondMeasure ν Γ)) :
    Integrable (fun s : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      F (augCondMap Γ (augReorderInv s)))
      (ν.prod (unitTimeMeasure.prod
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))) := by
  have hΦm : Measurable (augCondMap Γ) := measurable_augCondMap hΓm
  have heInv_m : Measurable (augReorderInv :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) := by
    fun_prop
  have he := measurePreserving_augReorder ν
  have hFΦ : Integrable (F ∘ augCondMap Γ)
      ((fmTrainingMeasure ν).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    (integrable_map_measure hFm.aestronglyMeasurable hΦm.aemeasurable).mp
      (by simpa only [augCondMeasure] using hF)
  have hcomp : ((F ∘ augCondMap Γ) ∘ augReorderInv) ∘ augReorderMap = F ∘ augCondMap Γ := by
    funext p; rfl
  rw [← he.map_eq]
  exact (integrable_map_measure ((hFm.comp hΦm).comp heInv_m).aestronglyMeasurable
    he.measurable.aemeasurable).mpr (by simpa only [hcomp] using hFΦ)

/-- Fubini disintegration of `augCondMeasure \nu \Gamma`: integrating any integrable function over
`(t, x_0, x_1, z)` equals integrating first over `(t, x_0, z) \sim augPointMeasure x_1 (\Gamma x_1)`
and then over `x_1 \sim \nu`. -/
theorem integral_augCondMeasure {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    {F : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hFm : Measurable F) (hF : Integrable F (augCondMeasure ν Γ)) :
    ∫ q, F q ∂(augCondMeasure ν Γ) =
      ∫ x₁, (∫ q, F (q.1, q.2.1, x₁, q.2.2) ∂(augPointMeasure x₁ (Γ x₁))) ∂ν := by
  have hΦm : Measurable (augCondMap Γ) := measurable_augCondMap hΓm
  have heInv_m : Measurable (augReorderInv :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      (ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) := by
    fun_prop
  have he := measurePreserving_augReorder ν
  have hF_prod := integrable_augReorder_comp hΓm hFm hF
  rw [augCondMeasure, integral_map hΦm.aemeasurable hFm.aestronglyMeasurable]
  have hmap :
      ∫ p, F (augCondMap Γ p) ∂((fmTrainingMeasure ν).prod (stdGaussian (EuclideanSpace ℝ ι))) =
        ∫ s, F (augCondMap Γ (augReorderInv s))
          ∂(ν.prod (unitTimeMeasure.prod
            ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))))) := by
    rw [← he.map_eq, integral_map he.measurable.aemeasurable]
    exact ((hFm.comp hΦm).comp heInv_m).aestronglyMeasurable
  rw [hmap, integral_prod _ hF_prod]
  refine integral_congr_ae (ae_of_all ν fun x₁ ↦ ?_)
  dsimp only
  rw [← map_augPoint_stdGaussian (hΓ x₁)]
  have hm_pt : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      F (q.1, q.2.1, x₁, q.2.2)) :=
    hFm.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
  rw [integral_map (by fun_prop) hm_pt.aestronglyMeasurable]

omit [DecidableEq ι] in
private lemma measurable_augLossSample_joint {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1)) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      augLossSample v q.1 q.2.1 q.2.2.2) := by
  have heq : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      augLossSample v q.1 q.2.1 q.2.2.2) =
      fun q ↦ ‖v ((1 - q.1) • q.2.1 + q.1 • q.2.2.2) q.1 - (q.2.2.2 - q.2.1)‖ ^ 2 := by
    funext q; exact augLossSample_def v q.1 q.2.1 q.2.2.2
  rw [heq]
  have hobs : Measurable (fun q :
      ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (q.1, (1 - q.1) • q.2.1 + q.1 • q.2.2.2)) :=
    (measurable_fst.comp continuous_augCondObs.measurable).prodMk
      (measurable_snd.comp (measurable_snd.comp continuous_augCondObs.measurable))
  have hv' := hv_meas.comp hobs
  have hvel : Measurable (fun q :
      ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ q.2.2.2 - q.2.1) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
      (measurable_fst.comp measurable_snd)
  exact ((hv'.sub hvel).norm).pow_const 2

/-- Expectation of `augLoss` equals `\mathbb{E}_{X_1 \sim \nu}[augPointLoss X_1 (\Gamma X_1) v]`. -/
theorem augLoss_eq_integral_augPointLoss {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef) {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (hv_int : Integrable (fun q ↦ augLossSample v q.1 q.2.1 q.2.2.2) (augCondMeasure ν Γ)) :
    augLoss ν Γ v = ∫ x₁, augPointLoss x₁ (Γ x₁) v ∂ν := by
  rw [augLoss_eq_integral,
    integral_augCondMeasure hΓm hΓ (measurable_augLossSample_joint hv_meas) hv_int]
  refine integral_congr_ae (ae_of_all ν fun x₁ ↦ ?_)
  exact (augPointLoss_eq_integral x₁ (Γ x₁) v).symm

/-- Disintegrating `F(t, X_1, (1 - t)X_0 + t Z)` under `augCondMeasure \nu \Gamma` yields the
nested integral over `x_1 \sim \nu`, `t \sim \mathcal{U}[0,1]`, and
`x \sim naiveAugCondPath (\Gamma x_1) t x_1`. -/
theorem integral_augCondObs {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    {F : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun q ↦ F (augCondObs q)) (augCondMeasure ν Γ)) :
    ∫ q, F (augCondObs q) ∂(augCondMeasure ν Γ) =
      ∫ x₁, (∫ t, (∫ x, F (t, x₁, x) ∂(naiveAugCondPath (Γ x₁) t x₁)) ∂unitTimeMeasure) ∂ν := by
  have hFm' : Measurable (fun q :
      ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ F (augCondObs q)) :=
    hFm.comp continuous_augCondObs.measurable
  have hF_prod := integrable_augReorder_comp hΓm hFm' hF
  rw [integral_augCondMeasure hΓm hΓ hFm' hF]
  refine integral_congr_ae (hF_prod.prod_right_ae.mono fun x₁ hx₁ ↦ ?_)
  dsimp only
  have hx₁' : Integrable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      F (q.1, x₁, (1 - q.1) • q.2.1 + q.1 • q.2.2)) (augPointMeasure x₁ (Γ x₁)) := by
    rw [← map_augPoint_stdGaussian (hΓ x₁)]
    refine (integrable_map_measure ?_ (by fun_prop)).mpr hx₁
    exact (hFm.comp (measurable_fst.prodMk (measurable_const.prodMk
      (((measurable_const.sub measurable_fst).smul
        (measurable_fst.comp measurable_snd)).add
        (measurable_fst.smul (measurable_snd.comp measurable_snd)))))).aestronglyMeasurable
  have hsub : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      F (q.1, x₁, (1 - q.1) • q.2.1 + q.1 • q.2.2)) =
      fun q ↦ (fun p : ℝ × EuclideanSpace ℝ ι ↦ F (p.1, x₁, p.2)) (augPointObs q) := by
    funext q; simp [augPointObs_def]
  have hx₁'' : Integrable
      (fun q ↦ (fun p : ℝ × EuclideanSpace ℝ ι ↦ F (p.1, x₁, p.2)) (augPointObs q))
      (augPointMeasure x₁ (Γ x₁)) := by
    simpa only [← hsub] using hx₁'
  have hFx₁ : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ F (p.1, x₁, p.2)) :=
    hFm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  simpa only [augCondObs_def, augPointObs_def] using
    integral_augPointObs (hΓ x₁) hFx₁ hx₁''

private lemma aestronglyMeasurable_augCondObs_comp
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (ν : Measure (EuclideanSpace ℝ ι)) (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    AEStronglyMeasurable[augCondSigma (EuclideanSpace ℝ ι)]
      (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        v (augCondObs q).2.2 (augCondObs q).1) (augCondMeasure ν Γ) := by
  have hobs : Measurable[augCondSigma (EuclideanSpace ℝ ι), inferInstance]
      (augCondObs :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
          ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
    rw [augCondSigma_def]
    exact measurable_iff_comap_le.mpr le_rfl
  have hv3 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ v p.2.2 p.1) :=
    hv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (hv3.stronglyMeasurable.comp_measurable hobs).aestronglyMeasurable

/-- **Step B (L698–714)**: Conditional-expectation marginalization of the full data-augmentation
loss `augLoss \nu \Gamma v` with respect to `augCondSigma`. -/
theorem augLoss_marginalization_eq (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (hv_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        v (augCondObs q).2.2 (augCondObs q).1) 2 (augCondMeasure ν Γ))
    (hV_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        q.2.2.2 - q.2.1) 2 (augCondMeasure ν Γ)) :
    augLoss ν Γ v =
      fmLoss (augCondMeasure ν Γ)
          (fun q ↦ v (augCondObs q).2.2 (augCondObs q).1)
          ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
            augCondSigma (EuclideanSpace ℝ ι)]) +
        fmLoss (augCondMeasure ν Γ)
          ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
            augCondSigma (EuclideanSpace ℝ ι)])
          (fun q ↦ q.2.2.2 - q.2.1) := by
  rw [augLoss_def]
  exact fmLoss_marginalization_eq (augCondSigma_le (EuclideanSpace ℝ ι)) hV_mem
    (aestronglyMeasurable_augCondObs_comp hv_meas ν Γ) hv_mem

/-- Strongly measurable marginal velocity `u_marg : \mathbb{R} \times E \times E \to E`
representing `\mathbb{E}[Z - X_0 \mid (t, X_1, (1 - t) X_0 + t Z)]` over `naiveAugCondPath`. -/
theorem exists_marginalVel_augCond {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    (hV_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        q.2.2.2 - q.2.1) 2 (augCondMeasure ν Γ)) :
    ∃ u_marg : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      StronglyMeasurable u_marg ∧
      (augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 | augCondSigma (EuclideanSpace ℝ ι)] =
        u_marg ∘ augCondObs ∧
      ∀ {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι},
        Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1) →
        MemLp (fun q :
            ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            v (augCondObs q).2.2 (augCondObs q).1) 2 (augCondMeasure ν Γ) →
        augLoss ν Γ v =
          (∫ x₁, (∫ t, (∫ x, ‖v x t - u_marg (t, x₁, x)‖ ^ 2
            ∂(naiveAugCondPath (Γ x₁) t x₁)) ∂unitTimeMeasure) ∂ν) +
          fmLoss (augCondMeasure ν Γ)
            ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
              augCondSigma (EuclideanSpace ℝ ι)])
            (fun q ↦ q.2.2.2 - q.2.1) := by
  have hsm : StronglyMeasurable[augCondSigma (EuclideanSpace ℝ ι)]
      ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
        augCondSigma (EuclideanSpace ℝ ι)]) :=
    stronglyMeasurable_condExp
  rw [augCondSigma_def] at hsm
  obtain ⟨u_marg, hu_sm, hu_eq⟩ := hsm.exists_eq_measurable_comp
  rw [← augCondSigma_def] at hu_eq
  refine ⟨u_marg, hu_sm, hu_eq, fun {v} hv_meas hv_mem ↦ ?_⟩
  rw [augLoss_marginalization_eq ν Γ hv_meas hv_mem hV_mem]
  congr 1
  rw [hu_eq, fmLoss_def]
  have hcond_mem : MemLp (fun q ↦ u_marg (augCondObs q)) 2 (augCondMeasure ν Γ) := by
    have h' := hV_mem.condExp (m := augCondSigma (EuclideanSpace ℝ ι)) one_le_two
    rwa [hu_eq] at h'
  have hint : Integrable (fun q ↦ ‖v (augCondObs q).2.2 (augCondObs q).1 -
      u_marg (augCondObs q)‖ ^ 2) (augCondMeasure ν Γ) :=
    (hv_mem.sub hcond_mem).integrable_norm_pow two_ne_zero
  have hFm : Measurable (fun p : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖v p.2.2 p.1 - u_marg p‖ ^ 2) :=
    (((hv_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
      hu_sm.measurable).norm).pow_const 2
  simpa only [Function.comp_apply] using integral_augCondObs hΓm hΓ hFm hint

/-- Exact Fréchet derivative equivalence between the full data-augmentation objective and the
marginalized regression loss over `naiveAugCondPath`. -/
theorem hasFDerivAt_augLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u θ (augCondObs q).2.2 (augCondObs q).1) 2 (augCondMeasure ν Γ))
    (hV_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        q.2.2.2 - q.2.1) 2 (augCondMeasure ν Γ))
    {θ₀ : Θ} {g : Θ →L[ℝ] ℝ} :
    HasFDerivAt (fun θ ↦ augLoss ν Γ (u θ)) g θ₀ ↔
      HasFDerivAt (fun θ ↦ fmLoss (augCondMeasure ν Γ)
        (fun q ↦ u θ (augCondObs q).2.2 (augCondObs q).1)
        ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
          augCondSigma (EuclideanSpace ℝ ι)])) g θ₀ := by
  simp_rw [augLoss_def]
  exact hasFDerivAt_fmLoss_eq_marginal (augCondSigma_le (EuclideanSpace ℝ ι)) hV_mem
    (fun θ ↦ aestronglyMeasurable_augCondObs_comp (hu_meas θ) ν Γ) hu_mem

/-- Exact equality of Fréchet parameter gradients `\nabla_\theta \mathcal{L}_{\text{aug}}`
and the marginalized FM gradient (`L708–714`). -/
theorem fderiv_augLoss_eq_marginal {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν]
    (Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u θ (augCondObs q).2.2 (augCondObs q).1) 2 (augCondMeasure ν Γ))
    (hV_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        q.2.2.2 - q.2.1) 2 (augCondMeasure ν Γ))
    (θ₀ : Θ) :
    fderiv ℝ (fun θ ↦ augLoss ν Γ (u θ)) θ₀ =
      fderiv ℝ (fun θ ↦ fmLoss (augCondMeasure ν Γ)
        (fun q ↦ u θ (augCondObs q).2.2 (augCondObs q).1)
        ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
          augCondSigma (EuclideanSpace ℝ ι)])) θ₀ := by
  simp_rw [augLoss_def]
  exact fderiv_fmLoss_eq_marginal (augCondSigma_le (EuclideanSpace ℝ ι)) hV_mem
    (fun θ ↦ aestronglyMeasurable_augCondObs_comp (hu_meas θ) ν Γ) hu_mem θ₀

private lemma integrable_augPointLoss_of_augCond {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν] {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef) {v : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hv_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ v p.2 p.1))
    (hv_int : Integrable (fun q ↦ augLossSample v q.1 q.2.1 q.2.2.2) (augCondMeasure ν Γ)) :
    Integrable (fun x₁ ↦ augPointLoss x₁ (Γ x₁) v) ν := by
  have hF_prod := integrable_augReorder_comp hΓm (measurable_augLossSample_joint hv_meas) hv_int
  refine (hF_prod.integral_prod_left).congr (ae_of_all ν fun x₁ ↦ ?_)
  dsimp only
  rw [augPointLoss_eq_integral, ← map_augPoint_stdGaussian (hΓ x₁)]
  have hm_pt : Measurable (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      augLossSample v q.1 q.2.1 q.2.2) := by
    have heq' : (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        augLossSample v q.1 q.2.1 q.2.2) =
        fun q ↦ ‖v ((1 - q.1) • q.2.1 + q.1 • q.2.2) q.1 - (q.2.2 - q.2.1)‖ ^ 2 := by
      funext q; exact augLossSample_def v q.1 q.2.1 q.2.2
    rw [heq']
    exact ((hv_meas.comp continuous_augPointObs.measurable).sub
      ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd))).norm.pow_const 2
  rw [integral_map (by fun_prop) hm_pt.aestronglyMeasurable]

/-- Leibniz differentiation under the `x_1 \sim \nu` integral (`L676–680`, `L696–700`):
`\nabla_\theta \mathcal{L}_{\text{aug}}` equals the `x_1`-expectation of the per-point
marginalized FM gradient. -/
theorem hasFDerivAt_augLoss_eq_integral_fderiv_point {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    {s : Set Θ} {θ₀ : Θ} (hs : s ∈ nhds θ₀)
    (hu_int : ∀ θ ∈ s,
      Integrable (fun q ↦ augLossSample (u θ) q.1 q.2.1 q.2.2.2) (augCondMeasure ν Γ))
    {g₁ : Θ → EuclideanSpace ℝ ι → Θ →L[ℝ] ℝ}
    (hg₁_meas : AEStronglyMeasurable (g₁ θ₀) ν)
    {bound : EuclideanSpace ℝ ι → ℝ} (hbound_int : Integrable bound ν)
    (hbound : ∀ᵐ x₁ ∂ν, ∀ θ ∈ s, ‖g₁ θ x₁‖ ≤ bound x₁)
    (hdiff : ∀ᵐ x₁ ∂ν, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ augPointLoss x₁ (Γ x₁) (u θ')) (g₁ θ x₁) θ) :
    HasFDerivAt (fun θ ↦ augLoss ν Γ (u θ)) (∫ x₁, g₁ θ₀ x₁ ∂ν) θ₀ := by
  have hF_int : Integrable (fun x₁ ↦ augPointLoss x₁ (Γ x₁) (u θ₀)) ν :=
    integrable_augPointLoss_of_augCond hΓm hΓ (hu_meas θ₀) (hu_int θ₀ (mem_of_mem_nhds hs))
  have hF_meas : ∀ᶠ θ in nhds θ₀,
      AEStronglyMeasurable (fun x₁ ↦ augPointLoss x₁ (Γ x₁) (u θ)) ν := by
    filter_upwards [Filter.eventually_mem_set.mpr hs] with θ hθ
    exact (integrable_augPointLoss_of_augCond hΓm hΓ (hu_meas θ)
      (hu_int θ hθ)).aestronglyMeasurable
  have hderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int
    hg₁_meas hbound hbound_int hdiff
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Filter.eventually_mem_set.mpr hs] with θ hθ
  exact augLoss_eq_integral_augPointLoss hΓm hΓ (hu_meas θ) (hu_int θ hθ)

/-- Equality of `fderiv` of `augLoss` and the `x_1`-expectation of per-target marginalized
gradients (`L676–699`). -/
theorem fderiv_augLoss_eq_integral_fderiv_point {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ x₁ θ, MemLp (fun q : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      u θ (augPointObs q).2 (augPointObs q).1) 2 (augPointMeasure x₁ (Γ x₁)))
    {s : Set Θ} {θ₀ : Θ} (hs : s ∈ nhds θ₀)
    (hu_int : ∀ θ ∈ s,
      Integrable (fun q ↦ augLossSample (u θ) q.1 q.2.1 q.2.2.2) (augCondMeasure ν Γ))
    {g₁ : Θ → EuclideanSpace ℝ ι → Θ →L[ℝ] ℝ}
    (hg₁_meas : AEStronglyMeasurable (g₁ θ₀) ν)
    {bound : EuclideanSpace ℝ ι → ℝ} (hbound_int : Integrable bound ν)
    (hbound : ∀ᵐ x₁ ∂ν, ∀ θ ∈ s, ‖g₁ θ x₁‖ ≤ bound x₁)
    (hdiff : ∀ᵐ x₁ ∂ν, ∀ θ ∈ s,
      HasFDerivAt (fun θ' ↦ augPointLoss x₁ (Γ x₁) (u θ')) (g₁ θ x₁) θ) :
    fderiv ℝ (fun θ ↦ augLoss ν Γ (u θ)) θ₀ =
      ∫ x₁, fderiv ℝ (fun θ' ↦ fmLoss (augPointMeasure x₁ (Γ x₁))
        (fun q ↦ u θ' (augPointObs q).2 (augPointObs q).1)
        ((augPointMeasure x₁ (Γ x₁))[fun q ↦ q.2.2 - q.2.1 |
          augPointSigma (EuclideanSpace ℝ ι)])) θ₀ ∂ν := by
  have hmain := hasFDerivAt_augLoss_eq_integral_fderiv_point hΓm hΓ hu_meas hs hu_int
    hg₁_meas hbound_int hbound hdiff
  rw [hmain.fderiv]
  refine integral_congr_ae ?_
  filter_upwards [hdiff] with x₁ hx₁
  have hx₀ := (hx₁ θ₀ (mem_of_mem_nhds hs)).fderiv
  rw [← hx₀, fderiv_augPointLoss_eq_marginal x₁ (Γ x₁) hu_meas (hu_mem x₁)]

/-- Full-objective Fréchet gradient equivalence expressed directly over `naiveAugCondPath`
(`L708–714`): `\nabla_\theta \mathcal{L}_{\mathrm{aug}}` equals the Fréchet gradient of the
FM objective using `\tilde{p}_t(\cdot \mid x_1)`. -/
theorem exists_fderiv_augLoss_eq_marginalPath {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {Γ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hΓm : Measurable Γ)
    (hΓ : ∀ x₁, (Γ x₁).PosSemidef)
    {u : Θ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    (hu_meas : ∀ θ, Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ u θ p.2 p.1))
    (hu_mem : ∀ θ, MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        u θ (augCondObs q).2.2 (augCondObs q).1) 2 (augCondMeasure ν Γ))
    (hV_mem : MemLp (fun q :
        ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        q.2.2.2 - q.2.1) 2 (augCondMeasure ν Γ)) :
    ∃ u_marg : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      StronglyMeasurable u_marg ∧
      (augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
        augCondSigma (EuclideanSpace ℝ ι)] = u_marg ∘ augCondObs ∧
      ∀ θ₀ : Θ,
        fderiv ℝ (fun θ ↦ augLoss ν Γ (u θ)) θ₀ =
          fderiv ℝ (fun θ ↦ ∫ x₁, (∫ t, (∫ x, ‖u θ x t - u_marg (t, x₁, x)‖ ^ 2
            ∂(naiveAugCondPath (Γ x₁) t x₁)) ∂unitTimeMeasure) ∂ν) θ₀ := by
  obtain ⟨u_marg, hu_sm, hu_eq, hloss⟩ := exists_marginalVel_augCond hΓm hΓ hV_mem
  refine ⟨u_marg, hu_sm, hu_eq, fun θ₀ ↦ ?_⟩
  have heq : (fun θ ↦ augLoss ν Γ (u θ)) =
      fun θ ↦ (∫ x₁, (∫ t, (∫ x, ‖u θ x t - u_marg (t, x₁, x)‖ ^ 2
        ∂(naiveAugCondPath (Γ x₁) t x₁)) ∂unitTimeMeasure) ∂ν) +
        fmLoss (augCondMeasure ν Γ)
          ((augCondMeasure ν Γ)[fun q ↦ q.2.2.2 - q.2.1 |
            augCondSigma (EuclideanSpace ℝ ι)])
          (fun q ↦ q.2.2.2 - q.2.1) := by
    funext θ
    exact hloss (hu_meas θ) (hu_mem θ)
  rw [heq]
  exact fderiv_add_const _

/-- Reparameterizing an integral over `naiveAugCondPath \Gamma t x_1` via any measurable
Lagrangian flow `\psi_t` pushing `stdGaussian` forward to `naiveAugCondPath \Gamma t x_1`
(`L688`, `L710`). -/
theorem integral_pushforward_naiveAugCondPath {Γ : Matrix ι ι ℝ} (t : ℝ)
    (x₁ : EuclideanSpace ℝ ι) {ψ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hψm : Measurable (ψ t))
    (hψ : (stdGaussian (EuclideanSpace ℝ ι)).map (ψ t) = naiveAugCondPath Γ t x₁)
    {f : EuclideanSpace ℝ ι → ℝ} (hfm : AEStronglyMeasurable f (naiveAugCondPath Γ t x₁)) :
    ∫ x, f x ∂(naiveAugCondPath Γ t x₁) =
      ∫ x₀, f (ψ t x₀) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← hψ] at hfm ⊢
  exact integral_map hψm.aemeasurable hfm

end FullObjective

end AugmentationMarginalization

/-! ### 3. Strict Covariance Gap, Path Separation, and Non-Geodesicity -/

section Suboptimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact covariance gap `cdcCondCov \Gamma t - naiveAugCondCov \Gamma t =
2t(1 - t)\Gamma^{1/2}` (`L726–730`). -/
theorem cdcCondCov_sub_naiveAugCondCov {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : ℝ) :
    cdcCondCov Γ t - naiveAugCondCov Γ t = (2 * t * (1 - t)) • CFC.sqrt Γ := by
  rw [cdcCondCov_eq_expanded hΓ t, naiveAugCondCov_def]
  abel

/-- Whenever `\Gamma \succeq 0` is nonzero and `t \in (0, 1)`, the naive augmentation covariance
strictly differs from the CDC-FM displacement covariance (`L732`). -/
theorem cdcCondCov_ne_naiveAugCondCov {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hΓ_ne : Γ ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    naiveAugCondCov Γ t ≠ cdcCondCov Γ t := by
  intro heq
  have hsub : cdcCondCov Γ t - naiveAugCondCov Γ t = 0 := sub_eq_zero.mpr heq.symm
  rw [cdcCondCov_sub_naiveAugCondCov hΓ t] at hsub
  have hscalar : 2 * t * (1 - t) ≠ 0 := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    positivity
  have hsqrt : CFC.sqrt Γ = 0 := (smul_eq_zero.mp hsub).resolve_left hscalar
  have hsq : Γ = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self Γ hΓ.nonneg, hsqrt, Matrix.zero_mul]
  exact hΓ_ne hsq

/-- **Theorem 1 (`\label{naiveaugmentation}` / `\label{thm: augmentation is non OT}`)**:
Whenever `\Gamma \succeq 0` is nonzero and `t \in (0, 1)`, the naive data-augmentation
conditional Gaussian path `\tilde{p}_t(\cdot \mid x_1)` differs from the CDC-FM conditional path
`p_t(\cdot \mid x_1)`. -/
theorem naiveAugCondPath_ne_cdcCondPath {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (hΓ_ne : Γ ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath Γ t x₁ ≠ cdcCondPath Γ t x₁ := by
  intro heq
  have hcov := congrArg TauCeti.covMatrix heq
  rw [naiveAugCondPath_def, cdcCondPath_def,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_naiveAugCondCov hΓ t),
    TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_cdcCondCov Γ t)] at hcov
  exact cdcCondCov_ne_naiveAugCondCov hΓ hΓ_ne ht hcov

/-- Path-level separation: as curves `t \mapsto p_t(\cdot \mid x_1)`, naive augmentation differs
from CDC-FM whenever `\Gamma \succeq 0` and `\Gamma \neq 0` (`L652–659`). -/
theorem naiveAugCondPath_fun_ne_cdcCondPath {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hΓ_ne : Γ ≠ 0) (x₁ : EuclideanSpace ℝ ι) :
    (fun t ↦ naiveAugCondPath Γ t x₁) ≠ (fun t ↦ cdcCondPath Γ t x₁) := by
  intro heq
  have hhalf := congrFun heq (1 / 2)
  exact naiveAugCondPath_ne_cdcCondPath hΓ hΓ_ne ⟨by norm_num, by norm_num⟩ x₁ hhalf

/-- The TauCeti Gaussian Wasserstein displacement covariance from `1` to `\Gamma` equals
`cdcCondCov \Gamma t`. -/
theorem gaussianInterpolationCovariance_one_eq_cdcCondCov (Γ : Matrix ι ι ℝ) (t : ℝ) :
    TauCeti.gaussianInterpolationCovariance (1 : Matrix ι ι ℝ) Γ t = cdcCondCov Γ t := by
  have hgm : TauCeti.geometricMean (1 : Matrix ι ι ℝ)⁻¹ʳ Γ = CFC.sqrt Γ := by
    rw [Matrix.PosDef.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt Matrix.PosDef.one]
    simp only [CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hmat : TauCeti.gaussianInterpolationMatrix (1 : Matrix ι ι ℝ) Γ t = cdcSqrtFactor Γ t := by
    rw [TauCeti.gaussianInterpolationMatrix_def, hgm, cdcSqrtFactor_def]
  rw [TauCeti.gaussianInterpolationCovariance_def, hmat, Matrix.mul_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, (isHermitian_cdcSqrtFactor Γ t).eq,
    cdcCondCov_def]

/-- **Non-geodesicity of naive augmentation (`L733`)**: whenever `\Gamma \succeq 0` and
`\Gamma \neq 0`, the naive augmentation path is not a quadratic Wasserstein geodesic segment from
`\mathcal{N}(0, \mathbf{I})` to `\mathcal{N}(x_1, \Gamma)`. -/
theorem naiveAugCondPath_not_isGeodesicSegment {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (hΓ_ne : Γ ≠ 0) (x₁ : EuclideanSpace ℝ ι) :
    ¬ TauCeti.IsGeodesicSegment
        (fun s ↦ TauCeti.Probability.gaussianWassersteinLaw (s • x₁) (naiveAugCondCov Γ s))
        (TauCeti.Probability.gaussianWassersteinLaw (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ))
        (TauCeti.Probability.gaussianWassersteinLaw x₁ Γ) := by
  intro haug
  obtain ⟨γ, hγ, hγ_law⟩ := TauCeti.Probability.exists_isGeodesicSegment_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) x₁ Matrix.PosDef.one hΓ
  have hac : ((TauCeti.Probability.gaussianWassersteinLaw (0 : EuclideanSpace ℝ ι)
        (1 : Matrix ι ι ℝ) : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι)) ≪ volume := by
    rw [TauCeti.Probability.gaussianWassersteinLaw_coe,
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    exact withDensity_absolutelyContinuous _ _
  have heq := TauCeti.WassersteinSpace.eqOn_of_isGeodesicSegment_of_absolutelyContinuous
    (ρ := (volume : Measure (EuclideanSpace ℝ ι))) hac haug hγ
  have hhalf := heq (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hγ_law (1 / 2) ⟨by norm_num, by norm_num⟩, smul_zero, zero_add,
    gaussianInterpolationCovariance_one_eq_cdcCondCov] at hhalf
  have hmeas := congrArg
    (fun μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) ↦
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)))
    hhalf
  simp only [TauCeti.Probability.gaussianWassersteinLaw_coe] at hmeas
  rw [← naiveAugCondPath_def, ← cdcCondPath_def] at hmeas
  exact naiveAugCondPath_ne_cdcCondPath hΓ hΓ_ne ⟨by norm_num, by norm_num⟩ x₁ hmeas

/-- At `\Gamma = 0`, both the naive augmentation path and CDC-FM collapse to the standard FM path
`stdCondPath 0 t x_1` (`L733`). -/
theorem naiveAugCondPath_zero_matrix_eq_cdcCondPath (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    naiveAugCondPath (0 : Matrix ι ι ℝ) t x₁ = cdcCondPath (0 : Matrix ι ι ℝ) t x₁ := by
  rw [naiveAugCondPath_zero_matrix, cdcCondPath_zero_matrix]

end Suboptimality

/-! ### 4. Rank-One Separation Witness and Proof L724 Weight-Swap Check -/

section Witnesses

/-- Rank-one PSD matrix `\mathrm{diag}(1, 0)` on `Fin 2` witnessing strict non-optimality
of naive augmentation even for degenerate covariance. -/
def rankOneWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0]]

theorem rankOneWitnessMatrix_def :
    rankOneWitnessMatrix = Matrix.of ![![1, 0], ![0, 0]] := by
  rw [rankOneWitnessMatrix]

theorem posSemidef_rankOneWitnessMatrix : rankOneWitnessMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rankOneWitnessMatrix_def]
  · suffices h : star x ⬝ᵥ rankOneWitnessMatrix *ᵥ x = x 0 * x 0 by
      rw [h]
      exact mul_self_nonneg (x 0)
    simp [rankOneWitnessMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem rankOneWitnessMatrix_ne_zero : rankOneWitnessMatrix ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  norm_num [rankOneWitnessMatrix_def] at h00

/-- Concrete `Fin 2` rank-one separation between naive augmentation and CDC-FM at `t = 1 / 2`. -/
theorem naiveAugCondPath_ne_cdcCondPath_fin2 (x₁ : EuclideanSpace ℝ (Fin 2)) :
    naiveAugCondPath rankOneWitnessMatrix (1 / 2) x₁ ≠
      cdcCondPath rankOneWitnessMatrix (1 / 2) x₁ :=
  naiveAugCondPath_ne_cdcCondPath posSemidef_rankOneWitnessMatrix rankOneWitnessMatrix_ne_zero
    ⟨by norm_num, by norm_num⟩ x₁

/-- Concrete `Fin 2` witness that the naive augmentation curve is not a `P_2` geodesic segment. -/
theorem naiveAugCondPath_not_isGeodesicSegment_fin2 (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ¬ TauCeti.IsGeodesicSegment
        (fun s ↦ TauCeti.Probability.gaussianWassersteinLaw
          (s • x₁) (naiveAugCondCov rankOneWitnessMatrix s))
        (TauCeti.Probability.gaussianWassersteinLaw
          (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (TauCeti.Probability.gaussianWassersteinLaw x₁ rankOneWitnessMatrix) :=
  naiveAugCondPath_not_isGeodesicSegment posSemidef_rankOneWitnessMatrix
    rankOneWitnessMatrix_ne_zero x₁

/-- Law of the weight-swapped combination `t a + (1 - t) b` from L724 of the proof: it is
`\mathcal{N}((1 - t) x_1, t^2 \mathbf{I} + (1 - t)^2 \Gamma)`. -/
theorem map_naiveAug_swap_weights_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (t : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ)).map
        (fun p ↦ t • p.1 + (1 - t) • p.2) =
      multivariateGaussian ((1 - t) • x₁)
        (t ^ 2 • (1 : Matrix ι ι ℝ) + (1 - t) ^ 2 • Γ) := by
  have h := map_naiveAug_prod_gaussian hΓ (1 - t) x₁
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ t • p.1 + (1 - t) • p.2) =
      fun p ↦ (1 - (1 - t)) • p.1 + (1 - t) • p.2 := by
    funext p; ring_nf
  rw [hfun, h, naiveAugCondPath_def, naiveAugCondCov_def]
  simp only [sub_sub_cancel]

/-- **Proof L724 typo check**: `t a + (1 - t) b` has mean `(1 - t) x_1 \neq t x_1` (and hence a
different law from `\tilde{p}_t(\cdot \mid x_1)` at L649 / L722) whenever `t \neq 1/2` and
`x_1 \neq 0`. -/
theorem naiveAug_swap_weights_mean_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) {t : ℝ} (ht : t ≠ 1 / 2)
    {x₁ : EuclideanSpace ℝ ι} (hx₁ : x₁ ≠ 0) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (multivariateGaussian x₁ Γ)).map
        (fun p ↦ t • p.1 + (1 - t) • p.2) ≠
      naiveAugCondPath Γ t x₁ := by
  intro heq
  rw [map_naiveAug_swap_weights_gaussian hΓ t x₁, naiveAugCondPath_def] at heq
  have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ ∫ z, z ∂μ) heq
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hint
  have hsub : (1 - 2 * t) • x₁ = 0 := by
    have h1 : (1 - t) • x₁ - t • x₁ = 0 := sub_eq_zero.mpr hint
    rwa [← sub_smul, show (1 - t) - t = 1 - 2 * t by ring] at h1
  have hsc : 1 - 2 * t ≠ 0 := by
    intro h0
    apply ht
    linarith
  exact hx₁ ((smul_eq_zero.mp hsub).resolve_left hsc)

/-- Concrete `Fin 2` counterexample showing that the L724 expression `t a + (1 - t) b` differs
from `naiveAugCondPath rankOneWitnessMatrix (1 / 4) (WithLp.toLp 2 ![1, 0])` at `t = 1 / 4`. -/
theorem exists_naiveAug_swap_weights_ne :
    ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
        (multivariateGaussian (WithLp.toLp 2 ![1, 0]) rankOneWitnessMatrix)).map
        (fun p ↦ ((1 : ℝ) / 4) • p.1 + (1 - (1 : ℝ) / 4) • p.2) ≠
      naiveAugCondPath rankOneWitnessMatrix (1 / 4) (WithLp.toLp 2 ![1, 0]) := by
  refine naiveAug_swap_weights_mean_ne posSemidef_rankOneWitnessMatrix (by norm_num) ?_
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

end Witnesses

end Papers.arxiv_2510_05930

end
