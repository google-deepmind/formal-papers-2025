module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel
public import Papers.arxiv_2508_02925.LognormalRPDE
public import Papers.arxiv_2508_02925.MLMCAndMLQMC
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Variance Reduction: Importance Sampling and Level-0 Control Variates

This module formalizes Section 4 of Beck, Liu, von Schwerin, and Tempone, *Goal-Oriented Adaptive
Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`):

1. **Gaussian importance sampling** (`isWeightedQoI`, `isRQMCLevelEstimator`,
   `isScrambledSobolRQMCLevelEstimator`, `integral_isWeightedQoI_eq`,
   `integral_isWeightedQoI_eq_unitCube`, `integral_isRQMCLevelEstimator_eq`,
   `integral_isScrambledSobolRQMCLevelEstimator_eq`, `isEmpiricalSecondMoment`,
   `integral_sq_isWeightedQoI_eq`, `gaussianProposalRatio_le_prod_of_one_le`):
   formulates the importance-weighted integrand
   $Q_{\mathrm{IS}}(\mathbf{y}) = Q(\mathbf{y})\,\varphi(\mathbf{y}) /
   \varphi_{\bm{\alpha}}(\mathbf{y})$,
   establishes unbiasedness under both $\varphi_{\bm{\alpha}}$ and the $[0, 1]^s$ inverse-CDF
   pullback $\Phi_{\bm{\alpha}}^{-1}$ for both randomly shifted and Owen-scrambled Sobol' point
   sets,
   proves the second-moment identity
   $\mathbb{E}_{\varphi_{\bm{\alpha}}}[Q_{\mathrm{IS}}^2] =
   \mathbb{E}_{\varphi}[Q^2 \varphi / \varphi_{\bm{\alpha}}]$ motivating the empirical
   optimization problem over $\alpha_j \ge 1$, and verifies uniform boundedness of the likelihood
   ratio when $\alpha_j \ge 1$.
2. **Level-0 control variates and optimal coarsest-level retention**
   (`IsEffectiveLevelZeroMCCV`, `IsEffectiveLevelZeroRQMCCV`,
   `IsEffectiveLevelZeroScrambledSobolRQMCCV`, `rpdeMLMCLevelZeroRetention_iff`,
   `rpdeMLQMCLevelZeroRetention_iff`, `rpdeMLMCLevelZeroRetention_cv_iff`,
   `rpdeMLQMCLevelZeroRetention_cv_iff`, `exists_cv_alters_optimal_levelZero_mlmc`,
   `exists_cv_alters_optimal_levelZero_mlqmc`):
   formalizes Assumption 3 for MC, shifted RQMC, and scrambled Sobol' RQMC estimators, the
   classical and CV-modified MLMC/MLQMC level-0 retention inequalities, and proves that an
   effective level-0 control variate can flip the optimal initial mesh choice (Remark 1).
3. **Truncation-based and SVD-based control variates** (`truncatedDiffusivity`,
   `sqrt_variance_sub_cv_ge`, `svdRankKApprox`, `svdReducedCoords`,
   `map_svdReducedCoords_stdGaussianPi`):
   defines the $t$-term truncated KL coefficient $a_t$, proves the triangle lower bound
   $\sqrt{\mathrm{Var}(X - Y)} \ge \sqrt{\mathrm{Var}(X)} - \sqrt{\mathrm{Var}(Y)}$ for MC and
   RQMC estimators, defines the rank-$k$ SVD approximation
   $\mathbf{A}_0^k = \mathbf{U}_k \mathbf{\Sigma}_k \mathbf{V}_k^T$, and proves via
   characteristic functions that $\mathbf{V}_k^T \mathbf{y}_s \sim \mathcal{N}(0, \mathbf{I}_k)$
   whenever $\mathbf{y}_s \sim \mathcal{N}(0, \mathbf{I}_s)$ and
   $\mathbf{V}_k^T \mathbf{V}_k = \mathbf{I}_k$.

## Main declarations

- `Papers.arxiv_2508_02925.isWeightedQoI`,
  `Papers.arxiv_2508_02925.isRQMCLevelEstimator`,
  `Papers.arxiv_2508_02925.isScrambledSobolRQMCLevelEstimator`,
  `Papers.arxiv_2508_02925.integral_isWeightedQoI_eq`,
  `Papers.arxiv_2508_02925.integral_isWeightedQoI_eq_unitCube`,
  `Papers.arxiv_2508_02925.integral_isRQMCLevelEstimator_eq`,
  `Papers.arxiv_2508_02925.integral_isScrambledSobolRQMCLevelEstimator_eq`,
  `Papers.arxiv_2508_02925.isEmpiricalSecondMoment`,
  `Papers.arxiv_2508_02925.integral_sq_isWeightedQoI_eq`,
  `Papers.arxiv_2508_02925.gaussianProposalRatio_le_prod_of_one_le`
- `Papers.arxiv_2508_02925.IsEffectiveLevelZeroMCCV`,
  `Papers.arxiv_2508_02925.IsEffectiveLevelZeroRQMCCV`,
  `Papers.arxiv_2508_02925.IsEffectiveLevelZeroScrambledSobolRQMCCV`,
  `Papers.arxiv_2508_02925.rpdeMLMCLevelZeroRetention_iff`,
  `Papers.arxiv_2508_02925.rpdeMLQMCLevelZeroRetention_iff`,
  `Papers.arxiv_2508_02925.rpdeMLMCLevelZeroRetention_cv_iff`,
  `Papers.arxiv_2508_02925.rpdeMLQMCLevelZeroRetention_cv_iff`,
  `Papers.arxiv_2508_02925.exists_cv_alters_optimal_levelZero_mlmc`,
  `Papers.arxiv_2508_02925.exists_cv_alters_optimal_levelZero_mlqmc`
- `Papers.arxiv_2508_02925.truncatedDiffusivity`,
  `Papers.arxiv_2508_02925.sqrt_variance_sub_cv_ge`,
  `Papers.arxiv_2508_02925.svdRankKApprox`,
  `Papers.arxiv_2508_02925.svdReducedCoords`,
  `Papers.arxiv_2508_02925.map_svdReducedCoords_stdGaussianPi`

## Source correspondence

- `Importance_Sampling.tex`: Section 4.1 (Eqs. (48), (51)--(52)) and Section 4.2 (Assumption 3,
  Remark 1, and Eqs. (55)--(57b)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### Gaussian Importance Sampling -/

section ImportanceSampling

/-- Importance-weighted quantity of interest
$Q_{\mathrm{IS}}(\mathbf{y}) =
Q(\mathbf{y}) \frac{\varphi(\mathbf{y})}{\varphi_{\bm{\alpha}}(\mathbf{y})}$. -/
@[expose]
def isWeightedQoI {s : ℕ} (α : Fin s → ℝ) (Q : (Fin s → ℝ) → ℝ) (y : Fin s → ℝ) : ℝ :=
  Q y * QMC.gaussianProposalRatio α y

/-- Defining formula for `isWeightedQoI`. -/
lemma isWeightedQoI_def {s : ℕ} (α : Fin s → ℝ) (Q : (Fin s → ℝ) → ℝ) (y : Fin s → ℝ) :
    isWeightedQoI α Q y = Q y * QMC.gaussianProposalRatio α y := rfl

/-- $R$-replicate randomly shifted QMC estimator with Gaussian importance sampling proposal
$\varphi_{\bm{\alpha}}$ via $\mathbf{y} = \Phi_{\bm{\alpha}}^{-1}(\mathbf{t})$. -/
@[expose]
def isRQMCLevelEstimator {s : ℕ} (α : Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) : ℝ :=
  QMC.rqmcEstimate R N pts shifts (fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t))

/-- Defining formula for `isRQMCLevelEstimator`. -/
lemma isRQMCLevelEstimator_def {s : ℕ} (α : Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) :
    isRQMCLevelEstimator α f R N pts shifts =
      QMC.rqmcEstimate R N pts shifts
        (fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t)) := rfl

/-- $R$-replicate Owen-scrambled Sobol' QMC estimator with Gaussian importance sampling proposal
$\varphi_{\bm{\alpha}}$ via $\mathbf{y} = \Phi_{\bm{\alpha}}^{-1}(\mathbf{t})$. -/
@[expose]
def isScrambledSobolRQMCLevelEstimator {s : ℕ} (α : Fin s → ℝ) (f : (Fin s → ℝ) → ℝ)
    (R m : ℕ) (ωs : ℕ → QMC.OwenSpace 2 s) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
    QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
      (fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t)) (ωs r)

/-- Defining formula for `isScrambledSobolRQMCLevelEstimator`. -/
lemma isScrambledSobolRQMCLevelEstimator_def {s : ℕ} (α : Fin s → ℝ) (f : (Fin s → ℝ) → ℝ)
    (R m : ℕ) (ωs : ℕ → QMC.OwenSpace 2 s) :
    isScrambledSobolRQMCLevelEstimator α f R m ωs =
      (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
          (fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t)) (ωs r) := rfl

/-- Importance sampling expectation identity on $\mathbb{R}^s$:
$\mathbb{E}_{\varphi}[Q] = \mathbb{E}_{\varphi_{\bm{\alpha}}}[Q_{\mathrm{IS}}]$. -/
theorem integral_isWeightedQoI_eq {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0)
    (Q : (Fin s → ℝ) → ℝ) :
    ∫ y, Q y ∂QMC.stdGaussianPi s = ∫ y, isWeightedQoI α Q y ∂QMC.gaussianProposalPi α :=
  (QMC.integral_mul_gaussianProposalRatio_eq hα Q).symm

/-- Unit-cube change-of-variables expectation identity under
$\mathbf{y} = \Phi_{\bm{\alpha}}^{-1}(\mathbf{t})$:
$\mathbb{E}_{\varphi}[Q] =
\int_{[0, 1]^s} Q_{\mathrm{IS}}(\Phi_{\bm{\alpha}}^{-1}(\mathbf{t}))\,\mathrm{d}\mathbf{t}$. -/
theorem integral_isWeightedQoI_eq_unitCube {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0)
    (Q : (Fin s → ℝ) → ℝ) :
    ∫ y, Q y ∂QMC.stdGaussianPi s =
      ∫ t in QMC.unitCube s, isWeightedQoI α Q (QMC.gaussianQuantileVec α t) :=
  (QMC.integral_unitCube_mul_gaussianProposalRatio_eq hα Q).symm

/-- Unbiasedness of the importance-sampled RQMC estimator `isRQMCLevelEstimator` for
$\mathbb{E}_{\varphi}[f]$. -/
theorem integral_isRQMCLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (hN : 0 < N) {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Ω → Fin s → ℝ)
    (hshifts : ∀ r ∈ Finset.range R, HasLaw (shifts r) (volume.restrict (QMC.unitCube s)) P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s)) :
    ∫ ω, isRQMCLevelEstimator α f R N pts (fun r ↦ shifts r ω) ∂P =
      ∫ y, f y ∂QMC.stdGaussianPi s := by
  have hf_is : Integrable (isWeightedQoI α f) (QMC.gaussianProposalPi α) :=
    (QMC.integrable_stdGaussianPi_iff_mul_gaussianProposalRatio hα f).mp hf
  have hmp := QMC.measurePreserving_gaussianQuantileVec α
  have hf_cube : IntegrableOn (fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t))
      (QMC.unitCube s) volume :=
    hmp.integrable_comp_of_integrable hf_is
  simp only [isRQMCLevelEstimator_def]
  rw [QMC.integral_rqmcEstimate_eq hR hN pts shifts hshifts hf_cube,
    ← integral_isWeightedQoI_eq_unitCube hα f]

/-- Unbiasedness of the importance-sampled Owen-scrambled Sobol' estimator
`isScrambledSobolRQMCLevelEstimator` for $\mathbb{E}_{\varphi}[f]$. -/
theorem integral_isScrambledSobolRQMCLevelEstimator_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R : ℕ} (hR : 0 < R) (m : ℕ) {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0)
    (ωs : ℕ → Ω → QMC.OwenSpace 2 s)
    (hωs : ∀ r ∈ Finset.range R, HasLaw (ωs r) (QMC.owenMeasure 2 s) P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s)) :
    ∫ ω, isScrambledSobolRQMCLevelEstimator α f R m (fun r ↦ ωs r ω) ∂P =
      ∫ y, f y ∂QMC.stdGaussianPi s := by
  have hf_is : Integrable (isWeightedQoI α f) (QMC.gaussianProposalPi α) :=
    (QMC.integrable_stdGaussianPi_iff_mul_gaussianProposalRatio hα f).mp hf
  have hmp := QMC.measurePreserving_gaussianQuantileVec α
  let g : (Fin s → ℝ) → ℝ := fun t ↦ isWeightedQoI α f (QMC.gaussianQuantileVec α t)
  have hf_cube : IntegrableOn g (QMC.unitCube s) volume :=
    hmp.integrable_comp_of_integrable hf_is
  have hg_owen : Integrable (QMC.scrambledQMC 2 m s (sobolPrefixNet s m) g) (QMC.owenMeasure 2 s) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (QMC.measurePreserving_owenScramble (by norm_num)
        (sobolPrefixNet s m i)).integrable_comp_of_integrable hf_cube).const_mul _
  simp only [isScrambledSobolRQMCLevelEstimator_def]
  rw [integral_const_mul,
    integral_finsetSum _ fun r hr ↦ (hωs r hr).integrable_fun_comp hg_owen]
  have hterm : ∀ r ∈ Finset.range R,
      ∫ ω, QMC.scrambledQMC 2 m s (sobolPrefixNet s m) g (ωs r ω) ∂P =
        ∫ y, f y ∂QMC.stdGaussianPi s := fun r hr ↦ by
    have hcomp := (hωs r hr).integral_comp hg_owen.aestronglyMeasurable
    simpa [Function.comp_def, g] using
      (hcomp.trans (QMC.integral_scrambledQMC (by norm_num) _ hf_cube)).trans
        (integral_isWeightedQoI_eq_unitCube hα f).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hR.ne'), one_mul]

/-- Empirical second-moment objective minimized over $\alpha_j \ge 1$ using training samples
$\{\mathbf{y}_i\}_{i=1}^n$ drawn from the target standard Gaussian $\varphi$:
$\frac{1}{n}\sum_{i=1}^n Q^2(\mathbf{y}_i)
\frac{\varphi(\mathbf{y}_i)}{\varphi_{\bm{\alpha}}(\mathbf{y}_i)}$. -/
@[expose]
def isEmpiricalSecondMoment {n s : ℕ} (ySample : ℕ → Fin s → ℝ) (Q : (Fin s → ℝ) → ℝ)
    (α : Fin s → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Q (ySample i)) ^ 2 * QMC.gaussianProposalRatio α (ySample i)

/-- Defining formula for `isEmpiricalSecondMoment`. -/
lemma isEmpiricalSecondMoment_def {n s : ℕ} (ySample : ℕ → Fin s → ℝ) (Q : (Fin s → ℝ) → ℝ)
    (α : Fin s → ℝ) :
    isEmpiricalSecondMoment (n := n) ySample Q α =
      (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, (Q (ySample i)) ^ 2 * QMC.gaussianProposalRatio α (ySample i) := rfl

/-- Exact second-moment identity justifying the target-sample optimization objective:
$\mathbb{E}_{\varphi_{\bm{\alpha}}}[Q_{\mathrm{IS}}^2] =
\mathbb{E}_{\varphi}[Q^2 \frac{\varphi}{\varphi_{\bm{\alpha}}}]$. -/
theorem integral_sq_isWeightedQoI_eq {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0)
    (Q : (Fin s → ℝ) → ℝ) :
    ∫ y, (isWeightedQoI α Q y) ^ 2 ∂QMC.gaussianProposalPi α =
      ∫ y, (Q y) ^ 2 * QMC.gaussianProposalRatio α y ∂QMC.stdGaussianPi s :=
  QMC.integral_sq_mul_gaussianProposalRatio_eq hα Q

/-- Uniform likelihood-ratio bound for moderated proposals ($\alpha_j \ge 1$):
$0 < \frac{\varphi(\mathbf{y})}{\varphi_{\bm{\alpha}}(\mathbf{y})} \le \prod_{j=1}^s \alpha_j$
for every $\mathbf{y} \in \mathbb{R}^s$. -/
theorem gaussianProposalRatio_le_prod_of_one_le {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, 1 ≤ α j) (y : Fin s → ℝ) :
    QMC.gaussianProposalRatio α y ≤ ∏ j : Fin s, α j := by
  rw [QMC.gaussianProposalRatio_eq fun j ↦ zero_lt_one.trans_le (hα j)]
  induction s with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hα0_ge : 1 ≤ α 0 := hα 0
    have hα0_pos : 0 < α 0 := zero_lt_one.trans_le hα0_ge
    have h0 : α 0 * Real.exp (-(y 0) ^ 2 / 2 * (1 - (α 0) ^ (-2 : ℝ))) ≤ α 0 := by
      have hrpow_le : (α 0) ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hα0_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hα0_ge)
      have hexp_nonpos : -(y 0) ^ 2 / 2 * (1 - (α 0) ^ (-2 : ℝ)) ≤ 0 := by
        nlinarith [sq_nonneg (y 0)]
      have hexp_le : Real.exp (-(y 0) ^ 2 / 2 * (1 - (α 0) ^ (-2 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr hexp_nonpos
      nlinarith
    exact mul_le_mul h0 (ih (fun j ↦ hα j.succ) (fun j ↦ y j.succ))
      (Finset.prod_nonneg fun j _ ↦
        mul_nonneg (zero_lt_one.trans_le (hα j.succ)).le (Real.exp_pos _).le)
      hα0_pos.le

end ImportanceSampling

/-! ### Level-0 Control Variate Effectiveness and Optimal Initial Mesh Selection -/

section LevelZeroControlVariate

/-- Assumption 3 (MC variance reduction): the level-0 control variate $\tilde{Q}_0^{\mathrm{CV}}$
reduces the single-sample variance by factor $K_0$:
$\mathrm{Var}(\tilde{Q}_0 - \tilde{Q}_0^{\mathrm{CV}}) \le K_0\,\mathrm{Var}(\tilde{Q}_0)$. -/
@[expose]
def IsEffectiveLevelZeroMCCV {Ω : Type*} [MeasurableSpace Ω] (Q₀ Q₀CV : Ω → ℝ)
    (K₀ : ℝ) (μ : Measure Ω) : Prop :=
  variance (fun ω ↦ Q₀ ω - Q₀CV ω) μ ≤ K₀ * variance Q₀ μ

/-- Assumption 3 (RQMC variance reduction): for every QMC sample size $N$, the control variate
reduces the randomly shifted QMC variance by factor $K_0^Q$:
$\mathrm{Var}(I_N(\tilde{Q}_0 - \tilde{Q}_0^{\mathrm{CV}}; \bm{\Delta})) \le
K_0^Q\,\mathrm{Var}(I_N(\tilde{Q}_0; \bm{\Delta}))$. -/
@[expose]
def IsEffectiveLevelZeroRQMCCV {s : ℕ} (pts : ℕ → ℕ → Fin s → ℝ)
    (f₀ f₀CV : (Fin s → ℝ) → ℝ) (K₀Q : ℝ) : Prop :=
  ∀ N : ℕ,
    variance (fun Δ ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts N i) Δ)
      (fun t ↦ f₀ t - f₀CV t)) (volume.restrict (QMC.unitCube s)) ≤
      K₀Q * variance (fun Δ ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts N i) Δ) f₀)
        (volume.restrict (QMC.unitCube s))

/-- Assumption 3 (Owen-scrambled Sobol' RQMC variance reduction): for every dyadic sample size
$N = 2^m$, the control variate reduces the scrambled Sobol' QMC variance by factor $K_0^Q$:
$\mathrm{Var}(I_{2^m}^{\mathrm{Sobol}}(\tilde{Q}_0 - \tilde{Q}_0^{\mathrm{CV}})) \le
K_0^Q\,\mathrm{Var}(I_{2^m}^{\mathrm{Sobol}}(\tilde{Q}_0))$. -/
@[expose]
def IsEffectiveLevelZeroScrambledSobolRQMCCV {s : ℕ} (f₀ f₀CV : (Fin s → ℝ) → ℝ)
    (K₀Q : ℝ) : Prop :=
  ∀ m : ℕ,
    variance (QMC.scrambledQMC 2 m s (sobolPrefixNet s m) (fun t ↦ f₀ t - f₀CV t))
        (QMC.owenMeasure 2 s) ≤
      K₀Q * variance (QMC.scrambledQMC 2 m s (sobolPrefixNet s m) f₀) (QMC.owenMeasure 2 s)

/-- Classical MLMC level-0 retention inequality (Eq. (55)):
$\sqrt{V_0 C_0} + \sqrt{V_1 C_1} < \sqrt{V_0 C_1}$. -/
theorem rpdeMLMCLevelZeroRetention_iff {V₀ V₁ C₀ C₁ : ℝ}
    (hV₀ : 0 < V₀) (hV₁ : 0 ≤ V₁) (hC₁ : 0 ≤ C₁) :
    Real.sqrt (V₀ * C₀) + Real.sqrt (V₁ * C₁) < Real.sqrt (V₀ * C₁) ↔
      Real.sqrt C₀ + Real.sqrt ((V₁ / V₀) * C₁) < Real.sqrt C₁ := by
  have hden_pos : 0 < Real.sqrt V₀ := Real.sqrt_pos.mpr hV₀
  rw [← div_lt_div_iff_of_pos_right hden_pos, add_div,
    Real.sqrt_mul hV₀.le, mul_div_cancel_left₀ _ hden_pos.ne',
    Real.sqrt_mul hV₀.le, mul_div_cancel_left₀ _ hden_pos.ne',
    ← Real.sqrt_div (mul_nonneg hV₁ hC₁), mul_div_right_comm]

/-- Classical MLQMC level-0 retention inequality:
$(V_0^Q)^{1/(\lambda + 1)} C_0^{\lambda/(\lambda + 1)} +
(V_1^Q)^{1/(\lambda + 1)} C_1^{\lambda/(\lambda + 1)} <
(V_0^Q)^{1/(\lambda + 1)} C_1^{\lambda/(\lambda + 1)}$. -/
theorem rpdeMLQMCLevelZeroRetention_iff {V₀Q V₁Q C₀ C₁ lam : ℝ}
    (hV₀Q : 0 < V₀Q) (hV₁Q : 0 ≤ V₁Q) :
    V₀Q ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) +
      V₁Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
        V₀Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) ↔
      C₀ ^ (lam / (lam + 1)) + (V₁Q / V₀Q) ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
        C₁ ^ (lam / (lam + 1)) := by
  have hden_pos : 0 < V₀Q ^ (1 / (lam + 1)) := Real.rpow_pos_of_pos hV₀Q _
  rw [← div_lt_div_iff_of_pos_right hden_pos, add_div,
    mul_div_cancel_left₀ _ hden_pos.ne', mul_div_cancel_left₀ _ hden_pos.ne',
    mul_div_right_comm, ← Real.div_rpow hV₁Q hV₀Q.le]

/-- CV-modified MLMC level-0 retention inequality:
$\sqrt{K_0 V_0 C_0} + \sqrt{V_1 C_1} < \sqrt{K_1 V_0 C_1}$. -/
theorem rpdeMLMCLevelZeroRetention_cv_iff {K₀ K₁ V₀ V₁ C₀ C₁ : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 < K₁) (hV₀ : 0 < V₀) (hV₁ : 0 ≤ V₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    Real.sqrt (K₀ * V₀ * C₀) + Real.sqrt (V₁ * C₁) < Real.sqrt (K₁ * V₀ * C₁) ↔
      Real.sqrt ((K₀ / K₁) * C₀) + Real.sqrt ((V₁ / (K₁ * V₀)) * C₁) < Real.sqrt C₁ := by
  have hKV_pos : 0 < K₁ * V₀ := mul_pos hK₁ hV₀
  have hden_pos : 0 < Real.sqrt (K₁ * V₀) := Real.sqrt_pos.mpr hKV_pos
  rw [← div_lt_div_iff_of_pos_right hden_pos, add_div,
    Real.sqrt_mul hKV_pos.le, mul_div_cancel_left₀ _ hden_pos.ne',
    ← Real.sqrt_div (mul_nonneg (mul_nonneg hK₀ hV₀.le) hC₀),
    ← Real.sqrt_div (mul_nonneg hV₁ hC₁),
    mul_div_right_comm (K₀ * V₀) C₀, mul_div_mul_right _ _ hV₀.ne',
    mul_div_right_comm V₁ C₁]

/-- CV-modified MLQMC level-0 retention inequality:
$(K_0^Q V_0^Q)^{1/(\lambda + 1)} C_0^{\lambda/(\lambda + 1)} +
(V_1^Q)^{1/(\lambda + 1)} C_1^{\lambda/(\lambda + 1)} <
(K_1^Q V_0^Q)^{1/(\lambda + 1)} C_1^{\lambda/(\lambda + 1)}$. -/
theorem rpdeMLQMCLevelZeroRetention_cv_iff {K₀Q K₁Q V₀Q V₁Q C₀ C₁ lam : ℝ}
    (hK₀Q : 0 ≤ K₀Q) (hK₁Q : 0 < K₁Q) (hV₀Q : 0 < V₀Q) (hV₁Q : 0 ≤ V₁Q) :
    (K₀Q * V₀Q) ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) +
      V₁Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
        (K₁Q * V₀Q) ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) ↔
      (K₀Q / K₁Q) ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) +
        (V₁Q / (K₁Q * V₀Q)) ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
          C₁ ^ (lam / (lam + 1)) := by
  have hden_pos : 0 < (K₁Q * V₀Q) ^ (1 / (lam + 1)) := Real.rpow_pos_of_pos (mul_pos hK₁Q hV₀Q) _
  rw [← div_lt_div_iff_of_pos_right hden_pos, add_div,
    mul_div_cancel_left₀ _ hden_pos.ne']
  have h1 : (K₀Q * V₀Q) ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) /
      (K₁Q * V₀Q) ^ (1 / (lam + 1)) =
      (K₀Q / K₁Q) ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) := by
    rw [mul_div_right_comm,
      ← Real.div_rpow (mul_nonneg hK₀Q hV₀Q.le) (mul_pos hK₁Q hV₀Q).le,
      mul_div_mul_right _ _ hV₀Q.ne']
  have h2 : V₁Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) /
      (K₁Q * V₀Q) ^ (1 / (lam + 1)) =
      (V₁Q / (K₁Q * V₀Q)) ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) := by
    rw [mul_div_right_comm, ← Real.div_rpow hV₁Q (mul_pos hK₁Q hV₀Q).le]
  rw [h1, h2]

/-- Remark 1 (MLMC optimal initial mesh shift): introducing an effective level-0 control variate
can make a previously beneficial level 0 suboptimal so that discarding level 0 strictly reduces
multilevel cost. -/
theorem exists_cv_alters_optimal_levelZero_mlmc :
    ∃ (K₀ K₁ V₀ V₁ C₀ C₁ : ℝ),
      0 < K₀ ∧ K₀ < 1 ∧ 0 < K₁ ∧ K₁ < 1 ∧
      0 < V₀ ∧ 0 < V₁ ∧ 0 < C₀ ∧ 0 < C₁ ∧
      Real.sqrt (V₀ * C₀) + Real.sqrt (V₁ * C₁) < Real.sqrt (V₀ * C₁) ∧
      Real.sqrt (K₁ * V₀ * C₁) < Real.sqrt (K₀ * V₀ * C₀) + Real.sqrt (V₁ * C₁) := by
  refine ⟨1 / 4, 1 / 16, 1, 1 / 4, 1, 16,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Remark 1 (MLQMC optimal initial mesh shift): for every RQMC rate $\lambda > 0$, introducing an
effective level-0 control variate can flip the MLQMC level-0 retention inequality so that a finer
mesh becomes the optimal level 0. -/
theorem exists_cv_alters_optimal_levelZero_mlqmc {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K₀Q K₁Q V₀Q V₁Q C₀ C₁ : ℝ),
      0 < K₀Q ∧ K₀Q < 1 ∧ 0 < K₁Q ∧ K₁Q < 1 ∧
      0 < V₀Q ∧ 0 < V₁Q ∧ 0 < C₀ ∧ 0 < C₁ ∧
      V₀Q ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) +
        V₁Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
          V₀Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) ∧
      (K₁Q * V₀Q) ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) <
        (K₀Q * V₀Q) ^ (1 / (lam + 1)) * C₀ ^ (lam / (lam + 1)) +
          V₁Q ^ (1 / (lam + 1)) * C₁ ^ (lam / (lam + 1)) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hexp_inv : (lam + 1) * (lam + 1)⁻¹ = 1 := mul_inv_cancel₀ hlam1.ne'
  have hexp_prod : (lam + 1) / lam * (lam / (lam + 1)) = 1 := by
    field_simp [hlam.ne', hlam1.ne']
  have hK0 : ((1 / 2 : ℝ) ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num), hexp_inv, Real.rpow_one]
  have hK1 : ((1 / 4 : ℝ) ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 4 := by
    rw [← Real.rpow_mul (by norm_num), hexp_inv, Real.rpow_one]
  have hV1 : ((1 / 3 : ℝ) ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 3 := by
    rw [← Real.rpow_mul (by norm_num), hexp_inv, Real.rpow_one]
  have hC1 : ((2 : ℝ) ^ ((lam + 1) / lam)) ^ (lam / (lam + 1)) = 2 := by
    rw [← Real.rpow_mul zero_le_two, hexp_prod, Real.rpow_one]
  refine ⟨(1 / 2 : ℝ) ^ (lam + 1), (1 / 4 : ℝ) ^ (lam + 1), 1, (1 / 3 : ℝ) ^ (lam + 1),
    1, (2 : ℝ) ^ ((lam + 1) / lam),
    Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one (by norm_num) (by norm_num) hlam1,
    Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one (by norm_num) (by norm_num) hlam1,
    zero_lt_one, Real.rpow_pos_of_pos (by norm_num) _, zero_lt_one,
    Real.rpow_pos_of_pos zero_lt_two _, ?_, ?_⟩
  · simp only [one_div, Real.one_rpow, one_mul]
    rw [show ((3 : ℝ)⁻¹ ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 3 by simpa [one_div] using hV1, hC1]
    norm_num
  · simp only [one_div, mul_one, Real.one_rpow]
    rw [show ((4 : ℝ)⁻¹ ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 4 by simpa [one_div] using hK1,
      show ((2 : ℝ)⁻¹ ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 2 by simpa [one_div] using hK0,
      show ((3 : ℝ)⁻¹ ^ (lam + 1)) ^ (lam + 1)⁻¹ = 1 / 3 by simpa [one_div] using hV1, hC1]
    norm_num

end LevelZeroControlVariate

/-! ### Truncation-Based and SVD-Based Level-0 Control Variates -/

section TruncationAndSVDCV

/-- $t$-term truncated Karhunen--Loève lognormal diffusivity
$a_t(\mathbf{x}; \mathbf{y}) = \exp(\sum_{j=0}^{t-1} y_{J(j)} \psi_{J(j)}(\mathbf{x}))$
under an index permutation $J \in S_s$ (ranking by importance $\bar{\alpha}_j$ for type-I or
identity for natural-order type-II). -/
@[expose]
def truncatedDiffusivity {s d : ℕ} (ψ : Fin s → (Fin d → ℝ) → ℝ) (J : Fin s ≃ Fin s)
    (t : ℕ) (y : Fin s → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ (j : ℕ) < t), y (J j) * ψ (J j) x)

/-- Defining formula for `truncatedDiffusivity`. -/
lemma truncatedDiffusivity_def {s d : ℕ} (ψ : Fin s → (Fin d → ℝ) → ℝ) (J : Fin s ≃ Fin s)
    (t : ℕ) (y : Fin s → ℝ) (x : Fin d → ℝ) :
    truncatedDiffusivity ψ J t y x =
      Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ (j : ℕ) < t),
        y (J j) * ψ (J j) x) := rfl

/-- When $t = s$, `truncatedDiffusivity` recovers the full $s$-term lognormal diffusivity field
`lognormalDiffusivity`. -/
theorem truncatedDiffusivity_eq_lognormalDiffusivity {s d : ℕ}
    (ψ : Fin s → (Fin d → ℝ) → ℝ) (J : Fin s ≃ Fin s) (y : Fin s → ℝ) (x : Fin d → ℝ) :
    truncatedDiffusivity ψ J s y x = lognormalDiffusivity ψ y x := by
  rw [truncatedDiffusivity_def, lognormalDiffusivity_def]
  congr 1
  have hflt : Finset.univ.filter (fun j : Fin s ↦ (j : ℕ) < s) = Finset.univ := by
    ext j; simp
  rw [hflt]
  exact Equiv.sum_comp J (fun j ↦ y j * ψ j x)

/-- Standard-deviation lower bound for control variate differences:
$\sqrt{\mathrm{Var}(X - Y)} \ge \sqrt{\mathrm{Var}(X)} - \sqrt{\mathrm{Var}(Y)}$,
valid for both MC and RQMC estimators. -/
theorem sqrt_variance_sub_cv_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance X P) - Real.sqrt (variance Y P) ≤
      Real.sqrt (variance (fun ω ↦ X ω - Y ω) P) :=
  QMC.sqrt_variance_sub_ge_sub_sqrt_variance hX hY

/-- Rank-$k$ singular value decomposition approximation
$\mathbf{A}_0^k = \mathbf{U}_k \mathbf{\Sigma}_k \mathbf{V}_k^T \in \mathbb{R}^{q_0 \times s}$
obtained by retaining the leading $k$ singular modes of $\mathbf{A}_0$. -/
@[expose]
def svdRankKApprox {q₀ s : ℕ} (U : Matrix (Fin q₀) (Fin s) ℝ) (σ : Fin s → ℝ)
    (V : Matrix (Fin s) (Fin s) ℝ) (k : ℕ) : Matrix (Fin q₀) (Fin s) ℝ :=
  Matrix.of fun i j ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
    U i r * σ r * V j r

/-- Defining formula for `svdRankKApprox`. -/
lemma svdRankKApprox_apply {q₀ s : ℕ} (U : Matrix (Fin q₀) (Fin s) ℝ) (σ : Fin s → ℝ)
    (V : Matrix (Fin s) (Fin s) ℝ) (k : ℕ) (i : Fin q₀) (j : Fin s) :
    svdRankKApprox U σ V k i j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k), U i r * σ r * V j r := rfl

/-- Reduced $k$-dimensional coordinates $\mathbf{z} = \mathbf{V}_k^T \mathbf{y}_s \in \mathbb{R}^k$
extracted from the leading $k$ right singular vectors of $\mathbf{A}_0$. -/
def svdReducedCoords {s k : ℕ} (Vk : Matrix (Fin s) (Fin k) ℝ) (y : Fin s → ℝ) : Fin k → ℝ :=
  Vk.transpose.mulVec y

/-- Defining formula for `svdReducedCoords`. -/
lemma svdReducedCoords_apply {s k : ℕ} (Vk : Matrix (Fin s) (Fin k) ℝ) (y : Fin s → ℝ)
    (r : Fin k) :
    svdReducedCoords Vk y r = ∑ j : Fin s, Vk j r * y j := by
  simp [svdReducedCoords, Matrix.mulVec, dotProduct]

private lemma charFun_gaussianReal_zero_one (u : ℝ) :
    charFun (gaussianReal 0 1) u = Complex.exp (-((u : ℂ) ^ 2) / 2) := by
  have hcf := charFun_gaussianReal (μ := 0) (v := 1) u
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul] at hcf
  exact hcf.trans (by rw [neg_div])

/-- **Orthogonal Invariance of Standard Gaussian Coordinates** (Section 4.2):
if $\mathbf{y}_s \sim \mathcal{N}(0, \mathbf{I}_s)$ and $\mathbf{V}_k \in \mathbb{R}^{s \times k}$
has orthonormal columns ($\mathbf{V}_k^T \mathbf{V}_k = \mathbf{I}_k$), then the reduced coordinates
$\mathbf{V}_k^T \mathbf{y}_s$ follow the $k$-dimensional standard Gaussian law
$\mathcal{N}(0, \mathbf{I}_k)$. -/
theorem map_svdReducedCoords_stdGaussianPi {s k : ℕ} (Vk : Matrix (Fin s) (Fin k) ℝ)
    (hVk : Vk.transpose * Vk = 1) :
    (QMC.stdGaussianPi s).map (svdReducedCoords Vk) = QMC.stdGaussianPi k := by
  have hmeas : Measurable (svdReducedCoords Vk) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    simp_rw [svdReducedCoords_apply]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hmeas_toLp_k : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → PiLp 2 fun _ : Fin k ↦ ℝ) :=
    (MeasurableEquiv.toLp (p := 2) (X := Fin k → ℝ)).measurable
  have hmeas_toLp_s : Measurable (WithLp.toLp 2 : (Fin s → ℝ) → PiLp 2 fun _ : Fin s ↦ ℝ) :=
    (MeasurableEquiv.toLp (p := 2) (X := Fin s → ℝ)).measurable
  have hfin_map : IsFiniteMeasure ((QMC.stdGaussianPi s).map (svdReducedCoords Vk)) :=
    Measure.isFiniteMeasure_map _ _
  conv_rhs => rw [QMC.stdGaussianPi_def]
  rw [← MeasureTheory.charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map hmeas_toLp_k hmeas, charFun_apply,
    integral_map (hmeas_toLp_k.comp hmeas).aemeasurable (by fun_prop)]
  let u : Fin s → ℝ := Vk.mulVec (WithLp.ofLp t)
  have h_adj : ∀ y : Fin s → ℝ,
      inner ℝ (WithLp.toLp 2 (svdReducedCoords Vk y)) t =
        inner ℝ (WithLp.toLp 2 y) (WithLp.toLp 2 u) := fun y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      svdReducedCoords_apply, u, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have h_lhs :
      (∫ y : Fin s → ℝ,
        Complex.exp (inner ℝ (WithLp.toLp 2 (svdReducedCoords Vk y)) t * Complex.I)
        ∂QMC.stdGaussianPi s) =
      ∏ j : Fin s, charFun (gaussianReal 0 1) (u j) := by
    have h_eq :
        (∫ y : Fin s → ℝ,
          Complex.exp (inner ℝ (WithLp.toLp 2 (svdReducedCoords Vk y)) t * Complex.I)
          ∂QMC.stdGaussianPi s) =
        charFun ((QMC.stdGaussianPi s).map (WithLp.toLp 2)) (WithLp.toLp 2 u) := by
      rw [charFun_apply, integral_map hmeas_toLp_s.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [h_adj y]
    rw [h_eq, QMC.stdGaussianPi_def, MeasureTheory.charFun_pi]
  have hnorm_sq : ∑ j : Fin s, (u j) ^ 2 = ∑ r : Fin k, (WithLp.ofLp t r) ^ 2 := by
    have hdot : dotProduct u u =
        dotProduct (WithLp.ofLp t) ((Vk.transpose * Vk).mulVec (WithLp.ofLp t)) := by
      dsimp only [u]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm]
    rw [hVk, Matrix.one_mulVec] at hdot
    simpa only [dotProduct, sq] using hdot
  simp only [Function.comp_apply]
  rw [h_lhs]
  simp_rw [charFun_gaussianReal_zero_one]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  simp only [← Complex.ofReal_pow, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Complex.ofReal_sum, hnorm_sq]

end TruncationAndSVDCV

end Papers.arxiv_2508_02925
