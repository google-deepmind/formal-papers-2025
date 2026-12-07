module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Giacomo Dimarco, Lorenzo
   Pareschi, "Structure and asymptotic preserving deep neural surrogates for uncertainty
   quantification in multiscale kinetic equations", arXiv:2506.10636 (v2),
   https://arxiv.org/abs/2506.10636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Single-Level Multiscale Control Variate Estimator

Formalizes the single-level multiscale control variate (MSCV) estimator and its unbiasedness,
consistency, optimal variance minimization, fluid limit behavior ($\varepsilon \to 0$), and
finite-sample optimal parameter selection from Section 3.1 of Wei Chen, Giacomo Dimarco, and
Lorenzo Pareschi, *Structure and asymptotic preserving deep neural surrogates for uncertainty
quantification in multiscale kinetic equations* (`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.mscvEstimator`: finite-sample multiscale control variate estimator
  $E_{K,L}^{\lambda}[f] = K^{-1}\sum_{k=0}^{K-1} f^{\mathrm{HF}}_k -
  \lambda (K^{-1}\sum_{k=0}^{K-1} f^{\mathrm{LF}}_k -
  L^{-1}\sum_{k=0}^{L-1} \tilde{f}^{\mathrm{LF}}_k)$.
* `Papers.arxiv_2506_10636.mscvAsymptoticEstimator`: large-$L$ control variate estimator
  $E_K^\lambda[f]$.
* `Papers.arxiv_2506_10636.mscvControlVar`: single-sample control variate random variable
  $f^\lambda = f^{\mathrm{HF}} - \lambda (f^{\mathrm{LF}} - \mathbb{E}[f^{\mathrm{LF}}])$.
* `Papers.arxiv_2506_10636.mscvOptimalLambda`: variance-minimizing control weight
  $\tilde{\lambda} = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}}) /
  \mathrm{Var}(f^{\mathrm{LF}})$.
* `Papers.arxiv_2506_10636.mscvCorrelation`: Pearson correlation coefficient $\tilde{\rho}$.
* `Papers.arxiv_2506_10636.mscvEstimator_unbiased`: unbiasedness of $E_{K,L}^\lambda[f]$ for
  every $\lambda \in \mathbb{R}$.
* `Papers.arxiv_2506_10636.mscvEstimator_L2_consistent` &
  `Papers.arxiv_2506_10636.mscvEstimator_ae_consistent`: $L^2$ and almost-sure consistency of
  $E_{K,L}^\lambda[f]$ for every $\lambda \in \mathbb{R}$.
* `Papers.arxiv_2506_10636.mscvOptimalLambda_minimizes_variance`,
  `Papers.arxiv_2506_10636.variance_mscvControlVar_optimal`,
  `Papers.arxiv_2506_10636.tendsto_mscvCorrelation_one`, and
  `Papers.arxiv_2506_10636.tendsto_mscvOptimalLambda_and_variance_zero`: optimal control weight,
  minimal variance $(1 - \tilde{\rho}^2)\mathrm{Var}(f^{\mathrm{HF}})$, correlation limit
  $\tilde{\rho} \to 1$, and vanishing Knudsen-number limit $\varepsilon \to 0$.
* `Papers.arxiv_2506_10636.variance_mscvEstimator_indep`,
  `Papers.arxiv_2506_10636.variance_mscvEstimator_indep_split`, and
  `Papers.arxiv_2506_10636.mscvFiniteSampleOptimalLambda_minimizes_variance`: finite-sample
  variance expansion and optimal weight $\lambda_* = \frac{L}{K + L} \tilde{\lambda}$.

## Source correspondence

* `ex_article.tex`, eq. `estimator` & Lemma 3.1 (lines 260–271): `mscvEstimator`,
  `mscvEstimator_zero`, `mscvEstimator_one`, `mscvEstimator_unbiased`,
  `mscvEstimator_L2_consistent`, `mscvEstimator_ae_consistent`.
* `ex_article.tex`, eqs. `estimator2`, `flambda`, `vf` (lines 280–293):
  `mscvAsymptoticEstimator`, `mscvControlVar`, `variance_mscvControlVar`.
* `ex_article.tex`, Lemma 3.2 (eqs. `lambda`, `vft`, `limit`, lines 295–322): `mscvOptimalLambda`,
  `mscvCorrelation`, `mscvCorrelation_mem_Icc`, `mscvOptimalLambda_minimizes_variance`,
  `variance_mscvControlVar_optimal`, `tendsto_mscvOptimalLambda_and_variance_zero`.
* `ex_article.tex`, eqs. `lambda1`, `lambda2`, line 356 (lines 329–356): `mscvEmpiricalLambda`,
  `mscvFiniteSampleOptimalLambda`, `variance_mscvEstimator_indep`,
  `variance_mscvEstimator_indep_split`, `mscvFiniteSampleOptimalLambda_minimizes_variance`,
  `tendsto_mscvCorrelation_one`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace Papers.arxiv_2506_10636

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Single-level multiscale control variate (MSCV) estimator
$E_{K,L}^\lambda[f] = \frac{1}{K} \sum_{k=0}^{K-1} f^{\mathrm{HF}}_k -
\lambda \left(\frac{1}{K} \sum_{k=0}^{K-1} f^{\mathrm{LF}}_k -
\frac{1}{L} \sum_{k=0}^{L-1} \tilde{f}^{\mathrm{LF}}_k\right)$. -/
@[expose] noncomputable def mscvEstimator (K L : ℕ) (lam : ℝ)
    (fHF fLF fLFTilde : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean K fHF -
    lam * (ProbabilityTheory.mcSampleMean K fLF - ProbabilityTheory.mcSampleMean L fLFTilde)

lemma mscvEstimator_def (K L : ℕ) (lam : ℝ) (fHF fLF fLFTilde : ℕ → ℝ) :
    mscvEstimator K L lam fHF fLF fLFTilde =
      ProbabilityTheory.mcSampleMean K fHF -
        lam * (ProbabilityTheory.mcSampleMean K fLF - ProbabilityTheory.mcSampleMean L fLFTilde) :=
  rfl

@[simp]
lemma mscvEstimator_apply (K L : ℕ) (lam : ℝ) (fHF fLF fLFTilde : ℕ → ℝ) :
    mscvEstimator K L lam fHF fLF fLFTilde =
      (K : ℝ)⁻¹ * ∑ k ∈ range K, fHF k -
        lam * ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF k - (L : ℝ)⁻¹ * ∑ k ∈ range L, fLFTilde k) := by
  simp [mscvEstimator, ProbabilityTheory.mcSampleMean_apply]

/-- Asymptotic ($L \to \infty$) single-level MSCV estimator
$E_K^\lambda[f] = \frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{HF}}_k -
\lambda \left(\frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{LF}}_k -
\mathbb{E}[f^{\mathrm{LF}}]\right)$. -/
@[expose] noncomputable def mscvAsymptoticEstimator (K : ℕ) (lam meanLF : ℝ)
    (fHF fLF : ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean K fHF -
    lam * (ProbabilityTheory.mcSampleMean K fLF - meanLF)

lemma mscvAsymptoticEstimator_def (K : ℕ) (lam meanLF : ℝ) (fHF fLF : ℕ → ℝ) :
    mscvAsymptoticEstimator K lam meanLF fHF fLF =
      ProbabilityTheory.mcSampleMean K fHF -
        lam * (ProbabilityTheory.mcSampleMean K fLF - meanLF) := rfl

@[simp]
lemma mscvAsymptoticEstimator_apply (K : ℕ) (lam meanLF : ℝ) (fHF fLF : ℕ → ℝ) :
    mscvAsymptoticEstimator K lam meanLF fHF fLF =
      (K : ℝ)⁻¹ * ∑ k ∈ range K, fHF k -
        lam * ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF k - meanLF) := by
  simp [mscvAsymptoticEstimator, ProbabilityTheory.mcSampleMean_apply]

/-- Control variate random variable
$f^\lambda(\omega) = f^{\mathrm{HF}}(\omega) -
\lambda (f^{\mathrm{LF}}(\omega) - \mathbb{E}[f^{\mathrm{LF}}])$. -/
@[expose] noncomputable def mscvControlVar (lam : ℝ) (fHF fLF : Ω → ℝ)
    (μ : Measure Ω) (ω : Ω) : ℝ :=
  fHF ω - lam * (fLF ω - ∫ ω', fLF ω' ∂μ)

lemma mscvControlVar_def (lam : ℝ) (fHF fLF : Ω → ℝ) (μ : Measure Ω) :
    mscvControlVar lam fHF fLF μ =
      fun ω ↦ fHF ω - lam * (fLF ω - ∫ ω', fLF ω' ∂μ) := rfl

@[simp]
lemma mscvControlVar_apply (lam : ℝ) (fHF fLF : Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    mscvControlVar lam fHF fLF μ ω = fHF ω - lam * (fLF ω - ∫ ω', fLF ω' ∂μ) := rfl

/-- Variance-minimizing control parameter
$\tilde{\lambda} = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}}) /
\mathrm{Var}(f^{\mathrm{LF}})$. -/
@[expose] noncomputable def mscvOptimalLambda (fHF fLF : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  cov[fHF, fLF; μ] / variance fLF μ

lemma mscvOptimalLambda_def (fHF fLF : Ω → ℝ) (μ : Measure Ω) :
    mscvOptimalLambda fHF fLF μ = cov[fHF, fLF; μ] / variance fLF μ := rfl

/-- Pearson correlation coefficient
$\tilde{\rho} = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}}) /
\sqrt{\mathrm{Var}(f^{\mathrm{LF}}) \mathrm{Var}(f^{\mathrm{HF}})}$. -/
@[expose] noncomputable def mscvCorrelation (fHF fLF : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  cov[fHF, fLF; μ] / Real.sqrt (variance fLF μ * variance fHF μ)

lemma mscvCorrelation_def (fHF fLF : Ω → ℝ) (μ : Measure Ω) :
    mscvCorrelation fHF fLF μ =
      cov[fHF, fLF; μ] / Real.sqrt (variance fLF μ * variance fHF μ) := rfl

/-- Optimal finite-sample control parameter
$\lambda_* = \frac{L}{K + L} \tilde{\lambda}$. -/
@[expose] noncomputable def mscvFiniteSampleOptimalLambda (K L : ℕ)
    (fHF fLF : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ((L : ℝ) / ((K : ℝ) + (L : ℝ))) * mscvOptimalLambda fHF fLF μ

lemma mscvFiniteSampleOptimalLambda_def (K L : ℕ) (fHF fLF : Ω → ℝ) (μ : Measure Ω) :
    mscvFiniteSampleOptimalLambda K L fHF fLF μ =
      ((L : ℝ) / ((K : ℝ) + (L : ℝ))) * mscvOptimalLambda fHF fLF μ := rfl

/-- Empirical plug-in control parameter $\tilde{\lambda}_K = \mathrm{Cov}_K / \mathrm{Var}_K$
computed from $K$ paired samples. -/
@[expose] noncomputable def mscvEmpiricalLambda (K : ℕ) (fHF fLF : ℕ → ℝ) : ℝ :=
  (((K : ℝ) - 1)⁻¹ *
      ∑ k ∈ range K,
        (fLF k - ProbabilityTheory.mcSampleMean K fLF) *
          (fHF k - ProbabilityTheory.mcSampleMean K fHF)) /
    ProbabilityTheory.mcSampleBesselVariance K fLF

lemma mscvEmpiricalLambda_def (K : ℕ) (fHF fLF : ℕ → ℝ) :
    mscvEmpiricalLambda K fHF fLF =
      (((K : ℝ) - 1)⁻¹ *
          ∑ k ∈ range K,
            (fLF k - ProbabilityTheory.mcSampleMean K fLF) *
              (fHF k - ProbabilityTheory.mcSampleMean K fHF)) /
        ProbabilityTheory.mcSampleBesselVariance K fLF := rfl

end Definitions

section LemmaThreeOne

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At $\lambda = 0$, the MSCV estimator $E_{K,L}^0[f]$ reduces to standard Monte Carlo on the
high-fidelity samples. -/
theorem mscvEstimator_zero (K L : ℕ) (fHF fLF fLFTilde : ℕ → ℝ) :
    mscvEstimator K L 0 fHF fLF fLFTilde = ProbabilityTheory.mcSampleMean K fHF := by
  simp [mscvEstimator]

/-- At $\lambda = 1$, $E_{K,L}^1[f] = \frac{1}{L}\sum_{k=0}^{L-1} \tilde{f}^{\mathrm{LF}}_k +
\frac{1}{K}\sum_{k=0}^{K-1} (f^{\mathrm{HF}}_k - f^{\mathrm{LF}}_k)$. -/
theorem mscvEstimator_one (K L : ℕ) (fHF fLF fLFTilde : ℕ → ℝ) :
    mscvEstimator K L 1 fHF fLF fLFTilde =
      ProbabilityTheory.mcSampleMean L fLFTilde +
        ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k - fLF k) := by
  simp only [mscvEstimator, one_mul, ProbabilityTheory.mcSampleMean_sub]
  ring

/-- Unbiasedness of the MSCV estimator (Lemma 3.1): for every $\lambda \in \mathbb{R}$ and
$K, L \ge 1$, $\mathbb{E}[E_{K,L}^\lambda[f]] = \mathbb{E}[f^{\mathrm{HF}}]$. -/
theorem mscvEstimator_unbiased {μ : Measure Ω}
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (lam : ℝ)
    {fHF fLF fLFTilde : ℕ → Ω → ℝ} {mHF mLF : ℝ}
    (hintHF : ∀ k < K, Integrable (fHF k) μ)
    (hintLF : ∀ k < K, Integrable (fLF k) μ)
    (hintLFT : ∀ k < L, Integrable (fLFTilde k) μ)
    (hmeanHF : ∀ k < K, ∫ ω, fHF k ω ∂μ = mHF)
    (hmeanLF : ∀ k < K, ∫ ω, fLF k ω ∂μ = mLF)
    (hmeanLFT : ∀ k < L, ∫ ω, fLFTilde k ω ∂μ = mLF) :
    ∫ ω, mscvEstimator K L lam
      (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω) ∂μ = mHF := by
  have h1 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean hintHF
  have h2 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fLF k ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean hintLF
  have h3 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean hintLFT
  have h23 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fLF k ω) -
      ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω)) μ := h2.sub h3
  have h_pt :
      (fun ω ↦ mscvEstimator K L lam
        (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) =
        fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω) -
          lam * (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF k ω) -
            ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω)) := rfl
  rw [h_pt, integral_sub h1 (h23.const_mul lam), integral_const_mul, integral_sub h2 h3,
    ProbabilityTheory.integral_mcSampleMean_eq hK hintHF hmeanHF,
    ProbabilityTheory.integral_mcSampleMean_eq hK hintLF hmeanLF,
    ProbabilityTheory.integral_mcSampleMean_eq hL hintLFT hmeanLFT,
    sub_self, mul_zero, sub_zero]

/-- $L^2$ consistency of the MSCV estimator (Lemma 3.1): for any $\lambda \in \mathbb{R}$,
$\mathbb{E}[(E_{K,L}^\lambda[f] - \mathbb{E}[f^{\mathrm{HF}}])^2] \to 0$ as $K, L \to \infty$
under pairwise uncorrelated homoscedastic samples in $L^2(\mu)$. -/
theorem mscvEstimator_L2_consistent {μ : Measure Ω} [IsProbabilityMeasure μ]
    (lam : ℝ) {fHF fLF fLFTilde : ℕ → Ω → ℝ} {mHF mLF VDiff VLF : ℝ}
    (hL2HF : ∀ k, MemLp (fHF k) 2 μ)
    (hL2LF : ∀ k, MemLp (fLF k) 2 μ)
    (hL2LFT : ∀ k, MemLp (fLFTilde k) 2 μ)
    (hmeanHF : ∀ k, ∫ ω, fHF k ω ∂μ = mHF)
    (hmeanLF : ∀ k, ∫ ω, fLF k ω ∂μ = mLF)
    (hmeanLFT : ∀ k, ∫ ω, fLFTilde k ω ∂μ = mLF)
    (hvarDiff : ∀ k, variance (fun ω ↦ fHF k ω - lam * fLF k ω) μ = VDiff)
    (hcovDiff : ∀ i j, i ≠ j →
      cov[fun ω ↦ fHF i ω - lam * fLF i ω, fun ω ↦ fHF j ω - lam * fLF j ω; μ] = 0)
    (hvarLFT : ∀ k, variance (fLFTilde k) μ = VLF)
    (hcovLFT : ∀ i j, i ≠ j → cov[fLFTilde i, fLFTilde j; μ] = 0)
    (hcrossZero : ∀ i j, cov[fun ω ↦ fHF i ω - lam * fLF i ω, fLFTilde j; μ] = 0) :
    Tendsto (fun p : ℕ × ℕ ↦
        meanSquaredError (fun ω ↦ mscvEstimator p.1 p.2 lam
          (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) mHF μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h_bound : ∀ K L : ℕ, 1 ≤ K → 1 ≤ L →
      meanSquaredError (fun ω ↦ mscvEstimator K L lam
        (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) mHF μ =
        VDiff / (K : ℝ) + lam ^ 2 * VLF / (L : ℝ) := by
    intro K L hK hL
    let A : Ω → ℝ := fun ω ↦
      ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω - lam * fLF k ω)
    let B : Ω → ℝ := fun ω ↦
      lam * ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω)
    have h_eq_AB :
        (fun ω ↦ mscvEstimator K L lam
          (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) =
          fun ω ↦ A ω + B ω := by
      ext ω
      simp only [mscvEstimator, ProbabilityTheory.mcSampleMean_sub,
        ProbabilityTheory.mcSampleMean_const_mul, A, B]
      ring
    have hL2_pair : ∀ k, MemLp (fun ω ↦ fHF k ω - lam * fLF k ω) 2 μ :=
      fun k ↦ (hL2HF k).sub ((hL2LF k).const_mul lam)
    have hA_L2 : MemLp A 2 μ := ProbabilityTheory.memLp_mcSampleMean fun k _ ↦ hL2_pair k
    have hB_L2 : MemLp B 2 μ :=
      (ProbabilityTheory.memLp_mcSampleMean fun k _ ↦ hL2LFT k).const_mul lam
    have hAB_L2 : MemLp (fun ω ↦ A ω + B ω) 2 μ := hA_L2.add hB_L2
    have h_unbiased : ∫ ω, (A ω + B ω) ∂μ = mHF := by
      rw [h_eq_AB.symm]
      exact mscvEstimator_unbiased hK hL lam
        (fun k _ ↦ (hL2HF k).integrable one_le_two)
        (fun k _ ↦ (hL2LF k).integrable one_le_two)
        (fun k _ ↦ (hL2LFT k).integrable one_le_two)
        (fun k _ ↦ hmeanHF k) (fun k _ ↦ hmeanLF k) (fun k _ ↦ hmeanLFT k)
    have h_cov_AB : cov[A, B; μ] = 0 := by
      have hB_eq : B = fun ω ↦ lam * ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω) := rfl
      rw [hB_eq, covariance_const_mul_right,
        ProbabilityTheory.covariance_mcSampleMean_mcSampleMean
          (fun k _ ↦ hL2_pair k) (fun k _ ↦ hL2LFT k)]
      simp [hcrossZero]
    have h_var_A : variance A μ = VDiff / (K : ℝ) :=
      ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hK
        (fun k _ ↦ hL2_pair k) (fun k _ ↦ hvarDiff k) (fun i _ j _ hij ↦ hcovDiff i j hij)
    have h_var_B : variance B μ = lam ^ 2 * VLF / (L : ℝ) := by
      have hB_eq : B = lam • fun ω ↦ ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω) := rfl
      rw [hB_eq, variance_smul,
        ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hL
          (fun k _ ↦ hL2LFT k) (fun k _ ↦ hvarLFT k) (fun i _ j _ hij ↦ hcovLFT i j hij)]
      ring
    rw [h_eq_AB, ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq hAB_L2 mHF,
      ProbabilityTheory.estimatorBias_apply, h_unbiased, sub_self, sq, zero_mul, add_zero,
      variance_fun_add hA_L2 hB_L2, h_cov_AB, h_var_A, h_var_B]
    ring
  have h_tendsto_K : Tendsto (fun p : ℕ × ℕ ↦ VDiff / (p.1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp tendsto_fst
  have h_tendsto_L :
      Tendsto (fun p : ℕ × ℕ ↦ lam ^ 2 * VLF / (p.2 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp tendsto_snd
  have h_sum :
      Tendsto (fun p : ℕ × ℕ ↦ VDiff / (p.1 : ℝ) + lam ^ 2 * VLF / (p.2 : ℝ))
        (atTop ×ˢ atTop) (𝓝 (0 + 0)) :=
    h_tendsto_K.add h_tendsto_L
  rw [add_zero] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Filter.prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with p hp
  exact (h_bound p.1 p.2 hp.1 hp.2).symm

/-- Almost-sure consistency of the MSCV estimator (Lemma 3.1): for any $\lambda \in \mathbb{R}$ and
i.i.d. integrable sequences $(f^{\mathrm{HF}}_k)$, $(f^{\mathrm{LF}}_k)$,
$(\tilde{f}^{\mathrm{LF}}_k)$ with $\mathbb{E}[f^{\mathrm{LF}}_0] =
\mathbb{E}[\tilde{f}^{\mathrm{LF}}_0]$,
$E_{K,L}^\lambda[f](\omega) \to \mathbb{E}[f^{\mathrm{HF}}_0]$ for $\mu$-a.e. $\omega$ as
$(K, L) \to (\infty, \infty)$. -/
theorem mscvEstimator_ae_consistent {μ : Measure Ω}
    (lam : ℝ) {fHF fLF fLFTilde : ℕ → Ω → ℝ}
    (hintHF : Integrable (fHF 0) μ)
    (hintLF : Integrable (fLF 0) μ)
    (hintLFT : Integrable (fLFTilde 0) μ)
    (hindepHF : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[μ] x2) fHF))
    (hindepLF : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[μ] x2) fLF))
    (hindepLFT : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[μ] x2) fLFTilde))
    (hidentHF : ∀ k, IdentDistrib (fHF k) (fHF 0) μ μ)
    (hidentLF : ∀ k, IdentDistrib (fLF k) (fLF 0) μ μ)
    (hidentLFT : ∀ k, IdentDistrib (fLFTilde k) (fLFTilde 0) μ μ)
    (hmean_eq : ∫ ω, fLFTilde 0 ω ∂μ = ∫ ω, fLF 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun p : ℕ × ℕ ↦
        mscvEstimator p.1 p.2 lam
          (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω))
      (atTop ×ˢ atTop) (𝓝 (∫ ω', fHF 0 ω' ∂μ)) := by
  have h1 := ProbabilityTheory.strong_law_ae_real fHF hintHF hindepHF hidentHF
  have h2 := ProbabilityTheory.strong_law_ae_real fLF hintLF hindepLF hidentLF
  have h3 := ProbabilityTheory.strong_law_ae_real fLFTilde hintLFT hindepLFT hidentLFT
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  have h_lim1 :
      Tendsto (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.1 (fun k ↦ fHF k ω))
        (atTop ×ˢ atTop) (𝓝 (∫ ω', fHF 0 ω' ∂μ)) := by
    have h_eq :
        (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.1 (fun k ↦ fHF k ω)) =
          fun p ↦ (∑ k ∈ range p.1, fHF k ω) / (p.1 : ℝ) := by
      ext p; simp [ProbabilityTheory.mcSampleMean_apply, div_eq_inv_mul]
    rw [h_eq]
    exact hω1.comp tendsto_fst
  have h_lim2 :
      Tendsto (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.1 (fun k ↦ fLF k ω))
        (atTop ×ˢ atTop) (𝓝 (∫ ω', fLF 0 ω' ∂μ)) := by
    have h_eq :
        (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.1 (fun k ↦ fLF k ω)) =
          fun p ↦ (∑ k ∈ range p.1, fLF k ω) / (p.1 : ℝ) := by
      ext p; simp [ProbabilityTheory.mcSampleMean_apply, div_eq_inv_mul]
    rw [h_eq]
    exact hω2.comp tendsto_fst
  have h_lim3 :
      Tendsto (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.2 (fun k ↦ fLFTilde k ω))
        (atTop ×ˢ atTop) (𝓝 (∫ ω', fLF 0 ω' ∂μ)) := by
    have h_eq :
        (fun p : ℕ × ℕ ↦ ProbabilityTheory.mcSampleMean p.2 (fun k ↦ fLFTilde k ω)) =
          fun p ↦ (∑ k ∈ range p.2, fLFTilde k ω) / (p.2 : ℝ) := by
      ext p; simp [ProbabilityTheory.mcSampleMean_apply, div_eq_inv_mul]
    rw [h_eq, ← hmean_eq]
    exact hω3.comp tendsto_snd
  have h_comb := h_lim1.sub ((tendsto_const_nhds (x := lam)).mul (h_lim2.sub h_lim3))
  have h_target :
      (∫ ω', fHF 0 ω' ∂μ) - lam * ((∫ ω', fLF 0 ω' ∂μ) - (∫ ω', fLF 0 ω' ∂μ)) =
        ∫ ω', fHF 0 ω' ∂μ := by ring
  rw [h_target] at h_comb
  exact h_comb

end LemmaThreeOne

section LemmaThreeTwoAndFiniteSample

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance formula for the control variate random variable $f^\lambda$:
$\mathrm{Var}(f^\lambda) = \mathrm{Var}(f^{\mathrm{HF}}) + \lambda^2 \mathrm{Var}(f^{\mathrm{LF}}) -
2 \lambda \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}})$. -/
theorem variance_mscvControlVar {μ : Measure Ω} [IsProbabilityMeasure μ]
    (lam : ℝ) {fHF fLF : Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : MemLp fLF 2 μ) :
    variance (mscvControlVar lam fHF fLF μ) μ =
      variance fHF μ + lam ^ 2 * variance fLF μ - 2 * lam * cov[fHF, fLF; μ] := by
  have h_shift :
      mscvControlVar lam fHF fLF μ =
        fun ω ↦ (fHF - lam • fLF) ω + lam * ∫ ω', fLF ω' ∂μ := by
    ext ω; simp [mscvControlVar]; ring
  rw [h_shift, variance_add_const ((hHF.sub (hLF.const_smul lam)).aestronglyMeasurable),
    variance_sub hHF (hLF.const_smul lam), variance_smul, covariance_smul_right]
  ring

/-- Cauchy-Schwarz inequality for covariance:
$\mathrm{Cov}(X, Y)^2 \le \mathrm{Var}(X) \mathrm{Var}(Y)$. -/
theorem covariance_sq_le_variance_mul_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ variance X μ * variance Y μ := by
  by_cases hY0 : variance Y μ = 0
  · rw [hY0, mul_zero]
    have h_quad : ∀ lam : ℝ, 0 ≤ variance X μ - 2 * lam * cov[X, Y; μ] := by
      intro lam
      have h_nn : 0 ≤ variance (mscvControlVar lam X Y μ) μ := variance_nonneg _ _
      rw [variance_mscvControlVar lam hX hY, hY0] at h_nn
      linarith
    by_contra h_ne
    have h_cov_ne : cov[X, Y; μ] ≠ 0 := fun h0 ↦ h_ne (by simp [h0])
    have h_bad := h_quad ((variance X μ + 1) / (2 * cov[X, Y; μ]))
    have h_alg :
        variance X μ - 2 * ((variance X μ + 1) / (2 * cov[X, Y; μ])) * cov[X, Y; μ] = -1 := by
      field_simp [h_cov_ne]; ring
    linarith
  · have hY_pos : 0 < variance Y μ :=
      lt_of_le_of_ne (variance_nonneg Y μ) (Ne.symm hY0)
    have h_nn : 0 ≤ variance (mscvControlVar (cov[X, Y; μ] / variance Y μ) X Y μ) μ :=
      variance_nonneg _ _
    rw [variance_mscvControlVar _ hX hY] at h_nn
    have h_alg :
        variance X μ + (cov[X, Y; μ] / variance Y μ) ^ 2 * variance Y μ -
            2 * (cov[X, Y; μ] / variance Y μ) * cov[X, Y; μ] =
          (variance X μ * variance Y μ - cov[X, Y; μ] ^ 2) / variance Y μ := by
      field_simp [hY0]; ring
    rw [h_alg, div_nonneg_iff] at h_nn
    rcases h_nn with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- The correlation coefficient $\tilde{\rho}$ lies in $[-1, 1]$. -/
theorem mscvCorrelation_mem_Icc {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF fLF : Ω → ℝ} (hHF : MemLp fHF 2 μ) (hLF : MemLp fLF 2 μ) :
    mscvCorrelation fHF fLF μ ∈ Set.Icc (-1) 1 := by
  rw [mscvCorrelation_def, Set.mem_Icc]
  have h_cs := covariance_sq_le_variance_mul_variance hHF hLF
  rw [mul_comm (variance fHF μ)] at h_cs
  have h_prod_nn : 0 ≤ variance fLF μ * variance fHF μ :=
    mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  have h_sq_le : cov[fHF, fLF; μ] ^ 2 ≤ Real.sqrt (variance fLF μ * variance fHF μ) ^ 2 := by
    rw [Real.sq_sqrt h_prod_nn]; exact h_cs
  have h_abs_le : |cov[fHF, fLF; μ]| ≤ Real.sqrt (variance fLF μ * variance fHF μ) := by
    nlinarith [abs_nonneg cov[fHF, fLF; μ], Real.sqrt_nonneg (variance fLF μ * variance fHF μ),
      sq_abs cov[fHF, fLF; μ]]
  by_cases h_den0 : Real.sqrt (variance fLF μ * variance fHF μ) = 0
  · simp [h_den0]
  · have h_den_pos : 0 < Real.sqrt (variance fLF μ * variance fHF μ) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h_den0)
    rw [abs_le] at h_abs_le
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h_den_pos]; linarith
    · rw [div_le_iff₀ h_den_pos]; linarith

/-- Global optimality of $\tilde{\lambda} = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}}) /
\mathrm{Var}(f^{\mathrm{LF}})$ (Lemma 3.2): for every $\lambda \in \mathbb{R}$,
$\mathrm{Var}(f^\lambda) = \mathrm{Var}(f^{\tilde{\lambda}}) +
\mathrm{Var}(f^{\mathrm{LF}}) (\lambda - \tilde{\lambda})^2 \ge \mathrm{Var}(f^{\tilde{\lambda}})$,
with equality iff $\lambda = \tilde{\lambda}$ whenever $\mathrm{Var}(f^{\mathrm{LF}}) \neq 0$. -/
theorem mscvOptimalLambda_minimizes_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF fLF : Ω → ℝ} (hHF : MemLp fHF 2 μ) (hLF : MemLp fLF 2 μ)
    (hVarLF : variance fLF μ ≠ 0) (lam : ℝ) :
    variance (mscvControlVar (mscvOptimalLambda fHF fLF μ) fHF fLF μ) μ ≤
        variance (mscvControlVar lam fHF fLF μ) μ ∧
      (variance (mscvControlVar lam fHF fLF μ) μ =
          variance (mscvControlVar (mscvOptimalLambda fHF fLF μ) fHF fLF μ) μ ↔
        lam = mscvOptimalLambda fHF fLF μ) := by
  have h_id :
      variance (mscvControlVar lam fHF fLF μ) μ =
        variance (mscvControlVar (mscvOptimalLambda fHF fLF μ) fHF fLF μ) μ +
          variance fLF μ * (lam - mscvOptimalLambda fHF fLF μ) ^ 2 := by
    rw [variance_mscvControlVar lam hHF hLF,
      variance_mscvControlVar (mscvOptimalLambda fHF fLF μ) hHF hLF,
      mscvOptimalLambda_def]
    field_simp [hVarLF]
    ring
  have hVar_pos : 0 < variance fLF μ :=
    lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hVarLF)
  refine ⟨?_, ?_⟩
  · rw [h_id]
    linarith [mul_nonneg (le_of_lt hVar_pos) (sq_nonneg (lam - mscvOptimalLambda fHF fLF μ))]
  · rw [h_id]
    constructor
    · intro heq
      have h_zero : variance fLF μ * (lam - mscvOptimalLambda fHF fLF μ) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h_zero with h1 | h2
      · exact absurd h1 hVarLF
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · intro hlam
      rw [hlam, sub_self, sq, mul_zero, mul_zero, add_zero]

/-- Minimal variance formula (Lemma 3.2): when $\mathrm{Var}(f^{\mathrm{LF}}) \neq 0$,
$\mathrm{Var}(f^{\tilde{\lambda}}) = (1 - \tilde{\rho}^2) \mathrm{Var}(f^{\mathrm{HF}})$. -/
theorem variance_mscvControlVar_optimal {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF fLF : Ω → ℝ} (hHF : MemLp fHF 2 μ) (hLF : MemLp fLF 2 μ)
    (hVarLF : variance fLF μ ≠ 0) :
    variance (mscvControlVar (mscvOptimalLambda fHF fLF μ) fHF fLF μ) μ =
      (1 - mscvCorrelation fHF fLF μ ^ 2) * variance fHF μ := by
  rw [variance_mscvControlVar _ hHF hLF, mscvOptimalLambda_def, mscvCorrelation_def]
  have h_prod_nn : 0 ≤ variance fLF μ * variance fHF μ :=
    mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
  by_cases hVarHF : variance fHF μ = 0
  · have h_cs := covariance_sq_le_variance_mul_variance hHF hLF
    rw [hVarHF, zero_mul] at h_cs
    have h_cov0 : cov[fHF, fLF; μ] = 0 :=
      sq_eq_zero_iff.mp (le_antisymm h_cs (sq_nonneg _))
    simp [hVarHF, h_cov0]
  · simp only [div_pow, Real.sq_sqrt h_prod_nn]
    field_simp [hVarLF, hVarHF]
    ring

/-- Fluid limit behavior as $\varepsilon \to 0$ (Lemma 3.2): if both $f^{\mathrm{HF}}_\varepsilon$
and $f^{\mathrm{LF}}_\varepsilon$ converge in $L^2(\mu)$ to a common non-degenerate limit $f^0$
with $\mathrm{Var}(f^0) \neq 0$, then $\tilde{\lambda}_\varepsilon \to 1$ and
$\mathrm{Var}(f^{\tilde{\lambda}_\varepsilon}_\varepsilon) \to 0$. -/
theorem tendsto_mscvOptimalLambda_and_variance_zero {ι : Type*} {l : Filter ι}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF fLF : ι → Ω → ℝ} {f0 : Ω → ℝ}
    (hHF : ∀ i, MemLp (fHF i) 2 μ)
    (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hf0 : MemLp f0 2 μ)
    (hVar0 : variance f0 μ ≠ 0)
    (h_convHF : Tendsto (fun i ↦ ∫ ω, (fHF i ω - f0 ω) ^ 2 ∂μ) l (𝓝 0))
    (h_convLF : Tendsto (fun i ↦ ∫ ω, (fLF i ω - f0 ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ mscvOptimalLambda (fHF i) (fLF i) μ) l (𝓝 1) ∧
      Tendsto (fun i ↦ variance (mscvControlVar
        (mscvOptimalLambda (fHF i) (fLF i) μ) (fHF i) (fLF i) μ) μ) l (𝓝 0) := by
  have h_var_diff_HF : Tendsto (fun i ↦ variance (fHF i - f0) μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_convHF
      (fun i ↦ variance_nonneg _ _) (fun i ↦ ?_)
    exact variance_le_expectation_sq ((hHF i).sub hf0).aestronglyMeasurable
  have h_var_diff_LF : Tendsto (fun i ↦ variance (fLF i - f0) μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_convLF
      (fun i ↦ variance_nonneg _ _) (fun i ↦ ?_)
    exact variance_le_expectation_sq ((hLF i).sub hf0).aestronglyMeasurable
  have h_cov_tendsto_zero : ∀ {g : ι → Ω → ℝ} {h : Ω → ℝ},
      (∀ i, MemLp (g i) 2 μ) → MemLp h 2 μ →
      Tendsto (fun i ↦ variance (g i) μ) l (𝓝 0) →
      Tendsto (fun i ↦ cov[g i, h; μ]) l (𝓝 0) := by
    intro g h hg hh hvg
    have h_abs : ∀ i, |cov[g i, h; μ]| ≤ Real.sqrt (variance (g i) μ * variance h μ) := by
      intro i
      have hcs := covariance_sq_le_variance_mul_variance (hg i) hh
      have hnn : 0 ≤ variance (g i) μ * variance h μ :=
        mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
      nlinarith [abs_nonneg cov[g i, h; μ], Real.sqrt_nonneg (variance (g i) μ * variance h μ),
        sq_abs cov[g i, h; μ], Real.sq_sqrt hnn]
    have h_sqrt : Tendsto (fun i ↦ Real.sqrt (variance (g i) μ * variance h μ)) l (𝓝 0) := by
      have h_mul : Tendsto (fun i ↦ variance (g i) μ * variance h μ) l (𝓝 (0 * variance h μ)) :=
        hvg.mul tendsto_const_nhds
      rw [zero_mul] at h_mul
      simpa using h_mul.sqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
        (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs] using h_abs i))
  have h_var_HF : Tendsto (fun i ↦ variance (fHF i) μ) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, variance (fHF i) μ =
        variance (fHF i - f0) μ + 2 * cov[fHF i - f0, f0; μ] + variance f0 μ := by
      intro i
      calc variance (fHF i) μ
          = variance ((fHF i - f0) + f0) μ := by rw [sub_add_cancel]
        _ = variance (fHF i - f0) μ + 2 * cov[fHF i - f0, f0; μ] + variance f0 μ :=
            variance_add ((hHF i).sub hf0) hf0
    simp_rw [h_id]
    have h_c := h_cov_tendsto_zero (fun i ↦ (hHF i).sub hf0) hf0 h_var_diff_HF
    simpa using (h_var_diff_HF.add (tendsto_const_nhds.mul h_c)).add tendsto_const_nhds
  have h_var_LF : Tendsto (fun i ↦ variance (fLF i) μ) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, variance (fLF i) μ =
        variance (fLF i - f0) μ + 2 * cov[fLF i - f0, f0; μ] + variance f0 μ := by
      intro i
      calc variance (fLF i) μ
          = variance ((fLF i - f0) + f0) μ := by rw [sub_add_cancel]
        _ = variance (fLF i - f0) μ + 2 * cov[fLF i - f0, f0; μ] + variance f0 μ :=
            variance_add ((hLF i).sub hf0) hf0
    simp_rw [h_id]
    have h_c := h_cov_tendsto_zero (fun i ↦ (hLF i).sub hf0) hf0 h_var_diff_LF
    simpa using (h_var_diff_LF.add (tendsto_const_nhds.mul h_c)).add tendsto_const_nhds
  have h_cov_HFLF : Tendsto (fun i ↦ cov[fHF i, fLF i; μ]) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, cov[fHF i, fLF i; μ] =
        cov[fHF i - f0, fLF i - f0; μ] + cov[fHF i - f0, f0; μ] +
          cov[f0, fLF i - f0; μ] + variance f0 μ := by
      intro i
      calc cov[fHF i, fLF i; μ]
          = cov[(fHF i - f0) + f0, (fLF i - f0) + f0; μ] := by
              rw [sub_add_cancel, sub_add_cancel]
        _ = cov[fHF i - f0, fLF i - f0; μ] + cov[fHF i - f0, f0; μ] +
              cov[f0, fLF i - f0; μ] + variance f0 μ := by
            rw [covariance_add_left ((hHF i).sub hf0) hf0 (((hLF i).sub hf0).add hf0),
              covariance_add_right ((hHF i).sub hf0) ((hLF i).sub hf0) hf0,
              covariance_add_right hf0 ((hLF i).sub hf0) hf0,
              covariance_self hf0.aemeasurable]
            ring
    simp_rw [h_id]
    have h_c1 := h_cov_tendsto_zero (fun i ↦ (hHF i).sub hf0) hf0 h_var_diff_HF
    have h_c2 : Tendsto (fun i ↦ cov[f0, fLF i - f0; μ]) l (𝓝 0) := by
      simp_rw [covariance_comm f0]
      exact h_cov_tendsto_zero (fun i ↦ (hLF i).sub hf0) hf0 h_var_diff_LF
    have h_c12 : Tendsto (fun i ↦ cov[fHF i - f0, fLF i - f0; μ]) l (𝓝 0) := by
      have h_abs : ∀ i,
          |cov[fHF i - f0, fLF i - f0; μ]| ≤
            Real.sqrt (variance (fHF i - f0) μ * variance (fLF i - f0) μ) := by
        intro i
        have hcs := covariance_sq_le_variance_mul_variance ((hHF i).sub hf0) ((hLF i).sub hf0)
        have hnn : 0 ≤ variance (fHF i - f0) μ * variance (fLF i - f0) μ :=
          mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
        nlinarith [abs_nonneg cov[fHF i - f0, fLF i - f0; μ],
          Real.sqrt_nonneg (variance (fHF i - f0) μ * variance (fLF i - f0) μ),
          sq_abs cov[fHF i - f0, fLF i - f0; μ], Real.sq_sqrt hnn]
      have h_sqrt :
          Tendsto (fun i ↦ Real.sqrt (variance (fHF i - f0) μ * variance (fLF i - f0) μ))
            l (𝓝 0) := by
        have h_mul := h_var_diff_HF.mul h_var_diff_LF
        rw [zero_mul] at h_mul
        simpa using h_mul.sqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
          (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs] using h_abs i))
    simpa using ((h_c12.add h_c1).add h_c2).add tendsto_const_nhds
  have h_lam_tendsto : Tendsto (fun i ↦ mscvOptimalLambda (fHF i) (fLF i) μ) l (𝓝 1) := by
    simp_rw [mscvOptimalLambda_def]
    rw [← div_self hVar0]
    exact h_cov_HFLF.div h_var_LF hVar0
  refine ⟨h_lam_tendsto, ?_⟩
  have h_var_opt_eq :
      ∀ i, variance (mscvControlVar
        (mscvOptimalLambda (fHF i) (fLF i) μ) (fHF i) (fLF i) μ) μ =
          variance (fHF i) μ +
            mscvOptimalLambda (fHF i) (fLF i) μ ^ 2 * variance (fLF i) μ -
            2 * mscvOptimalLambda (fHF i) (fLF i) μ * cov[fHF i, fLF i; μ] :=
    fun i ↦ variance_mscvControlVar _ (hHF i) (hLF i)
  simp_rw [h_var_opt_eq]
  have h_lim_var :
      Tendsto (fun i ↦ variance (fHF i) μ +
          mscvOptimalLambda (fHF i) (fLF i) μ ^ 2 * variance (fLF i) μ -
          2 * mscvOptimalLambda (fHF i) (fLF i) μ * cov[fHF i, fLF i; μ])
        l (𝓝 (variance f0 μ + 1 ^ 2 * variance f0 μ - 2 * 1 * variance f0 μ)) :=
    (h_var_HF.add ((h_lam_tendsto.pow 2).mul h_var_LF)).sub
      ((tendsto_const_nhds.mul h_lam_tendsto).mul h_cov_HFLF)
  have h_zero : variance f0 μ + 1 ^ 2 * variance f0 μ - 2 * 1 * variance f0 μ = 0 := by ring
  rw [h_zero] at h_lim_var
  exact h_lim_var

/-- Finite-sample variance of the independent two-batch MSCV estimator $E_{K,L}^\lambda[f]$
(Section 3.1, eqs. on lines 339–340):
$\mathrm{Var}(E_{K,L}^\lambda[f]) = K^{-1}\mathrm{Var}(f^{\mathrm{HF}} - \lambda f^{\mathrm{LF}}) +
L^{-1}\mathrm{Var}(\lambda f^{\mathrm{LF}}) =
K^{-1}(\mathrm{Var}(f^{\mathrm{HF}}) - 2\lambda \mathrm{Cov}(f^{\mathrm{LF}}, f^{\mathrm{HF}})) +
(K^{-1} + L^{-1}) \lambda^2 \mathrm{Var}(f^{\mathrm{LF}})$. -/
theorem variance_mscvEstimator_indep {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (lam : ℝ)
    {fHF fLF fLFTilde : ℕ → Ω → ℝ} {VHF VLF CovHFLF : ℝ}
    (hL2HF : ∀ k < K, MemLp (fHF k) 2 μ)
    (hL2LF : ∀ k < K, MemLp (fLF k) 2 μ)
    (hL2LFT : ∀ k < L, MemLp (fLFTilde k) 2 μ)
    (hvarHF : ∀ k < K, variance (fHF k) μ = VHF)
    (hvarLF : ∀ k < K, variance (fLF k) μ = VLF)
    (hvarLFT : ∀ k < L, variance (fLFTilde k) μ = VLF)
    (hcovPair : ∀ k < K, cov[fHF k, fLF k; μ] = CovHFLF)
    (hcovHF : ∀ i < K, ∀ j < K, i ≠ j → cov[fHF i, fHF j; μ] = 0)
    (hcovLF : ∀ i < K, ∀ j < K, i ≠ j → cov[fLF i, fLF j; μ] = 0)
    (hcovHFLF : ∀ i < K, ∀ j < K, i ≠ j → cov[fHF i, fLF j; μ] = 0)
    (hcovLFT : ∀ i < L, ∀ j < L, i ≠ j → cov[fLFTilde i, fLFTilde j; μ] = 0)
    (hcrossHFLFT : ∀ i < K, ∀ j < L, cov[fHF i, fLFTilde j; μ] = 0)
    (hcrossLFLFT : ∀ i < K, ∀ j < L, cov[fLF i, fLFTilde j; μ] = 0) :
    variance (fun ω ↦ mscvEstimator K L lam
      (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) μ =
      (K : ℝ)⁻¹ * (VHF - 2 * lam * CovHFLF) +
        ((K : ℝ)⁻¹ + (L : ℝ)⁻¹) * lam ^ 2 * VLF := by
  let A : Ω → ℝ := fun ω ↦
    ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω - lam * fLF k ω)
  let B : Ω → ℝ := fun ω ↦
    lam * ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω)
  have h_eq :
      (fun ω ↦ mscvEstimator K L lam
        (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) =
        fun ω ↦ A ω + B ω := by
    ext ω
    simp only [mscvEstimator, ProbabilityTheory.mcSampleMean_sub,
      ProbabilityTheory.mcSampleMean_const_mul, A, B]
    ring
  have hL2_pair : ∀ k < K, MemLp (fun ω ↦ fHF k ω - lam * fLF k ω) 2 μ :=
    fun k hk ↦ (hL2HF k hk).sub ((hL2LF k hk).const_mul lam)
  have hA_L2 : MemLp A 2 μ := ProbabilityTheory.memLp_mcSampleMean hL2_pair
  have hB_L2 : MemLp B 2 μ :=
    (ProbabilityTheory.memLp_mcSampleMean hL2LFT).const_mul lam
  have h_var_pair : ∀ k < K,
      variance (fun ω ↦ fHF k ω - lam * fLF k ω) μ =
        VHF - 2 * lam * CovHFLF + lam ^ 2 * VLF := by
    intro k hk
    have h_sub_eq :
        (fun ω ↦ fHF k ω - lam * fLF k ω) = fHF k - lam • fLF k := rfl
    rw [h_sub_eq, variance_sub (hL2HF k hk) ((hL2LF k hk).const_smul lam),
      variance_smul, covariance_smul_right, hvarHF k hk, hvarLF k hk, hcovPair k hk]
    ring
  have h_cov_pair : ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fHF i ω - lam * fLF i ω, fun ω ↦ fHF j ω - lam * fLF j ω; μ] = 0 := by
    intro i hi j hj hij
    have h_i : (fun ω ↦ fHF i ω - lam * fLF i ω) = fHF i - lam • fLF i := rfl
    have h_j : (fun ω ↦ fHF j ω - lam * fLF j ω) = fHF j - lam • fLF j := rfl
    rw [h_i, h_j, covariance_sub_sub (hL2HF i hi) ((hL2LF i hi).const_smul lam)
      (hL2HF j hj) ((hL2LF j hj).const_smul lam),
      covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
      hcovHF i hi j hj hij, hcovHFLF i hi j hj hij,
      covariance_comm (fLF i) (fHF j), hcovHFLF j hj i hi hij.symm, hcovLF i hi j hj hij]
    ring
  have h_var_A : variance A μ = (VHF - 2 * lam * CovHFLF + lam ^ 2 * VLF) / (K : ℝ) :=
    ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hK hL2_pair h_var_pair h_cov_pair
  have h_var_B : variance B μ = lam ^ 2 * VLF / (L : ℝ) := by
    have hB_eq : B = lam • fun ω ↦ ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω) := rfl
    rw [hB_eq, variance_smul,
      ProbabilityTheory.variance_mcSampleMean_of_cov_eq_zero hL hL2LFT hvarLFT hcovLFT]
    ring
  have h_cov_AB : cov[A, B; μ] = 0 := by
    have hB_eq : B = fun ω ↦ lam * ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω) := rfl
    rw [hB_eq, covariance_const_mul_right,
      ProbabilityTheory.covariance_mcSampleMean_mcSampleMean hL2_pair hL2LFT]
    have h_zero_sum :
        ∑ j ∈ range K, ∑ i ∈ range L,
          cov[fun ω ↦ fHF j ω - lam * fLF j ω, fLFTilde i; μ] = 0 := by
      refine sum_eq_zero fun j hj ↦ sum_eq_zero fun i hi ↦ ?_
      have hj' := mem_range.mp hj
      have hi' := mem_range.mp hi
      have h_j : (fun ω ↦ fHF j ω - lam * fLF j ω) = fHF j - lam • fLF j := rfl
      rw [h_j, covariance_sub_left (hL2HF j hj') ((hL2LF j hj').const_smul lam) (hL2LFT i hi'),
        covariance_smul_left, hcrossHFLFT j hj' i hi', hcrossLFLFT j hj' i hi']
      ring
    simp [h_zero_sum]
  rw [h_eq, variance_fun_add hA_L2 hB_L2, h_cov_AB, h_var_A, h_var_B]
  ring

/-- Global optimality of $\lambda_* = \frac{L}{K + L} \tilde{\lambda}$ for the finite-sample
variance objective (eq. `lambda2`, line 346): when $\mathrm{Var}(f^{\mathrm{LF}}) \neq 0$ and
$K, L \ge 1$, $\lambda_*$ minimizes
$\lambda \mapsto K^{-1}(\mathrm{Var}(f^{\mathrm{HF}}) - 2\lambda \mathrm{Cov}(f^{\mathrm{HF}},
f^{\mathrm{LF}})) + (K^{-1} + L^{-1})\lambda^2 \mathrm{Var}(f^{\mathrm{LF}})$. -/
theorem mscvFiniteSampleOptimalLambda_minimizes_variance {μ : Measure Ω}
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {fHF fLF : Ω → ℝ} (hVarLF : variance fLF μ ≠ 0) (lam : ℝ) :
    let obj : ℝ → ℝ := fun c ↦
      (K : ℝ)⁻¹ * (variance fHF μ - 2 * c * cov[fHF, fLF; μ]) +
        ((K : ℝ)⁻¹ + (L : ℝ)⁻¹) * c ^ 2 * variance fLF μ
    obj (mscvFiniteSampleOptimalLambda K L fHF fLF μ) ≤ obj lam := by
  intro obj
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have hKL_ne : (K : ℝ) + (L : ℝ) ≠ 0 := by linarith
  have hVar_pos : 0 < variance fLF μ :=
    lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hVarLF)
  have h_quad_id :
      obj lam - obj (mscvFiniteSampleOptimalLambda K L fHF fLF μ) =
        ((K : ℝ)⁻¹ + (L : ℝ)⁻¹) * variance fLF μ *
          (lam - mscvFiniteSampleOptimalLambda K L fHF fLF μ) ^ 2 := by
    simp only [obj, mscvFiniteSampleOptimalLambda_def, mscvOptimalLambda_def]
    field_simp [hK_ne, hL_ne, hKL_ne, hVarLF]
    ring
  have h_coeff_nn : 0 ≤ ((K : ℝ)⁻¹ + (L : ℝ)⁻¹) * variance fLF μ :=
    mul_nonneg (by positivity) (le_of_lt hVar_pos)
  linarith [mul_nonneg h_coeff_nn (sq_nonneg (lam - mscvFiniteSampleOptimalLambda K L fHF fLF μ))]

/-- In the vanishing Knudsen-number limit where both $f^{\mathrm{HF}}_\varepsilon$ and
$f^{\mathrm{LF}}_\varepsilon$ converge in $L^2(\mu)$ to a non-degenerate limit $f^0$
($\mathrm{Var}(f^0) \neq 0$), the Pearson correlation $\tilde{\rho}_\varepsilon \to 1$
(`ex_article.tex`, line 356). -/
theorem tendsto_mscvCorrelation_one {ι : Type*} {l : Filter ι}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fHF fLF : ι → Ω → ℝ} {f0 : Ω → ℝ}
    (hHF : ∀ i, MemLp (fHF i) 2 μ)
    (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hf0 : MemLp f0 2 μ)
    (hVar0 : variance f0 μ ≠ 0)
    (h_convHF : Tendsto (fun i ↦ ∫ ω, (fHF i ω - f0 ω) ^ 2 ∂μ) l (𝓝 0))
    (h_convLF : Tendsto (fun i ↦ ∫ ω, (fLF i ω - f0 ω) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ mscvCorrelation (fHF i) (fLF i) μ) l (𝓝 1) := by
  have h_var_diff_HF : Tendsto (fun i ↦ variance (fHF i - f0) μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_convHF
      (fun _ ↦ variance_nonneg _ _)
      (fun i ↦ variance_le_expectation_sq ((hHF i).sub hf0).aestronglyMeasurable)
  have h_var_diff_LF : Tendsto (fun i ↦ variance (fLF i - f0) μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_convLF
      (fun _ ↦ variance_nonneg _ _)
      (fun i ↦ variance_le_expectation_sq ((hLF i).sub hf0).aestronglyMeasurable)
  have h_cov_zero : ∀ {g : ι → Ω → ℝ},
      (∀ i, MemLp (g i) 2 μ) → Tendsto (fun i ↦ variance (g i) μ) l (𝓝 0) →
      Tendsto (fun i ↦ cov[g i, f0; μ]) l (𝓝 0) := by
    intro g hg hvg
    have h_abs : ∀ i, |cov[g i, f0; μ]| ≤ Real.sqrt (variance (g i) μ * variance f0 μ) := by
      intro i
      have hcs := covariance_sq_le_variance_mul_variance (hg i) hf0
      have hnn : 0 ≤ variance (g i) μ * variance f0 μ :=
        mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
      nlinarith [abs_nonneg cov[g i, f0; μ], Real.sqrt_nonneg (variance (g i) μ * variance f0 μ),
        sq_abs cov[g i, f0; μ], Real.sq_sqrt hnn]
    have h_sqrt : Tendsto (fun i ↦ Real.sqrt (variance (g i) μ * variance f0 μ)) l (𝓝 0) := by
      have h_mul : Tendsto (fun i ↦ variance (g i) μ * variance f0 μ) l (𝓝 (0 * variance f0 μ)) :=
        hvg.mul tendsto_const_nhds
      rw [zero_mul] at h_mul
      simpa using h_mul.sqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
        (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs] using h_abs i))
  have h_var_HF : Tendsto (fun i ↦ variance (fHF i) μ) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, variance (fHF i) μ =
        variance (fHF i - f0) μ + 2 * cov[fHF i - f0, f0; μ] + variance f0 μ := fun i ↦ by
      calc variance (fHF i) μ
          = variance ((fHF i - f0) + f0) μ := by rw [sub_add_cancel]
        _ = variance (fHF i - f0) μ + 2 * cov[fHF i - f0, f0; μ] + variance f0 μ :=
            variance_add ((hHF i).sub hf0) hf0
    simp_rw [h_id]
    have h_c := h_cov_zero (fun i ↦ (hHF i).sub hf0) h_var_diff_HF
    simpa using (h_var_diff_HF.add (tendsto_const_nhds.mul h_c)).add tendsto_const_nhds
  have h_var_LF : Tendsto (fun i ↦ variance (fLF i) μ) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, variance (fLF i) μ =
        variance (fLF i - f0) μ + 2 * cov[fLF i - f0, f0; μ] + variance f0 μ := fun i ↦ by
      calc variance (fLF i) μ
          = variance ((fLF i - f0) + f0) μ := by rw [sub_add_cancel]
        _ = variance (fLF i - f0) μ + 2 * cov[fLF i - f0, f0; μ] + variance f0 μ :=
            variance_add ((hLF i).sub hf0) hf0
    simp_rw [h_id]
    have h_c := h_cov_zero (fun i ↦ (hLF i).sub hf0) h_var_diff_LF
    simpa using (h_var_diff_LF.add (tendsto_const_nhds.mul h_c)).add tendsto_const_nhds
  have h_cov_HFLF : Tendsto (fun i ↦ cov[fHF i, fLF i; μ]) l (𝓝 (variance f0 μ)) := by
    have h_id : ∀ i, cov[fHF i, fLF i; μ] =
        cov[fHF i - f0, fLF i - f0; μ] + cov[fHF i - f0, f0; μ] +
          cov[f0, fLF i - f0; μ] + variance f0 μ := fun i ↦ by
      calc cov[fHF i, fLF i; μ]
          = cov[(fHF i - f0) + f0, (fLF i - f0) + f0; μ] := by rw [sub_add_cancel, sub_add_cancel]
        _ = cov[fHF i - f0, fLF i - f0; μ] + cov[fHF i - f0, f0; μ] +
              cov[f0, fLF i - f0; μ] + variance f0 μ := by
            rw [covariance_add_left ((hHF i).sub hf0) hf0 (((hLF i).sub hf0).add hf0),
              covariance_add_right ((hHF i).sub hf0) ((hLF i).sub hf0) hf0,
              covariance_add_right hf0 ((hLF i).sub hf0) hf0,
              covariance_self hf0.aemeasurable]
            ring
    simp_rw [h_id]
    have h_c1 := h_cov_zero (fun i ↦ (hHF i).sub hf0) h_var_diff_HF
    have h_c2 : Tendsto (fun i ↦ cov[f0, fLF i - f0; μ]) l (𝓝 0) := by
      simp_rw [covariance_comm f0]
      exact h_cov_zero (fun i ↦ (hLF i).sub hf0) h_var_diff_LF
    have h_c12 : Tendsto (fun i ↦ cov[fHF i - f0, fLF i - f0; μ]) l (𝓝 0) := by
      have h_abs : ∀ i,
          |cov[fHF i - f0, fLF i - f0; μ]| ≤
            Real.sqrt (variance (fHF i - f0) μ * variance (fLF i - f0) μ) := fun i ↦ by
        have hcs := covariance_sq_le_variance_mul_variance ((hHF i).sub hf0) ((hLF i).sub hf0)
        have hnn : 0 ≤ variance (fHF i - f0) μ * variance (fLF i - f0) μ :=
          mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)
        nlinarith [abs_nonneg cov[fHF i - f0, fLF i - f0; μ],
          Real.sqrt_nonneg (variance (fHF i - f0) μ * variance (fLF i - f0) μ),
          sq_abs cov[fHF i - f0, fLF i - f0; μ], Real.sq_sqrt hnn]
      have h_sqrt :
          Tendsto (fun i ↦ Real.sqrt (variance (fHF i - f0) μ * variance (fLF i - f0) μ))
            l (𝓝 0) := by
        have h_mul := h_var_diff_HF.mul h_var_diff_LF
        rw [zero_mul] at h_mul
        simpa using h_mul.sqrt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sqrt
          (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs] using h_abs i))
    simpa using ((h_c12.add h_c1).add h_c2).add tendsto_const_nhds
  have h_var0_pos : 0 < variance f0 μ :=
    lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hVar0)
  have h_den :
      Tendsto (fun i ↦ Real.sqrt (variance (fLF i) μ * variance (fHF i) μ))
        l (𝓝 (variance f0 μ)) := by
    have h_sq : Real.sqrt (variance f0 μ * variance f0 μ) = variance f0 μ := by
      rw [← sq, Real.sqrt_sq h_var0_pos.le]
    rw [← h_sq]
    exact (h_var_LF.mul h_var_HF).sqrt
  simp_rw [mscvCorrelation_def]
  rw [← div_self hVar0]
  exact h_cov_HFLF.div h_den hVar0

/-- Split form of the finite-sample MSCV variance (`ex_article.tex`, line 339):
$\mathrm{Var}(E_{K,L}^\lambda[f]) =
K^{-1}\mathrm{Var}(f^{\mathrm{HF}}_0 - \lambda f^{\mathrm{LF}}_0) +
L^{-1}\mathrm{Var}(\lambda \tilde{f}^{\mathrm{LF}}_0)$. -/
theorem variance_mscvEstimator_indep_split {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (lam : ℝ)
    {fHF fLF fLFTilde : ℕ → Ω → ℝ} {VHF VLF CovHFLF : ℝ}
    (hL2HF : ∀ k < K, MemLp (fHF k) 2 μ)
    (hL2LF : ∀ k < K, MemLp (fLF k) 2 μ)
    (hL2LFT : ∀ k < L, MemLp (fLFTilde k) 2 μ)
    (hvarHF : ∀ k < K, variance (fHF k) μ = VHF)
    (hvarLF : ∀ k < K, variance (fLF k) μ = VLF)
    (hvarLFT : ∀ k < L, variance (fLFTilde k) μ = VLF)
    (hcovPair : ∀ k < K, cov[fHF k, fLF k; μ] = CovHFLF)
    (hcovHF : ∀ i < K, ∀ j < K, i ≠ j → cov[fHF i, fHF j; μ] = 0)
    (hcovLF : ∀ i < K, ∀ j < K, i ≠ j → cov[fLF i, fLF j; μ] = 0)
    (hcovHFLF : ∀ i < K, ∀ j < K, i ≠ j → cov[fHF i, fLF j; μ] = 0)
    (hcovLFT : ∀ i < L, ∀ j < L, i ≠ j → cov[fLFTilde i, fLFTilde j; μ] = 0)
    (hcrossHFLFT : ∀ i < K, ∀ j < L, cov[fHF i, fLFTilde j; μ] = 0)
    (hcrossLFLFT : ∀ i < K, ∀ j < L, cov[fLF i, fLFTilde j; μ] = 0) :
    variance (fun ω ↦ mscvEstimator K L lam
      (fun k ↦ fHF k ω) (fun k ↦ fLF k ω) (fun k ↦ fLFTilde k ω)) μ =
      (K : ℝ)⁻¹ * variance (fun ω ↦ fHF 0 ω - lam * fLF 0 ω) μ +
        (L : ℝ)⁻¹ * variance (fun ω ↦ lam * fLFTilde 0 ω) μ := by
  have h1 := variance_mscvEstimator_indep hK hL lam hL2HF hL2LF hL2LFT hvarHF hvarLF hvarLFT
    hcovPair hcovHF hcovLF hcovHFLF hcovLFT hcrossHFLFT hcrossLFLFT
  have h_var_diff :
      variance (fun ω ↦ fHF 0 ω - lam * fLF 0 ω) μ = VHF - 2 * lam * CovHFLF + lam ^ 2 * VLF := by
    have h_sub_eq : (fun ω ↦ fHF 0 ω - lam * fLF 0 ω) = fHF 0 - lam • fLF 0 := rfl
    rw [h_sub_eq, variance_sub (hL2HF 0 (by omega)) ((hL2LF 0 (by omega)).const_smul lam),
      variance_smul, covariance_smul_right, hvarHF 0 (by omega), hvarLF 0 (by omega),
      hcovPair 0 (by omega)]
    ring
  have h_var_lft : variance (fun ω ↦ lam * fLFTilde 0 ω) μ = lam ^ 2 * VLF := by
    have h_eq : (fun ω ↦ lam * fLFTilde 0 ω) = lam • fLFTilde 0 := rfl
    rw [h_eq, variance_smul, hvarLFT 0 (by omega)]
  rw [h1, h_var_diff, h_var_lft]
  ring

end LemmaThreeTwoAndFiniteSample

end Papers.arxiv_2506_10636
