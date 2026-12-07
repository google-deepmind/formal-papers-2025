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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Papers.arxiv_2506_10636.MixedNorms
public import Papers.arxiv_2506_10636.SingleControlVariate

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiple Multiscale Control Variates and Mixed-Norm Error Estimates

Formalizes the single-control-variate mixed-norm error estimate and the multiple multiscale
control variate (MSCV) framework from Sections 3.1 and 3.2 of Wei Chen, Giacomo Dimarco, and
Lorenzo Pareschi, *Structure and asymptotic preserving deep neural surrogates for uncertainty
quantification in multiscale kinetic equations* (`arXiv:2506.10636v2`).

## Main declarations

* `Papers.arxiv_2506_10636.mscvEstimator_mixedNorm_error` &
  `Papers.arxiv_2506_10636.mscvEstimator_optimal_mixedNorm_error`: phase-space
  $L^1_w(Y; L^2(\Omega))$ error bounds for single-level MSCV estimators with general and
  variance-minimizing weights $\tilde{\lambda}(y)$.
* `Papers.arxiv_2506_10636.mmscvEstimator` &
  `Papers.arxiv_2506_10636.mmscvFiniteEstimator`: asymptotic ($E_K^\Lambda[f]$) and
  finite-sample ($E_{K,L}^\Gamma[f]$) multiple multiscale control variate estimators.
* `Papers.arxiv_2506_10636.mmscvControlVar`, `Papers.arxiv_2506_10636.mmscvCovVector`, &
  `Papers.arxiv_2506_10636.mmscvCovMatrix`: multiple control variate random variable
  $f^\Lambda$, cross-covariance vector $b$, and symmetric positive-semidefinite covariance
  matrix $C$.
* `Papers.arxiv_2506_10636.variance_mmscvControlVar`,
  `Papers.arxiv_2506_10636.mmscvOptimalLambdaVec_minimizes_variance`, &
  `Papers.arxiv_2506_10636.variance_mmscvControlVar_optimal`: quadratic variance expansion and
  global optimality of $\tilde{\Lambda} = C^{-1} b$ (Lemma 3.3).
* `Papers.arxiv_2506_10636.variance_mmscvControlVar_zero_of_mem_span` &
  `Papers.arxiv_2506_10636.variance_mmscvControlVar_optimal_zero_of_mem_span`: vanishing
  variance when the centered high-fidelity observable lies in the span of the centered control
  variates.

## Source correspondence

* `ex_article.tex`, eq. on lines 353–356: `mscvEstimator_mixedNorm_error`,
  `mscvEstimator_optimal_mixedNorm_error`.
* `ex_article.tex`, eqs. `mpestimator`, `fLambda`, `notation`, `varfL` (lines 363–388):
  `mmscvEstimator`, `mmscvFiniteEstimator`, `mmscvControlVar`, `mmscvCovVector`,
  `mmscvCovMatrix`, `mmscvCovMatrix_isSymm`, `mmscvCovMatrix_posSemidef`,
  `mmscvCovMatrix_posDef_of_det_ne_zero`, `mmscvEstimator_unbiased`,
  `mmscvFiniteEstimator_unbiased`, `variance_mmscvControlVar`.
* `ex_article.tex`, Lemma 3.3 (`sLambda`, `varfLt`, lines 390–418) & line 457:
  `mmscvOptimalLambdaVec`, `mmscvOptimalLambdaVec_minimizes_variance`,
  `variance_mmscvControlVar_optimal`, `variance_mmscvControlVar_zero_of_mem_span`,
  `variance_mmscvControlVar_optimal_zero_of_mem_span`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Papers.arxiv_2506_10636

section SingleCVMixedNorm

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Helper inequality: for nonnegative reals $a, b, c$,
$\sqrt{a + b + c} \le \sqrt{a} + \sqrt{b} + \sqrt{c}$. -/
private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h1 : Real.sqrt (a + b + c) ≤ Real.sqrt (a + b) + Real.sqrt c := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt hc,
      Real.sqrt_nonneg (a + b), Real.sqrt_nonneg c]
  have h2 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  linarith

/-- Generic three-term $L^1_w(Y; L^2(\Omega))$ error bound whenever the pointwise second moment
splits as $\mathbb{E}[Z(\cdot, y)^2] = d(y)^2 + s(y)^2 / K + t(y)^2 / L$ with $d, s, t \ge 0$
and $K, L \ge 1$. -/
private lemma mixedPhaseStochL2Norm_le_three_term
    {μ : Measure Ω} {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {Z : Ω → Y → ℝ} {d s t : Y → ℝ}
    (hd : ∀ y, 0 ≤ d y) (hs : ∀ y, 0 ≤ s y) (ht : ∀ y, 0 ≤ t y)
    (h_mse : ∀ y, ∫ ω, Z ω y ^ 2 ∂μ = d y ^ 2 + s y ^ 2 / (K : ℝ) + t y ^ 2 / (L : ℝ))
    (hd_int : Integrable (fun y ↦ d y * w y) ν)
    (hs_int : Integrable (fun y ↦ s y * w y) ν)
    (ht_int : Integrable (fun y ↦ t y * w y) ν) :
    mixedPhaseStochL2Norm μ ν w 1 Z ≤
      detWeightedLpNorm ν w 1 d +
        detWeightedLpNorm ν w 1 s * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1 t * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrpow_K : (K : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ := by
    rw [Real.rpow_neg hK_pos.le, ← Real.sqrt_eq_rpow]
  have hrpow_L : (L : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (L : ℝ))⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, ← Real.sqrt_eq_rpow]
  have h_pt_bound : ∀ y,
      Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) ≤
        d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro y
    rw [h_mse y, hrpow_K, hrpow_L]
    have h_s := sqrt_add_three_le (a := d y ^ 2) (b := s y ^ 2 / (K : ℝ))
      (c := t y ^ 2 / (L : ℝ)) (sq_nonneg _)
      (div_nonneg (sq_nonneg _) hK_pos.le) (div_nonneg (sq_nonneg _) hL_pos.le)
    rw [Real.sqrt_sq (hd y), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hs y),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ht y),
      div_eq_mul_inv (s y), div_eq_mul_inv (t y)] at h_s
    exact h_s
  let rhsFn : Y → ℝ := fun y ↦
    d y * w y + (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
      (t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))
  have h_rhs_int : Integrable rhsFn ν :=
    (hd_int.add (hs_int.mul_const _)).add (ht_int.mul_const _)
  have h_lhs_int : Integrable (fun y ↦ |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y) ν := by
    have h_eq_fn :
        (fun y ↦ |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y) =
          fun y ↦ Real.sqrt ((d y * w y) ^ 2 +
            ((s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
            ((t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by
      ext y
      rw [abs_of_nonneg (Real.sqrt_nonneg _), h_mse y, hrpow_K, hrpow_L]
      have h_in :
          (d y * w y) ^ 2 + ((s y * w y) * (Real.sqrt (K : ℝ))⁻¹) ^ 2 +
            ((t y * w y) * (Real.sqrt (L : ℝ))⁻¹) ^ 2 =
            (d y ^ 2 + s y ^ 2 / (K : ℝ) + t y ^ 2 / (L : ℝ)) * w y ^ 2 := by
        simp only [mul_pow, inv_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt hL_pos.le]
        ring
      rw [h_in, Real.sqrt_mul (add_nonneg (add_nonneg (sq_nonneg _)
        (div_nonneg (sq_nonneg _) hK_pos.le)) (div_nonneg (sq_nonneg _) hL_pos.le)),
        Real.sqrt_sq (hw y)]
    have h_meas :
        AEStronglyMeasurable (fun y ↦ Real.sqrt ((d y * w y) ^ 2 +
          ((s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
          ((t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ν :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((hd_int.aestronglyMeasurable.pow 2).add
          ((hs_int.aestronglyMeasurable.mul_const _).pow 2)).add
          ((ht_int.aestronglyMeasurable.mul_const _).pow 2))
    refine h_rhs_int.mono' (by rw [h_eq_fn]; exact h_meas)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw y)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) * w y
        ≤ (d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ))) * w y :=
          mul_le_mul_of_nonneg_right (h_pt_bound y) (hw y)
      _ = rhsFn y := by dsimp [rhsFn]; ring
  simp only [mixedPhaseStochL2Norm_apply, detWeightedLpNorm_apply, div_one, Real.rpow_one]
  calc ∫ y, |Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ)| * w y ∂ν
      ≤ ∫ y, rhsFn y ∂ν := by
        refine integral_mono h_lhs_int h_rhs_int fun y ↦ ?_
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (∫ ω, Z ω y ^ 2 ∂μ) * w y
            ≤ (d y + s y * (K : ℝ) ^ (-(1 / 2 : ℝ)) + t y * (L : ℝ) ^ (-(1 / 2 : ℝ))) * w y :=
              mul_le_mul_of_nonneg_right (h_pt_bound y) (hw y)
          _ = rhsFn y := by dsimp [rhsFn]; ring
    _ = (∫ y, d y * w y ∂ν) +
          (∫ y, s y * w y ∂ν) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
          (∫ y, t y * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h_eq_rhs :
            ∫ y, rhsFn y ∂ν =
              ∫ y, ((fun y ↦ d y * w y) +
                (fun y ↦ (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) y +
                (fun y ↦ (t y * w y) * (L : ℝ) ^ (-(1 / 2 : ℝ))) y ∂ν := rfl
        rw [h_eq_rhs, integral_add (hd_int.add (hs_int.mul_const _)) (ht_int.mul_const _)]
        have h_eq_rhs2 :
            ∫ y, ((fun y ↦ d y * w y) +
              (fun y ↦ (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)))) y ∂ν =
              ∫ y, d y * w y + (s y * w y) * (K : ℝ) ^ (-(1 / 2 : ℝ)) ∂ν := rfl
        rw [h_eq_rhs2, integral_add hd_int (hs_int.mul_const _),
          integral_mul_const, integral_mul_const]
    _ = (∫ y, |d y| * w y ∂ν) +
          (∫ y, |s y| * w y ∂ν) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
          (∫ y, |t y| * w y ∂ν) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have had : ∀ y, |d y| = d y := fun y ↦ abs_of_nonneg (hd y)
        have has : ∀ y, |s y| = s y := fun y ↦ abs_of_nonneg (hs y)
        have hat : ∀ y, |t y| = t y := fun y ↦ abs_of_nonneg (ht y)
        simp_rw [had, has, hat]

/-- Phase-space mixed-norm $L^1_w(Y; L^2(\Omega))$ error estimate for the single-level MSCV
estimator $E_{K,L}^{\lambda(y)}[f]$ (`ex_article.tex`, lines 353–355) for an arbitrary
phase-dependent control parameter $\lambda : Y \to \mathbb{R}$. -/
theorem mscvEstimator_mixedNorm_error
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    (lam : Y → ℝ) {fHF fLF fLFTilde : ℕ → Ω → Y → ℝ}
    {mExact mNum mLF VHF VLF CovHFLF : Y → ℝ}
    (hL2HF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fHF k ω y) 2 μ)
    (hL2LF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fLF k ω y) 2 μ)
    (hL2LFT : ∀ y, ∀ k < L, MemLp (fun ω ↦ fLFTilde k ω y) 2 μ)
    (hmeanHF : ∀ y, ∀ k < K, ∫ ω, fHF k ω y ∂μ = mNum y)
    (hmeanLF : ∀ y, ∀ k < K, ∫ ω, fLF k ω y ∂μ = mLF y)
    (hmeanLFT : ∀ y, ∀ k < L, ∫ ω, fLFTilde k ω y ∂μ = mLF y)
    (hvarHF : ∀ y, ∀ k < K, variance (fun ω ↦ fHF k ω y) μ = VHF y)
    (hvarLF : ∀ y, ∀ k < K, variance (fun ω ↦ fLF k ω y) μ = VLF y)
    (hvarLFT : ∀ y, ∀ k < L, variance (fun ω ↦ fLFTilde k ω y) μ = VLF y)
    (hcovPair : ∀ y, ∀ k < K, cov[fun ω ↦ fHF k ω y, fun ω ↦ fLF k ω y; μ] = CovHFLF y)
    (hcovHF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fHF j ω y; μ] = 0)
    (hcovLF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fLF i ω y, fun ω ↦ fLF j ω y; μ] = 0)
    (hcovHFLF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fLF j ω y; μ] = 0)
    (hcovLFT : ∀ y, ∀ i < L, ∀ j < L, i ≠ j →
      cov[fun ω ↦ fLFTilde i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (hcrossHFLFT : ∀ y, ∀ i < K, ∀ j < L,
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (hcrossLFLFT : ∀ y, ∀ i < K, ∀ j < L,
      cov[fun ω ↦ fLF i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (h_det_int : Integrable (fun y ↦ |mExact y - mNum y| * w y) ν)
    (h_diff_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lam y * fLF 0 ω y) μ) * w y) ν)
    (h_lf_int : Integrable (fun y ↦ |lam y| * Real.sqrt (VLF y) * w y) ν) :
    mixedPhaseStochL2Norm μ ν w 1
        (fun ω y ↦ mExact y - mscvEstimator K L (lam y)
          (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y)) ≤
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lam y * fLF 0 ω y) μ)) *
          (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1 (fun y ↦ |lam y| * Real.sqrt (VLF y)) *
          (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hVLF_nn : ∀ y, 0 ≤ VLF y := fun y ↦ by
    rw [← hvarLF y 0 (by omega)]; exact variance_nonneg _ _
  have h_abs_norm :
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) =
        detWeightedLpNorm ν w 1 (fun y ↦ |mExact y - mNum y|) := by
    simp [detWeightedLpNorm_apply]
  rw [h_abs_norm]
  refine mixedPhaseStochL2Norm_le_three_term hw hK hL
    (d := fun y ↦ |mExact y - mNum y|)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (fun y ↦ ?_) h_det_int h_diff_int h_lf_int
  have h_flip :
      (fun ω ↦ (mExact y - mscvEstimator K L (lam y)
        (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y)) ^ 2) =
        fun ω ↦ (mscvEstimator K L (lam y)
          (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y) - mExact y) ^ 2 := by
    ext ω; ring
  rw [h_flip]
  have h_mem : MemLp (fun ω ↦ mscvEstimator K L (lam y)
      (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y)) 2 μ := by
    have h_eq :
        (fun ω ↦ mscvEstimator K L (lam y)
          (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y)) =
          fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω y) -
            lam y * (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF k ω y) -
              ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde k ω y)) := rfl
    rw [h_eq]
    exact (ProbabilityTheory.memLp_mcSampleMean (hL2HF y)).sub
      (((ProbabilityTheory.memLp_mcSampleMean (hL2LF y)).sub
        (ProbabilityTheory.memLp_mcSampleMean (hL2LFT y))).const_mul (lam y))
  have h_unb :
      ∫ ω, mscvEstimator K L (lam y)
        (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y) ∂μ = mNum y :=
    mscvEstimator_unbiased hK hL (lam y)
      (fun k hk ↦ (hL2HF y k hk).integrable one_le_two)
      (fun k hk ↦ (hL2LF y k hk).integrable one_le_two)
      (fun k hk ↦ (hL2LFT y k hk).integrable one_le_two)
      (hmeanHF y) (hmeanLF y) (hmeanLFT y)
  have h_var := variance_mscvEstimator_indep_split hK hL (lam y)
    (hL2HF y) (hL2LF y) (hL2LFT y) (hvarHF y) (hvarLF y) (hvarLFT y)
    (hcovPair y) (hcovHF y) (hcovLF y) (hcovHFLF y) (hcovLFT y)
    (hcrossHFLFT y) (hcrossLFLFT y)
  have h_var_lft : variance (fun ω ↦ lam y * fLFTilde 0 ω y) μ = lam y ^ 2 * VLF y := by
    have h_sm : (fun ω ↦ lam y * fLFTilde 0 ω y) = lam y • (fun ω ↦ fLFTilde 0 ω y) := rfl
    rw [h_sm, variance_smul, hvarLFT y 0 (by omega)]
  have h_mse :=
    ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq h_mem (mExact y)
  rw [ProbabilityTheory.meanSquaredError_apply, ProbabilityTheory.estimatorBias_apply,
    h_unb, h_var, h_var_lft] at h_mse
  rw [h_mse, sq_abs, Real.sq_sqrt (variance_nonneg _ _), mul_pow, sq_abs,
    Real.sq_sqrt (hVLF_nn y)]
  ring

/-- Optimal single-level MSCV mixed-norm error estimate (`ex_article.tex`, lines 353–355):
specializing to $\tilde{\lambda}(y) = \mathrm{Cov}(f^{\mathrm{HF}}_0(\cdot, y),
f^{\mathrm{LF}}_0(\cdot, y)) / \mathrm{Var}(f^{\mathrm{LF}}_0(\cdot, y))$ yields
$\lVert m_{\mathrm{exact}} - E_{K,L}^{\tilde{\lambda}}[f] \rVert_{L^1_w(Y; L^2(\Omega))} \le
\lVert m_{\mathrm{exact}} - m_{\mathrm{num}} \rVert_{L^1_w(Y)} +
\lVert (1 - \tilde{\rho}^2)^{1/2} \mathrm{Var}(f^{\mathrm{HF}})^{1/2} \rVert_{L^1_w(Y)} K^{-1/2} +
\lVert \lvert\tilde{\rho}\rvert \mathrm{Var}(f^{\mathrm{HF}})^{1/2} \rVert_{L^1_w(Y)} L^{-1/2}$. -/
theorem mscvEstimator_optimal_mixedNorm_error
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y}
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {fHF fLF fLFTilde : ℕ → Ω → Y → ℝ}
    {mExact mNum mLF VHF VLF CovHFLF : Y → ℝ}
    (hL2HF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fHF k ω y) 2 μ)
    (hL2LF : ∀ y, ∀ k < K, MemLp (fun ω ↦ fLF k ω y) 2 μ)
    (hL2LFT : ∀ y, ∀ k < L, MemLp (fun ω ↦ fLFTilde k ω y) 2 μ)
    (hmeanHF : ∀ y, ∀ k < K, ∫ ω, fHF k ω y ∂μ = mNum y)
    (hmeanLF : ∀ y, ∀ k < K, ∫ ω, fLF k ω y ∂μ = mLF y)
    (hmeanLFT : ∀ y, ∀ k < L, ∫ ω, fLFTilde k ω y ∂μ = mLF y)
    (hvarHF : ∀ y, ∀ k < K, variance (fun ω ↦ fHF k ω y) μ = VHF y)
    (hvarLF : ∀ y, ∀ k < K, variance (fun ω ↦ fLF k ω y) μ = VLF y)
    (hvarLFT : ∀ y, ∀ k < L, variance (fun ω ↦ fLFTilde k ω y) μ = VLF y)
    (hVarLF_ne : ∀ y, VLF y ≠ 0)
    (hcovPair : ∀ y, ∀ k < K, cov[fun ω ↦ fHF k ω y, fun ω ↦ fLF k ω y; μ] = CovHFLF y)
    (hcovHF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fHF j ω y; μ] = 0)
    (hcovLF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fLF i ω y, fun ω ↦ fLF j ω y; μ] = 0)
    (hcovHFLF : ∀ y, ∀ i < K, ∀ j < K, i ≠ j →
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fLF j ω y; μ] = 0)
    (hcovLFT : ∀ y, ∀ i < L, ∀ j < L, i ≠ j →
      cov[fun ω ↦ fLFTilde i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (hcrossHFLFT : ∀ y, ∀ i < K, ∀ j < L,
      cov[fun ω ↦ fHF i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (hcrossLFLFT : ∀ y, ∀ i < K, ∀ j < L,
      cov[fun ω ↦ fLF i ω y, fun ω ↦ fLFTilde j ω y; μ] = 0)
    (h_det_int : Integrable (fun y ↦ |mExact y - mNum y| * w y) ν)
    (h_sigma_int : Integrable (fun y ↦
      Real.sqrt (1 - mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ fLF 0 ω y) μ ^ 2) *
        Real.sqrt (VHF y) * w y) ν)
    (h_tau_int : Integrable (fun y ↦
      |mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ fLF 0 ω y) μ| *
        Real.sqrt (VHF y) * w y) ν) :
    let lamOpt : Y → ℝ := fun y ↦
      mscvOptimalLambda (fun ω ↦ fHF 0 ω y) (fun ω ↦ fLF 0 ω y) μ
    let rho : Y → ℝ := fun y ↦
      mscvCorrelation (fun ω ↦ fHF 0 ω y) (fun ω ↦ fLF 0 ω y) μ
    mixedPhaseStochL2Norm μ ν w 1
        (fun ω y ↦ mExact y - mscvEstimator K L (lamOpt y)
          (fun k ↦ fHF k ω y) (fun k ↦ fLF k ω y) (fun k ↦ fLFTilde k ω y)) ≤
      detWeightedLpNorm ν w 1 (fun y ↦ mExact y - mNum y) +
        detWeightedLpNorm ν w 1
          (fun y ↦ Real.sqrt (1 - rho y ^ 2) * Real.sqrt (VHF y)) *
          (K : ℝ) ^ (-(1 / 2 : ℝ)) +
        detWeightedLpNorm ν w 1 (fun y ↦ |rho y| * Real.sqrt (VHF y)) *
          (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro lamOpt rho
  have hVHF_nn : ∀ y, 0 ≤ VHF y := fun y ↦ by
    rw [← hvarHF y 0 (by omega)]; exact variance_nonneg _ _
  have hVLF_pos : ∀ y, 0 < VLF y := fun y ↦
    lt_of_le_of_ne (by rw [← hvarLF y 0 (by omega)]; exact variance_nonneg _ _)
      (Ne.symm (hVarLF_ne y))
  have h_sigma_eq : ∀ y,
      Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lamOpt y * fLF 0 ω y) μ) =
        Real.sqrt (1 - rho y ^ 2) * Real.sqrt (VHF y) := by
    intro y
    have h_shift :
        (fun ω ↦ fHF 0 ω y - lamOpt y * fLF 0 ω y) =
          fun ω ↦ mscvControlVar (lamOpt y) (fun ω' ↦ fHF 0 ω' y)
            (fun ω' ↦ fLF 0 ω' y) μ ω - lamOpt y * ∫ ω', fLF 0 ω' y ∂μ := by
      ext ω; rw [mscvControlVar_apply]; ring
    have h_mem_cv : MemLp (mscvControlVar (lamOpt y) (fun ω' ↦ fHF 0 ω' y)
        (fun ω' ↦ fLF 0 ω' y) μ) 2 μ :=
      (hL2HF y 0 (by omega)).sub
        (((hL2LF y 0 (by omega)).sub (memLp_const _)).const_mul (lamOpt y))
    have h_varLF_y : variance (fun ω ↦ fLF 0 ω y) μ ≠ 0 := by
      rw [hvarLF y 0 (by omega)]; exact hVarLF_ne y
    rw [h_shift, variance_sub_const h_mem_cv.aestronglyMeasurable,
      variance_mscvControlVar_optimal (hL2HF y 0 (by omega)) (hL2LF y 0 (by omega)) h_varLF_y,
      hvarHF y 0 (by omega)]
    have h_rho_mem := mscvCorrelation_mem_Icc (hL2HF y 0 (by omega)) (hL2LF y 0 (by omega))
    have h_one_sub : 0 ≤ 1 - rho y ^ 2 := by
      rw [Set.mem_Icc] at h_rho_mem
      nlinarith [h_rho_mem.1, h_rho_mem.2]
    exact Real.sqrt_mul h_one_sub (VHF y)
  have h_tau_eq : ∀ y,
      |lamOpt y| * Real.sqrt (VLF y) = |rho y| * Real.sqrt (VHF y) := by
    intro y
    dsimp [lamOpt, rho]
    rw [mscvOptimalLambda_def, mscvCorrelation_def,
      hcovPair y 0 (by omega), hvarLF y 0 (by omega), hvarHF y 0 (by omega)]
    by_cases hVHF0 : VHF y = 0
    · have h_cs := covariance_sq_le_variance_mul_variance
        (hL2HF y 0 (by omega)) (hL2LF y 0 (by omega))
      rw [hcovPair y 0 (by omega), hvarHF y 0 (by omega), hVHF0, zero_mul] at h_cs
      have h_cov0 : CovHFLF y = 0 :=
        sq_eq_zero_iff.mp (le_antisymm h_cs (sq_nonneg _))
      simp [hVHF0, h_cov0]
    · have hVHF_pos : 0 < VHF y := lt_of_le_of_ne (hVHF_nn y) (Ne.symm hVHF0)
      rw [abs_div, abs_of_pos (hVLF_pos y), abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (mul_pos (hVLF_pos y) hVHF_pos)),
        Real.sqrt_mul (hVLF_pos y).le]
      have hsLF : Real.sqrt (VLF y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hVLF_pos y))
      have hsHF : Real.sqrt (VHF y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hVHF_pos)
      calc (|CovHFLF y| / VLF y) * Real.sqrt (VLF y)
          = |CovHFLF y| * Real.sqrt (VLF y) / (Real.sqrt (VLF y) ^ 2) := by
            rw [Real.sq_sqrt (hVLF_pos y).le]; ring
        _ = (|CovHFLF y| / (Real.sqrt (VLF y) * Real.sqrt (VHF y))) * Real.sqrt (VHF y) := by
            field_simp [hsLF, hsHF]
  have h_diff_int : Integrable
      (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lamOpt y * fLF 0 ω y) μ) * w y) ν := by
    have h_fn : (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lamOpt y * fLF 0 ω y) μ) * w y) =
        fun y ↦ Real.sqrt (1 - rho y ^ 2) * Real.sqrt (VHF y) * w y := by
      ext y; rw [h_sigma_eq y]
    rw [h_fn]; exact h_sigma_int
  have h_lf_int : Integrable (fun y ↦ |lamOpt y| * Real.sqrt (VLF y) * w y) ν := by
    have h_fn : (fun y ↦ |lamOpt y| * Real.sqrt (VLF y) * w y) =
        fun y ↦ |rho y| * Real.sqrt (VHF y) * w y := by
      ext y; rw [h_tau_eq y]
    rw [h_fn]; exact h_tau_int
  have h_main := mscvEstimator_mixedNorm_error hw hK hL lamOpt
    hL2HF hL2LF hL2LFT hmeanHF hmeanLF hmeanLFT hvarHF hvarLF hvarLFT
    hcovPair hcovHF hcovLF hcovHFLF hcovLFT hcrossHFLFT hcrossLFLFT
    h_det_int h_diff_int h_lf_int
  have h_fn1 : (fun y ↦ Real.sqrt (variance (fun ω ↦ fHF 0 ω y - lamOpt y * fLF 0 ω y) μ)) =
      fun y ↦ Real.sqrt (1 - rho y ^ 2) * Real.sqrt (VHF y) := funext h_sigma_eq
  have h_fn2 : (fun y ↦ |lamOpt y| * Real.sqrt (VLF y)) =
      fun y ↦ |rho y| * Real.sqrt (VHF y) := funext h_tau_eq
  rw [h_fn1, h_fn2] at h_main
  exact h_main

end SingleCVMixedNorm

section MultipleControlVariates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Asymptotic ($L \to \infty$) multiple multiscale control variate estimator
$E_K^\Lambda[f] = \frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{HF}}_k -
\sum_{i=0}^{I-1} \lambda_i \left(\frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{LF}_i}_k -
\mathbb{E}[f^{\mathrm{LF}_i}]\right)$ (`ex_article.tex`, eq. `mpestimator`). -/
@[expose] noncomputable def mmscvEstimator {I : ℕ} (K : ℕ) (lam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF : Fin I → ℕ → ℝ) (meanLF : Fin I → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean K fHF -
    ∑ i : Fin I, lam i * (ProbabilityTheory.mcSampleMean K (fLF i) - meanLF i)

lemma mmscvEstimator_def {I : ℕ} (K : ℕ) (lam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF : Fin I → ℕ → ℝ) (meanLF : Fin I → ℝ) :
    mmscvEstimator K lam fHF fLF meanLF =
      ProbabilityTheory.mcSampleMean K fHF -
        ∑ i : Fin I, lam i * (ProbabilityTheory.mcSampleMean K (fLF i) - meanLF i) := rfl

@[simp]
lemma mmscvEstimator_apply {I : ℕ} (K : ℕ) (lam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF : Fin I → ℕ → ℝ) (meanLF : Fin I → ℝ) :
    mmscvEstimator K lam fHF fLF meanLF =
      (K : ℝ)⁻¹ * ∑ k ∈ range K, fHF k -
        ∑ i : Fin I, lam i * ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF i k - meanLF i) := by
  simp [mmscvEstimator, ProbabilityTheory.mcSampleMean_apply]

/-- Finite-sample multiple multiscale control variate estimator
$E_{K,L}^\Gamma[f] = \frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{HF}}_k -
\sum_{i=0}^{I-1} \gamma_i \left(\frac{1}{K}\sum_{k=0}^{K-1} f^{\mathrm{LF}_i}_k -
\frac{1}{L}\sum_{k=0}^{L-1} \tilde{f}^{\mathrm{LF}_i}_k\right)$
(`ex_article.tex`, line 487). -/
@[expose] noncomputable def mmscvFiniteEstimator {I : ℕ} (K L : ℕ) (gam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF fLFTilde : Fin I → ℕ → ℝ) : ℝ :=
  ProbabilityTheory.mcSampleMean K fHF -
    ∑ i : Fin I, gam i *
      (ProbabilityTheory.mcSampleMean K (fLF i) - ProbabilityTheory.mcSampleMean L (fLFTilde i))

lemma mmscvFiniteEstimator_def {I : ℕ} (K L : ℕ) (gam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF fLFTilde : Fin I → ℕ → ℝ) :
    mmscvFiniteEstimator K L gam fHF fLF fLFTilde =
      ProbabilityTheory.mcSampleMean K fHF -
        ∑ i : Fin I, gam i *
          (ProbabilityTheory.mcSampleMean K (fLF i) -
            ProbabilityTheory.mcSampleMean L (fLFTilde i)) := rfl

@[simp]
lemma mmscvFiniteEstimator_apply {I : ℕ} (K L : ℕ) (gam : Fin I → ℝ)
    (fHF : ℕ → ℝ) (fLF fLFTilde : Fin I → ℕ → ℝ) :
    mmscvFiniteEstimator K L gam fHF fLF fLFTilde =
      (K : ℝ)⁻¹ * ∑ k ∈ range K, fHF k -
        ∑ i : Fin I, gam i *
          ((K : ℝ)⁻¹ * ∑ k ∈ range K, fLF i k - (L : ℝ)⁻¹ * ∑ k ∈ range L, fLFTilde i k) := by
  simp [mmscvFiniteEstimator, ProbabilityTheory.mcSampleMean_apply]

/-- Multiple control variate random variable
$f^\Lambda(\omega) = f^{\mathrm{HF}}(\omega) -
\sum_{i=0}^{I-1} \lambda_i (f^{\mathrm{LF}_i}(\omega) - \mathbb{E}[f^{\mathrm{LF}_i}])$
(`ex_article.tex`, eq. `fLambda`). -/
@[expose] noncomputable def mmscvControlVar {I : ℕ} (lam : Fin I → ℝ)
    (fHF : Ω → ℝ) (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) (ω : Ω) : ℝ :=
  fHF ω - ∑ i : Fin I, lam i * (fLF i ω - ∫ ω', fLF i ω' ∂μ)

lemma mmscvControlVar_def {I : ℕ} (lam : Fin I → ℝ)
    (fHF : Ω → ℝ) (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) :
    mmscvControlVar lam fHF fLF μ =
      fun ω ↦ fHF ω - ∑ i : Fin I, lam i * (fLF i ω - ∫ ω', fLF i ω' ∂μ) := rfl

@[simp]
lemma mmscvControlVar_apply {I : ℕ} (lam : Fin I → ℝ)
    (fHF : Ω → ℝ) (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) (ω : Ω) :
    mmscvControlVar lam fHF fLF μ ω =
      fHF ω - ∑ i : Fin I, lam i * (fLF i ω - ∫ ω', fLF i ω' ∂μ) := rfl

/-- Cross-covariance vector $b \in \mathbb{R}^I$ with entries
$b_i = \mathrm{Cov}(f^{\mathrm{HF}}, f^{\mathrm{LF}_i})$ (`ex_article.tex`, eq. `notation`). -/
@[expose] noncomputable def mmscvCovVector {I : ℕ} (fHF : Ω → ℝ)
    (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) : Fin I → ℝ :=
  fun i ↦ cov[fHF, fLF i; μ]

lemma mmscvCovVector_def {I : ℕ} (fHF : Ω → ℝ) (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) :
    mmscvCovVector fHF fLF μ = fun i ↦ cov[fHF, fLF i; μ] := rfl

@[simp]
lemma mmscvCovVector_apply {I : ℕ} (fHF : Ω → ℝ) (fLF : Fin I → Ω → ℝ)
    (μ : Measure Ω) (i : Fin I) :
    mmscvCovVector fHF fLF μ i = cov[fHF, fLF i; μ] := rfl

/-- Control variate covariance matrix $C \in \mathbb{R}^{I \times I}$ with entries
$C_{ij} = \mathrm{Cov}(f^{\mathrm{LF}_i}, f^{\mathrm{LF}_j})$
(`ex_article.tex`, eq. `notation`). -/
@[expose] noncomputable def mmscvCovMatrix {I : ℕ} (fLF : Fin I → Ω → ℝ)
    (μ : Measure Ω) : Matrix (Fin I) (Fin I) ℝ :=
  Matrix.of fun i j ↦ cov[fLF i, fLF j; μ]

lemma mmscvCovMatrix_def {I : ℕ} (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) :
    mmscvCovMatrix fLF μ = Matrix.of fun i j ↦ cov[fLF i, fLF j; μ] := rfl

@[simp]
lemma mmscvCovMatrix_apply {I : ℕ} (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) (i j : Fin I) :
    mmscvCovMatrix fLF μ i j = cov[fLF i, fLF j; μ] := rfl

/-- Symmetry of the control variate covariance matrix $C$ (`ex_article.tex`, line 383). -/
theorem mmscvCovMatrix_isSymm {I : ℕ} (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) :
    (mmscvCovMatrix fLF μ).IsSymm := by
  ext i j
  simp [mmscvCovMatrix_apply, covariance_comm]

/-- Quadratic form identity $x^\top C x = \mathrm{Var}\!\left(\sum_{i=0}^{I-1} x_i
f^{\mathrm{LF}_i}\right)$. -/
theorem dotProduct_mmscvCovMatrix_mulVec {I : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) (x : Fin I → ℝ) :
    dotProduct x (mmscvCovMatrix fLF μ *ᵥ x) =
      variance (∑ i : Fin I, x i • fLF i) μ := by
  rw [ProbabilityTheory.variance_sum fun i ↦ (hLF i).const_smul (x i)]
  simp only [dotProduct, mulVec, mmscvCovMatrix_apply, mul_sum, covariance_smul_left,
    covariance_smul_right]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semidefiniteness of the covariance matrix $C$. -/
theorem mmscvCovMatrix_posSemidef {I : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ) :
    (mmscvCovMatrix fLF μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨mmscvCovMatrix_isSymm fLF μ, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mmscvCovMatrix_mulVec hLF x]
  exact variance_nonneg _ _

/-- Nonsingularity implies positive definiteness of the covariance matrix $C$. -/
theorem mmscvCovMatrix_posDef_of_det_ne_zero {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fLF : Fin I → Ω → ℝ} (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0) :
    (mmscvCovMatrix fLF μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨mmscvCovMatrix_isSymm fLF μ, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mmscvCovMatrix_mulVec hLF x]
  refine lt_of_le_of_ne (variance_nonneg _ _) (fun hzero ↦ hx ?_)
  have hsum_mem : MemLp (∑ i : Fin I, x i • fLF i) 2 μ :=
    memLp_finsetSum' univ fun i _ ↦ (hLF i).const_smul (x i)
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hsum_mem hzero.symm
  have hCx_zero : mmscvCovMatrix fLF μ *ᵥ x = 0 := by
    ext j
    have hcov_j : cov[fLF j, ∑ i : Fin I, x i • fLF i; μ] = 0 := by
      rw [ProbabilityTheory.covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [ProbabilityTheory.covariance_sum_right (fun i ↦ (hLF i).const_smul (x i)) (hLF j)]
      at hcov_j
    simp only [mulVec, dotProduct, mmscvCovMatrix_apply, Pi.zero_apply]
    simp only [covariance_smul_right] at hcov_j
    rw [← hcov_j]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hunit : IsUnit (mmscvCovMatrix fLF μ).det := isUnit_iff_ne_zero.mpr hdet
  have h1 := congrArg ((mmscvCovMatrix fLF μ)⁻¹ *ᵥ ·) hCx_zero
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1

/-- Unbiasedness of the asymptotic multiple MSCV estimator $E_K^\Lambda[f]$ (`eq. mpestimator`). -/
theorem mmscvEstimator_unbiased {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 1 ≤ K) (lam : Fin I → ℝ)
    {fHF : ℕ → Ω → ℝ} {fLF : Fin I → ℕ → Ω → ℝ} {mHF : ℝ} {meanLF : Fin I → ℝ}
    (hintHF : ∀ k < K, Integrable (fHF k) μ)
    (hintLF : ∀ i, ∀ k < K, Integrable (fLF i k) μ)
    (hmeanHF : ∀ k < K, ∫ ω, fHF k ω ∂μ = mHF)
    (hmeanLF : ∀ i, ∀ k < K, ∫ ω, fLF i k ω ∂μ = meanLF i) :
    ∫ ω, mmscvEstimator K lam (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) meanLF ∂μ = mHF := by
  have h1 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean hintHF
  have h2 : ∀ i ∈ univ,
      Integrable (fun ω ↦ lam i * (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) -
        meanLF i)) μ := fun i _ ↦
    ((ProbabilityTheory.integrable_mcSampleMean (hintLF i)).sub (integrable_const _)).const_mul _
  have h_pt :
      (fun ω ↦ mmscvEstimator K lam (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) meanLF) =
        fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω) -
          ∑ i : Fin I, lam i *
            (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) - meanLF i) := rfl
  rw [h_pt, integral_sub h1 (integrable_finsetSum _ h2),
    ProbabilityTheory.integral_mcSampleMean_eq hK hintHF hmeanHF,
    integral_finsetSum _ h2]
  have h_zero :
      ∑ i : Fin I, ∫ ω, lam i *
        (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) - meanLF i) ∂μ = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (ProbabilityTheory.integrable_mcSampleMean (hintLF i)) (integrable_const _),
      ProbabilityTheory.integral_mcSampleMean_eq hK (hintLF i) (hmeanLF i),
      integral_const, probReal_univ]
    simp
  rw [h_zero, sub_zero]

/-- Unbiasedness of the finite-sample multiple MSCV estimator $E_{K,L}^\Gamma[f]$
(`ex_article.tex`, line 487). -/
theorem mmscvFiniteEstimator_unbiased {I : ℕ} {μ : Measure Ω}
    {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (gam : Fin I → ℝ)
    {fHF : ℕ → Ω → ℝ} {fLF fLFTilde : Fin I → ℕ → Ω → ℝ} {mHF : ℝ} {meanLF : Fin I → ℝ}
    (hintHF : ∀ k < K, Integrable (fHF k) μ)
    (hintLF : ∀ i, ∀ k < K, Integrable (fLF i k) μ)
    (hintLFT : ∀ i, ∀ k < L, Integrable (fLFTilde i k) μ)
    (hmeanHF : ∀ k < K, ∫ ω, fHF k ω ∂μ = mHF)
    (hmeanLF : ∀ i, ∀ k < K, ∫ ω, fLF i k ω ∂μ = meanLF i)
    (hmeanLFT : ∀ i, ∀ k < L, ∫ ω, fLFTilde i k ω ∂μ = meanLF i) :
    ∫ ω, mmscvFiniteEstimator K L gam
      (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) (fun i k ↦ fLFTilde i k ω) ∂μ = mHF := by
  have h1 : Integrable (fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean hintHF
  have h2 : ∀ i ∈ univ,
      Integrable (fun ω ↦ gam i *
        (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) -
          ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde i k ω))) μ := fun i _ ↦
    ((ProbabilityTheory.integrable_mcSampleMean (hintLF i)).sub
      (ProbabilityTheory.integrable_mcSampleMean (hintLFT i))).const_mul _
  have h_pt :
      (fun ω ↦ mmscvFiniteEstimator K L gam
        (fun k ↦ fHF k ω) (fun i k ↦ fLF i k ω) (fun i k ↦ fLFTilde i k ω)) =
        fun ω ↦ ProbabilityTheory.mcSampleMean K (fun k ↦ fHF k ω) -
          ∑ i : Fin I, gam i *
            (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) -
              ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde i k ω)) := rfl
  rw [h_pt, integral_sub h1 (integrable_finsetSum _ h2),
    ProbabilityTheory.integral_mcSampleMean_eq hK hintHF hmeanHF,
    integral_finsetSum _ h2]
  have h_zero :
      ∑ i : Fin I, ∫ ω, gam i *
        (ProbabilityTheory.mcSampleMean K (fun k ↦ fLF i k ω) -
          ProbabilityTheory.mcSampleMean L (fun k ↦ fLFTilde i k ω)) ∂μ = 0 := by
    refine sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (ProbabilityTheory.integrable_mcSampleMean (hintLF i))
        (ProbabilityTheory.integrable_mcSampleMean (hintLFT i)),
      ProbabilityTheory.integral_mcSampleMean_eq hK (hintLF i) (hmeanLF i),
      ProbabilityTheory.integral_mcSampleMean_eq hL (hintLFT i) (hmeanLFT i),
      sub_self, mul_zero]
  rw [h_zero, sub_zero]

/-- Quadratic variance expansion for $f^\Lambda$ (`ex_article.tex`, eq. `varfL`):
$\mathrm{Var}(f^\Lambda) = \mathrm{Var}(f^{\mathrm{HF}}) + \Lambda^\top C \Lambda -
2 \Lambda^\top b$. -/
theorem variance_mmscvControlVar {I : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (lam : Fin I → ℝ) {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ) :
    variance (mmscvControlVar lam fHF fLF μ) μ =
      variance fHF μ + dotProduct lam (mmscvCovMatrix fLF μ *ᵥ lam) -
        2 * dotProduct lam (mmscvCovVector fHF fLF μ) := by
  have h_sum_mem : MemLp (∑ i : Fin I, lam i • fLF i) 2 μ :=
    memLp_finsetSum' univ fun i _ ↦ (hLF i).const_smul (lam i)
  have h_shift :
      mmscvControlVar lam fHF fLF μ =
        fun ω ↦ (fHF - ∑ i : Fin I, lam i • fLF i) ω +
          ∑ i : Fin I, lam i * ∫ ω', fLF i ω' ∂μ := by
    ext ω
    simp only [mmscvControlVar_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h_shift, variance_add_const (hHF.sub h_sum_mem).aestronglyMeasurable,
    variance_sub hHF h_sum_mem, dotProduct_mmscvCovMatrix_mulVec hLF lam,
    ProbabilityTheory.covariance_sum_right (fun i ↦ (hLF i).const_smul (lam i)) hHF]
  simp only [covariance_smul_right, dotProduct, mmscvCovVector_apply]
  ring

end MultipleControlVariates

section LemmaThreeThree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variance-minimizing control weight vector $\tilde{\Lambda} = C^{-1} b$
(`ex_article.tex`, eq. `sLambda`). -/
@[expose] noncomputable def mmscvOptimalLambdaVec {I : ℕ} (fHF : Ω → ℝ)
    (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) : Fin I → ℝ :=
  (mmscvCovMatrix fLF μ)⁻¹ *ᵥ mmscvCovVector fHF fLF μ

lemma mmscvOptimalLambdaVec_def {I : ℕ} (fHF : Ω → ℝ)
    (fLF : Fin I → Ω → ℝ) (μ : Measure Ω) :
    mmscvOptimalLambdaVec fHF fLF μ =
      (mmscvCovMatrix fLF μ)⁻¹ *ᵥ mmscvCovVector fHF fLF μ := rfl

/-- Normal equation $C \tilde{\Lambda} = b$ when $\det(C) \neq 0$ (`ex_article.tex`, line 413). -/
theorem mmscvCovMatrix_mulVec_optimalLambdaVec {I : ℕ} {fHF : Ω → ℝ}
    {fLF : Fin I → Ω → ℝ} {μ : Measure Ω}
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0) :
    mmscvCovMatrix fLF μ *ᵥ mmscvOptimalLambdaVec fHF fLF μ =
      mmscvCovVector fHF fLF μ := by
  have hunit : IsUnit (mmscvCovMatrix fLF μ).det := isUnit_iff_ne_zero.mpr hdet
  rw [mmscvOptimalLambdaVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
    Matrix.one_mulVec]

/-- Exact completion-of-squares identity around $\tilde{\Lambda} = C^{-1} b$:
$\mathrm{Var}(f^\Lambda) = \mathrm{Var}(f^{\tilde{\Lambda}}) +
(\Lambda - \tilde{\Lambda})^\top C (\Lambda - \tilde{\Lambda})$. -/
theorem variance_mmscvControlVar_eq_optimal_add_quad {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0) (lam : Fin I → ℝ) :
    variance (mmscvControlVar lam fHF fLF μ) μ =
      variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ +
        dotProduct (lam - mmscvOptimalLambdaVec fHF fLF μ)
          (mmscvCovMatrix fLF μ *ᵥ (lam - mmscvOptimalLambdaVec fHF fLF μ)) := by
  set C := mmscvCovMatrix fLF μ
  set b := mmscvCovVector fHF fLF μ
  set lamOpt := mmscvOptimalLambdaVec fHF fLF μ
  have hSymm : C.IsSymm := mmscvCovMatrix_isSymm fLF μ
  have hClam : C *ᵥ lamOpt = b := mmscvCovMatrix_mulVec_optimalLambdaVec hdet
  have h_cross : dotProduct lamOpt (C *ᵥ lam) = dotProduct lam b := by
    calc dotProduct lamOpt (C *ᵥ lam)
        = dotProduct (lamOpt ᵥ* C) lam := Matrix.dotProduct_mulVec lamOpt C lam
      _ = dotProduct (Cᵀ *ᵥ lamOpt) lam := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (C *ᵥ lamOpt) lam := by rw [hSymm.eq]
      _ = dotProduct lam b := by rw [hClam, dotProduct_comm]
  have h_quad :
      dotProduct (lam - lamOpt) (C *ᵥ (lam - lamOpt)) =
        (dotProduct lam (C *ᵥ lam) - 2 * dotProduct lam b) -
          (dotProduct lamOpt (C *ᵥ lamOpt) - 2 * dotProduct lamOpt b) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hClam, h_cross]
    ring
  rw [variance_mmscvControlVar lam hHF hLF, variance_mmscvControlVar lamOpt hHF hLF, h_quad]
  ring

/-- Global optimality and uniqueness of $\tilde{\Lambda} = C^{-1} b$ (Lemma 3.3,
`ex_article.tex`, eq. `sLambda`): when $C$ is nonsingular, $\tilde{\Lambda}$ minimizes
$\mathrm{Var}(f^\Lambda)$ over all $\Lambda \in \mathbb{R}^I$, with equality iff
$\Lambda = \tilde{\Lambda}$. -/
theorem mmscvOptimalLambdaVec_minimizes_variance {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0) (lam : Fin I → ℝ) :
    variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ ≤
        variance (mmscvControlVar lam fHF fLF μ) μ ∧
      (variance (mmscvControlVar lam fHF fLF μ) μ =
          variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ ↔
        lam = mmscvOptimalLambdaVec fHF fLF μ) := by
  have hPosDef : (mmscvCovMatrix fLF μ).PosDef :=
    mmscvCovMatrix_posDef_of_det_ne_zero hLF hdet
  have h_id := variance_mmscvControlVar_eq_optimal_add_quad hHF hLF hdet lam
  refine ⟨?_, ?_⟩
  · rw [h_id, dotProduct_mmscvCovMatrix_mulVec hLF]
    linarith [variance_nonneg (∑ i : Fin I, (lam - mmscvOptimalLambdaVec fHF fLF μ) i • fLF i) μ]
  · rw [h_id]
    constructor
    · intro heq
      have h_zero :
          dotProduct (lam - mmscvOptimalLambdaVec fHF fLF μ)
            (mmscvCovMatrix fLF μ *ᵥ (lam - mmscvOptimalLambdaVec fHF fLF μ)) = 0 := by
        linarith
      by_contra hne
      have hdiff_ne : lam - mmscvOptimalLambdaVec fHF fLF μ ≠ 0 := sub_ne_zero.mpr hne
      have h_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPosDef).2 hdiff_ne
      simp only [star_trivial] at h_pos
      linarith
    · intro hlam
      rw [hlam, sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- Minimal variance formula (Lemma 3.3, `ex_article.tex`, eq. `varfLt`):
$\mathrm{Var}(f^{\tilde{\Lambda}}) = \mathrm{Var}(f^{\mathrm{HF}}) -
b^\top (C^{-1})^\top b$. -/
theorem variance_mmscvControlVar_optimal {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0) :
    variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ =
      variance fHF μ -
        dotProduct (mmscvCovVector fHF fLF μ)
          ((mmscvCovMatrix fLF μ)⁻¹ᵀ *ᵥ mmscvCovVector fHF fLF μ) := by
  have hSymm : (mmscvCovMatrix fLF μ).IsSymm := mmscvCovMatrix_isSymm fLF μ
  have hInvSymm : (mmscvCovMatrix fLF μ)⁻¹ᵀ = (mmscvCovMatrix fLF μ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  rw [variance_mmscvControlVar _ hHF hLF,
    mmscvCovMatrix_mulVec_optimalLambdaVec hdet,
    mmscvOptimalLambdaVec_def, hInvSymm, dotProduct_comm]
  ring

/-- Fractional form of eq. `varfLt` (`ex_article.tex`, line 399) when
$\mathrm{Var}(f^{\mathrm{HF}}) \neq 0$. -/
theorem variance_mmscvControlVar_optimal_div {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0)
    (hVarHF : variance fHF μ ≠ 0) :
    variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ =
      (1 - dotProduct (mmscvCovVector fHF fLF μ)
        ((mmscvCovMatrix fLF μ)⁻¹ᵀ *ᵥ mmscvCovVector fHF fLF μ) / variance fHF μ) *
        variance fHF μ := by
  rw [variance_mmscvControlVar_optimal hHF hLF hdet]
  field_simp [hVarHF]

/-- Zero variance when $f^{\mathrm{HF}} - \mathbb{E}[f^{\mathrm{HF}}]$ lies in the span of
$F_i = f^{\mathrm{LF}_i} - \mathbb{E}[f^{\mathrm{LF}_i}]$ (`ex_article.tex`, line 457). -/
theorem variance_mmscvControlVar_zero_of_mem_span {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (c : Fin I → ℝ)
    (hspan : ∀ᵐ ω ∂μ, fHF ω - ∫ ω', fHF ω' ∂μ =
      ∑ i : Fin I, c i * (fLF i ω - ∫ ω', fLF i ω' ∂μ)) :
    variance (mmscvControlVar c fHF fLF μ) μ = 0 := by
  have h_ae : mmscvControlVar c fHF fLF μ =ᵐ[μ] fun ω ↦ (0 : Ω → ℝ) ω + ∫ ω', fHF ω' ∂μ := by
    filter_upwards [hspan] with ω hω
    simp only [mmscvControlVar_apply, Pi.zero_apply, zero_add]
    linarith
  rw [variance_congr h_ae, variance_add_const aestronglyMeasurable_zero, variance_zero]

/-- Optimal variance vanishes when $f^{\mathrm{HF}} - \mathbb{E}[f^{\mathrm{HF}}]$ lies in the
span of the centered control variates (`ex_article.tex`, line 457). -/
theorem variance_mmscvControlVar_optimal_zero_of_mem_span {I : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fHF : Ω → ℝ} {fLF : Fin I → Ω → ℝ}
    (hHF : MemLp fHF 2 μ) (hLF : ∀ i, MemLp (fLF i) 2 μ)
    (hdet : (mmscvCovMatrix fLF μ).det ≠ 0)
    (c : Fin I → ℝ)
    (hspan : ∀ᵐ ω ∂μ, fHF ω - ∫ ω', fHF ω' ∂μ =
      ∑ i : Fin I, c i * (fLF i ω - ∫ ω', fLF i ω' ∂μ)) :
    variance (mmscvControlVar (mmscvOptimalLambdaVec fHF fLF μ) fHF fLF μ) μ = 0 := by
  have hle := (mmscvOptimalLambdaVec_minimizes_variance hHF hLF hdet c).1
  rw [variance_mmscvControlVar_zero_of_mem_span c hspan] at hle
  exact le_antisymm hle (variance_nonneg _ _)

end LemmaThreeThree

end Papers.arxiv_2506_10636
