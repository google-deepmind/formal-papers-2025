module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments",
   arXiv:2501.10974 (v3), https://arxiv.org/abs/2501.10974v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ChangePoint
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Sequential Change Detection in Piecewise Stationary Bandits

This module defines the finite-horizon quickest change detection (QCD) problem, latency criterion,
background TVT-CuSum and Shiryaev–Roberts recursions, and the Generalized Likelihood Ratio (GLR)
and Generalized Shiryaev–Roberts (GSR) change detectors with unknown post-change or unknown pre-
and post-change distributions from Yu-Han Huang and Venugopal V. Veeravalli,
*Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments*
(`arXiv:2501.10974v3`).

## Main declarations

- `Papers.arxiv_2501_10974.gaussianVariance`, `Papers.arxiv_2501_10974.gaussianKL`,
  `Papers.arxiv_2501_10974.empMean`, `Papers.arxiv_2501_10974.changeGap`: Gaussian variance
  parameter, Gaussian KL divergence, block empirical mean, and mean change gap.
- `Papers.arxiv_2501_10974.IsPreChangeSeq`, `Papers.arxiv_2501_10974.IsChangePointSeq`:
  pre-change and single-change-point independent sub-Gaussian observation models.
- `Papers.arxiv_2501_10974.thresholdStoppingTime`, `Papers.arxiv_2501_10974.qcdLatency`,
  `Papers.arxiv_2501_10974.IsFeasibleQCD`, `Papers.arxiv_2501_10974.HasLogarithmicLatency`,
  `Papers.arxiv_2501_10974.HasLogarithmicLatencyOfLe`: threshold alarm times, high-probability
  latency, QCD feasibility, and logarithmic latency growth.
- `Papers.arxiv_2501_10974.cusumStat`, `Papers.arxiv_2501_10974.tvtCusumThreshold`,
  `Papers.arxiv_2501_10974.tvtCusumStoppingTime`, `Papers.arxiv_2501_10974.srStat`: background
  CuSum and Shiryaev–Roberts statistics and TVT-CuSum stopping time.
- `Papers.arxiv_2501_10974.glrUnknownPostStat`, `Papers.arxiv_2501_10974.betaGLRUnknownPost`,
  `Papers.arxiv_2501_10974.glrUnknownPostStoppingTime`,
  `Papers.arxiv_2501_10974.gsrUnknownPostStat`, `Papers.arxiv_2501_10974.betaGSRUnknownPost`,
  `Papers.arxiv_2501_10974.gsrUnknownPostStoppingTime`,
  `Papers.arxiv_2501_10974.delayBoundUnknownPost`: GLR and GSR change detectors and latency
  bounds for known pre-change and unknown post-change distributions.
- `Papers.arxiv_2501_10974.glrUnknownPrePostStat`,
  `Papers.arxiv_2501_10974.betaGLRUnknownPrePost`,
  `Papers.arxiv_2501_10974.glrUnknownPrePostStoppingTime`,
  `Papers.arxiv_2501_10974.gsrUnknownPrePostStat`,
  `Papers.arxiv_2501_10974.betaGSRUnknownPrePost`,
  `Papers.arxiv_2501_10974.gsrUnknownPrePostStoppingTime`,
  `Papers.arxiv_2501_10974.delayBoundUnknownPrePost`,
  `Papers.arxiv_2501_10974.windowBoundUnknownPrePost`: GLR and GSR change detectors, latency
  bounds, and pre-change window sizes when both pre- and post-change distributions are unknown.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`):

- Section 2: `\eqref{eq:sample_distr}` (`IsPreChangeSeq`,
  `IsChangePointSeq`), `changeGap`, `\eqref{eq:latency}` (`qcdLatency`), `\eqref{eq:QCD}`
  (`IsFeasibleQCD`), Property 1 (`\label{proper:good_CD}`, `HasLogarithmicLatency`).
- Section 3: `\eqref{eq:CuSum_statistic}`–`\eqref{eq:threshold}`
  (`cusumStat`, `tvtCusumThreshold`, `tvtCusumStoppingTime`),
  `\eqref{eq:SR_statistic}`–`\eqref{eq:SR_recursion}` (`srStat`),
  `\eqref{eq:GLR_statistics-unknown-post}`–`\eqref{def:GSR-unknown-post-thres}`
  (`glrUnknownPostStat`, `betaGLRUnknownPost`, `glrUnknownPostStoppingTime`,
  `gsrUnknownPostStat`, `betaGSRUnknownPost`, `gsrUnknownPostStoppingTime`),
  `\eqref{eq:latency-unknown-post}` (`delayBoundUnknownPost`).
- Section 4:
  `\eqref{eq:GLR_statistics_pre-post-unknown}`–`\eqref{def:GSR-unknown-pre-post-thres}`
  (`glrUnknownPrePostStat`, `betaGLRUnknownPrePost`, `glrUnknownPrePostStoppingTime`,
  `gsrUnknownPrePostStat`, `betaGSRUnknownPrePost`, `gsrUnknownPrePostStoppingTime`),
  `\eqref{eq:d}` (`delayBoundUnknownPrePost`), Corollary 1 (`\label{cor:m.d}`,
  `windowBoundUnknownPrePost`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### Gaussian parameters, KL divergence, and empirical means -/

section GaussianAndEmpirical

/-- Nonnegative Gaussian variance parameter `σ ^ 2 : ℝ≥0` for scale `σ : ℝ`. -/
def gaussianVariance (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional expansion of `gaussianVariance`. -/
lemma gaussianVariance_def (σ : ℝ) : gaussianVariance σ = ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- Coercion of `gaussianVariance σ` to `ℝ` equals `σ ^ 2`. -/
@[simp, grind =]
lemma coe_gaussianVariance (σ : ℝ) : (gaussianVariance σ : ℝ) = σ ^ 2 := by rfl

/-- When `0 < σ`, `gaussianVariance σ` is nonzero. -/
lemma gaussianVariance_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussianVariance σ ≠ 0 := by
  intro h
  have h0 : (gaussianVariance σ : ℝ) = 0 := congrArg Subtype.val h
  simp only [coe_gaussianVariance, sq_eq_zero_iff] at h0
  exact hσ.ne' h0

/-- Kullback–Leibler divergence `(x - y) ^ 2 / (2 * σ ^ 2)` between two univariate Gaussian
distributions with means `x`, `y` and common variance `σ ^ 2`. -/
noncomputable def gaussianKL (σ x y : ℝ) : ℝ := (x - y) ^ 2 / (2 * σ ^ 2)

/-- Definitional expansion of `gaussianKL`. -/
lemma gaussianKL_def (σ x y : ℝ) : gaussianKL σ x y = (x - y) ^ 2 / (2 * σ ^ 2) := by rfl

/-- Diagonal vanishing of `gaussianKL`. -/
@[simp, grind =]
lemma gaussianKL_self (σ x : ℝ) : gaussianKL σ x x = 0 := by
  simp [gaussianKL]

/-- Symmetry of `gaussianKL` in its mean arguments. -/
lemma gaussianKL_symm (σ x y : ℝ) : gaussianKL σ x y = gaussianKL σ y x := by
  simp only [gaussianKL, sub_sq]
  ring

/-- Nonnegativity of `gaussianKL`. -/
lemma gaussianKL_nonneg (σ x y : ℝ) : 0 ≤ gaussianKL σ x y := by
  rw [gaussianKL_def]
  positivity

/-- Vanishing characterization of `gaussianKL` when `0 < σ`. -/
lemma gaussianKL_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    gaussianKL σ x y = 0 ↔ x = y := by
  rw [gaussianKL_def, div_eq_zero_iff]
  have hden : 2 * σ ^ 2 ≠ 0 := by positivity
  simp [hden, sub_eq_zero]

/-- Absolute mean difference bound implied by `c * gaussianKL σ x y ≤ b`. -/
lemma abs_sub_le_of_mul_gaussianKL_le {σ c b : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    {x y : ℝ} (h : c * gaussianKL σ x y ≤ b) :
    |x - y| ≤ Real.sqrt (2 * σ ^ 2 / c * b) := by
  have hsq : (x - y) ^ 2 ≤ 2 * σ ^ 2 / c * b := by
    rw [gaussianKL_def] at h
    have h1 : c * (x - y) ^ 2 ≤ b * (2 * σ ^ 2) := (div_le_iff₀ (by positivity)).mp
      (by simpa [mul_div_assoc] using h)
    calc (x - y) ^ 2 = (c * (x - y) ^ 2) / c := by field_simp
      _ ≤ (b * (2 * σ ^ 2)) / c := div_le_div_of_nonneg_right h1 hc.le
      _ = 2 * σ ^ 2 / c * b := by ring
  calc |x - y| = Real.sqrt ((x - y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (2 * σ ^ 2 / c * b) := Real.sqrt_le_sqrt hsq

/-- Block empirical mean `(∑ i ∈ Finset.Icc k n, X i ω) / (n - k + 1 : ℕ)` for `k ≤ n`. -/
noncomputable def empMean {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc k n, X i ω) / ((n - k + 1 : ℕ) : ℝ)

/-- Definitional expansion of `empMean`. -/
lemma empMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    empMean X k n ω = (∑ i ∈ Finset.Icc k n, X i ω) / ((n - k + 1 : ℕ) : ℝ) := by rfl

/-- Single-observation empirical mean equals `X k ω`. -/
@[simp, grind =]
lemma empMean_self {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    empMean X k k ω = X k ω := by
  simp [empMean]

/-- Decomposition of the prefix empirical mean `empMean X 1 n ω` into `empMean X 1 k ω` and
`empMean X (k + 1) n ω` for `1 ≤ k` and `k ≤ n`. -/
lemma mul_empMean_add_mul_empMean {Ω : Type*} (X : ℕ → Ω → ℝ) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    (k : ℝ) * empMean X 1 k ω + ((n - k : ℕ) : ℝ) * empMean X (k + 1) n ω =
      (n : ℝ) * empMean X 1 n ω := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by congr 1; omega
  have h2 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by congr 1; omega
  have hsum : ∑ i ∈ Finset.Icc 1 k, X i ω + ∑ i ∈ Finset.Icc (k + 1) n, X i ω =
      ∑ i ∈ Finset.Icc 1 n, X i ω := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2
      omega
  rw [empMean_def, empMean_def, empMean_def, h1, h2, mul_div_cancel₀ _ hk0,
    mul_div_cancel₀ _ hn0]
  by_cases hkn' : k = n
  · subst hkn'
    simp
  · have h3 : ((n - (k + 1) + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) := by congr 1; omega
    have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h3, mul_div_cancel₀ _ hnk0, hsum]

/-- Change gap `Δ = |μ₀ - μ₁|` between pre-change mean `μ₀` and post-change mean `μ₁`. -/
def changeGap (μ₀ μ₁ : ℝ) : ℝ := |μ₀ - μ₁|

/-- Definitional expansion of `changeGap`. -/
lemma changeGap_def (μ₀ μ₁ : ℝ) : changeGap μ₀ μ₁ = |μ₀ - μ₁| := by rfl

/-- Positivity of `changeGap μ₀ μ₁` when `μ₀ ≠ μ₁`. -/
lemma changeGap_pos {μ₀ μ₁ : ℝ} (hne : μ₀ ≠ μ₁) : 0 < changeGap μ₀ μ₁ :=
  abs_pos.mpr (sub_ne_zero.mpr hne)

end GaussianAndEmpirical

/-! ### Change-point observation models and QCD problem definitions -/

section ProblemFormulation

/-- Pre-change (no-change) model `ℙ_∞`: `(X_n)_{n ≥ 1}` are mutually independent, measurable,
`σ ^ 2`-sub-Gaussian random variables with common mean `μ₀` on probability space `(Ω, P)`. -/
def IsPreChangeSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (μ₀ σ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < σ ∧ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
    ∀ n ≥ 1, HasSubgaussianMGF (fun ω ↦ X n ω - μ₀) (gaussianVariance σ) P

/-- Characterization of `IsPreChangeSeq`. -/
lemma isPreChangeSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {μ₀ σ : ℝ} :
    IsPreChangeSeq P X μ₀ σ ↔
      IsProbabilityMeasure P ∧ 0 < σ ∧ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
        ∀ n ≥ 1, HasSubgaussianMGF (fun ω ↦ X n ω - μ₀) (gaussianVariance σ) P :=
  Iff.rfl

/-- Change-point model `ℙ_ν`: `(X_n)_{n ≥ 1}` are mutually independent, measurable,
`σ ^ 2`-sub-Gaussian random variables with mean `μ₀` for `1 ≤ n < ν` and mean `μ₁` for `n ≥ ν`. -/
def IsChangePointSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (ν : ℕ) (μ₀ μ₁ σ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < σ ∧ 1 ≤ ν ∧ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
    (∀ n, 1 ≤ n → n < ν → HasSubgaussianMGF (fun ω ↦ X n ω - μ₀) (gaussianVariance σ) P) ∧
    (∀ n, ν ≤ n → HasSubgaussianMGF (fun ω ↦ X n ω - μ₁) (gaussianVariance σ) P)

/-- Characterization of `IsChangePointSeq`. -/
lemma isChangePointSeq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {ν : ℕ} {μ₀ μ₁ σ : ℝ} :
    IsChangePointSeq P X ν μ₀ μ₁ σ ↔
      IsProbabilityMeasure P ∧ 0 < σ ∧ 1 ≤ ν ∧ (∀ n, Measurable (X n)) ∧ iIndepFun X P ∧
        (∀ n, 1 ≤ n → n < ν → HasSubgaussianMGF (fun ω ↦ X n ω - μ₀) (gaussianVariance σ) P) ∧
        (∀ n, ν ≤ n → HasSubgaussianMGF (fun ω ↦ X n ω - μ₁) (gaussianVariance σ) P) :=
  Iff.rfl

/-- First hitting time `inf {n ∈ ℕ | 1 ≤ n ∧ β n ≤ S n ω}` in `WithTop ℕ`. -/
noncomputable def thresholdStoppingTime {Ω : Type*} (S : ℕ → Ω → ℝ) (β : ℕ → ℝ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ β n ≤ S n ω})

/-- Definitional expansion of `thresholdStoppingTime`. -/
lemma thresholdStoppingTime_def {Ω : Type*} (S : ℕ → Ω → ℝ) (β : ℕ → ℝ) (ω : Ω) :
    thresholdStoppingTime S β ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | 1 ≤ n ∧ β n ≤ S n ω}) := by
  rfl

/-- `thresholdStoppingTime S β ω ≤ (T : WithTop ℕ)` iff `β n ≤ S n ω` for some `n ∈ Icc 1 T`. -/
lemma thresholdStoppingTime_le_nat_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {β : ℕ → ℝ} {T : ℕ}
    {ω : Ω} :
    thresholdStoppingTime S β ω ≤ (T : WithTop ℕ) ↔ ∃ n ∈ Finset.Icc 1 T, β n ≤ S n ω := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hβ⟩ ↦ ?_⟩
  · by_contra! hall
    have hgt : ((T + 1 : ℕ) : WithTop ℕ) ≤ thresholdStoppingTime S β ω := by
      refine le_sInf ?_
      rintro _ ⟨m, ⟨hm1, hmβ⟩, rfl⟩
      have hmT : T < m := by
        by_contra! hmT
        exact not_lt_of_ge hmβ (hall m (Finset.mem_Icc.mpr ⟨hm1, hmT⟩))
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hmT)
    exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self T))) (hgt.trans h)
  · rw [Finset.mem_Icc] at hn
    refine (sInf_le ?_).trans (WithTop.coe_le_coe.mpr hn.2)
    exact ⟨n, ⟨hn.1, hβ⟩, rfl⟩

/-- `((K : ℕ) : WithTop ℕ) ≤ thresholdStoppingTime S β ω` iff `S n ω < β n` for all
`n ∈ Icc 1 (K - 1)`. -/
lemma nat_le_thresholdStoppingTime_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {β : ℕ → ℝ} {K : ℕ}
    {ω : Ω} :
    ((K : ℕ) : WithTop ℕ) ≤ thresholdStoppingTime S β ω ↔
      ∀ n ∈ Finset.Icc 1 (K - 1), S n ω < β n := by
  have hcast : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m := by
    intro m; induction m with | zero => rfl | succ m ih => rw [Nat.cast_succ, ih]; rfl
  by_cases hK : K = 0
  · subst hK
    simp
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    rw [← not_lt]
    have hlt_iff : thresholdStoppingTime S β ω < (K : WithTop ℕ) ↔
        thresholdStoppingTime S β ω ≤ ((K - 1 : ℕ) : WithTop ℕ) := by
      rw [hcast K, hcast (K - 1)]
      cases hτ : thresholdStoppingTime S β ω with
      | top =>
        exact ⟨fun h ↦ False.elim ((not_lt_of_ge (le_top : WithTop.some K ≤ ⊤)) h),
          fun h ↦ False.elim ((not_le_of_gt (WithTop.coe_lt_top (K - 1))) h)⟩
      | coe m =>
        simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
        omega
    rw [hlt_iff, thresholdStoppingTime_le_nat_iff]
    push Not
    rfl

/-- Antitonicity of `thresholdStoppingTime` in the statistic `S`. -/
lemma thresholdStoppingTime_anti_stat {Ω : Type*} {S₁ S₂ : ℕ → Ω → ℝ} {β : ℕ → ℝ}
    (hS : ∀ n ≥ 1, ∀ ω, S₁ n ω ≤ S₂ n ω) (ω : Ω) :
    thresholdStoppingTime S₂ β ω ≤ thresholdStoppingTime S₁ β ω := by
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn1, hnβ⟩, rfl⟩
  exact sInf_le ⟨n, ⟨hn1, hnβ.trans (hS n hn1 ω)⟩, rfl⟩

/-- High-probability latency `d`: smallest `n ∈ {1, ..., T}` such that
`(Pν ν).real {ω | ν + n ≤ τ ω} ≤ δD` for all `ν ∈ {m + 1, ..., T - n}`. -/
noncomputable def qcdLatency {Ω : Type*} [MeasurableSpace Ω] (Pν : ℕ → Measure Ω)
    (m T : ℕ) (δD : ℝ) (τ : Ω → WithTop ℕ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | n ∈ Finset.Icc 1 T ∧
      ∀ ν ∈ Finset.Icc (m + 1) (T - n),
        (Pν ν).real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD})

/-- Definitional expansion of `qcdLatency`. -/
lemma qcdLatency_def {Ω : Type*} [MeasurableSpace Ω] (Pν : ℕ → Measure Ω)
    (m T : ℕ) (δD : ℝ) (τ : Ω → WithTop ℕ) :
    qcdLatency Pν m T δD τ =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | n ∈ Finset.Icc 1 T ∧
          ∀ ν ∈ Finset.Icc (m + 1) (T - n),
            (Pν ν).real {ω | ((ν + n : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD}) := by
  rfl

/-- Any feasible delay `d ∈ {1, ..., T}` upper-bounds `qcdLatency`. -/
lemma qcdLatency_le_of_feasible {Ω : Type*} [MeasurableSpace Ω] {Pν : ℕ → Measure Ω}
    {m T d : ℕ} {δD : ℝ} {τ : Ω → WithTop ℕ} (hd : d ∈ Finset.Icc 1 T)
    (h : ∀ ν ∈ Finset.Icc (m + 1) (T - d),
      (Pν ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD) :
    qcdLatency Pν m T δD τ ≤ (d : WithTop ℕ) :=
  sInf_le ⟨d, ⟨hd, h⟩, rfl⟩

/-- For any horizon `T ≥ 1`, `qcdLatency Pν m T δD τ ≤ (T : WithTop ℕ)`. -/
lemma qcdLatency_le_horizon {Ω : Type*} [MeasurableSpace Ω] (Pν : ℕ → Measure Ω)
    (m : ℕ) {T : ℕ} (hT : 1 ≤ T) (δD : ℝ) (τ : Ω → WithTop ℕ) :
    qcdLatency Pν m T δD τ ≤ (T : WithTop ℕ) := by
  refine qcdLatency_le_of_feasible (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩) fun ν hν ↦ ?_
  rw [Finset.mem_Icc] at hν
  omega

/-- Any delay `d ≥ 1` satisfying the late-detection constraint on `Icc (m + 1) (T - d)`
upper-bounds `qcdLatency` for every horizon `T ≥ 1` (including when `T < d`). -/
lemma qcdLatency_le_of_feasible_any {Ω : Type*} [MeasurableSpace Ω] {Pν : ℕ → Measure Ω}
    {m T d : ℕ} {δD : ℝ} {τ : Ω → WithTop ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d)
    (h : ∀ ν ∈ Finset.Icc (m + 1) (T - d),
      (Pν ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD) :
    qcdLatency Pν m T δD τ ≤ (d : WithTop ℕ) := by
  by_cases hdT : d ≤ T
  · exact qcdLatency_le_of_feasible (Finset.mem_Icc.mpr ⟨hd, hdT⟩) h
  · exact (qcdLatency_le_horizon Pν m hT δD τ).trans
      (WithTop.coe_le_coe.mpr (le_of_not_ge hdT))

/-- Feasibility predicate for the finite-horizon QCD problem. -/
def IsFeasibleQCD {Ω : Type*} [MeasurableSpace Ω] (P0 : Measure Ω) (Pν : ℕ → Measure Ω)
    (m T : ℕ) (δF δD : ℝ) (d : ℕ) (τ : Ω → WithTop ℕ) : Prop :=
  P0.real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δF ∧
    ∀ ν ∈ Finset.Icc (m + 1) (T - d),
      (Pν ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD

/-- Characterization of `IsFeasibleQCD`. -/
lemma isFeasibleQCD_iff {Ω : Type*} [MeasurableSpace Ω] {P0 : Measure Ω} {Pν : ℕ → Measure Ω}
    {m T : ℕ} {δF δD : ℝ} {d : ℕ} {τ : Ω → WithTop ℕ} :
    IsFeasibleQCD P0 Pν m T δF δD d τ ↔
      P0.real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δF ∧
        ∀ ν ∈ Finset.Icc (m + 1) (T - d),
          (Pν ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δD :=
  Iff.rfl

/-- Logarithmic latency growth `d(T, δF, δD) = O(log T + log (1 / δF) + log (1 / δD))` for
`2 ≤ T` and `δF, δD ∈ (0, 1 / 2]`. -/
def HasLogarithmicLatency (d : ℕ → ℝ → ℝ → ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (T : ℕ) (δF δD : ℝ), 2 ≤ T → 0 < δF → δF ≤ 1 / 2 → 0 < δD → δD ≤ 1 / 2 →
    (d T δF δD : ℝ) ≤ C * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD))

/-- Characterization of `HasLogarithmicLatency`. -/
lemma hasLogarithmicLatency_iff {d : ℕ → ℝ → ℝ → ℕ} {C : ℝ} :
    HasLogarithmicLatency d C ↔
      0 < C ∧ ∀ (T : ℕ) (δF δD : ℝ), 2 ≤ T → 0 < δF → δF ≤ 1 / 2 → 0 < δD → δD ≤ 1 / 2 →
        (d T δF δD : ℝ) ≤ C * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) :=
  Iff.rfl

/-- Logarithmic latency growth `d(T, δF, δD) = O(log T + log (1 / δF) + log (1 / δD))` in the
regime `0 < δF ≤ δD ≤ 1 / 2` and `2 ≤ T`. -/
def HasLogarithmicLatencyOfLe (d : ℕ → ℝ → ℝ → ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (T : ℕ) (δF δD : ℝ), 2 ≤ T → 0 < δF → δF ≤ δD → δD ≤ 1 / 2 →
    (d T δF δD : ℝ) ≤ C * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD))

/-- Characterization of `HasLogarithmicLatencyOfLe`. -/
lemma hasLogarithmicLatencyOfLe_iff {d : ℕ → ℝ → ℝ → ℕ} {C : ℝ} :
    HasLogarithmicLatencyOfLe d C ↔
      0 < C ∧ ∀ (T : ℕ) (δF δD : ℝ), 2 ≤ T → 0 < δF → δF ≤ δD → δD ≤ 1 / 2 →
        (d T δF δD : ℝ) ≤ C * (Real.log T + Real.log (1 / δF) + Real.log (1 / δD)) :=
  Iff.rfl

end ProblemFormulation

/-! ### Background TVT-CuSum and Shiryaev–Roberts recursions -/

section BackgroundCuSumSR

/-- Recursive Cumulative Sum (CuSum) statistic with `C_0 = 0` and
`C_n = max C_{n-1} 0 + llr n ω`. -/
def cusumStat {Ω : Type*} (llr : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => max (cusumStat llr n ω) 0 + llr (n + 1) ω

/-- At time `0`, `cusumStat llr 0 ω = 0`. -/
@[simp, grind =]
lemma cusumStat_zero {Ω : Type*} (llr : ℕ → Ω → ℝ) (ω : Ω) : cusumStat llr 0 ω = 0 := by rfl

/-- Recursion step `C_{n+1} = max C_n 0 + llr (n + 1)` for `cusumStat`. -/
@[simp, grind =]
lemma cusumStat_succ {Ω : Type*} (llr : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    cusumStat llr (n + 1) ω = max (cusumStat llr n ω) 0 + llr (n + 1) ω := by rfl

/-- Time-varying TVT-CuSum threshold `β_0(n, δF, r) = log (ζ(r) * n ^ r / δF)`. -/
noncomputable def tvtCusumThreshold (n : ℕ) (δF r : ℝ) : ℝ :=
  Real.log ((riemannZeta (r : ℂ)).re * (n : ℝ) ^ r / δF)

/-- Definitional expansion of `tvtCusumThreshold`. -/
lemma tvtCusumThreshold_def (n : ℕ) (δF r : ℝ) :
    tvtCusumThreshold n δF r = Real.log ((riemannZeta (r : ℂ)).re * (n : ℝ) ^ r / δF) := by rfl

/-- Stopping time `τ_r` of the TVT-CuSum test. -/
noncomputable def tvtCusumStoppingTime {Ω : Type*} (llr : ℕ → Ω → ℝ) (δF r : ℝ) (ω : Ω) :
    WithTop ℕ :=
  thresholdStoppingTime (cusumStat llr) (fun n ↦ tvtCusumThreshold n δF r) ω

/-- Definitional expansion of `tvtCusumStoppingTime`. -/
lemma tvtCusumStoppingTime_def {Ω : Type*} (llr : ℕ → Ω → ℝ) (δF r : ℝ) (ω : Ω) :
    tvtCusumStoppingTime llr δF r ω =
      thresholdStoppingTime (cusumStat llr) (fun n ↦ tvtCusumThreshold n δF r) ω := by
  rfl

/-- Recursive Shiryaev–Roberts (SR) statistic with `S_0 = 0` and
`S_n = (S_{n-1} + 1) * lr n ω`, realized as the zero-head-start `shiryaevRobertsProcess` of the
1-indexed likelihood-ratio sequence `k ↦ lr (k + 1)`. -/
noncomputable def srStat {Ω : Type*} (lr : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  ProbabilityTheory.shiryaevRobertsProcess (fun k ↦ lr (k + 1)) 0

/-- Bridge identifying `srStat` with `shiryaevRobertsProcess` at head-start `0`. -/
lemma srStat_eq_shiryaevRobertsProcess {Ω : Type*} (lr : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    srStat lr n ω = ProbabilityTheory.shiryaevRobertsProcess (fun k ↦ lr (k + 1)) 0 n ω := by rfl

/-- At time `0`, `srStat lr 0 ω = 0`. -/
@[simp, grind =]
lemma srStat_zero {Ω : Type*} (lr : ℕ → Ω → ℝ) (ω : Ω) : srStat lr 0 ω = 0 :=
  ProbabilityTheory.shiryaevRobertsProcess_zero _ 0 ω

/-- Recursion step `S_{n+1} = (S_n + 1) * lr (n + 1)` for `srStat`. -/
@[simp, grind =]
lemma srStat_succ {Ω : Type*} (lr : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    srStat lr (n + 1) ω = (srStat lr n ω + 1) * lr (n + 1) ω := by
  rw [srStat_eq_shiryaevRobertsProcess, ProbabilityTheory.shiryaevRobertsProcess_succ,
    ← srStat_eq_shiryaevRobertsProcess, add_comm]

end BackgroundCuSumSR

/-! ### GLR and GSR detectors with unknown post-change distribution -/

section UnknownPostDefs

/-- Block Gaussian likelihood ratio `sup_{μ ∈ ℝ} ∏_{i=k}^n f_μ(X_i) / ∏_{i=k}^n f_{μ₀}(X_i)` for
Gaussian densities `f_μ` with mean `μ` and variance `σ ^ 2`. -/
noncomputable def blockGaussianLRUnknownPost {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ)
    (k n : ℕ) (ω : Ω) : ℝ :=
  (sSup (Set.range fun μ : ℝ ↦
      ∏ i ∈ Finset.Icc k n, gaussianPDFReal μ (gaussianVariance σ) (X i ω))) /
    (∏ i ∈ Finset.Icc k n, gaussianPDFReal μ₀ (gaussianVariance σ) (X i ω))

/-- Definitional expansion of `blockGaussianLRUnknownPost`. -/
lemma blockGaussianLRUnknownPost_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ)
    (k n : ℕ) (ω : Ω) :
    blockGaussianLRUnknownPost X μ₀ σ k n ω =
      (sSup (Set.range fun μ : ℝ ↦
          ∏ i ∈ Finset.Icc k n, gaussianPDFReal μ (gaussianVariance σ) (X i ω))) /
        (∏ i ∈ Finset.Icc k n, gaussianPDFReal μ₀ (gaussianVariance σ) (X i ω)) := by
  rfl

/-- GLR statistic `G_n` with known pre-change mean `μ₀` and unknown post-change distribution. -/
noncomputable def glrUnknownPostStat {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
      fun k ↦ Real.log (blockGaussianLRUnknownPost X μ₀ σ k n ω)
  else 0

/-- Definitional expansion of `glrUnknownPostStat` for `1 ≤ n`. -/
lemma glrUnknownPostStat_of_one_le {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    glrUnknownPostStat X μ₀ σ n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        fun k ↦ Real.log (blockGaussianLRUnknownPost X μ₀ σ k n ω) := by
  simp [glrUnknownPostStat, hn]

/-- At `n = 0`, `glrUnknownPostStat X μ₀ σ 0 ω = 0`. -/
@[simp, grind =]
lemma glrUnknownPostStat_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ) (ω : Ω) :
    glrUnknownPostStat X μ₀ σ 0 ω = 0 := by
  simp [glrUnknownPostStat]

/-- Threshold `β_GLR(n, δF)` for the unknown post-change GLR test. -/
noncomputable def betaGLRUnknownPost (n : ℕ) (δF : ℝ) : ℝ :=
  3 * Real.log (1 + Real.log n) + (5 / 4 : ℝ) * Real.log (3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) +
    (11 / 2 : ℝ)

/-- Definitional expansion of `betaGLRUnknownPost`. -/
lemma betaGLRUnknownPost_def (n : ℕ) (δF : ℝ) :
    betaGLRUnknownPost n δF =
      3 * Real.log (1 + Real.log n) + (5 / 4 : ℝ) * Real.log (3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) +
        (11 / 2 : ℝ) := by
  rfl

/-- Stopping time `τ_GLR` of the unknown post-change GLR test. -/
noncomputable def glrUnknownPostStoppingTime {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ δF : ℝ)
    (ω : Ω) : WithTop ℕ :=
  thresholdStoppingTime (glrUnknownPostStat X μ₀ σ) (fun n ↦ betaGLRUnknownPost n δF) ω

/-- Definitional expansion of `glrUnknownPostStoppingTime`. -/
lemma glrUnknownPostStoppingTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ δF : ℝ) (ω : Ω) :
    glrUnknownPostStoppingTime X μ₀ σ δF ω =
      thresholdStoppingTime (glrUnknownPostStat X μ₀ σ) (fun n ↦ betaGLRUnknownPost n δF) ω := by
  rfl

/-- GSR statistic `W_n` with known pre-change mean `μ₀` and unknown post-change distribution. -/
noncomputable def gsrUnknownPostStat {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPost X μ₀ σ k n ω

/-- Definitional expansion of `gsrUnknownPostStat`. -/
lemma gsrUnknownPostStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ : ℝ) (n : ℕ) (ω : Ω) :
    gsrUnknownPostStat X μ₀ σ n ω =
      ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPost X μ₀ σ k n ω := by
  rfl

/-- Threshold `β_GSR(n, δF) = β_GLR(n, δF) + log n` for the unknown post-change GSR test. -/
noncomputable def betaGSRUnknownPost (n : ℕ) (δF : ℝ) : ℝ :=
  betaGLRUnknownPost n δF + Real.log n

/-- Definitional expansion of `betaGSRUnknownPost`. -/
lemma betaGSRUnknownPost_def (n : ℕ) (δF : ℝ) :
    betaGSRUnknownPost n δF = betaGLRUnknownPost n δF + Real.log n := by
  rfl

/-- Stopping time `τ_GSR` of the unknown post-change GSR test. -/
noncomputable def gsrUnknownPostStoppingTime {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ δF : ℝ)
    (ω : Ω) : WithTop ℕ :=
  thresholdStoppingTime (fun n ω' ↦ Real.log (gsrUnknownPostStat X μ₀ σ n ω'))
    (fun n ↦ betaGSRUnknownPost n δF) ω

/-- Definitional expansion of `gsrUnknownPostStoppingTime`. -/
lemma gsrUnknownPostStoppingTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ σ δF : ℝ) (ω : Ω) :
    gsrUnknownPostStoppingTime X μ₀ σ δF ω =
      thresholdStoppingTime (fun n ω' ↦ Real.log (gsrUnknownPostStat X μ₀ σ n ω'))
        (fun n ↦ betaGSRUnknownPost n δF) ω := by
  rfl

/-- Latency upper bound `⌈(2 σ ^ 2 / Δ ^ 2) * (√(β(T, δF)) + √(log (2 / δD))) ^ 2⌉` for the
unknown post-change GLR and GSR tests. -/
noncomputable def delayBoundUnknownPost (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (T : ℕ) (δF δD : ℝ) : ℕ :=
  Nat.ceil ((2 * σ ^ 2 / Δ ^ 2) * (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2)

/-- Definitional expansion of `delayBoundUnknownPost`. -/
lemma delayBoundUnknownPost_def (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (T : ℕ) (δF δD : ℝ) :
    delayBoundUnknownPost σ Δ β T δF δD =
      Nat.ceil ((2 * σ ^ 2 / Δ ^ 2) *
        (Real.sqrt (β T δF) + Real.sqrt (Real.log (2 / δD))) ^ 2) := by
  rfl

end UnknownPostDefs

/-! ### GLR and GSR detectors with unknown pre- and post-change distributions -/

section UnknownPrePostDefs

/-- Two-regime Gaussian likelihood ratio at split `k` over `{1, ..., n}` with unknown pre- and
post-change means. -/
noncomputable def blockGaussianLRUnknownPrePost {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ)
    (k n : ℕ) (ω : Ω) : ℝ :=
  ((sSup (Set.range fun μ₀' : ℝ ↦
      ∏ i ∈ Finset.Icc 1 k, gaussianPDFReal μ₀' (gaussianVariance σ) (X i ω))) *
    (sSup (Set.range fun μ₁' : ℝ ↦
      ∏ i ∈ Finset.Icc (k + 1) n, gaussianPDFReal μ₁' (gaussianVariance σ) (X i ω)))) /
    (sSup (Set.range fun μ : ℝ ↦
      ∏ i ∈ Finset.Icc 1 n, gaussianPDFReal μ (gaussianVariance σ) (X i ω)))

/-- Definitional expansion of `blockGaussianLRUnknownPrePost`. -/
lemma blockGaussianLRUnknownPrePost_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ)
    (k n : ℕ) (ω : Ω) :
    blockGaussianLRUnknownPrePost X σ k n ω =
      ((sSup (Set.range fun μ₀' : ℝ ↦
          ∏ i ∈ Finset.Icc 1 k, gaussianPDFReal μ₀' (gaussianVariance σ) (X i ω))) *
        (sSup (Set.range fun μ₁' : ℝ ↦
          ∏ i ∈ Finset.Icc (k + 1) n, gaussianPDFReal μ₁' (gaussianVariance σ) (X i ω)))) /
        (sSup (Set.range fun μ : ℝ ↦
          ∏ i ∈ Finset.Icc 1 n, gaussianPDFReal μ (gaussianVariance σ) (X i ω))) := by
  rfl

/-- GLR statistic `G̃_n` with unknown pre- and post-change distributions. -/
noncomputable def glrUnknownPrePostStat {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 1 ≤ n then
    (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
      fun k ↦ Real.log (blockGaussianLRUnknownPrePost X σ k n ω)
  else 0

/-- Definitional expansion of `glrUnknownPrePostStat` for `1 ≤ n`. -/
lemma glrUnknownPrePostStat_of_one_le {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    glrUnknownPrePostStat X σ n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        fun k ↦ Real.log (blockGaussianLRUnknownPrePost X σ k n ω) := by
  simp [glrUnknownPrePostStat, hn]

/-- At `n = 0`, `glrUnknownPrePostStat X σ 0 ω = 0`. -/
@[simp, grind =]
lemma glrUnknownPrePostStat_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) :
    glrUnknownPrePostStat X σ 0 ω = 0 := by
  simp [glrUnknownPrePostStat]

/-- Threshold `β̃_GLR(n, δF)` for the unknown pre- and post-change GLR test. -/
noncomputable def betaGLRUnknownPrePost (n : ℕ) (δF : ℝ) : ℝ :=
  6 * Real.log (1 + Real.log n) + (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) + 11

/-- Definitional expansion of `betaGLRUnknownPrePost`. -/
lemma betaGLRUnknownPrePost_def (n : ℕ) (δF : ℝ) :
    betaGLRUnknownPrePost n δF =
      6 * Real.log (1 + Real.log n) + (5 / 2 : ℝ) * Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) +
        11 := by
  rfl

/-- Stopping time `τ̃_GLR` of the unknown pre- and post-change GLR test. -/
noncomputable def glrUnknownPrePostStoppingTime {Ω : Type*} (X : ℕ → Ω → ℝ) (σ δF : ℝ)
    (ω : Ω) : WithTop ℕ :=
  thresholdStoppingTime (glrUnknownPrePostStat X σ) (fun n ↦ betaGLRUnknownPrePost n δF) ω

/-- Definitional expansion of `glrUnknownPrePostStoppingTime`. -/
lemma glrUnknownPrePostStoppingTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ δF : ℝ) (ω : Ω) :
    glrUnknownPrePostStoppingTime X σ δF ω =
      thresholdStoppingTime (glrUnknownPrePostStat X σ) (fun n ↦ betaGLRUnknownPrePost n δF) ω := by
  rfl

/-- GSR statistic `W̃_n` with unknown pre- and post-change distributions. -/
noncomputable def gsrUnknownPrePostStat {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPrePost X σ k n ω

/-- Definitional expansion of `gsrUnknownPrePostStat`. -/
lemma gsrUnknownPrePostStat_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) :
    gsrUnknownPrePostStat X σ n ω =
      ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPrePost X σ k n ω := by
  rfl

/-- Threshold `β̃_GSR(n, δF) = β̃_GLR(n, δF) + log n` for the unknown pre- and post-change
GSR test. -/
noncomputable def betaGSRUnknownPrePost (n : ℕ) (δF : ℝ) : ℝ :=
  betaGLRUnknownPrePost n δF + Real.log n

/-- Definitional expansion of `betaGSRUnknownPrePost`. -/
lemma betaGSRUnknownPrePost_def (n : ℕ) (δF : ℝ) :
    betaGSRUnknownPrePost n δF = betaGLRUnknownPrePost n δF + Real.log n := by
  rfl

/-- Stopping time `τ̃_GSR` of the unknown pre- and post-change GSR test. -/
noncomputable def gsrUnknownPrePostStoppingTime {Ω : Type*} (X : ℕ → Ω → ℝ) (σ δF : ℝ)
    (ω : Ω) : WithTop ℕ :=
  thresholdStoppingTime (fun n ω' ↦ Real.log (gsrUnknownPrePostStat X σ n ω'))
    (fun n ↦ betaGSRUnknownPrePost n δF) ω

/-- Definitional expansion of `gsrUnknownPrePostStoppingTime`. -/
lemma gsrUnknownPrePostStoppingTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (σ δF : ℝ) (ω : Ω) :
    gsrUnknownPrePostStoppingTime X σ δF ω =
      thresholdStoppingTime (fun n ω' ↦ Real.log (gsrUnknownPrePostStat X σ n ω'))
        (fun n ↦ betaGSRUnknownPrePost n δF) ω := by
  rfl

/-- Latency upper bound `d` for the unknown pre- and post-change GLR and GSR tests with pre-change
window length `m`. -/
noncomputable def delayBoundUnknownPrePost (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (m T : ℕ) (δF δD : ℝ) : ℕ :=
  Nat.ceil (max
    ((8 * σ ^ 2 * (m : ℝ) * β T δF) / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF))
    (δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) - (m : ℝ)))

/-- Definitional expansion of `delayBoundUnknownPrePost`. -/
lemma delayBoundUnknownPrePost_def (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (m T : ℕ) (δF δD : ℝ) :
    delayBoundUnknownPrePost σ Δ β m T δF δD =
      Nat.ceil (max
        ((8 * σ ^ 2 * (m : ℝ) * β T δF) / (Δ ^ 2 * (m : ℝ) - 8 * σ ^ 2 * β T δF))
        (δF ^ (2 / 3 : ℝ) / ((2 : ℝ) ^ (16 / 15 : ℝ) * δD ^ (4 / 15 : ℝ)) - (m : ℝ))) := by
  rfl

/-- Pre-change window length `⌈(16 σ ^ 2 / Δ ^ 2) * β(T, δF) + log (1 / δD)⌉` yielding
logarithmic latency growth when `δF ≤ δD`. -/
noncomputable def windowBoundUnknownPrePost (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (T : ℕ) (δF δD : ℝ) : ℕ :=
  Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T δF + Real.log (1 / δD))

/-- Definitional expansion of `windowBoundUnknownPrePost`. -/
lemma windowBoundUnknownPrePost_def (σ Δ : ℝ) (β : ℕ → ℝ → ℝ) (T : ℕ) (δF δD : ℝ) :
    windowBoundUnknownPrePost σ Δ β T δF δD =
      Nat.ceil ((16 * σ ^ 2 / Δ ^ 2) * β T δF + Real.log (1 / δD)) := by
  rfl

end UnknownPrePostDefs

/-! ### Threshold monotonicity, positivity, and logarithmic growth bounds -/

section ThresholdProperties

/-- For `1 ≤ n`, `0 ≤ Real.log (1 + Real.log n)`. -/
lemma log_one_add_log_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.log (1 + Real.log n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  exact Real.log_nonneg (by linarith)

/-- Monotonicity of `n ↦ Real.log (1 + Real.log n)` on `1 ≤ n`. -/
lemma log_one_add_log_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Real.log (1 + Real.log m) ≤ Real.log (1 + Real.log n) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  refine Real.log_le_log (by linarith) ?_
  linarith [Real.log_le_log (by linarith) hmn']

/-- Monotonicity of `betaGLRUnknownPost · δF` in `n ≥ 1` for `0 < δF`. -/
lemma betaGLRUnknownPost_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {δF : ℝ} (hδF : 0 < δF) :
    betaGLRUnknownPost m δF ≤ betaGLRUnknownPost n δF := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hpow : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hm_pos.le hmn' (by norm_num)
  have h1 := log_one_add_log_mono hm hmn
  have h2 : Real.log (3 * (m : ℝ) ^ (3 / 2 : ℝ) / δF) ≤
      Real.log (3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  unfold betaGLRUnknownPost
  linarith

/-- Monotonicity of `betaGSRUnknownPost · δF` in `n ≥ 1` for `0 < δF`. -/
lemma betaGSRUnknownPost_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {δF : ℝ} (hδF : 0 < δF) :
    betaGSRUnknownPost m δF ≤ betaGSRUnknownPost n δF := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  unfold betaGSRUnknownPost
  linarith [betaGLRUnknownPost_mono hm hmn hδF, Real.log_le_log hm_pos hmn']

/-- Monotonicity of `betaGLRUnknownPrePost · δF` in `n ≥ 1` for `0 < δF`. -/
lemma betaGLRUnknownPrePost_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {δF : ℝ} (hδF : 0 < δF) :
    betaGLRUnknownPrePost m δF ≤ betaGLRUnknownPrePost n δF := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hpow : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hm_pos.le hmn' (by norm_num)
  have h1 := log_one_add_log_mono hm hmn
  have h2 : Real.log (4 * (m : ℝ) ^ (3 / 2 : ℝ) / δF) ≤
      Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  unfold betaGLRUnknownPrePost
  linarith

/-- Monotonicity of `betaGSRUnknownPrePost · δF` in `n ≥ 1` for `0 < δF`. -/
lemma betaGSRUnknownPrePost_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {δF : ℝ} (hδF : 0 < δF) :
    betaGSRUnknownPrePost m δF ≤ betaGSRUnknownPrePost n δF := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  unfold betaGSRUnknownPrePost
  linarith [betaGLRUnknownPrePost_mono hm hmn hδF, Real.log_le_log hm_pos hmn']

/-- Strict positivity of `betaGLRUnknownPost n δF` for `1 ≤ n` and `δF ∈ (0, 1)`. -/
lemma betaGLRUnknownPost_pos {n : ℕ} (hn : 1 ≤ n) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF < 1) :
    0 < betaGLRUnknownPost n δF := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1 : 0 ≤ Real.log (1 + Real.log n) := log_one_add_log_nonneg hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have harg : (1 : ℝ) < 3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF := by
    rw [one_lt_div hδF0]
    linarith
  have h2 : 0 < Real.log (3 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := Real.log_pos harg
  unfold betaGLRUnknownPost
  linarith

/-- Strict positivity of `betaGSRUnknownPost n δF` for `1 ≤ n` and `δF ∈ (0, 1)`. -/
lemma betaGSRUnknownPost_pos {n : ℕ} (hn : 1 ≤ n) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF < 1) :
    0 < betaGSRUnknownPost n δF := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  unfold betaGSRUnknownPost
  linarith [betaGLRUnknownPost_pos hn hδF0 hδF1, Real.log_nonneg hn1]

/-- Strict positivity of `betaGLRUnknownPrePost n δF` for `1 ≤ n` and `δF ∈ (0, 1)`. -/
lemma betaGLRUnknownPrePost_pos {n : ℕ} (hn : 1 ≤ n) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF < 1) :
    0 < betaGLRUnknownPrePost n δF := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h1 : 0 ≤ Real.log (1 + Real.log n) := log_one_add_log_nonneg hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have harg : (1 : ℝ) < 4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF := by
    rw [one_lt_div hδF0]
    linarith
  have h2 : 0 < Real.log (4 * (n : ℝ) ^ (3 / 2 : ℝ) / δF) := Real.log_pos harg
  unfold betaGLRUnknownPrePost
  linarith

/-- Strict positivity of `betaGSRUnknownPrePost n δF` for `1 ≤ n` and `δF ∈ (0, 1)`. -/
lemma betaGSRUnknownPrePost_pos {n : ℕ} (hn : 1 ≤ n) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF < 1) :
    0 < betaGSRUnknownPrePost n δF := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  unfold betaGSRUnknownPrePost
  linarith [betaGLRUnknownPrePost_pos hn hδF0 hδF1, Real.log_nonneg hn1]

/-- Explicit logarithmic upper bound `betaGLRUnknownPost T δF ≤ 16 * (log T + log (1 / δF))`
for `2 ≤ T` and `0 < δF ≤ 1 / 2`. -/
lemma betaGLRUnknownPost_le_log {T : ℕ} (hT : 2 ≤ T) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF ≤ 1 / 2) :
    betaGLRUnknownPost T δF ≤ 16 * (Real.log T + Real.log (1 / δF)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 := Real.one_sub_inv_le_log_of_pos hT_pos
    have hinv : (T : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hT2
    linarith
  have hlogδ_ge : 1 / 2 ≤ Real.log (1 / δF) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδF0)
    rw [one_div, inv_inv] at h1
    have h1' : 1 - δF ≤ Real.log (1 / δF) := by simpa only [one_div] using h1
    linarith
  have h1 : Real.log (1 + Real.log T) ≤ Real.log T := by
    have hlogT_nn : 0 ≤ Real.log T := by linarith
    have hexp : 1 + Real.log T ≤ (T : ℝ) := by
      have h := Real.add_one_le_exp (Real.log T)
      rw [Real.exp_log hT_pos] at h
      linarith
    exact Real.log_le_log (by linarith) hexp
  have h3_le : Real.log 3 ≤ 4 * Real.log T := by
    have h1' : Real.log 3 ≤ 2 := by
      have hexp : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h
        linarith
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) hexp
    linarith
  have h2 : Real.log (3 * (T : ℝ) ^ (3 / 2 : ℝ) / δF) ≤
      (11 / 2 : ℝ) * Real.log T + Real.log (1 / δF) := by
    have hpow_pos : 0 < (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    have hmul : 3 * (T : ℝ) ^ (3 / 2 : ℝ) / δF =
        (3 * (T : ℝ) ^ (3 / 2 : ℝ)) * (1 / δF) := by ring
    rw [hmul, Real.log_mul (by positivity) (one_div_pos.mpr hδF0).ne',
      Real.log_mul (by norm_num) hpow_pos.ne', Real.log_rpow hT_pos]
    linarith
  have hconst : (11 / 2 : ℝ) ≤ (11 / 2 : ℝ) * (Real.log T + Real.log (1 / δF)) := by linarith
  unfold betaGLRUnknownPost
  linarith

/-- Explicit logarithmic upper bound `betaGSRUnknownPost T δF ≤ 17 * (log T + log (1 / δF))`
for `2 ≤ T` and `0 < δF ≤ 1 / 2`. -/
lemma betaGSRUnknownPost_le_log {T : ℕ} (hT : 2 ≤ T) {δF : ℝ} (hδF0 : 0 < δF) (hδF1 : δF ≤ 1 / 2) :
    betaGSRUnknownPost T δF ≤ 17 * (Real.log T + Real.log (1 / δF)) := by
  have hlogδ : 0 ≤ Real.log (1 / δF) :=
    Real.log_nonneg ((one_le_div hδF0).mpr (by linarith))
  unfold betaGSRUnknownPost
  linarith [betaGLRUnknownPost_le_log hT hδF0 hδF1]

/-- Explicit logarithmic upper bound `betaGLRUnknownPrePost T δF ≤ 32 * (log T + log (1 / δF))`
for `2 ≤ T` and `0 < δF ≤ 1 / 2`. -/
lemma betaGLRUnknownPrePost_le_log {T : ℕ} (hT : 2 ≤ T) {δF : ℝ}
    (hδF0 : 0 < δF) (hδF1 : δF ≤ 1 / 2) :
    betaGLRUnknownPrePost T δF ≤ 32 * (Real.log T + Real.log (1 / δF)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 := Real.one_sub_inv_le_log_of_pos hT_pos
    have hinv : (T : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hT2
    linarith
  have hlogδ_ge : 1 / 2 ≤ Real.log (1 / δF) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hδF0)
    rw [one_div, inv_inv] at h1
    have h1' : 1 - δF ≤ Real.log (1 / δF) := by simpa only [one_div] using h1
    linarith
  have h1 : Real.log (1 + Real.log T) ≤ Real.log T := by
    have hlogT_nn : 0 ≤ Real.log T := by linarith
    have hexp : 1 + Real.log T ≤ (T : ℝ) := by
      have h := Real.add_one_le_exp (Real.log T)
      rw [Real.exp_log hT_pos] at h
      linarith
    exact Real.log_le_log (by linarith) hexp
  have h4_le : Real.log 4 ≤ 4 * Real.log T := by
    have h1' : Real.log 4 ≤ 2 := by
      have hexp : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h
        linarith
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) hexp
    linarith
  have h2 : Real.log (4 * (T : ℝ) ^ (3 / 2 : ℝ) / δF) ≤
      (11 / 2 : ℝ) * Real.log T + Real.log (1 / δF) := by
    have hpow_pos : 0 < (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    have hmul : 4 * (T : ℝ) ^ (3 / 2 : ℝ) / δF =
        (4 * (T : ℝ) ^ (3 / 2 : ℝ)) * (1 / δF) := by ring
    rw [hmul, Real.log_mul (by positivity) (one_div_pos.mpr hδF0).ne',
      Real.log_mul (by norm_num) hpow_pos.ne', Real.log_rpow hT_pos]
    linarith
  have hconst : (11 : ℝ) ≤ 11 * (Real.log T + Real.log (1 / δF)) := by linarith
  unfold betaGLRUnknownPrePost
  linarith

/-- Explicit logarithmic upper bound `betaGSRUnknownPrePost T δF ≤ 33 * (log T + log (1 / δF))`
for `2 ≤ T` and `0 < δF ≤ 1 / 2`. -/
lemma betaGSRUnknownPrePost_le_log {T : ℕ} (hT : 2 ≤ T) {δF : ℝ}
    (hδF0 : 0 < δF) (hδF1 : δF ≤ 1 / 2) :
    betaGSRUnknownPrePost T δF ≤ 33 * (Real.log T + Real.log (1 / δF)) := by
  have hlogδ : 0 ≤ Real.log (1 / δF) :=
    Real.log_nonneg ((one_le_div hδF0).mpr (by linarith))
  unfold betaGSRUnknownPrePost
  linarith [betaGLRUnknownPrePost_le_log hT hδF0 hδF1]

end ThresholdProperties

end Papers.arxiv_2501_10974
