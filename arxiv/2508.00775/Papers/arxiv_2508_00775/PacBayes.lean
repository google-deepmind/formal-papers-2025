module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import PaperLib.Probability.PacBayes.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Stochastic Meta-Optimization and PAC-Bayes Generalization Bounds

This module formalizes the stochastic meta-learning objective, finite-sample empirical risk
estimators, and PAC-Bayes generalization theory for learned optimization augmentations in Lean with
standard axioms. Given a distribution `D_F` over optimization problems, an initial-state
distribution `D_0`, a parameter distribution `D_θ` (or posterior `Q` relative to a prior `P`), and
a measurable bounded algorithmic performance metric `algoCost : Prob → Θ → Ξ → ℝ`, we formalize:

1. Population algorithmic risk `populationAlgoRisk`, population meta-loss `populationMetaLoss`,
   two-sample Cartesian empirical risk `empiricalTwoSampleRisk`, three-sample empirical meta-loss
   `sampleAverageMetaLoss`, paired-sample empirical risk `empiricalPairedRisk`, range-preservation
   properties, and finite-sample unbiasedness under product i.i.d. sampling.
2. The sharp two-sample Cartesian PAC-Bayes generalization bound (`pacBayes_two_sample_algoCost`)
   with variance term `lam * C ^ 2 / 8 * (1 / N_F + 1 / N_0)`, together with the companion
   paired-sample PAC-Bayes bound (`pacBayes_paired_sample_algoCost`) for `N` jointly independent
   problem-initialization draws with variance term `lam * C ^ 2 / (8 * N)`.
3. A concrete Euclidean quadratic optimization family on `EuclideanSpace ℝ (Fin 1)` (with proved
   `1`-strong convexity, `1`-Lipschitz gradients, unique minimizers, and monotonic `1 / 2`-linear
   gradient-descent contraction) furnishing both a compiling counterexample
   (`counterexample_remark2_pacBayes_sum_denominator`) to the literal `8 * (N_F + N_0)` denominator
   and a non-degenerate witness (`exists_two_sample_pacBayes_euclidean_witness`) with strictly
   positive finite Kullback–Leibler divergence satisfying `pacBayes_two_sample_algoCost`.

## Main declarations

* `Papers.«arxiv-2508.00775».populationAlgoRisk`,
  `Papers.«arxiv-2508.00775».populationMetaLoss`: population algorithmic risk and expected
  meta-optimization objective.
* `Papers.«arxiv-2508.00775».empiricalTwoSampleRisk`,
  `Papers.«arxiv-2508.00775».sampleAverageMetaLoss`,
  `Papers.«arxiv-2508.00775».empiricalPairedRisk`: two-sample Cartesian empirical risk,
  three-sample empirical meta-loss, and paired-sample empirical risk.
* `Papers.«arxiv-2508.00775».integral_empiricalTwoSampleRisk`,
  `Papers.«arxiv-2508.00775».integral_sampleAverageMetaLoss`,
  `Papers.«arxiv-2508.00775».integral_empiricalPairedRisk`: finite-sample unbiasedness under
  product i.i.d. measures.
* `Papers.«arxiv-2508.00775».pacBayes_two_sample_algoCost`: sharp two-sample Cartesian PAC-Bayes
  generalization bound with variance term `lam * C ^ 2 / 8 * (1 / N_F + 1 / N_0)`.
* `Papers.«arxiv-2508.00775».pacBayes_paired_sample_algoCost`: paired-sample PAC-Bayes
  generalization bound with variance term `lam * C ^ 2 / (8 * N)`.
* `Papers.«arxiv-2508.00775».twoPointQuadraticObj`,
  `Papers.«arxiv-2508.00775».twoPointGradStep`,
  `Papers.«arxiv-2508.00775».twoPointAlgoCost`: concrete `1`-strongly convex, `1`-smooth quadratic
  optimization family and `1 / 2`-contractive baseline gradient-descent step on
  `EuclideanSpace ℝ (Fin 1)` with unclamped `[0, 1]` trajectory cost.
* `Papers.«arxiv-2508.00775».counterexample_remark2_pacBayes_sum_denominator`: refutation of the
  literal `8 * (N_F + N_0)` variance denominator on `EuclideanSpace ℝ (Fin 1)`.
* `Papers.«arxiv-2508.00775».exists_two_sample_pacBayes_euclidean_witness`: non-degenerate witness
  with `0 < (InformationTheory.klDiv Q P).toReal` instantiating `pacBayes_two_sample_algoCost`.

## Source correspondence

* `main.tex`, Section 4.1 (`\label{sec:numerical}`, lines 361–401):
  - Eq. `\label{eq:metaopt_constrained_problem}` / `\label{eq:expected_meta_loss}`:
    `populationAlgoRisk`, `populationMetaLoss`.
  - Eq. `\label{eq:sample_average_approximations}`: `sampleAverageMetaLoss`,
    `integral_sampleAverageMetaLoss_theta`, `integral_sampleAverageMetaLoss`.
  - Remark 2, Eq. `\label{eq:pac_bayes_bounds}`: `empiricalTwoSampleRisk`,
    `integral_empiricalTwoSampleRisk`, `pacBayes_two_sample_algoCost`,
    `pacBayes_paired_sample_algoCost`, `counterexample_remark2_pacBayes_sum_denominator`.
-/

@[expose] public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2508_00775

/-! ### 1. Population and Empirical Algorithmic Costs, Range Preservation, and Unbiasedness -/

section AlgorithmicRisks

/-- Population algorithmic risk `R(θ) = ∫ F, (∫ ξ₀, algoCost F θ ξ₀ ∂D_0) ∂D_F` of an augmentation
parameter `θ : Θ` under problem distribution `D_F` and initial-state distribution `D_0`. -/
def populationAlgoRisk {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) (algoCost : Prob → Θ → Ξ → ℝ) (θ : Θ) : ℝ :=
  ∫ F, (∫ ξ₀, algoCost F θ ξ₀ ∂D_0) ∂D_F

/-- Definitional expansion of `populationAlgoRisk`. -/
theorem populationAlgoRisk_def {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) (algoCost : Prob → Θ → Ξ → ℝ) (θ : Θ) :
    populationAlgoRisk D_F D_0 algoCost θ = ∫ F, (∫ ξ₀, algoCost F θ ξ₀ ∂D_0) ∂D_F := rfl

/-- The population algorithmic risk of the identically zero cost vanishes. -/
@[simp, grind =]
theorem populationAlgoRisk_zero {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) (θ : Θ) :
    populationAlgoRisk D_F D_0 (0 : Prob → Θ → Ξ → ℝ) θ = 0 := by simp [populationAlgoRisk_def]

/-- Under probability distributions `D_F` and `D_0`, the population algorithmic risk of a constant
cost equals that constant. -/
theorem populationAlgoRisk_const {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    (c : ℝ) (θ : Θ) : populationAlgoRisk D_F D_0 (fun _ _ _ ↦ c) θ = c := by
  simp [populationAlgoRisk_def]

/-- Population meta-optimization objective `∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂D_θ`
averaging the population algorithmic risk over a parameter distribution `D_θ`. -/
def populationMetaLoss {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Θ]
    [MeasurableSpace Ξ] (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    (algoCost : Prob → Θ → Ξ → ℝ) : ℝ :=
  ∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂D_θ

/-- Definitional expansion of `populationMetaLoss`. -/
theorem populationMetaLoss_def {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Θ]
    [MeasurableSpace Ξ] (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    (algoCost : Prob → Θ → Ξ → ℝ) :
    populationMetaLoss D_θ D_F D_0 algoCost = ∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂D_θ := rfl

/-- The population meta-loss of the identically zero cost vanishes. -/
@[simp, grind =]
theorem populationMetaLoss_zero {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Θ]
    [MeasurableSpace Ξ] (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ) :
    populationMetaLoss D_θ D_F D_0 (0 : Prob → Θ → Ξ → ℝ) = 0 := by simp [populationMetaLoss_def]

/-- Under probability distributions `D_θ`, `D_F`, and `D_0`, the population meta-loss of a constant
cost equals that constant. -/
theorem populationMetaLoss_const {Prob Θ Ξ : Type*} [MeasurableSpace Prob] [MeasurableSpace Θ]
    [MeasurableSpace Ξ] (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    [IsProbabilityMeasure D_θ] [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0] (c : ℝ) :
    populationMetaLoss D_θ D_F D_0 (fun _ _ _ ↦ c) = c := by
  simp [populationMetaLoss_def, populationAlgoRisk_const]

/-- Two-sample Cartesian empirical algorithmic risk
`r(θ) = (N_F * N_0)⁻¹ * ∑ j, ∑ k, algoCost (Fs j) θ (ξs k)` evaluated on `N_F` sampled problems
and `N_0` sampled initial conditions. -/
def empiricalTwoSampleRisk {Prob Θ Ξ : Type*} {N_F N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (θ : Θ) : ℝ :=
  ((N_F : ℝ) * (N_0 : ℝ))⁻¹ * ∑ j : Fin N_F, ∑ k : Fin N_0, algoCost (Fs j) θ (ξs k)

/-- Definitional expansion of `empiricalTwoSampleRisk`. -/
theorem empiricalTwoSampleRisk_def {Prob Θ Ξ : Type*} {N_F N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (θ : Θ) :
    empiricalTwoSampleRisk algoCost Fs ξs θ =
      ((N_F : ℝ) * (N_0 : ℝ))⁻¹ * ∑ j : Fin N_F, ∑ k : Fin N_0, algoCost (Fs j) θ (ξs k) := rfl

/-- The two-sample empirical risk of the identically zero cost vanishes. -/
@[simp, grind =]
theorem empiricalTwoSampleRisk_zero {Prob Θ Ξ : Type*} {N_F N_0 : ℕ}
    (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (θ : Θ) :
    empiricalTwoSampleRisk (0 : Prob → Θ → Ξ → ℝ) Fs ξs θ = 0 := by
  simp [empiricalTwoSampleRisk_def]

/-- When zero problems are sampled (`N_F = 0`), `empiricalTwoSampleRisk` vanishes. -/
@[simp, grind =]
theorem empiricalTwoSampleRisk_zero_left {Prob Θ Ξ : Type*} {N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (Fs : Fin 0 → Prob) (ξs : Fin N_0 → Ξ) (θ : Θ) :
    empiricalTwoSampleRisk algoCost Fs ξs θ = 0 := by simp [empiricalTwoSampleRisk_def]

/-- When zero initial states are sampled (`N_0 = 0`), `empiricalTwoSampleRisk` vanishes. -/
@[simp, grind =]
theorem empiricalTwoSampleRisk_zero_right {Prob Θ Ξ : Type*} {N_F : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (Fs : Fin N_F → Prob) (ξs : Fin 0 → Ξ) (θ : Θ) :
    empiricalTwoSampleRisk algoCost Fs ξs θ = 0 := by simp [empiricalTwoSampleRisk_def]

/-- For positive sample sizes `0 < N_F` and `0 < N_0`, the two-sample empirical risk of a constant
cost equals that constant. -/
theorem empiricalTwoSampleRisk_const {Prob Θ Ξ : Type*} {N_F N_0 : ℕ}
    (hN_F : 0 < N_F) (hN_0 : 0 < N_0) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (c : ℝ) (θ : Θ) :
    empiricalTwoSampleRisk (fun _ _ _ ↦ c) Fs ξs θ = c := by
  have hF : (N_F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_F.ne'
  have h0 : (N_0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_0.ne'
  rw [empiricalTwoSampleRisk_def]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

/-- Three-sample empirical meta-loss
`(N_θ * N_F * N_0)⁻¹ * ∑ i, ∑ j, ∑ k, algoCost (Fs j) (θs i) (ξs k)` approximating the expected
meta-optimization objective over finite samples of parameters, problems, and initial conditions. -/
def sampleAverageMetaLoss {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob)
    (ξs : Fin N_0 → Ξ) : ℝ :=
  ((N_θ : ℝ) * (N_F : ℝ) * (N_0 : ℝ))⁻¹ *
    ∑ i : Fin N_θ, ∑ j : Fin N_F, ∑ k : Fin N_0, algoCost (Fs j) (θs i) (ξs k)

/-- Definitional expansion of `sampleAverageMetaLoss`. -/
theorem sampleAverageMetaLoss_def {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob)
    (ξs : Fin N_0 → Ξ) :
    sampleAverageMetaLoss algoCost θs Fs ξs =
      ((N_θ : ℝ) * (N_F : ℝ) * (N_0 : ℝ))⁻¹ *
        ∑ i : Fin N_θ, ∑ j : Fin N_F, ∑ k : Fin N_0, algoCost (Fs j) (θs i) (ξs k) := rfl

/-- The three-sample empirical meta-loss of the identically zero cost vanishes. -/
@[simp, grind =]
theorem sampleAverageMetaLoss_zero {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) :
    sampleAverageMetaLoss (0 : Prob → Θ → Ξ → ℝ) θs Fs ξs = 0 := by simp [sampleAverageMetaLoss_def]

/-- Factorization of `sampleAverageMetaLoss` as the parameter-sample average of
`empiricalTwoSampleRisk`. -/
theorem sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) :
    sampleAverageMetaLoss algoCost θs Fs ξs =
      (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, empiricalTwoSampleRisk algoCost Fs ξs (θs i) := by
  rw [sampleAverageMetaLoss_def]
  simp_rw [empiricalTwoSampleRisk_def, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_inv, mul_assoc]

/-- For positive sample sizes `0 < N_θ`, `0 < N_F`, and `0 < N_0`, the three-sample empirical
meta-loss of a constant cost equals that constant. -/
theorem sampleAverageMetaLoss_const {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (hN_θ : 0 < N_θ) (hN_F : 0 < N_F) (hN_0 : 0 < N_0)
    (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (c : ℝ) :
    sampleAverageMetaLoss (fun _ _ _ ↦ c) θs Fs ξs = c := by
  have hθ : (N_θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_θ.ne'
  rw [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
  simp_rw [empiricalTwoSampleRisk_const hN_F hN_0]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hθ]

/-- Paired-sample empirical algorithmic risk `N⁻¹ * ∑ i, algoCost (samples i).1 θ (samples i).2`
over `N` jointly sampled problem-initialization pairs `(F_i, ξ_{0,i})`. -/
def empiricalPairedRisk {Prob Θ Ξ : Type*} {N : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (samples : Fin N → Prob × Ξ) (θ : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, algoCost (samples i).1 θ (samples i).2

/-- Definitional expansion of `empiricalPairedRisk`. -/
theorem empiricalPairedRisk_def {Prob Θ Ξ : Type*} {N : ℕ}
    (algoCost : Prob → Θ → Ξ → ℝ) (samples : Fin N → Prob × Ξ) (θ : Θ) :
    empiricalPairedRisk algoCost samples θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, algoCost (samples i).1 θ (samples i).2 := rfl

/-- The paired-sample empirical risk of the identically zero cost vanishes. -/
@[simp, grind =]
theorem empiricalPairedRisk_zero {Prob Θ Ξ : Type*} {N : ℕ}
    (samples : Fin N → Prob × Ξ) (θ : Θ) :
    empiricalPairedRisk (0 : Prob → Θ → Ξ → ℝ) samples θ = 0 := by simp [empiricalPairedRisk_def]

/-- When zero pairs are sampled (`N = 0`), `empiricalPairedRisk` vanishes. -/
@[simp, grind =]
theorem empiricalPairedRisk_zero_samples {Prob Θ Ξ : Type*}
    (algoCost : Prob → Θ → Ξ → ℝ) (samples : Fin 0 → Prob × Ξ) (θ : Θ) :
    empiricalPairedRisk algoCost samples θ = 0 := by simp [empiricalPairedRisk_def]

/-- For `0 < N`, the paired-sample empirical risk of a constant cost equals that constant. -/
theorem empiricalPairedRisk_const {Prob Θ Ξ : Type*} {N : ℕ} (hN : 0 < N)
    (samples : Fin N → Prob × Ξ) (c : ℝ) (θ : Θ) :
    empiricalPairedRisk (fun _ _ _ ↦ c) samples θ = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalPairedRisk_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN']

private lemma measurable_comp_algoCost {Prob Θ Ξ α : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace α]
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {f : α → Prob} {g : α → Θ} {h : α → Ξ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x ↦ algoCost (f x) (g x) (h x)) :=
  hMeas.comp (hf.prodMk (hg.prodMk hh))

private lemma measurable_empiricalTwoSampleRisk_comp {Prob Θ Ξ α : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace α]
    {N_F N_0 : ℕ} {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {fF : α → Fin N_F → Prob} {fθ : α → Θ} {fξ : α → Fin N_0 → Ξ}
    (hfF : Measurable fF) (hfθ : Measurable fθ) (hfξ : Measurable fξ) :
    Measurable (fun x ↦ empiricalTwoSampleRisk algoCost (fF x) (fξ x) (fθ x)) := by
  simp_rw [empiricalTwoSampleRisk_def]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_comp_algoCost hMeas ((measurable_pi_apply j).comp hfF) hfθ
        ((measurable_pi_apply k).comp hfξ))

private lemma integrable_of_mem_Icc_forall {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) : Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hf_bdd z).1 (hf_bdd z).2)

private lemma fin_avg_mem_Icc {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {a b : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc a b) : (n : ℝ)⁻¹ * (∑ i : Fin n, f i) ∈ Set.Icc a b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_inv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  refine ⟨?_, ?_⟩
  · have hlow : (n : ℝ) * a ≤ ∑ i : Fin n, f i := by
      calc (n : ℝ) * a = ∑ _ : Fin n, a := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, f i := Finset.sum_le_sum fun i _ ↦ (hf i).1
    exact (inv_mul_cancel_left₀ hn_ne a).symm.trans_le (mul_le_mul_of_nonneg_left hlow hn_inv)
  · have hhigh : ∑ i : Fin n, f i ≤ (n : ℝ) * b := by
      calc ∑ i : Fin n, f i ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ ↦ (hf i).2
        _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hhigh hn_inv).trans_eq (inv_mul_cancel_left₀ hn_ne b)

private lemma integral_mem_Icc_of_forall {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) : ∫ z, f z ∂μ ∈ Set.Icc a b := by
  have hf_int := integrable_of_mem_Icc_forall hf_meas hf_bdd (μ := μ)
  refine ⟨?_, ?_⟩
  · calc a = ∫ _ : α, a ∂μ := by simp
      _ ≤ ∫ z, f z ∂μ := integral_mono (integrable_const a) hf_int fun z ↦ (hf_bdd z).1
  · calc ∫ z, f z ∂μ ≤ ∫ _ : α, b ∂μ :=
          integral_mono hf_int (integrable_const b) fun z ↦ (hf_bdd z).2
      _ = b := by simp

private lemma measurable_inner_integral_algoCost {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_0 : Measure Ξ) [SigmaFinite D_0] {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2)) :
    Measurable (fun q : Prob × Θ ↦ ∫ ξ₀, algoCost q.1 q.2 ξ₀ ∂D_0) := by
  have h1 := measurable_comp_algoCost hMeas measurable_fst.fst measurable_fst.snd measurable_snd
  exact (StronglyMeasurable.integral_prod_right h1.stronglyMeasurable).measurable

/-- Measurability of `θ ↦ populationAlgoRisk D_F D_0 algoCost θ` for jointly measurable
`algoCost`. -/
theorem measurable_populationAlgoRisk {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [SigmaFinite D_F] [SigmaFinite D_0]
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2)) :
    Measurable (populationAlgoRisk D_F D_0 algoCost) := by
  have hSwap : Measurable (fun q : Θ × Prob ↦ ∫ ξ₀, algoCost q.2 q.1 ξ₀ ∂D_0) :=
    (measurable_inner_integral_algoCost D_0 hMeas).comp (measurable_snd.prodMk measurable_fst)
  exact (StronglyMeasurable.integral_prod_right hSwap.stronglyMeasurable).measurable

/-- Fubini representation of `populationAlgoRisk` as a single integral over the product measure
`D_F.prod D_0` for bounded jointly measurable costs. -/
theorem populationAlgoRisk_eq_integral_prod {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) (θ : Θ) :
    populationAlgoRisk D_F D_0 algoCost θ = ∫ z, algoCost z.1 θ z.2 ∂(D_F.prod D_0) := by
  have hSlice := measurable_comp_algoCost hMeas measurable_fst (measurable_const (a := θ))
    measurable_snd
  have hInt := integrable_of_mem_Icc_forall hSlice (fun z : Prob × Ξ ↦ hBdd z.1 θ z.2)
    (μ := D_F.prod D_0)
  exact (integral_prod (fun z : Prob × Ξ ↦ algoCost z.1 θ z.2) hInt).symm

/-- Range preservation for `populationAlgoRisk`: if `algoCost` takes values in `[a, b]`, then
`populationAlgoRisk D_F D_0 algoCost θ ∈ [a, b]` for every `θ : Θ`. -/
theorem populationAlgoRisk_mem_Icc {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) (θ : Θ) :
    populationAlgoRisk D_F D_0 algoCost θ ∈ Set.Icc a b := by
  have hInner_meas : Measurable (fun F : Prob ↦ ∫ ξ₀, algoCost F θ ξ₀ ∂D_0) :=
    (measurable_inner_integral_algoCost D_0 hMeas).comp (measurable_id.prodMk measurable_const)
  refine integral_mem_Icc_of_forall D_F hInner_meas fun F ↦ integral_mem_Icc_of_forall D_0
    (measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id)
    (fun ξ₀ ↦ hBdd F θ ξ₀)

/-- Range preservation for `populationMetaLoss`: if `algoCost` takes values in `[a, b]`, then
`populationMetaLoss D_θ D_F D_0 algoCost ∈ [a, b]`. -/
theorem populationMetaLoss_mem_Icc {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    [IsProbabilityMeasure D_θ] [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) :
    populationMetaLoss D_θ D_F D_0 algoCost ∈ Set.Icc a b :=
  integral_mem_Icc_of_forall D_θ (measurable_populationAlgoRisk D_F D_0 hMeas)
    (populationAlgoRisk_mem_Icc D_F D_0 hMeas hBdd)

/-- Range preservation for `empiricalTwoSampleRisk`: for `0 < N_F` and `0 < N_0`, if `algoCost`
takes values in `[a, b]`, then `empiricalTwoSampleRisk algoCost Fs ξs θ ∈ [a, b]`. -/
theorem empiricalTwoSampleRisk_mem_Icc {Prob Θ Ξ : Type*} {N_F N_0 : ℕ}
    (hN_F : 0 < N_F) (hN_0 : 0 < N_0) {algoCost : Prob → Θ → Ξ → ℝ}
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b)
    (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) (θ : Θ) :
    empiricalTwoSampleRisk algoCost Fs ξs θ ∈ Set.Icc a b := by
  have hRewrite : empiricalTwoSampleRisk algoCost Fs ξs θ =
      (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, ((N_0 : ℝ)⁻¹ * ∑ k : Fin N_0, algoCost (Fs j) θ (ξs k)) := by
    rw [empiricalTwoSampleRisk_def, ← Finset.mul_sum, ← mul_assoc, ← mul_inv]
  rw [hRewrite]
  exact fin_avg_mem_Icc hN_F fun j ↦ fin_avg_mem_Icc hN_0 fun k ↦ hBdd (Fs j) θ (ξs k)

/-- Range preservation for `sampleAverageMetaLoss`: for `0 < N_θ`, `0 < N_F`, and `0 < N_0`, if
`algoCost` takes values in `[a, b]`, then `sampleAverageMetaLoss algoCost θs Fs ξs ∈ [a, b]`. -/
theorem sampleAverageMetaLoss_mem_Icc {Prob Θ Ξ : Type*} {N_θ N_F N_0 : ℕ}
    (hN_θ : 0 < N_θ) (hN_F : 0 < N_F) (hN_0 : 0 < N_0) {algoCost : Prob → Θ → Ξ → ℝ}
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b)
    (θs : Fin N_θ → Θ) (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) :
    sampleAverageMetaLoss algoCost θs Fs ξs ∈ Set.Icc a b := by
  rw [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
  exact fin_avg_mem_Icc hN_θ fun i ↦ empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hBdd Fs ξs (θs i)

/-- Range preservation for `empiricalPairedRisk`: for `0 < N`, if `algoCost` takes values in
`[a, b]`, then `empiricalPairedRisk algoCost samples θ ∈ [a, b]`. -/
theorem empiricalPairedRisk_mem_Icc {Prob Θ Ξ : Type*} {N : ℕ} (hN : 0 < N)
    {algoCost : Prob → Θ → Ξ → ℝ} {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b)
    (samples : Fin N → Prob × Ξ) (θ : Θ) :
    empiricalPairedRisk algoCost samples θ ∈ Set.Icc a b :=
  fin_avg_mem_Icc hN fun i ↦ hBdd (samples i).1 θ (samples i).2

private lemma integral_fin_avg_pi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc a b) :
    ∫ x : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ z, f z ∂ν := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ν
  have hf_int := integrable_of_mem_Icc_forall hf_meas hf_bdd (μ := ν)
  have hcoord_int : ∀ i : Fin n, Integrable (fun x : Fin n → α ↦ f (x i)) Pn := fun i ↦
    integrable_of_mem_Icc_forall (hf_meas.comp (measurable_pi_apply i)) (fun x ↦ hf_bdd (x i))
  have hcoord_eq : ∀ i : Fin n, ∫ x : Fin n → α, f (x i) ∂Pn = ∫ z, f z ∂ν := fun i ↦ by
    have hmap : Pn.map (Function.eval i) = ν :=
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (hmap.symm ▸ hf_int.aestronglyMeasurable), hmap]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') _

/-- Finite-sample unbiasedness of `empiricalTwoSampleRisk`: for `0 < N_F` and `0 < N_0`, the
expectation of `empiricalTwoSampleRisk` over independent product samples from `D_F` and `D_0`
equals `populationAlgoRisk`. -/
theorem integral_empiricalTwoSampleRisk {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N_F N_0 : ℕ} (hN_F : 0 < N_F) (hN_0 : 0 < N_0)
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) (θ : Θ) :
    ∫ ω, empiricalTwoSampleRisk algoCost ω.1 ω.2 θ
      ∂((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)) =
      populationAlgoRisk D_F D_0 algoCost θ := by
  let μ_F : Measure (Fin N_F → Prob) := Measure.pi fun _ : Fin N_F ↦ D_F
  let μ_0 : Measure (Fin N_0 → Ξ) := Measure.pi fun _ : Fin N_0 ↦ D_0
  have hemp_meas : Measurable (fun ω : (Fin N_F → Prob) × (Fin N_0 → Ξ) ↦
      empiricalTwoSampleRisk algoCost ω.1 ω.2 θ) :=
    measurable_empiricalTwoSampleRisk_comp hMeas measurable_fst measurable_const measurable_snd
  have hemp_int := integrable_of_mem_Icc_forall hemp_meas
    (fun ω ↦ empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hBdd ω.1 ω.2 θ) (μ := μ_F.prod μ_0)
  rw [integral_prod _ hemp_int]
  have hInner : ∀ Fs : Fin N_F → Prob,
      ∫ ξs, empiricalTwoSampleRisk algoCost Fs ξs θ ∂μ_0 =
        (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, ∫ ξ₀, algoCost (Fs j) θ ξ₀ ∂D_0 := fun Fs ↦ by
    let gFs : Ξ → ℝ := fun ξ₀ ↦ (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, algoCost (Fs j) θ ξ₀
    have hgFs_meas : Measurable gFs := measurable_const.mul (Finset.measurable_sum Finset.univ
      fun j _ ↦ measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id)
    have hgFs_bdd : ∀ ξ₀, gFs ξ₀ ∈ Set.Icc a b := fun ξ₀ ↦
      fin_avg_mem_Icc hN_F fun j ↦ hBdd (Fs j) θ ξ₀
    have hEq : (fun ξs : Fin N_0 → Ξ ↦ empiricalTwoSampleRisk algoCost Fs ξs θ) =
        fun ξs ↦ (N_0 : ℝ)⁻¹ * ∑ k : Fin N_0, gFs (ξs k) := by
      ext ξs; dsimp only [gFs]
      rw [empiricalTwoSampleRisk_def, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
        mul_comm (N_0 : ℝ)⁻¹, mul_inv]
    rw [hEq, integral_fin_avg_pi D_0 hN_0 hgFs_meas hgFs_bdd]
    dsimp only [gFs]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      integrable_of_mem_Icc_forall
        (measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id')
        (fun ξ₀ ↦ hBdd (Fs j) θ ξ₀)]
  simp_rw [hInner]
  exact integral_fin_avg_pi D_F hN_F
    ((measurable_inner_integral_algoCost D_0 hMeas).comp (measurable_id.prodMk measurable_const))
    (fun F ↦ integral_mem_Icc_of_forall D_0
      (measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id')
      (fun ξ₀ ↦ hBdd F θ ξ₀))

/-- Conditional parameter-sample unbiasedness of `sampleAverageMetaLoss`: for fixed sampled
problems `Fs` and initial states `ξs` and `0 < N_θ`, averaging `sampleAverageMetaLoss` over
`θs ~ D_θ^{N_θ}` yields `∫ θ, empiricalTwoSampleRisk algoCost Fs ξs θ ∂D_θ`. -/
theorem integral_sampleAverageMetaLoss_theta {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_θ : Measure Θ) [IsProbabilityMeasure D_θ] {N_θ N_F N_0 : ℕ} (hN_θ : 0 < N_θ)
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b)
    (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ) :
    ∫ θs, sampleAverageMetaLoss algoCost θs Fs ξs ∂(Measure.pi fun _ : Fin N_θ ↦ D_θ) =
      ∫ θ, empiricalTwoSampleRisk algoCost Fs ξs θ ∂D_θ := by
  rcases Nat.eq_zero_or_pos N_F with rfl | hN_F
  · simp [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
  rcases Nat.eq_zero_or_pos N_0 with rfl | hN_0
  · simp [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
  simp_rw [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
  have hf_meas : Measurable (fun θ : Θ ↦ empiricalTwoSampleRisk algoCost Fs ξs θ) :=
    measurable_empiricalTwoSampleRisk_comp hMeas measurable_const measurable_id' measurable_const
  exact integral_fin_avg_pi D_θ hN_θ hf_meas (empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hBdd Fs ξs)

/-- Full three-sample unbiasedness of `sampleAverageMetaLoss`: for `0 < N_θ`, `0 < N_F`, and
`0 < N_0`, the expectation of `sampleAverageMetaLoss` over independent product samples from `D_θ`,
`D_F`, and `D_0` equals `populationMetaLoss D_θ D_F D_0 algoCost`. -/
theorem integral_sampleAverageMetaLoss {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_θ : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    [IsProbabilityMeasure D_θ] [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N_θ N_F N_0 : ℕ} (hN_θ : 0 < N_θ) (hN_F : 0 < N_F) (hN_0 : 0 < N_0)
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) :
    ∫ ω, sampleAverageMetaLoss algoCost ω.1 ω.2.1 ω.2.2
      ∂((Measure.pi fun _ : Fin N_θ ↦ D_θ).prod
        ((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0))) =
      populationMetaLoss D_θ D_F D_0 algoCost := by
  have hMeta_meas : Measurable (fun ω : (Fin N_θ → Θ) × ((Fin N_F → Prob) × (Fin N_0 → Ξ)) ↦
      sampleAverageMetaLoss algoCost ω.1 ω.2.1 ω.2.2) := by
    simp_rw [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_empiricalTwoSampleRisk_comp hMeas measurable_snd.fst
        ((measurable_pi_apply i).comp measurable_fst) measurable_snd.snd)
  have hMeta_int : Integrable (fun ω : (Fin N_θ → Θ) × ((Fin N_F → Prob) × (Fin N_0 → Ξ)) ↦
      sampleAverageMetaLoss algoCost ω.1 ω.2.1 ω.2.2)
      ((Measure.pi fun _ : Fin N_θ ↦ D_θ).prod
        ((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0))) :=
    integrable_of_mem_Icc_forall hMeta_meas
      (fun ω ↦ sampleAverageMetaLoss_mem_Icc hN_θ hN_F hN_0 hBdd ω.1 ω.2.1 ω.2.2)
  rw [integral_prod _ hMeta_int, populationMetaLoss_def]
  have hInner : ∀ θs : Fin N_θ → Θ,
      ∫ q, sampleAverageMetaLoss algoCost θs q.1 q.2
        ∂((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)) =
        (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, populationAlgoRisk D_F D_0 algoCost (θs i) := fun θs ↦ by
    simp_rw [sampleAverageMetaLoss_eq_sum_empiricalTwoSampleRisk]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_of_mem_Icc_forall
        (measurable_empiricalTwoSampleRisk_comp hMeas measurable_fst measurable_const
          measurable_snd)
        (fun q ↦ empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hBdd q.1 q.2 (θs i))]
    simp_rw [integral_empiricalTwoSampleRisk D_F D_0 hN_F hN_0 hMeas hBdd]
  rw [integral_congr_ae (ae_of_all _ hInner)]
  exact integral_fin_avg_pi D_θ hN_θ (measurable_populationAlgoRisk D_F D_0 hMeas)
    (populationAlgoRisk_mem_Icc D_F D_0 hMeas hBdd)

/-- Finite-sample unbiasedness of `empiricalPairedRisk`: for `0 < N`, the expectation of
`empiricalPairedRisk` over `N` i.i.d. draws from `D_F.prod D_0` equals `populationAlgoRisk`. -/
theorem integral_empiricalPairedRisk {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N : ℕ} (hN : 0 < N) {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {a b : ℝ} (hBdd : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc a b) (θ : Θ) :
    ∫ samples, empiricalPairedRisk algoCost samples θ
      ∂(Measure.pi fun _ : Fin N ↦ D_F.prod D_0) = populationAlgoRisk D_F D_0 algoCost θ := by
  have hSlice := measurable_comp_algoCost hMeas measurable_fst (measurable_const (a := θ))
    measurable_snd
  rw [populationAlgoRisk_eq_integral_prod D_F D_0 hMeas hBdd θ]
  exact integral_fin_avg_pi (D_F.prod D_0) hN hSlice (fun z ↦ hBdd z.1 θ z.2)

end AlgorithmicRisks

/-! ### 2. Sharp Two-Sample Cartesian and Paired-Sample PAC-Bayes Generalization Bounds -/

section PacBayesBounds

private lemma abs_sub_le_of_mem_Icc_zero {x y C : ℝ}
    (hx : x ∈ Set.Icc 0 C) (hy : y ∈ Set.Icc 0 C) : |x - y| ≤ C :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma integral_exp_sub_fin_avg_le_of_mem_Icc {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    {f : α → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ z, f z ∈ Set.Icc 0 C) (v : ℝ) :
    ∫ x : Fin n → α,
      Real.exp (v * ((∫ z, f z ∂ν) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)))
      ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ Real.exp (v ^ 2 * C ^ 2 / (8 * (n : ℝ))) := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ν
  let m : ℝ := ∫ z, f z ∂ν
  let Y : Fin n → (Fin n → α) → ℝ := fun i x ↦ m - f (x i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    measurable_const.sub (hf_meas.comp (measurable_pi_apply i))
  have hindep : iIndepFun Y Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ aemeasurable_id)).comp
      (fun _ z ↦ m - f z) (fun _ ↦ measurable_const.sub hf_meas)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfun_eq : (fun x : Fin n → α ↦ Real.exp (v * (m - (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)))) =
      fun x ↦ Real.exp ((v / (n : ℝ)) * (∑ i : Fin n, Y i) x) := by
    ext x; rw [Finset.sum_apply]; congr 1
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [hfun_eq]
  change mgf (∑ i : Fin n, Y i) Pn (v / (n : ℝ)) ≤ Real.exp (v ^ 2 * C ^ 2 / (8 * (n : ℝ)))
  rw [iIndepFun.mgf_sum hindep hY_meas Finset.univ]
  have h1 : ∫ z, Real.exp ((v / (n : ℝ)) * (m - f z)) ∂ν ≤
      Real.exp ((v / (n : ℝ)) ^ 2 * C ^ 2 / 8) := by
    have heq : (fun z ↦ Real.exp ((v / (n : ℝ)) * (m - f z))) =
        fun z ↦ Real.exp ((v / (n : ℝ)) * m) * Real.exp ((-v / (n : ℝ)) * f z) := by
      ext z; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    have hhoef := InformationTheory.integral_exp_mul_le_of_mem_Icc (P := ν)
      hf_meas.aemeasurable (ae_of_all ν hf_bdd) (-v / (n : ℝ))
    refine (mul_le_mul_of_nonneg_left hhoef (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have hid : ∀ i : Fin n, IdentDistrib (Y i) (fun z ↦ m - f z) Pn ν := fun i ↦
    ⟨(hY_meas i).aemeasurable, (measurable_const.sub hf_meas).aemeasurable, by
      refine (Measure.map_map (measurable_const.sub hf_meas) (measurable_pi_apply i)).symm.trans ?_
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq]; rfl⟩
  calc ∏ i : Fin n, mgf (Y i) Pn (v / (n : ℝ))
      ≤ ∏ _ : Fin n, Real.exp ((v / (n : ℝ)) ^ 2 * C ^ 2 / 8) := by
        gcongr with i
        · exact fun _ _ ↦ mgf_nonneg
        · rw [mgf_congr_of_identDistrib (Y i) (fun z ↦ m - f z) (hid i)]; exact h1
    _ = Real.exp ((n : ℝ) * ((v / (n : ℝ)) ^ 2 * C ^ 2 / 8)) := by
        rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
    _ = Real.exp (v ^ 2 * C ^ 2 / (8 * (n : ℝ))) := by congr 1; field_simp

private lemma integrable_exp_mul_of_abs_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * f x)) μ :=
  Integrable.of_bound ((hf.const_mul lam).exp).aestronglyMeasurable (Real.exp (|lam| * C))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg lam))

private lemma integral_exp_two_sample_algoCost_le {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (D_F : Measure Prob) (D_0 : Measure Ξ) [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N_F N_0 : ℕ} (hN_F : 0 < N_F) (hN_0 : 0 < N_0)
    {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc 0 C) (lam : ℝ) (θ : Θ) :
    ∫ ω, Real.exp (lam * (populationAlgoRisk D_F D_0 algoCost θ -
        empiricalTwoSampleRisk algoCost ω.1 ω.2 θ))
      ∂((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)) ≤
      Real.exp (lam ^ 2 * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ))) := by
  let μ_F : Measure (Fin N_F → Prob) := Measure.pi fun _ : Fin N_F ↦ D_F
  let μ_0 : Measure (Fin N_0 → Ξ) := Measure.pi fun _ : Fin N_0 ↦ D_0
  let Rθ : ℝ := populationAlgoRisk D_F D_0 algoCost θ
  let fF : Prob → ℝ := fun F ↦ ∫ ξ₀, algoCost F θ ξ₀ ∂D_0
  let ZF : (Fin N_F → Prob) → ℝ := fun Fs ↦ (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, fF (Fs j)
  have hfF_meas : Measurable fF :=
    (measurable_inner_integral_algoCost D_0 hMeas).comp (measurable_id.prodMk measurable_const)
  have hfF_bdd : ∀ F, fF F ∈ Set.Icc 0 C := fun F ↦ integral_mem_Icc_of_forall D_0
    (measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id)
    (fun ξ₀ ↦ hC F θ ξ₀)
  have hZF_meas : Measurable ZF := measurable_const.mul (Finset.measurable_sum Finset.univ
    fun j _ ↦ hfF_meas.comp (measurable_pi_apply j))
  have hZF_bdd : ∀ Fs, ZF Fs ∈ Set.Icc 0 C := fun Fs ↦ fin_avg_mem_Icc hN_F fun j ↦ hfF_bdd (Fs j)
  have hEmp_meas : Measurable (fun ω : (Fin N_F → Prob) × (Fin N_0 → Ξ) ↦
      empiricalTwoSampleRisk algoCost ω.1 ω.2 θ) :=
    measurable_empiricalTwoSampleRisk_comp hMeas measurable_fst measurable_const measurable_snd
  have hH_int : Integrable (fun ω : (Fin N_F → Prob) × (Fin N_0 → Ξ) ↦
      Real.exp (lam * (Rθ - empiricalTwoSampleRisk algoCost ω.1 ω.2 θ))) (μ_F.prod μ_0) :=
    integrable_exp_mul_of_abs_le (measurable_const.sub hEmp_meas)
      (fun ω ↦ abs_sub_le_of_mem_Icc_zero (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC θ)
        (empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hC ω.1 ω.2 θ)) lam
  rw [integral_prod _ hH_int]
  have hInner_le : ∀ Fs : Fin N_F → Prob,
      ∫ ξs, Real.exp (lam * (Rθ - empiricalTwoSampleRisk algoCost Fs ξs θ)) ∂μ_0 ≤
        Real.exp (lam * (Rθ - ZF Fs)) * Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_0 : ℝ))) := fun Fs ↦ by
    let gFs : Ξ → ℝ := fun ξ₀ ↦ (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, algoCost (Fs j) θ ξ₀
    have hgFs_meas : Measurable gFs := measurable_const.mul (Finset.measurable_sum Finset.univ
      fun j _ ↦ measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id')
    have hgFs_bdd : ∀ ξ₀, gFs ξ₀ ∈ Set.Icc 0 C := fun ξ₀ ↦
      fin_avg_mem_Icc hN_F fun j ↦ hC (Fs j) θ ξ₀
    have hint_gFs : ∫ ξ₀, gFs ξ₀ ∂D_0 = ZF Fs := by
      dsimp only [gFs, ZF, fF]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        integrable_of_mem_Icc_forall
          (measurable_comp_algoCost hMeas measurable_const measurable_const measurable_id')
          (fun ξ₀ ↦ hC (Fs j) θ ξ₀)]
    have hSplit : (fun ξs : Fin N_0 → Ξ ↦
          Real.exp (lam * (Rθ - empiricalTwoSampleRisk algoCost Fs ξs θ))) =
        fun ξs ↦ Real.exp (lam * (Rθ - ZF Fs)) *
          Real.exp (lam * ((∫ ξ₀, gFs ξ₀ ∂D_0) - (N_0 : ℝ)⁻¹ * ∑ k : Fin N_0, gFs (ξs k))) := by
      ext ξs
      have hemp : empiricalTwoSampleRisk algoCost Fs ξs θ =
          (N_0 : ℝ)⁻¹ * ∑ k : Fin N_0, gFs (ξs k) := by
        dsimp only [gFs]
        rw [empiricalTwoSampleRisk_def, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
          mul_comm (N_0 : ℝ)⁻¹, mul_inv]
      rw [hint_gFs, hemp, ← Real.exp_add]; congr 1; ring
    rw [hSplit, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_exp_sub_fin_avg_le_of_mem_Icc D_0 hN_0 hgFs_meas hgFs_bdd lam) (Real.exp_pos _).le
  have hOuter_int : Integrable (fun Fs : Fin N_F → Prob ↦
      Real.exp (lam * (Rθ - ZF Fs)) * Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_0 : ℝ)))) μ_F :=
    (integrable_exp_mul_of_abs_le (measurable_const.sub hZF_meas)
      (fun Fs ↦ abs_sub_le_of_mem_Icc_zero (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC θ)
        (hZF_bdd Fs)) lam (μ := μ_F)).mul_const _
  calc ∫ Fs, (∫ ξs, Real.exp (lam * (Rθ - empiricalTwoSampleRisk algoCost Fs ξs θ)) ∂μ_0) ∂μ_F
      ≤ ∫ Fs, (Real.exp (lam * (Rθ - ZF Fs)) *
          Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_0 : ℝ)))) ∂μ_F :=
        integral_mono hH_int.integral_prod_left hOuter_int hInner_le
    _ = (∫ Fs, Real.exp (lam * ((∫ F, fF F ∂D_F) - (N_F : ℝ)⁻¹ * ∑ j : Fin N_F, fF (Fs j))) ∂μ_F) *
          Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_0 : ℝ))) := by rw [integral_mul_const]; rfl
    _ ≤ Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_F : ℝ))) *
          Real.exp (lam ^ 2 * C ^ 2 / (8 * (N_0 : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (integral_exp_sub_fin_avg_le_of_mem_Icc D_F hN_F hfF_meas hfF_bdd lam) (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Two-sample Cartesian PAC-Bayes generalization bound for learned optimization**: for
probability measures `P` on `Θ`, `D_F` on `Prob`, and `D_0` on `Ξ`, sample sizes `0 < N_F` and
`0 < N_0`, jointly measurable algorithmic cost `algoCost : Prob → Θ → Ξ → ℝ` taking values in
`[0, C]`, inverse temperature `0 < lam`, and confidence parameter `δ ∈ (0, 1)`, there exists a
measurable event `E` of probability at least `1 - δ` under `D_F^{N_F} × D_0^{N_0}` on which,
simultaneously for every posterior probability measure `Q` on `Θ` with `klDiv Q P ≠ ⊤`,
`∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂Q ≤ ∫ θ, empiricalTwoSampleRisk algoCost Fs ξs θ ∂Q +
lam * C ^ 2 / 8 * (1 / N_F + 1 / N_0) + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam`. -/
theorem pacBayes_two_sample_algoCost {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (P : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N_F N_0 : ℕ} (hN_F : 0 < N_F) (hN_0 : 0 < N_0) {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc 0 C)
    {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ E : Set ((Fin N_F → Prob) × (Fin N_0 → Ξ)), MeasurableSet E ∧
      1 - δ ≤ ((Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)).real E ∧
      ∀ (Fs : Fin N_F → Prob) (ξs : Fin N_0 → Ξ), (Fs, ξs) ∈ E →
        ∀ (Q : Measure Θ) [IsProbabilityMeasure Q], InformationTheory.klDiv Q P ≠ ⊤ →
          ∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂Q ≤
            ∫ θ, empiricalTwoSampleRisk algoCost Fs ξs θ ∂Q +
              lam * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ)) +
              ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam := by
  let μ : Measure ((Fin N_F → Prob) × (Fin N_0 → Ξ)) :=
    (Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)
  let Δ : Θ → ((Fin N_F → Prob) × (Fin N_0 → Ξ)) → ℝ :=
    fun θ ω ↦ populationAlgoRisk D_F D_0 algoCost θ - empiricalTwoSampleRisk algoCost ω.1 ω.2 θ
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    ((measurable_populationAlgoRisk D_F D_0 hMeas).comp measurable_fst).sub
      (measurable_empiricalTwoSampleRisk_comp hMeas measurable_snd.fst measurable_fst
        measurable_snd.snd)
  have hΔ_bdd : ∀ θ ω, |Δ θ ω| ≤ C := fun θ ω ↦
    abs_sub_le_of_mem_Icc_zero (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC θ)
      (empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hC ω.1 ω.2 θ)
  let psi : ℝ := lam ^ 2 * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ))
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ := ProbabilityTheory.pacBayes_master_exponential P (μ := μ)
    hΔ_meas hΔ_bdd hlam (integral_exp_two_sample_algoCost_le D_F D_0 hN_F hN_0 hMeas hC lam) hδ.1
  refine ⟨E, hE_meas, hE_prob, fun Fs ξs hmem Q _ hkl ↦ ?_⟩
  have hbd := hE_bd (Fs, ξs) hmem Q hkl
  have hPop_int := integrable_of_mem_Icc_forall (measurable_populationAlgoRisk D_F D_0 hMeas)
    (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC) (μ := Q)
  have hEmp_int : Integrable (empiricalTwoSampleRisk algoCost Fs ξs) Q :=
    integrable_of_mem_Icc_forall
      (measurable_empiricalTwoSampleRisk_comp hMeas measurable_const measurable_id'
        measurable_const)
      (empiricalTwoSampleRisk_mem_Icc hN_F hN_0 hC Fs ξs)
  dsimp only [Δ, psi] at hbd
  rw [integral_sub hPop_int hEmp_int] at hbd
  have hRhs : ((InformationTheory.klDiv Q P).toReal +
        lam ^ 2 * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ)) + Real.log (1 / δ)) / lam =
      lam * C ^ 2 / 8 * (1 / (N_F : ℝ) + 1 / (N_0 : ℝ)) +
        ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam := by
    field_simp [hlam.ne']; ring
  rw [hRhs] at hbd
  linarith

/-- **Paired-sample PAC-Bayes generalization bound for learned optimization**: for `0 < N`
independent paired draws `(F_i, ξ_{0,i})` from `D_F.prod D_0`, measurable algorithmic cost
`algoCost : Prob → Θ → Ξ → ℝ` taking values in `[0, C]`, inverse temperature `0 < lam`, and
confidence `δ ∈ (0, 1)`, there exists a measurable event `E` of probability at least `1 - δ` on
which, simultaneously for every posterior probability measure `Q` on `Θ` with `klDiv Q P ≠ ⊤`,
`∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂Q ≤ ∫ θ, empiricalPairedRisk algoCost samples θ ∂Q +
lam * C ^ 2 / (8 * N) + ((klDiv Q P).toReal + Real.log (1 / δ)) / lam`. -/
theorem pacBayes_paired_sample_algoCost {Prob Θ Ξ : Type*}
    [MeasurableSpace Prob] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (P : Measure Θ) (D_F : Measure Prob) (D_0 : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure D_F] [IsProbabilityMeasure D_0]
    {N : ℕ} (hN : 0 < N) {algoCost : Prob → Θ → Ξ → ℝ}
    (hMeas : Measurable (fun p : Prob × Θ × Ξ ↦ algoCost p.1 p.2.1 p.2.2))
    {C : ℝ} (hC : ∀ F θ ξ₀, algoCost F θ ξ₀ ∈ Set.Icc 0 C)
    {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ E : Set (Fin N → Prob × Ξ), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ D_F.prod D_0).real E ∧
      ∀ samples ∈ E,
        ∀ (Q : Measure Θ) [IsProbabilityMeasure Q], InformationTheory.klDiv Q P ≠ ⊤ →
          ∫ θ, populationAlgoRisk D_F D_0 algoCost θ ∂Q ≤
            ∫ θ, empiricalPairedRisk algoCost samples θ ∂Q +
              lam * C ^ 2 / (8 * (N : ℝ)) +
              ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam := by
  let μ : Measure (Fin N → Prob × Ξ) := Measure.pi fun _ : Fin N ↦ D_F.prod D_0
  let Δ : Θ → (Fin N → Prob × Ξ) → ℝ :=
    fun θ samples ↦ populationAlgoRisk D_F D_0 algoCost θ - empiricalPairedRisk algoCost samples θ
  have hPair_meas : Measurable (fun q : Θ × (Fin N → Prob × Ξ) ↦
      empiricalPairedRisk algoCost q.2 q.1) := by
    simp_rw [empiricalPairedRisk_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hi : Measurable (fun q : Θ × (Fin N → Prob × Ξ) ↦ q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurable_comp_algoCost hMeas hi.fst measurable_fst hi.snd
  have hΔ_meas : Measurable (Function.uncurry Δ) :=
    ((measurable_populationAlgoRisk D_F D_0 hMeas).comp measurable_fst).sub hPair_meas
  have hΔ_bdd : ∀ θ samples, |Δ θ samples| ≤ C := fun θ samples ↦
    abs_sub_le_of_mem_Icc_zero (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC θ)
      (empiricalPairedRisk_mem_Icc hN hC samples θ)
  let psi : ℝ := lam ^ 2 * C ^ 2 / (8 * (N : ℝ))
  have hpsi : ∀ θ, ∫ samples, Real.exp (lam * Δ θ samples) ∂μ ≤ Real.exp psi := fun θ ↦ by
    have hSlice := measurable_comp_algoCost hMeas measurable_fst (measurable_const (a := θ))
      measurable_snd
    dsimp only [Δ, psi, μ]
    simp_rw [populationAlgoRisk_eq_integral_prod D_F D_0 hMeas hC θ, empiricalPairedRisk_def]
    exact integral_exp_sub_fin_avg_le_of_mem_Icc (D_F.prod D_0) hN hSlice
      (fun z ↦ hC z.1 θ z.2) lam
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    ProbabilityTheory.pacBayes_master_exponential P (μ := μ) hΔ_meas hΔ_bdd hlam hpsi hδ.1
  refine ⟨E, hE_meas, hE_prob, fun samples hmem Q _ hkl ↦ ?_⟩
  have hbd := hE_bd samples hmem Q hkl
  have hPop_int := integrable_of_mem_Icc_forall (measurable_populationAlgoRisk D_F D_0 hMeas)
    (populationAlgoRisk_mem_Icc D_F D_0 hMeas hC) (μ := Q)
  have hEmp_meas_θ : Measurable (fun θ : Θ ↦ empiricalPairedRisk algoCost samples θ) := by
    simp_rw [empiricalPairedRisk_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_comp_algoCost hMeas measurable_const measurable_id' measurable_const)
  have hEmp_int : Integrable (empiricalPairedRisk algoCost samples) Q :=
    integrable_of_mem_Icc_forall hEmp_meas_θ (empiricalPairedRisk_mem_Icc hN hC samples)
  dsimp only [Δ, psi] at hbd
  rw [integral_sub hPop_int hEmp_int] at hbd
  have hRhs : ((InformationTheory.klDiv Q P).toReal +
        lam ^ 2 * C ^ 2 / (8 * (N : ℝ)) + Real.log (1 / δ)) / lam =
      lam * C ^ 2 / (8 * (N : ℝ)) +
        ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam := by
    field_simp [hlam.ne']; ring
  rw [hRhs] at hbd
  linarith

end PacBayesBounds

/-! ### 3. Concrete Euclidean Quadratic Family, Counterexample, and Non-Degenerate Witness -/

section EuclideanCounterexampleAndWitness

/-- Standard unit basis vector `e₀` of `EuclideanSpace ℝ (Fin 1)`. -/
def euclideanUnitVec1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Definitional expansion of `euclideanUnitVec1`. -/
theorem euclideanUnitVec1_def : euclideanUnitVec1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- The unit basis vector `euclideanUnitVec1` has Euclidean norm `1`. -/
@[simp]
theorem norm_euclideanUnitVec1 : ‖euclideanUnitVec1‖ = 1 := by simp [euclideanUnitVec1_def]

/-- Minimizer `x★(b) ∈ EuclideanSpace ℝ (Fin 1)` of the two-point quadratic problem family:
`0` for `b = false` and `e₀` for `b = true`. -/
def twoPointCenter (b : Bool) : EuclideanSpace ℝ (Fin 1) := if b then euclideanUnitVec1 else 0

/-- Definitional expansion of `twoPointCenter`. -/
theorem twoPointCenter_def (b : Bool) :
    twoPointCenter b = if b then euclideanUnitVec1 else 0 := rfl

/-- Smooth strongly convex quadratic objective `F_b(x) = (1 / 2) * ‖x - x★(b)‖ ^ 2` on
`EuclideanSpace ℝ (Fin 1)`. -/
def twoPointQuadraticObj (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - twoPointCenter b‖ ^ 2

/-- Definitional expansion of `twoPointQuadraticObj`. -/
theorem twoPointQuadraticObj_def (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    twoPointQuadraticObj b x = (1 / 2 : ℝ) * ‖x - twoPointCenter b‖ ^ 2 := rfl

/-- Unique-minimizer characterization of `twoPointQuadraticObj b`: `x` minimizes `F_b` over
`EuclideanSpace ℝ (Fin 1)` if and only if `x = twoPointCenter b`. -/
theorem twoPointQuadraticObj_eq_zero_iff (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    twoPointQuadraticObj b x = 0 ↔ x = twoPointCenter b := by
  simp [twoPointQuadraticObj_def, sub_eq_zero]

/-- Every objective `twoPointQuadraticObj b` has exact gradient `x - twoPointCenter b` everywhere
on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasGradientAt_twoPointQuadraticObj (b : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (twoPointQuadraticObj b) (x - twoPointCenter b) x := by
  rw [hasGradientAt_iff_tendsto]
  have hDiff : ∀ x' : EuclideanSpace ℝ (Fin 1),
      twoPointQuadraticObj b x' - twoPointQuadraticObj b x -
        inner ℝ (x - twoPointCenter b) (x' - x) = (1 / 2 : ℝ) * ‖x' - x‖ ^ 2 := fun x' ↦ by
    have hSplit : x' - twoPointCenter b = (x - twoPointCenter b) + (x' - x) := by abel
    rw [twoPointQuadraticObj_def, twoPointQuadraticObj_def, hSplit, norm_add_sq_real]
    ring
  simp_rw [hDiff]
  refine squeeze_zero (g := fun x' ↦ (1 / 2 : ℝ) * ‖x' - x‖) (fun x' ↦ by positivity)
    (fun x' ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne x' x with rfl | hne
    · simp
    · have hpos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact le_of_eq <| calc ‖x' - x‖⁻¹ * ((1 / 2 : ℝ) * ‖x' - x‖ ^ 2)
          = (1 / 2 : ℝ) * (‖x' - x‖⁻¹ * (‖x' - x‖ * ‖x' - x‖)) := by ring
        _ = (1 / 2 : ℝ) * ‖x' - x‖ := by rw [inv_mul_cancel_left₀ hpos.ne']
  · have hCont : Continuous (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x' - x‖) := by
      fun_prop
    simpa using hCont.tendsto x

/-- The gradient map `x ↦ x - twoPointCenter b` of `twoPointQuadraticObj b` is `1`-Lipschitz
(`β = 1` smoothness). -/
theorem lipschitzWith_grad_twoPointQuadraticObj (b : Bool) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x - twoPointCenter b) := by
  intro x y; simp [edist_dist]

/-- Every objective `twoPointQuadraticObj b` is `1`-strongly convex (`μ = 1`) on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem strongConvexOn_twoPointQuadraticObj (b : Bool) :
    StrongConvexOn Set.univ 1 (twoPointQuadraticObj b) := by
  rw [strongConvexOn_iff_convex]
  have hEq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        twoPointQuadraticObj b x - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
      fun x ↦ -inner ℝ x (twoPointCenter b) + (1 / 2 : ℝ) * ‖twoPointCenter b‖ ^ 2 := by
    ext x; rw [twoPointQuadraticObj_def, norm_sub_sq_real]; ring
  rw [hEq]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
  nlinarith

/-- Baseline gradient-descent operator `π(b, ξ) = ξ - (1 / 2) * (ξ - x★(b))` with step size
`η = 1 / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def twoPointGradStep (b : Bool) (ξ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • twoPointCenter b

/-- Definitional expansion of `twoPointGradStep`. -/
theorem twoPointGradStep_def (b : Bool) (ξ : EuclideanSpace ℝ (Fin 1)) :
    twoPointGradStep b ξ = (1 / 2 : ℝ) • ξ + (1 / 2 : ℝ) • twoPointCenter b := rfl

/-- Fixed-point characterization `Fix_{π(b, ·)} = {twoPointCenter b}` and monotonic linear
contraction `‖π(b, ξ) - x★(b)‖ = (1 / 2) * ‖ξ - x★(b)‖` (`γ = 1 / 2`). -/
theorem norm_twoPointGradStep_sub_center (b : Bool) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖twoPointGradStep b ξ - twoPointCenter b‖ = (1 / 2 : ℝ) * ‖ξ - twoPointCenter b‖ := by
  have hSub : twoPointGradStep b ξ - twoPointCenter b = (1 / 2 : ℝ) • (ξ - twoPointCenter b) := by
    rw [twoPointGradStep_def]; module
  rw [hSub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Compact unit-ball domain `Ξ₀ = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)` of initial
conditions. -/
abbrev TwoPointInitBall : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1

/-- Unclamped one-step trajectory algorithmic cost
`algoCost b θ ξ₀ = 2 * F_b(π(b, ξ₀) + 0) = ‖π(b, ξ₀) - x★(b)‖ ^ 2` on `TwoPointInitBall`. -/
def twoPointAlgoCost (b : Bool) (_θ : ℝ) (ξ₀ : TwoPointInitBall) : ℝ :=
  2 * twoPointQuadraticObj b (twoPointGradStep b ξ₀.1)

/-- Definitional expansion of `twoPointAlgoCost`. -/
theorem twoPointAlgoCost_def (b : Bool) (θ : ℝ) (ξ₀ : TwoPointInitBall) :
    twoPointAlgoCost b θ ξ₀ = 2 * twoPointQuadraticObj b (twoPointGradStep b ξ₀.1) := rfl

/-- Joint measurability of `twoPointAlgoCost` on `Bool × ℝ × TwoPointInitBall`. -/
theorem measurable_twoPointAlgoCost :
    Measurable (fun p : Bool × ℝ × TwoPointInitBall ↦ twoPointAlgoCost p.1 p.2.1 p.2.2) := by
  have hCont : Continuous (fun p : Bool × ℝ × TwoPointInitBall ↦
      twoPointAlgoCost p.1 p.2.1 p.2.2) := by
    rw [continuous_prod_of_discrete_left]; intro b
    dsimp only [twoPointAlgoCost, twoPointQuadraticObj, twoPointGradStep]; fun_prop
  exact hCont.measurable

/-- Without any a-priori interval clamping, `twoPointAlgoCost` takes values in `[0, 1]` over all
`b : Bool`, `θ : ℝ`, and `ξ₀ : TwoPointInitBall`, attaining `C = 1` at `b = true` and `ξ₀ = -e₀`. -/
theorem twoPointAlgoCost_mem_Icc (b : Bool) (θ : ℝ) (ξ₀ : TwoPointInitBall) :
    twoPointAlgoCost b θ ξ₀ ∈ Set.Icc 0 1 := by
  have hEq : twoPointAlgoCost b θ ξ₀ = (1 / 4 : ℝ) * ‖ξ₀.1 - twoPointCenter b‖ ^ 2 := by
    rw [twoPointAlgoCost_def, twoPointQuadraticObj_def, norm_twoPointGradStep_sub_center]; ring
  rw [hEq]
  have hNorm_ξ : ‖ξ₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp ξ₀.2
  have hNorm_c : ‖twoPointCenter b‖ ≤ 1 := by cases b <;> simp [twoPointCenter_def]
  have hNorm_sub : ‖ξ₀.1 - twoPointCenter b‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  refine ⟨by positivity, ?_⟩
  have hSq : ‖ξ₀.1 - twoPointCenter b‖ ^ 2 ≤ 2 ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (ξ₀.1 - twoPointCenter b)]) hNorm_sub
  linarith

/-- Uniform Bernoulli problem distribution `(1 / 2) • dirac false + (1 / 2) • dirac true` on
`Bool`. -/
def twoPointProbDist : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Definitional expansion of `twoPointProbDist`. -/
theorem twoPointProbDist_def :
    twoPointProbDist = (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true :=
  rfl

/-- `twoPointProbDist` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_twoPointProbDist : IsProbabilityMeasure twoPointProbDist := by
  constructor; simp [twoPointProbDist_def, ENNReal.inv_two_add_inv_two]

/-- Origin element `0 ∈ TwoPointInitBall`. -/
def twoPointOriginInit : TwoPointInitBall := ⟨0, by simp⟩

/-- Definitional expansion of `twoPointOriginInit`. -/
theorem twoPointOriginInit_def : (twoPointOriginInit : EuclideanSpace ℝ (Fin 1)) = 0 := rfl

private lemma log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4) := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hexp4 : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : (2 : ℝ) ^ 2 < (Real.exp (3 / 4)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.exp_pos (3 / 4)]) hexp
    have hmul : (Real.exp (3 / 4)) ^ 2 = Real.exp (3 / 2) := by rw [sq, ← Real.exp_add]; norm_num
    linarith
  rw [← Real.log_exp (3 / 2)]
  exact Real.log_lt_log (by norm_num) hexp4

/-- **Counterexample to the `8 * (N_F + N_0)` PAC-Bayes denominator**: on the concrete `1`-smooth,
`1`-strongly convex Euclidean quadratic family `twoPointQuadraticObj` with compactly supported
Dirac prior and posterior `P = Q = Measure.dirac 0` (`klDiv Q P = 0`), initial-state distribution
`D_0 = Measure.dirac twoPointOriginInit`, unclamped `[0, 1]` trajectory cost `twoPointAlgoCost`
(`C = 1`), sample sizes `N_F = 1` and `N_0 = 100`, inverse temperature `lam = 20`, and confidence
`δ = 1 / 4`, no measurable event `E` of probability at least `1 - δ = 3 / 4` can satisfy the
inequality with variance term `lam * C ^ 2 / (8 * (N_F + N_0))` (indeed, every measurable event on
which that inequality holds has probability at most `1 / 2`). -/
theorem counterexample_remark2_pacBayes_sum_denominator :
    let P : Measure ℝ := Measure.dirac 0
    let Q : Measure ℝ := Measure.dirac 0
    let D_F : Measure Bool := twoPointProbDist
    let D_0 : Measure TwoPointInitBall := Measure.dirac twoPointOriginInit
    let N_F : ℕ := 1
    let N_0 : ℕ := 100
    let C : ℝ := 1
    let lam : ℝ := 20
    let δ : ℝ := 1 / 4
    let μ : Measure ((Fin N_F → Bool) × (Fin N_0 → TwoPointInitBall)) :=
      (Measure.pi fun _ : Fin N_F ↦ D_F).prod (Measure.pi fun _ : Fin N_0 ↦ D_0)
    InformationTheory.klDiv Q P = 0 ∧
      (∀ b θ ξ₀, twoPointAlgoCost b θ ξ₀ ∈ Set.Icc 0 C) ∧
      (∀ E : Set ((Fin N_F → Bool) × (Fin N_0 → TwoPointInitBall)), MeasurableSet E →
        (∀ (Fs : Fin N_F → Bool) (ξs : Fin N_0 → TwoPointInitBall), (Fs, ξs) ∈ E →
          ∫ θ, populationAlgoRisk D_F D_0 twoPointAlgoCost θ ∂Q ≤
            ∫ θ, empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ ∂Q +
              lam * C ^ 2 / (8 * ((N_F : ℝ) + (N_0 : ℝ))) +
              ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam) →
        μ.real E ≤ 1 / 2) ∧
      ¬ ∃ E : Set ((Fin N_F → Bool) × (Fin N_0 → TwoPointInitBall)), MeasurableSet E ∧
        1 - δ ≤ μ.real E ∧
        ∀ (Fs : Fin N_F → Bool) (ξs : Fin N_0 → TwoPointInitBall), (Fs, ξs) ∈ E →
          ∫ θ, populationAlgoRisk D_F D_0 twoPointAlgoCost θ ∂Q ≤
            ∫ θ, empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ ∂Q +
              lam * C ^ 2 / (8 * ((N_F : ℝ) + (N_0 : ℝ))) +
              ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam := by
  intro P Q D_F D_0 N_F N_0 C lam δ μ
  have hkl : InformationTheory.klDiv Q P = 0 := by simp [P, Q]
  have hCost_false : twoPointAlgoCost false 0 twoPointOriginInit = 0 := by
    simp [twoPointAlgoCost_def, twoPointQuadraticObj_def, twoPointGradStep_def,
      twoPointCenter_def, twoPointOriginInit_def]
  have hCost_true : twoPointAlgoCost true 0 twoPointOriginInit = 1 / 4 := by
    rw [twoPointAlgoCost_def, twoPointQuadraticObj_def, norm_twoPointGradStep_sub_center]
    simp [twoPointCenter_def, twoPointOriginInit_def]; ring
  have hPop0 : populationAlgoRisk D_F D_0 twoPointAlgoCost 0 = 1 / 8 := by
    rw [populationAlgoRisk_def]
    have hD0 : ∀ b : Bool, (∫ ξ₀, twoPointAlgoCost b 0 ξ₀ ∂D_0) =
        twoPointAlgoCost b 0 twoPointOriginInit := fun b ↦
      integral_dirac' (fun ξ₀ ↦ twoPointAlgoCost b 0 ξ₀) twoPointOriginInit
        (measurable_comp_algoCost measurable_twoPointAlgoCost measurable_const measurable_const
          measurable_id').stronglyMeasurable
    simp_rw [hD0]
    have hInt_dirac : ∀ b₀ : Bool,
        Integrable (fun b : Bool ↦ twoPointAlgoCost b 0 twoPointOriginInit)
          ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b₀) := fun b₀ ↦
      (integrable_dirac (f := fun b : Bool ↦ twoPointAlgoCost b 0 twoPointOriginInit)
        (a := b₀) (by simp)).smul_measure (by simp)
    rw [show D_F = (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true from rfl,
      integral_add_measure (hInt_dirac false) (hInt_dirac true)]
    simp [integral_smul_measure, hCost_false, hCost_true]; norm_num
  have hUpper : ∀ E : Set ((Fin N_F → Bool) × (Fin N_0 → TwoPointInitBall)), MeasurableSet E →
      (∀ (Fs : Fin N_F → Bool) (ξs : Fin N_0 → TwoPointInitBall), (Fs, ξs) ∈ E →
        ∫ θ, populationAlgoRisk D_F D_0 twoPointAlgoCost θ ∂Q ≤
          ∫ θ, empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ ∂Q +
            lam * C ^ 2 / (8 * ((N_F : ℝ) + (N_0 : ℝ))) +
            ((InformationTheory.klDiv Q P).toReal + Real.log (1 / δ)) / lam) →
      μ.real E ≤ 1 / 2 := by
    intro E _hE hBound
    let BF : Set (Fin N_F → Bool) := Set.univ.pi fun _ ↦ {false}
    let B0 : Set (Fin N_0 → TwoPointInitBall) := Set.univ.pi fun _ ↦ {twoPointOriginInit}
    let B : Set ((Fin N_F → Bool) × (Fin N_0 → TwoPointInitBall)) := BF ×ˢ B0
    have hB_meas : MeasurableSet B :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton false).prod
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton twoPointOriginInit)
    have hμB_real : μ.real B = 1 / 2 := by
      have hμB : μ B = (2 : ℝ≥0∞)⁻¹ := by
        dsimp only [μ, B, BF, B0]
        rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
        have hDF_false : D_F {false} = (2 : ℝ≥0∞)⁻¹ := by simp [D_F, twoPointProbDist_def]
        have hD0_orig : D_0 {twoPointOriginInit} = 1 := by simp [D_0]
        simp [hDF_false, hD0_orig, N_F, N_0]
      rw [measureReal_def, hμB]; norm_num
    have hSub : E ⊆ Bᶜ := by
      rintro ⟨Fs, ξs⟩ hmem ⟨hFs, hξs⟩
      have hFs_eq : ∀ j : Fin N_F, Fs j = false := fun j ↦ hFs j (Set.mem_univ j)
      have hξs_eq : ∀ k : Fin N_0, ξs k = twoPointOriginInit := fun k ↦ hξs k (Set.mem_univ k)
      have hIne := hBound Fs ξs hmem
      have hQ_pop : ∫ θ, populationAlgoRisk D_F D_0 twoPointAlgoCost θ ∂Q = 1 / 8 := by
        simp [Q, hPop0]
      have hEmp0 : empiricalTwoSampleRisk twoPointAlgoCost Fs ξs 0 = 0 := by
        rw [empiricalTwoSampleRisk_def]; simp [hFs_eq, hξs_eq, hCost_false]
      have hQ_emp : ∫ θ, empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ ∂Q = 0 := by
        have hSm : StronglyMeasurable (fun θ : ℝ ↦
            empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ) :=
          (measurable_empiricalTwoSampleRisk_comp measurable_twoPointAlgoCost
            measurable_const measurable_id' measurable_const).stronglyMeasurable
        rw [show Q = Measure.dirac 0 from rfl, integral_dirac' _ 0 hSm, hEmp0]
      rw [hQ_pop, hQ_emp, hkl, ENNReal.toReal_zero, zero_add] at hIne
      have hlog4 : Real.log (1 / δ) < 3 / 2 := by simpa [δ] using log_four_lt_three_halves
      dsimp only [lam, C, N_F, N_0] at hIne
      norm_num at hIne; linarith
    calc μ.real E ≤ μ.real Bᶜ := measureReal_mono hSub
      _ = 1 - μ.real B := by rw [measureReal_compl hB_meas, probReal_univ]
      _ = 1 / 2 := by linarith
  refine ⟨hkl, twoPointAlgoCost_mem_Icc, hUpper, ?_⟩
  rintro ⟨E, hE_meas, hProb, hBound⟩
  have hle := hUpper E hE_meas hBound
  dsimp only [δ] at hProb; linarith

/-- Non-degenerate Euclidean witness for `pacBayes_two_sample_algoCost`: with non-Dirac Bernoulli
problem distribution `twoPointProbDist`, non-uniform parameter prior and posterior on `ℝ` satisfying
`0 < (klDiv Q P).toReal` and `klDiv Q P ≠ ⊤`, and unclamped `[0, 1]` quadratic trajectory cost,
all hypotheses of `pacBayes_two_sample_algoCost` hold simultaneously and yield a measurable event of
probability at least `3 / 4` on which the repaired two-sample PAC-Bayes inequality holds. -/
theorem exists_two_sample_pacBayes_euclidean_witness :
    ∃ (P Q : Measure ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      0 < (InformationTheory.klDiv Q P).toReal ∧ InformationTheory.klDiv Q P ≠ ⊤ ∧
      ∃ E : Set ((Fin 4 → Bool) × (Fin 4 → TwoPointInitBall)), MeasurableSet E ∧
        (3 / 4 : ℝ) ≤
          ((Measure.pi fun _ : Fin 4 ↦ twoPointProbDist).prod
            (Measure.pi fun _ : Fin 4 ↦ Measure.dirac twoPointOriginInit)).real E ∧
        ∀ (Fs : Fin 4 → Bool) (ξs : Fin 4 → TwoPointInitBall), (Fs, ξs) ∈ E →
          ∫ θ, populationAlgoRisk twoPointProbDist (Measure.dirac twoPointOriginInit)
              twoPointAlgoCost θ ∂Q ≤
            ∫ θ, empiricalTwoSampleRisk twoPointAlgoCost Fs ξs θ ∂Q +
              (4 : ℝ) * 1 ^ 2 / 8 * (1 / (4 : ℝ) + 1 / (4 : ℝ)) +
              ((InformationTheory.klDiv Q P).toReal + Real.log (1 / (1 / 4 : ℝ))) / 4 := by
  let P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  let hTilt : ℝ → ℝ := fun θ ↦ θ
  have hP_prob : IsProbabilityMeasure P := by
    constructor; simp [P, ENNReal.inv_two_add_inv_two]
  let Q : Measure ℝ := InformationTheory.expWeightsUpdate P 1 hTilt
  have hAbs : ∀ᵐ θ ∂P, |hTilt θ| ≤ 1 := by
    rw [ae_iff]; simp [P, hTilt]
  have hQ_prob : IsProbabilityMeasure Q :=
    InformationTheory.isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le measurable_id.aemeasurable
      hAbs 1
  have hkl_ne_top : InformationTheory.klDiv Q P ≠ ⊤ :=
    InformationTheory.klDiv_expWeightsUpdate_self_ne_top measurable_id.aemeasurable hAbs 1
  have hQ_ne_P : Q ≠ P := by
    intro hEq
    have hMeanEq : ∫ x : ℝ, x ∂Q = ∫ x : ℝ, x ∂P := by rw [hEq]
    have hP_eval : ∀ g : ℝ → ℝ, ∫ x, g x ∂P = (g 0 + g 1) / 2 := fun g ↦ by
      have hd : ∀ c : ℝ, Integrable g ((2 : ℝ≥0∞)⁻¹ • Measure.dirac c) := fun c ↦
        (integrable_dirac (f := g) (a := c) (by simp)).smul_measure (by simp)
      rw [show P = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 from rfl,
        integral_add_measure (hd 0) (hd 1)]
      simp [integral_smul_measure]; ring
    dsimp only [Q] at hMeanEq
    rw [InformationTheory.integral_expWeightsUpdate, hP_eval, hP_eval, hP_eval] at hMeanEq
    simp only [hTilt, smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at hMeanEq
    have hexp_pos : 0 < 1 + Real.exp (-1) := by positivity
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hDiv : (Real.exp (-1) / ((1 + Real.exp (-1)) / 2)) / 2 < 1 / 2 := by
      have h1 : Real.exp (-1) / ((1 + Real.exp (-1)) / 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  have hkl_pos : 0 < (InformationTheory.klDiv Q P).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hQ_ne_P (InformationTheory.klDiv_eq_zero_iff.mp h0)) hkl_ne_top
  obtain ⟨E, hE_meas, hE_prob, hE_bd⟩ :=
    pacBayes_two_sample_algoCost P twoPointProbDist (Measure.dirac twoPointOriginInit)
      (N_F := 4) (N_0 := 4) (by decide) (by decide) measurable_twoPointAlgoCost
      twoPointAlgoCost_mem_Icc (lam := 4) (by norm_num) (δ := 1 / 4) ⟨by norm_num, by norm_num⟩
  exact ⟨P, Q, hP_prob, hQ_prob, hkl_pos, hkl_ne_top, E, hE_meas, by linarith,
    fun Fs ξs hmem ↦ hE_bd Fs ξs hmem Q hkl_ne_top⟩

end EuclideanCounterexampleAndWitness

end Papers.arxiv_2508_00775
