module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19273.Defs
public import Papers.arxiv_2501_19273.MomentBounds

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Minimax Upper Bounds for Self-Consuming Distribution Estimation

Recursive linear-combination estimators, Euclidean-projected estimators, accumulated empirical
estimators, and finite-horizon $\ell_2^2$ and $\ell_1$ minimax upper bounds under self-consumption
(`self-consumption_final_arxiv.tex`, `arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `debiasedNextCoord`, `integral_debiasedNextCoord`, `integral_mul_debiasedNextCoord`,
  `integral_debiasedNextCoord_sub_sq`, `integral_debiasedNextCoord_sub_sq_eq_of_eq`: conditionally
  debiased next-batch coordinate estimator $\hat{P}_{1,(\mathrm{cond})}[j]$, its unbiasedness,
  orthogonality to $\hat{P}_0[j]$, and exact variance formula.
* `linearNextCoord`, `linearNextCoord_mem_simplex_of_schedule`, `integral_linearNextCoord`,
  `integral_linearNextCoord_sub_sq_le`, `integral_l2SqLoss_projectToStdSimplex_linearNextCoord_le`:
  optimal variance-weighted linear combination step, simplex membership under the schedule
  condition, one-step coordinatewise MSE reduction, and unconditional projected step bound.
* `linearSelfConsumingEst`, `projectedSelfConsumingEst`,
  `worstCaseL2SqRisk_linearSelfConsumingEst_le`, `worstCaseL1Risk_linearSelfConsumingEst_le`,
  `exists_sequential_estimator_worstCaseL2SqRisk_le`,
  `exists_sequential_estimator_worstCaseL1Risk_le`,
  `worstCaseL2SqRisk_projectedSelfConsumingEst_le`,
  `worstCaseL1Risk_projectedSelfConsumingEst_le`,
  `worstCaseL2SqRisk_projectedSelfConsumingEst_one_le`,
  `not_linearNextCoord_mem_simplex_of_schedule_violated`: recursive estimator sequences, Theorem 2
  $\ell_2^2$ and $\ell_1$ upper bounds, projected-estimator bounds, unconditional stage-1 projected
  bound, and schedule sharpness counterexample.
* `accumulatedEmpiricalStdSimplex`, `worstCaseL2SqRisk_accumulatedEmpirical_le`,
  `worstCaseL2SqRisk_accumulatedEmpirical_const_batch_le`: pooled empirical estimator across all
  batches up to stage $t$, Corollary 3 $\ell_2^2$ upper bound, and constant-batch $2 / m$ bound.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Lemma 9 (lines 514–522, proof lines 704–742):
  `debiasedNextCoord`, `integral_debiasedNextCoord`, `integral_mul_debiasedNextCoord`,
  `integral_debiasedNextCoord_sub_sq`, `integral_debiasedNextCoord_sub_sq_eq_of_eq`.
* Lemma 11 (lines 532–546) and Section IV-B (lines 286–289):
  `linearNextCoord`, `linearNextCoord_mem_simplex_of_schedule`, `integral_linearNextCoord`,
  `integral_linearNextCoord_sub_sq_le`, `integral_l2SqLoss_projectToStdSimplex_linearNextCoord_le`.
* Theorem 2 (lines 211–217, proof lines 549–553) and Section IV-B:
  `linearSelfConsumingEst`, `projectedSelfConsumingEst`,
  `worstCaseL2SqRisk_linearSelfConsumingEst_le`, `worstCaseL1Risk_linearSelfConsumingEst_le`,
  `exists_sequential_estimator_worstCaseL2SqRisk_le`,
  `exists_sequential_estimator_worstCaseL1Risk_le`,
  `worstCaseL2SqRisk_projectedSelfConsumingEst_le`,
  `worstCaseL1Risk_projectedSelfConsumingEst_le`,
  `worstCaseL2SqRisk_projectedSelfConsumingEst_one_le`,
  `not_linearNextCoord_mem_simplex_of_schedule_violated`.
* Corollary 3 (lines 221–226, proof lines 556–571):
  `accumulatedEmpiricalStdSimplex`, `worstCaseL2SqRisk_accumulatedEmpirical_le`,
  `worstCaseL2SqRisk_accumulatedEmpirical_const_batch_le`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-! ### 1. Conditionally Debiased Next-Batch Coordinate Estimator -/

private noncomputable def nextBatchKernel {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {k n_next : ℕ}
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    Kernel Ω (Fin n_next → Fin k) :=
  ⟨fun x ↦ MeasureTheory.Measure.pi fun _ : Fin n_next ↦
    TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x) α_next hα),
    measurable_of_finite _⟩

private instance instIsMarkovKernelNextBatchKernel {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {k n_next : ℕ}
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    IsMarkovKernel (nextBatchKernel (n_next := n_next) est₀ α_next hα p) where
  isProbabilityMeasure _ := by
    change MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.pi fun _ : Fin n_next ↦ TauCeti.Probability.categoricalMeasure _)
    infer_instance

/-- Conditionally debiased next-batch coordinate estimator
$\hat{P}_{1,(\mathrm{cond})}[j] = (\hat{p}_{\mathrm{emp}}(X_{\mathrm{next}})[j] -
(1 - \alpha_{\mathrm{next}}) \hat{P}_0[j]) / \alpha_{\mathrm{next}}$. -/
@[expose] noncomputable def debiasedNextCoord {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (α_next : ℝ)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) (j : Fin k) : ℝ :=
  (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
    (1 - α_next) * ((est₀ x_prev).weights j : ℝ)) / α_next

/-- Explicit formula for `debiasedNextCoord`. -/
theorem debiasedNextCoord_def {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (α_next : ℝ)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) (j : Fin k) :
    debiasedNextCoord est₀ α_next x_prev x_next j =
      (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
        (1 - α_next) * ((est₀ x_prev).weights j : ℝ)) / α_next := rfl

/-- Conditional unbiasedness of `debiasedNextCoord` given `x_prev` when `0 < n_next` and
`0 < α_next`. -/
theorem integral_debiasedNextCoord_inner {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (hn : 0 < n_next) (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) {α_next : ℝ}
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α_next)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (x_prev : Ω) (j : Fin k) :
    ∫ x_next, debiasedNextCoord est₀ α_next x_prev x_next j
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) =
      (p.weights j : ℝ) := by
  let ν := MeasureTheory.Measure.pi fun _ : Fin n_next ↦
    TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)
  have hfun : (fun x_next : Fin n_next → Fin k ↦
      debiasedNextCoord est₀ α_next x_prev x_next j) =
      fun x_next ↦ (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
        (1 - α_next) * ((est₀ x_prev).weights j : ℝ)) / α_next := rfl
  rw [hfun, MeasureTheory.integral_div,
    MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    integral_batchEmpiricalStdSimplex hn (mixStdSimplex p (est₀ x_prev) α_next hα) j,
    coe_weights_mixStdSimplex, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
    one_smul]
  field_simp [hα_pos.ne']; ring

/-- Unconditional unbiasedness of `debiasedNextCoord` when `est₀` is unbiased. -/
theorem integral_debiasedNextCoord {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ}
    [NeZero k] (hn : 0 < n_next) {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {α_next : ℝ}
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α_next)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    ∫ x_prev, ∫ x_next, debiasedNextCoord est₀ α_next x_prev x_next j
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ =
      (p.weights j : ℝ) := by
  simp_rw [integral_debiasedNextCoord_inner hn est₀ hα hα_pos p _ j]
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Zero cross-covariance between `est₀` and `debiasedNextCoord`:
$\mathbb{E}[\hat{P}_0[j] \hat{P}_{1,(\mathrm{cond})}[j]] = p[j]^2$. -/
theorem integral_mul_debiasedNextCoord {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : MeasureTheory.Measure Ω} {k n_next : ℕ} [NeZero k] (hn : 0 < n_next)
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {α_next : ℝ}
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α_next)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k)
    (hunbiased : ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ)) :
    ∫ x_prev, ∫ x_next,
        ((est₀ x_prev).weights j : ℝ) * debiasedNextCoord est₀ α_next x_prev x_next j
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ =
      (p.weights j : ℝ) ^ 2 := by
  have hinner : ∀ x_prev : Ω,
      (∫ x_next, ((est₀ x_prev).weights j : ℝ) * debiasedNextCoord est₀ α_next x_prev x_next j
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))) =
      ((est₀ x_prev).weights j : ℝ) * (p.weights j : ℝ) := by
    intro x_prev
    rw [MeasureTheory.integral_const_mul,
      integral_debiasedNextCoord_inner hn est₀ hα hα_pos p x_prev j]
  simp_rw [hinner, MeasureTheory.integral_mul_const, hunbiased]
  ring

/-- Exact variance identity for `debiasedNextCoord`:
$\mathbb{E}[(\hat{P}_{1,(\mathrm{cond})}[j] - p[j])^2] =
(p[j](1 - p[j]) - (1 - \alpha_{\mathrm{next}})^2 \mathbb{E}[(\hat{P}_0[j] - p[j])^2]) /
(n_{\mathrm{next}} \alpha_{\mathrm{next}}^2)$. -/
theorem integral_debiasedNextCoord_sub_sq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ₀ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ} [NeZero k] (hn : 0 < n_next)
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {α_next : ℝ}
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α_next)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k)
    (hunbiased : ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ)) :
    ∫ x_prev, ∫ x_next,
        (debiasedNextCoord est₀ α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ =
      ((p.weights j : ℝ) * (1 - (p.weights j : ℝ)) -
        (1 - α_next) ^ 2 *
          ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 ∂μ₀) /
        ((n_next : ℝ) * α_next ^ 2) := by
  have hn_pos : (0 : ℝ) < (n_next : ℝ) := Nat.cast_pos.mpr hn
  have hinner : ∀ x_prev : Ω,
      (∫ x_next, (debiasedNextCoord est₀ α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))) =
      (((p.weights j : ℝ) * (1 - (p.weights j : ℝ)) +
          (1 - α_next) * (1 - 2 * (p.weights j : ℝ)) *
            (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ))) -
        (1 - α_next) ^ 2 * (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2) /
        ((n_next : ℝ) * α_next ^ 2) := by
    intro x_prev
    let q := mixStdSimplex p (est₀ x_prev) α_next hα
    have hdiff : (fun x_next : Fin n_next → Fin k ↦
        (debiasedNextCoord est₀ α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2) =
        fun x_next ↦ (((batchEmpiricalStdSimplex x_next).weights j : ℝ) - (q.weights j : ℝ)) ^ 2 /
          α_next ^ 2 := by
      ext x_next
      rw [debiasedNextCoord_def, coe_weights_mixStdSimplex]
      have hid : (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
          (1 - α_next) * ((est₀ x_prev).weights j : ℝ)) / α_next - (p.weights j : ℝ) =
          (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
            (α_next * (p.weights j : ℝ) + (1 - α_next) * ((est₀ x_prev).weights j : ℝ))) /
            α_next := by
        field_simp [hα_pos.ne']; ring
      rw [hid, div_pow]
    rw [hdiff, MeasureTheory.integral_div, integral_sub_sq_batchEmpiricalStdSimplex hn q j]
    have hq_expand : (q.weights j : ℝ) * (1 - (q.weights j : ℝ)) =
        (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) +
          (1 - α_next) * (1 - 2 * (p.weights j : ℝ)) *
            (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) -
          (1 - α_next) ^ 2 * (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 := by
      rw [coe_weights_mixStdSimplex]; ring
    rw [hq_expand, div_div]
  simp_rw [hinner]
  have hzero : ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ∂μ₀ = 0 := by
    rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite, hunbiased,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
  rw [MeasureTheory.integral_div,
    MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, hzero, mul_zero, add_zero,
    MeasureTheory.integral_const_mul]

/-- Exact paper formula (eq. (18)) when `est₀` has coordinatewise variance
$\eta \cdot p[j](1 - p[j])$. -/
theorem integral_debiasedNextCoord_sub_sq_eq_of_eq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ₀ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ} [NeZero k] (hn : 0 < n_next)
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {α_next η : ℝ}
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (hα_pos : 0 < α_next)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k)
    (hunbiased : ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ))
    (hvar : ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 ∂μ₀ =
      η * ((p.weights j : ℝ) * (1 - (p.weights j : ℝ)))) :
    ∫ x_prev, ∫ x_next,
        (debiasedNextCoord est₀ α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ =
      ((p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / ((n_next : ℝ) * α_next ^ 2)) *
        (1 - (1 - α_next) ^ 2 * η) := by
  rw [integral_debiasedNextCoord_sub_sq hn hα hα_pos p j hunbiased, hvar]
  ring

/-! ### 2. One-Step Variance-Weighted Linear Combination & Simplex Projection -/

/-- Optimal linear combination coordinate update from Lemma 11:
$\hat{p}_1[j] = \hat{P}_0[j] + \frac{n_{\mathrm{next}} \alpha_{\mathrm{next}}}{S_{\mathrm{prev}} +
n_{\mathrm{next}} \alpha_{\mathrm{next}}^2} (\hat{p}_{\mathrm{emp}}(X_{\mathrm{next}})[j] -
\hat{P}_0[j])$. -/
@[expose] noncomputable def linearNextCoord {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (S_prev α_next : ℝ)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) (j : Fin k) : ℝ :=
  ((est₀ x_prev).weights j : ℝ) +
    ((n_next : ℝ) * α_next / (S_prev + (n_next : ℝ) * α_next ^ 2)) *
      (((batchEmpiricalStdSimplex x_next).weights j : ℝ) - ((est₀ x_prev).weights j : ℝ))

/-- Explicit formula for `linearNextCoord`. -/
theorem linearNextCoord_def {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (S_prev α_next : ℝ)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) (j : Fin k) :
    linearNextCoord est₀ S_prev α_next x_prev x_next j =
      ((est₀ x_prev).weights j : ℝ) +
        ((n_next : ℝ) * α_next / (S_prev + (n_next : ℝ) * α_next ^ 2)) *
          (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
            ((est₀ x_prev).weights j : ℝ)) := rfl

/-- The coordinates of `linearNextCoord` always sum to `1`. -/
theorem sum_linearNextCoord {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) (S_prev α_next : ℝ)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) :
    ∑ j : Fin k, linearNextCoord est₀ S_prev α_next x_prev x_next j = 1 := by
  simp only [linearNextCoord_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, (est₀ x_prev).sum_coe_weights,
    (batchEmpiricalStdSimplex x_next).sum_coe_weights, sub_self, mul_zero, add_zero]

/-- Under the schedule condition $n_{\mathrm{next}} \alpha_{\mathrm{next}} \le S_{\mathrm{prev}} +
n_{\mathrm{next}} \alpha_{\mathrm{next}}^2$ (`0 < S_prev`, `0 ≤ α_next`), every coordinate of
`linearNextCoord` is nonnegative. -/
theorem linearNextCoord_nonneg_of_schedule {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) {S_prev α_next : ℝ}
    (hS : 0 < S_prev) (hα0 : 0 ≤ α_next)
    (hsched : (n_next : ℝ) * α_next ≤ S_prev + (n_next : ℝ) * α_next ^ 2)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) (j : Fin k) :
    0 ≤ linearNextCoord est₀ S_prev α_next x_prev x_next j := by
  let w := (n_next : ℝ) * α_next / (S_prev + (n_next : ℝ) * α_next ^ 2)
  have hden : 0 < S_prev + (n_next : ℝ) * α_next ^ 2 := by positivity
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (Nat.cast_nonneg n_next) hα0) hden.le
  have hw1 : w ≤ 1 := (div_le_one hden).mpr hsched
  have hid : linearNextCoord est₀ S_prev α_next x_prev x_next j =
      (1 - w) * ((est₀ x_prev).weights j : ℝ) +
        w * ((batchEmpiricalStdSimplex x_next).weights j : ℝ) := by
    dsimp [linearNextCoord, w]; ring
  rw [hid]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (NNReal.coe_nonneg _))
    (mul_nonneg hw0 (NNReal.coe_nonneg _))

/-- Under the schedule condition, `linearNextCoord` lies directly in the real standard simplex. -/
theorem linearNextCoord_mem_simplex_of_schedule {Ω : Type*} {k n_next : ℕ} [NeZero k]
    (est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)) {S_prev α_next : ℝ}
    (hS : 0 < S_prev) (hα0 : 0 ≤ α_next)
    (hsched : (n_next : ℝ) * α_next ≤ S_prev + (n_next : ℝ) * α_next ^ 2)
    (x_prev : Ω) (x_next : Fin n_next → Fin k) :
    linearNextCoord est₀ S_prev α_next x_prev x_next ∈
      {v : Fin k → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1} :=
  ⟨linearNextCoord_nonneg_of_schedule est₀ hS hα0 hsched x_prev x_next,
   sum_linearNextCoord est₀ S_prev α_next x_prev x_next⟩

/-- Unbiasedness of `linearNextCoord` for any `n_next : ℕ`, `α_next ∈ [0, 1]`, and `0 < S_prev`. -/
theorem integral_linearNextCoord {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ₀ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ} [NeZero k]
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {S_prev α_next : ℝ}
    (_hS : 0 < S_prev) (hα : α_next ∈ Set.Icc (0 : ℝ) 1)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k)
    (hunbiased : ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ)) :
    ∫ x_prev, ∫ x_next, linearNextCoord est₀ S_prev α_next x_prev x_next j
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ =
      (p.weights j : ℝ) := by
  let w := (n_next : ℝ) * α_next / (S_prev + (n_next : ℝ) * α_next ^ 2)
  rcases Nat.eq_zero_or_pos n_next with rfl | hn
  · have hw : w = 0 := by simp [w]
    have hfun : ∀ (x_prev : Ω) (x_next : Fin 0 → Fin k),
        linearNextCoord est₀ S_prev α_next x_prev x_next j = ((est₀ x_prev).weights j : ℝ) := by
      intro x_prev x_next; rw [linearNextCoord_def]; change _ + w * _ = _; simp [hw]
    simp_rw [hfun, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    exact hunbiased
  · have hinner : ∀ x_prev : Ω,
        (∫ x_next, linearNextCoord est₀ S_prev α_next x_prev x_next j
          ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
            TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))) =
        ((est₀ x_prev).weights j : ℝ) +
          w * α_next * ((p.weights j : ℝ) - ((est₀ x_prev).weights j : ℝ)) := by
      intro x_prev
      have hfun : (fun x_next : Fin n_next → Fin k ↦
          linearNextCoord est₀ S_prev α_next x_prev x_next j) =
          fun x_next ↦ ((est₀ x_prev).weights j : ℝ) +
            w * (((batchEmpiricalStdSimplex x_next).weights j : ℝ) -
              ((est₀ x_prev).weights j : ℝ)) := rfl
      rw [hfun, MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite,
        integral_batchEmpiricalStdSimplex hn (mixStdSimplex p (est₀ x_prev) α_next hα) j,
        coe_weights_mixStdSimplex, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
        one_smul]
      ring
    simp_rw [hinner]
    rw [MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite,
      hunbiased, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    ring

/-- One-step coordinatewise MSE bound (Lemma 11): for ANY
`n_next : ℕ`, `α_next ∈ [0, 1]`, and `0 < S_prev` (without requiring the schedule condition), if
`est₀` is unbiased with coordinatewise MSE `≤ p[j](1 - p[j]) / S_prev`, then `linearNextCoord` has
coordinatewise MSE `≤ p[j](1 - p[j]) / (S_prev + n_next * α_next ^ 2)`. -/
theorem integral_linearNextCoord_sub_sq_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ₀ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ} [NeZero k]
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {S_prev α_next : ℝ}
    (hS : 0 < S_prev) (hα : α_next ∈ Set.Icc (0 : ℝ) 1)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k)
    (hunbiased : ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ))
    (hmse : ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 ∂μ₀ ≤
      (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / S_prev) :
    ∫ x_prev, ∫ x_next,
        (linearNextCoord est₀ S_prev α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ ≤
      (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / (S_prev + (n_next : ℝ) * α_next ^ 2) := by
  rcases Nat.eq_zero_or_pos n_next with rfl | hn
  · have hfun : ∀ (x_prev : Ω) (x_next : Fin 0 → Fin k),
        (linearNextCoord est₀ S_prev α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2 =
          (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 := by
      intro x_prev x_next; simp [linearNextCoord_def]
    simp_rw [hfun, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    simpa using hmse
  · rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · have hfun : ∀ (x_prev : Ω) (x_next : Fin n_next → Fin k),
          (linearNextCoord est₀ S_prev 0 x_prev x_next j - (p.weights j : ℝ)) ^ 2 =
            (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 := by
        intro x_prev x_next; simp [linearNextCoord_def]
      simp_rw [hfun, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      simpa using hmse
    · let κ := nextBatchKernel (n_next := n_next) est₀ α_next hα p
      let P := μ₀ ⊗ₘ κ
      let Y₀ : Ω × (Fin n_next → Fin k) → ℝ := fun z ↦ ((est₀ z.1).weights j : ℝ)
      let Y₁ : Ω × (Fin n_next → Fin k) → ℝ :=
        fun z ↦ debiasedNextCoord est₀ α_next z.1 z.2 j
      let θ : ℝ := (p.weights j : ℝ)
      let D : ℝ := S_prev + (n_next : ℝ) * α_next ^ 2
      let a₀ : ℝ := S_prev / D
      let a₁ : ℝ := ((n_next : ℝ) * α_next ^ 2) / D
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have ha_sum : a₀ + a₁ = 1 := by dsimp [a₀, a₁, D]; field_simp [hD_pos.ne']
      have hcomb : ∀ z : Ω × (Fin n_next → Fin k),
          linearNextCoord est₀ S_prev α_next z.1 z.2 j = a₀ * Y₀ z + a₁ * Y₁ z := by
        intro z
        dsimp [linearNextCoord, debiasedNextCoord, Y₀, Y₁, a₀, a₁, D]
        field_simp [hD_pos.ne', hα_pos.ne']; ring
      have hY₀_mean : ∫ z, Y₀ z ∂P = θ := by
        rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
        simp_rw [Y₀, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
        exact hunbiased
      have hY₁_mean : ∫ z, Y₁ z ∂P = θ := by
        rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
        exact integral_debiasedNextCoord hn hα hα_pos p j
      have h_prod : ∫ z, Y₀ z * Y₁ z ∂P = θ ^ 2 := by
        rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
        exact integral_mul_debiasedNextCoord hn hα hα_pos p j hunbiased
      have hV₀ : ∫ z, (Y₀ z - θ) ^ 2 ∂P =
          ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - θ) ^ 2 ∂μ₀ := by
        rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
        simp_rw [Y₀, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
      have hV₁ : ∫ z, (Y₁ z - θ) ^ 2 ∂P =
          (θ * (1 - θ) - (1 - α_next) ^ 2 * ∫ z, (Y₀ z - θ) ^ 2 ∂P) /
            ((n_next : ℝ) * α_next ^ 2) := by
        rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite, hV₀]
        exact integral_debiasedNextCoord_sub_sq hn hα hα_pos p j hunbiased
      have hint_eq : (∫ x_prev, ∫ x_next,
          (linearNextCoord est₀ S_prev α_next x_prev x_next j - θ) ^ 2
            ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
              TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))
            ∂μ₀) =
          a₀ ^ 2 * (∫ z, (Y₀ z - θ) ^ 2 ∂P) + a₁ ^ 2 * (∫ z, (Y₁ z - θ) ^ 2 ∂P) := by
        have h1 : (∫ x_prev, ∫ x_next,
            (linearNextCoord est₀ S_prev α_next x_prev x_next j - θ) ^ 2
              ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
                TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))
              ∂μ₀) = ∫ z, (a₀ * Y₀ z + a₁ * Y₁ z - θ) ^ 2 ∂P := by
          rw [MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x_prev ↦ ?_)
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x_next ↦ ?_)
          change (linearNextCoord est₀ S_prev α_next x_prev x_next j - θ) ^ 2 = _
          rw [hcomb (x_prev, x_next)]
        rw [h1, fintype_integral_linear_comb_sub_sq hY₀_mean hY₁_mean h_prod a₀ a₁, ha_sum]
        ring
      rw [hint_eq, hV₁]
      let V₀ := ∫ z, (Y₀ z - θ) ^ 2 ∂P
      let C := S_prev ^ 2 - (n_next : ℝ) * α_next ^ 2 * (1 - α_next) ^ 2
      have hna_pos : 0 < (n_next : ℝ) * α_next ^ 2 := by positivity
      have halg : a₀ ^ 2 * V₀ +
          a₁ ^ 2 * ((θ * (1 - θ) - (1 - α_next) ^ 2 * V₀) / ((n_next : ℝ) * α_next ^ 2)) =
          (C * V₀ + (n_next : ℝ) * α_next ^ 2 * (θ * (1 - θ))) / D ^ 2 := by
        dsimp [a₀, a₁, C]
        field_simp [hD_pos.ne', hna_pos.ne']; ring
      change a₀ ^ 2 * V₀ +
        a₁ ^ 2 * ((θ * (1 - θ) - (1 - α_next) ^ 2 * V₀) / ((n_next : ℝ) * α_next ^ 2)) ≤
        θ * (1 - θ) / D
      rw [halg, div_le_div_iff₀ (sq_pos_of_pos hD_pos) hD_pos]
      have hθ_nonneg : 0 ≤ θ * (1 - θ) :=
        mul_nonneg (NNReal.coe_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one j))
      have hCV₀ : C * V₀ ≤ S_prev * (θ * (1 - θ)) := by
        rcases le_total 0 C with hC | hC
        · have hV₀_le : V₀ ≤ θ * (1 - θ) / S_prev := by
            dsimp only [V₀, θ]
            rw [hV₀]
            exact hmse
          have hC_le : C ≤ S_prev ^ 2 := sub_le_self _ (by positivity)
          calc
            C * V₀ ≤ C * (θ * (1 - θ) / S_prev) := mul_le_mul_of_nonneg_left hV₀_le hC
            _ ≤ S_prev ^ 2 * (θ * (1 - θ) / S_prev) :=
              mul_le_mul_of_nonneg_right hC_le (div_nonneg hθ_nonneg hS.le)
            _ = S_prev * (θ * (1 - θ)) := by field_simp [hS.ne']
        · have hV₀_nonneg : 0 ≤ V₀ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
          exact (mul_nonpos_of_nonpos_of_nonneg hC hV₀_nonneg).trans (mul_nonneg hS.le hθ_nonneg)
      have hnum : C * V₀ + (n_next : ℝ) * α_next ^ 2 * (θ * (1 - θ)) ≤ D * (θ * (1 - θ)) := by
        dsimp [D]; linarith
      calc
        (C * V₀ + (n_next : ℝ) * α_next ^ 2 * (θ * (1 - θ))) * D ≤
            (D * (θ * (1 - θ))) * D := mul_le_mul_of_nonneg_right hnum hD_pos.le
        _ = θ * (1 - θ) * D ^ 2 := by ring

/-- Unconditional one-step $\ell_2^2$ risk bound for Euclidean simplex projection
`projectToStdSimplex (linearNextCoord ...)` (Section IV-B, lines 286–289): holds for ANY
`(n_next, α_next)` without requiring the schedule condition. -/
theorem integral_l2SqLoss_projectToStdSimplex_linearNextCoord_le {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ₀ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ₀] {k n_next : ℕ} [NeZero k]
    {est₀ : Ω → Convexity.StdSimplex ℝ≥0 (Fin k)} {S_prev α_next : ℝ}
    (hS : 0 < S_prev) (hα : α_next ∈ Set.Icc (0 : ℝ) 1)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k))
    (hunbiased : ∀ j : Fin k, ∫ x_prev, ((est₀ x_prev).weights j : ℝ) ∂μ₀ = (p.weights j : ℝ))
    (hmse : ∀ j : Fin k,
      ∫ x_prev, (((est₀ x_prev).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 ∂μ₀ ≤
        (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / S_prev) :
    ∫ x_prev, ∫ x_next,
        l2SqLoss (projectToStdSimplex (linearNextCoord est₀ S_prev α_next x_prev x_next)) p
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀ ≤
      (∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) /
        (S_prev + (n_next : ℝ) * α_next ^ 2) := by
  calc
    ∫ x_prev, ∫ x_next,
        l2SqLoss (projectToStdSimplex (linearNextCoord est₀ S_prev α_next x_prev x_next)) p
        ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
          TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα)) ∂μ₀
      ≤ ∫ x_prev, ∫ x_next,
          (∑ j : Fin k, (linearNextCoord est₀ S_prev α_next x_prev x_next j -
            (p.weights j : ℝ)) ^ 2)
          ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
            TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))
          ∂μ₀ := by
        refine MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite fun x_prev ↦ ?_
        exact MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite fun x_next ↦
          sum_sq_projectToStdSimplex_sub_le (linearNextCoord est₀ S_prev α_next x_prev x_next) p
    _ = ∑ j : Fin k, ∫ x_prev, ∫ x_next,
          (linearNextCoord est₀ S_prev α_next x_prev x_next j - (p.weights j : ℝ)) ^ 2
          ∂(MeasureTheory.Measure.pi fun _ : Fin n_next ↦
            TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est₀ x_prev) α_next hα))
          ∂μ₀ := by
        simp_rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
    _ ≤ ∑ j : Fin k,
          (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / (S_prev + (n_next : ℝ) * α_next ^ 2) :=
        Finset.sum_le_sum fun j _ ↦
          integral_linearNextCoord_sub_sq_le hS hα p j (hunbiased j) (hmse j)
    _ = (∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) /
          (S_prev + (n_next : ℝ) * α_next ^ 2) :=
        (Finset.sum_div _ _ _).symm

/-! ### 3. Recursive Linear-Combination and Projected Estimators (Theorem 2) -/

/-- Construct a `Convexity.StdSimplex ℝ≥0 (Fin k)` from a nonnegative coordinate vector summing to
`1` (defaulting to `uniformStdSimplex k` otherwise). -/
@[expose] noncomputable def stdSimplexOfNonnegSumOne {k : ℕ} [NeZero k] (v : Fin k → ℝ) :
    Convexity.StdSimplex ℝ≥0 (Fin k) :=
  if hv : (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 then
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦ Real.toNNReal (v j)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
        refine NNReal.coe_injective ?_
        rw [NNReal.coe_sum, NNReal.coe_one, ← hv.2]
        exact Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal (v j) (hv.1 j) }
  else uniformStdSimplex k

/-- When `v` has nonnegative coordinates summing to `1`, `stdSimplexOfNonnegSumOne v` preserves
every coordinate `v j`. -/
theorem coe_weights_stdSimplexOfNonnegSumOne {k : ℕ} [NeZero k] {v : Fin k → ℝ}
    (hv : v ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}) (j : Fin k) :
    ((stdSimplexOfNonnegSumOne v).weights j : ℝ) = v j := by
  have hv' : (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 := hv
  rw [stdSimplexOfNonnegSumOne, dite_eq_left hv']
  simp [Real.coe_toNNReal (v j) (hv'.1 j)]

/-- Recursive linear-combination estimator sequence from Theorem 2:
uses `batchEmpiricalStdSimplex` at stage `0` and updates via `linearNextCoord` with effective
sample size $S_{t} = \sum_{i=0}^t n_i \alpha_i^2$. -/
@[expose] noncomputable def linearSelfConsumingEst (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k] :
    (t : ℕ) → StageEstimator n k t
  | 0, x => batchEmpiricalStdSimplex (historyZeroMeasurableEquiv x)
  | t + 1, x =>
      let S_prev := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2
      stdSimplexOfNonnegSumOne
        (linearNextCoord (linearSelfConsumingEst n α k t) S_prev (α (t + 1))
          (historyInit x) (historyLast x))

/-- Stage-`0` unfolding of `linearSelfConsumingEst`. -/
theorem linearSelfConsumingEst_zero (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (x : SampleHistory n k 0) :
    linearSelfConsumingEst n α k 0 x =
      batchEmpiricalStdSimplex (historyZeroMeasurableEquiv x) := rfl

/-- Stage-`(t + 1)` unfolding of `linearSelfConsumingEst`. -/
theorem linearSelfConsumingEst_succ (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k] (t : ℕ)
    (x : SampleHistory n k (t + 1)) :
    linearSelfConsumingEst n α k (t + 1) x =
      stdSimplexOfNonnegSumOne
        (linearNextCoord (linearSelfConsumingEst n α k t)
          (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) (α (t + 1))
          (historyInit x) (historyLast x)) := rfl

/-- Under the stage-`(t + 1)` schedule condition, `linearSelfConsumingEst` agrees coordinatewise
with `linearNextCoord`. -/
theorem coe_weights_linearSelfConsumingEst_succ (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k] (t : ℕ)
    (hS : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) (hα0 : 0 ≤ α (t + 1))
    (hsched : (n (t + 1) : ℝ) * α (t + 1) ≤
      ∑ i ∈ Finset.range (t + 2), (n i : ℝ) * α i ^ 2)
    (x : SampleHistory n k (t + 1)) (j : Fin k) :
    ((linearSelfConsumingEst n α k (t + 1) x).weights j : ℝ) =
      linearNextCoord (linearSelfConsumingEst n α k t)
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) (α (t + 1))
        (historyInit x) (historyLast x) j := by
  rw [linearSelfConsumingEst_succ]
  have hsched' : (n (t + 1) : ℝ) * α (t + 1) ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) + (n (t + 1) : ℝ) * α (t + 1) ^ 2 := by
    rwa [Finset.sum_range_succ] at hsched
  exact coe_weights_stdSimplexOfNonnegSumOne
    (linearNextCoord_mem_simplex_of_schedule _ hS hα0 hsched' _ _) j

/-- Euclidean-projected recursive estimator sequence (Section IV-B, lines 286–289): applies
`projectToStdSimplex` at every recursive step so outputs remain valid distributions for all
schedules `(n, α)`. -/
@[expose] noncomputable def projectedSelfConsumingEst (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k] :
    (t : ℕ) → StageEstimator n k t
  | 0, x => batchEmpiricalStdSimplex (historyZeroMeasurableEquiv x)
  | t + 1, x =>
      let S_prev := ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2
      projectToStdSimplex
        (linearNextCoord (projectedSelfConsumingEst n α k t) S_prev (α (t + 1))
          (historyInit x) (historyLast x))

/-- Stage-`0` unfolding of `projectedSelfConsumingEst`. -/
theorem projectedSelfConsumingEst_zero (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (x : SampleHistory n k 0) :
    projectedSelfConsumingEst n α k 0 x =
      batchEmpiricalStdSimplex (historyZeroMeasurableEquiv x) := rfl

/-- Stage-`(t + 1)` unfolding of `projectedSelfConsumingEst`. -/
theorem projectedSelfConsumingEst_succ (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k] (t : ℕ)
    (x : SampleHistory n k (t + 1)) :
    projectedSelfConsumingEst n α k (t + 1) x =
      projectToStdSimplex
        (linearNextCoord (projectedSelfConsumingEst n α k t)
          (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) (α (t + 1))
          (historyInit x) (historyLast x)) := rfl

/-- When the schedule condition holds through stage `t`, `projectedSelfConsumingEst` coincides
identically with `linearSelfConsumingEst`. -/
theorem projectedSelfConsumingEst_eq_linearSelfConsumingEst (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    [NeZero k] (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    projectedSelfConsumingEst n α k t = linearSelfConsumingEst n α k t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext x : 1
    ext j : 2
    refine NNReal.coe_injective ?_
    rw [projectedSelfConsumingEst_succ,
      ih (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
        (fun i hi₁ hi₂ ↦ hsched i hi₁ (Nat.le_succ_of_le hi₂))]
    have hS : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
      have h0 : 0 < (n 0 : ℝ) * α 0 ^ 2 := by rw [hα0]; positivity
      have hle : (n 0 : ℝ) * α 0 ^ 2 ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (n i : ℝ) * α i ^ 2)
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos t))
      linarith
    have hsched_next : (n (t + 1) : ℝ) * α (t + 1) ≤
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) + (n (t + 1) : ℝ) * α (t + 1) ^ 2 := by
      have h1 := hsched (t + 1) (Nat.succ_pos t) le_rfl
      rwa [Finset.sum_range_succ] at h1
    rw [projectToStdSimplex_weights_of_mem
        (linearNextCoord_mem_simplex_of_schedule _ hS
          (hα (t + 1) (Nat.succ_pos t) le_rfl).1 hsched_next _ _) j,
      coe_weights_linearSelfConsumingEst_succ n α k t hS
        (hα (t + 1) (Nat.succ_pos t) le_rfl).1 (hsched (t + 1) (Nat.succ_pos t) le_rfl) x j]

/-- Inductive unbiasedness and coordinatewise MSE bound for `linearSelfConsumingEst`. -/
theorem integral_linearSelfConsumingEst_and_sub_sq_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    (∫ x, ((linearSelfConsumingEst n α k t x).weights j : ℝ)
        ∂selfConsumingMeasure n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) p =
      (p.weights j : ℝ)) ∧
    (∫ x, (((linearSelfConsumingEst n α k t x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2
        ∂selfConsumingMeasure n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) p ≤
      (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) /
        ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) := by
  induction t with
  | zero =>
    have hS0 : ∑ i ∈ Finset.range 1, (n i : ℝ) * α i ^ 2 = (n 0 : ℝ) := by simp [hα0]
    refine ⟨?_, ?_⟩
    · rw [integral_selfConsumingMeasure_zero]
      exact integral_batchEmpiricalStdSimplex hn0 p j
    · rw [integral_selfConsumingMeasure_zero, hS0]
      exact (integral_sub_sq_batchEmpiricalStdSimplex hn0 p j).le
  | succ t ih =>
    have hα_prev : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)
    have hsched_prev : ∀ i, 1 ≤ i → i ≤ t →
        (n i : ℝ) * α i ≤ ∑ r ∈ Finset.range (i + 1), (n r : ℝ) * α r ^ 2 :=
      fun i hi₁ hi₂ ↦ hsched i hi₁ (Nat.le_succ_of_le hi₂)
    obtain ⟨hunb_prev, hmse_prev⟩ := ih hα_prev hsched_prev
    have hS : 0 < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
      have h0 : 0 < (n 0 : ℝ) * α 0 ^ 2 := by rw [hα0]; positivity
      have hle : (n 0 : ℝ) * α 0 ^ 2 ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (n i : ℝ) * α i ^ 2)
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos t))
      linarith
    have hα_next := hα (t + 1) (Nat.succ_pos t) le_rfl
    have hsched_next := hsched (t + 1) (Nat.succ_pos t) le_rfl
    have hw_eq : ∀ z : SampleHistory n k t × (Fin (n (t + 1)) → Fin k),
        ((linearSelfConsumingEst n α k (t + 1)
          (historySplitMeasurableEquiv.symm z)).weights j : ℝ) =
          linearNextCoord (linearSelfConsumingEst n α k t)
            (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) (α (t + 1)) z.1 z.2 j := by
      intro z
      rw [coe_weights_linearSelfConsumingEst_succ n α k t hS hα_next.1 hsched_next]
      simp [linearNextCoord_def]
    refine ⟨?_, ?_⟩
    · rw [integral_selfConsumingMeasure_succ]
      simp_rw [hw_eq]
      exact integral_linearNextCoord hS hα_next p j hunb_prev
    · rw [integral_selfConsumingMeasure_succ, Finset.sum_range_succ]
      simp_rw [hw_eq]
      exact integral_linearNextCoord_sub_sq_le hS hα_next p j hunb_prev hmse_prev

/-- Theorem 2 (eq. (3)): worst-case
$\ell_2^2$ risk upper bound for `linearSelfConsumingEst`. -/
theorem worstCaseL2SqRisk_linearSelfConsumingEst_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    worstCaseL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1)
        (linearSelfConsumingEst n α k t) ≤
      (1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
  refine (worstCaseL2SqRisk_le_iff n α t hα _ _).mpr fun p ↦ ?_
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  calc
    ∫ x, l2SqLoss (linearSelfConsumingEst n α k t x) p
        ∂selfConsumingMeasure n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) p
      = ∑ j : Fin k, ∫ x,
          (((linearSelfConsumingEst n α k t x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2
          ∂selfConsumingMeasure n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1) p :=
        MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite
    _ ≤ ∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) /
          ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          (integral_linearSelfConsumingEst_and_sub_sq_le n α k t hn0 hα0 hα hsched p j).2
    _ = (∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) /
          ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
        div_le_div_of_nonneg_right (sum_weights_mul_one_sub_le p) hS_nonneg

/-- Theorem 2 (eq. (4)): worst-case
$\ell_1$ risk upper bound for `linearSelfConsumingEst`. -/
theorem worstCaseL1Risk_linearSelfConsumingEst_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    worstCaseL1Risk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1)
        (linearSelfConsumingEst n α k t) ≤
      Real.sqrt (((k : ℝ) - 1) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine (worstCaseL1Risk_le_sqrt_mul_worstCaseL2SqRisk n α t hα _ _).trans (Real.sqrt_le_sqrt ?_)
  have hl2 := worstCaseL2SqRisk_linearSelfConsumingEst_le n α k t hn0 hα0 hα hsched
  calc
    (k : ℝ) * worstCaseL2SqRisk n α t hα (fun i ↦ linearSelfConsumingEst n α k i.1)
        (linearSelfConsumingEst n α k t)
      ≤ (k : ℝ) * ((1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) :=
        mul_le_mul_of_nonneg_left hl2 hk_pos.le
    _ = ((k : ℝ) - 1) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
        field_simp [hk_pos.ne']

/-- Existential statement of Theorem 2 for worst-case $\ell_2^2$ risk. -/
theorem exists_sequential_estimator_worstCaseL2SqRisk_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    [NeZero k] (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    ∃ est : (i : ℕ) → StageEstimator n k i,
      worstCaseL2SqRisk n α t hα (fun i ↦ est i.1) (est t) ≤
        (1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 :=
  ⟨linearSelfConsumingEst n α k,
   worstCaseL2SqRisk_linearSelfConsumingEst_le n α k t hn0 hα0 hα hsched⟩

/-- Existential statement of Theorem 2 for worst-case $\ell_1$ risk. -/
theorem exists_sequential_estimator_worstCaseL1Risk_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    [NeZero k] (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    ∃ est : (i : ℕ) → StageEstimator n k i,
      worstCaseL1Risk n α t hα (fun i ↦ est i.1) (est t) ≤
        Real.sqrt (((k : ℝ) - 1) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) :=
  ⟨linearSelfConsumingEst n α k,
   worstCaseL1Risk_linearSelfConsumingEst_le n α k t hn0 hα0 hα hsched⟩

/-- Worst-case $\ell_2^2$ risk bound for `projectedSelfConsumingEst` under the schedule condition.
-/
theorem worstCaseL2SqRisk_projectedSelfConsumingEst_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    worstCaseL2SqRisk n α t hα (fun i ↦ projectedSelfConsumingEst n α k i.1)
        (projectedSelfConsumingEst n α k t) ≤
      (1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
  have hpHat : (fun i : Fin t ↦ projectedSelfConsumingEst n α k i.1) =
      fun i : Fin t ↦ linearSelfConsumingEst n α k i.1 := by
    ext i : 1
    exact projectedSelfConsumingEst_eq_linearSelfConsumingEst n α k i.1 hn0 hα0
      (fun r hr₁ hr₂ ↦ hα r hr₁ (hr₂.trans i.2.le))
      (fun r hr₁ hr₂ ↦ hsched r hr₁ (hr₂.trans i.2.le))
  rw [hpHat, projectedSelfConsumingEst_eq_linearSelfConsumingEst n α k t hn0 hα0 hα hsched]
  exact worstCaseL2SqRisk_linearSelfConsumingEst_le n α k t hn0 hα0 hα hsched

/-- Worst-case $\ell_1$ risk bound for `projectedSelfConsumingEst` under the schedule condition. -/
theorem worstCaseL1Risk_projectedSelfConsumingEst_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (hsched : ∀ i, 1 ≤ i → i ≤ t →
      (n i : ℝ) * α i ≤ ∑ j ∈ Finset.range (i + 1), (n j : ℝ) * α j ^ 2) :
    worstCaseL1Risk n α t hα (fun i ↦ projectedSelfConsumingEst n α k i.1)
        (projectedSelfConsumingEst n α k t) ≤
      Real.sqrt (((k : ℝ) - 1) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  refine (worstCaseL1Risk_le_sqrt_mul_worstCaseL2SqRisk n α t hα _ _).trans (Real.sqrt_le_sqrt ?_)
  calc
    (k : ℝ) * worstCaseL2SqRisk n α t hα (fun i ↦ projectedSelfConsumingEst n α k i.1)
        (projectedSelfConsumingEst n α k t)
      ≤ (k : ℝ) * ((1 - 1 / (k : ℝ)) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2) :=
        mul_le_mul_of_nonneg_left
          (worstCaseL2SqRisk_projectedSelfConsumingEst_le n α k t hn0 hα0 hα hsched) hk_pos.le
    _ = ((k : ℝ) - 1) / ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i ^ 2 := by
        field_simp [hk_pos.ne']

/-- Unconditional stage-`1` $\ell_2^2$ risk bound for `projectedSelfConsumingEst` without any
schedule condition on `(n 1, α 1)`. -/
theorem worstCaseL2SqRisk_projectedSelfConsumingEst_one_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    [NeZero k] (hn0 : 0 < n 0) (hα0 : α 0 = 1)
    (hα : ∀ i, 1 ≤ i → i ≤ 1 → α i ∈ Set.Icc (0 : ℝ) 1) :
    worstCaseL2SqRisk n α 1 hα (fun i ↦ projectedSelfConsumingEst n α k i.1)
        (projectedSelfConsumingEst n α k 1) ≤
      (1 - 1 / (k : ℝ)) / ((n 0 : ℝ) + (n 1 : ℝ) * α 1 ^ 2) := by
  refine (worstCaseL2SqRisk_le_iff n α 1 hα _ _).mpr fun p ↦ ?_
  have hS0_pos : (0 : ℝ) < (n 0 : ℝ) := Nat.cast_pos.mpr hn0
  have hunb0 : ∀ j : Fin k,
      ∫ x_prev, ((projectedSelfConsumingEst n α k 0 x_prev).weights j : ℝ)
        ∂selfConsumingMeasure n α 0 (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
          (fun i : Fin 0 ↦ projectedSelfConsumingEst n α k i.1) p = (p.weights j : ℝ) := by
    intro j
    rw [integral_selfConsumingMeasure_zero]
    exact integral_batchEmpiricalStdSimplex hn0 p j
  have hmse0 : ∀ j : Fin k,
      ∫ x_prev, (((projectedSelfConsumingEst n α k 0 x_prev).weights j : ℝ) -
        (p.weights j : ℝ)) ^ 2
        ∂selfConsumingMeasure n α 0 (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
          (fun i : Fin 0 ↦ projectedSelfConsumingEst n α k i.1) p ≤
        (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) / (n 0 : ℝ) := by
    intro j
    rw [integral_selfConsumingMeasure_zero]
    exact (integral_sub_sq_batchEmpiricalStdSimplex hn0 p j).le
  rw [integral_selfConsumingMeasure_succ]
  have hstep := integral_l2SqLoss_projectToStdSimplex_linearNextCoord_le (n_next := n 1)
    hS0_pos (hα 1 le_rfl le_rfl) p hunb0 hmse0
  have hcongr : (∫ x_prev, ∫ x_next,
      l2SqLoss
        (projectedSelfConsumingEst n α k 1 (historySplitMeasurableEquiv.symm (x_prev, x_next))) p
      ∂(MeasureTheory.Measure.pi fun _ : Fin (n 1) ↦
        TauCeti.Probability.categoricalMeasure
          (mixStdSimplex p
            ((fun i : Fin 1 ↦ projectedSelfConsumingEst n α k i.1) (Fin.last 0) x_prev)
            (α 1) (hα 1 le_rfl le_rfl)))
      ∂selfConsumingMeasure n α 0 (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
        (fun i ↦ (fun i' : Fin 1 ↦ projectedSelfConsumingEst n α k i'.1) i.castSucc) p) =
      ∫ x_prev, ∫ x_next,
        l2SqLoss (projectToStdSimplex (linearNextCoord (projectedSelfConsumingEst n α k 0)
          (n 0 : ℝ) (α 1) x_prev x_next)) p
        ∂(MeasureTheory.Measure.pi fun _ : Fin (n 1) ↦
          TauCeti.Probability.categoricalMeasure
            (mixStdSimplex p (projectedSelfConsumingEst n α k 0 x_prev) (α 1)
              (hα 1 le_rfl le_rfl)))
        ∂selfConsumingMeasure n α 0 (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂))
          (fun i : Fin 0 ↦ projectedSelfConsumingEst n α k i.1) p := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x_prev ↦ ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x_next ↦ ?_)
    simp [projectedSelfConsumingEst_succ, hα0]
  rw [hcongr]
  exact hstep.trans (div_le_div_of_nonneg_right (sum_weights_mul_one_sub_le p) (by positivity))

/-- Sharpness counterexample (Section IV-B, lines 286–289): when the schedule condition
$n_1 \alpha_1 \le n_0 \alpha_0^2 + n_1 \alpha_1^2$ is violated
(`k = 2, n 0 = 1, n 1 = 10, α 1 = 1/2`), the unprojected linear combination `linearNextCoord`
produces a negative coordinate (`-3 / 7 < 0`) and exits the probability simplex. -/
theorem not_linearNextCoord_mem_simplex_of_schedule_violated :
    ∃ (est₀ : Unit → Convexity.StdSimplex ℝ≥0 (Fin 2)) (x_next : Fin 10 → Fin 2),
      linearNextCoord est₀ 1 (1 / 2 : ℝ) () x_next 0 < 0 := by
  let p₀ : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun j : Fin 2 ↦ if j = 0 then 1 else 0
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp }
  refine ⟨fun _ ↦ p₀, fun _ ↦ 1, ?_⟩
  have hp₀ : ((p₀).weights 0 : ℝ) = 1 := by simp [p₀]
  have hemp : ((batchEmpiricalStdSimplex (fun _ : Fin 10 ↦ (1 : Fin 2))).weights 0 : ℝ) = 0 := by
    rw [coe_weights_batchEmpiricalStdSimplex_of_pos (by omega)]
    simp
  rw [linearNextCoord_def, hp₀, hemp]
  norm_num

/-! ### 4. Accumulated Empirical Estimator Sequence (Corollary 3) -/

/-- Accumulated empirical distribution $\hat{P}_t^{\mathrm{emp}} = \hat{p}_{\mathrm{emp}}
(X_0^{n_0}, \dots, X_t^{n_t})$ pooling all samples across stages `0` through `t` (defaulting to
`uniformStdSimplex k` when the total sample count is zero). -/
@[expose] noncomputable def accumulatedEmpiricalStdSimplex {n : ℕ → ℕ} {k : ℕ} [NeZero k] (t : ℕ)
    (x : SampleHistory n k t) : Convexity.StdSimplex ℝ≥0 (Fin k) :=
  if hN : ∑ i ∈ Finset.range (t + 1), n i = 0 then uniformStdSimplex k
  else
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦
        (∑ i : Fin (t + 1), ((Finset.univ.filter fun s : Fin (n i.1) ↦ x i s = j).card : ℝ≥0)) /
          ((∑ i ∈ Finset.range (t + 1), n i : ℕ) : ℝ≥0)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm,
          ← Finset.sum_div, Finset.sum_comm]
        have hinner : ∀ i : Fin (t + 1),
            (∑ j : Fin k, ((Finset.univ.filter fun s : Fin (n i.1) ↦ x i s = j).card : ℝ≥0)) =
              (n i.1 : ℝ≥0) := by
          intro i
          have hcard : ∑ j : Fin k,
              (Finset.univ.filter fun s : Fin (n i.1) ↦ x i s = j).card = n i.1 := by
            simpa using (Finset.card_eq_sum_card_fiberwise
              (s := (Finset.univ : Finset (Fin (n i.1))))
              (t := (Finset.univ : Finset (Fin k))) (f := x i)
              fun s _ ↦ Finset.mem_univ (x i s)).symm
          exact_mod_cast hcard
        simp_rw [hinner, Fin.sum_univ_eq_sum_range (fun i ↦ (n i : ℝ≥0)) (t + 1)]
        have hcast : ((∑ i ∈ Finset.range (t + 1), n i : ℕ) : ℝ≥0) =
            ∑ i ∈ Finset.range (t + 1), (n i : ℝ≥0) := by push_cast; rfl
        rw [← hcast, div_self (Nat.cast_ne_zero.mpr hN)] }

/-- Explicit weight-vector formula for `accumulatedEmpiricalStdSimplex`. -/
theorem accumulatedEmpiricalStdSimplex_def {n : ℕ → ℕ} {k : ℕ} [NeZero k] (t : ℕ)
    (x : SampleHistory n k t) :
    (accumulatedEmpiricalStdSimplex t x).weights =
      if ∑ i ∈ Finset.range (t + 1), n i = 0 then (uniformStdSimplex k).weights
      else Finsupp.equivFunOnFinite.symm fun j ↦
        (∑ i : Fin (t + 1), ((Finset.univ.filter fun s : Fin (n i.1) ↦ x i s = j).card : ℝ≥0)) /
          ((∑ i ∈ Finset.range (t + 1), n i : ℕ) : ℝ≥0) := by
  unfold accumulatedEmpiricalStdSimplex; split_ifs <;> rfl

/-- When the total accumulated sample count is positive, coordinate `j` of
`accumulatedEmpiricalStdSimplex t x` equals the pooled empirical frequency. -/
theorem coe_weights_accumulatedEmpiricalStdSimplex_of_pos {n : ℕ → ℕ} {k : ℕ} [NeZero k] {t : ℕ}
    (hN : 0 < ∑ i ∈ Finset.range (t + 1), n i) (x : SampleHistory n k t) (j : Fin k) :
    ((accumulatedEmpiricalStdSimplex t x).weights j : ℝ) =
      (∑ i : Fin (t + 1), ((Finset.univ.filter fun s : Fin (n i.1) ↦ x i s = j).card : ℝ)) /
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ)) := by
  rw [accumulatedEmpiricalStdSimplex_def, ite_eq_right hN.ne']
  simp

/-- At stage `0`, `accumulatedEmpiricalStdSimplex 0` agrees with `batchEmpiricalStdSimplex`. -/
theorem accumulatedEmpiricalStdSimplex_zero {n : ℕ → ℕ} {k : ℕ} [NeZero k]
    (x : SampleHistory n k 0) :
    accumulatedEmpiricalStdSimplex 0 x =
      batchEmpiricalStdSimplex (historyZeroMeasurableEquiv x) := by
  ext j : 2
  refine NNReal.coe_injective ?_
  rcases Nat.eq_zero_or_pos (n 0) with hn0 | hn0
  · rw [accumulatedEmpiricalStdSimplex_def, ite_eq_left (by simp [hn0]),
      batchEmpiricalStdSimplex_of_zero hn0]
  · have hN : 0 < ∑ i ∈ Finset.range 1, n i := by simpa using hn0
    rw [coe_weights_accumulatedEmpiricalStdSimplex_of_pos hN,
      coe_weights_batchEmpiricalStdSimplex_of_pos hn0,
      Fin.sum_univ_one, Finset.sum_range_one]
    rfl

/-- Convex-combination recurrence relating `accumulatedEmpiricalStdSimplex (t + 1)` to
`accumulatedEmpiricalStdSimplex t` and `batchEmpiricalStdSimplex (historyLast x)`. -/
theorem coe_weights_accumulatedEmpiricalStdSimplex_succ {n : ℕ → ℕ} {k : ℕ} [NeZero k] {t : ℕ}
    (hN : 0 < ∑ i ∈ Finset.range (t + 1), n i) (x : SampleHistory n k (t + 1)) (j : Fin k) :
    ((accumulatedEmpiricalStdSimplex (t + 1) x).weights j : ℝ) =
      ((∑ i ∈ Finset.range (t + 1), (n i : ℝ)) /
          (∑ i ∈ Finset.range (t + 2), (n i : ℝ))) *
        ((accumulatedEmpiricalStdSimplex t (historyInit x)).weights j : ℝ) +
      ((n (t + 1) : ℝ) / (∑ i ∈ Finset.range (t + 2), (n i : ℝ))) *
        ((batchEmpiricalStdSimplex (historyLast x)).weights j : ℝ) := by
  have hN_next : 0 < ∑ i ∈ Finset.range (t + 2), n i := by
    rw [Finset.sum_range_succ]; omega
  have hN_real : (0 : ℝ) < ∑ i ∈ Finset.range (t + 1), (n i : ℝ) := by exact_mod_cast hN
  have hN_next_real : (0 : ℝ) < ∑ i ∈ Finset.range (t + 2), (n i : ℝ) := by
    exact_mod_cast hN_next
  rw [coe_weights_accumulatedEmpiricalStdSimplex_of_pos hN_next,
    coe_weights_accumulatedEmpiricalStdSimplex_of_pos hN, Fin.sum_univ_castSucc]
  rcases Nat.eq_zero_or_pos (n (t + 1)) with hn_zero | hn_pos
  · have hemp : (Finset.univ : Finset (Fin (n (t + 1)))) = ∅ := by
      ext s; exact Fin.elim0 (hn_zero ▸ s)
    have hzero_cast : ((n (t + 1) : ℕ) : ℝ) = 0 := by exact_mod_cast hn_zero
    have hsum_eq : ∑ i ∈ Finset.range (t + 2), (n i : ℝ) =
        ∑ i ∈ Finset.range (t + 1), (n i : ℝ) := by
      rw [Finset.sum_range_succ, hzero_cast, add_zero]
    simp only [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, add_zero, hsum_eq,
      hzero_cast, zero_div, zero_mul, div_self hN_real.ne', one_mul]
    rfl
  · have hn_real : (0 : ℝ) < (n (t + 1) : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [coe_weights_batchEmpiricalStdSimplex_of_pos hn_pos]
    simp only [historyInit_apply, historyLast_apply]
    field_simp [hN_real.ne', hN_next_real.ne', hn_real.ne']
    rfl

/-- Inductive unbiasedness and coordinatewise MSE bound for `accumulatedEmpiricalStdSimplex`
under self-consuming data generation. -/
theorem integral_accumulatedEmpiricalStdSimplex_and_sub_sq_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ)
    [NeZero k] (t : ℕ) (hn0 : 0 < n 0)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    (∫ x, ((accumulatedEmpiricalStdSimplex t x).weights j : ℝ)
        ∂selfConsumingMeasure n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex i.1) p =
      (p.weights j : ℝ)) ∧
    (∫ x, (((accumulatedEmpiricalStdSimplex t x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2
        ∂selfConsumingMeasure n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex i.1) p ≤
      (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
        ∑ i ∈ Finset.range (t + 1),
          (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2) := by
  induction t with
  | zero =>
    have hsum0 : ∑ i ∈ Finset.range 1,
        (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2 = 1 / (n 0 : ℝ) := by
      simp [sq]
    refine ⟨?_, ?_⟩
    · rw [integral_selfConsumingMeasure_zero]
      simp_rw [accumulatedEmpiricalStdSimplex_zero, historyZeroMeasurableEquiv.apply_symm_apply]
      exact integral_batchEmpiricalStdSimplex hn0 p j
    · rw [integral_selfConsumingMeasure_zero, hsum0]
      simp_rw [accumulatedEmpiricalStdSimplex_zero, historyZeroMeasurableEquiv.apply_symm_apply]
      rw [integral_sub_sq_batchEmpiricalStdSimplex hn0 p j]
      ring_nf; exact le_rfl
  | succ t ih =>
    have hα_prev : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)
    obtain ⟨hunb_prev, hmse_prev⟩ := ih hα_prev
    have hN : 0 < ∑ i ∈ Finset.range (t + 1), n i := by
      have hle : n 0 ≤ ∑ i ∈ Finset.range (t + 1), n i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos t))
      omega
    have hN_next : 0 < ∑ i ∈ Finset.range (t + 2), n i := by
      rw [Finset.sum_range_succ]; omega
    let N_t : ℝ := ∑ i ∈ Finset.range (t + 1), (n i : ℝ)
    let N_next : ℝ := ∑ i ∈ Finset.range (t + 2), (n i : ℝ)
    have hN_real : 0 < N_t := by dsimp [N_t]; exact_mod_cast hN
    have hN_next_real : 0 < N_next := by dsimp [N_next]; exact_mod_cast hN_next
    have hN_sum : N_next = N_t + (n (t + 1) : ℝ) := by
      dsimp [N_next, N_t]; rw [Finset.sum_range_succ]
    let μ_t := selfConsumingMeasure n α t hα_prev (fun i ↦ accumulatedEmpiricalStdSimplex i.1) p
    let hα' := hα (t + 1) (Nat.succ_pos t) le_rfl
    let α' := α (t + 1)
    let θ := (p.weights j : ℝ)
    have hrec : ∀ z : SampleHistory n k t × (Fin (n (t + 1)) → Fin k),
        ((accumulatedEmpiricalStdSimplex (t + 1)
          (historySplitMeasurableEquiv.symm z)).weights j : ℝ) =
          (N_t / N_next) * ((accumulatedEmpiricalStdSimplex t z.1).weights j : ℝ) +
          ((n (t + 1) : ℝ) / N_next) * ((batchEmpiricalStdSimplex z.2).weights j : ℝ) := by
      intro z
      rw [coe_weights_accumulatedEmpiricalStdSimplex_succ hN]
      simp [N_t, N_next]
    rcases Nat.eq_zero_or_pos (n (t + 1)) with hn_zero | hn_pos
    · have hzero_cast : ((n (t + 1) : ℕ) : ℝ) = 0 := by exact_mod_cast hn_zero
      have hw_eq : ∀ z : SampleHistory n k t × (Fin (n (t + 1)) → Fin k),
          ((accumulatedEmpiricalStdSimplex (t + 1)
            (historySplitMeasurableEquiv.symm z)).weights j : ℝ) =
            ((accumulatedEmpiricalStdSimplex t z.1).weights j : ℝ) := by
        intro z
        rw [hrec z, hN_sum, hzero_cast, add_zero, zero_div, zero_mul, add_zero,
          div_self hN_real.ne', one_mul]
      refine ⟨?_, ?_⟩
      · rw [integral_selfConsumingMeasure_succ]
        simp_rw [hw_eq, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
        exact hunb_prev
      · rw [integral_selfConsumingMeasure_succ, Finset.sum_range_succ]
        simp_rw [hw_eq, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
        rw [hzero_cast, zero_div, add_zero]
        exact hmse_prev
    · have hn_real : 0 < (n (t + 1) : ℝ) := Nat.cast_pos.mpr hn_pos
      have hinner_emp : ∀ x_prev : SampleHistory n k t,
          (∫ x_next, ((batchEmpiricalStdSimplex x_next).weights j : ℝ)
            ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
              TauCeti.Probability.categoricalMeasure
                (mixStdSimplex p (accumulatedEmpiricalStdSimplex t x_prev) α' hα'))) =
          α' * θ + (1 - α') * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) := by
        intro x_prev
        rw [integral_batchEmpiricalStdSimplex hn_pos, coe_weights_mixStdSimplex]
      refine ⟨?_, ?_⟩
      · rw [integral_selfConsumingMeasure_succ]
        have hstep1 : ∀ x_prev : SampleHistory n k t,
            (∫ x_next,
              ((accumulatedEmpiricalStdSimplex (t + 1)
                (historySplitMeasurableEquiv.symm (x_prev, x_next))).weights j : ℝ)
              ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
                TauCeti.Probability.categoricalMeasure
                  (mixStdSimplex p (accumulatedEmpiricalStdSimplex t x_prev) α' hα'))) =
            (N_t / N_next) * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) +
              ((n (t + 1) : ℝ) / N_next) *
                (α' * θ +
                  (1 - α') * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)) := by
          intro x_prev
          simp_rw [hrec (x_prev, _)]
          rw [MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
            MeasureTheory.integral_const_mul, hinner_emp x_prev]
        have hcongr1 : (∫ x_prev, ∫ x_next,
            ((accumulatedEmpiricalStdSimplex (t + 1)
              (historySplitMeasurableEquiv.symm (x_prev, x_next))).weights j : ℝ)
            ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
              TauCeti.Probability.categoricalMeasure
                (mixStdSimplex p ((fun i : Fin (t + 1) ↦ accumulatedEmpiricalStdSimplex i.1)
                  (Fin.last t) x_prev) (α (t + 1)) (hα (t + 1) (Nat.succ_pos t) le_rfl)))
            ∂selfConsumingMeasure n α t hα_prev
              (fun i ↦ (fun i' : Fin (t + 1) ↦ accumulatedEmpiricalStdSimplex i'.1) i.castSucc) p) =
            ∫ x_prev, ((N_t / N_next) * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) +
              ((n (t + 1) : ℝ) / N_next) *
                (α' * θ + (1 - α') * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)))
              ∂μ_t :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hstep1)
        rw [hcongr1,
          MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
            MeasureTheory.Integrable.of_finite,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
            MeasureTheory.Integrable.of_finite,
          MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
          MeasureTheory.integral_const_mul, hunb_prev]
        change (N_t / N_next) * θ + ((n (t + 1) : ℝ) / N_next) * (α' * θ + (1 - α') * θ) = θ
        rw [hN_sum]
        field_simp [hN_real.ne', (show N_t + (n (t + 1) : ℝ) ≠ 0 by positivity)]; ring
      · let V_t := ∫ x_prev,
            (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2 ∂μ_t
        have hV_t_nonneg : 0 ≤ V_t := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
        have hinner_sq : ∀ x_prev : SampleHistory n k t,
            (∫ x_next,
              (((accumulatedEmpiricalStdSimplex (t + 1)
                (historySplitMeasurableEquiv.symm (x_prev, x_next))).weights j : ℝ) -
                θ) ^ 2
              ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
                TauCeti.Probability.categoricalMeasure
                  (mixStdSimplex p (accumulatedEmpiricalStdSimplex t x_prev) α' hα'))) =
            let e₀ := ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)
            let m := α' * θ + (1 - α') * e₀
            (N_t / N_next) ^ 2 * (e₀ - θ) ^ 2 +
              ((n (t + 1) : ℝ) / N_next) ^ 2 *
                (m * (1 - m) / (n (t + 1) : ℝ) + (1 - α') ^ 2 * (e₀ - θ) ^ 2) +
              2 * (N_t * (n (t + 1) : ℝ) / N_next ^ 2) * (1 - α') * (e₀ - θ) ^ 2 := by
          intro x_prev
          simp_rw [hrec (x_prev, _)]
          let e₀ := ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)
          let q := mixStdSimplex p (accumulatedEmpiricalStdSimplex t x_prev) α' hα'
          let m := (q.weights j : ℝ)
          have hm_eq : m = α' * θ + (1 - α') * e₀ := coe_weights_mixStdSimplex _ _ _ _ j
          have hexp : (fun x_next : Fin (n (t + 1)) → Fin k ↦
              (((N_t / N_next) * e₀ +
                ((n (t + 1) : ℝ) / N_next) * ((batchEmpiricalStdSimplex x_next).weights j : ℝ)) -
                θ) ^ 2) =
              fun x_next ↦
                (((N_t / N_next) ^ 2 * (e₀ - θ) ^ 2 +
                  2 * (N_t * (n (t + 1) : ℝ) / N_next ^ 2) * (1 - α') * (e₀ - θ) ^ 2) +
                  ((n (t + 1) : ℝ) / N_next) ^ 2 *
                    ((((batchEmpiricalStdSimplex x_next).weights j : ℝ) - m) ^ 2 +
                      (1 - α') ^ 2 * (e₀ - θ) ^ 2)) +
                (2 * ((n (t + 1) : ℝ) / N_next) ^ 2 * (1 - α') * (e₀ - θ) +
                  2 * (N_t * (n (t + 1) : ℝ) / N_next ^ 2) * (e₀ - θ)) *
                  (((batchEmpiricalStdSimplex x_next).weights j : ℝ) - m) := by
            ext x_next
            have hlin : (N_t / N_next) * e₀ +
                ((n (t + 1) : ℝ) / N_next) * ((batchEmpiricalStdSimplex x_next).weights j : ℝ) - θ =
                (N_t / N_next + ((n (t + 1) : ℝ) / N_next) * (1 - α')) * (e₀ - θ) +
                  ((n (t + 1) : ℝ) / N_next) *
                    (((batchEmpiricalStdSimplex x_next).weights j : ℝ) - m) := by
              rw [hm_eq, hN_sum]
              field_simp [hN_real.ne', (show N_t + (n (t + 1) : ℝ) ≠ 0 by positivity)]; ring
            rw [hlin]; ring
          have hm_zero : ∫ x_next, (((batchEmpiricalStdSimplex x_next).weights j : ℝ) - m)
              ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
                TauCeti.Probability.categoricalMeasure q) = 0 := by
            rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
                MeasureTheory.Integrable.of_finite,
              integral_batchEmpiricalStdSimplex hn_pos q j, MeasureTheory.integral_const,
              MeasureTheory.probReal_univ, one_smul, sub_self]
          rw [hexp, MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_const_mul, hm_zero, mul_zero, add_zero,
            MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
            MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            integral_sub_sq_batchEmpiricalStdSimplex hn_pos q j,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
          dsimp only [e₀, q]; rw [coe_weights_mixStdSimplex]; ring
        have hm_int : ∫ x_prev,
            (α' * θ + (1 - α') * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)) *
              (1 - (α' * θ + (1 - α') *
                ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ))) ∂μ_t =
            θ * (1 - θ) - (1 - α') ^ 2 * V_t := by
          have hexp_m : (fun x_prev : SampleHistory n k t ↦
              (α' * θ + (1 - α') * ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)) *
                (1 - (α' * θ + (1 - α') *
                  ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)))) =
              fun x_prev ↦ (θ * (1 - θ) +
                (1 - α') * (1 - 2 * θ) *
                  (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ)) -
                (1 - α') ^ 2 *
                  (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2 := by
            ext x_prev; ring
          have hzero : ∫ x_prev,
              (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ∂μ_t = 0 := by
            rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
                MeasureTheory.Integrable.of_finite, hunb_prev,
              MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
          rw [hexp_m, MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
            MeasureTheory.integral_const_mul, hzero, mul_zero, add_zero,
            MeasureTheory.integral_const_mul]
        have hcongr2 : (∫ x_prev, ∫ x_next,
            (((accumulatedEmpiricalStdSimplex (t + 1)
              (historySplitMeasurableEquiv.symm (x_prev, x_next))).weights j : ℝ) - θ) ^ 2
            ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
              TauCeti.Probability.categoricalMeasure
                (mixStdSimplex p ((fun i : Fin (t + 1) ↦ accumulatedEmpiricalStdSimplex i.1)
                  (Fin.last t) x_prev) (α (t + 1)) (hα (t + 1) (Nat.succ_pos t) le_rfl)))
            ∂selfConsumingMeasure n α t hα_prev
              (fun i ↦ (fun i' : Fin (t + 1) ↦ accumulatedEmpiricalStdSimplex i'.1) i.castSucc) p) =
            ∫ x_prev,
              ((N_t / N_next) ^ 2 *
                  (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2 +
                ((n (t + 1) : ℝ) / N_next) ^ 2 *
                  ((α' * θ + (1 - α') *
                      ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)) *
                    (1 - (α' * θ + (1 - α') *
                      ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ))) /
                    (n (t + 1) : ℝ) +
                    (1 - α') ^ 2 *
                      (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2) +
                2 * (N_t * (n (t + 1) : ℝ) / N_next ^ 2) * (1 - α') *
                  (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2) ∂μ_t :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner_sq)
        rw [integral_selfConsumingMeasure_succ, hcongr2]
        let c_coeff := ((N_t + (1 - α') * (n (t + 1) : ℝ)) / N_next) ^ 2 -
          (1 - α') ^ 2 * (n (t + 1) : ℝ) / N_next ^ 2
        have htotal : (∫ x_prev,
            ((N_t / N_next) ^ 2 *
                (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2 +
              ((n (t + 1) : ℝ) / N_next) ^ 2 *
                ((α' * θ + (1 - α') *
                    ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ)) *
                  (1 - (α' * θ + (1 - α') *
                    ((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ))) /
                  (n (t + 1) : ℝ) +
                  (1 - α') ^ 2 *
                    (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2) +
              2 * (N_t * (n (t + 1) : ℝ) / N_next ^ 2) * (1 - α') *
                (((accumulatedEmpiricalStdSimplex t x_prev).weights j : ℝ) - θ) ^ 2) ∂μ_t) =
            c_coeff * V_t + ((n (t + 1) : ℝ) / N_next ^ 2) * (θ * (1 - θ)) := by
          rw [MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
              MeasureTheory.Integrable.of_finite,
            MeasureTheory.integral_div, hm_int,
            MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          dsimp only [V_t, c_coeff]
          field_simp [hN_next_real.ne', hn_real.ne']; ring
        rw [htotal]
        have hc_le_one : c_coeff ≤ 1 := by
          have h1 : N_t + (1 - α') * (n (t + 1) : ℝ) ≤ N_next := by
            rw [hN_sum]; nlinarith [hα'.1]
          have h2 : 0 ≤ N_t + (1 - α') * (n (t + 1) : ℝ) := by
            nlinarith [hα'.2]
          have hsq1 : ((N_t + (1 - α') * (n (t + 1) : ℝ)) / N_next) ^ 2 ≤ 1 := by
            rw [div_pow, div_le_one (sq_pos_of_pos hN_next_real)]
            exact pow_le_pow_left₀ h2 h1 2
          have hsub_nonneg : 0 ≤ (1 - α') ^ 2 * (n (t + 1) : ℝ) / N_next ^ 2 := by positivity
          dsimp [c_coeff]; linarith
        rw [Finset.sum_range_succ, mul_add]
        have hV_le : V_t ≤ θ * (1 - θ) * ∑ i ∈ Finset.range (t + 1),
            (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2 := hmse_prev
        have hstep1 : c_coeff * V_t ≤ V_t := mul_le_of_le_one_left hV_t_nonneg hc_le_one
        have hlast_eq : θ * (1 - θ) *
            ((n (t + 1) : ℝ) / (∑ r ∈ Finset.range (t + 2), (n r : ℝ)) ^ 2) =
            ((n (t + 1) : ℝ) / N_next ^ 2) * (θ * (1 - θ)) := by
          dsimp [N_next]; ring
        linarith

/-- Corollary 3 (eq. (5)): worst-case $\ell_2^2$ risk upper bound for the unprocessed accumulated
empirical estimator sequence $\hat{P}_t^{\mathrm{emp}}$. -/
theorem worstCaseL2SqRisk_accumulatedEmpirical_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k : ℕ) [NeZero k]
    (t : ℕ) (hn0 : 0 < n 0) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1) :
    worstCaseL2SqRisk n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex (k := k) i.1)
        (accumulatedEmpiricalStdSimplex (k := k) t) ≤
      (1 - 1 / (k : ℝ)) *
        ∑ i ∈ Finset.range (t + 1), (n i : ℝ) / (∑ j ∈ Finset.range (i + 1), (n j : ℝ)) ^ 2 := by
  refine (worstCaseL2SqRisk_le_iff n α t hα _ _).mpr fun p ↦ ?_
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (t + 1),
      (n i : ℝ) / (∑ j ∈ Finset.range (i + 1), (n j : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  calc
    ∫ x, l2SqLoss (accumulatedEmpiricalStdSimplex t x) p
        ∂selfConsumingMeasure n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex i.1) p
      = ∑ j : Fin k, ∫ x,
          (((accumulatedEmpiricalStdSimplex t x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2
          ∂selfConsumingMeasure n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex i.1) p :=
        MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite
    _ ≤ ∑ j : Fin k,
          (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) *
            ∑ i ∈ Finset.range (t + 1),
              (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          (integral_accumulatedEmpiricalStdSimplex_and_sub_sq_le n α k t hn0 hα p j).2
    _ = (∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) *
          ∑ i ∈ Finset.range (t + 1),
            (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - 1 / (k : ℝ)) *
          ∑ i ∈ Finset.range (t + 1),
            (n i : ℝ) / (∑ r ∈ Finset.range (i + 1), (n r : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_weights_mul_one_sub_le p) hsum_nonneg

/-- Elementary harmonic-square partial-sum bound $\sum_{i=0}^t \frac{1}{(i+1)^2} \le 2 -
\frac{1}{t+1} \le 2$. -/
theorem sum_inv_succ_sq_le_two (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2) ≤ 2 := by
  have htel : ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2) ≤ 2 - 1 / ((t : ℝ) + 1) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have ht2_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
      have hstep : 1 / (((t + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2) := by
        push_cast
        rw [div_sub_div _ _ ht_pos.ne' ht2_pos.ne',
          div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (mul_pos ht_pos ht2_pos)]
        nlinarith
      have hcast : (((t + 1 : ℕ) : ℝ) + 1) = (t : ℝ) + 2 := by push_cast; ring
      rw [hcast] at hstep ⊢
      linarith
  have hpos : 0 ≤ 1 / ((t : ℝ) + 1) := by positivity
  linarith

/-- Constant-batch specialization of Corollary 3 (`n i = m > 0` for all `i ≤ t`): the worst-case
$\ell_2^2$ risk of $\hat{P}_t^{\mathrm{emp}}$ is at most
$(1 - 1 / k) (1 / m) \sum_{i=0}^t 1 / (i + 1)^2 \le (1 - 1 / k) (2 / m)$ (and bounded above by
the asymptotic $\frac{\pi^2}{6 m} (1 - 1 / k)$). -/
theorem worstCaseL2SqRisk_accumulatedEmpirical_const_batch_le (n : ℕ → ℕ) (α : ℕ → ℝ) (k m : ℕ)
    [NeZero k] (t : ℕ) (hm : 0 < m) (hn : ∀ i, i ≤ t → n i = m)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1) :
    worstCaseL2SqRisk n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex (k := k) i.1)
        (accumulatedEmpiricalStdSimplex (k := k) t) ≤
      (1 - 1 / (k : ℝ)) * (1 / (m : ℝ)) *
        ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2) ∧
    worstCaseL2SqRisk n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex (k := k) i.1)
        (accumulatedEmpiricalStdSimplex (k := k) t) ≤
      (1 - 1 / (k : ℝ)) * (2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn0 : 0 < n 0 := by rw [hn 0 (Nat.zero_le t)]; exact hm
  have hbase := worstCaseL2SqRisk_accumulatedEmpirical_le n α k t hn0 hα
  have hsum_eq : (∑ i ∈ Finset.range (t + 1),
      (n i : ℝ) / (∑ j ∈ Finset.range (i + 1), (n j : ℝ)) ^ 2) =
      (1 / (m : ℝ)) * ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinner : ∑ j ∈ Finset.range (i + 1), (n j : ℝ) = ((i + 1 : ℝ) * (m : ℝ)) := by
      have hcongr : ∑ j ∈ Finset.range (i + 1), (n j : ℝ) =
          ∑ _ ∈ Finset.range (i + 1), (m : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hn j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hit)]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [hn i hit, hinner]
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hi_pos.ne']
  have hk_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos k)
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    linarith
  have hbound1 : worstCaseL2SqRisk n α t hα (fun i ↦ accumulatedEmpiricalStdSimplex (k := k) i.1)
      (accumulatedEmpiricalStdSimplex (k := k) t) ≤
      (1 - 1 / (k : ℝ)) * (1 / (m : ℝ)) *
        ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2) := by
    rw [hsum_eq, ← mul_assoc] at hbase
    exact hbase
  refine ⟨hbound1, hbound1.trans ?_⟩
  calc
    (1 - 1 / (k : ℝ)) * (1 / (m : ℝ)) *
        ∑ i ∈ Finset.range (t + 1), 1 / ((i + 1 : ℝ) ^ 2)
      ≤ (1 - 1 / (k : ℝ)) * (1 / (m : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_two t) (by positivity)
    _ = (1 - 1 / (k : ℝ)) * (2 / (m : ℝ)) := by ring

end Papers.arxiv_2501_19273
