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

public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Foundational Definitions and Structural Lemmas for Self-Consuming Distribution Estimation

Canonical simplex primitives, $\ell_2^2$ and $\ell_1$ losses, finite-horizon self-consuming sample
histories and sequential Markov laws, minimax risk functionals, and cumulative tail-error bounds for
recursive discrete distribution estimation
(`self-consumption_final_arxiv.tex`, `arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `uniformStdSimplex`, `coe_weights_uniformStdSimplex`: the uniform distribution $p_u$ on `Fin k`
  (`[NeZero k]`) with weights $1 / k$.
* `mixStdSimplex`, `coe_weights_mixStdSimplex`: convex mixture
  $\tilde{P}(p_1, p_2, \alpha) = \alpha p_1 + (1 - \alpha) p_2$ on
  `Convexity.StdSimplex ℝ≥0 (Fin k)` for $\alpha \in [0, 1]$, continuity, and measurability.
* `batchEmpiricalStdSimplex`, `coe_weights_batchEmpiricalStdSimplex_of_pos`,
  `batchEmpiricalStdSimplex_of_zero`, `integral_batchEmpiricalStdSimplex`,
  `integral_sub_sq_batchEmpiricalStdSimplex`, `integral_sq_batchEmpiricalStdSimplex`: batch
  empirical distribution $\hat{p}_{\mathrm{emp}}(X^n)$ and its exact i.i.d. categorical moments.
* `l2SqLoss`, `l1Loss`, `sum_weights_mul_one_sub_le`, `l2SqLoss_uniformStdSimplex_left_le`,
  `l1Loss_le_sqrt_mul_l2SqLoss`: $\ell_2^2$ and $\ell_1$ simplex losses and comparison
  inequalities.
* `SampleHistory`, `StageEstimator`, `historyInit`, `historyLast`, `historyPrefix`,
  `historyZeroMeasurableEquiv`, `historySplitMeasurableEquiv`, `selfConsumingStepKernel`,
  `selfConsumingMeasure`, `map_historyPrefix_selfConsumingMeasure`,
  `integral_selfConsumingMeasure_zero`, `integral_selfConsumingMeasure_succ`,
  `klDiv_pi_categoricalMeasure`, `klDiv_selfConsumingMeasure_zero`,
  `klDiv_selfConsumingMeasure_succ`: sample histories, Markov step kernel, recursive joint law
  $\bar{\mathbf{P}}_{t, (p)}$, tower integration, and KL chain rule.
* `worstCaseRisk`, `minimaxRisk`, `worstCaseL2SqRisk`, `worstCaseL1Risk`, `minimaxL2SqRisk`,
  `minimaxL1Risk`, `worstCaseL1Risk_le_sqrt_mul_worstCaseL2SqRisk`,
  `subsingleton_stdSimplex_fin_one`, `minimaxL2SqRisk_eq_zero_of_eq_one`,
  `minimaxL1Risk_eq_zero_of_eq_one`: worst-case and minimax risks, boundedness,
  Jensen/Cauchy–Schwarz comparison, and $k = 1$ vanishing.
* `stageErrorProb`, `cumulErrorTerm`, `measureReal_lt_sub_le_stageErrorProb`,
  `stageErrorProb_prefix_eq`, `cumulErrorTerm_eq_sum_Icc`, `cumulErrorTerm_nonneg`,
  `stageErrorProb_le_worstCaseL2SqRisk_div_sq`, `stageErrorProb_one_div_four_mul_le`: stagewise and
  cumulative error terms $g_i(\epsilon), h_t(\epsilon)$ and Markov/Chebyshev bounds.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Section I-E & Section II notation (lines 156–172): `uniformStdSimplex`, `mixStdSimplex`,
  `batchEmpiricalStdSimplex`, `l2SqLoss`, `l1Loss`.
* Definition 1 (lines 165–172) and KL chain rule in Theorem 1 (Appendix A, lines 466–470):
  `SampleHistory`, `StageEstimator`, `selfConsumingStepKernel`, `selfConsumingMeasure`,
  `klDiv_pi_categoricalMeasure`, `klDiv_selfConsumingMeasure_zero`,
  `klDiv_selfConsumingMeasure_succ`.
* Definition 2 (lines 177–183): `worstCaseRisk`, `minimaxRisk`,
  `worstCaseL2SqRisk`, `worstCaseL1Risk`, `minimaxL2SqRisk`, `minimaxL1Risk`.
* Definition 3 (lines 203–209) and Chebyshev/Markov step (lines 304–313, 412–416, 631–636):
  `stageErrorProb`, `cumulErrorTerm`, `stageErrorProb_le_worstCaseL2SqRisk_div_sq`,
  `stageErrorProb_one_div_four_mul_le`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-! ### 1. Simplex Primitives on `Convexity.StdSimplex ℝ≥0 (Fin k)` -/

/-- The uniform probability distribution $p_u$ on `Fin k` (`k ≠ 0`) with weights `1 / k`. -/
@[expose] noncomputable def uniformStdSimplex (k : ℕ) [NeZero k] :
    Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / (k : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_ne_zero.mpr (NeZero.ne k)]

/-- Explicit weight-vector formula for `uniformStdSimplex`. -/
theorem uniformStdSimplex_def (k : ℕ) [NeZero k] :
    (uniformStdSimplex k).weights = Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / (k : ℝ≥0) :=
  rfl

@[simp, grind =]
theorem coe_weights_uniformStdSimplex (k : ℕ) [NeZero k] (j : Fin k) :
    ((uniformStdSimplex k).weights j : ℝ) = 1 / (k : ℝ) := by
  rw [uniformStdSimplex_def]; simp

/-- Convex mixture $\tilde{P}(p_1, p_2, \alpha) := \alpha p_1 + (1 - \alpha) p_2$ on
`Convexity.StdSimplex ℝ≥0 (Fin k)` for `α ∈ [0, 1]`. -/
@[expose] noncomputable def mixStdSimplex {k : ℕ} (p₁ p₂ : Convexity.StdSimplex ℝ≥0 (Fin k))
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    Real.toNNReal α * p₁.weights j + Real.toNNReal (1 - α) * p₂.weights j
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_sum, NNReal.coe_one]
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal α hα.1,
      Real.coe_toNNReal (1 - α) (sub_nonneg.mpr hα.2), Finset.sum_add_distrib, ← Finset.mul_sum,
      p₁.sum_coe_weights, p₂.sum_coe_weights, mul_one, add_sub_cancel]

/-- Explicit weight-vector formula for `mixStdSimplex`. -/
theorem mixStdSimplex_def {k : ℕ} (p₁ p₂ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (mixStdSimplex p₁ p₂ α hα).weights = Finsupp.equivFunOnFinite.symm fun j ↦
      Real.toNNReal α * p₁.weights j + Real.toNNReal (1 - α) * p₂.weights j :=
  rfl

@[simp, grind =]
theorem coe_weights_mixStdSimplex {k : ℕ} (p₁ p₂ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (j : Fin k) :
    ((mixStdSimplex p₁ p₂ α hα).weights j : ℝ) =
      α * (p₁.weights j : ℝ) + (1 - α) * (p₂.weights j : ℝ) := by
  rw [mixStdSimplex_def]
  simp [Real.coe_toNNReal α hα.1, Real.coe_toNNReal (1 - α) (sub_nonneg.mpr hα.2)]

@[simp]
theorem mixStdSimplex_zero {k : ℕ} (p₁ p₂ : Convexity.StdSimplex ℝ≥0 (Fin k))
    (hα : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) : mixStdSimplex p₁ p₂ 0 hα = p₂ := by
  ext j : 2; exact NNReal.coe_injective (by simp)

@[simp]
theorem mixStdSimplex_one {k : ℕ} (p₁ p₂ : Convexity.StdSimplex ℝ≥0 (Fin k))
    (hα : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) : mixStdSimplex p₁ p₂ 1 hα = p₁ := by
  ext j : 2; exact NNReal.coe_injective (by simp)

@[simp]
theorem mixStdSimplex_self {k : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : mixStdSimplex p p α hα = p := by
  ext j : 2; refine NNReal.coe_injective ?_; rw [coe_weights_mixStdSimplex]; ring

/-- Continuity of `mixStdSimplex` in its second simplex argument. -/
@[fun_prop]
theorem continuous_mixStdSimplex_right {k : ℕ} (p₁ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : Continuous fun p₂ ↦ mixStdSimplex p₁ p₂ α hα := by
  rw [Convexity.StdSimplex.continuous_iff_toFun_comp_weights_nnreal, continuous_pi_iff]
  intro j
  have h : (fun p₂ ↦ ((mixStdSimplex p₁ p₂ α hα).weights : Fin k → ℝ≥0) j) =
      fun p₂ : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
        Real.toNNReal α * p₁.weights j + Real.toNNReal (1 - α) * p₂.weights j := by
    ext p₂; rw [mixStdSimplex_def]; simp
  rw [h]; fun_prop

/-- Measurability of `mixStdSimplex` in its second simplex argument. -/
@[fun_prop]
theorem measurable_mixStdSimplex_right {k : ℕ} (p₁ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : Measurable fun p₂ ↦ mixStdSimplex p₁ p₂ α hα :=
  (continuous_mixStdSimplex_right p₁ α hα).measurable

/-- Continuity of `mixStdSimplex` in its first simplex argument. -/
@[fun_prop]
theorem continuous_mixStdSimplex_left {k : ℕ} (p₂ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : Continuous fun p₁ ↦ mixStdSimplex p₁ p₂ α hα := by
  rw [Convexity.StdSimplex.continuous_iff_toFun_comp_weights_nnreal, continuous_pi_iff]
  intro j
  have h : (fun p₁ ↦ ((mixStdSimplex p₁ p₂ α hα).weights : Fin k → ℝ≥0) j) =
      fun p₁ : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
        Real.toNNReal α * p₁.weights j + Real.toNNReal (1 - α) * p₂.weights j := by
    ext p₁; rw [mixStdSimplex_def]; simp
  rw [h]; fun_prop

/-- Measurability of `mixStdSimplex` in its first simplex argument. -/
@[fun_prop]
theorem measurable_mixStdSimplex_left {k : ℕ} (p₂ : Convexity.StdSimplex ℝ≥0 (Fin k)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : Measurable fun p₁ ↦ mixStdSimplex p₁ p₂ α hα :=
  (continuous_mixStdSimplex_left p₂ α hα).measurable

/-- Empirical distribution $\hat{p}_{\mathrm{emp}}(X^n)$ of a batch `x : Fin n → Fin k`, equal to
empirical frequencies for `0 < n` and `uniformStdSimplex k` for `n = 0`. -/
@[expose] noncomputable def batchEmpiricalStdSimplex {k n : ℕ} [NeZero k] (x : Fin n → Fin k) :
    Convexity.StdSimplex ℝ≥0 (Fin k) :=
  if hn : n = 0 then uniformStdSimplex k
  else
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦
        ((Finset.univ.filter fun s : Fin n ↦ x s = j).card : ℝ≥0) / (n : ℝ≥0)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm,
          ← Finset.sum_div]
        have hcard : ∑ j : Fin k, (Finset.univ.filter fun s : Fin n ↦ x s = j).card = n := by
          simpa using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin k))) (f := x) fun s _ ↦ Finset.mem_univ (x s)).symm
        have hsum : (∑ j : Fin k, ((Finset.univ.filter fun s : Fin n ↦ x s = j).card : ℝ≥0)) =
            (n : ℝ≥0) := by exact_mod_cast hcard
        rw [hsum, div_self (Nat.cast_ne_zero.mpr hn)] }

/-- Explicit weight-vector formula for `batchEmpiricalStdSimplex`. -/
theorem batchEmpiricalStdSimplex_def {k n : ℕ} [NeZero k] (x : Fin n → Fin k) :
    (batchEmpiricalStdSimplex x).weights =
      if n = 0 then (uniformStdSimplex k).weights
      else Finsupp.equivFunOnFinite.symm fun j ↦
        ((Finset.univ.filter fun s : Fin n ↦ x s = j).card : ℝ≥0) / (n : ℝ≥0) := by
  unfold batchEmpiricalStdSimplex; split_ifs <;> rfl

/-- For `0 < n`, coordinate `j` of `batchEmpiricalStdSimplex x` equals `#{s | x s = j} / n`. -/
theorem coe_weights_batchEmpiricalStdSimplex_of_pos {k n : ℕ} [NeZero k] (hn : 0 < n)
    (x : Fin n → Fin k) (j : Fin k) :
    ((batchEmpiricalStdSimplex x).weights j : ℝ) =
      ((Finset.univ.filter fun s : Fin n ↦ x s = j).card : ℝ) / (n : ℝ) := by
  rw [batchEmpiricalStdSimplex_def, ite_eq_right hn.ne']; simp

/-- For `n = 0`, `batchEmpiricalStdSimplex x` defaults to `uniformStdSimplex k`. -/
theorem batchEmpiricalStdSimplex_of_zero {k n : ℕ} [NeZero k] (hn : n = 0) (x : Fin n → Fin k) :
    batchEmpiricalStdSimplex x = uniformStdSimplex k := by
  ext j : 2; rw [batchEmpiricalStdSimplex_def, ite_eq_left hn]

/-- Measurability of `batchEmpiricalStdSimplex`. -/
@[fun_prop]
theorem measurable_batchEmpiricalStdSimplex {k n : ℕ} [NeZero k] :
    Measurable (batchEmpiricalStdSimplex (k := k) (n := n)) :=
  measurable_of_finite _

private lemma integral_indicator_eq_categoricalMeasure {k n : ℕ}
    (q : Convexity.StdSimplex ℝ≥0 (Fin k)) (s : Fin n) (j : Fin k) :
    ∫ x : Fin n → Fin k, (if x s = j then (1 : ℝ) else 0)
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) =
      (q.weights j : ℝ) := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) s
  have h := MeasureTheory.integral_map (μ := MeasureTheory.Measure.pi
      fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q)
    (measurable_pi_apply s).aemeasurable
    (measurable_of_finite fun y : Fin k ↦ if y = j then (1 : ℝ) else 0).aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_categoricalMeasure] at h
  simpa using h.symm

private lemma integral_mul_indicator_eq_categoricalMeasure {k n : ℕ}
    (q : Convexity.StdSimplex ℝ≥0 (Fin k)) (s₁ s₂ : Fin n) (j : Fin k) :
    ∫ x : Fin n → Fin k,
        (if x s₁ = j then (1 : ℝ) else 0) * (if x s₂ = j then (1 : ℝ) else 0)
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) =
      if s₁ = s₂ then (q.weights j : ℝ) else (q.weights j : ℝ) ^ 2 := by
  by_cases hs : s₁ = s₂
  · subst hs
    have hsq : (fun x : Fin n → Fin k ↦
        (if x s₁ = j then (1 : ℝ) else 0) * (if x s₁ = j then (1 : ℝ) else 0)) =
        fun x ↦ if x s₁ = j then (1 : ℝ) else 0 := by ext x; split_ifs <;> ring
    rw [ite_eq_left rfl, hsq]
    exact integral_indicator_eq_categoricalMeasure q s₁ j
  · rw [ite_eq_right hs]
    let f : Fin n → Fin k → ℝ := fun _ y ↦ if y = j then 1 else 0
    have hind : iIndepFun (fun s (x : Fin n → Fin k) ↦ f s (x s))
        (MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) :=
      iIndepFun_pi fun s ↦ (measurable_of_finite (f s)).aemeasurable
    have hmul := (hind.indepFun hs).integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    dsimp only [f] at hmul
    rw [hmul]
    change (∫ x : Fin n → Fin k, (if x s₁ = j then (1 : ℝ) else 0) ∂_) *
      (∫ x : Fin n → Fin k, (if x s₂ = j then (1 : ℝ) else 0) ∂_) = (q.weights j : ℝ) ^ 2
    rw [integral_indicator_eq_categoricalMeasure, integral_indicator_eq_categoricalMeasure, sq]

/-- Unbiasedness of `batchEmpiricalStdSimplex` under i.i.d. sampling from `categoricalMeasure q`
(`0 < n`): $\mathbb{E}[\hat{p}_{\mathrm{emp}}(X^n)[j]] = q[j]$. -/
theorem integral_batchEmpiricalStdSimplex {k n : ℕ} [NeZero k] (hn : 0 < n)
    (q : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    ∫ x, ((batchEmpiricalStdSimplex x).weights j : ℝ)
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) =
      (q.weights j : ℝ) := by
  have hfun : (fun x : Fin n → Fin k ↦ ((batchEmpiricalStdSimplex x).weights j : ℝ)) =
      fun x ↦ (1 / (n : ℝ)) * ∑ s : Fin n, (if x s = j then (1 : ℝ) else 0) := by
    ext x; rw [coe_weights_batchEmpiricalStdSimplex_of_pos hn, Finset.card_filter]; push_cast; ring
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
  simp only [integral_indicator_eq_categoricalMeasure, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- Exact second raw moment of coordinate `j` of `batchEmpiricalStdSimplex` (`0 < n`):
$\mathbb{E}[\hat{p}_{\mathrm{emp}}(X^n)[j]^2] = (1 - 1 / n) q[j]^2 + (1 / n) q[j]$. -/
theorem integral_sq_batchEmpiricalStdSimplex {k n : ℕ} [NeZero k] (hn : 0 < n)
    (q : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    ∫ x, ((batchEmpiricalStdSimplex x).weights j : ℝ) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) =
      (1 - 1 / (n : ℝ)) * (q.weights j : ℝ) ^ 2 + 1 / (n : ℝ) * (q.weights j : ℝ) := by
  have hfun : (fun x : Fin n → Fin k ↦ ((batchEmpiricalStdSimplex x).weights j : ℝ) ^ 2) =
      fun x ↦ (1 / (n : ℝ) ^ 2) * ∑ s₁ : Fin n, ∑ s₂ : Fin n,
        (if x s₁ = j then (1 : ℝ) else 0) * (if x s₂ = j then (1 : ℝ) else 0) := by
    ext x; rw [coe_weights_batchEmpiricalStdSimplex_of_pos hn, Finset.card_filter]
    push_cast; rw [div_pow, sq (∑ _ : Fin n, _), Finset.sum_mul_sum]; ring
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
  have hinner : ∀ s₁ : Fin n,
      (∫ x, (∑ s₂ : Fin n,
          (if x s₁ = j then (1 : ℝ) else 0) * (if x s₂ = j then (1 : ℝ) else 0))
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q)) =
        (q.weights j : ℝ) + ((n : ℝ) - 1) * (q.weights j : ℝ) ^ 2 := by
    intro s₁
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
    simp only [integral_mul_indicator_eq_categoricalMeasure]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁), ite_eq_left rfl,
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]; ring

/-- Exact variance of coordinate `j` of `batchEmpiricalStdSimplex` (`0 < n`):
$\mathbb{E}[(\hat{p}_{\mathrm{emp}}(X^n)[j] - q[j])^2] = q[j](1 - q[j]) / n$. -/
theorem integral_sub_sq_batchEmpiricalStdSimplex {k n : ℕ} [NeZero k] (hn : 0 < n)
    (q : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    ∫ x, (((batchEmpiricalStdSimplex x).weights j : ℝ) - (q.weights j : ℝ)) ^ 2
        ∂(MeasureTheory.Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) =
      (q.weights j : ℝ) * (1 - (q.weights j : ℝ)) / (n : ℝ) := by
  have hexp : (fun x : Fin n → Fin k ↦
      (((batchEmpiricalStdSimplex x).weights j : ℝ) - (q.weights j : ℝ)) ^ 2) =
      fun x ↦ (((batchEmpiricalStdSimplex x).weights j : ℝ) ^ 2 -
        2 * (q.weights j : ℝ) * ((batchEmpiricalStdSimplex x).weights j : ℝ)) +
        (q.weights j : ℝ) ^ 2 := by ext x; ring
  rw [hexp, MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, integral_sq_batchEmpiricalStdSimplex hn q j,
    integral_batchEmpiricalStdSimplex hn q j]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]; ring

/-! ### 2. Squared $\ell_2$ and $\ell_1$ Losses on `Convexity.StdSimplex ℝ≥0 (Fin k)` -/

/-- Squared Euclidean ($\ell_2^2$) loss $\sum_{j=1}^k (p[j] - q[j])^2$ on the $k$-simplex. -/
@[expose] noncomputable def l2SqLoss {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  ∑ j : Fin k, ((p.weights j : ℝ) - (q.weights j : ℝ)) ^ 2

/-- Explicit coordinate-sum formula for `l2SqLoss`. -/
theorem l2SqLoss_def {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l2SqLoss p q = ∑ j : Fin k, ((p.weights j : ℝ) - (q.weights j : ℝ)) ^ 2 := rfl

/-- Total-variation ($\ell_1$) loss $\sum_{j=1}^k |p[j] - q[j]|$ on the $k$-simplex. -/
@[expose] noncomputable def l1Loss {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : ℝ :=
  ∑ j : Fin k, |(p.weights j : ℝ) - (q.weights j : ℝ)|

/-- Explicit coordinate-sum formula for `l1Loss`. -/
theorem l1Loss_def {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l1Loss p q = ∑ j : Fin k, |(p.weights j : ℝ) - (q.weights j : ℝ)| := rfl

/-- Symmetry of `l2SqLoss`. -/
theorem l2SqLoss_comm {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l2SqLoss p q = l2SqLoss q p := Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `l1Loss`. -/
theorem l1Loss_comm {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l1Loss p q = l1Loss q p :=
  Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (p.weights j : ℝ) (q.weights j : ℝ)

@[simp]
theorem l2SqLoss_self {k : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin k)) : l2SqLoss p p = 0 := by
  simp [l2SqLoss_def]

@[simp]
theorem l1Loss_self {k : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin k)) : l1Loss p p = 0 := by
  simp [l1Loss_def]

/-- Nonnegativity of `l2SqLoss`. -/
theorem l2SqLoss_nonneg {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : 0 ≤ l2SqLoss p q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `l1Loss`. -/
theorem l1Loss_nonneg {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : 0 ≤ l1Loss p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Universal upper bound $\ell_1(p, q) \le 2$ for simplex distributions `p, q`. -/
theorem l1Loss_le_two {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : l1Loss p q ≤ 2 := by
  calc
    l1Loss p q ≤ ∑ j : Fin k, ((p.weights j : ℝ) + (q.weights j : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ abs_sub_le_iff.mpr
        ⟨by linarith [NNReal.coe_nonneg (q.weights j)],
         by linarith [NNReal.coe_nonneg (p.weights j)]⟩
    _ = (∑ j : Fin k, (p.weights j : ℝ)) + ∑ j : Fin k, (q.weights j : ℝ) :=
      Finset.sum_add_distrib
    _ = 2 := by rw [p.sum_coe_weights, q.sum_coe_weights]; norm_num

/-- Universal upper bound $\ell_2^2(p, q) \le 2$ for simplex distributions `p, q`. -/
theorem l2SqLoss_le_two {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) : l2SqLoss p q ≤ 2 := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (l1Loss_le_two p q)
  have hp1 : (p.weights j : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one j
  have hq1 : (q.weights j : ℝ) ≤ 1 := by exact_mod_cast q.weights_apply_le_one j
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_iff.mpr
    ⟨by linarith [NNReal.coe_nonneg (q.weights j)],
     by linarith [NNReal.coe_nonneg (p.weights j)]⟩)

/-- For `p : Convexity.StdSimplex ℝ≥0 (Fin k)` (`k ≠ 0`),
$\sum_{j=1}^k p[j](1 - p[j]) \le 1 - 1 / k$. -/
theorem sum_weights_mul_one_sub_le {k : ℕ} [NeZero k] (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    ∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ)) ≤ 1 - 1 / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hsq_nonneg : 0 ≤ ∑ j : Fin k, ((p.weights j : ℝ) - 1 / (k : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ j : Fin k, ((p.weights j : ℝ) - 1 / (k : ℝ)) ^ 2) +
      (∑ j : Fin k, (p.weights j : ℝ) * (1 - (p.weights j : ℝ))) =
      ∑ j : Fin k, ((1 - 2 / (k : ℝ)) * (p.weights j : ℝ) + 1 / (k : ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (∑ j : Fin k, ((1 - 2 / (k : ℝ)) * (p.weights j : ℝ) + 1 / (k : ℝ) ^ 2)) =
      1 - 1 / (k : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_coe_weights, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]; ring
  linarith

/-- Squared $\ell_2$ distance from `uniformStdSimplex k` to `p` is at most `1 - 1 / k`. -/
theorem l2SqLoss_uniformStdSimplex_left_le {k : ℕ} [NeZero k]
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l2SqLoss (uniformStdSimplex k) p ≤ 1 - 1 / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hdiff : l2SqLoss (uniformStdSimplex k) p =
      (∑ j : Fin k, (p.weights j : ℝ) ^ 2) - 1 / (k : ℝ) := by
    rw [l2SqLoss_def]; simp only [coe_weights_uniformStdSimplex]
    have hexp : (∑ j : Fin k, (1 / (k : ℝ) - (p.weights j : ℝ)) ^ 2) =
        (∑ j : Fin k, (p.weights j : ℝ) ^ 2) -
          (2 / (k : ℝ)) * (∑ j : Fin k, (p.weights j : ℝ)) + ∑ _ : Fin k, 1 / (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, p.sum_coe_weights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hk_ne]; ring
  have hsum_sq_le : ∑ j : Fin k, (p.weights j : ℝ) ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ by
      rw [sq]
      exact mul_le_of_le_one_left (NNReal.coe_nonneg _)
        (by exact_mod_cast p.weights_apply_le_one j)).trans p.sum_coe_weights.le
  linarith

/-- Cauchy–Schwarz comparison $\ell_1(p, q) \le \sqrt{k \cdot \ell_2^2(p, q)}$ on the
$k$-simplex. -/
theorem l1Loss_le_sqrt_mul_l2SqLoss {k : ℕ} (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    l1Loss p q ≤ Real.sqrt ((k : ℝ) * l2SqLoss p q) := by
  refine Real.le_sqrt_of_sq_le ?_
  simpa [l1Loss_def, l2SqLoss_def, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ))
      (fun j ↦ |(p.weights j : ℝ) - (q.weights j : ℝ)|)

/-! ### 3. Sample Histories, Sequential Estimators, and Joint Self-Consuming Law -/

/-- Accumulated sample history $(X_0^{n_0}, \dots, X_t^{n_t})$ up to stage `t`. -/
abbrev SampleHistory (n : ℕ → ℕ) (k t : ℕ) : Type := ∀ i : Fin (t + 1), Fin (n i.1) → Fin k

/-- A deterministic stage-`i` estimator mapping `SampleHistory n k i` into the $k$-simplex. -/
abbrev StageEstimator (n : ℕ → ℕ) (k i : ℕ) : Type :=
  SampleHistory n k i → Convexity.StdSimplex ℝ≥0 (Fin k)

section HistoryProjections

variable {n : ℕ → ℕ} {k : ℕ}

/-- Prefix of the first `t + 1` batches extracted from a stage-`(t + 1)` sample history. -/
@[expose] def historyInit {t : ℕ} (x : SampleHistory n k (t + 1)) : SampleHistory n k t :=
  fun i ↦ x i.castSucc

/-- Explicit formula for `historyInit`. -/
theorem historyInit_def {t : ℕ} (x : SampleHistory n k (t + 1)) :
    historyInit x = fun i : Fin (t + 1) ↦ x i.castSucc := rfl

@[simp, grind =]
theorem historyInit_apply {t : ℕ} (x : SampleHistory n k (t + 1)) (i : Fin (t + 1)) :
    historyInit x i = x i.castSucc := rfl

/-- Measurability of `historyInit`. -/
@[fun_prop]
theorem measurable_historyInit {t : ℕ} : Measurable (historyInit (n := n) (k := k) (t := t)) :=
  measurable_of_finite _

/-- Final batch $X_t^{n_t}$ of a stage-`t` sample history. -/
@[expose] def historyLast {t : ℕ} (x : SampleHistory n k t) : Fin (n t) → Fin k :=
  x (Fin.last t)

/-- Explicit formula for `historyLast`. -/
theorem historyLast_def {t : ℕ} (x : SampleHistory n k t) : historyLast x = x (Fin.last t) := rfl

@[simp, grind =]
theorem historyLast_apply {t : ℕ} (x : SampleHistory n k t) (s : Fin (n t)) :
    historyLast x s = x (Fin.last t) s := rfl

/-- Measurability of `historyLast`. -/
@[fun_prop]
theorem measurable_historyLast {t : ℕ} : Measurable (historyLast (n := n) (k := k) (t := t)) :=
  measurable_of_finite _

/-- Restriction of a stage-`t` sample history to its stage-`i` prefix for `i ≤ t`. -/
@[expose] def historyPrefix {i t : ℕ} (hi : i ≤ t) (x : SampleHistory n k t) :
    SampleHistory n k i :=
  fun j ↦ x (Fin.castLE (Nat.add_le_add_right hi 1) j)

/-- Explicit formula for `historyPrefix`. -/
theorem historyPrefix_def {i t : ℕ} (hi : i ≤ t) (x : SampleHistory n k t) :
    historyPrefix hi x = fun j : Fin (i + 1) ↦ x (Fin.castLE (Nat.add_le_add_right hi 1) j) := rfl

@[simp, grind =]
theorem historyPrefix_apply {i t : ℕ} (hi : i ≤ t) (x : SampleHistory n k t) (j : Fin (i + 1)) :
    historyPrefix hi x j = x (Fin.castLE (Nat.add_le_add_right hi 1) j) := rfl

@[simp]
theorem historyPrefix_self {t : ℕ} (h : t ≤ t) (x : SampleHistory n k t) :
    historyPrefix h x = x := rfl

/-- Restricting a stage-`(t + 1)` history to stage `i ≤ t` factors through `historyInit`. -/
theorem historyPrefix_of_le_succ {i t : ℕ} (hi : i ≤ t) (h : i ≤ t + 1)
    (x : SampleHistory n k (t + 1)) : historyPrefix h x = historyPrefix hi (historyInit x) := rfl

/-- Measurability of `historyPrefix`. -/
@[fun_prop]
theorem measurable_historyPrefix {i t : ℕ} (hi : i ≤ t) :
    Measurable (historyPrefix (n := n) (k := k) hi) := measurable_of_finite _

/-- Measurable equivalence identifying `SampleHistory n k 0` with `Fin (n 0) → Fin k`. -/
@[expose] def historyZeroMeasurableEquiv : SampleHistory n k 0 ≃ᵐ (Fin (n 0) → Fin k) where
  toFun x := x 0
  invFun x₀ i := Fin.cases x₀ (fun j ↦ Fin.elim0 j) i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  right_inv _ := rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

@[simp]
theorem historyZeroMeasurableEquiv_apply (x : SampleHistory n k 0) :
    historyZeroMeasurableEquiv x = x 0 := rfl

@[simp]
theorem historyZeroMeasurableEquiv_symm_apply (x₀ : Fin (n 0) → Fin k) :
    historyZeroMeasurableEquiv.symm x₀ 0 = x₀ := rfl

/-- Measurable equivalence splitting `SampleHistory n k (t + 1)` into `(historyInit, historyLast)`.
-/
@[expose] def historySplitMeasurableEquiv {t : ℕ} :
    SampleHistory n k (t + 1) ≃ᵐ SampleHistory n k t × (Fin (n (t + 1)) → Fin k) where
  toFun x := (historyInit x, historyLast x)
  invFun p := Fin.snoc (α := fun i : Fin (t + 2) ↦ Fin (n i.1) → Fin k) p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := Prod.ext
    (funext fun i ↦ Fin.snoc_castSucc (α := fun j : Fin (t + 2) ↦ Fin (n j.1) → Fin k) p.2 p.1 i)
    (Fin.snoc_last (α := fun j : Fin (t + 2) ↦ Fin (n j.1) → Fin k) p.2 p.1)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

@[simp]
theorem historySplitMeasurableEquiv_apply {t : ℕ} (x : SampleHistory n k (t + 1)) :
    historySplitMeasurableEquiv x = (historyInit x, historyLast x) := rfl

@[simp]
theorem historyInit_historySplitMeasurableEquiv_symm {t : ℕ}
    (p : SampleHistory n k t × (Fin (n (t + 1)) → Fin k)) :
    historyInit (historySplitMeasurableEquiv.symm p) = p.1 :=
  congrArg Prod.fst (historySplitMeasurableEquiv.apply_symm_apply p)

@[simp]
theorem historyLast_historySplitMeasurableEquiv_symm {t : ℕ}
    (p : SampleHistory n k t × (Fin (n (t + 1)) → Fin k)) :
    historyLast (historySplitMeasurableEquiv.symm p) = p.2 :=
  congrArg Prod.snd (historySplitMeasurableEquiv.apply_symm_apply p)

@[simp]
theorem historySplitMeasurableEquiv_symm_apply_castSucc {t : ℕ}
    (p : SampleHistory n k t × (Fin (n (t + 1)) → Fin k)) (i : Fin (t + 1)) :
    historySplitMeasurableEquiv.symm p i.castSucc = p.1 i :=
  congrFun (historyInit_historySplitMeasurableEquiv_symm p) i

@[simp]
theorem historySplitMeasurableEquiv_symm_apply_last {t : ℕ}
    (p : SampleHistory n k t × (Fin (n (t + 1)) → Fin k)) :
    historySplitMeasurableEquiv.symm p (Fin.last (t + 1)) = p.2 :=
  historyLast_historySplitMeasurableEquiv_symm p

end HistoryProjections

/-- Markov transition kernel generating batch $X_{t+1}^{n_{t+1}} \sim \tilde{P}(p, \hat{P}_t,
\alpha_{t+1})^{n_{t+1}}$ given the stage-`t` history. -/
@[expose] noncomputable def selfConsumingStepKernel {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : StageEstimator n k t)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    Kernel (SampleHistory n k t) (Fin (n (t + 1)) → Fin k) :=
  ⟨fun x ↦ MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
    TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est x) α_next hα),
    measurable_of_finite _⟩

/-- Explicit definition of `selfConsumingStepKernel`. -/
theorem selfConsumingStepKernel_def {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : StageEstimator n k t)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    selfConsumingStepKernel n α_next hα est p =
      ⟨fun x ↦ MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
        TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est x) α_next hα),
        measurable_of_finite _⟩ := rfl

@[simp, grind =]
theorem selfConsumingStepKernel_apply {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : StageEstimator n k t)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (x : SampleHistory n k t) :
    selfConsumingStepKernel n α_next hα est p x =
      MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
        TauCeti.Probability.categoricalMeasure (mixStdSimplex p (est x) α_next hα) := rfl

/-- `selfConsumingStepKernel` is a Markov kernel. -/
instance instIsMarkovKernelSelfConsumingStepKernel {k t : ℕ} (n : ℕ → ℕ) (α_next : ℝ)
    (hα : α_next ∈ Set.Icc (0 : ℝ) 1) (est : StageEstimator n k t)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    IsMarkovKernel (selfConsumingStepKernel n α_next hα est p) where
  isProbabilityMeasure x := by rw [selfConsumingStepKernel_apply]; infer_instance

/-- Recursive joint distribution $\bar{\mathbf{P}}_{t, (p)}$ of the self-consuming sample sequence
$(X_0^{n_0}, \dots, X_t^{n_t})$ under true distribution `p`. -/
@[expose] noncomputable def selfConsumingMeasure {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) :
    (t : ℕ) → (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1) →
      (pHat : ∀ i : Fin t, StageEstimator n k i.1) → (p : Convexity.StdSimplex ℝ≥0 (Fin k)) →
      MeasureTheory.Measure (SampleHistory n k t)
  | 0, _, _, p =>
      (MeasureTheory.Measure.pi fun _ : Fin (n 0) ↦
        TauCeti.Probability.categoricalMeasure p).map historyZeroMeasurableEquiv.symm
  | t + 1, hα, pHat, p =>
      ((selfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p) ⊗ₘ
        selfConsumingStepKernel n (α (t + 1))
          (hα (t + 1) (Nat.succ_pos t) le_rfl) (pHat (Fin.last t)) p).map
        historySplitMeasurableEquiv.symm

/-- Stage-`0` unfolding equation for `selfConsumingMeasure`. -/
theorem selfConsumingMeasure_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ 0 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin 0, StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    selfConsumingMeasure n α 0 hα pHat p =
      (MeasureTheory.Measure.pi fun _ : Fin (n 0) ↦
        TauCeti.Probability.categoricalMeasure p).map historyZeroMeasurableEquiv.symm := rfl

/-- Stage-`(t + 1)` recursive unfolding equation for `selfConsumingMeasure`. -/
theorem selfConsumingMeasure_succ {k t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    selfConsumingMeasure n α (t + 1) hα pHat p =
      ((selfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p) ⊗ₘ
        selfConsumingStepKernel n (α (t + 1))
          (hα (t + 1) (Nat.succ_pos t) le_rfl) (pHat (Fin.last t)) p).map
        historySplitMeasurableEquiv.symm := rfl

/-- Congruence of `selfConsumingMeasure` when schedules and estimators agree on stages `≤ t`. -/
theorem selfConsumingMeasure_congr {k t : ℕ} (n : ℕ → ℕ) {α₁ α₂ : ℕ → ℝ}
    (hα₁ : ∀ i, 1 ≤ i → i ≤ t → α₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : ∀ i, 1 ≤ i → i ≤ t → α₂ i ∈ Set.Icc (0 : ℝ) 1)
    {pHat₁ pHat₂ : ∀ i : Fin t, StageEstimator n k i.1}
    (hα_eq : ∀ i, 1 ≤ i → i ≤ t → α₁ i = α₂ i) (hpHat_eq : ∀ i : Fin t, pHat₁ i = pHat₂ i)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    selfConsumingMeasure n α₁ t hα₁ pHat₁ p = selfConsumingMeasure n α₂ t hα₂ pHat₂ p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [selfConsumingMeasure_succ, selfConsumingMeasure_succ]
    have hprev := ih (fun i hi₁ hi₂ ↦ hα₁ i hi₁ (Nat.le_succ_of_le hi₂))
      (fun i hi₁ hi₂ ↦ hα₂ i hi₁ (Nat.le_succ_of_le hi₂))
      (fun i hi₁ hi₂ ↦ hα_eq i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ hpHat_eq i.castSucc)
    have hker : selfConsumingStepKernel n (α₁ (t + 1))
        (hα₁ (t + 1) (Nat.succ_pos t) le_rfl) (pHat₁ (Fin.last t)) p =
        selfConsumingStepKernel n (α₂ (t + 1))
          (hα₂ (t + 1) (Nat.succ_pos t) le_rfl) (pHat₂ (Fin.last t)) p := by
      ext x : 1; simp only [selfConsumingStepKernel_apply, hpHat_eq (Fin.last t)]
      congr 1; funext _; congr 1; ext j : 2
      exact NNReal.coe_injective (by simp [hα_eq (t + 1) (Nat.succ_pos t) le_rfl])
    rw [hprev, hker]

/-- `selfConsumingMeasure` is a probability measure at every stage `t`. -/
instance instIsProbabilityMeasureSelfConsumingMeasure {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    MeasureTheory.IsProbabilityMeasure (selfConsumingMeasure n α t hα pHat p) := by
  induction t with
  | zero => rw [selfConsumingMeasure_zero]; infer_instance
  | succ t ih =>
    rw [selfConsumingMeasure_succ]
    have hprob := ih (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc)
    infer_instance

/-- Marginalizing `selfConsumingMeasure` at stage `t + 1` along `historyInit` recovers stage `t`. -/
theorem map_historyInit_selfConsumingMeasure {k t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    (selfConsumingMeasure n α (t + 1) hα pHat p).map historyInit =
      selfConsumingMeasure n α t
        (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p := by
  rw [selfConsumingMeasure_succ, MeasureTheory.Measure.map_map measurable_historyInit
      historySplitMeasurableEquiv.symm.measurable]
  have hcomp : historyInit ∘ (historySplitMeasurableEquiv (n := n) (k := k) (t := t)).symm =
      Prod.fst := funext historyInit_historySplitMeasurableEquiv_symm
  rw [hcomp, ← MeasureTheory.Measure.fst, MeasureTheory.Measure.fst_compProd]

/-- Marginalizing `selfConsumingMeasure` at stage `t` along `historyPrefix hi` (`i ≤ t`) recovers
the stage-`i` self-consuming law. -/
theorem map_historyPrefix_selfConsumingMeasure {k i t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (hi : i ≤ t)
    (hα : ∀ j, 1 ≤ j → j ≤ t → α j ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ j : Fin t, StageEstimator n k j.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    (selfConsumingMeasure n α t hα pHat p).map (historyPrefix hi) =
      selfConsumingMeasure n α i
        (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans hi)) (fun j ↦ pHat (Fin.castLE hi j)) p := by
  induction t with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    change (selfConsumingMeasure n α 0 hα pHat p).map id = _; rw [MeasureTheory.Measure.map_id]; rfl
  | succ t ih =>
    rcases Nat.of_le_succ hi with hle | rfl
    · have hcomp : historyPrefix (n := n) (k := k) hi = historyPrefix hle ∘ historyInit := rfl
      rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_historyPrefix hle)
          measurable_historyInit, map_historyInit_selfConsumingMeasure,
        ih hle (fun j hj₁ hj₂ ↦ hα j hj₁ (Nat.le_succ_of_le hj₂)) (fun j ↦ pHat j.castSucc)]
      rfl
    · change (selfConsumingMeasure n α (t + 1) hα pHat p).map id = _
      rw [MeasureTheory.Measure.map_id]; rfl

/-- Stage-`0` integration against `selfConsumingMeasure`. -/
theorem integral_selfConsumingMeasure_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ 0 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin 0, StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k))
    (f : SampleHistory n k 0 → ℝ) :
    ∫ x, f x ∂selfConsumingMeasure n α 0 hα pHat p =
      ∫ x₀, f (historyZeroMeasurableEquiv.symm x₀)
        ∂(MeasureTheory.Measure.pi fun _ : Fin (n 0) ↦ TauCeti.Probability.categoricalMeasure p) :=
  by rw [selfConsumingMeasure_zero, MeasureTheory.integral_map
      historyZeroMeasurableEquiv.symm.measurable.aemeasurable
      (measurable_of_finite f).aestronglyMeasurable]

/-- Stage-`(t + 1)` tower integration formula for `selfConsumingMeasure`. -/
theorem integral_selfConsumingMeasure_succ {k t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k))
    (f : SampleHistory n k (t + 1) → ℝ) :
    ∫ x, f x ∂selfConsumingMeasure n α (t + 1) hα pHat p =
      ∫ x_prev,
        (∫ x_next, f (historySplitMeasurableEquiv.symm (x_prev, x_next))
          ∂(MeasureTheory.Measure.pi fun _ : Fin (n (t + 1)) ↦
            TauCeti.Probability.categoricalMeasure
              (mixStdSimplex p (pHat (Fin.last t) x_prev) (α (t + 1))
                (hα (t + 1) (Nat.succ_pos t) le_rfl))))
        ∂selfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p := by
  rw [selfConsumingMeasure_succ,
    MeasureTheory.integral_map historySplitMeasurableEquiv.symm.measurable.aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,
    MeasureTheory.Measure.integral_compProd MeasureTheory.Integrable.of_finite]
  rfl

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  calc
    InformationTheory.klDiv μ ν
      = InformationTheory.klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
          rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable,
            MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
          simp
    _ ≤ InformationTheory.klDiv (μ.map e) (ν.map e) :=
          InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Tensorization of Kullback–Leibler divergence for `m`-fold products of categorical measures:
$D_{\mathrm{KL}}(p^{\otimes m} \| q^{\otimes m}) = m \, D_{\mathrm{KL}}(p \| q)$. -/
theorem klDiv_pi_categoricalMeasure {k : ℕ} (m : ℕ) (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    InformationTheory.klDiv
        (MeasureTheory.Measure.pi fun _ : Fin m ↦ TauCeti.Probability.categoricalMeasure p)
        (MeasureTheory.Measure.pi fun _ : Fin m ↦ TauCeti.Probability.categoricalMeasure q) =
      (m : ℝ≥0∞) * InformationTheory.klDiv
        (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure q) := by
  induction m with
  | zero =>
    let e := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → Fin k) Unit
    rw [← klDiv_map_measurableEquiv e,
      (MeasureTheory.measurePreserving_pi_empty
        (fun _ : Fin 0 ↦ TauCeti.Probability.categoricalMeasure p)).map_eq,
      (MeasureTheory.measurePreserving_pi_empty
        (fun _ : Fin 0 ↦ TauCeti.Probability.categoricalMeasure q)).map_eq,
      InformationTheory.klDiv_self, Nat.cast_zero, zero_mul]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin k) 0
    rw [← klDiv_map_measurableEquiv e,
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure p) 0).map_eq,
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure q) 0).map_eq,
      TauCeti.klDiv_prod_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Stage-`0` Kullback–Leibler divergence between `selfConsumingMeasure` laws:
$D_{\mathrm{KL}}(\bar{\mathbf{P}}_{0, (p)} \| \bar{\mathbf{P}}_{0, (q)}) =
n_0 D_{\mathrm{KL}}(p \| q)$. -/
theorem klDiv_selfConsumingMeasure_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ 0 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin 0, StageEstimator n k i.1) (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    InformationTheory.klDiv
        (selfConsumingMeasure n α 0 hα pHat p) (selfConsumingMeasure n α 0 hα pHat q) =
      (n 0 : ℝ≥0∞) * InformationTheory.klDiv
        (TauCeti.Probability.categoricalMeasure p)
        (TauCeti.Probability.categoricalMeasure q) := by
  rw [selfConsumingMeasure_zero, selfConsumingMeasure_zero,
    klDiv_map_measurableEquiv historyZeroMeasurableEquiv.symm, klDiv_pi_categoricalMeasure]

/-- Exact conditional chain rule for `selfConsumingMeasure` at stage `t + 1`. -/
theorem klDiv_selfConsumingMeasure_succ {k t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ i, 1 ≤ i → i ≤ t + 1 → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin (t + 1), StageEstimator n k i.1) (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    InformationTheory.klDiv
        (selfConsumingMeasure n α (t + 1) hα pHat p)
        (selfConsumingMeasure n α (t + 1) hα pHat q) =
      InformationTheory.klDiv
        (selfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p)
        (selfConsumingMeasure n α t
          (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) q) +
      (n (t + 1) : ℝ≥0∞) *
        ∫⁻ x, InformationTheory.klDiv
          (TauCeti.Probability.categoricalMeasure
            (mixStdSimplex p (pHat (Fin.last t) x) (α (t + 1))
              (hα (t + 1) (Nat.succ_pos t) le_rfl)))
          (TauCeti.Probability.categoricalMeasure
            (mixStdSimplex q (pHat (Fin.last t) x) (α (t + 1))
              (hα (t + 1) (Nat.succ_pos t) le_rfl)))
          ∂selfConsumingMeasure n α t
            (fun i hi₁ hi₂ ↦ hα i hi₁ (Nat.le_succ_of_le hi₂)) (fun i ↦ pHat i.castSucc) p := by
  rw [selfConsumingMeasure_succ, selfConsumingMeasure_succ,
    klDiv_map_measurableEquiv historySplitMeasurableEquiv.symm,
    TauCeti.klDiv_compProd_eq_add_lintegral]
  simp only [selfConsumingStepKernel_apply, klDiv_pi_categoricalMeasure]
  rw [MeasureTheory.lintegral_const_mul _ (measurable_of_finite _)]

/-! ### 4. Worst-Case and Stagewise Minimax Risks -/

/-- Worst-case expected loss $\sup_{p \in \Delta_k} \mathbb{E}_{\bar{\mathbf{P}}_{t, (p)}}
[\ell(\hat{p}_t(X_0^{n_0}, \dots, X_t^{n_t}), p)]$ of a stage-`t` estimator `est`. -/
@[expose] noncomputable def worstCaseRisk {k : ℕ}
    (loss : Convexity.StdSimplex ℝ≥0 (Fin k) → Convexity.StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (est : StageEstimator n k t) : ℝ :=
  ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k),
    ∫ x, loss (est x) p ∂selfConsumingMeasure n α t hα pHat p

/-- Explicit formula for `worstCaseRisk`. -/
theorem worstCaseRisk_def {k : ℕ}
    (loss : Convexity.StdSimplex ℝ≥0 (Fin k) → Convexity.StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (est : StageEstimator n k t) :
    worstCaseRisk loss n α t hα pHat est =
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k),
        ∫ x, loss (est x) p ∂selfConsumingMeasure n α t hα pHat p := rfl

/-- Stage-`t` minimax risk $r^\ell_{t, k} = \inf_{\hat{p}_t} \sup_{p \in \Delta_k}
\mathbb{E}_{\bar{\mathbf{P}}_{t, (p)}}[\ell(\hat{p}_t(X_0^{n_0}, \dots, X_t^{n_t}), p)]$. -/
@[expose] noncomputable def minimaxRisk {k : ℕ}
    (loss : Convexity.StdSimplex ℝ≥0 (Fin k) → Convexity.StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) : ℝ :=
  ⨅ est : StageEstimator n k t, worstCaseRisk loss n α t hα pHat est

/-- Explicit formula for `minimaxRisk`. -/
theorem minimaxRisk_def {k : ℕ}
    (loss : Convexity.StdSimplex ℝ≥0 (Fin k) → Convexity.StdSimplex ℝ≥0 (Fin k) → ℝ)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) :
    minimaxRisk loss n α t hα pHat =
      ⨅ est : StageEstimator n k t, worstCaseRisk loss n α t hα pHat est := rfl

private instance instNonemptyFinOfNeZero {k : ℕ} [NeZero k] : Nonempty (Fin k) :=
  ⟨⟨0, NeZero.pos k⟩⟩

private lemma integral_loss_le_of_le {k : ℕ} {n : ℕ → ℕ} {α : ℕ → ℝ} {t : ℕ}
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (p : Convexity.StdSimplex ℝ≥0 (Fin k))
    {g : SampleHistory n k t → ℝ} {C : ℝ} (hg : ∀ x, g x ≤ C) :
    ∫ x, g x ∂selfConsumingMeasure n α t hα pHat p ≤ C := by
  refine (MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
    MeasureTheory.Integrable.of_finite hg).trans_eq ?_
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

/-- The family of expected $\ell_2^2$ losses over `p` is bounded above by `2`. -/
theorem bddAbove_range_integral_l2SqLoss {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (est : StageEstimator n k t) :
    BddAbove (Set.range fun p : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      ∫ x, l2SqLoss (est x) p ∂selfConsumingMeasure n α t hα pHat p) :=
  ⟨2, by
    rintro _ ⟨p, rfl⟩; exact integral_loss_le_of_le hα pHat p fun x ↦ l2SqLoss_le_two (est x) p⟩

/-- The family of expected $\ell_1$ losses over `p` is bounded above by `2`. -/
theorem bddAbove_range_integral_l1Loss {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) (est : StageEstimator n k t) :
    BddAbove (Set.range fun p : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      ∫ x, l1Loss (est x) p ∂selfConsumingMeasure n α t hα pHat p) :=
  ⟨2, by
    rintro _ ⟨p, rfl⟩; exact integral_loss_le_of_le hα pHat p fun x ↦ l1Loss_le_two (est x) p⟩

section RiskDefs

variable {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
  (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
  (pHat : ∀ i : Fin t, StageEstimator n k i.1)

/-- Worst-case expected $\ell_2^2$ risk of a stage-`t` estimator `est`. -/
@[expose] noncomputable def worstCaseL2SqRisk (est : StageEstimator n k t) : ℝ :=
  worstCaseRisk l2SqLoss n α t hα pHat est

/-- Explicit definition of `worstCaseL2SqRisk`. -/
theorem worstCaseL2SqRisk_def (est : StageEstimator n k t) :
    worstCaseL2SqRisk n α t hα pHat est = worstCaseRisk l2SqLoss n α t hα pHat est := rfl

/-- Worst-case expected $\ell_1$ risk of a stage-`t` estimator `est`. -/
@[expose] noncomputable def worstCaseL1Risk (est : StageEstimator n k t) : ℝ :=
  worstCaseRisk l1Loss n α t hα pHat est

/-- Explicit definition of `worstCaseL1Risk`. -/
theorem worstCaseL1Risk_def (est : StageEstimator n k t) :
    worstCaseL1Risk n α t hα pHat est = worstCaseRisk l1Loss n α t hα pHat est := rfl

/-- Stage-`t` minimax $\ell_2^2$ risk $r^{\ell_2^2}_{t, k}$. -/
@[expose] noncomputable def minimaxL2SqRisk : ℝ := minimaxRisk l2SqLoss n α t hα pHat

/-- Explicit definition of `minimaxL2SqRisk`. -/
theorem minimaxL2SqRisk_def :
    minimaxL2SqRisk n α t hα pHat = minimaxRisk l2SqLoss n α t hα pHat := rfl

/-- Stage-`t` minimax $\ell_1$ risk $r^{\ell_1}_{t, k}$. -/
@[expose] noncomputable def minimaxL1Risk : ℝ := minimaxRisk l1Loss n α t hα pHat

/-- Explicit definition of `minimaxL1Risk`. -/
theorem minimaxL1Risk_def :
    minimaxL1Risk n α t hα pHat = minimaxRisk l1Loss n α t hα pHat := rfl

/-- Expected $\ell_2^2$ loss at any `p` is at most `worstCaseL2SqRisk`. -/
theorem le_worstCaseL2SqRisk (est : StageEstimator n k t) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    ∫ x, l2SqLoss (est x) p ∂selfConsumingMeasure n α t hα pHat p ≤
      worstCaseL2SqRisk n α t hα pHat est :=
  le_ciSup (bddAbove_range_integral_l2SqLoss n α t hα pHat est) p

/-- Expected $\ell_1$ loss at any `p` is at most `worstCaseL1Risk`. -/
theorem le_worstCaseL1Risk (est : StageEstimator n k t) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    ∫ x, l1Loss (est x) p ∂selfConsumingMeasure n α t hα pHat p ≤
      worstCaseL1Risk n α t hα pHat est :=
  le_ciSup (bddAbove_range_integral_l1Loss n α t hα pHat est) p

end RiskDefs

section RiskBounds

variable {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
  (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
  (pHat : ∀ i : Fin t, StageEstimator n k i.1)

/-- Universal property of `worstCaseL2SqRisk`. -/
theorem worstCaseL2SqRisk_le_iff (est : StageEstimator n k t) {B : ℝ} :
    worstCaseL2SqRisk n α t hα pHat est ≤ B ↔
      ∀ p : Convexity.StdSimplex ℝ≥0 (Fin k),
        ∫ x, l2SqLoss (est x) p ∂selfConsumingMeasure n α t hα pHat p ≤ B :=
  ciSup_le_iff (bddAbove_range_integral_l2SqLoss n α t hα pHat est)

/-- Nonnegativity of `worstCaseL2SqRisk`. -/
theorem worstCaseL2SqRisk_nonneg (est : StageEstimator n k t) :
    0 ≤ worstCaseL2SqRisk n α t hα pHat est :=
  (MeasureTheory.integral_nonneg fun x ↦ l2SqLoss_nonneg (est x) (uniformStdSimplex k)).trans
    (le_worstCaseL2SqRisk n α t hα pHat est (uniformStdSimplex k))

/-- Universal upper bound `worstCaseL2SqRisk ≤ 2`. -/
theorem worstCaseL2SqRisk_le_two (est : StageEstimator n k t) :
    worstCaseL2SqRisk n α t hα pHat est ≤ 2 :=
  (worstCaseL2SqRisk_le_iff n α t hα pHat est).mpr fun p ↦
    integral_loss_le_of_le hα pHat p fun x ↦ l2SqLoss_le_two (est x) p

/-- The range of `worstCaseL2SqRisk` over stage-`t` estimators is bounded below by `0`. -/
theorem bddBelow_range_worstCaseL2SqRisk :
    BddBelow (Set.range fun est : StageEstimator n k t ↦ worstCaseL2SqRisk n α t hα pHat est) :=
  ⟨0, by rintro _ ⟨est, rfl⟩; exact worstCaseL2SqRisk_nonneg n α t hα pHat est⟩

/-- `minimaxL2SqRisk` is at most the `worstCaseL2SqRisk` of any estimator `est`. -/
theorem minimaxL2SqRisk_le_worstCaseL2SqRisk (est : StageEstimator n k t) :
    minimaxL2SqRisk n α t hα pHat ≤ worstCaseL2SqRisk n α t hα pHat est :=
  ciInf_le (bddBelow_range_worstCaseL2SqRisk n α t hα pHat) est

/-- Universal property of `minimaxL2SqRisk`. -/
theorem le_minimaxL2SqRisk_iff {B : ℝ} :
    B ≤ minimaxL2SqRisk n α t hα pHat ↔
      ∀ est : StageEstimator n k t, B ≤ worstCaseL2SqRisk n α t hα pHat est :=
  le_ciInf_iff (bddBelow_range_worstCaseL2SqRisk n α t hα pHat)

/-- Nonnegativity of `minimaxL2SqRisk`. -/
theorem minimaxL2SqRisk_nonneg : 0 ≤ minimaxL2SqRisk n α t hα pHat :=
  (le_minimaxL2SqRisk_iff n α t hα pHat).mpr (worstCaseL2SqRisk_nonneg n α t hα pHat)

/-- Universal upper bound $r^{\ell_2^2}_{t, k} \le 1 - 1 / k$. -/
theorem minimaxL2SqRisk_le_one_sub_inv : minimaxL2SqRisk n α t hα pHat ≤ 1 - 1 / (k : ℝ) :=
  (minimaxL2SqRisk_le_worstCaseL2SqRisk n α t hα pHat (fun _ ↦ uniformStdSimplex k)).trans
    ((worstCaseL2SqRisk_le_iff n α t hα pHat _).mpr fun p ↦
      integral_loss_le_of_le hα pHat p fun _ ↦ l2SqLoss_uniformStdSimplex_left_le p)

/-- Universal property of `worstCaseL1Risk`. -/
theorem worstCaseL1Risk_le_iff (est : StageEstimator n k t) {B : ℝ} :
    worstCaseL1Risk n α t hα pHat est ≤ B ↔
      ∀ p : Convexity.StdSimplex ℝ≥0 (Fin k),
        ∫ x, l1Loss (est x) p ∂selfConsumingMeasure n α t hα pHat p ≤ B :=
  ciSup_le_iff (bddAbove_range_integral_l1Loss n α t hα pHat est)

/-- Nonnegativity of `worstCaseL1Risk`. -/
theorem worstCaseL1Risk_nonneg (est : StageEstimator n k t) :
    0 ≤ worstCaseL1Risk n α t hα pHat est :=
  (MeasureTheory.integral_nonneg fun x ↦ l1Loss_nonneg (est x) (uniformStdSimplex k)).trans
    (le_worstCaseL1Risk n α t hα pHat est (uniformStdSimplex k))

/-- Universal upper bound `worstCaseL1Risk ≤ 2`. -/
theorem worstCaseL1Risk_le_two (est : StageEstimator n k t) :
    worstCaseL1Risk n α t hα pHat est ≤ 2 :=
  (worstCaseL1Risk_le_iff n α t hα pHat est).mpr fun p ↦
    integral_loss_le_of_le hα pHat p fun x ↦ l1Loss_le_two (est x) p

/-- The range of `worstCaseL1Risk` over stage-`t` estimators is bounded below by `0`. -/
theorem bddBelow_range_worstCaseL1Risk :
    BddBelow (Set.range fun est : StageEstimator n k t ↦ worstCaseL1Risk n α t hα pHat est) :=
  ⟨0, by rintro _ ⟨est, rfl⟩; exact worstCaseL1Risk_nonneg n α t hα pHat est⟩

/-- `minimaxL1Risk` is at most the `worstCaseL1Risk` of any estimator `est`. -/
theorem minimaxL1Risk_le_worstCaseL1Risk (est : StageEstimator n k t) :
    minimaxL1Risk n α t hα pHat ≤ worstCaseL1Risk n α t hα pHat est :=
  ciInf_le (bddBelow_range_worstCaseL1Risk n α t hα pHat) est

/-- Universal property of `minimaxL1Risk`. -/
theorem le_minimaxL1Risk_iff {B : ℝ} :
    B ≤ minimaxL1Risk n α t hα pHat ↔
      ∀ est : StageEstimator n k t, B ≤ worstCaseL1Risk n α t hα pHat est :=
  le_ciInf_iff (bddBelow_range_worstCaseL1Risk n α t hα pHat)

/-- Nonnegativity of `minimaxL1Risk`. -/
theorem minimaxL1Risk_nonneg : 0 ≤ minimaxL1Risk n α t hα pHat :=
  (le_minimaxL1Risk_iff n α t hα pHat).mpr (worstCaseL1Risk_nonneg n α t hα pHat)

/-- Universal upper bound `minimaxL1Risk ≤ 2`. -/
theorem minimaxL1Risk_le_two : minimaxL1Risk n α t hα pHat ≤ 2 :=
  (minimaxL1Risk_le_worstCaseL1Risk n α t hα pHat (fun _ ↦ uniformStdSimplex k)).trans
    (worstCaseL1Risk_le_two n α t hα pHat _)

/-- Jensen and Cauchy–Schwarz comparison between worst-case $\ell_1$ and $\ell_2^2$ risks. -/
theorem worstCaseL1Risk_le_sqrt_mul_worstCaseL2SqRisk (est : StageEstimator n k t) :
    worstCaseL1Risk n α t hα pHat est ≤
      Real.sqrt ((k : ℝ) * worstCaseL2SqRisk n α t hα pHat est) := by
  refine (worstCaseL1Risk_le_iff n α t hα pHat est).mpr fun p ↦ Real.le_sqrt_of_sq_le ?_
  let μ := selfConsumingMeasure n α t hα pHat p
  let Y : SampleHistory n k t → ℝ := fun x ↦ l1Loss (est x) p
  let m : ℝ := ∫ x, Y x ∂μ
  have hvar_nonneg : 0 ≤ ∫ x, (Y x - m) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (Y x - m)
  have hvar_eq : ∫ x, (Y x - m) ^ 2 ∂μ = (∫ x, Y x ^ 2 ∂μ) - m ^ 2 := by
    have hexp : (fun x ↦ (Y x - m) ^ 2) = fun x ↦ (Y x ^ 2 - 2 * m * Y x) + m ^ 2 := by
      ext x; ring
    rw [hexp, MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
    change (∫ x, Y x ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ x, Y x ^ 2 ∂μ) - m ^ 2; ring
  have hint_le : ∫ x, Y x ^ 2 ∂μ ≤ (k : ℝ) * ∫ x, l2SqLoss (est x) p ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite fun x ↦ ?_
    simpa [Y, l1Loss_def, l2SqLoss_def, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |(est x).weights j - (p.weights j : ℝ)|)
  linarith [mul_le_mul_of_nonneg_left (le_worstCaseL2SqRisk n α t hα pHat est p)
    (Nat.cast_nonneg k)]

/-- Minimax $\ell_1$ risk is bounded by $\sqrt{k \cdot r^{\ell_2^2}_{t, k}}$. -/
theorem minimaxL1Risk_le_sqrt_mul_minimaxL2SqRisk :
    minimaxL1Risk n α t hα pHat ≤ Real.sqrt ((k : ℝ) * minimaxL2SqRisk n α t hα pHat) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine Real.le_sqrt_of_sq_le ?_
  rw [← div_le_iff₀' hk_pos, le_minimaxL2SqRisk_iff]
  intro est; rw [div_le_iff₀' hk_pos]
  have h1 := (minimaxL1Risk_le_worstCaseL1Risk n α t hα pHat est).trans
    (worstCaseL1Risk_le_sqrt_mul_worstCaseL2SqRisk n α t hα pHat est)
  exact (pow_le_pow_left₀ (minimaxL1Risk_nonneg n α t hα pHat) h1 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hk_pos.le (worstCaseL2SqRisk_nonneg n α t hα pHat est)))

end RiskBounds

/-- The probability simplex on a singleton alphabet `Fin 1` is a subsingleton. -/
theorem subsingleton_stdSimplex_fin_one : Subsingleton (Convexity.StdSimplex ℝ≥0 (Fin 1)) :=
  inferInstance

/-- For `k = 1`, `minimaxL2SqRisk` is identically `0`. -/
theorem minimaxL2SqRisk_eq_zero_of_eq_one {k : ℕ} (hk : k = 1)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) : minimaxL2SqRisk n α t hα pHat = 0 := by
  subst hk
  exact le_antisymm (by simpa using minimaxL2SqRisk_le_one_sub_inv n α t hα pHat)
    (minimaxL2SqRisk_nonneg n α t hα pHat)

/-- For `k = 1`, `minimaxL1Risk` is identically `0`. -/
theorem minimaxL1Risk_eq_zero_of_eq_one {k : ℕ} (hk : k = 1)
    (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ) (hα : ∀ i, 1 ≤ i → i ≤ t → α i ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ i : Fin t, StageEstimator n k i.1) : minimaxL1Risk n α t hα pHat = 0 := by
  subst hk
  refine le_antisymm ?_ (minimaxL1Risk_nonneg n α t hα pHat)
  simpa [minimaxL2SqRisk_eq_zero_of_eq_one rfl n α t hα pHat] using
    minimaxL1Risk_le_sqrt_mul_minimaxL2SqRisk n α t hα pHat

/-! ### 5. Tail-Error Probabilities $g_i(\epsilon)$ and Cumulative Error $h_t(\epsilon)$ -/

private lemma bddAbove_inner_stageErrorProb {k m : ℕ} {n : ℕ → ℕ}
    (μ : MeasureTheory.Measure (SampleHistory n k m)) [MeasureTheory.IsProbabilityMeasure μ]
    (est : StageEstimator n k m) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (ε : ℝ) :
    BddAbove (Set.range fun j : Fin k ↦
      μ.real {x | ((est x).weights j : ℝ) < (p.weights j : ℝ) - ε}) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact MeasureTheory.measureReal_le_one⟩

private lemma bddAbove_outer_stageErrorProb {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (m : ℕ)
    (hα : ∀ r, 1 ≤ r → r ≤ m → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin m, StageEstimator n k r.1) (est : StageEstimator n k m) (ε : ℝ) :
    BddAbove (Set.range fun p : Convexity.StdSimplex ℝ≥0 (Fin k) ↦
      ⨆ j : Fin k, (selfConsumingMeasure n α m hα pHat p).real
        {x | ((est x).weights j : ℝ) < (p.weights j : ℝ) - ε}) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact ciSup_le fun _ ↦ MeasureTheory.measureReal_le_one⟩

section StageErrorDefs

variable {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
  (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
  (pHat : ∀ r : Fin t, StageEstimator n k r.1)

/-- Stage-`i` worst-case component under-estimation probability $g_i(\epsilon)$: equals `0` for
`i = 0` or `t < i`, and for `1 ≤ i ≤ t` equals $\sup_{p \in \Delta_k} \max_{j \in \mathrm{Fin}\,k}
\bar{\mathbf{P}}_{i-1, (p)}\{\hat{P}_{i-1}[j] < p[j] - \epsilon\}$. -/
@[expose] noncomputable def stageErrorProb (i : ℕ) (ε : ℝ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ t then
    ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k),
      ⨆ j : Fin k,
        (selfConsumingMeasure n α (i - 1)
          (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega)) (fun r ↦ pHat ⟨r.1, by omega⟩) p).real
          {x | ((pHat ⟨i - 1, by omega⟩ x).weights j : ℝ) < (p.weights j : ℝ) - ε}
  else 0

/-- Explicit definition of `stageErrorProb`. -/
theorem stageErrorProb_def (i : ℕ) (ε : ℝ) :
    stageErrorProb n α t hα pHat i ε =
      if hi : 1 ≤ i ∧ i ≤ t then
        ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k),
          ⨆ j : Fin k,
            (selfConsumingMeasure n α (i - 1)
              (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega)) (fun r ↦ pHat ⟨r.1, by omega⟩) p).real
              {x | ((pHat ⟨i - 1, by omega⟩ x).weights j : ℝ) < (p.weights j : ℝ) - ε}
      else 0 := rfl

/-- Unfolding of `stageErrorProb` for active stages `1 ≤ i ≤ t`. -/
theorem stageErrorProb_of_pos_of_le {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ t) (ε : ℝ) :
    stageErrorProb n α t hα pHat i ε =
      ⨆ p : Convexity.StdSimplex ℝ≥0 (Fin k),
        ⨆ j : Fin k,
          (selfConsumingMeasure n α (i - 1)
            (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega)) (fun r ↦ pHat ⟨r.1, by omega⟩) p).real
            {x | ((pHat ⟨i - 1, by omega⟩ x).weights j : ℝ) < (p.weights j : ℝ) - ε} := by
  rw [stageErrorProb_def, dite_eq_left ⟨hi₁, hi₂⟩]

@[simp]
theorem stageErrorProb_zero (ε : ℝ) : stageErrorProb n α t hα pHat 0 ε = 0 := by
  rw [stageErrorProb_def, dite_eq_right (by omega)]

/-- Off-horizon stages `t < i` have `stageErrorProb = 0`. -/
theorem stageErrorProb_of_gt {i : ℕ} (hi : t < i) (ε : ℝ) :
    stageErrorProb n α t hα pHat i ε = 0 := by
  rw [stageErrorProb_def, dite_eq_right (by omega)]

/-- Cumulative tail-error term $h_t(\epsilon) := \sum_{i=0}^t n_i \alpha_i g_i(\epsilon)$. -/
@[expose] noncomputable def cumulErrorTerm (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i * stageErrorProb n α t hα pHat i ε

/-- Explicit formula for `cumulErrorTerm`. -/
theorem cumulErrorTerm_def (ε : ℝ) :
    cumulErrorTerm n α t hα pHat ε =
      ∑ i ∈ Finset.range (t + 1), (n i : ℝ) * α i * stageErrorProb n α t hα pHat i ε := rfl

/-- Since `stageErrorProb` vanishes at `i = 0`, `cumulErrorTerm` equals the sum over
`Finset.Icc 1 t` (independent of `n 0` and `α 0`). -/
theorem cumulErrorTerm_eq_sum_Icc (ε : ℝ) :
    cumulErrorTerm n α t hα pHat ε =
      ∑ i ∈ Finset.Icc 1 t, (n i : ℝ) * α i * stageErrorProb n α t hα pHat i ε := by
  rw [cumulErrorTerm_def]
  have hrange : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; simp

/-- Reindexing `cumulErrorTerm` over `r : Fin t` via `i = r.1 + 1`. -/
theorem cumulErrorTerm_eq_sum_fin (ε : ℝ) :
    cumulErrorTerm n α t hα pHat ε =
      ∑ r : Fin t, (n (r.1 + 1) : ℝ) * α (r.1 + 1) * stageErrorProb n α t hα pHat (r.1 + 1) ε := by
  rw [cumulErrorTerm_def, Fin.sum_univ_eq_sum_range
    (fun i ↦ (n (i + 1) : ℝ) * α (i + 1) * stageErrorProb n α t hα pHat (i + 1) ε) t,
    Finset.sum_range_succ']
  simp

end StageErrorDefs

/-- For `1 ≤ i ≤ t`, every distribution `p` and coordinate `j` has under-estimation probability at
most `stageErrorProb n α t hα pHat i ε`. -/
theorem measureReal_lt_sub_le_stageErrorProb {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ t)
    (ε : ℝ) (p : Convexity.StdSimplex ℝ≥0 (Fin k)) (j : Fin k) :
    (selfConsumingMeasure n α (i - 1)
        (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega)) (fun r ↦ pHat ⟨r.1, by omega⟩) p).real
        {x | ((pHat ⟨i - 1, by omega⟩ x).weights j : ℝ) < (p.weights j : ℝ) - ε} ≤
      stageErrorProb n α t hα pHat i ε := by
  rw [stageErrorProb_of_pos_of_le n α t hα pHat hi₁ hi₂ ε]
  exact (le_ciSup (bddAbove_inner_stageErrorProb _ _ p ε) j).trans
    (le_ciSup (bddAbove_outer_stageErrorProb n α (i - 1) _ _ _ ε) p)

/-- Nonnegativity of `stageErrorProb`. -/
theorem stageErrorProb_nonneg {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) (i : ℕ) (ε : ℝ) :
    0 ≤ stageErrorProb n α t hα pHat i ε := by
  by_cases hi : 1 ≤ i ∧ i ≤ t
  · exact MeasureTheory.measureReal_nonneg.trans
      (measureReal_lt_sub_le_stageErrorProb n α t hα pHat hi.1 hi.2 ε
        (uniformStdSimplex k) ⟨0, NeZero.pos k⟩)
  · rw [stageErrorProb_def, dite_eq_right hi]

/-- Universal upper bound `stageErrorProb ≤ 1`. -/
theorem stageErrorProb_le_one {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) (i : ℕ) (ε : ℝ) :
    stageErrorProb n α t hα pHat i ε ≤ 1 := by
  by_cases hi : 1 ≤ i ∧ i ≤ t
  · rw [stageErrorProb_of_pos_of_le n α t hα pHat hi.1 hi.2 ε]
    exact ciSup_le fun _ ↦ ciSup_le fun _ ↦ MeasureTheory.measureReal_le_one
  · rw [stageErrorProb_def, dite_eq_right hi]; exact zero_le_one

/-- Nonnegativity of `cumulErrorTerm` (requiring no hypothesis on `α 0`). -/
theorem cumulErrorTerm_nonneg {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
    (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) (ε : ℝ) : 0 ≤ cumulErrorTerm n α t hα pHat ε := by
  rw [cumulErrorTerm_eq_sum_Icc]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hα i hi.1 hi.2).1)
    (stageErrorProb_nonneg n α t hα pHat i ε)

section StageErrorRiskBounds

variable {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → ℝ) (t : ℕ)
  (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
  (pHat : ∀ r : Fin t, StageEstimator n k r.1)

/-- Markov/Chebyshev upper bound on `stageErrorProb`: for `1 ≤ i ≤ t` and `0 < ε`,
$g_i(\epsilon) \le
\sup_p \mathbb{E}_{\bar{\mathbf{P}}_{i-1, (p)}}[\ell_2^2(\hat{P}_{i-1}, p)] / \epsilon^2$. -/
theorem stageErrorProb_le_worstCaseL2SqRisk_div_sq {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    stageErrorProb n α t hα pHat i ε ≤
      worstCaseL2SqRisk n α (i - 1)
        (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega))
        (fun r ↦ pHat ⟨r.1, by omega⟩) (pHat ⟨i - 1, by omega⟩) / ε ^ 2 := by
  rw [stageErrorProb_of_pos_of_le n α t hα pHat hi₁ hi₂ ε]
  refine ciSup_le fun p ↦ ciSup_le fun j ↦ ?_
  let hα_prev : ∀ r, 1 ≤ r → r ≤ i - 1 → α r ∈ Set.Icc (0 : ℝ) 1 :=
    fun r hr₁ hr₂ ↦ hα r hr₁ (by omega)
  let pHat_prev : ∀ r : Fin (i - 1), StageEstimator n k r.1 := fun r ↦ pHat ⟨r.1, by omega⟩
  let est : StageEstimator n k (i - 1) := pHat ⟨i - 1, by omega⟩
  let μ := selfConsumingMeasure n α (i - 1) hα_prev pHat_prev p
  let s : Set (SampleHistory n k (i - 1)) :=
    {x | ((est x).weights j : ℝ) < (p.weights j : ℝ) - ε}
  have hpointwise : ∀ x, s.indicator (fun _ ↦ ε ^ 2) x ≤ l2SqLoss (est x) p := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, l2SqLoss_def]
      have hdiff : ε < (p.weights j : ℝ) - ((est x).weights j : ℝ) := by
        have hlt : ((est x).weights j : ℝ) < (p.weights j : ℝ) - ε := hx; linarith
      have hsq_coord : ε ^ 2 ≤ (((est x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 := by
        linarith [pow_le_pow_left₀ hε.le hdiff.le 2,
          show ((p.weights j : ℝ) - ((est x).weights j : ℝ)) ^ 2 =
            (((est x).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 by ring]
      exact hsq_coord.trans (Finset.single_le_sum
        (f := fun j' : Fin k ↦ (((est x).weights j' : ℝ) - (p.weights j' : ℝ)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    · rw [Set.indicator_of_notMem hx]; exact l2SqLoss_nonneg (est x) p
  have hint : μ.real s * ε ^ 2 ≤ worstCaseL2SqRisk n α (i - 1) hα_prev pHat_prev est :=
    calc
      μ.real s * ε ^ 2 = ∫ x, s.indicator (fun _ ↦ ε ^ 2) x ∂μ := by
        rw [MeasureTheory.integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]
      _ ≤ ∫ x, l2SqLoss (est x) p ∂μ := MeasureTheory.integral_mono
        MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite hpointwise
      _ ≤ worstCaseL2SqRisk n α (i - 1) hα_prev pHat_prev est :=
        le_worstCaseL2SqRisk n α (i - 1) hα_prev pHat_prev est p
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hint

/-- Specialization of `stageErrorProb_le_worstCaseL2SqRisk_div_sq` at $\epsilon = 1 / (4k)$. -/
theorem stageErrorProb_one_div_four_mul_le {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ t) :
    stageErrorProb n α t hα pHat i (1 / (4 * (k : ℝ))) ≤
      16 * (k : ℝ) ^ 2 *
        worstCaseL2SqRisk n α (i - 1)
          (fun r hr₁ hr₂ ↦ hα r hr₁ (by omega))
          (fun r ↦ pHat ⟨r.1, by omega⟩) (pHat ⟨i - 1, by omega⟩) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hε : 0 < 1 / (4 * (k : ℝ)) := by positivity
  refine (stageErrorProb_le_worstCaseL2SqRisk_div_sq n α t hα pHat hi₁ hi₂ hε).trans (le_of_eq ?_)
  field_simp [hk_pos.ne']; ring

/-- Cumulative error bound at threshold $\epsilon = 1 / (4k)$:
$h_t(1 / (4k)) \le 16 k^2 \sum_{r < t} n_{r+1} \alpha_{r+1}
\sup_p \mathbb{E}_{\bar{\mathbf{P}}_{r, (p)}}[\ell_2^2(\hat{P}_r, p)]$. -/
theorem cumulErrorTerm_one_div_four_mul_le :
    cumulErrorTerm n α t hα pHat (1 / (4 * (k : ℝ))) ≤
      16 * (k : ℝ) ^ 2 *
        ∑ r : Fin t,
          (n (r.1 + 1) : ℝ) * α (r.1 + 1) *
            worstCaseL2SqRisk n α r.1
              (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
              (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) := by
  rw [cumulErrorTerm_eq_sum_fin, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hcoeff : 0 ≤ (n (r.1 + 1) : ℝ) * α (r.1 + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (hα (r.1 + 1) (by omega) (by omega)).1
  have hstep := stageErrorProb_one_div_four_mul_le n α t hα pHat
    (show 1 ≤ r.1 + 1 by omega) (show r.1 + 1 ≤ t by omega)
  have heq : worstCaseL2SqRisk n α (r.1 + 1 - 1)
      (fun r' hr₁ hr₂ ↦ hα r' hr₁ (by omega))
      (fun r' ↦ pHat ⟨r'.1, by omega⟩) (pHat ⟨r.1 + 1 - 1, by omega⟩) =
      worstCaseL2SqRisk n α r.1
        (fun j hj₁ hj₂ ↦ hα j hj₁ (hj₂.trans r.2.le))
        (fun j ↦ pHat (Fin.castLE r.2.le j)) (pHat r) := rfl
  rw [heq] at hstep
  exact (mul_le_mul_of_nonneg_left hstep hcoeff).trans_eq (by ring)

end StageErrorRiskBounds

@[simp]
theorem cumulErrorTerm_zero {k : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ)
    (hα : ∀ r, 1 ≤ r → r ≤ 0 → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin 0, StageEstimator n k r.1) (ε : ℝ) :
    cumulErrorTerm n α 0 hα pHat ε = 0 := by
  simp [cumulErrorTerm_def]

/-- `stageErrorProb` at stage `i ≤ s ≤ t` depends only on the estimators at stages `< i` and thus
agrees with the stage-`s` prefix problem. -/
theorem stageErrorProb_prefix_eq {k s t : ℕ} (n : ℕ → ℕ) (α : ℕ → ℝ) (hs : s ≤ t)
    (hα : ∀ r, 1 ≤ r → r ≤ t → α r ∈ Set.Icc (0 : ℝ) 1)
    (pHat : ∀ r : Fin t, StageEstimator n k r.1) {i : ℕ} (hi : i ≤ s) (ε : ℝ) :
    stageErrorProb n α s (fun r hr₁ hr₂ ↦ hα r hr₁ (hr₂.trans hs))
        (fun r ↦ pHat (Fin.castLE hs r)) i ε =
      stageErrorProb n α t hα pHat i ε := by
  by_cases hi₁ : 1 ≤ i
  · rw [stageErrorProb_of_pos_of_le _ _ _ _ _ hi₁ hi ε,
      stageErrorProb_of_pos_of_le _ _ _ _ _ hi₁ (hi.trans hs) ε]
    rfl
  · rw [stageErrorProb_def, dite_eq_right (fun h ↦ hi₁ h.1),
      stageErrorProb_def, dite_eq_right (fun h ↦ hi₁ h.1)]

/-- Congruence of `stageErrorProb` across two horizons `t₁, t₂` when `i ≤ t₁`, `i ≤ t₂` and the
schedules and estimators agree on stages `< i`. -/
theorem stageErrorProb_congr {k t₁ t₂ : ℕ} (n : ℕ → ℕ) {α₁ α₂ : ℕ → ℝ}
    (hα₁ : ∀ r, 1 ≤ r → r ≤ t₁ → α₁ r ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : ∀ r, 1 ≤ r → r ≤ t₂ → α₂ r ∈ Set.Icc (0 : ℝ) 1)
    {pHat₁ : ∀ r : Fin t₁, StageEstimator n k r.1}
    {pHat₂ : ∀ r : Fin t₂, StageEstimator n k r.1}
    {i : ℕ} (hi_t₁ : i ≤ t₁) (hi_t₂ : i ≤ t₂)
    (hα_eq : ∀ r, 1 ≤ r → r + 1 ≤ i → α₁ r = α₂ r)
    (hpHat_eq : ∀ (r : ℕ) (hr : r < i),
      pHat₁ ⟨r, lt_of_lt_of_le hr hi_t₁⟩ = pHat₂ ⟨r, lt_of_lt_of_le hr hi_t₂⟩)
    (ε : ℝ) :
    stageErrorProb n α₁ t₁ hα₁ pHat₁ i ε = stageErrorProb n α₂ t₂ hα₂ pHat₂ i ε := by
  by_cases hi₁ : 1 ≤ i
  · rw [stageErrorProb_of_pos_of_le _ _ _ _ _ hi₁ hi_t₁ ε,
      stageErrorProb_of_pos_of_le _ _ _ _ _ hi₁ hi_t₂ ε]
    congr 1; funext p; congr 1; funext j
    have hmeas := selfConsumingMeasure_congr (t := i - 1) n
      (fun r hr₁ hr₂ ↦ hα₁ r hr₁ (by omega)) (fun r hr₁ hr₂ ↦ hα₂ r hr₁ (by omega))
      (fun r hr₁ hr₂ ↦ hα_eq r hr₁ (by omega)) (fun r ↦ hpHat_eq r.1 (by omega)) p
    rw [hmeas, hpHat_eq (i - 1) (by omega)]
  · rw [stageErrorProb_def, dite_eq_right (fun h ↦ hi₁ h.1),
      stageErrorProb_def, dite_eq_right (fun h ↦ hi₁ h.1)]

end Papers.arxiv_2501_19273
