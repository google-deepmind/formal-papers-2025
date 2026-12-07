module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet
   Anh Nguyen, "Distributional Surgery for Language Model Activations", arXiv:2501.15758 (v2),
   https://arxiv.org/abs/2501.15758v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Layerwise Risk-Aware Logistic Probes and Loss Comparisons

This module formalizes Section 2, Appendix "Loss Function of the Classifier", and the probe-tuning
analysis in Appendix "The Effect of $\Gamma$ and $\alpha$ on the Performance of RADIANT" of
Nguyen et al., *Distributional Surgery for Language Model Activations* (`arXiv:2501.15758v2`),
under standard Lean axioms:

1. **Headwise linear logistic classifier (`headClassifier`)**: threshold decision rule
   $\mathbb{1}\{\sigma(\vartheta + \langle \theta, a \rangle) \ge 1/2\}$, equivalence with the
   halfspace rule $\mathbb{1}\{0 \le \vartheta + \langle \theta, a \rangle\}$, binary value
   bounds, and Borel measurability on any real inner product space `E`.
2. **Smooth surrogate FPR, FNR, and risk-aware loss (`surrogateFPR`, `surrogateFNR`,
   `riskAwareLoss`)**: exact negative/positive sample counts `negCount` and `posCount`, strict
   unit-interval bounds on soft labels, $C^\omega$ (`ContDiff ℝ ⊤`) smoothness, Fréchet derivatives
   on `E × ℝ` and Hilbert gradients on `WithLp 2 (E × ℝ)` (plus partial gradients in `θ` and
   bias derivatives in `ϑ`), Pareto trade-off monotonicity in the risk weight `α`, and trivial
   classifier limits as `ϑ → +∞` (including strict antitonicity on `θ = 0` for `1 < α`).
3. **Weighted negative log-likelihood comparison (`weightedNLL`)**: equivalence with weighted
   `ProbabilityTheory.bernoulliNLL`, global joint convexity in `(θ, ϑ) : E × ℝ` via
   `ProbabilityTheory.convexOn_univ_bernoulliNLL_comp_affine`, logarithmic boundary blowup as
   `p → 0⁺` and `p → 1⁻`, and pointwise linear-vs-log domination `riskAwareLoss ≤ weightedNLL`
   (strict when positive or negative samples exist).
4. **Layerwise voting classifier (`layerClassifier`)**: threshold aggregation across finite head
   index sets `ιH`, binary characterization, threshold antitonicity, headwise monotonicity,
   majority-voting specialization $\tau = \lfloor |\iota_H| / 2 \rfloor$, and measurability.
5. **Nontrivial domain witnesses**: concrete non-vacuity and trade-off witnesses on
   `EuclideanSpace ℝ (Fin 2)` and `Fin 3`.

## Main declarations

- `headClassifier`, `headClassifier_def`, `headClassifier_eq_ite_nonneg`,
  `headClassifier_mem_zero_one`, `headClassifier_nonneg`, `headClassifier_le_one`,
  `headClassifier_eq_one_iff`, `headClassifier_eq_zero_iff`, `measurable_headClassifier`:
  headwise linear logistic classifier and its threshold characterization.
- `negCount`, `posCount`, `negCount_def`, `posCount_def`, `negCount_eq_card_filter`,
  `posCount_eq_card_filter`, `negCount_pos_of_exists`, `posCount_pos_of_exists`:
  empirical negative and positive sample counts.
- `surrogateFPR`, `surrogateFNR`, `riskAwareLoss`, `surrogateFPR_mem_Ioo`,
  `surrogateFNR_mem_Ioo`, `riskAwareLoss_pos`, `contDiff_surrogateFPR`, `contDiff_surrogateFNR`,
  `contDiff_riskAwareLoss`, `surrogateFPRGradθ`, `surrogateFPRGradϑ`, `surrogateFNRGradθ`,
  `surrogateFNRGradϑ`, `riskAwareLossGradθ`, `riskAwareLossGradϑ`, `surrogateFPRGradθ_def`,
  `surrogateFPRGradϑ_def`, `surrogateFNRGradθ_def`, `surrogateFNRGradϑ_def`,
  `riskAwareLossGradθ_def`, `riskAwareLossGradϑ_def`, `hasFDerivAt_surrogateFPR`,
  `hasFDerivAt_surrogateFNR`, `hasFDerivAt_riskAwareLoss`, `hasGradientAt_surrogateFPR`,
  `hasGradientAt_surrogateFNR`, `hasGradientAt_riskAwareLoss`: smooth surrogate error rates,
  derivatives, and gradients.
- `fnr_antitone_of_isMinOn_riskAwareLoss`, `fpr_mono_of_isMinOn_riskAwareLoss`,
  `tendsto_surrogateFPR_atTop`, `tendsto_surrogateFNR_atTop`, `tendsto_riskAwareLoss_atTop`,
  `exists_forall_headClassifier_eq_one_of_le`, `strictAnti_riskAwareLoss_zero`,
  `tendsto_riskAwareLoss_zero_atTop`, `tendsto_riskAwareLoss_zero_atBot`:
  `α`-trade-off monotonicity and asymptotic trivial-classifier behavior.
- `weightedNLL`, `weightedNLL_eq_sum_bernoulliNLL`, `weightedNLL_nonneg`,
  `convexOn_univ_weightedNLL`, `tendsto_neg_log_nhdsGT_zero`, `tendsto_neg_log_one_sub_nhdsLT_one`,
  `riskAwareLoss_le_weightedNLL`, `riskAwareLoss_lt_weightedNLL`: weighted NLL convexity,
  logarithmic blowup, and domination over the risk-aware loss.
- `layerClassifier`, `layerClassifier_def`, `layerClassifier_mem_zero_one`,
  `layerClassifier_eq_one_iff`, `layerClassifier_eq_zero_iff`,
  `layerClassifier_antitone_threshold`, `layerClassifier_mono_head`,
  `layerClassifier_majority_eq_one_iff`, `measurable_layerClassifier`:
  layerwise head-voting classifier and majority rule.

## Source correspondence

Anchored to `acl.tex` (`arXiv:2501.15758v2`):
- Section `\label{sec:probe}` (headwise classifier): `headClassifier`,
  `headClassifier_eq_ite_nonneg`, `headClassifier_eq_one_iff`, `headClassifier_eq_zero_iff`.
- Section `\label{sec:probe}` (smooth surrogate FPR/FNR and optimization `\eqref{eq:classifier}`):
  `negCount`, `posCount`, `surrogateFPR`, `surrogateFNR`, `riskAwareLoss`, `contDiff_surrogateFPR`,
  `contDiff_surrogateFNR`, `contDiff_riskAwareLoss`, `hasGradientAt_riskAwareLoss`.
- Section `\label{sec:probe}` (layerwise voting aggregation and majority threshold):
  `layerClassifier`, `layerClassifier_eq_one_iff`, `layerClassifier_antitone_threshold`,
  `layerClassifier_majority_eq_one_iff`.
- Appendix `\label{ssec:loss-function-comparison}` (weighted NLL comparison and log penalty):
  `weightedNLL`, `weightedNLL_eq_sum_bernoulliNLL`, `convexOn_univ_weightedNLL`,
  `tendsto_neg_log_nhdsGT_zero`, `tendsto_neg_log_one_sub_nhdsLT_one`,
  `riskAwareLoss_le_weightedNLL`.
- Appendix `\label{sec:analysis_hype}` (effect of `\alpha` and trivial classifiers):
  `fnr_antitone_of_isMinOn_riskAwareLoss`, `fpr_mono_of_isMinOn_riskAwareLoss`,
  `tendsto_surrogateFPR_atTop`, `tendsto_surrogateFNR_atTop`, `tendsto_riskAwareLoss_atTop`,
  `exists_forall_headClassifier_eq_one_of_le`, `strictAnti_riskAwareLoss_zero`,
  `tendsto_riskAwareLoss_zero_atTop`, `tendsto_riskAwareLoss_zero_atBot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15758

open Filter PaperLib Topology

/-! ### Headwise Linear Logistic Classifier -/

section HeadClassifier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Headwise linear logistic classifier with slope `θ : E` and bias `ϑ : ℝ`, returning `1` when
`Real.sigmoid (ϑ + ⟪θ, a⟫_ℝ) ≥ 1 / 2` and `0` otherwise. -/
noncomputable def headClassifier (θ : E) (ϑ : ℝ) (a : E) : ℝ :=
  if (1 / 2 : ℝ) ≤ Real.sigmoid (ϑ + inner ℝ θ a) then 1 else 0

/-- Definitional expansion of `headClassifier`. -/
theorem headClassifier_def (θ : E) (ϑ : ℝ) (a : E) :
    headClassifier θ ϑ a =
      if (1 / 2 : ℝ) ≤ Real.sigmoid (ϑ + inner ℝ θ a) then 1 else 0 :=
  rfl

/-- Equivalence between the probability-threshold form and the affine halfspace rule
`0 ≤ ϑ + ⟪θ, a⟫_ℝ` for `headClassifier`. -/
theorem headClassifier_eq_ite_nonneg (θ : E) (ϑ : ℝ) (a : E) :
    headClassifier θ ϑ a = if 0 ≤ ϑ + inner ℝ θ a then 1 else 0 := by
  rw [headClassifier_def]
  have hs : ((1 / 2 : ℝ) ≤ Real.sigmoid (ϑ + inner ℝ θ a)) ↔ 0 ≤ ϑ + inner ℝ θ a := by
    have hhalf : (1 / 2 : ℝ) = Real.sigmoid 0 := by
      rw [Real.sigmoid_zero]
      norm_num
    rw [hhalf, Real.sigmoid_le_iff]
  exact if_congr hs rfl rfl

/-- Every evaluation of `headClassifier` is binary (`0` or `1`). -/
theorem headClassifier_mem_zero_one (θ : E) (ϑ : ℝ) (a : E) :
    headClassifier θ ϑ a = 0 ∨ headClassifier θ ϑ a = 1 := by
  rw [headClassifier_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `headClassifier` is everywhere nonnegative. -/
theorem headClassifier_nonneg (θ : E) (ϑ : ℝ) (a : E) : 0 ≤ headClassifier θ ϑ a := by
  rw [headClassifier_def]
  split_ifs <;> norm_num

/-- `headClassifier` is everywhere bounded above by `1`. -/
theorem headClassifier_le_one (θ : E) (ϑ : ℝ) (a : E) : headClassifier θ ϑ a ≤ 1 := by
  rw [headClassifier_def]
  split_ifs <;> norm_num

/-- `headClassifier θ ϑ a = 1` if and only if `0 ≤ ϑ + ⟪θ, a⟫_ℝ`. -/
@[simp, grind =]
theorem headClassifier_eq_one_iff (θ : E) (ϑ : ℝ) (a : E) :
    headClassifier θ ϑ a = 1 ↔ 0 ≤ ϑ + inner ℝ θ a := by
  rw [headClassifier_eq_ite_nonneg]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- `headClassifier θ ϑ a = 0` if and only if `ϑ + ⟪θ, a⟫_ℝ < 0`. -/
@[simp, grind =]
theorem headClassifier_eq_zero_iff (θ : E) (ϑ : ℝ) (a : E) :
    headClassifier θ ϑ a = 0 ↔ ϑ + inner ℝ θ a < 0 := by
  rw [headClassifier_eq_ite_nonneg]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_lt_of_ge h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- A headwise linear logistic classifier is Borel measurable on `E`. -/
@[fun_prop]
theorem measurable_headClassifier [MeasurableSpace E] [OpensMeasurableSpace E]
    (θ : E) (ϑ : ℝ) :
    Measurable (headClassifier θ ϑ) := by
  have heq : headClassifier θ ϑ = fun a : E ↦ if 0 ≤ ϑ + inner ℝ θ a then (1 : ℝ) else 0 :=
    funext (headClassifier_eq_ite_nonneg θ ϑ)
  rw [heq]
  have hcont : Continuous (fun a : E ↦ ϑ + inner ℝ θ a) :=
    continuous_const.add (continuous_const.inner continuous_id)
  exact Measurable.ite (measurableSet_le measurable_const hcont.measurable)
    measurable_const measurable_const

end HeadClassifier

/-! ### Empirical Label Counts and Smooth Surrogate FPR, FNR, and Risk-Aware Loss -/

section Counts

variable {κ : Type*}

/-- Empirical negative sample count `∑ i ∈ s, (1 - y i)` over `s`. -/
def negCount (s : Finset κ) (y : κ → ℝ) : ℝ :=
  ∑ i ∈ s, (1 - y i)

/-- Empirical positive sample count `∑ i ∈ s, y i` over `s`. -/
def posCount (s : Finset κ) (y : κ → ℝ) : ℝ :=
  ∑ i ∈ s, y i

/-- Definitional expansion of `negCount`. -/
theorem negCount_def (s : Finset κ) (y : κ → ℝ) :
    negCount s y = ∑ i ∈ s, (1 - y i) :=
  rfl

/-- Definitional expansion of `posCount`. -/
theorem posCount_def (s : Finset κ) (y : κ → ℝ) :
    posCount s y = ∑ i ∈ s, y i :=
  rfl

/-- For binary labels `y i ∈ {0, 1}` on `s`, `negCount s y` equals the cardinality of
`s.filter (fun i ↦ y i = 0)`. -/
theorem negCount_eq_card_filter {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    negCount s y = ((s.filter fun i ↦ y i = 0).card : ℝ) := by
  rw [negCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hy i hi with h | h <;> simp [h]

/-- For binary labels `y i ∈ {0, 1}` on `s`, `posCount s y` equals the cardinality of
`s.filter (fun i ↦ y i = 1)`. -/
theorem posCount_eq_card_filter {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    posCount s y = ((s.filter fun i ↦ y i = 1).card : ℝ) := by
  rw [posCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hy i hi with h | h <;> simp [h]

/-- `negCount s y + posCount s y` equals the cardinality of `s`. -/
theorem negCount_add_posCount (s : Finset κ) (y : κ → ℝ) :
    negCount s y + posCount s y = (s.card : ℝ) := by
  rw [negCount_def, posCount_def, ← Finset.sum_add_distrib]
  simp

/-- `negCount s y` is nonnegative when `y i ≤ 1` for all `i ∈ s`. -/
theorem negCount_nonneg {s : Finset κ} {y : κ → ℝ} (hy : ∀ i ∈ s, y i ≤ 1) :
    0 ≤ negCount s y :=
  Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hy i hi)

/-- `posCount s y` is nonnegative when `0 ≤ y i` for all `i ∈ s`. -/
theorem posCount_nonneg {s : Finset κ} {y : κ → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    0 ≤ posCount s y :=
  Finset.sum_nonneg hy

/-- `negCount s y` is strictly positive whenever `y i ≤ 1` on `s` and at least one sample in `s`
satisfies `y i = 0`. -/
theorem negCount_pos_of_exists {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i ≤ 1) (h0 : ∃ i ∈ s, y i = 0) :
    0 < negCount s y := by
  rcases h0 with ⟨i₀, hi₀, hy₀⟩
  exact Finset.sum_pos' (fun i hi ↦ sub_nonneg.mpr (hy i hi)) ⟨i₀, hi₀, by linarith⟩

/-- `posCount s y` is strictly positive whenever `0 ≤ y i` on `s` and at least one sample in `s`
satisfies `y i = 1`. -/
theorem posCount_pos_of_exists {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) (h1 : ∃ i ∈ s, y i = 1) :
    0 < posCount s y := by
  rcases h1 with ⟨i₁, hi₁, hy₁⟩
  exact Finset.sum_pos' hy ⟨i₁, hi₁, by linarith⟩

end Counts

section SurrogateLosses

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth surrogate false positive rate of the headwise logistic probe `(θ, ϑ)` on sample `s`. -/
noncomputable def surrogateFPR (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) : ℝ :=
  (negCount s y)⁻¹ * ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i)

/-- Smooth surrogate false negative rate of the headwise logistic probe `(θ, ϑ)` on sample `s`. -/
noncomputable def surrogateFNR (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) : ℝ :=
  (posCount s y)⁻¹ * ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i

/-- Risk-aware probe training objective `surrogateFPR + α * surrogateFNR`. -/
noncomputable def riskAwareLoss (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) : ℝ :=
  surrogateFPR s a y θ ϑ + α * surrogateFNR s a y θ ϑ

/-- Definitional expansion of `surrogateFPR`. -/
theorem surrogateFPR_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFPR s a y θ ϑ =
      (negCount s y)⁻¹ * ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i) :=
  rfl

/-- Definitional expansion of `surrogateFNR`. -/
theorem surrogateFNR_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFNR s a y θ ϑ =
      (posCount s y)⁻¹ * ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i :=
  rfl

/-- Definitional expansion of `riskAwareLoss`. -/
theorem riskAwareLoss_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (α : ℝ) (θ : E) (ϑ : ℝ) :
    riskAwareLoss s a y α θ ϑ =
      surrogateFPR s a y θ ϑ + α * surrogateFNR s a y θ ϑ :=
  rfl

/-- `surrogateFPR` is nonnegative whenever `y i ≤ 1` for all `i ∈ s`. -/
theorem surrogateFPR_nonneg {s : Finset κ} {y : κ → ℝ} (hy : ∀ i ∈ s, y i ≤ 1)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    0 ≤ surrogateFPR s a y θ ϑ := by
  rw [surrogateFPR_def]
  refine mul_nonneg (inv_nonneg.mpr (negCount_nonneg hy)) ?_
  exact Finset.sum_nonneg fun i hi ↦
    mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (hy i hi))

/-- `surrogateFNR` is nonnegative whenever `0 ≤ y i` for all `i ∈ s`. -/
theorem surrogateFNR_nonneg {s : Finset κ} {y : κ → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    0 ≤ surrogateFNR s a y θ ϑ := by
  rw [surrogateFNR_def]
  refine mul_nonneg (inv_nonneg.mpr (posCount_nonneg hy)) ?_
  exact Finset.sum_nonneg fun i hi ↦
    mul_nonneg (sub_nonneg.mpr (Real.sigmoid_le_one _)) (hy i hi)

private lemma exists_lt_one_of_pos_negCount {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i ≤ 1) (hneg : 0 < negCount s y) :
    ∃ i ∈ s, 0 < 1 - y i := by
  by_contra h
  push Not at h
  have hzero : negCount s y = 0 := Finset.sum_eq_zero fun i hi ↦
    le_antisymm (h i hi) (sub_nonneg.mpr (hy i hi))
  linarith

private lemma exists_pos_of_pos_posCount {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) (hpos : 0 < posCount s y) :
    ∃ i ∈ s, 0 < y i := by
  by_contra h
  push Not at h
  have hzero : posCount s y = 0 := Finset.sum_eq_zero fun i hi ↦
    le_antisymm (h i hi) (hy i hi)
  linarith

/-- On labels in `[0, 1]` with `0 < negCount s y`, `surrogateFPR` lies strictly in `(0, 1)`. -/
theorem surrogateFPR_mem_Ioo {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) (hneg : 0 < negCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    surrogateFPR s a y θ ϑ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hy1 : ∀ i ∈ s, y i ≤ 1 := fun i hi ↦ (hy i hi).2
  obtain ⟨i₀, hi₀, hlt⟩ := exists_lt_one_of_pos_negCount hy1 hneg
  have hsum_pos : 0 < ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i) :=
    Finset.sum_pos' (fun i hi ↦ mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (hy1 i hi)))
      ⟨i₀, hi₀, mul_pos (Real.sigmoid_pos _) hlt⟩
  have hsum_lt :
      ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i) < negCount s y := by
    rw [negCount_def]
    refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩
    · intro i hi
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hy1 i hi)) (Real.sigmoid_le_one _)
    · exact mul_lt_of_lt_one_left hlt (Real.sigmoid_lt_one _)
  rw [surrogateFPR_def]
  refine ⟨mul_pos (inv_pos.mpr hneg) hsum_pos, ?_⟩
  calc
    (negCount s y)⁻¹ * ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i)
      < (negCount s y)⁻¹ * negCount s y := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hneg)
    _ = 1 := inv_mul_cancel₀ hneg.ne'

/-- On labels in `[0, 1]` with `0 < posCount s y`, `surrogateFNR` lies strictly in `(0, 1)`. -/
theorem surrogateFNR_mem_Ioo {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < posCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    surrogateFNR s a y θ ϑ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hy0 : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ (hy i hi).1
  obtain ⟨i₁, hi₁, hgt⟩ := exists_pos_of_pos_posCount hy0 hpos
  have hsum_pos : 0 < ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i :=
    Finset.sum_pos'
      (fun i hi ↦ mul_nonneg (sub_nonneg.mpr (Real.sigmoid_le_one _)) (hy0 i hi))
      ⟨i₁, hi₁, mul_pos (sub_pos.mpr (Real.sigmoid_lt_one _)) hgt⟩
  have hsum_lt :
      ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i < posCount s y := by
    rw [posCount_def]
    refine Finset.sum_lt_sum ?_ ⟨i₁, hi₁, ?_⟩
    · intro i hi
      have hle : 1 - Real.sigmoid (ϑ + inner ℝ θ (a i)) ≤ 1 := by
        linarith [Real.sigmoid_nonneg (ϑ + inner ℝ θ (a i))]
      exact mul_le_of_le_one_left (hy0 i hi) hle
    · have hlt : 1 - Real.sigmoid (ϑ + inner ℝ θ (a i₁)) < 1 := by
        linarith [Real.sigmoid_pos (ϑ + inner ℝ θ (a i₁))]
      exact mul_lt_of_lt_one_left hgt hlt
  rw [surrogateFNR_def]
  refine ⟨mul_pos (inv_pos.mpr hpos) hsum_pos, ?_⟩
  calc
    (posCount s y)⁻¹ * ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i
      < (posCount s y)⁻¹ * posCount s y := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hpos)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- When labels lie in `[0, 1]`, `0 < negCount s y`, and `0 ≤ α`, `riskAwareLoss` is strictly
positive everywhere. -/
theorem riskAwareLoss_pos {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) (hneg : 0 < negCount s y)
    (a : κ → E) {α : ℝ} (hα : 0 ≤ α) (θ : E) (ϑ : ℝ) :
    0 < riskAwareLoss s a y α θ ϑ := by
  rw [riskAwareLoss_def]
  have hfpr : 0 < surrogateFPR s a y θ ϑ := (surrogateFPR_mem_Ioo hy hneg a θ ϑ).1
  have hfnr : 0 ≤ α * surrogateFNR s a y θ ϑ :=
    mul_nonneg hα (surrogateFNR_nonneg (fun i hi ↦ (hy i hi).1) a θ ϑ)
  linarith

/-! #### Smoothness, Fréchet Derivatives, and Exact Gradients -/

private lemma contDiff_affine_inner (v : E) :
    ContDiff ℝ ⊤ (fun p : E × ℝ ↦ p.2 + inner ℝ p.1 v) :=
  contDiff_snd.add (contDiff_fst.inner ℝ contDiff_const)

private lemma contDiff_sigmoid_affine (v : E) :
    ContDiff ℝ ⊤ (fun p : E × ℝ ↦ Real.sigmoid (p.2 + inner ℝ p.1 v)) :=
  _root_.contDiff_sigmoid.comp (contDiff_affine_inner v)

/-- `surrogateFPR` is `ContDiff ℝ ⊤` (analytic) jointly in `(θ, ϑ) : E × ℝ`. -/
theorem contDiff_surrogateFPR (s : Finset κ) (a : κ → E) (y : κ → ℝ) :
    ContDiff ℝ ⊤ (fun p : E × ℝ ↦ surrogateFPR s a y p.1 p.2) := by
  have hsum :
      ContDiff ℝ ⊤ (fun p : E × ℝ ↦ ∑ i ∈ s, Real.sigmoid (p.2 + inner ℝ p.1 (a i)) * (1 - y i)) :=
    ContDiff.sum fun i _ ↦ (contDiff_sigmoid_affine (a i)).mul contDiff_const
  simpa [surrogateFPR_def] using contDiff_const.mul hsum

/-- `surrogateFNR` is `ContDiff ℝ ⊤` (analytic) jointly in `(θ, ϑ) : E × ℝ`. -/
theorem contDiff_surrogateFNR (s : Finset κ) (a : κ → E) (y : κ → ℝ) :
    ContDiff ℝ ⊤ (fun p : E × ℝ ↦ surrogateFNR s a y p.1 p.2) := by
  have hsum :
      ContDiff ℝ ⊤
        (fun p : E × ℝ ↦ ∑ i ∈ s, (1 - Real.sigmoid (p.2 + inner ℝ p.1 (a i))) * y i) :=
    ContDiff.sum fun i _ ↦ (contDiff_const.sub (contDiff_sigmoid_affine (a i))).mul contDiff_const
  simpa [surrogateFNR_def] using contDiff_const.mul hsum

/-- `riskAwareLoss` is `ContDiff ℝ ⊤` (analytic) jointly in `(θ, ϑ) : E × ℝ`. -/
theorem contDiff_riskAwareLoss (s : Finset κ) (a : κ → E) (y : κ → ℝ) (α : ℝ) :
    ContDiff ℝ ⊤ (fun p : E × ℝ ↦ riskAwareLoss s a y α p.1 p.2) :=
  (contDiff_surrogateFPR s a y).add (contDiff_const.mul (contDiff_surrogateFNR s a y))

/-- Continuity of `surrogateFPR` on `E × ℝ`. -/
@[fun_prop]
theorem continuous_surrogateFPR (s : Finset κ) (a : κ → E) (y : κ → ℝ) :
    Continuous (fun p : E × ℝ ↦ surrogateFPR s a y p.1 p.2) :=
  (contDiff_surrogateFPR s a y).continuous

/-- Continuity of `surrogateFNR` on `E × ℝ`. -/
@[fun_prop]
theorem continuous_surrogateFNR (s : Finset κ) (a : κ → E) (y : κ → ℝ) :
    Continuous (fun p : E × ℝ ↦ surrogateFNR s a y p.1 p.2) :=
  (contDiff_surrogateFNR s a y).continuous

/-- Continuity of `riskAwareLoss` on `E × ℝ`. -/
@[fun_prop]
theorem continuous_riskAwareLoss (s : Finset κ) (a : κ → E) (y : κ → ℝ) (α : ℝ) :
    Continuous (fun p : E × ℝ ↦ riskAwareLoss s a y α p.1 p.2) :=
  (contDiff_riskAwareLoss s a y α).continuous

/-- Slope component `∇_θ surrogateFPR s a y θ ϑ` of the gradient of `surrogateFPR`. -/
noncomputable def surrogateFPRGradθ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) : E :=
  (negCount s y)⁻¹ •
    ∑ i ∈ s,
      (Real.sigmoid (ϑ + inner ℝ θ (a i)) *
        (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * (1 - y i)) • a i

/-- Bias component `∂_ϑ surrogateFPR s a y θ ϑ` of the gradient of `surrogateFPR`. -/
noncomputable def surrogateFPRGradϑ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) : ℝ :=
  (negCount s y)⁻¹ *
    ∑ i ∈ s,
      Real.sigmoid (ϑ + inner ℝ θ (a i)) *
        (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * (1 - y i)

/-- Slope component `∇_θ surrogateFNR s a y θ ϑ` of the gradient of `surrogateFNR`. -/
noncomputable def surrogateFNRGradθ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) : E :=
  -((posCount s y)⁻¹ •
    ∑ i ∈ s,
      (Real.sigmoid (ϑ + inner ℝ θ (a i)) *
        (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i) • a i)

/-- Bias component `∂_ϑ surrogateFNR s a y θ ϑ` of the gradient of `surrogateFNR`. -/
noncomputable def surrogateFNRGradϑ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) : ℝ :=
  -((posCount s y)⁻¹ *
    ∑ i ∈ s,
      Real.sigmoid (ϑ + inner ℝ θ (a i)) *
        (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i)

/-- Slope component `∇_θ riskAwareLoss s a y α θ ϑ` of the gradient of `riskAwareLoss`. -/
noncomputable def riskAwareLossGradθ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) : E :=
  surrogateFPRGradθ s a y θ ϑ + α • surrogateFNRGradθ s a y θ ϑ

/-- Bias component `∂_ϑ riskAwareLoss s a y α θ ϑ` of the gradient of `riskAwareLoss`. -/
noncomputable def riskAwareLossGradϑ (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) : ℝ :=
  surrogateFPRGradϑ s a y θ ϑ + α * surrogateFNRGradϑ s a y θ ϑ

/-- Definitional expansion of `surrogateFPRGradθ`. -/
theorem surrogateFPRGradθ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFPRGradθ s a y θ ϑ =
      (negCount s y)⁻¹ •
        ∑ i ∈ s,
          (Real.sigmoid (ϑ + inner ℝ θ (a i)) *
            (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * (1 - y i)) • a i :=
  rfl

/-- Definitional expansion of `surrogateFPRGradϑ`. -/
theorem surrogateFPRGradϑ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFPRGradϑ s a y θ ϑ =
      (negCount s y)⁻¹ *
        ∑ i ∈ s,
          Real.sigmoid (ϑ + inner ℝ θ (a i)) *
            (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * (1 - y i) :=
  rfl

/-- Definitional expansion of `surrogateFNRGradθ`. -/
theorem surrogateFNRGradθ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFNRGradθ s a y θ ϑ =
      -((posCount s y)⁻¹ •
        ∑ i ∈ s,
          (Real.sigmoid (ϑ + inner ℝ θ (a i)) *
            (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i) • a i) :=
  rfl

/-- Definitional expansion of `surrogateFNRGradϑ`. -/
theorem surrogateFNRGradϑ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    surrogateFNRGradϑ s a y θ ϑ =
      -((posCount s y)⁻¹ *
        ∑ i ∈ s,
          Real.sigmoid (ϑ + inner ℝ θ (a i)) *
            (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i) :=
  rfl

/-- Definitional expansion of `riskAwareLossGradθ`. -/
theorem riskAwareLossGradθ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) :
    riskAwareLossGradθ s a y α θ ϑ =
      surrogateFPRGradθ s a y θ ϑ + α • surrogateFNRGradθ s a y θ ϑ :=
  rfl

/-- Definitional expansion of `riskAwareLossGradϑ`. -/
theorem riskAwareLossGradϑ_def (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) :
    riskAwareLossGradϑ s a y α θ ϑ =
      surrogateFPRGradϑ s a y θ ϑ + α * surrogateFNRGradϑ s a y θ ϑ :=
  rfl

private noncomputable def affineLogitCLM (v : E) : E × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ E ℝ + (innerSL ℝ v).comp (ContinuousLinearMap.fst ℝ E ℝ)

private lemma affineLogitCLM_apply (v : E) (p : E × ℝ) :
    affineLogitCLM v p = p.2 + inner ℝ p.1 v := by
  simp [affineLogitCLM, real_inner_comm]

private lemma hasFDerivAt_sigmoid_affine (v : E) (θ : E) (ϑ : ℝ) :
    HasFDerivAt (fun p : E × ℝ ↦ Real.sigmoid (p.2 + inner ℝ p.1 v))
      ((Real.sigmoid (ϑ + inner ℝ θ v) *
        (1 - Real.sigmoid (ϑ + inner ℝ θ v))) • affineLogitCLM v) (θ, ϑ) := by
  have haff :
      HasFDerivAt (fun p : E × ℝ ↦ p.2 + inner ℝ p.1 v) (affineLogitCLM v) (θ, ϑ) := by
    have heq : (fun p : E × ℝ ↦ p.2 + inner ℝ p.1 v) = affineLogitCLM v :=
      funext fun p ↦ (affineLogitCLM_apply v p).symm
    rw [heq]
    exact (affineLogitCLM v).hasFDerivAt
  simpa only [Function.comp_def, affineLogitCLM_apply] using
    (Real.hasDerivAt_sigmoid (ϑ + inner ℝ θ v)).comp_hasFDerivAt (θ, ϑ) haff

/-- Exact Fréchet derivative of `surrogateFPR` on `E × ℝ` (without completeness on `E`). -/
theorem hasFDerivAt_surrogateFPR (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasFDerivAt (fun p : E × ℝ ↦ surrogateFPR s a y p.1 p.2)
      ((innerSL ℝ (surrogateFPRGradθ s a y θ ϑ)).coprod
        (surrogateFPRGradϑ s a y θ ϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ) := by
  have hterm : ∀ i ∈ s,
      HasFDerivAt (fun p : E × ℝ ↦ Real.sigmoid (p.2 + inner ℝ p.1 (a i)) * (1 - y i))
        ((Real.sigmoid (ϑ + inner ℝ θ (a i)) *
          (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * (1 - y i)) • affineLogitCLM (a i))
        (θ, ϑ) := by
    intro i _
    refine ((hasFDerivAt_sigmoid_affine (a i) θ ϑ).mul_const (1 - y i)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  have hmul := hsum.const_mul (negCount s y)⁻¹
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨δθ, δϑ⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
    surrogateFPRGradθ, surrogateFPRGradϑ, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, affineLogitCLM_apply, smul_eq_mul, inner_smul_left, conj_trivial, sum_inner,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [real_inner_comm (a i) δθ]
  ring

/-- Exact Fréchet derivative of `surrogateFNR` on `E × ℝ` (without completeness on `E`). -/
theorem hasFDerivAt_surrogateFNR (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasFDerivAt (fun p : E × ℝ ↦ surrogateFNR s a y p.1 p.2)
      ((innerSL ℝ (surrogateFNRGradθ s a y θ ϑ)).coprod
        (surrogateFNRGradϑ s a y θ ϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ) := by
  have hterm : ∀ i ∈ s,
      HasFDerivAt (fun p : E × ℝ ↦ (1 - Real.sigmoid (p.2 + inner ℝ p.1 (a i))) * y i)
        (-((Real.sigmoid (ϑ + inner ℝ θ (a i)) *
          (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i) • affineLogitCLM (a i)))
        (θ, ϑ) := by
    intro i _
    have h1 := hasFDerivAt_sigmoid_affine (a i) θ ϑ
    refine (((hasFDerivAt_const (1 : ℝ) (θ, ϑ)).sub h1).mul_const (y i)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, neg_apply, zero_sub, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  have hmul := hsum.const_mul (posCount s y)⁻¹
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun ⟨δθ, δϑ⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
    surrogateFNRGradθ, surrogateFNRGradϑ, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, neg_apply, affineLogitCLM_apply, smul_eq_mul, inner_neg_left,
    inner_smul_left, conj_trivial, sum_inner, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [mul_neg, Finset.mul_sum, neg_mul, ← neg_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [real_inner_comm (a i) δθ]
  ring

/-- Exact Fréchet derivative of `riskAwareLoss` on `E × ℝ` (without completeness on `E`). -/
theorem hasFDerivAt_riskAwareLoss (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) :
    HasFDerivAt (fun p : E × ℝ ↦ riskAwareLoss s a y α p.1 p.2)
      ((innerSL ℝ (riskAwareLossGradθ s a y α θ ϑ)).coprod
        (riskAwareLossGradϑ s a y α θ ϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ) := by
  have hsum := (hasFDerivAt_surrogateFPR s a y θ ϑ).add
    ((hasFDerivAt_surrogateFNR s a y θ ϑ).const_mul α)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨δθ, δϑ⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
    riskAwareLossGradθ, riskAwareLossGradϑ, add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

private lemma hasGradientAt_of_prod_hasFDerivAt [CompleteSpace E]
    {f : E × ℝ → ℝ} {gθ : E} {gϑ : ℝ} {θ : E} {ϑ : ℝ}
    (hf : HasFDerivAt f
      ((innerSL ℝ gθ).coprod (gϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ)) :
    HasGradientAt (fun p : WithLp 2 (E × ℝ) ↦ f (p.fst, p.snd))
      (WithLp.toLp 2 (gθ, gϑ)) (WithLp.toLp 2 (θ, ϑ)) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  have he : ∀ p : WithLp 2 (E × ℝ), e p = (p.ofLp.1, p.ofLp.2) := fun _ ↦ rfl
  have hcomp := hf.comp (WithLp.toLp 2 (θ, ϑ)) e.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext δ
  simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    ContinuousLinearMap.comp_apply, he, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Exact Hilbert gradient of `surrogateFPR` on `WithLp 2 (E × ℝ)`. -/
theorem hasGradientAt_surrogateFPR [CompleteSpace E] (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun p : WithLp 2 (E × ℝ) ↦ surrogateFPR s a y p.fst p.snd)
      (WithLp.toLp 2 (surrogateFPRGradθ s a y θ ϑ, surrogateFPRGradϑ s a y θ ϑ))
      (WithLp.toLp 2 (θ, ϑ)) :=
  hasGradientAt_of_prod_hasFDerivAt (hasFDerivAt_surrogateFPR s a y θ ϑ)

/-- Exact Hilbert gradient of `surrogateFNR` on `WithLp 2 (E × ℝ)`. -/
theorem hasGradientAt_surrogateFNR [CompleteSpace E] (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun p : WithLp 2 (E × ℝ) ↦ surrogateFNR s a y p.fst p.snd)
      (WithLp.toLp 2 (surrogateFNRGradθ s a y θ ϑ, surrogateFNRGradϑ s a y θ ϑ))
      (WithLp.toLp 2 (θ, ϑ)) :=
  hasGradientAt_of_prod_hasFDerivAt (hasFDerivAt_surrogateFNR s a y θ ϑ)

/-- Exact Hilbert gradient of `riskAwareLoss` on `WithLp 2 (E × ℝ)`. -/
theorem hasGradientAt_riskAwareLoss [CompleteSpace E] (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun p : WithLp 2 (E × ℝ) ↦ riskAwareLoss s a y α p.fst p.snd)
      (WithLp.toLp 2 (riskAwareLossGradθ s a y α θ ϑ, riskAwareLossGradϑ s a y α θ ϑ))
      (WithLp.toLp 2 (θ, ϑ)) :=
  hasGradientAt_of_prod_hasFDerivAt (hasFDerivAt_riskAwareLoss s a y α θ ϑ)

private lemma hasGradientAt_fst_of_prod_hasFDerivAt [CompleteSpace E]
    {f : E × ℝ → ℝ} {gθ : E} {gϑ : ℝ} {θ : E} {ϑ : ℝ}
    (hf : HasFDerivAt f
      ((innerSL ℝ gθ).coprod (gϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ)) :
    HasGradientAt (fun θ' : E ↦ f (θ', ϑ)) gθ θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg : HasFDerivAt (fun θ' : E ↦ (θ', ϑ)) ((ContinuousLinearMap.id ℝ E).prod 0) θ :=
    (hasFDerivAt_id (𝕜 := ℝ) θ).prodMk (hasFDerivAt_const ϑ θ)
  refine (hf.comp θ hg).congr_fderiv ?_
  ext δθ
  simp [ContinuousLinearMap.coprod_apply]

private lemma hasDerivAt_snd_of_prod_hasFDerivAt
    {f : E × ℝ → ℝ} {gθ : E} {gϑ : ℝ} {θ : E} {ϑ : ℝ}
    (hf : HasFDerivAt f
      ((innerSL ℝ gθ).coprod (gϑ • ContinuousLinearMap.id ℝ ℝ)) (θ, ϑ)) :
    HasDerivAt (fun ϑ' : ℝ ↦ f (θ, ϑ')) gϑ ϑ := by
  have hg :
      HasFDerivAt (fun ϑ' : ℝ ↦ (θ, ϑ'))
        ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) ϑ :=
    (hasFDerivAt_const θ ϑ).prodMk (hasFDerivAt_id (𝕜 := ℝ) ϑ)
  refine (hf.comp ϑ hg).hasDerivAt.congr_deriv ?_
  simp [ContinuousLinearMap.coprod_apply]

/-- Partial gradient of `surrogateFPR` with respect to the slope parameter `θ : E`. -/
theorem hasGradientAt_surrogateFPR_theta [CompleteSpace E]
    (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun θ' : E ↦ surrogateFPR s a y θ' ϑ)
      (surrogateFPRGradθ s a y θ ϑ) θ :=
  hasGradientAt_fst_of_prod_hasFDerivAt (hasFDerivAt_surrogateFPR s a y θ ϑ)

/-- Partial gradient of `surrogateFNR` with respect to the slope parameter `θ : E`. -/
theorem hasGradientAt_surrogateFNR_theta [CompleteSpace E]
    (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun θ' : E ↦ surrogateFNR s a y θ' ϑ)
      (surrogateFNRGradθ s a y θ ϑ) θ :=
  hasGradientAt_fst_of_prod_hasFDerivAt (hasFDerivAt_surrogateFNR s a y θ ϑ)

/-- Partial gradient of `riskAwareLoss` with respect to the slope parameter `θ : E`. -/
theorem hasGradientAt_riskAwareLoss_theta [CompleteSpace E]
    (s : Finset κ) (a : κ → E) (y : κ → ℝ) (α : ℝ) (θ : E) (ϑ : ℝ) :
    HasGradientAt (fun θ' : E ↦ riskAwareLoss s a y α θ' ϑ)
      (riskAwareLossGradθ s a y α θ ϑ) θ :=
  hasGradientAt_fst_of_prod_hasFDerivAt (hasFDerivAt_riskAwareLoss s a y α θ ϑ)

/-- Partial derivative of `surrogateFPR` with respect to the bias parameter `ϑ : ℝ`. -/
theorem hasDerivAt_surrogateFPR_bias (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasDerivAt (fun ϑ' : ℝ ↦ surrogateFPR s a y θ ϑ') (surrogateFPRGradϑ s a y θ ϑ) ϑ :=
  hasDerivAt_snd_of_prod_hasFDerivAt (hasFDerivAt_surrogateFPR s a y θ ϑ)

/-- Partial derivative of `surrogateFNR` with respect to the bias parameter `ϑ : ℝ`. -/
theorem hasDerivAt_surrogateFNR_bias (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) (ϑ : ℝ) :
    HasDerivAt (fun ϑ' : ℝ ↦ surrogateFNR s a y θ ϑ') (surrogateFNRGradϑ s a y θ ϑ) ϑ :=
  hasDerivAt_snd_of_prod_hasFDerivAt (hasFDerivAt_surrogateFNR s a y θ ϑ)

/-- Partial derivative of `riskAwareLoss` with respect to the bias parameter `ϑ : ℝ`. -/
theorem hasDerivAt_riskAwareLoss_bias (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) (θ : E) (ϑ : ℝ) :
    HasDerivAt (fun ϑ' : ℝ ↦ riskAwareLoss s a y α θ ϑ') (riskAwareLossGradϑ s a y α θ ϑ) ϑ :=
  hasDerivAt_snd_of_prod_hasFDerivAt (hasFDerivAt_riskAwareLoss s a y α θ ϑ)

/-! #### Risk-Weight Trade-off Monotonicity and Trivial Classifier Limits -/

/-- Any nonempty compact subset `S ⊆ E × ℝ` attains a minimum of `riskAwareLoss`. -/
theorem exists_isMinOn_riskAwareLoss_of_isCompact (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (α : ℝ) {S : Set (E × ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S) :
    ∃ p ∈ S, IsMinOn (fun q : E × ℝ ↦ riskAwareLoss s a y α q.1 q.2) S p :=
  hcomp.exists_isMinOn hne (continuous_riskAwareLoss s a y α).continuousOn

private lemma trade_off_fnr_aux {F₁ F₂ G₁ G₂ α₁ α₂ : ℝ} (hα : α₁ < α₂)
    (h₁ : F₁ + α₁ * G₁ ≤ F₂ + α₁ * G₂) (h₂ : F₂ + α₂ * G₂ ≤ F₁ + α₂ * G₁) :
    G₂ ≤ G₁ := by
  have hdiff : 0 < α₂ - α₁ := sub_pos.mpr hα
  have hmul : (α₂ - α₁) * G₂ ≤ (α₂ - α₁) * G₁ := by linarith
  exact le_of_mul_le_mul_left hmul hdiff

private lemma trade_off_fpr_aux {F₁ F₂ G₁ G₂ α₁ : ℝ} (hα₁ : 0 ≤ α₁) (hG : G₂ ≤ G₁)
    (h₁ : F₁ + α₁ * G₁ ≤ F₂ + α₁ * G₂) :
    F₁ ≤ F₂ := by
  have hmul : α₁ * G₂ ≤ α₁ * G₁ := mul_le_mul_of_nonneg_left hG hα₁
  linarith

/-- Increasing the false-negative risk weight `α₁ < α₂` cannot increase the optimal surrogate FNR:
if `(θ₁, ϑ₁)` minimizes `riskAwareLoss ... α₁` on `S` and `(θ₂, ϑ₂)` minimizes
`riskAwareLoss ... α₂` on `S`, then `surrogateFNR s a y θ₂ ϑ₂ ≤ surrogateFNR s a y θ₁ ϑ₁`. -/
theorem fnr_antitone_of_isMinOn_riskAwareLoss {s : Finset κ} {a : κ → E} {y : κ → ℝ}
    {S : Set (E × ℝ)} {α₁ α₂ : ℝ} (hα : α₁ < α₂)
    {θ₁ θ₂ : E} {ϑ₁ ϑ₂ : ℝ} (h₁ : (θ₁, ϑ₁) ∈ S) (h₂ : (θ₂, ϑ₂) ∈ S)
    (hmin₁ : IsMinOn (fun p : E × ℝ ↦ riskAwareLoss s a y α₁ p.1 p.2) S (θ₁, ϑ₁))
    (hmin₂ : IsMinOn (fun p : E × ℝ ↦ riskAwareLoss s a y α₂ p.1 p.2) S (θ₂, ϑ₂)) :
    surrogateFNR s a y θ₂ ϑ₂ ≤ surrogateFNR s a y θ₁ ϑ₁ := by
  have hle₁ : riskAwareLoss s a y α₁ θ₁ ϑ₁ ≤ riskAwareLoss s a y α₁ θ₂ ϑ₂ :=
    isMinOn_iff.mp hmin₁ (θ₂, ϑ₂) h₂
  have hle₂ : riskAwareLoss s a y α₂ θ₂ ϑ₂ ≤ riskAwareLoss s a y α₂ θ₁ ϑ₁ :=
    isMinOn_iff.mp hmin₂ (θ₁, ϑ₁) h₁
  rw [riskAwareLoss_def, riskAwareLoss_def] at hle₁ hle₂
  exact trade_off_fnr_aux hα hle₁ hle₂

/-- Increasing a nonnegative risk weight `0 ≤ α₁ < α₂` cannot decrease the optimal surrogate FPR:
if `(θ₁, ϑ₁)` minimizes `riskAwareLoss ... α₁` on `S` and `(θ₂, ϑ₂)` minimizes
`riskAwareLoss ... α₂` on `S`, then `surrogateFPR s a y θ₁ ϑ₁ ≤ surrogateFPR s a y θ₂ ϑ₂`. -/
theorem fpr_mono_of_isMinOn_riskAwareLoss {s : Finset κ} {a : κ → E} {y : κ → ℝ}
    {S : Set (E × ℝ)} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂)
    {θ₁ θ₂ : E} {ϑ₁ ϑ₂ : ℝ} (h₁ : (θ₁, ϑ₁) ∈ S) (h₂ : (θ₂, ϑ₂) ∈ S)
    (hmin₁ : IsMinOn (fun p : E × ℝ ↦ riskAwareLoss s a y α₁ p.1 p.2) S (θ₁, ϑ₁))
    (hmin₂ : IsMinOn (fun p : E × ℝ ↦ riskAwareLoss s a y α₂ p.1 p.2) S (θ₂, ϑ₂)) :
    surrogateFPR s a y θ₁ ϑ₁ ≤ surrogateFPR s a y θ₂ ϑ₂ := by
  have hfnr := fnr_antitone_of_isMinOn_riskAwareLoss hα h₁ h₂ hmin₁ hmin₂
  have hle₁ : riskAwareLoss s a y α₁ θ₁ ϑ₁ ≤ riskAwareLoss s a y α₁ θ₂ ϑ₂ :=
    isMinOn_iff.mp hmin₁ (θ₂, ϑ₂) h₂
  rw [riskAwareLoss_def, riskAwareLoss_def] at hle₁
  exact trade_off_fpr_aux hα₁ hfnr hle₁

/-- As the bias `ϑ → +∞`, `surrogateFPR s a y θ ϑ → 1` whenever `negCount s y ≠ 0`. -/
theorem tendsto_surrogateFPR_atTop {s : Finset κ} {y : κ → ℝ} (hneg : negCount s y ≠ 0)
    (a : κ → E) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ surrogateFPR s a y θ ϑ) atTop (𝓝 1) := by
  have hterm : ∀ i ∈ s,
      Tendsto (fun ϑ : ℝ ↦ Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i))
        atTop (𝓝 (1 * (1 - y i))) := by
    intro i _
    have hadd : Tendsto (fun ϑ : ℝ ↦ ϑ + inner ℝ θ (a i)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact (Real.tendsto_sigmoid_atTop.comp hadd).mul tendsto_const_nhds
  have hsum :
      Tendsto (fun ϑ : ℝ ↦ ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i))
        atTop (𝓝 (negCount s y)) := by
    simpa [negCount_def, one_mul] using tendsto_finsetSum s hterm
  have hmul := (tendsto_const_nhds (x := (negCount s y)⁻¹)).mul hsum
  simpa [surrogateFPR_def, inv_mul_cancel₀ hneg] using hmul

/-- As the bias `ϑ → +∞`, `surrogateFNR s a y θ ϑ → 0`. -/
theorem tendsto_surrogateFNR_atTop (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ surrogateFNR s a y θ ϑ) atTop (𝓝 0) := by
  have hterm : ∀ i ∈ s,
      Tendsto (fun ϑ : ℝ ↦ (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i)
        atTop (𝓝 ((1 - 1) * y i)) := by
    intro i _
    have hadd : Tendsto (fun ϑ : ℝ ↦ ϑ + inner ℝ θ (a i)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds.sub (Real.tendsto_sigmoid_atTop.comp hadd)).mul tendsto_const_nhds
  have hsum :
      Tendsto (fun ϑ : ℝ ↦ ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i)
        atTop (𝓝 0) := by
    simpa [sub_self, zero_mul] using tendsto_finsetSum s hterm
  simpa [surrogateFNR_def, mul_zero] using (tendsto_const_nhds (x := (posCount s y)⁻¹)).mul hsum

/-- As the bias `ϑ → +∞`, `riskAwareLoss s a y α θ ϑ → 1` whenever `negCount s y ≠ 0`. -/
theorem tendsto_riskAwareLoss_atTop {s : Finset κ} {y : κ → ℝ} (hneg : negCount s y ≠ 0)
    (a : κ → E) (α : ℝ) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ riskAwareLoss s a y α θ ϑ) atTop (𝓝 1) := by
  have h := (tendsto_surrogateFPR_atTop hneg a θ).add
    ((tendsto_const_nhds (x := α)).mul (tendsto_surrogateFNR_atTop s a y θ))
  simpa [riskAwareLoss_def, mul_zero, add_zero] using h

/-- As the bias `ϑ → -∞`, `surrogateFPR s a y θ ϑ → 0`. -/
theorem tendsto_surrogateFPR_atBot (s : Finset κ) (a : κ → E) (y : κ → ℝ) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ surrogateFPR s a y θ ϑ) atBot (𝓝 0) := by
  have hterm : ∀ i ∈ s,
      Tendsto (fun ϑ : ℝ ↦ Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i))
        atBot (𝓝 (0 * (1 - y i))) := by
    intro i _
    have hadd : Tendsto (fun ϑ : ℝ ↦ ϑ + inner ℝ θ (a i)) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    exact (Real.tendsto_sigmoid_atBot.comp hadd).mul tendsto_const_nhds
  have hsum :
      Tendsto (fun ϑ : ℝ ↦ ∑ i ∈ s, Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i))
        atBot (𝓝 0) := by
    simpa [zero_mul] using tendsto_finsetSum s hterm
  simpa [surrogateFPR_def, mul_zero] using (tendsto_const_nhds (x := (negCount s y)⁻¹)).mul hsum

/-- As the bias `ϑ → -∞`, `surrogateFNR s a y θ ϑ → 1` whenever `posCount s y ≠ 0`. -/
theorem tendsto_surrogateFNR_atBot {s : Finset κ} {y : κ → ℝ} (hpos : posCount s y ≠ 0)
    (a : κ → E) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ surrogateFNR s a y θ ϑ) atBot (𝓝 1) := by
  have hterm : ∀ i ∈ s,
      Tendsto (fun ϑ : ℝ ↦ (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i)
        atBot (𝓝 ((1 - 0) * y i)) := by
    intro i _
    have hadd : Tendsto (fun ϑ : ℝ ↦ ϑ + inner ℝ θ (a i)) atBot atBot :=
      tendsto_id.atBot_add tendsto_const_nhds
    exact (tendsto_const_nhds.sub (Real.tendsto_sigmoid_atBot.comp hadd)).mul tendsto_const_nhds
  have hsum :
      Tendsto (fun ϑ : ℝ ↦ ∑ i ∈ s, (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i)
        atBot (𝓝 (posCount s y)) := by
    simpa [posCount_def, sub_zero, one_mul] using tendsto_finsetSum s hterm
  have hmul := (tendsto_const_nhds (x := (posCount s y)⁻¹)).mul hsum
  simpa [surrogateFNR_def, inv_mul_cancel₀ hpos] using hmul

/-- As the bias `ϑ → -∞`, `riskAwareLoss s a y α θ ϑ → α` whenever `posCount s y ≠ 0`. -/
theorem tendsto_riskAwareLoss_atBot {s : Finset κ} {y : κ → ℝ} (hpos : posCount s y ≠ 0)
    (a : κ → E) (α : ℝ) (θ : E) :
    Tendsto (fun ϑ : ℝ ↦ riskAwareLoss s a y α θ ϑ) atBot (𝓝 α) := by
  have h := (tendsto_surrogateFPR_atBot s a y θ).add
    ((tendsto_const_nhds (x := α)).mul (tendsto_surrogateFNR_atBot hpos a θ))
  simpa [riskAwareLoss_def, mul_one, zero_add] using h

/-- For any finite dataset `s` and slope `θ`, sufficiently large biases `ϑ ≥ ϑ₀` yield the
trivial all-undesirable classifier `headClassifier θ ϑ (a i) = 1` on all `i ∈ s`. -/
theorem exists_forall_headClassifier_eq_one_of_le (s : Finset κ) (a : κ → E) (θ : E) :
    ∃ ϑ₀ : ℝ, ∀ ϑ : ℝ, ϑ₀ ≤ ϑ → ∀ i ∈ s, headClassifier θ ϑ (a i) = 1 := by
  refine ⟨∑ i ∈ s, |inner ℝ θ (a i)|, fun ϑ hϑ i hi ↦ ?_⟩
  rw [headClassifier_eq_one_iff]
  have habs : |inner ℝ θ (a i)| ≤ ∑ j ∈ s, |inner ℝ θ (a j)| :=
    Finset.single_le_sum (f := fun j ↦ |inner ℝ θ (a j)|) (fun _ _ ↦ abs_nonneg _) hi
  have hneg : -inner ℝ θ (a i) ≤ |inner ℝ θ (a i)| := neg_le_abs _
  linarith

/-- For any finite dataset `s` and slope `θ`, sufficiently negative biases `ϑ ≤ ϑ₀` yield the
trivial all-desirable classifier `headClassifier θ ϑ (a i) = 0` on all `i ∈ s`. -/
theorem exists_forall_headClassifier_eq_zero_of_le (s : Finset κ) (a : κ → E) (θ : E) :
    ∃ ϑ₀ : ℝ, ∀ ϑ : ℝ, ϑ ≤ ϑ₀ → ∀ i ∈ s, headClassifier θ ϑ (a i) = 0 := by
  refine ⟨-(∑ i ∈ s, |inner ℝ θ (a i)|) - 1, fun ϑ hϑ i hi ↦ ?_⟩
  rw [headClassifier_eq_zero_iff]
  have habs : |inner ℝ θ (a i)| ≤ ∑ j ∈ s, |inner ℝ θ (a j)| :=
    Finset.single_le_sum (f := fun j ↦ |inner ℝ θ (a j)|) (fun _ _ ↦ abs_nonneg _) hi
  have hle : inner ℝ θ (a i) ≤ |inner ℝ θ (a i)| := le_abs_self _
  linarith

/-- Closed form along the constant-classifier line `θ = 0` when `negCount s y ≠ 0` and
`posCount s y ≠ 0`: `riskAwareLoss s a y α 0 ϑ = α - (α - 1) * Real.sigmoid ϑ`. -/
theorem riskAwareLoss_zero_eq {s : Finset κ} {y : κ → ℝ}
    (hneg : negCount s y ≠ 0) (hpos : posCount s y ≠ 0)
    (a : κ → E) (α ϑ : ℝ) :
    riskAwareLoss s a y α 0 ϑ = α - (α - 1) * Real.sigmoid ϑ := by
  have hfpr : surrogateFPR s a y 0 ϑ = Real.sigmoid ϑ := by
    rw [surrogateFPR_def]
    simp only [inner_zero_left, add_zero, ← Finset.mul_sum]
    rw [← negCount_def, mul_comm (Real.sigmoid ϑ), ← mul_assoc, inv_mul_cancel₀ hneg, one_mul]
  have hfnr : surrogateFNR s a y 0 ϑ = 1 - Real.sigmoid ϑ := by
    rw [surrogateFNR_def]
    simp only [inner_zero_left, add_zero, ← Finset.mul_sum]
    rw [← posCount_def, mul_comm (1 - Real.sigmoid ϑ), ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [riskAwareLoss_def, hfpr, hfnr]
  ring

/-- For `1 < α`, `negCount s y ≠ 0`, and `posCount s y ≠ 0`, the risk-aware loss along the
constant-classifier line `θ = 0` is strictly decreasing in `ϑ`. -/
theorem strictAnti_riskAwareLoss_zero {s : Finset κ} {y : κ → ℝ}
    (hneg : negCount s y ≠ 0) (hpos : posCount s y ≠ 0)
    (a : κ → E) {α : ℝ} (hα : 1 < α) :
    StrictAnti (fun ϑ : ℝ ↦ riskAwareLoss s a y α 0 ϑ) := by
  intro ϑ₁ ϑ₂ hlt
  dsimp only
  rw [riskAwareLoss_zero_eq hneg hpos, riskAwareLoss_zero_eq hneg hpos]
  have hsig : Real.sigmoid ϑ₁ < Real.sigmoid ϑ₂ := Real.sigmoid_strictMono hlt
  nlinarith

/-- Along `θ = 0`, `riskAwareLoss s a y α 0 ϑ → 1` as `ϑ → +∞` when `negCount s y ≠ 0`. -/
theorem tendsto_riskAwareLoss_zero_atTop {s : Finset κ} {y : κ → ℝ} (hneg : negCount s y ≠ 0)
    (a : κ → E) (α : ℝ) :
    Tendsto (fun ϑ : ℝ ↦ riskAwareLoss s a y α 0 ϑ) atTop (𝓝 1) :=
  tendsto_riskAwareLoss_atTop hneg a α 0

/-- Along `θ = 0`, `riskAwareLoss s a y α 0 ϑ → α` as `ϑ → -∞` when `posCount s y ≠ 0`. -/
theorem tendsto_riskAwareLoss_zero_atBot {s : Finset κ} {y : κ → ℝ} (hpos : posCount s y ≠ 0)
    (a : κ → E) (α : ℝ) :
    Tendsto (fun ϑ : ℝ ↦ riskAwareLoss s a y α 0 ϑ) atBot (𝓝 α) :=
  tendsto_riskAwareLoss_atBot hpos a α 0

/-- For `1 < α`, `negCount s y ≠ 0`, and `posCount s y ≠ 0`, every finite constant-probe bias `ϑ`
has loss strictly sandwiched between the `ϑ → +∞` all-undesirable limit `1` and the `ϑ → -∞`
all-desirable limit `α`. -/
theorem one_lt_riskAwareLoss_zero_lt_alpha {s : Finset κ} {y : κ → ℝ}
    (hneg : negCount s y ≠ 0) (hpos : posCount s y ≠ 0)
    (a : κ → E) {α : ℝ} (hα : 1 < α) (ϑ : ℝ) :
    1 < riskAwareLoss s a y α 0 ϑ ∧ riskAwareLoss s a y α 0 ϑ < α := by
  rw [riskAwareLoss_zero_eq hneg hpos]
  have hs0 : 0 < Real.sigmoid ϑ := Real.sigmoid_pos ϑ
  have hs1 : Real.sigmoid ϑ < 1 := Real.sigmoid_lt_one ϑ
  constructor <;> nlinarith

end SurrogateLosses

/-! ### Weighted Negative Log-Likelihood Comparison -/

section WeightedNLL

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted negative log-likelihood loss of the headwise logistic classifier with class weights
`w₀` (negative class) and `w₁` (positive class). -/
noncomputable def weightedNLL (s : Finset κ) (a : κ → E) (y : κ → ℝ) (w₀ w₁ : ℝ)
    (θ : E) (ϑ : ℝ) : ℝ :=
  -∑ i ∈ s,
    (w₁ * y i * Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i))) +
      w₀ * (1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))))

/-- Definitional expansion of `weightedNLL`. -/
theorem weightedNLL_def (s : Finset κ) (a : κ → E) (y : κ → ℝ) (w₀ w₁ : ℝ) (θ : E) (ϑ : ℝ) :
    weightedNLL s a y w₀ w₁ θ ϑ =
      -∑ i ∈ s,
        (w₁ * y i * Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i))) +
          w₀ * (1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) :=
  rfl

private lemma bernoulliNLL_one_eq (η : ℝ) :
    ProbabilityTheory.bernoulliNLL 1 η = -Real.log (Real.sigmoid η) := by
  rw [ProbabilityTheory.bernoulliNLL_def]
  ring

private lemma bernoulliNLL_zero_eq (η : ℝ) :
    ProbabilityTheory.bernoulliNLL 0 η = -Real.log (1 - Real.sigmoid η) := by
  rw [ProbabilityTheory.bernoulliNLL_def]
  ring

/-- Decomposition of `weightedNLL` into pure-label `ProbabilityTheory.bernoulliNLL 1` and
`ProbabilityTheory.bernoulliNLL 0` terms, valid for arbitrary real `y`. -/
theorem weightedNLL_eq_sum_bernoulliNLL_one_zero (s : Finset κ) (a : κ → E) (y : κ → ℝ)
    (w₀ w₁ : ℝ) (θ : E) (ϑ : ℝ) :
    weightedNLL s a y w₀ w₁ θ ϑ =
      ∑ i ∈ s,
        (w₁ * y i * ProbabilityTheory.bernoulliNLL 1 (ϑ + inner ℝ θ (a i)) +
          w₀ * (1 - y i) * ProbabilityTheory.bernoulliNLL 0 (ϑ + inner ℝ θ (a i))) := by
  rw [weightedNLL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bernoulliNLL_one_eq, bernoulliNLL_zero_eq]
  ring

/-- On binary labels `y i ∈ {0, 1}`, `weightedNLL` equals the sample-weighted sum of
`ProbabilityTheory.bernoulliNLL (y i) (ϑ + ⟪θ, a i⟫_ℝ)`. -/
theorem weightedNLL_eq_sum_bernoulliNLL {s : Finset κ} {y : κ → ℝ}
    (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1) (a : κ → E) (w₀ w₁ : ℝ) (θ : E) (ϑ : ℝ) :
    weightedNLL s a y w₀ w₁ θ ϑ =
      ∑ i ∈ s, (w₁ * y i + w₀ * (1 - y i)) *
        ProbabilityTheory.bernoulliNLL (y i) (ϑ + inner ℝ θ (a i)) := by
  rw [weightedNLL_eq_sum_bernoulliNLL_one_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases hy i hi with h | h <;> rw [h] <;> ring

private noncomputable def affineLogitLinearMap (v : E) : E × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ E ℝ + (innerSL ℝ v).toLinearMap.comp (LinearMap.fst ℝ E ℝ)

private lemma affineLogitLinearMap_apply (v : E) (p : E × ℝ) :
    affineLogitLinearMap v p = p.2 + inner ℝ p.1 v := by
  simp [affineLogitLinearMap, real_inner_comm]

private lemma convexOn_univ_sum_weightedNLL (s : Finset κ) (a : κ → E) {y : κ → ℝ}
    {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ
      (fun p : E × ℝ ↦
        ∑ i ∈ s,
          (w₁ * y i * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a i)) +
            w₀ * (1 - y i) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a i)))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (E := E × ℝ))
  | insert i t hi ih =>
    have hsplit :
        (fun p : E × ℝ ↦
          ∑ j ∈ insert i t,
            (w₁ * y j * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a j)) +
              w₀ * (1 - y j) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a j)))) =
          (fun p : E × ℝ ↦
            w₁ * y i * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a i)) +
              w₀ * (1 - y i) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a i))) +
            fun p : E × ℝ ↦
              ∑ j ∈ t,
                (w₁ * y j * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a j)) +
                  w₀ * (1 - y j) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a j))) := by
      ext p
      simp [Finset.sum_insert hi]
    rw [hsplit]
    have hyi := hy i (Finset.mem_insert_self i t)
    have hbase1 :
        ConvexOn ℝ Set.univ
          (fun p : E × ℝ ↦ ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a i))) := by
      simpa only [add_zero, affineLogitLinearMap_apply] using
        ProbabilityTheory.convexOn_univ_bernoulliNLL_comp_affine 1 (affineLogitLinearMap (a i)) 0
    have hbase0 :
        ConvexOn ℝ Set.univ
          (fun p : E × ℝ ↦ ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a i))) := by
      simpa only [add_zero, affineLogitLinearMap_apply] using
        ProbabilityTheory.convexOn_univ_bernoulliNLL_comp_affine 0 (affineLogitLinearMap (a i)) 0
    have hterm1 :
        ConvexOn ℝ Set.univ
          (fun p : E × ℝ ↦
            w₁ * y i * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a i))) :=
      hbase1.smul (mul_nonneg hw₁ hyi.1)
    have hterm0 :
        ConvexOn ℝ Set.univ
          (fun p : E × ℝ ↦
            w₀ * (1 - y i) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a i))) :=
      hbase0.smul (mul_nonneg hw₀ (sub_nonneg.mpr hyi.2))
    exact (hterm1.add hterm0).add
      (ih fun j hj ↦ hy j (Finset.mem_insert_of_mem hj))

/-- Joint global convexity of `weightedNLL` in `(θ, ϑ) : E × ℝ` whenever `0 ≤ w₀`, `0 ≤ w₁`, and
all labels `y i` lie in `[0, 1]`. -/
theorem convexOn_univ_weightedNLL (s : Finset κ) (a : κ → E) {y : κ → ℝ}
    {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun p : E × ℝ ↦ weightedNLL s a y w₀ w₁ p.1 p.2) := by
  have heq :
      (fun p : E × ℝ ↦ weightedNLL s a y w₀ w₁ p.1 p.2) =
        fun p : E × ℝ ↦
          ∑ i ∈ s,
            (w₁ * y i * ProbabilityTheory.bernoulliNLL 1 (p.2 + inner ℝ p.1 (a i)) +
              w₀ * (1 - y i) * ProbabilityTheory.bernoulliNLL 0 (p.2 + inner ℝ p.1 (a i))) :=
    funext fun p ↦ weightedNLL_eq_sum_bernoulliNLL_one_zero s a y w₀ w₁ p.1 p.2
  rw [heq]
  exact convexOn_univ_sum_weightedNLL s a hw₀ hw₁ hy

/-- Logarithmic misprediction penalty `-Real.log p → +∞` as `p → 0⁺`. -/
theorem tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ -Real.log p) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- Logarithmic misprediction penalty `-Real.log (1 - p) → +∞` as `p → 1⁻`. -/
theorem tendsto_neg_log_one_sub_nhdsLT_one :
    Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun p : ℝ ↦ 1 - p) 1 := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun p hp ↦ sub_pos.mpr hp
  exact tendsto_neg_log_nhdsGT_zero.comp hsub

/-- Log-odds misprediction blowup `-Real.log (Real.sigmoid η) → +∞` as `η → -∞`. -/
theorem tendsto_neg_log_sigmoid_atBot :
    Tendsto (fun η : ℝ ↦ -Real.log (Real.sigmoid η)) atBot atTop := by
  refine tendsto_neg_log_nhdsGT_zero.comp ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    Real.tendsto_sigmoid_atBot (Filter.Eventually.of_forall Real.sigmoid_pos)

/-- Log-odds misprediction blowup `-Real.log (1 - Real.sigmoid η) → +∞` as `η → +∞`. -/
theorem tendsto_neg_log_one_sub_sigmoid_atTop :
    Tendsto (fun η : ℝ ↦ -Real.log (1 - Real.sigmoid η)) atTop atTop := by
  refine tendsto_neg_log_one_sub_nhdsLT_one.comp ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    Real.tendsto_sigmoid_atTop (Filter.Eventually.of_forall Real.sigmoid_lt_one)

/-- `weightedNLL` is nonnegative whenever `0 ≤ w₀`, `0 ≤ w₁`, and `y i ∈ [0, 1]` on `s`. -/
theorem weightedNLL_nonneg {s : Finset κ} {y : κ → ℝ}
    {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    0 ≤ weightedNLL s a y w₀ w₁ θ ϑ := by
  rw [weightedNLL_def, neg_nonneg]
  refine Finset.sum_nonpos fun i hi ↦ add_nonpos ?_ ?_
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₁ (hy i hi).1)
      (Real.log_nonpos (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _))
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw₀ (sub_nonneg.mpr (hy i hi).2))
      (Real.log_nonpos (sub_nonneg.mpr (Real.sigmoid_le_one _))
        (by linarith [Real.sigmoid_nonneg (ϑ + inner ℝ θ (a i))]))

private lemma sigmoid_le_neg_log_one_sub (u : ℝ) :
    Real.sigmoid u ≤ -Real.log (1 - Real.sigmoid u) := by
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (Real.sigmoid_lt_one u))]

private lemma one_sub_sigmoid_le_neg_log (u : ℝ) :
    1 - Real.sigmoid u ≤ -Real.log (Real.sigmoid u) := by
  linarith [Real.log_le_sub_one_of_pos (Real.sigmoid_pos u)]

private lemma weightedNLL_split_eq (s : Finset κ) (a : κ → E) (y : κ → ℝ) (α : ℝ)
    (θ : E) (ϑ : ℝ) :
    weightedNLL s a y (negCount s y)⁻¹ (α * (posCount s y)⁻¹) θ ϑ =
      -((negCount s y)⁻¹ *
          ∑ i ∈ s, (1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) +
        -(α * (posCount s y)⁻¹ *
          ∑ i ∈ s, y i * Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by
  rw [weightedNLL_def, Finset.sum_add_distrib, neg_add, add_comm]
  congr 1
  · rw [← neg_eq_iff_eq_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← neg_eq_iff_eq_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma alpha_mul_surrogateFNR_le_weightedNLL {s : Finset κ} {y : κ → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hy0 : ∀ i ∈ s, 0 ≤ y i) (hpos : 0 ≤ posCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    α * surrogateFNR s a y θ ϑ ≤
      -(α * (posCount s y)⁻¹ *
        ∑ i ∈ s, y i * Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by
  rw [surrogateFNR_def, ← mul_assoc, ← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (mul_nonneg hα (inv_nonneg.mpr hpos))
  calc
    (1 - Real.sigmoid (ϑ + inner ℝ θ (a i))) * y i
      ≤ (-Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i)))) * y i :=
        mul_le_mul_of_nonneg_right (one_sub_sigmoid_le_neg_log _) (hy0 i hi)
    _ = -(y i * Real.log (Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by ring

/-- Pointwise linear-vs-log domination on `[0, 1]` labels: `riskAwareLoss` is everywhere bounded
above by `weightedNLL` with matching class weights `w₀ = (negCount s y)⁻¹` and
`w₁ = α * (posCount s y)⁻¹`. -/
theorem riskAwareLoss_le_weightedNLL_of_mem_Icc {s : Finset κ} {y : κ → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1)
    (hneg : 0 < negCount s y) (hpos : 0 < posCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    riskAwareLoss s a y α θ ϑ ≤
      weightedNLL s a y (negCount s y)⁻¹ (α * (posCount s y)⁻¹) θ ϑ := by
  have hfpr :
      surrogateFPR s a y θ ϑ ≤
        -((negCount s y)⁻¹ *
          ∑ i ∈ s, (1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by
    rw [surrogateFPR_def, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (inv_nonneg.mpr hneg.le)
    calc
      Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i)
        ≤ (-Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) * (1 - y i) :=
          mul_le_mul_of_nonneg_right (sigmoid_le_neg_log_one_sub _) (sub_nonneg.mpr (hy i hi).2)
      _ = -((1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by ring
  have hfnr := alpha_mul_surrogateFNR_le_weightedNLL hα (fun i hi ↦ (hy i hi).1) hpos.le a θ ϑ
  rw [riskAwareLoss_def, weightedNLL_split_eq]
  exact add_le_add hfpr hfnr

/-- Pointwise linear-vs-log domination on binary `{0, 1}` labels: `riskAwareLoss` is everywhere
bounded above by `weightedNLL` with matching weights `w₀ = (negCount s y)⁻¹` and
`w₁ = α * (posCount s y)⁻¹`. -/
theorem riskAwareLoss_le_weightedNLL {s : Finset κ} {y : κ → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1)
    (hneg : 0 < negCount s y) (hpos : 0 < posCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    riskAwareLoss s a y α θ ϑ ≤
      weightedNLL s a y (negCount s y)⁻¹ (α * (posCount s y)⁻¹) θ ϑ :=
  riskAwareLoss_le_weightedNLL_of_mem_Icc hα
    (fun i hi ↦ by rcases hy i hi with h | h <;> rw [h] <;> constructor <;> norm_num)
    hneg hpos a θ ϑ

/-- Strict linear-vs-log domination whenever `0 < negCount s y` and `0 < posCount s y`: because
`Real.sigmoid` takes values strictly inside `(0, 1)`, the strict tangent inequality
`1 - u < -Real.log u` holds at every sample, yielding strict inequality
`riskAwareLoss < weightedNLL`. -/
theorem riskAwareLoss_lt_weightedNLL {s : Finset κ} {y : κ → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hy : ∀ i ∈ s, y i = 0 ∨ y i = 1)
    (hneg : 0 < negCount s y) (hpos : 0 < posCount s y)
    (a : κ → E) (θ : E) (ϑ : ℝ) :
    riskAwareLoss s a y α θ ϑ <
      weightedNLL s a y (negCount s y)⁻¹ (α * (posCount s y)⁻¹) θ ϑ := by
  have hyIcc : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    rcases hy i hi with h | h <;> rw [h] <;> constructor <;> norm_num
  have hy1 : ∀ i ∈ s, y i ≤ 1 := fun i hi ↦ (hyIcc i hi).2
  obtain ⟨i₀, hi₀, hlt0⟩ := exists_lt_one_of_pos_negCount hy1 hneg
  have hlog1_lt : ∀ u : ℝ, Real.sigmoid u < -Real.log (1 - Real.sigmoid u) := fun u ↦ by
    have hpos_one_sub : 0 < 1 - Real.sigmoid u := sub_pos.mpr (Real.sigmoid_lt_one u)
    have hne_one : 1 - Real.sigmoid u ≠ 1 := by linarith [Real.sigmoid_pos u]
    linarith [Real.log_lt_sub_one_of_pos hpos_one_sub hne_one]
  have hfpr_lt :
      surrogateFPR s a y θ ϑ <
        -((negCount s y)⁻¹ *
          ∑ i ∈ s, (1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by
    rw [surrogateFPR_def, ← mul_neg, ← Finset.sum_neg_distrib]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum ?_ ⟨i₀, hi₀, ?_⟩) (inv_pos.mpr hneg)
    · intro i hi
      calc
        Real.sigmoid (ϑ + inner ℝ θ (a i)) * (1 - y i)
          ≤ (-Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) * (1 - y i) :=
            mul_le_mul_of_nonneg_right (sigmoid_le_neg_log_one_sub _) (sub_nonneg.mpr (hy1 i hi))
        _ = -((1 - y i) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i)))) := by ring
    · calc
        Real.sigmoid (ϑ + inner ℝ θ (a i₀)) * (1 - y i₀)
          < (-Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i₀)))) * (1 - y i₀) :=
            mul_lt_mul_of_pos_right (hlog1_lt _) hlt0
        _ = -((1 - y i₀) * Real.log (1 - Real.sigmoid (ϑ + inner ℝ θ (a i₀)))) := by ring
  have hfnr_le := alpha_mul_surrogateFNR_le_weightedNLL hα (fun i hi ↦ (hyIcc i hi).1) hpos.le a θ ϑ
  rw [riskAwareLoss_def, weightedNLL_split_eq]
  exact add_lt_add_of_lt_of_le hfpr_lt hfnr_le

end WeightedNLL

/-! ### Layerwise Voting Classifier -/

section LayerClassifier

variable {E ιH : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ιH]

/-- Layerwise voting classifier aggregating headwise classifiers `headClassifier (θ h) (ϑ h)` at
vote threshold `τ : ℝ`. -/
noncomputable def layerClassifier (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) : ℝ :=
  if τ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) then 1 else 0

/-- Definitional expansion of `layerClassifier`. -/
theorem layerClassifier_def (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a =
      if τ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) then 1 else 0 :=
  rfl

/-- Every evaluation of `layerClassifier` is binary (`0` or `1`). -/
theorem layerClassifier_mem_zero_one (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a = 0 ∨ layerClassifier θ ϑ τ a = 1 := by
  rw [layerClassifier_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `layerClassifier` is everywhere nonnegative. -/
theorem layerClassifier_nonneg (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    0 ≤ layerClassifier θ ϑ τ a := by
  rw [layerClassifier_def]
  split_ifs <;> norm_num

/-- `layerClassifier` is everywhere bounded above by `1`. -/
theorem layerClassifier_le_one (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a ≤ 1 := by
  rw [layerClassifier_def]
  split_ifs <;> norm_num

/-- `layerClassifier θ ϑ τ a = 1` if and only if the total vote count reaches `τ`. -/
@[simp, grind =]
theorem layerClassifier_eq_one_iff (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a = 1 ↔ τ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) := by
  rw [layerClassifier_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- `layerClassifier θ ϑ τ a = 0` if and only if the total vote count is strictly below `τ`. -/
@[simp, grind =]
theorem layerClassifier_eq_zero_iff (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a = 0 ↔ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) < τ := by
  rw [layerClassifier_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_lt_of_ge h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- `layerClassifier` is antitone in the vote threshold `τ`: raising `τ` cannot increase the
positive-vote indicator. -/
theorem layerClassifier_antitone_threshold (θ : ιH → E) (ϑ : ιH → ℝ) (a : ιH → E) :
    Antitone (fun τ : ℝ ↦ layerClassifier θ ϑ τ a) := by
  intro τ₁ τ₂ hτ
  dsimp only
  by_cases h₂ : τ₂ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h)
  · have h₁ : τ₁ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) := hτ.trans h₂
    rw [(layerClassifier_eq_one_iff θ ϑ τ₂ a).mpr h₂,
      (layerClassifier_eq_one_iff θ ϑ τ₁ a).mpr h₁]
  · have h0 : layerClassifier θ ϑ τ₂ a = 0 :=
      (layerClassifier_eq_zero_iff θ ϑ τ₂ a).mpr (lt_of_not_ge h₂)
    rw [h0]
    exact layerClassifier_nonneg θ ϑ τ₁ a

/-- `layerClassifier` is monotone with respect to pointwise increases of the headwise votes. -/
theorem layerClassifier_mono_head {θ₁ θ₂ : ιH → E} {ϑ₁ ϑ₂ : ιH → ℝ} {a₁ a₂ : ιH → E} (τ : ℝ)
    (h : ∀ h : ιH, headClassifier (θ₁ h) (ϑ₁ h) (a₁ h) ≤ headClassifier (θ₂ h) (ϑ₂ h) (a₂ h)) :
    layerClassifier θ₁ ϑ₁ τ a₁ ≤ layerClassifier θ₂ ϑ₂ τ a₂ := by
  by_cases h₁ : τ ≤ ∑ i : ιH, headClassifier (θ₁ i) (ϑ₁ i) (a₁ i)
  · have h₂ : τ ≤ ∑ i : ιH, headClassifier (θ₂ i) (ϑ₂ i) (a₂ i) :=
      h₁.trans (Finset.sum_le_sum fun i _ ↦ h i)
    rw [(layerClassifier_eq_one_iff θ₁ ϑ₁ τ a₁).mpr h₁,
      (layerClassifier_eq_one_iff θ₂ ϑ₂ τ a₂).mpr h₂]
  · have h0 : layerClassifier θ₁ ϑ₁ τ a₁ = 0 :=
      (layerClassifier_eq_zero_iff θ₁ ϑ₁ τ a₁).mpr (lt_of_not_ge h₁)
    rw [h0]
    exact layerClassifier_nonneg θ₂ ϑ₂ τ a₂

/-- The sum of headwise classifier outputs equals the cardinality of the positively voting heads. -/
theorem sum_headClassifier_eq_card_filter (θ : ιH → E) (ϑ : ιH → ℝ) (a : ιH → E) :
    ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) =
      ((Finset.univ.filter fun h : ιH ↦ 0 ≤ ϑ h + inner ℝ (θ h) (a h)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [headClassifier_eq_ite_nonneg]
  split_ifs <;> simp [*]

/-- Characterization of `layerClassifier θ ϑ τ a = 1` in terms of the number of positively voting
heads. -/
theorem layerClassifier_eq_one_iff_card_filter (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) (a : ιH → E) :
    layerClassifier θ ϑ τ a = 1 ↔
      τ ≤ ((Finset.univ.filter fun h : ιH ↦ 0 ≤ ϑ h + inner ℝ (θ h) (a h)).card : ℝ) := by
  rw [layerClassifier_eq_one_iff, sum_headClassifier_eq_card_filter]

/-- Majority voting specialization at threshold `⌊|ιH| / 2⌋`: `layerClassifier` outputs `1` iff
at least `Fintype.card ιH / 2` heads satisfy `0 ≤ ϑ h + ⟪θ h, a h⟫_ℝ`. -/
theorem layerClassifier_majority_eq_one_iff (θ : ιH → E) (ϑ : ιH → ℝ) (a : ιH → E) :
    layerClassifier θ ϑ ((Fintype.card ιH / 2 : ℕ) : ℝ) a = 1 ↔
      Fintype.card ιH / 2 ≤
        (Finset.univ.filter fun h : ιH ↦ 0 ≤ ϑ h + inner ℝ (θ h) (a h)).card := by
  rw [layerClassifier_eq_one_iff_card_filter, Nat.cast_le]

/-- Any layerwise threshold `τ ≤ 0` classifies every activation tuple as `1`. -/
theorem layerClassifier_eq_one_of_le_zero (θ : ιH → E) (ϑ : ιH → ℝ) {τ : ℝ} (hτ : τ ≤ 0)
    (a : ιH → E) :
    layerClassifier θ ϑ τ a = 1 :=
  (layerClassifier_eq_one_iff θ ϑ τ a).mpr
    (hτ.trans (Finset.sum_nonneg fun h _ ↦ headClassifier_nonneg (θ h) (ϑ h) (a h)))

/-- Any layerwise threshold `τ > |ιH|` classifies every activation tuple as `0`. -/
theorem layerClassifier_eq_zero_of_card_lt (θ : ιH → E) (ϑ : ιH → ℝ) {τ : ℝ}
    (hτ : (Fintype.card ιH : ℝ) < τ) (a : ιH → E) :
    layerClassifier θ ϑ τ a = 0 := by
  refine (layerClassifier_eq_zero_iff θ ϑ τ a).mpr ?_
  have hle : ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) ≤ (Fintype.card ιH : ℝ) := by
    calc
      ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h)
        ≤ ∑ _h : ιH, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ headClassifier_le_one (θ h) (ϑ h) (a h)
      _ = (Fintype.card ιH : ℝ) := by simp
  exact hle.trans_lt hτ

/-- The layerwise voting classifier is Borel measurable on `ιH → E`. -/
@[fun_prop]
theorem measurable_layerClassifier [MeasurableSpace E] [OpensMeasurableSpace E]
    (θ : ιH → E) (ϑ : ιH → ℝ) (τ : ℝ) :
    Measurable (layerClassifier θ ϑ τ) := by
  have heq :
      layerClassifier θ ϑ τ =
        fun a : ιH → E ↦ if τ ≤ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h) then (1 : ℝ) else 0 :=
    funext (layerClassifier_def θ ϑ τ)
  rw [heq]
  have hsum : Measurable (fun a : ιH → E ↦ ∑ h : ιH, headClassifier (θ h) (ϑ h) (a h)) :=
    Finset.measurable_sum Finset.univ fun h _ ↦
      (measurable_headClassifier (θ h) (ϑ h)).comp (measurable_pi_apply h)
  exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const

end LayerClassifier

/-! ### Nontrivial Benchmarks and Consistency Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on a balanced two-sample dataset,
`surrogateFPR` and `surrogateFNR` lie strictly in `(0, 1)`, `riskAwareLoss` is strictly dominated
by `weightedNLL`, and compact parameter balls admit risk-aware minimizers satisfying the `α`
trade-off inequalities. -/
theorem exists_nontrivial_probe_witness :
    let s : Finset (Fin 2) := Finset.univ
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]]
    let y : Fin 2 → ℝ := ![0, 1]
    let θ := WithLp.toLp 2 ![(1 : ℝ), 0]
    surrogateFPR s a y θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      surrogateFNR s a y θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      riskAwareLoss s a y 2 θ 0 <
        weightedNLL s a y (negCount s y)⁻¹ (2 * (posCount s y)⁻¹) θ 0 ∧
      ∃ p₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1,
      ∃ p₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1,
        IsMinOn (fun p ↦ riskAwareLoss s a y 1 p.1 p.2) (Metric.closedBall 0 1) p₁ ∧
        IsMinOn (fun p ↦ riskAwareLoss s a y 2 p.1 p.2) (Metric.closedBall 0 1) p₂ ∧
        surrogateFNR s a y p₂.1 p₂.2 ≤ surrogateFNR s a y p₁.1 p₁.2 ∧
        surrogateFPR s a y p₁.1 p₁.2 ≤ surrogateFPR s a y p₂.1 p₂.2 := by
  let s : Finset (Fin 2) := Finset.univ
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]]
  let y : Fin 2 → ℝ := ![0, 1]
  let θ := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hybin : ∀ i ∈ s, y i = 0 ∨ y i = 1 := fun i _ ↦ by
    fin_cases i <;> simp [y]
  have hyIcc : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    rcases hybin i hi with h | h <;> rw [h] <;> constructor <;> norm_num
  have hneg : 0 < negCount s y := by
    rw [negCount_def, Fin.sum_univ_two]
    norm_num [y]
  have hpos : 0 < posCount s y := by
    rw [posCount_def, Fin.sum_univ_two]
    norm_num [y]
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1) :=
    isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨p₁, hp₁, hmin₁⟩ :=
    exists_isMinOn_riskAwareLoss_of_isCompact s a y 1 hne hcomp
  obtain ⟨p₂, hp₂, hmin₂⟩ :=
    exists_isMinOn_riskAwareLoss_of_isCompact s a y 2 hne hcomp
  refine ⟨surrogateFPR_mem_Ioo hyIcc hneg a θ 0, surrogateFNR_mem_Ioo hyIcc hpos a θ 0,
    riskAwareLoss_lt_weightedNLL (α := 2) (by norm_num) hybin hneg hpos a θ 0,
    p₁, hp₁, p₂, hp₂, hmin₁, hmin₂,
    fnr_antitone_of_isMinOn_riskAwareLoss (α₁ := 1) (α₂ := 2) (by norm_num) hp₁ hp₂ hmin₁ hmin₂,
    fpr_mono_of_isMinOn_riskAwareLoss (α₁ := 1) (α₂ := 2) (by norm_num) (by norm_num)
      hp₁ hp₂ hmin₁ hmin₂⟩

/-- Concrete three-head layerwise voting witness on `EuclideanSpace ℝ (Fin 2)`: two positive-margin
heads and one negative-margin head yield layerwise output `1` under majority threshold
`⌊3 / 2⌋ = 1` and output `0` under unanimous threshold `3`. -/
theorem exists_nontrivial_layer_voting_witness :
    let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let ϑ : Fin 3 → ℝ := ![0, 0, -2]
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    layerClassifier θ ϑ ((Fintype.card (Fin 3) / 2 : ℕ) : ℝ) a = 1 ∧
      layerClassifier θ ϑ 3 a = 0 := by
  let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
  let ϑ : Fin 3 → ℝ := ![0, 0, -2]
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
  have hinner :
      inner ℝ (WithLp.toLp 2 ![(1 : ℝ), 0]) (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hsum : ∑ h : Fin 3, headClassifier (θ h) (ϑ h) (a h) = 2 := by
    rw [Fin.sum_univ_three]
    have h0 : headClassifier (θ 0) (ϑ 0) (a 0) = 1 :=
      (headClassifier_eq_one_iff _ _ _).mpr (by dsimp [θ, ϑ, a]; rw [hinner]; norm_num)
    have h1 : headClassifier (θ 1) (ϑ 1) (a 1) = 1 :=
      (headClassifier_eq_one_iff _ _ _).mpr (by dsimp [θ, ϑ, a]; rw [hinner]; norm_num)
    have h2 : headClassifier (θ 2) (ϑ 2) (a 2) = 0 :=
      (headClassifier_eq_zero_iff _ _ _).mpr (by dsimp [θ, ϑ, a]; rw [hinner]; norm_num)
    rw [h0, h1, h2]
    norm_num
  constructor
  · rw [layerClassifier_eq_one_iff, hsum]
    simp
  · rw [layerClassifier_eq_zero_iff, hsum]
    norm_num

end Witnesses

end Papers.arxiv_2501_15758
