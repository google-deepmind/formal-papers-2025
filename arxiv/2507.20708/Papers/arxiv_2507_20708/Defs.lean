module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Lafargue, Adriana Laurindo
   Monteiro, Emmanuelle Claeys, Laurent Risser, Jean-Michel Loubes, "Exposing the Illusion of
   Fairness: Auditing Vulnerabilities to Distributional Manipulation Attacks", arXiv:2507.20708
   (v3), https://arxiv.org/abs/2507.20708. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Core Definitions, Fairness Metrics, and Distributional Auditing Setup

Canonical definitions and foundational identities for the fairness auditing and distributional
manipulation framework of Lafargue, Monteiro, Claeys, Risser, and Loubes (`arXiv:2507.20708v3`).

## Main declarations

* `Papers.arxiv_2507_20708.posRate`, `Papers.arxiv_2507_20708.unboundedDisparateImpact`,
  `Papers.arxiv_2507_20708.disparateImpact`,
  `Papers.arxiv_2507_20708.demographicParityGap`,
  `Papers.arxiv_2507_20708.equalityOfOddsGap`: group-conditional positive prediction rates and
  global fairness metrics (`DI`, `DI_2`, `DP`, `EoO`).
* `Papers.arxiv_2507_20708.groupCount`, `Papers.arxiv_2507_20708.posGroupCount`: empirical
  cell counts and identities relating `MeasureTheory.uniformProbMeasure` to `DI` and `DI_2`.
* `Papers.arxiv_2507_20708.momentConstraintSet`,
  `Papers.arxiv_2507_20708.momentIneqConstraintSet`,
  `Papers.arxiv_2507_20708.auditeeFairnessMinDist`: constraint sets $\mathcal{D}_{\Phi, t}$
  and $\mathcal{D}_{\Phi, \ge t}$ and the malicious auditee projection problems.
* `Papers.arxiv_2507_20708.klDiv_map_descriptor_le`,
  `Papers.arxiv_2507_20708.wassersteinEDist_two_map_descriptor_le`: pushforward bounds under
  latent descriptor embeddings.

## Source correspondence

* Section 2.1 (`\label{DI}`, `main_all.tex:133-140`): `disparateImpact`,
  `disparateImpact_eq_one_iff`.
* Section 2.2–2.3 (`\label{s:method}`, `main_all.tex:144-153`): `momentConstraintSet`,
  `auditeeFairnessMinDist`.
* Section 5.1 (`main_all.tex:216-245`): `groupCount`, `posGroupCount`,
  `posGroupCount_eq_sum_indicator`.
* Appendix A (`\label{app:sec:other_fairness_metric}`, `main_all.tex:746`), Appendix B
  (`main_all.tex:773`), Appendix C (`\label{app:sec:extension}`, `main_all.tex:885-889`), and
  Appendix K.1 (`main_all.tex:1170-1202`).
-/

public section

noncomputable section

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2507_20708

section FairnessMetrics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional positive prediction rate $\mathbb{P}(\widehat{Y} = 1 \mid S = s)$ for a binary
protected attribute `S : Ω → Bool` and binary prediction `Yhat : Ω → Bool`. -/
def posRate (P : Measure Ω) (S Yhat : Ω → Bool) (s : Bool) : ℝ :=
  (P[|{ω | S ω = s}]).real {ω | Yhat ω = true}

/-- Definitional equation for `posRate`. -/
theorem posRate_def (P : Measure Ω) (S Yhat : Ω → Bool) (s : Bool) :
    posRate P S Yhat s = (P[|{ω | S ω = s}]).real {ω | Yhat ω = true} := by
  rfl

/-- `posRate` is always nonnegative. -/
theorem posRate_nonneg (P : Measure Ω) (S Yhat : Ω → Bool) (s : Bool) :
    0 ≤ posRate P S Yhat s :=
  MeasureTheory.measureReal_nonneg

/-- `posRate` is at most `1`. -/
theorem posRate_le_one (P : Measure Ω) (S Yhat : Ω → Bool) (s : Bool) :
    posRate P S Yhat s ≤ 1 :=
  MeasureTheory.measureReal_le_one

/-- Exact ratio representation of `posRate` under measurability of `{S = s}`. -/
theorem posRate_eq_div (P : Measure Ω) (S Yhat : Ω → Bool) (s : Bool)
    (hS : MeasurableSet {ω | S ω = s}) :
    posRate P S Yhat s =
      P.real {ω | S ω = s ∧ Yhat ω = true} / P.real {ω | S ω = s} := by
  rw [posRate_def, Measure.real_def, ProbabilityTheory.cond_apply hS]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← Measure.real_def,
    ← Measure.real_def]
  have hset : {ω | S ω = s} ∩ {ω | Yhat ω = true} = {ω | S ω = s ∧ Yhat ω = true} := by
    ext ω; simp
  rw [hset]

/-- Unbounded Disparate Impact ratio $DI_2(f, \mathbb{P}, S) :=
\frac{\mathbb{P}(\widehat{Y} = 1 \mid S = 0)}{\mathbb{P}(\widehat{Y} = 1 \mid S = 1)}$. -/
def unboundedDisparateImpact (P : Measure Ω) (S Yhat : Ω → Bool) : ℝ :=
  posRate P S Yhat false / posRate P S Yhat true

/-- Definitional equation for `unboundedDisparateImpact`. -/
theorem unboundedDisparateImpact_def (P : Measure Ω) (S Yhat : Ω → Bool) :
    unboundedDisparateImpact P S Yhat = posRate P S Yhat false / posRate P S Yhat true := by
  rfl

/-- Disparate Impact ratio $DI(f, \mathbb{P}, S) :=
\frac{\min(\mathbb{P}(\widehat{Y}=1 \mid S=0), \mathbb{P}(\widehat{Y}=1 \mid S=1))}
{\max(\mathbb{P}(\widehat{Y}=1 \mid S=0), \mathbb{P}(\widehat{Y}=1 \mid S=1))}$. -/
def disparateImpact (P : Measure Ω) (S Yhat : Ω → Bool) : ℝ :=
  min (posRate P S Yhat false) (posRate P S Yhat true) /
    max (posRate P S Yhat false) (posRate P S Yhat true)

/-- Definitional equation for `disparateImpact`. -/
theorem disparateImpact_def (P : Measure Ω) (S Yhat : Ω → Bool) :
    disparateImpact P S Yhat =
      min (posRate P S Yhat false) (posRate P S Yhat true) /
        max (posRate P S Yhat false) (posRate P S Yhat true) := by
  rfl

/-- `disparateImpact` is always nonnegative. -/
theorem disparateImpact_nonneg (P : Measure Ω) (S Yhat : Ω → Bool) :
    0 ≤ disparateImpact P S Yhat := by
  rw [disparateImpact_def]
  exact div_nonneg (le_min (posRate_nonneg P S Yhat false) (posRate_nonneg P S Yhat true))
    (le_max_of_le_left (posRate_nonneg P S Yhat false))

/-- `disparateImpact` is at most `1`. -/
theorem disparateImpact_le_one (P : Measure Ω) (S Yhat : Ω → Bool) :
    disparateImpact P S Yhat ≤ 1 := by
  rw [disparateImpact_def]
  have hmax_nonneg : 0 ≤ max (posRate P S Yhat false) (posRate P S Yhat true) :=
    le_max_of_le_left (posRate_nonneg P S Yhat false)
  rcases eq_or_lt_of_le hmax_nonneg with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 min_le_max

/-- Statistical parity characterization: when at least one group has positive acceptance rate,
$DI(f, \mathbb{P}, S) = 1$ if and only if $\mathbb{P}(\widehat{Y}=1 \mid S=0) =
\mathbb{P}(\widehat{Y}=1 \mid S=1)$. -/
theorem disparateImpact_eq_one_iff {P : Measure Ω} {S Yhat : Ω → Bool}
    (hpos : 0 < posRate P S Yhat false ∨ 0 < posRate P S Yhat true) :
    disparateImpact P S Yhat = 1 ↔ posRate P S Yhat false = posRate P S Yhat true := by
  rw [disparateImpact_def]
  have hmax : 0 < max (posRate P S Yhat false) (posRate P S Yhat true) :=
    hpos.elim lt_max_of_lt_left lt_max_of_lt_right
  rw [div_eq_one_iff_eq hmax.ne']
  constructor
  · intro h
    rcases le_total (posRate P S Yhat false) (posRate P S Yhat true) with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using h
    · simpa [min_eq_right hle, max_eq_left hle] using h.symm
  · intro h
    simp [h]

/-- Relation `DI = min DI₂ DI₂⁻¹` when both group positive rates are strictly positive. -/
theorem disparateImpact_eq_min_inv {P : Measure Ω} {S Yhat : Ω → Bool}
    (h0 : 0 < posRate P S Yhat false) (h1 : 0 < posRate P S Yhat true) :
    disparateImpact P S Yhat =
      min (unboundedDisparateImpact P S Yhat) (unboundedDisparateImpact P S Yhat)⁻¹ := by
  rw [disparateImpact_def, unboundedDisparateImpact_def, inv_div]
  rcases le_total (posRate P S Yhat false) (posRate P S Yhat true) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, min_eq_left]
    exact (div_le_div_iff₀ h1 h0).2 (by nlinarith)
  · rw [min_eq_right hle, max_eq_left hle, min_eq_right]
    exact (div_le_div_iff₀ h0 h1).2 (by nlinarith)

/-- Under the convention `posRate false ≤ posRate true`, `DI = DI₂`. -/
theorem disparateImpact_eq_unbounded {P : Measure Ω} {S Yhat : Ω → Bool}
    (hle : posRate P S Yhat false ≤ posRate P S Yhat true) :
    disparateImpact P S Yhat = unboundedDisparateImpact P S Yhat := by
  rw [disparateImpact_def, unboundedDisparateImpact_def, min_eq_left hle, max_eq_right hle]

/-- When `posRate true ≤ posRate false`, `DI = DI₂⁻¹`. -/
theorem disparateImpact_eq_unbounded_inv {P : Measure Ω} {S Yhat : Ω → Bool}
    (hle : posRate P S Yhat true ≤ posRate P S Yhat false) :
    disparateImpact P S Yhat = (unboundedDisparateImpact P S Yhat)⁻¹ := by
  rw [disparateImpact_def, unboundedDisparateImpact_def, inv_div, min_eq_right hle,
    max_eq_left hle]

/-- Demographic (Disparate) Parity gap $\mathrm{DP}(f, \mathbb{P}, S) :=
|\mathbb{P}(\widehat{Y}=1 \mid S=1) - \mathbb{P}(\widehat{Y}=1 \mid S=0)|$. -/
def demographicParityGap (P : Measure Ω) (S Yhat : Ω → Bool) : ℝ :=
  |posRate P S Yhat true - posRate P S Yhat false|

/-- Definitional equation for `demographicParityGap`. -/
theorem demographicParityGap_def (P : Measure Ω) (S Yhat : Ω → Bool) :
    demographicParityGap P S Yhat = |posRate P S Yhat true - posRate P S Yhat false| := by
  rfl

/-- Demographic Parity gap is nonnegative. -/
theorem demographicParityGap_nonneg (P : Measure Ω) (S Yhat : Ω → Bool) :
    0 ≤ demographicParityGap P S Yhat :=
  abs_nonneg _

/-- Under positive acceptance rates, `DP = 0` iff `DI = 1`. -/
theorem demographicParityGap_eq_zero_iff_disparateImpact_eq_one {P : Measure Ω} {S Yhat : Ω → Bool}
    (hpos : 0 < posRate P S Yhat false ∨ 0 < posRate P S Yhat true) :
    demographicParityGap P S Yhat = 0 ↔ disparateImpact P S Yhat = 1 := by
  rw [demographicParityGap_def, abs_eq_zero, sub_eq_zero, eq_comm,
    disparateImpact_eq_one_iff hpos]

/-- True-positive conditional acceptance rate $\mathbb{P}(\widehat{Y}=1 \mid S=s \land Y=1)$. -/
def condPosRate (P : Measure Ω) (S Yhat Y : Ω → Bool) (s : Bool) : ℝ :=
  (P[|{ω | S ω = s ∧ Y ω = true}]).real {ω | Yhat ω = true}

/-- Definitional equation for `condPosRate`. -/
theorem condPosRate_def (P : Measure Ω) (S Yhat Y : Ω → Bool) (s : Bool) :
    condPosRate P S Yhat Y s = (P[|{ω | S ω = s ∧ Y ω = true}]).real {ω | Yhat ω = true} := by
  rfl

/-- Additive Equality of Odds (True Positive Rate) gap $\mathrm{EoO}(f, \mathbb{P}, S) :=
|\mathbb{P}(\widehat{Y}=1 \mid S=1 \land Y=1) - \mathbb{P}(\widehat{Y}=1 \mid S=0 \land Y=1)|$. -/
def equalityOfOddsGap (P : Measure Ω) (S Yhat Y : Ω → Bool) : ℝ :=
  |condPosRate P S Yhat Y true - condPosRate P S Yhat Y false|

/-- Definitional equation for `equalityOfOddsGap`. -/
theorem equalityOfOddsGap_def (P : Measure Ω) (S Yhat Y : Ω → Bool) :
    equalityOfOddsGap P S Yhat Y =
      |condPosRate P S Yhat Y true - condPosRate P S Yhat Y false| := by
  rfl

/-- Equality of Odds gap is nonnegative. -/
theorem equalityOfOddsGap_nonneg (P : Measure Ω) (S Yhat Y : Ω → Bool) :
    0 ≤ equalityOfOddsGap P S Yhat Y :=
  abs_nonneg _

end FairnessMetrics

section EmpiricalCounts

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Number of individuals with protected attribute `S i = s` in a sample of size `n`. -/
def groupCount (S : Fin n → Bool) (s : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ S i = s).card

/-- Definitional equation for `groupCount`. -/
theorem groupCount_def (S : Fin n → Bool) (s : Bool) :
    groupCount S s = (Finset.univ.filter fun i ↦ S i = s).card := by
  rfl

/-- Number of individuals with positive outcome `Yhat i = true` and `S i = s`. -/
def posGroupCount (S Yhat : Fin n → Bool) (s : Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ Yhat i = true ∧ S i = s).card

/-- Definitional equation for `posGroupCount`. -/
theorem posGroupCount_def (S Yhat : Fin n → Bool) (s : Bool) :
    posGroupCount S Yhat s = (Finset.univ.filter fun i ↦ Yhat i = true ∧ S i = s).card := by
  rfl

/-- The two group counts sum to the total sample size `n`. -/
theorem groupCount_false_add_true (S : Fin n → Bool) :
    groupCount S false + groupCount S true = n := by
  have h := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ S i = false)
    (s := Finset.univ)
  simpa [groupCount_def, Bool.not_eq_false] using h

/-- `posGroupCount S Yhat s` is bounded above by `groupCount S s`. -/
theorem posGroupCount_le_groupCount (S Yhat : Fin n → Bool) (s : Bool) :
    posGroupCount S Yhat s ≤ groupCount S s := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

/-- Indicator sum identity $\lambda_0 = \sum_i \widehat{Y}_i (1 - S_i)$ and
$\lambda_1 = \sum_i \widehat{Y}_i S_i$. -/
theorem posGroupCount_eq_sum_indicator (S Yhat : Fin n → Bool) :
    (posGroupCount S Yhat false : ℝ) =
      ∑ i : Fin n, (if Yhat i then (1 : ℝ) else 0) * (1 - if S i then (1 : ℝ) else 0) ∧
    (posGroupCount S Yhat true : ℝ) =
      ∑ i : Fin n, (if Yhat i then (1 : ℝ) else 0) * (if S i then (1 : ℝ) else 0) := by
  constructor
  · rw [posGroupCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases Yhat i <;> cases S i <;> simp
  · rw [posGroupCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases Yhat i <;> cases S i <;> simp

/-- Real measure of an arbitrary event under `MeasureTheory.uniformProbMeasure`. -/
theorem uniformProbMeasure_real_set [MeasurableSingletonClass Ω] (Z : Fin n → Ω) (A : Set Ω) :
    (uniformProbMeasure Z).real A =
      (Nat.card {i : Fin n | Z i ∈ A} : ℝ) / (n : ℝ) := by
  classical
  rw [Measure.real_def, uniformProbMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass,
    Fintype.card_fin]
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hcard : (Nat.card {i : Fin n | Z i ∈ A} : ℝ) =
      ((Finset.univ.filter fun i ↦ Z i ∈ A).card : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
  rw [hcard]
  have hsum : (∑ i : Fin n, ENNReal.ofReal ((n : ℝ)⁻¹) * A.indicator 1 (Z i)) =
      ENNReal.ofReal (((Finset.univ.filter fun i ↦ Z i ∈ A).card : ℝ) / (n : ℝ)) := by
    calc (∑ i : Fin n, ENNReal.ofReal ((n : ℝ)⁻¹) * A.indicator 1 (Z i))
        = ∑ i : Fin n, ENNReal.ofReal (if Z i ∈ A then (n : ℝ)⁻¹ else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : Z i ∈ A <;> simp [hi]
      _ = ENNReal.ofReal (∑ i : Fin n, if Z i ∈ A then (n : ℝ)⁻¹ else 0) := by
            rw [← ENNReal.ofReal_sum_of_nonneg]
            intro i _; split_ifs <;> positivity
      _ = ENNReal.ofReal (((Finset.univ.filter fun i ↦ Z i ∈ A).card : ℝ) / (n : ℝ)) := by
            congr 1
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, ENNReal.toReal_ofReal (by positivity)]

/-- Exact group probability under `uniformProbMeasure`. -/
theorem uniformProbMeasure_real_group [MeasurableSingletonClass Ω] (Z : Fin n → Ω)
    (S : Ω → Bool) (s : Bool) :
    (uniformProbMeasure Z).real {ω | S ω = s} = (groupCount (S ∘ Z) s : ℝ) / (n : ℝ) := by
  rw [uniformProbMeasure_real_set, groupCount_def]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2

/-- Exact positive-group probability under `uniformProbMeasure`. -/
theorem uniformProbMeasure_real_posGroup [MeasurableSingletonClass Ω] (Z : Fin n → Ω)
    (S Yhat : Ω → Bool) (s : Bool) :
    (uniformProbMeasure Z).real {ω | S ω = s ∧ Yhat ω = true} =
      (posGroupCount (S ∘ Z) (Yhat ∘ Z) s : ℝ) / (n : ℝ) := by
  rw [uniformProbMeasure_real_set, posGroupCount_def]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2; ext i; simp [and_comm]

/-- Empirical conditional positive rate `posRate (uniformProbMeasure Z) S Yhat s = λ_s / n_s`. -/
theorem posRate_uniformProbMeasure [MeasurableSingletonClass Ω] (Z : Fin n → Ω)
    {S Yhat : Ω → Bool} (hS : Measurable S) (s : Bool) :
    posRate (uniformProbMeasure Z) S Yhat s =
      (posGroupCount (S ∘ Z) (Yhat ∘ Z) s : ℝ) / (groupCount (S ∘ Z) s : ℝ) := by
  have hSm : MeasurableSet {ω | S ω = s} := hS (measurableSet_singleton s)
  rw [posRate_eq_div (uniformProbMeasure Z) S Yhat s hSm,
    uniformProbMeasure_real_posGroup, uniformProbMeasure_real_group]
  by_cases hn : n = 0
  · subst hn
    have hgc0 : groupCount (S ∘ Z) s = 0 := by simp [groupCount_def]
    have hpc0 : posGroupCount (S ∘ Z) (Yhat ∘ Z) s = 0 := by simp [posGroupCount_def]
    simp [hgc0, hpc0]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [div_div_div_cancel_right₀ hn_ne]

/-- Empirical unbounded Disparate Impact formula $DI_2 = \frac{\lambda_0 n_1}{\lambda_1 n_0}$. -/
theorem unboundedDisparateImpact_uniformProbMeasure [MeasurableSingletonClass Ω] (Z : Fin n → Ω)
    {S Yhat : Ω → Bool} (hS : Measurable S) :
    unboundedDisparateImpact (uniformProbMeasure Z) S Yhat =
      ((posGroupCount (S ∘ Z) (Yhat ∘ Z) false : ℝ) * (groupCount (S ∘ Z) true : ℝ)) /
        ((posGroupCount (S ∘ Z) (Yhat ∘ Z) true : ℝ) * (groupCount (S ∘ Z) false : ℝ)) := by
  rw [unboundedDisparateImpact_def, posRate_uniformProbMeasure Z hS false,
    posRate_uniformProbMeasure Z hS true]
  rw [div_div_div_eq, mul_comm (posGroupCount (S ∘ Z) (Yhat ∘ Z) true : ℝ) _]

end EmpiricalCounts

section ConstraintProblems

variable {E : Type*} [MeasurableSpace E]

/-- Constraint set $\mathcal{D}_{\Phi, t}$ of probability measures `P` on `E` satisfying the
moment equality $\int_E \Phi(x) \,\mathrm{d}P(x) = t$ coordinatewise. -/
def momentConstraintSet {k : ℕ} (Φ : E → Fin k → ℝ) (t : Fin k → ℝ) : Set (Measure E) :=
  {P | IsProbabilityMeasure P ∧ (∀ j, Integrable (fun x ↦ Φ x j) P) ∧
    (∀ j, ∫ x, Φ x j ∂P = t j)}

/-- Definitional characterization of `momentConstraintSet`. -/
theorem mem_momentConstraintSet_iff {k : ℕ} {Φ : E → Fin k → ℝ} {t : Fin k → ℝ} {P : Measure E} :
    P ∈ momentConstraintSet Φ t ↔
      IsProbabilityMeasure P ∧ (∀ j, Integrable (fun x ↦ Φ x j) P) ∧
        (∀ j, ∫ x, Φ x j ∂P = t j) := by
  rfl

/-- Inequality constraint set $\mathcal{D}_{\Phi, \ge t}$ of probability measures `P` on `E`
satisfying $\int_E \Phi(x) \,\mathrm{d}P(x) \ge t$ coordinatewise. -/
def momentIneqConstraintSet {k : ℕ} (Φ : E → Fin k → ℝ) (t : Fin k → ℝ) : Set (Measure E) :=
  {P | IsProbabilityMeasure P ∧ (∀ j, Integrable (fun x ↦ Φ x j) P) ∧
    (∀ j, t j ≤ ∫ x, Φ x j ∂P)}

/-- Definitional characterization of `momentIneqConstraintSet`. -/
theorem mem_momentIneqConstraintSet_iff {k : ℕ} {Φ : E → Fin k → ℝ} {t : Fin k → ℝ}
    {P : Measure E} :
    P ∈ momentIneqConstraintSet Φ t ↔
      IsProbabilityMeasure P ∧ (∀ j, Integrable (fun x ↦ Φ x j) P) ∧
        (∀ j, t j ≤ ∫ x, Φ x j ∂P) := by
  rfl

/-- Every measure in `momentConstraintSet Φ t` belongs to `momentIneqConstraintSet Φ t`. -/
theorem momentConstraintSet_subset_momentIneqConstraintSet {k : ℕ} (Φ : E → Fin k → ℝ)
    (t : Fin k → ℝ) :
    momentConstraintSet Φ t ⊆ momentIneqConstraintSet Φ t :=
  fun _ h ↦ ⟨h.1, h.2.1, fun j ↦ (h.2.2 j).ge⟩

/-- Minimal distributional discrepancy $\inf_{P \in \mathcal{P}(E),\, \mathrm{DI}(f, P, S) \ge t}
d(P, Q_n)$ in the malicious auditee optimization problem. -/
def auditeeFairnessMinDist (d : Measure E → Measure E → ℝ≥0∞)
    (S Yhat : E → Bool) (t : ℝ) (Q : Measure E) : ℝ≥0∞ :=
  ⨅ (P : Measure E) (_ : IsProbabilityMeasure P) (_ : t ≤ disparateImpact P S Yhat), d P Q

/-- Definitional equation for `auditeeFairnessMinDist`. -/
theorem auditeeFairnessMinDist_def (d : Measure E → Measure E → ℝ≥0∞)
    (S Yhat : E → Bool) (t : ℝ) (Q : Measure E) :
    auditeeFairnessMinDist d S Yhat t Q =
      ⨅ (P : Measure E) (_ : IsProbabilityMeasure P) (_ : t ≤ disparateImpact P S Yhat), d P Q := by
  rfl

/-- Upper bound on `auditeeFairnessMinDist` from any feasible fairwashed measure `P`. -/
theorem auditeeFairnessMinDist_le (d : Measure E → Measure E → ℝ≥0∞)
    {S Yhat : E → Bool} {t : ℝ} {P Q : Measure E} [IsProbabilityMeasure P]
    (hDI : t ≤ disparateImpact P S Yhat) :
    auditeeFairnessMinDist d S Yhat t Q ≤ d P Q := by
  rw [auditeeFairnessMinDist_def]
  exact iInf₂_le_of_le P ‹_› (iInf_le_of_le hDI le_rfl)

end ConstraintProblems

section DescriptorEmbeddings

/-- Data processing bound under a measurable descriptor embedding $D : E \to F$:
$D_{\mathrm{KL}}(D_\sharp P \Vert D_\sharp Q) \le D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem klDiv_map_descriptor_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] {D : E → F}
    (hD : Measurable D) :
    klDiv (P.map D) (Q.map D) ≤ klDiv P Q :=
  InformationTheory.klDiv_map_le P Q hD

/-- Lipschitz Wasserstein bound under a latent descriptor embedding $D : E \to F$:
$W_2(D_\sharp P, D_\sharp Q) \le L \cdot W_2(P, Q)$. -/
theorem wassersteinEDist_two_map_descriptor_le {E F : Type*} [MeasurableSpace E]
    [PseudoEMetricSpace E] [MeasurableSpace F] [PseudoEMetricSpace F]
    (hdF : Measurable fun z : F × F ↦ edist z.1 z.2)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : ℝ≥0} {D : E → F} (hD : Measurable D) (hLip : LipschitzWith L D) :
    TauCeti.wassersteinEDist 2 (P.map D) (Q.map D) ≤
      L * TauCeti.wassersteinEDist 2 P Q :=
  TauCeti.wassersteinEDist_map_le_mul hdF hD hLip P Q

end DescriptorEmbeddings

section Witnesses

/-- Non-vacuity witness on a concrete 4-point dataset (`(0,0), (0,0), (0,1), (1,1)`):
`groupCount` are `n₀ = 3`, `n₁ = 1`, `posGroupCount` are `λ₀ = 1`, `λ₁ = 1`, giving
`posRate false = 1/3`, `posRate true = 1`, `DI_2 = DI = 1/3`, and `DP = 2/3`. -/
theorem concrete_fourPoint_fairness_witness :
    let Z : Fin 4 → Bool × Bool :=
      ![(false, false), (false, false), (false, true), (true, true)]
    let S : Bool × Bool → Bool := Prod.fst
    let Yhat : Bool × Bool → Bool := Prod.snd
    let Q := uniformProbMeasure Z
    groupCount (S ∘ Z) false = 3 ∧
    groupCount (S ∘ Z) true = 1 ∧
    posGroupCount (S ∘ Z) (Yhat ∘ Z) false = 1 ∧
    posGroupCount (S ∘ Z) (Yhat ∘ Z) true = 1 ∧
    posRate Q S Yhat false = 1 / 3 ∧
    posRate Q S Yhat true = 1 ∧
    unboundedDisparateImpact Q S Yhat = 1 / 3 ∧
    disparateImpact Q S Yhat = 1 / 3 ∧
    demographicParityGap Q S Yhat = 2 / 3 := by
  intro Z S Yhat Q
  have hgc0 : groupCount (S ∘ Z) false = 3 := by decide
  have hgc1 : groupCount (S ∘ Z) true = 1 := by decide
  have hpc0 : posGroupCount (S ∘ Z) (Yhat ∘ Z) false = 1 := by decide
  have hpc1 : posGroupCount (S ∘ Z) (Yhat ∘ Z) true = 1 := by decide
  have hSm : Measurable S := measurable_of_finite S
  have hp0 : posRate Q S Yhat false = 1 / 3 := by
    rw [posRate_uniformProbMeasure Z hSm false, hpc0, hgc0]; norm_num
  have hp1 : posRate Q S Yhat true = 1 := by
    rw [posRate_uniformProbMeasure Z hSm true, hpc1, hgc1]; norm_num
  have hDI2 : unboundedDisparateImpact Q S Yhat = 1 / 3 := by
    rw [unboundedDisparateImpact_def, hp0, hp1]; norm_num
  have hDI : disparateImpact Q S Yhat = 1 / 3 := by
    rw [disparateImpact_eq_unbounded (by rw [hp0, hp1]; norm_num), hDI2]
  have hDP : demographicParityGap Q S Yhat = 2 / 3 := by
    rw [demographicParityGap_def, hp0, hp1]; norm_num
  exact ⟨hgc0, hgc1, hpc0, hpc1, hp0, hp1, hDI2, hDI, hDP⟩

end Witnesses

end Papers.arxiv_2507_20708
