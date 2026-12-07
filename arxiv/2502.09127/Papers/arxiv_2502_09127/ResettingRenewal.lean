module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_09127.ResettingObservables
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Equation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi


/-!
# Canonical Poisson-Resetting Renewal Space and Laplace Identities

This module constructs the canonical Poisson-resetting renewal process on `ℕ → Ω₀ × ℝ≥0` via
`Measure.infinitePi` and `TauCeti.Probability.nnrealExpMeasure`, proving the Laplace-domain
current, splitting-probability, and conditional first-passage renewal identities (`Eqs. (4)`,
`(8)`, `(9)`) of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_09127


section ResettingSpace

variable {Ω₀ ι : Type*}

/-- Single-cycle product measure `P₀ ⊗ Exp(r)` on `Ω₀ × ℝ≥0`. -/
def resetStepMeasure [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (r : ℝ) : Measure (Ω₀ × ℝ≥0) :=
  P₀.prod (TauCeti.Probability.nnrealExpMeasure r)

/-- Definition equation for `resetStepMeasure`. -/
theorem resetStepMeasure_def [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (r : ℝ) :
    resetStepMeasure P₀ r = P₀.prod (TauCeti.Probability.nnrealExpMeasure r) := by
  rw [resetStepMeasure]

/-- For `r > 0` and a probability measure `P₀`, `resetStepMeasure P₀ r` is a probability
measure. -/
theorem isProbabilityMeasure_resetStepMeasure [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (resetStepMeasure P₀ r) := by
  have := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  rw [resetStepMeasure_def]; infer_instance

/-- Canonical infinite-product measure on `ℕ → Ω₀ × ℝ≥0` for i.i.d. resetting cycles at rate
`r > 0` (defined as `0` when `P₀` is not a probability measure or `r ≤ 0`). -/
def resetSpaceMeasure [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (r : ℝ) : Measure (ℕ → Ω₀ × ℝ≥0) := by
  classical
  exact if h : IsProbabilityMeasure P₀ ∧ 0 < r then
    have : ∀ _ : ℕ, IsProbabilityMeasure (resetStepMeasure P₀ r) :=
      fun _ ↦ @isProbabilityMeasure_resetStepMeasure Ω₀ _ P₀ h.1 r h.2
    Measure.infinitePi (fun _ : ℕ ↦ resetStepMeasure P₀ r)
  else 0

/-- For a probability measure `P₀` and `r > 0`, `resetSpaceMeasure P₀ r` equals
`Measure.infinitePi (fun _ ↦ resetStepMeasure P₀ r)`. -/
theorem resetSpaceMeasure_eq_infinitePi [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [hP : IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    let _ : ∀ _ : ℕ, IsProbabilityMeasure (resetStepMeasure P₀ r) :=
      fun _ ↦ isProbabilityMeasure_resetStepMeasure P₀ hr
    resetSpaceMeasure P₀ r = Measure.infinitePi (fun _ : ℕ ↦ resetStepMeasure P₀ r) := by
  classical
  rw [resetSpaceMeasure, dite_eq_left_iff.mpr fun h ↦ absurd ⟨hP, hr⟩ h]

/-- For a probability measure `P₀` and `r > 0`, `resetSpaceMeasure P₀ r` is a probability
measure. -/
theorem isProbabilityMeasure_resetSpaceMeasure [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (resetSpaceMeasure P₀ r) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (resetStepMeasure P₀ r) :=
    fun _ ↦ isProbabilityMeasure_resetStepMeasure P₀ hr
  rw [resetSpaceMeasure_eq_infinitePi P₀ hr]; infer_instance

/-- Number of resets before first passage: the least `n : ℕ` with `T₀ (ω n).1 ≤ (ω n).2`, or `⊤`
if no cycle succeeds. -/
def resetCycleCount (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) : ℕ∞ := by
  classical
  exact if h : ∃ n : ℕ, T₀ (ω n).1 ≤ (ω n).2 then (Nat.find h : ℕ∞) else ⊤

theorem resetCycleCount_eq_natCast_iff (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) (n : ℕ) :
    resetCycleCount T₀ ω = (n : ℕ∞) ↔
      (∀ k < n, (ω k).2 < T₀ (ω k).1) ∧ T₀ (ω n).1 ≤ (ω n).2 := by
  classical
  rw [resetCycleCount]; split_ifs with h
  · rw [Nat.cast_inj]
    refine ⟨fun hn ↦ hn ▸ ⟨fun k hk ↦ lt_of_not_ge (Nat.find_min h hk), Nat.find_spec h⟩,
      fun ⟨hlt, hle⟩ ↦ le_antisymm (Nat.find_min' h hle)
        ((Nat.le_find_iff h n).mpr fun k hk ↦ not_le.mpr (hlt k hk))⟩
  · simp only [ENat.top_ne_natCast, false_iff, not_and, not_le]
    intro _; push Not at h; exact h n

theorem resetCycleCount_eq_top_iff (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) :
    resetCycleCount T₀ ω = ⊤ ↔ ∀ n : ℕ, (ω n).2 < T₀ (ω n).1 := by
  classical
  rw [resetCycleCount]; split_ifs with h
  · simpa only [ENat.natCast_ne_top, false_iff, not_forall, not_lt] using h
  · push Not at h; simp [h]

theorem resetCycleCount_lt_top_iff (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) :
    resetCycleCount T₀ ω < ⊤ ↔ ∃ n : ℕ, T₀ (ω n).1 ≤ (ω n).2 := by
  rw [lt_top_iff_ne_top, ne_eq, resetCycleCount_eq_top_iff]; push Not; rfl

theorem resetCycleCount_zero_iff (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) :
    resetCycleCount T₀ ω = 0 ↔ T₀ (ω 0).1 ≤ (ω 0).2 := by
  simpa using resetCycleCount_eq_natCast_iff T₀ ω 0

theorem resetCycleCount_succ_iff (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) (n : ℕ) :
    resetCycleCount T₀ ω = ((n + 1 : ℕ) : ℕ∞) ↔
      (ω 0).2 < T₀ (ω 0).1 ∧ resetCycleCount T₀ (fun k ↦ ω (k + 1)) = (n : ℕ∞) := by
  rw [resetCycleCount_eq_natCast_iff, resetCycleCount_eq_natCast_iff]
  refine ⟨fun ⟨hlt, hle⟩ ↦ ⟨hlt 0 (Nat.succ_pos n), fun k hk ↦ hlt (k + 1) (by lia), hle⟩,
    fun ⟨h0, hlt, hle⟩ ↦ ⟨fun k hk ↦ ?_, hle⟩⟩
  cases k with | zero => exact h0 | succ m => exact hlt m (Nat.lt_of_succ_lt_succ hk)

/-- Measurability of `resetCycleCount T₀` when `T₀` is measurable. -/
theorem measurable_resetCycleCount [MeasurableSpace Ω₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) :
    Measurable (resetCycleCount T₀) := by
  refine measurable_to_countable' fun c ↦ ?_
  have hlt : ∀ k : ℕ, MeasurableSet {ω : ℕ → Ω₀ × ℝ≥0 | (ω k).2 < T₀ (ω k).1} := fun k ↦
    measurableSet_lt (measurable_snd.comp (measurable_pi_apply k))
      (hT.comp (measurable_fst.comp (measurable_pi_apply k)))
  cases c using ENat.recTopCoe with
  | top =>
    rw [show resetCycleCount T₀ ⁻¹' {⊤} = ⋂ n : ℕ, {ω : ℕ → Ω₀ × ℝ≥0 | (ω n).2 < T₀ (ω n).1} from
      by ext ω; simp [resetCycleCount_eq_top_iff]]
    exact MeasurableSet.iInter hlt
  | coe n =>
    rw [show resetCycleCount T₀ ⁻¹' {(n : ℕ∞)} =
        (⋂ k ∈ Finset.range n, {ω : ℕ → Ω₀ × ℝ≥0 | (ω k).2 < T₀ (ω k).1}) ∩
          {ω : ℕ → Ω₀ × ℝ≥0 | T₀ (ω n).1 ≤ (ω n).2} from
      by ext ω; simp [resetCycleCount_eq_natCast_iff]]
    exact (Finset.measurableSet_biInter _ fun k _ ↦ hlt k).inter
      (measurableSet_le (hT.comp (measurable_fst.comp (measurable_pi_apply n)))
        (measurable_snd.comp (measurable_pi_apply n)))

/-- Total first-passage time under Poisson resetting `T_r(ω) = ∑_{k < n} R_k + T₀(X_n)` when
`resetCycleCount T₀ ω = n`, and `0` when `resetCycleCount T₀ ω = ⊤`. -/
def resetExitTime (T₀ : Ω₀ → ℝ≥0) (ω : ℕ → Ω₀ × ℝ≥0) : ℝ≥0 :=
  if resetCycleCount T₀ ω = ⊤ then 0
  else let n := (resetCycleCount T₀ ω).toNat; (∑ k ∈ Finset.range n, (ω k).2) + T₀ (ω n).1

theorem resetExitTime_of_eq_natCast {T₀ : Ω₀ → ℝ≥0} {ω : ℕ → Ω₀ × ℝ≥0} {n : ℕ}
    (hn : resetCycleCount T₀ ω = (n : ℕ∞)) :
    resetExitTime T₀ ω = (∑ k ∈ Finset.range n, (ω k).2) + T₀ (ω n).1 := by
  rw [resetExitTime, ite_eq_right_iff.mpr fun h ↦ absurd (hn.symm.trans h) (ENat.natCast_ne_top n),
    hn, ENat.toNat_natCast]

theorem resetExitTime_of_eq_top {T₀ : Ω₀ → ℝ≥0} {ω : ℕ → Ω₀ × ℝ≥0}
    (htop : resetCycleCount T₀ ω = ⊤) : resetExitTime T₀ ω = 0 := by
  rw [resetExitTime, ite_eq_left_iff.mpr fun h ↦ absurd htop h]

theorem resetExitTime_shift_of_lt {T₀ : Ω₀ → ℝ≥0} {ω : ℕ → Ω₀ × ℝ≥0}
    (h0 : (ω 0).2 < T₀ (ω 0).1) (htail : resetCycleCount T₀ (fun k ↦ ω (k + 1)) < ⊤) :
    resetExitTime T₀ ω = (ω 0).2 + resetExitTime T₀ (fun k ↦ ω (k + 1)) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htail.ne
  rw [resetExitTime_of_eq_natCast ((resetCycleCount_succ_iff T₀ ω n).mpr ⟨h0, hn.symm⟩),
    resetExitTime_of_eq_natCast hn.symm, Finset.sum_range_succ']; abel

/-- Measurability of `resetExitTime T₀` when `T₀` is measurable. -/
theorem measurable_resetExitTime [MeasurableSpace Ω₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) :
    Measurable (resetExitTime T₀) := fun s hs ↦ by
  rw [show resetExitTime T₀ ⁻¹' s =
      ((resetCycleCount T₀ ⁻¹' {⊤}) ∩ (fun _ : ℕ → Ω₀ × ℝ≥0 ↦ (0 : ℝ≥0)) ⁻¹' s) ∪
      ⋃ n : ℕ, (resetCycleCount T₀ ⁻¹' {(n : ℕ∞)}) ∩
        (fun ω ↦ (∑ k ∈ Finset.range n, (ω k).2) + T₀ (ω n).1) ⁻¹' s from by
    ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_singleton_iff, mem_iUnion]
    cases hc : resetCycleCount T₀ ω using ENat.recTopCoe with
    | top => simp [resetExitTime_of_eq_top hc] | coe n => simp [resetExitTime_of_eq_natCast hc]]
  exact ((measurable_resetCycleCount hT (.singleton ⊤)).inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun n ↦ (measurable_resetCycleCount hT (.singleton (n : ℕ∞))).inter
      (((Finset.measurable_fun_sum _ fun k _ ↦ measurable_snd.comp (measurable_pi_apply k)).add
        (hT.comp (measurable_fst.comp (measurable_pi_apply n)))) hs))

/-- Exit outcome under Poisson resetting `O_r(ω) = O₀(X_n)` when `resetCycleCount T₀ ω = n`,
falling back to `O₀(X₀)` on the null set `resetCycleCount T₀ ω = ⊤`. -/
def resetExitOutcome (T₀ : Ω₀ → ℝ≥0) (O₀ : Ω₀ → ι) (ω : ℕ → Ω₀ × ℝ≥0) : ι :=
  if resetCycleCount T₀ ω = ⊤ then O₀ (ω 0).1 else O₀ (ω (resetCycleCount T₀ ω).toNat).1

theorem resetExitOutcome_of_eq_natCast {T₀ : Ω₀ → ℝ≥0} (O₀ : Ω₀ → ι) {ω : ℕ → Ω₀ × ℝ≥0} {n : ℕ}
    (hn : resetCycleCount T₀ ω = (n : ℕ∞)) : resetExitOutcome T₀ O₀ ω = O₀ (ω n).1 := by
  rw [resetExitOutcome,
    ite_eq_right_iff.mpr fun h ↦ absurd (hn.symm.trans h) (ENat.natCast_ne_top n),
    hn, ENat.toNat_natCast]

theorem resetExitOutcome_of_eq_top {T₀ : Ω₀ → ℝ≥0} (O₀ : Ω₀ → ι) {ω : ℕ → Ω₀ × ℝ≥0}
    (htop : resetCycleCount T₀ ω = ⊤) : resetExitOutcome T₀ O₀ ω = O₀ (ω 0).1 := by
  rw [resetExitOutcome, ite_eq_left_iff.mpr fun h ↦ absurd htop h]

/-- Measurability of `resetExitOutcome T₀ O₀` when `T₀` and `O₀` are measurable. -/
theorem measurable_resetExitOutcome [MeasurableSpace Ω₀] [MeasurableSpace ι]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀) :
    Measurable (resetExitOutcome T₀ O₀) := fun s hs ↦ by
  rw [show resetExitOutcome T₀ O₀ ⁻¹' s =
      ((resetCycleCount T₀ ⁻¹' {⊤}) ∩ (fun ω ↦ O₀ (ω 0).1) ⁻¹' s) ∪
      ⋃ n : ℕ, (resetCycleCount T₀ ⁻¹' {(n : ℕ∞)}) ∩ (fun ω ↦ O₀ (ω n).1) ⁻¹' s from by
    ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_singleton_iff, mem_iUnion]
    cases hc : resetCycleCount T₀ ω using ENat.recTopCoe with
    | top => simp [resetExitOutcome_of_eq_top O₀ hc]
    | coe n => simp [resetExitOutcome_of_eq_natCast O₀ hc]]
  exact ((measurable_resetCycleCount hT (MeasurableSet.singleton ⊤)).inter
      ((hO.comp (measurable_fst.comp (measurable_pi_apply 0))) hs)).union
    (MeasurableSet.iUnion fun n ↦ (measurable_resetCycleCount hT (.singleton (n : ℕ∞))).inter
      ((hO.comp (measurable_fst.comp (measurable_pi_apply n))) hs))

/-- Decomposition of `resetSpaceMeasure` into the first cycle and shifted tail process. -/
theorem map_head_tail_resetSpace [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    (resetSpaceMeasure P₀ r).map (fun ω ↦ (ω 0, fun n : ℕ ↦ ω (n + 1))) =
      (resetStepMeasure P₀ r).prod (resetSpaceMeasure P₀ r) := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (resetStepMeasure P₀ r) :=
    fun _ ↦ isProbabilityMeasure_resetStepMeasure P₀ hr
  rw [resetSpaceMeasure_eq_infinitePi P₀ hr]
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range (fun n : ℕ ↦ n + 1)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨n, hn⟩; exact Nat.succ_ne_zero n hn
  have hcomp := @TauCeti.Probability.infinitePi_map_pair_comp ℕ Unit ℕ (Ω₀ × ℝ≥0) _
    (fun _ : ℕ ↦ resetStepMeasure P₀ r) hprob (fun _ ↦ 0) (fun n ↦ n + 1) Nat.succ_injective hdisj
  have hhead : (Measure.infinitePi fun _ : ℕ ↦ resetStepMeasure P₀ r).map
      (fun x (_ : Unit) ↦ x 0) = (resetStepMeasure P₀ r).map (fun p (_ : Unit) ↦ p) := by
    have hconst : Measurable (fun (p : Ω₀ × ℝ≥0) (_ : Unit) ↦ p) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [show (fun (x : ℕ → Ω₀ × ℝ≥0) (_ : Unit) ↦ x 0) =
        (fun (p : Ω₀ × ℝ≥0) (_ : Unit) ↦ p) ∘ (fun x ↦ x 0) from rfl,
      ← Measure.map_map hconst (measurable_pi_apply 0),
      @Measure.infinitePi_map_eval ℕ (fun _ ↦ Ω₀ × ℝ≥0) _ (fun _ ↦ resetStepMeasure P₀ r) hprob 0]
  let e : (Unit → Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) → (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) := fun q ↦ (q.1 (), q.2)
  have he : Measurable e := (measurable_pi_apply ()).comp measurable_fst |>.prodMk measurable_snd
  have hmap := congrArg (Measure.map e) hcomp
  rw [hhead, Measure.map_map he (by fun_prop),
    show ((resetStepMeasure P₀ r).map (fun p (_ : Unit) ↦ p)).prod
        (Measure.infinitePi fun _ : ℕ ↦ resetStepMeasure P₀ r) =
      ((resetStepMeasure P₀ r).map (fun p (_ : Unit) ↦ p)).prod
        ((Measure.infinitePi fun _ : ℕ ↦ resetStepMeasure P₀ r).map id) by simp,
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_map he (by fun_prop)] at hmap
  rwa [show e ∘ (fun x : ℕ → Ω₀ × ℝ≥0 ↦ (fun (_ : Unit) ↦ x 0, fun b ↦ x b.succ)) =
        fun ω ↦ (ω 0, fun n ↦ ω (n + 1)) from rfl,
      show e ∘ Prod.map (fun (p : Ω₀ × ℝ≥0) (_ : Unit) ↦ p) id = id from rfl,
      Measure.map_id] at hmap

/-- Marginal distribution of the initial cycle `ω ↦ ω 0` under `resetSpaceMeasure`. -/
theorem map_eval_zero_resetSpace [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    (resetSpaceMeasure P₀ r).map (fun ω ↦ ω 0) = resetStepMeasure P₀ r := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (resetStepMeasure P₀ r) :=
    fun _ ↦ isProbabilityMeasure_resetStepMeasure P₀ hr
  rw [resetSpaceMeasure_eq_infinitePi P₀ hr]
  exact @Measure.infinitePi_map_eval ℕ (fun _ ↦ Ω₀ × ℝ≥0) _
    (fun _ ↦ resetStepMeasure P₀ r) hprob 0

private lemma measureReal_Ici_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (x : ℝ≥0) :
    (TauCeti.Probability.nnrealExpMeasure r).real (Ici x) = Real.exp (-r * (x : ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rcases eq_or_lt_of_le x.coe_nonneg with hx0 | hxpos
  · have hx : x = 0 := NNReal.eq hx0.symm; subst hx
    rw [NNReal.coe_zero, mul_zero, Real.exp_zero,
      show Ici (0 : ℝ≥0) = univ by ext t; simp, probReal_univ]
  · have hpre : Real.toNNReal ⁻¹' Ici x = Ici (x : ℝ) := by
      ext t; simp only [mem_preimage, mem_Ici]; by_cases ht : 0 ≤ t
      · exact Real.le_toNNReal_iff_coe_le ht
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge ht)]
        exact ⟨fun h ↦ absurd h (not_le.mpr (by exact_mod_cast hxpos)),
          fun h ↦ absurd (le_trans hxpos.le h) ht⟩
    have hreal : (ProbabilityTheory.expMeasure r).real (Ici (x : ℝ)) =
        (ProbabilityTheory.expMeasure r).real (Ioi (x : ℝ)) := by
      rw [measureReal_def, measureReal_def,
        ← measure_sdiff_null (show ProbabilityTheory.expMeasure r {(x : ℝ)} = 0 by simp)]
      congr 2; ext t; simp
    rw [measureReal_def, TauCeti.Probability.nnrealExpMeasure_def,
      Measure.map_apply measurable_real_toNNReal measurableSet_Ici, hpre, ← measureReal_def,
      hreal, TauCeti.Probability.measureReal_Ioi_expMeasure hr (x : ℝ),
      ite_eq_left_iff.mpr fun h ↦ absurd x.coe_nonneg h, neg_mul]

/-- Integration against `nnrealExpMeasure r` written as an integral over `(0, ∞)`. -/
theorem integral_nnrealExpMeasure_eq_integral_Ioi {r : ℝ} (hr : 0 < r) {g : ℝ≥0 → ℝ}
    (hg : Measurable g) :
    ∫ τ : ℝ≥0, g τ ∂(TauCeti.Probability.nnrealExpMeasure r) =
      ∫ t in Ioi (0 : ℝ), (r * Real.exp (-(r * t))) * g t.toNNReal := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hg.aestronglyMeasurable,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  simp [smul_eq_mul]

private lemma integral_resetStep_fail [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ p : Ω₀ × ℝ≥0, (if p.2 < T₀ p.1 then Real.exp (-s * (p.2 : ℝ)) else 0)
        ∂(resetStepMeasure P₀ r)) = r * uncondSurvivalLT P₀ T₀ (r + s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have : IsProbabilityMeasure (resetStepMeasure P₀ r) := isProbabilityMeasure_resetStepMeasure P₀ hr
  let f : Ω₀ × ℝ≥0 → ℝ := fun p ↦ if p.2 < T₀ p.1 then Real.exp (-s * (p.2 : ℝ)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_snd (hT.comp measurable_fst))
      ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
        (NNReal.continuous_coe.measurable.comp measurable_snd)) measurable_const
  have hf_int : Integrable f (resetStepMeasure P₀ r) := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [f]; split_ifs
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) p.2.coe_nonneg
    · simp
  have hrs : 0 < r + s := add_pos_of_pos_of_nonneg hr hs
  have hinner : ∀ ω : Ω₀,
      (∫ τ : ℝ≥0, f (ω, τ) ∂(TauCeti.Probability.nnrealExpMeasure r)) =
        r * ((1 - Real.exp (-(r + s) * (T₀ ω : ℝ))) / (r + s)) := by
    intro ω
    have hg_meas : Measurable (fun τ : ℝ≥0 ↦ f (ω, τ)) :=
      Measurable.ite
        (measurableSet_lt measurable_id (measurable_const : Measurable fun _ : ℝ≥0 ↦ T₀ ω))
        ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
          NNReal.continuous_coe.measurable) measurable_const
    rw [integral_nnrealExpMeasure_eq_integral_Ioi hr hg_meas]
    have hcongr : EqOn (fun t : ℝ ↦ (r * Real.exp (-(r * t))) * f (ω, t.toNNReal))
        (fun t : ℝ ↦ r * (if t < (T₀ ω : ℝ) then Real.exp (-(r + s) * t) else 0)) (Ioi 0) := by
      intro t ht; have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hlt : t.toNNReal < T₀ ω ↔ t < (T₀ ω : ℝ) := Real.toNNReal_lt_iff_lt_coe ht0
      by_cases h : t < (T₀ ω : ℝ)
      · simp only [f, hlt.mpr h, h, ↓reduceIte, Real.coe_toNNReal t ht0]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp only [f, mt hlt.mp h, h, ↓reduceIte, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_exp_neg_mul_lt (T₀ ω) hrs]
  rw [resetStepMeasure_def, integral_prod _ hf_int]; simp_rw [hinner, integral_const_mul]
  rw [integral_div (r + s) _,
    integral_sub (integrable_const 1) (integrable_exp_neg_mul_coe P₀ hT hrs.le)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← uncondFPTLaplace_apply, ← uncondSurvivalLT_eq P₀ hT hrs]

private lemma integral_resetStep_succ [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀)
    {A : Set Ω₀} (hA : MeasurableSet A) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ p : Ω₀ × ℝ≥0,
        (if T₀ p.1 ≤ p.2 then A.indicator (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) p.1 else 0)
        ∂(resetStepMeasure P₀ r)) =
      ∫ ω in A, Real.exp (-(r + s) * (T₀ ω : ℝ)) ∂P₀ := by
  classical
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hr
  have : IsProbabilityMeasure (resetStepMeasure P₀ r) := isProbabilityMeasure_resetStepMeasure P₀ hr
  let f : Ω₀ × ℝ≥0 → ℝ :=
    fun p ↦ if T₀ p.1 ≤ p.2 then A.indicator (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) p.1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le (hT.comp measurable_fst) measurable_snd)
      (((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
        (NNReal.continuous_coe.measurable.comp hT)).indicator hA |>.comp measurable_fst)
      measurable_const
  have hf_int : Integrable f (resetStepMeasure P₀ r) := by
    refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [f]; split_ifs
    · by_cases hp : p.1 ∈ A
      · rw [indicator_of_mem hp, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (T₀ p.1).coe_nonneg
      · simp [hp]
    · simp
  have hinner : ∀ ω : Ω₀,
      (∫ τ : ℝ≥0, f (ω, τ) ∂(TauCeti.Probability.nnrealExpMeasure r)) =
        A.indicator (fun ω ↦ Real.exp (-(r + s) * (T₀ ω : ℝ))) ω := by
    intro ω; by_cases hω : ω ∈ A
    · have h_ind : (fun τ : ℝ≥0 ↦ f (ω, τ)) =
          (Ici (T₀ ω)).indicator (fun _ ↦ Real.exp (-s * (T₀ ω : ℝ))) := by
        ext τ; by_cases hτ : T₀ ω ≤ τ <;> simp [f, hω, hτ]
      rw [h_ind, integral_indicator_const _ measurableSet_Ici, smul_eq_mul,
        measureReal_Ici_nnrealExpMeasure hr (T₀ ω), indicator_of_mem hω, ← Real.exp_add]
      congr 1; ring
    · have h0 : (fun τ : ℝ≥0 ↦ f (ω, τ)) = fun _ ↦ 0 := by ext τ; simp [f, hω]
      rw [h0, integral_zero, indicator_of_notMem hω]
  rw [resetStepMeasure_def, integral_prod _ hf_int]; simp_rw [hinner]; exact integral_indicator hA

/-- Under `resetSpaceMeasure P₀ r` with `r > 0`, almost every trajectory exits in finitely many
resetting cycles (`resetCycleCount T₀ ω < ⊤`). -/
theorem ae_resetCycleCount_lt_top [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂(resetSpaceMeasure P₀ r), resetCycleCount T₀ ω < ⊤ := by
  have : IsProbabilityMeasure (resetStepMeasure P₀ r) := isProbabilityMeasure_resetStepMeasure P₀ hr
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  let pFail : ℝ := 1 - uncondFPTLaplace P₀ T₀ r
  have hpFail_lt : pFail < 1 := sub_lt_self 1 (uncondFPTLaplace_pos_of_pos P₀ hT hr)
  have hstep_meas : MeasurableSet {p : Ω₀ × ℝ≥0 | p.2 < T₀ p.1} :=
    measurableSet_lt measurable_snd (hT.comp measurable_fst)
  have hstep_prob : (resetStepMeasure P₀ r) {p : Ω₀ × ℝ≥0 | p.2 < T₀ p.1} =
      ENNReal.ofReal pFail := by
    have hint := integral_resetStep_fail P₀ hT hr le_rfl
    have h_ind : (fun p : Ω₀ × ℝ≥0 ↦ if p.2 < T₀ p.1 then Real.exp (-0 * (p.2 : ℝ)) else 0) =
        {p : Ω₀ × ℝ≥0 | p.2 < T₀ p.1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : p.2 < T₀ p.1 <;> simp [hp]
    rw [h_ind, integral_indicator_const _ hstep_meas, smul_eq_mul, mul_one, add_zero] at hint
    have hpFail_eq : pFail = (resetStepMeasure P₀ r).real {p : Ω₀ × ℝ≥0 | p.2 < T₀ p.1} := by
      dsimp only [pFail]; rw [uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT hr,
        sub_sub_cancel, ← hint]
    rw [hpFail_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let F : ℕ → Set (ℕ → Ω₀ × ℝ≥0) := fun n ↦ {ω | ∀ k < n, (ω k).2 < T₀ (ω k).1}
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦ by
    rw [show F n = ⋂ k ∈ Finset.range n, {ω : ℕ → Ω₀ × ℝ≥0 | (ω k).2 < T₀ (ω k).1} from
      by ext ω; simp [F]]
    exact Finset.measurableSet_biInter (Finset.range n) fun k _ ↦
      measurableSet_lt (measurable_snd.comp (measurable_pi_apply k))
        (hT.comp (measurable_fst.comp (measurable_pi_apply k)))
  have hF_val : ∀ n : ℕ, (resetSpaceMeasure P₀ r) (F n) = (ENNReal.ofReal pFail) ^ n := by
    intro n; induction n with
    | zero => simp [show F 0 = univ by ext ω; simp [F]]
    | succ n ih =>
      let shift : (ℕ → Ω₀ × ℝ≥0) → (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) :=
        fun ω ↦ (ω 0, fun k ↦ ω (k + 1))
      have hshift_meas : Measurable shift :=
        (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))
      have hpre : F (n + 1) = shift ⁻¹' ({p : Ω₀ × ℝ≥0 | p.2 < T₀ p.1} ×ˢ F n) := by
        ext ω; simp only [F, mem_ofPred_eq, mem_preimage, mem_prod, shift]
        refine ⟨fun h ↦ ⟨h 0 (Nat.succ_pos n), fun k hk ↦ h (k + 1) (by lia)⟩,
          fun ⟨h0, htail⟩ k hk ↦ ?_⟩
        cases k with | zero => exact h0 | succ m => exact htail m (by lia)
      rw [hpre, ← Measure.map_apply hshift_meas (hstep_meas.prod (hF_meas n)),
        map_head_tail_resetSpace P₀ hr, Measure.prod_prod, hstep_prob, ih, pow_succ']
  have hlim := tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet)
    (fun _ _ hmn ω hω k hk ↦ hω k (lt_of_lt_of_le hk hmn))
    ⟨0, measure_ne_top (resetSpaceMeasure P₀ r) (F 0)⟩
  simp_rw [Function.comp_def, hF_val] at hlim
  have htop_null : (resetSpaceMeasure P₀ r) {ω | resetCycleCount T₀ ω = ⊤} = 0 := by
    rw [show {ω : ℕ → Ω₀ × ℝ≥0 | resetCycleCount T₀ ω = ⊤} = ⋂ n : ℕ, F n from by
      ext ω; simp only [mem_ofPred_eq, resetCycleCount_eq_top_iff, mem_iInter, F]
      exact ⟨fun h n k _ ↦ h k, fun h n ↦ h (n + 1) n (Nat.lt_succ_self n)⟩]
    exact tendsto_nhds_unique hlim
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hpFail_lt))
  rw [ae_iff, show {ω : ℕ → Ω₀ × ℝ≥0 | ¬resetCycleCount T₀ ω < ⊤} =
      {ω : ℕ → Ω₀ × ℝ≥0 | resetCycleCount T₀ ω = ⊤} by ext ω; simp [not_lt, top_le_iff]]
  exact htop_null

private lemma integral_cycle_term [MeasurableSpace Ω₀] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {O₀ : Ω₀ → ι} (hO : Measurable O₀)
    (σ : ι) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (n : ℕ) :
    (∫ ω in {ω : ℕ → Ω₀ × ℝ≥0 | resetCycleCount T₀ ω = (n : ℕ∞) ∧ O₀ (ω n).1 = σ},
        Real.exp (-s * (resetExitTime T₀ ω : ℝ)) ∂(resetSpaceMeasure P₀ r)) =
      (r * uncondSurvivalLT P₀ T₀ (r + s)) ^ n * currentLaplace P₀ T₀ O₀ σ (r + s) := by
  classical
  have : IsProbabilityMeasure (resetStepMeasure P₀ r) := isProbabilityMeasure_resetStepMeasure P₀ hr
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  let fFail : Ω₀ × ℝ≥0 → ℝ := fun p ↦ if p.2 < T₀ p.1 then Real.exp (-s * (p.2 : ℝ)) else 0
  let fSucc : Ω₀ × ℝ≥0 → ℝ := fun p ↦
    if T₀ p.1 ≤ p.2 then ({ω | O₀ ω = σ}.indicator (fun ω ↦ Real.exp (-s * (T₀ ω : ℝ))) p.1) else 0
  have hfFail_meas : Measurable fFail :=
    Measurable.ite (measurableSet_lt measurable_snd (hT.comp measurable_fst))
      ((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
        (NNReal.continuous_coe.measurable.comp measurable_snd)) measurable_const
  have hfSucc_meas : Measurable fSucc :=
    Measurable.ite (measurableSet_le (hT.comp measurable_fst) measurable_snd)
      (((Continuous.measurable (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x))).comp
        (NNReal.continuous_coe.measurable.comp hT)).indicator (hO (MeasurableSet.singleton σ))
        |>.comp measurable_fst) measurable_const
  have hprod_eq : ∀ k : ℕ,
      (∫ ω : ℕ → Ω₀ × ℝ≥0, (∏ j ∈ Finset.range k, fFail (ω j)) * fSucc (ω k)
          ∂(resetSpaceMeasure P₀ r)) =
        (r * uncondSurvivalLT P₀ T₀ (r + s)) ^ k * currentLaplace P₀ T₀ O₀ σ (r + s) := by
    intro k; induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
      rw [← integral_map (measurable_pi_apply 0).aemeasurable hfSucc_meas.aestronglyMeasurable,
        map_eval_zero_resetSpace P₀ hr]
      simpa [fSucc, currentLaplace_apply, Set.preimage] using
        integral_resetStep_succ P₀ hT (hO (MeasurableSet.singleton σ)) hr hs
    | succ k ih =>
      let shift : (ℕ → Ω₀ × ℝ≥0) → (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0) :=
        fun ω ↦ (ω 0, fun j ↦ ω (j + 1))
      have hshift_meas : Measurable shift :=
        (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply (j + 1))
      let gTail : (ℕ → Ω₀ × ℝ≥0) → ℝ :=
        fun ω' ↦ (∏ j ∈ Finset.range k, fFail (ω' j)) * fSucc (ω' k)
      have hgTail_meas : Measurable gTail :=
        (Finset.measurable_prod _ fun j _ ↦ hfFail_meas.comp (measurable_pi_apply j)).mul
          (hfSucc_meas.comp (measurable_pi_apply k))
      have hsplit : (fun ω : ℕ → Ω₀ × ℝ≥0 ↦
            (∏ j ∈ Finset.range (k + 1), fFail (ω j)) * fSucc (ω (k + 1))) =
          fun ω ↦ fFail (shift ω).1 * gTail (shift ω).2 := by
        ext ω; dsimp [shift, gTail]; rw [Finset.prod_range_succ', mul_assoc]; ring
      have hint_map : (∫ ω : ℕ → Ω₀ × ℝ≥0, fFail (shift ω).1 * gTail (shift ω).2
            ∂(resetSpaceMeasure P₀ r)) =
          ∫ q : (Ω₀ × ℝ≥0) × (ℕ → Ω₀ × ℝ≥0), fFail q.1 * gTail q.2
            ∂((resetSpaceMeasure P₀ r).map shift) :=
        (integral_map hshift_meas.aemeasurable ((hfFail_meas.comp measurable_fst).mul
          (hgTail_meas.comp measurable_snd)).aestronglyMeasurable).symm
      rw [hsplit, hint_map, map_head_tail_resetSpace P₀ hr, integral_prod_mul,
        integral_resetStep_fail P₀ hT hr hs, ih, pow_succ']; ring
  have hE_meas : MeasurableSet
      {ω : ℕ → Ω₀ × ℝ≥0 | resetCycleCount T₀ ω = (n : ℕ∞) ∧ O₀ (ω n).1 = σ} :=
    (measurable_resetCycleCount hT (MeasurableSet.singleton (n : ℕ∞))).inter
      ((hO.comp (measurable_fst.comp (measurable_pi_apply n))) (MeasurableSet.singleton σ))
  have h_ind :
      {ω : ℕ → Ω₀ × ℝ≥0 | resetCycleCount T₀ ω = (n : ℕ∞) ∧ O₀ (ω n).1 = σ}.indicator
          (fun ω ↦ Real.exp (-s * (resetExitTime T₀ ω : ℝ))) =
        fun ω ↦ (∏ j ∈ Finset.range n, fFail (ω j)) * fSucc (ω n) := by
    ext ω; by_cases hmem : resetCycleCount T₀ ω = (n : ℕ∞) ∧ O₀ (ω n).1 = σ
    · rw [indicator_of_mem hmem, resetExitTime_of_eq_natCast hmem.1]
      have hcond := (resetCycleCount_eq_natCast_iff T₀ ω n).mp hmem.1
      have hprod1 : (∏ j ∈ Finset.range n, fFail (ω j)) =
          Real.exp (-s * ((∑ j ∈ Finset.range n, (ω j).2 : ℝ≥0) : ℝ)) := by
        rw [Finset.prod_congr rfl fun j hj ↦ show fFail (ω j) = Real.exp (-s * ((ω j).2 : ℝ)) from
          by simp only [fFail, hcond.1 j (Finset.mem_range.mp hj), ↓reduceIte], ← Real.exp_sum]
        congr 1; push_cast; rw [← Finset.mul_sum]
      rw [hprod1, show fSucc (ω n) = Real.exp (-s * (T₀ (ω n).1 : ℝ)) from
        by simp [fSucc, hmem.2, hcond.2], ← Real.exp_add]
      congr 1; push_cast; ring
    · rw [indicator_of_notMem hmem]
      by_cases hc : resetCycleCount T₀ ω = (n : ℕ∞)
      · simp [fSucc, show O₀ (ω n).1 ≠ σ from fun h ↦ hmem ⟨hc, h⟩]
      · rw [resetCycleCount_eq_natCast_iff] at hc; push Not at hc
        by_cases hlt : ∀ j < n, (ω j).2 < T₀ (ω j).1
        · simp [fSucc, not_le.mpr (hc hlt)]
        · push Not at hlt; obtain ⟨j, hj, hle⟩ := hlt
          rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj)
            (by simp only [fFail, not_lt.mpr hle, ↓reduceIte]), zero_mul]
  rw [← integral_indicator hE_meas, h_ind]; exact hprod_eq n

/-- Eq. `(4)`: exact renewal formula for the Laplace-transformed
current `\widetilde{J}_r^\sigma(s) = \widetilde{J}_0^\sigma(r+s) / (1 - r \widetilde{Q}_0(r+s))`. -/
theorem currentLaplace_reset [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    currentLaplace (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ s =
      currentLaplace P₀ T₀ O₀ σ (r + s) / (1 - r * uncondSurvivalLT P₀ T₀ (r + s)) := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  let E : ℕ → Set (ℕ → Ω₀ × ℝ≥0) := fun n ↦ {ω | resetCycleCount T₀ ω = (n : ℕ∞) ∧ O₀ (ω n).1 = σ}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurable_resetCycleCount hT (MeasurableSet.singleton (n : ℕ∞))).inter
      ((hO.comp (measurable_fst.comp (measurable_pi_apply n))) (MeasurableSet.singleton σ))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m n hmn ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω hm hn
    exact hmn (Nat.cast_inj.mp (hm.1.symm.trans hn.1))
  have h_ae_set : {ω : ℕ → Ω₀ × ℝ≥0 | resetExitOutcome T₀ O₀ ω = σ} =ᵐ[resetSpaceMeasure P₀ r]
      (⋃ n : ℕ, E n : Set (ℕ → Ω₀ × ℝ≥0)) := by
    filter_upwards [ae_resetCycleCount_lt_top P₀ hT hr] with ω hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    simp only [mem_iUnion, E]
    exact ⟨fun hσ ↦ ⟨n, hn.symm, by rwa [← resetExitOutcome_of_eq_natCast O₀ hn.symm]⟩,
      fun ⟨m, hm, hσ⟩ ↦ by rwa [resetExitOutcome_of_eq_natCast O₀ hm]⟩
  have hint_union : IntegrableOn (fun ω ↦ Real.exp (-s * (resetExitTime T₀ ω : ℝ))) (⋃ n : ℕ, E n)
      (resetSpaceMeasure P₀ r) :=
    (integrable_exp_neg_mul_coe (resetSpaceMeasure P₀ r)
      (measurable_resetExitTime hT) hs).integrableOn
  rw [currentLaplace_apply, setIntegral_congr_set h_ae_set,
    integral_iUnion hE_meas hE_disj hint_union]
  dsimp only [E]; simp_rw [integral_cycle_term P₀ hT hO σ hr hs]
  rw [tsum_mul_right,
    tsum_geometric_of_lt_one (mul_nonneg hr.le (uncondSurvivalLT_nonneg P₀ T₀ (r + s)))
      (mul_uncondSurvivalLT_lt_one P₀ hT hr hs), inv_mul_eq_div]

/-- Exact renewal formula for the unconditional first-passage Laplace transform
`\widetilde{T}_r(s) = \widetilde{T}_0(r+s) / (1 - r \widetilde{Q}_0(r+s))`. -/
theorem uncondFPTLaplace_reset [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    uncondFPTLaplace (resetSpaceMeasure P₀ r) (resetExitTime T₀) s =
      uncondFPTLaplace P₀ T₀ (r + s) / (1 - r * uncondSurvivalLT P₀ T₀ (r + s)) := by
  simpa [currentLaplace_apply, uncondFPTLaplace_apply] using
    currentLaplace_reset P₀ hT (O₀ := fun _ : Ω₀ ↦ ()) measurable_const () hr hs

/-- Splitting probability
`\epsilon_r^\sigma = \widetilde{J}_0^\sigma(r) / (1 - r \widetilde{Q}_0(r))`. -/
theorem exitProb_reset [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r : ℝ} (hr : 0 < r) :
    exitProb (resetSpaceMeasure P₀ r) (resetExitOutcome T₀ O₀) σ =
      currentLaplace P₀ T₀ O₀ σ r / (1 - r * uncondSurvivalLT P₀ T₀ r) := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  simpa using currentLaplace_reset P₀ hT hO σ hr (s := 0) le_rfl

/-- Eq. `(9)`:
`\epsilon_r^\sigma = \epsilon_0^\sigma \widetilde{T}_0^\sigma(r) / \widetilde{T}_0(r)`. -/
theorem exitProb_reset_eq [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r : ℝ} (hr : 0 < r) :
    exitProb (resetSpaceMeasure P₀ r) (resetExitOutcome T₀ O₀) σ =
      exitProb P₀ O₀ σ * condFPTLaplace P₀ T₀ O₀ σ r / uncondFPTLaplace P₀ T₀ r := by
  rw [exitProb_reset P₀ hT hO σ hr,
    currentLaplace_eq_exitProb_mul_condFPTLaplace P₀ hT O₀ σ hr.le,
    uncondFPTLaplace_eq_one_sub_mul_uncondSurvivalLT P₀ hT hr]

/-- Conditional first-passage time Laplace transform `\widetilde{T}_r^\sigma(s)` under resetting. -/
theorem condFPTLaplace_reset [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ≥0} (hT : Measurable T₀) [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {O₀ : Ω₀ → ι} (hO : Measurable O₀) (σ : ι) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    condFPTLaplace (resetSpaceMeasure P₀ r) (resetExitTime T₀) (resetExitOutcome T₀ O₀) σ s =
      condFPTLaplace P₀ T₀ O₀ σ (r + s) * uncondFPTLaplace P₀ T₀ r /
        (condFPTLaplace P₀ T₀ O₀ σ r * (1 - r * uncondSurvivalLT P₀ T₀ (r + s))) := by
  have : IsProbabilityMeasure (resetSpaceMeasure P₀ r) :=
    isProbabilityMeasure_resetSpaceMeasure P₀ hr
  by_cases hε : exitProb P₀ O₀ σ = 0
  · have hJ0 : currentLaplace P₀ T₀ O₀ σ (r + s) = 0 := by
      have hle := currentLaplace_le_exitProb P₀ T₀ O₀ σ (add_pos_of_pos_of_nonneg hr hs).le
      linarith [currentLaplace_nonneg P₀ T₀ O₀ σ (r + s)]
    have hJr : currentLaplace (resetSpaceMeasure P₀ r) (resetExitTime T₀)
        (resetExitOutcome T₀ O₀) σ s = 0 := by
      rw [currentLaplace_reset P₀ hT hO σ hr hs, hJ0, zero_div]
    rw [condFPTLaplace_apply, hJr, zero_div, condFPTLaplace_apply, hJ0, zero_div, zero_mul,
      zero_div]
  · have hε_pos : 0 < exitProb P₀ O₀ σ := lt_of_le_of_ne (exitProb_nonneg P₀ O₀ σ) (Ne.symm hε)
    have hTr_pos : 0 < condFPTLaplace P₀ T₀ O₀ σ r := by
      rw [condFPTLaplace_apply]
      exact div_pos (currentLaplace_pos_of_exitProb_pos P₀ hT σ hε_pos hr.le) hε_pos
    have hT0_pos : 0 < uncondFPTLaplace P₀ T₀ r := uncondFPTLaplace_pos_of_pos P₀ hT hr
    rw [condFPTLaplace_apply, currentLaplace_reset P₀ hT hO σ hr hs,
      exitProb_reset_eq P₀ hT hO σ hr,
      currentLaplace_eq_exitProb_mul_condFPTLaplace P₀ hT O₀ σ (add_pos_of_pos_of_nonneg hr hs).le]
    field_simp [hε, hTr_pos.ne', hT0_pos.ne', (one_sub_mul_uncondSurvivalLT_pos P₀ hT hr hs).ne']


end ResettingSpace

end Papers.arxiv_2502_09127
