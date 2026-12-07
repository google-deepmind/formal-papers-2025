module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.TwoSidedExit
public import PaperLib.Probability.Renewal.CramerLundberg
public import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Renewal.IntegratedTail.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Stochastic Ruin Time, Deficit Cumulative Distribution, and Defective Tail

This module defines the classical strict ruin time `classicalRuinTime`, the defective cumulative
distribution `deficitCdf`, and the defective tail `deficitTail` of the deficit at ruin in Section
3.2 (lines 345–353) of Lazaros Kanellopoulos, *"Some continuity estimates for ruin
probability and other ruin-related quantities"* (`arXiv:2511.12218v1`), and proves measurability,
boundary values at `y = 0`, and vanishing as `y → +∞`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».classicalRuinTime`, `Papers.«arxiv-2511.12218».deficitCdf`,
  `Papers.«arxiv-2511.12218».deficitTail`.
* `Papers.«arxiv-2511.12218».ae_classicalRuinTime_eq_arrival`,
  `Papers.«arxiv-2511.12218».deficitTail_eq_probReal`,
  `Papers.«arxiv-2511.12218».deficitTail_zero`,
  `Papers.«arxiv-2511.12218».deficitTail_bounds`,
  `Papers.«arxiv-2511.12218».tendsto_deficitCdf_atTop`,
  `Papers.«arxiv-2511.12218».tendsto_deficitTail_atTop`.

## Source correspondence

* Section 3.2 (lines 345–353): `classicalRuinTime`, `deficitCdf`,
  `deficitTail`, `deficitTail_zero`, `deficitTail_bounds`, `tendsto_deficitTail_atTop`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 1: Stochastic Ruin Time, Deficit CDF, and Defective Tail -/

/-- Classical strict ruin time `T(ω) = inf {t ≥ 0 | U(t, ω) < 0} ∈ [0, ∞]` of the Cramér–Lundberg
risk reserve process with initial surplus `u`, premium rate `c`, counting process `N`, and claim
sequence `X`. -/
def classicalRuinTime {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  firstDownCrossing (fun t ↦ riskReserve u c N X t ω) 0

/-- Function-level unfolding of `classicalRuinTime`. -/
theorem classicalRuinTime_def {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    classicalRuinTime u c N X =
      fun ω ↦ firstDownCrossing (fun t ↦ riskReserve u c N X t ω) 0 := (rfl)

/-- Pointwise evaluation of `classicalRuinTime`. -/
@[simp, grind =]
theorem classicalRuinTime_apply {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    classicalRuinTime u c N X ω =
      firstDownCrossing (fun t ↦ riskReserve u c N X t ω) 0 := (rfl)

/-- Pointwise equivalence between finiteness of `classicalRuinTime` and membership in
`ProbabilityTheory.strictRuinEvent`. -/
theorem mem_strictRuinEvent_iff_classicalRuinTime_lt_top {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {X : ℕ → Ω → ℝ} {ω : Ω} :
    classicalRuinTime u c N X ω < ⊤ ↔ ω ∈ strictRuinEvent u c N X := by
  rw [classicalRuinTime_apply, firstDownCrossing_apply, firstUpCrossing_apply, sInf_lt_iff,
    mem_strictRuinEvent_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, _⟩
    have hr' : -0 < -riskReserve u c N X (r : ℝ) ω := hr
    exact ⟨(r : ℝ), r.2, neg_lt_neg_iff.mp hr'⟩
  · rintro ⟨t, ht, hlt⟩
    let r : ℝ≥0 := ⟨t, ht⟩
    have hr : -0 < -riskReserve u c N X (r : ℝ) ω := neg_lt_neg_iff.mpr hlt
    exact ⟨(r : ℝ≥0∞), ⟨r, hr, rfl⟩, ENNReal.coe_lt_top⟩

/-- The finite-ruin-time event `{ω | classicalRuinTime u c N X ω < ⊤}` coincides identically with
`ProbabilityTheory.strictRuinEvent u c N X`. -/
theorem classicalRuinTime_lt_top_iff {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    {ω | classicalRuinTime u c N X ω < ⊤} = strictRuinEvent u c N X :=
  Set.ext fun _ ↦ mem_strictRuinEvent_iff_classicalRuinTime_lt_top

/-- Alias of `classicalRuinTime_lt_top_iff` in `setOf` normal form. -/
theorem setOf_classicalRuinTime_lt_top {Ω : Type*} (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    {ω | classicalRuinTime u c N X ω < ⊤} = strictRuinEvent u c N X :=
  classicalRuinTime_lt_top_iff u c N X

/-- Defective cumulative distribution function `G(u, y) = P(T < ∞, |U(T)| ≤ y)` of the deficit at
ruin starting from initial surplus `u` at deficit threshold `y`. -/
def deficitCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ) (N : ℝ → Ω → ℕ)
    (X : ℕ → Ω → ℝ) : ℝ :=
  P.real {ω | classicalRuinTime u c N X ω < ⊤ ∧
    |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y}

/-- Function-level unfolding of `deficitCdf`. -/
theorem deficitCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    deficitCdf P u y c N X =
      P.real {ω | classicalRuinTime u c N X ω < ⊤ ∧
        |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y} := (rfl)

/-- Pointwise evaluation of `deficitCdf`. -/
@[simp, grind =]
theorem deficitCdf_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    deficitCdf P u y c N X =
      P.real {ω | classicalRuinTime u c N X ω < ⊤ ∧
        |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y} := (rfl)

/-- Defective tail `\overline{G}(u, y) = \psi(u) - G(u, y)` of the deficit at ruin starting from
initial surplus `u` at deficit threshold `y`. -/
def deficitTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ) (N : ℝ → Ω → ℕ)
    (X : ℕ → Ω → ℝ) : ℝ :=
  strictRuinProb P u c N X - deficitCdf P u y c N X

/-- Function-level unfolding of `deficitTail`. -/
theorem deficitTail_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    deficitTail P u y c N X = strictRuinProb P u c N X - deficitCdf P u y c N X := (rfl)

/-- Pointwise evaluation of `deficitTail`. -/
@[simp, grind =]
theorem deficitTail_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u y c : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    deficitTail P u y c N X = strictRuinProb P u c N X - deficitCdf P u y c N X := (rfl)

private lemma pathwise_classicalRuinTime_eq_arrival {Ω : Type*} {u c : ℝ} {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {ω : Ω}
    (h0 : T_arr 0 ω = 0) (h_strict : StrictMono (fun k ↦ T_arr k ω))
    (h_unb : Tendsto (fun k ↦ T_arr k ω) atTop atTop)
    (hN : ∀ s, N s ω = sSup {k : ℕ | T_arr k ω ≤ s})
    (hR : ∀ n : ℕ, riskReserve u c N X (T_arr n ω) ω =
      u - ruinStepWalk c (fun k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)) n)
    (hc : 0 ≤ c) (h_ruin : classicalRuinTime u c N X ω < ⊤) :
    ∃ n : ℕ,
      (∀ k < n, ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) k ≤ u) ∧
      u < ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) n ∧
      classicalRuinTime u c N X ω = ENNReal.ofReal (T_arr n ω) ∧
      riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω =
        u - ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) n := by
  classical
  let Φω : ℕ → ℝ × ℝ := fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)
  have hbdd_all : ∀ s : ℝ, BddAbove {k : ℕ | T_arr k ω ≤ s} := fun s ↦ by
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp h_unb (s + 1)).exists_forall_of_atTop
    exact ⟨K, fun k (hk : T_arr k ω ≤ s) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩
  obtain ⟨t₀, ht₀, hlt₀⟩ :=
    mem_strictRuinEvent_iff.mp (mem_strictRuinEvent_iff_classicalRuinTime_lt_top.mp h_ruin)
  obtain ⟨n₀, _, hle₀⟩ :=
    exists_arrival_le_riskReserve (u := u) (U := X) hN h0 hc ht₀ (Or.inl (hbdd_all t₀))
  have hex : ∃ n : ℕ, u < ruinStepWalk c Φω n := ⟨n₀, by linarith [hR n₀]⟩
  let n_star : ℕ := Nat.find hex
  have hn_gt : u < ruinStepWalk c Φω n_star := Nat.find_spec hex
  have hn_min : ∀ k < n_star, ruinStepWalk c Φω k ≤ u :=
    fun k hk ↦ not_lt.mp (Nat.find_min hex hk)
  have hTn_nn : 0 ≤ T_arr n_star ω := h0 ▸ h_strict.monotone (Nat.zero_le n_star)
  have h_time : classicalRuinTime u c N X ω = ENNReal.ofReal (T_arr n_star ω) := by
    rw [classicalRuinTime_apply, firstDownCrossing_apply, firstUpCrossing_apply]
    apply le_antisymm
    · rw [ENNReal.ofReal_eq_coe_nnreal hTn_nn]
      have h_neg : -0 < -riskReserve u c N X (T_arr n_star ω) ω :=
        neg_lt_neg_iff.mpr (by linarith [hR n_star])
      exact sInf_le ⟨⟨T_arr n_star ω, hTn_nn⟩, h_neg, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl⟩
      have hr' : -0 < -riskReserve u c N X (r : ℝ) ω := hr
      have hr_lt : riskReserve u c N X (r : ℝ) ω < 0 := neg_lt_neg_iff.mp hr'
      have hTn_le : T_arr n_star ω ≤ (r : ℝ) := by
        by_contra! hr_lt_T
        obtain ⟨m, hm_le, hm_res⟩ :=
          exists_arrival_le_riskReserve (u := u) (U := X) hN h0 hc r.2 (Or.inl (hbdd_all r))
        have hm_lt : m < n_star := h_strict.lt_iff_lt.mp (hm_le.trans_lt hr_lt_T)
        have h_nonneg_res : 0 ≤ riskReserve u c N X (T_arr m ω) ω := by
          rw [hR m]; exact sub_nonneg.mpr (hn_min m hm_lt)
        exact not_lt_of_ge h_nonneg_res (hm_res.trans_lt hr_lt)
      exact (ENNReal.ofReal_le_ofReal hTn_le).trans_eq ENNReal.ofReal_coe_nnreal
  exact ⟨n_star, hn_min, hn_gt, h_time, by
    rw [h_time, ENNReal.toReal_ofReal hTn_nn, hR n_star]⟩

/-- Almost-sure arrival-epoch identification of `classicalRuinTime` and of the surplus at ruin
under exponential inter-arrival increments: on a full-measure event, whenever ruin occurs, the ruin
time equals the first arrival epoch `T_arr n` where `ruinStepWalk c (ΔT, X) n > u`, and the surplus
at ruin equals `u - ruinStepWalk c (ΔT, X) n < 0`. -/
theorem ae_classicalRuinTime_eq_arrival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u c : ℝ) (hlam : 0 < lam) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, classicalRuinTime u c N X ω < ⊤ →
      ∃ n : ℕ,
        (∀ k < n, ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) k ≤ u) ∧
        u < ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) n ∧
        classicalRuinTime u c N X ω = ENNReal.ofReal (T_arr n ω) ∧
        riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω =
          u - ruinStepWalk c (fun j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) n := by
  filter_upwards [ae_arrival_ruinStepWalk_eq (U := X) u c hlam h0 hΔ_indep hΔ_law hN] with ω
    ⟨h_strict, h_unb, hR⟩ h_ruin
  exact pathwise_classicalRuinTime_eq_arrival (h0 ω) h_strict h_unb (fun s ↦ hN s ω) hR hc h_ruin

/-- Canonical step-space event that strict ruin occurs at or before deficit `y`. -/
def stepDeficitCdfSet (c u y : ℝ) : Set (ℕ → ℝ × ℝ) :=
  {z | ∃ n : ℕ, (∀ k < n, ruinStepWalk c z k ≤ u) ∧
    u < ruinStepWalk c z n ∧ ruinStepWalk c z n - u ≤ y}

/-- Canonical step-space event that strict ruin occurs with deficit strictly exceeding `y`. -/
def stepDeficitTailSet (c u y : ℝ) : Set (ℕ → ℝ × ℝ) :=
  {z | ∃ n : ℕ, (∀ k < n, ruinStepWalk c z k ≤ u) ∧
    u < ruinStepWalk c z n ∧ y < ruinStepWalk c z n - u}

/-- Membership characterization of `stepDeficitTailSet`. -/
@[simp]
theorem mem_stepDeficitTailSet_iff (c u y : ℝ) (z : ℕ → ℝ × ℝ) :
    z ∈ stepDeficitTailSet c u y ↔
      ∃ n : ℕ, (∀ k < n, ruinStepWalk c z k ≤ u) ∧
        u < ruinStepWalk c z n ∧ y < ruinStepWalk c z n - u := Iff.rfl

/-- Canonical step-measure defective tail of the deficit at ruin. -/
@[expose] def stepDeficitTail (lam : ℝ) (μX : Measure ℝ) (c y u : ℝ) : ℝ :=
  (ruinStepMeasure lam μX).real (stepDeficitTailSet c u y)

/-- Function-level unfolding of `stepDeficitTail`. -/
theorem stepDeficitTail_def (lam : ℝ) (μX : Measure ℝ) (c y : ℝ) :
    stepDeficitTail lam μX c y =
      fun u ↦ (ruinStepMeasure lam μX).real (stepDeficitTailSet c u y) := rfl

/-- Pointwise evaluation of `stepDeficitTail`. -/
@[simp]
theorem stepDeficitTail_apply (lam : ℝ) (μX : Measure ℝ) (c y u : ℝ) :
    stepDeficitTail lam μX c y u =
      (ruinStepMeasure lam μX).real (stepDeficitTailSet c u y) := rfl

/-- Measurability of the `n`-th step-walk coordinate on `(ℕ → ℝ × ℝ)`. -/
theorem measurable_ruinStepWalk_fun (c : ℝ) (n : ℕ) :
    Measurable fun z : ℕ → ℝ × ℝ ↦ ruinStepWalk c z n := by
  rw [ruinStepWalk_def]
  fun_prop

private lemma measurableSet_stepDeficitCdfSet (c u y : ℝ) :
    MeasurableSet (stepDeficitCdfSet c u y) := by
  have h_eq : stepDeficitCdfSet c u y = ⋃ n : ℕ,
      (⋂ k ∈ Finset.range n, {z | ruinStepWalk c z k ≤ u}) ∩
        {z | u < ruinStepWalk c z n} ∩ {z | ruinStepWalk c z n - u ≤ y} := by
    ext z
    simp [stepDeficitCdfSet, and_assoc]
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine ((Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_le (measurable_ruinStepWalk_fun c k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_ruinStepWalk_fun c n))).inter
    (measurableSet_le ((measurable_ruinStepWalk_fun c n).sub measurable_const) measurable_const)

/-- Measurability of `stepDeficitTailSet c u y`. -/
theorem measurableSet_stepDeficitTailSet (c u y : ℝ) :
    MeasurableSet (stepDeficitTailSet c u y) := by
  have h_eq : stepDeficitTailSet c u y = ⋃ n : ℕ,
      (⋂ k ∈ Finset.range n, {z | ruinStepWalk c z k ≤ u}) ∩
        {z | u < ruinStepWalk c z n} ∩ {z | y < ruinStepWalk c z n - u} := by
    ext z
    simp [stepDeficitTailSet, and_assoc]
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  refine ((Finset.measurableSet_biInter _ fun k _ ↦
    measurableSet_le (measurable_ruinStepWalk_fun c k) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_ruinStepWalk_fun c n))).inter
    (measurableSet_lt measurable_const ((measurable_ruinStepWalk_fun c n).sub measurable_const))

private lemma disjoint_stepDeficitCdfSet_stepDeficitTailSet (c u y : ℝ) :
    Disjoint (stepDeficitCdfSet c u y) (stepDeficitTailSet c u y) := by
  rw [Set.disjoint_left]
  rintro z ⟨n₁, hmin₁, hgt₁, hle₁⟩ ⟨n₂, hmin₂, hgt₂, hlt₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · linarith [hmin₂ n₁ hlt]
  · linarith
  · linarith [hmin₁ n₂ hgt]

/-- Partition of the complementary survival set into deficit-at-most-`y` and deficit-above-`y`. -/
theorem union_stepDeficitCdfSet_stepDeficitTailSet (c u y : ℝ) :
    stepDeficitCdfSet c u y ∪ stepDeficitTailSet c u y = (ruinStepSurvSet c u)ᶜ := by
  classical
  ext z
  simp only [mem_union, stepDeficitCdfSet, stepDeficitTailSet, mem_ofPred_eq, mem_compl_iff,
    mem_ruinStepSurvSet_iff, not_forall, not_le]
  constructor
  · rintro (⟨n, _, hgt, _⟩ | ⟨n, _, hgt, _⟩) <;> exact ⟨n, hgt⟩
  · intro hex
    let n := Nat.find hex
    have hn_gt : u < ruinStepWalk c z n := Nat.find_spec hex
    have hn_min : ∀ k < n, ruinStepWalk c z k ≤ u := fun k hk ↦ not_lt.mp (Nat.find_min hex hk)
    rcases le_or_gt (ruinStepWalk c z n - u) y with hle | hgt
    · exact Or.inl ⟨n, hn_min, hn_gt, hle⟩
    · exact Or.inr ⟨n, hn_min, hn_gt, hgt⟩

private lemma ae_deficitCdfEvent_eq_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hc : 0 ≤ c) :
    {ω | classicalRuinTime u c N X ω < ⊤ ∧
      |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y} =ᵐ[P]
      (fun ω j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) ⁻¹' stepDeficitCdfSet c u y := by
  filter_upwards [ae_arrival_ruinStepWalk_eq (U := X) u c hlam h0 hΔ_indep hΔ_law hN] with ω
    ⟨h_strict, h_unb, hR⟩
  simp only [mem_ofPred_eq, mem_preimage, stepDeficitCdfSet]
  constructor
  · rintro ⟨h_ruin, habs⟩
    obtain ⟨n, hmin, hgt, _, hres⟩ :=
      pathwise_classicalRuinTime_eq_arrival (h0 ω) h_strict h_unb (fun s ↦ hN s ω) hR hc h_ruin
    rw [hres, abs_of_neg (by linarith)] at habs
    exact ⟨n, hmin, hgt, by linarith⟩
  · rintro ⟨n, hmin, hgt, hle⟩
    have h_ruin : classicalRuinTime u c N X ω < ⊤ :=
      mem_strictRuinEvent_iff_classicalRuinTime_lt_top.mpr <| mem_strictRuinEvent_iff.mpr
        ⟨T_arr n ω, h0 ω ▸ h_strict.monotone (Nat.zero_le n), by linarith [hR n]⟩
    obtain ⟨m, hmin_m, hgt_m, _, hres_m⟩ :=
      pathwise_classicalRuinTime_eq_arrival (h0 ω) h_strict h_unb (fun s ↦ hN s ω) hR hc h_ruin
    have hmn : m = n := by
      rcases lt_trichotomy m n with hlt | rfl | hgt'
      · linarith [hmin m hlt]
      · rfl
      · linarith [hmin_m n hgt']
    subst hmn
    refine ⟨h_ruin, ?_⟩
    rw [hres_m, abs_of_neg (by linarith)]
    linarith

private lemma ae_deficitTailEvent_eq_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hc : 0 ≤ c) :
    {ω | classicalRuinTime u c N X ω < ⊤ ∧
      y < |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω|} =ᵐ[P]
      (fun ω j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)) ⁻¹' stepDeficitTailSet c u y := by
  filter_upwards [ae_arrival_ruinStepWalk_eq (U := X) u c hlam h0 hΔ_indep hΔ_law hN] with ω
    ⟨h_strict, h_unb, hR⟩
  simp only [mem_ofPred_eq, mem_preimage, stepDeficitTailSet]
  constructor
  · rintro ⟨h_ruin, habs⟩
    obtain ⟨n, hmin, hgt, _, hres⟩ :=
      pathwise_classicalRuinTime_eq_arrival (h0 ω) h_strict h_unb (fun s ↦ hN s ω) hR hc h_ruin
    rw [hres, abs_of_neg (by linarith)] at habs
    exact ⟨n, hmin, hgt, by linarith⟩
  · rintro ⟨n, hmin, hgt, hlt⟩
    have h_ruin : classicalRuinTime u c N X ω < ⊤ :=
      mem_strictRuinEvent_iff_classicalRuinTime_lt_top.mpr <| mem_strictRuinEvent_iff.mpr
        ⟨T_arr n ω, h0 ω ▸ h_strict.monotone (Nat.zero_le n), by linarith [hR n]⟩
    obtain ⟨m, hmin_m, hgt_m, _, hres_m⟩ :=
      pathwise_classicalRuinTime_eq_arrival (h0 ω) h_strict h_unb (fun s ↦ hN s ω) hR hc h_ruin
    have hmn : m = n := by
      rcases lt_trichotomy m n with hlt' | rfl | hgt'
      · linarith [hmin m hlt']
      · rfl
      · linarith [hmin_m n hgt']
    subst hmn
    refine ⟨h_ruin, ?_⟩
    rw [hres_m, abs_of_neg (by linarith)]
    linarith

/-- Null-measurability of the deficit-at-ruin cumulative event `{T < ∞ ∧ |U(T)| ≤ y}` and of the
complementary deficit-tail event `{T < ∞ ∧ |U(T)| > y}` under exponential inter-arrival
increments. -/
theorem nullMeasurableSet_deficitCdfEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hc : 0 ≤ c) :
    NullMeasurableSet
        {ω | classicalRuinTime u c N X ω < ⊤ ∧
          |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y} P ∧
      NullMeasurableSet
        {ω | classicalRuinTime u c N X ω < ⊤ ∧
          y < |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω|} P := by
  have hΦ : Measurable fun ω j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω) :=
    measurable_pi_iff.mpr fun j ↦ ((hT_meas (j + 1)).sub (hT_meas j)).prodMk (hX_meas j)
  exact ⟨((measurableSet_stepDeficitCdfSet c u y).preimage hΦ).nullMeasurableSet.congr
      (ae_deficitCdfEvent_eq_preimage u y c hlam h0 hΔ_indep hΔ_law hN hc).symm,
    ((measurableSet_stepDeficitTailSet c u y).preimage hΦ).nullMeasurableSet.congr
      (ae_deficitTailEvent_eq_preimage u y c hlam h0 hΔ_indep hΔ_law hN hc).symm⟩

/-- Identification of `deficitTail P u y c N X` with the canonical step-measure tail
`stepDeficitTail lam μX c y u`. -/
theorem deficitTail_eq_stepDeficitTail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    {X : ℕ → Ω → ℝ} {lam : ℝ} {μX : Measure ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (hc : 0 ≤ c) :
    deficitTail P u y c N X = stepDeficitTail lam μX c y u := by
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure (ruinStepMeasure lam μX) :=
    isProbabilityMeasure_ruinStepMeasure hlam μX
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hX_meas hX_indep hX_law h_indep
  have h_psi := one_sub_strictRuinProb_eq_ruinStepSurv u hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hX_indep hX_law h_indep hc
  have h_cdf : deficitCdf P u y c N X =
      (ruinStepMeasure lam μX).real (stepDeficitCdfSet c u y) := by
    rw [deficitCdf_apply,
      measureReal_congr (ae_deficitCdfEvent_eq_preimage u y c hlam h0 hΔ_indep hΔ_law hN hc),
      measureReal_def, ← Measure.map_apply hΦ_meas (measurableSet_stepDeficitCdfSet c u y),
      hΦ_map, ← measureReal_def]
  have h_part : (ruinStepMeasure lam μX).real (stepDeficitCdfSet c u y) +
      stepDeficitTail lam μX c y u = 1 - ruinStepSurv lam μX c u := by
    rw [stepDeficitTail, ← measureReal_union
      (disjoint_stepDeficitCdfSet_stepDeficitTailSet c u y)
      (measurableSet_stepDeficitTailSet c u y),
      union_stepDeficitCdfSet_stepDeficitTailSet c u y,
      probReal_compl_eq_one_sub (measurableSet_ruinStepSurvSet c u), ruinStepSurv_apply]
  rw [deficitTail_apply, h_cdf]
  linarith

/-- Direct probability representation of the defective deficit tail:
`\overline{G}(u, y) = P(T < ∞, |U(T)| > y)`. -/
theorem deficitTail_eq_probReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hc : 0 ≤ c) :
    deficitTail P u y c N X = P.real {ω | classicalRuinTime u c N X ω < ⊤ ∧
      y < |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω|} := by
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω j ↦ (T_arr (j + 1) ω - T_arr j ω, X j ω)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun j ↦ ((hT_meas (j + 1)).sub (hT_meas j)).prodMk (hX_meas j)
  have h_ruin_ae : strictRuinEvent u c N X =ᵐ[P] Φ ⁻¹' (ruinStepSurvSet c u)ᶜ := by
    filter_upwards [ae_arrival_ruinStepWalk_eq (U := X) u c hlam h0 hΔ_indep hΔ_law hN] with ω
      ⟨h_strict, h_unb, hR⟩
    simp only [mem_strictRuinEvent_iff, mem_preimage, mem_compl_iff, mem_ruinStepSurvSet_iff,
      not_forall, not_le]
    refine ⟨fun ⟨t, ht, hlt⟩ ↦ ?_, fun ⟨n, hn⟩ ↦
      ⟨T_arr n ω, h0 ω ▸ h_strict.monotone (Nat.zero_le n), by linarith [hR n]⟩⟩
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp h_unb (t + 1)).exists_forall_of_atTop
    obtain ⟨n, _, hle⟩ := exists_arrival_le_riskReserve (fun s ↦ hN s ω) (h0 ω) hc ht
      (Or.inl ⟨K, fun k (hk : T_arr k ω ≤ t) ↦ by by_contra! hgt; linarith [hK k hgt.le]⟩)
    exact ⟨n, by linarith [hR n]⟩
  rw [deficitTail_apply, strictRuinProb_apply, deficitCdf_apply,
    measureReal_congr h_ruin_ae,
    measureReal_congr (ae_deficitCdfEvent_eq_preimage u y c hlam h0 hΔ_indep hΔ_law hN hc),
    measureReal_congr (ae_deficitTailEvent_eq_preimage u y c hlam h0 hΔ_indep hΔ_law hN hc),
    ← union_stepDeficitCdfSet_stepDeficitTailSet c u y, preimage_union,
    measureReal_union
      ((disjoint_stepDeficitCdfSet_stepDeficitTailSet c u y).preimage Φ)
      ((measurableSet_stepDeficitTailSet c u y).preimage hΦ_meas)]
  ring

/-- At zero deficit threshold `y = 0`, the deficit CDF vanishes and the defective deficit tail
coincides with the ultimate ruin probability `strictRuinProb P u c N X`. -/
theorem deficitTail_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u c : ℝ) (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hc : 0 ≤ c) :
    deficitTail P u 0 c N X = strictRuinProb P u c N X := by
  have h_prob := deficitTail_eq_probReal (X := X) u 0 c hlam hT_meas h0 hΔ_indep hΔ_law hN
    hX_meas hc
  have h_ae : {ω | classicalRuinTime u c N X ω < ⊤ ∧
      0 < |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω|} =ᵐ[P]
      strictRuinEvent u c N X := by
    filter_upwards [ae_classicalRuinTime_eq_arrival (X := X) u c hlam h0 hΔ_indep hΔ_law hN hc]
      with ω h_arr
    rw [← mem_strictRuinEvent_iff_classicalRuinTime_lt_top]
    exact ⟨fun h ↦ h.1, fun h_ruin ↦ ⟨h_ruin, by
      obtain ⟨_, _, hgt, _, hres⟩ := h_arr h_ruin
      rw [hres, abs_of_neg (by linarith)]
      linarith⟩⟩
  rw [h_prob, measureReal_congr h_ae, strictRuinProb_apply]

/-- Two-sided probability bounds `0 ≤ deficitTail P u y c N X ≤ strictRuinProb P u c N X`. -/
theorem deficitTail_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {lam : ℝ}
    (u y c : ℝ) (hlam : 0 < lam) (hT_meas : ∀ k, Measurable (T_arr k))
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hc : 0 ≤ c) :
    0 ≤ deficitTail P u y c N X ∧ deficitTail P u y c N X ≤ strictRuinProb P u c N X := by
  refine ⟨?_, ?_⟩
  · rw [deficitTail_eq_probReal u y c hlam hT_meas h0 hΔ_indep hΔ_law hN hX_meas hc]
    exact measureReal_nonneg
  · rw [deficitTail_apply]
    linarith [show 0 ≤ deficitCdf P u y c N X from measureReal_nonneg]

/-- As the deficit threshold `y` tends to `+∞`, the defective deficit CDF `G(u, y)` converges to
the ultimate ruin probability `\psi(u) = strictRuinProb P u c N X`. -/
theorem tendsto_deficitCdf_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    Tendsto (fun y ↦ deficitCdf P u y c N X) atTop (𝓝 (strictRuinProb P u c N X)) := by
  have hmono : Monotone (fun y : ℝ ↦ deficitCdf P u y c N X) := fun y₁ y₂ hy ↦
    measureReal_mono fun ω hω ↦
      have hω' : classicalRuinTime u c N X ω < ⊤ ∧
          |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y₁ := hω
      ⟨hω'.1, hω'.2.trans hy⟩
  let E_nat : ℕ → Set Ω := fun m ↦
    {ω | classicalRuinTime u c N X ω < ⊤ ∧
      |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ (m : ℝ)}
  have h_iUnion : (⋃ m : ℕ, E_nat m) = strictRuinEvent u c N X := by
    ext ω
    simp only [E_nat, mem_iUnion, mem_ofPred_eq, ← mem_strictRuinEvent_iff_classicalRuinTime_lt_top]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦
      ⟨⌈|riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω|⌉₊, h, Nat.le_ceil _⟩⟩
  have h_seq : Tendsto (fun m : ℕ ↦ deficitCdf P u (m : ℝ) c N X) atTop
      (𝓝 (strictRuinProb P u c N X)) := by
    rw [strictRuinProb_apply, ← h_iUnion, measureReal_def]
    have h_mono_set : Monotone E_nat := fun a b hab ω hω ↦
      have hω' : classicalRuinTime u c N X ω < ⊤ ∧
          |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ (a : ℝ) := hω
      ⟨hω'.1, hω'.2.trans (Nat.cast_le.mpr hab)⟩
    exact ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop (μ := P) h_mono_set)).congr fun m ↦ by
        simp [deficitCdf_apply, E_nat, measureReal_def]
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun b hb ↦ Eventually.of_forall fun y ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (h_seq.eventually (Ioi_mem_nhds hl)).exists
    filter_upwards [eventually_ge_atTop (m : ℝ)] with y hy
    exact lt_of_lt_of_le hm (hmono hy)
  · rw [deficitCdf_apply]
    rw [strictRuinProb_apply] at hb
    exact (measureReal_mono fun ω hω ↦
      have hω' : classicalRuinTime u c N X ω < ⊤ ∧
          |riskReserve u c N X (classicalRuinTime u c N X ω).toReal ω| ≤ y := hω
      mem_strictRuinEvent_iff_classicalRuinTime_lt_top.mp hω'.1).trans_lt hb

/-- As the deficit threshold `y` tends to `+∞`, the defective deficit tail `\overline{G}(u, y)`
converges to `0`. -/
theorem tendsto_deficitTail_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (u c : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) :
    Tendsto (fun y ↦ deficitTail P u y c N X) atTop (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := strictRuinProb P u c N X)).sub
    (tendsto_deficitCdf_atTop P u c N X)
  simpa only [sub_self, deficitTail_apply] using hsub


end Papers.arxiv_2511_12218
