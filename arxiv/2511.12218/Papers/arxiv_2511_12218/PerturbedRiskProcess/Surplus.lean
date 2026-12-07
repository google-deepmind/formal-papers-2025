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

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.LevyProcess.TwoSidedExit
public import PaperLib.Probability.Renewal.CramerLundberg

import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.FunctionalLimit.MarginalConvergence
import PaperLib.Probability.FunctionalLimit.WalkTightness
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Classical Risk Process Perturbed by Diffusion: Surplus Paths and Ruin Decomposition

This module formalizes the diffusion-perturbed collective risk surplus process, strict ruin time,
oscillation and claim ruin probabilities, zero-reserve oscillation ruin, maximal-aggregate-loss
characterization, infinite-reserve decay, and distributional invariance in Section 4 (eq. 22)
of Lazaros Kanellopoulos, *Some continuity estimates for ruin probability and other ruin-related
quantities* (`arXiv:2511.12218v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.12218».perturbedSurplus`, `Papers.«arxiv-2511.12218».perturbedRuinTime`,
  `Papers.«arxiv-2511.12218».perturbedRuinProb`, `Papers.«arxiv-2511.12218».oscillationRuinProb`,
  `Papers.«arxiv-2511.12218».claimRuinProb`, `Papers.«arxiv-2511.12218».perturbedMaxAggregateLoss`:
  diffusion-perturbed surplus process, strict ruin time, total/oscillation/claim ruin
  probabilities, and maximal aggregate loss.
- `Papers.«arxiv-2511.12218».isCadlag_perturbedSurplus`,
  `Papers.«arxiv-2511.12218».perturbedSurplus_ruinTime_le_zero`,
  `Papers.«arxiv-2511.12218».oscillationRuinProb_zero`,
  `Papers.«arxiv-2511.12218».claimRuinProb_zero`,
  `Papers.«arxiv-2511.12218».perturbedRuinProb_zero`,
  `Papers.«arxiv-2511.12218».perturbedRuinProb_eq_add`,
  `Papers.«arxiv-2511.12218».perturbedRuinProb_eq_prob_maxAggregateLoss`,
  `Papers.«arxiv-2511.12218».tendsto_perturbedRuinProb_atTop`,
  `Papers.«arxiv-2511.12218».perturbedRuin_invariance`:
  pathwise càdlàg regularity, zero-reserve identities, disjoint decomposition into oscillation and
  claim ruin, maximal-aggregate-loss tail identity, decay at infinity, and law invariance.

## Source correspondence

- Section 4, eq. (22) (lines 610–624): `perturbedSurplus`, `perturbedRuinTime`,
  `perturbedRuinProb`, `oscillationRuinProb`, `claimRuinProb`, `perturbedMaxAggregateLoss`,
  `perturbedRuinProb_eq_add`, `oscillationRuinProb_zero`, `claimRuinProb_zero`,
  `perturbedRuinProb_zero`, `perturbedRuinProb_eq_prob_maxAggregateLoss` (note that for
  `0 < σ`, `claimRuinProb_zero` proves `\psi_s(0) = 0`; see `README.md` for details).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 1: Diffusion-Perturbed Surplus Process, Ruin Events, and Maximal Aggregate Loss -/

section PerturbedSurplusDefs

/-- Diffusion-perturbed classical risk surplus `u + c * t - ∑_{i < N(t)} X_i + σ * B(t)`. -/
@[expose] def perturbedSurplus {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  u + c * t - (∑ i ∈ Finset.range (N t ω), X i ω) + σ * B t.toNNReal ω

theorem perturbedSurplus_def {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) : perturbedSurplus u c σ N X B = fun t ω ↦
      u + c * t - (∑ i ∈ Finset.range (N t ω), X i ω) + σ * B t.toNNReal ω := rfl

@[simp, grind =] theorem perturbedSurplus_apply {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : perturbedSurplus u c σ N X B t ω =
      u + c * t - (∑ i ∈ Finset.range (N t ω), X i ω) + σ * B t.toNNReal ω := rfl

/-- Time of strict ruin `inf {t ≥ 0 | perturbedSurplus u c σ N X B t ω < 0}` in `ℝ≥0∞`. -/
@[expose] def perturbedRuinTime {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  firstDownCrossing (fun t ↦ perturbedSurplus u c σ N X B t ω) 0

theorem perturbedRuinTime_def {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) : perturbedRuinTime u c σ N X B =
      fun ω ↦ firstDownCrossing (fun t ↦ perturbedSurplus u c σ N X B t ω) 0 := rfl

@[simp, grind =] theorem perturbedRuinTime_apply {Ω : Type*} (u c σ : ℝ) (N : ℝ → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : perturbedRuinTime u c σ N X B ω =
      firstDownCrossing (fun t ↦ perturbedSurplus u c σ N X B t ω) 0 := rfl

/-- Total ultimate ruin probability `P(τ_u < ∞)` for the diffusion-perturbed risk model. -/
@[expose] def perturbedRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ :=
  P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤}

theorem perturbedRuinProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    perturbedRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤} := rfl

@[simp, grind =] theorem perturbedRuinProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    perturbedRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤} := rfl

/-- Probability of ruin caused by oscillation `P(τ_u < ∞ ∧ U(τ_u) = 0)`. -/
@[expose] def oscillationRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ :=
  P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
    perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0}

theorem oscillationRuinProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    oscillationRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0} := rfl

@[simp, grind =] theorem oscillationRuinProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    oscillationRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0} := rfl

/-- Probability of ruin caused by a claim `P(τ_u < ∞ ∧ U(τ_u) < 0)`. -/
@[expose] def claimRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ :=
  P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
    perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0}

theorem claimRuinProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    claimRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0} := rfl

@[simp, grind =] theorem claimRuinProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    claimRuinProb P u c σ N X B = P.real {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0} := rfl

/-- Maximal aggregate loss `sup_{t ≥ 0} (∑_{i < N(t)} X_i - c * t - σ * B(t))`. -/
@[expose] def perturbedMaxAggregateLoss {Ω : Type*} (c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω) '' Ici 0)

theorem perturbedMaxAggregateLoss_def {Ω : Type*} (c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) : perturbedMaxAggregateLoss c σ N X B = fun ω ↦ sSup ((fun t : ℝ ↦
      (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω) '' Ici 0) := rfl

@[simp, grind =] theorem perturbedMaxAggregateLoss_apply {Ω : Type*} (c σ : ℝ) (N : ℝ → Ω → ℕ)
    (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : perturbedMaxAggregateLoss c σ N X B ω =
      sSup ((fun t : ℝ ↦
        (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω) '' Ici 0) := rfl

/-- Nonnegativity of `perturbedRuinProb`. -/
theorem perturbedRuinProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    0 ≤ perturbedRuinProb P u c σ N X B := measureReal_nonneg

/-- Upper bound `perturbedRuinProb ≤ 1` under a probability measure. -/
theorem perturbedRuinProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    perturbedRuinProb P u c σ N X B ≤ 1 := measureReal_le_one

/-- `perturbedRuinProb` is antitone in the initial surplus `u`. -/
theorem antitone_perturbedRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    Antitone (fun u ↦ perturbedRuinProb P u c σ N X B) := fun _ _ hu ↦
  measureReal_mono fun _ hω ↦ lt_of_le_of_lt
    (firstDownCrossing_mono_path (fun t _ ↦ by simp only [perturbedSurplus_apply]; linarith) 0) hω

/-- Nonnegativity of `oscillationRuinProb`. -/
theorem oscillationRuinProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    0 ≤ oscillationRuinProb P u c σ N X B := measureReal_nonneg

/-- `oscillationRuinProb` does not exceed `perturbedRuinProb`. -/
theorem oscillationRuinProb_le_perturbedRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    oscillationRuinProb P u c σ N X B ≤ perturbedRuinProb P u c σ N X B :=
  measureReal_mono fun _ h ↦ h.1

/-- Nonnegativity of `claimRuinProb`. -/
theorem claimRuinProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u c σ : ℝ)
    (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    0 ≤ claimRuinProb P u c σ N X B := measureReal_nonneg

/-- `claimRuinProb` does not exceed `perturbedRuinProb`. -/
theorem claimRuinProb_le_perturbedRuinProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (u c σ : ℝ) (N : ℝ → Ω → ℕ) (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) :
    claimRuinProb P u c σ N X B ≤ perturbedRuinProb P u c σ N X B :=
  measureReal_mono fun _ h ↦ h.1

end PerturbedSurplusDefs

section WienerAndDriftedLevy

/-- Existence of the standard Wiener measure on `C(unitInterval, ℝ)` via Donsker's invariance
principle on an i.i.d. standard Gaussian sequence. -/
theorem exists_isWienerMeasure_one :
    ∃ W : Measure C(unitInterval, ℝ), IsWienerMeasure 1 W := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmp0 : MeasurePreserving (X 0) P₀ (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0
  have hindep : iIndepFun X P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P₀ P₀ :=
    (gaussianReal 0 1).identDistrib_eval_infinitePi k 0
  have hL2 : MemLp (X 0) 2 P₀ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp0
  have hmean : P₀[X 0] = 0 := by
    have hmap : ∫ x, x ∂P₀.map (X 0) = ∫ ω, X 0 ω ∂P₀ :=
      integral_map (measurable_pi_apply 0).aemeasurable measurable_id'.aestronglyMeasurable
    rw [← hmap, hmp0.map_eq, integral_id_gaussianReal]
  have hvar : Var[X 0; P₀] = (1 : ℝ≥0) := by
    simpa only [id_eq, variance_id_gaussianReal] using
      hmp0.variance_fun_comp (f := id) measurable_id'.aemeasurable
  have haem (n : ℕ) : AEMeasurable (donskerWalk n X) P₀ :=
    aemeasurable_donskerWalk fun j ↦ (hident j).aemeasurable_fst
  let Ps : ℕ → ProbabilityMeasure C(unitInterval, ℝ) := fun n ↦ ⟨P₀.map (donskerWalk n X),
    ⟨by rw [Measure.map_apply_of_aemeasurable (haem n) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩⟩
  have hTight : IsTightMeasureSet {(μ : Measure C(unitInterval, ℝ)) | μ ∈ range Ps} := by
    refine (isTightMeasureSet_range_map_donskerWalk hindep hident hL2 hmean).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  obtain ⟨W, -, φ, hφ, hlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet hTight).isSeqCompact fun n ↦
      subset_closure (mem_range_self n)
  refine ⟨(W : Measure C(unitInterval, ℝ)), isWienerMeasure_iff.mpr fun J ↦ ?_⟩
  have hpush_W := ((ProbabilityMeasure.continuous_map_of_measurable
    (ContinuousMap.continuous_evalFinset J)
    (ContinuousMap.measurable_evalFinset J)).tendsto W).comp hlim
  have hpush_fdd :=
    (tendsto_map_evalFinset_donskerWalk_of_variance hindep hident hL2 hmean hvar J).comp
      hφ.tendsto_atTop
  have hseq : ((fun μ : ProbabilityMeasure C(unitInterval, ℝ) ↦
      μ.map (ContinuousMap.evalFinset J)) ∘ Ps ∘ φ) =
      fun k ↦ ⟨P₀.map (ContinuousMap.evalFinset J ∘ donskerWalk (φ k) X),
        ⟨by rw [Measure.map_apply_of_aemeasurable
              ((ContinuousMap.measurable_evalFinset J).aemeasurable.comp_aemeasurable
                (haem (φ k))) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩ := by
    ext1 k; refine ProbabilityMeasure.toMeasure_injective ?_
    exact AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset J).aemeasurable (haem (φ k))
  rw [hseq] at hpush_W
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hpush_W hpush_fdd)

/-- For any unit Wiener measure `W`, the glued Wiener process on `ℕ → C(unitInterval, ℝ)` is a
real càdlàg Lévy process under `Measure.infinitePi (fun _ : ℕ ↦ W)`. -/
theorem isLevyProcess_gluedWienerProcess {W : Measure C(unitInterval, ℝ)}
    (hW : IsWienerMeasure 1 W) :
    IsLevyProcess (Measure.infinitePi fun _ : ℕ ↦ W)
      (fun t w ↦ gluedWienerProcess t.toNNReal w) := by
  let _ : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let P_W : Measure (ℕ → C(unitInterval, ℝ)) := Measure.infinitePi fun _ : ℕ ↦ W
  have hpre : IsPreBrownianReal gluedWienerProcess P_W := hW.isPreBrownianReal_gluedWienerProcess
  refine ⟨⟨inferInstance, fun _ _ ↦ measurable_gluedWienerProcess _,
    ae_of_all _ fun w ↦ by simp [gluedWienerProcess_zero],
    by simpa [Real.toNNReal_coe] using hW.hasIndepIncrements_gluedWienerProcess,
    fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun w ↦ ((continuous_gluedWienerProcess w).comp
      (continuous_real_toNNReal.comp NNReal.continuous_coe)).isCadlag,
    fun w ↦ by simp [gluedWienerProcess_zero]⟩
  · have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
    have hsub : t.toNNReal - s.toNNReal = (t - s).toNNReal := by
      ext; simp [NNReal.coe_sub hle, Real.coe_toNNReal s hs, Real.coe_toNNReal t (hs.trans hst),
        Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)]
    have h1 := (hW.hasLaw_sub_gluedWienerProcess hle).map_eq
    have h2 := (hpre.hasLaw_eval (t - s).toNNReal).map_eq
    rw [hsub] at h1; simpa [Pi.sub_def] using h1.trans h2.symm
  · rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
    have h0 : Tendsto (fun s : ℝ ↦ |s - t| / ε ^ 2) (𝓝 t) (𝓝 (|t - t| / ε ^ 2)) :=
      (((continuous_id.sub continuous_const).abs).div_const (ε ^ 2)).tendsto t
    rw [sub_self, abs_zero, zero_div] at h0
    have hvar_lim : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (|s - t| / ε ^ 2)) (𝓝[Ici 0] t) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hvar_lim.eventually (Iic_mem_nhds hδ)] with
      s (hs : 0 ≤ s) hs_bd
    have hlaw := hpre.hasLaw_sub s.toNNReal t.toNNReal
    have hm_sub : Measurable (fun w ↦ gluedWienerProcess s.toNNReal w -
        gluedWienerProcess t.toNNReal w) :=
      (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)
    let f_sq : (ℕ → C(unitInterval, ℝ)) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal ((gluedWienerProcess s.toNNReal w - gluedWienerProcess t.toNNReal w) ^ 2)
    let A1 : Set (ℕ → C(unitInterval, ℝ)) :=
      {w | ε < ‖gluedWienerProcess s.toNNReal w - gluedWienerProcess t.toNNReal w‖}
    let A2 : Set (ℕ → C(unitInterval, ℝ)) := {w | ENNReal.ofReal (ε ^ 2) ≤ f_sq w}
    have hsub_set : A1 ⊆ A2 := fun w (hw : ε < ‖_‖) ↦ ENNReal.ofReal_le_ofReal (by
      rw [Real.norm_eq_abs] at hw; exact (sq_lt_sq.mpr (by rwa [abs_of_pos hε])).le)
    refine (measure_mono hsub_set).trans (le_trans ?_ hs_bd)
    have hint_w : Integrable (fun w ↦ (gluedWienerProcess s.toNNReal w -
        gluedWienerProcess t.toNNReal w) ^ 2) P_W :=
      hlaw.integrable_fun_comp ((memLp_two_iff_integrable_sq
        measurable_id'.aestronglyMeasurable).mp (memLp_id_gaussianReal 2))
    have hval : ∫ w, (gluedWienerProcess s.toNNReal w -
        gluedWienerProcess t.toNNReal w) ^ 2 ∂P_W = |s - t| := by
      have h1 := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
      have hv :=
        variance_fun_id_gaussianReal (μ := 0) (v := nndist (s.toNNReal : ℝ) (t.toNNReal : ℝ))
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
      simp only [Function.comp_apply, Pi.sub_apply] at h1
      simp only [sub_zero] at hv
      exact h1.trans (hv.trans (by
        rw [coe_nndist, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht, Real.dist_eq]))
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε), ← hval,
      ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact mul_meas_ge_le_lintegral₀ (f := f_sq)
      ((ENNReal.measurable_ofReal.comp ((continuous_pow 2).measurable.comp hm_sub)).aemeasurable) _

/-- Drifted glued Wiener motion `(t, w) ↦ d * t + σ * gluedWienerProcess t.toNNReal w` is a
spectrally negative Lévy process with Laplace exponent `u ↦ d * u + (σ ^ 2 / 2) * u ^ 2`. -/
theorem hasLaplaceExponent_drifted_gluedWienerProcess {W : Measure C(unitInterval, ℝ)}
    (hW : IsWienerMeasure 1 W) (d σ : ℝ) :
    HasLaplaceExponent (Measure.infinitePi fun _ : ℕ ↦ W)
      (fun t w ↦ d * t + σ * gluedWienerProcess t.toNNReal w)
      (fun u ↦ d * u + (σ ^ 2 / 2) * u ^ 2) := by
  let _ : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hL : IsLevyProcess (Measure.infinitePi fun _ : ℕ ↦ W)
      (fun t w ↦ σ * gluedWienerProcess t.toNNReal w + t * d) :=
    isLevyProcess_add_mul_const (isLevyProcess_smul (isLevyProcess_gluedWienerProcess hW) σ) d
  have heq_p : (fun t w ↦ σ * gluedWienerProcess t.toNNReal w + t * d) =
      fun t w ↦ d * t + σ * gluedWienerProcess t.toNNReal w := by ext t w; ring
  have hspec : ∀ w : ℕ → C(unitInterval, ℝ),
      IsSpectrallyNegativePath (fun t ↦ d * t + σ * gluedWienerProcess t.toNNReal w) := by
    intro w
    have hcont : Continuous (fun s : ℝ ↦ d * s + σ * gluedWienerProcess s.toNNReal w) :=
      (continuous_const.mul continuous_id).add
        (continuous_const.mul ((continuous_gluedWienerProcess w).comp continuous_real_toNNReal))
    exact isSpectrallyNegativePath_iff.mpr ⟨(hcont.comp NNReal.continuous_coe).isCadlag,
      fun _ ht ↦ le_of_eq (pathLeftLim_eq_of_continuousAt ht hcont.continuousAt).symm⟩
  refine ⟨⟨heq_p ▸ hL, hspec⟩, fun t ht u _ ↦ ?_⟩
  have hlaw := hW.isPreBrownianReal_gluedWienerProcess.hasLaw_eval t.toNNReal
  have heq : (fun w ↦ Real.exp (u * (d * t + σ * gluedWienerProcess t.toNNReal w))) =
      fun w ↦ Real.exp (u * d * t) * Real.exp ((u * σ) * gluedWienerProcess t.toNNReal w) := by
    ext w; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  refine ⟨(hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := 0)
      (v := t.toNNReal) (u * σ))).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf := hlaw.integral_comp (f := fun x : ℝ ↦ Real.exp ((u * σ) * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  simp only [Function.comp_apply] at hmgf
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := t.toNNReal)) (u * σ)
  rw [hmgf, show ∫ x, Real.exp ((u * σ) * x) ∂gaussianReal 0 t.toNNReal =
    Real.exp ((t.toNNReal : ℝ) * (u * σ) ^ 2 / 2) by simpa [mgf] using hm,
    Real.coe_toNNReal t ht, ← Real.exp_add]; congr 1; ring

private def unitWienerMeasure : Measure C(unitInterval, ℝ) := exists_isWienerMeasure_one.choose
private lemma isWienerMeasure_unitWienerMeasure : IsWienerMeasure 1 unitWienerMeasure :=
  exists_isWienerMeasure_one.choose_spec
private instance : IsProbabilityMeasure unitWienerMeasure :=
  isWienerMeasure_unitWienerMeasure.isProbabilityMeasure
private abbrev wienerSpace : Type := ℕ → C(unitInterval, ℝ)
private abbrev wienerProdMeasure : Measure wienerSpace :=
  Measure.infinitePi fun _ : ℕ ↦ unitWienerMeasure
private lemma isPreBrownianReal_glued : IsPreBrownianReal gluedWienerProcess wienerProdMeasure :=
  isWienerMeasure_unitWienerMeasure.isPreBrownianReal_gluedWienerProcess
private lemma isBrownianReal_glued : IsBrownianReal gluedWienerProcess wienerProdMeasure :=
  isWienerMeasure_unitWienerMeasure.isBrownianReal_gluedWienerProcess

private lemma map_ratPath_eq_of_isPreBrownianReal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ}
    {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hB' : IsPreBrownianReal B' P') :
    P.map (fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω) =
      P'.map (fun ω (q : ℚ) ↦ B' (q : ℝ).toNNReal ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := (hB'.hasLaw_eval 0).isProbabilityMeasure
  have hm : AEMeasurable (fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω) P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (q : ℝ).toNNReal
  have hm' : AEMeasurable (fun ω (q : ℚ) ↦ B' (q : ℝ).toNNReal ω) P' :=
    aemeasurable_pi_iff.mpr fun q ↦ hB'.aemeasurable (q : ℝ).toNNReal
  have : IsProbabilityMeasure (P.map (fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P'.map (fun ω (q : ℚ) ↦ B' (q : ℝ).toNNReal ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm' MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℚ ↦ ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) (by simp)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  classical
  let toNN : ℚ → ℝ≥0 := fun q ↦ (q : ℝ).toNNReal
  let castMap : (I.image toNN → ℝ) → (I → ℝ) :=
    fun f q ↦ f ⟨toNN q.1, Finset.mem_image_of_mem _ q.2⟩
  have hcast_meas : Measurable castMap := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [Measure.map_apply_of_aemeasurable hm hS.cylinder,
    Measure.map_apply_of_aemeasurable hm' hS.cylinder]
  change P ((fun ω ↦ (I.image toNN).restrict (B · ω)) ⁻¹' (castMap ⁻¹' S)) =
    P' ((fun ω ↦ (I.image toNN).restrict (B' · ω)) ⁻¹' (castMap ⁻¹' S))
  rw [← Measure.map_apply_of_aemeasurable (hB.hasLaw _).aemeasurable (hcast_meas hS),
    ← Measure.map_apply_of_aemeasurable (hB'.hasLaw _).aemeasurable (hcast_meas hS),
    (hB.hasLaw _).map_eq, (hB'.hasLaw _).map_eq]

private lemma ae_ratPath_of_glued {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {E : Set (ℚ → ℝ)} (hE : MeasurableSet E)
    (hG : ∀ᵐ w ∂wienerProdMeasure,
      (fun q : ℚ ↦ gluedWienerProcess (q : ℝ).toNNReal w) ∈ E) :
    ∀ᵐ ω ∂P, (fun q : ℚ ↦ B (q : ℝ).toNNReal ω) ∈ E := by
  have hB_ae : AEMeasurable (fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω) P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (q : ℝ).toNNReal
  have hG_ae : AEMeasurable (fun w (q : ℚ) ↦ gluedWienerProcess (q : ℝ).toNNReal w)
      wienerProdMeasure :=
    aemeasurable_pi_iff.mpr fun q ↦ (measurable_gluedWienerProcess (q : ℝ).toNNReal).aemeasurable
  rw [ae_iff]
  change P ((fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω) ⁻¹' Eᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hB_ae hE.compl,
    map_ratPath_eq_of_isPreBrownianReal hB.toIsPreBrownianReal isPreBrownianReal_glued,
    Measure.map_apply_of_aemeasurable hG_ae hE.compl]
  exact ae_iff.mp hG

end WienerAndDriftedLevy

section PathwiseAndSkeleton

private lemma sSup_Iic_nat (n : ℕ) : sSup {k : ℕ | k ≤ n} = n :=
  le_antisymm (csSup_le ⟨0, Nat.zero_le n⟩ fun _ (hk : _ ≤ n) ↦ hk)
    (le_csSup ⟨n, fun _ (hk : _ ≤ n) ↦ hk⟩ (mem_ofPred.mpr le_rfl))

private lemma count_eq_of_strictMono_unb {τ : ℕ → ℝ} (h0 : τ 0 = 0) (hstrict : StrictMono τ)
    (hunb : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, τ n ≤ t ∧ t < τ (n + 1) ∧
      ∀ s ∈ Ico (τ n) (τ (n + 1)), sSup {k : ℕ | τ k ≤ s} = n := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hunb (t + 1)).exists_forall_of_atTop
  have hbdd : BddAbove {k : ℕ | τ k ≤ t} :=
    ⟨M, fun k (hk : τ k ≤ t) ↦ by by_contra! hgt; linarith [hM k hgt.le]⟩
  let n := sSup {k : ℕ | τ k ≤ t}
  have hn_mem : τ n ≤ t := Nat.sSup_mem ⟨0, h0.le.trans ht⟩ hbdd
  have hn_lt : t < τ (n + 1) := by
    by_contra! hle; exact (Nat.lt_succ_self n).not_ge (le_csSup hbdd hle)
  refine ⟨n, hn_mem, hn_lt, fun s hs ↦ ?_⟩
  have hS : {k : ℕ | τ k ≤ s} = {k : ℕ | k ≤ n} := by
    ext k; simp only [mem_ofPred_eq]
    exact ⟨fun hks ↦ by
        by_contra! hnk; linarith [hstrict.monotone (Nat.succ_le_of_lt hnk), hs.2],
      fun hkn ↦ (hstrict.monotone hkn).trans hs.1⟩
  rw [hS, sSup_Iic_nat]

/-- Every sample path of `perturbedSurplus` with strictly increasing unbounded arrival epochs
starting at `0` and continuous Brownian path is càdlàg on `ℝ≥0`. -/
theorem isCadlag_perturbedSurplus {Ω : Type*} (u c σ : ℝ) {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    (X : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : T_arr 0 ω = 0)
    (hstrict : StrictMono (T_arr · ω)) (hunb : Tendsto (T_arr · ω) atTop atTop)
    (hN : ∀ t, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hB : Continuous (B · ω)) :
    IsCadlag (fun t : ℝ≥0 ↦ perturbedSurplus u c σ N X B (t : ℝ) ω) := by
  have hjump : IsCadlag (fun t : ℝ≥0 ↦ ∑ i ∈ Finset.range (N (t : ℝ) ω), X i ω) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨n, htn, htlt, hloc⟩ := count_eq_of_strictMono_unb h0 hstrict hunb t.2
      rw [ContinuousWithinAt, hN (t : ℝ), hloc (t : ℝ) ⟨htn, htlt⟩]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds
        htlt), self_mem_nhdsWithin] with s hs1 (hs2 : t < s)
      rw [hN (s : ℝ), hloc (s : ℝ) ⟨htn.trans (NNReal.coe_lt_coe.mpr hs2).le, hs1⟩]
    · rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | htpos
      · exact ⟨0, by simp [nhdsWithin]⟩
      · obtain ⟨n, htn, htlt, hloc⟩ :=
          count_eq_of_strictMono_unb h0 hstrict hunb (NNReal.coe_pos.mpr htpos).le
        rcases eq_or_lt_of_le htn with heq | hlt
        · have hn_pos : 0 < n := by
            by_contra! hn0; rw [Nat.le_zero.mp hn0, h0] at heq
            linarith [NNReal.coe_pos.mpr htpos]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          have htm : T_arr m ω < (t : ℝ) := heq ▸ hstrict (Nat.lt_succ_self m)
          refine ⟨∑ i ∈ Finset.range m, X i ω, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage NNReal.continuous_coe).mem_nhds
            htm), self_mem_nhdsWithin] with s hs1 (hs2 : s < t)
          have hst : (s : ℝ) < T_arr (m + 1) ω := heq.symm ▸ (NNReal.coe_lt_coe.mpr hs2)
          have hS : {k : ℕ | T_arr k ω ≤ (s : ℝ)} = {k : ℕ | k ≤ m} := by
            ext k; simp only [mem_ofPred_eq]
            exact ⟨fun hks ↦ by
                by_contra! hmk; linarith [hstrict.monotone (Nat.succ_le_of_lt hmk), hst],
              fun hkm ↦ (hstrict.monotone hkm).trans (le_of_lt hs1)⟩
          rw [hN (s : ℝ), hS, sSup_Iic_nat]
        · refine ⟨∑ i ∈ Finset.range n, X i ω, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage NNReal.continuous_coe).mem_nhds
            hlt), self_mem_nhdsWithin] with s hs1 (hs2 : s < t)
          rw [hN (s : ℝ), hloc (s : ℝ) ⟨le_of_lt hs1, (NNReal.coe_lt_coe.mpr hs2).trans htlt⟩]
  have hcont_lin : Continuous (fun t : ℝ≥0 ↦ u + c * (t : ℝ) + σ * B t ω) :=
    ((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul hB))
  have hdiff := hcont_lin.isCadlag.sub hjump
  have heq : ((fun t : ℝ≥0 ↦ u + c * (t : ℝ) + σ * B t ω) -
      fun t : ℝ≥0 ↦ ∑ i ∈ Finset.range (N (t : ℝ) ω), X i ω) =
      fun t : ℝ≥0 ↦ perturbedSurplus u c σ N X B (t : ℝ) ω := by
    ext t; simp only [Pi.sub_apply, perturbedSurplus_apply, Real.toNNReal_coe]; ring
  exact heq ▸ hdiff

/-- At any finite strict ruin time, a càdlàg diffusion-perturbed surplus path is nonpositive. -/
theorem perturbedSurplus_ruinTime_le_zero {Ω : Type*} (u c σ : ℝ) {N : ℝ → Ω → ℕ}
    {T_arr : ℕ → Ω → ℝ} (X : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : T_arr 0 ω = 0)
    (hstrict : StrictMono (T_arr · ω)) (hunb : Tendsto (T_arr · ω) atTop atTop)
    (hN : ∀ t, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hB : Continuous (B · ω))
    (hfin : perturbedRuinTime u c σ N X B ω < ⊤) :
    perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω ≤ 0 :=
  eval_firstDownCrossing_le_of_isCadlag (isCadlag_perturbedSurplus u c σ X h0 hstrict hunb hN hB)
    hfin.ne

private def stepArrival (z : ℕ → ℝ × ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (z j).1
private def stepCount (z : ℕ → ℝ × ℝ) (t : ℝ) : ℕ :=
  ⌊(⨅ n : ℕ, if t < stepArrival z (n + 1) then (n : ℝ≥0∞) else ⊤).toReal⌋₊

private lemma measurable_stepCount (t : ℝ) : Measurable fun z : ℕ → ℝ × ℝ ↦ stepCount z t := by
  classical
  exact Nat.measurable_floor.comp ((Measurable.iInf fun n ↦ Measurable.ite
    (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).fst)) measurable_const measurable_const).ennreal_toReal)

private lemma stepCount_eq_sSup {z : ℕ → ℝ × ℝ} (hstrict : StrictMono (stepArrival z))
    (hunb : Tendsto (stepArrival z) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    stepCount z t = sSup {k : ℕ | stepArrival z k ≤ t} := by
  classical
  obtain ⟨n, htn, htlt, hloc⟩ := count_eq_of_strictMono_unb (by simp [stepArrival]) hstrict hunb ht
  rw [hloc t ⟨htn, htlt⟩, stepCount]
  have hiInf : (⨅ m : ℕ, if t < stepArrival z (m + 1) then (m : ℝ≥0∞) else ⊤) = (n : ℝ≥0∞) := by
    refine le_antisymm ((iInf_le _ n).trans_eq (by simp [htlt])) (le_iInf fun m ↦ ?_)
    split_ifs with hm
    · exact Nat.cast_le.mpr (by
        by_contra! hmn; linarith [hstrict.monotone (Nat.succ_le_of_lt hmn), htn])
    · exact le_top
  rw [hiInf, ENNReal.toReal_natCast, Nat.floor_natCast]

private def skelSurplus (u c σ : ℝ) (p : (ℚ → ℝ) × (ℕ → ℝ × ℝ)) (q : ℚ) : ℝ :=
  u + c * max (q : ℝ) 0 - (∑ i ∈ Finset.range (stepCount p.2 (max (q : ℝ) 0)), (p.2 i).2) +
    σ * p.1 (max q 0)

private lemma measurable_skelSurplus (u c σ : ℝ) (q : ℚ) :
    Measurable (fun p : (ℚ → ℝ) × (ℕ → ℝ × ℝ) ↦ skelSurplus u c σ p q) := by
  let F : ℕ × (ℕ → ℝ × ℝ) → ℝ := fun r ↦ ∑ i ∈ Finset.range r.1, (r.2 i).2
  have hF : Measurable F := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun i _ ↦ (measurable_pi_apply i).snd
  exact (measurable_const.sub ((hF.comp ((measurable_stepCount (max (q : ℝ) 0)).prodMk
    measurable_id)).comp measurable_snd)).add
    (measurable_const.mul ((measurable_pi_apply (max q 0)).comp measurable_fst))

private def skelRuinTime (u c σ : ℝ) (p : (ℚ → ℝ) × (ℕ → ℝ × ℝ)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 ≤ q ∧ skelSurplus u c σ p q < 0 then ENNReal.ofReal (q : ℝ) else ⊤

private lemma measurable_skelRuinTime (u c σ : ℝ) : Measurable (skelRuinTime u c σ) := by
  classical
  exact Measurable.iInf fun q ↦ Measurable.ite
    ((MeasurableSet.const (0 ≤ q)).inter
      (measurableSet_lt (measurable_skelSurplus u c σ q) measurable_const))
    measurable_const measurable_const

private def ratRightApprox (r : ℝ) (k : ℕ) : ℚ :=
  ((⌊((k : ℝ) + 1) * max r 0⌋₊ + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ)

private lemma measurable_ratRightApprox (k : ℕ) : Measurable (fun r : ℝ ↦ ratRightApprox r k) :=
  (Measurable.of_discrete (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ))).comp
    (Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const)))

private lemma ratRightApprox_nonneg (r : ℝ) (k : ℕ) : 0 ≤ ratRightApprox r k := by
  dsimp [ratRightApprox]; positivity

private lemma ratRightApprox_bounds {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    r < (ratRightApprox r k : ℝ) ∧ (ratRightApprox r k : ℝ) ≤ r + ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : (ratRightApprox r k : ℝ) = ((⌊((k : ℝ) + 1) * r⌋₊ : ℝ) + 1) / ((k : ℝ) + 1) := by
    simp [ratRightApprox, max_eq_left hr]
  rw [hcast]
  refine ⟨(lt_div_iff₀ hk).mpr (by rw [mul_comm]; exact Nat.lt_floor_add_one _), ?_⟩
  calc ((⌊((k : ℝ) + 1) * r⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)
      = (⌊((k : ℝ) + 1) * r⌋₊ : ℝ) / ((k : ℝ) + 1) + ((k : ℝ) + 1)⁻¹ := by
          rw [add_div, one_div]
    _ ≤ (((k : ℝ) + 1) * r) / ((k : ℝ) + 1) + ((k : ℝ) + 1)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
    _ = r + ((k : ℝ) + 1)⁻¹ := by rw [mul_div_cancel_left₀ r hk.ne']

private def skelClaimRuinSet (u c σ : ℝ) : Set ((ℚ → ℝ) × (ℕ → ℝ × ℝ)) :=
  {p | skelRuinTime u c σ p < ⊤} ∩ ⋃ (m : ℕ) (K : ℕ), ⋂ (k : ℕ) (_ : K ≤ k),
    {p | skelSurplus u c σ p (ratRightApprox (skelRuinTime u c σ p).toReal k) ≤ -((m : ℝ) + 1)⁻¹}

private def skelOscRuinSet (u c σ : ℝ) : Set ((ℚ → ℝ) × (ℕ → ℝ × ℝ)) :=
  {p | skelRuinTime u c σ p < ⊤} \ skelClaimRuinSet u c σ

private lemma measurableSet_skelClaimRuinSet (u c σ : ℝ) :
    MeasurableSet (skelClaimRuinSet u c σ) := by
  refine (measurableSet_lt (measurable_skelRuinTime u c σ) measurable_const).inter
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_)
  let H : ℚ × ((ℚ → ℝ) × (ℕ → ℝ × ℝ)) → ℝ := fun r ↦ skelSurplus u c σ r.2 r.1
  have hH : Measurable H := measurable_from_prod_countable_right fun q ↦
    measurable_skelSurplus u c σ q
  exact measurableSet_le (hH.comp (((measurable_ratRightApprox k).comp
    (measurable_skelRuinTime u c σ).ennreal_toReal).prodMk measurable_id)) measurable_const

private lemma measurableSet_skelOscRuinSet (u c σ : ℝ) : MeasurableSet (skelOscRuinSet u c σ) :=
  (measurableSet_lt (measurable_skelRuinTime u c σ) measurable_const).diff
    (measurableSet_skelClaimRuinSet u c σ)

private def skelMaxLoss (c σ : ℝ) (p : (ℚ → ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
  sSup (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)

private lemma measurable_skelMaxLoss (c σ : ℝ) : Measurable (skelMaxLoss c σ) := by
  classical
  have hbdd_meas : MeasurableSet
      {p : (ℚ → ℝ) × (ℕ → ℝ × ℝ) | BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)} := by
    have heq : {p : (ℚ → ℝ) × (ℕ → ℝ × ℝ) |
        BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)} =
        ⋃ M : ℕ, ⋂ q : ℚ, {p | -skelSurplus 0 c σ p q ≤ (M : ℝ)} := by
      ext p; simp only [BddAbove, Set.Nonempty, mem_upperBounds, mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, mem_ofPred_eq, mem_iUnion, mem_iInter]
      exact ⟨fun ⟨b, hb⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge b; ⟨M, fun q ↦ (hb q).trans hM⟩,
        fun ⟨M, hM⟩ ↦ ⟨M, hM⟩⟩
    rw [heq]; exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun q ↦
      measurableSet_le (measurable_skelSurplus 0 c σ q).neg measurable_const
  refine measurable_of_Iic fun a ↦ ?_
  have heq : skelMaxLoss c σ ⁻¹' Iic a =
      (if 0 ≤ a then {p | BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)}ᶜ else ∅) ∪
      ({p | BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)} ∩
        ⋂ q : ℚ, {p | -skelSurplus 0 c σ p q ≤ a}) := by
    ext p; simp only [skelMaxLoss, mem_preimage, mem_Iic]
    by_cases hb : BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p q)
    · have hne : (range fun q : ℚ ↦ -skelSurplus 0 c σ p q).Nonempty := ⟨_, ⟨0, rfl⟩⟩
      simp only [hb, mem_union, mem_inter_iff, true_and, mem_iInter, mem_ofPred_eq,
        csSup_le_iff hb hne, forall_mem_range]
      have hnot : p ∉ (if 0 ≤ a then
          {p' | BddAbove (range fun q : ℚ ↦ -skelSurplus 0 c σ p' q)}ᶜ else ∅) := by
        split_ifs <;> simp [hb]
      simp [hnot]
    · rw [Real.sSup_of_not_bddAbove hb]; split_ifs with ha <;> simp [hb, ha]
  rw [heq]
  exact MeasurableSet.union (by split_ifs; exacts [hbdd_meas.compl, MeasurableSet.empty])
    (hbdd_meas.inter (MeasurableSet.iInter fun q ↦
      measurableSet_le (measurable_skelSurplus 0 c σ q).neg measurable_const))

private lemma skel_agrees_on_good {Ω : Type*} (u c σ : ℝ) {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ}
    (X : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : T_arr 0 ω = 0)
    (hpos : ∀ k, 0 < T_arr (k + 1) ω - T_arr k ω) (hunb : Tendsto (T_arr · ω) atTop atTop)
    (hN : ∀ t, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) (hB : Continuous (B · ω)) :
    let p : (ℚ → ℝ) × (ℕ → ℝ × ℝ) :=
      (fun q ↦ B (q : ℝ).toNNReal ω, fun k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω))
    (perturbedRuinTime u c σ N X B ω = skelRuinTime u c σ p) ∧
    (perturbedRuinTime u c σ N X B ω < ⊤ ∧
        perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0 ↔
      p ∈ skelClaimRuinSet u c σ) ∧
    (perturbedRuinTime u c σ N X B ω < ⊤ ∧
        perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0 ↔
      p ∈ skelOscRuinSet u c σ) ∧
    (perturbedMaxAggregateLoss c σ N X B ω = skelMaxLoss c σ p) := by
  intro p
  have hT_eq : ∀ k, stepArrival p.2 k = T_arr k ω := fun k ↦ by
    induction k with
    | zero => simp [stepArrival, h0]
    | succ k ih => simp only [stepArrival, Finset.sum_range_succ] at ih ⊢; rw [ih]; dsimp [p]; ring
  have hstrict : StrictMono (T_arr · ω) := strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (hpos k)
  have hstrict_p : StrictMono (stepArrival p.2) := by simpa [funext hT_eq] using hstrict
  have hunb_p : Tendsto (stepArrival p.2) atTop atTop := by simpa [funext hT_eq] using hunb
  have hsurp_q (u' : ℝ) (q : ℚ) :
      skelSurplus u' c σ p q = perturbedSurplus u' c σ N X B (max (q : ℝ) 0) ω := by
    have hcnt : stepCount p.2 (max (q : ℝ) 0) = N (max (q : ℝ) 0) ω := by
      rw [stepCount_eq_sSup hstrict_p hunb_p (le_max_right _ _), hN]; simp_rw [hT_eq]
    have hmax_nn : (max (q : ℝ) 0).toNNReal = ((max q 0 : ℚ) : ℝ).toNNReal := by
      rcases le_or_gt 0 q with hq0 | hq0
      · rw [max_eq_left hq0, max_eq_left (Rat.cast_nonneg.mpr hq0)]
      · rw [max_eq_right hq0.le, max_eq_right (Rat.cast_nonpos.mpr hq0.le), Rat.cast_zero]
    simp only [skelSurplus, perturbedSurplus_apply, hcnt, hmax_nn, p]
  have hsurp_q_nn (u' : ℝ) {q : ℚ} (hq : 0 ≤ q) :
      skelSurplus u' c σ p q = perturbedSurplus u' c σ N X B (q : ℝ) ω := by
    rw [hsurp_q, max_eq_left (Rat.cast_nonneg.mpr hq)]
  have hrc (u' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
      ContinuousWithinAt (fun s : ℝ ↦ perturbedSurplus u' c σ N X B s ω) (Ioi t) t := by
    let t₀ : ℝ≥0 := t.toNNReal
    have ht₀_coe : (t₀ : ℝ) = t := Real.coe_toNNReal t ht
    have hc0 := (isCadlag_perturbedSurplus u' c σ X h0 hstrict hunb hN hB).isRightContinuous t₀
    have hmap : Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioi t) ↦ by
          change t₀ < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, ht₀_coe, Real.coe_toNNReal s (ht.trans (le_of_lt hs))]; exact hs⟩
    have hlim0 : Tendsto (fun s : ℝ ↦ perturbedSurplus u' c σ N X B (s.toNNReal : ℝ) ω) (𝓝[>] t)
        (𝓝 (perturbedSurplus u' c σ N X B (t₀ : ℝ) ω)) := hc0.tendsto.comp hmap
    rw [ht₀_coe] at hlim0
    exact hlim0.congr' (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioi t) ↦ by
      rw [Real.coe_toNNReal s (ht.trans (le_of_lt hs))])
  have hτ_eq : perturbedRuinTime u c σ N X B ω = skelRuinTime u c σ p := by
    classical
    rw [perturbedRuinTime_apply, firstDownCrossing_apply, firstUpCrossing_apply, skelRuinTime]
    refine le_antisymm (le_iInf fun q ↦ ?_) (le_sInf ?_)
    · split_ifs with hq
      · obtain ⟨hq0, hqlt⟩ := hq
        have hq0_r : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
        rw [hsurp_q_nn u hq0] at hqlt
        have hcoe : ENNReal.ofReal (q : ℝ) = (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hq0_r]
        rw [hcoe]
        refine sInf_le ⟨(q : ℝ).toNNReal, ?_, rfl⟩
        simp only [mem_ofPred_eq, neg_zero, lt_neg, Real.coe_toNNReal _ hq0_r]
        exact hqlt
      · exact le_top
    · rintro _ ⟨t, ht, rfl⟩
      simp only [mem_ofPred_eq, neg_zero, lt_neg] at ht
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set tr : ℝ := (t : ℝ)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp ((hrc u t.2).tendsto (Iio_mem_nhds ht))
      obtain ⟨q, htq, hqr⟩ := exists_rat_btwn
        (lt_add_of_pos_right tr (lt_min hδ_pos (NNReal.coe_pos.mpr hε)))
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast t.2.trans htq.le
      have hball : (q : ℝ) ∈ Metric.ball tr δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
        linarith [min_le_left δ (ε : ℝ)]
      have hq_neg : perturbedSurplus u c σ N X B (q : ℝ) ω < 0 := hδ ⟨hball, htq⟩
      have hcond : 0 ≤ q ∧ skelSurplus u c σ p q < 0 := ⟨hq0, (hsurp_q_nn u hq0).trans_lt hq_neg⟩
      let term : ℚ → ℝ≥0∞ :=
        fun q' ↦ if 0 ≤ q' ∧ skelSurplus u c σ p q' < 0 then ENNReal.ofReal (q' : ℝ) else ⊤
      refine ((iInf_le term q).trans_eq (ite_eq_left hcond)).trans ?_
      change ENNReal.ofReal (q : ℝ) ≤ (t : ℝ≥0∞) + (ε : ℝ≥0∞)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg t) (NNReal.coe_nonneg ε)]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right δ (ε : ℝ)])
  have hclaim_iff :
      (perturbedRuinTime u c σ N X B ω < ⊤ ∧
          perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0) ↔
        p ∈ skelClaimRuinSet u c σ := by
    simp only [skelClaimRuinSet, mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter, ← hτ_eq]
    refine and_congr_right fun _ ↦ ?_
    set r := (perturbedRuinTime u c σ N X B ω).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hlim : Tendsto (fun k : ℕ ↦ skelSurplus u c σ p (ratRightApprox r k)) atTop
        (𝓝 (perturbedSurplus u c σ N X B r ω)) := by
      simp_rw [fun k ↦ hsurp_q_nn u (ratRightApprox_nonneg r k)]
      have hrat_lim : Tendsto (fun k : ℕ ↦ (ratRightApprox r k : ℝ)) atTop (𝓝 r) := by
        have hup : Tendsto (fun k : ℕ ↦ r + ((k : ℝ) + 1)⁻¹) atTop (𝓝 r) := by
          simpa [one_div] using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun k ↦ (ratRightApprox_bounds hr0 k).1.le) (fun k ↦ (ratRightApprox_bounds hr0 k).2)
      exact (hrc u hr0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hrat_lim, Eventually.of_forall fun k ↦ (ratRightApprox_bounds hr0 k).1⟩)
    refine ⟨fun hlt ↦ ?_, fun ⟨m, K, hK⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
      have hlt_m : perturbedSurplus u c σ N X B r ω < -((m : ℝ) + 1)⁻¹ := by
        rw [one_div] at hm; linarith
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hlt_m))
      exact ⟨m, K, fun k hk ↦ (hK k hk).le⟩
    · have hle : perturbedSurplus u c σ N X B r ω ≤ -((m : ℝ) + 1)⁻¹ :=
        le_of_tendsto' (hlim.comp (tendsto_add_atTop_nat K))
          (fun j ↦ hK (j + K) (Nat.le_add_left _ _))
      linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
  have hosc_iff :
      (perturbedRuinTime u c σ N X B ω < ⊤ ∧
          perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0) ↔
        p ∈ skelOscRuinSet u c σ := by
    simp only [skelOscRuinSet, Set.mem_sdiff, mem_ofPred_eq, ← hclaim_iff, ← hτ_eq, not_and]
    exact ⟨fun ⟨hfin, heq⟩ ↦ ⟨hfin, fun _ ↦ by rw [heq]; exact lt_irrefl 0⟩,
      fun ⟨hfin, hnot⟩ ↦ ⟨hfin, eq_of_le_of_not_lt
        (perturbedSurplus_ruinTime_le_zero u c σ X h0 hstrict hunb hN hB hfin) (hnot hfin)⟩⟩
  have hmax_eq : perturbedMaxAggregateLoss c σ N X B ω = skelMaxLoss c σ p := by
    rw [perturbedMaxAggregateLoss_apply, skelMaxLoss]
    let y : ℝ → ℝ := fun t ↦ (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω
    have hy_eq : y = fun t ↦ -perturbedSurplus 0 c σ N X B t ω :=
      funext fun t ↦ by simp only [y, perturbedSurplus_apply]; ring
    have hy_q : ∀ q : ℚ, -skelSurplus 0 c σ p q = y (max (q : ℝ) 0) := fun q ↦ by
      rw [hsurp_q 0 q, hy_eq]
    simp_rw [hy_q]
    have hupper : ∀ b : ℝ, (∀ q : ℚ, y (max (q : ℝ) 0) ≤ b) ↔ ∀ t ∈ Ici (0 : ℝ), y t ≤ b :=
      fun b ↦ ⟨fun hqb t ht ↦ le_of_forall_pos_le_add fun ε hε ↦ by
        have hcont_y : ContinuousWithinAt y (Ioi t) t := by rw [hy_eq]; exact (hrc 0 ht).neg
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcont_y.tendsto (Ioo_mem_nhds (sub_lt_self (y t) hε) (lt_add_of_pos_right (y t) hε)))
        obtain ⟨q, htq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
        have hmem := hδ ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]; linarith, htq⟩
        have hqb' := hqb q; rw [max_eq_left (ht.trans htq.le)] at hqb'
        linarith [hqb', hmem.1],
      fun htb q ↦ htb (max (q : ℝ) 0) (le_max_right _ _)⟩
    have hbdd_iff : BddAbove (range fun q : ℚ ↦ y (max (q : ℝ) 0)) ↔ BddAbove (y '' Ici 0) := by
      simp only [BddAbove, Set.Nonempty, mem_upperBounds, forall_mem_range, forall_mem_image]
      exact exists_congr hupper
    by_cases hb : BddAbove (y '' Ici 0)
    · have hbq : BddAbove (range fun q : ℚ ↦ y (max (q : ℝ) 0)) := hbdd_iff.mpr hb
      exact le_antisymm (csSup_le ((nonempty_Ici (a := (0 : ℝ))).image y) fun _ ⟨t, ht, hyt⟩ ↦
          hyt ▸ (hupper _).mp (fun q ↦ le_csSup hbq ⟨q, rfl⟩) t ht)
        (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦
          hq ▸ le_csSup hb ⟨max (q : ℝ) 0, le_max_right _ _, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove (mt hbdd_iff.mp hb)]
  exact ⟨hτ_eq, hclaim_iff, hosc_iff, hmax_eq⟩

end PathwiseAndSkeleton

section PerturbedStochasticIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : ℝ → Ω → ℕ} {T_arr : ℕ → Ω → ℝ} {X : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {lam c σ : ℝ} {μX : Measure ℝ}

/-- **Disjoint decomposition of diffusion-perturbed ruin probability**: total ruin probability is
the sum of the probability of ruin by oscillation and the probability of ruin by a claim. -/
theorem perturbedRuinProb_eq_add (u c σ : ℝ) (hlam : 0 < lam)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hB : IsBrownianReal B P) :
    perturbedRuinProb P u c σ N X B =
      oscillationRuinProb P u c σ N X B + claimRuinProb P u c σ N X B := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let Ψ : Ω → (ℚ → ℝ) × (ℕ → ℝ × ℝ) :=
    fun ω ↦ (fun q ↦ B (q : ℝ).toNNReal ω, fun k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω))
  have hΨ1 : AEMeasurable (fun ω (q : ℚ) ↦ B (q : ℝ).toNNReal ω) P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (q : ℝ).toNNReal
  have hΨ2 : Measurable (fun ω (k : ℕ) ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)) :=
    measurable_pi_iff.mpr fun k ↦ ((hT_meas (k + 1)).sub (hT_meas k)).prodMk (hX_meas k)
  have hΨ_ae : AEMeasurable Ψ P := hΨ1.prodMk hΨ2.aemeasurable
  have hag := (ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law).and hB.cont
  have hruin_ae : {ω | perturbedRuinTime u c σ N X B ω < ⊤} =ᵐ[P]
      Ψ ⁻¹' (skelOscRuinSet u c σ ∪ skelClaimRuinSet u c σ) := by
    filter_upwards [hag] with ω ⟨⟨hpos, hunb⟩, hBc⟩
    have hunion : skelOscRuinSet u c σ ∪ skelClaimRuinSet u c σ =
        {p | skelRuinTime u c σ p < ⊤} := sdiff_union_of_subset inter_subset_left
    rw [mem_preimage, hunion, mem_ofPred_eq,
      (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).1]
  have hosc_ae : {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0} =ᵐ[P]
      Ψ ⁻¹' skelOscRuinSet u c σ :=
    hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦
      (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.2.1
  have hclaim_ae : {ω | perturbedRuinTime u c σ N X B ω < ⊤ ∧
      perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0} =ᵐ[P]
      Ψ ⁻¹' skelClaimRuinSet u c σ :=
    hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦
      (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.1
  have hdisj : AEDisjoint P (Ψ ⁻¹' skelOscRuinSet u c σ) (Ψ ⁻¹' skelClaimRuinSet u c σ) :=
    (disjoint_sdiff_left.preimage Ψ).aedisjoint
  rw [perturbedRuinProb_apply, oscillationRuinProb_apply, claimRuinProb_apply,
    measureReal_congr hruin_ae, measureReal_congr hosc_ae, measureReal_congr hclaim_ae,
    measureReal_def, measureReal_def, measureReal_def, preimage_union,
    measure_union₀ (hΨ_ae.nullMeasurable (measurableSet_skelClaimRuinSet u c σ)) hdisj,
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]

private lemma expNeg_le_expNeg {x y : ℝ≥0∞} (hxy : x ≤ y) :
    ((ENNReal.expNeg y : ℝ≥0) : ℝ) ≤ ((ENNReal.expNeg x : ℝ≥0) : ℝ) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [ENNReal.expNeg_top]
  · have hx : x ≠ ⊤ := (lt_of_le_of_lt hxy hy.lt_top).ne
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg,
      ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg,
      ENNReal.expNeg_coe, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _),
      NNReal.coe_mk, NNReal.coe_mk]
    exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy))

private lemma integrable_expNeg_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    Integrable (fun x ↦ ((ENNReal.expNeg (f x) : ℝ≥0) : ℝ)) μ :=
  Integrable.of_bound (NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp hf)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))

private lemma ae_zero_reserve_oscillation (c : ℝ) (hlam : 0 < lam) (hσ : 0 < σ)
    (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_law : ∀ i, HasLaw (X i) μX P) (h_supp : μX (Iio 0) = 0) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, perturbedRuinTime 0 c σ N X B ω = 0 ∧ perturbedSurplus 0 c σ N X B 0 ω = 0 := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let Y : ℝ → wienerSpace → ℝ := fun t w ↦ -c * t + (-σ) * gluedWienerProcess t.toNNReal w
  have hY_lap :=
    hasLaplaceExponent_drifted_gluedWienerProcess isWienerMeasure_unitWienerMeasure (-c) (-σ)
  let R_disc : ℝ := Real.sqrt (c ^ 2 + 2 * σ ^ 2)
  have hR_gt : |c| < R_disc := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  let θ₁ : ℝ := (c + R_disc) / σ ^ 2
  have hθ₁_pos : 0 < θ₁ := div_pos (by linarith [neg_le_abs c]) (sq_pos_of_pos hσ)
  have hψθ₁ : -c * θ₁ + ((-σ) ^ 2 / 2) * θ₁ ^ 2 = 1 := by
    dsimp [θ₁]; have hR2 : R_disc ^ 2 = c ^ 2 + 2 * σ ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hσ.ne']; nlinarith
  have hτ0_meas : Measurable (fun w ↦ firstUpCrossing (Y · w) 0) :=
    hY_lap.isLevyProcess.measurable_firstUpCrossing 0
  have hint_one : ∫ w, ((ENNReal.expNeg (firstUpCrossing (Y · w) 0) : ℝ≥0) : ℝ)
      ∂wienerProdMeasure = 1 := by
    refine le_antisymm
      ((integral_mono (integrable_expNeg_comp hτ0_meas) (integrable_const 1)
        fun _ ↦ NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp)) ?_
    have hlim_exp : Tendsto (fun k : ℕ ↦ Real.exp (-θ₁ * ((k : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
      rw [← Real.exp_zero]; exact (Real.continuous_exp.tendsto 0).comp (by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-θ₁))
    refine le_of_tendsto' hlim_exp fun k ↦ ?_
    have hk_eq := hY_lap.integral_exp_neg_firstUpCrossing_eq one_pos hθ₁_pos hψθ₁
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    rw [ENNReal.ofReal_one] at hk_eq; rw [← hk_eq]
    exact integral_mono (integrable_expNeg_comp (by
        simpa using hY_lap.isLevyProcess.measurable_firstUpCrossing (((k : ℝ) + 1)⁻¹)))
      (integrable_expNeg_comp hτ0_meas) fun w ↦ by
        simp only [one_mul]
        exact expNeg_le_expNeg (firstUpCrossing_mono_level (Y · w) (by positivity))
  have hτ0_ae : ∀ᵐ w ∂wienerProdMeasure, firstUpCrossing (Y · w) 0 = 0 := by
    have h0_int : ∫ w, (1 - ((ENNReal.expNeg (firstUpCrossing (Y · w) 0) : ℝ≥0) : ℝ))
        ∂wienerProdMeasure = 0 := by
      rw [integral_sub (integrable_const 1) (integrable_expNeg_comp hτ0_meas), hint_one]; simp
    have hae_eq := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
      ((integrable_const 1).sub (integrable_expNeg_comp hτ0_meas))).mp h0_int
    filter_upwards [hae_eq] with w (hw : 1 - ((ENNReal.expNeg _ : ℝ≥0) : ℝ) = 0)
    set z := firstUpCrossing (Y · w) 0
    rcases eq_or_ne z ⊤ with hz_top | hz_fin
    · exfalso; rw [hz_top, ENNReal.expNeg_top, NNReal.coe_zero, sub_zero] at hw; norm_num at hw
    · have hexp_r : ((ENNReal.expNeg z : ℝ≥0) : ℝ) = Real.exp (-z.toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hz_fin,
          ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg]
        rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk]
      have h1 : Real.exp (-z.toReal) = Real.exp 0 := by rw [Real.exp_zero, ← hexp_r]; linarith
      rw [← ENNReal.ofReal_toReal hz_fin, show z.toReal = 0 by linarith [Real.exp_injective h1],
        ENNReal.ofReal_zero]
  let E_ex : Set (ℚ → ℝ) :=
    ⋂ n : ℕ, ⋃ (q : ℚ) (_ : (0 : ℚ) ≤ q ∧ (q : ℝ) ≤ ((n : ℝ) + 1)⁻¹),
      {f : ℚ → ℝ | c * (q : ℝ) + σ * f q < 0}
  have hE_meas : MeasurableSet E_ex :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt (measurable_const.add (measurable_const.mul (measurable_pi_apply q)))
        measurable_const
  have hG_ex : ∀ᵐ w ∂wienerProdMeasure,
      (fun q : ℚ ↦ gluedWienerProcess (q : ℝ).toNNReal w) ∈ E_ex := by
    filter_upwards [hτ0_ae] with w hw
    refine mem_iInter.mpr fun n ↦ ?_
    have hlt : firstUpCrossing (Y · w) 0 < ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      rw [hw]; exact ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨s, ⟨hs0, hslt⟩, hYs⟩ := (firstUpCrossing_lt_ofReal_iff (Y · w) 0 (by positivity)).mp hlt
    let g_w : ℝ → ℝ := fun u ↦ c * u + σ * gluedWienerProcess u.toNNReal w
    have hcont_s : ContinuousAt g_w s :=
      ((continuous_const.mul continuous_id).add (continuous_const.mul
        ((continuous_gluedWienerProcess w).comp continuous_real_toNNReal))).continuousAt
    have hneg_s : g_w s < 0 := by dsimp [g_w, Y] at hYs ⊢; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_s _ (neg_pos.mpr hneg_s)
    obtain ⟨q, hsq, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right s hδ_pos) hslt)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hs0.trans hsq.le
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨⟨hq0, hq2.le.trans (min_le_right _ _)⟩, ?_⟩⟩
    have hd : dist (q : ℝ) s < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]; linarith [hq2.trans_le (min_le_left _ _)]
    have hclose : dist (g_w (q : ℝ)) (g_w s) < -g_w s := hδ hd
    rw [Real.dist_eq] at hclose
    simp only [mem_ofPred_eq]; dsimp [g_w] at hclose; linarith [(abs_lt.mp hclose).2]
  have hX_nn : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 ≤ X i ω :=
    eventually_countable_forall.mpr fun i ↦ by
      rw [ae_iff, show {ω | ¬ 0 ≤ X i ω} = X i ⁻¹' Iio 0 by ext; simp,
        ← Measure.map_apply_of_aemeasurable (hX_law i).aemeasurable measurableSet_Iio,
        (hX_law i).map_eq, h_supp]
  filter_upwards [ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law,
    hX_nn, hB.eval_zero_ae_eq_zero, ae_ratPath_of_glued hB hE_meas hG_ex] with
    ω ⟨hpos, _⟩ hXω hB0 hBrat
  have hstrict : StrictMono (T_arr · ω) := strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (hpos k)
  have hN0 : N 0 ω = 0 := by
    rw [hN 0 ω, show {k : ℕ | T_arr k ω ≤ 0} = {0} by
      ext k; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hk ↦ by by_contra hk0; linarith [h0 ω, hstrict (Nat.pos_of_ne_zero hk0)],
        fun hk ↦ by rw [hk, h0 ω]⟩, csSup_singleton]
  refine ⟨le_antisymm ?_ zero_le, by simp [perturbedSurplus_apply, hN0, hB0]⟩
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ge_of_tendsto' hlim fun n ↦ ?_
  obtain ⟨q, hq⟩ := mem_iUnion.mp (mem_iInter.mp hBrat n)
  obtain ⟨⟨hq0, hq_le⟩, hq_neg⟩ := mem_iUnion.mp hq
  simp only [mem_ofPred_eq] at hq_neg
  have hq0_r : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (N (q : ℝ) ω), X i ω :=
    Finset.sum_nonneg fun i _ ↦ hXω i
  calc perturbedRuinTime 0 c σ N X B ω
      ≤ (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := sInf_le ⟨(q : ℝ).toNNReal, by
          simp only [mem_ofPred_eq, neg_zero, lt_neg, perturbedSurplus_apply,
            Real.coe_toNNReal _ hq0_r, Real.toNNReal_coe]; linarith, rfl⟩
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hq0_r]
        exact ENNReal.ofReal_le_ofReal hq_le

/-- At zero initial surplus `u = 0` with `0 < σ`, ruin by oscillation occurs with probability `1`.
-/
theorem oscillationRuinProb_zero (c : ℝ) (hlam : 0 < lam) (hσ : 0 < σ) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_law : ∀ i, HasLaw (X i) μX P) (h_supp : μX (Iio 0) = 0) (hB : IsBrownianReal B P) :
    oscillationRuinProb P 0 c σ N X B = 1 := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  rw [oscillationRuinProb_def]
  have hae : {ω | perturbedRuinTime 0 c σ N X B ω < ⊤ ∧
      perturbedSurplus 0 c σ N X B (perturbedRuinTime 0 c σ N X B ω).toReal ω = 0} =ᵐ[P] univ :=
    ae_eq_univ.mpr <|
      (ae_zero_reserve_oscillation c hlam hσ h0 hΔ_indep hΔ_law hN hX_law h_supp hB).mono
        fun _ ⟨h1, h2⟩ ↦ ⟨h1.trans_lt ENNReal.zero_lt_top, by rw [h1, ENNReal.toReal_zero, h2]⟩
  rw [measureReal_congr hae, probReal_univ]

/-- At zero initial surplus `u = 0` with `0 < σ`, ruin by a claim has probability `0`. -/
theorem claimRuinProb_zero (c : ℝ) (hlam : 0 < lam) (hσ : 0 < σ) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_law : ∀ i, HasLaw (X i) μX P) (h_supp : μX (Iio 0) = 0) (hB : IsBrownianReal B P) :
    claimRuinProb P 0 c σ N X B = 0 := by
  rw [claimRuinProb_def]
  have hae : {ω | perturbedRuinTime 0 c σ N X B ω < ⊤ ∧
      perturbedSurplus 0 c σ N X B (perturbedRuinTime 0 c σ N X B ω).toReal ω < 0} =ᵐ[P] ∅ := by
    filter_upwards [ae_zero_reserve_oscillation c hlam hσ h0 hΔ_indep hΔ_law hN hX_law h_supp hB]
      with _ ⟨h1, h2⟩
    exact ⟨fun ⟨_, hlt⟩ ↦ by rw [h1, ENNReal.toReal_zero, h2] at hlt; exact lt_irrefl 0 hlt,
      False.elim⟩
  rw [measureReal_congr hae, measureReal_empty]

/-- At zero initial surplus `u = 0` with `0 < σ`, total ruin occurs with probability `1`. -/
theorem perturbedRuinProb_zero (c : ℝ) (hlam : 0 < lam) (hσ : 0 < σ) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_law : ∀ i, HasLaw (X i) μX P) (h_supp : μX (Iio 0) = 0) (hB : IsBrownianReal B P) :
    perturbedRuinProb P 0 c σ N X B = 1 := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  rw [perturbedRuinProb_def]
  have hae : {ω | perturbedRuinTime 0 c σ N X B ω < ⊤} =ᵐ[P] univ :=
    ae_eq_univ.mpr <|
      (ae_zero_reserve_oscillation c hlam hσ h0 hΔ_indep hΔ_law hN hX_law h_supp hB).mono
        fun _ ⟨h1, _⟩ ↦ h1.trans_lt ENNReal.zero_lt_top
  rw [measureReal_congr hae, probReal_univ]

private lemma ae_bddAbove_aggregateLoss (σ : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_net : claimLoadRatio lam μX c < 1) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, BddAbove ((fun t : ℝ ↦
      (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω) '' Ici 0) := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let _ : IsProbabilityMeasure μX := (hX_law 0).isProbabilityMeasure_iff.mp inferInstance
  have hmean_nn : 0 ≤ ∫ x, x ∂μX :=
    integral_nonneg_of_ae (by simpa [EventuallyLE, ae_iff, Set.Iio_def] using h_supp)
  have hlam_mean_lt : lam * ∫ x, x ∂μX < c := by rwa [claimLoadRatio_apply, div_lt_one hc] at h_net
  let c₁ : ℝ := (lam * ∫ x, x ∂μX + c) / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; nlinarith
  have hc₁_lt : c₁ < c := by dsimp [c₁]; linarith
  have h_net₁ : claimLoadRatio lam μX c₁ < 1 := by
    rw [claimLoadRatio_apply, div_lt_one hc₁_pos]; dsimp [c₁]; linarith
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hX_meas hX_indep hX_law h_indep
  have hwalk_bot := ae_of_ae_map hΦ_meas.aemeasurable
    (hΦ_map.symm ▸ ae_tendsto_ruinStepWalk_atBot h_int hlam hc₁_pos h_net₁)
  let E_rat : Set (ℚ → ℝ) :=
    ⋃ N₀ : ℕ, ⋂ (q : ℚ) (_ : (N₀ + 1 : ℝ) ≤ (q : ℝ)),
      {f : ℚ → ℝ | |σ| * |f q| ≤ ((c - c₁) / 2) * (q : ℝ)}
  have hE_meas : MeasurableSet E_rat :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_pi_apply q))) measurable_const
  have hG_in : ∀ᵐ w ∂wienerProdMeasure,
      (fun q : ℚ ↦ gluedWienerProcess (q : ℝ).toNNReal w) ∈ E_rat := by
    filter_upwards [isBrownianReal_glued.ae_tendsto_div_atTop_zero fun t ↦
      (measurable_gluedWienerProcess t).stronglyMeasurable] with w hw
    have hlim : Tendsto (fun s : ℝ≥0 ↦ |σ| * ‖gluedWienerProcess s w / (s : ℝ)‖) atTop (𝓝 0) := by
      simpa using hw.norm.const_mul |σ|
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (hlim.eventually (Iio_mem_nhds (half_pos (sub_pos.mpr hc₁_lt))))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R₀ : ℝ)
    refine mem_iUnion.mpr ⟨N₀, mem_iInter.mpr fun q ↦ mem_iInter.mpr fun hq ↦ ?_⟩
    have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
    have hqR : R₀ ≤ (q : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_pos.le]
      exact hN₀.le.trans ((le_add_of_nonneg_right zero_le_one).trans hq)
    have h1 : |σ| * ‖gluedWienerProcess (q : ℝ).toNNReal w / ((q : ℝ).toNNReal : ℝ)‖ <
        (c - c₁) / 2 := hR₀ (q : ℝ).toNNReal hqR
    simp only [Real.norm_eq_abs, abs_div, Real.coe_toNNReal _ hq_pos.le, abs_of_pos hq_pos] at h1
    simp only [mem_ofPred_eq]; rw [← mul_div_assoc, div_lt_iff₀ hq_pos] at h1; exact h1.le
  filter_upwards [ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law,
    ae_arrival_ruinStepWalk_eq (U := X) 0 c₁ hlam h0 hΔ_indep hΔ_law hN,
    hwalk_bot, hB.cont, ae_ratPath_of_glued hB hE_meas hG_in] with
    ω ⟨hpos, hunb⟩ ⟨_, _, hR_arr⟩ hbot hBc hBrat
  have hstrict : StrictMono (T_arr · ω) := strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (hpos k)
  obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atBot.mp hbot 0
  let Φω : ℕ → ℝ × ℝ := fun k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)
  let M₁ : ℝ := max 0 (((Finset.range (K₀ + 1)).image (ruinStepWalk c₁ Φω)).max' (by simp))
  have hy₁_le (t : ℝ) (ht : 0 ≤ t) : (∑ i ∈ Finset.range (N t ω), X i ω) - c₁ * t ≤ M₁ := by
    obtain ⟨n, htn, htlt, hloc⟩ := count_eq_of_strictMono_unb (h0 ω) hstrict hunb ht
    rw [hN t ω, hloc t ⟨htn, htlt⟩]
    have hN_Tn : N (T_arr n ω) ω = n := by
      rw [hN (T_arr n ω) ω, hloc (T_arr n ω) ⟨le_rfl, hstrict (Nat.lt_succ_self n)⟩]
    have hwalk_n : (∑ i ∈ Finset.range n, X i ω) - c₁ * T_arr n ω = ruinStepWalk c₁ Φω n := by
      have hr := hR_arr n; simp only [riskReserve_apply, zero_add, hN_Tn] at hr; linarith
    refine (show (∑ i ∈ Finset.range n, X i ω) - c₁ * t ≤ ruinStepWalk c₁ Φω n by
        rw [← hwalk_n]; nlinarith).trans ?_
    rcases le_or_gt n K₀ with hn | hn
    · exact (Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)).trans (le_max_right _ _)
    · exact (hK₀ n hn.le).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp hBrat
  have hB_tail (t : ℝ) (ht : (N₀ + 1 : ℝ) ≤ t) : -(c - c₁) * t - σ * B t.toNNReal ω ≤ 0 := by
    have hcont_t : ContinuousAt (fun s : ℝ ↦ |σ| * |B s.toNNReal ω| - ((c - c₁) / 2) * s) t :=
      ((continuous_const.mul (continuous_abs.comp (hBc.comp continuous_real_toNNReal))).sub
        (continuous_const.mul continuous_id)).continuousAt
    have hle_half : |σ| * |B t.toNNReal ω| - ((c - c₁) / 2) * t ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_t ε hε
        obtain ⟨q, htq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
        have hq_in : |σ| * |B (q : ℝ).toNNReal ω| ≤ ((c - c₁) / 2) * (q : ℝ) :=
          mem_iInter.mp (mem_iInter.mp hN₀ q) (ht.trans htq.le)
        have hc_close := abs_lt.mp (by
          simpa [Real.dist_eq] using hδ (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]; linarith))
        linarith
    have hprod : -(σ * B t.toNNReal ω) ≤ |σ| * |B t.toNNReal ω| := by
      rw [← abs_mul]; exact neg_le_abs _
    nlinarith [sub_pos.mpr hc₁_lt]
  let g_cpt : ℝ≥0 → ℝ := fun s ↦ -(c - c₁) * (s : ℝ) - σ * B s ω
  have hg_cont : Continuous g_cpt :=
    (continuous_const.mul NNReal.continuous_coe).sub (continuous_const.mul hBc)
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc.image_of_continuousOn (s := Icc 0 ((N₀ + 1 : ℕ) : ℝ≥0)) hg_cont.continuousOn
      ).bddAbove
  refine ⟨M₁ + max M₂ 0, ?_⟩
  rintro _ ⟨t, ht : 0 ≤ t, rfl⟩; dsimp only
  rw [show (∑ i ∈ Finset.range (N t ω), X i ω) - c * t - σ * B t.toNNReal ω =
    ((∑ i ∈ Finset.range (N t ω), X i ω) - c₁ * t) + (-(c - c₁) * t - σ * B t.toNNReal ω) by ring]
  refine add_le_add (hy₁_le t ht) ?_
  rcases le_or_gt t (N₀ + 1 : ℝ) with htN | htN
  · refine (hM₂ ⟨t.toNNReal, ⟨bot_le, ?_⟩, ?_⟩).trans (le_max_left _ _)
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht]; exact_mod_cast htN
    · simp [g_cpt, Real.coe_toNNReal t ht]
  · exact (hB_tail t htN.le).trans (le_max_right _ _)

/-- Almost-sure nonnegativity of the maximal aggregate loss `perturbedMaxAggregateLoss`. -/
theorem ae_perturbedMaxAggregateLoss_nonneg (σ : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_net : claimLoadRatio lam μX c < 1) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, 0 ≤ perturbedMaxAggregateLoss c σ N X B ω := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  filter_upwards [ae_bddAbove_aggregateLoss σ hlam hc hT_meas h0 hΔ_indep hΔ_law hN hX_meas
      hX_indep hX_law h_indep h_supp h_int h_net hB,
    ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law,
    hB.eval_zero_ae_eq_zero] with ω hbdd ⟨hpos, _⟩ hB0
  have hstrict : StrictMono (T_arr · ω) := strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (hpos k)
  have hN0 : N 0 ω = 0 := by
    rw [hN 0 ω, show {k : ℕ | T_arr k ω ≤ 0} = {0} by
      ext k; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hk ↦ by by_contra hk0; linarith [h0 ω, hstrict (Nat.pos_of_ne_zero hk0)],
        fun hk ↦ by rw [hk, h0 ω]⟩, csSup_singleton]
  rw [perturbedMaxAggregateLoss_apply]
  exact le_csSup hbdd ⟨0, self_mem_Ici, by simp [hN0, hB0]⟩

/-- **Maximal aggregate loss representation of ultimate ruin probability**: under the net-profit
condition `claimLoadRatio lam μX c < 1`, `perturbedRuinProb P u c σ N X B` equals
`P(u < perturbedMaxAggregateLoss c σ N X B)` for every `u : ℝ`. -/
theorem perturbedRuinProb_eq_prob_maxAggregateLoss (u σ : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_net : claimLoadRatio lam μX c < 1) (hB : IsBrownianReal B P) :
    perturbedRuinProb P u c σ N X B =
      P.real {ω | u < perturbedMaxAggregateLoss c σ N X B ω} := by
  rw [perturbedRuinProb_def]
  refine measureReal_congr ?_
  filter_upwards [ae_bddAbove_aggregateLoss σ hlam hc hT_meas h0 hΔ_indep hΔ_law hN hX_meas
    hX_indep hX_law h_indep h_supp h_int h_net hB] with ω hbdd
  rw [perturbedRuinTime_apply, firstDownCrossing_apply, firstUpCrossing_apply, sInf_lt_iff,
    perturbedMaxAggregateLoss_apply,
    lt_csSup_iff hbdd ((nonempty_Ici (a := (0 : ℝ))).image _)]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _⟩
    simp only [mem_ofPred_eq, neg_zero, lt_neg, perturbedSurplus_apply, Real.toNNReal_coe] at ht
    exact ⟨_, ⟨(t : ℝ), t.2, rfl⟩, by simp only [Real.toNNReal_coe]; linarith⟩
  · rintro ⟨_, ⟨t, ht : 0 ≤ t, rfl⟩, huy⟩
    refine ⟨((t.toNNReal : ℝ≥0) : ℝ≥0∞), ⟨t.toNNReal, ?_, rfl⟩, ENNReal.coe_lt_top⟩
    simp only [mem_ofPred_eq, neg_zero, lt_neg, perturbedSurplus_apply, Real.coe_toNNReal t ht]
    linarith

/-- Under the net-profit condition `claimLoadRatio lam μX c < 1`, `perturbedRuinProb` vanishes as
the initial surplus `u → +∞`. -/
theorem tendsto_perturbedRuinProb_atTop (σ : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (h_supp : μX (Iio 0) = 0) (h_int : Integrable (fun x : ℝ ↦ |x|) μX)
    (h_net : claimLoadRatio lam μX c < 1) (hB : IsBrownianReal B P) :
    Tendsto (fun u ↦ perturbedRuinProb P u c σ N X B) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let Brat : Ω → ℚ → ℝ := fun ω q ↦ B (Real.toNNReal (q : ℝ)) ω
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)
  let Ψ : Ω → (ℚ → ℝ) × (ℕ → ℝ × ℝ) := fun ω ↦ (Brat ω, Φ ω)
  have hBrat_ae : AEMeasurable Brat P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (Real.toNNReal (q : ℝ))
  have hΨ_ae : AEMeasurable Ψ P :=
    hBrat_ae.prodMk
      (measurable_pi_iff.mpr fun k ↦
        ((hT_meas (k + 1)).sub (hT_meas k)).prodMk (hX_meas k)).aemeasurable
  have hM_ae : perturbedMaxAggregateLoss c σ N X B =ᵐ[P] skelMaxLoss c σ ∘ Ψ :=
    ((ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law).and hB.cont).mono
      fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦ (skel_agrees_on_good 0 c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.2.2
  have hM_aemeas : AEMeasurable (perturbedMaxAggregateLoss c σ N X B) P :=
    ((measurable_skelMaxLoss c σ).aemeasurable.comp_aemeasurable hΨ_ae).congr hM_ae.symm
  have heq (u : ℝ) : perturbedRuinProb P u c σ N X B =
      ∫ ω, (Ioi u).indicator (fun _ ↦ (1 : ℝ)) (perturbedMaxAggregateLoss c σ N X B ω) ∂P := by
    rw [perturbedRuinProb_eq_prob_maxAggregateLoss u σ hlam hc hT_meas h0 hΔ_indep hΔ_law hN
      hX_meas hX_indep hX_law h_indep h_supp h_int h_net hB]
    have hind : Integrable
        (fun ω ↦ (Ioi u).indicator (fun _ ↦ (1 : ℝ)) (perturbedMaxAggregateLoss c σ N X B ω)) P :=
      Integrable.of_bound
        ((measurable_const.indicator measurableSet_Ioi).aemeasurable.comp_aemeasurable
          hM_aemeas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          by_cases h : perturbedMaxAggregateLoss c σ N X B ω ∈ Ioi u
          · rw [Set.indicator_of_mem h]; norm_num
          · rw [Set.indicator_of_notMem h]; norm_num)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by
        by_cases h : perturbedMaxAggregateLoss c σ N X B ω ∈ Ioi u
        · rw [Set.indicator_of_mem h]; simp
        · rw [Set.indicator_of_notMem h]; simp)
      hind.aestronglyMeasurable]
    have hlin : (∫⁻ ω, ENNReal.ofReal ((Ioi u).indicator (fun _ ↦ (1 : ℝ))
        (perturbedMaxAggregateLoss c σ N X B ω)) ∂P) =
        P {ω | u < perturbedMaxAggregateLoss c σ N X B ω} := by
      have hset : {ω | u < perturbedMaxAggregateLoss c σ N X B ω} =
          perturbedMaxAggregateLoss c σ N X B ⁻¹' Ioi u := rfl
      rw [hset, ← lintegral_indicator_one₀ (hM_aemeas.nullMeasurable measurableSet_Ioi)]
      exact lintegral_congr fun ω ↦ by
        by_cases h : perturbedMaxAggregateLoss c σ N X B ω ∈ Ioi u
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mem_preimage.mpr h), Pi.one_apply,
            ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mem_preimage.not.mpr h),
            ENNReal.ofReal_zero]
    rw [hlin, measureReal_def]
  simp_rw [heq]
  have h0_int : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
  rw [h0_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun u ↦ ((measurable_const.indicator measurableSet_Ioi
      ).aemeasurable.comp_aemeasurable hM_aemeas).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ae_of_all _ fun ω ↦ by
      by_cases h : perturbedMaxAggregateLoss c σ N X B ω ∈ Ioi u
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num)
    (integrable_const 1)
    (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨perturbedMaxAggregateLoss c σ N X B ω, fun u hu ↦ by
        dsimp only
        rw [Set.indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hu))]⟩))

/-- **Distributional invariance of the diffusion-perturbed risk model**: any two realizations
`(Ω, P, N, T_arr, X, B)` and `(Ω', P', N', T_arr', X', B')` with the same parameters
`(lam, c, σ, μX)` and Brownian path independent of the interarrival-claim sequence induce the same
maximal-aggregate-loss law and identical total, oscillation, and claim ruin probabilities. -/
theorem perturbedRuin_invariance {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {N' : ℝ → Ω' → ℕ} {T_arr' : ℕ → Ω' → ℝ} {X' : ℕ → Ω' → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (u c σ : ℝ) (hlam : 0 < lam)
    (hT_meas : ∀ k, Measurable (T_arr k)) (h0 : ∀ ω, T_arr 0 ω = 0)
    (hΔ_indep : iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P)
    (hΔ_law : ∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P)
    (hN : ∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t})
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) μX P)
    (h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P)
    (hB : IsBrownianReal B P)
    (hB_indep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω)
      (fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)) P)
    (hT_meas' : ∀ k, Measurable (T_arr' k)) (h0' : ∀ ω', T_arr' 0 ω' = 0)
    (hΔ_indep' : iIndepFun (fun k ω' ↦ T_arr' (k + 1) ω' - T_arr' k ω') P')
    (hΔ_law' : ∀ k, HasLaw (fun ω' ↦ T_arr' (k + 1) ω' - T_arr' k ω') (expMeasure lam) P')
    (hN' : ∀ t ω', N' t ω' = sSup {k : ℕ | T_arr' k ω' ≤ t})
    (hX_meas' : ∀ i, Measurable (X' i)) (hX_indep' : iIndepFun X' P')
    (hX_law' : ∀ i, HasLaw (X' i) μX P')
    (h_indep' : IndepFun (fun ω' k ↦ T_arr' (k + 1) ω' - T_arr' k ω') (fun ω' i ↦ X' i ω') P')
    (hB' : IsBrownianReal B' P')
    (hB_indep' : IndepFun (fun ω' (t : ℝ≥0) ↦ B' t ω')
      (fun ω' k ↦ (T_arr' (k + 1) ω' - T_arr' k ω', X' k ω')) P') :
    P.map (perturbedMaxAggregateLoss c σ N X B) = P'.map (perturbedMaxAggregateLoss c σ N' X' B') ∧
      perturbedRuinProb P u c σ N X B = perturbedRuinProb P' u c σ N' X' B' ∧
      oscillationRuinProb P u c σ N X B = oscillationRuinProb P' u c σ N' X' B' ∧
      claimRuinProb P u c σ N X B = claimRuinProb P' u c σ N' X' B' := by
  let _ : IsProbabilityMeasure P := hΔ_indep.isProbabilityMeasure
  let _ : IsProbabilityMeasure P' := hΔ_indep'.isProbabilityMeasure
  let projRat : (ℝ≥0 → ℝ) → (ℚ → ℝ) := fun f q ↦ f (Real.toNNReal (q : ℝ))
  have hproj : Measurable projRat := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply _
  let Brat : Ω → ℚ → ℝ := fun ω q ↦ B (Real.toNNReal (q : ℝ)) ω
  let Brat' : Ω' → ℚ → ℝ := fun ω' q ↦ B' (Real.toNNReal (q : ℝ)) ω'
  let Φ : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (T_arr (k + 1) ω - T_arr k ω, X k ω)
  let Φ' : Ω' → ℕ → ℝ × ℝ := fun ω' k ↦ (T_arr' (k + 1) ω' - T_arr' k ω', X' k ω')
  let Ψ : Ω → (ℚ → ℝ) × (ℕ → ℝ × ℝ) := fun ω ↦ (Brat ω, Φ ω)
  let Ψ' : Ω' → (ℚ → ℝ) × (ℕ → ℝ × ℝ) := fun ω' ↦ (Brat' ω', Φ' ω')
  have hBrat_ae : AEMeasurable Brat P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (Real.toNNReal (q : ℝ))
  have hBrat_ae' : AEMeasurable Brat' P' :=
    aemeasurable_pi_iff.mpr fun q ↦ hB'.aemeasurable (Real.toNNReal (q : ℝ))
  obtain ⟨hΦ_meas, hΦ_map⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas hΔ_indep hΔ_law
    hX_meas hX_indep hX_law h_indep
  obtain ⟨hΦ_meas', hΦ_map'⟩ := map_pairSeq_eq_ruinStepMeasure hlam hT_meas' hΔ_indep' hΔ_law'
    hX_meas' hX_indep' hX_law' h_indep'
  have hΨ_ae : AEMeasurable Ψ P := hBrat_ae.prodMk hΦ_meas.aemeasurable
  have hΨ_ae' : AEMeasurable Ψ' P' := hBrat_ae'.prodMk hΦ_meas'.aemeasurable
  have hind : IndepFun Brat Φ P := hB_indep.comp hproj measurable_id
  have hind' : IndepFun Brat' Φ' P' := hB_indep'.comp hproj measurable_id
  have hmap_Ψ : P.map Ψ = P'.map Ψ' := by
    rw [hind.map_prod_eq_prod_map_map hBrat_ae hΦ_meas.aemeasurable,
      hind'.map_prod_eq_prod_map_map hBrat_ae' hΦ_meas'.aemeasurable,
      map_ratPath_eq_of_isPreBrownianReal hB.toIsPreBrownianReal hB'.toIsPreBrownianReal,
      hΦ_map, hΦ_map']
  have hag := (ae_tendsto_arrival_atTop_of_exp hlam h0 hΔ_indep hΔ_law).and hB.cont
  have hag' := (ae_tendsto_arrival_atTop_of_exp hlam h0' hΔ_indep' hΔ_law').and hB'.cont
  have hM_eq : P.map (perturbedMaxAggregateLoss c σ N X B) =
      P'.map (perturbedMaxAggregateLoss c σ N' X' B') := by
    have hae1 : perturbedMaxAggregateLoss c σ N X B =ᵐ[P] skelMaxLoss c σ ∘ Ψ :=
      hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦
        (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.2.2
    have hae2 : perturbedMaxAggregateLoss c σ N' X' B' =ᵐ[P'] skelMaxLoss c σ ∘ Ψ' :=
      hag'.mono fun ω' ⟨⟨hpos, hunb⟩, hBc⟩ ↦
        (skel_agrees_on_good u c σ X' (h0' ω') hpos hunb (hN' · ω') hBc).2.2.2
    rw [Measure.map_congr hae1, Measure.map_congr hae2,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_skelMaxLoss c σ).aemeasurable hΨ_ae,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_skelMaxLoss c σ).aemeasurable hΨ_ae',
      hmap_Ψ]
  have hev {S : Set ((ℚ → ℝ) × (ℕ → ℝ × ℝ))} (hS : MeasurableSet S) :
      P.real (Ψ ⁻¹' S) = P'.real (Ψ' ⁻¹' S) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hΨ_ae hS,
      ← Measure.map_apply_of_aemeasurable hΨ_ae' hS, hmap_Ψ]
  have hruin_eq : perturbedRuinProb P u c σ N X B = perturbedRuinProb P' u c σ N' X' B' := by
    rw [perturbedRuinProb_apply, perturbedRuinProb_apply,
      measureReal_congr (t := Ψ ⁻¹' {p | skelRuinTime u c σ p < ⊤})
        (hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change perturbedRuinTime u c σ N X B ω < ⊤ ↔ skelRuinTime u c σ (Ψ ω) < ⊤
          rw [(skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).1]),
      measureReal_congr (t := Ψ' ⁻¹' {p | skelRuinTime u c σ p < ⊤})
        (hag'.mono fun ω' ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change perturbedRuinTime u c σ N' X' B' ω' < ⊤ ↔ skelRuinTime u c σ (Ψ' ω') < ⊤
          rw [(skel_agrees_on_good u c σ X' (h0' ω') hpos hunb (hN' · ω') hBc).1])]
    exact hev (measurableSet_lt (measurable_skelRuinTime u c σ) measurable_const)
  have hosc_eq : oscillationRuinProb P u c σ N X B = oscillationRuinProb P' u c σ N' X' B' := by
    rw [oscillationRuinProb_apply, oscillationRuinProb_apply,
      measureReal_congr (t := Ψ ⁻¹' skelOscRuinSet u c σ)
        (hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change (perturbedRuinTime u c σ N X B ω < ⊤ ∧
            perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω = 0) ↔
            Ψ ω ∈ skelOscRuinSet u c σ
          exact (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.2.1),
      measureReal_congr (t := Ψ' ⁻¹' skelOscRuinSet u c σ)
        (hag'.mono fun ω' ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change (perturbedRuinTime u c σ N' X' B' ω' < ⊤ ∧
            perturbedSurplus u c σ N' X' B' (perturbedRuinTime u c σ N' X' B' ω').toReal ω' = 0) ↔
            Ψ' ω' ∈ skelOscRuinSet u c σ
          exact (skel_agrees_on_good u c σ X' (h0' ω') hpos hunb (hN' · ω') hBc).2.2.1)]
    exact hev (measurableSet_skelOscRuinSet u c σ)
  have hclaim_eq : claimRuinProb P u c σ N X B = claimRuinProb P' u c σ N' X' B' := by
    rw [claimRuinProb_apply, claimRuinProb_apply,
      measureReal_congr (t := Ψ ⁻¹' skelClaimRuinSet u c σ)
        (hag.mono fun ω ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change (perturbedRuinTime u c σ N X B ω < ⊤ ∧
            perturbedSurplus u c σ N X B (perturbedRuinTime u c σ N X B ω).toReal ω < 0) ↔
            Ψ ω ∈ skelClaimRuinSet u c σ
          exact (skel_agrees_on_good u c σ X (h0 ω) hpos hunb (hN · ω) hBc).2.1),
      measureReal_congr (t := Ψ' ⁻¹' skelClaimRuinSet u c σ)
        (hag'.mono fun ω' ⟨⟨hpos, hunb⟩, hBc⟩ ↦ by
          change (perturbedRuinTime u c σ N' X' B' ω' < ⊤ ∧
            perturbedSurplus u c σ N' X' B' (perturbedRuinTime u c σ N' X' B' ω').toReal ω' < 0) ↔
            Ψ' ω' ∈ skelClaimRuinSet u c σ
          exact (skel_agrees_on_good u c σ X' (h0' ω') hpos hunb (hN' · ω') hBc).2.1)]
    exact hev (measurableSet_skelClaimRuinSet u c σ)
  exact ⟨hM_eq, hruin_eq, hosc_eq, hclaim_eq⟩

end PerturbedStochasticIdentities

end Papers.arxiv_2511_12218
