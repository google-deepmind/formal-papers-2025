module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.DynamicProgram
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Measure-Theoretic Bellman DP and Multi-Stage Stochastic Equivalence (`arXiv:2509.07387`)

General probability-space formalization of the multi-stage stochastic optimization model Eq. (16)
and the conditional-expectation Bellman dynamic program from Sections 3.1–3.3 of Wei Liu, Tianchun
Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust
Optimization Approach* (`arXiv:2509.07387`, `Nurse_transshipment_problem_2.tex`):

1. **Prefix operators and conditional transition kernel (`dpKernel`)**: regular conditional
   distribution `ProbabilityTheory.condDistrib` of day-`t` demand `ξ_t` given historical demand
   prefix `ξ_{[t-1]}` under an arbitrary joint probability measure `P` (`[IsProbabilityMeasure P]`).
2. **Measure-theoretic Bellman recursion (`dpRecMeasure`)** and stochastic objective
   `stochasticObjMeasure`: Bochner-integral conditional Bellman recursion and multi-stage objective
   over measurable non-anticipative deploy-feasible policies.
3. **Lipschitz, measurability, and Carathéodory approximation**: uniform Lipschitz bounds in
   deployment histories on `dpStepFeasibleSet`, countable dense simplex approximation, and `ENNReal`
   moment propagation guaranteeing `P`-integrability.
4. **Bellman lower bound, constructive `ε`-optimal measurable policy, and exact equivalence**:
   establishing `plannedCost_add_dpRecMeasure_zero_eq_sInf_stochasticObjMeasure` and
   `sInf_dpMeasure_outer_eq_sInf_stochasticObjMeasure`, together with exact specialization to the
   finite-scenario model (`stochasticObj`, `dpRec`) when `P` is a finite atomic probability measure.

## Main declarations

- `Papers.arxiv_2509_07387.demandPrefix`, `Papers.arxiv_2509_07387.demandUpdate`,
  `Papers.arxiv_2509_07387.scheduleUpdate`, `Papers.arxiv_2509_07387.schedulePrefix`,
  `Papers.arxiv_2509_07387.stochasticObjMeasure`.
- `Papers.arxiv_2509_07387.dpKernel`, `Papers.arxiv_2509_07387.dpRecMeasure`,
  `Papers.arxiv_2509_07387.dpRecMeasure_terminal`,
  `Papers.arxiv_2509_07387.dpRecMeasure_step_eq`.
- `Papers.arxiv_2509_07387.IsPrefixStepFeasible`, `Papers.arxiv_2509_07387.remCap`,
  `Papers.arxiv_2509_07387.unitSimplexStep`, `Papers.arxiv_2509_07387.scaleStep`,
  `Papers.arxiv_2509_07387.projPrefix`, `Papers.arxiv_2509_07387.dailyLipConst`,
  `Papers.arxiv_2509_07387.dpStepTerm`, `Papers.arxiv_2509_07387.dpStepInf`,
  `Papers.arxiv_2509_07387.dpRecMeasure_lip_and_meas`.

Companion lower-bound and equivalence theorems appear in `StochasticMeasureBounds.lean` and
`StochasticMeasureEquiv.lean`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 3.1 (L484–486), Section 3.2 (L757–788),
  Section 3.3 Eq. (16) (L946–956), and Section 4.3 measurability convention (L1266).

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section StochasticMeasure

open MeasureTheory ProbabilityTheory

variable {L T : ℕ}

/-! ### 1. Prefix Maps, Conditional Demand Kernel, and Bellman Recursion -/

/-- Zero-padded demand history prefix strictly before day `t`: `ζ s` for `s < t`, `0` for
`t ≤ s`. -/
@[expose] def demandPrefix (t : ℕ) (ζ : DemandMatrix L T) : DemandMatrix L T :=
  fun s ↦ if s.1 < t then ζ s else 0

/-- Definitional unfolding lemma for `demandPrefix`. -/
lemma demandPrefix_def (t : ℕ) (ζ : DemandMatrix L T) :
    demandPrefix t ζ = fun s ↦ if s.1 < t then ζ s else 0 := rfl

/-- At `t = 0`, `demandPrefix 0 ζ` vanishes identically. -/
@[simp]
lemma demandPrefix_zero (ζ : DemandMatrix L T) :
    demandPrefix (L := L) (T := T) 0 ζ = 0 := by
  ext s i
  simp [demandPrefix_def]

/-- Demand matrix updated at day `tFin` with `ξNow`. -/
@[expose] def demandUpdate (tFin : Fin T) (ξNow : Fin L → ℝ) (ζ : DemandMatrix L T) :
    DemandMatrix L T :=
  fun s ↦ if s = tFin then ξNow else ζ s

/-- Definitional unfolding lemma for `demandUpdate`. -/
lemma demandUpdate_def (tFin : Fin T) (ξNow : Fin L → ℝ) (ζ : DemandMatrix L T) :
    demandUpdate tFin ξNow ζ = fun s ↦ if s = tFin then ξNow else ζ s := rfl

/-- Updating `demandPrefix t ζ` with day-`t` demand `ζ ⟨t, ht⟩` yields `demandPrefix (t + 1) ζ`.
-/
lemma demandUpdate_demandPrefix {t : ℕ} (ht : t < T) (ζ : DemandMatrix L T) :
    demandUpdate ⟨t, ht⟩ (ζ ⟨t, ht⟩) (demandPrefix t ζ) = demandPrefix (t + 1) ζ := by
  ext s i
  dsimp [demandUpdate, demandPrefix]
  split_ifs with h1 h2 h3
  · subst h1; rfl
  · subst h1; simp at h2
  · rfl
  · have hne : s.1 ≠ t := fun h ↦ h1 (Fin.ext h)
    omega
  · have hne : s.1 ≠ t := fun h ↦ h1 (Fin.ext h)
    omega
  · rfl

/-- Deployment schedule updated at day `tFin` with `bToday`. -/
@[expose] def scheduleUpdate (tFin : Fin T) (bToday : Fin L → Fin L → ℝ)
    (bHist : TransferSchedule L T) : TransferSchedule L T :=
  fun s ↦ if s = tFin then bToday else bHist s

/-- Definitional unfolding lemma for `scheduleUpdate`. -/
lemma scheduleUpdate_def (tFin : Fin T) (bToday : Fin L → Fin L → ℝ)
    (bHist : TransferSchedule L T) :
    scheduleUpdate tFin bToday bHist = fun s ↦ if s = tFin then bToday else bHist s := rfl

/-- Zero-padded deployment schedule prefix strictly before day `t`. -/
@[expose] def schedulePrefix (t : ℕ) (b : TransferSchedule L T) : TransferSchedule L T :=
  fun s ↦ if s.1 < t then b s else 0

/-- Definitional unfolding lemma for `schedulePrefix`. -/
lemma schedulePrefix_def (t : ℕ) (b : TransferSchedule L T) :
    schedulePrefix t b = fun s ↦ if s.1 < t then b s else 0 := rfl

/-- Multi-stage stochastic optimization objective Eq. (16) for a general probability measure `P`
on `(Ω, ℱ)` and random demand process `ξ : Ω → DemandMatrix L T`:
`plannedCost spec a + ∫ ω, deployCost spec a (π (ξ ω)) (ξ ω) ∂P`. -/
@[expose] noncomputable def stochasticObjMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (spec : NetworkSpec L T) (ξ : Ω → DemandMatrix L T) (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  plannedCost spec a + ∫ ω, deployCost spec a (π (ξ ω)) (ξ ω) ∂P

/-- Definitional unfolding lemma for `stochasticObjMeasure`. -/
lemma stochasticObjMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (spec : NetworkSpec L T) (ξ : Ω → DemandMatrix L T) (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T) :
    stochasticObjMeasure P spec ξ a π =
      plannedCost spec a + ∫ ω, deployCost spec a (π (ξ ω)) (ξ ω) ∂P := rfl

/-- Regular conditional probability distribution of day-`t` demand `ξ_t` given prior demand
history `ξ_{[t-1]}` under joint probability measure `P`. -/
@[expose] noncomputable def dpKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → DemandMatrix L T) (tFin : Fin T) :
    Kernel (DemandMatrix L T) (Fin L → ℝ) :=
  condDistrib (fun ω ↦ ξ ω tFin) (fun ω ↦ demandPrefix tFin.1 (ξ ω)) P

/-- Definitional unfolding lemma for `dpKernel`. -/
lemma dpKernel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → DemandMatrix L T) (tFin : Fin T) :
    dpKernel P ξ tFin =
      condDistrib (fun ω ↦ ξ ω tFin) (fun ω ↦ demandPrefix tFin.1 (ξ ω)) P := rfl

/-- `dpKernel` is a Markov kernel for every joint probability measure `P`. -/
instance dpKernel_isMarkovKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → DemandMatrix L T) (tFin : Fin T) :
    IsMarkovKernel (dpKernel P ξ tFin) := by
  rw [dpKernel_def]
  infer_instance

/-- Measure-theoretic backward Bellman recursion `v_t(a, z_t, ξ_{[t-1]})` integrating against the
regular conditional distribution kernel `dpKernel P ξ tFin (demandPrefix t ξHist)`. -/
noncomputable def dpRecMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) :
    (t : ℕ) → TransferSchedule L T → DemandMatrix L T → ℝ
  | t, bHist, ξHist =>
    if ht : t < T then
      let tFin : Fin T := ⟨t, ht⟩
      ∫ ξNow : Fin L → ℝ,
        sInf ((fun bToday : Fin L → Fin L → ℝ ↦
          let bNext := scheduleUpdate tFin bToday bHist
          let ξNext := demandUpdate tFin ξNow ξHist
          dailyDeployCost spec a bNext ξNext tFin +
            dpRecMeasure P spec a ξ (t + 1) bNext ξNext) ''
          dpStepFeasibleSet spec bHist t)
        ∂(dpKernel P ξ tFin (demandPrefix t ξHist))
    else 0
termination_by t _ _ => T - t

/-- Terminal Bellman value at `t = T` vanishes identically: `v_{T+1} = 0`. -/
@[simp]
lemma dpRecMeasure_terminal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) :
    dpRecMeasure P spec a ξ T bHist ξHist = 0 := by
  rw [dpRecMeasure.eq_1 (P := P) (spec := spec)]
  simp

/-- One-step unfolding lemma for `dpRecMeasure` when `t < T`. -/
lemma dpRecMeasure_step_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) {t : ℕ} (ht : t < T)
    (bHist : TransferSchedule L T) (ξHist : DemandMatrix L T) :
    dpRecMeasure P spec a ξ t bHist ξHist =
      let tFin : Fin T := ⟨t, ht⟩
      ∫ ξNow : Fin L → ℝ,
        sInf ((fun bToday : Fin L → Fin L → ℝ ↦
          let bNext := scheduleUpdate tFin bToday bHist
          let ξNext := demandUpdate tFin ξNow ξHist
          dailyDeployCost spec a bNext ξNext tFin +
            dpRecMeasure P spec a ξ (t + 1) bNext ξNext) ''
          dpStepFeasibleSet spec bHist t)
        ∂(dpKernel P ξ tFin (demandPrefix t ξHist)) := by
  rw [dpRecMeasure, dite_eq_left_of_eq_true (eq_true ht)]

/-! ### 2. Measurability Primitives, Simplex Parameterization, and Prefix Feasibility -/

lemma measurable_demandPrefix (t : ℕ) :
    Measurable (demandPrefix (L := L) (T := T) t) := by
  rw [measurable_pi_iff]
  intro s
  dsimp [demandPrefix]
  by_cases hs : s.1 < t
  · simpa only [hs, ite_true] using measurable_pi_apply s
  · simpa only [hs, ite_false] using measurable_const

lemma measurable_demandUpdate (tFin : Fin T) :
    Measurable (fun p : (Fin L → ℝ) × DemandMatrix L T ↦
      demandUpdate tFin p.1 p.2) := by
  rw [measurable_pi_iff]
  intro s
  dsimp [demandUpdate]
  by_cases hst : s = tFin
  · simpa only [hst, ite_true] using measurable_fst
  · simpa only [hst, ite_false] using measurable_pi_iff.mp measurable_snd s

lemma measurable_scheduleUpdate (tFin : Fin T) :
    Measurable (fun p : (Fin L → Fin L → ℝ) × TransferSchedule L T ↦
      scheduleUpdate tFin p.1 p.2) := by
  rw [measurable_pi_iff]
  intro s
  dsimp [scheduleUpdate]
  by_cases hst : s = tFin
  · simpa only [hst, ite_true] using measurable_fst
  · simpa only [hst, ite_false] using measurable_pi_iff.mp measurable_snd s

lemma measurable_dailyDeployCost (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (tFin : Fin T) :
    Measurable (fun p : TransferSchedule L T × DemandMatrix L T ↦
      dailyDeployCost spec a p.1 p.2 tFin) := by
  have hb : ∀ s i j, Measurable (fun p : TransferSchedule L T × DemandMatrix L T ↦ p.1 s i j) :=
    fun s i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s).comp measurable_fst))
  have hξ : ∀ i, Measurable (fun p : TransferSchedule L T × DemandMatrix L T ↦ p.2 tFin i) :=
    fun i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply tFin).comp measurable_snd)
  simp only [dailyDeployCost_def spec, staffingImbalance_def, activeOut_def, activeIn_def]
  refine Measurable.add (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
    (Finset.measurable_sum _ fun i _ ↦ ?_)
  · refine Measurable.add ?_ ?_
    · exact measurable_const.mul ((hb tFin i j |>.sub measurable_const).max measurable_const)
    · exact measurable_const.mul ((measurable_const.sub (hb tFin i j)).max measurable_const)
  · refine measurable_const.mul ((Measurable.sub (hξ i) ?_).max measurable_const)
    refine Measurable.add (Measurable.sub measurable_const ?_) ?_
    · exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ hb k i j
    · exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ hb k j i

lemma measurable_dailyDeployCost_snd (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (tFin : Fin T) :
    Measurable (fun d : DemandMatrix L T ↦ dailyDeployCost spec a b d tFin) := by
  have hξ : ∀ i, Measurable (fun d : DemandMatrix L T ↦ d tFin i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_pi_apply tFin)
  simp only [dailyDeployCost_def spec, staffingImbalance_def]
  refine Measurable.add measurable_const (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact measurable_const.mul ((Measurable.sub (hξ i) measurable_const).max measurable_const)

/-- Prefix deployment feasibility through day `m - 1`. -/
@[expose] def IsPrefixStepFeasible (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (m : ℕ) : Prop :=
  ∀ s : Fin T, s.1 < m → b s ∈ dpStepFeasibleSet spec b s.1

/-- Definitional unfolding lemma for `IsPrefixStepFeasible`. -/
lemma isPrefixStepFeasible_def (spec : NetworkSpec L T) (b : TransferSchedule L T) (m : ℕ) :
    IsPrefixStepFeasible spec b m = ∀ s : Fin T, s.1 < m → b s ∈ dpStepFeasibleSet spec b s.1 :=
  rfl

lemma isPrefixStepFeasible_zero (spec : NetworkSpec L T) (b : TransferSchedule L T) :
    IsPrefixStepFeasible spec b 0 := by
  rw [isPrefixStepFeasible_def spec]
  exact fun s hs ↦ by omega

lemma isPrefixStepFeasible_mono {spec : NetworkSpec L T} {b : TransferSchedule L T}
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hb : IsPrefixStepFeasible spec b m₂) :
    IsPrefixStepFeasible spec b m₁ := fun s hs ↦ hb s (lt_of_lt_of_le hs hm)

lemma isPrefixStepFeasible_of_lt {spec : NetworkSpec L T} {b₁ b₂ : TransferSchedule L T}
    {m : ℕ} (heq : ∀ s : Fin T, s.1 < m → b₁ s = b₂ s)
    (hb₁ : IsPrefixStepFeasible spec b₁ m) :
    IsPrefixStepFeasible spec b₂ m := by
  intro s hs
  have hs1 := hb₁ s hs
  rw [← heq s hs]
  refine ⟨hs1.1, hs1.2.1, fun i ↦ (hs1.2.2 i).trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  exact secondmentState_eq_of_lt spec s.1 (fun u hu ↦ heq u (by omega)) i j k

lemma isPrefixStepFeasible_of_isDeployFeasible {spec : NetworkSpec L T}
    (hω : ∀ i j, 1 ≤ spec.minStay i j) {b : TransferSchedule L T}
    (hb : IsDeployFeasible spec b) (m : ℕ) :
    IsPrefixStepFeasible spec b m := by
  intro s _
  exact ⟨hb.1 s, hb.2.1 s, fun i ↦ (activeOut_le_iff_state_cap spec hω b s i).mp (hb.2.2 s i)⟩

lemma isPrefixStepFeasible_scheduleUpdate {spec : NetworkSpec L T}
    {bHist : TransferSchedule L T} {t : ℕ} (ht : t < T)
    (hbHist : IsPrefixStepFeasible spec bHist t) {bToday : Fin L → Fin L → ℝ}
    (hbToday : bToday ∈ dpStepFeasibleSet spec bHist t) :
    IsPrefixStepFeasible spec (scheduleUpdate ⟨t, ht⟩ bToday bHist) (t + 1) := by
  intro s hs
  let tFin : Fin T := ⟨t, ht⟩
  by_cases hst : s = tFin
  · subst hst
    have heq : scheduleUpdate tFin bToday bHist tFin = bToday := by simp [scheduleUpdate_def]
    rw [heq]
    refine ⟨hbToday.1, hbToday.2.1, fun i ↦ (hbToday.2.2 i).trans_eq ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    refine secondmentState_eq_of_lt spec tFin.1 (fun u hu ↦ ?_) i j k
    have hne : u ≠ ⟨t, ht⟩ := fun h ↦ by subst h; simp [tFin] at hu
    simp [scheduleUpdate_def, hne]
  · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
    have hslt : s.1 < t := by omega
    have hprev := hbHist s hslt
    have heq : scheduleUpdate tFin bToday bHist s = bHist s := by simp [scheduleUpdate_def, hst]
    rw [heq]
    refine ⟨hprev.1, hprev.2.1, fun i ↦ (hprev.2.2 i).trans_eq ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    refine secondmentState_eq_of_lt spec s.1 (fun u hu ↦ ?_) i j k
    have hu_ne : u ≠ ⟨t, ht⟩ := fun h ↦ by subst h; dsimp [tFin] at hu; omega
    simp [scheduleUpdate_def, hu_ne]

/-- Remaining available nurse capacity at hospital `i` at the start of day `t`. -/
@[expose] noncomputable def remCap (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : ℕ) (i : Fin L) : ℝ :=
  spec.capacity i -
    ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t i j k

/-- Definitional unfolding lemma for `remCap`. -/
lemma remCap_def (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : ℕ) (i : Fin L) :
    remCap spec bHist t i =
      spec.capacity i -
        ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec bHist t i j k :=
  rfl

lemma remCap_nonneg_of_prefix {spec : NetworkSpec L T}
    (hK : ∀ i, 0 ≤ spec.capacity i) {bHist : TransferSchedule L T} {t : ℕ} (ht : t ≤ T)
    (hb : IsPrefixStepFeasible spec bHist t) (i : Fin L) :
    0 ≤ remCap spec bHist t i := by
  have hle := secondmentState_sum_le_capacity_of_steps spec hK bHist t ht
    (fun s hs ↦ ⟨(hb s hs).1, (hb s hs).2.2⟩) i
  exact sub_nonneg.mpr hle

/-- Normalized row-sub-stochastic unit simplex for one-day off-diagonal nurse allocations. -/
@[expose] def unitSimplexStep (L : ℕ) : Set (Fin L → Fin L → ℝ) :=
  {u | (∀ i j, 0 ≤ u i j) ∧ (∀ i, u i i = 0) ∧ ∀ i, ∑ j : Fin L, u i j ≤ 1}

lemma zero_mem_unitSimplexStep (L : ℕ) : (0 : Fin L → Fin L → ℝ) ∈ unitSimplexStep L :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩

lemma isCompact_unitSimplexStep (L : ℕ) : IsCompact (unitSimplexStep L) := by
  let box : Set (Fin L → Fin L → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : unitSimplexStep L ⊆ box := by
    intro u hu i _ j _
    refine ⟨hu.1 i j, ?_⟩
    exact (Finset.single_le_sum (fun j' _ ↦ hu.1 i j') (Finset.mem_univ j)).trans (hu.2.2 i)
  have hclosed : IsClosed (unitSimplexStep L) := by
    have h1 : IsClosed {u : Fin L → Fin L → ℝ | ∀ i j, 0 ≤ u i j} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
      exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed {u : Fin L → Fin L → ℝ | ∀ i, u i i = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      exact isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
    have h3 : IsClosed {u : Fin L → Fin L → ℝ | ∀ i, ∑ j : Fin L, u i j ≤ 1} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      exact isClosed_le (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp (continuous_apply i)) continuous_const
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hclosed hsub

lemma exists_dense_seq_unitSimplexStep (L : ℕ) :
    ∃ uSeq : ℕ → unitSimplexStep L, DenseRange uSeq := by
  have : Nonempty (unitSimplexStep L) := ⟨⟨0, zero_mem_unitSimplexStep L⟩⟩
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (unitSimplexStep L)
  have hs_ne : s.Nonempty := hs_dense.nonempty
  obtain ⟨f, hf⟩ := hs_cnt.exists_surjective hs_ne
  refine ⟨fun n ↦ (f n).1, ?_⟩
  rw [DenseRange]
  intro x
  have hx := hs_dense x
  rw [mem_closure_iff_nhds] at hx ⊢
  intro U hU
  obtain ⟨y, hyU, hys⟩ := hx U hU
  obtain ⟨n, hn⟩ := hf ⟨y, hys⟩
  have hfn : (f n).1 = y := congrArg Subtype.val hn
  exact ⟨y, hyU, ⟨n, hfn⟩⟩

/-- Scaling map from `unitSimplexStep L` to `dpStepFeasibleSet spec bHist t`. -/
@[expose] noncomputable def scaleStep (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : ℕ) (u : Fin L → Fin L → ℝ) : Fin L → Fin L → ℝ :=
  fun i j ↦ max (remCap spec bHist t i) 0 * u i j

/-- Definitional unfolding lemma for `scaleStep`. -/
lemma scaleStep_def (spec : NetworkSpec L T) (bHist : TransferSchedule L T)
    (t : ℕ) (u : Fin L → Fin L → ℝ) :
    scaleStep spec bHist t u = fun i j ↦ max (remCap spec bHist t i) 0 * u i j := rfl

lemma scaleStep_image_eq_dpStepFeasibleSet (spec : NetworkSpec L T)
    (bHist : TransferSchedule L T) (t : ℕ) (hcap : ∀ i, 0 ≤ remCap spec bHist t i) :
    scaleStep spec bHist t '' unitSimplexStep L = dpStepFeasibleSet spec bHist t := by
  ext bToday
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i j ↦ mul_nonneg (le_max_right _ _) (hu.1 i j), fun i ↦ ?_, fun i ↦ ?_⟩
    · simp [scaleStep, hu.2.1 i]
    · simp only [scaleStep, ← Finset.mul_sum, max_eq_left (hcap i)]
      exact (mul_le_mul_of_nonneg_left (hu.2.2 i) (hcap i)).trans_eq (mul_one _)
  · intro hb
    let u : Fin L → Fin L → ℝ := fun i j ↦
      if remCap spec bHist t i = 0 then 0 else bToday i j / remCap spec bHist t i
    have hu : u ∈ unitSimplexStep L := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp [u]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (hb.1 i j) (hcap i)
      · dsimp [u]
        split_ifs
        · rfl
        · simp [hb.2.1 i]
      · dsimp [u]
        split_ifs with h0
        · simp
        · rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne (hcap i) (Ne.symm h0))]
          exact hb.2.2 i
    refine ⟨u, hu, ?_⟩
    ext i j
    dsimp [scaleStep, u]
    rw [max_eq_left (hcap i)]
    split_ifs with h0
    · have hle : bToday i j ≤ ∑ j', bToday i j' :=
        Finset.single_le_sum (fun j' _ ↦ hb.1 i j') (Finset.mem_univ j)
      have hcap0 : ∑ j', bToday i j' ≤ 0 := (hb.2.2 i).trans_eq h0
      have hb0 : bToday i j = 0 := le_antisymm (hle.trans hcap0) (hb.1 i j)
      simp [h0, hb0]
    · exact mul_div_cancel₀ _ h0

/-- Measurable step-by-step prefix projection onto feasible deployment histories. -/
noncomputable def projPrefix (spec : NetworkSpec L T)
    (bHist : TransferSchedule L T) : ℕ → TransferSchedule L T
  | 0 => 0
  | t + 1 =>
    if ht : t < T then
      let bPrev := projPrefix spec bHist t
      let tFin : Fin T := ⟨t, ht⟩
      let bToday : Fin L → Fin L → ℝ := fun i j ↦
        let c := if i = j then 0 else max (bHist tFin i j) 0
        let r := max (remCap spec bPrev t i) 0
        let s := ∑ j', (if i = j' then 0 else max (bHist tFin i j') 0)
        if s ≤ r then c else (r / s) * c
      scheduleUpdate tFin bToday bPrev
    else projPrefix spec bHist t

/-- At `t = 0`, `projPrefix` vanishes identically. -/
@[simp]
lemma projPrefix_zero (spec : NetworkSpec L T) (bHist : TransferSchedule L T) :
    projPrefix spec bHist 0 = 0 := by
  rw [projPrefix.eq_1 (spec := spec)]

lemma projPrefix_measurable (spec : NetworkSpec L T) (m : ℕ) :
    Measurable (fun bHist : TransferSchedule L T ↦ projPrefix spec bHist m) := by
  induction m with
  | zero =>
    simp [projPrefix]
  | succ t ih =>
    by_cases ht : t < T
    · simp only [projPrefix, ht, dite_true]
      let tFin : Fin T := ⟨t, ht⟩
      have hrem : ∀ i : Fin L, Measurable (fun bHist ↦
          max (remCap spec (projPrefix spec bHist t) t i) 0) := by
        intro i
        refine Measurable.max ?_ measurable_const
        refine Measurable.sub measurable_const ?_
        refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
        simp only [secondmentState_def]
        refine Finset.measurable_sum _ fun k₀ _ ↦ ?_
        split_ifs
        · exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply k₀).comp ih)))
        · exact measurable_const
      have hToday : Measurable (fun bHist : TransferSchedule L T ↦
          fun i j ↦
            let c := if i = j then 0 else max (bHist tFin i j) 0
            let r := max (remCap spec (projPrefix spec bHist t) t i) 0
            let s := ∑ j', (if i = j' then 0 else max (bHist tFin i j') 0)
            if s ≤ r then c else (r / s) * c) := by
        rw [measurable_pi_iff]; intro i
        rw [measurable_pi_iff]; intro j
        have hc : Measurable (fun bHist : TransferSchedule L T ↦
            if i = j then 0 else max (bHist tFin i j) 0) := by
          split_ifs
          · exact measurable_const
          · exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
              (measurable_pi_apply tFin))).max measurable_const)
        have hs : Measurable (fun bHist : TransferSchedule L T ↦
            ∑ j', (if i = j' then 0 else max (bHist tFin i j') 0)) := by
          refine Finset.measurable_sum _ fun j' _ ↦ ?_
          split_ifs
          · exact measurable_const
          · exact (((measurable_pi_apply j').comp ((measurable_pi_apply i).comp
              (measurable_pi_apply tFin))).max measurable_const)
        exact Measurable.ite (measurableSet_le hs (hrem i)) hc (((hrem i).div hs).mul hc)
      exact (measurable_scheduleUpdate tFin).comp (hToday.prodMk ih)
    · simp only [projPrefix, ht, dite_false]
      exact ih

lemma projPrefix_isPrefixStepFeasible (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i) (bHist : TransferSchedule L T) :
    ∀ m ≤ T, IsPrefixStepFeasible spec (projPrefix spec bHist m) m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact isPrefixStepFeasible_zero spec _
  | succ t ih =>
    intro hm
    have ht : t < T := by omega
    have hprev := ih (by omega)
    simp only [projPrefix, ht, dite_true]
    refine isPrefixStepFeasible_scheduleUpdate ht hprev ?_
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      let c : Fin L → Fin L → ℝ := fun i' j' ↦ if i' = j' then 0 else max (bHist ⟨t, ht⟩ i' j') 0
      have hc0 : ∀ j', 0 ≤ c i j' := fun j' ↦ by
        dsimp [c]; split_ifs <;> [exact le_rfl; exact le_max_right _ _]
      change 0 ≤ if (∑ j', c i j') ≤ max (remCap spec (projPrefix spec bHist t) t i) 0
          then c i j else (max (remCap spec (projPrefix spec bHist t) t i) 0 / ∑ j', c i j') * c i j
      split_ifs
      · exact hc0 j
      · exact mul_nonneg (div_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j' _ ↦ hc0 j'))
          (hc0 j)
    · dsimp only
      simp
    · dsimp only
      have hr : max (remCap spec (projPrefix spec bHist t) t i) 0 =
          remCap spec (projPrefix spec bHist t) t i :=
        max_eq_left (remCap_nonneg_of_prefix hK (by omega) hprev i)
      rw [hr]
      by_cases hs : (∑ j', if i = j' then 0 else max (bHist ⟨t, ht⟩ i j') 0) ≤
          remCap spec (projPrefix spec bHist t) t i
      · simp only [hs, ite_true]
        exact hs
      · have hspos : 0 < ∑ j', if i = j' then 0 else max (bHist ⟨t, ht⟩ i j') 0 := by
          have hr0 := remCap_nonneg_of_prefix hK (by omega) hprev i
          linarith
        simp only [hs, ite_false]
        rw [← Finset.mul_sum, div_mul_cancel₀ _ (ne_of_gt hspos)]
        rfl

lemma projPrefix_eq_of_isPrefixStepFeasible (spec : NetworkSpec L T)
    (hK : ∀ i, 0 ≤ spec.capacity i) {bHist : TransferSchedule L T} :
    ∀ m ≤ T, IsPrefixStepFeasible spec bHist m →
      ∀ s : Fin T, s.1 < m → projPrefix spec bHist m s = bHist s := by
  intro m
  induction m with
  | zero =>
    intro _ _ s hs
    omega
  | succ t ih =>
    intro hm hb s hs
    have ht : t < T := by omega
    have hprev_feas : IsPrefixStepFeasible spec bHist t := isPrefixStepFeasible_mono (by omega) hb
    have ih_eq := ih (by omega) hprev_feas
    simp only [projPrefix, ht, dite_true, scheduleUpdate_def]
    by_cases hst : s = ⟨t, ht⟩
    · subst hst
      simp only [ite_true]
      have ht_feas := hb ⟨t, ht⟩ (by simp)
      have hrem_eq : remCap spec (projPrefix spec bHist t) t = remCap spec bHist t := by
        ext i
        simp only [remCap]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact secondmentState_eq_of_lt spec t ih_eq i j k
      ext i j
      rw [hrem_eq]
      have hrem0 : 0 ≤ remCap spec bHist t i := remCap_nonneg_of_prefix hK (by omega) hprev_feas i
      rw [max_eq_left hrem0]
      have hc_eq : ∀ j',
          (if i = j' then 0 else max (bHist ⟨t, ht⟩ i j') 0) = bHist ⟨t, ht⟩ i j' := by
        intro j'
        by_cases hij : i = j'
        · subst hij; simp [ht_feas.2.1 i]
        · simp [hij, max_eq_left (ht_feas.1 i j')]
      simp only [hc_eq]
      have hle : ∑ j', bHist ⟨t, ht⟩ i j' ≤ remCap spec bHist t i := ht_feas.2.2 i
      simp [hle]
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      simp only [hst, ite_false]
      exact ih_eq s (by omega)

/-! ### 3. Distances, Prefix Invariance, Lipschitz Bounds, and Measurability -/

/-- `ℓ₁` distance between two one-day transfer matrices. -/
noncomputable def stepDist (u₁ u₂ : Fin L → Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, |u₁ i j - u₂ i j|

/-- Definitional unfolding lemma for `stepDist`. -/
lemma stepDist_def (u₁ u₂ : Fin L → Fin L → ℝ) :
    stepDist u₁ u₂ = ∑ i : Fin L, ∑ j : Fin L, |u₁ i j - u₂ i j| := by
  rw [stepDist]

lemma stepDist_nonneg (u₁ u₂ : Fin L → Fin L → ℝ) : 0 ≤ stepDist u₁ u₂ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma abs_sub_le_stepDist (u₁ u₂ : Fin L → Fin L → ℝ) (i j : Fin L) :
    |u₁ i j - u₂ i j| ≤ stepDist u₁ u₂ := by
  have h1 : |u₁ i j - u₂ i j| ≤ ∑ j' : Fin L, |u₁ i j' - u₂ i j'| :=
    Finset.single_le_sum (f := fun j' ↦ |u₁ i j' - u₂ i j'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin L, |u₁ i j' - u₂ i j'|) ≤
      ∑ i' : Fin L, ∑ j' : Fin L, |u₁ i' j' - u₂ i' j'| :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin L, |u₁ i' j' - u₂ i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact h1.trans h2

lemma continuous_stepDist_right (u₀ : Fin L → Fin L → ℝ) :
    Continuous (fun u : Fin L → Fin L → ℝ ↦ stepDist u u₀) := by
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hcoord : Continuous (fun u : Fin L → Fin L → ℝ ↦ u i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hcoord.sub continuous_const).abs

/-- Cumulative prefix `ℓ₁` distance between deployment schedules up to day `t - 1`. -/
noncomputable def prefixDist (t : ℕ) (b₁ b₂ : TransferSchedule L T) : ℝ :=
  ∑ s : Fin T, if s.1 < t then stepDist (b₁ s) (b₂ s) else 0

/-- Definitional unfolding lemma for `prefixDist`. -/
lemma prefixDist_def (t : ℕ) (b₁ b₂ : TransferSchedule L T) :
    prefixDist t b₁ b₂ = ∑ s : Fin T, if s.1 < t then stepDist (b₁ s) (b₂ s) else 0 := by
  rw [prefixDist]

lemma prefixDist_nonneg (t : ℕ) (b₁ b₂ : TransferSchedule L T) : 0 ≤ prefixDist t b₁ b₂ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact stepDist_nonneg _ _; exact le_rfl]

lemma prefixDist_zero (b₁ b₂ : TransferSchedule L T) :
    prefixDist (L := L) (T := T) 0 b₁ b₂ = 0 := by
  simp [prefixDist]

lemma abs_sub_le_prefixDist {t : ℕ} {b₁ b₂ : TransferSchedule L T}
    {s : Fin T} (hs : s.1 < t) (i j : Fin L) :
    |b₁ s i j - b₂ s i j| ≤ prefixDist t b₁ b₂ := by
  refine (abs_sub_le_stepDist (b₁ s) (b₂ s) i j).trans ?_
  have hmem := Finset.single_le_sum
    (f := fun s' : Fin T ↦ if s'.1 < t then stepDist (b₁ s') (b₂ s') else 0)
    (fun s' _ ↦ by split_ifs <;> [exact stepDist_nonneg _ _; exact le_rfl]) (Finset.mem_univ s)
  rw [← prefixDist] at hmem
  simpa only [hs, ite_true] using hmem

lemma prefixDist_scheduleUpdate {t : ℕ} (ht : t < T)
    (d₁ d₂ : Fin L → Fin L → ℝ) (b₁ b₂ : TransferSchedule L T) :
    prefixDist (t + 1) (scheduleUpdate ⟨t, ht⟩ d₁ b₁) (scheduleUpdate ⟨t, ht⟩ d₂ b₂) =
      prefixDist t b₁ b₂ + stepDist d₁ d₂ := by
  let tFin : Fin T := ⟨t, ht⟩
  simp only [prefixDist]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
  have ht0 : (if tFin.1 < t + 1 then stepDist (scheduleUpdate tFin d₁ b₁ tFin)
      (scheduleUpdate tFin d₂ b₂ tFin) else 0) = stepDist d₁ d₂ := by
    simp [tFin, scheduleUpdate_def]
  rw [ht0, add_comm]
  congr 1
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
  have hfalse : (if tFin.1 < t then stepDist (b₁ tFin) (b₂ tFin) else 0) = 0 := by
    simp [tFin]
  rw [hfalse, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hne : s ≠ tFin := (Finset.mem_erase.mp hs).1
  have hne1 : s.1 ≠ t := fun h ↦ hne (Fin.ext h)
  have hcond : s.1 < t + 1 ↔ s.1 < t := by omega
  have hne' : s ≠ ⟨t, ht⟩ := hne
  simp only [scheduleUpdate_def, hne', ite_false, hcond]

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]
  constructor <;> cases le_total x 0 <;> cases le_total y 0 <;> simp_all <;>
    linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_secondmentState_sub_le (spec : NetworkSpec L T)
    (b₁ b₂ : TransferSchedule L T) (t : ℕ) (i j : Fin L) (k : ℕ) :
    |secondmentState spec b₁ t i j k - secondmentState spec b₂ t i j k| ≤ prefixDist t b₁ b₂ := by
  rw [secondmentState_def, secondmentState_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [prefixDist]
  refine Finset.sum_le_sum fun k₀ _ ↦ ?_
  by_cases hk : k₀.1 < t
  · simp only [hk, ite_true, true_and]
    split_ifs
    · exact abs_sub_le_stepDist (b₁ k₀) (b₂ k₀) i j
    · simp [stepDist_nonneg]
  · simp only [hk, ite_false, false_and, sub_self, abs_zero, le_refl]

private lemma abs_remCap_sub_le (spec : NetworkSpec L T)
    (b₁ b₂ : TransferSchedule L T) (t : ℕ) (i : Fin L) :
    |remCap spec b₁ t i - remCap spec b₂ t i| ≤
      (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
  have hsub : remCap spec b₁ t i - remCap spec b₂ t i =
      -(∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        (secondmentState spec b₁ t i j k - secondmentState spec b₂ t i j k)) := by
    simp only [remCap, Finset.sum_sub_distrib]
    ring
  rw [hsub, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin L, |∑ k ∈ Finset.Ico 1 (maxMinStay spec),
        (secondmentState spec b₁ t i j k - secondmentState spec b₂ t i j k)|
      ≤ ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          |secondmentState spec b₁ t i j k - secondmentState spec b₂ t i j k| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin L, ∑ _k ∈ Finset.Ico 1 (maxMinStay spec), prefixDist t b₁ b₂ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          abs_secondmentState_sub_le spec b₁ b₂ t i j k
    _ ≤ (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
        have hcard : (Finset.Ico 1 (maxMinStay spec)).card ≤ maxMinStay spec := by
          rw [Nat.card_Ico]; omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (prefixDist_nonneg t b₁ b₂))
          (Nat.cast_nonneg _)

private lemma stepDist_scaleStep_hist_le (spec : NetworkSpec L T)
    (b₁ b₂ : TransferSchedule L T) (t : ℕ) {u : Fin L → Fin L → ℝ} (hu : u ∈ unitSimplexStep L) :
    stepDist (scaleStep spec b₁ t u) (scaleStep spec b₂ t u) ≤
      (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
  have hu_le : ∀ i j, |u i j| ≤ 1 := fun i j ↦ by
    rw [abs_of_nonneg (hu.1 i j)]
    exact (Finset.single_le_sum (fun j' _ ↦ hu.1 i j') (Finset.mem_univ j)).trans (hu.2.2 i)
  rw [stepDist]
  calc ∑ i : Fin L, ∑ j : Fin L, |scaleStep spec b₁ t u i j - scaleStep spec b₂ t u i j|
      ≤ ∑ i : Fin L, ∑ j : Fin L,
          ((L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [scaleStep]
        rw [← sub_mul, abs_mul]
        calc |max (remCap spec b₁ t i) 0 - max (remCap spec b₂ t i) 0| * |u i j|
            ≤ |remCap spec b₁ t i - remCap spec b₂ t i| * 1 :=
              mul_le_mul (abs_max_zero_sub_le _ _) (hu_le i j) (abs_nonneg _) (abs_nonneg _)
          _ = |remCap spec b₁ t i - remCap spec b₂ t i| := mul_one _
          _ ≤ (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ :=
              abs_remCap_sub_le spec b₁ b₂ t i
    _ = (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma stepDist_scaleStep_u_le (spec : NetworkSpec L T)
    (bHist : TransferSchedule L T) (t : ℕ) (u₁ u₂ : Fin L → Fin L → ℝ) :
    stepDist (scaleStep spec bHist t u₁) (scaleStep spec bHist t u₂) ≤
      (∑ i : Fin L, max (remCap spec bHist t i) 0) * stepDist u₁ u₂ := by
  rw [stepDist, stepDist, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp [scaleStep]
  rw [← mul_sub, abs_mul, abs_of_nonneg (le_max_right _ _)]
  have hrem : max (remCap spec bHist t i) 0 ≤ ∑ i' : Fin L, max (remCap spec bHist t i') 0 :=
    Finset.single_le_sum (f := fun i' ↦ max (remCap spec bHist t i') 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right hrem (abs_nonneg _)

/-- Daily deployment-cost Lipschitz constant with respect to `prefixDist`. -/
@[expose] noncomputable def dailyLipConst (spec : NetworkSpec L T) (tFin : Fin T) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L,
    (|emergencyUnitCost spec tFin i j| + |cancelAdjUnitCost spec tFin i j|)) +
  ∑ i : Fin L, 2 * |spec.shortageCost tFin i|

/-- Definitional unfolding lemma for `dailyLipConst`. -/
lemma dailyLipConst_def (spec : NetworkSpec L T) (tFin : Fin T) :
    dailyLipConst spec tFin =
      (∑ i : Fin L, ∑ j : Fin L,
        (|emergencyUnitCost spec tFin i j| + |cancelAdjUnitCost spec tFin i j|)) +
      ∑ i : Fin L, 2 * |spec.shortageCost tFin i| := rfl

lemma dailyLipConst_nonneg (spec : NetworkSpec L T) (tFin : Fin T) :
    0 ≤ dailyLipConst spec tFin := by
  rw [dailyLipConst_def spec]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (abs_nonneg _))

lemma abs_dailyDeployCost_sub_le (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (b₁ b₂ : TransferSchedule L T) (ξ : DemandMatrix L T) (tFin : Fin T) :
    |dailyDeployCost spec a b₁ ξ tFin - dailyDeployCost spec a b₂ ξ tFin| ≤
      dailyLipConst spec tFin * prefixDist (tFin.1 + 1) b₁ b₂ := by
  rw [dailyDeployCost_def, dailyDeployCost_def, dailyLipConst, add_mul]
  have hdiff :
      (∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec tFin i j * max (b₁ tFin i j - a tFin i j) 0 +
          cancelAdjUnitCost spec tFin i j * max (a tFin i j - b₁ tFin i j) 0) +
        ∑ i : Fin L, spec.shortageCost tFin i * max (staffingImbalance spec b₁ ξ tFin i) 0) -
      (∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec tFin i j * max (b₂ tFin i j - a tFin i j) 0 +
          cancelAdjUnitCost spec tFin i j * max (a tFin i j - b₂ tFin i j) 0) +
        ∑ i : Fin L, spec.shortageCost tFin i * max (staffingImbalance spec b₂ ξ tFin i) 0) =
      (∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec tFin i j *
            (max (b₁ tFin i j - a tFin i j) 0 - max (b₂ tFin i j - a tFin i j) 0) +
          cancelAdjUnitCost spec tFin i j *
            (max (a tFin i j - b₁ tFin i j) 0 - max (a tFin i j - b₂ tFin i j) 0))) +
      ∑ i : Fin L, spec.shortageCost tFin i *
        (max (staffingImbalance spec b₁ ξ tFin i) 0 -
          max (staffingImbalance spec b₂ ξ tFin i) 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
    abel
  rw [hdiff]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 : |emergencyUnitCost spec tFin i j *
        (max (b₁ tFin i j - a tFin i j) 0 - max (b₂ tFin i j - a tFin i j) 0)| ≤
        |emergencyUnitCost spec tFin i j| * prefixDist (tFin.1 + 1) b₁ b₂ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |max (b₁ tFin i j - a tFin i j) 0 - max (b₂ tFin i j - a tFin i j) 0|
          ≤ |(b₁ tFin i j - a tFin i j) - (b₂ tFin i j - a tFin i j)| :=
            abs_max_zero_sub_le _ _
        _ = |b₁ tFin i j - b₂ tFin i j| := by ring_nf
        _ ≤ prefixDist (tFin.1 + 1) b₁ b₂ := abs_sub_le_prefixDist (by omega) i j
    have h2 : |cancelAdjUnitCost spec tFin i j *
        (max (a tFin i j - b₁ tFin i j) 0 - max (a tFin i j - b₂ tFin i j) 0)| ≤
        |cancelAdjUnitCost spec tFin i j| * prefixDist (tFin.1 + 1) b₁ b₂ := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |max (a tFin i j - b₁ tFin i j) 0 - max (a tFin i j - b₂ tFin i j) 0|
          ≤ |(a tFin i j - b₁ tFin i j) - (a tFin i j - b₂ tFin i j)| :=
            abs_max_zero_sub_le _ _
        _ = |-(b₁ tFin i j - b₂ tFin i j)| := by ring_nf
        _ = |b₁ tFin i j - b₂ tFin i j| := abs_neg _
        _ ≤ prefixDist (tFin.1 + 1) b₁ b₂ := abs_sub_le_prefixDist (by omega) i j
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, mul_assoc (2 : ℝ), mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_max_zero_sub_le _ _).trans ?_
    have himb : staffingImbalance spec b₁ ξ tFin i - staffingImbalance spec b₂ ξ tFin i =
        (activeOut spec b₁ tFin i - activeOut spec b₂ tFin i) -
          (activeIn spec b₁ tFin i - activeIn spec b₂ tFin i) := by
      simp only [staffingImbalance_def]; ring
    rw [himb]
    have hOut : |activeOut spec b₁ tFin i - activeOut spec b₂ tFin i| ≤
        prefixDist (tFin.1 + 1) b₁ b₂ := by
      rw [activeOut_def, activeOut_def]
      simp_rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hswap : ∀ j : Fin L, |∑ k ∈ activeWindow (spec.minStay i j) tFin,
          (b₁ k i j - b₂ k i j)| ≤
          ∑ k : Fin T, if k.1 < tFin.1 + 1 then |b₁ k i j - b₂ k i j| else 0 := by
        intro j
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ activeWindow (spec.minStay i j) tFin, |b₁ k i j - b₂ k i j|
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.1 < tFin.1 + 1),
                |b₁ k i j - b₂ k i j| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hle := activeWindow_le hk
              exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hle)
          _ = ∑ k : Fin T, if k.1 < tFin.1 + 1 then |b₁ k i j - b₂ k i j| else 0 := by
              rw [Finset.sum_filter]
      calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay i j) tFin, (b₁ k i j - b₂ k i j)|
          ≤ ∑ j : Fin L, ∑ k : Fin T,
              if k.1 < tFin.1 + 1 then |b₁ k i j - b₂ k i j| else 0 :=
            Finset.sum_le_sum fun j _ ↦ hswap j
        _ = ∑ k : Fin T, if k.1 < tFin.1 + 1 then
              ∑ j : Fin L, |b₁ k i j - b₂ k i j| else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ ≤ prefixDist (tFin.1 + 1) b₁ b₂ := by
            rw [prefixDist]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs
            · exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin L, |b₁ k i' j - b₂ k i' j|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            · exact le_rfl
    have hIn : |activeIn spec b₁ tFin i - activeIn spec b₂ tFin i| ≤
        prefixDist (tFin.1 + 1) b₁ b₂ := by
      rw [activeIn_def, activeIn_def]
      simp_rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hswap : ∀ j : Fin L, |∑ k ∈ activeWindow (spec.minStay j i) tFin,
          (b₁ k j i - b₂ k j i)| ≤
          ∑ k : Fin T, if k.1 < tFin.1 + 1 then |b₁ k j i - b₂ k j i| else 0 := by
        intro j
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ activeWindow (spec.minStay j i) tFin, |b₁ k j i - b₂ k j i|
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.1 < tFin.1 + 1),
                |b₁ k j i - b₂ k j i| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (activeWindow_le hk))
          _ = ∑ k : Fin T, if k.1 < tFin.1 + 1 then |b₁ k j i - b₂ k j i| else 0 := by
              rw [Finset.sum_filter]
      calc ∑ j : Fin L, |∑ k ∈ activeWindow (spec.minStay j i) tFin, (b₁ k j i - b₂ k j i)|
          ≤ ∑ j : Fin L, ∑ k : Fin T,
              if k.1 < tFin.1 + 1 then |b₁ k j i - b₂ k j i| else 0 :=
            Finset.sum_le_sum fun j _ ↦ hswap j
        _ = ∑ k : Fin T, if k.1 < tFin.1 + 1 then
              ∑ j : Fin L, |b₁ k j i - b₂ k j i| else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ ≤ prefixDist (tFin.1 + 1) b₁ b₂ := by
            rw [prefixDist]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs
            · refine Finset.sum_le_sum fun j _ ↦ ?_
              exact Finset.single_le_sum (f := fun i' ↦ |b₁ k j i' - b₂ k j i'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            · exact le_rfl
    have hsub := abs_sub (activeOut spec b₁ tFin i - activeOut spec b₂ tFin i)
      (activeIn spec b₁ tFin i - activeIn spec b₂ tFin i)
    linarith

lemma dpRecMeasure_eq_of_prefix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T → ∀ {b₁ b₂ : TransferSchedule L T} {ξ₁ ξ₂ : DemandMatrix L T},
      (∀ s : Fin T, s.1 < t → b₁ s = b₂ s) →
      (∀ s : Fin T, s.1 < t → ξ₁ s = ξ₂ s) →
      dpRecMeasure P spec a ξ t b₁ ξ₁ = dpRecMeasure P spec a ξ t b₂ ξ₂ := by
  intro n
  induction n with
  | zero =>
    intro t ht b₁ b₂ ξ₁ ξ₂ _ _
    subst ht
    simp [dpRecMeasure_terminal]
  | succ n ih =>
    intro t ht b₁ b₂ ξ₁ ξ₂ hb hξ
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    rw [dpRecMeasure_step_eq P spec a ξ ht_lt b₁ ξ₁,
      dpRecMeasure_step_eq P spec a ξ ht_lt b₂ ξ₂]
    dsimp only
    have hpref : demandPrefix t ξ₁ = demandPrefix t ξ₂ := by
      ext s i
      dsimp [demandPrefix]
      split_ifs with hs
      · rw [hξ s hs]
      · rfl
    have hfeas : dpStepFeasibleSet spec b₁ t = dpStepFeasibleSet spec b₂ t := by
      ext bToday
      simp only [mem_dpStepFeasibleSet_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      have hst : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec b₁ t i j k = secondmentState spec b₂ t i j k := fun j k _ ↦
        secondmentState_eq_of_lt spec t hb i j k
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hst j k hk]
    rw [hpref]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξNow ↦ ?_)
    apply congrArg sInf
    rw [hfeas]
    ext v
    simp only [Set.mem_image]
    refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
    have hdc : dailyDeployCost spec a (scheduleUpdate tFin bToday b₁)
        (demandUpdate tFin ξNow ξ₁) tFin =
        dailyDeployCost spec a (scheduleUpdate tFin bToday b₂)
        (demandUpdate tFin ξNow ξ₂) tFin := by
      refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp [demandUpdate_def])
      by_cases hst : s = tFin
      · subst hst; simp [scheduleUpdate_def]
      · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
        have hlt : s.1 < t := lt_of_le_of_ne hs hne
        simp [scheduleUpdate_def, hst, hb s hlt]
    have hdp : dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin bToday b₁)
        (demandUpdate tFin ξNow ξ₁) =
        dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin bToday b₂)
        (demandUpdate tFin ξNow ξ₂) := by
      refine ih (t + 1) (by omega) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · by_cases hst : s = tFin
        · subst hst; simp [scheduleUpdate_def]
        · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
          simp [scheduleUpdate_def, hst, hb s (by omega)]
      · by_cases hst : s = tFin
        · subst hst; simp [demandUpdate_def]
        · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
          simp [demandUpdate_def, hst, hξ s (by omega)]
    rw [hdc, hdp]

private lemma sInf_range_dense_eq {L : ℕ} {uSeq : ℕ → unitSimplexStep L}
    (huSeq : DenseRange uSeq) {f : (Fin L → Fin L → ℝ) → ℝ}
    (hf : ContinuousOn f (unitSimplexStep L)) :
    sInf (f '' unitSimplexStep L) = sInf (Set.range fun m : ℕ ↦ f (uSeq m).1) := by
  have hcomp : IsCompact (f '' unitSimplexStep L) :=
    (isCompact_unitSimplexStep L).image_of_continuousOn hf
  have hbdd : BddBelow (f '' unitSimplexStep L) := hcomp.bddBelow
  have hsub : (Set.range fun m : ℕ ↦ f (uSeq m).1) ⊆ f '' unitSimplexStep L := by
    rintro _ ⟨m, rfl⟩
    exact ⟨(uSeq m).1, (uSeq m).2, rfl⟩
  have hne : (Set.range fun m : ℕ ↦ f (uSeq m).1).Nonempty := ⟨f (uSeq 0).1, ⟨0, rfl⟩⟩
  refine le_antisymm (csInf_le_csInf hbdd hne hsub) ?_
  refine le_csInf ⟨f 0, 0, zero_mem_unitSimplexStep L, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous (fun y : unitSimplexStep L ↦ f y.1) :=
    hf.comp_continuous continuous_subtype_val fun y ↦ y.2
  have hmem : {y : unitSimplexStep L | f y.1 < f u + ε} ∈ nhds (⟨u, hu⟩ : unitSimplexStep L) :=
    hcont.continuousAt (Iio_mem_nhds (lt_add_of_pos_right (f u) hε))
  rcases mem_closure_iff_nhds.mp (huSeq ⟨u, hu⟩) _ hmem with ⟨_, hm, m, rfl⟩
  have hle : sInf (Set.range fun k : ℕ ↦ f (uSeq k).1) ≤ f (uSeq m).1 :=
    csInf_le (hbdd.mono hsub) ⟨m, rfl⟩
  exact hle.trans (le_of_lt hm)

lemma abs_sInf_sub_sInf_le {U : Type*} {S : Set U} (hSne : S.Nonempty)
    {g₁ g₂ : U → ℝ} (hbdd₁ : BddBelow (g₁ '' S)) (hbdd₂ : BddBelow (g₂ '' S))
    {M : ℝ} (hdiff : ∀ u ∈ S, |g₁ u - g₂ u| ≤ M) :
    |sInf (g₁ '' S) - sInf (g₂ '' S)| ≤ M := by
  have h1 : sInf (g₁ '' S) - M ≤ sInf (g₂ '' S) := by
    refine le_csInf (hSne.image g₂) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := csInf_le hbdd₁ (Set.mem_image_of_mem g₁ hu)
    linarith [(abs_le.mp (hdiff u hu)).2]
  have h2 : sInf (g₂ '' S) - M ≤ sInf (g₁ '' S) := by
    refine le_csInf (hSne.image g₁) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle := csInf_le hbdd₂ (Set.mem_image_of_mem g₂ hu)
    linarith [(abs_le.mp (hdiff u hu)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_integral_sub_integral_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h₁ h₂ : α → ℝ}
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ x, |h₁ x - h₂ x| ≤ M) :
    |∫ x, h₁ x ∂μ - ∫ x, h₂ x ∂μ| ≤ M := by
  have hint_iff : Integrable h₁ μ ↔ Integrable h₂ μ := by
    constructor
    · intro h1
      refine (h1.norm.add (integrable_const M)).mono' hm₂.aestronglyMeasurable ?_
      filter_upwards with x
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
      have hd := abs_le.mp (hdiff x)
      exact ⟨by linarith [neg_abs_le (h₁ x), hd.2], by linarith [le_abs_self (h₁ x), hd.1]⟩
    · intro h2
      refine (h2.norm.add (integrable_const M)).mono' hm₁.aestronglyMeasurable ?_
      filter_upwards with x
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
      have hd := abs_le.mp (hdiff x)
      exact ⟨by linarith [neg_abs_le (h₂ x), hd.1], by linarith [le_abs_self (h₂ x), hd.2]⟩
  rcases Classical.em (Integrable h₁ μ) with h1 | h1
  · have h2 : Integrable h₂ μ := hint_iff.mp h1
    rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x, ‖h₁ x - h₂ x‖ ∂μ ≤ ∫ _x, M ∂μ := by
          refine integral_mono (h1.sub h2).norm (integrable_const M) fun x ↦ ?_
          simpa [Real.norm_eq_abs] using hdiff x
      _ = M := by simp
  · have h2 : ¬ Integrable h₂ μ := fun h ↦ h1 (hint_iff.mpr h)
    rw [integral_undef h1, integral_undef h2, sub_zero, abs_zero]
    exact hM

/-- Single-step Bellman summand: day-`t` deployment cost plus day-`t + 1` cost-to-go. -/
@[expose] noncomputable def dpStepTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T)
    (bToday : Fin L → Fin L → ℝ) (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) : ℝ :=
  let tFin : Fin T := ⟨t, ht⟩
  dailyDeployCost spec a (scheduleUpdate tFin bToday bHist) (demandUpdate tFin ξNow ξHist) tFin +
    dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin bToday bHist)
      (demandUpdate tFin ξNow ξHist)

/-- Definitional unfolding lemma for `dpStepTerm`. -/
lemma dpStepTerm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T)
    (bToday : Fin L → Fin L → ℝ) (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    dpStepTerm P spec a ξ t ht bHist bToday ξHist ξNow =
      dailyDeployCost spec a (scheduleUpdate ⟨t, ht⟩ bToday bHist)
        (demandUpdate ⟨t, ht⟩ ξNow ξHist) ⟨t, ht⟩ +
      dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate ⟨t, ht⟩ bToday bHist)
        (demandUpdate ⟨t, ht⟩ ξNow ξHist) := rfl

/-- Single-step Bellman infimum over day-`t` feasible deployments. -/
@[expose] noncomputable def dpStepInf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) : ℝ :=
  sInf ((fun bToday ↦ dpStepTerm P spec a ξ t ht bHist bToday ξHist ξNow) ''
    dpStepFeasibleSet spec bHist t)

/-- Definitional unfolding lemma for `dpStepInf`. -/
lemma dpStepInf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T) (bHist : TransferSchedule L T)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    dpStepInf P spec a ξ t ht bHist ξHist ξNow =
      sInf ((fun bToday ↦ dpStepTerm P spec a ξ t ht bHist bToday ξHist ξNow) ''
        dpStepFeasibleSet spec bHist t) := rfl

lemma dpStepTerm_continuousOn_of_lip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T)
    {C_next : ℝ} (hCnext0 : 0 ≤ C_next)
    (hLip_next : ∀ b₁ b₂, IsPrefixStepFeasible spec b₁ (t + 1) →
      IsPrefixStepFeasible spec b₂ (t + 1) → ∀ ξHist,
      |dpRecMeasure P spec a ξ (t + 1) b₁ ξHist - dpRecMeasure P spec a ξ (t + 1) b₂ ξHist| ≤
        C_next * prefixDist (t + 1) b₁ b₂)
    {bHist : TransferSchedule L T} (hbHist : IsPrefixStepFeasible spec bHist t)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    ContinuousOn (fun u : Fin L → Fin L → ℝ ↦
      dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) ξHist ξNow)
      (unitSimplexStep L) := by
  intro u₀ hu₀
  let tFin : Fin T := ⟨t, ht⟩
  let K_u : ℝ := (dailyLipConst spec tFin + C_next) * ∑ i : Fin L, max (remCap spec bHist t i) 0
  have hcap : ∀ i, 0 ≤ remCap spec bHist t i := remCap_nonneg_of_prefix hK (by omega) hbHist
  have hbound : ∀ u ∈ unitSimplexStep L,
      |dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) ξHist ξNow -
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u₀) ξHist ξNow| ≤
        K_u * stepDist u u₀ := by
    intro u hu
    have hmem_u : scaleStep spec bHist t u ∈ dpStepFeasibleSet spec bHist t := by
      rw [← scaleStep_image_eq_dpStepFeasibleSet spec bHist t hcap]
      exact ⟨u, hu, rfl⟩
    have hmem_u₀ : scaleStep spec bHist t u₀ ∈ dpStepFeasibleSet spec bHist t := by
      rw [← scaleStep_image_eq_dpStepFeasibleSet spec bHist t hcap]
      exact ⟨u₀, hu₀, rfl⟩
    have hb₁ := isPrefixStepFeasible_scheduleUpdate ht hbHist hmem_u
    have hb₂ := isPrefixStepFeasible_scheduleUpdate ht hbHist hmem_u₀
    let bNext₁ := scheduleUpdate tFin (scaleStep spec bHist t u) bHist
    let bNext₂ := scheduleUpdate tFin (scaleStep spec bHist t u₀) bHist
    let ξNext := demandUpdate tFin ξNow ξHist
    have hdist : prefixDist (t + 1) bNext₁ bNext₂ =
        stepDist (scaleStep spec bHist t u) (scaleStep spec bHist t u₀) := by
      have hself : prefixDist t bHist bHist = 0 := by
        simp only [prefixDist]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs
        · simp [stepDist]
        · rfl
      rw [prefixDist_scheduleUpdate ht, hself, zero_add]
    have hdc := abs_dailyDeployCost_sub_le spec a bNext₁ bNext₂ ξNext tFin
    have hdp := hLip_next bNext₁ bNext₂ hb₁ hb₂ ξNext
    have hscale := stepDist_scaleStep_u_le spec bHist t u u₀
    have hadd : |dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) ξHist ξNow -
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u₀) ξHist ξNow| ≤
        (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := by
      dsimp only [dpStepTerm]
      have hsplit : (dailyDeployCost spec a bNext₁ ξNext tFin +
          dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext) -
          (dailyDeployCost spec a bNext₂ ξNext tFin +
            dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) =
          (dailyDeployCost spec a bNext₁ ξNext tFin -
            dailyDeployCost spec a bNext₂ ξNext tFin) +
          (dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext -
            dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    calc |dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) ξHist ξNow -
          dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u₀) ξHist ξNow|
        ≤ (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := hadd
      _ = (dailyLipConst spec tFin + C_next) *
            stepDist (scaleStep spec bHist t u) (scaleStep spec bHist t u₀) := by rw [hdist]
      _ ≤ (dailyLipConst spec tFin + C_next) *
            ((∑ i : Fin L, max (remCap spec bHist t i) 0) * stepDist u u₀) :=
          mul_le_mul_of_nonneg_left hscale (add_nonneg (dailyLipConst_nonneg spec tFin) hCnext0)
      _ = K_u * stepDist u u₀ := by ring
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have htend : Filter.Tendsto (fun u ↦ K_u * stepDist u u₀)
      (nhdsWithin u₀ (unitSimplexStep L)) (nhds (K_u * stepDist u₀ u₀)) :=
    ((continuous_const.mul (continuous_stepDist_right u₀)).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hself0 : K_u * stepDist u₀ u₀ = 0 := by simp [stepDist]
  rw [hself0] at htend
  have hfilt : ∀ᶠ u in nhdsWithin u₀ (unitSimplexStep L), K_u * stepDist u u₀ < ε :=
    htend (Iio_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hfilt] with u hu hlt
  rw [Real.dist_eq]
  exact (hbound u hu).trans_lt hlt

lemma dpStepInf_eq_range_of_cont {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T)
    {uSeq : ℕ → unitSimplexStep L} (huSeq : DenseRange uSeq)
    {bHist : TransferSchedule L T} (hbHist : IsPrefixStepFeasible spec bHist t)
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ)
    (hcont : ContinuousOn (fun u : Fin L → Fin L → ℝ ↦
      dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) ξHist ξNow)
      (unitSimplexStep L)) :
    dpStepInf P spec a ξ t ht bHist ξHist ξNow =
      sInf (Set.range fun m : ℕ ↦
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) ξHist ξNow) := by
  have hcap := remCap_nonneg_of_prefix hK (by omega) hbHist
  dsimp only [dpStepInf]
  rw [← scaleStep_image_eq_dpStepFeasibleSet spec bHist t hcap, Set.image_image]
  exact sInf_range_dense_eq huSeq hcont

lemma dpStepInf_measurable_of_cont {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T)
    {uSeq : ℕ → unitSimplexStep L} (huSeq : DenseRange uSeq)
    (hMeas_next : ∀ bHist, IsPrefixStepFeasible spec bHist (t + 1) →
      Measurable (fun ξHist ↦ dpRecMeasure P spec a ξ (t + 1) bHist ξHist))
    {bHist : TransferSchedule L T} (hbHist : IsPrefixStepFeasible spec bHist t)
    (hcont : ∀ p : DemandMatrix L T × (Fin L → ℝ),
      ContinuousOn (fun u : Fin L → Fin L → ℝ ↦
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) p.1 p.2)
        (unitSimplexStep L)) :
    Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
      dpStepInf P spec a ξ t ht bHist p.1 p.2) := by
  let tFin : Fin T := ⟨t, ht⟩
  have hcap := remCap_nonneg_of_prefix hK (by omega) hbHist
  have hg_meas : ∀ m : ℕ, Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
      dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) p.1 p.2) := by
    intro m
    let bNext := scheduleUpdate tFin (scaleStep spec bHist t (uSeq m).1) bHist
    have hbNext : IsPrefixStepFeasible spec bNext (t + 1) :=
      isPrefixStepFeasible_scheduleUpdate ht hbHist
        (by rw [← scaleStep_image_eq_dpStepFeasibleSet spec bHist t hcap]
            exact ⟨(uSeq m).1, (uSeq m).2, rfl⟩)
    have hupd : Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
        demandUpdate tFin p.2 p.1) :=
      (measurable_demandUpdate tFin).comp (measurable_snd.prodMk measurable_fst)
    have hfn : (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) p.1 p.2) =
        fun p ↦ dailyDeployCost spec a bNext (demandUpdate tFin p.2 p.1) tFin +
          dpRecMeasure P spec a ξ (t + 1) bNext (demandUpdate tFin p.2 p.1) := rfl
    rw [hfn]
    refine Measurable.add ?_ ((hMeas_next bNext hbNext).comp hupd)
    exact (measurable_dailyDeployCost_snd spec a bNext tFin).comp hupd
  refine measurable_of_Iio fun c ↦ ?_
  have hset : {p : DemandMatrix L T × (Fin L → ℝ) |
        dpStepInf P spec a ξ t ht bHist p.1 p.2 < c} =
      ⋃ m : ℕ, {p : DemandMatrix L T × (Fin L → ℝ) |
        dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq m).1) p.1 p.2 < c} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [dpStepInf_eq_range_of_cont P spec hK a ξ t ht huSeq hbHist p.1 p.2 (hcont p)]
    constructor
    · intro hlt
      obtain ⟨y, ⟨m, rfl⟩, hym⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      exact ⟨m, hym⟩
    · rintro ⟨m, hm⟩
      have hsub : (Set.range fun k : ℕ ↦
          dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t (uSeq k).1) p.1 p.2) ⊆
          (fun u ↦ dpStepTerm P spec a ξ t ht bHist (scaleStep spec bHist t u) p.1 p.2) ''
            unitSimplexStep L := by
        rintro _ ⟨k, rfl⟩; exact ⟨(uSeq k).1, (uSeq k).2, rfl⟩
      have hbdd :=
        ((isCompact_unitSimplexStep L).image_of_continuousOn (hcont p)).bddBelow.mono hsub
      exact (csInf_le hbdd ⟨m, rfl⟩).trans_lt hm
  change MeasurableSet {p : DemandMatrix L T × (Fin L → ℝ) |
    dpStepInf P spec a ξ t ht bHist p.1 p.2 < c}
  rw [hset]
  exact MeasurableSet.iUnion fun m ↦ measurableSet_lt (hg_meas m) measurable_const

lemma dpRecMeasure_lip_and_meas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ b₁ b₂ : TransferSchedule L T,
          IsPrefixStepFeasible spec b₁ t → IsPrefixStepFeasible spec b₂ t →
          ∀ ξHist : DemandMatrix L T,
            |dpRecMeasure P spec a ξ t b₁ ξHist - dpRecMeasure P spec a ξ t b₂ ξHist| ≤
              C * prefixDist t b₁ b₂) ∧
        (∀ bHist : TransferSchedule L T,
          IsPrefixStepFeasible spec bHist t →
          Measurable (fun ξHist : DemandMatrix L T ↦ dpRecMeasure P spec a ξ t bHist ξHist)) := by
  obtain ⟨uSeq, huSeq⟩ := exists_dense_seq_unitSimplexStep L
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht_eq : t = T := by omega
    subst ht_eq
    refine ⟨0, le_rfl, fun b₁ b₂ _ _ ξHist ↦ ?_, fun bHist _ ↦ ?_⟩
    · rw [dpRecMeasure_terminal, dpRecMeasure_terminal, sub_self, abs_zero, zero_mul]
    · simp only [dpRecMeasure_terminal]
      exact measurable_const
  | succ n ih =>
    intro t ht
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    obtain ⟨C_next, hCnext0, hLip_next, hMeas_next⟩ := ih (t + 1) (by omega)
    let C_step : ℝ := (dailyLipConst spec tFin + C_next) *
      (1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ))
    have hCstep0 : 0 ≤ C_step := mul_nonneg (add_nonneg (dailyLipConst_nonneg spec tFin) hCnext0)
      (by positivity)
    have hcont : ∀ (bHist : TransferSchedule L T), IsPrefixStepFeasible spec bHist t →
        ∀ p : DemandMatrix L T × (Fin L → ℝ),
          ContinuousOn (fun u : Fin L → Fin L → ℝ ↦
            dpStepTerm P spec a ξ t ht_lt bHist (scaleStep spec bHist t u) p.1 p.2)
            (unitSimplexStep L) :=
      fun bHist hbHist p ↦ dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht_lt hCnext0
        hLip_next hbHist p.1 p.2
    have hstep_meas : ∀ (bHist : TransferSchedule L T), IsPrefixStepFeasible spec bHist t →
        Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
          dpStepInf P spec a ξ t ht_lt bHist p.1 p.2) :=
      fun bHist hbHist ↦ dpStepInf_measurable_of_cont P spec hK a ξ t ht_lt huSeq hMeas_next
        hbHist (hcont bHist hbHist)
    have hmeas_cur : ∀ (bHist : TransferSchedule L T), IsPrefixStepFeasible spec bHist t →
        Measurable (fun ξHist : DemandMatrix L T ↦ dpRecMeasure P spec a ξ t bHist ξHist) := by
      intro bHist hbHist
      have hint_sm : StronglyMeasurable (fun x : DemandMatrix L T ↦
          ∫ ξNow : Fin L → ℝ, dpStepInf P spec a ξ t ht_lt bHist x ξNow ∂dpKernel P ξ tFin x) :=
        (hstep_meas bHist hbHist).stronglyMeasurable.integral_condDistrib
      have heq : (fun ξHist : DemandMatrix L T ↦ dpRecMeasure P spec a ξ t bHist ξHist) =
          (fun x : DemandMatrix L T ↦
            ∫ ξNow : Fin L → ℝ, dpStepInf P spec a ξ t ht_lt bHist x ξNow
              ∂dpKernel P ξ tFin x) ∘ demandPrefix t := by
        ext ξHist
        rw [dpRecMeasure_step_eq P spec a ξ ht_lt bHist ξHist, Function.comp_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξNow ↦ ?_)
        dsimp only [dpStepInf]
        apply congrArg sInf
        ext v
        simp only [Set.mem_image]
        refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
        have hdc : dailyDeployCost spec a (scheduleUpdate tFin bToday bHist)
            (demandUpdate tFin ξNow ξHist) tFin =
            dailyDeployCost spec a (scheduleUpdate tFin bToday bHist)
            (demandUpdate tFin ξNow (demandPrefix t ξHist)) tFin :=
          dailyDeployCost_eq_of_prefix a (fun _ _ ↦ rfl) (by simp [demandUpdate_def])
        have hdp : dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin bToday bHist)
            (demandUpdate tFin ξNow ξHist) =
            dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin bToday bHist)
            (demandUpdate tFin ξNow (demandPrefix t ξHist)) := by
          refine dpRecMeasure_eq_of_prefix P spec a ξ (T - (t + 1)) (t + 1) (by omega)
            (fun _ _ ↦ rfl) (fun s hs ↦ ?_)
          by_cases hst : s = tFin
          · subst hst; simp [demandUpdate_def]
          · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
            have hslt : s.1 < t := by omega
            simp [demandUpdate_def, hst, demandPrefix_def, hslt]
        dsimp only [dpStepTerm]
        rw [hdc, hdp]
      rw [heq]
      exact hint_sm.measurable.comp (measurable_demandPrefix t)
    refine ⟨C_step, hCstep0, fun b₁ b₂ hb₁ hb₂ ξHist ↦ ?_, hmeas_cur⟩
    have hstepInf_diff : ∀ ξNow : Fin L → ℝ,
        |dpStepInf P spec a ξ t ht_lt b₁ ξHist ξNow -
          dpStepInf P spec a ξ t ht_lt b₂ ξHist ξNow| ≤ C_step * prefixDist t b₁ b₂ := by
      intro ξNow
      have hcap₁ := remCap_nonneg_of_prefix hK (by omega) hb₁
      have hcap₂ := remCap_nonneg_of_prefix hK (by omega) hb₂
      dsimp only [dpStepInf]
      rw [← scaleStep_image_eq_dpStepFeasibleSet spec b₁ t hcap₁, Set.image_image,
        ← scaleStep_image_eq_dpStepFeasibleSet spec b₂ t hcap₂, Set.image_image]
      refine abs_sInf_sub_sInf_le ⟨0, zero_mem_unitSimplexStep L⟩
        ((isCompact_unitSimplexStep L).image_of_continuousOn
          (hcont b₁ hb₁ (ξHist, ξNow))).bddBelow
        ((isCompact_unitSimplexStep L).image_of_continuousOn
          (hcont b₂ hb₂ (ξHist, ξNow))).bddBelow
        fun u hu ↦ ?_
      have hbNext₁ := isPrefixStepFeasible_scheduleUpdate ht_lt hb₁
        (by rw [← scaleStep_image_eq_dpStepFeasibleSet spec b₁ t hcap₁]; exact ⟨u, hu, rfl⟩)
      have hbNext₂ := isPrefixStepFeasible_scheduleUpdate ht_lt hb₂
        (by rw [← scaleStep_image_eq_dpStepFeasibleSet spec b₂ t hcap₂]; exact ⟨u, hu, rfl⟩)
      let bNext₁ := scheduleUpdate tFin (scaleStep spec b₁ t u) b₁
      let bNext₂ := scheduleUpdate tFin (scaleStep spec b₂ t u) b₂
      let ξNext := demandUpdate tFin ξNow ξHist
      have hdc := abs_dailyDeployCost_sub_le spec a bNext₁ bNext₂ ξNext tFin
      have hdp := hLip_next bNext₁ bNext₂ hbNext₁ hbNext₂ ξNext
      have hdist : prefixDist (t + 1) bNext₁ bNext₂ ≤
          (1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ)) * prefixDist t b₁ b₂ := by
        rw [prefixDist_scheduleUpdate ht_lt]
        have hsc := stepDist_scaleStep_hist_le spec b₁ b₂ t hu
        linarith
      have hadd : |dpStepTerm P spec a ξ t ht_lt b₁ (scaleStep spec b₁ t u) ξHist ξNow -
          dpStepTerm P spec a ξ t ht_lt b₂ (scaleStep spec b₂ t u) ξHist ξNow| ≤
          (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := by
        dsimp only [dpStepTerm]
        have hsplit : (dailyDeployCost spec a bNext₁ ξNext tFin +
            dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext) -
            (dailyDeployCost spec a bNext₂ ξNext tFin +
              dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) =
            (dailyDeployCost spec a bNext₁ ξNext tFin -
              dailyDeployCost spec a bNext₂ ξNext tFin) +
            (dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext -
              dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith)
      calc |dpStepTerm P spec a ξ t ht_lt b₁ (scaleStep spec b₁ t u) ξHist ξNow -
            dpStepTerm P spec a ξ t ht_lt b₂ (scaleStep spec b₂ t u) ξHist ξNow|
          ≤ (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := hadd
        _ ≤ (dailyLipConst spec tFin + C_next) *
              ((1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ)) * prefixDist t b₁ b₂) :=
            mul_le_mul_of_nonneg_left hdist
              (add_nonneg (dailyLipConst_nonneg spec tFin) hCnext0)
        _ = C_step * prefixDist t b₁ b₂ := by dsimp [C_step]; ring
    rw [dpRecMeasure_step_eq P spec a ξ ht_lt b₁ ξHist,
      dpRecMeasure_step_eq P spec a ξ ht_lt b₂ ξHist]
    refine abs_integral_sub_integral_le (dpKernel P ξ tFin (demandPrefix t ξHist))
      ((hstep_meas b₁ hb₁).comp (measurable_const.prodMk measurable_id))
      ((hstep_meas b₂ hb₂).comp (measurable_const.prodMk measurable_id))
      (mul_nonneg hCstep0 (prefixDist_nonneg t b₁ b₂)) hstepInf_diff

end StochasticMeasure

end Papers.arxiv_2509_07387
