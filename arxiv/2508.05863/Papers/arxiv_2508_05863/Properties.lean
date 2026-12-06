module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05863.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties of the Operational Subproblem and Illustrative Example

Formalizes the structural properties of the detailed operational model from Sections 3.3–3.4 and
the illustrative multi-day scheduling example from Appendix Sec. 2 of Legault, Cabral, and Sun
(`arXiv:2508.05863v3`) under standard Lean axioms:

- **General cyclic conservation laws**: weighted battery-level conservation
  `BFEPInstance.sum_w_eq_sum_sub_batteryCap_mul_z`, cyclic fleet-size time invariance
  `BFEPInstance.depotBeb_cyclic_fleet_invariant`, and total time-budget fleet inequality
  `BFEPInstance.depotBeb_cyclic_fleet_sum_le`.
- **Recourse monotonicity (Remark 3.3)**: monotonicity of operational constraints in the strategic
  state and antitonicity of the integer and LP operational value functions.
- **Lack of the integrality property (Remark 3.2)**: an explicit strategically feasible instance
  (`integralityGapXP_strategicFeasible`) with a strict integrality gap
  `operationalLPValue < operationalValue` (see `OperationalIntegralityGap.lean` for Proposition
  7.1).
- **Illustrative operational example (Appendix Sec. 2)**: the six-interval, three-BEB instance,
  its 1-day and 2-day staggered cycles, feasibility of their combined circulation, and the sharp
  bound showing that daily-repeating single-bus schedules require at least four BEBs.

## Main declarations

- `BFEPInstance.IsDepotBebFlow`, `BFEPInstance.sum_w_eq_sum_sub_batteryCap_mul_z`,
  `BFEPInstance.depotBeb_cyclic_fleet_invariant`, `BFEPInstance.depotBeb_cyclic_fleet_sum_le`.
- `BFEPInstance.isOperationalConstraints_mono_state`,
  `BFEPInstance.operationalValue_antitone`, `BFEPInstance.operationalLPValue_antitone`,
  `BFEPInstance.maintCost_mono_state`, `BFEPInstance.periodOperCost_antitone_operational`.
- `integralityGapInst`, `integralityGapXP`, `integralityGapXP_strategicFeasible`,
  `integralityGapLP`, `integralityGapInt`, `integralityGap_lp_lt_ip`,
  `operational_lacks_integrality_property`.
- `exampleOperationalInst`, `exampleXP`, `exampleCycle1`, `exampleCycle2`, `exampleCirculation`,
  `exampleCirculation_feasible`, `example_single_bus_service_le_three`,
  `example_daily_schedules_need_four_buses`.

## Source correspondence

- `main_revision_arxiv.tex:359-361` (Remark 3.2):
  `operational_lacks_integrality_property`, `integralityGapXP_strategicFeasible`,
  `integralityGap_lp_lt_ip` (Proposition 7.1 is formalized in
  `OperationalIntegralityGap.lean`).
- `main_revision_arxiv.tex:363-365` (Remark 3.3):
  `BFEPInstance.operationalValue_antitone`, `BFEPInstance.operationalLPValue_antitone`.
- `main_revision_arxiv.tex:962-975` (Appendix Sec. 2,
  `plots/example_schedules.tex`, `plots/1_bus_schedule.tex`, `plots/2_buses_schedule.tex`):
  `exampleOperationalInst`, `exampleCycle1`, `exampleCycle2`, `exampleCirculation_feasible`,
  `example_single_bus_service_le_three`, `example_daily_schedules_need_four_buses`.
-/

public section

namespace Papers.arxiv_2508_05863

open scoped Papers.arxiv_2508_05863
open scoped BFEPInstance

/-! ### General Cyclic Conservation Laws -/

namespace BFEPInstance

section ConservationLaws

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

private lemma sum_zmod_sub_const {T : ℕ} [NeZero T] (f : ZMod T → ℝ) (c : ZMod T) :
    ∑ t : ZMod T, f (t - c) = ∑ t : ZMod T, f t :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ ↦ rfl)

/-- Flow-balance and cyclic fleet-size constraints for depot BEBs of type `b` on route `r` with
available fleet size `n`. -/
def IsDepotBebFlow (r : R) (b : B) (n : ℕ)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) : Prop :=
  (∀ t : ZMod inst.numIntervals,
    let sb := inst.batteryCap b
    let hpos := inst.batteryCap_pos b
    y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
      (∑ i : I, ∑ k : K, ∑ s' : Fin sb,
        y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
      y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1)) ∧
  (∀ t : ZMod inst.numIntervals, ∀ s : ℕ, (hs1 : 1 ≤ s) → (hs2 : s < inst.batteryCap b) →
    y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
        (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
      y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
  (∀ t : ZMod inst.numIntervals,
    let hpos := inst.batteryCap_pos b
    (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t =
      y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
  ((∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (n : ℝ))

lemma isDepotBebFlow_def (r : R) (b : B) (n : ℕ)
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    inst.IsDepotBebFlow r b n y =
      ((∀ t : ZMod inst.numIntervals,
        let sb := inst.batteryCap b
        let hpos := inst.batteryCap_pos b
        y.w r b ⟨sb - 1, Nat.sub_lt hpos Nat.one_pos⟩ t + y.v r b ⟨sb, Nat.lt_succ_self sb⟩ t =
          (∑ i : I, ∑ k : K, ∑ s' : Fin sb,
            y.z r b i k s' (t - ((inst.chargeTime r b i k s' : ℕ) : ZMod inst.numIntervals))) +
          y.v r b ⟨sb, Nat.lt_succ_self sb⟩ (t - 1)) ∧
      (∀ t : ZMod inst.numIntervals, ∀ s : ℕ, (hs1 : 1 ≤ s) → (hs2 : s < inst.batteryCap b) →
        y.w r b ⟨s - 1, by omega⟩ t + y.v r b ⟨s, by omega⟩ t +
            (∑ i : I, ∑ k : K, y.z r b i k ⟨s, hs2⟩ t) =
          y.w r b ⟨s, hs2⟩ (t - 1) + y.v r b ⟨s, by omega⟩ (t - 1)) ∧
      (∀ t : ZMod inst.numIntervals,
        let hpos := inst.batteryCap_pos b
        (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t =
          y.w r b ⟨0, hpos⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) ∧
      ((∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
        (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
        (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) ≤ (n : ℝ))) := (rfl)

lemma IsOperationalConstraints.isDepotBebFlow {inst : BFEPInstance R B I J K}
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalConstraints p xp y) (r : R) (b : B) :
    inst.IsDepotBebFlow r b (xp.depotBeb r b) y := by
  rw [isOperationalConstraints_def] at hy
  rw [isDepotBebFlow_def]
  exact ⟨hy.2.2.2.1 r b, hy.2.2.2.2.1 r b, hy.2.2.2.2.2.1 r b, hy.2.2.2.2.2.2.1 r b⟩

private lemma sum_w_level_eq_sum_z_le
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} {r : R} {b : B} {n : ℕ}
    (hf : inst.IsDepotBebFlow r b n y) (k : ℕ) (hk : k < inst.batteryCap b) :
    ∑ t : ZMod inst.numIntervals, y.w r b ⟨k, hk⟩ t =
      ∑ s' : Fin (inst.batteryCap b),
        if s'.1 ≤ k then
          ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c s' t
        else 0 := by
  rw [isDepotBebFlow_def] at hf
  induction k with
  | zero =>
    have h0 :
        ∑ t : ZMod inst.numIntervals,
          ((∑ i : I, ∑ c : K, y.z r b i c ⟨0, hk⟩ t) + y.v r b ⟨0, Nat.succ_pos _⟩ t) =
        ∑ t : ZMod inst.numIntervals,
          (y.w r b ⟨0, hk⟩ (t - 1) + y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1)) :=
      Finset.sum_congr rfl fun t _ ↦ hf.2.2.1 t
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_zmod_sub_const (fun t ↦ y.w r b ⟨0, hk⟩ t) 1,
      sum_zmod_sub_const (fun t ↦ y.v r b ⟨0, Nat.succ_pos _⟩ t) 1] at h0
    have hEq :
        ∑ t : ZMod inst.numIntervals, y.w r b ⟨0, hk⟩ t =
          ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c ⟨0, hk⟩ t := by
      linarith
    rw [hEq]
    symm
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro s' _ hne
      have : ¬ s'.1 ≤ 0 := by
        intro hle
        exact hne (Fin.ext (Nat.eq_zero_of_le_zero hle))
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | succ m ih =>
    have hm : m < inst.batteryCap b := Nat.lt_of_succ_lt hk
    have hstep :
        ∑ t : ZMod inst.numIntervals,
          (y.w r b ⟨m, hm⟩ t + y.v r b ⟨m + 1, by omega⟩ t +
            (∑ i : I, ∑ c : K, y.z r b i c ⟨m + 1, hk⟩ t)) =
        ∑ t : ZMod inst.numIntervals,
          (y.w r b ⟨m + 1, hk⟩ (t - 1) + y.v r b ⟨m + 1, by omega⟩ (t - 1)) :=
      Finset.sum_congr rfl fun t _ ↦ hf.2.1 t (m + 1) (Nat.succ_pos m) hk
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_zmod_sub_const (fun t ↦ y.w r b ⟨m + 1, hk⟩ t) 1,
      sum_zmod_sub_const (fun t ↦ y.v r b ⟨m + 1, by omega⟩ t) 1] at hstep
    have hrec :
        ∑ t : ZMod inst.numIntervals, y.w r b ⟨m + 1, hk⟩ t =
          (∑ t : ZMod inst.numIntervals, y.w r b ⟨m, hm⟩ t) +
          ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c ⟨m + 1, hk⟩ t := by
      linarith
    rw [hrec, ih hm]
    have hsplit :
        ∀ s' : Fin (inst.batteryCap b),
          (if s'.1 ≤ m + 1 then
            ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c s' t
          else 0) =
          (if s'.1 ≤ m then
            ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c s' t
          else 0) +
          (if s' = ⟨m + 1, hk⟩ then
            ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ c : K, y.z r b i c s' t
          else 0) := by
      intro s'
      by_cases h1 : s'.1 ≤ m
      · have h2 : s'.1 ≤ m + 1 := Nat.le_succ_of_le h1
        have h3 : s' ≠ ⟨m + 1, hk⟩ := by
          intro h
          have hval : s'.1 = m + 1 := congrArg Fin.val h
          omega
        simp [h1, h2, h3]
      · by_cases h2 : s' = ⟨m + 1, hk⟩
        · subst h2
          simp [h1]
        · have h3 : ¬ s'.1 ≤ m + 1 := by
            intro hle
            have : s'.1 = m + 1 := by omega
            exact h2 (Fin.ext this)
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun s' _ ↦ hsplit s', Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Weighted battery-level conservation law derived from depot BEB flow-balance constraints:
total depot BEB service equals the total battery charge units replenished by charging. -/
theorem sum_w_eq_sum_sub_batteryCap_mul_z_of_flow
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} {r : R} {b : B} {n : ℕ}
    (hf : inst.IsDepotBebFlow r b n y) :
    ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t =
      ∑ s' : Fin (inst.batteryCap b),
        (inst.batteryCap b - s'.1 : ℝ) *
          ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, y.z r b i k s' t := by
  have h1 :
      ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t =
        ∑ s : Fin (inst.batteryCap b), ∑ s' : Fin (inst.batteryCap b),
          if s'.1 ≤ s.1 then
            ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, y.z r b i k s' t
          else 0 :=
    Finset.sum_congr rfl fun s _ ↦ sum_w_level_eq_sum_z_le inst hf s.1 s.2
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun s : Fin (inst.batteryCap b) ↦ s'.1 ≤ s.1).card =
      inst.batteryCap b - s'.1 := by
    have hbij :
        (Finset.univ.filter fun s : Fin (inst.batteryCap b) ↦ s'.1 ≤ s.1).card =
          (Finset.Ico s'.1 (inst.batteryCap b)).card := by
      refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_Ico.mpr ⟨hs, s.2⟩
      · intro s₁ _ s₂ _ h
        exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard, Nat.cast_sub s'.2.le]

/-- Weighted battery-level conservation law from full operational constraints. -/
theorem sum_w_eq_sum_sub_batteryCap_mul_z
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalConstraints p xp y) (r : R) (b : B) :
    ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t =
      ∑ s' : Fin (inst.batteryCap b),
        (inst.batteryCap b - s'.1 : ℝ) *
          ∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, y.z r b i k s' t :=
  sum_w_eq_sum_sub_batteryCap_mul_z_of_flow inst (hy.isDepotBebFlow r b)

private lemma sum_range_shift_sub {T : ℕ} (f : ZMod T → ℝ) (t : ZMod T) (κ : ℕ) (hκ : 0 < κ) :
    (∑ l ∈ Finset.range κ, f (t - (l : ZMod T))) -
      (∑ l ∈ Finset.range κ, f ((t - 1) - (l : ZMod T))) =
    f t - f (t - (κ : ZMod T)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hκ.ne'
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hmatch :
      ∑ l ∈ Finset.range m, f (t - (((l + 1 : ℕ) : ZMod T))) =
        ∑ l ∈ Finset.range m, f ((t - 1) - (l : ZMod T)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    push_cast
    ring
  have hlast : (t - 1) - (m : ZMod T) = t - (((m + 1 : ℕ) : ZMod T)) := by
    push_cast
    ring
  rw [hmatch, hlast]
  simp only [Nat.cast_zero, sub_zero]
  ring

private lemma sum_fin_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (∑ s : Fin (n - 1), f ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le n 1)⟩) +
      f ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ∑ s : Fin n, f s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma sum_fin_split_head {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    f ⟨0, hn⟩ + (∑ s : Fin (n - 1), f ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩) =
      ∑ s : Fin n, f s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ]
  rfl

private lemma sum_fin_split_ends {n : ℕ} (hn : 0 < n) (f : Fin (n + 1) → ℝ) :
    f ⟨0, Nat.succ_pos n⟩ +
      (∑ s : Fin (n - 1), f ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩) +
      f ⟨n, Nat.lt_succ_self n⟩ = ∑ s : Fin (n + 1), f s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : f ⟨0, Nat.succ_pos (k + 1)⟩ = f 0 := rfl
  have hlast : f ⟨k.succ, Nat.lt_succ_self k.succ⟩ = f (Fin.last k).succ := by congr 1
  have hmid :
      (∑ s : Fin (k.succ - 1), f ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩) =
        ∑ i : Fin k, f i.castSucc.succ := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
  rw [h0, hlast, hmid]
  ring

private lemma depotBeb_cyclic_fleet_step
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} {r : R} {b : B} {n : ℕ}
    (hf : inst.IsDepotBebFlow r b n y) (t : ZMod inst.numIntervals) :
    (∑ s : Fin (inst.batteryCap b), y.w r b s t) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
    (∑ s : Fin (inst.batteryCap b), y.w r b s (t - 1)) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s (t - 1)) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s ((t - 1) - ((l : ℕ) : ZMod inst.numIntervals))) := by
  rw [isDepotBebFlow_def] at hf
  have hpos : 0 < inst.batteryCap b := inst.batteryCap_pos b
  have hfull := hf.1 t
  have hzero := hf.2.2.1 t
  have hmid :
      ∑ s : Fin (inst.batteryCap b - 1),
        (y.w r b ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le _ 1)⟩ t +
          y.v r b ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩ t +
          (∑ i : I, ∑ k : K, y.z r b i k ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩ t)) =
      ∑ s : Fin (inst.batteryCap b - 1),
        (y.w r b ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩ (t - 1) +
          y.v r b ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩ (t - 1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simpa [Nat.add_sub_cancel] using
      hf.2.1 t (s.1 + 1) (Nat.succ_pos s.1) (Nat.add_lt_of_lt_sub s.2)
  have hw_lhs :
      y.w r b ⟨inst.batteryCap b - 1, Nat.sub_lt hpos Nat.one_pos⟩ t +
        (∑ s : Fin (inst.batteryCap b - 1),
          y.w r b ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le _ 1)⟩ t) =
      ∑ s : Fin (inst.batteryCap b), y.w r b s t := by
    rw [add_comm]
    exact sum_fin_split_last hpos (fun s ↦ y.w r b s t)
  have hw_rhs :
      (∑ s : Fin (inst.batteryCap b - 1),
          y.w r b ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩ (t - 1)) +
        y.w r b ⟨0, hpos⟩ (t - 1) =
      ∑ s : Fin (inst.batteryCap b), y.w r b s (t - 1) := by
    rw [add_comm]
    exact sum_fin_split_head hpos (fun s ↦ y.w r b s (t - 1))
  have hv_t :
      y.v r b ⟨0, Nat.succ_pos _⟩ t +
        (∑ s : Fin (inst.batteryCap b - 1),
          y.v r b ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩ t) +
        y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ t =
      ∑ s : Fin (inst.batteryCap b + 1), y.v r b s t :=
    sum_fin_split_ends hpos (fun s ↦ y.v r b s t)
  have hv_tm1 :
      y.v r b ⟨0, Nat.succ_pos _⟩ (t - 1) +
        (∑ s : Fin (inst.batteryCap b - 1),
          y.v r b ⟨s.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub s.2)⟩ (t - 1)) +
        y.v r b ⟨inst.batteryCap b, Nat.lt_succ_self _⟩ (t - 1) =
      ∑ s : Fin (inst.batteryCap b + 1), y.v r b s (t - 1) :=
    sum_fin_split_ends hpos (fun s ↦ y.v r b s (t - 1))
  have hz_lhs :
      (∑ s : Fin (inst.batteryCap b - 1),
          ∑ i : I, ∑ k : K, y.z r b i k ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩ t) +
        (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) =
      ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), y.z r b i k s t := by
    have hsum :
        (∑ s : Fin (inst.batteryCap b - 1),
            ∑ i : I, ∑ k : K, y.z r b i k ⟨s.1 + 1, Nat.add_lt_of_lt_sub s.2⟩ t) +
          (∑ i : I, ∑ k : K, y.z r b i k ⟨0, hpos⟩ t) =
        ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, y.z r b i k s t := by
      rw [add_comm]
      exact sum_fin_split_head hpos (fun s ↦ ∑ i : I, ∑ k : K, y.z r b i k s t)
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hz_diff :
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) -
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s ((t - 1) - ((l : ℕ) : ZMod inst.numIntervals))) =
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), y.z r b i k s t) -
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        y.z r b i k s (t - ((inst.chargeTime r b i k s : ℕ) : ZMod inst.numIntervals))) := by
    have hsub :
        ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ((∑ l ∈ Finset.range (inst.chargeTime r b i k s),
              y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) -
           (∑ l ∈ Finset.range (inst.chargeTime r b i k s),
              y.z r b i k s ((t - 1) - ((l : ℕ) : ZMod inst.numIntervals)))) =
        ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          (y.z r b i k s t -
            y.z r b i k s (t - ((inst.chargeTime r b i k s : ℕ) : ZMod inst.numIntervals))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun s _ ↦
          sum_range_shift_sub (fun u ↦ y.z r b i k s u) t (inst.chargeTime r b i k s)
            (inst.chargeTime_pos r b i k s)
    simp only [Finset.sum_sub_distrib] at hsub
    exact hsub
  simp only [Finset.sum_add_distrib] at hmid
  linarith

/-- Cyclic time invariance of active depot BEBs (in service, idling, or charging) from depot BEB
flow-balance constraints. -/
theorem depotBeb_cyclic_fleet_invariant_of_flow
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} {r : R} {b : B} {n : ℕ}
    (hf : inst.IsDepotBebFlow r b n y) (t : ZMod inst.numIntervals) :
    (∑ s : Fin (inst.batteryCap b), y.w r b s t) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
    (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) := by
  let F : ZMod inst.numIntervals → ℝ := fun u ↦
    (∑ s : Fin (inst.batteryCap b), y.w r b s u) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s u) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (u - ((l : ℕ) : ZMod inst.numIntervals)))
  have hstep : ∀ u : ZMod inst.numIntervals, F u = F (u - 1) :=
    depotBeb_cyclic_fleet_step inst hf
  have hnat : ∀ m : ℕ, F (m : ZMod inst.numIntervals) = F 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep ((m + 1 : ℕ) : ZMod inst.numIntervals)
      have hsub : (((m + 1 : ℕ) : ZMod inst.numIntervals) - 1) = (m : ZMod inst.numIntervals) := by
        push_cast
        ring
      rw [hsub, ih] at h1
      exact h1
  have hval := hnat t.val
  rw [ZMod.natCast_zmod_val] at hval
  simpa [F] using hval

/-- Cyclic time invariance of the total number of active depot BEBs across all intervals. -/
theorem depotBeb_cyclic_fleet_invariant
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalConstraints p xp y) (r : R) (b : B)
    (t : ZMod inst.numIntervals) :
    (∑ s : Fin (inst.batteryCap b), y.w r b s t) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
    (∑ s : Fin (inst.batteryCap b), y.w r b s 0) +
    (∑ s : Fin (inst.batteryCap b + 1), y.v r b s 0) +
    (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
      ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
        y.z r b i k s (-((l : ℕ) : ZMod inst.numIntervals))) :=
  depotBeb_cyclic_fleet_invariant_of_flow inst (hy.isDepotBebFlow r b) t

/-- Total time-budget fleet inequality from depot BEB flow-balance and fleet-size constraints. -/
theorem depotBeb_cyclic_fleet_sum_le_of_flow
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ} {r : R} {b : B} {n : ℕ}
    (hf : inst.IsDepotBebFlow r b n y) :
    (∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t) +
    (∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals, y.v r b s t) +
    (∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
      (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t) ≤
    (inst.numIntervals : ℝ) * (n : ℝ) := by
  have hle : ∀ t : ZMod inst.numIntervals,
      (∑ s : Fin (inst.batteryCap b), y.w r b s t) +
      (∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) +
      (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) ≤ (n : ℝ) := by
    intro t
    rw [depotBeb_cyclic_fleet_invariant_of_flow inst hf t]
    rw [isDepotBebFlow_def] at hf
    exact hf.2.2.2
  have hsum :
      ∑ t : ZMod inst.numIntervals,
        ((∑ s : Fin (inst.batteryCap b), y.w r b s t) +
         (∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) +
         (∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
           ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
             y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals)))) ≤
      ∑ _t : ZMod inst.numIntervals, (n : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ hle t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hw :
      (∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b), y.w r b s t) =
        ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t :=
    Finset.sum_comm
  have hv :
      (∑ t : ZMod inst.numIntervals, ∑ s : Fin (inst.batteryCap b + 1), y.v r b s t) =
        ∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals, y.v r b s t :=
    Finset.sum_comm
  have hz :
      (∑ t : ZMod inst.numIntervals, ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
        ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
          y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
      ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
        (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t := by
    rw [Finset.sum_comm]
    have h1 :
        (∑ i : I, ∑ t : ZMod inst.numIntervals, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
        ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b),
          ∑ t : ZMod inst.numIntervals,
            (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      have hshift :
          (∑ l ∈ Finset.range (inst.chargeTime r b i k s),
            ∑ t : ZMod inst.numIntervals,
              y.z r b i k s (t - ((l : ℕ) : ZMod inst.numIntervals))) =
          ∑ _l ∈ Finset.range (inst.chargeTime r b i k s),
            ∑ t : ZMod inst.numIntervals, y.z r b i k s t :=
        Finset.sum_congr rfl fun l _ ↦
          sum_zmod_sub_const (fun t ↦ y.z r b i k s t) ((l : ℕ) : ZMod inst.numIntervals)
      rw [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    rw [h1]
    calc
      ∑ i : I, ∑ k : K, ∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals,
          (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t
        = ∑ i : I, ∑ s : Fin (inst.batteryCap b), ∑ k : K, ∑ t : ZMod inst.numIntervals,
            (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
            (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t :=
          Finset.sum_comm
  rw [hw, hv, hz] at hsum
  exact hsum

/-- Total cyclic time-budget fleet inequality for depot BEBs under full operational constraints. -/
theorem depotBeb_cyclic_fleet_sum_le
    {p : Fin inst.numPeriods} {xp : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hy : inst.IsOperationalConstraints p xp y) (r : R) (b : B) :
    (∑ s : Fin (inst.batteryCap b), ∑ t : ZMod inst.numIntervals, y.w r b s t) +
    (∑ s : Fin (inst.batteryCap b + 1), ∑ t : ZMod inst.numIntervals, y.v r b s t) +
    (∑ s : Fin (inst.batteryCap b), ∑ i : I, ∑ k : K, ∑ t : ZMod inst.numIntervals,
      (inst.chargeTime r b i k s : ℝ) * y.z r b i k s t) ≤
    (inst.numIntervals : ℝ) * (xp.depotBeb r b : ℝ) :=
  depotBeb_cyclic_fleet_sum_le_of_flow inst (hy.isDepotBebFlow r b)

end ConservationLaws

/-! ### Monotonicity of the Operational Recourse Function -/

section Monotonicity

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Enlarging the strategic state preserves all detailed operational constraints. -/
theorem isOperationalConstraints_mono_state {p : Fin inst.numPeriods}
    {x₁ x₂ : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hle : x₁ ≤ x₂) (hy : inst.IsOperationalConstraints p x₁ y) :
    inst.IsOperationalConstraints p x₂ y := by
  rw [strategicState_le_iff] at hle
  rw [isOperationalConstraints_def] at hy ⊢
  refine ⟨fun i k t ↦ (hy.1 i k t).trans (Nat.cast_le.mpr (hle.1 i k)),
    fun j t ↦ (hy.2.1 j t).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle.2.1 j)) inst.fastSharing_pos.le),
    hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1,
    fun r b ↦ (hy.2.2.2.2.2.2.1 r b).trans (Nat.cast_le.mpr (hle.2.2.1 r b)),
    fun r t ↦ (hy.2.2.2.2.2.2.2.1 r t).trans (Nat.cast_le.mpr (hle.2.2.2.1 r)),
    fun r t ↦ (hy.2.2.2.2.2.2.2.2.1 r t).trans (Nat.cast_le.mpr (hle.2.2.2.2 r)),
    hy.2.2.2.2.2.2.2.2.2⟩

/-- Enlarging the strategic state preserves integer operational feasibility. -/
theorem isOperationalFeasible_mono_state {p : Fin inst.numPeriods}
    {x₁ x₂ : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℕ}
    (hle : x₁ ≤ x₂) (hy : inst.IsOperationalFeasible p x₁ y) :
    inst.IsOperationalFeasible p x₂ y := by
  rw [isOperationalFeasible_iff] at hy ⊢
  exact isOperationalConstraints_mono_state inst hle hy

/-- Enlarging the strategic state preserves LP-relaxation operational feasibility. -/
theorem isOperationalLPFeasible_mono_state {p : Fin inst.numPeriods}
    {x₁ x₂ : StrategicState R B I J K}
    {y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hle : x₁ ≤ x₂) (hy : inst.IsOperationalLPFeasible p x₁ y) :
    inst.IsOperationalLPFeasible p x₂ y := by
  rw [isOperationalLPFeasible_iff] at hy ⊢
  exact ⟨hy.1, isOperationalConstraints_mono_state inst hle hy.2⟩

/-- The integer operational recourse value is antitone in the strategic state. -/
theorem operationalValue_antitone (p : Fin inst.numPeriods) :
    Antitone (inst.operationalValue p) := by
  intro x₁ x₂ hle
  rw [operationalValue_def, operationalValue_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, isOperationalFeasible_mono_state inst hle hy, rfl⟩

/-- The LP-relaxation operational recourse value is antitone in the strategic state. -/
theorem operationalLPValue_antitone (p : Fin inst.numPeriods) :
    Antitone (inst.operationalLPValue p) := by
  intro x₁ x₂ hle
  rw [operationalLPValue_def, operationalLPValue_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, isOperationalLPFeasible_mono_state inst hle hy, rfl⟩

/-- Fixed maintenance cost is monotone nondecreasing in the strategic state. -/
theorem maintCost_mono_state (p : Fin inst.numPeriods) :
    Monotone (fun xp : StrategicState R B I J K ↦ inst.maintCost p xp.toRealVec) :=
  fun _ _ hle ↦ inst.maintCost_mono p _ _ (strategicState_le_iff_toRealVec.mp hle)

/-- Replacing the recourse component of `periodOperCost` at a larger strategic state by a smaller
state yields an upper bound, reflecting antitonicity of the operational recourse value. -/
theorem periodOperCost_antitone_operational (p : Fin inst.numPeriods)
    {x₁ x₂ : StrategicState R B I J K} (hle : x₁ ≤ x₂) :
    inst.periodOperCost p x₂ ≤
      (inst.maintCost p x₂.toRealVec : EReal) + inst.operationalValue p x₁ := by
  rw [periodOperCost_def]
  exact add_le_add_right (inst.operationalValue_antitone p hle) _

end Monotonicity

end BFEPInstance

/-! ### Lack of the Integrality Property -/

section IntegralityGap

/-- Minimal three-interval BFEP instance demonstrating a strict integrality gap in the
operational subproblem. -/
@[expose] def integralityGapInst : BFEPInstance Unit Unit Unit Unit Unit where
  numPeriods := 1
  numIntervals := 3
  numIntervals_pos := by decide
  batteryCap := fun _ ↦ 1
  batteryCap_pos := fun _ ↦ by decide
  terminalsOf := fun _ ↦ ∅
  fastSharing := 1
  fastSharing_pos := by norm_num
  chargeTime := fun _ _ _ _ _ ↦ 1
  chargeTime_pos := fun _ _ _ _ _ ↦ by decide
  demand := fun _ _ _ ↦ 1
  discountFactor := 1
  discountFactor_pos := by norm_num
  discountFactor_le_one := le_rfl
  initialState :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 0
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 0
      convBus := fun _ ↦ 1 }
  investBudget := fun _ ↦ 0
  bebTarget := fun _ ↦ 0
  retireCap := fun _ ↦ 1
  depotCap := fun _ ↦ 1
  terminalCap := fun _ ↦ 0
  investCost := fun _ ↦ 0
  maintCost := fun _ ↦ 0
  maintCost_mono := fun _ _ _ _ ↦ le_rfl
  serviceCost := fun _ _ _ _ _ ↦ 0
  serviceCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  idleCost := fun _ _ _ _ _ ↦ 0
  idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  chargeCost := fun _ _ _ _ _ _ _ ↦ 0
  chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ le_rfl
  onRouteCost := fun _ _ _ _ ↦ 0
  onRouteCost_nonneg := fun _ _ _ _ ↦ le_rfl
  convCost := fun _ _ _ ↦ 1
  convCost_nonneg := fun _ _ _ ↦ by norm_num

scoped instance instNeZeroIntegralityGapPeriods : NeZero integralityGapInst.numPeriods :=
  ⟨by dsimp [integralityGapInst]; decide⟩

scoped instance instNeZeroIntegralityGapCap : NeZero (integralityGapInst.batteryCap ()) :=
  ⟨(integralityGapInst.batteryCap_pos ()).ne'⟩

/-- Strategic state with one depot charger, one depot BEB, and one conventional bus. -/
@[expose] def integralityGapXP : StrategicState Unit Unit Unit Unit Unit where
  depotCharger := fun _ _ ↦ 1
  termCharger := fun _ ↦ 0
  depotBeb := fun _ _ ↦ 1
  onRouteBeb := fun _ ↦ 0
  convBus := fun _ ↦ 1

/-- Fractional LP-feasible operational solution with objective value `3 / 2`. -/
@[expose] noncomputable def integralityGapLP :
    OperationalVars Unit Unit Unit Unit Unit integralityGapInst.batteryCap
      integralityGapInst.numIntervals ℝ where
  w := fun _ _ _ _ ↦ 1 / 2
  v := fun _ _ _ _ ↦ 0
  z := fun _ _ _ _ _ _ ↦ 1 / 2
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ _ ↦ 1 / 2

/-- Integer feasible operational solution with objective value `2`. -/
@[expose] def integralityGapInt :
    OperationalVars Unit Unit Unit Unit Unit integralityGapInst.batteryCap
      integralityGapInst.numIntervals ℕ where
  w := fun _ _ _ t ↦ if t = 0 then 1 else 0
  v := fun _ _ s t ↦ if s.1 = 1 ∧ t = 2 then 1 else 0
  z := fun _ _ _ _ _ t ↦ if t = 1 then 1 else 0
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ t ↦ if t = 0 then 0 else 1

lemma integralityGapLP_feasible :
    integralityGapInst.IsOperationalLPFeasible 0 integralityGapXP integralityGapLP := by
  rw [BFEPInstance.isOperationalLPFeasible_iff, BFEPInstance.operationalVars_nonneg_iff,
    BFEPInstance.isOperationalConstraints_def]
  have hcap : ∀ b, integralityGapInst.batteryCap b = 1 := fun _ ↦ rfl
  have hct : ∀ r b i k s, integralityGapInst.chargeTime r b i k s = 1 := fun _ _ _ _ _ ↦ rfl
  have hterm : ∀ r, integralityGapInst.terminalsOf r = ∅ := fun _ ↦ rfl
  have hdem : ∀ r t, (integralityGapInst.demand 0 r t : ℝ) = 1 := fun _ _ ↦ by
    dsimp [integralityGapInst]; norm_num
  have hfast : integralityGapInst.fastSharing = 1 := rfl
  have hro : ∀ j, integralityGapInst.routesOf j = ∅ := fun _ ↦ by
    simp [BFEPInstance.routesOf_def, hterm]
  have hcard_cap : ∀ b, (Finset.univ : Finset (Fin (integralityGapInst.batteryCap b))).card = 1 :=
    fun b ↦ by rw [Finset.card_univ, Fintype.card_fin, hcap b]
  refine ⟨⟨fun _ _ _ _ ↦ by norm_num [integralityGapLP],
    fun _ _ _ _ ↦ by norm_num [integralityGapLP],
    fun _ _ _ _ _ _ ↦ by norm_num [integralityGapLP],
    fun _ _ _ ↦ by norm_num [integralityGapLP],
    fun _ _ ↦ by norm_num [integralityGapLP]⟩, ?_⟩
  refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r t ↦ ?_, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_, fun r t ↦ ?_,
    fun r t ↦ ?_, fun r j _ t ↦ rfl⟩
  · simp only [hct, Finset.range_one, integralityGapLP, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, hcap, nsmul_eq_mul, integralityGapXP]
    norm_num
  · simp [hro, hfast, integralityGapXP]
  · simp only [hdem, hterm, integralityGapLP, Finset.sum_const, hcard_cap, Finset.card_univ,
      Fintype.card_unique, nsmul_eq_mul]
    norm_num
  · simp only [hct, integralityGapLP, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      hcap, nsmul_eq_mul]
    norm_num
  · have hlt : s < 1 := by simpa [hcap b] using hs2
    omega
  · simp [integralityGapLP]
  · simp only [hct, Finset.range_one, integralityGapLP, Finset.sum_const, hcard_cap,
      Finset.card_univ, Fintype.card_unique, Fintype.card_fin, hcap, nsmul_eq_mul,
      integralityGapXP]
    norm_num
  · simp [hterm, integralityGapXP]
  · simp [integralityGapXP, integralityGapLP]; norm_num

lemma integralityGapLP_cost :
    integralityGapInst.operationalCost 0 integralityGapLP = 3 / 2 := by
  rw [BFEPInstance.operationalCost_apply]
  have hw0 : ∀ r b s t, integralityGapInst.serviceCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hv0 : ∀ r b s t, integralityGapInst.idleCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hz0 : ∀ r b i k s t, integralityGapInst.chargeCost 0 r b i k s t = 0 :=
    fun _ _ _ _ _ _ ↦ rfl
  have h1 : ∀ r t, integralityGapInst.convCost 0 r t = 1 := fun _ _ ↦ rfl
  have hterm : ∀ r, integralityGapInst.terminalsOf r = ∅ := fun _ ↦ rfl
  have hT : (Finset.univ : Finset (ZMod integralityGapInst.numIntervals)).card = 3 := by
    rw [Finset.card_univ, ZMod.card]; rfl
  simp only [hw0, hv0, hz0, h1, hterm, integralityGapLP, Finset.univ_unique,
    zero_mul, Finset.sum_const_zero, Finset.sum_empty, add_zero, zero_add, one_mul,
    Finset.sum_const, hT, nsmul_eq_mul]
  norm_num

lemma integralityGapInt_feasible :
    integralityGapInst.IsOperationalFeasible 0 integralityGapXP integralityGapInt := by
  rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
  refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r t ↦ ?_, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_, fun r _t ↦ ?_,
    fun r t ↦ ?_, fun r j _ t ↦ by simp [integralityGapInt]⟩
  · rcases i with ⟨⟩; rcases k with ⟨⟩
    simp only [OperationalVars.toReal_z]
    have h : ∀ u : ZMod integralityGapInst.numIntervals,
        ∑ b, ∑ r, ∑ s, ∑ l ∈ Finset.range (integralityGapInst.chargeTime r b () () s),
          integralityGapInt.z r b () () s
            (u - ((l : ℕ) : ZMod integralityGapInst.numIntervals)) ≤
          integralityGapXP.depotCharger () () := by decide
    exact_mod_cast h t
  · simp [BFEPInstance.routesOf_def, integralityGapInst, integralityGapXP, integralityGapInt]
  · rcases r with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
    have h : ∀ u : ZMod integralityGapInst.numIntervals,
        integralityGapInst.demand 0 () u ≤
          (∑ b, ∑ s, integralityGapInt.w () b s u) +
            (∑ j ∈ integralityGapInst.terminalsOf (), integralityGapInt.wTilde () j u) +
            integralityGapInt.wHat () u := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    have h : ∀ u : ZMod integralityGapInst.numIntervals,
        integralityGapInt.w () () ⟨0, by decide⟩ u +
          integralityGapInt.v () () ⟨1, by decide⟩ u =
        (∑ i, ∑ k, ∑ s',
          integralityGapInt.z () () i k s'
            (u - ((integralityGapInst.chargeTime () () i k s' : ℕ) :
              ZMod integralityGapInst.numIntervals))) +
          integralityGapInt.v () () ⟨1, by decide⟩ (u - 1) := by decide
    exact_mod_cast h t
  · simp [integralityGapInst] at hs2; omega
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    have h : ∀ u : ZMod integralityGapInst.numIntervals,
        (∑ i, ∑ k, integralityGapInt.z () () i k ⟨0, by decide⟩ u) +
          integralityGapInt.v () () ⟨0, by decide⟩ u =
        integralityGapInt.w () () ⟨0, by decide⟩ (u - 1) +
          integralityGapInt.v () () ⟨0, by decide⟩ (u - 1) := by decide
    exact_mod_cast h t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    exact_mod_cast (by decide :
      (∑ s, integralityGapInt.w () () s 0) + (∑ s, integralityGapInt.v () () s 0) +
        (∑ i, ∑ k, ∑ s, ∑ l ∈ Finset.range (integralityGapInst.chargeTime () () i k s),
          integralityGapInt.z () () i k s
            (-((l : ℕ) : ZMod integralityGapInst.numIntervals))) ≤
        integralityGapXP.depotBeb () ())
  · simp [integralityGapInst, integralityGapXP]
  · rcases r with ⟨⟩
    simp only [OperationalVars.toReal_wHat]
    have h : ∀ u : ZMod integralityGapInst.numIntervals,
        integralityGapInt.wHat () u ≤ integralityGapXP.convBus () := by decide
    exact_mod_cast h t

lemma integralityGapInt_cost :
    integralityGapInst.operationalCost 0 integralityGapInt.toReal = 2 := by
  rw [BFEPInstance.operationalCost_apply]
  simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z,
    OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
  have hw0 : ∀ r b s t, integralityGapInst.serviceCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hv0 : ∀ r b s t, integralityGapInst.idleCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hz0 : ∀ r b i k s t, integralityGapInst.chargeCost 0 r b i k s t = 0 :=
    fun _ _ _ _ _ _ ↦ rfl
  have h1 : ∀ r t, integralityGapInst.convCost 0 r t = 1 := fun _ _ ↦ rfl
  have hterm : ∀ r, integralityGapInst.terminalsOf r = ∅ := fun _ ↦ rfl
  simp only [hw0, hv0, hz0, h1, hterm, zero_mul, Finset.sum_const_zero, Finset.sum_empty,
    add_zero, one_mul]
  exact_mod_cast (by decide :
    (∑ r : Unit, ∑ t : ZMod integralityGapInst.numIntervals, integralityGapInt.wHat r t) = 2)

/-- Every integer-feasible schedule on `integralityGapInst` incurs operational cost at least `2`. -/
theorem integralityGap_int_cost_ge_two
    {y : OperationalVars Unit Unit Unit Unit Unit integralityGapInst.batteryCap
      integralityGapInst.numIntervals ℕ}
    (hy : integralityGapInst.IsOperationalFeasible 0 integralityGapXP y) :
    (2 : ℝ) ≤ integralityGapInst.operationalCost 0 y.toReal := by
  rw [BFEPInstance.isOperationalFeasible_iff] at hy
  have hcons : integralityGapInst.IsOperationalConstraints 0 integralityGapXP y.toReal := hy
  have hbal := integralityGapInst.sum_w_eq_sum_sub_batteryCap_mul_z hcons () ()
  have hfleet := integralityGapInst.depotBeb_cyclic_fleet_sum_le hcons () ()
  simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
    at hbal hfleet
  have hcap : integralityGapInst.batteryCap () = 1 := rfl
  have hT : (integralityGapInst.numIntervals : ℝ) = 3 := by norm_num [integralityGapInst]
  have hct : ∀ s, (integralityGapInst.chargeTime () () () () s : ℝ) = 1 := fun _ ↦ by
    dsimp [integralityGapInst]; norm_num
  have hxp : (integralityGapXP.depotBeb () () : ℝ) = 1 := by norm_num [integralityGapXP]
  have hsum_w :
      ∑ s : Fin (integralityGapInst.batteryCap ()),
        ∑ t : ZMod integralityGapInst.numIntervals, (y.w () () s t : ℝ) =
      ∑ t : ZMod integralityGapInst.numIntervals, (y.w () () 0 t : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · intro s _ hs
      exfalso; apply hs; apply Fin.ext; have := s.2; dsimp [integralityGapInst] at this; omega
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsum_z_bal :
      ∑ s' : Fin (integralityGapInst.batteryCap ()),
        (integralityGapInst.batteryCap () - s'.1 : ℝ) *
          ∑ t : ZMod integralityGapInst.numIntervals,
            ∑ i : Unit, ∑ k : Unit, (y.z () () i k s' t : ℝ) =
      ∑ t : ZMod integralityGapInst.numIntervals, (y.z () () () () 0 t : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [hcap, Finset.univ_unique]
    · intro s _ hs
      exfalso; apply hs; apply Fin.ext; have := s.2; dsimp [integralityGapInst] at this; omega
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsum_z_fleet :
      ∑ s : Fin (integralityGapInst.batteryCap ()), ∑ i : Unit, ∑ k : Unit,
        ∑ t : ZMod integralityGapInst.numIntervals,
          (integralityGapInst.chargeTime () () i k s : ℝ) * (y.z () () i k s t : ℝ) =
      ∑ t : ZMod integralityGapInst.numIntervals, (y.z () () () () 0 t : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp [Finset.univ_unique, hct]
    · intro s _ hs
      exfalso; apply hs; apply Fin.ext; have := s.2; dsimp [integralityGapInst] at this; omega
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hsum_w, hsum_z_bal] at hbal
  rw [hsum_w, hsum_z_fleet, hT, hxp, mul_one] at hfleet
  have hv_nonneg :
      0 ≤ ∑ s : Fin (integralityGapInst.batteryCap () + 1),
        ∑ t : ZMod integralityGapInst.numIntervals, (y.v () () s t : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2w : 2 * (∑ t : ZMod integralityGapInst.numIntervals, (y.w () () 0 t : ℝ)) ≤ 3 := by
    linarith
  have hw_nat_le : ∑ t : ZMod integralityGapInst.numIntervals, y.w () () 0 t ≤ 1 := by
    have hnat : 2 * (∑ t : ZMod integralityGapInst.numIntervals, y.w () () 0 t) ≤ 3 := by
      exact_mod_cast (by simpa [Nat.cast_sum] using h2w :
        ((2 * ∑ t : ZMod integralityGapInst.numIntervals, y.w () () 0 t : ℕ) : ℝ) ≤ (3 : ℕ))
    omega
  have hw_real_le : ∑ t : ZMod integralityGapInst.numIntervals, (y.w () () 0 t : ℝ) ≤ 1 := by
    exact_mod_cast hw_nat_le
  rw [BFEPInstance.isOperationalConstraints_def] at hcons
  have hdem : ∀ t : ZMod integralityGapInst.numIntervals,
      (1 : ℝ) ≤ (y.w () () 0 t : ℝ) + (y.wHat () t : ℝ) := by
    intro t
    have ht := hcons.2.2.1 () t
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
      at ht
    have hsum_w' :
        (∑ b : Unit, ∑ s : Fin (integralityGapInst.batteryCap b), (y.w () b s t : ℝ)) =
          (y.w () () 0 t : ℝ) := by
      rw [Finset.univ_unique]
      simp only [Finset.sum_singleton]
      rw [Finset.sum_eq_single ⟨0, integralityGapInst.batteryCap_pos ()⟩]
      · rfl
      · intro s _ hs
        exfalso; apply hs; apply Fin.ext; dsimp only
        have hs2 := s.2; dsimp [integralityGapInst] at hs2; omega
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hd : (integralityGapInst.demand 0 () t : ℝ) = 1 := by
      dsimp [integralityGapInst]; norm_num
    have hterm : integralityGapInst.terminalsOf () = ∅ := rfl
    rw [hd, hterm, Finset.sum_empty, add_zero, hsum_w'] at ht
    exact ht
  have hdem_sum :
      (3 : ℝ) ≤ (∑ t : ZMod integralityGapInst.numIntervals, (y.w () () 0 t : ℝ)) +
        ∑ t : ZMod integralityGapInst.numIntervals, (y.wHat () t : ℝ) := by
    have hs := Finset.sum_le_sum
      fun t (_ : t ∈ (Finset.univ : Finset (ZMod integralityGapInst.numIntervals))) ↦ hdem t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      hT] at hs
    linarith
  rw [BFEPInstance.operationalCost_apply]
  simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z,
    OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
  have hw0 : ∀ r b s t, integralityGapInst.serviceCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hv0 : ∀ r b s t, integralityGapInst.idleCost 0 r b s t = 0 := fun _ _ _ _ ↦ rfl
  have hz0 : ∀ r b i k s t, integralityGapInst.chargeCost 0 r b i k s t = 0 :=
    fun _ _ _ _ _ _ ↦ rfl
  have hcc : ∀ r t, integralityGapInst.convCost 0 r t = 1 := fun _ _ ↦ rfl
  have hterm : ∀ r, integralityGapInst.terminalsOf r = ∅ := fun _ ↦ rfl
  simp only [hw0, hv0, hz0, hcc, hterm, zero_mul, Finset.sum_const_zero, Finset.sum_empty,
    add_zero, one_mul, Finset.univ_unique, Finset.sum_singleton]
  linarith

/-- Optimal integer operational recourse value equals `2` for `integralityGapInst` at
`integralityGapXP`. -/
theorem integralityGap_operationalValue_eq :
    integralityGapInst.operationalValue 0 integralityGapXP = ((2 : ℝ) : EReal) := by
  apply le_antisymm
  · calc
      integralityGapInst.operationalValue 0 integralityGapXP
        ≤ (integralityGapInst.operationalCost 0 integralityGapInt.toReal : EReal) :=
          integralityGapInst.operationalValue_le_cost integralityGapInt_feasible
      _ = ((2 : ℝ) : EReal) := by rw [integralityGapInt_cost]
  · rw [BFEPInstance.operationalValue_def]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (integralityGap_int_cost_ge_two hy)

/-- Strict integrality gap between the LP relaxation and the integer operational problem. -/
theorem integralityGap_lp_lt_ip :
    integralityGapInst.operationalLPValue 0 integralityGapXP <
      integralityGapInst.operationalValue 0 integralityGapXP := by
  calc
    integralityGapInst.operationalLPValue 0 integralityGapXP
      ≤ (integralityGapInst.operationalCost 0 integralityGapLP : EReal) :=
        integralityGapInst.operationalLPValue_le_cost integralityGapLP_feasible
    _ = ((3 / 2 : ℝ) : EReal) := by rw [integralityGapLP_cost]
    _ < ((2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
    _ = integralityGapInst.operationalValue 0 integralityGapXP :=
        integralityGap_operationalValue_eq.symm

/-- The constant strategic plan at `integralityGapXP` satisfies all strategic constraints of
`integralityGapInst`. -/
theorem integralityGapXP_strategicFeasible :
    integralityGapInst.IsStrategicFeasible (fun _ ↦ integralityGapXP) := by
  rw [BFEPInstance.isStrategicFeasible_iff]
  intro p
  fin_cases p
  simp [BFEPInstance.periodInvestCost_apply, BFEPInstance.prevState_def,
    integralityGapInst, integralityGapXP]

/-- The operational subproblem does not satisfy the integrality property: there exists a
strategically feasible instance whose LP-relaxation value is strictly smaller than its finite
integer optimum. -/
theorem operational_lacks_integrality_property :
    ∃ (inst : BFEPInstance Unit Unit Unit Unit Unit)
      (p : Fin inst.numPeriods)
      (xp : StrategicState Unit Unit Unit Unit Unit),
      (∃ x : StrategicPlan Unit Unit Unit Unit Unit inst.numPeriods,
        inst.IsStrategicFeasible x ∧ x p = xp) ∧
      inst.operationalValue p xp ≠ ⊤ ∧
      inst.operationalLPValue p xp < inst.operationalValue p xp :=
  ⟨integralityGapInst, 0, integralityGapXP,
    ⟨fun _ ↦ integralityGapXP, integralityGapXP_strategicFeasible, rfl⟩,
    by rw [integralityGap_operationalValue_eq]; exact EReal.coe_ne_top 2,
    integralityGap_lp_lt_ip⟩

end IntegralityGap

/-! ### Illustrative Operational Example -/

section IllustrativeExample

/-- Six-interval, single-route, single-BEB-type illustrative instance with battery capacity `3`,
charging times `(2, 2, 1)`, and hourly demand `(2, 3, 2, 1, 1, 1)`. -/
@[expose] def exampleOperationalInst : BFEPInstance Unit Unit Unit Unit Unit where
  numPeriods := 1
  numIntervals := 6
  numIntervals_pos := by decide
  batteryCap := fun _ ↦ 3
  batteryCap_pos := fun _ ↦ by decide
  terminalsOf := fun _ ↦ ∅
  fastSharing := 1
  fastSharing_pos := by norm_num
  chargeTime := fun _ _ _ _ s ↦ if s.1 = 2 then 1 else 2
  chargeTime_pos := fun _ _ _ _ s ↦ by split_ifs <;> decide
  demand := fun _ _ t ↦
    match t.val with
    | 0 => 2
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | 4 => 1
    | _ => 1
  discountFactor := 1
  discountFactor_pos := by norm_num
  discountFactor_le_one := le_rfl
  initialState :=
    { depotCharger := fun _ _ ↦ 0
      termCharger := fun _ ↦ 0
      depotBeb := fun _ _ ↦ 0
      onRouteBeb := fun _ ↦ 0
      convBus := fun _ ↦ 0 }
  investBudget := fun _ ↦ 0
  bebTarget := fun _ ↦ 0
  retireCap := fun _ ↦ 0
  depotCap := fun _ ↦ 2
  terminalCap := fun _ ↦ 0
  investCost := fun _ ↦ 0
  maintCost := fun _ ↦ 0
  maintCost_mono := fun _ _ _ _ ↦ le_rfl
  serviceCost := fun _ _ _ _ _ ↦ 0
  serviceCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  idleCost := fun _ _ _ _ _ ↦ 0
  idleCost_nonneg := fun _ _ _ _ _ ↦ le_rfl
  chargeCost := fun _ _ _ _ _ _ _ ↦ 0
  chargeCost_nonneg := fun _ _ _ _ _ _ _ ↦ le_rfl
  onRouteCost := fun _ _ _ _ ↦ 0
  onRouteCost_nonneg := fun _ _ _ _ ↦ le_rfl
  convCost := fun _ _ _ ↦ 0
  convCost_nonneg := fun _ _ _ ↦ le_rfl

scoped instance instNeZeroExamplePeriods : NeZero exampleOperationalInst.numPeriods :=
  ⟨by dsimp [exampleOperationalInst]; decide⟩

/-- Strategic state for the illustrative example: two depot chargers and three depot BEBs. -/
@[expose] def exampleXP : StrategicState Unit Unit Unit Unit Unit where
  depotCharger := fun _ _ ↦ 2
  termCharger := fun _ ↦ 0
  depotBeb := fun _ _ ↦ 3
  onRouteBeb := fun _ ↦ 0
  convBus := fun _ ↦ 0

/-- Single-bus daily-repeating cycle `(0,3)→(1,3)→(2,2)→(3,1)→(4,0)→(0,3)`. -/
@[expose] def exampleCycle1 :
    OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
      exampleOperationalInst.numIntervals ℕ where
  w := fun _ _ s t ↦
    if (t = 1 ∧ s.1 = 2) ∨ (t = 2 ∧ s.1 = 1) ∨ (t = 3 ∧ s.1 = 0) then 1 else 0
  v := fun _ _ s t ↦ if t = 0 ∧ s.1 = 3 then 1 else 0
  z := fun _ _ _ _ s t ↦ if t = 4 ∧ s.1 = 0 then 1 else 0
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ _ ↦ 0

/-- Two-bus staggered two-day cycle covering seven service arcs per day. -/
@[expose] def exampleCycle2 :
    OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
      exampleOperationalInst.numIntervals ℕ where
  w := fun _ _ s t ↦
    if (t = 0 ∧ s.1 = 2) ∨ (t = 1 ∧ s.1 = 1) ∨ (t = 2 ∧ s.1 = 0) ∨
       (t = 5 ∧ s.1 = 2) ∨ (t = 0 ∧ s.1 = 1) ∨ (t = 1 ∧ s.1 = 0) ∨
       (t = 4 ∧ s.1 = 2) then 1 else 0
  v := fun _ _ _ _ ↦ 0
  z := fun _ _ _ _ s t ↦
    if (t = 3 ∧ s.1 = 0) ∨ (t = 2 ∧ s.1 = 0) ∨ (t = 5 ∧ s.1 = 2) then 1 else 0
  wTilde := fun _ _ _ ↦ 0
  wHat := fun _ _ ↦ 0

/-- Combined three-bus circulation obtained as the componentwise sum of `exampleCycle1` and
`exampleCycle2`. -/
@[expose] def exampleCirculation :
    OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
      exampleOperationalInst.numIntervals ℕ where
  w := fun r b s t ↦ exampleCycle1.w r b s t + exampleCycle2.w r b s t
  v := fun r b s t ↦ exampleCycle1.v r b s t + exampleCycle2.v r b s t
  z := fun r b i k s t ↦ exampleCycle1.z r b i k s t + exampleCycle2.z r b i k s t
  wTilde := fun r j t ↦ exampleCycle1.wTilde r j t + exampleCycle2.wTilde r j t
  wHat := fun r t ↦ exampleCycle1.wHat r t + exampleCycle2.wHat r t

lemma example_total_demand :
    ∑ t : ZMod exampleOperationalInst.numIntervals, exampleOperationalInst.demand 0 () t = 10 := by
  decide

lemma exampleCycle1_service_sum :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()),
      ∑ t : ZMod exampleOperationalInst.numIntervals, exampleCycle1.w () () s t = 3 := by
  decide

lemma exampleCycle2_service_sum :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()),
      ∑ t : ZMod exampleOperationalInst.numIntervals, exampleCycle2.w () () s t = 7 := by
  decide

lemma exampleCirculation_demand_eq (t : ZMod exampleOperationalInst.numIntervals) :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()), exampleCirculation.w () () s t =
      exampleOperationalInst.demand 0 () t := by
  fin_cases t <;> decide

private lemma exampleCycle1_mid_one :
    ∀ u : ZMod exampleOperationalInst.numIntervals,
      exampleCycle1.w () () ⟨0, by decide⟩ u + exampleCycle1.v () () ⟨1, by decide⟩ u +
        (∑ i, ∑ k, exampleCycle1.z () () i k ⟨1, by decide⟩ u) =
      exampleCycle1.w () () ⟨1, by decide⟩ (u - 1) +
        exampleCycle1.v () () ⟨1, by decide⟩ (u - 1) := by decide

private lemma exampleCycle1_mid_two :
    ∀ u : ZMod exampleOperationalInst.numIntervals,
      exampleCycle1.w () () ⟨1, by decide⟩ u + exampleCycle1.v () () ⟨2, by decide⟩ u +
        (∑ i, ∑ k, exampleCycle1.z () () i k ⟨2, by decide⟩ u) =
      exampleCycle1.w () () ⟨2, by decide⟩ (u - 1) +
        exampleCycle1.v () () ⟨2, by decide⟩ (u - 1) := by decide

private lemma exampleCycle2_mid_one :
    ∀ u : ZMod exampleOperationalInst.numIntervals,
      exampleCycle2.w () () ⟨0, by decide⟩ u + exampleCycle2.v () () ⟨1, by decide⟩ u +
        (∑ i, ∑ k, exampleCycle2.z () () i k ⟨1, by decide⟩ u) =
      exampleCycle2.w () () ⟨1, by decide⟩ (u - 1) +
        exampleCycle2.v () () ⟨1, by decide⟩ (u - 1) := by decide

private lemma exampleCycle2_mid_two :
    ∀ u : ZMod exampleOperationalInst.numIntervals,
      exampleCycle2.w () () ⟨1, by decide⟩ u + exampleCycle2.v () () ⟨2, by decide⟩ u +
        (∑ i, ∑ k, exampleCycle2.z () () i k ⟨2, by decide⟩ u) =
      exampleCycle2.w () () ⟨2, by decide⟩ (u - 1) +
        exampleCycle2.v () () ⟨2, by decide⟩ (u - 1) := by decide

lemma exampleCycle1_isDepotBebFlow :
    exampleOperationalInst.IsDepotBebFlow () () 1 exampleCycle1.toReal := by
  rw [BFEPInstance.isDepotBebFlow_def]
  simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
  refine ⟨fun t ↦ ?_, fun t s hs1 hs2 ↦ ?_, fun t ↦ ?_, ?_⟩
  · fin_cases t <;> exact_mod_cast (by decide :
      exampleCycle1.w () () ⟨2, by decide⟩ _ + exampleCycle1.v () () ⟨3, by decide⟩ _ =
        (∑ i, ∑ k, ∑ s',
          exampleCycle1.z () () i k s'
            (_ - ((exampleOperationalInst.chargeTime () () i k s' : ℕ) :
              ZMod exampleOperationalInst.numIntervals))) +
          exampleCycle1.v () () ⟨3, by decide⟩ (_ - 1))
  · simp [exampleOperationalInst] at hs2
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    · exact_mod_cast exampleCycle1_mid_one t
    · exact_mod_cast exampleCycle1_mid_two t
  · fin_cases t <;> exact_mod_cast (by decide :
      (∑ i, ∑ k, exampleCycle1.z () () i k ⟨0, by decide⟩ _) +
        exampleCycle1.v () () ⟨0, by decide⟩ _ =
        exampleCycle1.w () () ⟨0, by decide⟩ (_ - 1) +
          exampleCycle1.v () () ⟨0, by decide⟩ (_ - 1))
  · exact_mod_cast (by decide :
      (∑ s, exampleCycle1.w () () s 0) + (∑ s, exampleCycle1.v () () s 0) +
        (∑ i, ∑ k, ∑ s, ∑ l ∈ Finset.range (exampleOperationalInst.chargeTime () () i k s),
          exampleCycle1.z () () i k s
            (-((l : ℕ) : ZMod exampleOperationalInst.numIntervals))) ≤ 1)

lemma exampleCycle2_isDepotBebFlow :
    exampleOperationalInst.IsDepotBebFlow () () 2 exampleCycle2.toReal := by
  rw [BFEPInstance.isDepotBebFlow_def]
  simp only [OperationalVars.toReal_w, OperationalVars.toReal_v, OperationalVars.toReal_z]
  refine ⟨fun t ↦ ?_, fun t s hs1 hs2 ↦ ?_, fun t ↦ ?_, ?_⟩
  · fin_cases t <;> exact_mod_cast (by decide :
      exampleCycle2.w () () ⟨2, by decide⟩ _ + exampleCycle2.v () () ⟨3, by decide⟩ _ =
        (∑ i, ∑ k, ∑ s',
          exampleCycle2.z () () i k s'
            (_ - ((exampleOperationalInst.chargeTime () () i k s' : ℕ) :
              ZMod exampleOperationalInst.numIntervals))) +
          exampleCycle2.v () () ⟨3, by decide⟩ (_ - 1))
  · simp [exampleOperationalInst] at hs2
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    · exact_mod_cast exampleCycle2_mid_one t
    · exact_mod_cast exampleCycle2_mid_two t
  · fin_cases t <;> exact_mod_cast (by decide :
      (∑ i, ∑ k, exampleCycle2.z () () i k ⟨0, by decide⟩ _) +
        exampleCycle2.v () () ⟨0, by decide⟩ _ =
        exampleCycle2.w () () ⟨0, by decide⟩ (_ - 1) +
          exampleCycle2.v () () ⟨0, by decide⟩ (_ - 1))
  · exact_mod_cast (by decide :
      (∑ s, exampleCycle2.w () () s 0) + (∑ s, exampleCycle2.v () () s 0) +
        (∑ i, ∑ k, ∑ s, ∑ l ∈ Finset.range (exampleOperationalInst.chargeTime () () i k s),
          exampleCycle2.z () () i k s
            (-((l : ℕ) : ZMod exampleOperationalInst.numIntervals))) ≤ 2)

private lemma isDepotBebFlow_add {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I]
    [Fintype J] [Fintype K] [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (inst : BFEPInstance R B I J K) (r : R) (b : B) (n₁ n₂ : ℕ)
    {y₁ y₂ ySum : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ}
    (hw : ∀ r' b' s t, ySum.w r' b' s t = y₁.w r' b' s t + y₂.w r' b' s t)
    (hv : ∀ r' b' s t, ySum.v r' b' s t = y₁.v r' b' s t + y₂.v r' b' s t)
    (hz : ∀ r' b' i k s t, ySum.z r' b' i k s t = y₁.z r' b' i k s t + y₂.z r' b' i k s t)
    (h1 : inst.IsDepotBebFlow r b n₁ y₁) (h2 : inst.IsDepotBebFlow r b n₂ y₂) :
    inst.IsDepotBebFlow r b (n₁ + n₂) ySum := by
  rw [BFEPInstance.isDepotBebFlow_def] at h1 h2 ⊢
  refine ⟨fun t ↦ ?_, fun t s hs1 hs2 ↦ ?_, fun t ↦ ?_, ?_⟩
  · simp only [hw, hv, hz, Finset.sum_add_distrib]
    linarith [h1.1 t, h2.1 t]
  · simp only [hw, hv, hz, Finset.sum_add_distrib]
    linarith [h1.2.1 t s hs1 hs2, h2.2.1 t s hs1 hs2]
  · simp only [hw, hv, hz, Finset.sum_add_distrib]
    linarith [h1.2.2.1 t, h2.2.2.1 t]
  · simp only [hw, hv, hz, Finset.sum_add_distrib, Nat.cast_add]
    linarith [h1.2.2.2, h2.2.2.2]

private lemma exampleCirculation_charge_le :
    ∀ u : ZMod exampleOperationalInst.numIntervals,
      exampleCirculation.z () () () () ⟨0, by decide⟩ u +
      exampleCirculation.z () () () () ⟨0, by decide⟩ (u - 1) +
      (exampleCirculation.z () () () () ⟨1, by decide⟩ u +
      exampleCirculation.z () () () () ⟨1, by decide⟩ (u - 1)) +
      exampleCirculation.z () () () () ⟨2, by decide⟩ u ≤ 2 := by
  decide

private lemma sum_fin3_cap (f : Fin (exampleOperationalInst.batteryCap ()) → ℕ) :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()), f s =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  calc
    (∑ s : Fin (exampleOperationalInst.batteryCap ()), f s)
      = ∑ s : Fin 3, f ⟨s.1, s.2⟩ := rfl
    _ = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
      rw [Fin.sum_univ_three]; rfl

/-- The combined three-bus circulation satisfies all operational constraints for the illustrative
example with two depot chargers and three depot BEBs. -/
theorem exampleCirculation_feasible :
    exampleOperationalInst.IsOperationalFeasible 0 exampleXP exampleCirculation := by
  have hflow : exampleOperationalInst.IsDepotBebFlow () () 3 exampleCirculation.toReal :=
    isDepotBebFlow_add exampleOperationalInst () () 1 2
      (fun _ _ _ _ ↦ by simp [exampleCirculation])
      (fun _ _ _ _ ↦ by simp [exampleCirculation])
      (fun _ _ _ _ _ _ ↦ by simp [exampleCirculation])
      exampleCycle1_isDepotBebFlow exampleCycle2_isDepotBebFlow
  rw [BFEPInstance.isDepotBebFlow_def] at hflow
  rw [BFEPInstance.isOperationalFeasible_iff, BFEPInstance.isOperationalConstraints_def]
  refine ⟨fun i k t ↦ ?_, fun j t ↦ ?_, fun r t ↦ ?_, fun r b t ↦ ?_,
    fun r b t s hs1 hs2 ↦ ?_, fun r b t ↦ ?_, fun r b ↦ ?_, fun r _t ↦ ?_,
    fun r t ↦ ?_, fun r j _ t ↦ by simp [exampleCirculation, exampleCycle1, exampleCycle2]⟩
  · rcases i with ⟨⟩; rcases k with ⟨⟩
    simp only [OperationalVars.toReal_z]
    have hct0 : exampleOperationalInst.chargeTime () () () () ⟨0, by decide⟩ = 2 := rfl
    have hct1 : exampleOperationalInst.chargeTime () () () () ⟨1, by decide⟩ = 2 := rfl
    have hct2 : exampleOperationalInst.chargeTime () () () () ⟨2, by decide⟩ = 1 := rfl
    have hsum :
        (∑ b : Unit, ∑ r : Unit, ∑ s : Fin (exampleOperationalInst.batteryCap b),
          ∑ l ∈ Finset.range (exampleOperationalInst.chargeTime r b () () s),
            exampleCirculation.z r b () () s
              (t - ((l : ℕ) : ZMod exampleOperationalInst.numIntervals))) =
        exampleCirculation.z () () () () ⟨0, by decide⟩ t +
        exampleCirculation.z () () () () ⟨0, by decide⟩ (t - 1) +
        (exampleCirculation.z () () () () ⟨1, by decide⟩ t +
        exampleCirculation.z () () () () ⟨1, by decide⟩ (t - 1)) +
        exampleCirculation.z () () () () ⟨2, by decide⟩ t := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [sum_fin3_cap]
      simp only [hct0, hct1, hct2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.cast_zero, sub_zero, Nat.cast_one]
    have hcast :
        ((∑ b : Unit, ∑ r : Unit, ∑ s : Fin (exampleOperationalInst.batteryCap b),
          ∑ l ∈ Finset.range (exampleOperationalInst.chargeTime r b () () s),
            exampleCirculation.z r b () () s
              (t - ((l : ℕ) : ZMod exampleOperationalInst.numIntervals)) : ℕ) : ℝ) ≤
          (exampleXP.depotCharger () () : ℝ) := by
      rw [hsum]
      exact_mod_cast exampleCirculation_charge_le t
    simpa only [Nat.cast_sum] using hcast
  · simp [BFEPInstance.routesOf_def, exampleOperationalInst, exampleXP]
  · rcases r with ⟨⟩
    simp only [OperationalVars.toReal_w, OperationalVars.toReal_wTilde, OperationalVars.toReal_wHat]
    have hd := exampleCirculation_demand_eq t
    have hreal : (exampleOperationalInst.demand 0 () t : ℝ) ≤
        ∑ s : Fin (exampleOperationalInst.batteryCap ()),
          (exampleCirculation.w () () s t : ℝ) := by
      exact_mod_cast hd.symm.le
    have hterm : exampleOperationalInst.terminalsOf () = ∅ := rfl
    have hhat : exampleCirculation.wHat () t = 0 := by
      simp [exampleCirculation, exampleCycle1, exampleCycle2]
    rw [hterm, Finset.sum_empty, add_zero, hhat, Nat.cast_zero, add_zero,
      Finset.univ_unique, Finset.sum_singleton]
    exact hreal
  · rcases r with ⟨⟩; rcases b with ⟨⟩; exact hflow.1 t
  · rcases r with ⟨⟩; rcases b with ⟨⟩; exact hflow.2.1 t s hs1 hs2
  · rcases r with ⟨⟩; rcases b with ⟨⟩; exact hflow.2.2.1 t
  · rcases r with ⟨⟩; rcases b with ⟨⟩
    exact hflow.2.2.2.trans (by norm_num [exampleXP])
  · simp [exampleOperationalInst, exampleXP]
  · simp [exampleXP, exampleCirculation, exampleCycle1, exampleCycle2]

private lemma example_charge_ratio_le :
    ∀ s : Fin (exampleOperationalInst.batteryCap ()),
      2 * (exampleOperationalInst.batteryCap () - s.1) ≤
        3 * exampleOperationalInst.chargeTime () () () () s := by
  decide

/-- Any single-bus daily-repeating depot BEB schedule on `exampleOperationalInst` performs at most
three service intervals per day. -/
theorem example_single_bus_flow_service_le_three
    {y : OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
      exampleOperationalInst.numIntervals ℕ}
    (hf : exampleOperationalInst.IsDepotBebFlow () () 1 y.toReal) :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()),
      ∑ t : ZMod exampleOperationalInst.numIntervals, y.w () () s t ≤ 3 := by
  have hbal := exampleOperationalInst.sum_w_eq_sum_sub_batteryCap_mul_z_of_flow hf
  have hfleet := exampleOperationalInst.depotBeb_cyclic_fleet_sum_le_of_flow hf
  have hratio :
      2 * (∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.w () () s t) ≤
      3 * (∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ i : Unit, ∑ k : Unit, ∑ t : ZMod exampleOperationalInst.numIntervals,
          (exampleOperationalInst.chargeTime () () i k s : ℝ) * y.toReal.z () () i k s t) := by
    rw [hbal, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, ← Finset.mul_sum]
    have hcoeff :
        2 * (exampleOperationalInst.batteryCap () - s.1 : ℝ) ≤
          3 * (exampleOperationalInst.chargeTime () () () () s : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (example_charge_ratio_le s)
      simpa [Nat.cast_sub s.2.le] using h
    have hz_nonneg :
        0 ≤ ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.z () () () () s t :=
      Finset.sum_nonneg fun _ _ ↦ by rw [OperationalVars.toReal_z]; exact Nat.cast_nonneg _
    calc
      2 * ((exampleOperationalInst.batteryCap () - s.1 : ℝ) *
          ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.z () () () () s t)
        = (2 * (exampleOperationalInst.batteryCap () - s.1 : ℝ)) *
            ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.z () () () () s t := by ring
      _ ≤ (3 * (exampleOperationalInst.chargeTime () () () () s : ℝ)) *
            ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.z () () () () s t :=
          mul_le_mul_of_nonneg_right hcoeff hz_nonneg
      _ = 3 * ((exampleOperationalInst.chargeTime () () () () s : ℝ) *
            ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.z () () () () s t) := by ring
  have hv_nonneg :
      0 ≤ ∑ s : Fin (exampleOperationalInst.batteryCap () + 1),
        ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.v () () s t :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      rw [OperationalVars.toReal_v]; exact Nat.cast_nonneg _
  have h5w :
      5 * (∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, y.toReal.w () () s t) ≤ 18 := by
    have hT : (exampleOperationalInst.numIntervals : ℝ) * ((1 : ℕ) : ℝ) = 6 := by
      norm_num [exampleOperationalInst]
    linarith
  have h5nat :
      5 * (∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, y.w () () s t) ≤ 18 := by
    exact_mod_cast (by simpa [OperationalVars.toReal_w, Nat.cast_sum] using h5w :
      ((5 * ∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, y.w () () s t : ℕ) : ℝ) ≤ (18 : ℕ))
  omega

/-- Any operationally feasible schedule on `exampleOperationalInst` with a single depot BEB
performs at most three depot-BEB service intervals per day. -/
theorem example_single_bus_service_le_three
    {xp : StrategicState Unit Unit Unit Unit Unit} (hbeb : xp.depotBeb () () = 1)
    {y : OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
      exampleOperationalInst.numIntervals ℕ}
    (hy : exampleOperationalInst.IsOperationalFeasible 0 xp y) :
    ∑ s : Fin (exampleOperationalInst.batteryCap ()),
      ∑ t : ZMod exampleOperationalInst.numIntervals, y.w () () s t ≤ 3 := by
  rw [BFEPInstance.isOperationalFeasible_iff] at hy
  have hf := hy.isDepotBebFlow () ()
  rw [hbeb] at hf
  exact example_single_bus_flow_service_le_three hf

/-- If each of `k` depot BEBs must independently repeat a daily schedule on
`exampleOperationalInst` and together they satisfy the hourly service demand, then at least four
depot BEBs are required (compared to three under multi-day staggered schedules). -/
theorem example_daily_schedules_need_four_buses (k : ℕ)
    (ys : Fin k →
      OperationalVars Unit Unit Unit Unit Unit exampleOperationalInst.batteryCap
        exampleOperationalInst.numIntervals ℕ)
    (hflow : ∀ m : Fin k, exampleOperationalInst.IsDepotBebFlow () () 1 (ys m).toReal)
    (hdem : ∀ t : ZMod exampleOperationalInst.numIntervals,
      exampleOperationalInst.demand 0 () t ≤
        ∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()), (ys m).w () () s t) :
    4 ≤ k := by
  have h10 :
      10 ≤ ∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, (ys m).w () () s t := by
    calc
      10 = ∑ t : ZMod exampleOperationalInst.numIntervals,
          exampleOperationalInst.demand 0 () t := example_total_demand.symm
      _ ≤ ∑ t : ZMod exampleOperationalInst.numIntervals,
          ∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()), (ys m).w () () s t :=
        Finset.sum_le_sum fun t _ ↦ hdem t
      _ = ∑ m : Fin k, ∑ t : ZMod exampleOperationalInst.numIntervals,
          ∑ s : Fin (exampleOperationalInst.batteryCap ()), (ys m).w () () s t :=
        Finset.sum_comm
      _ = ∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()),
          ∑ t : ZMod exampleOperationalInst.numIntervals, (ys m).w () () s t :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have h3k :
      (∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()),
        ∑ t : ZMod exampleOperationalInst.numIntervals, (ys m).w () () s t) ≤ 3 * k := by
    calc
      ∑ m : Fin k, ∑ s : Fin (exampleOperationalInst.batteryCap ()),
          ∑ t : ZMod exampleOperationalInst.numIntervals, (ys m).w () () s t
        ≤ ∑ _m : Fin k, 3 :=
          Finset.sum_le_sum fun m _ ↦ example_single_bus_flow_service_le_three (hflow m)
      _ = 3 * k := by simp [mul_comm]
  omega

end IllustrativeExample

end Papers.arxiv_2508_05863
