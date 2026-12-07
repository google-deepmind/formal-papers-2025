module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehan Im, Daniel Delahaye, David
   Fridovich-Keil, Ufuk Topcu, "Game-theoretic Regulated Decentralized Coordination for Airspace
   Sector Overload Mitigation", arXiv:2511.13770 (v3), https://arxiv.org/abs/2511.13770.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Airspace Sector Overload Model and Strategic-Form Game Formulation

This module formalizes the airspace sector overload problem and strategic-form game model from
Section 3 and Section 4.1 of Im, Delahaye, Fridovich-Keil, and Topcu (`arXiv:2511.13770v3`).

## Main declarations

- `Papers.arxiv_2511_13770.AirspaceOverloadModel`: finite airspace system with sectors/agents
  `M`, flights `F` partitioned by `owner : F → M`, discrete time bins `T` of length `Δτ > 0`
  with timestamps `binTime : T → ℝ` separated by at least `Δτ`, positive integer sector capacities
  `D_i`, nominal entry/exit times `[e_{fi}(0), q_{fi}(0))`, and finite real departure-delay
  action set `A ⊂ ℝ`.
- `Papers.arxiv_2511_13770.AgentAction`, `Papers.arxiv_2511_13770.agentProfileEquiv`,
  `Papers.arxiv_2511_13770.unilateralUpdate`: per-agent departure-delay profiles $\mathcal{A}_i$,
  the canonical product equivalence $\prod_{i \in \mathcal{M}} \mathcal{A}_i \simeq \mathcal{A}^n$,
  and unilateral agent deviation updates $\mathbf{x}'_i(a)$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.occupancyContrib`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.binOverload`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.cumulativeOverload`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.IsFeasible`: sector-time occupancy
  $C_{ji}^\tau(\mathbf{x})$, instantaneous overload $\ell_i^\tau(\mathbf{x})$, cumulative
  overload $L_i(\mathbf{x})$, and feasibility $\sum_{i \in \mathcal{M}} L_i(\mathbf{x}) = 0$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.occupancyContrib_unilateralUpdate_of_ne`:
  invariance of $C_{jk}^\tau$ for $j \ne i$ under unilateral deviations by agent $i$.
- `Papers.arxiv_2511_13770.AirspaceOverloadModel.agentCost`,
  `Papers.arxiv_2511_13770.AirspaceOverloadModel.agentUtility`: agent cost $J_i(\mathbf{x})$
  with cooperativeness factor $\kappa$ and negated utility $u_i = -J_i$ connecting to
  `GameTheory.IsBestResponseOn`, `GameTheory.IsNashEquilibriumOn`, and
  `GameTheory.IsExactPotentialOn`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.13770v3`):

- Section 3.1 (`main.tex:73-82`): `AirspaceOverloadModel`, `flightsOf`, `AgentAction`,
  `agentFeasibleSet`, `jointFeasibleSet`, `agentProfileEquiv`, `unilateralUpdate`.
- Section 3.2 (`main.tex:84-121`):
  `shiftedEntryTime`, `shiftedExitTime`, `traversedSectors`, `occupancyCount`,
  `occupancyContrib`, `totalOccupancy`, `binOverload`, `cumulativeOverload`, `IsFeasible`.
- Section 3.3 (`main.tex:123-133`):
  `occupancyContrib_unilateralUpdate_of_ne`.
- Section 4 (`main.tex:151-195`):
  `agentCost`, `agentUtility`, `isBestResponseOn_agentUtility_iff`,
  `isNashEquilibriumOn_agentUtility_iff`.

## Formalization Notes

`AirspaceOverloadModel` makes explicit the standing discrete-bin and action-set regularity
assumptions implicit in Section 3 (`main.tex:73-112`): positive bin length `Δτ > 0`
(`binLength_pos`), inter-bin separation `|τ₁ - τ₂| ≥ Δτ` for distinct bins (`binSpacing`),
ordered nominal entry/exit times `e_{fi}(0) ≤ q_{fi}(0)` (`entryTime_le_exitTime`, with equality on
non-traversed sectors), and nonemptiness of `actionSet` (`actionSet_nonempty`). See
`README.md#formalization-notes` and `SelfPrioritization.lean` for Theorem 1.
-/

public section

namespace Papers.arxiv_2511_13770

section ModelStructure

/-- Discrete-time airspace sector overload system with sectors/agents `M`, flights `F`, and
discrete time bins `T`. Each flight `f : F` is assigned to a unique scheduling agent
`owner f : M`, each bin `τ : T` has timestamp `binTime τ : ℝ` with inter-bin separation at least
`binLength > 0`, and departure-time adjustments `x_f ∈ actionSet ⊂ ℝ` shift nominal entry and
exit times `entryTime f i` and `exitTime f i` uniformly by `x_f`. -/
structure AirspaceOverloadModel (M F T : Type*) [Fintype M] [Fintype F] [Fintype T] where
  /-- Scheduling agent assigned to each flight (`f ∈ F_i ↔ owner f = i`). -/
  owner : F → M
  /-- Timestamp of each discrete time bin `τ ∈ T`. -/
  binTime : T → ℝ
  /-- Time-bin length `Δτ > 0`. -/
  binLength : ℝ
  /-- Positivity of the time-bin length `Δτ`. -/
  binLength_pos : 0 < binLength
  /-- Distinct discrete time bins of length `Δτ` are separated by at least `Δτ`. -/
  binSpacing : ∀ τ₁ τ₂ : T, τ₁ ≠ τ₂ → binLength ≤ |binTime τ₁ - binTime τ₂|
  /-- Positive integer capacity `D_i` of each sector `i ∈ M`. -/
  capacity : M → ℕ
  /-- Every sector has strictly positive capacity `D_i > 0`. -/
  capacity_pos : ∀ i : M, 0 < capacity i
  /-- Nominal entry time `e_{fi}(0)` of flight `f` in sector `i`. -/
  entryTime : F → M → ℝ
  /-- Nominal exit time `q_{fi}(0)` of flight `f` in sector `i`
  (equal to `entryTime f i` when flight `f` does not traverse sector `i`). -/
  exitTime : F → M → ℝ
  /-- Nominal entry time never exceeds nominal exit time. -/
  entryTime_le_exitTime : ∀ f i, entryTime f i ≤ exitTime f i
  /-- Finite discrete set `A ⊂ ℝ` of departure-time adjustment options. -/
  actionSet : Finset ℝ
  /-- The discrete departure-time action set is nonempty. -/
  actionSet_nonempty : actionSet.Nonempty

attribute [nolint defsWithUnderscore]
  AirspaceOverloadModel.owner AirspaceOverloadModel.binTime AirspaceOverloadModel.binLength
  AirspaceOverloadModel.capacity AirspaceOverloadModel.entryTime AirspaceOverloadModel.exitTime
  AirspaceOverloadModel.actionSet

end ModelStructure

section AgentProfilesBasic

variable {M F : Type*}

/-- Local departure-delay vector `x_i ∈ A^{n_i}` for agent `i`, indexed by flights assigned to
agent `i`. -/
@[nolint defsWithUnderscore]
abbrev AgentAction (owner : F → M) (i : M) : Type _ :=
  {f : F // owner f = i} → ℝ

/-- Restriction of a joint flight-delay profile `x : F → ℝ` to agent `i`'s assigned flights. -/
@[nolint defsWithUnderscore]
def restrictAction (owner : F → M) (x : F → ℝ) (i : M) : AgentAction owner i :=
  fun f ↦ x f.1

/-- Definitional equality for `restrictAction`. -/
theorem restrictAction_def (owner : F → M) (x : F → ℝ) (i : M) :
    restrictAction owner x i = fun f ↦ x f.1 := by
  rfl

/-- Pointwise evaluation of `restrictAction`. -/
@[simp]
theorem restrictAction_apply (owner : F → M) (x : F → ℝ) (i : M)
    (f : {f : F // owner f = i}) :
    restrictAction owner x i f = x f.1 := by
  rfl

/-- Canonical equivalence `∏ i, A_i ≃ (F → ℝ)` identifying tuples of per-agent flight schedules
with joint flight schedules. -/
@[nolint defsWithUnderscore]
def agentProfileEquiv (owner : F → M) : (∀ i : M, AgentAction owner i) ≃ (F → ℝ) where
  toFun y f := y (owner f) ⟨f, rfl⟩
  invFun x i := restrictAction owner x i
  left_inv y := by
    ext i ⟨f, hf⟩
    subst hf
    rfl
  right_inv x := by
    ext f
    rfl

/-- Pointwise evaluation of `agentProfileEquiv`. -/
@[simp]
theorem agentProfileEquiv_apply (owner : F → M) (y : ∀ i : M, AgentAction owner i) (f : F) :
    agentProfileEquiv owner y f = y (owner f) ⟨f, rfl⟩ := by
  rfl

/-- Pointwise evaluation of `(agentProfileEquiv owner).symm`. -/
@[simp]
theorem agentProfileEquiv_symm_apply (owner : F → M) (x : F → ℝ) (i : M) :
    (agentProfileEquiv owner).symm x i = restrictAction owner x i := by
  rfl

end AgentProfilesBasic

section AgentProfilesUpdate

variable {M F : Type*} [DecidableEq M]

/-- Unilateral update `x'_i(a) = (x_1, ..., a, ..., x_m)` replacing agent `i`'s flight delays
by `a` while leaving all other agents' flight delays unchanged. -/
@[nolint defsWithUnderscore]
def unilateralUpdate (owner : F → M) (x : F → ℝ) (i : M) (a : AgentAction owner i) : F → ℝ :=
  fun f ↦ if h : owner f = i then a ⟨f, h⟩ else x f

/-- Definitional equality for `unilateralUpdate`. -/
theorem unilateralUpdate_def (owner : F → M) (x : F → ℝ) (i : M) (a : AgentAction owner i) :
    unilateralUpdate owner x i a = fun f ↦ if h : owner f = i then a ⟨f, h⟩ else x f := by
  rfl

/-- Evaluation of `unilateralUpdate` on a flight owned by agent `i`. -/
@[simp]
theorem unilateralUpdate_apply_of_eq (owner : F → M) (x : F → ℝ) (i : M)
    (a : AgentAction owner i) {f : F} (hf : owner f = i) :
    unilateralUpdate owner x i a f = a ⟨f, hf⟩ := by
  simp [unilateralUpdate, hf]

/-- Evaluation of `unilateralUpdate` on a flight owned by an agent `j ≠ i`. -/
@[simp]
theorem unilateralUpdate_apply_of_ne (owner : F → M) (x : F → ℝ) (i : M)
    (a : AgentAction owner i) {f : F} (hf : owner f ≠ i) :
    unilateralUpdate owner x i a f = x f := by
  simp [unilateralUpdate, hf]

/-- Unilaterally updating agent `i` with its current restriction `restrictAction owner x i`
leaves the joint profile `x` unchanged. -/
@[simp]
theorem unilateralUpdate_restrictAction (owner : F → M) (x : F → ℝ) (i : M) :
    unilateralUpdate owner x i (restrictAction owner x i) = x := by
  ext f
  by_cases hf : owner f = i
  · simp only [unilateralUpdate_apply_of_eq owner x i _ hf, restrictAction_apply]
  · simp only [unilateralUpdate_apply_of_ne owner x i _ hf]

/-- Sequential unilateral updates by the same agent `i` collapse to the second update. -/
@[simp]
theorem unilateralUpdate_unilateralUpdate_same (owner : F → M) (x : F → ℝ) (i : M)
    (a b : AgentAction owner i) :
    unilateralUpdate owner (unilateralUpdate owner x i a) i b = unilateralUpdate owner x i b := by
  ext f
  by_cases hf : owner f = i
  · simp only [unilateralUpdate_apply_of_eq _ _ i _ hf]
  · simp only [unilateralUpdate_apply_of_ne _ _ i _ hf]

/-- `agentProfileEquiv` intertwines `Function.update y i a` with `unilateralUpdate`. -/
theorem agentProfileEquiv_update (owner : F → M) (y : ∀ i : M, AgentAction owner i)
    (i : M) (a : AgentAction owner i) :
    agentProfileEquiv owner (Function.update y i a) =
      unilateralUpdate owner (agentProfileEquiv owner y) i a := by
  ext f
  by_cases hf : owner f = i
  · subst hf
    simp only [agentProfileEquiv_apply, Function.update_self, unilateralUpdate_apply_of_eq]
  · simp only [agentProfileEquiv_apply, Function.update_of_ne hf,
      unilateralUpdate_apply_of_ne _ _ i a hf]

/-- `unilateralUpdate` corresponds under `(agentProfileEquiv owner).symm` to `Function.update`. -/
theorem agentProfileEquiv_symm_unilateralUpdate (owner : F → M) (x : F → ℝ)
    (i : M) (a : AgentAction owner i) :
    (agentProfileEquiv owner).symm (unilateralUpdate owner x i a) =
      Function.update ((agentProfileEquiv owner).symm x) i a := by
  apply (agentProfileEquiv owner).injective
  rw [agentProfileEquiv_update, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end AgentProfilesUpdate

namespace AirspaceOverloadModel

section FeasibleSetsAndTimes

variable {M F T : Type*} [Fintype M] [Fintype F] [Fintype T]

/-- Distinct time bins have distinct timestamps. -/
theorem binTime_injective (m : AirspaceOverloadModel M F T) : Function.Injective m.binTime := by
  intro τ₁ τ₂ heq
  by_contra hne
  have hle := m.binSpacing τ₁ τ₂ hne
  rw [heq, sub_self, abs_zero] at hle
  linarith [m.binLength_pos]

/-- Feasible action set `A_i = A^{n_i}` for agent `i`. -/
@[nolint defsWithUnderscore]
def agentFeasibleSet (m : AirspaceOverloadModel M F T) (i : M) :
    Set (AgentAction m.owner i) :=
  Set.pi Set.univ (fun _ ↦ (m.actionSet : Set ℝ))

/-- Membership characterization for `agentFeasibleSet`. -/
@[simp]
theorem mem_agentFeasibleSet_iff (m : AirspaceOverloadModel M F T) {i : M}
    {a : AgentAction m.owner i} :
    a ∈ m.agentFeasibleSet i ↔ ∀ f : {f : F // m.owner f = i}, a f ∈ m.actionSet := by
  change a ∈ Set.pi Set.univ (fun _ ↦ (m.actionSet : Set ℝ)) ↔ _
  simp only [Set.mem_pi, Set.mem_univ, Finset.mem_coe, forall_const]

/-- Feasible joint profile set `A^n` across all flights. -/
@[nolint defsWithUnderscore]
def jointFeasibleSet (m : AirspaceOverloadModel M F T) : Set (F → ℝ) :=
  Set.pi Set.univ (fun _ ↦ (m.actionSet : Set ℝ))

/-- Membership characterization for `jointFeasibleSet`. -/
@[simp]
theorem mem_jointFeasibleSet_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} :
    x ∈ m.jointFeasibleSet ↔ ∀ f : F, x f ∈ m.actionSet := by
  change x ∈ Set.pi Set.univ (fun _ ↦ (m.actionSet : Set ℝ)) ↔ _
  simp only [Set.mem_pi, Set.mem_univ, Finset.mem_coe, forall_const]

/-- A joint profile belongs to `jointFeasibleSet` iff its per-agent tuple belongs to
`Set.pi Set.univ m.agentFeasibleSet`. -/
theorem symm_mem_pi_agentFeasibleSet_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} :
    (agentProfileEquiv m.owner).symm x ∈ Set.pi Set.univ m.agentFeasibleSet ↔
      x ∈ m.jointFeasibleSet := by
  simp only [Set.mem_pi, Set.mem_univ, forall_const, agentProfileEquiv_symm_apply,
    mem_agentFeasibleSet_iff, restrictAction_apply, mem_jointFeasibleSet_iff]
  exact ⟨fun h f ↦ h (m.owner f) ⟨f, rfl⟩, fun h _ f ↦ h f.1⟩

/-- Shifted entry time `e_{fi}(x_f) = e_{fi}(0) + x_f` under departure adjustment `x_f`. -/
@[nolint defsWithUnderscore]
def shiftedEntryTime (m : AirspaceOverloadModel M F T) (f : F) (i : M) (xf : ℝ) : ℝ :=
  m.entryTime f i + xf

/-- Definitional equality for `shiftedEntryTime`. -/
theorem shiftedEntryTime_def (m : AirspaceOverloadModel M F T) (f : F) (i : M) (xf : ℝ) :
    m.shiftedEntryTime f i xf = m.entryTime f i + xf := by rfl

/-- Shifted exit time `q_{fi}(x_f) = q_{fi}(0) + x_f` under departure adjustment `x_f`. -/
@[nolint defsWithUnderscore]
def shiftedExitTime (m : AirspaceOverloadModel M F T) (f : F) (i : M) (xf : ℝ) : ℝ :=
  m.exitTime f i + xf

/-- Definitional equality for `shiftedExitTime`. -/
theorem shiftedExitTime_def (m : AirspaceOverloadModel M F T) (f : F) (i : M) (xf : ℝ) :
    m.shiftedExitTime f i xf = m.exitTime f i + xf := by rfl

/-- Departure-time shifts preserve sector dwell time `q_{fi}(x_f) - e_{fi}(x_f)`. -/
theorem shiftedExitTime_sub_shiftedEntryTime (m : AirspaceOverloadModel M F T)
    (f : F) (i : M) (xf : ℝ) :
    m.shiftedExitTime f i xf - m.shiftedEntryTime f i xf =
      m.exitTime f i - m.entryTime f i := by
  rw [m.shiftedExitTime_def, m.shiftedEntryTime_def]
  ring

/-- Set `S_f` of sectors traversed by flight `f` (sectors with strictly positive dwell time). -/
@[nolint defsWithUnderscore]
noncomputable def traversedSectors (m : AirspaceOverloadModel M F T) (f : F) : Finset M :=
  by classical exact Finset.univ.filter (fun i : M ↦ m.entryTime f i < m.exitTime f i)

/-- Membership characterization for `traversedSectors`. -/
@[simp]
theorem mem_traversedSectors_iff (m : AirspaceOverloadModel M F T) {f : F} {i : M} :
    i ∈ m.traversedSectors f ↔ m.entryTime f i < m.exitTime f i := by
  classical
  change i ∈ Finset.univ.filter (fun i : M ↦ m.entryTime f i < m.exitTime f i) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A flight that does not traverse sector `i` (`entryTime f i = exitTime f i`) never occupies
sector `i` at any time bin. -/
theorem not_mem_Ico_of_not_mem_traversedSectors (m : AirspaceOverloadModel M F T)
    {f : F} {i : M} (hnot : i ∉ m.traversedSectors f) (xf : ℝ) (τ : T) :
    m.binTime τ ∉ Set.Ico (m.shiftedEntryTime f i xf) (m.shiftedExitTime f i xf) := by
  rw [mem_traversedSectors_iff, not_lt] at hnot
  have heq : m.entryTime f i = m.exitTime f i := le_antisymm (m.entryTime_le_exitTime f i) hnot
  simp only [Set.mem_Ico, shiftedEntryTime_def, shiftedExitTime_def, heq, not_and, not_lt]
  exact id

end FeasibleSetsAndTimes

section OccupancyAndOverload

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Finset `F_i` of flights assigned to agent `i`. -/
@[nolint defsWithUnderscore]
def flightsOf (m : AirspaceOverloadModel M F T) (i : M) : Finset F :=
  Finset.univ.filter (fun f ↦ m.owner f = i)

/-- Membership characterization for `flightsOf`. -/
@[simp]
theorem mem_flightsOf_iff (m : AirspaceOverloadModel M F T) {i : M} {f : F} :
    f ∈ m.flightsOf i ↔ m.owner f = i := by
  change f ∈ Finset.univ.filter (fun f ↦ m.owner f = i) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The sets `{F_i}_{i ∈ M}` are pairwise disjoint. -/
theorem pairwiseDisjoint_flightsOf (m : AirspaceOverloadModel M F T) :
    (Set.univ : Set M).PairwiseDisjoint m.flightsOf := by
  intro i _ j _ hij
  change Disjoint (m.flightsOf i) (m.flightsOf j)
  rw [Finset.disjoint_left]
  intro f hfi hfj
  exact hij ((m.mem_flightsOf_iff.mp hfi).symm.trans (m.mem_flightsOf_iff.mp hfj))

/-- The sets `{F_i}_{i ∈ M}` partition all flights `F`. -/
theorem biUnion_flightsOf [DecidableEq F] (m : AirspaceOverloadModel M F T) :
    Finset.univ.biUnion m.flightsOf = Finset.univ := by
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_univ, m.mem_flightsOf_iff, true_and, exists_eq']

/-- Integer count of flights scheduled by agent `j` present in sector `i` at time bin `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def occupancyCount (m : AirspaceOverloadModel M F T) (j i : M) (τ : T)
    (x : F → ℝ) : ℕ :=
  by classical
  exact ((m.flightsOf j).filter (fun f ↦
    m.shiftedEntryTime f i (x f) ≤ m.binTime τ ∧
      m.binTime τ < m.shiftedExitTime f i (x f))).card

/-- Definitional equality for `occupancyCount`. -/
theorem occupancyCount_def (m : AirspaceOverloadModel M F T) (j i : M) (τ : T) (x : F → ℝ) :
    m.occupancyCount j i τ x =
      by classical
      exact ((m.flightsOf j).filter (fun f ↦
        m.shiftedEntryTime f i (x f) ≤ m.binTime τ ∧
          m.binTime τ < m.shiftedExitTime f i (x f))).card := by rfl

/-- Contribution `C_{ji}^τ(x)` of flights scheduled by agent `j` to the occupancy of sector `i`
at time bin `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def occupancyContrib (m : AirspaceOverloadModel M F T) (j i : M) (τ : T)
    (x : F → ℝ) : ℝ :=
  (m.occupancyCount j i τ x : ℝ)

/-- Definitional equality for `occupancyContrib`. -/
theorem occupancyContrib_def (m : AirspaceOverloadModel M F T) (j i : M) (τ : T) (x : F → ℝ) :
    m.occupancyContrib j i τ x = (m.occupancyCount j i τ x : ℝ) := by rfl

/-- Occupancy contributions are always nonnegative. -/
theorem occupancyContrib_nonneg (m : AirspaceOverloadModel M F T) (j i : M) (τ : T) (x : F → ℝ) :
    0 ≤ m.occupancyContrib j i τ x := by
  rw [m.occupancyContrib_def]
  exact Nat.cast_nonneg _

/-- Equation (5): a unilateral deviation by agent `i` leaves `C_{jk}^τ` unchanged for all
`j ≠ i` and all `k ∈ M`. -/
theorem occupancyContrib_unilateralUpdate_of_ne (m : AirspaceOverloadModel M F T)
    (x : F → ℝ) {i j : M} (hij : j ≠ i) (k : M) (τ : T) (a : AgentAction m.owner i) :
    m.occupancyContrib j k τ (unilateralUpdate m.owner x i a) = m.occupancyContrib j k τ x := by
  classical
  simp only [occupancyContrib_def, occupancyCount_def]
  congr 2
  refine Finset.filter_congr fun f hf ↦ ?_
  have hown : m.owner f = j := m.mem_flightsOf_iff.mp hf
  have hne : m.owner f ≠ i := hown ▸ hij
  simp only [unilateralUpdate_apply_of_ne m.owner x i a hne]

/-- Integer total occupancy of sector `i` at time bin `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def totalOccupancyCount (m : AirspaceOverloadModel M F T) (i : M) (τ : T)
    (x : F → ℝ) : ℕ :=
  ∑ j : M, m.occupancyCount j i τ x

/-- Definitional equality for `totalOccupancyCount`. -/
theorem totalOccupancyCount_def (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.totalOccupancyCount i τ x = ∑ j : M, m.occupancyCount j i τ x := by rfl

/-- Real-valued total occupancy `∑_{j ∈ M} C_{ji}^τ(x)` of sector `i` at time bin `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def totalOccupancy (m : AirspaceOverloadModel M F T) (i : M) (τ : T)
    (x : F → ℝ) : ℝ :=
  ∑ j : M, m.occupancyContrib j i τ x

/-- Definitional equality for `totalOccupancy`. -/
theorem totalOccupancy_def (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.totalOccupancy i τ x = ∑ j : M, m.occupancyContrib j i τ x := by rfl

/-- `totalOccupancy` equals the real cast of `totalOccupancyCount`. -/
theorem totalOccupancy_eq_natCast (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.totalOccupancy i τ x = (m.totalOccupancyCount i τ x : ℝ) := by
  simp only [m.totalOccupancy_def, m.totalOccupancyCount_def, m.occupancyContrib_def, Nat.cast_sum]

/-- Integer overload `(totalOccupancyCount i τ x - D_i)` of sector `i` at time bin `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def binOverloadCount (m : AirspaceOverloadModel M F T) (i : M) (τ : T)
    (x : F → ℝ) : ℕ :=
  m.totalOccupancyCount i τ x - m.capacity i

/-- Definitional equality for `binOverloadCount`. -/
theorem binOverloadCount_def (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.binOverloadCount i τ x = m.totalOccupancyCount i τ x - m.capacity i := by rfl

/-- Instantaneous overload `ℓ_i^τ(x) = max(0, ∑_{j ∈ M} C_{ji}^τ(x) - D_i)`. -/
@[nolint defsWithUnderscore]
noncomputable def binOverload (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) : ℝ :=
  max 0 (m.totalOccupancy i τ x - (m.capacity i : ℝ))

/-- Definitional equality for `binOverload`. -/
theorem binOverload_def (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.binOverload i τ x = max 0 (m.totalOccupancy i τ x - (m.capacity i : ℝ)) := by rfl

/-- `binOverload` equals the real cast of `binOverloadCount`. -/
theorem binOverload_eq_natCast (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.binOverload i τ x = (m.binOverloadCount i τ x : ℝ) := by
  rw [m.binOverload_def, m.totalOccupancy_eq_natCast, m.binOverloadCount_def]
  rcases le_total (m.totalOccupancyCount i τ x) (m.capacity i) with hle | hle
  · have hsub : (m.totalOccupancyCount i τ x : ℝ) - (m.capacity i : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Nat.cast_le.mpr hle)
    have hzero : m.totalOccupancyCount i τ x - m.capacity i = 0 := by omega
    rw [max_eq_left hsub, hzero, Nat.cast_zero]
  · have hsub : 0 ≤ (m.totalOccupancyCount i τ x : ℝ) - (m.capacity i : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hle)
    rw [max_eq_right hsub, Nat.cast_sub hle]

/-- Instantaneous overload `ℓ_i^τ(x)` is always nonnegative. -/
theorem binOverload_nonneg (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    0 ≤ m.binOverload i τ x := by
  rw [m.binOverload_def]
  exact le_max_left 0 _

/-- Positive overload: `ℓ_i^τ(x) > 0` iff total occupancy strictly exceeds `D_i`. -/
theorem binOverload_pos_iff (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    0 < m.binOverload i τ x ↔ (m.capacity i : ℝ) < m.totalOccupancy i τ x := by
  simp only [m.binOverload_def, lt_max_iff, lt_irrefl, sub_pos, false_or]

/-- Zero overload: `ℓ_i^τ(x) = 0` iff total occupancy is at most `D_i`. -/
theorem binOverload_eq_zero_iff (m : AirspaceOverloadModel M F T) (i : M) (τ : T) (x : F → ℝ) :
    m.binOverload i τ x = 0 ↔ m.totalOccupancy i τ x ≤ (m.capacity i : ℝ) := by
  simp only [m.binOverload_def, max_eq_left_iff, sub_nonpos]

/-- Explicit formula for `ℓ_i^τ(x)` when sector `i` is overloaded at bin `τ`. -/
theorem binOverload_of_pos (m : AirspaceOverloadModel M F T) {i : M} {τ : T} {x : F → ℝ}
    (hpos : 0 < m.binOverload i τ x) :
    m.binOverload i τ x = m.totalOccupancy i τ x - (m.capacity i : ℝ) := by
  have hlt : (m.capacity i : ℝ) < m.totalOccupancy i τ x :=
    (m.binOverload_pos_iff i τ x).mp hpos
  exact max_eq_right (sub_nonneg.mpr hlt.le)

/-- Any strictly positive overload is at least `1` aircraft. -/
theorem one_le_binOverload_of_pos (m : AirspaceOverloadModel M F T) {i : M} {τ : T} {x : F → ℝ}
    (hpos : 0 < m.binOverload i τ x) :
    1 ≤ m.binOverload i τ x := by
  rw [m.binOverload_eq_natCast] at hpos ⊢
  exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)

/-- Equation (3): cumulative overload `L_i(x) = ∑_{τ ∈ T} ℓ_i^τ(x) Δτ` in sector `i`. -/
@[nolint defsWithUnderscore]
noncomputable def cumulativeOverload (m : AirspaceOverloadModel M F T) (i : M) (x : F → ℝ) : ℝ :=
  ∑ τ : T, m.binOverload i τ x * m.binLength

/-- Definitional equality for `cumulativeOverload`. -/
theorem cumulativeOverload_def (m : AirspaceOverloadModel M F T) (i : M) (x : F → ℝ) :
    m.cumulativeOverload i x = ∑ τ : T, m.binOverload i τ x * m.binLength := by rfl

/-- Cumulative overload `L_i(x)` is always nonnegative. -/
theorem cumulativeOverload_nonneg (m : AirspaceOverloadModel M F T) (i : M) (x : F → ℝ) :
    0 ≤ m.cumulativeOverload i x :=
  Finset.sum_nonneg fun τ _ ↦ mul_nonneg (m.binOverload_nonneg i τ x) m.binLength_pos.le

/-- `L_i(x) = 0` if and only if `ℓ_i^τ(x) = 0` for every time bin `τ ∈ T`. -/
theorem cumulativeOverload_eq_zero_iff (m : AirspaceOverloadModel M F T) (i : M) (x : F → ℝ) :
    m.cumulativeOverload i x = 0 ↔ ∀ τ : T, m.binOverload i τ x = 0 := by
  rw [cumulativeOverload_def,
    Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ mul_nonneg (m.binOverload_nonneg i τ x)
      m.binLength_pos.le]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, m.binLength_pos.ne', or_false]

/-- Equation (4): a joint profile `x` is feasible if total cumulative overload across all sectors
is zero. -/
@[nolint defsWithUnderscore]
noncomputable def IsFeasible (m : AirspaceOverloadModel M F T) (x : F → ℝ) : Prop :=
  ∑ i : M, m.cumulativeOverload i x = 0

/-- Definitional equality for `IsFeasible`. -/
theorem isFeasible_def (m : AirspaceOverloadModel M F T) (x : F → ℝ) :
    m.IsFeasible x = (∑ i : M, m.cumulativeOverload i x = 0) := by rfl

/-- `IsFeasible m x` holds if and only if every sector has zero cumulative overload. -/
@[simp]
theorem isFeasible_iff (m : AirspaceOverloadModel M F T) {x : F → ℝ} :
    m.IsFeasible x ↔ ∀ i : M, m.cumulativeOverload i x = 0 := by
  rw [isFeasible_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ m.cumulativeOverload_nonneg i x]
  simp only [Finset.mem_univ, forall_const]

/-- Equation (9): agent `i`'s cost function
`J_i(x) = L_i(x) + κ ∑_{j ∈ M \ {i}} L_j(x)` parameterized by cooperativeness `κ`. -/
@[nolint defsWithUnderscore]
noncomputable def agentCost (m : AirspaceOverloadModel M F T) (κ : ℝ) (i : M) (x : F → ℝ) : ℝ :=
  m.cumulativeOverload i x + κ * ∑ j ∈ Finset.univ.erase i, m.cumulativeOverload j x

/-- Definitional equality for `agentCost`. -/
theorem agentCost_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (i : M) (x : F → ℝ) :
    m.agentCost κ i x =
      m.cumulativeOverload i x + κ * ∑ j ∈ Finset.univ.erase i, m.cumulativeOverload j x := by rfl

/-- Alternate decomposition `J_i(x) = (1 - κ) L_i(x) + κ ∑_{j ∈ M} L_j(x)`. -/
theorem agentCost_eq_one_sub_mul_add_sum (m : AirspaceOverloadModel M F T)
    (κ : ℝ) (i : M) (x : F → ℝ) :
    m.agentCost κ i x =
      (1 - κ) * m.cumulativeOverload i x + κ * ∑ j : M, m.cumulativeOverload j x := by
  rw [agentCost_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ m.cumulativeOverload j x)
    (Finset.mem_univ i)]
  ring

/-- When `κ = 1`, every agent's cost equals the system-wide total cumulative overload
`∑_{j ∈ M} L_j(x)`. -/
@[simp]
theorem agentCost_one (m : AirspaceOverloadModel M F T) (i : M) (x : F → ℝ) :
    m.agentCost 1 i x = ∑ j : M, m.cumulativeOverload j x := by
  rw [m.agentCost_eq_one_sub_mul_add_sum]
  ring

/-- Negated cost utility `u_i(y) = -J_i(agentProfileEquiv y)` on `∏ i, A_i`, bridging cost
minimization to `GameTheory` utility maximization. -/
@[nolint defsWithUnderscore]
noncomputable def agentUtility (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (i : M) (y : ∀ j : M, AgentAction m.owner j) : ℝ :=
  -m.agentCost κ i (agentProfileEquiv m.owner y)

/-- Definitional equality for `agentUtility`. -/
theorem agentUtility_def (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (i : M) (y : ∀ j : M, AgentAction m.owner j) :
    m.agentUtility κ i y = -m.agentCost κ i (agentProfileEquiv m.owner y) := by rfl

/-- Constrained best response in `GameTheory.IsBestResponseOn` corresponds to minimizing
`agentCost` over `S i`. -/
theorem isBestResponseOn_agentUtility_iff (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (S : ∀ i : M, Set (AgentAction m.owner i)) (i : M)
    (x : F → ℝ) (a : AgentAction m.owner i) :
    GameTheory.IsBestResponseOn S (m.agentUtility κ) i
        ((agentProfileEquiv m.owner).symm x) a ↔
      a ∈ S i ∧ ∀ b ∈ S i,
        m.agentCost κ i (unilateralUpdate m.owner x i a) ≤
          m.agentCost κ i (unilateralUpdate m.owner x i b) := by
  simp only [GameTheory.isBestResponseOn_iff, m.agentUtility_def,
    ← agentProfileEquiv_symm_unilateralUpdate, Equiv.apply_symm_apply, neg_le_neg_iff]

/-- Constrained pure Nash equilibrium in `GameTheory.IsNashEquilibriumOn` corresponds to no
admissible unilateral deviation strictly decreasing `agentCost`. -/
theorem isNashEquilibriumOn_agentUtility_iff (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (S : ∀ i : M, Set (AgentAction m.owner i)) (x : F → ℝ) :
    GameTheory.IsNashEquilibriumOn S (m.agentUtility κ)
        ((agentProfileEquiv m.owner).symm x) ↔
      (∀ i : M, restrictAction m.owner x i ∈ S i) ∧
        ∀ i : M, ∀ a ∈ S i,
          m.agentCost κ i x ≤ m.agentCost κ i (unilateralUpdate m.owner x i a) := by
  simp only [GameTheory.isNashEquilibriumOn_iff, agentProfileEquiv_symm_apply, m.agentUtility_def,
    ← agentProfileEquiv_symm_unilateralUpdate, Equiv.apply_symm_apply, neg_le_neg_iff]

end OccupancyAndOverload

end AirspaceOverloadModel

end Papers.arxiv_2511_13770
