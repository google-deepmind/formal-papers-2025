module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core State, Action, Parameter, and Knapsack Definitions

This module defines the component and system state spaces, exact state-space cardinalities,
single-event failure and repair-completion transitions, feasible maintenance actions, impulsive
post-decision states `s ⊕ a`, deterministic stationary policies, DMP parameters, fully active
component probabilities, and knapsack design constraints.

## Main declarations

* `Papers.arxiv_2504_12944.CompState`, `Papers.arxiv_2504_12944.DMPState`,
  `Papers.arxiv_2504_12944.card_compState`, `Papers.arxiv_2504_12944.card_dmpState`:
  single-component and parallel-system states and exact cardinalities.
* `Papers.arxiv_2504_12944.failStep`, `Papers.arxiv_2504_12944.repairStep`:
  single-event failure and repair-completion transitions.
* `Papers.arxiv_2504_12944.FeasibleAction`, `Papers.arxiv_2504_12944.postDecision`,
  `Papers.arxiv_2504_12944.DSPolicy`: feasible maintenance actions, impulsive post-decision
  operator, and deterministic stationary policies.
* `Papers.arxiv_2504_12944.DMPParams`, `Papers.arxiv_2504_12944.fullyActiveProb`,
  `Papers.arxiv_2504_12944.fullyActiveFailProb`: parallel-system parameters and stationary
  healthy/non-healthy probabilities under fully active maintenance.
* `Papers.arxiv_2504_12944.KnapsackConstraint`,
  `Papers.arxiv_2504_12944.KnapsackConstraint.Satisfies`: nonnegative linear knapsack design
  constraints `A x ≤ b`.

## Source correspondence

Corresponds to Section 2.1, Section 2.2, and Section 3.3 of `arXiv:2504.12944v2`
(`main_short.tex`). See `README.md` (`## Formalization Notes`) for notes on the state-space
cardinality formula proved in `card_compState`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Component and System State Space -/

/-- State of a single component type with `M` installed copies: `repairing` is `s_{i1}` (copies
currently under repair) and `damaged` is `s_{i2}` (damaged copies awaiting repair), subject to
`repairing + damaged ≤ M`. -/
@[ext]
structure CompState (M : ℕ) where
  /-- Number of copies currently under repair (`s_{i1}`). -/
  repairing : ℕ
  /-- Number of copies currently damaged and not under repair (`s_{i2}`). -/
  damaged : ℕ
  /-- Total non-healthy copies do not exceed the installed copy count `M`. -/
  sum_le : repairing + damaged ≤ M
  deriving DecidableEq

/-- Discrete measurable space on `CompState M`. -/
instance instMeasurableSpaceCompState (M : ℕ) : MeasurableSpace (CompState M) := ⊤

/-- Singletons are measurable in `CompState M`. -/
instance instMeasurableSingletonClassCompState (M : ℕ) :
    MeasurableSingletonClass (CompState M) :=
  ⟨fun _ ↦ trivial⟩

namespace CompState

variable {M : ℕ}

/-- Number of healthy copies `s_{i0} = M - s_{i1} - s_{i2}` of a component type. -/
def healthy (s : CompState M) : ℕ :=
  M - s.repairing - s.damaged

/-- Definitional equality for `CompState.healthy`. -/
lemma healthy_def (s : CompState M) : s.healthy = M - s.repairing - s.damaged := by
  dsimp only [healthy]

/-- Healthy, repairing, and damaged copies partition all `M` copies. -/
@[simp]
lemma healthy_add_repairing_add_damaged (s : CompState M) :
    s.healthy + s.repairing + s.damaged = M := by
  have h := s.sum_le
  rw [healthy_def]
  omega

/-- Upper bound on repairing copies. -/
lemma repairing_le (s : CompState M) : s.repairing ≤ M := by
  have h := s.sum_le; omega

/-- Upper bound on damaged copies. -/
lemma damaged_le (s : CompState M) : s.damaged ≤ M := by
  have h := s.sum_le; omega

/-- Upper bound on healthy copies. -/
lemma healthy_le (s : CompState M) : s.healthy ≤ M := by
  have h := s.healthy_add_repairing_add_damaged; omega

/-- Strict positivity of healthy copies characterized via `repairing + damaged < M`. -/
lemma healthy_pos_iff (s : CompState M) : 0 < s.healthy ↔ s.repairing + s.damaged < M := by
  have h := s.sum_le
  rw [healthy_def]
  omega

/-- Zero healthy copies characterized via `repairing + damaged = M`. -/
lemma healthy_eq_zero_iff (s : CompState M) : s.healthy = 0 ↔ s.repairing + s.damaged = M := by
  have h := s.sum_le
  rw [healthy_def]
  omega

/-- Component state in which all `M` copies are healthy (`(0, 0)`). -/
def allHealthy (M : ℕ) : CompState M :=
  ⟨0, 0, Nat.zero_le M⟩

/-- Component state in which all `M` copies are damaged and idle (`(0, M)`). -/
def allDamaged (M : ℕ) : CompState M :=
  ⟨0, M, by omega⟩

/-- Component state in which all `M` copies are currently under repair (`(M, 0)`). -/
def allRepairing (M : ℕ) : CompState M :=
  ⟨M, 0, by omega⟩

@[simp] lemma allHealthy_repairing (M : ℕ) : (allHealthy M).repairing = 0 := by
  dsimp only [allHealthy]

@[simp] lemma allHealthy_damaged (M : ℕ) : (allHealthy M).damaged = 0 := by
  dsimp only [allHealthy]

@[simp] lemma allHealthy_healthy (M : ℕ) : (allHealthy M).healthy = M := by
  simp [healthy_def]

@[simp] lemma allDamaged_repairing (M : ℕ) : (allDamaged M).repairing = 0 := by
  dsimp only [allDamaged]

@[simp] lemma allDamaged_damaged (M : ℕ) : (allDamaged M).damaged = M := by
  dsimp only [allDamaged]

@[simp] lemma allDamaged_healthy (M : ℕ) : (allDamaged M).healthy = 0 := by
  simp [healthy_def]

@[simp] lemma allRepairing_repairing (M : ℕ) : (allRepairing M).repairing = M := by
  dsimp only [allRepairing]

@[simp] lemma allRepairing_damaged (M : ℕ) : (allRepairing M).damaged = 0 := by
  dsimp only [allRepairing]

@[simp] lemma allRepairing_healthy (M : ℕ) : (allRepairing M).healthy = 0 := by
  simp [healthy_def]

/-- `CompState M` is always inhabited by `allHealthy M`. -/
instance instNonempty (M : ℕ) : Nonempty (CompState M) := ⟨allHealthy M⟩

/-- Failure event on a single component type: one healthy copy becomes damaged. -/
def fail (s : CompState M) (h : 0 < s.healthy) : CompState M :=
  ⟨s.repairing, s.damaged + 1, by
    have hlt := (healthy_pos_iff s).mp h
    omega⟩

/-- Repair completion event on a single component type: one repairing copy becomes healthy. -/
def completeRepair (s : CompState M) (h : 0 < s.repairing) : CompState M :=
  ⟨s.repairing - 1, s.damaged, by
    have hs := s.sum_le
    omega⟩

/-- Impulsive repair-start operation on a single component type: place `a` damaged copies into
repair. -/
def startRepair (s : CompState M) (a : ℕ) (ha : a ≤ s.damaged) : CompState M :=
  ⟨s.repairing + a, s.damaged - a, by
    have hs := s.sum_le
    omega⟩

@[simp] lemma fail_repairing (s : CompState M) (h : 0 < s.healthy) :
    (s.fail h).repairing = s.repairing := by
  dsimp only [fail]

@[simp] lemma fail_damaged (s : CompState M) (h : 0 < s.healthy) :
    (s.fail h).damaged = s.damaged + 1 := by
  dsimp only [fail]

@[simp] lemma fail_healthy (s : CompState M) (h : 0 < s.healthy) :
    (s.fail h).healthy = s.healthy - 1 := by
  have hs := s.healthy_add_repairing_add_damaged
  have h1 := (s.fail h).healthy_add_repairing_add_damaged
  simp only [fail_repairing, fail_damaged] at h1
  omega

@[simp] lemma completeRepair_repairing (s : CompState M) (h : 0 < s.repairing) :
    (s.completeRepair h).repairing = s.repairing - 1 := by
  dsimp only [completeRepair]

@[simp] lemma completeRepair_damaged (s : CompState M) (h : 0 < s.repairing) :
    (s.completeRepair h).damaged = s.damaged := by
  dsimp only [completeRepair]

@[simp] lemma completeRepair_healthy (s : CompState M) (h : 0 < s.repairing) :
    (s.completeRepair h).healthy = s.healthy + 1 := by
  have hs := s.healthy_add_repairing_add_damaged
  have h1 := (s.completeRepair h).healthy_add_repairing_add_damaged
  simp only [completeRepair_repairing, completeRepair_damaged] at h1
  omega

@[simp] lemma startRepair_repairing (s : CompState M) (a : ℕ) (ha : a ≤ s.damaged) :
    (s.startRepair a ha).repairing = s.repairing + a := by
  dsimp only [startRepair]

@[simp] lemma startRepair_damaged (s : CompState M) (a : ℕ) (ha : a ≤ s.damaged) :
    (s.startRepair a ha).damaged = s.damaged - a := by
  dsimp only [startRepair]

@[simp] lemma startRepair_healthy (s : CompState M) (a : ℕ) (ha : a ≤ s.damaged) :
    (s.startRepair a ha).healthy = s.healthy := by
  have hs := s.healthy_add_repairing_add_damaged
  have h1 := (s.startRepair a ha).healthy_add_repairing_add_damaged
  simp only [startRepair_repairing, startRepair_damaged] at h1
  omega

@[simp] lemma startRepair_zero (s : CompState M) :
    s.startRepair 0 (Nat.zero_le _) = s := by
  ext <;> simp

/-- Explicit bijection between `CompState M` and the dependent triangular index type. -/
def equivSigma (M : ℕ) : CompState M ≃ Σ r : Fin (M + 1), Fin (M + 1 - r.val) where
  toFun s :=
    ⟨⟨s.repairing, Nat.lt_succ_of_le s.repairing_le⟩,
      ⟨s.damaged, by have hs := s.sum_le; dsimp only; omega⟩⟩
  invFun p := ⟨p.1.val, p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩
  left_inv s := by ext <;> rfl
  right_inv p := by rcases p with ⟨⟨r, hr⟩, ⟨d, hd⟩⟩; rfl

/-- Finite enumeration of `CompState M`. -/
instance instFintype (M : ℕ) : Fintype (CompState M) :=
  Fintype.ofEquiv _ (equivSigma M).symm

end CompState

private lemma sum_sub_fin_succ (M : ℕ) :
    ∑ r : Fin (M + 1), (M + 1 - r.val) = (M + 1) * (M + 2) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left]
    have hstep : ∀ r : Fin (m + 1), m + 1 + 1 - r.val = (m + 1 - r.val) + 1 := fun r ↦ by
      have hr := r.isLt; omega
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ih]
    have h1 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h2 : 2 ∣ (m + 2) * (m + 3) := (Nat.even_mul_succ_self (m + 2)).two_dvd
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    have hmul : (m + 1 + 1) * (m + 1 + 2) = 2 * k₂ := by
      have : (m + 1 + 1) * (m + 1 + 2) = (m + 2) * (m + 3) := by nlinarith
      omega
    rw [hk₁, hmul]
    have hrel : 2 * k₁ + 2 * (m + 2) = 2 * k₂ := by
      have : (m + 1) * (m + 2) + 2 * (m + 2) = (m + 2) * (m + 3) := by
        nlinarith
      omega
    omega

/-- Exact cardinality of the single-component state space: `(M + 1) * (M + 2) / 2`. -/
theorem card_compState (M : ℕ) :
    Fintype.card (CompState M) = (M + 1) * (M + 2) / 2 := by
  rw [Fintype.card_congr (CompState.equivSigma M), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_sub_fin_succ M

/-- Full state space `\mathcal{S} = \prod_{i=1}^N \mathcal{S}_i` of the parallel-system DMP. -/
abbrev DMPState {N : ℕ} (M : Fin N → ℕ) :=
  (i : Fin N) → CompState (M i)

/-- Exact cardinality of the full DMP state space: `\prod_{i=1}^N (M_i + 1)(M_i + 2) / 2`. -/
theorem card_dmpState {N : ℕ} (M : Fin N → ℕ) :
    Fintype.card (DMPState M) = ∏ i : Fin N, (M i + 1) * (M i + 2) / 2 := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ card_compState (M i)

/-- State `s_3 = ((0, M_1), ..., (0, M_N))` in which every copy of every type is damaged and
awaiting repair. -/
def allDamagedState {N : ℕ} (M : Fin N → ℕ) : DMPState M :=
  fun i ↦ CompState.allDamaged (M i)

/-- State `s_2 = ((M_1, 0), ..., (M_N, 0))` in which every copy of every type is currently under
repair. -/
def allRepairingState {N : ℕ} (M : Fin N → ℕ) : DMPState M :=
  fun i ↦ CompState.allRepairing (M i)

/-- State `((0, 0), ..., (0, 0))` in which every copy of every type is healthy. -/
def allHealthyState {N : ℕ} (M : Fin N → ℕ) : DMPState M :=
  fun i ↦ CompState.allHealthy (M i)

@[simp] lemma allDamagedState_apply {N : ℕ} (M : Fin N → ℕ) (i : Fin N) :
    allDamagedState M i = CompState.allDamaged (M i) := by
  dsimp only [allDamagedState]

@[simp] lemma allRepairingState_apply {N : ℕ} (M : Fin N → ℕ) (i : Fin N) :
    allRepairingState M i = CompState.allRepairing (M i) := by
  dsimp only [allRepairingState]

@[simp] lemma allHealthyState_apply {N : ℕ} (M : Fin N → ℕ) (i : Fin N) :
    allHealthyState M i = CompState.allHealthy (M i) := by
  dsimp only [allHealthyState]

/-- Single-event failure transition `s + e_{i2}` on component type `i`. -/
def failStep {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).healthy) : DMPState M :=
  Function.update s i ((s i).fail h)

/-- Single-event repair completion transition `s - e_{i1}` on component type `i`. -/
def repairStep {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).repairing) : DMPState M :=
  Function.update s i ((s i).completeRepair h)

@[simp] lemma failStep_same {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).healthy) :
    failStep s i h i = (s i).fail h := by
  simp [failStep]

@[simp] lemma failStep_ne {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) {i j : Fin N}
    (h : 0 < (s i).healthy) (hij : j ≠ i) :
    failStep s i h j = s j := by
  simp [failStep, hij]

@[simp] lemma repairStep_same {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).repairing) :
    repairStep s i h i = (s i).completeRepair h := by
  simp [repairStep]

@[simp] lemma repairStep_ne {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) {i j : Fin N}
    (h : 0 < (s i).repairing) (hij : j ≠ i) :
    repairStep s i h j = s j := by
  simp [repairStep, hij]

/-- A failure step strictly changes the state. -/
lemma failStep_ne_self {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).healthy) : failStep s i h ≠ s := by
  intro heq
  have h1 := congrArg (fun u : DMPState M ↦ (u i).damaged) heq
  simp only [failStep_same, CompState.fail_damaged] at h1
  omega

/-- A repair completion step strictly changes the state. -/
lemma repairStep_ne_self {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i : Fin N)
    (h : 0 < (s i).repairing) : repairStep s i h ≠ s := by
  intro heq
  have h1 := congrArg (fun u : DMPState M ↦ (u i).repairing) heq
  simp only [repairStep_same, CompState.completeRepair_repairing] at h1
  omega

/-- Failure and repair completion transitions from the same state never coincide. -/
lemma failStep_ne_repairStep {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (i j : Fin N)
    (hi : 0 < (s i).healthy) (hj : 0 < (s j).repairing) :
    failStep s i hi ≠ repairStep s j hj := by
  intro heq
  have h1 := congrArg (fun u : DMPState M ↦ (u i).damaged) heq
  by_cases hij : i = j
  · subst hij
    simp only [failStep_same, repairStep_same, CompState.fail_damaged,
      CompState.completeRepair_damaged] at h1
    omega
  · simp only [failStep_same, repairStep_ne _ _ hij, CompState.fail_damaged] at h1
    omega

/-- Failures of distinct component types produce distinct successor states. -/
lemma failStep_inj_index {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) {i j : Fin N}
    (hi : 0 < (s i).healthy) (hj : 0 < (s j).healthy)
    (heq : failStep s i hi = failStep s j hj) : i = j := by
  by_contra hij
  have h1 := congrArg (fun u : DMPState M ↦ (u i).damaged) heq
  simp only [failStep_same, failStep_ne _ _ hij, CompState.fail_damaged] at h1
  omega

/-- Repair completions of distinct component types produce distinct successor states. -/
lemma repairStep_inj_index {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) {i j : Fin N}
    (hi : 0 < (s i).repairing) (hj : 0 < (s j).repairing)
    (heq : repairStep s i hi = repairStep s j hj) : i = j := by
  by_contra hij
  have h1 := congrArg (fun u : DMPState M ↦ (u i).repairing) heq
  simp only [repairStep_same, repairStep_ne _ _ hij, CompState.completeRepair_repairing] at h1
  omega

/-! ### 2. Feasible Actions, Post-Decision State, and Policies -/

/-- Feasible maintenance action `a ∈ \mathcal{A}(s)` specifying how many damaged copies `a_i` of
each type `i` to place into repair (`0 ≤ a_i ≤ s_{i2}`). -/
@[ext]
structure FeasibleAction {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) where
  /-- Number of damaged copies of type `i` placed into repair. -/
  start : Fin N → ℕ
  /-- Cannot start more repairs than damaged copies available. -/
  start_le : ∀ i, start i ≤ (s i).damaged
  deriving DecidableEq

namespace FeasibleAction

variable {N : ℕ} {M : Fin N → ℕ}

/-- The zero (do-nothing) action `0 ∈ \mathcal{A}(s)`. -/
def zero (s : DMPState M) : FeasibleAction s :=
  ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩

/-- The fully active action placing all damaged copies immediately into repair. -/
def fullyActive (s : DMPState M) : FeasibleAction s :=
  ⟨fun i ↦ (s i).damaged, fun _ ↦ le_rfl⟩

@[simp] lemma zero_start (s : DMPState M) (i : Fin N) : (zero s).start i = 0 := by
  dsimp only [zero]

@[simp] lemma fullyActive_start (s : DMPState M) (i : Fin N) :
    (fullyActive s).start i = (s i).damaged := by
  dsimp only [fullyActive]

/-- Every state admits at least the zero action. -/
instance instNonempty (s : DMPState M) : Nonempty (FeasibleAction s) := ⟨zero s⟩

/-- Bijection between `FeasibleAction s` and the bounded product of `Fin` types. -/
def equivPi (s : DMPState M) : FeasibleAction s ≃ ((i : Fin N) → Fin ((s i).damaged + 1)) where
  toFun a i := ⟨a.start i, Nat.lt_succ_of_le (a.start_le i)⟩
  invFun f := ⟨fun i ↦ (f i).val, fun i ↦ Nat.lt_succ_iff.mp (f i).isLt⟩
  left_inv a := by ext i; rfl
  right_inv f := by ext i; rfl

/-- Finite enumeration of feasible actions at state `s`. -/
instance instFintype (s : DMPState M) : Fintype (FeasibleAction s) :=
  Fintype.ofEquiv _ (equivPi s).symm

end FeasibleAction

/-- Impulsive post-decision state `s ⊕ a` obtained by immediately moving `a_i` damaged copies of
each component type `i` into repair. -/
def postDecision {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) (a : FeasibleAction s) : DMPState M :=
  fun i ↦ (s i).startRepair (a.start i) (a.start_le i)

@[simp] lemma postDecision_repairing {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) (i : Fin N) :
    (postDecision s a i).repairing = (s i).repairing + a.start i := by
  dsimp only [postDecision]
  exact CompState.startRepair_repairing (s i) (a.start i) (a.start_le i)

@[simp] lemma postDecision_damaged {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) (i : Fin N) :
    (postDecision s a i).damaged = (s i).damaged - a.start i := by
  dsimp only [postDecision]
  exact CompState.startRepair_damaged (s i) (a.start i) (a.start_le i)

@[simp] lemma postDecision_healthy {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) (i : Fin N) :
    (postDecision s a i).healthy = (s i).healthy := by
  dsimp only [postDecision]
  exact CompState.startRepair_healthy (s i) (a.start i) (a.start_le i)

@[simp] lemma postDecision_zero {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) :
    postDecision s (FeasibleAction.zero s) = s := by
  funext i
  dsimp only [postDecision]
  simpa only [FeasibleAction.zero_start] using CompState.startRepair_zero (s i)

/-- `s ⊕ a = s` if and only if `a = 0`. -/
lemma postDecision_eq_self_iff {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) : postDecision s a = s ↔ a = FeasibleAction.zero s := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun u : DMPState M ↦ (u i).repairing) h
    rw [postDecision_repairing] at hi
    rw [FeasibleAction.zero_start]
    omega
  · rintro rfl
    exact postDecision_zero s

/-- A failure transition from the post-decision state `s ⊕ a` never returns to `s`. -/
lemma failStep_postDecision_ne_self {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) (i : Fin N) (h : 0 < (postDecision s a i).healthy) :
    failStep (postDecision s a) i h ≠ s := by
  intro heq
  have hr := congrArg (fun u : DMPState M ↦ (u i).repairing) heq
  have hd := congrArg (fun u : DMPState M ↦ (u i).damaged) heq
  simp only [failStep_same, CompState.fail_repairing, CompState.fail_damaged,
    postDecision_repairing, postDecision_damaged] at hr hd
  omega

/-- A repair-completion transition from the post-decision state `s ⊕ a` never returns to `s`. -/
lemma repairStep_postDecision_ne_self {N : ℕ} {M : Fin N → ℕ} (s : DMPState M)
    (a : FeasibleAction s) (i : Fin N) (h : 0 < (postDecision s a i).repairing) :
    repairStep (postDecision s a) i h ≠ s := by
  intro heq
  have hr := congrArg (fun u : DMPState M ↦ (u i).repairing) heq
  have hd := congrArg (fun u : DMPState M ↦ (u i).damaged) heq
  have hle := a.start_le i
  have hpos : 0 < (s i).repairing + a.start i := by rwa [postDecision_repairing] at h
  simp only [repairStep_same, CompState.completeRepair_repairing, CompState.completeRepair_damaged,
    postDecision_repairing, postDecision_damaged] at hr hd
  omega

/-- A deterministic stationary (DS) policy maps each state `s` to a feasible action
`μ s ∈ \mathcal{A}(s)`. -/
abbrev DSPolicy {N : ℕ} (M : Fin N → ℕ) :=
  (s : DMPState M) → FeasibleAction s

/-- The always-idle (zero) deterministic stationary policy. -/
def zeroPolicy {N : ℕ} (M : Fin N → ℕ) : DSPolicy M :=
  fun s ↦ FeasibleAction.zero s

/-- The fully active deterministic stationary policy (immediately repair all damaged copies). -/
def fullyActivePolicy {N : ℕ} (M : Fin N → ℕ) : DSPolicy M :=
  fun s ↦ FeasibleAction.fullyActive s

@[simp] lemma zeroPolicy_apply {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) :
    zeroPolicy M s = FeasibleAction.zero s := by
  dsimp only [zeroPolicy]

@[simp] lemma fullyActivePolicy_apply {N : ℕ} (M : Fin N → ℕ) (s : DMPState M) :
    fullyActivePolicy M s = FeasibleAction.fullyActive s := by
  dsimp only [fullyActivePolicy]

/-! ### 3. DMP Parameters, Fully Active Probabilities, and Knapsack Constraints -/

/-- Parameters of a parallel-system Dynamic Maintenance Problem with `N` component types. -/
structure DMPParams (N : ℕ) where
  /-- Installed copy counts `M_i` of each component type `i`. -/
  copies : Fin N → ℕ
  /-- Failure rates `\alpha_i > 0`. -/
  failRate : Fin N → ℝ
  /-- Repair completion rates `\tau_i > 0`. -/
  repairRate : Fin N → ℝ
  /-- Usage cost rates `c_i`. -/
  usageCost : Fin N → ℝ
  /-- Repair cost rates `r_i`. -/
  repairCost : Fin N → ℝ
  /-- Strict positivity of failure rates. -/
  failRate_pos : ∀ i, 0 < failRate i
  /-- Strict positivity of repair completion rates. -/
  repairRate_pos : ∀ i, 0 < repairRate i

/-- Stationary probability `p_i = \tau_i / (\tau_i + \alpha_i)` that a component of type `i` is
healthy under the fully active maintenance policy. -/
noncomputable def fullyActiveProb {N : ℕ} (P : DMPParams N) (i : Fin N) : ℝ :=
  P.repairRate i / (P.repairRate i + P.failRate i)

/-- Stationary probability `q_i = \alpha_i / (\tau_i + \alpha_i)` that a component of type `i` is
non-healthy (under repair) under the fully active maintenance policy. -/
noncomputable def fullyActiveFailProb {N : ℕ} (P : DMPParams N) (i : Fin N) : ℝ :=
  P.failRate i / (P.repairRate i + P.failRate i)

/-- Definitional equality for `fullyActiveProb`. -/
lemma fullyActiveProb_def {N : ℕ} (P : DMPParams N) (i : Fin N) :
    fullyActiveProb P i = P.repairRate i / (P.repairRate i + P.failRate i) := by
  dsimp only [fullyActiveProb]

/-- Definitional equality for `fullyActiveFailProb`. -/
lemma fullyActiveFailProb_def {N : ℕ} (P : DMPParams N) (i : Fin N) :
    fullyActiveFailProb P i = P.failRate i / (P.repairRate i + P.failRate i) := by
  dsimp only [fullyActiveFailProb]

lemma fullyActiveProb_pos {N : ℕ} (P : DMPParams N) (i : Fin N) :
    0 < fullyActiveProb P i := by
  rw [fullyActiveProb_def]
  exact div_pos (P.repairRate_pos i) (add_pos (P.repairRate_pos i) (P.failRate_pos i))

lemma fullyActiveFailProb_pos {N : ℕ} (P : DMPParams N) (i : Fin N) :
    0 < fullyActiveFailProb P i := by
  rw [fullyActiveFailProb_def]
  exact div_pos (P.failRate_pos i) (add_pos (P.repairRate_pos i) (P.failRate_pos i))

@[simp] lemma fullyActiveProb_add_failProb {N : ℕ} (P : DMPParams N) (i : Fin N) :
    fullyActiveProb P i + fullyActiveFailProb P i = 1 := by
  rw [fullyActiveProb_def, fullyActiveFailProb_def, ← add_div,
    div_self (ne_of_gt (add_pos (P.repairRate_pos i) (P.failRate_pos i)))]

lemma fullyActiveProb_lt_one {N : ℕ} (P : DMPParams N) (i : Fin N) :
    fullyActiveProb P i < 1 := by
  linarith [fullyActiveProb_add_failProb P i, fullyActiveFailProb_pos P i]

lemma fullyActiveFailProb_lt_one {N : ℕ} (P : DMPParams N) (i : Fin N) :
    fullyActiveFailProb P i < 1 := by
  linarith [fullyActiveProb_add_failProb P i, fullyActiveProb_pos P i]

lemma one_sub_fullyActiveProb {N : ℕ} (P : DMPParams N) (i : Fin N) :
    1 - fullyActiveProb P i = fullyActiveFailProb P i := by
  linarith [fullyActiveProb_add_failProb P i]

lemma one_sub_fullyActiveFailProb {N : ℕ} (P : DMPParams N) (i : Fin N) :
    1 - fullyActiveFailProb P i = fullyActiveProb P i := by
  linarith [fullyActiveProb_add_failProb P i]

/-- Linear knapsack constraints `A x ≤ b` with nonnegative entries `A ≥ 0` and `b ≥ 0`. -/
structure KnapsackConstraint (K N : ℕ) where
  /-- Nonnegative constraint coefficient matrix `A`. -/
  A : Matrix (Fin K) (Fin N) ℝ
  /-- Nonnegative right-hand-side resource budgets `b`. -/
  b : Fin K → ℝ
  /-- All entries of `A` are nonnegative. -/
  A_nonneg : ∀ j i, 0 ≤ A j i
  /-- All entries of `b` are nonnegative. -/
  b_nonneg : ∀ j, 0 ≤ b j

/-- Feasibility of an integer copy-count design vector `x : Fin N → ℕ` under knapsack constraints
`A x ≤ b`. -/
def KnapsackConstraint.Satisfies {K N : ℕ} (kc : KnapsackConstraint K N)
    (x : Fin N → ℕ) : Prop :=
  ∀ j : Fin K, ∑ i : Fin N, kc.A j i * (x i : ℝ) ≤ kc.b j

/-- Definitional equality for `KnapsackConstraint.Satisfies`. -/
lemma KnapsackConstraint.satisfies_def {K N : ℕ} (kc : KnapsackConstraint K N)
    (x : Fin N → ℕ) :
    kc.Satisfies x = (∀ j : Fin K, ∑ i : Fin N, kc.A j i * (x i : ℝ) ≤ kc.b j) := by
  dsimp only [KnapsackConstraint.Satisfies]

@[simp] lemma KnapsackConstraint.satisfies_iff {K N : ℕ} {kc : KnapsackConstraint K N}
    {x : Fin N → ℕ} :
    kc.Satisfies x ↔ ∀ j : Fin K, ∑ i : Fin N, kc.A j i * (x i : ℝ) ≤ kc.b j := by
  rw [KnapsackConstraint.satisfies_def]

/-- Downward monotonicity of knapsack feasibility when `A ≥ 0`. -/
lemma KnapsackConstraint.Satisfies.anti {K N : ℕ} {kc : KnapsackConstraint K N}
    {x y : Fin N → ℕ} (hy : kc.Satisfies y) (hxy : ∀ i, x i ≤ y i) :
    kc.Satisfies x := fun j ↦ by
  refine le_trans ?_ (hy j)
  refine Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hxy i)) (kc.A_nonneg j i)

/-- The zero design always satisfies nonnegative knapsack constraints. -/
lemma KnapsackConstraint.satisfies_zero {K N : ℕ} (kc : KnapsackConstraint K N) :
    kc.Satisfies (fun _ ↦ 0) := fun j ↦ by
  simpa using kc.b_nonneg j

end Papers.arxiv_2504_12944
