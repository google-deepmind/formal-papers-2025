module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Core Definitions for Finite-Horizon Vector-Valued Markov Decision Processes

This module defines the foundational objects of Mifrani and Noll's finite-horizon vector-valued
Markov decision process (vMDP) framework:

- Pareto maximization efficiency (`IsEfficientVal`, `efficientValSet`, `IsEfficientSol`) and its
  exact equivalence with `Multiobjective.IsEfficient` on negated objectives.
- Finite-horizon non-stationary vector-valued Markov decision processes (`VMDP`), Markovian
  randomized decision rules (`DecisionRule`), policies (`Policy`), deterministic policies
  (`IsDeterministic`, `DetSelector`, `detPolicy`), and the canonical trajectory space
  (`Trajectory`).
- Trajectory probability mass functions and `MeasureTheory.Measure` probability measures
  (`trajPMFGiven`, `trajMeasureGiven`, `trajPMF`, `trajMeasure`), marginal state distributions
  (`stateDistGiven`), and Bochner expected total rewards (`expectedRewardFrom`, `policyValue`,
  `valueSet`, `IsEfficientPolicy`).

## Main declarations

- `IsEfficientVal`, `efficientValSet`, `IsEfficientSol`,
  `isEfficientSol_iff_multiobjective_isEfficient_neg`, `incomparable_of_isEfficientVal`.
- `VMDP`, `DecisionRule`, `Policy`, `actionProb`, `IsDeterministicRule`, `IsDeterministic`,
  `DetSelector`, `detPolicy`, `detSelectorEquivDetPolicy`.
- `Trajectory`, `trajPMFGiven`, `trajMeasureGiven`, `trajPMF`, `trajMeasure`, `stateDistGiven`,
  `trajMeasureGiven_state`, `trajMeasureGiven_state_action`, `trajTotalReward`,
  `expectedRewardFrom`, `policyValue`, `valueSet`, `IsEfficientPolicy`.

## Source correspondence

Corresponds to Section 2 of
`pjo-sample_1_.tex` (`arXiv:2502.13697`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_13697

/-! ### Pareto Efficiency for Vector Maximization -/

section ParetoMax

variable {X : Type*} {k : ℕ}

/-- A vector `v ∈ V ⊆ ℝ^k` is Pareto efficient (maximal for the product order `≤`) in `V` if no
`v' ∈ V` satisfies `v ≤ v'` and `v' ≠ v`. -/
def IsEfficientVal (V : Set (Fin k → ℝ)) (v : Fin k → ℝ) : Prop :=
  v ∈ V ∧ ∀ v' ∈ V, v ≤ v' → v' = v

/-- Definitional equality for `IsEfficientVal`. -/
theorem isEfficientVal_def (V : Set (Fin k → ℝ)) (v : Fin k → ℝ) :
    IsEfficientVal V v = (v ∈ V ∧ ∀ v' ∈ V, v ≤ v' → v' = v) := by rfl

/-- Characterization of `IsEfficientVal`. -/
@[simp]
theorem isEfficientVal_iff {V : Set (Fin k → ℝ)} {v : Fin k → ℝ} :
    IsEfficientVal V v ↔ v ∈ V ∧ ∀ v' ∈ V, v ≤ v' → v' = v := by rfl

/-- Characterization of `IsEfficientVal` via strict product dominance `v < v'`. -/
theorem isEfficientVal_iff_not_lt {V : Set (Fin k → ℝ)} {v : Fin k → ℝ} :
    IsEfficientVal V v ↔ v ∈ V ∧ ∀ v' ∈ V, ¬ v < v' := by
  simp only [isEfficientVal_iff, lt_iff_le_and_ne, not_and, Classical.not_not]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hle ↦ (h hle).symm, fun h hle ↦ (h hle).symm⟩

/-- The efficient value set `\mathscr{E}(V)` of a subset `V ⊆ ℝ^k`. -/
def efficientValSet (V : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {v | IsEfficientVal V v}

/-- Definitional equality for `efficientValSet`. -/
theorem efficientValSet_def (V : Set (Fin k → ℝ)) :
    efficientValSet V = {v | IsEfficientVal V v} := by rfl

/-- Membership characterization for `efficientValSet`. -/
@[simp]
theorem mem_efficientValSet_iff {V : Set (Fin k → ℝ)} {v : Fin k → ℝ} :
    v ∈ efficientValSet V ↔ IsEfficientVal V v := by rfl

/-- Distinct elements of the efficient value set `\mathscr{E}(V)` are incomparable. -/
theorem incomparable_of_isEfficientVal {V : Set (Fin k → ℝ)} {v v' : Fin k → ℝ}
    (hv : IsEfficientVal V v) (hv' : IsEfficientVal V v') (hne : v ≠ v') :
    ¬ v ≤ v' ∧ ¬ v' ≤ v :=
  ⟨fun h ↦ hne (hv.2 v' hv'.1 h).symm, fun h ↦ hne (hv'.2 v hv.1 h)⟩

/-- A feasible point `x ∈ P` is an efficient solution of `V-max f(x)` over `P` if `f x` is
efficient in the value set `f '' P`. -/
def IsEfficientSol (P : Set X) (f : X → Fin k → ℝ) (x : X) : Prop :=
  x ∈ P ∧ IsEfficientVal (f '' P) (f x)

/-- Definitional equality for `IsEfficientSol`. -/
theorem isEfficientSol_def (P : Set X) (f : X → Fin k → ℝ) (x : X) :
    IsEfficientSol P f x = (x ∈ P ∧ IsEfficientVal (f '' P) (f x)) := by rfl

/-- Characterization of `IsEfficientSol` in terms of feasible points. -/
@[simp]
theorem isEfficientSol_iff {P : Set X} {f : X → Fin k → ℝ} {x : X} :
    IsEfficientSol P f x ↔ x ∈ P ∧ ∀ y ∈ P, f x ≤ f y → f y = f x := by
  simp only [IsEfficientSol, isEfficientVal_iff, Set.mem_image]
  constructor
  · rintro ⟨hx, _, hmax⟩
    exact ⟨hx, fun y hy hle ↦ hmax (f y) ⟨y, hy, rfl⟩ hle⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hle
    exact hmax y hy hle

/-- Exact bridge between vector maximization efficiency (`IsEfficientSol`) and canonical
minimization efficiency (`Multiobjective.IsEfficient`) on negated objectives. -/
theorem isEfficientSol_iff_multiobjective_isEfficient_neg {P : Set X} {f : X → Fin k → ℝ} {x : X} :
    IsEfficientSol P f x ↔ Multiobjective.IsEfficient P (fun y ↦ -f y) x := by
  rw [isEfficientSol_iff, Multiobjective.isEfficient_iff_eq_of_le]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ by
    simp only [neg_le_neg_iff, neg_inj]

/-- The image of the efficient solution set `P_E` equals the efficient value set
`\mathscr{E}(f(P))`. -/
theorem image_efficientSolSet_eq (P : Set X) (f : X → Fin k → ℝ) :
    f '' {x | IsEfficientSol P f x} = efficientValSet (f '' P) := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_efficientValSet_iff, isEfficientSol_iff,
    isEfficientVal_iff]
  constructor
  · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hle
    exact hmax y hy hle
  · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
    exact ⟨x, ⟨hx, fun y hy hle ↦ hmax (f y) ⟨y, hy, rfl⟩ hle⟩, rfl⟩

end ParetoMax

/-! ### Finite-Horizon Vector-Valued Markov Decision Processes -/

/-- A non-stationary finite-horizon vector-valued Markov decision process (vMDP) with
`T = numDecisionEpochs + 1 ≥ 2` epochs, finite state space `Fin numStates`, state-dependent finite
action sets `Fin (numActions s)` with at least one state having strictly more than one action,
vector-valued rewards in `Fin numObjectives → ℝ`, transition kernels in `PMF (Fin numStates)`, and
strictly positive initial state distribution `initDist`. -/
structure VMDP where
  /-- Number of decision epochs `T - 1 ≥ 1`. -/
  numDecisionEpochs : ℕ
  /-- Positivity of the number of decision epochs (`T ≥ 2`). -/
  numDecisionEpochs_pos : 0 < numDecisionEpochs
  /-- Number of states `S ≥ 1`. -/
  numStates : ℕ
  /-- Positivity of the number of states. -/
  numStates_pos : 0 < numStates
  /-- Number of actions `k_s ≥ 1` available in state `s`. -/
  numActions : Fin numStates → ℕ
  /-- Every state admits at least one available action. -/
  numActions_pos : ∀ s, 0 < numActions s
  /-- At least one state has strictly more than one action (`k_s > 1`). -/
  exists_two_le_numActions : ∃ s, 1 < numActions s
  /-- Number of scalar reward criteria `k`. -/
  numObjectives : ℕ
  /-- Immediate vector reward `R_t(s, a) ∈ ℝ^k` at decision epoch `t`. -/
  reward : Fin numDecisionEpochs → (s : Fin numStates) → Fin (numActions s) →
    Fin numObjectives → ℝ
  /-- Terminal vector reward `R_T(s) ∈ ℝ^k` at epoch `T`. -/
  termReward : Fin numStates → Fin numObjectives → ℝ
  /-- Transition probability kernel `p_t(· | s, a) ∈ PMF (Fin numStates)`. -/
  transProb : Fin numDecisionEpochs → (s : Fin numStates) → Fin (numActions s) →
    PMF (Fin numStates)
  /-- Initial state distribution `α(s) > 0`. -/
  initDist : Fin numStates → ℝ
  /-- Strict positivity of the initial state probabilities. -/
  initDist_pos : ∀ s, 0 < initDist s
  /-- Normalization `∑ s, α(s) = 1`. -/
  sum_initDist : ∑ s, initDist s = 1

namespace VMDP

variable (M : VMDP)

/-- The horizon `T = numDecisionEpochs + 1 ≥ 2`. -/
def horizon : ℕ := M.numDecisionEpochs + 1

/-- Definitional equality for `VMDP.horizon`. -/
theorem horizon_def : M.horizon = M.numDecisionEpochs + 1 := by rfl

/-- The horizon satisfies `2 ≤ T`. -/
theorem two_le_horizon : 2 ≤ M.horizon := by
  have := M.numDecisionEpochs_pos
  rw [horizon_def]; omega

/-- Canonical default action (`a = 1` in 1-based paper indexing) available in state `s`. -/
def defaultAction (s : Fin M.numStates) : Fin (M.numActions s) :=
  ⟨0, M.numActions_pos s⟩

/-- Definitional equality for `VMDP.defaultAction`. -/
theorem defaultAction_def (s : Fin M.numStates) :
    M.defaultAction s = ⟨0, M.numActions_pos s⟩ := by rfl

/-- Real-valued transition probability `p_t(j | s, a) = (transProb t s a j).toReal`. -/
noncomputable def transProbReal (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) (j : Fin M.numStates) : ℝ :=
  (M.transProb t s a j).toReal

/-- Definitional equality for `VMDP.transProbReal`. -/
theorem transProbReal_def (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) (j : Fin M.numStates) :
    M.transProbReal t s a j = (M.transProb t s a j).toReal := by rfl

/-- Nonnegativity of real transition probabilities. -/
theorem transProbReal_nonneg (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) (j : Fin M.numStates) : 0 ≤ M.transProbReal t s a j :=
  ENNReal.toReal_nonneg

/-- Normalization of real transition probabilities `∑ j, p_t(j | s, a) = 1`. -/
@[simp]
theorem sum_transProbReal (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) : ∑ j, M.transProbReal t s a j = 1 :=
  PMF.sum_toReal_eq_one (M.transProb t s a)

/-- Positivity of `transProbReal` in terms of the underlying `PMF`. -/
theorem transProbReal_pos_iff (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) (j : Fin M.numStates) :
    0 < M.transProbReal t s a j ↔ M.transProb t s a j ≠ 0 := by
  rw [transProbReal_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, (PMF.apply_ne_top _ _).lt_top⟩⟩

/-- Initial state distribution bundled as a `PMF (Fin M.numStates)`. -/
noncomputable def initPMF : PMF (Fin M.numStates) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (M.initDist s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ (M.initDist_pos s).le), M.sum_initDist,
      ENNReal.ofReal_one]

/-- Evaluation of `initPMF` at a state `s`. -/
@[simp]
theorem initPMF_apply (s : Fin M.numStates) :
    M.initPMF s = ENNReal.ofReal (M.initDist s) := by rfl

/-- Real value of `initPMF` recovers `initDist`. -/
theorem initPMF_toReal (s : Fin M.numStates) :
    (M.initPMF s).toReal = M.initDist s :=
  ENNReal.toReal_ofReal (M.initDist_pos s).le

/-- A Markovian randomized decision rule selects a probability distribution over
`Fin (numActions s)` for each state `s`. -/
abbrev DecisionRule : Type :=
  (s : Fin M.numStates) → PMF (Fin (M.numActions s))

/-- A Markovian randomized policy `π = (π₁, …, π_{T-1})` specifies one decision rule per decision
epoch. -/
abbrev Policy : Type :=
  Fin M.numDecisionEpochs → M.DecisionRule

/-- Probability `q(a | s, π_t)` of selecting action `a` in state `s` at epoch `t` under `π`. -/
noncomputable def actionProb (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) : ℝ :=
  (π t s a).toReal

/-- Definitional equality for `VMDP.actionProb`. -/
theorem actionProb_def (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.actionProb π t s a = (π t s a).toReal := by rfl

/-- Nonnegativity of action probabilities. -/
theorem actionProb_nonneg (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) : 0 ≤ M.actionProb π t s a :=
  ENNReal.toReal_nonneg

/-- Normalization `∑ a, q(a | s, π_t) = 1`. -/
@[simp]
theorem sum_actionProb (π : M.Policy) (t : Fin M.numDecisionEpochs) (s : Fin M.numStates) :
    ∑ a, M.actionProb π t s a = 1 :=
  PMF.sum_toReal_eq_one (π t s)

/-- Positivity of `actionProb` in terms of `π t s a ≠ 0`. -/
theorem actionProb_pos_iff (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    0 < M.actionProb π t s a ↔ π t s a ≠ 0 := by
  rw [actionProb_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ h.1.ne', fun h ↦ ⟨pos_iff_ne_zero.mpr h, (PMF.apply_ne_top _ _).lt_top⟩⟩

/-- A decision rule is deterministic if at every state `s` it places mass `1` on a single action. -/
def IsDeterministicRule (d : M.DecisionRule) : Prop :=
  ∀ s, ∃ a, d s = PMF.pure a

/-- Definitional equality for `VMDP.IsDeterministicRule`. -/
theorem isDeterministicRule_def (d : M.DecisionRule) :
    M.IsDeterministicRule d = ∀ s, ∃ a, d s = PMF.pure a := by rfl

/-- Characterization of `IsDeterministicRule` via `q(a | s, d) = 1`. -/
theorem isDeterministicRule_iff_actionProb {d : M.DecisionRule} :
    M.IsDeterministicRule d ↔ ∀ s, ∃ a, (d s a).toReal = 1 := by
  refine forall_congr' fun s ↦ exists_congr fun a ↦ ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  ext a'
  have ha1 : d s a = 1 := by
    have hne : d s a ≠ ⊤ := PMF.apply_ne_top (d s) a
    have := congrArg ENNReal.ofReal h
    simpa [ENNReal.ofReal_toReal hne] using this
  by_cases ha' : a' = a
  · subst ha'; simp [ha1]
  · simp only [PMF.pure_apply, ha', ↓reduceIte]
    have hsum : ∑ b, (d s b).toReal = 1 := PMF.sum_toReal_eq_one (d s)
    have hrest : ∑ b ∈ Finset.univ.erase a, (d s b).toReal = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun b ↦ (d s b).toReal) (Finset.mem_univ a)
      linarith
    have hzero : (d s a').toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hrest a'
        (Finset.mem_erase.mpr ⟨ha', Finset.mem_univ a'⟩)
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (PMF.apply_ne_top (d s) a')

/-- A policy is deterministic (`π ∈ Π^D`) if every constituent decision rule is deterministic. -/
def IsDeterministic (π : M.Policy) : Prop :=
  ∀ t, M.IsDeterministicRule (π t)

/-- Definitional equality for `VMDP.IsDeterministic`. -/
theorem isDeterministic_def (π : M.Policy) :
    M.IsDeterministic π = ∀ t, M.IsDeterministicRule (π t) := by rfl

/-- Characterization of `IsDeterministic`. -/
@[simp]
theorem isDeterministic_iff {π : M.Policy} :
    M.IsDeterministic π ↔ ∀ t s, ∃ a, π t s = PMF.pure a := by rfl

/-- Characterization of `IsDeterministic` via `actionProb`. -/
theorem isDeterministic_iff_actionProb {π : M.Policy} :
    M.IsDeterministic π ↔ ∀ t s, ∃ a, M.actionProb π t s a = 1 :=
  forall_congr' fun _ ↦ M.isDeterministicRule_iff_actionProb

/-- Explicit action selector `(t, s) ↦ a_{s,t} ∈ Fin (numActions s)` specifying a deterministic
policy. -/
abbrev DetSelector : Type :=
  Fin M.numDecisionEpochs → (s : Fin M.numStates) → Fin (M.numActions s)

/-- The deterministic policy induced by an action selector `sel`. -/
noncomputable def detPolicy (sel : M.DetSelector) : M.Policy :=
  fun t s ↦ PMF.pure (sel t s)

/-- Definitional equality for `VMDP.detPolicy`. -/
theorem detPolicy_def (sel : M.DetSelector) :
    M.detPolicy sel = fun t s ↦ PMF.pure (sel t s) := by rfl

/-- Evaluation of `detPolicy` at epoch `t` and state `s`. -/
@[simp]
theorem detPolicy_apply (sel : M.DetSelector) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) : M.detPolicy sel t s = PMF.pure (sel t s) := by rfl

/-- Action probabilities of a deterministic policy `detPolicy sel`. -/
@[simp]
theorem actionProb_detPolicy (sel : M.DetSelector) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.actionProb (M.detPolicy sel) t s a = if a = sel t s then 1 else 0 := by
  rw [actionProb_def, detPolicy_apply, PMF.pure_apply]
  split_ifs <;> simp

/-- Every `detPolicy sel` is deterministic. -/
theorem isDeterministic_detPolicy (sel : M.DetSelector) : M.IsDeterministic (M.detPolicy sel) :=
  fun t s ↦ ⟨sel t s, rfl⟩

private theorem pmf_pure_injective {α : Type*} {a b : α} (h : PMF.pure a = PMF.pure b) :
    a = b := by
  have hval := congrArg (fun p : PMF α ↦ p a) h
  simp only [PMF.pure_apply_self, PMF.pure_apply] at hval
  by_contra hne
  simp [hne] at hval

/-- `detPolicy` is injective on action selectors. -/
theorem detPolicy_injective : Function.Injective M.detPolicy := by
  intro sel₁ sel₂ h
  funext t s
  exact pmf_pure_injective (congrFun (congrFun h t) s)

/-- Canonical equivalence between deterministic action selectors and deterministic policies
`Π^D`. -/
noncomputable def detSelectorEquivDetPolicy :
    M.DetSelector ≃ {π : M.Policy // M.IsDeterministic π} where
  toFun sel := ⟨M.detPolicy sel, M.isDeterministic_detPolicy sel⟩
  invFun π t s := (π.2 t s).choose
  left_inv sel := by
    funext t s
    exact pmf_pure_injective (M.isDeterministic_detPolicy sel t s).choose_spec.symm
  right_inv π := by
    apply Subtype.ext
    funext t s
    exact (π.2 t s).choose_spec.symm

/-- Number of deterministic policies equals `(∏ s, k_s)^(T - 1)`. -/
theorem card_detSelector :
    Fintype.card M.DetSelector =
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
  simp [Fintype.card_pi, Fintype.card_fin]

/-! ### Trajectories, Probability Measures, and Expected Total Rewards -/

/-- A state-action trajectory `(s_1, a_1, …, s_{T-1}, a_{T-1}, s_T)` over all `T` epochs. -/
@[ext]
structure Trajectory where
  /-- State occupied at each epoch `t ∈ {0, …, T - 1}`. -/
  state : Fin (M.numDecisionEpochs + 1) → Fin M.numStates
  /-- Action selected at each decision epoch `t ∈ {0, …, T - 2}`. -/
  action : (t : Fin M.numDecisionEpochs) → Fin (M.numActions (state t.castSucc))

/-- Sigma-type representation of `Trajectory` used to equip it with `Fintype` and `DecidableEq`. -/
def trajectoryEquivSigma :
    M.Trajectory ≃
      (state : Fin (M.numDecisionEpochs + 1) → Fin M.numStates) ×
        ((t : Fin M.numDecisionEpochs) → Fin (M.numActions (state t.castSucc))) where
  toFun τ := ⟨τ.state, τ.action⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fintype instance on the finite space of state-action trajectories. -/
noncomputable instance instFintypeTrajectory : Fintype M.Trajectory :=
  Fintype.ofEquiv _ M.trajectoryEquivSigma.symm

/-- Decidable equality on trajectories. -/
instance instDecidableEqTrajectory : DecidableEq M.Trajectory :=
  M.trajectoryEquivSigma.decidableEq

/-- Discrete measurable space on the finite trajectory space. -/
instance instMeasurableSpaceTrajectory : MeasurableSpace M.Trajectory := ⊤

/-- Singletons are measurable in the discrete measurable space on trajectories. -/
instance instMeasurableSingletonClassTrajectory : MeasurableSingletonClass M.Trajectory :=
  ⟨fun _ ↦ trivial⟩

private structure RawTraj (S : ℕ) (k : Fin S → ℕ) (d : ℕ) where
  state : Fin (d + 1) → Fin S
  action : (t : Fin d) → Fin (k (state t.castSucc))

private def snocState {S d : ℕ} (st : Fin (d + 1) → Fin S) (s' : Fin S) :
    Fin (d + 2) → Fin S :=
  Fin.snoc (α := fun _ ↦ Fin S) st s'

private theorem snocState_castSucc {S d : ℕ} (st : Fin (d + 1) → Fin S) (s' : Fin S)
    (r : Fin (d + 1)) : snocState st s' r.castSucc = st r := by
  simp [snocState]

private theorem snocState_last {S d : ℕ} (st : Fin (d + 1) → Fin S) (s' : Fin S) :
    snocState st s' (Fin.last (d + 1)) = s' := by
  simp [snocState]

private def snocRaw {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) : RawTraj S k (d + 1) where
  state := snocState τ.state s'
  action := fun t ↦ (snocState_castSucc τ.state s' t).symm ▸
    Fin.lastCases (motive := fun i : Fin (d + 1) ↦ Fin (k (τ.state i))) a τ.action t

private theorem snocRaw_state_castSucc {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) (r : Fin (d + 1)) :
    (snocRaw τ a s').state r.castSucc = τ.state r :=
  snocState_castSucc τ.state s' r

private theorem snocRaw_state_last {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) :
    (snocRaw τ a s').state (Fin.last (d + 1)) = s' :=
  snocState_last τ.state s'

private theorem eqRec_fin_heq {S : ℕ} {k : Fin S → ℕ} {u v : Fin S} (h : u = v)
    (x : Fin (k v)) : (h.symm ▸ x : Fin (k u)) ≍ x := by
  subst h; rfl

private theorem snocRaw_sigma_last {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) :
    (⟨(snocRaw τ a s').state (Fin.last d).castSucc,
      (snocRaw τ a s').action (Fin.last d)⟩ : (s : Fin S) × Fin (k s)) =
    ⟨τ.state (Fin.last d), a⟩ := by
  refine Sigma.ext (snocState_castSucc τ.state s' (Fin.last d)) ?_
  dsimp only [snocRaw]
  rw [Fin.lastCases_last]
  exact eqRec_fin_heq (snocState_castSucc τ.state s' (Fin.last d)) a

private theorem snocRaw_sigma_castSucc {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) (t : Fin d) :
    (⟨(snocRaw τ a s').state t.castSucc.castSucc,
      (snocRaw τ a s').action t.castSucc⟩ : (s : Fin S) × Fin (k s)) =
    ⟨τ.state t.castSucc, τ.action t⟩ := by
  refine Sigma.ext (snocState_castSucc τ.state s' t.castSucc) ?_
  dsimp only [snocRaw]
  rw [Fin.lastCases_castSucc]
  exact eqRec_fin_heq (snocState_castSucc τ.state s' t.castSucc) (τ.action t)

private noncomputable def stateDistAux {S : ℕ} {k : Fin S → ℕ} (d : ℕ)
    (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
    (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) :
    Fin (d + 1) → PMF (Fin S) :=
  Fin.induction (PMF.pure s₀) fun t μ ↦
    μ.bind fun s ↦ (π t s).bind fun a ↦ P t s a

private theorem stateDistAux_succ {S : ℕ} {k : Fin S → ℕ} (d : ℕ)
    (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
    (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) (t : Fin d) :
    stateDistAux d π P s₀ t.succ =
      (stateDistAux d π P s₀ t.castSucc).bind fun s ↦ (π t s).bind fun a ↦ P t s a := by
  simp [stateDistAux]

private theorem stateDistAux_castSucc {S : ℕ} {k : Fin S → ℕ} (d : ℕ)
    (π : Fin (d + 1) → (s : Fin S) → PMF (Fin (k s)))
    (P : Fin (d + 1) → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) :
    ∀ r : Fin (d + 1),
      stateDistAux d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀ r =
        stateDistAux (d + 1) π P s₀ r.castSucc :=
  Fin.induction (by simp [stateDistAux]) fun t ih ↦ by
    change stateDistAux d (fun u ↦ π u.castSucc) (fun u ↦ P u.castSucc) s₀ t.succ =
      stateDistAux (d + 1) π P s₀ t.castSucc.succ
    rw [stateDistAux_succ, stateDistAux_succ, ih]

private noncomputable def chainPMF {S : ℕ} {k : Fin S → ℕ} :
    ∀ (d : ℕ), (Fin d → (s : Fin S) → PMF (Fin (k s))) →
      (Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) → Fin S →
      PMF (RawTraj S k d)
  | 0, _, _, s₀ => PMF.pure ⟨fun _ ↦ s₀, fun t ↦ Fin.elim0 t⟩
  | d + 1, π, P, s₀ =>
    (chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).bind fun τ ↦
      (π (Fin.last d) (τ.state (Fin.last d))).bind fun a ↦
        (P (Fin.last d) (τ.state (Fin.last d)) a).map fun s' ↦ snocRaw τ a s'

private theorem chainPMF_map_state {S : ℕ} {k : Fin S → ℕ} :
    ∀ (d : ℕ) (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
      (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) (r : Fin (d + 1)),
      (chainPMF d π P s₀).map (fun τ ↦ τ.state r) = stateDistAux d π P s₀ r
  | 0, _, _, s₀, r => by
    fin_cases r; simp [chainPMF, stateDistAux, PMF.map]
  | d + 1, π, P, s₀, r => by
    refine Fin.lastCases ?_ (fun r' ↦ ?_) r
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hconst : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦ τ'.state (Fin.last (d + 1))) ∘ snocRaw τ a) =
          P (Fin.last d) (τ.state (Fin.last d)) a := fun τ a ↦ by
        have : ((fun τ' : RawTraj S k (d + 1) ↦ τ'.state (Fin.last (d + 1))) ∘ snocRaw τ a) = id :=
          funext fun s' ↦ snocRaw_state_last τ a s'
        rw [this, PMF.map_id]
      simp_rw [hconst]
      have hbind :
          ((chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).map
            (fun τ ↦ τ.state (Fin.last d))).bind
              (fun s ↦ (π (Fin.last d) s).bind fun a ↦ P (Fin.last d) s a) =
          (chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).bind
            (fun τ ↦ (π (Fin.last d) (τ.state (Fin.last d))).bind fun a ↦
              P (Fin.last d) (τ.state (Fin.last d)) a) :=
        PMF.bind_map _ _ _
      rw [← hbind, chainPMF_map_state d _ _ s₀ (Fin.last d), stateDistAux_castSucc]
      have hlast : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ := rfl
      rw [hlast, stateDistAux_succ]
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦ τ'.state r'.castSucc) ∘ snocRaw τ a) =
          PMF.pure (τ.state r') := fun τ a ↦ by
        have : ((fun τ' : RawTraj S k (d + 1) ↦ τ'.state r'.castSucc) ∘ snocRaw τ a) =
            Function.const _ (τ.state r') := funext fun s' ↦ snocRaw_state_castSucc τ a s' r'
        rw [this, PMF.map_const]
      simp_rw [hinner, PMF.bind_const]
      change (chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).map
        (fun τ ↦ τ.state r') = _
      rw [chainPMF_map_state d _ _ s₀ r', stateDistAux_castSucc]

private theorem chainPMF_map_state_action {S : ℕ} {k : Fin S → ℕ} :
    ∀ (d : ℕ) (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
      (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) (t : Fin d),
      (chainPMF d π P s₀).map
        (fun τ ↦ (⟨τ.state t.castSucc, τ.action t⟩ : (s : Fin S) × Fin (k s))) =
      (stateDistAux d π P s₀ t.castSucc).bind fun s ↦ (π t s).map fun a ↦ ⟨s, a⟩
  | 0, _, _, _, t => Fin.elim0 t
  | d + 1, π, P, s₀, t => by
    refine Fin.lastCases ?_ (fun t' ↦ ?_) t
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦
              (⟨τ'.state (Fin.last d).castSucc, τ'.action (Fin.last d)⟩ :
                (s : Fin S) × Fin (k s))) ∘ snocRaw τ a) =
          PMF.pure ⟨τ.state (Fin.last d), a⟩ := fun τ a ↦ by
        have : ((fun τ' : RawTraj S k (d + 1) ↦
            (⟨τ'.state (Fin.last d).castSucc, τ'.action (Fin.last d)⟩ :
              (s : Fin S) × Fin (k s))) ∘ snocRaw τ a) =
            Function.const _ ⟨τ.state (Fin.last d), a⟩ :=
          funext fun s' ↦ snocRaw_sigma_last τ a s'
        rw [this, PMF.map_const]
      simp_rw [hinner]
      have hbind :
          ((chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).map
            (fun τ ↦ τ.state (Fin.last d))).bind
              (fun s ↦ (π (Fin.last d) s).map fun a ↦ (⟨s, a⟩ : (s : Fin S) × Fin (k s))) =
          (chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).bind
            (fun τ ↦ (π (Fin.last d) (τ.state (Fin.last d))).bind fun a ↦
              PMF.pure (⟨τ.state (Fin.last d), a⟩ : (s : Fin S) × Fin (k s))) :=
        PMF.bind_map _ _ _
      rw [← hbind, chainPMF_map_state d _ _ s₀ (Fin.last d), stateDistAux_castSucc]
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦
              (⟨τ'.state t'.castSucc.castSucc, τ'.action t'.castSucc⟩ :
                (s : Fin S) × Fin (k s))) ∘ snocRaw τ a) =
          PMF.pure ⟨τ.state t'.castSucc, τ.action t'⟩ := fun τ a ↦ by
        have : ((fun τ' : RawTraj S k (d + 1) ↦
            (⟨τ'.state t'.castSucc.castSucc, τ'.action t'.castSucc⟩ :
              (s : Fin S) × Fin (k s))) ∘ snocRaw τ a) =
            Function.const _ ⟨τ.state t'.castSucc, τ.action t'⟩ :=
          funext fun s' ↦ snocRaw_sigma_castSucc τ a s' t'
        rw [this, PMF.map_const]
      simp_rw [hinner, PMF.bind_const]
      change (chainPMF d (fun t ↦ π t.castSucc) (fun t ↦ P t.castSucc) s₀).map
        (fun τ ↦ (⟨τ.state t'.castSucc, τ.action t'⟩ : (s : Fin S) × Fin (k s))) = _
      rw [chainPMF_map_state_action d _ _ s₀ t', stateDistAux_castSucc]

private theorem chainPMF_map_state_action_succ {S : ℕ} {k : Fin S → ℕ} :
    ∀ (d : ℕ) (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
      (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S)) (s₀ : Fin S) (t : Fin d),
      (chainPMF d π P s₀).map
        (fun τ ↦ ((⟨τ.state t.castSucc, τ.action t⟩ : (s : Fin S) × Fin (k s)),
          τ.state t.succ)) =
      (stateDistAux d π P s₀ t.castSucc).bind fun s ↦
        (π t s).bind fun a ↦
          (P t s a).map fun j ↦ ((⟨s, a⟩ : (u : Fin S) × Fin (k u)), j)
  | 0, _, _, _, t => Fin.elim0 t
  | d + 1, π, P, s₀, t => by
    refine Fin.lastCases ?_ (fun t' ↦ ?_) t
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦
              ((⟨τ'.state (Fin.last d).castSucc, τ'.action (Fin.last d)⟩ :
                (s : Fin S) × Fin (k s)), τ'.state (Fin.last d).succ)) ∘ snocRaw τ a) =
          (P (Fin.last d) (τ.state (Fin.last d)) a).map fun j ↦
            ((⟨τ.state (Fin.last d), a⟩ : (u : Fin S) × Fin (k u)), j) := fun τ a ↦ by
        congr 1
        funext s'
        exact Prod.ext (snocRaw_sigma_last τ a s') (snocRaw_state_last τ a s')
      simp_rw [hinner]
      have hbind :
          ((chainPMF d (fun u ↦ π u.castSucc) (fun u ↦ P u.castSucc) s₀).map
            (fun τ ↦ τ.state (Fin.last d))).bind
              (fun s ↦ (π (Fin.last d) s).bind fun a ↦
                (P (Fin.last d) s a).map fun j ↦
                  ((⟨s, a⟩ : (u : Fin S) × Fin (k u)), j)) =
          (chainPMF d (fun u ↦ π u.castSucc) (fun u ↦ P u.castSucc) s₀).bind
            (fun τ ↦ (π (Fin.last d) (τ.state (Fin.last d))).bind fun a ↦
              (P (Fin.last d) (τ.state (Fin.last d)) a).map fun j ↦
                ((⟨τ.state (Fin.last d), a⟩ : (u : Fin S) × Fin (k u)), j)) :=
        PMF.bind_map _ _ _
      rw [← hbind, chainPMF_map_state d _ _ s₀ (Fin.last d), stateDistAux_castSucc]
    · simp only [chainPMF, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (τ : RawTraj S k d) (a : Fin (k (τ.state (Fin.last d)))),
          (P (Fin.last d) (τ.state (Fin.last d)) a).map
            ((fun τ' : RawTraj S k (d + 1) ↦
              ((⟨τ'.state t'.castSucc.castSucc, τ'.action t'.castSucc⟩ :
                (s : Fin S) × Fin (k s)), τ'.state t'.castSucc.succ)) ∘ snocRaw τ a) =
          PMF.pure ((⟨τ.state t'.castSucc, τ.action t'⟩ : (s : Fin S) × Fin (k s)),
            τ.state t'.succ) := fun τ a ↦ by
        have : ((fun τ' : RawTraj S k (d + 1) ↦
            ((⟨τ'.state t'.castSucc.castSucc, τ'.action t'.castSucc⟩ :
              (s : Fin S) × Fin (k s)), τ'.state t'.castSucc.succ)) ∘ snocRaw τ a) =
            Function.const _ ((⟨τ.state t'.castSucc, τ.action t'⟩ : (s : Fin S) × Fin (k s)),
              τ.state t'.succ) :=
          funext fun s' ↦
            Prod.ext (snocRaw_sigma_castSucc τ a s' t') (snocRaw_state_castSucc τ a s' t'.succ)
        rw [this, PMF.map_const]
      simp_rw [hinner, PMF.bind_const]
      change (chainPMF d (fun u ↦ π u.castSucc) (fun u ↦ P u.castSucc) s₀).map
        (fun τ ↦ ((⟨τ.state t'.castSucc, τ.action t'⟩ : (s : Fin S) × Fin (k s)),
          τ.state t'.succ)) = _
      rw [chainPMF_map_state_action_succ d _ _ s₀ t', stateDistAux_castSucc]

private def initRaw {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k (d + 1)) :
    RawTraj S k d where
  state := fun r ↦ τ.state r.castSucc
  action := fun t ↦ τ.action t.castSucc

private theorem snocRaw_initRaw {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k (d + 1)) :
    snocRaw (initRaw τ) (τ.action (Fin.last d)) (τ.state (Fin.last (d + 1))) = τ := by
  cases τ with
  | mk state action =>
    have hstate : snocState (fun r : Fin (d + 1) ↦ state r.castSucc)
        (state (Fin.last (d + 1))) = state := by
      funext r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · exact snocState_last _ _
      · exact snocState_castSucc _ _ r'
    simp only [snocRaw, initRaw, RawTraj.mk.injEq]
    refine ⟨hstate, ?_⟩
    refine Function.hfunext rfl fun t₁ t₂ ht ↦ ?_
    cases ht
    refine (eqRec_fin_heq (snocState_castSucc (fun r : Fin (d + 1) ↦ state r.castSucc)
      (state (Fin.last (d + 1))) t₁) _).trans ?_
    refine Fin.lastCases ?_ (fun t' ↦ ?_) t₁
    · rw [Fin.lastCases_last]
    · rw [Fin.lastCases_castSucc]

private theorem initRaw_snocRaw {S : ℕ} {k : Fin S → ℕ} {d : ℕ} (τ : RawTraj S k d)
    (a : Fin (k (τ.state (Fin.last d)))) (s' : Fin S) :
    initRaw (snocRaw τ a s') = τ := by
  cases τ with
  | mk state action =>
    simp only [initRaw, snocRaw, RawTraj.mk.injEq]
    refine ⟨funext fun r ↦ snocState_castSucc state s' r, ?_⟩
    refine Function.hfunext rfl fun t₁ t₂ ht ↦ ?_
    cases ht
    rw [Fin.lastCases_castSucc]
    exact eqRec_fin_heq (snocState_castSucc state s' t₁.castSucc) (action t₁)

private theorem snocRaw_inj_left {S : ℕ} {k : Fin S → ℕ} {d : ℕ}
    {τ₁ τ₂ : RawTraj S k d} {a₁ : Fin (k (τ₁.state (Fin.last d)))}
    {a₂ : Fin (k (τ₂.state (Fin.last d)))} {s₁ s₂ : Fin S}
    (h : snocRaw τ₁ a₁ s₁ = snocRaw τ₂ a₂ s₂) : τ₁ = τ₂ := by
  have h1 := congrArg initRaw h
  rwa [initRaw_snocRaw, initRaw_snocRaw] at h1

private theorem snocRaw_inj_action {S : ℕ} {k : Fin S → ℕ} {d : ℕ}
    {τ : RawTraj S k d} {a₁ a₂ : Fin (k (τ.state (Fin.last d)))} {s₁ s₂ : Fin S}
    (h : snocRaw τ a₁ s₁ = snocRaw τ a₂ s₂) : a₁ = a₂ := by
  have hsig : (⟨(snocRaw τ a₁ s₁).state (Fin.last d).castSucc,
      (snocRaw τ a₁ s₁).action (Fin.last d)⟩ : (u : Fin S) × Fin (k u)) =
      ⟨(snocRaw τ a₂ s₂).state (Fin.last d).castSucc,
        (snocRaw τ a₂ s₂).action (Fin.last d)⟩ := by
    rw [h]
  rw [snocRaw_sigma_last, snocRaw_sigma_last] at hsig
  exact eq_of_heq (Sigma.mk.inj hsig).2

private theorem snocRaw_inj_state {S : ℕ} {k : Fin S → ℕ} {d : ℕ}
    {τ₁ τ₂ : RawTraj S k d} {a₁ : Fin (k (τ₁.state (Fin.last d)))}
    {a₂ : Fin (k (τ₂.state (Fin.last d)))} {s₁ s₂ : Fin S}
    (h : snocRaw τ₁ a₁ s₁ = snocRaw τ₂ a₂ s₂) : s₁ = s₂ := by
  have hs := congrArg (fun τ' : RawTraj S k (d + 1) ↦ τ'.state (Fin.last (d + 1))) h
  rwa [snocRaw_state_last, snocRaw_state_last] at hs

private theorem chainPMF_apply {S : ℕ} {k : Fin S → ℕ} :
    ∀ (d : ℕ) (π : Fin d → (s : Fin S) → PMF (Fin (k s)))
      (P : Fin d → (s : Fin S) → Fin (k s) → PMF (Fin S))
      (s₀ : Fin S) (τ : RawTraj S k d),
      chainPMF d π P s₀ τ =
        if τ.state 0 = s₀ then
          ∏ t : Fin d, π t (τ.state t.castSucc) (τ.action t) *
            P t (τ.state t.castSucc) (τ.action t) (τ.state t.succ)
        else 0
  | 0, _, _, s₀, τ => by
    have heq : τ = ⟨fun _ ↦ s₀, fun t ↦ Fin.elim0 t⟩ ↔ τ.state 0 = s₀ := by
      refine ⟨fun h ↦ by subst h; rfl, fun h0 ↦ ?_⟩
      cases τ with
      | mk state action =>
        simp only [RawTraj.mk.injEq]
        refine ⟨funext fun r ↦ ?_, Function.hfunext rfl fun t _ _ ↦ Fin.elim0 t⟩
        fin_cases r
        exact h0
    simp only [chainPMF, PMF.pure_apply, Fin.prod_univ_zero]
    by_cases h0 : τ.state 0 = s₀
    · simp [heq.mpr h0]
    · have hne : τ ≠ ⟨fun _ ↦ s₀, fun t ↦ Fin.elim0 t⟩ := fun h ↦ h0 (heq.mp h)
      simp only [hne, h0, ↓reduceIte]
  | d + 1, π, P, s₀, τ => by
    rw [chainPMF, PMF.bind_apply, tsum_eq_single (initRaw τ)]
    · let ha₀ : Fin (k ((initRaw τ).state (Fin.last d))) := τ.action (Fin.last d)
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ha₀]
      · dsimp only [ha₀]
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (τ.state (Fin.last (d + 1)))]
        · rw [snocRaw_initRaw]
          simp only [↓reduceIte]
          rw [chainPMF_apply d _ _ s₀ (initRaw τ)]
          have h0 : (initRaw τ).state 0 = τ.state 0 := rfl
          rw [h0, ← mul_assoc, Fin.prod_univ_castSucc]
          split_ifs with hs₀
          · exact mul_assoc _ _ _
          · simp
        · intro s' _ hs'
          have hne : τ ≠ snocRaw (initRaw τ) (τ.action (Fin.last d)) s' := by
            intro heq
            exact hs' (snocRaw_inj_state (heq.symm.trans (snocRaw_initRaw τ).symm))
          simp [hne]
        · intro hs'; exact absurd (Finset.mem_univ _) hs'
      · intro a _ ha
        have hzero : ((P (Fin.last d) ((initRaw τ).state (Fin.last d)) a).map
            fun s' ↦ snocRaw (initRaw τ) a s') τ = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun s' _ ↦ ?_
          have hne : τ ≠ snocRaw (initRaw τ) a s' := by
            intro heq
            exact ha (snocRaw_inj_action (heq.symm.trans (snocRaw_initRaw τ).symm))
          simp [hne]
        rw [hzero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro τ' hτ'
      have hzero : ((π (Fin.last d) (τ'.state (Fin.last d))).bind fun a ↦
          (P (Fin.last d) (τ'.state (Fin.last d)) a).map fun s' ↦ snocRaw τ' a s') τ = 0 := by
        rw [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hzero2 : ((P (Fin.last d) (τ'.state (Fin.last d)) a).map
            fun s' ↦ snocRaw τ' a s') τ = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun s' _ ↦ ?_
          have hne : τ ≠ snocRaw τ' a s' := by
            intro heq
            exact hτ' (snocRaw_inj_left (heq.symm.trans (snocRaw_initRaw τ).symm))
          simp [hne]
        rw [hzero2, mul_zero]
      rw [hzero, mul_zero]

private def rawTrajEquivTrajectory :
    RawTraj M.numStates M.numActions M.numDecisionEpochs ≃ M.Trajectory where
  toFun τ := ⟨τ.state, τ.action⟩
  invFun τ := ⟨τ.state, τ.action⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward state distribution `ℙ^π(S_r = · | S_1 = s₀)` computed by the Markov recursion. -/
noncomputable def stateDistGiven (π : M.Policy) (s₀ : Fin M.numStates) :
    Fin (M.numDecisionEpochs + 1) → PMF (Fin M.numStates) :=
  stateDistAux M.numDecisionEpochs π M.transProb s₀

/-- Initial state distribution at epoch `0` is a point mass at `s₀`. -/
@[simp]
theorem stateDistGiven_zero (π : M.Policy) (s₀ : Fin M.numStates) :
    M.stateDistGiven π s₀ 0 = PMF.pure s₀ := by
  simp [stateDistGiven, stateDistAux]

/-- One-step Markov recursion for `stateDistGiven`. -/
@[simp]
theorem stateDistGiven_succ (π : M.Policy) (s₀ : Fin M.numStates)
    (t : Fin M.numDecisionEpochs) :
    M.stateDistGiven π s₀ t.succ =
      (M.stateDistGiven π s₀ t.castSucc).bind fun s ↦
        (π t s).bind fun a ↦ M.transProb t s a := by
  simp [stateDistGiven, stateDistAux]

/-- Real-valued one-step recursion for `stateDistGiven`. -/
theorem stateDistGiven_succ_toReal (π : M.Policy) (s₀ : Fin M.numStates)
    (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    (M.stateDistGiven π s₀ t.succ j).toReal =
      ∑ s, ∑ a, (M.stateDistGiven π s₀ t.castSucc s).toReal *
        M.actionProb π t s a * M.transProbReal t s a j := by
  rw [stateDistGiven_succ, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ j))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_assoc, actionProb_def, transProbReal_def]

/-- Trajectory probability mass function `ℙ^π(· | S_1 = s₀)` conditional on starting in `s₀`. -/
noncomputable def trajPMFGiven (π : M.Policy) (s₀ : Fin M.numStates) : PMF M.Trajectory :=
  (chainPMF M.numDecisionEpochs π M.transProb s₀).map M.rawTrajEquivTrajectory

/-- Trajectory probability measure `ℙ^π(· | S_1 = s₀)` as a genuine `MeasureTheory.Measure`. -/
noncomputable def trajMeasureGiven (π : M.Policy) (s₀ : Fin M.numStates) :
    MeasureTheory.Measure M.Trajectory :=
  (M.trajPMFGiven π s₀).toMeasure

/-- Definitional equality for `VMDP.trajMeasureGiven`. -/
theorem trajMeasureGiven_def (π : M.Policy) (s₀ : Fin M.numStates) :
    M.trajMeasureGiven π s₀ = (M.trajPMFGiven π s₀).toMeasure := by rfl

/-- `trajMeasureGiven` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasureGiven (π : M.Policy) (s₀ : Fin M.numStates) :
    MeasureTheory.IsProbabilityMeasure (M.trajMeasureGiven π s₀) :=
  PMF.toMeasure.isProbabilityMeasure (M.trajPMFGiven π s₀)

/-- Unconditional trajectory PMF `ℙ^π` with initial state distributed according to `α`. -/
noncomputable def trajPMF (π : M.Policy) : PMF M.Trajectory :=
  M.initPMF.bind fun s₀ ↦ M.trajPMFGiven π s₀

/-- Evaluation of `trajPMF` as an `α`-weighted sum of `trajPMFGiven`. -/
@[simp]
theorem trajPMF_apply (π : M.Policy) (τ : M.Trajectory) :
    M.trajPMF π τ = ∑ s₀, M.initPMF s₀ * M.trajPMFGiven π s₀ τ := by
  rw [trajPMF, PMF.bind_apply, tsum_fintype]

/-- Unconditional trajectory probability measure `ℙ^π` as a `MeasureTheory.Measure`. -/
noncomputable def trajMeasure (π : M.Policy) : MeasureTheory.Measure M.Trajectory :=
  (M.trajPMF π).toMeasure

/-- Definitional equality for `VMDP.trajMeasure`. -/
theorem trajMeasure_def (π : M.Policy) : M.trajMeasure π = (M.trajPMF π).toMeasure := by rfl

/-- `trajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure (π : M.Policy) :
    MeasureTheory.IsProbabilityMeasure (M.trajMeasure π) :=
  PMF.toMeasure.isProbabilityMeasure (M.trajPMF π)

private theorem pmf_toMeasure_preimage_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (f : α → β) (b : β) :
    μ.toMeasure {a | f a = b} = μ.map f b := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [PMF.toMeasure_apply_fintype, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [Set.indicator, h, eq_comm]

/-- Marginal distribution of `S_r` under `trajMeasureGiven π s₀` equals `stateDistGiven π s₀ r`. -/
theorem trajMeasureGiven_state (π : M.Policy) (s₀ : Fin M.numStates)
    (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates) :
    M.trajMeasureGiven π s₀ {τ | τ.state r = s} = M.stateDistGiven π s₀ r s := by
  rw [trajMeasureGiven_def, pmf_toMeasure_preimage_singleton, trajPMFGiven, PMF.map_comp]
  exact congrFun (congrArg DFunLike.coe
    (chainPMF_map_state M.numDecisionEpochs π M.transProb s₀ r)) s

/-- Marginal state-action probability
`ℙ^π(S_t = s, A_t = a | S_1 = s₀) = ℙ^π(S_t = s | S_1 = s₀) q(a | s, π_t)`. -/
theorem trajMeasureGiven_state_action (π : M.Policy) (s₀ : Fin M.numStates)
    (t : Fin M.numDecisionEpochs) (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    M.trajMeasureGiven π s₀
        {τ | (⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u)) =
          ⟨s, a⟩} =
      M.stateDistGiven π s₀ t.castSucc s * π t s a := by
  rw [trajMeasureGiven_def, pmf_toMeasure_preimage_singleton, trajPMFGiven, PMF.map_comp]
  have hmap := congrFun (congrArg DFunLike.coe
    (chainPMF_map_state_action M.numDecisionEpochs π M.transProb s₀ t)) ⟨s, a⟩
  change ((chainPMF M.numDecisionEpochs π M.transProb s₀).map
    (fun τ ↦ (⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u))))
    ⟨s, a⟩ = _
  rw [hmap, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single s]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp [stateDistGiven]
    · intro b _ hb
      have hne : (⟨s, a⟩ : (u : Fin M.numStates) × Fin (M.numActions u)) ≠ ⟨s, b⟩ := by
        intro heq; exact hb (eq_of_heq (Sigma.mk.inj heq).2).symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro u _ hu
    have hzero : ((π t u).map fun b ↦
        (⟨u, b⟩ : (v : Fin M.numStates) × Fin (M.numActions v))) ⟨s, a⟩ = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : (⟨s, a⟩ : (v : Fin M.numStates) × Fin (M.numActions v)) ≠ ⟨u, b⟩ := by
        intro heq; exact hu (Sigma.mk.inj heq).1.symm
      simp [hne]
    rw [hzero, mul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Initial state distribution under `trajMeasure π` equals `initPMF`: `ℙ^π(S_1 = s) = α(s)`. -/
theorem trajMeasure_state_zero (π : M.Policy) (s : Fin M.numStates) :
    M.trajMeasure π {τ | τ.state 0 = s} = M.initPMF s := by
  rw [trajMeasure_def, pmf_toMeasure_preimage_singleton, trajPMF, PMF.map_bind]
  have hzero : ∀ s₀ : Fin M.numStates,
      (M.trajPMFGiven π s₀).map (fun τ : M.Trajectory ↦ τ.state 0) = PMF.pure s₀ := fun s₀ ↦ by
    rw [trajPMFGiven, PMF.map_comp]
    exact (chainPMF_map_state M.numDecisionEpochs π M.transProb s₀ 0).trans
      (M.stateDistGiven_zero π s₀)
  simp_rw [hzero]
  rw [PMF.bind_pure]

/-- One-step Markov transition probability under `trajMeasureGiven π s₀`:
`ℙ^π(S_t = s, A_t = a, S_{t+1} = j | S_1 = s₀) = ℙ^π(S_t = s | S_1 =
  s₀) q(a | s, π_t) p_t(j | s, a)`. -/
theorem trajMeasureGiven_state_action_succ (π : M.Policy) (s₀ : Fin M.numStates)
    (t : Fin M.numDecisionEpochs) (s : Fin M.numStates) (a : Fin (M.numActions s))
    (j : Fin M.numStates) :
    M.trajMeasureGiven π s₀
        {τ | (⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u)) =
          ⟨s, a⟩ ∧ τ.state t.succ = j} =
      M.stateDistGiven π s₀ t.castSucc s * π t s a * M.transProb t s a j := by
  have hset :
      {τ : M.Trajectory |
        (⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u)) =
          ⟨s, a⟩ ∧ τ.state t.succ = j} =
      {τ : M.Trajectory |
        ((⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u)),
          τ.state t.succ) = (⟨s, a⟩, j)} := by
    ext τ
    simp [Prod.mk.injEq]
  rw [hset, trajMeasureGiven_def, pmf_toMeasure_preimage_singleton, trajPMFGiven, PMF.map_comp]
  have hmap := congrFun (congrArg DFunLike.coe
    (chainPMF_map_state_action_succ M.numDecisionEpochs π M.transProb s₀ t)) (⟨s, a⟩, j)
  change ((chainPMF M.numDecisionEpochs π M.transProb s₀).map
    (fun τ ↦ ((⟨τ.state t.castSucc, τ.action t⟩ : (u : Fin M.numStates) × Fin (M.numActions u)),
      τ.state t.succ))) (⟨s, a⟩, j) = _
  rw [hmap, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
  · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
      · simp [stateDistGiven, mul_assoc]
      · intro j' _ hj'
        have hne : ((⟨s, a⟩ : (u : Fin M.numStates) × Fin (M.numActions u)), j) ≠
            (⟨s, a⟩, j') := by
          intro heq
          exact hj' (Prod.mk.inj heq).2.symm
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro b _ hb
      have hzero : ((M.transProb t s b).map fun j' ↦
          ((⟨s, b⟩ : (u : Fin M.numStates) × Fin (M.numActions u)), j')) (⟨s, a⟩, j) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : ((⟨s, a⟩ : (u : Fin M.numStates) × Fin (M.numActions u)), j) ≠
            (⟨s, b⟩, j') := by
          intro heq
          exact hb (eq_of_heq (Sigma.mk.inj (Prod.mk.inj heq).1).2).symm
        simp [hne]
      rw [hzero, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro u _ hu
    have hzero : ((π t u).bind fun b ↦ (M.transProb t u b).map fun j' ↦
        ((⟨u, b⟩ : (v : Fin M.numStates) × Fin (M.numActions v)), j')) (⟨s, a⟩, j) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hzero2 : ((M.transProb t u b).map fun j' ↦
          ((⟨u, b⟩ : (v : Fin M.numStates) × Fin (M.numActions v)), j')) (⟨s, a⟩, j) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : ((⟨s, a⟩ : (v : Fin M.numStates) × Fin (M.numActions v)), j) ≠
            (⟨u, b⟩, j') := by
          intro heq
          exact hu (Sigma.mk.inj (Prod.mk.inj heq).1).1.symm
        simp [hne]
      rw [hzero2, mul_zero]
    rw [hzero, mul_zero]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Cylinder-path product formula for `trajPMFGiven` along a trajectory `τ`. -/
theorem trajPMFGiven_apply (π : M.Policy) (s₀ : Fin M.numStates) (τ : M.Trajectory) :
    M.trajPMFGiven π s₀ τ =
      if τ.state 0 = s₀ then
        ∏ t : Fin M.numDecisionEpochs,
          π t (τ.state t.castSucc) (τ.action t) *
            M.transProb t (τ.state t.castSucc) (τ.action t) (τ.state t.succ)
      else 0 := by
  rw [trajPMFGiven, PMF.map_apply, tsum_eq_single (M.rawTrajEquivTrajectory.symm τ)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    exact chainPMF_apply M.numDecisionEpochs π M.transProb s₀ (M.rawTrajEquivTrajectory.symm τ)
  · intro τ' hτ'
    have hne : τ ≠ M.rawTrajEquivTrajectory τ' := fun heq ↦
      hτ' (M.rawTrajEquivTrajectory.injective
        (heq.symm.trans (M.rawTrajEquivTrajectory.apply_symm_apply τ).symm))
    simp [hne]

/-- Total vector reward accumulated along a trajectory `τ`:
`∑_{t=1}^{T-1} R_t(S_t, A_t) + R_T(S_T)`. -/
def trajTotalReward (τ : M.Trajectory) : Fin M.numObjectives → ℝ :=
  (∑ t : Fin M.numDecisionEpochs, M.reward t (τ.state t.castSucc) (τ.action t)) +
    M.termReward (τ.state (Fin.last M.numDecisionEpochs))

/-- Definitional equality for `VMDP.trajTotalReward`. -/
theorem trajTotalReward_def (τ : M.Trajectory) :
    M.trajTotalReward τ =
      (∑ t : Fin M.numDecisionEpochs, M.reward t (τ.state t.castSucc) (τ.action t)) +
        M.termReward (τ.state (Fin.last M.numDecisionEpochs)) := by rfl

/-- Expected total vector reward `v^π(s₀) = 𝔼_{s₀}^π[∑ R_t(S_t, A_t) + R_T(S_T)]` defined via
Bochner integration with respect to `trajMeasureGiven`. -/
noncomputable def expectedRewardFrom (π : M.Policy) (s₀ : Fin M.numStates) :
    Fin M.numObjectives → ℝ :=
  ∫ τ, M.trajTotalReward τ ∂(M.trajMeasureGiven π s₀)

/-- Definitional equality for `VMDP.expectedRewardFrom`. -/
theorem expectedRewardFrom_def (π : M.Policy) (s₀ : Fin M.numStates) :
    M.expectedRewardFrom π s₀ = ∫ τ, M.trajTotalReward τ ∂(M.trajMeasureGiven π s₀) := by rfl

/-- Finite-sum evaluation of `expectedRewardFrom`. -/
theorem expectedRewardFrom_eq_sum (π : M.Policy) (s₀ : Fin M.numStates) :
    M.expectedRewardFrom π s₀ =
      ∑ τ : M.Trajectory, (M.trajPMFGiven π s₀ τ).toReal • M.trajTotalReward τ :=
  PMF.integral_eq_sum (M.trajPMFGiven π s₀) M.trajTotalReward

/-- Expected total reward under initial distribution `α`: `∑ s, α(s) • v^π(s)`. -/
noncomputable def policyValue (π : M.Policy) : Fin M.numObjectives → ℝ :=
  ∑ s, M.initDist s • M.expectedRewardFrom π s

/-- Definitional equality for `VMDP.policyValue`. -/
theorem policyValue_def (π : M.Policy) :
    M.policyValue π = ∑ s, M.initDist s • M.expectedRewardFrom π s := by rfl

/-- `policyValue` equals the Bochner expectation with respect to the unconditional trajectory
measure `trajMeasure π`. -/
theorem policyValue_eq_integral (π : M.Policy) :
    M.policyValue π = ∫ τ, M.trajTotalReward τ ∂(M.trajMeasure π) := by
  rw [trajMeasure_def, PMF.integral_eq_sum, policyValue_def]
  simp_rw [expectedRewardFrom_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [trajPMF_apply, ENNReal.toReal_sum (fun s _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ τ)), Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, initPMF_toReal]

/-- The value set `V = {∑_s α(s) v^π(s) : π ∈ Π}` of program `(vMDP)`. -/
noncomputable def valueSet : Set (Fin M.numObjectives → ℝ) :=
  Set.range M.policyValue

/-- Definitional equality for `VMDP.valueSet`. -/
theorem valueSet_def : M.valueSet = Set.range M.policyValue := by rfl

/-- Membership characterization for `valueSet`. -/
@[simp]
theorem mem_valueSet_iff {v : Fin M.numObjectives → ℝ} :
    v ∈ M.valueSet ↔ ∃ π : M.Policy, M.policyValue π = v := by rfl

/-- A policy `π ∈ Π` is efficient (`π ∈ Π^E`) for `(vMDP)` if `policyValue π` is maximal in
`valueSet`. -/
def IsEfficientPolicy (π : M.Policy) : Prop :=
  IsEfficientSol Set.univ M.policyValue π

/-- Definitional equality for `VMDP.IsEfficientPolicy`. -/
theorem isEfficientPolicy_def (π : M.Policy) :
    M.IsEfficientPolicy π = IsEfficientSol Set.univ M.policyValue π := by rfl

/-- Characterization of `IsEfficientPolicy`. -/
@[simp]
theorem isEfficientPolicy_iff {π : M.Policy} :
    M.IsEfficientPolicy π ↔ ∀ π' : M.Policy, M.policyValue π ≤ M.policyValue π' →
      M.policyValue π' = M.policyValue π := by
  simp [IsEfficientPolicy]

end VMDP

end Papers.arxiv_2502_13697
