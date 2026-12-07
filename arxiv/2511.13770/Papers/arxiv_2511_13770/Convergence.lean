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

public import Papers.arxiv_2511_13770.Potential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite Termination, Best-Response Convergence, and Feasibility Optimality

This module formalizes Sections 4.3–4.5 and Appendix A of Im, Delahaye, Fridovich-Keil, and Topcu
(`arXiv:2511.13770v3`), establishing:

- Constrained best responses (`IsAdmissibleBestResponse`), constrained pure Nash equilibria under
  the no-new-overload restriction (`IsAdmissibleNashEquilibrium`), restricted better- and
  best-response dynamics (`RestrictedStep`, `RestrictedBestResponseStep`, `IsRestrictedPath`,
  `IsRestrictedBestResponsePath`), finite path-length bounds (`restrictedPath_length_lt`,
  `restrictedBestResponsePath_length_lt`), and finite-time convergence to equilibrium
  (`exists_restrictedBestResponsePath_to_equilibrium`, Theorem 3).
- Unrestricted best-response dynamics at $\kappa = 1$ (`BestResponseStep`, `IsBestResponsePath`,
  `unrestrictedBestResponsePath_length_lt_one`,
  `exists_unrestrictedBestResponsePath_to_equilibrium_one`) and the unified convergence theorem
  (`convergence_brd`, Theorem 4).
- Global optimality of overload-free feasible solutions under $\kappa = 1$
  (`isFeasible_isMinOn_potentialFn_one`, Theorem 5).
- Concrete non-vacuous two-sector airspace witness (`twoSectorWitnessModel`) demonstrating joint
  satisfiability of overload resolution and convergence to a feasible pure Nash equilibrium.

## Main declarations

- `IsAdmissibleBestResponse`, `IsAdmissibleNashEquilibrium`, `RestrictedStep`,
  `RestrictedBestResponseStep`, `BestResponseStep`, `IsRestrictedPath`,
  `IsRestrictedBestResponsePath`, `IsBestResponsePath`: best-response dynamics and admissible
  equilibria under Definitions 1 and 4.
- `restrictedPath_length_lt`, `restrictedBestResponsePath_length_lt`,
  `exists_restrictedPath_to_equilibrium`, `exists_restrictedBestResponsePath_to_equilibrium`:
  Theorem 3, quantitative step bound and finite termination of
  restricted best-response dynamics.
- `unrestrictedBestResponsePath_length_lt_one`,
  `exists_unrestrictedBestResponsePath_to_equilibrium_one`, `convergence_brd`:
  Theorem 4, convergence under best-response dynamics.
- `isFeasible_isMinOn_potentialFn_one`: Theorem 5, feasible solutions as
  global minimizers of $\Phi$ at $\kappa = 1$.
- `twoSectorWitnessModel`: concrete two-sector, two-flight witness verifying non-vacuity.

## Source correspondence

Anchored to `main.tex` and `appendix.tex` (`arXiv:2511.13770v3`):

- Definition 1 (`main.tex:151-166`): `BestResponseStep`, `IsBestResponsePath`,
  `RestrictedBestResponseStep`, `IsRestrictedBestResponsePath`.
- Theorem 3 (`main.tex:314-321`) and Appendix A (`appendix.tex:179-193`):
  `IsAdmissibleNashEquilibrium`, `RestrictedStep`, `IsRestrictedPath`,
  `restrictedPath_length_lt`, `restrictedBestResponsePath_length_lt`,
  `exists_restrictedPath_to_equilibrium`, `exists_restrictedBestResponsePath_to_equilibrium`.
- Theorem 4 (`main.tex:335-346`) and Appendix A (`appendix.tex:196-202`):
  `unrestrictedBestResponsePath_length_lt_one`, `exists_unrestrictedPath_to_equilibrium_one`,
  `exists_unrestrictedBestResponsePath_to_equilibrium_one`, `convergence_brd`.
- Theorem 5 (`main.tex:359-364`) and Appendix A (`appendix.tex:205-221`):
  `potentialFn_one_nonneg`, `isFeasible_isMinOn_potentialFn_one`.

## Formalization Notes

`RestrictedStep`, `RestrictedBestResponseStep`, and `BestResponseStep` require strict cost
improvement (`J_i(x') < J_i(x)`, i.e., `u_i(x) < u_i(x')`) alongside best-response optimality,
making explicit the accepted-update condition used in Appendix A (`appendix.tex:190,197`) and
Algorithm 1 (`main.tex:392`) rather than the unguarded inclusion `x_i^{(t+1)} ∈ BR_i(x^{(t)})` in
Definition 1, Equation (7) (`main.tex:163-165`), under which stationary repetitions would preclude
finite-step termination. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_13770

namespace AirspaceOverloadModel

section TerminationDefinitions

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Equation (17): `a` is an admissible best response for agent `i` at
profile `x` if `a ∈ admissibleActionSet m x i` and `J_i(x'_i(a)) ≤ J_i(x'_i(b))` for every
`b ∈ admissibleActionSet m x i`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleBestResponse (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x : F → ℝ) (i : M) (a : AgentAction m.owner i) : Prop :=
  a ∈ m.admissibleActionSet x i ∧
    ∀ b ∈ m.admissibleActionSet x i,
      m.agentCost κ i (unilateralUpdate m.owner x i a) ≤
        m.agentCost κ i (unilateralUpdate m.owner x i b)

/-- Definitional equality for `IsAdmissibleBestResponse`. -/
theorem isAdmissibleBestResponse_def (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x : F → ℝ) (i : M) (a : AgentAction m.owner i) :
    m.IsAdmissibleBestResponse κ x i a =
      (a ∈ m.admissibleActionSet x i ∧
        ∀ b ∈ m.admissibleActionSet x i,
          m.agentCost κ i (unilateralUpdate m.owner x i a) ≤
            m.agentCost κ i (unilateralUpdate m.owner x i b)) := by rfl

/-- An admissible best response belongs to `admissibleActionSet m x i`. -/
theorem IsAdmissibleBestResponse.mem {m : AirspaceOverloadModel M F T} {κ : ℝ}
    {x : F → ℝ} {i : M} {a : AgentAction m.owner i}
    (h : m.IsAdmissibleBestResponse κ x i a) : a ∈ m.admissibleActionSet x i :=
  h.1

/-- An admissible best response satisfies the no-new-overload restriction. -/
theorem IsAdmissibleBestResponse.isNoNewOverload {m : AirspaceOverloadModel M F T} {κ : ℝ}
    {x : F → ℝ} {i : M} {a : AgentAction m.owner i}
    (h : m.IsAdmissibleBestResponse κ x i a) : m.IsNoNewOverload x i a :=
  ((m.mem_admissibleActionSet_iff).mp h.1).2

/-- Optimality inequality for an admissible best response over `admissibleActionSet m x i`. -/
theorem IsAdmissibleBestResponse.le {m : AirspaceOverloadModel M F T} {κ : ℝ}
    {x : F → ℝ} {i : M} {a b : AgentAction m.owner i}
    (h : m.IsAdmissibleBestResponse κ x i a) (hb : b ∈ m.admissibleActionSet x i) :
    m.agentCost κ i (unilateralUpdate m.owner x i a) ≤
      m.agentCost κ i (unilateralUpdate m.owner x i b) :=
  h.2 b hb

/-- `IsAdmissibleBestResponse` is equivalent to `GameTheory.IsBestResponseOn` on the
no-new-overload admissible action sets `admissibleActionSet m x`. -/
theorem isAdmissibleBestResponse_iff_gameTheory (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x : F → ℝ) (i : M) (a : AgentAction m.owner i) :
    m.IsAdmissibleBestResponse κ x i a ↔
      GameTheory.IsBestResponseOn (m.admissibleActionSet x) (m.agentUtility κ) i
        ((agentProfileEquiv m.owner).symm x) a :=
  (m.isBestResponseOn_agentUtility_iff κ (m.admissibleActionSet x) i x a).symm

/-- Pure Nash equilibrium with respect to the admissible action set induced by Definition 4:
`x ∈ A^n` and no agent `i` has an admissible action `a ∈ A_i` satisfying `IsNoNewOverload m x i a`
that strictly decreases `J_i`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleNashEquilibrium (m : AirspaceOverloadModel M F T) (κ : ℝ) (x : F → ℝ) : Prop :=
  x ∈ m.jointFeasibleSet ∧
    ∀ (i : M) (a : AgentAction m.owner i),
      a ∈ m.admissibleActionSet x i →
        m.agentCost κ i x ≤ m.agentCost κ i (unilateralUpdate m.owner x i a)

/-- Definitional equality for `IsAdmissibleNashEquilibrium`. -/
theorem isAdmissibleNashEquilibrium_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (x : F → ℝ) :
    m.IsAdmissibleNashEquilibrium κ x =
      (x ∈ m.jointFeasibleSet ∧
        ∀ (i : M) (a : AgentAction m.owner i),
          a ∈ m.admissibleActionSet x i →
            m.agentCost κ i x ≤ m.agentCost κ i (unilateralUpdate m.owner x i a)) := by rfl

/-- `IsAdmissibleNashEquilibrium` holds if and only if `x ∈ A^n` and each agent's current action
`restrictAction m.owner x i` is a constrained best response on `admissibleActionSet m x i`. -/
theorem isAdmissibleNashEquilibrium_iff_forall_isBestResponseOn
    (m : AirspaceOverloadModel M F T) (κ : ℝ) {x : F → ℝ} :
    m.IsAdmissibleNashEquilibrium κ x ↔
      x ∈ m.jointFeasibleSet ∧
        ∀ i : M, GameTheory.IsBestResponseOn (m.admissibleActionSet x) (m.agentUtility κ) i
          ((agentProfileEquiv m.owner).symm x) (restrictAction m.owner x i) := by
  rw [isAdmissibleNashEquilibrium_def]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro h i
    rw [m.isBestResponseOn_agentUtility_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [mem_admissibleActionSet_iff, mem_agentFeasibleSet_iff]
      refine ⟨fun f ↦ ?_, m.isNoNewOverload_restrictAction x i⟩
      rw [restrictAction_apply]
      exact (m.mem_jointFeasibleSet_iff.mp hx) f.1
    · rw [unilateralUpdate_restrictAction]
      exact h i b hb
  · intro h i a ha
    have hbr := (m.isBestResponseOn_agentUtility_iff κ (m.admissibleActionSet x) i x
      (restrictAction m.owner x i)).mp (h i)
    have hle := hbr.2 a ha
    rwa [unilateralUpdate_restrictAction] at hle

/-- Single cost-improving unilateral step under the no-new-overload restriction: `x ∈ A^n` and
some agent `i` deviates to `a ∈ admissibleActionSet m x i` with `J_i(x'_i(a)) < J_i(x)`. -/
@[nolint defsWithUnderscore]
def RestrictedStep (m : AirspaceOverloadModel M F T) (κ : ℝ) (x x' : F → ℝ) : Prop :=
  x ∈ m.jointFeasibleSet ∧
    ∃ (i : M) (a : AgentAction m.owner i),
      a ∈ m.admissibleActionSet x i ∧
        x' = unilateralUpdate m.owner x i a ∧
        m.agentCost κ i x' < m.agentCost κ i x

/-- Definitional equality for `RestrictedStep`. -/
theorem restrictedStep_def (m : AirspaceOverloadModel M F T) (κ : ℝ) (x x' : F → ℝ) :
    m.RestrictedStep κ x x' =
      (x ∈ m.jointFeasibleSet ∧
        ∃ (i : M) (a : AgentAction m.owner i),
          a ∈ m.admissibleActionSet x i ∧
            x' = unilateralUpdate m.owner x i a ∧
            m.agentCost κ i x' < m.agentCost κ i x) := by rfl

/-- `RestrictedStep` requires the starting profile to belong to `jointFeasibleSet`. -/
theorem RestrictedStep.left_mem (m : AirspaceOverloadModel M F T) {κ : ℝ} {x x' : F → ℝ}
    (hstep : m.RestrictedStep κ x x') : x ∈ m.jointFeasibleSet := by
  rw [m.restrictedStep_def] at hstep
  exact hstep.1

/-- `RestrictedStep` preserves membership in `jointFeasibleSet`. -/
theorem RestrictedStep.right_mem (m : AirspaceOverloadModel M F T) {κ : ℝ} {x x' : F → ℝ}
    (hstep : m.RestrictedStep κ x x') : x' ∈ m.jointFeasibleSet := by
  rcases hstep with ⟨hx, i, a, ha, rfl, -⟩
  rw [mem_jointFeasibleSet_iff] at hx ⊢
  rw [mem_admissibleActionSet_iff] at ha
  intro f
  by_cases hf : m.owner f = i
  · rw [unilateralUpdate_apply_of_eq m.owner x i a hf]
    exact (m.mem_agentFeasibleSet_iff.mp ha.1) ⟨f, hf⟩
  · rw [unilateralUpdate_apply_of_ne m.owner x i a hf]
    exact hx f

/-- Single cost-improving best-response unilateral step under Definition 4: agent `i` selects
an admissible best response `a ∈ BR_i^{adm}(x)` strictly lowering `J_i`. -/
@[nolint defsWithUnderscore]
def RestrictedBestResponseStep (m : AirspaceOverloadModel M F T) (κ : ℝ) (x x' : F → ℝ) : Prop :=
  x ∈ m.jointFeasibleSet ∧
    ∃ (i : M) (a : AgentAction m.owner i),
      m.IsAdmissibleBestResponse κ x i a ∧
        x' = unilateralUpdate m.owner x i a ∧
        m.agentCost κ i x' < m.agentCost κ i x

/-- Definitional equality for `RestrictedBestResponseStep`. -/
theorem restrictedBestResponseStep_def (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x x' : F → ℝ) :
    m.RestrictedBestResponseStep κ x x' =
      (x ∈ m.jointFeasibleSet ∧
        ∃ (i : M) (a : AgentAction m.owner i),
          m.IsAdmissibleBestResponse κ x i a ∧
            x' = unilateralUpdate m.owner x i a ∧
            m.agentCost κ i x' < m.agentCost κ i x) := by rfl

/-- Every `RestrictedBestResponseStep` is a `RestrictedStep`. -/
theorem RestrictedBestResponseStep.toRestrictedStep (m : AirspaceOverloadModel M F T)
    {κ : ℝ} {x x' : F → ℝ} (h : m.RestrictedBestResponseStep κ x x') :
    m.RestrictedStep κ x x' := by
  rcases h with ⟨hx, i, a, ha, hup, hlt⟩
  exact ⟨hx, i, a, ha.1, hup, hlt⟩

/-- `RestrictedBestResponseStep` preserves membership in `jointFeasibleSet`. -/
theorem RestrictedBestResponseStep.right_mem (m : AirspaceOverloadModel M F T)
    {κ : ℝ} {x x' : F → ℝ} (h : m.RestrictedBestResponseStep κ x x') :
    x' ∈ m.jointFeasibleSet :=
  (RestrictedBestResponseStep.toRestrictedStep m h).right_mem

/-- Single unrestricted cost-improving best-response step (Definition 1):
`x ∈ A^n` and some agent `i` updates to `a ∈ BR_i(x)` strictly reducing `J_i`. -/
@[nolint defsWithUnderscore]
def BestResponseStep (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x x' : ∀ j : M, AgentAction m.owner j) : Prop :=
  x ∈ Set.pi Set.univ m.agentFeasibleSet ∧
    ∃ (i : M) (a : AgentAction m.owner i),
      GameTheory.IsBestResponseOn m.agentFeasibleSet (m.agentUtility κ) i x a ∧
        x' = Function.update x i a ∧
        m.agentUtility κ i x < m.agentUtility κ i x'

/-- Definitional equality for `BestResponseStep`. -/
theorem bestResponseStep_def (m : AirspaceOverloadModel M F T) (κ : ℝ)
    (x x' : ∀ j : M, AgentAction m.owner j) :
    m.BestResponseStep κ x x' =
      (x ∈ Set.pi Set.univ m.agentFeasibleSet ∧
        ∃ (i : M) (a : AgentAction m.owner i),
          GameTheory.IsBestResponseOn m.agentFeasibleSet (m.agentUtility κ) i x a ∧
            x' = Function.update x i a ∧
            m.agentUtility κ i x < m.agentUtility κ i x') := by rfl

/-- Every `BestResponseStep` is a `GameTheory.BetterResponseStepOn`. -/
theorem BestResponseStep.toBetterResponseStepOn (m : AirspaceOverloadModel M F T)
    {κ : ℝ} {x x' : ∀ j : M, AgentAction m.owner j} (h : m.BestResponseStep κ x x') :
    GameTheory.BetterResponseStepOn m.agentFeasibleSet (m.agentUtility κ) x x' := by
  rcases h with ⟨hx, i, a, hbr, hup, hlt⟩
  exact ⟨hx, i, a, hbr.mem, hup, hlt⟩

/-- A feasible profile `x ∈ A^n` is an admissible pure Nash equilibrium if and only if it admits
no outgoing `RestrictedStep`. -/
theorem isAdmissibleNashEquilibrium_iff_not_exists_restrictedStep
    (m : AirspaceOverloadModel M F T) (κ : ℝ) {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) :
    m.IsAdmissibleNashEquilibrium κ x ↔ ¬ ∃ x', m.RestrictedStep κ x x' := by
  rw [isAdmissibleNashEquilibrium_def]
  constructor
  · rintro ⟨-, hno⟩ ⟨_, _, i, a, ha, rfl, hlt⟩
    exact not_lt_of_ge (hno i a ha) hlt
  · intro hno
    refine ⟨hx, fun i a ha ↦ le_of_not_gt fun hlt ↦ hno ?_⟩
    exact ⟨unilateralUpdate m.owner x i a, hx, i, a, ha, rfl, hlt⟩

/-- A feasible profile `x ∈ A^n` is an admissible pure Nash equilibrium if and only if it admits
no outgoing `RestrictedBestResponseStep`. -/
theorem isAdmissibleNashEquilibrium_iff_not_exists_restrictedBestResponseStep
    (m : AirspaceOverloadModel M F T) (κ : ℝ) {x : F → ℝ} (hx : x ∈ m.jointFeasibleSet) :
    m.IsAdmissibleNashEquilibrium κ x ↔ ¬ ∃ x', m.RestrictedBestResponseStep κ x x' := by
  rw [m.isAdmissibleNashEquilibrium_iff_not_exists_restrictedStep κ hx]
  constructor
  · rintro hno ⟨x', hbr⟩
    exact hno ⟨x', hbr.toRestrictedStep⟩
  · rintro hno ⟨x', _, i, b, hb, rfl, hlt⟩
    classical
    obtain ⟨a, ha_fin, ha_min⟩ := Finset.exists_min_image (m.admissibleActionFinset x i)
      (fun c ↦ m.agentCost κ i (unilateralUpdate m.owner x i c))
      (m.admissibleActionFinset_nonempty hx i)
    have ha_adm : a ∈ m.admissibleActionSet x i := (m.mem_admissibleActionFinset_iff).mp ha_fin
    have hbr : m.IsAdmissibleBestResponse κ x i a :=
      ⟨ha_adm, fun c hc ↦ ha_min c ((m.mem_admissibleActionFinset_iff).mpr hc)⟩
    have hle : m.agentCost κ i (unilateralUpdate m.owner x i a) ≤
        m.agentCost κ i (unilateralUpdate m.owner x i b) :=
      hbr.2 b hb
    exact hno ⟨unilateralUpdate m.owner x i a, hx, i, a, hbr, rfl, hle.trans_lt hlt⟩

/-- A feasible profile `y ∈ ∏ i, A_i` is a pure Nash equilibrium if and only if it admits no
outgoing `BestResponseStep`. -/
theorem isNashEquilibriumOn_iff_not_exists_bestResponseStep
    (m : AirspaceOverloadModel M F T) (κ : ℝ) {y : ∀ j : M, AgentAction m.owner j}
    (hy : y ∈ Set.pi Set.univ m.agentFeasibleSet) :
    GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility κ) y ↔
      ¬ ∃ y', m.BestResponseStep κ y y' := by
  rw [GameTheory.isNashEquilibriumOn_iff_not_exists_betterResponseStepOn hy]
  constructor
  · rintro hno ⟨y', hbr⟩
    exact hno ⟨y', hbr.toBetterResponseStepOn⟩
  · rintro hno ⟨y', _, i, b, hb, rfl, hlt⟩
    classical
    let S_i : Finset (AgentAction m.owner i) :=
      Fintype.piFinset (fun _ : {f : F // m.owner f = i} ↦ m.actionSet)
    have hS_i : ∀ c, c ∈ S_i ↔ c ∈ m.agentFeasibleSet i := fun c ↦ by
      simp only [S_i, Fintype.mem_piFinset, mem_agentFeasibleSet_iff]
    have hne : S_i.Nonempty := ⟨y i, (hS_i (y i)).mpr (hy i trivial)⟩
    obtain ⟨a, ha_fin, ha_max⟩ := Finset.exists_max_image S_i
      (fun c ↦ m.agentUtility κ i (Function.update y i c)) hne
    have hbr : GameTheory.IsBestResponseOn m.agentFeasibleSet (m.agentUtility κ) i y a := by
      rw [GameTheory.isBestResponseOn_iff]
      exact ⟨(hS_i a).mp ha_fin, fun c hc ↦ ha_max c ((hS_i c).mpr hc)⟩
    have hle : m.agentUtility κ i (Function.update y i b) ≤
        m.agentUtility κ i (Function.update y i a) :=
      hbr.le hb
    exact hno ⟨Function.update y i a, hy, i, a, hbr, rfl, hlt.trans_le hle⟩

/-- Along any `RestrictedStep`, either `#O(x') < #O(x)` or `#O(x') = #O(x)` and `Φ(x') < Φ(x)`. -/
theorem restrictedStep_card_or_potential (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x x' : F → ℝ} (hstep : m.RestrictedStep κ x x') :
    (m.overloadedPairs x').card < (m.overloadedPairs x).card ∨
      ((m.overloadedPairs x').card = (m.overloadedPairs x).card ∧
        m.potentialFn κ x' < m.potentialFn κ x) := by
  classical
  rcases hstep with ⟨-, i, a, ha, rfl, hlt⟩
  by_cases hO : m.overloadedPairs (unilateralUpdate m.owner x i a) = m.overloadedPairs x
  · right
    refine ⟨congr_arg Finset.card hO, ?_⟩
    have hpot := m.agentCost_sub_eq_potentialFn_sub_of_overloadedPairs_eq κ hO
    linarith
  · left
    exact Finset.card_lt_card
      (m.overloadedPairs_ssubset_of_isNoNewOverload_of_ne
        ((m.mem_admissibleActionSet_iff).mp ha).2 hO)

/-- Finite restricted improvement path `(x^(0), ..., x^(k))` of length `k` in `A^n`. -/
@[nolint defsWithUnderscore]
def IsRestrictedPath (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → F → ℝ) : Prop :=
  (∀ t : Fin (k + 1), path t ∈ m.jointFeasibleSet) ∧
    ∀ t : Fin k, m.RestrictedStep κ (path t.castSucc) (path t.succ)

/-- Definitional equality for `IsRestrictedPath`. -/
theorem isRestrictedPath_def (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → F → ℝ) :
    m.IsRestrictedPath κ path =
      ((∀ t : Fin (k + 1), path t ∈ m.jointFeasibleSet) ∧
        ∀ t : Fin k, m.RestrictedStep κ (path t.castSucc) (path t.succ)) := by rfl

/-- Finite restricted best-response path `(x^(0), ..., x^(k))` of length `k` in `A^n`. -/
@[nolint defsWithUnderscore]
def IsRestrictedBestResponsePath (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → F → ℝ) : Prop :=
  (∀ t : Fin (k + 1), path t ∈ m.jointFeasibleSet) ∧
    ∀ t : Fin k, m.RestrictedBestResponseStep κ (path t.castSucc) (path t.succ)

/-- Definitional equality for `IsRestrictedBestResponsePath`. -/
theorem isRestrictedBestResponsePath_def (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → F → ℝ) :
    m.IsRestrictedBestResponsePath κ path =
      ((∀ t : Fin (k + 1), path t ∈ m.jointFeasibleSet) ∧
        ∀ t : Fin k, m.RestrictedBestResponseStep κ (path t.castSucc) (path t.succ)) := by rfl

/-- Every `IsRestrictedBestResponsePath` is an `IsRestrictedPath`. -/
theorem IsRestrictedBestResponsePath.toIsRestrictedPath (m : AirspaceOverloadModel M F T)
    {κ : ℝ} {k : ℕ} {path : Fin (k + 1) → F → ℝ}
    (hpath : m.IsRestrictedBestResponsePath κ path) : m.IsRestrictedPath κ path :=
  ⟨hpath.1, fun t ↦ (hpath.2 t).toRestrictedStep⟩

/-- Finite unrestricted best-response path `(y^(0), ..., y^(k))` of length `k` in `∏ i, A_i`. -/
@[nolint defsWithUnderscore]
def IsBestResponsePath (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → ∀ j : M, AgentAction m.owner j) : Prop :=
  (∀ t : Fin (k + 1), path t ∈ Set.pi Set.univ m.agentFeasibleSet) ∧
    ∀ t : Fin k, m.BestResponseStep κ (path t.castSucc) (path t.succ)

/-- Definitional equality for `IsBestResponsePath`. -/
theorem isBestResponsePath_def (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    (path : Fin (k + 1) → ∀ j : M, AgentAction m.owner j) :
    m.IsBestResponsePath κ path =
      ((∀ t : Fin (k + 1), path t ∈ Set.pi Set.univ m.agentFeasibleSet) ∧
        ∀ t : Fin k, m.BestResponseStep κ (path t.castSucc) (path t.succ)) := by rfl

/-- Every `IsBestResponsePath` is a `GameTheory.IsImprovementPathOn`. -/
theorem IsBestResponsePath.toIsImprovementPathOn (m : AirspaceOverloadModel M F T)
    {κ : ℝ} {k : ℕ} {path : Fin (k + 1) → ∀ j : M, AgentAction m.owner j}
    (hpath : m.IsBestResponsePath κ path) :
    GameTheory.IsImprovementPathOn m.agentFeasibleSet (m.agentUtility κ) path :=
  ⟨hpath.1, fun t ↦ (hpath.2 t).toBetterResponseStepOn⟩

end TerminationDefinitions

section TerminationProofs

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- Finite cardinality of `jointFeasibleSet` (`|A^n| = |A|^|F|`). -/
private def jointFeasibleFinset [DecidableEq F] (m : AirspaceOverloadModel M F T) :
    Finset (F → ℝ) :=
  Fintype.piFinset (fun _ : F ↦ m.actionSet)

omit [DecidableEq M] in
private lemma mem_jointFeasibleFinset_iff [DecidableEq F] (m : AirspaceOverloadModel M F T)
    {x : F → ℝ} :
    x ∈ m.jointFeasibleFinset ↔ x ∈ m.jointFeasibleSet := by
  simp only [jointFeasibleFinset, Fintype.mem_piFinset, mem_jointFeasibleSet_iff]

/-- Along any restricted improvement path, `#O(path t)` is antitone in `t`. -/
private lemma card_overloadedPairs_antitone (m : AirspaceOverloadModel M F T) {κ : ℝ} {k : ℕ}
    {path : Fin (k + 1) → F → ℝ} (hpath : m.IsRestrictedPath κ path)
    {p q : Fin (k + 1)} (hpq : p ≤ q) :
    (m.overloadedPairs (path q)).card ≤ (m.overloadedPairs (path p)).card := by
  have haux : ∀ d (hq : (p : ℕ) + d < k + 1),
      (m.overloadedPairs (path ⟨(p : ℕ) + d, hq⟩)).card ≤ (m.overloadedPairs (path p)).card := by
    intro d
    induction d with
    | zero =>
      intro hq
      have heq : (⟨(p : ℕ) + 0, hq⟩ : Fin (k + 1)) = p := by ext; simp
      rw [heq]
    | succ d ih =>
      intro hq
      have hlt_prev : (p : ℕ) + d < k + 1 := by omega
      have hstep := m.restrictedStep_card_or_potential κ
        (hpath.2 ⟨(p : ℕ) + d, by omega⟩)
      have hle_step : (m.overloadedPairs (path ⟨(p : ℕ) + (d + 1), hq⟩)).card ≤
          (m.overloadedPairs (path ⟨(p : ℕ) + d, hlt_prev⟩)).card := by
        rcases hstep with hlt | ⟨heq, -⟩
        · exact hlt.le
        · exact heq.le
      exact hle_step.trans (ih hlt_prev)
  have heq_q : q = ⟨(p : ℕ) + ((q : ℕ) - (p : ℕ)), by omega⟩ := by ext; dsimp only; omega
  rw [heq_q]
  exact haux ((q : ℕ) - (p : ℕ)) (by omega)

/-- Between any two indices `p < q` on a restricted path that share the same `#O`, the potential
function satisfies `Φ(path q) < Φ(path p)`. -/
private lemma potentialFn_lt_of_card_eq (m : AirspaceOverloadModel M F T) {κ : ℝ} {k : ℕ}
    {path : Fin (k + 1) → F → ℝ} (hpath : m.IsRestrictedPath κ path)
    {p q : Fin (k + 1)} (hpq : p < q)
    (hcard : (m.overloadedPairs (path q)).card = (m.overloadedPairs (path p)).card) :
    m.potentialFn κ (path q) < m.potentialFn κ (path p) := by
  have haux : ∀ d (hq : (p : ℕ) + d + 1 < k + 1),
      (m.overloadedPairs (path ⟨(p : ℕ) + d + 1, hq⟩)).card =
        (m.overloadedPairs (path p)).card →
      m.potentialFn κ (path ⟨(p : ℕ) + d + 1, hq⟩) < m.potentialFn κ (path p) := by
    intro d
    induction d with
    | zero =>
      intro hq _
      have hstep := m.restrictedStep_card_or_potential κ
        (hpath.2 ⟨(p : ℕ), by omega⟩)
      have heq0 : (⟨(p : ℕ), by omega⟩ : Fin k).castSucc = p := by ext; simp
      have heq1 : (⟨(p : ℕ), by omega⟩ : Fin k).succ = ⟨(p : ℕ) + 0 + 1, hq⟩ := by
        ext; simp
      rcases hstep with hlt | ⟨-, hpot⟩
      · rw [heq0, heq1] at hlt
        omega
      · rw [heq0, heq1] at hpot
        exact hpot
    | succ d ih =>
      intro hq hceq
      have hlt_mid : (p : ℕ) + d + 1 < k + 1 := by omega
      let mid : Fin (k + 1) := ⟨(p : ℕ) + d + 1, hlt_mid⟩
      have hle1 : (m.overloadedPairs (path ⟨(p : ℕ) + (d + 1) + 1, hq⟩)).card ≤
          (m.overloadedPairs (path mid)).card :=
        m.card_overloadedPairs_antitone hpath
          (show mid ≤ ⟨(p : ℕ) + (d + 1) + 1, hq⟩ by change (mid : ℕ) ≤ _; dsimp [mid]; omega)
      have hle2 : (m.overloadedPairs (path mid)).card ≤ (m.overloadedPairs (path p)).card :=
        m.card_overloadedPairs_antitone hpath
          (show p ≤ mid by change (p : ℕ) ≤ _; dsimp [mid]; omega)
      have hmid_eq : (m.overloadedPairs (path mid)).card = (m.overloadedPairs (path p)).card := by
        omega
      have hstep := m.restrictedStep_card_or_potential κ
        (hpath.2 ⟨(p : ℕ) + d + 1, by omega⟩)
      have heq_s1 : (⟨(p : ℕ) + d + 1, by omega⟩ : Fin k).castSucc = mid := by ext; rfl
      have heq_s2 : (⟨(p : ℕ) + d + 1, by omega⟩ : Fin k).succ =
          ⟨(p : ℕ) + (d + 1) + 1, hq⟩ := by ext; dsimp; omega
      rcases hstep with hlt | ⟨-, hpot⟩
      · rw [heq_s1, heq_s2] at hlt
        omega
      · rw [heq_s1, heq_s2] at hpot
        exact hpot.trans (ih hlt_mid hmid_eq)
  have heq_q : q = ⟨(p : ℕ) + ((q : ℕ) - (p : ℕ) - 1) + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [heq_q] at hcard ⊢
  exact haux ((q : ℕ) - (p : ℕ) - 1) (by omega) hcard

/-- Quantitative finite-time bound for Theorem 3: every restricted
improvement path has length `k < (|M| * |T| + 1) * |A|^|F|`. -/
theorem restrictedPath_length_lt (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    {path : Fin (k + 1) → F → ℝ} (hpath : m.IsRestrictedPath κ path) :
    k < (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F := by
  classical
  let B : Finset (ℕ × (F → ℝ)) :=
    Finset.range (Fintype.card M * Fintype.card T + 1) ×ˢ m.jointFeasibleFinset
  let φ : Fin (k + 1) → ℕ × (F → ℝ) :=
    fun t ↦ ((m.overloadedPairs (path t)).card, path t)
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hcard : (m.overloadedPairs (path p)).card = (m.overloadedPairs (path q)).card :=
      congr_arg Prod.fst hpq
    have hprof : path p = path q := congr_arg Prod.snd hpq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hpot := m.potentialFn_lt_of_card_eq hpath hlt hcard.symm
      rw [hprof] at hpot
      exact absurd hpot (lt_irrefl _)
    · rfl
    · have hpot := m.potentialFn_lt_of_card_eq hpath hgt hcard
      rw [hprof] at hpot
      exact absurd hpot (lt_irrefl _)
  have hsub : Finset.univ.image φ ⊆ B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, -, rfl⟩
    refine Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), (m.mem_jointFeasibleFinset_iff).mpr (hpath.1 t)⟩
    calc
      (m.overloadedPairs (path t)).card ≤ (Finset.univ : Finset (M × T)).card :=
        Finset.card_le_univ _
      _ = Fintype.card M * Fintype.card T := by simp [Fintype.card_prod]
  have hcard_le : k + 1 ≤ B.card := by
    calc
      k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin (k + 1)).symm
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  have hBcard : B.card =
      (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F := by
    simp [B, jointFeasibleFinset, Finset.card_product, Finset.card_range]
  omega

/-- Quantitative finite-time bound for restricted best-response dynamics: every restricted
best-response path has length `k < (|M| * |T| + 1) * |A|^|F|`. -/
theorem restrictedBestResponsePath_length_lt (m : AirspaceOverloadModel M F T) (κ : ℝ) {k : ℕ}
    {path : Fin (k + 1) → F → ℝ} (hpath : m.IsRestrictedBestResponsePath κ path) :
    k < (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F :=
  m.restrictedPath_length_lt κ hpath.toIsRestrictedPath

omit [Fintype M] [DecidableEq M] [Fintype F] [Fintype T] in
/-- Generic bounded-length path-completion lemma: any step relation on a feasible set `S` whose
paths have length bounded by `N` and whose non-terminal feasible states admit a step terminates in
finitely many steps from any `x₀ ∈ S`. -/
private lemma exists_bounded_path_to_terminal {α : Type*} (S : Set α) (Step : α → α → Prop)
    (Term : α → Prop) (N : ℕ)
    (hmem : ∀ {x y}, Step x y → y ∈ S)
    (hlen : ∀ (k : ℕ) (path : Fin (k + 1) → α),
      (∀ t, path t ∈ S) → (∀ t : Fin k, Step (path t.castSucc) (path t.succ)) → k < N)
    (hstep : ∀ {x}, x ∈ S → ¬ Term x → ∃ y, Step x y)
    {x₀ : α} (hx₀ : x₀ ∈ S) :
    ∃ (k : ℕ) (path : Fin (k + 1) → α),
      path 0 = x₀ ∧ (∀ t, path t ∈ S) ∧
        (∀ t : Fin k, Step (path t.castSucc) (path t.succ)) ∧ Term (path (Fin.last k)) := by
  have haux : ∀ r : ℕ, ∀ (k : ℕ) (path : Fin (k + 1) → α),
      path 0 = x₀ → (∀ t, path t ∈ S) → (∀ t : Fin k, Step (path t.castSucc) (path t.succ)) →
      N - k ≤ r →
      ∃ (k' : ℕ) (path' : Fin (k' + 1) → α),
        path' 0 = x₀ ∧ (∀ t, path' t ∈ S) ∧
          (∀ t : Fin k', Step (path' t.castSucc) (path' t.succ)) ∧ Term (path' (Fin.last k')) := by
    intro r
    induction r with
    | zero =>
      intro k path _ hS hP hr
      have hk_lt : k < N := hlen k path hS hP
      omega
    | succ r ih =>
      intro k path h0 hS hP hr
      by_cases hterm : Term (path (Fin.last k))
      · exact ⟨k, path, h0, hS, hP, hterm⟩
      · rcases hstep (hS (Fin.last k)) hterm with ⟨y, hy⟩
        let path' : Fin (k + 1 + 1) → α := Fin.snoc path y
        have hS' : ∀ t, path' t ∈ S := fun t ↦ Fin.lastCases
          (by simpa only [path', Fin.snoc_last] using hmem hy)
          (fun s ↦ by simpa only [path', Fin.snoc_castSucc] using hS s) t
        have hP' : ∀ t : Fin (k + 1), Step (path' t.castSucc) (path' t.succ) := fun t ↦
          Fin.lastCases
            (by
              have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := rfl
              simp only [path', hlast_succ, Fin.snoc_last, Fin.snoc_castSucc]
              exact hy)
            (fun s ↦ by
              have hsucc : s.castSucc.succ = s.succ.castSucc := Fin.castSucc_succ s
              simp only [path', hsucc, Fin.snoc_castSucc]
              exact hP s) t
        have hk_lt : k < N := hlen k path hS hP
        refine ih (k + 1) path' ?_ hS' hP' (by omega)
        have hzero : (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).castSucc := rfl
        simp only [path', hzero, Fin.snoc_castSucc, h0]
  exact haux N 0 (fun _ ↦ x₀) rfl (fun _ ↦ hx₀) (fun t ↦ Fin.elim0 t) (Nat.sub_le N 0)

/-- Starting from any feasible profile `x₀ ∈ A^n`, restricted better-response dynamics terminates in
finitely many steps at a pure Nash equilibrium with respect to `admissibleActionSet`. -/
theorem exists_restrictedPath_to_equilibrium (m : AirspaceOverloadModel M F T) (κ : ℝ)
    {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
      path 0 = x₀ ∧ m.IsRestrictedPath κ path ∧
        m.IsAdmissibleNashEquilibrium κ (path (Fin.last k)) := by
  let N := (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F
  obtain ⟨k, path, h0, hS, hP, hterm⟩ := exists_bounded_path_to_terminal
    m.jointFeasibleSet (m.RestrictedStep κ) (m.IsAdmissibleNashEquilibrium κ) N
    (fun h ↦ h.right_mem) (fun _ _ hS hP ↦ m.restrictedPath_length_lt κ ⟨hS, hP⟩)
    (fun {x} hx hnot ↦ by
      by_contra hno
      exact hnot ((m.isAdmissibleNashEquilibrium_iff_not_exists_restrictedStep κ hx).mpr hno))
    hx₀
  exact ⟨k, path, h0, ⟨hS, hP⟩, hterm⟩

/-- Theorem 3: starting from any feasible profile `x₀ ∈ A^n`,
restricted best-response dynamics terminates in finitely many steps at a pure Nash equilibrium
with respect to the admissible action set induced by Definition 4. -/
theorem exists_restrictedBestResponsePath_to_equilibrium (m : AirspaceOverloadModel M F T)
    (κ : ℝ) {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
      path 0 = x₀ ∧ m.IsRestrictedBestResponsePath κ path ∧
        m.IsAdmissibleNashEquilibrium κ (path (Fin.last k)) := by
  let N := (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F
  obtain ⟨k, path, h0, hS, hP, hterm⟩ := exists_bounded_path_to_terminal
    m.jointFeasibleSet (m.RestrictedBestResponseStep κ) (m.IsAdmissibleNashEquilibrium κ) N
    (fun h ↦ h.right_mem) (fun _ _ hS hP ↦ m.restrictedBestResponsePath_length_lt κ ⟨hS, hP⟩)
    (fun {x} hx hnot ↦ by
      by_contra hno
      exact hnot
        ((m.isAdmissibleNashEquilibrium_iff_not_exists_restrictedBestResponseStep κ hx).mpr hno))
    hx₀
  exact ⟨k, path, h0, ⟨hS, hP⟩, hterm⟩

omit [DecidableEq M] in
/-- Finite cardinality bound for `Set.pi Set.univ m.agentFeasibleSet` (`|A|^|F|`). -/
private lemma finite_pi_agentFeasibleSet (m : AirspaceOverloadModel M F T) :
    (Set.pi Set.univ m.agentFeasibleSet).Finite := by
  classical
  let S_fin : Finset (∀ i : M, AgentAction m.owner i) :=
    (m.jointFeasibleFinset).map (agentProfileEquiv m.owner).symm.toEmbedding
  have hS_eq : (S_fin : Set (∀ i : M, AgentAction m.owner i)) =
      Set.pi Set.univ m.agentFeasibleSet := by
    ext y
    simp only [S_fin, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      mem_jointFeasibleFinset_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (m.symm_mem_pi_agentFeasibleSet_iff).mpr hx
    · intro hy
      exact ⟨agentProfileEquiv m.owner y,
        (m.symm_mem_pi_agentFeasibleSet_iff).mp
          (by simpa only [Equiv.symm_apply_apply] using hy),
        Equiv.symm_apply_apply _ _⟩
  exact hS_eq ▸ S_fin.finite_toSet

/-- When `κ = 1`, every unrestricted best-response path on `∏ i, A_i` has length strictly less
than `|∏ i, A_i| = |A|^|F|`. -/
theorem unrestrictedBestResponsePath_length_lt_one (m : AirspaceOverloadModel M F T) {k : ℕ}
    {path : Fin (k + 1) → ∀ j : M, AgentAction m.owner j}
    (hpath : m.IsBestResponsePath 1 path) :
    k < m.actionSet.card ^ Fintype.card F := by
  classical
  have hpot : GameTheory.IsOrdinalPotentialOn m.agentFeasibleSet (m.agentUtility 1)
      (fun y ↦ -m.potentialFn 1 (agentProfileEquiv m.owner y)) :=
    (m.isExactPotentialOn_agentUtility_one).isOrdinalPotentialOn
  have hfin := m.finite_pi_agentFeasibleSet
  have hlt := hpot.improvementPath_length_lt hfin hpath.toIsImprovementPathOn
  have hcard : hfin.toFinset.card = m.actionSet.card ^ Fintype.card F := by
    have hbij : hfin.toFinset.card = m.jointFeasibleFinset.card := by
      refine Finset.card_bij (fun y _ ↦ agentProfileEquiv m.owner y) ?_ ?_ ?_
      · intro y hy
        rw [Set.Finite.mem_toFinset] at hy
        rw [mem_jointFeasibleFinset_iff, ← m.symm_mem_pi_agentFeasibleSet_iff,
          Equiv.symm_apply_apply]
        exact hy
      · intro y₁ _ y₂ _ heq
        exact (agentProfileEquiv m.owner).injective heq
      · intro x hx
        rw [mem_jointFeasibleFinset_iff] at hx
        refine ⟨(agentProfileEquiv m.owner).symm x, ?_, Equiv.apply_symm_apply _ _⟩
        rw [Set.Finite.mem_toFinset]
        exact (m.symm_mem_pi_agentFeasibleSet_iff).mpr hx
    rw [hbij, jointFeasibleFinset]
    simp
  exact hcard ▸ hlt

/-- When `κ = 1`, unconstrained better-response dynamics on `A^n` terminates in finite time at a
pure Nash equilibrium `GameTheory.IsNashEquilibriumOn` on `∏ i, A_i`. -/
theorem exists_unrestrictedPath_to_equilibrium_one (m : AirspaceOverloadModel M F T)
    {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    ∃ (k : ℕ) (path : Fin (k + 1) → ∀ i : M, AgentAction m.owner i),
      path 0 = (agentProfileEquiv m.owner).symm x₀ ∧
        GameTheory.IsImprovementPathOn m.agentFeasibleSet (m.agentUtility 1) path ∧
        GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility 1)
          (path (Fin.last k)) := by
  classical
  have hpot : GameTheory.IsOrdinalPotentialOn m.agentFeasibleSet (m.agentUtility 1)
      (fun y ↦ -m.potentialFn 1 (agentProfileEquiv m.owner y)) :=
    (m.isExactPotentialOn_agentUtility_one).isOrdinalPotentialOn
  have hfin := m.finite_pi_agentFeasibleSet
  obtain ⟨k, path, h0, hS, hP, hterm⟩ := exists_bounded_path_to_terminal
    (Set.pi Set.univ m.agentFeasibleSet)
    (GameTheory.BetterResponseStepOn m.agentFeasibleSet (m.agentUtility 1))
    (GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility 1))
    hfin.toFinset.card
    (fun h ↦ h.right_mem)
    (fun _ _ hS hP ↦ hpot.improvementPath_length_lt hfin ⟨hS, hP⟩)
    (fun {y} hy hnot ↦ by
      by_contra hno
      exact hnot ((GameTheory.isNashEquilibriumOn_iff_not_exists_betterResponseStepOn hy).mpr hno))
    ((m.symm_mem_pi_agentFeasibleSet_iff).mpr hx₀)
  exact ⟨k, path, h0, ⟨hS, hP⟩, hterm⟩

/-- When `κ = 1`, unconstrained best-response dynamics on `A^n` terminates in finite time at a
pure Nash equilibrium `GameTheory.IsNashEquilibriumOn` on `∏ i, A_i`. -/
theorem exists_unrestrictedBestResponsePath_to_equilibrium_one (m : AirspaceOverloadModel M F T)
    {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    ∃ (k : ℕ) (path : Fin (k + 1) → ∀ i : M, AgentAction m.owner i),
      path 0 = (agentProfileEquiv m.owner).symm x₀ ∧
        m.IsBestResponsePath 1 path ∧
        GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility 1)
          (path (Fin.last k)) := by
  obtain ⟨k, path, h0, hS, hP, hterm⟩ := exists_bounded_path_to_terminal
    (Set.pi Set.univ m.agentFeasibleSet)
    (m.BestResponseStep 1)
    (GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility 1))
    (m.actionSet.card ^ Fintype.card F)
    (fun h ↦ h.toBetterResponseStepOn.right_mem)
    (fun _ _ hS hP ↦ m.unrestrictedBestResponsePath_length_lt_one ⟨hS, hP⟩)
    (fun {y} hy hnot ↦ by
      by_contra hno
      exact hnot ((m.isNashEquilibriumOn_iff_not_exists_bestResponseStep 1 hy).mpr hno))
    ((m.symm_mem_pi_agentFeasibleSet_iff).mpr hx₀)
  exact ⟨k, path, h0, ⟨hS, hP⟩, hterm⟩

/-- Theorem 4: unified convergence theorem for best-response dynamics.
1. When `κ = 1`, the game admits an unconditional exact potential, every cost-improving
   best-response path has length `< |A|^|F|`, and best-response dynamics from `x₀` terminates in
   finite time at a pure Nash equilibrium on `∏ i, A_i`.
2. When `0 ≤ κ < 1`, under the no-new-overload restriction (`IsNoNewOverload`), every restricted
   best-response path has length `< (|M| * |T| + 1) * |A|^|F|` and restricted best-response
   dynamics from `x₀` terminates in finite time at a pure Nash equilibrium with respect to the
   admissible action set induced by Definition 4. -/
theorem convergence_brd (m : AirspaceOverloadModel M F T) {κ : ℝ}
    {x₀ : F → ℝ} (hx₀ : x₀ ∈ m.jointFeasibleSet) :
    (κ = 1 →
      GameTheory.IsExactPotential (m.agentUtility 1)
        (fun y ↦ -m.potentialFn 1 (agentProfileEquiv m.owner y)) ∧
      (∀ (k : ℕ) (path : Fin (k + 1) → ∀ i : M, AgentAction m.owner i),
        m.IsBestResponsePath 1 path → k < m.actionSet.card ^ Fintype.card F) ∧
      ∃ (k : ℕ) (path : Fin (k + 1) → ∀ i : M, AgentAction m.owner i),
        path 0 = (agentProfileEquiv m.owner).symm x₀ ∧
          m.IsBestResponsePath 1 path ∧
          GameTheory.IsNashEquilibriumOn m.agentFeasibleSet (m.agentUtility 1)
            (path (Fin.last k))) ∧
    (0 ≤ κ ∧ κ < 1 →
      (∀ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
        m.IsRestrictedBestResponsePath κ path →
          k < (Fintype.card M * Fintype.card T + 1) * m.actionSet.card ^ Fintype.card F) ∧
      ∃ (k : ℕ) (path : Fin (k + 1) → F → ℝ),
        path 0 = x₀ ∧ m.IsRestrictedBestResponsePath κ path ∧
          m.IsAdmissibleNashEquilibrium κ (path (Fin.last k))) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact ⟨m.isExactPotential_agentUtility_one,
      fun k path hp ↦ m.unrestrictedBestResponsePath_length_lt_one hp,
      m.exists_unrestrictedBestResponsePath_to_equilibrium_one hx₀⟩
  · exact ⟨fun k path hp ↦ m.restrictedBestResponsePath_length_lt κ hp,
      m.exists_restrictedBestResponsePath_to_equilibrium κ hx₀⟩

end TerminationProofs

section FeasibilityOptimality

variable {M F T : Type*} [Fintype M] [DecidableEq M] [Fintype F] [Fintype T]

/-- When `κ = 1`, `Φ(x) ≥ 0` for every profile `x`. -/
theorem potentialFn_one_nonneg (m : AirspaceOverloadModel M F T) (x : F → ℝ) :
    0 ≤ m.potentialFn 1 x := by
  rw [potentialFn_one]
  exact Finset.sum_nonneg fun i _ ↦ m.cumulativeOverload_nonneg i x

/-- Theorem 5: when `κ = 1`, any feasible overload-free solution
`xStar` (`IsFeasible m xStar`) is a global minimizer of the potential function `Φ`. -/
theorem isFeasible_isMinOn_potentialFn_one (m : AirspaceOverloadModel M F T) {xStar : F → ℝ}
    (hfeas : m.IsFeasible xStar) :
    IsMinOn (m.potentialFn 1) Set.univ xStar := by
  intro x _
  rw [isFeasible_def] at hfeas
  have h0 : m.potentialFn 1 xStar = 0 := by
    rw [potentialFn_one, hfeas]
  change m.potentialFn 1 xStar ≤ m.potentialFn 1 x
  rw [h0]
  exact m.potentialFn_one_nonneg x

end FeasibilityOptimality

section NonVacuityWitness

/-- Concrete two-sector, two-flight, two-time-bin airspace model demonstrating joint
non-vacuity of the definitions and theorems:
- Sectors `0` and `1` each have capacity `1` and bin length `1.0`.
- Flight `0` (owned by sector `0`) traverses sector `0` during `[0, 1)`.
- Flight `1` (owned by sector `1`) traverses sector `0` during `[0, 1)` and sector `1`
  during `[1, 2)`.
- Action set `{0, 1}` allows delaying departure by `0` or `1` bin. -/
@[nolint defsWithUnderscore]
noncomputable def twoSectorWitnessModel : AirspaceOverloadModel (Fin 2) (Fin 2) (Fin 2) where
  owner f := f
  binTime τ := (τ : ℕ)
  binLength := 1
  binLength_pos := zero_lt_one
  binSpacing := by
    intro τ₁ τ₂ hne
    fin_cases τ₁ <;> fin_cases τ₂ <;> simp_all
  capacity _ := 1
  capacity_pos _ := zero_lt_one
  entryTime f i :=
    if f = 0 then 0
    else (if i = 0 then 0 else 1)
  exitTime f i :=
    if f = 0 then (if i = 0 then 1 else 0)
    else (if i = 0 then 1 else 2)
  entryTime_le_exitTime := by
    intro f i
    fin_cases f <;> fin_cases i <;> norm_num
  actionSet := {0, 1}
  actionSet_nonempty := ⟨0, by simp⟩

private lemma twoSectorWitness_flightsOf (i : Fin 2) :
    twoSectorWitnessModel.flightsOf i = {i} := by
  ext f
  simp only [mem_flightsOf_iff, Finset.mem_singleton]
  rfl

private lemma twoSectorWitness_occupancyCount_eval (j i τ : Fin 2) (x : Fin 2 → ℝ) :
    twoSectorWitnessModel.occupancyCount j i τ x =
      if twoSectorWitnessModel.shiftedEntryTime j i (x j) ≤
          twoSectorWitnessModel.binTime τ ∧
        twoSectorWitnessModel.binTime τ <
          twoSectorWitnessModel.shiftedExitTime j i (x j)
      then 1 else 0 := by
  classical
  rw [occupancyCount_def, twoSectorWitness_flightsOf]
  convert (Finset.card_filter _ _).trans (Finset.sum_singleton _ _)

/-- At the zero-delay initial schedule `fun _ ↦ 0`, sector `0` has occupancy `2 > 1` at bin `0`,
so the initial schedule is not feasible (`¬ IsFeasible`). -/
theorem twoSectorWitness_initial_not_isFeasible :
    ¬ twoSectorWitnessModel.IsFeasible (fun _ ↦ 0) := by
  rw [isFeasible_iff]
  push Not
  refine ⟨0, ?_⟩
  have hpos : 0 < twoSectorWitnessModel.binOverload 0 0 (fun _ ↦ 0) := by
    rw [binOverload_pos_iff, totalOccupancy_def, Fin.sum_univ_two, occupancyContrib_def,
      occupancyContrib_def, twoSectorWitness_occupancyCount_eval,
      twoSectorWitness_occupancyCount_eval]
    simp [twoSectorWitnessModel, shiftedEntryTime_def, shiftedExitTime_def]
  intro h0
  have hb0 := (twoSectorWitnessModel.cumulativeOverload_eq_zero_iff 0 (fun _ ↦ 0)).mp h0 0
  linarith

/-- Delaying flight `1` by `1` bin (`fun f ↦ if f = 0 then 0 else 1`) eliminates all sector
overloads (`IsFeasible`), and is a constrained pure Nash equilibrium for all `κ ≥ 0`. -/
theorem twoSectorWitness_shifted_isFeasible_and_equilibrium {κ : ℝ} (hκ : 0 ≤ κ) :
    twoSectorWitnessModel.IsFeasible (fun f ↦ if f = 0 then 0 else 1) ∧
      twoSectorWitnessModel.IsAdmissibleNashEquilibrium κ (fun f ↦ if f = 0 then 0 else 1) := by
  let xStar : Fin 2 → ℝ := fun f ↦ if f = 0 then 0 else 1
  have hfeas : twoSectorWitnessModel.IsFeasible xStar := by
    rw [isFeasible_iff]
    intro i
    rw [cumulativeOverload_eq_zero_iff]
    intro τ
    rw [binOverload_eq_zero_iff, totalOccupancy_def, Fin.sum_univ_two, occupancyContrib_def,
      occupancyContrib_def, twoSectorWitness_occupancyCount_eval,
      twoSectorWitness_occupancyCount_eval]
    fin_cases i <;> fin_cases τ <;>
      simp [twoSectorWitnessModel, shiftedEntryTime_def, shiftedExitTime_def, xStar] <;>
      norm_num
  refine ⟨hfeas, ?_, ?_⟩
  · rw [mem_jointFeasibleSet_iff]
    intro f
    fin_cases f <;> simp [twoSectorWitnessModel]
  · intro i a _
    have hcost0 : twoSectorWitnessModel.agentCost κ i xStar = 0 := by
      have hall := twoSectorWitnessModel.isFeasible_iff.mp hfeas
      simp [agentCost_def, hall]
    rw [hcost0, agentCost_def]
    exact add_nonneg (twoSectorWitnessModel.cumulativeOverload_nonneg i _)
      (mul_nonneg hκ
        (Finset.sum_nonneg fun j _ ↦ twoSectorWitnessModel.cumulativeOverload_nonneg j _))

/-- The zero-delay initial schedule `fun _ ↦ 0` belongs to
`twoSectorWitnessModel.jointFeasibleSet`. -/
theorem twoSectorWitness_zero_mem_jointFeasibleSet :
    (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ twoSectorWitnessModel.jointFeasibleSet := by
  rw [mem_jointFeasibleSet_iff]
  intro f
  simp [twoSectorWitnessModel]

/-- For every `κ : ℝ`, the overloaded initial schedule `fun _ ↦ 0` is not an admissible pure Nash
equilibrium because agent `0` can feasibly shift flight `0` to `1` without creating new overloads
and strictly reduce `J_0` from `1` to `0`. -/
theorem twoSectorWitness_zero_not_isAdmissibleNashEquilibrium (κ : ℝ) :
    ¬ twoSectorWitnessModel.IsAdmissibleNashEquilibrium κ (fun _ ↦ 0) := by
  rw [isAdmissibleNashEquilibrium_def]
  rintro ⟨-, hne⟩
  let a : AgentAction twoSectorWitnessModel.owner 0 := fun _ ↦ 1
  have hadm : a ∈ twoSectorWitnessModel.admissibleActionSet (fun _ ↦ 0) 0 := by
    rw [mem_admissibleActionSet_iff, mem_agentFeasibleSet_iff, isNoNewOverload_iff]
    refine ⟨fun _ ↦ by simp [twoSectorWitnessModel, a], fun j τ _ ↦ ?_⟩
    rw [binOverload_eq_zero_iff, totalOccupancy_def, Fin.sum_univ_two, occupancyContrib_def,
      occupancyContrib_def, twoSectorWitness_occupancyCount_eval,
      twoSectorWitness_occupancyCount_eval]
    fin_cases j <;> fin_cases τ <;>
      simp [twoSectorWitnessModel, shiftedEntryTime_def, shiftedExitTime_def, a] <;>
      norm_num
  have hle := hne 0 a hadm
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hcost_x0 : twoSectorWitnessModel.agentCost κ 0 (fun _ ↦ 0) = 1 := by
    simp only [agentCost_def, herase, Finset.sum_singleton, cumulativeOverload_def,
      Fin.sum_univ_two, binOverload_def, totalOccupancy_def, occupancyContrib_def,
      twoSectorWitness_occupancyCount_eval]
    simp [twoSectorWitnessModel, shiftedEntryTime_def, shiftedExitTime_def]
    norm_num
  have hcost_xa : twoSectorWitnessModel.agentCost κ 0
      (unilateralUpdate twoSectorWitnessModel.owner (fun _ ↦ 0) 0 a) = 0 := by
    simp only [agentCost_def, herase, Finset.sum_singleton, cumulativeOverload_def,
      Fin.sum_univ_two, binOverload_def, totalOccupancy_def, occupancyContrib_def,
      twoSectorWitness_occupancyCount_eval]
    simp [twoSectorWitnessModel, shiftedEntryTime_def, shiftedExitTime_def, a]
    norm_num
  linarith

end NonVacuityWitness

end AirspaceOverloadModel

end Papers.arxiv_2511_13770
