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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2502_13697.MatrixForm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear Programming Equivalence for Finite-Horizon Vector-Valued MDPs

This module formalizes the linear programming reformulation of finite-horizon vector-valued Markov
decision processes (`VMDP`):

- **Reward-to-go and value expansion**: backward recursion `rewardToGo`, state-action expansion of
  `expectedRewardFrom`, equality `expectedRewardFrom π s₀ = rewardToGo π 0 s₀`, and vectorized
  objective identity `policyValue π = rewardMatrix *ᵥ stateActionFreq π`.
- **State-action frequencies and regularity**: feasibility of `stateActionFreq π` in
  `stateActionFreqSet`, state reachability `IsReachable`, regular policies `IsRegularPolicy`, the
  regularization idempotent `regularize`, policy equivalence `PolicyEquiv`, the quotient bijection
  `quotientPolicyEquivRegularPolicy` (`Π/~ ≃ Π_r`), characterizations of unreachable states and
  regular vMDPs (including the dynamics digraph), and the canonical bijection
  `regularPolicyEquivFreq` between regular policies and `stateActionFreqSet`.
- **Main equivalence, rank, and single-initial-state variant**: equality of value sets
  `lpValueSet = valueSet`, equivalence of efficient policies and efficient LP solutions (including
  `numObjectives = 1`), full row rank of `constraintMatrix` with `card RowIdx < card VarIdx`, and
  the single-initial-state variant.

## Main declarations

- `VMDP.rewardToGo`, `VMDP.expectedRewardFrom_eq_sum_state_action`,
  `VMDP.expectedRewardFrom_eq_rewardToGo_zero`, `VMDP.policyValue_eq_rewardMatrix_mulVec`,
  `VMDP.stateActionFreq_mem_stateActionFreqSet`, `VMDP.IsReachable`, `VMDP.IsRegularPolicy`,
  `VMDP.regularize`, `VMDP.PolicyEquiv`, `VMDP.policySetoid`,
  `VMDP.quotientPolicyEquivRegularPolicy`, `VMDP.IsRegularVMDP`, `VMDP.exists_unreachable_iff`,
  `VMDP.forall_isRegularPolicy_iff_isReachable_castSucc`,
  `VMDP.isRegularVMDP_of_forall_isRegularPolicy`, `VMDP.forall_exists_unreachable_iff`,
  `VMDP.isReachable_uniformPolicy_of_exists_forall_isReachable`,
  `VMDP.isReachable_castSucc_iff_sum_pos`, `VMDP.actionProb_eq_div_sum_stateActionFreq`,
  `VMDP.regularPolicy_eq_iff_stateActionFreq_eq`, `VMDP.policyOfFreq`,
  `VMDP.regularPolicyEquivFreq`, `VMDP.policyEquiv_policyOfFreq_iff`, `VMDP.lpValueSet_eq_valueSet`,
  `VMDP.isEfficientPolicy_iff_isEfficientLP`, `VMDP.scalar_isEfficientPolicy_iff_isMaxOn`,
  `VMDP.rank_constraintMatrix`, `VMDP.singleStateRhs`, `VMDP.singleStateFreqSet`,
  `VMDP.singleStateFreq`, `VMDP.singleState_lpValueSet_eq_valueSet`,
  `VMDP.singleState_isEfficient_iff`.

## Source correspondence

Corresponds to Section 3 (`\label{sect_LP}`, Equations (3.1)–(3.6), Proposition 3.1, Definition 3.3,
Lemmas 3.4–3.8, Proposition 3.9, Theorem 3.10, Lemma 3.11) and Section 9 (`\label{sect_conclusion}`,
single-initial-state variant) of `pjo-sample_1_.tex`
(`arXiv:2502.13697`).

## Formalization Notes

Two prose claims in Section 3 (`pjo-sample_1_.tex:636-637` and `646-647`, `arXiv:2502.13697v3`)
require sharper formulations in full generality; their sharp valid forms are
`isReachable_uniformPolicy_of_exists_forall_isReachable` and
`forall_isRegularPolicy_iff_isReachable_castSucc` / `isRegularVMDP_of_forall_isRegularPolicy`,
with concrete `VMDP` counterexamples in `WeightRecovery.lean` (documented in `README.md`).
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-! ### Private Algebraic and Measure Helpers -/

private lemma pmf_fin_eq_pure_iff_toReal {n : ℕ} (μ : PMF (Fin n)) (a : Fin n) :
    μ = PMF.pure a ↔ (μ a).toReal = 1 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩; ext a'
  have ha1 : μ a = 1 := by
    simpa [ENNReal.ofReal_toReal (PMF.apply_ne_top μ a)] using congrArg ENNReal.ofReal h
  by_cases ha' : a' = a
  · subst ha'; simp [ha1]
  · simp only [PMF.pure_apply, ha', ↓reduceIte]
    have hrest : ∑ b ∈ Finset.univ.erase a, (μ b).toReal = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun b ↦ (μ b).toReal) (Finset.mem_univ a)
      linarith [PMF.sum_toReal_eq_one μ]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp
      hrest a' (Finset.mem_erase.mpr ⟨ha', Finset.mem_univ a'⟩)
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (PMF.apply_ne_top μ a')

private lemma sum_pos_iff_exists_pos {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 < ∑ x, f x ↔ ∃ x, 0 < f x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ Finset.sum_pos' (fun y _ ↦ hf y) ⟨x, Finset.mem_univ x, hx⟩⟩
  by_contra hnone; push Not at hnone
  have hzero : ∑ x : α, f x = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hnone x) (hf x)
  linarith

private lemma sum_initDist_mul_pos_iff {f : Fin M.numStates → ℝ} (hf : ∀ j, 0 ≤ f j) :
    0 < ∑ j : Fin M.numStates, M.initDist j * f j ↔ ∃ j, 0 < f j := by
  rw [sum_pos_iff_exists_pos (fun j ↦ mul_nonneg (M.initDist_pos j).le (hf j))]
  exact exists_congr fun j ↦ mul_pos_iff_of_pos_left (M.initDist_pos j)

private lemma reflTransGen_mono {α : Type*} {r₁ r₂ : α → α → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {a b : α} (hab : Relation.ReflTransGen r₁ a b) : Relation.ReflTransGen r₂ a b := by
  induction hab with | refl => exact .refl | tail _ hs ih => exact ih.tail (h _ _ hs)

private lemma lastEpoch_succ :
    (⟨M.numDecisionEpochs - 1,
      Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩ : Fin M.numDecisionEpochs).succ =
    Fin.last M.numDecisionEpochs := by
  ext; simp only [Fin.val_succ, Fin.val_last]; have hpos := M.numDecisionEpochs_pos; omega

private lemma sum_traj_smul_comp {β : Type*} [Fintype β] (μ : PMF M.Trajectory)
    (f : M.Trajectory → β) (g : β → Fin M.numObjectives → ℝ) :
    ∑ τ : M.Trajectory, (μ τ).toReal • g (f τ) =
      ∑ b : β, (μ.toMeasure {τ | f τ = b}).toReal • g b := by
  classical
  have hsplit : ∀ τ : M.Trajectory,
      (μ τ).toReal • g (f τ) = ∑ b : β, if f τ = b then (μ τ).toReal • g b else 0 := fun τ ↦ by
    rw [Finset.sum_eq_single (f τ) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp
  simp_rw [hsplit]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfac : ∀ τ, (if f τ = b then (μ τ).toReal • g b else 0) =
      (if f τ = b then (μ τ).toReal else 0) • g b := fun τ ↦ by split_ifs <;> simp
  simp_rw [hfac, ← Finset.sum_smul]; congr 1
  rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum
    (fun τ _ ↦ by by_cases h : f τ = b <;> simp [Set.indicator, h, PMF.apply_ne_top])]
  exact Finset.sum_congr rfl fun τ _ ↦ by by_cases h : f τ = b <;> simp [Set.indicator, h]

private lemma sum_stateDist_actionProb_transProb (π : M.Policy) (j : Fin M.numStates)
    (t : Fin M.numDecisionEpochs) (s' s : Fin M.numStates) :
    ∑ a : Fin (M.numActions s'), (M.stateDistGiven π j t.castSucc s').toReal *
        M.actionProb π t s' a * M.transProbReal t s' a s =
      (M.stateDistGiven π j t.castSucc s').toReal *
        ∑ a : Fin (M.numActions s'), M.transProbReal t s' a s * M.actionProb π t s' a := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

private noncomputable def flowStep (x : M.VarIdx → ℝ) (t : Fin M.numDecisionEpochs)
    (j : Fin M.numStates) : ℝ :=
  ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s), M.transProbReal t s a j * x (.inl (t, ⟨s, a⟩))

/-! ### Backward Reward-to-Go Recursion and Value Expansion -/

/-- Backward reward-to-go `u_t^π(s)` from epoch `t` onward starting at state `s`. -/
noncomputable def rewardToGo (π : M.Policy) :
    Fin (M.numDecisionEpochs + 1) → Fin M.numStates → Fin M.numObjectives → ℝ :=
  Fin.reverseInduction M.termReward fun t u s ↦
    ∑ a : Fin (M.numActions s), M.actionProb π t s a •
      (M.reward t s a + ∑ j : Fin M.numStates, M.transProbReal t s a j • u j)

/-- Terminal base case `u_T^π = R_T`. -/
@[simp] theorem rewardToGo_last (π : M.Policy) :
    M.rewardToGo π (Fin.last M.numDecisionEpochs) = M.termReward := by
  rw [rewardToGo, Fin.reverseInduction_last]

/-- One-step backward Bellman recursion for `rewardToGo`. -/
@[simp] theorem rewardToGo_castSucc (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) : M.rewardToGo π t.castSucc s =
      ∑ a : Fin (M.numActions s), M.actionProb π t s a •
        (M.reward t s a + ∑ j : Fin M.numStates,
          M.transProbReal t s a j • M.rewardToGo π t.succ j) := by
  dsimp only [rewardToGo]; rw [Fin.reverseInduction_castSucc]

/-- State-action marginal expansion of the expected total reward `v^π(s₀)`. -/
theorem expectedRewardFrom_eq_sum_state_action (π : M.Policy) (s₀ : Fin M.numStates) :
    M.expectedRewardFrom π s₀ =
      (∑ t : Fin M.numDecisionEpochs, ∑ j : Fin M.numStates, ∑ a : Fin (M.numActions j),
        ((M.stateDistGiven π s₀ t.castSucc j).toReal * M.actionProb π t j a) •
          M.reward t j a) +
      ∑ j : Fin M.numStates,
        (M.stateDistGiven π s₀ (Fin.last M.numDecisionEpochs) j).toReal • M.termReward j := by
  rw [M.expectedRewardFrom_eq_sum]
  simp_rw [M.trajTotalReward_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [M.sum_traj_smul_comp (M.trajPMFGiven π s₀)
      (fun τ ↦ (⟨τ.state t.castSucc, τ.action t⟩ : (j : Fin M.numStates) × Fin (M.numActions j)))
      (fun p ↦ M.reward t p.1 p.2), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← M.trajMeasureGiven_def, M.trajMeasureGiven_state_action, ENNReal.toReal_mul,
      M.actionProb_def]
  · rw [M.sum_traj_smul_comp (M.trajPMFGiven π s₀)
      (fun τ ↦ τ.state (Fin.last M.numDecisionEpochs)) M.termReward]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← M.trajMeasureGiven_def, M.trajMeasureGiven_state]

/-- Equality `expectedRewardFrom π s₀ = rewardToGo π 0 s₀`. -/
theorem expectedRewardFrom_eq_rewardToGo_zero (π : M.Policy) (s₀ : Fin M.numStates) :
    M.expectedRewardFrom π s₀ = M.rewardToGo π 0 s₀ := by
  let S : Fin (M.numDecisionEpochs + 1) → Fin M.numObjectives → ℝ :=
    fun r ↦ ∑ j : Fin M.numStates, (M.stateDistGiven π s₀ r j).toReal • M.rewardToGo π r j
  have h0 : S 0 = M.rewardToGo π 0 s₀ := by
    simp only [S, M.stateDistGiven_zero]
    rw [Finset.sum_eq_single s₀ (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  have hstep : ∀ t : Fin M.numDecisionEpochs, S t.castSucc - S t.succ =
      ∑ j : Fin M.numStates, ∑ a : Fin (M.numActions j),
        ((M.stateDistGiven π s₀ t.castSucc j).toReal * M.actionProb π t j a) •
          M.reward t j a := fun t ↦ sub_eq_of_eq_add <| by
    simp only [S, rewardToGo_castSucc, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
      smul_smul]; congr 1
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.stateDistGiven_succ_toReal π s₀ t j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by congr 1; ring
  have hteles : ∑ t : Fin M.numDecisionEpochs, (S t.castSucc - S t.succ) =
      S 0 - S (Fin.last M.numDecisionEpochs) := by
    rw [Finset.sum_sub_distrib]; ext i
    have h1 := congrFun (Fin.sum_univ_castSucc S) i
    have h2 := congrFun (Fin.sum_univ_succ S) i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; linarith
  rw [M.expectedRewardFrom_eq_sum_state_action]; simp_rw [← hstep]; rw [hteles, h0]
  rw [← (by simp [S] : S (Fin.last M.numDecisionEpochs) =
    ∑ j, (M.stateDistGiven π s₀ (Fin.last M.numDecisionEpochs) j).toReal • M.termReward j),
    sub_add_cancel]

/-- Vectorized objective identity `∑ s, α(s) v^π(s) = C *ᵥ x_π`. -/
theorem policyValue_eq_rewardMatrix_mulVec (π : M.Policy) :
    M.policyValue π = M.rewardMatrix *ᵥ M.stateActionFreq π := by
  rw [M.policyValue_def, M.rewardMatrix_mulVec]
  simp_rw [M.expectedRewardFrom_eq_sum_state_action, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, smul_smul]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [M.stateActionFreq_inl, ← Finset.sum_smul]
    congr 1; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.stateActionFreq_inr, ← Finset.sum_smul]

/-! ### Feasibility of Induced State-Action Frequencies -/

/-- Epoch-0 marginal flow of `stateActionFreq π` equals `initDist`. -/
theorem stateActionFreq_sum_zero (π : M.Policy) (j : Fin M.numStates) :
    ∑ a : Fin (M.numActions j),
      M.stateActionFreq π (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) = M.initDist j := by
  rw [M.sum_stateActionFreq_inl]
  have h0 : (⟨0, M.numDecisionEpochs_pos⟩ : Fin M.numDecisionEpochs).castSucc = 0 := rfl
  simp_rw [h0, M.stateDistGiven_zero]
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp

private lemma sum_transProbReal_mul_stateActionFreq (π : M.Policy)
    (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    M.flowStep (M.stateActionFreq π) t j =
      ∑ i : Fin M.numStates, M.initDist i * (M.stateDistGiven π i t.succ j).toReal := by
  simp_rw [flowStep, M.stateActionFreq_inl, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [M.stateDistGiven_succ_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Flow conservation of `stateActionFreq π` between consecutive epochs `t` and `t + 1`. -/
theorem stateActionFreq_flow_succ (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (ht : t.val + 1 < M.numDecisionEpochs) (j : Fin M.numStates) :
    ∑ a : Fin (M.numActions j), M.stateActionFreq π (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩)) =
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        M.transProbReal t s a j * M.stateActionFreq π (.inl (t, ⟨s, a⟩)) := by
  change _ = M.flowStep (M.stateActionFreq π) t j
  rw [sum_transProbReal_mul_stateActionFreq, M.sum_stateActionFreq_inl]; rfl

/-- Terminal state frequencies of `stateActionFreq π` at epoch `T`. -/
theorem stateActionFreq_term (π : M.Policy) (j : Fin M.numStates) :
    M.stateActionFreq π (.inr j) =
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        M.transProbReal ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
          s a j * M.stateActionFreq π (.inl (⟨M.numDecisionEpochs - 1,
            Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩, ⟨s, a⟩)) := by
  change _ = M.flowStep (M.stateActionFreq π) _ j
  rw [sum_transProbReal_mul_stateActionFreq, M.stateActionFreq_inr, M.lastEpoch_succ]

/-- Every policy `π` induces a state-action frequency vector `x_π ∈ P`. -/
theorem stateActionFreq_mem_stateActionFreqSet (π : M.Policy) :
    M.stateActionFreq π ∈ M.stateActionFreqSet :=
  M.mem_stateActionFreqSet_iff.mpr ⟨M.stateActionFreq_nonneg π,
    M.stateActionFreq_sum_zero π, M.stateActionFreq_flow_succ π, M.stateActionFreq_term π⟩

/-! ### Reachability, Regular Policies, and Policy Equivalence -/

/-- State `s` is reachable at epoch `r` under `π` if `ℙ^π(S_r = s | S_0 = j) > 0` for some `j`. -/
def IsReachable (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates) : Prop :=
  ∃ j : Fin M.numStates, 0 < (M.stateDistGiven π j r s).toReal

/-- Definitional equality for `VMDP.IsReachable`. -/
theorem isReachable_def (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates) :
    M.IsReachable π r s = ∃ j : Fin M.numStates, 0 < (M.stateDistGiven π j r s).toReal := by rfl

/-- Characterization of `VMDP.IsReachable`. -/
@[simp] theorem isReachable_iff {π : M.Policy} {r : Fin (M.numDecisionEpochs + 1)}
    {s : Fin M.numStates} :
    M.IsReachable π r s ↔ ∃ j : Fin M.numStates, 0 < (M.stateDistGiven π j r s).toReal := by rfl

private lemma stateDistGiven_toReal_eq_zero_of_not_isReachable {π : M.Policy}
    {r : Fin (M.numDecisionEpochs + 1)} {s : Fin M.numStates}
    (h : ¬ M.IsReachable π r s) (j : Fin M.numStates) : (M.stateDistGiven π j r s).toReal = 0 :=
  le_antisymm (not_lt.mp fun hlt ↦ h ⟨j, hlt⟩) ENNReal.toReal_nonneg

/-- Every state `s` is reachable at epoch `0` (starting from `j = s`). -/
theorem isReachable_zero (π : M.Policy) (s : Fin M.numStates) : M.IsReachable π 0 s := ⟨s, by simp⟩

/-- A policy `π` is regular (`π ∈ Π_r`) if every unreachable `(t, s)` chooses `defaultAction s`. -/
def IsRegularPolicy (π : M.Policy) : Prop :=
  ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
    ¬ M.IsReachable π t.castSucc s → π t s = PMF.pure (M.defaultAction s)

/-- Definitional equality for `VMDP.IsRegularPolicy`. -/
theorem isRegularPolicy_def (π : M.Policy) :
    M.IsRegularPolicy π = ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ¬ M.IsReachable π t.castSucc s → π t s = PMF.pure (M.defaultAction s) := by rfl

/-- Characterization of `VMDP.IsRegularPolicy`. -/
@[simp] theorem isRegularPolicy_iff {π : M.Policy} :
    M.IsRegularPolicy π ↔ ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ¬ M.IsReachable π t.castSucc s → π t s = PMF.pure (M.defaultAction s) := by rfl

/-- Characterization of `IsRegularPolicy` via `actionProb π t s (defaultAction s) = 1`. -/
theorem isRegularPolicy_iff_actionProb {π : M.Policy} :
    M.IsRegularPolicy π ↔ ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ¬ M.IsReachable π t.castSucc s → M.actionProb π t s (M.defaultAction s) = 1 :=
  forall₃_congr fun t s _ ↦ by rw [M.actionProb_def, pmf_fin_eq_pure_iff_toReal]

/-- Regularization of `π`, resetting unreachable `(t, s)` decisions to `defaultAction s`. -/
noncomputable def regularize (π : M.Policy) : M.Policy := fun t s ↦ by
  classical
  exact if M.IsReachable π t.castSucc s then π t s else PMF.pure (M.defaultAction s)

/-- Definitional equality for `VMDP.regularize`. -/
theorem regularize_def (π : M.Policy) : M.regularize π = fun t s ↦ by
    classical
    exact if M.IsReachable π t.castSucc s then π t s else PMF.pure (M.defaultAction s) := by
  rfl

/-- `regularize π` agrees with `π` at reachable `(t, s)`. -/
theorem regularize_of_isReachable {π : M.Policy} {t : Fin M.numDecisionEpochs}
    {s : Fin M.numStates} (h : M.IsReachable π t.castSucc s) : M.regularize π t s = π t s := by
  rw [regularize_def]; dsimp only; split_ifs; rfl

/-- `regularize π` puts full mass on `defaultAction s` at unreachable `(t, s)`. -/
theorem regularize_of_not_isReachable {π : M.Policy} {t : Fin M.numDecisionEpochs}
    {s : Fin M.numStates} (h : ¬ M.IsReachable π t.castSucc s) :
    M.regularize π t s = PMF.pure (M.defaultAction s) := by
  rw [regularize_def]; dsimp only; split_ifs; rfl

/-- Regularization preserves all forward state distributions `stateDistGiven`. -/
theorem stateDistGiven_regularize (π : M.Policy) (j : Fin M.numStates)
    (r : Fin (M.numDecisionEpochs + 1)) :
    M.stateDistGiven (M.regularize π) j r = M.stateDistGiven π j r := by
  induction r using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih]; ext j'; simp only [PMF.bind_apply]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : M.IsReachable π t.castSucc s
    · rw [M.regularize_of_isReachable hs]
    · have h0 : M.stateDistGiven π j t.castSucc s = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp (M.stateDistGiven_toReal_eq_zero_of_not_isReachable hs j)
          |>.resolve_right (PMF.apply_ne_top _ _)
      simp [h0]

/-- Reachability is invariant under `regularize`. -/
theorem isReachable_regularize_iff {π : M.Policy} {r : Fin (M.numDecisionEpochs + 1)}
    {s : Fin M.numStates} : M.IsReachable (M.regularize π) r s ↔ M.IsReachable π r s := by
  simp only [isReachable_iff, M.stateDistGiven_regularize]

/-- `regularize π` is always a regular policy. -/
theorem isRegularPolicy_regularize (π : M.Policy) : M.IsRegularPolicy (M.regularize π) :=
  fun _ _ hnot ↦ M.regularize_of_not_isReachable (mt M.isReachable_regularize_iff.mpr hnot)

/-- Regular policies are fixed points of `regularize`. -/
theorem regularize_eq_self_of_isRegular {π : M.Policy} (hπ : M.IsRegularPolicy π) :
    M.regularize π = π := funext fun t ↦ funext fun s ↦ by
  by_cases hs : M.IsReachable π t.castSucc s
  · exact M.regularize_of_isReachable hs
  · rw [M.regularize_of_not_isReachable hs, (hπ t s hs).symm]

/-- `regularize` is idempotent. -/
theorem regularize_idem (π : M.Policy) : M.regularize (M.regularize π) = M.regularize π :=
  M.regularize_eq_self_of_isRegular (M.isRegularPolicy_regularize π)

/-- Regularization preserves the induced state-action frequency vector `stateActionFreq`. -/
theorem stateActionFreq_regularize (π : M.Policy) :
    M.stateActionFreq (M.regularize π) = M.stateActionFreq π := by
  funext idx; cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩; rw [M.stateActionFreq_inl, M.stateActionFreq_inl]
    simp_rw [M.stateDistGiven_regularize]; by_cases hs : M.IsReachable π t.castSucc s
    · rw [M.actionProb_def, M.actionProb_def, M.regularize_of_isReachable hs]
    · simp [M.stateDistGiven_toReal_eq_zero_of_not_isReachable hs]
  | inr s => simp_rw [M.stateActionFreq_inr, M.stateDistGiven_regularize]

/-- Regularization preserves `expectedRewardFrom` from every initial state `s`. -/
theorem expectedRewardFrom_regularize (π : M.Policy) (s : Fin M.numStates) :
    M.expectedRewardFrom (M.regularize π) s = M.expectedRewardFrom π s := by
  rw [M.expectedRewardFrom_eq_sum_state_action, M.expectedRewardFrom_eq_sum_state_action]
  simp_rw [M.stateDistGiven_regularize]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : M.IsReachable π t.castSucc j
  · exact Finset.sum_congr rfl fun a _ ↦ by
      rw [M.actionProb_def, M.actionProb_def, M.regularize_of_isReachable hj]
  · simp [M.stateDistGiven_toReal_eq_zero_of_not_isReachable hj s]

/-- Regularization preserves the overall expected total reward `policyValue`. -/
theorem policyValue_regularize (π : M.Policy) :
    M.policyValue (M.regularize π) = M.policyValue π := by
  simp_rw [M.policyValue_def, M.expectedRewardFrom_regularize]

/-- Policy equivalence relation `π₁ ~ π₂` defined by equality of regularizations. -/
def PolicyEquiv (π₁ π₂ : M.Policy) : Prop := M.regularize π₁ = M.regularize π₂

/-- Definitional equality for `VMDP.PolicyEquiv`. -/
theorem policyEquiv_def (π₁ π₂ : M.Policy) :
    M.PolicyEquiv π₁ π₂ = (M.regularize π₁ = M.regularize π₂) := by rfl

/-- Characterization of `VMDP.PolicyEquiv`. -/
@[simp] theorem policyEquiv_iff {π₁ π₂ : M.Policy} :
    M.PolicyEquiv π₁ π₂ ↔ M.regularize π₁ = M.regularize π₂ := by rfl

/-- `PolicyEquiv` is an equivalence relation on policies. -/
theorem equivalence_policyEquiv : Equivalence M.PolicyEquiv where
  refl _ := rfl; symm h := h.symm; trans h₁ h₂ := h₁.trans h₂

/-- Equivalent policies yield identical `expectedRewardFrom` for all initial states. -/
theorem expectedRewardFrom_eq_of_policyEquiv {π₁ π₂ : M.Policy} (h : M.PolicyEquiv π₁ π₂)
    (s : Fin M.numStates) : M.expectedRewardFrom π₁ s = M.expectedRewardFrom π₂ s := by
  rw [← M.expectedRewardFrom_regularize π₁ s, ← M.expectedRewardFrom_regularize π₂ s, h]

/-- Equivalent policies yield identical overall `policyValue`. -/
theorem policyValue_eq_of_policyEquiv {π₁ π₂ : M.Policy} (h : M.PolicyEquiv π₁ π₂) :
    M.policyValue π₁ = M.policyValue π₂ := by
  rw [← M.policyValue_regularize π₁, ← M.policyValue_regularize π₂, h]

/-- Pareto efficiency is invariant under policy regularization. -/
theorem isEfficientPolicy_regularize_iff (π : M.Policy) :
    M.IsEfficientPolicy (M.regularize π) ↔ M.IsEfficientPolicy π := by
  simp only [M.isEfficientPolicy_iff, M.policyValue_regularize]

/-- Setoid on policies induced by `PolicyEquiv` (`π₁ ~ π₂`). -/
def policySetoid : Setoid M.Policy where
  r π₁ π₂ := M.PolicyEquiv π₁ π₂
  iseqv := M.equivalence_policyEquiv

/-- Canonical bijection `Π/~ ≃ Π_r` between policy equivalence classes and regular policies. -/
noncomputable def quotientPolicyEquivRegularPolicy :
    Quotient M.policySetoid ≃ {π : M.Policy // M.IsRegularPolicy π} where
  toFun := Quotient.lift (s := M.policySetoid)
    (fun π ↦ ⟨M.regularize π, M.isRegularPolicy_regularize π⟩)
    (fun _ _ h ↦ Subtype.ext (M.policyEquiv_iff.mp h))
  invFun π := Quotient.mk M.policySetoid π.1
  left_inv q := Quotient.inductionOn (s := M.policySetoid) q fun π ↦
    Quotient.sound (s := M.policySetoid) (M.regularize_idem π)
  right_inv π := Subtype.ext (M.regularize_eq_self_of_isRegular π.2)

/-- Forward evaluation of `quotientPolicyEquivRegularPolicy` on a quotient class. -/
@[simp] theorem quotientPolicyEquivRegularPolicy_mk (π : M.Policy) :
    (M.quotientPolicyEquivRegularPolicy (Quotient.mk M.policySetoid π)).1 = M.regularize π := by
  rfl

/-- Inverse evaluation of `quotientPolicyEquivRegularPolicy` on a regular policy. -/
@[simp] theorem quotientPolicyEquivRegularPolicy_symm_apply
    (π : {π : M.Policy // M.IsRegularPolicy π}) :
    M.quotientPolicyEquivRegularPolicy.symm π = Quotient.mk M.policySetoid π.1 := by rfl

/-! ### Unreachable States and Regular vMDPs -/

/-- Some policy has an unreachable `(r, s)` iff at some `(s, t)` every `s'` has `a` with
`p_t(s | s', a) = 0`. -/
theorem exists_unreachable_iff :
    (∃ (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      ¬ M.IsReachable π r s) ↔
    (∃ (s : Fin M.numStates) (t : Fin M.numDecisionEpochs),
      ∀ s' : Fin M.numStates, ∃ a : Fin (M.numActions s'), M.transProbReal t s' a s = 0) := by
  constructor
  · rintro ⟨π₀, r₀, s₀, hnot⟩
    have hex : ∃ n : ℕ, ∃ (hn : n < M.numDecisionEpochs + 1) (π : M.Policy) (s : Fin M.numStates),
        ¬ M.IsReachable π ⟨n, hn⟩ s := ⟨r₀.val, r₀.isLt, π₀, s₀, hnot⟩
    classical
    let nMin := Nat.find hex
    obtain ⟨hnMin, π, s, hUnreach⟩ := Nat.find_spec hex
    have hn_ne0 : nMin ≠ 0 := fun h0 ↦
      ((by ext; exact h0 : (⟨nMin, hnMin⟩ : Fin _) = 0) ▸ hUnreach) (M.isReachable_zero π s)
    obtain ⟨tVal, htVal⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne0
    let t : Fin M.numDecisionEpochs := ⟨tVal, by omega⟩
    have hprev : ∀ s' : Fin M.numStates, M.IsReachable π t.castSucc s' := fun s' ↦ by
      by_contra hs'; exact Nat.find_min hex (by omega : tVal < nMin) ⟨by omega, π, s', hs'⟩
    rw [(by ext; simp [t, htVal] : (⟨nMin, hnMin⟩ : Fin (M.numDecisionEpochs + 1)) = t.succ)]
      at hUnreach
    refine ⟨s, t, fun s' ↦ ?_⟩; obtain ⟨j, hj⟩ := hprev s'
    have h0 := M.stateDistGiven_toReal_eq_zero_of_not_isReachable hUnreach j
    rw [M.stateDistGiven_succ_toReal] at h0
    have hnn : ∀ u b, 0 ≤ (M.stateDistGiven π j t.castSucc u).toReal * M.actionProb π t u b *
        M.transProbReal t u b s := fun u b ↦ mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (M.actionProb_nonneg π t u b))
      (M.transProbReal_nonneg t u b s)
    have hsum_s' := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn u b).mp h0 s' (Finset.mem_univ s')
    obtain ⟨a, ha⟩ := (sum_pos_iff_exists_pos (M.actionProb_nonneg π t s')).mp
      (by rw [M.sum_actionProb]; exact zero_lt_one)
    exact ⟨a, (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn s' b).mp hsum_s'
      a (Finset.mem_univ a))).resolve_left (mul_pos hj ha).ne'⟩
  · rintro ⟨s, t, hzero⟩
    classical
    choose aSel haSel using hzero
    let π : M.Policy := M.detPolicy fun u s' ↦ if u = t then aSel s' else M.defaultAction s'
    refine ⟨π, t.succ, s, fun ⟨j, hj⟩ ↦ ?_⟩
    have h0 : (M.stateDistGiven π j t.succ s).toReal = 0 := by
      rw [M.stateDistGiven_succ_toReal]
      refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [π, M.actionProb_detPolicy, ↓reduceIte]
      split_ifs with ha; · subst ha; simp [haSel s']
      · simp
    linarith

/-- A `VMDP` is regular if every policy can reach every state at every epoch. -/
def IsRegularVMDP : Prop :=
  ∀ (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates), M.IsReachable π r s

/-- Definitional equality for `VMDP.IsRegularVMDP`. -/
theorem isRegularVMDP_def : M.IsRegularVMDP =
    ∀ (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      M.IsReachable π r s := by rfl

/-- Characterization of `VMDP.IsRegularVMDP` via positive transitions at every epoch. -/
theorem isRegularVMDP_iff :
    M.IsRegularVMDP ↔
      ∀ (s : Fin M.numStates) (t : Fin M.numDecisionEpochs),
        ∃ s' : Fin M.numStates, ∀ a : Fin (M.numActions s'), 0 < M.transProbReal t s' a s := by
  have hneg := not_congr M.exists_unreachable_iff; push Not at hneg
  exact hneg.trans (forall₂_congr fun s t ↦ exists_congr fun s' ↦ forall_congr' fun a ↦
    ⟨fun hne ↦ lt_of_le_of_ne (M.transProbReal_nonneg t s' a s) hne.symm, ne_of_gt⟩)

/-- In a regular `VMDP`, every policy is regular (`Π = Π_r`). -/
theorem IsRegularVMDP.isRegularPolicy (hreg : M.IsRegularVMDP) (π : M.Policy) :
    M.IsRegularPolicy π := fun t s hnot ↦ absurd (hreg π t.castSucc s) hnot

/-- **Sharp converse for `Π = Π_r` (Section 3, line 647)**: when `k_s > 1` for every state `s`,
every policy is regular (`Π = Π_r`) if and only if every policy can reach every state at all
decision epochs `t = 1, ..., T - 1`. (Terminal-epoch unreachability at `t = T` is not detected
by `IsRegularPolicy`; adding terminal-epoch reachability yields `IsRegularVMDP`.) -/
theorem forall_isRegularPolicy_iff_isReachable_castSucc
    (hk : ∀ s : Fin M.numStates, 1 < M.numActions s) :
    (∀ π : M.Policy, M.IsRegularPolicy π) ↔
      ∀ (π : M.Policy) (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
        M.IsReachable π t.castSucc s := by
  refine ⟨fun hreg π t s ↦ ?_, fun hreach π t s hnot ↦ absurd (hreach π t s) hnot⟩
  by_contra hnot
  let a₁ : Fin (M.numActions s) := ⟨1, hk s⟩
  let π' : M.Policy := fun u j ↦
    if u = t then if hs : j = s then hs ▸ PMF.pure a₁ else π u j else π u j
  have hdist_le : ∀ r : Fin (M.numDecisionEpochs + 1), r ≤ t.castSucc →
      ∀ j : Fin M.numStates, M.stateDistGiven π' j r = M.stateDistGiven π j r := by
    intro r; induction r using Fin.induction with
    | zero => intro _ j; simp
    | succ u ih =>
      intro hle j
      have hu_ne : u ≠ t := fun h ↦ (not_le.mpr Fin.castSucc_lt_succ) (h ▸ hle)
      rw [M.stateDistGiven_succ, M.stateDistGiven_succ, ih (le_trans Fin.castSucc_lt_succ.le hle)]
      congr 1; funext s'; simp [π', hu_ne]
  have hunreach' : ¬ M.IsReachable π' t.castSucc s := by
    rw [M.isReachable_iff]
    simp_rw [hdist_le t.castSucc le_rfl]
    exact M.isReachable_iff.not.mp hnot
  have hdef := hreg π' t s hunreach'
  have hpure : (PMF.pure a₁ : PMF (Fin (M.numActions s))) = PMF.pure (M.defaultAction s) := by
    simpa [π'] using hdef
  have h1 := congrArg (fun μ : PMF (Fin (M.numActions s)) ↦ μ a₁) hpure
  have h10 : a₁ = M.defaultAction s := by
    by_contra hne
    simp [PMF.pure_apply, hne] at h1
  have hval := congrArg Fin.val h10
  simp [a₁, M.defaultAction_def] at hval

/-- Adding terminal-epoch reachability at `Fin.last M.numDecisionEpochs` to `Π = Π_r` (when
`k_s > 1` for all `s`) yields full regularity `IsRegularVMDP`. -/
theorem isRegularVMDP_of_forall_isRegularPolicy
    (hk : ∀ s : Fin M.numStates, 1 < M.numActions s)
    (hreg : ∀ π : M.Policy, M.IsRegularPolicy π)
    (hterm : ∀ (π : M.Policy) (s : Fin M.numStates),
      M.IsReachable π (Fin.last M.numDecisionEpochs) s) :
    M.IsRegularVMDP := by
  have hcast := (M.forall_isRegularPolicy_iff_isReachable_castSucc hk).mp hreg
  intro π r s
  induction r using Fin.lastCases with
  | last => exact hterm π s
  | cast t => exact hcast π t s

/-- Directed edge `(s', t) → (s, t+1)` in the vMDP transition dynamics digraph `G`. -/
def dynamicsArc (u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates) : Prop :=
  ∃ t : Fin M.numDecisionEpochs, u.1 = t.castSucc ∧ v.1 = t.succ ∧
    0 < ∑ a : Fin (M.numActions u.2), M.transProbReal t u.2 a v.2

/-- Definitional equality for `VMDP.dynamicsArc`. -/
theorem dynamicsArc_def (u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates) :
    M.dynamicsArc u v = (∃ t : Fin M.numDecisionEpochs, u.1 = t.castSucc ∧ v.1 = t.succ ∧
      0 < ∑ a : Fin (M.numActions u.2), M.transProbReal t u.2 a v.2) := by rfl

/-- Directed edge `(s', t) → (s, t+1)` in the policy-induced subgraph `G_π`. -/
def policyArc (π : M.Policy) (u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates) : Prop :=
  ∃ t : Fin M.numDecisionEpochs, u.1 = t.castSucc ∧ v.1 = t.succ ∧
    0 < ∑ a : Fin (M.numActions u.2), M.transProbReal t u.2 a v.2 * M.actionProb π t u.2 a

/-- Definitional equality for `VMDP.policyArc`. -/
theorem policyArc_def (π : M.Policy) (u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates) :
    M.policyArc π u v = (∃ t : Fin M.numDecisionEpochs, u.1 = t.castSucc ∧ v.1 = t.succ ∧
      0 < ∑ a : Fin (M.numActions u.2),
        M.transProbReal t u.2 a v.2 * M.actionProb π t u.2 a) := by rfl

/-- Every arc of `G_π` belongs to the dynamics digraph `G`. -/
theorem policyArc_imp_dynamicsArc {π : M.Policy}
    {u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates} (h : M.policyArc π u v) :
    M.dynamicsArc u v := by
  obtain ⟨t, hu, hv, hpos⟩ := h
  refine ⟨t, hu, hv, (sum_pos_iff_exists_pos (fun a ↦ M.transProbReal_nonneg t u.2 a v.2)).mpr ?_⟩
  obtain ⟨a, ha⟩ := (sum_pos_iff_exists_pos fun a ↦
    mul_nonneg (M.transProbReal_nonneg t u.2 a v.2) (M.actionProb_nonneg π t u.2 a)).mp hpos
  exact ⟨a, (mul_pos_iff.mp ha).elim And.left fun ⟨h1, _⟩ ↦ by
    linarith [M.transProbReal_nonneg t u.2 a v.2]⟩

/-- Digraph characterization of reachability: `s` is reachable at epoch `r` under `π` iff a
directed path in `G_π` joins some `(0, j)` to `(r, s)`. -/
theorem isReachable_iff_exists_path_policyArc (π : M.Policy) (r : Fin (M.numDecisionEpochs + 1))
    (s : Fin M.numStates) :
    M.IsReachable π r s ↔
      ∃ j : Fin M.numStates, Relation.ReflTransGen (M.policyArc π) (0, j) (r, s) := by
  induction r using Fin.induction generalizing s with
  | zero => exact ⟨fun _ ↦ ⟨s, Relation.ReflTransGen.refl⟩, fun _ ↦ M.isReachable_zero π s⟩
  | succ t ih =>
    refine ⟨?_, fun ⟨j₀, hpath⟩ ↦ ?_⟩
    · rintro ⟨j, hj⟩; rw [M.stateDistGiven_succ_toReal] at hj
      obtain ⟨s', hs'⟩ := (sum_pos_iff_exists_pos fun s' ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (M.actionProb_nonneg π t s' a))
          (M.transProbReal_nonneg t s' a s)).mp hj
      rw [M.sum_stateDist_actionProb_transProb] at hs'
      have ⟨hdist, harc⟩ : 0 < (M.stateDistGiven π j t.castSucc s').toReal ∧
          0 < ∑ a : Fin (M.numActions s'), M.transProbReal t s' a s * M.actionProb π t s' a :=
        (mul_pos_iff.mp hs').elim id fun ⟨h1, _⟩ ↦ by
          linarith [ENNReal.toReal_nonneg (a := M.stateDistGiven π j t.castSucc s')]
      obtain ⟨j₀, hj₀⟩ := (ih s').mp ⟨j, hdist⟩; exact ⟨j₀, hj₀.tail ⟨t, rfl, rfl, harc⟩⟩
    · rcases Relation.ReflTransGen.cases_tail hpath with hrefl | ⟨u, huPath, ⟨t', hu1, hv1, harc⟩⟩
      · exact absurd (congrArg Prod.fst hrefl) (Fin.succ_ne_zero t)
      · have ht_eq : t' = t := Fin.succ_injective _ hv1.symm; rw [ht_eq] at hu1 harc
        rw [(Prod.ext hu1 rfl : u = (t.castSucc, u.2))] at huPath
        obtain ⟨j, hj⟩ := (ih u.2).mpr ⟨j₀, huPath⟩; refine ⟨j, ?_⟩
        rw [M.stateDistGiven_succ_toReal]
        refine Finset.sum_pos' (fun s' _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
          (mul_nonneg ENNReal.toReal_nonneg (M.actionProb_nonneg π t s' a))
          (M.transProbReal_nonneg t s' a s)) ⟨u.2, Finset.mem_univ u.2, ?_⟩
        rw [M.sum_stateDist_actionProb_transProb]; exact mul_pos hj harc

/-- Uniformly mixing policy assigning probability `1 / k_s > 0` to every available action. -/
noncomputable def uniformPolicy : M.Policy :=
  fun _ s ↦ PMF.ofFintype (fun _ ↦ ((M.numActions s : ℝ≥0∞)⁻¹)) <| by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (M.numActions_pos s).ne')
      (ENNReal.natCast_ne_top _)

/-- Every action has strictly positive probability under `uniformPolicy`. -/
theorem actionProb_uniformPolicy_pos (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) : 0 < M.actionProb M.uniformPolicy t s a := by
  rw [M.actionProb_pos_iff]; simp [uniformPolicy, ENNReal.natCast_ne_top]

/-- `policyArc uniformPolicy` coincides with the full dynamics digraph `dynamicsArc`. -/
theorem policyArc_uniformPolicy_iff {u v : Fin (M.numDecisionEpochs + 1) × Fin M.numStates} :
    M.policyArc M.uniformPolicy u v ↔ M.dynamicsArc u v := by
  refine ⟨M.policyArc_imp_dynamicsArc, fun ⟨t, hu, hv, hpos⟩ ↦ ⟨t, hu, hv, ?_⟩⟩
  obtain ⟨a, ha⟩ := (sum_pos_iff_exists_pos (fun b ↦ M.transProbReal_nonneg t u.2 b v.2)).mp hpos
  exact Finset.sum_pos' (fun b _ ↦ mul_nonneg (M.transProbReal_nonneg t u.2 b v.2)
    (M.actionProb_nonneg M.uniformPolicy t u.2 b))
    ⟨a, Finset.mem_univ a, mul_pos ha (M.actionProb_uniformPolicy_pos t u.2 a)⟩

/-- Every policy has an unreachable `(r, s)` iff some `(s, t)` has `p_{t-1}(s | s', a') = 0` for
all `s', a'`. -/
theorem forall_exists_unreachable_iff :
    (∀ π : M.Policy, ∃ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      ¬ M.IsReachable π r s) ↔
    (∃ (s : Fin M.numStates) (t : Fin M.numDecisionEpochs),
      ∀ (s' : Fin M.numStates) (a' : Fin (M.numActions s')), M.transProbReal t s' a' s = 0) := by
  constructor
  · intro hall; by_contra hnone; push Not at hnone
    have harc : ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
        ∃ s' : Fin M.numStates, M.dynamicsArc (t.castSucc, s') (t.succ, s) := fun t s ↦ by
      obtain ⟨s', a', hne⟩ := hnone s t
      exact ⟨s', t, rfl, rfl, Finset.sum_pos' (fun b _ ↦ M.transProbReal_nonneg t s' b s)
        ⟨a', Finset.mem_univ a', lt_of_le_of_ne (M.transProbReal_nonneg t s' a' s) hne.symm⟩⟩
    have hpath : ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
        ∃ j : Fin M.numStates, Relation.ReflTransGen M.dynamicsArc (0, j) (r, s) :=
      Fin.induction (fun s ↦ ⟨s, Relation.ReflTransGen.refl⟩) fun t ih s ↦ by
        obtain ⟨s', hs'⟩ := harc t s; obtain ⟨j, hj⟩ := ih s'; exact ⟨j, hj.tail hs'⟩
    obtain ⟨r, s, hunreach⟩ := hall M.uniformPolicy; obtain ⟨j, hj⟩ := hpath r s
    exact hunreach ((M.isReachable_iff_exists_path_policyArc M.uniformPolicy r s).mpr
      ⟨j, reflTransGen_mono (fun _ _ h ↦ M.policyArc_uniformPolicy_iff.mpr h) hj⟩)
  · rintro ⟨s, t, hzero⟩ π; refine ⟨t.succ, s, fun ⟨j, hj⟩ ↦ ?_⟩
    rw [M.stateDistGiven_succ_toReal] at hj; simp [hzero] at hj

/-- Every policy has an unreachable `(r, s)` iff some `(r, s)` is unreachable by every policy. -/
theorem forall_exists_unreachable_iff_exists_forall :
    (∀ π : M.Policy, ∃ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      ¬ M.IsReachable π r s) ↔
    (∃ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      ∀ π : M.Policy, ¬ M.IsReachable π r s) := by
  refine ⟨fun hall ↦ ?_, fun ⟨r, s, hall⟩ π ↦ ⟨r, s, hall π⟩⟩
  obtain ⟨s, t, hzero⟩ := M.forall_exists_unreachable_iff.mp hall
  refine ⟨t.succ, s, fun π ⟨j, hj⟩ ↦ ?_⟩
  rw [M.stateDistGiven_succ_toReal] at hj; simp [hzero] at hj

/-- **Sharp repair for Section 3 (line 636–637)**: whenever not every policy has an unreachable
pair, the uniformly mixing policy `uniformPolicy` reaches every `(r, s)` (so `∀ r s, ∃ π,
IsReachable π r s`). In contrast, the stronger claim `∀ r, ∃ s, ∀ π, IsReachable π r s` printed
at lines 636–637 is false (witnessed below). -/
theorem isReachable_uniformPolicy_of_exists_forall_isReachable
    (hex : ∃ π : M.Policy, ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      M.IsReachable π r s) :
    ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      M.IsReachable M.uniformPolicy r s := by
  have hnot_all : ¬ ∀ π : M.Policy, ∃ r s, ¬ M.IsReachable π r s := by
    push Not; exact hex
  have hnone := (not_congr M.forall_exists_unreachable_iff).mp hnot_all
  push Not at hnone
  have harc : ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ∃ s' : Fin M.numStates, M.dynamicsArc (t.castSucc, s') (t.succ, s) := fun t s ↦ by
    obtain ⟨s', a', hne⟩ := hnone s t
    exact ⟨s', t, rfl, rfl, Finset.sum_pos' (fun b _ ↦ M.transProbReal_nonneg t s' b s)
      ⟨a', Finset.mem_univ a', lt_of_le_of_ne (M.transProbReal_nonneg t s' a' s) hne.symm⟩⟩
  have hpath : ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      ∃ j : Fin M.numStates, Relation.ReflTransGen M.dynamicsArc (0, j) (r, s) :=
    Fin.induction (fun s ↦ ⟨s, Relation.ReflTransGen.refl⟩) fun t ih s ↦ by
      obtain ⟨s', hs'⟩ := harc t s; obtain ⟨j, hj⟩ := ih s'; exact ⟨j, hj.tail hs'⟩
  intro r s
  obtain ⟨j, hj⟩ := hpath r s
  exact (M.isReachable_iff_exists_path_policyArc M.uniformPolicy r s).mpr
    ⟨j, reflTransGen_mono (fun _ _ h ↦ M.policyArc_uniformPolicy_iff.mpr h) hj⟩

/-- Under the negation of Lemma 3.5(i'), every `(r, s)` is reachable by at least one policy. -/
theorem forall_exists_isReachable_of_exists_forall_isReachable
    (hex : ∃ π : M.Policy, ∀ (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates),
      M.IsReachable π r s)
    (r : Fin (M.numDecisionEpochs + 1)) (s : Fin M.numStates) :
    ∃ π : M.Policy, M.IsReachable π r s :=
  ⟨M.uniformPolicy, M.isReachable_uniformPolicy_of_exists_forall_isReachable hex r s⟩

/-! ### Frequency Characterization of Reachability and Regular Policy Bijection -/

/-- State `s` is reachable at epoch `t` under `π` iff `∑ a, x_{π, t}(s, a) > 0`. -/
theorem isReachable_castSucc_iff_sum_pos (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) :
    M.IsReachable π t.castSucc s ↔
      0 < ∑ a : Fin (M.numActions s), M.stateActionFreq π (.inl (t, ⟨s, a⟩)) := by
  rw [M.sum_stateActionFreq_inl, M.isReachable_iff]
  exact (M.sum_initDist_mul_pos_iff (fun _ ↦ ENNReal.toReal_nonneg)).symm

/-- State `s` is reachable at terminal epoch `T` under `π` iff `x_{π, T}(s) > 0`. -/
theorem isReachable_last_iff_pos (π : M.Policy) (s : Fin M.numStates) :
    M.IsReachable π (Fin.last M.numDecisionEpochs) s ↔ 0 < M.stateActionFreq π (.inr s) := by
  rw [M.stateActionFreq_inr, M.isReachable_iff]
  exact (M.sum_initDist_mul_pos_iff (fun _ ↦ ENNReal.toReal_nonneg)).symm

/-- At reachable `(t, s)`, `q(a | s, π_t) = x_{π, t}(s, a) / ∑ a', x_{π, t}(s, a')`. -/
theorem actionProb_eq_div_sum_stateActionFreq {π : M.Policy} {t : Fin M.numDecisionEpochs}
    {s : Fin M.numStates} (hreach : M.IsReachable π t.castSucc s) (a : Fin (M.numActions s)) :
    M.actionProb π t s a =
      M.stateActionFreq π (.inl (t, ⟨s, a⟩)) /
        ∑ a' : Fin (M.numActions s), M.stateActionFreq π (.inl (t, ⟨s, a'⟩)) := by
  have hpos := (M.isReachable_castSucc_iff_sum_pos π t s).mp hreach
  rw [M.sum_stateActionFreq_inl] at hpos; rw [M.stateActionFreq_inl, M.sum_stateActionFreq_inl]
  exact (mul_div_cancel_left₀ (M.actionProb π t s a) hpos.ne').symm

/-- Two regular policies coincide iff their state-action frequencies agree. -/
theorem regularPolicy_eq_iff_stateActionFreq_eq {π π' : M.Policy} (hπ : M.IsRegularPolicy π)
    (hπ' : M.IsRegularPolicy π') : π = π' ↔ M.stateActionFreq π = M.stateActionFreq π' := by
  refine ⟨fun h ↦ h ▸ rfl, fun hfreq ↦ funext fun t ↦ funext fun s ↦ ?_⟩
  have hreach : M.IsReachable π t.castSucc s ↔ M.IsReachable π' t.castSucc s := by
    rw [M.isReachable_castSucc_iff_sum_pos, M.isReachable_castSucc_iff_sum_pos, hfreq]
  by_cases hs : M.IsReachable π t.castSucc s
  · ext a
    have hreal : M.actionProb π t s a = M.actionProb π' t s a := by
      rw [M.actionProb_eq_div_sum_stateActionFreq hs a,
        M.actionProb_eq_div_sum_stateActionFreq (hreach.mp hs) a, hfreq]
    rw [M.actionProb_def, M.actionProb_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal
  · rw [hπ t s hs, hπ' t s (mt hreach.mpr hs)]

/-- Two policies are equivalent (`PolicyEquiv`) iff their state-action frequency vectors agree. -/
theorem policyEquiv_iff_stateActionFreq_eq {π π' : M.Policy} :
    M.PolicyEquiv π π' ↔ M.stateActionFreq π = M.stateActionFreq π' := by
  rw [M.policyEquiv_iff, M.regularPolicy_eq_iff_stateActionFreq_eq
    (M.isRegularPolicy_regularize π) (M.isRegularPolicy_regularize π'),
    M.stateActionFreq_regularize, M.stateActionFreq_regularize]

private noncomputable def policyOfNonneg (x : M.VarIdx → ℝ) (hnn : ∀ idx, 0 ≤ x idx) : M.Policy :=
  fun t s ↦ by
    classical
    exact if h : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩))
      then PMF.ofFintype
        (fun a ↦ ENNReal.ofReal (x (.inl (t, ⟨s, a⟩)) /
          ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)))) <| by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hnn _) h.le),
          ← Finset.sum_div, div_self h.ne', ENNReal.ofReal_one]
      else PMF.pure (M.defaultAction s)

private lemma actionProb_policyOfNonneg_of_pos {x : M.VarIdx → ℝ} (hnn : ∀ idx, 0 ≤ x idx)
    {t : Fin M.numDecisionEpochs} {s : Fin M.numStates}
    (hpos : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)))
    (a : Fin (M.numActions s)) :
    M.actionProb (M.policyOfNonneg x hnn) t s a =
      x (.inl (t, ⟨s, a⟩)) / ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) := by
  rw [M.actionProb_def, policyOfNonneg]; split_ifs
  rw [PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (div_nonneg (hnn _) hpos.le)

private lemma policyOfNonneg_apply_of_zero {x : M.VarIdx → ℝ} (hnn : ∀ idx, 0 ≤ x idx)
    {t : Fin M.numDecisionEpochs} {s : Fin M.numStates}
    (hzero : ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) = 0) :
    M.policyOfNonneg x hnn t s = PMF.pure (M.defaultAction s) := by
  rw [policyOfNonneg]; split_ifs with h'; · exact absurd hzero h'.ne'
  · rfl

private lemma freq_realization_of_flow {x : M.VarIdx → ℝ} (hnn : ∀ idx, 0 ≤ x idx)
    (hflow : ∀ (t : Fin M.numDecisionEpochs) (ht : t.val + 1 < M.numDecisionEpochs)
      (j : Fin M.numStates),
      ∑ a : Fin (M.numActions j), x (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩)) = M.flowStep x t j)
    (hterm : ∀ j : Fin M.numStates,
      x (.inr j) = M.flowStep x ⟨M.numDecisionEpochs - 1,
        Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩ j)
    (y : M.VarIdx → ℝ) (ynn : ∀ idx, 0 ≤ y idx)
    (hy_inl : ∀ t s a, y (.inl (t, ⟨s, a⟩)) =
      (∑ a' : Fin (M.numActions s), y (.inl (t, ⟨s, a'⟩))) *
        M.actionProb (M.policyOfNonneg x hnn) t s a)
    (hy_zero : ∀ j : Fin M.numStates,
      ∑ a : Fin (M.numActions j), y (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) =
        ∑ a : Fin (M.numActions j), x (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)))
    (hy_flow : ∀ (t : Fin M.numDecisionEpochs) (ht : t.val + 1 < M.numDecisionEpochs)
      (j : Fin M.numStates),
      ∑ a : Fin (M.numActions j), y (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩)) = M.flowStep y t j)
    (hy_term : ∀ j : Fin M.numStates,
      y (.inr j) = M.flowStep y ⟨M.numDecisionEpochs - 1,
        Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩ j) : y = x := by
  have hpoint : ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      (∑ a', y (.inl (t, ⟨s, a'⟩)) = ∑ a', x (.inl (t, ⟨s, a'⟩))) →
      ∀ a, y (.inl (t, ⟨s, a⟩)) = x (.inl (t, ⟨s, a⟩)) := fun t s hsum a ↦ by
    by_cases hpos : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩))
    · rw [hy_inl, hsum, M.actionProb_policyOfNonneg_of_pos hnn hpos a]
      exact mul_div_cancel₀ _ hpos.ne'
    · have h0x := le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun _ _ ↦ hnn _)
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ynn _).mp (hsum.trans h0x) a
        (Finset.mem_univ a),
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn _).mp h0x a (Finset.mem_univ a)]
  have hcoord : ∀ (k : ℕ) (hk : k < M.numDecisionEpochs) (s : Fin M.numStates)
      (a : Fin (M.numActions s)), y (.inl (⟨k, hk⟩, ⟨s, a⟩)) = x (.inl (⟨k, hk⟩, ⟨s, a⟩)) := by
    intro k; induction k with
    | zero => intro hk s a; exact hpoint ⟨0, hk⟩ s (hy_zero s) a
    | succ k ih =>
      intro hk s a; have hk' : k < M.numDecisionEpochs := Nat.lt_of_succ_lt hk
      refine hpoint ⟨k + 1, hk⟩ s ?_ a; rw [hy_flow ⟨k, hk'⟩ hk s, hflow ⟨k, hk'⟩ hk s]
      exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ by rw [ih hk' s' a']
  funext idx; cases idx with
  | inl p => rcases p with ⟨⟨k, hk⟩, ⟨s, a⟩⟩; exact hcoord k hk s a
  | inr j =>
    rw [hy_term j, hterm j]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hcoord _ _ s a]

/-- Explicit closed-form return policy `π^x` constructed from `x ∈ P`. -/
noncomputable def policyOfFreq (x : M.VarIdx → ℝ) (hx : x ∈ M.stateActionFreqSet) : M.Policy :=
  M.policyOfNonneg x (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg

/-- Action probability of `policyOfFreq x hx` when `∑ a', x_t(s, a') > 0`. -/
theorem actionProb_policyOfFreq_of_pos {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet)
    {t : Fin M.numDecisionEpochs} {s : Fin M.numStates}
    (hpos : 0 < ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)))
    (a : Fin (M.numActions s)) :
    M.actionProb (M.policyOfFreq x hx) t s a =
      x (.inl (t, ⟨s, a⟩)) / ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) :=
  M.actionProb_policyOfNonneg_of_pos
    (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg hpos a

/-- Action probability of `policyOfFreq x hx` when `∑ a', x_t(s, a') = 0`. -/
theorem actionProb_policyOfFreq_of_zero {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet)
    {t : Fin M.numDecisionEpochs} {s : Fin M.numStates}
    (hzero : ∑ a' : Fin (M.numActions s), x (.inl (t, ⟨s, a'⟩)) = 0)
    (a : Fin (M.numActions s)) :
    M.actionProb (M.policyOfFreq x hx) t s a = if a = M.defaultAction s then 1 else 0 := by
  have hnn := (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg
  rw [M.actionProb_def]; change ((M.policyOfNonneg x hnn t s) a).toReal = _
  rw [M.policyOfNonneg_apply_of_zero hnn hzero, PMF.pure_apply]; split_ifs <;> simp

/-- `policyOfFreq x hx` realizes the state-action frequency vector `x`. -/
theorem stateActionFreq_policyOfFreq (x : M.VarIdx → ℝ) (hx : x ∈ M.stateActionFreqSet) :
    M.stateActionFreq (M.policyOfFreq x hx) = x := by
  obtain ⟨hnn, h0, hflow, hterm⟩ := M.mem_stateActionFreqSet_iff.mp hx
  refine M.freq_realization_of_flow hnn hflow hterm (M.stateActionFreq (M.policyOfFreq x hx))
    (M.stateActionFreq_nonneg _)
    (fun t s a ↦ by rw [M.stateActionFreq_inl, M.sum_stateActionFreq_inl]; rfl)
    (fun j ↦ by rw [M.stateActionFreq_sum_zero, h0 j])
    (M.stateActionFreq_flow_succ _) (M.stateActionFreq_term _)

/-- `policyOfFreq x hx` is always a regular policy. -/
theorem isRegularPolicy_policyOfFreq (x : M.VarIdx → ℝ) (hx : x ∈ M.stateActionFreqSet) :
    M.IsRegularPolicy (M.policyOfFreq x hx) := by
  intro t s hnot
  rw [M.isReachable_castSucc_iff_sum_pos, M.stateActionFreq_policyOfFreq x hx] at hnot
  have hnn := (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg
  exact M.policyOfNonneg_apply_of_zero hnn
    (le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun _ _ ↦ hnn _))

/-- Every `x ∈ P` is realized by a unique regular policy `π ∈ Π_r`. -/
theorem existsUnique_regularPolicy_of_mem_stateActionFreqSet (x : M.VarIdx → ℝ)
    (hx : x ∈ M.stateActionFreqSet) :
    ∃! π : M.Policy, M.IsRegularPolicy π ∧ M.stateActionFreq π = x :=
  ⟨M.policyOfFreq x hx, ⟨M.isRegularPolicy_policyOfFreq x hx, M.stateActionFreq_policyOfFreq x hx⟩,
    fun _ ⟨hreg, hfreq⟩ ↦ (M.regularPolicy_eq_iff_stateActionFreq_eq hreg
      (M.isRegularPolicy_policyOfFreq x hx)).mpr
      (hfreq.trans (M.stateActionFreq_policyOfFreq x hx).symm)⟩

/-- Left inverse identity `π^{x_π} = π` for regular policies `π ∈ Π_r`. -/
theorem policyOfFreq_stateActionFreq {π : M.Policy} (hπ : M.IsRegularPolicy π) :
    M.policyOfFreq (M.stateActionFreq π) (M.stateActionFreq_mem_stateActionFreqSet π) = π :=
  (M.regularPolicy_eq_iff_stateActionFreq_eq
    (M.isRegularPolicy_policyOfFreq _ _) hπ).mpr (M.stateActionFreq_policyOfFreq _ _)

/-- Canonical bijection `Π_r ≃ P` between regular policies and state-action frequencies. -/
noncomputable def regularPolicyEquivFreq :
    {π : M.Policy // M.IsRegularPolicy π} ≃ M.stateActionFreqSet where
  toFun π := ⟨M.stateActionFreq π.1, M.stateActionFreq_mem_stateActionFreqSet π.1⟩
  invFun x := ⟨M.policyOfFreq x.1 x.2, M.isRegularPolicy_policyOfFreq x.1 x.2⟩
  left_inv π := Subtype.ext (M.policyOfFreq_stateActionFreq π.2)
  right_inv x := Subtype.ext (M.stateActionFreq_policyOfFreq x.1 x.2)

/-- Forward evaluation of `regularPolicyEquivFreq`. -/
@[simp] theorem regularPolicyEquivFreq_apply (π : {π : M.Policy // M.IsRegularPolicy π}) :
    (M.regularPolicyEquivFreq π).1 = M.stateActionFreq π.1 := by rfl

/-- Inverse evaluation of `regularPolicyEquivFreq`. -/
@[simp] theorem regularPolicyEquivFreq_symm_apply (x : M.stateActionFreqSet) :
    (M.regularPolicyEquivFreq.symm x).1 = M.policyOfFreq x.1 x.2 := by rfl

/-- A policy `π` is equivalent to the return-formula policy `policyOfFreq x hx` iff
`stateActionFreq π = x`. -/
theorem policyEquiv_policyOfFreq_iff {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet)
    (π : M.Policy) :
    M.PolicyEquiv π (M.policyOfFreq x hx) ↔ M.stateActionFreq π = x := by
  rw [M.policyEquiv_iff_stateActionFreq_eq, M.stateActionFreq_policyOfFreq x hx]

/-! ### Main Equivalence Theorem and Full Row Rank -/

/-- Value-set equality `V' = V` between the vectorized LP and the vMDP. -/
theorem lpValueSet_eq_valueSet : M.lpValueSet = M.valueSet := by
  ext v; simp only [M.mem_lpValueSet_iff, M.mem_valueSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨M.policyOfFreq x hx, by
      rw [M.policyValue_eq_rewardMatrix_mulVec, M.stateActionFreq_policyOfFreq x hx]⟩
  · rintro ⟨π, rfl⟩
    exact ⟨M.stateActionFreq π, M.stateActionFreq_mem_stateActionFreqSet π,
      (M.policyValue_eq_rewardMatrix_mulVec π).symm⟩

/-- Policy `π` is Pareto efficient for `(vMDP)` iff `x_π` is efficient for `(vLP)`. -/
theorem isEfficientPolicy_iff_isEfficientLP (π : M.Policy) :
    M.IsEfficientPolicy π ↔ M.IsEfficientLP (M.stateActionFreq π) := by
  simp only [M.isEfficientPolicy_iff, M.isEfficientLP_iff, M.policyValue_eq_rewardMatrix_mulVec]
  refine ⟨fun h ↦ ⟨M.stateActionFreq_mem_stateActionFreqSet π, fun y hy hle ↦ ?_⟩,
    fun ⟨_, h⟩ π' hle ↦ h (M.stateActionFreq π') (M.stateActionFreq_mem_stateActionFreqSet π') hle⟩
  have hpi := h (M.policyOfFreq y hy); rw [M.stateActionFreq_policyOfFreq y hy] at hpi
  exact hpi hle

/-- Efficiency equivalence transferred through the inverse map `policyOfFreq`. -/
theorem isEfficientPolicy_policyOfFreq_iff {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet) :
    M.IsEfficientPolicy (M.policyOfFreq x hx) ↔ M.IsEfficientLP x := by
  rw [M.isEfficientPolicy_iff_isEfficientLP, M.stateActionFreq_policyOfFreq x hx]

/-- Scalar specialization (`k = 1`): `π` is efficient iff `policyValue π 0` maximizes over `Π`. -/
theorem scalar_isEfficientPolicy_iff_isMaxOn_value (hk : M.numObjectives = 1) (π : M.Policy) :
    M.IsEfficientPolicy π ↔
      IsMaxOn (fun π' ↦ M.policyValue π' ⟨0, hk ▸ Nat.zero_lt_one⟩) Set.univ π := by
  have hsub : Subsingleton (Fin M.numObjectives) := hk ▸ inferInstance
  rw [M.isEfficientPolicy_def, isEfficientSol_iff_multiobjective_isEfficient_neg,
    Multiobjective.isEfficient_iff_mem_and_isMinOn_of_subsingleton ⟨0, hk ▸ Nat.zero_lt_one⟩]
  simp [isMaxOn_iff, isMinOn_iff]

/-- Scalar specialization (`k = 1`): `π` is optimal iff `x_π` maximizes `(C *ᵥ x) 0` over `P`. -/
theorem scalar_isEfficientPolicy_iff_isMaxOn (hk : M.numObjectives = 1) (π : M.Policy) :
    M.IsEfficientPolicy π ↔
      IsMaxOn (fun x ↦ (M.rewardMatrix *ᵥ x) ⟨0, hk ▸ Nat.zero_lt_one⟩)
        M.stateActionFreqSet (M.stateActionFreq π) := by
  have hsub : Subsingleton (Fin M.numObjectives) := hk ▸ inferInstance
  rw [M.isEfficientPolicy_iff_isEfficientLP, M.isEfficientLP_def,
    isEfficientSol_iff_multiobjective_isEfficient_neg,
    Multiobjective.isEfficient_iff_mem_and_isMinOn_of_subsingleton ⟨0, hk ▸ Nat.zero_lt_one⟩]
  simp [isMaxOn_iff, isMinOn_iff, M.stateActionFreq_mem_stateActionFreqSet π]

/-- Dimension inequality `m = T · S < (T - 1) · K + S = n`. -/
theorem card_rowIdx_lt_card_varIdx : Fintype.card M.RowIdx < Fintype.card M.VarIdx := by
  rw [M.card_rowIdx, M.card_varIdx, M.horizon_def, add_mul, one_mul]
  have hSK : M.numStates < M.totalActions := by
    obtain ⟨s₀, hs₀⟩ := M.exists_two_le_numActions; rw [M.totalActions_def]
    calc M.numStates = ∑ _s : Fin M.numStates, 1 := by simp
      _ < ∑ s : Fin M.numStates, M.numActions s :=
        Finset.sum_lt_sum (fun s _ ↦ M.numActions_pos s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hSK M.numDecisionEpochs_pos) M.numStates

/-- The linear map `x ↦ A *ᵥ x` is surjective onto `ℝ^{RowIdx}`. -/
theorem surjective_constraintMatrix_mulVecLin :
    Function.Surjective M.constraintMatrix.mulVecLin := by
  intro y
  let v : Fin (M.numDecisionEpochs + 1) → Fin M.numStates → ℝ :=
    Fin.induction (fun j ↦ y (0, j)) fun t prev j ↦
      y (t.succ, j) +
        ∑ s : Fin M.numStates, M.transProbReal t s (M.defaultAction s) j * prev s
  let x : M.VarIdx → ℝ := fun
    | .inl (t, ⟨s, a⟩) => if a = M.defaultAction s then v t.castSucc s else 0
    | .inr j => v (Fin.last M.numDecisionEpochs) j
  have hsum_x : ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ∑ a : Fin (M.numActions s), x (.inl (t, ⟨s, a⟩)) = v t.castSucc s := fun t s ↦ by
    rw [Finset.sum_eq_single (M.defaultAction s) (fun a _ ha ↦ by simp [x, ha]) (by simp)]
    simp [x]
  have hsum_trans : ∀ (t : Fin M.numDecisionEpochs) (j : Fin M.numStates),
      M.flowStep x t j =
        ∑ s : Fin M.numStates, M.transProbReal t s (M.defaultAction s) j * v t.castSucc s :=
    fun t j ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.sum_eq_single (M.defaultAction s) (fun a _ ha ↦ by simp [x, ha]) (by simp)]
      simp [x]
  refine ⟨x, funext fun ⟨r, j⟩ ↦ Fin.cases ?_ (fun t ↦ ?_) r⟩
  · change (M.constraintMatrix *ᵥ x) (0, j) = y (0, j); rw [M.constraintMatrix_mulVec_zero, hsum_x]
    have h0 : (⟨0, M.numDecisionEpochs_pos⟩ : Fin M.numDecisionEpochs).castSucc = 0 := rfl
    simp [h0, v]
  · change (M.constraintMatrix *ᵥ x) (t.succ, j) = y (t.succ, j)
    by_cases ht : t.val + 1 < M.numDecisionEpochs
    · rw [M.constraintMatrix_mulVec_succ_of_lt x t ht j, hsum_x]
      change _ - M.flowStep x t j = _; rw [hsum_trans]
      rw [(by ext; simp : (⟨t.val + 1, ht⟩ : Fin M.numDecisionEpochs).castSucc = t.succ)]
      simp only [v, Fin.induction_succ]; ring
    · have hlast : t.succ = Fin.last M.numDecisionEpochs := by
        ext; simp only [Fin.val_succ, Fin.val_last]; omega
      rw [hlast, M.constraintMatrix_mulVec_last]
      change x (.inr j) - M.flowStep x _ j = y (Fin.last M.numDecisionEpochs, j)
      rw [hsum_trans]; simp only [x, ← M.lastEpoch_succ, v, Fin.induction_succ]; ring

/-- Full row rank of the LP constraint matrix: `rank(A) = Fintype.card RowIdx`. -/
theorem rank_constraintMatrix : M.constraintMatrix.rank = Fintype.card M.RowIdx :=
  Matrix.mulVec_surjective_iff_rank_eq_card.mp M.surjective_constraintMatrix_mulVecLin

/-! ### Single-Initial-State Variant -/

/-- Right-hand side vector `e_{(0, s₀)}` for the single-initial-state LP starting at `s₀`. -/
def singleStateRhs (s₀ : Fin M.numStates) : M.RowIdx → ℝ := fun r ↦ if r = (0, s₀) then 1 else 0

/-- Definitional equality for `VMDP.singleStateRhs`. -/
theorem singleStateRhs_def (s₀ : Fin M.numStates) :
    M.singleStateRhs s₀ = fun r ↦ if r = (0, s₀) then 1 else 0 := by rfl

/-- Evaluation of `singleStateRhs s₀` at epoch `0`. -/
@[simp] theorem singleStateRhs_zero (s₀ j : Fin M.numStates) :
    M.singleStateRhs s₀ (0, j) = if j = s₀ then 1 else 0 := by simp [singleStateRhs]

/-- Evaluation of `singleStateRhs s₀` at any epoch `t.succ`. -/
@[simp] theorem singleStateRhs_succ (s₀ : Fin M.numStates) (t : Fin M.numDecisionEpochs)
    (j : Fin M.numStates) : M.singleStateRhs s₀ (t.succ, j) = 0 := by simp [singleStateRhs]

/-- Feasible frequency polyhedron for the single-initial-state problem starting at `s₀`. -/
def singleStateFreqSet (s₀ : Fin M.numStates) : Set (M.VarIdx → ℝ) :=
  {x | LinearProgramming.IsPrimalFeasible M.constraintMatrix (M.singleStateRhs s₀) x}

/-- Definitional equality for `VMDP.singleStateFreqSet`. -/
theorem singleStateFreqSet_def (s₀ : Fin M.numStates) : M.singleStateFreqSet s₀ =
    {x | LinearProgramming.IsPrimalFeasible M.constraintMatrix (M.singleStateRhs s₀) x} := by rfl

/-- Membership in `singleStateFreqSet` via `LinearProgramming.IsPrimalFeasible`. -/
@[simp] theorem mem_singleStateFreqSet_iff_isPrimalFeasible {s₀ : Fin M.numStates}
    {x : M.VarIdx → ℝ} : x ∈ M.singleStateFreqSet s₀ ↔
      LinearProgramming.IsPrimalFeasible M.constraintMatrix (M.singleStateRhs s₀) x := by rfl

/-- Componentwise characterization of `singleStateFreqSet s₀`. -/
theorem mem_singleStateFreqSet_iff {s₀ : Fin M.numStates} {x : M.VarIdx → ℝ} :
    x ∈ M.singleStateFreqSet s₀ ↔
      (∀ idx, 0 ≤ x idx) ∧
      (∀ j : Fin M.numStates,
        ∑ a : Fin (M.numActions j), x (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) =
          if j = s₀ then 1 else 0) ∧
      (∀ (t : Fin M.numDecisionEpochs) (ht : t.val + 1 < M.numDecisionEpochs)
          (j : Fin M.numStates),
        ∑ a : Fin (M.numActions j), x (.inl (⟨t.val + 1, ht⟩, ⟨j, a⟩)) =
          ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
            M.transProbReal t s a j * x (.inl (t, ⟨s, a⟩))) ∧
      (∀ j : Fin M.numStates,
        x (.inr j) = ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          M.transProbReal ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
            s a j * x (.inl (⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩,
              ⟨s, a⟩))) := by
  rw [mem_singleStateFreqSet_iff_isPrimalFeasible, LinearProgramming.isPrimalFeasible_iff]
  constructor
  · rintro ⟨hAx, hnn⟩; refine ⟨hnn, fun j ↦ ?_, fun t ht j ↦ ?_, fun j ↦ ?_⟩
    · have h := congrFun hAx (0, j)
      rwa [M.constraintMatrix_mulVec_zero, M.singleStateRhs_zero] at h
    · have h := congrFun hAx (t.succ, j)
      rw [M.constraintMatrix_mulVec_succ_of_lt x t ht j, M.singleStateRhs_succ] at h
      exact sub_eq_zero.mp h
    · have h := congrFun hAx (Fin.last M.numDecisionEpochs, j)
      rw [M.constraintMatrix_mulVec_last x j, ← M.lastEpoch_succ, M.singleStateRhs_succ] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hnn, ha, hb, hc⟩
    refine ⟨funext fun ⟨r, j⟩ ↦ Fin.cases ?_ (fun t ↦ ?_) r, hnn⟩
    · rw [M.constraintMatrix_mulVec_zero, M.singleStateRhs_zero]; exact ha j
    · by_cases ht : t.val + 1 < M.numDecisionEpochs
      · rw [M.constraintMatrix_mulVec_succ_of_lt x t ht j, M.singleStateRhs_succ, sub_eq_zero]
        exact hb t ht j
      · have hlast : t.succ = Fin.last M.numDecisionEpochs := by
          ext; simp only [Fin.val_succ, Fin.val_last]; omega
        rw [hlast, M.constraintMatrix_mulVec_last x j, ← hlast, M.singleStateRhs_succ, sub_eq_zero]
        exact hc j

/-- Single-initial-state frequency vector `x_{π}` starting deterministically from `s₀`. -/
noncomputable def singleStateFreq (s₀ : Fin M.numStates) (π : M.Policy) : M.VarIdx → ℝ := fun
  | .inl (t, ⟨j, a⟩) =>
    (M.trajMeasureGiven π s₀
      {τ | (⟨τ.state t.castSucc, τ.action t⟩ :
        (u : Fin M.numStates) × Fin (M.numActions u)) = ⟨j, a⟩}).toReal
  | .inr j => (M.trajMeasureGiven π s₀ {τ | τ.state (Fin.last M.numDecisionEpochs) = j}).toReal

/-- Non-terminal component of `singleStateFreq s₀ π`. -/
theorem singleStateFreq_inl (s₀ : Fin M.numStates) (π : M.Policy) (t : Fin M.numDecisionEpochs)
    (j : Fin M.numStates) (a : Fin (M.numActions j)) :
    M.singleStateFreq s₀ π (.inl (t, ⟨j, a⟩)) =
      (M.stateDistGiven π s₀ t.castSucc j).toReal * M.actionProb π t j a := by
  simp only [singleStateFreq, M.trajMeasureGiven_state_action, ENNReal.toReal_mul, M.actionProb_def]

/-- Terminal component of `singleStateFreq s₀ π`. -/
theorem singleStateFreq_inr (s₀ : Fin M.numStates) (π : M.Policy) (j : Fin M.numStates) :
    M.singleStateFreq s₀ π (.inr j) =
      (M.stateDistGiven π s₀ (Fin.last M.numDecisionEpochs) j).toReal := by
  simp only [singleStateFreq, M.trajMeasureGiven_state]

/-- Nonnegativity of `singleStateFreq s₀ π`. -/
theorem singleStateFreq_nonneg (s₀ : Fin M.numStates) (π : M.Policy) (idx : M.VarIdx) :
    0 ≤ M.singleStateFreq s₀ π idx := by
  cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨j, a⟩⟩; rw [M.singleStateFreq_inl]
    exact mul_nonneg ENNReal.toReal_nonneg (M.actionProb_nonneg π t j a)
  | inr j => rw [M.singleStateFreq_inr]; exact ENNReal.toReal_nonneg

/-- Sum of `singleStateFreq s₀ π (.inl (t, ⟨j, a⟩))` over `a` is `(stateDistGiven π s₀ t j)`. -/
theorem sum_singleStateFreq_inl (s₀ : Fin M.numStates) (π : M.Policy)
    (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    ∑ a : Fin (M.numActions j), M.singleStateFreq s₀ π (.inl (t, ⟨j, a⟩)) =
      (M.stateDistGiven π s₀ t.castSucc j).toReal := by
  simp_rw [M.singleStateFreq_inl, ← Finset.mul_sum, M.sum_actionProb, mul_one]

/-- Single-initial-state objective identity `v^π(s₀) = C *ᵥ (singleStateFreq s₀ π)`. -/
theorem singleState_expectedRewardFrom_eq_mulVec (s₀ : Fin M.numStates) (π : M.Policy) :
    M.expectedRewardFrom π s₀ = M.rewardMatrix *ᵥ M.singleStateFreq s₀ π := by
  rw [M.expectedRewardFrom_eq_sum_state_action, M.rewardMatrix_mulVec]
  simp_rw [M.singleStateFreq_inl, M.singleStateFreq_inr]

private lemma singleState_flow_aux (s₀ : Fin M.numStates) (π : M.Policy)
    (t : Fin M.numDecisionEpochs) (j : Fin M.numStates) :
    M.flowStep (M.singleStateFreq s₀ π) t j = (M.stateDistGiven π s₀ t.succ j).toReal := by
  rw [M.stateDistGiven_succ_toReal]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [M.singleStateFreq_inl]; ring

private lemma sum_singleStateFreq_zero (s₀ : Fin M.numStates) (π : M.Policy) (j : Fin M.numStates) :
    ∑ a : Fin (M.numActions j),
      M.singleStateFreq s₀ π (.inl (⟨0, M.numDecisionEpochs_pos⟩, ⟨j, a⟩)) =
      if j = s₀ then 1 else 0 := by
  rw [M.sum_singleStateFreq_inl]
  have h0 : (⟨0, M.numDecisionEpochs_pos⟩ : Fin M.numDecisionEpochs).castSucc = 0 := rfl
  rw [h0, M.stateDistGiven_zero]; by_cases hj : j = s₀ <;> simp [hj]

/-- `singleStateFreq s₀ π` is feasible in `singleStateFreqSet s₀`. -/
theorem singleStateFreq_mem_singleStateFreqSet (s₀ : Fin M.numStates) (π : M.Policy) :
    M.singleStateFreq s₀ π ∈ M.singleStateFreqSet s₀ :=
  M.mem_singleStateFreqSet_iff.mpr
    ⟨M.singleStateFreq_nonneg s₀ π, M.sum_singleStateFreq_zero s₀ π,
      fun t ht j ↦ by
        change _ = M.flowStep (M.singleStateFreq s₀ π) t j
        rw [M.singleState_flow_aux, M.sum_singleStateFreq_inl]; rfl,
      fun j ↦ by
        change _ = M.flowStep (M.singleStateFreq s₀ π) _ j
        rw [M.singleState_flow_aux, M.singleStateFreq_inr, M.lastEpoch_succ]⟩

/-- Every feasible frequency vector in `singleStateFreqSet s₀` is realized by a policy `π`. -/
theorem singleState_exists_policy_of_mem (s₀ : Fin M.numStates) :
    ∀ x ∈ M.singleStateFreqSet s₀, ∃ π : M.Policy, M.singleStateFreq s₀ π = x := by
  intro x hx; obtain ⟨hnn, h0, hflow, hterm⟩ := M.mem_singleStateFreqSet_iff.mp hx
  let π := M.policyOfNonneg x hnn
  refine ⟨π, M.freq_realization_of_flow hnn hflow hterm (M.singleStateFreq s₀ π)
    (M.singleStateFreq_nonneg s₀ π)
    (fun t s a ↦ by rw [M.singleStateFreq_inl, M.sum_singleStateFreq_inl])
    (fun j ↦ by rw [M.sum_singleStateFreq_zero, h0 j])
    (fun t ht j ↦ by rw [M.singleState_flow_aux, M.sum_singleStateFreq_inl]; rfl)
    (fun j ↦ by rw [M.singleState_flow_aux, M.singleStateFreq_inr, M.lastEpoch_succ])⟩

/-- Equality of value sets for the single-initial-state problem. -/
theorem singleState_lpValueSet_eq_valueSet (s₀ : Fin M.numStates) :
    (M.rewardMatrix *ᵥ ·) '' M.singleStateFreqSet s₀ =
      Set.range (fun π ↦ M.expectedRewardFrom π s₀) := by
  ext v; simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨π, hπ⟩ := M.singleState_exists_policy_of_mem s₀ x hx
    exact ⟨π, by rw [M.singleState_expectedRewardFrom_eq_mulVec, hπ]⟩
  · rintro ⟨π, rfl⟩
    exact ⟨M.singleStateFreq s₀ π, M.singleStateFreq_mem_singleStateFreqSet s₀ π,
      (M.singleState_expectedRewardFrom_eq_mulVec s₀ π).symm⟩

/-- Efficiency equivalence for the single-initial-state problem. -/
theorem singleState_isEfficient_iff (s₀ : Fin M.numStates) (π : M.Policy) :
    IsEfficientSol Set.univ (fun π' ↦ M.expectedRewardFrom π' s₀) π ↔
      IsEfficientSol (M.singleStateFreqSet s₀) (M.rewardMatrix *ᵥ ·)
        (M.singleStateFreq s₀ π) := by
  simp only [isEfficientSol_iff, M.singleState_expectedRewardFrom_eq_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨M.singleStateFreq_mem_singleStateFreqSet s₀ π, fun y hy hle ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨trivial, fun π' _ hle ↦
      h (M.singleStateFreq s₀ π') (M.singleStateFreq_mem_singleStateFreqSet s₀ π') hle⟩⟩
  obtain ⟨π', rfl⟩ := M.singleState_exists_policy_of_mem s₀ y hy
  exact h π' trivial hle

end VMDP

end Papers.arxiv_2502_13697
