module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Zhang, Paul Mingzheng Tang, Hoong Chuin
   Lau, "A Nurse Staffing and Scheduling Problem with Bounded Flexibility and Demand
   Uncertainty", arXiv:2505.22124, https://arxiv.org/abs/2505.22124v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22124.StochasticModel
public import PaperLib.Probability.MarkovChain.GenerativeFlowNetwork
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generative Flow Networks and Generative Nurse Scheduling (Section 4.2 & Appendix K)

This module formalizes Section 4.2 (`Section-solution method-GFN`, `Section-flow networks`,
`Section-training objective`, `Section-Generative nurse scheduling approach`) and Appendix K
(`app-proof-prop-2`) of Si Zhang, Paul Mingzheng Tang, and Hoong Chuin Lau, *A Nurse Staffing
and Scheduling Problem with Bounded Flexibility and Demand Uncertainty* (`arXiv:2505.22124v2`).

## Main definitions and results
1. **GFN flow conservation & Theorem 2 / Proposition 2 (`proposition-bybengio`)**:
   `GfnFlowCondition`, `gfnPolicy`, `gfn_visitProb_eq_nodeFlow_div_sourceFlow`,
   `gfn_nodeFlow_source_eq_sum_reward`, `gfn_visitProb_eq_reward_div_sum`,
   `gfn_sum_visitProb_eq_one`, and `gfn_policy_sum_eq_one`, reusing
   `ProbabilityTheory.DAGFlowNetwork` from
   `PaperLib.Probability.MarkovChain.GenerativeFlowNetwork`.
2. **Trajectory balance (`eq-gfn-3`–`eq-gfn-7`) & Case-1 repair of `eq-gfn-6`**:
   `rawBrokenTrajLoss` (the literal unlogged formula printed in `eq-gfn-6`),
   `eq_gfn_6_counterexample` (exhibiting a consistent trajectory-balanced GFN where
   `rawBrokenTrajLoss` depends on the trajectory and yields strictly positive variance loss),
   `repairedLogTrajLoss`, `gfnTrainingObj`, `eq_gfn_6_repaired`, and
   `gfnTrainingObj_repaired_eq_zero_iff`.
3. **Generative Nurse Scheduling (GNS) sequential DAG & proxy reward (`model-proxy`)**:
   `PartialRoster`, `GNSAction`, `gnsScheduleDAG` (with rank acyclicity and feasibility masking),
   `gnsScheduleDAG_nonbijective`, `gnsReward`, `gnsExpectedDemandCost`, `gnsExpectedReward`,
   `gnsReward_strictAnti_cost`, `gns_sampling_prefers_lower_cost`,
   `gns_terminalProb_prefers_lower_cost`, and `gns_temperature_visitProb_ratio_mono`.
4. **Non-degenerate concrete GNS witness**:
   2-nurse, 1-day, 2-shift GNS DAG backed by `DeterministicInstance` and `model2Obj`,
   verifying flow consistency, non-bijective trajectories, reward-proportional visitation,
   trajectory balance, lower-cost preference, and temperature monotonicity.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2505_22124

open ProbabilityTheory Finset
open scoped BigOperators

/-! ### 1. GFN Flow Conservation & Theorem 2 / Proposition 2 (`proposition-bybengio`) -/

section FlowNetworks

variable {S : Type*} {A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- GFlowNet flow conservation condition (`eq-gfn-inout1`, Section 4.2.1): non-negative edge
flows and sink rewards, vanishing interior rewards, and inflow equal to total outgoing node flow
at every non-source state. -/
def GfnFlowCondition (G : DAGFlowNetwork S A) (edgeFlow : S → A → ℝ) (reward : S → ℝ) : Prop :=
  IsFlowConsistent G edgeFlow reward

/-- Unfolding lemma for `GfnFlowCondition`. -/
theorem gfnFlowCondition_def (G : DAGFlowNetwork S A) (edgeFlow : S → A → ℝ) (reward : S → ℝ) :
    GfnFlowCondition G edgeFlow reward = IsFlowConsistent G edgeFlow reward :=
  rfl

/-- Characterization of `GfnFlowCondition`. -/
@[simp]
theorem gfnFlowCondition_iff {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ} {reward : S → ℝ} :
    GfnFlowCondition G edgeFlow reward ↔ IsFlowConsistent G edgeFlow reward :=
  Iff.rfl

/-- Flow-induced forward sampling policy `π(a | s) = F(s, a) / F(s)` (`eq-proposition-begio1`). -/
noncomputable def gfnPolicy (G : DAGFlowNetwork S A) (edgeFlow : S → A → ℝ) (reward : S → ℝ)
    (s : S) (a : A) : ℝ :=
  forwardPolicy G edgeFlow reward s a

/-- Unfolding lemma for `gfnPolicy`. -/
theorem gfnPolicy_def (G : DAGFlowNetwork S A) (edgeFlow : S → A → ℝ) (reward : S → ℝ) :
    gfnPolicy G edgeFlow reward = forwardPolicy G edgeFlow reward :=
  rfl

/-- Evaluation formula for `gfnPolicy`. -/
@[simp]
theorem gfnPolicy_apply (G : DAGFlowNetwork S A) (edgeFlow : S → A → ℝ) (reward : S → ℝ)
    (s : S) (a : A) :
    gfnPolicy G edgeFlow reward s a = edgeFlow s a / nodeFlow G edgeFlow reward s :=
  rfl

/-- At every non-sink state with strictly positive node flow, `gfnPolicy` sums to `1` over
valid outgoing actions. -/
theorem gfn_policy_sum_eq_one {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ} {reward : S → ℝ}
    (h : GfnFlowCondition G edgeFlow reward) {s : S} (hs : s ∉ G.sinks)
    (hpos : 0 < nodeFlow G edgeFlow reward s) :
    ∑ a ∈ G.validActions s, gfnPolicy G edgeFlow reward s a = 1 :=
  sum_forwardPolicy_eq_one (gfnFlowCondition_iff.mp h) hs hpos

/-- Total flow leaving the source node equals the sum of terminal rewards (`eq-appendixA-4`). -/
theorem gfn_nodeFlow_source_eq_sum_reward {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} (h : GfnFlowCondition G edgeFlow reward) :
    nodeFlow G edgeFlow reward G.source = ∑ x ∈ G.sinks, reward x :=
  nodeFlow_source_eq_sum_reward (gfnFlowCondition_iff.mp h)

/-- State visitation probability equals normalized node flow `F(s) / F(s_0)` (`eq-appendixA-3`,
Appendix K). -/
theorem gfn_visitProb_eq_nodeFlow_div_sourceFlow {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} (h : GfnFlowCondition G edgeFlow reward)
    (hpos : 0 < nodeFlow G edgeFlow reward G.source) (s : S) :
    visitProb G edgeFlow reward s =
      nodeFlow G edgeFlow reward s / nodeFlow G edgeFlow reward G.source :=
  visitProb_eq_nodeFlow_div_sourceFlow (gfnFlowCondition_iff.mp h) hpos s

/-- **Theorem 2 / Proposition 2 (`proposition-bybengio`, `eq-proposition-begio2`)**: under flow
conservation and strictly positive total reward, the visitation probability of each sink `x` is
proportional to its reward `R(x)`. -/
theorem gfn_visitProb_eq_reward_div_sum {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} (h : GfnFlowCondition G edgeFlow reward)
    (hpos : 0 < ∑ x' ∈ G.sinks, reward x') {x : S} (hx : x ∈ G.sinks) :
    visitProb G edgeFlow reward x = reward x / ∑ x' ∈ G.sinks, reward x' :=
  visitProb_sink_eq_reward_div_sum (gfnFlowCondition_iff.mp h) hpos hx

/-- Terminal visitation probabilities over all sink states sum to `1` (Appendix K). -/
theorem gfn_sum_visitProb_eq_one {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} (h : GfnFlowCondition G edgeFlow reward)
    (hpos : 0 < ∑ x' ∈ G.sinks, reward x') :
    ∑ x ∈ G.sinks, visitProb G edgeFlow reward x = 1 :=
  sum_visitProb_sinks_eq_one (gfnFlowCondition_iff.mp h) hpos

end FlowNetworks

/-! ### 2. Trajectory Balance & Case-1 Counterexample + Repair for `eq-gfn-6` -/

section TrajectoryBalanceAndRepair

variable {S : Type*} {A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- Forward trajectory probability `P_F(τ)` factorizes as the product of transition
probabilities along `τ` (`eq-gfn-3`). -/
theorem gfn_trajForwardProb_eq_pathProd (G : DAGFlowNetwork S A) (P_F : S → A → ℝ)
    (τ : CompleteTrajectory G) :
    trajForwardProb G P_F τ = pathProd G P_F G.source τ.actions :=
  trajForwardProb_apply G P_F τ

/-- Backward trajectory probability `P_B(τ | τ.sink)` factorizes as the product of backward
transition probabilities along `τ` (`eq-gfn-4`). -/
theorem gfn_trajBackwardProb_eq_pathProd (G : DAGFlowNetwork S A) (P_B : S → A → ℝ)
    (τ : CompleteTrajectory G) :
    trajBackwardProb G P_B τ = pathProd G P_B G.source τ.actions :=
  trajBackwardProb_apply G P_B τ

/-- Flow conservation induces forward and backward policies satisfying Trajectory Balance
(`eq-gfn-5`) with partition function `Z = F(s_0)`. -/
theorem gfn_trajBalance_of_flowCondition {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} (h : GfnFlowCondition G edgeFlow reward) :
    SatisfiesTrajectoryBalance G reward (nodeFlow G edgeFlow reward G.source)
      (forwardPolicy G edgeFlow reward) (backwardPolicy G edgeFlow reward) :=
  satisfiesTrajectoryBalance_of_isFlowConsistent (gfnFlowCondition_iff.mp h)

/-- Under Trajectory Balance (`eq-gfn-5`) with `0 < Z` and normalized `P_F`, `P_B`, the terminal
sampling distribution is proportional to `reward`. -/
theorem gfn_terminalProb_eq_reward_div_sum_of_trajBalance {G : DAGFlowNetwork S A}
    {reward : S → ℝ} {Z : ℝ} {P_F P_B : S → A → ℝ} (hZ : 0 < Z)
    (hPF_norm : ∑ τ : CompleteTrajectory G, trajForwardProb G P_F τ = 1)
    (hPB_norm : ∀ x ∈ G.sinks,
      (∑ τ : CompleteTrajectory G, if τ.sink = x then trajBackwardProb G P_B τ else 0) = 1)
    (hTB : SatisfiesTrajectoryBalance G reward Z P_F P_B) {x : S} (hx : x ∈ G.sinks) :
    terminalProb G P_F x = reward x / ∑ x' ∈ G.sinks, reward x' :=
  terminalProb_eq_reward_div_sum_of_trajBalance hZ hPF_norm hPB_norm hTB hx

/-- Sum of raw (unlogged) edge weights along an action list starting from state `s`. -/
def pathSum (G : DAGFlowNetwork S A) (w : S → A → ℝ) : S → List A → ℝ
  | _, [] => 0
  | s, a :: as => w s a + pathSum G w (G.step s a) as

/-- Evaluation of `pathSum` on the empty action list. -/
@[simp]
theorem pathSum_nil (G : DAGFlowNetwork S A) (w : S → A → ℝ) (s : S) :
    pathSum G w s [] = 0 :=
  rfl

/-- Evaluation of `pathSum` on a non-empty action list. -/
@[simp]
theorem pathSum_cons (G : DAGFlowNetwork S A) (w : S → A → ℝ) (s : S) (a : A) (as : List A) :
    pathSum G w s (a :: as) = w s a + pathSum G w (G.step s a) as :=
  rfl

/-- Literal trajectory residual printed in Equation `eq-gfn-6` (`04_sol_approach.tex:179-183`),
which omits `Real.log` on `P_B` and `P_F`: `log R(τ.sink) + ∑ P_B - ∑ P_F`. -/
noncomputable def rawBrokenTrajLoss (G : DAGFlowNetwork S A) (reward : S → ℝ)
    (P_F P_B : S → A → ℝ) (τ : CompleteTrajectory G) : ℝ :=
  Real.log (reward τ.sink) + pathSum G P_B G.source τ.actions -
    pathSum G P_F G.source τ.actions

/-- Unfolding lemma for `rawBrokenTrajLoss`. -/
theorem rawBrokenTrajLoss_def (G : DAGFlowNetwork S A) (reward : S → ℝ) (P_F P_B : S → A → ℝ) :
    rawBrokenTrajLoss G reward P_F P_B = fun τ =>
      Real.log (reward τ.sink) + pathSum G P_B G.source τ.actions -
        pathSum G P_F G.source τ.actions :=
  rfl

/-- Evaluation formula for `rawBrokenTrajLoss`. -/
@[simp]
theorem rawBrokenTrajLoss_apply (G : DAGFlowNetwork S A) (reward : S → ℝ) (P_F P_B : S → A → ℝ)
    (τ : CompleteTrajectory G) :
    rawBrokenTrajLoss G reward P_F P_B τ =
      Real.log (reward τ.sink) + pathSum G P_B G.source τ.actions -
        pathSum G P_F G.source τ.actions :=
  rfl

/-- Repaired logarithmic trajectory residual (`logTrajBalanceResidual`) restoring `Real.log` on
both `P_B` and `P_F`: `log R(τ.sink) + ∑ log P_B - ∑ log P_F`. -/
noncomputable def repairedLogTrajLoss (G : DAGFlowNetwork S A) (reward : S → ℝ)
    (P_F P_B : S → A → ℝ) (τ : CompleteTrajectory G) : ℝ :=
  logTrajBalanceResidual G reward P_F P_B τ

/-- Unfolding lemma for `repairedLogTrajLoss`. -/
theorem repairedLogTrajLoss_def (G : DAGFlowNetwork S A) (reward : S → ℝ) (P_F P_B : S → A → ℝ) :
    repairedLogTrajLoss G reward P_F P_B = logTrajBalanceResidual G reward P_F P_B :=
  rfl

/-- Evaluation formula for `repairedLogTrajLoss`. -/
@[simp]
theorem repairedLogTrajLoss_apply (G : DAGFlowNetwork S A) (reward : S → ℝ) (P_F P_B : S → A → ℝ)
    (τ : CompleteTrajectory G) :
    repairedLogTrajLoss G reward P_F P_B τ =
      Real.log (reward τ.sink) + sumLogBackward G P_B τ - sumLogForward G P_F τ :=
  rfl

/-- Trajectory balance variance training objective (`eq-gfn-7`):
`∑ τ, w τ * (L τ - ∑ τ', w τ' * L τ') ^ 2`. -/
def gfnTrainingObj {ι : Type*} [Fintype ι] (w : ι → ℝ) (L : ι → ℝ) : ℝ :=
  trajBalanceVarLoss w L

/-- Unfolding lemma for `gfnTrainingObj`. -/
theorem gfnTrainingObj_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    gfnTrainingObj w = trajBalanceVarLoss w :=
  rfl

/-- Evaluation formula for `gfnTrainingObj`. -/
@[simp]
theorem gfnTrainingObj_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (L : ι → ℝ) :
    gfnTrainingObj w L = ∑ τ : ι, w τ * (L τ - ∑ τ' : ι, w τ' * L τ') ^ 2 :=
  rfl

/-- Under Trajectory Balance and strict positivity, `repairedLogTrajLoss` equals `Real.log Z` on
every complete trajectory, and `gfnTrainingObj` vanishes identically. -/
theorem eq_gfn_6_repaired {G : DAGFlowNetwork S A} {reward : S → ℝ} {Z : ℝ} {P_F P_B : S → A → ℝ}
    (hZ : 0 < Z) (hR : ∀ x ∈ G.sinks, 0 < reward x)
    (hPF : ∀ s, ∀ a ∈ G.validActions s, 0 < P_F s a)
    (hPB : ∀ s, ∀ a ∈ G.validActions s, 0 < P_B s a)
    (hTB : SatisfiesTrajectoryBalance G reward Z P_F P_B) :
    (∀ τ : CompleteTrajectory G, repairedLogTrajLoss G reward P_F P_B τ = Real.log Z) ∧
      ∀ {w : CompleteTrajectory G → ℝ}, (∀ τ, 0 ≤ w τ) → (∑ τ, w τ = 1) →
        gfnTrainingObj w (repairedLogTrajLoss G reward P_F P_B) = 0 := by
  have hconst : ∀ τ : CompleteTrajectory G,
      repairedLogTrajLoss G reward P_F P_B τ = Real.log Z :=
    fun τ => logTrajBalanceResidual_eq_log_of_trajBalance hZ hR hPF hPB hTB τ
  refine ⟨hconst, fun {w} _ hw_sum => ?_⟩
  rw [gfnTrainingObj_apply]
  have hmean : ∑ τ' : CompleteTrajectory G, w τ' * repairedLogTrajLoss G reward P_F P_B τ' =
      Real.log Z := by
    calc
      ∑ τ' : CompleteTrajectory G, w τ' * repairedLogTrajLoss G reward P_F P_B τ'
          = ∑ τ' : CompleteTrajectory G, w τ' * Real.log Z :=
            Finset.sum_congr rfl fun τ' _ => by rw [hconst τ']
      _ = (∑ τ' : CompleteTrajectory G, w τ') * Real.log Z := by rw [← Finset.sum_mul]
      _ = Real.log Z := by rw [hw_sum, one_mul]
  rw [hmean]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [hconst τ, sub_self, zero_pow two_ne_zero, mul_zero]

/-- For strictly positive probability weights `w`, the variance training objective on
`repairedLogTrajLoss` vanishes if and only if Trajectory Balance holds for some `Z > 0`. -/
theorem gfnTrainingObj_repaired_eq_zero_iff {G : DAGFlowNetwork S A} {reward : S → ℝ}
    {P_F P_B : S → A → ℝ} (hR : ∀ x ∈ G.sinks, 0 < reward x)
    (hPF : ∀ s, ∀ a ∈ G.validActions s, 0 < P_F s a)
    (hPB : ∀ s, ∀ a ∈ G.validActions s, 0 < P_B s a)
    {w : CompleteTrajectory G → ℝ} (hw_pos : ∀ τ, 0 < w τ) (hw_sum : ∑ τ, w τ = 1) :
    gfnTrainingObj w (repairedLogTrajLoss G reward P_F P_B) = 0 ↔
      ∃ Z : ℝ, 0 < Z ∧ SatisfiesTrajectoryBalance G reward Z P_F P_B := by
  rw [gfnTrainingObj_def, repairedLogTrajLoss_def]
  constructor
  · intro hzero
    refine ⟨Real.exp (∑ τ, w τ * logTrajBalanceResidual G reward P_F P_B τ), Real.exp_pos _, ?_⟩
    exact (trajBalanceVarLoss_logResidual_eq_zero_iff hR hPF hPB hw_pos hw_sum).1 hzero
  · rintro ⟨Z, hZ, hTB⟩
    exact (eq_gfn_6_repaired hZ hR hPF hPB hTB).2 (fun τ => le_of_lt (hw_pos τ)) hw_sum

private theorem diamond_nodeFlow_0 :
    nodeFlow diamondDAGFlowNetwork diamondEdgeFlow diamondReward 0 = 4 := by
  rw [nodeFlow_apply]
  have h0 : diamondDAGFlowNetwork.validActions 0 = {0, 1, 2} := rfl
  have hr : diamondReward 0 = 0 := rfl
  rw [h0, hr, zero_add, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hf0 : diamondEdgeFlow 0 0 = 2 := rfl
  have hf1 : diamondEdgeFlow 0 1 = 1 := rfl
  have hf2 : diamondEdgeFlow 0 2 = 1 := rfl
  rw [hf0, hf1, hf2]; norm_num

private theorem diamond_nodeFlow_1 :
    nodeFlow diamondDAGFlowNetwork diamondEdgeFlow diamondReward 1 = 2 := by
  rw [nodeFlow_apply]
  have h1 : diamondDAGFlowNetwork.validActions 1 = {0} := rfl
  have hr : diamondReward 1 = 0 := rfl
  have hf : diamondEdgeFlow 1 0 = 2 := rfl
  rw [h1, hr, zero_add, Finset.sum_singleton, hf]

private theorem diamond_nodeFlow_2 :
    nodeFlow diamondDAGFlowNetwork diamondEdgeFlow diamondReward 2 = 1 := by
  rw [nodeFlow_apply]
  have h2 : diamondDAGFlowNetwork.validActions 2 = {0} := rfl
  have hr : diamondReward 2 = 0 := rfl
  have hf : diamondEdgeFlow 2 0 = 1 := rfl
  rw [h2, hr, zero_add, Finset.sum_singleton, hf]

private theorem diamond_nodeFlow_3 :
    nodeFlow diamondDAGFlowNetwork diamondEdgeFlow diamondReward 3 = 3 := by
  rw [nodeFlow_sink _ _ _ (by decide : (3 : Fin 5) ∈ diamondDAGFlowNetwork.sinks)]; rfl

private theorem diamond_nodeFlow_4 :
    nodeFlow diamondDAGFlowNetwork diamondEdgeFlow diamondReward 4 = 1 := by
  rw [nodeFlow_sink _ _ _ (by decide : (4 : Fin 5) ∈ diamondDAGFlowNetwork.sinks)]; rfl

/-- **Case-1 Discrepancy 2 counterexample (`04_sol_approach.tex:179-183`, `eq-gfn-6`)**:
on the consistent, trajectory-balanced diamond GFN (`Z = 4 > 0`, positive rewards and policies),
the literal formula `rawBrokenTrajLoss` printed in `eq-gfn-6` (without `Real.log` on `P_B`, `P_F`)
fails to equal `Real.log Z`, takes distinct values on two trajectories to the same sink, and has
strictly positive variance loss under uniform trajectory weights. -/
theorem eq_gfn_6_counterexample :
    let G := diamondDAGFlowNetwork
    let R := diamondReward
    let P_F := forwardPolicy G diamondEdgeFlow R
    let P_B := backwardPolicy G diamondEdgeFlow R
    let Z : ℝ := 4
    let w : CompleteTrajectory G → ℝ :=
      fun _ => 1 / (Fintype.card (CompleteTrajectory G) : ℝ)
    0 < Z ∧
    (∀ x ∈ G.sinks, 0 < R x) ∧
    (∀ s, ∀ a ∈ G.validActions s, 0 < P_F s a ∧ 0 < P_B s a) ∧
    SatisfiesTrajectoryBalance G R Z P_F P_B ∧
    (∃ τ : CompleteTrajectory G, rawBrokenTrajLoss G R P_F P_B τ ≠ Real.log Z) ∧
    (∃ τ₁ τ₂ : CompleteTrajectory G, τ₁.sink = τ₂.sink ∧
      rawBrokenTrajLoss G R P_F P_B τ₁ ≠ rawBrokenTrajLoss G R P_F P_B τ₂) ∧
    ((∀ τ, 0 < w τ) ∧ (∑ τ, w τ = 1) ∧ 0 < gfnTrainingObj w (rawBrokenTrajLoss G R P_F P_B)) := by
  dsimp only
  let G := diamondDAGFlowNetwork
  let R := diamondReward
  let P_F := forwardPolicy G diamondEdgeFlow R
  let P_B := backwardPolicy G diamondEdgeFlow R
  let Z : ℝ := 4
  let w : CompleteTrajectory G → ℝ :=
    fun _ => 1 / (Fintype.card (CompleteTrajectory G) : ℝ)
  have hR_pos : ∀ x ∈ G.sinks, 0 < R x := by
    intro x hx
    have hsinks : G.sinks = ({3, 4} : Finset (Fin 5)) := rfl
    rw [hsinks] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx4
    · change (0 : ℝ) < diamondReward 3; have hr : diamondReward 3 = 3 := rfl; rw [hr]; norm_num
    · rw [Finset.mem_singleton.mp hx4]
      change (0 : ℝ) < diamondReward 4; have hr : diamondReward 4 = 1 := rfl; rw [hr]; norm_num
  have hP_pos : ∀ s, ∀ a ∈ G.validActions s, 0 < P_F s a ∧ 0 < P_B s a := by
    intro s a ha
    have hcases : (s = 0 ∧ a = 0) ∨ (s = 0 ∧ a = 1) ∨ (s = 0 ∧ a = 2) ∨
        (s = 1 ∧ a = 0) ∨ (s = 2 ∧ a = 0) := by
      have ha' : a ∈ diamondDAGFlowNetwork.validActions s := ha
      fin_cases s <;> fin_cases a <;>
        first
        | exact False.elim ((by decide : _ ∉ diamondDAGFlowNetwork.validActions _) ha')
        | decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply, G]
      have hs : diamondDAGFlowNetwork.step 0 0 = 1 := rfl
      have hf : diamondEdgeFlow 0 0 = 2 := rfl
      rw [hs, hf, diamond_nodeFlow_0, diamond_nodeFlow_1]; constructor <;> norm_num
    · simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply, G]
      have hs : diamondDAGFlowNetwork.step 0 1 = 2 := rfl
      have hf : diamondEdgeFlow 0 1 = 1 := rfl
      rw [hs, hf, diamond_nodeFlow_0, diamond_nodeFlow_2]; constructor <;> norm_num
    · simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply, G]
      have hs : diamondDAGFlowNetwork.step 0 2 = 4 := rfl
      have hf : diamondEdgeFlow 0 2 = 1 := rfl
      rw [hs, hf, diamond_nodeFlow_0, diamond_nodeFlow_4]; constructor <;> norm_num
    · simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply, G]
      have hs : diamondDAGFlowNetwork.step 1 0 = 3 := rfl
      have hf : diamondEdgeFlow 1 0 = 2 := rfl
      rw [hs, hf, diamond_nodeFlow_1, diamond_nodeFlow_3]; constructor <;> norm_num
    · simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply, G]
      have hs : diamondDAGFlowNetwork.step 2 0 = 3 := rfl
      have hf : diamondEdgeFlow 2 0 = 1 := rfl
      rw [hs, hf, diamond_nodeFlow_2, diamond_nodeFlow_3]; constructor <;> norm_num
  let τ₁ : CompleteTrajectory G := ⟨[0, 0], ⟨by decide, ⟨by decide, trivial⟩⟩, by decide⟩
  let τ₂ : CompleteTrajectory G := ⟨[1, 0], ⟨by decide, ⟨by decide, trivial⟩⟩, by decide⟩
  let τ₃ : CompleteTrajectory G := ⟨[2], ⟨by decide, trivial⟩, by decide⟩
  have hs1 : τ₁.sink = 3 := by decide
  have hs2 : τ₂.sink = 3 := by decide
  have hs3 : τ₃.sink = 4 := by decide
  have hτ₁_val : rawBrokenTrajLoss G R P_F P_B τ₁ = Real.log 3 + 1 / 6 := by
    have hR3 : R 3 = 3 := rfl
    rw [rawBrokenTrajLoss_apply, hs1, hR3]
    change Real.log 3 + (P_B 0 0 + (P_B 1 0 + 0)) - (P_F 0 0 + (P_F 1 0 + 0)) = _
    simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply]
    have hs00 : G.step 0 0 = 1 := rfl
    have hs10 : G.step 1 0 = 3 := rfl
    have hf00 : diamondEdgeFlow 0 0 = 2 := rfl
    have hf10 : diamondEdgeFlow 1 0 = 2 := rfl
    change Real.log 3 + (diamondEdgeFlow 0 0 / nodeFlow G diamondEdgeFlow R (G.step 0 0) +
        (diamondEdgeFlow 1 0 / nodeFlow G diamondEdgeFlow R (G.step 1 0) + 0)) -
      (diamondEdgeFlow 0 0 / nodeFlow G diamondEdgeFlow R 0 +
        (diamondEdgeFlow 1 0 / nodeFlow G diamondEdgeFlow R 1 + 0)) = _
    rw [hs00, hs10, diamond_nodeFlow_0, diamond_nodeFlow_1, diamond_nodeFlow_3, hf00, hf10]; ring
  have hτ₂_val : rawBrokenTrajLoss G R P_F P_B τ₂ = Real.log 3 + 1 / 12 := by
    have hR3 : R 3 = 3 := rfl
    rw [rawBrokenTrajLoss_apply, hs2, hR3]
    change Real.log 3 + (P_B 0 1 + (P_B 2 0 + 0)) - (P_F 0 1 + (P_F 2 0 + 0)) = _
    simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply]
    have hs01 : G.step 0 1 = 2 := rfl
    have hs20 : G.step 2 0 = 3 := rfl
    have hf01 : diamondEdgeFlow 0 1 = 1 := rfl
    have hf20 : diamondEdgeFlow 2 0 = 1 := rfl
    change Real.log 3 + (diamondEdgeFlow 0 1 / nodeFlow G diamondEdgeFlow R (G.step 0 1) +
        (diamondEdgeFlow 2 0 / nodeFlow G diamondEdgeFlow R (G.step 2 0) + 0)) -
      (diamondEdgeFlow 0 1 / nodeFlow G diamondEdgeFlow R 0 +
        (diamondEdgeFlow 2 0 / nodeFlow G diamondEdgeFlow R 2 + 0)) = _
    rw [hs01, hs20, diamond_nodeFlow_0, diamond_nodeFlow_2, diamond_nodeFlow_3, hf01, hf20]; ring
  have hτ₃_val : rawBrokenTrajLoss G R P_F P_B τ₃ = 3 / 4 := by
    have hR4 : R 4 = 1 := rfl
    rw [rawBrokenTrajLoss_apply, hs3, hR4, Real.log_one, zero_add]
    change (P_B 0 2 + 0) - (P_F 0 2 + 0) = _
    simp only [P_F, P_B, forwardPolicy_apply, backwardPolicy_apply]
    have hs02 : G.step 0 2 = 4 := rfl
    have hf02 : diamondEdgeFlow 0 2 = 1 := rfl
    change (diamondEdgeFlow 0 2 / nodeFlow G diamondEdgeFlow R (G.step 0 2) + 0) -
      (diamondEdgeFlow 0 2 / nodeFlow G diamondEdgeFlow R 0 + 0) = _
    rw [hs02, diamond_nodeFlow_0, diamond_nodeFlow_4, hf02]; ring
  have hne12 : rawBrokenTrajLoss G R P_F P_B τ₁ ≠ rawBrokenTrajLoss G R P_F P_B τ₂ := by
    rw [hτ₁_val, hτ₂_val]; intro heq; linarith
  have hne3 : rawBrokenTrajLoss G R P_F P_B τ₃ ≠ Real.log Z := by
    rw [hτ₃_val]
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
    intro heq; dsimp only [Z] at heq; linarith
  have hcard_pos : 0 < Fintype.card (CompleteTrajectory G) := Fintype.card_pos_iff.mpr ⟨τ₁⟩
  have hw_pos : ∀ τ, 0 < w τ := fun _ => one_div_pos.mpr (Nat.cast_pos.mpr hcard_pos)
  have hw_sum : ∑ τ, w τ = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos))
  have hvar_pos : 0 < gfnTrainingObj w (rawBrokenTrajLoss G R P_F P_B) := by
    rw [gfnTrainingObj_def]
    have hnn : 0 ≤ trajBalanceVarLoss w (rawBrokenTrajLoss G R P_F P_B) :=
      trajBalanceVarLoss_nonneg (fun τ => le_of_lt (hw_pos τ)) _
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    obtain ⟨c, hc⟩ := (trajBalanceVarLoss_eq_zero_iff hw_pos hw_sum _).1 hzero
    exact hne12 ((hc τ₁).trans (hc τ₂).symm)
  exact ⟨by norm_num, hR_pos, hP_pos, diamond_satisfiesTrajectoryBalance, ⟨τ₃, hne3⟩,
    ⟨τ₁, τ₂, hs1.trans hs2.symm, hne12⟩, hw_pos, hw_sum, hvar_pos⟩

end TrajectoryBalanceAndRepair

/-! ### 3. Generative Nurse Scheduling (GNS) Sequential DAG & Proxy Reward (`model-proxy`) -/

section GNSConstruction

/-- Partial nurse-day-shift roster for GNS (`Figure/generativescheduling.jpg`): each slot `(i, d)`
is either unassigned (`none`), assigned off-duty (`some none`), or assigned shift `s`
(`some (some s)`). -/
abbrev PartialRoster (I S : Type*) (numDays : ℕ) := I → Fin numDays → Option (Option S)

/-- Sequential GNS action `(i, d, choice)` assigning nurse `i` on day `d` either off-duty (`none`)
or a shift `s` (`some s`), e.g. `Nurse B-Tue-P2` in `Figure/generativescheduling.jpg`. -/
abbrev GNSAction (I S : Type*) (numDays : ℕ) := I × Fin numDays × Option S

/-- Initial empty schedule (`InitialSchedule` in `alg:gns_method`). -/
def emptyPartialRoster {I S : Type*} {numDays : ℕ} : PartialRoster I S numDays :=
  fun _ _ => none

/-- Unfolding lemma for `emptyPartialRoster`. -/
theorem emptyPartialRoster_def {I S : Type*} {numDays : ℕ} :
    (emptyPartialRoster : PartialRoster I S numDays) = fun _ _ => none :=
  rfl

/-- Evaluation formula for `emptyPartialRoster`. -/
@[simp]
theorem emptyPartialRoster_apply {I S : Type*} {numDays : ℕ} (i : I) (d : Fin numDays) :
    (emptyPartialRoster : PartialRoster I S numDays) i d = none :=
  rfl

/-- Embed a complete roster `r : I → Fin numDays → Option S` as a terminal `PartialRoster`. -/
def completeToPartialRoster {I S : Type*} {numDays : ℕ} (r : I → Fin numDays → Option S) :
    PartialRoster I S numDays :=
  fun i d => some (r i d)

/-- Unfolding lemma for `completeToPartialRoster`. -/
theorem completeToPartialRoster_def {I S : Type*} {numDays : ℕ}
    (r : I → Fin numDays → Option S) :
    completeToPartialRoster r = fun i d => some (r i d) :=
  rfl

/-- Evaluation formula for `completeToPartialRoster`. -/
@[simp]
theorem completeToPartialRoster_apply {I S : Type*} {numDays : ℕ}
    (r : I → Fin numDays → Option S) (i : I) (d : Fin numDays) :
    completeToPartialRoster r i d = some (r i d) :=
  rfl

/-- Set of nurse-day slots already assigned in partial roster `σ`. -/
def gnsAssignedSlots {I S : Type*} {numDays : ℕ} [Fintype I] (σ : PartialRoster I S numDays) :
    Finset (I × Fin numDays) :=
  Finset.univ.filter (fun p : I × Fin numDays => (σ p.1 p.2).isSome)

/-- Membership characterization for `gnsAssignedSlots`. -/
@[simp]
theorem mem_gnsAssignedSlots {I S : Type*} {numDays : ℕ} [Fintype I]
    {σ : PartialRoster I S numDays} {p : I × Fin numDays} :
    p ∈ gnsAssignedSlots σ ↔ (σ p.1 p.2).isSome = true := by
  simp [gnsAssignedSlots]

/-- Topological rank of partial roster `σ`: the number of assigned nurse-day slots. -/
def gnsRank {I S : Type*} {numDays : ℕ} [Fintype I] (σ : PartialRoster I S numDays) : ℕ :=
  (gnsAssignedSlots σ).card

/-- Unfolding lemma for `gnsRank`. -/
theorem gnsRank_def {I S : Type*} {numDays : ℕ} [Fintype I] (σ : PartialRoster I S numDays) :
    gnsRank σ = (gnsAssignedSlots σ).card :=
  rfl

/-- Transition step adding assignment `a = (i, d, c)` to partial roster `σ`. -/
def gnsStep {I S : Type*} {numDays : ℕ} [DecidableEq I] (σ : PartialRoster I S numDays)
    (a : GNSAction I S numDays) : PartialRoster I S numDays :=
  fun i d => if i = a.1 ∧ d = a.2.1 then some a.2.2 else σ i d

/-- Evaluation of `gnsStep` on any slot `(i, d)`. -/
@[simp]
theorem gnsStep_apply {I S : Type*} {numDays : ℕ} [DecidableEq I]
    (σ : PartialRoster I S numDays) (a : GNSAction I S numDays) (i : I) (d : Fin numDays) :
    gnsStep σ a i d = if i = a.1 ∧ d = a.2.1 then some a.2.2 else σ i d :=
  rfl

/-- Valid outgoing actions from `σ` under feasibility mask `allowAction`
(`04_sol_approach.tex:221`): only unassigned slots `(i, d)` passing `allowAction σ (i, d, c)`
are permitted. -/
def gnsValidActions {I S : Type*} {numDays : ℕ} [Fintype I] [Fintype S]
    (allowAction : PartialRoster I S numDays → GNSAction I S numDays → Bool)
    (σ : PartialRoster I S numDays) : Finset (GNSAction I S numDays) :=
  Finset.univ.filter (fun a => (σ a.1 a.2.1).isNone && allowAction σ a)

/-- Membership characterization for `gnsValidActions`. -/
@[simp]
theorem mem_gnsValidActions {I S : Type*} {numDays : ℕ} [Fintype I] [Fintype S]
    {allowAction : PartialRoster I S numDays → GNSAction I S numDays → Bool}
    {σ : PartialRoster I S numDays} {a : GNSAction I S numDays} :
    a ∈ gnsValidActions allowAction σ ↔ σ a.1 a.2.1 = none ∧ allowAction σ a = true := by
  simp [gnsValidActions, Option.isNone_iff_eq_none]

/-- Terminal sink states of the GNS DAG: complete rosters satisfying `feasible`. -/
def gnsSinks {I S : Type*} {numDays : ℕ} [Fintype I] [DecidableEq I] [Fintype S]
    (feasible : PartialRoster I S numDays → Bool) : Finset (PartialRoster I S numDays) :=
  Finset.univ.filter (fun σ =>
    decide (∀ p : I × Fin numDays, (σ p.1 p.2).isSome = true) && feasible σ)

/-- Membership characterization for `gnsSinks`. -/
@[simp]
theorem mem_gnsSinks {I S : Type*} {numDays : ℕ} [Fintype I] [DecidableEq I] [Fintype S]
    {feasible : PartialRoster I S numDays → Bool}
    {σ : PartialRoster I S numDays} :
    σ ∈ gnsSinks feasible ↔ (∀ i d, (σ i d).isSome = true) ∧ feasible σ = true := by
  simp [gnsSinks, Bool.and_eq_true, Prod.forall]

private theorem gnsAssignedSlots_step_of_none {I S : Type*} {numDays : ℕ}
    [Fintype I] [DecidableEq I] {σ : PartialRoster I S numDays}
    {a : GNSAction I S numDays} :
    gnsAssignedSlots (gnsStep σ a) = insert (a.1, a.2.1) (gnsAssignedSlots σ) := by
  ext ⟨i, d⟩
  simp only [mem_gnsAssignedSlots, gnsStep_apply, Finset.mem_insert, Prod.mk.injEq]
  by_cases h : i = a.1 ∧ d = a.2.1
  · simp [h]
  · simp [h]

theorem gnsRank_lt_step {I S : Type*} {numDays : ℕ} [Fintype I] [DecidableEq I] [Fintype S]
    (allowAction : PartialRoster I S numDays → GNSAction I S numDays → Bool)
    (σ : PartialRoster I S numDays) (a : GNSAction I S numDays)
    (ha : a ∈ gnsValidActions allowAction σ) :
    gnsRank σ < gnsRank (gnsStep σ a) := by
  have hnone : σ a.1 a.2.1 = none := (mem_gnsValidActions.mp ha).1
  have hnot : (a.1, a.2.1) ∉ gnsAssignedSlots σ := by
    simp [mem_gnsAssignedSlots, hnone]
  rw [gnsRank_def, gnsRank_def, gnsAssignedSlots_step_of_none, Finset.card_insert_of_notMem hnot]
  exact Nat.lt_succ_self _

/-- Sequential Generative Nurse Scheduling (GNS) DAG (`Section-Generative nurse scheduling
approach`, `Figure/generativescheduling.jpg`, `alg:gns_method`). -/
def gnsScheduleDAG (I S : Type*) (numDays : ℕ) [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (allowAction : PartialRoster I S numDays → GNSAction I S numDays → Bool)
    (feasible : PartialRoster I S numDays → Bool) :
    DAGFlowNetwork (PartialRoster I S numDays) (GNSAction I S numDays) where
  source := emptyPartialRoster
  sinks := gnsSinks feasible
  validActions := gnsValidActions allowAction
  step := gnsStep
  rank := gnsRank
  rank_lt_step := gnsRank_lt_step allowAction
  step_ne_source := fun σ a _ hEq => by
    have hAt := congrArg (fun f : PartialRoster I S numDays => f a.1 a.2.1) hEq
    simp at hAt
  validActions_sink := fun x hx => by
    have hcomp := (mem_gnsSinks.mp hx).1
    ext a
    simp only [gnsValidActions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    have hsome := hcomp a.1 a.2.1
    cases hopt : x a.1 a.2.1 <;> simp [hopt] at hsome ⊢

private theorem followActions_gns_map_none {I S : Type*} {numDays : ℕ}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (feasible : PartialRoster I S numDays → Bool)
    (l : List (I × Fin numDays)) (hl : l.Nodup) :
    ∀ σ : PartialRoster I S numDays,
      (∀ p ∈ l, σ p.1 p.2 = none) →
      AdmissiblePath (gnsScheduleDAG I S numDays (fun _ _ => true) feasible) σ
        (l.map fun p => (p.1, p.2, (none : Option S))) ∧
      (∀ i d, followActions (gnsScheduleDAG I S numDays (fun _ _ => true) feasible) σ
        (l.map fun p => (p.1, p.2, (none : Option S))) i d =
        if (i, d) ∈ l then some (none : Option S) else σ i d) := by
  induction l with
  | nil =>
    intro σ _
    simp
  | cons p ps ih =>
    intro σ hnone
    rcases List.nodup_cons.mp hl with ⟨hp_not, hps_nodup⟩
    have hp_none : σ p.1 p.2 = none := hnone p (by simp)
    have hact : (p.1, p.2, (none : Option S)) ∈
        (gnsScheduleDAG I S numDays (fun _ _ => true) feasible).validActions σ := by
      change (p.1, p.2, (none : Option S)) ∈ gnsValidActions (fun _ _ => true) σ
      exact mem_gnsValidActions.mpr ⟨hp_none, rfl⟩
    have hnext_none : ∀ q ∈ ps,
        ((gnsScheduleDAG I S numDays (fun _ _ => true) feasible).step σ
          (p.1, p.2, (none : Option S))) q.1 q.2 = none := by
      intro q hq
      have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := by
        rintro ⟨h1, h2⟩
        apply hp_not
        have : p = q := Prod.ext h1.symm h2.symm
        rwa [this]
      change gnsStep σ (p.1, p.2, (none : Option S)) q.1 q.2 = none
      rw [gnsStep_apply, ite_eq_right_iff.mpr fun h => (hne h).elim]
      exact hnone q (by simp [hq])
    obtain ⟨hadm, hfol⟩ := ih hps_nodup _ hnext_none
    refine ⟨⟨hact, hadm⟩, fun i d => ?_⟩
    simp only [List.map_cons, followActions_cons]
    rw [hfol i d]
    change (if (i, d) ∈ ps then some (none : Option S) else
        gnsStep σ (p.1, p.2, (none : Option S)) i d) =
      if (i, d) ∈ p :: ps then some (none : Option S) else σ i d
    rw [gnsStep_apply]
    by_cases hmem : (i, d) ∈ ps
    · simp [hmem]
    · by_cases heq : (i, d) = p
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        simp [h1, h2]
      · have hnot : ¬ (i = p.1 ∧ d = p.2) := fun ⟨h1, h2⟩ => heq (Prod.ext h1 h2)
        simp [hmem, heq, hnot]

/-- **Non-bijectivity of `gnsScheduleDAG`**: whenever there are at least `2` nurse-day slots
(`2 ≤ Fintype.card I * numDays`) and the all-off roster is feasible, at least two distinct
complete trajectories (e.g. assigning the first two slots in opposite order) reach the same
terminal roster. -/
theorem gnsScheduleDAG_nonbijective {I S : Type*} {numDays : ℕ} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (feasible : PartialRoster I S numDays → Bool)
    (hcard : 2 ≤ Fintype.card I * numDays)
    (hfeas : feasible (completeToPartialRoster (fun _ _ => (none : Option S))) = true) :
    ∃ τ₁ τ₂ : CompleteTrajectory (gnsScheduleDAG I S numDays (fun _ _ => true) feasible),
      τ₁ ≠ τ₂ ∧ τ₁.sink = τ₂.sink := by
  let G := gnsScheduleDAG I S numDays (fun _ _ => true) feasible
  let l : List (I × Fin numDays) := (Finset.univ : Finset (I × Fin numDays)).toList
  have hlen : 2 ≤ l.length := by
    have hc : l.length = Fintype.card I * numDays := by
      simp [l, Finset.length_toList, Fintype.card_prod, Fintype.card_fin]
    omega
  match hl_eq : l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | p₁ :: p₂ :: rest =>
    have hnodup1 : (p₁ :: p₂ :: rest).Nodup := by
      rw [← hl_eq]
      exact Finset.nodup_toList _
    have hnodup2 : (p₂ :: p₁ :: rest).Nodup := by
      rcases List.nodup_cons.mp hnodup1 with ⟨hp1, hnodup_rest⟩
      rcases List.nodup_cons.mp hnodup_rest with ⟨hp2, hrest⟩
      have hp21 : p₂ ∉ p₁ :: rest := by
        simp only [List.mem_cons, not_or]
        refine ⟨fun h => hp1 (by simp [h]), hp2⟩
      refine List.nodup_cons.mpr ⟨hp21, List.nodup_cons.mpr ⟨fun h => hp1 (by simp [h]), hrest⟩⟩
    have hmem_all : ∀ p : I × Fin numDays, p ∈ p₁ :: p₂ :: rest := fun p => by
      rw [← hl_eq]
      simp [l]
    have hmem_all2 : ∀ p : I × Fin numDays, p ∈ p₂ :: p₁ :: rest := fun p => by
      have hp := hmem_all p
      simp only [List.mem_cons] at hp ⊢
      tauto
    have h1 := followActions_gns_map_none feasible (p₁ :: p₂ :: rest) hnodup1
      emptyPartialRoster (fun _ _ => rfl)
    have h2 := followActions_gns_map_none feasible (p₂ :: p₁ :: rest) hnodup2
      emptyPartialRoster (fun _ _ => rfl)
    have hsink_eq1 : followActions G G.source
        ((p₁ :: p₂ :: rest).map fun p => (p.1, p.2, (none : Option S))) =
        completeToPartialRoster (fun _ _ => (none : Option S)) := by
      funext i d
      have hs1 := h1.2 i d
      simp only [hmem_all (i, d), ↓reduceIte] at hs1
      exact hs1
    have hsink_eq2 : followActions G G.source
        ((p₂ :: p₁ :: rest).map fun p => (p.1, p.2, (none : Option S))) =
        completeToPartialRoster (fun _ _ => (none : Option S)) := by
      funext i d
      have hs2 := h2.2 i d
      simp only [hmem_all2 (i, d), ↓reduceIte] at hs2
      exact hs2
    have hsink_mem : completeToPartialRoster (fun _ _ => (none : Option S)) ∈ G.sinks := by
      change completeToPartialRoster (fun _ _ => (none : Option S)) ∈ gnsSinks feasible
      exact mem_gnsSinks.mpr ⟨fun _ _ => rfl, hfeas⟩
    let τ₁ : CompleteTrajectory G := ⟨_, h1.1, by rw [hsink_eq1]; exact hsink_mem⟩
    let τ₂ : CompleteTrajectory G := ⟨_, h2.1, by rw [hsink_eq2]; exact hsink_mem⟩
    have hne_p : p₁ ≠ p₂ := by
      intro h
      rcases List.nodup_cons.mp hnodup1 with ⟨hp1, _⟩
      exact hp1 (by simp [h])
    refine ⟨τ₁, τ₂, ?_, ?_⟩
    · intro h
      have hact := congrArg CompleteTrajectory.actions h
      simp only [τ₁, τ₂, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hact
      exact hne_p (Prod.ext hact.1.1 hact.1.2.1)
    · simp only [CompleteTrajectory.sink_apply]
      rw [hsink_eq1, hsink_eq2]

/-! ### 4. GNS Proxy Reward (`model-proxy`), Lower-Cost Preference & Temperature Monotonicity -/

/-- GNS proxy reward function (`model-proxy`, `04_sol_approach.tex:200-203`):
`R(x | χ_0, \bar{D}, ρ) = M - totalCost / ρ`. -/
noncomputable def gnsReward (M ρ totalCost : ℝ) : ℝ :=
  M - totalCost / ρ

/-- Unfolding lemma for `gnsReward`. -/
theorem gnsReward_def (M ρ totalCost : ℝ) :
    gnsReward M ρ totalCost = M - totalCost / ρ :=
  rfl

/-- Evaluation formula for `gnsReward`. -/
@[simp]
theorem gnsReward_apply (M ρ totalCost : ℝ) :
    gnsReward M ρ totalCost = M - totalCost / ρ :=
  rfl

/-- Expected-demand cost `U_2(χ_0) + ∑_h Υ_h(χ_0, detStage h)` appearing in `model-proxy`. -/
def gnsExpectedDemandCost {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (detStage : (h : Fin H) → StageNodeDecision I S numDays) : ℝ :=
  model2Obj inst.inst0 dec0 + ∑ h : Fin H, model3StageCost inst dec0 h (detStage h)

/-- Unfolding lemma for `gnsExpectedDemandCost`. -/
theorem gnsExpectedDemandCost_def {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (detStage : (h : Fin H) → StageNodeDecision I S numDays) :
    gnsExpectedDemandCost inst dec0 detStage =
      model2Obj inst.inst0 dec0 + ∑ h : Fin H, model3StageCost inst dec0 h (detStage h) :=
  rfl

/-- Evaluation formula for `gnsExpectedDemandCost`. -/
@[simp]
theorem gnsExpectedDemandCost_apply {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (detStage : (h : Fin H) → StageNodeDecision I S numDays) :
    gnsExpectedDemandCost inst dec0 detStage =
      model2Obj inst.inst0 dec0 + ∑ h : Fin H, model3StageCost inst dec0 h (detStage h) :=
  rfl

/-- GNS proxy reward evaluated on a deterministic/expected-demand schedule (`model-proxy`). -/
noncomputable def gnsExpectedReward {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*}
    [Fintype I] (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (M ρ : ℝ) (detStage : (h : Fin H) → StageNodeDecision I S numDays) : ℝ :=
  gnsReward M ρ (gnsExpectedDemandCost inst dec0 detStage)

/-- Evaluation formula for `gnsExpectedReward`. -/
@[simp]
theorem gnsExpectedReward_apply {I S K : Type*} {numDays H : ℕ} {Ξ : Fin H → Type*} [Fintype I]
    (inst : StochasticInstance I S K numDays H Ξ) (dec0 : Model2Decision I S numDays)
    (M ρ : ℝ) (detStage : (h : Fin H) → StageNodeDecision I S numDays) :
    gnsExpectedReward inst dec0 M ρ detStage =
      M - (model2Obj inst.inst0 dec0 + ∑ h : Fin H, model3StageCost inst dec0 h (detStage h)) / ρ :=
  rfl

/-- For positive temperature `0 < ρ`, `gnsReward M ρ` is strictly order-reversing in cost:
lower cost yields strictly higher reward. -/
theorem gnsReward_strictAnti_cost {M ρ cost₁ cost₂ : ℝ} (hρ : 0 < ρ) :
    cost₁ < cost₂ ↔ gnsReward M ρ cost₂ < gnsReward M ρ cost₁ := by
  simp only [gnsReward_apply]
  constructor
  · intro hlt
    have hdiv : cost₁ / ρ < cost₂ / ρ := div_lt_div_of_pos_right hlt hρ
    linarith
  · intro hlt
    have hdiv : cost₁ / ρ < cost₂ / ρ := by linarith
    exact (div_lt_div_iff_of_pos_right hρ).mp hdiv

/-- For positive temperature `0 < ρ`, `gnsReward M ρ` is order-reversing in cost. -/
theorem gnsReward_anti_cost {M ρ cost₁ cost₂ : ℝ} (hρ : 0 < ρ) :
    cost₁ ≤ cost₂ ↔ gnsReward M ρ cost₂ ≤ gnsReward M ρ cost₁ := by
  simp only [gnsReward_apply]
  constructor
  · intro hle
    have hdiv : cost₁ / ρ ≤ cost₂ / ρ := div_le_div_of_nonneg_right hle (le_of_lt hρ)
    linarith
  · intro hle
    have hdiv : cost₁ / ρ ≤ cost₂ / ρ := by linarith
    exact (div_le_div_iff_of_pos_right hρ).mp hdiv

/-- Positivity of `gnsReward M ρ totalCost` whenever `0 < ρ` and `totalCost < M * ρ`. -/
theorem gnsReward_pos_of_lt {M ρ totalCost : ℝ} (hρ : 0 < ρ) (hlt : totalCost < M * ρ) :
    0 < gnsReward M ρ totalCost := by
  rw [gnsReward_apply, sub_pos]
  exact (div_lt_iff₀ hρ).mpr hlt

/-- **Lower-cost sampling preference (flow-consistent GNS)**: when sink rewards equal
`gnsReward M ρ (cost x)` with `0 < ρ`, a lower-cost terminal schedule receives at least as high
visitation probability as a higher-cost one. -/
theorem gns_sampling_prefers_lower_cost {S : Type*} {A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {G : DAGFlowNetwork S A} {edgeFlow : S → A → ℝ}
    {reward : S → ℝ} {cost : S → ℝ} {M ρ : ℝ}
    (h : GfnFlowCondition G edgeFlow reward) (hρ : 0 < ρ)
    (hR : ∀ x ∈ G.sinks, reward x = gnsReward M ρ (cost x))
    (hpos : 0 < ∑ x' ∈ G.sinks, reward x')
    {x₁ x₂ : S} (hx₁ : x₁ ∈ G.sinks) (hx₂ : x₂ ∈ G.sinks) (hcost : cost x₁ ≤ cost x₂) :
    visitProb G edgeFlow reward x₂ ≤ visitProb G edgeFlow reward x₁ := by
  rw [gfn_visitProb_eq_reward_div_sum h hpos hx₂, gfn_visitProb_eq_reward_div_sum h hpos hx₁]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
  rw [hR x₁ hx₁, hR x₂ hx₂]
  exact (gnsReward_anti_cost hρ).mp hcost

/-- Strict lower-cost sampling preference under flow consistency (`04_sol_approach.tex:68`). -/
theorem gns_sampling_strictly_prefers_lower_cost {S : Type*} {A : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] [DecidableEq A] {G : DAGFlowNetwork S A}
    {edgeFlow : S → A → ℝ} {reward : S → ℝ} {cost : S → ℝ} {M ρ : ℝ}
    (h : GfnFlowCondition G edgeFlow reward) (hρ : 0 < ρ)
    (hR : ∀ x ∈ G.sinks, reward x = gnsReward M ρ (cost x))
    (hpos : 0 < ∑ x' ∈ G.sinks, reward x')
    {x₁ x₂ : S} (hx₁ : x₁ ∈ G.sinks) (hx₂ : x₂ ∈ G.sinks) (hcost : cost x₁ < cost x₂) :
    visitProb G edgeFlow reward x₂ < visitProb G edgeFlow reward x₁ := by
  rw [gfn_visitProb_eq_reward_div_sum h hpos hx₂, gfn_visitProb_eq_reward_div_sum h hpos hx₁]
  refine div_lt_div_of_pos_right ?_ hpos
  rw [hR x₁ hx₁, hR x₂ hx₂]
  exact (gnsReward_strictAnti_cost hρ).mp hcost

/-- Strict lower-cost preference under Trajectory Balance (`terminalProb`). -/
theorem gns_terminalProb_prefers_lower_cost {S : Type*} {A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {G : DAGFlowNetwork S A} {reward : S → ℝ} {Z : ℝ}
    {P_F P_B : S → A → ℝ} {cost : S → ℝ} {M ρ : ℝ}
    (hZ : 0 < Z)
    (hPB_norm : ∀ x ∈ G.sinks,
      (∑ τ : CompleteTrajectory G, if τ.sink = x then trajBackwardProb G P_B τ else 0) = 1)
    (hTB : SatisfiesTrajectoryBalance G reward Z P_F P_B) (hρ : 0 < ρ)
    (hR : ∀ x ∈ G.sinks, reward x = gnsReward M ρ (cost x))
    {x₁ x₂ : S} (hx₁ : x₁ ∈ G.sinks) (hx₂ : x₂ ∈ G.sinks) (hcost : cost x₁ < cost x₂) :
    terminalProb G P_F x₂ < terminalProb G P_F x₁ := by
  rw [terminalProb_eq_reward_div_Z_of_trajBalance hZ hPB_norm hTB hx₂,
    terminalProb_eq_reward_div_Z_of_trajBalance hZ hPB_norm hTB hx₁]
  refine div_lt_div_of_pos_right ?_ hZ
  rw [hR x₁ hx₁, hR x₂ hx₂]
  exact (gnsReward_strictAnti_cost hρ).mp hcost

/-- **Temperature monotonicity of reward ratios (`04_sol_approach.tex:204`)**: for `0 < M`,
`0 < ρ₁ < ρ₂`, and `cost₁ < cost₂ < M * ρ₁`, lowering the temperature from `ρ₂` to `ρ₁` strictly
increases the reward ratio `R_ρ(cost₁) / R_ρ(cost₂)` in favor of the lower-cost solution. -/
theorem gns_temperature_reward_ratio_mono {M ρ₁ ρ₂ cost₁ cost₂ : ℝ}
    (hM : 0 < M) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hcost : cost₁ < cost₂)
    (hpos : cost₂ < M * ρ₁) :
    gnsReward M ρ₂ cost₁ / gnsReward M ρ₂ cost₂ <
      gnsReward M ρ₁ cost₁ / gnsReward M ρ₁ cost₂ := by
  have hρ₂ : 0 < ρ₂ := lt_trans hρ₁ hρ₁₂
  have hpos₂ : cost₂ < M * ρ₂ := lt_trans hpos (mul_lt_mul_of_pos_left hρ₁₂ hM)
  have hr12 : 0 < gnsReward M ρ₁ cost₂ := gnsReward_pos_of_lt hρ₁ hpos
  have hr22 : 0 < gnsReward M ρ₂ cost₂ := gnsReward_pos_of_lt hρ₂ hpos₂
  rw [div_lt_div_iff₀ hr22 hr12]
  simp only [gnsReward_apply]
  have hdiff : 0 < M * (cost₂ - cost₁) * (1 / ρ₁ - 1 / ρ₂) := by
    have hc : 0 < cost₂ - cost₁ := sub_pos.mpr hcost
    have hinv : 0 < 1 / ρ₁ - 1 / ρ₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hρ₁ hρ₁₂)
    exact mul_pos (mul_pos hM hc) hinv
  have hid :
      (M - cost₁ / ρ₁) * (M - cost₂ / ρ₂) - (M - cost₁ / ρ₂) * (M - cost₂ / ρ₁) =
        M * (cost₂ - cost₁) * (1 / ρ₁ - 1 / ρ₂) := by
    field_simp
    ring
  linarith

/-- **Temperature monotonicity of GFN sampling ratios (`04_sol_approach.tex:204`)**: lowering the
temperature from `ρ₂` to `ρ₁` strictly increases the relative visitation probability
`P(x₁) / P(x₂)` of a lower-cost schedule `x₁` over a higher-cost schedule `x₂`. -/
theorem gns_temperature_visitProb_ratio_mono {S : Type*} {A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] {G : DAGFlowNetwork S A}
    {edgeFlow₁ edgeFlow₂ : S → A → ℝ} {reward₁ reward₂ : S → ℝ} {cost : S → ℝ}
    {M ρ₁ ρ₂ : ℝ} (hM : 0 < M) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (h1 : GfnFlowCondition G edgeFlow₁ reward₁) (h2 : GfnFlowCondition G edgeFlow₂ reward₂)
    (hR1 : ∀ x ∈ G.sinks, reward₁ x = gnsReward M ρ₁ (cost x))
    (hR2 : ∀ x ∈ G.sinks, reward₂ x = gnsReward M ρ₂ (cost x))
    (hsum1 : 0 < ∑ x' ∈ G.sinks, reward₁ x') (hsum2 : 0 < ∑ x' ∈ G.sinks, reward₂ x')
    {x₁ x₂ : S} (hx₁ : x₁ ∈ G.sinks) (hx₂ : x₂ ∈ G.sinks)
    (hcost : cost x₁ < cost x₂) (hpos : cost x₂ < M * ρ₁) :
    visitProb G edgeFlow₂ reward₂ x₁ / visitProb G edgeFlow₂ reward₂ x₂ <
      visitProb G edgeFlow₁ reward₁ x₁ / visitProb G edgeFlow₁ reward₁ x₂ := by
  rw [gfn_visitProb_eq_reward_div_sum h1 hsum1 hx₁, gfn_visitProb_eq_reward_div_sum h1 hsum1 hx₂,
    gfn_visitProb_eq_reward_div_sum h2 hsum2 hx₁, gfn_visitProb_eq_reward_div_sum h2 hsum2 hx₂,
    div_div_div_cancel_right₀ (ne_of_gt hsum1), div_div_div_cancel_right₀ (ne_of_gt hsum2),
    hR1 x₁ hx₁, hR1 x₂ hx₂, hR2 x₁ hx₁, hR2 x₂ hx₂]
  exact gns_temperature_reward_ratio_mono hM hρ₁ hρ₁₂ hcost hpos

end GNSConstruction

/-! ### 5. Non-Degenerate Concrete GNS Witness -/

section ConcreteGNSWitness

/-- Concrete 2-nurse, 1-day, 2-shift GNS DAG (`Option (Fin 2)` gives shifts `0`, `1` plus `none`
for `OFF`, with `T = 2` assignments). -/
abbrev gnsWitnessDAG :
    DAGFlowNetwork (PartialRoster (Fin 2) (Fin 2) 1) (GNSAction (Fin 2) (Fin 2) 1) :=
  gnsScheduleDAG (Fin 2) (Fin 2) 1 (fun _ _ => true) (fun _ => true)

/-- Concrete 2-nurse, 1-day, 2-shift deterministic hospital instance backing the GNS witness:
Nurse 0 and Nurse 1 both prefer shifts `{0, 1}` (`0 ↦ AM`, `1 ↦ PM`), demand on day 0 is
`1` `AM` shift, `costStaffing = 1`, `costCoverage = 2`. -/
noncomputable def gnsWitnessDetInst : DeterministicInstance (Fin 2) (Fin 2) Unit 1 where
  policyOf _ := .p2
  slotOf s := if s = 0 then .am else .pm
  prefShifts _ := Finset.univ
  weekDays _ := Finset.univ
  satDays := ∅
  sunDays := ∅
  maxNurses := 2
  minHours _ := 0
  maxHours _ := 24
  minRestPerWeek _ := 0
  shiftHours _ := 8
  request _ _ _ := 0
  policyMaxSlots _ := 2
  maxConsecWork _ := 1
  maxViolations _ := 0
  maxWeekendWork _ := 0
  demand j _ := match j with | .am => 1 | .pm => 0 | .night => 0
  costCoverage := 2
  costRequest := 0
  costStaffing := 1
  costViolation _ := 0

/-- Embed a partial roster into `Model2Decision` on `(Fin 2, Fin 2, 1)` with optimal coverage
slacks against day-0 demand (`1` `AM`, `0` `PM`). -/
def gnsWitnessToModel2 (σ : PartialRoster (Fin 2) (Fin 2) 1) :
    Model2Decision (Fin 2) (Fin 2) 1 :=
  let amCount : ℕ :=
    (if σ 0 0 = some (some 0) then 1 else 0) + (if σ 1 0 = some (some 0) then 1 else 0)
  let pmCount : ℕ :=
    (if σ 0 0 = some (some 1) then 1 else 0) + (if σ 1 0 = some (some 1) then 1 else 0)
  let b : Fin 2 → ℕ := fun i => match σ i 0 with | some (some _) => 1 | _ => 0
  let xFn : Fin 2 → Fin 1 → Fin 2 → ℕ :=
    fun i d s => if d = 0 ∧ σ i 0 = some (some s) then 1 else 0
  { beta := b
    x := xFn
    y := fun i j => match j with
      | .am => if σ i 0 = some (some 0) then 1 else 0
      | .pm => if σ i 0 = some (some 1) then 1 else 0
      | .night => 0
    qUnder := fun j _ => match j with | .am => 1 - amCount | .pm => 0 | .night => 0
    qOver := fun j _ => match j with | .am => amCount - 1 | .pm => pmCount | .night => 0
    v := fun _ _ => 0
    p1 := fun _ => 0
    p2 := fun _ _ => 0
    p3 := fun _ _ => 0
    p4 := fun _ _ => 0
    auxY := fun i d s => (1 - xFn i d s) * b i }

/-- Schedule cost of a partial/complete roster `σ` given directly by `model2Obj`. -/
noncomputable def gnsWitnessCost (σ : PartialRoster (Fin 2) (Fin 2) 1) : ℝ :=
  model2Obj gnsWitnessDetInst (gnsWitnessToModel2 σ)

/-- GNS proxy reward `gnsReward M ρ (gnsWitnessCost σ)` on sinks and `0` on interior states. -/
noncomputable def gnsWitnessReward (M ρ : ℝ) (σ : PartialRoster (Fin 2) (Fin 2) 1) : ℝ :=
  if σ ∈ gnsWitnessDAG.sinks then gnsReward M ρ (gnsWitnessCost σ) else 0

/-- Construct a 2-nurse, 1-day partial roster from the pair `(σ 0 0, σ 1 0)`. -/
def pairToRoster (c₀ c₁ : Option (Option (Fin 2))) : PartialRoster (Fin 2) (Fin 2) 1 :=
  fun i _ => if i = 0 then c₀ else c₁

/-- Balanced flow splitting each sink's reward equally (`1/2`) across its two construction paths
`(none, none) → (some c₀, none) → (some c₀, some c₁)` and
`(none, none) → (none, some c₁) → (some c₀, some c₁)`. -/
noncomputable def gnsWitnessEdgeFlow (M ρ : ℝ)
    (σ : PartialRoster (Fin 2) (Fin 2) 1) (a : GNSAction (Fin 2) (Fin 2) 1) : ℝ :=
  match σ 0 0, σ 1 0, a with
  | none, none, (0, _, c₀) =>
      ∑ c₁ : Option (Fin 2),
        (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
  | none, none, (1, _, c₁) =>
      ∑ c₀ : Option (Fin 2),
        (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
  | some c₀, none, (1, _, c₁) =>
      (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
  | none, some c₁, (0, _, c₀) =>
      (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
  | _, _, _ => 0

private def partialRosterEquivPair :
    PartialRoster (Fin 2) (Fin 2) 1 ≃ Option (Option (Fin 2)) × Option (Option (Fin 2)) where
  toFun σ := (σ 0 0, σ 1 0)
  invFun p := pairToRoster p.1 p.2
  left_inv σ := by ext i d; fin_cases i <;> fin_cases d <;> rfl
  right_inv p := by ext <;> rfl

private theorem sum_partialRoster_witness {M : Type*} [AddCommMonoid M]
    (f : PartialRoster (Fin 2) (Fin 2) 1 → M) :
    ∑ σ : PartialRoster (Fin 2) (Fin 2) 1, f σ =
      ∑ a : Option (Option (Fin 2)), ∑ b : Option (Option (Fin 2)), f (pairToRoster a b) := by
  rw [Fintype.sum_equiv partialRosterEquivPair f (fun p => f (pairToRoster p.1 p.2))
    (fun σ => by
      have h : pairToRoster (partialRosterEquivPair σ).1 (partialRosterEquivPair σ).2 = σ :=
        partialRosterEquivPair.left_inv σ
      rw [h])]
  exact Fintype.sum_prod_type _

private theorem sum_gnsAction_witness {M : Type*} [AddCommMonoid M]
    (f : GNSAction (Fin 2) (Fin 2) 1 → M) :
    ∑ a : GNSAction (Fin 2) (Fin 2) 1, f a =
      ∑ c : Option (Fin 2), f (0, 0, c) + ∑ c : Option (Fin 2), f (1, 0, c) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Fintype.sum_prod_type]

private theorem gnsWitnessEdgeFlow_nonneg {M ρ : ℝ} (hρ : 0 < ρ)
    (hlt : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessCost x < M * ρ)
    (σ : PartialRoster (Fin 2) (Fin 2) 1) (a : GNSAction (Fin 2) (Fin 2) 1)
    (ha : a ∈ gnsWitnessDAG.validActions σ) :
    0 ≤ gnsWitnessEdgeFlow M ρ σ a := by
  have hmem : ∀ c₀ c₁ : Option (Fin 2),
      pairToRoster (some c₀) (some c₁) ∈ gnsWitnessDAG.sinks := by
    intro c₀ c₁
    change pairToRoster (some c₀) (some c₁) ∈ gnsSinks (fun _ => true)
    refine mem_gnsSinks.mpr ⟨fun i d => ?_, rfl⟩
    fin_cases i <;> fin_cases d <;> rfl
  have hposR : ∀ c₀ c₁ : Option (Fin 2),
      0 ≤ gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁))) := fun c₀ c₁ =>
    le_of_lt (gnsReward_pos_of_lt hρ (hlt _ (hmem c₀ c₁)))
  rcases a with ⟨i, d, c⟩
  fin_cases i <;> fin_cases d
  · cases h0 : σ 0 0 with
    | some _ => exfalso; have hva := (mem_gnsValidActions.mp ha).1; simp [h0] at hva
    | none =>
      cases h1 : σ 1 0 with
      | none =>
        simp only [gnsWitnessEdgeFlow, h0, h1]
        exact Finset.sum_nonneg fun c₁ _ => mul_nonneg (by norm_num) (hposR c c₁)
      | some c₁ =>
        simp only [gnsWitnessEdgeFlow, h0, h1]; exact mul_nonneg (by norm_num) (hposR c c₁)
  · cases h1 : σ 1 0 with
    | some _ => exfalso; have hva := (mem_gnsValidActions.mp ha).1; simp [h1] at hva
    | none =>
      cases h0 : σ 0 0 with
      | none =>
        simp only [gnsWitnessEdgeFlow, h0, h1]
        exact Finset.sum_nonneg fun c₀ _ => mul_nonneg (by norm_num) (hposR c₀ c)
      | some c₀ =>
        simp only [gnsWitnessEdgeFlow, h0, h1]; exact mul_nonneg (by norm_num) (hposR c₀ c)

private theorem sum_filter_validActions_witness {f : GNSAction (Fin 2) (Fin 2) 1 → ℝ}
    (σ : PartialRoster (Fin 2) (Fin 2) 1) :
    (∑ act ∈ gnsWitnessDAG.validActions σ, f act) =
      ∑ act : GNSAction (Fin 2) (Fin 2) 1,
        if act ∈ gnsValidActions (fun _ _ => true) σ then f act else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext act
  change (act ∈ gnsWitnessDAG.validActions σ) ↔
    (act ∈ Finset.univ.filter (fun act => act ∈ gnsValidActions (fun _ _ => true) σ))
  simp [gnsWitnessDAG, gnsScheduleDAG]

private theorem gnsWitness_inFlow_pair (M ρ : ℝ) (a b : Option (Option (Fin 2))) :
    inFlow gnsWitnessDAG (gnsWitnessEdgeFlow M ρ) (pairToRoster a b) =
      match a, b with
      | none, none => 0
      | some c₀, none =>
          ∑ c₁ : Option (Fin 2),
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
      | none, some c₁ =>
          ∑ c₀ : Option (Fin 2),
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
      | some c₀, some c₁ =>
          gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁))) := by
  rw [inFlow_apply, sum_partialRoster_witness]
  have hterm : ∀ a' b' : Option (Option (Fin 2)),
      (∑ act ∈ gnsWitnessDAG.validActions (pairToRoster a' b'),
        if gnsWitnessDAG.step (pairToRoster a' b') act = pairToRoster a b
        then gnsWitnessEdgeFlow M ρ (pairToRoster a' b') act else 0) =
      ∑ act : GNSAction (Fin 2) (Fin 2) 1,
        if act ∈ gnsValidActions (fun _ _ => true) (pairToRoster a' b') ∧
            gnsStep (pairToRoster a' b') act = pairToRoster a b
        then gnsWitnessEdgeFlow M ρ (pairToRoster a' b') act else 0 := by
    intro a' b'
    rw [sum_filter_validActions_witness]
    refine Finset.sum_congr rfl fun act _ => ?_
    by_cases hm : act ∈ gnsValidActions (fun _ _ => true) (pairToRoster a' b') <;> simp [hm]; rfl
  simp_rw [hterm, sum_gnsAction_witness]
  have hstep0 : ∀ a' b' : Option (Option (Fin 2)), ∀ c : Option (Fin 2),
      gnsStep (pairToRoster a' b') (0, 0, c) = pairToRoster (some c) b' := by
    intro a' b' c; ext i d; fin_cases i <;> fin_cases d <;> rfl
  have hstep1 : ∀ a' b' : Option (Option (Fin 2)), ∀ c : Option (Fin 2),
      gnsStep (pairToRoster a' b') (1, 0, c) = pairToRoster a' (some c) := by
    intro a' b' c; ext i d; fin_cases i <;> fin_cases d <;> rfl
  have hpair_eq : ∀ u₁ v₁ u₂ v₂ : Option (Option (Fin 2)),
      (pairToRoster u₁ v₁ = pairToRoster u₂ v₂) ↔ (u₁ = u₂ ∧ v₁ = v₂) := by
    intro u₁ v₁ u₂ v₂
    exact ⟨fun h => ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 1) 0⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hsum_opt : ∀ (f : Option (Option (Fin 2)) → ℝ),
      ∑ u : Option (Option (Fin 2)), f u =
        f none + (f (some none) + f (some (some 0)) + f (some (some 1))) := by
    intro f
    rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_two]
    ring
  cases a with
  | none =>
    cases b with
    | none =>
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
      simp [hstep0, hstep1, hpair_eq]
    | some c₁ =>
      have hzero : ∀ u v : Option (Option (Fin 2)),
          ((∑ c : Option (Fin 2),
              if (0, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (0, 0, c) = pairToRoster none (some c₁)
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (0, 0, c) else 0) +
            ∑ c : Option (Fin 2),
              if (1, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (1, 0, c) = pairToRoster none (some c₁)
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (1, 0, c) else 0) =
          if u = none ∧ v = none then
            ∑ c₀ : Option (Fin 2),
              (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
          else 0 := by
        intro u v
        rcases u with _ | u' <;> rcases v with _ | v'
        · simp only [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster,
            ↓reduceIte, reduceCtorEq, false_and, Finset.sum_const_zero, true_and, zero_add]
          rw [Finset.sum_eq_single c₁]
          · simp [gnsWitnessEdgeFlow, pairToRoster]
          · intro c _ hc; simp [hc]
          · intro hc; exact False.elim (hc (Finset.mem_univ c₁))
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
      simp_rw [hzero]
      rw [hsum_opt]
      simp_rw [hsum_opt]
      simp
  | some c₀ =>
    cases b with
    | none =>
      have hzero : ∀ u v : Option (Option (Fin 2)),
          ((∑ c : Option (Fin 2),
              if (0, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (0, 0, c) = pairToRoster (some c₀) none
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (0, 0, c) else 0) +
            ∑ c : Option (Fin 2),
              if (1, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (1, 0, c) = pairToRoster (some c₀) none
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (1, 0, c) else 0) =
          if u = none ∧ v = none then
            ∑ c₁ : Option (Fin 2),
              (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
          else 0 := by
        intro u v
        rcases u with _ | u' <;> rcases v with _ | v'
        · simp only [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster,
            ↓reduceIte, reduceCtorEq, and_false, Finset.sum_const_zero, true_and, add_zero]
          rw [Finset.sum_eq_single c₀]
          · simp [gnsWitnessEdgeFlow, pairToRoster]
          · intro c _ hc; simp [hc]
          · intro hc; exact False.elim (hc (Finset.mem_univ c₀))
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
      simp_rw [hzero]
      rw [hsum_opt]
      simp_rw [hsum_opt]
      simp
    | some c₁ =>
      have hzero : ∀ u v : Option (Option (Fin 2)),
          ((∑ c : Option (Fin 2),
              if (0, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (0, 0, c) = pairToRoster (some c₀) (some c₁)
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (0, 0, c) else 0) +
            ∑ c : Option (Fin 2),
              if (1, 0, c) ∈ gnsValidActions (fun _ _ => true) (pairToRoster u v) ∧
                  gnsStep (pairToRoster u v) (1, 0, c) = pairToRoster (some c₀) (some c₁)
              then gnsWitnessEdgeFlow M ρ (pairToRoster u v) (1, 0, c) else 0) =
          if u = none ∧ v = some c₁ then
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
          else if u = some c₀ ∧ v = none then
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
          else 0 := by
        intro u v
        rcases u with _ | u' <;> rcases v with _ | v'
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
        · simp only [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster,
            Option.some.injEq, ↓reduceIte, true_and, reduceCtorEq, false_and]
          have h2 : (∑ x : Option (Fin 2),
              if ((if (1 : Fin 2) = 0 then (none : Option (Option (Fin 2))) else some v') = none ∧
                True) ∧ False
              then gnsWitnessEdgeFlow M ρ (pairToRoster none (some v')) (1, 0, x) else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => False.elim h.2
          rw [h2, add_zero]
          by_cases hv : v' = c₁
          · subst hv
            rw [Finset.sum_eq_single c₀]
            · simp [gnsWitnessEdgeFlow, pairToRoster]
            · intro c _ hc; simp [hc]
            · intro hc; exact False.elim (hc (Finset.mem_univ c₀))
          · simp [hv]
        · simp only [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster,
            Option.some.injEq, ↓reduceIte, reduceCtorEq, false_and]
          rw [Finset.sum_const_zero, zero_add]
          by_cases hu : u' = c₀
          · subst hu
            rw [Finset.sum_eq_single c₁]
            · simp [gnsWitnessEdgeFlow, pairToRoster]
            · intro c _ hc; simp [hc]
            · intro hc; exact False.elim (hc (Finset.mem_univ c₁))
          · simp [hu]
        · simp [hstep0, hstep1, hpair_eq, mem_gnsValidActions, pairToRoster]
      simp_rw [hzero]
      rw [hsum_opt]
      simp_rw [hsum_opt]
      rcases c₀ with _ | c₀' <;> rcases c₁ with _ | c₁'
      · simp; ring
      · fin_cases c₁' <;> (simp; ring)
      · fin_cases c₀' <;> (simp; ring)
      · fin_cases c₀' <;> fin_cases c₁' <;> (simp; ring)

private theorem gnsWitness_nodeFlow_pair (M ρ : ℝ) (a b : Option (Option (Fin 2))) :
    nodeFlow gnsWitnessDAG (gnsWitnessEdgeFlow M ρ) (gnsWitnessReward M ρ) (pairToRoster a b) =
      match a, b with
      | none, none =>
          (∑ c₀ : Option (Fin 2), ∑ c₁ : Option (Fin 2),
              (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))) +
            (∑ c₁ : Option (Fin 2), ∑ c₀ : Option (Fin 2),
              (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁))))
      | some c₀, none =>
          ∑ c₁ : Option (Fin 2),
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
      | none, some c₁ =>
          ∑ c₀ : Option (Fin 2),
            (1 / 2 : ℝ) * gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁)))
      | some c₀, some c₁ =>
          gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁))) := by
  rw [nodeFlow_apply, sum_filter_validActions_witness, sum_gnsAction_witness]
  have hnot_sink : ∀ u v : Option (Option (Fin 2)),
      (u = none ∨ v = none) → pairToRoster u v ∉ gnsWitnessDAG.sinks := by
    intro u v huv hs
    have hcomp := (mem_gnsSinks.mp hs).1
    rcases huv with rfl | rfl
    · have := hcomp 0 0; simp [pairToRoster] at this
    · have := hcomp 1 0; simp [pairToRoster] at this
  cases a with
  | none =>
    cases b with
    | none =>
      have hr : gnsWitnessReward M ρ (pairToRoster none none) = 0 := by
        simp [gnsWitnessReward, hnot_sink none none (Or.inl rfl)]
      simp [hr, mem_gnsValidActions, pairToRoster, gnsWitnessEdgeFlow]
    | some c₁ =>
      have hr : gnsWitnessReward M ρ (pairToRoster none (some c₁)) = 0 := by
        simp [gnsWitnessReward, hnot_sink none (some c₁) (Or.inl rfl)]
      simp [hr, mem_gnsValidActions, pairToRoster, gnsWitnessEdgeFlow]
  | some c₀ =>
    cases b with
    | none =>
      have hr : gnsWitnessReward M ρ (pairToRoster (some c₀) none) = 0 := by
        simp [gnsWitnessReward, hnot_sink (some c₀) none (Or.inr rfl)]
      simp [hr, mem_gnsValidActions, pairToRoster, gnsWitnessEdgeFlow]
    | some c₁ =>
      have hs : pairToRoster (some c₀) (some c₁) ∈ gnsWitnessDAG.sinks := by
        refine mem_gnsSinks.mpr ⟨fun i d => ?_, rfl⟩
        fin_cases i <;> fin_cases d <;> rfl
      have hr : gnsWitnessReward M ρ (pairToRoster (some c₀) (some c₁)) =
          gnsReward M ρ (gnsWitnessCost (pairToRoster (some c₀) (some c₁))) := by
        simp [gnsWitnessReward, hs]
      simp [hr, mem_gnsValidActions, pairToRoster]

private theorem gnsWitness_flowConsistent {M ρ : ℝ} (hρ : 0 < ρ)
    (hlt : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessCost x < M * ρ) :
    GfnFlowCondition gnsWitnessDAG (gnsWitnessEdgeFlow M ρ) (gnsWitnessReward M ρ) := by
  refine gfnFlowCondition_iff.mpr ⟨gnsWitnessEdgeFlow_nonneg hρ hlt, ?_, ?_, ?_⟩
  · intro x hx
    simp only [gnsWitnessReward, hx, ↓reduceIte]
    exact le_of_lt (gnsReward_pos_of_lt hρ (hlt x hx))
  · intro s hs
    simp [gnsWitnessReward, hs]
  · intro σ hne
    have hEq : σ = pairToRoster (σ 0 0) (σ 1 0) := (partialRosterEquivPair.left_inv σ).symm
    rw [hEq, gnsWitness_inFlow_pair, gnsWitness_nodeFlow_pair]
    cases h0 : σ 0 0 with
    | none =>
      cases h1 : σ 1 0 with
      | none =>
        exfalso; apply hne; change σ = emptyPartialRoster
        ext i d; fin_cases i <;> fin_cases d <;> simp [h0, h1]
      | some _ => rfl
    | some _ =>
      cases h1 : σ 1 0 with
      | none => rfl
      | some _ => rfl

/-- Optimal concrete roster in the GNS witness: Nurse 0 works shift `0` (`AM`), Nurse 1 is off. -/
def witnessBestRoster : PartialRoster (Fin 2) (Fin 2) 1 :=
  pairToRoster (some (some 0)) (some none)

/-- All-off concrete roster in the GNS witness: both nurses off-duty. -/
def witnessEmptyRoster : PartialRoster (Fin 2) (Fin 2) 1 :=
  pairToRoster (some none) (some none)

private theorem witnessBestRoster_cost : gnsWitnessCost witnessBestRoster = 1 := by
  simp [gnsWitnessCost, model2Obj_def, gnsWitnessDetInst, gnsWitnessToModel2,
    witnessBestRoster, pairToRoster]

private theorem witnessEmptyRoster_cost : gnsWitnessCost witnessEmptyRoster = 2 := by
  simp [gnsWitnessCost, model2Obj_def, gnsWitnessDetInst, gnsWitnessToModel2,
    witnessEmptyRoster, pairToRoster]

private theorem gnsWitnessCost_bound (σ : PartialRoster (Fin 2) (Fin 2) 1) :
    gnsWitnessCost σ < 15 := by
  have hEq : σ = pairToRoster (σ 0 0) (σ 1 0) := (partialRosterEquivPair.left_inv σ).symm
  rw [hEq, gnsWitnessCost, model2Obj_def]
  simp only [gnsWitnessDetInst, gnsWitnessToModel2, Fin.sum_univ_two, Fin.sum_univ_one,
    TimeSlot.sum_univ, pairToRoster, Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0),
    Finset.sum_empty, mul_zero, add_zero, CharP.cast_eq_zero, one_mul]
  rcases σ 0 0 with _ | (_ | s0) <;> rcases σ 1 0 with _ | (_ | s1)
  · norm_num
  · norm_num
  · fin_cases s1 <;> norm_num
  · norm_num
  · norm_num
  · fin_cases s1 <;> norm_num
  · fin_cases s0 <;> norm_num
  · fin_cases s0 <;> norm_num
  · fin_cases s0 <;> fin_cases s1 <;> norm_num

private theorem gnsWitnessBestRoster_model2_feasible :
    Model2Feasible gnsWitnessDetInst (gnsWitnessToModel2 witnessBestRoster) := by
  have hcov : ∀ d : Fin 1, ∀ j : TimeSlot,
      (∑ i : Fin 2, ∑ s ∈ gnsWitnessDetInst.prefShiftsInSlot i j,
        (gnsWitnessToModel2 witnessBestRoster).x i d s) +
      (gnsWitnessToModel2 witnessBestRoster).qUnder j d =
      (match j with | .am => 1 | .pm => 0 | .night => 0) +
      (gnsWitnessToModel2 witnessBestRoster).qOver j d := by decide
  refine ⟨?_, fun i d s _ => ?_⟩
  · refine
      { max_nurses := by decide, single_assignment := by decide, work_hours := fun i => ?_,
        work_policy_count := by decide, work_policy_slot := by decide, no_night_off_am := by decide,
        no_night_day := by decide, min_rest_per_week := by decide, max_consec_work := by decide,
        demand_coverage := fun d j => ?_, weekend_work := by decide,
        undesired_off_am := by decide, undesired_weekend_nights := by decide,
        undesired_off_work_off := by decide, violation_count := by decide, beta_bin := by decide,
        x_bin := by decide, y_bin := by decide, v_bin := by decide, p2_bin := by decide,
        p3_bin := by decide, p4_bin := by decide }
    · fin_cases i <;>
        simp [gnsWitnessDetInst, gnsWitnessToModel2, witnessBestRoster, pairToRoster];
        norm_num
    · have hc := congrArg (Nat.cast : ℕ → ℝ) (hcov d j)
      simp only [Nat.cast_add, Nat.cast_sum] at hc
      cases j <;> simp [gnsWitnessDetInst] at hc ⊢ <;> linarith
  · exact (binary_request_linearization_iff (by fin_cases i <;> decide)
      (by fin_cases i <;> fin_cases d <;> fin_cases s <;> decide)).mpr
      (by fin_cases i <;> fin_cases d <;> fin_cases s <;> decide)

/-- **Non-degenerate concrete GNS witness**: exhibits the 2-nurse, 1-day, 2-shift GNS DAG
(`gnsWitnessDAG`) backed by `DeterministicInstance` (`Model2Feasible` on `witnessBestRoster`)
and `model2Obj`, verifying non-bijective diamond trajectories, flow conservation,
reward-proportional visitation, Trajectory Balance, strict preference for the lower-cost schedule
`witnessBestRoster` (`cost = 1`) over `witnessEmptyRoster` (`cost = 2`), and strict temperature
monotonicity (`ρ₁ = 1 < ρ₂ = 2` with `M = 15`). -/
theorem exists_nondegenerate_gns_witness :
    let G := gnsWitnessDAG
    let R₁ := gnsWitnessReward 15 1
    let R₂ := gnsWitnessReward 15 2
    let F₁ := gnsWitnessEdgeFlow 15 1
    let F₂ := gnsWitnessEdgeFlow 15 2
    Model2Feasible gnsWitnessDetInst (gnsWitnessToModel2 witnessBestRoster) ∧
    GfnFlowCondition G F₁ R₁ ∧
    GfnFlowCondition G F₂ R₂ ∧
    (∃ τ₁ τ₂ : CompleteTrajectory G, τ₁ ≠ τ₂ ∧ τ₁.sink = τ₂.sink) ∧
    (∀ x ∈ G.sinks, visitProb G F₁ R₁ x = R₁ x / ∑ x' ∈ G.sinks, R₁ x') ∧
    SatisfiesTrajectoryBalance G R₁ (nodeFlow G F₁ R₁ G.source)
      (forwardPolicy G F₁ R₁) (backwardPolicy G F₁ R₁) ∧
    witnessBestRoster ∈ G.sinks ∧ witnessEmptyRoster ∈ G.sinks ∧
    gnsWitnessCost witnessBestRoster < gnsWitnessCost witnessEmptyRoster ∧
    visitProb G F₁ R₁ witnessEmptyRoster < visitProb G F₁ R₁ witnessBestRoster ∧
    visitProb G F₂ R₂ witnessBestRoster / visitProb G F₂ R₂ witnessEmptyRoster <
      visitProb G F₁ R₁ witnessBestRoster / visitProb G F₁ R₁ witnessEmptyRoster := by
  dsimp only
  have hlt1 : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessCost x < 15 * 1 := fun x _ => by
    linarith [gnsWitnessCost_bound x]
  have hlt2 : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessCost x < 15 * 2 := fun x _ => by
    linarith [gnsWitnessCost_bound x]
  have hfc1 := gnsWitness_flowConsistent (M := 15) (ρ := 1) (by norm_num) hlt1
  have hfc2 := gnsWitness_flowConsistent (M := 15) (ρ := 2) (by norm_num) hlt2
  have hbest_mem : witnessBestRoster ∈ gnsWitnessDAG.sinks := by
    refine mem_gnsSinks.mpr ⟨fun i d => ?_, rfl⟩
    fin_cases i <;> fin_cases d <;> rfl
  have hempty_mem : witnessEmptyRoster ∈ gnsWitnessDAG.sinks := by
    refine mem_gnsSinks.mpr ⟨fun i d => ?_, rfl⟩
    fin_cases i <;> fin_cases d <;> rfl
  have hsum1 : 0 < ∑ x' ∈ gnsWitnessDAG.sinks, gnsWitnessReward 15 1 x' :=
    Finset.sum_pos (fun x hx => by
      simp only [gnsWitnessReward, hx, ↓reduceIte]
      exact gnsReward_pos_of_lt (by norm_num) (hlt1 x hx)) ⟨witnessBestRoster, hbest_mem⟩
  have hsum2 : 0 < ∑ x' ∈ gnsWitnessDAG.sinks, gnsWitnessReward 15 2 x' :=
    Finset.sum_pos (fun x hx => by
      simp only [gnsWitnessReward, hx, ↓reduceIte]
      exact gnsReward_pos_of_lt (by norm_num) (hlt2 x hx)) ⟨witnessBestRoster, hbest_mem⟩
  have hcost_lt : gnsWitnessCost witnessBestRoster < gnsWitnessCost witnessEmptyRoster := by
    rw [witnessBestRoster_cost, witnessEmptyRoster_cost]; norm_num
  have hR1 : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessReward 15 1 x =
      gnsReward 15 1 (gnsWitnessCost x) :=
    fun x hx => by simp [gnsWitnessReward, hx]
  have hR2 : ∀ x ∈ gnsWitnessDAG.sinks, gnsWitnessReward 15 2 x =
      gnsReward 15 2 (gnsWitnessCost x) :=
    fun x hx => by simp [gnsWitnessReward, hx]
  have hnonbij : ∃ τ₁ τ₂ : CompleteTrajectory gnsWitnessDAG, τ₁ ≠ τ₂ ∧ τ₁.sink = τ₂.sink :=
    gnsScheduleDAG_nonbijective (I := Fin 2) (S := Fin 2) (numDays := 1) (fun _ => true)
      (by simp) rfl
  refine ⟨gnsWitnessBestRoster_model2_feasible, hfc1, hfc2, hnonbij,
    fun x hx => gfn_visitProb_eq_reward_div_sum hfc1 hsum1 hx,
    gfn_trajBalance_of_flowCondition hfc1,
    hbest_mem, hempty_mem, hcost_lt,
    gns_sampling_strictly_prefers_lower_cost hfc1 (by norm_num) hR1 hsum1 hbest_mem hempty_mem
      hcost_lt,
    gns_temperature_visitProb_ratio_mono (by norm_num) (by norm_num) (by norm_num) hfc1 hfc2
      hR1 hR2 hsum1 hsum2 hbest_mem hempty_mem hcost_lt (hlt1 _ hempty_mem)⟩

end ConcreteGNSWitness

end Papers.arxiv_2505_22124
