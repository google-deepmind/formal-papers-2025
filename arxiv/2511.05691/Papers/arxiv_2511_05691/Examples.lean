module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05691.InLayers
public import Papers.arxiv_2511_05691.Monotonicity
public import Papers.arxiv_2511_05691.TimeVarying

import Papers.arxiv_2511_05691.DagLayers

/-!
# Five-Organization Surety Network Example and Intended-Domain Non-Vacuity Witnesses

This module formalizes the five-organization contracting network example and concrete
intended-domain witnesses illustrating joint satisfiability and hypothesis sharpness in
`arXiv:2511.05691v2`:

1. **Five-organization network (`ExampleNode`, `exampleContractAmount`, `exampleNetwork`)**:
   raw contract amounts, incoming share normalizations, node roles, acyclicity, path depth `2`,
   in-layers `Δ_in^1 = {A, B, C}`, `Δ_in^2 = {A, B}`, `Δ_in^3 = ∅`, strict neighbor-risk dominance
   (`δ = 11 / 5`), limiting failure probabilities `[1/5, 1/10, 31/400, 31/400, 1721/20000]`, exact
   stationary joint failure mass `10199 / 200000` of pure obligees `D` and `E`, and strict
   positive default correlation across all eight failure states where `D` and `E` both fail.
2. **Intended-domain non-vacuity and sharpness witnesses**: `cyclicNetwork`,
   `reverseExampleNetwork`, `partialAmplificationNetwork`, and `nonconstTimeVaryingNetwork`.

## Source correspondence

- `parts/preliminary.tex` (`\label{fig:example}`,
  `\label{ex:risk_propagation}`, lines 35–51) and `figures/example_network.tex`.
- `parts/mean_field_analysis.tex`
  (`\label{fig:example_mean_failure}`, lines 45–54) and `figures/mean_example.tex`.
- `parts/stochastic_process.tex`
  (`\label{fig:toy_stationary_dist}`, lines 3–9, 20).
- `parts/app_mean_field_proofs.tex`
  (`\label{cor:reverse_mean_monotonicity}`, lines 155–162).
- `parts/app_stochastic_process_proofs.tex`
  (`\label{ass:no_immediate_flip}`, `\label{ass:alpha_uniform_bound}`, lines 129–153).
- `parts/app_simulations.tex`
  (`\label{app:simulations_network_construction}`, `\label{app:sims_not_satisfying_assumption}`,
  lines 9–13, 60–100).

-/

public section

namespace Papers.arxiv_2511_05691

open Finset Matrix
open scoped Matrix.Norms.Operator NNReal

/-! ### 1. Five-Organization Surety Network -/

/-- Node labels for the five-organization network (`A, B` pure principals, `C` intermediary,
`D, E` pure obligees). -/
inductive ExampleNode | A | B | C | D | E deriving DecidableEq, Repr

instance instFintypeExampleNode : Fintype ExampleNode where
  elems := {.A, .B, .C, .D, .E}
  complete x := by cases x <;> decide
instance instInhabitedExampleNode : Inhabited ExampleNode := ⟨.A⟩

/-- The five-organization contracting network has five nodes. -/
theorem card_exampleNode : Fintype.card ExampleNode = 5 := by decide

private lemma forall_exampleNode {P : ExampleNode → Prop} :
    (∀ j : ExampleNode, P j) ↔ P .A ∧ P .B ∧ P .C ∧ P .D ∧ P .E :=
  ⟨fun h ↦ ⟨h .A, h .B, h .C, h .D, h .E⟩,
    fun ⟨hA, hB, hC, hD, hE⟩ j ↦ by cases j <;> assumption⟩
private lemma inEmpty_of_weight {V : Type*} (W : Matrix V V ℝ) (i : V) :
    (Digraph.mk fun j k ↦ 0 < W k j).inNeighborSet i = ∅ ↔ ∀ j : V, ¬ 0 < W i j := by
  simp [Digraph.inNeighborSet_def, Set.eq_empty_iff_forall_notMem]
private lemma outEmpty_of_weight {V : Type*} (W : Matrix V V ℝ) (i : V) :
    (Digraph.mk fun j k ↦ 0 < W k j).outNeighborSet i = ∅ ↔ ∀ k : V, ¬ 0 < W k i := by
  simp [Digraph.outNeighborSet_def, Set.eq_empty_iff_forall_notMem]

noncomputable section

/-- Bonded contract dollar amounts (in millions USD) from principal `j` to obligee `i`. -/
def exampleContractAmount : ExampleNode → ExampleNode → ℝ
  | .C, .A => 21 / 10 | .C, .B => 14 / 10 | .D, .C => 7 / 10
  | .E, .C => 28 / 10 | .E, .B => 17 / 10 | _, _ => 0

/-- Normalized incoming contract share of principal `A` in obligee `C`'s portfolio is `3 / 5`. -/
theorem exampleContractAmount_C_A_norm : exampleContractAmount .C .A /
    (exampleContractAmount .C .A + exampleContractAmount .C .B) = 3 / 5 := by
  norm_num [exampleContractAmount]
/-- Normalized incoming contract share of principal `B` in obligee `C`'s portfolio is `2 / 5`. -/
theorem exampleContractAmount_C_B_norm : exampleContractAmount .C .B /
    (exampleContractAmount .C .A + exampleContractAmount .C .B) = 2 / 5 := by
  norm_num [exampleContractAmount]
/-- Normalized incoming contract share of sole principal `C` in obligee `D`'s portfolio is `1`. -/
theorem exampleContractAmount_D_C_norm :
    exampleContractAmount .D .C / exampleContractAmount .D .C = 1 := by
  norm_num [exampleContractAmount]
/-- Normalized incoming share of principal `C` in obligee `E`'s dollar portfolio is `28 / 45`. -/
theorem exampleContractAmount_E_C_norm : exampleContractAmount .E .C /
    (exampleContractAmount .E .C + exampleContractAmount .E .B) = 28 / 45 := by
  norm_num [exampleContractAmount]
/-- Normalized incoming share of principal `B` in obligee `E`'s dollar portfolio is `17 / 45`. -/
theorem exampleContractAmount_E_B_norm : exampleContractAmount .E .B /
    (exampleContractAmount .E .C + exampleContractAmount .E .B) = 17 / 45 := by
  norm_num [exampleContractAmount]

private def exampleWeight : Matrix ExampleNode ExampleNode ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | .C, .A => 3 / 5 | .C, .B => 2 / 5 | .D, .C => 1
    | .E, .C => 31 / 50 | .E, .B => 19 / 50 | _, _ => 0
private def exampleRisk : ExampleNode → ℝ
  | .A => 1 / 5 | .B => 1 / 10 | .C => 1 / 20 | .D | .E => 0
private def exampleExposure : ExampleNode → ℝ
  | .A | .B => 0 | .C => 1 / 4 | .D | .E => 1
private def exampleLoss : ExampleNode → ℝ | .A | .B | .C => 1 | .D | .E => 0
private lemma exampleInEmpty_iff (i : ExampleNode) :
    (Digraph.mk fun j k ↦ 0 < exampleWeight k j).inNeighborSet i = ∅ ↔ i = .A ∨ i = .B := by
  rw [inEmpty_of_weight, forall_exampleNode]; cases i <;> norm_num [exampleWeight]
private lemma exampleOutEmpty_iff (i : ExampleNode) :
    (Digraph.mk fun j k ↦ 0 < exampleWeight k j).outNeighborSet i = ∅ ↔ i = .D ∨ i = .E := by
  rw [outEmpty_of_weight, forall_exampleNode]; cases i <;> norm_num [exampleWeight]

/-- Five-organization surety contractor network with normalized weights `(C, A) = 3 / 5`,
`(C, B) = 2 / 5`, `(D, C) = 1`, `(E, C) = 31 / 50`, `(E, B) = 19 / 50`, risks
`[1/5, 1/10, 1/20, 0, 0]`, exposures `[0, 0, 1/4, 1, 1]`, and unit principal losses. -/
def exampleNetwork : ContractorNetwork ExampleNode where
  digraph := ⟨fun j i ↦ 0 < exampleWeight i j⟩
  weight := exampleWeight
  risk := exampleRisk
  exposure := exampleExposure
  loss := exampleLoss
  adj_iff_weight_pos _ _ := Iff.rfl
  weight_nonneg i j := by cases i <;> cases j <;> norm_num [exampleWeight]
  rowSum_weight_le_one i := by
    change ∑ j ∈ ({.A, .B, .C, .D, .E} : Finset ExampleNode), exampleWeight i j ≤ 1
    cases i <;> norm_num [exampleWeight]
  exposure_eq_zero_of_purePrincipal i hi := by
    rcases (exampleInEmpty_iff i).mp hi with rfl | rfl <;> rfl
  rowSum_weight_eq_one_of_pureObligee i hi := by
    change ∑ j ∈ ({.A, .B, .C, .D, .E} : Finset ExampleNode), exampleWeight i j = 1
    rcases (exampleOutEmpty_iff i).mp hi with rfl | rfl <;> norm_num [exampleWeight]
  exposure_eq_one_of_pureObligee i hi := by
    rcases (exampleOutEmpty_iff i).mp hi with rfl | rfl <;> rfl
  risk_eq_zero_of_pureObligee i hi := by
    rcases (exampleOutEmpty_iff i).mp hi with rfl | rfl <;> rfl
  loss_eq_zero_of_pureObligee i hi := by
    rcases (exampleOutEmpty_iff i).mp hi with rfl | rfl <;> rfl
  risk_pos_of_not_pureObligee i hi := by
    rw [ne_eq, exampleOutEmpty_iff] at hi; cases i <;> simp_all [exampleRisk]
  risk_lt_one_of_not_pureObligee i hi := by
    rw [ne_eq, exampleOutEmpty_iff] at hi; cases i <;> simp_all [exampleRisk] <;> norm_num
  exposure_pos_of_intermediary i hin hout := by
    rw [ne_eq, exampleInEmpty_iff] at hin; rw [ne_eq, exampleOutEmpty_iff] at hout
    cases i <;> simp_all [exampleExposure]
  exposure_lt_one_of_intermediary i hin hout := by
    rw [ne_eq, exampleInEmpty_iff] at hin; rw [ne_eq, exampleOutEmpty_iff] at hout
    cases i <;> simp_all [exampleExposure]; norm_num
  loss_nonneg i := by cases i <;> norm_num [exampleLoss]

@[simp] private lemma exampleNetwork_digraph :
    exampleNetwork.digraph = ⟨fun j i ↦ 0 < exampleWeight i j⟩ := rfl
@[simp] private lemma exampleNetwork_weight : exampleNetwork.weight = exampleWeight := rfl
@[simp] private lemma exampleNetwork_risk : exampleNetwork.risk = exampleRisk := rfl
@[simp] private lemma exampleNetwork_exposure : exampleNetwork.exposure = exampleExposure := rfl
private lemma isIntermediary_exampleNetwork_iff (i : ExampleNode) :
    exampleNetwork.IsIntermediary i ↔ i = .C := by
  rw [exampleNetwork.isIntermediary_iff, exampleNetwork_digraph,
    ne_eq, exampleInEmpty_iff, ne_eq, exampleOutEmpty_iff]
  cases i <;> decide
private lemma inNeighborFinset_exampleNetwork (i : ExampleNode) :
    exampleNetwork.inNeighborFinset i = match i with
      | .A | .B => ∅ | .C => {.A, .B} | .D => {.C} | .E => {.B, .C} := by
  ext j; rw [exampleNetwork.mem_inNeighborFinset, exampleNetwork_digraph]
  cases i <;> cases j <;> norm_num [exampleWeight]

/-- Organization `A` is a pure principal in `exampleNetwork`. -/
theorem isPurePrincipal_exampleNetwork_A : exampleNetwork.IsPurePrincipal .A :=
  exampleNetwork.isPurePrincipal_iff.mpr ((exampleInEmpty_iff .A).mpr (Or.inl rfl))
/-- Organization `B` is a pure principal in `exampleNetwork`. -/
theorem isPurePrincipal_exampleNetwork_B : exampleNetwork.IsPurePrincipal .B :=
  exampleNetwork.isPurePrincipal_iff.mpr ((exampleInEmpty_iff .B).mpr (Or.inr rfl))
/-- Organization `C` is an intermediary in `exampleNetwork`. -/
theorem isIntermediary_exampleNetwork_C : exampleNetwork.IsIntermediary .C :=
  (isIntermediary_exampleNetwork_iff .C).mpr rfl
/-- Organization `D` is a pure obligee in `exampleNetwork`. -/
theorem isPureObligee_exampleNetwork_D : exampleNetwork.IsPureObligee .D :=
  exampleNetwork.isPureObligee_iff.mpr ((exampleOutEmpty_iff .D).mpr (Or.inl rfl))
/-- Organization `E` is a pure obligee in `exampleNetwork`. -/
theorem isPureObligee_exampleNetwork_E : exampleNetwork.IsPureObligee .E :=
  exampleNetwork.isPureObligee_iff.mpr ((exampleOutEmpty_iff .E).mpr (Or.inr rfl))

/-! ### 2. DAG Structure, Path Depth, and Topological In-Layers -/

private def exampleRank : ExampleNode → ℕ | .A | .B => 0 | .C => 1 | .D | .E => 2
private lemma arrowWalk_length_add_exampleRank_le {u v : ExampleNode}
    (p : TauCeti.ArrowWalk exampleNetwork.digraph.AdjHom u v) :
    p.length + exampleRank u ≤ exampleRank v := by
  induction p with
  | nil => exact Nat.zero_add _ ▸ le_rfl
  | @cons y z q e ih =>
    have hadj : 0 < exampleWeight z y := e.1
    have he : exampleRank y < exampleRank z := by
      cases y <;> cases z <;> revert hadj <;> norm_num [exampleWeight, exampleRank]
    change TauCeti.ArrowWalk.length q + 1 + exampleRank u ≤ _; omega

/-- The five-organization contracting digraph is directed acyclic. -/
theorem isAcyclic_exampleNetwork : exampleNetwork.digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro v p; have := arrowWalk_length_add_exampleRank_le p; omega

/-- The maximum simple directed path length of `exampleNetwork` equals `2`. -/
theorem maxPathLength_exampleNetwork : exampleNetwork.maxPathLength = 2 := by
  rw [exampleNetwork.maxPathLength_def]; apply le_antisymm
  · obtain ⟨u, v, p, _, hp⟩ := exists_isPath_length_eq_maxPathLength exampleNetwork.digraph
    rw [← hp]; have := arrowWalk_length_add_exampleRank_le p
    have hv : exampleRank v ≤ 2 := by cases v <;> decide
    omega
  · have eAC : exampleNetwork.digraph.AdjHom .A .C := ⟨by norm_num [exampleWeight]⟩
    have eCD : exampleNetwork.digraph.AdjHom .C .D := ⟨by norm_num [exampleWeight]⟩
    let p : TauCeti.ArrowWalk exampleNetwork.digraph.AdjHom .A .D :=
      ((TauCeti.ArrowWalk.nil (Q := exampleNetwork.digraph.AdjHom) .A).cons eAC).cons eCD
    exact length_le_maxPathLength_of_isPath (isAcyclic_exampleNetwork.isPath_arrowWalk p)

/-- The first in-neighbor topological layer of `exampleNetwork` consists of `{A, B, C}`. -/
theorem inLayerFinset_exampleNetwork_one : exampleNetwork.inLayerFinset 1 = {.A, .B, .C} := by
  ext j; rw [exampleNetwork.mem_inLayerFinset, exampleNetwork.mem_inLayerSet_one_iff_isPrincipal,
    exampleNetwork.isPrincipal_iff, exampleNetwork_digraph, ne_eq, exampleOutEmpty_iff]
  cases j <;> decide

/-- The second in-neighbor topological layer of `exampleNetwork` consists of `{A, B}`. -/
theorem inLayerFinset_exampleNetwork_two : exampleNetwork.inLayerFinset 2 = {.A, .B} := by
  rw [exampleNetwork.inLayerFinset_succ 1, inLayerFinset_exampleNetwork_one]
  ext j; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun hj ↦ ⟨.C, Or.inr (Or.inr rfl),
    by rwa [inNeighborFinset_exampleNetwork, Finset.mem_insert, Finset.mem_singleton]⟩⟩
  rintro ⟨i, rfl | rfl | rfl, hj⟩
  · rw [inNeighborFinset_exampleNetwork] at hj; exact (Finset.notMem_empty _ hj).elim
  · rw [inNeighborFinset_exampleNetwork] at hj; exact (Finset.notMem_empty _ hj).elim
  · rwa [inNeighborFinset_exampleNetwork, Finset.mem_insert, Finset.mem_singleton] at hj

/-- The third in-neighbor topological layer of `exampleNetwork` is empty. -/
theorem inLayerFinset_exampleNetwork_three : exampleNetwork.inLayerFinset 3 = ∅ :=
  exampleNetwork.inLayerFinset_eq_empty_of_gt_maxPathLength isAcyclic_exampleNetwork
    (by simp [maxPathLength_exampleNetwork])

/-! ### 3. Neighbor-Risk Dominance and Exact Steady-State Failure Probabilities -/

/-- Strict neighbor-risk dominance holds on `exampleNetwork` with relative margin `11 / 5`. -/
theorem hasStrictlyLargerNeighborRisk_exampleNetwork :
    exampleNetwork.HasStrictlyLargerNeighborRisk (11 / 5) := by
  rw [exampleNetwork.hasStrictlyLargerNeighborRisk_iff]; refine ⟨by norm_num, fun i hi ↦ ?_⟩
  rcases (isIntermediary_exampleNetwork_iff i).mp hi with rfl
  rw [inNeighborFinset_exampleNetwork]; simp [exampleWeight, exampleRisk]; norm_num

/-- Neighbor-risk dominance holds across all intermediaries of `exampleNetwork`. -/
theorem hasLargerNeighborRisk_exampleNetwork : exampleNetwork.HasLargerNeighborRisk :=
  hasStrictlyLargerNeighborRisk_exampleNetwork.hasLargerNeighborRisk

/-- Limiting failure probability of pure principal `A` in `exampleNetwork` equals `1 / 5`. -/
theorem limitMeanProb_exampleNetwork_A : exampleNetwork.limitMeanProb .A = 1 / 5 :=
  exampleNetwork.limitMeanProb_eq_risk_of_isPurePrincipal isPurePrincipal_exampleNetwork_A
/-- Limiting failure probability of pure principal `B` in `exampleNetwork` equals `1 / 10`. -/
theorem limitMeanProb_exampleNetwork_B : exampleNetwork.limitMeanProb .B = 1 / 10 :=
  exampleNetwork.limitMeanProb_eq_risk_of_isPurePrincipal isPurePrincipal_exampleNetwork_B
/-- Limiting failure probability of intermediary `C` in `exampleNetwork` equals `31 / 400`. -/
theorem limitMeanProb_exampleNetwork_C : exampleNetwork.limitMeanProb .C = 31 / 400 := by
  rw [exampleNetwork.limitMeanProb_fixed_point .C, inNeighborFinset_exampleNetwork]
  simp [exampleExposure, exampleRisk, exampleWeight,
    limitMeanProb_exampleNetwork_A, limitMeanProb_exampleNetwork_B]; norm_num
/-- Limiting failure probability of pure obligee `D` in `exampleNetwork` equals `31 / 400`. -/
theorem limitMeanProb_exampleNetwork_D : exampleNetwork.limitMeanProb .D = 31 / 400 := by
  rw [exampleNetwork.limitMeanProb_eq_sum_of_isPureObligee isPureObligee_exampleNetwork_D,
    inNeighborFinset_exampleNetwork]
  simp [exampleWeight, limitMeanProb_exampleNetwork_C]
/-- Limiting failure probability of pure obligee `E` in `exampleNetwork` equals `1721 / 20000`. -/
theorem limitMeanProb_exampleNetwork_E : exampleNetwork.limitMeanProb .E = 1721 / 20000 := by
  rw [exampleNetwork.limitMeanProb_eq_sum_of_isPureObligee isPureObligee_exampleNetwork_E,
    inNeighborFinset_exampleNetwork]
  simp [exampleWeight, limitMeanProb_exampleNetwork_B, limitMeanProb_exampleNetwork_C]; norm_num

/-! ### 4. Exact Stationary Distribution and Positive Default Correlation -/

private def mkExampleState (a b c d e : Bool) : ExampleNode → Bool
  | .A => a | .B => b | .C => c | .D => d | .E => e
private def exampleStateEquiv :
    (ExampleNode → Bool) ≃ Bool × Bool × Bool × Bool × Bool where
  toFun x := (x .A, x .B, x .C, x .D, x .E)
  invFun p := mkExampleState p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  left_inv x := by ext i; cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d, e⟩; rfl
private lemma sum_exampleState (f : (ExampleNode → Bool) → ℝ) :
    (∑ x : ExampleNode → Bool, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
      f (mkExampleState a b c d e) := by
  rw [← Equiv.sum_comp exampleStateEquiv.symm]; simp only [Fintype.sum_prod_type]; rfl
private lemma prod_exampleNode (g : ExampleNode → ℝ) :
    (∏ i : ExampleNode, g i) = g .A * g .B * g .C * g .D * g .E := by
  change (∏ i ∈ ({.A, .B, .C, .D, .E} : Finset ExampleNode), g i) = _; simp [mul_assoc]
private def exCProb (a b : Bool) : ℝ :=
  3 / 80 + 3 / 20 * (if a then 1 else 0) + 1 / 10 * (if b then 1 else 0)
private def exEProb (b c : Bool) : ℝ :=
  19 / 50 * (if b then 1 else 0) + 31 / 50 * (if c then 1 else 0)
private lemma condFailProb_mkExampleState (a b c d e : Bool) :
    (exampleNetwork.condFailProb (mkExampleState a b c d e) .A = 1 / 5) ∧
      (exampleNetwork.condFailProb (mkExampleState a b c d e) .B = 1 / 10) ∧
      (exampleNetwork.condFailProb (mkExampleState a b c d e) .C = exCProb a b) ∧
      (exampleNetwork.condFailProb (mkExampleState a b c d e) .D = if c then 1 else 0) ∧
      (exampleNetwork.condFailProb (mkExampleState a b c d e) .E = exEProb b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [exampleNetwork.condFailProb_def, inNeighborFinset_exampleNetwork]
    cases a <;> cases b <;> cases c <;>
      norm_num [exampleExposure, exampleRisk, exampleWeight, mkExampleState, exCProb, exEProb]
private lemma sum_stateDist_one_obligee (a b c : Bool) :
    (∑ d : Bool, ∑ e : Bool, exampleNetwork.stateDist 1 (mkExampleState a b c d e)) =
      bernoulliMass (1 / 5) a * bernoulliMass (1 / 10) b * bernoulliMass (31 / 400) c := by
  have hstep (d e : Bool) : exampleNetwork.stateDist 1 (mkExampleState a b c d e) =
      ∑ a₀ : Bool, ∑ b₀ : Bool, ∑ c₀ : Bool, ∑ d₀ : Bool, ∑ e₀ : Bool,
        exampleNetwork.initDist (mkExampleState a₀ b₀ c₀ d₀ e₀) *
          exampleNetwork.transitionMatrix (mkExampleState a₀ b₀ c₀ d₀ e₀)
            (mkExampleState a b c d e) := by
    rw [exampleNetwork.stateDist_succ 0, exampleNetwork.stateDist_zero]
    simp only [Matrix.vecMul, dotProduct]; exact sum_exampleState _
  simp_rw [hstep]
  cases a <;> cases b <;> cases c <;>
    simp only [Fintype.sum_bool, ContractorNetwork.initDist_apply,
      ContractorNetwork.transitionMatrix_apply, prod_exampleNode, mkExampleState,
      (condFailProb_mkExampleState _ _ _ _ _).1, (condFailProb_mkExampleState _ _ _ _ _).2.1,
      (condFailProb_mkExampleState _ _ _ _ _).2.2.1,
      (condFailProb_mkExampleState _ _ _ _ _).2.2.2.1,
      (condFailProb_mkExampleState _ _ _ _ _).2.2.2.2,
      bernoulliMass_true, bernoulliMass_false, exampleNetwork_risk] <;>
    norm_num [exampleRisk, exCProb, exEProb]

/-- On `exampleNetwork`, the time-`2` failure distribution equals `stationaryDist`. -/
theorem stateDist_two_eq_stationaryDist_exampleNetwork :
    exampleNetwork.stateDist 2 = exampleNetwork.stationaryDist :=
  funext (exampleNetwork.stateDist_eq_stationaryDist_of_isAcyclic isAcyclic_exampleNetwork
    (by simp [maxPathLength_exampleNetwork]))

private lemma stationaryDist_exampleNetwork_eq (x : ExampleNode → Bool) :
    exampleNetwork.stationaryDist x =
      bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B) *
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          bernoulliMass (1 / 5) a * bernoulliMass (1 / 10) b * bernoulliMass (31 / 400) c *
            bernoulliMass (exCProb a b) (x .C) *
            bernoulliMass (if c then 1 else 0) (x .D) * bernoulliMass (exEProb b c) (x .E) := by
  rw [← stateDist_two_eq_stationaryDist_exampleNetwork, exampleNetwork.stateDist_succ 1]
  simp only [Matrix.vecMul, dotProduct]; rw [sum_exampleState]
  have htr (a b c d e : Bool) :
      exampleNetwork.transitionMatrix (mkExampleState a b c d e) x =
        (bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B)) *
          (bernoulliMass (exCProb a b) (x .C) * bernoulliMass (if c then 1 else 0) (x .D) *
            bernoulliMass (exEProb b c) (x .E)) := by
    obtain ⟨hA, hB, hC, hD, hE⟩ := condFailProb_mkExampleState a b c d e
    rw [ContractorNetwork.transitionMatrix_apply, prod_exampleNode, hA, hB, hC, hD, hE]; ring
  simp_rw [htr, ← Finset.sum_mul, sum_stateDist_one_obligee, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- Stationary joint failure probability of pure obligees `D` and `E` in `exampleNetwork` equals
`10199 / 200000`. -/
theorem stationaryDist_joint_fail_D_E_exampleNetwork :
    (∑ x : ExampleNode → Bool with x .D = true ∧ x .E = true,
      exampleNetwork.stationaryDist x) = 10199 / 200000 := by
  rw [Finset.sum_filter, sum_exampleState]
  simp only [mkExampleState, stationaryDist_exampleNetwork_eq, Fintype.sum_bool,
    bernoulliMass_true, bernoulliMass_false]; norm_num [exCProb, exEProb]

/-- Stationary joint failure probability of pure obligees `D` and `E` strictly exceeds the product
of their steady-state marginal failure probabilities. -/
theorem limitMeanProb_mul_lt_stationaryDist_joint_fail_D_E :
    exampleNetwork.limitMeanProb .D * exampleNetwork.limitMeanProb .E <
      ∑ x : ExampleNode → Bool with x .D = true ∧ x .E = true,
        exampleNetwork.stationaryDist x := by
  rw [limitMeanProb_exampleNetwork_D, limitMeanProb_exampleNetwork_E,
    stationaryDist_joint_fail_D_E_exampleNetwork]; norm_num

/-- Across all eight failure configurations `x : ExampleNode → Bool` in which `D` and `E` both
fail, `exampleNetwork.stationaryDist x` strictly exceeds the independent mean-field product. -/
theorem prod_bernoulliMass_limitMeanProb_lt_stationaryDist_of_fail_D_E
    {x : ExampleNode → Bool} (hx : x .D = true ∧ x .E = true) :
    (∏ i : ExampleNode, bernoulliMass (exampleNetwork.limitMeanProb i) (x i)) <
      exampleNetwork.stationaryDist x := by
  rcases hx with ⟨hxD, hxE⟩
  rw [prod_exampleNode, limitMeanProb_exampleNetwork_A, limitMeanProb_exampleNetwork_B,
    limitMeanProb_exampleNetwork_C, limitMeanProb_exampleNetwork_D,
    limitMeanProb_exampleNetwork_E, stationaryDist_exampleNetwork_eq, hxD, hxE]
  have hAB : 0 < bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B) := by
    cases x .A <;> cases x .B <;> simp only [bernoulliMass_true, bernoulliMass_false] <;> norm_num
  suffices hC : bernoulliMass (31 / 400) (x .C) * (31 / 400) * (1721 / 20000) <
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        bernoulliMass (1 / 5) a * bernoulliMass (1 / 10) b * bernoulliMass (31 / 400) c *
          bernoulliMass (exCProb a b) (x .C) * bernoulliMass (if c then 1 else 0) true *
          bernoulliMass (exEProb b c) true by
    calc bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B) *
            bernoulliMass (31 / 400) (x .C) * bernoulliMass (31 / 400) true *
            bernoulliMass (1721 / 20000) true
        = (bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B)) *
            (bernoulliMass (31 / 400) (x .C) * (31 / 400) * (1721 / 20000)) := by
            simp [bernoulliMass_true]; ring
      _ < (bernoulliMass (1 / 5) (x .A) * bernoulliMass (1 / 10) (x .B)) * _ :=
            mul_lt_mul_of_pos_left hC hAB
  cases x .C <;> simp only [Fintype.sum_bool, bernoulliMass_true, bernoulliMass_false] <;>
    norm_num [exCProb, exEProb]

/-! ### 5. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

private def cyclicWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 | 1, 0 | 2, 1 => 1 | _, _ => 0
private lemma cyclicInNeEmpty (i : Fin 3) :
    (Digraph.mk fun j k ↦ 0 < cyclicWeight k j).inNeighborSet i ≠ ∅ := by
  rw [ne_eq, inEmpty_of_weight]; fin_cases i <;> simp [Fin.forall_fin_succ, cyclicWeight]
private lemma cyclicOutEmpty_iff (i : Fin 3) :
    (Digraph.mk fun j k ↦ 0 < cyclicWeight k j).outNeighborSet i = ∅ ↔ i = 2 := by
  rw [outEmpty_of_weight]; fin_cases i <;> simp [Fin.forall_fin_succ, cyclicWeight]

/-- Cyclic three-node contractor network (`0 ↔ 1`, `1 → 2`) with intermediaries `0, 1`
(`α = 1 / 2`, `r = 1 / 4`, `β = 1`) and pure obligee `2`. -/
def cyclicNetwork : ContractorNetwork (Fin 3) where
  digraph := ⟨fun j i ↦ 0 < cyclicWeight i j⟩
  weight := cyclicWeight
  risk := ![1 / 4, 1 / 4, 0]
  exposure := ![1 / 2, 1 / 2, 1]
  loss := ![1, 1, 0]
  adj_iff_weight_pos _ _ := Iff.rfl
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [cyclicWeight]
  rowSum_weight_le_one i := by fin_cases i <;> simp [Fin.sum_univ_three, cyclicWeight]
  exposure_eq_zero_of_purePrincipal i hi := (cyclicInNeEmpty i hi).elim
  rowSum_weight_eq_one_of_pureObligee i hi := by
    rcases (cyclicOutEmpty_iff i).mp hi with rfl; simp [Fin.sum_univ_three, cyclicWeight]
  exposure_eq_one_of_pureObligee i hi := by rcases (cyclicOutEmpty_iff i).mp hi with rfl; rfl
  risk_eq_zero_of_pureObligee i hi := by rcases (cyclicOutEmpty_iff i).mp hi with rfl; rfl
  loss_eq_zero_of_pureObligee i hi := by rcases (cyclicOutEmpty_iff i).mp hi with rfl; rfl
  risk_pos_of_not_pureObligee i hi := by
    rw [ne_eq, cyclicOutEmpty_iff] at hi; fin_cases i <;> simp_all
  risk_lt_one_of_not_pureObligee i hi := by
    rw [ne_eq, cyclicOutEmpty_iff] at hi; fin_cases i <;> simp_all <;> norm_num
  exposure_pos_of_intermediary i _ hout := by
    rw [ne_eq, cyclicOutEmpty_iff] at hout; fin_cases i <;> simp_all
  exposure_lt_one_of_intermediary i _ hout := by
    rw [ne_eq, cyclicOutEmpty_iff] at hout; fin_cases i <;> simp_all <;> norm_num
  loss_nonneg i := by fin_cases i <;> norm_num

/-- The contractor network `cyclicNetwork` is not directed acyclic. -/
theorem not_isAcyclic_cyclicNetwork : ¬ cyclicNetwork.digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro h
  have h01 : cyclicNetwork.digraph.Adj 0 1 := by
    change 0 < cyclicWeight 1 0; norm_num [cyclicWeight]
  have h10 : cyclicNetwork.digraph.Adj 1 0 := by
    change 0 < cyclicWeight 0 1; norm_num [cyclicWeight]
  exact h 0 (Relation.TransGen.tail (Relation.TransGen.single h01) h10)

/-- In `cyclicNetwork`, the one-step propagation matrix `A * W` has unit `ℓ_∞` operator norm. -/
theorem norm_propMatrix_cyclicNetwork_eq_one :
    ‖cyclicNetwork.exposureMatrix * cyclicNetwork.weight‖ = 1 := by
  rw [← ContractorNetwork.propMatrix_def]; apply le_antisymm cyclicNetwork.norm_propMatrix_le_one
  rw [Matrix.linfty_opNorm_def]
  have hle : (1 : ℝ≥0) ≤ ∑ j : Fin 3, ‖cyclicNetwork.propMatrix 2 j‖₊ := by
    rw [← NNReal.coe_le_coe]; push_cast
    simp [Fin.sum_univ_three, cyclicNetwork, cyclicWeight]
  exact_mod_cast hle.trans (Finset.le_sup
    (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖cyclicNetwork.propMatrix i j‖₊)
    (Finset.mem_univ (2 : Fin 3)))

/-- Two-step operator-norm contraction holds on `cyclicNetwork`: `‖(A * W)^2‖ < 1`. -/
theorem norm_propMatrix_sq_cyclicNetwork_lt_one :
    ‖(cyclicNetwork.exposureMatrix * cyclicNetwork.weight) ^ 2‖ < 1 :=
  cyclicNetwork.norm_propMatrix_sq_lt_one

private def reverseExampleRisk : ExampleNode → ℝ
  | .A | .B => 1 / 20 | .C => 1 / 5 | .D | .E => 0

/-- Five-organization contractor network sharing `exampleNetwork`'s graph, weights, exposures, and
losses, with lower-risk principals (`r_A = r_B = 1 / 20 < 1 / 5 = r_C`). -/
def reverseExampleNetwork : ContractorNetwork ExampleNode :=
  { exampleNetwork with
    risk := reverseExampleRisk
    risk_eq_zero_of_pureObligee := fun i hi ↦ by
      rw [exampleNetwork_digraph] at hi
      rcases (exampleOutEmpty_iff i).mp hi with rfl | rfl <;> rfl
    risk_pos_of_not_pureObligee := fun i hi ↦ by
      rw [exampleNetwork_digraph, ne_eq, exampleOutEmpty_iff] at hi
      cases i <;> simp_all [reverseExampleRisk]
    risk_lt_one_of_not_pureObligee := fun i hi ↦ by
      rw [exampleNetwork_digraph, ne_eq, exampleOutEmpty_iff] at hi
      cases i <;> simp_all [reverseExampleRisk] <;> norm_num }

@[simp] private lemma reverseExampleNetwork_digraph :
    reverseExampleNetwork.digraph = ⟨fun j i ↦ 0 < exampleWeight i j⟩ := rfl
@[simp] private lemma reverseExampleNetwork_weight :
    reverseExampleNetwork.weight = exampleWeight := rfl
@[simp] private lemma reverseExampleNetwork_risk :
    reverseExampleNetwork.risk = reverseExampleRisk := rfl
@[simp] private lemma reverseExampleNetwork_exposure :
    reverseExampleNetwork.exposure = exampleExposure := rfl
private lemma inNeighborFinset_reverseExampleNetwork (i : ExampleNode) :
    reverseExampleNetwork.inNeighborFinset i = exampleNetwork.inNeighborFinset i := by
  ext j; simp only [ContractorNetwork.mem_inNeighborFinset,
    reverseExampleNetwork_digraph, exampleNetwork_digraph]

/-- The network `reverseExampleNetwork` satisfies `HasSmallerNeighborRisk`. -/
theorem hasSmallerNeighborRisk_reverseExampleNetwork :
    reverseExampleNetwork.HasSmallerNeighborRisk := by
  rw [reverseExampleNetwork.hasSmallerNeighborRisk_iff]; intro i hi
  have hiC : i = .C := by
    rw [reverseExampleNetwork.isIntermediary_iff, reverseExampleNetwork_digraph] at hi
    exact (isIntermediary_exampleNetwork_iff i).mp
      (exampleNetwork.isIntermediary_iff.mpr (by rwa [exampleNetwork_digraph]))
  subst hiC; rw [inNeighborFinset_reverseExampleNetwork, inNeighborFinset_exampleNetwork]
  simp [exampleWeight, reverseExampleRisk]; norm_num

/-- Under `reverseExampleNetwork`, intermediary `C` satisfies `limitMeanProb .C < risk .C`. -/
theorem limitMeanProb_lt_risk_reverseExampleNetwork_C :
    reverseExampleNetwork.limitMeanProb .C < reverseExampleNetwork.risk .C := by
  have hA : reverseExampleNetwork.limitMeanProb .A = 1 / 20 :=
    reverseExampleNetwork.limitMeanProb_eq_risk_of_isPurePrincipal
      (reverseExampleNetwork.isPurePrincipal_iff.mpr ((exampleInEmpty_iff .A).mpr (Or.inl rfl)))
  have hB : reverseExampleNetwork.limitMeanProb .B = 1 / 20 :=
    reverseExampleNetwork.limitMeanProb_eq_risk_of_isPurePrincipal
      (reverseExampleNetwork.isPurePrincipal_iff.mpr ((exampleInEmpty_iff .B).mpr (Or.inr rfl)))
  rw [reverseExampleNetwork.limitMeanProb_fixed_point .C,
    inNeighborFinset_reverseExampleNetwork, inNeighborFinset_exampleNetwork]
  simp [exampleExposure, reverseExampleRisk, exampleWeight, hA, hB]; norm_num

/-- Under `HasSmallerNeighborRisk`, pure obligee `D` in `reverseExampleNetwork` still satisfies
`meanFailProb 0 .D < meanFailProb 1 .D`, witnessing sharpness of restricting to `N = V \ O`. -/
theorem meanFailProb_zero_lt_one_reverseExampleNetwork_D :
    reverseExampleNetwork.meanFailProb 0 .D < reverseExampleNetwork.meanFailProb 1 .D := by
  rw [reverseExampleNetwork.meanFailProb_zero .D, reverseExampleNetwork.meanFailProb_succ 0 .D,
    inNeighborFinset_reverseExampleNetwork, inNeighborFinset_exampleNetwork,
    Finset.sum_singleton, reverseExampleNetwork.meanFailProb_zero .C]
  simp only [reverseExampleNetwork_risk, reverseExampleNetwork_exposure,
    reverseExampleNetwork_weight]; norm_num [reverseExampleRisk, exampleExposure, exampleWeight]

private def partialAmpWeight : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
  | 1, 0 | 2, 0 => 1 | 3, 1 | 3, 2 => 1 / 2 | _, _ => 0
private lemma partialAmpInEmpty_iff (i : Fin 4) :
    (Digraph.mk fun j k ↦ 0 < partialAmpWeight k j).inNeighborSet i = ∅ ↔ i = 0 := by
  rw [inEmpty_of_weight]; fin_cases i <;> simp [Fin.forall_fin_succ, partialAmpWeight]
private lemma partialAmpOutEmpty_iff (i : Fin 4) :
    (Digraph.mk fun j k ↦ 0 < partialAmpWeight k j).outNeighborSet i = ∅ ↔ i = 3 := by
  rw [outEmpty_of_weight]; fin_cases i <;> simp [Fin.forall_fin_succ, partialAmpWeight]

/-- Four-node contractor network (`0 → 1 → 3` and `0 → 2 → 3`) where intermediary `1` violates
neighbor-risk dominance (`β_1 = 1 / 10`) while intermediary `2` amplifies risk (`β_2 = 10`). -/
def partialAmplificationNetwork : ContractorNetwork (Fin 4) where
  digraph := ⟨fun j i ↦ 0 < partialAmpWeight i j⟩
  weight := partialAmpWeight
  risk := ![1 / 4, 1 / 2, 1 / 20, 0]
  exposure := ![0, 1 / 2, 1 / 2, 1]
  loss := ![1, 1 / 10, 10, 0]
  adj_iff_weight_pos _ _ := Iff.rfl
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [partialAmpWeight]
  rowSum_weight_le_one i := by fin_cases i <;> norm_num [Fin.sum_univ_four, partialAmpWeight]
  exposure_eq_zero_of_purePrincipal i hi := by
    rcases (partialAmpInEmpty_iff i).mp hi with rfl; rfl
  rowSum_weight_eq_one_of_pureObligee i hi := by
    rcases (partialAmpOutEmpty_iff i).mp hi with rfl
    norm_num [Fin.sum_univ_four, partialAmpWeight]
  exposure_eq_one_of_pureObligee i hi := by rcases (partialAmpOutEmpty_iff i).mp hi with rfl; rfl
  risk_eq_zero_of_pureObligee i hi := by rcases (partialAmpOutEmpty_iff i).mp hi with rfl; rfl
  loss_eq_zero_of_pureObligee i hi := by rcases (partialAmpOutEmpty_iff i).mp hi with rfl; rfl
  risk_pos_of_not_pureObligee i hi := by
    rw [ne_eq, partialAmpOutEmpty_iff] at hi; fin_cases i <;> simp_all
  risk_lt_one_of_not_pureObligee i hi := by
    rw [ne_eq, partialAmpOutEmpty_iff] at hi; fin_cases i <;> simp_all <;> norm_num
  exposure_pos_of_intermediary i hin hout := by
    rw [ne_eq, partialAmpInEmpty_iff] at hin; rw [ne_eq, partialAmpOutEmpty_iff] at hout
    fin_cases i <;> simp_all
  exposure_lt_one_of_intermediary i hin hout := by
    rw [ne_eq, partialAmpInEmpty_iff] at hin; rw [ne_eq, partialAmpOutEmpty_iff] at hout
    fin_cases i <;> simp_all <;> norm_num
  loss_nonneg i := by fin_cases i <;> norm_num

/-- The network `partialAmplificationNetwork` violates `HasLargerNeighborRisk`. -/
theorem not_hasLargerNeighborRisk_partialAmplificationNetwork :
    ¬ partialAmplificationNetwork.HasLargerNeighborRisk := by
  rw [partialAmplificationNetwork.hasLargerNeighborRisk_iff]; intro h
  have h1 : partialAmplificationNetwork.IsIntermediary 1 := by
    rw [partialAmplificationNetwork.isIntermediary_iff]
    change (Digraph.mk fun j k ↦ 0 < partialAmpWeight k j).inNeighborSet 1 ≠ ∅ ∧
      (Digraph.mk fun j k ↦ 0 < partialAmpWeight k j).outNeighborSet 1 ≠ ∅
    rw [ne_eq, partialAmpInEmpty_iff, ne_eq, partialAmpOutEmpty_iff]; decide
  have hle := h 1 h1; rw [partialAmplificationNetwork.sum_inNeighborFinset_weight_mul] at hle
  norm_num [Fin.sum_univ_four, partialAmplificationNetwork, partialAmpWeight] at hle

/-- Despite violating `HasLargerNeighborRisk`, `partialAmplificationNetwork` satisfies
`expectedLoss 0 < stationaryExpectedLoss`. -/
theorem expectedLoss_zero_lt_stationaryExpectedLoss_partialAmplificationNetwork :
    partialAmplificationNetwork.expectedLoss 0 <
      partialAmplificationNetwork.stationaryExpectedLoss := by
  have hm0 : partialAmplificationNetwork.limitMeanProb 0 = 1 / 4 :=
    partialAmplificationNetwork.limitMeanProb_eq_risk_of_isPurePrincipal
      (partialAmplificationNetwork.isPurePrincipal_iff.mpr ((partialAmpInEmpty_iff 0).mpr rfl))
  have hm1 : partialAmplificationNetwork.limitMeanProb 1 = 3 / 8 := by
    rw [partialAmplificationNetwork.limitMeanProb_fixed_point 1,
      partialAmplificationNetwork.sum_inNeighborFinset_weight_mul]
    simp only [Fin.sum_univ_four, hm0]; norm_num [partialAmplificationNetwork, partialAmpWeight]
  have hm2 : partialAmplificationNetwork.limitMeanProb 2 = 3 / 20 := by
    rw [partialAmplificationNetwork.limitMeanProb_fixed_point 2,
      partialAmplificationNetwork.sum_inNeighborFinset_weight_mul]
    simp only [Fin.sum_univ_four, hm0]; norm_num [partialAmplificationNetwork, partialAmpWeight]
  rw [partialAmplificationNetwork.expectedLoss_zero,
    partialAmplificationNetwork.stationaryExpectedLoss_eq_dotProduct_limitMeanProb]
  simp only [dotProduct, Fin.sum_univ_four, hm0, hm1, hm2]
  norm_num [partialAmplificationNetwork]

private def tvWeight (t : ℕ) : Matrix ExampleNode ExampleNode ℝ :=
  if t % 2 = 0 then exampleWeight
  else Matrix.of fun i j ↦ match i, j with
    | .C, .A | .C, .B => 1 / 2 | .D, .C | .E, .C => 1 | _, _ => 0
private def tvExposure (t : ℕ) : ExampleNode → ℝ
  | .A | .B => 0 | .C => if t % 2 = 0 then 1 / 4 else 1 / 2 | .D | .E => 1
private lemma tvInEmpty_iff (t : ℕ) (i : ExampleNode) :
    (Digraph.mk fun j k ↦ 0 < tvWeight t k j).inNeighborSet i = ∅ ↔ i = .A ∨ i = .B := by
  rw [inEmpty_of_weight, forall_exampleNode]
  by_cases ht : t % 2 = 0 <;> cases i <;> norm_num [tvWeight, exampleWeight, ht]
private lemma tvOutEmpty_iff (t : ℕ) (i : ExampleNode) :
    (Digraph.mk fun j k ↦ 0 < tvWeight t k j).outNeighborSet i = ∅ ↔ i = .D ∨ i = .E := by
  rw [outEmpty_of_weight, forall_exampleNode]
  by_cases ht : t % 2 = 0 <;> cases i <;> norm_num [tvWeight, exampleWeight, ht]

/-- Non-constant time-varying contractor network on `ExampleNode` whose arcs, weights, and
exposures alternate between even and odd steps while preserving `{D, E}` as pure obligees. -/
def nonconstTimeVaryingNetwork : TimeVaryingContractorNetwork ExampleNode where
  digraph t := ⟨fun j i ↦ 0 < tvWeight t i j⟩
  weight := tvWeight
  exposure := tvExposure
  risk := exampleRisk
  adj_iff_weight_pos _ _ _ := Iff.rfl
  weight_nonneg t i j := by
    by_cases ht : t % 2 = 0 <;> cases i <;> cases j <;> norm_num [tvWeight, exampleWeight, ht]
  rowSum_weight_le_one t i := by
    change ∑ j ∈ ({.A, .B, .C, .D, .E} : Finset ExampleNode), tvWeight t i j ≤ 1
    by_cases ht : t % 2 = 0 <;> cases i <;> norm_num [tvWeight, exampleWeight, ht]
  exposure_nonneg t i := by
    by_cases ht : t % 2 = 0 <;> cases i <;> norm_num [tvExposure, ht]
  exposure_le_one t i := by
    by_cases ht : t % 2 = 0 <;> cases i <;> norm_num [tvExposure, ht]
  exposure_eq_zero_of_purePrincipal t i hi := by
    rcases (tvInEmpty_iff t i).mp hi with rfl | rfl <;> rfl
  rowSum_weight_eq_one_of_pureObligee t i hi := by
    change ∑ j ∈ ({.A, .B, .C, .D, .E} : Finset ExampleNode), tvWeight t i j = 1
    by_cases ht : t % 2 = 0 <;> rcases (tvOutEmpty_iff t i).mp hi with rfl | rfl <;>
      norm_num [tvWeight, exampleWeight, ht]
  exposure_eq_one_of_pureObligee t i hi := by
    rcases (tvOutEmpty_iff t i).mp hi with rfl | rfl <;> rfl
  risk_nonneg := exampleNetwork.risk_nonneg
  risk_le_one := exampleNetwork.risk_le_one

/-- The digraph of `nonconstTimeVaryingNetwork` changes between `t = 0` and `t = 1`. -/
theorem digraph_zero_ne_one_nonconstTimeVaryingNetwork :
    nonconstTimeVaryingNetwork.digraph 0 ≠ nonconstTimeVaryingNetwork.digraph 1 := by
  intro h; have h0 : (nonconstTimeVaryingNetwork.digraph 0).Adj .B .E := by
    change 0 < tvWeight 0 .E .B; norm_num [tvWeight, exampleWeight]
  rw [h] at h0; change 0 < tvWeight 1 .E .B at h0; norm_num [tvWeight] at h0
/-- The weight matrix of `nonconstTimeVaryingNetwork` changes between `t = 0` and `t = 1`. -/
theorem weight_zero_ne_one_nonconstTimeVaryingNetwork :
    nonconstTimeVaryingNetwork.weight 0 ≠ nonconstTimeVaryingNetwork.weight 1 := by
  intro h; have hCA := congrFun (congrFun h .C) .A
  norm_num [nonconstTimeVaryingNetwork, tvWeight, exampleWeight] at hCA
/-- The exposure vector of `nonconstTimeVaryingNetwork` changes between `t = 0` and `t = 1`. -/
theorem exposure_zero_ne_one_nonconstTimeVaryingNetwork :
    nonconstTimeVaryingNetwork.exposure 0 ≠ nonconstTimeVaryingNetwork.exposure 1 := by
  intro h; have hC := congrFun h .C
  norm_num [nonconstTimeVaryingNetwork, tvExposure] at hC
/-- `nonconstTimeVaryingNetwork` preserves its pure-obligee set across all time steps. -/
theorem hasInvariantPureObligees_nonconstTimeVaryingNetwork :
    nonconstTimeVaryingNetwork.HasInvariantPureObligees := by
  rw [TimeVaryingContractorNetwork.hasInvariantPureObligees_iff]
  intro t; ext i; simp only [TimeVaryingContractorNetwork.mem_pureObligees]
  change (Digraph.mk fun j k ↦ 0 < tvWeight (t + 1) k j).outNeighborSet i = ∅ ↔
    (Digraph.mk fun j k ↦ 0 < tvWeight t k j).outNeighborSet i = ∅
  rw [tvOutEmpty_iff, tvOutEmpty_iff]
/-- Every non-pure-obligee in `nonconstTimeVaryingNetwork` has exposure at most `1 / 2`. -/
theorem hasUniformExposureBound_nonconstTimeVaryingNetwork :
    nonconstTimeVaryingNetwork.HasUniformExposureBound (1 / 2) := by
  rw [TimeVaryingContractorNetwork.hasUniformExposureBound_iff]
  refine ⟨by norm_num, by norm_num, fun t i hi ↦ ?_⟩
  rw [TimeVaryingContractorNetwork.mem_pureObligees] at hi
  change (Digraph.mk fun j k ↦ 0 < tvWeight t k j).outNeighborSet i ≠ ∅ at hi
  rw [ne_eq, tvOutEmpty_iff] at hi
  by_cases ht : t % 2 = 0 <;> cases i <;>
    simp_all [nonconstTimeVaryingNetwork, tvExposure]; norm_num

end

end Papers.arxiv_2511_05691
