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

public import Papers.arxiv_2511_05691.ProcessDefs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ergodicity, Unique Stationary Distribution, and Distributional Loss Convergence

This module formalizes Lemma 3 (`\label{lem:markov_chain_stationary}`), its reachability and
two-step positivity proof in Appendix C (`\label{app:stochastic_process_proofs}`, lines 5–105),
and the distributional continuous-mapping consequences for global financial loss (`L(X^t)`) in
Section 4 (`parts/stochastic_process.tex`, lines 13–23) of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.transitionMatrix_pos_iff`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.IsFeasibleState`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.two_step_transitionMatrix_pos`
- `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryDist`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryMeasure`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.existsUnique_stationaryDist`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_stateDist`
- `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_integral_comp_globalLoss_chainLaw`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_chainLaw_globalLoss_mem`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryExpectedLoss`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.tendsto_expectedLoss`

## Source correspondence

- `parts/stochastic_process.tex` (lines 13–23):
  `\label{lem:markov_chain_stationary}` and distributional convergence of `L(X^t)` (line 18).
- `parts/app_stochastic_process_proofs.tex` (lines 5–105):
  `\label{eq:stochastic_principal_states}`, `\label{eqn:reachable_prop}`, and proof of Lemma 3.

## Formalization notes

- In `parts/stochastic_process.tex` (line 18), Lemma 3 (`P(X^t = x) → π(x)`) and the continuous
  mapping theorem yield convergence **in distribution** of `L(X^t)` to `L(X^∞)`
  (`tendsto_chainLaw_globalLoss_mem`, `tendsto_integral_comp_globalLoss_chainLaw`), rather than
  almost-sure convergence along a single trajectory `(X^t)_{t ∈ ℕ}`; see
  `README.md#formalization-notes` and `Papers/arxiv-2511.05691/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Ergodicity, Aperiodicity, and Unique Stationary Distribution -/

namespace ContractorNetwork

section Reachability
variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Exogenous floor `0 < (1 - α_i) r_i`. -/
lemma one_sub_exposure_mul_risk_pos {i : V} (hi : net.IsPrincipal i) :
    0 < (1 - net.exposure i) * net.risk i :=
  mul_pos (sub_pos.mpr (net.exposure_lt_one_of_isPrincipal hi))
    (net.risk_pos_of_not_pureObligee i (net.isPrincipal_iff.mp hi))

/-- Lower bound `(1 - α_i) r_i ≤ condFailProb x i`. -/
lemma one_sub_exposure_mul_risk_le_condFailProb (x : V → Bool) (i : V) :
    (1 - net.exposure i) * net.risk i ≤ net.condFailProb x i := by
  rw [condFailProb_def]
  exact le_add_of_nonneg_right (mul_nonneg (net.exposure_nonneg i)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (net.weight_nonneg i j) (failInd_nonneg x j)))

/-- Upper bound `condFailProb x i ≤ (1 - α_i) r_i + α_i`. -/
lemma condFailProb_le_one_sub_exposure_mul_risk_add_exposure (x : V → Bool) (i : V) :
    net.condFailProb x i ≤ (1 - net.exposure i) * net.risk i + net.exposure i := by
  rw [condFailProb_eq_sum_univ]
  have hw : ∑ j : V, net.weight i j * failInd x j ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (failInd_le_one x j)
      (net.weight_nonneg i j)).trans (by simpa using net.rowSum_weight_le_one i)
  linarith [mul_le_of_le_one_right (net.exposure_nonneg i) hw]

/-- Strict ceiling `(1 - α_i) r_i + α_i < 1`. -/
lemma one_sub_exposure_mul_risk_add_exposure_lt_one {i : V} (hi : net.IsPrincipal i) :
    (1 - net.exposure i) * net.risk i + net.exposure i < 1 := by
  nlinarith [sub_pos.mpr (net.exposure_lt_one_of_isPrincipal hi), sub_pos.mpr (net.risk_lt_one i)]

/-- Both next-step Bernoulli outcomes have strictly positive mass for any principal `i ∈ N`. -/
lemma bernoulliMass_condFailProb_pos_of_isPrincipal {i : V} (hi : net.IsPrincipal i)
    (x : V → Bool) (b : Bool) : 0 < bernoulliMass (net.condFailProb x i) b := by
  have hlo := (net.one_sub_exposure_mul_risk_pos hi).trans_le
    (net.one_sub_exposure_mul_risk_le_condFailProb x i)
  have hhi := (net.condFailProb_le_one_sub_exposure_mul_risk_add_exposure x i).trans_lt
    (net.one_sub_exposure_mul_risk_add_exposure_lt_one hi)
  cases b <;> simp <;> linarith

/-- Pure obligee conditional transition mass equals incoming weight of in-neighbors in state `b`. -/
lemma bernoulliMass_condFailProb_of_isPureObligee {i : V} (hi : net.IsPureObligee i)
    (x : V → Bool) (b : Bool) : bernoulliMass (net.condFailProb x i) b =
      ∑ j ∈ net.inNeighborFinset i, net.weight i j * (if x j = b then 1 else 0) := by
  have hi' := net.isPureObligee_iff.mp hi
  have hcf : net.condFailProb x i = ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j := by
    rw [condFailProb_def, net.exposure_eq_one_of_pureObligee i hi',
      net.risk_eq_zero_of_pureObligee i hi']; ring
  have hw1 : ∑ j ∈ net.inNeighborFinset i, net.weight i j = 1 := by
    simpa using (net.sum_inNeighborFinset_weight_mul i (fun _ ↦ 1)).trans
      (by simpa using net.rowSum_weight_eq_one_of_pureObligee i hi')
  cases b
  · rw [bernoulliMass_false, hcf]
    calc 1 - ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j
        = (∑ j ∈ net.inNeighborFinset i, net.weight i j) -
            ∑ j ∈ net.inNeighborFinset i, net.weight i j * failInd x j := by rw [hw1]
      _ = ∑ j ∈ net.inNeighborFinset i, net.weight i j * (if x j = false then 1 else 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by cases hxj : x j <;> simp [failInd_apply, hxj]
  · rw [bernoulliMass_true, hcf]
    exact Finset.sum_congr rfl fun j _ ↦ by cases hxj : x j <;> simp [failInd_apply, hxj]

/-- Pure obligee `i` reaches state `b` iff some `j ∈ δ_in(i)` satisfies `x j = b`. -/
lemma bernoulliMass_condFailProb_pos_iff_of_isPureObligee {i : V} (hi : net.IsPureObligee i)
    (x : V → Bool) (b : Bool) :
    0 < bernoulliMass (net.condFailProb x i) b ↔ ∃ j ∈ net.inNeighborFinset i, x j = b := by
  rw [net.bernoulliMass_condFailProb_of_isPureObligee hi x b, Finset.sum_pos_iff_of_nonneg
    fun j _ ↦ mul_nonneg (net.weight_nonneg i j) (by split_ifs <;> norm_num)]
  refine ⟨fun ⟨j, hj, hpos⟩ ↦ ⟨j, hj, by by_contra hne; simp [hne] at hpos⟩, fun ⟨j, hj, hxj⟩ ↦
    ⟨j, hj, by simpa [hxj] using (net.adj_iff_weight_pos i j).mp (net.mem_inNeighborFinset.mp hj)⟩⟩

/-- One-step reachability characterization. -/
theorem transitionMatrix_pos_iff (x y : V → Bool) :
    0 < net.transitionMatrix x y ↔
      ∀ i : V, net.IsPureObligee i → ∃ j ∈ net.inNeighborFinset i, x j = y i := by
  rw [transitionMatrix_apply]
  have hnn (i : V) := bernoulliMass_nonneg (net.condFailProb_nonneg x i)
    (net.condFailProb_le_one x i) (y i)
  have hprod : (0 < ∏ i : V, bernoulliMass (net.condFailProb x i) (y i)) ↔
      ∀ i : V, 0 < bernoulliMass (net.condFailProb x i) (y i) :=
    ⟨fun hpos i ↦ lt_of_le_of_ne (hnn i) fun h0 ↦ hpos.ne' <| Finset.prod_eq_zero
      (Finset.mem_univ i) (f := fun j ↦ bernoulliMass (net.condFailProb x j) (y j)) h0.symm,
      fun hall ↦ Finset.prod_pos fun i _ ↦ hall i⟩
  rw [hprod]
  refine ⟨fun hall i hi ↦
    (net.bernoulliMass_condFailProb_pos_iff_of_isPureObligee hi x (y i)).mp (hall i),
    fun hob i ↦ ?_⟩
  by_cases hi : net.IsPureObligee i
  · exact (net.bernoulliMass_condFailProb_pos_iff_of_isPureObligee hi x (y i)).mpr (hob i hi)
  · exact net.bernoulliMass_condFailProb_pos_of_isPrincipal (by rwa [isPrincipal_def]) x (y i)

/-- `condFailProb x` depends only on the principal coordinates of `x`. -/
lemma condFailProb_congr_of_isPrincipal {x x' : V → Bool}
    (h : ∀ j : V, net.IsPrincipal j → x j = x' j) : net.condFailProb x = net.condFailProb x' := by
  ext i; rw [condFailProb_def, condFailProb_def]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [failInd_apply, h j (net.isPrincipal_of_adj (net.mem_inNeighborFinset.mp hj))]

/-- Outgoing rows of `transitionMatrix` agree whenever two states agree on all principals. -/
lemma transitionMatrix_row_congr_of_isPrincipal {x x' : V → Bool}
    (h : ∀ j : V, net.IsPrincipal j → x j = x' j) (z : V → Bool) :
    net.transitionMatrix x z = net.transitionMatrix x' z := by
  simp_rw [transitionMatrix_apply, net.condFailProb_congr_of_isPrincipal h]

/-- Initial probability of the all-zeros state is strictly positive (`∏_i (1 - r_i) > 0`). -/
lemma initDist_false_pos : 0 < net.initDist (fun _ ↦ false) := by
  rw [initDist_apply]; exact Finset.prod_pos fun i _ ↦ by simp [sub_pos, net.risk_lt_one i]

/-- The all-zeros configuration has a strictly positive self-loop probability. -/
lemma transitionMatrix_false_self_pos :
    0 < net.transitionMatrix (fun _ ↦ false) (fun _ ↦ false) :=
  (net.transitionMatrix_pos_iff _ _).mpr fun _ hi ↦
    let ⟨j, hj⟩ := net.inNeighborFinset_nonempty_of_isPureObligee hi; ⟨j, hj, rfl⟩

end Reachability

section Stationary
variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- State `x : V → Bool` is *feasible* if `P(X^t = x) > 0` for some `t : ℕ`. -/
def IsFeasibleState (x : V → Bool) : Prop := ∃ t : ℕ, 0 < net.stateDist t x
lemma isFeasibleState_def (x : V → Bool) :
    net.IsFeasibleState x = ∃ t : ℕ, 0 < net.stateDist t x := by rfl
@[simp, grind =] lemma isFeasibleState_iff {x : V → Bool} :
    net.IsFeasibleState x ↔ ∃ t : ℕ, 0 < net.stateDist t x := by rfl

/-- The all-zeros configuration is feasible (`t = 0`). -/
lemma isFeasibleState_false : net.IsFeasibleState (fun _ ↦ false) :=
  ⟨0, by simpa [stateDist_zero] using net.initDist_false_pos⟩

private lemma isFeasibleState_of_transitionMatrix_pos {x y : V → Bool}
    (hx : net.IsFeasibleState x) (hxy : 0 < net.transitionMatrix x y) : net.IsFeasibleState y := by
  obtain ⟨t, ht⟩ := hx; refine ⟨t + 1, ?_⟩; rw [stateDist_succ, Matrix.vecMul, dotProduct]
  exact Finset.sum_pos' (fun u _ ↦ mul_nonneg ((net.isProbDist_stateDist t).nonneg u)
    (net.isStochasticMatrix_transitionMatrix.nonneg u y)) ⟨x, Finset.mem_univ x, mul_pos ht hxy⟩

private lemma isFeasibleState_of_exists_transitionMatrix_pos {y z : V → Bool}
    (hyz : 0 < net.transitionMatrix y z) : net.IsFeasibleState z := by
  classical
  let y' : V → Bool := fun v ↦ if net.IsPureObligee v then false else y v
  have h0y' : 0 < net.transitionMatrix (fun _ ↦ false) y' :=
    (net.transitionMatrix_pos_iff _ _).mpr fun i hi ↦
      let ⟨j, hj⟩ := net.inNeighborFinset_nonempty_of_isPureObligee hi
      ⟨j, hj, by dsimp [y']; split_ifs; rfl⟩
  have hy'z : 0 < net.transitionMatrix y' z := by
    rwa [net.transitionMatrix_row_congr_of_isPrincipal (x := y') (x' := y) fun j hj ↦ by
      have _ : ¬ net.IsPureObligee j := by rwa [isPrincipal_def] at hj
      dsimp [y']; split_ifs; rfl]
  exact net.isFeasibleState_of_transitionMatrix_pos
    (net.isFeasibleState_of_transitionMatrix_pos net.isFeasibleState_false h0y') hy'z

/-- Columns of `transitionMatrix` at infeasible states vanish identically. -/
lemma transitionMatrix_eq_zero_of_not_isFeasibleState {z : V → Bool}
    (hz : ¬ net.IsFeasibleState z) (y : V → Bool) : net.transitionMatrix y z = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦ hz (net.isFeasibleState_of_exists_transitionMatrix_pos hpos))
    (net.isStochasticMatrix_transitionMatrix.nonneg y z)

private lemma exists_feasible_mid_of_isFeasibleState (x : V → Bool) {z : V → Bool}
    (hz : net.IsFeasibleState z) : ∃ y : V → Bool, net.IsFeasibleState y ∧
      0 < net.transitionMatrix x y ∧ 0 < net.transitionMatrix y z := by
  classical
  have ⟨u, huz⟩ : ∃ u : V → Bool, 0 < net.transitionMatrix u z := by
    obtain ⟨t, ht⟩ := hz
    cases t with
    | zero =>
      rw [stateDist_zero, initDist_apply] at ht
      refine ⟨fun _ ↦ false, (net.transitionMatrix_pos_iff _ _).mpr fun i hi ↦ ?_⟩
      obtain ⟨j, hj⟩ := net.inNeighborFinset_nonempty_of_isPureObligee hi
      refine ⟨j, hj, ?_⟩; cases hzi : z i; · rfl
      exfalso; refine ht.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
        (f := fun v ↦ bernoulliMass (net.risk v) (z v)) ?_)
      rw [hzi, bernoulliMass_true, net.risk_eq_zero_of_pureObligee i (net.isPureObligee_iff.mp hi)]
    | succ s =>
      rw [stateDist_succ, Matrix.vecMul, dotProduct] at ht
      obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg fun u _ ↦ mul_nonneg
        ((net.isProbDist_stateDist s).nonneg u)
        (net.isStochasticMatrix_transitionMatrix.nonneg u z)).mp ht
      exact ⟨u, pos_of_mul_pos_right hu ((net.isProbDist_stateDist s).nonneg u)⟩
  let y : V → Bool := fun v ↦
    if hv : net.IsPureObligee v then x (net.inNeighborFinset_nonempty_of_isPureObligee hv).choose
    else u v
  have hxy : 0 < net.transitionMatrix x y := (net.transitionMatrix_pos_iff _ _).mpr fun i hi ↦
    ⟨(net.inNeighborFinset_nonempty_of_isPureObligee hi).choose,
      (net.inNeighborFinset_nonempty_of_isPureObligee hi).choose_spec, by dsimp [y]; split_ifs; rfl⟩
  have hyz : 0 < net.transitionMatrix y z := by
    rwa [net.transitionMatrix_row_congr_of_isPrincipal (x := y) (x' := u) fun j hj ↦ by
      have _ : ¬ net.IsPureObligee j := by rwa [isPrincipal_def] at hj
      dsimp [y]; split_ifs; rfl]
  exact ⟨y, net.isFeasibleState_of_exists_transitionMatrix_pos hxy, hxy, hyz⟩

/-- Two-step positivity `(transitionMatrix ^ 2) x z > 0` for any `x` and feasible `z`. -/
theorem two_step_transitionMatrix_pos (x : V → Bool) {z : V → Bool}
    (hz : net.IsFeasibleState z) : 0 < (net.transitionMatrix ^ 2) x z := by
  obtain ⟨y, _, hxy, hyz⟩ := net.exists_feasible_mid_of_isFeasibleState x hz
  rw [sq, Matrix.mul_apply]
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (net.isStochasticMatrix_transitionMatrix.nonneg x w)
    (net.isStochasticMatrix_transitionMatrix.nonneg w z)) ⟨y, Finset.mem_univ y, mul_pos hxy hyz⟩

private abbrev FeasibleSubtype : Type _ := {x : V → Bool // net.IsFeasibleState x}
private noncomputable instance instFintypeFeasibleSubtype : Fintype net.FeasibleSubtype := by
  classical exact Subtype.fintype _
private instance instNonemptyFeasibleSubtype : Nonempty net.FeasibleSubtype :=
  ⟨⟨fun _ ↦ false, net.isFeasibleState_false⟩⟩
private noncomputable def feasibleTransitionMatrix :
    Matrix net.FeasibleSubtype net.FeasibleSubtype ℝ := fun x y ↦ net.transitionMatrix x.1 y.1

private lemma sum_feasibleSubtype_eq_sum_univ (f : (V → Bool) → ℝ)
    (hf : ∀ z : V → Bool, ¬ net.IsFeasibleState z → f z = 0) :
    ∑ y : net.FeasibleSubtype, f y.1 = ∑ y : V → Bool, f y := by
  classical
  refine (Finset.sum_bij (fun (y : net.FeasibleSubtype) _ ↦ y.1)
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).trans (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦
      hf z fun h ↦ hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))

private lemma sum_transitionMatrix_feasibleSubtype (x : V → Bool) :
    ∑ y : net.FeasibleSubtype, net.transitionMatrix x y.1 = 1 :=
  (net.sum_feasibleSubtype_eq_sum_univ _ fun _ hz ↦
    net.transitionMatrix_eq_zero_of_not_isFeasibleState hz x).trans
    (net.isStochasticMatrix_transitionMatrix.row_sum x)

private lemma feasibleTransitionMatrix_mem_rowStochastic :
    net.feasibleTransitionMatrix ∈ Matrix.rowStochastic ℝ net.FeasibleSubtype :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun x y ↦ net.isStochasticMatrix_transitionMatrix.nonneg
    x.1 y.1, fun x ↦ net.sum_transitionMatrix_feasibleSubtype x.1⟩

private lemma isIrreducible_feasibleTransitionMatrix :
    net.feasibleTransitionMatrix.IsIrreducible := by
  have hnn (x y : net.FeasibleSubtype) : 0 ≤ net.feasibleTransitionMatrix x y :=
    net.isStochasticMatrix_transitionMatrix.nonneg x.1 y.1
  rw [Matrix.isIrreducible_iff_forall_transGen hnn]; intro x z
  rw [Matrix.transGen_supportDigraph_iff_exists_pow_pos hnn]
  obtain ⟨y, hy, hxy, hyz⟩ := net.exists_feasible_mid_of_isFeasibleState x.1 z.2
  refine ⟨2, by decide, ?_⟩; rw [sq, Matrix.mul_apply]
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (hnn x w) (hnn w z))
    ⟨⟨y, hy⟩, Finset.mem_univ _, mul_pos hxy hyz⟩

private lemma matrixPeriod_feasibleTransitionMatrix_eq_one :
    Matrix.matrixPeriod net.feasibleTransitionMatrix = 1 :=
  Matrix.matrixPeriod_eq_one_of_pos_diag net.isIrreducible_feasibleTransitionMatrix
    ⟨⟨fun _ ↦ false, net.isFeasibleState_false⟩, net.transitionMatrix_false_self_pos⟩

private noncomputable def feasibleStationaryVec : net.FeasibleSubtype → ℝ :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    net.feasibleTransitionMatrix_mem_rowStochastic
    net.isIrreducible_feasibleTransitionMatrix).choose

private lemma feasibleStationaryVec_spec :
    (∀ x : net.FeasibleSubtype, 0 < net.feasibleStationaryVec x) ∧
      (∑ x : net.FeasibleSubtype, net.feasibleStationaryVec x = 1) ∧
      net.feasibleStationaryVec ᵥ* net.feasibleTransitionMatrix = net.feasibleStationaryVec :=
  (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    net.feasibleTransitionMatrix_mem_rowStochastic
    net.isIrreducible_feasibleTransitionMatrix).choose_spec.1

/-- Unique stationary probability distribution `π` of `(X^t)_{t ∈ ℕ}` on `V → Bool`, supported on
`IsFeasibleState`. -/
noncomputable def stationaryDist (x : V → Bool) : ℝ := by
  classical exact if hx : net.IsFeasibleState x then net.feasibleStationaryVec ⟨x, hx⟩ else 0

private lemma stationaryDist_of_isFeasibleState {x : V → Bool} (hx : net.IsFeasibleState x) :
    net.stationaryDist x = net.feasibleStationaryVec ⟨x, hx⟩ := by
  classical unfold stationaryDist; split_ifs; rfl

lemma stationaryDist_eq_zero_of_not_isFeasibleState {x : V → Bool}
    (hx : ¬ net.IsFeasibleState x) : net.stationaryDist x = 0 := by
  classical unfold stationaryDist; split_ifs; rfl

/-- `stationaryDist x > 0` iff `x` is feasible. -/
theorem stationaryDist_pos_iff (x : V → Bool) :
    0 < net.stationaryDist x ↔ net.IsFeasibleState x := by
  by_cases hx : net.IsFeasibleState x
  · rw [net.stationaryDist_of_isFeasibleState hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ net.feasibleStationaryVec_spec.1 ⟨x, hx⟩⟩
  · rw [net.stationaryDist_eq_zero_of_not_isFeasibleState hx]
    exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hx h).elim⟩

/-- `stationaryDist` is a probability distribution on `V → Bool`. -/
theorem isProbDist_stationaryDist : IsProbDist net.stationaryDist := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : net.IsFeasibleState x
    · rw [net.stationaryDist_of_isFeasibleState hx]; exact (net.feasibleStationaryVec_spec.1 _).le
    · rw [net.stationaryDist_eq_zero_of_not_isFeasibleState hx]
  · rw [← net.sum_feasibleSubtype_eq_sum_univ net.stationaryDist
      fun _ hz ↦ net.stationaryDist_eq_zero_of_not_isFeasibleState hz]
    exact (Finset.sum_congr rfl fun y _ ↦ net.stationaryDist_of_isFeasibleState y.2).trans
      net.feasibleStationaryVec_spec.2.1

/-- `stationaryDist` is stationary for `transitionMatrix` (`π ᵥ* P = π`). -/
theorem isStationaryMeasure_stationaryDist :
    IsStationaryMeasure net.transitionMatrix net.stationaryDist := by
  rw [isStationaryMeasure_iff]; ext z; simp only [Matrix.vecMul, dotProduct]
  by_cases hz : net.IsFeasibleState z
  · rw [← net.sum_feasibleSubtype_eq_sum_univ
      (fun x ↦ net.stationaryDist x * net.transitionMatrix x z)
      fun x hx ↦ by rw [net.stationaryDist_eq_zero_of_not_isFeasibleState hx, zero_mul]]
    have hstep := congrFun net.feasibleStationaryVec_spec.2.2 ⟨z, hz⟩
    simp only [Matrix.vecMul, dotProduct, feasibleTransitionMatrix] at hstep
    exact (Finset.sum_congr rfl fun y _ ↦ by rw [net.stationaryDist_of_isFeasibleState y.2]).trans
      (hstep.trans (net.stationaryDist_of_isFeasibleState hz).symm)
  · rw [net.stationaryDist_eq_zero_of_not_isFeasibleState hz]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [net.transitionMatrix_eq_zero_of_not_isFeasibleState hz x, mul_zero]

private lemma transitionMatrix_pow_succ_eq_zero_of_not_isFeasibleState (t : ℕ) (x : V → Bool)
    {z : V → Bool} (hz : ¬ net.IsFeasibleState z) : (net.transitionMatrix ^ (t + 1)) x z = 0 := by
  rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_eq_zero fun w _ ↦ by
    rw [net.transitionMatrix_eq_zero_of_not_isFeasibleState hz w, mul_zero]

private lemma transitionMatrix_pow_succ_eq_feasible (t : ℕ) (x : V → Bool)
    {z : V → Bool} (hz : net.IsFeasibleState z) :
    (net.transitionMatrix ^ (t + 1)) x z = ∑ y : net.FeasibleSubtype,
      net.transitionMatrix x y.1 * (net.feasibleTransitionMatrix ^ t) y ⟨z, hz⟩ := by
  induction t generalizing z with
  | zero =>
    rw [pow_one, pow_zero]; symm
    refine (Finset.sum_eq_single (⟨z, hz⟩ : net.FeasibleSubtype) (fun y _ hy ↦ ?_)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)).trans (by simp)
    rw [Matrix.one_apply]; split_ifs with h; · exact (hy h).elim
    exact mul_zero _
  | succ t ih =>
    rw [pow_succ net.transitionMatrix (t + 1), Matrix.mul_apply,
      ← net.sum_feasibleSubtype_eq_sum_univ _ fun w hw ↦ by
        rw [net.transitionMatrix_pow_succ_eq_zero_of_not_isFeasibleState t x hw, zero_mul]]
    have hstep (w : net.FeasibleSubtype) :
        (net.transitionMatrix ^ (t + 1)) x w.1 * net.transitionMatrix w.1 z =
        ∑ y : net.FeasibleSubtype, net.transitionMatrix x y.1 *
          ((net.feasibleTransitionMatrix ^ t) y w * net.feasibleTransitionMatrix w ⟨z, hz⟩) := by
      rw [ih w.2, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]

/-- Every row of `transitionMatrix ^ t` converges entrywise to `stationaryDist`. -/
theorem tendsto_transitionMatrix_pow (x z : V → Bool) :
    Tendsto (fun t : ℕ ↦ (net.transitionMatrix ^ t) x z) atTop (𝓝 (net.stationaryDist z)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  by_cases hz : net.IsFeasibleState z
  · simp_rw [net.transitionMatrix_pow_succ_eq_feasible _ x hz]
    have hpflim := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      net.feasibleTransitionMatrix_mem_rowStochastic net.isIrreducible_feasibleTransitionMatrix
      net.matrixPeriod_feasibleTransitionMatrix_eq_one net.feasibleStationaryVec_spec.1
      net.feasibleStationaryVec_spec.2.1 net.feasibleStationaryVec_spec.2.2
    have hentry (y : net.FeasibleSubtype) :
        Tendsto (fun t : ℕ ↦ (net.feasibleTransitionMatrix ^ t) y ⟨z, hz⟩) atTop
          (𝓝 (net.stationaryDist z)) := by
      rw [net.stationaryDist_of_isFeasibleState hz]
      simpa only [Matrix.vecMulVec_apply, one_mul] using
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpflim y)) ⟨z, hz⟩
    have hsum := tendsto_finsetSum (Finset.univ : Finset net.FeasibleSubtype) fun y _ ↦
      (hentry y).const_mul (net.transitionMatrix x y.1)
    rwa [← Finset.sum_mul, net.sum_transitionMatrix_feasibleSubtype x, one_mul] at hsum
  · simp_rw [net.transitionMatrix_pow_succ_eq_zero_of_not_isFeasibleState _ x hz,
      net.stationaryDist_eq_zero_of_not_isFeasibleState hz]; exact tendsto_const_nhds

/-- For any initial probability distribution `ν`, `ν ᵥ* P^t` converges pointwise to `π`. -/
theorem tendsto_vecMul_transitionMatrix_pow {ν : (V → Bool) → ℝ} (hν : IsProbDist ν)
    (z : V → Bool) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* (net.transitionMatrix ^ t)) z) atTop (𝓝 (net.stationaryDist z)) := by
  simp only [Matrix.vecMul, dotProduct]; simpa [← Finset.sum_mul, hν.sum_eq_one] using
    tendsto_finsetSum Finset.univ fun x _ ↦ (net.tendsto_transitionMatrix_pow x z).const_mul (ν x)

/-- Pointwise convergence `stateDist t x → stationaryDist x` as `t → ∞`. -/
theorem tendsto_stateDist (x : V → Bool) :
    Tendsto (fun t : ℕ ↦ net.stateDist t x) atTop (𝓝 (net.stationaryDist x)) := by
  simp_rw [stateDist_def]; exact net.tendsto_vecMul_transitionMatrix_pow net.isProbDist_initDist x

/-- `stationaryDist` is the unique stationary probability distribution of `transitionMatrix`. -/
theorem existsUnique_stationaryDist :
    ∃! π : (V → Bool) → ℝ, IsProbDist π ∧ IsStationaryMeasure net.transitionMatrix π := by
  refine ⟨net.stationaryDist,
    ⟨net.isProbDist_stationaryDist, net.isStationaryMeasure_stationaryDist⟩,
    fun π ⟨hπ_prob, hπ_stat⟩ ↦ funext fun z ↦ ?_⟩
  have hconst (t : ℕ) := congrFun ((isStationaryMeasure_iff _ _).mp (hπ_stat.pow t)) z
  exact tendsto_nhds_unique (by simp_rw [hconst]; exact tendsto_const_nhds)
    (net.tendsto_vecMul_transitionMatrix_pow hπ_prob z)

/-- Stationary probability measure on `V → Bool` induced by `stationaryDist`. -/
noncomputable def stationaryMeasure : Measure (V → Bool) :=
  net.isProbDist_stationaryDist.toPMF.toMeasure
lemma stationaryMeasure_def :
    net.stationaryMeasure = net.isProbDist_stationaryDist.toPMF.toMeasure := by rfl

instance instIsProbabilityMeasureStationaryMeasure :
    IsProbabilityMeasure net.stationaryMeasure := by
  rw [stationaryMeasure_def]; infer_instance

/-- Path-space marginal `P(X^t = x)` under `chainLaw` converges to `stationaryDist x`. -/
theorem tendsto_chainLaw_eval_singleton (x : V → Bool) :
    Tendsto (fun t : ℕ ↦ net.chainLaw.real {ω | ω t = x}) atTop (𝓝 (net.stationaryDist x)) := by
  simp_rw [net.chainLaw_eval_singleton]; exact net.tendsto_stateDist x

/-- Distributional expectation convergence: for any observable `f : ℝ → ℝ`,
`E[f(L(X^t))] → E_{X^∞ ∼ π}[f(L(X^∞))]`. -/
theorem tendsto_integral_comp_globalLoss_chainLaw (f : ℝ → ℝ) :
    Tendsto (fun t : ℕ ↦ ∫ ω, f (net.globalLoss (ω t)) ∂net.chainLaw) atTop
      (𝓝 (∫ x, f (net.globalLoss x) ∂net.stationaryMeasure)) := by
  have heq (t : ℕ) : ∫ ω, f (net.globalLoss (ω t)) ∂net.chainLaw =
      ∑ x : V → Bool, net.stateDist t x * f (net.globalLoss x) := by
    have hm : AEMeasurable (fun ω : ℕ → V → Bool ↦ ω t) net.chainLaw :=
      (measurable_pi_apply t).aemeasurable
    have hmap := integral_map hm (f := fun x : V → Bool ↦ f (net.globalLoss x))
      AEStronglyMeasurable.of_discrete
    rw [← hmap, net.chainLaw_map_eval t, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
        IsProbDist.toReal_toPMF_apply, smul_eq_mul]
  have hlim : ∫ x, f (net.globalLoss x) ∂net.stationaryMeasure =
      ∑ x : V → Bool, net.stationaryDist x * f (net.globalLoss x) := by
    rw [stationaryMeasure_def, integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
        IsProbDist.toReal_toPMF_apply, smul_eq_mul]
  simp_rw [heq, hlim]
  exact tendsto_finsetSum Finset.univ fun x _ ↦
    (net.tendsto_stateDist x).mul_const (f (net.globalLoss x))

/-- Convergence in distribution of `globalLoss (ω t)` under `chainLaw` to `stationaryMeasure`:
for every `B : Set ℝ`, `P(L(X^t) ∈ B) → P_{X^∞ ∼ π}(L(X^∞) ∈ B)`. -/
theorem tendsto_chainLaw_globalLoss_mem (B : Set ℝ) :
    Tendsto (fun t : ℕ ↦ net.chainLaw.real {ω | net.globalLoss (ω t) ∈ B}) atTop
      (𝓝 (net.stationaryMeasure.real {x | net.globalLoss x ∈ B})) := by
  classical
  let S : Set (V → Bool) := {x | net.globalLoss x ∈ B}
  have hp {q : (V → Bool) → ℝ} (hq : IsProbDist q) :
      (hq.toPMF.toMeasure).real S = ∑ x : V → Bool, if x ∈ S then q x else 0 := by
    rw [measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ S <;> simp [hx, hq.nonneg x]
  have ht (t : ℕ) : net.chainLaw.real {ω | net.globalLoss (ω t) ∈ B} =
      ∑ x : V → Bool, if x ∈ S then net.stateDist t x else 0 := by
    rw [measureReal_def, show {ω : ℕ → V → Bool | net.globalLoss (ω t) ∈ B} =
      (fun ω ↦ ω t) ⁻¹' S from rfl,
      ← Measure.map_apply (measurable_pi_apply t) (Set.toFinite S).measurableSet,
      net.chainLaw_map_eval t, ← measureReal_def, hp (net.isProbDist_stateDist t)]
  rw [stationaryMeasure_def, hp net.isProbDist_stationaryDist]; simp_rw [ht]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, net.tendsto_stateDist x]

/-- Expected global financial loss `E[L(X^∞)]` under `stationaryDist`. -/
noncomputable def stationaryExpectedLoss : ℝ :=
  ∑ x : V → Bool, net.stationaryDist x * net.globalLoss x
lemma stationaryExpectedLoss_def :
    net.stationaryExpectedLoss = ∑ x : V → Bool, net.stationaryDist x * net.globalLoss x := by rfl

/-- Bochner integral of `globalLoss` under the stationary PMF measure equals
`stationaryExpectedLoss`. -/
theorem integral_globalLoss_stationaryDist :
    ∫ x, net.globalLoss x ∂net.isProbDist_stationaryDist.toPMF.toMeasure =
      net.stationaryExpectedLoss := by
  rw [integral_fintype Integrable.of_finite, stationaryExpectedLoss_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
      IsProbDist.toReal_toPMF_apply, smul_eq_mul]

/-- Expected global financial loss `E[L(X^t)]` converges to `stationaryExpectedLoss`. -/
theorem tendsto_expectedLoss :
    Tendsto net.expectedLoss atTop (𝓝 net.stationaryExpectedLoss) := by
  change Tendsto (fun t ↦ net.expectedLoss t) atTop (𝓝 net.stationaryExpectedLoss)
  simp_rw [expectedLoss_def, stationaryExpectedLoss_def]
  exact tendsto_finsetSum Finset.univ fun x _ ↦
    (net.tendsto_stateDist x).mul_const (net.globalLoss x)

/-- Marginal failure probabilities `meanFailProb t i` converge to `∑_x π(x) x_i`. -/
theorem tendsto_meanFailProb_stationaryMarginal (i : V) :
    Tendsto (fun t : ℕ ↦ net.meanFailProb t i) atTop
      (𝓝 (∑ x : V → Bool, net.stationaryDist x * failInd x i)) := by
  simp_rw [meanFailProb_apply]
  exact tendsto_finsetSum Finset.univ fun x _ ↦ (net.tendsto_stateDist x).mul_const (failInd x i)

end Stationary
end ContractorNetwork

end Papers.arxiv_2511_05691
