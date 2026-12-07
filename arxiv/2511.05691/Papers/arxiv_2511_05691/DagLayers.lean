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
public import Papers.arxiv_2511_05691.StochasticMixing

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional Layer Kernels and Exact DAG Stationary Distribution

This module formalizes Theorem 3 (`\label{thm:mix_dag}`) and its Chapman–Kolmogorov proof in
Appendix C.2 (`\label{app:mixing_time}`, `\label{eq:pi_dag_def}`) of `arXiv:2511.05691v2`,
establishing both the genuine `chainLaw` conditional-probability telescopic sum and the closed-form
Bernoulli product formula `dagStationaryFormula` for `stateDist t` and `stationaryDist` on directed
acyclic contractor networks for all `t ≥ d`.

## Main declarations

- `Papers.«arxiv-2511.05691».layerEvent`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.layerMarginalProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.layerMarginalProb_pos_of_forall_isPrincipal`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.condLayerProb`
- `Papers.«arxiv-2511.05691».ContractorNetwork.layerCondFailProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.layerKernel`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.condLayerProb_inLayerFinset_eq_layerKernel`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.layerMarginalProb_inLayerFinset_succ`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.layerMarginalProb_inLayerFinset_maxPathLength`
- `Papers.«arxiv-2511.05691».ContractorNetwork.stateDist_eq_sum_condLayerProb_of_isAcyclic`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.dagStationaryFormula`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stateDist_eq_dagStationaryFormula_of_isAcyclic`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stationaryDist_eq_dagStationaryFormula_of_isAcyclic`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.stateDist_eq_stationaryDist_of_isAcyclic`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime_le_maxPathLength_of_isAcyclic`

## Source correspondence

- `parts/stochastic_process.tex` (lines 173–190):
  `\label{thm:mix_dag}`.
- `parts/app_stochastic_process_proofs.tex`
  (`\label{app:mixing_time}`, lines 277–329): conditional-independence reduction,
  Chapman–Kolmogorov layer unrolling, and `\label{eq:pi_dag_def}`.

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 2. Conditional Layer Probabilities under `chainLaw` and Bernoulli Layer Kernels -/

/-- Cylinder event `{X_S^s = u}` on path space `ℕ → V → Bool` specifying the failure configuration
`u : S → Bool` on subset `S : Finset V` at time step `s : ℕ`. -/
def layerEvent {V : Type*} (S : Finset V) (s : ℕ) (u : S → Bool) : Set (ℕ → V → Bool) :=
  {ω | ∀ i : S, ω s i.1 = u i}

lemma layerEvent_def {V : Type*} (S : Finset V) (s : ℕ) (u : S → Bool) :
    layerEvent S s u = {ω | ∀ i : S, ω s i.1 = u i} := by rfl

@[simp, grind =]
lemma mem_layerEvent {V : Type*} {S : Finset V} {s : ℕ} {u : S → Bool} {ω : ℕ → V → Bool} :
    ω ∈ layerEvent S s u ↔ ∀ i : S, ω s i.1 = u i := by rfl

private lemma pmf_toMeasure_real_set {V : Type*} [Fintype V] [DecidableEq V] {q : (V → Bool) → ℝ}
    (hq : IsProbDist q) (A : Set (V → Bool)) [DecidablePred (· ∈ A)] :
    (hq.toPMF.toMeasure).real A = ∑ x : V → Bool with x ∈ A, q x := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx], Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [hx, hq.nonneg x]

private lemma sum_filter_prod_bernoulliMass {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (q : V → ℝ) (v : S → Bool) :
    (∑ y : V → Bool with ∀ i : S, y i.1 = v i, ∏ i : V, bernoulliMass (q i) (y i)) =
      ∏ i : S, bernoulliMass (q i.1) (v i) := by
  let extY : (↥(Finset.univ \ S) → Bool) → (V → Bool) := fun w j ↦
    if hj : j ∈ S then v ⟨j, hj⟩ else w ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hbij : (∑ y : V → Bool with ∀ i : S, y i.1 = v i, ∏ i : V, bernoulliMass (q i) (y i)) =
      ∑ w : ↥(Finset.univ \ S) → Bool, ∏ i : V, bernoulliMass (q i) (extY w i) := by
    symm
    refine Finset.sum_bij (fun w _ ↦ extY w)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by simp [extY, i.2]⟩)
      (fun w₁ _ w₂ _ h ↦ funext fun j ↦ ?_)
      (fun y hy ↦ ⟨fun j ↦ y j.1, Finset.mem_univ _, funext fun j ↦ ?_⟩)
      (fun _ _ ↦ rfl)
    · have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
      have hev := congrFun h j.1
      simpa [extY, hjS] using hev
    · rw [Finset.mem_filter] at hy
      by_cases hj : j ∈ S
      · simpa [extY, hj] using (hy.2 ⟨j, hj⟩).symm
      · simp [extY, hj]
  rw [hbij]
  have hsplit (w : ↥(Finset.univ \ S) → Bool) :
      (∏ i : V, bernoulliMass (q i) (extY w i)) =
        (∏ j : ↥(Finset.univ \ S), bernoulliMass (q j.1) (w j)) *
          ∏ i : S, bernoulliMass (q i.1) (v i) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
      simp [extY, hjS]
    · rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [extY, i.2]
  simp_rw [hsplit, ← Finset.sum_mul, ← Fintype.prod_sum, sum_bernoulliMass, Finset.prod_const_one,
    one_mul]

namespace ContractorNetwork

section LayerCondDefs

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Closed-form conditional failure probability `(1 - α_i) r_i + α_i ∑_{j ∈ δ_in(i)} w_{ij} u_j`
for node `i ∈ Δ_in^k` given configuration `u` on `Δ_in^{k+1}`. -/
noncomputable def layerCondFailProb (k : ℕ) (u : net.inLayerFinset (k + 1) → Bool)
    (i : net.inLayerFinset k) : ℝ :=
  (1 - net.exposure i.1) * net.risk i.1 +
    net.exposure i.1 * ∑ j : net.inNeighborFinset i.1, net.weight i.1 j.1 *
      (if u ⟨j.1, net.inNeighbor_mem_inLayerFinset_succ i.2 (net.mem_inNeighborFinset.mp j.2)⟩
        then 1 else 0)

lemma layerCondFailProb_def (k : ℕ) (u : net.inLayerFinset (k + 1) → Bool)
    (i : net.inLayerFinset k) :
    net.layerCondFailProb k u i =
      (1 - net.exposure i.1) * net.risk i.1 +
        net.exposure i.1 * ∑ j : net.inNeighborFinset i.1, net.weight i.1 j.1 *
          (if u ⟨j.1, net.inNeighbor_mem_inLayerFinset_succ i.2 (net.mem_inNeighborFinset.mp j.2)⟩
            then 1 else 0) := by rfl

/-- Closed-form time-homogeneous Bernoulli product transition kernel from `Δ_in^{k+1}` to
`Δ_in^k`. -/
noncomputable def layerKernel (k : ℕ) (v : net.inLayerFinset k → Bool)
    (u : net.inLayerFinset (k + 1) → Bool) : ℝ :=
  ∏ i : net.inLayerFinset k, bernoulliMass (net.layerCondFailProb k u i) (v i)

lemma layerKernel_def (k : ℕ) (v : net.inLayerFinset k → Bool)
    (u : net.inLayerFinset (k + 1) → Bool) :
    net.layerKernel k v u =
      ∏ i : net.inLayerFinset k, bernoulliMass (net.layerCondFailProb k u i) (v i) := by rfl

/-- For any full state `x : V → Bool` extending `u : Δ_in^{k+1} → Bool`, `condFailProb x` on
`Δ_in^k` agrees with `layerCondFailProb k u`. -/
lemma condFailProb_eq_layerCondFailProb (k : ℕ) (u : net.inLayerFinset (k + 1) → Bool)
    {x : V → Bool} (hx : ∀ j : net.inLayerFinset (k + 1), x j.1 = u j)
    (i : net.inLayerFinset k) :
    net.condFailProb x i.1 = net.layerCondFailProb k u i := by
  rw [condFailProb_def, layerCondFailProb_def, ← Finset.sum_coe_sort (net.inNeighborFinset i.1)]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj' := net.inNeighbor_mem_inLayerFinset_succ i.2 (net.mem_inNeighborFinset.mp j.2)
  rw [failInd_apply, hx ⟨j.1, hj'⟩]

/-- Pure principals fail purely idiosyncratically with probability `risk i` regardless of the
previous network configuration `x`. -/
lemma condFailProb_eq_risk_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i)
    (x : V → Bool) :
    net.condFailProb x i = net.risk i := by
  rw [condFailProb_def, net.exposure_eq_zero_of_purePrincipal i (net.isPurePrincipal_iff.mp hi)]
  ring

end LayerCondDefs

section LayerKernels

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Marginal probability `P(X_S^s = u)` under the canonical Markov chain path law `chainLaw`. -/
noncomputable def layerMarginalProb (S : Finset V) (s : ℕ) (u : S → Bool) : ℝ :=
  net.chainLaw.real (layerEvent S s u)

lemma layerMarginalProb_def (S : Finset V) (s : ℕ) (u : S → Bool) :
    net.layerMarginalProb S s u = net.chainLaw.real (layerEvent S s u) := by rfl

/-- Conditional layer transition probability `P(X_S^{s+1} = v | X_T^s = u)` under `chainLaw`. -/
noncomputable def condLayerProb (S T : Finset V) (s : ℕ) (v : S → Bool) (u : T → Bool) : ℝ :=
  net.chainLaw.real (layerEvent S (s + 1) v ∩ layerEvent T s u) /
    net.chainLaw.real (layerEvent T s u)

lemma condLayerProb_def (S T : Finset V) (s : ℕ) (v : S → Bool) (u : T → Bool) :
    net.condLayerProb S T s v u =
      net.chainLaw.real (layerEvent S (s + 1) v ∩ layerEvent T s u) /
        net.chainLaw.real (layerEvent T s u) := by rfl

/-- Expansion of `layerMarginalProb S s u` as the finite sum of `stateDist s x` over full states
`x : V → Bool` extending `u`. -/
theorem layerMarginalProb_eq_sum (S : Finset V) (s : ℕ) (u : S → Bool) :
    net.layerMarginalProb S s u =
      ∑ x : V → Bool with ∀ i : S, x i.1 = u i, net.stateDist s x := by
  let A : Set (V → Bool) := {x | ∀ i : S, x i.1 = u i}
  rw [layerMarginalProb_def, measureReal_def,
    show layerEvent S s u = (fun ω : ℕ → V → Bool ↦ ω s) ⁻¹' A from rfl,
    ← Measure.map_apply (measurable_pi_apply s) A.toFinite.measurableSet,
    net.chainLaw_map_eval s, ← measureReal_def]
  exact pmf_toMeasure_real_set (net.isProbDist_stateDist s) A

/-- At layer `0` (`Δ_in^0 = V`), `layerMarginalProb` agrees with `stateDist`. -/
lemma layerMarginalProb_inLayerFinset_zero (s : ℕ) (x : V → Bool) :
    net.layerMarginalProb (net.inLayerFinset 0) s (fun i ↦ x i.1) = net.stateDist s x := by
  rw [net.layerMarginalProb_eq_sum]
  refine Finset.sum_eq_single x (fun y hy hne ↦ ?_) (fun hx ↦ ?_)
  · rw [Finset.mem_filter] at hy
    exact (hne (funext fun v ↦ hy.2 ⟨v, by simp⟩)).elim
  · exact (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ ↦ rfl⟩)).elim

private lemma stateDist_false_pos (s : ℕ) : 0 < net.stateDist s (fun _ ↦ false) := by
  induction s with
  | zero => simpa [stateDist_zero] using net.initDist_false_pos
  | succ s ih =>
    rw [stateDist_succ, Matrix.vecMul, dotProduct]
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg ((net.isProbDist_stateDist s).nonneg w)
        (net.isStochasticMatrix_transitionMatrix.nonneg w _))
      ⟨fun _ ↦ false, Finset.mem_univ _, mul_pos ih net.transitionMatrix_false_self_pos⟩

/-- Every configuration `u : S → Bool` on any subset `S` of principals has strictly positive
marginal probability at all times `s : ℕ` (ensuring zero division-by-zero in `condLayerProb`). -/
theorem layerMarginalProb_pos_of_forall_isPrincipal {S : Finset V}
    (hS : ∀ j ∈ S, net.IsPrincipal j) (s : ℕ) (u : S → Bool) :
    0 < net.layerMarginalProb S s u := by
  rw [net.layerMarginalProb_eq_sum]
  let z : V → Bool := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else false
  have hz_mem : z ∈ Finset.univ.filter (fun x : V → Bool ↦ ∀ i : S, x i.1 = u i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun i ↦ by simp [z, i.2]⟩
  refine Finset.sum_pos' (fun x _ ↦ (net.isProbDist_stateDist s).nonneg x) ⟨z, hz_mem, ?_⟩
  cases s with
  | zero =>
    rw [stateDist_zero, initDist_apply]
    refine Finset.prod_pos fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · have hp : net.IsPrincipal i := hS i hi
      have hr0 : 0 < net.risk i := net.risk_pos_of_not_pureObligee i (net.isPrincipal_iff.mp hp)
      have hr1 : net.risk i < 1 := net.risk_lt_one i
      cases z i <;> simp <;> linarith
    · have hzf : z i = false := by simp [z, hi]
      rw [hzf, bernoulliMass_false]
      exact sub_pos.mpr (net.risk_lt_one i)
  | succ s =>
    rw [stateDist_succ, Matrix.vecMul, dotProduct]
    have htrans : 0 < net.transitionMatrix (fun _ ↦ false) z := by
      rw [net.transitionMatrix_pos_iff]
      intro i ho
      obtain ⟨j, hj⟩ := net.inNeighborFinset_nonempty_of_isPureObligee ho
      have hiS : i ∉ S := fun hi ↦ (net.isPrincipal_def i ▸ hS i hi) ho
      exact ⟨j, hj, by simp [z, hiS]⟩
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg ((net.isProbDist_stateDist s).nonneg w)
        (net.isStochasticMatrix_transitionMatrix.nonneg w z))
      ⟨fun _ ↦ false, Finset.mem_univ _, mul_pos (net.stateDist_false_pos s) htrans⟩

/-- Every configuration on `inLayerFinset k` for `k ≥ 1` has strictly positive probability at all
times `s : ℕ`. -/
theorem layerMarginalProb_inLayerFinset_pos {k : ℕ} (hk : 1 ≤ k) (s : ℕ)
    (u : net.inLayerFinset k → Bool) :
    0 < net.layerMarginalProb (net.inLayerFinset k) s u :=
  net.layerMarginalProb_pos_of_forall_isPrincipal
    (fun _ hj ↦ net.isPrincipal_of_mem_inLayerSet hk (net.mem_inLayerFinset.mp hj)) s u

private lemma chainLaw_real_inter_layerEvent (S T : Finset V) (s : ℕ)
    (v : S → Bool) (u : T → Bool) :
    net.chainLaw.real (layerEvent S (s + 1) v ∩ layerEvent T s u) =
      ∑ x : V → Bool with ∀ j : T, x j.1 = u j,
        net.stateDist s x *
          ∑ y : V → Bool with ∀ i : S, y i.1 = v i, net.transitionMatrix x y := by
  let A : Set (V → Bool) := {x | ∀ j : T, x j.1 = u j}
  let B : Set (V → Bool) := {y | ∀ i : S, y i.1 = v i}
  have hpre : layerEvent S (s + 1) v ∩ layerEvent T s u =
      (fun ω : ℕ → V → Bool ↦ (ω s, ω (s + 1))) ⁻¹' (A ×ˢ B) := by
    ext ω
    simp [A, B, and_comm]
  have hm : Measurable (fun ω : ℕ → V → Bool ↦ (ω s, ω (s + 1))) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have hB : MeasurableSet B := B.toFinite.measurableSet
  have hpair : net.chainLaw.map (fun ω ↦ (ω s, ω (s + 1))) =
      (net.isProbDist_stateDist s).toPMF.toMeasure ⊗ₘ net.transitionKernel := by
    have hstep := TauCeti.Probability.markovChainLaw_map_pair_succ
      (ν := net.isProbDist_initDist.toPMF.toMeasure) (κ := net.transitionKernel) s
    rw [chainLaw_def, hstep, ← chainLaw_def, net.chainLaw_map_eval s]
  rw [measureReal_def, hpre, ← Measure.map_apply hm (hA.prod hB), hpair,
    Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA, lintegral_fintype]
  have hterm (x : V → Bool) :
      A.indicator (fun x' ↦ net.transitionKernel x' B) x *
          (net.isProbDist_stateDist s).toPMF.toMeasure {x} =
        ENNReal.ofReal (if x ∈ A then net.stateDist s x *
          ∑ y : V → Bool with y ∈ B, net.transitionMatrix x y else 0) := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
        IsProbDist.toPMF_apply, transitionKernel_def, Kernel.ofPMF_apply]
      simp only [hx, ↓reduceIte]
      rw [ENNReal.ofReal_mul ((net.isProbDist_stateDist s).nonneg x), mul_comm]
      congr 1
      have hB_eq := pmf_toMeasure_real_set (net.isProbDist_transitionMatrix_row x) B
      rw [measureReal_def] at hB_eq
      rw [← hB_eq, ENNReal.ofReal_toReal (measure_ne_top _ B)]
    · simp [hx]
  simp_rw [hterm]
  have hnn (x : V → Bool) :
      0 ≤ (if x ∈ A then net.stateDist s x *
          ∑ y : V → Bool with y ∈ B, net.transitionMatrix x y else 0) := by
    split_ifs
    · exact mul_nonneg ((net.isProbDist_stateDist s).nonneg x)
        (Finset.sum_nonneg fun y _ ↦ (net.isProbDist_transitionMatrix_row x).nonneg y)
    · exact le_rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hnn x), ← Finset.sum_filter]
  rfl

/-- Marginalizing `transitionMatrix x y` over all `y : V → Bool` extending `v : Δ_in^k → Bool`
yields `layerKernel k v u` whenever `x` extends `u : Δ_in^{k+1} → Bool`, independent of `x` outside
`Δ_in^{k+1}`. -/
theorem sum_transitionMatrix_filter_eq_layerKernel (k : ℕ)
    (v : net.inLayerFinset k → Bool) (u : net.inLayerFinset (k + 1) → Bool)
    {x : V → Bool} (hx : ∀ j : net.inLayerFinset (k + 1), x j.1 = u j) :
    (∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i, net.transitionMatrix x y) =
      net.layerKernel k v u := by
  simp_rw [transitionMatrix_apply]
  rw [sum_filter_prod_bernoulliMass, layerKernel_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [net.condFailProb_eq_layerCondFailProb k u hx i]

/-- Markov conditional-independence identity under `chainLaw`: for all `k, s : ℕ`, `v`, and `u`,
`P(X_{Δ_in^k}^{s+1} = v | X_{Δ_in^{k+1}}^s = u)` equals the time-homogeneous kernel
`layerKernel k v u`. -/
theorem condLayerProb_inLayerFinset_eq_layerKernel (k s : ℕ)
    (v : net.inLayerFinset k → Bool) (u : net.inLayerFinset (k + 1) → Bool) :
    net.condLayerProb (net.inLayerFinset k) (net.inLayerFinset (k + 1)) s v u =
      net.layerKernel k v u := by
  rw [condLayerProb_def, ← layerMarginalProb_def, net.chainLaw_real_inter_layerEvent]
  have hsum :
      (∑ x : V → Bool with ∀ j : net.inLayerFinset (k + 1), x j.1 = u j,
          net.stateDist s x *
            ∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i,
              net.transitionMatrix x y) =
        net.layerMarginalProb (net.inLayerFinset (k + 1)) s u * net.layerKernel k v u := by
    rw [net.layerMarginalProb_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    rw [net.sum_transitionMatrix_filter_eq_layerKernel k v u hx.2]
  rw [hsum]
  exact mul_div_cancel_left₀ _
    (net.layerMarginalProb_inLayerFinset_pos (Nat.succ_pos k) s u).ne'

/-- One-step Chapman–Kolmogorov layer recursion under `chainLaw`. -/
theorem layerMarginalProb_inLayerFinset_succ (k s : ℕ) (v : net.inLayerFinset k → Bool) :
    net.layerMarginalProb (net.inLayerFinset k) (s + 1) v =
      ∑ u : net.inLayerFinset (k + 1) → Bool,
        net.condLayerProb (net.inLayerFinset k) (net.inLayerFinset (k + 1)) s v u *
          net.layerMarginalProb (net.inLayerFinset (k + 1)) s u := by
  have hterm (u : net.inLayerFinset (k + 1) → Bool) :
      net.condLayerProb (net.inLayerFinset k) (net.inLayerFinset (k + 1)) s v u *
          net.layerMarginalProb (net.inLayerFinset (k + 1)) s u =
        ∑ x : V → Bool with (fun j : net.inLayerFinset (k + 1) ↦ x j.1) = u,
          net.stateDist s x *
            ∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i,
              net.transitionMatrix x y := by
    rw [condLayerProb_def, ← layerMarginalProb_def, div_mul_cancel₀ _
      (net.layerMarginalProb_inLayerFinset_pos (Nat.succ_pos k) s u).ne',
      net.chainLaw_real_inter_layerEvent]
    simp_rw [funext_iff]
  simp_rw [hterm]
  have hfib :
      (∑ u : net.inLayerFinset (k + 1) → Bool,
          ∑ x : V → Bool with (fun j : net.inLayerFinset (k + 1) ↦ x j.1) = u,
            net.stateDist s x *
              ∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i,
                net.transitionMatrix x y) =
        ∑ x : V → Bool,
          net.stateDist s x *
            ∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i,
              net.transitionMatrix x y := by
    simpa using (Finset.sum_fiberwise (Finset.univ : Finset (V → Bool))
      (fun x : V → Bool ↦ fun j : net.inLayerFinset (k + 1) ↦ x j.1)
      (fun x ↦ net.stateDist s x *
        ∑ y : V → Bool with ∀ i : net.inLayerFinset k, y i.1 = v i,
          net.transitionMatrix x y))
  rw [hfib, net.layerMarginalProb_eq_sum]
  simp_rw [Finset.mul_sum, stateDist_succ, Matrix.vecMul, dotProduct]
  exact Finset.sum_comm

/-- Any subset `S` consisting solely of pure principals has time-invariant product Bernoulli
marginal distribution `∏_{j ∈ S} Bernoulli(r_j)` at all steps `s : ℕ`. -/
theorem layerMarginalProb_eq_prod_of_forall_isPurePrincipal {S : Finset V}
    (hS : ∀ j ∈ S, net.IsPurePrincipal j) (s : ℕ) (u : S → Bool) :
    net.layerMarginalProb S s u = ∏ j : S, bernoulliMass (net.risk j.1) (u j) := by
  cases s with
  | zero =>
    rw [net.layerMarginalProb_eq_sum]
    simp_rw [stateDist_zero, initDist_apply]
    exact sum_filter_prod_bernoulliMass S net.risk u
  | succ s =>
    rw [net.layerMarginalProb_eq_sum]
    simp_rw [stateDist_succ, Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    have hinner (x : V → Bool) :
        (∑ y : V → Bool with ∀ j : S, y j.1 = u j, net.stateDist s x * net.transitionMatrix x y) =
          net.stateDist s x * ∏ j : S, bernoulliMass (net.risk j.1) (u j) := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [transitionMatrix_apply]
      rw [sum_filter_prod_bernoulliMass]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [net.condFailProb_eq_risk_of_isPurePrincipal (hS j.1 j.2) x]
    simp_rw [hinner, ← Finset.sum_mul, (net.isProbDist_stateDist s).sum_eq_one, one_mul]

/-- On a directed acyclic contractor network, the terminal layer `Δ_in^d` (`d = maxPathLength`)
has time-invariant product Bernoulli marginal `∏_{j ∈ Δ_in^d} Bernoulli(r_j)` for all `s : ℕ`. -/
theorem layerMarginalProb_inLayerFinset_maxPathLength (hDAG : net.digraph.IsAcyclic)
    (s : ℕ) (u : net.inLayerFinset net.maxPathLength → Bool) :
    net.layerMarginalProb (net.inLayerFinset net.maxPathLength) s u =
      ∏ j : net.inLayerFinset net.maxPathLength, bernoulliMass (net.risk j.1) (u j) :=
  net.layerMarginalProb_eq_prod_of_forall_isPurePrincipal
    (fun _ hj ↦ net.isPurePrincipal_of_mem_inLayerSet_maxPathLength hDAG
      (net.mem_inLayerFinset.mp hj)) s u

/-- Time invariance `P(X_{Δ_in^d}^s = u) = P(X_{Δ_in^d}^0 = u)` on DAGs. -/
theorem layerMarginalProb_inLayerFinset_maxPathLength_eq_zero (hDAG : net.digraph.IsAcyclic)
    (s : ℕ) (u : net.inLayerFinset net.maxPathLength → Bool) :
    net.layerMarginalProb (net.inLayerFinset net.maxPathLength) s u =
      net.layerMarginalProb (net.inLayerFinset net.maxPathLength) 0 u := by
  rw [net.layerMarginalProb_inLayerFinset_maxPathLength hDAG s u,
    net.layerMarginalProb_inLayerFinset_maxPathLength hDAG 0 u]

end LayerKernels

/-! ### 3. Closed-Form Stationary and Time-`t` Distribution on DAGs (`thm:mix_dag`) -/

section DagStationary

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

private lemma stateDist_eq_telescopic_succ (t : ℕ) (x : V → Bool) :
    ∀ (n : ℕ), n + 1 ≤ t →
      net.stateDist t x =
        ∑ U : (∀ m : Fin (n + 1), net.inLayerFinset (m.1 + 1) → Bool),
          net.condLayerProb (net.inLayerFinset 0) (net.inLayerFinset 1) (t - 1)
            (fun i ↦ x i.1) (U ⟨0, Nat.succ_pos n⟩) *
          (∏ m : Fin n,
            net.condLayerProb (net.inLayerFinset (m.1 + 1)) (net.inLayerFinset (m.1 + 2))
              (t - (m.1 + 2)) (U m.castSucc) (U m.succ)) *
          net.layerMarginalProb (net.inLayerFinset (n + 1)) (t - (n + 1)) (U (Fin.last n))
  | 0, ht => by
    have ht1 : t - 1 + 1 = t := by omega
    rw [← net.layerMarginalProb_inLayerFinset_zero t x, ← ht1,
      net.layerMarginalProb_inLayerFinset_succ 0 (t - 1) (fun i ↦ x i.1), ht1]
    let e : (net.inLayerFinset 1 → Bool) ≃
        (∀ m : Fin 1, net.inLayerFinset (m.1 + 1) → Bool) :=
      { toFun := fun u m ↦ Fin.cases u (fun i ↦ i.elim0) m
        invFun := fun U ↦ U ⟨0, Nat.succ_pos 0⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun U ↦ funext fun m ↦ by fin_cases m; rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have he0 : e u ⟨0, Nat.succ_pos 0⟩ = u := rfl
    have hel : e u (Fin.last 0) = u := rfl
    rw [he0, hel, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | n + 1, ht => by
    have ih := stateDist_eq_telescopic_succ t x n (by omega)
    rw [ih]
    let α : Fin (n + 2) → Type _ := fun m ↦ net.inLayerFinset (m.1 + 1) → Bool
    let e_snoc :
        ((∀ m : Fin (n + 1), net.inLayerFinset (m.1 + 1) → Bool) ×
          (net.inLayerFinset (n + 2) → Bool)) ≃
        (∀ m : Fin (n + 2), α m) :=
      { toFun := fun p m ↦ Fin.lastCases (motive := α) p.2 p.1 m
        invFun := fun U ↦ (fun m ↦ U m.castSucc, U (Fin.last (n + 1)))
        left_inv := fun ⟨U₀, u_last⟩ ↦ by
          simp [Fin.lastCases_castSucc, Fin.lastCases_last]
        right_inv := fun U ↦ funext fun m ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · exact Fin.lastCases_last
          · exact Fin.lastCases_castSucc i }
    rw [← Equiv.sum_comp e_snoc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun U₀ _ ↦ ?_
    have ht_step : t - (n + 2) + 1 = t - (n + 1) := by omega
    rw [← ht_step,
      net.layerMarginalProb_inLayerFinset_succ (n + 1) (t - (n + 2)) (U₀ (Fin.last n)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u_last _ ↦ ?_
    let U : ∀ m : Fin (n + 2), α m := e_snoc (U₀, u_last)
    have hU_cast (m : Fin (n + 1)) : U m.castSucc = U₀ m :=
      Fin.lastCases_castSucc (motive := α) m
    have hU_zero : U ⟨0, Nat.succ_pos (n + 1)⟩ = U₀ ⟨0, Nat.succ_pos n⟩ :=
      hU_cast ⟨0, Nat.succ_pos n⟩
    have hU_last : U (Fin.last (n + 1)) = u_last :=
      Fin.lastCases_last (motive := α)
    have hU_last_succ : U (Fin.last n).succ = u_last := hU_last
    rw [show e_snoc (U₀, u_last) = U from rfl, hU_zero, hU_last, Fin.prod_univ_castSucc]
    have hprod :
        (∏ i : Fin n,
          net.condLayerProb (net.inLayerFinset (i.castSucc.1 + 1))
            (net.inLayerFinset (i.castSucc.1 + 2)) (t - (i.castSucc.1 + 2))
            (U i.castSucc.castSucc) (U i.castSucc.succ)) =
        ∏ m : Fin n,
          net.condLayerProb (net.inLayerFinset (m.1 + 1)) (net.inLayerFinset (m.1 + 2))
            (t - (m.1 + 2)) (U₀ m.castSucc) (U₀ m.succ) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have h1 : U m.castSucc.castSucc = U₀ m.castSucc := hU_cast m.castSucc
      have h2 : U m.castSucc.succ = U₀ m.succ := hU_cast m.succ
      exact congrArg₂ (net.condLayerProb _ _ _) h1 h2
    have hlast_term :
        net.condLayerProb (net.inLayerFinset ((Fin.last n).1 + 1))
          (net.inLayerFinset ((Fin.last n).1 + 2)) (t - ((Fin.last n).1 + 2))
          (U (Fin.last n).castSucc) (U (Fin.last n).succ) =
        net.condLayerProb (net.inLayerFinset (n + 1)) (net.inLayerFinset (n + 2)) (t - (n + 2))
          (U₀ (Fin.last n)) u_last :=
      congrArg₂ (net.condLayerProb _ _ _) (hU_cast (Fin.last n)) hU_last_succ
    rw [hprod, hlast_term]
    ring

private lemma stateDist_eq_telescopic (t : ℕ) (x : V → Bool) :
    ∀ (r : ℕ) (hr : 0 < r), r ≤ t →
      net.stateDist t x =
        ∑ U : (∀ m : Fin r, net.inLayerFinset (m.1 + 1) → Bool),
          net.condLayerProb (net.inLayerFinset 0) (net.inLayerFinset 1) (t - 1)
            (fun i ↦ x i.1) (U ⟨0, hr⟩) *
          (∏ m : Fin (r - 1),
            net.condLayerProb (net.inLayerFinset (m.1 + 1)) (net.inLayerFinset (m.1 + 2))
              (t - (m.1 + 2))
              (U ⟨m.1, Nat.lt_of_lt_pred m.2⟩) (U ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩)) *
          net.layerMarginalProb (net.inLayerFinset r) (t - r)
            (fun j ↦ U ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
              ⟨j.1, (Nat.sub_add_cancel hr).symm ▸ j.2⟩)
  | 0, hr, _ => (lt_irrefl 0 hr).elim
  | n + 1, _, hrt => stateDist_eq_telescopic_succ net t x n hrt

/-- Exact telescopic layer representation of `P(X^t = x)` on a nonempty directed acyclic contractor
network: for all `t ≥ d` (`d = maxPathLength > 0`), `stateDist t x` splits
into conditional layer probabilities from `Δ_in^d` up to `Δ_in^0 = V` under `chainLaw`. -/
theorem stateDist_eq_sum_condLayerProb_of_isAcyclic [Nonempty V] (hDAG : net.digraph.IsAcyclic)
    {t : ℕ} (ht : net.maxPathLength ≤ t) (x : V → Bool) :
    net.stateDist t x =
      ∑ U : (∀ m : Fin net.maxPathLength, net.inLayerFinset (m.1 + 1) → Bool),
        net.condLayerProb (net.inLayerFinset 0) (net.inLayerFinset 1) (t - 1)
          (fun i ↦ x i.1) (U ⟨0, net.maxPathLength_pos_of_isAcyclic hDAG⟩) *
        (∏ m : Fin (net.maxPathLength - 1),
          net.condLayerProb (net.inLayerFinset (m.1 + 1)) (net.inLayerFinset (m.1 + 2))
            (t - (m.1 + 2))
            (U ⟨m.1, Nat.lt_of_lt_pred m.2⟩) (U ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩)) *
        net.layerMarginalProb (net.inLayerFinset net.maxPathLength) (t - net.maxPathLength)
          (fun j ↦
            U ⟨net.maxPathLength - 1,
                Nat.sub_lt (net.maxPathLength_pos_of_isAcyclic hDAG) zero_lt_one⟩
              ⟨j.1, (Nat.sub_add_cancel (net.maxPathLength_pos_of_isAcyclic hDAG)).symm ▸ j.2⟩) :=
  stateDist_eq_telescopic net t x net.maxPathLength (net.maxPathLength_pos_of_isAcyclic hDAG) ht

/-- Explicit time-independent closed-form Bernoulli product formula for the stationary distribution
on a directed acyclic contractor network. -/
noncomputable def dagStationaryFormula (x : V → Bool) : ℝ :=
  if hd : 0 < net.maxPathLength then
    ∑ U : (∀ m : Fin net.maxPathLength, net.inLayerFinset (m.1 + 1) → Bool),
      net.layerKernel 0 (fun i ↦ x i.1) (U ⟨0, hd⟩) *
      (∏ m : Fin (net.maxPathLength - 1),
        net.layerKernel (m.1 + 1)
          (U ⟨m.1, Nat.lt_of_lt_pred m.2⟩) (U ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩)) *
      ∏ j : net.inLayerFinset net.maxPathLength,
        bernoulliMass (net.risk j.1)
          (U ⟨net.maxPathLength - 1, Nat.sub_lt hd zero_lt_one⟩
            ⟨j.1, (Nat.sub_add_cancel hd).symm ▸ j.2⟩)
  else
    net.initDist x

lemma dagStationaryFormula_def (x : V → Bool) :
    net.dagStationaryFormula x =
      if hd : 0 < net.maxPathLength then
        ∑ U : (∀ m : Fin net.maxPathLength, net.inLayerFinset (m.1 + 1) → Bool),
          net.layerKernel 0 (fun i ↦ x i.1) (U ⟨0, hd⟩) *
          (∏ m : Fin (net.maxPathLength - 1),
            net.layerKernel (m.1 + 1)
              (U ⟨m.1, Nat.lt_of_lt_pred m.2⟩) (U ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩)) *
          ∏ j : net.inLayerFinset net.maxPathLength,
            bernoulliMass (net.risk j.1)
              (U ⟨net.maxPathLength - 1, Nat.sub_lt hd zero_lt_one⟩
                ⟨j.1, (Nat.sub_add_cancel hd).symm ▸ j.2⟩)
      else
        net.initDist x := by rfl

/-- Unconditional form of `dagStationaryFormula` on a nonempty directed acyclic contractor network
(where `0 < maxPathLength` holds automatically). -/
lemma dagStationaryFormula_of_isAcyclic [Nonempty V] (hDAG : net.digraph.IsAcyclic)
    (x : V → Bool) :
    net.dagStationaryFormula x =
      ∑ U : (∀ m : Fin net.maxPathLength, net.inLayerFinset (m.1 + 1) → Bool),
        net.layerKernel 0 (fun i ↦ x i.1) (U ⟨0, net.maxPathLength_pos_of_isAcyclic hDAG⟩) *
        (∏ m : Fin (net.maxPathLength - 1),
          net.layerKernel (m.1 + 1)
            (U ⟨m.1, Nat.lt_of_lt_pred m.2⟩) (U ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩)) *
        ∏ j : net.inLayerFinset net.maxPathLength,
          bernoulliMass (net.risk j.1)
            (U ⟨net.maxPathLength - 1,
                Nat.sub_lt (net.maxPathLength_pos_of_isAcyclic hDAG) zero_lt_one⟩
              ⟨j.1,
                (Nat.sub_add_cancel (net.maxPathLength_pos_of_isAcyclic hDAG)).symm ▸ j.2⟩) := by
  have hd := net.maxPathLength_pos_of_isAcyclic hDAG
  simp [dagStationaryFormula_def, hd]

/-- Closed-form DAG distribution theorem: on a
nonempty directed acyclic contractor network, `stateDist t x = dagStationaryFormula x` for every
`t ≥ maxPathLength`. -/
theorem stateDist_eq_dagStationaryFormula_of_isAcyclic [Nonempty V] (hDAG : net.digraph.IsAcyclic)
    {t : ℕ} (ht : net.maxPathLength ≤ t) (x : V → Bool) :
    net.stateDist t x = net.dagStationaryFormula x := by
  rw [net.stateDist_eq_sum_condLayerProb_of_isAcyclic hDAG ht x,
    net.dagStationaryFormula_of_isAcyclic hDAG x]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [net.condLayerProb_inLayerFinset_eq_layerKernel,
    net.layerMarginalProb_inLayerFinset_maxPathLength hDAG]
  congr 2
  exact Finset.prod_congr rfl fun m _ ↦ net.condLayerProb_inLayerFinset_eq_layerKernel _ _ _ _

/-- On a nonempty directed acyclic contractor network, `stateDist t` stabilizes identically at step
`d = maxPathLength`: `P(X^t = x) = P(X^d = x)` for all `t ≥ d`. -/
theorem stateDist_eq_stateDist_maxPathLength_of_isAcyclic [Nonempty V]
    (hDAG : net.digraph.IsAcyclic) {t : ℕ} (ht : net.maxPathLength ≤ t) (x : V → Bool) :
    net.stateDist t x = net.stateDist net.maxPathLength x :=
  (net.stateDist_eq_dagStationaryFormula_of_isAcyclic hDAG ht x).trans
    (net.stateDist_eq_dagStationaryFormula_of_isAcyclic hDAG le_rfl x).symm

/-- Closed-form stationary distribution on a nonempty directed acyclic contractor network:
`stationaryDist x = dagStationaryFormula x`. -/
theorem stationaryDist_eq_dagStationaryFormula_of_isAcyclic [Nonempty V]
    (hDAG : net.digraph.IsAcyclic) (x : V → Bool) :
    net.stationaryDist x = net.dagStationaryFormula x := by
  have hev : (fun t : ℕ ↦ net.stateDist t x) =ᶠ[atTop] fun _ ↦ net.dagStationaryFormula x :=
    Filter.eventually_atTop.mpr ⟨net.maxPathLength,
      fun t ht ↦ net.stateDist_eq_dagStationaryFormula_of_isAcyclic hDAG ht x⟩
  exact tendsto_nhds_unique (net.tendsto_stateDist x) (tendsto_const_nhds.congr' hev.symm)

/-- On a nonempty directed acyclic contractor network, the stationary distribution equals the
step-`d` distribution `stateDist maxPathLength`. -/
theorem stationaryDist_eq_stateDist_maxPathLength_of_isAcyclic [Nonempty V]
    (hDAG : net.digraph.IsAcyclic) (x : V → Bool) :
    net.stationaryDist x = net.stateDist net.maxPathLength x :=
  (net.stationaryDist_eq_dagStationaryFormula_of_isAcyclic hDAG x).trans
    (net.stateDist_eq_dagStationaryFormula_of_isAcyclic hDAG le_rfl x).symm

/-- Exact finite-time stationarity on a nonempty directed acyclic contractor network:
`P(X^t = x) = π(x)` for all `t ≥ maxPathLength`. -/
theorem stateDist_eq_stationaryDist_of_isAcyclic [Nonempty V]
    (hDAG : net.digraph.IsAcyclic) {t : ℕ} (ht : net.maxPathLength ≤ t) (x : V → Bool) :
    net.stateDist t x = net.stationaryDist x :=
  (net.stateDist_eq_dagStationaryFormula_of_isAcyclic hDAG ht x).trans
    (net.stationaryDist_eq_dagStationaryFormula_of_isAcyclic hDAG x).symm

/-- Exact step-`d` process mixing on a nonempty directed acyclic contractor network:
`mixingTime ε ≤ maxPathLength` for every `ε ≥ 0`, sharpening the general `d + 1` coupling bound. -/
theorem mixingTime_le_maxPathLength_of_isAcyclic [Nonempty V]
    (hDAG : net.digraph.IsAcyclic) {ε : ℝ} (hε : 0 ≤ ε) :
    net.mixingTime ε ≤ net.maxPathLength := by
  rw [mixingTime_def]
  refine Nat.sInf_le (show tvDistVec net.stationaryDist (net.stateDist net.maxPathLength) ≤ ε
    from ?_)
  have heq : net.stateDist net.maxPathLength = net.stationaryDist :=
    funext (net.stateDist_eq_stationaryDist_of_isAcyclic hDAG le_rfl)
  rw [heq, tvDistVec_self]
  exact hε

end DagStationary

end ContractorNetwork

end Papers.arxiv_2511_05691
