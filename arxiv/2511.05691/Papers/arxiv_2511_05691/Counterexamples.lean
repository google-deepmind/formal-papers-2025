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

public import Papers.arxiv_2511_05691.StochasticMixing

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Counterexamples Documenting Source Discrepancies on Mixing Bounds and Trajectory Loss Convergence

This module provides general refutations and a self-contained three-node contractor network
witness (`errataWitnessNetwork`) backing both source-paper errata recorded in
`README.md#formalization-notes` for `arXiv:2511.05691v2`:

1. **Unguarded large-`ε` logarithmic mixing-time bound (`parts/stochastic_process.tex`, line 46,
   `\label{eq:tmix_bound}`)**:
   Display `(46)` in Theorem 2 (`\label{thm:mixing_time}`) states
   `t_mix(ε) ≤ 2 + 2 / (1 - ‖(A * W)^2‖) * log (n / ε)` for arbitrary `ε > 0` without restricting
   to `ε ≤ n`. On every nonempty contractor network `net`, setting `ε = |V| * exp 2 > 0` yields
   `net.mixingTime ε = 0` while the right-hand side is at most `-2 < 0`
   (`ContractorNetwork.tmix_bound_rhs_neg_at_card_mul_exp_two`). The sharp repaired bounds
   restricting to `ε ≤ |V|` (`ContractorNetwork.mixingTime_le_of_le_card`) or clamping the
   logarithm via `max 0 (log (|V| / ε))` (`ContractorNetwork.mixingTime_le_max_log`) are proved in
   `Papers/arxiv-2511.05691/StochasticMixing.lean`.
2. **Almost-sure vs. distributional convergence of global financial loss
   (`parts/stochastic_process.tex`, line 18)**:
   Following Lemma 3 (`\label{lem:markov_chain_stationary}`), line 18 asserts that pointwise
   convergence `P(X^t = x) → π(x)` and the continuous mapping theorem imply almost-sure
   convergence of `L(X^t)` as `t → ∞`. While distributional convergence holds (proved in
   `Papers/arxiv-2511.05691/Stationary.lean` as `tendsto_chainLaw_globalLoss_mem` and
   `tendsto_integral_comp_globalLoss_chainLaw`), on every contractor network possessing a
   principal `i₀` with `0 < β_{i₀}`, the trajectory `t ↦ L(X^t(ω))` fails to converge almost
   surely under `chainLaw` (`ContractorNetwork.not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos`).

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime_eq_zero_of_one_le`
- `Papers.«arxiv-2511.05691».ContractorNetwork.tmix_bound_rhs_neg_at_card_mul_exp_two`
- `Papers.«arxiv-2511.05691».ContractorNetwork.exists_tmix_bound_lt_mixingTime`
- `Papers.«arxiv-2511.05691».ContractorNetwork.integral_pair_succ_chainLaw`
- `Papers.«arxiv-2511.05691».ContractorNetwork.not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.not_exists_ae_tendsto_globalLoss`
- `Papers.«arxiv-2511.05691».errataWitnessNetwork`
- `Papers.«arxiv-2511.05691».errataWitnessNetwork_exists_tmix_bound_lt_mixingTime`
- `Papers.«arxiv-2511.05691».errataWitnessNetwork_not_ae_tendsto_globalLoss`

## Source correspondence

- `parts/stochastic_process.tex` (line 18): trajectory convergence
  remark following Lemma 3 (`\label{lem:markov_chain_stationary}`).
- `parts/stochastic_process.tex` (lines 37–48): Theorem 2
  (`\label{thm:mixing_time}`) and display `\label{eq:tmix_bound}` (line 46).

## Formalization notes

- Documents with machine-checked counterexamples both entries of
  `README.md#formalization-notes` on `arXiv:2511.05691v2`.
-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix.Norms.Operator

namespace ContractorNetwork

/-! ### 1. General Refutation of the Unguarded Large-`ε` Logarithmic Mixing Bound -/

section LargeEpsilonMixing

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Whenever `1 ≤ ε`, the process mixing time `net.mixingTime ε` vanishes because total variation
distance between probability distributions is at most `1` already at `t = 0`. -/
theorem mixingTime_eq_zero_of_one_le {ε : ℝ} (hε : 1 ≤ ε) :
    net.mixingTime ε = 0 := by
  rw [mixingTime_def]
  apply Nat.eq_zero_of_le_zero
  refine Nat.sInf_le ?_
  change tvDistVec net.stationaryDist (net.stateDist 0) ≤ ε
  exact (tvDistVec_le_one net.isProbDist_stationaryDist (net.isProbDist_stateDist 0)).trans hε

/-- On any nonempty contractor network, evaluating `net.mixingTime` at `ε = |V| * exp 2` gives
`0`. -/
theorem mixingTime_card_mul_exp_two_eq_zero [Nonempty V] :
    net.mixingTime ((Fintype.card V : ℝ) * Real.exp 2) = 0 := by
  apply net.mixingTime_eq_zero_of_one_le
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hexp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  nlinarith

/-- On every nonempty contractor network, at `ε = |V| * exp 2 > 0`, the process mixing time equals
`0` whereas the unguarded logarithmic expression `2 + 2 / (1 - ‖(A * W)^2‖) * log (|V| / ε)` is at
most `-2`, strictly below `net.mixingTime ε`. -/
theorem tmix_bound_rhs_neg_at_card_mul_exp_two [Nonempty V] :
    0 < (Fintype.card V : ℝ) * Real.exp 2 ∧
      net.mixingTime ((Fintype.card V : ℝ) * Real.exp 2) = 0 ∧
      2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
          Real.log ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * Real.exp 2)) ≤ -2 ∧
      2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
          Real.log ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) * Real.exp 2)) <
        (net.mixingTime ((Fintype.card V : ℝ) * Real.exp 2) : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set γ : ℝ := ‖(net.exposureMatrix * net.weight) ^ 2‖
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hε_pos : 0 < n * Real.exp 2 := mul_pos hn_pos (Real.exp_pos 2)
  have hmix : net.mixingTime (n * Real.exp 2) = 0 := net.mixingTime_card_mul_exp_two_eq_zero
  have hlog : Real.log (n / (n * Real.exp 2)) = -2 := by
    rw [div_mul_eq_div_div, div_self hn_pos.ne', one_div, Real.log_inv, Real.log_exp]
  have hγ_nn : 0 ≤ γ := norm_nonneg _
  have hγ_lt : γ < 1 := net.norm_propMatrix_sq_lt_one
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hdiv_ge : 2 ≤ 2 / (1 - γ) := (le_div_iff₀ h1γ_pos).mpr (by linarith)
  have hrhs_le : 2 + 2 / (1 - γ) * Real.log (n / (n * Real.exp 2)) ≤ -2 := by
    rw [hlog]
    nlinarith
  refine ⟨hε_pos, hmix, hrhs_le, ?_⟩
  rw [hmix, Nat.cast_zero]
  linarith

/-- On every nonempty contractor network, there exists `ε > 0` for which the unguarded logarithmic
bound `2 + 2 / (1 - ‖(A * W)^2‖) * log (|V| / ε)` is strictly less than `net.mixingTime ε`. -/
theorem exists_tmix_bound_lt_mixingTime [Nonempty V] :
    ∃ ε > 0,
      2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
        Real.log ((Fintype.card V : ℝ) / ε) < (net.mixingTime ε : ℝ) := by
  obtain ⟨hε, _, _, hlt⟩ := net.tmix_bound_rhs_neg_at_card_mul_exp_two
  exact ⟨(Fintype.card V : ℝ) * Real.exp 2, hε, hlt⟩

end LargeEpsilonMixing

/-! ### 2. General Refutation of Almost-Sure Trajectory Convergence of Global Financial Loss -/

section LossBounds

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- In the all-false configuration, global financial loss vanishes. -/
lemma globalLoss_false : net.globalLoss (fun _ ↦ false) = 0 := by
  rw [globalLoss_apply]
  simp

/-- Global financial loss is nonnegative on every failure configuration. -/
lemma globalLoss_nonneg (x : V → Bool) : 0 ≤ net.globalLoss x := by
  rw [globalLoss_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (net.loss_nonneg j) (failInd_nonneg x j)

/-- Global financial loss is bounded above by the total network loss `∑ j, net.loss j`. -/
lemma globalLoss_le_sum_loss (x : V → Bool) : net.globalLoss x ≤ ∑ j : V, net.loss j := by
  rw [globalLoss_apply]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_right (net.loss_nonneg j) (failInd_le_one x j)

end LossBounds

section TrajectoryNonConvergence

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Under the stationary distribution `stationaryDist`, the all-false state has strictly positive
mass. -/
lemma stationaryDist_false_pos : 0 < net.stationaryDist (fun _ ↦ false) :=
  (net.stationaryDist_pos_iff _).mpr net.isFeasibleState_false

/-- Bochner expectation of any two-step observable `g (ω t) (ω (t + 1))` under `chainLaw` expands
as the finite sum against `stateDist t x * transitionMatrix x y`. -/
theorem integral_pair_succ_chainLaw (g : (V → Bool) → (V → Bool) → ℝ) (t : ℕ) :
    ∫ ω, g (ω t) (ω (t + 1)) ∂net.chainLaw =
      ∑ x : V → Bool, ∑ y : V → Bool,
        net.stateDist t x * net.transitionMatrix x y * g x y := by
  let φ : (ℕ → V → Bool) → (V → Bool) × (V → Bool) := fun ω ↦ (ω t, ω (t + 1))
  let G : (V → Bool) × (V → Bool) → ℝ := fun xy ↦ g xy.1 xy.2
  have hm : AEMeasurable φ net.chainLaw :=
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
  have hpair : net.chainLaw.map φ =
      (net.isProbDist_stateDist t).toPMF.toMeasure ⊗ₘ net.transitionKernel := by
    have hstep := TauCeti.Probability.markovChainLaw_map_pair_succ
      (ν := net.isProbDist_initDist.toPMF.toMeasure) (κ := net.transitionKernel) t
    rw [chainLaw_def, hstep, ← chainLaw_def, net.chainLaw_map_eval t]
  have hmap : ∫ ω, g (ω t) (ω (t + 1)) ∂net.chainLaw = ∫ xy, G xy ∂(net.chainLaw.map φ) :=
    (integral_map hm (f := G) AEStronglyMeasurable.of_discrete).symm
  rw [hmap, hpair, Measure.integral_compProd (Integrable.of_finite (f := G)),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : ∫ y, G (x, y) ∂net.transitionKernel x =
      ∑ y : V → Bool, net.transitionMatrix x y * g x y := by
    rw [transitionKernel_def, Kernel.ofPMF_apply, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
      IsProbDist.toReal_toPMF_apply, smul_eq_mul]
  rw [hinner, measureReal_def, PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
    IsProbDist.toReal_toPMF_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm

/-- On any contractor network containing a principal `i₀` with strictly positive loss-given-default
`0 < net.loss i₀`, the global financial loss trajectory `t ↦ net.globalLoss (ω t)` does not
converge almost surely under `net.chainLaw`. -/
theorem not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos {i₀ : V}
    (hi₀ : net.IsPrincipal i₀) (hβ : 0 < net.loss i₀) :
    ¬ ∀ᵐ ω ∂net.chainLaw, ∃ c : ℝ, Tendsto (fun t ↦ net.globalLoss (ω t)) atTop (𝓝 c) := by
  intro h_as
  let x₀ : V → Bool := fun _ ↦ false
  let y₀ : V → Bool := fun j ↦ decide (j = i₀)
  have htrans_pos : 0 < net.transitionMatrix x₀ y₀ := by
    rw [net.transitionMatrix_pos_iff]
    intro o ho
    obtain ⟨j, hj⟩ := net.inNeighborFinset_nonempty_of_isPureObligee ho
    have hne : o ≠ i₀ := fun heq ↦ (net.isPrincipal_def i₀ ▸ hi₀) (heq ▸ ho)
    exact ⟨j, hj, by simp [x₀, y₀, hne]⟩
  have hy₀_loss : net.globalLoss y₀ = net.loss i₀ := by
    rw [globalLoss_apply]
    refine (Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [y₀, hj])
      (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)).trans (by simp [y₀])
  have hdiff_x₀y₀ : |net.globalLoss y₀ - net.globalLoss x₀| = net.loss i₀ := by
    rw [hy₀_loss, net.globalLoss_false, sub_zero, abs_of_pos hβ]
  let F : ℕ → (ℕ → V → Bool) → ℝ :=
    fun t ω ↦ |net.globalLoss (ω (t + 1)) - net.globalLoss (ω t)|
  have h_step_le (t : ℕ) :
      net.stateDist t x₀ * net.transitionMatrix x₀ y₀ * net.loss i₀ ≤
        ∫ ω, F t ω ∂net.chainLaw := by
    dsimp only [F]
    rw [net.integral_pair_succ_chainLaw (fun x y ↦ |net.globalLoss y - net.globalLoss x|) t,
      ← hdiff_x₀y₀]
    have hnn (x y : V → Bool) : 0 ≤ net.stateDist t x * net.transitionMatrix x y *
        |net.globalLoss y - net.globalLoss x| :=
      mul_nonneg (mul_nonneg ((net.isProbDist_stateDist t).nonneg x)
        (net.isStochasticMatrix_transitionMatrix.nonneg x y)) (abs_nonneg _)
    exact (Finset.single_le_sum (fun y _ ↦ hnn x₀ y) (Finset.mem_univ y₀)).trans
      (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y) (Finset.mem_univ x₀))
  let B : ℝ := 2 * ∑ j : V, net.loss j
  have hF_meas (t : ℕ) : AEStronglyMeasurable (F t) net.chainLaw := by
    have hm1 : Measurable (fun ω : ℕ → V → Bool ↦ net.globalLoss (ω (t + 1))) :=
      Measurable.of_discrete.comp (measurable_pi_apply (t + 1))
    have hm0 : Measurable (fun ω : ℕ → V → Bool ↦ net.globalLoss (ω t)) :=
      Measurable.of_discrete.comp (measurable_pi_apply t)
    exact (continuous_abs.measurable.comp (hm1.sub hm0)).aestronglyMeasurable
  have hF_bound (t : ℕ) : ∀ᵐ ω ∂net.chainLaw, ‖F t ω‖ ≤ B := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [F, B]
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h10 := net.globalLoss_nonneg (ω (t + 1))
    have h11 := net.globalLoss_le_sum_loss (ω (t + 1))
    have h00 := net.globalLoss_nonneg (ω t)
    have h01 := net.globalLoss_le_sum_loss (ω t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_lim : ∀ᵐ ω ∂net.chainLaw, Tendsto (fun t ↦ F t ω) atTop (𝓝 0) := by
    refine h_as.mono fun ω ⟨c, hc⟩ ↦ ?_
    have hsub : Tendsto (fun t ↦ net.globalLoss (ω (t + 1)) - net.globalLoss (ω t))
        atTop (𝓝 (c - c)) := (hc.comp (tendsto_add_atTop_nat 1)).sub hc
    rw [sub_self] at hsub
    simpa [F] using hsub.abs
  have h_int_zero : Tendsto (fun t ↦ ∫ ω, F t ω ∂net.chainLaw) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      hF_meas (integrable_const B) hF_bound hF_lim
  have h_low_lim :
      Tendsto (fun t ↦ net.stateDist t x₀ * net.transitionMatrix x₀ y₀ * net.loss i₀) atTop
        (𝓝 (net.stationaryDist x₀ * net.transitionMatrix x₀ y₀ * net.loss i₀)) :=
    ((net.tendsto_stateDist x₀).mul_const (net.transitionMatrix x₀ y₀)).mul_const (net.loss i₀)
  have hle_zero : net.stationaryDist x₀ * net.transitionMatrix x₀ y₀ * net.loss i₀ ≤ 0 :=
    le_of_tendsto_of_tendsto h_low_lim h_int_zero (Filter.Eventually.of_forall h_step_le)
  linarith [mul_pos (mul_pos net.stationaryDist_false_pos htrans_pos) hβ]

/-- On any contractor network containing a principal `i₀` with strictly positive loss-given-default
`0 < net.loss i₀`, there exists no random variable `Z : (ℕ → V → Bool) → ℝ` toward which
`t ↦ net.globalLoss (ω t)` converges almost surely under `net.chainLaw`. -/
theorem not_exists_ae_tendsto_globalLoss {i₀ : V}
    (hi₀ : net.IsPrincipal i₀) (hβ : 0 < net.loss i₀) :
    ¬ ∃ Z : (ℕ → V → Bool) → ℝ,
      ∀ᵐ ω ∂net.chainLaw, Tendsto (fun t ↦ net.globalLoss (ω t)) atTop (𝓝 (Z ω)) := by
  rintro ⟨Z, hZ⟩
  exact net.not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos hi₀ hβ
    (hZ.mono fun ω hω ↦ ⟨Z ω, hω⟩)

end TrajectoryNonConvergence

end ContractorNetwork

/-! ### 3. Concrete Three-Node Directed Acyclic Contractor Network Witness -/

section ConcreteWitness

private def errataWitnessDigraph : Digraph (Fin 3) where
  Adj j i := (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2)

private def errataWitnessWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) then 1 else 0

private noncomputable def errataWitnessRisk : Fin 3 → ℝ
  | 0 => 1 / 5
  | 1 => 1 / 10
  | 2 => 0

private noncomputable def errataWitnessExposure : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1

private def errataWitnessLoss : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 0

private lemma errataWitnessDigraph_inNeighborSet_zero :
    errataWitnessDigraph.inNeighborSet 0 = ∅ := by
  ext j; fin_cases j <;> simp [Digraph.inNeighborSet_def, errataWitnessDigraph]

private lemma errataWitnessDigraph_outNeighborSet_two :
    errataWitnessDigraph.outNeighborSet 2 = ∅ := by
  ext k; fin_cases k <;> simp [Digraph.outNeighborSet_def, errataWitnessDigraph]

private lemma eq_zero_of_errataWitness_inNeighborSet_empty {i : Fin 3}
    (hi : errataWitnessDigraph.inNeighborSet i = ∅) : i = 0 := by
  fin_cases i
  · rfl
  · exact (Set.eq_empty_iff_forall_notMem.mp hi 0
      (by simp [Digraph.inNeighborSet_def, errataWitnessDigraph])).elim
  · exact (Set.eq_empty_iff_forall_notMem.mp hi 1
      (by simp [Digraph.inNeighborSet_def, errataWitnessDigraph])).elim

private lemma eq_two_of_errataWitness_outNeighborSet_empty {i : Fin 3}
    (hi : errataWitnessDigraph.outNeighborSet i = ∅) : i = 2 := by
  fin_cases i
  · exact (Set.eq_empty_iff_forall_notMem.mp hi 1
      (by simp [Digraph.outNeighborSet_def, errataWitnessDigraph])).elim
  · exact (Set.eq_empty_iff_forall_notMem.mp hi 2
      (by simp [Digraph.outNeighborSet_def, errataWitnessDigraph])).elim
  · rfl

private lemma eq_one_of_errataWitness_intermediary {i : Fin 3}
    (hin : errataWitnessDigraph.inNeighborSet i ≠ ∅)
    (hout : errataWitnessDigraph.outNeighborSet i ≠ ∅) : i = 1 := by
  fin_cases i
  · exact (hin errataWitnessDigraph_inNeighborSet_zero).elim
  · rfl
  · exact (hout errataWitnessDigraph_outNeighborSet_two).elim

/-- Concrete three-node directed acyclic contractor network `0 → 1 → 2` on `Fin 3` consisting of a
pure principal `0` (`r_0 = 1/5`, `α_0 = 0`, `β_0 = 1`), an intermediary `1` (`w_{1,0} = 1`,
`r_1 = 1/10`, `α_1 = 1/4`, `β_1 = 1`), and a pure obligee `2` (`w_{2,1} = 1`, `r_2 = 0`,
`α_2 = 1`, `β_2 = 0`). -/
noncomputable def errataWitnessNetwork : ContractorNetwork (Fin 3) where
  digraph := errataWitnessDigraph
  weight := errataWitnessWeight
  risk := errataWitnessRisk
  exposure := errataWitnessExposure
  loss := errataWitnessLoss
  adj_iff_weight_pos i j := by
    fin_cases i <;> fin_cases j <;> simp [errataWitnessDigraph, errataWitnessWeight]
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [errataWitnessWeight]
  rowSum_weight_le_one i := by fin_cases i <;> norm_num [Fin.sum_univ_three, errataWitnessWeight]
  exposure_eq_zero_of_purePrincipal i hi := by
    rw [eq_zero_of_errataWitness_inNeighborSet_empty hi]; rfl
  rowSum_weight_eq_one_of_pureObligee i hi := by
    rw [eq_two_of_errataWitness_outNeighborSet_empty hi]
    norm_num [Fin.sum_univ_three, errataWitnessWeight]
  exposure_eq_one_of_pureObligee i hi := by
    rw [eq_two_of_errataWitness_outNeighborSet_empty hi]; rfl
  risk_eq_zero_of_pureObligee i hi := by
    rw [eq_two_of_errataWitness_outNeighborSet_empty hi]; rfl
  loss_eq_zero_of_pureObligee i hi := by
    rw [eq_two_of_errataWitness_outNeighborSet_empty hi]; rfl
  risk_pos_of_not_pureObligee i hi := by
    fin_cases i
    · norm_num [errataWitnessRisk]
    · norm_num [errataWitnessRisk]
    · exact (hi errataWitnessDigraph_outNeighborSet_two).elim
  risk_lt_one_of_not_pureObligee i hi := by
    fin_cases i
    · norm_num [errataWitnessRisk]
    · norm_num [errataWitnessRisk]
    · exact (hi errataWitnessDigraph_outNeighborSet_two).elim
  exposure_pos_of_intermediary i hin hout := by
    rw [eq_one_of_errataWitness_intermediary hin hout]; norm_num [errataWitnessExposure]
  exposure_lt_one_of_intermediary i hin hout := by
    rw [eq_one_of_errataWitness_intermediary hin hout]; norm_num [errataWitnessExposure]
  loss_nonneg i := by fin_cases i <;> norm_num [errataWitnessLoss]

@[simp]
lemma errataWitnessNetwork_adj_iff (j i : Fin 3) :
    errataWitnessNetwork.digraph.Adj j i ↔ (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) := by
  rfl

@[simp]
lemma errataWitnessNetwork_weight_apply (i j : Fin 3) :
    errataWitnessNetwork.weight i j = if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) then 1 else 0 := by
  rfl

@[simp] lemma errataWitnessNetwork_risk_zero : errataWitnessNetwork.risk 0 = 1 / 5 := by rfl
@[simp] lemma errataWitnessNetwork_risk_one : errataWitnessNetwork.risk 1 = 1 / 10 := by rfl
@[simp] lemma errataWitnessNetwork_risk_two : errataWitnessNetwork.risk 2 = 0 := by rfl
@[simp] lemma errataWitnessNetwork_exposure_zero : errataWitnessNetwork.exposure 0 = 0 := by rfl
@[simp] lemma errataWitnessNetwork_exposure_one : errataWitnessNetwork.exposure 1 = 1 / 4 := by rfl
@[simp] lemma errataWitnessNetwork_exposure_two : errataWitnessNetwork.exposure 2 = 1 := by rfl
@[simp] lemma errataWitnessNetwork_loss_zero : errataWitnessNetwork.loss 0 = 1 := by rfl
@[simp] lemma errataWitnessNetwork_loss_one : errataWitnessNetwork.loss 1 = 1 := by rfl
@[simp] lemma errataWitnessNetwork_loss_two : errataWitnessNetwork.loss 2 = 0 := by rfl

/-- Node `0` of `errataWitnessNetwork` is a pure principal. -/
lemma isPurePrincipal_errataWitnessNetwork_zero :
    errataWitnessNetwork.IsPurePrincipal 0 :=
  errataWitnessNetwork.isPurePrincipal_iff.mpr errataWitnessDigraph_inNeighborSet_zero

/-- Node `1` of `errataWitnessNetwork` is an intermediary. -/
lemma isIntermediary_errataWitnessNetwork_one :
    errataWitnessNetwork.IsIntermediary 1 :=
  errataWitnessNetwork.isIntermediary_iff.mpr
    ⟨fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (eq_zero_of_errataWitness_inNeighborSet_empty h),
     fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (eq_two_of_errataWitness_outNeighborSet_empty h)⟩

/-- Node `2` of `errataWitnessNetwork` is a pure obligee. -/
lemma isPureObligee_errataWitnessNetwork_two :
    errataWitnessNetwork.IsPureObligee 2 :=
  errataWitnessNetwork.isPureObligee_iff.mpr errataWitnessDigraph_outNeighborSet_two

/-- Node `0` of `errataWitnessNetwork` is a principal with unit loss-given-default. -/
lemma isPrincipal_errataWitnessNetwork_zero :
    errataWitnessNetwork.IsPrincipal 0 :=
  errataWitnessNetwork.isPrincipal_of_isPurePrincipal isPurePrincipal_errataWitnessNetwork_zero

/-- Every principal in `errataWitnessNetwork` has strictly positive loss-given-default. -/
lemma loss_pos_of_isPrincipal_errataWitnessNetwork {i : Fin 3}
    (hi : errataWitnessNetwork.IsPrincipal i) : 0 < errataWitnessNetwork.loss i := by
  fin_cases i
  · simp
  · simp
  · exact ((errataWitnessNetwork.isPrincipal_def 2 ▸ hi)
      isPureObligee_errataWitnessNetwork_two).elim

/-- The underlying directed graph of `errataWitnessNetwork` is acyclic. -/
theorem isAcyclic_errataWitnessNetwork : errataWitnessNetwork.digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨inferInstance, fun u v hadj ↦ ?_⟩
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Concrete three-node counterexample refuting the unguarded large-`ε` logarithmic mixing bound:
there exists `ε > 0` for which `2 + 2 / (1 - ‖(A * W)^2‖) * log (3 / ε)` is strictly smaller than
`errataWitnessNetwork.mixingTime ε`. -/
theorem errataWitnessNetwork_exists_tmix_bound_lt_mixingTime :
    ∃ ε > 0,
      2 + 2 / (1 - ‖(errataWitnessNetwork.exposureMatrix * errataWitnessNetwork.weight) ^ 2‖) *
        Real.log ((Fintype.card (Fin 3) : ℝ) / ε) <
        (errataWitnessNetwork.mixingTime ε : ℝ) :=
  errataWitnessNetwork.exists_tmix_bound_lt_mixingTime

/-- Concrete three-node counterexample refuting almost-sure trajectory convergence of global
financial loss under `errataWitnessNetwork.chainLaw`. -/
theorem errataWitnessNetwork_not_ae_tendsto_globalLoss :
    ¬ ∀ᵐ ω ∂errataWitnessNetwork.chainLaw,
      ∃ c : ℝ, Tendsto (fun t ↦ errataWitnessNetwork.globalLoss (ω t)) atTop (𝓝 c) :=
  errataWitnessNetwork.not_ae_tendsto_globalLoss_of_isPrincipal_loss_pos
    isPrincipal_errataWitnessNetwork_zero (by simp)

/-- Concrete three-node counterexample showing no random variable `Z` can be the almost-sure limit
of `t ↦ errataWitnessNetwork.globalLoss (ω t)` under `errataWitnessNetwork.chainLaw`. -/
theorem errataWitnessNetwork_not_exists_ae_tendsto_globalLoss :
    ¬ ∃ Z : (ℕ → Fin 3 → Bool) → ℝ, ∀ᵐ ω ∂errataWitnessNetwork.chainLaw,
      Tendsto (fun t ↦ errataWitnessNetwork.globalLoss (ω t)) atTop (𝓝 (Z ω)) :=
  errataWitnessNetwork.not_exists_ae_tendsto_globalLoss
    isPrincipal_errataWitnessNetwork_zero (by simp)

end ConcreteWitness

end Papers.arxiv_2511_05691
