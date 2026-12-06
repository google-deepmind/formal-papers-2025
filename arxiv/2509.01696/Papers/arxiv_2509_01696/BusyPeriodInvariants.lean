module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "Classification of
   Discrete-Time Queues", arXiv:2509.01696 (arXiv:2509.01696v1),
   https://arxiv.org/abs/2509.01696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01696.SchedulingCoherence
public import Papers.arxiv_2509_01696.BirthDeathClassification
public import PaperLib.Probability.Queueing.SamplePathLittle
public import PaperLib.Probability.Queueing.DiscreteBirthDeath

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Busy Servers, Busy Periods, and Coherent Invariants of Discrete-Time Queues

This module formalizes Section 6 (`\label{sec:invar}`, lines 929–1181) of Muhammad El-Taha,
*Classification of Discrete-Time Queues* (`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`)
under standard Lean axioms:

1. **Multi-server busy servers and utilization (Subsection 6.1)**: `serverBusyTime`, Lemma 6.1
proved both via per-server departure epochs and via sample-path
   $H = \lambda G$ on coherent non-preemptive multi-server service boxes ($U = \alpha ES$ and
   $L = L_q + \alpha ES$), Corollaries 6.2 and 6.3 ($I = 1 - \alpha ES$ and $1 - \pi(0) = \rho$),
   FCFS Lindley single-server instantiation, and Table 4 across all 30
   `B/Geom/1` regimes together with incoherent utilization discrepancies.
2. **Busy periods and cycle means (Subsection 6.2)**: `busyStartInd`, `idleStartInd`,
   `busyStartCount`, `idleStartCount`, alternation bounds, `nthBusyStart`, `nthIdleStart`,
   `busyCycleLength`, `busyPeriodLength`, `idlePeriodLength`, `cycleArrivalCount`, Lemma 6.4 on
   coherent invariance of $(B_k, C_k, I_k, E_k)$, the single-arrival
   empty-system bridge, and Theorem 6.5 deriving $I, C, B, E$.
3. **Applications (Subsection 6.2.1)**: Examples 1 (`B/G/1`), 2 (`B/Geom/1//N`), and 3 (`G/Geo/1`
   via existence and uniqueness of Hunter's root $\sigma \in (0, 1)$).

## Main declarations

- `Papers.arxiv_2509_01696.serverBusyTime`,
  `lemma_6_1_multiserver_busy_fraction_departures`,
  `observedWaitingQueueLength`, `observedBusyServers`,
  `observedQueueLength_eq_waiting_add_busy`,
  `lemma_6_1_coherent_busy_servers_and_queue_split`.
- `Papers.arxiv_2509_01696.corollary_6_2_single_server_utilization`,
  `corollary_6_3_coherent_idle_prob`, `fcfsDepartureTime`,
  `fcfs_single_server_work_conserving`.
- `Papers.arxiv_2509_01696.bGeom1NonEmptyProb`,
  `bGeom1NonEmptyProb_eq_one_sub_stationary_zero`, `table_4_bGeom1_nonempty_prob`,
  `bGeom1_incoherent_utilization_identities`.
- `Papers.arxiv_2509_01696.busyStartInd`, `idleStartInd`, `busyStartCount`, `idleStartCount`,
  `nthBusyStart`, `nthIdleStart`, `busyCycleLength`, `busyPeriodLength`, `idlePeriodLength`,
  `cycleArrivalCount`, `coherentArrivalEpoch`, `lemma_6_4_coherent_busy_period_invariance`,
  `busyStartCount_succ_eq_empty_arrivals`, `theorem_6_5_busy_period_means`.
- `Papers.arxiv_2509_01696.application_1_bG1_busy_period`, `finitePopArrival`,
  `finitePopService`, `application_2_finite_pop_bGeom1N`, `interArrivalPGF`,
  `existsUnique_gGeo1_hunter_root`, `gGeo1_hunter_sigma_star_bounds`,
  `application_3_gGeo1_hunter`.

## Source correspondence

All references below point to `Classification-DTQ-Aug25.TEX`
(`arXiv:2509.01696v1`):

- Subsection 6.1, Lemma 6.1 (`\label{lem:U}`, lines 952–987 & Remark on line 1009):
  `serverBusyTime`, `monotone_serverBusyTime`,
  `lemma_6_1_multiserver_busy_fraction_departures`, `observedWaitingQueueLength`,
  `observedBusyServers`, `observedQueueLength_eq_waiting_add_busy`,
  `lemma_6_1_coherent_busy_servers_and_queue_split`.
- Subsection 6.1, Corollary 6.2 (lines 989–998 & 1014) and Corollary 6.3 (lines 1000–1007):
  `corollary_6_2_single_server_utilization`, `corollary_6_3_coherent_idle_prob`,
  `fcfsDepartureTime`, `fcfs_single_server_work_conserving`.
- Subsection 6.1, Example & Table 4 (`\label{table-exp}`, lines 1020–1047):
  `bGeom1NonEmptyProb`, `bGeom1NonEmptyProb_eq_one_sub_stationary_zero`,
  `table_4_bGeom1_nonempty_prob`, `bGeom1_incoherent_utilization_identities`.
- Subsection 6.2, busy/idle cycle definitions & Lemma 6.4 (`\label{lem:busyP}`, lines 1057–1096):
  `busyStartInd`, `idleStartInd`, `busyStartCount`, `idleStartCount`,
  `busyStartCount_eq_idleStartCount_add`, `busyStartCount_sub_idleStartCount_bounds`,
  `nthBusyStart`, `nthIdleStart`, `nthBusyStart_pos_and_alternating`, `busyCycleLength`,
  `busyPeriodLength`, `idlePeriodLength`, `cycleArrivalCount`, `busyCycleLength_eq_add`,
  `card_empty_slots_cycle_eq_idlePeriodLength`, `coherentArrivalEpoch`,
  `lemma_6_4_coherent_busy_period_invariance`.
- Subsection 6.2, Theorem 6.5 (`\label{thm:busyperiod}`, lines 1097–1131):
  `busyStartCount_succ_eq_empty_arrivals`, `theorem_6_5_busy_period_means`.
- Subsection 6.2.1, Example 1 (`B/G/1`, lines 1141–1150): `application_1_bG1_busy_period`.
- Subsection 6.2.1, Example 2 (`B/Geom/1//N`, lines 1155–1163): `finitePopArrival`,
  `finitePopService`, `summable_finitePop_discreteBDWeight`, `finitePop_stationary_zero_pos`,
  `tsum_finitePop_effective_arrival_rate`, `application_2_finite_pop_bGeom1N`.
- Subsection 6.2.1, Example 3 (`G/Geo/1` and Hunter's fixed point, lines 1165–1179):
  `potPreArrival_coherent_iff`, `interArrivalPGF`, `existsUnique_gGeo1_hunter_root`,
  `gGeo1_hunter_sigma_star_bounds`, `application_3_gGeo1_hunter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_01696

open Filter Topology ProbabilityTheory MeasureTheory Finset
open scoped ENNReal

/-! ### Multi-server busy servers, utilization, and single-server Markovian regimes -/

/-- Cumulative busy time $Y_i(B, \tau) = \sum_{u = 1}^\tau \mathbf{1}\{u \in B_i\}$ of server $i$
over the discrete horizon $\{1, \dots, \tau\}$. -/
noncomputable def serverBusyTime {c : ℕ} (B : Fin c → Set ℕ) (i : Fin c) (τ : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 τ, (B i).indicator (fun _ ↦ (1 : ℝ)) u

lemma serverBusyTime_def {c : ℕ} (B : Fin c → Set ℕ) (i : Fin c) (τ : ℕ) :
    serverBusyTime B i τ = ∑ u ∈ Finset.Icc 1 τ, (B i).indicator (fun _ ↦ (1 : ℝ)) u := by rfl

/-- Monotonicity of `serverBusyTime B i` with respect to the horizon $\tau$. -/
theorem monotone_serverBusyTime {c : ℕ} (B : Fin c → Set ℕ) (i : Fin c) :
    Monotone (serverBusyTime B i) := fun _ _ hτ ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hτ) fun u _ _ ↦ by
    by_cases hu : u ∈ B i <;> simp [hu]

private lemma tendsto_succ_div_nat :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (show Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.add h0).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- When each server $i \in \mathrm{Fin}\,c$ has monotone unbounded departure epochs $D^i_n$ with
long-run departure rate $\alpha^i$, cumulative busy time at $D^i_n$ equal to the sum of completed
service requirements $\sum_{k = 0}^n S^i_k$, and Cesàro mean service time $ES$, the per-server busy
fractions converge to $\alpha^i ES$ along both $D^i_n$ and $\tau$, and the total mean number of
busy servers converges to $\alpha ES$ where $\alpha = \sum_i \alpha^i$. -/
theorem lemma_6_1_multiserver_busy_fraction_departures {c : ℕ} {B : Fin c → Set ℕ}
    {D_srv S_srv : Fin c → ℕ → ℕ} {α_srv : Fin c → ℝ} {α ES : ℝ}
    (hD_mono : ∀ i, Monotone (D_srv i)) (hD_top : ∀ i, Tendsto (D_srv i) atTop atTop)
    (hrate : ∀ i,
      Tendsto (fun τ : ℕ ↦ (discreteEventCount (D_srv i) τ : ℝ) / τ) atTop (𝓝 (α_srv i)))
    (hsum_α : ∑ i : Fin c, α_srv i = α)
    (hY : ∀ i n, serverBusyTime B i (D_srv i n) = ∑ k ∈ Finset.range (n + 1), (S_srv i k : ℝ))
    (hES : ∀ i, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S_srv i k : ℝ)) / n) atTop (𝓝 ES)) :
    (∀ i : Fin c, Tendsto (fun n : ℕ ↦ serverBusyTime B i (D_srv i n) / (D_srv i n : ℝ))
      atTop (𝓝 (α_srv i * ES))) ∧
    (∀ i : Fin c, Tendsto (fun τ : ℕ ↦ serverBusyTime B i τ / τ) atTop (𝓝 (α_srv i * ES))) ∧
    Tendsto (fun τ : ℕ ↦ ∑ i : Fin c, serverBusyTime B i τ / τ) atTop (𝓝 (α * ES)) := by
  have hES1 : ∀ i, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (S_srv i k : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 ES) := fun i ↦
    ((hES i).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
  have hdep : ∀ i : Fin c, Tendsto (fun n : ℕ ↦ serverBusyTime B i (D_srv i n) / (D_srv i n : ℝ))
      atTop (𝓝 (α_srv i * ES)) := fun i ↦ by
    have hα_nn : 0 ≤ α_srv i :=
      ge_of_tendsto' (hrate i) fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hinv_D : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (D_srv i n : ℝ)) atTop (𝓝 (α_srv i)) := by
      rcases eq_or_lt_of_le hα_nn with h0 | hpos
      · rw [← h0]
        refine (tendsto_inv_atTop_zero.comp ((tendsto_discreteEventCount_div_zero_iff
          (hD_mono i) (hD_top i)).mp (h0 ▸ hrate i))).congr' ?_
        filter_upwards [Filter.tendsto_atTop.mp (hD_top i) 1] with _ _ using by simp [inv_div]
      · have hinv := (((tendsto_discreteEventCount_div_iff_div_succ (hD_mono i) (hD_top i)
          hpos).mp (hrate i)).inv₀ (inv_ne_zero hpos.ne'))
        rw [inv_inv] at hinv; refine hinv.congr' ?_
        filter_upwards [Filter.tendsto_atTop.mp (hD_top i) 1] with _ _ using by rw [inv_div]
    refine (hinv_D.mul (hES1 i)).congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp (hD_top i) 1] with n hn
    have hDn : (D_srv i n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hY i n]; field_simp
  have hfull : ∀ i : Fin c,
      Tendsto (fun τ : ℕ ↦ serverBusyTime B i τ / τ) atTop (𝓝 (α_srv i * ES)) := fun i ↦ by
    let m := discreteEventCount (D_srv i)
    have hm_top := tendsto_discreteEventCount_atTop (hD_top i)
    have hlow := (hrate i).mul ((hES i).comp hm_top)
    have hhigh : Tendsto (fun τ : ℕ ↦ ((m τ : ℝ) / τ) * (((m τ : ℝ) + 1) / (m τ : ℝ)) *
        ((∑ k ∈ Finset.range (m τ + 1), (S_srv i k : ℝ)) / ((m τ : ℝ) + 1)))
        atTop (𝓝 (α_srv i * ES)) := by
      simpa using ((hrate i).mul (tendsto_succ_div_nat.comp hm_top)).mul ((hES1 i).comp hm_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_ <;> (
      filter_upwards [eventually_ge_atTop (max 1 (D_srv i 0))] with τ hτ
      have hm1 : 1 ≤ m τ := (succ_le_discreteEventCount_iff (hD_mono i) (hD_top i) (n := 0)).mpr
        ((le_max_right 1 _).trans hτ)
      have hm0 : (m τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega))
    · have hYle := monotone_serverBusyTime B i
        (arrival_pred_le_of_pos (hD_mono i) (hD_top i) hm1)
      rw [hY i (m τ - 1), Nat.sub_add_cancel hm1] at hYle
      dsimp only [Function.comp_apply]
      rw [show ((m τ : ℝ) / τ) * ((∑ k ∈ Finset.range (m τ), (S_srv i k : ℝ)) / (m τ : ℝ)) =
          (∑ k ∈ Finset.range (m τ), (S_srv i k : ℝ)) / τ by field_simp]
      exact div_le_div_of_nonneg_right hYle (Nat.cast_nonneg τ)
    · have hYle := monotone_serverBusyTime B i
        (lt_arrival_discreteEventCount (hD_mono i) (hD_top i) τ).le
      rw [hY i (m τ)] at hYle
      have hm1_ne : (m τ : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((m τ : ℝ) / τ) * (((m τ : ℝ) + 1) / (m τ : ℝ)) *
          ((∑ k ∈ Finset.range (m τ + 1), (S_srv i k : ℝ)) / ((m τ : ℝ) + 1)) =
          (∑ k ∈ Finset.range (m τ + 1), (S_srv i k : ℝ)) / τ by field_simp]
      exact div_le_div_of_nonneg_right hYle (Nat.cast_nonneg τ)
  have hsum_tend : ∀ s : Finset (Fin c),
      Tendsto (fun τ : ℕ ↦ ∑ i ∈ s, serverBusyTime B i τ / τ)
        atTop (𝓝 (∑ i ∈ s, α_srv i * ES)) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => simp only [Finset.sum_cons]; exact (hfull i).add ih
  refine ⟨hdep, hfull, ?_⟩
  simpa [← Finset.sum_mul, hsum_α] using hsum_tend Finset.univ

/-- Observed waiting-queue length $\sum_{k = 0}^\infty \mathbf{1}\{A'_k < u(\tau) \le A''_k\}$
counting customers waiting in the queue (excluding service) at observation instant $u(\tau)$. -/
noncomputable def observedWaitingQueueLength (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq : ℕ → ℕ) (τ : ℕ) : ℝ :=
  ∑' k : ℕ, ({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
    obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k}).indicator (fun _ ↦ (1 : ℝ)) k

lemma observedWaitingQueueLength_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq : ℕ → ℕ) (τ : ℕ) :
    observedWaitingQueueLength sr ep A Wq τ =
      ∑' k : ℕ, ({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k}).indicator
          (fun _ ↦ (1 : ℝ)) k := by rfl

/-- Observed busy-server count $\sum_{k = 0}^\infty \mathbf{1}\{A''_k < u(\tau) \le D'_k\}$
counting customers actively in service at observation instant $u(\tau)$. -/
noncomputable def observedBusyServers (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq D : ℕ → ℕ) (τ : ℕ) : ℝ :=
  ∑' k : ℕ, ({k : ℕ | scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
    obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator (fun _ ↦ (1 : ℝ)) k

lemma observedBusyServers_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq D : ℕ → ℕ) (τ : ℕ) :
    observedBusyServers sr ep A Wq D τ =
      ∑' k : ℕ, ({k : ℕ | scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator (fun _ ↦ (1 : ℝ)) k := by rfl

/-- Pointwise sample-path decomposition $L^o(u(\tau)) = L^o_q(u(\tau)) + B^o(u(\tau))$ on any
non-preemptive trajectory satisfying $D_k = A_k + W^q_k + S_k$ and $S_k \ge 1$ with
$A_k \to \infty$. -/
theorem observedQueueLength_eq_waiting_add_busy (sr : SchedulingRule) (ep : ObservationEpoch)
    {A Wq S D : ℕ → ℕ} (hA : Tendsto A atTop atTop) (hS : ∀ k, 1 ≤ S k)
    (hD : ∀ k, D k = A k + Wq k + S k) (τ : ℕ) :
    observedQueueLength sr ep A D τ =
      observedWaitingQueueLength sr ep A Wq τ + observedBusyServers sr ep A Wq D τ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hA (τ + 2))
  have hvan : ∀ k, N ≤ k → ¬ scheduledArrival sr A k < obsTime sr ep τ := fun k hk hlt ↦ by
    have hAk : (τ : ℝ) + 2 ≤ (A k : ℝ) := by exact_mod_cast hN k hk
    rw [scheduledArrival_def, obsTime_def, arrivalOffset_def, epochMark_def,
      subSlotOffset_def] at hlt
    rcases sr <;> rcases ep <;> dsimp only at hlt <;> linarith
  have hle_ab : ∀ k, scheduledArrival sr A k ≤ scheduledServiceStart sr A Wq k := fun k ↦ by
    rw [scheduledArrival_def, scheduledServiceStart_def]
    linarith [show (A k : ℝ) ≤ ((A k + Wq k : ℕ) : ℝ) from Nat.cast_le.mpr (Nat.le_add_right _ _)]
  have hle_bd : ∀ k, scheduledServiceStart sr A Wq k ≤ scheduledDeparture sr D k := fun k ↦ by
    rw [scheduledServiceStart_def, scheduledDeparture_def, arrivalOffset_def, departureOffset_def]
    have : ((A k + Wq k : ℕ) : ℝ) + 1 ≤ (D k : ℝ) := by
      have := hS k; have := hD k; exact_mod_cast (by omega : (A k + Wq k) + 1 ≤ D k)
    rcases sr <;> dsimp only <;> linarith
  have hsumW : Summable (({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k}).indicator (fun _ ↦ (1 : ℝ))) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ Set.indicator_of_notMem
      (fun (h : _ ∧ _) ↦ hvan k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)) h.1) _
  have hsumB : Summable (({k : ℕ | scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator (fun _ ↦ (1 : ℝ))) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ Set.indicator_of_notMem
      (fun (h : _ ∧ _) ↦ hvan k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
        (lt_of_le_of_lt (hle_ab k) h.1)) _
  rw [observedQueueLength_def, observedWaitingQueueLength_def, observedBusyServers_def,
    ← hsumW.tsum_add hsumB]
  refine tsum_congr fun k ↦ ?_
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
  by_cases hbu : obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k
  · have hdu : obsTime sr ep τ ≤ scheduledDeparture sr D k := le_trans hbu (hle_bd k)
    have hnb : ¬ scheduledServiceStart sr A Wq k < obsTime sr ep τ := not_lt.mpr hbu
    simp [hbu, hdu, hnb]
  · have hbu_lt : scheduledServiceStart sr A Wq k < obsTime sr ep τ := lt_of_not_ge hbu
    have hau : scheduledArrival sr A k < obsTime sr ep τ := lt_of_le_of_lt (hle_ab k) hbu_lt
    simp [hbu, hbu_lt, hau]

private lemma observedBusyServers_coherent_eq {sr : SchedulingRule} {ep : ObservationEpoch}
    {A Wq S D : ℕ → ℕ} (hS : ∀ k, 1 ≤ S k) (hD : ∀ k, D k = A k + Wq k + S k) (τ : ℕ)
    (hcoh : classifyRegime sr ep = .coherent) :
    observedBusyServers sr ep A Wq D τ =
      ∑' k : ℕ, if A k + Wq k < (if windowMode sr ep = .coherentLeft then τ + 1 else τ) ∧
        (if windowMode sr ep = .coherentLeft then τ + 1 else τ) ≤ D k then (1 : ℝ) else 0 := by
  rw [observedBusyServers_def]; refine tsum_congr fun k ↦ ?_
  have hk : (A k + Wq k) + 1 ≤ D k := by have := hS k; have := hD k; omega
  have hstart_eq : scheduledServiceStart sr A Wq k =
      scheduledArrival sr (fun m ↦ A m + Wq m) k :=
    by rw [scheduledServiceStart_def, scheduledArrival_def]
  have hiff := scheduled_iff_windowPred sr ep (A := fun m ↦ A m + Wq m) (D := D) hk τ
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hstart_eq]
  have hprop : (scheduledArrival sr (fun m ↦ A m + Wq m) k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k) ↔
      (A k + Wq k < (if windowMode sr ep = .coherentLeft then τ + 1 else τ) ∧
        (if windowMode sr ep = .coherentLeft then τ + 1 else τ) ≤ D k) := by
    rw [hiff, windowPred_def]
    rcases hm : windowMode sr ep with _ | _ | _ | _ | _
    · simp
    · simp
    all_goals rw [classifyRegime_def, hm] at hcoh; cases hcoh
  exact ite_congr (propext hprop) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma tendsto_cesaro_shift_succ {h : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun T : ℕ ↦ (∑ j ∈ Finset.Icc 1 T, h j) / (T : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, h (τ + 1)) / (T : ℝ)) atTop (𝓝 L) := by
  have hshift : ∀ T : ℕ, ∑ τ ∈ Finset.Icc 1 T, h (τ + 1) =
      (∑ j ∈ Finset.Icc 1 (T + 1), h j) - h 1 := fun T ↦ by
    induction T with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m + 1))]
      ring
  have hcomp : Tendsto (fun T : ℕ ↦ (∑ j ∈ Finset.Icc 1 (T + 1), h j) / ((T : ℝ) + 1))
      atTop (𝓝 L) := (hlim.comp (tendsto_add_atTop_nat 1)).congr fun T ↦ by simp
  have htail : Tendsto (fun T : ℕ ↦ h 1 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (show Tendsto (fun T : ℕ ↦ (((T : ℝ) + 1) / T) *
      ((∑ j ∈ Finset.Icc 1 (T + 1), h j) / ((T : ℝ) + 1)) - h 1 / T) atTop (𝓝 L) by
    simpa using (tendsto_succ_div_nat.mul hcomp).sub htail).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1 : (T : ℝ) + 1 ≠ 0 := by positivity
  rw [hshift T]; field_simp

/-- Across every coherent `(SchedulingRule, ObservationEpoch)` regime and every non-preemptive
multi-server sample path ($D_k = A_k + W^q_k + S_k$, $S_k \ge 1$, monotone unbounded arrivals $A$
with arrival rate $\alpha$, Cesàro mean queue wait $W_q$, and Cesàro mean service time $ES$), the
Cesàro mean of `observedBusyServers` converges to $\alpha ES$, `observedWaitingQueueLength`
converges to $\alpha W_q$, and `observedQueueLength` converges to $\alpha W_q + \alpha ES$. -/
theorem lemma_6_1_coherent_busy_servers_and_queue_split {sr : SchedulingRule}
    {ep : ObservationEpoch} (hcoh : classifyRegime sr ep = .coherent) {A Wq S D : ℕ → ℕ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hS : ∀ k, 1 ≤ S k)
    (hD : ∀ k, D k = A k + Wq k + S k) {α WqMean ES : ℝ}
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α))
    (hWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 WqMean))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES)) :
    Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedBusyServers sr ep A Wq D τ) / T)
        atTop (𝓝 (α * ES)) ∧
      Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedWaitingQueueLength sr ep A Wq τ) / T)
        atTop (𝓝 (α * WqMean)) ∧
      Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedQueueLength sr ep A D τ) / T)
        atTop (𝓝 (α * WqMean + α * ES)) := by
  have hα_nn : 0 ≤ α :=
    ge_of_tendsto' hlam fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let fsrv : ℕ → ℕ → ℝ := fun k j ↦ if A k + Wq k < j ∧ j ≤ D k then 1 else 0
  let Wseq : ℕ → ℝ := fun k ↦ ((Wq k + S k : ℕ) : ℝ)
  have hfsrv_nn : ∀ k j, 0 ≤ fsrv k j := fun _ _ ↦ by dsimp [fsrv]; split_ifs <;> norm_num
  have hfsrv_supp : ∀ (k j : ℕ), ¬ ((A k : ℝ) < (j : ℝ) ∧ (j : ℝ) ≤ (A k : ℝ) + Wseq k) →
      fsrv k j = 0 := fun k j hnot ↦
    ite_eq_right_iff.mpr fun h ↦ (hnot
      ⟨by exact_mod_cast lt_of_le_of_lt (Nat.le_add_right _ _) h.1,
        by dsimp [Wseq]; exact_mod_cast (show j ≤ A k + (Wq k + S k) by have := hD k; omega)⟩).elim
  have hGsrv : ∀ k, discreteCustomerCost fsrv k = (S k : ℝ) := fun k ↦ by
    have hle : A k + Wq k ≤ D k := by have := hD k; omega
    rw [discreteCustomerCost_def, ← natCast_discreteSojournTime_eq_tsum_ite
      (A := fun m ↦ A m + Wq m) (D := D) hle, discreteSojournTime_def, hD k]; simp
  have hWS : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Wseq k) / n)
      atTop (𝓝 (WqMean + ES)) := (hWq.add hES).congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Wseq]; push_cast; rfl)
  have hwin : α = 0 ∨ Tendsto (fun k : ℕ ↦ Wseq k / (A k : ℝ)) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hα_nn with h0 | hα_pos
    · exact Or.inl h0.symm
    · refine Or.inr ?_
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_succ_div_nat.inv₀ one_ne_zero
      have hstep0 : Tendsto (fun k : ℕ ↦ Wseq k / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have hsub := (hWS.comp (tendsto_add_atTop_nat 1)).sub (hnat.mul hWS)
        rw [one_mul, sub_self] at hsub; refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        simp only [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        field_simp; ring
      have hdiv := hstep0.div
        ((tendsto_discreteEventCount_div_iff_div_succ hmono hA hα_pos).mp hlam)
        (inv_ne_zero hα_pos.ne')
      rw [zero_div] at hdiv; refine hdiv.congr' ?_
      filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
      have hAk_ne : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Pi.div_apply]; field_simp
  have hces := tendsto_discreteSystemCostRate_cesaro hmono hA hfsrv_nn (fun _ ↦ Nat.cast_nonneg _)
    hfsrv_supp hα_nn hlam (by simpa [hGsrv] using hES) hwin
  have hbusy_lim : Tendsto
      (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedBusyServers sr ep A Wq D τ) / T)
      atTop (𝓝 (α * ES)) := by
    have hpt : ∀ τ, observedBusyServers sr ep A Wq D τ =
        discreteSystemCostRate fsrv (if windowMode sr ep = .coherentLeft then τ + 1 else τ) :=
      fun τ ↦ by rw [observedBusyServers_coherent_eq hS hD τ hcoh, discreteSystemCostRate_def]
    by_cases hm : windowMode sr ep = .coherentLeft
    · exact (tendsto_cesaro_shift_succ hces).congr fun T ↦ by simp [hpt, hm]
    · exact hces.congr fun T ↦ by simp [hpt, hm]
  have hAD : ∀ k, A k + 1 ≤ D k := fun k ↦ by have := hS k; have := hD k; omega
  have hQ_lim : Tendsto
      (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedQueueLength sr ep A D τ) / T)
      atTop (𝓝 (α * WqMean + α * ES)) := by
    have hWtot : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
        atTop (𝓝 (WqMean + ES)) := hWS.congr fun n ↦ by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [discreteSojournTime_def, hD k]; dsimp [Wseq]; congr 1; omega
    have hact := tendsto_discreteQueueLength_cesaro hmono hA
      (fun k ↦ Nat.le_of_succ_le (hAD k)) hα_nn hlam hWtot
    rw [mul_add] at hact
    rcases hm : windowMode sr ep with _ | _ | _ | _ | _
    · exact hact.congr fun T ↦ by
        congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm]
    · exact (tendsto_cesaro_shift_succ hact).congr fun T ↦ by
        congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm]; dsimp
          rw [discreteLeftQueueLength_eq_succ]
    all_goals rw [classifyRegime_def, hm] at hcoh; cases hcoh
  have hWq_lim : Tendsto
      (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T, observedWaitingQueueLength sr ep A Wq τ) / T)
      atTop (𝓝 (α * WqMean)) := by
    have hsub := hQ_lim.sub hbusy_lim; rw [add_sub_cancel_right] at hsub
    refine hsub.congr fun T ↦ ?_
    rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ by
      linarith [observedQueueLength_eq_waiting_add_busy sr ep hA hS hD τ]
  exact ⟨hbusy_lim, hWq_lim, hQ_lim⟩

/-- In a single-server discrete-time queue whose departure epochs $D_{\mathrm{srv}}$ are monotone
and unbounded with rate $\alpha$ and cumulative busy time $\sum_{k = 0}^n S_{\mathrm{srv}}(k)$ at
$D_{\mathrm{srv}}(n)$, the long-run server busy fraction equals $\alpha ES$ and the long-run idle
fraction equals $1 - \alpha ES$. -/
theorem corollary_6_2_single_server_utilization {B : Fin 1 → Set ℕ} {D_srv S_srv : ℕ → ℕ}
    {α ES : ℝ} (hD_mono : Monotone D_srv) (hD_top : Tendsto D_srv atTop atTop)
    (hrate : Tendsto (fun τ : ℕ ↦ (discreteEventCount D_srv τ : ℝ) / τ) atTop (𝓝 α))
    (hY : ∀ n, serverBusyTime B 0 (D_srv n) = ∑ k ∈ Finset.range (n + 1), (S_srv k : ℝ))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S_srv k : ℝ)) / n) atTop (𝓝 ES)) :
    Tendsto (fun τ : ℕ ↦ serverBusyTime B 0 τ / τ) atTop (𝓝 (α * ES)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ u ∈ Finset.Icc 1 τ, (B 0)ᶜ.indicator (fun _ ↦ (1 : ℝ)) u) / τ)
        atTop (𝓝 (1 - α * ES)) := by
  have hU := (lemma_6_1_multiserver_busy_fraction_departures (c := 1) (B := B)
    (D_srv := fun _ ↦ D_srv) (S_srv := fun _ ↦ S_srv) (α_srv := fun _ ↦ α) (α := α) (ES := ES)
    (fun _ ↦ hD_mono) (fun _ ↦ hD_top) (fun _ ↦ hrate) (by simp)
    (fun i n ↦ by rw [Fin.eq_zero i]; exact hY n) (fun _ ↦ hES)).2.1 0
  refine ⟨hU, (tendsto_const_nhds.sub hU).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
  have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp : (∑ u ∈ Finset.Icc 1 τ, (B 0)ᶜ.indicator (fun _ ↦ (1 : ℝ)) u) +
      serverBusyTime B 0 τ = (τ : ℝ) := by
    rw [serverBusyTime_def, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun u _ ↦
      (by by_cases hu : u ∈ B 0 <;> simp [hu] : _ + _ = (1 : ℝ)), Finset.sum_const, Nat.card_Icc]
    rw [show τ + 1 - 1 = τ by omega, nsmul_eq_mul, mul_one]
  field_simp; linarith

/-- In any coherent single-server work-conserving non-preemptive queue (mutual exclusion in service
and at least one customer in service whenever the system is non-empty), the long-run fraction of
observed non-empty epochs equals $\alpha ES$, and both the observed and actual empty-system
frequencies $\pi'(0)$ and $\pi(0)$ converge to $1 - \alpha ES$. -/
theorem corollary_6_3_coherent_idle_prob {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A Wq S D : ℕ → ℕ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hS : ∀ k, 1 ≤ S k)
    (hD : ∀ k, D k = A k + Wq k + S k)
    (hsingle : ∀ j k₁ k₂, A k₁ + Wq k₁ < j → j ≤ D k₁ → A k₂ + Wq k₂ < j → j ≤ D k₂ → k₁ = k₂)
    (hwork : ∀ j, (∃ k, A k < j ∧ j ≤ D k) → ∃ m, A m + Wq m < j ∧ j ≤ D m)
    {α WqMean ES : ℝ}
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α))
    (hWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 WqMean))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES)) :
    Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T,
        ({τ : ℕ | 0 < observedQueueLength sr ep A D τ}).indicator (fun _ ↦ (1 : ℝ)) τ) / T)
      atTop (𝓝 (α * ES)) ∧
    Tendsto (fun T : ℕ ↦ observedStateTime sr ep A D 0 T / T) atTop (𝓝 (1 - α * ES)) ∧
    Tendsto (fun T : ℕ ↦ actualStateTime A D 0 T / T) atTop (𝓝 (1 - α * ES)) := by
  have hAD : ∀ k, A k + 1 ≤ D k := fun k ↦ by have := hS k; have := hD k; omega
  have hbusy_lim := (lemma_6_1_coherent_busy_servers_and_queue_split hcoh hmono hA hS hD hlam hWq
    hES).1
  have hslot : ∀ j : ℕ, (∑' k : ℕ, if A k + Wq k < j ∧ j ≤ D k then (1 : ℝ) else 0) =
      if 0 < discreteQueueLength A D j then 1 else 0 := fun j ↦ by
    by_cases hne : 0 < discreteQueueLength A D j
    · obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hne
      obtain ⟨m, hm⟩ := hwork j ⟨k₀, (mem_discreteQueueSet_iff hA).mp hk₀⟩
      rw [tsum_eq_single m fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
        (hk (hsingle j k m h.1 h.2 hm.1 hm.2)).elim]
      simp [hm, hne]
    · have hz : ∀ k, (if A k + Wq k < j ∧ j ≤ D k then (1 : ℝ) else 0) = 0 := fun k ↦
        ite_eq_right_iff.mpr fun hk ↦ (hne (Finset.card_pos.mpr
          ⟨k, (mem_discreteQueueSet_iff hA).mpr
            ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hk.1, hk.2⟩⟩)).elim
      simp [hne, hz]
  have hpt : ∀ τ : ℕ, observedBusyServers sr ep A Wq D τ =
      ({τ : ℕ | 0 < observedQueueLength sr ep A D τ}).indicator (fun _ ↦ (1 : ℝ)) τ := fun τ ↦ by
    rw [observedBusyServers_coherent_eq hS hD τ hcoh, hslot]
    have hiff_pos : 0 < discreteQueueLength A D
        (if windowMode sr ep = .coherentLeft then τ + 1 else τ) ↔
        0 < observedQueueLength sr ep A D τ := by
      rw [observedQueueLength_eq_canonical sr ep hA hAD τ]
      rcases hm : windowMode sr ep with _ | _ | _ | _ | _
      · simp
      · simp [discreteLeftQueueLength_eq_succ]
      all_goals rw [classifyRegime_def, hm] at hcoh; cases hcoh
    by_cases hpos : 0 < observedQueueLength sr ep A D τ <;> simp [hpos, hiff_pos]
  have h1 : Tendsto (fun T : ℕ ↦ (∑ τ ∈ Finset.Icc 1 T,
      ({τ : ℕ | 0 < observedQueueLength sr ep A D τ}).indicator (fun _ ↦ (1 : ℝ)) τ) / T)
      atTop (𝓝 (α * ES)) := by simpa [hpt] using hbusy_lim
  have h2 : Tendsto (fun T : ℕ ↦ observedStateTime sr ep A D 0 T / T) atTop (𝓝 (1 - α * ES)) := by
    refine (tendsto_const_nhds.sub h1).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnn : ∀ τ, 0 ≤ observedQueueLength sr ep A D τ := fun τ ↦ by
      rw [observedQueueLength_def]; exact tsum_nonneg fun k ↦ by
        simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num
    have hsum_T : observedStateTime sr ep A D 0 T + ∑ τ ∈ Finset.Icc 1 T,
        ({τ : ℕ | 0 < observedQueueLength sr ep A D τ}).indicator (fun _ ↦ (1 : ℝ)) τ =
        (T : ℝ) := by
      rw [observedStateTime_def, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun τ _ ↦ (by
        rcases eq_or_lt_of_le (hnn τ) with h0 | hpos
        · simp [h0]
        · simp [hpos, hpos.ne'] : _ + _ = (1 : ℝ)), Finset.sum_const, Nat.card_Icc]
      rw [show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
    field_simp; linarith
  exact ⟨h1, h2, (tendsto_observedStateTime_div_iff_of_coherent hcoh hA hAD 0 (1 - α * ES)).mp h2⟩

/-- First-come-first-served Lindley departure epochs $D_0 = A_0 + S_0$ and
$D_{k + 1} = \max(A_{k + 1}, D_k) + S_{k + 1}$ for arrival epochs `A` and service times `S`. -/
def fcfsDepartureTime (A S : ℕ → ℕ) : ℕ → ℕ
  | 0 => A 0 + S 0
  | k + 1 => max (A (k + 1)) (fcfsDepartureTime A S k) + S (k + 1)

lemma fcfsDepartureTime_def (A S : ℕ → ℕ) (n : ℕ) :
    fcfsDepartureTime A S n = match n with
      | 0 => A 0 + S 0
      | k + 1 => max (A (k + 1)) (fcfsDepartureTime A S k) + S (k + 1) := by
  cases n <;> rfl

@[simp] lemma fcfsDepartureTime_zero (A S : ℕ → ℕ) :
    fcfsDepartureTime A S 0 = A 0 + S 0 := by rfl

@[simp] lemma fcfsDepartureTime_succ (A S : ℕ → ℕ) (k : ℕ) :
    fcfsDepartureTime A S (k + 1) =
      max (A (k + 1)) (fcfsDepartureTime A S k) + S (k + 1) := by rfl

/-- Every first-come-first-served single-server trajectory driven by monotone arrivals `A` and
positive service times `S` satisfies strict departure progress, non-preemptive decomposition,
single-server mutual exclusion, and work conservation. -/
theorem fcfs_single_server_work_conserving {A S : ℕ → ℕ} (hmono : Monotone A) (hS : ∀ k, 1 ≤ S k) :
    let D := fcfsDepartureTime A S
    let Wq := fun k ↦ D k - S k - A k
    (∀ k, A k + 1 ≤ fcfsDepartureTime A S k) ∧ (∀ k, D k = A k + Wq k + S k) ∧
      (∀ j k₁ k₂, A k₁ + Wq k₁ < j → j ≤ D k₁ → A k₂ + Wq k₂ < j → j ≤ D k₂ → k₁ = k₂) ∧
      (∀ j, (∃ k, A k < j ∧ j ≤ D k) → ∃ m, A m + Wq m < j ∧ j ≤ D m) := by
  intro D Wq
  have hD0 : D 0 = A 0 + S 0 := rfl
  have hDsucc : ∀ m, D (m + 1) = max (A (m + 1)) (D m) + S (m + 1) := fun _ ↦ rfl
  have hAS : ∀ k, A k + S k ≤ D k := fun k ↦ by
    rcases k with _ | m
    · rw [hD0]
    · rw [hDsucc m]; have := le_max_left (A (m + 1)) (D m); omega
  have hstart : ∀ k, A k + Wq k = D k - S k := fun k ↦ by dsimp [Wq]; have := hAS k; omega
  have hstart0 : A 0 + Wq 0 = A 0 := by rw [hstart 0, hD0]; omega
  have hstart_succ : ∀ m, A (m + 1) + Wq (m + 1) = max (A (m + 1)) (D m) := fun m ↦ by
    rw [hstart (m + 1), hDsucc m]; omega
  have hdecomp : ∀ k, D k = A k + Wq k + S k := fun k ↦ by have := hstart k; have := hAS k; omega
  have hord : ∀ k₁ k₂, k₁ < k₂ → D k₁ ≤ A k₂ + Wq k₂ := fun k₁ k₂ hlt ↦ by
    induction hlt with
    | refl => rw [hstart_succ]; exact le_max_right _ _
    | @step m _ ih =>
      have hm := hdecomp m
      have hmax := le_max_right (A (m + 1)) (D m)
      rw [hstart_succ m]; omega
  refine ⟨fun k ↦ by change A k + 1 ≤ D k; have := hAS k; have := hS k; omega, hdecomp,
    fun j k₁ k₂ h1 _ h2 _ ↦ ?_, fun j ⟨k, hk⟩ ↦ ?_⟩
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt <;>
      [linarith [hord k₁ k₂ hlt]; rfl; linarith [hord k₂ k₁ hgt]]
  · induction k with
    | zero => exact ⟨0, by rw [hstart0]; exact hk.1, hk.2⟩
    | succ k ih =>
      by_cases hgt : A (k + 1) + Wq (k + 1) < j
      · exact ⟨k + 1, hgt, hk.2⟩
      · rw [hstart_succ k] at hgt
        have hle1 : A (k + 1) ≤ max (A (k + 1)) (D k) := le_max_left _ _
        have hle2 := max_choice (A (k + 1)) (D k)
        exact ih ⟨lt_of_le_of_lt (hmono (Nat.le_succ k)) hk.1, by omega⟩

/-- Non-empty system probability $1 - \pi(0)$ of `B/Geom/1` for `(sr, ep)`, equal to $\rho = \alpha
/ \beta$ on coherent regimes, $\gamma = \alpha(1 - \beta) / (\beta(1 - \alpha))$ on sub-coherent
regimes, and $\rho + \alpha(1 - \rho)$ on super-coherent regimes. -/
noncomputable def bGeom1NonEmptyProb (sr : SchedulingRule) (ep : ObservationEpoch)
    (α β : ℝ) : ℝ :=
  let ρ := α / β
  let γ := α * (1 - β) / (β * (1 - α))
  match classifyRegime sr ep with
  | .coherent => ρ
  | .subCoherent => γ
  | .superCoherent => ρ + α * (1 - ρ)

lemma bGeom1NonEmptyProb_def (sr : SchedulingRule) (ep : ObservationEpoch) (α β : ℝ) :
    bGeom1NonEmptyProb sr ep α β =
      let ρ := α / β
      let γ := α * (1 - β) / (β * (1 - α))
      match classifyRegime sr ep with
      | .coherent => ρ
      | .subCoherent => γ
      | .superCoherent => ρ + α * (1 - ρ) := by rfl

/-- Exact identity `bGeom1NonEmptyProb sr ep α β = 1 - bGeomRegimeStationary sr ep α β 0` and
normalization `HasSum (bGeomRegimeStationary sr ep α β) 1` for subcritical `B/Geom/1` parameters
satisfying `0 ≤ α < β ≤ 1`. -/
theorem bGeom1NonEmptyProb_eq_one_sub_stationary_zero (sr : SchedulingRule) (ep : ObservationEpoch)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    bGeom1NonEmptyProb sr ep α β = 1 - bGeomRegimeStationary sr ep α β 0 ∧
      HasSum (bGeomRegimeStationary sr ep α β) 1 := by
  have hsum : HasSum (bGeomRegimeStationary sr ep α β) 1 := by
    rw [bGeomRegimeStationary_def]
    exact (theorem_5_1_bGeom1_all_classes (classifyRegime sr ep) hα0 hαβ hβ1).1
  obtain ⟨⟨hc0, _⟩, hsub, ⟨hsup0, _, _⟩⟩ := theorem_5_2_bGeom1_three_classes hα0 hαβ hβ1
  refine ⟨?_, hsum⟩
  rw [bGeom1NonEmptyProb_def, bGeomRegimeStationary_apply]
  rcases hc : classifyRegime sr ep
  · dsimp only; rw [hc0]; ring
  · dsimp only; rw [hsub 0, pow_zero, mul_one]; ring
  · dsimp only; rw [hsup0]; ring

/-- Exhaustive evaluation of the non-empty system probability $1 - \pi(0)$ of `B/Geom/1` across all
30 `(SchedulingRule, ObservationEpoch)` combinations. -/
theorem table_4_bGeom1_nonempty_prob (α β : ℝ) :
    let ρ := α / β
    let γ := α * (1 - β) / (β * (1 - α))
    let sup := ρ + α * (1 - ρ)
    (bGeom1NonEmptyProb .eas .randomObserver α β = γ ∧
      bGeom1NonEmptyProb .eas .outsideObserver α β = ρ ∧
      bGeom1NonEmptyProb .eas .potPreArrival α β = γ ∧
      bGeom1NonEmptyProb .eas .potPostArrival α β = ρ ∧
      bGeom1NonEmptyProb .eas .potPreDeparture α β = ρ ∧
      bGeom1NonEmptyProb .eas .potPostDeparture α β = γ) ∧
    (bGeom1NonEmptyProb .lasIA .randomObserver α β = ρ ∧
      bGeom1NonEmptyProb .lasIA .outsideObserver α β = γ ∧
      bGeom1NonEmptyProb .lasIA .potPreArrival α β = γ ∧
      bGeom1NonEmptyProb .lasIA .potPostArrival α β = ρ ∧
      bGeom1NonEmptyProb .lasIA .potPreDeparture α β = ρ ∧
      bGeom1NonEmptyProb .lasIA .potPostDeparture α β = γ) ∧
    (bGeom1NonEmptyProb .lasDA .randomObserver α β = sup ∧
      bGeom1NonEmptyProb .lasDA .outsideObserver α β = ρ ∧
      bGeom1NonEmptyProb .lasDA .potPreArrival α β = ρ ∧
      bGeom1NonEmptyProb .lasDA .potPostArrival α β = sup ∧
      bGeom1NonEmptyProb .lasDA .potPreDeparture α β = sup ∧
      bGeom1NonEmptyProb .lasDA .potPostDeparture α β = ρ) ∧
    (bGeom1NonEmptyProb .laAF .randomObserver α β = ρ ∧
      bGeom1NonEmptyProb .laAF .outsideObserver α β = ρ ∧
      bGeom1NonEmptyProb .laAF .potPreArrival α β = ρ ∧
      bGeom1NonEmptyProb .laAF .potPostArrival α β = sup ∧
      bGeom1NonEmptyProb .laAF .potPreDeparture α β = sup ∧
      bGeom1NonEmptyProb .laAF .potPostDeparture α β = ρ) ∧
    (bGeom1NonEmptyProb .laDF .randomObserver α β = ρ ∧
      bGeom1NonEmptyProb .laDF .outsideObserver α β = ρ ∧
      bGeom1NonEmptyProb .laDF .potPreArrival α β = γ ∧
      bGeom1NonEmptyProb .laDF .potPostArrival α β = ρ ∧
      bGeom1NonEmptyProb .laDF .potPreDeparture α β = ρ ∧
      bGeom1NonEmptyProb .laDF .potPostDeparture α β = γ) := by
  simp only [bGeom1NonEmptyProb_def, classifyRegime_def, windowMode_def, and_self]

/-- Observed utilization identities $\alpha(1 / \beta - 1) = \rho(1 - \beta) = \gamma(1 - \alpha)$
and $\alpha(1 / \beta + 1) = \rho(1 + \beta)$, together with the strict ordering
$\gamma < \rho < \rho + \alpha(1 - \rho)$ separating incoherent `B/Geom/1` non-empty probabilities
from the true server utilization $\rho$ whenever $0 < \alpha < \beta < 1$. -/
theorem bGeom1_incoherent_utilization_identities {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β)
    (hβ1 : β < 1) :
    let ρ := α / β
    let γ := α * (1 - β) / (β * (1 - α))
    (α * (1 / β - 1) = ρ * (1 - β) ∧ ρ * (1 - β) = γ * (1 - α)) ∧
      α * (1 / β + 1) = ρ * (1 + β) ∧ γ < ρ ∧ ρ < ρ + α * (1 - ρ) := by
  intro ρ γ
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have h1α : 0 < 1 - α := by linarith
  have h1ρ : 0 < 1 - ρ := by dsimp [ρ]; rw [sub_pos, div_lt_one hβ0]; exact hαβ
  refine ⟨⟨by dsimp [ρ]; field_simp [hβ0.ne'], by dsimp [ρ, γ]; field_simp [hβ0.ne', h1α.ne']⟩,
    by dsimp [ρ]; field_simp [hβ0.ne'], ?_, by linarith [mul_pos hα0 h1ρ]⟩
  dsimp [γ, ρ]; rw [div_lt_div_iff₀ (mul_pos hβ0 h1α) hβ0]
  nlinarith [mul_pos hα0 hβ0]

/-! ### Busy periods, coherent cycle invariance, and long-run cycle means -/

/-- Busy-period start indicator $a(j) = \mathbf{1}\{L(j - 1) = 0 \land L(j) \ge 1\}$. -/
def busyStartInd (L : ℕ → ℕ) (j : ℕ) : ℕ := if L (j - 1) = 0 ∧ 1 ≤ L j then 1 else 0

lemma busyStartInd_def (L : ℕ → ℕ) (j : ℕ) :
    busyStartInd L j = if L (j - 1) = 0 ∧ 1 ≤ L j then 1 else 0 := by rfl

/-- Idle-period start indicator $d(j) = \mathbf{1}\{L(j - 1) \ge 1 \land L(j) = 0\}$. -/
def idleStartInd (L : ℕ → ℕ) (j : ℕ) : ℕ := if 1 ≤ L (j - 1) ∧ L j = 0 then 1 else 0

lemma idleStartInd_def (L : ℕ → ℕ) (j : ℕ) :
    idleStartInd L j = if 1 ≤ L (j - 1) ∧ L j = 0 then 1 else 0 := by rfl

/-- Cumulative busy-period start count $A_B(0, \tau) = \sum_{j = 1}^\tau a(j)$ over $(0, \tau]$. -/
def busyStartCount (L : ℕ → ℕ) (τ : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 τ, busyStartInd L j

lemma busyStartCount_def (L : ℕ → ℕ) (τ : ℕ) :
    busyStartCount L τ = ∑ j ∈ Finset.Icc 1 τ, busyStartInd L j := by rfl

/-- Cumulative idle-period start count $D_B(0, \tau) = \sum_{j = 1}^\tau d(j)$ over $(0, \tau]$. -/
def idleStartCount (L : ℕ → ℕ) (τ : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 τ, idleStartInd L j

lemma idleStartCount_def (L : ℕ → ℕ) (τ : ℕ) :
    idleStartCount L τ = ∑ j ∈ Finset.Icc 1 τ, idleStartInd L j := by rfl

@[simp] lemma busyStartCount_zero (L : ℕ → ℕ) : busyStartCount L 0 = 0 := by simp [busyStartCount]
@[simp] lemma idleStartCount_zero (L : ℕ → ℕ) : idleStartCount L 0 = 0 := by simp [idleStartCount]

lemma busyStartCount_succ (L : ℕ → ℕ) (τ : ℕ) :
    busyStartCount L (τ + 1) = busyStartCount L τ + busyStartInd L (τ + 1) := by
  simp [busyStartCount, Finset.sum_Icc_succ_top (Nat.le_add_left 1 τ)]

lemma idleStartCount_succ (L : ℕ → ℕ) (τ : ℕ) :
    idleStartCount L (τ + 1) = idleStartCount L τ + idleStartInd L (τ + 1) := by
  simp [idleStartCount, Finset.sum_Icc_succ_top (Nat.le_add_left 1 τ)]

lemma monotone_busyStartCount (L : ℕ → ℕ) : Monotone (busyStartCount L) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

lemma monotone_idleStartCount (L : ℕ → ℕ) : Monotone (idleStartCount L) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

/-- Exact alternation identity $A_B(0, \tau) = D_B(0, \tau) + \mathbf{1}\{L(\tau) \ge 1\}$ for any
queue-length trajectory starting empty ($L(0) = 0$). -/
theorem busyStartCount_eq_idleStartCount_add {L : ℕ → ℕ} (hL0 : L 0 = 0) (τ : ℕ) :
    busyStartCount L τ = idleStartCount L τ + (if 1 ≤ L τ then 1 else 0) := by
  induction τ with
  | zero => simp [hL0]
  | succ m ih =>
    rw [busyStartCount_succ, idleStartCount_succ, ih]
    dsimp [busyStartInd, idleStartInd]
    by_cases h1 : 1 ≤ L m <;> by_cases h2 : 1 ≤ L (m + 1) <;>
      simp [h1, h2, show L m = 0 ↔ ¬ 1 ≤ L m by omega,
        show L (m + 1) = 0 ↔ ¬ 1 ≤ L (m + 1) by omega]

/-- Two-sided bound $0 \le A_B(0, \tau) - D_B(0, \tau) \le 1$ when $L(0) = 0$. -/
theorem busyStartCount_sub_idleStartCount_bounds {L : ℕ → ℕ} (hL0 : L 0 = 0) (τ : ℕ) :
    idleStartCount L τ ≤ busyStartCount L τ ∧ busyStartCount L τ - idleStartCount L τ ≤ 1 := by
  rw [busyStartCount_eq_idleStartCount_add hL0 τ]; split_ifs <;> omega

/-- Zero-indexed $(k + 1)$-st busy-period start instant $\inf\{\tau : k + 1 \le A_B(0, \tau)\}$. -/
noncomputable def nthBusyStart (L : ℕ → ℕ) (k : ℕ) : ℕ := sInf {τ : ℕ | k + 1 ≤ busyStartCount L τ}

lemma nthBusyStart_def (L : ℕ → ℕ) (k : ℕ) :
    nthBusyStart L k = sInf {τ : ℕ | k + 1 ≤ busyStartCount L τ} := by rfl

/-- Zero-indexed $(k + 1)$-st idle-period start instant $\inf\{\tau : k + 1 \le D_B(0, \tau)\}$. -/
noncomputable def nthIdleStart (L : ℕ → ℕ) (k : ℕ) : ℕ := sInf {τ : ℕ | k + 1 ≤ idleStartCount L τ}

lemma nthIdleStart_def (L : ℕ → ℕ) (k : ℕ) :
    nthIdleStart L k = sInf {τ : ℕ | k + 1 ≤ idleStartCount L τ} := by rfl

private lemma unit_step_sInf {N : ℕ → ℕ} (hN0 : N 0 = 0) (hmono : Monotone N)
    (hstep : ∀ τ, N (τ + 1) ≤ N τ + 1) (htop : Tendsto N atTop atTop) (k : ℕ) :
    1 ≤ sInf {τ : ℕ | k + 1 ≤ N τ} ∧ N (sInf {τ : ℕ | k + 1 ≤ N τ} - 1) = k ∧
      N (sInf {τ : ℕ | k + 1 ≤ N τ}) = k + 1 ∧
      ∀ τ, k + 1 ≤ N τ ↔ sInf {τ : ℕ | k + 1 ≤ N τ} ≤ τ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htop (k + 1))
  have hmem : k + 1 ≤ N (sInf {τ : ℕ | k + 1 ≤ N τ}) :=
    Nat.sInf_mem (s := {τ : ℕ | k + 1 ≤ N τ}) ⟨M, hM M le_rfl⟩
  have hu1 : 1 ≤ sInf {τ : ℕ | k + 1 ≤ N τ} := by
    by_contra hlt; have hu0 : sInf {τ : ℕ | k + 1 ≤ N τ} = 0 := by omega
    rw [hu0, hN0] at hmem; omega
  have hnot : N (sInf {τ : ℕ | k + 1 ≤ N τ} - 1) < k + 1 := by
    by_contra hge
    have hle := Nat.sInf_le (s := {τ : ℕ | k + 1 ≤ N τ}) (Nat.le_of_not_lt hge)
    omega
  have hle_step : N (sInf {τ : ℕ | k + 1 ≤ N τ}) ≤ N (sInf {τ : ℕ | k + 1 ≤ N τ} - 1) + 1 := by
    have h := hstep (sInf {τ : ℕ | k + 1 ≤ N τ} - 1); rwa [Nat.sub_add_cancel hu1] at h
  exact ⟨hu1, by omega, by omega, fun _ ↦ ⟨fun h ↦ Nat.sInf_le h, fun h ↦ hmem.trans (hmono h)⟩⟩

private lemma nthBusyStart_spec {L : ℕ → ℕ} (htop : Tendsto (busyStartCount L) atTop atTop)
    (k : ℕ) :
    1 ≤ nthBusyStart L k ∧ busyStartCount L (nthBusyStart L k) = k + 1 ∧
      1 ≤ L (nthBusyStart L k) ∧ ∀ τ, k + 1 ≤ busyStartCount L τ ↔ nthBusyStart L k ≤ τ := by
  have hstep : ∀ τ, busyStartCount L (τ + 1) ≤ busyStartCount L τ + 1 := fun τ ↦ by
    rw [busyStartCount_succ]; dsimp [busyStartInd]; split_ifs <;> omega
  obtain ⟨hu1, hpred, heq, hiff⟩ :=
    unit_step_sInf (busyStartCount_zero L) (monotone_busyStartCount L) hstep htop k
  change 1 ≤ nthBusyStart L k at hu1
  change busyStartCount L (nthBusyStart L k - 1) = k at hpred
  change busyStartCount L (nthBusyStart L k) = k + 1 at heq
  change ∀ τ, k + 1 ≤ busyStartCount L τ ↔ nthBusyStart L k ≤ τ at hiff
  have hinc := busyStartCount_succ L (nthBusyStart L k - 1)
  rw [Nat.sub_add_cancel hu1, heq, hpred] at hinc
  have hL : 1 ≤ L (nthBusyStart L k) := by
    dsimp [busyStartInd] at hinc
    split_ifs at hinc with h
    · exact h.2
    · omega
  exact ⟨hu1, heq, hL, hiff⟩

private lemma nthIdleStart_spec {L : ℕ → ℕ} (hL0 : L 0 = 0)
    (htop : Tendsto (busyStartCount L) atTop atTop) (k : ℕ) :
    1 ≤ nthIdleStart L k ∧ idleStartCount L (nthIdleStart L k) = k + 1 ∧
      L (nthIdleStart L k) = 0 ∧ ∀ τ, k + 1 ≤ idleStartCount L τ ↔ nthIdleStart L k ≤ τ := by
  have htopI : Tendsto (idleStartCount L) atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [Filter.tendsto_atTop.mp htop (M + 1)] with τ _
    have := busyStartCount_sub_idleStartCount_bounds hL0 τ; omega
  have hstep : ∀ τ, idleStartCount L (τ + 1) ≤ idleStartCount L τ + 1 := fun τ ↦ by
    rw [idleStartCount_succ]; dsimp [idleStartInd]; split_ifs <;> omega
  obtain ⟨hv1, hpred, heq, hiff⟩ :=
    unit_step_sInf (idleStartCount_zero L) (monotone_idleStartCount L) hstep htopI k
  change 1 ≤ nthIdleStart L k at hv1
  change idleStartCount L (nthIdleStart L k - 1) = k at hpred
  change idleStartCount L (nthIdleStart L k) = k + 1 at heq
  change ∀ τ, k + 1 ≤ idleStartCount L τ ↔ nthIdleStart L k ≤ τ at hiff
  have hinc := idleStartCount_succ L (nthIdleStart L k - 1)
  rw [Nat.sub_add_cancel hv1, heq, hpred] at hinc
  have hL : L (nthIdleStart L k) = 0 := by
    dsimp [idleStartInd] at hinc
    split_ifs at hinc with h
    · exact h.2
    · omega
  exact ⟨hv1, heq, hL, hiff⟩

/-- Strict alternation $1 \le U_k < V_k < U_{k + 1}$ of busy-period and idle-period start instants
whenever $L(0) = 0$ and `busyStartCount L` grows without bound. -/
theorem nthBusyStart_pos_and_alternating {L : ℕ → ℕ} (hL0 : L 0 = 0)
    (htop : Tendsto (busyStartCount L) atTop atTop) (k : ℕ) :
    1 ≤ nthBusyStart L k ∧ nthBusyStart L k < nthIdleStart L k ∧
      nthIdleStart L k < nthBusyStart L (k + 1) := by
  obtain ⟨hu1, _, hLU, hu_iff⟩ := nthBusyStart_spec htop k
  obtain ⟨_, hv_eq, hLV, hv_iff⟩ := nthIdleStart_spec hL0 htop k
  obtain ⟨_, hu2_eq, hLU2, _⟩ := nthBusyStart_spec htop (k + 1)
  have huv_le : nthBusyStart L k ≤ nthIdleStart L k := (hu_iff _).mp
    (by have := (busyStartCount_sub_idleStartCount_bounds hL0 (nthIdleStart L k)).1; omega)
  have hvu_le : nthIdleStart L k ≤ nthBusyStart L (k + 1) := (hv_iff _).mp (by
    have halt := busyStartCount_eq_idleStartCount_add hL0 (nthBusyStart L (k + 1))
    rw [hu2_eq, ite_eq_left_iff.mpr fun h ↦ (h hLU2).elim] at halt; omega)
  exact ⟨hu1, lt_of_le_of_ne huv_le fun e ↦ by rw [e, hLV] at hLU; omega,
    lt_of_le_of_ne hvu_le fun e ↦ by rw [← e, hLV] at hLU2; omega⟩

/-- Duration $C_{k + 1} = U_{k + 2} - U_{k + 1}$ of the $(k + 1)$-st busy cycle. -/
noncomputable def busyCycleLength (L : ℕ → ℕ) (k : ℕ) : ℕ :=
  nthBusyStart L (k + 1) - nthBusyStart L k

lemma busyCycleLength_def (L : ℕ → ℕ) (k : ℕ) :
    busyCycleLength L k = nthBusyStart L (k + 1) - nthBusyStart L k := by rfl

/-- Duration $B_{k + 1} = V_{k + 1} - U_{k + 1}$ of the $(k + 1)$-st busy period. -/
noncomputable def busyPeriodLength (L : ℕ → ℕ) (k : ℕ) : ℕ :=
  nthIdleStart L k - nthBusyStart L k

lemma busyPeriodLength_def (L : ℕ → ℕ) (k : ℕ) :
    busyPeriodLength L k = nthIdleStart L k - nthBusyStart L k := by rfl

/-- Duration $I_{k + 1} = U_{k + 2} - V_{k + 1}$ of the $(k + 1)$-st idle period. -/
noncomputable def idlePeriodLength (L : ℕ → ℕ) (k : ℕ) : ℕ :=
  nthBusyStart L (k + 1) - nthIdleStart L k

lemma idlePeriodLength_def (L : ℕ → ℕ) (k : ℕ) :
    idlePeriodLength L k = nthBusyStart L (k + 1) - nthIdleStart L k := by rfl

/-- Number of arrivals $E_{k + 1} = A(U_{k + 2}) - A(U_{k + 1})$ occurring during the $(k + 1)$-st
busy cycle. -/
noncomputable def cycleArrivalCount (A L : ℕ → ℕ) (k : ℕ) : ℕ :=
  discreteEventCount A (nthBusyStart L (k + 1)) - discreteEventCount A (nthBusyStart L k)

lemma cycleArrivalCount_def (A L : ℕ → ℕ) (k : ℕ) :
    cycleArrivalCount A L k = discreteEventCount A (nthBusyStart L (k + 1)) -
      discreteEventCount A (nthBusyStart L k) := by rfl

/-- Cycle decomposition $C_k = B_k + I_k$ into busy-period and idle-period durations. -/
theorem busyCycleLength_eq_add {L : ℕ → ℕ} (hL0 : L 0 = 0)
    (htop : Tendsto (busyStartCount L) atTop atTop) (k : ℕ) :
    busyCycleLength L k = busyPeriodLength L k + idlePeriodLength L k := by
  obtain ⟨_, h1, h2⟩ := nthBusyStart_pos_and_alternating hL0 htop k
  dsimp [busyCycleLength, busyPeriodLength, idlePeriodLength]; omega

/-- The number of empty slots $j \in (U_k, U_{k + 1}]$ satisfying $L(j) = 0$ equals the idle-period
duration `idlePeriodLength L k`. -/
theorem card_empty_slots_cycle_eq_idlePeriodLength {L : ℕ → ℕ} (hL0 : L 0 = 0)
    (htop : Tendsto (busyStartCount L) atTop atTop) (k : ℕ) :
    #{j ∈ Finset.Icc (nthBusyStart L k + 1) (nthBusyStart L (k + 1)) | L j = 0} =
      idlePeriodLength L k := by
  obtain ⟨_, _, _, hu_iff⟩ := nthBusyStart_spec htop k
  obtain ⟨_, _, _, hv_iff⟩ := nthIdleStart_spec hL0 htop k
  obtain ⟨_, _, hLU2, hu2_iff⟩ := nthBusyStart_spec htop (k + 1)
  obtain ⟨_, hUV, _⟩ := nthBusyStart_pos_and_alternating hL0 htop k
  have hfilt : {j ∈ Finset.Icc (nthBusyStart L k + 1) (nthBusyStart L (k + 1)) | L j = 0} =
      Finset.Ico (nthIdleStart L k) (nthBusyStart L (k + 1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    refine ⟨fun ⟨⟨hj1, hj2⟩, hj0⟩ ↦ ⟨(hv_iff j).mp ?_, lt_of_le_of_ne hj2 fun e ↦ ?_⟩,
      fun ⟨hj1, hj2⟩ ↦ ⟨⟨by omega, hj2.le⟩, ?_⟩⟩
    · have halt := busyStartCount_eq_idleStartCount_add hL0 j
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero] at halt
      rw [← halt, hu_iff]; omega
    · rw [e] at hj0; omega
    · by_contra hpos
      have halt := busyStartCount_eq_idleStartCount_add hL0 j
      rw [ite_eq_left_iff.mpr fun h ↦ by omega] at halt
      have := (hv_iff j).mpr hj1
      have := (hu2_iff j).mp (by omega); omega
  rw [hfilt, Nat.card_Ico, idlePeriodLength]

/-- Arrival slot index aligned with `windowMode sr ep` (`A k - 1` on `coherentLeft`, `A k`
otherwise). -/
def coherentArrivalEpoch (sr : SchedulingRule) (ep : ObservationEpoch) (A : ℕ → ℕ) (k : ℕ) : ℕ :=
  match windowMode sr ep with
  | .coherentLeft => A k - 1
  | _ => A k

lemma coherentArrivalEpoch_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A : ℕ → ℕ) (k : ℕ) :
    coherentArrivalEpoch sr ep A k = match windowMode sr ep with
      | .coherentLeft => A k - 1
      | _ => A k := by rfl

/-- Across every coherent `(SchedulingRule, ObservationEpoch)` regime and every sample path `(A, D)`
starting empty (`Monotone A`, `1 ≤ A 0`, `Tendsto A atTop atTop`, `∀ k, A k + 1 ≤ D k`) with
unbounded busy-period starts, the observed busy-period length, busy-cycle length, idle-period
length, and cycle arrival count coincide identically with the actual system quantities for every
cycle index $k$. -/
theorem lemma_6_4_coherent_busy_period_invariance {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A D : ℕ → ℕ} (hmono : Monotone A) (hA0 : 1 ≤ A 0)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k + 1 ≤ D k)
    (htop : Tendsto (busyStartCount (discreteQueueLength A D)) atTop atTop) (k : ℕ) :
    let L := discreteQueueLength A D
    let L_obs : ℕ → ℕ := fun τ ↦ ⌊observedQueueLength sr ep A D τ⌋₊
    L_obs 0 = 0 ∧ busyPeriodLength L_obs k = busyPeriodLength L k ∧
      busyCycleLength L_obs k = busyCycleLength L k ∧
      idlePeriodLength L_obs k = idlePeriodLength L k ∧
      cycleArrivalCount (coherentArrivalEpoch sr ep A) L_obs k = cycleArrivalCount A L k := by
  intro L L_obs; change Tendsto (busyStartCount L) atTop atTop at htop
  have hA_ge1 : ∀ m, 1 ≤ A m := fun m ↦ hA0.trans (hmono (Nat.zero_le m))
  have hL0 : L 0 = 0 := discreteQueueLength_zero A D
  have hL1 : L 1 = 0 := by
    have hq : discreteQueueSet A D 1 = ∅ := by
      ext m; rw [mem_discreteQueueSet_iff hA]; simp only [Finset.notMem_empty, iff_false]
      have := hA_ge1 m; omega
    simp [L, discreteQueueLength_def, hq]
  have hB1 : busyStartCount L 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, busyStartCount_succ, busyStartCount_zero]
    simp [busyStartInd, hL1]
  have hI1 : idleStartCount L 1 = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, idleStartCount_succ, idleStartCount_zero]
    simp [idleStartInd, hL0]
  rcases hm : windowMode sr ep with _ | _ | _ | _ | _
  · have heq : L_obs = L := by
      ext τ; dsimp [L_obs, L]; rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm]; simp
    have harr : coherentArrivalEpoch sr ep A = A := by ext m; simp [coherentArrivalEpoch, hm]
    simp [heq, harr, hL0]
  · have heq : L_obs = fun τ ↦ L (τ + 1) := by
      ext τ; dsimp [L_obs, L]; rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm]; dsimp
      rw [discreteLeftQueueLength_eq_succ]; simp
    have hB_shift : ∀ τ, busyStartCount L_obs τ = busyStartCount L (τ + 1) := fun τ ↦ by
      induction τ with
      | zero => rw [busyStartCount_zero, hB1]
      | succ j ih =>
        rw [busyStartCount_succ, ih, busyStartCount_succ L (j + 1)]; simp [busyStartInd, heq]
    have hI_shift : ∀ τ, idleStartCount L_obs τ = idleStartCount L (τ + 1) := fun τ ↦ by
      induction τ with
      | zero => rw [idleStartCount_zero, hI1]
      | succ j ih =>
        rw [idleStartCount_succ, ih, idleStartCount_succ L (j + 1)]; simp [idleStartInd, heq]
    have hsInf_ge : ∀ a : ℕ, sInf {τ : ℕ | a ≤ τ} = a := fun a ↦
      le_antisymm (Nat.sInf_le (s := {τ : ℕ | a ≤ τ}) (le_refl a))
        (Nat.sInf_mem (s := {τ : ℕ | a ≤ τ}) ⟨a, le_refl a⟩)
    have hU_eq : ∀ n, nthBusyStart L_obs n = nthBusyStart L n - 1 ∧ 2 ≤ nthBusyStart L n := by
      intro n; obtain ⟨hu1, _, _, hu_iff⟩ := nthBusyStart_spec htop n
      have hu2 : 2 ≤ nthBusyStart L n := by
        by_contra hlt; have hle := (hu_iff 1).mpr (by omega); rw [hB1] at hle; omega
      have hset : {τ : ℕ | n + 1 ≤ busyStartCount L_obs τ} =
          {τ : ℕ | nthBusyStart L n - 1 ≤ τ} := by
        ext τ; simp only [Set.mem_ofPred_eq, hB_shift, hu_iff]; omega
      exact ⟨by rw [nthBusyStart, hset, hsInf_ge], hu2⟩
    have hV_eq : ∀ n, nthIdleStart L_obs n = nthIdleStart L n - 1 ∧ 2 ≤ nthIdleStart L n := by
      intro n; obtain ⟨_, _, _, hv_iff⟩ := nthIdleStart_spec hL0 htop n
      obtain ⟨_, hUV, _⟩ := nthBusyStart_pos_and_alternating hL0 htop n
      have hv2 : 2 ≤ nthIdleStart L n := by have := (hU_eq n).2; omega
      have hset : {τ : ℕ | n + 1 ≤ idleStartCount L_obs τ} =
          {τ : ℕ | nthIdleStart L n - 1 ≤ τ} := by
        ext τ; simp only [Set.mem_ofPred_eq, hI_shift, hv_iff]; omega
      exact ⟨by rw [nthIdleStart, hset, hsInf_ge], hv2⟩
    have hA' : Tendsto (fun m ↦ A m - 1) atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
      filter_upwards [Filter.tendsto_atTop.mp hA (M + 1)] with m hm; omega
    have hcnt_eq : ∀ n, discreteEventCount (fun m ↦ A m - 1) (nthBusyStart L_obs n) =
        discreteEventCount A (nthBusyStart L n) := fun n ↦ by
      obtain ⟨hUn, hUn2⟩ := hU_eq n
      rw [hUn, discreteEventCount_def, discreteEventCount_def]; congr 1; ext m
      rw [mem_discreteEventSet_iff hA', mem_discreteEventSet_iff hA]; have := hA_ge1 m; omega
    obtain ⟨hUk, _⟩ := hU_eq k; obtain ⟨hUk1, _⟩ := hU_eq (k + 1); obtain ⟨hVk, _⟩ := hV_eq k
    refine ⟨by simp [heq, hL1], by dsimp [busyPeriodLength]; rw [hVk, hUk]; omega,
      by dsimp [busyCycleLength]; rw [hUk1, hUk]; omega,
      by dsimp [idlePeriodLength]; rw [hUk1, hVk]; omega, ?_⟩
    have harr : coherentArrivalEpoch sr ep A = fun m ↦ A m - 1 :=
      funext fun m ↦ by simp [coherentArrivalEpoch, hm]
    rw [cycleArrivalCount, harr, hcnt_eq, hcnt_eq, ← cycleArrivalCount]
  all_goals rw [classifyRegime_def, hm] at hcoh; cases hcoh

/-- On any single-arrival sample path (`StrictMono A`) with positive service times
(`∀ k, A k + 1 ≤ D k`), the cumulative busy-period start count $A_B(0, \tau + 1)$ equals the number
of arrivals in $[0, \tau]$ that find the queue empty. -/
theorem busyStartCount_succ_eq_empty_arrivals {A D : ℕ → ℕ} (hstrict : StrictMono A)
    (hAD : ∀ k, A k + 1 ≤ D k) (τ : ℕ) :
    busyStartCount (discreteQueueLength A D) (τ + 1) =
      #{m ∈ discreteEventSet A τ | discreteQueueLength A D (A m) = 0} := by
  have hA := hstrict.tendsto_atTop
  let L := discreteQueueLength A D
  have hsum_filt : ∀ t : ℕ, busyStartCount L (t + 1) =
      #{j ∈ Finset.range (t + 1) | L j = 0 ∧ 1 ≤ L (j + 1)} := fun t ↦ by
    induction t with
    | zero =>
      rw [zero_add, show (1 : ℕ) = 0 + 1 from rfl, busyStartCount_succ, busyStartCount_zero,
        zero_add, Finset.range_one, Finset.filter_singleton]
      dsimp [busyStartInd]; split_ifs <;> simp
    | succ s ih =>
      rw [busyStartCount_succ, ih, Finset.range_add_one (n := s + 1), Finset.filter_insert]
      dsimp [busyStartInd]; split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · omega
  rw [hsum_filt τ]; symm
  refine Finset.card_bij (fun m _ ↦ A m)
    (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ hstrict.injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, mem_discreteEventSet_iff hA, Finset.mem_range] at hm ⊢
    exact ⟨by omega, hm.2, Finset.one_le_card.mpr
      ⟨m, (mem_discreteQueueSet_iff hA).mpr ⟨Nat.lt_succ_self _, hAD m⟩⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hj; obtain ⟨hj_lt, hj0, hj1⟩ := hj
    obtain ⟨m, hm⟩ := Finset.one_le_card.mp hj1
    obtain ⟨hm1, hm2⟩ := (mem_discreteQueueSet_iff hA).mp hm
    have hAm : A m = j := by
      by_contra hne
      have hpos : 1 ≤ L j := Finset.one_le_card.mpr
        ⟨m, (mem_discreteQueueSet_iff hA).mpr ⟨by omega, by omega⟩⟩
      omega
    exact ⟨m, Finset.mem_filter.mpr ⟨(mem_discreteEventSet_iff hA).mpr (by omega), hAm.symm ▸ hj0⟩,
      hAm⟩

/-- When a queue-length trajectory starting empty ($L(0) = 0$) has positive long-run empty-state
frequency $\pi_0 > 0$, positive empty-state busy-start rate $\alpha_0 > 0$, and overall arrival
rate $\alpha$, the Cesàro means of the idle-period lengths, busy-cycle lengths, busy-period
lengths, and per-cycle arrival counts converge respectively to $1 / \alpha_0$,
$1 / (\alpha_0 \pi_0)$, $(1 - \pi_0) / (\alpha_0 \pi_0)$, and $\alpha / (\alpha_0 \pi_0)$. -/
theorem theorem_6_5_busy_period_means {A L : ℕ → ℕ} {π₀ α₀ α : ℝ} (hL0 : L 0 = 0)
    (hπ₀_pos : 0 < π₀) (hα₀_pos : 0 < α₀)
    (hπ₀ : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0) / τ)
      atTop (𝓝 π₀))
    (hα₀ : Tendsto (fun τ : ℕ ↦ (busyStartCount L τ : ℝ) /
      (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0)) atTop (𝓝 α₀))
    (hα : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (idlePeriodLength L k : ℝ)) / n)
        atTop (𝓝 (1 / α₀)) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyCycleLength L k : ℝ)) / n)
        atTop (𝓝 (1 / (α₀ * π₀))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyPeriodLength L k : ℝ)) / n)
        atTop (𝓝 ((1 - π₀) / (α₀ * π₀))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (cycleArrivalCount A L k : ℝ)) / n)
        atTop (𝓝 (α / (α₀ * π₀))) := by
  let Y₀ : ℕ → ℝ := fun τ ↦ ∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0
  have hrateB : Tendsto (fun τ : ℕ ↦ (busyStartCount L τ : ℝ) / τ) atTop (𝓝 (α₀ * π₀)) := by
    refine (hα₀.mul hπ₀).congr' ?_
    filter_upwards [hπ₀.eventually (lt_mem_nhds hπ₀_pos)] with τ hτ
    have hne : Y₀ τ ≠ 0 := fun h0 ↦ by dsimp [Y₀] at h0; rw [h0, zero_div] at hτ; linarith
    change ((busyStartCount L τ : ℝ) / Y₀ τ) * (Y₀ τ / τ) = _; field_simp [hne]
  have htopB : Tendsto (busyStartCount L) atTop atTop := by
    have hreal : Tendsto (fun τ : ℕ ↦ (busyStartCount L τ : ℝ)) atTop atTop :=
      (Filter.Tendsto.pos_mul_atTop (mul_pos hα₀_pos hπ₀_pos) hrateB
        tendsto_natCast_atTop_atTop).congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
        have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp)
    exact Filter.tendsto_atTop.mpr fun M ↦
      (Filter.tendsto_atTop.mp hreal (M : ℝ)).mono fun _ hτ ↦ by exact_mod_cast hτ
  let U := nthBusyStart L
  have hstrictU : StrictMono U := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨_, h1, h2⟩ := nthBusyStart_pos_and_alternating hL0 htopB k; exact lt_trans h1 h2
  have hU_top := hstrictU.tendsto_atTop
  have hcntU : ∀ τ, discreteEventCount U τ = busyStartCount L τ := fun τ ↦ by
    have hiff : ∀ k, k + 1 ≤ discreteEventCount U τ ↔ k + 1 ≤ busyStartCount L τ := fun k ↦
      (succ_le_discreteEventCount_iff hstrictU.monotone hU_top).trans
        ((nthBusyStart_spec htopB k).2.2.2 τ).symm
    refine le_antisymm ?_ ?_
    · cases h0 : discreteEventCount U τ with
      | zero => exact Nat.zero_le _
      | succ m => exact (hiff m).mp (by omega)
    · cases h0 : busyStartCount L τ with
      | zero => exact Nat.zero_le _
      | succ m => exact (hiff m).mpr (by omega)
  have hU_div : Tendsto (fun n : ℕ ↦ (U n : ℝ) / n) atTop (𝓝 (1 / (α₀ * π₀))) := by
    rw [one_div]; refine (tendsto_discreteEventCount_div_iff_div hstrictU.monotone hU_top
      (mul_pos hα₀_pos hπ₀_pos)).mp (by simpa [hcntU] using hrateB)
  have htel : ∀ (g : ℕ → ℝ) (n : ℕ), ∑ k ∈ Finset.range n, (g (k + 1) - g k) = g n - g 0 := by
    intro g n; induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hC_lim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyCycleLength L k : ℝ)) / n)
      atTop (𝓝 (1 / (α₀ * π₀))) := by
    refine (show Tendsto (fun n : ℕ ↦ (U n : ℝ) / n - (U 0 : ℝ) / n) atTop (𝓝 (1 / (α₀ * π₀))) by
      simpa using hU_div.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [← sub_div, ← htel (fun k ↦ (U k : ℝ)) n]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      (Nat.cast_sub (hstrictU (Nat.lt_add_one k)).le).symm
  have hI_lim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (idlePeriodLength L k : ℝ)) / n)
      atTop (𝓝 (1 / α₀)) := by
    have hY_step : ∀ k, (idlePeriodLength L k : ℝ) = Y₀ (U (k + 1)) - Y₀ (U k) := fun k ↦ by
      rw [← card_empty_slots_cycle_eq_idlePeriodLength hL0 htopB k]
      have hle : U k ≤ U (k + 1) := (hstrictU (Nat.lt_add_one k)).le
      have hunion : Finset.Icc 1 (U (k + 1)) =
          Finset.Icc 1 (U k) ∪ Finset.Icc (U k + 1) (U (k + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (U k)) (Finset.Icc (U k + 1) (U (k + 1))) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; omega
      dsimp [Y₀]; rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, Finset.sum_boole]
    have hmul : Tendsto (fun n : ℕ ↦ (Y₀ (U n) / (U n : ℝ)) * ((U n : ℝ) / n) - Y₀ (U 0) / n)
        atTop (𝓝 (1 / α₀)) := by
      rw [show (1 / α₀ : ℝ) = π₀ * (1 / (α₀ * π₀)) - 0 by
        field_simp [hα₀_pos.ne', hπ₀_pos.ne']; ring]
      exact ((hπ₀.comp hU_top).mul hU_div).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    have hUn_ne : (U n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (nthBusyStart_pos_and_alternating hL0 htopB n).1)
    simp_rw [hY_step]; rw [htel (fun k ↦ Y₀ (U k)) n]; field_simp [hUn_ne]
  have hB_lim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyPeriodLength L k : ℝ)) / n)
      atTop (𝓝 ((1 - π₀) / (α₀ * π₀))) := by
    rw [show (1 - π₀) / (α₀ * π₀) = 1 / (α₀ * π₀) - 1 / α₀ by
      field_simp [hα₀_pos.ne', hπ₀_pos.ne']]
    refine (hC_lim.sub hI_lim).congr fun n ↦ ?_
    rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hadd := congrArg (Nat.cast (R := ℝ)) (busyCycleLength_eq_add hL0 htopB k)
    push_cast at hadd; linarith
  have hE_lim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (cycleArrivalCount A L k : ℝ)) / n)
      atTop (𝓝 (α / (α₀ * π₀))) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((discreteEventCount A (U n) : ℝ) / (U n : ℝ)) *
        ((U n : ℝ) / n) - (discreteEventCount A (U 0) : ℝ) / n) atTop (𝓝 (α / (α₀ * π₀))) := by
      rw [show α / (α₀ * π₀) = α * (1 / (α₀ * π₀)) - 0 by ring]
      exact ((hα.comp hU_top).mul hU_div).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    have hUn_ne : (U n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (nthBusyStart_pos_and_alternating hL0 htopB n).1)
    have hstepE : ∀ k, (cycleArrivalCount A L k : ℝ) =
        (discreteEventCount A (U (k + 1)) : ℝ) - (discreteEventCount A (U k) : ℝ) := fun k ↦
      Nat.cast_sub (monotone_discreteEventCount A (hstrictU (Nat.lt_add_one k)).le)
    simp_rw [hstepE]; rw [htel (fun k ↦ (discreteEventCount A (U k) : ℝ)) n]; field_simp [hUn_ne]
  exact ⟨hI_lim, hC_lim, hB_lim, hE_lim⟩

/-! ### Applications to `B/G/1`, finite-population `B/Geom/1//N`, and `G/Geo/1` -/

/-- Long-run mean idle period $1 / \alpha$, busy cycle $1 / (\alpha(1 - \rho))$, busy period
$1 / (\beta(1 - \rho))$, and per-cycle arrivals $1 / (1 - \rho)$ for a stable coherent `B/G/1`
queue ($0 < \alpha < \beta$, $\rho = \alpha / \beta$) with empty-state probability $\pi(0) = 1 -
\rho$ and Bernoulli empty-state arrival rate $\alpha(0) = \alpha$. -/
theorem application_1_bG1_busy_period {A L : ℕ → ℕ} {α β : ℝ} (hL0 : L 0 = 0)
    (hα0 : 0 < α) (hαβ : α < β)
    (hπ₀ : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0) / τ)
      atTop (𝓝 (1 - α / β)))
    (hα₀ : Tendsto (fun τ : ℕ ↦ (busyStartCount L τ : ℝ) /
      (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0)) atTop (𝓝 α))
    (hα : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α)) :
    let ρ := α / β
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (idlePeriodLength L k : ℝ)) / n)
        atTop (𝓝 (1 / α)) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyCycleLength L k : ℝ)) / n)
        atTop (𝓝 (1 / (α * (1 - ρ)))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyPeriodLength L k : ℝ)) / n)
        atTop (𝓝 (1 / (β * (1 - ρ)))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (cycleArrivalCount A L k : ℝ)) / n)
        atTop (𝓝 (1 / (1 - ρ))) := by
  intro ρ
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have h1ρ : 0 < 1 - ρ := by dsimp [ρ]; rw [sub_pos, div_lt_one hβ0]; exact hαβ
  obtain ⟨hI, hC, hB, hE⟩ := theorem_6_5_busy_period_means hL0 h1ρ hα0 hπ₀ hα₀ hα
  have hBeq : (1 - (1 - ρ)) / (α * (1 - ρ)) = 1 / (β * (1 - ρ)) := by
    dsimp [ρ]; field_simp [hα0.ne', hβ0.ne', h1ρ.ne']; ring
  have hEeq : α / (α * (1 - ρ)) = 1 / (1 - ρ) := by field_simp [hα0.ne', h1ρ.ne']
  exact ⟨hI, hC, hBeq ▸ hB, hEeq ▸ hE⟩

/-- State-dependent finite-population arrival rate $\alpha_{\mathrm{fp}}(n) = (N - n)\alpha$ for
$n \le N$ and `0` for $n > N$. -/
def finitePopArrival (N : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  if n ≤ N then ((N - n : ℕ) : ℝ) * α else 0

lemma finitePopArrival_def (N : ℕ) (α : ℝ) (n : ℕ) :
    finitePopArrival N α n = if n ≤ N then ((N - n : ℕ) : ℝ) * α else 0 := by rfl

/-- Coherent single-server geometric service completion rate $\beta_{\mathrm{fp}}(0) = 0$ and
$\beta_{\mathrm{fp}}(n) = \beta$ for $n \ge 1$. -/
def finitePopService (β : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else β

lemma finitePopService_def (β : ℝ) (n : ℕ) :
    finitePopService β n = if n = 0 then 0 else β := by rfl

/-- Unconditional summability of the birth–death product weights `discreteBDWeight` for the
finite-population `B/Geom/1//N` queue. -/
theorem summable_finitePop_discreteBDWeight (N : ℕ) (α β : ℝ) :
    Summable (discreteBDWeight (finitePopArrival N α) (finitePopService β)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn; rw [discreteBDWeight_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hn)
    (by simp [discreteBDRatio_apply, finitePopArrival])

private lemma finitePop_ratio_nonneg {N : ℕ} {α β : ℝ} (hα0 : 0 < α) (hNα : (N : ℝ) * α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∀ j, 0 ≤ discreteBDRatio (finitePopArrival N α) (finitePopService β) j :=
  discreteBDRatio_nonneg_of_pos_den (fun n ↦ by
    dsimp [finitePopArrival]; split_ifs with hn
    · exact ⟨by positivity, lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N n)) hα0.le) hNα⟩
    · exact ⟨le_rfl, zero_lt_one⟩)
    (by simp [finitePopService]) (fun _ ↦ by simp [finitePopService, hβ0, hβ1])

/-- Strict positivity $\pi(0) > 0$ of the stationary empty-system probability in `B/Geom/1//N`
whenever $0 < \alpha$, $N\alpha < 1$, and $0 < \beta \le 1$. -/
theorem finitePop_stationary_zero_pos {N : ℕ} {α β : ℝ} (hα0 : 0 < α) (hNα : (N : ℝ) * α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    0 < discreteBDStationary (finitePopArrival N α) (finitePopService β) 0 := by
  have hγ := finitePop_ratio_nonneg hα0 hNα hβ0 hβ1
  have hsum := summable_finitePop_discreteBDWeight N α β
  rw [discreteBDStationary_of_summable hγ hsum 0, discreteBDWeight_zero]
  exact div_pos zero_lt_one (discreteBDNormConst_pos hγ hsum)

/-- Effective arrival-rate identity $\sum_{n = 0}^\infty \alpha_{\mathrm{fp}}(n)\pi(n) =
\alpha(N - L)$ for `B/Geom/1//N`, where $L = \sum_{n = 0}^\infty n \pi(n)$ is the stationary mean
queue length. -/
theorem tsum_finitePop_effective_arrival_rate {N : ℕ} {α β : ℝ} (hα0 : 0 < α)
    (hNα : (N : ℝ) * α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let π := discreteBDStationary (finitePopArrival N α) (finitePopService β)
    let L := ∑' n : ℕ, (n : ℝ) * π n
    (∑' n : ℕ, finitePopArrival N α n * π n) = α * ((N : ℝ) - L) := by
  intro π L
  have hγ := finitePop_ratio_nonneg hα0 hNα hβ0 hβ1
  have hsum := summable_finitePop_discreteBDWeight N α β
  have hπ_van : ∀ n ∉ Finset.range (N + 1), π n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    change discreteBDStationary (finitePopArrival N α) (finitePopService β) n = 0
    rw [discreteBDStationary_of_summable hγ hsum n, discreteBDWeight_def,
      Finset.prod_eq_zero (Finset.mem_range.mpr hn)
        (by simp [discreteBDRatio_apply, finitePopArrival]), zero_div]
  have h1 : ∑ n ∈ Finset.range (N + 1), π n = 1 := by
    rw [← tsum_discreteBDStationary hγ hsum]
    exact (tsum_eq_sum hπ_van).symm
  calc (∑' n : ℕ, finitePopArrival N α n * π n)
      = ∑ n ∈ Finset.range (N + 1), α * ((N : ℝ) * π n - (n : ℝ) * π n) := by
        rw [tsum_eq_sum fun n hn ↦ by rw [hπ_van n hn, mul_zero]]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        simp only [finitePopArrival, hle, ↓reduceIte, Nat.cast_sub hle]; ring
    _ = α * ((N : ℝ) * (∑ n ∈ Finset.range (N + 1), π n) -
          ∑ n ∈ Finset.range (N + 1), (n : ℝ) * π n) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = α * ((N : ℝ) - L) := by
        rw [h1, mul_one, show L = ∑ n ∈ Finset.range (N + 1), (n : ℝ) * π n from
          tsum_eq_sum fun n hn ↦ by rw [hπ_van n hn, mul_zero]]

/-- Long-run mean idle period $1 / (N\alpha)$, busy cycle $1 / (N\alpha \pi(0))$, busy period
$(1 - \pi(0)) / (N\alpha \pi(0))$, and per-cycle arrivals $(N - L) / (N\pi(0))$ for a coherent
finite-population `B/Geom/1//N` queue ($N \ge 1$, $0 < \alpha$, $N\alpha < 1$, $0 < \beta \le 1$).
-/
theorem application_2_finite_pop_bGeom1N {A L_path : ℕ → ℕ} {N : ℕ} {α β : ℝ} (hL0 : L_path 0 = 0)
    (hN : 1 ≤ N) (hα0 : 0 < α) (hNα : (N : ℝ) * α < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hπ₀ : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, if L_path j = 0 then (1 : ℝ) else 0) / τ)
      atTop (𝓝 (discreteBDStationary (finitePopArrival N α) (finitePopService β) 0)))
    (hα₀ : Tendsto (fun τ : ℕ ↦ (busyStartCount L_path τ : ℝ) /
      (∑ j ∈ Finset.Icc 1 τ, if L_path j = 0 then (1 : ℝ) else 0))
      atTop (𝓝 (finitePopArrival N α 0)))
    (hα : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ)
      atTop (𝓝 (∑' n : ℕ, finitePopArrival N α n *
        discreteBDStationary (finitePopArrival N α) (finitePopService β) n))) :
    let π := discreteBDStationary (finitePopArrival N α) (finitePopService β)
    let L := ∑' n : ℕ, (n : ℝ) * π n
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (idlePeriodLength L_path k : ℝ)) / n)
        atTop (𝓝 (1 / ((N : ℝ) * α))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyCycleLength L_path k : ℝ)) / n)
        atTop (𝓝 (1 / ((N : ℝ) * α * π 0))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyPeriodLength L_path k : ℝ)) / n)
        atTop (𝓝 ((1 - π 0) / ((N : ℝ) * α * π 0))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (cycleArrivalCount A L_path k : ℝ)) / n)
        atTop (𝓝 (((N : ℝ) - L) / ((N : ℝ) * π 0))) := by
  intro π L
  have hπ0_pos := finitePop_stationary_zero_pos hα0 hNα hβ0 hβ1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [show finitePopArrival N α 0 = (N : ℝ) * α by simp [finitePopArrival]] at hα₀
  rw [tsum_finitePop_effective_arrival_rate hα0 hNα hβ0 hβ1] at hα
  obtain ⟨hI, hC, hB, hE⟩ :=
    theorem_6_5_busy_period_means hL0 hπ0_pos (mul_pos hN_pos hα0) hπ₀ hα₀ hα
  have hEeq : α * ((N : ℝ) - L) / ((N : ℝ) * α * π 0) = ((N : ℝ) - L) / ((N : ℝ) * π 0) := by
    field_simp [hα0.ne', hN_pos.ne', hπ0_pos.ne']
  exact ⟨hI, hC, hB, hEeq ▸ hE⟩

/-- Among the five scheduling rules, exactly `lasDA` and `laAF` are coherent at potential
pre-arrival observation epochs. -/
theorem potPreArrival_coherent_iff (sr : SchedulingRule) :
    classifyRegime sr .potPreArrival = .coherent ↔ sr = .lasDA ∨ sr = .laAF := by
  rcases sr <;> decide

/-- Probability generating function $F^*(s) = \sum_{n = 0}^\infty P(T = n) s^n$ of a discrete
inter-arrival law `p : PMF ℕ`. -/
noncomputable def interArrivalPGF (p : PMF ℕ) (s : ℝ) : ℝ := ∑' n : ℕ, (p n).toReal * s ^ n

lemma interArrivalPGF_def (p : PMF ℕ) (s : ℝ) :
    interArrivalPGF p s = ∑' n : ℕ, (p n).toReal * s ^ n := by rfl

/-- For every inter-arrival law `p : PMF ℕ` with mean $1 / \alpha$ and parameters
$0 < \alpha < \beta < 1$, there exists a unique root $\sigma \in (0, 1)$ solving the fixed-point
equation $\sigma = F^*(\sigma \beta + 1 - \beta)$. -/
theorem existsUnique_gGeo1_hunter_root (p : PMF ℕ) {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hET : (∑' n : ℕ, (n : ℝ) * (p n).toReal) = 1 / α) :
    ∃! σ : ℝ, σ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ = interArrivalPGF p (σ * β + 1 - β) := by
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hp_sum : HasSum (fun n : ℕ ↦ (p n).toReal) 1 := by
    have hts : (∑' n : ℕ, (p n).toReal) = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun n ↦ p.apply_ne_top n, p.tsum_coe, ENNReal.toReal_one]
    have hsm : Summable (fun n : ℕ ↦ (p n).toReal) := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hts; norm_num at hts
    exact hts ▸ hsm.hasSum
  have hmean_sum : Summable (fun n : ℕ ↦ (n : ℝ) * (p n).toReal) := by
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hET; linarith [one_div_pos.mpr hα0]
  let Φ : ℝ → ℝ := fun s ↦ ∑' n : ℕ, β * (p n).toReal * ∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j
  have h_u : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < s * β + 1 - β ∧ s * β + 1 - β ≤ 1 :=
    fun s ⟨hs0, hs1⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  have hΦ_bound : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖β * (p n).toReal * ∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j‖ ≤
        β * ((n : ℝ) * (p n).toReal) := fun n s hs ↦ by
    obtain ⟨hu0, hu1⟩ := h_u s hs
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hβ0.le ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hu0.le j))]
    have hgeom : ∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j ≤ (n : ℝ) := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦ pow_le_one₀ hu0.le hu1
    calc β * (p n).toReal * ∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j
        ≤ β * (p n).toReal * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hβ0.le ENNReal.toReal_nonneg)
      _ = β * ((n : ℝ) * (p n).toReal) := by ring
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) :=
    continuousOn_tsum (fun _ ↦ by fun_prop) (hmean_sum.mul_left β) hΦ_bound
  have hfactor : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 - interArrivalPGF p (s * β + 1 - β) = (1 - s) * Φ s := fun s hs ↦ by
    obtain ⟨hu0, hu1⟩ := h_u s hs
    have hpgf_sum : Summable (fun n : ℕ ↦ (p n).toReal * (s * β + 1 - β) ^ n) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hu0.le n))
        (fun n ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hu0.le hu1))
        hp_sum.summable
    have h1 : (1 : ℝ) - interArrivalPGF p (s * β + 1 - β) =
        (∑' n : ℕ, (p n).toReal) - interArrivalPGF p (s * β + 1 - β) := by rw [hp_sum.tsum_eq]
    rw [h1, interArrivalPGF_def, ← hp_sum.summable.tsum_sub hpgf_sum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hg := geom_sum_mul_neg (s * β + 1 - β) n
    rw [show 1 - (s * β + 1 - β) = (1 - s) * β by ring] at hg
    calc (p n).toReal - (p n).toReal * (s * β + 1 - β) ^ n =
          (p n).toReal * (1 - (s * β + 1 - β) ^ n) := by ring
      _ = (p n).toReal * ((∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j) * ((1 - s) * β)) := by
          rw [hg]
      _ = (1 - s) * (β * (p n).toReal * ∑ j ∈ Finset.range n, (s * β + 1 - β) ^ j) := by ring
  have hex_pos : ∃ m : ℕ, 2 ≤ m ∧ 0 < (p m).toReal := by
    by_contra hall; push Not at hall
    have hts_le : (∑' n : ℕ, (n : ℝ) * (p n).toReal) ≤ ∑' n : ℕ, (p n).toReal :=
      hmean_sum.tsum_le_tsum (fun n ↦ by
        rcases n with _ | _ | k <;> [simp; simp;
          simp [le_antisymm (hall (k + 2) (by omega)) ENNReal.toReal_nonneg]]) hp_sum.summable
    rw [hET, hp_sum.tsum_eq, one_div_le hα0 zero_lt_one, one_div_one] at hts_le; linarith
  obtain ⟨m, hm2, hpm⟩ := hex_pos
  have hΦ0 : Φ 0 < 1 := by
    have hf0 := hfactor 0 ⟨le_rfl, zero_le_one⟩; rw [sub_zero, one_mul] at hf0
    have hu0 : 0 < 0 * β + 1 - β := by linarith
    have hsm : Summable (fun n : ℕ ↦ (p n).toReal * (0 * β + 1 - β) ^ n) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hu0.le n))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hu0.le (by linarith)))
        hp_sum.summable
    have hpos : 0 < interArrivalPGF p (0 * β + 1 - β) := lt_of_lt_of_le
      (mul_pos hpm (pow_pos hu0 m))
      (hsm.le_tsum m fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hu0.le n))
    linarith
  have hΦ1 : 1 < Φ 1 := by
    have h1 : Φ 1 = β * (1 / α) := by
      rw [← hET, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      rw [show 1 * β + 1 - β = 1 by ring]; simp; ring
    rw [h1, mul_one_div, one_lt_div hα0]; exact hαβ
  have hΦ_strict : StrictMonoOn Φ (Set.Ioo 0 1) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    obtain ⟨hu1_0, _⟩ := h_u s₁ ⟨hs₁.1.le, hs₁.2.le⟩
    have hu_lt : s₁ * β + 1 - β < s₂ * β + 1 - β := by nlinarith
    refine Summable.tsum_lt_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (mul_nonneg hβ0.le ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hu1_0.le _))
      (fun _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hu1_0.le hu_lt.le _)
        (mul_nonneg hβ0.le ENNReal.toReal_nonneg))
      (i := m) (mul_lt_mul_of_pos_left (Finset.sum_lt_sum
        (fun _ _ ↦ pow_le_pow_left₀ hu1_0.le hu_lt.le _)
        ⟨1, Finset.mem_range.mpr (by omega), by simpa using hu_lt⟩) (mul_pos hβ0 hpm))
      (Summable.of_norm_bounded (hmean_sum.mul_left β) fun n ↦ hΦ_bound n s₂ ⟨hs₂.1.le, hs₂.2.le⟩)
  have hiff_root : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      s = interArrivalPGF p (s * β + 1 - β) ↔ Φ s = 1 := fun s hs ↦ by
    have hf := hfactor s ⟨hs.1.le, hs.2.le⟩
    exact ⟨fun h ↦ mul_left_cancel₀ (sub_ne_zero.mpr hs.2.ne') (by linarith),
      fun h ↦ by rw [h, mul_one] at hf; linarith⟩
  obtain ⟨σ, hσ_mem, hΦσ⟩ := intermediate_value_Ioo zero_le_one hΦ_cont ⟨hΦ0, hΦ1⟩
  refine ⟨σ, ⟨hσ_mem, (hiff_root σ hσ_mem).mpr hΦσ⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hΦy := (hiff_root y hy_mem).mp hy_eq
  rcases lt_trichotomy y σ with hlt | rfl | hgt <;>
    [linarith [hΦ_strict hy_mem hσ_mem hlt]; rfl; linarith [hΦ_strict hσ_mem hy_mem hgt]]

/-- Strict bounds $0 < \sigma^* < 1$ on $\sigma^* = \sigma / (\sigma \beta + 1 - \beta)$ whenever
$\sigma \in (0, 1)$ and $0 < \beta < 1$. -/
theorem gGeo1_hunter_sigma_star_bounds {σ β : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) : 0 < σ / (σ * β + 1 - β) ∧ σ / (σ * β + 1 - β) < 1 := by
  obtain ⟨hσ0, hσ1⟩ := hσ
  have hden : 0 < σ * β + 1 - β := by linarith [mul_pos hσ0 hβ0]
  exact ⟨div_pos hσ0 hden,
    (div_lt_one hden).mpr (by nlinarith [mul_pos (sub_pos.mpr hσ1) (sub_pos.mpr hβ1)])⟩

/-- Long-run mean idle period $(1 - \rho) / (\alpha(1 - \sigma^*))$, busy cycle
$1 / (\alpha(1 - \sigma^*))$, busy period $\rho / (\alpha(1 - \sigma^*))$, and per-cycle arrivals
$1 / (1 - \sigma^*)$ for a coherent `G/Geo/1` queue ($0 < \alpha < \beta < 1$,
$\rho = \alpha / \beta$, $\sigma \in (0, 1)$, and $\sigma^* = \sigma / (\sigma \beta + 1 - \beta)$).
-/
theorem application_3_gGeo1_hunter {A L : ℕ → ℕ} {α β σ : ℝ} (hL0 : L 0 = 0)
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hπ₀ : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0) / τ)
      atTop (𝓝 (1 - α / β)))
    (hα₀ : Tendsto (fun τ : ℕ ↦ (busyStartCount L τ : ℝ) /
      (∑ j ∈ Finset.Icc 1 τ, if L j = 0 then (1 : ℝ) else 0))
      atTop (𝓝 (α * (1 - σ / (σ * β + 1 - β)) / (1 - α / β))))
    (hα : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α)) :
    let ρ := α / β
    let σ_star := σ / (σ * β + 1 - β)
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (idlePeriodLength L k : ℝ)) / n)
        atTop (𝓝 ((1 - ρ) / (α * (1 - σ_star)))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyCycleLength L k : ℝ)) / n)
        atTop (𝓝 (1 / (α * (1 - σ_star)))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (busyPeriodLength L k : ℝ)) / n)
        atTop (𝓝 (ρ / (α * (1 - σ_star)))) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (cycleArrivalCount A L k : ℝ)) / n)
        atTop (𝓝 (1 / (1 - σ_star))) := by
  intro ρ σ_star
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have h1ρ : 0 < 1 - ρ := by dsimp [ρ]; rw [sub_pos, div_lt_one hβ0]; exact hαβ
  have h1σ : 0 < 1 - σ_star := sub_pos.mpr (gGeo1_hunter_sigma_star_bounds hσ hβ0 hβ1).2
  obtain ⟨hI, hC, hB, hE⟩ :=
    theorem_6_5_busy_period_means hL0 h1ρ (div_pos (mul_pos hα0 h1σ) h1ρ) hπ₀ hα₀ hα
  have hIeq : 1 / (α * (1 - σ_star) / (1 - ρ)) = (1 - ρ) / (α * (1 - σ_star)) := by
    field_simp [hα0.ne', h1σ.ne', h1ρ.ne']
  have hCeq : 1 / (α * (1 - σ_star) / (1 - ρ) * (1 - ρ)) = 1 / (α * (1 - σ_star)) := by
    field_simp [hα0.ne', h1σ.ne', h1ρ.ne']
  have hBeq : (1 - (1 - ρ)) / (α * (1 - σ_star) / (1 - ρ) * (1 - ρ)) =
      ρ / (α * (1 - σ_star)) := by field_simp [hα0.ne', h1σ.ne', h1ρ.ne']; ring
  have hEeq : α / (α * (1 - σ_star) / (1 - ρ) * (1 - ρ)) = 1 / (1 - σ_star) := by
    field_simp [hα0.ne', h1σ.ne', h1ρ.ne']
  exact ⟨hIeq ▸ hI, hCeq ▸ hC, hBeq ▸ hB, hEeq ▸ hE⟩

end Papers.arxiv_2509_01696
