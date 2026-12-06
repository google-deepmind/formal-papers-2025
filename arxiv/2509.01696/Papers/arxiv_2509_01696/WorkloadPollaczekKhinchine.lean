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

public import PaperLib.Probability.Queueing.SamplePathLittle
public import PaperLib.Probability.Queueing.LindleyRecursion
public import Papers.arxiv_2509_01696.SchedulingCoherence
public import Papers.arxiv_2509_01696.BusyPeriodInvariants

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete-Time $H = \lambda G$, Multi-Server Workload, and Pollaczek–Khinchine Formula

This module formalizes Section 7 of Muhammad El-Taha, *Classification of Discrete-Time Queues*
(`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`, lines 1184–1474), under standard Lean
axioms:

1. **Discrete-time $H = \lambda G$ (Section 7.0)**: connection of `discreteSystemCostRate`,
   `discreteCustomerCost`, and `HasFiniteCostWindow` to the economic-interpretation recovery of
   Little's law (`sojournCostKernel`), the two-sided sandwich inequality (`eq_hlgbasic_sandwich`),
   and Theorem 7.1 (`theorem_7_1_discrete_h_eq_lambda_g`).
2. **Multi-server workload and Pollaczek–Khinchine formula (Subsection 7.1)**: remaining customer
   work `actualRemainingWork`, system workload `actualWorkload`, customer cost
   $G_k = S_k W^q_k + (S_k^2 - S_k) / 2$, Condition L1 (`hasFiniteCostWindow_actualRemainingWork`),
   workload limit (`tendsto_actualWorkload_cesaro`), Corollary 7.2
   (`corollary_7_2_multiserver_workload`), sample-path Lindley FIFO recursion (`lindleyWaitingTime`,
   bridged to `ProbabilityTheory.lindleyWait` and `fcfsDepartureTime` via
   `lindleyWaitingTime_eq_lindleyWait` and `fcfsDepartureTime_eq_add_lindleyWaitingTime`, plus
   `actualWorkload_arrival_eq_lindleyWaitingTime`), and Corollary 7.3
   (`corollary_7_3_pollaczek_khinchine`).
3. **Coherent queues, remaining-work dichotomy, and Remarks (i)–(ii) (Subsection 7.2)**: Condition
   L2 (`ScheduledCostWindow`), cost coherence (`IsCostCoherent`), Corollary 7.4
   (`corollary_7_4_coherent_h_eq_lambda_g`), dichotomy and FIFO counterexample for verbatim
   equation on `coherentLeft` regimes (`paperObservedRemainingWork`,
   `paperObservedRemainingWork_sum_dichotomy`, `erratum_corollary_7_5_counterexample`), repaired
   observed remaining work and Corollary 7.5 across all 17 coherent regimes
   (`observedRemainingWork`, `corollary_7_5_coherent_workload_repaired`), Remark (i)
   (`remark_7_6_bGeom1_pk_waiting_times`), and Remark (ii)
   (`remark_7_7_unit_service_batch_workload`).

## Source correspondence

All references below point to `Classification-DTQ-Aug25.TEX`
(`arXiv:2509.01696v1`):

- Section 7.0: `sojournCostKernel`, `discreteSystemCostRate_sojournCostKernel`,
  `discreteCustomerCost_sojournCostKernel`, `eq_hlgbasic_sandwich`,
  `theorem_7_1_discrete_h_eq_lambda_g`.
- Subsection 7.1: `actualRemainingWork`,
  `actualWorkload`, `discreteCustomerCost_actualRemainingWork`,
  `hasFiniteCostWindow_actualRemainingWork`, `tendsto_actualWorkload_cesaro`,
  `corollary_7_2_multiserver_workload`, `lindleyWaitingTime`,
  `lindleyWaitingTime_eq_lindleyWait`, `fcfsDepartureTime_eq_add_lindleyWaitingTime`,
  `actualWorkload_arrival_eq_lindleyWaitingTime`, `corollary_7_3_pollaczek_khinchine`.
- Subsection 7.2 (`\label{eq:fkutau}` and Remarks (i)–(ii)): `ScheduledCostWindow`,
  `tendsto_div_scheduledArrival_iff`, `IsCostCoherent`, `isCostCoherent_iff_discreteCustomerCost`,
  `corollary_7_4_coherent_h_eq_lambda_g`, `paperObservedRemainingWork`,
  `paperObservedRemainingWork_sum_dichotomy`, `erratum_corollary_7_5_counterexample`,
  `observedRemainingWork`, `corollary_7_5_coherent_workload_repaired`,
  `remark_7_6_bGeom1_pk_waiting_times`, `remark_7_7_unit_service_batch_workload`.

## Formalization Notes

In Subsection 7.2 (`arXiv:2509.01696v1`, Proof of Corollary 7.5, equation `\label{eq:fkutau}`,
lines 1447–1455), the displayed expression uses the unshifted index $\tau - A_k - W^q_k$ inside the
scheduled service indicator $\mathbf{1}\{(A_k + W^q_k)' < u(\tau) \le (A_k + W^q_k + S_k)'\}$. On
the 9 `coherentLeft` regimes where that indicator selects
$\tau \in \{A_k + W^q_k, \dots, A_k + W^q_k + S_k - 1\}$, summing $S_k - (\tau - A_k - W^q_k)$
yields $G_k + S_k$ rather than $G_k$ (`paperObservedRemainingWork_sum_dichotomy`,
`erratum_corollary_7_5_counterexample`). Subtracting the cumulative count of observed service epochs
up to $\tau$ (`observedRemainingWork`) restores cost coherence and the workload formula across all
17 coherent regimes (`corollary_7_5_coherent_workload_repaired`).
-/

public section

namespace Papers.arxiv_2509_01696

open Filter Topology ProbabilityTheory MeasureTheory Finset
open scoped ENNReal

/-! ### Discrete-time $H = \lambda G$ and finite-window cost processes -/

/-- Unit-dollar indicator kernel $f_k(\tau) = \mathbf{1}\{A_k < \tau \le D_k\}$ giving the economic
interpretation of discrete-time Little's law. -/
def sojournCostKernel (A D : ℕ → ℕ) (k τ : ℕ) : ℝ :=
  if A k < τ ∧ τ ≤ D k then 1 else 0

lemma sojournCostKernel_def (A D : ℕ → ℕ) (k τ : ℕ) :
    sojournCostKernel A D k τ = if A k < τ ∧ τ ≤ D k then 1 else 0 := by rfl

@[simp] lemma sojournCostKernel_apply (A D : ℕ → ℕ) (k τ : ℕ) :
    sojournCostKernel A D k τ = if A k < τ ∧ τ ≤ D k then 1 else 0 := by rfl

/-- Under $A_k \to \infty$, the system cost rate of `sojournCostKernel` equals the right-closed
queue length $L(\tau)$. -/
theorem discreteSystemCostRate_sojournCostKernel {A : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (D : ℕ → ℕ) (τ : ℕ) :
    discreteSystemCostRate (sojournCostKernel A D) τ = (discreteQueueLength A D τ : ℝ) := by
  rw [discreteSystemCostRate_def]
  exact (natCast_discreteQueueLength_eq_tsum_ite hA D τ).symm

/-- When $A_k \le D_k$, the customer cost of `sojournCostKernel` equals the sojourn time $W_k$. -/
theorem discreteCustomerCost_sojournCostKernel {A D : ℕ → ℕ} {k : ℕ} (hk : A k ≤ D k) :
    discreteCustomerCost (sojournCostKernel A D) k = (discreteSojournTime A D k : ℝ) := by
  rw [discreteCustomerCost_def]
  exact (natCast_discreteSojournTime_eq_tsum_ite hk).symm

/-- Two-sided finite-horizon sandwich inequality: for every nonnegative kernel $f$ supported on
$(A_k, A_k + W_k]$ ($W_k \ge 0$) with $A_k \to \infty$,
$\sum_{A_k + W_k \le \tau} G_k \le \sum_{j = 1}^\tau H(j) \le \sum_{A_k \le \tau} G_k$. -/
theorem eq_hlgbasic_sandwich {A : ℕ → ℕ} {W : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (hA : Tendsto A atTop atTop) (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (τ : ℕ) :
    (∑ k ∈ {m ∈ discreteEventSet A τ | (A m : ℝ) + W m ≤ (τ : ℝ)}, discreteCustomerCost f k ≤
        ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) ∧
      (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j ≤
        ∑ k ∈ discreteEventSet A τ, discreteCustomerCost f k) :=
  ⟨sum_discreteCustomerCost_completed_le_sum_discreteSystemCostRate
      hA hf_nonneg hW_nonneg hf_supp τ,
    sum_discreteSystemCostRate_le_sum_discreteCustomerCost_arrived
      hA hf_nonneg hW_nonneg hf_supp τ⟩

/-- Discrete-time $H = \lambda G$: if $N_A(\tau) / \tau \to r \ge 0$, `HasFiniteCostWindow A W f`
holds with $f_k(\tau) \ge 0$ and $W_k \ge 0$, and $n^{-1} \sum_{k = 0}^{n - 1} G_k \to G$, then
both $\tau^{-1} \sum_{j = 0}^\tau H(j)$ and $\tau^{-1} \sum_{j = 1}^\tau H(j)$ converge to $r G$. -/
theorem theorem_7_1_discrete_h_eq_lambda_g {A : ℕ → ℕ} {W : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {r G : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hL1 : HasFiniteCostWindow A W f) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), discreteSystemCostRate f j) / τ)
        atTop (𝓝 (r * G)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
        atTop (𝓝 (r * G)) :=
  ⟨tendsto_discreteSystemCostRate_cesaro_range_of_hasFiniteCostWindow
      hmono hA hf_nonneg hW_nonneg hL1 hr hlam hG,
    tendsto_discreteSystemCostRate_cesaro_of_hasFiniteCostWindow
      hmono hA hf_nonneg hW_nonneg hL1 hr hlam hG⟩

/-! ### Multi-server workload and single-server Pollaczek–Khinchine formula -/

/-- Remaining work $f_k(\tau)$ of customer $k$ at integer slot $\tau$ in the actual non-preemptive
system. -/
def actualRemainingWork (A Wq S : ℕ → ℕ) (k τ : ℕ) : ℝ :=
  (if A k < τ ∧ τ ≤ A k + Wq k then (S k : ℝ) else 0) +
    (if A k + Wq k < τ ∧ τ ≤ A k + Wq k + S k then
      (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0)

lemma actualRemainingWork_def (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    actualRemainingWork A Wq S k τ =
      (if A k < τ ∧ τ ≤ A k + Wq k then (S k : ℝ) else 0) +
        (if A k + Wq k < τ ∧ τ ≤ A k + Wq k + S k then
          (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0) := by rfl

@[simp] lemma actualRemainingWork_apply (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    actualRemainingWork A Wq S k τ =
      (if A k < τ ∧ τ ≤ A k + Wq k then (S k : ℝ) else 0) +
        (if A k + Wq k < τ ∧ τ ≤ A k + Wq k + S k then
          (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0) := by rfl

/-- Total system workload $V(\tau) = \sum_{k = 0}^\infty f_k(\tau)$ at slot $\tau$ in the actual
system. -/
noncomputable def actualWorkload (A Wq S : ℕ → ℕ) (τ : ℕ) : ℝ :=
  discreteSystemCostRate (actualRemainingWork A Wq S) τ

lemma actualWorkload_def (A Wq S : ℕ → ℕ) (τ : ℕ) :
    actualWorkload A Wq S τ = discreteSystemCostRate (actualRemainingWork A Wq S) τ := by rfl

/-- Pointwise nonnegativity of `actualRemainingWork`. -/
theorem actualRemainingWork_nonneg (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    0 ≤ actualRemainingWork A Wq S k τ := by
  rw [actualRemainingWork_apply]; refine add_nonneg (by split_ifs <;> positivity) ?_
  split_ifs with h
  · linarith [show (τ : ℝ) ≤ (A k : ℝ) + (Wq k : ℝ) + (S k : ℝ) by exact_mod_cast h.2]
  · exact le_rfl

/-- Support of `actualRemainingWork` lies inside $(A_k, A_k + W^q_k + S_k]$. -/
theorem actualRemainingWork_eq_zero_of_not_mem (A Wq S : ℕ → ℕ) (k τ : ℕ)
    (hnot : ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + ((Wq k : ℝ) + (S k : ℝ)))) :
    actualRemainingWork A Wq S k τ = 0 := by
  rw [actualRemainingWork_apply,
    ite_eq_right_iff.mpr fun h ↦ (hnot ⟨by exact_mod_cast h.1,
      by exact_mod_cast (by omega : τ ≤ A k + (Wq k + S k))⟩).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot ⟨by exact_mod_cast (by omega : A k < τ),
      by exact_mod_cast (by omega : τ ≤ A k + (Wq k + S k))⟩).elim, add_zero]

private lemma sum_range_sub_one_sub (s : ℕ) :
    (∑ m ∈ Finset.range s, ((s : ℝ) - ((m : ℝ) + 1))) = ((s : ℝ) ^ 2 - (s : ℝ)) / 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [show (∑ m ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - ((m : ℝ) + 1))) =
        (∑ m ∈ Finset.range n, (((n : ℝ) - ((m : ℝ) + 1)) + 1)) + 0 by
      rw [Finset.sum_range_succ]; push_cast
      exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring),
      add_zero, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]; push_cast; ring

/-- Exact cumulative customer-cost identity $G_k = S_k W^q_k + (S_k^2 - S_k) / 2$ for
`actualRemainingWork`. -/
theorem discreteCustomerCost_actualRemainingWork (A Wq S : ℕ → ℕ) (k : ℕ) :
    discreteCustomerCost (actualRemainingWork A Wq S) k =
      (S k : ℝ) * (Wq k : ℝ) + ((S k : ℝ) ^ 2 - (S k : ℝ)) / 2 := by
  rw [discreteCustomerCost_def, tsum_eq_sum (s := Finset.Ioc (A k) (A k + Wq k + S k))]
  · rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right (A k) (Wq k)) (Nat.le_add_right _ _),
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]; congr 1
    · rw [Finset.sum_congr rfl fun τ hτ ↦ by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hτ
        rw [actualRemainingWork_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hlo, hhi⟩).elim,
          ite_eq_right_iff.mpr (by omega), add_zero],
        Finset.sum_const, Nat.card_Ioc, add_tsub_cancel_left, nsmul_eq_mul, mul_comm]
    · rw [← sum_range_sub_one_sub]; symm
      refine Finset.sum_bij (fun m _ ↦ A k + Wq k + m + 1)
        (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun τ hτ ↦ ⟨τ - (A k + Wq k + 1),
          by rw [Finset.mem_Ioc] at hτ; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ioc] at hτ; omega⟩) (fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      rw [actualRemainingWork_apply, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr fun hn ↦ (hn ⟨by omega, by omega⟩).elim, zero_add]; push_cast; ring
  · exact fun τ hτ ↦ actualRemainingWork_eq_zero_of_not_mem A Wq S k τ fun ⟨h1, h2⟩ ↦ hτ <|
      Finset.mem_Ioc.mpr ⟨by exact_mod_cast h1,
        by exact_mod_cast (by push_cast; linarith : (τ : ℝ) ≤ ((A k + Wq k + S k : ℕ) : ℝ))⟩

private lemma tendsto_natCast_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  rw [sub_zero] at hsub; refine hsub.congr fun n ↦ ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma tendsto_div_succ_zero_of_cesaro {a : ℕ → ℝ} {M : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, a k) / n) atTop (𝓝 M)) :
    Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have hsub := (ha.comp (tendsto_add_atTop_nat 1)).sub (tendsto_natCast_div_succ.mul ha)
  rw [one_mul, sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp; ring

/-- Finite-window cost support (`HasFiniteCostWindow`) for `actualRemainingWork` whenever finite
arrival rate $r \ge 0$, mean service time $ES$, and mean queue wait $EW^q$ exist. -/
theorem hasFiniteCostWindow_actualRemainingWork {A Wq S : ℕ → ℕ} {r ES EWq : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hEWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 EWq)) :
    HasFiniteCostWindow A (fun k ↦ ((Wq k + S k : ℕ) : ℝ)) (actualRemainingWork A Wq S) := by
  rw [hasFiniteCostWindow_iff]
  refine ⟨fun k τ hnot ↦ actualRemainingWork_eq_zero_of_not_mem A Wq S k τ
    fun h ↦ hnot (by simpa [Nat.cast_add] using h), ?_⟩
  have hWS : Tendsto (fun k : ℕ ↦ ((Wq k + S k : ℕ) : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have hadd := (tendsto_div_succ_zero_of_cesaro hEWq).add (tendsto_div_succ_zero_of_cesaro hES)
    rw [add_zero] at hadd; exact hadd.congr fun k ↦ by push_cast; ring
  have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (A k : ℝ)) atTop (𝓝 r) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact (tendsto_inv_atTop_zero.comp
        ((tendsto_discreteEventCount_div_zero_iff hmono hA).mp hlam)).congr fun _ ↦ by
        simp [inv_div]
    · have hinv := ((tendsto_discreteEventCount_div_iff_div_succ hmono hA hr_pos).mp hlam).inv₀
        (inv_ne_zero hr_pos.ne')
      rw [inv_inv] at hinv; exact hinv.congr fun _ ↦ by simp [inv_div]
  have hprod := hWS.mul hratio; rw [zero_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
  have hAk : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma tendsto_customerCost_actualRemainingWork {A Wq S : ℕ → ℕ} {ES ES2 ESWq : ℝ}
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hES2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2))
    (hESWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) * (Wq k : ℝ)) / n)
      atTop (𝓝 ESWq)) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, discreteCustomerCost (actualRemainingWork A Wq S) k) / n)
      atTop (𝓝 (ESWq + (ES2 - ES) / 2)) :=
  (hESWq.add ((hES2.sub hES).div_const 2)).congr fun n ↦ by
    simp_rw [discreteCustomerCost_actualRemainingWork]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]; ring

/-- General multi-server time-average workload relation:
$EV = \lim_{\tau \to \infty} \tau^{-1} \sum_{j = 1}^\tau V(j) =
r \cdot ESW^q + r (ES^2 - ES) / 2$. -/
theorem tendsto_actualWorkload_cesaro {A Wq S : ℕ → ℕ} {r ES ES2 EWq ESWq : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hES2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2))
    (hEWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 EWq))
    (hESWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) * (Wq k : ℝ)) / n)
      atTop (𝓝 ESWq)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, actualWorkload A Wq S j) / τ)
      atTop (𝓝 (r * ESWq + r * (ES2 - ES) / 2)) := by
  have hL1 := hasFiniteCostWindow_actualRemainingWork hmono hA hr hlam hES hEWq
  have hG := tendsto_customerCost_actualRemainingWork (A := A) hES hES2 hESWq
  have hH := tendsto_discreteSystemCostRate_cesaro_of_hasFiniteCostWindow hmono hA
    (actualRemainingWork_nonneg A Wq S) (fun k ↦ Nat.cast_nonneg _) hL1 hr hlam hG
  have hrG : r * (ESWq + (ES2 - ES) / 2) = r * ESWq + r * (ES2 - ES) / 2 := by ring
  simpa [actualWorkload_def, hrG] using hH

/-- Multi-server workload formula under asymptotic pathwise uncorrelation: when
$n^{-1} \sum_{k = 0}^{n - 1} S_k W^q_k \to ES \cdot EW^q$,
$EV = r \cdot ES \cdot EW^q + r (ES^2 - ES) / 2$. -/
theorem corollary_7_2_multiserver_workload {A Wq S : ℕ → ℕ} {r ES ES2 EWq : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hES2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2))
    (hEWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 EWq))
    (hunc : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) * (Wq k : ℝ)) / n)
      atTop (𝓝 (ES * EWq))) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, actualWorkload A Wq S j) / τ)
      atTop (𝓝 (r * ES * EWq + r * (ES2 - ES) / 2)) := by
  simpa [mul_assoc] using tendsto_actualWorkload_cesaro hmono hA hr hlam hES hES2 hEWq hunc

/-- Lindley's FIFO single-server waiting-time recursion $W^q_0 = 0$,
$W^q_{k + 1} = \max(0, A_k + W^q_k + S_k - A_{k + 1})$. -/
def lindleyWaitingTime (A S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (A k + lindleyWaitingTime A S k + S k) - A (k + 1)

lemma lindleyWaitingTime_def (A S : ℕ → ℕ) (n : ℕ) :
    lindleyWaitingTime A S n = match n with
      | 0 => 0
      | k + 1 => (A k + lindleyWaitingTime A S k + S k) - A (k + 1) := by
  cases n <;> rfl

@[simp] lemma lindleyWaitingTime_zero (A S : ℕ → ℕ) : lindleyWaitingTime A S 0 = 0 := by rfl
@[simp] lemma lindleyWaitingTime_succ (A S : ℕ → ℕ) (k : ℕ) :
    lindleyWaitingTime A S (k + 1) = (A k + lindleyWaitingTime A S k + S k) - A (k + 1) := by rfl

/-- Exact bridge identifying the integer Lindley waiting time `lindleyWaitingTime A S` with the
canonical real recursion `ProbabilityTheory.lindleyWait 0` driven by service times `S` and
interarrival gaps `A (j + 1) - A j`. -/
theorem lindleyWaitingTime_eq_lindleyWait (A S : ℕ → ℕ) (k : ℕ) :
    (lindleyWaitingTime A S k : ℝ) =
      lindleyWait 0 (fun j ↦ (S j : ℝ)) (fun j ↦ (A (j + 1) : ℝ) - (A j : ℝ)) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [lindleyWaitingTime_succ, lindleyWait_succ, ← ih]
    by_cases hle : A (m + 1) ≤ A m + lindleyWaitingTime A S m + S m
    · rw [Nat.cast_sub hle]; push_cast
      have hnonneg : 0 ≤ (lindleyWaitingTime A S m : ℝ) + (S m : ℝ) -
          ((A (m + 1) : ℝ) - (A m : ℝ)) := by
        have hcast : (A (m + 1) : ℝ) ≤ (A m : ℝ) + (lindleyWaitingTime A S m : ℝ) + (S m : ℝ) := by
          exact_mod_cast hle
        linarith
      rw [max_eq_right hnonneg]; ring
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      have hnonpos : (lindleyWaitingTime A S m : ℝ) + (S m : ℝ) -
          ((A (m + 1) : ℝ) - (A m : ℝ)) ≤ 0 := by
        have hcast : (A m : ℝ) + (lindleyWaitingTime A S m : ℝ) + (S m : ℝ) ≤ (A (m + 1) : ℝ) := by
          exact_mod_cast (le_of_not_ge hle)
        linarith
      rw [max_eq_left hnonpos]

/-- Exact bridge relating the first-come-first-served departure recursion `fcfsDepartureTime A S`
to `lindleyWaitingTime A S` on any sample path. -/
theorem fcfsDepartureTime_eq_add_lindleyWaitingTime (A S : ℕ → ℕ) (k : ℕ) :
    fcfsDepartureTime A S k = A k + lindleyWaitingTime A S k + S k := by
  induction k with
  | zero => simp
  | succ m ih => rw [fcfsDepartureTime_succ, ih, lindleyWaitingTime_succ]; omega

private lemma actualRemainingWork_eq_min_of_lt (A Wq S : ℕ → ℕ) {m τ : ℕ} (hlt : A m < τ) :
    actualRemainingWork A Wq S m τ = ((min (S m) (A m + Wq m + S m - τ) : ℕ) : ℝ) := by
  rw [actualRemainingWork_apply]
  by_cases h1 : τ ≤ A m + Wq m
  · rw [ite_eq_left ⟨hlt, h1⟩, ite_eq_right (by omega), add_zero,
      show min (S m) (A m + Wq m + S m - τ) = S m by omega]
  · rw [ite_eq_right (by omega), zero_add]
    by_cases h2 : τ ≤ A m + Wq m + S m
    · rw [ite_eq_left ⟨by omega, h2⟩,
        show min (S m) (A m + Wq m + S m - τ) = A m + Wq m + S m - τ by omega,
        Nat.cast_sub h2]; push_cast; ring
    · rw [ite_eq_right (by omega), show min (S m) (A m + Wq m + S m - τ) = 0 by omega,
        Nat.cast_zero]

private lemma sum_min_lindley_eq {A : ℕ → ℕ} (hmono : Monotone A) (S : ℕ → ℕ) :
    ∀ (k τ : ℕ), A k ≤ τ →
      (∑ m ∈ Finset.range (k + 1),
        min (S m) (A m + lindleyWaitingTime A S m + S m - τ)) =
        A k + lindleyWaitingTime A S k + S k - τ
  | 0, _, _ => by rw [Finset.sum_range_one, lindleyWaitingTime_zero, add_zero]; omega
  | k + 1, τ, hτ => by
    rw [Finset.sum_range_succ, sum_min_lindley_eq hmono S k τ ((hmono (Nat.le_succ k)).trans hτ),
      lindleyWaitingTime_succ]; omega

/-- Sample-path FIFO virtual-workload identity: on every single-arrival sample path
(`StrictMono A`), the total workload $V(A_k)$ at customer $k$'s arrival instant equals customer
$k$'s Lindley queue wait $W^q_k$. -/
theorem actualWorkload_arrival_eq_lindleyWaitingTime {A : ℕ → ℕ} (hA : StrictMono A)
    (S : ℕ → ℕ) (k : ℕ) :
    actualWorkload A (lindleyWaitingTime A S) S (A k) = (lindleyWaitingTime A S k : ℝ) := by
  rw [actualWorkload_def, discreteSystemCostRate_def, tsum_eq_sum (s := Finset.range k)]
  · rcases k with _ | n
    · simp
    · rw [Finset.sum_congr rfl fun m hm ↦
          actualRemainingWork_eq_min_of_lt A _ S (hA (Finset.mem_range.mp hm)),
        ← Nat.cast_sum,
        sum_min_lindley_eq hA.monotone S n (A (n + 1)) (hA.monotone (Nat.le_succ n)),
        lindleyWaitingTime_succ]
  · intro m hm; rw [Finset.mem_range, not_lt] at hm
    exact actualRemainingWork_eq_zero_of_not_mem A _ S m (A k) fun ⟨hlt, _⟩ ↦
      absurd (by exact_mod_cast hlt : A m < A k) (not_lt.mpr (hA.monotone hm))

/-- Sample-path Pollaczek–Khinchine formula: for a stable ($r \cdot ES < 1$, $r \ge 0$)
single-arrival FIFO single-server queue with asymptotically pathwise uncorrelated $(S_k, W^q_k)$
and arrival-average workload matching time-average workload,
$EW^q = \frac{r (ES^2 - ES)}{2 (1 - r \cdot ES)}$. -/
theorem corollary_7_3_pollaczek_khinchine {A S : ℕ → ℕ} {r ES ES2 EWq : ℝ}
    (hA : StrictMono A) (hr : 0 ≤ r) (hrho : r * ES < 1)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hES2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2))
    (hEWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (lindleyWaitingTime A S k : ℝ)) / n)
      atTop (𝓝 EWq))
    (hunc : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, (S k : ℝ) * (lindleyWaitingTime A S k : ℝ)) / n)
      atTop (𝓝 (ES * EWq)))
    (hasta : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, actualWorkload A (lindleyWaitingTime A S) S (A k)) / n -
        (∑ j ∈ Finset.Icc 1 n, actualWorkload A (lindleyWaitingTime A S) S j) / n)
      atTop (𝓝 0)) :
    EWq = r * (ES2 - ES) / (2 * (1 - r * ES)) := by
  have hEV := corollary_7_2_multiserver_workload hA.monotone hA.tendsto_atTop hr hlam
    hES hES2 hEWq hunc
  have hEVA : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, actualWorkload A (lindleyWaitingTime A S) S (A k)) / n)
      atTop (𝓝 EWq) := by simpa [actualWorkload_arrival_eq_lindleyWaitingTime hA S] using hEWq
  have heq := tendsto_nhds_unique (hEVA.sub hEV) hasta
  rw [eq_div_iff (by linarith : 2 * (1 - r * ES) ≠ 0)]; linarith

/-! ### Coherent cost windows, remaining-work dichotomy, and workload applications -/

/-- Scheduled finite-window cost condition: $f_{\mathrm{obs}}(k, \tau) = 0$ outside
$A'_k < u(\tau) \le (A_k + W_k)'$ and $W_k / A'_k \to 0$. -/
def ScheduledCostWindow (sr : SchedulingRule) (ep : ObservationEpoch)
    (A W : ℕ → ℕ) (f_obs : ℕ → ℕ → ℝ) : Prop :=
  (∀ k τ, ¬ (scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + W m) k) → f_obs k τ = 0) ∧
    Tendsto (fun k : ℕ ↦ (W k : ℝ) / scheduledArrival sr A k) atTop (𝓝 0)

@[simp] lemma scheduledCostWindow_iff (sr : SchedulingRule) (ep : ObservationEpoch)
    (A W : ℕ → ℕ) (f_obs : ℕ → ℕ → ℝ) :
    ScheduledCostWindow sr ep A W f_obs ↔
      (∀ k τ, ¬ (scheduledArrival sr A k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + W m) k) → f_obs k τ = 0) ∧
        Tendsto (fun k : ℕ ↦ (W k : ℝ) / scheduledArrival sr A k) atTop (𝓝 0) := by rfl

private lemma tendsto_add_const_div {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((u n : ℝ) + c) / (u n : ℝ)) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + c / (u n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu))
  refine hadd.congr' ?_; filter_upwards [Filter.tendsto_atTop.mp hu 1] with n hn
  have hu0 : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Equivalence between $W_k / A'_k \to 0$ and $W_k / A_k \to 0$ whenever $A_k \to \infty$. -/
theorem tendsto_div_scheduledArrival_iff (sr : SchedulingRule) {A W : ℕ → ℕ}
    (hA : Tendsto A atTop atTop) :
    Tendsto (fun k : ℕ ↦ (W k : ℝ) / scheduledArrival sr A k) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ ↦ (W k : ℝ) / (A k : ℝ)) atTop (𝓝 0) := by
  have hoff_lt : |arrivalOffset sr| < 1 := by rcases sr <;> rw [arrivalOffset_def] <;> norm_num
  have hrat : Tendsto (fun k : ℕ ↦ scheduledArrival sr A k / (A k : ℝ)) atTop (𝓝 1) :=
    (tendsto_add_const_div hA (arrivalOffset sr)).congr fun k ↦ by rw [scheduledArrival_def]
  have hne : ∀ {k}, 1 ≤ A k → scheduledArrival sr A k ≠ 0 ∧ (A k : ℝ) ≠ 0 := fun {k} hk ↦ by
    have h1 : (1 : ℝ) ≤ (A k : ℝ) := Nat.one_le_cast.mpr hk
    exact ⟨by rw [scheduledArrival_def]; linarith [(abs_lt.mp hoff_lt).1], by linarith⟩
  constructor <;> intro h
  · have hmul := h.mul hrat; rw [zero_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
    obtain ⟨hsa, hAk0⟩ := hne hk; field_simp
  · have hdiv := h.div hrat one_ne_zero; rw [zero_div] at hdiv; refine hdiv.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
    obtain ⟨hsa, hAk0⟩ := hne hk; simp only [Pi.div_apply]; field_simp

/-- Cost-coherence relation $\sum_{\tau = 1}^\infty f_{\mathrm{obs}}(k, \tau) =
\sum_{\tau = 1}^\infty f_k(\tau)$ for all customers $k$. -/
def IsCostCoherent (f f_obs : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (∑' τ : ℕ, f_obs k (τ + 1)) = ∑' τ : ℕ, f k (τ + 1)

@[simp] lemma isCostCoherent_iff (f f_obs : ℕ → ℕ → ℝ) :
    IsCostCoherent f f_obs ↔
      ∀ k : ℕ, (∑' τ : ℕ, f_obs k (τ + 1)) = ∑' τ : ℕ, f k (τ + 1) := by rfl

private lemma mem_Icc_of_scheduled {sr : SchedulingRule} {ep : ObservationEpoch}
    {A W : ℕ → ℕ} {k τ : ℕ} (hW : 1 ≤ W k)
    (hmem : scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + W m) k) :
    A k ≤ τ ∧ τ ≤ A k + W k := by
  rw [scheduled_iff_windowPred sr ep (by omega : A k + 1 ≤ A k + W k) τ, windowPred_def] at hmem
  rcases hm : windowMode sr ep with _ | _ | _ | _ | _ <;> simp only [hm] at hmem <;> omega

/-- Equivalence between `IsCostCoherent` and equality of `discreteCustomerCost` under
`HasFiniteCostWindow` and `ScheduledCostWindow` when $A_k \ge 1$ and $W_k \ge 1$. -/
theorem isCostCoherent_iff_discreteCustomerCost {sr : SchedulingRule} {ep : ObservationEpoch}
    {A W : ℕ → ℕ} {f f_obs : ℕ → ℕ → ℝ} (hA1 : ∀ k, 1 ≤ A k) (hW1 : ∀ k, 1 ≤ W k)
    (hf_L1 : HasFiniteCostWindow A (fun k ↦ (W k : ℝ)) f)
    (hf_L2 : ScheduledCostWindow sr ep A W f_obs) :
    IsCostCoherent f f_obs ↔ ∀ k : ℕ, discreteCustomerCost f_obs k = discreteCustomerCost f k := by
  have hf_eq : ∀ k, discreteCustomerCost f k = ∑' τ : ℕ, f k (τ + 1) := fun k ↦ by
    have hsupp : ∀ τ ∉ Finset.Ioc (A k) (A k + W k), f k τ = 0 := fun τ hτ ↦
      hf_L1.1 k τ fun ⟨h1, h2⟩ ↦ hτ (Finset.mem_Ioc.mpr ⟨by exact_mod_cast h1,
        by exact_mod_cast (by push_cast; linarith : (τ : ℝ) ≤ ((A k + W k : ℕ) : ℝ))⟩)
    rw [discreteCustomerCost_def, (summable_of_ne_finset_zero hsupp).tsum_eq_zero_add,
      hsupp 0 (by simp), zero_add]
  have hobs_eq : ∀ k, discreteCustomerCost f_obs k = ∑' τ : ℕ, f_obs k (τ + 1) := fun k ↦ by
    have hsupp : ∀ τ ∉ Finset.Icc (A k) (A k + W k), f_obs k τ = 0 := fun τ hτ ↦
      (scheduledCostWindow_iff _ _ _ _ _).mp hf_L2 |>.1 k τ fun hm ↦
        hτ (Finset.mem_Icc.mpr (mem_Icc_of_scheduled (hW1 k) hm))
    have h0 : 0 ∉ Finset.Icc (A k) (A k + W k) := by rw [Finset.mem_Icc]; have := hA1 k; omega
    rw [discreteCustomerCost_def, (summable_of_ne_finset_zero hsupp).tsum_eq_zero_add,
      hsupp 0 h0, zero_add]
  simp_rw [isCostCoherent_iff, hf_eq, hobs_eq]

/-- Coherent discrete-time $H = \lambda G$: under `ScheduledCostWindow` and `IsCostCoherent` with
$A_k \ge 1$ and $W_k \ge 1$, both $\tau^{-1} \sum_{j = 0}^\tau H_{\mathrm{obs}}(j)$ and
$\tau^{-1} \sum_{j = 1}^\tau H_{\mathrm{obs}}(j)$ converge to $r G$. -/
theorem corollary_7_4_coherent_h_eq_lambda_g {sr : SchedulingRule} {ep : ObservationEpoch}
    {A W : ℕ → ℕ} {f f_obs : ℕ → ℕ → ℝ} {r G : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hA1 : ∀ k, 1 ≤ A k) (hW1 : ∀ k, 1 ≤ W k)
    (hf_L1 : HasFiniteCostWindow A (fun k ↦ (W k : ℝ)) f) (hf_obs_nn : ∀ k τ, 0 ≤ f_obs k τ)
    (hf_L2 : ScheduledCostWindow sr ep A W f_obs) (hcc : IsCostCoherent f f_obs)
    (hr : 0 ≤ r) (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), discreteSystemCostRate f_obs j) / τ)
        atTop (𝓝 (r * G)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_obs j) / τ)
        atTop (𝓝 (r * G)) := by
  obtain ⟨hf_L2_supp, hf_L2_win⟩ := (scheduledCostWindow_iff _ _ _ _ _).mp hf_L2
  let Ap : ℕ → ℕ := fun k ↦ A k - 1
  let Wp : ℕ → ℝ := fun k ↦ (W k : ℝ) + 1
  have hmono_p : Monotone Ap := fun _ _ h ↦ Nat.sub_le_sub_right (hmono h) 1
  have hAp : Tendsto Ap atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [Filter.tendsto_atTop.mp hA (M + 1)] with k hk; dsimp [Ap]; omega
  have hsupp_p : ∀ (k τ : ℕ), ¬ ((Ap k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (Ap k : ℝ) + Wp k) →
      f_obs k τ = 0 := fun k τ hnot ↦ hf_L2_supp k τ fun hmem ↦ hnot (by
    obtain ⟨hlo, hhi⟩ := mem_Icc_of_scheduled (hW1 k) hmem
    dsimp [Ap, Wp]; rw [Nat.cast_sub (hA1 k), Nat.cast_one]
    have h1 : (A k : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hlo
    have h2 : (τ : ℝ) ≤ (A k : ℝ) + (W k : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩)
  have hlam_p : Tendsto (fun τ : ℕ ↦ (discreteEventCount Ap τ : ℝ) / τ) atTop (𝓝 r) := by
    have hcnt : ∀ τ, discreteEventCount Ap τ = discreteEventCount A (τ + 1) := fun τ ↦ by
      rw [discreteEventCount_def, discreteEventCount_def]
      congr 1; ext k; rw [mem_discreteEventSet_iff hAp, mem_discreteEventSet_iff hA]
      dsimp [Ap]; have := hA1 k; omega
    simp_rw [hcnt]
    have hmul := (tendsto_add_const_div tendsto_id 1).mul (hlam.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
    have hτ0 : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hτ1 : (τ : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply, id_eq, Nat.cast_add, Nat.cast_one]; field_simp
  have hWp_zero : Tendsto (fun k : ℕ ↦ Wp k / (Ap k : ℝ)) atTop (𝓝 0) := by
    have hWA := (tendsto_div_scheduledArrival_iff sr hA).mp hf_L2_win
    have h1Ap : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (Ap k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hAp)
    have hAAp : Tendsto (fun k : ℕ ↦ (A k : ℝ) / (Ap k : ℝ)) atTop (𝓝 1) :=
      (tendsto_add_const_div hAp 1).congr fun k ↦ by
        dsimp [Ap]; rw [Nat.cast_sub (hA1 k), Nat.cast_one, sub_add_cancel]
    have hcomb := (hWA.mul hAAp).add h1Ap; rw [zero_mul, add_zero] at hcomb; refine hcomb.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hAp 1] with k hk
    have hAp0 : (Ap k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAk0 : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hA1 k; omega)
    dsimp [Wp]; field_simp
  have hG_eq := (isCostCoherent_iff_discreteCustomerCost hA1 hW1 hf_L1 hf_L2).mp hcc
  have hG_obs : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f_obs k) / n)
      atTop (𝓝 G) := by simpa [hG_eq] using hG
  have hW_nn : ∀ k, 0 ≤ Wp k := fun _ ↦ by dsimp [Wp]; positivity
  exact ⟨tendsto_discreteSystemCostRate_cesaro_range hmono_p hAp hf_obs_nn hW_nn hsupp_p hr
      hlam_p hG_obs (Or.inr hWp_zero),
    tendsto_discreteSystemCostRate_cesaro hmono_p hAp hf_obs_nn hW_nn hsupp_p hr
      hlam_p hG_obs (Or.inr hWp_zero)⟩

private lemma real_add_delta_iff_right {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (a b τ : ℕ) :
    ((a : ℝ) + δ < (τ : ℝ) ∧ (τ : ℝ) ≤ (b : ℝ) + δ) ↔ (a < τ ∧ τ ≤ b) := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have hb : (τ : ℤ) < (b : ℤ) + 1 := by exact_mod_cast (by linarith : (τ : ℝ) < (b : ℝ) + 1)
    exact ⟨by exact_mod_cast (by linarith : (a : ℝ) < (τ : ℝ)), by omega⟩
  · have ha : (a : ℝ) + 1 ≤ (τ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlo
    have hb : (τ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩

private lemma real_add_delta_iff_left {δ : ℝ} (h0 : -1 < δ) (h1 : δ < 0) (a b τ : ℕ) :
    ((a : ℝ) + δ < (τ : ℝ) ∧ (τ : ℝ) ≤ (b : ℝ) + δ) ↔ (a ≤ τ ∧ τ < b) := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have ha : (a : ℤ) - 1 < (τ : ℤ) := by exact_mod_cast (by linarith : (a : ℝ) - 1 < (τ : ℝ))
    exact ⟨by omega, by exact_mod_cast (by linarith : (τ : ℝ) < (b : ℝ))⟩
  · have ha : (a : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hlo
    have hb : (τ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhi
    exact ⟨by linarith, by linarith⟩

private lemma scheduled_queueWait_iff (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq : ℕ → ℕ) (k τ : ℕ) :
    (scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k) ↔
      match windowMode sr ep with
      | .coherentRight | .subRight => A k < τ ∧ τ ≤ A k + Wq k
      | .coherentLeft | .subLeft | .superLeft => A k ≤ τ ∧ τ < A k + Wq k := by
  rw [scheduledArrival_def, scheduledServiceStart_def, obsTime_def]
  have hshift : ((A k : ℝ) + arrivalOffset sr < (τ : ℝ) + subSlotOffset (epochMark sr ep) ∧
      (τ : ℝ) + subSlotOffset (epochMark sr ep) ≤ ((A k + Wq k : ℕ) : ℝ) + arrivalOffset sr) ↔
      ((A k : ℝ) + (arrivalOffset sr - subSlotOffset (epochMark sr ep)) < (τ : ℝ) ∧
        (τ : ℝ) ≤ ((A k + Wq k : ℕ) : ℝ) + (arrivalOffset sr - subSlotOffset (epochMark sr ep))) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hshift, windowMode_def, arrivalOffset_def, epochMark_def]
  rcases sr <;> rcases ep <;> dsimp <;> first
    | exact real_add_delta_iff_right (by rw [subSlotOffset_def]; norm_num)
        (by rw [subSlotOffset_def]; norm_num) _ _ _
    | exact real_add_delta_iff_left (by rw [subSlotOffset_def]; norm_num)
        (by rw [subSlotOffset_def]; norm_num) _ _ _

private lemma scheduled_service_iff (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq : ℕ → ℕ) {S : ℕ → ℕ} {k : ℕ} (hS : 1 ≤ S k) (τ : ℕ) :
    (scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k) ↔
      WindowPred (windowMode sr ep) (A k + Wq k) (A k + Wq k + S k) τ := by
  rw [show scheduledServiceStart sr A Wq k = scheduledArrival sr (fun m ↦ A m + Wq m) k by
    rw [scheduledServiceStart_def, scheduledArrival_def]]
  exact scheduled_iff_windowPred sr ep (by omega : (A k + Wq k) + 1 ≤ A k + Wq k + S k) τ

private lemma not_subwindows_of_not_scheduled (sr : SchedulingRule) (ep : ObservationEpoch)
    {A Wq S : ℕ → ℕ} {k τ : ℕ} (hS : 1 ≤ S k)
    (hnot : ¬ (scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + (Wq m + S m)) k)) :
    ¬ (scheduledArrival sr A k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k) ∧
      ¬ (scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k) := by
  have ha_le : scheduledArrival sr A k ≤ scheduledServiceStart sr A Wq k := by
    rw [scheduledArrival_def, scheduledServiceStart_def]
    linarith [show (A k : ℝ) ≤ ((A k + Wq k : ℕ) : ℝ) from Nat.cast_le.mpr (Nat.le_add_right _ _)]
  have hd_eq : scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k =
      scheduledDeparture sr (fun m ↦ A m + (Wq m + S m)) k := by
    simp only [scheduledDeparture_def, Nat.add_assoc]
  have hs_le : scheduledServiceStart sr A Wq k ≤
      scheduledDeparture sr (fun m ↦ A m + (Wq m + S m)) k := by
    rw [scheduledServiceStart_def, scheduledDeparture_def]
    have h1 : ((A k + Wq k : ℕ) : ℝ) + 1 ≤ ((A k + (Wq k + S k) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (A k + Wq k) + 1 ≤ A k + (Wq k + S k))
    have hoff : arrivalOffset sr ≤ 1 + departureOffset sr := by
      rcases sr <;> rw [arrivalOffset_def, departureOffset_def] <;> norm_num
    linarith
  exact ⟨fun ⟨h1, h2⟩ ↦ hnot ⟨h1, h2.trans hs_le⟩,
    fun ⟨h1, h2⟩ ↦ hnot ⟨lt_of_le_of_lt ha_le h1, hd_eq ▸ h2⟩⟩

private lemma tsum_succ_actualRemainingWork (A Wq S : ℕ → ℕ) (k : ℕ) :
    (∑' τ : ℕ, actualRemainingWork A Wq S k (τ + 1)) =
      discreteCustomerCost (actualRemainingWork A Wq S) k := by
  have hsupp : ∀ τ ∉ Finset.Ioc (A k) (A k + Wq k + S k),
      actualRemainingWork A Wq S k τ = 0 := fun τ hτ ↦
    actualRemainingWork_eq_zero_of_not_mem A Wq S k τ fun ⟨h1, h2⟩ ↦
      hτ (Finset.mem_Ioc.mpr ⟨by exact_mod_cast h1,
        by exact_mod_cast (by push_cast; linarith : (τ : ℝ) ≤ ((A k + Wq k + S k : ℕ) : ℝ))⟩)
  rw [discreteCustomerCost_def, (summable_of_ne_finset_zero hsupp).tsum_eq_zero_add,
    hsupp 0 (by simp), zero_add]

private lemma actualRemainingWork_succ_eq_zero_of_notMem_Ico (A Wq S : ℕ → ℕ) {k τ : ℕ}
    (hτ : τ ∉ Finset.Ico (A k) (A k + Wq k + S k)) :
    actualRemainingWork A Wq S k (τ + 1) = 0 :=
  actualRemainingWork_eq_zero_of_not_mem A Wq S k (τ + 1) fun ⟨h1, h2⟩ ↦ hτ <| by
    rw [Finset.mem_Ico]
    have hlo : A k < τ + 1 := by exact_mod_cast h1
    have hhi : τ + 1 ≤ A k + Wq k + S k := by
      exact_mod_cast (by push_cast at h2 ⊢; linarith :
        ((τ + 1 : ℕ) : ℝ) ≤ ((A k + Wq k + S k : ℕ) : ℝ))
    omega

/-- Verbatim observed remaining-work expression using the unshifted index $\tau - A_k - W^q_k$
inside the scheduled service indicator. -/
noncomputable def paperObservedRemainingWork (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) : ℝ :=
  (if scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
    (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
      (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0)

lemma paperObservedRemainingWork_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    paperObservedRemainingWork sr ep A Wq S k τ =
      (if scheduledArrival sr A k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
        (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
          (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0) := by rfl

@[simp] lemma paperObservedRemainingWork_apply (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    paperObservedRemainingWork sr ep A Wq S k τ =
      (if scheduledArrival sr A k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
        (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
          (S k : ℝ) - ((τ : ℝ) - (A k : ℝ) - (Wq k : ℝ)) else 0) := by rfl

private lemma paperObservedRemainingWork_eq_of_coherentRight {sr : SchedulingRule}
    {ep : ObservationEpoch} (hm : windowMode sr ep = .coherentRight)
    {A Wq S : ℕ → ℕ} {k : ℕ} (hS : 1 ≤ S k) (τ : ℕ) :
    paperObservedRemainingWork sr ep A Wq S k τ = actualRemainingWork A Wq S k τ := by
  rw [paperObservedRemainingWork_apply, actualRemainingWork_apply]
  have hq := scheduled_queueWait_iff sr ep A Wq k τ
  have hs := scheduled_service_iff sr ep A Wq hS τ
  rw [hm] at hq hs; rw [windowPred_def] at hs; simp only [hq, hs]

private lemma paperObservedRemainingWork_eq_of_coherentLeft {sr : SchedulingRule}
    {ep : ObservationEpoch} (hm : windowMode sr ep = .coherentLeft)
    {A Wq S : ℕ → ℕ} {k : ℕ} (hS : 1 ≤ S k) (τ : ℕ) :
    paperObservedRemainingWork sr ep A Wq S k τ =
      actualRemainingWork A Wq S k (τ + 1) +
        if A k + Wq k ≤ τ ∧ τ < A k + Wq k + S k then 1 else 0 := by
  rw [paperObservedRemainingWork_apply, actualRemainingWork_apply]
  have hq := scheduled_queueWait_iff sr ep A Wq k τ
  have hs := scheduled_service_iff sr ep A Wq hS τ
  rw [hm] at hq hs; rw [windowPred_def] at hs
  have hq' : (A k < τ + 1 ∧ τ + 1 ≤ A k + Wq k) ↔ (A k ≤ τ ∧ τ < A k + Wq k) := by omega
  have hs' : (A k + Wq k < τ + 1 ∧ τ + 1 ≤ A k + Wq k + S k) ↔
      (A k + Wq k ≤ τ ∧ τ < A k + Wq k + S k) := by omega
  simp only [hq, hs, hq', hs']; split_ifs <;> push_cast <;> ring

/-- Exact customer-cost dichotomy for `paperObservedRemainingWork` under $A_k \ge 1$ and
$S_k \ge 1$: on `coherentRight` regimes it preserves customer cost $G_k$ and `IsCostCoherent`,
whereas on `coherentLeft` regimes it adds $S_k$ per customer ($G_k + S_k$) and violates
`IsCostCoherent`. -/
theorem paperObservedRemainingWork_sum_dichotomy {sr : SchedulingRule} {ep : ObservationEpoch}
    {A Wq S : ℕ → ℕ} (hA1 : ∀ k, 1 ≤ A k) (hS1 : ∀ k, 1 ≤ S k) :
    (windowMode sr ep = .coherentRight →
      (∀ k, discreteCustomerCost (paperObservedRemainingWork sr ep A Wq S) k =
        discreteCustomerCost (actualRemainingWork A Wq S) k) ∧
        IsCostCoherent (actualRemainingWork A Wq S) (paperObservedRemainingWork sr ep A Wq S)) ∧
    (windowMode sr ep = .coherentLeft →
      (∀ k, discreteCustomerCost (paperObservedRemainingWork sr ep A Wq S) k =
        discreteCustomerCost (actualRemainingWork A Wq S) k + (S k : ℝ)) ∧
        (∀ k, (∑' τ : ℕ, paperObservedRemainingWork sr ep A Wq S k (τ + 1)) =
          (∑' τ : ℕ, actualRemainingWork A Wq S k (τ + 1)) + (S k : ℝ)) ∧
        ¬ IsCostCoherent (actualRemainingWork A Wq S)
          (paperObservedRemainingWork sr ep A Wq S)) := by
  refine ⟨fun hm ↦ ⟨fun k ↦ ?_, ?_⟩, fun hm ↦ ?_⟩
  · rw [discreteCustomerCost_def, discreteCustomerCost_def]
    exact tsum_congr fun τ ↦ paperObservedRemainingWork_eq_of_coherentRight hm (hS1 k) τ
  · rw [isCostCoherent_iff]
    exact fun k ↦ tsum_congr fun τ ↦
      paperObservedRemainingWork_eq_of_coherentRight hm (hS1 k) (τ + 1)
  · have hcost : ∀ k, discreteCustomerCost (paperObservedRemainingWork sr ep A Wq S) k =
        discreteCustomerCost (actualRemainingWork A Wq S) k + (S k : ℝ) := fun k ↦ by
      let ind : ℕ → ℝ := fun τ ↦ if A k + Wq k ≤ τ ∧ τ < A k + Wq k + S k then 1 else 0
      have hg_supp : ∀ τ ∉ Finset.Ico (A k) (A k + Wq k + S k),
          actualRemainingWork A Wq S k (τ + 1) = 0 :=
        fun _ hτ ↦ actualRemainingWork_succ_eq_zero_of_notMem_Ico A Wq S hτ
      have hind_supp : ∀ τ ∉ Finset.Ico (A k + Wq k) (A k + Wq k + S k), ind τ = 0 :=
        fun _ hτ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr h) hτ
      have hind_sum : ∑' τ : ℕ, ind τ = (S k : ℝ) := by
        rw [tsum_eq_sum hind_supp, Finset.sum_congr rfl fun τ hτ ↦
          ite_eq_left_iff.mpr fun hn ↦ (hn (Finset.mem_Ico.mp hτ)).elim]; simp [Nat.card_Ico]
      rw [discreteCustomerCost_def,
        tsum_congr (paperObservedRemainingWork_eq_of_coherentLeft hm (hS1 k)),
        (summable_of_ne_finset_zero hg_supp).tsum_add (summable_of_ne_finset_zero hind_supp),
        tsum_succ_actualRemainingWork, hind_sum]
    have htsum : ∀ k, (∑' τ : ℕ, paperObservedRemainingWork sr ep A Wq S k (τ + 1)) =
        (∑' τ : ℕ, actualRemainingWork A Wq S k (τ + 1)) + (S k : ℝ) := fun k ↦ by
      have hp_supp : ∀ τ ∉ Finset.Ico (A k) (A k + Wq k + S k),
          paperObservedRemainingWork sr ep A Wq S k τ = 0 := fun τ hτ ↦ by
        rw [paperObservedRemainingWork_eq_of_coherentLeft hm (hS1 k) τ,
          actualRemainingWork_succ_eq_zero_of_notMem_Ico A Wq S hτ, zero_add]
        exact ite_eq_right_iff.mpr fun h ↦ (hτ (Finset.mem_Ico.mpr ⟨by omega, h.2⟩)).elim
      have h0 : 0 ∉ Finset.Ico (A k) (A k + Wq k + S k) := by
        rw [Finset.mem_Ico]; have := hA1 k; omega
      have htot := (summable_of_ne_finset_zero hp_supp).tsum_eq_zero_add
      rw [hp_supp 0 h0, zero_add, ← discreteCustomerCost_def] at htot
      rw [← htot, hcost k, tsum_succ_actualRemainingWork]
    refine ⟨hcost, htsum, fun hcc ↦ ?_⟩
    have h0 := (isCostCoherent_iff _ _).mp hcc 0; rw [htsum 0] at h0
    linarith [show (1 : ℝ) ≤ (S 0 : ℝ) from Nat.one_le_cast.mpr (hS1 0)]

/-- Concrete single-server FIFO trajectory ($A_k = 2k + 1$, $S_k = 1$, $W^q_k = 0$, $r = 1 / 2$,
$ES = ES^2 = 1$, $\rho = 1 / 2 < 1$, coherent regime `(.lasIA, .randomObserver)`) satisfying all
standing hypotheses while `paperObservedRemainingWork` violates `IsCostCoherent` and its Cesàro
system cost rate converges to $1 / 2 \ne 0$. -/
theorem erratum_corollary_7_5_counterexample :
    let A : ℕ → ℕ := fun k ↦ 2 * k + 1
    let S : ℕ → ℕ := fun _ ↦ 1
    let Wq : ℕ → ℕ := lindleyWaitingTime A S
    let f_paper : ℕ → ℕ → ℝ := paperObservedRemainingWork .lasIA .randomObserver A Wq S
    StrictMono A ∧ (∀ k, Wq k = 0) ∧ classifyRegime .lasIA .randomObserver = .coherent ∧
      Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, actualWorkload A Wq S (A k)) / n -
          (∑ j ∈ Finset.Icc 1 n, actualWorkload A Wq S j) / n) atTop (𝓝 0) ∧
      ScheduledCostWindow .lasIA .randomObserver A (fun k ↦ Wq k + S k) f_paper ∧
      ¬ IsCostCoherent (actualRemainingWork A Wq S) f_paper ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_paper j) / τ)
        atTop (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) ≠ (1 / 2 : ℝ) * 1 * 0 + (1 / 2 : ℝ) * (1 - 1) / 2 := by
  intro A S Wq f_paper
  have hstrict : StrictMono A := fun _ _ h ↦ by dsimp [A]; omega
  have hA_top : Tendsto A atTop atTop := hstrict.tendsto_atTop
  have hWq0 : ∀ k, Wq k = 0 := fun k ↦ by
    induction k with
    | zero => simp [Wq]
    | succ m ih => simp [Wq, ih, A, S]
  have hact0 : ∀ k τ, actualRemainingWork A Wq S k τ = 0 := fun k τ ↦ by
    rw [actualRemainingWork_apply, hWq0 k]; dsimp [A, S]
    split_ifs with h1 h2 h2 <;> try omega
    · rw [show τ = 2 * k + 2 by omega]; push_cast; ring
    · ring
  have hV0 : ∀ τ, actualWorkload A Wq S τ = 0 := fun τ ↦ by
    rw [actualWorkload_def, discreteSystemCostRate_def]; simp_rw [hact0, tsum_zero]
  have hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 (1 / 2)) := by
    rw [tendsto_discreteEventCount_div_iff_div_succ hstrict.monotone hA_top (by norm_num)]
    have hinv : Tendsto (fun k : ℕ ↦ (2 : ℝ) - (1 : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 (1 / 2 : ℝ)⁻¹) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)) using 2; norm_num
    refine hinv.congr fun k ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [A]; push_cast; field_simp; ring
  have hL2 : ScheduledCostWindow .lasIA .randomObserver A (fun k ↦ Wq k + S k) f_paper := by
    rw [scheduledCostWindow_iff]; refine ⟨fun k τ hnot ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := not_subwindows_of_not_scheduled .lasIA .randomObserver (by simp [S]) hnot
      dsimp [f_paper]; rw [paperObservedRemainingWork_apply,
        ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, add_zero]
    · rw [tendsto_div_scheduledArrival_iff .lasIA hA_top]
      exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hA_top)).congr fun k ↦ by simp [hWq0 k, S]
  have hnot_cc : ¬ IsCostCoherent (actualRemainingWork A Wq S) f_paper :=
    ((paperObservedRemainingWork_sum_dichotomy (sr := .lasIA) (ep := .randomObserver)
      (A := A) (Wq := Wq) (S := S) (fun k ↦ by dsimp [A]; omega) (fun _ ↦ le_rfl)).2 rfl).2.2
  have hfp_eval : ∀ k τ, f_paper k τ = if τ = 2 * k + 1 then 1 else 0 := fun k τ ↦ by
    dsimp [f_paper]
    rw [paperObservedRemainingWork_eq_of_coherentLeft (sr := .lasIA) (ep := .randomObserver) rfl
      (by simp [S]) τ, hact0 k (τ + 1), zero_add, hWq0 k]; dsimp [A, S]
    simp only [show (2 * k + 1 + 0 ≤ τ ∧ τ < 2 * k + 1 + 0 + 1) ↔ τ = 2 * k + 1 by omega]
  have hrate_eval : ∀ j, discreteSystemCostRate f_paper j = if j % 2 = 1 then 1 else 0 := by
    intro j; rw [discreteSystemCostRate_def]; split_ifs with hj
    · have hsingle : ∀ k, f_paper k j = if k = j / 2 then (1 : ℝ) else 0 := fun k ↦ by
        rw [hfp_eval k j]; simp only [show (j = 2 * k + 1) ↔ (k = j / 2) by omega]
      simp_rw [hsingle, tsum_ite_eq]
    · simp [fun k ↦ (hfp_eval k j).trans (ite_eq_right_iff.mpr (by omega))]
  have hcnt : ∀ τ, discreteEventCount A τ = (τ + 1) / 2 := fun τ ↦ by
    have hset : discreteEventSet A τ = Finset.range ((τ + 1) / 2) := by
      ext k; rw [mem_discreteEventSet_iff hA_top, Finset.mem_range]; dsimp [A]; omega
    rw [discreteEventCount_def, hset, Finset.card_range]
  have hsum_odd : ∀ τ : ℕ, (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_paper j) =
      (discreteEventCount A τ : ℝ) := fun τ ↦ by
    simp_rw [hcnt]; induction τ with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, hrate_eval (m + 1)]
      split_ifs with hm
      · rw [show (m + 2) / 2 = (m + 1) / 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
      · rw [add_zero, show (m + 2) / 2 = (m + 1) / 2 by omega]
  exact ⟨hstrict, hWq0, by decide, hlam, by simp [hV0], hL2, hnot_cc,
    by simp_rw [hsum_odd]; exact hlam, by norm_num⟩

/-- Repaired observed remaining work of customer $k$ at epoch $\tau$, subtracting the cumulative
count of observed service epochs in $\{0, \dots, \tau\}$ during scheduled service. -/
noncomputable def observedRemainingWork (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) : ℝ :=
  (if scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
    (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
      (S k : ℝ) - ∑ j ∈ Finset.range (τ + 1),
        if scheduledServiceStart sr A Wq k < obsTime sr ep j ∧
          obsTime sr ep j ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k
        then (1 : ℝ) else 0 else 0)

lemma observedRemainingWork_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    observedRemainingWork sr ep A Wq S k τ =
      (if scheduledArrival sr A k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
        (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
          (S k : ℝ) - ∑ j ∈ Finset.range (τ + 1),
            if scheduledServiceStart sr A Wq k < obsTime sr ep j ∧
              obsTime sr ep j ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k
            then (1 : ℝ) else 0 else 0) := by rfl

@[simp] lemma observedRemainingWork_apply (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq S : ℕ → ℕ) (k τ : ℕ) :
    observedRemainingWork sr ep A Wq S k τ =
      (if scheduledArrival sr A k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledServiceStart sr A Wq k then (S k : ℝ) else 0) +
        (if scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
          obsTime sr ep τ ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k then
          (S k : ℝ) - ∑ j ∈ Finset.range (τ + 1),
            if scheduledServiceStart sr A Wq k < obsTime sr ep j ∧
              obsTime sr ep j ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k
            then (1 : ℝ) else 0 else 0) := by rfl

private lemma observedRemainingWork_eq_of_coherentRight {sr : SchedulingRule}
    {ep : ObservationEpoch} (hm : windowMode sr ep = .coherentRight)
    {A Wq S : ℕ → ℕ} {k : ℕ} (hS : 1 ≤ S k) (τ : ℕ) :
    observedRemainingWork sr ep A Wq S k τ = actualRemainingWork A Wq S k τ := by
  rw [observedRemainingWork_apply, actualRemainingWork_apply]
  have hq := scheduled_queueWait_iff sr ep A Wq k τ
  have hs : ∀ j, (scheduledServiceStart sr A Wq k < obsTime sr ep j ∧
      obsTime sr ep j ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k) ↔
      (A k + Wq k < j ∧ j ≤ A k + Wq k + S k) := fun j ↦ by
    rw [scheduled_service_iff sr ep A Wq hS j, hm, windowPred_def]
  rw [hm] at hq; simp_rw [hs]; simp only [hq]; congr 1; split_ifs with hserv
  · rw [← Finset.sum_filter, show {j ∈ Finset.range (τ + 1) |
        A k + Wq k < j ∧ j ≤ A k + Wq k + S k} = Finset.Ioc (A k + Wq k) τ by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega,
      Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hserv.1.le,
      Nat.cast_add]; ring
  · rfl

private lemma observedRemainingWork_eq_of_coherentLeft {sr : SchedulingRule}
    {ep : ObservationEpoch} (hm : windowMode sr ep = .coherentLeft)
    {A Wq S : ℕ → ℕ} {k : ℕ} (hS : 1 ≤ S k) (τ : ℕ) :
    observedRemainingWork sr ep A Wq S k τ = actualRemainingWork A Wq S k (τ + 1) := by
  rw [observedRemainingWork_apply, actualRemainingWork_apply]
  have hq := scheduled_queueWait_iff sr ep A Wq k τ
  have hs : ∀ j, (scheduledServiceStart sr A Wq k < obsTime sr ep j ∧
      obsTime sr ep j ≤ scheduledDeparture sr (fun m ↦ A m + Wq m + S m) k) ↔
      (A k + Wq k ≤ j ∧ j < A k + Wq k + S k) := fun j ↦ by
    rw [scheduled_service_iff sr ep A Wq hS j, hm, windowPred_def]
  rw [hm] at hq; simp_rw [hs]
  have hq' : (A k < τ + 1 ∧ τ + 1 ≤ A k + Wq k) ↔ (A k ≤ τ ∧ τ < A k + Wq k) := by omega
  have hs' : (A k + Wq k < τ + 1 ∧ τ + 1 ≤ A k + Wq k + S k) ↔
      (A k + Wq k ≤ τ ∧ τ < A k + Wq k + S k) := by omega
  simp only [hq, hq', hs']; congr 1; split_ifs with hserv
  · rw [← Finset.sum_filter, show {j ∈ Finset.range (τ + 1) |
        A k + Wq k ≤ j ∧ j < A k + Wq k + S k} = Finset.Ico (A k + Wq k) (τ + 1) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : A k + Wq k ≤ τ + 1)]; push_cast; ring
  · rfl

/-- Across all 17 coherent `(SchedulingRule, ObservationEpoch)` regimes with $A_k \ge 1$ and
$S_k \ge 1$, `observedRemainingWork` satisfies `ScheduledCostWindow` and `IsCostCoherent`, its
Cesàro system workload converges to $r \cdot ESW^q + r (ES^2 - ES) / 2$, and under single-server
FIFO with uncorrelation, stability ($r \cdot ES < 1$), and arrival-average workload matching
time-average workload it yields $EV = r \cdot ES \cdot EW^q + r (ES^2 - ES) / 2$ and
$EW^q = \frac{r (ES^2 - ES)}{2 (1 - r \cdot ES)}$. -/
theorem corollary_7_5_coherent_workload_repaired {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A Wq S : ℕ → ℕ} {r ES ES2 EWq ESWq : ℝ}
    (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hA1 : ∀ k, 1 ≤ A k) (hS1 : ∀ k, 1 ≤ S k) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES))
    (hES2 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2))
    (hEWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 EWq))
    (hESWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) * (Wq k : ℝ)) / n)
      atTop (𝓝 ESWq)) :
    let f_obs := observedRemainingWork sr ep A Wq S
    ScheduledCostWindow sr ep A (fun k ↦ Wq k + S k) f_obs ∧
      IsCostCoherent (actualRemainingWork A Wq S) f_obs ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_obs j) / τ)
        atTop (𝓝 (r * ESWq + r * (ES2 - ES) / 2)) ∧
      (StrictMono A → Wq = lindleyWaitingTime A S → ESWq = ES * EWq → r * ES < 1 →
        Tendsto (fun n : ℕ ↦
          (∑ k ∈ Finset.range n, actualWorkload A Wq S (A k)) / n -
            (∑ j ∈ Finset.Icc 1 n, discreteSystemCostRate f_obs j) / n) atTop (𝓝 0) →
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_obs j) / τ)
          atTop (𝓝 (r * ES * EWq + r * (ES2 - ES) / 2)) ∧
          EWq = r * (ES2 - ES) / (2 * (1 - r * ES))) := by
  intro f_obs
  have hW1 : ∀ k, 1 ≤ Wq k + S k := fun k ↦ by have := hS1 k; omega
  have hf_L1 := hasFiniteCostWindow_actualRemainingWork hmono hA hr hlam hES hEWq
  have hf_L2 : ScheduledCostWindow sr ep A (fun k ↦ Wq k + S k) f_obs := by
    rw [scheduledCostWindow_iff]
    refine ⟨fun k τ hnot ↦ ?_, (tendsto_div_scheduledArrival_iff sr hA).mpr hf_L1.2⟩
    obtain ⟨h1, h2⟩ := not_subwindows_of_not_scheduled sr ep (hS1 k) hnot
    dsimp [f_obs]; rw [observedRemainingWork_apply, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, add_zero]
  have hm_or : windowMode sr ep = .coherentRight ∨ windowMode sr ep = .coherentLeft := by
    rw [classifyRegime_def] at hcoh; rcases hm : windowMode sr ep <;> simp_all
  have hf_obs_nn : ∀ k τ, 0 ≤ f_obs k τ := fun k τ ↦ by
    dsimp [f_obs]; rcases hm_or with hm | hm
    · rw [observedRemainingWork_eq_of_coherentRight hm (hS1 k) τ]
      exact actualRemainingWork_nonneg _ _ _ _ _
    · rw [observedRemainingWork_eq_of_coherentLeft hm (hS1 k) τ]
      exact actualRemainingWork_nonneg _ _ _ _ _
  have hcc : IsCostCoherent (actualRemainingWork A Wq S) f_obs := by
    rw [isCostCoherent_iff_discreteCustomerCost hA1 hW1 hf_L1 hf_L2]
    intro k; dsimp [f_obs]; rcases hm_or with hm | hm
    · rw [discreteCustomerCost_def, discreteCustomerCost_def]
      exact tsum_congr fun τ ↦ observedRemainingWork_eq_of_coherentRight hm (hS1 k) τ
    · rw [discreteCustomerCost_def,
        tsum_congr (observedRemainingWork_eq_of_coherentLeft hm (hS1 k)),
        tsum_succ_actualRemainingWork]
  have hG := tendsto_customerCost_actualRemainingWork (A := A) hES hES2 hESWq
  have hH := (corollary_7_4_coherent_h_eq_lambda_g hmono hA hA1 hW1 hf_L1 hf_obs_nn hf_L2 hcc hr
    hlam hG).2
  rw [show r * (ESWq + (ES2 - ES) / 2) = r * ESWq + r * (ES2 - ES) / 2 by ring] at hH
  refine ⟨hf_L2, hcc, hH, fun hstrict hWq_eq hunc_eq hrho hasta ↦ ?_⟩
  have hH_unc : Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f_obs j) / τ)
      atTop (𝓝 (r * ES * EWq + r * (ES2 - ES) / 2)) := by simpa [hunc_eq, mul_assoc] using hH
  have hEVA : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, actualWorkload A Wq S (A k)) / n)
      atTop (𝓝 EWq) := by
    subst hWq_eq; simpa [actualWorkload_arrival_eq_lindleyWaitingTime hstrict S] using hEWq
  have heq := tendsto_nhds_unique (hEVA.sub hH_unc) hasta
  exact ⟨hH_unc, by rw [eq_div_iff (by linarith : 2 * (1 - r * ES) ≠ 0)]; linarith⟩

/-- For any coherent `B/Geom/1` regime with arrival rate $0 < \alpha < \beta \le 1$ and positive
geometric service law `posGeomPMF` ($ES = 1 / \beta$, $ES^2 = (2 - \beta) / \beta^2$,
$\rho = \alpha / \beta < 1$), the Pollaczek–Khinchine formula yields mean queue wait
$W_q = \frac{\rho (1 - \beta)}{\beta - \alpha}$ and coherent mean sojourn time
$W = W_q + \frac{1}{\beta} = \frac{1 - \alpha}{\beta - \alpha}$. -/
theorem remark_7_6_bGeom1_pk_waiting_times {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1) :
    let hβ0 : 0 < β := hα0.trans hαβ
    let ES : ℝ := ∑' n : ℕ, (n : ℝ) * (posGeomPMF hβ0 hβ1 n).toReal
    let ES2 : ℝ := ∑' n : ℕ, (n : ℝ) ^ 2 * (posGeomPMF hβ0 hβ1 n).toReal
    let ρ : ℝ := α * ES
    (ES = 1 / β ∧ ES2 = (2 - β) / β ^ 2 ∧ ρ = α / β ∧ ρ < 1) ∧
      (α * (ES2 - ES) / (2 * (1 - ρ)) = ρ * (1 - β) / (β - α) ∧
        ρ * (1 - β) / (β - α) + ES = (1 - α) / (β - α)) ∧
      (∀ {A S : ℕ → ℕ} {EWq : ℝ}, StrictMono A → (∀ k, 1 ≤ S k) →
        Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 α) →
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES) →
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ) ^ 2) / n) atTop (𝓝 ES2) →
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (lindleyWaitingTime A S k : ℝ)) / n)
          atTop (𝓝 EWq) →
        Tendsto (fun n : ℕ ↦
          (∑ k ∈ Finset.range n, (S k : ℝ) * (lindleyWaitingTime A S k : ℝ)) / n)
          atTop (𝓝 (ES * EWq)) →
        Tendsto (fun n : ℕ ↦
          (∑ k ∈ Finset.range n, actualWorkload A (lindleyWaitingTime A S) S (A k)) / n -
            (∑ j ∈ Finset.Icc 1 n, actualWorkload A (lindleyWaitingTime A S) S j) / n)
          atTop (𝓝 0) →
        EWq = ρ * (1 - β) / (β - α) ∧
          Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n,
            observedSojournTime sr ep A (fun m ↦ A m + lindleyWaitingTime A S m + S m) k) / n)
            atTop (𝓝 ((1 - α) / (β - α)))) := by
  intro hβ0 ES ES2 ρ
  have hES_eq : ES = 1 / β := tsum_posGeomPMF_mean hβ0 hβ1
  have hES2_eq : ES2 = (2 - β) / β ^ 2 := tsum_posGeomPMF_sq hβ0 hβ1
  have hρ_eq : ρ = α / β := by dsimp [ρ]; rw [hES_eq]; ring
  have hρ_lt : ρ < 1 := by rw [hρ_eq, div_lt_one hβ0]; exact hαβ
  have hβne : β ≠ 0 := hβ0.ne'
  have hden : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
  have hpk_wq : α * (ES2 - ES) / (2 * (1 - ρ)) = ρ * (1 - β) / (β - α) := by
    rw [hES_eq, hES2_eq, hρ_eq]; field_simp [hβne, hden]; ring
  have hpk_w : ρ * (1 - β) / (β - α) + ES = (1 - α) / (β - α) := by
    rw [hES_eq, hρ_eq]; field_simp [hβne, hden]; ring
  refine ⟨⟨hES_eq, hES2_eq, hρ_eq, hρ_lt⟩, ⟨hpk_wq, hpk_w⟩,
    fun {A S EWq} hstrict hS1 hlam hES hES2 hEWq hunc hasta ↦ ?_⟩
  have hEWq_val : EWq = ρ * (1 - β) / (β - α) :=
    (corollary_7_3_pollaczek_khinchine hstrict hα0.le hρ_lt hlam hES hES2 hEWq hunc hasta).trans
      hpk_wq
  have hW_lim := mean_sojourn_eq_queue_add_service_of_coherent (A := A) hcoh hS1 (fun _ ↦ rfl)
    hEWq hES
  rw [hEWq_val, hpk_w] at hW_lim; exact ⟨hEWq_val, hW_lim⟩

/-- Expanding each customer $k$ with work requirement $S_k$ into a batch of $S_k$ unit-service
sub-customers arriving at $A_k$ with sub-waiting times $W^q_k + j$ ($0 \le j < S_k$) and service
time $1$ reproduces `actualRemainingWork` per customer and `actualWorkload` at every slot $\tau$,
and therefore shares the identical time-average limit. -/
theorem remark_7_7_unit_service_batch_workload (A Wq S : ℕ → ℕ) :
    (∀ k τ : ℕ, actualRemainingWork A Wq S k τ = ∑ j ∈ Finset.range (S k),
      actualRemainingWork (fun _ ↦ A k) (fun j ↦ Wq k + j) (fun _ ↦ 1) j τ) ∧
    (∀ k τ : ℕ, actualRemainingWork A Wq S k τ =
      ∑ j ∈ Finset.range (S k), if A k < τ ∧ τ ≤ A k + Wq k + j then (1 : ℝ) else 0) ∧
    (∀ τ : ℕ, actualWorkload A Wq S τ = ∑' k : ℕ, ∑ j ∈ Finset.range (S k),
      actualRemainingWork (fun _ ↦ A k) (fun j ↦ Wq k + j) (fun _ ↦ 1) j τ) ∧
    (∀ EV : ℝ,
      Tendsto (fun τ : ℕ ↦ (∑ m ∈ Finset.Icc 1 τ, ∑' k : ℕ, ∑ j ∈ Finset.range (S k),
        if A k < m ∧ m ≤ A k + Wq k + j then (1 : ℝ) else 0) / τ) atTop (𝓝 EV) ↔
      Tendsto (fun τ : ℕ ↦ (∑ m ∈ Finset.Icc 1 τ, actualWorkload A Wq S m) / τ)
        atTop (𝓝 EV)) := by
  have hunit : ∀ k j τ : ℕ,
      actualRemainingWork (fun _ ↦ A k) (fun j ↦ Wq k + j) (fun _ ↦ 1) j τ =
        if A k < τ ∧ τ ≤ A k + Wq k + j then (1 : ℝ) else 0 := fun k j τ ↦ by
    rw [actualRemainingWork_apply]; split_ifs <;> try omega
    all_goals try rw [show τ = A k + (Wq k + j) + 1 by omega]
    all_goals push_cast; ring
  have hbatch : ∀ k τ : ℕ, actualRemainingWork A Wq S k τ =
      ∑ j ∈ Finset.range (S k), if A k < τ ∧ τ ≤ A k + Wq k + j then (1 : ℝ) else 0 := by
    intro k τ; rw [actualRemainingWork_apply, ← Finset.sum_filter]
    split_ifs with h1 h2 h2
    · omega
    · rw [show {j ∈ Finset.range (S k) | A k < τ ∧ τ ≤ A k + Wq k + j} = Finset.range (S k) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]; simp
    · rw [zero_add, show {j ∈ Finset.range (S k) | A k < τ ∧ τ ≤ A k + Wq k + j} =
          Finset.Ico (τ - (A k + Wq k)) (S k) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        show S k - (τ - (A k + Wq k)) = A k + Wq k + S k - τ by omega, Nat.cast_sub h2.2]
      push_cast; ring
    · rw [show {j ∈ Finset.range (S k) | A k < τ ∧ τ ≤ A k + Wq k + j} = ∅ by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        omega]; simp
  refine ⟨fun k τ ↦ ?_, hbatch, fun τ ↦ ?_, fun EV ↦ ?_⟩
  · rw [hbatch k τ]; exact Finset.sum_congr rfl fun j _ ↦ (hunit k j τ).symm
  · rw [actualWorkload_def, discreteSystemCostRate_def]
    exact tsum_congr fun k ↦ by
      rw [hbatch k τ]; exact Finset.sum_congr rfl fun j _ ↦ (hunit k j τ).symm
  · have hV : ∀ m, (∑' k : ℕ, ∑ j ∈ Finset.range (S k),
          if A k < m ∧ m ≤ A k + Wq k + j then (1 : ℝ) else 0) =
        actualWorkload A Wq S m := fun m ↦ by
      rw [actualWorkload_def, discreteSystemCostRate_def]
      exact tsum_congr fun k ↦ (hbatch k m).symm
    simp_rw [hV]

end Papers.arxiv_2509_01696
