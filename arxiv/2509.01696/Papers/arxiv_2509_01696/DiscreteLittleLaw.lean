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
public import Papers.arxiv_2509_01696.SchedulingCoherence

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sample-Path Little's Law for Discrete-Time Queues with Scheduling Rules

This module formalizes Section 4 and Section 8 (Appendix) of Muhammad El-Taha, *Classification of
Discrete-Time Queues* (`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`) under standard Lean
axioms:

1. **FIFO vs. non-FIFO departure sets and slot-boundary conservation (Section 4)**: range
   characterization of `discreteEventSet D τ` under FIFO (`Monotone D`), a non-FIFO sample path
   with positive service times where `discreteEventSet D 3` is not an initial range, exact
   slot-boundary queue-length conservation relating $L(\tau)$, $L_{\mathrm{left}}(\tau)$, and
   $A(\tau) - D(\tau)$, and indicator series representations for both endpoint conventions.
2. **Sample-path rate duality and finite-horizon sandwich (Section 8 Appendix)**: Lemma 8.1
across $\lambda \in [0, \infty]$ in `/ (k + 1)`, `/ k`, and unified `ℝ≥0∞`
   forms, and Lemma 8.2 proving all three repaired
   finite-horizon identities (`lemma_8_2_finite_horizon_equalities`) alongside a formal
   counterexample to the unshifted `{k : A_k < τ ≤ D_k}` index set
   (`erratum_lemma_8_2_finite_horizon_counterexample`) and the unaltered two-sided basic inequality.
3. **Sample-path Little's law, endpoint reversal invariance, and busy-period example
   (Section 4)**: Theorem 4.1 for right-closed and left-closed queue
   lengths over `Finset.Icc 1 τ` and `Finset.range (τ + 1)`, $W_k / A_k \to 0$, and the repeating
   3-customer busy-period example verifying $L = 8 / 7 = (3 / 7)(8 / 3)$.
4. **Little's law for queues with scheduling rules (Subsection 4.1)**: the scheduled
   finite-horizon basic inequality, scheduled rate limits
   $W^o_k / k \to 0$ and $k / A'_k \to \lambda$, Theorem 4.2, and the Dattatreya–Singh `EAS` epoch
   relationships.

## Main declarations

- `Papers.arxiv_2509_01696.fifo_departure_set_eq_range`,
  `exists_non_fifo_departure_set_ne_range`,
  `discreteQueueLength_add_arrivals_eq_sub_add_departures`,
  `discreteQueueLength_eq_sub_iff_eq_slot_events`,
  `discreteQueueLength_and_sojourn_indicator_identities`.
- `Papers.arxiv_2509_01696.lemma_8_1_rate_duality`, `lemma_8_1_rate_duality_ennreal`,
  `lemma_8_2_finite_horizon_equalities`, `erratum_lemma_8_2_finite_horizon_counterexample`,
  `lemma_8_2_basic_inequality`.
- `Papers.arxiv_2509_01696.tendsto_sojourn_div_arrival_zero`, `theorem_4_1_discrete_little_law`,
  `busyPeriodExampleArrival`, `busyPeriodExampleDeparture`, `section_4_busy_period_example`.
- `Papers.arxiv_2509_01696.lemma_scheduled_basic_ineq`, `tendsto_scheduled_rates_of_cesaro`,
  `theorem_4_2_scheduled_little_law`, `eas_outside_sub_random_eq_rate`.

## Source correspondence

All references below point to `Classification-DTQ-Aug25.TEX`
(`arXiv:2509.01696v1`):

- Section 4, lines 623–646:
  `fifo_departure_set_eq_range`, `exists_non_fifo_departure_set_ne_range`,
  `discreteQueueLength_add_arrivals_eq_sub_add_departures`,
  `discreteQueueLength_eq_sub_iff_eq_slot_events`, `discreteQueueLength_eq_sub_of_no_slot_events`,
  `discreteQueueLength_and_sojourn_indicator_identities`.
- Section 8 Appendix, Lemma 8.1 (`\label{lem:nt}`, lines 1487–1492) and Lemma 8.2
  (`\label{lem:ineq}`, lines 1498–1514): `lemma_8_1_rate_duality`,
  `lemma_8_1_rate_duality_ennreal`, `lemma_8_2_finite_horizon_equalities`,
  `erratum_lemma_8_2_finite_horizon_counterexample`, `lemma_8_2_basic_inequality`.
- Section 4, Theorem 4.1 (`\label{thm:lastword}`, lines 653–674 and 1517–1566):
  `tendsto_sojourn_div_arrival_zero`, `theorem_4_1_discrete_little_law`,
  `busyPeriodExampleArrival`, `busyPeriodExampleDeparture`, `section_4_busy_period_example`.
- Subsection 4.1, Theorem 4.2 (`\label{thm:LL}`, lines 678–756):
  `lemma_scheduled_basic_ineq`, `tendsto_scheduled_rates_of_cesaro`,
  `theorem_4_2_scheduled_little_law`, `eas_outside_sub_random_eq_rate`.

## Formalization Notes

In Section 4 (`\label{eq:defL}`, line 634) and in the proof of Lemma 8.2 (`\label{lem:ineq}`,
lines 1507–1512 of `arXiv:2509.01696v1`), subtracting cumulative departures
$D(\tau) = \#\{k : D_k \le \tau\}$ from cumulative arrivals $A(\tau) = \#\{k : A_k \le \tau\}$
isolates $\{k : A_k \le \tau < D_k\}$ (`discreteLeftQueueSet A D τ`) rather than
$\{k : A_k < \tau \le D_k\}$ (`discreteQueueSet A D τ`) whenever an arrival or departure occurs
at integer slot boundary $\tau$ (`erratum_lemma_8_2_finite_horizon_counterexample`). Replacing the
remainder index set by `discreteLeftQueueSet A D τ` yields the exact slot-boundary conservation law
(`discreteQueueLength_add_arrivals_eq_sub_add_departures`) and the three finite-horizon equalities
(`lemma_8_2_finite_horizon_equalities`), from which Lemma 8.2's basic inequality
(`\label{eq:bbasic}`, `lemma_8_2_basic_inequality`) follows unaltered.
-/

public section

namespace Papers.arxiv_2509_01696

open Filter Topology ProbabilityTheory MeasureTheory Finset
open scoped ENNReal

/-! ### Section 4: FIFO vs. non-FIFO departure sets, conservation, and indicator series -/

/-- Under a first-in, first-out departure discipline (`Monotone D`) on a sample path with
`Tendsto A atTop atTop` and `∀ k, A k ≤ D k`, `discreteEventSet D τ` equals the initial segment
`Finset.range (discreteEventCount D τ)` with threshold `D (discreteEventCount D τ - 1) ≤ τ <
D (discreteEventCount D τ)`. -/
theorem fifo_departure_set_eq_range {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (hD_mono : Monotone D) (τ : ℕ) :
    discreteEventSet D τ = Finset.range (discreteEventCount D τ) ∧
      τ < D (discreteEventCount D τ) ∧
      (1 ≤ discreteEventCount D τ → D (discreteEventCount D τ - 1) ≤ τ) := by
  have hD := tendsto_departure_atTop hA hAD
  exact ⟨discreteEventSet_eq_range hD_mono hD τ, lt_arrival_discreteEventCount hD_mono hD τ,
    arrival_pred_le_of_pos hD_mono hD⟩

/-- Concrete non-FIFO sample path with monotone arrivals `A k = k + 1`, positive service times
`A k + 1 ≤ D k`, and an overtaking departure (`D 0 = 4, D 1 = 3`) for which `discreteEventSet D 3`
equals `{1}` rather than `Finset.range (discreteEventCount D 3) = {0}`. -/
theorem exists_non_fifo_departure_set_ne_range :
    ∃ A D : ℕ → ℕ, Monotone A ∧ Tendsto A atTop atTop ∧ (∀ k, A k + 1 ≤ D k) ∧
      discreteEventSet D 3 = {1} ∧ discreteEventCount D 3 = 1 ∧
      discreteEventSet D 3 ≠ Finset.range (discreteEventCount D 3) := by
  let A : ℕ → ℕ := fun k ↦ k + 1
  let D : ℕ → ℕ | 0 => 4 | 1 => 3 | k + 2 => k + 5
  have hA : Tendsto A atTop atTop := tendsto_add_atTop_nat 1
  have hAD : ∀ k, A k + 1 ≤ D k
    | 0 => by decide
    | 1 => by decide
    | k + 2 => by dsimp [A, D]; omega
  have hD := tendsto_departure_atTop hA fun k ↦ (Nat.le_succ (A k)).trans (hAD k)
  have hset : discreteEventSet D 3 = {1} := by
    ext k; rw [mem_discreteEventSet_iff hD, Finset.mem_singleton]
    rcases k with _ | _ | m <;> simp [D]
  have hcnt : discreteEventCount D 3 = 1 := by rw [discreteEventCount_def, hset]; rfl
  exact ⟨A, D, fun _ _ h ↦ Nat.add_le_add_right h 1, hA, hAD, hset, hcnt,
    by rw [hset, hcnt]; decide⟩

/-- Exact slot-boundary queue-length conservation: at every slot `τ`, the right-closed queue
length plus slot-`τ` arrivals equals `discreteEventCount A τ - discreteEventCount D τ` plus
slot-`τ` departures, complementing `discreteQueueLength_eq_sub_pred` and
`discreteLeftQueueLength_eq_sub`. -/
theorem discreteQueueLength_add_arrivals_eq_sub_add_departures {A D : ℕ → ℕ}
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    discreteQueueLength A D τ + #{k ∈ discreteEventSet A τ | A k = τ} =
      (discreteEventCount A τ - discreteEventCount D τ) +
        #{k ∈ discreteEventSet D τ | D k = τ} := by
  have hD := tendsto_departure_atTop hA hAD
  rw [← discreteLeftQueueLength_eq_sub hA hAD τ, discreteQueueLength_def,
    discreteLeftQueueLength_def]
  let S := {k ∈ discreteEventSet A τ | A k < τ ∧ τ ≤ D k ∨ A k = τ}
  have hu1 : discreteQueueSet A D τ ∪ {k ∈ discreteEventSet A τ | A k = τ} = S := by
    ext k; simp only [S, discreteQueueSet_def, Finset.mem_union, Finset.mem_filter]; tauto
  have hd1 : Disjoint (discreteQueueSet A D τ) {k ∈ discreteEventSet A τ | A k = τ} := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have := (mem_discreteQueueSet_iff hA).mp hk1; have := (Finset.mem_filter.mp hk2).2; omega
  have hu2 : discreteLeftQueueSet A D τ ∪ {k ∈ discreteEventSet D τ | D k = τ} = S := by
    ext k; simp only [S, Finset.mem_union, Finset.mem_filter, mem_discreteLeftQueueSet_iff hA,
      mem_discreteEventSet_iff hD, mem_discreteEventSet_iff hA]
    have hk := hAD k; constructor <;> intro h <;> [rcases h with ⟨h1, h2⟩ | ⟨_, rfl⟩;
      rcases h with ⟨_, ⟨hlt, hle⟩ | rfl⟩] <;> omega
  have hd2 : Disjoint (discreteLeftQueueSet A D τ) {k ∈ discreteEventSet D τ | D k = τ} := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have := (mem_discreteLeftQueueSet_iff hA).mp hk1; have := (Finset.mem_filter.mp hk2).2; omega
  have hc1 := Finset.card_union_of_disjoint hd1
  have hc2 := Finset.card_union_of_disjoint hd2
  rw [hu1] at hc1; rw [hu2] at hc2; omega

/-- Exact criterion for `L(τ) = A(τ) - D(τ)`: the right-closed queue length at slot `τ` equals
`discreteEventCount A τ - discreteEventCount D τ` if and only if equal numbers of arrivals and
departures occur at slot `τ`. -/
theorem discreteQueueLength_eq_sub_iff_eq_slot_events {A D : ℕ → ℕ}
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    discreteQueueLength A D τ = discreteEventCount A τ - discreteEventCount D τ ↔
      #{k ∈ discreteEventSet A τ | A k = τ} = #{k ∈ discreteEventSet D τ | D k = τ} := by
  have := discreteQueueLength_add_arrivals_eq_sub_add_departures hA hAD τ; omega

/-- Whenever no arrival and no departure occurs at slot `τ`, `discreteQueueLength A D τ` equals
`discreteEventCount A τ - discreteEventCount D τ`. -/
theorem discreteQueueLength_eq_sub_of_no_slot_events {A D : ℕ → ℕ}
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) {τ : ℕ}
    (hnoA : ∀ k, A k ≠ τ) (hnoD : ∀ k, D k ≠ τ) :
    discreteQueueLength A D τ = discreteEventCount A τ - discreteEventCount D τ := by
  rw [discreteQueueLength_eq_sub_iff_eq_slot_events hA hAD τ,
    show {k ∈ discreteEventSet A τ | A k = τ} = ∅ by ext k; simp [hnoA k],
    show {k ∈ discreteEventSet D τ | D k = τ} = ∅ by ext k; simp [hnoD k]]

private lemma tsum_set_indicator_eq_card (s : Finset ℕ) (P : ℕ → Prop) (hiff : ∀ n, P n ↔ n ∈ s) :
    (∑' n : ℕ, ({n : ℕ | P n}).indicator (1 : ℕ → ℝ) n) = (s.card : ℝ) := by
  have hset : ({n : ℕ | P n} : Set ℕ) = (s : Set ℕ) := by ext n; simp [hiff n]
  rw [hset, tsum_eq_sum (s := s) fun n hn ↦ Set.indicator_of_notMem (by simpa using hn) 1,
    Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by simpa using hn) (1 : ℕ → ℝ)]
  simp

/-- Indicator `tsum` representations of right-closed and left-closed queue lengths and customer
sojourn times, showing that endpoint reversal leaves every individual `discreteSojournTime A D k`
unchanged. -/
theorem discreteQueueLength_and_sojourn_indicator_identities {A D : ℕ → ℕ}
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (τ k : ℕ) :
    (discreteQueueLength A D τ : ℝ) = (∑' m : ℕ, ({m : ℕ | A m < τ ∧ τ ≤ D m}).indicator 1 m) ∧
      (discreteLeftQueueLength A D τ : ℝ) =
        (∑' m : ℕ, ({m : ℕ | A m ≤ τ ∧ τ < D m}).indicator 1 m) ∧
      (discreteSojournTime A D k : ℝ) = (∑' j : ℕ, ({j : ℕ | A k < j ∧ j ≤ D k}).indicator 1 j) ∧
      (discreteSojournTime A D k : ℝ) = (∑' j : ℕ, ({j : ℕ | A k ≤ j ∧ j < D k}).indicator 1 j) :=
  ⟨by rw [tsum_set_indicator_eq_card (discreteQueueSet A D τ) _
        (fun _ ↦ (mem_discreteQueueSet_iff hA).symm), discreteQueueLength_def],
   by rw [tsum_set_indicator_eq_card (discreteLeftQueueSet A D τ) _
        (fun _ ↦ (mem_discreteLeftQueueSet_iff hA).symm), discreteLeftQueueLength_def],
   by rw [tsum_set_indicator_eq_card (Finset.Ioc (A k) (D k)) _ (fun _ ↦ Finset.mem_Ioc.symm),
        discreteSojournTime_eq_card_Ioc (hAD k)],
   by rw [tsum_set_indicator_eq_card (Finset.Ico (A k) (D k)) _ (fun _ ↦ Finset.mem_Ico.symm),
        Nat.card_Ico, discreteSojournTime_def]⟩

/-! ### Section 8 Appendix: Sample-path rate duality and finite-horizon sandwich -/

/-- Sample-path rate duality across all three asymptotic arrival-rate regimes (`r > 0`, `r = 0`,
and `atTop`), in both `/ (k + 1)` and `/ k` customer indexings. -/
theorem lemma_8_1_rate_duality {A : ℕ → ℕ} (hmono : Monotone A) (hA : Tendsto A atTop atTop) :
    (∀ {r : ℝ}, 0 < r →
      (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r) ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop (𝓝 r⁻¹)) ∧
      (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r) ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop (𝓝 r⁻¹))) ∧
    ((Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 0) ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop atTop) ∧
      (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 0) ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop atTop)) ∧
    ((Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop atTop ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / (k + 1)) atTop (𝓝 0)) ∧
      (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop atTop ↔
        Tendsto (fun k : ℕ ↦ (A k : ℝ) / k) atTop (𝓝 0))) :=
  ⟨fun hr ↦ ⟨tendsto_discreteEventCount_div_iff_div_succ hmono hA hr,
      tendsto_discreteEventCount_div_iff_div hmono hA hr⟩,
    ⟨tendsto_discreteEventCount_div_zero_iff hmono hA,
      tendsto_discreteEventCount_div_zero_iff_div hmono hA⟩,
    ⟨tendsto_discreteEventCount_div_atTop_iff hmono hA,
      tendsto_discreteEventCount_div_atTop_iff_div hmono hA⟩⟩

private lemma ennreal_tendsto_ofReal_iff_nhds {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {r : ℝ}
    (hr : 0 ≤ r) :
    Tendsto (fun n ↦ ENNReal.ofReal (x n)) atTop (𝓝 (ENNReal.ofReal r)) ↔
      Tendsto x atTop (𝓝 r) := by
  refine ⟨fun h ↦ ?_, ENNReal.tendsto_ofReal⟩
  have hto := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal hr] at hto
  exact hto.congr fun n ↦ ENNReal.toReal_ofReal (hx n)

private lemma ennreal_tendsto_ofReal_iff_top {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    Tendsto (fun n ↦ ENNReal.ofReal (x n)) atTop (𝓝 ∞) ↔ Tendsto x atTop atTop := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  refine ⟨fun h ↦ Filter.tendsto_atTop.mpr fun M ↦ ?_, fun h y ↦ ?_⟩
  · by_cases hM : M ≤ 0
    · exact Filter.Eventually.of_forall fun n ↦ hM.trans (hx n)
    · push Not at hM
      refine (h ⟨M, hM.le⟩).mono fun n hn ↦ le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        hM.le).mp ((ENNReal.ofReal_eq_coe_nnreal hM.le).symm ▸ hn))
  · filter_upwards [Filter.tendsto_atTop.mp h ((y : ℝ) + 1)] with n hn
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg y.coe_nonneg).mpr (by linarith)

/-- Unified extended-nonnegative-real sample-path rate duality for all `lam : ℝ≥0∞`
(`0 ≤ lam ≤ ∞`): `(discreteEventCount A τ : ℝ≥0∞) / τ → lam` iff `(A k : ℝ≥0∞) / k → lam⁻¹`
(and iff `(A k : ℝ≥0∞) / (k + 1) → lam⁻¹`). -/
theorem lemma_8_1_rate_duality_ennreal {A : ℕ → ℕ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (lam : ℝ≥0∞) :
    (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ≥0∞) / τ) atTop (𝓝 lam) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ≥0∞) / k) atTop (𝓝 lam⁻¹)) ∧
    (Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ≥0∞) / τ) atTop (𝓝 lam) ↔
      Tendsto (fun k : ℕ ↦ (A k : ℝ≥0∞) / (k + 1)) atTop (𝓝 lam⁻¹)) := by
  have hev (g : ℕ → ℕ) : ∀ᶠ n : ℕ in atTop,
      (g n : ℝ≥0∞) / n = ENNReal.ofReal ((g n : ℝ) / n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hev_s : ∀ᶠ k : ℕ in atTop,
      (A k : ℝ≥0∞) / (k + 1) = ENNReal.ofReal ((A k : ℝ) / (k + 1)) :=
    Filter.Eventually.of_forall fun k ↦ by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
  rw [tendsto_congr' (hev (discreteEventCount A)), tendsto_congr' (hev A), tendsto_congr' hev_s]
  rcases eq_or_ne lam 0 with rfl | hne0
  · rw [ENNReal.inv_zero, ← ENNReal.ofReal_zero,
      ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) le_rfl,
      ennreal_tendsto_ofReal_iff_top (fun _ ↦ by positivity),
      ennreal_tendsto_ofReal_iff_top (fun _ ↦ by positivity)]
    exact ⟨tendsto_discreteEventCount_div_zero_iff_div hmono hA,
      tendsto_discreteEventCount_div_zero_iff hmono hA⟩
  · rcases eq_or_ne lam ∞ with rfl | hnetop
    · rw [ENNReal.inv_top, ← ENNReal.ofReal_zero,
        ennreal_tendsto_ofReal_iff_top (fun _ ↦ by positivity),
        ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) le_rfl,
        ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) le_rfl]
      exact ⟨tendsto_discreteEventCount_div_atTop_iff_div hmono hA,
        tendsto_discreteEventCount_div_atTop_iff hmono hA⟩
    · let r := lam.toReal
      have hr : 0 < r := ENNReal.toReal_pos hne0 hnetop
      have hlam : lam = ENNReal.ofReal r := (ENNReal.ofReal_toReal hnetop).symm
      have hinv : lam⁻¹ = ENNReal.ofReal r⁻¹ := by
        rw [hlam, ← ENNReal.ofReal_inv_of_pos hr]
      rw [hinv, hlam, ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) hr.le,
        ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) (inv_pos.mpr hr).le,
        ennreal_tendsto_ofReal_iff_nhds (fun _ ↦ by positivity) (inv_pos.mpr hr).le]
      exact ⟨tendsto_discreteEventCount_div_iff_div hmono hA hr,
        tendsto_discreteEventCount_div_iff_div_succ hmono hA hr⟩

/-- Exact finite-horizon sample-path identities decomposing $\sum_{j=1}^\tau L(j)$ into arrived
sojourn times minus remaining service, departed sojourn times plus elapsed service, and active
customer sojourn times as arrived minus departed sums. -/
theorem lemma_8_2_finite_horizon_equalities {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    (∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) =
        (∑ k ∈ discreteEventSet A τ, (discreteSojournTime A D k : ℝ)) -
          ∑ k ∈ discreteLeftQueueSet A D τ, ((D k : ℝ) - (τ : ℝ))) ∧
      (∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) =
        (∑ k ∈ discreteEventSet D τ, (discreteSojournTime A D k : ℝ)) +
          ∑ k ∈ discreteLeftQueueSet A D τ, ((τ : ℝ) - (A k : ℝ))) ∧
      (∑ k ∈ discreteLeftQueueSet A D τ, (discreteSojournTime A D k : ℝ) =
        (∑ k ∈ discreteEventSet A τ, (discreteSojournTime A D k : ℝ)) -
          ∑ k ∈ discreteEventSet D τ, (discreteSojournTime A D k : ℝ)) := by
  have h1 := natCast_sum_discreteQueueLength_add_rem_eq_sum_arrival hA hAD τ
  have h2 := natCast_sum_discreteQueueLength_eq_sum_departure_add_elapsed hA hAD τ
  have helapsed : ∑ k ∈ {m ∈ discreteEventSet A τ | A m < τ ∧ τ < D m}, ((τ : ℝ) - (A k : ℝ)) =
      ∑ k ∈ discreteLeftQueueSet A D τ, ((τ : ℝ) - (A k : ℝ)) := by
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · obtain ⟨_, ha, hd⟩ := Finset.mem_filter.mp hk
      exact (mem_discreteLeftQueueSet_iff hA).mpr ⟨ha.le, hd⟩
    · obtain ⟨ha, hd⟩ := (mem_discreteLeftQueueSet_iff hA).mp hk
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact sub_self (A k : ℝ)
      · exact absurd (Finset.mem_filter.mpr ⟨(mem_discreteEventSet_iff hA).mpr ha, hlt, hd⟩) hnot
  rw [helapsed] at h2
  have hsumW : (∑ k ∈ discreteLeftQueueSet A D τ, ((D k : ℝ) - (τ : ℝ))) +
      ∑ k ∈ discreteLeftQueueSet A D τ, ((τ : ℝ) - (A k : ℝ)) =
      ∑ k ∈ discreteLeftQueueSet A D τ, (discreteSojournTime A D k : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [natCast_discreteSojournTime_eq_sub (hAD k)]; ring
  exact ⟨by linarith, h2, by linarith⟩

/-- Two-sided finite-horizon basic inequality bounding cumulative queue length between cumulative
departed sojourn times and cumulative arrived sojourn times. -/
theorem lemma_8_2_basic_inequality {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k ≤ D k) (τ : ℕ) :
    (∑ k ∈ discreteEventSet D τ, discreteSojournTime A D k ≤
        ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j ∧
      ∑ j ∈ Finset.Icc 1 τ, discreteQueueLength A D j ≤
        ∑ k ∈ discreteEventSet A τ, discreteSojournTime A D k) ∧
    (∑ k ∈ discreteEventSet D τ, (discreteSojournTime A D k : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ) ≤
        ∑ k ∈ discreteEventSet A τ, (discreteSojournTime A D k : ℝ)) :=
  ⟨⟨sum_departure_le_sum_discreteQueueLength hA hAD τ,
      sum_discreteQueueLength_le_sum_arrival hA hAD τ⟩,
    ⟨natCast_sum_departure_le_sum_discreteQueueLength hA hAD τ,
      natCast_sum_discreteQueueLength_le_sum_arrival hA hAD τ⟩⟩

/-! ### Section 4: Sample-path Little's law, endpoint reversal, and busy-period example -/

private lemma tendsto_div_zero_of_cesaro {a : ℕ → ℝ} {M : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 M)) :
    Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ a k / (k : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (show Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.sub hinv).congr fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hsucc : Tendsto (fun k : ℕ ↦ a k / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have hsub := (ha.comp (tendsto_add_atTop_nat 1)).sub (h1.mul ha)
    rw [one_mul, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hk0, hk1]; ring
  have h1_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have hinv := h1.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun k ↦ inv_div (k : ℝ) ((k : ℝ) + 1)
  have hratio := h1_inv.mul hsucc; rw [mul_zero] at hratio
  refine ⟨hsucc, hratio.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]

/-- Asymptotic negligibility $W_k / k \to 0$ and $W_k / A_k \to 0$ when the arrival rate `r > 0`
and mean sojourn time `W` are finite. -/
theorem tendsto_sojourn_div_arrival_zero {A D : ℕ → ℕ} {r W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hr : 0 < r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    Tendsto (fun k : ℕ ↦ (discreteSojournTime A D k : ℝ) / k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (discreteSojournTime A D k : ℝ) / (A k : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hWk1, hWk⟩ := tendsto_div_zero_of_cesaro hW
  have hdiv := hWk1.div ((tendsto_discreteEventCount_div_iff_div_succ hmono hA hr).mp hlam)
    (inv_ne_zero hr.ne')
  rw [zero_div] at hdiv
  refine ⟨hWk, hdiv.congr' ?_⟩
  filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
  have hAk : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  field_simp [hAk, hk1]

private lemma sum_range_succ_eq_zero_add_sum_Icc (g : ℕ → ℝ) (τ : ℕ) :
    ∑ j ∈ Finset.range (τ + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 τ, g j := by
  induction τ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), add_assoc]

private lemma tendsto_sum_Icc_one_div_iff_range_succ {g : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, g j) / τ) atTop (𝓝 L) ↔
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), g j) / τ) atTop (𝓝 L) := by
  have hg0 : Tendsto (fun τ : ℕ ↦ g 0 / (τ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [sum_range_succ_eq_zero_add_sum_Icc, add_div] using hg0.add h
  · simpa [sum_range_succ_eq_zero_add_sum_Icc, add_div] using h.sub hg0

/-- Discrete-time sample-path Little's law ($L = \lambda W$) and left/right endpoint reversal
invariance: when $\tau^{-1} A(\tau) \to r \ge 0$ and $n^{-1} \sum_{k < n} W_k \to W$, we have
$W \ge 0$ and both `discreteQueueLength` and `discreteLeftQueueLength` have Cesàro mean $r W$ over
`Finset.Icc 1 τ` and `Finset.range (τ + 1)`. -/
theorem theorem_4_1_discrete_little_law {A D : ℕ → ℕ} {r W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k ≤ D k) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    0 ≤ W ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, (discreteQueueLength A D j : ℝ)) / τ)
        atTop (𝓝 (r * W)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), (discreteQueueLength A D j : ℝ)) / τ)
        atTop (𝓝 (r * W)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, (discreteLeftQueueLength A D j : ℝ)) / τ)
        atTop (𝓝 (r * W)) ∧
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), (discreteLeftQueueLength A D j : ℝ)) / τ)
        atTop (𝓝 (r * W)) := by
  have hW_nn : 0 ≤ W := ge_of_tendsto' hW fun n ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg n)
  have hL_rng := tendsto_discreteLeftQueueLength_cesaro_succ hmono hA hAD hr hlam hW
  exact ⟨hW_nn, tendsto_discreteQueueLength_cesaro hmono hA hAD hr hlam hW,
    tendsto_discreteQueueLength_cesaro_range hmono hA hAD hr hlam hW,
    tendsto_sum_Icc_one_div_iff_range_succ.mpr hL_rng, hL_rng⟩

/-- Periodic arrival epochs $(1, 2, 5)$ repeating every 7 slots (`8, 9, 12, ...`). -/
def busyPeriodExampleArrival (k : ℕ) : ℕ :=
  7 * (k / 3) + if k % 3 = 0 then 1 else if k % 3 = 1 then 2 else 5

theorem busyPeriodExampleArrival_def :
    busyPeriodExampleArrival =
      fun k ↦ 7 * (k / 3) + if k % 3 = 0 then 1 else if k % 3 = 1 then 2 else 5 := by rfl

@[simp]
theorem busyPeriodExampleArrival_apply (k : ℕ) :
    busyPeriodExampleArrival k =
      7 * (k / 3) + if k % 3 = 0 then 1 else if k % 3 = 1 then 2 else 5 := by rfl

/-- Periodic departure epochs $(4, 5, 7)$ repeating every 7 slots (`11, 12, 14, ...`). -/
def busyPeriodExampleDeparture (k : ℕ) : ℕ :=
  7 * (k / 3) + if k % 3 = 0 then 4 else if k % 3 = 1 then 5 else 7

theorem busyPeriodExampleDeparture_def :
    busyPeriodExampleDeparture =
      fun k ↦ 7 * (k / 3) + if k % 3 = 0 then 4 else if k % 3 = 1 then 5 else 7 := by rfl

@[simp]
theorem busyPeriodExampleDeparture_apply (k : ℕ) :
    busyPeriodExampleDeparture k =
      7 * (k / 3) + if k % 3 = 0 then 4 else if k % 3 = 1 then 5 else 7 := by rfl

/-- Verification of the 3-customer busy-period example: customers `(1, 4), (2, 5), (5, 7)` have
sojourn times `3, 3, 2` (mean `8 / 3`), arrival rate `3 / 7` on `{1, ..., 7}`, right-closed slot
queue lengths `[0, 1, 2, 2, 1, 1, 1]`, left-closed slot queue lengths `[1, 2, 2, 1, 1, 1, 0]`,
and identical busy-period mean queue length `8 / 7 = (3 / 7) * (8 / 3)`. -/
theorem section_4_busy_period_example :
    let A := busyPeriodExampleArrival
    let D := busyPeriodExampleDeparture
    Monotone A ∧ Tendsto A atTop atTop ∧ (∀ k, A k + 1 ≤ D k) ∧
      (A 0 = 1 ∧ D 0 = 4 ∧ A 1 = 2 ∧ D 1 = 5 ∧ A 2 = 5 ∧ D 2 = 7 ∧ A 3 = 8) ∧
      (discreteSojournTime A D 0 = 3 ∧ discreteSojournTime A D 1 = 3 ∧
        discreteSojournTime A D 2 = 2) ∧
      ([1, 2, 3, 4, 5, 6, 7].map (discreteQueueLength A D) = [0, 1, 2, 2, 1, 1, 1]) ∧
      ([1, 2, 3, 4, 5, 6, 7].map (discreteLeftQueueLength A D) = [1, 2, 2, 1, 1, 1, 0]) ∧
      discreteEventCount A 7 = 3 ∧
      (∑ k ∈ Finset.range 3, (discreteSojournTime A D k : ℝ)) / 3 = 8 / 3 ∧
      (∑ i ∈ Finset.Icc 1 7, (discreteQueueLength A D i : ℝ)) / 7 = 8 / 7 ∧
      (∑ i ∈ Finset.Icc 1 7, (discreteLeftQueueLength A D i : ℝ)) / 7 = 8 / 7 ∧
      (8 / 7 : ℝ) = (3 / 7 : ℝ) * (8 / 3 : ℝ) := by
  intro A D
  have hmono : Monotone A := fun _ _ hij ↦ by
    dsimp [A, busyPeriodExampleArrival]; split_ifs <;> omega
  have hA : Tendsto A atTop atTop := Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨3 * M, fun _ _ ↦ by
      dsimp [A, busyPeriodExampleArrival]; split_ifs <;> omega⟩
  have hAD : ∀ k, A k + 1 ≤ D k := fun _ ↦ by
    dsimp [A, D, busyPeriodExampleArrival, busyPeriodExampleDeparture]; split_ifs <;> omega
  have hA_gt7 : ∀ k, 3 ≤ k → 8 ≤ A k := fun _ _ ↦ by
    dsimp [A, busyPeriodExampleArrival]; split_ifs <;> omega
  have hmem3 : ∀ k, A k ≤ 7 → k ∈ ({0, 1, 2} : Finset ℕ) := fun k hk ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have := hA_gt7 k (by omega); omega
  have hset7 : discreteEventSet A 7 = {0, 1, 2} := by
    ext k; rw [mem_discreteEventSet_iff hA]
    refine ⟨hmem3 k, fun hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · decide
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · decide
      · rw [Finset.mem_singleton.mp hk]; decide
  have hqR : ∀ τ ≤ 7, discreteQueueLength A D τ =
      #{k ∈ ({0, 1, 2} : Finset ℕ) | A k < τ ∧ τ ≤ D k} := fun τ hτ ↦ by
    rw [discreteQueueLength_def]; congr 1; ext k
    rw [mem_discreteQueueSet_iff hA, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmem3 k (by omega), h1, h2⟩, fun h ↦ h.2⟩
  have hqL : ∀ τ ≤ 7, discreteLeftQueueLength A D τ =
      #{k ∈ ({0, 1, 2} : Finset ℕ) | A k ≤ τ ∧ τ < D k} := fun τ hτ ↦ by
    rw [discreteLeftQueueLength_def]; congr 1; ext k
    rw [mem_discreteLeftQueueSet_iff hA, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmem3 k (by omega), h1, h2⟩, fun h ↦ h.2⟩
  have hR_vals : discreteQueueLength A D 1 = 0 ∧ discreteQueueLength A D 2 = 1 ∧
      discreteQueueLength A D 3 = 2 ∧ discreteQueueLength A D 4 = 2 ∧
      discreteQueueLength A D 5 = 1 ∧ discreteQueueLength A D 6 = 1 ∧
      discreteQueueLength A D 7 = 1 := by
    rw [hqR 1 (by decide), hqR 2 (by decide), hqR 3 (by decide), hqR 4 (by decide),
      hqR 5 (by decide), hqR 6 (by decide), hqR 7 (by decide)]
    dsimp [A, D, busyPeriodExampleArrival, busyPeriodExampleDeparture]; decide
  have hL_vals : discreteLeftQueueLength A D 1 = 1 ∧ discreteLeftQueueLength A D 2 = 2 ∧
      discreteLeftQueueLength A D 3 = 2 ∧ discreteLeftQueueLength A D 4 = 1 ∧
      discreteLeftQueueLength A D 5 = 1 ∧ discreteLeftQueueLength A D 6 = 1 ∧
      discreteLeftQueueLength A D 7 = 0 := by
    rw [hqL 1 (by decide), hqL 2 (by decide), hqL 3 (by decide), hqL 4 (by decide),
      hqL 5 (by decide), hqL 6 (by decide), hqL 7 (by decide)]
    dsimp [A, D, busyPeriodExampleArrival, busyPeriodExampleDeparture]; decide
  have hsum7 : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.Icc 1 7, g i =
      g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := fun g ↦ by
    iterate 6 rw [Finset.sum_Icc_succ_top (by decide)]
    simp
  refine ⟨hmono, hA, hAD, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [List.map_cons, List.map_nil, hR_vals]
  · simp only [List.map_cons, List.map_nil, hL_vals]
  · rw [discreteEventCount_def, hset7]; decide
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [discreteSojournTime_def, A, D, busyPeriodExampleArrival, busyPeriodExampleDeparture]
    norm_num
  · rw [hsum7, hR_vals.1, hR_vals.2.1, hR_vals.2.2.1, hR_vals.2.2.2.1, hR_vals.2.2.2.2.1,
      hR_vals.2.2.2.2.2.1, hR_vals.2.2.2.2.2.2]; norm_num
  · rw [hsum7, hL_vals.1, hL_vals.2.1, hL_vals.2.2.1, hL_vals.2.2.2.1, hL_vals.2.2.2.2.1,
      hL_vals.2.2.2.2.2.1, hL_vals.2.2.2.2.2.2]; norm_num

/-- Concrete monotone trajectory (`busyPeriodExampleArrival`, `busyPeriodExampleDeparture`) with
positive service times $A_k + 1 \le D_k$ refuting $L(\tau) = A(\tau) - D(\tau)$ at $\tau = 1$ and
refuting all three finite-horizon equalities when summed over `discreteQueueSet A D τ`
($\{k : A_k < \tau \le D_k\}$) instead of `discreteLeftQueueSet A D τ`
($\{k : A_k \le \tau < D_k\}$) at $\tau = 1$ and $\tau = 4$. -/
theorem erratum_lemma_8_2_finite_horizon_counterexample :
    let A := busyPeriodExampleArrival
    let D := busyPeriodExampleDeparture
    Monotone A ∧ Tendsto A atTop atTop ∧ (∀ k, A k + 1 ≤ D k) ∧
      discreteQueueLength A D 1 ≠ discreteEventCount A 1 - discreteEventCount D 1 ∧
      (∑ j ∈ Finset.Icc 1 1, (discreteQueueLength A D j : ℝ)) ≠
        (∑ k ∈ discreteEventSet A 1, (discreteSojournTime A D k : ℝ)) -
          ∑ k ∈ discreteQueueSet A D 1, ((D k : ℝ) - 1) ∧
      (∑ j ∈ Finset.Icc 1 4, (discreteQueueLength A D j : ℝ)) ≠
        (∑ k ∈ discreteEventSet D 4, (discreteSojournTime A D k : ℝ)) +
          ∑ k ∈ discreteQueueSet A D 4, ((4 : ℝ) - (A k : ℝ)) ∧
      (∑ k ∈ discreteQueueSet A D 1, (discreteSojournTime A D k : ℝ)) ≠
        (∑ k ∈ discreteEventSet A 1, (discreteSojournTime A D k : ℝ)) -
          ∑ k ∈ discreteEventSet D 1, (discreteSojournTime A D k : ℝ) := by
  have hsec := section_4_busy_period_example
  dsimp only at hsec ⊢
  set A := busyPeriodExampleArrival
  set D := busyPeriodExampleDeparture
  obtain ⟨hmono, hA, hAD, _, hW, hR_list, _, _, _, _, _, _⟩ := hsec
  have hD_top : Tendsto D atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [Filter.tendsto_atTop.mp hA M] with k hk
    have hle := hAD k
    omega
  have hR : discreteQueueLength A D 1 = 0 ∧ discreteQueueLength A D 2 = 1 ∧
      discreteQueueLength A D 3 = 2 ∧ discreteQueueLength A D 4 = 2 := by
    simp only [List.map_cons, List.cons.injEq] at hR_list
    exact ⟨hR_list.1, hR_list.2.1, hR_list.2.2.1, hR_list.2.2.2.1⟩
  have hA1 : discreteEventSet A 1 = {0} := by
    ext k; rw [mem_discreteEventSet_iff hA, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by subst hk; decide⟩
    by_contra h0; dsimp [A, busyPeriodExampleArrival] at hk; split_ifs at hk <;> omega
  have hD1 : discreteEventSet D 1 = ∅ := by
    ext k; simp only [mem_discreteEventSet_iff hD_top, Finset.notMem_empty, iff_false]
    dsimp [D, busyPeriodExampleDeparture]; split_ifs <;> omega
  have hQ1 : discreteQueueSet A D 1 = ∅ := by
    ext k; simp only [mem_discreteQueueSet_iff hA, Finset.notMem_empty, iff_false]
    dsimp [A, busyPeriodExampleArrival]; split_ifs <;> omega
  have hD4 : discreteEventSet D 4 = {0} := by
    ext k; rw [mem_discreteEventSet_iff hD_top, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, fun hk ↦ by subst hk; decide⟩
    by_contra h0; dsimp [D, busyPeriodExampleDeparture] at hk; split_ifs at hk <;> omega
  have hQ4 : discreteQueueSet A D 4 = {0, 1} := by
    ext k; rw [mem_discreteQueueSet_iff hA]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk ↦ ?_⟩
    · by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp [A, busyPeriodExampleArrival] at h1; split_ifs at h1 <;> omega
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · decide
      · rw [Finset.mem_singleton.mp hk]; decide
  have hsum4 : ∑ j ∈ Finset.Icc 1 4, (discreteQueueLength A D j : ℝ) = 5 := by
    iterate 3 rw [Finset.sum_Icc_succ_top (by decide)]
    simp [hR.1, hR.2.1, hR.2.2.1, hR.2.2.2]; norm_num
  refine ⟨hmono, hA, hAD, ?_, ?_, ?_, ?_⟩
  · rw [hR.1, discreteEventCount_def, discreteEventCount_def, hA1, hD1]; decide
  · rw [Finset.Icc_self, Finset.sum_singleton, hR.1, hA1, hQ1, Finset.sum_singleton,
      Finset.sum_empty, hW.1]; norm_num
  · rw [hsum4, hD4, hQ4, Finset.sum_singleton, Finset.sum_pair (by decide), hW.1]
    dsimp [A, busyPeriodExampleArrival]; norm_num
  · rw [hQ1, hA1, hD1, Finset.sum_empty, Finset.sum_singleton, hW.1]; norm_num

/-! ### Subsection 4.1: Applying Little's law to queues with scheduling rules -/

private lemma arrivalOffset_bounds (sr : SchedulingRule) :
    -1 / 4 ≤ arrivalOffset sr ∧ arrivalOffset sr ≤ 1 / 12 := by
  rw [arrivalOffset_def]; rcases sr <;> norm_num

private lemma departureOffset_le (sr : SchedulingRule) : departureOffset sr ≤ 1 / 12 := by
  rw [departureOffset_def]; rcases sr <;> norm_num

private lemma subSlotOffset_bounds (m : SubSlotMark) :
    -1 / 2 ≤ subSlotOffset m ∧ subSlotOffset m ≤ 1 / 6 := by
  rw [subSlotOffset_def]; rcases m <;> norm_num

private lemma arrival_le_of_scheduledArrival_le_obsTime (sr : SchedulingRule)
    (ep : ObservationEpoch) {A : ℕ → ℕ} {k τ : ℕ}
    (hle : scheduledArrival sr A k ≤ obsTime sr ep τ) : A k ≤ τ := by
  rw [scheduledArrival_def, obsTime_def] at hle
  have hlt : (A k : ℝ) < (τ : ℝ) + 1 := by
    linarith [(arrivalOffset_bounds sr).1, (subSlotOffset_bounds (epochMark sr ep)).2]
  have hnat : A k < τ + 1 := by exact_mod_cast hlt
  omega

/-- Scheduled-system finite-horizon basic inequality bounding cumulative observed queue length
between completed scheduled sojourn times (`scheduledArrival sr A k +
observedSojournTime sr ep A D k ≤ obsTime sr ep τ`) and arrived scheduled sojourn times
(`scheduledArrival sr A k ≤ obsTime sr ep τ`), both over `Finset.range (τ + 1)` and (when
`1 ≤ A k`) over `Finset.Icc 1 τ`. -/
theorem lemma_scheduled_basic_ineq (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k + 1 ≤ D k) (τ : ℕ) :
    (∑ k ∈ {m ∈ discreteEventSet A τ |
          scheduledArrival sr A m + observedSojournTime sr ep A D m ≤ obsTime sr ep τ},
        observedSojournTime sr ep A D k ≤
      ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j ∧
      ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j ≤
        ∑ k ∈ {m ∈ discreteEventSet A τ | scheduledArrival sr A m ≤ obsTime sr ep τ},
          observedSojournTime sr ep A D k) ∧
    ((∀ k, 1 ≤ A k) →
      ∑ k ∈ {m ∈ discreteEventSet A τ |
            scheduledArrival sr A m + observedSojournTime sr ep A D m ≤ obsTime sr ep τ},
          observedSojournTime sr ep A D k ≤
        ∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j ∧
      ∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j ≤
        ∑ k ∈ {m ∈ discreteEventSet A τ | scheduledArrival sr A m ≤ obsTime sr ep τ},
          observedSojournTime sr ep A D k) := by
  let f : ℕ → ℕ → ℝ := fun k j ↦ ({j : ℕ | scheduledArrival sr A k < obsTime sr ep j ∧
    obsTime sr ep j ≤ scheduledDeparture sr D k}).indicator 1 j
  have hf_nn : ∀ k j, 0 ≤ f k j := fun k j ↦ by
    dsimp [f]
    by_cases h : scheduledArrival sr A k < obsTime sr ep j ∧
        obsTime sr ep j ≤ scheduledDeparture sr D k
    · rw [Set.indicator_of_mem h]; exact zero_le_one
    · rw [Set.indicator_of_notMem h]
  have hobs_sum : ∀ j ∈ Finset.range (τ + 1),
      observedQueueLength sr ep A D j = ∑ k ∈ discreteEventSet A τ, f k j := fun j hj ↦ by
    rw [observedQueueLength_def]
    refine tsum_eq_sum fun k hk ↦ Set.indicator_of_notMem (fun h ↦ hk ?_) 1
    rw [Set.mem_ofPred_eq] at h
    have hj_le : (j : ℝ) ≤ (τ : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (mem_discreteEventSet_iff hA).mpr (arrival_le_of_scheduledArrival_le_obsTime sr ep
      (by rw [obsTime_def] at h ⊢; linarith [h.1]))
  have hcomm : ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j =
      ∑ k ∈ discreteEventSet A τ, ∑ j ∈ Finset.range (τ + 1), f k j := by
    rw [Finset.sum_congr rfl hobs_sum, Finset.sum_comm]
  have hupper : ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j ≤
      ∑ k ∈ {m ∈ discreteEventSet A τ | scheduledArrival sr A m ≤ obsTime sr ep τ},
        observedSojournTime sr ep A D k := by
    rw [hcomm, Finset.sum_filter]; refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with ha
    · have hsupp : ∀ j ∉ Finset.range (D k + 2), f k j = 0 := fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj; refine Set.indicator_of_notMem (fun h ↦ ?_) 1
        rw [Set.mem_ofPred_eq, scheduledDeparture_def, obsTime_def] at h
        have hle : (D k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj
        linarith [h.2, departureOffset_le sr, (subSlotOffset_bounds (epochMark sr ep)).1]
      rw [observedSojournTime_def]
      exact (summable_of_ne_finset_zero hsupp).sum_le_tsum _ fun j _ ↦ hf_nn k j
    · refine le_of_eq (Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun h ↦ ha ?_) 1)
      rw [Set.mem_ofPred_eq, obsTime_def] at h
      have hj_le : (j : ℝ) ≤ (τ : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [obsTime_def]; linarith [h.1]
  have hlower : ∑ k ∈ {m ∈ discreteEventSet A τ |
        scheduledArrival sr A m + observedSojournTime sr ep A D m ≤ obsTime sr ep τ},
      observedSojournTime sr ep A D k ≤
        ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j := by
    rw [hcomm, Finset.sum_filter]; refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hcomp
    · have hk := hAD k; have hk_le : A k ≤ D k := (Nat.le_succ (A k)).trans hk
      have hsupp_tau : ∀ j ∉ Finset.range (τ + 1), f k j = 0 := fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj; refine Set.indicator_of_notMem (fun hmem ↦ ?_) 1
        rw [Set.mem_ofPred_eq] at hmem
        have hw := (scheduled_iff_windowPred sr ep hk j).mp hmem
        rw [scheduledArrival_def, obsTime_def, observedSojournTime_eval sr ep hk,
          natCast_discreteSojournTime_eq_sub hk_le, classifyRegime_def, epochMark_def,
          arrivalOffset_def] at hcomp
        rw [windowPred_def] at hw
        have hj_cast : (τ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
        rcases sr <;> rcases ep <;> (
          simp only [windowMode_def, subSlotOffset_def] at hw hcomp
          have hd_cast : (j : ℝ) ≤ (D k : ℝ) := by exact_mod_cast (by omega : j ≤ D k)
          try have hd1_cast : (j : ℝ) + 1 ≤ (D k : ℝ) :=
            by exact_mod_cast (by omega : j + 1 ≤ D k)
          try have hd2_cast : (j : ℝ) + 2 ≤ (D k : ℝ) :=
            by exact_mod_cast (by omega : j + 2 ≤ D k)
          linarith)
      rw [observedSojournTime_def, tsum_eq_sum hsupp_tau]
    · exact Finset.sum_nonneg fun j _ ↦ hf_nn k j
  refine ⟨⟨hlower, hupper⟩, fun hA1 ↦ ?_⟩
  have hz0 : observedQueueLength sr ep A D 0 = 0 := by
    have hall0 : ∀ k, f k 0 = 0 := fun k ↦ Set.indicator_of_notMem (fun h ↦ by
      rw [Set.mem_ofPred_eq, scheduledArrival_def, obsTime_def, Nat.cast_zero, zero_add] at h
      have hk1 : (1 : ℝ) ≤ (A k : ℝ) := Nat.one_le_cast.mpr (hA1 k)
      linarith [h.1, (arrivalOffset_bounds sr).1, (subSlotOffset_bounds (epochMark sr ep)).2]) 1
    change ∑' k : ℕ, f k 0 = 0; simp [hall0]
  rw [show ∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j =
      ∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j by
    rw [sum_range_succ_eq_zero_add_sum_Icc, hz0, zero_add]]
  exact ⟨hlower, hupper⟩

/-- Scheduled customer-rate limits: when `N_A(τ) / τ → r ≥ 0` and `n⁻¹ ∑_{k < n} W^o_k → Wo`,
we have `W^o_k / k → 0` and `(k : ℝ) / scheduledArrival sr A k → r`. -/
theorem tendsto_scheduled_rates_of_cesaro (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} {r Wo : ℝ} (hmono : Monotone A) (hA : Tendsto A atTop atTop) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hWo : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
      atTop (𝓝 Wo)) :
    Tendsto (fun k : ℕ ↦ observedSojournTime sr ep A D k / k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) / scheduledArrival sr A k) atTop (𝓝 r) := by
  refine ⟨(tendsto_div_zero_of_cesaro hWo).2, ?_⟩
  have hshift_one : Tendsto (fun k : ℕ ↦ (A k : ℝ) / scheduledArrival sr A k) atTop (𝓝 1) := by
    have hoff : Tendsto (fun k : ℕ ↦ arrivalOffset sr / (A k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hA)
    have hinv := (show Tendsto (fun k : ℕ ↦ (1 : ℝ) + arrivalOffset sr / (A k : ℝ)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add hoff).inv₀ one_ne_zero
    rw [inv_one] at hinv; refine hinv.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
    have hAk : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAp : scheduledArrival sr A k ≠ 0 := by
      rw [scheduledArrival_def]; have : (1 : ℝ) ≤ (A k : ℝ) := Nat.one_le_cast.mpr hk
      linarith [(arrivalOffset_bounds sr).1]
    rw [scheduledArrival_def] at hAp ⊢; field_simp [hAk, hAp]
  have hk_div_A : Tendsto (fun k : ℕ ↦ (k : ℝ) / (A k : ℝ)) atTop (𝓝 r) := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine (tendsto_inv_atTop_zero.comp
        ((tendsto_discreteEventCount_div_zero_iff_div hmono hA).mp hlam)).congr' ?_
      filter_upwards [Filter.tendsto_atTop.mp hA 1] with k _; rw [Function.comp_apply, inv_div]
    · have hinv := ((tendsto_discreteEventCount_div_iff_div hmono hA hr_pos).mp hlam).inv₀
        (inv_ne_zero hr_pos.ne')
      rw [inv_inv] at hinv; exact hinv.congr fun k ↦ inv_div (A k : ℝ) (k : ℝ)
  have hmul := hk_div_A.mul hshift_one; rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [Filter.tendsto_atTop.mp hA 1] with k hk
  have hAk : (A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hAk]

/-- Universal observed Little's law and three-regime specialization for discrete-time queues with
scheduling rules:
1. Whenever observed mean sojourn time `Wo` exists, both the `Finset.range (τ + 1)` and
   `Finset.Icc 1 τ` Cesàro averages of `observedQueueLength sr ep A D` converge to `r * Wo`.
2. Whenever actual mean sojourn time `W` exists, coherent systems satisfy `L^o = r * W`,
   sub-coherent systems satisfy `L^o = r * (W - 1) = r * W - r`, and super-coherent systems
   satisfy `L^o = r * (W + 1) = r * W + r`. -/
theorem theorem_4_2_scheduled_little_law (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} {r : ℝ} (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r)) :
    (∀ {Wo : ℝ},
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
        atTop (𝓝 Wo) →
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
          atTop (𝓝 (r * Wo)) ∧
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j) / τ)
          atTop (𝓝 (r * Wo))) ∧
    (∀ {W : ℝ},
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
        atTop (𝓝 W) →
      (IsCoherentQueue sr ep A D →
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * W)) ∧
          Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * W))) ∧
      (IsSubCoherentQueue sr ep A D →
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * (W - 1))) ∧
          Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * (W - 1))) ∧ r * (W - 1) = r * W - r) ∧
      (IsSuperCoherentQueue sr ep A D →
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * (W + 1))) ∧
          Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j) / τ)
            atTop (𝓝 (r * (W + 1))) ∧ r * (W + 1) = r * W + r)) := by
  have huniv : ∀ {Wo : ℝ},
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
        atTop (𝓝 Wo) →
      Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
          atTop (𝓝 (r * Wo)) ∧
        Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, observedQueueLength sr ep A D j) / τ)
          atTop (𝓝 (r * Wo)) := fun {Wo} hWo ↦ by
    have hAD_le : ∀ k, A k ≤ D k := fun k ↦ (Nat.le_succ (A k)).trans (hAD k)
    have hAD_sub : ∀ k, A k ≤ D k - 1 := fun k ↦ by have := hAD k; omega
    have hAD_add : ∀ k, A k ≤ D k + 1 := fun k ↦ (hAD_le k).trans (Nat.le_succ (D k))
    have hW_sub : ∀ k, (discreteSojournTime A (fun m ↦ D m - 1) k : ℝ) =
        (discreteSojournTime A D k : ℝ) - 1 := fun k ↦ by
      have hk := hAD k; rw [discreteSojournTime_def, discreteSojournTime_def]
      have hcast : ((D k - 1 - A k : ℕ) : ℝ) + 1 = ((D k - A k : ℕ) : ℝ) := by
        exact_mod_cast (show D k - 1 - A k + 1 = D k - A k by omega)
      linarith
    have hW_add : ∀ k, (discreteSojournTime A (fun m ↦ D m + 1) k : ℝ) =
        (discreteSojournTime A D k : ℝ) + 1 := fun k ↦ by
      have hk := hAD k; rw [discreteSojournTime_def, discreteSojournTime_def]
      rw [show D k + 1 - A k = D k - A k + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hcongr (g : ℕ → ℝ) (hg : ∀ k, observedSojournTime sr ep A D k = g k) :
        Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, g k) / n) atTop (𝓝 Wo) :=
      hWo.congr fun n ↦ by congr 1; exact Finset.sum_congr rfl fun k _ ↦ hg k
    have hrng : Tendsto
        (fun τ : ℕ ↦ (∑ j ∈ Finset.range (τ + 1), observedQueueLength sr ep A D j) / τ)
        atTop (𝓝 (r * Wo)) := by
      simp_rw [observedQueueLength_eq_canonical sr ep hA hAD]
      rcases hmode : windowMode sr ep with _ | _ | _ | _ | _
      · exact tendsto_discreteQueueLength_cesaro_range hmono hA hAD_le hr hlam
          (hcongr _ fun k ↦ by rw [observedSojournTime_eval sr ep (hAD k), classifyRegime_def,
            hmode])
      · exact tendsto_discreteLeftQueueLength_cesaro_succ hmono hA hAD_le hr hlam
          (hcongr _ fun k ↦ by rw [observedSojournTime_eval sr ep (hAD k), classifyRegime_def,
            hmode])
      · exact tendsto_discreteQueueLength_cesaro_range hmono hA hAD_sub hr hlam
          (hcongr _ fun k ↦ by
            rw [observedSojournTime_eval sr ep (hAD k), classifyRegime_def, hmode, hW_sub k])
      · exact tendsto_discreteLeftQueueLength_cesaro_succ hmono hA hAD_sub hr hlam
          (hcongr _ fun k ↦ by
            rw [observedSojournTime_eval sr ep (hAD k), classifyRegime_def, hmode, hW_sub k])
      · exact tendsto_discreteLeftQueueLength_cesaro_succ hmono hA hAD_add hr hlam
          (hcongr _ fun k ↦ by
            rw [observedSojournTime_eval sr ep (hAD k), classifyRegime_def, hmode, hW_add k])
    exact ⟨hrng, tendsto_sum_Icc_one_div_iff_range_succ.mpr hrng⟩
  refine ⟨huniv, fun {W} hW ↦ ⟨fun hcoh ↦ ?_, fun hsub ↦ ?_, fun hsup ↦ ?_⟩⟩
  · exact huniv (hW.congr fun n ↦ by congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hcoh k).symm)
  · have hshift := (lemma_3_2_observed_sojourn_shift hAD).1 hsub
    have hWo : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
        atTop (𝓝 (W - 1)) := (hW.sub tendsto_const_nhds).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp_rw [hshift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, sub_div, div_self hn0])
    exact ⟨(huniv hWo).1, (huniv hWo).2, by ring⟩
  · have hshift := (lemma_3_2_observed_sojourn_shift hAD).2 hsup
    have hWo : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
        atTop (𝓝 (W + 1)) := (hW.add tendsto_const_nhds).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp_rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, add_div, div_self hn0])
    exact ⟨(huniv hWo).1, (huniv hWo).2, by ring⟩

/-- Rigorous derivation of the Dattatreya–Singh early-arrival (`eas`) epoch relationships:
at every finite horizon `τ`, cumulative queue lengths at `.outsideObserver` and `.randomObserver`
differ by `discreteEventCount D τ`, and whenever the actual mean waiting time `W` exists with
arrival rate `r ≥ 0`, `L^o(.outsideObserver) - L^o(.randomObserver) = r` and (for `r > 0`)
`W = (r * W) / r = (r * (W - 1)) / r + 1`. -/
theorem eas_outside_sub_random_eq_rate {A D : ℕ → ℕ} {r W : ℝ} (hmono : Monotone A)
    (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k + 1 ≤ D k) (hr : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hW : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (discreteSojournTime A D k : ℝ)) / n)
      atTop (𝓝 W)) :
    (∀ τ : ℕ,
      (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .outsideObserver A D j) -
          (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .randomObserver A D j) =
        (discreteEventCount D τ : ℝ)) ∧
    Tendsto (fun τ : ℕ ↦
        (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .outsideObserver A D j) / τ)
      atTop (𝓝 (r * W)) ∧
    Tendsto (fun τ : ℕ ↦
        (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .randomObserver A D j) / τ)
      atTop (𝓝 (r * (W - 1))) ∧
    Tendsto (fun τ : ℕ ↦
        ((∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .outsideObserver A D j) / τ -
          (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .randomObserver A D j) / τ))
      atTop (𝓝 r) ∧
    (0 < r → W = (r * W) / r ∧ W = (r * (W - 1)) / r + 1) := by
  have hD := tendsto_departure_atTop hA fun k ↦ (Nat.le_succ (A k)).trans (hAD k)
  have hfin : ∀ τ : ℕ,
      (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .outsideObserver A D j) -
          (∑ j ∈ Finset.range (τ + 1), observedQueueLength .eas .randomObserver A D j) =
        (discreteEventCount D τ : ℝ) := fun τ ↦ by
    induction τ with
    | zero =>
      rw [Finset.sum_range_one, Finset.sum_range_one,
        observedQueueLength_eq_canonical .eas .outsideObserver hA hAD 0,
        observedQueueLength_eq_canonical .eas .randomObserver hA hAD 0]
      simp only [windowMode_def]
      rw [discreteQueueLength_zero, discreteQueueLength_zero, sub_self]
      have hd0 : discreteEventSet D 0 = ∅ := by
        ext k; rw [mem_discreteEventSet_iff hD]; simp only [Finset.notMem_empty, iff_false]
        have := hAD k; omega
      rw [discreteEventCount_def, hd0]; simp
    | succ m ih =>
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
        show (∑ x ∈ Finset.range (m + 1), observedQueueLength .eas .outsideObserver A D x +
            observedQueueLength .eas .outsideObserver A D (m + 1)) -
          (∑ x ∈ Finset.range (m + 1), observedQueueLength .eas .randomObserver A D x +
            observedQueueLength .eas .randomObserver A D (m + 1)) =
          ((∑ x ∈ Finset.range (m + 1), observedQueueLength .eas .outsideObserver A D x) -
            (∑ x ∈ Finset.range (m + 1), observedQueueLength .eas .randomObserver A D x)) +
          (observedQueueLength .eas .outsideObserver A D (m + 1) -
            observedQueueLength .eas .randomObserver A D (m + 1)) by ring, ih,
        observedQueueLength_eq_canonical .eas .outsideObserver hA hAD (m + 1),
        observedQueueLength_eq_canonical .eas .randomObserver hA hAD (m + 1)]
      simp only [windowMode_def]
      have hsub_set : discreteQueueSet A (fun k ↦ D k - 1) (m + 1) ⊆
          discreteQueueSet A D (m + 1) := fun k hk ↦ by
        obtain ⟨h1, h2⟩ := (mem_discreteQueueSet_iff hA).mp hk
        exact (mem_discreteQueueSet_iff hA).mpr ⟨h1, by omega⟩
      have hsdiff : discreteQueueSet A D (m + 1) \ discreteQueueSet A (fun k ↦ D k - 1) (m + 1) =
          discreteEventSet D (m + 1) \ discreteEventSet D m := by
        ext k; simp only [Finset.mem_sdiff, mem_discreteQueueSet_iff hA,
          mem_discreteEventSet_iff hD]; have := hAD k; omega
      have hc1 := Finset.card_sdiff_add_card_eq_card hsub_set
      have hc2 := Finset.card_sdiff_add_card_eq_card
        (monotone_discreteEventSet D (Nat.le_add_right m 1))
      rw [hsdiff] at hc1; rw [discreteQueueLength_def, discreteQueueLength_def,
        discreteEventCount_def, discreteEventCount_def,
        ← Nat.cast_sub (Finset.card_le_card hsub_set), ← Nat.cast_add]
      exact_mod_cast (show #(discreteEventSet D m) +
          (#(discreteQueueSet A D (m + 1)) - #(discreteQueueSet A (fun k ↦ D k - 1) (m + 1))) =
          #(discreteEventSet D (m + 1)) by omega)
  have hcoh : IsCoherentQueue .eas .outsideObserver A D :=
    (isCoherentQueue_iff_classifyRegime hAD).1.mpr rfl
  have hsub : IsSubCoherentQueue .eas .randomObserver A D :=
    (isCoherentQueue_iff_classifyRegime hAD).2.1.mpr rfl
  have hL_out := ((theorem_4_2_scheduled_little_law .eas .outsideObserver hmono hA hAD hr hlam).2
    hW).1 hcoh |>.1
  have hL_rnd := ((theorem_4_2_scheduled_little_law .eas .randomObserver hmono hA hAD hr hlam).2
    hW).2.1 hsub |>.1
  have hdiff := hL_out.sub hL_rnd; rw [show r * W - r * (W - 1) = r by ring] at hdiff
  exact ⟨hfin, hL_out, hL_rnd, hdiff, fun hr_pos ↦ by
    have hr_ne := hr_pos.ne'; exact ⟨by field_simp [hr_ne], by field_simp [hr_ne]; ring⟩⟩

end Papers.arxiv_2509_01696
