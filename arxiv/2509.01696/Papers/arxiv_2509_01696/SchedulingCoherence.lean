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
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scheduling Rules, Observation Epochs, and Classification of Discrete-Time Queues

This module formalizes Sections 2 and 3 of Muhammad El-Taha, *Classification of Discrete-Time
Queues* (`arXiv:2509.01696v1`, `Classification-DTQ-Aug25.TEX`), under standard Lean axioms:

1. **Scheduling rules and observation epochs (Sections 2.1–2.3)**: the five scheduling rules
   (`EAS`, `LAS-IA`, `LAS-DA`, `LA-AF`, `LA-DF`), the six observation epochs (random observer,
   outside observer, potential pre-arrival, potential post-arrival, potential pre-departure, and
   potential post-departure), Table 1, the real sub-slot timeline
   embedding, and invariance under arbitrary event offsets within each sub-slot open interval.
2. **Motivation and waiting-time examples (Sections 2.4–2.5)**: the positive-integer geometric
   service law $\mathrm{Geom}(\beta)$ on $\{1, 2, \dots\}$, the `B/Geom/1` apparent Little's law
   discrepancy at slot edges (`EAS`) and slot centers (`LAS-IA`), Examples 1–3 of Subsection 2.5,
   and Table 2.
3. **Coherent, sub-coherent, and super-coherent classification (Section 3.1)**: Definitions 1 and
   2, Remarks (i)–(iii), Lemma 3.1 on
   waiting-time cumulative distribution function invariance, Lemma 3.2 proving
   $W^o_k = W_k \mp 1$ on sub-coherent and super-coherent regimes, the complete 30-entry
   classification of Table 3 (`\label{table-coh}`: 17 coherent, 8 sub-coherent, 5 super-coherent),
   and Corollary 3.3 on actual pre/post event epochs and pre-arrival customer-average laws.
4. **Service times and stationary queue-length distribution (Section 3.2)**: Lemma 3.4 on equality
   of actual and observed service times ($W = W_q + ES$) and Theorem 3.5 proving
   invariance of the stationary queue-length distribution $\pi'(n) = \pi(n)$ across all coherent
   systems both unconditionally on sample paths and via regenerative busy-cycle ratios
   $C'(n) / C' = C(n) / C$.

## Main declarations

- `Papers.arxiv_2509_01696.SchedulingRule`, `ObservationEpoch`, `SubSlotMark`, `CoherenceClass`,
  `WindowMode`: canonical enumerations of scheduling rules, observation epochs, sub-slot marks, and
  coherence classes.
- `Papers.arxiv_2509_01696.epochMark`, `obsTime`, `scheduledArrival`, `scheduledDeparture`,
  `scheduledServiceStart`, `observedSojournTime`, `observedQueueLength`, `observedServiceTime`.
- `Papers.arxiv_2509_01696.classifyRegime`, `card_coherent_regimes`, `IsCoherentQueue`,
  `IsSubCoherentQueue`, `IsSuperCoherentQueue`, `lemma_3_1_wt_cdf_invariant`,
  `lemma_3_2_observed_sojourn_shift`, `corollary_3_3_actual_event_epochs`.
- `Papers.arxiv_2509_01696.observedServiceTime_eq_of_coherent`,
  `tendsto_observedStateTime_div_iff_of_coherent`, `coherent_stationary_dist_eq_cycle_ratio`.

## Source correspondence

All references below point to `Classification-DTQ-Aug25.TEX`
(`arXiv:2509.01696v1`):

- Section 2.2: `SchedulingRule`, `arrivalOffset`, `departureOffset`,
  `scheduledArrival`, `scheduledDeparture`, `subslot_event_ordering`,
  `scheduled_iff_of_subslot_bounds`.
- Section 2.3 & Table 1: `ObservationEpoch`, `SubSlotMark`, `epochMark`,
  `obsTime`, `table_epoch_values`.
- Section 2.4: `posGeomPMF`, `tsum_posGeomPMF_mean`, `tsum_posGeomPMF_sq`,
  `bGeom1_motivation_discrepancy`.
- Section 2.5 & Table 2:
  `example1_unit_service_slot_edges`, `example2_infinite_server_waiting_time`,
  `example3_two_arrival_busy_period`, `table_count_actual_waiting_times`.
- Section 3.1, Definition 1, Remarks (i)–(iii), Lemma 3.1, Definition 2, Lemma 3.2, Table 3, and
  Corollary 3.3: `IsCoherentQueue`, `IsIncoherentQueue`,
  `IsSubCoherentQueue`, `IsSuperCoherentQueue`, `remark_3_1_randomObserver_finite_window`,
  `classifyRegime`, `table_coh_classification`, `card_coherent_regimes`,
  `lemma_3_1_wt_cdf_invariant`, `cdf_observedSojournTime_eq_of_same_class`,
  `lemma_3_2_observed_sojourn_shift`, `corollary_3_3_actual_event_epochs`,
  `cdf_preArrival_observedQueueLength_eq_of_coherent`.
- Section 3.2, Lemma 3.4 & Theorem 3.5:
  `observedServiceTime_eq_of_coherent`, `mean_sojourn_eq_queue_add_service_of_coherent`,
  `tendsto_observedStateTime_div_iff_of_coherent`, `coherent_cycle_state_visits_eq`,
  `coherent_stationary_dist_eq_cycle_ratio`.

## Formalization Notes

None in Sections 2 and 3 (positive service times $S_k \ge 1$, i.e., $A_k + 1 \le D_k$, is an
explicit standing assumption stated in Section 2.5, line 315).
-/

@[expose] public section

namespace Papers.arxiv_2509_01696

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Section 2.1–2.3: Scheduling rules, sub-slot marks, and observation epochs -/

/-- The five discrete-time scheduling rules: early arrival (`eas`), late arrival with immediate
access (`lasIA`), late arrival with delayed access (`lasDA`), late arrivals arrivals-first
(`laAF`), and late arrivals departures-first (`laDF`). -/
inductive SchedulingRule : Type
  | eas
  | lasIA
  | lasDA
  | laAF
  | laDF
  deriving DecidableEq, Repr

/-- Explicit `Fintype` structure on the five scheduling rules. -/
instance instFintypeSchedulingRule : Fintype SchedulingRule where
  elems := {.eas, .lasIA, .lasDA, .laAF, .laDF}
  complete := by rintro (_ | _ | _ | _ | _) <;> decide

/-- The six observation epochs: random observer (slot edges), outside observer (slot centers), and
potential pre-arrival, post-arrival, pre-departure, and post-departure epochs. -/
inductive ObservationEpoch : Type
  | randomObserver
  | outsideObserver
  | potPreArrival
  | potPostArrival
  | potPreDeparture
  | potPostDeparture
  deriving DecidableEq, Repr

/-- Explicit `Fintype` structure on the six observation epochs. -/
instance instFintypeObservationEpoch : Fintype ObservationEpoch where
  elems := {.randomObserver, .outsideObserver, .potPreArrival, .potPostArrival,
    .potPreDeparture, .potPostDeparture}
  complete := by rintro (_ | _ | _ | _ | _ | _) <;> decide

/-- Symbolic sub-slot observation marks around integer slot boundary $\tau$: $\tau - 0.5$
(`minusHalf`), $\tau^{--}$ (`doubleMinus`), $\tau^-$ (`minus`), $\tau$ (`exact`), and $\tau^+$
(`plus`). -/
inductive SubSlotMark : Type
  | minusHalf
  | doubleMinus
  | minus
  | exact
  | plus
  deriving DecidableEq, Repr

/-- Symbolic observation mark $u(\tau)$ for each scheduling rule and observation epoch. -/
def epochMark : SchedulingRule → ObservationEpoch → SubSlotMark
  | _, .randomObserver => .exact
  | _, .outsideObserver => .minusHalf
  | .eas, .potPreArrival => .exact
  | .eas, .potPostArrival => .plus
  | .eas, .potPreDeparture => .minus
  | .eas, .potPostDeparture => .exact
  | .lasIA, .potPreArrival => .minus
  | .lasIA, .potPostArrival => .exact
  | .lasIA, .potPreDeparture => .exact
  | .lasIA, .potPostDeparture => .plus
  | .lasDA, .potPreArrival => .minus
  | .lasDA, .potPostArrival => .exact
  | .lasDA, .potPreDeparture => .exact
  | .lasDA, .potPostDeparture => .plus
  | .laAF, .potPreArrival => .doubleMinus
  | .laAF, .potPostArrival => .minus
  | .laAF, .potPreDeparture => .minus
  | .laAF, .potPostDeparture => .exact
  | .laDF, .potPreArrival => .minus
  | .laDF, .potPostArrival => .exact
  | .laDF, .potPreDeparture => .doubleMinus
  | .laDF, .potPostDeparture => .minus

lemma epochMark_def (sr : SchedulingRule) (ep : ObservationEpoch) :
    epochMark sr ep = match sr, ep with
      | _, .randomObserver => .exact | _, .outsideObserver => .minusHalf
      | .eas, .potPreArrival => .exact | .eas, .potPostArrival => .plus
      | .eas, .potPreDeparture => .minus | .eas, .potPostDeparture => .exact
      | .lasIA, .potPreArrival => .minus | .lasIA, .potPostArrival => .exact
      | .lasIA, .potPreDeparture => .exact | .lasIA, .potPostDeparture => .plus
      | .lasDA, .potPreArrival => .minus | .lasDA, .potPostArrival => .exact
      | .lasDA, .potPreDeparture => .exact | .lasDA, .potPostDeparture => .plus
      | .laAF, .potPreArrival => .doubleMinus | .laAF, .potPostArrival => .minus
      | .laAF, .potPreDeparture => .minus | .laAF, .potPostDeparture => .exact
      | .laDF, .potPreArrival => .minus | .laDF, .potPostArrival => .exact
      | .laDF, .potPreDeparture => .doubleMinus | .laDF, .potPostDeparture => .minus := by
  rcases sr <;> rcases ep <;> rfl

/-- Real sub-slot offset preserving $\tau - 0.5 < \tau^{--} < \tau^- < \tau < \tau^+ < (\tau + 1) -
0.5$. -/
noncomputable def subSlotOffset : SubSlotMark → ℝ
  | .minusHalf => -1 / 2
  | .doubleMinus => -1 / 3
  | .minus => -1 / 6
  | .exact => 0
  | .plus => 1 / 6

lemma subSlotOffset_def (m : SubSlotMark) :
    subSlotOffset m = match m with
      | .minusHalf => -1 / 2 | .doubleMinus => -1 / 3 | .minus => -1 / 6
      | .exact => 0 | .plus => 1 / 6 := by rcases m <;> rfl

/-- Real observation instant $u(\tau)$ at slot index $\tau \in \mathbb{N}$ under `(sr, ep)`. -/
noncomputable def obsTime (sr : SchedulingRule) (ep : ObservationEpoch) (τ : ℕ) : ℝ :=
  (τ : ℝ) + subSlotOffset (epochMark sr ep)

lemma obsTime_def (sr : SchedulingRule) (ep : ObservationEpoch) (τ : ℕ) :
    obsTime sr ep τ = (τ : ℝ) + subSlotOffset (epochMark sr ep) := rfl

/-- Bounded displacement $\lvert u(\tau) - \tau \rvert < 1$ between any observation instant and its
integer slot edge. -/
theorem abs_obsTime_sub_natCast_lt_one (sr : SchedulingRule) (ep : ObservationEpoch) (τ : ℕ) :
    |obsTime sr ep τ - (τ : ℝ)| < 1 := by
  rw [obsTime_def, add_sub_cancel_left]
  rcases sr <;> rcases ep <;> dsimp [epochMark, subSlotOffset] <;> norm_num

/-- Scheduled arrival sub-slot offset placing $A'_k$ strictly inside its open arrival sub-interval:
$(\tau, \tau^+)$ for `eas`, $(\tau^-, \tau)$ for `lasIA`/`lasDA`/`laDF`, and $(\tau^{--}, \tau^-)$
for `laAF`. -/
noncomputable def arrivalOffset : SchedulingRule → ℝ
  | .eas => 1 / 12
  | .lasIA | .lasDA | .laDF => -1 / 12
  | .laAF => -1 / 4

lemma arrivalOffset_def (sr : SchedulingRule) :
    arrivalOffset sr = match sr with
      | .eas => 1 / 12 | .lasIA | .lasDA | .laDF => -1 / 12 | .laAF => -1 / 4 := by
  rcases sr <;> rfl

/-- Scheduled departure sub-slot offset placing $D'_k$ strictly inside its open departure
sub-interval: $(\tau^-, \tau)$ for `eas`/`laAF`, $(\tau^{--}, \tau^-)$ for `laDF`, $(\tau, \tau^+)$
for `lasDA`, and $((D_k - 1), (D_k - 1)^+)$ for `lasIA`. -/
noncomputable def departureOffset : SchedulingRule → ℝ
  | .eas | .laAF => -1 / 12
  | .laDF => -1 / 4
  | .lasDA => 1 / 12
  | .lasIA => -11 / 12

lemma departureOffset_def (sr : SchedulingRule) :
    departureOffset sr = match sr with
      | .eas | .laAF => -1 / 12 | .laDF => -1 / 4 | .lasDA => 1 / 12 | .lasIA => -11 / 12 := by
  rcases sr <;> rfl

/-- Scheduled arrival instant $A'_k$ of customer $k$ under scheduling rule `sr`. -/
noncomputable def scheduledArrival (sr : SchedulingRule) (A : ℕ → ℕ) (k : ℕ) : ℝ :=
  (A k : ℝ) + arrivalOffset sr

lemma scheduledArrival_def (sr : SchedulingRule) (A : ℕ → ℕ) (k : ℕ) :
    scheduledArrival sr A k = (A k : ℝ) + arrivalOffset sr := rfl

/-- Scheduled departure instant $D'_k$ of customer $k$ under scheduling rule `sr`. -/
noncomputable def scheduledDeparture (sr : SchedulingRule) (D : ℕ → ℕ) (k : ℕ) : ℝ :=
  (D k : ℝ) + departureOffset sr

lemma scheduledDeparture_def (sr : SchedulingRule) (D : ℕ → ℕ) (k : ℕ) :
    scheduledDeparture sr D k = (D k : ℝ) + departureOffset sr := rfl

/-- Scheduled start-of-service instant $A''_k = (A_k + W^q_k)'$ of customer $k$ in a
non-preemptive queue. -/
noncomputable def scheduledServiceStart (sr : SchedulingRule) (A Wq : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((A k + Wq k : ℕ) : ℝ) + arrivalOffset sr

lemma scheduledServiceStart_def (sr : SchedulingRule) (A Wq : ℕ → ℕ) (k : ℕ) :
    scheduledServiceStart sr A Wq k = ((A k + Wq k : ℕ) : ℝ) + arrivalOffset sr := rfl

@[simp] lemma scheduledServiceStart_zero_wait (sr : SchedulingRule) (A : ℕ → ℕ) (k : ℕ) :
    scheduledServiceStart sr A (fun _ ↦ 0) k = scheduledArrival sr A k := by
  simp [scheduledServiceStart_def, scheduledArrival_def]

/-- Sub-slot event orderings at integer slot boundary $\tau$:
- `EAS`: $\tau^- < D_\tau < \tau < A_\tau < \tau^+$,
- `LAS-DA`: $\tau^- < A_\tau < \tau < D_\tau < \tau^+$,
- `LA-AF`: $\tau^{--} < A_\tau < \tau^- < D_\tau < \tau$,
- `LA-DF`: $\tau^{--} < D_\tau < \tau^- < A_\tau < \tau$,
- `LAS-IA`: $\tau^- < A_\tau < \tau$ and $\tau < D_{\tau + 1} < \tau^+$. -/
theorem subslot_event_ordering (τ : ℕ) :
    ((τ : ℝ) + subSlotOffset .minus < (τ : ℝ) + departureOffset .eas ∧
      (τ : ℝ) + departureOffset .eas < (τ : ℝ) ∧
      (τ : ℝ) < (τ : ℝ) + arrivalOffset .eas ∧
      (τ : ℝ) + arrivalOffset .eas < (τ : ℝ) + subSlotOffset .plus) ∧
    ((τ : ℝ) + subSlotOffset .minus < (τ : ℝ) + arrivalOffset .lasDA ∧
      (τ : ℝ) + arrivalOffset .lasDA < (τ : ℝ) ∧
      (τ : ℝ) < (τ : ℝ) + departureOffset .lasDA ∧
      (τ : ℝ) + departureOffset .lasDA < (τ : ℝ) + subSlotOffset .plus) ∧
    ((τ : ℝ) + subSlotOffset .doubleMinus < (τ : ℝ) + arrivalOffset .laAF ∧
      (τ : ℝ) + arrivalOffset .laAF < (τ : ℝ) + subSlotOffset .minus ∧
      (τ : ℝ) + subSlotOffset .minus < (τ : ℝ) + departureOffset .laAF ∧
      (τ : ℝ) + departureOffset .laAF < (τ : ℝ)) ∧
    ((τ : ℝ) + subSlotOffset .doubleMinus < (τ : ℝ) + departureOffset .laDF ∧
      (τ : ℝ) + departureOffset .laDF < (τ : ℝ) + subSlotOffset .minus ∧
      (τ : ℝ) + subSlotOffset .minus < (τ : ℝ) + arrivalOffset .laDF ∧
      (τ : ℝ) + arrivalOffset .laDF < (τ : ℝ)) ∧
    ((τ : ℝ) + subSlotOffset .minus < (τ : ℝ) + arrivalOffset .lasIA ∧
      (τ : ℝ) + arrivalOffset .lasIA < (τ : ℝ) ∧
      (τ : ℝ) < ((τ + 1 : ℕ) : ℝ) + departureOffset .lasIA ∧
      ((τ + 1 : ℕ) : ℝ) + departureOffset .lasIA < (τ : ℝ) + subSlotOffset .plus) := by
  dsimp [subSlotOffset, arrivalOffset, departureOffset]
  push_cast
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Predicate asserting that real event instants $(a, d)$ lie strictly inside the open sub-slot
intervals associated with integer arrival/departure epochs $(A_k, D_k)$ under `sr`. -/
def InSubSlotWindow (sr : SchedulingRule) (ak dk : ℕ) (a d : ℝ) : Prop :=
  match sr with
  | .eas => (ak : ℝ) < a ∧ a < (ak : ℝ) + subSlotOffset .plus ∧
      (dk : ℝ) + subSlotOffset .minus < d ∧ d < (dk : ℝ)
  | .lasIA => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
      (dk : ℝ) - 1 < d ∧ d < (dk : ℝ) - 1 + subSlotOffset .plus
  | .lasDA => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
      (dk : ℝ) < d ∧ d < (dk : ℝ) + subSlotOffset .plus
  | .laAF => (ak : ℝ) + subSlotOffset .doubleMinus < a ∧ a < (ak : ℝ) + subSlotOffset .minus ∧
      (dk : ℝ) + subSlotOffset .minus < d ∧ d < (dk : ℝ)
  | .laDF => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
      (dk : ℝ) + subSlotOffset .doubleMinus < d ∧ d < (dk : ℝ) + subSlotOffset .minus

@[simp] lemma inSubSlotWindow_iff (sr : SchedulingRule) (ak dk : ℕ) (a d : ℝ) :
    InSubSlotWindow sr ak dk a d ↔
      match sr with
      | .eas => (ak : ℝ) < a ∧ a < (ak : ℝ) + subSlotOffset .plus ∧
          (dk : ℝ) + subSlotOffset .minus < d ∧ d < (dk : ℝ)
      | .lasIA => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
          (dk : ℝ) - 1 < d ∧ d < (dk : ℝ) - 1 + subSlotOffset .plus
      | .lasDA => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
          (dk : ℝ) < d ∧ d < (dk : ℝ) + subSlotOffset .plus
      | .laAF => (ak : ℝ) + subSlotOffset .doubleMinus < a ∧ a < (ak : ℝ) + subSlotOffset .minus ∧
          (dk : ℝ) + subSlotOffset .minus < d ∧ d < (dk : ℝ)
      | .laDF => (ak : ℝ) + subSlotOffset .minus < a ∧ a < (ak : ℝ) ∧
          (dk : ℝ) + subSlotOffset .doubleMinus < d ∧ d < (dk : ℝ) + subSlotOffset .minus := Iff.rfl

/-- Complete symbolic observation-mark table across all 30 `(SchedulingRule, ObservationEpoch)`
pairs. -/
theorem table_epoch_values :
    (∀ sr, epochMark sr .randomObserver = .exact ∧ epochMark sr .outsideObserver = .minusHalf) ∧
    (epochMark .eas .potPreArrival = .exact ∧ epochMark .eas .potPostArrival = .plus ∧
      epochMark .eas .potPreDeparture = .minus ∧ epochMark .eas .potPostDeparture = .exact) ∧
    (epochMark .lasIA .potPreArrival = .minus ∧ epochMark .lasIA .potPostArrival = .exact ∧
      epochMark .lasIA .potPreDeparture = .exact ∧ epochMark .lasIA .potPostDeparture = .plus) ∧
    (epochMark .lasDA .potPreArrival = .minus ∧ epochMark .lasDA .potPostArrival = .exact ∧
      epochMark .lasDA .potPreDeparture = .exact ∧ epochMark .lasDA .potPostDeparture = .plus) ∧
    (epochMark .laAF .potPreArrival = .doubleMinus ∧ epochMark .laAF .potPostArrival = .minus ∧
      epochMark .laAF .potPreDeparture = .minus ∧ epochMark .laAF .potPostDeparture = .exact) ∧
    (epochMark .laDF .potPreArrival = .minus ∧ epochMark .laDF .potPostArrival = .exact ∧
      epochMark .laDF .potPreDeparture = .doubleMinus ∧
      epochMark .laDF .potPostDeparture = .minus) :=
  ⟨fun sr ↦ by rcases sr <;> decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Classification into coherent, sub-coherent, and super-coherent regimes -/

/-- The three discrete-time queue coherence classes: coherent ($W^o_k = W_k$), sub-coherent
($W^o_k = W_k - 1$), and super-coherent ($W^o_k = W_k + 1$). -/
inductive CoherenceClass : Type
  | coherent
  | subCoherent
  | superCoherent
  deriving DecidableEq, Repr

/-- Exact integer observation window shape induced on $\tau \in \mathbb{N}$ by `(sr, ep)`. -/
inductive WindowMode : Type
  | coherentRight
  | coherentLeft
  | subRight
  | subLeft
  | superLeft
  deriving DecidableEq, Repr

/-- Window shape of each `(SchedulingRule, ObservationEpoch)` pair. -/
def windowMode : SchedulingRule → ObservationEpoch → WindowMode := fun sr ep ↦
  match sr, ep with
  | .eas, .randomObserver => .subRight | .eas, .outsideObserver => .coherentRight
  | .eas, .potPreArrival => .subRight | .eas, .potPostArrival => .coherentLeft
  | .eas, .potPreDeparture => .coherentRight | .eas, .potPostDeparture => .subRight
  | .lasIA, .randomObserver => .coherentLeft | .lasIA, .outsideObserver => .subRight
  | .lasIA, .potPreArrival => .subRight | .lasIA, .potPostArrival => .coherentLeft
  | .lasIA, .potPreDeparture => .coherentLeft | .lasIA, .potPostDeparture => .subLeft
  | .lasDA, .randomObserver => .superLeft | .lasDA, .outsideObserver => .coherentRight
  | .lasDA, .potPreArrival => .coherentRight | .lasDA, .potPostArrival => .superLeft
  | .lasDA, .potPreDeparture => .superLeft | .lasDA, .potPostDeparture => .coherentLeft
  | .laAF, .randomObserver => .coherentLeft | .laAF, .outsideObserver => .coherentRight
  | .laAF, .potPreArrival => .coherentRight | .laAF, .potPostArrival => .superLeft
  | .laAF, .potPreDeparture => .superLeft | .laAF, .potPostDeparture => .coherentLeft
  | .laDF, .randomObserver => .coherentLeft | .laDF, .outsideObserver => .coherentRight
  | .laDF, .potPreArrival => .subRight | .laDF, .potPostArrival => .coherentLeft
  | .laDF, .potPreDeparture => .coherentRight | .laDF, .potPostDeparture => .subRight

lemma windowMode_def (sr : SchedulingRule) (ep : ObservationEpoch) :
    windowMode sr ep = match sr, ep with
      | .eas, .randomObserver => .subRight | .eas, .outsideObserver => .coherentRight
      | .eas, .potPreArrival => .subRight | .eas, .potPostArrival => .coherentLeft
      | .eas, .potPreDeparture => .coherentRight | .eas, .potPostDeparture => .subRight
      | .lasIA, .randomObserver => .coherentLeft | .lasIA, .outsideObserver => .subRight
      | .lasIA, .potPreArrival => .subRight | .lasIA, .potPostArrival => .coherentLeft
      | .lasIA, .potPreDeparture => .coherentLeft | .lasIA, .potPostDeparture => .subLeft
      | .lasDA, .randomObserver => .superLeft | .lasDA, .outsideObserver => .coherentRight
      | .lasDA, .potPreArrival => .coherentRight | .lasDA, .potPostArrival => .superLeft
      | .lasDA, .potPreDeparture => .superLeft | .lasDA, .potPostDeparture => .coherentLeft
      | .laAF, .randomObserver => .coherentLeft | .laAF, .outsideObserver => .coherentRight
      | .laAF, .potPreArrival => .coherentRight | .laAF, .potPostArrival => .superLeft
      | .laAF, .potPreDeparture => .superLeft | .laAF, .potPostDeparture => .coherentLeft
      | .laDF, .randomObserver => .coherentLeft | .laDF, .outsideObserver => .coherentRight
      | .laDF, .potPreArrival => .subRight | .laDF, .potPostArrival => .coherentLeft
      | .laDF, .potPreDeparture => .coherentRight | .laDF, .potPostDeparture => .subRight := by
  rcases sr <;> rcases ep <;> rfl

/-- Integer window membership predicate corresponding to `WindowMode` for $(a_k, d_k, \tau)$. -/
def WindowPred : WindowMode → ℕ → ℕ → ℕ → Prop
  | .coherentRight, ak, dk, τ => ak < τ ∧ τ ≤ dk
  | .coherentLeft, ak, dk, τ => ak ≤ τ ∧ τ < dk
  | .subRight, ak, dk, τ => ak < τ ∧ τ ≤ dk - 1
  | .subLeft, ak, dk, τ => ak ≤ τ ∧ τ < dk - 1
  | .superLeft, ak, dk, τ => ak ≤ τ ∧ τ ≤ dk

lemma windowPred_def (m : WindowMode) (ak dk τ : ℕ) :
    WindowPred m ak dk τ ↔ match m with
      | .coherentRight => ak < τ ∧ τ ≤ dk | .coherentLeft => ak ≤ τ ∧ τ < dk
      | .subRight => ak < τ ∧ τ ≤ dk - 1 | .subLeft => ak ≤ τ ∧ τ < dk - 1
      | .superLeft => ak ≤ τ ∧ τ ≤ dk := by rcases m <;> rfl

/-- Classification of `(sr, ep)` into `.coherent`, `.subCoherent`, or `.superCoherent`. -/
def classifyRegime (sr : SchedulingRule) (ep : ObservationEpoch) : CoherenceClass :=
  match windowMode sr ep with
  | .coherentRight | .coherentLeft => .coherent
  | .subRight | .subLeft => .subCoherent
  | .superLeft => .superCoherent

lemma classifyRegime_def (sr : SchedulingRule) (ep : ObservationEpoch) :
    classifyRegime sr ep = match windowMode sr ep with
      | .coherentRight | .coherentLeft => .coherent
      | .subRight | .subLeft => .subCoherent
      | .superLeft => .superCoherent := rfl

private lemma real_iff_windowPred (m : WindowMode) {a d : ℝ} {ak dk τ : ℕ} (hd : 1 ≤ dk)
    (hbounds : match m with
      | .coherentRight => (ak : ℝ) ≤ a ∧ a < (ak : ℝ) + 1 ∧ (dk : ℝ) ≤ d ∧ d < (dk : ℝ) + 1
      | .coherentLeft => (ak : ℝ) - 1 < a ∧ a < (ak : ℝ) ∧ (dk : ℝ) - 1 ≤ d ∧ d < (dk : ℝ)
      | .subRight => (ak : ℝ) ≤ a ∧ a < (ak : ℝ) + 1 ∧ (dk : ℝ) - 1 ≤ d ∧ d < (dk : ℝ)
      | .subLeft => (ak : ℝ) - 1 < a ∧ a < (ak : ℝ) ∧ (dk : ℝ) - 2 ≤ d ∧ d < (dk : ℝ) - 1
      | .superLeft => (ak : ℝ) - 1 < a ∧ a < (ak : ℝ) ∧ (dk : ℝ) ≤ d ∧ d < (dk : ℝ) + 1) :
    (a < (τ : ℝ) ∧ (τ : ℝ) ≤ d) ↔ WindowPred m ak dk τ := by
  rcases m with _ | _ | _ | _ | _ <;> rcases hbounds with ⟨ha1, ha2, hd1, hd2⟩ <;>
    dsimp [WindowPred]
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le ha2 (by exact_mod_cast h1),
        le_trans (by exact_mod_cast h2) hd1⟩⟩
    have hz2 : (τ : ℤ) < (dk : ℤ) + 1 := by exact_mod_cast lt_of_le_of_lt h2 hd2
    exact ⟨by exact_mod_cast lt_of_le_of_lt ha1 h1, by omega⟩
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le ha2 (by exact_mod_cast h1),
        le_trans (by exact_mod_cast (show (τ : ℤ) ≤ (dk : ℤ) - 1 by omega)) hd1⟩⟩
    have hz1 : (ak : ℤ) - 1 < (τ : ℤ) := by exact_mod_cast lt_trans ha1 h1
    exact ⟨by omega, by exact_mod_cast lt_of_le_of_lt h2 hd2⟩
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le ha2 (by exact_mod_cast h1),
        le_trans (by exact_mod_cast (show (τ : ℤ) ≤ (dk : ℤ) - 1 by omega)) hd1⟩⟩
    have hz2 : τ < dk := by exact_mod_cast lt_of_le_of_lt h2 hd2
    exact ⟨by exact_mod_cast lt_of_le_of_lt ha1 h1, by omega⟩
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le ha2 (by exact_mod_cast h1),
        le_trans (by exact_mod_cast (show (τ : ℤ) ≤ (dk : ℤ) - 2 by omega)) hd1⟩⟩
    have hz1 : (ak : ℤ) - 1 < (τ : ℤ) := by exact_mod_cast lt_trans ha1 h1
    have hlt2 : (τ : ℝ) < ((dk - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one]; exact lt_of_le_of_lt h2 hd2
    exact ⟨by omega, by exact_mod_cast hlt2⟩
  · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le ha2 (by exact_mod_cast h1),
        le_trans (by exact_mod_cast h2) hd1⟩⟩
    have hz1 : (ak : ℤ) - 1 < (τ : ℤ) := by exact_mod_cast lt_trans ha1 h1
    have hz2 : (τ : ℤ) < (dk : ℤ) + 1 := by exact_mod_cast lt_of_le_of_lt h2 hd2
    exact ⟨by omega, by omega⟩

/-- Master sub-slot reduction: for every `(sr, ep)` and every customer $k$ with positive service
time (`A k + 1 ≤ D k`), $A'_k < u(\tau) \le D'_k$ is equivalent to `WindowPred (windowMode sr ep)
(A k) (D k) τ`. -/
theorem scheduled_iff_windowPred (sr : SchedulingRule) (ep : ObservationEpoch) {A D : ℕ → ℕ}
    {k : ℕ} (hk : A k + 1 ≤ D k) (τ : ℕ) :
    (scheduledArrival sr A k < obsTime sr ep τ ∧ obsTime sr ep τ ≤ scheduledDeparture sr D k) ↔
      WindowPred (windowMode sr ep) (A k) (D k) τ := by
  have hd : 1 ≤ D k := by omega
  rw [scheduledArrival_def, scheduledDeparture_def, obsTime_def]
  have hshift : ((A k : ℝ) + arrivalOffset sr < (τ : ℝ) + subSlotOffset (epochMark sr ep) ∧
      (τ : ℝ) + subSlotOffset (epochMark sr ep) ≤ (D k : ℝ) + departureOffset sr) ↔
      ((A k : ℝ) + (arrivalOffset sr - subSlotOffset (epochMark sr ep)) < (τ : ℝ) ∧
        (τ : ℝ) ≤ (D k : ℝ) + (departureOffset sr - subSlotOffset (epochMark sr ep))) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hshift]
  rcases sr <;> rcases ep <;> (
    refine real_iff_windowPred (windowMode _ _) hd ?_
    dsimp [windowMode, arrivalOffset, departureOffset, epochMark, subSlotOffset]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- Invariance under arbitrary sub-slot offsets: any real event instants $(a, d)$ lying inside the
open sub-slot intervals induce the exact same observation membership as `scheduledArrival` and
`scheduledDeparture`. -/
theorem scheduled_iff_of_subslot_bounds (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} {k : ℕ} (hk : A k + 1 ≤ D k) {a d : ℝ}
    (hab : InSubSlotWindow sr (A k) (D k) a d) (τ : ℕ) :
    (a < obsTime sr ep τ ∧ obsTime sr ep τ ≤ d) ↔
      (scheduledArrival sr A k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr D k) := by
  have hd : 1 ≤ D k := by omega
  rw [scheduled_iff_windowPred sr ep hk τ, obsTime_def]
  have hshift : (a < (τ : ℝ) + subSlotOffset (epochMark sr ep) ∧
      (τ : ℝ) + subSlotOffset (epochMark sr ep) ≤ d) ↔
      (a - subSlotOffset (epochMark sr ep) < (τ : ℝ) ∧
        (τ : ℝ) ≤ d - subSlotOffset (epochMark sr ep)) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hshift]
  rcases sr <;> (
    dsimp [InSubSlotWindow, subSlotOffset] at hab
    rcases hab with ⟨ha1, ha2, hd1, hd2⟩
    rcases ep <;> (
      refine real_iff_windowPred (windowMode _ _) hd ?_
      dsimp [windowMode, epochMark, subSlotOffset]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩))

/-- Complete 30-cell classification of all five scheduling rules across all six observation
epochs into coherent, sub-coherent, and super-coherent regimes. -/
theorem table_coh_classification :
    (classifyRegime .eas .randomObserver = .subCoherent ∧
      classifyRegime .eas .outsideObserver = .coherent ∧
      classifyRegime .eas .potPreArrival = .subCoherent ∧
      classifyRegime .eas .potPostArrival = .coherent ∧
      classifyRegime .eas .potPreDeparture = .coherent ∧
      classifyRegime .eas .potPostDeparture = .subCoherent) ∧
    (classifyRegime .lasIA .randomObserver = .coherent ∧
      classifyRegime .lasIA .outsideObserver = .subCoherent ∧
      classifyRegime .lasIA .potPreArrival = .subCoherent ∧
      classifyRegime .lasIA .potPostArrival = .coherent ∧
      classifyRegime .lasIA .potPreDeparture = .coherent ∧
      classifyRegime .lasIA .potPostDeparture = .subCoherent) ∧
    (classifyRegime .lasDA .randomObserver = .superCoherent ∧
      classifyRegime .lasDA .outsideObserver = .coherent ∧
      classifyRegime .lasDA .potPreArrival = .coherent ∧
      classifyRegime .lasDA .potPostArrival = .superCoherent ∧
      classifyRegime .lasDA .potPreDeparture = .superCoherent ∧
      classifyRegime .lasDA .potPostDeparture = .coherent) ∧
    (classifyRegime .laAF .randomObserver = .coherent ∧
      classifyRegime .laAF .outsideObserver = .coherent ∧
      classifyRegime .laAF .potPreArrival = .coherent ∧
      classifyRegime .laAF .potPostArrival = .superCoherent ∧
      classifyRegime .laAF .potPreDeparture = .superCoherent ∧
      classifyRegime .laAF .potPostDeparture = .coherent) ∧
    (classifyRegime .laDF .randomObserver = .coherent ∧
      classifyRegime .laDF .outsideObserver = .coherent ∧
      classifyRegime .laDF .potPreArrival = .subCoherent ∧
      classifyRegime .laDF .potPostArrival = .coherent ∧
      classifyRegime .laDF .potPreDeparture = .coherent ∧
      classifyRegime .laDF .potPostDeparture = .subCoherent) := by decide

/-- Among all $5 \times 6 = 30$ `(SchedulingRule, ObservationEpoch)` combinations, exactly `17` are
coherent, `8` are sub-coherent, and `5` are super-coherent. -/
theorem card_coherent_regimes :
    #{p : SchedulingRule × ObservationEpoch | classifyRegime p.1 p.2 = .coherent} = 17 ∧
      #{p : SchedulingRule × ObservationEpoch | classifyRegime p.1 p.2 = .subCoherent} = 8 ∧
      #{p : SchedulingRule × ObservationEpoch | classifyRegime p.1 p.2 = .superCoherent} = 5 := by
  decide

/-- Combinations of scheduling rules with slot edges (`randomObserver`) and slot centers
(`outsideObserver`) that count actual waiting times. -/
theorem table_count_actual_waiting_times :
    (classifyRegime .eas .randomObserver ≠ .coherent ∧
      classifyRegime .eas .outsideObserver = .coherent) ∧
    (classifyRegime .lasIA .randomObserver = .coherent ∧
      classifyRegime .lasIA .outsideObserver ≠ .coherent) ∧
    (classifyRegime .lasDA .randomObserver ≠ .coherent ∧
      classifyRegime .lasDA .outsideObserver = .coherent) ∧
    (classifyRegime .laAF .randomObserver = .coherent ∧
      classifyRegime .laAF .outsideObserver = .coherent) ∧
    (classifyRegime .laDF .randomObserver = .coherent ∧
      classifyRegime .laDF .outsideObserver = .coherent) := by decide

/-! ### Observed waiting times, queue lengths, and coherence classification theorems -/

/-- Observed waiting time $W^o_k = \sum_{\tau = 0}^\infty \mathbf{1}\{A'_k < u(\tau) \le D'_k\}$
of customer $k$ under `(sr, ep)`. -/
noncomputable def observedSojournTime (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑' τ : ℕ,
    ({τ : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 τ

lemma observedSojournTime_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (k : ℕ) :
    observedSojournTime sr ep A D k =
      ∑' τ : ℕ, ({τ : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 τ := rfl

/-- Observed queue length $L^o(u(\tau)) = \sum_{k = 0}^\infty \mathbf{1}\{A'_k < u(\tau) \le D'_k\}$
at epoch $\tau$ under `(sr, ep)`. -/
noncomputable def observedQueueLength (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (τ : ℕ) : ℝ :=
  ∑' k : ℕ,
    ({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 k

lemma observedQueueLength_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (τ : ℕ) :
    observedQueueLength sr ep A D τ =
      ∑' k : ℕ, ({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 k := rfl

/-- Equivalence between the $\tau \ge 0$ series and the $\tau \ge 1$ series for
`observedSojournTime` whenever customer $k$ arrives at $A_k \ge 1$. -/
theorem observedSojournTime_eq_tsum_succ (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ A k) :
    observedSojournTime sr ep A D k =
      ∑' τ : ℕ, ({m : ℕ | scheduledArrival sr A k < obsTime sr ep m ∧
        obsTime sr ep m ≤ scheduledDeparture sr D k}).indicator 1 (τ + 1) := by
  let S : Set ℕ := {τ : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
    obsTime sr ep τ ≤ scheduledDeparture sr D k}
  have hg0 : S.indicator (1 : ℕ → ℝ) 0 = 0 := by
    refine Set.indicator_of_notMem ?_ 1
    rintro ⟨h0, _⟩
    rw [scheduledArrival_def, obsTime_def] at h0
    have h1 : (1 : ℝ) ≤ (A k : ℝ) := Nat.one_le_cast.mpr hk
    rcases sr <;> rcases ep <;> dsimp [arrivalOffset, epochMark, subSlotOffset] at h0 <;> linarith
  have hsupp : ∀ τ ∉ Finset.range (D k + 2), S.indicator (1 : ℕ → ℝ) τ = 0 := by
    intro τ hτ; rw [Finset.mem_range, not_lt] at hτ
    refine Set.indicator_of_notMem ?_ 1
    rintro ⟨_, hhi⟩
    rw [scheduledDeparture_def, obsTime_def] at hhi
    have hle : (D k : ℝ) + 2 ≤ (τ : ℝ) := by exact_mod_cast hτ
    rcases sr <;> rcases ep <;> dsimp [departureOffset, epochMark, subSlotOffset] at hhi <;>
      linarith
  have hsum : Summable (S.indicator (1 : ℕ → ℝ)) := summable_of_ne_finset_zero hsupp
  rw [observedSojournTime_def, hsum.tsum_eq_zero_add, hg0, zero_add]

private lemma tsum_indicator_mem_finset (s : Finset ℕ) (P : ℕ → Prop)
    (hiff : ∀ n, P n ↔ n ∈ s) :
    (∑' n : ℕ, ({n : ℕ | P n}).indicator (1 : ℕ → ℝ) n) = (s.card : ℝ) := by
  have hset : ({n : ℕ | P n} : Set ℕ) = (s : Set ℕ) := by
    ext n; simp [hiff n]
  rw [hset, tsum_eq_sum (s := s) fun n hn ↦ Set.indicator_of_notMem (by simpa using hn) 1]
  have hsum1 : ∑ n ∈ s, (s : Set ℕ).indicator (1 : ℕ → ℝ) n = ∑ _n ∈ s, (1 : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by simpa using hn) 1
  rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Closed-form evaluation of `observedSojournTime` on any customer with $A_k + 1 \le D_k$:
`W_k` for coherent regimes, `W_k - 1` for sub-coherent regimes, and `W_k + 1` for super-coherent
regimes. -/
theorem observedSojournTime_eval (sr : SchedulingRule) (ep : ObservationEpoch) {A D : ℕ → ℕ}
    {k : ℕ} (hk : A k + 1 ≤ D k) :
    observedSojournTime sr ep A D k =
      match classifyRegime sr ep with
      | .coherent => (discreteSojournTime A D k : ℝ)
      | .subCoherent => (discreteSojournTime A D k : ℝ) - 1
      | .superCoherent => (discreteSojournTime A D k : ℝ) + 1 := by
  have hset : ({τ : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k} : Set ℕ) =
      {τ : ℕ | WindowPred (windowMode sr ep) (A k) (D k) τ} := by
    ext τ; exact scheduled_iff_windowPred sr ep hk τ
  rw [observedSojournTime_def, hset]
  rcases hmode : windowMode sr ep with _ | _ | _ | _ | _ <;> simp only [classifyRegime, hmode]
  · rw [tsum_indicator_mem_finset (Finset.Ioc (A k) (D k)) _
      (fun τ ↦ by simp [WindowPred, Finset.mem_Ioc]), discreteSojournTime_def]; simp [Nat.card_Ioc]
  · rw [tsum_indicator_mem_finset (Finset.Ico (A k) (D k)) _
      (fun τ ↦ by simp [WindowPred, Finset.mem_Ico]), discreteSojournTime_def]; simp [Nat.card_Ico]
  · rw [tsum_indicator_mem_finset (Finset.Ioc (A k) (D k - 1)) _
      (fun τ ↦ by simp [WindowPred, Finset.mem_Ioc]), Nat.card_Ioc, discreteSojournTime_def]
    linarith [show ((D k - 1 - A k : ℕ) : ℝ) + 1 = ((D k - A k : ℕ) : ℝ) by
      exact_mod_cast (show D k - 1 - A k + 1 = D k - A k by omega)]
  · rw [tsum_indicator_mem_finset (Finset.Ico (A k) (D k - 1)) _
      (fun τ ↦ by simp [WindowPred, Finset.mem_Ico]), Nat.card_Ico, discreteSojournTime_def]
    linarith [show ((D k - 1 - A k : ℕ) : ℝ) + 1 = ((D k - A k : ℕ) : ℝ) by
      exact_mod_cast (show D k - 1 - A k + 1 = D k - A k by omega)]
  · rw [tsum_indicator_mem_finset (Finset.Icc (A k) (D k)) _
      (fun τ ↦ by simp [WindowPred, Finset.mem_Icc]), Nat.card_Icc, discreteSojournTime_def,
      show D k + 1 - A k = (D k - A k) + 1 by omega, Nat.cast_add, Nat.cast_one]

/-- Finite-window indicator representations on $[A_k, D_k]$ for actual sojourn times and for
random-observer ($u(\tau) = \tau$) observed sojourn times, with equality to $W_k$ holding if and
only if `(sr, .randomObserver)` is coherent (`lasIA`, `laAF`, or `laDF`). -/
theorem remark_3_1_randomObserver_finite_window (sr : SchedulingRule) {A D : ℕ → ℕ} {k : ℕ}
    (hk : A k + 1 ≤ D k) :
    (∑ τ ∈ Finset.Icc (A k) (D k), if A k < τ ∧ τ ≤ D k then (1 : ℝ) else 0) =
        (discreteSojournTime A D k : ℝ) ∧
      observedSojournTime sr .randomObserver A D k =
        (∑ τ ∈ Finset.Icc (A k) (D k),
          ({τ : ℕ | scheduledArrival sr A k < (τ : ℝ) ∧
            (τ : ℝ) ≤ scheduledDeparture sr D k}).indicator 1 τ) ∧
      (observedSojournTime sr .randomObserver A D k = (discreteSojournTime A D k : ℝ) ↔
        classifyRegime sr .randomObserver = .coherent) := by
  have hobs_t : ∀ τ, obsTime sr .randomObserver τ = (τ : ℝ) := fun τ ↦ by
    rw [obsTime_def]; rcases sr <;> simp [epochMark, subSlotOffset]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_subset Finset.Ioc_subset_Icc_self fun τ _ hnot ↦
      ite_eq_right_iff.mpr fun h ↦ (hnot (Finset.mem_Ioc.mpr h)).elim,
      Finset.sum_congr rfl fun τ hτ ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Ioc.mp hτ)).elim,
      Finset.sum_const, nsmul_eq_mul, mul_one, discreteSojournTime_eq_card_Ioc (by omega)]
  · rw [observedSojournTime_def]; simp_rw [hobs_t]
    refine tsum_eq_sum fun τ hτ ↦ Set.indicator_of_notMem (fun hmem ↦ hτ ?_) 1
    have hw := (scheduled_iff_windowPred sr .randomObserver hk τ).mp (by simpa [hobs_t] using hmem)
    rw [Finset.mem_Icc]; rcases sr <;> simp only [windowMode, WindowPred] at hw <;> omega
  · rw [observedSojournTime_eval sr .randomObserver hk]
    rcases classifyRegime sr .randomObserver <;>
      constructor <;> intro h <;> first | rfl | linarith | cases h

/-- A discrete-time queueing sample path $(A, D)$ observed under `(sr, ep)` is *coherent* if
$W^o_k = W_k$ for all customers $k \in \mathbb{N}$. -/
def IsCoherentQueue (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, observedSojournTime sr ep A D k = (discreteSojournTime A D k : ℝ)

@[simp] lemma isCoherentQueue_iff (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) :
    IsCoherentQueue sr ep A D ↔
      ∀ k : ℕ, observedSojournTime sr ep A D k = (discreteSojournTime A D k : ℝ) := Iff.rfl

/-- A discrete-time queueing system is *incoherent* if it is not coherent. -/
def IsIncoherentQueue (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) : Prop :=
  ¬ IsCoherentQueue sr ep A D

@[simp] lemma isIncoherentQueue_iff (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) :
    IsIncoherentQueue sr ep A D ↔ ¬ IsCoherentQueue sr ep A D := Iff.rfl

/-- A discrete-time queue is *sub-coherent* if $W^o_k < W_k$ for some customer $k$. -/
def IsSubCoherentQueue (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, observedSojournTime sr ep A D k < (discreteSojournTime A D k : ℝ)

@[simp] lemma isSubCoherentQueue_iff (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) :
    IsSubCoherentQueue sr ep A D ↔
      ∃ k : ℕ, observedSojournTime sr ep A D k < (discreteSojournTime A D k : ℝ) := Iff.rfl

/-- A discrete-time queue is *super-coherent* if $W^o_k > W_k$ for some customer $k$. -/
def IsSuperCoherentQueue (sr : SchedulingRule) (ep : ObservationEpoch) (A D : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, (discreteSojournTime A D k : ℝ) < observedSojournTime sr ep A D k

@[simp] lemma isSuperCoherentQueue_iff (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) :
    IsSuperCoherentQueue sr ep A D ↔
      ∃ k : ℕ, (discreteSojournTime A D k : ℝ) < observedSojournTime sr ep A D k := Iff.rfl

/-- Exact equivalence between the sample-path coherence predicates and `classifyRegime sr ep` under
positive service times $A_k + 1 \le D_k$. -/
theorem isCoherentQueue_iff_classifyRegime {sr : SchedulingRule} {ep : ObservationEpoch}
    {A D : ℕ → ℕ} (hAD : ∀ k, A k + 1 ≤ D k) :
    (IsCoherentQueue sr ep A D ↔ classifyRegime sr ep = .coherent) ∧
      (IsSubCoherentQueue sr ep A D ↔ classifyRegime sr ep = .subCoherent) ∧
      (IsSuperCoherentQueue sr ep A D ↔ classifyRegime sr ep = .superCoherent) := by
  refine ⟨⟨fun h ↦ ?_, fun h k ↦ ?_⟩, ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨0, ?_⟩⟩,
    ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨0, ?_⟩⟩⟩
  · have h0 := h 0; rw [observedSojournTime_eval sr ep (hAD 0)] at h0
    rcases hc : classifyRegime sr ep <;> simp only [hc] at h0 <;> first | rfl | linarith
  · rw [observedSojournTime_eval sr ep (hAD k), h]
  · rw [observedSojournTime_eval sr ep (hAD k)] at hk
    rcases hc : classifyRegime sr ep <;> simp only [hc] at hk <;> first | rfl | linarith
  · rw [observedSojournTime_eval sr ep (hAD 0), h]; dsimp; linarith
  · rw [observedSojournTime_eval sr ep (hAD k)] at hk
    rcases hc : classifyRegime sr ep <;> simp only [hc] at hk <;> first | rfl | linarith
  · rw [observedSojournTime_eval sr ep (hAD 0), h]; dsimp; linarith

/-- On any sample path with positive service times $A_k + 1 \le D_k$, sub-coherence implies
$W^o_k = W_k - 1$ for every customer $k$, and super-coherence implies $W^o_k = W_k + 1$ for every
customer $k$. -/
theorem lemma_3_2_observed_sojourn_shift {sr : SchedulingRule} {ep : ObservationEpoch}
    {A D : ℕ → ℕ} (hAD : ∀ k, A k + 1 ≤ D k) :
    (IsSubCoherentQueue sr ep A D →
      ∀ k : ℕ, observedSojournTime sr ep A D k = (discreteSojournTime A D k : ℝ) - 1) ∧
    (IsSuperCoherentQueue sr ep A D →
      ∀ k : ℕ, observedSojournTime sr ep A D k = (discreteSojournTime A D k : ℝ) + 1) := by
  have hcls := isCoherentQueue_iff_classifyRegime (sr := sr) (ep := ep) hAD
  refine ⟨fun hsub k ↦ ?_, fun hsup k ↦ ?_⟩
  · rw [observedSojournTime_eval sr ep (hAD k), hcls.2.1.mp hsub]
  · rw [observedSojournTime_eval sr ep (hAD k), hcls.2.2.mp hsup]

/-- For any two coherent `(SchedulingRule, ObservationEpoch)` pairs and any stochastic
arrival/departure processes $(A(\omega), D(\omega))$ with positive service times on a probability
space $(\Omega, \mu)$, the cumulative distribution function of the observed waiting time $W^o_k$
equals that of the actual waiting time $W_k$ and is invariant across coherent systems. -/
theorem lemma_3_1_wt_cdf_invariant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {sr₁ sr₂ : SchedulingRule} {ep₁ ep₂ : ObservationEpoch}
    (h₁ : classifyRegime sr₁ ep₁ = .coherent) (h₂ : classifyRegime sr₂ ep₂ = .coherent)
    {A D : Ω → ℕ → ℕ} (hAD : ∀ ω k, A ω k + 1 ≤ D ω k) (k : ℕ) :
    cdf (μ.map (fun ω ↦ observedSojournTime sr₁ ep₁ (A ω) (D ω) k)) =
        cdf (μ.map (fun ω ↦ (discreteSojournTime (A ω) (D ω) k : ℝ))) ∧
      cdf (μ.map (fun ω ↦ observedSojournTime sr₁ ep₁ (A ω) (D ω) k)) =
        cdf (μ.map (fun ω ↦ observedSojournTime sr₂ ep₂ (A ω) (D ω) k)) := by
  have heq₁ : (fun ω ↦ observedSojournTime sr₁ ep₁ (A ω) (D ω) k) =
      fun ω ↦ (discreteSojournTime (A ω) (D ω) k : ℝ) := by
    ext ω; rw [observedSojournTime_eval sr₁ ep₁ (hAD ω k), h₁]
  have heq₂ : (fun ω ↦ observedSojournTime sr₂ ep₂ (A ω) (D ω) k) =
      fun ω ↦ (discreteSojournTime (A ω) (D ω) k : ℝ) := by
    ext ω; rw [observedSojournTime_eval sr₂ ep₂ (hAD ω k), h₂]
  exact ⟨by rw [heq₁], by rw [heq₁, heq₂]⟩

/-- Any two `(SchedulingRule, ObservationEpoch)` pairs belonging to the same coherence class share
identical waiting-time cumulative distribution functions. -/
theorem cdf_observedSojournTime_eq_of_same_class {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {sr₁ sr₂ : SchedulingRule} {ep₁ ep₂ : ObservationEpoch}
    (hcls : classifyRegime sr₁ ep₁ = classifyRegime sr₂ ep₂)
    {A D : Ω → ℕ → ℕ} (hAD : ∀ ω k, A ω k + 1 ≤ D ω k) (k : ℕ) :
    cdf (μ.map (fun ω ↦ observedSojournTime sr₁ ep₁ (A ω) (D ω) k)) =
      cdf (μ.map (fun ω ↦ observedSojournTime sr₂ ep₂ (A ω) (D ω) k)) := by
  have heq : (fun ω ↦ observedSojournTime sr₁ ep₁ (A ω) (D ω) k) =
      fun ω ↦ observedSojournTime sr₂ ep₂ (A ω) (D ω) k := by
    ext ω
    rw [observedSojournTime_eval sr₁ ep₁ (hAD ω k),
      observedSojournTime_eval sr₂ ep₂ (hAD ω k), hcls]
  rw [heq]

/-- Pointwise bridge expressing `observedQueueLength sr ep A D τ` directly on the canonical
`ProbabilityTheory.discreteQueueLength` and `ProbabilityTheory.discreteLeftQueueLength`
carriers. -/
theorem observedQueueLength_eq_canonical (sr : SchedulingRule) (ep : ObservationEpoch)
    {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop) (hAD : ∀ k, A k + 1 ≤ D k) (τ : ℕ) :
    observedQueueLength sr ep A D τ =
      match windowMode sr ep with
      | .coherentRight => (discreteQueueLength A D τ : ℝ)
      | .coherentLeft => (discreteLeftQueueLength A D τ : ℝ)
      | .subRight => (discreteQueueLength A (fun k ↦ D k - 1) τ : ℝ)
      | .subLeft => (discreteLeftQueueLength A (fun k ↦ D k - 1) τ : ℝ)
      | .superLeft => (discreteLeftQueueLength A (fun k ↦ D k + 1) τ : ℝ) := by
  have hset : ({k : ℕ | scheduledArrival sr A k < obsTime sr ep τ ∧
      obsTime sr ep τ ≤ scheduledDeparture sr D k} : Set ℕ) =
      {k : ℕ | WindowPred (windowMode sr ep) (A k) (D k) τ} := by
    ext k; exact scheduled_iff_windowPred sr ep (hAD k) τ
  rw [observedQueueLength_def, hset]
  rcases hmode : windowMode sr ep with _ | _ | _ | _ | _
  · dsimp only
    rw [tsum_indicator_mem_finset (discreteQueueSet A D τ) _
      (fun k ↦ by simpa [WindowPred] using (mem_discreteQueueSet_iff (D := D) hA).symm),
      discreteQueueLength_def]
  · dsimp only
    rw [tsum_indicator_mem_finset (discreteLeftQueueSet A D τ) _
      (fun k ↦ by simpa [WindowPred] using (mem_discreteLeftQueueSet_iff (D := D) hA).symm),
      discreteLeftQueueLength_def]
  · dsimp only
    rw [tsum_indicator_mem_finset (discreteQueueSet A (fun k ↦ D k - 1) τ) _
      (fun k ↦ by
        simpa [WindowPred] using (mem_discreteQueueSet_iff (D := fun k ↦ D k - 1) hA).symm),
      discreteQueueLength_def]
  · dsimp only
    rw [tsum_indicator_mem_finset (discreteLeftQueueSet A (fun k ↦ D k - 1) τ) _
      (fun k ↦ by
        simpa [WindowPred] using (mem_discreteLeftQueueSet_iff (D := fun k ↦ D k - 1) hA).symm),
      discreteLeftQueueLength_def]
  · dsimp only
    have hlt : ∀ k, WindowPred .superLeft (A k) (D k) τ ↔ A k ≤ τ ∧ τ < D k + 1 :=
      fun k ↦ by dsimp [WindowPred]; omega
    rw [tsum_indicator_mem_finset (discreteLeftQueueSet A (fun k ↦ D k + 1) τ) _
      (fun k ↦ (hlt k).trans (mem_discreteLeftQueueSet_iff (D := fun k ↦ D k + 1) hA).symm),
      discreteLeftQueueLength_def]

/-- Every system coherent at potential pre-arrival (`lasDA`, `laAF`), potential pre-departure
(`eas`, `lasIA`, `laDF`), potential post-arrival (`eas`, `lasIA`, `laDF`), or potential
post-departure (`lasDA`, `laAF`) epochs preserves exact actual queue lengths when restricted to the
corresponding actual arrival epochs $A_k$ and departure slots ($D_k$, or $D_k - 1$ for `lasIA`
whose scheduled departure occurs at $(D_k - 1)^+$). -/
theorem corollary_3_3_actual_event_epochs {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) (k : ℕ) :
    (∀ sr, classifyRegime sr .potPreArrival = .coherent →
      observedQueueLength sr .potPreArrival A D (A k) = (discreteQueueLength A D (A k) : ℝ)) ∧
    (∀ sr, classifyRegime sr .potPreDeparture = .coherent →
      observedQueueLength sr .potPreDeparture A D (if sr = .lasIA then D k - 1 else D k) =
        (discreteQueueLength A D (D k) : ℝ)) ∧
    (∀ sr, classifyRegime sr .potPostArrival = .coherent →
      observedQueueLength sr .potPostArrival A D (A k) = (discreteLeftQueueLength A D (A k) : ℝ)) ∧
    (∀ sr, classifyRegime sr .potPostDeparture = .coherent →
      observedQueueLength sr .potPostDeparture A D (D k) =
        (discreteLeftQueueLength A D (D k) : ℝ)) := by
  refine ⟨fun sr hcoh ↦ ?_, fun sr hcoh ↦ ?_, fun sr hcoh ↦ ?_, fun sr hcoh ↦ ?_⟩
  · rw [observedQueueLength_eq_canonical sr .potPreArrival hA hAD (A k)]
    rcases sr <;> simp only [classifyRegime, windowMode] at hcoh ⊢ <;> contradiction
  · rw [observedQueueLength_eq_canonical sr .potPreDeparture hA hAD _]
    have hDk : 1 ≤ D k := by have := hAD k; omega
    rcases sr <;> simp only [classifyRegime, windowMode] at hcoh ⊢ <;>
      first | contradiction | (simp [discreteLeftQueueLength_eq_succ, Nat.sub_add_cancel hDk])
  · rw [observedQueueLength_eq_canonical sr .potPostArrival hA hAD (A k)]
    rcases sr <;> simp only [classifyRegime, windowMode] at hcoh ⊢ <;> contradiction
  · rw [observedQueueLength_eq_canonical sr .potPostDeparture hA hAD (D k)]
    rcases sr <;> simp only [classifyRegime, windowMode] at hcoh ⊢ <;> contradiction

/-- Any two scheduling rules coherent at potential pre-arrival epochs share the exact same
pre-arrival customer-average queue-length cumulative distribution function as the actual system. -/
theorem cdf_preArrival_observedQueueLength_eq_of_coherent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {sr₁ sr₂ : SchedulingRule}
    (h₁ : classifyRegime sr₁ .potPreArrival = .coherent)
    (h₂ : classifyRegime sr₂ .potPreArrival = .coherent)
    {A D : Ω → ℕ → ℕ} (hA : ∀ ω, Tendsto (A ω) atTop atTop)
    (hAD : ∀ ω k, A ω k + 1 ≤ D ω k) (k : ℕ) :
    cdf (μ.map (fun ω ↦ observedQueueLength sr₁ .potPreArrival (A ω) (D ω) (A ω k))) =
        cdf (μ.map (fun ω ↦ (discreteQueueLength (A ω) (D ω) (A ω k) : ℝ))) ∧
      cdf (μ.map (fun ω ↦ observedQueueLength sr₁ .potPreArrival (A ω) (D ω) (A ω k))) =
        cdf (μ.map (fun ω ↦ observedQueueLength sr₂ .potPreArrival (A ω) (D ω) (A ω k))) := by
  have heq₁ : (fun ω ↦ observedQueueLength sr₁ .potPreArrival (A ω) (D ω) (A ω k)) =
      fun ω ↦ (discreteQueueLength (A ω) (D ω) (A ω k) : ℝ) := by
    ext ω; exact (corollary_3_3_actual_event_epochs (hA ω) (hAD ω) k).1 sr₁ h₁
  have heq₂ : (fun ω ↦ observedQueueLength sr₂ .potPreArrival (A ω) (D ω) (A ω k)) =
      fun ω ↦ (discreteQueueLength (A ω) (D ω) (A ω k) : ℝ) := by
    ext ω; exact (corollary_3_3_actual_event_epochs (hA ω) (hAD ω) k).1 sr₂ h₂
  exact ⟨by rw [heq₁], by rw [heq₁, heq₂]⟩

/-! ### Positive geometric service law, motivation, and waiting-time examples -/

/-- Real probability mass $(1 - \beta)^{n - 1} \beta$ for $n \ge 1$ (`0` at $n = 0$) of the
positive-integer geometric service distribution. -/
def posGeomWeight (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 - β) ^ m * β

lemma posGeomWeight_def (β : ℝ) (n : ℕ) :
    posGeomWeight β n = match n with | 0 => 0 | m + 1 => (1 - β) ^ m * β := by cases n <;> rfl

private lemma posGeomWeight_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ n : ℕ, 0 ≤ posGeomWeight β n
  | 0 => le_rfl
  | m + 1 => mul_nonneg (pow_nonneg (sub_nonneg.mpr hβ1) m) hβ0

private lemma hasSum_posGeomWeight {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (posGeomWeight β) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hgeom := hasSum_geometric_of_lt_one (sub_nonneg.mpr hβ1) (by linarith)
  simpa [posGeomWeight, Finset.sum_range_one, sub_sub_cancel, inv_mul_cancel₀ hβ0.ne']
    using hgeom.mul_right β

/-- Positive-integer geometric service probability mass function $P(S = n) = (1 - \beta)^{n - 1}
\beta$ for $n \ge 1$ (`0` at $n = 0$, $0 < \beta \le 1$). -/
noncomputable def posGeomPMF {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (posGeomWeight β n), by
    have hsum := hasSum_posGeomWeight hβ0 hβ1
    rw [CompleteLattice.summable.hasSum_iff,
      ← ENNReal.ofReal_tsum_of_nonneg (posGeomWeight_nonneg hβ0.le hβ1) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]⟩

lemma posGeomPMF_def {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    posGeomPMF hβ0 hβ1 n = ENNReal.ofReal (posGeomWeight β n) := rfl

@[simp] lemma posGeomPMF_apply_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    posGeomPMF hβ0 hβ1 0 = 0 := by
  change ENNReal.ofReal (posGeomWeight β 0) = 0
  simp [posGeomWeight]

@[simp] lemma posGeomPMF_apply_succ {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (m : ℕ) :
    posGeomPMF hβ0 hβ1 (m + 1) = ENNReal.ofReal ((1 - β) ^ m * β) := rfl

/-- First moment $E[S] = \sum_{n = 0}^\infty n P(S = n) = 1 / \beta$ of the positive geometric
service distribution ($0 < \beta \le 1$). -/
theorem tsum_posGeomPMF_mean {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑' n : ℕ, (n : ℝ) * (posGeomPMF hβ0 hβ1 n).toReal) = 1 / β := by
  have hq0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hq1 : 1 - β < 1 := by linarith
  have h1 : HasSum (fun m : ℕ ↦ (1 - β) ^ m) (1 / β) := by
    simpa [one_div, sub_sub_cancel] using hasSum_geometric_of_lt_one hq0 hq1
  have h2 : HasSum (fun m : ℕ ↦ (m : ℝ) * (1 - β) ^ m) ((1 - β) / β ^ 2) := by
    have hr : ‖1 - β‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
    simpa [sub_sub_cancel, sq] using hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hcomb : HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * ((1 - β) ^ m * β)) (1 / β) := by
    rw [← show ((1 - β) / β ^ 2 + 1 / β) * β = 1 / β by field_simp [hβ0.ne']; ring]
    exact ((h2.add h1).mul_right β).congr_fun fun m ↦ by ring
  have hsum_shift : Summable (fun n : ℕ ↦ (n : ℝ) * (posGeomPMF hβ0 hβ1 n).toReal) := by
    rw [← summable_nat_add_iff 1]; refine hcomb.summable.congr fun m ↦ ?_
    rw [posGeomPMF_apply_succ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 m) hβ0.le)]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hsum_shift.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_mul, zero_add]
  refine (tsum_congr fun m ↦ ?_).trans hcomb.tsum_eq
  rw [posGeomPMF_apply_succ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 m) hβ0.le)]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Second moment $E[S^2] = \sum_{n = 0}^\infty n^2 P(S = n) = (2 - \beta) / \beta^2$ of the
positive geometric service distribution ($0 < \beta \le 1$). -/
theorem tsum_posGeomPMF_sq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * (posGeomPMF hβ0 hβ1 n).toReal) = (2 - β) / β ^ 2 := by
  have hq0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hq1 : 1 - β < 1 := by linarith
  have hr : ‖1 - β‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hβne : β ≠ 0 := hβ0.ne'
  have h0 : HasSum (fun m : ℕ ↦ (1 - β) ^ m) (1 / β) := by
    simpa [one_div, sub_sub_cancel] using hasSum_geometric_of_lt_one hq0 hq1
  have h1 : HasSum (fun m : ℕ ↦ (m : ℝ) * (1 - β) ^ m) ((1 - β) / β ^ 2) := by
    simpa [sub_sub_cancel, sq] using hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hs : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * (1 - β) ^ m) := by
    simpa [Nat.cast_pow] using summable_pow_mul_geometric_of_norm_lt_one 2 hr
  set S2 := ∑' m : ℕ, (m : ℝ) ^ 2 * (1 - β) ^ m
  have hshift : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * (1 - β) ^ (k + 1)) S2 := by
    have hts : S2 = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - β) ^ (k + 1) := by
      dsimp [S2]; rw [hs.tsum_eq_zero_add]; simp
    rw [hts]; exact ((summable_nat_add_iff 1).mpr hs).hasSum.congr_fun fun k ↦ by
      simp only [Nat.cast_add, Nat.cast_one]
  have hexp : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * (1 - β) ^ (k + 1))
      ((1 - β) * (S2 + 2 * ((1 - β) / β ^ 2) + 1 / β)) :=
    (((hs.hasSum.add (h1.mul_left 2)).add h0).mul_left (1 - β)).congr_fun fun k ↦ by
      rw [pow_succ]; ring
  have hlin : β * S2 = (1 - β) * (2 * ((1 - β) / β ^ 2) + 1 / β) := by
    have := hshift.unique hexp; linarith
  have h2 : HasSum (fun m : ℕ ↦ (m : ℝ) ^ 2 * (1 - β) ^ m) ((1 - β) * (2 - β) / β ^ 3) := by
    have hS2 : S2 = (1 - β) * (2 - β) / β ^ 3 := by
      rw [← mul_div_cancel_left₀ S2 hβne, hlin]; field_simp [hβne]; ring
    exact hS2 ▸ hs.hasSum
  have hcomb : HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * ((1 - β) ^ m * β)) ((2 - β) / β ^ 2) := by
    rw [← show (((1 - β) * (2 - β) / β ^ 3 + 2 * ((1 - β) / β ^ 2)) + 1 / β) * β =
        (2 - β) / β ^ 2 by field_simp [hβne]; ring]
    exact (((h2.add (h1.mul_left 2)).add h0).mul_right β).congr_fun fun m ↦ by ring
  have hsum_shift : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (posGeomPMF hβ0 hβ1 n).toReal) := by
    rw [← summable_nat_add_iff 1]; refine hcomb.summable.congr fun m ↦ ?_
    rw [posGeomPMF_apply_succ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 m) hβ0.le)]
    simp only [Nat.cast_add, Nat.cast_one]
  rw [hsum_shift.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add]
  refine (tsum_congr fun m ↦ ?_).trans hcomb.tsum_eq
  rw [posGeomPMF_apply_succ, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 m) hβ0.le)]
  simp only [Nat.cast_add, Nat.cast_one]

/-- In a stable `B/Geom/1` queue ($0 < \alpha < \beta < 1$), the sub-coherent mean queue length
$L^R = L^C = \frac{\alpha(1 - \beta)}{\beta - \alpha}$ strictly differs from $\lambda W =
\alpha \frac{1 - \alpha}{\beta - \alpha}$ by $-\alpha$. -/
theorem bGeom1_motivation_discrepancy {α β : ℝ} (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    0 < α * (1 - β) / (β - α) ∧
      α * (1 - β) / (β - α) ≠ α * ((1 - α) / (β - α)) ∧
      α * (1 - β) / (β - α) = α * ((1 - α) / (β - α) - 1) := by
  have hden : 0 < β - α := sub_pos.mpr hαβ
  have hdiff : α * (1 - β) / (β - α) = α * ((1 - α) / (β - α) - 1) := by
    field_simp [hden.ne']; ring
  refine ⟨div_pos (mul_pos hα0 (sub_pos.mpr hβ1)) hden, ?_, hdiff⟩
  rw [hdiff]; intro heq; exact hα0.ne' (by linarith)

/-- When customer $k$ with unit service $S_k = 1$ arrives at an idle server at slot $\tau$
($A_k = \tau, D_k = \tau + 1, W_k = 1$), slot-edge (`randomObserver`) observation gives `1` for
`lasIA`, `laDF`, and `laAF`, `0` for `eas`, and `2` for `lasDA`. -/
theorem example1_unit_service_slot_edges (τ k : ℕ) :
    let A : ℕ → ℕ := fun _ ↦ τ
    let D : ℕ → ℕ := fun _ ↦ τ + 1
    discreteSojournTime A D k = 1 ∧
      observedSojournTime .lasIA .randomObserver A D k = 1 ∧
      observedSojournTime .eas .randomObserver A D k = 0 ∧
      observedSojournTime .lasDA .randomObserver A D k = 2 ∧
      observedSojournTime .laDF .randomObserver A D k = 1 ∧
      observedSojournTime .laAF .randomObserver A D k = 1 := by
  intro A D
  have hk : A k + 1 ≤ D k := le_rfl
  have hW : discreteSojournTime A D k = 1 := by rw [discreteSojournTime_def]; simp [A, D]
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [observedSojournTime_eval _ _ hk, hW]; dsimp [classifyRegime, windowMode]; norm_num)

/-- In an infinite-server $G/G/\infty$ model where customer $0$ arrives at $\tau = 1$ with service
time $S_1 \ge 1$ ($D_0 = 1 + S_1$), slot-edge observation gives $S_1$ for `lasIA`/`laAF`/`laDF`,
$S_1 - 1$ for `eas`, and $S_1 + 1$ for `lasDA`; slot-center observation gives $S_1$ for all rules
except `lasIA` ($S_1 - 1$). -/
theorem example2_infinite_server_waiting_time {S₁ : ℕ} (hS₁ : 1 ≤ S₁) :
    let A : ℕ → ℕ := fun _ ↦ 1
    let D : ℕ → ℕ := fun _ ↦ 1 + S₁
    (∀ sr, sr ≠ .eas → sr ≠ .lasDA →
      observedSojournTime sr .randomObserver A D 0 = (S₁ : ℝ)) ∧
    observedSojournTime .eas .randomObserver A D 0 = (S₁ : ℝ) - 1 ∧
    observedSojournTime .lasDA .randomObserver A D 0 = (S₁ : ℝ) + 1 ∧
    (∀ sr, sr ≠ .lasIA → observedSojournTime sr .outsideObserver A D 0 = (S₁ : ℝ)) ∧
    observedSojournTime .lasIA .outsideObserver A D 0 = (S₁ : ℝ) - 1 := by
  intro A D
  have hk : A 0 + 1 ≤ D 0 := by dsimp [A, D]; omega
  have hW : discreteSojournTime A D 0 = S₁ := by dsimp [discreteSojournTime_def, A, D]; omega
  refine ⟨fun sr h1 h2 ↦ ?_, ?_, ?_, fun sr h1 ↦ ?_, ?_⟩
  · rw [observedSojournTime_eval sr .randomObserver hk, hW]
    rcases sr <;> [exact absurd rfl h1; rfl; exact absurd rfl h2; rfl; rfl]
  · rw [observedSojournTime_eval .eas .randomObserver hk, hW]; rfl
  · rw [observedSojournTime_eval .lasDA .randomObserver hk, hW]; rfl
  · rw [observedSojournTime_eval sr .outsideObserver hk, hW]
    rcases sr <;> [rfl; exact absurd rfl h1; rfl; rfl; rfl]
  · rw [observedSojournTime_eval .lasIA .outsideObserver hk, hW]; rfl

/-- Two-arrival single-server busy period with arrivals at $1, 3$ and service times $5, 4$
(departures at $6, 10$, repeating every $10$ slots): on $\{0, \dots, 10\}$, the actual busy time is
$9$, while observed busy slots equal $9$ except `eas` ($8$) and `lasDA` ($10$) at slot edges, and
`lasIA` ($8$) at slot centers. -/
theorem example3_two_arrival_busy_period :
    let A : ℕ → ℕ := fun k ↦ 10 * (k / 2) + if k % 2 = 0 then 1 else 3
    let D : ℕ → ℕ := fun k ↦ 10 * (k / 2) + if k % 2 = 0 then 6 else 10
    let obsBusy (sr : SchedulingRule) (ep : ObservationEpoch) : ℕ :=
      #{τ ∈ Finset.Icc 0 10 | 1 ≤ observedQueueLength sr ep A D τ}
    #{τ ∈ Finset.Icc 1 10 | 1 ≤ discreteQueueLength A D τ} = 9 ∧
      obsBusy .lasIA .randomObserver = 9 ∧
      obsBusy .laAF .randomObserver = 9 ∧
      obsBusy .laDF .randomObserver = 9 ∧
      obsBusy .eas .randomObserver = 8 ∧
      obsBusy .lasDA .randomObserver = 10 ∧
      (∀ sr, sr ≠ .lasIA → obsBusy sr .outsideObserver = 9) ∧
      obsBusy .lasIA .outsideObserver = 8 := by
  intro A D obsBusy
  have hA : Tendsto A atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨2 * M, fun k hk ↦ ?_⟩
    dsimp [A]; split_ifs <;> omega
  have hAD : ∀ k, A k + 1 ≤ D k := fun k ↦ by dsimp [A, D]; split_ifs <;> omega
  have hact_mem : ∀ τ ∈ Finset.Icc 1 10, 1 ≤ discreteQueueLength A D τ ↔ τ ∈ Finset.Icc 2 10 := by
    intro τ hτ; rw [discreteQueueLength_def, Finset.one_le_card]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hτ2 ↦ ?_⟩
    · rw [mem_discreteQueueSet_iff hA] at hk; rw [Finset.mem_Icc] at hτ ⊢
      have : 1 < τ := by
        by_contra hle; replace hle : τ = 1 := by omega
        subst hle; dsimp [A] at hk; split_ifs at hk <;> omega
      omega
    · rw [Finset.mem_Icc] at hτ2; by_cases h6 : τ ≤ 6
      · exact ⟨0, (mem_discreteQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
      · exact ⟨1, (mem_discreteQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
  have hleft_mem : ∀ τ ∈ Finset.Icc 0 10,
      1 ≤ discreteLeftQueueLength A D τ ↔ τ ∈ Finset.Icc 1 9 := by
    intro τ hτ; rw [discreteLeftQueueLength_def, Finset.one_le_card]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hτ1 ↦ ?_⟩
    · rw [mem_discreteLeftQueueSet_iff hA] at hk; rw [Finset.mem_Icc] at hτ ⊢
      dsimp [A, D] at hk; split_ifs at hk <;> omega
    · rw [Finset.mem_Icc] at hτ1; by_cases h5 : τ ≤ 5
      · exact ⟨0, (mem_discreteLeftQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
      · exact ⟨1, (mem_discreteLeftQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
  have hsub_mem : ∀ τ ∈ Finset.Icc 0 10,
      1 ≤ discreteQueueLength A (fun k ↦ D k - 1) τ ↔ τ ∈ Finset.Icc 2 9 := by
    intro τ hτ; rw [discreteQueueLength_def, Finset.one_le_card]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hτ2 ↦ ?_⟩
    · rw [mem_discreteQueueSet_iff hA] at hk; rw [Finset.mem_Icc] at hτ ⊢
      dsimp [A, D] at hk; split_ifs at hk <;> omega
    · rw [Finset.mem_Icc] at hτ2; by_cases h5 : τ ≤ 5
      · exact ⟨0, (mem_discreteQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
      · exact ⟨1, (mem_discreteQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
  have hsup_mem : ∀ τ ∈ Finset.Icc 0 10,
      1 ≤ discreteLeftQueueLength A (fun k ↦ D k + 1) τ ↔ τ ∈ Finset.Icc 1 10 := by
    intro τ hτ; rw [discreteLeftQueueLength_def, Finset.one_le_card]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hτ1 ↦ ?_⟩
    · rw [mem_discreteLeftQueueSet_iff hA] at hk; rw [Finset.mem_Icc] at hτ ⊢
      dsimp [A, D] at hk; split_ifs at hk <;> omega
    · rw [Finset.mem_Icc] at hτ1; by_cases h6 : τ ≤ 6
      · exact ⟨0, (mem_discreteLeftQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
      · exact ⟨1, (mem_discreteLeftQueueSet_iff hA).mpr (by dsimp [A, D]; omega)⟩
  have hact_zero : discreteQueueLength A D 0 = 0 := discreteQueueLength_zero A D
  have heval_cR : ∀ sr ep, windowMode sr ep = .coherentRight → obsBusy sr ep = 9 :=
      fun sr ep hm ↦ by
    dsimp [obsBusy]
    have hfilt : {τ ∈ Finset.Icc 0 10 | 1 ≤ observedQueueLength sr ep A D τ} = Finset.Icc 2 10 := by
      ext τ; simp only [Finset.mem_filter]; refine ⟨fun ⟨hτ, hge⟩ ↦ ?_, fun hτ2 ↦ ?_⟩
      · rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast] at hge
        have hτ1 : τ ∈ Finset.Icc 1 10 := by
          rw [Finset.mem_Icc] at hτ ⊢
          rcases Nat.eq_zero_or_pos τ with rfl | _ <;> [rw [hact_zero] at hge; skip] <;> omega
        exact (hact_mem τ hτ1).mp hge
      · have hτ1 : τ ∈ Finset.Icc 1 10 := Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hτ2).1; omega, (Finset.mem_Icc.mp hτ2).2⟩
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hτ2).2⟩, ?_⟩
        rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast]
        exact (hact_mem τ hτ1).mpr hτ2
    rw [hfilt]; decide
  have heval_cL : ∀ sr ep, windowMode sr ep = .coherentLeft → obsBusy sr ep = 9 := fun sr ep hm ↦ by
    dsimp [obsBusy]
    have hfilt : {τ ∈ Finset.Icc 0 10 | 1 ≤ observedQueueLength sr ep A D τ} = Finset.Icc 1 9 := by
      ext τ; simp only [Finset.mem_filter]; refine ⟨fun ⟨hτ, hge⟩ ↦ ?_, fun hτ1 ↦ ?_⟩
      · rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast] at hge
        exact (hleft_mem τ hτ).mp hge
      · have hτ0 : τ ∈ Finset.Icc 0 10 :=
          Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hτ1).2; omega⟩
        refine ⟨hτ0, ?_⟩
        rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast]
        exact (hleft_mem τ hτ0).mpr hτ1
    rw [hfilt]; decide
  have heval_sR : ∀ sr ep, windowMode sr ep = .subRight → obsBusy sr ep = 8 := fun sr ep hm ↦ by
    dsimp [obsBusy]
    have hfilt : {τ ∈ Finset.Icc 0 10 | 1 ≤ observedQueueLength sr ep A D τ} = Finset.Icc 2 9 := by
      ext τ; simp only [Finset.mem_filter]; refine ⟨fun ⟨hτ, hge⟩ ↦ ?_, fun hτ2 ↦ ?_⟩
      · rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast] at hge
        exact (hsub_mem τ hτ).mp hge
      · have hτ0 : τ ∈ Finset.Icc 0 10 :=
          Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hτ2).2; omega⟩
        refine ⟨hτ0, ?_⟩
        rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast]
        exact (hsub_mem τ hτ0).mpr hτ2
    rw [hfilt]; decide
  have heval_sup : ∀ sr ep, windowMode sr ep = .superLeft → obsBusy sr ep = 10 := fun sr ep hm ↦ by
    dsimp [obsBusy]
    have hfilt : {τ ∈ Finset.Icc 0 10 | 1 ≤ observedQueueLength sr ep A D τ} = Finset.Icc 1 10 := by
      ext τ; simp only [Finset.mem_filter]; refine ⟨fun ⟨hτ, hge⟩ ↦ ?_, fun hτ1 ↦ ?_⟩
      · rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast] at hge
        exact (hsup_mem τ hτ).mp hge
      · have hτ0 : τ ∈ Finset.Icc 0 10 := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hτ1).2⟩
        refine ⟨hτ0, ?_⟩
        rw [observedQueueLength_eq_canonical sr ep hA hAD τ, hm, Nat.one_le_cast]
        exact (hsup_mem τ hτ0).mpr hτ1
    rw [hfilt]; decide
  have hact_card : #{τ ∈ Finset.Icc 1 10 | 1 ≤ discreteQueueLength A D τ} = 9 := by
    have hfilt : {τ ∈ Finset.Icc 1 10 | 1 ≤ discreteQueueLength A D τ} = Finset.Icc 2 10 := by
      ext τ; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ (hact_mem τ h1).mp h2, fun h2 ↦
        have h1 : τ ∈ Finset.Icc 1 10 :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, (Finset.mem_Icc.mp h2).2⟩
        ⟨h1, (hact_mem τ h1).mpr h2⟩⟩
    rw [hfilt]; decide
  refine ⟨hact_card, heval_cL .lasIA .randomObserver rfl, heval_cL .laAF .randomObserver rfl,
    heval_cL .laDF .randomObserver rfl, heval_sR .eas .randomObserver rfl,
    heval_sup .lasDA .randomObserver rfl, fun sr hne ↦ ?_, heval_sR .lasIA .outsideObserver rfl⟩
  rcases sr <;> [exact heval_cR .eas .outsideObserver rfl; exact absurd rfl hne;
    exact heval_cR .lasDA .outsideObserver rfl; exact heval_cR .laAF .outsideObserver rfl;
    exact heval_cR .laDF .outsideObserver rfl]

/-! ### Observed service times and stationary queue-length distribution -/

/-- Observed service time $\sum_{\tau = 0}^\infty \mathbf{1}\{A''_k < u(\tau) \le D'_k\}$ of
customer $k$ in a non-preemptive queue with queue wait $W^q_k$. -/
noncomputable def observedServiceTime (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq D : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑' τ : ℕ, ({τ : ℕ | scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
    obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 τ

lemma observedServiceTime_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A Wq D : ℕ → ℕ) (k : ℕ) :
    observedServiceTime sr ep A Wq D k =
      ∑' τ : ℕ, ({τ : ℕ | scheduledServiceStart sr A Wq k < obsTime sr ep τ ∧
        obsTime sr ep τ ≤ scheduledDeparture sr D k}).indicator 1 τ := rfl

/-- In any coherent work-conserving non-preemptive discrete-time system where customer $k$ starts
service at $A_k + W^q_k$ and departs at $D_k = A_k + W^q_k + S_k$ with $S_k \ge 1$, the observed
service time equals the actual service requirement $S_k$. -/
theorem observedServiceTime_eq_of_coherent {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A Wq S D : ℕ → ℕ} {k : ℕ}
    (hS : 1 ≤ S k) (hD : D k = A k + Wq k + S k) :
    observedServiceTime sr ep A Wq D k = (S k : ℝ) := by
  have heq : observedServiceTime sr ep A Wq D k =
      observedSojournTime sr ep (fun j ↦ A j + Wq j) D k := rfl
  have hk : (A k + Wq k) + 1 ≤ D k := by omega
  rw [heq, observedSojournTime_eval sr ep hk, hcoh, discreteSojournTime_def, hD]; simp

/-- For every coherent non-preemptive system with $D_k = A_k + W^q_k + S_k$ ($S_k \ge 1$), if the
mean waiting time in queue $W_q$ and mean service time $ES$ exist, then the observed mean waiting
time in system equals $W_q + ES$. -/
theorem mean_sojourn_eq_queue_add_service_of_coherent {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A Wq S D : ℕ → ℕ}
    (hS : ∀ k, 1 ≤ S k) (hD : ∀ k, D k = A k + Wq k + S k) {WqMean ES : ℝ}
    (hWq : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (Wq k : ℝ)) / n) atTop (𝓝 WqMean))
    (hES : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (S k : ℝ)) / n) atTop (𝓝 ES)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, observedSojournTime sr ep A D k) / n)
      atTop (𝓝 (WqMean + ES)) := by
  refine (hWq.add hES).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : A k + 1 ≤ D k := by have := hS k; have := hD k; omega
  rw [observedSojournTime_eval sr ep hk, hcoh, discreteSojournTime_def, hD k]
  rw [show A k + Wq k + S k - A k = Wq k + S k by omega, Nat.cast_add]

/-- Actual total time $Y(n, \tau) = \sum_{j = 1}^\tau \mathbf{1}\{L(j) = n\}$ spent in state $n$
during $(0, \tau]$. -/
noncomputable def actualStateTime (A D : ℕ → ℕ) (n τ : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 τ, ({j : ℕ | discreteQueueLength A D j = n}).indicator (fun _ ↦ (1 : ℝ)) j

lemma actualStateTime_def (A D : ℕ → ℕ) (n τ : ℕ) :
    actualStateTime A D n τ = ∑ j ∈ Finset.Icc 1 τ,
      ({j : ℕ | discreteQueueLength A D j = n}).indicator (fun _ ↦ (1 : ℝ)) j := rfl

/-- Observed total time $Y'(n, \tau) = \sum_{j = 1}^\tau \mathbf{1}\{L^o(u(j)) = n\}$ spent in
state $n$ during $(0, \tau]$. -/
noncomputable def observedStateTime (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (n τ : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 τ,
    ({j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) j

lemma observedStateTime_def (sr : SchedulingRule) (ep : ObservationEpoch)
    (A D : ℕ → ℕ) (n τ : ℕ) :
    observedStateTime sr ep A D n τ = ∑ j ∈ Finset.Icc 1 τ,
      ({j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) j := rfl

/-- Pointwise finite-horizon bound $\lvert Y'(n, \tau) - Y(n, \tau) \rvert \le 1$ across all 17
coherent `(SchedulingRule, ObservationEpoch)` pairs and all $\tau, n \in \mathbb{N}$. -/
theorem abs_observedStateTime_sub_actual_le_one {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) (n τ : ℕ) :
    |observedStateTime sr ep A D n τ - actualStateTime A D n τ| ≤ 1 := by
  let f : ℕ → ℝ := ({k : ℕ | discreteQueueLength A D k = n}).indicator (fun _ ↦ (1 : ℝ))
  have hf_bounds : ∀ k, 0 ≤ f k ∧ f k ≤ 1 := fun k ↦ by
    dsimp [f]; by_cases hk : discreteQueueLength A D k = n
    · rw [Set.indicator_of_mem hk]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem hk]; exact ⟨le_rfl, zero_le_one⟩
  have heq : ∀ j, observedQueueLength sr ep A D j =
      match windowMode sr ep with
      | .coherentRight => (discreteQueueLength A D j : ℝ)
      | .coherentLeft => (discreteQueueLength A D (j + 1) : ℝ)
      | .subRight => (discreteQueueLength A (fun k ↦ D k - 1) j : ℝ)
      | .subLeft => (discreteLeftQueueLength A (fun k ↦ D k - 1) j : ℝ)
      | .superLeft => (discreteLeftQueueLength A (fun k ↦ D k + 1) j : ℝ) := by
    intro j; rw [observedQueueLength_eq_canonical sr ep hA hAD j]
    rcases windowMode sr ep <;> simp [discreteLeftQueueLength_eq_succ]
  rcases hmode : windowMode sr ep with _ | _ | _ | _ | _
  · have hid : observedStateTime sr ep A D n τ = actualStateTime A D n τ := by
      rw [observedStateTime, actualStateTime]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hset : ({j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)} : Set ℕ) =
          {j : ℕ | discreteQueueLength A D j = n} := by ext k; simp [heq k, hmode]
      rw [hset]
    rw [hid, sub_self, abs_zero]; exact zero_le_one
  · rcases τ with _ | m
    · simp [observedStateTime, actualStateTime]
    · have hobs :
          observedStateTime sr ep A D n (m + 1) = ∑ j ∈ Finset.Icc 1 (m + 1), f (j + 1) := by
        rw [observedStateTime]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [f]
        have hmem_iff : j ∈ {j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)} ↔
            discreteQueueLength A D (j + 1) = n := by
          change observedQueueLength sr ep A D j = (n : ℝ) ↔ _
          rw [heq j, hmode]; dsimp; exact Nat.cast_inj
        by_cases hj : discreteQueueLength A D (j + 1) = n
        · rw [Set.indicator_of_mem (hmem_iff.mpr hj), Set.indicator_of_mem hj]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp hj), Set.indicator_of_notMem hj]
      have hact : actualStateTime A D n (m + 1) = ∑ j ∈ Finset.Icc 1 (m + 1), f j := rfl
      have hshift : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 (k + 1), f (j + 1)) -
          ∑ j ∈ Finset.Icc 1 (k + 1), f j = f (k + 2) - f 1 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_Icc_succ_top (f := fun j ↦ f (j + 1)) (by omega),
            Finset.sum_Icc_succ_top (f := f) (by omega)]; linarith
      rw [hobs, hact, hshift m]
      obtain ⟨h10, h11⟩ := hf_bounds 1; obtain ⟨h20, h21⟩ := hf_bounds (m + 2)
      rw [abs_le]; constructor <;> linarith
  all_goals simp [classifyRegime, hmode] at hcoh

/-- For every coherent discrete-time queueing system, the observed long-run state-$n$ frequency
$\pi'(n) = \lim_{\tau \to \infty} Y'(n, \tau) / \tau$ exists and equals $p$ if and only if the
actual system long-run frequency $\pi(n) = \lim_{\tau \to \infty} Y(n, \tau) / \tau$ exists and
equals $p$. -/
theorem tendsto_observedStateTime_div_iff_of_coherent {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A D : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) (n : ℕ) (p : ℝ) :
    Tendsto (fun τ : ℕ ↦ observedStateTime sr ep A D n τ / τ) atTop (𝓝 p) ↔
      Tendsto (fun τ : ℕ ↦ actualStateTime A D n τ / τ) atTop (𝓝 p) := by
  have hdiff : Tendsto (fun τ : ℕ ↦
      (observedStateTime sr ep A D n τ - actualStateTime A D n τ) / τ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hτ_pos]
    exact div_le_div_of_nonneg_right
      (abs_observedStateTime_sub_actual_le_one hcoh hA hAD n τ) hτ_pos.le
  constructor
  · intro hobs
    have hsub := hobs.sub hdiff; rw [sub_zero] at hsub
    refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ _; ring
  · intro hact
    have hadd := hact.add hdiff; rw [add_zero] at hadd
    refine hadd.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with τ _; ring

/-- Observed busy-cycle start epoch $U'_k$ associated with actual busy-cycle start epoch $U_k \ge 1$
under a coherent regime: $U'_k = U_k$ on `coherentRight` and $U'_k = U_k - 1$ on `coherentLeft`. -/
def observedCycleEpoch (sr : SchedulingRule) (ep : ObservationEpoch) (U : ℕ → ℕ) (k : ℕ) : ℕ :=
  match windowMode sr ep with
  | .coherentLeft => U k - 1
  | _ => U k

lemma observedCycleEpoch_def (sr : SchedulingRule) (ep : ObservationEpoch) (U : ℕ → ℕ) (k : ℕ) :
    observedCycleEpoch sr ep U k =
      match windowMode sr ep with | .coherentLeft => U k - 1 | _ => U k := rfl

/-- For every coherent system and every busy cycle $(U_k, U_{k + 1}]$ with
$1 \le U_k \le U_{k + 1}$, the observed number of visits $C'_k(n)$ to state $n$ over
$(U'_k, U'_{k + 1}]$ equals the actual number of visits $C_k(n)$ over $(U_k, U_{k + 1}]$. -/
theorem coherent_cycle_state_visits_eq {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A D U : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) {k : ℕ} (hU1 : 1 ≤ U k) (hUle : U k ≤ U (k + 1)) (n : ℕ) :
    (∑ j ∈ Finset.Icc (observedCycleEpoch sr ep U k + 1) (observedCycleEpoch sr ep U (k + 1)),
        ({j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) j) =
      ∑ j ∈ Finset.Icc (U k + 1) (U (k + 1)),
        ({j : ℕ | discreteQueueLength A D j = n}).indicator (fun _ ↦ (1 : ℝ)) j := by
  rcases hmode : windowMode sr ep with _ | _ | _ | _ | _
  · simp only [observedCycleEpoch, hmode]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hset : ({j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)} : Set ℕ) =
        {j : ℕ | discreteQueueLength A D j = n} := by
      ext m; change (observedQueueLength sr ep A D m = (n : ℝ)) ↔ discreteQueueLength A D m = n
      rw [observedQueueLength_eq_canonical sr ep hA hAD m, hmode]; dsimp; exact Nat.cast_inj
    rw [hset]
  · simp only [observedCycleEpoch, hmode]
    have hsub1 : U k - 1 + 1 = U k := by omega
    rw [hsub1]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Icc] at hm ⊢; omega,
        by rw [Finset.mem_Icc] at hm; omega⟩) (fun j _ ↦ ?_)
    have hmem_iff : j ∈ {j : ℕ | observedQueueLength sr ep A D j = (n : ℝ)} ↔
        discreteQueueLength A D (j + 1) = n := by
      change observedQueueLength sr ep A D j = (n : ℝ) ↔ _
      rw [observedQueueLength_eq_canonical sr ep hA hAD j, hmode]
      dsimp; rw [discreteLeftQueueLength_eq_succ]; exact Nat.cast_inj
    by_cases hj : discreteQueueLength A D (j + 1) = n
    · rw [Set.indicator_of_mem (hmem_iff.mpr hj), Set.indicator_of_mem hj]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hj), Set.indicator_of_notMem hj]
  all_goals simp [classifyRegime, hmode] at hcoh

private lemma sum_Icc_sub_sum_Icc (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc 1 b, g j) - ∑ j ∈ Finset.Icc 1 a, g j = ∑ j ∈ Finset.Icc (a + 1) b, g j := by
  have haux : ∀ d : ℕ, (∑ j ∈ Finset.Icc 1 (a + d), g j) - ∑ j ∈ Finset.Icc 1 a, g j =
      ∑ j ∈ Finset.Icc (a + 1) (a + d), g j := fun d ↦ by
    induction d with
    | zero => simp
    | succ m ih =>
      rw [show a + (m + 1) = a + m + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ← ih]; ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; exact haux d

/-- Regenerative cycle-ratio stationary distribution identity: along strictly increasing busy-cycle
start epochs $U_k$ ($1 \le U_0 < U_1 < \cdots$) with cycle-start rate
$N_U(\tau) / \tau \to C^{-1}$ ($C > 0$) and per-cycle Cesàro state-$n$ visit average
$\frac{1}{m}\sum_{k < m} (Y(n, U_{k + 1}) - Y(n, U_k)) \to C(n)$, the mean cycle epoch satisfies
$U_k / k \to C$, the observed per-cycle Cesàro visit average $C'(n)$ converges to $C(n)$, and both
actual and coherent observed state-$n$ frequencies converge to $\pi'(n) = \pi(n) = C(n) / C$. -/
theorem coherent_stationary_dist_eq_cycle_ratio {sr : SchedulingRule} {ep : ObservationEpoch}
    (hcoh : classifyRegime sr ep = .coherent) {A D U : ℕ → ℕ} (hA : Tendsto A atTop atTop)
    (hAD : ∀ k, A k + 1 ≤ D k) (hU : StrictMono U) (hU0 : 1 ≤ U 0) {Cn C : ℝ} (hC : 0 < C)
    (n : ℕ) (hrate : Tendsto (fun τ : ℕ ↦ (discreteEventCount U τ : ℝ) / τ) atTop (𝓝 C⁻¹))
    (hvisit : Tendsto (fun m : ℕ ↦
      (∑ k ∈ Finset.range m, (actualStateTime A D n (U (k + 1)) - actualStateTime A D n (U k))) / m)
      atTop (𝓝 Cn)) :
    Tendsto (fun k : ℕ ↦ (U k : ℝ) / k) atTop (𝓝 C) ∧
      Tendsto (fun m : ℕ ↦
        (∑ k ∈ Finset.range m,
          (observedStateTime sr ep A D n (observedCycleEpoch sr ep U (k + 1)) -
            observedStateTime sr ep A D n (observedCycleEpoch sr ep U k))) / m) atTop (𝓝 Cn) ∧
      Tendsto (fun τ : ℕ ↦ actualStateTime A D n τ / τ) atTop (𝓝 (Cn / C)) ∧
      Tendsto (fun τ : ℕ ↦ observedStateTime sr ep A D n τ / τ) atTop (𝓝 (Cn / C)) := by
  have hU_top : Tendsto U atTop atTop := hU.tendsto_atTop
  have hU_mean : Tendsto (fun k : ℕ ↦ (U k : ℝ) / k) atTop (𝓝 C) := by
    simpa [inv_inv] using
      (tendsto_discreteEventCount_div_iff_div hU.monotone hU_top (inv_pos.mpr hC)).mp hrate
  have hcycle_eq : ∀ k : ℕ, observedStateTime sr ep A D n (observedCycleEpoch sr ep U (k + 1)) -
      observedStateTime sr ep A D n (observedCycleEpoch sr ep U k) =
      actualStateTime A D n (U (k + 1)) - actualStateTime A D n (U k) := fun k ↦ by
    have hUk1 : 1 ≤ U k := le_trans hU0 (hU.monotone (Nat.zero_le k))
    have hUle : U k ≤ U (k + 1) := (hU (Nat.lt_succ_self k)).le
    have hUp_le : observedCycleEpoch sr ep U k ≤ observedCycleEpoch sr ep U (k + 1) := by
      rw [observedCycleEpoch_def, observedCycleEpoch_def]
      rcases windowMode sr ep <;> first | exact hUle | exact Nat.sub_le_sub_right hUle 1
    rw [observedStateTime_def, observedStateTime_def, sum_Icc_sub_sum_Icc _ hUp_le,
      actualStateTime_def, actualStateTime_def, sum_Icc_sub_sum_Icc _ hUle]
    exact coherent_cycle_state_visits_eq hcoh hA hAD hUk1 hUle n
  have hUm : Tendsto (fun m : ℕ ↦ actualStateTime A D n (U m) / m) atTop (𝓝 Cn) := by
    have hadd := hvisit.add (tendsto_const_nhds (x := actualStateTime A D n (U 0)).div_atTop
      tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd; refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
    rw [Finset.sum_range_sub (fun k ↦ actualStateTime A D n (U k)) m, sub_div, sub_add_cancel]
  have hM_ge : ∀ K τ : ℕ, U K ≤ τ → K + 1 ≤ discreteEventCount U τ := fun K τ hτ ↦ by
    have hsub : Finset.range (K + 1) ⊆ discreteEventSet U τ := fun k hk ↦
      (mem_discreteEventSet_iff hU_top).mpr <|
        le_trans (hU.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hτ
    simpa [discreteEventCount_def] using Finset.card_le_card hsub
  have hM_top : Tendsto (discreteEventCount U) atTop atTop := Filter.tendsto_atTop.mpr fun K ↦
    Filter.eventually_atTop.mpr ⟨U K, fun τ hτ ↦ le_trans (Nat.le_succ K) (hM_ge K τ hτ)⟩
  have hU_bds : ∀ τ : ℕ, U 0 ≤ τ →
      U (discreteEventCount U τ - 1) ≤ τ ∧ τ < U (discreteEventCount U τ) := fun τ hτ0 ↦ by
    have hM1 : 1 ≤ discreteEventCount U τ := hM_ge 0 τ hτ0
    refine ⟨by_contra fun hgt ↦ ?_, by_contra fun hle ↦ ?_⟩
    · have hsub : discreteEventSet U τ ⊆ Finset.range (discreteEventCount U τ - 1) := fun k hk ↦ by
        rw [Finset.mem_range, ← hU.lt_iff_lt]
        exact lt_of_le_of_lt ((mem_discreteEventSet_iff hU_top).mp hk) (lt_of_not_ge hgt)
      have hcard := Finset.card_le_card hsub
      rw [← discreteEventCount_def, Finset.card_range] at hcard; omega
    · have := hM_ge (discreteEventCount U τ) τ (le_of_not_gt hle); omega
  have hY_mono : Monotone (actualStateTime A D n) := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun j _ _ ↦ by
      by_cases hj : discreteQueueLength A D j = n <;> simp [hj]
  have hhi : Tendsto (fun τ : ℕ ↦ actualStateTime A D n (U (discreteEventCount U τ)) / τ)
      atTop (𝓝 (Cn / C)) := by
    have hmul := (hUm.comp hM_top).mul hrate; rw [← div_eq_mul_inv] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_ge_atTop (U 0)] with τ hτ
    have hM0 : (discreteEventCount U τ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := hM_ge 0 τ hτ; omega)
    simp only [Function.comp_apply]; field_simp [hM0]
  have hlo : Tendsto (fun τ : ℕ ↦ actualStateTime A D n (U (discreteEventCount U τ - 1)) / τ)
      atTop (𝓝 (Cn / C)) := by
    have hMsub_top : Tendsto (fun τ ↦ discreteEventCount U τ - 1) atTop atTop :=
      Filter.tendsto_atTop.mpr fun K ↦
        Filter.eventually_atTop.mpr ⟨U (K + 1), fun τ hτ ↦ by have := hM_ge (K + 1) τ hτ; omega⟩
    have hrat1 : Tendsto (fun τ : ℕ ↦
        ((discreteEventCount U τ - 1 : ℕ) : ℝ) / (discreteEventCount U τ : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / (m : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine (h1.comp hM_top).congr' ?_; filter_upwards [eventually_ge_atTop (U 0)] with τ hτ
      have hM1 : 1 ≤ discreteEventCount U τ := hM_ge 0 τ hτ
      have hM0 : (discreteEventCount U τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply, Nat.cast_sub hM1, Nat.cast_one]; field_simp [hM0]
    have hmul := ((hUm.comp hMsub_top).mul hrat1).mul hrate
    rw [mul_one, ← div_eq_mul_inv] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (U 1)] with τ hτ
    have hM2 : 2 ≤ discreteEventCount U τ := hM_ge 1 τ hτ
    have hM0 : (discreteEventCount U τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMs0 : ((discreteEventCount U τ - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply]; field_simp [hM0, hMs0]
  have hact : Tendsto (fun τ : ℕ ↦ actualStateTime A D n τ / τ) atTop (𝓝 (Cn / C)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (U 0)] with τ hτ
      exact div_le_div_of_nonneg_right (hY_mono (hU_bds τ hτ).1) (Nat.cast_nonneg τ)
    · filter_upwards [eventually_ge_atTop (U 0)] with τ hτ
      exact div_le_div_of_nonneg_right (hY_mono (hU_bds τ hτ).2.le) (Nat.cast_nonneg τ)
  exact ⟨hU_mean, by simpa only [hcycle_eq] using hvisit, hact,
    (tendsto_observedStateTime_div_iff_of_coherent hcoh hA hAD n (Cn / C)).mpr hact⟩

end Papers.arxiv_2509_01696
