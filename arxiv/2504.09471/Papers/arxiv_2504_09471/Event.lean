module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Execution Status, Timestamps, Composite Events, and Undetermined-Interval Events

This module formalizes the foundational event model: execution statuses (`unstarted`, `running`,
`finished`), starting and ending timestamps, uniqueness, ordering, stability, persistence of
execution status, atomic and composite events, and events with undetermined intervals (`EventStar`).

## Main declarations

- `EventStatus`: the three execution statuses (`unstarted`, `running`, `finished`) with a linear
  order.
- `IsStartTimestamp`, `IsEndTimestamp`: predicates defining the starting and ending timestamps of
  an event timeline `ℝ → EventStatus`.
- `Event`: a real-time event with payload `α`, a monotone status timeline, and bounded running
  phase, proving uniqueness, strict ordering `ts < te`, interval stability, and punctured
  neighborhood persistence.
- `AtomEvent`, `CompEvent`: atomic events (constant indicator on the running interval) and
  composite events with minimum-start and maximum-end timestamps.
- `EventStar`: interval-abstracted events (`Event*`) classified as atomic or composite, together
  with the canonical equivalence with interval-equipped events.

## Source correspondence

- `sections/2event/2_1statusAndTsTe.tex` (arXiv:2504.09471v8): `prop:event.status.persistence`,
  `def:event.startAndEndTS`, `def:event.IntvlTwoTpl`, `prop:event.start.exist`,
  `prop:event.startEndTs.seq`, `prop:event.status.stability`.
- `sections/2event/2_2atomAndCombEvent.tex` (arXiv:2504.09471v8): `def:TSsAndTSeOfCombE`.
- `sections/2event/2_3eventStar.tex` (arXiv:2504.09471v8): `def:eventStar`,
  `def:eventStar.atomic`.
-/

public section

namespace Papers.arxiv_2504_09471

/-- The three execution statuses of an event: `unstarted`, `running`, and `finished`. -/
inductive EventStatus : Type
  | unstarted
  | running
  | finished
  deriving DecidableEq, Repr

namespace EventStatus

/-- Numeric rank of an `EventStatus` (`0`, `1`, `2`), used to define its linear order. -/
def rank : EventStatus → ℕ
  | .unstarted => 0
  | .running => 1
  | .finished => 2

/-- Definitional unfolding of `EventStatus.rank`. -/
lemma rank_def (s : EventStatus) :
    s.rank = match s with | .unstarted => 0 | .running => 1 | .finished => 2 := by
  cases s <;> rfl

@[simp] lemma rank_unstarted : EventStatus.unstarted.rank = 0 := by rfl
@[simp] lemma rank_running : EventStatus.running.rank = 1 := by rfl
@[simp] lemma rank_finished : EventStatus.finished.rank = 2 := by rfl

/-- Injectivity of `EventStatus.rank`. -/
lemma rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp at h ⊢

instance instLinearOrder : LinearOrder EventStatus :=
  LinearOrder.lift' rank rank_injective

@[simp] lemma le_iff_rank_le (a b : EventStatus) : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl
@[simp] lemma lt_iff_rank_lt (a b : EventStatus) : a < b ↔ a.rank < b.rank := Iff.rfl

end EventStatus

section Timestamps

/-- `IsStartTimestamp status t₀` holds when `status t₀ = .running` and `status t = .unstarted`
for all `t < t₀`. -/
def IsStartTimestamp (status : ℝ → EventStatus) (t₀ : ℝ) : Prop :=
  status t₀ = .running ∧ ∀ t < t₀, status t = .unstarted

/-- Definitional unfolding of `IsStartTimestamp`. -/
lemma isStartTimestamp_def (status : ℝ → EventStatus) (t₀ : ℝ) :
    IsStartTimestamp status t₀ ↔ status t₀ = .running ∧ ∀ t < t₀, status t = .unstarted :=
  Iff.rfl

/-- `IsEndTimestamp status t₀'` holds when `status t = .finished` for all `t ≥ t₀'` and `status`
is `.running` on some left punctured neighborhood `(t₀' - ε, t₀')` with `ε > 0`. -/
def IsEndTimestamp (status : ℝ → EventStatus) (t₀' : ℝ) : Prop :=
  (∀ t ≥ t₀', status t = .finished) ∧ ∃ ε > 0, ∀ t ∈ Set.Ioo (t₀' - ε) t₀', status t = .running

/-- Definitional unfolding of `IsEndTimestamp`. -/
lemma isEndTimestamp_def (status : ℝ → EventStatus) (t₀' : ℝ) :
    IsEndTimestamp status t₀' ↔
      (∀ t ≥ t₀', status t = .finished) ∧
        ∃ ε > 0, ∀ t ∈ Set.Ioo (t₀' - ε) t₀', status t = .running :=
  Iff.rfl

/-- Uniqueness of the starting timestamp of a status timeline. -/
theorem isStartTimestamp_unique {status : ℝ → EventStatus} {t₁ t₂ : ℝ}
    (h₁ : IsStartTimestamp status t₁) (h₂ : IsStartTimestamp status t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hrun : status t₁ = .running := h₁.1
    have hun : status t₁ = .unstarted := h₂.2 t₁ hlt
    exact absurd (hrun.symm.trans hun) (by decide)
  · rfl
  · have hrun : status t₂ = .running := h₂.1
    have hun : status t₂ = .unstarted := h₁.2 t₂ hgt
    exact absurd (hrun.symm.trans hun) (by decide)

/-- Uniqueness of the ending timestamp of a status timeline. -/
theorem isEndTimestamp_unique {status : ℝ → EventStatus} {t₁ t₂ : ℝ}
    (h₁ : IsEndTimestamp status t₁) (h₂ : IsEndTimestamp status t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨ε₂, hε₂, hrun₂⟩ := h₂.2
    let t := max t₁ (t₂ - ε₂ / 2)
    have ht_lt : t < t₂ := max_lt hlt (by linarith)
    have ht_gt : t₂ - ε₂ < t := lt_max_of_lt_right (by linarith)
    have hfin : status t = .finished := h₁.1 t (le_max_left _ _)
    have hrun : status t = .running := hrun₂ t ⟨ht_gt, ht_lt⟩
    exact absurd (hfin.symm.trans hrun) (by decide)
  · rfl
  · obtain ⟨ε₁, hε₁, hrun₁⟩ := h₁.2
    let t := max t₂ (t₁ - ε₁ / 2)
    have ht_lt : t < t₁ := max_lt hgt (by linarith)
    have ht_gt : t₁ - ε₁ < t := lt_max_of_lt_right (by linarith)
    have hfin : status t = .finished := h₂.1 t (le_max_left _ _)
    have hrun : status t = .running := hrun₁ t ⟨ht_gt, ht_lt⟩
    exact absurd (hfin.symm.trans hrun) (by decide)

/-- The starting timestamp of any timeline admitting start and end timestamps is strictly less than
its ending timestamp. -/
theorem start_lt_end_of_isTimestamp {status : ℝ → EventStatus} {ts te : ℝ}
    (hs : IsStartTimestamp status ts) (he : IsEndTimestamp status te) : ts < te := by
  obtain ⟨ε, hε, hrun⟩ := he.2
  have hmid : status (te - ε / 2) = .running := hrun (te - ε / 2) ⟨by linarith, by linarith⟩
  have hle : ts ≤ te - ε / 2 := by
    by_contra hlt
    push Not at hlt
    have hun := hs.2 (te - ε / 2) hlt
    exact absurd (hmid.symm.trans hun) (by decide)
  linarith

/-- For a monotone timeline with starting timestamp `ts` and ending timestamp `te`, the status is
`.unstarted` on `(-∞, ts)`, `.running` on `[ts, te)`, and `.finished` on `[te, +∞)`. -/
theorem status_stability_of_monotone {status : ℝ → EventStatus} (hmono : Monotone status)
    {ts te : ℝ} (hs : IsStartTimestamp status ts) (he : IsEndTimestamp status te) :
    (∀ t ∈ Set.Iio ts, status t = .unstarted) ∧
      (∀ t ∈ Set.Ico ts te, status t = .running) ∧
      (∀ t ∈ Set.Ici te, status t = .finished) := by
  refine ⟨fun t ht ↦ hs.2 t ht, ?_, fun t ht ↦ he.1 t ht⟩
  intro t ⟨hts, hte⟩
  obtain ⟨ε, hε, hrun⟩ := he.2
  by_cases ht_near : te - ε < t
  · exact hrun t ⟨ht_near, hte⟩
  · push Not at ht_near
    have h1 : EventStatus.running ≤ status t := hs.1 ▸ hmono hts
    have h2 : status t ≤ .running := by
      have hm := hrun (te - ε / 2) ⟨by linarith, by linarith⟩
      exact hm ▸ hmono (by linarith)
    exact le_antisymm h2 h1

/-- Persistence of execution status: at every timestamp `t₀`, there exists `ε > 0` such that the
status agrees with `status t₀` on either the left punctured neighborhood `(t₀ - ε, t₀)` or the
right punctured neighborhood `(t₀, t₀ + ε)`. -/
theorem status_persistence_of_stability {status : ℝ → EventStatus} {ts te : ℝ} (_hst : ts < te)
    (hun : ∀ t ∈ Set.Iio ts, status t = .unstarted)
    (hrun : ∀ t ∈ Set.Ico ts te, status t = .running)
    (hfin : ∀ t ∈ Set.Ici te, status t = .finished) (t₀ : ℝ) :
    ∃ ε > 0,
      (∀ t ∈ Set.Ioo (t₀ - ε) t₀, status t = status t₀) ∨
        (∀ t ∈ Set.Ioo t₀ (t₀ + ε), status t = status t₀) := by
  rcases lt_or_ge t₀ ts with hlt | hge
  · refine ⟨1, zero_lt_one, Or.inl fun t ht ↦ ?_⟩
    rw [hun t (ht.2.trans hlt), hun t₀ hlt]
  · rcases lt_or_ge t₀ te with hlt_te | hge_te
    · refine ⟨te - t₀, sub_pos.mpr hlt_te, Or.inr fun t ht ↦ ?_⟩
      have ht_mem : t ∈ Set.Ico ts te := ⟨hge.trans ht.1.le, by linarith [ht.2]⟩
      rw [hrun t ht_mem, hrun t₀ ⟨hge, hlt_te⟩]
    · refine ⟨1, zero_lt_one, Or.inr fun t ht ↦ ?_⟩
      rw [hfin t (hge_te.trans ht.1.le), hfin t₀ hge_te]

end Timestamps

/-- An event with non-temporal attributes `payload : α`, a monotone status timeline
`status : ℝ → EventStatus`, and bounded starting and ending timestamps. -/
@[ext]
structure Event (α : Type*) where
  /-- Non-temporal payload (subject, spatial location, and other attributes). -/
  payload : α
  /-- Execution status at each real timestamp. -/
  status : ℝ → EventStatus
  /-- Monotonicity of execution status over time. -/
  status_monotone : Monotone status
  /-- Existence of a starting timestamp. -/
  exists_start : ∃ t, IsStartTimestamp status t
  /-- Existence of an ending timestamp. -/
  exists_end : ∃ t, IsEndTimestamp status t

namespace Event

section BasicAPI

variable {α : Type*} (e : Event α)

/-- The canonical starting timestamp of `e`. -/
noncomputable def startTimestamp : ℝ := Classical.choose e.exists_start

/-- The canonical ending timestamp of `e`. -/
noncomputable def endTimestamp : ℝ := Classical.choose e.exists_end

/-- `e.startTimestamp` satisfies `IsStartTimestamp e.status`. -/
lemma startTimestamp_spec : IsStartTimestamp e.status e.startTimestamp :=
  Classical.choose_spec e.exists_start

/-- `e.endTimestamp` satisfies `IsEndTimestamp e.status`. -/
lemma endTimestamp_spec : IsEndTimestamp e.status e.endTimestamp :=
  Classical.choose_spec e.exists_end

/-- Any starting timestamp of `e.status` equals `e.startTimestamp`. -/
theorem startTimestamp_eq_of_isStart {t : ℝ} (ht : IsStartTimestamp e.status t) :
    t = e.startTimestamp :=
  isStartTimestamp_unique ht e.startTimestamp_spec

/-- Any ending timestamp of `e.status` equals `e.endTimestamp`. -/
theorem endTimestamp_eq_of_isEnd {t : ℝ} (ht : IsEndTimestamp e.status t) :
    t = e.endTimestamp :=
  isEndTimestamp_unique ht e.endTimestamp_spec

/-- The interval 2-tuple `(ts, te)` of `e`. -/
noncomputable def intervalTuple : ℝ × ℝ := (e.startTimestamp, e.endTimestamp)

/-- Definitional unfolding of `Event.intervalTuple`. -/
lemma intervalTuple_def : e.intervalTuple = (e.startTimestamp, e.endTimestamp) := by rfl

/-- The half-open execution interval `[ts, te)` of `e`. -/
noncomputable def intervalSet : Set ℝ := Set.Ico e.startTimestamp e.endTimestamp

/-- Definitional unfolding of `Event.intervalSet`. -/
lemma intervalSet_def : e.intervalSet = Set.Ico e.startTimestamp e.endTimestamp := by rfl

/-- The starting timestamp of `e` is strictly less than its ending timestamp. -/
theorem startTimestamp_lt_endTimestamp : e.startTimestamp < e.endTimestamp :=
  start_lt_end_of_isTimestamp e.startTimestamp_spec e.endTimestamp_spec

/-- Stability of `e`'s execution status on `(-∞, ts)`, `[ts, te)`, and `[te, +∞)`. -/
theorem status_stability :
    (∀ t ∈ Set.Iio e.startTimestamp, e.status t = .unstarted) ∧
      (∀ t ∈ e.intervalSet, e.status t = .running) ∧
      (∀ t ∈ Set.Ici e.endTimestamp, e.status t = .finished) :=
  status_stability_of_monotone e.status_monotone e.startTimestamp_spec e.endTimestamp_spec

/-- Persistence of `e`'s execution status at every timestamp `t₀`. -/
theorem status_persistence (t₀ : ℝ) :
    ∃ ε > 0,
      (∀ t ∈ Set.Ioo (t₀ - ε) t₀, e.status t = e.status t₀) ∨
        (∀ t ∈ Set.Ioo t₀ (t₀ + ε), e.status t = e.status t₀) :=
  let ⟨hun, hrun, hfin⟩ := e.status_stability
  status_persistence_of_stability e.startTimestamp_lt_endTimestamp hun hrun hfin t₀

end BasicAPI

section Constructor

/-- Canonical piecewise status function equal to `.unstarted` on `(-∞, ts)`, `.running` on
`[ts, te)`, and `.finished` on `[te, +∞)`. -/
noncomputable def piecewiseStatus (ts te t : ℝ) : EventStatus :=
  if t < ts then .unstarted else if t < te then .running else .finished

/-- Definitional unfolding of `piecewiseStatus`. -/
lemma piecewiseStatus_def (ts te t : ℝ) :
    piecewiseStatus ts te t =
      if t < ts then .unstarted else if t < te then .running else .finished := by rfl

/-- Every event's status timeline coincides with `piecewiseStatus` at its start and end
timestamps. -/
theorem status_eq_piecewiseStatus {α : Type*} (e : Event α) :
    e.status = piecewiseStatus e.startTimestamp e.endTimestamp := by
  ext t
  obtain ⟨hun, hrun, hfin⟩ := e.status_stability
  simp only [piecewiseStatus_def]
  split_ifs with h1 h2
  · exact hun t h1
  · exact hrun t ⟨not_lt.mp h1, h2⟩
  · exact hfin t (not_lt.mp h2)

/-- Monotonicity of `piecewiseStatus`. -/
lemma monotone_piecewiseStatus (ts te : ℝ) :
    Monotone (piecewiseStatus ts te) := by
  intro a b hab
  simp only [piecewiseStatus_def]
  split_ifs with ha1 ha2 hb1 hb2 <;> simp_all <;> linarith

/-- Construct an `Event α` from a payload and strict timestamp bounds `ts < te`. -/
noncomputable def ofBounds {α : Type*} (payload : α) (ts te : ℝ) (hst : ts < te) : Event α where
  payload := payload
  status := piecewiseStatus ts te
  status_monotone := monotone_piecewiseStatus ts te
  exists_start := ⟨ts, by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simp [piecewiseStatus_def, hst]
    · simp [piecewiseStatus_def, ht]⟩
  exists_end := ⟨te, by
    refine ⟨fun t ht ↦ ?_, te - ts, sub_pos.mpr hst, fun t ht ↦ ?_⟩
    · have h1 : ¬ t < ts := not_lt.mpr (hst.le.trans ht)
      have h2 : ¬ t < te := not_lt.mpr ht
      simp [piecewiseStatus_def, h1, h2]
    · have h1 : ¬ t < ts := not_lt.mpr (by linarith [ht.1])
      simp [piecewiseStatus_def, h1, ht.2]⟩

@[simp] lemma ofBounds_payload {α : Type*} (payload : α) (ts te : ℝ) (hst : ts < te) :
    (ofBounds payload ts te hst).payload = payload := by rfl

@[simp] lemma ofBounds_startTimestamp {α : Type*} (payload : α) (ts te : ℝ) (hst : ts < te) :
    (ofBounds payload ts te hst).startTimestamp = ts := by
  symm
  apply Event.startTimestamp_eq_of_isStart
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simp [ofBounds, piecewiseStatus_def, hst]
  · simp [ofBounds, piecewiseStatus_def, ht]

@[simp] lemma ofBounds_endTimestamp {α : Type*} (payload : α) (ts te : ℝ) (hst : ts < te) :
    (ofBounds payload ts te hst).endTimestamp = te := by
  symm
  apply Event.endTimestamp_eq_of_isEnd
  refine ⟨fun t ht ↦ ?_, te - ts, sub_pos.mpr hst, fun t ht ↦ ?_⟩
  · have h1 : ¬ t < ts := not_lt.mpr (hst.le.trans ht)
    have h2 : ¬ t < te := not_lt.mpr ht
    simp [ofBounds, piecewiseStatus_def, h1, h2]
  · have h1 : ¬ t < ts := not_lt.mpr (by linarith [ht.1])
    simp [ofBounds, piecewiseStatus_def, h1, ht.2]

@[simp] lemma ofBounds_intervalTuple {α : Type*} (payload : α) (ts te : ℝ) (hst : ts < te) :
    (ofBounds payload ts te hst).intervalTuple = (ts, te) := by
  simp [intervalTuple_def]

/-- Reconstruction of any `Event` via `Event.ofBounds` at its canonical timestamps. -/
theorem eq_ofBounds {α : Type*} (e : Event α) :
    e = ofBounds e.payload e.startTimestamp e.endTimestamp e.startTimestamp_lt_endTimestamp := by
  ext t
  · rfl
  · exact congrFun e.status_eq_piecewiseStatus t

end Constructor

end Event

section AtomicAndComposite

/-- An atomic event with respect to a quantifiable indicator `indicator : ℝ → ι` that stays
constant throughout the running interval `[ts, te)`. -/
structure AtomEvent (α : Type*) (ι : Type*) where
  /-- Underlying event. -/
  event : Event α
  /-- Quantifiable indicator over time. -/
  indicator : ℝ → ι
  /-- Invariance of `indicator` on the running interval of `event`. -/
  indicator_const : ∀ t₁ ∈ event.intervalSet, ∀ t₂ ∈ event.intervalSet,
    indicator t₁ = indicator t₂

/-- A composite event consisting of a nonempty finite family of `n` sub-events (`0 < n`). -/
structure CompEvent (α : Type*) (n : ℕ) where
  /-- Nonemptiness of the sub-event family. -/
  pos : 0 < n
  /-- The family of constituent sub-events. -/
  subEvents : Fin n → Event α

namespace CompEvent

section CompEventAPI

/-- Witness that `Finset.univ : Finset (Fin n)` is nonempty. -/
lemma univ_nonempty {α : Type*} {n : ℕ} (ce : CompEvent α n) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, ce.pos⟩, Finset.mem_univ _⟩

variable {α : Type*} {n : ℕ} (ce : CompEvent α n)

/-- Minimum starting timestamp of all sub-events of a composite event. -/
@[expose] noncomputable def compStartTimestamp : ℝ :=
  Finset.univ.inf' ce.univ_nonempty (fun i ↦ (ce.subEvents i).startTimestamp)

/-- Definitional unfolding of `CompEvent.compStartTimestamp`. -/
lemma compStartTimestamp_def :
    ce.compStartTimestamp =
      Finset.univ.inf' ce.univ_nonempty (fun i ↦ (ce.subEvents i).startTimestamp) := by rfl

/-- Maximum ending timestamp of all sub-events of a composite event. -/
@[expose] noncomputable def compEndTimestamp : ℝ :=
  Finset.univ.sup' ce.univ_nonempty (fun i ↦ (ce.subEvents i).endTimestamp)

/-- Definitional unfolding of `CompEvent.compEndTimestamp`. -/
lemma compEndTimestamp_def :
    ce.compEndTimestamp =
      Finset.univ.sup' ce.univ_nonempty (fun i ↦ (ce.subEvents i).endTimestamp) := by rfl

/-- The composite starting timestamp is strictly less than the composite ending timestamp. -/
theorem compStartTimestamp_lt_compEndTimestamp :
    ce.compStartTimestamp < ce.compEndTimestamp := by
  let i₀ : Fin n := ⟨0, ce.pos⟩
  have h1 : ce.compStartTimestamp ≤ (ce.subEvents i₀).startTimestamp :=
    Finset.inf'_le (fun i ↦ (ce.subEvents i).startTimestamp) (Finset.mem_univ i₀)
  have h2 : (ce.subEvents i₀).startTimestamp < (ce.subEvents i₀).endTimestamp :=
    (ce.subEvents i₀).startTimestamp_lt_endTimestamp
  have h3 : (ce.subEvents i₀).endTimestamp ≤ ce.compEndTimestamp :=
    Finset.le_sup' (fun i ↦ (ce.subEvents i).endTimestamp) (Finset.mem_univ i₀)
  linarith

/-- Realize a composite event as an `Event (Fin n → α)` whose interval is
`[compStartTimestamp, compEndTimestamp)`. -/
noncomputable def toEvent : Event (Fin n → α) :=
  Event.ofBounds (fun i ↦ (ce.subEvents i).payload)
    ce.compStartTimestamp ce.compEndTimestamp ce.compStartTimestamp_lt_compEndTimestamp

@[simp] lemma toEvent_startTimestamp : ce.toEvent.startTimestamp = ce.compStartTimestamp :=
  Event.ofBounds_startTimestamp _ _ _ _

@[simp] lemma toEvent_endTimestamp : ce.toEvent.endTimestamp = ce.compEndTimestamp :=
  Event.ofBounds_endTimestamp _ _ _ _

end CompEventAPI

end CompEvent

end AtomicAndComposite

section UndeterminedInterval

/-- Classification of an event (or `Event*`) as atomic or composite. -/
inductive EventKind : Type
  | atomic
  | composite
  deriving DecidableEq, Repr

/-- An event with undetermined interval (`Event*`), preserving non-temporal attributes `payload`
and atomic/composite classification `kind` while variabilizing the time interval. -/
@[ext]
structure EventStar (α : Type*) where
  /-- Non-temporal event attributes (subject, spatial location, etc.). -/
  payload : α
  /-- Whether this `Event*` maps to an atomic or composite event. -/
  kind : EventKind
  deriving DecidableEq, Repr

/-- Predicate identifying an atomic `Event*`. -/
def EventStar.IsAtomic {α : Type*} (e : EventStar α) : Prop :=
  e.kind = .atomic

/-- Definitional unfolding of `EventStar.IsAtomic`. -/
@[simp] lemma EventStar.isAtomic_iff {α : Type*} (e : EventStar α) :
    e.IsAtomic ↔ e.kind = .atomic := by rfl

/-- Predicate identifying a composite `Event*`. -/
def EventStar.IsComposite {α : Type*} (e : EventStar α) : Prop :=
  e.kind = .composite

/-- Definitional unfolding of `EventStar.IsComposite`. -/
@[simp] lemma EventStar.isComposite_iff {α : Type*} (e : EventStar α) :
    e.IsComposite ↔ e.kind = .composite := by rfl

/-- Extract the underlying `EventStar` of an event equipped with an `EventKind`. -/
def Event.toEventStar {α : Type*} (e : Event α) (k : EventKind) : EventStar α :=
  ⟨e.payload, k⟩

/-- Definitional unfolding of `Event.toEventStar`. -/
lemma Event.toEventStar_def {α : Type*} (e : Event α) (k : EventKind) :
    e.toEventStar k = ⟨e.payload, k⟩ := by rfl

/-- Assign a fixed interval `(ts, te)` (`ts < te`) to an `EventStar` to obtain a concrete `Event`
with its `EventKind`. -/
noncomputable def EventStar.instantiate {α : Type*} (es : EventStar α) (ts te : ℝ) (hst : ts < te) :
    Event α × EventKind :=
  (Event.ofBounds es.payload ts te hst, es.kind)

/-- Canonical bijection between tagged events `Event α × EventKind` and pairs consisting of an
`EventStar α` together with a strict interval `(ts, te)` (`ts < te`). -/
noncomputable def eventEquivEventStarProdInterval (α : Type*) :
    Event α × EventKind ≃ EventStar α × { p : ℝ × ℝ // p.1 < p.2 } where
  toFun p := (p.1.toEventStar p.2, ⟨p.1.intervalTuple, p.1.startTimestamp_lt_endTimestamp⟩)
  invFun q := (Event.ofBounds q.1.payload q.2.1.1 q.2.1.2 q.2.2, q.1.kind)
  left_inv p := by
    rcases p with ⟨e, k⟩
    ext1
    · exact e.eq_ofBounds.symm
    · rfl
  right_inv q := by
    rcases q with ⟨⟨payload, k⟩, ⟨⟨ts, te⟩, hst⟩⟩
    ext <;> simp [Event.toEventStar_def, Event.intervalTuple_def]

/-- For any fixed interval `(ts, te)` with `ts < te`, `EventStar α` is in bijection with tagged
events having interval `(ts, te)`. -/
noncomputable def eventStarEquivAtInterval (α : Type*) (ts te : ℝ) (hst : ts < te) :
    EventStar α ≃ { p : Event α × EventKind // p.1.intervalTuple = (ts, te) } where
  toFun es := ⟨(Event.ofBounds es.payload ts te hst, es.kind),
    Event.ofBounds_intervalTuple es.payload ts te hst⟩
  invFun p := ⟨p.1.1.payload, p.1.2⟩
  left_inv es := by cases es; rfl
  right_inv p := by
    obtain ⟨⟨e, k⟩, he⟩ := p
    apply Subtype.ext
    have hts : e.startTimestamp = ts := by
      simpa [Event.intervalTuple_def] using congrArg Prod.fst he
    have hte : e.endTimestamp = te := by
      simpa [Event.intervalTuple_def] using congrArg Prod.snd he
    dsimp only
    ext1
    · ext x
      · rfl
      · simp [Event.ofBounds, e.status_eq_piecewiseStatus, hts, hte]
    · rfl

/-- Concrete paper-submission event witness (`[1764583200, 1764590400)`). -/
noncomputable def drPaperEvent : Event String :=
  Event.ofBounds "DrPaperSubmission" 1764583200 1764590400 (by norm_num)

/-- Concrete atomic `EventStar` corresponding to `drPaperEvent`. -/
noncomputable def drPaperEventStar : EventStar String :=
  drPaperEvent.toEventStar .atomic

lemma drPaperEvent_interval : drPaperEvent.intervalTuple = (1764583200, 1764590400) := by
  simp [drPaperEvent]

end UndeterminedInterval

end Papers.arxiv_2504_09471
