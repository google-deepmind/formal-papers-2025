module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.CoupledSortMeasurability

/-!
# Padded-Sort Rollout Measurability for Coupled Jump-SDEs

Proves ambient `mΩ`-measurability in `ω` of `coupledRollFrom ... st₀ (coupledSortEvents ...) u`
via fixed-length `Option CoupledRawEvent` padded sorting (`padSort`) and pointwise stabilization
as the finite truncation index `M → ∞` (`measurable_coupledRollFrom_of_sorted`).

## Main declarations

- **Padded-sort rollout measurability**: `measurable_coupledRollFrom_of_sorted`.

## Source correspondence

- `\label{EQN:mid_price_dynamics}`, `\label{EQN:resilient_impact_dynamics}`,
  `\label{EQN:spread_dynamics}` (`main.tex` lines 257–297).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

section RolloutMeasurability

/-- Measurable predicate on a fixed-length slot-encoded `Option CoupledRawEvent`. -/
private def MeasurableOptEventSlot {Ω : Type*} [MeasurableSpace Ω]
    (s : Ω → Option CoupledRawEvent) : Prop :=
  MeasurableSet {ω | (s ω).isSome} ∧
  Measurable (fun ω ↦ match s ω with | some ev => ev.time | none => 0) ∧
  Measurable (fun ω ↦ match s ω with | some ev => ev.sizeOrMark | none => 0) ∧
  ∀ k : CoupledJumpKind, MeasurableSet {ω | ∃ ev, s ω = some ev ∧ ev.kind = k}

private lemma measurableOptEventSlot_of_ite {Ω : Type*} [MeasurableSpace Ω]
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) {k : CoupledJumpKind}
    {t s : Ω → ℝ} (ht : Measurable t) (hs : Measurable s) :
    MeasurableOptEventSlot (fun ω ↦ if P ω then some ⟨t ω, k, s ω⟩ else none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hP using 1; ext ω; simp
  · have heq : (fun ω ↦ match (if P ω then some (CoupledRawEvent.mk (t ω) k (s ω)) else none) with
        | some ev => ev.time | none => 0) = fun ω ↦ if P ω then t ω else 0 := by
      ext ω; split_ifs <;> rfl
    rw [heq]; exact ht.ite hP measurable_const
  · have heq : (fun ω ↦ match (if P ω then some (CoupledRawEvent.mk (t ω) k (s ω)) else none) with
        | some ev => ev.sizeOrMark | none => 0) = fun ω ↦ if P ω then s ω else 0 := by
      ext ω; split_ifs <;> rfl
    rw [heq]; exact hs.ite hP measurable_const
  · intro k'
    by_cases hk : k = k'
    · subst hk
      convert hP using 1
      ext ω; by_cases h : P ω <;> simp [h]
    · convert MeasurableSet.empty using 1
      ext ω; by_cases h : P ω <;> simp [hk]

private lemma measurableOptEventSlot_ite_slot {Ω : Type*} [MeasurableSpace Ω]
    {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {s₁ s₂ : Ω → Option CoupledRawEvent}
    (hs₁ : MeasurableOptEventSlot s₁) (hs₂ : MeasurableOptEventSlot s₂) :
    MeasurableOptEventSlot (fun ω ↦ if ω ∈ A then s₁ ω else s₂ ω) := by
  rcases hs₁ with ⟨h1_s, h1_t, h1_m, h1_k⟩
  rcases hs₂ with ⟨h2_s, h2_t, h2_m, h2_k⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : {ω | (if ω ∈ A then s₁ ω else s₂ ω).isSome} =
        (A ∩ {ω | (s₁ ω).isSome}) ∪ (Aᶜ ∩ {ω | (s₂ ω).isSome}) := by
      ext ω; by_cases h : ω ∈ A <;> simp [h]
    rw [heq]; exact (hA.inter h1_s).union (hA.compl.inter h2_s)
  · have heq : (fun ω ↦ match (if ω ∈ A then s₁ ω else s₂ ω) with
          | some ev => ev.time | none => 0) =
        fun ω ↦ if ω ∈ A then (match s₁ ω with | some ev => ev.time | none => 0) else
          (match s₂ ω with | some ev => ev.time | none => 0) := by
      ext ω; split_ifs <;> rfl
    rw [heq]; exact h1_t.ite hA h2_t
  · have heq : (fun ω ↦ match (if ω ∈ A then s₁ ω else s₂ ω) with
          | some ev => ev.sizeOrMark | none => 0) =
        fun ω ↦ if ω ∈ A then (match s₁ ω with | some ev => ev.sizeOrMark | none => 0) else
          (match s₂ ω with | some ev => ev.sizeOrMark | none => 0) := by
      ext ω; split_ifs <;> rfl
    rw [heq]; exact h1_m.ite hA h2_m
  · intro k
    have heq : {ω | ∃ ev, (if ω ∈ A then s₁ ω else s₂ ω) = some ev ∧ ev.kind = k} =
        (A ∩ {ω | ∃ ev, s₁ ω = some ev ∧ ev.kind = k}) ∪
        (Aᶜ ∩ {ω | ∃ ev, s₂ ω = some ev ∧ ev.kind = k}) := by
      ext ω; by_cases h : ω ∈ A <;> simp [h]
    rw [heq]; exact (hA.inter (h1_k k)).union (hA.compl.inter (h2_k k))

/-- Fixed-length `Option CoupledRawEvent` insertion into a sorted `Option`-padded list,
preserving length `l.length + 1` and matching `coupledInsertEvent` after `filterMap id`. -/
private def padInsertAux (ev : CoupledRawEvent) :
    List (Option CoupledRawEvent) → List (Option CoupledRawEvent)
  | [] => [some ev]
  | none :: tl => none :: padInsertAux ev tl
  | some hd :: tl =>
      if ev.time ≤ hd.time then some ev :: some hd :: tl
      else some hd :: padInsertAux ev tl

private def padInsert (oev : Option CoupledRawEvent) (l : List (Option CoupledRawEvent)) :
    List (Option CoupledRawEvent) :=
  match oev with
  | none => none :: l
  | some ev => padInsertAux ev l

private def padSort : List (Option CoupledRawEvent) → List (Option CoupledRawEvent)
  | [] => []
  | oev :: rest => padInsert oev (padSort rest)

private lemma padInsertAux_length (ev : CoupledRawEvent) (l : List (Option CoupledRawEvent)) :
    (padInsertAux ev l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
      cases x with
      | none => simp [padInsertAux, ih]
      | some hd => dsimp only [padInsertAux]; split_ifs <;> simp [ih]

private lemma padInsert_length (oev : Option CoupledRawEvent) (l : List (Option CoupledRawEvent)) :
    (padInsert oev l).length = l.length + 1 := by
  cases oev with
  | none => rfl
  | some ev => exact padInsertAux_length ev l

private lemma padSort_length (l : List (Option CoupledRawEvent)) :
    (padSort l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [padSort, padInsert_length, ih]

private lemma padInsertAux_filterMap (ev : CoupledRawEvent) (l : List (Option CoupledRawEvent)) :
    (padInsertAux ev l).filterMap id = coupledInsertEvent ev (l.filterMap id) := by
  induction l with
  | nil => simp [padInsertAux]
  | cons x tl ih =>
      cases x with
      | none => simpa [padInsertAux] using ih
      | some hd =>
          dsimp only [padInsertAux]
          split_ifs with h
          · simp [h]
          · simp only [List.filterMap_cons, id_eq, coupledInsertEvent_cons, h, ↓reduceIte]
            congr 1

private lemma padInsert_filterMap (oev : Option CoupledRawEvent)
    (l : List (Option CoupledRawEvent)) :
    (padInsert oev l).filterMap id = coupledInsertOptEvent oev (l.filterMap id) := by
  cases oev with
  | none => simp [padInsert]
  | some ev => simpa [padInsert] using padInsertAux_filterMap ev l

private lemma padSort_filterMap (l : List (Option CoupledRawEvent)) :
    (padSort l).filterMap id = coupledSortOptEvents l := by
  induction l with
  | nil => simp [padSort]
  | cons oev rest ih =>
      rw [padSort, padInsert_filterMap, ih, coupledSortOptEvents_cons]

private lemma optList_cons_slot_decomp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L : Ω → List (Option CoupledRawEvent)}
    (hL : ∀ ω, (L ω).length = n + 1)
    (hSlot : ∀ i < n + 1, MeasurableOptEventSlot (fun ω ↦ (L ω)[i]?.join)) :
    let hd : Ω → Option CoupledRawEvent := fun ω ↦ (L ω)[0]?.join
    let tl : Ω → List (Option CoupledRawEvent) := fun ω ↦ (L ω).tail
    (∀ ω, L ω = hd ω :: tl ω) ∧ MeasurableOptEventSlot hd ∧
      (∀ ω, (tl ω).length = n) ∧
      (∀ j < n, MeasurableOptEventSlot (fun ω ↦ (tl ω)[j]?.join)) := by
  let hd : Ω → Option CoupledRawEvent := fun ω ↦ (L ω)[0]?.join
  let tl : Ω → List (Option CoupledRawEvent) := fun ω ↦ (L ω).tail
  have hcons : ∀ ω, L ω = hd ω :: tl ω := fun ω ↦ by
    cases h : L ω with
    | nil => have := hL ω; rw [h] at this; contradiction
    | cons x xs => simp [hd, tl, h]
  refine ⟨hcons, by simpa [hd] using hSlot 0 (Nat.succ_pos n), fun ω ↦ ?_, fun j hj ↦ ?_⟩
  · have hlen := hL ω
    rw [hcons ω, List.length_cons] at hlen
    exact Nat.succ_inj.mp hlen
  · have hEq : (fun ω ↦ (tl ω)[j]?.join) = fun ω ↦ (L ω)[j + 1]?.join := by
      funext ω; rw [hcons ω]; simp [tl]
    rw [hEq]; exact hSlot (j + 1) (Nat.succ_lt_succ hj)

private lemma measurable_list_padInsertAux {Ω : Type*} [MeasurableSpace Ω]
    {ev : Ω → CoupledRawEvent}
    (hev_t : Measurable (fun ω ↦ (ev ω).time))
    (hev_m : Measurable (fun ω ↦ (ev ω).sizeOrMark))
    (hev_k : ∀ k : CoupledJumpKind, MeasurableSet {ω | (ev ω).kind = k}) :
    ∀ {m : ℕ} {L : Ω → List (Option CoupledRawEvent)},
      (∀ ω, (L ω).length = m) →
      (∀ i < m, MeasurableOptEventSlot (fun ω ↦ (L ω)[i]?.join)) →
      ∀ i < m + 1, MeasurableOptEventSlot (fun ω ↦ (padInsertAux (ev ω) (L ω))[i]?.join) := by
  intro m
  induction m with
  | zero =>
      intro L hL _ i hi
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have hL0 : ∀ ω, L ω = [] := fun ω ↦ List.length_eq_zero_iff.mp (hL ω)
      have heq : (fun ω ↦ (padInsertAux (ev ω) (L ω))[0]?.join) = fun ω ↦ some (ev ω) := by
        ext ω; simp [hL0 ω, padInsertAux]
      rw [heq]
      refine ⟨by simp, hev_t, hev_m, fun k ↦ ?_⟩
      simpa using hev_k k
  | succ m ih =>
      intro L hL hSlot i hi
      obtain ⟨hL_cons, hhd_slot, htl_len, htl_slot⟩ := optList_cons_slot_decomp hL hSlot
      let hd (ω : Ω) : Option CoupledRawEvent := (L ω)[0]?.join
      let tl (ω : Ω) : List (Option CoupledRawEvent) := (L ω).tail
      have hL_eq : ∀ ω, L ω = hd ω :: tl ω := hL_cons
      have hih := ih htl_len htl_slot
      let ins_tl := fun ω ↦ padInsertAux (ev ω) (tl ω)
      have hbranch_none : MeasurableOptEventSlot (fun ω ↦ (none :: ins_tl ω)[i]?.join) := by
        cases i with
        | zero => refine ⟨by simp, measurable_const, measurable_const, fun k ↦ by simp⟩
        | succ i' => exact hih i' (Nat.succ_lt_succ_iff.mp hi)
      have hbranch_le : MeasurableOptEventSlot
          (fun ω ↦ (some (ev ω) :: hd ω :: tl ω)[i]?.join) := by
        cases i with
        | zero => refine ⟨by simp, hev_t, hev_m, fun k ↦ by simpa using hev_k k⟩
        | succ i' =>
            cases i' with
            | zero => exact hhd_slot
            | succ j => exact htl_slot j (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
      have hbranch_gt : MeasurableOptEventSlot (fun ω ↦ (hd ω :: ins_tl ω)[i]?.join) := by
        cases i with
        | zero => exact hhd_slot
        | succ i' => exact hih i' (Nat.succ_lt_succ_iff.mp hi)
      have hEq : (fun ω ↦ (padInsertAux (ev ω) (L ω))[i]?.join) =
          fun ω ↦ if (hd ω).isSome then
            (if (ev ω).time ≤ (match hd ω with | some h => h.time | none => 0) then
              (some (ev ω) :: hd ω :: tl ω)[i]?.join
            else (hd ω :: ins_tl ω)[i]?.join)
          else (none :: ins_tl ω)[i]?.join := by
        funext ω
        rw [hL_eq ω]
        cases hhd : hd ω with
        | none => simp [ins_tl, padInsertAux]
        | some e0 =>
            simp only [Option.isSome_some, ↓reduceIte, padInsertAux]
            split_ifs <;> rfl
      rw [hEq]
      have hM_some : MeasurableSet {ω | (hd ω).isSome = true} := hhd_slot.1
      have hM_le : MeasurableSet
          {ω | (ev ω).time ≤ (match hd ω with | some h => h.time | none => 0)} :=
        measurableSet_le hev_t hhd_slot.2.1
      have hInner := measurableOptEventSlot_ite_slot
        (A := {ω | (ev ω).time ≤ (match hd ω with | some h => h.time | none => 0)})
        hM_le hbranch_le hbranch_gt
      exact measurableOptEventSlot_ite_slot (A := {ω | (hd ω).isSome = true}) hM_some
        hInner hbranch_none

private noncomputable def decodeSlotEvent {Ω : Type*} (s : Ω → Option CoupledRawEvent) (ω : Ω) :
    CoupledRawEvent :=
  match s ω with
  | some e => e
  | none => ⟨0, .stratBuy, 0⟩

private lemma measurableOptEventSlot_decode {Ω : Type*} [MeasurableSpace Ω]
    {s : Ω → Option CoupledRawEvent} (hs : MeasurableOptEventSlot s) :
    (∀ ω e, s ω = some e → decodeSlotEvent s ω = e) ∧
    Measurable (fun ω ↦ (decodeSlotEvent s ω).time) ∧
    Measurable (fun ω ↦ (decodeSlotEvent s ω).sizeOrMark) ∧
    (∀ k : CoupledJumpKind, MeasurableSet {ω | (decodeSlotEvent s ω).kind = k}) := by
  rcases hs with ⟨hs_some, hs_t, hs_m, hs_k⟩
  have hev_eq : ∀ ω e, s ω = some e → decodeSlotEvent s ω = e := fun ω e hse ↦ by
    simp [decodeSlotEvent, hse]
  have ht_eq : (fun ω ↦ (decodeSlotEvent s ω).time) =
      fun ω ↦ match s ω with | some ev => ev.time | none => 0 := by
    funext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
  have hm_eq : (fun ω ↦ (decodeSlotEvent s ω).sizeOrMark) =
      fun ω ↦ match s ω with | some ev => ev.sizeOrMark | none => 0 := by
    funext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
  have hk_eq (k : CoupledJumpKind) : MeasurableSet {ω | (decodeSlotEvent s ω).kind = k} := by
    cases k with
    | exBid =>
        convert hs_k .exBid using 1
        ext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
    | exAsk =>
        convert hs_k .exAsk using 1
        ext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
    | stratSell =>
        convert hs_k .stratSell using 1
        ext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
    | stratBuy =>
        have hE : {ω | (decodeSlotEvent s ω).kind = .stratBuy} =
            {ω | (s ω).isSome}ᶜ ∪ {ω | ∃ ev, s ω = some ev ∧ ev.kind = .stratBuy} := by
          ext ω; cases h : s ω <;> simp [decodeSlotEvent, h]
        rw [hE]; exact hs_some.compl.union (hs_k .stratBuy)
  exact ⟨hev_eq, ht_eq ▸ hs_t, hm_eq ▸ hs_m, hk_eq⟩

private lemma measurable_list_padInsert {Ω : Type*} [MeasurableSpace Ω]
    {s : Ω → Option CoupledRawEvent} (hs : MeasurableOptEventSlot s) :
    ∀ {m : ℕ} {L : Ω → List (Option CoupledRawEvent)},
      (∀ ω, (L ω).length = m) →
      (∀ i < m, MeasurableOptEventSlot (fun ω ↦ (L ω)[i]?.join)) →
      ∀ i < m + 1, MeasurableOptEventSlot (fun ω ↦ (padInsert (s ω) (L ω))[i]?.join) := by
  intro m L hL hSlot i hi
  rcases measurableOptEventSlot_decode hs with ⟨hev_eq, hev_t, hev_m, hev_k⟩
  have hins := measurable_list_padInsertAux hev_t hev_m hev_k hL hSlot i hi
  have hnone : MeasurableOptEventSlot (fun ω ↦ (none :: L ω)[i]?.join) := by
    cases i with
    | zero => refine ⟨by simp, measurable_const, measurable_const, fun k ↦ by simp⟩
    | succ j => exact hSlot j (Nat.succ_lt_succ_iff.mp hi)
  have hEq : (fun ω ↦ (padInsert (s ω) (L ω))[i]?.join) =
      fun ω ↦ if (s ω).isSome then (padInsertAux (decodeSlotEvent s ω) (L ω))[i]?.join
        else (none :: L ω)[i]?.join := by
    ext ω
    cases hsω : s ω with
    | none => simp [padInsert]
    | some e => simp [padInsert, hev_eq ω e hsω]
  rw [hEq]
  exact measurableOptEventSlot_ite_slot (A := {ω | (s ω).isSome}) hs.1 hins hnone

private lemma measurable_padSort_slots {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L : Ω → List (Option CoupledRawEvent)}
    (hL_len : ∀ ω, (L ω).length = n)
    (hL_slot : ∀ i < n, MeasurableOptEventSlot (fun ω ↦ (L ω)[i]?.join)) :
    (∀ ω, (padSort (L ω)).length = n) ∧
    (∀ i < n, MeasurableOptEventSlot (fun ω ↦ (padSort (L ω))[i]?.join)) := by
  induction n generalizing L with
  | zero =>
      have h0 : ∀ ω, L ω = [] := fun ω ↦ List.length_eq_zero_iff.mp (hL_len ω)
      refine ⟨fun ω ↦ by simp [h0 ω, padSort], fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
      obtain ⟨hL_cons, hhd_slot, htl_len, htl_slot⟩ := optList_cons_slot_decomp hL_len hL_slot
      let hd (ω : Ω) : Option CoupledRawEvent := (L ω)[0]?.join
      let tl (ω : Ω) : List (Option CoupledRawEvent) := (L ω).tail
      obtain ⟨hPS_len, hPS_slot⟩ := ih htl_len htl_slot
      refine ⟨fun ω ↦ by rw [hL_cons ω, padSort, padInsert_length, hPS_len ω], ?_⟩
      intro i hi
      have hEq : (fun ω ↦ (padSort (L ω))[i]?.join) =
          fun ω ↦ (padInsert (hd ω) (padSort (tl ω)))[i]?.join := by
        ext ω; rw [hL_cons ω, padSort]
      rw [hEq]
      exact measurable_list_padInsert hhd_slot hPS_len hPS_slot i hi

private def optRollStep (fB fA : ℝ → ℝ) (r ρ δ η u : ℝ) (st : CoupledJumpState) :
    Option CoupledRawEvent → CoupledJumpState
  | none => st
  | some ev => if ev.time ≤ u then coupledJumpStep fB fA r ρ δ η st ev else st

private lemma coupledRollFrom_eq_advance_foldl (fB fA : ℝ → ℝ) (r ρ δ η : ℝ) :
    ∀ (evs : List CoupledRawEvent) (st₀ : CoupledJumpState) (u : ℝ),
      List.Pairwise (fun a b ↦ a.time ≤ b.time) evs →
      coupledRollFrom fB fA r ρ δ η st₀ evs u =
        coupledInterJumpAdvance r ρ δ
          (evs.foldl (fun st ev ↦ if ev.time ≤ u then coupledJumpStep fB fA r ρ δ η st ev else st)
            st₀) u := by
  intro evs
  induction evs with
  | nil => intro st₀ u _; simp [coupledRollFrom_nil]
  | cons ev rest ih =>
      intro st₀ u hpair
      rw [coupledRollFrom_cons, List.foldl_cons]
      by_cases hle : ev.time ≤ u
      · simp only [hle, ↓reduceIte]
        exact ih _ u hpair.tail
      · simp only [hle, ↓reduceIte]
        have hgt_rest : ∀ ev' ∈ rest, ¬ (ev'.time ≤ u) := fun ev' hev' hle' ↦
          hle ((List.rel_of_pairwise_cons hpair hev').trans hle')
        have hfold_st :
            rest.foldl
              (fun st ev' ↦ if ev'.time ≤ u then coupledJumpStep fB fA r ρ δ η st ev' else st)
              st₀ = st₀ := by
          clear ih hpair hle
          induction rest with
          | nil => rfl
          | cons ev' r' ih' =>
              simp only [List.foldl_cons, hgt_rest ev' List.mem_cons_self, ↓reduceIte]
              exact ih' fun x hx ↦ hgt_rest x (List.mem_cons_of_mem ev' hx)
        rw [hfold_st]

private lemma foldl_optRollStep_eq_filterMap (fB fA : ℝ → ℝ) (r ρ δ η u : ℝ) :
    ∀ (l : List (Option CoupledRawEvent)) (st₀ : CoupledJumpState),
      l.foldl (optRollStep fB fA r ρ δ η u) st₀ =
        (l.filterMap id).foldl
          (fun st ev ↦ if ev.time ≤ u then coupledJumpStep fB fA r ρ δ η st ev else st) st₀ := by
  intro l
  induction l with
  | nil => intro st₀; rfl
  | cons x tl ih =>
      intro st₀
      cases x with
      | none => simpa [optRollStep] using ih st₀
      | some ev =>
          simpa [optRollStep] using
            ih (if ev.time ≤ u then coupledJumpStep fB fA r ρ δ η st₀ ev else st₀)

private lemma measurable_foldl_optRollStep {Ω : Type*} [MeasurableSpace Ω]
    {fB fA : ℝ → ℝ} {UB UA r ρ δ η : ℝ} (hbook : IsAdmissibleOrderBook fB fA UB UA) (u : ℝ) :
    ∀ (n : ℕ) {L : Ω → List (Option CoupledRawEvent)} {st₀ : Ω → CoupledJumpState},
      (∀ ω, (L ω).length = n) →
      (∀ i < n, MeasurableOptEventSlot (fun ω ↦ (L ω)[i]?.join)) →
      Measurable (fun ω ↦ stateToProd (st₀ ω)) →
      Measurable (fun ω ↦ stateToProd ((L ω).foldl (optRollStep fB fA r ρ δ η u) (st₀ ω))) := by
  intro n
  induction n with
  | zero =>
      intro L st₀ hL _ hst₀
      have h0 : ∀ ω, L ω = [] := fun ω ↦ List.length_eq_zero_iff.mp (hL ω)
      have heq : (fun ω ↦ stateToProd ((L ω).foldl (optRollStep fB fA r ρ δ η u) (st₀ ω))) =
          fun ω ↦ stateToProd (st₀ ω) := by
        funext ω; simp [h0 ω]
      rw [heq]; exact hst₀
  | succ n ih =>
      intro L st₀ hL hSlot hst₀
      obtain ⟨hL_cons, hhd_slot, htl_len, htl_slot⟩ := optList_cons_slot_decomp hL hSlot
      let hd (ω : Ω) : Option CoupledRawEvent := (L ω)[0]?.join
      let tl (ω : Ω) : List (Option CoupledRawEvent) := (L ω).tail
      let st₁ (ω : Ω) : CoupledJumpState := optRollStep fB fA r ρ δ η u (st₀ ω) (hd ω)
      have hst₁_m : Measurable (fun ω ↦ stateToProd (st₁ ω)) := by
        rcases measurableOptEventSlot_decode hhd_slot with ⟨hev_eq, hev_t, hev_m, hev_k⟩
        have hstep_m := measurable_coupledJumpStep_ite (r := r) (ρ := ρ) (δ := δ) (η := η)
          hbook hst₀ hev_t hev_m hev_k
        have hcond : MeasurableSet
            {ω | (hd ω).isSome ∧ (decodeSlotEvent hd ω).time ≤ u} :=
          hhd_slot.1.inter (measurableSet_le hev_t measurable_const)
        have hEq : (fun ω ↦ stateToProd (st₁ ω)) =
            fun ω ↦ if (hd ω).isSome ∧ (decodeSlotEvent hd ω).time ≤ u then
              stateToProd (coupledJumpStep fB fA r ρ δ η (st₀ ω) (decodeSlotEvent hd ω))
            else stateToProd (st₀ ω) := by
          funext ω
          cases h : hd ω with
          | none => simp [st₁, optRollStep, h]
          | some e =>
              have he := hev_eq ω e h
              dsimp only [st₁, optRollStep]
              rw [h, he]
              simp only [Option.isSome_some, true_and]
              split_ifs <;> rfl
        rw [hEq]
        exact hstep_m.ite hcond hst₀
      have hEq_fold : (fun ω ↦ stateToProd ((L ω).foldl (optRollStep fB fA r ρ δ η u) (st₀ ω))) =
          fun ω ↦ stateToProd ((tl ω).foldl (optRollStep fB fA r ρ δ η u) (st₁ ω)) := by
        funext ω; rw [hL_cons ω]; rfl
      rw [hEq_fold]
      exact ih htl_len htl_slot hst₁_m

private lemma measurable_list_append_slots {Ω : Type*} [MeasurableSpace Ω]
    {L₁ L₂ : Ω → List (Option CoupledRawEvent)} {n₁ n₂ : ℕ}
    (hn₁ : ∀ ω, (L₁ ω).length = n₁) (hn₂ : ∀ ω, (L₂ ω).length = n₂)
    (hs₁ : ∀ i < n₁, MeasurableOptEventSlot (fun ω ↦ (L₁ ω)[i]?.join))
    (hs₂ : ∀ i < n₂, MeasurableOptEventSlot (fun ω ↦ (L₂ ω)[i]?.join)) :
    (∀ ω, (L₁ ω ++ L₂ ω).length = n₁ + n₂) ∧
    (∀ i < n₁ + n₂, MeasurableOptEventSlot (fun ω ↦ (L₁ ω ++ L₂ ω)[i]?.join)) := by
  refine ⟨fun ω ↦ by rw [List.length_append, hn₁ ω, hn₂ ω], fun i hi ↦ ?_⟩
  by_cases hi1 : i < n₁
  · have hEq : (fun ω ↦ (L₁ ω ++ L₂ ω)[i]?.join) = fun ω ↦ (L₁ ω)[i]?.join := by
      ext ω
      have hi1' : i < (L₁ ω).length := hn₁ ω ▸ hi1
      simp [List.getElem?_append_left hi1']
    rw [hEq]; exact hs₁ i hi1
  · have hi2 : i - n₁ < n₂ := by omega
    have hEq : (fun ω ↦ (L₁ ω ++ L₂ ω)[i]?.join) = fun ω ↦ (L₂ ω)[i - n₁]?.join := by
      ext ω
      have hi1' : (L₁ ω).length ≤ i := by rw [hn₁ ω]; omega
      simp [List.getElem?_append_right hi1', hn₁ ω]
    rw [hEq]; exact hs₂ (i - n₁) hi2

private lemma measurable_list_range_map_slots {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ) (f : ℕ → Ω → Option CoupledRawEvent)
    (hf : ∀ k, MeasurableOptEventSlot (f k)) :
    (∀ ω, ((List.range M).map (fun k ↦ f k ω)).length = M) ∧
    (∀ i < M, MeasurableOptEventSlot (fun ω ↦ ((List.range M).map (fun k ↦ f k ω))[i]?.join)) := by
  refine ⟨fun ω ↦ by simp, fun i hi ↦ ?_⟩
  have hEq : (fun ω ↦ ((List.range M).map (fun k ↦ f k ω))[i]?.join) = fun ω ↦ f i ω := by
    ext ω; simp [hi]
  rw [hEq]; exact hf i

/-- Measurability in `ω` of `coupledRollFrom ... st₀ (coupledSortEvents ...) u` for finite-cutoff
sorted event lists on `(0, T]`, proved via padded sorting and pointwise convergence as `M → ∞`.
-/
theorem measurable_coupledRollFrom_of_sorted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ mΩ} {fB fA : ℝ → ℝ} {UB UA r ρ δ η T : ℝ}
    (hbook : IsAdmissibleOrderBook fB fA UB UA) (st₀ : CoupledJumpState)
    (τMinus τPlus : ℕ → Ω → ℝ) (markMinus markPlus : ℕ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω)
    (hτM_m : ∀ k, Measurable (τMinus k)) (hτP_m : ∀ l, Measurable (τPlus l))
    (hmM_m : ∀ k, Measurable (markMinus k)) (hmP_m : ∀ l, Measurable (markPlus l))
    (hsell_st : ∀ k, ∃ hν : IsStoppingTime ℱ (γ.sellTimes k),
      Measurable[hν.measurableSpace] (γ.sellSizes k))
    (hbuy_st : ∀ j, ∃ hτ : IsStoppingTime ℱ (γ.buyTimes j),
      Measurable[hτ.measurableSpace] (γ.buySizes j))
    (h_exM : ∀ ω, ∃ M, ∀ k ≥ M, T < τMinus k ω)
    (h_exP : ∀ ω, ∃ M, ∀ l ≥ M, T < τPlus l ω)
    (h_stM : ∀ ω, ∃ M, ∀ k ≥ M, (T : WithTop ℝ) < γ.sellTimes k ω)
    (h_stP : ∀ ω, ∃ M, ∀ j ≥ M, (T : WithTop ℝ) < γ.buyTimes j ω)
    (u : ℝ) :
    let rawFn (M_exM M_exP M_stM M_stP : ℕ) (ω : Ω) : List CoupledRawEvent :=
      ((List.range M_exM).filterMap fun k ↦
        if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩
        else none) ++
      ((List.range M_exP).filterMap fun l ↦
        if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
        else none) ++
      ((List.range M_stM).filterMap fun k ↦
        match γ.sellTimes k ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then some ⟨v, .stratSell, γ.sellSizes k ω⟩ else none) ++
      ((List.range M_stP).filterMap fun j ↦
        match γ.buyTimes j ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then some ⟨v, .stratBuy, γ.buySizes j ω⟩ else none)
    let limitRoll (ω : Ω) : CoupledJumpState :=
      coupledRollFrom fB fA r ρ δ η st₀
        (coupledSortEvents (rawFn (Classical.choose (h_exM ω)) (Classical.choose (h_exP ω))
          (Classical.choose (h_stM ω)) (Classical.choose (h_stP ω)) ω)) u
    Measurable (fun ω ↦ (limitRoll ω).p) ∧
    Measurable (fun ω ↦ (limitRoll ω).d) ∧
    Measurable (fun ω ↦ (limitRoll ω).s) ∧
    Measurable (fun ω ↦ (limitRoll ω).jPlus) ∧
    Measurable (fun ω ↦ (limitRoll ω).jMinus) ∧
    Measurable (fun ω ↦ (limitRoll ω).jS) ∧
    Measurable (fun ω ↦ (limitRoll ω).jP) := by
  intro rawFn limitRoll
  have hslot_exM (k : ℕ) : MeasurableOptEventSlot (fun ω ↦
      if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩
      else none) := by
    have hmP : MeasurableSet {ω | 0 < τMinus k ω ∧ τMinus k ω ≤ T} :=
      (measurableSet_lt measurable_const (hτM_m k)).inter
        (measurableSet_le (hτM_m k) measurable_const)
    exact measurableOptEventSlot_of_ite hmP (hτM_m k) (hmM_m k)
  have hslot_exP (l : ℕ) : MeasurableOptEventSlot (fun ω ↦
      if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
      else none) := by
    have hmP : MeasurableSet {ω | 0 < τPlus l ω ∧ τPlus l ω ≤ T} :=
      (measurableSet_lt measurable_const (hτP_m l)).inter
        (measurableSet_le (hτP_m l) measurable_const)
    exact measurableOptEventSlot_of_ite hmP (hτP_m l) (hmP_m l)
  have hslot_stM (k : ℕ) : MeasurableOptEventSlot (fun ω ↦
      if (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ) then
        some ⟨(γ.sellTimes k ω).untopA, .stratSell, γ.sellSizes k ω⟩
      else none) := by
    obtain ⟨hν, hξ⟩ := hsell_st k
    have hm0 : MeasurableSet {ω | (0 : WithTop ℝ) < γ.sellTimes k ω} := by
      have heq : {ω | (0 : WithTop ℝ) < γ.sellTimes k ω} = {ω | γ.sellTimes k ω ≤ 0}ᶜ := by
        ext ω; simp
      rw [heq]; exact (ℱ.le 0 _ (hν 0)).compl
    have hmT : MeasurableSet {ω | γ.sellTimes k ω ≤ (T : WithTop ℝ)} := ℱ.le T _ (hν T)
    have hmP : MeasurableSet
        {ω | (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ)} :=
      hm0.inter hmT
    have ht_eq : (fun ω ↦ if (0 : WithTop ℝ) < γ.sellTimes k ω ∧
          γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          some (CoupledRawEvent.mk (γ.sellTimes k ω).untopA .stratSell (γ.sellSizes k ω))
        else none) =
        fun ω ↦ if (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          some (CoupledRawEvent.mk
            (if γ.sellTimes k ω ≤ (T : WithTop ℝ) then (γ.sellTimes k ω).untopA else 0)
            .stratSell
            ({ω' | γ.sellTimes k ω' ≤ (T : WithTop ℝ)}.indicator (γ.sellSizes k) ω))
        else none := by
      ext ω; split_ifs with h1 <;> simp_all
    rw [ht_eq]
    exact measurableOptEventSlot_of_ite hmP (measurable_withTop_toReal_on_le hν T)
      (measurable_indicator_of_isStoppingTime hν hξ T).2
  have hslot_stP (j : ℕ) : MeasurableOptEventSlot (fun ω ↦
      if (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ) then
        some ⟨(γ.buyTimes j ω).untopA, .stratBuy, γ.buySizes j ω⟩
      else none) := by
    obtain ⟨hτ, hξ⟩ := hbuy_st j
    have hm0 : MeasurableSet {ω | (0 : WithTop ℝ) < γ.buyTimes j ω} := by
      have heq : {ω | (0 : WithTop ℝ) < γ.buyTimes j ω} = {ω | γ.buyTimes j ω ≤ 0}ᶜ := by
        ext ω; simp
      rw [heq]; exact (ℱ.le 0 _ (hτ 0)).compl
    have hmT : MeasurableSet {ω | γ.buyTimes j ω ≤ (T : WithTop ℝ)} := ℱ.le T _ (hτ T)
    have hmP : MeasurableSet
        {ω | (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ)} :=
      hm0.inter hmT
    have ht_eq : (fun ω ↦ if (0 : WithTop ℝ) < γ.buyTimes j ω ∧
          γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          some (CoupledRawEvent.mk (γ.buyTimes j ω).untopA .stratBuy (γ.buySizes j ω))
        else none) =
        fun ω ↦ if (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          some (CoupledRawEvent.mk
            (if γ.buyTimes j ω ≤ (T : WithTop ℝ) then (γ.buyTimes j ω).untopA else 0)
            .stratBuy
            ({ω' | γ.buyTimes j ω' ≤ (T : WithTop ℝ)}.indicator (γ.buySizes j) ω))
        else none := by
      ext ω; split_ifs with h1 <;> simp_all
    rw [ht_eq]
    exact measurableOptEventSlot_of_ite hmP (measurable_withTop_toReal_on_le hτ T)
      (measurable_indicator_of_isStoppingTime hτ hξ T).2
  have hM_meas (M : ℕ) :
      Measurable (fun ω ↦ stateToProd
        (coupledRollFrom fB fA r ρ δ η st₀ (coupledSortEvents (rawFn M M M M ω)) u)) := by
    let optList (ω : Ω) : List (Option CoupledRawEvent) :=
      ((List.range M).map fun k ↦
        if 0 < τMinus k ω ∧ τMinus k ω ≤ T then some ⟨τMinus k ω, .exBid, markMinus k ω⟩
        else none) ++
      ((List.range M).map fun l ↦
        if 0 < τPlus l ω ∧ τPlus l ω ≤ T then some ⟨τPlus l ω, .exAsk, markPlus l ω⟩
        else none) ++
      ((List.range M).map fun k ↦
        if (0 : WithTop ℝ) < γ.sellTimes k ω ∧ γ.sellTimes k ω ≤ (T : WithTop ℝ) then
          some ⟨(γ.sellTimes k ω).untopA, .stratSell, γ.sellSizes k ω⟩
        else none) ++
      ((List.range M).map fun j ↦
        if (0 : WithTop ℝ) < γ.buyTimes j ω ∧ γ.buyTimes j ω ≤ (T : WithTop ℝ) then
          some ⟨(γ.buyTimes j ω).untopA, .stratBuy, γ.buySizes j ω⟩
        else none)
    have hopt_eq : ∀ ω, optList ω =
        coupledFixedRawOptList τMinus τPlus markMinus markPlus γ T M ω := fun ω ↦ by
      rw [coupledFixedRawOptList_apply]
    have h1 := measurable_list_range_map_slots M _ hslot_exM
    have h2 := measurable_list_range_map_slots M _ hslot_exP
    have h3 := measurable_list_range_map_slots M _ hslot_stM
    have h4 := measurable_list_range_map_slots M _ hslot_stP
    have h12 := measurable_list_append_slots h1.1 h2.1 h1.2 h2.2
    have h123 := measurable_list_append_slots h12.1 h3.1 h12.2 h3.2
    have h1234 := measurable_list_append_slots h123.1 h4.1 h123.2 h4.2
    have hPS := measurable_padSort_slots (L := optList) h1234.1 h1234.2
    have hfold_m := measurable_foldl_optRollStep (r := r) (ρ := ρ) (δ := δ) (η := η)
      hbook u ((M + M + M) + M) hPS.1 hPS.2 (st₀ := fun _ ↦ st₀) measurable_const
    have hadv_m := measurable_coupledInterJumpAdvance (r := r) (ρ := ρ) (δ := δ)
      hfold_m (measurable_const (a := u))
    have hEq_roll : (fun ω ↦ stateToProd
          (coupledInterJumpAdvance r ρ δ
            ((padSort (optList ω)).foldl (optRollStep fB fA r ρ δ η u) st₀) u)) =
        fun ω ↦ stateToProd
          (coupledRollFrom fB fA r ρ δ η st₀ (coupledSortEvents (rawFn M M M M ω)) u) := by
      funext ω
      have hfm : (padSort (optList ω)).filterMap id = coupledSortEvents (rawFn M M M M ω) := by
        rw [hopt_eq ω, padSort_filterMap, coupledSortOptEvents_eq_coupledSortEvents_filterMap,
          coupledFixedRawOptList_filterMap_id]
        rfl
      rw [foldl_optRollStep_eq_filterMap, hfm,
        ← coupledRollFrom_eq_advance_foldl fB fA r ρ δ η _ st₀ u (coupledSortEvents_pairwise _)]
    rwa [← hEq_roll]
  have hraw_eq (M₁ M₂ M₃ M₄ : ℕ) (ω : Ω)
      (hM₁ : ∀ k ≥ M₁, T < τMinus k ω) (hM₂ : ∀ l ≥ M₂, T < τPlus l ω)
      (hM₃ : ∀ k ≥ M₃, (T : WithTop ℝ) < γ.sellTimes k ω)
      (hM₄ : ∀ j ≥ M₄, (T : WithTop ℝ) < γ.buyTimes j ω)
      {M : ℕ} (hle₁ : M₁ ≤ M) (hle₂ : M₂ ≤ M) (hle₃ : M₃ ≤ M) (hle₄ : M₄ ≤ M) :
      rawFn M M M M ω = rawFn M₁ M₂ M₃ M₄ ω := by
    have hsplit {β : Type} (A B : ℕ) (hAB : A ≤ B) (f : ℕ → Option β)
        (hf : ∀ k ≥ A, f k = none) :
        (List.range B).filterMap f = (List.range A).filterMap f := by
      have hB_eq : B = A + (B - A) := (Nat.add_sub_of_le hAB).symm
      rw [hB_eq, List.range_add, List.filterMap_append]
      have htail : ((List.range (B - A)).map (A + ·)).filterMap f = [] := by
        rw [List.filterMap_map]
        clear hB_eq hAB
        induction (B - A) with
        | zero => rfl
        | succ d ih =>
            rw [List.range_succ, List.filterMap_append, ih, List.nil_append,
              List.filterMap_cons, List.filterMap_nil, Function.comp_apply,
              hf (A + d) (Nat.le_add_right A d)]
      rw [htail, List.append_nil]
    dsimp only [rawFn]
    have hc1 := hsplit M₁ M hle₁ (fun k ↦ if 0 < τMinus k ω ∧ τMinus k ω ≤ T then
        some (CoupledRawEvent.mk (τMinus k ω) .exBid (markMinus k ω)) else none) fun k hk ↦ by
      have hgt := hM₁ k hk
      simp [hgt.not_ge]
    have hc2 := hsplit M₂ M hle₂ (fun l ↦ if 0 < τPlus l ω ∧ τPlus l ω ≤ T then
        some (CoupledRawEvent.mk (τPlus l ω) .exAsk (markPlus l ω)) else none) fun l hl ↦ by
      have hgt := hM₂ l hl
      simp [hgt.not_ge]
    have hc3 := hsplit M₃ M hle₃ (fun k ↦ match γ.sellTimes k ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then
            some (CoupledRawEvent.mk v .stratSell (γ.sellSizes k ω)) else none) fun k hk ↦ by
      have hgt := hM₃ k hk
      cases hs : γ.sellTimes k ω with
      | top => rfl
      | coe v =>
          rw [hs, WithTop.coe_lt_coe] at hgt
          simp [hgt.not_ge]
    have hc4 := hsplit M₄ M hle₄ (fun j ↦ match γ.buyTimes j ω with
        | ⊤ => none
        | (v : ℝ) => if 0 < v ∧ v ≤ T then
            some (CoupledRawEvent.mk v .stratBuy (γ.buySizes j ω)) else none) fun j hj ↦ by
      have hgt := hM₄ j hj
      cases hb : γ.buyTimes j ω with
      | top => rfl
      | coe v =>
          rw [hb, WithTop.coe_lt_coe] at hgt
          simp [hgt.not_ge]
    rw [hc1, hc2, hc3, hc4]
  have hLim_meas : Measurable (fun ω ↦ stateToProd (limitRoll ω)) := by
    refine measurable_of_tendsto_metrizable'
      (f := fun M ω ↦ stateToProd
        (coupledRollFrom fB fA r ρ δ η st₀ (coupledSortEvents (rawFn M M M M ω)) u))
      atTop hM_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    let M₀ := max (Classical.choose (h_exM ω)) (max (Classical.choose (h_exP ω))
      (max (Classical.choose (h_stM ω)) (Classical.choose (h_stP ω))))
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
    have h1 : Classical.choose (h_exM ω) ≤ M := (le_max_left _ _).trans hM
    have h2 : Classical.choose (h_exP ω) ≤ M :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM
    have h3 : Classical.choose (h_stM ω) ≤ M :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
    have h4 : Classical.choose (h_stP ω) ≤ M :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
    have hr_eq := hraw_eq _ _ _ _ ω (Classical.choose_spec (h_exM ω))
      (Classical.choose_spec (h_exP ω)) (Classical.choose_spec (h_stM ω))
      (Classical.choose_spec (h_stP ω)) h1 h2 h3 h4
    dsimp only [limitRoll]
    rw [hr_eq]
  rcases measurable_state_components hLim_meas with ⟨_, hp, hd, hs, hjp, hjm, hjs, hjP⟩
  exact ⟨hp, hd, hs, hjp, hjm, hjs, hjP⟩

end RolloutMeasurability

end Papers.arxiv_2511_02518
