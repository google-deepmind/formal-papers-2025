module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann, "Solving the Paint Shop Problem
with Flexible Management of Multi-Lane Buffers Using Reinforcement Learning and Action Masking",
arXiv:2504.02644 (v2), https://arxiv.org/abs/2504.02644v2 (DOI: 10.1016/j.ejor.2025.12.017).
Original paper copyright (c) 2026 Mirko Stappert, Bernhard Lutz, Janis Brammer, and Dirk Neumann,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2504_02644.Dynamics

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Store-Then-Retrieve vs. Flexible Storage and Retrieval Separation

Formalization of the separation between the phase-restricted ``store-then-retrieve'' paradigm and
fully flexible storage-and-retrieval schedules from Section 3.2 (`section:Solution-quality`) of
Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **Store-then-retrieve schedules**: `IsStoreThenRetrievePhase`, `IsStoreThenRetrieve`,
  `isValidSchedule_of_isStoreThenRetrieve`, `isCompleteEpisode_of_isStoreThenRetrieve`,
  `exists_isCompleteEpisode_storeThenRetrieve` (in `namespace Papers.arxiv_2504_02644`).
- **Color-change concatenation**: `colorChanges_append_of_ne_nil`,
  `colorChanges_add_le_colorChanges_append`.
- **Small `2 × 2` separation example**: `example1Sequence`, `example1FlexActs`,
  `example1_flex_isCompleteEpisode`, `example1_flex_colorChanges`,
  `example1_str_colorChanges_ge_two`.
- **Arbitrary separation theorem**: `store_then_retrieve_arbitrarily_worse`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 3.2 (`section:Solution-quality`):
  - Example 1 (lines 502--507): `[2, 1, 1, 1, 2, 1, 1, 1]` on a `2 × 2` buffer;
  - Dominance remark (line 509): flexible schedules are at least as good as store-then-retrieve;
  - Theorem 1 (lines 510--513): arbitrary color-change gap for `C > 1`, `L > 1`, `W > 1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Phase-restricted store-then-retrieve schedules -/

/-- Phase-restricted schedule predicate for the store-then-retrieve paradigm: when
`storing = true`, only valid stores are allowed until no valid store remains (switching to
`storing = false`); when `storing = false`, only valid retrieves are allowed until no valid
retrieve remains (switching back to `storing = true`). -/
def IsStoreThenRetrievePhase (storing : Bool) {C L W N : ℕ} (s : PaintShopState C L W N) :
    List (Action L) → Prop
  | [] => True
  | .store i :: as =>
    storing = true ∧ isValidStore s i ∧
      IsStoreThenRetrievePhase
        (decide (∃ i' : Fin L, isValidStore (step s (.store i)) i'))
        (step s (.store i)) as
  | .retrieve i :: as =>
    storing = false ∧ isValidRetrieve s i ∧
      IsStoreThenRetrievePhase
        (decide (∀ i' : Fin L, ¬ isValidRetrieve (step s (.retrieve i)) i'))
        (step s (.retrieve i)) as

@[simp, grind =]
lemma isStoreThenRetrievePhase_nil (storing : Bool) {C L W N : ℕ}
    (s : PaintShopState C L W N) :
    IsStoreThenRetrievePhase storing s [] ↔ True := Iff.rfl

@[simp, grind =]
lemma isStoreThenRetrievePhase_cons_store (storing : Bool) {C L W N : ℕ}
    (s : PaintShopState C L W N) (i : Fin L) (as : List (Action L)) :
    IsStoreThenRetrievePhase storing s (.store i :: as) ↔
      storing = true ∧ isValidStore s i ∧
        IsStoreThenRetrievePhase
          (decide (∃ i' : Fin L, isValidStore (step s (.store i)) i'))
          (step s (.store i)) as := Iff.rfl

@[simp, grind =]
lemma isStoreThenRetrievePhase_cons_retrieve (storing : Bool) {C L W N : ℕ}
    (s : PaintShopState C L W N) (i : Fin L) (as : List (Action L)) :
    IsStoreThenRetrievePhase storing s (.retrieve i :: as) ↔
      storing = false ∧ isValidRetrieve s i ∧
        IsStoreThenRetrievePhase
          (decide (∀ i' : Fin L, ¬ isValidRetrieve (step s (.retrieve i)) i'))
          (step s (.retrieve i)) as := Iff.rfl

/-- Store-then-retrieve schedule predicate starting in the storage phase (`storing = true`). -/
def IsStoreThenRetrieve {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) : Prop :=
  IsStoreThenRetrievePhase true s acts

lemma isStoreThenRetrieve_def {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) :
    IsStoreThenRetrieve s acts = IsStoreThenRetrievePhase true s acts := rfl

@[simp, grind =]
lemma isStoreThenRetrieve_nil {C L W N : ℕ} (s : PaintShopState C L W N) :
    IsStoreThenRetrieve s [] ↔ True := Iff.rfl

@[simp, grind =]
lemma isStoreThenRetrieve_cons_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L)
    (as : List (Action L)) :
    IsStoreThenRetrieve s (.store i :: as) ↔
      isValidStore s i ∧
        IsStoreThenRetrievePhase
          (decide (∃ i' : Fin L, isValidStore (step s (.store i)) i'))
          (step s (.store i)) as := by
  simp [isStoreThenRetrieve_def]

@[simp, grind =]
lemma isStoreThenRetrieve_cons_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L)
    (as : List (Action L)) :
    IsStoreThenRetrieve s (.retrieve i :: as) ↔ False := by
  simp [isStoreThenRetrieve_def]

/-- Every phase-restricted store-then-retrieve schedule is a valid flexible schedule. -/
theorem isValidSchedule_of_isStoreThenRetrievePhase {storing : Bool} {C L W N : ℕ}
    {s : PaintShopState C L W N} {acts : List (Action L)}
    (h : IsStoreThenRetrievePhase storing s acts) : IsValidSchedule s acts := by
  induction acts generalizing storing s with
  | nil => simp
  | cons a as ih =>
    cases a with
    | store i =>
      rw [isStoreThenRetrievePhase_cons_store] at h
      rw [isValidSchedule_cons, isValidAction_store]
      exact ⟨h.2.1, ih h.2.2⟩
    | retrieve i =>
      rw [isStoreThenRetrievePhase_cons_retrieve] at h
      rw [isValidSchedule_cons, isValidAction_retrieve]
      exact ⟨h.2.1, ih h.2.2⟩

/-- Every store-then-retrieve schedule is a valid flexible schedule. -/
theorem isValidSchedule_of_isStoreThenRetrieve {C L W N : ℕ}
    {s : PaintShopState C L W N} {acts : List (Action L)}
    (h : IsStoreThenRetrieve s acts) : IsValidSchedule s acts :=
  isValidSchedule_of_isStoreThenRetrievePhase h

/-- Any store-then-retrieve schedule that clears all cars forms a valid complete episode in the
flexible setting, so flexible storage-and-retrieval is always at least as good as
store-then-retrieve. -/
theorem isCompleteEpisode_of_isStoreThenRetrieve {C L W N : ℕ}
    {s : PaintShopState C L W N} {acts : List (Action L)}
    (hstr : IsStoreThenRetrieve s acts) (hrem : remainingCars (run s acts) = 0) :
    IsCompleteEpisode s acts :=
  ⟨isValidSchedule_of_isStoreThenRetrieve hstr, hrem⟩

/-! ### Phase tracking and FIFO/upstream step helpers -/

private def phaseAfter {C L W N : ℕ} (storing : Bool) (s : PaintShopState C L W N) :
    List (Action L) → Bool
  | [] => storing
  | .store i :: as =>
    phaseAfter (decide (∃ i' : Fin L, isValidStore (step s (.store i)) i'))
      (step s (.store i)) as
  | .retrieve i :: as =>
    phaseAfter (decide (∀ i' : Fin L, ¬ isValidRetrieve (step s (.retrieve i)) i'))
      (step s (.retrieve i)) as

private lemma phaseAfter_append (b : Bool) {C L W N : ℕ} (s : PaintShopState C L W N)
    (as bs : List (Action L)) :
    phaseAfter b s (as ++ bs) = phaseAfter (phaseAfter b s as) (run s as) bs := by
  induction as generalizing b s with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih _ _

private lemma isStoreThenRetrievePhase_append (b : Bool) {C L W N : ℕ}
    (s : PaintShopState C L W N) (as bs : List (Action L)) :
    IsStoreThenRetrievePhase b s (as ++ bs) ↔
      IsStoreThenRetrievePhase b s as ∧
        IsStoreThenRetrievePhase (phaseAfter b s as) (run s as) bs := by
  induction as generalizing b s with
  | nil => simp [phaseAfter]
  | cons a as ih =>
    cases a with
    | store i =>
      simp only [List.cons_append, isStoreThenRetrievePhase_cons_store, run_cons, phaseAfter]
      rw [ih]
      tauto
    | retrieve i =>
      simp only [List.cons_append, isStoreThenRetrievePhase_cons_retrieve, run_cons, phaseAfter]
      rw [ih]
      tauto

private lemma isValidStore_iff_of_isWellFormed {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hW : 0 < W) (i : Fin L) :
    isValidStore s i ↔ (fifoList (s.buffer i)).length < W ∧ upstreamList s.upstream ≠ [] := by
  rw [isValidStore_def, laneBack_eq_zero_iff_length_lt (hs.1 i) hW,
    ne_eq, ne_eq, ← upstreamList_eq_nil_iff_headUpstream hs.2]
  simp [hW]

private lemma isValidRetrieve_iff_of_isWellFormed {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (i : Fin L) :
    isValidRetrieve s i ↔ fifoList (s.buffer i) ≠ [] := by
  rw [isValidRetrieve_def, ne_eq, ne_eq, ← fifoList_eq_nil_iff_laneHead (hs.1 i)]

private lemma fifoList_step_store_self {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    fifoList ((step s (.store i)).buffer i) =
      fifoList (s.buffer i) ++ [headUpstream s.upstream] := by
  rw [step_store_valid hi]
  dsimp only
  rw [Function.update_self, fifoList_pushLane (hs.1 i) hi.1 hi.2.1 hi.2.2]

private lemma fifoList_step_store_ne {C L W N : ℕ} {s : PaintShopState C L W N}
    {i k : Fin L} (hi : isValidStore s i) (hk : k ≠ i) :
    fifoList ((step s (.store i)).buffer k) = fifoList (s.buffer k) := by
  rw [step_store_valid hi]
  dsimp only
  rw [Function.update_of_ne hk]

private lemma upstreamList_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    upstreamList (step s (.store i)).upstream = (upstreamList s.upstream).tail := by
  rw [step_store_valid hi]
  dsimp only
  exact upstreamList_shiftUpstream hs.2

private lemma fifoList_step_retrieve_self {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) :
    fifoList ((step s (.retrieve i)).buffer i) = (fifoList (s.buffer i)).tail := by
  rw [step_retrieve_valid hi]
  dsimp only
  rw [Function.update_self, fifoList_shiftLaneRight (hs.1 i)]

private lemma fifoList_step_retrieve_ne {C L W N : ℕ} {s : PaintShopState C L W N}
    {i k : Fin L} (hi : isValidRetrieve s i) (hk : k ≠ i) :
    fifoList ((step s (.retrieve i)).buffer k) = fifoList (s.buffer k) := by
  rw [step_retrieve_valid hi]
  dsimp only
  rw [Function.update_of_ne hk]

private lemma upstreamList_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    {i : Fin L} (hi : isValidRetrieve s i) :
    upstreamList (step s (.retrieve i)).upstream = upstreamList s.upstream := by
  rw [step_retrieve_valid hi]

private lemma sum_fin_update_add {L : ℕ} (f g : Fin L → ℕ) (i : Fin L)
    (hdiff : ∀ k : Fin L, k ≠ i → g k = f k) :
    (∑ k : Fin L, g k) + f i = (∑ k : Fin L, f k) + g i := by
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have hrest : ∑ k ∈ Finset.univ.erase i, g k = ∑ k ∈ Finset.univ.erase i, f k :=
    Finset.sum_congr rfl fun k hk ↦ hdiff k (Finset.mem_erase.mp hk).1
  omega

private def emptySlots {C L W N : ℕ} (s : PaintShopState C L W N) : ℕ :=
  ∑ i : Fin L, (W - (fifoList (s.buffer i)).length)

private def bufferCars {C L W N : ℕ} (s : PaintShopState C L W N) : ℕ :=
  ∑ i : Fin L, (fifoList (s.buffer i)).length

private lemma emptySlots_add_bufferCars {C L W N : ℕ} (s : PaintShopState C L W N) :
    emptySlots s + bufferCars s = L * W := by
  rw [emptySlots, bufferCars, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin L,
      (W - (fifoList (s.buffer i)).length) + (fifoList (s.buffer i)).length = W :=
    fun i ↦ Nat.sub_add_cancel (fifoList_length_le (s.buffer i))
  simp [hterm]

private lemma bufferCars_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    bufferCars (step s (.store i)) = bufferCars s + 1 := by
  have hupd := sum_fin_update_add
    (fun k ↦ (fifoList (s.buffer k)).length)
    (fun k ↦ (fifoList ((step s (.store i)).buffer k)).length)
    i (fun k hk ↦ by rw [fifoList_step_store_ne hi hk])
  rw [fifoList_step_store_self hs hi, List.length_append, List.length_singleton] at hupd
  change bufferCars (step s (.store i)) + (fifoList (s.buffer i)).length =
    bufferCars s + ((fifoList (s.buffer i)).length + 1) at hupd
  omega

private lemma emptySlots_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    emptySlots (step s (.store i)) + 1 = emptySlots s := by
  have h1 := emptySlots_add_bufferCars s
  have h2 := emptySlots_add_bufferCars (step s (.store i))
  have hb := bufferCars_step_store hs hi
  omega

private lemma bufferCars_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) :
    bufferCars (step s (.retrieve i)) + 1 = bufferCars s := by
  have hne : fifoList (s.buffer i) ≠ [] := (isValidRetrieve_iff_of_isWellFormed hs i).mp hi
  have hpos : 0 < (fifoList (s.buffer i)).length := List.length_pos_of_ne_nil hne
  have hupd := sum_fin_update_add
    (fun k ↦ (fifoList (s.buffer k)).length)
    (fun k ↦ (fifoList ((step s (.retrieve i)).buffer k)).length)
    i (fun k hk ↦ by rw [fifoList_step_retrieve_ne hi hk])
  rw [fifoList_step_retrieve_self hs hi, List.length_tail] at hupd
  change bufferCars (step s (.retrieve i)) + (fifoList (s.buffer i)).length =
    bufferCars s + ((fifoList (s.buffer i)).length - 1) at hupd
  omega

private lemma emptySlots_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    emptySlots s = 0 ↔ ∀ i : Fin L, (fifoList (s.buffer i)).length = W := by
  rw [emptySlots, Finset.sum_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by rw [h i, Nat.sub_self]⟩
  have hi := h i (Finset.mem_univ i)
  have hle := fifoList_length_le (s.buffer i)
  omega

private lemma bufferCars_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    bufferCars s = 0 ↔ ∀ i : Fin L, fifoList (s.buffer i) = [] := by
  rw [bufferCars, Finset.sum_eq_zero_iff]
  simp [List.length_eq_zero_iff]

private lemma remainingCars_eq_add_bufferCars {C L W N : ℕ} (s : PaintShopState C L W N) :
    remainingCars s = (upstreamList s.upstream).length + bufferCars s :=
  remainingCars_def s

/-! ### Existence of store-then-retrieve complete episodes -/

private lemma exists_storePhase {C L W N : ℕ} :
    ∀ (k : ℕ) (s : PaintShopState C L W N), IsWellFormed s →
      (upstreamList s.upstream).length = k → (∃ i : Fin L, isValidStore s i) →
      ∃ acts : List (Action L),
        IsStoreThenRetrievePhase true s acts ∧
        phaseAfter true s acts = false ∧
        (upstreamList (run s acts).upstream).length < k ∧
        remainingCars (run s acts) = remainingCars s := by
  intro k
  induction k with
  | zero =>
    intro s hs hlen ⟨i, hi⟩
    have hne : upstreamList s.upstream ≠ [] := by
      rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]
      exact hi.2.2
    exact absurd (List.length_eq_zero_iff.mp hlen) hne
  | succ k ih =>
    intro s hs hlen ⟨i, hi⟩
    let s' := step s (.store i)
    have hs' : IsWellFormed s' := isWellFormed_step hs (.store i)
    have hup' : (upstreamList s'.upstream).length = k := by
      rw [upstreamList_step_store hs hi, List.length_tail, hlen]
      simp
    have hrem' : remainingCars s' = remainingCars s := remainingCars_step_store hs hi
    by_cases hval' : ∃ i' : Fin L, isValidStore s' i'
    · have hdec : decide (∃ i' : Fin L, isValidStore s' i') = true := decide_eq_true hval'
      rcases ih s' hs' hup' hval' with ⟨acts', hstr', hph', hlt', hrem_run'⟩
      refine ⟨.store i :: acts', ?_, ?_, ?_, ?_⟩
      · rw [isStoreThenRetrievePhase_cons_store]
        refine ⟨rfl, hi, ?_⟩
        change IsStoreThenRetrievePhase (decide (∃ i' : Fin L, isValidStore s' i')) s' acts'
        rw [hdec]
        exact hstr'
      · change phaseAfter (decide (∃ i' : Fin L, isValidStore s' i')) s' acts' = false
        rw [hdec]
        exact hph'
      · rw [run_cons]
        exact Nat.lt_succ_of_lt hlt'
      · rw [run_cons]
        exact hrem_run'.trans hrem'
    · have hdec : decide (∃ i' : Fin L, isValidStore s' i') = false := decide_eq_false hval'
      refine ⟨[.store i], by simp [hi], ?_, ?_, hrem'⟩
      · simp only [phaseAfter]
        exact hdec
      · rw [run_cons, run_nil]
        change (upstreamList s'.upstream).length < k + 1
        omega

private lemma exists_retrievePhase {C L W N : ℕ} :
    ∀ (m : ℕ) (s : PaintShopState C L W N), IsWellFormed s →
      bufferCars s = m → (∃ i : Fin L, isValidRetrieve s i) →
      ∃ acts : List (Action L),
        IsStoreThenRetrievePhase false s acts ∧
        (∀ i' : Fin L, fifoList ((run s acts).buffer i') = []) ∧
        phaseAfter false s acts = true ∧
        (upstreamList (run s acts).upstream).length = (upstreamList s.upstream).length := by
  intro m
  induction m with
  | zero =>
    intro s hs hm ⟨i, hi⟩
    have hne : fifoList (s.buffer i) ≠ [] := (isValidRetrieve_iff_of_isWellFormed hs i).mp hi
    exact absurd ((bufferCars_eq_zero_iff s).mp hm i) hne
  | succ m ih =>
    intro s hs hm ⟨i, hi⟩
    let s' := step s (.retrieve i)
    have hs' : IsWellFormed s' := isWellFormed_step hs (.retrieve i)
    have hb' : bufferCars s' = m := by
      have hsub := bufferCars_step_retrieve hs hi
      change bufferCars s' + 1 = bufferCars s at hsub
      omega
    have hup' : (upstreamList s'.upstream).length = (upstreamList s.upstream).length := by
      rw [upstreamList_step_retrieve hi]
    by_cases hval' : ∃ i' : Fin L, isValidRetrieve s' i'
    · have hdec : decide (∀ i' : Fin L, ¬ isValidRetrieve s' i') = false := by simp [hval']
      rcases ih s' hs' hb' hval' with ⟨acts', hstr', hbuf', hph', hup_run'⟩
      refine ⟨.retrieve i :: acts', ?_, hbuf', ?_, hup_run'.trans hup'⟩
      · rw [isStoreThenRetrievePhase_cons_retrieve]
        refine ⟨rfl, hi, ?_⟩
        change IsStoreThenRetrievePhase
          (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s' acts'
        rw [hdec]
        exact hstr'
      · change phaseAfter (decide (∀ i' : Fin L, ¬ isValidRetrieve s' i')) s' acts' = true
        rw [hdec]
        exact hph'
    · have hnone' : ∀ i' : Fin L, ¬ isValidRetrieve s' i' := not_exists.mp hval'
      have hdec : decide (∀ i' : Fin L, ¬ isValidRetrieve s' i') = true := decide_eq_true hnone'
      have hbuf' : ∀ i' : Fin L, fifoList (s'.buffer i') = [] := fun i' ↦ by
        have hnr := hnone' i'
        rwa [isValidRetrieve_iff_of_isWellFormed hs' i', not_not] at hnr
      refine ⟨[.retrieve i], by simp [hi], hbuf', ?_, hup'⟩
      simp only [phaseAfter]
      exact hdec

private lemma exists_isCompleteEpisode_storeThenRetrieve_aux {C L W N : ℕ}
    (hL : 0 < L) (hW : 0 < W) :
    ∀ (k : ℕ) (s : PaintShopState C L W N), IsWellFormed s →
      (∀ i : Fin L, fifoList (s.buffer i) = []) →
      (upstreamList s.upstream).length = k →
      ∃ acts : List (Action L), IsCompleteEpisode s acts ∧ IsStoreThenRetrieve s acts := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs hbuf hup
    cases k with
    | zero =>
      refine ⟨[], ?_, by simp⟩
      rw [isCompleteEpisode_def, run_nil]
      exact ⟨by simp, (remainingCars_eq_zero_iff s).mpr ⟨List.length_eq_zero_iff.mp hup, hbuf⟩⟩
    | succ k' =>
      let i0 : Fin L := ⟨0, hL⟩
      have hne_up : upstreamList s.upstream ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, hup]
        omega
      have hst0 : isValidStore s i0 := by
        rw [isValidStore_iff_of_isWellFormed hs hW i0, hbuf i0, List.length_nil]
        exact ⟨hW, hne_up⟩
      rcases exists_storePhase (k' + 1) s hs hup ⟨i0, hst0⟩ with
        ⟨actsS, hstrS, hphS, hltS, hremS⟩
      let s₁ := run s actsS
      have hs₁ : IsWellFormed s₁ := isWellFormed_run hs actsS
      have hbc₁ : 0 < bufferCars s₁ := by
        have hrem_s : remainingCars s = k' + 1 := by
          rw [remainingCars_eq_add_bufferCars, (bufferCars_eq_zero_iff s).mpr hbuf, add_zero, hup]
        have hrem_s₁ := remainingCars_eq_add_bufferCars s₁
        change remainingCars s₁ = remainingCars s at hremS
        change (upstreamList s₁.upstream).length < k' + 1 at hltS
        omega
      have hret₁ : ∃ i : Fin L, isValidRetrieve s₁ i := by
        by_contra hnone
        push Not at hnone
        have hbuf₁ : ∀ i : Fin L, fifoList (s₁.buffer i) = [] := fun i ↦ by
          have hnr := hnone i
          rwa [isValidRetrieve_iff_of_isWellFormed hs₁ i, not_not] at hnr
        rw [← bufferCars_eq_zero_iff] at hbuf₁
        omega
      rcases exists_retrievePhase (bufferCars s₁) s₁ hs₁ rfl hret₁ with
        ⟨actsR, hstrR, hbuf₂, hphR, hup₂⟩
      let s₂ := run s₁ actsR
      have hs₂ : IsWellFormed s₂ := isWellFormed_run hs₁ actsR
      have hlt₂ : (upstreamList s₂.upstream).length < k' + 1 := by
        change (upstreamList s₂.upstream).length = (upstreamList s₁.upstream).length at hup₂
        change (upstreamList s₁.upstream).length < k' + 1 at hltS
        omega
      rcases ih (upstreamList s₂.upstream).length hlt₂ s₂ hs₂ hbuf₂ rfl with
        ⟨actsTail, hcompTail, hstrTail⟩
      refine ⟨actsS ++ actsR ++ actsTail, ?_⟩
      have hstrAll : IsStoreThenRetrieve s (actsS ++ actsR ++ actsTail) := by
        rw [isStoreThenRetrieve_def, isStoreThenRetrievePhase_append,
          isStoreThenRetrievePhase_append]
        refine ⟨⟨hstrS, by rw [hphS]; exact hstrR⟩, ?_⟩
        rw [phaseAfter_append, hphS, hphR, run_append]
        exact hstrTail
      refine ⟨⟨isValidSchedule_of_isStoreThenRetrieve hstrAll, ?_⟩, hstrAll⟩
      rw [run_append, run_append]
      exact hcompTail.2

/-- Whenever `0 < L` and `0 < W`, every initial state admits a complete store-then-retrieve
episode, ensuring non-vacuity of universal quantifiers over store-then-retrieve schedules. -/
theorem exists_isCompleteEpisode_storeThenRetrieve {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (c : Fin N → Fin C) :
    ∃ acts : List (Action L),
      IsCompleteEpisode (initState C L W N c) acts ∧
      IsStoreThenRetrieve (initState C L W N c) acts := by
  have hbuf : ∀ i : Fin L, fifoList ((initState C L W N c).buffer i) = [] := fun i ↦ by
    rw [fifoList_eq_nil_iff]
    intro j
    exact initState_buffer C L W N c i j
  exact exists_isCompleteEpisode_storeThenRetrieve_aux hL hW
    (upstreamList (initState C L W N c).upstream).length
    (initState C L W N c) (isWellFormed_initState C L W N c) hbuf rfl

/-! ### Color-change concatenation lemmas -/

/-- Exact color-change formula for the concatenation of two nonempty lists. -/
theorem colorChanges_append_of_ne_nil {α : Type*} [DecidableEq α] {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) :
    colorChanges (u ++ v) =
      colorChanges u + (if u.getLast hu = v.head hv then 0 else 1) + colorChanges v := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => exact absurd rfl hv
      | cons b vt =>
        simp only [List.cons_append, List.nil_append, colorChanges_cons_cons,
          colorChanges_singleton, List.getLast_singleton, List.head_cons, zero_add]
        by_cases hab : a = b <;> simp [hab]
    | cons a₂ t' =>
      have ht : a₂ :: t' ≠ [] := List.cons_ne_nil a₂ t'
      have ih' := ih ht
      simp only [List.cons_append, colorChanges_cons_cons, List.getLast_cons ht] at ih' ⊢
      rw [ih']
      omega

/-- Color changes are superadditive under list concatenation: concatenating two lists produces at
least the sum of their individual color changes. -/
theorem colorChanges_add_le_colorChanges_append {α : Type*} [DecidableEq α] (u v : List α) :
    colorChanges u + colorChanges v ≤ colorChanges (u ++ v) := by
  by_cases hu : u = []
  · subst hu
    simp
  · by_cases hv : v = []
    · subst hv
      simp
    · rw [colorChanges_append_of_ne_nil hu hv]
      omega

@[simp]
private lemma colorChanges_replicate {α : Type*} [DecidableEq α] (k : ℕ) (x : α) :
    colorChanges (List.replicate k x) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' => simpa [List.replicate_succ] using ih

private lemma colorChanges_flatten_replicate {α : Type*} [DecidableEq α] {p : List α}
    (hp : p ≠ []) (hmatch : p.getLast hp = p.head hp) :
    ∀ n : ℕ, 0 < n →
      ∃ hne : List.flatten (List.replicate n p) ≠ [],
        (List.flatten (List.replicate n p)).head hne = p.head hp ∧
        (List.flatten (List.replicate n p)).getLast hne = p.getLast hp ∧
        colorChanges (List.flatten (List.replicate n p)) = n * colorChanges p := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _
    cases n with
    | zero => exact ⟨by simpa using hp, by simp, by simp, by simp⟩
    | succ n' =>
      rcases ih (Nat.succ_pos n') with ⟨hne_tail, hhead_tail, hlast_tail, hcc_tail⟩
      have hflat : List.flatten (List.replicate (n' + 2) p) =
          p ++ List.flatten (List.replicate (n' + 1) p) := by
        simp [List.replicate_succ]
      have hne : List.flatten (List.replicate (n' + 2) p) ≠ [] := by
        rw [hflat]
        exact List.append_ne_nil_of_left_ne_nil hp _
      refine ⟨hne, ?_, ?_, ?_⟩
      · simp only [hflat, List.head_append_left hp]
      · simp only [hflat, List.getLast_append_right hne_tail, hlast_tail]
      · rw [hflat, colorChanges_append_of_ne_nil hp hne_tail, hhead_tail, hmatch, hcc_tail]
        simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
        omega

/-! ### Store-then-retrieve block decomposition -/

private lemma str_store_prefix {C L W N : ℕ} (hW : 0 < W) :
    ∀ (m : ℕ) (s : PaintShopState C L W N) (acts : List (Action L)),
      IsWellFormed s → emptySlots s = m → m ≤ (upstreamList s.upstream).length →
      IsCompleteEpisode s acts → IsStoreThenRetrievePhase (decide (0 < m)) s acts →
      ∃ actsS actsRest : List (Action L),
        acts = actsS ++ actsRest ∧ actsS.length = m ∧ IsValidSchedule s actsS ∧
        emptySlots (run s actsS) = 0 ∧
        upstreamList (run s actsS).upstream = (upstreamList s.upstream).drop m ∧
        downstreamSeq s actsS = [] ∧
        IsCompleteEpisode (run s actsS) actsRest ∧
        IsStoreThenRetrievePhase false (run s actsS) actsRest := by
  intro m
  induction m with
  | zero =>
    intro s acts _ hm _ hcomp hstr
    exact ⟨[], acts, rfl, rfl, by simp, hm, by simp, rfl, hcomp, hstr⟩
  | succ m ih =>
    intro s acts hs hm hle hcomp hstr
    rw [decide_eq_true (Nat.succ_pos m)] at hstr
    cases acts with
    | nil =>
      have hrem0 := hcomp.2
      rw [remainingCars_eq_zero_iff] at hrem0
      have hlen0 : (upstreamList s.upstream).length = 0 := List.length_eq_zero_iff.mpr hrem0.1
      omega
    | cons a tail =>
      cases a with
      | retrieve i =>
        rw [isStoreThenRetrievePhase_cons_retrieve] at hstr
        exact absurd hstr.1 (by decide)
      | store i =>
        rw [isStoreThenRetrievePhase_cons_store] at hstr
        have hi : isValidStore s i := hstr.2.1
        let s' := step s (.store i)
        have hs' : IsWellFormed s' := isWellFormed_step hs (.store i)
        have hm' : emptySlots s' = m := by
          have hsub := emptySlots_step_store hs hi
          change emptySlots s' + 1 = emptySlots s at hsub
          omega
        have hup' : upstreamList s'.upstream = (upstreamList s.upstream).tail :=
          upstreamList_step_store hs hi
        have hne_up : upstreamList s.upstream ≠ [] := by
          rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]
          exact hi.2.2
        have hle' : m ≤ (upstreamList s'.upstream).length := by
          rw [hup', List.length_tail]
          omega
        have hcomp' : IsCompleteEpisode s' tail := by
          rw [isCompleteEpisode_def, isValidSchedule_cons, run_cons] at hcomp
          exact ⟨hcomp.1.2, hcomp.2⟩
        have hphase_eq : decide (∃ i' : Fin L, isValidStore s' i') = decide (0 < m) := by
          cases m with
          | zero =>
            have hnone : ∀ i' : Fin L, ¬ isValidStore s' i' := fun i' hv' ↦ by
              rw [isValidStore_iff_of_isWellFormed hs' hW i'] at hv'
              have hfull := (emptySlots_eq_zero_iff s').mp hm' i'
              omega
            simp [hnone]
          | succ m' =>
            have hex : ∃ i' : Fin L, isValidStore s' i' := by
              have hne_slots : ¬ ∀ i' : Fin L, (fifoList (s'.buffer i')).length = W := fun hall ↦ by
                have hz := (emptySlots_eq_zero_iff s').mpr hall
                omega
              push Not at hne_slots
              rcases hne_slots with ⟨i', hne_len⟩
              have hlt_len : (fifoList (s'.buffer i')).length < W :=
                lt_of_le_of_ne (fifoList_length_le (s'.buffer i')) hne_len
              have hne_up' : upstreamList s'.upstream ≠ [] := by
                rw [← List.length_pos_iff_ne_nil]
                omega
              exact ⟨i', (isValidStore_iff_of_isWellFormed hs' hW i').mpr ⟨hlt_len, hne_up'⟩⟩
            simp [hex]
        have hstr' : IsStoreThenRetrievePhase (decide (0 < m)) s' tail := by
          rw [← hphase_eq]
          exact hstr.2.2
        rcases ih s' tail hs' hm' hle' hcomp' hstr' with
          ⟨actsS', actsRest, htail, hlen', hvS', hempty', hdrop', hds', hcompRest, hstrRest⟩
        refine ⟨.store i :: actsS', actsRest, by simp [htail], by simp [hlen'], ?_,
          hempty', ?_, ?_, hcompRest, hstrRest⟩
        · rw [isValidSchedule_cons, isValidAction_store]
          exact ⟨hi, hvS'⟩
        · rw [run_cons, hdrop', hup']
          cases hL : upstreamList s.upstream with
          | nil => exact absurd hL hne_up
          | cons hd tl => simp
        · rw [downstreamSeq_cons_store]
          simp only [hi, ↓reduceIte]
          exact hds'

private lemma str_retrieve_prefix {C L W N : ℕ} :
    ∀ (r : ℕ) (s : PaintShopState C L W N) (acts : List (Action L)),
      IsWellFormed s → bufferCars s = r →
      IsCompleteEpisode s acts → IsStoreThenRetrievePhase (decide (r = 0)) s acts →
      ∃ actsR actsRest : List (Action L),
        acts = actsR ++ actsRest ∧ actsR.length = r ∧ IsValidSchedule s actsR ∧
        (∀ i : Fin L, fifoList ((run s actsR).buffer i) = []) ∧
        (run s actsR).upstream = s.upstream ∧
        IsCompleteEpisode (run s actsR) actsRest ∧
        IsStoreThenRetrieve (run s actsR) actsRest := by
  intro r
  induction r with
  | zero =>
    intro s acts _ hr hcomp hstr
    exact ⟨[], acts, rfl, rfl, by simp, (bufferCars_eq_zero_iff s).mp hr, rfl, hcomp, hstr⟩
  | succ r ih =>
    intro s acts hs hr hcomp hstr
    rw [decide_eq_false (Nat.succ_ne_zero r)] at hstr
    cases acts with
    | nil =>
      have hrem0 : remainingCars s = 0 := by simpa using hcomp.2
      rw [remainingCars_eq_add_bufferCars, hr] at hrem0
      omega
    | cons a tail =>
      cases a with
      | store i =>
        rw [isStoreThenRetrievePhase_cons_store] at hstr
        exact absurd hstr.1 (by decide)
      | retrieve i =>
        rw [isStoreThenRetrievePhase_cons_retrieve] at hstr
        have hi : isValidRetrieve s i := hstr.2.1
        let s' := step s (.retrieve i)
        have hs' : IsWellFormed s' := isWellFormed_step hs (.retrieve i)
        have hr' : bufferCars s' = r := by
          have hsub := bufferCars_step_retrieve hs hi
          change bufferCars s' + 1 = bufferCars s at hsub
          omega
        have hcomp' : IsCompleteEpisode s' tail := by
          rw [isCompleteEpisode_def, isValidSchedule_cons, run_cons] at hcomp
          exact ⟨hcomp.1.2, hcomp.2⟩
        have hphase_eq : decide (∀ i' : Fin L, ¬ isValidRetrieve s' i') = decide (r = 0) := by
          refine decide_eq_decide.mpr ?_
          have hbuf_iff : (∀ i' : Fin L, ¬ isValidRetrieve s' i') ↔
              ∀ i' : Fin L, fifoList (s'.buffer i') = [] :=
            forall_congr' fun i' ↦ by rw [isValidRetrieve_iff_of_isWellFormed hs' i', not_not]
          rw [hbuf_iff, ← bufferCars_eq_zero_iff, hr']
        have hstr' : IsStoreThenRetrievePhase (decide (r = 0)) s' tail := by
          rw [← hphase_eq]
          exact hstr.2.2
        rcases ih s' tail hs' hr' hcomp' hstr' with
          ⟨actsR', actsRest, htail, hlen', hvR', hbuf', hup', hcompRest, hstrRest⟩
        refine ⟨.retrieve i :: actsR', actsRest, by simp [htail], by simp [hlen'], ?_,
          hbuf', ?_, hcompRest, hstrRest⟩
        · rw [isValidSchedule_cons, isValidAction_retrieve]
          exact ⟨hi, hvR'⟩
        · rw [run_cons, hup']
          dsimp only [s']
          rw [step_retrieve_valid hi]

private lemma str_block_split {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    {s : PaintShopState C L W N} {acts : List (Action L)}
    (hs : IsWellFormed s) (hempty : ∀ i : Fin L, fifoList (s.buffer i) = [])
    (hle : L * W ≤ (upstreamList s.upstream).length)
    (hcomp : IsCompleteEpisode s acts) (hstr : IsStoreThenRetrieve s acts) :
    ∃ actsS actsR actsRest : List (Action L),
      downstreamSeq s acts =
        downstreamSeq (run s actsS) actsR ++ downstreamSeq (run s (actsS ++ actsR)) actsRest ∧
      Multiset.ofList (downstreamSeq (run s actsS) actsR) =
        Multiset.ofList ((upstreamList s.upstream).take (L * W)) ∧
      (∀ i : Fin L, fifoList ((run s (actsS ++ actsR)).buffer i) = []) ∧
      upstreamList (run s (actsS ++ actsR)).upstream = (upstreamList s.upstream).drop (L * W) ∧
      IsCompleteEpisode (run s (actsS ++ actsR)) actsRest ∧
      IsStoreThenRetrieve (run s (actsS ++ actsR)) actsRest := by
  have hLW : 0 < L * W := Nat.mul_pos hL hW
  have hempty_slots : emptySlots s = L * W := by
    have hsum := emptySlots_add_bufferCars s
    have hbc := (bufferCars_eq_zero_iff s).mpr hempty
    omega
  rcases str_store_prefix hW (L * W) s acts hs hempty_slots hle hcomp
      (by rw [decide_eq_true hLW]; exact hstr) with
    ⟨actsS, mid, hacts1, _, _, hemptyS, hdropS, hdsS, hcompMid, hstrMid⟩
  let s₁ := run s actsS
  have hs₁ : IsWellFormed s₁ := isWellFormed_run hs actsS
  have hbc₁ : bufferCars s₁ = L * W := by
    have hsum := emptySlots_add_bufferCars s₁
    change emptySlots s₁ = 0 at hemptyS
    omega
  rcases str_retrieve_prefix (L * W) s₁ mid hs₁ hbc₁ hcompMid
      (by rw [decide_eq_false (Nat.ne_of_gt hLW)]; exact hstrMid) with
    ⟨actsR, actsRest, hacts2, _, _, hbuf₂, hup₂, hcompRest, hstrRest⟩
  let s₂ := run s₁ actsR
  have hms_s : carMultiset s = Multiset.ofList (upstreamList s.upstream) := by
    rw [carMultiset_def]
    have hsum0 : ∑ i : Fin L, Multiset.ofList (fifoList (s.buffer i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hempty i]
    rw [hsum0, add_zero]
  have hms_s₁ : carMultiset s₁ = Multiset.ofList (upstreamList s.upstream) := by
    have hcons := carMultiset_run_add_downstreamSeq hs actsS
    rw [hdsS, Multiset.coe_nil, add_zero] at hcons
    exact hcons.trans hms_s
  have hms_s₂ : carMultiset s₂ = Multiset.ofList (upstreamList s₁.upstream) := by
    rw [carMultiset_def, hup₂]
    have hsum0 : ∑ i : Fin L, Multiset.ofList (fifoList (s₂.buffer i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        change Multiset.ofList (fifoList ((run s₁ actsR).buffer i)) = 0
        rw [hbuf₂ i, Multiset.coe_nil]
    rw [hsum0, add_zero]
  have hms_ret : Multiset.ofList (downstreamSeq s₁ actsR) =
      Multiset.ofList ((upstreamList s.upstream).take (L * W)) := by
    have hcons := carMultiset_run_add_downstreamSeq hs₁ actsR
    change carMultiset s₂ + Multiset.ofList (downstreamSeq s₁ actsR) = carMultiset s₁ at hcons
    rw [hms_s₂, hms_s₁, hdropS] at hcons
    have hsplit : Multiset.ofList (upstreamList s.upstream) =
        Multiset.ofList ((upstreamList s.upstream).drop (L * W)) +
          Multiset.ofList ((upstreamList s.upstream).take (L * W)) := by
      conv_lhs => rw [← List.take_append_drop (L * W) (upstreamList s.upstream)]
      rw [← Multiset.coe_add]
      abel
    rw [hsplit] at hcons
    exact add_left_cancel hcons
  refine ⟨actsS, actsR, actsRest, ?_, hms_ret, ?_, ?_, ?_, ?_⟩
  · rw [hacts1, downstreamSeq_append, hdsS, List.nil_append, hacts2, downstreamSeq_append,
      run_append]
  · simpa [run_append] using hbuf₂
  · rw [run_append]
    change upstreamList s₂.upstream = _
    rw [hup₂]
    exact hdropS
  · simpa [run_append] using hcompRest
  · simpa [run_append] using hstrRest

private lemma colorChanges_ge_of_block_list {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    {c1 c2 : Fin (C + 1)} (hc : c1 ≠ c2) :
    ∀ (blocks : List (List (Fin (C + 1)))) (s : PaintShopState C L W N) (acts : List (Action L)),
      (∀ blk ∈ blocks, blk.length = L * W ∧ c1 ∈ blk ∧ c2 ∈ blk) →
      IsWellFormed s → (∀ i : Fin L, fifoList (s.buffer i) = []) →
      upstreamList s.upstream = List.flatten blocks →
      IsCompleteEpisode s acts → IsStoreThenRetrieve s acts →
      blocks.length ≤ colorChanges (downstreamSeq s acts) := by
  intro blocks
  induction blocks with
  | nil => intro _ _ _ _ _ _ _ _; simp
  | cons blk rest ih =>
    intro s acts hblks hs hempty hup hcomp hstr
    have hblk := hblks blk List.mem_cons_self
    have hrest : ∀ b ∈ rest, b.length = L * W ∧ c1 ∈ b ∧ c2 ∈ b :=
      fun b hb ↦ hblks b (List.mem_cons_of_mem _ hb)
    have hle : L * W ≤ (upstreamList s.upstream).length := by
      rw [hup, List.flatten_cons, List.length_append, hblk.1]
      omega
    rcases str_block_split hL hW hs hempty hle hcomp hstr with
      ⟨actsS, actsR, actsRest, hds, hms, hbuf₂, hup₂, hcompRest, hstrRest⟩
    have htake : (upstreamList s.upstream).take (L * W) = blk := by
      rw [hup, List.flatten_cons, List.take_left' hblk.1]
    have hdrop : (upstreamList s.upstream).drop (L * W) = List.flatten rest := by
      rw [hup, List.flatten_cons, List.drop_left' hblk.1]
    rw [htake] at hms
    have hcc1 : 1 ≤ colorChanges (downstreamSeq (run s actsS) actsR) :=
      one_le_colorChanges_of_ne
        (by rw [← Multiset.mem_coe, hms, Multiset.mem_coe]; exact hblk.2.1)
        (by rw [← Multiset.mem_coe, hms, Multiset.mem_coe]; exact hblk.2.2) hc
    have hih := ih (run s (actsS ++ actsR)) actsRest hrest
      (isWellFormed_run hs (actsS ++ actsR)) hbuf₂ (hup₂.trans hdrop) hcompRest hstrRest
    rw [hds, List.length_cons]
    have hadd := colorChanges_add_le_colorChanges_append
      (downstreamSeq (run s actsS) actsR) (downstreamSeq (run s (actsS ++ actsR)) actsRest)
    omega

/-! ### Flexible bypass and flushing construction -/

private def passActs {L : ℕ} (i₁ : Fin L) (m : ℕ) : List (Action L) :=
  List.flatten (List.replicate m [.store i₁, .retrieve i₁])

private def chunkActs {L : ℕ} (i₀ i₁ : Fin L) (m : ℕ) : List (Action L) :=
  .store i₀ :: passActs i₁ m

private def halfBodyActs {L : ℕ} (i₀ i₁ : Fin L) (W m : ℕ) : List (Action L) :=
  List.flatten (List.replicate W (chunkActs i₀ i₁ m))

private def halfPairActs {L : ℕ} (i₀ i₁ : Fin L) (W m : ℕ) : List (Action L) :=
  halfBodyActs i₀ i₁ W m ++ List.replicate W (.retrieve i₀)

private lemma passThroughLane_spec {C L W N : ℕ} (hW : 0 < W) (i₁ : Fin L) (x : Fin (C + 1)) :
    ∀ (m : ℕ) (s : PaintShopState C L W N) (rest : List (Fin (C + 1))),
      IsWellFormed s → fifoList (s.buffer i₁) = [] →
      upstreamList s.upstream = List.replicate m x ++ rest →
      IsValidSchedule s (passActs i₁ m) ∧
      fifoList ((run s (passActs i₁ m)).buffer i₁) = [] ∧
      (∀ k : Fin L, k ≠ i₁ → fifoList ((run s (passActs i₁ m)).buffer k) = fifoList (s.buffer k)) ∧
      upstreamList (run s (passActs i₁ m)).upstream = rest ∧
      downstreamSeq s (passActs i₁ m) = List.replicate m x := by
  intro m
  induction m with
  | zero => intro s rest _ hi₁ hup; simp [passActs, hi₁, hup]
  | succ m ih =>
    intro s rest hs hi₁ hup
    have hup_cons : upstreamList s.upstream = x :: (List.replicate m x ++ rest) := by
      simpa [List.replicate_succ] using hup
    have hst : isValidStore s i₁ := by
      rw [isValidStore_iff_of_isWellFormed hs hW i₁, hi₁, List.length_nil]
      exact ⟨hW, by simp [hup_cons]⟩
    have hhead_up : headUpstream s.upstream = x := by
      rw [← headD_upstreamList_of_isLeftAligned hs.2, hup_cons]
      rfl
    let s₁ := step s (.store i₁)
    have hs₁ : IsWellFormed s₁ := isWellFormed_step hs (.store i₁)
    have hi₁_1 : fifoList (s₁.buffer i₁) = [x] := by
      rw [fifoList_step_store_self hs hst, hi₁, hhead_up, List.nil_append]
    have hret : isValidRetrieve s₁ i₁ := by
      rw [isValidRetrieve_iff_of_isWellFormed hs₁ i₁, hi₁_1]
      exact List.cons_ne_nil x []
    have hhead_lane : laneHead (s₁.buffer i₁) = x := by
      rw [← headD_fifoList_of_isRightAligned (hs₁.1 i₁), hi₁_1]
      rfl
    let s₂ := step s₁ (.retrieve i₁)
    have hs₂ : IsWellFormed s₂ := isWellFormed_step hs₁ (.retrieve i₁)
    have hi₁_2 : fifoList (s₂.buffer i₁) = [] := by
      rw [fifoList_step_retrieve_self hs₁ hret, hi₁_1]
      rfl
    have hup₂ : upstreamList s₂.upstream = List.replicate m x ++ rest := by
      rw [upstreamList_step_retrieve hret, upstreamList_step_store hs hst, hup_cons]
      rfl
    rcases ih s₂ rest hs₂ hi₁_2 hup₂ with ⟨hv_ih, hi₁_ih, hne_ih, hup_ih, hds_ih⟩
    have hpass : passActs i₁ (m + 1) = [.store i₁, .retrieve i₁] ++ passActs i₁ m := by
      simp [passActs, List.replicate_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpass, isValidSchedule_append, isValidSchedule_cons, isValidSchedule_cons,
        isValidSchedule_nil, isValidAction_store, isValidAction_retrieve, run_cons, run_cons,
        run_nil]
      exact ⟨⟨hst, hret, trivial⟩, hv_ih⟩
    · simpa [hpass, run_append, run_cons] using hi₁_ih
    · intro k hk
      rw [hpass, run_append, run_cons, run_cons, run_nil]
      change fifoList ((run s₂ (passActs i₁ m)).buffer k) = fifoList (s.buffer k)
      rw [hne_ih k hk, fifoList_step_retrieve_ne hret hk, fifoList_step_store_ne hst hk]
    · simpa [hpass, run_append, run_cons] using hup_ih
    · rw [hpass, downstreamSeq_append]
      have h1 : downstreamSeq s [.store i₁, .retrieve i₁] = [x] := by
        rw [downstreamSeq_cons_store]
        simp only [hst, ↓reduceIte]
        change downstreamSeq s₁ [.retrieve i₁] = [x]
        rw [downstreamSeq_cons_retrieve]
        simp only [hret, ↓reduceIte, hhead_lane, downstreamSeq_nil]
      rw [h1, run_cons, run_cons, run_nil]
      change [x] ++ downstreamSeq s₂ (passActs i₁ m) = List.replicate (m + 1) x
      rw [hds_ih, List.singleton_append, List.replicate_succ]

private lemma halfBodyActs_spec {C L W N : ℕ} (hW : 0 < W) {i₀ i₁ : Fin L} (hne : i₁ ≠ i₀)
    (y x : Fin (C + 1)) (m : ℕ) :
    ∀ (k : ℕ) (s : PaintShopState C L W N) (rest : List (Fin (C + 1))),
      IsWellFormed s → (fifoList (s.buffer i₀)).length + k ≤ W → fifoList (s.buffer i₁) = [] →
      upstreamList s.upstream =
        List.flatten (List.replicate k (y :: List.replicate m x)) ++ rest →
      IsValidSchedule s (halfBodyActs i₀ i₁ k m) ∧
      fifoList ((run s (halfBodyActs i₀ i₁ k m)).buffer i₀) =
        fifoList (s.buffer i₀) ++ List.replicate k y ∧
      fifoList ((run s (halfBodyActs i₀ i₁ k m)).buffer i₁) = [] ∧
      (∀ j : Fin L, j ≠ i₀ → j ≠ i₁ →
        fifoList ((run s (halfBodyActs i₀ i₁ k m)).buffer j) = fifoList (s.buffer j)) ∧
      upstreamList (run s (halfBodyActs i₀ i₁ k m)).upstream = rest ∧
      downstreamSeq s (halfBodyActs i₀ i₁ k m) = List.replicate (k * m) x := by
  intro k
  induction k with
  | zero => intro s rest _ _ hi₁ hup; simp [halfBodyActs, hi₁, hup]
  | succ k ih =>
    intro s rest hs hcap hi₁ hup
    have hup_cons : upstreamList s.upstream =
        y :: (List.replicate m x ++
          (List.flatten (List.replicate k (y :: List.replicate m x)) ++ rest)) := by
      simpa [List.replicate_succ, List.append_assoc] using hup
    have hst : isValidStore s i₀ := by
      rw [isValidStore_iff_of_isWellFormed hs hW i₀]
      exact ⟨by omega, by simp [hup_cons]⟩
    have hhead_up : headUpstream s.upstream = y := by
      rw [← headD_upstreamList_of_isLeftAligned hs.2, hup_cons]
      rfl
    let s₁ := step s (.store i₀)
    have hs₁ : IsWellFormed s₁ := isWellFormed_step hs (.store i₀)
    have hi₀_1 : fifoList (s₁.buffer i₀) = fifoList (s.buffer i₀) ++ [y] := by
      rw [fifoList_step_store_self hs hst, hhead_up]
    have hi₁_1 : fifoList (s₁.buffer i₁) = [] := by
      rw [fifoList_step_store_ne hst hne, hi₁]
    have hup₁ : upstreamList s₁.upstream =
        List.replicate m x ++
          (List.flatten (List.replicate k (y :: List.replicate m x)) ++ rest) := by
      rw [upstreamList_step_store hs hst, hup_cons]
      rfl
    rcases passThroughLane_spec hW i₁ x m s₁ _ hs₁ hi₁_1 hup₁ with
      ⟨hv_pass, hi₁_2, hne_pass, hup₂, hds_pass⟩
    let s₂ := run s₁ (passActs i₁ m)
    have hs₂ : IsWellFormed s₂ := isWellFormed_run hs₁ (passActs i₁ m)
    have hi₀_2 : fifoList (s₂.buffer i₀) = fifoList (s.buffer i₀) ++ [y] := by
      rw [hne_pass i₀ hne.symm, hi₀_1]
    have hcap₂ : (fifoList (s₂.buffer i₀)).length + k ≤ W := by
      rw [hi₀_2, List.length_append, List.length_singleton]
      omega
    rcases ih s₂ rest hs₂ hcap₂ hi₁_2 hup₂ with
      ⟨hv_ih, hi₀_ih, hi₁_ih, hother_ih, hup_ih, hds_ih⟩
    have hacts_eq : halfBodyActs i₀ i₁ (k + 1) m =
        chunkActs i₀ i₁ m ++ halfBodyActs i₀ i₁ k m := by
      simp [halfBodyActs, List.replicate_succ]
    have hrun_chunk : run s (chunkActs i₀ i₁ m) = s₂ := by rw [chunkActs, run_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hacts_eq, isValidSchedule_append, chunkActs, isValidSchedule_cons, isValidAction_store]
      exact ⟨⟨hst, hv_pass⟩, by simpa [hrun_chunk] using hv_ih⟩
    · rw [hacts_eq, run_append, hrun_chunk, hi₀_ih, hi₀_2, List.append_assoc,
        List.singleton_append, ← List.replicate_succ]
    · rw [hacts_eq, run_append, hrun_chunk]; exact hi₁_ih
    · intro j hj₀ hj₁
      rw [hacts_eq, run_append, hrun_chunk, hother_ih j hj₀ hj₁, hne_pass j hj₁,
        fifoList_step_store_ne hst hj₀]
    · rw [hacts_eq, run_append, hrun_chunk]; exact hup_ih
    · rw [hacts_eq, downstreamSeq_append, hrun_chunk]
      have h1 : downstreamSeq s (chunkActs i₀ i₁ m) = List.replicate m x := by
        rw [chunkActs, downstreamSeq_cons_store]
        simp only [hst, ↓reduceIte]
        exact hds_pass
      rw [h1, hds_ih, ← List.replicate_add]
      congr 1
      rw [Nat.add_mul, Nat.one_mul]
      omega

private lemma flushLane_spec {C L W N : ℕ} (i₀ : Fin L) (y : Fin (C + 1)) :
    ∀ (k : ℕ) (s : PaintShopState C L W N),
      IsWellFormed s → fifoList (s.buffer i₀) = List.replicate k y →
      IsValidSchedule s (List.replicate k (.retrieve i₀)) ∧
      fifoList ((run s (List.replicate k (.retrieve i₀))).buffer i₀) = [] ∧
      (∀ j : Fin L, j ≠ i₀ →
        fifoList ((run s (List.replicate k (.retrieve i₀))).buffer j) = fifoList (s.buffer j)) ∧
      upstreamList (run s (List.replicate k (.retrieve i₀))).upstream = upstreamList s.upstream ∧
      downstreamSeq s (List.replicate k (.retrieve i₀)) = List.replicate k y := by
  intro k
  induction k with
  | zero => intro s _ hbuf; simp [hbuf]
  | succ k ih =>
    intro s hs hbuf
    have hbuf_cons : fifoList (s.buffer i₀) = y :: List.replicate k y := by
      simpa [List.replicate_succ] using hbuf
    have hret : isValidRetrieve s i₀ := by
      rw [isValidRetrieve_iff_of_isWellFormed hs i₀, hbuf_cons]
      exact List.cons_ne_nil y _
    have hhead : laneHead (s.buffer i₀) = y := by
      rw [← headD_fifoList_of_isRightAligned (hs.1 i₀), hbuf_cons]
      rfl
    let s₁ := step s (.retrieve i₀)
    have hs₁ : IsWellFormed s₁ := isWellFormed_step hs (.retrieve i₀)
    have hbuf₁ : fifoList (s₁.buffer i₀) = List.replicate k y := by
      rw [fifoList_step_retrieve_self hs hret, hbuf_cons]
      rfl
    rcases ih s₁ hs₁ hbuf₁ with ⟨hv_ih, hi₀_ih, hne_ih, hup_ih, hds_ih⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.replicate_succ, isValidSchedule_cons, isValidAction_retrieve]
      exact ⟨hret, hv_ih⟩
    · simpa [List.replicate_succ, run_cons] using hi₀_ih
    · intro j hj
      rw [List.replicate_succ, run_cons]
      change fifoList ((run s₁ (List.replicate k (.retrieve i₀))).buffer j) = fifoList (s.buffer j)
      rw [hne_ih j hj, fifoList_step_retrieve_ne hret hj]
    · rw [List.replicate_succ, run_cons]
      change upstreamList (run s₁ (List.replicate k (.retrieve i₀))).upstream =
        upstreamList s.upstream
      rw [hup_ih, upstreamList_step_retrieve hret]
    · rw [List.replicate_succ, downstreamSeq_cons_retrieve]
      simp only [hret, ↓reduceIte, hhead]
      change y :: downstreamSeq s₁ (List.replicate k (.retrieve i₀)) = List.replicate (k + 1) y
      rw [hds_ih, ← List.replicate_succ]

private lemma halfPairActs_spec {C L W N : ℕ} (hW : 0 < W) {i₀ i₁ : Fin L} (hne : i₁ ≠ i₀)
    (y x : Fin (C + 1)) (m : ℕ) (s : PaintShopState C L W N) (rest : List (Fin (C + 1)))
    (hs : IsWellFormed s) (hempty : ∀ j : Fin L, fifoList (s.buffer j) = [])
    (hup : upstreamList s.upstream =
      List.flatten (List.replicate W (y :: List.replicate m x)) ++ rest) :
    IsValidSchedule s (halfPairActs i₀ i₁ W m) ∧
    (∀ j : Fin L, fifoList ((run s (halfPairActs i₀ i₁ W m)).buffer j) = []) ∧
    upstreamList (run s (halfPairActs i₀ i₁ W m)).upstream = rest ∧
    downstreamSeq s (halfPairActs i₀ i₁ W m) = List.replicate (W * m) x ++ List.replicate W y := by
  have hcap : (fifoList (s.buffer i₀)).length + W ≤ W := by
    rw [hempty i₀, List.length_nil, zero_add]
  rcases halfBodyActs_spec hW hne y x m W s rest hs hcap (hempty i₁) hup with
    ⟨hv_body, hi₀_body, hi₁_body, hother_body, hup_body, hds_body⟩
  let s₁ := run s (halfBodyActs i₀ i₁ W m)
  have hs₁ : IsWellFormed s₁ := isWellFormed_run hs (halfBodyActs i₀ i₁ W m)
  have hi₀_eq : fifoList (s₁.buffer i₀) = List.replicate W y := by
    change fifoList ((run s (halfBodyActs i₀ i₁ W m)).buffer i₀) = _
    rw [hi₀_body, hempty i₀, List.nil_append]
  rcases flushLane_spec i₀ y W s₁ hs₁ hi₀_eq with
    ⟨hv_flush, hi₀_flush, hother_flush, hup_flush, hds_flush⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [halfPairActs, isValidSchedule_append]; exact ⟨hv_body, hv_flush⟩
  · intro j
    rw [halfPairActs, run_append]
    by_cases hj₀ : j = i₀
    · subst hj₀; exact hi₀_flush
    · rw [hother_flush j hj₀]
      by_cases hj₁ : j = i₁
      · subst hj₁; exact hi₁_body
      · change fifoList ((run s (halfBodyActs i₀ i₁ W m)).buffer j) = []
        rw [hother_body j hj₀ hj₁, hempty j]
  · rw [halfPairActs, run_append]; exact hup_flush.trans hup_body
  · rw [halfPairActs, downstreamSeq_append]
    change downstreamSeq s (halfBodyActs i₀ i₁ W m) ++
        downstreamSeq s₁ (List.replicate W (.retrieve i₀)) = _
    rw [hds_body, hds_flush]

private lemma upstreamList_initState_ofFn {C L W N : ℕ} (l : List (Fin C)) (hl : l.length = N) :
    upstreamList (initState C L W N (fun k ↦ l[k.val]'(by rw [hl]; exact k.isLt))).upstream =
      l.map Fin.succ := by
  rw [upstreamList_def]
  have hmap :
      (List.finRange N).map
          (initState C L W N (fun k ↦ l[k.val]'(by rw [hl]; exact k.isLt))).upstream =
        l.map Fin.succ := by
    apply List.ext_getElem
    · simp [hl]
    · intro k hk₁ hk₂
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, initState_upstream]
  rw [hmap, List.filter_eq_self]
  intro c hc
  rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
  simp [Fin.succ_ne_zero]

/-! ### Two-color `2 × 2` separation instance -/

/-- Upstream color assignment `[2, 1, 1, 1, 2, 1, 1, 1]` (`0`-indexed in `Fin 2`) on a `2 × 2`
buffer. -/
def example1Sequence : Fin 8 → Fin 2 := ![1, 0, 0, 0, 1, 0, 0, 0]

/-- Explicit 16-action flexible schedule achieving `1` color change on `example1Sequence` with a
`2 × 2` buffer: parks both `2`s in lane `0`, passes each run of three `1`s through lane `1`, and
flushes lane `0`. -/
def example1FlexActs : List (Action 2) :=
  [.store 0, .store 1, .retrieve 1, .store 1, .retrieve 1, .store 1, .retrieve 1,
   .store 0, .store 1, .retrieve 1, .store 1, .retrieve 1, .store 1, .retrieve 1,
   .retrieve 0, .retrieve 0]

private lemma upstreamList_example1 :
    upstreamList (initState 2 2 2 8 example1Sequence).upstream = [2, 1, 1, 1, 2, 1, 1, 1] := by
  have hfin : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [upstreamList_def, hfin]
  have hmap :
      ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map
          (initState 2 2 2 8 example1Sequence).upstream =
        [2, 1, 1, 1, 2, 1, 1, 1] := by
    simp only [List.map_cons, List.map_nil, initState_upstream]
    rfl
  rw [hmap]
  decide

private lemma example1_halfPair_spec :
    IsValidSchedule (initState 2 2 2 8 example1Sequence) (halfPairActs 0 1 2 3) ∧
    (∀ j : Fin 2,
      fifoList ((run (initState 2 2 2 8 example1Sequence) (halfPairActs 0 1 2 3)).buffer j) = []) ∧
    upstreamList (run (initState 2 2 2 8 example1Sequence) (halfPairActs 0 1 2 3)).upstream =
      [] ∧
    downstreamSeq (initState 2 2 2 8 example1Sequence) (halfPairActs 0 1 2 3) =
      List.replicate 6 (1 : Fin 3) ++ List.replicate 2 (2 : Fin 3) := by
  have hempty : ∀ j : Fin 2, fifoList ((initState 2 2 2 8 example1Sequence).buffer j) = [] := by
    intro j
    rw [fifoList_eq_nil_iff]
    intro k
    exact initState_buffer 2 2 2 8 example1Sequence j k
  have hup : upstreamList (initState 2 2 2 8 example1Sequence).upstream =
      List.flatten (List.replicate 2 ((2 : Fin 3) :: List.replicate 3 (1 : Fin 3))) ++ [] := by
    rw [upstreamList_example1]; rfl
  exact halfPairActs_spec (by omega : 0 < 2) (by decide : (1 : Fin 2) ≠ 0)
    (2 : Fin 3) (1 : Fin 3) 3 (initState 2 2 2 8 example1Sequence) []
    (isWellFormed_initState 2 2 2 8 example1Sequence) hempty hup

/-- The explicit flexible schedule `example1FlexActs` forms a complete valid episode from
`initState 2 2 2 8 example1Sequence`. -/
theorem example1_flex_isCompleteEpisode :
    IsCompleteEpisode (initState 2 2 2 8 example1Sequence) example1FlexActs := by
  have hacts : example1FlexActs = halfPairActs 0 1 2 3 := rfl
  have hspec := example1_halfPair_spec
  rw [hacts, isCompleteEpisode_def, remainingCars_eq_zero_iff]
  exact ⟨hspec.1, hspec.2.2.1, hspec.2.1⟩

/-- The explicit flexible schedule `example1FlexActs` incurs exactly `1` color change on
`example1Sequence`. -/
theorem example1_flex_colorChanges :
    colorChanges (downstreamSeq (initState 2 2 2 8 example1Sequence) example1FlexActs) = 1 := by
  have hacts : example1FlexActs = halfPairActs 0 1 2 3 := rfl
  rw [hacts, example1_halfPair_spec.2.2.2]
  have hu : List.replicate 6 (1 : Fin 3) ≠ [] := by decide
  have hv : List.replicate 2 (2 : Fin 3) ≠ [] := by decide
  rw [colorChanges_append_of_ne_nil hu hv, colorChanges_replicate, colorChanges_replicate,
    List.eq_of_mem_replicate (List.getLast_mem hu), List.eq_of_mem_replicate (List.head_mem hv)]
  decide

/-- Every complete store-then-retrieve episode on `example1Sequence` with a `2 × 2` buffer incurs
at least `2` color changes. -/
theorem example1_str_colorChanges_ge_two :
    ∀ actsSTR : List (Action 2),
      IsCompleteEpisode (initState 2 2 2 8 example1Sequence) actsSTR →
      IsStoreThenRetrieve (initState 2 2 2 8 example1Sequence) actsSTR →
      2 ≤ colorChanges (downstreamSeq (initState 2 2 2 8 example1Sequence) actsSTR) := by
  intro actsSTR hcomp hstr
  let blocks : List (List (Fin 3)) := [[2, 1, 1, 1], [2, 1, 1, 1]]
  have hempty : ∀ i : Fin 2,
      fifoList ((initState 2 2 2 8 example1Sequence).buffer i) = [] := fun i ↦ by
    rw [fifoList_eq_nil_iff]
    intro j
    exact initState_buffer 2 2 2 8 example1Sequence i j
  have hblks : ∀ blk ∈ blocks, blk.length = 2 * 2 ∧ (1 : Fin 3) ∈ blk ∧ (2 : Fin 3) ∈ blk := by
    intro blk hmem
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> decide
  have hup : upstreamList (initState 2 2 2 8 example1Sequence).upstream = List.flatten blocks := by
    rw [upstreamList_example1]
    rfl
  exact colorChanges_ge_of_block_list (by omega : 0 < 2) (by omega : 0 < 2)
    (by decide : (1 : Fin 3) ≠ 2) blocks (initState 2 2 2 8 example1Sequence) actsSTR
    hblks (isWellFormed_initState 2 2 2 8 example1Sequence) hempty hup hcomp hstr

/-! ### Arbitrary separation between store-then-retrieve and flexible schedules -/

private def pairBlocksC {C : ℕ} (y₁ y₂ : Fin C) (W m : ℕ) : List (List (Fin C)) :=
  List.replicate W (y₂ :: List.replicate m y₁) ++ List.replicate W (y₁ :: List.replicate m y₂)

private def allBlocksC {C : ℕ} (y₁ y₂ : Fin C) (n W m : ℕ) : List (List (Fin C)) :=
  List.flatten (List.replicate n (pairBlocksC y₁ y₂ W m))

private def fullPairActs {L : ℕ} (i₀ i₁ : Fin L) (n W m : ℕ) : List (Action L) :=
  List.flatten (List.replicate n (halfPairActs i₀ i₁ W m ++ halfPairActs i₀ i₁ W m))

private lemma length_flatten_allBlocksC {C : ℕ} (y₁ y₂ : Fin C) (n W m : ℕ) :
    (List.flatten (allBlocksC y₁ y₂ n W m)).length = n * (2 * W * (m + 1)) := by
  have h1 : (List.flatten (List.replicate W (y₂ :: List.replicate m y₁))).length = W * (m + 1) := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have h2 : (List.flatten (List.replicate W (y₁ :: List.replicate m y₂))).length = W * (m + 1) := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have hpair : (List.flatten (pairBlocksC y₁ y₂ W m)).length = 2 * W * (m + 1) := by
    rw [pairBlocksC, List.flatten_append, List.length_append, h1, h2]
    calc
      W * (m + 1) + W * (m + 1) = 2 * (W * (m + 1)) := by omega
      _ = 2 * W * (m + 1) := by rw [Nat.mul_assoc]
  induction n with
  | zero => simp [allBlocksC]
  | succ k ih =>
    have hstep : List.flatten (allBlocksC y₁ y₂ (k + 1) W m) =
        List.flatten (pairBlocksC y₁ y₂ W m) ++ List.flatten (allBlocksC y₁ y₂ k W m) := by
      simp [allBlocksC, List.replicate_succ]
    rw [hstep, List.length_append, hpair, ih, Nat.add_comm (2 * W * (m + 1)), ← Nat.succ_mul]

private lemma length_allBlocksC {C : ℕ} (y₁ y₂ : Fin C) (n W m : ℕ) :
    (allBlocksC y₁ y₂ n W m).length = 2 * n * W := by
  induction n with
  | zero => simp [allBlocksC]
  | succ k ih =>
    have hstep : allBlocksC y₁ y₂ (k + 1) W m =
        pairBlocksC y₁ y₂ W m ++ allBlocksC y₁ y₂ k W m := by
      simp [allBlocksC, List.replicate_succ]
    have hpair : (pairBlocksC y₁ y₂ W m).length = 2 * W := by
      simp only [pairBlocksC, List.length_append, List.length_replicate]
      omega
    rw [hstep, List.length_append, hpair, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

private lemma fullPairActs_spec {C L W N : ℕ} (hW : 0 < W) {i₀ i₁ : Fin L} (hne : i₁ ≠ i₀)
    (c₁ c₂ : Fin (C + 1)) (m : ℕ) :
    ∀ (k : ℕ) (s : PaintShopState C L W N) (rest : List (Fin (C + 1))),
      IsWellFormed s → (∀ j : Fin L, fifoList (s.buffer j) = []) →
      upstreamList s.upstream =
        List.flatten
          (List.flatten
            (List.replicate k
              (List.replicate W (c₂ :: List.replicate m c₁) ++
                List.replicate W (c₁ :: List.replicate m c₂)))) ++
          rest →
      IsValidSchedule s (fullPairActs i₀ i₁ k W m) ∧
      (∀ j : Fin L, fifoList ((run s (fullPairActs i₀ i₁ k W m)).buffer j) = []) ∧
      upstreamList (run s (fullPairActs i₀ i₁ k W m)).upstream = rest ∧
      downstreamSeq s (fullPairActs i₀ i₁ k W m) =
        List.flatten
          (List.replicate k
            ((List.replicate (W * m) c₁ ++ List.replicate W c₂) ++
              (List.replicate (W * m) c₂ ++ List.replicate W c₁))) := by
  intro k
  induction k with
  | zero => intro s rest _ hempty hup; simp [fullPairActs, hempty, hup]
  | succ k ih =>
    intro s rest hs hempty hup
    have hup₁ : upstreamList s.upstream =
        List.flatten (List.replicate W (c₂ :: List.replicate m c₁)) ++
          (List.flatten (List.replicate W (c₁ :: List.replicate m c₂)) ++
            (List.flatten
              (List.flatten
                (List.replicate k
                  (List.replicate W (c₂ :: List.replicate m c₁) ++
                    List.replicate W (c₁ :: List.replicate m c₂)))) ++
              rest)) := by
      simpa only [List.replicate_succ, List.flatten_cons, List.flatten_append,
        List.append_assoc] using hup
    rcases halfPairActs_spec hW hne c₂ c₁ m s _ hs hempty hup₁ with
      ⟨hv₁, hbuf₁, hup_after₁, hds₁⟩
    let s₁ := run s (halfPairActs i₀ i₁ W m)
    have hs₁ : IsWellFormed s₁ := isWellFormed_run hs (halfPairActs i₀ i₁ W m)
    rcases halfPairActs_spec hW hne c₁ c₂ m s₁ _ hs₁ hbuf₁ hup_after₁ with
      ⟨hv₂, hbuf₂, hup_after₂, hds₂⟩
    let s₂ := run s₁ (halfPairActs i₀ i₁ W m)
    have hs₂ : IsWellFormed s₂ := isWellFormed_run hs₁ (halfPairActs i₀ i₁ W m)
    rcases ih s₂ rest hs₂ hbuf₂ hup_after₂ with ⟨hv_ih, hbuf_ih, hup_ih, hds_ih⟩
    have hacts_eq : fullPairActs i₀ i₁ (k + 1) W m =
        (halfPairActs i₀ i₁ W m ++ halfPairActs i₀ i₁ W m) ++ fullPairActs i₀ i₁ k W m := by
      simp [fullPairActs, List.replicate_succ]
    have hrun_pair : run s (halfPairActs i₀ i₁ W m ++ halfPairActs i₀ i₁ W m) = s₂ := by
      rw [run_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hacts_eq, isValidSchedule_append, isValidSchedule_append, hrun_pair]
      exact ⟨⟨hv₁, hv₂⟩, hv_ih⟩
    · rw [hacts_eq, run_append, hrun_pair]; exact hbuf_ih
    · rw [hacts_eq, run_append, hrun_pair]; exact hup_ih
    · rw [hacts_eq, downstreamSeq_append, downstreamSeq_append, hrun_pair, hds₁, hds₂, hds_ih]
      simp [List.replicate_succ]

private lemma colorChanges_pairSeq {C : ℕ} {c₁ c₂ : Fin (C + 1)} (hc : c₁ ≠ c₂)
    {W m : ℕ} (hW : 0 < W) (hm : 0 < m) :
    let pairSeq := (List.replicate (W * m) c₁ ++ List.replicate W c₂) ++
      (List.replicate (W * m) c₂ ++ List.replicate W c₁)
    ∃ hne : pairSeq ≠ [],
      pairSeq.head hne = c₁ ∧ pairSeq.getLast hne = c₁ ∧ colorChanges pairSeq = 2 := by
  intro pairSeq
  have hWm : 0 < W * m := Nat.mul_pos hW hm
  have hWsum : 0 < W + W * m := by omega
  have hseq : pairSeq =
      List.replicate (W * m) c₁ ++ (List.replicate (W + W * m) c₂ ++ List.replicate W c₁) := by
    simp only [pairSeq, List.append_assoc, List.replicate_add]
  have hu₁ : List.replicate (W * m) c₁ ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]
    omega
  have hu₂ : List.replicate (W + W * m) c₂ ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]
    omega
  have hu₃ : List.replicate W c₁ ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]
    omega
  have hu₂₃ : List.replicate (W + W * m) c₂ ++ List.replicate W c₁ ≠ [] :=
    List.append_ne_nil_of_left_ne_nil hu₂ _
  have hne : pairSeq ≠ [] := by rw [hseq]; exact List.append_ne_nil_of_left_ne_nil hu₁ _
  have hhead₁ : (List.replicate (W * m) c₁).head hu₁ = c₁ :=
    List.eq_of_mem_replicate (List.head_mem hu₁)
  have hlast₁ : (List.replicate (W * m) c₁).getLast hu₁ = c₁ :=
    List.eq_of_mem_replicate (List.getLast_mem hu₁)
  have hhead₂ : (List.replicate (W + W * m) c₂).head hu₂ = c₂ :=
    List.eq_of_mem_replicate (List.head_mem hu₂)
  have hlast₂ : (List.replicate (W + W * m) c₂).getLast hu₂ = c₂ :=
    List.eq_of_mem_replicate (List.getLast_mem hu₂)
  have hhead₃ : (List.replicate W c₁).head hu₃ = c₁ :=
    List.eq_of_mem_replicate (List.head_mem hu₃)
  have hlast₃ : (List.replicate W c₁).getLast hu₃ = c₁ :=
    List.eq_of_mem_replicate (List.getLast_mem hu₃)
  have hcc₂₃ : colorChanges (List.replicate (W + W * m) c₂ ++ List.replicate W c₁) = 1 := by
    rw [colorChanges_append_of_ne_nil hu₂ hu₃, colorChanges_replicate, colorChanges_replicate,
      hlast₂, hhead₃]
    simp [hc.symm]
  have hcc : colorChanges pairSeq = 2 := by
    rw [hseq, colorChanges_append_of_ne_nil hu₁ hu₂₃, colorChanges_replicate, hlast₁,
      List.head_append_left hu₂, hhead₂, hcc₂₃]
    simp [hc]
  refine ⟨hne, ?_, ?_, hcc⟩
  · simp only [hseq, List.head_append_left hu₁, hhead₁]
  · simp only [hseq, List.getLast_append_right hu₂₃, List.getLast_append_right hu₃, hlast₃]

/-- For any `C > 1`, `L > 1`, `W > 1`, and `n : ℕ`, there exists a nonempty upstream sequence of
length `N > 0` and a complete flexible schedule incurring at least `n` fewer color changes than
every complete store-then-retrieve episode on that instance. -/
theorem store_then_retrieve_arbitrarily_worse {C L W : ℕ} (hC : 1 < C) (hL : 1 < L)
    (hW : 1 < W) (n : ℕ) :
    ∃ (N : ℕ) (c : Fin N → Fin C) (actsFlex : List (Action L)),
      0 < N ∧
      IsCompleteEpisode (initState C L W N c) actsFlex ∧
      ∀ actsSTR : List (Action L),
        IsCompleteEpisode (initState C L W N c) actsSTR →
        IsStoreThenRetrieve (initState C L W N c) actsSTR →
        colorChanges (downstreamSeq (initState C L W N c) actsFlex) + n ≤
          colorChanges (downstreamSeq (initState C L W N c) actsSTR) := by
  let y₁ : Fin C := ⟨0, by omega⟩
  let y₂ : Fin C := ⟨1, hC⟩
  let c₁ : Fin (C + 1) := y₁.succ
  let c₂ : Fin (C + 1) := y₂.succ
  have hc : c₁ ≠ c₂ := fun h ↦ by
    have hv := congrArg Fin.val (Fin.succ_inj.mp h)
    simp [y₁, y₂] at hv
  let m : ℕ := L * W - 1
  have hm_add : m + 1 = L * W := by
    have hLW : 1 ≤ L * W := Nat.mul_pos (by omega) (by omega)
    omega
  have hm_pos : 0 < m := by
    have hLW : 4 ≤ L * W := by nlinarith
    omega
  let fullList := List.flatten (allBlocksC y₁ y₂ (n + 1) W m)
  let N := (n + 1) * (2 * W * (L * W))
  have hN_pos : 0 < N :=
    Nat.mul_pos (Nat.succ_pos n)
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)))
  have hlen : fullList.length = N := by rw [length_flatten_allBlocksC, hm_add]
  let c : Fin N → Fin C := fun k ↦ fullList[k.val]'(by rw [hlen]; exact k.isLt)
  let i₀ : Fin L := ⟨0, by omega⟩
  let i₁ : Fin L := ⟨1, hL⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let actsFlex := fullPairActs i₀ i₁ (n + 1) W m
  let s₀ := initState C L W N c
  have hempty : ∀ j : Fin L, fifoList (s₀.buffer j) = [] := fun j ↦ by
    rw [fifoList_eq_nil_iff]
    intro k
    exact initState_buffer C L W N c j k
  have hup_map : upstreamList s₀.upstream = fullList.map Fin.succ :=
    upstreamList_initState_ofFn fullList hlen
  have hall_map : (allBlocksC y₁ y₂ (n + 1) W m).map (List.map Fin.succ) =
      List.flatten (List.replicate (n + 1)
        (List.replicate W (c₂ :: List.replicate m c₁) ++
          List.replicate W (c₁ :: List.replicate m c₂))) := by
    simp only [allBlocksC, pairBlocksC, List.map_flatten, List.map_replicate, List.map_append,
      List.map_cons, c₁, c₂]
  have hup_flat : upstreamList s₀.upstream =
      List.flatten
        (List.flatten
          (List.replicate (n + 1)
            (List.replicate W (c₂ :: List.replicate m c₁) ++
              List.replicate W (c₁ :: List.replicate m c₂)))) ++ [] := by
    rw [hup_map, List.append_nil, ← hall_map]
    simp [fullList, List.map_flatten]
  rcases fullPairActs_spec (by omega : 0 < W) hne c₁ c₂ m (n + 1) s₀ []
      (isWellFormed_initState C L W N c) hempty hup_flat with
    ⟨hv_flex, hbuf_flex, hup_flex, hds_flex⟩
  have hcomp_flex : IsCompleteEpisode s₀ actsFlex := by
    rw [isCompleteEpisode_def, remainingCars_eq_zero_iff]
    exact ⟨hv_flex, hup_flex, hbuf_flex⟩
  have hcc_flex : colorChanges (downstreamSeq s₀ actsFlex) = 2 * (n + 1) := by
    rw [hds_flex]
    rcases colorChanges_pairSeq hc (by omega : 0 < W) hm_pos with
      ⟨hp_ne, hp_head, hp_last, hp_cc⟩
    have hmatch :
        ((List.replicate (W * m) c₁ ++ List.replicate W c₂) ++
          (List.replicate (W * m) c₂ ++ List.replicate W c₁)).getLast hp_ne =
        ((List.replicate (W * m) c₁ ++ List.replicate W c₂) ++
          (List.replicate (W * m) c₂ ++ List.replicate W c₁)).head hp_ne :=
      hp_last.trans hp_head.symm
    rcases colorChanges_flatten_replicate hp_ne hmatch (n + 1) (Nat.succ_pos n) with
      ⟨_, _, _, hcc⟩
    rw [hcc, hp_cc, Nat.mul_comm]
  refine ⟨N, c, actsFlex, hN_pos, hcomp_flex, ?_⟩
  intro actsSTR hcompSTR hstrSTR
  let blocks := (allBlocksC y₁ y₂ (n + 1) W m).map (List.map Fin.succ)
  have hblks : ∀ blk ∈ blocks, blk.length = L * W ∧ c₁ ∈ blk ∧ c₂ ∈ blk := by
    intro blk hblk
    dsimp only [blocks] at hblk
    rw [hall_map, List.mem_flatten] at hblk
    rcases hblk with ⟨pair, hpair_mem, hblk_mem⟩
    rw [List.mem_replicate] at hpair_mem
    rw [hpair_mem.2, List.mem_append, List.mem_replicate, List.mem_replicate] at hblk_mem
    rcases hblk_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨by simpa [List.length_cons, List.length_replicate] using hm_add,
        List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hm_pos, rfl⟩),
        List.mem_cons_self⟩
    · refine ⟨by simpa [List.length_cons, List.length_replicate] using hm_add,
        List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hm_pos, rfl⟩)⟩
  have hup_blocks : upstreamList s₀.upstream = List.flatten blocks := by
    rw [hup_map]
    simp [blocks, fullList, List.map_flatten]
  have hlb := colorChanges_ge_of_block_list (by omega : 0 < L) (by omega : 0 < W) hc blocks s₀
    actsSTR hblks (isWellFormed_initState C L W N c) hempty hup_blocks hcompSTR hstrSTR
  have hblks_len : blocks.length = 2 * (n + 1) * W := by simp [blocks, length_allBlocksC]
  rw [hblks_len] at hlb
  have h4n : 4 * (n + 1) ≤ 2 * (n + 1) * W := by nlinarith
  change colorChanges (downstreamSeq s₀ actsFlex) + n ≤ colorChanges (downstreamSeq s₀ actsSTR)
  rw [hcc_flex]
  omega

end Papers.arxiv_2504_02644
