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
# Paint Shop Optimality: Greedy Retrieval and Fast-Track Actions

Formalization of Section 4.6 optimality results (Theorem 2 `\label{thm:greedy}` and Corollary 1
`\label{thm:fast-track}`) from Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **Greedy and fast-track predicates**: `IsGreedyRetrieve`, `IsFastTrack`, with `_def`, `_iff`, and
  `DecidablePred` instances (in `namespace Papers.arxiv_2504_02644`).
- **List `colorMatches` bounds**: `colorMatches_append_le_cons`, `colorMatches_le_cons_dropLast`.
- **Greedy retrieval optimality**: `greedy_retrieve_finiteHorizonOptimal`,
  `greedy_retrieve_episodeOptimal`.
- **Fast-track optimality and finite-horizon counterexample**:
  `fastTrack_not_finiteHorizonOptimal_counterexample`, `fastTrack_episodeOptimal`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 4.6 (Figure 2c, Theorem 2 `\label{thm:greedy}`, Corollary 1 `\label{thm:fast-track}`).

## Formalization Notes

- Corollary 1 asserts that fast-track actions are optimal under the
  finite-horizon criterion of Equation (31), which does not hold in general:
  `fastTrack_not_finiteHorizonOptimal_counterexample` constructs a 5-step reachable well-formed
  state (`C = 3, L = 2, W = 3, N = 5`, with `1 < L < C` and `1 < W`) in which a fast-track action
  fails finite-horizon optimality at horizon `n = 2`. Under the episodic optimality criterion
  (`IsEpisodeOptimal`), fast-track actions are optimal from well-formed states
  (`fastTrack_episodeOptimal`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Greedy retrieval and fast-track predicates -/

/-- A greedy retrieve action retrieves from a non-empty lane `i` whose front car matches
`s.currentColor`. -/
def IsGreedyRetrieve {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Prop :=
  ∃ i : Fin L, a = .retrieve i ∧ isValidRetrieve s i ∧ laneHead (s.buffer i) = s.currentColor

lemma isGreedyRetrieve_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsGreedyRetrieve s a =
      (∃ i : Fin L, a = .retrieve i ∧ isValidRetrieve s i ∧
        laneHead (s.buffer i) = s.currentColor) := rfl

lemma isGreedyRetrieve_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsGreedyRetrieve s a ↔
      ∃ i : Fin L, a = .retrieve i ∧ isValidRetrieve s i ∧
        laneHead (s.buffer i) = s.currentColor := Iff.rfl

@[simp, grind =]
lemma isGreedyRetrieve_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    IsGreedyRetrieve s (.retrieve i) ↔
      isValidRetrieve s i ∧ laneHead (s.buffer i) = s.currentColor := by
  rw [isGreedyRetrieve_iff]
  constructor
  · rintro ⟨j, hj, hval, heq⟩
    cases hj
    exact ⟨hval, heq⟩
  · rintro ⟨hval, heq⟩
    exact ⟨i, rfl, hval, heq⟩

@[simp]
lemma isGreedyRetrieve_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    ¬ IsGreedyRetrieve s (.store i) := by
  rw [isGreedyRetrieve_iff]
  rintro ⟨j, hj, _⟩
  cases hj

/-- Decidability of `IsGreedyRetrieve s`. -/
instance instDecidablePredIsGreedyRetrieve {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (IsGreedyRetrieve s)
  | .retrieve i =>
    decidable_of_iff (isValidRetrieve s i ∧ laneHead (s.buffer i) = s.currentColor)
      (isGreedyRetrieve_retrieve s i).symm
  | .store i => decidable_of_iff False ⟨False.elim, isGreedyRetrieve_store s i⟩

/-- A fast-track action stores a non-empty incoming car matching `s.currentColor` into a
completely empty lane `i` of positive width. -/
def IsFastTrack {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Prop :=
  ∃ i : Fin L, a = .store i ∧ 0 < W ∧ (∀ j : Fin W, s.buffer i j = 0) ∧
    headUpstream s.upstream ≠ 0 ∧ headUpstream s.upstream = s.currentColor

lemma isFastTrack_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsFastTrack s a =
      (∃ i : Fin L, a = .store i ∧ 0 < W ∧ (∀ j : Fin W, s.buffer i j = 0) ∧
        headUpstream s.upstream ≠ 0 ∧ headUpstream s.upstream = s.currentColor) := rfl

lemma isFastTrack_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsFastTrack s a ↔
      ∃ i : Fin L, a = .store i ∧ 0 < W ∧ (∀ j : Fin W, s.buffer i j = 0) ∧
        headUpstream s.upstream ≠ 0 ∧ headUpstream s.upstream = s.currentColor := Iff.rfl

@[simp, grind =]
lemma isFastTrack_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    IsFastTrack s (.store i) ↔
      0 < W ∧ (∀ j : Fin W, s.buffer i j = 0) ∧
        headUpstream s.upstream ≠ 0 ∧ headUpstream s.upstream = s.currentColor := by
  rw [isFastTrack_iff]
  constructor
  · rintro ⟨j, hj, hW, hempty, hne, heq⟩
    cases hj
    exact ⟨hW, hempty, hne, heq⟩
  · rintro ⟨hW, hempty, hne, heq⟩
    exact ⟨i, rfl, hW, hempty, hne, heq⟩

@[simp]
lemma isFastTrack_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    ¬ IsFastTrack s (.retrieve i) := by
  rw [isFastTrack_iff]
  rintro ⟨j, hj, _⟩
  cases hj

/-- Decidability of `IsFastTrack s`. -/
instance instDecidablePredIsFastTrack {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (IsFastTrack s)
  | .retrieve i => decidable_of_iff False ⟨False.elim, isFastTrack_retrieve s i⟩
  | .store i =>
    decidable_of_iff
      (0 < W ∧ (∀ j : Fin W, s.buffer i j = 0) ∧
        headUpstream s.upstream ≠ 0 ∧ headUpstream s.upstream = s.currentColor)
      (isFastTrack_store s i).symm

/-! ### List `colorMatches` bounds -/

private lemma colorMatches_append_cons_le {C : ℕ} (p c : Fin (C + 1))
    (u v : List (Fin (C + 1))) :
    colorMatches p (u ++ c :: v) ≤ 1 + colorMatches p (u ++ v) := by
  induction u generalizing p with
  | nil =>
    cases v with
    | nil =>
      simp only [List.nil_append, colorMatches_cons, colorMatches_nil, add_zero]
      by_cases h : c = p <;> simp only [h, ↓reduceIte] <;> omega
    | cons b v' =>
      simp only [List.nil_append, colorMatches_cons]
      split_ifs with h1 h2 h3 <;> omega
  | cons a u' ih =>
    simp only [List.cons_append, colorMatches_cons]
    have h := ih a
    omega

/-- Inserting `c₀` inside a downstream list yields no more matches from `c₀` than prepending `c₀`
at the front. -/
theorem colorMatches_append_le_cons {C : ℕ} (c₀ : Fin (C + 1)) (u v : List (Fin (C + 1))) :
    colorMatches c₀ (u ++ [c₀] ++ v) ≤ colorMatches c₀ (c₀ :: (u ++ v)) := by
  rw [List.append_assoc, List.singleton_append, colorMatches_cons]
  simp only [↓reduceIte]
  exact colorMatches_append_cons_le c₀ c₀ u v

/-- Prepending `c₀` and dropping the last element never decreases `colorMatches c₀`. -/
theorem colorMatches_le_cons_dropLast {C : ℕ} (c₀ : Fin (C + 1)) (u : List (Fin (C + 1))) :
    colorMatches c₀ u ≤ colorMatches c₀ (c₀ :: u.dropLast) := by
  cases u using List.reverseRecOn with
  | nil => simp
  | append_singleton w x =>
    rw [List.dropLast_concat, colorMatches_cons]
    simp only [↓reduceIte]
    simpa using colorMatches_append_cons_le c₀ x w []

/-! ### Helper lemmas for transitions and schedules -/

private lemma pos_of_laneHead_ne_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (h : laneHead lane ≠ 0) : 0 < W := by
  by_contra hW
  have hW0 : W = 0 := by omega
  subst hW0
  simp at h

private lemma storeSlot_lt_last_of_ne_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hW : 0 < W) (hback : laneBack lane = 0) (hhead : laneHead lane ≠ 0) :
    ∃ jStar : Fin W, storeSlot lane = some jStar ∧ jStar.val + 1 < W ∧
      lane jStar = 0 ∧ ∀ j : Fin W, jStar < j → lane j ≠ 0 := by
  rw [laneBack_pos lane hW] at hback
  rw [laneHead_pos lane hW] at hhead
  have hsome := (isSome_storeSlot_iff lane).mpr ⟨⟨0, hW⟩, hback⟩
  cases hs : storeSlot lane with
  | none => simp [hs] at hsome
  | some jStar =>
    have hspec := (storeSlot_eq_some_iff lane jStar).mp hs
    have hne : jStar ≠ ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
      intro heq
      rw [heq] at hspec
      exact hhead hspec.1
    have hj_lt : jStar.val + 1 < W := by
      have := Fin.val_ne_of_ne hne
      dsimp only at this
      omega
    exact ⟨jStar, rfl, hj_lt, hspec.1, hspec.2⟩

private lemma laneHead_pushLane_of_ne_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (c : Fin (C + 1)) (hW : 0 < W) (hback : laneBack lane = 0) (hhead : laneHead lane ≠ 0) :
    laneHead (pushLane lane c) = laneHead lane := by
  rcases storeSlot_lt_last_of_ne_zero hW hback hhead with ⟨jStar, hs, hj_lt, _, _⟩
  rw [laneHead_pos _ hW, laneHead_pos _ hW, pushLane_def, hs]
  dsimp only
  have hne : (⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ : Fin W) ≠ jStar := by
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  rw [Function.update_of_ne hne]

private lemma shiftLaneRight_pushLane_of_ne_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (c : Fin (C + 1)) (hW : 0 < W) (hback : laneBack lane = 0) (hhead : laneHead lane ≠ 0) :
    shiftLaneRight (pushLane lane c) = pushLane (shiftLaneRight lane) c := by
  rcases storeSlot_lt_last_of_ne_zero hW hback hhead with ⟨jStar, hs, hj_lt, hj0, hjgt⟩
  let jStar' : Fin W := ⟨jStar.val + 1, hj_lt⟩
  have hs' : storeSlot (shiftLaneRight lane) = some jStar' := by
    rw [storeSlot_eq_some_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simp only [shiftLaneRight_apply, jStar', Nat.zero_lt_succ, ↓reduceDIte]
      simpa using hj0
    · have hkpos : 0 < k.val := by
        simp only [Fin.lt_def, jStar'] at hk
        omega
      simp only [shiftLaneRight_apply, hkpos, ↓reduceDIte]
      apply hjgt
      simp only [Fin.lt_def, jStar'] at hk ⊢
      omega
  rw [pushLane_def, pushLane_def, hs, hs']
  dsimp only
  funext k
  by_cases hk0 : k.val = 0
  · have hne : k ≠ jStar' := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [jStar'] at hval
      omega
    rw [Function.update_of_ne hne]
    simp [shiftLaneRight_apply, hk0]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    simp only [shiftLaneRight_apply, hkpos, ↓reduceDIte]
    by_cases hkj : k = jStar'
    · subst hkj
      have hpred : (⟨jStar'.val - 1, by omega⟩ : Fin W) = jStar := by
        ext
        simp only [jStar']
        omega
      rw [hpred, Function.update_self, Function.update_self]
    · have hpred_ne : (⟨k.val - 1, by omega⟩ : Fin W) ≠ jStar := by
        intro heq
        apply hkj
        ext
        have hval := congrArg Fin.val heq
        simp only [jStar'] at hval ⊢
        omega
      rw [Function.update_of_ne hpred_ne, Function.update_of_ne hkj]
      simp only [shiftLaneRight_apply, hkpos, ↓reduceDIte]

private lemma cumReward_filterValidActions_eq {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) :
    cumReward s acts =
      cumReward s (filterValidActions s acts) -
        10 * ((acts.length : ℤ) - ((filterValidActions s acts).length : ℤ)) := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [filterValidActions_cons]
    split_ifs with ha
    · have ih' := ih (step s a)
      simp only [cumReward_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · have ih' := ih s
      rw [cumReward_cons, step_of_not_isValidAction ha, reward_of_not_isValidAction ha]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma neg_ten_mul_le_cumReward_replicate {C L W N : ℕ} (s : PaintShopState C L W N)
    (k : ℕ) (a : Action L) :
    -(10 * (k : ℤ)) ≤ cumReward s (List.replicate k a) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, cumReward_cons, Nat.cast_add, Nat.cast_one]
    have h1 := neg_ten_le_reward s a
    have h2 := ih (step s a)
    linarith

private lemma split_first_mem {α : Type*} (x : α) (l : List α) (hx : x ∈ l) :
    ∃ pref suff, l = pref ++ [x] ++ suff ∧ x ∉ pref := by
  classical
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      exact ⟨[], as, by simp, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hax
      · rcases ih hmem with ⟨pref, suff, hsplit, hnot⟩
        exact ⟨a :: pref, suff, by simp [hsplit], by simp [Ne.symm hax, hnot]⟩

private lemma validSchedule_congr_buffer_upstream {C L W N : ℕ} :
    ∀ (acts : List (Action L)) (u₁ u₂ : PaintShopState C L W N),
      u₁.buffer = u₂.buffer → u₁.upstream = u₂.upstream →
      (IsValidSchedule u₁ acts ↔ IsValidSchedule u₂ acts) ∧
      downstreamSeq u₁ acts = downstreamSeq u₂ acts ∧
      (run u₁ acts).buffer = (run u₂ acts).buffer ∧
      (run u₁ acts).upstream = (run u₂ acts).upstream := by
  intro acts
  induction acts with
  | nil =>
    intro u₁ u₂ hb hu
    simp [hb, hu]
  | cons a as ih =>
    intro u₁ u₂ hb hu
    have hva : isValidAction u₁ a ↔ isValidAction u₂ a := by
      cases a with
      | retrieve j => simp [isValidRetrieve_def, hb]
      | store j => simp [isValidStore_def, hb, hu]
    cases a with
    | retrieve j =>
      by_cases hj1 : isValidRetrieve u₁ j
      · have hj2 : isValidRetrieve u₂ j := hva.mp hj1
        have hb' : (step u₁ (.retrieve j)).buffer = (step u₂ (.retrieve j)).buffer := by
          simp [step_retrieve_valid hj1, step_retrieve_valid hj2, hb]
        have hu' : (step u₁ (.retrieve j)).upstream = (step u₂ (.retrieve j)).upstream := by
          simp [step_retrieve_valid hj1, step_retrieve_valid hj2, hu]
        rcases ih (step u₁ (.retrieve j)) (step u₂ (.retrieve j)) hb' hu' with
          ⟨hvs, hds, hrb, hru⟩
        refine ⟨?_, ?_, hrb, hru⟩
        · simp only [isValidSchedule_cons, isValidAction_retrieve, hj1, hj2, true_and, hvs]
        · simp only [downstreamSeq_cons_retrieve, hj1, hj2, ↓reduceIte, hb, hds]
      · have hj2 : ¬ isValidRetrieve u₂ j := fun h ↦ hj1 (hva.mpr h)
        have hna1 : ¬ isValidAction u₁ (.retrieve j) := hj1
        have hna2 : ¬ isValidAction u₂ (.retrieve j) := hj2
        rcases ih u₁ u₂ hb hu with ⟨hvs, hds, hrb, hru⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [isValidSchedule_cons, hna1, hna2]
        · simp only [downstreamSeq_cons_retrieve, hj1, hj2, ↓reduceIte, hds]
        · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2]
            using hrb
        · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2]
            using hru
    | store j =>
      by_cases hj1 : isValidStore u₁ j
      · have hj2 : isValidStore u₂ j := hva.mp hj1
        have hb' : (step u₁ (.store j)).buffer = (step u₂ (.store j)).buffer := by
          simp [step_store_valid hj1, step_store_valid hj2, hb, hu]
        have hu' : (step u₁ (.store j)).upstream = (step u₂ (.store j)).upstream := by
          simp [step_store_valid hj1, step_store_valid hj2, hu]
        rcases ih (step u₁ (.store j)) (step u₂ (.store j)) hb' hu' with
          ⟨hvs, hds, hrb, hru⟩
        refine ⟨?_, ?_, hrb, hru⟩
        · simp only [isValidSchedule_cons, isValidAction_store, hj1, hj2, true_and, hvs]
        · simp only [downstreamSeq_cons_store, hj1, hj2, ↓reduceIte, hds]
      · have hj2 : ¬ isValidStore u₂ j := fun h ↦ hj1 (hva.mpr h)
        have hna1 : ¬ isValidAction u₁ (.store j) := hj1
        have hna2 : ¬ isValidAction u₂ (.store j) := hj2
        rcases ih u₁ u₂ hb hu with ⟨hvs, hds, hrb, hru⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [isValidSchedule_cons, hna1, hna2]
        · simp only [downstreamSeq_cons_store, hj1, hj2, ↓reduceIte, hds]
        · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2]
            using hrb
        · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2]
            using hru

private lemma remainingCars_congr_buffer_upstream {C L W N : ℕ}
    {u₁ u₂ : PaintShopState C L W N} (hb : u₁.buffer = u₂.buffer)
    (hu : u₁.upstream = u₂.upstream) :
    remainingCars u₁ = remainingCars u₂ := by
  simp [remainingCars_def, hb, hu]

/-! ### Theorem 2: Optimality of greedy retrieval -/

private def GreedyAligned {C L W N : ℕ} (i : Fin L) (t₁ t₂ : PaintShopState C L W N) : Prop :=
  t₂.currentColor = t₁.currentColor ∧
    t₂.upstream = t₁.upstream ∧
    (∀ j : Fin L, j ≠ i → t₂.buffer j = t₁.buffer j) ∧
    t₂.buffer i = shiftLaneRight (t₁.buffer i) ∧
    laneHead (t₁.buffer i) ≠ 0

private lemma greedyAligned_step_init {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hval : isValidRetrieve s i) (heq : laneHead (s.buffer i) = s.currentColor) :
    GreedyAligned i s (step s (.retrieve i)) := by
  rw [step_retrieve_valid hval]
  refine ⟨heq, rfl, fun j hj ↦ ?_, ?_, hval⟩
  · simp [Function.update_of_ne hj]
  · simp

private lemma greedyAligned_step {C L W N : ℕ} {i : Fin L} {t₁ t₂ : PaintShopState C L W N}
    (hrel : GreedyAligned i t₁ t₂) {a : Action L} (hne : a ≠ .retrieve i)
    (hval : isValidAction t₁ a) :
    isValidAction t₂ a ∧ GreedyAligned i (step t₁ a) (step t₂ a) ∧
      laneHead ((step t₁ a).buffer i) = laneHead (t₁.buffer i) ∧
      downstreamSeq t₂ [a] = downstreamSeq t₁ [a] := by
  rcases hrel with ⟨hcur, hup, hother, hi, hhead⟩
  cases a with
  | retrieve j =>
    have hji : j ≠ i := fun h ↦ hne (h ▸ rfl)
    have hval1 : isValidRetrieve t₁ j := hval
    have hbufj : t₂.buffer j = t₁.buffer j := hother j hji
    have hval2 : isValidRetrieve t₂ j := by
      simpa [isValidRetrieve_def, hbufj] using hval1
    refine ⟨hval2, ?_, ?_, ?_⟩
    · rw [step_retrieve_valid hval1, step_retrieve_valid hval2]
      refine ⟨by simp [hbufj], hup, fun k hk ↦ ?_, ?_, ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          simp [hbufj]
        · simp [Function.update_of_ne hkj, hother k hk]
      · simp [Function.update_of_ne hji.symm, hi]
      · simpa [Function.update_of_ne hji.symm] using hhead
    · simp [step_retrieve_valid hval1, Function.update_of_ne hji.symm]
    · simp [hval1, hval2, hbufj]
  | store j =>
    have hval1 : isValidStore t₁ j := hval
    by_cases hji : j = i
    · subst hji
      have hW : 0 < W := hval1.1
      have hback2 : laneBack (t₂.buffer j) = 0 := by
        rw [hi, laneBack_pos _ hW, shiftLaneRight_apply]
        simp
      have hval2 : isValidStore t₂ j := ⟨hW, hback2, by simpa [hup] using hval1.2.2⟩
      have hhead_push :
          laneHead (pushLane (t₁.buffer j) (headUpstream t₁.upstream)) = laneHead (t₁.buffer j) :=
        laneHead_pushLane_of_ne_zero _ hW hval1.2.1 hhead
      have hcomm :
          pushLane (t₂.buffer j) (headUpstream t₂.upstream) =
            shiftLaneRight (pushLane (t₁.buffer j) (headUpstream t₁.upstream)) := by
        rw [hi, hup]
        exact (shiftLaneRight_pushLane_of_ne_zero _ hW hval1.2.1 hhead).symm
      refine ⟨hval2, ?_, ?_, ?_⟩
      · rw [step_store_valid hval1, step_store_valid hval2]
        refine ⟨hcur, by simp [hup], fun k hk ↦ ?_, ?_, ?_⟩
        · simp [Function.update_of_ne hk, hother k hk]
        · simp [hcomm]
        · simpa [hhead_push] using hhead
      · simp [step_store_valid hval1, hhead_push]
      · simp [hval1, hval2]
    · have hbufj : t₂.buffer j = t₁.buffer j := hother j hji
      have hval2 : isValidStore t₂ j := by
        simpa [isValidStore_def, hbufj, hup] using hval1
      refine ⟨hval2, ?_, ?_, ?_⟩
      · rw [step_store_valid hval1, step_store_valid hval2]
        refine ⟨hcur, by simp [hup], fun k hk ↦ ?_, ?_, ?_⟩
        · by_cases hkj : k = j
          · subst hkj
            simp [hbufj, hup]
          · simp [Function.update_of_ne hkj, hother k hk]
        · simp [Function.update_of_ne (Ne.symm hji), hi]
        · simpa [Function.update_of_ne (Ne.symm hji)] using hhead
      · simp [step_store_valid hval1, Function.update_of_ne (Ne.symm hji)]
      · simp [hval1, hval2]

private lemma greedyAligned_run {C L W N : ℕ} {i : Fin L} :
    ∀ (pref : List (Action L)) (t₁ t₂ : PaintShopState C L W N),
      GreedyAligned i t₁ t₂ → Action.retrieve i ∉ pref → IsValidSchedule t₁ pref →
      IsValidSchedule t₂ pref ∧
        GreedyAligned i (run t₁ pref) (run t₂ pref) ∧
        laneHead ((run t₁ pref).buffer i) = laneHead (t₁.buffer i) ∧
        downstreamSeq t₂ pref = downstreamSeq t₁ pref := by
  intro pref
  induction pref with
  | nil =>
    intro t₁ t₂ hrel _ _
    simp [hrel]
  | cons a as ih =>
    intro t₁ t₂ hrel hnot hvs
    rw [isValidSchedule_cons] at hvs
    have hne : a ≠ .retrieve i := fun h ↦ hnot (h ▸ List.mem_cons_self)
    have hnot' : Action.retrieve i ∉ as := fun h ↦ hnot (List.mem_cons_of_mem a h)
    rcases greedyAligned_step hrel hne hvs.1 with ⟨hval2, hrel', hhead', hds1⟩
    rcases ih (step t₁ a) (step t₂ a) hrel' hnot' hvs.2 with
      ⟨hvs2, hrel_end, hhead_end, hds_tl⟩
    refine ⟨⟨hval2, hvs2⟩, hrel_end, hhead_end.trans hhead', ?_⟩
    have hds_a :
        downstreamSeq t₂ (a :: as) = downstreamSeq t₂ [a] ++ downstreamSeq (step t₂ a) as := by
      simpa using downstreamSeq_append t₂ [a] as
    have hds_b :
        downstreamSeq t₁ (a :: as) = downstreamSeq t₁ [a] ++ downstreamSeq (step t₁ a) as := by
      simpa using downstreamSeq_append t₁ [a] as
    rw [hds_a, hds_b, hds1, hds_tl]

private lemma greedy_exchange_split {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hval : isValidRetrieve s i) (heq : laneHead (s.buffer i) = s.currentColor)
    {vacts : List (Action L)} (hv : IsValidSchedule s vacts) (hmem : Action.retrieve i ∈ vacts) :
    ∃ seq₀ : List (Action L),
      IsValidSchedule s (.retrieve i :: seq₀) ∧
      seq₀.length + 1 = vacts.length ∧
      remainingCars (run s (.retrieve i :: seq₀)) = remainingCars (run s vacts) ∧
      cumReward s vacts ≤ cumReward s (.retrieve i :: seq₀) := by
  rcases split_first_mem (.retrieve i) vacts hmem with ⟨pref, suff, rfl, hnot⟩
  have hrel0 := greedyAligned_step_init hval heq
  have hv_orig := hv
  rw [isValidSchedule_append, isValidSchedule_append] at hv
  rcases hv with ⟨⟨hv_pref, hv_ret⟩, hv_suff⟩
  have hv_ret' : isValidRetrieve (run s pref) i := by
    simpa [isValidSchedule_cons] using hv_ret
  have hv_suff' : IsValidSchedule (step (run s pref) (.retrieve i)) suff := by
    simpa [run_append] using hv_suff
  rcases greedyAligned_run pref s (step s (.retrieve i)) hrel0 hnot hv_pref with
    ⟨hv2_pref, hrel_end, hhead_end, hds_pref⟩
  have hbu :
      (step (run s pref) (.retrieve i)).buffer = (run (step s (.retrieve i)) pref).buffer ∧
      (step (run s pref) (.retrieve i)).upstream =
        (run (step s (.retrieve i)) pref).upstream := by
    rcases hrel_end with ⟨_, hup, hother, hi, _⟩
    rw [step_retrieve_valid hv_ret']
    refine ⟨funext fun k ↦ ?_, hup.symm⟩
    by_cases hki : k = i
    · subst hki
      simp [hi]
    · simp [Function.update_of_ne hki, hother k hki]
  rcases validSchedule_congr_buffer_upstream suff _ _ hbu.1 hbu.2 with
    ⟨hsuff_iff, hds_suff, hrb_suff, hru_suff⟩
  have hv2_suff : IsValidSchedule (run (step s (.retrieve i)) pref) suff := hsuff_iff.mp hv_suff'
  have hv_new : IsValidSchedule s (.retrieve i :: (pref ++ suff)) := by
    rw [isValidSchedule_cons, isValidSchedule_append]
    exact ⟨hval, hv2_pref, hv2_suff⟩
  have hrem_new :
      remainingCars (run s (.retrieve i :: (pref ++ suff))) =
        remainingCars (run s (pref ++ [.retrieve i] ++ suff)) := by
    simp only [run_cons, run_append]
    exact remainingCars_congr_buffer_upstream hrb_suff.symm hru_suff.symm
  have hlen_new : (pref ++ suff).length + 1 = (pref ++ [Action.retrieve i] ++ suff).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  let c₀ := s.currentColor
  have hds1 :
      downstreamSeq s (pref ++ [.retrieve i] ++ suff) =
        downstreamSeq s pref ++ [c₀] ++
          downstreamSeq (step (run s pref) (.retrieve i)) suff := by
    simp only [downstreamSeq_append, run_append, run_cons, run_nil, downstreamSeq_cons_retrieve,
      hv_ret', ↓reduceIte, downstreamSeq_nil]
    rw [show laneHead ((run s pref).buffer i) = c₀ from hhead_end.trans heq]
  have hds2 :
      downstreamSeq s (.retrieve i :: (pref ++ suff)) =
        c₀ :: (downstreamSeq s pref ++ downstreamSeq (step (run s pref) (.retrieve i)) suff) := by
    simp only [downstreamSeq_cons_retrieve, hval, ↓reduceIte, heq, downstreamSeq_append,
      hds_pref, hds_suff]
    rfl
  refine ⟨pref ++ suff, hv_new, hlen_new, hrem_new, ?_⟩
  rw [cumReward_of_isValidSchedule hv_new, cumReward_of_isValidSchedule hv_orig, hds1, hds2]
  exact Int.ofNat_le.mpr (colorMatches_append_le_cons c₀ _ _)

private lemma greedy_exchange_finite {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hval : isValidRetrieve s i) (heq : laneHead (s.buffer i) = s.currentColor)
    {vacts : List (Action L)} (hv : IsValidSchedule s vacts) (hne : vacts ≠ []) :
    ∃ seq₀ : List (Action L),
      IsValidSchedule s (.retrieve i :: seq₀) ∧
      seq₀.length + 1 = vacts.length ∧
      cumReward s vacts ≤ cumReward s (.retrieve i :: seq₀) := by
  by_cases hmem : Action.retrieve i ∈ vacts
  · rcases greedy_exchange_split hval heq hv hmem with ⟨seq₀, hv', hlen', _, hrew⟩
    exact ⟨seq₀, hv', hlen', hrew⟩
  · let pref := vacts.dropLast
    let last := vacts.getLast hne
    have hv_eq : vacts = pref ++ [last] := (List.dropLast_append_getLast hne).symm
    have hnot : Action.retrieve i ∉ pref := fun h ↦ hmem (hv_eq ▸ List.mem_append_left _ h)
    have hv_split := hv
    rw [hv_eq, isValidSchedule_append, isValidSchedule_cons] at hv_split
    rcases hv_split with ⟨hv_pref, hlast, _⟩
    have hrel0 := greedyAligned_step_init hval heq
    rcases greedyAligned_run pref s (step s (.retrieve i)) hrel0 hnot hv_pref with
      ⟨hv2_pref, _, _, hds_pref⟩
    have hv_new : IsValidSchedule s (.retrieve i :: pref) := ⟨hval, hv2_pref⟩
    have hlen_new : pref.length + 1 = vacts.length := by
      have := congrArg List.length hv_eq
      simp only [List.length_append, List.length_singleton] at this
      exact this.symm
    refine ⟨pref, hv_new, hlen_new, ?_⟩
    rw [cumReward_of_isValidSchedule hv, cumReward_of_isValidSchedule hv_new]
    have hds_new : downstreamSeq s (.retrieve i :: pref) =
        s.currentColor :: downstreamSeq s pref := by
      simp only [downstreamSeq_cons_retrieve, hval, ↓reduceIte, heq, hds_pref]
    rw [hds_new]
    cases hlast_eq : last with
    | store j =>
      have hst : isValidStore (run s pref) j := by simpa [hlast_eq] using hlast
      have hds_old : downstreamSeq s vacts = downstreamSeq s pref := by
        rw [hv_eq, downstreamSeq_append, hlast_eq, downstreamSeq_cons_store]
        simp [hst]
      rw [hds_old, colorMatches_cons]
      simp only [↓reduceIte]
      omega
    | retrieve j =>
      have hret : isValidRetrieve (run s pref) j := by simpa [hlast_eq] using hlast
      have hds_old :
          downstreamSeq s vacts = downstreamSeq s pref ++ [laneHead ((run s pref).buffer j)] := by
        rw [hv_eq, downstreamSeq_append, hlast_eq, downstreamSeq_cons_retrieve]
        simp [hret]
      have hdrop : (downstreamSeq s vacts).dropLast = downstreamSeq s pref := by
        rw [hds_old, List.dropLast_concat]
      rw [← hdrop]
      exact Int.ofNat_le.mpr (colorMatches_le_cons_dropLast s.currentColor (downstreamSeq s vacts))

/-- Every greedy retrieve action is finite-horizon optimal. -/
theorem greedy_retrieve_finiteHorizonOptimal {C L W N : ℕ} {s : PaintShopState C L W N}
    {a : Action L} (hgr : IsGreedyRetrieve s a) : IsFiniteHorizonOptimal s a := by
  rcases hgr with ⟨i, rfl, hval, heq⟩
  rw [isFiniteHorizonOptimal_def]
  intro n
  let obj : (Fin n → Action L) → ℤ := fun f ↦ cumReward s (.retrieve i :: List.ofFn f)
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin n → Action L)) obj
      ⟨fun _ ↦ .retrieve i, Finset.mem_univ _⟩ with ⟨fMax, _, hfMax⟩
  refine ⟨List.ofFn fMax, List.length_ofFn, fun a' seq' hlen ↦ ?_⟩
  let acts := a' :: seq'
  let vacts := filterValidActions s acts
  have hrew_eq := cumReward_filterValidActions_eq s acts
  have hv_vacts := isValidSchedule_filterValidActions s acts
  have hlen_vacts : vacts.length ≤ n + 1 := by
    simpa [acts, hlen] using length_filterValidActions_le s acts
  have hex : ∃ seq : List (Action L), seq.length = n ∧
      cumReward s acts ≤ cumReward s (.retrieve i :: seq) := by
    by_cases hnil : vacts = []
    · refine ⟨List.replicate n (.retrieve i), List.length_replicate, ?_⟩
      have hv_nil : filterValidActions s acts = [] := hnil
      have hacts_rew : cumReward s acts = -10 * ((n : ℤ) + 1) := by
        rw [hrew_eq, hv_nil]
        simp [acts, hlen]
      have hpad := neg_ten_mul_le_cumReward_replicate (step s (.retrieve i)) n (.retrieve i)
      have hrew1 : reward s (.retrieve i) = 1 := by
        simp [reward_retrieve_valid hval, heq]
      rw [hacts_rew, cumReward_cons, hrew1]
      linarith
    · rcases greedy_exchange_finite hval heq hv_vacts hnil with ⟨seq₀, _, hlen₀, hrew₀⟩
      let k := n - seq₀.length
      have hv_len : (filterValidActions s acts).length = seq₀.length + 1 := hlen₀.symm
      have hk_def : k = n - seq₀.length := rfl
      have hseq_le : seq₀.length ≤ n := by
        have hlv : (filterValidActions s acts).length ≤ n + 1 := hlen_vacts
        omega
      refine ⟨seq₀ ++ List.replicate k (.retrieve i), ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate]
        omega
      · have hk_eq : ((acts.length : ℤ) - ((filterValidActions s acts).length : ℤ)) = (k : ℤ) := by
          have hacts_len : acts.length = n + 1 := by simp [acts, hlen]
          omega
        have hpad :=
          neg_ten_mul_le_cumReward_replicate (run s (.retrieve i :: seq₀)) k (.retrieve i)
        have hcons :
            (.retrieve i :: (seq₀ ++ List.replicate k (.retrieve i))) =
              (.retrieve i :: seq₀) ++ List.replicate k (.retrieve i) := rfl
        rw [hcons, cumReward_append, hrew_eq, hk_eq]
        linarith
  rcases hex with ⟨seqCand, hlenCand, hrewCand⟩
  let fCand : Fin n → Action L := fun m ↦ seqCand[m.val]'(hlenCand.symm ▸ m.isLt)
  have hofFn : List.ofFn fCand = seqCand := by
    apply List.ext_getElem
    · simp [hlenCand]
    · intro m hm1 hm2
      simp [fCand]
  have hmax := hfMax fCand (Finset.mem_univ fCand)
  dsimp only [obj] at hmax
  rw [hofFn] at hmax
  exact le_trans hrewCand hmax

/-- Every greedy retrieve action is episode optimal. -/
theorem greedy_retrieve_episodeOptimal {C L W N : ℕ} {s : PaintShopState C L W N}
    {a : Action L} (hgr : IsGreedyRetrieve s a) : IsEpisodeOptimal s a := by
  rcases hgr with ⟨i, rfl, hval, heq⟩
  refine ⟨hval, fun a' seq' hc ↦ ?_⟩
  let acts := a' :: seq'
  let vacts := filterValidActions s acts
  have hv_vacts : IsValidSchedule s vacts := isValidSchedule_filterValidActions s acts
  have hrem_vacts : remainingCars (run s vacts) = 0 := by
    rw [run_filterValidActions]
    exact hc.2
  have hrew_vacts : cumReward s acts ≤ cumReward s vacts :=
    cumReward_le_cumReward_filterValidActions s acts
  have hmem : Action.retrieve i ∈ vacts := by
    by_contra hnot
    have hrel0 := greedyAligned_step_init hval heq
    have hhead_end : laneHead ((run s vacts).buffer i) = laneHead (s.buffer i) :=
      (greedyAligned_run vacts s (step s (.retrieve i)) hrel0 hnot hv_vacts).2.2.1
    have hne0 : laneHead ((run s vacts).buffer i) ≠ 0 := by
      rw [hhead_end]
      exact hval
    have hW : 0 < W := pos_of_laneHead_ne_zero hne0
    rw [laneHead_pos _ hW] at hne0
    have hnil := ((remainingCars_eq_zero_iff (run s vacts)).mp hrem_vacts).2 i
    rw [fifoList_eq_nil_iff] at hnil
    exact hne0 (hnil ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩)
  rcases greedy_exchange_split hval heq hv_vacts hmem with ⟨seq₀, hv₀, _, hrem₀, hrew₀⟩
  refine ⟨seq₀, ⟨hv₀, ?_⟩, le_trans hrew_vacts hrew₀⟩
  rwa [hrem₀]

/-! ### Corollary 1: Fast-track counterexample and episodic optimality -/

private lemma fin2_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨_ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin5_eq (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  rcases k with ⟨_ | _ | _ | _ | _ | _, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · omega

private lemma vec3_head (a b c : Fin 4) : laneHead ![a, b, c] = c := by
  rw [laneHead_pos ![a, b, c] (by omega)]
  rfl

private lemma vec3_back (a b c : Fin 4) : laneBack ![a, b, c] = a := by
  rw [laneBack_pos ![a, b, c] (by omega)]
  rfl

private lemma vec5_head (a b c d e : Fin 4) : headUpstream ![a, b, c, d, e] = a := by
  rw [headUpstream_pos ![a, b, c, d, e] (by omega)]
  rfl

private lemma vec3_shift (a b c : Fin 4) : shiftLaneRight ![a, b, c] = ![0, a, b] := by
  funext k
  rcases fin3_eq k with rfl | rfl | rfl <;> rfl

private lemma vec5_shift (a b c d e : Fin 4) :
    shiftUpstream ![a, b, c, d, e] = ![b, c, d, e, 0] := by
  funext k
  rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma pushLane_vec3 {a b c x : Fin 4} (j : Fin 3)
    (hj0 : (![a, b, c] : Fin 3 → Fin 4) j = 0)
    (hjgt : ∀ k : Fin 3, j < k → (![a, b, c] : Fin 3 → Fin 4) k ≠ 0) :
    pushLane ![a, b, c] x = Function.update ![a, b, c] j x := by
  rw [pushLane_def, (storeSlot_eq_some_iff ![a, b, c] j).mpr ⟨hj0, hjgt⟩]

private lemma pushLane_000 (x : Fin 4) : pushLane ![0, 0, 0] x = ![0, 0, x] := by
  rw [pushLane_vec3 2 rfl (by decide)]
  funext k
  rcases fin3_eq k with rfl | rfl | rfl <;> rfl

private lemma pushLane_002 (x : Fin 4) : pushLane ![0, 0, 2] x = ![0, x, 2] := by
  rw [pushLane_vec3 1 rfl (by decide)]
  funext k
  rcases fin3_eq k with rfl | rfl | rfl <;> rfl

private lemma pushLane_022 (x : Fin 4) : pushLane ![0, 2, 2] x = ![x, 2, 2] := by
  rw [pushLane_vec3 0 rfl (by decide)]
  funext k
  rcases fin3_eq k with rfl | rfl | rfl <;> rfl

private lemma update_vec2_0 {α : Type*} (x y z : α) : Function.update ![x, y] 0 z = ![z, y] := by
  funext i
  rcases fin2_eq i with rfl | rfl <;> rfl

private lemma update_vec2_1 {α : Type*} (x y z : α) : Function.update ![x, y] 1 z = ![x, z] := by
  funext i
  rcases fin2_eq i with rfl | rfl <;> rfl

private lemma counterexample_trace :
    let c : Fin 5 → Fin 3 := ![0, 1, 1, 1, 0]
    let initSeq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 0, .store 0]
    let s0 := initState 3 2 3 5 c
    IsValidSchedule s0 initSeq ∧
      run s0 initSeq =
        (⟨![![2, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
  let c : Fin 5 → Fin 3 := ![0, 1, 1, 1, 0]
  let s0 := initState 3 2 3 5 c
  have hs0 : s0 = (⟨![![0, 0, 0], ![0, 0, 0]], ![1, 2, 2, 2, 1], 0⟩ :
      PaintShopState 3 2 3 5) := by
    apply PaintShopState.ext
    · funext i k
      rcases fin2_eq i with rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;> rfl
    · funext k
      rcases fin5_eq k with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rfl
  have hv1 : isValidStore s0 0 := by
    rw [hs0, isValidStore_def]
    simp [vec3_back, vec5_head]
  have hs1 : step s0 (.store 0) =
      (⟨![![0, 0, 1], ![0, 0, 0]], ![2, 2, 2, 1, 0], 0⟩ : PaintShopState 3 2 3 5) := by
    rw [step_store_valid hv1, hs0]
    simp [vec5_head, pushLane_000, update_vec2_0, vec5_shift]
  have hv2 : isValidRetrieve (step s0 (.store 0)) 0 := by
    rw [hs1, isValidRetrieve_def]
    simp [vec3_head]
  have hs2 : step (step s0 (.store 0)) (.retrieve 0) =
      (⟨![![0, 0, 0], ![0, 0, 0]], ![2, 2, 2, 1, 0], 1⟩ : PaintShopState 3 2 3 5) := by
    rw [step_retrieve_valid hv2, hs1]
    simp [vec3_shift, vec3_head, update_vec2_0]
  have hv3 : isValidStore (step (step s0 (.store 0)) (.retrieve 0)) 0 := by
    rw [hs2, isValidStore_def]
    simp [vec3_back, vec5_head]
  have hs3 : step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0) =
      (⟨![![0, 0, 2], ![0, 0, 0]], ![2, 2, 1, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
    rw [step_store_valid hv3, hs2]
    simp [vec5_head, pushLane_000, update_vec2_0, vec5_shift]
  have hv4 : isValidStore (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) 0 := by
    rw [hs3, isValidStore_def]
    simp [vec3_back, vec5_head]
  have hs4 : step (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) (.store 0) =
      (⟨![![0, 2, 2], ![0, 0, 0]], ![2, 1, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
    rw [step_store_valid hv4, hs3]
    simp [vec5_head, pushLane_002, update_vec2_0, vec5_shift]
  have hv5 : isValidStore
      (step (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) (.store 0)) 0 := by
    rw [hs4, isValidStore_def]
    simp [vec3_back, vec5_head]
  have hs5 : step (step (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) (.store 0))
      (.store 0) =
      (⟨![![2, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
    rw [step_store_valid hv5, hs4]
    simp [vec5_head, pushLane_022, update_vec2_0, vec5_shift]
  refine ⟨?_, ?_⟩
  · simp only [isValidSchedule_cons, isValidSchedule_nil, isValidAction_store,
      isValidAction_retrieve]
    exact ⟨hv1, hv2, hv3, hv4, hv5, trivial⟩
  · simpa [run_cons, run_nil] using hs5

private lemma counterexample_not_opt :
    let s : PaintShopState 3 2 3 5 := ⟨![![2, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 1⟩
    ¬ IsFiniteHorizonOptimal s (.store 1) := by
  intro s hopt
  rw [isFiniteHorizonOptimal_def] at hopt
  rcases hopt 2 with ⟨seq, hlen, hbest⟩
  have halt := hbest (.retrieve 0) [.retrieve 0, .retrieve 0] rfl
  have hr1 : isValidRetrieve s 0 := by simp [s, isValidRetrieve_def, vec3_head]
  have ht1 : step s (.retrieve 0) =
      (⟨![![0, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 2⟩ : PaintShopState 3 2 3 5) := by
    rw [step_retrieve_valid hr1]
    simp [s, vec3_shift, vec3_head, update_vec2_0]
  have hr2 : isValidRetrieve (step s (.retrieve 0)) 0 := by
    rw [ht1, isValidRetrieve_def]
    simp [vec3_head]
  have ht2 : step (step s (.retrieve 0)) (.retrieve 0) =
      (⟨![![0, 0, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 2⟩ : PaintShopState 3 2 3 5) := by
    rw [step_retrieve_valid hr2, ht1]
    simp [vec3_shift, vec3_head, update_vec2_0]
  have hr3 : isValidRetrieve (step (step s (.retrieve 0)) (.retrieve 0)) 0 := by
    rw [ht2, isValidRetrieve_def]
    simp [vec3_head]
  have hrew_alt : cumReward s [.retrieve 0, .retrieve 0, .retrieve 0] = 2 := by
    rw [cumReward_cons, cumReward_cons, cumReward_cons, cumReward_nil,
      reward_retrieve_valid hr1, reward_retrieve_valid hr2, reward_retrieve_valid hr3]
    rw [ht2, ht1]
    simp only [s]
    decide
  match seq with
  | [a₁, a₂] =>
    have hst : isValidStore s 1 := by simp [s, isValidStore_def, vec3_back, vec5_head]
    have hu1 : step s (.store 1) =
        (⟨![![2, 2, 2], ![0, 0, 1]], ![0, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
      rw [step_store_valid hst]
      simp [s, vec5_head, pushLane_000, update_vec2_1, vec5_shift]
    have hbound : cumReward (step s (.store 1)) [a₁, a₂] ≤ 1 := by
      cases a₁ with
      | store k =>
        have hna : ¬ isValidAction (step s (.store 1)) (.store k) := by
          simp [hu1, isValidAction_store, isValidStore_def, vec5_head]
        rw [cumReward_cons, cumReward_cons, cumReward_nil, reward_of_not_isValidAction hna]
        have h2 := reward_le_one (step (step s (.store 1)) (.store k)) a₂
        linarith
      | retrieve k =>
        rcases fin2_eq k with rfl | rfl
        · have hrk : isValidRetrieve (step s (.store 1)) 0 := by
            simp [hu1, isValidRetrieve_def, vec3_head]
          have hr_eq : reward (step s (.store 1)) (.retrieve 0) = 0 := by
            rw [reward_retrieve_valid hrk]
            simp [hu1, vec3_head]
          rw [cumReward_cons, cumReward_cons, cumReward_nil, hr_eq]
          have h2 := reward_le_one (step (step s (.store 1)) (.retrieve 0)) a₂
          linarith
        · have hrk : isValidRetrieve (step s (.store 1)) 1 := by
            simp [hu1, isValidRetrieve_def, vec3_head]
          have hr_eq : reward (step s (.store 1)) (.retrieve 1) = 1 := by
            rw [reward_retrieve_valid hrk]
            simp [hu1, vec3_head]
          have hu2 : step (step s (.store 1)) (.retrieve 1) =
              (⟨![![2, 2, 2], ![0, 0, 0]], ![0, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := by
            rw [step_retrieve_valid hrk, hu1]
            simp [vec3_shift, vec3_head, update_vec2_1]
          have h2 : reward (step (step s (.store 1)) (.retrieve 1)) a₂ ≤ 0 := by
            cases a₂ with
            | store m =>
              have hna : ¬ isValidAction (step (step s (.store 1)) (.retrieve 1)) (.store m) := by
                simp [hu2, isValidAction_store, isValidStore_def, vec5_head]
              rw [reward_of_not_isValidAction hna]
              omega
            | retrieve m =>
              rcases fin2_eq m with rfl | rfl
              · have hrm : isValidRetrieve (step (step s (.store 1)) (.retrieve 1)) 0 := by
                  simp [hu2, isValidRetrieve_def, vec3_head]
                rw [reward_retrieve_valid hrm]
                simp [hu2, vec3_head]
              · have hna : ¬ isValidAction (step (step s (.store 1)) (.retrieve 1))
                    (.retrieve 1) := by
                  simp [hu2, isValidAction_retrieve, isValidRetrieve_def, vec3_head]
                rw [reward_of_not_isValidAction hna]
                omega
          rw [cumReward_cons, cumReward_cons, cumReward_nil, hr_eq]
          linarith
    rw [hrew_alt] at halt
    rw [cumReward_cons, reward_store_valid hst] at halt
    linarith

/-- Reachable well-formed counterexample (`C = 3, L = 2, W = 3, N = 5`, with `1 < L < C` and
`1 < W`) showing that a fast-track action need not satisfy finite-horizon optimality: after 5 valid
steps from `initState 3 2 3 5 ![0, 1, 1, 1, 0]`, `.store 1` is a fast-track action with no greedy
retrieval available, yet at horizon `n = 2` starting with `.retrieve 0` earns reward `2` while
starting with `.store 1` earns at most `1`. -/
theorem fastTrack_not_finiteHorizonOptimal_counterexample :
    ∃ (c : Fin 5 → Fin 3) (initSeq : List (Action 2)),
      let s0 := initState 3 2 3 5 c
      let s := run s0 initSeq
      initSeq.length = 5 ∧ IsValidSchedule s0 initSeq ∧ IsWellFormed s ∧
        s.currentColor = 1 ∧ s.buffer 0 = ![2, 2, 2] ∧ s.buffer 1 = ![0, 0, 0] ∧
        s.upstream = ![1, 0, 0, 0, 0] ∧
        IsFastTrack s (.store 1) ∧
        (∀ i : Fin 2, ¬ IsGreedyRetrieve s (.retrieve i)) ∧
        ¬ IsFiniteHorizonOptimal s (.store 1) := by
  let c : Fin 5 → Fin 3 := ![0, 1, 1, 1, 0]
  let initSeq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 0, .store 0]
  let s0 := initState 3 2 3 5 c
  let s := run s0 initSeq
  rcases counterexample_trace with ⟨hvalid, hs_eq⟩
  have hs_val : s =
      (⟨![![2, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := hs_eq
  have hs_run : run (initState 3 2 3 5 c) initSeq =
      (⟨![![2, 2, 2], ![0, 0, 0]], ![1, 0, 0, 0, 0], 1⟩ : PaintShopState 3 2 3 5) := hs_eq
  have hwf : IsWellFormed s := isWellFormed_run (isWellFormed_initState 3 2 3 5 c) initSeq
  have hft : IsFastTrack s (.store 1) := by
    rw [isFastTrack_store, hs_val]
    refine ⟨by omega, fun j ↦ ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases fin3_eq j with rfl | rfl | rfl <;> rfl
    · simp [vec5_head]
    · simp [vec5_head]
  have hnogr : ∀ i : Fin 2, ¬ IsGreedyRetrieve s (.retrieve i) := by
    intro i
    rw [isGreedyRetrieve_retrieve, hs_val]
    rintro ⟨_, heq⟩
    rcases fin2_eq i with rfl | rfl
    · simp only [vec3_head, Matrix.cons_val_zero] at heq
      revert heq
      decide
    · simp only [vec3_head, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
      revert heq
      decide
  have hnot_opt : ¬ IsFiniteHorizonOptimal s (.store 1) := by
    rw [hs_val]
    exact counterexample_not_opt
  refine ⟨c, initSeq, rfl, hvalid, hwf, ?_, ?_, ?_, ?_, hft, hnogr, hnot_opt⟩
  · rw [hs_run]
  · rw [hs_run]
    rfl
  · rw [hs_run]
    rfl
  · rw [hs_run]

private lemma filter_ne_zero_eq_of_mono {C : ℕ} :
    ∀ l : List (Fin (C + 1)),
      (∀ a b : ℕ, a < b → a < l.length → b < l.length →
        (l[a]?.getD 0) = 0 → (l[b]?.getD 0) = 0) →
      l = l.filter (fun x ↦ decide (x ≠ 0)) ++
        List.replicate (l.length - (l.filter (fun x ↦ decide (x ≠ 0))).length) 0 := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons x xs ih =>
    intro hmono
    have ih_xs := ih fun a b hab ha hb hxa ↦
      hmono (a + 1) (b + 1) (Nat.add_lt_add_right hab 1)
        (Nat.add_lt_add_right ha 1) (Nat.add_lt_add_right hb 1) (by simpa using hxa)
    by_cases hx : x = 0
    · have hxs0 : ∀ b : ℕ, b < xs.length → (xs[b]?.getD 0) = 0 := fun b hb ↦ by
        have := hmono 0 (b + 1) (Nat.zero_lt_succ b) (Nat.zero_lt_succ _)
          (Nat.add_lt_add_right hb 1) (by simp [hx])
        simpa using this
      have hf_xs : xs.filter (fun y ↦ decide (y ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨b, hb, rfl⟩
        have hb0 := hxs0 b hb
        simp only [List.getElem?_eq_getElem hb, Option.getD_some] at hb0
        simp [hb0]
      have hxs_rep : xs = List.replicate xs.length 0 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ by
          rcases List.mem_iff_getElem.mp hy with ⟨b, hb, rfl⟩
          have hb0 := hxs0 b hb
          simpa [List.getElem?_eq_getElem hb] using hb0⟩
      rw [List.filter_cons]
      simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        hf_xs, List.nil_append, List.length_nil, Nat.sub_zero, List.length_cons]
      conv_lhs => rw [hxs_rep]
      rw [List.replicate_succ]
    · have hx_dec : decide (x ≠ 0) = true := decide_eq_true hx
      rw [List.filter_cons]
      simp only [hx_dec, ↓reduceIte, List.length_cons]
      conv_lhs => rw [ih_xs]
      have hsub : xs.length + 1 - ((xs.filter (fun y ↦ decide (y ≠ 0))).length + 1) =
          xs.length - (xs.filter (fun y ↦ decide (y ≠ 0))).length := by omega
      rw [hsub, List.cons_append]

private lemma eq_of_fifoList_eq_of_isRightAligned {C W : ℕ}
    {lane₁ lane₂ : Fin W → Fin (C + 1)} (h₁ : IsRightAligned lane₁)
    (h₂ : IsRightAligned lane₂) (heq : fifoList lane₁ = fifoList lane₂) :
    lane₁ = lane₂ := by
  have hmono : ∀ {lane : Fin W → Fin (C + 1)}, IsRightAligned lane →
      ∀ a b : ℕ, a < b → a < ((List.finRange W).reverse.map lane).length →
        b < ((List.finRange W).reverse.map lane).length →
        (((List.finRange W).reverse.map lane)[a]?.getD 0) = 0 →
        (((List.finRange W).reverse.map lane)[b]?.getD 0) = 0 := by
    intro lane hl a b hab ha hb hzero
    have haW : a < W := by simpa using ha
    have hbW : b < W := by simpa using hb
    rw [List.getElem?_eq_getElem ha, Option.getD_some] at hzero
    rw [List.getElem?_eq_getElem hb, Option.getD_some]
    simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
      List.getElem_finRange, Fin.cast_mk] at hzero ⊢
    by_contra hne
    have hle : (⟨W - 1 - b, by omega⟩ : Fin W) ≤ ⟨W - 1 - a, by omega⟩ := by
      rw [Fin.le_def]
      dsimp only
      omega
    exact absurd hzero (hl _ _ hle hne)
  have hm1 := filter_ne_zero_eq_of_mono ((List.finRange W).reverse.map lane₁) (hmono h₁)
  have hm2 := filter_ne_zero_eq_of_mono ((List.finRange W).reverse.map lane₂) (hmono h₂)
  rw [← fifoList_def] at hm1 hm2
  have hmap : (List.finRange W).reverse.map lane₁ = (List.finRange W).reverse.map lane₂ := by
    have hlen1 : ((List.finRange W).reverse.map lane₁).length = W := by simp
    have hlen2 : ((List.finRange W).reverse.map lane₂).length = W := by simp
    rw [hm1, hm2, hlen1, hlen2, heq]
  funext j
  have hidx : W - 1 - j.val < W := by omega
  have hj1 : W - 1 - j.val < ((List.finRange W).reverse.map lane₁).length := by simpa using hidx
  have hj2 : W - 1 - j.val < ((List.finRange W).reverse.map lane₂).length := by simpa using hidx
  have hget := congrArg (fun l : List (Fin (C + 1)) ↦ l[W - 1 - j.val]?) hmap
  rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hget
  simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
    List.getElem_finRange, Fin.cast_mk, Option.some.injEq] at hget
  have hjeq : (⟨W - 1 - (W - 1 - j.val), by omega⟩ : Fin W) = j := by
    ext
    dsimp only
    omega
  simpa [hjeq] using hget

private lemma split_first_store {L : ℕ} (acts : List (Action L))
    (hex : ∃ a ∈ acts, ∃ j : Fin L, a = .store j) :
    ∃ pref j rest, acts = pref ++ [.store j] ++ rest ∧
      ∀ a ∈ pref, ∃ k : Fin L, a = .retrieve k := by
  induction acts with
  | nil => simp at hex
  | cons a as ih =>
    cases a with
    | store j =>
      exact ⟨[], j, as, by simp, fun _ h ↦ by simp at h⟩
    | retrieve k =>
      have hex' : ∃ b ∈ as, ∃ j : Fin L, b = .store j := by
        rcases hex with ⟨b, hb, j, rfl⟩
        rcases List.mem_cons.mp hb with hba | hbs
        · cases hba
        · exact ⟨.store j, hbs, j, rfl⟩
      rcases ih hex' with ⟨pref, j, rest, hsplit, hret⟩
      refine ⟨.retrieve k :: pref, j, rest, by simp [hsplit], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨k, rfl⟩
      · exact hret x hx'

private lemma run_retrievesOnly {C L W N : ℕ} :
    ∀ (pref : List (Action L)) (u₁ u₂ : PaintShopState C L W N),
      (∀ a ∈ pref, ∃ k : Fin L, a = .retrieve k) →
      u₁.buffer = u₂.buffer → u₁.currentColor = u₂.currentColor →
      (IsValidSchedule u₁ pref ↔ IsValidSchedule u₂ pref) ∧
      downstreamSeq u₁ pref = downstreamSeq u₂ pref ∧
      (run u₁ pref).buffer = (run u₂ pref).buffer ∧
      (run u₁ pref).currentColor = (run u₂ pref).currentColor ∧
      (run u₁ pref).upstream = u₁.upstream ∧
      (run u₂ pref).upstream = u₂.upstream := by
  intro pref
  induction pref with
  | nil =>
    intro u₁ u₂ _ hb hc
    simp [hb, hc]
  | cons a as ih =>
    intro u₁ u₂ hret hb hc
    rcases hret a List.mem_cons_self with ⟨k, rfl⟩
    have hret_as : ∀ b ∈ as, ∃ m : Fin L, b = .retrieve m :=
      fun b hb_mem ↦ hret b (List.mem_cons_of_mem _ hb_mem)
    have hvk : isValidRetrieve u₁ k ↔ isValidRetrieve u₂ k := by
      simp [isValidRetrieve_def, hb]
    by_cases hk1 : isValidRetrieve u₁ k
    · have hk2 : isValidRetrieve u₂ k := hvk.mp hk1
      have hb' : (step u₁ (.retrieve k)).buffer = (step u₂ (.retrieve k)).buffer := by
        simp [step_retrieve_valid hk1, step_retrieve_valid hk2, hb]
      have hc' :
          (step u₁ (.retrieve k)).currentColor = (step u₂ (.retrieve k)).currentColor := by
        simp [step_retrieve_valid hk1, step_retrieve_valid hk2, hb]
      have hu1' : (step u₁ (.retrieve k)).upstream = u₁.upstream := by
        simp [step_retrieve_valid hk1]
      have hu2' : (step u₂ (.retrieve k)).upstream = u₂.upstream := by
        simp [step_retrieve_valid hk2]
      rcases ih (step u₁ (.retrieve k)) (step u₂ (.retrieve k)) hret_as hb' hc' with
        ⟨hvs, hds, hrb, hrc, hru1, hru2⟩
      refine ⟨?_, ?_, hrb, hrc, hru1.trans hu1', hru2.trans hu2'⟩
      · simp only [isValidSchedule_cons, isValidAction_retrieve, hk1, hk2, true_and, hvs]
      · simp only [downstreamSeq_cons_retrieve, hk1, hk2, ↓reduceIte, hb, hds]
    · have hk2 : ¬ isValidRetrieve u₂ k := fun h ↦ hk1 (hvk.mpr h)
      have hna1 : ¬ isValidAction u₁ (.retrieve k) := hk1
      have hna2 : ¬ isValidAction u₂ (.retrieve k) := hk2
      rcases ih u₁ u₂ hret_as hb hc with ⟨hvs, hds, hrb, hrc, hru1, hru2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [isValidSchedule_cons, hna1, hna2]
      · simp [downstreamSeq_cons_retrieve, hk1, hk2, hds]
      · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2] using hrb
      · simpa [run_cons, step_of_not_isValidAction hna1, step_of_not_isValidAction hna2] using hrc
      · simpa [run_cons, step_of_not_isValidAction hna1] using hru1
      · simpa [run_cons, step_of_not_isValidAction hna2] using hru2

private def FastTrackShadow {C L W N : ℕ} (j : Fin L) (c₀ : Fin (C + 1))
    (front back : List (Fin (C + 1))) (u₁ u₂ : PaintShopState C L W N) : Prop :=
  IsWellFormed u₁ ∧ IsWellFormed u₂ ∧
    u₁.upstream = u₂.upstream ∧
    u₁.currentColor = u₂.currentColor ∧
    (∀ k : Fin L, k ≠ j → u₁.buffer k = u₂.buffer k) ∧
    fifoList (u₁.buffer j) = front ++ [c₀] ++ back ∧
    fifoList (u₂.buffer j) = front ++ back

private lemma fastTrackShadow_step_store {C L W N : ℕ} {j k : Fin L} {c₀ : Fin (C + 1)}
    {front back : List (Fin (C + 1))} {u₁ u₂ : PaintShopState C L W N}
    (hsh : FastTrackShadow j c₀ front back u₁ u₂) (hk1 : isValidStore u₁ k) :
    ∃ back' : List (Fin (C + 1)),
      isValidStore u₂ k ∧
      FastTrackShadow j c₀ front back' (step u₁ (.store k)) (step u₂ (.store k)) := by
  rcases hsh with ⟨hwf1, hwf2, hup, hcur, hother, hfj1, hfj2⟩
  have hwf1' := isWellFormed_step hwf1 (.store k)
  have hwf2' := isWellFormed_step hwf2 (.store k)
  by_cases hkj : k = j
  · subst hkj
    have hW : 0 < W := hk1.1
    have hlen_lt : (fifoList (u₁.buffer k)).length < W :=
      (laneBack_eq_zero_iff_length_lt (hwf1.1 k) hW).mp hk1.2.1
    have hlen_lt2 : (fifoList (u₂.buffer k)).length < W := by
      rw [hfj1, List.length_append, List.length_append, List.length_singleton] at hlen_lt
      rw [hfj2, List.length_append]
      omega
    have hback2 : laneBack (u₂.buffer k) = 0 :=
      (laneBack_eq_zero_iff_length_lt (hwf2.1 k) hW).mpr hlen_lt2
    have hk2 : isValidStore u₂ k := ⟨hW, hback2, by simpa [hup] using hk1.2.2⟩
    refine ⟨back ++ [headUpstream u₁.upstream], hk2, hwf1', hwf2', ?_, ?_, fun m hm ↦ ?_, ?_, ?_⟩
    · simp [step_store_valid hk1, step_store_valid hk2, hup]
    · simp [step_store_valid hk1, step_store_valid hk2, hcur]
    · simp [step_store_valid hk1, step_store_valid hk2, Function.update_of_ne hm, hother m hm]
    · simp only [step_store_valid hk1, Function.update_self]
      rw [fifoList_pushLane (hwf1.1 k) hW hk1.2.1 hk1.2.2, hfj1]
      simp [List.append_assoc]
    · simp only [step_store_valid hk2, Function.update_self]
      rw [← hup, fifoList_pushLane (hwf2.1 k) hW hback2 hk1.2.2, hfj2]
      simp [List.append_assoc]
  · have hk2 : isValidStore u₂ k := by
      simpa [isValidStore_def, hother k hkj, hup] using hk1
    refine ⟨back, hk2, hwf1', hwf2', ?_, ?_, fun m hm ↦ ?_, ?_, ?_⟩
    · simp [step_store_valid hk1, step_store_valid hk2, hup]
    · simp [step_store_valid hk1, step_store_valid hk2, hcur]
    · by_cases hmk : m = k
      · subst hmk
        simp [step_store_valid hk1, step_store_valid hk2, hother m hkj, hup]
      · simp [step_store_valid hk1, step_store_valid hk2, Function.update_of_ne hmk, hother m hm]
    · simp [step_store_valid hk1, Function.update_of_ne (Ne.symm hkj), hfj1]
    · simp [step_store_valid hk2, Function.update_of_ne (Ne.symm hkj), hfj2]

private lemma fastTrackShadow_step_retrieve_ne {C L W N : ℕ} {j k : Fin L} {c₀ : Fin (C + 1)}
    {front back : List (Fin (C + 1))} {u₁ u₂ : PaintShopState C L W N}
    (hsh : FastTrackShadow j c₀ front back u₁ u₂) (hkj : k ≠ j) (hk1 : isValidRetrieve u₁ k) :
    isValidRetrieve u₂ k ∧
      laneHead (u₂.buffer k) = laneHead (u₁.buffer k) ∧
      FastTrackShadow j c₀ front back (step u₁ (.retrieve k)) (step u₂ (.retrieve k)) := by
  rcases hsh with ⟨hwf1, hwf2, hup, hcur, hother, hfj1, hfj2⟩
  have hbufk := hother k hkj
  have hk2 : isValidRetrieve u₂ k := by simpa [isValidRetrieve_def, hbufk] using hk1
  refine ⟨hk2, by simp [hbufk], isWellFormed_step hwf1 (.retrieve k),
    isWellFormed_step hwf2 (.retrieve k), ?_, ?_, fun m hm ↦ ?_, ?_, ?_⟩
  · simp [step_retrieve_valid hk1, step_retrieve_valid hk2, hup]
  · simp [step_retrieve_valid hk1, step_retrieve_valid hk2, hbufk]
  · by_cases hmk : m = k
    · subst hmk
      simp [step_retrieve_valid hk1, step_retrieve_valid hk2, hbufk]
    · simp [step_retrieve_valid hk1, step_retrieve_valid hk2,
        Function.update_of_ne hmk, hother m hm]
  · simp [step_retrieve_valid hk1, Function.update_of_ne (Ne.symm hkj), hfj1]
  · simp [step_retrieve_valid hk2, Function.update_of_ne (Ne.symm hkj), hfj2]

private lemma fastTrackShadow_step_retrieve_cons {C L W N : ℕ} {j : Fin L}
    {c₀ a : Fin (C + 1)} {front' back : List (Fin (C + 1))} {u₁ u₂ : PaintShopState C L W N}
    (hsh : FastTrackShadow j c₀ (a :: front') back u₁ u₂) (hj1 : isValidRetrieve u₁ j) :
    isValidRetrieve u₂ j ∧
      laneHead (u₁.buffer j) = a ∧ laneHead (u₂.buffer j) = a ∧
      FastTrackShadow j c₀ front' back (step u₁ (.retrieve j)) (step u₂ (.retrieve j)) := by
  rcases hsh with ⟨hwf1, hwf2, hup, hcur, hother, hfj1, hfj2⟩
  have hhead1 : laneHead (u₁.buffer j) = a := by
    have := headD_fifoList_of_isRightAligned (hwf1.1 j)
    rw [hfj1] at this
    simpa using this.symm
  have hhead2 : laneHead (u₂.buffer j) = a := by
    have := headD_fifoList_of_isRightAligned (hwf2.1 j)
    rw [hfj2] at this
    simpa using this.symm
  have hj2 : isValidRetrieve u₂ j := by
    rw [isValidRetrieve_def, hhead2, ← hhead1]
    exact hj1
  refine ⟨hj2, hhead1, hhead2, isWellFormed_step hwf1 (.retrieve j),
    isWellFormed_step hwf2 (.retrieve j), ?_, ?_, fun m hm ↦ ?_, ?_, ?_⟩
  · simp [step_retrieve_valid hj1, step_retrieve_valid hj2, hup]
  · simp [step_retrieve_valid hj1, step_retrieve_valid hj2, hhead1, hhead2]
  · simp [step_retrieve_valid hj1, step_retrieve_valid hj2, Function.update_of_ne hm, hother m hm]
  · simp only [step_retrieve_valid hj1, Function.update_self]
    rw [fifoList_shiftLaneRight (hwf1.1 j), hfj1]
    simp
  · simp only [step_retrieve_valid hj2, Function.update_self]
    rw [fifoList_shiftLaneRight (hwf2.1 j), hfj2]
    simp

private lemma fastTrack_splice_retrieve {C L W N : ℕ} {j : Fin L} {c₀ : Fin (C + 1)} :
    ∀ (rest₁ : List (Action L)) (front back : List (Fin (C + 1)))
      (u₁ u₂ : PaintShopState C L W N),
      FastTrackShadow j c₀ front back u₁ u₂ →
      IsValidSchedule u₁ rest₁ →
      remainingCars (run u₁ rest₁) = 0 →
      ∃ rest₂ : List (Action L),
        IsValidSchedule u₂ rest₂ ∧
        remainingCars (run u₂ rest₂) = 0 ∧
        ∃ ds₁ ds₂ : List (Fin (C + 1)),
          downstreamSeq u₁ rest₁ = ds₁ ++ [c₀] ++ ds₂ ∧
          downstreamSeq u₂ rest₂ = ds₁ ++ ds₂ := by
  intro rest₁
  induction rest₁ with
  | nil =>
    intro front back u₁ u₂ hsh _ hrem
    exfalso
    have hnil := ((remainingCars_eq_zero_iff u₁).mp (by simpa using hrem)).2 j
    rw [hsh.2.2.2.2.2.1] at hnil
    simp at hnil
  | cons act tl ih =>
    intro front back u₁ u₂ hsh hvs hrem
    rw [isValidSchedule_cons] at hvs
    cases act with
    | store k =>
      have hk1 : isValidStore u₁ k := hvs.1
      rcases fastTrackShadow_step_store hsh hk1 with ⟨back', hk2, hsh'⟩
      rcases ih front back' (step u₁ (.store k)) (step u₂ (.store k))
          hsh' hvs.2 (by simpa [run_cons] using hrem) with
        ⟨rest₂', hv2', hrem2', ds₁, ds₂, hds1, hds2⟩
      refine ⟨.store k :: rest₂', ⟨hk2, hv2'⟩, by simpa [run_cons] using hrem2',
        ds₁, ds₂, ?_, ?_⟩
      · simpa [downstreamSeq_cons_store, hk1] using hds1
      · simpa [downstreamSeq_cons_store, hk2] using hds2
    | retrieve k =>
      have hk1 : isValidRetrieve u₁ k := hvs.1
      by_cases hkj : k = j
      · subst hkj
        cases front with
        | nil =>
          rcases hsh with ⟨hwf1, hwf2, hup, _, hother, hfj1, hfj2⟩
          have hwf1' := isWellFormed_step hwf1 (.retrieve k)
          have hhead_eq : laneHead (u₁.buffer k) = c₀ := by
            have := headD_fifoList_of_isRightAligned (hwf1.1 k)
            rw [hfj1] at this
            simpa using this.symm
          have hbuf_k : (step u₁ (.retrieve k)).buffer k = u₂.buffer k := by
            apply eq_of_fifoList_eq_of_isRightAligned (hwf1'.1 k) (hwf2.1 k)
            simp only [step_retrieve_valid hk1, Function.update_self]
            rw [fifoList_shiftLaneRight (hwf1.1 k), hfj1, hfj2]
            simp
          have hbuf_eq : (step u₁ (.retrieve k)).buffer = u₂.buffer := by
            funext m
            by_cases hmk : m = k
            · subst hmk
              exact hbuf_k
            · simp [step_retrieve_valid hk1, Function.update_of_ne hmk, hother m hmk]
          have hup_eq : (step u₁ (.retrieve k)).upstream = u₂.upstream := by
            simp [step_retrieve_valid hk1, hup]
          rcases validSchedule_congr_buffer_upstream tl _ _ hbuf_eq hup_eq with
            ⟨hvs_iff, hds_eq, hrb_eq, hru_eq⟩
          have hrem2 : remainingCars (run u₂ tl) = 0 := by
            rw [remainingCars_congr_buffer_upstream hrb_eq.symm hru_eq.symm]
            simpa [run_cons] using hrem
          refine ⟨tl, hvs_iff.mp hvs.2, hrem2, [], downstreamSeq u₂ tl, ?_, ?_⟩
          · simp only [downstreamSeq_cons_retrieve, hk1, ↓reduceIte, hhead_eq, hds_eq,
              List.nil_append, List.singleton_append]
          · simp
        | cons a front' =>
          rcases fastTrackShadow_step_retrieve_cons hsh hk1 with
            ⟨hk2, hhead1, hhead2, hsh'⟩
          rcases ih front' back (step u₁ (.retrieve k)) (step u₂ (.retrieve k))
              hsh' hvs.2 (by simpa [run_cons] using hrem) with
            ⟨rest₂', hv2', hrem2', ds₁, ds₂, hds1, hds2⟩
          refine ⟨.retrieve k :: rest₂', ⟨hk2, hv2'⟩, by simpa [run_cons] using hrem2',
            a :: ds₁, ds₂, ?_, ?_⟩
          · simp only [downstreamSeq_cons_retrieve, hk1, ↓reduceIte, hhead1, hds1,
              List.cons_append]
          · simp only [downstreamSeq_cons_retrieve, hk2, ↓reduceIte, hhead2, hds2,
              List.cons_append]
      · rcases fastTrackShadow_step_retrieve_ne hsh hkj hk1 with ⟨hk2, hhead_eq, hsh'⟩
        rcases ih front back (step u₁ (.retrieve k)) (step u₂ (.retrieve k))
            hsh' hvs.2 (by simpa [run_cons] using hrem) with
          ⟨rest₂', hv2', hrem2', ds₁, ds₂, hds1, hds2⟩
        refine ⟨.retrieve k :: rest₂', ⟨hk2, hv2'⟩, by simpa [run_cons] using hrem2',
          laneHead (u₁.buffer k) :: ds₁, ds₂, ?_, ?_⟩
        · simp only [downstreamSeq_cons_retrieve, hk1, ↓reduceIte, hds1, List.cons_append]
        · simp only [downstreamSeq_cons_retrieve, hk2, ↓reduceIte, hhead_eq, hds2,
            List.cons_append]

/-- From a well-formed state, every fast-track action is episode optimal. -/
theorem fastTrack_episodeOptimal {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (hs : IsWellFormed s) (hft : IsFastTrack s a) : IsEpisodeOptimal s a := by
  rcases hft with ⟨i, rfl, hW, hempty, hup_ne, hup_eq⟩
  let c₀ := headUpstream s.upstream
  have hback_i : laneBack (s.buffer i) = 0 := by
    rw [laneBack_pos _ hW]
    exact hempty ⟨0, hW⟩
  have hst_i : isValidStore s i := ⟨hW, hback_i, hup_ne⟩
  let s1 := step s (.store i)
  have hslot_i : storeSlot (s.buffer i) = some ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ :=
    storeSlot_eq_last_of_empty hW hempty
  have hhead_s1 : laneHead (s1.buffer i) = c₀ := by
    simp [s1, step_store_valid hst_i, pushLane_def, hslot_i, laneHead_pos _ hW, c₀]
  have hret_i : isValidRetrieve s1 i := by
    rw [isValidRetrieve_def, hhead_s1]
    exact hup_ne
  let s2 := step s1 (.retrieve i)
  have hs2_buf : s2.buffer = s.buffer := by
    funext k x
    by_cases hki : k = i
    · subst hki
      rw [hempty x]
      simp only [s2, step_retrieve_valid hret_i, Function.update_self, shiftLaneRight_apply]
      split_ifs with hx
      · simp only [s1, step_store_valid hst_i, Function.update_self, pushLane_def, hslot_i]
        have hne : (⟨x.val - 1, by omega⟩ : Fin W) ≠
            ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        rw [Function.update_of_ne hne]
        exact hempty _
      · rfl
    · simp [s2, step_retrieve_valid hret_i, s1, step_store_valid hst_i, Function.update_of_ne hki]
  have hs2_up : s2.upstream = shiftUpstream s.upstream := by
    simp [s2, step_retrieve_valid hret_i, s1, step_store_valid hst_i]
  have hs2_cur : s2.currentColor = s.currentColor := by
    simp [s2, step_retrieve_valid hret_i, hhead_s1, c₀, hup_eq]
  refine ⟨hst_i, fun a' seq' hc ↦ ?_⟩
  let acts := a' :: seq'
  have hv_acts : IsValidSchedule s acts := hc.1
  have hrem_acts : remainingCars (run s acts) = 0 := hc.2
  have hex_store : ∃ b ∈ acts, ∃ j : Fin L, b = .store j := by
    by_contra hnone
    push Not at hnone
    have hret_all : ∀ b ∈ acts, ∃ k : Fin L, b = .retrieve k := fun b hb ↦ by
      cases b with
      | retrieve k => exact ⟨k, rfl⟩
      | store j => exact absurd rfl (hnone (.store j) hb j)
    have hup_same := (run_retrievesOnly acts s s hret_all rfl rfl).2.2.2.2.1
    have hnil_end := ((remainingCars_eq_zero_iff (run s acts)).mp hrem_acts).1
    rw [hup_same, upstreamList_eq_nil_iff_headUpstream hs.2] at hnil_end
    exact hup_ne hnil_end
  rcases split_first_store acts hex_store with ⟨pref₁, j, rest₁, hsplit, hret_pref⟩
  have hv_split := hv_acts
  rw [hsplit, isValidSchedule_append, isValidSchedule_append] at hv_split
  rcases hv_split with ⟨⟨hv_pref, hv_st⟩, hv_rest⟩
  have hv_st' : isValidStore (run s pref₁) j := by simpa [isValidSchedule_cons] using hv_st
  have hv_rest' : IsValidSchedule (step (run s pref₁) (.store j)) rest₁ := by
    simpa [run_append] using hv_rest
  rcases run_retrievesOnly pref₁ s s2 hret_pref hs2_buf.symm hs2_cur.symm with
    ⟨hvp_iff, hds_pref, hrb_pref, hrc_pref, hru1_pref, hru2_pref⟩
  let t₁ := run s pref₁
  let t₂ := run s2 pref₁
  have hwt₁ : IsWellFormed t₁ := isWellFormed_run hs pref₁
  have hwt₂ : IsWellFormed t₂ :=
    isWellFormed_run (isWellFormed_step (isWellFormed_step hs (.store i)) (.retrieve i)) pref₁
  let v₁ := step t₁ (.store j)
  have hsh0 : FastTrackShadow j c₀ (fifoList (t₂.buffer j)) [] v₁ t₂ := by
    refine ⟨isWellFormed_step hwt₁ (.store j), hwt₂, ?_, ?_, fun k hkj ↦ ?_, ?_, by simp⟩
    · dsimp only [v₁, t₁, t₂]
      rw [step_store_valid hv_st']
      simp [hru1_pref, hru2_pref, hs2_up]
    · dsimp only [v₁, t₁, t₂]
      rw [step_store_valid hv_st']
      exact hrc_pref
    · dsimp only [v₁, t₁, t₂]
      rw [step_store_valid hv_st']
      simp [Function.update_of_ne hkj, hrb_pref]
    · dsimp only [v₁, t₁, t₂]
      rw [step_store_valid hv_st']
      simp only [Function.update_self, List.append_nil]
      rw [fifoList_pushLane (hwt₁.1 j) hv_st'.1 hv_st'.2.1 hv_st'.2.2, hrb_pref, hru1_pref]
  have hrem_v1 : remainingCars (run v₁ rest₁) = 0 := by
    simpa [hsplit, run_append, run_cons] using hrem_acts
  rcases fastTrack_splice_retrieve rest₁ (fifoList (t₂.buffer j)) [] v₁ t₂ hsh0 hv_rest'
      hrem_v1 with
    ⟨rest₂, hv_rest₂, hrem_rest₂, ds₁, ds₂, hds1_rest, hds2_rest⟩
  let seq := [.retrieve i] ++ pref₁ ++ rest₂
  have hv_new : IsValidSchedule s (.store i :: seq) := by
    have hcons : .store i :: seq = ([.store i, .retrieve i] ++ pref₁) ++ rest₂ := by
      simp [seq, List.append_assoc]
    rw [hcons, isValidSchedule_append, isValidSchedule_append]
    refine ⟨⟨⟨hst_i, hret_i, trivial⟩, hvp_iff.mp hv_pref⟩, ?_⟩
    simpa [run_append, run_cons] using hv_rest₂
  have hrem_new : remainingCars (run s (.store i :: seq)) = 0 := by
    dsimp only [t₂, s2, s1] at hrem_rest₂
    simpa [seq, run_cons, run_append] using hrem_rest₂
  refine ⟨seq, ⟨hv_new, hrem_new⟩, ?_⟩
  have hds_old : downstreamSeq s acts = (downstreamSeq s pref₁ ++ ds₁) ++ [c₀] ++ ds₂ := by
    rw [hsplit, downstreamSeq_append, downstreamSeq_append, run_append,
      downstreamSeq_cons_store]
    simp only [hv_st', ↓reduceIte, downstreamSeq_nil, List.append_nil, run_cons, run_nil]
    have hds1_eq : downstreamSeq (step (run s pref₁) (.store j)) rest₁ = ds₁ ++ [c₀] ++ ds₂ :=
      hds1_rest
    rw [hds1_eq]
    simp [List.append_assoc]
  have hds_new :
      downstreamSeq s (.store i :: seq) = c₀ :: ((downstreamSeq s pref₁ ++ ds₁) ++ ds₂) := by
    have hcons : .store i :: seq = ([.store i, .retrieve i] ++ pref₁) ++ rest₂ := by
      simp [seq, List.append_assoc]
    rw [hcons, downstreamSeq_append, downstreamSeq_append]
    have hds_ft : downstreamSeq s [.store i, .retrieve i] = [c₀] := by
      rw [downstreamSeq_cons_store]
      simp only [hst_i, ↓reduceIte]
      change downstreamSeq s1 [.retrieve i] = [c₀]
      simp only [downstreamSeq_cons_retrieve, hret_i, ↓reduceIte, hhead_s1, downstreamSeq_nil]
    rw [hds_ft]
    have hrun_ft : run s [.store i, .retrieve i] = s2 := rfl
    rw [run_append, hrun_ft]
    change [c₀] ++ downstreamSeq s2 pref₁ ++ downstreamSeq t₂ rest₂ = _
    rw [← hds_pref, hds2_rest]
    simp [List.append_assoc]
  rw [cumReward_of_isValidSchedule hv_acts, cumReward_of_isValidSchedule hv_new,
    hds_old, hds_new, ← hup_eq]
  exact Int.ofNat_le.mpr (colorMatches_append_le_cons c₀ _ _)

end Papers.arxiv_2504_02644
