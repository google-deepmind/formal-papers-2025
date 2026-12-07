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

public import Papers.arxiv_2504_02644.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Paint Shop Trajectories, Rewards, Color Changes, and Optimality

Formalization of multi-step trajectories, the RL reward function, downstream sequences, color-change
counting, complete episodes, exact reward--color-change equivalence, and finite-horizon and
episodic optimality criteria from Sections 3.1, 4.1, 4.4, and 4.5 of Stappert, Lutz, Brammer, and
Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **Rewards and multi-step execution**: `reward`, `run`, `cumReward`, `IsValidSchedule`,
  `filterValidActions` (in `namespace Papers.arxiv_2504_02644`).
- **Downstream sequence and car conservation**: `downstreamSeq`, `colorChanges`, `colorMatches`,
  `carMultiset_run_add_downstreamSeq`, `length_downstreamSeq_add_remainingCars`.
- **Reward--color-change equivalence**: `colorChanges_add_colorMatches`,
  `cumReward_of_isValidSchedule`, `cumReward_add_colorChanges_of_isValidSchedule`.
- **Complete episodes and canonical existence**: `IsCompleteEpisode`,
  `length_downstreamSeq_of_isCompleteEpisode`, `length_eq_two_mul_of_isCompleteEpisode`,
  `cumReward_add_colorChanges_of_isCompleteEpisode`, `exists_isCompleteEpisode_initState`.
- **Optimality notions**: `IsFiniteHorizonOptimal`, `IsEpisodeOptimal`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 3.1 (color changes $z_t$ and $2N$-step episodes);
- Section 4.1 & 4.4 (RL trajectories and reward function Equation (28) `reward-function`);
- Section 4.5 (cumulative reward Equation (30) `eqn:cum_reward` and finite-horizon optimality
  Equation (31)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Single-step reward and trajectory execution -/

/-- Step reward `r(s_t, a)`: `1` for a valid retrieval matching `s.currentColor`, `0` for a
valid retrieval with a color change or a valid store, and `-10` for any invalid action. -/
def reward {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : ℤ :=
  match a with
  | .retrieve i =>
    if isValidRetrieve s i then
      if laneHead (s.buffer i) = s.currentColor then 1 else 0
    else -10
  | .store i =>
    if isValidStore s i then 0 else -10

lemma reward_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    reward s a =
      match a with
      | .retrieve i =>
        if isValidRetrieve s i then
          if laneHead (s.buffer i) = s.currentColor then 1 else 0
        else -10
      | .store i =>
        if isValidStore s i then 0 else -10 := rfl

@[simp]
lemma reward_of_not_isValidAction {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (ha : ¬ isValidAction s a) : reward s a = -10 := by
  cases a with
  | retrieve i =>
    have hi : ¬ isValidRetrieve s i := ha
    simp [reward_def, hi]
  | store i =>
    have hi : ¬ isValidStore s i := ha
    simp [reward_def, hi]

@[simp]
lemma reward_store_valid {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hi : isValidStore s i) : reward s (.store i) = 0 := by
  simp [reward_def, hi]

@[simp]
lemma reward_retrieve_valid {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hi : isValidRetrieve s i) :
    reward s (.retrieve i) = if laneHead (s.buffer i) = s.currentColor then 1 else 0 := by
  simp [reward_def, hi]

/-- Every single-step reward is at most `1`. -/
theorem reward_le_one {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    reward s a ≤ 1 := by
  cases a with
  | retrieve i =>
    by_cases hi : isValidRetrieve s i
    · rw [reward_retrieve_valid hi]
      split_ifs <;> omega
    · have hna : ¬ isValidAction s (.retrieve i) := hi
      rw [reward_of_not_isValidAction hna]
      omega
  | store i =>
    by_cases hi : isValidStore s i
    · rw [reward_store_valid hi]
      omega
    · have hna : ¬ isValidAction s (.store i) := hi
      rw [reward_of_not_isValidAction hna]
      omega

/-- Every single-step reward is at least `-10`. -/
theorem neg_ten_le_reward {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    (-10 : ℤ) ≤ reward s a := by
  cases a with
  | retrieve i =>
    by_cases hi : isValidRetrieve s i
    · rw [reward_retrieve_valid hi]
      split_ifs <;> omega
    · have hna : ¬ isValidAction s (.retrieve i) := hi
      rw [reward_of_not_isValidAction hna]
  | store i =>
    by_cases hi : isValidStore s i
    · rw [reward_store_valid hi]
      omega
    · have hna : ¬ isValidAction s (.store i) := hi
      rw [reward_of_not_isValidAction hna]

/-- Valid actions always yield nonnegative reward (`0` or `1`). -/
theorem reward_nonneg_of_isValidAction {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (ha : isValidAction s a) : 0 ≤ reward s a := by
  cases a with
  | retrieve i =>
    rw [reward_retrieve_valid ha]
    split_ifs <;> omega
  | store i =>
    rw [reward_store_valid ha]

/-- Valid action iff reward is nonnegative. -/
theorem isValidAction_iff_reward_nonneg {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    isValidAction s a ↔ 0 ≤ reward s a := by
  constructor
  · exact reward_nonneg_of_isValidAction
  · intro hr
    by_contra hna
    rw [reward_of_not_isValidAction hna] at hr
    omega

/-- Execute a finite sequence of actions starting from state `s`. -/
def run {C L W N : ℕ} (s : PaintShopState C L W N) : List (Action L) → PaintShopState C L W N
  | [] => s
  | a :: as => run (step s a) as

@[simp, grind =]
lemma run_nil {C L W N : ℕ} (s : PaintShopState C L W N) : run s [] = s := rfl

@[simp, grind =]
lemma run_cons {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) (as : List (Action L)) :
    run s (a :: as) = run (step s a) as := rfl

@[simp]
lemma run_append {C L W N : ℕ} (s : PaintShopState C L W N) (as bs : List (Action L)) :
    run s (as ++ bs) = run (run s as) bs := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- `run` preserves `IsWellFormed`. -/
theorem isWellFormed_run {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (acts : List (Action L)) : IsWellFormed (run s acts) := by
  induction acts generalizing s with
  | nil => exact hs
  | cons a as ih => exact ih (isWellFormed_step hs a)

/-- `run` never increases `remainingCars`. -/
theorem remainingCars_run_le {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (acts : List (Action L)) :
    remainingCars (run s acts) ≤ remainingCars s := by
  induction acts generalizing s with
  | nil => exact le_rfl
  | cons a as ih =>
    exact le_trans (ih (isWellFormed_step hs a)) (remainingCars_step_le hs a)

/-- Cumulative reward `r(s_0, a_1, ..., a_n) = ∑_{t=0}^{n-1} r(s_t, a_{t+1})`. -/
def cumReward {C L W N : ℕ} (s : PaintShopState C L W N) : List (Action L) → ℤ
  | [] => 0
  | a :: as => reward s a + cumReward (step s a) as

@[simp, grind =]
lemma cumReward_nil {C L W N : ℕ} (s : PaintShopState C L W N) : cumReward s [] = 0 := rfl

@[simp, grind =]
lemma cumReward_cons {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L)
    (as : List (Action L)) :
    cumReward s (a :: as) = reward s a + cumReward (step s a) as := rfl

@[simp]
lemma cumReward_append {C L W N : ℕ} (s : PaintShopState C L W N) (as bs : List (Action L)) :
    cumReward s (as ++ bs) = cumReward s as + cumReward (run s as) bs := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    simp [ih, add_assoc]

/-- Any sequence of `n` actions collects cumulative reward at most `n`. -/
theorem cumReward_le_length {C L W N : ℕ} (s : PaintShopState C L W N) (acts : List (Action L)) :
    cumReward s acts ≤ (acts.length : ℤ) := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [cumReward_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := reward_le_one s a
    have h2 := ih (step s a)
    linarith

/-- Predicate asserting that every action in `acts` is valid at the state where it is executed. -/
def IsValidSchedule {C L W N : ℕ} (s : PaintShopState C L W N) : List (Action L) → Prop
  | [] => True
  | a :: as => isValidAction s a ∧ IsValidSchedule (step s a) as

@[simp, grind =]
lemma isValidSchedule_nil {C L W N : ℕ} (s : PaintShopState C L W N) :
    IsValidSchedule s [] ↔ True := Iff.rfl

@[simp, grind =]
lemma isValidSchedule_cons {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L)
    (as : List (Action L)) :
    IsValidSchedule s (a :: as) ↔ isValidAction s a ∧ IsValidSchedule (step s a) as := Iff.rfl

@[simp]
lemma isValidSchedule_append {C L W N : ℕ} (s : PaintShopState C L W N) (as bs : List (Action L)) :
    IsValidSchedule s (as ++ bs) ↔ IsValidSchedule s as ∧ IsValidSchedule (run s as) bs := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    simp [ih, and_assoc]

/-- Valid schedules accumulate nonnegative reward. -/
theorem cumReward_nonneg_of_isValidSchedule {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hv : IsValidSchedule s acts) : 0 ≤ cumReward s acts := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    rw [cumReward_cons]
    have h1 := reward_nonneg_of_isValidAction hv.1
    have h2 := ih hv.2
    linarith

/-- Dropping invalid actions from a schedule without changing the state trajectory. -/
def filterValidActions {C L W N : ℕ} (s : PaintShopState C L W N) :
    List (Action L) → List (Action L)
  | [] => []
  | a :: as =>
    if isValidAction s a then a :: filterValidActions (step s a) as
    else filterValidActions s as

@[simp, grind =]
lemma filterValidActions_nil {C L W N : ℕ} (s : PaintShopState C L W N) :
    filterValidActions s [] = [] := rfl

lemma filterValidActions_cons {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L)
    (as : List (Action L)) :
    filterValidActions s (a :: as) =
      if isValidAction s a then a :: filterValidActions (step s a) as
      else filterValidActions s as := rfl

/-- `filterValidActions` always yields a valid schedule. -/
theorem isValidSchedule_filterValidActions {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) : IsValidSchedule s (filterValidActions s acts) := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [filterValidActions_cons]
    split_ifs with ha
    · exact ⟨ha, ih (step s a)⟩
    · exact ih s

/-- Filtering invalid actions leaves the terminal state unchanged. -/
theorem run_filterValidActions {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) : run s (filterValidActions s acts) = run s acts := by
  induction acts generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [filterValidActions_cons]
    split_ifs with ha
    · simp [ih (step s a)]
    · rw [run_cons, step_of_not_isValidAction ha]
      exact ih s

/-- Filtering invalid actions never increases length. -/
theorem length_filterValidActions_le {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) : (filterValidActions s acts).length ≤ acts.length := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [filterValidActions_cons]
    split_ifs with ha
    · simp [ih (step s a)]
    · exact Nat.le_succ_of_le (ih s)

/-- Filtering invalid actions strictly increases or preserves cumulative reward. -/
theorem cumReward_le_cumReward_filterValidActions {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) : cumReward s acts ≤ cumReward s (filterValidActions s acts) := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [filterValidActions_cons]
    split_ifs with ha
    · simp only [cumReward_cons, add_le_add_iff_left]
      exact ih (step s a)
    · rw [cumReward_cons, step_of_not_isValidAction ha, reward_of_not_isValidAction ha]
      have h := ih s
      linarith

/-! ### Downstream sequence, color changes, and reward equivalence -/

/-- Sequence of car colors appended to the downstream line during `acts` (in retrieval order). -/
def downstreamSeq {C L W N : ℕ} (s : PaintShopState C L W N) :
    List (Action L) → List (Fin (C + 1))
  | [] => []
  | a :: as =>
    match a with
    | .retrieve i =>
      if isValidRetrieve s i then laneHead (s.buffer i) :: downstreamSeq (step s a) as
      else downstreamSeq s as
    | .store i =>
      if isValidStore s i then downstreamSeq (step s a) as
      else downstreamSeq s as

@[simp, grind =]
lemma downstreamSeq_nil {C L W N : ℕ} (s : PaintShopState C L W N) :
    downstreamSeq s [] = [] := rfl

lemma downstreamSeq_cons {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L)
    (as : List (Action L)) :
    downstreamSeq s (a :: as) =
      match a with
      | .retrieve i =>
        if isValidRetrieve s i then laneHead (s.buffer i) :: downstreamSeq (step s a) as
        else downstreamSeq s as
      | .store i =>
        if isValidStore s i then downstreamSeq (step s a) as
        else downstreamSeq s as := rfl

@[simp, grind =]
lemma downstreamSeq_cons_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L)
    (as : List (Action L)) :
    downstreamSeq s (.retrieve i :: as) =
      if isValidRetrieve s i then laneHead (s.buffer i) :: downstreamSeq (step s (.retrieve i)) as
      else downstreamSeq s as := rfl

@[simp, grind =]
lemma downstreamSeq_cons_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L)
    (as : List (Action L)) :
    downstreamSeq s (.store i :: as) =
      if isValidStore s i then downstreamSeq (step s (.store i)) as
      else downstreamSeq s as := rfl

@[simp]
lemma downstreamSeq_append {C L W N : ℕ} (s : PaintShopState C L W N) (as bs : List (Action L)) :
    downstreamSeq s (as ++ bs) = downstreamSeq s as ++ downstreamSeq (run s as) bs := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    cases a with
    | retrieve i =>
      by_cases hi : isValidRetrieve s i
      · simp only [List.cons_append, downstreamSeq_cons_retrieve, hi, ↓reduceIte, run_cons, ih]
      · have hna : ¬ isValidAction s (.retrieve i) := hi
        simp only [List.cons_append, downstreamSeq_cons_retrieve, hi, ↓reduceIte, run_cons,
          step_of_not_isValidAction hna, ih]
    | store i =>
      by_cases hi : isValidStore s i
      · simp only [List.cons_append, downstreamSeq_cons_store, hi, ↓reduceIte, run_cons, ih]
      · have hna : ¬ isValidAction s (.store i) := hi
        simp only [List.cons_append, downstreamSeq_cons_store, hi, ↓reduceIte, run_cons,
          step_of_not_isValidAction hna, ih]

@[simp]
lemma downstreamSeq_filterValidActions {C L W N : ℕ} (s : PaintShopState C L W N)
    (acts : List (Action L)) :
    downstreamSeq s (filterValidActions s acts) = downstreamSeq s acts := by
  induction acts generalizing s with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | retrieve i =>
      by_cases hi : isValidRetrieve s i
      · have hva : isValidAction s (.retrieve i) := hi
        simp only [filterValidActions_cons, hva, ↓reduceIte, downstreamSeq_cons_retrieve, hi, ih]
      · have hna : ¬ isValidAction s (.retrieve i) := hi
        simp only [filterValidActions_cons, hna, ↓reduceIte, downstreamSeq_cons_retrieve, hi, ih]
    | store i =>
      by_cases hi : isValidStore s i
      · have hva : isValidAction s (.store i) := hi
        simp only [filterValidActions_cons, hva, ↓reduceIte, downstreamSeq_cons_store, hi, ih]
      · have hna : ¬ isValidAction s (.store i) := hi
        simp only [filterValidActions_cons, hna, ↓reduceIte, downstreamSeq_cons_store, hi, ih]

/-- Every color recorded in `downstreamSeq s acts` is nonzero. -/
theorem mem_downstreamSeq_ne_zero {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} {c : Fin (C + 1)} (hc : c ∈ downstreamSeq s acts) : c ≠ 0 := by
  induction acts generalizing s with
  | nil => simp at hc
  | cons a as ih =>
    cases a with
    | retrieve i =>
      rw [downstreamSeq_cons_retrieve] at hc
      split_ifs at hc with hi
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact hi
        · exact ih htl
      · exact ih hc
    | store i =>
      rw [downstreamSeq_cons_store] at hc
      split_ifs at hc with hi
      · exact ih hc
      · exact ih hc

/-- Exact car conservation along any trajectory from a well-formed state. -/
theorem carMultiset_run_add_downstreamSeq {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (acts : List (Action L)) :
    carMultiset (run s acts) + Multiset.ofList (downstreamSeq s acts) = carMultiset s := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    cases a with
    | retrieve i =>
      by_cases hi : isValidRetrieve s i
      · have ih' := ih (isWellFormed_step hs (.retrieve i))
        have hret := carMultiset_step_retrieve hs hi
        simp only [run_cons, downstreamSeq_cons_retrieve, hi, ↓reduceIte]
        change carMultiset (run (step s (.retrieve i)) as) +
            ↑(laneHead (s.buffer i) :: downstreamSeq (step s (.retrieve i)) as) =
          carMultiset s
        rw [← Multiset.cons_coe, ← Multiset.singleton_add]
        calc
          carMultiset (run (step s (.retrieve i)) as) +
              ({laneHead (s.buffer i)} +
                Multiset.ofList (downstreamSeq (step s (.retrieve i)) as)) =
            (carMultiset (run (step s (.retrieve i)) as) +
              Multiset.ofList (downstreamSeq (step s (.retrieve i)) as)) +
              {laneHead (s.buffer i)} := by abel
          _ = carMultiset (step s (.retrieve i)) + {laneHead (s.buffer i)} := by rw [ih']
          _ = carMultiset s := hret
      · have hna : ¬ isValidAction s (.retrieve i) := hi
        simp only [run_cons, downstreamSeq_cons_retrieve, hi, ↓reduceIte,
          step_of_not_isValidAction hna]
        exact ih hs
    | store i =>
      by_cases hi : isValidStore s i
      · have ih' := ih (isWellFormed_step hs (.store i))
        have hst := carMultiset_step_store hs hi
        simp only [run_cons, downstreamSeq_cons_store, hi, ↓reduceIte]
        rwa [hst] at ih'
      · have hna : ¬ isValidAction s (.store i) := hi
        simp only [run_cons, downstreamSeq_cons_store, hi, ↓reduceIte,
          step_of_not_isValidAction hna]
        exact ih hs

/-- Total number of retrieved cars plus remaining cars equals initial remaining cars. -/
theorem length_downstreamSeq_add_remainingCars {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (acts : List (Action L)) :
    (downstreamSeq s acts).length + remainingCars (run s acts) = remainingCars s := by
  have h := congrArg Multiset.card (carMultiset_run_add_downstreamSeq hs acts)
  simp only [Multiset.card_add, card_carMultiset, Multiset.coe_card] at h
  omega

/-- Number of color changes between consecutive cars in a downstream sequence. -/
def colorChanges {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + colorChanges (b :: t)

@[simp, grind =]
lemma colorChanges_nil {α : Type*} [DecidableEq α] : colorChanges ([] : List α) = 0 := rfl

@[simp, grind =]
lemma colorChanges_singleton {α : Type*} [DecidableEq α] (a : α) : colorChanges [a] = 0 := rfl

@[simp, grind =]
lemma colorChanges_cons_cons {α : Type*} [DecidableEq α] (a b : α) (t : List α) :
    colorChanges (a :: b :: t) = (if a = b then 0 else 1) + colorChanges (b :: t) := rfl

/-- Number of non-changing retrievals along a downstream sequence starting from initial paint color
`p`. -/
def colorMatches {C : ℕ} (p : Fin (C + 1)) : List (Fin (C + 1)) → ℕ
  | [] => 0
  | d :: ds => (if d = p then 1 else 0) + colorMatches d ds

@[simp, grind =]
lemma colorMatches_nil {C : ℕ} (p : Fin (C + 1)) : colorMatches p [] = 0 := rfl

@[simp, grind =]
lemma colorMatches_cons {C : ℕ} (p d : Fin (C + 1)) (ds : List (Fin (C + 1))) :
    colorMatches p (d :: ds) = (if d = p then 1 else 0) + colorMatches d ds := rfl

/-- Every adjacent transition in a nonempty downstream sequence `d :: ds` is either a color match
or a color change. -/
theorem colorChanges_add_colorMatches {C : ℕ} (d : Fin (C + 1)) (ds : List (Fin (C + 1))) :
    colorChanges (d :: ds) + colorMatches d ds = ds.length := by
  induction ds generalizing d with
  | nil => simp
  | cons b t ih =>
    rw [colorChanges_cons_cons, colorMatches_cons, List.length_cons]
    have h := ih b
    split_ifs <;> omega

/-- If a list contains two distinct elements, it incurs at least one color change. -/
theorem one_le_colorChanges_of_ne {α : Type*} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : 1 ≤ colorChanges l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | cons b t' =>
      rw [colorChanges_cons_cons]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, zero_add]
        have hx' : x ∈ b :: t' := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hab ▸ List.mem_cons_self
          · exact hmem
        have hy' : y ∈ b :: t' := by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hab ▸ List.mem_cons_self
          · exact hmem
        exact ih hx' hy'
      · simp only [hab, ↓reduceIte]
        omega

/-- Cumulative reward of a valid schedule equals the number of color matches from
`s.currentColor`. -/
theorem cumReward_of_isValidSchedule {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hv : IsValidSchedule s acts) :
    cumReward s acts = (colorMatches s.currentColor (downstreamSeq s acts) : ℤ) := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      have ih' := ih hv.2
      rw [cumReward_cons, downstreamSeq_cons_retrieve]
      simp only [hi, ↓reduceIte, reward_retrieve_valid hi, colorMatches_cons,
        step_retrieve_valid hi] at ih' ⊢
      rw [ih']
      split_ifs <;> simp
    | store i =>
      have hi : isValidStore s i := hv.1
      have ih' := ih hv.2
      rw [cumReward_cons, downstreamSeq_cons_store]
      simp only [hi, ↓reduceIte, reward_store_valid hi, zero_add, step_store_valid hi] at ih' ⊢
      exact ih'

/-- Exact relation between cumulative reward and color changes for any valid schedule producing a
nonempty downstream sequence from `s.currentColor = 0`. -/
theorem cumReward_add_colorChanges_of_isValidSchedule {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hs0 : s.currentColor = 0) (hv : IsValidSchedule s acts)
    (hne : downstreamSeq s acts ≠ []) :
    cumReward s acts + (colorChanges (downstreamSeq s acts) : ℤ) =
      ((downstreamSeq s acts).length : ℤ) - 1 := by
  cases hd : downstreamSeq s acts with
  | nil => exact absurd hd hne
  | cons d ds =>
    have hcr := cumReward_of_isValidSchedule hv
    rw [hd, colorMatches_cons, hs0] at hcr
    have hd0 : d ≠ 0 := mem_downstreamSeq_ne_zero (hd ▸ List.mem_cons_self)
    simp only [hd0, ↓reduceIte, zero_add] at hcr
    have hsum := colorChanges_add_colorMatches d ds
    rw [List.length_cons]
    omega

/-! ### Complete episodes -/

/-- A schedule `acts` forms a complete valid episode from state `s` if every action is valid and
zero cars remain in the upstream sequence and buffer afterward. -/
def IsCompleteEpisode {C L W N : ℕ} (s : PaintShopState C L W N) (acts : List (Action L)) :
    Prop :=
  IsValidSchedule s acts ∧ remainingCars (run s acts) = 0

lemma isCompleteEpisode_def {C L W N : ℕ} (s : PaintShopState C L W N) (acts : List (Action L)) :
    IsCompleteEpisode s acts = (IsValidSchedule s acts ∧ remainingCars (run s acts) = 0) := rfl

/-- In a complete episode from a well-formed state, every remaining car appears in
`downstreamSeq`. -/
theorem length_downstreamSeq_of_isCompleteEpisode {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hs : IsWellFormed s) (hc : IsCompleteEpisode s acts) :
    (downstreamSeq s acts).length = remainingCars s := by
  have h := length_downstreamSeq_add_remainingCars hs acts
  rw [hc.2] at h
  omega

/-- In a complete episode from `initState C L W N c`, the downstream multiset equals the upstream
car multiset. -/
theorem multiset_downstreamSeq_of_isCompleteEpisode {C L W N : ℕ} (c : Fin N → Fin C)
    {acts : List (Action L)} (hc : IsCompleteEpisode (initState C L W N c) acts) :
    Multiset.ofList (downstreamSeq (initState C L W N c) acts) =
      Multiset.ofList (upstreamList (initState C L W N c).upstream) := by
  have h := carMultiset_run_add_downstreamSeq (isWellFormed_initState C L W N c) acts
  have hrem0 : carMultiset (run (initState C L W N c) acts) = 0 := by
    rw [← Multiset.card_eq_zero, card_carMultiset, hc.2]
  have hinit_buf :
      ∑ i : Fin L, Multiset.ofList (fifoList ((initState C L W N c).buffer i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnil : fifoList ((initState C L W N c).buffer i) = [] := by
      rw [fifoList_eq_nil_iff]
      intro j
      rfl
    simp [hnil]
  rw [hrem0, zero_add, carMultiset_def, hinit_buf, add_zero] at h
  exact h

/-- Count of store actions in a schedule. -/
def storeCount {L : ℕ} (acts : List (Action L)) : ℕ :=
  (acts.filter fun a ↦ match a with | .store _ => true | .retrieve _ => false).length

/-- Count of retrieve actions in a schedule. -/
def retrieveCount {L : ℕ} (acts : List (Action L)) : ℕ :=
  (acts.filter fun a ↦ match a with | .retrieve _ => true | .store _ => false).length

@[simp, grind =]
lemma storeCount_nil (L : ℕ) : storeCount ([] : List (Action L)) = 0 := rfl

@[simp, grind =]
lemma storeCount_cons_store {L : ℕ} (i : Fin L) (acts : List (Action L)) :
    storeCount (.store i :: acts) = storeCount acts + 1 := by
  simp [storeCount]

@[simp, grind =]
lemma storeCount_cons_retrieve {L : ℕ} (i : Fin L) (acts : List (Action L)) :
    storeCount (.retrieve i :: acts) = storeCount acts := by
  simp [storeCount]

@[simp, grind =]
lemma retrieveCount_nil (L : ℕ) : retrieveCount ([] : List (Action L)) = 0 := rfl

@[simp, grind =]
lemma retrieveCount_cons_retrieve {L : ℕ} (i : Fin L) (acts : List (Action L)) :
    retrieveCount (.retrieve i :: acts) = retrieveCount acts + 1 := by
  simp [retrieveCount]

@[simp, grind =]
lemma retrieveCount_cons_store {L : ℕ} (i : Fin L) (acts : List (Action L)) :
    retrieveCount (.store i :: acts) = retrieveCount acts := by
  simp [retrieveCount]

lemma storeCount_add_retrieveCount {L : ℕ} (acts : List (Action L)) :
    storeCount acts + retrieveCount acts = acts.length := by
  induction acts with
  | nil => simp
  | cons a as ih =>
    cases a <;> simp only [storeCount_cons_retrieve, storeCount_cons_store,
      retrieveCount_cons_retrieve, retrieveCount_cons_store, List.length_cons] <;> omega

private lemma retrieveCount_eq_length_downstreamSeq {C L W N : ℕ} {s : PaintShopState C L W N}
    {acts : List (Action L)} (hv : IsValidSchedule s acts) :
    retrieveCount acts = (downstreamSeq s acts).length := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      simp only [retrieveCount_cons_retrieve, downstreamSeq_cons_retrieve, hi, ↓reduceIte,
        List.length_cons]
      exact congrArg (· + 1) (ih hv.2)
    | store i =>
      have hi : isValidStore s i := hv.1
      simp only [retrieveCount_cons_store, downstreamSeq_cons_store, hi, ↓reduceIte]
      exact ih hv.2

private lemma length_upstreamList_run_add_storeCount {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {acts : List (Action L)} (hv : IsValidSchedule s acts) :
    (upstreamList (run s acts).upstream).length + storeCount acts =
      (upstreamList s.upstream).length := by
  induction acts generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [isValidSchedule_cons] at hv
    cases a with
    | retrieve i =>
      have hi : isValidRetrieve s i := hv.1
      have hst : (step s (.retrieve i)).upstream = s.upstream := by
        rw [step_retrieve_valid hi]
      have ih' := ih (isWellFormed_step hs (.retrieve i)) hv.2
      rw [hst] at ih'
      rw [run_cons, storeCount_cons_retrieve]
      exact ih'
    | store i =>
      have hi : isValidStore s i := hv.1
      have hup : upstreamList s.upstream =
          headUpstream s.upstream :: upstreamList (shiftUpstream s.upstream) := by
        rw [upstreamList_shiftUpstream hs.2, ← headD_upstreamList_of_isLeftAligned hs.2]
        have hne : upstreamList s.upstream ≠ [] := by
          rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]
          exact hi.2.2
        cases hL : upstreamList s.upstream with
        | nil => exact absurd hL hne
        | cons hd tl => simp
      have hst : (step s (.store i)).upstream = shiftUpstream s.upstream := by
        rw [step_store_valid hi]
      have ih' := ih (isWellFormed_step hs (.store i)) hv.2
      rw [hst] at ih'
      rw [run_cons, hup, List.length_cons, storeCount_cons_store]
      omega

/-- Any complete valid episode starting from `initState C L W N c` has exact length `2 * N` (`N`
stores followed by `N` retrieves). -/
theorem length_eq_two_mul_of_isCompleteEpisode {C L W N : ℕ} (c : Fin N → Fin C)
    {acts : List (Action L)} (hc : IsCompleteEpisode (initState C L W N c) acts) :
    acts.length = 2 * N := by
  have hs := isWellFormed_initState C L W N c
  have hret : retrieveCount acts = N := by
    rw [retrieveCount_eq_length_downstreamSeq hc.1,
      length_downstreamSeq_of_isCompleteEpisode hs hc, remainingCars_initState]
  have hst : storeCount acts = N := by
    have h1 := length_upstreamList_run_add_storeCount hs hc.1
    have hrun0 : upstreamList (run (initState C L W N c) acts).upstream = [] :=
      ((remainingCars_eq_zero_iff _).mp hc.2).1
    have hinit : (upstreamList (initState C L W N c).upstream).length = N := by
      have hrem := remainingCars_initState C L W N c
      rw [remainingCars_def] at hrem
      have hbuf : ∀ i : Fin L, (fifoList ((initState C L W N c).buffer i)).length = 0 := fun i ↦ by
        have hnil : fifoList ((initState C L W N c).buffer i) = [] := by
          rw [fifoList_eq_nil_iff]
          intro j
          rfl
        simp [hnil]
      simpa [hbuf] using hrem
    rw [hrun0, List.length_nil, zero_add, hinit] at h1
    exact h1
  rw [← storeCount_add_retrieveCount acts, hst, hret]
  omega

/-- Exact reward--color-change equation for any complete valid episode from `initState C L W N c`
when `0 < N`: maximizing cumulative reward is equivalent to minimizing color changes. -/
theorem cumReward_add_colorChanges_of_isCompleteEpisode {C L W N : ℕ} (hN : 0 < N)
    (c : Fin N → Fin C) {acts : List (Action L)}
    (hc : IsCompleteEpisode (initState C L W N c) acts) :
    cumReward (initState C L W N c) acts +
        (colorChanges (downstreamSeq (initState C L W N c) acts) : ℤ) =
      (N : ℤ) - 1 := by
  have hlen := length_downstreamSeq_of_isCompleteEpisode (isWellFormed_initState C L W N c) hc
  rw [remainingCars_initState] at hlen
  have hne : downstreamSeq (initState C L W N c) acts ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  have h := cumReward_add_colorChanges_of_isValidSchedule
    (initState_currentColor C L W N c) hc.1 hne
  rwa [hlen] at h

/-- Canonical store-and-immediately-retrieve complete episode of length `2 * N` using lane `0`,
showing that `IsCompleteEpisode` is inhabited whenever `0 < L` and `0 < W`. -/
def trivialCompleteEpisode (L N : ℕ) (hL : 0 < L) : List (Action L) :=
  List.flatten (List.replicate N [Action.store ⟨0, hL⟩, Action.retrieve ⟨0, hL⟩])

/-- When `0 < L` and `0 < W`, `trivialCompleteEpisode L N hL` forms a complete valid episode from
`initState C L W N c`. -/
theorem isCompleteEpisode_trivialCompleteEpisode {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (c : Fin N → Fin C) :
    IsCompleteEpisode (initState C L W N c) (trivialCompleteEpisode L N hL) := by
  have gen : ∀ (k : ℕ) (s : PaintShopState C L W N), IsWellFormed s →
      (∀ i j, s.buffer i j = 0) → remainingCars s = k →
      (upstreamList s.upstream).length = k →
      IsCompleteEpisode s
        (List.flatten (List.replicate k [Action.store ⟨0, hL⟩, .retrieve ⟨0, hL⟩])) := by
    intro k
    induction k with
    | zero =>
      intro s _ _ hrem _
      simp [isCompleteEpisode_def, hrem]
    | succ k ih =>
      intro s hs hb hrem hup
      have hhead : headUpstream s.upstream ≠ 0 := by
        intro h0
        rw [← upstreamList_eq_nil_iff_headUpstream hs.2] at h0
        rw [h0, List.length_nil] at hup
        omega
      have hback0 : laneBack (s.buffer ⟨0, hL⟩) = 0 := by
        rw [laneBack_pos _ hW]
        exact hb ⟨0, hL⟩ ⟨0, hW⟩
      have hst : isValidStore s ⟨0, hL⟩ := ⟨hW, hback0, hhead⟩
      have hslot : storeSlot (s.buffer ⟨0, hL⟩) = some ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ :=
        storeSlot_eq_last_of_empty hW (hb ⟨0, hL⟩)
      let s1 := step s (.store ⟨0, hL⟩)
      have hhead1 : laneHead (s1.buffer ⟨0, hL⟩) = headUpstream s.upstream := by
        simp [s1, step_store_valid hst, pushLane_def, hslot, laneHead_pos _ hW]
      have hret : isValidRetrieve s1 ⟨0, hL⟩ := by
        rw [isValidRetrieve_def, hhead1]
        exact hhead
      let s2 := step s1 (.retrieve ⟨0, hL⟩)
      have hs1 : IsWellFormed s1 := isWellFormed_step hs (.store ⟨0, hL⟩)
      have hs2 : IsWellFormed s2 := isWellFormed_step hs1 (.retrieve ⟨0, hL⟩)
      have hb2 : ∀ i j, s2.buffer i j = 0 := by
        intro i j
        by_cases hi0 : i = ⟨0, hL⟩
        · subst hi0
          simp only [s2, step_retrieve_valid hret, Function.update_self, shiftLaneRight_apply]
          split_ifs with hj
          · simp only [s1, step_store_valid hst, Function.update_self, pushLane_def, hslot]
            have hne : (⟨j.val - 1, by omega⟩ : Fin W) ≠
                ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
              intro heq
              have := congrArg Fin.val heq
              dsimp only at this
              omega
            rw [Function.update_of_ne hne]
            exact hb ⟨0, hL⟩ _
          · rfl
        · simp [s2, step_retrieve_valid hret, Function.update_of_ne hi0,
            s1, step_store_valid hst, hb i j]
      have hrem2 : remainingCars s2 = k := by
        have hr2 := remainingCars_step_retrieve hs1 hret
        have hr1 := remainingCars_step_store hs hst
        change remainingCars s2 + 1 = remainingCars s1 at hr2
        change remainingCars s1 = remainingCars s at hr1
        omega
      have hup2 : (upstreamList s2.upstream).length = k := by
        have hbuf2 : ∀ i : Fin L, fifoList (s2.buffer i) = [] := fun i ↦ by
          rw [fifoList_eq_nil_iff]
          exact hb2 i
        have hrem_def := remainingCars_def s2
        simpa [hbuf2, hrem2] using hrem_def.symm
      have ih_rec := ih s2 hs2 hb2 hrem2 hup2
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      refine ⟨?_, ih_rec.2⟩
      rw [isValidSchedule_cons, isValidSchedule_cons]
      exact ⟨hst, hret, ih_rec.1⟩
  have hup_init : (upstreamList (initState C L W N c).upstream).length = N := by
    have h := remainingCars_initState C L W N c
    rw [remainingCars_def] at h
    have hb : ∀ i : Fin L, (fifoList ((initState C L W N c).buffer i)).length = 0 := fun i ↦ by
      have hnil : fifoList ((initState C L W N c).buffer i) = [] := by
        rw [fifoList_eq_nil_iff]
        intro j
        rfl
      simp [hnil]
    simpa [hb] using h
  exact gen N (initState C L W N c) (isWellFormed_initState C L W N c)
    (fun _ _ ↦ rfl) (remainingCars_initState C L W N c) hup_init

/-- Convenience existence lemma: a complete valid episode exists whenever `0 < L` and `0 < W`. -/
theorem exists_isCompleteEpisode_initState {C L W N : ℕ} (hL : 0 < L) (hW : 0 < W)
    (c : Fin N → Fin C) : ∃ acts : List (Action L), IsCompleteEpisode (initState C L W N c) acts :=
  ⟨trivialCompleteEpisode L N hL, isCompleteEpisode_trivialCompleteEpisode hL hW c⟩

/-! ### Optimality criteria -/

/-- Finite-horizon optimality of an action `aStar` at state `s`: for every remaining horizon `n`,
`aStar` admits an `n`-step continuation whose cumulative reward is at least that of any alternative
`a' :: seq'` with `seq'.length = n`. -/
def IsFiniteHorizonOptimal {C L W N : ℕ} (s : PaintShopState C L W N) (aStar : Action L) :
    Prop :=
  ∀ n : ℕ, ∃ seq : List (Action L), seq.length = n ∧
    ∀ a' : Action L, ∀ seq' : List (Action L), seq'.length = n →
      cumReward s (a' :: seq') ≤ cumReward s (aStar :: seq)

lemma isFiniteHorizonOptimal_def {C L W N : ℕ} (s : PaintShopState C L W N) (aStar : Action L) :
    IsFiniteHorizonOptimal s aStar =
      (∀ n : ℕ, ∃ seq : List (Action L), seq.length = n ∧
        ∀ a' : Action L, ∀ seq' : List (Action L), seq'.length = n →
          cumReward s (a' :: seq') ≤ cumReward s (aStar :: seq)) := rfl

/-- Episodic optimality of an action `aStar` at state `s`: `aStar` is valid in `s`, and for every
complete valid episode starting with an alternative action `a'`, there exists a complete valid
episode starting with `aStar` achieving at least as large cumulative reward. -/
def IsEpisodeOptimal {C L W N : ℕ} (s : PaintShopState C L W N) (aStar : Action L) : Prop :=
  isValidAction s aStar ∧
    ∀ a' : Action L, ∀ seq' : List (Action L), IsCompleteEpisode s (a' :: seq') →
      ∃ seq : List (Action L), IsCompleteEpisode s (aStar :: seq) ∧
        cumReward s (a' :: seq') ≤ cumReward s (aStar :: seq)

lemma isEpisodeOptimal_def {C L W N : ℕ} (s : PaintShopState C L W N) (aStar : Action L) :
    IsEpisodeOptimal s aStar =
      (isValidAction s aStar ∧
        ∀ a' : Action L, ∀ seq' : List (Action L), IsCompleteEpisode s (a' :: seq') →
          ∃ seq : List (Action L), IsCompleteEpisode s (aStar :: seq) ∧
            cumReward s (a' :: seq') ≤ cumReward s (aStar :: seq)) := rfl

end Papers.arxiv_2504_02644
