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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel

/-!
# Paint Shop Multi-Lane Buffer Model: States, Actions, Encodings, and Transitions

Foundational formalization of the paint shop problem with flexible storage and retrieval over an
$L \times W$ first-in-first-out (FIFO) multi-lane buffer and $C$ colors from Sections 3.1 and
4.1--4.3 of Stappert, Lutz, Brammer, and Neumann (`arXiv:2504.02644v2`).

## Main declarations

- **States, actions, and ILP carrier**: `PaintShopState`, `Action`, `actionCodeEquiv`, `initState`,
  `filledState`, `PaintShopILP`, `ilpColorChanges` (in `namespace Papers.arxiv_2504_02644`).
- **Lookahead and one-hot encodings**: `lookahead`, `oneHot`, `oneHotState`, `oneHot_injective`,
  `oneHotState_injective`.
- **Transition dynamics**: `headUpstream`, `laneHead`, `laneBack`, `isValidStore`,
  `isValidRetrieve`, `isValidAction`, `storeSlot`, `shiftUpstream`, `shiftLaneRight`, `pushLane`,
  `step`.
- **Well-formedness and FIFO queue correspondence**: `IsRightAligned`, `IsLeftAligned`,
  `IsWellFormed`, `fifoList`, `upstreamList`, `carMultiset`, `remainingCars`,
  `isWellFormed_initState`, `isWellFormed_step`, `fifoList_pushLane`, `fifoList_shiftLaneRight`,
  `carMultiset_step_store`, `carMultiset_step_retrieve`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 3.1 (`tbl:optim_problem`, `fig:visualization_form`, Equation (1) `eqn:target` ILP
  objective carrier, initialization Equations (4)--(6));
- Section 4.1--4.3 (Equations (25)--(27) state, one-hot, and action space representations,
  Equation (29) action validity mask, transition Algorithms 1--2 `alg:transition_storage` and
  `alg:transition_retrieval`).

## Formalization Notes

- In Algorithm 1 (`alg:transition_storage`, lines 573--576), the loop writes
  `e_{t+1,n} = e_{t,n}` for `n = 2, ..., N` followed by `e_{t+1,N} = 0` without shifting index
  `n` left by one; `shiftUpstream` implements the left-shift `e_{t+1,n} = e_{t,n+1}` matching
  Equation (7) (`eqn: Sequence_update1`).

-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### States, actions, and initial configurations -/

/-- State of a paint shop with `C` colors (`0` denotes empty, `1..C` denote car colors),
`L` buffer lanes of width `W`, and an upstream sequence buffer of capacity `N`. -/
@[ext]
structure PaintShopState (C L W N : ℕ) where
  /-- Buffer colors `B_{t,i,j} ∈ {0, ..., C}` for lane `i` and slot `j`. -/
  buffer : Fin L → Fin W → Fin (C + 1)
  /-- Upstream car sequence `e_{t,n} ∈ {0, ..., C}` for position `n`. -/
  upstream : Fin N → Fin (C + 1)
  /-- Current painting color `p_t ∈ {0, ..., C}` (`0` before the first retrieval). -/
  currentColor : Fin (C + 1)
  deriving DecidableEq

/-- Discrete actions in the `L`-lane paint shop: retrieving from lane `i` (`1..L`) or storing into
lane `i` (`L+1..2L`). -/
inductive Action (L : ℕ) : Type
  | retrieve (lane : Fin L) : Action L
  | store (lane : Fin L) : Action L
  deriving DecidableEq, Repr

/-- Finite enumeration of discrete actions across the `L` retrieval and `L` storage lanes. -/
instance instFintypeAction (L : ℕ) : Fintype (Action L) where
  elems := (Finset.univ.image Action.retrieve) ∪ (Finset.univ.image Action.store)
  complete a := by
    cases a with
    | retrieve i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | store i => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Bijection between `Action L` and `Fin (2 * L)`, matching retrieval codes `0..L-1` (paper
codes `1..L`) and storage codes `L..2L-1` (paper codes `L+1..2L`). -/
def actionCodeEquiv (L : ℕ) : Action L ≃ Fin (2 * L) where
  toFun a :=
    match a with
    | .retrieve i => ⟨i.val, by omega⟩
    | .store i => ⟨L + i.val, by omega⟩
  invFun k :=
    if h : k.val < L then .retrieve ⟨k.val, h⟩
    else .store ⟨k.val - L, by omega⟩
  left_inv a := by
    cases a with
    | retrieve i => simp [i.isLt]
    | store i =>
      have hnot : ¬ (L + i.val < L) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.val < L
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

lemma actionCodeEquiv_retrieve (L : ℕ) (i : Fin L) :
    (actionCodeEquiv L (.retrieve i)).val = i.val := rfl

lemma actionCodeEquiv_store (L : ℕ) (i : Fin L) :
    (actionCodeEquiv L (.store i)).val = L + i.val := rfl

/-- Initial state for an upstream car sequence `c : Fin N → Fin C` (`1`-indexed colors `c_n + 1`)
with an empty buffer and `currentColor = 0`. -/
def initState (C L W N : ℕ) (c : Fin N → Fin C) : PaintShopState C L W N where
  buffer := fun _ _ ↦ 0
  upstream := fun n ↦ (c n).succ
  currentColor := 0

/-- State with an initially occupied buffer `b` (for evaluating pre-filled buffers), upstream
sequence `c`, and initial painting color `0`. -/
def filledState {C L W N : ℕ} (b : Fin L → Fin W → Fin (C + 1)) (c : Fin N → Fin C) :
    PaintShopState C L W N where
  buffer := b
  upstream := fun n ↦ (c n).succ
  currentColor := 0

@[simp, grind =]
lemma initState_buffer (C L W N : ℕ) (c : Fin N → Fin C) (i : Fin L) (j : Fin W) :
    (initState C L W N c).buffer i j = 0 := rfl

@[simp, grind =]
lemma initState_upstream (C L W N : ℕ) (c : Fin N → Fin C) (n : Fin N) :
    (initState C L W N c).upstream n = (c n).succ := rfl

@[simp, grind =]
lemma initState_currentColor (C L W N : ℕ) (c : Fin N → Fin C) :
    (initState C L W N c).currentColor = 0 := rfl

@[simp, grind =]
lemma filledState_buffer {C L W N : ℕ} (b : Fin L → Fin W → Fin (C + 1)) (c : Fin N → Fin C) :
    (filledState b c).buffer = b := rfl

@[simp, grind =]
lemma filledState_upstream {C L W N : ℕ} (b : Fin L → Fin W → Fin (C + 1)) (c : Fin N → Fin C)
    (n : Fin N) : (filledState b c).upstream n = (c n).succ := rfl

@[simp, grind =]
lemma filledState_currentColor {C L W N : ℕ} (b : Fin L → Fin W → Fin (C + 1)) (c : Fin N → Fin C) :
    (filledState b c).currentColor = 0 := rfl

/-! ### Lookahead and one-hot state representation -/

/-- `K`-car lookahead extracted from the front of the upstream sequence (padded with `0` beyond
`N`). -/
def lookahead (K : ℕ) {C L W N : ℕ} (s : PaintShopState C L W N) : Fin K → Fin (C + 1) :=
  fun k ↦ if h : k.val < N then s.upstream ⟨k.val, h⟩ else 0

lemma lookahead_def (K : ℕ) {C L W N : ℕ} (s : PaintShopState C L W N) :
    lookahead K s = fun k ↦ if h : k.val < N then s.upstream ⟨k.val, h⟩ else 0 := rfl

@[simp, grind =]
lemma lookahead_apply (K : ℕ) {C L W N : ℕ} (s : PaintShopState C L W N) (k : Fin K) :
    lookahead K s k = if h : k.val < N then s.upstream ⟨k.val, h⟩ else 0 := rfl

/-- One-hot encoding `o(c) ∈ ℝ^C`: the zero vector if `c = 0`, and the standard basis vector at
coordinate `c - 1` if `1 ≤ c ≤ C`. -/
def oneHot (C : ℕ) (c : Fin (C + 1)) : Fin C → ℝ :=
  fun j ↦ if j.val + 1 = c.val then 1 else 0

lemma oneHot_def (C : ℕ) (c : Fin (C + 1)) :
    oneHot C c = fun j ↦ if j.val + 1 = c.val then 1 else 0 := rfl

@[simp, grind =]
lemma oneHot_apply (C : ℕ) (c : Fin (C + 1)) (j : Fin C) :
    oneHot C c j = if j.val + 1 = c.val then 1 else 0 := rfl

@[simp]
lemma oneHot_zero (C : ℕ) : oneHot C 0 = 0 := by
  ext j
  simp

/-- A nonzero color `c.succ` maps to the `c`-th standard basis vector under `oneHot`. -/
lemma oneHot_succ (C : ℕ) (c : Fin C) (j : Fin C) :
    oneHot C c.succ j = if j = c then 1 else 0 := by
  simp [Fin.ext_iff]

/-- The coordinate sum of `oneHot C c` is `0` for empty `c = 0` and `1` for any color `c ≠ 0`. -/
theorem sum_oneHot (C : ℕ) (c : Fin (C + 1)) :
    ∑ j : Fin C, oneHot C c j = if c = 0 then 0 else 1 := by
  cases c using Fin.cases with
  | zero => simp
  | succ k =>
    have hfilt : (Finset.univ.filter fun j : Fin C ↦ j.val = k.val) = {k} := by
      ext j
      simp [Fin.ext_iff]
    simp [Fin.succ_ne_zero, hfilt]

/-- `oneHot C` is injective on `{0, ..., C}`. -/
theorem oneHot_injective (C : ℕ) : Function.Injective (oneHot C) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ kb =>
      have h := congrFun hab kb
      simp at h
  | succ ka =>
    cases b using Fin.cases with
    | zero =>
      have h := congrFun hab ka
      simp at h
    | succ kb =>
      have h := congrFun hab ka
      simp only [oneHot_succ, ↓reduceIte] at h
      have hkb : ka = kb := by
        by_contra hne
        simp [hne] at h
      rw [hkb]

/-- One-hot state representation `(o(B), o(e_{1..K}), o(p_t))` of the state vector. -/
def oneHotState (K : ℕ) {C L W N : ℕ} (s : PaintShopState C L W N) :
    (Fin L × Fin W → Fin C → ℝ) × (Fin K → Fin C → ℝ) × (Fin C → ℝ) :=
  (fun ij ↦ oneHot C (s.buffer ij.1 ij.2),
   fun k ↦ oneHot C (lookahead K s k),
   oneHot C s.currentColor)

lemma oneHotState_def (K : ℕ) {C L W N : ℕ} (s : PaintShopState C L W N) :
    oneHotState K s =
      (fun ij ↦ oneHot C (s.buffer ij.1 ij.2),
       fun k ↦ oneHot C (lookahead K s k),
       oneHot C s.currentColor) := rfl

/-- When the lookahead covers the full upstream sequence (`N ≤ K`), `oneHotState K` is
injective on `PaintShopState C L W N`. -/
theorem oneHotState_injective {C L W N K : ℕ} (hNK : N ≤ K) :
    Function.Injective (oneHotState K (C := C) (L := L) (W := W) (N := N)) := by
  intro s₁ s₂ h
  have hbuf := (Prod.mk.inj h).1
  have hrest := (Prod.mk.inj h).2
  have hlook := (Prod.mk.inj hrest).1
  have hcur := (Prod.mk.inj hrest).2
  apply PaintShopState.ext
  · funext i j
    exact oneHot_injective C (congrFun hbuf (i, j))
  · funext n
    have hk := congrFun hlook ⟨n.val, lt_of_lt_of_le n.isLt hNK⟩
    have hl := oneHot_injective C hk
    simpa [lookahead_apply, n.isLt] using hl
  · exact oneHot_injective C hcur

/-! ### Slot helpers, action validity, and transition functions -/

/-- Front (first incoming) color `e_{t,1}` of the upstream sequence, or `0` if `N = 0`. -/
def headUpstream {C N : ℕ} (u : Fin N → Fin (C + 1)) : Fin (C + 1) :=
  if h : 0 < N then u ⟨0, h⟩ else 0

lemma headUpstream_def {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    headUpstream u = if h : 0 < N then u ⟨0, h⟩ else 0 := rfl

@[simp]
lemma headUpstream_zero {C : ℕ} (u : Fin 0 → Fin (C + 1)) : headUpstream u = 0 := rfl

lemma headUpstream_pos {C N : ℕ} (u : Fin N → Fin (C + 1)) (hN : 0 < N) :
    headUpstream u = u ⟨0, hN⟩ := by
  simp [headUpstream_def, hN]

/-- Rightmost (retrieval-end) color `B_{t,i,W}` of a buffer lane, or `0` if `W = 0`. -/
def laneHead {C W : ℕ} (lane : Fin W → Fin (C + 1)) : Fin (C + 1) :=
  if h : 0 < W then lane ⟨W - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

lemma laneHead_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    laneHead lane = if h : 0 < W then lane ⟨W - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0 := rfl

@[simp]
lemma laneHead_zero {C : ℕ} (lane : Fin 0 → Fin (C + 1)) : laneHead lane = 0 := rfl

lemma laneHead_pos {C W : ℕ} (lane : Fin W → Fin (C + 1)) (hW : 0 < W) :
    laneHead lane = lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
  simp [laneHead_def, hW]

/-- Leftmost (storage-end) entry `B_{t,i,1}` of a buffer lane, or `0` if `W = 0`. -/
def laneBack {C W : ℕ} (lane : Fin W → Fin (C + 1)) : Fin (C + 1) :=
  if h : 0 < W then lane ⟨0, h⟩ else 0

lemma laneBack_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    laneBack lane = if h : 0 < W then lane ⟨0, h⟩ else 0 := rfl

@[simp]
lemma laneBack_zero {C : ℕ} (lane : Fin 0 → Fin (C + 1)) : laneBack lane = 0 := rfl

lemma laneBack_pos {C W : ℕ} (lane : Fin W → Fin (C + 1)) (hW : 0 < W) :
    laneBack lane = lane ⟨0, hW⟩ := by
  simp [laneBack_def, hW]

/-- Storing into lane `i` is valid when `0 < W`, `B_{t,i,1} = 0` (lane not full), and
`e_{t,1} ≠ 0` (upstream sequence non-empty). -/
def isValidStore {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) : Prop :=
  0 < W ∧ laneBack (s.buffer i) = 0 ∧ headUpstream s.upstream ≠ 0

/-- Retrieving from lane `i` is valid when `B_{t,i,W} ≠ 0` (lane non-empty). -/
def isValidRetrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) : Prop :=
  laneHead (s.buffer i) ≠ 0

/-- Action validity predicate matching the invalid-action mask. -/
def isValidAction {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Prop :=
  match a with
  | .retrieve i => isValidRetrieve s i
  | .store i => isValidStore s i

lemma isValidStore_def {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    isValidStore s i = (0 < W ∧ laneBack (s.buffer i) = 0 ∧ headUpstream s.upstream ≠ 0) := rfl

lemma isValidRetrieve_def {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    isValidRetrieve s i = (laneHead (s.buffer i) ≠ 0) := rfl

@[simp, grind =]
lemma isValidAction_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    isValidAction s (.retrieve i) ↔ isValidRetrieve s i := Iff.rfl

@[simp, grind =]
lemma isValidAction_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    isValidAction s (.store i) ↔ isValidStore s i := Iff.rfl

/-- Decidability of `isValidStore s`. -/
instance instDecidablePredIsValidStore {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (isValidStore s) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Decidability of `isValidRetrieve s`. -/
instance instDecidablePredIsValidRetrieve {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (isValidRetrieve s) := fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- Decidability of `isValidAction s`. -/
instance instDecidablePredIsValidAction {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (isValidAction s)
  | .retrieve i => inferInstanceAs (Decidable (isValidRetrieve s i))
  | .store i => inferInstanceAs (Decidable (isValidStore s i))

/-- Rightmost empty position `j* = max { j | lane j = 0 }` in a lane, or `none` if full. -/
def storeSlot {C W : ℕ} (lane : Fin W → Fin (C + 1)) : Option (Fin W) :=
  (Finset.univ.filter fun j : Fin W ↦ lane j = 0).max

lemma storeSlot_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    storeSlot lane = (Finset.univ.filter fun j : Fin W ↦ lane j = 0).max := rfl

/-- If `storeSlot lane = some j*`, then `lane j* = 0` and every slot strictly to the right of
`j*` is non-empty. -/
theorem storeSlot_eq_some_iff {C W : ℕ} (lane : Fin W → Fin (C + 1)) (jStar : Fin W) :
    storeSlot lane = some jStar ↔ lane jStar = 0 ∧ ∀ j : Fin W, jStar < j → lane j ≠ 0 := by
  rw [storeSlot_def]
  change (Finset.univ.filter fun j : Fin W ↦ lane j = 0).max = (jStar : WithBot (Fin W)) ↔ _
  constructor
  · intro hmax
    have hmem := Finset.mem_of_max hmax
    rw [Finset.mem_filter] at hmem
    refine ⟨hmem.2, fun j hj h0 ↦ ?_⟩
    have hle : (j : WithBot (Fin W)) ≤ (Finset.univ.filter fun k : Fin W ↦ lane k = 0).max :=
      Finset.le_max (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    rw [hmax] at hle
    exact absurd (WithBot.coe_le_coe.mp hle) (not_le_of_gt hj)
  · rintro ⟨hj0, hgt⟩
    have hmem : jStar ∈ Finset.univ.filter fun j : Fin W ↦ lane j = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ jStar, hj0⟩
    have hne : (Finset.univ.filter fun j : Fin W ↦ lane j = 0).Nonempty := ⟨jStar, hmem⟩
    rw [← Finset.coe_max' hne]
    congr 1
    rw [Finset.max'_eq_iff]
    refine ⟨hmem, fun j hj ↦ ?_⟩
    rw [Finset.mem_filter] at hj
    by_contra hnot
    exact hgt j (lt_of_not_ge hnot) hj.2

/-- `storeSlot lane = none` if and only if every slot in `lane` is nonzero. -/
theorem storeSlot_eq_none_iff {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    storeSlot lane = none ↔ ∀ j : Fin W, lane j ≠ 0 := by
  rw [storeSlot_def]
  change (Finset.univ.filter fun j : Fin W ↦ lane j = 0).max = ⊥ ↔ _
  rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff]
  simp

/-- `storeSlot lane` is `some` whenever there exists an empty slot in `lane`. -/
theorem isSome_storeSlot_iff {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    (storeSlot lane).isSome ↔ ∃ j : Fin W, lane j = 0 := by
  cases h : storeSlot lane with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (storeSlot_eq_none_iff lane).mp h
  | some j =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨j, ((storeSlot_eq_some_iff lane j).mp h).1⟩

/-- Shifting the upstream sequence one step forward (`e_{t+1,n} = e_{t,n+1}` and `e_{t+1,N} = 0`).
-/
def shiftUpstream {C N : ℕ} (u : Fin N → Fin (C + 1)) : Fin N → Fin (C + 1) :=
  fun n ↦ if h : n.val + 1 < N then u ⟨n.val + 1, h⟩ else 0

lemma shiftUpstream_def {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    shiftUpstream u = fun n ↦ if h : n.val + 1 < N then u ⟨n.val + 1, h⟩ else 0 := rfl

@[simp, grind =]
lemma shiftUpstream_apply {C N : ℕ} (u : Fin N → Fin (C + 1)) (n : Fin N) :
    shiftUpstream u n = if h : n.val + 1 < N then u ⟨n.val + 1, h⟩ else 0 := rfl

/-- Shifting a buffer lane one slot to the right on retrieval (`B_{t+1,i,1} = 0` and
`B_{t+1,i,j+1} = B_{t,i,j}`). -/
def shiftLaneRight {C W : ℕ} (lane : Fin W → Fin (C + 1)) : Fin W → Fin (C + 1) :=
  fun j ↦ if _h : 0 < j.val then lane ⟨j.val - 1, by omega⟩ else 0

lemma shiftLaneRight_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    shiftLaneRight lane =
      fun j ↦ if _h : 0 < j.val then lane ⟨j.val - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
lemma shiftLaneRight_apply {C W : ℕ} (lane : Fin W → Fin (C + 1)) (j : Fin W) :
    shiftLaneRight lane j = if _h : 0 < j.val then lane ⟨j.val - 1, by omega⟩ else 0 := rfl

/-- Pushing color `c` into the rightmost empty position of a buffer lane. -/
def pushLane {C W : ℕ} (lane : Fin W → Fin (C + 1)) (c : Fin (C + 1)) : Fin W → Fin (C + 1) :=
  match storeSlot lane with
  | some jStar => Function.update lane jStar c
  | none => lane

lemma pushLane_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) (c : Fin (C + 1)) :
    pushLane lane c =
      match storeSlot lane with
      | some jStar => Function.update lane jStar c
      | none => lane := rfl

/-- Single-step paint shop state transition `s_{t+1} = T(s_t, a)`: invalid actions leave the state
unchanged, valid stores advance the upstream sequence and push into the rightmost empty slot of
lane `i`, and valid retrieves update the current color and shift lane `i` right. -/
def step {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : PaintShopState C L W N :=
  match a with
  | .store i =>
    if isValidStore s i then
      { buffer := Function.update s.buffer i (pushLane (s.buffer i) (headUpstream s.upstream))
        upstream := shiftUpstream s.upstream
        currentColor := s.currentColor }
    else s
  | .retrieve i =>
    if isValidRetrieve s i then
      { buffer := Function.update s.buffer i (shiftLaneRight (s.buffer i))
        upstream := s.upstream
        currentColor := laneHead (s.buffer i) }
    else s

lemma step_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    step s a =
      match a with
      | .store i =>
        if isValidStore s i then
          { buffer := Function.update s.buffer i (pushLane (s.buffer i) (headUpstream s.upstream))
            upstream := shiftUpstream s.upstream
            currentColor := s.currentColor }
        else s
      | .retrieve i =>
        if isValidRetrieve s i then
          { buffer := Function.update s.buffer i (shiftLaneRight (s.buffer i))
            upstream := s.upstream
            currentColor := laneHead (s.buffer i) }
        else s := rfl

@[simp]
lemma step_of_not_isValidAction {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (ha : ¬ isValidAction s a) : step s a = s := by
  cases a with
  | store i => simp [step_def, show ¬ isValidStore s i from ha]
  | retrieve i => simp [step_def, show ¬ isValidRetrieve s i from ha]

@[simp]
lemma step_store_valid {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hi : isValidStore s i) :
    step s (.store i) =
      { buffer := Function.update s.buffer i (pushLane (s.buffer i) (headUpstream s.upstream))
        upstream := shiftUpstream s.upstream
        currentColor := s.currentColor } := by
  simp [step_def, hi]

@[simp]
lemma step_retrieve_valid {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hi : isValidRetrieve s i) :
    step s (.retrieve i) =
      { buffer := Function.update s.buffer i (shiftLaneRight (s.buffer i))
        upstream := s.upstream
        currentColor := laneHead (s.buffer i) } := by
  simp [step_def, hi]

/-! ### Well-formedness invariants and FIFO queue correspondence -/

/-- A buffer lane is right-aligned (free of interior empty holes) when every occupied slot has
only occupied slots to its right. -/
def IsRightAligned {C W : ℕ} (lane : Fin W → Fin (C + 1)) : Prop :=
  ∀ j₁ j₂ : Fin W, j₁ ≤ j₂ → lane j₁ ≠ 0 → lane j₂ ≠ 0

lemma isRightAligned_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    IsRightAligned lane = ∀ j₁ j₂ : Fin W, j₁ ≤ j₂ → lane j₁ ≠ 0 → lane j₂ ≠ 0 := rfl

/-- An upstream array is left-aligned when every occupied position has only occupied positions to
its left. -/
def IsLeftAligned {C N : ℕ} (u : Fin N → Fin (C + 1)) : Prop :=
  ∀ n₁ n₂ : Fin N, n₁ ≤ n₂ → u n₂ ≠ 0 → u n₁ ≠ 0

lemma isLeftAligned_def {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    IsLeftAligned u = ∀ n₁ n₂ : Fin N, n₁ ≤ n₂ → u n₂ ≠ 0 → u n₁ ≠ 0 := rfl

/-- A paint shop state is well-formed when every buffer lane is right-aligned and the upstream
sequence is left-aligned. -/
def IsWellFormed {C L W N : ℕ} (s : PaintShopState C L W N) : Prop :=
  (∀ i : Fin L, IsRightAligned (s.buffer i)) ∧ IsLeftAligned s.upstream

lemma isWellFormed_def {C L W N : ℕ} (s : PaintShopState C L W N) :
    IsWellFormed s = ((∀ i : Fin L, IsRightAligned (s.buffer i)) ∧ IsLeftAligned s.upstream) :=
  rfl

/-- An initial state with an empty buffer and positive upstream colors is well-formed. -/
theorem isWellFormed_initState (C L W N : ℕ) (c : Fin N → Fin C) :
    IsWellFormed (initState C L W N c) := by
  refine ⟨fun _ j₁ j₂ _ hj₁ ↦ by simp at hj₁, fun n₁ n₂ _ _ ↦ ?_⟩
  simp [Fin.succ_ne_zero]

/-- In a right-aligned lane with `0 < W`, `laneBack lane = 0` holds iff there is an empty slot. -/
theorem laneBack_eq_zero_iff_of_isRightAligned {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) (hW : 0 < W) :
    laneBack lane = 0 ↔ ∃ j : Fin W, lane j = 0 := by
  rw [laneBack_pos lane hW]
  constructor
  · intro h0
    exact ⟨⟨0, hW⟩, h0⟩
  · rintro ⟨j, hj⟩
    by_contra hne
    exact absurd hj (hl ⟨0, hW⟩ j (Fin.le_def.mpr (Nat.zero_le _)) hne)

/-- In a right-aligned lane, `laneHead lane = 0` holds iff the entire lane is empty. -/
theorem laneHead_eq_zero_iff_of_isRightAligned {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) :
    laneHead lane = 0 ↔ ∀ j : Fin W, lane j = 0 := by
  by_cases hW : 0 < W
  · rw [laneHead_pos lane hW]
    constructor
    · intro h0 j
      by_contra hne
      have hj_le : j ≤ ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
        rw [Fin.le_def]
        exact Nat.le_pred_of_lt j.isLt
      exact absurd h0 (hl j ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ hj_le hne)
    · intro hall
      exact hall _
  · have hW0 : W = 0 := by omega
    subst hW0
    simp

/-- If a lane is completely empty (`lane j = 0` for all `j`) and `0 < W`, then `storeSlot lane`
selects the rightmost position `⟨W - 1, _⟩`. -/
theorem storeSlot_eq_last_of_empty {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hW : 0 < W) (hempty : ∀ j : Fin W, lane j = 0) :
    storeSlot lane = some ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
  rw [storeSlot_eq_some_iff]
  refine ⟨hempty _, fun j hj ↦ ?_⟩
  exfalso
  rw [Fin.lt_def] at hj
  dsimp only at hj
  omega

/-- Pushing a nonzero color preserves right-alignment. -/
theorem isRightAligned_pushLane {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) {c : Fin (C + 1)} (hc : c ≠ 0) :
    IsRightAligned (pushLane lane c) := by
  rw [pushLane_def]
  cases hs : storeSlot lane with
  | none => exact hl
  | some jStar =>
    dsimp only
    have hspec := (storeSlot_eq_some_iff lane jStar).mp hs
    intro j₁ j₂ hle hj₁
    by_cases h1 : j₁ = jStar
    · by_cases h2 : j₂ = jStar
      · rw [h2, Function.update_self]
        exact hc
      · rw [Function.update_of_ne h2]
        exact hspec.2 j₂ (lt_of_le_of_ne (h1 ▸ hle) (Ne.symm h2))
    · rw [Function.update_of_ne h1] at hj₁
      by_cases h2 : j₂ = jStar
      · rw [h2, Function.update_self]
        exact hc
      · rw [Function.update_of_ne h2]
        exact hl j₁ j₂ hle hj₁

/-- Shifting a right-aligned lane right preserves right-alignment. -/
theorem isRightAligned_shiftLaneRight {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) : IsRightAligned (shiftLaneRight lane) := by
  intro j₁ j₂ hle hj₁
  simp only [shiftLaneRight_apply] at hj₁ ⊢
  split_ifs at hj₁ with h1
  · have h2 : 0 < j₂.val := lt_of_lt_of_le h1 (Fin.le_def.mp hle)
    simp only [h2, ↓reduceDIte]
    apply hl ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1, by omega⟩ _ hj₁
    rw [Fin.le_def]
    exact Nat.sub_le_sub_right (Fin.le_def.mp hle) 1
  · exact absurd rfl hj₁

/-- Left-shifting a left-aligned upstream sequence preserves left-alignment. -/
theorem isLeftAligned_shiftUpstream {C N : ℕ} {u : Fin N → Fin (C + 1)}
    (hu : IsLeftAligned u) : IsLeftAligned (shiftUpstream u) := by
  intro n₁ n₂ hle hn₂
  simp only [shiftUpstream_apply] at hn₂ ⊢
  split_ifs at hn₂ with h2
  · have h1 : n₁.val + 1 < N := lt_of_le_of_lt (Nat.add_le_add_right (Fin.le_def.mp hle) 1) h2
    simp only [h1, ↓reduceDIte]
    apply hu ⟨n₁.val + 1, h1⟩ ⟨n₂.val + 1, h2⟩ _ hn₂
    rw [Fin.le_def]
    exact Nat.add_le_add_right (Fin.le_def.mp hle) 1
  · exact absurd rfl hn₂

/-- `step` preserves well-formedness (`IsWellFormed`). -/
theorem isWellFormed_step {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (a : Action L) : IsWellFormed (step s a) := by
  cases a with
  | store i =>
    by_cases hv : isValidStore s i
    · rw [step_store_valid hv]
      refine ⟨fun k ↦ ?_, isLeftAligned_shiftUpstream hs.2⟩
      by_cases hki : k = i
      · subst hki
        simpa using isRightAligned_pushLane (hs.1 k) hv.2.2
      · simpa [Function.update_of_ne hki] using hs.1 k
    · have hna : ¬ isValidAction s (.store i) := hv
      rw [step_of_not_isValidAction hna]
      exact hs
  | retrieve i =>
    by_cases hv : isValidRetrieve s i
    · rw [step_retrieve_valid hv]
      refine ⟨fun k ↦ ?_, hs.2⟩
      by_cases hki : k = i
      · subst hki
        simpa using isRightAligned_shiftLaneRight (hs.1 k)
      · simpa [Function.update_of_ne hki] using hs.1 k
    · have hna : ¬ isValidAction s (.retrieve i) := hv
      rw [step_of_not_isValidAction hna]
      exact hs

/-- Ordered list of cars in a buffer lane from the retrieval end (`W - 1`) to the storage end
(`0`), omitting empty slots. -/
def fifoList {C W : ℕ} (lane : Fin W → Fin (C + 1)) : List (Fin (C + 1)) :=
  ((List.finRange W).reverse.map lane).filter (fun c ↦ decide (c ≠ 0))

lemma fifoList_def {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    fifoList lane = ((List.finRange W).reverse.map lane).filter (fun c ↦ decide (c ≠ 0)) := rfl

/-- Ordered list of remaining cars in the upstream sequence from front (`0`) to back (`N - 1`). -/
def upstreamList {C N : ℕ} (u : Fin N → Fin (C + 1)) : List (Fin (C + 1)) :=
  ((List.finRange N).map u).filter (fun c ↦ decide (c ≠ 0))

lemma upstreamList_def {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    upstreamList u = ((List.finRange N).map u).filter (fun c ↦ decide (c ≠ 0)) := rfl

lemma fifoList_length_le {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    (fifoList lane).length ≤ W := by
  rw [fifoList_def]
  calc
    (((List.finRange W).reverse.map lane).filter (fun c ↦ decide (c ≠ 0))).length
        ≤ ((List.finRange W).reverse.map lane).length := List.length_filter_le _ _
    _ = W := by simp

lemma upstreamList_length_le {C N : ℕ} (u : Fin N → Fin (C + 1)) :
    (upstreamList u).length ≤ N := by
  rw [upstreamList_def]
  calc
    (((List.finRange N).map u).filter (fun c ↦ decide (c ≠ 0))).length
        ≤ ((List.finRange N).map u).length := List.length_filter_le _ _
    _ = N := by simp

/-- All entries in `fifoList lane` are nonzero. -/
theorem mem_fifoList_ne_zero {C W : ℕ} {lane : Fin W → Fin (C + 1)} {c : Fin (C + 1)}
    (hc : c ∈ fifoList lane) : c ≠ 0 := by
  rw [fifoList_def, List.mem_filter] at hc
  simpa using hc.2

/-- All entries in `upstreamList u` are nonzero. -/
theorem mem_upstreamList_ne_zero {C N : ℕ} {u : Fin N → Fin (C + 1)} {c : Fin (C + 1)}
    (hc : c ∈ upstreamList u) : c ≠ 0 := by
  rw [upstreamList_def, List.mem_filter] at hc
  simpa using hc.2

/-- `fifoList lane = []` iff the lane is completely empty. -/
theorem fifoList_eq_nil_iff {C W : ℕ} (lane : Fin W → Fin (C + 1)) :
    fifoList lane = [] ↔ ∀ j : Fin W, lane j = 0 := by
  rw [fifoList_def, List.filter_eq_nil_iff]
  simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and, decide_eq_true_eq,
    forall_exists_index, forall_apply_eq_imp_iff, not_not]

/-- Under right alignment, `fifoList lane = []` iff `laneHead lane = 0`. -/
theorem fifoList_eq_nil_iff_laneHead {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) : fifoList lane = [] ↔ laneHead lane = 0 := by
  rw [fifoList_eq_nil_iff, laneHead_eq_zero_iff_of_isRightAligned hl]

/-- Under left alignment, `upstreamList u = []` iff `headUpstream u = 0`. -/
theorem upstreamList_eq_nil_iff_headUpstream {C N : ℕ} {u : Fin N → Fin (C + 1)}
    (hu : IsLeftAligned u) : upstreamList u = [] ↔ headUpstream u = 0 := by
  rw [upstreamList_def, List.filter_eq_nil_iff]
  simp only [List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq,
    forall_exists_index, forall_apply_eq_imp_iff, not_not]
  by_cases hN : 0 < N
  · rw [headUpstream_pos u hN]
    constructor
    · intro h
      exact h ⟨0, hN⟩
    · intro h0 n
      by_contra hne
      exact absurd h0 (hu ⟨0, hN⟩ n (Fin.le_def.mpr (Nat.zero_le _)) hne)
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

private lemma length_filter_lt_iff_exists_false {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length < l.length ↔ ∃ a ∈ l, p a = false := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases ha : p a
    · simp [ha, ih]
    · simp only [Bool.not_eq_true] at ha
      simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.mem_cons]
      constructor
      · intro _
        exact ⟨a, Or.inl rfl, ha⟩
      · intro _
        exact Nat.lt_succ_of_le (List.length_filter_le p as)

/-- Under right alignment with `0 < W`, `laneBack lane = 0` iff `(fifoList lane).length < W`. -/
theorem laneBack_eq_zero_iff_length_lt {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) (hW : 0 < W) :
    laneBack lane = 0 ↔ (fifoList lane).length < W := by
  rw [laneBack_eq_zero_iff_of_isRightAligned hl hW]
  have hlen : ((List.finRange W).reverse.map lane).length = W := by simp
  constructor
  · rintro ⟨j, hj⟩
    rw [fifoList_def]
    calc
      (((List.finRange W).reverse.map lane).filter (fun c ↦ decide (c ≠ 0))).length
          < ((List.finRange W).reverse.map lane).length := by
        rw [length_filter_lt_iff_exists_false]
        exact ⟨0, List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_finRange j), hj⟩, by simp⟩
      _ = W := hlen
  · intro hlt
    rw [fifoList_def] at hlt
    have hlt' : (((List.finRange W).reverse.map lane).filter (fun c ↦ decide (c ≠ 0))).length <
        ((List.finRange W).reverse.map lane).length := by
      rwa [hlen]
    rw [length_filter_lt_iff_exists_false] at hlt'
    rcases hlt' with ⟨c, hc_mem, hc_pred⟩
    rcases List.mem_map.mp hc_mem with ⟨j, _, hj⟩
    simp only [decide_eq_false_iff_not, not_not] at hc_pred
    exact ⟨j, hj.trans hc_pred⟩

private lemma map_reverse_finRange_eq_cons {C W : ℕ} (lane : Fin W → Fin (C + 1)) (hW : 0 < W) :
    ∃ tl, (List.finRange W).reverse.map lane =
        lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ :: tl ∧
      (List.finRange W).reverse.map (shiftLaneRight lane) = tl ++ [0] := by
  refine ⟨((List.finRange W).reverse.map lane).tail, ?_, ?_⟩
  · have hlen_pos : 0 < ((List.finRange W).reverse.map lane).length := by simp [hW]
    have hhd : ((List.finRange W).reverse.map lane)[0]'hlen_pos =
        lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ := by
      simp
    cases hL : (List.finRange W).reverse.map lane with
    | nil => simp [hL] at hlen_pos
    | cons hd tl =>
      simp only [hL, List.getElem_cons_zero] at hhd
      rw [hhd]
      rfl
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_reverse, List.length_finRange, List.length_append,
        List.length_tail, List.length_singleton]
      omega
    · intro k hk1 hk2
      have hkW : k < W := by simpa using hk1
      simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
        List.getElem_finRange, Fin.cast_mk, shiftLaneRight_apply]
      split_ifs with hpos
      · have hk_lt_tail : k < ((List.finRange W).reverse.map lane).tail.length := by
          simp
          omega
        rw [List.getElem_append_left hk_lt_tail, List.getElem_tail]
        simp only [List.getElem_map, List.getElem_reverse, List.length_finRange,
          List.getElem_finRange, Fin.cast_mk]
        congr 1
      · have hk_eq : k = W - 1 := by omega
        have hk_tail_len : ((List.finRange W).reverse.map lane).tail.length = W - 1 := by simp
        rw [List.getElem_append_right (by omega)]
        simp [hk_eq]

/-- Right-shifting a right-aligned lane pops the head of `fifoList`. -/
theorem fifoList_shiftLaneRight {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) :
    fifoList (shiftLaneRight lane) = (fifoList lane).tail := by
  by_cases hW : 0 < W
  · rcases map_reverse_finRange_eq_cons lane hW with ⟨tl, hmap, hshift⟩
    rw [fifoList_def, fifoList_def, hmap, hshift]
    by_cases h0 : lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0
    · have hall : ∀ j : Fin W, lane j = 0 :=
        (laneHead_eq_zero_iff_of_isRightAligned hl).mp (by rwa [laneHead_pos lane hW])
      have hf_tl : tl.filter (fun c ↦ decide (c ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ (List.finRange W).reverse.map lane := hmap ▸ List.mem_cons_of_mem _ hx
        rcases List.mem_map.mp hx' with ⟨j, _, rfl⟩
        simp [hall j]
      rw [List.filter_append, List.filter_cons, List.filter_cons, hf_tl]
      simp [h0]
    · simp [h0]
  · have hW0 : W = 0 := by omega
    subst hW0
    simp [fifoList]

/-- Under right alignment, the head of `fifoList lane` equals `laneHead lane`. -/
theorem headD_fifoList_of_isRightAligned {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) :
    (fifoList lane).headD 0 = laneHead lane := by
  by_cases hW : 0 < W
  · rcases map_reverse_finRange_eq_cons lane hW with ⟨tl, hmap, _⟩
    rw [fifoList_def, hmap, laneHead_pos lane hW]
    by_cases h0 : lane ⟨W - 1, Nat.sub_lt hW Nat.zero_lt_one⟩ = 0
    · have hall : ∀ j : Fin W, lane j = 0 :=
        (laneHead_eq_zero_iff_of_isRightAligned hl).mp (by rwa [laneHead_pos lane hW])
      have hf_tl : tl.filter (fun c ↦ decide (c ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ (List.finRange W).reverse.map lane := hmap ▸ List.mem_cons_of_mem _ hx
        rcases List.mem_map.mp hx' with ⟨j, _, rfl⟩
        simp [hall j]
      rw [List.filter_cons, hf_tl]
      simp [h0]
    · simp [h0]
  · have hW0 : W = 0 := by omega
    subst hW0
    simp [fifoList]

/-- Pushing a nonzero color `c` into a right-aligned lane with an empty leftmost slot appends `c`
to the end of `fifoList`. -/
theorem fifoList_pushLane {C W : ℕ} {lane : Fin W → Fin (C + 1)}
    (hl : IsRightAligned lane) (hW : 0 < W) (hback : laneBack lane = 0)
    {c : Fin (C + 1)} (hc : c ≠ 0) :
    fifoList (pushLane lane c) = fifoList lane ++ [c] := by
  obtain ⟨j0, hj0⟩ := (laneBack_eq_zero_iff_of_isRightAligned hl hW).mp hback
  have hsome := (isSome_storeSlot_iff lane).mpr ⟨j0, hj0⟩
  cases hs : storeSlot lane with
  | none => simp [hs] at hsome
  | some jStar =>
    have hspec := (storeSlot_eq_some_iff lane jStar).mp hs
    have hpush : pushLane lane c = Function.update lane jStar c := by
      simp [pushLane_def, hs]
    rw [fifoList_def, fifoList_def, hpush]
    let idx := W - 1 - jStar.val
    have hlen : (List.finRange W).reverse.length = W := by simp
    have hidx_lt : idx < (List.finRange W).reverse.length := by
      rw [hlen]
      omega
    let l₁ := (List.finRange W).reverse.take idx
    let l₂ := (List.finRange W).reverse.drop (idx + 1)
    have hget : ((List.finRange W).reverse)[idx]'hidx_lt = jStar := by
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange, Fin.cast_mk]
      ext
      dsimp only [idx]
      omega
    have hrev : (List.finRange W).reverse = l₁ ++ jStar :: l₂ := by
      conv_lhs => rw [← List.take_append_drop idx (List.finRange W).reverse]
      rw [List.drop_eq_getElem_cons hidx_lt, hget]
    have hl₁ : ∀ j ∈ l₁, lane j ≠ 0 := by
      intro j hj
      rw [List.mem_take_iff_getElem] at hj
      rcases hj with ⟨m, hm_lt, hm_eq⟩
      have hm_idx : m < idx := by
        simp only [hlen] at hm_lt
        omega
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        Fin.cast_mk] at hm_eq
      apply hspec.2
      rw [← hm_eq, Fin.lt_def]
      dsimp only [idx] at hm_idx ⊢
      omega
    have hl₂ : ∀ j ∈ l₂, lane j = 0 := by
      intro j hj
      rw [List.mem_drop_iff_getElem] at hj
      rcases hj with ⟨m, hm_lt, hm_eq⟩
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        Fin.cast_mk] at hm_eq
      by_contra hne
      have hj_lt : j < jStar := by
        rw [← hm_eq, Fin.lt_def]
        dsimp only [idx]
        omega
      exact absurd hspec.1 (hl j jStar (le_of_lt hj_lt) hne)
    have hjStar_not_l₁ : jStar ∉ l₁ := fun hm ↦ hl₁ jStar hm hspec.1
    have hjStar_not_l₂ : jStar ∉ l₂ := fun hm ↦ by
      have hnodup : (l₁ ++ jStar :: l₂).Nodup :=
        hrev ▸ (List.nodup_reverse.mpr (List.nodup_finRange W))
      exact (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1 hm
    have hmap1 : l₁.map (Function.update lane jStar c) = l₁.map lane := by
      apply List.map_congr_left
      intro j hj
      exact Function.update_of_ne (fun heq : j = jStar ↦ hjStar_not_l₁ (heq ▸ hj)) c lane
    have hmap2 : l₂.map (Function.update lane jStar c) = l₂.map lane := by
      apply List.map_congr_left
      intro j hj
      exact Function.update_of_ne (fun heq : j = jStar ↦ hjStar_not_l₂ (heq ▸ hj)) c lane
    have hf1 : (l₁.map lane).filter (fun x ↦ decide (x ≠ 0)) = l₁.map lane := by
      rw [List.filter_eq_self]
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      simp [hl₁ j hj]
    have hf2 : (l₂.map lane).filter (fun x ↦ decide (x ≠ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      simp [hl₂ j hj]
    rw [hrev]
    simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      Function.update_self, hmap1, hmap2, hf1, hf2, hspec.1]
    simp [hc]

private lemma map_finRange_eq_cons {C N : ℕ} (u : Fin N → Fin (C + 1)) (hN : 0 < N) :
    ∃ tl, (List.finRange N).map u = u ⟨0, hN⟩ :: tl ∧
      (List.finRange N).map (shiftUpstream u) = tl ++ [0] := by
  refine ⟨((List.finRange N).map u).tail, ?_, ?_⟩
  · have hlen_pos : 0 < ((List.finRange N).map u).length := by simp [hN]
    have hhd : ((List.finRange N).map u)[0]'hlen_pos = u ⟨0, hN⟩ := by simp
    cases hL : (List.finRange N).map u with
    | nil => simp [hL] at hlen_pos
    | cons hd tl =>
      simp only [hL, List.getElem_cons_zero] at hhd
      rw [hhd]
      rfl
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_append, List.length_tail,
        List.length_singleton]
      omega
    · intro k hk1 hk2
      have hkN : k < N := by simpa using hk1
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, shiftUpstream_apply]
      split_ifs with hk_last
      · have hk_lt_tail : k < ((List.finRange N).map u).tail.length := by
          simp
          omega
        rw [List.getElem_append_left hk_lt_tail, List.getElem_tail]
        simp
      · have hk_eq : k = N - 1 := by omega
        have hk_tail_len : ((List.finRange N).map u).tail.length = N - 1 := by simp
        rw [List.getElem_append_right (by omega)]
        simp [hk_eq]

/-- Left-shifting a left-aligned upstream sequence pops the head of `upstreamList`. -/
theorem upstreamList_shiftUpstream {C N : ℕ} {u : Fin N → Fin (C + 1)}
    (hu : IsLeftAligned u) :
    upstreamList (shiftUpstream u) = (upstreamList u).tail := by
  by_cases hN : 0 < N
  · rcases map_finRange_eq_cons u hN with ⟨tl, hmap, hshift⟩
    rw [upstreamList_def, upstreamList_def, hmap, hshift]
    by_cases h0 : u ⟨0, hN⟩ = 0
    · have hall : ∀ n : Fin N, u n = 0 := by
        intro n
        by_contra hne
        exact absurd h0 (hu ⟨0, hN⟩ n (Fin.le_def.mpr (Nat.zero_le _)) hne)
      have hf_tl : tl.filter (fun c ↦ decide (c ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ (List.finRange N).map u := hmap ▸ List.mem_cons_of_mem _ hx
        rcases List.mem_map.mp hx' with ⟨n, _, rfl⟩
        simp [hall n]
      rw [List.filter_append, List.filter_cons, List.filter_cons, hf_tl]
      simp [h0]
    · simp [h0]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [upstreamList]

/-- Under left alignment, the head of `upstreamList u` equals `headUpstream u`. -/
theorem headD_upstreamList_of_isLeftAligned {C N : ℕ} {u : Fin N → Fin (C + 1)}
    (hu : IsLeftAligned u) : (upstreamList u).headD 0 = headUpstream u := by
  by_cases hN : 0 < N
  · rcases map_finRange_eq_cons u hN with ⟨tl, hmap, _⟩
    rw [upstreamList_def, hmap, headUpstream_pos u hN]
    by_cases h0 : u ⟨0, hN⟩ = 0
    · have hall : ∀ n : Fin N, u n = 0 := by
        intro n
        by_contra hne2
        exact absurd h0 (hu ⟨0, hN⟩ n (Fin.le_def.mpr (Nat.zero_le _)) hne2)
      have hf_tl : tl.filter (fun c ↦ decide (c ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ (List.finRange N).map u := hmap ▸ List.mem_cons_of_mem _ hx
        rcases List.mem_map.mp hx' with ⟨n, _, rfl⟩
        simp [hall n]
      rw [List.filter_cons, hf_tl]
      simp [h0]
    · simp [h0]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [upstreamList]

/-- Multiset of all cars currently residing in the upstream sequence and all buffer lanes. -/
def carMultiset {C L W N : ℕ} (s : PaintShopState C L W N) : Multiset (Fin (C + 1)) :=
  Multiset.ofList (upstreamList s.upstream) +
    ∑ i : Fin L, Multiset.ofList (fifoList (s.buffer i))

lemma carMultiset_def {C L W N : ℕ} (s : PaintShopState C L W N) :
    carMultiset s =
      Multiset.ofList (upstreamList s.upstream) +
        ∑ i : Fin L, Multiset.ofList (fifoList (s.buffer i)) := rfl

/-- Total number of cars remaining in the upstream sequence and buffer. -/
def remainingCars {C L W N : ℕ} (s : PaintShopState C L W N) : ℕ :=
  (upstreamList s.upstream).length + ∑ i : Fin L, (fifoList (s.buffer i)).length

lemma remainingCars_def {C L W N : ℕ} (s : PaintShopState C L W N) :
    remainingCars s =
      (upstreamList s.upstream).length + ∑ i : Fin L, (fifoList (s.buffer i)).length := rfl

@[simp]
lemma card_carMultiset {C L W N : ℕ} (s : PaintShopState C L W N) :
    (carMultiset s).card = remainingCars s := by
  simp [carMultiset_def, remainingCars_def]

/-- Valid store preserves `carMultiset`. -/
theorem carMultiset_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    carMultiset (step s (.store i)) = carMultiset s := by
  have hu : upstreamList s.upstream =
      headUpstream s.upstream :: upstreamList (shiftUpstream s.upstream) := by
    rw [upstreamList_shiftUpstream hs.2, ← headD_upstreamList_of_isLeftAligned hs.2]
    have hne : upstreamList s.upstream ≠ [] := by
      rw [ne_eq, upstreamList_eq_nil_iff_headUpstream hs.2]
      exact hi.2.2
    cases hL : upstreamList s.upstream with
    | nil => exact absurd hL hne
    | cons hd tl => simp
  have hbuf :
      ∑ k : Fin L, Multiset.ofList (fifoList (Function.update s.buffer i
          (pushLane (s.buffer i) (headUpstream s.upstream)) k)) =
        (∑ k : Fin L, Multiset.ofList (fifoList (s.buffer k))) + {headUpstream s.upstream} := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k : Fin L ↦ Multiset.ofList (fifoList (Function.update s.buffer i
          (pushLane (s.buffer i) (headUpstream s.upstream)) k)))
      (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k : Fin L ↦ Multiset.ofList (fifoList (s.buffer k)))
      (Finset.mem_univ i)
    rw [← h1, ← h2]
    have hsum :
        ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (Function.update s.buffer i
            (pushLane (s.buffer i) (headUpstream s.upstream)) k)) =
          ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Function.update_of_ne hki]
    rw [hsum, Function.update_self, fifoList_pushLane (hs.1 i) hi.1 hi.2.1 hi.2.2]
    change (↑(fifoList (s.buffer i) ++ [headUpstream s.upstream]) : Multiset _) +
        ∑ x ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer x)) =
      Multiset.ofList (fifoList (s.buffer i)) +
        ∑ x ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer x)) +
        {headUpstream s.upstream}
    rw [← Multiset.coe_add]
    change Multiset.ofList (fifoList (s.buffer i)) + {headUpstream s.upstream} +
        ∑ x ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer x)) =
      Multiset.ofList (fifoList (s.buffer i)) +
        ∑ x ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer x)) +
        {headUpstream s.upstream}
    abel
  rw [step_store_valid hi, carMultiset_def, carMultiset_def, hbuf]
  dsimp only
  conv_rhs => rw [hu]
  change Multiset.ofList (upstreamList (shiftUpstream s.upstream)) +
      ((∑ k : Fin L, Multiset.ofList (fifoList (s.buffer k))) + {headUpstream s.upstream}) =
    headUpstream s.upstream ::ₘ Multiset.ofList (upstreamList (shiftUpstream s.upstream)) +
      ∑ k : Fin L, Multiset.ofList (fifoList (s.buffer k))
  rw [← Multiset.singleton_add]
  abel

/-- Valid retrieve removes `laneHead (s.buffer i)` from `carMultiset`. -/
theorem carMultiset_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) :
    carMultiset (step s (.retrieve i)) + {laneHead (s.buffer i)} = carMultiset s := by
  have hfifo :
      fifoList (s.buffer i) =
        laneHead (s.buffer i) :: fifoList (shiftLaneRight (s.buffer i)) := by
    rw [fifoList_shiftLaneRight (hs.1 i), ← headD_fifoList_of_isRightAligned (hs.1 i)]
    have hne : fifoList (s.buffer i) ≠ [] := by
      rw [ne_eq, fifoList_eq_nil_iff_laneHead (hs.1 i)]
      exact hi
    cases hL : fifoList (s.buffer i) with
    | nil => exact absurd hL hne
    | cons hd tl => simp
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k : Fin L ↦ Multiset.ofList (fifoList (Function.update s.buffer i
        (shiftLaneRight (s.buffer i)) k)))
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k : Fin L ↦ Multiset.ofList (fifoList (s.buffer k)))
    (Finset.mem_univ i)
  have hsum :
      ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (Function.update s.buffer i
          (shiftLaneRight (s.buffer i)) k)) =
        ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [Function.update_of_ne hki]
  rw [step_retrieve_valid hi, carMultiset_def, carMultiset_def]
  dsimp only
  rw [← h1, ← h2, hsum, Function.update_self]
  conv_rhs => rw [hfifo]
  change Multiset.ofList (upstreamList s.upstream) +
      (Multiset.ofList (fifoList (shiftLaneRight (s.buffer i))) +
        ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer k))) +
      {laneHead (s.buffer i)} =
    Multiset.ofList (upstreamList s.upstream) +
      ((laneHead (s.buffer i) ::ₘ Multiset.ofList (fifoList (shiftLaneRight (s.buffer i)))) +
        ∑ k ∈ Finset.univ.erase i, Multiset.ofList (fifoList (s.buffer k)))
  rw [← Multiset.singleton_add]
  abel

/-- Valid store preserves `remainingCars`. -/
theorem remainingCars_step_store {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidStore s i) :
    remainingCars (step s (.store i)) = remainingCars s := by
  rw [← card_carMultiset, carMultiset_step_store hs hi, card_carMultiset]

/-- Valid retrieve decrements `remainingCars` by `1`. -/
theorem remainingCars_step_retrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) :
    remainingCars (step s (.retrieve i)) + 1 = remainingCars s := by
  rw [← card_carMultiset, ← card_carMultiset, ← carMultiset_step_retrieve hs hi]
  simp

/-- In an initial state `initState C L W N c`, all `N` cars are in the upstream sequence. -/
@[simp]
theorem remainingCars_initState (C L W N : ℕ) (c : Fin N → Fin C) :
    remainingCars (initState C L W N c) = N := by
  rw [remainingCars_def, upstreamList_def]
  have hup : ((List.finRange N).map (initState C L W N c).upstream).filter
        (fun x ↦ decide (x ≠ 0)) =
      (List.finRange N).map (initState C L W N c).upstream := by
    rw [List.filter_eq_self]
    intro x hx
    rcases List.mem_map.mp hx with ⟨n, _, rfl⟩
    simp [Fin.succ_ne_zero]
  have hbuf : ∀ i : Fin L, fifoList ((initState C L W N c).buffer i) = [] := fun i ↦ by
    rw [fifoList_eq_nil_iff]
    intro j
    rfl
  rw [hup]
  simp [hbuf]

/-- `remainingCars s = 0` holds iff the upstream list and all buffer lanes are empty. -/
theorem remainingCars_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    remainingCars s = 0 ↔ upstreamList s.upstream = [] ∧ ∀ i : Fin L, fifoList (s.buffer i) = [] :=
  by
  rw [remainingCars_def, Nat.add_eq_zero_iff, List.length_eq_zero_iff,
    Finset.sum_eq_zero_iff]
  simp [List.length_eq_zero_iff]

/-- A single `step` never increases `remainingCars`. -/
theorem remainingCars_step_le {C L W N : ℕ} {s : PaintShopState C L W N} (hs : IsWellFormed s)
    (a : Action L) : remainingCars (step s a) ≤ remainingCars s := by
  cases a with
  | store i =>
    by_cases hv : isValidStore s i
    · rw [remainingCars_step_store hs hv]
    · have hna : ¬ isValidAction s (.store i) := hv
      rw [step_of_not_isValidAction hna]
  | retrieve i =>
    by_cases hv : isValidRetrieve s i
    · have h := remainingCars_step_retrieve hs hv
      omega
    · have hna : ¬ isValidAction s (.retrieve i) := hv
      rw [step_of_not_isValidAction hna]

/-- A `filledState b c` is well-formed iff every lane of `b` is right-aligned. -/
theorem isWellFormed_filledState {C L W N : ℕ} (b : Fin L → Fin W → Fin (C + 1))
    (c : Fin N → Fin C) (hb : ∀ i : Fin L, IsRightAligned (b i)) :
    IsWellFormed (filledState b c) := by
  refine ⟨hb, fun n₁ n₂ _ _ ↦ ?_⟩
  simp [Fin.succ_ne_zero]

/-! ### Integer linear program assignment carrier -/

/-- Variable assignment for the paint shop integer linear program with `C` colors, `L` lanes of
width `W`, and `N` upstream cars (`2 * N` decision steps and `2 * N + 1` states). -/
@[ext]
structure PaintShopILP (C L W N : ℕ) where
  /-- Storage decisions `x_{t,i} ∈ {0, 1}` for step `t` and lane `i`. -/
  x : Fin (2 * N) → Fin L → ℤ
  /-- Retrieval decisions `y_{t,i} ∈ {0, 1}` for step `t` and lane `i`. -/
  y : Fin (2 * N) → Fin L → ℤ
  /-- Buffer colors `B_{t,i,j} ∈ {0, ..., C}` at state index `t`, lane `i`, and slot `j`. -/
  B : Fin (2 * N + 1) → Fin L → Fin W → ℤ
  /-- Upstream colors `e_{t,n} ∈ {0, ..., C}` at state index `t` and position `n`. -/
  e : Fin (2 * N + 1) → Fin N → ℤ
  /-- Current painting color `p_t ∈ {0, ..., C}` at state index `t` (`0` before retrieval). -/
  p : Fin (2 * N + 1) → ℤ
  /-- Color-change indicators `z_t ∈ {0, 1}` for step `t`. -/
  z : Fin (2 * N) → ℤ
  deriving DecidableEq

/-- Total color-change objective `∑ t, sol.z t` of an ILP assignment. -/
def ilpColorChanges {C L W N : ℕ} (sol : PaintShopILP C L W N) : ℤ :=
  ∑ t : Fin (2 * N), sol.z t

lemma ilpColorChanges_def {C L W N : ℕ} (sol : PaintShopILP C L W N) :
    ilpColorChanges sol = ∑ t : Fin (2 * N), sol.z t := rfl

end Papers.arxiv_2504_02644
