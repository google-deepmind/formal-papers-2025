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

public import Papers.arxiv_2504_02644.Optimality

import Mathlib.Tactic.FinCases

/-!
# Paint Shop Action Masks: Operators, Non-Blocking, Optimality, and Illustrations

Formalization of the action-masking framework from Section 4.6 (`section:Action-masking`) and
Figure 2a--d (`fig:Action_mask_illustration`) of Stappert, Lutz, Brammer, and Neumann
(`arXiv:2504.02644v2`), together with literal counterexamples documenting boundary omissions in the
printed mask formulas.

## Main declarations

- **Mask operators**: `maskAnd`, `maskSeq`, with `_def`, `_apply`, algebraic properties
  (`maskAnd_comm`, `maskAnd_assoc`, `maskAnd_idem`, `maskSeq_assoc`), and characterization lemmas
  (in `namespace Papers.arxiv_2504_02644`).
- **Greedy storage and individual masks**: `IsGreedyStore`, `mINV`, `mGR`, `mFT`, `mGS`, and
  `isValidStore_of_isGreedyStore`.
- **Evaluated mask combinations**: `mInvGr`, `mInvGrFt`, `mAll`.
- **Validity, non-blocking, and optimality preservation**:
  `exists_valid_action_of_remainingCars_pos`, `mINV_nonblocking`, `mInvGr_nonblocking`,
  `mInvGrFt_nonblocking`, `mAll_nonblocking`, `mInvGr_finiteHorizonOptimal`,
  `mInvGr_episodeOptimal`, `mInvGrFt_episodeOptimal`, `mAll_episodeOptimal`.
- **Figure 2a--d state verifications**: `fig2aState`, `fig2bState`, `fig2cState`, `fig2dState`,
  `fig2dGreedyOnlyState`.
- **Literal Equations (32)--(34) counterexamples**: `mGRLiteral`, `mFTLiteral`, `mGSLiteral`,
  `mAllLiteral`, `mGRLiteral_initState_deadlock`, `mFTLiteral_fig2c_mismatch`,
  `mFTLiteral_reachable_deadlock`, `mGSLiteral_reachable_deadlock`,
  `mAllLiteral_reachable_deadlock`.

## Source correspondence

Corresponds to `ps_ejor_arxiv_2.tex` (`arXiv:2504.02644v2`):
- Section 4.6 (`section:Action-masking`): Equation (29) (`mINV`), Equation (32) (`mGR`),
  Equation (33) (`mFT`), Equation (34) (`mGS`), Equation (35) (`maskAnd`), Equation (36)
  (`maskSeq`), and the evaluated mask combinations (lines 902--908);
- Figure 2a--d (`fig:Action_mask_illustration`): `fig2aState` (`mINV`), `fig2bState` (`mInvGr`),
  `fig2cState` (`mInvGrFt`), and `fig2dState` (`mGS` and `maskAnd mINV mGS`). On the literal
  state `fig2dState` (`currentColor = 1`), lane 2 is empty and matches `headUpstream = 1`, so
  `IsFastTrack fig2dState (.store 2)` holds and `mAll` prioritizes `.store 2`
  (`mAll_fig2dState_eq_one_iff`); setting `currentColor := 3` (`fig2dGreedyOnlyState`) disables
  fast-track so `mAll` selects `.store 0` and `.store 1`.

## Formalization Notes

- Equation (32) (`mGR`, lines 843--849) omits the nonzero guard `B_{t,a,W} ≠ 0` (`isValidRetrieve`):
  on `initState 3 2 3 1 ![0]`, `p_0 = 0 = B_{0,i,W}`, so `maskAnd mINV mGRLiteral` forbids every
  action (`mGRLiteral_initState_deadlock`).
- Equation (33) (`mFT`, lines 860--866) checks `B_{t,a-L,1} = 0` (`laneBack = 0`) rather than
  full-lane emptiness and omits `e_{t,1} ≠ 0` (`headUpstream ≠ 0`): on `fig2cState` it admits
  `.store 0` into a non-empty lane (`mFTLiteral_fig2c_mismatch`), and after `[.store 0]`
  from `initState 3 2 3 1 ![0]` (`p_1 = 0 = e_{1,1}`), `maskAnd mINV mFTLiteral` deadlocks
  (`mFTLiteral_reachable_deadlock`).
- Equation (34) (`mGS`, lines 872--878) omits `e_{t,1} ≠ 0` (`headUpstream ≠ 0`): after
  `[.store 0, .retrieve 0, .store 0, .store 1]` from `initState 3 2 3 3 ![0, 1, 2]` (`e_{4,1} = 0`),
  `maskAnd mINV mGSLiteral` and `mAllLiteral` both deadlock
  (`mGSLiteral_reachable_deadlock`, `mAllLiteral_reachable_deadlock`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02644

/-! ### Mask combination operators -/

/-- Conjunction of two action masks, admitting an action iff both masks return `1`. -/
def maskAnd {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if m₁ s a = 1 ∧ m₂ s a = 1 then 1 else 0

lemma maskAnd_def {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2) :
    maskAnd m₁ m₂ = fun s a ↦ if m₁ s a = 1 ∧ m₂ s a = 1 then 1 else 0 := rfl

@[grind =]
lemma maskAnd_apply {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) :
    maskAnd m₁ m₂ s a = if m₁ s a = 1 ∧ m₂ s a = 1 then 1 else 0 := rfl

private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma fin2_ne_one_of_eq_zero {x : Fin 2} (hx : x = 0) : x ≠ 1 := by
  intro h1
  have h01 : (0 : Fin 2) = 1 := hx.symm.trans h1
  exact absurd h01 (by decide)

@[simp]
lemma maskAnd_eq_one_iff {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) :
    maskAnd m₁ m₂ s a = 1 ↔ m₁ s a = 1 ∧ m₂ s a = 1 := by
  rw [maskAnd_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp]
lemma maskAnd_eq_zero_iff {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) :
    maskAnd m₁ m₂ s a = 0 ↔ m₁ s a = 0 ∨ m₂ s a = 0 := by
  rw [maskAnd_apply]
  split_ifs with h
  · constructor
    · intro h0
      exact absurd h0 (by decide)
    · rintro (h1 | h2)
      · exact absurd h.1 (fin2_ne_one_of_eq_zero h1)
      · exact absurd h.2 (fin2_ne_one_of_eq_zero h2)
  · constructor
    · intro _
      by_cases h1 : m₁ s a = 1
      · right
        exact fin2_eq_zero_of_ne_one fun h2 ↦ h ⟨h1, h2⟩
      · left
        exact fin2_eq_zero_of_ne_one h1
    · intro _
      rfl

/-- Conjunctive action-mask composition is commutative. -/
theorem maskAnd_comm {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2) :
    maskAnd m₁ m₂ = maskAnd m₂ m₁ := by
  funext s a
  simp only [maskAnd_apply, and_comm]

/-- Conjunctive action-mask composition is associative. -/
theorem maskAnd_assoc {C L W N : ℕ}
    (m₁ m₂ m₃ : PaintShopState C L W N → Action L → Fin 2) :
    maskAnd (maskAnd m₁ m₂) m₃ = maskAnd m₁ (maskAnd m₂ m₃) := by
  funext s a
  by_cases h1 : m₁ s a = 1 <;> by_cases h2 : m₂ s a = 1 <;> by_cases h3 : m₃ s a = 1 <;>
    simp [maskAnd_apply, h1, h2, h3]

/-- Conjunctive action-mask composition is idempotent. -/
theorem maskAnd_idem {C L W N : ℕ} (m : PaintShopState C L W N → Action L → Fin 2) :
    maskAnd m m = m := by
  funext s a
  by_cases h : m s a = 1
  · simp [maskAnd_apply, h]
  · have h0 : m s a = 0 := fin2_eq_zero_of_ne_one h
    simp [maskAnd_apply, h0]

/-- Sequential prioritized mask composition: applies `m₁` whenever `m₁` forbids at least one
action in `s`, and falls back to `m₂` otherwise. -/
def maskSeq {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ a' : Action L, m₁ s a' = 0 then m₁ s a else m₂ s a

lemma maskSeq_def {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2) :
    maskSeq m₁ m₂ = fun s a ↦ if ∃ a' : Action L, m₁ s a' = 0 then m₁ s a else m₂ s a := rfl

@[simp, grind =]
lemma maskSeq_apply {C L W N : ℕ} (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) :
    maskSeq m₁ m₂ s a = if ∃ a' : Action L, m₁ s a' = 0 then m₁ s a else m₂ s a := rfl

/-- When `m₁` rejects at least one action at `s`, `maskSeq m₁ m₂` agrees with `m₁`. -/
lemma maskSeq_eq_left_of_exists_zero {C L W N : ℕ}
    (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2) {s : PaintShopState C L W N}
    (h : ∃ a' : Action L, m₁ s a' = 0) (a : Action L) :
    maskSeq m₁ m₂ s a = m₁ s a := by
  simp only [maskSeq_apply, h, ↓reduceIte]

/-- When `m₁` permits every action at `s`, `maskSeq m₁ m₂` falls back to `m₂`. -/
lemma maskSeq_eq_right_of_forall_one {C L W N : ℕ}
    (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2) {s : PaintShopState C L W N}
    (h : ∀ a' : Action L, m₁ s a' = 1) (a : Action L) :
    maskSeq m₁ m₂ s a = m₂ s a := by
  have hno : ¬ ∃ a' : Action L, m₁ s a' = 0 := by
    rintro ⟨a', ha'⟩
    exact fin2_ne_one_of_eq_zero ha' (h a')
  simp only [maskSeq_apply, hno, ↓reduceIte]

/-- Characterization of when `maskSeq m₁ m₂ s a = 1`. -/
lemma maskSeq_eq_one_iff {C L W N : ℕ}
    (m₁ m₂ : PaintShopState C L W N → Action L → Fin 2)
    (s : PaintShopState C L W N) (a : Action L) :
    maskSeq m₁ m₂ s a = 1 ↔
      ((∃ a' : Action L, m₁ s a' = 0) ∧ m₁ s a = 1) ∨
        ((∀ a' : Action L, m₁ s a' = 1) ∧ m₂ s a = 1) := by
  by_cases hex : ∃ a' : Action L, m₁ s a' = 0
  · simp only [maskSeq_eq_left_of_exists_zero m₁ m₂ hex, hex, true_and]
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨hall, _⟩)
      · exact h1
      · rcases hex with ⟨a', ha'⟩
        exact absurd (ha'.symm.trans (hall a')) (by decide)
  · have hall : ∀ a' : Action L, m₁ s a' = 1 :=
      fun a' ↦ fin2_eq_one_of_ne_zero fun h0 ↦ hex ⟨a', h0⟩
    rw [maskSeq_eq_right_of_forall_one m₁ m₂ hall]
    constructor
    · intro hm2
      exact Or.inr ⟨hall, hm2⟩
    · rintro (⟨h0, _⟩ | ⟨_, hm2⟩)
      · exact absurd h0 hex
      · exact hm2

/-- Sequential prioritized action-mask composition is associative. -/
theorem maskSeq_assoc {C L W N : ℕ}
    (m₁ m₂ m₃ : PaintShopState C L W N → Action L → Fin 2) :
    maskSeq (maskSeq m₁ m₂) m₃ = maskSeq m₁ (maskSeq m₂ m₃) := by
  funext s a
  by_cases h1 : ∃ a' : Action L, m₁ s a' = 0
  · rcases h1 with ⟨a', ha'⟩
    have h12 : ∃ b : Action L, maskSeq m₁ m₂ s b = 0 :=
      ⟨a', by rw [maskSeq_eq_left_of_exists_zero m₁ m₂ ⟨a', ha'⟩, ha']⟩
    rw [maskSeq_eq_left_of_exists_zero _ m₃ h12,
      maskSeq_eq_left_of_exists_zero m₁ m₂ ⟨a', ha'⟩,
      maskSeq_eq_left_of_exists_zero m₁ (maskSeq m₂ m₃) ⟨a', ha'⟩]
  · have hall1 : ∀ b : Action L, m₁ s b = 1 :=
      fun b ↦ fin2_eq_one_of_ne_zero fun h0 ↦ h1 ⟨b, h0⟩
    have hcongr : ∀ b : Action L, maskSeq m₁ m₂ s b = m₂ s b :=
      fun b ↦ maskSeq_eq_right_of_forall_one m₁ m₂ hall1 b
    rw [maskSeq_eq_right_of_forall_one m₁ (maskSeq m₂ m₃) hall1]
    by_cases h2 : ∃ b : Action L, m₂ s b = 0
    · have h12 : ∃ b : Action L, maskSeq m₁ m₂ s b = 0 := by
        rcases h2 with ⟨b, hb⟩
        exact ⟨b, by rw [hcongr b, hb]⟩
      rw [maskSeq_eq_left_of_exists_zero _ m₃ h12, hcongr a,
        maskSeq_eq_left_of_exists_zero m₂ m₃ h2]
    · have hall2 : ∀ b : Action L, m₂ s b = 1 :=
        fun b ↦ fin2_eq_one_of_ne_zero fun h0 ↦ h2 ⟨b, h0⟩
      have hall12 : ∀ b : Action L, maskSeq m₁ m₂ s b = 1 := fun b ↦ by
        rw [hcongr b]
        exact hall2 b
      rw [maskSeq_eq_right_of_forall_one _ m₃ hall12,
        maskSeq_eq_right_of_forall_one m₂ m₃ hall2]

/-! ### Greedy storage predicate and individual action masks -/

/-- A greedy store action stores a non-empty incoming car into a lane `i` of positive width whose
leftmost occupied slot matches `headUpstream s.upstream`. -/
def IsGreedyStore {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Prop :=
  ∃ i : Fin L, a = .store i ∧ 0 < W ∧ headUpstream s.upstream ≠ 0 ∧
    ∃ j : Fin W, 0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
      headUpstream s.upstream = s.buffer i j

lemma isGreedyStore_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsGreedyStore s a =
      (∃ i : Fin L, a = .store i ∧ 0 < W ∧ headUpstream s.upstream ≠ 0 ∧
        ∃ j : Fin W, 0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
          headUpstream s.upstream = s.buffer i j) := rfl

lemma isGreedyStore_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    IsGreedyStore s a ↔
      ∃ i : Fin L, a = .store i ∧ 0 < W ∧ headUpstream s.upstream ≠ 0 ∧
        ∃ j : Fin W, 0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
          headUpstream s.upstream = s.buffer i j := Iff.rfl

@[simp, grind =]
lemma isGreedyStore_store {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    IsGreedyStore s (.store i) ↔
      0 < W ∧ headUpstream s.upstream ≠ 0 ∧
        ∃ j : Fin W, 0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
          headUpstream s.upstream = s.buffer i j := by
  rw [isGreedyStore_iff]
  constructor
  · rintro ⟨k, hk, hW, hne, j, hj, h0, heq⟩
    cases hk
    exact ⟨hW, hne, j, hj, h0, heq⟩
  · rintro ⟨hW, hne, j, hj, h0, heq⟩
    exact ⟨i, rfl, hW, hne, j, hj, h0, heq⟩

@[simp]
lemma isGreedyStore_retrieve {C L W N : ℕ} (s : PaintShopState C L W N) (i : Fin L) :
    ¬ IsGreedyStore s (.retrieve i) := by
  rw [isGreedyStore_iff]
  rintro ⟨k, hk, _⟩
  cases hk

/-- Decidability of `IsGreedyStore s`. -/
instance instDecidablePredIsGreedyStore {C L W N : ℕ} (s : PaintShopState C L W N) :
    DecidablePred (IsGreedyStore s)
  | .store i =>
    decidable_of_iff
      (0 < W ∧ headUpstream s.upstream ≠ 0 ∧
        ∃ j : Fin W, 0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
          headUpstream s.upstream = s.buffer i j)
      (isGreedyStore_store s i).symm
  | .retrieve i => decidable_of_iff False ⟨False.elim, isGreedyStore_retrieve s i⟩

/-- From a well-formed state, every greedy store action is a valid store action. -/
theorem isValidStore_of_isGreedyStore {C L W N : ℕ} {s : PaintShopState C L W N} {i : Fin L}
    (hs : IsWellFormed s) (hgs : IsGreedyStore s (.store i)) : isValidStore s i := by
  rw [isGreedyStore_store] at hgs
  rcases hgs with ⟨hW, hne, j, _, h0, _⟩
  rw [isValidStore_def]
  refine ⟨hW, ?_, hne⟩
  rw [isWellFormed_def] at hs
  exact (laneBack_eq_zero_iff_of_isRightAligned (hs.1 i) hW).mpr ⟨⟨j.val - 1, by omega⟩, h0⟩

private lemma isValidAction_of_isGreedyRetrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    {a : Action L} (hgr : IsGreedyRetrieve s a) : isValidAction s a := by
  rw [isGreedyRetrieve_iff] at hgr
  rcases hgr with ⟨i, rfl, hval, _⟩
  exact hval

private lemma isValidAction_of_isFastTrack {C L W N : ℕ} {s : PaintShopState C L W N}
    {a : Action L} (hft : IsFastTrack s a) : isValidAction s a := by
  rw [isFastTrack_iff] at hft
  rcases hft with ⟨i, rfl, hW, hempty, hne, _⟩
  rw [isValidAction_store, isValidStore_def, laneBack_pos _ hW]
  exact ⟨hW, hempty ⟨0, hW⟩, hne⟩

private lemma isValidAction_of_isGreedyStore {C L W N : ℕ} {s : PaintShopState C L W N}
    {a : Action L} (hs : IsWellFormed s) (hgs : IsGreedyStore s a) : isValidAction s a := by
  cases a with
  | store i => exact isValidStore_of_isGreedyStore hs hgs
  | retrieve i => exact absurd hgs (isGreedyStore_retrieve s i)

/-- Invalid-action mask returning `1` iff `isValidAction s a` holds. -/
def mINV {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if isValidAction s a then 1 else 0

lemma mINV_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mINV s a = if isValidAction s a then 1 else 0 := rfl

@[simp]
lemma mINV_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mINV s a = 1 ↔ isValidAction s a := by
  rw [mINV_def]
  split_ifs with h <;> simp [h]

@[simp]
lemma mINV_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mINV s a = 0 ↔ ¬ isValidAction s a := by
  rw [mINV_def]
  split_ifs with h <;> simp [h]

/-- Greedy-retrieval action mask: enforces `IsGreedyRetrieve` when available, and allows all
actions otherwise. -/
def mGR {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ b : Action L, IsGreedyRetrieve s b then
    if IsGreedyRetrieve s a then 1 else 0
  else 1

lemma mGR_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGR s a =
      if ∃ b : Action L, IsGreedyRetrieve s b then
        if IsGreedyRetrieve s a then 1 else 0
      else 1 := rfl

@[simp]
lemma mGR_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGR s a = 1 ↔ ((∃ b : Action L, IsGreedyRetrieve s b) → IsGreedyRetrieve s a) := by
  rw [mGR_def]
  by_cases hex : ∃ b : Action L, IsGreedyRetrieve s b
  · by_cases ha : IsGreedyRetrieve s a <;> simp [hex, ha]
  · simp [hex]

/-- Every greedy retrieve action is permitted by `mGR`. -/
lemma mGR_eq_one_of_isGreedyRetrieve {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : IsGreedyRetrieve s a) : mGR s a = 1 :=
  (mGR_eq_one_iff s a).mpr fun _ ↦ h

private lemma exists_mGR_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    (∃ a' : Action L, mGR s a' = 0) ↔ ∃ b : Action L, IsGreedyRetrieve s b := by
  constructor
  · rintro ⟨a', ha'⟩
    by_contra hno
    have h1 : mGR s a' = 1 := (mGR_eq_one_iff s a').mpr fun h ↦ absurd h hno
    exact fin2_ne_one_of_eq_zero ha' h1
  · rintro ⟨b, hb⟩
    have hex : ∃ c : Action L, IsGreedyRetrieve s c := ⟨b, hb⟩
    rw [isGreedyRetrieve_iff] at hb
    rcases hb with ⟨i, _, _⟩
    refine ⟨.store i, ?_⟩
    rw [mGR_def]
    simp only [hex, ↓reduceIte, isGreedyRetrieve_store]

/-- Fast-track action mask: enforces `IsFastTrack` when available, and allows all actions
otherwise. -/
def mFT {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ b : Action L, IsFastTrack s b then
    if IsFastTrack s a then 1 else 0
  else 1

lemma mFT_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mFT s a =
      if ∃ b : Action L, IsFastTrack s b then
        if IsFastTrack s a then 1 else 0
      else 1 := rfl

@[simp]
lemma mFT_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mFT s a = 1 ↔ ((∃ b : Action L, IsFastTrack s b) → IsFastTrack s a) := by
  rw [mFT_def]
  by_cases hex : ∃ b : Action L, IsFastTrack s b
  · by_cases ha : IsFastTrack s a <;> simp [hex, ha]
  · simp [hex]

/-- Every fast-track action is permitted by `mFT`. -/
lemma mFT_eq_one_of_isFastTrack {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : IsFastTrack s a) : mFT s a = 1 :=
  (mFT_eq_one_iff s a).mpr fun _ ↦ h

private lemma exists_mFT_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    (∃ a' : Action L, mFT s a' = 0) ↔ ∃ b : Action L, IsFastTrack s b := by
  constructor
  · rintro ⟨a', ha'⟩
    by_contra hno
    have h1 : mFT s a' = 1 := (mFT_eq_one_iff s a').mpr fun h ↦ absurd h hno
    exact fin2_ne_one_of_eq_zero ha' h1
  · rintro ⟨b, hb⟩
    have hex : ∃ c : Action L, IsFastTrack s c := ⟨b, hb⟩
    rw [isFastTrack_iff] at hb
    rcases hb with ⟨i, _, _⟩
    refine ⟨.retrieve i, ?_⟩
    rw [mFT_def]
    simp only [hex, ↓reduceIte, isFastTrack_retrieve]

/-- Greedy-storage action mask: enforces `IsGreedyStore` when available, and allows all actions
otherwise. -/
def mGS {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ b : Action L, IsGreedyStore s b then
    if IsGreedyStore s a then 1 else 0
  else 1

lemma mGS_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGS s a =
      if ∃ b : Action L, IsGreedyStore s b then
        if IsGreedyStore s a then 1 else 0
      else 1 := rfl

@[simp]
lemma mGS_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGS s a = 1 ↔ ((∃ b : Action L, IsGreedyStore s b) → IsGreedyStore s a) := by
  rw [mGS_def]
  by_cases hex : ∃ b : Action L, IsGreedyStore s b
  · by_cases ha : IsGreedyStore s a <;> simp [hex, ha]
  · simp [hex]

/-- Every greedy store action is permitted by `mGS`. -/
lemma mGS_eq_one_of_isGreedyStore {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : IsGreedyStore s a) : mGS s a = 1 :=
  (mGS_eq_one_iff s a).mpr fun _ ↦ h

private lemma exists_mGS_eq_zero_iff {C L W N : ℕ} (s : PaintShopState C L W N) :
    (∃ a' : Action L, mGS s a' = 0) ↔ ∃ b : Action L, IsGreedyStore s b := by
  constructor
  · rintro ⟨a', ha'⟩
    by_contra hno
    have h1 : mGS s a' = 1 := (mGS_eq_one_iff s a').mpr fun h ↦ absurd h hno
    exact fin2_ne_one_of_eq_zero ha' h1
  · rintro ⟨b, hb⟩
    have hex : ∃ c : Action L, IsGreedyStore s c := ⟨b, hb⟩
    rw [isGreedyStore_iff] at hb
    rcases hb with ⟨i, _, _⟩
    refine ⟨.retrieve i, ?_⟩
    rw [mGS_def]
    simp only [hex, ↓reduceIte, isGreedyStore_retrieve]

/-! ### Evaluated combined action masks -/

/-- Combined invalid-action and greedy-retrieval mask. -/
def mInvGr {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  maskAnd mINV mGR s a

lemma mInvGr_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mInvGr s a = maskAnd mINV mGR s a := rfl

@[simp]
lemma mInvGr_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mInvGr s a = 1 ↔
      isValidAction s a ∧ ((∃ b : Action L, IsGreedyRetrieve s b) → IsGreedyRetrieve s a) := by
  rw [mInvGr_def, maskAnd_eq_one_iff, mINV_eq_one_iff, mGR_eq_one_iff]

/-- Combined invalid-action, greedy-retrieval, and fast-track mask. -/
def mInvGrFt {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  maskAnd mINV (maskSeq mGR mFT) s a

lemma mInvGrFt_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mInvGrFt s a = maskAnd mINV (maskSeq mGR mFT) s a := rfl

@[simp]
lemma mInvGrFt_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mInvGrFt s a = 1 ↔
      isValidAction s a ∧
        ((∃ b : Action L, IsGreedyRetrieve s b) → IsGreedyRetrieve s a) ∧
        ((¬ ∃ b : Action L, IsGreedyRetrieve s b) →
          (∃ b : Action L, IsFastTrack s b) → IsFastTrack s a) := by
  rw [mInvGrFt_def, maskAnd_eq_one_iff, mINV_eq_one_iff, maskSeq_eq_one_iff,
    exists_mGR_eq_zero_iff]
  constructor
  · rintro ⟨hv, ⟨hgr, ha⟩ | ⟨hall, hft⟩⟩
    · refine ⟨hv, fun _ ↦ (mGR_eq_one_iff s a).mp ha hgr, fun hno _ ↦ absurd hgr hno⟩
    · have hno : ¬ ∃ b : Action L, IsGreedyRetrieve s b := fun ⟨b, hb⟩ ↦ by
        rcases (exists_mGR_eq_zero_iff s).mpr ⟨b, hb⟩ with ⟨a', ha'⟩
        exact fin2_ne_one_of_eq_zero ha' (hall a')
      refine ⟨hv, fun hex ↦ absurd hex hno, fun _ ↦ (mFT_eq_one_iff s a).mp hft⟩
  · rintro ⟨hv, hgr, hft⟩
    refine ⟨hv, ?_⟩
    by_cases hex : ∃ b : Action L, IsGreedyRetrieve s b
    · exact Or.inl ⟨hex, (mGR_eq_one_iff s a).mpr hgr⟩
    · have hall : ∀ a' : Action L, mGR s a' = 1 :=
        fun a' ↦ (mGR_eq_one_iff s a').mpr fun h ↦ absurd h hex
      exact Or.inr ⟨hall, (mFT_eq_one_iff s a).mpr (hft hex)⟩

/-- Combined mask integrating invalid-action exclusion, greedy retrieval, fast-track, and greedy
storage in priority order. -/
def mAll {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  maskAnd mINV (maskSeq (maskSeq mGR mFT) mGS) s a

lemma mAll_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mAll s a = maskAnd mINV (maskSeq (maskSeq mGR mFT) mGS) s a := rfl

@[simp]
lemma mAll_eq_one_iff {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mAll s a = 1 ↔
      isValidAction s a ∧
        ((∃ b : Action L, IsGreedyRetrieve s b) → IsGreedyRetrieve s a) ∧
        ((¬ ∃ b : Action L, IsGreedyRetrieve s b) →
          (∃ b : Action L, IsFastTrack s b) → IsFastTrack s a) ∧
        ((¬ ∃ b : Action L, IsGreedyRetrieve s b) →
          (¬ ∃ b : Action L, IsFastTrack s b) →
          (∃ b : Action L, IsGreedyStore s b) → IsGreedyStore s a) := by
  rw [mAll_def, maskAnd_eq_one_iff, mINV_eq_one_iff, maskSeq_assoc, maskSeq_eq_one_iff,
    exists_mGR_eq_zero_iff]
  constructor
  · rintro ⟨hv, ⟨hgr, ha⟩ | ⟨hall1, hseq⟩⟩
    · refine ⟨hv, fun _ ↦ (mGR_eq_one_iff s a).mp ha hgr, fun hno _ ↦ absurd hgr hno,
        fun hno _ _ ↦ absurd hgr hno⟩
    · have hno1 : ¬ ∃ b : Action L, IsGreedyRetrieve s b := fun ⟨b, hb⟩ ↦ by
        rcases (exists_mGR_eq_zero_iff s).mpr ⟨b, hb⟩ with ⟨a', ha'⟩
        exact fin2_ne_one_of_eq_zero ha' (hall1 a')
      rw [maskSeq_eq_one_iff, exists_mFT_eq_zero_iff] at hseq
      rcases hseq with ⟨hft, hfta⟩ | ⟨hall2, hgsa⟩
      · refine ⟨hv, fun hex ↦ absurd hex hno1, fun _ _ ↦ (mFT_eq_one_iff s a).mp hfta hft,
          fun _ hno2 _ ↦ absurd hft hno2⟩
      · have hno2 : ¬ ∃ b : Action L, IsFastTrack s b := fun ⟨b, hb⟩ ↦ by
          rcases (exists_mFT_eq_zero_iff s).mpr ⟨b, hb⟩ with ⟨a', ha'⟩
          exact fin2_ne_one_of_eq_zero ha' (hall2 a')
        exact ⟨hv, fun hex ↦ absurd hex hno1, fun _ hex ↦ absurd hex hno2,
          fun _ _ ↦ (mGS_eq_one_iff s a).mp hgsa⟩
  · rintro ⟨hv, hgr, hft, hgs⟩
    refine ⟨hv, ?_⟩
    by_cases hex1 : ∃ b : Action L, IsGreedyRetrieve s b
    · exact Or.inl ⟨hex1, (mGR_eq_one_iff s a).mpr hgr⟩
    · have hall1 : ∀ a' : Action L, mGR s a' = 1 :=
        fun a' ↦ (mGR_eq_one_iff s a').mpr fun h ↦ absurd h hex1
      refine Or.inr ⟨hall1, ?_⟩
      rw [maskSeq_eq_one_iff, exists_mFT_eq_zero_iff]
      by_cases hex2 : ∃ b : Action L, IsFastTrack s b
      · exact Or.inl ⟨hex2, (mFT_eq_one_iff s a).mpr (hft hex1)⟩
      · have hall2 : ∀ a' : Action L, mFT s a' = 1 :=
          fun a' ↦ (mFT_eq_one_iff s a').mpr fun h ↦ absurd h hex2
        exact Or.inr ⟨hall2, (mGS_eq_one_iff s a).mpr (hgs hex1 hex2)⟩

/-! ### Validity inclusions, non-blocking, and optimality preservation -/

/-- Every action admitted by `mINV` is valid. -/
theorem isValidAction_of_mINV_eq_one {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : mINV s a = 1) : isValidAction s a :=
  (mINV_eq_one_iff s a).mp h

/-- Every action admitted by `mInvGr` is valid. -/
theorem isValidAction_of_mInvGr_eq_one {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : mInvGr s a = 1) : isValidAction s a :=
  ((mInvGr_eq_one_iff s a).mp h).1

/-- Every action admitted by `mInvGrFt` is valid. -/
theorem isValidAction_of_mInvGrFt_eq_one {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : mInvGrFt s a = 1) : isValidAction s a :=
  ((mInvGrFt_eq_one_iff s a).mp h).1

/-- Every action admitted by `mAll` is valid. -/
theorem isValidAction_of_mAll_eq_one {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : mAll s a = 1) : isValidAction s a :=
  ((mAll_eq_one_iff s a).mp h).1

/-- Every action admitted by `mAll` is also admitted by `mInvGrFt`. -/
theorem mInvGrFt_eq_one_of_mAll_eq_one {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (h : mAll s a = 1) : mInvGrFt s a = 1 := by
  rw [mAll_eq_one_iff] at h
  rw [mInvGrFt_eq_one_iff]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every well-formed state with positive lanes, positive width, and remaining cars admits at least
one valid action. -/
theorem exists_valid_action_of_remainingCars_pos {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hL : 0 < L) (hW : 0 < W) (hrem : 0 < remainingCars s) :
    ∃ a : Action L, isValidAction s a := by
  rw [isWellFormed_def] at hs
  by_cases hbuf : ∃ i : Fin L, fifoList (s.buffer i) ≠ []
  · rcases hbuf with ⟨i, hi⟩
    refine ⟨.retrieve i, ?_⟩
    rw [isValidAction_retrieve, isValidRetrieve_def, ne_eq,
      ← fifoList_eq_nil_iff_laneHead (hs.1 i)]
    exact hi
  · push Not at hbuf
    have hsum0 : ∑ i : Fin L, (fifoList (s.buffer i)).length = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hbuf i]
    rw [remainingCars_def, hsum0, add_zero] at hrem
    have hup_ne : upstreamList s.upstream ≠ [] := by
      intro hnil
      simp [hnil] at hrem
    have hhead : headUpstream s.upstream ≠ 0 := by
      rwa [ne_eq, ← upstreamList_eq_nil_iff_headUpstream hs.2]
    let i₀ : Fin L := ⟨0, hL⟩
    have hlen_lt : (fifoList (s.buffer i₀)).length < W := by
      simp [hbuf i₀, hW]
    have hback0 : laneBack (s.buffer i₀) = 0 :=
      (laneBack_eq_zero_iff_length_lt (hs.1 i₀) hW).mpr hlen_lt
    exact ⟨.store i₀, ⟨hW, hback0, hhead⟩⟩

/-- `mINV` is non-blocking on non-terminal well-formed states with positive dimensions. -/
theorem mINV_nonblocking {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hL : 0 < L) (hW : 0 < W) (hrem : 0 < remainingCars s) :
    ∃ a : Action L, mINV s a = 1 ∧ isValidAction s a := by
  rcases exists_valid_action_of_remainingCars_pos hs hL hW hrem with ⟨a, ha⟩
  exact ⟨a, (mINV_eq_one_iff s a).mpr ha, ha⟩

/-- `mInvGr` is non-blocking on non-terminal well-formed states with positive dimensions. -/
theorem mInvGr_nonblocking {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hL : 0 < L) (hW : 0 < W) (hrem : 0 < remainingCars s) :
    ∃ a : Action L, mInvGr s a = 1 ∧ isValidAction s a := by
  by_cases hgr : ∃ b : Action L, IsGreedyRetrieve s b
  · rcases hgr with ⟨b, hb⟩
    have hval := isValidAction_of_isGreedyRetrieve hb
    exact ⟨b, (mInvGr_eq_one_iff s b).mpr ⟨hval, fun _ ↦ hb⟩, hval⟩
  · rcases exists_valid_action_of_remainingCars_pos hs hL hW hrem with ⟨a, ha⟩
    exact ⟨a, (mInvGr_eq_one_iff s a).mpr ⟨ha, fun h ↦ absurd h hgr⟩, ha⟩

/-- `mInvGrFt` is non-blocking on non-terminal well-formed states with positive dimensions. -/
theorem mInvGrFt_nonblocking {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hL : 0 < L) (hW : 0 < W) (hrem : 0 < remainingCars s) :
    ∃ a : Action L, mInvGrFt s a = 1 ∧ isValidAction s a := by
  by_cases hgr : ∃ b : Action L, IsGreedyRetrieve s b
  · rcases hgr with ⟨b, hb⟩
    have hval := isValidAction_of_isGreedyRetrieve hb
    exact ⟨b, (mInvGrFt_eq_one_iff s b).mpr ⟨hval, fun _ ↦ hb, fun hno _ ↦ absurd ⟨b, hb⟩ hno⟩,
      hval⟩
  · by_cases hft : ∃ b : Action L, IsFastTrack s b
    · rcases hft with ⟨b, hb⟩
      have hval := isValidAction_of_isFastTrack hb
      exact ⟨b, (mInvGrFt_eq_one_iff s b).mpr ⟨hval, fun h ↦ absurd h hgr, fun _ _ ↦ hb⟩, hval⟩
    · rcases exists_valid_action_of_remainingCars_pos hs hL hW hrem with ⟨a, ha⟩
      exact ⟨a, (mInvGrFt_eq_one_iff s a).mpr
        ⟨ha, fun h ↦ absurd h hgr, fun _ h ↦ absurd h hft⟩, ha⟩

/-- `mAll` is non-blocking on non-terminal well-formed states with positive dimensions. -/
theorem mAll_nonblocking {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) (hL : 0 < L) (hW : 0 < W) (hrem : 0 < remainingCars s) :
    ∃ a : Action L, mAll s a = 1 ∧ isValidAction s a := by
  by_cases hgr : ∃ b : Action L, IsGreedyRetrieve s b
  · rcases hgr with ⟨b, hb⟩
    have hval := isValidAction_of_isGreedyRetrieve hb
    exact ⟨b, (mAll_eq_one_iff s b).mpr
      ⟨hval, fun _ ↦ hb, fun hno _ ↦ absurd ⟨b, hb⟩ hno, fun hno _ _ ↦ absurd ⟨b, hb⟩ hno⟩, hval⟩
  · by_cases hft : ∃ b : Action L, IsFastTrack s b
    · rcases hft with ⟨b, hb⟩
      have hval := isValidAction_of_isFastTrack hb
      exact ⟨b, (mAll_eq_one_iff s b).mpr
        ⟨hval, fun h ↦ absurd h hgr, fun _ _ ↦ hb, fun _ hno _ ↦ absurd ⟨b, hb⟩ hno⟩, hval⟩
    · by_cases hgs : ∃ b : Action L, IsGreedyStore s b
      · rcases hgs with ⟨b, hb⟩
        have hval := isValidAction_of_isGreedyStore hs hb
        exact ⟨b, (mAll_eq_one_iff s b).mpr
          ⟨hval, fun h ↦ absurd h hgr, fun _ h ↦ absurd h hft, fun _ _ _ ↦ hb⟩, hval⟩
      · rcases exists_valid_action_of_remainingCars_pos hs hL hW hrem with ⟨a, ha⟩
        exact ⟨a, (mAll_eq_one_iff s a).mpr
          ⟨ha, fun h ↦ absurd h hgr, fun _ h ↦ absurd h hft, fun _ _ h ↦ absurd h hgs⟩, ha⟩

/-- Whenever a greedy retrieval is available, every action admitted by `mInvGr` is finite-horizon
optimal. -/
theorem mInvGr_finiteHorizonOptimal {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (hex : ∃ b : Action L, IsGreedyRetrieve s b) (hm : mInvGr s a = 1) :
    IsFiniteHorizonOptimal s a :=
  greedy_retrieve_finiteHorizonOptimal (((mInvGr_eq_one_iff s a).mp hm).2 hex)

/-- Whenever a greedy retrieval is available, every action admitted by `mInvGr` is episode
optimal. -/
theorem mInvGr_episodeOptimal {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (hex : ∃ b : Action L, IsGreedyRetrieve s b) (hm : mInvGr s a = 1) :
    IsEpisodeOptimal s a :=
  greedy_retrieve_episodeOptimal (((mInvGr_eq_one_iff s a).mp hm).2 hex)

/-- From a well-formed state where a greedy retrieval or fast-track action exists, every action
admitted by `mInvGrFt` is episode optimal. -/
theorem mInvGrFt_episodeOptimal {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (hs : IsWellFormed s)
    (hex : (∃ b : Action L, IsGreedyRetrieve s b) ∨ (∃ b : Action L, IsFastTrack s b))
    (hm : mInvGrFt s a = 1) :
    IsEpisodeOptimal s a := by
  rw [mInvGrFt_eq_one_iff] at hm
  by_cases hgr : ∃ b : Action L, IsGreedyRetrieve s b
  · exact greedy_retrieve_episodeOptimal (hm.2.1 hgr)
  · rcases hex with hgr' | hft
    · exact absurd hgr' hgr
    · exact fastTrack_episodeOptimal hs (hm.2.2 hgr hft)

/-- From a well-formed state where a greedy retrieval or fast-track action exists, every action
admitted by `mAll` is episode optimal. -/
theorem mAll_episodeOptimal {C L W N : ℕ} {s : PaintShopState C L W N} {a : Action L}
    (hs : IsWellFormed s)
    (hex : (∃ b : Action L, IsGreedyRetrieve s b) ∨ (∃ b : Action L, IsFastTrack s b))
    (hm : mAll s a = 1) :
    IsEpisodeOptimal s a :=
  mInvGrFt_episodeOptimal hs hex (mInvGrFt_eq_one_of_mAll_eq_one hm)

/-! ### Figure 2a--d state verifications -/

private lemma isLeftAligned_fin1 {C : ℕ} (u : Fin 1 → Fin (C + 1)) : IsLeftAligned u := by
  rw [isLeftAligned_def]
  intro n₁ n₂ _ hn₂
  rwa [Subsingleton.elim n₁ n₂]

private lemma isRightAligned_vec3 {C : ℕ} {a b c : Fin (C + 1)}
    (ha : a ≠ 0 → b ≠ 0 ∧ c ≠ 0) (hb : b ≠ 0 → c ≠ 0) :
    IsRightAligned ![a, b, c] := by
  rw [isRightAligned_def]
  intro j₁ j₂ hle hj₁
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all

private lemma isWellFormed_state3x3 {C : ℕ} {r0 r1 r2 : Fin 3 → Fin (C + 1)}
    (h0 : IsRightAligned r0) (h1 : IsRightAligned r1) (h2 : IsRightAligned r2)
    (u : Fin 1 → Fin (C + 1)) (cur : Fin (C + 1)) :
    IsWellFormed (⟨![r0, r1, r2], u, cur⟩ : PaintShopState C 3 3 1) := by
  rw [isWellFormed_def]
  refine ⟨fun i ↦ ?_, isLeftAligned_fin1 u⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma action3_cases (a : Action 3) :
    a = .retrieve 0 ∨ a = .retrieve 1 ∨ a = .retrieve 2 ∨
      a = .store 0 ∨ a = .store 1 ∨ a = .store 2 := by
  cases a with
  | retrieve i => fin_cases i <;> simp
  | store i => fin_cases i <;> simp

/-- Paint shop state for the invalid-action-mask illustration (`1=psblue`, `2=green`, `3=lila`,
`4=red`). -/
def fig2aState : PaintShopState 4 3 3 1 :=
  ⟨![![0, 1, 2], ![3, 3, 1], ![0, 0, 0]], ![1], 1⟩

/-- Paint shop state for the greedy-retrieval action-mask illustration. -/
def fig2bState : PaintShopState 4 3 3 1 :=
  ⟨![![0, 2, 1], ![3, 3, 1], ![0, 0, 0]], ![1], 1⟩

/-- Paint shop state for the fast-track action-mask illustration. -/
def fig2cState : PaintShopState 4 3 3 1 :=
  ⟨![![0, 4, 2], ![3, 3, 4], ![0, 0, 0]], ![1], 1⟩

/-- Paint shop state for the greedy-storage action-mask illustration. -/
def fig2dState : PaintShopState 4 3 3 1 :=
  ⟨![![0, 1, 2], ![0, 1, 4], ![0, 0, 0]], ![1], 1⟩

/-- Variant of `fig2dState` with `currentColor = 3` (disabling fast-track so `mAll` reduces to
greedy storage). -/
def fig2dGreedyOnlyState : PaintShopState 4 3 3 1 :=
  { fig2dState with currentColor := 3 }

/-- `fig2aState` is well-formed. -/
theorem isWellFormed_fig2aState : IsWellFormed fig2aState :=
  isWellFormed_state3x3
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    ![1] 1

/-- `fig2bState` is well-formed. -/
theorem isWellFormed_fig2bState : IsWellFormed fig2bState :=
  isWellFormed_state3x3
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    ![1] 1

/-- `fig2cState` is well-formed. -/
theorem isWellFormed_fig2cState : IsWellFormed fig2cState :=
  isWellFormed_state3x3
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    ![1] 1

/-- `fig2dState` is well-formed. -/
theorem isWellFormed_fig2dState : IsWellFormed fig2dState :=
  isWellFormed_state3x3
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    ![1] 1

/-- `fig2dGreedyOnlyState` is well-formed. -/
theorem isWellFormed_fig2dGreedyOnlyState : IsWellFormed fig2dGreedyOnlyState :=
  isWellFormed_state3x3
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    (isRightAligned_vec3 (by decide) (by decide))
    ![1] 3

/-- Exact characterization of `mINV` on `fig2aState`: storing in lane `0` or `2`, or retrieving from
lane `0` or `1`, is allowed. -/
theorem mINV_fig2aState_eq_one_iff :
    ∀ a : Action 3, mINV fig2aState a = 1 ↔
      a = .store 0 ∨ a = .store 2 ∨ a = .retrieve 0 ∨ a = .retrieve 1 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact characterization of `mInvGr` on `fig2bState`: retrieving from lane `0` or `1` is allowed.
-/
theorem mInvGr_fig2bState_eq_one_iff :
    ∀ a : Action 3, mInvGr fig2bState a = 1 ↔ a = .retrieve 0 ∨ a = .retrieve 1 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact characterization of `mInvGrFt` on `fig2cState`: only storing in lane `2` is allowed. -/
theorem mInvGrFt_fig2cState_eq_one_iff :
    ∀ a : Action 3, mInvGrFt fig2cState a = 1 ↔ a = .store 2 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact characterization of `mGS` on `fig2dState`: storing in lane `0` or `1` is allowed. -/
theorem mGS_fig2dState_eq_one_iff :
    ∀ a : Action 3, mGS fig2dState a = 1 ↔ a = .store 0 ∨ a = .store 1 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact characterization of `maskAnd mINV mGS` on `fig2dState`: storing in lane `0` or `1` is
allowed. -/
theorem mInvGs_fig2dState_eq_one_iff :
    ∀ a : Action 3, maskAnd mINV mGS fig2dState a = 1 ↔ a = .store 0 ∨ a = .store 1 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- On the literal `fig2dState` (`currentColor = 1`), `.store 2` is a fast-track action because
lane `2` is empty and `headUpstream = currentColor = 1`. -/
theorem isFastTrack_fig2dState_store2 : IsFastTrack fig2dState (.store 2) := by
  decide

/-- On the literal `fig2dState` (`currentColor = 1`), `.store 2` is a fast-track action, so `mAll`
prioritizes `.store 2` rather than greedy storage. -/
theorem mAll_fig2dState_eq_one_iff :
    ∀ a : Action 3, mAll fig2dState a = 1 ↔ a = .store 2 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- When `currentColor = 3` (`fig2dGreedyOnlyState`), neither greedy retrieval nor fast-track
applies, so `mAll` selects storing in lane `0` or `1`. -/
theorem mAll_fig2dGreedyOnlyState_eq_one_iff :
    ∀ a : Action 3, mAll fig2dGreedyOnlyState a = 1 ↔ a = .store 0 ∨ a = .store 1 := by
  intro a
  rcases action3_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Literal source mask formulas and counterexamples -/

/-- Literal greedy-retrieval mask formula omitting the nonzero guard `B_{t,a,W} ≠ 0`. -/
def mGRLiteral {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ i : Fin L, s.currentColor = laneHead (s.buffer i) then
    match a with
    | .retrieve i => if s.currentColor = laneHead (s.buffer i) then 1 else 0
    | .store _ => 0
  else 1

lemma mGRLiteral_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGRLiteral s a =
      if ∃ i : Fin L, s.currentColor = laneHead (s.buffer i) then
        match a with
        | .retrieve i => if s.currentColor = laneHead (s.buffer i) then 1 else 0
        | .store _ => 0
      else 1 := rfl

/-- Literal fast-track mask formula using `laneBack = 0` (`B_{t,a-L,1} = 0`) instead of full
lane emptiness and omitting `e_{t,1} ≠ 0` (`headUpstream ≠ 0`). -/
def mFTLiteral {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ i : Fin L, laneBack (s.buffer i) = 0 ∧ s.currentColor = headUpstream s.upstream then
    match a with
    | .store i =>
      if laneBack (s.buffer i) = 0 ∧ s.currentColor = headUpstream s.upstream then 1 else 0
    | .retrieve _ => 0
  else 1

lemma mFTLiteral_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mFTLiteral s a =
      if ∃ i : Fin L, laneBack (s.buffer i) = 0 ∧ s.currentColor = headUpstream s.upstream then
        match a with
        | .store i =>
          if laneBack (s.buffer i) = 0 ∧ s.currentColor = headUpstream s.upstream then 1 else 0
        | .retrieve _ => 0
      else 1 := rfl

/-- Literal greedy-storage mask formula omitting `e_{t,1} ≠ 0` (`headUpstream ≠ 0`). -/
def mGSLiteral {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  if ∃ (i : Fin L) (j : Fin W),
      0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧ headUpstream s.upstream = s.buffer i j
  then
    match a with
    | .store i =>
      if ∃ j : Fin W,
          0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧ headUpstream s.upstream = s.buffer i j
      then 1 else 0
    | .retrieve _ => 0
  else 1

lemma mGSLiteral_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mGSLiteral s a =
      if ∃ (i : Fin L) (j : Fin W),
          0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
            headUpstream s.upstream = s.buffer i j
      then
        match a with
        | .store i =>
          if ∃ j : Fin W,
              0 < j.val ∧ s.buffer i ⟨j.val - 1, by omega⟩ = 0 ∧
                headUpstream s.upstream = s.buffer i j
          then 1 else 0
        | .retrieve _ => 0
      else 1 := rfl

/-- Literal combined mask formed from `mINV`, `mGRLiteral`, `mFTLiteral`, and `mGSLiteral`. -/
def mAllLiteral {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) : Fin 2 :=
  maskAnd mINV (maskSeq (maskSeq mGRLiteral mFTLiteral) mGSLiteral) s a

lemma mAllLiteral_def {C L W N : ℕ} (s : PaintShopState C L W N) (a : Action L) :
    mAllLiteral s a = maskAnd mINV (maskSeq (maskSeq mGRLiteral mFTLiteral) mGSLiteral) s a := rfl

private lemma action2_cases (a : Action 2) :
    a = .retrieve 0 ∨ a = .retrieve 1 ∨ a = .store 0 ∨ a = .store 1 := by
  cases a with
  | retrieve i => fin_cases i <;> simp
  | store i => fin_cases i <;> simp

private lemma remainingCars_pos_of_isValidRetrieve {C L W N : ℕ} {s : PaintShopState C L W N}
    (hs : IsWellFormed s) {i : Fin L} (hi : isValidRetrieve s i) : 0 < remainingCars s := by
  rw [isWellFormed_def] at hs
  have hne : fifoList (s.buffer i) ≠ [] := by
    rw [ne_eq, fifoList_eq_nil_iff_laneHead (hs.1 i)]
    exact hi
  have hpos : 0 < (fifoList (s.buffer i)).length := List.length_pos_of_ne_nil hne
  have hadd := Finset.add_sum_erase Finset.univ
    (fun k : Fin L ↦ (fifoList (s.buffer k)).length) (Finset.mem_univ i)
  rw [remainingCars_def]
  omega

/-- Initial-state deadlock under `maskAnd mINV mGRLiteral`: on `initState 3 2 3 1 ![0]`,
`IsWellFormed` and `0 < remainingCars` hold, yet `maskAnd mINV mGRLiteral` forbids every action. -/
theorem mGRLiteral_initState_deadlock :
    let s := initState 3 2 3 1 ![0]
    IsWellFormed s ∧ 0 < remainingCars s ∧ ∀ a : Action 2, maskAnd mINV mGRLiteral s a = 0 := by
  let s := initState 3 2 3 1 ![0]
  refine ⟨isWellFormed_initState 3 2 3 1 ![0], ?_, fun a ↦ ?_⟩
  · rw [remainingCars_initState]
    omega
  · rcases action2_cases a with rfl | rfl | rfl | rfl <;> decide

/-- Mismatch of `mFTLiteral` on `fig2cState`: `mFTLiteral` permits `.store 0` into a non-empty lane,
whereas `mFT` and `mInvGrFt` reject `.store 0`. -/
theorem mFTLiteral_fig2c_mismatch :
    mFTLiteral fig2cState (.store 0) = 1 ∧ mFT fig2cState (.store 0) = 0 ∧
      mInvGrFt fig2cState (.store 0) = 0 := by
  decide

private lemma ft_counterexample_trace :
    let s0 := initState 3 2 3 1 ![0]
    let seq : List (Action 2) := [.store 0]
    IsValidSchedule s0 seq ∧
      run s0 seq = (⟨![![0, 0, 1], ![0, 0, 0]], ![0], 0⟩ : PaintShopState 3 2 3 1) := by
  let s0 := initState 3 2 3 1 ![0]
  have hs0 : s0 = (⟨![![0, 0, 0], ![0, 0, 0]], ![1], 0⟩ : PaintShopState 3 2 3 1) := by
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> rfl
    · funext n
      fin_cases n
      rfl
    · rfl
  have hv0 : isValidStore s0 0 := by
    rw [hs0, isValidStore_def]
    decide
  have hs1 : step s0 (.store 0) =
      (⟨![![0, 0, 1], ![0, 0, 0]], ![0], 0⟩ : PaintShopState 3 2 3 1) := by
    rw [step_store_valid hv0, hs0]
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · funext n
      fin_cases n
      decide
    · rfl
  refine ⟨?_, ?_⟩
  · simp only [isValidSchedule_cons, isValidSchedule_nil, isValidAction_store]
    exact ⟨hv0, trivial⟩
  · simpa [run_cons, run_nil] using hs1

/-- Reachable deadlock under `maskAnd mINV mFTLiteral`: after `[.store 0]` from
`initState 3 2 3 1 ![0]`, the state is well-formed with remaining cars, yet
`maskAnd mINV mFTLiteral` forbids every action. -/
theorem mFTLiteral_reachable_deadlock :
    let s0 := initState 3 2 3 1 ![0]
    let seq : List (Action 2) := [.store 0]
    let s := run s0 seq
    IsValidSchedule s0 seq ∧ IsWellFormed s ∧ 0 < remainingCars s ∧
      ∀ a : Action 2, maskAnd mINV mFTLiteral s a = 0 := by
  let s0 := initState 3 2 3 1 ![0]
  let seq : List (Action 2) := [.store 0]
  let s := run s0 seq
  rcases ft_counterexample_trace with ⟨hvalid, hs_eq⟩
  have hs_val : s = (⟨![![0, 0, 1], ![0, 0, 0]], ![0], 0⟩ : PaintShopState 3 2 3 1) := hs_eq
  have hwf : IsWellFormed s := isWellFormed_run (isWellFormed_initState 3 2 3 1 ![0]) seq
  have hret0 : isValidRetrieve s 0 := by
    rw [hs_val]
    decide
  refine ⟨hvalid, hwf, remainingCars_pos_of_isValidRetrieve hwf hret0, fun a ↦ ?_⟩
  rw [hs_eq]
  rcases action2_cases a with rfl | rfl | rfl | rfl <;> decide

private lemma gs_counterexample_trace :
    let s0 := initState 3 2 3 3 ![0, 1, 2]
    let seq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 1]
    IsValidSchedule s0 seq ∧
      run s0 seq = (⟨![![0, 0, 2], ![0, 0, 3]], ![0, 0, 0], 1⟩ : PaintShopState 3 2 3 3) := by
  let s0 := initState 3 2 3 3 ![0, 1, 2]
  have hs0 : s0 = (⟨![![0, 0, 0], ![0, 0, 0]], ![1, 2, 3], 0⟩ : PaintShopState 3 2 3 3) := by
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> rfl
    · funext n
      fin_cases n <;> rfl
    · rfl
  have hv1 : isValidStore s0 0 := by
    rw [hs0, isValidStore_def]
    decide
  have hs1 : step s0 (.store 0) =
      (⟨![![0, 0, 1], ![0, 0, 0]], ![2, 3, 0], 0⟩ : PaintShopState 3 2 3 3) := by
    rw [step_store_valid hv1, hs0]
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · funext n
      fin_cases n <;> decide
    · rfl
  have hv2 : isValidRetrieve (step s0 (.store 0)) 0 := by
    rw [hs1, isValidRetrieve_def]
    decide
  have hs2 : step (step s0 (.store 0)) (.retrieve 0) =
      (⟨![![0, 0, 0], ![0, 0, 0]], ![2, 3, 0], 1⟩ : PaintShopState 3 2 3 3) := by
    rw [step_retrieve_valid hv2, hs1]
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · rfl
    · decide
  have hv3 : isValidStore (step (step s0 (.store 0)) (.retrieve 0)) 0 := by
    rw [hs2, isValidStore_def]
    decide
  have hs3 : step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0) =
      (⟨![![0, 0, 2], ![0, 0, 0]], ![3, 0, 0], 1⟩ : PaintShopState 3 2 3 3) := by
    rw [step_store_valid hv3, hs2]
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · funext n
      fin_cases n <;> decide
    · rfl
  have hv4 : isValidStore (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) 1 := by
    rw [hs3, isValidStore_def]
    decide
  have hs4 : step (step (step (step s0 (.store 0)) (.retrieve 0)) (.store 0)) (.store 1) =
      (⟨![![0, 0, 2], ![0, 0, 3]], ![0, 0, 0], 1⟩ : PaintShopState 3 2 3 3) := by
    rw [step_store_valid hv4, hs3]
    apply PaintShopState.ext
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · funext n
      fin_cases n <;> decide
    · rfl
  refine ⟨?_, ?_⟩
  · simp only [isValidSchedule_cons, isValidSchedule_nil, isValidAction_store,
      isValidAction_retrieve]
    exact ⟨hv1, hv2, hv3, hv4, trivial⟩
  · simpa [run_cons, run_nil] using hs4

/-- Reachable deadlock under `maskAnd mINV mGSLiteral`: after `[.store 0, .retrieve 0, .store 0,
.store 1]` from `initState 3 2 3 3 ![0, 1, 2]`, the state is well-formed with remaining cars, yet
`maskAnd mINV mGSLiteral` forbids every action. -/
theorem mGSLiteral_reachable_deadlock :
    let s0 := initState 3 2 3 3 ![0, 1, 2]
    let seq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 1]
    let s := run s0 seq
    IsValidSchedule s0 seq ∧ IsWellFormed s ∧ 0 < remainingCars s ∧
      ∀ a : Action 2, maskAnd mINV mGSLiteral s a = 0 := by
  let s0 := initState 3 2 3 3 ![0, 1, 2]
  let seq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 1]
  let s := run s0 seq
  rcases gs_counterexample_trace with ⟨hvalid, hs_eq⟩
  have hs_val : s = (⟨![![0, 0, 2], ![0, 0, 3]], ![0, 0, 0], 1⟩ : PaintShopState 3 2 3 3) := hs_eq
  have hwf : IsWellFormed s := isWellFormed_run (isWellFormed_initState 3 2 3 3 ![0, 1, 2]) seq
  have hret0 : isValidRetrieve s 0 := by
    rw [hs_val]
    decide
  refine ⟨hvalid, hwf, remainingCars_pos_of_isValidRetrieve hwf hret0, fun a ↦ ?_⟩
  rw [hs_eq]
  rcases action2_cases a with rfl | rfl | rfl | rfl <;> decide

/-- Reachable deadlock under `mAllLiteral`: on the same 4-step reachable state from `initState 3 2
3 3 ![0, 1, 2]`, neither `mGRLiteral` nor `mFTLiteral` activates while `mGSLiteral` blocks every
valid retrieval, so `mAllLiteral` forbids every action. -/
theorem mAllLiteral_reachable_deadlock :
    let s0 := initState 3 2 3 3 ![0, 1, 2]
    let seq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 1]
    let s := run s0 seq
    IsValidSchedule s0 seq ∧ IsWellFormed s ∧ 0 < remainingCars s ∧
      ∀ a : Action 2, mAllLiteral s a = 0 := by
  let s0 := initState 3 2 3 3 ![0, 1, 2]
  let seq : List (Action 2) := [.store 0, .retrieve 0, .store 0, .store 1]
  let s := run s0 seq
  rcases gs_counterexample_trace with ⟨hvalid, hs_eq⟩
  have hs_val : s = (⟨![![0, 0, 2], ![0, 0, 3]], ![0, 0, 0], 1⟩ : PaintShopState 3 2 3 3) := hs_eq
  have hwf : IsWellFormed s := isWellFormed_run (isWellFormed_initState 3 2 3 3 ![0, 1, 2]) seq
  have hret0 : isValidRetrieve s 0 := by
    rw [hs_val]
    decide
  refine ⟨hvalid, hwf, remainingCars_pos_of_isValidRetrieve hwf hret0, fun a ↦ ?_⟩
  rw [hs_eq]
  rcases action2_cases a with rfl | rfl | rfl | rfl <;> decide

end Papers.arxiv_2504_02644
