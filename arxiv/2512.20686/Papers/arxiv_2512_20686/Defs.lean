module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Stationary Sequential Apportionment

This module defines the core apportionment objects for `arXiv:2512.20686v2`:
stationary priority comparison with Adams' `c = 0` convention and smallest-index
tie-breaking, the sequential apportionment sequence `seqApport`, finite prefixes
`seqApportPrefix`, seat count vectors `seqApportCount`, relative large-party bias
`FavorsLargeParties`, rounding rules `IsRoundingRule`, and divisor-method
apportionments `IsDivisorApportionment`.

## Main declarations
* `Papers.«arxiv-2512.20686».stationaryBeats`: strict priority comparison between two parties.
* `Papers.«arxiv-2512.20686».stationaryWinner`: unique next seat winner at a given seat state.
* `Papers.«arxiv-2512.20686».seqApport`: infinite sequential apportionment sequence `ℕ → Fin n`.
* `Papers.«arxiv-2512.20686».seqApportPrefix`: finite prefix list `List (Fin n)` of length `h`.
* `Papers.«arxiv-2512.20686».seqApportCount`: seat allocation vector `Fin n → ℕ` after `h` seats.
* `Papers.«arxiv-2512.20686».FavorsLargeParties`: relative bias relation between methods.
* `Papers.«arxiv-2512.20686».IsRoundingRule`: Balinski-Young rounding rule condition.
* `Papers.«arxiv-2512.20686».IsDivisorApportionment`: divisor-based apportionment characterization.

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 2:
  Definitions 1-6 (stationary divisor method, sequential apportionment, large-party bias,
  homogeneity, weak proportionality, and rounding-rule divisor methods).
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Stationary Priority and Tie-Breaking -/

private noncomputable def stationaryKey {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (a : Fin n → ℕ)
    (i : Fin n) : (WithTop ℝ) ×ₗ (ℝ ×ₗ (Fin n)ᵒᵈ) :=
  toLex
    (if (a i : ℝ) + c = 0 then (⊤ : WithTop ℝ) else ↑(p i / ((a i : ℝ) + c)),
     toLex (if (a i : ℝ) + c = 0 then p i else 0, OrderDual.toDual i))

private lemma stationaryKey_injective {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (a : Fin n → ℕ) :
    Function.Injective (stationaryKey p c a) := by
  intro i j h
  have h3 := congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  exact OrderDual.ofDual_inj.mp h3

/-- Party `i` strictly beats party `j` at seat state `a` under the stationary divisor method
with cut point `c`, using Adams' `c = 0` convention at `0` seats and smallest-index
tie-breaking. -/
def stationaryBeats {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (a : Fin n → ℕ) (i j : Fin n) : Prop :=
  if (a i : ℝ) + c = 0 then
    if (a j : ℝ) + c = 0 then p j < p i ∨ (p i = p j ∧ i < j) else True
  else if (a j : ℝ) + c = 0 then False
  else
    p j * ((a i : ℝ) + c) < p i * ((a j : ℝ) + c) ∨
      (p j * ((a i : ℝ) + c) = p i * ((a j : ℝ) + c) ∧ i < j)

lemma stationaryBeats_def {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (a : Fin n → ℕ) (i j : Fin n) :
    stationaryBeats p c a i j =
      (if (a i : ℝ) + c = 0 then
        if (a j : ℝ) + c = 0 then p j < p i ∨ (p i = p j ∧ i < j) else True
      else if (a j : ℝ) + c = 0 then False
      else
        p j * ((a i : ℝ) + c) < p i * ((a j : ℝ) + c) ∨
          (p j * ((a i : ℝ) + c) = p i * ((a j : ℝ) + c) ∧ i < j)) := by
  unfold stationaryBeats; rfl

lemma stationaryBeats_irrefl {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (a : Fin n → ℕ) (i : Fin n) :
    ¬ stationaryBeats p c a i i := by
  rw [stationaryBeats_def]
  split_ifs <;> simp

lemma stationaryBeats_iff_of_pos {n : ℕ} {p : Fin n → ℝ} {c : ℝ} {a : Fin n → ℕ}
    {i j : Fin n} (hi : 0 < (a i : ℝ) + c) (hj : 0 < (a j : ℝ) + c) :
    stationaryBeats p c a i j ↔
      p j * ((a i : ℝ) + c) < p i * ((a j : ℝ) + c) ∨
        (p j * ((a i : ℝ) + c) = p i * ((a j : ℝ) + c) ∧ i < j) := by
  simp [stationaryBeats_def, hi.ne', hj.ne']

lemma stationaryBeats_iff_div_of_pos {n : ℕ} {p : Fin n → ℝ} {c : ℝ} {a : Fin n → ℕ}
    {i j : Fin n} (hi : 0 < (a i : ℝ) + c) (hj : 0 < (a j : ℝ) + c) :
    stationaryBeats p c a i j ↔
      p j / ((a j : ℝ) + c) < p i / ((a i : ℝ) + c) ∨
        (p j / ((a j : ℝ) + c) = p i / ((a i : ℝ) + c) ∧ i < j) := by
  rw [stationaryBeats_iff_of_pos hi hj, div_lt_div_iff₀ hj hi, div_eq_div_iff hj.ne' hi.ne']

lemma stationaryBeats_of_zero_pos {n : ℕ} {p : Fin n → ℝ} {c : ℝ} {a : Fin n → ℕ}
    {i j : Fin n} (hi : (a i : ℝ) + c = 0) (hj : (a j : ℝ) + c ≠ 0) :
    stationaryBeats p c a i j := by
  simp [stationaryBeats_def, hi, hj]

lemma not_stationaryBeats_of_pos_zero {n : ℕ} {p : Fin n → ℝ} {c : ℝ} {a : Fin n → ℕ}
    {i j : Fin n} (hi : (a i : ℝ) + c ≠ 0) (hj : (a j : ℝ) + c = 0) :
    ¬ stationaryBeats p c a i j := by
  simp [stationaryBeats_def, hi, hj]

private lemma stationaryKey_lt_iff {n : ℕ} {p : Fin n → ℝ} {c : ℝ} {a : Fin n → ℕ}
    (hc : 0 ≤ c) (i j : Fin n) :
    stationaryKey p c a j < stationaryKey p c a i ↔ stationaryBeats p c a i j := by
  have hnonneg : ∀ k, 0 ≤ (a k : ℝ) + c := fun k ↦ add_nonneg (Nat.cast_nonneg _) hc
  by_cases hi : (a i : ℝ) + c = 0 <;> by_cases hj : (a j : ℝ) + c = 0
  · simp only [stationaryKey, hi, hj, ↓reduceIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false,
      OrderDual.toDual_lt_toDual, false_or, true_and, stationaryBeats_def, eq_comm]
  · simp only [stationaryKey, hi, hj, ↓reduceIte, Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_top,
      true_or, stationaryBeats_def]
  · simp only [stationaryKey, hi, hj, ↓reduceIte, Prod.Lex.toLex_lt_toLex, not_top_lt,
      WithTop.top_ne_coe, false_and, or_false, stationaryBeats_def]
  · have hi_pos : 0 < (a i : ℝ) + c := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
    have hj_pos : 0 < (a j : ℝ) + c := lt_of_le_of_ne (hnonneg j) (Ne.symm hj)
    rw [stationaryBeats_iff_div_of_pos hi_pos hj_pos]
    simp only [stationaryKey, hi, hj, ↓reduceIte, Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_coe,
      WithTop.coe_eq_coe, lt_self_iff_false, OrderDual.toDual_lt_toDual, true_and, false_or]

/-- The unique party maximizing priority at seat state `a` for vote vector `p` and cut
point `c`. -/
noncomputable def stationaryWinner {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ)
    (a : Fin n → ℕ) : Fin n :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin n)) (stationaryKey p c a)
      Finset.univ_nonempty)

private lemma stationaryWinner_key_max {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ)
    (a : Fin n → ℕ) (j : Fin n) :
    stationaryKey p c a j ≤ stationaryKey p c a (stationaryWinner p c a) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (Fin n)) (stationaryKey p c a)
      Finset.univ_nonempty)).2 j (Finset.mem_univ j)

/-- Characterization of `stationaryWinner` via pairwise `stationaryBeats`. -/
theorem stationaryWinner_eq_iff {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) {a : Fin n → ℕ} {w : Fin n} :
    stationaryWinner p c a = w ↔ ∀ j : Fin n, j ≠ w → stationaryBeats p c a w j := by
  constructor
  · rintro rfl j hj
    rw [← stationaryKey_lt_iff hc]
    exact lt_of_le_of_ne (stationaryWinner_key_max p c a j)
      (fun h ↦ hj (stationaryKey_injective p c a h))
  · intro hw
    by_contra hne
    have hlt1 := (stationaryKey_lt_iff hc _ _).mpr (hw _ hne)
    have hle := stationaryWinner_key_max p c a w
    exact lt_irrefl _ (lt_of_le_of_lt hle hlt1)

/-- If `stationaryWinner p c a = w`, then `w` beats every other party `j ≠ w`. -/
theorem stationaryBeats_of_stationaryWinner {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) {a : Fin n → ℕ} {j : Fin n} (hj : j ≠ stationaryWinner p c a) :
    stationaryBeats p c a (stationaryWinner p c a) j :=
  (stationaryWinner_eq_iff hc).mp rfl j hj

/-- Consequence of `stationaryBeats p c a w j` as a non-strict cross-multiplied inequality
when denominators are nonnegative (including Adams' `c = 0` with `0 < a j` or `0 < a w`). -/
theorem mul_le_mul_of_stationaryBeats {n : ℕ} {p : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ k, 0 < p k) {a : Fin n → ℕ} {i j : Fin n}
    (h : stationaryBeats p c a i j) :
    p j * ((a i : ℝ) + c) ≤ p i * ((a j : ℝ) + c) := by
  rw [stationaryBeats_def] at h
  by_cases hi : (a i : ℝ) + c = 0 <;> by_cases hj : (a j : ℝ) + c = 0
  · rw [hi, hj, mul_zero, mul_zero]
  · rw [hi, mul_zero]
    exact mul_nonneg (le_of_lt (hp i)) (add_nonneg (Nat.cast_nonneg _) hc)
  · simp [hi, hj] at h
  · simp only [hi, hj, ↓reduceIte] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- Strict inequality version when the losing party index is smaller (`j < i`), so ties
cannot favor `i`. -/
theorem mul_lt_mul_of_stationaryBeats_of_lt {n : ℕ} {p : Fin n → ℝ} {c : ℝ}
    {a : Fin n → ℕ} {i j : Fin n} (hji : j < i)
    (hi : (a i : ℝ) + c ≠ 0) (hj : (a j : ℝ) + c ≠ 0)
    (h : stationaryBeats p c a i j) :
    p j * ((a i : ℝ) + c) < p i * ((a j : ℝ) + c) := by
  rw [stationaryBeats_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hi),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' hj)] at h
  rcases h with hlt | ⟨_, hij⟩
  · exact hlt
  · exact absurd hji (lt_asymm hij)

/-- Antitone votes give `stationaryBeats` on equal-zero-denominator states iff `i < j`. -/
lemma stationaryBeats_zero_zero_iff {n : ℕ} {p : Fin n → ℝ} (hp_anti : Antitone p)
    {c : ℝ} {a : Fin n → ℕ} {i j : Fin n}
    (hi : (a i : ℝ) + c = 0) (hj : (a j : ℝ) + c = 0) :
    stationaryBeats p c a i j ↔ i < j := by
  simp only [stationaryBeats_def, hi, hj, ↓reduceIte]
  constructor
  · rintro (h | ⟨_, hij⟩)
    · by_contra hij
      exact (not_lt_of_ge (hp_anti (not_lt.mp hij))) h
    · exact hij
  · intro hij
    rcases lt_or_eq_of_le (hp_anti hij.le) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, hij⟩

/-! ### Sequential Apportionment Sequences and Seat Counts -/

/-- Recursive state `(a₁, ..., aₙ)` of seats awarded after `t` steps. -/
noncomputable def seqState {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) : ℕ → (Fin n → ℕ)
  | 0 => fun _ ↦ 0
  | t + 1 =>
    Function.update (seqState p c t) (stationaryWinner p c (seqState p c t))
      (seqState p c t (stationaryWinner p c (seqState p c t)) + 1)

/-- The `t`-th party (0-indexed) in the infinite sequential apportionment `S_c(p)`. -/
noncomputable def seqApport {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (t : ℕ) : Fin n :=
  stationaryWinner p c (seqState p c t)

/-- The seat allocation vector `F_c(h, p)` after `h` seats have been awarded. -/
noncomputable def seqApportCount {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    Fin n → ℕ :=
  seqState p c h

/-- The finite sequential apportionment prefix `S_c(h, p)` of length `h`. -/
noncomputable def seqApportPrefix {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    List (Fin n) :=
  List.ofFn fun k : Fin h ↦ seqApport p c k

lemma seqApport_def {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (t : ℕ) :
    seqApport p c t = stationaryWinner p c (seqApportCount p c t) := by
  unfold seqApport seqApportCount; rfl

lemma seqApportCount_def {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    seqApportCount p c h = seqState p c h := by
  unfold seqApportCount; rfl

lemma seqApportPrefix_def {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    seqApportPrefix p c h = List.ofFn fun k : Fin h ↦ seqApport p c k := by
  unfold seqApportPrefix; rfl

@[simp]
lemma seqApportCount_zero {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    seqApportCount p c 0 i = 0 := by
  unfold seqApportCount seqState; rfl

@[simp]
lemma seqApportCount_succ {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    seqApportCount p c (h + 1) =
      Function.update (seqApportCount p c h) (seqApport p c h)
        (seqApportCount p c h (seqApport p c h) + 1) := by
  unfold seqApportCount seqApport
  rw [seqState]

@[simp]
lemma seqApportCount_succ_apply {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ)
    (i : Fin n) :
    seqApportCount p c (h + 1) i =
      if i = seqApport p c h then seqApportCount p c h i + 1 else seqApportCount p c h i := by
  classical
  rw [seqApportCount_succ, Function.update_apply]
  split_ifs with hi
  · subst hi; rfl
  · rfl

@[simp]
lemma length_seqApportPrefix {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    (seqApportPrefix p c h).length = h := by
  simp [seqApportPrefix_def]

@[simp]
lemma getElem_seqApportPrefix {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ)
    {k : ℕ} (hk : k < (seqApportPrefix p c h).length) :
    (seqApportPrefix p c h)[k] = seqApport p c k := by
  simp [seqApportPrefix_def]

@[simp]
lemma seqApportPrefix_zero {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) :
    seqApportPrefix p c 0 = [] := by
  simp [seqApportPrefix_def]

lemma seqApportPrefix_succ {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    seqApportPrefix p c (h + 1) = seqApportPrefix p c h ++ [seqApport p c h] := by
  rw [seqApportPrefix_def, List.ofFn_succ', List.concat_eq_append, seqApportPrefix_def]
  rfl

/-- Total seats allocated after `h` steps equals `h`. -/
@[simp]
theorem sum_seqApportCount {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ) :
    ∑ i : Fin n, seqApportCount p c h i = h := by
  induction h with
  | zero => simp
  | succ h ih =>
    classical
    simp only [seqApportCount_succ_apply]
    have hsplit : (∑ i : Fin n,
        if i = seqApport p c h then seqApportCount p c h i + 1 else seqApportCount p c h i) =
        ∑ i : Fin n, (seqApportCount p c h i + if i = seqApport p c h then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ _) hn)]

/-- Each party's seat count equals the number of occurrences in the finite prefix. -/
theorem seqApportCount_eq_count {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (h : ℕ)
    (i : Fin n) :
    seqApportCount p c h i = (seqApportPrefix p c h).count i := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [seqApportPrefix_succ, List.count_append, List.count_singleton,
      seqApportCount_succ_apply, ih, beq_iff_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- Monotonicity (house monotonicity) of seat counts in the house size `h`. -/
theorem seqApportCount_mono {n : ℕ} [NeZero n] (p : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    Monotone (fun h ↦ seqApportCount p c h i) := by
  refine monotone_nat_of_le_succ fun h ↦ ?_
  rw [seqApportCount_succ_apply]
  split_ifs <;> omega

/-- Step characterization: `seqApport p c t = w` iff `w` beats every other party at state
`seqApportCount p c t`. -/
theorem seqApport_eq_iff {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {t : ℕ} {w : Fin n} :
    seqApport p c t = w ↔ ∀ j : Fin n, j ≠ w → stationaryBeats p c (seqApportCount p c t) w j :=
  stationaryWinner_eq_iff hc

/-- Every party `j ≠ seqApport p c t` loses to `seqApport p c t` at step `t`. -/
theorem stationaryBeats_seqApport {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (t : ℕ) {j : Fin n} (hj : j ≠ seqApport p c t) :
    stationaryBeats p c (seqApportCount p c t) (seqApport p c t) j :=
  stationaryBeats_of_stationaryWinner hc hj

/-- First-seat winner: with antitone votes, party `0` always wins the first seat. -/
@[simp]
theorem seqApport_zero {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp_anti : Antitone p)
    {c : ℝ} (hc : 0 ≤ c) :
    seqApport p c 0 = 0 := by
  rw [seqApport_eq_iff hc]
  intro j hj
  have hj0 : (0 : Fin n) < j := Fin.pos_iff_ne_zero.mpr hj
  by_cases hc0 : c = 0
  · subst hc0
    rw [stationaryBeats_zero_zero_iff hp_anti (by simp) (by simp)]
    exact hj0
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hpos : 0 < ((seqApportCount p c 0 0 : ℕ) : ℝ) + c := by simpa using hc_pos
    have hposj : 0 < ((seqApportCount p c 0 j : ℕ) : ℝ) + c := by simpa using hc_pos
    rw [stationaryBeats_iff_of_pos hpos hposj]
    simp only [seqApportCount_zero, Nat.cast_zero, zero_add]
    rcases lt_or_eq_of_le (hp_anti hj0.le) with hlt | heq
    · left; exact mul_lt_mul_of_pos_right hlt hc_pos
    · right; exact ⟨by rw [heq], hj0⟩

/-- Positive scaling invariance (homogeneity) of stationary sequential apportionment. -/
theorem seqApport_smul {n : ℕ} [NeZero n] (p : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {lam : ℝ} (hlam : 0 < lam) :
    seqApport (fun i ↦ lam * p i) c = seqApport p c := by
  have hbeats : ∀ (a : Fin n → ℕ) (i j : Fin n),
      stationaryBeats (fun k ↦ lam * p k) c a i j ↔ stationaryBeats p c a i j := by
    intro a i j
    simp only [stationaryBeats_def]
    split_ifs
    · constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (lt_of_mul_lt_mul_left h hlam.le)
        · exact Or.inr ⟨mul_left_cancel₀ hlam.ne' h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (mul_lt_mul_of_pos_left h hlam)
        · exact Or.inr ⟨by rw [h1], h2⟩
    · rfl
    · rfl
    · constructor
      · rintro (h | ⟨h1, h2⟩)
        · left; nlinarith
        · right; exact ⟨by nlinarith, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · left; nlinarith
        · right; exact ⟨by nlinarith, h2⟩
  have hwin : ∀ a : Fin n → ℕ,
      stationaryWinner (fun k ↦ lam * p k) c a = stationaryWinner p c a := by
    intro a
    rw [stationaryWinner_eq_iff hc]
    intro j hj
    rw [hbeats]
    exact stationaryBeats_of_stationaryWinner hc hj
  have hstate : ∀ t, seqState (fun k ↦ lam * p k) c t = seqState p c t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [seqState, ih, hwin]
  funext t
  simp only [seqApport_def, seqApportCount_def, hstate, hwin]

/-- Homogeneity for seat counts under positive scaling. -/
theorem seqApportCount_smul {n : ℕ} [NeZero n] (p : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {lam : ℝ} (hlam : 0 < lam) (h : ℕ) :
    seqApportCount (fun i ↦ lam * p i) c h = seqApportCount p c h := by
  ext i
  rw [seqApportCount_eq_count, seqApportCount_eq_count]
  simp only [seqApportPrefix_def, seqApport_smul p hc hlam]

/-- If `m < seqApportCount p c h i`, then party `i` receives its `(m + 1)`-th seat at some
step `t < h` where its previous count was `m`. -/
theorem exists_step_eq_of_lt_seqApportCount {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ}
    {h : ℕ} {i : Fin n} {m : ℕ} (hm : m < seqApportCount p c h i) :
    ∃ t < h, seqApport p c t = i ∧ seqApportCount p c t i = m := by
  induction h with
  | zero => simp at hm
  | succ h ih =>
    rw [seqApportCount_succ_apply] at hm
    split_ifs at hm with hi
    · by_cases hm' : m < seqApportCount p c h i
      · obtain ⟨t, ht, hst, hct⟩ := ih hm'
        exact ⟨t, Nat.lt_succ_of_lt ht, hst, hct⟩
      · have hmeq : m = seqApportCount p c h i := by omega
        exact ⟨h, Nat.lt_succ_self h, hi.symm, hmeq.symm⟩
    · obtain ⟨t, ht, hst, hct⟩ := ih hm
      exact ⟨t, Nat.lt_succ_of_lt ht, hst, hct⟩

/-- Cross-multiplied seat inequality between any party with `1 ≤ a i` and any party `j`
at `a := seqApportCount p c h`: `p j * (a i - 1 + c) ≤ p i * (a j + c)`. -/
theorem seat_priority_ineq {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ k, 0 < p k) {h : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hi : 1 ≤ seqApportCount p c h i) :
    p j * ((seqApportCount p c h i : ℝ) - 1 + c) ≤
      p i * ((seqApportCount p c h j : ℝ) + c) := by
  have hm : seqApportCount p c h i - 1 < seqApportCount p c h i := Nat.sub_lt hi Nat.one_pos
  obtain ⟨t, ht, hst, hct⟩ := exists_step_eq_of_lt_seqApportCount hm
  have hbeats : stationaryBeats p c (seqApportCount p c t) i j := by
    rw [← hst]
    exact stationaryBeats_seqApport hc t (hst.symm ▸ hij.symm)
  have hmul := mul_le_mul_of_stationaryBeats hc hp hbeats
  have hcnt_j : seqApportCount p c t j ≤ seqApportCount p c h j :=
    seqApportCount_mono p c j ht.le
  have hsub : (seqApportCount p c t i : ℝ) = (seqApportCount p c h i : ℝ) - 1 := by
    rw [hct, Nat.cast_sub hi, Nat.cast_one]
  rw [hsub] at hmul
  have hle_j : (seqApportCount p c t j : ℝ) + c ≤ (seqApportCount p c h j : ℝ) + c :=
    add_le_add (Nat.cast_le.mpr hcnt_j) le_rfl
  exact hmul.trans (mul_le_mul_of_nonneg_left hle_j (hp i).le)

/-- Strict cross-multiplied seat inequality when `j < i` and denominators are positive. -/
theorem seat_priority_strict_of_lt {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : ℝ}
    (hp : ∀ k, 0 < p k) {h : ℕ} {i j : Fin n} (hji : j < i)
    (hc : 0 ≤ c) (hi : 1 ≤ seqApportCount p c h i)
    (hden_i : ((seqApportCount p c h i : ℝ) - 1) + c ≠ 0) :
    p j * ((seqApportCount p c h i : ℝ) - 1 + c) <
      p i * ((seqApportCount p c h j : ℝ) + c) := by
  have hm : seqApportCount p c h i - 1 < seqApportCount p c h i := Nat.sub_lt hi Nat.one_pos
  obtain ⟨t, ht, hst, hct⟩ := exists_step_eq_of_lt_seqApportCount hm
  have hij : i ≠ j := ne_of_gt hji
  have hbeats : stationaryBeats p c (seqApportCount p c t) i j := by
    rw [← hst]
    exact stationaryBeats_seqApport hc t (hst.symm ▸ hij.symm)
  have hsub : (seqApportCount p c t i : ℝ) = (seqApportCount p c h i : ℝ) - 1 := by
    rw [hct, Nat.cast_sub hi, Nat.cast_one]
  have hden_it : (seqApportCount p c t i : ℝ) + c ≠ 0 := by rwa [hsub]
  have hden_jt : (seqApportCount p c t j : ℝ) + c ≠ 0 := by
    intro hz
    exact not_stationaryBeats_of_pos_zero hden_it hz hbeats
  have hlt := mul_lt_mul_of_stationaryBeats_of_lt hji hden_it hden_jt hbeats
  rw [hsub] at hlt
  have hcnt_j : seqApportCount p c t j ≤ seqApportCount p c h j :=
    seqApportCount_mono p c j ht.le
  have hle_j : (seqApportCount p c t j : ℝ) + c ≤ (seqApportCount p c h j : ℝ) + c :=
    add_le_add (Nat.cast_le.mpr hcnt_j) le_rfl
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hle_j (hp i).le)

/-- Every party with positive votes eventually gets arbitrarily many seats under `seqApport`. -/
theorem seqApportCount_unbounded {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ k, 0 < p k)
    {c : ℝ} (hc0 : 0 ≤ c) (i : Fin n) (M : ℕ) :
    ∃ h : ℕ, M ≤ seqApportCount p c h i := by
  by_contra hnot
  push Not at hnot
  have hbound : ∀ h, seqApportCount p c h i < M := hnot
  obtain ⟨K, hK⟩ := exists_nat_gt (Finset.univ.sum fun k : Fin n ↦
    p k * ((M : ℝ) + c + 1) / p i + 1)
  have hsum : ∑ k : Fin n, seqApportCount p c K k = K := sum_seqApportCount p c K
  have hex : ∃ k : Fin n, p k * ((M : ℝ) + c + 1) / p i + 1 ≤ seqApportCount p c K k := by
    by_contra hnone
    push Not at hnone
    have hlt : (∑ k : Fin n, (seqApportCount p c K k : ℝ)) <
        ∑ k : Fin n, (p k * ((M : ℝ) + c + 1) / p i + 1) :=
      Finset.sum_lt_sum (fun k _ ↦ (hnone k).le)
        ⟨i, Finset.mem_univ i, hnone i⟩
    have hsumR : (∑ k : Fin n, (seqApportCount p c K k : ℝ)) = (K : ℝ) := by
      exact_mod_cast hsum
    linarith
  obtain ⟨k, hk⟩ := hex
  have hki : k ≠ i := by
    intro hki
    have hM1 : (seqApportCount p c K i : ℝ) < M := Nat.cast_lt.mpr (hbound K)
    rw [hki, mul_div_cancel_left₀ _ (hp i).ne'] at hk
    linarith
  have h1 : 1 ≤ seqApportCount p c K k := by
    have hk_pos := hp k
    have hi_pos := hp i
    have hpos_num : (0 : ℝ) < p k * ((M : ℝ) + c + 1) / p i + 1 := by positivity
    have hpos : (0 : ℝ) < seqApportCount p c K k := lt_of_lt_of_le hpos_num hk
    exact Nat.cast_pos.mp hpos
  have hineq := seat_priority_ineq hc0 hp hki h1
  have hMi : (seqApportCount p c K i : ℝ) + c ≤ (M : ℝ) + c := by
    have := Nat.cast_lt (α := ℝ).mpr (hbound K)
    linarith
  have hmul1 : p k * ((M : ℝ) + c + 1) / p i ≤ (seqApportCount p c K k : ℝ) - 1 := by linarith
  have hmul2 : p k * ((M : ℝ) + c + 1) ≤ p i * ((seqApportCount p c K k : ℝ) - 1 + c) := by
    have := mul_le_mul_of_nonneg_left hmul1 (hp i).le
    rw [mul_div_cancel₀ _ (hp i).ne'] at this
    nlinarith [hp i, hc0]
  have hpk_le : p k * ((seqApportCount p c K i : ℝ) + c) ≤ p k * ((M : ℝ) + c) :=
    mul_le_mul_of_nonneg_left hMi (hp k).le
  nlinarith [hp k]

/-! ### Relative Bias, Rounding Rules, and Divisor Methods -/

/-- A divisor method `F` favors large parties relative to `F'` if for every positive
antitone vote vector `p`, house size `h`, and parties `i, j` with `p j < p i`,
either `F' h p i ≤ F h p i` or `F h p j ≤ F' h p j`. -/
def FavorsLargeParties
    (F F' : ∀ {n : ℕ} [NeZero n], ℕ → (Fin n → ℝ) → (Fin n → ℕ)) : Prop :=
  ∀ {n : ℕ} [NeZero n] (h : ℕ) (p : Fin n → ℝ),
    (∀ k, 0 < p k) → Antitone p →
      ∀ i j : Fin n, p j < p i → F' h p i ≤ F h p i ∨ F h p j ≤ F' h p j

lemma favorsLargeParties_def
    (F F' : ∀ {n : ℕ} [NeZero n], ℕ → (Fin n → ℝ) → (Fin n → ℕ)) :
    FavorsLargeParties F F' =
      (∀ {n : ℕ} [NeZero n] (h : ℕ) (p : Fin n → ℝ),
        (∀ k, 0 < p k) → Antitone p →
          ∀ i j : Fin n, p j < p i → F' h p i ≤ F h p i ∨ F h p j ≤ F' h p j) := by
  unfold FavorsLargeParties; rfl

/-- A Balinski-Young rounding rule `f : ℕ → ℝ` satisfies `f k ∈ [k - 1, k]` for `k ≥ 1`
and cannot simultaneously hit the lower endpoint at `a ≥ 1` and the upper endpoint at `b ≥ 1`. -/
def IsRoundingRule (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → (k : ℝ) - 1 ≤ f k ∧ f k ≤ (k : ℝ)) ∧
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ f a = (a : ℝ) - 1 ∧ f b = (b : ℝ)

lemma isRoundingRule_def (f : ℕ → ℝ) :
    IsRoundingRule f =
      ((∀ k : ℕ, 1 ≤ k → (k : ℝ) - 1 ≤ f k ∧ f k ≤ (k : ℝ)) ∧
        ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ f a = (a : ℝ) - 1 ∧ f b = (b : ℝ)) := by
  unfold IsRoundingRule; rfl

/-- The stationary rounding rule `f_c(k) = k - 1 + c`. -/
def stationaryRounding (c : ℝ) (k : ℕ) : ℝ := (k : ℝ) - 1 + c

@[simp]
lemma stationaryRounding_apply (c : ℝ) (k : ℕ) :
    stationaryRounding c k = (k : ℝ) - 1 + c := by
  unfold stationaryRounding; rfl

lemma isRoundingRule_stationaryRounding {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsRoundingRule (stationaryRounding c) := by
  rw [isRoundingRule_def]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · simp only [stationaryRounding_apply]; constructor <;> linarith
  · rintro ⟨a, b, _, _, ha, hb⟩
    simp only [stationaryRounding_apply] at ha hb
    linarith

/-- Divisor-method apportionment condition: `a` sums to `h` and there exists a positive
divisor `d` such that `f (a i) ≤ p i / d ≤ f (a i + 1)` for `1 ≤ a i` (and `p i / d ≤ f 1`
when `a i = 0`). -/
def IsDivisorApportionment (f : ℕ → ℝ) {n : ℕ} (h : ℕ) (p : Fin n → ℝ)
    (a : Fin n → ℕ) : Prop :=
  ∑ i, a i = h ∧
    ∃ d : ℝ, 0 < d ∧
      ∀ i : Fin n,
        (a i = 0 → p i / d ≤ f 1) ∧
        (1 ≤ a i → f (a i) ≤ p i / d ∧ p i / d ≤ f (a i + 1))

lemma isDivisorApportionment_def (f : ℕ → ℝ) {n : ℕ} (h : ℕ) (p : Fin n → ℝ)
    (a : Fin n → ℕ) :
    IsDivisorApportionment f h p a =
      (∑ i, a i = h ∧
        ∃ d : ℝ, 0 < d ∧
          ∀ i : Fin n,
            (a i = 0 → p i / d ≤ f 1) ∧
            (1 ≤ a i → f (a i) ≤ p i / d ∧ p i / d ≤ f (a i + 1))) := by
  unfold IsDivisorApportionment; rfl

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore]
  stationaryBeats stationaryWinner seqState seqApport seqApportCount seqApportPrefix
  FavorsLargeParties IsRoundingRule stationaryRounding IsDivisorApportionment

end Papers.arxiv_2512_20686
