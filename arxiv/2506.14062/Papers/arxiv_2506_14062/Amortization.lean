module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Array Geometric Resizing and Amortized Update Analysis

This module formalizes the geometric-resizing dynamic array model, potential-function amortized
element-move bounds, per-level vector and locator-table update decomposition, and $O(n)$ total
bucket capacity bounds for the Exact BUcket Sampling (EBUS) algorithm of Hafner and Meligrana
(`arXiv:2506.14062v2`).

## Main declarations

- `DynArrayPolicy`, `DynArrayPolicy.noShrink`, `DynArrayPolicy.lazy`, `DynArrayPolicy.eager`,
  `DynArrayPolicy.quarter`, `DynArrayPolicy.IsEager`, `DynArrayBuffer`, `DynArrayOp`,
  `dynArrayStep`, `dynArrayRun`, `dynArrayStep_capacity_le`, `dynArrayRun_capacity_le`,
  `dynArrayRun_quarter_empty_cap_le`.
- `potentialScale`, `dynArrayPotential`, `dynArrayStep_amortized_le`,
  `dynArrayRun_moves_add_potential_le`, `dynArrayRun_moves_le`, `dynArrayRun_empty_moves_le`,
  `dynArrayRun_noShrink_empty_moves_le`, `dynArrayRun_quarter_empty_moves_le`.
- `totalBucketCapacity_le`, `totalBucketCapacity_of_add_bound_le`,
  `totalBucketCapacity_quarter_le`, `LogicalWeightUpdate`, `logicalUpdateOps`,
  `logicalUpdateOps_length_le_two`, `multiLevelPotential`, `multiLevelStep`, `multiLevelRun`,
  `multiLevelRun_logicalUpdates_moves_le`.
- `DynamicBucketTable`, `DynamicBucketTable.empty`, `DynamicBucketTable.bucketBuffer`,
  `DynamicBucketTable.levelSigSumOfTable`, `DynamicBucketTable.activeItemCount`,
  `DynamicBucketTable.itemWeight`, `DynamicBucketTable.sum_bucket_length_eq_activeItemCount`,
  `DynamicBucketTable.insertItem`, `DynamicBucketTable.deleteItem`,
  `DynamicBucketTable.deleteItem_def`, `DynamicBucketTable.deleteItem_of_locator_none`,
  `DynamicBucketTable.updateItem`, `DynamicBucketTable.ofWeights`,
  `DynamicBucketTable.ofWeights_itemWeight`, `DynamicBucketTable.ofWeights_moves_le`,
  `DynamicBucketTable.ofWeights_totalCap_le`, `DynamicBucketTable.updateSeq_moves_le`,
  `exists_dynArray_amortized_witness`, `exists_dynamicBucketTable_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.4 ("Updates and Amortization"): per-level dynamic arrays $V_\ell$ storing
    $(\sigma_j, j)$ pairs, reverse locator table $(\ell, p)$, swap-and-pop deletion and append
    insertion (`DynamicBucketTable`), decomposition of a logical weight update into at most one
    deletion and one insertion (`logicalUpdateOps`, `DynamicBucketTable.updateItem`), geometric
    resizing with doubling when full and optional shrinking below fraction $t < 1/2$
    (`DynArrayPolicy`, `dynArrayStep`), $O(U)$ amortized element moves (`dynArrayRun_moves_le`,
    `multiLevelRun_logicalUpdates_moves_le`), and $O(n)$ total reserved capacity across levels
    (`totalBucketCapacity_le`, `DynamicBucketTable.ofWeights_totalCap_le`).
  - Section 3.5 (`thm:main-guarantee`): $O(1)$ amortized update bound, $O(n)$ space bound, and
    $O(n)$ construction from an input weight vector (`DynamicBucketTable.ofWeights`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators

/-! ### Geometric-Resizing Dynamic Array Model -/

/-- A geometric-resizing policy parameterized by a fractional shrink threshold
`threshold ∈ [0, 1 / 2)` and a shrink-decision predicate `shouldShrink size' cap`
that only triggers when `size' ≤ threshold * cap`. -/
@[ext]
structure DynArrayPolicy where
  /-- Fractional occupancy threshold `t ∈ [0, 1 / 2)` below which shrinking is permitted. -/
  threshold : ℝ
  /-- Nonnegativity `0 ≤ threshold`. -/
  threshold_nonneg : 0 ≤ threshold
  /-- Strict upper bound `threshold < 1 / 2` separating shrinking from capacity doubling. -/
  threshold_lt_half : threshold < 1 / 2
  /-- Policy decision for shrinking from capacity `cap` to `max 1 (2 * size')` after a pop
  leaves `size'` elements. -/
  shouldShrink : ℕ → ℕ → Bool
  /-- Shrinking is permitted only when the post-pop occupancy satisfies
  `size' ≤ threshold * cap`. -/
  shouldShrink_le : ∀ size' cap : ℕ,
    shouldShrink size' cap = true → (size' : ℝ) ≤ threshold * (cap : ℝ)

namespace DynArrayPolicy

/-- Classical boolean comparison `x ≤ y` on `ℝ` for defining concrete resizing policies. -/
noncomputable def decideLeReal (x y : ℝ) : Bool := by
  classical
  exact if x ≤ y then true else false

/-- Characterization of `DynArrayPolicy.decideLeReal`. -/
lemma decideLeReal_eq_true_iff (x y : ℝ) : decideLeReal x y = true ↔ x ≤ y := by
  dsimp [decideLeReal]; classical simp

/-- Resizing policy with threshold `t ∈ [0, 1 / 2)` that declines optional shrinks. -/
def lazy (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 / 2) : DynArrayPolicy where
  threshold := t; threshold_nonneg := ht0; threshold_lt_half := ht
  shouldShrink := fun _ _ => false
  shouldShrink_le := by intro _ _ h; simp at h

/-- Doubling-only resizing policy (`threshold = 0`, never shrinks). -/
def noShrink : DynArrayPolicy := lazy 0 le_rfl (by norm_num)

/-- Eager geometric-resizing policy that always shrinks whenever `size' ≤ t * cap`. -/
noncomputable def eager (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 / 2) : DynArrayPolicy where
  threshold := t; threshold_nonneg := ht0; threshold_lt_half := ht
  shouldShrink := fun size' cap => decideLeReal (size' : ℝ) (t * (cap : ℝ))
  shouldShrink_le := fun _ _ h => (decideLeReal_eq_true_iff _ _).mp h

/-- Standard quarter-occupancy shrinking policy (`t = 1 / 4`, halving to `max 1 (2 * size')`). -/
noncomputable def quarter : DynArrayPolicy := eager (1 / 4) (by norm_num) (by norm_num)

/-- Threshold value of `DynArrayPolicy.quarter`. -/
@[simp, grind =]
lemma quarter_threshold : quarter.threshold = 1 / 4 := rfl

/-- Threshold value of `DynArrayPolicy.noShrink`. -/
@[simp, grind =]
lemma noShrink_threshold : noShrink.threshold = 0 := rfl

/-- A policy is eager if it shrinks whenever the post-pop occupancy satisfies
`size' ≤ p.threshold * cap`. -/
def IsEager (p : DynArrayPolicy) : Prop :=
  ∀ size' cap : ℕ, (size' : ℝ) ≤ p.threshold * (cap : ℝ) → p.shouldShrink size' cap = true

/-- Unfolding equivalence for `DynArrayPolicy.IsEager`. -/
lemma isEager_iff (p : DynArrayPolicy) :
    p.IsEager ↔
      ∀ size' cap : ℕ, (size' : ℝ) ≤ p.threshold * (cap : ℝ) → p.shouldShrink size' cap = true :=
  Iff.rfl

/-- Characterization of `shouldShrink` for an eager policy. -/
lemma IsEager.shouldShrink_eq_true_iff {p : DynArrayPolicy} (hp : p.IsEager)
    (size' cap : ℕ) :
    p.shouldShrink size' cap = true ↔ (size' : ℝ) ≤ p.threshold * (cap : ℝ) :=
  ⟨p.shouldShrink_le size' cap, hp size' cap⟩

/-- Every `DynArrayPolicy.eager` policy is eager. -/
lemma eager_isEager (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 / 2) : (eager t ht0 ht).IsEager :=
  fun _ _ h => (decideLeReal_eq_true_iff _ _).mpr h

/-- `DynArrayPolicy.quarter` is eager. -/
lemma quarter_isEager : quarter.IsEager := eager_isEager (1 / 4) (by norm_num) (by norm_num)

end DynArrayPolicy

/-- State of a geometrically resized dynamic array: current element count `size` and reserved
slot capacity `cap`, maintaining `1 ≤ cap` and `size ≤ cap`. -/
@[ext]
structure DynArrayBuffer where
  /-- Current number of stored elements `|V_ℓ|`. -/
  size : ℕ
  /-- Current reserved array capacity `cap ≥ 1`. -/
  cap : ℕ
  /-- Capacity is strictly positive (`1 ≤ cap`). -/
  hcap : 1 ≤ cap
  /-- Occupancy never exceeds capacity (`size ≤ cap`). -/
  hle : size ≤ cap

namespace DynArrayBuffer

/-- Empty dynamic array state with `size = 0` and initial capacity `cap = 1`. -/
def empty : DynArrayBuffer where
  size := 0; cap := 1; hcap := le_rfl; hle := Nat.zero_le 1

end DynArrayBuffer

/-- Elementary dynamic array update operation: appending one element (`push`) or removing one
element (`pop`). -/
inductive DynArrayOp where
  /-- Append one element, doubling capacity if full. -/
  | push
  /-- Remove one element, optionally shrinking capacity if occupancy falls below threshold. -/
  | pop
deriving DecidableEq, Repr

/-- Precondition for applying `op` to a dynamic array of occupancy `size`: `push` is always
valid, while `pop` requires a nonempty array (`0 < size`). -/
def DynArrayOp.ValidOn : DynArrayOp → ℕ → Prop
  | .push, _ => True
  | .pop, size => 0 < size

/-- Post-operation occupancy after applying `op` to an array of size `size` (saturating at `0`
on `pop` when `size = 0`). -/
def dynArrayNextSize : DynArrayOp → ℕ → ℕ
  | .push, size => size + 1
  | .pop, size => size - 1

/-- Post-operation capacity after applying `op` under resizing policy `p`. -/
def dynArrayNextCap (p : DynArrayPolicy) : DynArrayOp → ℕ → ℕ → ℕ
  | .push, size, cap => if size = cap then 2 * cap else cap
  | .pop, size, cap => if p.shouldShrink (size - 1) cap then max 1 (2 * (size - 1)) else cap

/-- Number of element moves caused by reallocation during a single operation `op`. -/
def dynArrayStepMoves (p : DynArrayPolicy) : DynArrayOp → ℕ → ℕ → ℕ
  | .push, size, cap => if size = cap then size else 0
  | .pop, size, cap => if p.shouldShrink (size - 1) cap then size - 1 else 0

/-- Geometric resizing preserves `1 ≤ cap` and `size ≤ cap` on every operation. -/
theorem dynArrayStep_valid (p : DynArrayPolicy) (op : DynArrayOp)
    {size cap : ℕ} (hcap : 1 ≤ cap) (hle : size ≤ cap) :
    1 ≤ dynArrayNextCap p op size cap ∧
      dynArrayNextSize op size ≤ dynArrayNextCap p op size cap := by
  cases op with
  | push => dsimp [dynArrayNextCap, dynArrayNextSize]; split_ifs <;> omega
  | pop => dsimp [dynArrayNextCap, dynArrayNextSize]; split_ifs <;> omega

/-- When `0 < size`, `pop` decrements occupancy by `1`. -/
lemma dynArrayStep_pop_size {size : ℕ} (hpos : 0 < size) :
    dynArrayNextSize .pop size + 1 = size := by dsimp [dynArrayNextSize]; omega

/-- Single-step state transition `(nextState, resizeMoves)` for a dynamic array under policy `p`. -/
def dynArrayStep (p : DynArrayPolicy) (s : DynArrayBuffer) (op : DynArrayOp) :
    DynArrayBuffer × ℕ :=
  let h := dynArrayStep_valid p op s.hcap s.hle
  (⟨dynArrayNextSize op s.size, dynArrayNextCap p op s.size s.cap, h.1, h.2⟩,
    dynArrayStepMoves p op s.size s.cap)

/-- Under an eager policy with positive threshold `0 < p.threshold`, any `pop` produces a state
whose capacity is bounded by `max 1 ((1 / p.threshold) * size')`. -/
theorem dynArrayStep_pop_capacity_le (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) (s : DynArrayBuffer) :
    ((dynArrayStep p s .pop).1.cap : ℝ) ≤
      max (1 : ℝ) ((1 / p.threshold) * ((dynArrayStep p s .pop).1.size : ℝ)) := by
  dsimp [dynArrayStep, dynArrayNextCap, dynArrayNextSize]
  have hlt := p.threshold_lt_half
  by_cases hocc : ((s.size - 1 : ℕ) : ℝ) ≤ p.threshold * (s.cap : ℝ)
  · simp only [hp (s.size - 1) s.cap hocc, ↓reduceIte]
    by_cases hs0 : s.size - 1 = 0
    · simp [hs0]
    · have hs1 : 1 ≤ s.size - 1 := Nat.one_le_iff_ne_zero.mpr hs0
      rw [show max 1 (2 * (s.size - 1)) = 2 * (s.size - 1) by omega]; push_cast
      have h2 : (2 : ℝ) ≤ 1 / p.threshold := by rw [le_div_iff₀ ht]; linarith
      have hmul : 2 * ((s.size - 1 : ℕ) : ℝ) ≤ (1 / p.threshold) * ((s.size - 1 : ℕ) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ ((s.size - 1 : ℕ) : ℝ) by positivity]
      exact le_max_of_le_right hmul
  · push Not at hocc
    have hsh : p.shouldShrink (s.size - 1) s.cap = false := by
      cases hb : p.shouldShrink (s.size - 1) s.cap with
      | false => rfl
      | true => exact False.elim (not_le_of_gt hocc (p.shouldShrink_le _ _ hb))
    simp only [hsh, Bool.false_eq_true, ↓reduceIte]
    exact le_max_of_le_right (by rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]; linarith)

/-- Preserves the capacity-to-occupancy bound `cap ≤ max 1 ((1 / p.threshold) * size)` on `push`. -/
theorem dynArrayStep_push_capacity_le (p : DynArrayPolicy) (ht : 0 < p.threshold)
    (s : DynArrayBuffer)
    (hbound : (s.cap : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * (s.size : ℝ))) :
    ((dynArrayStep p s .push).1.cap : ℝ) ≤
      max (1 : ℝ) ((1 / p.threshold) * ((dynArrayStep p s .push).1.size : ℝ)) := by
  dsimp [dynArrayStep, dynArrayNextCap, dynArrayNextSize]
  have hlt := p.threshold_lt_half
  split_ifs with heq
  · push_cast
    have h2 : (2 : ℝ) ≤ 1 / p.threshold := by rw [le_div_iff₀ ht]; linarith
    have hle1 : (s.cap : ℝ) ≤ (s.size : ℝ) + 1 := by rw [heq]; linarith
    have hmul : 2 * (s.cap : ℝ) ≤ (1 / p.threshold) * ((s.size : ℝ) + 1) := by
      nlinarith [show (0 : ℝ) ≤ (s.cap : ℝ) by positivity]
    exact le_max_of_le_right hmul
  · have hstep : (1 / p.threshold) * (s.size : ℝ) ≤
        (1 / p.threshold) * ((s.size + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ 1 / p.threshold by positivity]
    exact le_trans hbound (max_le_max_left 1 hstep)

/-- Under an eager policy with `0 < p.threshold`, every dynamic-array operation preserves the
capacity-to-occupancy bound `cap ≤ max 1 ((1 / p.threshold) * size)`. -/
theorem dynArrayStep_capacity_le (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    (s : DynArrayBuffer) (op : DynArrayOp)
    (hbound : (s.cap : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * (s.size : ℝ))) :
    ((dynArrayStep p s op).1.cap : ℝ) ≤
      max (1 : ℝ) ((1 / p.threshold) * ((dynArrayStep p s op).1.size : ℝ)) := by
  cases op with
  | push => exact dynArrayStep_push_capacity_le p ht s hbound
  | pop => exact dynArrayStep_pop_capacity_le p hp ht s

/-- Execute a sequence of dynamic-array operations from initial state `s₀` under policy `p`,
returning `(finalState, totalResizeMoves)`. -/
def dynArrayRun (p : DynArrayPolicy) : DynArrayBuffer → List DynArrayOp → DynArrayBuffer × ℕ
  | s, [] => (s, 0)
  | s, op :: ops =>
      let step := dynArrayStep p s op
      let rest := dynArrayRun p step.1 ops
      (rest.1, step.2 + rest.2)

/-- Unfolding lemma for `dynArrayRun` on `op :: ops`. -/
@[simp, grind =]
lemma dynArrayRun_cons (p : DynArrayPolicy) (s : DynArrayBuffer)
    (op : DynArrayOp) (ops : List DynArrayOp) :
    dynArrayRun p s (op :: ops) =
      ((dynArrayRun p (dynArrayStep p s op).1 ops).1,
        (dynArrayStep p s op).2 + (dynArrayRun p (dynArrayStep p s op).1 ops).2) := rfl

/-- Composition of `dynArrayRun` across list concatenation. -/
lemma dynArrayRun_append (p : DynArrayPolicy) (s : DynArrayBuffer)
    (ops₁ ops₂ : List DynArrayOp) :
    dynArrayRun p s (ops₁ ++ ops₂) =
      let r₁ := dynArrayRun p s ops₁
      let r₂ := dynArrayRun p r₁.1 ops₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction ops₁ generalizing s with
  | nil => simp [dynArrayRun]
  | cons op ops₁ ih =>
    simp only [List.cons_append, dynArrayRun_cons, ih, Nat.add_assoc]

/-- Under an eager policy with `0 < p.threshold`, `dynArrayRun` preserves the capacity-to-occupancy
bound `cap ≤ max 1 ((1 / p.threshold) * size)` over any operation sequence. -/
theorem dynArrayRun_capacity_le (p : DynArrayPolicy) (hp : p.IsEager) (ht : 0 < p.threshold)
    (s₀ : DynArrayBuffer) (ops : List DynArrayOp)
    (hbound : (s₀.cap : ℝ) ≤ max (1 : ℝ) ((1 / p.threshold) * (s₀.size : ℝ))) :
    ((dynArrayRun p s₀ ops).1.cap : ℝ) ≤
      max (1 : ℝ) ((1 / p.threshold) * ((dynArrayRun p s₀ ops).1.size : ℝ)) := by
  induction ops generalizing s₀ with
  | nil => exact hbound
  | cons op ops ih =>
    simp only [dynArrayRun_cons]
    exact ih (dynArrayStep p s₀ op).1 (dynArrayStep_capacity_le p hp ht s₀ op hbound)

/-- Starting from `DynArrayBuffer.empty` under an eager policy with `0 < p.threshold`, any run
ends with `cap ≤ max 1 ((1 / p.threshold) * size)`. -/
theorem dynArrayRun_empty_capacity_le (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) (ops : List DynArrayOp) :
    ((dynArrayRun p .empty ops).1.cap : ℝ) ≤
      max (1 : ℝ) ((1 / p.threshold) * ((dynArrayRun p .empty ops).1.size : ℝ)) :=
  dynArrayRun_capacity_le p hp ht .empty ops (by simp [DynArrayBuffer.empty])

/-- Natural-number capacity bound `cap ≤ max 1 (⌈1 / p.threshold⌉₊ * size)` after any run from
`DynArrayBuffer.empty` under an eager policy with `0 < p.threshold`. -/
theorem dynArrayRun_empty_nat_capacity_le (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) (ops : List DynArrayOp) :
    (dynArrayRun p .empty ops).1.cap ≤
      max 1 (Nat.ceil (1 / p.threshold) * (dynArrayRun p .empty ops).1.size) := by
  have hreal := dynArrayRun_empty_capacity_le p hp ht ops
  have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / p.threshold))
    (Nat.cast_nonneg (dynArrayRun p .empty ops).1.size)
  exact_mod_cast (show ((dynArrayRun p .empty ops).1.cap : ℝ) ≤
    ((max 1 (Nat.ceil (1 / p.threshold) * (dynArrayRun p .empty ops).1.size) : ℕ) : ℝ) by
      push_cast; exact le_trans hreal (max_le_max_left 1 hmul))

/-- Under `DynArrayPolicy.quarter` (`t = 1 / 4`), any run from `DynArrayBuffer.empty` maintains
`cap ≤ max 1 (4 * size)`. -/
theorem dynArrayRun_quarter_empty_cap_le (ops : List DynArrayOp) :
    (dynArrayRun .quarter .empty ops).1.cap ≤
      max 1 (4 * (dynArrayRun .quarter .empty ops).1.size) := by
  have h := dynArrayRun_empty_capacity_le .quarter DynArrayPolicy.quarter_isEager (by simp) ops
  simp only [DynArrayPolicy.quarter_threshold] at h
  rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num] at h
  exact_mod_cast (show ((dynArrayRun .quarter .empty ops).1.cap : ℝ) ≤
    ((max 1 (4 * (dynArrayRun .quarter .empty ops).1.size) : ℕ) : ℝ) by push_cast; exact h)

/-! ### Potential Function and Amortized Element-Move Bounds -/

/-- Expansion-contraction potential scale `β(t) = 1 / (1 - 2 * t)` for threshold `t < 1 / 2`. -/
noncomputable def potentialScale (t : ℝ) : ℝ := 1 / (1 - 2 * t)

/-- Positivity of `1 - 2 * t` for `t < 1 / 2`. -/
private lemma one_sub_two_mul_pos {t : ℝ} (ht : t < 1 / 2) : 0 < 1 - 2 * t := by linarith

/-- Lower bound `1 ≤ potentialScale t` for `0 ≤ t < 1 / 2`. -/
lemma one_le_potentialScale {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) : 1 ≤ potentialScale t := by
  dsimp [potentialScale]; rw [one_le_div (one_sub_two_mul_pos ht)]; linarith

/-- Strict positivity `0 < potentialScale t` for `0 ≤ t < 1 / 2`. -/
lemma potentialScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) : 0 < potentialScale t :=
  lt_of_lt_of_le zero_lt_one (one_le_potentialScale ht0 ht)

/-- Cancellation identity `potentialScale t * (1 - 2 * t) = 1` for `t < 1 / 2`. -/
lemma potentialScale_mul_one_sub {t : ℝ} (ht : t < 1 / 2) :
    potentialScale t * (1 - 2 * t) = 1 := by
  dsimp [potentialScale]; exact div_mul_cancel₀ 1 (ne_of_gt (one_sub_two_mul_pos ht))

/-- Value of `potentialScale` at `t = 0`. -/
@[simp, grind =]
lemma potentialScale_zero : potentialScale 0 = 1 := by dsimp [potentialScale]; norm_num

/-- Value of `potentialScale` at `t = 4⁻¹`. -/
@[simp, grind =]
lemma potentialScale_quarter : potentialScale 4⁻¹ = 2 := by dsimp [potentialScale]; norm_num

/-- Potential function `Φ_t(s)` for geometric-resizing dynamic arrays with shrink threshold
`t < 1 / 2`: `2 * size - cap` when `2 * size ≥ cap`, and `(1 / (1 - 2 * t)) * (cap - 2 * size)`
when `2 * size < cap`. -/
noncomputable def dynArrayPotential (t : ℝ) (s : DynArrayBuffer) : ℝ :=
  if 2 * s.size ≥ s.cap then ((2 * s.size - s.cap : ℕ) : ℝ)
  else potentialScale t * ((s.cap - 2 * s.size : ℕ) : ℝ)

/-- Nonnegativity of `dynArrayPotential` for `0 ≤ t < 1 / 2`. -/
lemma dynArrayPotential_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) (s : DynArrayBuffer) :
    0 ≤ dynArrayPotential t s := by
  dsimp [dynArrayPotential]; split_ifs
  · exact Nat.cast_nonneg _
  · exact mul_nonneg (le_of_lt (potentialScale_pos ht0 ht)) (Nat.cast_nonneg _)

/-- Potential of `DynArrayBuffer.empty` equals `potentialScale t`. -/
@[simp, grind =]
lemma dynArrayPotential_empty (t : ℝ) : dynArrayPotential t .empty = potentialScale t := by
  dsimp [dynArrayPotential, DynArrayBuffer.empty]; simp

/-- Potential vanishes whenever `2 * size = cap`. -/
lemma dynArrayPotential_eq_zero_of_two_mul_eq {t : ℝ} {s : DynArrayBuffer}
    (h : 2 * s.size = s.cap) :
    dynArrayPotential t s = 0 := by
  dsimp [dynArrayPotential]; simp [h]

/-- Single-step amortized element-move bound: for every policy `p` and every operation `op`, the
actual resize moves plus the potential change is at most `2 * potentialScale p.threshold`. -/
theorem dynArrayStep_amortized_le (p : DynArrayPolicy) (s : DynArrayBuffer) (op : DynArrayOp) :
    ((dynArrayStep p s op).2 : ℝ) +
      dynArrayPotential p.threshold (dynArrayStep p s op).1 -
      dynArrayPotential p.threshold s ≤ 2 * potentialScale p.threshold := by
  have ht0 := p.threshold_nonneg
  have ht := p.threshold_lt_half
  have hβ1 := one_le_potentialScale ht0 ht
  have hβ0 := potentialScale_pos ht0 ht
  have hφ0 := dynArrayPotential_nonneg ht0 ht s
  have hcap1 := s.hcap
  have hle := s.hle
  cases op with
  | push =>
    dsimp [dynArrayStep, dynArrayPotential, dynArrayNextSize, dynArrayNextCap, dynArrayStepMoves]
    by_cases heq : s.size = s.cap
    · simp only [heq, ↓reduceIte]
      have hge1 : 2 * (s.cap + 1) ≥ 2 * s.cap := by omega
      have hge0 : 2 * s.cap ≥ s.cap := by omega
      simp only [hge1, hge0, ↓reduceIte]
      rw [show 2 * (s.cap + 1) - 2 * s.cap = 2 by omega, show 2 * s.cap - s.cap = s.cap by omega]
      push_cast; linarith
    · simp only [heq, ↓reduceIte, Nat.cast_zero, zero_add]
      by_cases h1 : 2 * s.size ≥ s.cap
      · have h2 : 2 * (s.size + 1) ≥ s.cap := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [show 2 * (s.size + 1) - s.cap = (2 * s.size - s.cap) + 2 by omega]
        push_cast; linarith
      · by_cases h2 : 2 * (s.size + 1) ≥ s.cap
        · simp only [h1, h2, ↓reduceIte]
          have hd_real : ((2 * (s.size + 1) - s.cap : ℕ) : ℝ) ≤
              ((s.cap - 2 * s.size : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * (s.size + 1) - s.cap ≤ s.cap - 2 * s.size by omega)
          have hmul : ((s.cap - 2 * s.size : ℕ) : ℝ) ≤
              potentialScale p.threshold * ((s.cap - 2 * s.size : ℕ) : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ ((s.cap - 2 * s.size : ℕ) : ℝ) by positivity]
          linarith
        · simp only [h1, h2, ↓reduceIte]
          have hd_real : ((s.cap - 2 * (s.size + 1) : ℕ) : ℝ) ≤
              ((s.cap - 2 * s.size : ℕ) : ℝ) := by
            exact_mod_cast (show s.cap - 2 * (s.size + 1) ≤ s.cap - 2 * s.size by omega)
          have hmul := mul_le_mul_of_nonneg_left hd_real (le_of_lt hβ0)
          linarith
  | pop =>
    by_cases hsh : p.shouldShrink (s.size - 1) s.cap = true
    · have hocc := p.shouldShrink_le (s.size - 1) s.cap hsh
      by_cases hs0 : s.size - 1 = 0
      · dsimp [dynArrayStep, dynArrayPotential, dynArrayNextSize, dynArrayNextCap,
          dynArrayStepMoves]
        simp only [hsh, ↓reduceIte]; rw [hs0]; simp only [Nat.cast_zero, zero_add]
        have hnotge : ¬ (2 * 0 ≥ max 1 (2 * 0)) := by omega
        simp only [hnotge, ↓reduceIte]
        rw [show max 1 (2 * 0) - 2 * 0 = 1 by omega]; push_cast
        have hφ_orig : 0 ≤ (if 2 * s.size ≥ s.cap then ((2 * s.size - s.cap : ℕ) : ℝ)
            else potentialScale p.threshold * ((s.cap - 2 * s.size : ℕ) : ℝ)) := hφ0
        linarith
      · have hs1 : 1 ≤ s.size - 1 := Nat.one_le_iff_ne_zero.mpr hs0
        have hsize_eq : s.size = (s.size - 1) + 1 := by omega
        have hmax : max 1 (2 * (s.size - 1)) = 2 * (s.size - 1) := by omega
        dsimp [dynArrayStep, dynArrayPotential, dynArrayNextSize, dynArrayNextCap,
          dynArrayStepMoves]
        simp only [hsh, hmax, ↓reduceIte]
        have hge_after : 2 * (s.size - 1) ≥ 2 * (s.size - 1) := le_rfl
        simp only [hge_after, Nat.sub_self, Nat.cast_zero, add_zero, ↓reduceIte]
        have h1 : (1 - 2 * p.threshold) * (s.cap : ℝ) ≤
            (s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ) := by linarith
        have h2 : 2 * ((s.size - 1 : ℕ) : ℝ) ≤ (s.cap : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (s.cap : ℝ) by positivity]
        have h3 : 2 * (1 - 2 * p.threshold) * ((s.size - 1 : ℕ) : ℝ) ≤
            (s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ) := by nlinarith [one_sub_two_mul_pos ht]
        have h4 : 2 * ((s.size - 1 : ℕ) : ℝ) ≤
            potentialScale p.threshold * ((s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hβ0)
          have hcancel : potentialScale p.threshold *
              (2 * (1 - 2 * p.threshold) * ((s.size - 1 : ℕ) : ℝ)) =
              2 * ((s.size - 1 : ℕ) : ℝ) := by
            calc potentialScale p.threshold * (2 * (1 - 2 * p.threshold) * ((s.size - 1 : ℕ) : ℝ))
                = 2 * (potentialScale p.threshold * (1 - 2 * p.threshold)) *
                    ((s.size - 1 : ℕ) : ℝ) := by ring
              _ = 2 * ((s.size - 1 : ℕ) : ℝ) := by rw [potentialScale_mul_one_sub ht]; ring
          linarith
        by_cases hge_before : 2 * s.size ≥ s.cap
        · simp only [hge_before, ↓reduceIte]
          have hcap_le_real : (s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ) ≤ 2 := by
            have : (s.cap : ℝ) ≤ ((2 * (s.size - 1) + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show s.cap ≤ 2 * (s.size - 1) + 2 by omega)
            push_cast at this; linarith
          have hle_β : 2 * ((s.size - 1 : ℕ) : ℝ) ≤ 2 * potentialScale p.threshold := by nlinarith
          have hnonneg : (0 : ℝ) ≤ ((2 * s.size - s.cap : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        · simp only [hge_before, ↓reduceIte]
          have hd_real : ((s.cap - 2 * s.size : ℕ) : ℝ) =
              (s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ) - 2 := by
            have hcast : ((s.cap - 2 * s.size + 2 * (s.size - 1) + 2 : ℕ) : ℝ) = (s.cap : ℝ) := by
              exact_mod_cast (show s.cap - 2 * s.size + 2 * (s.size - 1) + 2 = s.cap by omega)
            push_cast at hcast; linarith
          rw [hd_real]
          have hexp : potentialScale p.threshold *
              ((s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ) - 2) =
              potentialScale p.threshold * ((s.cap : ℝ) - 2 * ((s.size - 1 : ℕ) : ℝ)) -
                2 * potentialScale p.threshold := by ring
          rw [hexp]
          have hnonneg : (0 : ℝ) ≤ ((s.size - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
    · have hsh_false : p.shouldShrink (s.size - 1) s.cap = false := by
        cases hb : p.shouldShrink (s.size - 1) s.cap with
        | false => rfl
        | true => exact False.elim (hsh hb)
      dsimp [dynArrayStep, dynArrayPotential, dynArrayNextSize, dynArrayNextCap,
        dynArrayStepMoves]
      simp only [hsh_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_add]
      by_cases hs0 : s.size = 0
      · simp [hs0]; linarith
      · by_cases h1 : 2 * s.size ≥ s.cap
        · by_cases h2 : 2 * (s.size - 1) ≥ s.cap
          · simp only [h1, h2, ↓reduceIte]
            have hd_real : ((2 * (s.size - 1) - s.cap : ℕ) : ℝ) ≤
                ((2 * s.size - s.cap : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * (s.size - 1) - s.cap ≤ 2 * s.size - s.cap)
            linarith
          · simp only [h1, h2, ↓reduceIte]
            have hd_real : ((s.cap - 2 * (s.size - 1) : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast (by omega : s.cap - 2 * (s.size - 1) ≤ 2)
            have hmul : potentialScale p.threshold * ((s.cap - 2 * (s.size - 1) : ℕ) : ℝ) ≤
                2 * potentialScale p.threshold := by nlinarith
            have hnonneg : (0 : ℝ) ≤ ((2 * s.size - s.cap : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
        · have h2 : ¬ (2 * (s.size - 1) ≥ s.cap) := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [show s.cap - 2 * (s.size - 1) = (s.cap - 2 * s.size) + 2 by omega]
          push_cast; linarith

/-- Telescoping potential bound over a list of dynamic-array operations: total resize moves
plus final potential is at most initial potential plus `(2 / (1 - 2 * t)) * ops.length`. -/
theorem dynArrayRun_moves_add_potential_le (p : DynArrayPolicy) (s₀ : DynArrayBuffer)
    (ops : List DynArrayOp) :
    ((dynArrayRun p s₀ ops).2 : ℝ) +
      dynArrayPotential p.threshold (dynArrayRun p s₀ ops).1 ≤
      dynArrayPotential p.threshold s₀ + 2 * potentialScale p.threshold * (ops.length : ℝ) := by
  induction ops generalizing s₀ with
  | nil => simp [dynArrayRun]
  | cons op ops ih =>
    simp only [dynArrayRun_cons, List.length_cons]
    have hstep := dynArrayStep_amortized_le p s₀ op
    have hrest := ih (dynArrayStep p s₀ op).1
    push_cast; linarith

/-- Amortized element-move bound over any sequence of `ops` starting from `s₀`: total resize
moves are at most `dynArrayPotential p.threshold s₀ + (2 / (1 - 2 * p.threshold)) * ops.length`. -/
theorem dynArrayRun_moves_le (p : DynArrayPolicy) (s₀ : DynArrayBuffer)
    (ops : List DynArrayOp) :
    ((dynArrayRun p s₀ ops).2 : ℝ) ≤
      dynArrayPotential p.threshold s₀ + (2 / (1 - 2 * p.threshold)) * (ops.length : ℝ) := by
  have h := dynArrayRun_moves_add_potential_le p s₀ ops
  have hnonneg := dynArrayPotential_nonneg p.threshold_nonneg p.threshold_lt_half
    (dynArrayRun p s₀ ops).1
  have hscale : 2 * potentialScale p.threshold = 2 / (1 - 2 * p.threshold) := by
    dsimp [potentialScale]; ring
  rw [← hscale]; linarith

/-- Starting from `DynArrayBuffer.empty`, total resize moves over any operation list `ops` are
at most `1 / (1 - 2 * p.threshold) + (2 / (1 - 2 * p.threshold)) * ops.length`. -/
theorem dynArrayRun_empty_moves_le (p : DynArrayPolicy) (ops : List DynArrayOp) :
    ((dynArrayRun p .empty ops).2 : ℝ) ≤
      1 / (1 - 2 * p.threshold) + (2 / (1 - 2 * p.threshold)) * (ops.length : ℝ) := by
  have h := dynArrayRun_moves_le p .empty ops
  simpa [dynArrayPotential_empty, potentialScale] using h

/-- Under `DynArrayPolicy.noShrink` (`t = 0`), any run from `DynArrayBuffer.empty` performs at
most `1 + 2 * ops.length` resize element moves. -/
theorem dynArrayRun_noShrink_empty_moves_le (ops : List DynArrayOp) :
    (dynArrayRun .noShrink .empty ops).2 ≤ 1 + 2 * ops.length := by
  have h := dynArrayRun_empty_moves_le .noShrink ops
  simp only [DynArrayPolicy.noShrink_threshold] at h
  exact_mod_cast (show ((dynArrayRun .noShrink .empty ops).2 : ℝ) ≤
    ((1 + 2 * ops.length : ℕ) : ℝ) by push_cast; linarith)

/-- Under `DynArrayPolicy.quarter` (`t = 1 / 4`), any run from `DynArrayBuffer.empty` performs at
most `2 + 4 * ops.length` resize element moves. -/
theorem dynArrayRun_quarter_empty_moves_le (ops : List DynArrayOp) :
    (dynArrayRun .quarter .empty ops).2 ≤ 2 + 4 * ops.length := by
  have h := dynArrayRun_empty_moves_le .quarter ops
  simp only [DynArrayPolicy.quarter_threshold] at h
  exact_mod_cast (show ((dynArrayRun .quarter .empty ops).2 : ℝ) ≤
    ((2 + 4 * ops.length : ℕ) : ℝ) by push_cast; linarith)

/-! ### Multi-Level Capacity and Logical Update Decomposition -/

/-- Total reserved capacity across `N` level buckets when each bucket satisfies
`cap i ≤ 1 + C * size i` and total occupancy satisfies `∑ i, size i ≤ n`. -/
theorem totalBucketCapacity_of_add_bound_le {N C n : ℕ} (size cap : Fin N → ℕ)
    (hcap : ∀ i : Fin N, cap i ≤ 1 + C * size i)
    (hsize : ∑ i : Fin N, size i ≤ n) :
    ∑ i : Fin N, cap i ≤ N + C * n := by
  calc ∑ i : Fin N, cap i
      ≤ ∑ i : Fin N, (1 + C * size i) := Finset.sum_le_sum fun i _ => hcap i
    _ = ∑ _i : Fin N, 1 + ∑ i : Fin N, C * size i := Finset.sum_add_distrib
    _ = N + C * ∑ i : Fin N, size i := by simp [Finset.sum_const, Finset.mul_sum]
    _ ≤ N + C * n := Nat.add_le_add_left (Nat.mul_le_mul_left C hsize) N

/-- Total reserved capacity across `N` level buckets when each bucket satisfies
`cap i ≤ max 1 (C * size i)` and total occupancy satisfies `∑ i, size i ≤ n`. -/
theorem totalBucketCapacity_le {N C n : ℕ} (size cap : Fin N → ℕ)
    (hcap : ∀ i : Fin N, cap i ≤ max 1 (C * size i))
    (hsize : ∑ i : Fin N, size i ≤ n) :
    ∑ i : Fin N, cap i ≤ N + C * n :=
  totalBucketCapacity_of_add_bound_le size cap (fun i => by have := hcap i; omega) hsize

/-- Quarter-threshold (`C = 4`) multi-level capacity bound `∑ i, cap i ≤ N + 4 * n`. -/
theorem totalBucketCapacity_quarter_le {N n : ℕ} (size cap : Fin N → ℕ)
    (hcap : ∀ i : Fin N, cap i ≤ max 1 (4 * size i))
    (hsize : ∑ i : Fin N, size i ≤ n) :
    ∑ i : Fin N, cap i ≤ N + 4 * n :=
  totalBucketCapacity_le size cap hcap hsize

/-- A logical update to a single stored weight: an optional old active level `oldLevel` to delete
from and an optional new active level `newLevel` to insert into. -/
abbrev LogicalWeightUpdate (N : ℕ) := Option (Fin N) × Option (Fin N)

/-- Decompose a logical weight update `(oldLevel, newLevel)` into at most one deletion (`pop`)
on `oldLevel` followed by at most one insertion (`push`) on `newLevel`. -/
def logicalUpdateOps {N : ℕ} (u : LogicalWeightUpdate N) : List (Fin N × DynArrayOp) :=
  u.1.toList.map (fun ℓ => (ℓ, DynArrayOp.pop)) ++
    u.2.toList.map (fun ℓ => (ℓ, DynArrayOp.push))

/-- Every logical weight update decomposes into at most two elementary bucket operations. -/
theorem logicalUpdateOps_length_le_two {N : ℕ} (u : LogicalWeightUpdate N) :
    (logicalUpdateOps u).length ≤ 2 := by
  rcases u with ⟨_ | ℓ₁, _ | ℓ₂⟩ <;> simp [logicalUpdateOps]

/-- Flatten a sequence of logical weight updates into elementary per-level operations. -/
def logicalUpdatesOps {N : ℕ} (updates : List (LogicalWeightUpdate N)) :
    List (Fin N × DynArrayOp) :=
  updates.flatMap logicalUpdateOps

/-- Unfolding formula for `logicalUpdatesOps`. -/
lemma logicalUpdatesOps_def {N : ℕ} (updates : List (LogicalWeightUpdate N)) :
    logicalUpdatesOps updates = updates.flatMap logicalUpdateOps := rfl

/-- `U` logical weight updates expand into at most `2 * U` elementary bucket operations. -/
theorem logicalUpdatesOps_length_le {N : ℕ} (updates : List (LogicalWeightUpdate N)) :
    (logicalUpdatesOps updates).length ≤ 2 * updates.length := by
  induction updates with
  | nil => simp [logicalUpdatesOps]
  | cons u us ih =>
    simp only [logicalUpdatesOps_def, List.flatMap_cons, List.length_append,
      List.length_cons] at ih ⊢
    have hu := logicalUpdateOps_length_le_two u
    omega

/-- Total potential across `N` per-level dynamic arrays. -/
noncomputable def multiLevelPotential {N : ℕ} (t : ℝ) (buckets : Fin N → DynArrayBuffer) : ℝ :=
  ∑ ℓ : Fin N, dynArrayPotential t (buckets ℓ)

/-- Nonnegativity of `multiLevelPotential`. -/
lemma multiLevelPotential_nonneg {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2)
    (buckets : Fin N → DynArrayBuffer) :
    0 ≤ multiLevelPotential t buckets :=
  Finset.sum_nonneg fun ℓ _ => dynArrayPotential_nonneg ht0 ht (buckets ℓ)

/-- Potential of `N` empty level buckets equals `(N : ℝ) * potentialScale t`. -/
@[simp, grind =]
lemma multiLevelPotential_empty (N : ℕ) (t : ℝ) :
    multiLevelPotential t (fun _ : Fin N => DynArrayBuffer.empty) =
      (N : ℝ) * potentialScale t := by
  simp [multiLevelPotential]

/-- Apply a single per-level operation `(ℓ, op)` to an `N`-bucket array family. -/
def multiLevelStep {N : ℕ} (p : DynArrayPolicy) (buckets : Fin N → DynArrayBuffer)
    (stepOp : Fin N × DynArrayOp) : (Fin N → DynArrayBuffer) × ℕ :=
  let res := dynArrayStep p (buckets stepOp.1) stepOp.2
  (fun ℓ => if ℓ = stepOp.1 then res.1 else buckets ℓ, res.2)

/-- Unfolding formula for `multiLevelStep`. -/
lemma multiLevelStep_def {N : ℕ} (p : DynArrayPolicy) (buckets : Fin N → DynArrayBuffer)
    (stepOp : Fin N × DynArrayOp) :
    multiLevelStep p buckets stepOp =
      (fun ℓ => if ℓ = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
        else buckets ℓ,
        (dynArrayStep p (buckets stepOp.1) stepOp.2).2) := rfl

/-- Single-step amortized bound across `N` per-level dynamic arrays. -/
theorem multiLevelStep_amortized_le {N : ℕ} (p : DynArrayPolicy)
    (buckets : Fin N → DynArrayBuffer) (stepOp : Fin N × DynArrayOp) :
    ((multiLevelStep p buckets stepOp).2 : ℝ) +
      multiLevelPotential p.threshold (multiLevelStep p buckets stepOp).1 -
      multiLevelPotential p.threshold buckets ≤ 2 * potentialScale p.threshold := by
  dsimp [multiLevelPotential]
  simp only [multiLevelStep_def]
  have hsum :
      (∑ ℓ : Fin N, dynArrayPotential p.threshold
        (if ℓ = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
          else buckets ℓ)) -
      (∑ ℓ : Fin N, dynArrayPotential p.threshold (buckets ℓ)) =
      dynArrayPotential p.threshold (dynArrayStep p (buckets stepOp.1) stepOp.2).1 -
        dynArrayPotential p.threshold (buckets stepOp.1) := by
    have hsub :
        (∑ ℓ : Fin N, dynArrayPotential p.threshold
          (if ℓ = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
            else buckets ℓ)) -
        (∑ ℓ : Fin N, dynArrayPotential p.threshold (buckets ℓ)) =
        ∑ ℓ : Fin N, (dynArrayPotential p.threshold
          (if ℓ = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
            else buckets ℓ) - dynArrayPotential p.threshold (buckets ℓ)) := by
      symm; exact Finset.sum_sub_distrib _ _
    have hsingle :
        ∑ ℓ : Fin N, (dynArrayPotential p.threshold
          (if ℓ = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
            else buckets ℓ) - dynArrayPotential p.threshold (buckets ℓ)) =
        dynArrayPotential p.threshold
          (if stepOp.1 = stepOp.1 then (dynArrayStep p (buckets stepOp.1) stepOp.2).1
            else buckets stepOp.1) - dynArrayPotential p.threshold (buckets stepOp.1) := by
      refine Finset.sum_eq_single stepOp.1 ?_ ?_
      · intro ℓ _ hne; simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsub, hsingle]; simp
  have hstep := dynArrayStep_amortized_le p (buckets stepOp.1) stepOp.2
  linarith

/-- Execute a list of per-level operations across `N` buckets. -/
def multiLevelRun {N : ℕ} (p : DynArrayPolicy) :
    (Fin N → DynArrayBuffer) → List (Fin N × DynArrayOp) → (Fin N → DynArrayBuffer) × ℕ
  | buckets, [] => (buckets, 0)
  | buckets, op :: ops =>
      let s := multiLevelStep p buckets op
      let rest := multiLevelRun p s.1 ops
      (rest.1, s.2 + rest.2)

/-- Unfolding lemma for `multiLevelRun` on `op :: ops`. -/
@[simp, grind =]
lemma multiLevelRun_cons {N : ℕ} (p : DynArrayPolicy) (buckets : Fin N → DynArrayBuffer)
    (op : Fin N × DynArrayOp) (ops : List (Fin N × DynArrayOp)) :
    multiLevelRun p buckets (op :: ops) =
      ((multiLevelRun p (multiLevelStep p buckets op).1 ops).1,
        (multiLevelStep p buckets op).2 +
          (multiLevelRun p (multiLevelStep p buckets op).1 ops).2) := rfl

/-- Multi-level amortized move bound over any list of elementary per-level operations. -/
theorem multiLevelRun_moves_le {N : ℕ} (p : DynArrayPolicy)
    (buckets₀ : Fin N → DynArrayBuffer) (ops : List (Fin N × DynArrayOp)) :
    ((multiLevelRun p buckets₀ ops).2 : ℝ) ≤
      multiLevelPotential p.threshold buckets₀ +
        (2 / (1 - 2 * p.threshold)) * (ops.length : ℝ) := by
  have hpot :
      ((multiLevelRun p buckets₀ ops).2 : ℝ) +
        multiLevelPotential p.threshold (multiLevelRun p buckets₀ ops).1 ≤
        multiLevelPotential p.threshold buckets₀ +
          2 * potentialScale p.threshold * (ops.length : ℝ) := by
    induction ops generalizing buckets₀ with
    | nil => simp [multiLevelRun]
    | cons op ops ih =>
      simp only [multiLevelRun_cons, List.length_cons]
      have hstep := multiLevelStep_amortized_le p buckets₀ op
      have hrest := ih (multiLevelStep p buckets₀ op).1
      push_cast; linarith
  have hnonneg := multiLevelPotential_nonneg p.threshold_nonneg p.threshold_lt_half
    (multiLevelRun p buckets₀ ops).1
  have hscale : 2 * potentialScale p.threshold = 2 / (1 - 2 * p.threshold) := by
    dsimp [potentialScale]; ring
  rw [← hscale]; linarith

/-- Amortized resizing element-move bound over `U` logical weight updates across `N` levels:
total element moves are at most
`multiLevelPotential p.threshold buckets₀ + (4 / (1 - 2 * t)) * U`. -/
theorem multiLevelRun_logicalUpdates_moves_le {N : ℕ} (p : DynArrayPolicy)
    (buckets₀ : Fin N → DynArrayBuffer) (updates : List (LogicalWeightUpdate N)) :
    ((multiLevelRun p buckets₀ (logicalUpdatesOps updates)).2 : ℝ) ≤
      multiLevelPotential p.threshold buckets₀ +
        (4 / (1 - 2 * p.threshold)) * (updates.length : ℝ) := by
  have hm := multiLevelRun_moves_le p buckets₀ (logicalUpdatesOps updates)
  have hlen : ((logicalUpdatesOps updates).length : ℝ) ≤ 2 * (updates.length : ℝ) := by
    exact_mod_cast logicalUpdatesOps_length_le updates
  have hpos : 0 ≤ 2 / (1 - 2 * p.threshold) := by
    have := one_sub_two_mul_pos p.threshold_lt_half; positivity
  have hmul := mul_le_mul_of_nonneg_left hlen hpos
  have h4 : (2 / (1 - 2 * p.threshold)) * (2 * (updates.length : ℝ)) =
      (4 / (1 - 2 * p.threshold)) * (updates.length : ℝ) := by ring
  linarith

/-! ### Per-Level Dynamic Vectors and Reverse Locator Table -/

/-- Swap the last element of `xs` into index `p` and drop the final slot. -/
def listSwapPop {α : Type*} (xs : List α) (p : ℕ) (hp : p < xs.length) : List α :=
  (xs.set p (xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos))).dropLast

lemma listSwapPop_length {α : Type*} (xs : List α) (p : ℕ) (hp : p < xs.length) :
    (listSwapPop xs p hp).length = xs.length - 1 := by simp [listSwapPop]

lemma listSwapPop_getElem {α : Type*} (xs : List α) (p : ℕ) (hp : p < xs.length)
    (k : ℕ) (hk : k < (listSwapPop xs p hp).length) :
    (listSwapPop xs p hp)[k]'hk =
      if p = k then xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos)
      else xs[k]'(by rw [listSwapPop_length] at hk; omega) := by
  have hk' : k < (xs.set p
      (xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos))).dropLast.length := by
    simpa [listSwapPop] using hk
  change ((xs.set p
    (xs[xs.length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos))).dropLast)[k]'hk' = _
  rw [List.getElem_dropLast, List.getElem_set]

private lemma list_sum_set (ns : List ℕ) (p : ℕ) (hp : p < ns.length) (x : ℕ) :
    (ns.set p x).sum + ns[p] = ns.sum + x := by
  induction ns generalizing p with
  | nil => simp at hp
  | cons a ns ih =>
    cases p with
    | zero => simp; omega
    | succ k =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih k (by simp at hp; omega); omega

private lemma list_sum_dropLast (ns : List ℕ) (h : 0 < ns.length) :
    ns.dropLast.sum + ns[ns.length - 1]'(Nat.sub_lt h Nat.one_pos) = ns.sum := by
  induction ns with
  | nil => simp at h
  | cons a ns ih =>
    cases ns with
    | nil => simp
    | cons b ns =>
      have hdrop : (a :: b :: ns).dropLast = a :: (b :: ns).dropLast :=
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil b ns)
      have hidx : (a :: b :: ns)[(a :: b :: ns).length - 1]'(Nat.sub_lt h Nat.one_pos) =
          (b :: ns)[(b :: ns).length - 1]'(by simp) := by simp
      rw [hdrop, hidx, List.sum_cons, List.sum_cons]; have h' := ih (by simp); omega

lemma listSwapPop_fst_sum {n : ℕ} (xs : List (ℕ × Fin n)) (p : ℕ) (hp : p < xs.length) :
    ((listSwapPop xs p hp).map Prod.fst).sum + (xs[p]'hp).1 = (xs.map Prod.fst).sum := by
  have hpos : 0 < xs.length := Nat.zero_lt_of_lt hp
  have hlast : xs.length - 1 < xs.length := Nat.sub_lt hpos Nat.one_pos
  have hmap_set : (listSwapPop xs p hp).map Prod.fst =
      ((xs.map Prod.fst).set p (xs[xs.length - 1]'hlast).1).dropLast := by
    simp [listSwapPop, List.map_dropLast, List.map_set]
  rw [hmap_set]
  have hdrop := list_sum_dropLast ((xs.map Prod.fst).set p (xs[xs.length - 1]'hlast).1)
    (by simp [hpos])
  have hset := list_sum_set (xs.map Prod.fst) p (by simpa using hp) (xs[xs.length - 1]'hlast).1
  simp only [List.length_set, List.length_map] at hdrop
  have hlast_eq :
      ((xs.map Prod.fst).set p (xs[xs.length - 1]'hlast).1)[xs.length - 1]'(by simp [hlast]) =
        (xs[xs.length - 1]'hlast).1 := by rw [List.getElem_set]; split_ifs <;> simp
  rw [hlast_eq] at hdrop; simp only [List.getElem_map] at hset; omega

/-- Per-level dynamic arrays `V_ℓ` storing `(σ_j, j)` pairs together with a reverse locator
table mapping each live logical index `j` to its `(level, position)` pair `(ℓ, p)`. -/
@[ext]
structure DynamicBucketTable (N n : ℕ) where
  /-- Live `(significand, item)` entries stored in each level's dynamic array `V_ℓ`. -/
  entries : Fin N → List (ℕ × Fin n)
  /-- Reserved array capacity for each level `ℓ`. -/
  cap : Fin N → ℕ
  /-- Reverse locator mapping each active item `j` to `some (ℓ, p)` where `(entries ℓ)[p].2 = j`. -/
  locator : Fin n → Option (Fin N × ℕ)
  /-- Each level's reserved capacity is at least `1`. -/
  hcap : ∀ ℓ : Fin N, 1 ≤ cap ℓ
  /-- Each level's live entry count does not exceed its reserved capacity. -/
  hle : ∀ ℓ : Fin N, (entries ℓ).length ≤ cap ℓ
  /-- Reverse locator consistency: `locator j = some (ℓ, p)` if and only if position `p` of
  level `ℓ` holds item `j`. -/
  hloc : ∀ (j : Fin n) (ℓ : Fin N) (p : ℕ),
    locator j = some (ℓ, p) ↔ ∃ hp : p < (entries ℓ).length, (entries ℓ)[p].2 = j

namespace DynamicBucketTable

/-- Initial empty table with empty vectors, unit capacities, and empty locator table. -/
def empty (N n : ℕ) : DynamicBucketTable N n where
  entries := fun _ => []
  cap := fun _ => 1
  locator := fun _ => none
  hcap := fun _ => le_rfl
  hle := fun _ => Nat.zero_le 1
  hloc := by intro j ℓ p; simp

/-- Dynamic-array state `(size, cap)` of level `ℓ`. -/
def bucketBuffer {N n : ℕ} (t : DynamicBucketTable N n) (ℓ : Fin N) : DynArrayBuffer where
  size := (t.entries ℓ).length
  cap := t.cap ℓ
  hcap := t.hcap ℓ
  hle := t.hle ℓ

/-- Sum of stored significands in level `ℓ`. -/
def levelSigSumOfTable {N n : ℕ} (t : DynamicBucketTable N n) (ℓ : Fin N) : ℕ :=
  ((t.entries ℓ).map Prod.fst).sum

/-- Number of active items stored across all levels. -/
def activeItemCount {N n : ℕ} (t : DynamicBucketTable N n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (t.locator j).isSome).card

/-- Logical `(level, significand)` pair currently stored for item `j`, or `none` if inactive. -/
def itemWeight {N n : ℕ} (t : DynamicBucketTable N n) (j : Fin n) : Option (Fin N × ℕ) :=
  match t.locator j with
  | none => none
  | some (ℓ, p) =>
    if hp : p < (t.entries ℓ).length then some (ℓ, (t.entries ℓ)[p].1) else none

lemma itemWeight_of_locator_none {N n : ℕ} (t : DynamicBucketTable N n) {j : Fin n}
    (h : t.locator j = none) : t.itemWeight j = none := by simp [itemWeight, h]

lemma itemWeight_of_locator_some {N n : ℕ} (t : DynamicBucketTable N n) {j : Fin n}
    {ℓ : Fin N} {p : ℕ} (h : t.locator j = some (ℓ, p)) :
    t.itemWeight j = some (ℓ, ((t.entries ℓ)[p]'((t.hloc j ℓ p).mp h).1).1) := by
  have hp : p < (t.entries ℓ).length := ((t.hloc j ℓ p).mp h).1
  simp [itemWeight, h, hp]

lemma itemWeight_isSome_iff {N n : ℕ} (t : DynamicBucketTable N n) (j : Fin n) :
    (t.itemWeight j).isSome ↔ (t.locator j).isSome := by
  cases h : t.locator j with
  | none => simp [itemWeight_of_locator_none _ h]
  | some lp => simp [itemWeight_of_locator_some _ h]

/-- Active item count expressed via `itemWeight`. -/
theorem activeItemCount_eq_filter_itemWeight {N n : ℕ} (t : DynamicBucketTable N n) :
    t.activeItemCount = (Finset.univ.filter fun j : Fin n => (t.itemWeight j).isSome).card := by
  dsimp [activeItemCount]; congr 1; ext j; simp [itemWeight_isSome_iff]

/-- Total number of stored pairs across all levels equals the number of active items. -/
theorem sum_bucket_length_eq_activeItemCount {N n : ℕ} (t : DynamicBucketTable N n) :
    ∑ ℓ : Fin N, (t.entries ℓ).length = t.activeItemCount := by
  classical
  let levelItems : Fin N → Finset (Fin n) := fun ℓ =>
    Finset.univ.filter fun j : Fin n => (t.locator j).map Prod.fst = some ℓ
  have hcard : ∀ ℓ : Fin N, (levelItems ℓ).card = (t.entries ℓ).length := by
    intro ℓ; symm; rw [← Finset.card_fin (t.entries ℓ).length]
    refine Finset.card_bij (fun (p : Fin (t.entries ℓ).length) _ => (t.entries ℓ)[p].2) ?_ ?_ ?_
    · intro p _
      dsimp only [levelItems]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlp : t.locator (t.entries ℓ)[p].2 = some (ℓ, p.1) := (t.hloc _ ℓ p.1).mpr ⟨p.2, rfl⟩
      rw [hlp]; rfl
    · intro p₁ _ p₂ _ heq
      have h1 : t.locator (t.entries ℓ)[p₁].2 = some (ℓ, p₁.1) :=
        (t.hloc _ ℓ p₁.1).mpr ⟨p₁.2, rfl⟩
      have h2 : t.locator (t.entries ℓ)[p₂].2 = some (ℓ, p₂.1) :=
        (t.hloc _ ℓ p₂.1).mpr ⟨p₂.2, rfl⟩
      rw [heq, h2] at h1; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h1
      exact Fin.ext h1.symm
    · intro j hj
      dsimp only [levelItems] at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases hloc : t.locator j with
      | none => simp [hloc] at hj
      | some lp =>
        rcases lp with ⟨ℓ', p⟩; simp only [hloc, Option.map_some, Option.some.injEq] at hj; subst hj
        rcases (t.hloc j ℓ' p).mp hloc with ⟨hp, hval⟩
        exact ⟨⟨p, hp⟩, Finset.mem_univ _, hval⟩
  have hunion :
      (Finset.univ.filter fun j : Fin n => (t.locator j).isSome) =
        Finset.univ.biUnion levelItems := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, levelItems]
    cases hloc : t.locator j with
    | none => simp
    | some lp =>
      rcases lp with ⟨ℓ, p⟩
      simp only [Option.isSome_some, Option.map_some, Option.some.injEq, true_iff]
      exact ⟨ℓ, rfl⟩
  dsimp [activeItemCount]; rw [hunion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun ℓ _ => (hcard ℓ).symm
  · intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]; intro j hj₁ hj₂
    dsimp only [levelItems] at hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rw [hj₁] at hj₂; exact hne (Option.some.inj hj₂)

/-- Total number of stored pairs across all levels is at most `n`. -/
theorem sum_bucket_length_le {N n : ℕ} (t : DynamicBucketTable N n) :
    ∑ ℓ : Fin N, (t.entries ℓ).length ≤ n := by
  rw [t.sum_bucket_length_eq_activeItemCount]; exact le_trans (Finset.card_le_univ _) (by simp)

/-- Total reserved capacity bound for a `DynamicBucketTable` whose buckets satisfy
`cap ℓ ≤ max 1 (C * (entries ℓ).length)`. -/
theorem totalCap_le_of_bound {N n C : ℕ} (t : DynamicBucketTable N n)
    (hbound : ∀ ℓ : Fin N, t.cap ℓ ≤ max 1 (C * (t.entries ℓ).length)) :
    ∑ ℓ : Fin N, t.cap ℓ ≤ N + C * n :=
  totalBucketCapacity_le (fun ℓ => (t.entries ℓ).length) t.cap hbound t.sum_bucket_length_le

lemma listAppend_hloc {N n : ℕ} (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none)
    (j' : Fin n) (ℓ' : Fin N) (k : ℕ) :
    (if j' = j then some (ℓ, (t.entries ℓ).length) else t.locator j') = some (ℓ', k) ↔
      ∃ hk : k < (if ℓ' = ℓ then t.entries ℓ ++ [(σ, j)] else t.entries ℓ').length,
        (if ℓ' = ℓ then t.entries ℓ ++ [(σ, j)] else t.entries ℓ')[k].2 = j' := by
  by_cases hjj : j' = j
  · subst hjj; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨by rintro ⟨rfl, rfl⟩; exact ⟨by simp, by simp⟩, ?_⟩
    rintro ⟨hk, hval⟩
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ; simp only [↓reduceIte, List.length_append, List.length_singleton] at hk hval
      by_cases hklt : k < (t.entries ℓ').length
      · rw [List.getElem_append_left hklt] at hval
        have hc := (t.hloc j' ℓ' k).mpr ⟨hklt, hval⟩; rw [hnone] at hc; cases hc
      · exact ⟨rfl, by omega⟩
    · simp only [hℓ, ↓reduceIte] at hk hval
      have hc := (t.hloc j' ℓ' k).mpr ⟨hk, hval⟩; rw [hnone] at hc; cases hc
  · simp only [hjj, ↓reduceIte]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp only [↓reduceIte, List.length_append, List.length_singleton]
      rw [t.hloc j' ℓ' k]
      refine ⟨?_, ?_⟩
      · rintro ⟨hk, hval⟩
        exact ⟨by omega, by rw [List.getElem_append_left hk]; exact hval⟩
      rintro ⟨hk, hval⟩
      by_cases hklt : k < (t.entries ℓ').length
      · rw [List.getElem_append_left hklt] at hval; exact ⟨hklt, hval⟩
      · have hkeq : k = (t.entries ℓ').length := by omega
        subst hkeq; simp at hval; exact False.elim (hjj hval.symm)
    · simp only [hℓ, ↓reduceIte]; exact t.hloc j' ℓ' k

/-- Append `(σ, j)` to level `ℓ` when `j` is inactive (`t.locator j = none`), updating `V_ℓ`,
the locator table, and the dynamic-array capacity under policy `p`. -/
def insertItem {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none) :
    DynamicBucketTable N n × ℕ :=
  let step := dynArrayStep p (t.bucketBuffer ℓ) .push
  (⟨fun ℓ' => if ℓ' = ℓ then t.entries ℓ ++ [(σ, j)] else t.entries ℓ',
    fun ℓ' => if ℓ' = ℓ then step.1.cap else t.cap ℓ',
    fun j' => if j' = j then some (ℓ, (t.entries ℓ).length) else t.locator j',
    fun ℓ' => by split_ifs; { exact step.1.hcap }; exact t.hcap ℓ',
    fun ℓ' => by split_ifs; { rw [List.length_append]; exact step.1.hle }; exact t.hle ℓ',
    listAppend_hloc t j ℓ σ hnone⟩, step.2)

@[simp]
lemma insertItem_locator {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none) :
    (t.insertItem p j ℓ σ hnone).1.locator =
      fun j' => if j' = j then some (ℓ, (t.entries ℓ).length) else t.locator j' := rfl

lemma insertItem_itemWeight_self {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none) :
    (t.insertItem p j ℓ σ hnone).1.itemWeight j = some (ℓ, σ) := by
  have hloc : (t.insertItem p j ℓ σ hnone).1.locator j = some (ℓ, (t.entries ℓ).length) := by simp
  rw [itemWeight_of_locator_some _ hloc]; simp [insertItem]

lemma insertItem_itemWeight_ne {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (σ : ℕ) (hnone : t.locator j = none) {k : Fin n} (hne : k ≠ j) :
    (t.insertItem p j ℓ σ hnone).1.itemWeight k = t.itemWeight k := by
  have hloc : (t.insertItem p j ℓ σ hnone).1.locator k = t.locator k := by simp [hne]
  cases h : t.locator k with
  | none => rw [itemWeight_of_locator_none _ h, itemWeight_of_locator_none _ (hloc.trans h)]
  | some lp =>
    rcases lp with ⟨ℓ', p₀⟩
    rw [itemWeight_of_locator_some _ h, itemWeight_of_locator_some _ (hloc.trans h)]
    have hp₀ : p₀ < (t.entries ℓ').length := ((t.hloc k ℓ' p₀).mp h).1
    dsimp [insertItem]; split_ifs with hℓeq
    · subst hℓeq; simp [List.getElem_append_left hp₀]
    · rfl

lemma listSwapPop_hloc {N n : ℕ} (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (p₀ : ℕ) (h : t.locator j = some (ℓ, p₀))
    (j' : Fin n) (ℓ' : Fin N) (k : ℕ) :
    let hp₀ : p₀ < (t.entries ℓ).length := ((t.hloc j ℓ p₀).mp h).1
    let lastEntry := (t.entries ℓ)[(t.entries ℓ).length - 1]'(
      Nat.sub_lt (Nat.zero_lt_of_lt hp₀) Nat.one_pos)
    (if j' = j then none else if j' = lastEntry.2 then some (ℓ, p₀) else t.locator j') =
        some (ℓ', k) ↔
      ∃ hk : k < (if ℓ' = ℓ then listSwapPop (t.entries ℓ) p₀ hp₀ else t.entries ℓ').length,
        (if ℓ' = ℓ then listSwapPop (t.entries ℓ) p₀ hp₀ else t.entries ℓ')[k].2 = j' := by
  dsimp only
  set hp₀ : p₀ < (t.entries ℓ).length := ((t.hloc j ℓ p₀).mp h).1
  set lastIdx := (t.entries ℓ).length - 1
  have hlast : lastIdx < (t.entries ℓ).length := Nat.sub_lt (Nat.zero_lt_of_lt hp₀) Nat.one_pos
  set lastEntry := (t.entries ℓ)[lastIdx]'hlast
  have hlast_loc : t.locator lastEntry.2 = some (ℓ, lastIdx) :=
    (t.hloc lastEntry.2 ℓ lastIdx).mpr ⟨hlast, rfl⟩
  have hj_val : ((t.entries ℓ)[p₀]'hp₀).2 = j := ((t.hloc j ℓ p₀).mp h).2
  by_cases hjj : j' = j
  · subst hjj; simp only [↓reduceIte, reduceCtorEq, false_iff, not_exists]; intro hk hval
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      split_ifs at hk hval with hself
      · rw [listSwapPop_getElem] at hval; split_ifs at hval with hpk
        · rw [hval, h] at hlast_loc
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hlast_loc
          rw [listSwapPop_length] at hk; omega
        · have hc := (t.hloc j' ℓ' k).mpr ⟨by rw [listSwapPop_length] at hk; omega, hval⟩
          rw [h] at hc; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hc; exact hpk hc
      · exact False.elim (hself rfl)
    · simp only [hℓ, ↓reduceIte] at hk hval
      have hc := (t.hloc j' ℓ' k).mpr ⟨hk, hval⟩
      rw [h] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc; exact hℓ hc.1.symm
  · simp only [hjj, ↓reduceIte]
    by_cases hjlast : j' = lastEntry.2
    · subst hjlast
      have hp₀_lt : p₀ < lastIdx := by
        by_contra hge
        have hveq : (t.entries ℓ)[p₀]'hp₀ = lastEntry := by
          dsimp [lastEntry]; congr 1; omega
        exact hjj (by rw [← hj_val, hveq])
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]; constructor
      · rintro ⟨rfl, rfl⟩; refine ⟨?_, ?_⟩
        · split_ifs with hself
          · rw [listSwapPop_length]; exact hp₀_lt
          · exact False.elim (hself rfl)
        · split_ifs with hself
          · rw [listSwapPop_getElem]; split_ifs with hpk
            · rfl
            · exact False.elim (hpk rfl)
          · exact False.elim (hself rfl)
      · rintro ⟨hk, hval⟩
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          split_ifs at hk hval with hself
          · rw [listSwapPop_getElem] at hval; split_ifs at hval with hpk
            · exact ⟨rfl, hpk⟩
            · have hc := (t.hloc lastEntry.2 ℓ' k).mpr
                ⟨by rw [listSwapPop_length] at hk; omega, hval⟩
              rw [hlast_loc] at hc; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hc
              rw [listSwapPop_length] at hk; omega
          · exact False.elim (hself rfl)
        · simp only [hℓ, ↓reduceIte] at hk hval
          have hc := (t.hloc lastEntry.2 ℓ' k).mpr ⟨hk, hval⟩
          rw [hlast_loc] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
          exact False.elim (hℓ hc.1.symm)
    · simp only [hjlast, ↓reduceIte]
      by_cases hℓ : ℓ' = ℓ
      · subst hℓ
        split_ifs with hself
        · rw [t.hloc j' ℓ' k]; constructor
          · rintro ⟨hk, hval⟩
            have hk1 : k ≠ lastIdx := fun heq => hjlast (by
              have hveq : (t.entries ℓ')[k]'hk = lastEntry := by dsimp [lastEntry]; subst heq; rfl
              rw [← hval, hveq])
            have hk2 : k ≠ p₀ := fun heq => hjj (by
              have hveq : (t.entries ℓ')[k]'hk = (t.entries ℓ')[p₀]'hp₀ := by subst heq; rfl
              rw [← hval, hveq, hj_val])
            refine ⟨by rw [listSwapPop_length]; omega, ?_⟩
            rw [listSwapPop_getElem]; simp only [hk2.symm, ↓reduceIte]; exact hval
          · rintro ⟨hk, hval⟩; rw [listSwapPop_getElem] at hval; split_ifs at hval with hpk
            · exact False.elim (hjlast hval.symm)
            · exact ⟨by rw [listSwapPop_length] at hk; omega, hval⟩
        · exact False.elim (hself rfl)
      · simp only [hℓ, ↓reduceIte]; exact t.hloc j' ℓ' k

/-- Swap-and-pop removal of item `j` known to lie at `(ℓ, p₀)`. -/
def deleteItemAt {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (ℓ : Fin N) (p₀ : ℕ) (h : t.locator j = some (ℓ, p₀)) :
    DynamicBucketTable N n × ℕ :=
  let hp₀ : p₀ < (t.entries ℓ).length := ((t.hloc j ℓ p₀).mp h).1
  let step := dynArrayStep p (t.bucketBuffer ℓ) .pop
  let lastEntry := (t.entries ℓ)[(t.entries ℓ).length - 1]'(
    Nat.sub_lt (Nat.zero_lt_of_lt hp₀) Nat.one_pos)
  (⟨fun ℓ' => if ℓ' = ℓ then listSwapPop (t.entries ℓ) p₀ hp₀ else t.entries ℓ',
    fun ℓ' => if ℓ' = ℓ then step.1.cap else t.cap ℓ',
    fun j' => if j' = j then none else if j' = lastEntry.2 then some (ℓ, p₀) else t.locator j',
    fun ℓ' => by split_ifs; { exact step.1.hcap }; exact t.hcap ℓ',
    fun ℓ' => by split_ifs; { rw [listSwapPop_length]; exact step.1.hle }; exact t.hle ℓ',
    listSwapPop_hloc t j ℓ p₀ h⟩, step.2)

/-- Swap-and-pop deletion of item `j` from its current level (no-op if `t.locator j = none`). -/
def deleteItem {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n) (j : Fin n) :
    DynamicBucketTable N n × ℕ :=
  match h : t.locator j with
  | none => (t, 0)
  | some (ℓ, p₀) => t.deleteItemAt p j ℓ p₀ h

/-- Unfolding formula for `DynamicBucketTable.deleteItem`. -/
theorem deleteItem_def {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) :
    t.deleteItem p j =
      match h : t.locator j with
      | none => (t, 0)
      | some (ℓ, p₀) => t.deleteItemAt p j ℓ p₀ h := by
  rfl

/-- Deleting an inactive item (`t.locator j = none`) is a no-op with `0` resize moves. -/
@[simp, grind =]
theorem deleteItem_of_locator_none {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    {j : Fin n} (h : t.locator j = none) :
    t.deleteItem p j = (t, 0) := by
  dsimp [deleteItem]; split
  · rfl
  · next h2 => rw [h] at h2; cases h2

lemma deleteItem_locator_self {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) : (t.deleteItem p j).1.locator j = none := by
  dsimp [deleteItem]; split
  · next h => exact h
  · simp [deleteItemAt]

private lemma multiLevelStep_eq_bucketBuffer {N n : ℕ} (p : DynArrayPolicy)
    (t t' : DynamicBucketTable N n) (ℓ : Fin N) (op : DynArrayOp) (m : ℕ)
    (hs : ∀ ℓ', (t'.entries ℓ').length =
      if ℓ' = ℓ then (dynArrayStep p (t.bucketBuffer ℓ) op).1.size else (t.entries ℓ').length)
    (hc : ∀ ℓ', t'.cap ℓ' =
      if ℓ' = ℓ then (dynArrayStep p (t.bucketBuffer ℓ) op).1.cap else t.cap ℓ')
    (hm : m = (dynArrayStep p (t.bucketBuffer ℓ) op).2) :
    multiLevelStep p t.bucketBuffer (ℓ, op) = (t'.bucketBuffer, m) := by
  refine Prod.ext ?_ hm.symm
  ext ℓ' : 2
  · dsimp [multiLevelStep, bucketBuffer]; rw [hs]; split_ifs <;> rfl
  · dsimp [multiLevelStep, bucketBuffer]; rw [hc]; split_ifs <;> rfl

lemma deleteItem_amortized_le {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) :
    ((t.deleteItem p j).2 : ℝ) +
      multiLevelPotential p.threshold (t.deleteItem p j).1.bucketBuffer -
      multiLevelPotential p.threshold t.bucketBuffer ≤ 2 * potentialScale p.threshold := by
  dsimp [deleteItem]; split
  · simp only [Nat.cast_zero, zero_add, sub_self]
    have h0 := potentialScale_pos p.threshold_nonneg p.threshold_lt_half; linarith
  · next ℓ p₀ h =>
    have hstep := multiLevelStep_amortized_le p t.bucketBuffer (ℓ, .pop)
    rw [multiLevelStep_eq_bucketBuffer p t (t.deleteItemAt p j ℓ p₀ h).1 ℓ .pop
      (t.deleteItemAt p j ℓ p₀ h).2
      (fun ℓ' => by
        dsimp [deleteItemAt, dynArrayStep, dynArrayNextSize, bucketBuffer]
        split_ifs <;> simp [listSwapPop_length])
      (fun ℓ' => rfl) rfl] at hstep
    exact hstep

/-- Logical update of item `j` to `newWeight`: delete any old entry, then insert if `some`. -/
def updateItem {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (newWeight : Option (Fin N × ℕ)) : DynamicBucketTable N n × ℕ :=
  let d := t.deleteItem p j
  match newWeight with
  | none => d
  | some (ℓ, σ) =>
    let ins := d.1.insertItem p j ℓ σ (t.deleteItem_locator_self p j)
    (ins.1, d.2 + ins.2)

theorem updateItem_amortized_le {N n : ℕ} (p : DynArrayPolicy) (t : DynamicBucketTable N n)
    (j : Fin n) (newWeight : Option (Fin N × ℕ)) :
    ((t.updateItem p j newWeight).2 : ℝ) +
      multiLevelPotential p.threshold (t.updateItem p j newWeight).1.bucketBuffer -
      multiLevelPotential p.threshold t.bucketBuffer ≤ 4 * potentialScale p.threshold := by
  have hd := t.deleteItem_amortized_le p j
  have hβ0 := potentialScale_pos p.threshold_nonneg p.threshold_lt_half
  dsimp [updateItem]; rcases newWeight with _ | ⟨ℓ, σ⟩
  · linarith
  · let d := t.deleteItem p j
    have hins := multiLevelStep_amortized_le p d.1.bucketBuffer (ℓ, .push)
    rw [multiLevelStep_eq_bucketBuffer p d.1
      (d.1.insertItem p j ℓ σ (t.deleteItem_locator_self p j)).1 ℓ .push
      (d.1.insertItem p j ℓ σ (t.deleteItem_locator_self p j)).2
      (fun ℓ' => by
        dsimp [insertItem, dynArrayStep, dynArrayNextSize, bucketBuffer]; split_ifs <;> simp)
      (fun ℓ' => rfl) rfl] at hins
    change (d.2 + (d.1.insertItem p j ℓ σ (t.deleteItem_locator_self p j)).2 : ℕ) +
      multiLevelPotential p.threshold
        (d.1.insertItem p j ℓ σ (t.deleteItem_locator_self p j)).1.bucketBuffer -
      multiLevelPotential p.threshold t.bucketBuffer ≤ 4 * potentialScale p.threshold
    push_cast; linarith

/-- Apply a sequence of logical item updates `(j, newWeight)` to a `DynamicBucketTable`. -/
def applyUpdates {N n : ℕ} (p : DynArrayPolicy) :
    DynamicBucketTable N n → List (Fin n × Option (Fin N × ℕ)) → DynamicBucketTable N n × ℕ
  | t, [] => (t, 0)
  | t, (j, w) :: us =>
      let s := t.updateItem p j w; let rest := applyUpdates p s.1 us; (rest.1, s.2 + rest.2)

/-- Amortized resize-move bound over `U` logical item updates on a `DynamicBucketTable`. -/
theorem updateSeq_moves_le {N n : ℕ} (p : DynArrayPolicy) (t₀ : DynamicBucketTable N n)
    (updates : List (Fin n × Option (Fin N × ℕ))) :
    ((applyUpdates p t₀ updates).2 : ℝ) ≤
      multiLevelPotential p.threshold t₀.bucketBuffer +
        (4 / (1 - 2 * p.threshold)) * (updates.length : ℝ) := by
  have hpot :
      ((applyUpdates p t₀ updates).2 : ℝ) +
        multiLevelPotential p.threshold (applyUpdates p t₀ updates).1.bucketBuffer ≤
        multiLevelPotential p.threshold t₀.bucketBuffer +
          4 * potentialScale p.threshold * (updates.length : ℝ) := by
    induction updates generalizing t₀ with
    | nil => simp [applyUpdates]
    | cons u us ih =>
      rcases u with ⟨j, w⟩; simp only [applyUpdates, List.length_cons]
      have hstep := t₀.updateItem_amortized_le p j w
      have hrest := ih (t₀.updateItem p j w).1; push_cast; linarith
  have hnonneg := multiLevelPotential_nonneg p.threshold_nonneg p.threshold_lt_half
    (applyUpdates p t₀ updates).1.bucketBuffer
  rw [← show 4 * potentialScale p.threshold = 4 / (1 - 2 * p.threshold) by
    dsimp [potentialScale]; ring]
  linarith

/-- Single-pass construction helper over a duplicate-free list of inactive item indices. -/
def ofWeightsAux {N n : ℕ} (p : DynArrayPolicy) (weights : Fin n → Option (Fin N × ℕ)) :
    (js : List (Fin n)) → js.Nodup → (t : DynamicBucketTable N n) →
    (∀ j ∈ js, t.locator j = none) → DynamicBucketTable N n × ℕ
  | [], _, t, _ => (t, 0)
  | j :: js, hnd, t, hnone =>
      let hnd' := List.nodup_cons.mp hnd
      let s := match h : weights j with
        | none => (t, 0)
        | some (ℓ, σ) => t.insertItem p j ℓ σ (hnone j (by simp))
      let rest := ofWeightsAux p weights js hnd'.2 s.1 (fun k hk => by
        have hkj : k ≠ j := fun heq => hnd'.1 (heq ▸ hk)
        dsimp [s]; split
        · exact hnone k (by simp [hk])
        · simp [hkj, hnone k (by simp [hk])])
      (rest.1, s.2 + rest.2)

/-- Construct a `DynamicBucketTable N n` in $O(n)$ operations by scanning an input vector
`weights : Fin n → Option (Fin N × ℕ)` once and inserting each active weight. -/
def ofWeights {N n : ℕ} (p : DynArrayPolicy) (weights : Fin n → Option (Fin N × ℕ)) :
    DynamicBucketTable N n × ℕ :=
  ofWeightsAux p weights (List.finRange n) (List.nodup_finRange n) (empty N n) (fun _ _ => rfl)

private lemma ofWeightsAux_props {N n : ℕ} (p : DynArrayPolicy)
    (weights : Fin n → Option (Fin N × ℕ)) (js : List (Fin n)) (hnd : js.Nodup)
    (t : DynamicBucketTable N n) (hnone : ∀ j ∈ js, t.locator j = none) :
    (∀ k : Fin n, (k ∈ js → (ofWeightsAux p weights js hnd t hnone).1.itemWeight k = weights k) ∧
        (k ∉ js → (ofWeightsAux p weights js hnd t hnone).1.itemWeight k = t.itemWeight k)) ∧
      ((ofWeightsAux p weights js hnd t hnone).2 : ℝ) +
        multiLevelPotential p.threshold (ofWeightsAux p weights js hnd t hnone).1.bucketBuffer ≤
        multiLevelPotential p.threshold t.bucketBuffer +
          2 * potentialScale p.threshold * (js.length : ℝ) ∧
      (∀ ℓ : Fin N, ∃ ops_ℓ : List DynArrayOp,
        (ofWeightsAux p weights js hnd t hnone).1.bucketBuffer ℓ =
          (dynArrayRun p (t.bucketBuffer ℓ) ops_ℓ).1) := by
  induction js generalizing t with
  | nil => exact ⟨fun _ => ⟨by simp, fun _ => rfl⟩, by simp [ofWeightsAux],
      fun ℓ => ⟨[], by simp [ofWeightsAux, dynArrayRun]⟩⟩
  | cons j js ih =>
    have hnd' := List.nodup_cons.mp hnd
    let s := match h : weights j with
      | none => (t, 0)
      | some (ℓ, σ) => t.insertItem p j ℓ σ (hnone j (by simp))
    have hs_self : s.1.itemWeight j = weights j := by
      dsimp [s]; split
      · next hw => rw [hw]; exact itemWeight_of_locator_none _ (hnone j (by simp))
      · next ℓ σ hw => rw [hw]; exact t.insertItem_itemWeight_self p j ℓ σ _
    have hs_ne : ∀ {k : Fin n}, k ≠ j → s.1.itemWeight k = t.itemWeight k := by
      intro k hkj; dsimp [s]; split; · rfl
      · next ℓ σ _ => exact t.insertItem_itemWeight_ne p j ℓ σ _ hkj
    rcases ih hnd'.2 s.1 _ with ⟨ih_w, ih_pot, ih_run⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k; simp only [ofWeightsAux, List.mem_cons]; refine ⟨?_, ?_⟩
      · rintro (rfl | hk); { rw [(ih_w k).2 hnd'.1]; exact hs_self }; exact (ih_w k).1 hk
      · intro hnot
        rw [(ih_w k).2 (fun hmem => hnot (Or.inr hmem))]
        exact hs_ne (fun heq => hnot (Or.inl heq))
    · simp only [ofWeightsAux, List.length_cons]
      have hstep : (s.2 : ℝ) + multiLevelPotential p.threshold s.1.bucketBuffer -
          multiLevelPotential p.threshold t.bucketBuffer ≤ 2 * potentialScale p.threshold := by
        dsimp [s]; split
        · simp only [Nat.cast_zero, zero_add, sub_self]
          have h0 := potentialScale_pos p.threshold_nonneg p.threshold_lt_half; linarith
        · next ℓ σ _ =>
          have hins := multiLevelStep_amortized_le p t.bucketBuffer (ℓ, .push)
          rw [multiLevelStep_eq_bucketBuffer p t (t.insertItem p j ℓ σ (hnone j (by simp))).1 ℓ
            .push (t.insertItem p j ℓ σ (hnone j (by simp))).2
            (fun ℓ' => by
              dsimp [insertItem, dynArrayStep, dynArrayNextSize, bucketBuffer]; split_ifs <;> simp)
            (fun ℓ' => rfl) rfl] at hins
          exact hins
      push_cast; linarith
    · intro ℓ; rcases ih_run ℓ with ⟨ops_ℓ, hops⟩; simp only [ofWeightsAux]; rw [hops]
      dsimp [s]; split
      · exact ⟨ops_ℓ, rfl⟩
      · next ℓ₀ σ₀ _ =>
        by_cases hℓ : ℓ = ℓ₀
        · refine ⟨.push :: ops_ℓ, ?_⟩
          have hb : (t.insertItem p j ℓ₀ σ₀ (hnone j (by simp))).1.bucketBuffer ℓ =
              (dynArrayStep p (t.bucketBuffer ℓ) .push).1 := by
            ext : 1
            · simp [insertItem, bucketBuffer, dynArrayStep, dynArrayNextSize, hℓ]
            · simp [insertItem, bucketBuffer, dynArrayStep, dynArrayNextCap, hℓ]; rfl
          simp only [dynArrayRun_cons, hb]
        · refine ⟨ops_ℓ, ?_⟩
          have hb : (t.insertItem p j ℓ₀ σ₀ (hnone j (by simp))).1.bucketBuffer ℓ =
              t.bucketBuffer ℓ := by ext : 1 <;> simp [insertItem, bucketBuffer, hℓ]
          simp only [hb]

/-- Construction from `weights` faithfully represents every item's weight. -/
theorem ofWeights_itemWeight {N n : ℕ} (p : DynArrayPolicy)
    (weights : Fin n → Option (Fin N × ℕ)) (j : Fin n) :
    (ofWeights p weights).1.itemWeight j = weights j :=
  ((ofWeightsAux_props p weights _ _ _ _).1 j).1 (List.mem_finRange j)

/-- Construction from an `n`-element weight vector incurs at most `((N : ℝ) + 2 * n) / (1 - 2 * t)`
resizing element moves. -/
theorem ofWeights_moves_le {N n : ℕ} (p : DynArrayPolicy)
    (weights : Fin n → Option (Fin N × ℕ)) :
    ((ofWeights p weights).2 : ℝ) ≤ ((N : ℝ) + 2 * (n : ℝ)) / (1 - 2 * p.threshold) := by
  have hpot := (ofWeightsAux_props p weights (List.finRange n) (List.nodup_finRange n)
    (empty N n) (fun _ _ => rfl)).2.1
  simp only [List.length_finRange] at hpot
  rw [show (empty N n).bucketBuffer = fun _ : Fin N => DynArrayBuffer.empty by ext ℓ <;> rfl,
      multiLevelPotential_empty] at hpot
  have hnonneg := multiLevelPotential_nonneg p.threshold_nonneg p.threshold_lt_half
    (ofWeights p weights).1.bucketBuffer
  rw [← show (N : ℝ) * potentialScale p.threshold + 2 * potentialScale p.threshold * (n : ℝ) =
    ((N : ℝ) + 2 * (n : ℝ)) / (1 - 2 * p.threshold) by dsimp [potentialScale]; ring]
  dsimp [ofWeights] at hnonneg ⊢; linarith

/-- Under an eager policy with `0 < p.threshold`, constructing a `DynamicBucketTable` from an
`n`-element input vector produces total reserved capacity `≤ N + ⌈1 / p.threshold⌉₊ * n`. -/
theorem ofWeights_totalCap_le {N n : ℕ} (p : DynArrayPolicy) (hp : p.IsEager)
    (ht : 0 < p.threshold) (weights : Fin n → Option (Fin N × ℕ)) :
    ∑ ℓ : Fin N, (ofWeights p weights).1.cap ℓ ≤ N + Nat.ceil (1 / p.threshold) * n := by
  apply totalCap_le_of_bound; intro ℓ
  rcases (ofWeightsAux_props p weights (List.finRange n) (List.nodup_finRange n)
    (empty N n) (fun _ _ => rfl)).2.2 ℓ with ⟨ops_ℓ, hops⟩
  rw [show (empty N n).bucketBuffer ℓ = DynArrayBuffer.empty by ext <;> rfl] at hops
  rw [show (ofWeights p weights).1.cap ℓ = (dynArrayRun p .empty ops_ℓ).1.cap by
        have := congrArg DynArrayBuffer.cap hops; simpa [ofWeights, bucketBuffer] using this,
      show ((ofWeights p weights).1.entries ℓ).length = (dynArrayRun p .empty ops_ℓ).1.size by
        have := congrArg DynArrayBuffer.size hops; simpa [ofWeights, bucketBuffer] using this]
  exact dynArrayRun_empty_nat_capacity_le p hp ht ops_ℓ

/-- Under `DynArrayPolicy.quarter` (`t = 1 / 4`), constructing a `DynamicBucketTable` from an
`n`-element input vector yields total capacity `≤ N + 4 * n`. -/
theorem ofWeights_quarter_totalCap_le {N n : ℕ} (weights : Fin n → Option (Fin N × ℕ)) :
    ∑ ℓ : Fin N, (ofWeights .quarter weights).1.cap ℓ ≤ N + 4 * n := by
  have h := ofWeights_totalCap_le .quarter DynArrayPolicy.quarter_isEager (by simp) weights
  rw [show Nat.ceil (1 / DynArrayPolicy.quarter.threshold) = 4 by
    simp only [DynArrayPolicy.quarter_threshold]; norm_num] at h
  exact h

end DynamicBucketTable

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for geometric resizing under `DynArrayPolicy.quarter` (`t = 1/4`):
a 10-operation mixed `push`/`pop` sequence starting from `DynArrayBuffer.empty` exercises three
capacity doublings (`1 → 2 → 4 → 8`) and three capacity shrinks (`8 → 4 → 2 → 1`), incurs `10`
total resize moves (`0 < 10 ≤ 2 + 4 * 10`), and maintains `cap ≤ max 1 (4 * size)`. -/
theorem exists_dynArray_amortized_witness :
    ∃ ops : List DynArrayOp,
      ops.length = 10 ∧
      0 < (dynArrayRun .quarter .empty ops).2 ∧
      (dynArrayRun .quarter .empty ops).2 ≤ 2 + 4 * ops.length ∧
      (dynArrayRun .quarter .empty ops).1 = .empty ∧
      (dynArrayRun .quarter .empty ops).1.cap ≤
        max 1 (4 * (dynArrayRun .quarter .empty ops).1.size) := by
  have hq_t : ∀ a b : ℕ, (a : ℝ) ≤ (1 / 4) * (b : ℝ) →
      DynArrayPolicy.quarter.shouldShrink a b = true := fun a b h =>
    (DynArrayPolicy.quarter_isEager.shouldShrink_eq_true_iff a b).mpr (by simpa using h)
  have hq_f : ∀ a b : ℕ, ¬ ((a : ℝ) ≤ (1 / 4) * (b : ℝ)) →
      DynArrayPolicy.quarter.shouldShrink a b = false := fun a b h => by
    cases hb : DynArrayPolicy.quarter.shouldShrink a b with
    | false => rfl
    | true => exact False.elim (h (by simpa using DynArrayPolicy.quarter.shouldShrink_le a b hb))
  have hq0 := hq_t 0 2 (by norm_num); have hq1 := hq_t 1 4 (by norm_num)
  have hq2 := hq_t 2 8 (by norm_num); have hq3 := hq_f 3 8 (by norm_num)
  have hq4 := hq_f 4 8 (by norm_num)
  refine ⟨[.push, .push, .push, .push, .push, .pop, .pop, .pop, .pop, .pop], rfl, ?_,
    dynArrayRun_quarter_empty_moves_le _, ?_, dynArrayRun_quarter_empty_cap_le _⟩
  · simp [dynArrayRun, dynArrayStep, dynArrayNextSize, dynArrayNextCap, dynArrayStepMoves,
      DynArrayBuffer.empty, hq0, hq1, hq2, hq3, hq4]
  · ext <;> simp [dynArrayRun, dynArrayStep, dynArrayNextSize, dynArrayNextCap,
      DynArrayBuffer.empty, hq0, hq1, hq2, hq3, hq4]

/-- Concrete non-vacuity witness for `DynamicBucketTable.ofWeights`: building a 2-level, 3-item
bucket table under `DynArrayPolicy.quarter` faithfully stores all weights and satisfies the
amortized resize-move and total-capacity bounds. -/
theorem exists_dynamicBucketTable_witness :
    let w : Fin 3 → Option (Fin 2 × ℕ) :=
      fun j => if j = 0 then some (0, 5) else if j = 1 then none else some (1, 9)
    let res := DynamicBucketTable.ofWeights .quarter w
    (∀ j : Fin 3, res.1.itemWeight j = w j) ∧
      res.1.activeItemCount = 2 ∧
      ((res.2 : ℝ) ≤ (2 + 2 * 3) / (1 - 2 * DynArrayPolicy.quarter.threshold)) ∧
      (∑ ℓ : Fin 2, res.1.cap ℓ ≤ 2 + 4 * 3) := by
  dsimp only
  let w : Fin 3 → Option (Fin 2 × ℕ) :=
    fun j => if j = 0 then some (0, 5) else if j = 1 then none else some (1, 9)
  have hw := DynamicBucketTable.ofWeights_itemWeight .quarter w
  refine ⟨hw, ?_, DynamicBucketTable.ofWeights_moves_le .quarter w,
    DynamicBucketTable.ofWeights_quarter_totalCap_le w⟩
  rw [DynamicBucketTable.activeItemCount_eq_filter_itemWeight]; simp only [hw, w]; decide

end Papers.arxiv_2506_14062
