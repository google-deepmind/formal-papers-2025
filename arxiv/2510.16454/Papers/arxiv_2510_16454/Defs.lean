module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Kucherov, Yakov Nekrich, "Online
   computation of normalized substring complexity", arXiv:2510.16454,
   https://arxiv.org/abs/2510.16454. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Normalized Substring Complexity

This module defines the fundamental string-combinatorial quantities studied by Kucherov and Nekrich
for the online computation of normalized substring complexity: the substring complexity function
$c_w[k]$, the normalized substring complexity $\delta(w)$, special factors, the unique-suffix length
$\alpha(w)$, the right-special threshold $\beta(w)$, and the interval borders $L(w)$ and $R(w)$.

## Main definitions

* `Papers.«arxiv-2510.16454».substrAt`: contiguous substring `w[i..i+k-1]`.
* `Papers.«arxiv-2510.16454».substrSet`: finite set of distinct length-`k` substrings of `w`.
* `Papers.«arxiv-2510.16454».substrCount`: substring complexity $c_w[k]$.
* `Papers.«arxiv-2510.16454».normSubstrComplexity`: normalized substring complexity $\delta(w)$.
* `Papers.«arxiv-2510.16454».IsMaxComplexityLen`: argmax length $\widetilde{k}_w$ achieving
  $\delta(w)$.
* `Papers.«arxiv-2510.16454».rightExts`, `Papers.«arxiv-2510.16454».leftExts`,
  `Papers.«arxiv-2510.16454».IsRightSpecial`, `Papers.«arxiv-2510.16454».IsLeftSpecial`,
  `Papers.«arxiv-2510.16454».IsBispecial`: right/left extensions and special factors.
* `Papers.«arxiv-2510.16454».alpha`, `Papers.«arxiv-2510.16454».beta`: $\alpha(w)$ and $\beta(w)$.
* `Papers.«arxiv-2510.16454».leftBorder`, `Papers.«arxiv-2510.16454».rightBorder`: interval
  borders $L$ and $R = \max(\alpha, \beta)$ of Theorem 1.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

variable {α : Type*}

/-- The contiguous substring of `w` of length up to `k` starting at 0-based index `i`. -/
@[expose] def substrAt (w : List α) (i k : ℕ) : List α :=
  (w.drop i).take k

/-- The finite set of all distinct contiguous substrings of `w` of length `k`. -/
@[expose] def substrSet [DecidableEq α] (w : List α) (k : ℕ) : Finset (List α) :=
  (Finset.range (w.length + 1 - k)).image (fun i => substrAt w i k)

/-- The substring complexity function $c_w[k]$: number of distinct length-`k` substrings of `w`. -/
@[expose] def substrCount [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  (substrSet w k).card

/-- The normalized substring complexity $\delta(w) = \max_{1 \le k \le |w|} c_w[k] / k$, with
$\delta(\varepsilon) = 0$ for the empty word. -/
noncomputable def normSubstrComplexity [DecidableEq α] (w : List α) : ℝ :=
  if h : 1 ≤ w.length then
    (Finset.Icc 1 w.length).sup' (Finset.nonempty_Icc.mpr h)
      (fun k => (substrCount w k : ℝ) / (k : ℝ))
  else 0

/-- Predicate expressing that `k` attains the normalized substring complexity $\delta(w)$
(i.e. $k = \widetilde{k}_w$). -/
@[expose] def IsMaxComplexityLen [DecidableEq α] (w : List α) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ w.length ∧ (substrCount w k : ℝ) / (k : ℝ) = normSubstrComplexity w

/-- The set of letters `a` immediately following an occurrence of `u` inside `w`. -/
@[expose] def rightExts [DecidableEq α] (w u : List α) : Finset α :=
  (Finset.univ.filter (fun i : Fin w.length =>
    u.length ≤ i.val ∧ substrAt w (i.val - u.length) u.length = u)).image (fun i => w[i])

/-- The set of letters `a` immediately preceding an occurrence of `u` inside `w`. -/
@[expose] def leftExts [DecidableEq α] (w u : List α) : Finset α :=
  (Finset.univ.filter (fun i : Fin w.length =>
    i.val + 1 + u.length ≤ w.length ∧ substrAt w (i.val + 1) u.length = u)).image (fun i => w[i])

/-- A substring `u` is right-special in `w` if it has at least two distinct right extensions. -/
@[expose] def IsRightSpecial [DecidableEq α] (w u : List α) : Prop :=
  2 ≤ (rightExts w u).card

/-- A substring `u` is left-special in `w` if it has at least two distinct left extensions. -/
@[expose] def IsLeftSpecial [DecidableEq α] (w u : List α) : Prop :=
  2 ≤ (leftExts w u).card

/-- A substring `u` is bispecial in `w` if it is both left-special and right-special. -/
@[expose] def IsBispecial [DecidableEq α] (w u : List α) : Prop :=
  IsLeftSpecial w u ∧ IsRightSpecial w u

instance instDecidableIsRightSpecial [DecidableEq α] (w u : List α) :
    Decidable (IsRightSpecial w u) :=
  inferInstanceAs (Decidable (2 ≤ (rightExts w u).card))

instance instDecidableIsLeftSpecial [DecidableEq α] (w u : List α) :
    Decidable (IsLeftSpecial w u) :=
  inferInstanceAs (Decidable (2 ≤ (leftExts w u).card))

instance instDecidableIsBispecial [DecidableEq α] (w u : List α) :
    Decidable (IsBispecial w u) :=
  inferInstanceAs (Decidable (IsLeftSpecial w u ∧ IsRightSpecial w u))

private lemma substrSet_take_pred_self_empty [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    substrSet (w.take (w.length - 1)) w.length = ∅ := by
  unfold substrSet
  have hlen : (w.take (w.length - 1)).length + 1 - w.length = 0 := by
    rw [List.length_take]
    omega
  rw [hlen, Finset.range_zero, Finset.image_empty]

lemma alpha_candidates_nonempty [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    ((Finset.Icc 1 w.length).filter (fun k =>
      w.drop (w.length - k) ∉ substrSet (w.take (w.length - 1)) k)).Nonempty := by
  refine ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw, le_rfl⟩, ?_⟩⟩
  rw [substrSet_take_pred_self_empty w hw]
  simp

/-- $\alpha(w)$: the length of the shortest non-empty suffix of `w` that occurs only once in `w`
(equivalently, does not occur in `w.take (w.length - 1)`), and `0` when `w` is empty. -/
@[expose] def alpha [DecidableEq α] (w : List α) : ℕ :=
  if hw : 1 ≤ w.length then
    ((Finset.Icc 1 w.length).filter (fun k =>
      w.drop (w.length - k) ∉ substrSet (w.take (w.length - 1)) k)).min'
      (alpha_candidates_nonempty w hw)
  else 0

private lemma rightExts_len_eq_empty [DecidableEq α] (w u : List α) (hu : u.length = w.length) :
    rightExts w u = ∅ := by
  unfold rightExts
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi _
  omega

lemma beta_candidates_nonempty [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    ((Finset.Icc 1 w.length).filter (fun k =>
      ∀ u ∈ substrSet w k, ¬ IsRightSpecial w u)).Nonempty := by
  refine ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw, le_rfl⟩, ?_⟩⟩
  intro u hu hsp
  have hulen : u.length = w.length := by
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    simp only [substrAt, List.length_take, List.length_drop]
    omega
  rw [IsRightSpecial, rightExts_len_eq_empty w u hulen, Finset.card_empty] at hsp
  omega

/-- $\beta(w)$: the smallest positive integer $k \ge 1$ such that `w` has no right-special
substring of length `k`, and `0` when `w` is empty. -/
@[expose] def beta [DecidableEq α] (w : List α) : ℕ :=
  if hw : 1 ≤ w.length then
    ((Finset.Icc 1 w.length).filter (fun k =>
      ∀ u ∈ substrSet w k, ¬ IsRightSpecial w u)).min'
      (beta_candidates_nonempty w hw)
  else 0

/-- The right interval border $R(w) = \max(\alpha(w), \beta(w))$ of Theorem 1. -/
@[expose] def rightBorder [DecidableEq α] (w : List α) : ℕ :=
  max (alpha w) (beta w)

lemma rightBorder_pos [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    1 ≤ rightBorder w := by
  unfold rightBorder
  have ha : 1 ≤ alpha w := by
    simp only [alpha, hw, ↓reduceDIte]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.min'_mem _ (alpha_candidates_nonempty w hw))).1).1
  exact le_trans ha (le_max_left _ _)

lemma leftBorder_candidates_nonempty [DecidableEq α] (w : List α) (hw : 1 ≤ w.length) :
    ((Finset.Icc 1 (rightBorder w)).filter (fun k =>
      substrCount w k = substrCount w (rightBorder w))).Nonempty :=
  ⟨rightBorder w, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨rightBorder_pos hw, le_rfl⟩, rfl⟩⟩

/-- The left interval border $L(w)$ of Theorem 1: the smallest `k ∈ [1..R(w)]` attaining
`substrCount w (rightBorder w)` (and `0` when `w` is empty). -/
@[expose] def leftBorder [DecidableEq α] (w : List α) : ℕ :=
  if hw : 1 ≤ w.length then
    ((Finset.Icc 1 (rightBorder w)).filter (fun k =>
      substrCount w k = substrCount w (rightBorder w))).min'
      (leftBorder_candidates_nonempty w hw)
  else 0

/-- $\alpha_i = \alpha(w[1..i])$, the unique-suffix length of the length-`i` prefix of `w`. -/
@[expose] def prefixAlpha [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  alpha (w.take i)

/-- $L_i = L(w[1..i])$, the left border of the length-`i` prefix of `w`. -/
@[expose] def prefixLeftBorder [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  leftBorder (w.take i)

/-- $R_i = R(w[1..i])$, the right border of the length-`i` prefix of `w`. -/
@[expose] def prefixRightBorder [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  rightBorder (w.take i)

lemma substrCount_eq_card [DecidableEq α] (w : List α) (k : ℕ) :
    substrCount w k = (substrSet w k).card := rfl

lemma isRightSpecial_iff [DecidableEq α] {w u : List α} :
    IsRightSpecial w u ↔ 2 ≤ (rightExts w u).card := Iff.rfl

lemma alpha_nil [DecidableEq α] : alpha ([] : List α) = 0 := by simp [alpha]

lemma rightBorder_eq_max [DecidableEq α] (w : List α) :
    rightBorder w = max (alpha w) (beta w) := rfl

lemma prefixAlpha_eq_alpha_take [DecidableEq α] (w : List α) (i : ℕ) :
    prefixAlpha w i = alpha (w.take i) := rfl

lemma prefixAlpha_zero [DecidableEq α] (w : List α) :
    prefixAlpha w 0 = 0 := by simp [prefixAlpha, alpha]

lemma substrAt_take_le {w : List α} {i k m : ℕ} (h : m ≤ k) :
    (substrAt w i k).take m = substrAt w i m := by
  simp only [substrAt, List.take_take]
  congr 1; omega

/-! ### Basic API for `substrAt`, `substrSet`, and `substrCount` -/

lemma length_substrAt {w : List α} {i k : ℕ} (h : i + k ≤ w.length) :
    (substrAt w i k).length = k := by
  simp only [substrAt, List.length_take, List.length_drop]
  omega

lemma substrAt_getElem {w : List α} {i k j : ℕ} (hj : j < k) (hik : i + k ≤ w.length) :
    (substrAt w i k)[j]'(by rw [length_substrAt hik]; exact hj) = w[i + j]'(by omega) := by
  simp [substrAt]

lemma substrAt_take_eq {w : List α} {m i k : ℕ} (h : i + k ≤ m) :
    substrAt (w.take m) i k = substrAt w i k := by
  simp only [substrAt, List.drop_take, List.take_take]
  congr 1
  omega

lemma substrAt_append_left {w v : List α} {i k : ℕ} (h : i + k ≤ w.length) :
    substrAt (w ++ v) i k = substrAt w i k := by
  simp only [substrAt]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

lemma substrAt_succ_eq_append {w : List α} {i k : ℕ} (h : i + k < w.length) :
    substrAt w i (k + 1) = substrAt w i k ++ [w[i + k]'h] := by
  apply List.ext_getElem
  · rw [length_substrAt (by omega), List.length_append, length_substrAt (by omega)]
    simp
  · intro j hj₁ hj₂
    rw [length_substrAt (by omega)] at hj₁
    rw [substrAt_getElem hj₁ (by omega)]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by rw [length_substrAt (by omega)]; exact hjk)]
      rw [substrAt_getElem hjk (by omega)]
    · have hj_eq : j = k := by omega
      subst hj_eq
      have hlen : (substrAt w i j).length = j := length_substrAt (by omega)
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

lemma substrAt_succ_eq_cons {w : List α} {i k : ℕ} (h : i + 1 + k ≤ w.length) :
    substrAt w i (k + 1) = w[i]'(by omega) :: substrAt w (i + 1) k := by
  apply List.ext_getElem
  · rw [length_substrAt (by omega), List.length_cons, length_substrAt (by omega)]
  · intro j hj₁ hj₂
    rw [length_substrAt (by omega)] at hj₁
    rw [substrAt_getElem hj₁ (by omega)]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.getElem_cons_succ]
      rw [substrAt_getElem (by omega) (by omega)]
      congr 1
      omega

lemma substrAt_suffix {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    substrAt w (w.length - k) k = w.drop (w.length - k) := by
  simp only [substrAt]
  rw [List.take_of_length_le]
  rw [List.length_drop]
  omega

lemma mem_substrSet_iff [DecidableEq α] {w u : List α} {k : ℕ} :
    u ∈ substrSet w k ↔ ∃ i, i + k ≤ w.length ∧ substrAt w i k = u := by
  unfold substrSet
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

lemma length_of_mem_substrSet [DecidableEq α] {w u : List α} {k : ℕ} (hu : u ∈ substrSet w k) :
    u.length = k := by
  rcases mem_substrSet_iff.mp hu with ⟨i, hi, rfl⟩
  exact length_substrAt hi

lemma substrSet_zero [DecidableEq α] (w : List α) :
    substrSet w 0 = {[]} := by
  ext u
  rw [mem_substrSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    simp [substrAt]
  · rintro rfl
    exact ⟨0, Nat.zero_le _, by simp [substrAt]⟩

lemma substrCount_zero [DecidableEq α] (w : List α) :
    substrCount w 0 = 1 := by
  simp [substrCount, substrSet_zero]

lemma substrSet_length [DecidableEq α] (w : List α) :
    substrSet w w.length = {w} := by
  ext u
  rw [mem_substrSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp [substrAt]
  · rintro rfl
    exact ⟨0, by omega, by simp [substrAt]⟩

lemma substrCount_length [DecidableEq α] (w : List α) :
    substrCount w w.length = 1 := by
  simp [substrCount, substrSet_length]

lemma substrSet_of_gt [DecidableEq α] {w : List α} {k : ℕ} (hk : w.length < k) :
    substrSet w k = ∅ := by
  ext u
  rw [mem_substrSet_iff]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  omega

lemma substrCount_of_gt [DecidableEq α] {w : List α} {k : ℕ} (hk : w.length < k) :
    substrCount w k = 0 := by
  simp [substrCount, substrSet_of_gt hk]

lemma substrCount_pos [DecidableEq α] {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    1 ≤ substrCount w k := by
  unfold substrCount
  exact Finset.card_pos.mpr ⟨substrAt w 0 k, mem_substrSet_iff.mpr ⟨0, by omega, rfl⟩⟩

lemma substrCount_le_sub_add_one [DecidableEq α] (w : List α) (k : ℕ) :
    substrCount w k ≤ w.length + 1 - k := by
  unfold substrCount substrSet
  exact (Finset.card_image_le).trans (by simp)

lemma substrCount_le_length [DecidableEq α] {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    substrCount w k ≤ w.length := by
  have h := substrCount_le_sub_add_one w k
  omega

lemma substrCount_le_card_pow [DecidableEq α] [Fintype α] (w : List α) (k : ℕ) :
    substrCount w k ≤ (Fintype.card α) ^ k := by
  unfold substrCount
  let toVec : List α → Option (Fin k → α) := fun u =>
    if h : u.length = k then some (fun j => u[j.val]'(by omega)) else none
  have hinj : Set.InjOn toVec (substrSet w k : Set (List α)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hl₁ : u₁.length = k := length_of_mem_substrSet hu₁
    have hl₂ : u₂.length = k := length_of_mem_substrSet hu₂
    simp only [toVec, hl₁, hl₂, ↓reduceDIte, Option.some.injEq] at heq
    apply List.ext_getElem (by omega)
    intro j hj₁ hj₂
    have := congrFun heq ⟨j, by omega⟩
    exact this
  have hsub : (substrSet w k).image toVec ⊆ Finset.univ.image (some : (Fin k → α) → _) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hl : u.length = k := length_of_mem_substrSet hu
    simp only [toVec, hl, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun j => u[j.val]'(by omega), rfl⟩
  calc
    (substrSet w k).card = ((substrSet w k).image toVec).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.image (some : (Fin k → α) → _)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → α)).card := Finset.card_image_le
    _ = (Fintype.card α) ^ k := by simp

lemma substrSet_take_subset [DecidableEq α] (w : List α) {m : ℕ} (k : ℕ) :
    substrSet (w.take m) k ⊆ substrSet w k := by
  intro u hu
  rcases mem_substrSet_iff.mp hu with ⟨i, hi, rfl⟩
  have hm : i + k ≤ min m w.length := by rwa [List.length_take] at hi
  refine mem_substrSet_iff.mpr ⟨i, le_trans hm (min_le_right _ _), ?_⟩
  exact (substrAt_take_eq (le_trans hm (min_le_left _ _))).symm

lemma substrSet_append_eq [DecidableEq α] (w : List α) (a : α) {k : ℕ}
    (hkl : k ≤ w.length + 1) :
    substrSet (w ++ [a]) k = insert ((w ++ [a]).drop (w.length + 1 - k)) (substrSet w k) := by
  ext u
  rw [Finset.mem_insert, mem_substrSet_iff, mem_substrSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + k ≤ w.length
    · right
      exact ⟨i, hlt, (substrAt_append_left hlt).symm⟩
    · left
      have hieq : i = w.length + 1 - k := by omega
      subst hieq
      simpa [List.length_append, List.length_singleton] using
        substrAt_suffix (w := w ++ [a]) (k := k) (by simpa using hkl)
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · refine ⟨w.length + 1 - k, by simp; omega, ?_⟩
      simpa [List.length_append, List.length_singleton] using
        substrAt_suffix (w := w ++ [a]) (k := k) (by simpa using hkl)
    · exact ⟨i, by simp; omega, substrAt_append_left hi⟩

/-! ### Basic API for `normSubstrComplexity`, `rightExts`, `alpha`, and `beta` -/

lemma div_le_normSubstrComplexity [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkw : k ≤ w.length) :
    (substrCount w k : ℝ) / (k : ℝ) ≤ normSubstrComplexity w := by
  have hw : 1 ≤ w.length := le_trans hk1 hkw
  simp only [normSubstrComplexity, hw, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j => (substrCount w j : ℝ) / (j : ℝ))
    (Finset.mem_Icc.mpr ⟨hk1, hkw⟩)

lemma normSubstrComplexity_le [DecidableEq α] {w : List α} {B : ℝ} (hw : 1 ≤ w.length)
    (hB : ∀ k, 1 ≤ k → k ≤ w.length → (substrCount w k : ℝ) / (k : ℝ) ≤ B) :
    normSubstrComplexity w ≤ B := by
  simp only [normSubstrComplexity, hw, ↓reduceDIte]
  refine Finset.sup'_le _ _ (fun k hk => ?_)
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkw⟩
  exact hB k hk1 hkw

lemma exists_isMaxComplexityLen [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    ∃ k, IsMaxComplexityLen w k := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hw)
    (fun j => (substrCount w j : ℝ) / (j : ℝ))
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkw⟩
  refine ⟨k, hk1, hkw, ?_⟩
  simp only [normSubstrComplexity, hw, ↓reduceDIte]
  exact hmax.symm

lemma mem_rightExts_iff [DecidableEq α] {w u : List α} {a : α} :
    a ∈ rightExts w u ↔ u ++ [a] ∈ substrSet w (u.length + 1) := by
  unfold rightExts
  rw [Finset.mem_image, mem_substrSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨_, hle, hsub⟩
    refine ⟨i.val - u.length, by omega, ?_⟩
    rw [substrAt_succ_eq_append (by omega), hsub]
    have hidx : i.val - u.length + u.length = i.val := by omega
    simp [hidx]
  · rintro ⟨p, hp, hsub⟩
    refine ⟨⟨p + u.length, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp; omega
      · dsimp
        have h1 : p + u.length - u.length = p := by omega
        rw [h1]
        rw [substrAt_succ_eq_append (by omega)] at hsub
        have hlen : (substrAt w p u.length).length = u.length := length_substrAt (by omega)
        exact List.append_inj_left hsub hlen
    · rw [substrAt_succ_eq_append (by omega)] at hsub
      have hlen : (substrAt w p u.length).length = u.length := length_substrAt (by omega)
      have htail := List.append_inj_right hsub hlen
      exact List.singleton_inj.mp htail

lemma mem_leftExts_iff [DecidableEq α] {w u : List α} {a : α} :
    a ∈ leftExts w u ↔ a :: u ∈ substrSet w (u.length + 1) := by
  unfold leftExts
  rw [Finset.mem_image, mem_substrSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rcases hi with ⟨_, hle, hsub⟩
    refine ⟨i.val, by omega, ?_⟩
    rw [substrAt_succ_eq_cons (by omega), hsub]
    rfl
  · rintro ⟨p, hp, hsub⟩
    refine ⟨⟨p, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · dsimp; omega
      · dsimp
        rw [substrAt_succ_eq_cons (by omega)] at hsub
        exact (List.cons.inj hsub).2
    · rw [substrAt_succ_eq_cons (by omega)] at hsub
      exact (List.cons.inj hsub).1

lemma alpha_pos [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    1 ≤ alpha w := by
  simp only [alpha, hw, ↓reduceDIte]
  have hmem := Finset.min'_mem _ (alpha_candidates_nonempty w hw)
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1

lemma alpha_le_length [DecidableEq α] (w : List α) :
    alpha w ≤ w.length := by
  unfold alpha
  split_ifs with hw
  · have hmem := Finset.min'_mem _ (alpha_candidates_nonempty w hw)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  · omega

lemma alpha_suffix_notMem [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    w.drop (w.length - alpha w) ∉ substrSet (w.take (w.length - 1)) (alpha w) := by
  simp only [alpha, hw, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (alpha_candidates_nonempty w hw))).2

lemma alpha_le_of_notMem [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkw : k ≤ w.length)
    (hnot : w.drop (w.length - k) ∉ substrSet (w.take (w.length - 1)) k) :
    alpha w ≤ k := by
  have hw : 1 ≤ w.length := le_trans hk1 hkw
  simp only [alpha, hw, ↓reduceDIte]
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkw⟩, hnot⟩)

lemma mem_substrSet_take_pred_of_lt_alpha [DecidableEq α] {w : List α} {k : ℕ}
    (hk : k < alpha w) :
    w.drop (w.length - k) ∈ substrSet (w.take (w.length - 1)) k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.sub_zero, List.drop_length, substrSet_zero]
    exact Finset.mem_singleton_self []
  · by_contra hnot
    have hle : alpha w ≤ k :=
      alpha_le_of_notMem (by omega) (le_trans (le_of_lt hk) (alpha_le_length w)) hnot
    omega

lemma suffix_notMem_take_pred_of_alpha_le [DecidableEq α] {w : List α} {k : ℕ}
    (hak : alpha w ≤ k) (hkw : k ≤ w.length) (hw : 1 ≤ w.length) :
    w.drop (w.length - k) ∉ substrSet (w.take (w.length - 1)) k := by
  intro hmem
  rcases mem_substrSet_iff.mp hmem with ⟨i, hi, hsub⟩
  rw [List.length_take] at hi
  have hle : i + k ≤ w.length - 1 := by omega
  have ha_le : alpha w ≤ w.length := alpha_le_length w
  have ha_pos : 1 ≤ alpha w := alpha_pos hw
  apply alpha_suffix_notMem hw
  refine mem_substrSet_iff.mpr ⟨i + (k - alpha w), ?_, ?_⟩
  · rw [List.length_take]
    omega
  · rw [substrAt_take_eq (by omega)]
    rw [substrAt_take_eq hle] at hsub
    apply List.ext_getElem
    · rw [length_substrAt (by omega), List.length_drop]
      omega
    · intro j hj₁ hj₂
      rw [length_substrAt (by omega)] at hj₁
      rw [substrAt_getElem hj₁ (by omega), List.getElem_drop]
      have hidx_k : k - alpha w + j < k := by omega
      have hget := congrArg (fun l => l[k - alpha w + j]?) hsub
      rw [List.getElem?_eq_getElem (by rw [length_substrAt (by omega)]; exact hidx_k),
        List.getElem?_eq_getElem (by rw [List.length_drop]; omega)] at hget
      have hval := Option.some.inj hget
      rw [substrAt_getElem hidx_k (by omega), List.getElem_drop] at hval
      convert hval using 2 <;> omega

lemma beta_pos [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    1 ≤ beta w := by
  simp only [beta, hw, ↓reduceDIte]
  have hmem := Finset.min'_mem _ (beta_candidates_nonempty w hw)
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1

lemma beta_le_length [DecidableEq α] (w : List α) :
    beta w ≤ w.length := by
  unfold beta
  split_ifs with hw
  · have hmem := Finset.min'_mem _ (beta_candidates_nonempty w hw)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  · omega

lemma not_isRightSpecial_of_beta_le [DecidableEq α] {w u : List α} {k : ℕ}
    (hw : 1 ≤ w.length) (hbk : beta w ≤ k) (hu : u ∈ substrSet w k) :
    ¬ IsRightSpecial w u := by
  intro hsp
  have hmin : ∀ v ∈ substrSet w (beta w), ¬ IsRightSpecial w v := by
    have hmem := Finset.min'_mem _ (beta_candidates_nonempty w hw)
    have hdef : beta w = ((Finset.Icc 1 w.length).filter (fun k =>
        ∀ u ∈ substrSet w k, ¬ IsRightSpecial w u)).min' (beta_candidates_nonempty w hw) := by
      simp [beta, hw]
    rw [hdef]
    exact (Finset.mem_filter.mp hmem).2
  have hulen : u.length = k := length_of_mem_substrSet hu
  have hv_mem : u.drop (k - beta w) ∈ substrSet w (beta w) := by
    rcases mem_substrSet_iff.mp hu with ⟨i, hi, rfl⟩
    refine mem_substrSet_iff.mpr ⟨i + (k - beta w), by omega, ?_⟩
    apply List.ext_getElem
    · rw [length_substrAt (by omega), List.length_drop, length_substrAt hi]
      omega
    · intro j hj₁ hj₂
      rw [length_substrAt (by omega)] at hj₁
      rw [substrAt_getElem hj₁ (by omega), List.getElem_drop,
        substrAt_getElem (by omega) hi]
      congr 1
      omega
  have hsub : rightExts w u ⊆ rightExts w (u.drop (k - beta w)) := by
    intro a ha
    rw [mem_rightExts_iff] at ha ⊢
    rcases mem_substrSet_iff.mp ha with ⟨i, hi, hsub⟩
    have hvlen : (u.drop (k - beta w)).length = beta w := by
      rw [List.length_drop, hulen]; omega
    rw [hvlen]
    refine mem_substrSet_iff.mpr ⟨i + (k - beta w), by omega, ?_⟩
    apply List.ext_getElem
    · rw [length_substrAt (by omega), List.length_append, hvlen, List.length_singleton]
    · intro j hj₁ hj₂
      rw [length_substrAt (by omega)] at hj₁
      rw [substrAt_getElem hj₁ (by omega)]
      have hidx : k - beta w + j < u.length + 1 := by omega
      have hget := congrArg (fun l => l[k - beta w + j]?) hsub
      rw [List.getElem?_eq_getElem (by rw [length_substrAt hi]; exact hidx),
        List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; exact hidx)]
        at hget
      have hval := Option.some.inj hget
      rw [substrAt_getElem hidx hi] at hval
      have hval' : w[i + (k - beta w) + j]'(by omega) =
          (u ++ [a])[k - beta w + j]'(by
            rw [List.length_append, List.length_singleton]; omega) := by
        convert hval using 2
        omega
      rw [hval']
      by_cases hjb : j < beta w
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_drop]
      · have hjeq : j = beta w := by omega
        subst hjeq
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hulen, hvlen]
  have hcard : 2 ≤ (rightExts w (u.drop (k - beta w))).card :=
    le_trans hsp (Finset.card_le_card hsub)
  exact hmin _ hv_mem hcard

lemma exists_isRightSpecial_of_lt_beta [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkb : k < beta w) :
    ∃ u ∈ substrSet w k, IsRightSpecial w u := by
  have hw : 1 ≤ w.length := le_trans hk1 (le_trans (le_of_lt hkb) (beta_le_length w))
  by_contra hno
  push Not at hno
  have hle : beta w ≤ k := by
    simp only [beta, hw, ↓reduceDIte]
    exact Finset.min'_le _ k
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, le_trans (le_of_lt hkb) (beta_le_length w)⟩,
        hno⟩)
  omega

lemma leftBorder_pos [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    1 ≤ leftBorder w := by
  simp only [leftBorder, hw, ↓reduceDIte]
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (Finset.min'_mem _ (leftBorder_candidates_nonempty w hw))).1).1

lemma leftBorder_le_rightBorder [DecidableEq α] (w : List α) :
    leftBorder w ≤ rightBorder w := by
  unfold leftBorder
  split_ifs with hw
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.min'_mem _ (leftBorder_candidates_nonempty w hw))).1).2
  · omega

lemma substrCount_leftBorder [DecidableEq α] {w : List α} (hw : 1 ≤ w.length) :
    substrCount w (leftBorder w) = substrCount w (rightBorder w) := by
  simp only [leftBorder, hw, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (leftBorder_candidates_nonempty w hw))).2

lemma leftBorder_le_of_substrCount_eq [DecidableEq α] {w : List α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkR : k ≤ rightBorder w)
    (heq : substrCount w k = substrCount w (rightBorder w)) :
    leftBorder w ≤ k := by
  have hw : 1 ≤ w.length := by
    by_contra h
    have h0 : w.length = 0 := by omega
    have hR : rightBorder w = 0 := by simp [rightBorder, alpha, beta, h0]
    omega
  simp only [leftBorder, hw, ↓reduceDIte]
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkR⟩, heq⟩)

lemma rightBorder_le_length [DecidableEq α] (w : List α) :
    rightBorder w ≤ w.length :=
  max_le (alpha_le_length w) (beta_le_length w)

end

end Papers.arxiv_2510_16454
