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

public import Papers.arxiv_2510_16454.AmortizedOnline
public import Papers.arxiv_2510_16454.LazyCountTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case $O(\log^3 n)$ Online Computation of Normalized Substring Complexity (Section 5.4)

This module formalizes Section 5.4 (`main.tex:457-505`) of Kucherov and Nekrich
(`arXiv:2510.16454`), establishing worst-case $O(\log^3 n)$ per-character maintenance of
normalized substring complexity $\delta(w)$:

1. **Vertical-shift invariance of $x$-only hulls**: adding a constant $d \in \mathbb{Z}$ to all
   $y$-coordinates over an interval $[lo..hi]$ leaves `KeyHullTree` validity and dominance
   completely unchanged (`KeyHullTree.eval_valid_of_const_shift`, `OvLTree.Valid.of_const_shift`).
2. **Overmars–van Leeuwen balanced interval tree (`OvLTree`, $\mathcal{T}$)**: a height-balanced
   AVL leaf-oriented tree over $[1..R]$ storing an $x$-only `KeyHullTree` at every internal node
   and querying $y$-coordinates on demand from $\mathcal{T}_c$ (`LazyCountTree`):
   - Operation (i) (`OvLTree.updateShift`): walks at most ONE root-to-leaf path toward $\alpha_i$,
     recomputing `KeyHullTree.merge` only at straddling ancestors whose interval intersects both
     $[1..\alpha_i - 1]$ and $[\alpha_i..R]$, in $O(\log^3 n)$ worst-case atomic steps.
   - Operation (ii) (`OvLTree.appendLeaf`): appends a new rightmost leaf $(R + 1, c[R + 1])$ along
     the right spine with AVL rotations (`balanceRight`), recomputing at most `3` merges per level,
     in $O(\log^3 n)$ worst-case atomic steps.
3. **Lemma `lemma:op-worstcase` (`main.tex:494`)**: `lemma_op_worstcase` proves both Operations (i)
   and (ii) on `WorstCaseHullDS` preserve exact upper-hull validity in $O(\log^3 n)$ worst-case
   atomic steps, and tangent queries run in $O(\log^2 n)$ worst-case atomic steps.
4. **Theorem `thm:worst-case` (`main.tex:502`)**: wiring `OnlineAlphaState α` (Section 5.1,
   worst-case $O(\log n)$) with `WorstCaseHullDS` yields `WorstCaseState α`, implementing
   `onlineDeltaSpec α` via `Cslib.DataStructure.StateTransitionImpl` and satisfying
   `Cslib.DataStructure.Bound` with explicit worst-case $O(\log^3 n)$ atomic steps per character.

## Main definitions

* `Papers.«arxiv-2510.16454».OvLTree`: height-balanced Overmars–van Leeuwen interval tree
  $\mathcal{T}$ caching $x$-only `KeyHullTree`s.
* `Papers.«arxiv-2510.16454».WorstCaseHullDS`: paired $(\mathcal{T}_c, \mathcal{T})$ data
  structure supporting Operations (i), (ii), and tangent queries.
* `Papers.«arxiv-2510.16454».WorstCaseState`: full online state for worst-case $O(\log^3 n)$
  maintenance of $\delta(w)$.
* `Papers.«arxiv-2510.16454».worstCaseDeltaExec`, `worstCaseDeltaImpl`: `Cslib.DataStructure`
  execution and verified implementation of `onlineDeltaSpec α`.

## Main results

* `Papers.«arxiv-2510.16454».lemma_op_worstcase`: Lemma `lemma:op-worstcase` (`main.tex:494`).
* `Papers.«arxiv-2510.16454».theorem_worst_case_delta`: Theorem `thm:worst-case` (`main.tex:502`)
  certified via `Cslib.DataStructure.Bound`.
-/

namespace Papers.arxiv_2510_16454

open Cslib.DataStructure

public section

/-! ### Part 1: Vertical-Shift Invariance and Size/Height Bounds for `KeyHullTree` -/

private lemma cross_shift_add_y (d : ℤ) (a b c : ℤ × ℤ) :
    cross (a.1, a.2 + d) (b.1, b.2 + d) (c.1, c.2 + d) = cross a b c := by
  rw [cross_eq_det, cross_eq_det]; ring

private lemma isUpperChain_shift_y (d : ℤ) {L : List (ℤ × ℤ)} (h : IsUpperChain L) :
    IsUpperChain (L.map fun p => (p.1, p.2 + d)) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_map]
    exact h.1.imp fun hp => hp
  · intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map, List.getElem_map, cross_shift_add_y]
    exact h.2 i hi

private lemma isBelowUpperChain_shift_y (d : ℤ) {r : ℤ × ℤ} {L : List (ℤ × ℤ)}
    (h : IsBelowUpperChain r L) :
    IsBelowUpperChain (r.1, r.2 + d) (L.map fun p => (p.1, p.2 + d)) := by
  cases L with
  | nil => exact h.elim
  | cons a rest =>
    cases rest with
    | nil =>
      rcases h with ⟨h1, h2⟩
      exact ⟨h1, by dsimp only; omega⟩
    | cons b rest' =>
      rcases h with ⟨hlo, hhi, hedges⟩
      refine ⟨hlo, ?_, ?_⟩
      · change r.1 ≤
          (((a :: b :: rest').map (fun p : ℤ × ℤ => (p.1, p.2 + d))).getLast (by simp)).1
        rw [List.getLast_map (by simp)]
        exact hhi
      · intro i hi
        have hi' : i + 1 < (a :: b :: rest').length := by simpa using hi
        let M := (a :: b :: rest').map (fun p : ℤ × ℤ => (p.1, p.2 + d))
        have hlen : M.length = (a :: b :: rest').length := List.length_map _
        change cross (M[i]'(by omega)) (M[i + 1]'(by omega)) (r.1, r.2 + d) ≤ 0
        simp only [M, List.getElem_map, cross_shift_add_y]
        exact hedges i hi'

private lemma KeyHullTree.shapeValid_eval_iff (f g : ℕ → ℤ) :
    ∀ t : KeyHullTree, (t.eval f).ShapeValid ↔ (t.eval g).ShapeValid
  | .nil => Iff.rfl
  | .node x h l r lm rm => by
    simp only [KeyHullTree.eval, HullTree.ShapeValid, KeyHullTree.eval_height,
      KeyHullTree.eval_leftMost?, KeyHullTree.eval_rightMost?,
      KeyHullTree.shapeValid_eval_iff f g l, KeyHullTree.shapeValid_eval_iff f g r]
    have hlm : (((lm : ℤ), f lm) =
        (l.leftMost?.map fun (k : ℕ) => ((k : ℤ), f k)).getD ((x : ℤ), f x)) ↔
        (((lm : ℤ), g lm) =
        (l.leftMost?.map fun (k : ℕ) => ((k : ℤ), g k)).getD ((x : ℤ), g x)) := by
      cases l.leftMost? with
      | none =>
        simp only [Option.map_none, Option.getD_none, Prod.mk.injEq, Nat.cast_inj]
        exact ⟨fun ⟨h1, _⟩ => ⟨h1, congrArg g h1⟩, fun ⟨h1, _⟩ => ⟨h1, congrArg f h1⟩⟩
      | some k =>
        simp only [Option.map_some, Option.getD_some, Prod.mk.injEq, Nat.cast_inj]
        exact ⟨fun ⟨h1, _⟩ => ⟨h1, congrArg g h1⟩, fun ⟨h1, _⟩ => ⟨h1, congrArg f h1⟩⟩
    have hrm : (((rm : ℤ), f rm) =
        (r.rightMost?.map fun (k : ℕ) => ((k : ℤ), f k)).getD ((x : ℤ), f x)) ↔
        (((rm : ℤ), g rm) =
        (r.rightMost?.map fun (k : ℕ) => ((k : ℤ), g k)).getD ((x : ℤ), g x)) := by
      cases r.rightMost? with
      | none =>
        simp only [Option.map_none, Option.getD_none, Prod.mk.injEq, Nat.cast_inj]
        exact ⟨fun ⟨h1, _⟩ => ⟨h1, congrArg g h1⟩, fun ⟨h1, _⟩ => ⟨h1, congrArg f h1⟩⟩
      | some k =>
        simp only [Option.map_some, Option.getD_some, Prod.mk.injEq, Nat.cast_inj]
        exact ⟨fun ⟨h1, _⟩ => ⟨h1, congrArg g h1⟩, fun ⟨h1, _⟩ => ⟨h1, congrArg f h1⟩⟩
    tauto

/-- **Key Vertical-Shift Invariance (`main.tex:486`)**: if `g k = f k + d` for all
`k ∈ [lo..hi]` and `hu` is a valid upper hull for `f` supported on `[lo..hi]`, then the
unmodified `KeyHullTree` `hu` is simultaneously a valid upper hull for `g` dominating all
points `(k, g k)` on `[lo..hi]`. -/
lemma KeyHullTree.eval_valid_of_const_shift {hu : KeyHullTree} {f g : ℕ → ℤ} {lo hi : ℕ} {d : ℤ}
    (hshift : ∀ k, lo ≤ k → k ≤ hi → g k = f k + d)
    (hV : (hu.eval f).Valid)
    (hmem : ∀ x ∈ hu.toList, lo ≤ x ∧ x ≤ hi)
    (hdom : ∀ k, lo ≤ k → k ≤ hi → IsBelowUpperChain ((k : ℤ), f k) (hu.eval f).toList) :
    (hu.eval g).Valid ∧
    (∀ k, lo ≤ k → k ≤ hi → IsBelowUpperChain ((k : ℤ), g k) (hu.eval g).toList) := by
  have hlist : (hu.eval g).toList =
      (hu.eval f).toList.map (fun p => (p.1, p.2 + d)) := by
    rw [KeyHullTree.eval_toList, KeyHullTree.eval_toList, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨h1, h2⟩ := hmem k hk
    exact Prod.ext rfl (hshift k h1 h2)
  refine ⟨⟨(KeyHullTree.shapeValid_eval_iff f g hu).mp hV.1, ?_⟩, ?_⟩
  · rw [hlist]; exact isUpperChain_shift_y d hV.2
  · intro k hk1 hk2
    rw [hlist, hshift k hk1 hk2]
    exact isBelowUpperChain_shift_y d (hdom k hk1 hk2)

private lemma KeyHullTree.size_eq_toList_length : ∀ t : KeyHullTree, t.size = t.toList.length
  | .nil => rfl
  | .node _ _ l r _ _ => by
    simp only [KeyHullTree.size, KeyHullTree.toList, List.length_append, List.length_singleton,
      KeyHullTree.size_eq_toList_length l, KeyHullTree.size_eq_toList_length r]
    omega

private lemma pairwise_lt_length_le_interval :
    ∀ (L : List ℕ) (lo hi : ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, lo ≤ x ∧ x ≤ hi) →
      L.length ≤ hi + 1 - lo
  | [], _, _, _, _ => by simp
  | x :: xs, lo, hi, hpw, hmem => by
    rcases List.pairwise_cons.mp hpw with ⟨hgt, hpw'⟩
    have hx := hmem x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, x + 1 ≤ y ∧ y ≤ hi := fun y hy =>
      ⟨by have := hgt y hy; omega, (hmem y (List.mem_cons_of_mem _ hy)).2⟩
    have ih := pairwise_lt_length_le_interval xs (x + 1) hi hpw' hxs
    simp only [List.length_cons]; omega

private lemma KeyHullTree.height_le_of_interval {hu : KeyHullTree} {f : ℕ → ℤ} {lo hi : ℕ}
    (hV : (hu.eval f).Valid) (hmem : ∀ x ∈ hu.toList, lo ≤ x ∧ x ≤ hi) :
    hu.height ≤ 2 * Nat.log 2 (hi - lo + 2) := by
  have hpw : hu.toList.Pairwise (· < ·) := by
    have hp := hV.2.1
    rw [KeyHullTree.eval_toList, List.pairwise_map] at hp
    exact hp.imp fun h => by dsimp only at h; exact_mod_cast h
  have hlen : hu.size ≤ hi + 1 - lo := by
    rw [KeyHullTree.size_eq_toList_length]
    exact pairwise_lt_length_le_interval hu.toList lo hi hpw hmem
  have hh := hV.1.height_le_two_mul_log
  rw [KeyHullTree.eval_height, KeyHullTree.eval_size] at hh
  have hlog : Nat.log 2 (hu.size + 1) ≤ Nat.log 2 (hi - lo + 2) :=
    Nat.log_mono_right (by omega)
  omega

/-! ### Part 2: Overmars–van Leeuwen Balanced Interval Tree (`OvLTree`, $\mathcal{T}$) -/

/-- Height-balanced AVL leaf-oriented Overmars–van Leeuwen tree $\mathcal{T}$ over a contiguous
integer $x$-interval `[lo..hi]`, storing an $x$-only `KeyHullTree` at every internal node
(Section 5.4, `main.tex:464-490`). -/
inductive OvLTree where
  | leaf (x : ℕ) : OvLTree
  | branch (lo hi h : ℕ) (hull : KeyHullTree) (l r : OvLTree) : OvLTree

namespace OvLTree

/-- Minimum $x$-coordinate covered by an `OvLTree`. -/
@[expose] def minX : OvLTree → ℕ
  | leaf x => x
  | branch lo _ _ _ _ _ => lo

/-- Maximum $x$-coordinate covered by an `OvLTree`. -/
@[expose] def maxX : OvLTree → ℕ
  | leaf x => x
  | branch _ hi _ _ _ _ => hi

/-- Cached AVL height of an `OvLTree` (`0` at leaves). -/
@[expose] def height : OvLTree → ℕ
  | leaf _ => 0
  | branch _ _ h _ _ _ => h

/-- Upper convex-hull key tree cached at the root of an `OvLTree`. -/
@[expose] def hull : OvLTree → KeyHullTree
  | leaf x => KeyHullTree.singleton x
  | branch _ _ _ hu _ _ => hu

/-- Number of leaves stored in an `OvLTree`. -/
@[expose] def size : OvLTree → ℕ
  | leaf _ => 1
  | branch _ _ _ _ l r => l.size + r.size

lemma minX_leaf (x : ℕ) : (leaf x).minX = x := rfl
lemma maxX_leaf (x : ℕ) : (leaf x).maxX = x := rfl
lemma height_leaf (x : ℕ) : (leaf x).height = 0 := rfl
lemma size_leaf (x : ℕ) : (leaf x).size = 1 := rfl
lemma minX_branch (lo hi h : ℕ) (hu : KeyHullTree) (l r : OvLTree) :
    (branch lo hi h hu l r).minX = lo := rfl
lemma maxX_branch (lo hi h : ℕ) (hu : KeyHullTree) (l r : OvLTree) :
    (branch lo hi h hu l r).maxX = hi := rfl
lemma height_branch (lo hi h : ℕ) (hu : KeyHullTree) (l r : OvLTree) :
    (branch lo hi h hu l r).height = h := rfl
lemma size_branch (lo hi h : ℕ) (hu : KeyHullTree) (l r : OvLTree) :
    (branch lo hi h hu l r).size = l.size + r.size := rfl

/-- Structural and geometric validity of an `OvLTree` with respect to $y$-coordinate function
`f : ℕ → ℤ`. -/
@[expose] def Valid (f : ℕ → ℤ) : OvLTree → Prop
  | leaf _ => True
  | branch lo hi h hu l r =>
    l.Valid f ∧ r.Valid f ∧
    lo = l.minX ∧ l.maxX + 1 = r.minX ∧ hi = r.maxX ∧
    h = max l.height r.height + 1 ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
    (hu.eval f).Valid ∧
    (∀ x ∈ hu.toList, lo ≤ x ∧ x ≤ hi) ∧
    (∀ k, lo ≤ k → k ≤ hi → IsBelowUpperChain ((k : ℤ), f k) (hu.eval f).toList)

lemma Valid.hull_valid {f : ℕ → ℤ} : ∀ {t : OvLTree}, t.Valid f → (t.hull.eval f).Valid
  | leaf x, _ => by
    dsimp only [hull]
    rw [KeyHullTree.eval_singleton]
    exact HullTree.singleton_valid ((x : ℤ), f x)
  | branch _ _ _ _ _ _, ⟨_, _, _, _, _, _, _, _, hV, _, _⟩ => hV

lemma Valid.hull_mem_range {f : ℕ → ℤ} : ∀ {t : OvLTree}, t.Valid f →
    ∀ x ∈ t.hull.toList, t.minX ≤ x ∧ x ≤ t.maxX
  | leaf x, _, y, hy => by
    simp only [hull, KeyHullTree.singleton, KeyHullTree.mkNode, KeyHullTree.toList,
      List.nil_append, List.append_nil, List.mem_singleton] at hy
    subst hy; exact ⟨le_rfl, le_rfl⟩
  | branch _ _ _ _ _ _, ⟨_, _, _, _, _, _, _, _, _, hmem, _⟩, y, hy => hmem y hy

lemma Valid.hull_dominates {f : ℕ → ℤ} : ∀ {t : OvLTree}, t.Valid f →
    ∀ k, t.minX ≤ k → k ≤ t.maxX → IsBelowUpperChain ((k : ℤ), f k) (t.hull.eval f).toList
  | leaf x, _, k, hk1, hk2 => by
    dsimp only [minX, maxX] at hk1 hk2
    have hkx : k = x := by omega
    subst hkx
    dsimp only [hull]
    rw [KeyHullTree.eval_singleton, HullTree.toList_singleton, isBelowUpperChain_singleton_iff]
    exact ⟨rfl, le_rfl⟩
  | branch _ _ _ _ _ _, ⟨_, _, _, _, _, _, _, _, _, _, hdom⟩, k, hk1, hk2 => hdom k hk1 hk2

lemma Valid.minX_le_maxX_and_size {f : ℕ → ℤ} : ∀ {t : OvLTree}, t.Valid f →
    t.minX ≤ t.maxX ∧ t.size = t.maxX - t.minX + 1
  | leaf x, _ => by simp [minX, maxX, size]
  | branch lo hi h hu l r, ⟨hl, hr, hlo, hmid, hhi, _, _, _, _, _, _⟩ => by
    obtain ⟨h1, hs1⟩ := hl.minX_le_maxX_and_size
    obtain ⟨h2, hs2⟩ := hr.minX_le_maxX_and_size
    simp only [minX, maxX, size]
    omega

lemma Valid.two_pow_half_height_le {f : ℕ → ℤ} : ∀ {t : OvLTree}, t.Valid f →
    2 ^ (t.height / 2) ≤ t.size
  | leaf _, _ => by simp [height, size]
  | branch lo hi h hu l r, ⟨hl, hr, _, _, _, hh, h1, h2, _, _, _⟩ => by
    rw [height_branch, size_branch, hh]
    set k := (max l.height r.height + 1) / 2
    by_cases hk0 : k = 0
    · rw [hk0]
      have h1' := hl.two_pow_half_height_le
      have h2' : 1 ≤ 2 ^ (l.height / 2) := Nat.one_le_pow _ _ (by omega)
      omega
    · have ihl := hl.two_pow_half_height_le
      have ihr := hr.two_pow_half_height_le
      have hp1 : 2 ^ (k - 1) ≤ l.size :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihl
      have hp2 : 2 ^ (k - 1) ≤ r.size :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihr
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega

lemma Valid.height_le_two_mul_log {f : ℕ → ℤ} {t : OvLTree} (hV : t.Valid f) :
    t.height ≤ 2 * Nat.log 2 t.size + 1 := by
  have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) hV.two_pow_half_height_le
  omega

lemma Valid.hull_height_le {f : ℕ → ℤ} {t : OvLTree} (hV : t.Valid f) :
    t.hull.height ≤ 2 * Nat.log 2 (t.size + 1) := by
  have h1 := KeyHullTree.height_le_of_interval hV.hull_valid hV.hull_mem_range
  have hs := hV.minX_le_maxX_and_size.2
  have hlog : Nat.log 2 (t.maxX - t.minX + 2) = Nat.log 2 (t.size + 1) := by
    congr 1; omega
  omega

/-- **Subtree Vertical-Shift Invariance (`main.tex:486`)**: if `g` differs from `f` by a constant
additive shift `d : ℤ` across `[t.minX..t.maxX]`, then the entire subtree `t` remains valid for
`g` without modifying a single node. -/
lemma Valid.of_const_shift {f g : ℕ → ℤ} {d : ℤ} :
    ∀ {t : OvLTree}, t.Valid f →
      (∀ k, t.minX ≤ k → k ≤ t.maxX → g k = f k + d) → t.Valid g
  | leaf _, _, _ => trivial
  | branch lo hi h hu l r, ⟨hl, hr, hlo, hmid, hhi, hh, h1, h2, hhuV, hmem, hdom⟩, hshift => by
    obtain ⟨hlmin, _⟩ := hl.minX_le_maxX_and_size
    obtain ⟨hrmin, _⟩ := hr.minX_le_maxX_and_size
    have hl' := hl.of_const_shift fun k hk1 hk2 => hshift k (by simp [minX]; omega)
      (by simp [maxX]; omega)
    have hr' := hr.of_const_shift fun k hk1 hk2 => hshift k (by simp [minX]; omega)
      (by simp [maxX]; omega)
    obtain ⟨hhuV', hdom'⟩ := KeyHullTree.eval_valid_of_const_shift
      (fun k hk1 hk2 => hshift k hk1 hk2) hhuV hmem hdom
    exact ⟨hl', hr', hlo, hmid, hhi, hh, h1, h2, hhuV', hmem, hdom'⟩

/-- Smart internal-node constructor merging child hulls via `KeyHullTree.merge`. -/
@[expose] def mkBranch (yOf : ℕ → ℤ × ℕ) (l r : OvLTree) : OvLTree × ℕ :=
  let (hu, st) := KeyHullTree.merge yOf l.hull r.hull
  (branch l.minX r.maxX (max l.height r.height + 1) hu l r, st + 1)

lemma mkBranch_spec {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY B : ℕ}
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY)
    {l r : OvLTree} (hl : l.Valid f) (hr : r.Valid f)
    (hcont : l.maxX + 1 = r.minX) (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1)
    (hB : l.size + r.size ≤ B) :
    let (t, st) := mkBranch yOf l r
    t.Valid f ∧ t.minX = l.minX ∧ t.maxX = r.maxX ∧
    t.height = max l.height r.height + 1 ∧ t.size = l.size + r.size ∧
    st ≤ (4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 1 := by
  dsimp only [mkBranch]
  have hm := KeyHullTree.merge_spec hy hl.hull_valid.1 hr.hull_valid.1
  rcases hm_eq : KeyHullTree.merge yOf l.hull r.hull with ⟨hu, st⟩
  rw [hm_eq] at hm; dsimp only at hm ⊢
  have hsep : ∀ p ∈ (l.hull.eval f).toList, ∀ q ∈ (r.hull.eval f).toList, p.1 < q.1 := by
    intro p hp q hq
    rw [KeyHullTree.eval_toList, List.mem_map] at hp hq
    rcases hp with ⟨kp, hkp, rfl⟩
    rcases hq with ⟨kq, hkq, rfl⟩
    have h1' := hl.hull_mem_range kp hkp
    have h2' := hr.hull_mem_range kq hkq
    dsimp only; omega
  obtain ⟨hMV, hMbL, hMbR, hMmem⟩ := HullTree.merge_spec hl.hull_valid hr.hull_valid hsep
  rw [← hm.1] at hMV hMbL hMbR hMmem
  obtain ⟨hlmin, _⟩ := hl.minX_le_maxX_and_size
  obtain ⟨hrmin, _⟩ := hr.minX_le_maxX_and_size
  have hmem' : ∀ x ∈ hu.toList, l.minX ≤ x ∧ x ≤ r.maxX := by
    intro x hx
    have hpx : ((x : ℤ), f x) ∈ (hu.eval f).toList := by
      rw [KeyHullTree.eval_toList]; exact List.mem_map_of_mem hx
    rcases hMmem _ hpx with hL | hR
    · rw [KeyHullTree.eval_toList, List.mem_map] at hL
      rcases hL with ⟨k, hk, heq⟩
      have hkx : k = x := by exact_mod_cast (Prod.mk.inj heq).1
      subst hkx
      have := hl.hull_mem_range k hk; omega
    · rw [KeyHullTree.eval_toList, List.mem_map] at hR
      rcases hR with ⟨k, hk, heq⟩
      have hkx : k = x := by exact_mod_cast (Prod.mk.inj heq).1
      subst hkx
      have := hr.hull_mem_range k hk; omega
  have hdom' : ∀ k, l.minX ≤ k → k ≤ r.maxX →
      IsBelowUpperChain ((k : ℤ), f k) (hu.eval f).toList := by
    intro k hk1 hk2
    by_cases hkl : k ≤ l.maxX
    · exact hMbL _ (hl.hull_dominates k hk1 hkl)
    · exact hMbR _ (hr.hull_dominates k (by omega) hk2)
  have hhl := hl.hull_height_le
  have hhr := hr.hull_height_le
  have hlogL : Nat.log 2 (l.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
  have hlogR : Nat.log 2 (r.size + 1) ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
  have hst' : st ≤ (4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) :=
    le_trans hm.2 (Nat.mul_le_mul_right _ (by omega))
  refine ⟨⟨hl, hr, rfl, hcont, rfl, rfl, h1, h2, hMV, hmem', hdom'⟩, rfl, rfl, rfl, rfl, by omega⟩

/-- **Operation (i) on $\mathcal{T}$ (`main.tex:486-487`)**: updates the upper convex hulls along
the single root-to-leaf path of nodes straddling `a` after incrementing $y$-coordinates on `[a..R]`.
Subtrees wholly left or wholly right of `a` are untouched in $O(1)$ time. -/
@[expose] def updateShift (yOf : ℕ → ℤ × ℕ) (a : ℕ) : OvLTree → OvLTree × ℕ
  | leaf x => (leaf x, 1)
  | branch lo hi h hu l r =>
    if a ≤ lo || hi < a then
      (branch lo hi h hu l r, 1)
    else if a ≤ l.maxX then
      let (l', st1) := updateShift yOf a l
      let (res, st2) := mkBranch yOf l' r
      (res, st1 + st2 + 1)
    else
      let (r', st1) := updateShift yOf a r
      let (res, st2) := mkBranch yOf l r'
      (res, st1 + st2 + 1)

lemma updateShift_spec {yOf : ℕ → ℤ × ℕ} {f g : ℕ → ℤ} {costY B : ℕ} (a : ℕ)
    (hy : ∀ k, (yOf k).1 = g k ∧ (yOf k).2 ≤ costY) :
    ∀ {t : OvLTree}, t.Valid f → t.size ≤ B →
      (∀ k, t.minX ≤ k → k ≤ t.maxX → g k = f k + if a ≤ k then 1 else 0) →
      let (t', st) := updateShift yOf a t
      t'.Valid g ∧
      t'.minX = t.minX ∧ t'.maxX = t.maxX ∧ t'.height = t.height ∧ t'.size = t.size ∧
      st ≤ (t.height + 1) * ((4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 2)
  | leaf x, _, _, _ => by
    dsimp only [updateShift]
    refine ⟨trivial, rfl, rfl, rfl, rfl, ?_⟩
    rw [height_leaf]; omega
  | branch lo hi h hu l r, ⟨hl, hr, hlo, hmid, hhi, hh, h1, h2, hhuV, hmem, hdom⟩, hB, hg => by
    have hVorig : (branch lo hi h hu l r).Valid f :=
      ⟨hl, hr, hlo, hmid, hhi, hh, h1, h2, hhuV, hmem, hdom⟩
    obtain ⟨hlmin, _⟩ := hl.minX_le_maxX_and_size
    obtain ⟨hrmin, _⟩ := hr.minX_le_maxX_and_size
    dsimp only [updateShift]
    by_cases hout : a ≤ lo ∨ hi < a
    · have hout_b : (a ≤ lo || hi < a) = true := by simp [hout]
      rw [ite_eq_left_iff.mpr fun h => absurd hout_b h]
      refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
      · rcases hout with hale | hlt
        · exact hVorig.of_const_shift (d := 1) fun k hk1 hk2 => by
            dsimp only [minX, maxX] at hk1 hk2
            rw [hg k hk1 hk2, ite_eq_left_iff.mpr (by omega)]
        · exact hVorig.of_const_shift (d := 0) fun k hk1 hk2 => by
            dsimp only [minX, maxX] at hk1 hk2
            rw [hg k hk1 hk2, ite_eq_right_iff.mpr (by omega)]
      · dsimp only
        exact Nat.mul_pos (by omega) (by omega)
    · have hout_nb : ¬ ((a ≤ lo || hi < a) = true) := by simp [hout]
      rw [ite_eq_right_iff.mpr fun h => absurd h hout_nb]
      set M := (4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 2
      have hszB : l.size + r.size ≤ B := hB
      by_cases hleft : a ≤ l.maxX
      · rw [ite_eq_left_iff.mpr fun h => absurd hleft h]
        have ihl := updateShift_spec (B := B) a hy hl (by omega) fun k hk1 hk2 =>
          hg k (by dsimp only [minX]; omega) (by dsimp only [maxX]; omega)
        rcases huL : updateShift yOf a l with ⟨l', st1⟩
        rw [huL] at ihl; dsimp only at ihl
        rcases ihl with ⟨hl'V, hl'min, hl'max, hl'h, hl'sz, hst1⟩
        have hr'V : r.Valid g := hr.of_const_shift (d := 1) fun k hk1 hk2 => by
          rw [hg k (by dsimp only [minX]; omega) (by dsimp only [maxX]; omega),
            ite_eq_left_iff.mpr (by omega)]
        have hmk := mkBranch_spec (B := B) hy hl'V hr'V (by omega) (by omega) (by omega) (by omega)
        rcases hmk_eq : mkBranch yOf l' r with ⟨res, st2⟩
        rw [hmk_eq] at hmk; dsimp only at hmk ⊢
        rcases hmk with ⟨hresV, hresMin, hresMax, hresH, hresSz, hst2⟩
        refine ⟨hresV, by rw [hresMin, hl'min, hlo, minX_branch],
          by rw [hresMax, hhi, maxX_branch], by rw [hresH, hl'h, height_branch, hh],
          by rw [hresSz, hl'sz, size_branch], ?_⟩
        rw [height_branch, hh]
        have hle : l.height + 1 ≤ max l.height r.height + 1 := by omega
        have hmul := Nat.mul_le_mul_right M hle
        have hst1' : st1 ≤ (l.height + 1) * M := hst1
        have hst2' : st2 + 1 ≤ M := by dsimp only [M]; omega
        have hexp : (max l.height r.height + 1 + 1) * M =
            (max l.height r.height + 1) * M + M := by ring
        omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hleft]
        have ihr := updateShift_spec (B := B) a hy hr (by omega) fun k hk1 hk2 =>
          hg k (by dsimp only [minX]; omega) (by dsimp only [maxX]; omega)
        rcases huR : updateShift yOf a r with ⟨r', st1⟩
        rw [huR] at ihr; dsimp only at ihr
        rcases ihr with ⟨hr'V, hr'min, hr'max, hr'h, hr'sz, hst1⟩
        have hl'V : l.Valid g := hl.of_const_shift (d := 0) fun k hk1 hk2 => by
          rw [hg k (by dsimp only [minX]; omega) (by dsimp only [maxX]; omega),
            ite_eq_right_iff.mpr (by omega)]
        have hmk := mkBranch_spec (B := B) hy hl'V hr'V (by omega) (by omega) (by omega) (by omega)
        rcases hmk_eq : mkBranch yOf l r' with ⟨res, st2⟩
        rw [hmk_eq] at hmk; dsimp only at hmk ⊢
        rcases hmk with ⟨hresV, hresMin, hresMax, hresH, hresSz, hst2⟩
        refine ⟨hresV, by rw [hresMin, hlo, minX_branch],
          by rw [hresMax, hr'max, hhi, maxX_branch], by rw [hresH, hr'h, height_branch, hh],
          by rw [hresSz, hr'sz, size_branch], ?_⟩
        rw [height_branch, hh]
        have hle : r.height + 1 ≤ max l.height r.height + 1 := by omega
        have hmul := Nat.mul_le_mul_right M hle
        have hst1' : st1 ≤ (r.height + 1) * M := hst1
        have hst2' : st2 + 1 ≤ M := by dsimp only [M]; omega
        have hexp : (max l.height r.height + 1 + 1) * M =
            (max l.height r.height + 1) * M + M := by ring
        omega

/-- Right-heavy AVL rebalance for `OvLTree` (recomputing at most `3` child-hull merges). -/
@[expose] def balanceRight (yOf : ℕ → ℤ × ℕ) (l r : OvLTree) : OvLTree × ℕ :=
  if r.height > l.height + 1 then
    match r with
    | leaf _ => mkBranch yOf l r
    | branch _ _ _ _ rl rr =>
      if rr.height ≥ rl.height then
        let (L1, s1) := mkBranch yOf l rl
        let (top, s2) := mkBranch yOf L1 rr
        (top, s1 + s2 + 1)
      else
        match rl with
        | leaf _ =>
          let (L1, s1) := mkBranch yOf l rl
          let (top, s2) := mkBranch yOf L1 rr
          (top, s1 + s2 + 1)
        | branch _ _ _ _ rll rlr =>
          let (L1, s1) := mkBranch yOf l rll
          let (R1, s2) := mkBranch yOf rlr rr
          let (top, s3) := mkBranch yOf L1 R1
          (top, s1 + s2 + s3 + 1)
  else
    mkBranch yOf l r

lemma balanceRight_spec {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY B : ℕ}
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY)
    {l r : OvLTree} (hl : l.Valid f) (hr : r.Valid f)
    (hcont : l.maxX + 1 = r.minX) (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 2)
    (hB : l.size + r.size ≤ B) :
    let (t, st) := balanceRight yOf l r
    t.Valid f ∧ t.minX = l.minX ∧ t.maxX = r.maxX ∧
    max l.height r.height ≤ t.height ∧ t.height ≤ max l.height r.height + 1 ∧
    (r.height ≤ l.height + 1 → t.height = max l.height r.height + 1) ∧
    t.size = l.size + r.size ∧
    st ≤ 3 * ((4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 2) := by
  dsimp only [balanceRight]
  by_cases hrbig : r.height > l.height + 1
  · rw [ite_eq_left_iff.mpr fun h => absurd hrbig h]
    cases r with
    | leaf x => rw [height_leaf] at hrbig; omega
    | branch rlo rhi rh rhu rl rr =>
      rcases hr with ⟨hrl, hrr, hrlo, hrmid, hrhi, hrh, hrl1, hrr1, _, _, _⟩
      simp only [height_branch, minX_branch, maxX_branch, size_branch] at hrbig h1 h2 hcont hB ⊢
      by_cases hrrge : rr.height ≥ rl.height
      · rw [ite_eq_left_iff.mpr fun h => absurd hrrge h]
        have hmk1 := mkBranch_spec (B := B) hy hl hrl (by omega) (by omega) (by omega) (by omega)
        rcases h1_eq : mkBranch yOf l rl with ⟨L1, s1⟩
        rw [h1_eq] at hmk1; dsimp only at hmk1
        rcases hmk1 with ⟨hL1V, hL1min, hL1max, hL1h, hL1sz, hs1⟩
        have hmk2 := mkBranch_spec (B := B) hy hL1V hrr (by omega) (by omega) (by omega) (by omega)
        rcases h2_eq : mkBranch yOf L1 rr with ⟨top, s2⟩
        rw [h2_eq] at hmk2; dsimp only at hmk2 ⊢
        rcases hmk2 with ⟨htopV, htopMin, htopMax, htopH, htopSz, hs2⟩
        exact ⟨htopV, by omega, by omega, by omega, by omega, fun h => by omega, by omega, by omega⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hrrge]
        cases rl with
        | leaf x => rw [height_leaf] at hrrge; omega
        | branch rllo rlhi rlh rlhu rll rlr =>
          rcases hrl with ⟨hrll, hrlr, hrllo, hrlmid, hrlhi, hrlh, hrll1, hrlr1, _, _, _⟩
          simp only [height_branch, minX_branch, maxX_branch] at hrlo hrmid hrh hrl1 hrr1 hrrge
          simp only [size_branch] at hB ⊢
          have hmk1 := mkBranch_spec (B := B) hy hl hrll (by omega) (by omega) (by omega) (by omega)
          rcases h1_eq : mkBranch yOf l rll with ⟨L1, s1⟩
          rw [h1_eq] at hmk1; dsimp only at hmk1
          rcases hmk1 with ⟨hL1V, hL1min, hL1max, hL1h, hL1sz, hs1⟩
          have hmk2 := mkBranch_spec (B := B) hy hrlr hrr (by omega) (by omega) (by omega)
            (by omega)
          rcases h2_eq : mkBranch yOf rlr rr with ⟨R1, s2⟩
          rw [h2_eq] at hmk2; dsimp only at hmk2
          rcases hmk2 with ⟨hR1V, hR1min, hR1max, hR1h, hR1sz, hs2⟩
          have hmk3 := mkBranch_spec (B := B) hy hL1V hR1V (by omega) (by omega) (by omega)
            (by omega)
          rcases h3_eq : mkBranch yOf L1 R1 with ⟨top, s3⟩
          rw [h3_eq] at hmk3; dsimp only at hmk3 ⊢
          rcases hmk3 with ⟨htopV, htopMin, htopMax, htopH, htopSz, hs3⟩
          exact ⟨htopV, by omega, by omega, by omega, by omega, fun h => by omega, by omega,
            by omega⟩
  · rw [ite_eq_right_iff.mpr fun h => absurd h hrbig]
    have hmk := mkBranch_spec (B := B) hy hl hr hcont h1 (by omega) hB
    rcases hmk_eq : mkBranch yOf l r with ⟨res, st⟩
    rw [hmk_eq] at hmk; dsimp only at hmk ⊢
    rcases hmk with ⟨hV, hmin, hmax, hh, hsz, hst⟩
    exact ⟨hV, hmin, hmax, by omega, by omega, fun _ => hh, hsz, by omega⟩

/-- **Operation (ii) on $\mathcal{T}$ (`main.tex:489`)**: appends a new rightmost leaf `xNew`
(`= t.maxX + 1`) along the right spine and restores AVL balance + upper hulls in $O(\log^3 n)$
worst-case time. -/
@[expose] def appendLeaf (yOf : ℕ → ℤ × ℕ) (xNew : ℕ) : OvLTree → OvLTree × ℕ
  | leaf x => mkBranch yOf (leaf x) (leaf xNew)
  | branch _ _ _ _ l r =>
    let (r', st1) := appendLeaf yOf xNew r
    let (res, st2) := balanceRight yOf l r'
    (res, st1 + st2 + 1)

lemma appendLeaf_spec {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY B : ℕ} (xNew : ℕ)
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY) :
    ∀ {t : OvLTree}, t.Valid f → xNew = t.maxX + 1 → t.size + 1 ≤ B →
      let (t', st) := appendLeaf yOf xNew t
      t'.Valid f ∧ t'.minX = t.minX ∧ t'.maxX = xNew ∧
      t.height ≤ t'.height ∧ t'.height ≤ t.height + 1 ∧ t'.size = t.size + 1 ∧
      st ≤ (t.height + 1) * (3 * ((4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 2) + 1)
  | leaf x, _, hx, hB => by
    dsimp only [appendLeaf]
    have hmk := mkBranch_spec (B := B) hy (l := leaf x) (r := leaf xNew) trivial trivial
      hx.symm (by simp [height_leaf]) (by simp [height_leaf]) hB
    rcases hmk_eq : mkBranch yOf (leaf x) (leaf xNew) with ⟨res, st⟩
    rw [hmk_eq] at hmk; dsimp only at hmk ⊢
    rcases hmk with ⟨hV, hmin, hmax, hh, hsz, hst⟩
    refine ⟨hV, hmin, hmax, by simp [height_leaf], by simp [height_leaf, hh], hsz, ?_⟩
    rw [height_leaf]; omega
  | branch lo hi h hu l r, ⟨hl, hr, hlo, hmid, hhi, hh, h1, h2, _, _, _⟩, hx, hB => by
    dsimp only [appendLeaf]
    have ihr := appendLeaf_spec (B := B) xNew hy hr (by rw [maxX_branch, hhi] at hx; exact hx)
      (by rw [size_branch] at hB; omega)
    rcases haR : appendLeaf yOf xNew r with ⟨r', st1⟩
    rw [haR] at ihr; dsimp only at ihr
    rcases ihr with ⟨hr'V, hr'min, hr'max, hr'lo, hr'hi, hr'sz, hst1⟩
    have hbal := balanceRight_spec (B := B) hy hl hr'V (by omega) (by omega) (by omega)
      (by rw [size_branch] at hB; omega)
    rcases hb_eq : balanceRight yOf l r' with ⟨res, st2⟩
    rw [hb_eq] at hbal; dsimp only at hbal ⊢
    rcases hbal with ⟨hresV, hresMin, hresMax, hresLo, hresHi, hresEq, hresSz, hst2⟩
    set K := 3 * ((4 * Nat.log 2 (B + 1) + 1) * (6 * costY + 24) + 2) + 1
    refine ⟨hresV, by rw [hresMin, hlo, minX_branch], by rw [hresMax, hr'max], ?_,
      by rw [height_branch, hh]; omega, by rw [hresSz, hr'sz, size_branch]; omega, ?_⟩
    · rw [height_branch, hh]
      by_cases hbal' : r'.height ≤ l.height + 1
      · have := hresEq hbal'; omega
      · omega
    · rw [height_branch, hh]
      have hle : r.height + 1 ≤ max l.height r.height + 1 := by omega
      have hmul := Nat.mul_le_mul_right K hle
      have hexp : (max l.height r.height + 1 + 1) * K =
          (max l.height r.height + 1) * K + K := by ring
      omega

end OvLTree

/-! ### Part 3: Combined $(\mathcal{T}_c, \mathcal{T})$ Structure & Lemma `lemma:op-worstcase` -/

/-- Paired $(\mathcal{T}_c, \mathcal{T})$ data structure of Section 5.4 (`main.tex:476-498`):
`counts` is the lazy range-add AVL tree $\mathcal{T}_c$ storing `c[1..R]` (0-indexed at `0..R-1`),
`tree` is the Overmars–van Leeuwen tree $\mathcal{T}$ caching $x$-only hulls over `[1..R]`, and
`rCur = R`. -/
structure WorstCaseHullDS where
  /-- Lazy range-add AVL count tree $\mathcal{T}_c$ storing $c[1..R]$ at indices `0..R-1`. -/
  counts : LazyCountTree
  /-- Overmars–van Leeuwen tree $\mathcal{T}$ caching key-only upper hulls over `[1..R]`. -/
  tree : OvLTree
  /-- Current right border $R$. -/
  rCur : ℕ

namespace WorstCaseHullDS

/-- Single-point `(1, y1)` initialization. -/
@[expose] def singleton (y1 : ℤ) : WorstCaseHullDS :=
  { counts := LazyCountTree.singleton y1, tree := OvLTree.leaf 1, rCur := 1 }

/-- 1-based $y$-coordinate oracle querying $\mathcal{T}_c$ at 0-based index `k - 1`, returning
`(0, 1)` outside `[1..counts.size]`. -/
@[expose] def yOracle (counts : LazyCountTree) (k : ℕ) : ℤ × ℕ :=
  if 1 ≤ k && k ≤ counts.size then counts.lookup 0 (k - 1) else (0, 1)

/-- Operation (i) on $(\mathcal{T}_c, \mathcal{T})$: add `+1` to all `c[k]` for `a ≤ k ≤ rCur`
and update the single straddling root-to-leaf path in $\mathcal{T}$. -/
@[expose] def op1Shift (ds : WorstCaseHullDS) (a : ℕ) : WorstCaseHullDS × ℕ :=
  let (counts', st1) := ds.counts.rangeAdd (a - 1) (ds.rCur - 1)
  let (tree', st2) := ds.tree.updateShift (yOracle counts') a
  ({ counts := counts', tree := tree', rCur := ds.rCur }, st1 + st2 + 1)

/-- Operation (ii) on $(\mathcal{T}_c, \mathcal{T})$: append a new rightmost point
`(rCur + 1, yNew)` to both $\mathcal{T}_c$ and $\mathcal{T}$. -/
@[expose] def op2Append (ds : WorstCaseHullDS) (yNew : ℤ) : WorstCaseHullDS × ℕ :=
  let (counts', st1) := ds.counts.append yNew
  let (tree', st2) := ds.tree.appendLeaf (yOracle counts') (ds.rCur + 1)
  ({ counts := counts', tree := tree', rCur := ds.rCur + 1 }, st1 + st2 + 1)

/-- Tangent query from the origin `(0, 0)` to the root upper hull `ds.tree.hull`, returning
`(k*, y*, steps)`. -/
@[expose] def queryTangent (ds : WorstCaseHullDS) : ℕ × ℤ × ℕ :=
  let yOf := yOracle ds.counts
  let (kStar, st1) := KeyHullTree.tangentAux yOf (0, 0) 1 ds.tree.hull
  let (yStar, st2) := yOf kStar
  (kStar, yStar, st1 + st2 + 1)

/-- Joint invariant of `WorstCaseHullDS` for `R ≥ 1` and point sequence `f : ℕ → ℤ` (supported on
`1 ≤ k ≤ R`, zero outside). -/
def Valid (R : ℕ) (f : ℕ → ℤ) (ds : WorstCaseHullDS) : Prop :=
  1 ≤ R ∧
  ds.rCur = R ∧
  ds.counts.ShapeValid ∧
  ds.counts.toList 0 = (List.range' 1 R).map f ∧
  ds.tree.Valid (fun k => if 1 ≤ k ∧ k ≤ R then f k else 0) ∧
  ds.tree.minX = 1 ∧
  ds.tree.maxX = R

lemma singleton_valid (y1 : ℤ) (f : ℕ → ℤ) (hf1 : f 1 = y1) :
    Valid 1 f (singleton y1) := by
  refine ⟨le_rfl, rfl, ?_, ?_, trivial, rfl, rfl⟩
  · exact LazyCountTree.shapeValid_mkNode (l := .nil) (r := .nil) trivial trivial
      (by simp [LazyCountTree.height_nil]) (by simp [LazyCountTree.height_nil])
  · simp [singleton, LazyCountTree.toList_singleton, hf1]

lemma yOracle_spec {counts : LazyCountTree} {R : ℕ} {f : ℕ → ℤ}
    (hV : counts.ShapeValid) (htl : counts.toList 0 = (List.range' 1 R).map f) :
    ∀ k, (yOracle counts k).1 = (if 1 ≤ k ∧ k ≤ R then f k else 0) ∧
      (yOracle counts k).2 ≤ 2 * Nat.log 2 (R + 1) + 2 := by
  intro k
  have hsz : counts.size = R := by
    rw [hV.size_eq_length 0, htl, List.length_map, List.length_range']
  have hh : counts.height ≤ 2 * Nat.log 2 (R + 1) + 1 := by
    simpa [hsz] using hV.height_le_two_mul_log
  dsimp only [yOracle]
  by_cases hk : 1 ≤ k ∧ k ≤ R
  · have hkb : (decide (1 ≤ k) && decide (k ≤ counts.size)) = true := by simp [hk, hsz]
    rw [ite_eq_left_iff.mpr fun h => absurd hkb h, ite_eq_left_iff.mpr fun h => absurd hk h]
    have hlt : k - 1 < (counts.toList 0).length := by rw [htl]; simp; omega
    have hlu := LazyCountTree.lookup_spec hV 0 hlt
    rcases hl : counts.lookup 0 (k - 1) with ⟨res, st⟩
    rw [hl] at hlu; dsimp only at hlu ⊢
    refine ⟨?_, by omega⟩
    rw [hlu.1]
    simp only [htl, List.getElem_map, List.getElem_range']
    congr 1; omega
  · have hkb : ¬ ((decide (1 ≤ k) && decide (k ≤ counts.size)) = true) := by simp [hk, hsz]
    rw [ite_eq_right_iff.mpr fun h => absurd h hkb, ite_eq_right_iff.mpr fun h => absurd h hk]
    exact ⟨rfl, by omega⟩

private lemma op1_cubic_arith {L st1 st2 th ch : ℕ}
    (hch : ch ≤ 2 * L + 1) (hth : th ≤ 2 * L + 1)
    (h1 : st1 ≤ 4 * ch + 1)
    (h2 : st2 ≤ (th + 1) * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2)) :
    st1 + st2 + 1 ≤ 450 * (L + 1) ^ 3 := by
  have hM : (4 * L + 1) * (6 * (2 * L + 2) + 24) + 2 ≤ 150 * (L + 1) ^ 2 := by nlinarith
  have h2' : st2 ≤ (2 * (L + 1)) * (150 * (L + 1) ^ 2) :=
    le_trans h2 (Nat.mul_le_mul (by omega) hM)
  have hcube : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
  nlinarith

private lemma op2_cubic_arith {L st1 st2 th ch : ℕ}
    (hch : ch ≤ 2 * L + 1) (hth : th ≤ 2 * L + 1)
    (h1 : st1 ≤ 2 * ch + 1)
    (h2 : st2 ≤ (th + 1) * (3 * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2) + 1)) :
    st1 + st2 + 1 ≤ 1350 * (L + 1) ^ 3 := by
  have hM : 3 * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2) + 1 ≤ 451 * (L + 1) ^ 2 := by
    nlinarith
  have h2' : st2 ≤ (2 * (L + 1)) * (451 * (L + 1) ^ 2) :=
    le_trans h2 (Nat.mul_le_mul (by omega) hM)
  have hcube : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
  nlinarith

private lemma query_sq_arith {L st1 st2 hh : ℕ}
    (hhh : hh ≤ 2 * L)
    (h1 : st1 ≤ (hh + 1) * (3 * (2 * L + 2) + 6))
    (h2 : st2 ≤ 2 * L + 2) :
    st1 + st2 + 1 ≤ 40 * (L + 1) ^ 2 := by
  have h1' : st1 ≤ (2 * (L + 1)) * (12 * (L + 1)) :=
    le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
  nlinarith

lemma op1Shift_spec {R : ℕ} {f : ℕ → ℤ} {ds : WorstCaseHullDS} (hV : ds.Valid R f)
    {a : ℕ} (ha1 : 1 ≤ a) :
    let (ds', st) := ds.op1Shift a
    ds'.Valid R (fun k => f k + if a ≤ k then 1 else 0) ∧
    st ≤ 450 * (Nat.log 2 (R + 2) + 1) ^ 3 := by
  rcases hV with ⟨hR1, hrEq, hcV, hcTo, htV, htMin, htMax⟩
  dsimp only [op1Shift]
  rw [hrEq]
  have hra := LazyCountTree.rangeAdd_spec hcV (a - 1) (R - 1)
  rcases hra_eq : ds.counts.rangeAdd (a - 1) (R - 1) with ⟨counts', st1⟩
  rw [hra_eq] at hra; dsimp only at hra
  rcases hra with ⟨hc'V, _, _, hc'To_all, _, hst1⟩
  set g : ℕ → ℤ := fun k => f k + if a ≤ k then 1 else 0
  have hc'To : counts'.toList 0 = (List.range' 1 R).map g := by
    rw [hc'To_all 0, hcTo]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    rw [List.getElem_mapIdx, List.getElem_map, List.getElem_map, List.getElem_range']
    have hjR : j < R := by simpa only [List.length_map, List.length_range'] using hj2
    have hiff : (a - 1 ≤ j ∧ j ≤ R - 1) ↔ a ≤ 1 + j := by omega
    dsimp only [g]
    simp only [one_mul]
    rw [if_congr hiff rfl rfl]
  have hy := yOracle_spec hc'V hc'To
  have htsz : ds.tree.size = R := by
    have := htV.minX_le_maxX_and_size.2; omega
  have hup := OvLTree.updateShift_spec (B := R) a hy htV (by omega) fun k hk1 hk2 => by
    rw [htMin] at hk1; rw [htMax] at hk2
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h,
      ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h]
  rcases hup_eq : ds.tree.updateShift (yOracle counts') a with ⟨tree', st2⟩
  rw [hup_eq] at hup; dsimp only at hup ⊢
  rcases hup with ⟨ht'V, ht'Min, ht'Max, _, _, hst2⟩
  refine ⟨⟨hR1, rfl, hc'V, hc'To, ht'V, by rw [ht'Min, htMin], by rw [ht'Max, htMax]⟩, ?_⟩
  set L := Nat.log 2 (R + 2)
  have hlog1 : Nat.log 2 (R + 1) ≤ L := Nat.log_mono_right (by omega)
  have hlog0 : Nat.log 2 R ≤ L := Nat.log_mono_right (by omega)
  have hcsz : ds.counts.size = R := by
    rw [hcV.size_eq_length 0, hcTo, List.length_map, List.length_range']
  have hch : ds.counts.height ≤ 2 * L + 1 := by
    have := hcV.height_le_two_mul_log; rw [hcsz] at this; omega
  have hth : ds.tree.height ≤ 2 * L + 1 := by
    have := htV.height_le_two_mul_log; rw [htsz] at this; omega
  have hst2' : st2 ≤ (ds.tree.height + 1) * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2) := by
    have hM : (4 * Nat.log 2 (R + 1) + 1) * (6 * (2 * Nat.log 2 (R + 1) + 2) + 24) + 2 ≤
        (4 * L + 1) * (6 * (2 * L + 2) + 24) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
    exact le_trans hst2 (Nat.mul_le_mul_left _ hM)
  exact op1_cubic_arith hch hth hst1 hst2'

lemma op2Append_spec {R : ℕ} {f : ℕ → ℤ} {ds : WorstCaseHullDS} (hV : ds.Valid R f)
    (yNew : ℤ) :
    let (ds', st) := ds.op2Append yNew
    ds'.Valid (R + 1) (fun k => if k = R + 1 then yNew else f k) ∧
    st ≤ 1350 * (Nat.log 2 (R + 2) + 1) ^ 3 := by
  rcases hV with ⟨hR1, hrEq, hcV, hcTo, htV, htMin, htMax⟩
  dsimp only [op2Append]
  rw [hrEq]
  have happ := LazyCountTree.append_spec hcV yNew
  rcases happ_eq : ds.counts.append yNew with ⟨counts', st1⟩
  rw [happ_eq] at happ; dsimp only at happ
  rcases happ with ⟨hc'V, hc'To_raw, _, _, hst1⟩
  set g : ℕ → ℤ := fun k => if k = R + 1 then yNew else f k
  have hc'To : counts'.toList 0 = (List.range' 1 (R + 1)).map g := by
    rw [hc'To_raw, hcTo, List.range'_concat, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range'] at hk
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (by omega)]
    · simp [g, show 1 + R = R + 1 by omega]
  have hy := yOracle_spec hc'V hc'To
  have htsz : ds.tree.size = R := by
    have := htV.minX_le_maxX_and_size.2; omega
  have htV_g : ds.tree.Valid (fun k => if 1 ≤ k ∧ k ≤ R + 1 then g k else 0) :=
    htV.of_const_shift (d := 0) fun k hk1 hk2 => by
      rw [htMin] at hk1; rw [htMax] at hk2
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hk1, by omega⟩ h,
        ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h]
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (by omega), add_zero]
  have hal := OvLTree.appendLeaf_spec (B := R + 1) (R + 1) hy htV_g (by omega) (by omega)
  rcases hal_eq : ds.tree.appendLeaf (yOracle counts') (R + 1) with ⟨tree', st2⟩
  rw [hal_eq] at hal; dsimp only at hal ⊢
  rcases hal with ⟨ht'V, ht'Min, ht'Max, _, _, _, hst2⟩
  refine ⟨⟨by omega, rfl, hc'V, hc'To, ht'V, by rw [ht'Min, htMin], ht'Max⟩, ?_⟩
  set L := Nat.log 2 (R + 2)
  have hlog1 : Nat.log 2 (R + 1) ≤ L := Nat.log_mono_right (by omega)
  have hlog0 : Nat.log 2 R ≤ L := Nat.log_mono_right (by omega)
  have hcsz : ds.counts.size = R := by
    rw [hcV.size_eq_length 0, hcTo, List.length_map, List.length_range']
  have hch : ds.counts.height ≤ 2 * L + 1 := by
    have := hcV.height_le_two_mul_log; rw [hcsz] at this; omega
  have hth : ds.tree.height ≤ 2 * L + 1 := by
    have := htV.height_le_two_mul_log; rw [htsz] at this; omega
  have hst2' : st2 ≤ (ds.tree.height + 1) *
      (3 * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2) + 1) := by
    have hM : 3 * ((4 * Nat.log 2 (R + 1 + 1) + 1) *
        (6 * (2 * Nat.log 2 (R + 1 + 1) + 2) + 24) + 2) + 1 ≤
        3 * ((4 * L + 1) * (6 * (2 * L + 2) + 24) + 2) + 1 := by
      have heq : R + 1 + 1 = R + 2 := by omega
      rw [heq]
    exact le_trans hst2 (Nat.mul_le_mul_left _ hM)
  exact op2_cubic_arith hch hth hst1 hst2'

lemma queryTangent_spec {R : ℕ} {f : ℕ → ℤ} {ds : WorstCaseHullDS} (hV : ds.Valid R f) :
    let (kStar, yStar, st) := ds.queryTangent
    1 ≤ kStar ∧ kStar ≤ R ∧ yStar = f kStar ∧
    (∀ k, 1 ≤ k → k ≤ R → f k * (kStar : ℤ) ≤ yStar * (k : ℤ)) ∧
    st ≤ 40 * (Nat.log 2 (R + 2) + 1) ^ 2 := by
  rcases hV with ⟨hR1, _, hcV, hcTo, htV, htMin, htMax⟩
  set f' : ℕ → ℤ := fun k => if 1 ≤ k ∧ k ≤ R then f k else 0
  have hy : ∀ k, (yOracle ds.counts k).1 = f' k ∧
      (yOracle ds.counts k).2 ≤ 2 * Nat.log 2 (R + 1) + 2 := yOracle_spec hcV hcTo
  dsimp only [queryTangent]
  have hhuV := htV.hull_valid
  have het := KeyHullTree.eval_tangentAux (f := f') hy (0, 0) ds.tree.hull 1 hhuV.1
  rcases ht_eq : KeyHullTree.tangentAux (yOracle ds.counts) (0, 0) 1 ds.tree.hull with ⟨kStar, st1⟩
  rw [ht_eq] at het; dsimp only at het
  rw [Nat.cast_one] at het
  have hyk := hy kStar
  rcases hy_eq : yOracle ds.counts kStar with ⟨yStar, st2⟩
  rw [hy_eq] at hyk; dsimp only at hyk ⊢
  have hne : (ds.tree.hull.eval f').toList ≠ [] := by
    intro hemp
    have h1 := htV.hull_dominates 1 (by omega) (by omega)
    rw [hemp] at h1; exact h1.elim
  have hposX : ∀ p ∈ (ds.tree.hull.eval f').toList, ((0 : ℤ), (0 : ℤ)).1 < p.1 := by
    intro p hp
    rw [KeyHullTree.eval_toList, List.mem_map] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have := htV.hull_mem_range k hk
    dsimp only; omega
  obtain ⟨idx, hidx, htan_eq, hleft, hright⟩ :=
    HullTree.tangentAux_spec (0, 0) ((1 : ℤ), f' 1) hhuV hne hposX
  have hk_mem_eval : ((kStar : ℤ), f' kStar) ∈ (ds.tree.hull.eval f').toList := by
    rw [het.1, htan_eq]; exact List.getElem_mem hidx
  have hk_range : 1 ≤ kStar ∧ kStar ≤ R := by
    rw [KeyHullTree.eval_toList, List.mem_map] at hk_mem_eval
    rcases hk_mem_eval with ⟨k, hk, heq⟩
    have hkeq : k = kStar := by exact_mod_cast (Prod.mk.inj heq).1
    subst hkeq
    have := htV.hull_mem_range k hk; omega
  have hyStar_eq : yStar = f kStar := by
    rw [hyk.1]; dsimp only [f']
    rw [ite_eq_left_iff.mpr fun h => absurd hk_range h]
  have hmax : ∀ k, 1 ≤ k → k ≤ R → f k * (kStar : ℤ) ≤ yStar * (k : ℤ) := by
    intro k hk1 hkR
    have hdom := htV.hull_dominates k (by omega) (by omega)
    have hopt := hhuV.2.tangent_maximizes_slope (0, 0) hidx hposX hleft hright hdom
    have hcr := hopt.2
    rw [← htan_eq, ← het.1] at hcr
    have hf'k : f' k = f k := by
      dsimp only [f']; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hkR⟩ h]
    have hf'kS : f' kStar = yStar := by rw [← hyk.1]
    rw [hf'k, hf'kS] at hcr
    rw [cross_eq_det] at hcr; linarith
  have htsz : ds.tree.size = R := by
    have := htV.minX_le_maxX_and_size.2; omega
  set L := Nat.log 2 (R + 2)
  have hlog1 : Nat.log 2 (R + 1) ≤ L := Nat.log_mono_right (by omega)
  have hhh : ds.tree.hull.height ≤ 2 * L := by
    have := htV.hull_height_le; rw [htsz] at this; omega
  have hst1' : st1 ≤ (ds.tree.hull.height + 1) * (3 * (2 * L + 2) + 6) :=
    le_trans het.2 (Nat.mul_le_mul_left _ (by omega))
  exact ⟨hk_range.1, hk_range.2, hyStar_eq, hmax,
    query_sq_arith hhh hst1' (by omega)⟩

end WorstCaseHullDS

/-- **Lemma `lemma:op-worstcase` (`main.tex:494`)**: Both Operations (i) and (ii) on the paired
$(\mathcal{T}_c, \mathcal{T})$ data structure (`WorstCaseHullDS`) preserve validity and run in
$O(\log^3 n)$ worst-case atomic steps, while tangent queries from the origin run in $O(\log^2 n)$
worst-case atomic steps. -/
theorem lemma_op_worstcase {R : ℕ} {f : ℕ → ℤ} {ds : WorstCaseHullDS}
    (hV : ds.Valid R f) :
    (∀ a, 1 ≤ a → a ≤ R →
      let (ds', st) := ds.op1Shift a
      ds'.Valid R (fun k => f k + if a ≤ k then 1 else 0) ∧
      st ≤ 450 * (Nat.log 2 (R + 2) + 1) ^ 3) ∧
    (∀ yNew : ℤ,
      let (ds', st) := ds.op2Append yNew
      ds'.Valid (R + 1) (fun k => if k = R + 1 then yNew else f k) ∧
      st ≤ 1350 * (Nat.log 2 (R + 2) + 1) ^ 3) ∧
    (let (kStar, yStar, st) := ds.queryTangent;
      1 ≤ kStar ∧ kStar ≤ R ∧ yStar = f kStar ∧
      (∀ k, 1 ≤ k → k ≤ R → f k * (kStar : ℤ) ≤ yStar * (k : ℤ)) ∧
      st ≤ 40 * (Nat.log 2 (R + 2) + 1) ^ 2) :=
  ⟨fun _ ha1 _ => ds.op1Shift_spec hV ha1,
   fun yNew => ds.op2Append_spec hV yNew,
   ds.queryTangent_spec hV⟩

/-! ### Part 4: Full Online Algorithm and Theorem `thm:worst-case` (`main.tex:502`) -/

/-- Full online state for worst-case $O(\log^3 n)$ computation of normalized substring complexity
$\delta(w)$ (Section 5.4, `main.tex:500-505`), pairing the worst-case $O(\log n)$ $\alpha$-state
(`OnlineAlphaState α`) with the $(\mathcal{T}_c, \mathcal{T})$ convex-hull structure
(`WorstCaseHullDS`). -/
structure WorstCaseState (α : Type*) where
  /-- Worst-case $O(\log n)$ online $\alpha_i$ tracker. -/
  alphaState : OnlineAlphaState α
  /-- Paired $(\mathcal{T}_c, \mathcal{T})$ convex-hull structure over `[1..R]`. -/
  ds : WorstCaseHullDS
  /-- Length $|w|$ of the processed prefix. -/
  len : ℕ

namespace WorstCaseState

variable {α : Type*}

/-- Empty-word initial state. -/
@[expose] def init : WorstCaseState α :=
  { alphaState := OnlineAlphaState.init, ds := WorstCaseHullDS.singleton 0, len := 0 }

/-- Single online character append step returning `(newState, δ(w ++ [c]), atomicSteps)`. -/
def step [LinearOrder α] (s : WorstCaseState α) (c : α) : WorstCaseState α × ℚ × ℕ :=
  let (alphaState', aNew, stAlpha) := s.alphaState.step c
  if s.len == 0 then
    ({ alphaState := alphaState', ds := WorstCaseHullDS.singleton 1, len := 1 },
      (1 : ℚ), stAlpha + 5)
  else if aNew == s.ds.rCur + 1 then
    -- Operation (ii): `α(w ++ [c]) = R(w) + 1`, append `(R + 1, c_w[R])`!
    let (cLast, stL) := WorstCaseHullDS.yOracle s.ds.counts s.ds.rCur
    let (ds', stUpd) := s.ds.op2Append cLast
    let (kStar, yStar, stQ) := ds'.queryTangent
    ({ alphaState := alphaState', ds := ds', len := s.len + 1 },
      (yStar : ℚ) / (kStar : ℚ), stAlpha + stL + stUpd + stQ + 5)
  else
    -- Operation (i): `α(w ++ [c]) ≤ R(w)`, increment `c[aNew..R]` by `+1`!
    let (ds', stUpd) := s.ds.op1Shift aNew
    let (kStar, yStar, stQ) := ds'.queryTangent
    ({ alphaState := alphaState', ds := ds', len := s.len + 1 },
      (yStar : ℚ) / (kStar : ℚ), stAlpha + stUpd + stQ + 5)

/-- Online processing of an entire word `w`, returning `(finalState, prefixDeltas, totalSteps)`. -/
def runWord [LinearOrder α] (s : WorstCaseState α) : List α → WorstCaseState α × List ℚ × ℕ
  | [] => (s, [], 0)
  | c :: cs =>
    let (s1, q, st1) := s.step c
    let (s2, qs, st2) := runWord s1 cs
    (s2, q :: qs, st1 + st2)

/-- Inductive invariant of `WorstCaseState α`. -/
def Inv [LinearOrder α] (w : List α) (s : WorstCaseState α) : Prop :=
  s.alphaState.Inv w ∧
  s.len = w.length ∧
  (1 ≤ w.length → s.ds.Valid (rightBorder w) (fun k => (substrCount w k : ℤ)))

lemma init_inv [LinearOrder α] : Inv ([] : List α) (init (α := α)) :=
  ⟨OnlineAlphaState.init_inv, rfl, fun hw => by simp at hw⟩

private lemma wc_arith_step1 {stAlpha : ℕ}
    (hA : stAlpha ≤ 6050 * Nat.log 2 (0 + 2) + 49000) :
    stAlpha + 5 ≤ 7600 * (Nat.log 2 (0 + 2) + 1) ^ 3 + 50000 := by
  have hlog : Nat.log 2 2 = 1 := by decide
  rw [Nat.zero_add, hlog] at hA ⊢; omega

private lemma wc_arith_op2 {L R stAlpha stL stUpd stQ : ℕ}
    (hA : stAlpha ≤ 6050 * L + 49000)
    (hL : stL ≤ 2 * Nat.log 2 (R + 1) + 2)
    (hUpd : stUpd ≤ 1350 * (Nat.log 2 (R + 2) + 1) ^ 3)
    (hQ : stQ ≤ 40 * (Nat.log 2 (R + 1 + 2) + 1) ^ 2)
    (hRlog : Nat.log 2 (R + 2) ≤ L)
    (hRlog1 : Nat.log 2 (R + 1 + 2) ≤ L + 1) :
    stAlpha + stL + stUpd + stQ + 5 ≤ 7600 * (L + 1) ^ 3 + 50000 := by
  have hL0 : Nat.log 2 (R + 1) ≤ L := le_trans (Nat.log_mono_right (by omega)) hRlog
  have hUpd' : stUpd ≤ 1350 * (L + 1) ^ 3 :=
    le_trans hUpd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
  have hQ' : stQ ≤ 40 * (L + 2) ^ 2 :=
    le_trans hQ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hA' : stAlpha ≤ 6050 * (L + 1) ^ 3 + 49000 := by
    have h1 : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have h2 : L + 1 ≤ (L + 1) ^ 3 := by nlinarith
    omega
  have hQ'' : 40 * (L + 2) ^ 2 ≤ 160 * (L + 1) ^ 3 := by
    have h1 : (L + 2) ^ 2 ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have h2 : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have h3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
      rw [h2]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL' : stL ≤ 2 * (L + 1) ^ 3 := by
    have h1 : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have h2 : L + 1 ≤ (L + 1) ^ 3 := by nlinarith
    omega
  omega

private lemma wc_arith_op1 {L R stAlpha stUpd stQ : ℕ}
    (hA : stAlpha ≤ 6050 * L + 49000)
    (hUpd : stUpd ≤ 450 * (Nat.log 2 (R + 2) + 1) ^ 3)
    (hQ : stQ ≤ 40 * (Nat.log 2 (R + 2) + 1) ^ 2)
    (hRlog : Nat.log 2 (R + 2) ≤ L) :
    stAlpha + stUpd + stQ + 5 ≤ 7600 * (L + 1) ^ 3 + 50000 := by
  have hUpd' : stUpd ≤ 450 * (L + 1) ^ 3 :=
    le_trans hUpd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
  have hQ' : stQ ≤ 40 * (L + 1) ^ 2 :=
    le_trans hQ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hA' : stAlpha ≤ 6050 * (L + 1) ^ 3 + 49000 := by
    have h1 : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have h2 : L + 1 ≤ (L + 1) ^ 3 := by nlinarith
    omega
  have hQ'' : 40 * (L + 1) ^ 2 ≤ 40 * (L + 1) ^ 3 := by
    have h1 : (L + 1) ^ 3 = (L + 1) * (L + 1) ^ 2 := by ring
    have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := by
      rw [h1]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

private lemma tangent_ratio_eq_delta [DecidableEq α] {w : List α} (hw : 1 ≤ w.length)
    {kStar : ℕ} {yStar : ℤ}
    (hk1 : 1 ≤ kStar) (hkR : kStar ≤ rightBorder w)
    (hy : yStar = (substrCount w kStar : ℤ))
    (hmax : ∀ k, 1 ≤ k → k ≤ rightBorder w →
      (substrCount w k : ℤ) * (kStar : ℤ) ≤ yStar * (k : ℤ)) :
    (((yStar : ℚ) / (kStar : ℚ) : ℚ) : ℝ) = normSubstrComplexity w := by
  refine normSubstrComplexity_eq_of_bounds hw ?_ ?_
  · intro k hk1' hkR'
    have hcr := hmax k hk1' hkR'
    have hcrQ : (substrCount w k : ℚ) * (kStar : ℚ) ≤ (yStar : ℚ) * (k : ℚ) := by
      exact_mod_cast hcr
    have hk_posQ : (0 : ℚ) < (k : ℚ) := by positivity
    have hkS_posQ : (0 : ℚ) < (kStar : ℚ) := by positivity
    rw [div_le_div_iff₀ hk_posQ hkS_posQ]
    linarith
  · rw [hy]
    push_cast
    exact div_le_normSubstrComplexity hk1 (le_trans hkR (rightBorder_le_length w))

/-- Exact correctness and worst-case $O(\log^3 n)$ atomic-step bound for `WorstCaseState.step`. -/
theorem step_spec [LinearOrder α] {w : List α} {s : WorstCaseState α}
    (hInv : s.Inv w) (c : α) :
    let (s', out, st) := s.step c
    s'.Inv (w ++ [c]) ∧
    ((out : ℚ) : ℝ) = normSubstrComplexity (w ++ [c]) ∧
    st ≤ 7600 * (Nat.log 2 (w.length + 2) + 1) ^ 3 + 50000 := by
  rcases hInv with ⟨hA_inv, hlen, hDS⟩
  unfold step
  have hA := OnlineAlphaState.step_spec hA_inv c
  rcases hA_eq : s.alphaState.step c with ⟨alphaState', aNew, stAlpha⟩
  rw [hA_eq] at hA; dsimp only at hA ⊢
  rcases hA with ⟨hA'_inv, haNew_eq, hstAlpha⟩
  clear hA_inv
  revert hA'_inv
  by_cases hw_nil : w = []
  · subst hw_nil
    have hlen0 : (s.len == 0) = true := beq_iff_eq.mpr hlen
    rw [ite_eq_left_iff.mpr fun h => absurd hlen0 h]
    dsimp only
    have hR1 : rightBorder [c] = 1 := by
      have h1 : 1 ≤ rightBorder [c] := rightBorder_pos (by simp)
      have h2 : rightBorder [c] ≤ ([c] : List α).length := rightBorder_le_length [c]
      simp at h2; omega
    have hsc1 : substrCount [c] 1 = 1 := by simpa using substrCount_length [c]
    have hdelta1 : ((1 : ℚ) : ℝ) = normSubstrComplexity [c] := by
      refine normSubstrComplexity_eq_of_bounds (w := [c]) (by simp) ?_ ?_
      · intro k hk1 hkR
        rw [hR1] at hkR
        have hk_eq : k = 1 := by omega
        subst hk_eq
        simp [hsc1]
      · have h := div_le_normSubstrComplexity (w := [c]) (k := 1) le_rfl (by simp)
        simpa [hsc1] using h
    intro hA'_inv
    refine ⟨⟨hA'_inv, by simp, fun _ => ?_⟩, hdelta1, wc_arith_step1 hstAlpha⟩
    simp only [List.nil_append]
    rw [hR1]
    exact WorstCaseHullDS.singleton_valid 1 (fun k => (substrCount [c] k : ℤ)) (by simp [hsc1])
  · have hw0_pos : 1 ≤ w.length := List.length_pos_of_ne_nil hw_nil
    set w0 := w
    have hlen_ne : ¬ ((s.len == 0) = true) := by simp [hlen]; omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hlen_ne]
    have hds0 := hDS hw0_pos
    have hrCur_eq : s.ds.rCur = rightBorder w0 := hds0.2.1
    obtain ⟨h2a, h2b⟩ := lemma2_append_substrCount w0 c
    obtain ⟨h3i, h3ii⟩ := lemma3_alpha_append w0 c hw0_pos
    obtain ⟨hev1, hev2, hev3⟩ := lemma3_border_evolution w0 c hw0_pos
    have ha0_pos : 1 ≤ alpha w0 := alpha_pos hw0_pos
    have hR0_pos : 1 ≤ rightBorder w0 := rightBorder_pos hw0_pos
    have hR0_len : rightBorder w0 ≤ w0.length := rightBorder_le_length w0
    have ha'_pos : 1 ≤ alpha (w0 ++ [c]) := alpha_pos (by simp)
    by_cases hop2 : aNew = s.ds.rCur + 1
    · -- **Operation (ii)**: `aNew = R(w0) + 1`, append `(R(w0) + 1, c_{w0}[R(w0)])`!
      have hop2_b : (aNew == s.ds.rCur + 1) = true := beq_iff_eq.mpr hop2
      rw [ite_eq_left_iff.mpr fun h => absurd hop2_b h]
      dsimp only
      have ha'_eq_R1 : alpha (w0 ++ [c]) = rightBorder w0 + 1 := by omega
      have hR'_eq : rightBorder (w0 ++ [c]) = rightBorder w0 + 1 := (hev1 ha'_eq_R1).2
      have hcNew_R' : substrCount (w0 ++ [c]) (rightBorder w0 + 1) =
          substrCount w0 (rightBorder w0) := by
        have h2 := h2b (rightBorder w0 + 1) (by omega) (by omega)
        obtain ⟨_, _, h3, _, _, _⟩ := theorem1_substrCount_shape w0 hw0_pos
        by_cases hlt : rightBorder w0 < w0.length
        · have := h3 (rightBorder w0) le_rfl hlt; omega
        · have heq : rightBorder w0 = w0.length := by omega
          have h0 : substrCount w0 (w0.length + 1) = 0 := substrCount_of_gt (by omega)
          rw [heq, h0] at h2
          rw [heq, substrCount_length]; omega
      have hy0 := WorstCaseHullDS.yOracle_spec hds0.2.2.1 hds0.2.2.2.1 s.ds.rCur
      rcases hl_eq : WorstCaseHullDS.yOracle s.ds.counts s.ds.rCur with ⟨cLast, stL⟩
      rw [hl_eq] at hy0; dsimp only at hy0 ⊢
      have hcLast_eq : cLast = (substrCount w0 (rightBorder w0) : ℤ) := by
        rw [hy0.1, hrCur_eq, ite_eq_left_iff.mpr fun h => absurd ⟨hR0_pos, le_rfl⟩ h]
      have hop := s.ds.op2Append_spec hds0 cLast
      rcases hop_eq : s.ds.op2Append cLast with ⟨ds', stUpd⟩
      rw [hop_eq] at hop; dsimp only at hop ⊢
      rcases hop with ⟨hds'V, hstUpd⟩
      have hds'V' : ds'.Valid (rightBorder (w0 ++ [c]))
          (fun k => (substrCount (w0 ++ [c]) k : ℤ)) := by
        rcases hds'V with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        rw [hR'_eq]
        refine ⟨h1, h2, h3, ?_, ?_, h6, h7⟩
        · rw [h4]
          refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range'] at hk
          by_cases hkeq : k = rightBorder w0 + 1
          · rw [ite_eq_left_iff.mpr fun h => absurd hkeq h, hkeq, hcLast_eq, hcNew_R']
          · rw [ite_eq_right_iff.mpr fun h => absurd h hkeq,
              h2a k (by omega) (by omega)]
        · exact h5.of_const_shift (d := 0) fun k hk1 hk2 => by
            rw [h6] at hk1; rw [h7] at hk2
            rw [ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h,
              ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h, add_zero]
            dsimp only
            by_cases hkeq : k = rightBorder w0 + 1
            · rw [ite_eq_left_iff.mpr fun h => absurd hkeq h, hkeq, hcLast_eq, hcNew_R']
            · rw [ite_eq_right_iff.mpr fun h => absurd h hkeq,
                h2a k (by omega) (by omega)]
      have hq := ds'.queryTangent_spec hds'V'
      rcases hq_eq : ds'.queryTangent with ⟨kStar, yStar, stQ⟩
      rw [hq_eq] at hq; dsimp only at hq ⊢
      rcases hq with ⟨hk1, hkR, hyStar, hmax, hstQ⟩
      have hRlog : Nat.log 2 (rightBorder w0 + 2) ≤ Nat.log 2 (w0.length + 2) :=
        Nat.log_mono_right (by omega)
      have hRlog1 : Nat.log 2 (rightBorder w0 + 1 + 2) ≤ Nat.log 2 (w0.length + 2) + 1 := by
        have h1 : rightBorder w0 + 1 + 2 ≤ 2 * (w0.length + 2) := by omega
        have h2 := Nat.log_mono_right (b := 2) h1
        have h3 : Nat.log 2 (2 * (w0.length + 2)) = Nat.log 2 (w0.length + 2) + 1 := by
          rw [mul_comm]; exact Nat.log_mul_base (by omega) (by omega)
        omega
      rw [hR'_eq] at hstQ
      intro hA'_inv
      refine ⟨⟨hA'_inv, by simp [hlen, w0], fun _ => hds'V'⟩,
        tangent_ratio_eq_delta (w := w0 ++ [c]) (by simp) hk1 hkR hyStar hmax,
        wc_arith_op2 hstAlpha hy0.2 hstUpd hstQ hRlog hRlog1⟩
    · -- **Operation (i)**: `aNew ≠ R(w0) + 1`, so `aNew ≤ R(w0)` and `R(w0 ++ [c]) = R(w0)`!
      have hop2_nb : ¬ ((aNew == s.ds.rCur + 1) = true) := fun h => hop2 (beq_iff_eq.mp h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hop2_nb]
      dsimp only
      have ha'_le_L1 : alpha (w0 ++ [c]) ≤ leftBorder w0 + 1 := by
        rcases h3ii with h | h
        · exact h
        · omega
      have hR'_eq : rightBorder (w0 ++ [c]) = rightBorder w0 := by
        by_cases hleL : alpha (w0 ++ [c]) ≤ leftBorder w0
        · exact (hev3 hleL).2
        · have hLR_lt : leftBorder w0 < rightBorder w0 := by
            have := leftBorder_le_rightBorder w0; omega
          exact (hev2 (by omega) hLR_lt).2
      have hop := s.ds.op1Shift_spec (a := aNew) hds0 (by omega)
      rcases hop_eq : s.ds.op1Shift aNew with ⟨ds', stUpd⟩
      rw [hop_eq] at hop; dsimp only at hop ⊢
      rcases hop with ⟨hds'V, hstUpd⟩
      have hds'V' : ds'.Valid (rightBorder (w0 ++ [c]))
          (fun k => (substrCount (w0 ++ [c]) k : ℤ)) := by
        rcases hds'V with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        rw [hR'_eq]
        refine ⟨h1, h2, h3, ?_, ?_, h6, h7⟩
        · rw [h4]
          refine List.map_congr_left fun k hk => ?_
          rw [List.mem_range'] at hk
          by_cases hka : aNew ≤ k
          · rw [ite_eq_left_iff.mpr fun h => absurd hka h,
              h2b k (by omega) (by omega)]; push_cast; rfl
          · rw [ite_eq_right_iff.mpr fun h => absurd h hka,
              h2a k (by omega) (by omega), add_zero]
        · exact h5.of_const_shift (d := 0) fun k hk1 hk2 => by
            rw [h6] at hk1; rw [h7] at hk2
            rw [ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h,
              ite_eq_left_iff.mpr fun h => absurd ⟨hk1, hk2⟩ h, add_zero]
            dsimp only
            by_cases hka : aNew ≤ k
            · rw [ite_eq_left_iff.mpr fun h => absurd hka h,
                h2b k (by omega) (by omega)]; push_cast; rfl
            · rw [ite_eq_right_iff.mpr fun h => absurd h hka,
                h2a k (by omega) (by omega), add_zero]
      have hq := ds'.queryTangent_spec hds'V'
      rcases hq_eq : ds'.queryTangent with ⟨kStar, yStar, stQ⟩
      rw [hq_eq] at hq; dsimp only at hq ⊢
      rcases hq with ⟨hk1, hkR, hyStar, hmax, hstQ⟩
      have hRlog : Nat.log 2 (rightBorder w0 + 2) ≤ Nat.log 2 (w0.length + 2) :=
        Nat.log_mono_right (by omega)
      rw [hR'_eq] at hstQ
      intro hA'_inv
      refine ⟨⟨hA'_inv, by simp [hlen, w0], fun _ => hds'V'⟩,
        tangent_ratio_eq_delta (w := w0 ++ [c]) (by simp) hk1 hkR hyStar hmax,
        wc_arith_op1 hstAlpha hstUpd hstQ hRlog⟩

end WorstCaseState

/-! ### `Cslib.DataStructure` Worst-Case $O(\log^3 n)$ Bound Certification -/

/-- Native atomic-step execution relation for `WorstCaseState α`. -/
@[expose] def worstCaseDeltaExec (α : Type*) [LinearOrder α] :
    Execution (onlineDeltaSpec α) (WorstCaseState α) (ULift ℕ) :=
  fun s o q s' cost =>
    match o with
    | .append c =>
      q = (s.step c).2.1 ∧ s' = (s.step c).1 ∧ cost = ULift.up (s.step c).2.2

/-- Verified implementation of `onlineDeltaSpec α` by `WorstCaseState α`. -/
def worstCaseDeltaImpl (α : Type*) [LinearOrder α] :
    StateTransitionImpl (onlineDeltaSpec α) (worstCaseDeltaExec α) where
  rep w s := s.Inv w
  total o _ _ := by
    cases o with
    | append c => exact ⟨_, _, _, rfl, rfl, rfl⟩
  correct {w s o q s' cost} hr _ he := by
    cases o with
    | append c =>
      rcases he with ⟨rfl, rfl, rfl⟩
      have hsp := WorstCaseState.step_spec hr c
      rcases hst : s.step c with ⟨sNext, out, st⟩
      rw [hst] at hsp; dsimp only at hsp ⊢
      let w0 : List α := w
      exact ⟨w0 ++ [c], ⟨rfl, hsp.2.1⟩, hsp.1⟩

/-- Initial `WorstCaseState.init` represents the empty word `[]`. -/
theorem worstCaseDelta_init_rep {α : Type*} [LinearOrder α] :
    (worstCaseDeltaImpl α).rep [] WorstCaseState.init :=
  WorstCaseState.init_inv

/-- **Theorem `thm:worst-case` (`main.tex:502`)**:
Normalized substring complexity $\delta(w)$ can be maintained online in worst-case $O(\log^3 n)$
atomic steps per character, certified via `Cslib.DataStructure.Bound` with explicit per-character
worst-case bound `7600 * (⌊log₂(|w| + 2)⌋ + 1) ^ 3 + 50000`. -/
theorem theorem_worst_case_delta (α : Type*) [LinearOrder α] :
    Bound (worstCaseDeltaImpl α) ULift.down
      (fun w _ => 7600 * (Nat.log 2 (w.length + 2) + 1) ^ 3 + 50000) := by
  intro w s o q s' cost hr _ he
  cases o with
  | append c =>
    rcases he with ⟨rfl, rfl, rfl⟩
    have hsp := WorstCaseState.step_spec hr c
    rcases hst : s.step c with ⟨sNext, out, st⟩
    rw [hst] at hsp; dsimp only at hsp ⊢
    exact hsp.2.2

end

end Papers.arxiv_2510_16454

