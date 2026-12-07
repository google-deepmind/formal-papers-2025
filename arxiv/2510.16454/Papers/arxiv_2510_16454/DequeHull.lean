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

public import Papers.arxiv_2510_16454.RebalJob
public import CslibFrontier.DataStructure.StateTransition.Resource

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Time Extremal Dynamic Upper-Hull Deque (`DequeHull`, Theorem `thm:brewer`)

This module formalizes Theorem `thm:brewer` (Brewer, Brodal, and Wang, SoCG 2024) from Section 5.3
of Kucherov and Nekrich (`arXiv:2510.16454`): a real-time data structure maintaining an $x$-monotone
set of planar points under extremal insertions (`pushFront`, `pushBack`) and extremal deletions
(`popFront`, `popBack`) in $O(1)$ worst-case time (`≤ 8200` atomic steps), and upper-hull tangent
queries (`tangent`) in $O(\log n)$ worst-case time (`≤ 8 * ⌊log₂(n + 1)⌋ + 9` atomic steps).

## Main definitions

* `Papers.«arxiv-2510.16454».DequeHull`: real-time two-stack extremal dynamic upper-hull deque.
* `DequeHull.pushFront`, `DequeHull.pushBack`, `DequeHull.popFront`, `DequeHull.popBack`,
  `DequeHull.front?`, `DequeHull.back?`, `DequeHull.tangent`, `DequeHull.Valid`.
* `Papers.«arxiv-2510.16454».dequeHullSpec`, `dequeHullExec`, `dequeHullImpl`:
  `Cslib.DataStructure` state-transition specification and semantic implementation.

## Main results

* `Papers.«arxiv-2510.16454».DequeHull.pushFront_spec`, `pushBack_spec`, `popFront_spec`,
  `popBack_spec`: worst-case $O(1)$ extremal updates (`≤ 8200` atomic steps).
* `Papers.«arxiv-2510.16454».DequeHull.tangent_spec`: worst-case $O(\log n)$ exact upper-hull
  tangent query (`≤ 8 * Nat.log 2 (n + 1) + 9` atomic steps).
* `Papers.«arxiv-2510.16454».theorem_brewer_deque_hull`: `Cslib.DataStructure.Bound` resource
  certificate for Theorem `thm:brewer`.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454, Section 5.3, Theorem `thm:brewer`.
* H. Brewer, G. S. Brodal, and H. Wang, *Dynamic Convex Hulls for Constant-Time Insertion and
  Deletion at Extremities*, SoCG 2024.
-/

public section

namespace Papers.arxiv_2510_16454

open Cslib.DataStructure

private lemma cross_slope_trans_deque {q a b c : ℤ × ℤ} (ha : q.1 < a.1) (hb : q.1 < b.1)
    (hc : q.1 < c.1) (hab : cross q a b ≤ 0) (hbc : cross q b c ≤ 0) :
    cross q a c ≤ 0 := by
  simp only [cross_eq_det] at hab hbc ⊢
  have hid : (b.1 - q.1) * ((a.1 - q.1) * (c.2 - q.2) - (a.2 - q.2) * (c.1 - q.1)) =
      (c.1 - q.1) * ((a.1 - q.1) * (b.2 - q.2) - (a.2 - q.2) * (b.1 - q.1)) +
      (a.1 - q.1) * ((b.1 - q.1) * (c.2 - q.2) - (b.2 - q.2) * (c.1 - q.1)) := by ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ c.1 - q.1) hab
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a.1 - q.1) hbc
  nlinarith

/-! ### Real-Time Two-Stack `DequeHull` -/

/-- Real-time extremal dynamic upper-hull deque maintaining an $x$-monotone set of planar points
as `front.toList ++ back.toList.reverse`, with an optional background `RebalJob`. -/
structure DequeHull where
  /-- Front (left-end) real-time upper-hull stack. -/
  front : HullStack
  /-- Back (right-end) real-time upper-hull stack. -/
  back : HullStack
  /-- Optional incremental background rebalancing job between `front` and `back`. -/
  job : Option RebalJob

namespace DequeHull

/-- Empty real-time upper-hull deque. -/
@[expose] def empty : DequeHull :=
  ⟨.empty true, .empty false, none⟩

/-- Total number of points stored in the deque ($O(1)$ accessor). -/
@[expose] def count (d : DequeHull) : ℕ :=
  d.front.count + d.back.count

/-- Logical sequence of stored points in strictly increasing $x$-order. -/
@[expose] def toList (d : DequeHull) : List (ℤ × ℤ) :=
  d.front.toList ++ d.back.toList.reverse

/-- Minimum-$x$ (front) point of the deque in $O(1)$ worst-case time. -/
@[expose] def front? (d : DequeHull) : Option (ℤ × ℤ) :=
  match d.front.top? with
  | some p => some p
  | none => d.back.top?

/-- Maximum-$x$ (back) point of the deque in $O(1)$ worst-case time. -/
@[expose] def back? (d : DequeHull) : Option (ℤ × ℤ) :=
  match d.back.top? with
  | some p => some p
  | none => d.front.top?

/-- Post-update balance maintenance: if idle and imbalanced (`> 3:1`), either rebuild synchronously
(for `small.count < 16`, $O(1)$) or launch a background `RebalJob`. -/
@[expose] def checkBalance (f b : HullStack) : DequeHull × ℕ :=
  if b.count > 3 * f.count + 1 then
    if f.count < 16 then
      let (ns, nb, c) := syncRebuild true f b
      (⟨ns, nb, none⟩, c)
    else
      (⟨f, b, some (RebalJob.init true f b)⟩, 1)
  else if f.count > 3 * b.count + 1 then
    if b.count < 16 then
      let (ns, nb, c) := syncRebuild false b f
      (⟨nb, ns, none⟩, c)
    else
      (⟨f, b, some (RebalJob.init false b f)⟩, 1)
  else
    (⟨f, b, none⟩, 0)

/-- Advance an active `RebalJob` by `44` steps and install `(ns, nb)` if completed. -/
@[expose] def advanceJob (f b : HullStack) (j : RebalJob) : DequeHull × ℕ :=
  match RebalJob.stepN 44 j with
  | (.inl (ns, nb), c) =>
      let (f', b') := fromPair j.dir ns nb
      (⟨f', b', none⟩, c)
  | (.inr j', c) => (⟨f, b, some j'⟩, c)

/-- Real-time $O(1)$ front insertion (`p.1 < min x`), returning updated deque and exact step
count. -/
@[expose] def pushFront (d : DequeHull) (p : ℤ × ℤ) : DequeHull × ℕ :=
  let (f', c1) := d.front.push p
  match d.job with
  | none =>
      let (d', c2) := checkBalance f' d.back
      (d', c1 + c2)
  | some j =>
      let (d', c2) := advanceJob f' d.back (j.onPush true p)
      (d', c1 + c2)

/-- Real-time $O(1)$ back insertion (`max x < p.1`), returning updated deque and exact step
count. -/
@[expose] def pushBack (d : DequeHull) (p : ℤ × ℤ) : DequeHull × ℕ :=
  let (b', c1) := d.back.push p
  match d.job with
  | none =>
      let (d', c2) := checkBalance d.front b'
      (d', c1 + c2)
  | some j =>
      let (d', c2) := advanceJob d.front b' (j.onPush false p)
      (d', c1 + c2)

/-- Real-time $O(1)$ front deletion, returning updated deque and exact step count. -/
@[expose] def popFront (d : DequeHull) : DequeHull × ℕ :=
  match d.job with
  | none =>
      match d.front.top? with
      | some _ =>
          let (f', c1) := d.front.pop
          let (d', c2) := checkBalance f' d.back
          (d', c1 + c2)
      | none =>
          let (b', c1) := d.back.pop
          (⟨d.front, b', none⟩, c1)
  | some j =>
      let (f', c1) := d.front.pop
      let (j1, c2) := j.onPop true
      let (d', c3) := advanceJob f' d.back j1
      (d', c1 + c2 + c3)

/-- Real-time $O(1)$ back deletion, returning updated deque and exact step count. -/
@[expose] def popBack (d : DequeHull) : DequeHull × ℕ :=
  match d.job with
  | none =>
      match d.back.top? with
      | some _ =>
          let (b', c1) := d.back.pop
          let (d', c2) := checkBalance d.front b'
          (d', c1 + c2)
      | none =>
          let (f', c1) := d.front.pop
          (⟨f', d.back, none⟩, c1)
  | some j =>
      let (b', c1) := d.back.pop
      let (j1, c2) := j.onPop false
      let (d', c3) := advanceJob d.front b' j1
      (d', c1 + c2 + c3)

/-- Worst-case $O(\log n)$ upper-hull tangent query from query point `q` strictly to the left of
all points in `d.toList`. -/
@[expose] def tangent (d : DequeHull) (q : ℤ × ℤ) : Option (ℤ × ℤ) × ℕ :=
  let (rf, cf) := d.front.tangent q
  let (rb, cb) := d.back.tangent q
  let res :=
    match rf, rb with
    | none, none => none
    | some pf, none => some pf
    | none, some pb => some pb
    | some pf, some pb => if 0 < cross q pf pb then some pb else some pf
  (res, cf + cb + 1)

/-- Full invariant of a real-time `DequeHull`. -/
def Valid (d : DequeHull) : Prop :=
  d.front.Valid ∧ d.back.Valid ∧
  d.front.isLeft = true ∧ d.back.isLeft = false ∧
  d.toList.Pairwise (fun p q => p.1 < q.1) ∧
  match d.job with
  | none =>
      d.front.count ≤ 3 * d.back.count + 1 ∧ d.back.count ≤ 3 * d.front.count + 1
  | some j =>
      j.Valid (smallOf j.dir d.front d.back) (bigOf j.dir d.front d.back)

/-- The empty `DequeHull` is valid and represents `[]`. -/
theorem valid_empty : DequeHull.empty.Valid :=
  ⟨HullStack.valid_empty true, HullStack.valid_empty false, rfl, rfl,
    by simp [empty, toList, HullStack.toList_empty], by simp [empty, HullStack.count_empty],
    by simp [empty, HullStack.count_empty]⟩

lemma Valid.count_eq_length {d : DequeHull} (hd : d.Valid) : d.count = d.toList.length := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, _, _, _, _⟩
  simp [count, toList, hfV.count_eq_length, hbV.count_eq_length]

/-- `front?` returns `d.toList.head?` for any valid `DequeHull`. -/
theorem front?_spec {d : DequeHull} (hd : d.Valid) : d.front? = d.toList.head? := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, _, _, _, hjob⟩
  have hfc := hfV.count_eq_length
  have hbc := hbV.count_eq_length
  unfold front? toList
  rw [HullStack.top?_eq_head?, HullStack.top?_eq_head?]
  cases hfl : d.front.toList with
  | cons p rest => rfl
  | nil =>
    cases hj : d.job with
    | some j =>
      rw [hj] at hjob
      obtain ⟨h1, h2⟩ := RebalJob.valid_nonempty_sides hjob
      cases hjd : j.dir <;> simp [smallOf_false, smallOf_true, bigOf_false, hjd, hfl] at h1 h2
    | none =>
      rw [hj] at hjob
      have hbl_le : d.back.toList.length ≤ 1 := by
        rw [hfl] at hfc; simp only [List.length_nil] at hfc; omega
      cases hbl : d.back.toList with
      | nil => rfl
      | cons q rest =>
        have hr : rest = [] := by
          rw [hbl] at hbl_le
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hbl_le; omega)
        subst hr; rfl

/-- `back?` returns `d.toList.getLast?` for any valid `DequeHull`. -/
theorem back?_spec {d : DequeHull} (hd : d.Valid) : d.back? = d.toList.getLast? := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, _, _, _, hjob⟩
  have hfc := hfV.count_eq_length
  have hbc := hbV.count_eq_length
  unfold back? toList
  rw [HullStack.top?_eq_head?, HullStack.top?_eq_head?]
  cases hbl : d.back.toList with
  | cons p rest =>
    simp [List.reverse_cons]
  | nil =>
    cases hj : d.job with
    | some j =>
      rw [hj] at hjob
      obtain ⟨h1, h2⟩ := RebalJob.valid_nonempty_sides hjob
      cases hjd : j.dir <;> simp [smallOf_false, smallOf_true, bigOf_true, hjd, hbl] at h1 h2
    | none =>
      rw [hj] at hjob
      have hfl_le : d.front.toList.length ≤ 1 := by
        rw [hbl] at hbc; simp only [List.length_nil] at hbc; omega
      cases hfl : d.front.toList with
      | nil => rfl
      | cons q rest =>
        have hr : rest = [] := by
          rw [hfl] at hfl_le
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hfl_le; omega)
        subst hr; rfl

private lemma checkBalance_spec {f b : HullStack}
    (hfV : f.Valid) (hbV : b.Valid) (hfD : f.isLeft = true) (hbD : b.isLeft = false)
    (hpw : (f.toList ++ b.toList.reverse).Pairwise (fun p q => p.1 < q.1))
    (hbalF : f.count ≤ 3 * b.count + 4) (hbalB : b.count ≤ 3 * f.count + 4) :
    (checkBalance f b).1.Valid ∧
    (checkBalance f b).1.toList = f.toList ++ b.toList.reverse ∧
    (checkBalance f b).2 ≤ 8060 := by
  unfold checkBalance
  by_cases hB : b.count > 3 * f.count + 1
  · simp only [hB, ↓reduceIte]
    have hpwT : (f.toList ++ b.toList.reverse).Pairwise (ltDir true) := hpw
    by_cases hsm : f.count < 16
    · simp only [hsm, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        syncRebuild_spec true hfV hbV hpwT hsm hbalB hB
      exact ⟨⟨h1, h2, h3, h4, by rw [toList, h5]; exact hpw, h6, h7⟩, h5, h8⟩
    · simp only [hsm, ↓reduceIte]
      refine ⟨⟨hfV, hbV, hfD, hbD, hpw, ?_⟩, rfl, by omega⟩
      exact RebalJob.valid_init true hfV hbV hfD hbD hpwT (by omega) (by omega) hbalB
  · by_cases hF : f.count > 3 * b.count + 1
    · simp only [hB, hF, ↓reduceIte]
      have hpwF : (b.toList ++ f.toList.reverse).Pairwise (ltDir false) :=
        (pairwise_ltDir_dir_iff false f b).mpr hpw
      by_cases hsm : b.count < 16
      · simp only [hsm, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          syncRebuild_spec false hbV hfV hpwF hsm hbalF hF
        have hseq : (syncRebuild false b f).2.1.toList ++ (syncRebuild false b f).1.toList.reverse =
            f.toList ++ b.toList.reverse := by
          have := congrArg List.reverse h5
          simpa [List.reverse_append] using this
        exact ⟨⟨h2, h1, by simpa using h4, h3, by rw [toList, hseq]; exact hpw, h7, h6⟩, hseq, h8⟩
      · simp only [hsm, ↓reduceIte]
        refine ⟨⟨hfV, hbV, hfD, hbD, hpw, ?_⟩, rfl, by omega⟩
        exact RebalJob.valid_init false hbV hfV hbD (by simp [hfD]) hpwF (by omega) (by omega) hbalF
    · simp only [hB, hF, ↓reduceIte]
      exact ⟨⟨hfV, hbV, hfD, hbD, hpw, by dsimp only; omega, by dsimp only; omega⟩, rfl, by omega⟩

private lemma advanceJob_spec {opsUsed : ℕ} {f b : HullStack} {j : RebalJob}
    (hfV : f.Valid) (hbV : b.Valid) (hfD : f.isLeft = true) (hbD : b.isLeft = false)
    (hpw : (f.toList ++ b.toList.reverse).Pairwise (fun p q => p.1 < q.1))
    (hj : RebalJob.ValidAt opsUsed 44 j (smallOf j.dir f b) (bigOf j.dir f b)) :
    (advanceJob f b j).1.Valid ∧
    (advanceJob f b j).1.toList = f.toList ++ b.toList.reverse ∧
    (advanceJob f b j).2 ≤ 4488 := by
  have hpwDir : ((smallOf j.dir f b).toList ++ (bigOf j.dir f b).toList.reverse).Pairwise
      (ltDir j.dir) := (pairwise_ltDir_dir_iff j.dir f b).mpr hpw
  obtain ⟨hc, hst⟩ := RebalJob.validAt_stepN 44 opsUsed 44 hj hpwDir
  unfold advanceJob
  cases hstep : RebalJob.stepN 44 j with
  | mk res c =>
    rw [hstep] at hc hst
    cases res with
    | inl pair =>
      rcases pair with ⟨ns, nb⟩
      rcases hst with ⟨hnsV, hnbV, hnsD, hnbD, hseq, hbal1, hbal2⟩
      cases hjd : j.dir
      · rw [hjd] at hnsD hnbD hseq
        have hseq' : nb.toList ++ ns.toList.reverse = f.toList ++ b.toList.reverse :=
          frontBack_seq_of_dir_eq false f b nb ns (by simpa [smallOf_false, smallOf_true,
            bigOf_false, bigOf_true, hjd] using hseq)
        simp only [fromPair_false]
        exact ⟨⟨hnbV, hnsV, by simpa using hnbD, hnsD, by rw [toList, hseq']; exact hpw,
          hbal2, hbal1⟩, hseq', by omega⟩
      · rw [hjd] at hnsD hnbD hseq
        have hseq' : ns.toList ++ nb.toList.reverse = f.toList ++ b.toList.reverse :=
          frontBack_seq_of_dir_eq true f b ns nb (by simpa [smallOf_false, smallOf_true,
            bigOf_false, bigOf_true, hjd] using hseq)
        simp only [fromPair_true]
        exact ⟨⟨hnsV, hnbV, hnsD, by simpa using hnbD, by rw [toList, hseq']; exact hpw,
          hbal1, hbal2⟩, hseq', by omega⟩
    | inr j' =>
      obtain ⟨hj', hdir'⟩ := hst
      refine ⟨⟨hfV, hbV, hfD, hbD, hpw, ?_⟩, rfl, by omega⟩
      exact RebalJob.valid_iff_validAt.mpr ⟨opsUsed, by simpa [hdir'] using hj'⟩

/-- **Real-Time $O(1)$ `pushFront` (`≤ 8200` atomic steps)**: prepends `p` when `∀ r ∈ d.toList,
p.1 < r.1`. -/
theorem pushFront_spec {d : DequeHull} (hd : d.Valid) (p : ℤ × ℤ)
    (hp : ∀ r ∈ d.toList, p.1 < r.1) :
    (d.pushFront p).1.Valid ∧ (d.pushFront p).1.toList = p :: d.toList ∧
    (d.pushFront p).2 ≤ 8200 := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, hfD, hbD, hpw, hjob⟩
  have hpf : ∀ q ∈ d.front.toList, ltDir d.front.isLeft p q := by
    rw [hfD]; intro q hq; exact hp q (by simp [toList, hq])
  obtain ⟨hfV', hfD', hfTl', hc1⟩ := HullStack.push_spec hfV p hpf
  have hpw' : ((d.front.push p).1.toList ++ d.back.toList.reverse).Pairwise
      (fun a b => a.1 < b.1) := by
    rw [hfTl']; exact List.pairwise_cons.mpr ⟨hp, hpw⟩
  have hfCnt' : (d.front.push p).1.count = d.front.count + 1 := by
    rw [hfV'.count_eq_length, hfTl', List.length_cons, hfV.count_eq_length]
  unfold pushFront
  cases hj : d.job with
  | none =>
    rw [hj] at hjob
    obtain ⟨hV, hTl, hc2⟩ :=
      checkBalance_spec hfV' hbV (hfD'.trans hfD) hbD hpw' (by omega) (by omega)
    exact ⟨hV, by rw [hTl, hfTl']; rfl, by dsimp only; omega⟩
  | some j =>
    rw [hj] at hjob
    rcases RebalJob.valid_iff_validAt.mp hjob with ⟨opsUsed, hjAt⟩
    have hls' : (smallOf j.dir (d.front.push p).1 d.back).toList =
        if true == j.dir then p :: (smallOf j.dir d.front d.back).toList
        else (smallOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [smallOf_false, smallOf_true, hfTl']
    have hlb' : (bigOf j.dir (d.front.push p).1 d.back).toList =
        if true == j.dir then (bigOf j.dir d.front d.back).toList
        else p :: (bigOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [bigOf_false, bigOf_true, hfTl']
    obtain ⟨hj1, hdir1⟩ := RebalJob.validAt_onPush true p hjAt hls' hlb'
    have hj1' : RebalJob.ValidAt (opsUsed + 1) 44 (j.onPush true p)
        (smallOf (j.onPush true p).dir (d.front.push p).1 d.back)
        (bigOf (j.onPush true p).dir (d.front.push p).1 d.back) := by
      rwa [hdir1]
    obtain ⟨hV, hTl, hc2⟩ :=
      advanceJob_spec hfV' hbV (hfD'.trans hfD) hbD hpw' hj1'
    exact ⟨hV, by rw [hTl, hfTl']; rfl, by dsimp only; omega⟩

/-- **Real-Time $O(1)$ `pushBack` (`≤ 8200` atomic steps)**: appends `p` when `∀ r ∈ d.toList,
r.1 < p.1`. -/
theorem pushBack_spec {d : DequeHull} (hd : d.Valid) (p : ℤ × ℤ)
    (hp : ∀ r ∈ d.toList, r.1 < p.1) :
    (d.pushBack p).1.Valid ∧ (d.pushBack p).1.toList = d.toList ++ [p] ∧
    (d.pushBack p).2 ≤ 8200 := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, hfD, hbD, hpw, hjob⟩
  have hpb : ∀ q ∈ d.back.toList, ltDir d.back.isLeft p q := by
    rw [hbD]; intro q hq; exact hp q (by simp [toList, hq])
  obtain ⟨hbV', hbD', hbTl', hc1⟩ := HullStack.push_spec hbV p hpb
  have hseq : d.front.toList ++ (d.back.push p).1.toList.reverse = d.toList ++ [p] := by
    rw [hbTl', List.reverse_cons]; simp [toList, List.append_assoc]
  have hpw' : (d.front.toList ++ (d.back.push p).1.toList.reverse).Pairwise
      (fun a b => a.1 < b.1) := by
    rw [hseq]; exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _,
      fun a ha b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hp a ha⟩
  have hbCnt' : (d.back.push p).1.count = d.back.count + 1 := by
    rw [hbV'.count_eq_length, hbTl', List.length_cons, hbV.count_eq_length]
  unfold pushBack
  cases hj : d.job with
  | none =>
    rw [hj] at hjob
    obtain ⟨hV, hTl, hc2⟩ :=
      checkBalance_spec hfV hbV' hfD (hbD'.trans hbD) hpw' (by omega) (by omega)
    exact ⟨hV, by rw [hTl, hseq], by dsimp only; omega⟩
  | some j =>
    rw [hj] at hjob
    rcases RebalJob.valid_iff_validAt.mp hjob with ⟨opsUsed, hjAt⟩
    have hls' : (smallOf j.dir d.front (d.back.push p).1).toList =
        if false == j.dir then p :: (smallOf j.dir d.front d.back).toList
        else (smallOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [smallOf_false, smallOf_true, hbTl']
    have hlb' : (bigOf j.dir d.front (d.back.push p).1).toList =
        if false == j.dir then (bigOf j.dir d.front d.back).toList
        else p :: (bigOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [bigOf_false, bigOf_true, hbTl']
    obtain ⟨hj1, hdir1⟩ := RebalJob.validAt_onPush false p hjAt hls' hlb'
    have hj1' : RebalJob.ValidAt (opsUsed + 1) 44 (j.onPush false p)
        (smallOf (j.onPush false p).dir d.front (d.back.push p).1)
        (bigOf (j.onPush false p).dir d.front (d.back.push p).1) := by
      rwa [hdir1]
    obtain ⟨hV, hTl, hc2⟩ :=
      advanceJob_spec hfV hbV' hfD (hbD'.trans hbD) hpw' hj1'
    exact ⟨hV, by rw [hTl, hseq], by dsimp only; omega⟩

/-- **Real-Time $O(1)$ `popFront` (`≤ 8200` atomic steps)**: drops the head of `d.toList` when
non-empty. -/
theorem popFront_spec {d : DequeHull} (hd : d.Valid) (hne : d.toList ≠ []) :
    (d.popFront).1.Valid ∧ (d.popFront).1.toList = d.toList.tail ∧
    (d.popFront).2 ≤ 8200 := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, hfD, hbD, hpw, hjob⟩
  have hfc := hfV.count_eq_length
  have hbc := hbV.count_eq_length
  unfold popFront
  cases hj : d.job with
  | none =>
    rw [hj] at hjob
    cases hfl : d.front.toList with
    | cons p rest =>
      have htop : d.front.top? = some p := by rw [HullStack.top?_eq_head?, hfl]; rfl
      simp only [htop]
      obtain ⟨hfV', hfD', hfTl', hc1⟩ := HullStack.pop_spec hfV
      have hfTl_eq : (d.front.pop).1.toList = rest := by rw [hfTl', hfl]; rfl
      have hseq : (d.front.pop).1.toList ++ d.back.toList.reverse = d.toList.tail := by
        rw [hfTl_eq]; simp [toList, hfl]
      have hpw' : ((d.front.pop).1.toList ++ d.back.toList.reverse).Pairwise
          (fun a b => a.1 < b.1) := by
        rw [hseq]; exact hpw.tail
      have hfCnt' : (d.front.pop).1.count + 1 = d.front.count := by
        rw [hfV'.count_eq_length, hfTl_eq, hfc, hfl, List.length_cons]
      obtain ⟨hV, hTl, hc2⟩ :=
        checkBalance_spec hfV' hbV (hfD'.trans hfD) hbD hpw' (by omega) (by omega)
      exact ⟨hV, by rw [hTl, hseq], by omega⟩
    | nil =>
      have htop : d.front.top? = none := by rw [HullStack.top?_eq_head?, hfl]; rfl
      simp only [htop]
      have hbl_le : d.back.toList.length ≤ 1 := by
        rw [hfl] at hfc; simp only [List.length_nil] at hfc; omega
      cases hbl : d.back.toList with
      | nil => exact absurd (by simp [toList, hfl, hbl]) hne
      | cons q rest =>
        have hr : rest = [] := by
          rw [hbl] at hbl_le
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hbl_le; omega)
        subst hr
        obtain ⟨hbV', hbD', hbTl', hc1⟩ := HullStack.pop_spec hbV
        have hbTl_eq : (d.back.pop).1.toList = [] := by rw [hbTl', hbl]; rfl
        have hseq : d.front.toList ++ (d.back.pop).1.toList.reverse = [] := by
          rw [hfl, hbTl_eq]; rfl
        have hbCnt' : (d.back.pop).1.count = 0 := by rw [hbV'.count_eq_length, hbTl_eq]; rfl
        have hfCnt0 : d.front.count = 0 := by rw [hfc, hfl]; rfl
        refine ⟨⟨hfV, hbV', hfD, hbD'.trans hbD, by rw [toList, hseq]; exact .nil,
          by dsimp only; omega, by dsimp only; omega⟩, ?_, by omega⟩
        simp [toList, hfl, hbl, hbTl_eq]
  | some j =>
    rw [hj] at hjob
    obtain ⟨h1, h2⟩ := RebalJob.valid_nonempty_sides hjob
    have hflNe : d.front.toList ≠ [] := by
      cases hjd : j.dir <;> simp [smallOf_false, smallOf_true, bigOf_false, bigOf_true,
        hjd] at h1 h2 <;>
        exact List.ne_nil_of_length_pos (by assumption)
    obtain ⟨hfV', hfD', hfTl', hc1⟩ := HullStack.pop_spec hfV
    have hseq : (d.front.pop).1.toList ++ d.back.toList.reverse = d.toList.tail := by
      rw [hfTl', toList, List.tail_append_of_ne_nil hflNe]
    have hpw' : ((d.front.pop).1.toList ++ d.back.toList.reverse).Pairwise
        (fun a b => a.1 < b.1) := by rw [hseq]; exact hpw.tail
    rcases RebalJob.valid_iff_validAt.mp hjob with ⟨opsUsed, hjAt⟩
    have hls' : (smallOf j.dir (d.front.pop).1 d.back).toList =
        if true == j.dir then (smallOf j.dir d.front d.back).toList.tail
        else (smallOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [smallOf_false, smallOf_true, hfTl']
    have hlb' : (bigOf j.dir (d.front.pop).1 d.back).toList =
        if true == j.dir then (bigOf j.dir d.front d.back).toList
        else (bigOf j.dir d.front d.back).toList.tail := by
      cases j.dir <;> simp [bigOf_false, bigOf_true, hfTl']
    obtain ⟨hc2, hj1, hdir1⟩ := RebalJob.validAt_onPop true hjAt hls' hlb'
    have hj1' : RebalJob.ValidAt (opsUsed + 1) 44 (j.onPop true).1
        (smallOf (j.onPop true).1.dir (d.front.pop).1 d.back)
        (bigOf (j.onPop true).1.dir (d.front.pop).1 d.back) := by
      rwa [hdir1]
    obtain ⟨hV, hTl, hc3⟩ :=
      advanceJob_spec hfV' hbV (hfD'.trans hfD) hbD hpw' hj1'
    exact ⟨hV, by rw [hTl, hseq], by dsimp only; omega⟩

/-- **Real-Time $O(1)$ `popBack` (`≤ 8200` atomic steps)**: drops the last element of `d.toList`
when non-empty. -/
theorem popBack_spec {d : DequeHull} (hd : d.Valid) (hne : d.toList ≠ []) :
    (d.popBack).1.Valid ∧ (d.popBack).1.toList = d.toList.dropLast ∧
    (d.popBack).2 ≤ 8200 := by
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, hfD, hbD, hpw, hjob⟩
  have hfc := hfV.count_eq_length
  have hbc := hbV.count_eq_length
  unfold popBack
  cases hj : d.job with
  | none =>
    rw [hj] at hjob
    cases hbl : d.back.toList with
    | cons p rest =>
      have htop : d.back.top? = some p := by rw [HullStack.top?_eq_head?, hbl]; rfl
      simp only [htop]
      obtain ⟨hbV', hbD', hbTl', hc1⟩ := HullStack.pop_spec hbV
      have hbTl_eq : (d.back.pop).1.toList = rest := by rw [hbTl', hbl]; rfl
      have hseq : d.front.toList ++ (d.back.pop).1.toList.reverse = d.toList.dropLast := by
        rw [hbTl_eq, toList, hbl, List.reverse_cons, ← List.append_assoc, List.dropLast_concat]
      have hpw' : (d.front.toList ++ (d.back.pop).1.toList.reverse).Pairwise
          (fun a b => a.1 < b.1) := by
        rw [hseq]; exact hpw.sublist (List.dropLast_sublist _)
      have hbCnt' : (d.back.pop).1.count + 1 = d.back.count := by
        rw [hbV'.count_eq_length, hbTl_eq, hbc, hbl, List.length_cons]
      obtain ⟨hV, hTl, hc2⟩ :=
        checkBalance_spec hfV hbV' hfD (hbD'.trans hbD) hpw' (by omega) (by omega)
      exact ⟨hV, by rw [hTl, hseq], by omega⟩
    | nil =>
      have htop : d.back.top? = none := by rw [HullStack.top?_eq_head?, hbl]; rfl
      simp only [htop]
      have hfl_le : d.front.toList.length ≤ 1 := by
        rw [hbl] at hbc; simp only [List.length_nil] at hbc; omega
      cases hfl : d.front.toList with
      | nil => exact absurd (by simp [toList, hfl, hbl]) hne
      | cons q rest =>
        have hr : rest = [] := by
          rw [hfl] at hfl_le
          exact List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hfl_le; omega)
        subst hr
        obtain ⟨hfV', hfD', hfTl', hc1⟩ := HullStack.pop_spec hfV
        have hfTl_eq : (d.front.pop).1.toList = [] := by rw [hfTl', hfl]; rfl
        have hseq : (d.front.pop).1.toList ++ d.back.toList.reverse = [] := by
          rw [hfTl_eq, hbl]; rfl
        have hfCnt' : (d.front.pop).1.count = 0 := by rw [hfV'.count_eq_length, hfTl_eq]; rfl
        have hbCnt0 : d.back.count = 0 := by rw [hbc, hbl]; rfl
        refine ⟨⟨hfV', hbV, hfD'.trans hfD, hbD, by rw [toList, hseq]; exact .nil,
          by dsimp only; omega, by dsimp only; omega⟩, ?_, by omega⟩
        simp [toList, hfl, hbl, hfTl_eq]
  | some j =>
    rw [hj] at hjob
    obtain ⟨h1, h2⟩ := RebalJob.valid_nonempty_sides hjob
    have hblNe : d.back.toList ≠ [] := by
      cases hjd : j.dir <;> simp [smallOf_false, smallOf_true, bigOf_false, bigOf_true,
        hjd] at h1 h2 <;>
        exact List.ne_nil_of_length_pos (by assumption)
    obtain ⟨hbV', hbD', hbTl', hc1⟩ := HullStack.pop_spec hbV
    have hseq : d.front.toList ++ (d.back.pop).1.toList.reverse = d.toList.dropLast := by
      cases hbl : d.back.toList with
      | nil => exact absurd hbl hblNe
      | cons p rest =>
        rw [hbTl', toList, hbl, List.tail_cons, List.reverse_cons, ← List.append_assoc,
          List.dropLast_concat]
    have hpw' : (d.front.toList ++ (d.back.pop).1.toList.reverse).Pairwise
        (fun a b => a.1 < b.1) := by
      rw [hseq]; exact hpw.sublist (List.dropLast_sublist _)
    rcases RebalJob.valid_iff_validAt.mp hjob with ⟨opsUsed, hjAt⟩
    have hls' : (smallOf j.dir d.front (d.back.pop).1).toList =
        if false == j.dir then (smallOf j.dir d.front d.back).toList.tail
        else (smallOf j.dir d.front d.back).toList := by
      cases j.dir <;> simp [smallOf_false, smallOf_true, hbTl']
    have hlb' : (bigOf j.dir d.front (d.back.pop).1).toList =
        if false == j.dir then (bigOf j.dir d.front d.back).toList
        else (bigOf j.dir d.front d.back).toList.tail := by
      cases j.dir <;> simp [bigOf_false, bigOf_true, hbTl']
    obtain ⟨hc2, hj1, hdir1⟩ := RebalJob.validAt_onPop false hjAt hls' hlb'
    have hj1' : RebalJob.ValidAt (opsUsed + 1) 44 (j.onPop false).1
        (smallOf (j.onPop false).1.dir d.front (d.back.pop).1)
        (bigOf (j.onPop false).1.dir d.front (d.back.pop).1) := by
      rwa [hdir1]
    obtain ⟨hV, hTl, hc3⟩ :=
      advanceJob_spec hfV hbV' hfD (hbD'.trans hbD) hpw' hj1'
    exact ⟨hV, by rw [hTl, hseq], by dsimp only; omega⟩

/-- **Worst-Case $O(\log n)$ Upper-Hull Tangent Query (`≤ 8 * Nat.log 2 (n + 1) + 9` steps)**:
for any valid `DequeHull` `d` and query point `q` strictly to the left of all points in `d.toList`,
`d.tangent q` returns `none` iff `d.toList = []` and otherwise returns `some pStar` with
`pStar ∈ d.toList` maximizing slope from `q` over all `r ∈ d.toList`. -/
theorem tangent_spec {d : DequeHull} (hd : d.Valid) (q : ℤ × ℤ)
    (hq : ∀ r ∈ d.toList, q.1 < r.1) :
    (d.tangent q).2 ≤ 8 * Nat.log 2 (d.toList.length + 1) + 9 ∧
    ((d.tangent q).1 = none → d.toList = []) ∧
    (∀ pStar, (d.tangent q).1 = some pStar →
      pStar ∈ d.toList ∧ ∀ r ∈ d.toList, cross q pStar r ≤ 0) := by
  have hdc := hd.count_eq_length
  unfold Valid at hd
  rcases hd with ⟨hfV, hbV, _, _, _, _⟩
  have hqf : ∀ r ∈ d.front.toList, q.1 < r.1 := fun r hr => hq r (by simp [toList, hr])
  have hqb : ∀ r ∈ d.back.toList, q.1 < r.1 := fun r hr => hq r (by simp [toList, hr])
  obtain ⟨hcf, hfn, hfs⟩ := HullStack.tangent_spec hfV q hqf
  obtain ⟨hcb, hbn, hbs⟩ := HullStack.tangent_spec hbV q hqb
  have hlogF : Nat.log 2 (d.front.count + 1) ≤ Nat.log 2 (d.toList.length + 1) :=
    Nat.log_mono_right (by unfold count at hdc; omega)
  have hlogB : Nat.log 2 (d.back.count + 1) ≤ Nat.log 2 (d.toList.length + 1) :=
    Nat.log_mono_right (by unfold count at hdc; omega)
  unfold tangent
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · intro hn
    cases hrf : (d.front.tangent q).1 with
    | none =>
      cases hrb : (d.back.tangent q).1 with
      | none =>
        have hf0 := hfn hrf
        have hb0 := hbn hrb
        simp [toList, hf0, hb0]
      | some pb => simp [hrf, hrb] at hn
    | some pf =>
      cases hrb : (d.back.tangent q).1 with
      | none => simp [hrf, hrb] at hn
      | some pb =>
        simp only [hrf, hrb] at hn
        split_ifs at hn
  · intro pStar hpStar
    cases hrf : (d.front.tangent q).1 with
    | none =>
      cases hrb : (d.back.tangent q).1 with
      | none => simp [hrf, hrb] at hpStar
      | some pb =>
        simp only [hrf, hrb, Option.some.injEq] at hpStar
        subst hpStar
        have hf0 := hfn hrf
        obtain ⟨hmem, hmax⟩ := hbs pb hrb
        refine ⟨by simp [toList, hmem], fun r hr => ?_⟩
        simp only [toList, hf0, List.nil_append, List.mem_reverse] at hr
        exact hmax r hr
    | some pf =>
      cases hrb : (d.back.tangent q).1 with
      | none =>
        simp only [hrf, hrb, Option.some.injEq] at hpStar
        subst hpStar
        have hb0 := hbn hrb
        obtain ⟨hmem, hmax⟩ := hfs pf hrf
        refine ⟨by simp [toList, hmem], fun r hr => ?_⟩
        simp only [toList, hb0, List.reverse_nil, List.append_nil] at hr
        exact hmax r hr
      | some pb =>
        obtain ⟨hfMem, hfMax⟩ := hfs pf hrf
        obtain ⟨hbMem, hbMax⟩ := hbs pb hrb
        have hqpf : q.1 < pf.1 := hqf pf hfMem
        have hqpb : q.1 < pb.1 := hqb pb hbMem
        simp only [hrf, hrb] at hpStar
        by_cases hlt : 0 < cross q pf pb
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hpStar
          subst hpStar
          have hbf : cross q pb pf ≤ 0 := by simp only [cross_eq_det] at hlt ⊢; linarith
          refine ⟨by simp [toList, hbMem], fun r hr => ?_⟩
          simp only [toList, List.mem_append, List.mem_reverse] at hr
          rcases hr with hr | hr
          · exact cross_slope_trans_deque hqpb hqpf (hqf r hr) hbf (hfMax r hr)
          · exact hbMax r hr
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hpStar
          subst hpStar
          have hfb : cross q pf pb ≤ 0 := by omega
          refine ⟨by simp [toList, hfMem], fun r hr => ?_⟩
          simp only [toList, List.mem_append, List.mem_reverse] at hr
          rcases hr with hr | hr
          · exact hfMax r hr
          · exact cross_slope_trans_deque hqpf hqpb (hqb r hr) hfb (hbMax r hr)

end DequeHull

/-! ### `Cslib.DataStructure` Specification, Implementation & Theorem `thm:brewer` -/

/-- Operations supported by the extremal dynamic upper-hull deque of Theorem `thm:brewer`. -/
inductive DequeHullOp where
  | pushFront (p : ℤ × ℤ)
  | pushBack (p : ℤ × ℤ)
  | popFront
  | popBack
  | tangent (q : ℤ × ℤ)
  deriving DecidableEq, Repr

/-- Observation type returned by each `DequeHullOp`. -/
@[expose] def DequeHullResult : DequeHullOp → Type
  | .pushFront _ => Unit
  | .pushBack _ => Unit
  | .popFront => Unit
  | .popBack => Unit
  | .tangent _ => Option (ℤ × ℤ)

/-- Relational `StateTransitionSpec` for the extremal dynamic upper-hull deque
(Theorem `thm:brewer`). Tangent queries are relational so any vertex on a collinear tangent edge is
permitted. -/
@[expose] def dequeHullSpec : StateTransitionSpec where
  State := List (ℤ × ℤ)
  Op := DequeHullOp
  Result := DequeHullResult
  valid s o :=
    s.Pairwise (fun a b => a.1 < b.1) ∧
    match o with
    | .pushFront p => ∀ r ∈ s, p.1 < r.1
    | .pushBack p => ∀ r ∈ s, r.1 < p.1
    | .popFront => s ≠ []
    | .popBack => s ≠ []
    | .tangent q => ∀ r ∈ s, q.1 < r.1
  step s o s' a :=
    match o with
    | .pushFront p => s' = p :: s ∧ a = ()
    | .pushBack p => s' = s ++ [p] ∧ a = ()
    | .popFront => s' = s.tail ∧ a = ()
    | .popBack => s' = s.dropLast ∧ a = ()
    | .tangent q =>
        s' = s ∧
        ((s = [] ∧ a = none) ∨
          ∃ pStar ∈ s, a = some pStar ∧ ∀ r ∈ s, cross q pStar r ≤ 0)

/-- Native step execution relation for `DequeHull`, emitting exact atomic step counts as trace. -/
@[expose] def dequeHullExec : Execution dequeHullSpec DequeHull ℕ :=
  fun d o a d' cost =>
    match o with
    | .pushFront p => a = () ∧ d' = (d.pushFront p).1 ∧ cost = (d.pushFront p).2
    | .pushBack p => a = () ∧ d' = (d.pushBack p).1 ∧ cost = (d.pushBack p).2
    | .popFront => a = () ∧ d' = (d.popFront).1 ∧ cost = (d.popFront).2
    | .popBack => a = () ∧ d' = (d.popBack).1 ∧ cost = (d.popBack).2
    | .tangent q => a = (d.tangent q).1 ∧ d' = d ∧ cost = (d.tangent q).2

/-- Semantic implementation of `dequeHullSpec` by `DequeHull`. -/
def dequeHullImpl : StateTransitionImpl dequeHullSpec dequeHullExec where
  rep s d := d.Valid ∧ d.toList = s
  total o _ _ := by
    cases o with
    | pushFront p => exact ⟨(), _, _, rfl, rfl, rfl⟩
    | pushBack p => exact ⟨(), _, _, rfl, rfl, rfl⟩
    | popFront => exact ⟨(), _, _, rfl, rfl, rfl⟩
    | popBack => exact ⟨(), _, _, rfl, rfl, rfl⟩
    | tangent q => exact ⟨_, _, _, rfl, rfl, rfl⟩
  correct {s d o a d' cost} hr hv he := by
    rcases hr with ⟨hdV, rfl⟩
    cases o with
    | pushFront p =>
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨hV, hTl, _⟩ := DequeHull.pushFront_spec hdV p hv.2
      exact ⟨p :: d.toList, ⟨rfl, rfl⟩, hV, hTl⟩
    | pushBack p =>
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨hV, hTl, _⟩ := DequeHull.pushBack_spec hdV p hv.2
      exact ⟨d.toList ++ [p], ⟨rfl, rfl⟩, hV, hTl⟩
    | popFront =>
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨hV, hTl, _⟩ := DequeHull.popFront_spec hdV hv.2
      exact ⟨d.toList.tail, ⟨rfl, rfl⟩, hV, hTl⟩
    | popBack =>
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨hV, hTl, _⟩ := DequeHull.popBack_spec hdV hv.2
      exact ⟨d.toList.dropLast, ⟨rfl, rfl⟩, hV, hTl⟩
    | tangent q =>
      rcases he with ⟨rfl, hd', rfl⟩
      rw [hd']
      obtain ⟨_, hNone, hSome⟩ := DequeHull.tangent_spec hdV q hv.2
      refine ⟨d.toList, ⟨rfl, ?_⟩, hdV, rfl⟩
      cases ht : (d.tangent q).1 with
      | none => exact Or.inl ⟨hNone ht, rfl⟩
      | some pStar =>
        obtain ⟨hmem, hmax⟩ := hSome pStar ht
        exact Or.inr ⟨pStar, hmem, rfl, hmax⟩

/-- The initial empty `DequeHull` represents the empty point set `[]`. -/
theorem dequeHull_empty_rep : dequeHullImpl.rep [] DequeHull.empty :=
  ⟨DequeHull.valid_empty, rfl⟩

/-- **Theorem `thm:brewer`** (`main.tex:342`, Brewer–Brodal–Wang SoCG 2024): worst-case resource
certificate for `dequeHullImpl` establishing $O(1)$ worst-case time (`≤ 8200` atomic steps) for
extremal insertions and deletions, and $O(\log n)$ worst-case time (`≤ 8 * ⌊log₂(n + 1)⌋ + 9`
atomic steps) for upper-hull tangent queries. -/
theorem theorem_brewer_deque_hull :
    Bound dequeHullImpl id (fun s o =>
      match o with
      | .tangent _ => 8 * Nat.log 2 (s.length + 1) + 9
      | _ => 8200) := by
  intro s d o a d' cost hr hv he
  rcases hr with ⟨hdV, rfl⟩
  cases o with
  | pushFront p =>
    rcases he with ⟨_, _, rfl⟩
    exact (DequeHull.pushFront_spec hdV p hv.2).2.2
  | pushBack p =>
    rcases he with ⟨_, _, rfl⟩
    exact (DequeHull.pushBack_spec hdV p hv.2).2.2
  | popFront =>
    rcases he with ⟨_, _, rfl⟩
    exact (DequeHull.popFront_spec hdV hv.2).2.2
  | popBack =>
    rcases he with ⟨_, _, rfl⟩
    exact (DequeHull.popBack_spec hdV hv.2).2.2
  | tangent q =>
    rcases he with ⟨_, _, rfl⟩
    exact (DequeHull.tangent_spec hdV q hv.2).1

end Papers.arxiv_2510_16454

end
