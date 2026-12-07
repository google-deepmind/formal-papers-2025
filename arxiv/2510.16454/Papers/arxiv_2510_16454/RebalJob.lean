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

public import Papers.arxiv_2510_16454.HullStack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Incremental Two-Stack Rebalancing (`RebalJob`)

This module implements the symmetric 3-phase Chuang–Goldberg incremental rebalancing automaton
(`RebalJob`) and small-deque synchronous fallback (`syncRebuild`) used by `DequeHull` to achieve
Theorem `thm:brewer` ($O(1)$ worst-case extremal updates on two persistent `HullStack`s).

## Main definitions

* `Papers.«arxiv-2510.16454».smallOf`, `bigOf`, `fromPair`: symmetric direction selectors.
* `Papers.«arxiv-2510.16454».syncRebuild`: synchronous $O(1)$ exact rebalance for small deques
  (`s.count < 16`, `b.count ≤ 49`).
* `Papers.«arxiv-2510.16454».RebalJob`: 3-phase incremental rebalancing automaton (`popOld`,
  `revExtra`, `pushBatch`) with linear remaining-work potential `RebalJob.remWork`.

## Main results

* `Papers.«arxiv-2510.16454».syncRebuild_spec`: correctness, 3:1 balance, and `≤ 8060`-step bound
  for `syncRebuild`.
* `Papers.«arxiv-2510.16454».RebalJob.validAt_stepN`: $O(1)$-per-step simulation, linear work
  potential decrease, and exact 3:1 balance on completion.
* `Papers.«arxiv-2510.16454».RebalJob.validAt_onPush`, `validAt_onPop`: live update preservation.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454, Section 5.3, Theorem `thm:brewer`.
* T.-R. Chuang and B. Goldberg, *Real-Time Deques, Multihead Turing Machines, and Purely
  Functional Programming*, FPCA 1993.
-/

public section

namespace Papers.arxiv_2510_16454

/-! ### Symmetric Stack-Pair and List Helpers -/

/-- Select the designated small stack according to rebalance direction `dir`. -/
@[expose] def smallOf (dir : Bool) (f b : HullStack) : HullStack :=
  if dir then f else b

/-- Select the designated big stack according to rebalance direction `dir`. -/
@[expose] def bigOf (dir : Bool) (f b : HullStack) : HullStack :=
  if dir then b else f

/-- Reassemble `(front, back)` from `(small, big)` according to rebalance direction `dir`. -/
@[expose] def fromPair (dir : Bool) (s b : HullStack) : HullStack × HullStack :=
  if dir then (s, b) else (b, s)

lemma smallOf_false (f b : HullStack) : smallOf false f b = b := rfl
lemma smallOf_true (f b : HullStack) : smallOf true f b = f := rfl
lemma bigOf_false (f b : HullStack) : bigOf false f b = f := rfl
lemma bigOf_true (f b : HullStack) : bigOf true f b = b := rfl
lemma fromPair_false (s b : HullStack) : fromPair false s b = (b, s) := rfl
lemma fromPair_true (s b : HullStack) : fromPair true s b = (s, b) := rfl

lemma ltDir_flip (dir : Bool) (a b : ℤ × ℤ) :
    ltDir (!dir) a b ↔ ltDir dir b a := by
  cases dir <;> simp [ltDir_false, ltDir_true]

private lemma take_sub_one_reverse_tail {α : Type*} {xs : List α} {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ xs.length) :
    (xs.take (k - 1)).reverse = (xs.take k).reverse.tail := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have htake : xs.take (m + 1) = xs.take m ++ [xs[m]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  rw [htake, List.reverse_append, List.reverse_singleton]
  simp

lemma pairwise_ltDir_dir_iff (dir : Bool) (f b : HullStack) :
    ((smallOf dir f b).toList ++ (bigOf dir f b).toList.reverse).Pairwise (ltDir dir) ↔
      (f.toList ++ b.toList.reverse).Pairwise (fun p q => p.1 < q.1) := by
  cases dir
  · simp only [smallOf, bigOf, Bool.false_eq_true, ↓reduceIte]
    have hrev : (f.toList ++ b.toList.reverse).reverse = b.toList ++ f.toList.reverse := by
      simp [List.reverse_append]
    rw [← hrev, List.pairwise_reverse]
    exact Iff.rfl
  · simp only [smallOf, bigOf, ↓reduceIte]
    exact Iff.rfl

lemma frontBack_seq_of_dir_eq (dir : Bool) (f b f' b' : HullStack)
    (h : (smallOf dir f' b').toList ++ (bigOf dir f' b').toList.reverse =
      (smallOf dir f b).toList ++ (bigOf dir f b).toList.reverse) :
    f'.toList ++ b'.toList.reverse = f.toList ++ b.toList.reverse := by
  cases dir
  · simp only [smallOf, bigOf, Bool.false_eq_true, ↓reduceIte] at h
    have hrev := congrArg List.reverse h
    simpa [List.reverse_append] using hrev
  · simpa [smallOf, bigOf] using h

private lemma pairwise_rev_ltDir_push {dir : Bool} {a b : List (ℤ × ℤ)} {x : ℤ × ℤ}
    (hpw : (a ++ [x] ++ b).Pairwise (ltDir dir)) :
    ∀ q ∈ b, ltDir dir x q := by
  rw [List.append_assoc] at hpw
  have h1 := (List.pairwise_append.mp hpw).2.1
  exact (List.pairwise_cons.mp h1).1

private lemma pairwise_rev_ltDir_push_left {dir : Bool} {a b : List (ℤ × ℤ)} {x : ℤ × ℤ}
    (hpw : (a ++ [x] ++ b).Pairwise (ltDir dir)) :
    ∀ q ∈ a, ltDir (!dir) x q := by
  have h1 := (List.pairwise_append.mp hpw).1
  have h2 := (List.pairwise_append.mp h1).2.2
  intro q hq
  exact (ltDir_flip dir x q).mpr (h2 q hq x (by simp))

/-! ### Synchronous Tiny-Deque Rebuild Helpers -/

/-- Pop `k` elements from `s`, pushing them onto `acc` (reversed order), returning the updated
stack, accumulator, and atomic step count (`≤ k`). -/
@[expose] def popNStack : ℕ → HullStack → List (ℤ × ℤ) → HullStack × List (ℤ × ℤ) × ℕ
  | 0, s, acc => (s, acc, 0)
  | k + 1, s, acc =>
      match s.top? with
      | none => (s, acc, 0)
      | some p =>
          let (s', c1) := s.pop
          let (s'', acc', c2) := popNStack k s' (p :: acc)
          (s'', acc', c1 + c2)

/-- Pop every element of `src` and push it directly onto `dst`, returning the updated `dst` and
exact atomic step count. -/
@[expose] def popIntoStack (fuel : ℕ) (src dst : HullStack) : HullStack × ℕ :=
  match fuel with
  | 0 => (dst, 0)
  | fuel' + 1 =>
      match src.top? with
      | none => (dst, 0)
      | some p =>
          let (src', c1) := src.pop
          let (dst', c2) := dst.push p
          let (dst'', c3) := popIntoStack fuel' src' dst'
          (dst'', c1 + c2 + c3)

/-- Push every element of `xs` (head first) onto `dst`, returning the updated `dst` and exact
atomic step count. -/
@[expose] def pushListStack : List (ℤ × ℤ) → HullStack → HullStack × ℕ
  | [], dst => (dst, 0)
  | p :: rest, dst =>
      let (dst', c1) := dst.push p
      let (dst'', c2) := pushListStack rest dst'
      (dst'', c1 + c2)

/-- Synchronous $O(1)$-time exact rebalance for small imbalanced deques (`s.count < 16`,
`b.count ≤ 49`). -/
@[expose] def syncRebuild (dir : Bool) (s b : HullStack) : HullStack × HullStack × ℕ :=
  let bTopLen := (s.count + b.count) / 2
  let (bBotStack, bAcc, c1) := popNStack bTopLen b []
  let (ns1, c2) := popIntoStack bBotStack.count bBotStack (.empty dir)
  let (_, sAcc, c3) := popNStack s.count s []
  let (ns2, c4) := pushListStack sAcc ns1
  let (nb2, c5) := pushListStack bAcc (.empty (!dir))
  (ns2, nb2, c1 + c2 + c3 + c4 + c5)

private lemma popNStack_spec :
    ∀ (k : ℕ) (s : HullStack) (acc : List (ℤ × ℤ)),
      s.Valid → k ≤ s.toList.length →
      let r := popNStack k s acc
      r.1.Valid ∧ r.1.isLeft = s.isLeft ∧
      r.1.toList = s.toList.drop k ∧
      r.2.1 = (s.toList.take k).reverse ++ acc ∧
      r.2.2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro s acc hs _
    exact ⟨hs, rfl, by simp [popNStack], by simp [popNStack], by simp [popNStack]⟩
  | succ k ih =>
    intro s acc hs hk
    cases htl : s.toList with
    | nil => simp [htl] at hk
    | cons p rest =>
      have htop : s.top? = some p := by rw [HullStack.top?_eq_head?, htl]; rfl
      obtain ⟨hs', hdir', htl', hc1⟩ := HullStack.pop_spec hs
      have htl'_eq : (s.pop).1.toList = rest := by rw [htl', htl]; rfl
      have hk' : k ≤ (s.pop).1.toList.length := by rw [htl'_eq]; simp [htl] at hk; omega
      obtain ⟨hV, hD, hDrop, hAcc, hC⟩ := ih (s.pop).1 (p :: acc) hs' hk'
      simp only [popNStack, htop]
      refine ⟨hV, hD.trans hdir', ?_, ?_, ?_⟩
      · rw [hDrop, htl'_eq]; rfl
      · rw [hAcc, htl'_eq]; simp [List.reverse_cons]
      · change (s.pop).2 + (popNStack k (s.pop).1 (p :: acc)).2.2 ≤ k + 1; omega

private lemma popIntoStack_spec :
    ∀ (fuel : ℕ) (src dst : HullStack),
      src.Valid → dst.Valid → src.toList.length ≤ fuel →
      (src.toList.reverse ++ dst.toList).Pairwise (ltDir dst.isLeft) →
      let r := popIntoStack fuel src dst
      r.1.Valid ∧ r.1.isLeft = dst.isLeft ∧
      r.1.toList = src.toList.reverse ++ dst.toList ∧
      r.2 ≤ 102 * src.toList.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro src dst _ hdst hlen _
    have hnil : src.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [popIntoStack, hnil, List.reverse_nil, List.nil_append, List.length_nil]
    exact ⟨hdst, trivial, trivial, by omega⟩
  | succ fuel ih =>
    intro src dst hsrc hdst hlen hpw
    cases htl : src.toList with
    | nil =>
      have htop : src.top? = none := by rw [HullStack.top?_eq_head?, htl]; rfl
      simp only [popIntoStack, htop, List.reverse_nil, List.nil_append, List.length_nil]
      exact ⟨hdst, trivial, trivial, by omega⟩
    | cons p rest =>
      have htop : src.top? = some p := by rw [HullStack.top?_eq_head?, htl]; rfl
      obtain ⟨hs', hdir', htl', hc1⟩ := HullStack.pop_spec hsrc
      have htl'_eq : (src.pop).1.toList = rest := by rw [htl', htl]; rfl
      have hp_dst : ∀ q ∈ dst.toList, ltDir dst.isLeft p q := by
        have hpw' : (rest.reverse ++ [p] ++ dst.toList).Pairwise (ltDir dst.isLeft) := by
          simpa [htl, List.reverse_cons] using hpw
        exact pairwise_rev_ltDir_push hpw'
      obtain ⟨hdst', hddir', hdtl', hc2⟩ := HullStack.push_spec hdst p hp_dst
      have hpw_next :
          ((src.pop).1.toList.reverse ++ (dst.push p).1.toList).Pairwise
            (ltDir (dst.push p).1.isLeft) := by
        rw [htl'_eq, hdtl', hddir']
        simpa [htl, List.reverse_cons, List.append_assoc] using hpw
      have hlen' : (src.pop).1.toList.length ≤ fuel := by
        rw [htl'_eq]; simp [htl] at hlen; omega
      obtain ⟨hV, hD, hTl, hC⟩ := ih (src.pop).1 (dst.push p).1 hs' hdst' hlen' hpw_next
      simp only [popIntoStack, htop]
      refine ⟨hV, hD.trans hddir', ?_, ?_⟩
      · rw [hTl, htl'_eq, hdtl']; simp [List.reverse_cons]
      · rw [htl'_eq] at hC
        simp only [List.length_cons]; omega

private lemma pushListStack_spec :
    ∀ (xs : List (ℤ × ℤ)) (dst : HullStack),
      dst.Valid →
      (xs.reverse ++ dst.toList).Pairwise (ltDir dst.isLeft) →
      let r := pushListStack xs dst
      r.1.Valid ∧ r.1.isLeft = dst.isLeft ∧
      r.1.toList = xs.reverse ++ dst.toList ∧
      r.2 ≤ 101 * xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro dst hdst _
    exact ⟨hdst, rfl, by simp [pushListStack], by simp [pushListStack]⟩
  | cons p rest ih =>
    intro dst hdst hpw
    have hp_dst : ∀ q ∈ dst.toList, ltDir dst.isLeft p q := by
      have hpw' : (rest.reverse ++ [p] ++ dst.toList).Pairwise (ltDir dst.isLeft) := by
        simpa [List.reverse_cons] using hpw
      exact pairwise_rev_ltDir_push hpw'
    obtain ⟨hdst', hddir', hdtl', hc1⟩ := HullStack.push_spec hdst p hp_dst
    have hpw_next :
        (rest.reverse ++ (dst.push p).1.toList).Pairwise (ltDir (dst.push p).1.isLeft) := by
      rw [hdtl', hddir']
      simpa [List.reverse_cons, List.append_assoc] using hpw
    obtain ⟨hV, hD, hTl, hC⟩ := ih (dst.push p).1 hdst' hpw_next
    simp only [pushListStack]
    refine ⟨hV, hD.trans hddir', ?_, ?_⟩
    · rw [hTl, hdtl']; simp [List.reverse_cons]
    · simp only [List.length_cons]; omega

lemma syncRebuild_spec (dir : Bool) {s b : HullStack}
    (hs : s.Valid) (hb : b.Valid)
    (hpw : (s.toList ++ b.toList.reverse).Pairwise (ltDir dir))
    (hs_small : s.count < 16) (hb_le : b.count ≤ 3 * s.count + 4)
    (hb_gt : 3 * s.count + 1 < b.count) :
    let r := syncRebuild dir s b
    r.1.Valid ∧ r.2.1.Valid ∧ r.1.isLeft = dir ∧ r.2.1.isLeft = !dir ∧
    r.1.toList ++ r.2.1.toList.reverse = s.toList ++ b.toList.reverse ∧
    r.1.count ≤ 3 * r.2.1.count + 1 ∧ r.2.1.count ≤ 3 * r.1.count + 1 ∧
    r.2.2 ≤ 8060 := by
  have hsc : s.count = s.toList.length := hs.count_eq_length
  have hbc : b.count = b.toList.length := hb.count_eq_length
  set bTopLen := (s.count + b.count) / 2
  have hbTop_le : bTopLen ≤ b.toList.length := by omega
  obtain ⟨hbBotV, _, hbBotTl, hbAccEq, hc1⟩ := popNStack_spec bTopLen b [] hb hbTop_le
  set bBotStack := (popNStack bTopLen b []).1
  set bAcc := (popNStack bTopLen b []).2.1
  have hbBotCnt : bBotStack.count = bBotStack.toList.length := hbBotV.count_eq_length
  have hb_split : b.toList.reverse =
      (b.toList.drop bTopLen).reverse ++ (b.toList.take bTopLen).reverse := by
    have h := List.take_append_drop bTopLen b.toList
    conv_lhs => rw [← h]
    rw [List.reverse_append]
  have hpw_full : (s.toList ++ (b.toList.drop bTopLen).reverse ++
      (b.toList.take bTopLen).reverse).Pairwise (ltDir dir) := by
    simpa [hb_split, List.append_assoc] using hpw
  have hpw_ns1 : (bBotStack.toList.reverse ++ (HullStack.empty dir).toList).Pairwise
      (ltDir (HullStack.empty dir).isLeft) := by
    rw [hbBotTl]; simp only [HullStack.toList_empty, HullStack.isLeft_empty, List.append_nil]
    exact (List.pairwise_append.mp (List.pairwise_append.mp hpw_full).1).2.1
  obtain ⟨hns1V, hns1D, hns1Tl, hc2⟩ :=
    popIntoStack_spec bBotStack.count bBotStack (.empty dir) hbBotV (HullStack.valid_empty dir)
      (by omega) hpw_ns1
  obtain ⟨_, _, _, hsAccEq, hc3⟩ := popNStack_spec s.count s [] hs (by omega)
  set ns1 := (popIntoStack bBotStack.count bBotStack (.empty dir)).1
  set sAcc := (popNStack s.count s []).2.1
  have hsAcc_rev : sAcc.reverse = s.toList := by
    rw [hsAccEq]; simp [hsc]
  have hpw_ns2 : (sAcc.reverse ++ ns1.toList).Pairwise (ltDir ns1.isLeft) := by
    rw [hsAcc_rev, hns1Tl, hbBotTl, hns1D]
    simp only [HullStack.toList_empty, List.append_nil]
    exact (List.pairwise_append.mp hpw_full).1
  obtain ⟨hns2V, hns2D, hns2Tl, hc4⟩ := pushListStack_spec sAcc ns1 hns1V hpw_ns2
  have hbAcc_rev : bAcc.reverse = b.toList.take bTopLen := by
    rw [hbAccEq]; simp
  have hpw_nb2 : (bAcc.reverse ++ (HullStack.empty (!dir)).toList).Pairwise
      (ltDir (HullStack.empty (!dir)).isLeft) := by
    rw [hbAcc_rev]; simp only [HullStack.toList_empty, HullStack.isLeft_empty,
      List.append_nil]
    have h1 : (b.toList.take bTopLen).reverse.Pairwise (ltDir dir) :=
      (List.pairwise_append.mp hpw_full).2.1
    rw [List.pairwise_reverse] at h1
    exact h1.imp (fun {x y} hxy => (ltDir_flip dir x y).mpr hxy)
  obtain ⟨hnb2V, hnb2D, hnb2Tl, hc5⟩ :=
    pushListStack_spec bAcc (.empty (!dir)) (HullStack.valid_empty (!dir)) hpw_nb2
  set ns2 := (pushListStack sAcc ns1).1
  set nb2 := (pushListStack bAcc (.empty (!dir))).1
  have hseq : ns2.toList ++ nb2.toList.reverse = s.toList ++ b.toList.reverse := by
    rw [hns2Tl, hsAcc_rev, hns1Tl, hbBotTl, hnb2Tl, hbAcc_rev]
    simp [HullStack.toList_empty, hb_split, List.append_assoc]
  have hns2_len : ns2.count = s.count + (b.count - bTopLen) := by
    rw [hns2V.count_eq_length, hns2Tl, hsAcc_rev, hns1Tl, hbBotTl]
    simp [HullStack.toList_empty, hsc, hbc]
  have hnb2_len : nb2.count = bTopLen := by
    rw [hnb2V.count_eq_length, hnb2Tl, hbAcc_rev]
    simp only [HullStack.toList_empty, List.append_nil, List.length_take]
    omega
  have hsAcc_len : sAcc.length = s.count := by rw [hsAccEq]; simp [hsc]
  have hbAcc_len : bAcc.length = bTopLen := by rw [hbAccEq]; simp; omega
  have hbBot_len : bBotStack.toList.length = b.count - bTopLen := by
    rw [hbBotTl, List.length_drop, hbc]
  have hbal1 : ns2.count ≤ 3 * nb2.count + 1 := by omega
  have hbal2 : nb2.count ≤ 3 * ns2.count + 1 := by omega
  have hcost : (popNStack bTopLen b []).2.2 +
      (popIntoStack bBotStack.count bBotStack (.empty dir)).2 +
      (popNStack s.count s []).2.2 +
      (pushListStack sAcc ns1).2 +
      (pushListStack bAcc (.empty (!dir))).2 ≤ 8060 := by omega
  exact ⟨hns2V, hnb2V, hns2D.trans hns1D, hnb2D, hseq, hbal1, hbal2, hcost⟩

/-! ### Symmetric 3-Phase Incremental Rebalancing Automaton (`RebalJob`) -/

/-- The 3 phases of incremental real-time two-stack rebalancing. -/
inductive RebalPhase where
  | popOld (oldSmall oldBig : HullStack) (bTopRem : ℕ)
      (sAcc bAcc : List (ℤ × ℤ))
  | revExtra (sWork sAcc bWork bAcc : List (ℤ × ℤ))
  | pushBatch (sRev bRev : List (ℤ × ℤ))

/-- Background real-time rebalancing job transferring the bottom half of `big` to `small` while
recording live updates in `(sExtra, sKeep)` and `(bExtra, bKeep)`. -/
structure RebalJob where
  /-- Direction flag (`false` = moving from back to front, `true` = front to back). -/
  dir : Bool
  /-- Initial element count of the smaller stack when rebalancing started. -/
  f0 : ℕ
  /-- Initial element count of the larger stack when rebalancing started. -/
  b0 : ℕ
  /-- Newly constructed replacement for the smaller stack. -/
  newSmall : HullStack
  /-- Newly constructed replacement for the larger stack. -/
  newBig : HullStack
  /-- Number of surviving elements from the original smaller stack. -/
  sKeep : ℕ
  /-- Number of surviving elements from the original larger stack. -/
  bKeep : ℕ
  /-- Live elements pushed onto the smaller stack during rebalancing. -/
  sExtra : List (ℤ × ℤ)
  /-- Live elements pushed onto the larger stack during rebalancing. -/
  bExtra : List (ℤ × ℤ)
  /-- Current incremental state-machine phase of the rebalancing job. -/
  phase : RebalPhase

namespace RebalJob

/-- Initialize a `RebalJob` when `f0 = s.count ≥ 16` and `3 * f0 + 2 ≤ b.count ≤ 3 * f0 + 4`. -/
@[expose] def init (dir : Bool) (s b : HullStack) : RebalJob :=
  let bTopLen := (s.count + b.count) / 2
  { dir := dir
    f0 := s.count
    b0 := b.count
    newSmall := .empty dir
    newBig := .empty (!dir)
    sKeep := s.count
    bKeep := bTopLen
    sExtra := []
    bExtra := []
    phase := .popOld s b bTopLen [] [] }

/-- Remaining linear work potential: decreases by at least `1` on every atomic `step` across all
3 phases and drain-round transitions, and increases by at most `4` on a live push (`0` on pop). -/
@[expose] def remWork (j : RebalJob) : ℕ :=
  match j.phase with
  | .popOld oldSmall oldBig _ _ _ =>
      oldBig.count + oldSmall.count + 1 + j.sKeep + j.bKeep +
        4 * (j.sExtra.length + j.bExtra.length)
  | .revExtra sWork _ bWork _ =>
      sWork.length + bWork.length + 1 + j.sKeep + j.bKeep +
        4 * (j.sExtra.length + j.bExtra.length)
  | .pushBatch _ _ =>
      j.sKeep + j.bKeep + 4 * (j.sExtra.length + j.bExtra.length)

/-- One atomic background rebalancing step (`≤ 102` atomic stack steps). Returns `.inl (ns, nb)`
when the rebalance has completely caught up to the live stacks, or `.inr j'` otherwise. -/
@[expose] def step (j : RebalJob) : Sum (HullStack × HullStack) RebalJob × ℕ :=
  match j.phase with
  | .popOld oldSmall oldBig bTopRem sAcc bAcc =>
      match oldBig.top? with
      | some p =>
          let (oldBig', c1) := oldBig.pop
          if bTopRem > 0 then
            (.inr { j with phase := .popOld oldSmall oldBig' (bTopRem - 1) sAcc (p :: bAcc) }, c1)
          else
            let (ns', c2) := j.newSmall.push p
            (.inr { j with
              newSmall := ns'
              phase := .popOld oldSmall oldBig' 0 sAcc bAcc }, c1 + c2)
      | none =>
          match oldSmall.top? with
          | some p =>
              let (oldSmall', c1) := oldSmall.pop
              (.inr { j with phase := .popOld oldSmall' oldBig bTopRem (p :: sAcc) bAcc }, c1)
          | none =>
              (.inr { j with phase := .pushBatch sAcc bAcc }, 1)
  | .revExtra sWork sAcc bWork bAcc =>
      match sWork with
      | p :: rest =>
          (.inr { j with phase := .revExtra rest (p :: sAcc) bWork bAcc }, 1)
      | [] =>
          match bWork with
          | p :: rest =>
              (.inr { j with phase := .revExtra [] sAcc rest (p :: bAcc) }, 1)
          | [] =>
              (.inr { j with phase := .pushBatch sAcc bAcc }, 1)
  | .pushBatch sRev bRev =>
      if j.sKeep > 0 then
        match sRev with
        | p :: rest =>
            let (ns', c1) := j.newSmall.push p
            (.inr { j with
              newSmall := ns'
              sKeep := j.sKeep - 1
              phase := .pushBatch rest bRev }, c1)
        | [] => (.inr { j with sKeep := 0 }, 1)
      else if j.bKeep > 0 then
        match bRev with
        | p :: rest =>
            let (nb', c1) := j.newBig.push p
            (.inr { j with
              newBig := nb'
              bKeep := j.bKeep - 1
              phase := .pushBatch sRev rest }, c1)
        | [] => (.inr { j with bKeep := 0 }, 1)
      else
        match j.sExtra, j.bExtra with
        | [], [] => (.inl (j.newSmall, j.newBig), 1)
        | _, _ =>
            (.inr { j with
              sKeep := j.sExtra.length
              bKeep := j.bExtra.length
              sExtra := []
              bExtra := []
              phase := .revExtra j.sExtra [] j.bExtra [] }, 1)

/-- Advance a `RebalJob` by up to `k` atomic steps, stopping immediately if it finishes. -/
@[expose] def stepN : ℕ → RebalJob → Sum (HullStack × HullStack) RebalJob × ℕ
  | 0, j => (.inr j, 0)
  | k + 1, j =>
      match j.step with
      | (.inl res, c1) => (.inl res, c1)
      | (.inr j', c1) =>
          let (r, c2) := stepN k j'
          (r, c1 + c2)

/-- Record a live push of `p` on side `side` (`true` = front, `false` = back). -/
@[expose] def onPush (j : RebalJob) (side : Bool) (p : ℤ × ℤ) : RebalJob :=
  if side == j.dir then
    { j with sExtra := p :: j.sExtra }
  else
    { j with bExtra := p :: j.bExtra }

/-- Record a live pop on side `side` (`true` = front, `false` = back), costing `≤ 1` step. -/
@[expose] def onPop (j : RebalJob) (side : Bool) : RebalJob × ℕ :=
  if side == j.dir then
    match j.sExtra with
    | _ :: rest => ({ j with sExtra := rest }, 1)
    | [] =>
        if j.sKeep > 0 then ({ j with sKeep := j.sKeep - 1 }, 1)
        else
          let (ns', c) := j.newSmall.pop
          ({ j with newSmall := ns' }, c)
  else
    match j.bExtra with
    | _ :: rest => ({ j with bExtra := rest }, 1)
    | [] =>
        if j.bKeep > 0 then ({ j with bKeep := j.bKeep - 1 }, 1)
        else
          let (nb', c) := j.newBig.pop
          ({ j with newBig := nb' }, c)

/-- Slack-parameterized invariant for `RebalJob` at operation count `opsUsed` (`4 * opsUsed ≤ f0`)
and transient slack `slack` (cleared to `0` by `stepN 44`). -/
def ValidAt (opsUsed slack : ℕ) (j : RebalJob) (liveSmall liveBig : HullStack) : Prop :=
  16 ≤ j.f0 ∧
  3 * j.f0 + 2 ≤ j.b0 ∧
  j.b0 ≤ 3 * j.f0 + 4 ∧
  4 * opsUsed ≤ j.f0 ∧
  j.remWork + 40 * opsUsed ≤ 7 * j.f0 + 7 + slack ∧
  j.newSmall.Valid ∧ j.newBig.Valid ∧
  j.newSmall.isLeft = j.dir ∧ j.newBig.isLeft = !j.dir ∧
  ∃ (small0 big0 : List (ℤ × ℤ)),
    small0.length = j.f0 ∧
    big0.length = j.b0 ∧
    j.f0 - opsUsed ≤ liveSmall.toList.length ∧
    liveSmall.toList.length ≤ j.f0 + opsUsed ∧
    j.b0 - opsUsed ≤ liveBig.toList.length ∧
    liveBig.toList.length ≤ j.b0 + opsUsed ∧
    let bTopLen := (j.f0 + j.b0) / 2
    let bigTop := big0.take bTopLen
    let bigBot := big0.drop bTopLen
    match j.phase with
    | .popOld oldSmall oldBig bTopRem sAcc bAcc =>
        oldSmall.Valid ∧ oldBig.Valid ∧
        oldSmall.isLeft = j.dir ∧ oldBig.isLeft = !j.dir ∧
        j.newBig.toList = [] ∧
        bTopRem ≤ oldBig.toList.length ∧
        bAcc.reverse ++ oldBig.toList.take bTopRem = bigTop ∧
        j.newSmall.toList.reverse ++ oldBig.toList.drop bTopRem = bigBot ∧
        sAcc.reverse ++ oldSmall.toList = small0 ∧
        j.f0 - opsUsed ≤ j.sKeep ∧ j.sKeep ≤ j.f0 ∧
        bTopLen - opsUsed ≤ j.bKeep ∧ j.bKeep ≤ bTopLen ∧
        liveSmall.toList = j.sExtra ++ (small0.reverse.take j.sKeep).reverse ∧
        liveBig.toList = j.bExtra ++ (bigTop.reverse.take j.bKeep).reverse ++ bigBot ∧
        (small0 ++ big0.reverse).Pairwise (ltDir j.dir)
    | .revExtra sWork sAcc bWork bAcc =>
        j.sKeep ≤ (sWork.reverse ++ sAcc).length ∧
        j.bKeep ≤ (bWork.reverse ++ bAcc).length ∧
        liveSmall.toList ++ bigBot.reverse =
          j.sExtra ++ ((sWork.reverse ++ sAcc).take j.sKeep).reverse ++ j.newSmall.toList ∧
        liveBig.toList =
          j.bExtra ++ ((bWork.reverse ++ bAcc).take j.bKeep).reverse ++ j.newBig.toList ++ bigBot
    | .pushBatch sRev bRev =>
        j.sKeep ≤ sRev.length ∧
        j.bKeep ≤ bRev.length ∧
        liveSmall.toList ++ bigBot.reverse =
          j.sExtra ++ (sRev.take j.sKeep).reverse ++ j.newSmall.toList ∧
        liveBig.toList =
          j.bExtra ++ (bRev.take j.bKeep).reverse ++ j.newBig.toList ++ bigBot

/-- Steady-state invariant of an active `RebalJob` (`slack = 0`). -/
def Valid (j : RebalJob) (liveSmall liveBig : HullStack) : Prop :=
  ∃ opsUsed, ValidAt opsUsed 0 j liveSmall liveBig

lemma valid_iff_validAt {j : RebalJob} {ls lb : HullStack} :
    j.Valid ls lb ↔ ∃ opsUsed, ValidAt opsUsed 0 j ls lb := Iff.rfl

lemma valid_init (dir : Bool) {s b : HullStack}
    (hs : s.Valid) (hb : b.Valid) (hsd : s.isLeft = dir) (hbd : b.isLeft = !dir)
    (hpw : (s.toList ++ b.toList.reverse).Pairwise (ltDir dir))
    (hf0 : 16 ≤ s.count) (hblo : 3 * s.count + 2 ≤ b.count) (hbhi : b.count ≤ 3 * s.count + 4) :
    (init dir s b).Valid s b := by
  have hsc : s.count = s.toList.length := hs.count_eq_length
  have hbc : b.count = b.toList.length := hb.count_eq_length
  refine ⟨0, hf0, hblo, hbhi, by dsimp [init]; omega, ?_, HullStack.valid_empty dir,
    HullStack.valid_empty (!dir), rfl, rfl, s.toList, b.toList, hsc.symm, hbc.symm,
    by dsimp [init]; omega, by dsimp [init]; omega,
    by dsimp [init]; omega, by dsimp [init]; omega, ?_⟩
  · simp only [init, remWork, List.length_nil]; omega
  · dsimp only [init]
    refine ⟨hs, hb, hsd, hbd, rfl, by omega, by simp,
      by simp [HullStack.toList_empty], by simp, by omega, by omega,
      by omega, by omega, ?_, ?_, hpw⟩
    · simp only [List.nil_append]
      rw [show s.count = s.toList.reverse.length by simp [hsc], List.take_length,
        List.reverse_reverse]
    · simp only [List.nil_append]
      rw [List.take_of_length_le (by simp), List.reverse_reverse, List.take_append_drop]

private lemma validAt_step {opsUsed slack : ℕ} {j : RebalJob} {ls lb : HullStack}
    (hj : ValidAt opsUsed slack j ls lb)
    (hpw : (ls.toList ++ lb.toList.reverse).Pairwise (ltDir j.dir)) :
    (j.step).2 ≤ 102 ∧
    match (j.step).1 with
    | .inl (ns, nb) =>
        ns.Valid ∧ nb.Valid ∧ ns.isLeft = j.dir ∧ nb.isLeft = !j.dir ∧
        ns.toList ++ nb.toList.reverse = ls.toList ++ lb.toList.reverse ∧
        ns.count ≤ 3 * nb.count + 1 ∧ nb.count ≤ 3 * ns.count + 1
    | .inr j' =>
        ValidAt opsUsed (slack - 1) j' ls lb ∧ j'.dir = j.dir ∧ j'.remWork + 1 ≤ j.remWork := by
  unfold ValidAt at hj
  rcases hj with ⟨hf0, hblo, hbhi, h4ops, hpot, hnsV, hnbV, hnsD, hnbD, small0, big0,
    hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, hph⟩
  set bTopLen := (j.f0 + j.b0) / 2
  set bigTop := big0.take bTopLen
  set bigBot := big0.drop bTopLen
  cases hpeq : j.phase with
  | popOld oldSmall oldBig bTopRem sAcc bAcc =>
    rw [hpeq] at hph
    rcases hph with ⟨hosV, hobV, hosD, hobD, hnbNil, hbTopRemLe, hbTopEq, hbBotEq, hsAccEq,
      hsKLo, hsKHi, hbKLo, hbKHi, hlsEq, hlbEq, hpw0⟩
    have hobCnt : oldBig.count = oldBig.toList.length := hobV.count_eq_length
    have hosCnt : oldSmall.count = oldSmall.toList.length := hosV.count_eq_length
    cases hbtl : oldBig.toList with
    | cons p rest =>
      have htop : oldBig.top? = some p := by rw [HullStack.top?_eq_head?, hbtl]; rfl
      obtain ⟨hobV', hobD', hobTl', hc1⟩ := HullStack.pop_spec hobV
      have hobTl_eq : (oldBig.pop).1.toList = rest := by rw [hobTl', hbtl]; rfl
      have hobCnt' : (oldBig.pop).1.count = rest.length := by
        rw [hobV'.count_eq_length, hobTl_eq]
      by_cases hrem : bTopRem > 0
      · simp only [step, hpeq, htop, hrem, ↓reduceIte]
        have hdrop : (oldBig.pop).1.count + oldSmall.count + 1 + j.sKeep + j.bKeep +
            4 * (j.sExtra.length + j.bExtra.length) + 1 ≤ j.remWork := by
          simp only [remWork, hpeq]; simp only [hbtl, List.length_cons] at hobCnt; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        refine ⟨hosV, hobV', hosD, hobD'.trans hobD, hnbNil, ?_, ?_, ?_, hsAccEq,
          hsKLo, hsKHi, hbKLo, hbKHi, hlsEq, hlbEq, hpw0⟩
        · rw [hobTl_eq]; simp [hbtl] at hbTopRemLe; omega
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bTopRem ≠ 0)
          rw [hobTl_eq]; simp only [List.reverse_cons, List.append_assoc]
          simpa [hbtl] using hbTopEq
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bTopRem ≠ 0)
          rw [hobTl_eq]; simpa [hbtl] using hbBotEq
      · have hrem0 : bTopRem = 0 := by omega
        have hp_ns : ∀ q ∈ j.newSmall.toList, ltDir j.newSmall.isLeft p q := by
          rw [hnsD]
          have hbot_rev : bigBot.reverse = rest.reverse ++ [p] ++ j.newSmall.toList := by
            dsimp only [bigBot]
            rw [← hbBotEq, hrem0, hbtl]; simp [List.drop_zero, List.reverse_append]
          have hbig0_rev : big0.reverse = bigBot.reverse ++ bigTop.reverse := by
            conv_lhs => rw [← List.take_append_drop bTopLen big0]
            rw [List.reverse_append]
          have hpw_bot : bigBot.reverse.Pairwise (ltDir j.dir) := by
            rw [hbig0_rev] at hpw0
            exact (List.pairwise_append.mp (List.pairwise_append.mp hpw0).2.1).1
          rw [hbot_rev] at hpw_bot
          exact pairwise_rev_ltDir_push hpw_bot
        obtain ⟨hnsV', hnsD', hnsTl', hc2⟩ := HullStack.push_spec hnsV p hp_ns
        simp only [step, hpeq, htop, hrem, ↓reduceIte]
        have hdrop : (oldBig.pop).1.count + oldSmall.count + 1 + j.sKeep + j.bKeep +
            4 * (j.sExtra.length + j.bExtra.length) + 1 ≤ j.remWork := by
          simp only [remWork, hpeq]; simp only [hbtl, List.length_cons] at hobCnt; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV', hnbV,
          hnsD'.trans hnsD, hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        refine ⟨hosV, hobV', hosD, hobD'.trans hobD, hnbNil, by omega, ?_, ?_, hsAccEq,
          hsKLo, hsKHi, hbKLo, hbKHi, hlsEq, hlbEq, hpw0⟩
        · simpa [hrem0] using hbTopEq
        · rw [hnsTl', hobTl_eq]
          simpa [hrem0, hbtl, List.reverse_cons, List.append_assoc] using hbBotEq
    | nil =>
      have htopB : oldBig.top? = none := by rw [HullStack.top?_eq_head?, hbtl]; rfl
      have hrem0 : bTopRem = 0 := by simp [hbtl] at hbTopRemLe; omega
      cases hstl : oldSmall.toList with
      | cons p rest =>
        have htopS : oldSmall.top? = some p := by rw [HullStack.top?_eq_head?, hstl]; rfl
        obtain ⟨hosV', hosD', hosTl', hc1⟩ := HullStack.pop_spec hosV
        have hosTl_eq : (oldSmall.pop).1.toList = rest := by rw [hosTl', hstl]; rfl
        have hosCnt' : (oldSmall.pop).1.count = rest.length := by
          rw [hosV'.count_eq_length, hosTl_eq]
        simp only [step, hpeq, htopB, htopS]
        have hdrop : oldBig.count + (oldSmall.pop).1.count + 1 + j.sKeep + j.bKeep +
            4 * (j.sExtra.length + j.bExtra.length) + 1 ≤ j.remWork := by
          simp only [remWork, hpeq]; simp only [hstl, List.length_cons] at hosCnt; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        refine ⟨hosV', hobV, hosD'.trans hosD, hobD, hnbNil, hbTopRemLe, hbTopEq, hbBotEq, ?_,
          hsKLo, hsKHi, hbKLo, hbKHi, hlsEq, hlbEq, hpw0⟩
        rw [hosTl_eq]; simpa [hstl, List.reverse_cons, List.append_assoc] using hsAccEq
      | nil =>
        have htopS : oldSmall.top? = none := by rw [HullStack.top?_eq_head?, hstl]; rfl
        simp only [step, hpeq, htopB, htopS]
        have hsAcc_eq : sAcc = small0.reverse := by
          have h1 : sAcc.reverse = small0 := by simpa [hstl] using hsAccEq
          rw [← h1, List.reverse_reverse]
        have hbAcc_eq : bAcc = bigTop.reverse := by
          dsimp only [bigTop]
          have h1 : bAcc.reverse = big0.take bTopLen := by simpa [hbtl, hrem0] using hbTopEq
          rw [← h1, List.reverse_reverse]
        have hns_eq : j.newSmall.toList = bigBot.reverse := by
          dsimp only [bigBot]
          have h1 : j.newSmall.toList.reverse = big0.drop bTopLen := by
            simpa [hbtl, hrem0] using hbBotEq
          rw [← h1, List.reverse_reverse]
        have hdrop : j.sKeep + j.bKeep + 4 * (j.sExtra.length + j.bExtra.length) + 1 ≤
            j.remWork := by simp only [remWork, hpeq]; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        refine ⟨by rw [hsAcc_eq, List.length_reverse, hs0len]; exact hsKHi,
          by rw [hbAcc_eq, List.length_reverse]; simp [bigTop, hb0len]; omega, ?_, ?_⟩
        · rw [hsAcc_eq, hns_eq, hlsEq, List.append_assoc]
        · rw [hbAcc_eq, hnbNil, hlbEq]; simp [List.append_assoc, bigTop, bTopLen]
  | revExtra sWork sAcc bWork bAcc =>
    rw [hpeq] at hph
    rcases hph with ⟨hsKLe, hbKLe, hlsEq, hlbEq⟩
    cases sWork with
    | cons p rest =>
      simp only [step, hpeq]
      have hdrop : rest.length + bWork.length + 1 + j.sKeep + j.bKeep +
          4 * (j.sExtra.length + j.bExtra.length) + 1 ≤ j.remWork := by
        simp only [remWork, hpeq, List.length_cons]; omega
      refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
      refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV, hnsD, hnbD,
        small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
      have heq : rest.reverse ++ (p :: sAcc) = (p :: rest).reverse ++ sAcc := by
        simp [List.reverse_cons]
      exact ⟨by rw [heq]; exact hsKLe, hbKLe, by rw [heq]; exact hlsEq, hlbEq⟩
    | nil =>
      cases bWork with
      | cons p rest =>
        simp only [step, hpeq]
        have hdrop : 0 + rest.length + 1 + j.sKeep + j.bKeep +
            4 * (j.sExtra.length + j.bExtra.length) + 1 ≤ j.remWork := by
          simp only [remWork, hpeq, List.length_nil, List.length_cons]; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork, List.length_nil]; omega,
          hnsV, hnbV, hnsD, hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        have heq : rest.reverse ++ (p :: bAcc) = (p :: rest).reverse ++ bAcc := by
          simp [List.reverse_cons]
        exact ⟨hsKLe, by rw [heq]; exact hbKLe, hlsEq, by rw [heq]; exact hlbEq⟩
      | nil =>
        simp only [step, hpeq]
        have hdrop : j.sKeep + j.bKeep + 4 * (j.sExtra.length + j.bExtra.length) + 1 ≤
            j.remWork := by simp only [remWork, hpeq, List.length_nil]; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        simpa using And.intro hsKLe (And.intro hbKLe (And.intro hlsEq hlbEq))
  | pushBatch sRev bRev =>
    rw [hpeq] at hph
    rcases hph with ⟨hsKLe, hbKLe, hlsEq, hlbEq⟩
    by_cases hsK : j.sKeep > 0
    · cases sRev with
      | nil => simp at hsKLe; omega
      | cons p rest =>
        have htake_eq : ((p :: rest).take j.sKeep).reverse =
            (rest.take (j.sKeep - 1)).reverse ++ [p] := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.sKeep ≠ 0)
          simp [hm, List.reverse_cons]
        have hp_ns : ∀ q ∈ j.newSmall.toList, ltDir j.newSmall.isLeft p q := by
          rw [hnsD]
          have hpw_ls : (ls.toList ++ bigBot.reverse).Pairwise (ltDir j.dir) := by
            have hlb_rev : lb.toList.reverse =
                bigBot.reverse ++
                  (j.bExtra ++ (bRev.take j.bKeep).reverse ++ j.newBig.toList).reverse := by
              rw [hlbEq, List.reverse_append]
            have hpw' : ((ls.toList ++ bigBot.reverse) ++
                (j.bExtra ++ (bRev.take j.bKeep).reverse ++ j.newBig.toList).reverse).Pairwise
                (ltDir j.dir) := by
              simpa [hlb_rev, List.append_assoc] using hpw
            exact (List.pairwise_append.mp hpw').1
          rw [hlsEq, htake_eq] at hpw_ls
          have hpw'' : ((j.sExtra ++ (rest.take (j.sKeep - 1)).reverse) ++ [p] ++
              j.newSmall.toList).Pairwise (ltDir j.dir) := by
            simpa [List.append_assoc] using hpw_ls
          exact pairwise_rev_ltDir_push hpw''
        obtain ⟨hnsV', hnsD', hnsTl', hc1⟩ := HullStack.push_spec hnsV p hp_ns
        simp only [step, hpeq, hsK, ↓reduceIte]
        have hdrop : (j.sKeep - 1) + j.bKeep + 4 * (j.sExtra.length + j.bExtra.length) + 1 ≤
            j.remWork := by simp only [remWork, hpeq]; omega
        refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
        refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV', hnbV,
          hnsD'.trans hnsD, hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
        dsimp only
        refine ⟨by simp at hsKLe; omega, hbKLe, ?_, hlbEq⟩
        rw [hnsTl', hlsEq, htake_eq]; simp [List.append_assoc]
    · by_cases hbK : j.bKeep > 0
      · cases bRev with
        | nil => simp at hbKLe; omega
        | cons p rest =>
          have htake_eq : ((p :: rest).take j.bKeep).reverse =
              (rest.take (j.bKeep - 1)).reverse ++ [p] := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.bKeep ≠ 0)
            simp [hm, List.reverse_cons]
          have hp_nb : ∀ q ∈ j.newBig.toList, ltDir j.newBig.isLeft p q := by
            rw [hnbD]
            have hpw_lb : lb.toList.reverse.Pairwise (ltDir j.dir) :=
              (List.pairwise_append.mp hpw).2.1
            rw [hlbEq, htake_eq] at hpw_lb
            have hpw'' : ((bigBot.reverse ++ j.newBig.toList.reverse) ++ [p] ++
                (j.bExtra ++ (rest.take (j.bKeep - 1)).reverse).reverse).Pairwise
                (ltDir j.dir) := by
              simpa [List.reverse_append, List.append_assoc] using hpw_lb
            have hleft := pairwise_rev_ltDir_push_left hpw''
            intro q hq
            exact hleft q (by simp [hq])
          obtain ⟨hnbV', hnbD', hnbTl', hc1⟩ := HullStack.push_spec hnbV p hp_nb
          simp only [step, hpeq, hsK, hbK, ↓reduceIte]
          have hdrop : j.sKeep + (j.bKeep - 1) + 4 * (j.sExtra.length + j.bExtra.length) + 1 ≤
              j.remWork := by simp only [remWork, hpeq]; omega
          refine ⟨by omega, ?_, trivial, by simpa [remWork] using hdrop⟩
          refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork]; omega, hnsV, hnbV', hnsD,
            hnbD'.trans hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
          dsimp only
          refine ⟨hsKLe, by simp at hbKLe; omega, hlsEq, ?_⟩
          rw [hnbTl', hlbEq, htake_eq]; simp [List.append_assoc, bTopLen]
      · have hsK0 : j.sKeep = 0 := by omega
        have hbK0 : j.bKeep = 0 := by omega
        cases hsE : j.sExtra with
        | nil =>
          cases hbE : j.bExtra with
          | nil =>
            simp only [step, hpeq, hsK, hbK, hsE, hbE, ↓reduceIte]
            have hns_eq : j.newSmall.toList = ls.toList ++ bigBot.reverse := by
              simpa [hsE, hsK0] using hlsEq.symm
            have hnb_eq : j.newBig.toList ++ bigBot = lb.toList := by
              simpa [hbE, hbK0] using hlbEq.symm
            have hseq : j.newSmall.toList ++ j.newBig.toList.reverse =
                ls.toList ++ lb.toList.reverse := by
              rw [hns_eq, ← hnb_eq, List.reverse_append, List.append_assoc]
            have hbbLen : bigBot.length = j.b0 - bTopLen := by
              simp [bigBot, hb0len]
            have hnsCnt : j.newSmall.count = ls.toList.length + bigBot.length := by
              rw [hnsV.count_eq_length, hns_eq]; simp
            have hnbCnt : j.newBig.count + bigBot.length = lb.toList.length := by
              rw [hnbV.count_eq_length]; have := congrArg List.length hnb_eq
              simpa using this
            exact ⟨by omega, hnsV, hnbV, hnsD, hnbD, hseq, by omega, by omega⟩
          | cons pb restb =>
            simp only [step, hpeq, hsK, hbK, hsE, hbE, ↓reduceIte]
            have hdrop : (0 + (pb :: restb).length + 1 + 0 + (pb :: restb).length + 4 * (0 + 0)) +
                1 ≤ j.remWork := by
              simp only [remWork, hpeq, hsE, hbE, List.length_nil, List.length_cons]; omega
            refine ⟨by omega, ?_, trivial, by simpa [remWork, List.length_nil] using hdrop⟩
            refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork, List.length_nil]; omega,
              hnsV, hnbV, hnsD, hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
            dsimp only
            refine ⟨by simp, by simp, ?_, ?_⟩
            · simpa [hsE, hsK0] using hlsEq
            · rw [List.append_nil, List.take_of_length_le (by simp), List.reverse_reverse]
              simpa [hbE, hbK0] using hlbEq
        | cons ps rests =>
          simp only [step, hpeq, hsK, hbK, hsE, ↓reduceIte]
          have hdrop : ((ps :: rests).length + j.bExtra.length + 1 + (ps :: rests).length +
              j.bExtra.length + 4 * (0 + 0)) + 1 ≤ j.remWork := by
            simp only [remWork, hpeq, hsE, List.length_cons]; omega
          refine ⟨by omega, ?_, trivial, by simpa [remWork, List.length_nil] using hdrop⟩
          refine ⟨hf0, hblo, hbhi, h4ops, by simp only [remWork, List.length_nil]; omega,
            hnsV, hnbV, hnsD, hnbD, small0, big0, hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, ?_⟩
          dsimp only
          refine ⟨by simp, by simp, ?_, ?_⟩
          · rw [List.append_nil, List.take_of_length_le (by simp), List.reverse_reverse]
            simpa [hsE, hsK0] using hlsEq
          · rw [List.append_nil, List.take_of_length_le (by simp), List.reverse_reverse]
            simpa [hbK0] using hlbEq

lemma validAt_stepN :
    ∀ (k opsUsed slack : ℕ) {j : RebalJob} {ls lb : HullStack},
      ValidAt opsUsed slack j ls lb →
      (ls.toList ++ lb.toList.reverse).Pairwise (ltDir j.dir) →
      (stepN k j).2 ≤ 102 * k ∧
      match (stepN k j).1 with
      | .inl (ns, nb) =>
          ns.Valid ∧ nb.Valid ∧ ns.isLeft = j.dir ∧ nb.isLeft = !j.dir ∧
          ns.toList ++ nb.toList.reverse = ls.toList ++ lb.toList.reverse ∧
          ns.count ≤ 3 * nb.count + 1 ∧ nb.count ≤ 3 * ns.count + 1
      | .inr j' =>
          ValidAt opsUsed (slack - k) j' ls lb ∧ j'.dir = j.dir := by
  intro k
  induction k with
  | zero =>
    intro opsUsed slack j ls lb hj _
    exact ⟨by simp [stepN], by simpa [stepN] using hj, rfl⟩
  | succ k ih =>
    intro opsUsed slack j ls lb hj hpw
    obtain ⟨hc1, hst⟩ := validAt_step hj hpw
    unfold stepN
    cases h1 : j.step with
    | mk res c1 =>
      rw [h1] at hc1 hst
      cases res with
      | inl pair =>
        exact ⟨by simp only [Nat.mul_add, Nat.mul_one]; omega, hst⟩
      | inr j1 =>
        obtain ⟨hj1, hdir1, _⟩ := hst
        have hpw1 : (ls.toList ++ lb.toList.reverse).Pairwise (ltDir j1.dir) := by
          rwa [hdir1]
        obtain ⟨hc2, hrest⟩ := ih opsUsed (slack - 1) hj1 hpw1
        dsimp only
        cases h2 : stepN k j1 with
        | mk res2 c2 =>
          rw [h2] at hc2 hrest
          cases res2 with
          | inl pair =>
            refine ⟨by omega, ?_⟩
            simpa [hdir1] using hrest
          | inr j2 =>
            obtain ⟨hj2, hdir2⟩ := hrest
            have hsub : slack - 1 - k = slack - (k + 1) := by omega
            rw [hsub] at hj2
            exact ⟨by omega, hj2, hdir2.trans hdir1⟩

lemma validAt_onPush {opsUsed : ℕ} {j : RebalJob} {ls lb ls' lb' : HullStack}
    (side : Bool) (p : ℤ × ℤ) (hj : ValidAt opsUsed 0 j ls lb)
    (hls' : ls'.toList = if side == j.dir then p :: ls.toList else ls.toList)
    (hlb' : lb'.toList = if side == j.dir then lb.toList else p :: lb.toList) :
    ValidAt (opsUsed + 1) 44 (j.onPush side p) ls' lb' ∧ (j.onPush side p).dir = j.dir := by
  unfold ValidAt at hj
  rcases hj with ⟨hf0, hblo, hbhi, h4ops, hpot, hnsV, hnbV, hnsD, hnbD, small0, big0,
    hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, hph⟩
  have h4ops' : 4 * (opsUsed + 1) ≤ j.f0 := by omega
  by_cases hsd : side == j.dir
  · simp only [onPush, hsd, ↓reduceIte]
    unfold ValidAt; dsimp only
    have hrem : ({ j with sExtra := p :: j.sExtra }).remWork = j.remWork + 4 := by
      unfold remWork; cases j.phase <;> simp <;> omega
    have hls_eq : ls'.toList = p :: ls.toList := by simpa [hsd] using hls'
    have hlb_eq : lb'.toList = lb.toList := by simpa [hsd] using hlb'
    refine ⟨⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD, small0, big0,
      hs0len, hb0len, by rw [hls_eq]; simp; omega, by rw [hls_eq]; simp; omega,
      by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
    rw [hls_eq, hlb_eq]
    cases hpeq : j.phase with
    | popOld oldSmall oldBig bTopRem sAcc bAcc =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, h11, by omega, h13,
        by simp [h14], h15, h16⟩
    | revExtra sWork sAcc bWork bAcc =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simp [h3], h4⟩
    | pushBatch sRev bRev =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by simp [h3], h4⟩
  · simp only [onPush, hsd, Bool.false_eq_true, ↓reduceIte]
    unfold ValidAt; dsimp only
    have hrem : ({ j with bExtra := p :: j.bExtra }).remWork = j.remWork + 4 := by
      unfold remWork; cases j.phase <;> simp <;> omega
    have hls_eq : ls'.toList = ls.toList := by simpa [hsd] using hls'
    have hlb_eq : lb'.toList = p :: lb.toList := by simpa [hsd] using hlb'
    refine ⟨⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD, small0, big0,
      hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
      by rw [hlb_eq]; simp; omega, by rw [hlb_eq]; simp; omega, ?_⟩, trivial⟩
    rw [hls_eq, hlb_eq]
    cases hpeq : j.phase with
    | popOld oldSmall oldBig bTopRem sAcc bAcc =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, h11, by omega, h13,
        h14, by simp [h15], h16⟩
    | revExtra sWork sAcc bWork bAcc =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by simp [h4]⟩
    | pushBatch sRev bRev =>
      rw [hpeq] at hph
      rcases hph with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by simp [h4]⟩

lemma validAt_onPop {opsUsed : ℕ} {j : RebalJob} {ls lb ls' lb' : HullStack}
    (side : Bool) (hj : ValidAt opsUsed 0 j ls lb)
    (hls' : ls'.toList = if side == j.dir then ls.toList.tail else ls.toList)
    (hlb' : lb'.toList = if side == j.dir then lb.toList else lb.toList.tail) :
    (j.onPop side).2 ≤ 1 ∧
    ValidAt (opsUsed + 1) 44 (j.onPop side).1 ls' lb' ∧ (j.onPop side).1.dir = j.dir := by
  unfold ValidAt at hj
  rcases hj with ⟨hf0, hblo, hbhi, h4ops, hpot, hnsV, hnbV, hnsD, hnbD, small0, big0,
    hs0len, hb0len, hlsLo, hlsHi, hlbLo, hlbHi, hph⟩
  have h4ops' : 4 * (opsUsed + 1) ≤ j.f0 := by omega
  have hlsPos : 0 < ls.toList.length := by omega
  have hlbPos : 0 < lb.toList.length := by omega
  set bTopLen := (j.f0 + j.b0) / 2
  set bigTop := big0.take bTopLen
  set bigBot := big0.drop bTopLen
  by_cases hsd : side == j.dir
  · have hls_eq : ls'.toList = ls.toList.tail := by simpa [hsd] using hls'
    have hlb_eq : lb'.toList = lb.toList := by simpa [hsd] using hlb'
    have hlsTailLen : ls.toList.tail.length = ls.toList.length - 1 := List.length_tail
    cases hsE : j.sExtra with
    | cons _ rest =>
      simp only [onPop, hsd, hsE, ↓reduceIte]
      unfold ValidAt; dsimp only
      have hrem : ({ j with sExtra := rest }).remWork ≤ j.remWork := by
        unfold remWork; cases j.phase <;> simp [hsE]
      refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD,
        small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
        by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
      rw [hls_eq, hlb_eq]
      cases hpeq : j.phase with
      | popOld oldSmall oldBig bTopRem sAcc bAcc =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, h11, by omega, h13,
          by rw [h14, hsE]; rfl, h15, h16⟩
      | revExtra sWork sAcc bWork bAcc =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, ?_, h4⟩
        have htl := congrArg List.tail h3
        have hne : ls.toList ≠ [] := List.ne_nil_of_length_pos hlsPos
        simpa [hsE, List.tail_append_of_ne_nil hne] using htl
      | pushBatch sRev bRev =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, h2, ?_, h4⟩
        have htl := congrArg List.tail h3
        have hne : ls.toList ≠ [] := List.ne_nil_of_length_pos hlsPos
        simpa [hsE, List.tail_append_of_ne_nil hne] using htl
    | nil =>
      by_cases hsK : j.sKeep > 0
      · simp only [onPop, hsd, hsE, hsK, ↓reduceIte]
        unfold ValidAt; dsimp only
        have hrem : ({ j with sKeep := j.sKeep - 1, sExtra := [] }).remWork ≤ j.remWork := by
          unfold remWork; cases j.phase <;> simp [hsE]
        refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
          by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
        rw [hls_eq, hlb_eq]
        cases hpeq : j.phase with
        | popOld oldSmall oldBig bTopRem sAcc bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, by omega, by omega, h13, ?_,
            h15, h16⟩
          rw [hsE] at h14
          simp only [List.nil_append] at h14 ⊢
          rw [take_sub_one_reverse_tail hsK (by rw [List.length_reverse, hs0len]; exact h11), ← h14]
        | revExtra sWork sAcc bWork bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, h2, ?_, h4⟩
          rw [hsE] at h3; simp only [List.nil_append] at h3 ⊢
          have hne_ls : ls.toList ≠ [] := List.ne_nil_of_length_pos hlsPos
          have hne_tk : ((sWork.reverse ++ sAcc).take j.sKeep).reverse ≠ [] := by
            intro hn; have := congrArg List.length hn
            simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
          have htl := congrArg List.tail h3
          rw [List.tail_append_of_ne_nil hne_ls, List.tail_append_of_ne_nil hne_tk,
            ← take_sub_one_reverse_tail hsK h1] at htl
          exact htl
        | pushBatch sRev bRev =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, h2, ?_, h4⟩
          rw [hsE] at h3; simp only [List.nil_append] at h3 ⊢
          have hne_ls : ls.toList ≠ [] := List.ne_nil_of_length_pos hlsPos
          have hne_tk : (sRev.take j.sKeep).reverse ≠ [] := by
            intro hn; have := congrArg List.length hn
            simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
          have htl := congrArg List.tail h3
          rw [List.tail_append_of_ne_nil hne_ls, List.tail_append_of_ne_nil hne_tk,
            ← take_sub_one_reverse_tail hsK h1] at htl
          exact htl
      · have hsK0 : j.sKeep = 0 := by omega
        obtain ⟨hnsV', hnsD', hnsTl', hc1⟩ := HullStack.pop_spec hnsV
        simp only [onPop, hsd, hsE, hsK, ↓reduceIte]
        unfold ValidAt; dsimp only
        have hrem : ({ j with newSmall := (j.newSmall.pop).1, sExtra := [] }).remWork ≤
            j.remWork := by
          unfold remWork; cases j.phase <;> simp [hsE]
        refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV', hnbV, hnsD'.trans hnsD, hnbD,
          small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
          by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
        rw [hls_eq, hlb_eq]
        cases hpeq : j.phase with
        | popOld oldSmall oldBig bTopRem sAcc bAcc =>
          rw [hpeq] at hph; omega
        | revExtra sWork sAcc bWork bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, ?_, h4⟩
          rw [hsE, hsK0] at h3
          rw [hsK0]
          simp only [List.nil_append, List.take_zero, List.reverse_nil] at h3 ⊢
          rw [hnsTl', ← h3, List.tail_append_of_ne_nil (List.ne_nil_of_length_pos hlsPos)]
        | pushBatch sRev bRev =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, ?_, h4⟩
          rw [hsE, hsK0] at h3
          rw [hsK0]
          simp only [List.nil_append, List.take_zero, List.reverse_nil] at h3 ⊢
          rw [hnsTl', ← h3, List.tail_append_of_ne_nil (List.ne_nil_of_length_pos hlsPos)]
  · have hls_eq : ls'.toList = ls.toList := by simpa [hsd] using hls'
    have hlb_eq : lb'.toList = lb.toList.tail := by simpa [hsd] using hlb'
    have hlbTailLen : lb.toList.tail.length = lb.toList.length - 1 := List.length_tail
    cases hbE : j.bExtra with
    | cons _ rest =>
      simp only [onPop, hsd, Bool.false_eq_true, hbE, ↓reduceIte]
      unfold ValidAt; dsimp only
      have hrem : ({ j with bExtra := rest }).remWork ≤ j.remWork := by
        unfold remWork; cases j.phase <;> simp [hbE]
      refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD,
        small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
        by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
      rw [hls_eq, hlb_eq]
      cases hpeq : j.phase with
      | popOld oldSmall oldBig bTopRem sAcc bAcc =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, h11, by omega, h13,
          h14, by rw [h15, hbE]; rfl, h16⟩
      | revExtra sWork sAcc bWork bAcc =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, by rw [h4, hbE]; rfl⟩
      | pushBatch sRev bRev =>
        rw [hpeq] at hph
        rcases hph with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, by rw [h4, hbE]; rfl⟩
    | nil =>
      by_cases hbK : j.bKeep > 0
      · simp only [onPop, hsd, Bool.false_eq_true, hbE, hbK, ↓reduceIte]
        unfold ValidAt; dsimp only
        have hrem : ({ j with bKeep := j.bKeep - 1, bExtra := [] }).remWork ≤ j.remWork := by
          unfold remWork; cases j.phase <;> simp [hbE]
        refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV, hnsD, hnbD,
          small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
          by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
        rw [hls_eq, hlb_eq]
        cases hpeq : j.phase with
        | popOld oldSmall oldBig bTopRem sAcc bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, h11, by omega, by omega, h14, ?_,
            h16⟩
          rw [hbE] at h15; simp only [List.nil_append] at h15 ⊢
          have hbtLen : bigTop.reverse.length = bTopLen := by simp [bigTop, hb0len]; omega
          have hne_tk : (bigTop.reverse.take j.bKeep).reverse ≠ [] := by
            intro hn; have := congrArg List.length hn; simp [hbtLen] at this; omega
          rw [h15, List.tail_append_of_ne_nil hne_tk,
            ← take_sub_one_reverse_tail hbK (by omega)]
        | revExtra sWork sAcc bWork bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, by omega, h3, ?_⟩
          rw [hbE] at h4; simp only [List.nil_append] at h4 ⊢
          have hne_tk : ((bWork.reverse ++ bAcc).take j.bKeep).reverse ≠ [] := by
            intro hn; have := congrArg List.length hn
            simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
          have htl := congrArg List.tail h4
          rw [List.append_assoc, List.tail_append_of_ne_nil hne_tk, ← List.append_assoc,
            ← take_sub_one_reverse_tail hbK h2] at htl
          exact htl
        | pushBatch sRev bRev =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, by omega, h3, ?_⟩
          rw [hbE] at h4; simp only [List.nil_append] at h4 ⊢
          have hne_tk : (bRev.take j.bKeep).reverse ≠ [] := by
            intro hn; have := congrArg List.length hn
            simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
          have htl := congrArg List.tail h4
          rw [List.append_assoc, List.tail_append_of_ne_nil hne_tk, ← List.append_assoc,
            ← take_sub_one_reverse_tail hbK h2] at htl
          exact htl
      · have hbK0 : j.bKeep = 0 := by omega
        obtain ⟨hnbV', hnbD', hnbTl', hc1⟩ := HullStack.pop_spec hnbV
        simp only [onPop, hsd, Bool.false_eq_true, hbE, hbK, ↓reduceIte]
        unfold ValidAt; dsimp only
        have hrem : ({ j with newBig := (j.newBig.pop).1, bExtra := [] }).remWork ≤
            j.remWork := by
          unfold remWork; cases j.phase <;> simp [hbE]
        refine ⟨by omega, ⟨hf0, hblo, hbhi, h4ops', by omega, hnsV, hnbV', hnsD, hnbD'.trans hnbD,
          small0, big0, hs0len, hb0len, by rw [hls_eq]; omega, by rw [hls_eq]; omega,
          by rw [hlb_eq]; omega, by rw [hlb_eq]; omega, ?_⟩, trivial⟩
        rw [hls_eq, hlb_eq]
        cases hpeq : j.phase with
        | popOld oldSmall oldBig bTopRem sAcc bAcc =>
          rw [hpeq] at hph; omega
        | revExtra sWork sAcc bWork bAcc =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rw [hbE, hbK0] at h4
          rw [hbK0]
          simp only [List.nil_append, List.take_zero, List.reverse_nil] at h4 ⊢
          have hnbNe : j.newBig.toList ≠ [] := by
            intro hn; rw [hn, List.nil_append] at h4
            have := congrArg List.length h4; simp [hb0len] at this; omega
          rw [h4, List.tail_append_of_ne_nil hnbNe, hnbTl']
        | pushBatch sRev bRev =>
          rw [hpeq] at hph
          rcases hph with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, h3, ?_⟩
          rw [hbE, hbK0] at h4
          rw [hbK0]
          simp only [List.nil_append, List.take_zero, List.reverse_nil] at h4 ⊢
          have hnbNe : j.newBig.toList ≠ [] := by
            intro hn; rw [hn, List.nil_append] at h4
            have := congrArg List.length h4; simp [hb0len] at this; omega
          rw [h4, List.tail_append_of_ne_nil hnbNe, hnbTl']

lemma valid_nonempty_sides {j : RebalJob} {ls lb : HullStack} (hj : j.Valid ls lb) :
    0 < ls.toList.length ∧ 0 < lb.toList.length := by
  rcases hj with ⟨opsUsed, hf0, hblo, _, h4ops, _, _, _, _, _, _, _, _, _, hlsLo, _, hlbLo, _, _⟩
  omega

end RebalJob

end Papers.arxiv_2510_16454

end
