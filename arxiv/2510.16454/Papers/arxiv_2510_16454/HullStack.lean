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

public import Papers.arxiv_2510_16454.BgMerge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Time Persistent Upper-Hull Stack (`HullStack`)

This module implements a persistent real-time monotonic upper-hull stack (`HullStack`),
parameterized by growth direction `isLeft : Bool` (`true` for strictly decreasing $x$-pushes,
`false` for strictly increasing $x$-pushes), supporting:

* `HullStack.push` in $O(1)$ worst-case atomic steps (`101` steps),
* `HullStack.pop` in $O(1)$ worst-case atomic steps (`1` step, restoring the persistent snapshot),
* `HullStack.tangent` in $O(\log n)$ worst-case atomic steps
  ($\le 4 \lfloor \log_2(n+1) \rfloor + 4$).

## Main definitions

* `Papers.«arxiv-2510.16454».HullStack`: persistent real-time monotonic upper-hull stack.
* `HullStack.push`, `HullStack.pop`, `HullStack.top?`, `HullStack.tangent`, `HullStack.Valid`.

## Main results

* `Papers.«arxiv-2510.16454».HullStack.push_spec`: $O(1)$ worst-case push preserving `Valid`.
* `Papers.«arxiv-2510.16454».HullStack.pop_spec`: $O(1)$ worst-case pop preserving `Valid`.
* `Papers.«arxiv-2510.16454».HullStack.tangent_spec`: $O(\log n)$ worst-case exact tangent query.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454, Section 5.3, Theorem `thm:brewer`.
* H. Brewer, G. S. Brodal, and H. Wang, *Dynamic Convex Hulls for Constant-Time Insertion and
  Deletion at Extremities*, SoCG 2024.
-/

public section

namespace Papers.arxiv_2510_16454

/-- Persistent real-time monotonic upper-hull stack. Each `cons` snapshot retains `prev` so `pop`
restores the exact prior state in $O(1)$ worst-case time, while `push` advances `BgMerge` by `100`
atomic steps to keep buffer lengths $O(\log n)$. -/
inductive HullStack where
  | empty (isLeft : Bool)
  | cons (isLeft : Bool) (topPt : ℤ × ℤ) (base : HullTree)
      (pending buf : List (ℤ × ℤ)) (bufLen : ℕ) (bg : BgMerge)
      (cap count logVal nextPow : ℕ) (prev : HullStack)

namespace HullStack

/-- Direction of growth (`true` = left-growing / decreasing $x$, `false` = right-growing /
increasing $x$). -/
@[expose] def isLeft : HullStack → Bool
  | .empty b => b
  | .cons b _ _ _ _ _ _ _ _ _ _ _ => b

/-- Current number of elements stored in the stack ($O(1)$ accessor). -/
@[expose] def count : HullStack → ℕ
  | .empty _ => 0
  | .cons _ _ _ _ _ _ _ _ c _ _ _ => c

/-- Current top (most recently pushed) point of the stack ($O(1)$ accessor). -/
@[expose] def top? : HullStack → Option (ℤ × ℤ)
  | .empty _ => none
  | .cons _ p _ _ _ _ _ _ _ _ _ _ => some p

/-- Sequence of elements stored in the stack from top (most recently pushed) to bottom. -/
@[expose] def toList : HullStack → List (ℤ × ℤ)
  | .empty _ => []
  | .cons _ p _ _ _ _ _ _ _ _ _ prev => p :: prev.toList

lemma toList_empty (b : Bool) : (HullStack.empty b).toList = [] := rfl

lemma count_empty (b : Bool) : (HullStack.empty b).count = 0 := rfl

lemma isLeft_empty (b : Bool) : (HullStack.empty b).isLeft = b := rfl

/-- Base upper-hull `HullTree` stored at the top frame of `HullStack`. -/
@[expose] def baseField : HullStack → HullTree
  | .empty _ => .nil
  | .cons _ _ b _ _ _ _ _ _ _ _ _ => b

/-- Pending block list currently being merged into `baseField`. -/
@[expose] def pendingField : HullStack → List (ℤ × ℤ)
  | .empty _ => []
  | .cons _ _ _ pend _ _ _ _ _ _ _ _ => pend

/-- Active push buffer accumulating points before the next background merge. -/
@[expose] def bufField : HullStack → List (ℤ × ℤ)
  | .empty _ => []
  | .cons _ _ _ _ buf _ _ _ _ _ _ _ => buf

/-- Cached length of `bufField`. -/
@[expose] def bufLenField : HullStack → ℕ
  | .empty _ => 0
  | .cons _ _ _ _ _ bl _ _ _ _ _ _ => bl

/-- Current incremental `BgMerge` job at the top frame. -/
@[expose] def bgField : HullStack → BgMerge
  | .empty _ => .done .nil
  | .cons _ _ _ _ _ _ bg _ _ _ _ _ => bg

/-- Current buffer capacity threshold before launching a new background merge. -/
@[expose] def capField : HullStack → ℕ
  | .empty _ => 1
  | .cons _ _ _ _ _ _ _ cap _ _ _ _ => cap

/-- Cached `⌊log₂(count + 1)⌋` value maintained incrementally. -/
@[expose] def logValField : HullStack → ℕ
  | .empty _ => 0
  | .cons _ _ _ _ _ _ _ _ _ lv _ _ => lv

/-- Cached next power of two `2 ^ (logValField + 1)` maintained incrementally. -/
@[expose] def nextPowField : HullStack → ℕ
  | .empty _ => 2
  | .cons _ _ _ _ _ _ _ _ _ _ np _ => np

/-- Real-time $O(1)$ push onto a `HullStack`, returning the updated stack and exact atomic step
count (`101`). -/
@[expose] def push (s : HullStack) (p : ℤ × ℤ) : HullStack × ℕ :=
  let bg1 := BgMerge.stepN 100 s.bgField
  let count' := s.count + 1
  let (logVal', nextPow') :=
    if count' + 1 == s.nextPowField then (s.logValField + 1, s.nextPowField + s.nextPowField)
    else (s.logValField, s.nextPowField)
  let buf' := p :: s.bufField
  let bufLen' := s.bufLenField + 1
  if bufLen' == s.capField then
    let base' := bg1.resultD s.baseField
    let cap' := logVal' + 1
    let bg' := BgMerge.init s.isLeft base' buf'
    (.cons s.isLeft p base' buf' [] 0 bg' cap' count' logVal' nextPow' s, 101)
  else
    (.cons s.isLeft p s.baseField s.pendingField buf' bufLen' bg1 s.capField count' logVal'
      nextPow' s, 101)

/-- Real-time $O(1)$ pop from a `HullStack`, restoring the persistent previous snapshot (`1`
atomic step). -/
@[expose] def pop : HullStack → HullStack × ℕ
  | .empty b => (.empty b, 1)
  | .cons _ _ _ _ _ _ _ _ _ _ _ prev => (prev, 1)

/-- Update the best tangent candidate from query point `q` across a list `xs`. -/
@[expose] def scanTangent (q : ℤ × ℤ) : Option (ℤ × ℤ) → List (ℤ × ℤ) → Option (ℤ × ℤ) × ℕ
  | best, [] => (best, 0)
  | none, p :: rest =>
      let (res, c) := scanTangent q (some p) rest
      (res, c + 1)
  | some b, p :: rest =>
      let best' := if 0 < cross q b p then some p else some b
      let (res, c) := scanTangent q best' rest
      (res, c + 1)

/-- Worst-case $O(\log n)$ upper-hull tangent query from `q` on a `HullStack`, returning a point
in `s.toList` maximizing slope from `q` (when non-empty) and the exact atomic step count. -/
@[expose] def tangent (s : HullStack) (q : ℤ × ℤ) : Option (ℤ × ℤ) × ℕ :=
  let (initBest, cTree) :=
    match s.baseField with
    | .nil => (none, 1)
    | .node p _ _ _ _ _ =>
        (some (HullTree.tangentAux q p s.baseField), HullTree.tangentVisits q s.baseField + 1)
  let (b1, c1) := scanTangent q initBest s.pendingField
  let (b2, c2) := scanTangent q b1 s.bufField
  (b2, cTree + c1 + c2)

/-- Full structural and real-time scheduling invariant for `HullStack`. -/
def Valid (s : HullStack) : Prop :=
  (match s with
   | .empty _ => True
   | .cons isLeft _ _ _ _ _ _ _ _ _ _ prev => prev.Valid ∧ prev.isLeft = isLeft) ∧
  s.toList.Pairwise (ltDir s.isLeft) ∧
  s.count = s.toList.length ∧
  s.nextPowField = 2 ^ (s.logValField + 1) ∧
  2 ^ s.logValField ≤ s.count + 1 ∧
  s.count + 1 < s.nextPowField ∧
  s.bufLenField = s.bufField.length ∧
  s.bufLenField < s.capField ∧
  1 ≤ s.capField ∧
  s.capField ≤ s.logValField + 1 ∧
  s.pendingField.length ≤ s.capField ∧
  ∃ baseElems : List (ℤ × ℤ),
    s.toList = s.bufField ++ s.pendingField ++ baseElems ∧
    s.baseField.Valid ∧
    s.baseField.size ≤ baseElems.length ∧
    (∀ p ∈ s.baseField.toList, p ∈ baseElems) ∧
    (∀ p ∈ baseElems, IsBelowUpperChain p s.baseField.toList) ∧
    ∃ target : HullTree,
      target.Valid ∧
      target.size ≤ s.pendingField.length + baseElems.length ∧
      (∀ p ∈ target.toList, p ∈ s.pendingField ∨ p ∈ baseElems) ∧
      (∀ p ∈ s.pendingField ++ baseElems, IsBelowUpperChain p target.toList) ∧
      BgMerge.stepN (100 * (s.capField - s.bufLenField)) s.bgField = .done target

/-- An empty `HullStack` satisfies `Valid`. -/
theorem valid_empty (b : Bool) : (HullStack.empty b).Valid := by
  have hnilV : HullTree.nil.Valid := ⟨trivial, ⟨.nil, fun _ h => by cases h⟩⟩
  refine ⟨trivial, by simp [toList], rfl, rfl,
    by dsimp [logValField, count]; decide,
    by dsimp [count, nextPowField]; decide,
    rfl,
    by dsimp [bufLenField, capField]; decide,
    by dsimp [capField]; decide,
    by dsimp [capField, logValField]; decide,
    by simp [pendingField, capField],
    [], by simp [toList, bufField, pendingField], hnilV, by simp [baseField],
    (fun _ h => by cases h), (fun _ h => by cases h),
    HullTree.nil, hnilV, by simp [pendingField],
    (fun _ h => by cases h), (fun _ h => by cases h),
    by simp [bgField, BgMerge.stepN_done]⟩

lemma Valid.logVal_eq {s : HullStack} (hs : s.Valid) :
    s.logValField = Nat.log 2 (s.count + 1) := by
  unfold Valid at hs
  have h1 := hs.2.2.2.1
  have h2 := hs.2.2.2.2.1
  have h3 := hs.2.2.2.2.2.1
  rw [h1] at h3
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨h2, h3⟩ |>.symm

lemma Valid.count_eq_length {s : HullStack} (hs : s.Valid) : s.count = s.toList.length := by
  unfold Valid at hs; exact hs.2.2.1

/-- `pop` restores the previous snapshot in `1` atomic step, preserving `Valid` and dropping the
head of `toList`. -/
theorem pop_spec {s : HullStack} (hs : s.Valid) :
    (s.pop).1.Valid ∧ (s.pop).1.isLeft = s.isLeft ∧ (s.pop).1.toList = s.toList.tail ∧
    (s.pop).2 = 1 := by
  cases s with
  | empty b => exact ⟨valid_empty b, rfl, rfl, rfl⟩
  | cons b p base pend buf bl bg cap cnt lv np prev =>
    unfold Valid at hs
    exact ⟨hs.1.1, hs.1.2, rfl, rfl⟩

/-- `top?` matches `toList.head?`. -/
theorem top?_eq_head? (s : HullStack) : s.top? = s.toList.head? := by
  cases s <;> rfl

/-- `push` preserves `Valid`, prepends `p` to `toList`, and costs exactly `101` atomic steps ($O(1)$
worst-case). -/
theorem push_spec {s : HullStack} (hs : s.Valid) (p : ℤ × ℤ)
    (hp : ∀ q ∈ s.toList, ltDir s.isLeft p q) :
    (s.push p).1.Valid ∧ (s.push p).1.isLeft = s.isLeft ∧
    (s.push p).1.toList = p :: s.toList ∧ (s.push p).2 = 101 := by
  have hlog : s.logValField = Nat.log 2 (s.count + 1) := hs.logVal_eq
  have hs_orig : s.Valid := hs
  unfold Valid at hs
  rcases hs with ⟨_, hpw, hcnt, hnp, hpowlo, hpowhi, hbl, hbl_lt, hcap1, hcap_le, hpend_le,
    baseElems, hpart, hbaseV, hbaseSz, hbaseSub, hbaseBel, target, htarV, htarSz, htarSub,
    htarBel, hbgDone⟩
  have hpw' : (p :: s.toList).Pairwise (ltDir s.isLeft) := List.pairwise_cons.mpr ⟨hp, hpw⟩
  set count' := s.count + 1
  set logVal' := if count' + 1 == s.nextPowField then s.logValField + 1 else s.logValField
  set nextPow' := if count' + 1 == s.nextPowField then s.nextPowField + s.nextPowField
    else s.nextPowField
  have hnp' : nextPow' = 2 ^ (logVal' + 1) := by
    by_cases heq : count' + 1 = s.nextPowField
    · simp only [logVal', nextPow', heq, beq_self_eq_true, ↓reduceIte, hnp]
      rw [Nat.pow_succ]; omega
    · simp only [logVal', nextPow', beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      exact hnp
  have hpowlo' : 2 ^ logVal' ≤ count' + 1 := by
    by_cases heq : count' + 1 = s.nextPowField
    · simp only [logVal', heq, beq_self_eq_true, ↓reduceIte, ← hnp]; omega
    · simp only [logVal', beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]; omega
  have hpowhi' : count' + 1 < nextPow' := by
    by_cases heq : count' + 1 = s.nextPowField
    · simp only [nextPow', heq, beq_self_eq_true, ↓reduceIte]
      have hpos : 0 < 2 ^ (s.logValField + 1) := Nat.two_pow_pos _
      rw [hnp] at heq ⊢; omega
    · simp only [nextPow', beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]; omega
  have hlv_mono : s.logValField ≤ logVal' := by
    by_cases heq : count' + 1 = s.nextPowField
    · simp [logVal', heq]
    · simp [logVal', beq_eq_false_iff_ne.mpr heq]
  have hlog' : logVal' = Nat.log 2 (count' + 1) := by
    have h3 := hpowhi'; rw [hnp'] at h3
    exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hpowlo', h3⟩).symm
  unfold push
  have hpair_eq : (if count' + 1 == s.nextPowField then
        (s.logValField + 1, s.nextPowField + s.nextPowField)
      else (s.logValField, s.nextPowField)) = (logVal', nextPow') := by
    by_cases heq : count' + 1 = s.nextPowField <;> simp [logVal', nextPow', heq]
  dsimp only
  rw [hpair_eq]
  by_cases hfrz : s.bufLenField + 1 = s.capField
  · have hbeq : (s.bufLenField + 1 == s.capField) = true := beq_iff_eq.mpr hfrz
    simp only [hbeq, ↓reduceIte]
    have hdiff1 : s.capField - s.bufLenField = 1 := by omega
    rw [hdiff1, Nat.mul_one] at hbgDone
    have hres_eq : (BgMerge.stepN 100 s.bgField).resultD s.baseField = target := by
      rw [hbgDone]; rfl
    rw [hres_eq]
    set cap' := logVal' + 1
    have hblk_len : (p :: s.bufField).length ≤ cap' := by simp; omega
    have htar_h : target.height ≤ 2 * cap' := by
      have h1 := htarV.1.height_le_two_mul_log
      have hsz_le : target.size ≤ count' := by
        have hlen_part : s.toList.length =
            s.bufField.length + s.pendingField.length + baseElems.length := by
          rw [hpart]; simp; omega
        omega
      have hlg : Nat.log 2 (target.size + 1) ≤ Nat.log 2 (count' + 1) :=
        Nat.log_mono_right (by omega)
      omega
    have hblk_pw : (p :: s.bufField).Pairwise (ltDir s.isLeft) := by
      have hsub : (p :: s.toList).take (p :: s.bufField).length = p :: s.bufField := by
        rw [hpart]; simp [List.append_assoc]
      rw [← hsub]
      exact hpw'.take
    have hblk_sep : ∀ a ∈ p :: s.bufField, ∀ b ∈ target.toList, ltDir s.isLeft a b := by
      intro a ha b hb
      have hb' : b ∈ s.pendingField ++ baseElems := by
        simp only [List.mem_append]; exact htarSub b hb
      have hpw_app : ((p :: s.bufField) ++ (s.pendingField ++ baseElems)).Pairwise
          (ltDir s.isLeft) := by
        simpa [hpart, List.append_assoc] using hpw'
      exact (List.pairwise_append.mp hpw_app).2.2 a ha b hb'
    obtain ⟨target', htv', htsz', htsub', htbel_blk, htbel_tar, hbg'⟩ :=
      BgMerge.stepN_init_eq s.isLeft htarV (by omega) hblk_len htar_h hblk_pw hblk_sep
    refine ⟨?_, rfl, rfl, trivial⟩
    refine ⟨⟨hs_orig, rfl⟩, hpw',
      by change s.count + 1 = (p :: s.toList).length; simp [hcnt],
      hnp', hpowlo', hpowhi', rfl,
      by change 0 < cap'; omega,
      by change 1 ≤ cap'; omega,
      by change cap' ≤ logVal' + 1; omega,
      hblk_len,
      s.pendingField ++ baseElems, ?_, htarV,
      by change target.size ≤ (s.pendingField ++ baseElems).length; simp only [List.length_append]
         exact htarSz,
      ?_, htarBel,
      target', htv', ?_, ?_, ?_, ?_⟩
    · change p :: s.toList = [] ++ (p :: s.bufField) ++ (s.pendingField ++ baseElems)
      simp only [List.nil_append, hpart, List.cons_append, List.append_assoc]
    · intro q hq; simp only [List.mem_append]; exact htarSub q hq
    · change target'.size ≤ (p :: s.bufField).length + (s.pendingField ++ baseElems).length
      simp only [List.length_append]; omega
    · intro q hq
      rcases htsub' q hq with h | h
      · exact Or.inl h
      · exact Or.inr (by simp only [List.mem_append]; exact htarSub q h)
    · intro q hq
      change q ∈ (p :: s.bufField) ++ (s.pendingField ++ baseElems) at hq
      simp only [List.mem_append] at hq
      rcases hq with h | h
      · exact htbel_blk q h
      · exact htbel_tar q (htarBel q (by simpa only [List.mem_append] using h))
    · change BgMerge.stepN (100 * (cap' - 0)) (BgMerge.init s.isLeft target (p :: s.bufField)) =
        .done target'
      simpa only [Nat.sub_zero] using hbg'
  · have hbeq : (s.bufLenField + 1 == s.capField) = false := beq_eq_false_iff_ne.mpr hfrz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hstep_rem : BgMerge.stepN (100 * (s.capField - (s.bufLenField + 1)))
        (BgMerge.stepN 100 s.bgField) = .done target := by
      rw [← BgMerge.stepN_add]
      have heq : 100 + 100 * (s.capField - (s.bufLenField + 1)) =
          100 * (s.capField - s.bufLenField) := by omega
      rw [heq]; exact hbgDone
    refine ⟨?_, rfl, rfl, trivial⟩
    refine ⟨⟨hs_orig, rfl⟩, hpw',
      by change s.count + 1 = (p :: s.toList).length; simp [hcnt],
      hnp', hpowlo', hpowhi',
      by change s.bufLenField + 1 = (p :: s.bufField).length; simp [hbl],
      by change s.bufLenField + 1 < s.capField; omega,
      hcap1,
      by change s.capField ≤ logVal' + 1; omega,
      hpend_le,
      baseElems,
      by change p :: s.toList = (p :: s.bufField) ++ s.pendingField ++ baseElems
         simp only [hpart, List.cons_append],
      hbaseV, hbaseSz, hbaseSub, hbaseBel,
      target, htarV, htarSz, htarSub, htarBel,
      by dsimp only [capField, bufLenField, bgField]; exact hstep_rem⟩

/-! ### Tangent Query Correctness & Worst-Case $O(\log n)$ Bound -/

/-- Slope transitivity helper: if `q.1 < a.1`, `q.1 < b.1`, `q.1 < c.1`, `cross q a b ≤ 0` and
`cross q b c ≤ 0`, then `cross q a c ≤ 0`. -/
private lemma cross_slope_trans {q a b c : ℤ × ℤ} (ha : q.1 < a.1) (hb : q.1 < b.1)
    (hc : q.1 < c.1) (hab : cross q a b ≤ 0) (hbc : cross q b c ≤ 0) :
    cross q a c ≤ 0 := by
  simp only [cross_eq_det] at hab hbc ⊢
  have hid : (b.1 - q.1) * ((a.1 - q.1) * (c.2 - q.2) - (a.2 - q.2) * (c.1 - q.1)) =
      (c.1 - q.1) * ((a.1 - q.1) * (b.2 - q.2) - (a.2 - q.2) * (b.1 - q.1)) +
      (a.1 - q.1) * ((b.1 - q.1) * (c.2 - q.2) - (b.2 - q.2) * (c.1 - q.1)) := by
    ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ c.1 - q.1) hab
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a.1 - q.1) hbc
  nlinarith

/-- Finding a straddling edge interval `[C[i].1, C[i+1].1]` containing `r.1` on a list of length
`≥ 2` whose first and last $x$-coordinates bracket `r.1`. -/
private lemma exists_straddling_edge :
    ∀ (C : List (ℤ × ℤ)) (r : ℤ × ℤ) (hlen : 2 ≤ C.length),
      (C[0]'(by omega)).1 ≤ r.1 →
      r.1 ≤ (C[C.length - 1]'(by omega)).1 →
      ∃ i, ∃ hi : i + 1 < C.length, C[i].1 ≤ r.1 ∧ r.1 ≤ C[i + 1].1 := by
  intro C
  induction C with
  | nil => intro _ h; simp at h
  | cons a rest ih =>
    intro r hlen hlo hhi
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      by_cases hrb : r.1 ≤ b.1
      · exact ⟨0, by simp, hlo, hrb⟩
      · cases tail with
        | nil => simp at hhi; omega
        | cons c tail' =>
          obtain ⟨i, hi, h1, h2⟩ := ih r (by simp)
            (by simp only [List.getElem_cons_zero]; omega) (by simpa using hhi)
          exact ⟨i + 1, by simp at hi ⊢; omega, h1, h2⟩

/-- Any point `r` lying on or below an `IsUpperChain` `C` has slope from `q` at most the slope of
a tangent vertex `pStar` with `q.1 < pStar.1` dominating all vertices of `C`. -/
private lemma cross_tangent_below_le {C : List (ℤ × ℤ)} {q pStar r : ℤ × ℤ}
    (hC : IsUpperChain C) (hqp : q.1 < pStar.1)
    (hpStar : ∀ u ∈ C, cross q pStar u ≤ 0)
    (hr : IsBelowUpperChain r C) :
    cross q pStar r ≤ 0 := by
  cases C with
  | nil => cases hr
  | cons a rest =>
    cases rest with
    | nil =>
      have hpa := hpStar a (by simp)
      simp only [cross_eq_det] at hpa ⊢
      have h1 : r.1 = a.1 := hr.1
      have h2 : r.2 ≤ a.2 := hr.2
      rw [h1]
      nlinarith
    | cons b rest' =>
      set L := a :: b :: rest'
      have hLlen : 2 ≤ L.length := by simp [L]
      have hlo : (L[0]'(by omega)).1 ≤ r.1 := hr.1
      have hhi : r.1 ≤ (L[L.length - 1]'(by omega)).1 := by
        have h := hr.2.1; rw [List.getLast_eq_getElem] at h; exact h
      obtain ⟨i, hi, hiu, hiv⟩ := exists_straddling_edge L r hLlen hlo hhi
      set u := L[i]
      set v := L[i + 1]
      have huv : u.1 < v.1 :=
        List.pairwise_iff_getElem.mp hC.1 i (i + 1) (by omega) hi (by omega)
      have hcr : cross u v r ≤ 0 := isBelowUpperChain_edge hr hi
      have hpu : cross q pStar u ≤ 0 := hpStar u (List.getElem_mem (by omega))
      have hpv : cross q pStar v ≤ 0 := hpStar v (List.getElem_mem hi)
      simp only [cross_eq_det] at hcr hpu hpv ⊢
      have hid : (v.1 - u.1) * ((pStar.1 - q.1) * (r.2 - q.2) - (pStar.2 - q.2) * (r.1 - q.1)) =
          (v.1 - r.1) * ((pStar.1 - q.1) * (u.2 - q.2) - (pStar.2 - q.2) * (u.1 - q.1)) +
          (r.1 - u.1) * ((pStar.1 - q.1) * (v.2 - q.2) - (pStar.2 - q.2) * (v.1 - q.1)) +
          (pStar.1 - q.1) * ((v.1 - u.1) * (r.2 - u.2) - (v.2 - u.2) * (r.1 - u.1)) := by
        ring
      have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ v.1 - r.1) hpu
      have h2 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ r.1 - u.1) hpv
      have h3 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ pStar.1 - q.1) hcr
      nlinarith

private lemma scanTangent_spec (q : ℤ × ℤ) :
    ∀ (xs : List (ℤ × ℤ)) (init : Option (ℤ × ℤ)),
      (∀ p ∈ xs, q.1 < p.1) →
      (∀ b, init = some b → q.1 < b.1) →
      (scanTangent q init xs).2 = xs.length ∧
      (∀ b, (scanTangent q init xs).1 = some b →
        (init = some b ∨ b ∈ xs) ∧
        (∀ p ∈ xs, cross q b p ≤ 0) ∧
        (∀ b0, init = some b0 → cross q b b0 ≤ 0)) ∧
      ((scanTangent q init xs).1 = none → init = none ∧ xs = []) := by
  intro xs
  induction xs with
  | nil =>
    intro init _ _
    refine ⟨rfl, ?_, fun h => ⟨h, rfl⟩⟩
    intro b hb
    simp only [scanTangent] at hb
    refine ⟨Or.inl hb, (fun _ h => by cases h), fun b0 hb0 => ?_⟩
    rw [hb0] at hb; cases hb; simp only [cross_eq_det]; ring_nf; omega
  | cons p rest ih =>
    intro init hqx hqi
    have hqp : q.1 < p.1 := hqx p (by simp)
    have hqrest : ∀ r ∈ rest, q.1 < r.1 := fun r hr => hqx r (List.mem_cons_of_mem _ hr)
    cases init with
    | none =>
      obtain ⟨hc, hsome, hnone⟩ := ih (some p) hqrest (fun b hb => by cases hb; exact hqp)
      simp only [scanTangent]
      refine ⟨by simp only [List.length_cons]; omega, ?_, fun h => by
        have := (hnone h).1; cases this⟩
      intro b hb
      obtain ⟨hmem, hrest, hp_le⟩ := hsome b hb
      refine ⟨?_, ?_, fun _ h => by cases h⟩
      · rcases hmem with h | h
        · cases h; exact Or.inr (by simp)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
        · exact hp_le r rfl
        · exact hrest r hr'
    | some b0 =>
      have hqb0 : q.1 < b0.1 := hqi b0 rfl
      set best' := if 0 < cross q b0 p then p else b0
      have hqbest' : q.1 < best'.1 := by
        by_cases h : 0 < cross q b0 p <;> simp [best', h, hqp, hqb0]
      have hbest'_p : cross q best' p ≤ 0 := by
        by_cases h : 0 < cross q b0 p
        · simp only [best', h, ↓reduceIte]; simp only [cross_eq_det]; ring_nf; omega
        · simp only [best', h, ↓reduceIte]; omega
      have hbest'_b0 : cross q best' b0 ≤ 0 := by
        by_cases h : 0 < cross q b0 p
        · simp only [best', h, ↓reduceIte]
          simp only [cross_eq_det] at h ⊢; linarith
        · simp only [best', h, ↓reduceIte]; simp only [cross_eq_det]; ring_nf; omega
      obtain ⟨hc, hsome, hnone⟩ := ih (some best') hqrest (fun b hb => by cases hb; exact hqbest')
      have hite : (if 0 < cross q b0 p then some p else some b0) = some best' := by
        by_cases h : 0 < cross q b0 p <;> simp [best', h]
      simp only [scanTangent, hite]
      refine ⟨by simp only [List.length_cons]; omega, ?_, fun h => by
        have := (hnone h).1; cases this⟩
      intro b hb
      obtain ⟨hmem, hrest, hble⟩ := hsome b hb
      have hqb : q.1 < b.1 := by
        rcases hmem with h | h
        · cases h; exact hqbest'
        · exact hqrest b h
      have hbbest' : cross q b best' ≤ 0 := hble best' rfl
      refine ⟨?_, ?_, fun b0' hb0' => ?_⟩
      · rcases hmem with h | h
        · cases h
          by_cases hlt : 0 < cross q b0 p
          · exact Or.inr (by simp [best', hlt])
          · exact Or.inl (by simp [best', hlt])
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · intro r hr; rcases List.mem_cons.mp hr with rfl | hr'
        · exact cross_slope_trans hqb hqbest' hqp hbbest' hbest'_p
        · exact hrest r hr'
      · cases hb0'
        exact cross_slope_trans hqb hqbest' hqb0 hbbest' hbest'_b0

/-- Local tangent optimality on an `IsUpperChain` implies global tangent optimality over all chain
vertices. -/
private lemma local_opt_global_tangent {C : List (ℤ × ℤ)} {q : ℤ × ℤ} {k : ℕ}
    (hC : IsUpperChain C) (hq : ∀ u ∈ C, q.1 < u.1) (hk : k < C.length)
    (hL : ∀ (h0 : 0 < k), 0 ≤ cross q C[k - 1] C[k])
    (hR : ∀ (h1 : k + 1 < C.length), cross q C[k] C[k + 1] ≤ 0) :
    ∀ u ∈ C, cross q C[k] u ≤ 0 := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  have hCx : ∀ {a b : ℕ} (hab : a < b) (hb : b < C.length), C[a].1 < C[b].1 :=
    fun hab hb => List.pairwise_iff_getElem.mp hC.1 _ _ (lt_trans hab hb) hb hab
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have h0 : 0 < k := by omega
    have hqbc : 0 ≤ cross q C[k - 1] C[k] := hL h0
    have hqa : q.1 < C[j].1 := hq _ (List.getElem_mem hj)
    have hqc : q.1 < C[k].1 := hq _ (List.getElem_mem hk)
    have hbc : C[k - 1].1 < C[k].1 := hCx (by omega) hk
    have hac : C[j].1 < C[k].1 := hCx hlt hk
    have hbca : cross C[k - 1] C[k] C[j] ≤ 0 := by
      by_cases hjk : j = k - 1
      · subst hjk; simp only [cross_eq_det]; ring_nf; omega
      · have hcr := hC.cross_lt (by omega : j < k - 1) (by omega : k - 1 < k) hk
        rw [cross_cycle] at hcr
        exact le_of_lt hcr
    simp only [cross_eq_det] at hqbc hbca ⊢
    have hid : (C[k].1 - C[k - 1].1) *
          ((C[k].1 - q.1) * (C[j].2 - q.2) - (C[k].2 - q.2) * (C[j].1 - q.1)) =
        (C[k].1 - q.1) *
          ((C[k].1 - C[k - 1].1) * (C[j].2 - C[k - 1].2) -
            (C[k].2 - C[k - 1].2) * (C[j].1 - C[k - 1].1)) -
        (C[k].1 - C[j].1) *
          ((C[k - 1].1 - q.1) * (C[k].2 - q.2) - (C[k - 1].2 - q.2) * (C[k].1 - q.1)) := by ring
    have h1 := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ C[k].1 - q.1) hbca
    have h2 := mul_nonneg (by omega : 0 ≤ C[k].1 - C[j].1) hqbc
    nlinarith
  · simp only [cross_eq_det]; ring_nf; omega
  · have h1 : k + 1 < C.length := by omega
    have hqab : cross q C[k] C[k + 1] ≤ 0 := hR h1
    have hqa : q.1 < C[k].1 := hq _ (List.getElem_mem hk)
    have hab : C[k].1 < C[k + 1].1 := hCx (by omega) h1
    have hac : C[k].1 < C[j].1 := hCx hgt hj
    have habc : cross C[k] C[k + 1] C[j] ≤ 0 := by
      by_cases hjk : j = k + 1
      · subst hjk; simp only [cross_eq_det]; ring_nf; omega
      · exact le_of_lt (hC.cross_lt (by omega : k < k + 1) (by omega : k + 1 < j) hj)
    simp only [cross_eq_det] at hqab habc ⊢
    have hid : (C[k + 1].1 - C[k].1) *
          ((C[k].1 - q.1) * (C[j].2 - q.2) - (C[k].2 - q.2) * (C[j].1 - q.1)) =
        (C[k].1 - q.1) *
          ((C[k + 1].1 - C[k].1) * (C[j].2 - C[k].2) -
            (C[k + 1].2 - C[k].2) * (C[j].1 - C[k].1)) +
        (C[j].1 - C[k].1) *
          ((C[k].1 - q.1) * (C[k + 1].2 - q.2) - (C[k].2 - q.2) * (C[k + 1].1 - q.1)) := by ring
    have h1' := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ C[k].1 - q.1) habc
    have h2' := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ C[j].1 - C[k].1) hqab
    nlinarith

/-- **Worst-case $O(\log n)$ Exact Tangent Query on `HullStack`**: for any `Valid` `HullStack` `s`
and query point `q` strictly to the left of every point in `s.toList`, `s.tangent q` returns:
1. `none` iff `s.toList = []`;
2. `some pStar` with `pStar ∈ s.toList` maximizing slope from `q` over all `r ∈ s.toList`
   (`cross q pStar r ≤ 0`);
3. in at most `4 * Nat.log 2 (s.count + 1) + 4` atomic steps. -/
theorem tangent_spec {s : HullStack} (hs : s.Valid) (q : ℤ × ℤ)
    (hq : ∀ r ∈ s.toList, q.1 < r.1) :
    (s.tangent q).2 ≤ 4 * Nat.log 2 (s.count + 1) + 4 ∧
    ((s.tangent q).1 = none → s.toList = []) ∧
    (∀ pStar, (s.tangent q).1 = some pStar →
      pStar ∈ s.toList ∧ ∀ r ∈ s.toList, cross q pStar r ≤ 0) := by
  have hlog : s.logValField = Nat.log 2 (s.count + 1) := hs.logVal_eq
  unfold Valid at hs
  rcases hs with ⟨_, _, hcnt, _, _, _, hbl, hbl_lt, hcap1, hcap_le, hpend_le,
    baseElems, hpart, hbaseV, hbaseSz, hbaseSub, hbaseBel, _⟩
  have hmem_buf : ∀ p ∈ s.bufField, p ∈ s.toList := fun p hp => by
    rw [hpart]; simp [hp]
  have hmem_pend : ∀ p ∈ s.pendingField, p ∈ s.toList := fun p hp => by
    rw [hpart]; simp [hp]
  have hmem_baseE : ∀ p ∈ baseElems, p ∈ s.toList := fun p hp => by
    rw [hpart]; simp [hp]
  have hmem_base : ∀ p ∈ s.baseField.toList, p ∈ s.toList := fun p hp =>
    hmem_baseE p (hbaseSub p hp)
  have hq_buf : ∀ p ∈ s.bufField, q.1 < p.1 := fun p hp => hq p (hmem_buf p hp)
  have hq_pend : ∀ p ∈ s.pendingField, q.1 < p.1 := fun p hp => hq p (hmem_pend p hp)
  have hq_base : ∀ p ∈ s.baseField.toList, q.1 < p.1 := fun p hp => hq p (hmem_base p hp)
  -- Characterize `(initBest, cTree)`.
  set initPair : Option (ℤ × ℤ) × ℕ :=
    match s.baseField with
    | .nil => (none, 1)
    | .node p _ _ _ _ _ =>
        (some (HullTree.tangentAux q p s.baseField), HullTree.tangentVisits q s.baseField + 1)
  have hinit_cost : initPair.2 ≤ s.baseField.height + 1 := by
    cases hbf : s.baseField with
    | nil => simp [initPair, hbf, HullTree.height_nil]
    | node p h l r lm rm =>
      simp only [initPair, hbf]
      have hsV : (HullTree.node p h l r lm rm).ShapeValid := by rw [← hbf]; exact hbaseV.1
      have hv := HullTree.tangentVisits_le_height q hsV
      omega
  have hinit_none : initPair.1 = none → baseElems = [] := by
    intro hn
    cases hbf : s.baseField with
    | nil =>
      cases hbe : baseElems with
      | nil => rfl
      | cons x xs =>
        have hb := hbaseBel x (by simp [hbe])
        rw [hbf] at hb; simp [HullTree.toList_nil, isBelowUpperChain_nil_iff] at hb
    | node p h l r lm rm => simp [initPair, hbf] at hn
  have hinit_some : ∀ b0, initPair.1 = some b0 →
      b0 ∈ s.toList ∧ ∀ r ∈ baseElems, cross q b0 r ≤ 0 := by
    intro b0 hb0
    cases hbf : s.baseField with
    | nil => simp [initPair, hbf] at hb0
    | node p h l r lm rm =>
      simp only [initPair, hbf, Option.some.injEq] at hb0
      subst hb0
      have hne : s.baseField.toList ≠ [] := by simp [hbf, HullTree.toList_node]
      obtain ⟨k, hk, hkeq, hLopt, hRopt⟩ := HullTree.tangentAux_spec q p hbaseV hne hq_base
      have hb0_eq : HullTree.tangentAux q p (HullTree.node p h l r lm rm) =
          s.baseField.toList[k] := by simpa [hbf] using hkeq
      have hb0_mem :
          HullTree.tangentAux q p (HullTree.node p h l r lm rm) ∈ s.baseField.toList := by
        rw [hb0_eq]; exact List.getElem_mem hk
      refine ⟨hmem_base _ hb0_mem, fun pt hpt => ?_⟩
      have hglob : ∀ u ∈ s.baseField.toList,
          cross q (HullTree.tangentAux q p (HullTree.node p h l r lm rm)) u ≤ 0 := by
        rw [hb0_eq]
        exact local_opt_global_tangent hbaseV.2 hq_base hk hLopt hRopt
      exact cross_tangent_below_le hbaseV.2 (hq_base _ hb0_mem) hglob (hbaseBel pt hpt)
  -- Compose with `scanTangent` on `pendingField` and `bufField`.
  obtain ⟨hc1, hsome1, hnone1⟩ := scanTangent_spec q s.pendingField initPair.1 hq_pend
    (fun b0 hb0 => hq b0 (hinit_some b0 hb0).1)
  obtain ⟨hc2, hsome2, hnone2⟩ := scanTangent_spec q s.bufField
    (scanTangent q initPair.1 s.pendingField).1 hq_buf (fun b1 hb1 => by
      rcases (hsome1 b1 hb1).1 with h | h
      · exact hq b1 (hinit_some b1 h).1
      · exact hq_pend b1 h)
  -- Height bound on `baseField`.
  have hbase_h : s.baseField.height ≤ 2 * Nat.log 2 (s.count + 1) := by
    have h1 := hbaseV.1.height_le_two_mul_log
    have hsz : s.baseField.size ≤ s.count := by
      have hlen_part : s.toList.length =
          s.bufField.length + s.pendingField.length + baseElems.length := by
        rw [hpart]; simp; omega
      omega
    have hlg : Nat.log 2 (s.baseField.size + 1) ≤ Nat.log 2 (s.count + 1) :=
      Nat.log_mono_right (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Step bound: `cTree + c1 + c2 ≤ 4 * Nat.log 2 (s.count + 1) + 4`!
    unfold tangent; dsimp only
    change initPair.2 + (scanTangent q initPair.1 s.pendingField).2 +
      (scanTangent q (scanTangent q initPair.1 s.pendingField).1 s.bufField).2 ≤ _
    rw [hc1, hc2]; omega
  · -- Empty case!
    intro hn
    unfold tangent at hn; dsimp only at hn
    change (scanTangent q (scanTangent q initPair.1 s.pendingField).1 s.bufField).1 = none at hn
    obtain ⟨hn1, hbuf_nil⟩ := hnone2 hn
    obtain ⟨hn0, hpend_nil⟩ := hnone1 hn1
    have hbe_nil := hinit_none hn0
    rw [hpart, hbuf_nil, hpend_nil, hbe_nil]; rfl
  · -- Non-empty case!
    intro pStar hpStar
    unfold tangent at hpStar; dsimp only at hpStar
    change (scanTangent q (scanTangent q initPair.1 s.pendingField).1 s.bufField).1 =
      some pStar at hpStar
    obtain ⟨hmem2, hbuf_le, hb1_le⟩ := hsome2 pStar hpStar
    have hpStar_mem : pStar ∈ s.toList := by
      rcases hmem2 with h | h
      · rcases (hsome1 pStar h).1 with h0 | h0
        · exact (hinit_some pStar h0).1
        · exact hmem_pend pStar h0
      · exact hmem_buf pStar h
    have hqpStar : q.1 < pStar.1 := hq pStar hpStar_mem
    refine ⟨hpStar_mem, fun r hr => ?_⟩
    rw [hpart] at hr
    simp only [List.mem_append] at hr
    rcases hr with (hr_buf | hr_pend) | hr_base
    · exact hbuf_le r hr_buf
    · cases hb1 : (scanTangent q initPair.1 s.pendingField).1 with
      | none =>
        have := (hnone1 hb1).2; rw [this] at hr_pend; cases hr_pend
      | some b1 =>
        have hqb1 : q.1 < b1.1 := by
          rcases (hsome1 b1 hb1).1 with h0 | h0
          · exact hq b1 (hinit_some b1 h0).1
          · exact hq_pend b1 h0
        exact cross_slope_trans hqpStar hqb1 (hq_pend r hr_pend)
          (hb1_le b1 hb1) ((hsome1 b1 hb1).2.1 r hr_pend)
    · cases h0 : initPair.1 with
      | none =>
        have := hinit_none h0; rw [this] at hr_base; cases hr_base
      | some b0 =>
        cases hb1 : (scanTangent q initPair.1 s.pendingField).1 with
        | none =>
          have := (hnone1 hb1).1; rw [h0] at this; cases this
        | some b1 =>
          have hqb0 : q.1 < b0.1 := hq b0 (hinit_some b0 h0).1
          have hqb1 : q.1 < b1.1 := by
            rcases (hsome1 b1 hb1).1 with h0' | h0'
            · exact hq b1 (hinit_some b1 h0').1
            · exact hq_pend b1 h0'
          have h1 : cross q pStar b0 ≤ 0 :=
            cross_slope_trans hqpStar hqb1 hqb0 (hb1_le b1 hb1) ((hsome1 b1 hb1).2.2 b0 h0)
          exact cross_slope_trans hqpStar hqb0 (hq r (hmem_baseE r hr_base))
            h1 ((hinit_some b0 h0).2 r hr_base)

end HullStack

end Papers.arxiv_2510_16454

end
