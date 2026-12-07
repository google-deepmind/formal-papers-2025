module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Augmented Self-Balancing AVL Tree for Interval Markets (Section 4.3 Core)

This module formalizes the core augmented self-balancing AVL tree with lazy range addition
(`alg:bst_complete_full`, `alg:support_bst_complete_full`, `main.tex:779-925`) of Papireddygari,
Wang, Waggoner, and Pennock, *"Efficiency of Constant Log Utility Market Makers"*
(`arXiv:2510.12952`):

* `(maxVal, maxCount)` associative monoid summaries (`combineMax`, `optCombineMax`, `segsMax`).
* `IntervalTree` with lazy range addition (`addLazy`), `O(1)` augmented metadata maintenance
  (`mkNode`, `queryMax`), AVL rotations (`rotateRight`, `rotateLeft`, `balance`), and split/join
  primitives (`join`, `insertMin`, `ensureEndpoint`, `split`, `extractMax`, `merge`).
* Full structural, segment-list, node-count, height, and node-visit complexity specifications for
  every primitive.
-/

public section

namespace Papers.arxiv_2510_12952

section AugmentedAVLTree

/-- Combine two `(maxVal, maxCount)` summaries (`main.tex:898-915`). -/
def combineMax (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 > b.1 then a
  else if b.1 > a.1 then b
  else (a.1, a.2 + b.2)

theorem combineMax_eq (a b : ℤ × ℕ) :
    combineMax a b = if a.1 > b.1 then a else if b.1 > a.1 then b else (a.1, a.2 + b.2) := by
  unfold combineMax; rfl

/-- Lift `combineMax` to `Option (ℤ × ℕ)` with `none` as identity element. -/
def optCombineMax : Option (ℤ × ℕ) → Option (ℤ × ℕ) → Option (ℤ × ℕ)
  | none, y => y
  | x, none => x
  | some a, some b => some (combineMax a b)

@[simp] theorem optCombineMax_some_some (a b : ℤ × ℕ) :
    optCombineMax (some a) (some b) = some (combineMax a b) := by
  unfold optCombineMax; rfl

theorem combineMax_assoc (a b c : ℤ × ℕ) :
    combineMax (combineMax a b) c = combineMax a (combineMax b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  unfold combineMax
  split_ifs <;> simp_all <;> omega

theorem optCombineMax_assoc (a b c : Option (ℤ × ℕ)) :
    optCombineMax (optCombineMax a b) c = optCombineMax a (optCombineMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [optCombineMax, combineMax_assoc]

theorem optCombineMax_none_left (a : Option (ℤ × ℕ)) : optCombineMax none a = a := by
  unfold optCombineMax; rfl

theorem optCombineMax_none_right (a : Option (ℤ × ℕ)) : optCombineMax a none = a := by
  cases a <;> unfold optCombineMax <;> rfl

/-- Aggregate `(maxVal, maxCount)` over a list of elementary intervals `(key, endKey, val)`. -/
def segsMax : List (ℕ × ℕ × ℤ) → Option (ℤ × ℕ)
  | [] => none
  | (k, e, v) :: rest => optCombineMax (some (v, e - k)) (segsMax rest)

@[simp] theorem segsMax_nil (s : List (ℕ × ℕ × ℤ)) :
    segsMax s = Option.none ↔ s = List.nil := by
  cases s with
  | nil => simp [segsMax]
  | cons seg rest =>
    rcases seg with ⟨k, e, v⟩
    cases h : segsMax rest <;> simp [segsMax, optCombineMax, h]

theorem segsMax_singleton (k e : ℕ) (v : ℤ) :
    segsMax [(k, e, v)] = some (v, e - k) := by
  simp [segsMax, optCombineMax_none_right]

@[simp] theorem segsMax_cons (k e : ℕ) (v : ℤ) (rest : List (ℕ × ℕ × ℤ)) :
    segsMax ((k, e, v) :: rest) = optCombineMax (some (v, e - k)) (segsMax rest) :=
  segsMax.eq_2 k e v rest

theorem segsMax_append (s₁ s₂ : List (ℕ × ℕ × ℤ)) :
    segsMax (s₁ ++ s₂) = optCombineMax (segsMax s₁) (segsMax s₂) := by
  induction s₁ with
  | nil => simp [segsMax, optCombineMax_none_left]
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    simp only [List.cons_append, segsMax, ih, optCombineMax_assoc]

theorem segsMax_shift (s : List (ℕ × ℕ × ℤ)) (d : ℤ) :
    segsMax (s.map fun seg ↦ (seg.1, seg.2.1, seg.2.2 + d)) =
      (segsMax s).map fun p ↦ (p.1 + d, p.2) := by
  induction s with
  | nil => simp [segsMax]
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    simp only [List.map_cons, segsMax, ih]
    cases h : segsMax rest with
    | none => simp [optCombineMax]
    | some p =>
      rcases p with ⟨pv, pc⟩
      simp only [Option.map_some, optCombineMax, combineMax]
      split_ifs <;> simp_all

/-- Augmented self-balancing AVL tree with lazy range addition maintaining `(q_max, s_{qmax})`
over elementary intervals `[key, endKey)` (`alg:bst_complete_full`, `alg:support_bst_complete_full`,
`main.tex:784-925`). -/
inductive IntervalTree : Type where
  /-- Empty tree. -/
  | nil
  /-- Node covering elementary interval `[key, endKey)` with share count `val`, pending subtree
  lazy increment `lazyAdd`, augmented `(maxVal, maxCount)` (before `lazyAdd`), cached AVL
  `height`, and left/right subtrees. -/
  | node (key endKey : ℕ) (val lazyAdd maxVal : ℤ) (maxCount height : ℕ)
      (left right : IntervalTree)

namespace IntervalTree

/-- Cached AVL height of a tree (`0` for `nil`). -/
def height : IntervalTree → ℕ
  | .nil => 0
  | .node _ _ _ _ _ _ h _ _ => h

@[simp] theorem height_nil : IntervalTree.nil.height = 0 := by unfold height; rfl

@[simp] theorem height_node (k e : ℕ) (v la mv : ℤ) (mc h : ℕ) (l r : IntervalTree) :
    (IntervalTree.node k e v la mv mc h l r).height = h := by unfold height; rfl

/-- Number of nodes in a tree. -/
def numNodes : IntervalTree → ℕ
  | .nil => 0
  | .node _ _ _ _ _ _ _ l r => 1 + l.numNodes + r.numNodes

@[simp] theorem numNodes_nil : IntervalTree.nil.numNodes = 0 := by
  exact numNodes.eq_1

@[simp] theorem numNodes_node (k e : ℕ) (v la mv : ℤ) (mc h : ℕ) (l r : IntervalTree) :
    (IntervalTree.node k e v la mv mc h l r).numNodes = 1 + l.numNodes + r.numNodes := by
  exact numNodes.eq_2 k e v la mv mc h l r

/-- Effective subtree `(maxVal, maxCount)` incorporating the root's pending `lazyAdd` (`O(1)`). -/
def queryMax : IntervalTree → Option (ℤ × ℕ)
  | .nil => none
  | .node _ _ _ la mv mc _ _ _ => some (mv + la, mc)

/-- Apply a pending additive increment `delta` to all nodes in the subtree in `O(1)` time
(`main.tex:847`). -/
def addLazy (delta : ℤ) : IntervalTree → IntervalTree
  | .nil => .nil
  | .node k e v la mv mc h l r => .node k e v (la + delta) mv mc h l r

@[simp] theorem height_addLazy (d : ℤ) (t : IntervalTree) : (addLazy d t).height = t.height := by
  cases t <;> simp [addLazy]

@[simp] theorem numNodes_addLazy (d : ℤ) (t : IntervalTree) :
    (addLazy d t).numNodes = t.numNodes := by
  cases t <;> simp [addLazy]

/-- Construct a node with `lazyAdd = 0`, recalculating `height`, `maxVal`, and `maxCount` from
itself and its immediate children in `O(1)` time (`UpdateAugmentedData`, `main.tex:894-916`). -/
def mkNode (k e : ℕ) (v : ℤ) (l r : IntervalTree) : IntervalTree :=
  let agg := optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax
  match agg with
  | some (mv, mc) => .node k e v 0 mv mc (1 + max l.height r.height) l r
  | none => .node k e v 0 v (e - k) (1 + max l.height r.height) l r

theorem queryMax_mkNode (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (mkNode k e v l r).queryMax =
      optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax := by
  unfold mkNode
  cases h : optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax with
  | none =>
    cases hl : l.queryMax <;> cases hr : r.queryMax <;> simp [optCombineMax, hl, hr] at h
  | some p =>
    rcases p with ⟨mv, mc⟩
    simp [queryMax]

@[simp] theorem height_mkNode (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (mkNode k e v l r).height = 1 + max l.height r.height := by
  unfold mkNode
  cases optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax <;> simp

@[simp] theorem numNodes_mkNode (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (mkNode k e v l r).numNodes = 1 + l.numNodes + r.numNodes := by
  unfold mkNode
  cases optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax <;> simp

/-- In-order list of elementary intervals `(key, endKey, effectiveVal)` represented by `t` under
inherited lazy offset `acc`. -/
def toSegments : IntervalTree → ℤ → List (ℕ × ℕ × ℤ)
  | .nil, _ => []
  | .node k e v la _ _ _ l r, acc =>
    l.toSegments (acc + la) ++ [(k, e, v + acc + la)] ++ r.toSegments (acc + la)

@[simp] theorem toSegments_nil (acc : ℤ) : IntervalTree.nil.toSegments acc = [] :=
  toSegments.eq_1 acc

@[simp] theorem toSegments_node (k e : ℕ) (v la mv : ℤ) (mc h : ℕ) (l r : IntervalTree)
    (acc : ℤ) :
    (IntervalTree.node k e v la mv mc h l r).toSegments acc =
      l.toSegments (acc + la) ++ [(k, e, v + acc + la)] ++ r.toSegments (acc + la) := by
  conv_lhs => unfold toSegments

theorem toSegments_shift (t : IntervalTree) (acc d : ℤ) :
    t.toSegments (acc + d) =
      (t.toSegments acc).map fun seg ↦ (seg.1, seg.2.1, seg.2.2 + d) := by
  induction t generalizing acc with
  | nil => simp [toSegments]
  | node k e v la mv mc h l r ihl ihr =>
    simp only [toSegments, List.map_append, List.map_cons, List.map_nil]
    have h1 : acc + d + la = acc + la + d := by ring
    have h2 : v + (acc + d) + la = v + acc + la + d := by ring
    rw [h1, h2, ihl, ihr]

theorem toSegments_addLazy (d : ℤ) (t : IntervalTree) (acc : ℤ) :
    (addLazy d t).toSegments acc = t.toSegments (acc + d) := by
  cases t with
  | nil => simp [addLazy, toSegments]
  | node k e v la mv mc h l r =>
    simp only [addLazy, toSegments]
    have h1 : acc + (la + d) = acc + d + la := by ring
    have h2 : v + acc + (la + d) = v + (acc + d) + la := by ring
    rw [h1, h2]

theorem toSegments_mkNode (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (mkNode k e v l r).toSegments 0 = l.toSegments 0 ++ [(k, e, v)] ++ r.toSegments 0 := by
  unfold mkNode
  cases optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax <;>
    simp [toSegments]

/-- Core structural invariant of `IntervalTree`: height consistency, AVL balance, and exact
augmented `(maxVal, maxCount)` metadata at every subtree. -/
def AVLValid : IntervalTree → Prop
  | .nil => True
  | .node k e v la mv mc h l r =>
    l.AVLValid ∧ r.AVLValid ∧
    h = 1 + max l.height r.height ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
    some (mv + la, mc) = segsMax (toSegments (.node k e v la mv mc h l r) 0)

@[simp] theorem avlValid_nil : IntervalTree.nil.AVLValid := by unfold AVLValid; trivial

theorem avlValid_node {k e : ℕ} {v la mv : ℤ} {mc h : ℕ} {l r : IntervalTree} :
    (IntervalTree.node k e v la mv mc h l r).AVLValid ↔
      l.AVLValid ∧ r.AVLValid ∧ h = 1 + max l.height r.height ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
      some (mv + la, mc) = segsMax (toSegments (.node k e v la mv mc h l r) 0) :=
  ⟨fun h' ↦ h', fun h' ↦ h'⟩

theorem avlValid_addLazy {d : ℤ} {t : IntervalTree} (ht : t.AVLValid) :
    (addLazy d t).AVLValid := by
  cases t with
  | nil => simp [addLazy]
  | node k e v la mv mc h l r =>
    rcases ht with ⟨hl, hr, hh, hlr, hrl, haug⟩
    refine ⟨hl, hr, hh, hlr, hrl, ?_⟩
    have hseg : toSegments (.node k e v (la + d) mv mc h l r) 0 =
        (toSegments (.node k e v la mv mc h l r) 0).map
          fun seg ↦ (seg.1, seg.2.1, seg.2.2 + d) := by
      simpa [addLazy, zero_add] using
        (toSegments_addLazy d (.node k e v la mv mc h l r) 0).trans
          (toSegments_shift (.node k e v la mv mc h l r) 0 d)
    rw [hseg, segsMax_shift, ← haug]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    ring

theorem avlValid_queryMax_eq_segsMax {t : IntervalTree} (ht : t.AVLValid) :
    t.queryMax = segsMax (t.toSegments 0) := by
  cases t with
  | nil => simp [queryMax, toSegments, segsMax]
  | node k e v la mv mc h l r => exact ht.2.2.2.2.2

theorem avlValid_mkNode {k e : ℕ} {v : ℤ} {l r : IntervalTree}
    (hl : l.AVLValid) (hr : r.AVLValid)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1) :
    (mkNode k e v l r).AVLValid := by
  have hq := queryMax_mkNode k e v l r
  have hseg : segsMax ((mkNode k e v l r).toSegments 0) =
      optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax := by
    rw [toSegments_mkNode, segsMax_append, segsMax_append,
      avlValid_queryMax_eq_segsMax hl, avlValid_queryMax_eq_segsMax hr]
    simp [segsMax, optCombineMax_none_right]
  unfold mkNode at hq hseg ⊢
  cases hagg : optCombineMax (optCombineMax l.queryMax (some (v, e - k))) r.queryMax with
  | none =>
    cases hlq : l.queryMax <;> cases hrq : r.queryMax <;> simp [optCombineMax, hlq, hrq] at hagg
  | some p =>
    rcases p with ⟨mv, mc⟩
    simp only [hagg] at hseg ⊢
    exact ⟨hl, hr, rfl, hlr, hrl, by simpa [add_zero] using hseg.symm⟩

/-- Right AVL rotation pushing down the left child's lazy tag. -/
def rotateRight (k e : ℕ) (v : ℤ) (l r : IntervalTree) : IntervalTree :=
  match l with
  | .nil => mkNode k e v .nil r
  | .node lk le lv la _ _ _ ll lr =>
    mkNode lk le (lv + la) (addLazy la ll) (mkNode k e v (addLazy la lr) r)

/-- Left AVL rotation pushing down the right child's lazy tag. -/
def rotateLeft (k e : ℕ) (v : ℤ) (l r : IntervalTree) : IntervalTree :=
  match r with
  | .nil => mkNode k e v l .nil
  | .node rk re rv ra _ _ _ rl rr =>
    mkNode rk re (rv + ra) (mkNode k e v l (addLazy ra rl)) (addLazy ra rr)

/-- AVL rebalance (`main.tex:921`) when `|l.height - r.height| ≤ 2`. -/
def balance (k e : ℕ) (v : ℤ) (l r : IntervalTree) : IntervalTree :=
  if l.height > r.height + 1 then
    match l with
    | .nil => mkNode k e v .nil r
    | .node lk le lv la _ _ _ ll lr =>
      let ll' := addLazy la ll
      let lr' := addLazy la lr
      if lr'.height > ll'.height then
        rotateRight k e v (rotateLeft lk le (lv + la) ll' lr') r
      else
        mkNode lk le (lv + la) ll' (mkNode k e v lr' r)
  else if r.height > l.height + 1 then
    match r with
    | .nil => mkNode k e v l .nil
    | .node rk re rv ra _ _ _ rl rr =>
      let rl' := addLazy ra rl
      let rr' := addLazy ra rr
      if rl'.height > rr'.height then
        rotateLeft k e v l (rotateRight rk re (rv + ra) rl' rr')
      else
        mkNode rk re (rv + ra) (mkNode k e v l rl') rr'
  else
    mkNode k e v l r

theorem toSegments_rotateRight (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (rotateRight k e v l r).toSegments 0 = l.toSegments 0 ++ [(k, e, v)] ++ r.toSegments 0 := by
  cases l with
  | nil => simp [rotateRight, toSegments_mkNode, toSegments]
  | node lk le lv la mv mc h ll lr =>
    simp [rotateRight, toSegments_mkNode, toSegments, toSegments_addLazy, List.append_assoc]

theorem toSegments_rotateLeft (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (rotateLeft k e v l r).toSegments 0 = l.toSegments 0 ++ [(k, e, v)] ++ r.toSegments 0 := by
  cases r with
  | nil => simp [rotateLeft, toSegments_mkNode, toSegments]
  | node rk re rv ra mv mc h rl rr =>
    simp [rotateLeft, toSegments_mkNode, toSegments, toSegments_addLazy, List.append_assoc]

theorem toSegments_balance (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (balance k e v l r).toSegments 0 = l.toSegments 0 ++ [(k, e, v)] ++ r.toSegments 0 := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => simp [toSegments_mkNode, toSegments]
    | node lk le lv la mv mc h ll lr =>
      dsimp only
      split_ifs
      · rw [toSegments_rotateRight, toSegments_rotateLeft]
        simp [toSegments, toSegments_addLazy, List.append_assoc]
      · simp [toSegments_mkNode, toSegments, toSegments_addLazy, List.append_assoc]
  · cases r with
    | nil => simp [toSegments_mkNode, toSegments]
    | node rk re rv ra mv mc h rl rr =>
      dsimp only
      split_ifs
      · rw [toSegments_rotateLeft, toSegments_rotateRight]
        simp [toSegments, toSegments_addLazy, List.append_assoc]
      · simp [toSegments_mkNode, toSegments, toSegments_addLazy, List.append_assoc]
  · exact toSegments_mkNode k e v l r

theorem numNodes_rotateRight (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (rotateRight k e v l r).numNodes = 1 + l.numNodes + r.numNodes := by
  cases l with
  | nil => simp [rotateRight]
  | node => simp [rotateRight]; omega

theorem numNodes_rotateLeft (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (rotateLeft k e v l r).numNodes = 1 + l.numNodes + r.numNodes := by
  cases r with
  | nil => simp [rotateLeft]
  | node => simp [rotateLeft]; omega

theorem numNodes_balance (k e : ℕ) (v : ℤ) (l r : IntervalTree) :
    (balance k e v l r).numNodes = 1 + l.numNodes + r.numNodes := by
  unfold balance
  split_ifs
  · cases l with
    | nil => simp
    | node =>
      dsimp only
      split_ifs
      · simp [numNodes_rotateRight, numNodes_rotateLeft]
      · simp; omega
  · cases r with
    | nil => simp
    | node =>
      dsimp only
      split_ifs
      · simp [numNodes_rotateRight, numNodes_rotateLeft]
      · simp; omega
  · simp

/-- `balance` restores `AVLValid` and keeps height in `[max l.height r.height, max + 1]`
whenever `|l.height - r.height| ≤ 2`, with exact height `1 + max l.height r.height` when already
balanced. -/
theorem avlValid_and_height_balance (k e : ℕ) (v : ℤ) {l r : IntervalTree}
    (hl : l.AVLValid) (hr : r.AVLValid)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    (balance k e v l r).AVLValid ∧
    max l.height r.height ≤ (balance k e v l r).height ∧
    (balance k e v l r).height ≤ max l.height r.height + 1 ∧
    ((l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) →
      (balance k e v l r).height = 1 + max l.height r.height) := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => simp at h1
    | node lk le lv la mv mc h ll lr =>
      rcases hl with ⟨hll, hlr_v, hh, h12, h21, _⟩
      simp only [height_node] at h1 hlr hrl ⊢
      split_ifs with h3
      · -- Double rotation: LR case.
        simp only [height_addLazy] at h3
        cases lr with
        | nil => simp at h3
        | node mk me mv' ma mmv mmc mh mll mlr =>
          rcases hlr_v with ⟨hmll, hmlr, hmh, hm1, hm2, _⟩
          simp only [height_node] at h3 h12 h21 hh
          have hll_v := avlValid_addLazy (d := la) hll
          have hmll_v := avlValid_addLazy (d := la + ma) hmll
          have hmlr_v := avlValid_addLazy (d := la + ma) hmlr
          have hrotL : rotateLeft lk le (lv + la) (addLazy la ll)
              (addLazy la (.node mk me mv' ma mmv mmc mh mll mlr)) =
              mkNode mk me (mv' + (la + ma))
                (mkNode lk le (lv + la) (addLazy la ll) (addLazy (la + ma) mll))
                (addLazy (la + ma) mlr) := by
            simp only [addLazy, rotateLeft]
            have hadd : ma + la = la + ma := add_comm _ _
            rw [hadd]
          have hmk_eq : ∀ (a b : ℕ) (c : ℤ) (x y : IntervalTree),
              rotateRight k e v (mkNode a b c x y) r =
                mkNode a b c x (mkNode k e v y r) := by
            intro a b c x y
            have hadd_zero : ∀ t : IntervalTree, addLazy 0 t = t := fun t ↦ by
              cases t <;> simp [addLazy]
            conv_lhs => unfold mkNode
            cases optCombineMax (optCombineMax x.queryMax (some (c, b - a))) y.queryMax <;>
              simp [rotateRight, hadd_zero]
          rw [hrotL, hmk_eq]
          have hleft_v := avlValid_mkNode (k := lk) (e := le) (v := lv + la)
            hll_v hmll_v (by simp; omega) (by simp; omega)
          have hright_v := avlValid_mkNode (k := k) (e := e) (v := v)
            hmlr_v hr (by simp; omega) (by simp; omega)
          refine ⟨avlValid_mkNode hleft_v hright_v (by simp; omega) (by simp; omega),
            by simp; omega, by simp; omega, fun hb ↦ by omega⟩
      · -- Single right rotation: LL case.
        have hll_v := avlValid_addLazy (d := la) hll
        have hlr_v' := avlValid_addLazy (d := la) hlr_v
        simp only [height_addLazy] at h3
        have hright_v := avlValid_mkNode (k := k) (e := e) (v := v)
          hlr_v' hr (by simp; omega) (by simp; omega)
        refine ⟨avlValid_mkNode hll_v hright_v (by simp; omega) (by simp; omega),
          by simp; omega, by simp; omega, fun hb ↦ by omega⟩
  · cases r with
    | nil => simp at h2
    | node rk re rv ra mv mc h rl rr =>
      rcases hr with ⟨hrl_v, hrr, hh, h12, h21, _⟩
      simp only [height_node] at h1 h2 hlr hrl ⊢
      split_ifs with h3
      · -- Double rotation: RL case.
        simp only [height_addLazy] at h3
        cases rl with
        | nil => simp at h3
        | node mk me mv' ma mmv mmc mh mll mlr =>
          rcases hrl_v with ⟨hmll, hmlr, hmh, hm1, hm2, _⟩
          simp only [height_node] at h3 h12 h21 hh
          have hrr_v := avlValid_addLazy (d := ra) hrr
          have hmll_v := avlValid_addLazy (d := ra + ma) hmll
          have hmlr_v := avlValid_addLazy (d := ra + ma) hmlr
          have hrotR : rotateRight rk re (rv + ra)
              (addLazy ra (.node mk me mv' ma mmv mmc mh mll mlr)) (addLazy ra rr) =
              mkNode mk me (mv' + (ra + ma))
                (addLazy (ra + ma) mll)
                (mkNode rk re (rv + ra) (addLazy (ra + ma) mlr) (addLazy ra rr)) := by
            simp only [addLazy, rotateRight]
            have hadd : ma + ra = ra + ma := add_comm _ _
            rw [hadd]
          have hmk_eq : ∀ (a b : ℕ) (c : ℤ) (x y : IntervalTree),
              rotateLeft k e v l (mkNode a b c x y) =
                mkNode a b c (mkNode k e v l x) y := by
            intro a b c x y
            have hadd_zero : ∀ t : IntervalTree, addLazy 0 t = t := fun t ↦ by
              cases t <;> simp [addLazy]
            conv_lhs => unfold mkNode
            cases optCombineMax (optCombineMax x.queryMax (some (c, b - a))) y.queryMax <;>
              simp [rotateLeft, hadd_zero]
          rw [hrotR, hmk_eq]
          have hleft_v := avlValid_mkNode (k := k) (e := e) (v := v)
            hl hmll_v (by simp; omega) (by simp; omega)
          have hright_v := avlValid_mkNode (k := rk) (e := re) (v := rv + ra)
            hmlr_v hrr_v (by simp; omega) (by simp; omega)
          refine ⟨avlValid_mkNode hleft_v hright_v (by simp; omega) (by simp; omega),
            by simp; omega, by simp; omega, fun hb ↦ by omega⟩
      · -- Single left rotation: RR case.
        have hrl_v' := avlValid_addLazy (d := ra) hrl_v
        have hrr_v := avlValid_addLazy (d := ra) hrr
        simp only [height_addLazy] at h3
        have hleft_v := avlValid_mkNode (k := k) (e := e) (v := v)
          hl hrl_v' (by simp; omega) (by simp; omega)
        refine ⟨avlValid_mkNode hleft_v hrr_v (by simp; omega) (by simp; omega),
          by simp; omega, by simp; omega, fun hb ↦ by omega⟩
  · refine ⟨avlValid_mkNode hl hr (by omega) (by omega), by simp, by simp; omega,
      fun _ ↦ by simp⟩

/-- AVL `join` combining arbitrary valid trees `l`, `r` with pivot `(k, e, v)`. -/
def join (k e : ℕ) (v : ℤ) (l r : IntervalTree) : IntervalTree :=
  if l.height > r.height + 1 then
    match l with
    | .nil => mkNode k e v .nil r
    | .node lk le lv la _ _ _ ll lr =>
      balance lk le (lv + la) (addLazy la ll) (join k e v (addLazy la lr) r)
  else if r.height > l.height + 1 then
    match r with
    | .nil => mkNode k e v l .nil
    | .node rk re rv ra _ _ _ rl rr =>
      balance rk re (rv + ra) (join k e v l (addLazy ra rl)) (addLazy ra rr)
  else
    mkNode k e v l r
termination_by l.numNodes + r.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

/-- Number of node visits performed by `join`. -/
def joinVisits (l r : IntervalTree) : ℕ :=
  if l.height > r.height + 1 then
    match l with
    | .nil => 1
    | .node _ _ _ la _ _ _ _ lr => 1 + joinVisits (addLazy la lr) r
  else if r.height > l.height + 1 then
    match r with
    | .nil => 1
    | .node _ _ _ ra _ _ _ rl _ => 1 + joinVisits l (addLazy ra rl)
  else
    1
termination_by l.numNodes + r.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

theorem join_spec (k e : ℕ) (v : ℤ) {l r : IntervalTree} (hl : l.AVLValid) (hr : r.AVLValid) :
    (join k e v l r).AVLValid ∧
    max l.height r.height ≤ (join k e v l r).height ∧
    (join k e v l r).height ≤ max l.height r.height + 1 ∧
    (join k e v l r).toSegments 0 = l.toSegments 0 ++ [(k, e, v)] ++ r.toSegments 0 ∧
    (join k e v l r).numNodes = 1 + l.numNodes + r.numNodes ∧
    joinVisits l r ≤
      (if l.height ≥ r.height then l.height - r.height else r.height - l.height) + 1 := by
  induction hn : l.numNodes + r.numNodes using Nat.strong_induction_on generalizing l r with
  | _ n ih =>
    by_cases h1 : l.height > r.height + 1
    · cases l with
      | nil => simp at h1
      | node lk le lv la mv mc h ll lr =>
        rcases hl with ⟨hll, hlr, hh, h12, h21, _⟩
        simp only [height_node] at h1
        have hlt : (addLazy la lr).numNodes + r.numNodes < n := by
          simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
        have hrec := ih _ hlt (avlValid_addLazy (d := la) hlr) hr rfl
        rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
        simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
        have hbal := avlValid_and_height_balance lk le (lv + la)
          (avlValid_addLazy (d := la) hll) hv_rec (by simp; omega) (by simp; omega)
        have hj_eq : join k e v (.node lk le lv la mv mc h ll lr) r =
            balance lk le (lv + la) (addLazy la ll) (join k e v (addLazy la lr) r) := by
          rw [join.eq_def]
          simp only [height_node, h1, ↓reduceIte]
        have hjv_eq : joinVisits (.node lk le lv la mv mc h ll lr) r =
            1 + joinVisits (addLazy la lr) r := by
          rw [joinVisits.eq_def]
          simp only [height_node, h1, ↓reduceIte]
        rw [hj_eq, hjv_eq]
        rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
        simp only [height_addLazy] at hblo hbhi hbeq
        have hge_h : max (IntervalTree.node lk le lv la mv mc h ll lr).height r.height ≤
            (balance lk le (lv + la) (addLazy la ll) (join k e v (addLazy la lr) r)).height := by
          simp only [height_node]
          by_cases hbal2 : ll.height ≤ (join k e v (addLazy la lr) r).height + 1 ∧
              (join k e v (addLazy la lr) r).height ≤ ll.height + 1
          · have := hbeq hbal2; omega
          · omega
        refine ⟨hbv, hge_h, by simp only [height_node]; omega, ?_, ?_, ?_⟩
        · rw [toSegments_balance, hseg_rec, toSegments_addLazy, toSegments_addLazy]
          simp [toSegments, List.append_assoc]
        · rw [numNodes_balance, numNodes_addLazy, hnum_rec]
          simp only [numNodes_node]; omega
        · simp only [height_node]
          split_ifs at hvis_rec ⊢ <;> omega
    · by_cases h2 : r.height > l.height + 1
      · cases r with
        | nil => simp at h2
        | node rk re rv ra mv mc h rl rr =>
          rcases hr with ⟨hrl, hrr, hh, h12, h21, _⟩
          simp only [height_node] at h1 h2
          have hlt : l.numNodes + (addLazy ra rl).numNodes < n := by
            simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
          have hrec := ih _ hlt hl (avlValid_addLazy (d := ra) hrl) rfl
          rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
          simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
          have hbal := avlValid_and_height_balance rk re (rv + ra) hv_rec
            (avlValid_addLazy (d := ra) hrr) (by simp; omega) (by simp; omega)
          have hj_eq : join k e v l (.node rk re rv ra mv mc h rl rr) =
              balance rk re (rv + ra) (join k e v l (addLazy ra rl)) (addLazy ra rr) := by
            rw [join.eq_def]
            simp only [height_node, h1, h2, ↓reduceIte]
          have hjv_eq : joinVisits l (.node rk re rv ra mv mc h rl rr) =
              1 + joinVisits l (addLazy ra rl) := by
            rw [joinVisits.eq_def]
            simp only [height_node, h1, h2, ↓reduceIte]
          rw [hj_eq, hjv_eq]
          rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
          simp only [height_addLazy] at hblo hbhi hbeq
          have hge_h : max l.height (IntervalTree.node rk re rv ra mv mc h rl rr).height ≤
              (balance rk re (rv + ra) (join k e v l (addLazy ra rl)) (addLazy ra rr)).height := by
            simp only [height_node]
            by_cases hbal2 : (join k e v l (addLazy ra rl)).height ≤ rr.height + 1 ∧
                rr.height ≤ (join k e v l (addLazy ra rl)).height + 1
            · have := hbeq hbal2; omega
            · omega
          refine ⟨hbv, hge_h, by simp only [height_node]; omega, ?_, ?_, ?_⟩
          · rw [toSegments_balance, hseg_rec, toSegments_addLazy, toSegments_addLazy]
            simp [toSegments, List.append_assoc]
          · rw [numNodes_balance, numNodes_addLazy, hnum_rec]
            simp only [numNodes_node]; omega
          · simp only [height_node]
            split_ifs at hvis_rec ⊢ <;> omega
      · have hj_eq : join k e v l r = mkNode k e v l r := by
          rw [join.eq_def]; simp only [h1, h2, ↓reduceIte]
        have hjv_eq : joinVisits l r = 1 := by
          rw [joinVisits.eq_def]; simp only [h1, h2, ↓reduceIte]
        rw [hj_eq, hjv_eq]
        refine ⟨avlValid_mkNode hl hr (by omega) (by omega), by simp, by simp; omega,
          toSegments_mkNode k e v l r, by simp, by omega⟩

/-- Insert `(k, e, v)` at the leftmost position of `t` (used by `ensureEndpoint` when carving an
existing elementary interval). -/
def insertMin (k e : ℕ) (v : ℤ) : IntervalTree → IntervalTree
  | .nil => mkNode k e v .nil .nil
  | .node nk ne nv la _ _ _ l r =>
    balance nk ne (nv + la) (insertMin k e v (addLazy la l)) (addLazy la r)
termination_by t => t.numNodes
decreasing_by simp only [numNodes_addLazy, numNodes_node]; omega

/-- Visit counter for `insertMin`. -/
def insertMinVisits : IntervalTree → ℕ
  | .nil => 1
  | .node _ _ _ la _ _ _ l _ => 1 + insertMinVisits (addLazy la l)
termination_by t => t.numNodes
decreasing_by simp only [numNodes_addLazy, numNodes_node]; omega

theorem insertMin_spec (k e : ℕ) (v : ℤ) {t : IntervalTree} (ht : t.AVLValid) :
    (insertMin k e v t).AVLValid ∧
    t.height ≤ (insertMin k e v t).height ∧
    (insertMin k e v t).height ≤ t.height + 1 ∧
    (insertMin k e v t).toSegments 0 = (k, e, v) :: t.toSegments 0 ∧
    (insertMin k e v t).numNodes = t.numNodes + 1 ∧
    insertMinVisits t ≤ t.height + 1 := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | nil =>
      rw [insertMin.eq_def, insertMinVisits.eq_def]
      refine ⟨avlValid_mkNode avlValid_nil avlValid_nil (by simp) (by simp),
        by simp, by simp, by simp [toSegments_mkNode, toSegments], by simp [← hn], by simp⟩
    | node nk ne nv la mv mc h l r =>
      rcases ht with ⟨hl, hr, hh, h12, h21, _⟩
      have hlt : (addLazy la l).numNodes < n := by
        simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
      have hrec := ih _ hlt (avlValid_addLazy (d := la) hl) rfl
      rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
      simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
      have hbal := avlValid_and_height_balance nk ne (nv + la) hv_rec
        (avlValid_addLazy (d := la) hr) (by simp; omega) (by simp; omega)
      rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
      simp only [height_addLazy] at hblo hbhi hbeq
      rw [insertMin.eq_def, insertMinVisits.eq_def]
      have hge_h : (IntervalTree.node nk ne nv la mv mc h l r).height ≤
          (balance nk ne (nv + la) (insertMin k e v (addLazy la l)) (addLazy la r)).height := by
        simp only [height_node]
        by_cases hbal2 : (insertMin k e v (addLazy la l)).height ≤ r.height + 1 ∧
            r.height ≤ (insertMin k e v (addLazy la l)).height + 1
        · have := hbeq hbal2; omega
        · omega
      refine ⟨hbv, hge_h, by simp only [height_node]; omega,
        ?_, ?_, by simp; omega⟩
      · rw [toSegments_balance, hseg_rec, toSegments_addLazy, toSegments_addLazy]
        simp [toSegments, List.append_assoc]
      · rw [numNodes_balance, numNodes_addLazy, hnum_rec]
        simp only [numNodes_node] at hn; omega

/-- **`EnsureEndpointExists`** (`alg:support_bst_complete_full`, `main.tex:862-871`):
if `key` lies strictly inside some elementary interval `[k, e)`, split `[k, e)` into `[k, key)`
and `[key, e)` with the same share value; otherwise leave the tree unchanged. -/
def ensureEndpoint (t : IntervalTree) (key : ℕ) : IntervalTree :=
  match t with
  | .nil => .nil
  | .node k e v la _ _ _ l r =>
    let l' := addLazy la l
    let r' := addLazy la r
    let v' := v + la
    if key ≤ k then
      balance k e v' (ensureEndpoint l' key) r'
    else if key < e then
      balance k key v' l' (insertMin key e v' r')
    else
      balance k e v' l' (ensureEndpoint r' key)
termination_by t.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

/-- Visit counter for `ensureEndpoint`. -/
def ensureEndpointVisits (t : IntervalTree) (key : ℕ) : ℕ :=
  match t with
  | .nil => 1
  | .node k e _ la _ _ _ l r =>
    if key ≤ k then
      1 + ensureEndpointVisits (addLazy la l) key
    else if key < e then
      1 + insertMinVisits (addLazy la r)
    else
      1 + ensureEndpointVisits (addLazy la r) key
termination_by t.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

/-- List-level specification of splitting any segment `(k, e, v)` containing `k < key < e`. -/
def splitSegAt (key : ℕ) : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [] => []
  | (k, e, v) :: rest =>
    if k < key ∧ key < e then (k, key, v) :: (key, e, v) :: splitSegAt key rest
    else (k, e, v) :: splitSegAt key rest

@[simp] theorem splitSegAt_nil (key : ℕ) : splitSegAt key [] = [] := splitSegAt.eq_1 key

theorem splitSegAt_cons (key k e : ℕ) (v : ℤ) (rest : List (ℕ × ℕ × ℤ)) :
    splitSegAt key ((k, e, v) :: rest) =
      if k < key ∧ key < e then (k, key, v) :: (key, e, v) :: splitSegAt key rest
      else (k, e, v) :: splitSegAt key rest :=
  splitSegAt.eq_2 key k e v rest

theorem splitSegAt_append (key : ℕ) (s₁ s₂ : List (ℕ × ℕ × ℤ)) :
    splitSegAt key (s₁ ++ s₂) = splitSegAt key s₁ ++ splitSegAt key s₂ := by
  induction s₁ with
  | nil => simp [splitSegAt]
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    simp only [List.cons_append, splitSegAt]
    split_ifs <;> simp [ih]

theorem splitSegAt_of_all_not_inside {key : ℕ} {s : List (ℕ × ℕ × ℤ)}
    (h : ∀ seg ∈ s, ¬ (seg.1 < key ∧ key < seg.2.1)) :
    splitSegAt key s = s := by
  induction s with
  | nil => simp [splitSegAt]
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    have h0 := h (k, e, v) (List.mem_cons_self ..)
    simp only [splitSegAt, h0, ↓reduceIte]
    exact congrArg _ (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- Contiguous partition predicate: `segs` partitions `[lo, hi)` into nonempty adjacent intervals.
-/
def Contiguous : ℕ → ℕ → List (ℕ × ℕ × ℤ) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (k, e, _) :: rest => k = lo ∧ k < e ∧ Contiguous e hi rest

@[simp] theorem contiguous_nil {lo hi : ℕ} : Contiguous lo hi [] ↔ lo = hi :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem contiguous_cons {lo hi k e : ℕ} {v : ℤ} {rest : List (ℕ × ℕ × ℤ)} :
    Contiguous lo hi ((k, e, v) :: rest) ↔ k = lo ∧ k < e ∧ Contiguous e hi rest :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem contiguous_le {lo hi : ℕ} {s : List (ℕ × ℕ × ℤ)} (hc : Contiguous lo hi s) : lo ≤ hi := by
  induction s generalizing lo with
  | nil => exact le_of_eq hc
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases hc with ⟨rfl, hke, hrest⟩
    exact (le_of_lt hke).trans (ih hrest)

theorem contiguous_append {lo hi : ℕ} {s₁ s₂ : List (ℕ × ℕ × ℤ)} :
    Contiguous lo hi (s₁ ++ s₂) ↔ ∃ mid, Contiguous lo mid s₁ ∧ Contiguous mid hi s₂ := by
  induction s₁ generalizing lo with
  | nil =>
    simp only [List.nil_append, Contiguous]
    exact ⟨fun h ↦ ⟨lo, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    simp only [List.cons_append, Contiguous, ih]
    constructor
    · rintro ⟨rfl, hke, mid, h1, h2⟩; exact ⟨mid, ⟨rfl, hke, h1⟩, h2⟩
    · rintro ⟨mid, ⟨rfl, hke, h1⟩, h2⟩; exact ⟨rfl, hke, mid, h1, h2⟩

theorem contiguous_mem_bounds {lo hi : ℕ} {s : List (ℕ × ℕ × ℤ)} (hc : Contiguous lo hi s)
    {seg : ℕ × ℕ × ℤ} (hmem : seg ∈ s) :
    lo ≤ seg.1 ∧ seg.1 < seg.2.1 ∧ seg.2.1 ≤ hi := by
  induction s generalizing lo with
  | nil => cases hmem
  | cons x rest ih =>
    rcases x with ⟨k, e, v⟩
    rcases hc with ⟨rfl, hke, hrest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨le_rfl, hke, contiguous_le hrest⟩
    · obtain ⟨h1, h2, h3⟩ := ih hrest hmem'
      exact ⟨(le_of_lt hke).trans h1, h2, h3⟩

theorem contiguous_splitSegAt {lo hi : ℕ} {s : List (ℕ × ℕ × ℤ)} (hc : Contiguous lo hi s)
    (key : ℕ) : Contiguous lo hi (splitSegAt key s) := by
  induction s generalizing lo with
  | nil => exact hc
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    rcases hc with ⟨rfl, hke, hrest⟩
    simp only [splitSegAt]
    split_ifs with h
    · exact ⟨rfl, h.1, rfl, h.2, ih hrest⟩
    · exact ⟨rfl, hke, ih hrest⟩

theorem splitSegAt_no_straddle (key : ℕ) (s : List (ℕ × ℕ × ℤ)) :
    ∀ seg ∈ splitSegAt key s, ¬ (seg.1 < key ∧ key < seg.2.1) := by
  induction s with
  | nil => intro _ h; cases h
  | cons seg rest ih =>
    rcases seg with ⟨k, e, v⟩
    simp only [splitSegAt]
    split_ifs with h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · dsimp only; omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · dsimp only; omega
        · exact ih x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact ih x hx

theorem ensureEndpoint_spec {lo hi : ℕ} {t : IntervalTree} (ht : t.AVLValid)
    (hcont : Contiguous lo hi (t.toSegments 0)) (key : ℕ) :
    (ensureEndpoint t key).AVLValid ∧
    t.height ≤ (ensureEndpoint t key).height ∧
    (ensureEndpoint t key).height ≤ t.height + 1 ∧
    (ensureEndpoint t key).toSegments 0 = splitSegAt key (t.toSegments 0) ∧
    (ensureEndpoint t key).numNodes ≤ t.numNodes + 1 ∧
    ensureEndpointVisits t key ≤ t.height + 2 := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing t lo hi with
  | _ n ih =>
    cases t with
    | nil =>
      rw [ensureEndpoint.eq_def, ensureEndpointVisits.eq_def]
      refine ⟨avlValid_nil, by simp, by simp, by simp [toSegments], by simp, by simp⟩
    | node k e v la mv mc h l r =>
      rcases ht with ⟨hl, hr, hh, h12, h21, _⟩
      have hseg_node : (IntervalTree.node k e v la mv mc h l r).toSegments 0 =
          (addLazy la l).toSegments 0 ++ [(k, e, v + la)] ++ (addLazy la r).toSegments 0 := by
        simp [toSegments, toSegments_addLazy]
      rw [hseg_node] at hcont
      obtain ⟨midR, hleft_mid, hr_cont⟩ := contiguous_append.mp hcont
      obtain ⟨midL, hl_cont, hmid_cont⟩ := contiguous_append.mp hleft_mid
      rcases hmid_cont with ⟨hk_eq, hke, he_eq⟩
      subst hk_eq; subst he_eq
      by_cases hle : key ≤ k
      · have hlt_n : (addLazy la l).numNodes < n := by
          simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
        have hrec := ih _ hlt_n (avlValid_addLazy (d := la) hl) hl_cont rfl
        rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
        simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
        have hbal := avlValid_and_height_balance k e (v + la) hv_rec
          (avlValid_addLazy (d := la) hr) (by simp; omega) (by simp; omega)
        rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
        simp only [height_addLazy] at hblo hbhi hbeq
        have he_eq' : ensureEndpoint (.node k e v la mv mc h l r) key =
            balance k e (v + la) (ensureEndpoint (addLazy la l) key) (addLazy la r) := by
          rw [ensureEndpoint.eq_def]; simp only [hle, ↓reduceIte]
        have hev_eq : ensureEndpointVisits (.node k e v la mv mc h l r) key =
            1 + ensureEndpointVisits (addLazy la l) key := by
          rw [ensureEndpointVisits.eq_def]; simp only [hle, ↓reduceIte]
        rw [he_eq', hev_eq]
        have hge_h : (IntervalTree.node k e v la mv mc h l r).height ≤
            (balance k e (v + la) (ensureEndpoint (addLazy la l) key) (addLazy la r)).height := by
          simp only [height_node]
          by_cases hbal2 : (ensureEndpoint (addLazy la l) key).height ≤ r.height + 1 ∧
              r.height ≤ (ensureEndpoint (addLazy la l) key).height + 1
          · have := hbeq hbal2; omega
          · omega
        refine ⟨hbv, hge_h, by simp only [height_node]; omega, ?_, ?_, by simp; omega⟩
        · rw [toSegments_balance, hseg_rec, hseg_node, splitSegAt_append, splitSegAt_append]
          have hmid_no : splitSegAt key [(k, e, v + la)] = [(k, e, v + la)] := by
            simp [splitSegAt, show ¬ (k < key ∧ key < e) by omega]
          have hr_no : splitSegAt key ((addLazy la r).toSegments 0) =
              (addLazy la r).toSegments 0 :=
            splitSegAt_of_all_not_inside fun seg hs ↦ by
              have hb := contiguous_mem_bounds hr_cont hs; omega
          rw [hmid_no, hr_no]
        · rw [numNodes_balance, numNodes_addLazy]; simp only [numNodes_node] at hn; omega
      · by_cases hlt : key < e
        · have hrec := insertMin_spec key e (v + la) (avlValid_addLazy (d := la) hr)
          rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
          simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
          have hbal := avlValid_and_height_balance k key (v + la)
            (avlValid_addLazy (d := la) hl) hv_rec (by simp; omega) (by simp; omega)
          rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
          simp only [height_addLazy] at hblo hbhi hbeq
          have he_eq' : ensureEndpoint (.node k e v la mv mc h l r) key =
              balance k key (v + la) (addLazy la l) (insertMin key e (v + la) (addLazy la r)) := by
            rw [ensureEndpoint.eq_def]; simp only [hle, hlt, ↓reduceIte]
          have hev_eq : ensureEndpointVisits (.node k e v la mv mc h l r) key =
              1 + insertMinVisits (addLazy la r) := by
            rw [ensureEndpointVisits.eq_def]; simp only [hle, hlt, ↓reduceIte]
          rw [he_eq', hev_eq]
          have hge_h : (IntervalTree.node k e v la mv mc h l r).height ≤
              (balance k key (v + la) (addLazy la l)
                (insertMin key e (v + la) (addLazy la r))).height := by
            simp only [height_node]
            by_cases hbal2 : l.height ≤ (insertMin key e (v + la) (addLazy la r)).height + 1 ∧
                (insertMin key e (v + la) (addLazy la r)).height ≤ l.height + 1
            · have := hbeq hbal2; omega
            · omega
          refine ⟨hbv, hge_h, by simp only [height_node]; omega, ?_, ?_, by simp; omega⟩
          · rw [toSegments_balance, hseg_rec, hseg_node, splitSegAt_append, splitSegAt_append]
            have hl_no : splitSegAt key ((addLazy la l).toSegments 0) =
                (addLazy la l).toSegments 0 :=
              splitSegAt_of_all_not_inside fun seg hs ↦ by
                have hb := contiguous_mem_bounds hl_cont hs; omega
            have hr_no : splitSegAt key ((addLazy la r).toSegments 0) =
                (addLazy la r).toSegments 0 :=
              splitSegAt_of_all_not_inside fun seg hs ↦ by
                have hb := contiguous_mem_bounds hr_cont hs; omega
            have hmid_yes : splitSegAt key [(k, e, v + la)] =
                [(k, key, v + la), (key, e, v + la)] := by
              simp [splitSegAt, show k < key ∧ key < e by omega]
            rw [hl_no, hmid_yes, hr_no]
            simp [List.append_assoc]
          · rw [numNodes_balance, numNodes_addLazy, hnum_rec]
            simp only [numNodes_node] at hn; omega
        · have hlt_n : (addLazy la r).numNodes < n := by
            simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
          have hrec := ih _ hlt_n (avlValid_addLazy (d := la) hr) hr_cont rfl
          rcases hrec with ⟨hv_rec, hlo_rec, hhi_rec, hseg_rec, hnum_rec, hvis_rec⟩
          simp only [height_addLazy, numNodes_addLazy] at hlo_rec hhi_rec hnum_rec hvis_rec
          have hbal := avlValid_and_height_balance k e (v + la)
            (avlValid_addLazy (d := la) hl) hv_rec (by simp; omega) (by simp; omega)
          rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
          simp only [height_addLazy] at hblo hbhi hbeq
          have he_eq' : ensureEndpoint (.node k e v la mv mc h l r) key =
              balance k e (v + la) (addLazy la l) (ensureEndpoint (addLazy la r) key) := by
            rw [ensureEndpoint.eq_def]; simp only [hle, hlt, ↓reduceIte]
          have hev_eq : ensureEndpointVisits (.node k e v la mv mc h l r) key =
              1 + ensureEndpointVisits (addLazy la r) key := by
            rw [ensureEndpointVisits.eq_def]; simp only [hle, hlt, ↓reduceIte]
          rw [he_eq', hev_eq]
          have hge_h : (IntervalTree.node k e v la mv mc h l r).height ≤
              (balance k e (v + la) (addLazy la l) (ensureEndpoint (addLazy la r) key)).height := by
            simp only [height_node]
            by_cases hbal2 : l.height ≤ (ensureEndpoint (addLazy la r) key).height + 1 ∧
                (ensureEndpoint (addLazy la r) key).height ≤ l.height + 1
            · have := hbeq hbal2; omega
            · omega
          refine ⟨hbv, hge_h, by simp only [height_node]; omega, ?_, ?_, by simp; omega⟩
          · rw [toSegments_balance, hseg_rec, hseg_node, splitSegAt_append, splitSegAt_append]
            have hl_no : splitSegAt key ((addLazy la l).toSegments 0) =
                (addLazy la l).toSegments 0 :=
              splitSegAt_of_all_not_inside fun seg hs ↦ by
                have hb := contiguous_mem_bounds hl_cont hs; omega
            have hmid_no : splitSegAt key [(k, e, v + la)] = [(k, e, v + la)] := by
              simp [splitSegAt, show ¬ (k < key ∧ key < e) by omega]
            rw [hl_no, hmid_no]
          · rw [numNodes_balance, numNodes_addLazy]; simp only [numNodes_node] at hn; omega

/-- **`Split`** (`alg:support_bst_complete_full`, `main.tex:920`):
split `t` into `(tL, tR)` separating keys `< splitKey` from keys `≥ splitKey`. -/
def split (t : IntervalTree) (splitKey : ℕ) : IntervalTree × IntervalTree :=
  match t with
  | .nil => (.nil, .nil)
  | .node k e v la _ _ _ l r =>
    let l' := addLazy la l
    let r' := addLazy la r
    let v' := v + la
    if splitKey ≤ k then
      let (ll, lr) := split l' splitKey
      (ll, join k e v' lr r')
    else
      let (rl, rr) := split r' splitKey
      (join k e v' l' rl, rr)
termination_by t.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

/-- Visit counter for `split`. -/
def splitVisits (t : IntervalTree) (splitKey : ℕ) : ℕ :=
  match t with
  | .nil => 0
  | .node k _ _ la _ _ _ l r =>
    let l' := addLazy la l
    let r' := addLazy la r
    if splitKey ≤ k then
      let (_, lr) := split l' splitKey
      1 + splitVisits l' splitKey + joinVisits lr r'
    else
      let (rl, _) := split r' splitKey
      1 + splitVisits r' splitKey + joinVisits l' rl
termination_by t.numNodes
decreasing_by
  all_goals (simp only [numNodes_addLazy, numNodes_node]; omega)

theorem split_spec {lo hi : ℕ} {t : IntervalTree} (ht : t.AVLValid)
    (hcont : Contiguous lo hi (t.toSegments 0)) (splitKey : ℕ) :
    let (tL, tR) := split t splitKey
    tL.AVLValid ∧ tR.AVLValid ∧
    tL.height ≤ t.height ∧ tR.height ≤ t.height ∧
    tL.toSegments 0 ++ tR.toSegments 0 = t.toSegments 0 ∧
    (∀ seg ∈ tL.toSegments 0, seg.1 < splitKey) ∧
    (∀ seg ∈ tR.toSegments 0, splitKey ≤ seg.1) ∧
    tL.numNodes + tR.numNodes = t.numNodes ∧
    splitVisits t splitKey ≤ 3 * t.height + tL.height + tR.height := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing t lo hi with
  | _ n ih =>
    cases t with
    | nil =>
      rw [split.eq_def, splitVisits.eq_def]
      dsimp only
      refine ⟨avlValid_nil, avlValid_nil, by simp, by simp, by simp [toSegments],
        fun _ h ↦ by simp [toSegments] at h, fun _ h ↦ by simp [toSegments] at h,
        by simp [← hn], by simp⟩
    | node k e v la mv mc h l r =>
      rcases ht with ⟨hl, hr, hh, h12, h21, _⟩
      have hseg_node : (IntervalTree.node k e v la mv mc h l r).toSegments 0 =
          (addLazy la l).toSegments 0 ++ [(k, e, v + la)] ++ (addLazy la r).toSegments 0 := by
        simp [toSegments, toSegments_addLazy]
      rw [hseg_node] at hcont
      obtain ⟨midR, hleft_mid, hr_cont⟩ := contiguous_append.mp hcont
      obtain ⟨midL, hl_cont, hmid_cont⟩ := contiguous_append.mp hleft_mid
      rcases hmid_cont with ⟨hk_eq, hke, he_eq⟩
      subst hk_eq; subst he_eq
      by_cases hle : splitKey ≤ k
      · have hlt_n : (addLazy la l).numNodes < n := by
          simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
        have hrec := ih _ hlt_n (avlValid_addLazy (d := la) hl) hl_cont rfl
        rcases hp : split (addLazy la l) splitKey with ⟨ll, lr⟩
        rw [hp] at hrec
        rcases hrec with ⟨hll_v, hlr_v, hll_h, hlr_h, hseg_l, hlt_l, hge_l, hnum_l, hvis_l⟩
        simp only [height_addLazy, numNodes_addLazy] at hll_h hlr_h hnum_l hvis_l
        have hj := join_spec k e (v + la) hlr_v (avlValid_addLazy (d := la) hr)
        rcases hj with ⟨hj_v, hj_lo, hj_hi, hj_seg, hj_num, hj_vis⟩
        simp only [height_addLazy, numNodes_addLazy] at hj_lo hj_hi hj_num hj_vis
        have hsp_eq : split (.node k e v la mv mc h l r) splitKey =
            (ll, join k e (v + la) lr (addLazy la r)) := by
          rw [split.eq_def]; simp only [hle, ↓reduceIte, hp]
        have hspv_eq : splitVisits (.node k e v la mv mc h l r) splitKey =
            1 + splitVisits (addLazy la l) splitKey + joinVisits lr (addLazy la r) := by
          rw [splitVisits.eq_def]; simp only [hle, ↓reduceIte, hp]
        rw [hsp_eq, hspv_eq]
        dsimp only
        refine ⟨hll_v, hj_v, by simp; omega, by simp; omega, ?_, hlt_l, ?_, ?_, ?_⟩
        · rw [hj_seg, hseg_node, ← List.append_assoc, ← List.append_assoc, hseg_l]
        · intro seg hseg
          rw [hj_seg] at hseg
          rcases List.mem_append.mp hseg with hseg | hseg
          · rcases List.mem_append.mp hseg with hseg | hseg
            · exact hge_l seg hseg
            · simp only [List.mem_singleton] at hseg; subst hseg; exact hle
          · have hb := contiguous_mem_bounds hr_cont hseg; omega
        · rw [hj_num]; simp only [numNodes_node] at hn; omega
        · have hjv_bound : joinVisits lr (addLazy la r) + lr.height ≤
              (join k e (v + la) lr (addLazy la r)).height + 2 := by
            split_ifs at hj_vis <;> omega
          simp only [height_node]
          omega
      · have hlt_n : (addLazy la r).numNodes < n := by
          simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
        have hrec := ih _ hlt_n (avlValid_addLazy (d := la) hr) hr_cont rfl
        rcases hp : split (addLazy la r) splitKey with ⟨rl, rr⟩
        rw [hp] at hrec
        rcases hrec with ⟨hrl_v, hrr_v, hrl_h, hrr_h, hseg_r, hlt_r, hge_r, hnum_r, hvis_r⟩
        simp only [height_addLazy, numNodes_addLazy] at hrl_h hrr_h hnum_r hvis_r
        have hj := join_spec k e (v + la) (avlValid_addLazy (d := la) hl) hrl_v
        rcases hj with ⟨hj_v, hj_lo, hj_hi, hj_seg, hj_num, hj_vis⟩
        simp only [height_addLazy, numNodes_addLazy] at hj_lo hj_hi hj_num hj_vis
        have hsp_eq : split (.node k e v la mv mc h l r) splitKey =
            (join k e (v + la) (addLazy la l) rl, rr) := by
          rw [split.eq_def]; simp only [hle, ↓reduceIte, hp]
        have hspv_eq : splitVisits (.node k e v la mv mc h l r) splitKey =
            1 + splitVisits (addLazy la r) splitKey + joinVisits (addLazy la l) rl := by
          rw [splitVisits.eq_def]; simp only [hle, ↓reduceIte, hp]
        rw [hsp_eq, hspv_eq]
        dsimp only
        refine ⟨hj_v, hrr_v, by simp; omega, by simp; omega, ?_, ?_, hge_r, ?_, ?_⟩
        · rw [hj_seg, hseg_node, ← hseg_r]; simp [List.append_assoc]
        · intro seg hseg
          rw [hj_seg] at hseg
          rcases List.mem_append.mp hseg with hseg | hseg
          · rcases List.mem_append.mp hseg with hseg | hseg
            · have hb := contiguous_mem_bounds hl_cont hseg; omega
            · simp only [List.mem_singleton] at hseg; subst hseg; omega
          · exact hlt_r seg hseg
        · rw [hj_num]; simp only [numNodes_node] at hn; omega
        · have hjv_bound : joinVisits (addLazy la l) rl + rl.height ≤
              (join k e (v + la) (addLazy la l) rl).height + 2 := by
            split_ifs at hj_vis <;> omega
          simp only [height_node]
          omega

/-- Extract the rightmost (maximum-key) segment from a nonempty tree (`main.tex:919`). -/
def extractMax : IntervalTree → (ℕ × ℕ × ℤ) × IntervalTree
  | .nil => ((0, 0, 0), .nil)
  | .node k e v la _ _ _ l .nil => ((k, e, v + la), addLazy la l)
  | .node k e v la _ _ _ l (.node rk re rv ra rmv rmc rh rl rr) =>
    let (mx, r') := extractMax (addLazy la (.node rk re rv ra rmv rmc rh rl rr))
    (mx, balance k e (v + la) (addLazy la l) r')
termination_by t => t.numNodes
decreasing_by simp only [numNodes_addLazy, numNodes_node]; omega

/-- Visit counter for `extractMax`. -/
def extractMaxVisits : IntervalTree → ℕ
  | .nil => 0
  | .node _ _ _ _ _ _ _ _ .nil => 1
  | .node _ _ _ la _ _ _ _ (.node rk re rv ra rmv rmc rh rl rr) =>
    1 + extractMaxVisits (addLazy la (.node rk re rv ra rmv rmc rh rl rr))
termination_by t => t.numNodes
decreasing_by simp only [numNodes_addLazy, numNodes_node]; omega

theorem extractMax_spec {t : IntervalTree} (ht : t.AVLValid) (hne : t ≠ .nil) :
    let (mx, t') := extractMax t
    t'.AVLValid ∧
    t'.height ≤ t.height ∧
    t.height ≤ t'.height + 1 ∧
    t'.toSegments 0 ++ [mx] = t.toSegments 0 ∧
    t'.numNodes + 1 = t.numNodes ∧
    extractMaxVisits t ≤ t.height := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | nil => exact absurd rfl hne
    | node k e v la mv mc h l r =>
      rcases ht with ⟨hl, hr, hh, h12, h21, _⟩
      cases r with
      | nil =>
        have hex_eq : extractMax (.node k e v la mv mc h l .nil) =
            ((k, e, v + la), addLazy la l) := by rw [extractMax.eq_def]
        have hexv_eq : extractMaxVisits (.node k e v la mv mc h l .nil) = 1 := by
          rw [extractMaxVisits.eq_def]
        rw [hex_eq, hexv_eq]
        dsimp only
        simp only [numNodes_node, numNodes_nil] at hn
        simp only [height_nil, height_node, height_addLazy,
          numNodes_addLazy, toSegments, toSegments_addLazy, List.append_nil] at hh h12 h21 ⊢
        refine ⟨avlValid_addLazy (d := la) hl, by omega, by omega, by simp, by omega, by omega⟩
      | node rk re rv ra rmv rmc rh rl rr =>
        have hlt_n : (addLazy la (.node rk re rv ra rmv rmc rh rl rr)).numNodes < n := by
          simp only [numNodes_addLazy, numNodes_node] at hn ⊢; omega
        have hne_r : addLazy la (.node rk re rv ra rmv rmc rh rl rr) ≠ .nil := by simp [addLazy]
        have hrec := ih _ hlt_n (avlValid_addLazy (d := la) hr) hne_r rfl
        rcases hp : extractMax (addLazy la (.node rk re rv ra rmv rmc rh rl rr)) with ⟨mx, r'⟩
        rw [hp] at hrec
        rcases hrec with ⟨hr'_v, hr'_le, hr'_ge, hr'_seg, hr'_num, hr'_vis⟩
        simp only [height_addLazy, numNodes_addLazy] at hr'_le hr'_ge hr'_num hr'_vis
        have hbal := avlValid_and_height_balance k e (v + la)
          (avlValid_addLazy (d := la) hl) hr'_v (by simp; omega) (by simp; omega)
        rcases hbal with ⟨hbv, hblo, hbhi, hbeq⟩
        simp only [height_addLazy] at hblo hbhi hbeq
        have hex_eq : extractMax (.node k e v la mv mc h l (.node rk re rv ra rmv rmc rh rl rr)) =
            (mx, balance k e (v + la) (addLazy la l) r') := by
          rw [extractMax.eq_def]; simp only [hp]
        have hexv_eq :
            extractMaxVisits (.node k e v la mv mc h l (.node rk re rv ra rmv rmc rh rl rr)) =
              1 + extractMaxVisits (addLazy la (.node rk re rv ra rmv rmc rh rl rr)) := by
          rw [extractMaxVisits.eq_def]
        rw [hex_eq, hexv_eq]
        dsimp only
        have hge_h : h ≤ (balance k e (v + la) (addLazy la l) r').height + 1 := by
          by_cases hbal2 : l.height ≤ r'.height + 1 ∧ r'.height ≤ l.height + 1
          · have := hbeq hbal2; omega
          · omega
        refine ⟨hbv, by simp only [height_node]; omega, by simp only [height_node]; omega,
          ?_, ?_, by simp only [height_node]; omega⟩
        · rw [toSegments_balance, List.append_assoc, List.append_assoc, hr'_seg,
            toSegments_addLazy, toSegments_addLazy]
          simp [toSegments, List.append_assoc]
        · rw [numNodes_balance, numNodes_addLazy]
          simp only [numNodes_node] at hn hr'_num ⊢; omega

/-- **`Merge`** using a max-key pivot (`alg:support_bst_complete_full`, `main.tex:919`). -/
def merge (l r : IntervalTree) : IntervalTree :=
  match l with
  | .nil => r
  | .node .. =>
    let ((k, e, v), l') := extractMax l
    join k e v l' r

/-- Visit counter for `merge`. -/
def mergeVisits (l r : IntervalTree) : ℕ :=
  match l with
  | .nil => 1
  | .node .. =>
    let (_, l') := extractMax l
    extractMaxVisits l + joinVisits l' r

theorem merge_spec {l r : IntervalTree} (hl : l.AVLValid) (hr : r.AVLValid) :
    (merge l r).AVLValid ∧
    (merge l r).height ≤ max l.height r.height + 1 ∧
    (merge l r).toSegments 0 = l.toSegments 0 ++ r.toSegments 0 ∧
    (merge l r).numNodes = l.numNodes + r.numNodes ∧
    mergeVisits l r ≤ 2 * l.height + r.height + 1 := by
  cases l with
  | nil =>
    refine ⟨hr, by simp [merge], by simp [merge, toSegments], by simp [merge],
      by simp [mergeVisits]⟩
  | node k e v la mv mc h ll lr =>
    have hne : IntervalTree.node k e v la mv mc h ll lr ≠ .nil := by simp
    have hex := extractMax_spec hl hne
    rcases hp : extractMax (.node k e v la mv mc h ll lr) with ⟨⟨pk, pe, pv⟩, l'⟩
    rw [hp] at hex
    rcases hex with ⟨hl'_v, hl'_le, hl'_ge, hl'_seg, hl'_num, hl'_vis⟩
    have hj := join_spec pk pe pv hl'_v hr
    rcases hj with ⟨hj_v, _, hj_hi, hj_seg, hj_num, hj_vis⟩
    have hm_eq : merge (.node k e v la mv mc h ll lr) r = join pk pe pv l' r := by
      unfold merge; simp only [hp]
    have hmv_eq : mergeVisits (.node k e v la mv mc h ll lr) r =
        extractMaxVisits (.node k e v la mv mc h ll lr) + joinVisits l' r := by
      unfold mergeVisits; simp only [hp]
    rw [hm_eq, hmv_eq]
    refine ⟨hj_v, by omega, ?_, by omega, ?_⟩
    · rw [hj_seg, ← hl'_seg, List.append_assoc]
    · split_ifs at hj_vis <;> omega

end IntervalTree

end AugmentedAVLTree

end Papers.arxiv_2510_12952
