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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2510_16454.ConvexHull

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Persistent Join-Based AVL Upper Hulls (`HullTree`)

This module implements a persistent height-balanced AVL tree `HullTree` storing a strictly
$x$-increasing concave upper convex hull chain, with cached `height`, `leftMost`, and `rightMost`
points at every node. It supports $O(\log n)$ worst-case `join`, `splitLe`, `splitGe`, and
`tangentAux`, verified with exact correctness specifications and explicit visit bounds under
standard Lean axioms (Overmars–van Leeuwen `bridge` and `merge` live in `HullBridge.lean`).

## Main definitions

* `Papers.«arxiv-2510.16454».HullTree`: persistent AVL tree storing an upper convex hull chain.
* `Papers.«arxiv-2510.16454».HullTree.ShapeValid`, `HullTree.Valid`: AVL height/endpoint validity
  and full upper-hull concavity validity.
* `Papers.«arxiv-2510.16454».HullTree.join`, `splitLe`, `splitGe`: join-based AVL concatenation
  and splitting in $O(\log n)$ worst-case node visits.
* `Papers.«arxiv-2510.16454».HullTree.tangentAux`: $O(\log n)$ worst-case tangent search from an
  external point strictly left of the hull.

## Main results

* `Papers.«arxiv-2510.16454».HullTree.ShapeValid.height_le_two_mul_log`: logarithmic AVL height
  bound `t.height ≤ 2 * Nat.log 2 (t.size + 1)`.
* `Papers.«arxiv-2510.16454».HullTree.tangentAux_spec`, `tangentVisits_le_height`: exact
  $O(\log n)$ tangent query specification and node-visit bound.

## References

* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
* M. H. Overmars and J. van Leeuwen, *Maintenance of configurations in the plane*,
  J. Comput. System Sci. 23(2):166–204 (1981).
-/

namespace Papers.arxiv_2510_16454

public section

/-- Persistent height-balanced AVL tree storing a strictly $x$-increasing upper convex hull chain,
with cached `height`, `leftMost`, and `rightMost` points at every node for $O(1)$ predecessor and
successor lookup of the root. -/
inductive HullTree where
  | nil : HullTree
  | node (pt : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) : HullTree

namespace HullTree

/-- Cached height of a `HullTree`. -/
@[expose] def height : HullTree → ℕ
  | .nil => 0
  | .node _ h _ _ _ _ => h

@[simp] lemma height_nil : HullTree.nil.height = 0 := rfl

@[simp] lemma height_node (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    (HullTree.node p h l r lm rm).height = h := rfl

/-- Number of nodes (hull vertices) in a `HullTree`. -/
@[expose] def size : HullTree → ℕ
  | .nil => 0
  | .node _ _ l r _ _ => 1 + l.size + r.size

@[simp] lemma size_nil : HullTree.nil.size = 0 := rfl

@[simp] lemma size_node (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    (HullTree.node p h l r lm rm).size = 1 + l.size + r.size := rfl

/-- Leftmost point of a `HullTree` (in $O(1)$). -/
@[expose] def leftMost? : HullTree → Option (ℤ × ℤ)
  | .nil => none
  | .node _ _ _ _ lm _ => some lm

/-- Rightmost point of a `HullTree` (in $O(1)$). -/
@[expose] def rightMost? : HullTree → Option (ℤ × ℤ)
  | .nil => none
  | .node _ _ _ _ _ rm => some rm

/-- In-order traversal of a `HullTree` (strictly increasing in $x$). -/
@[expose] def toList : HullTree → List (ℤ × ℤ)
  | .nil => []
  | .node p _ l r _ _ => l.toList ++ [p] ++ r.toList

lemma toList_nil : HullTree.nil.toList = [] := rfl

lemma toList_node (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    (HullTree.node p h l r lm rm).toList = l.toList ++ [p] ++ r.toList := rfl

lemma toList_length (t : HullTree) : t.toList.length = t.size := by
  induction t with
  | nil => rfl
  | node _ _ _ _ _ _ ihl ihr => simp [toList, ihl, ihr]; omega

/-- Smart node constructor maintaining cached `height`, `leftMost`, and `rightMost` in $O(1)$. -/
@[expose] def mkNode (p : ℤ × ℤ) (l r : HullTree) : HullTree :=
  .node p (1 + max l.height r.height) l r (l.leftMost?.getD p) (r.rightMost?.getD p)

lemma mkNode_eq (p : ℤ × ℤ) (l r : HullTree) :
    mkNode p l r =
      .node p (1 + max l.height r.height) l r (l.leftMost?.getD p) (r.rightMost?.getD p) := rfl

lemma height_mkNode (p : ℤ × ℤ) (l r : HullTree) :
    (mkNode p l r).height = 1 + max l.height r.height := rfl

/-- Singleton upper hull containing one point `p`. -/
@[expose] def singleton (p : ℤ × ℤ) : HullTree :=
  .node p 1 .nil .nil p p

lemma toList_singleton (p : ℤ × ℤ) : (singleton p).toList = [p] := rfl

/-- Structural AVL + cached-endpoint validity (independent of concavity). -/
@[expose] def ShapeValid : HullTree → Prop
  | .nil => True
  | .node p h l r lm rm =>
      l.ShapeValid ∧ r.ShapeValid ∧
      h = 1 + max l.height r.height ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
      lm = l.leftMost?.getD p ∧ rm = r.rightMost?.getD p

/-- Full upper-hull AVL validity: `ShapeValid t` and `IsUpperChain t.toList`. -/
@[expose] def Valid (t : HullTree) : Prop :=
  t.ShapeValid ∧ IsUpperChain t.toList

lemma singleton_valid (p : ℤ × ℤ) : (singleton p).Valid :=
  ⟨⟨trivial, trivial, rfl, by omega, by omega, rfl, rfl⟩,
    ⟨List.pairwise_singleton _ _, fun _ h => by simp [singleton, toList] at h⟩⟩

lemma ShapeValid.leftMost?_eq_head? {t : HullTree} (ht : t.ShapeValid) :
    t.leftMost? = t.toList.head? := by
  induction t with
  | nil => rfl
  | node p h l r lm rm ihl _ =>
    rcases ht with ⟨hl, _, _, _, _, hlm, _⟩
    change some lm = (l.toList ++ [p] ++ r.toList).head?
    rw [hlm, ihl hl]
    cases l.toList <;> simp

lemma ShapeValid.rightMost?_eq_getLast? {t : HullTree} (ht : t.ShapeValid) :
    t.rightMost? = t.toList.getLast? := by
  induction t with
  | nil => rfl
  | node p h l r lm rm _ ihr =>
    rcases ht with ⟨_, hr, _, _, _, _, hrm⟩
    change some rm = (l.toList ++ [p] ++ r.toList).getLast?
    rw [hrm, ihr hr]
    cases r.toList with
    | nil => simp
    | cons a as => simp [List.getLast?_eq_some_getLast]

/-- Fibonacci height bound for `ShapeValid` `HullTree`s: `Nat.fib (t.height + 2) ≤ t.size + 1`. -/
lemma ShapeValid.fib_height_le_size_add_one {t : HullTree} (ht : t.ShapeValid) :
    Nat.fib (t.height + 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp
  | node _ h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, hlr, hrl, _, _⟩
    have hfl := ihl hl
    have hfr := ihr hr
    simp only [height_node, size_node]
    rw [hh]
    by_cases hcmp : l.height ≤ r.height
    · have hmax : max l.height r.height = r.height := max_eq_right hcmp
      rw [hmax]
      by_cases hr0 : r.height = 0
      · rw [hr0]
        have : Nat.fib (1 + 0 + 2) = 2 := by decide
        omega
      · have hfib_mono : Nat.fib (r.height + 1) ≤ Nat.fib (l.height + 2) :=
          Nat.fib_mono (by omega)
        have hfib_rec : Nat.fib (1 + r.height + 2) =
            Nat.fib (r.height + 1) + Nat.fib (r.height + 2) := by
          rw [show 1 + r.height + 2 = (r.height + 1) + 2 by omega, Nat.fib_add_two]
        omega
    · have hmax : max l.height r.height = l.height := max_eq_left (by omega)
      rw [hmax]
      have hfib_mono : Nat.fib (l.height + 1) ≤ Nat.fib (r.height + 2) :=
        Nat.fib_mono (by omega)
      have hfib_rec : Nat.fib (1 + l.height + 2) =
          Nat.fib (l.height + 1) + Nat.fib (l.height + 2) := by
        rw [show 1 + l.height + 2 = (l.height + 1) + 2 by omega, Nat.fib_add_two]
      omega

/-- Logarithmic height bound: `t.height ≤ 2 * Nat.log 2 (t.size + 1)` for every `ShapeValid`
tree. -/
theorem ShapeValid.height_le_two_mul_log {t : HullTree} (ht : t.ShapeValid) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) := by
  have hfib := ht.fib_height_le_size_add_one
  have hpow : ∀ k : ℕ, 2 ^ k ≤ Nat.fib (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Nat.fib (2 * k) ≤ Nat.fib (2 * k + 1) := Nat.fib_mono (by omega)
      have h2 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two]
      have h3 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
        rw [Nat.fib_add_two]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  by_contra hgt
  push Not at hgt
  set L := Nat.log 2 (t.size + 1)
  have h2L : 2 ^ (L + 1) ≤ Nat.fib (2 * (L + 1) + 1) := hpow (L + 1)
  have hmono : Nat.fib (2 * (L + 1) + 1) ≤ Nat.fib (t.height + 2) := Nat.fib_mono (by omega)
  have hlt : t.size + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (t.size + 1)
  omega

/-- AVL single/double rebalance restoring `ShapeValid` when heights differ by at most `2`. -/
@[expose] def balance (p : ℤ × ℤ) (l r : HullTree) : HullTree :=
  if l.height > r.height + 1 then
    match l with
    | .nil => mkNode p l r
    | .node lp _ ll lr _ _ =>
      if ll.height ≥ lr.height then
        mkNode lp ll (mkNode p lr r)
      else
        match lr with
        | .nil => mkNode lp ll (mkNode p .nil r)
        | .node lrp _ lrl lrr _ _ =>
          mkNode lrp (mkNode lp ll lrl) (mkNode p lrr r)
  else if r.height > l.height + 1 then
    match r with
    | .nil => mkNode p l r
    | .node rp _ rl rr _ _ =>
      if rr.height ≥ rl.height then
        mkNode rp (mkNode p l rl) rr
      else
        match rl with
        | .nil => mkNode rp (mkNode p l .nil) rr
        | .node rlp _ rll rlr _ _ =>
          mkNode rlp (mkNode p l rll) (mkNode rp rlr rr)
  else
    mkNode p l r

lemma toList_mkNode (p : ℤ × ℤ) (l r : HullTree) :
    (mkNode p l r).toList = l.toList ++ [p] ++ r.toList := rfl

lemma toList_balance (p : ℤ × ℤ) (l r : HullTree) :
    (balance p l r).toList = l.toList ++ [p] ++ r.toList := by
  unfold balance
  split_ifs
  · cases l with
    | nil => rfl
    | node lp _ ll lr _ _ =>
      dsimp only
      split_ifs
      · simp [toList_mkNode, toList, List.append_assoc]
      · cases lr with
        | nil => simp [toList_mkNode, toList, List.append_assoc]
        | node lrp _ lrl lrr _ _ => simp [toList_mkNode, toList, List.append_assoc]
  · cases r with
    | nil => rfl
    | node rp _ rl rr _ _ =>
      dsimp only
      split_ifs
      · simp [toList_mkNode, toList, List.append_assoc]
      · cases rl with
        | nil => simp [toList_mkNode, toList, List.append_assoc]
        | node rlp _ rll rlr _ _ => simp [toList_mkNode, toList, List.append_assoc]
  · rfl

lemma shapeValid_mkNode {p : ℤ × ℤ} {l r : HullTree} (hl : l.ShapeValid) (hr : r.ShapeValid)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    (mkNode p l r).ShapeValid :=
  ⟨hl, hr, rfl, h1, h2, rfl, rfl⟩

lemma shapeValid_and_height_balance (p : ℤ × ℤ) {l r : HullTree}
    (hl : l.ShapeValid) (hr : r.ShapeValid)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    (balance p l r).ShapeValid ∧
    max l.height r.height ≤ (balance p l r).height ∧
    (balance p l r).height ≤ 1 + max l.height r.height ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance p l r).height = 1 + max l.height r.height) := by
  unfold balance
  split_ifs with hL hR
  · cases l with
    | nil => simp at hL
    | node lp lh ll lr _ _ =>
      rcases hl with ⟨hll, hlr', hlh, h1, h2, _, _⟩
      simp only [height_node] at hL hlr hrl ⊢
      split_ifs with hge
      · refine ⟨shapeValid_mkNode hll (shapeValid_mkNode hlr' hr (by omega) (by omega))
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega),
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h1' _ => by omega⟩
      · cases lr with
        | nil => simp at hge
        | node lrp lrh lrl lrr _ _ =>
          rcases hlr' with ⟨hlrl, hlrr, hlrh, h3, h4, _, _⟩
          simp only [height_node] at hge hlh h1 h2
          refine ⟨shapeValid_mkNode
            (shapeValid_mkNode hll hlrl (by omega) (by omega))
            (shapeValid_mkNode hlrr hr (by omega) (by omega))
            (by rw [height_mkNode, height_mkNode]; omega)
            (by rw [height_mkNode, height_mkNode]; omega),
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun h1' _ => by omega⟩
  · cases r with
    | nil => simp at hR
    | node rp rh rl rr _ _ =>
      rcases hr with ⟨hrl', hrr, hrh, h1, h2, _, _⟩
      simp only [height_node] at hR hlr hrl ⊢
      split_ifs with hge
      · refine ⟨shapeValid_mkNode (shapeValid_mkNode hl hrl' (by omega) (by omega)) hrr
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega),
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun _ h2' => by omega⟩
      · cases rl with
        | nil => simp at hge
        | node rlp rlh rll rlr _ _ =>
          rcases hrl' with ⟨hrll, hrlr, hrlh, h3, h4, _, _⟩
          simp only [height_node] at hge hrh h1 h2
          refine ⟨shapeValid_mkNode
            (shapeValid_mkNode hl hrll (by omega) (by omega))
            (shapeValid_mkNode hrlr hrr (by omega) (by omega))
            (by rw [height_mkNode, height_mkNode]; omega)
            (by rw [height_mkNode, height_mkNode]; omega),
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun _ h2' => by omega⟩
  · refine ⟨shapeValid_mkNode hl hr (by omega) (by omega),
      by rw [height_mkNode]; omega, by rw [height_mkNode], fun _ _ => height_mkNode p l r⟩

/-- Join-based AVL tree concatenation `join l p r`, taking at most `|l.height - r.height| + 1`
recursive steps. -/
@[expose] def join (l : HullTree) (p : ℤ × ℤ) (r : HullTree) : HullTree :=
  if l.height > r.height + 1 then
    match l with
    | .nil => mkNode p .nil r
    | .node lp _ ll lr _ _ => balance lp ll (join lr p r)
  else if r.height > l.height + 1 then
    match r with
    | .nil => mkNode p l .nil
    | .node rp _ rl rr _ _ => balance rp (join l p rl) rr
  else
    mkNode p l r
termination_by l.size + r.size
decreasing_by
  · simp
  · simp; omega

/-- Recursive node-visit count of `join l p r`. -/
@[expose] def joinVisits (l : HullTree) (r : HullTree) : ℕ :=
  if l.height > r.height + 1 then
    match l with
    | .nil => 1
    | .node _ _ _ lr _ _ => 1 + joinVisits lr r
  else if r.height > l.height + 1 then
    match r with
    | .nil => 1
    | .node _ _ rl _ _ _ => 1 + joinVisits l rl
  else
    1
termination_by l.size + r.size
decreasing_by
  · simp
  · simp; omega

lemma toList_join (l : HullTree) (p : ℤ × ℤ) (r : HullTree) :
    (join l p r).toList = l.toList ++ [p] ++ r.toList := by
  induction hn : l.size + r.size using Nat.strong_induction_on generalizing l r with
  | ind n ih =>
    unfold join
    split_ifs with hL hR
    · cases l with
      | nil => rfl
      | node lp _ ll lr _ _ =>
        rw [toList_balance, ih (lr.size + r.size) (by simp at hn; omega) lr r rfl]
        simp [toList, List.append_assoc]
    · cases r with
      | nil => rfl
      | node rp _ rl rr _ _ =>
        rw [toList_balance, ih (l.size + rl.size) (by simp at hn; omega) l rl rfl]
        simp [toList, List.append_assoc]
    · rfl

lemma shapeValid_and_height_join {l r : HullTree} (p : ℤ × ℤ)
    (hl : l.ShapeValid) (hr : r.ShapeValid) :
    (join l p r).ShapeValid ∧
    max l.height r.height ≤ (join l p r).height ∧
    (join l p r).height ≤ 1 + max l.height r.height := by
  induction hn : l.size + r.size using Nat.strong_induction_on generalizing l r with
  | ind n ih =>
    unfold join
    split_ifs with hL hR
    · cases l with
      | nil => simp at hL
      | node lp lh ll lr _ _ =>
        rcases hl with ⟨hll, hlr, hlh, h1, h2, _, _⟩
        simp only [height_node] at hL ⊢
        obtain ⟨hjv, hjlo, hjhi⟩ := ih (lr.size + r.size) (by simp at hn; omega) hlr hr rfl
        obtain ⟨hbv, hblo, hbhi, hbeq⟩ :=
          shapeValid_and_height_balance lp hll hjv (by omega) (by omega)
        refine ⟨hbv, ?_, by omega⟩
        by_cases hbal : ll.height ≤ (lr.join p r).height + 1 ∧ (lr.join p r).height ≤ ll.height + 1
        · have := hbeq hbal.1 hbal.2; omega
        · omega
    · cases r with
      | nil => simp at hR
      | node rp rh rl rr _ _ =>
        rcases hr with ⟨hrl, hrr, hrh, h1, h2, _, _⟩
        simp only [height_node] at hR ⊢
        obtain ⟨hjv, hjlo, hjhi⟩ := ih (l.size + rl.size) (by simp at hn; omega) hl hrl rfl
        obtain ⟨hbv, hblo, hbhi, hbeq⟩ :=
          shapeValid_and_height_balance rp hjv hrr (by omega) (by omega)
        refine ⟨hbv, ?_, by omega⟩
        by_cases hbal : (l.join p rl).height ≤ rr.height + 1 ∧ rr.height ≤ (l.join p rl).height + 1
        · have := hbeq hbal.1 hbal.2; omega
        · omega
    · refine ⟨shapeValid_mkNode hl hr (by omega) (by omega),
        by rw [height_mkNode]; omega, by rw [height_mkNode]⟩

lemma joinVisits_le {l r : HullTree} (hl : l.ShapeValid) (hr : r.ShapeValid) :
    joinVisits l r ≤ (l.height - r.height) + (r.height - l.height) + 1 := by
  induction hn : l.size + r.size using Nat.strong_induction_on generalizing l r with
  | ind n ih =>
    unfold joinVisits
    split_ifs with hL hR
    · cases l with
      | nil => simp at hL
      | node _ lh ll lr _ _ =>
        rcases hl with ⟨_, hlr, hlh, h1, h2, _, _⟩
        simp only [height_node] at hL ⊢
        have hrec := ih (lr.size + r.size) (by simp at hn; omega) hlr hr rfl
        omega
    · cases r with
      | nil => simp at hR
      | node _ rh rl rr _ _ =>
        rcases hr with ⟨hrl, _, hrh, h1, h2, _, _⟩
        simp only [height_node] at hR ⊢
        have hrec := ih (l.size + rl.size) (by simp at hn; omega) hl hrl rfl
        omega
    · omega

/-- Split a `HullTree` (ordered by $x$) into all points with $x \le x_0$ (`splitLe`). -/
@[expose] def splitLe (x₀ : ℤ) : HullTree → HullTree
  | .nil => .nil
  | .node p _ l r _ _ =>
      if p.1 ≤ x₀ then join l p (splitLe x₀ r) else splitLe x₀ l

/-- Split a `HullTree` (ordered by $x$) into all points with $x \ge x_0$ (`splitGe`). -/
@[expose] def splitGe (x₀ : ℤ) : HullTree → HullTree
  | .nil => .nil
  | .node p _ l r _ _ =>
      if x₀ ≤ p.1 then join (splitGe x₀ l) p r else splitGe x₀ r

/-- Node-visit count of `splitLe x₀ t` (including `join` visits). -/
@[expose] def splitLeVisits (x₀ : ℤ) : HullTree → ℕ
  | .nil => 1
  | .node p _ l r _ _ =>
      if p.1 ≤ x₀ then 1 + splitLeVisits x₀ r + joinVisits l (splitLe x₀ r)
      else 1 + splitLeVisits x₀ l

/-- Node-visit count of `splitGe x₀ t` (including `join` visits). -/
@[expose] def splitGeVisits (x₀ : ℤ) : HullTree → ℕ
  | .nil => 1
  | .node p _ l r _ _ =>
      if x₀ ≤ p.1 then 1 + splitGeVisits x₀ l + joinVisits (splitGe x₀ l) r
      else 1 + splitGeVisits x₀ r

lemma toList_splitLe (x₀ : ℤ) {t : HullTree} (hpw : t.toList.Pairwise (fun a b => a.1 < b.1)) :
    (splitLe x₀ t).toList = t.toList.filter (fun p => decide (p.1 ≤ x₀)) := by
  induction t with
  | nil => rfl
  | node p _ l r _ _ ihl ihr =>
    simp only [toList, List.pairwise_append, List.pairwise_cons, List.mem_append,
      List.mem_singleton] at hpw
    have hpwL : l.toList.Pairwise (fun a b => a.1 < b.1) := hpw.1.1
    have hpwR : r.toList.Pairwise (fun a b => a.1 < b.1) := hpw.2.1
    have hLlt : ∀ a ∈ l.toList, a.1 < p.1 := fun a ha => hpw.1.2.2 a ha p rfl
    have hRgt : ∀ b ∈ r.toList, p.1 < b.1 := fun b hb => hpw.2.2 p (Or.inr rfl) b hb
    unfold splitLe
    split_ifs with hle
    · rw [toList_join, ihr hpwR]
      simp only [toList, List.filter_append, List.filter_cons, decide_eq_true hle, ↓reduceIte,
        List.filter_nil]
      have hfl : l.toList.filter (fun q => decide (q.1 ≤ x₀)) = l.toList :=
        List.filter_eq_self.mpr (fun a ha => decide_eq_true (by have := hLlt a ha; omega))
      rw [hfl]
    · rw [ihl hpwL]
      simp only [toList, List.filter_append, List.filter_cons,
        decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      have hfr : r.toList.filter (fun q => decide (q.1 ≤ x₀)) = [] :=
        List.filter_eq_nil_iff.mpr (fun b hb => by
          have := hRgt b hb; simp only [decide_eq_true_eq]; omega)
      rw [hfr, List.append_nil, List.append_nil]

lemma toList_splitGe (x₀ : ℤ) {t : HullTree} (hpw : t.toList.Pairwise (fun a b => a.1 < b.1)) :
    (splitGe x₀ t).toList = t.toList.filter (fun p => decide (x₀ ≤ p.1)) := by
  induction t with
  | nil => rfl
  | node p _ l r _ _ ihl ihr =>
    simp only [toList, List.pairwise_append, List.pairwise_cons, List.mem_append,
      List.mem_singleton] at hpw
    have hpwL : l.toList.Pairwise (fun a b => a.1 < b.1) := hpw.1.1
    have hpwR : r.toList.Pairwise (fun a b => a.1 < b.1) := hpw.2.1
    have hLlt : ∀ a ∈ l.toList, a.1 < p.1 := fun a ha => hpw.1.2.2 a ha p rfl
    have hRgt : ∀ b ∈ r.toList, p.1 < b.1 := fun b hb => hpw.2.2 p (Or.inr rfl) b hb
    unfold splitGe
    split_ifs with hge
    · rw [toList_join, ihl hpwL]
      simp only [toList, List.filter_append, List.filter_cons, decide_eq_true hge, ↓reduceIte,
        List.filter_nil]
      have hfr : r.toList.filter (fun q => decide (x₀ ≤ q.1)) = r.toList :=
        List.filter_eq_self.mpr (fun b hb => decide_eq_true (by have := hRgt b hb; omega))
      rw [hfr]
    · rw [ihr hpwR]
      simp only [toList, List.filter_append, List.filter_cons,
        decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      have hfl : l.toList.filter (fun q => decide (x₀ ≤ q.1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha => by
          have := hLlt a ha; simp only [decide_eq_true_eq]; omega)
      rw [hfl, List.nil_append, List.nil_append]

lemma shapeValid_and_height_splitLe (x₀ : ℤ) {t : HullTree} (ht : t.ShapeValid) :
    (splitLe x₀ t).ShapeValid ∧ (splitLe x₀ t).height ≤ t.height := by
  induction t with
  | nil => exact ⟨trivial, le_rfl⟩
  | node p h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, _, _, _, _⟩
    obtain ⟨hvl, hhl⟩ := ihl hl
    obtain ⟨hvr, hhr⟩ := ihr hr
    unfold splitLe
    simp only [height_node]
    split_ifs
    · obtain ⟨hjv, _, hjhi⟩ := shapeValid_and_height_join p hl hvr
      exact ⟨hjv, by omega⟩
    · exact ⟨hvl, by omega⟩

lemma shapeValid_and_height_splitGe (x₀ : ℤ) {t : HullTree} (ht : t.ShapeValid) :
    (splitGe x₀ t).ShapeValid ∧ (splitGe x₀ t).height ≤ t.height := by
  induction t with
  | nil => exact ⟨trivial, le_rfl⟩
  | node p h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, _, _, _, _⟩
    obtain ⟨hvl, hhl⟩ := ihl hl
    obtain ⟨hvr, hhr⟩ := ihr hr
    unfold splitGe
    simp only [height_node]
    split_ifs
    · obtain ⟨hjv, _, hjhi⟩ := shapeValid_and_height_join p hvl hr
      exact ⟨hjv, by omega⟩
    · exact ⟨hvr, by omega⟩

/-- Telescoping $O(\log n)$ worst-case visit bound for `splitLe`:
`splitLeVisits x₀ t ≤ 4 * t.height + 1 + (splitLe x₀ t).height`. -/
lemma splitLeVisits_le (x₀ : ℤ) {t : HullTree} (ht : t.ShapeValid) :
    splitLeVisits x₀ t ≤ 4 * t.height + 1 + (splitLe x₀ t).height := by
  induction t with
  | nil => simp [splitLeVisits, splitLe]
  | node p h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, h1, h2, _, _⟩
    have hL := ihl hl
    have hR := ihr hr
    obtain ⟨hvr, hhr⟩ := shapeValid_and_height_splitLe x₀ hr
    conv_lhs => unfold splitLeVisits
    conv_rhs => rw [show splitLe x₀ (HullTree.node p h l r _ _) =
      if p.1 ≤ x₀ then join l p (splitLe x₀ r) else splitLe x₀ l from rfl]
    simp only [height_node]
    split_ifs
    · have hjv := joinVisits_le hl hvr
      obtain ⟨_, hjlo, hjhi⟩ := shapeValid_and_height_join p hl hvr
      omega
    · omega

/-- Telescoping $O(\log n)$ worst-case visit bound for `splitGe`:
`splitGeVisits x₀ t ≤ 4 * t.height + 1 + (splitGe x₀ t).height`. -/
lemma splitGeVisits_le (x₀ : ℤ) {t : HullTree} (ht : t.ShapeValid) :
    splitGeVisits x₀ t ≤ 4 * t.height + 1 + (splitGe x₀ t).height := by
  induction t with
  | nil => simp [splitGeVisits, splitGe]
  | node p h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, h1, h2, _, _⟩
    have hL := ihl hl
    have hR := ihr hr
    obtain ⟨hvl, hhl⟩ := shapeValid_and_height_splitGe x₀ hl
    conv_lhs => unfold splitGeVisits
    conv_rhs => rw [show splitGe x₀ (HullTree.node p h l r _ _) =
      if x₀ ≤ p.1 then join (splitGe x₀ l) p r else splitGe x₀ r from rfl]
    simp only [height_node]
    split_ifs
    · have hjv := joinVisits_le hvl hr
      obtain ⟨_, hjlo, hjhi⟩ := shapeValid_and_height_join p hvl hr
      omega
    · omega

/-! ### Subtree `IsUpperChain` Helper Lemmas -/

lemma isUpperChain_left {p : ℤ × ℤ} {h : ℕ} {l r : HullTree} {lm rm : ℤ × ℤ}
    (hc : IsUpperChain (HullTree.node p h l r lm rm).toList) : IsUpperChain l.toList := by
  refine ⟨?_, fun i hi => ?_⟩
  · have hpw := hc.1; simp only [toList, List.pairwise_append] at hpw; exact hpw.1.1
  · have h2 := hc.2 i (by simp [toList]; omega)
    simp only [toList, List.append_assoc] at h2
    rwa [List.getElem_append_left (by omega : i < l.toList.length),
      List.getElem_append_left (by omega : i + 1 < l.toList.length),
      List.getElem_append_left (by omega : i + 2 < l.toList.length)] at h2

lemma isUpperChain_right {p : ℤ × ℤ} {h : ℕ} {l r : HullTree} {lm rm : ℤ × ℤ}
    (hc : IsUpperChain (HullTree.node p h l r lm rm).toList) : IsUpperChain r.toList := by
  refine ⟨?_, fun i hi => ?_⟩
  · have hpw := hc.1; simp only [toList, List.pairwise_append] at hpw; exact hpw.2.1
  · have h2 := hc.2 (l.toList.length + 1 + i) (by simp [toList]; omega)
    simp only [toList, List.append_assoc, List.cons_append, List.nil_append] at h2
    have hlen1 : (l.toList ++ p :: r.toList).length = l.toList.length + 1 + r.toList.length := by
      simp; omega
    have g0 : (l.toList ++ p :: r.toList)[l.toList.length + 1 + i]'(by omega) = r.toList[i] := by
      rw [List.getElem_append_right (by omega)]
      simp [show l.toList.length + 1 + i - l.toList.length = i + 1 by omega]
    have g1 : (l.toList ++ p :: r.toList)[l.toList.length + 1 + i + 1]'(by omega) =
        r.toList[i + 1] := by
      rw [List.getElem_append_right (by omega)]
      simp [show l.toList.length + 1 + i + 1 - l.toList.length = i + 2 by omega]
    have g2 : (l.toList ++ p :: r.toList)[l.toList.length + 1 + i + 2]'(by omega) =
        r.toList[i + 2] := by
      rw [List.getElem_append_right (by omega)]
      simp [show l.toList.length + 1 + i + 2 - l.toList.length = i + 3 by omega]
    simpa only [g0, g1, g2] using h2

/-! ### $O(\log n)$ Worst-Case Tangent Search on `HullTree` -/

/-- Find the tangency point from `q` (strictly left of `t`) to a non-empty `HullTree` in
$O(\log n)$ worst-case node visits using cached `leftMost?`/`rightMost?` neighbors. -/
@[expose] def tangentAux (q : ℤ × ℤ) (fallback : ℤ × ℤ) : HullTree → ℤ × ℤ
  | .nil => fallback
  | .node p _ l r _ _ =>
      match l.rightMost? with
      | some pL =>
          if cross q pL p < 0 then tangentAux q p l
          else match r.leftMost? with
            | some pR => if cross q p pR > 0 then tangentAux q p r else p
            | none => p
      | none =>
          match r.leftMost? with
          | some pR => if cross q p pR > 0 then tangentAux q p r else p
          | none => p

/-- Node-visit count of `tangentAux`. -/
@[expose] def tangentVisits (q : ℤ × ℤ) : HullTree → ℕ
  | .nil => 0
  | .node p _ l r _ _ =>
      match l.rightMost? with
      | some pL =>
          if cross q pL p < 0 then 1 + tangentVisits q l
          else match r.leftMost? with
            | some pR => if cross q p pR > 0 then 1 + tangentVisits q r else 1
            | none => 1
      | none =>
          match r.leftMost? with
          | some pR => if cross q p pR > 0 then 1 + tangentVisits q r else 1
          | none => 1

lemma tangentVisits_le_height (q : ℤ × ℤ) {t : HullTree} (ht : t.ShapeValid) :
    tangentVisits q t ≤ t.height := by
  induction t with
  | nil => simp [tangentVisits]
  | node p h l r _ _ ihl ihr =>
    rcases ht with ⟨hl, hr, hh, _, _, _, _⟩
    have hL := ihl hl
    have hR := ihr hr
    unfold tangentVisits
    simp only [height_node]
    cases l.rightMost? <;> cases r.leftMost? <;> dsimp only <;> (repeat split_ifs) <;> omega

/-- Exactness of `tangentAux`: for every non-empty `Valid` `HullTree` `t` with `q.1 < p.1` for all
`p ∈ t.toList`, `tangentAux q fallback t` returns a vertex `p* ∈ t.toList` satisfying the local
tangent optimality conditions (hence maximizing slope from `q` over points below `t.toList`). -/
theorem tangentAux_spec (q fallback : ℤ × ℤ) :
    ∀ {t : HullTree}, t.Valid → t.toList ≠ [] →
      (∀ p ∈ t.toList, q.1 < p.1) →
      ∃ k, ∃ (hk : k < t.toList.length),
        tangentAux q fallback t = t.toList[k] ∧
        (∀ (h0 : 0 < k), 0 ≤ cross q t.toList[k - 1] t.toList[k]) ∧
        (∀ (h1 : k + 1 < t.toList.length), cross q t.toList[k] t.toList[k + 1] ≤ 0) := by
  intro t
  induction t generalizing fallback with
  | nil => intro _ hne; exact absurd rfl hne
  | node p h l r lm rm ihl ihr =>
    intro ⟨hs, hc⟩ _ hqx
    rcases hs with ⟨hsl, hsr, _, _, _, _, _⟩
    have hlt_l : ∀ x ∈ l.toList, q.1 < x.1 := fun x hx => hqx x (by simp [toList, hx])
    have hlt_r : ∀ x ∈ r.toList, q.1 < x.1 := fun x hx => hqx x (by simp [toList, hx])
    have hcl : IsUpperChain l.toList := isUpperChain_left hc
    have hcr : IsUpperChain r.toList := isUpperChain_right hc
    have hrm_eq := hsl.rightMost?_eq_getLast?
    have hlm_eq := hsr.leftMost?_eq_head?
    have hLget : ∀ idx (hidx : idx < l.toList.length),
        (HullTree.node p h l r lm rm).toList[idx]'(by simp [toList]; omega) = l.toList[idx] := by
      intro idx hidx; simp only [toList, List.append_assoc]; rw [List.getElem_append_left hidx]
    have hPget : (HullTree.node p h l r lm rm).toList[l.toList.length]'(by simp [toList]) = p := by
      simp only [toList, List.append_assoc]; rw [List.getElem_append_right le_rfl]; simp
    have hRget : ∀ idx (hidx : idx < r.toList.length),
        (HullTree.node p h l r lm rm).toList[l.toList.length + 1 + idx]'(by simp [toList]; omega) =
          r.toList[idx] := by
      intro idx hidx
      simp only [toList, List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp [show l.toList.length + 1 + idx - l.toList.length = idx + 1 by omega]
    have hright_branch : ∀ pR, r.leftMost? = some pR → cross q p pR > 0 →
        ∃ k, ∃ (hk : k < (HullTree.node p h l r lm rm).toList.length),
          tangentAux q p r = (HullTree.node p h l r lm rm).toList[k] ∧
          (∀ (h0 : 0 < k), 0 ≤ cross q (HullTree.node p h l r lm rm).toList[k - 1]
            (HullTree.node p h l r lm rm).toList[k]) ∧
          (∀ (h1 : k + 1 < (HullTree.node p h l r lm rm).toList.length),
            cross q (HullTree.node p h l r lm rm).toList[k]
              (HullTree.node p h l r lm rm).toList[k + 1] ≤ 0) := by
      intro pR hpR hgt
      have hrne : r.toList ≠ [] := by
        intro hemp; rw [hemp] at hlm_eq; simp [hpR] at hlm_eq
      have hpR_eq : pR = r.toList[0]'(List.length_pos_of_ne_nil hrne) := by
        rw [hlm_eq, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (List.length_pos_of_ne_nil hrne)] at hpR
        exact (Option.some.inj hpR).symm
      obtain ⟨kr, hkr, heq_r, hl_r, hr_r⟩ := ihr p ⟨hsr, hcr⟩ hrne hlt_r
      refine ⟨l.toList.length + 1 + kr, by simp [toList]; omega, ?_, ?_, ?_⟩
      · rw [hRget kr hkr]; exact heq_r
      · intro _
        by_cases hkr0 : kr = 0
        · subst hkr0
          have hsub : l.toList.length + 1 + 0 - 1 = l.toList.length := by omega
          simp only [hsub, hPget, hRget 0 hkr]
          rw [← hpR_eq]; omega
        · have hsub : l.toList.length + 1 + kr - 1 = l.toList.length + 1 + (kr - 1) := by omega
          simp only [hsub, hRget (kr - 1) (by omega), hRget kr hkr]
          exact hl_r (by omega)
      · intro h1
        have hkr1 : kr + 1 < r.toList.length := by simp [toList] at h1; omega
        have hadd : l.toList.length + 1 + kr + 1 = l.toList.length + 1 + (kr + 1) := by omega
        simp only [hadd, hRget kr hkr, hRget (kr + 1) hkr1]
        exact hr_r hkr1
    have hstop : (∀ pL, l.rightMost? = some pL → ¬ cross q pL p < 0) →
        (∀ pR, r.leftMost? = some pR → ¬ cross q p pR > 0) →
        ∃ k, ∃ (hk : k < (HullTree.node p h l r lm rm).toList.length),
          p = (HullTree.node p h l r lm rm).toList[k] ∧
          (∀ (h0 : 0 < k), 0 ≤ cross q (HullTree.node p h l r lm rm).toList[k - 1]
            (HullTree.node p h l r lm rm).toList[k]) ∧
          (∀ (h1 : k + 1 < (HullTree.node p h l r lm rm).toList.length),
            cross q (HullTree.node p h l r lm rm).toList[k]
              (HullTree.node p h l r lm rm).toList[k + 1] ≤ 0) := by
      intro hnoL hnoR
      refine ⟨l.toList.length, by simp [toList], hPget.symm, ?_, ?_⟩
      · intro h0
        rw [hLget (l.toList.length - 1) (by omega), hPget]
        have hsome : l.rightMost? = some (l.toList[l.toList.length - 1]'(by omega)) := by
          rw [hrm_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        have := hnoL _ hsome; omega
      · intro h1
        have hrpos : 0 < r.toList.length := by simp [toList] at h1; omega
        have hr0 : (HullTree.node p h l r lm rm).toList[l.toList.length + 1]'h1 =
            r.toList[0]'hrpos := hRget 0 hrpos
        rw [hPget, hr0]
        have hsome : r.leftMost? = some (r.toList[0]'hrpos) := by
          rw [hlm_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem hrpos]
        have := hnoR _ hsome; omega
    unfold tangentAux
    cases hlrm : l.rightMost? with
    | none =>
      cases hrlm : r.leftMost? with
      | none =>
        exact hstop (fun _ h => by rw [hlrm] at h; cases h)
          (fun _ h => by rw [hrlm] at h; cases h)
      | some pR =>
        dsimp only
        split_ifs with hgt
        · exact hright_branch pR hrlm hgt
        · exact hstop (fun _ h => by rw [hlrm] at h; cases h)
            (fun _ h => by rw [hrlm] at h; cases h; exact hgt)
    | some pL =>
      dsimp only
      split_ifs with hlt
      · have hlne : l.toList ≠ [] := by
          intro hemp; rw [hemp] at hrm_eq; simp [hlrm] at hrm_eq
        have hpL_eq : pL = l.toList[l.toList.length - 1]'(by
            have := List.length_pos_of_ne_nil hlne; omega) := by
          rw [hrm_eq, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hlne; omega)] at hlrm
          exact (Option.some.inj hlrm).symm
        obtain ⟨kl, hkl, heq_l, hl_l, hr_l⟩ := ihl p ⟨hsl, hcl⟩ hlne hlt_l
        refine ⟨kl, by simp [toList]; omega, ?_, ?_, ?_⟩
        · rw [hLget kl hkl]; exact heq_l
        · intro h0
          rw [hLget (kl - 1) (by omega), hLget kl hkl]
          exact hl_l h0
        · intro h1
          by_cases hlast : kl + 1 < l.toList.length
          · rw [hLget kl hkl, hLget (kl + 1) hlast]
            exact hr_l hlast
          · have hkeq : kl = l.toList.length - 1 := by omega
            have hadd : kl + 1 = l.toList.length := by omega
            simp only [hLget kl hkl, hadd, hPget]
            have : l.toList[kl] = pL := by simp [hpL_eq, hkeq]
            rw [this]; omega
      · cases hrlm : r.leftMost? with
        | none =>
          exact hstop (fun _ h => by rw [hlrm] at h; cases h; exact hlt)
            (fun _ h => by rw [hrlm] at h; cases h)
        | some pR =>
          dsimp only
          split_ifs with hgt
          · exact hright_branch pR hrlm hgt
          · exact hstop (fun _ h => by rw [hlrm] at h; cases h; exact hlt)
              (fun _ h => by rw [hrlm] at h; cases h; exact hgt)


lemma balance_eq_ite (p : ℤ × ℤ) (l r : HullTree) :
    balance p l r =
      if l.height > r.height + 1 then
        match l with
        | .nil => mkNode p l r
        | .node lp _ ll lr _ _ =>
          if ll.height ≥ lr.height then mkNode lp ll (mkNode p lr r)
          else match lr with
            | .nil => mkNode lp ll (mkNode p .nil r)
            | .node lrp _ lrl lrr _ _ => mkNode lrp (mkNode lp ll lrl) (mkNode p lrr r)
      else if r.height > l.height + 1 then
        match r with
        | .nil => mkNode p l r
        | .node rp _ rl rr _ _ =>
          if rr.height ≥ rl.height then mkNode rp (mkNode p l rl) rr
          else match rl with
            | .nil => mkNode rp (mkNode p l .nil) rr
            | .node rlp _ rll rlr _ _ => mkNode rlp (mkNode p l rll) (mkNode rp rlr rr)
      else mkNode p l r := rfl

lemma join_eq_ite (l : HullTree) (p : ℤ × ℤ) (r : HullTree) :
    join l p r =
      if l.height > r.height + 1 then
        match l with
        | .nil => mkNode p .nil r
        | .node lp _ ll lr _ _ => balance lp ll (join lr p r)
      else if r.height > l.height + 1 then
        match r with
        | .nil => mkNode p l .nil
        | .node rp _ rl rr _ _ => balance rp (join l p rl) rr
      else mkNode p l r := by
  conv_lhs => unfold join

lemma joinVisits_eq_ite (l r : HullTree) :
    joinVisits l r =
      if l.height > r.height + 1 then
        match l with
        | .nil => 1
        | .node _ _ _ lr _ _ => 1 + joinVisits lr r
      else if r.height > l.height + 1 then
        match r with
        | .nil => 1
        | .node _ _ rl _ _ _ => 1 + joinVisits l rl
      else 1 := by
  conv_lhs => unfold joinVisits

lemma splitLe_nil (x₀ : ℤ) : splitLe x₀ .nil = .nil := rfl

lemma splitLe_node (x₀ : ℤ) (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    splitLe x₀ (.node p h l r lm rm) =
      if p.1 ≤ x₀ then join l p (splitLe x₀ r) else splitLe x₀ l := rfl

lemma splitGe_nil (x₀ : ℤ) : splitGe x₀ .nil = .nil := rfl

lemma splitGe_node (x₀ : ℤ) (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    splitGe x₀ (.node p h l r lm rm) =
      if x₀ ≤ p.1 then join (splitGe x₀ l) p r else splitGe x₀ r := rfl

lemma splitLeVisits_nil (x₀ : ℤ) : splitLeVisits x₀ .nil = 1 := rfl

lemma splitLeVisits_node (x₀ : ℤ) (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    splitLeVisits x₀ (.node p h l r lm rm) =
      if p.1 ≤ x₀ then 1 + splitLeVisits x₀ r + joinVisits l (splitLe x₀ r)
      else 1 + splitLeVisits x₀ l := rfl

lemma splitGeVisits_nil (x₀ : ℤ) : splitGeVisits x₀ .nil = 1 := rfl

lemma splitGeVisits_node (x₀ : ℤ) (p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    splitGeVisits x₀ (.node p h l r lm rm) =
      if x₀ ≤ p.1 then 1 + splitGeVisits x₀ l + joinVisits (splitGe x₀ l) r
      else 1 + splitGeVisits x₀ r := rfl

lemma tangentAux_nil (q fallback : ℤ × ℤ) : tangentAux q fallback .nil = fallback := rfl

lemma tangentAux_node (q fallback p : ℤ × ℤ) (h : ℕ) (l r : HullTree) (lm rm : ℤ × ℤ) :
    tangentAux q fallback (.node p h l r lm rm) =
      match l.rightMost? with
      | some pL =>
          if cross q pL p < 0 then tangentAux q p l
          else match r.leftMost? with
            | some pR => if cross q p pR > 0 then tangentAux q p r else p
            | none => p
      | none =>
          match r.leftMost? with
          | some pR => if cross q p pR > 0 then tangentAux q p r else p
          | none => p := rfl

end HullTree

end

end Papers.arxiv_2510_16454
