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

public import Papers.arxiv_2510_16454.HullBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lazy Range-Add Count Tree (`LazyCountTree`) and $x$-Only Upper Hull Tree (`KeyHullTree`)

This module implements the two core building blocks of Section 5.4 (`main.tex:476-505`) of
Kucherov and Nekrich (`arXiv:2510.16454`):

1. **`LazyCountTree`** ($\mathcal{T}_c$): an implicit-key height-balanced AVL tree with lazy
   additive tags supporting `lookup`, `rangeAdd` (adding `+1` to an arbitrary index interval
   `[lo..hi]`), and `append` (extending on the right), all in $O(\log n)$ worst-case atomic steps.
2. **`KeyHullTree`**: an $x$-coordinate-only persistent AVL upper-hull tree storing only point
   indices $k \in \mathbb{N}$ (no $y$-coordinates!), querying $y$-coordinates via an arbitrary
   costed oracle `yOf : ℕ → ℤ × ℕ` (instantiated with `LazyCountTree.lookup`). Its `eval f`
   homomorphism maps directly onto `HullTree`, inheriting the exact Overmars–van Leeuwen
   correctness of `HullTree.bridge`, `HullTree.merge`, and `HullTree.tangentAux` while proving
   $O(\log^2 n)$ worst-case time for `merge` and `tangent` under an $O(\log n)$-time `yOf` oracle.

## Main definitions

* `Papers.«arxiv-2510.16454».LazyCountTree`: lazy range-add implicit-key AVL tree $\mathcal{T}_c$.
* `Papers.«arxiv-2510.16454».LazyCountTree.lookup`, `rangeAdd`, `append`: $O(\log n)$ operations.
* `Papers.«arxiv-2510.16454».KeyHullTree`: $x$-only persistent AVL upper hull tree.
* `Papers.«arxiv-2510.16454».KeyHullTree.eval`: evaluation homomorphism `KeyHullTree → HullTree`.
* `Papers.«arxiv-2510.16454».KeyHullTree.merge`, `tangent`: oracle-backed $O(\log^2 n)$ hull
  merge and tangent search.

## Main results

* `Papers.«arxiv-2510.16454».LazyCountTree.lookup_spec`, `rangeAdd_spec`, `append_spec`: exact
  correctness and $O(\log n)$ worst-case step bounds for $\mathcal{T}_c$.
* `Papers.«arxiv-2510.16454».KeyHullTree.merge_spec`, `tangent_spec`: exact homomorphism to
  `HullTree.merge` / `HullTree.tangentAux` with explicit $O(\log n \cdot \mathrm{cost}_y)$ step
  bounds.
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Part 1: Lazy Range-Add Implicit-Key AVL Tree (`LazyCountTree`, $\mathcal{T}_c$) -/

/-- Implicit-key AVL tree with lazy additive tags storing a dynamic sequence of integer values
`c[1..R]` (0-indexed). -/
inductive LazyCountTree where
  | nil : LazyCountTree
  | node (val lazyAdd : ℤ) (h sz : ℕ) (l r : LazyCountTree) : LazyCountTree

namespace LazyCountTree

/-- Cached AVL height of a `LazyCountTree`. -/
@[expose] def height : LazyCountTree → ℕ
  | nil => 0
  | node _ _ h _ _ _ => h

/-- Cached node count of a `LazyCountTree`. -/
@[expose] def size : LazyCountTree → ℕ
  | nil => 0
  | node _ _ _ sz _ _ => sz

lemma height_nil : height nil = 0 := rfl
lemma height_node (v d : ℤ) (h sz : ℕ) (l r : LazyCountTree) :
    height (node v d h sz l r) = h := rfl
lemma size_nil : size nil = 0 := rfl
lemma size_node (v d : ℤ) (h sz : ℕ) (l r : LazyCountTree) :
    size (node v d h sz l r) = sz := rfl

/-- Add `δ` lazily to every element in `t` in $O(1)$ time. -/
@[expose] def addTag (δ : ℤ) : LazyCountTree → LazyCountTree
  | nil => nil
  | node v tag h sz l r => node v (tag + δ) h sz l r

lemma height_addTag (δ : ℤ) : ∀ t : LazyCountTree, (t.addTag δ).height = t.height
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

lemma size_addTag (δ : ℤ) : ∀ t : LazyCountTree, (t.addTag δ).size = t.size
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

/-- Sequence of values represented by `t` under accumulated ancestor tag `acc`. -/
@[expose] def toList (acc : ℤ) : LazyCountTree → List ℤ
  | nil => []
  | node v tag _ _ l r => l.toList (acc + tag) ++ (v + acc + tag) :: r.toList (acc + tag)

lemma toList_addTag (δ acc : ℤ) : ∀ t : LazyCountTree,
    (t.addTag δ).toList acc = t.toList (acc + δ)
  | nil => rfl
  | node v tag h sz l r => by
    simp only [addTag, toList]
    have h1 : acc + (tag + δ) = acc + δ + tag := by ring
    have h2 : v + acc + (tag + δ) = v + (acc + δ) + tag := by ring
    rw [h1, h2]

lemma toList_acc_add (a b : ℤ) : ∀ t : LazyCountTree,
    t.toList (a + b) = (t.toList a).map (· + b)
  | nil => rfl
  | node v tag _ _ l r => by
    simp only [toList, List.map_append, List.map_cons]
    have h1 : a + b + tag = (a + tag) + b := by ring
    have h2 : v + (a + b) + tag = (v + a + tag) + b := by ring
    rw [h1, h2, toList_acc_add (a + tag) b l, toList_acc_add (a + tag) b r]

/-- Smart node constructor with `lazyAdd = 0`. -/
@[expose] def mkNode (v : ℤ) (l r : LazyCountTree) : LazyCountTree :=
  node v 0 (max l.height r.height + 1) (l.size + r.size + 1) l r

lemma height_mkNode (v : ℤ) (l r : LazyCountTree) :
    (mkNode v l r).height = max l.height r.height + 1 := rfl

lemma size_mkNode (v : ℤ) (l r : LazyCountTree) :
    (mkNode v l r).size = l.size + r.size + 1 := rfl

lemma toList_mkNode (v acc : ℤ) (l r : LazyCountTree) :
    (mkNode v l r).toList acc = l.toList acc ++ (v + acc) :: r.toList acc := by
  simp [mkNode, toList]

/-- Single-element `LazyCountTree`. -/
@[expose] def singleton (v : ℤ) : LazyCountTree := mkNode v nil nil

lemma toList_nil (acc : ℤ) : toList acc nil = [] := rfl

lemma toList_singleton (acc v : ℤ) : (singleton v).toList acc = [v + acc] := by
  simp [singleton, toList_mkNode, toList]

/-- AVL shape invariant for `LazyCountTree`. -/
@[expose] def ShapeValid : LazyCountTree → Prop
  | nil => True
  | node _ _ h sz l r =>
    ShapeValid l ∧ ShapeValid r ∧
    h = max l.height r.height + 1 ∧
    l.height ≤ r.height + 1 ∧
    r.height ≤ l.height + 1 ∧
    sz = l.size + r.size + 1

lemma shapeValid_addTag (δ : ℤ) : ∀ {t : LazyCountTree}, ShapeValid t → ShapeValid (t.addTag δ)
  | nil, _ => trivial
  | node _ _ _ _ _ _, ⟨hl, hr, hh, h1, h2, hsz⟩ => ⟨hl, hr, hh, h1, h2, hsz⟩

lemma shapeValid_mkNode {v : ℤ} {l r : LazyCountTree} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    ShapeValid (mkNode v l r) :=
  ⟨hl, hr, rfl, h1, h2, rfl⟩

lemma ShapeValid.size_eq_length (acc : ℤ) : ∀ {t : LazyCountTree}, ShapeValid t →
    t.size = (t.toList acc).length
  | nil, _ => rfl
  | node _ tag _ _ l r, ⟨hl, hr, _, _, _, hsz⟩ => by
    rw [size_node, hsz, toList, List.length_append, List.length_cons,
      hl.size_eq_length (acc + tag), hr.size_eq_length (acc + tag)]
    omega

lemma ShapeValid.two_pow_half_height_le : ∀ {t : LazyCountTree}, ShapeValid t →
    2 ^ (t.height / 2) ≤ t.size + 1
  | nil, _ => by simp [height_nil, size_nil]
  | node _ _ h sz l r, ⟨hl, hr, hh, h1, h2, hsz⟩ => by
    rw [height_node, size_node, hh, hsz]
    set k := (max l.height r.height + 1) / 2
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · have ihl := hl.two_pow_half_height_le
      have ihr := hr.two_pow_half_height_le
      have hp1 : 2 ^ (k - 1) ≤ l.size + 1 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihl
      have hp2 : 2 ^ (k - 1) ≤ r.size + 1 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihr
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega

lemma ShapeValid.height_le_two_mul_log {t : LazyCountTree} (hV : ShapeValid t) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) hV.two_pow_half_height_le
  omega

/-- $O(1)$ AVL rebalance for `LazyCountTree`, pushing lazy tags down before any rotation so
`toList 0` is identically preserved. -/
@[expose] def balance (v : ℤ) (l r : LazyCountTree) : LazyCountTree :=
  if l.height > r.height + 1 then
    match l with
    | nil => mkNode v nil r
    | node lv ltag _ _ ll lr =>
      let lv' := lv + ltag
      let ll' := ll.addTag ltag
      let lr' := lr.addTag ltag
      if ll'.height ≥ lr'.height then
        mkNode lv' ll' (mkNode v lr' r)
      else
        match lr' with
        | nil => mkNode lv' ll' (mkNode v nil r)
        | node lrv lrtag _ _ lrl lrr =>
          mkNode (lrv + lrtag) (mkNode lv' ll' (lrl.addTag lrtag))
            (mkNode v (lrr.addTag lrtag) r)
  else if r.height > l.height + 1 then
    match r with
    | nil => mkNode v l nil
    | node rv rtag _ _ rl rr =>
      let rv' := rv + rtag
      let rl' := rl.addTag rtag
      let rr' := rr.addTag rtag
      if rr'.height ≥ rl'.height then
        mkNode rv' (mkNode v l rl') rr'
      else
        match rl' with
        | nil => mkNode rv' (mkNode v l nil) rr'
        | node rlv rltag _ _ rll rlr =>
          mkNode (rlv + rltag) (mkNode v l (rll.addTag rltag))
            (mkNode rv' (rlr.addTag rltag) rr')
  else
    mkNode v l r

lemma balance_spec (v : ℤ) {l r : LazyCountTree} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 2) :
    ShapeValid (balance v l r) ∧
    (balance v l r).toList 0 = l.toList 0 ++ v :: r.toList 0 ∧
    max l.height r.height ≤ (balance v l r).height ∧
    (balance v l r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance v l r).height = max l.height r.height + 1) := by
  dsimp only [balance]
  by_cases hlbig : l.height > r.height + 1
  · simp only [hlbig, ↓reduceIte]
    cases l with
    | nil => rw [height_nil] at hlbig; omega
    | node lv ltag lh lsz ll lr =>
      rcases hl with ⟨hll, hlr, hlh, hll1, hlr1, _⟩
      simp only [height_node] at hlbig h1 h2 ⊢
      have hll' := shapeValid_addTag ltag hll
      have hlr' := shapeValid_addTag ltag hlr
      have hhll' : (ll.addTag ltag).height = ll.height := height_addTag ltag ll
      have hhlr' : (lr.addTag ltag).height = lr.height := height_addTag ltag lr
      by_cases hllge : (ll.addTag ltag).height ≥ (lr.addTag ltag).height
      · simp only [hllge, ↓reduceIte]
        have hR := shapeValid_mkNode (v := v) hlr' hr (by omega) (by omega)
        have htop := shapeValid_mkNode (v := lv + ltag) hll' hR
          (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
        refine ⟨htop, ?_, by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
        simp only [toList_mkNode, toList, toList_addTag, zero_add, add_zero, List.append_assoc,
          List.cons_append]
      · simp only [hllge, ↓reduceIte]
        cases hlr_eq : lr.addTag ltag with
        | nil => rw [hlr_eq, height_nil] at hllge; omega
        | node lrv lrtag lrh lrsz lrl lrr =>
          rw [hlr_eq] at hlr' hhlr' hllge
          rcases hlr' with ⟨hlrl, hlrr, hlrh, _, _, _⟩
          rw [height_node] at hhlr' hllge
          have hL := shapeValid_mkNode (v := lv + ltag) hll' (shapeValid_addTag lrtag hlrl)
            (by rw [height_addTag, height_addTag]; omega)
            (by rw [height_addTag, height_addTag]; omega)
          have hR := shapeValid_mkNode (v := v) (shapeValid_addTag lrtag hlrr) hr
            (by rw [height_addTag]; omega) (by rw [height_addTag]; omega)
          have htop := shapeValid_mkNode (v := lrv + lrtag) hL hR
            (by rw [height_mkNode, height_mkNode, height_addTag, height_addTag]; omega)
            (by rw [height_mkNode, height_mkNode, height_addTag, height_addTag]; omega)
          refine ⟨htop, ?_,
            by simp only [height_mkNode, height_addTag]; omega,
            by simp only [height_mkNode, height_addTag]; omega,
            fun h _ => by omega⟩
          have hlr_to : lr.toList ltag =
              lrl.toList lrtag ++ (lrv + lrtag) :: lrr.toList lrtag := by
            simpa [toList_addTag, toList] using congrArg (toList 0) hlr_eq
          simp only [toList_mkNode, toList, toList_addTag, zero_add, add_zero, hlr_to,
            List.append_assoc, List.cons_append]
  · simp only [hlbig, ↓reduceIte]
    by_cases hrbig : r.height > l.height + 1
    · simp only [hrbig, ↓reduceIte]
      cases r with
      | nil => rw [height_nil] at hrbig; omega
      | node rv rtag rh rsz rl rr =>
        rcases hr with ⟨hrl, hrr, hrh, hrl1, hrr1, _⟩
        simp only [height_node] at hlbig hrbig h1 h2 ⊢
        have hrl' := shapeValid_addTag rtag hrl
        have hrr' := shapeValid_addTag rtag hrr
        have hhrl' : (rl.addTag rtag).height = rl.height := height_addTag rtag rl
        have hhrr' : (rr.addTag rtag).height = rr.height := height_addTag rtag rr
        by_cases hrrge : (rr.addTag rtag).height ≥ (rl.addTag rtag).height
        · simp only [hrrge, ↓reduceIte]
          have hL := shapeValid_mkNode (v := v) hl hrl' (by omega) (by omega)
          have htop := shapeValid_mkNode (v := rv + rtag) hL hrr'
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
          refine ⟨htop, ?_, by rw [height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
          simp only [toList_mkNode, toList, toList_addTag, zero_add, add_zero, List.append_assoc,
            List.cons_append]
        · simp only [hrrge, ↓reduceIte]
          cases hrl_eq : rl.addTag rtag with
          | nil => rw [hrl_eq, height_nil] at hrrge; omega
          | node rlv rltag rlh rlsz rll rlr =>
            rw [hrl_eq] at hrl' hhrl' hrrge
            rcases hrl' with ⟨hrll, hrlr, hrlh, _, _, _⟩
            rw [height_node] at hhrl' hrrge
            have hL := shapeValid_mkNode (v := v) hl (shapeValid_addTag rltag hrll)
              (by rw [height_addTag]; omega) (by rw [height_addTag]; omega)
            have hR := shapeValid_mkNode (v := rv + rtag) (shapeValid_addTag rltag hrlr) hrr'
              (by rw [height_addTag, height_addTag]; omega)
              (by rw [height_addTag, height_addTag]; omega)
            have htop := shapeValid_mkNode (v := rlv + rltag) hL hR
              (by rw [height_mkNode, height_mkNode, height_addTag, height_addTag]; omega)
              (by rw [height_mkNode, height_mkNode, height_addTag, height_addTag]; omega)
            refine ⟨htop, ?_,
              by simp only [height_mkNode, height_addTag]; omega,
              by simp only [height_mkNode, height_addTag]; omega,
              fun _ h => by omega⟩
            have hrl_to : rl.toList rtag =
                rll.toList rltag ++ (rlv + rltag) :: rlr.toList rltag := by
              simpa [toList_addTag, toList] using congrArg (toList 0) hrl_eq
            simp only [toList_mkNode, toList, toList_addTag, zero_add, add_zero, hrl_to,
              List.append_assoc, List.cons_append]
    · simp only [hrbig, ↓reduceIte]
      exact ⟨shapeValid_mkNode hl hr (by omega) (by omega), by simp [toList_mkNode],
        by rw [height_mkNode]; omega, by rw [height_mkNode], fun _ _ => rfl⟩

/-- $O(\log n)$ point lookup at 0-based index `k` under accumulated ancestor tag `acc`. -/
@[expose] def lookup (acc : ℤ) : LazyCountTree → ℕ → ℤ × ℕ
  | nil, _ => (0, 1)
  | node v tag _ _ l r, k =>
    let acc' := acc + tag
    if k < l.size then
      let (res, st) := lookup acc' l k
      (res, st + 1)
    else if k = l.size then
      (v + acc', 1)
    else
      let (res, st) := lookup acc' r (k - l.size - 1)
      (res, st + 1)

lemma lookup_spec : ∀ {t : LazyCountTree}, ShapeValid t → ∀ (acc : ℤ) {k : ℕ}
    (hk : k < (t.toList acc).length),
    let (res, st) := t.lookup acc k
    res = (t.toList acc)[k]'hk ∧ st ≤ t.height + 1
  | nil, _, _, _, hk => by simp [toList] at hk
  | node v tag h sz l r, ⟨hl, hr, hh, _, _, _⟩, acc, k, hk => by
    have hlsz := hl.size_eq_length (acc + tag)
    dsimp only [lookup]
    by_cases hlt : k < l.size
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      have hkL : k < (l.toList (acc + tag)).length := hlsz ▸ hlt
      have ih := lookup_spec hl (acc + tag) hkL
      rcases hl_eq : l.lookup (acc + tag) k with ⟨res, st⟩
      rw [hl_eq] at ih; dsimp only at ih ⊢
      refine ⟨?_, by rw [height_node, hh]; omega⟩
      rw [ih.1]; simp only [toList, List.getElem_append_left hkL]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
      by_cases heq : k = l.size
      · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        simp only [toList]
        rw [List.getElem_append_right (by omega)]
        simp only [show k - (l.toList (acc + tag)).length = 0 by omega, List.getElem_cons_zero]
        ring
      · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
        have hkR : k - l.size - 1 < (r.toList (acc + tag)).length := by
          simp only [toList, List.length_append, List.length_cons] at hk; omega
        have ih := lookup_spec hr (acc + tag) hkR
        rcases hr_eq : r.lookup (acc + tag) (k - l.size - 1) with ⟨res, st⟩
        rw [hr_eq] at ih; dsimp only at ih ⊢
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        rw [ih.1]; simp only [toList]
        rw [List.getElem_append_right (by omega)]
        have hpos : k - (l.toList (acc + tag)).length = (k - l.size - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]

/-- $O(\log n)$ worst-case lazy range-add: adds `+1` to every 0-based index in `[lo..hi]`.
Preserves exact tree height and shape (`height` and `size` unchanged). -/
@[expose] def rangeAdd : LazyCountTree → ℕ → ℕ → LazyCountTree × ℕ
  | nil, _, _ => (nil, 1)
  | node v tag h sz l r, lo, hi =>
    if hi < lo || sz ≤ lo then
      (node v tag h sz l r, 1)
    else if lo == 0 && sz - 1 ≤ hi then
      (node v (tag + 1) h sz l r, 1)
    else
      let (l', stL) := if lo < l.size then rangeAdd l lo (min hi (l.size - 1)) else (l, 0)
      let v' := if lo ≤ l.size && l.size ≤ hi then v + 1 else v
      let (r', stR) :=
        if l.size < hi then rangeAdd r (lo - (l.size + 1)) (hi - (l.size + 1)) else (r, 0)
      (node v' tag h sz l' r', stL + stR + 1)

private lemma rangeAdd_full_steps {t : LazyCountTree} {lo hi : ℕ}
    (h0 : lo = 0) (hhi : t.size - 1 ≤ hi) : (t.rangeAdd lo hi).2 ≤ 1 := by
  cases t with
  | nil => simp [rangeAdd]
  | node v tag h sz l r =>
    rw [size_node] at hhi
    subst h0
    dsimp only [rangeAdd]
    by_cases h1 : (hi < 0 || sz ≤ 0) = true
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      have h2 : (0 == 0 && sz - 1 ≤ hi) = true := by simp [hhi]
      rw [ite_eq_left_iff.mpr fun h => absurd h2 h]

/-- Clean non-dependent specification of `rangeAdd` via `List.mapIdx`. -/
lemma rangeAdd_spec : ∀ {t : LazyCountTree}, ShapeValid t → ∀ (lo hi : ℕ),
    let (t', st) := t.rangeAdd lo hi
    ShapeValid t' ∧
    t'.height = t.height ∧
    t'.size = t.size ∧
    (∀ acc : ℤ, t'.toList acc =
      (t.toList acc).mapIdx fun j x => x + if lo ≤ j ∧ j ≤ hi then 1 else 0) ∧
    (lo = 0 ∨ t.size - 1 ≤ hi → st ≤ 2 * t.height + 1) ∧
    st ≤ 4 * t.height + 1
  | nil, _, lo, hi => by simp [rangeAdd, toList, height_nil, ShapeValid]
  | node v tag h sz l r, ⟨hl, hr, hh, h1, h2, hsz⟩, lo, hi => by
    dsimp only [rangeAdd]
    by_cases hbad : hi < lo ∨ sz ≤ lo
    · have hbb : (hi < lo || sz ≤ lo) = true := by simp [hbad]
      rw [ite_eq_left_iff.mpr fun h => absurd hbb h]
      refine ⟨⟨hl, hr, hh, h1, h2, hsz⟩, rfl, rfl, fun acc => ?_,
        fun _ => by rw [height_node, hh]; omega, by rw [height_node, hh]; omega⟩
      have hlen : ((node v tag h sz l r).toList acc).length = sz := by
        rw [← ShapeValid.size_eq_length acc (t := node v tag h sz l r) ⟨hl, hr, hh, h1, h2, hsz⟩,
          size_node]
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      rw [List.getElem_mapIdx]
      have hj_lt : j < sz := by simp only [List.length_mapIdx] at hj2; omega
      have hnot : ¬ (lo ≤ j ∧ j ≤ hi) := by omega
      simp [hnot]
    · have hbb : ¬ ((hi < lo || sz ≤ lo) = true) := by simp [hbad]
      rw [ite_eq_right_iff.mpr fun h => absurd h hbb]
      by_cases hfull : lo = 0 ∧ sz - 1 ≤ hi
      · have hfb : (lo == 0 && sz - 1 ≤ hi) = true := by simp [hfull]
        rw [ite_eq_left_iff.mpr fun h => absurd hfb h]
        refine ⟨⟨hl, hr, hh, h1, h2, hsz⟩, rfl, rfl, fun acc => ?_,
          fun _ => by rw [height_node, hh]; omega, by rw [height_node, hh]; omega⟩
        have hlen : ((node v tag h sz l r).toList acc).length = sz := by
          rw [← ShapeValid.size_eq_length acc (t := node v tag h sz l r) ⟨hl, hr, hh, h1, h2, hsz⟩,
            size_node]
        have hshift : (node v (tag + 1) h sz l r).toList acc =
            ((node v tag h sz l r).toList acc).map (· + 1) := by
          have h1' : (node v (tag + 1) h sz l r).toList acc =
              ((node v tag h sz l r).addTag 1).toList acc := rfl
          rw [h1', toList_addTag, toList_acc_add]
        rw [hshift]
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        rw [List.getElem_map, List.getElem_mapIdx]
        have hin : lo ≤ j ∧ j ≤ hi := by simp at hj1; omega
        simp [hin]
      · have hfb : ¬ ((lo == 0 && sz - 1 ≤ hi) = true) := by
          intro h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; exact hfull h
        rw [ite_eq_right_iff.mpr fun h => absurd h hfb]
        dsimp only
        have ihL := rangeAdd_spec hl lo (min hi (l.size - 1))
        rcases hL : l.rangeAdd lo (min hi (l.size - 1)) with ⟨l0, stL0⟩
        rw [hL] at ihL; dsimp only at ihL
        have ihR := rangeAdd_spec hr (lo - (l.size + 1)) (hi - (l.size + 1))
        rcases hR : r.rangeAdd (lo - (l.size + 1)) (hi - (l.size + 1)) with ⟨r0, stR0⟩
        rw [hR] at ihR; dsimp only at ihR
        set l' := if lo < l.size then l0 else l
        set stL := if lo < l.size then stL0 else 0
        set v' := if (lo ≤ l.size && l.size ≤ hi) = true then v + 1 else v
        set r' := if l.size < hi then r0 else r
        set stR := if l.size < hi then stR0 else 0
        have hpairL : (if lo < l.size then (l0, stL0) else (l, 0)) = (l', stL) := by
          by_cases hc : lo < l.size <;> simp [hc, l', stL]
        have hpairR : (if l.size < hi then (r0, stR0) else (r, 0)) = (r', stR) := by
          by_cases hc : l.size < hi <;> simp [hc, r', stR]
        rw [hpairL, hpairR]; dsimp only
        have hl'V : ShapeValid l' ∧ l'.height = l.height ∧ l'.size = l.size := by
          by_cases hc : lo < l.size <;> simp [hc, l', hl, ihL.1, ihL.2.1, ihL.2.2.1]
        have hr'V : ShapeValid r' ∧ r'.height = r.height ∧ r'.size = r.size := by
          by_cases hc : l.size < hi <;> simp [hc, r', hr, ihR.1, ihR.2.1, ihR.2.2.1]
        refine ⟨⟨hl'V.1, hr'V.1, by rw [hl'V.2.1, hr'V.2.1]; exact hh,
            by rw [hl'V.2.1, hr'V.2.1]; exact h1, by rw [hl'V.2.1, hr'V.2.1]; exact h2,
            by rw [hl'V.2.2, hr'V.2.2]; exact hsz⟩,
          rfl, rfl, fun acc => ?_, fun hedge => ?_, ?_⟩
        · have hlsz := hl.size_eq_length (acc + tag)
          have hl'to : l'.toList (acc + tag) =
              (l.toList (acc + tag)).mapIdx fun j x => x + if lo ≤ j ∧ j ≤ hi then 1 else 0 := by
            by_cases hc : lo < l.size
            · simp only [l', hc, ↓reduceIte, ihL.2.2.2.1 (acc + tag)]
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              rw [List.getElem_mapIdx, List.getElem_mapIdx]
              have hjlt : j < l.size := by simp at hj1; omega
              have hiff : (lo ≤ j ∧ j ≤ min hi (l.size - 1)) ↔ (lo ≤ j ∧ j ≤ hi) := by omega
              rw [if_congr hiff rfl rfl]
            · simp only [l', hc, ↓reduceIte]
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              rw [List.getElem_mapIdx]
              have hnot : ¬ (lo ≤ j ∧ j ≤ hi) := by omega
              simp only [hnot, ↓reduceIte, add_zero]
          have hr'to : r'.toList (acc + tag) =
              (r.toList (acc + tag)).mapIdx fun j x =>
                x + if lo ≤ j + l.size + 1 ∧ j + l.size + 1 ≤ hi then 1 else 0 := by
            by_cases hc : l.size < hi
            · simp only [r', hc, ↓reduceIte, ihR.2.2.2.1 (acc + tag)]
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              rw [List.getElem_mapIdx, List.getElem_mapIdx]
              have hiff : (lo - (l.size + 1) ≤ j ∧ j ≤ hi - (l.size + 1)) ↔
                  (lo ≤ j + l.size + 1 ∧ j + l.size + 1 ≤ hi) := by omega
              rw [if_congr hiff rfl rfl]
            · simp only [r', hc, ↓reduceIte]
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              rw [List.getElem_mapIdx]
              have hnot : ¬ (lo ≤ j + l.size + 1 ∧ j + l.size + 1 ≤ hi) := by omega
              simp only [hnot, ↓reduceIte, add_zero]
          have hlen_l' : (l'.toList (acc + tag)).length = (l.toList (acc + tag)).length := by
            rw [hl'to, List.length_mapIdx]
          have hlen_r' : (r'.toList (acc + tag)).length = (r.toList (acc + tag)).length := by
            rw [hr'to, List.length_mapIdx]
          refine List.ext_getElem (by simp [toList, hlen_l', hlen_r']) fun j hj1 hj2 => ?_
          rw [List.getElem_mapIdx]
          simp only [toList]
          by_cases hjl : j < (l.toList (acc + tag)).length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hjl]
            simp only [hl'to, List.getElem_mapIdx]
          · by_cases hjeq : j = (l.toList (acc + tag)).length
            · subst hjeq
              rw [List.getElem_append_right (by omega), List.getElem_append_right le_rfl]
              simp only [hlen_l', Nat.sub_self, List.getElem_cons_zero]
              rw [← hlsz]
              dsimp only [v']
              by_cases hmid : lo ≤ l.size ∧ l.size ≤ hi
              · have hmb : (decide (lo ≤ l.size) && decide (l.size ≤ hi)) = true := by simp [hmid]
                rw [ite_eq_left_iff.mpr (fun h => absurd hmb h),
                  ite_eq_left_iff.mpr (fun h => absurd hmid h)]; ring
              · have hmb : ¬ ((decide (lo ≤ l.size) && decide (l.size ≤ hi)) = true) := by
                  simp [hmid]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hmb),
                  ite_eq_right_iff.mpr (fun h => absurd h hmid)]; ring
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
                (by omega : j - (l.toList (acc + tag)).length ≠ 0)
              simp only [hlen_l', hm, List.getElem_cons_succ, hr'to, List.getElem_mapIdx]
              have hidx : m + l.size + 1 = j := by omega
              rw [hidx]
        · rcases hedge with rfl | hhi_big
          · by_cases hlt : l.size < hi
            · have hstL1 : stL ≤ 1 := by
                by_cases h0 : 0 < l.size
                · simp only [stL, h0, ↓reduceIte]
                  have := rangeAdd_full_steps (t := l) rfl
                    (by omega : l.size - 1 ≤ min hi (l.size - 1))
                  rw [hL] at this; exact this
                · simp [stL, h0]
              have hstR1 : stR ≤ 2 * r.height + 1 := by
                simp only [stR, hlt, ↓reduceIte]
                exact ihR.2.2.2.2.1 (Or.inl (by omega))
              rw [height_node, hh]; omega
            · have hstR0 : stR = 0 := by simp [stR, hlt]
              have hstL1 : stL ≤ 2 * l.height + 1 := by
                by_cases h0 : 0 < l.size
                · simp only [stL, h0, ↓reduceIte]; exact ihL.2.2.2.2.1 (Or.inl rfl)
                · simp [stL, h0]
              rw [height_node, hh]; omega
          · rw [size_node] at hhi_big
            by_cases hlt : lo < l.size
            · have hstR1 : stR ≤ 1 := by
                by_cases hgt : l.size < hi
                · simp only [stR, hgt, ↓reduceIte]
                  have := rangeAdd_full_steps (t := r) (lo := lo - (l.size + 1))
                    (hi := hi - (l.size + 1)) (by omega) (by omega)
                  rw [hR] at this; exact this
                · simp [stR, hgt]
              have hstL1 : stL ≤ 2 * l.height + 1 := by
                simp only [stL, hlt, ↓reduceIte]
                exact ihL.2.2.2.2.1 (Or.inr (by omega))
              rw [height_node, hh]; omega
            · have hstL0 : stL = 0 := by simp [stL, hlt]
              have hstR1 : stR ≤ 2 * r.height + 1 := by
                by_cases hgt : l.size < hi
                · simp only [stR, hgt, ↓reduceIte]; exact ihR.2.2.2.2.1 (Or.inr (by omega))
                · simp [stR, hgt]
              rw [height_node, hh]; omega
        · by_cases hsplit : lo < l.size ∧ l.size < hi
          · have hstL1 : stL ≤ 2 * l.height + 1 := by
              simp only [stL, hsplit.1, ↓reduceIte]; exact ihL.2.2.2.2.1 (Or.inr (by omega))
            have hstR1 : stR ≤ 2 * r.height + 1 := by
              simp only [stR, hsplit.2, ↓reduceIte]; exact ihR.2.2.2.2.1 (Or.inl (by omega))
            rw [height_node, hh]; omega
          · by_cases hL1 : lo < l.size
            · have hR0 : ¬ (l.size < hi) := fun h => hsplit ⟨hL1, h⟩
              have hstR0 : stR = 0 := by simp [stR, hR0]
              have hstL1 : stL ≤ 4 * l.height + 1 := by
                simp only [stL, hL1, ↓reduceIte]; exact ihL.2.2.2.2.2
              rw [height_node, hh]; omega
            · have hstL0 : stL = 0 := by simp [stL, hL1]
              have hstR1 : stR ≤ 4 * r.height + 1 := by
                by_cases hR1 : l.size < hi
                · simp only [stR, hR1, ↓reduceIte]; exact ihR.2.2.2.2.2
                · simp [stR, hR1]
              rw [height_node, hh]; omega

/-- Structural node count (for termination of `append` without relying on the stored `sz` field). -/
@[expose] def realSize : LazyCountTree → ℕ
  | nil => 0
  | node _ _ _ _ l r => l.realSize + r.realSize + 1

private lemma realSize_addTag (δ : ℤ) : ∀ t : LazyCountTree, (t.addTag δ).realSize = t.realSize
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

/-- $O(\log n)$ worst-case right-end append to `LazyCountTree`. -/
@[expose] def append : LazyCountTree → ℤ → LazyCountTree × ℕ
  | nil, x => (singleton x, 1)
  | node v tag _ _ l r, x =>
    let l' := l.addTag tag
    let (r', st) := append (r.addTag tag) x
    (balance (v + tag) l' r', st + 2)
termination_by t _ => t.realSize
decreasing_by
  simp [realSize, realSize_addTag]

lemma append_spec : ∀ {t : LazyCountTree}, ShapeValid t → ∀ (x : ℤ),
    let (t', st) := t.append x
    ShapeValid t' ∧
    t'.toList 0 = t.toList 0 ++ [x] ∧
    t.height ≤ t'.height ∧
    t'.height ≤ t.height + 1 ∧
    st ≤ 2 * t.height + 1 := by
  intro t
  induction hn : t.realSize using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro hV x
    cases t with
    | nil =>
      rw [append.eq_1]
      dsimp only [singleton]
      exact ⟨shapeValid_mkNode (l := nil) (r := nil) trivial trivial
          (by simp [height_nil]) (by simp [height_nil]),
        by simp [toList_mkNode, toList],
        by simp [height_mkNode, height_nil],
        by simp [height_mkNode, height_nil],
        by simp [height_nil]⟩
    | node v tag h sz l r =>
      rcases hV with ⟨hl, hr, hh, h1, h2, hsz⟩
      simp only [realSize] at hn
      rw [append.eq_2]
      have hr'V := shapeValid_addTag tag hr
      have hrec := ih (r.addTag tag).realSize (by rw [realSize_addTag]; omega) rfl hr'V x
      rcases ha : (r.addTag tag).append x with ⟨r', st⟩
      rw [ha] at hrec; dsimp only at hrec ⊢
      rcases hrec with ⟨hr'S, hr'L, hr'lo, hr'hi, hst⟩
      rw [height_addTag] at hr'lo hr'hi hst
      have hl'V := shapeValid_addTag tag hl
      have hhl' : (l.addTag tag).height = l.height := height_addTag tag l
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec (v + tag) hl'V hr'S (by omega) (by omega)
      refine ⟨hbV, ?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · rw [hbL, hr'L, toList_addTag, toList_addTag]
        simp only [toList, zero_add, add_zero, List.append_assoc, List.cons_append]
      · rw [height_node, hh]
        by_cases hbal : r'.height ≤ l.height + 1
        · have := hbeq (by omega) (by omega); omega
        · omega
      · rw [height_node, hh]; omega

end LazyCountTree

/-! ### Part 2: $x$-Only Persistent AVL Upper Hull Tree (`KeyHullTree`) -/

/-- Persistent height-balanced AVL upper-hull tree storing only integer $x$-coordinates
$k \in \mathbb{N}$ (no $y$-coordinates stored; Section 5.4, `main.tex:478`). -/
inductive KeyHullTree where
  | nil : KeyHullTree
  | node (x h : ℕ) (l r : KeyHullTree) (lm rm : ℕ) : KeyHullTree

namespace KeyHullTree

/-- Cached AVL height of a `KeyHullTree`. -/
@[expose] def height : KeyHullTree → ℕ
  | nil => 0
  | node _ h _ _ _ _ => h

/-- Number of hull vertices stored in a `KeyHullTree`. -/
@[expose] def size : KeyHullTree → ℕ
  | nil => 0
  | node _ _ l r _ _ => 1 + l.size + r.size

lemma height_nil : height nil = 0 := rfl
lemma height_node (x h : ℕ) (l r : KeyHullTree) (lm rm : ℕ) :
    height (node x h l r lm rm) = h := rfl
lemma size_nil : size nil = 0 := rfl
lemma size_node (x h : ℕ) (l r : KeyHullTree) (lm rm : ℕ) :
    size (node x h l r lm rm) = 1 + l.size + r.size := rfl

/-- Leftmost $x$-coordinate in a `KeyHullTree` (`none` on `nil`). -/
@[expose] def leftMost? : KeyHullTree → Option ℕ
  | nil => none
  | node _ _ _ _ lm _ => some lm

/-- Rightmost $x$-coordinate in a `KeyHullTree` (`none` on `nil`). -/
@[expose] def rightMost? : KeyHullTree → Option ℕ
  | nil => none
  | node _ _ _ _ _ rm => some rm

/-- In-order list of $x$-coordinates stored in a `KeyHullTree`. -/
@[expose] def toList : KeyHullTree → List ℕ
  | nil => []
  | node x _ l r _ _ => l.toList ++ [x] ++ r.toList

/-- Homomorphism evaluating every $x$-coordinate $k$ to the planar point `((k : ℤ), f k)` in
`HullTree`. -/
@[expose] def eval (f : ℕ → ℤ) : KeyHullTree → HullTree
  | nil => .nil
  | node x h l r lm rm =>
    .node ((x : ℤ), f x) h (l.eval f) (r.eval f) ((lm : ℤ), f lm) ((rm : ℤ), f rm)

lemma eval_height (f : ℕ → ℤ) : ∀ t : KeyHullTree, (t.eval f).height = t.height
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

lemma eval_size (f : ℕ → ℤ) : ∀ t : KeyHullTree, (t.eval f).size = t.size
  | nil => rfl
  | node _ _ l r _ _ => by simp [eval, size, eval_size f l, eval_size f r]

lemma eval_leftMost? (f : ℕ → ℤ) : ∀ t : KeyHullTree,
    (t.eval f).leftMost? = t.leftMost?.map (fun (x : ℕ) => ((x : ℤ), f x))
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

lemma eval_rightMost? (f : ℕ → ℤ) : ∀ t : KeyHullTree,
    (t.eval f).rightMost? = t.rightMost?.map (fun (x : ℕ) => ((x : ℤ), f x))
  | nil => rfl
  | node _ _ _ _ _ _ => rfl

lemma eval_toList (f : ℕ → ℤ) : ∀ t : KeyHullTree,
    (t.eval f).toList = t.toList.map (fun (x : ℕ) => ((x : ℤ), f x))
  | nil => rfl
  | node x _ l r _ _ => by
    simp [eval, HullTree.toList, toList, eval_toList f l, eval_toList f r]

/-- Smart constructor computing cached height and extremal keys for `KeyHullTree`. -/
@[expose] def mkNode (x : ℕ) (l r : KeyHullTree) : KeyHullTree :=
  let h := 1 + max l.height r.height
  let lm := l.leftMost?.getD x
  let rm := r.rightMost?.getD x
  node x h l r lm rm

lemma eval_mkNode (f : ℕ → ℤ) (x : ℕ) (l r : KeyHullTree) :
    (mkNode x l r).eval f = HullTree.mkNode ((x : ℤ), f x) (l.eval f) (r.eval f) := by
  simp only [mkNode, eval, HullTree.mkNode_eq, eval_height, eval_leftMost?, eval_rightMost?]
  cases l <;> cases r <;> rfl

/-- Single-vertex `KeyHullTree` containing `x`. -/
@[expose] def singleton (x : ℕ) : KeyHullTree := mkNode x nil nil

lemma eval_singleton (f : ℕ → ℤ) (x : ℕ) :
    (singleton x).eval f = HullTree.singleton ((x : ℤ), f x) :=
  eval_mkNode f x nil nil

/-- Single/double AVL rebalancing constructor for `KeyHullTree`. -/
@[expose] def balance (x : ℕ) (l r : KeyHullTree) : KeyHullTree :=
  if l.height > r.height + 1 then
    match l with
    | nil => mkNode x nil r
    | node lx _ ll lr _ _ =>
      if ll.height ≥ lr.height then
        mkNode lx ll (mkNode x lr r)
      else
        match lr with
        | nil => mkNode lx ll (mkNode x nil r)
        | node lrx _ lrl lrr _ _ =>
          mkNode lrx (mkNode lx ll lrl) (mkNode x lrr r)
  else if r.height > l.height + 1 then
    match r with
    | nil => mkNode x l nil
    | node rx _ rl rr _ _ =>
      if rr.height ≥ rl.height then
        mkNode rx (mkNode x l rl) rr
      else
        match rl with
        | nil => mkNode rx (mkNode x l nil) rr
        | node rlx _ rll rlr _ _ =>
          mkNode rlx (mkNode x l rll) (mkNode rx rlr rr)
  else
    mkNode x l r

lemma eval_balance (f : ℕ → ℤ) (x : ℕ) (l r : KeyHullTree) :
    (balance x l r).eval f = HullTree.balance ((x : ℤ), f x) (l.eval f) (r.eval f) := by
  unfold balance
  rw [HullTree.balance_eq_ite]
  simp only [eval_height]
  split_ifs with hL hR
  · cases l with
    | nil => exact eval_mkNode f x nil r
    | node lx lh ll lr llm lrm =>
      simp only [eval, eval_height]
      split_ifs with hge
      · rw [eval_mkNode, eval_mkNode]
      · cases lr with
        | nil => rw [eval_mkNode, eval_mkNode]; rfl
        | node lrx lrh lrl lrr lrlm lrrm =>
          simp only [eval]; rw [eval_mkNode, eval_mkNode, eval_mkNode]
  · cases r with
    | nil => exact eval_mkNode f x l nil
    | node rx rh rl rr rlm rrm =>
      simp only [eval, eval_height]
      split_ifs with hge
      · rw [eval_mkNode, eval_mkNode]
      · cases rl with
        | nil => rw [eval_mkNode, eval_mkNode]; rfl
        | node rlx rlh rll rlr rllm rlrm =>
          simp only [eval]; rw [eval_mkNode, eval_mkNode, eval_mkNode]
  · exact eval_mkNode f x l r

/-- Pure $x$-coordinate AVL `join`, returning `(tree, steps)`. -/
@[expose] def join (l : KeyHullTree) (x : ℕ) (r : KeyHullTree) : KeyHullTree × ℕ :=
  if l.height > r.height + 1 then
    match l with
    | nil => (mkNode x nil r, 1)
    | node lx _ ll lr _ _ =>
      let (r', st) := join lr x r
      (balance lx ll r', st + 1)
  else if r.height > l.height + 1 then
    match r with
    | nil => (mkNode x l nil, 1)
    | node rx _ rl rr _ _ =>
      let (l', st) := join l x rl
      (balance rx l' rr, st + 1)
  else
    (mkNode x l r, 1)
termination_by l.size + r.size
decreasing_by
  · simp [size_node]
  · simp [size_node]; omega

lemma eval_join (f : ℕ → ℤ) (l : KeyHullTree) (x : ℕ) (r : KeyHullTree) :
    (join l x r).1.eval f = HullTree.join (l.eval f) ((x : ℤ), f x) (r.eval f) ∧
    (join l x r).2 = HullTree.joinVisits (l.eval f) (r.eval f) := by
  induction hn : l.size + r.size using Nat.strong_induction_on generalizing l r with
  | ind n ih =>
    unfold join
    rw [HullTree.join_eq_ite, HullTree.joinVisits_eq_ite]
    simp only [eval_height]
    split_ifs with hL hR
    · cases l with
      | nil => exact ⟨eval_mkNode f x nil r, rfl⟩
      | node lx lh ll lr llm lrm =>
        simp only [eval]
        have hrec := ih (lr.size + r.size) (by simp [size_node] at hn; omega) lr r rfl
        rcases hj : join lr x r with ⟨r', st⟩
        rw [hj] at hrec; dsimp only at hrec ⊢
        refine ⟨?_, by omega⟩
        rw [eval_balance, hrec.1]
    · cases r with
      | nil => exact ⟨eval_mkNode f x l nil, rfl⟩
      | node rx rh rl rr rlm rrm =>
        simp only [eval]
        have hrec := ih (l.size + rl.size) (by simp [size_node] at hn; omega) l rl rfl
        rcases hj : join l x rl with ⟨l', st⟩
        rw [hj] at hrec; dsimp only at hrec ⊢
        refine ⟨?_, by omega⟩
        rw [eval_balance, hrec.1]
    · exact ⟨eval_mkNode f x l r, rfl⟩

/-- Pure $x$-coordinate `splitLe`, returning `(tree, steps)`. -/
@[expose] def splitLe (x₀ : ℕ) : KeyHullTree → KeyHullTree × ℕ
  | nil => (nil, 1)
  | node x _ l r _ _ =>
    if x ≤ x₀ then
      let (r', st1) := splitLe x₀ r
      let (j, st2) := join l x r'
      (j, 1 + st1 + st2)
    else
      let (l', st) := splitLe x₀ l
      (l', 1 + st)

lemma eval_splitLe (f : ℕ → ℤ) (x₀ : ℕ) : ∀ t : KeyHullTree,
    (splitLe x₀ t).1.eval f = HullTree.splitLe (x₀ : ℤ) (t.eval f) ∧
    (splitLe x₀ t).2 = HullTree.splitLeVisits (x₀ : ℤ) (t.eval f)
  | nil => ⟨rfl, rfl⟩
  | node x h l r lm rm => by
    unfold splitLe HullTree.splitLe HullTree.splitLeVisits
    simp only [eval, Nat.cast_le]
    by_cases hle : x ≤ x₀
    · simp only [hle, ↓reduceIte]
      have ihr := eval_splitLe f x₀ r
      rcases hs : splitLe x₀ r with ⟨r', st1⟩
      rw [hs] at ihr; dsimp only at ihr ⊢
      have hj := eval_join f l x r'
      rcases hj_eq : join l x r' with ⟨j, st2⟩
      rw [hj_eq] at hj; dsimp only at hj ⊢
      rw [ihr.1] at hj
      exact ⟨hj.1, by rw [ihr.2, hj.2]⟩
    · simp only [hle, ↓reduceIte]
      have ihl := eval_splitLe f x₀ l
      rcases hs : splitLe x₀ l with ⟨l', st⟩
      rw [hs] at ihl; dsimp only at ihl ⊢
      exact ⟨ihl.1, by rw [ihl.2]⟩

/-- Pure $x$-coordinate `splitGe`, returning `(tree, steps)`. -/
@[expose] def splitGe (x₀ : ℕ) : KeyHullTree → KeyHullTree × ℕ
  | nil => (nil, 1)
  | node x _ l r _ _ =>
    if x₀ ≤ x then
      let (l', st1) := splitGe x₀ l
      let (j, st2) := join l' x r
      (j, 1 + st1 + st2)
    else
      let (r', st) := splitGe x₀ r
      (r', 1 + st)

lemma eval_splitGe (f : ℕ → ℤ) (x₀ : ℕ) : ∀ t : KeyHullTree,
    (splitGe x₀ t).1.eval f = HullTree.splitGe (x₀ : ℤ) (t.eval f) ∧
    (splitGe x₀ t).2 = HullTree.splitGeVisits (x₀ : ℤ) (t.eval f)
  | nil => ⟨rfl, rfl⟩
  | node x h l r lm rm => by
    unfold splitGe HullTree.splitGe HullTree.splitGeVisits
    simp only [eval, Nat.cast_le]
    by_cases hle : x₀ ≤ x
    · simp only [hle, ↓reduceIte]
      have ihl := eval_splitGe f x₀ l
      rcases hs : splitGe x₀ l with ⟨l', st1⟩
      rw [hs] at ihl; dsimp only at ihl ⊢
      have hj := eval_join f l' x r
      rcases hj_eq : join l' x r with ⟨j, st2⟩
      rw [hj_eq] at hj; dsimp only at hj ⊢
      rw [ihl.1] at hj
      exact ⟨hj.1, by rw [ihl.2, hj.2]⟩
    · simp only [hle, ↓reduceIte]
      have ihr := eval_splitGe f x₀ r
      rcases hs : splitGe x₀ r with ⟨r', st⟩
      rw [hs] at ihr; dsimp only at ihr ⊢
      exact ⟨ihr.1, by rw [ihr.2]⟩

/-- Oracle-backed Overmars–van Leeuwen upper bridge search on `KeyHullTree`s, querying at most
`6` $y$-coordinates via `yOf` per recursion step. -/
@[expose] def bridge (yOf : ℕ → ℤ × ℕ) (xSep : ℤ) (defL defR : ℕ) :
    KeyHullTree → KeyHullTree → (ℕ × ℕ) × ℕ
  | nil, _ => ((defL, defR), 1)
  | _, nil => ((defL, defR), 1)
  | node xL hL lL rL lmL rmL, node xR hR lR rR lmR rmR =>
    let L := node xL hL lL rL lmL rmL
    let R := node xR hR lR rR lmR rmR
    let (yL, c1) := yOf xL
    let (yR, c2) := yOf xR
    let pL : ℤ × ℤ := ((xL : ℤ), yL)
    let pR : ℤ × ℤ := ((xR : ℤ), yR)
    let (leftL, c3) :=
      match lL.rightMost? with
      | some xaL =>
        let (yaL, c) := yOf xaL
        (decide (0 ≤ cross pL pR ((xaL : ℤ), yaL)), c)
      | none => (false, 0)
    let (rightL, ptBL?, c4) :=
      match rL.leftMost? with
      | some xbL =>
        let (ybL, c) := yOf xbL
        let bL : ℤ × ℤ := ((xbL : ℤ), ybL)
        (decide (0 < cross pL pR bL), some bL, c)
      | none => (false, none, 0)
    let (leftR, ptAR?, c5) :=
      match lR.rightMost? with
      | some xaR =>
        let (yaR, c) := yOf xaR
        let aR : ℤ × ℤ := ((xaR : ℤ), yaR)
        (decide (0 < cross pL pR aR), some aR, c)
      | none => (false, none, 0)
    let (rightR, c6) :=
      match rR.leftMost? with
      | some xbR =>
        let (ybR, c) := yOf xbR
        (decide (0 ≤ cross pL pR ((xbR : ℤ), ybR)), c)
      | none => (false, 0)
    let cStep := c1 + c2 + c3 + c4 + c5 + c6 + 10
    if leftL && rightR then
      let (res, st) := bridge yOf xSep xL xR lL rR
      (res, cStep + st)
    else if leftL && !rightR then
      let (res, st) := bridge yOf xSep xL xR lL R
      (res, cStep + st)
    else if !leftL && rightR then
      let (res, st) := bridge yOf xSep xL xR L rR
      (res, cStep + st)
    else if rightL && !leftR then
      let (res, st) := bridge yOf xSep xL xR rL R
      (res, cStep + st)
    else if !rightL && leftR then
      let (res, st) := bridge yOf xSep xL xR L lR
      (res, cStep + st)
    else if rightL && leftR then
      match ptBL?, ptAR? with
      | some bL, some aR =>
        if HullTree.bridgeGoLeft pL bL aR pR xSep then
          let (res, st) := bridge yOf xSep xL xR rL R
          (res, cStep + st)
        else
          let (res, st) := bridge yOf xSep xL xR L lR
          (res, cStep + st)
      | _, _ => ((xL, xR), cStep)
    else
      ((xL, xR), cStep)
termination_by L R => L.size + R.size
decreasing_by
  all_goals simp only [size_node]; omega

lemma eval_bridge {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY : ℕ}
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY)
    (xSep : ℤ) (defL defR : ℕ) (L R : KeyHullTree) :
    let ((u, v), st) := bridge yOf xSep defL defR L R
    (((u : ℤ), f u), ((v : ℤ), f v)) =
      HullTree.bridge xSep ((defL : ℤ), f defL) ((defR : ℤ), f defR) (L.eval f) (R.eval f) ∧
    st ≤ (HullTree.bridgeSteps xSep (L.eval f) (R.eval f) + 1) * (6 * costY + 10) := by
  induction hn : L.size + R.size using Nat.strong_induction_on generalizing L R defL defR with
  | ind n ih =>
    cases L with
    | nil =>
      rw [bridge.eq_1, eval, HullTree.bridge_nil_left, HullTree.bridgeSteps_nil_left]
      exact ⟨rfl, by omega⟩
    | node xL hL lL rL lmL rmL =>
      cases R with
      | nil =>
        simp only [bridge, eval, HullTree.bridge_nil_right, HullTree.bridgeSteps_nil_right]
        exact ⟨trivial, by omega⟩
      | node xR hR lR rR lmR rmR =>
        set L0 := node xL hL lL rL lmL rmL
        set R0 := node xR hR lR rR lmR rmR
        set b3 : Bool := (lL.eval f).rightMost?.elim false
          (fun aL => decide (0 ≤ cross ((xL : ℤ), f xL) ((xR : ℤ), f xR) aL))
        set b4 : Bool := (rL.eval f).leftMost?.elim false
          (fun bL => decide (0 < cross ((xL : ℤ), f xL) ((xR : ℤ), f xR) bL))
        set b5 : Bool := (lR.eval f).rightMost?.elim false
          (fun aR => decide (0 < cross ((xL : ℤ), f xL) ((xR : ℤ), f xR) aR))
        set b6 : Bool := (rR.eval f).leftMost?.elim false
          (fun bR => decide (0 ≤ cross ((xL : ℤ), f xL) ((xR : ℤ), f xR) bR))
        have hbr_rhs := HullTree.bridge_node_node_elim xSep ((defL : ℤ), f defL)
          ((defR : ℤ), f defR) ((xL : ℤ), f xL) ((xR : ℤ), f xR) ((lmL : ℤ), f lmL)
          ((rmL : ℤ), f rmL) ((lmR : ℤ), f lmR) ((rmR : ℤ), f rmR) hL hR (lL.eval f) (rL.eval f)
          (lR.eval f) (rR.eval f)
        have hst_rhs := HullTree.bridgeSteps_node_node_elim xSep
          ((xL : ℤ), f xL) ((xR : ℤ), f xR) ((lmL : ℤ), f lmL) ((rmL : ℤ), f rmL)
          ((lmR : ℤ), f lmR) ((rmR : ℤ), f rmR) hL hR (lL.eval f) (rL.eval f)
          (lR.eval f) (rR.eval f)
        dsimp only at hbr_rhs hst_rhs
        change HullTree.bridge xSep ((defL : ℤ), f defL) ((defR : ℤ), f defR)
            (L0.eval f) (R0.eval f) =
            if b3 && b6 then HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR)
              (lL.eval f) (rR.eval f)
            else if b3 && !b6 then HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR)
              (lL.eval f) (R0.eval f)
            else if !b3 && b6 then HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR)
              (L0.eval f) (rR.eval f)
            else if b4 && !b5 then HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR)
              (rL.eval f) (R0.eval f)
            else if !b4 && b5 then HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR)
              (L0.eval f) (lR.eval f)
            else if b4 && b5 then
              match (rL.eval f).leftMost?, (lR.eval f).rightMost? with
              | some bL, some aR =>
                if HullTree.bridgeGoLeft ((xL : ℤ), f xL) bL aR ((xR : ℤ), f xR) xSep then
                  HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR) (rL.eval f) (R0.eval f)
                else
                  HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR) (L0.eval f) (lR.eval f)
              | _, _ => (((xL : ℤ), f xL), ((xR : ℤ), f xR))
            else (((xL : ℤ), f xL), ((xR : ℤ), f xR)) at hbr_rhs
        change HullTree.bridgeSteps xSep (L0.eval f) (R0.eval f) =
            if b3 && b6 then 1 + HullTree.bridgeSteps xSep (lL.eval f) (rR.eval f)
            else if b3 && !b6 then 1 + HullTree.bridgeSteps xSep (lL.eval f) (R0.eval f)
            else if !b3 && b6 then 1 + HullTree.bridgeSteps xSep (L0.eval f) (rR.eval f)
            else if b4 && !b5 then 1 + HullTree.bridgeSteps xSep (rL.eval f) (R0.eval f)
            else if !b4 && b5 then 1 + HullTree.bridgeSteps xSep (L0.eval f) (lR.eval f)
            else if b4 && b5 then
              match (rL.eval f).leftMost?, (lR.eval f).rightMost? with
              | some bL, some aR =>
                if HullTree.bridgeGoLeft ((xL : ℤ), f xL) bL aR ((xR : ℤ), f xR) xSep then
                  1 + HullTree.bridgeSteps xSep (rL.eval f) (R0.eval f)
                else
                  1 + HullTree.bridgeSteps xSep (L0.eval f) (lR.eval f)
              | _, _ => 1
            else 1 at hst_rhs
        rw [hbr_rhs, hst_rhs]
        dsimp only [L0, R0]; unfold bridge
        have hyL := hy xL
        have hyR := hy xR
        rcases hyL_eq : yOf xL with ⟨yL, c1⟩
        rcases hyR_eq : yOf xR with ⟨yR, c2⟩
        rw [hyL_eq] at hyL; rw [hyR_eq] at hyR; dsimp only at hyL hyR ⊢
        rcases h3_eq : (match lL.rightMost? with
            | some xaL =>
              (decide (0 ≤ cross ((xL : ℤ), yL) ((xR : ℤ), yR) ((xaL : ℤ), (yOf xaL).1)),
                (yOf xaL).2)
            | none => (false, 0)) with ⟨leftL, c3⟩
        rcases h4_eq : (match rL.leftMost? with
            | some xbL =>
              (decide (0 < cross ((xL : ℤ), yL) ((xR : ℤ), yR) ((xbL : ℤ), (yOf xbL).1)),
                some ((xbL : ℤ), (yOf xbL).1), (yOf xbL).2)
            | none => (false, none, 0)) with ⟨rightL, ptBL?, c4⟩
        rcases h5_eq : (match lR.rightMost? with
            | some xaR =>
              (decide (0 < cross ((xL : ℤ), yL) ((xR : ℤ), yR) ((xaR : ℤ), (yOf xaR).1)),
                some ((xaR : ℤ), (yOf xaR).1), (yOf xaR).2)
            | none => (false, none, 0)) with ⟨leftR, ptAR?, c5⟩
        rcases h6_eq : (match rR.leftMost? with
            | some xbR =>
              (decide (0 ≤ cross ((xL : ℤ), yL) ((xR : ℤ), yR) ((xbR : ℤ), (yOf xbR).1)),
                (yOf xbR).2)
            | none => (false, 0)) with ⟨rightR, c6⟩
        have h3 : leftL = b3 ∧ c3 ≤ costY := by
          dsimp only [b3]; rw [eval_rightMost?]
          cases hrm : lL.rightMost? with
          | none =>
            rw [hrm] at h3_eq; injection h3_eq with h1 h2; subst h1 h2
            exact ⟨rfl, Nat.zero_le _⟩
          | some xaL =>
            rw [hrm] at h3_eq
            injection h3_eq with h1 h2; subst h1 h2
            simp only [hyL.1, hyR.1, (hy xaL).1]
            exact ⟨rfl, (hy xaL).2⟩
        have h4 : rightL = b4 ∧ ptBL? = (rL.eval f).leftMost? ∧ c4 ≤ costY := by
          dsimp only [b4]; rw [eval_leftMost?]
          cases hlm : rL.leftMost? with
          | none =>
            rw [hlm] at h4_eq; injection h4_eq with h1 h2; injection h2 with h2a h2b
            subst h1 h2a h2b; exact ⟨rfl, rfl, Nat.zero_le _⟩
          | some xbL =>
            rw [hlm] at h4_eq
            injection h4_eq with h1 h2; injection h2 with h2a h2b; subst h1 h2a h2b
            simp only [hyL.1, hyR.1, (hy xbL).1]
            exact ⟨rfl, rfl, (hy xbL).2⟩
        have h5 : leftR = b5 ∧ ptAR? = (lR.eval f).rightMost? ∧ c5 ≤ costY := by
          dsimp only [b5]; rw [eval_rightMost?]
          cases hrm : lR.rightMost? with
          | none =>
            rw [hrm] at h5_eq; injection h5_eq with h1 h2; injection h2 with h2a h2b
            subst h1 h2a h2b; exact ⟨rfl, rfl, Nat.zero_le _⟩
          | some xaR =>
            rw [hrm] at h5_eq
            injection h5_eq with h1 h2; injection h2 with h2a h2b; subst h1 h2a h2b
            simp only [hyL.1, hyR.1, (hy xaR).1]
            exact ⟨rfl, rfl, (hy xaR).2⟩
        have h6 : rightR = b6 ∧ c6 ≤ costY := by
          dsimp only [b6]; rw [eval_leftMost?]
          cases hlm : rR.leftMost? with
          | none =>
            rw [hlm] at h6_eq; injection h6_eq with h1 h2; subst h1 h2
            exact ⟨rfl, Nat.zero_le _⟩
          | some xbR =>
            rw [hlm] at h6_eq
            injection h6_eq with h1 h2; subst h1 h2
            simp only [hyL.1, hyR.1, (hy xbR).1]
            exact ⟨rfl, (hy xbR).2⟩
        rw [h3_eq, h4_eq, h5_eq, h6_eq]
        dsimp only
        rw [← h3.1, ← h4.1, ← h4.2.1, ← h5.1, ← h5.2.1, ← h6.1, hyL.1, hyR.1]
        have hcStep : c1 + c2 + c3 + c4 + c5 + c6 + 10 ≤ 6 * costY + 10 := by
          have := hyL.2; have := hyR.2; have := h3.2; have := h4.2.2; have := h5.2.2; have := h6.2
          omega
        have hstep_comb : ∀ (A B : KeyHullTree), A.size + B.size < n →
            let ((u, v), st) := bridge yOf xSep xL xR A B
            (((u : ℤ), f u), ((v : ℤ), f v)) =
              HullTree.bridge xSep ((xL : ℤ), f xL) ((xR : ℤ), f xR) (A.eval f) (B.eval f) ∧
            c1 + c2 + c3 + c4 + c5 + c6 + 10 + st ≤
              (1 + HullTree.bridgeSteps xSep (A.eval f) (B.eval f) + 1) * (6 * costY + 10) := by
          intro A B hlt
          have hrec := ih (A.size + B.size) hlt xL xR A B rfl
          rcases hbr : bridge yOf xSep xL xR A B with ⟨⟨u, v⟩, st⟩
          rw [hbr] at hrec; dsimp only at hrec ⊢
          refine ⟨hrec.1, ?_⟩
          have hmul : (1 + HullTree.bridgeSteps xSep (A.eval f) (B.eval f) + 1) * (6 * costY + 10) =
              (6 * costY + 10) +
              (HullTree.bridgeSteps xSep (A.eval f) (B.eval f) + 1) * (6 * costY + 10) := by ring
          omega
        have hszL0 : L0.size = 1 + lL.size + rL.size := rfl
        have hszR0 : R0.size = 1 + lR.size + rR.size := rfl
        have hn' : (1 + lL.size + rL.size) + (1 + lR.size + rR.size) = n := hn
        by_cases h1 : (leftL && rightR) = true
        · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h,
            ite_eq_left_iff.mpr fun h => absurd h1 h]
          exact hstep_comb lL rR (by omega)
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1,
            ite_eq_right_iff.mpr fun h => absurd h h1]
          by_cases h2 : (leftL && !rightR) = true
          · rw [ite_eq_left_iff.mpr fun h => absurd h2 h, ite_eq_left_iff.mpr fun h => absurd h2 h,
              ite_eq_left_iff.mpr fun h => absurd h2 h]
            exact hstep_comb lL R0 (by omega)
          · rw [ite_eq_right_iff.mpr fun h => absurd h h2,
              ite_eq_right_iff.mpr fun h => absurd h h2,
              ite_eq_right_iff.mpr fun h => absurd h h2]
            by_cases h3c : (!leftL && rightR) = true
            · rw [ite_eq_left_iff.mpr fun h => absurd h3c h,
                ite_eq_left_iff.mpr fun h => absurd h3c h,
                ite_eq_left_iff.mpr fun h => absurd h3c h]
              exact hstep_comb L0 rR (by omega)
            · rw [ite_eq_right_iff.mpr fun h => absurd h h3c,
                ite_eq_right_iff.mpr fun h => absurd h h3c,
                ite_eq_right_iff.mpr fun h => absurd h h3c]
              by_cases h4c : (rightL && !leftR) = true
              · rw [ite_eq_left_iff.mpr fun h => absurd h4c h,
                  ite_eq_left_iff.mpr fun h => absurd h4c h,
                  ite_eq_left_iff.mpr fun h => absurd h4c h]
                exact hstep_comb rL R0 (by omega)
              · rw [ite_eq_right_iff.mpr fun h => absurd h h4c,
                  ite_eq_right_iff.mpr fun h => absurd h h4c,
                  ite_eq_right_iff.mpr fun h => absurd h h4c]
                by_cases h5c : (!rightL && leftR) = true
                · rw [ite_eq_left_iff.mpr fun h => absurd h5c h,
                    ite_eq_left_iff.mpr fun h => absurd h5c h,
                    ite_eq_left_iff.mpr fun h => absurd h5c h]
                  exact hstep_comb L0 lR (by omega)
                · rw [ite_eq_right_iff.mpr fun h => absurd h h5c,
                    ite_eq_right_iff.mpr fun h => absurd h h5c,
                    ite_eq_right_iff.mpr fun h => absurd h h5c]
                  by_cases h6c : (rightL && leftR) = true
                  · rw [ite_eq_left_iff.mpr fun h => absurd h6c h,
                      ite_eq_left_iff.mpr fun h => absurd h6c h,
                      ite_eq_left_iff.mpr fun h => absurd h6c h]
                    cases ptBL? with
                    | none => dsimp only; exact ⟨rfl, by nlinarith⟩
                    | some bL =>
                      cases ptAR? with
                      | none => dsimp only; exact ⟨rfl, by nlinarith⟩
                      | some aR =>
                        dsimp only
                        by_cases hgl : HullTree.bridgeGoLeft ((xL : ℤ), f xL) bL aR
                            ((xR : ℤ), f xR) xSep = true
                        · rw [ite_eq_left_iff.mpr fun h => absurd hgl h,
                            ite_eq_left_iff.mpr fun h => absurd hgl h,
                            ite_eq_left_iff.mpr fun h => absurd hgl h]
                          exact hstep_comb rL R0 (by omega)
                        · rw [ite_eq_right_iff.mpr fun h => absurd h hgl,
                            ite_eq_right_iff.mpr fun h => absurd h hgl,
                            ite_eq_right_iff.mpr fun h => absurd h hgl]
                          exact hstep_comb L0 lR (by omega)
                  · rw [ite_eq_right_iff.mpr fun h => absurd h h6c,
                      ite_eq_right_iff.mpr fun h => absurd h h6c,
                      ite_eq_right_iff.mpr fun h => absurd h h6c]
                    exact ⟨rfl, by nlinarith⟩

/-- Oracle-backed Overmars–van Leeuwen upper-hull merge on `KeyHullTree`s. -/
@[expose] def merge (yOf : ℕ → ℤ × ℕ) (L R : KeyHullTree) : KeyHullTree × ℕ :=
  match L.rightMost?, R.leftMost? with
  | none, _ => (R, 1)
  | _, none => (L, 1)
  | some rmL, some lmR =>
    let ((u, v), stB) := bridge yOf (rmL : ℤ) rmL lmR L R
    let (L', stSL) := splitLe u L
    let (R', stSR) := splitGe (v + 1) R
    let (res, stJ) := join L' v R'
    (res, stB + stSL + stSR + stJ)

/-- Exact homomorphism and $O(\log n \cdot \mathrm{cost}_y)$ step bound for `KeyHullTree.merge`. -/
theorem merge_spec {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY : ℕ}
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY)
    {L R : KeyHullTree} (hL : (L.eval f).ShapeValid) (hR : (R.eval f).ShapeValid) :
    let (M, st) := merge yOf L R
    M.eval f = HullTree.merge (L.eval f) (R.eval f) ∧
    st ≤ (L.height + R.height + 1) * (6 * costY + 24) := by
  unfold merge
  rw [HullTree.merge_eq_match]
  rw [eval_rightMost?, eval_leftMost?]
  cases hrmL : L.rightMost? with
  | none =>
    exact ⟨rfl, by nlinarith⟩
  | some rmL =>
    cases hlmR : R.leftMost? with
    | none =>
      exact ⟨rfl, by nlinarith⟩
    | some lmR =>
      dsimp only [Option.map]
      have hbr := eval_bridge hy (rmL : ℤ) rmL lmR L R
      rcases hbr_eq : bridge yOf (rmL : ℤ) rmL lmR L R with ⟨⟨u, v⟩, stB⟩
      rw [hbr_eq] at hbr; dsimp only at hbr
      have hsl := eval_splitLe f u L
      rcases hsl_eq : splitLe u L with ⟨L', stSL⟩
      rw [hsl_eq] at hsl; dsimp only at hsl
      have hsr := eval_splitGe f (v + 1) R
      rcases hsr_eq : splitGe (v + 1) R with ⟨R', stSR⟩
      rw [hsr_eq] at hsr; dsimp only at hsr
      have hj := eval_join f L' v R'
      rcases hj_eq : join L' v R' with ⟨M, stJ⟩
      rw [hj_eq] at hj; dsimp only at hj ⊢
      have hbr_hull : HullTree.bridge (rmL : ℤ) ((rmL : ℤ), f rmL) ((lmR : ℤ), f lmR)
          (L.eval f) (R.eval f) = (((u : ℤ), f u), ((v : ℤ), f v)) := hbr.1.symm
      rw [hbr_hull]; dsimp only
      have hsr1 : R'.eval f = HullTree.splitGe ((v : ℤ) + 1) (R.eval f) := by
        simpa [Nat.cast_add] using hsr.1
      have hsr2 : stSR = HullTree.splitGeVisits ((v : ℤ) + 1) (R.eval f) := by
        simpa [Nat.cast_add] using hsr.2
      refine ⟨by rw [hj.1, hsl.1, hsr1], ?_⟩
      have hbs := HullTree.bridgeSteps_le_height (rmL : ℤ) hL hR
      have hsl_le := HullTree.splitLeVisits_le (u : ℤ) hL
      have hsr_le := HullTree.splitGeVisits_le ((v : ℤ) + 1) hR
      obtain ⟨hLv, hLh⟩ := HullTree.shapeValid_and_height_splitLe (u : ℤ) hL
      obtain ⟨hRv, hRh⟩ := HullTree.shapeValid_and_height_splitGe ((v : ℤ) + 1) hR
      have hj_le := HullTree.joinVisits_le hLv hRv
      rw [eval_height, eval_height] at hbs
      rw [eval_height] at hsl_le hLh
      rw [eval_height] at hsr_le hRh
      have hstSL' : stSL ≤ 5 * L.height + 1 := by rw [hsl.2]; omega
      have hstSR' : stSR ≤ 5 * R.height + 1 := by rw [hsr2]; omega
      have hstJ' : stJ ≤ L.height + R.height + 1 := by
        rw [hj.2, hsl.1, hsr1]; omega
      have hstB' : stB ≤ (L.height + R.height + 1) * (6 * costY + 10) :=
        le_trans hbr.2 (Nat.mul_le_mul_right _ (by omega))
      have hexp : (L.height + R.height + 1) * (6 * costY + 24) =
          (L.height + R.height + 1) * (6 * costY + 10) + 14 * (L.height + R.height + 1) := by ring
      omega

/-- Oracle-backed $O(\log^2 n)$ tangent search on `KeyHullTree` from query point `q` strictly to
the left of the hull. Queries at most `3` $y$-coordinates via `yOf` per tree level. -/
@[expose] def tangentAux (yOf : ℕ → ℤ × ℕ) (q : ℤ × ℤ) (fallback : ℕ) :
    KeyHullTree → ℕ × ℕ
  | nil => (fallback, 1)
  | node x _ l r _ _ =>
    let (yx, c1) := yOf x
    let p : ℤ × ℤ := ((x : ℤ), yx)
    let (goL, c2) :=
      match l.rightMost? with
      | some xL =>
        let (yL, c) := yOf xL
        (decide (cross q ((xL : ℤ), yL) p < 0), c)
      | none => (false, 0)
    if goL then
      let (res, st) := tangentAux yOf q x l
      (res, c1 + c2 + 6 + st)
    else
      let (goR, c3) :=
        match r.leftMost? with
        | some xR =>
          let (yR, c) := yOf xR
          (decide (cross q p ((xR : ℤ), yR) > 0), c)
        | none => (false, 0)
      if goR then
        let (res, st) := tangentAux yOf q x r
        (res, c1 + c2 + c3 + 6 + st)
      else
        (x, c1 + c2 + c3 + 6)

lemma eval_tangentAux {yOf : ℕ → ℤ × ℕ} {f : ℕ → ℤ} {costY : ℕ}
    (hy : ∀ k, (yOf k).1 = f k ∧ (yOf k).2 ≤ costY) (q : ℤ × ℤ) :
    ∀ (t : KeyHullTree) (fallback : ℕ),
      (t.eval f).ShapeValid →
      let (res, st) := tangentAux yOf q fallback t
      ((res : ℤ), f res) = HullTree.tangentAux q ((fallback : ℤ), f fallback) (t.eval f) ∧
      st ≤ (t.height + 1) * (3 * costY + 6)
  | nil, fallback, _ => by
    dsimp only [tangentAux, eval]
    rw [HullTree.tangentAux_nil, height_nil]; exact ⟨rfl, by omega⟩
  | node x h l r lm rm, fallback, ⟨hlV, hrV, hh, _, _, _, _⟩ => by
    unfold tangentAux
    dsimp only [eval]
    rw [HullTree.tangentAux_node]
    have hyx := hy x
    rcases hyx_eq : yOf x with ⟨yx, c1⟩
    rw [hyx_eq] at hyx; dsimp only at hyx
    rw [eval_rightMost?, eval_leftMost?]
    have hh' : h = 1 + max l.height r.height := by
      rw [eval_height, eval_height] at hh; exact hh
    cases hlrm : l.rightMost? with
    | none =>
      dsimp only [Option.map]
      simp only [Bool.false_eq_true, ↓reduceIte, hyx.1]
      cases hrlm : r.leftMost? with
      | none =>
        dsimp only [Option.map]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        rw [height_node, hh']; nlinarith [hyx.2]
      | some xR =>
        dsimp only [Option.map]
        have hyR := hy xR
        simp only [hyR.1]
        by_cases hgt : cross q ((x : ℤ), f x) ((xR : ℤ), f xR) > 0
        · rw [ite_eq_left_iff.mpr fun h => absurd (decide_eq_true hgt) h,
            ite_eq_left_iff.mpr fun h => absurd hgt h]
          have ihr := eval_tangentAux hy q r x hrV
          rcases htR : tangentAux yOf q x r with ⟨res, st⟩
          rw [htR] at ihr; dsimp only at ihr ⊢
          refine ⟨ihr.1, ?_⟩
          rw [height_node, hh']
          have hle : r.height + 1 ≤ 1 + max l.height r.height := by omega
          have hmul := Nat.mul_le_mul_right (3 * costY + 6) hle
          have h1 : (1 + max l.height r.height + 1) * (3 * costY + 6) =
              (3 * costY + 6) + (1 + max l.height r.height) * (3 * costY + 6) := by ring
          have := hyx.2; have := hyR.2; omega
        · rw [ite_eq_right_iff.mpr fun h => absurd h (by simp [hgt]),
            ite_eq_right_iff.mpr fun h => absurd h hgt]
          refine ⟨rfl, ?_⟩
          rw [height_node, hh']; nlinarith [hyx.2, hyR.2]
    | some xL =>
      dsimp only [Option.map]
      have hyL := hy xL
      simp only [hyx.1, hyL.1]
      by_cases hlt : cross q ((xL : ℤ), f xL) ((x : ℤ), f x) < 0
      · rw [ite_eq_left_iff.mpr fun h => absurd (decide_eq_true hlt) h,
          ite_eq_left_iff.mpr fun h => absurd hlt h]
        have ihl := eval_tangentAux hy q l x hlV
        rcases htL : tangentAux yOf q x l with ⟨res, st⟩
        rw [htL] at ihl; dsimp only at ihl ⊢
        refine ⟨ihl.1, ?_⟩
        rw [height_node, hh']
        have hle : l.height + 1 ≤ 1 + max l.height r.height := by omega
        have hmul := Nat.mul_le_mul_right (3 * costY + 6) hle
        have h1 : (1 + max l.height r.height + 1) * (3 * costY + 6) =
            (3 * costY + 6) + (1 + max l.height r.height) * (3 * costY + 6) := by ring
        have := hyx.2; have := hyL.2; omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h (by simp [hlt]),
          ite_eq_right_iff.mpr fun h => absurd h hlt]
        cases hrlm : r.leftMost? with
        | none =>
          dsimp only [Option.map]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, ?_⟩
          rw [height_node, hh']; nlinarith [hyx.2, hyL.2]
        | some xR =>
          dsimp only [Option.map]
          have hyR := hy xR
          simp only [hyR.1]
          by_cases hgt : cross q ((x : ℤ), f x) ((xR : ℤ), f xR) > 0
          · rw [ite_eq_left_iff.mpr fun h => absurd (decide_eq_true hgt) h,
              ite_eq_left_iff.mpr fun h => absurd hgt h]
            have ihr := eval_tangentAux hy q r x hrV
            rcases htR : tangentAux yOf q x r with ⟨res, st⟩
            rw [htR] at ihr; dsimp only at ihr ⊢
            refine ⟨ihr.1, ?_⟩
            rw [height_node, hh']
            have hle : r.height + 1 ≤ 1 + max l.height r.height := by omega
            have hmul := Nat.mul_le_mul_right (3 * costY + 6) hle
            have h1 : (1 + max l.height r.height + 1) * (3 * costY + 6) =
                (3 * costY + 6) + (1 + max l.height r.height) * (3 * costY + 6) := by ring
            have := hyx.2; have := hyL.2; have := hyR.2; omega
          · rw [ite_eq_right_iff.mpr fun h => absurd h (by simp [hgt]),
              ite_eq_right_iff.mpr fun h => absurd h hgt]
            refine ⟨rfl, ?_⟩
            rw [height_node, hh']; nlinarith [hyx.2, hyL.2, hyR.2]

end KeyHullTree

end

end Papers.arxiv_2510_16454
