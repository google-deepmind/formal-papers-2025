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

public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Alphabet and Per-Character Order-Maintenance AVL Trees (`CharAvl`, `IdAvl`)

Implements the dynamic BWT character-index trees used in Section 5.1 (`sec:alphai`, `main.tex:287`):

* `IdAvl`: height-balanced AVL tree of order-maintenance element IDs ordered by a live `O(1)`
  comparator `cmp : ℕ → ℕ → Bool`, supporting `O(log n)` worst-case single-pass `querySplit`
  (returning count strictly less, predecessor, and successor) and `insert`.
* `CharAvl α`: height-balanced AVL tree keyed by `c : α` (`[LinearOrder α]`), storing each
  character's `IdAvl` and caching subtree total count `subSum` for `O(log n)` worst-case `query`
  and `insertId`.

## Main definitions
* `IdAvl`, `IdAvl.ShapeValid`, `IdAvl.querySplit`, `IdAvl.insert`.
* `CharAvl`, `CharAvl.ShapeValid`, `CharAvl.query`, `CharAvl.insertId`.

## Main results
* `IdAvl.ShapeValid.height_le_two_mul_log`, `IdAvl.querySplit_spec`, `IdAvl.insert_spec`.
* `CharAvl.ShapeValid.height_le_two_mul_log`, `CharAvl.query_spec`, `CharAvl.insertId_spec`.
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Part 1: `IdAvl` — Per-Character AVL Tree of OM Element IDs -/

/-- Height-balanced AVL tree of order-maintenance element IDs caching `(h, sz)`. -/
inductive IdAvl where
  | nil
  | node (id h sz : ℕ) (l r : IdAvl)

namespace IdAvl

/-- Cached AVL height of an `IdAvl`. -/
@[expose] def height : IdAvl → ℕ
  | nil => 0
  | node _ h _ _ _ => h

/-- Cached node count of an `IdAvl`. -/
@[expose] def size : IdAvl → ℕ
  | nil => 0
  | node _ _ sz _ _ => sz

/-- In-order list of element IDs stored in an `IdAvl`. -/
@[expose] def toList : IdAvl → List ℕ
  | nil => []
  | node id _ _ l r => l.toList ++ id :: r.toList

/-- Smart constructor computing cached height and size for `IdAvl`. -/
@[expose] def mkNode (id : ℕ) (l r : IdAvl) : IdAvl :=
  node id (max l.height r.height + 1) (l.size + r.size + 1) l r

/-- Single-element `IdAvl`. -/
@[expose] def singleton (id : ℕ) : IdAvl := mkNode id nil nil

lemma height_nil : height nil = 0 := rfl
lemma height_node (id h sz : ℕ) (l r : IdAvl) : height (node id h sz l r) = h := rfl
lemma height_mkNode (id : ℕ) (l r : IdAvl) :
    height (mkNode id l r) = max l.height r.height + 1 := rfl
lemma size_nil : size nil = 0 := rfl
lemma size_node (id h sz : ℕ) (l r : IdAvl) : size (node id h sz l r) = sz := rfl
lemma toList_mkNode (id : ℕ) (l r : IdAvl) :
    (mkNode id l r).toList = l.toList ++ id :: r.toList := rfl

/-- Single/double AVL rebalancing constructor for `IdAvl`. -/
@[expose] def balance (id : ℕ) (l r : IdAvl) : IdAvl :=
  if l.height > r.height + 1 then
    match l with
    | node lid _ _ ll lr =>
      if ll.height ≥ lr.height then
        mkNode lid ll (mkNode id lr r)
      else
        match lr with
        | node lrid _ _ lrl lrr => mkNode lrid (mkNode lid ll lrl) (mkNode id lrr r)
        | nil => mkNode id l r
    | nil => mkNode id l r
  else if r.height > l.height + 1 then
    match r with
    | node rid _ _ rl rr =>
      if rr.height ≥ rl.height then
        mkNode rid (mkNode id l rl) rr
      else
        match rl with
        | node rlid _ _ rll rlr => mkNode rlid (mkNode id l rll) (mkNode rid rlr rr)
        | nil => mkNode id l r
    | nil => mkNode id l r
  else
    mkNode id l r

/-- AVL height-balance and cached-size invariant for `IdAvl`. -/
@[expose] def ShapeValid : IdAvl → Prop
  | nil => True
  | node _ h sz l r =>
    ShapeValid l ∧ ShapeValid r ∧
    h = max l.height r.height + 1 ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
    sz = l.size + r.size + 1

lemma ShapeValid.size_eq_length : ∀ {t : IdAvl}, ShapeValid t → t.size = t.toList.length
  | nil, _ => rfl
  | node _ _ _ l r, ⟨hl, hr, _, _, _, hsz⟩ => by
    rw [size_node, hsz, toList, List.length_append, List.length_cons,
      hl.size_eq_length, hr.size_eq_length]
    omega

lemma ShapeValid.two_pow_half_height_le : ∀ {t : IdAvl}, ShapeValid t →
    2 ^ (t.height / 2) ≤ t.size + 1
  | nil, _ => by simp [height_nil, size_nil]
  | node _ h sz l r, ⟨hl, hr, hh, h1, h2, hsz⟩ => by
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

lemma ShapeValid.height_le_two_mul_log {t : IdAvl} (hV : ShapeValid t) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) hV.two_pow_half_height_le
  omega

lemma shapeValid_mkNode {id : ℕ} {l r : IdAvl} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    ShapeValid (mkNode id l r) :=
  ⟨hl, hr, rfl, h1, h2, rfl⟩

lemma balance_spec (id : ℕ) {l r : IdAvl} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 2) :
    ShapeValid (balance id l r) ∧
    (balance id l r).toList = l.toList ++ id :: r.toList ∧
    max l.height r.height ≤ (balance id l r).height ∧
    (balance id l r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance id l r).height = max l.height r.height + 1) := by
  unfold balance
  by_cases hlbig : l.height > r.height + 1
  · simp only [hlbig, ↓reduceIte]
    cases l with
    | nil => rw [height_nil] at hlbig; omega
    | node lid lh lsz ll lr =>
      rcases hl with ⟨hll, hlr, hlh, hll1, hlr1, _⟩
      rw [height_node] at hlbig h1 h2 ⊢
      by_cases hllge : ll.height ≥ lr.height
      · simp only [hllge, ↓reduceIte]
        have hr1 := shapeValid_mkNode (id := id) hlr hr (by omega) (by omega)
        have htop := shapeValid_mkNode (id := lid) hll hr1
          (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
        refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
      · simp only [hllge, ↓reduceIte]
        cases lr with
        | nil => rw [height_nil] at hllge; omega
        | node lrid lrh lrsz lrl lrr =>
          rcases hlr with ⟨hlrl, hlrr, hlrh, _, _, _⟩
          rw [height_node] at hllge hll1 hlr1 hlh
          have hL := shapeValid_mkNode (id := lid) hll hlrl (by omega) (by omega)
          have hR := shapeValid_mkNode (id := id) hlrr hr (by omega) (by omega)
          have htop := shapeValid_mkNode (id := lrid) hL hR
            (by rw [height_mkNode, height_mkNode]; omega)
            (by rw [height_mkNode, height_mkNode]; omega)
          refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
  · simp only [hlbig, ↓reduceIte]
    by_cases hrbig : r.height > l.height + 1
    · simp only [hrbig, ↓reduceIte]
      cases r with
      | nil => rw [height_nil] at hrbig; omega
      | node rid rh rsz rl rr =>
        rcases hr with ⟨hrl, hrr, hrh, hrl1, hrr1, _⟩
        rw [height_node] at hrbig h1 h2 ⊢
        by_cases hrrge : rr.height ≥ rl.height
        · simp only [hrrge, ↓reduceIte]
          have hL := shapeValid_mkNode (id := id) hl hrl (by omega) (by omega)
          have htop := shapeValid_mkNode (id := rid) hL hrr
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
          refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
            by rw [height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
        · simp only [hrrge, ↓reduceIte]
          cases rl with
          | nil => rw [height_nil] at hrrge; omega
          | node rlid rlh rlsz rll rlr =>
            rcases hrl with ⟨hrll, hrlr, hrlh, _, _, _⟩
            rw [height_node] at hrrge hrl1 hrr1 hrh
            have hL := shapeValid_mkNode (id := id) hl hrll (by omega) (by omega)
            have hR := shapeValid_mkNode (id := rid) hrlr hrr (by omega) (by omega)
            have htop := shapeValid_mkNode (id := rlid) hL hR
              (by rw [height_mkNode, height_mkNode]; omega)
              (by rw [height_mkNode, height_mkNode]; omega)
            refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
    · simp only [hrbig, ↓reduceIte]
      exact ⟨shapeValid_mkNode hl hr (by omega) (by omega), rfl,
        by rw [height_mkNode]; omega, by rw [height_mkNode], fun _ _ => rfl⟩

/-- Single-pass split query on `t : IdAvl` with respect to `target`: returns
`(cntLt, pred?, succ?, steps)`. -/
@[expose] def querySplitAux : IdAvl → (ℕ → ℕ → Bool) → ℕ → Option ℕ → Option ℕ →
    ℕ × Option ℕ × Option ℕ × ℕ
  | nil, _, _, predAcc, succAcc => (0, predAcc, succAcc, 1)
  | node k _ _ l r, cmp, target, predAcc, succAcc =>
    if cmp k target then
      let (cntR, p, q, st) := querySplitAux r cmp target (some k) succAcc
      (l.size + 1 + cntR, p, q, st + 1)
    else
      let (cntL, p, q, st) := querySplitAux l cmp target predAcc (some k)
      (cntL, p, q, st + 1)

/-- Count elements preceding `target` and return immediate predecessor/successor IDs plus steps. -/
@[expose] def querySplit (t : IdAvl) (cmp : ℕ → ℕ → Bool) (target : ℕ) :
    ℕ × Option ℕ × Option ℕ × ℕ :=
  querySplitAux t cmp target none none

lemma querySplitAux_spec {cmp : ℕ → ℕ → Bool} {target : ℕ} :
    ∀ {t : IdAvl}, ShapeValid t →
      t.toList.Pairwise (fun a b => cmp b target = true → cmp a target = true) →
      ∀ (predAcc succAcc : Option ℕ),
      let (cnt, p, q, st) := querySplitAux t cmp target predAcc succAcc
      cnt = (t.toList.filter fun u => cmp u target).length ∧
      p = ((t.toList.filter fun u => cmp u target).getLast?).or predAcc ∧
      q = ((t.toList.filter fun u => !cmp u target).head?).or succAcc ∧
      st ≤ t.height + 1
  | nil, _, _, predAcc, succAcc => by simp [querySplitAux, toList, height_nil]
  | node k h sz l r, ⟨hl, hr, hh, _, _, _⟩, hmono, predAcc, succAcc => by
    have hlsz := hl.size_eq_length
    simp only [toList, List.pairwise_append, List.pairwise_cons] at hmono
    rcases hmono with ⟨hlm, ⟨hk_r, hrm⟩, hl_kr⟩
    dsimp only [querySplitAux]
    by_cases hkt : cmp k target = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hkt h]
      have hallL : ∀ u ∈ l.toList, cmp u target = true := fun u hu =>
        hl_kr u hu k List.mem_cons_self hkt
      have hfltL : l.toList.filter (fun u => cmp u target) = l.toList :=
        List.filter_eq_self.mpr hallL
      have hfltLn : l.toList.filter (fun u => !cmp u target) = [] := by
        rw [List.filter_eq_nil_iff]; intro u hu; simp [hallL u hu]
      have ih := querySplitAux_spec hr hrm (some k) succAcc
      rcases hq : querySplitAux r cmp target (some k) succAcc with ⟨cntR, p, q, st⟩
      rw [hq] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hcntR, hp, hq', hst⟩
      refine ⟨?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · simp only [toList, List.filter_append, List.filter_cons, hkt, ↓reduceIte, hfltL,
          List.length_append, List.length_cons, hlsz, hcntR]
        omega
      · simp only [toList, List.filter_append, List.filter_cons, hkt, ↓reduceIte, hfltL, hp]
        cases hfr : r.toList.filter (fun u => cmp u target) with
        | nil => simp
        | cons a bs =>
          have hne : a :: bs ≠ [] := by simp
          have h1 : (l.toList ++ k :: a :: bs).getLast? = (a :: bs).getLast? := by
            rw [show l.toList ++ k :: a :: bs = (l.toList ++ [k]) ++ a :: bs by simp,
              List.getLast?_append_of_ne_nil _ hne]
          rw [h1]; cases hgl : (a :: bs).getLast? with
          | none => simp [List.getLast?_eq_none_iff] at hgl
          | some z => rfl
      · simp only [toList, List.filter_append, List.filter_cons, hkt, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hfltLn, List.nil_append, hq']
    · rw [ite_eq_right_iff.mpr fun h => absurd h hkt]
      have hktf : cmp k target = false := Bool.eq_false_iff.mpr hkt
      have hallR : ∀ u ∈ r.toList, cmp u target = false := fun u hu =>
        Bool.eq_false_iff.mpr fun h => hkt (hk_r u hu h)
      have hfltR : r.toList.filter (fun u => cmp u target) = [] := by
        rw [List.filter_eq_nil_iff]; intro u hu; simp [hallR u hu]
      have hfltRn : r.toList.filter (fun u => !cmp u target) = r.toList :=
        List.filter_eq_self.mpr fun u hu => by simp [hallR u hu]
      have ih := querySplitAux_spec hl hlm predAcc (some k)
      rcases hq : querySplitAux l cmp target predAcc (some k) with ⟨cntL, p, q, st⟩
      rw [hq] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hcntL, hp, hq', hst⟩
      refine ⟨?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · simp only [toList, List.filter_append, List.filter_cons, hktf, Bool.false_eq_true,
          ↓reduceIte, hfltR, List.append_nil, hcntL]
      · simp only [toList, List.filter_append, List.filter_cons, hktf, Bool.false_eq_true,
          ↓reduceIte, hfltR, List.append_nil, hp]
      · simp only [toList, List.filter_append, List.filter_cons, hktf, Bool.not_false,
          ↓reduceIte, hfltRn, hq']
        cases hfl : l.toList.filter (fun u => !cmp u target) with
        | nil => simp
        | cons a bs => rfl

lemma querySplit_spec {cmp : ℕ → ℕ → Bool} {target : ℕ} {t : IdAvl} (hV : ShapeValid t)
    (hmono : t.toList.Pairwise (fun a b => cmp b target = true → cmp a target = true)) :
    let (cnt, p, q, st) := t.querySplit cmp target
    cnt = (t.toList.filter fun u => cmp u target).length ∧
    p = (t.toList.filter fun u => cmp u target).getLast? ∧
    q = (t.toList.filter fun u => !cmp u target).head? ∧
    st ≤ t.height + 1 := by
  have h := querySplitAux_spec hV hmono none none
  dsimp only [querySplit]
  rcases hq : querySplitAux t cmp target none none with ⟨cnt, p, q, st⟩
  rw [hq] at h; dsimp only at h ⊢
  have hor : ∀ o : Option ℕ, o.or none = o := fun o => by cases o <;> rfl
  rw [hor, hor] at h
  exact h

/-- Insert a fresh ID `x` into `t : IdAvl` ordered by `cmp` (`x ∉ t.toList`). -/
@[expose] def insert : IdAvl → (ℕ → ℕ → Bool) → ℕ → IdAvl × ℕ
  | nil, _, x => (singleton x, 1)
  | node k _ _ l r, cmp, x =>
    if cmp x k then
      let (l', st) := insert l cmp x
      (balance k l' r, st + 2)
    else
      let (r', st) := insert r cmp x
      (balance k l r', st + 2)

lemma insert_spec {cmp : ℕ → ℕ → Bool} {x : ℕ} :
    ∀ {t : IdAvl}, ShapeValid t →
      t.toList.Pairwise (fun a b => cmp x a = true → cmp x b = true) →
      let (t', st) := t.insert cmp x
      ShapeValid t' ∧
      t'.toList = (t.toList.filter fun u => !cmp x u) ++ x :: (t.toList.filter fun u => cmp x u) ∧
      t.height ≤ t'.height ∧
      t'.height ≤ t.height + 1 ∧
      st ≤ 2 * t.height + 1
  | nil, _, _ =>
    ⟨shapeValid_mkNode trivial trivial (by simp [height_nil]) (by simp [height_nil]),
      by simp [singleton, mkNode, toList], by simp [singleton, height_mkNode, height_nil],
      by simp [singleton, height_mkNode, height_nil], by simp [height_nil]⟩
  | node k h sz l r, ⟨hl, hr, hh, h1, h2, _⟩, hmono => by
    simp only [toList, List.pairwise_append, List.pairwise_cons] at hmono
    rcases hmono with ⟨hlm, ⟨hk_r, hrm⟩, hl_kr⟩
    dsimp only [insert]
    by_cases hxk : cmp x k = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hxk h]
      have hallR : ∀ u ∈ r.toList, cmp x u = true := fun u hu => hk_r u hu hxk
      have hfltR : r.toList.filter (fun u => cmp x u) = r.toList :=
        List.filter_eq_self.mpr hallR
      have hfltRn : r.toList.filter (fun u => !cmp x u) = [] := by
        rw [List.filter_eq_nil_iff]; intro u hu; simp [hallR u hu]
      have ih := insert_spec hl hlm
      rcases hi : l.insert cmp x with ⟨l', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hl'V, hl'L, hlo, hhi, hst⟩
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec k hl'V hr (by omega) (by omega)
      refine ⟨hbV, ?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · rw [hbL, hl'L]
        simp only [toList, List.filter_append, List.filter_cons, hxk, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hfltR, hfltRn, List.append_nil, List.append_assoc,
          List.cons_append]
      · rw [height_node, hh]
        by_cases hbal : l'.height ≤ r.height + 1
        · have := hbeq hbal (by omega); omega
        · omega
      · rw [height_node, hh]; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hxk]
      have hxkf : cmp x k = false := Bool.eq_false_iff.mpr hxk
      have hallL : ∀ u ∈ l.toList, cmp x u = false := fun u hu =>
        Bool.eq_false_iff.mpr fun h => hxk (hl_kr u hu k List.mem_cons_self h)
      have hfltL : l.toList.filter (fun u => cmp x u) = [] := by
        rw [List.filter_eq_nil_iff]; intro u hu; simp [hallL u hu]
      have hfltLn : l.toList.filter (fun u => !cmp x u) = l.toList :=
        List.filter_eq_self.mpr fun u hu => by simp [hallL u hu]
      have ih := insert_spec hr hrm
      rcases hi : r.insert cmp x with ⟨r', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hr'V, hr'L, hlo, hhi, hst⟩
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec k hl hr'V (by omega) (by omega)
      refine ⟨hbV, ?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · rw [hbL, hr'L]
        simp only [toList, List.filter_append, List.filter_cons, hxkf, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, hfltL, hfltLn, List.nil_append, List.append_assoc,
          List.cons_append]
      · rw [height_node, hh]
        by_cases hbal : r'.height ≤ l.height + 1
        · have := hbeq (by omega) hbal; omega
        · omega
      · rw [height_node, hh]; omega

end IdAvl

/-! ### Part 2: `CharAvl α` — Alphabet AVL Tree with Cached Subtree Character Sums -/

/-- Height-balanced AVL tree keyed by `key : α` (`[LinearOrder α]`), storing each character's
`IdAvl` and caching subtree height `h`, node count `nodes`, and total element count `subSum`. -/
inductive CharAvl (α : Type*) where
  | nil
  | node (key : α) (tc : IdAvl) (h nodes subSum : ℕ) (l r : CharAvl α)

namespace CharAvl

variable {α : Type*}

/-- Cached AVL height of a `CharAvl`. -/
@[expose] def height : CharAvl α → ℕ
  | nil => 0
  | node _ _ h _ _ _ _ => h

/-- Cached number of distinct character keys in a `CharAvl`. -/
@[expose] def nodeCount : CharAvl α → ℕ
  | nil => 0
  | node _ _ _ n _ _ _ => n

/-- Cached total occurrence count across all character subtrees in a `CharAvl`. -/
@[expose] def subSum : CharAvl α → ℕ
  | nil => 0
  | node _ _ _ _ s _ _ => s

/-- In-order list of `(char, IdAvl)` entries stored in a `CharAvl`. -/
@[expose] def toList : CharAvl α → List (α × IdAvl)
  | nil => []
  | node key tc _ _ _ l r => l.toList ++ (key, tc) :: r.toList

lemma toList_nil : (nil : CharAvl α).toList = [] := rfl

/-- Smart constructor computing cached height, key count, and occurrence sum. -/
@[expose] def mkNode (key : α) (tc : IdAvl) (l r : CharAvl α) : CharAvl α :=
  node key tc (max l.height r.height + 1) (l.nodeCount + r.nodeCount + 1)
    (l.subSum + tc.size + r.subSum) l r

/-- Single-key `CharAvl`. -/
@[expose] def singleton (key : α) (tc : IdAvl) : CharAvl α := mkNode key tc nil nil

lemma height_nil : height (nil : CharAvl α) = 0 := rfl
lemma height_node (key : α) (tc : IdAvl) (h n s : ℕ) (l r : CharAvl α) :
    height (node key tc h n s l r) = h := rfl
lemma height_mkNode (key : α) (tc : IdAvl) (l r : CharAvl α) :
    height (mkNode key tc l r) = max l.height r.height + 1 := rfl
lemma nodeCount_nil : nodeCount (nil : CharAvl α) = 0 := rfl
lemma nodeCount_node (key : α) (tc : IdAvl) (h n s : ℕ) (l r : CharAvl α) :
    nodeCount (node key tc h n s l r) = n := rfl
lemma subSum_nil : subSum (nil : CharAvl α) = 0 := rfl
lemma subSum_node (key : α) (tc : IdAvl) (h n s : ℕ) (l r : CharAvl α) :
    subSum (node key tc h n s l r) = s := rfl
lemma toList_mkNode (key : α) (tc : IdAvl) (l r : CharAvl α) :
    (mkNode key tc l r).toList = l.toList ++ (key, tc) :: r.toList := rfl

/-- Single/double AVL rebalancing constructor for `CharAvl`. -/
@[expose] def balance (key : α) (tc : IdAvl) (l r : CharAvl α) : CharAvl α :=
  if l.height > r.height + 1 then
    match l with
    | node lk ltc _ _ _ ll lr =>
      if ll.height ≥ lr.height then
        mkNode lk ltc ll (mkNode key tc lr r)
      else
        match lr with
        | node lrk lrtc _ _ _ lrl lrr =>
          mkNode lrk lrtc (mkNode lk ltc ll lrl) (mkNode key tc lrr r)
        | nil => mkNode key tc l r
    | nil => mkNode key tc l r
  else if r.height > l.height + 1 then
    match r with
    | node rk rtc _ _ _ rl rr =>
      if rr.height ≥ rl.height then
        mkNode rk rtc (mkNode key tc l rl) rr
      else
        match rl with
        | node rlk rltc _ _ _ rll rlr =>
          mkNode rlk rltc (mkNode key tc l rll) (mkNode rk rtc rlr rr)
        | nil => mkNode key tc l r
    | nil => mkNode key tc l r
  else
    mkNode key tc l r

/-- AVL height-balance and cached-aggregate invariant for `CharAvl`. -/
@[expose] def ShapeValid : CharAvl α → Prop
  | nil => True
  | node _ tc h n s l r =>
    ShapeValid l ∧ ShapeValid r ∧
    h = max l.height r.height + 1 ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
    n = l.nodeCount + r.nodeCount + 1 ∧
    s = l.subSum + tc.size + r.subSum

lemma ShapeValid.subSum_eq_sum : ∀ {t : CharAvl α}, ShapeValid t →
    t.subSum = (t.toList.map fun p => p.2.size).sum
  | nil, _ => rfl
  | node _ tc _ _ _ l r, ⟨hl, hr, _, _, _, _, hs⟩ => by
    rw [subSum_node, hs, toList, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      hl.subSum_eq_sum, hr.subSum_eq_sum]
    dsimp only; omega

lemma ShapeValid.nodeCount_eq_length : ∀ {t : CharAvl α}, ShapeValid t →
    t.nodeCount = t.toList.length
  | nil, _ => rfl
  | node _ _ _ _ _ l r, ⟨hl, hr, _, _, _, hn, _⟩ => by
    rw [nodeCount_node, hn, toList, List.length_append, List.length_cons,
      hl.nodeCount_eq_length, hr.nodeCount_eq_length]
    omega

lemma ShapeValid.two_pow_half_height_le : ∀ {t : CharAvl α}, ShapeValid t →
    2 ^ (t.height / 2) ≤ t.nodeCount + 1
  | nil, _ => by simp [height_nil, nodeCount_nil]
  | node _ _ h n _ l r, ⟨hl, hr, hh, h1, h2, hn, _⟩ => by
    rw [height_node, nodeCount_node, hh, hn]
    set k := (max l.height r.height + 1) / 2
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · have ihl := hl.two_pow_half_height_le
      have ihr := hr.two_pow_half_height_le
      have hp1 : 2 ^ (k - 1) ≤ l.nodeCount + 1 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihl
      have hp2 : 2 ^ (k - 1) ≤ r.nodeCount + 1 :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ihr
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]; ring
      omega

lemma ShapeValid.height_le_two_mul_log {t : CharAvl α} (hV : ShapeValid t) :
    t.height ≤ 2 * Nat.log 2 (t.nodeCount + 1) + 1 := by
  have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) hV.two_pow_half_height_le
  omega

lemma shapeValid_mkNode {key : α} {tc : IdAvl} {l r : CharAvl α} (hl : ShapeValid l)
    (hr : ShapeValid r) (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    ShapeValid (mkNode key tc l r) :=
  ⟨hl, hr, rfl, h1, h2, rfl, rfl⟩

lemma balance_spec (key : α) (tc : IdAvl) {l r : CharAvl α}
    (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 2) :
    ShapeValid (balance key tc l r) ∧
    (balance key tc l r).toList = l.toList ++ (key, tc) :: r.toList ∧
    max l.height r.height ≤ (balance key tc l r).height ∧
    (balance key tc l r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance key tc l r).height = max l.height r.height + 1) := by
  unfold balance
  by_cases hlbig : l.height > r.height + 1
  · simp only [hlbig, ↓reduceIte]
    cases l with
    | nil => rw [height_nil] at hlbig; omega
    | node lk ltc lh ln ls ll lr =>
      rcases hl with ⟨hll, hlr, hlh, hll1, hlr1, _, _⟩
      rw [height_node] at hlbig h1 h2 ⊢
      by_cases hllge : ll.height ≥ lr.height
      · simp only [hllge, ↓reduceIte]
        have hr1 := shapeValid_mkNode (key := key) (tc := tc) hlr hr (by omega) (by omega)
        have htop := shapeValid_mkNode (key := lk) (tc := ltc) hll hr1
          (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
        refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
      · simp only [hllge, ↓reduceIte]
        cases lr with
        | nil => rw [height_nil] at hllge; omega
        | node lrk lrtc lrh lrn lrs lrl lrr =>
          rcases hlr with ⟨hlrl, hlrr, hlrh, _, _, _, _⟩
          rw [height_node] at hllge hll1 hlr1 hlh
          have hL := shapeValid_mkNode (key := lk) (tc := ltc) hll hlrl (by omega) (by omega)
          have hR := shapeValid_mkNode (key := key) (tc := tc) hlrr hr (by omega) (by omega)
          have htop := shapeValid_mkNode (key := lrk) (tc := lrtc) hL hR
            (by rw [height_mkNode, height_mkNode]; omega)
            (by rw [height_mkNode, height_mkNode]; omega)
          refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
  · simp only [hlbig, ↓reduceIte]
    by_cases hrbig : r.height > l.height + 1
    · simp only [hrbig, ↓reduceIte]
      cases r with
      | nil => rw [height_nil] at hrbig; omega
      | node rk rtc rh rn rs rl rr =>
        rcases hr with ⟨hrl, hrr, hrh, hrl1, hrr1, _, _⟩
        rw [height_node] at hrbig h1 h2 ⊢
        by_cases hrrge : rr.height ≥ rl.height
        · simp only [hrrge, ↓reduceIte]
          have hL := shapeValid_mkNode (key := key) (tc := tc) hl hrl (by omega) (by omega)
          have htop := shapeValid_mkNode (key := rk) (tc := rtc) hL hrr
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
          refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
            by rw [height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
        · simp only [hrrge, ↓reduceIte]
          cases rl with
          | nil => rw [height_nil] at hrrge; omega
          | node rlk rltc rlh rln rls rll rlr =>
            rcases hrl with ⟨hrll, hrlr, hrlh, _, _, _, _⟩
            rw [height_node] at hrrge hrl1 hrr1 hrh
            have hL := shapeValid_mkNode (key := key) (tc := tc) hl hrll (by omega) (by omega)
            have hR := shapeValid_mkNode (key := rk) (tc := rtc) hrlr hrr (by omega) (by omega)
            have htop := shapeValid_mkNode (key := rlk) (tc := rltc) hL hR
              (by rw [height_mkNode, height_mkNode]; omega)
              (by rw [height_mkNode, height_mkNode]; omega)
            refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
    · simp only [hrbig, ↓reduceIte]
      exact ⟨shapeValid_mkNode hl hr (by omega) (by omega), rfl,
        by rw [height_mkNode]; omega, by rw [height_mkNode], fun _ _ => rfl⟩

/-- Query character `c` and `activeId` in `t : CharAvl α`: returns
`(cLt, cnt, predId?, succId?, steps)`. -/
@[expose] def query [LinearOrder α] : CharAvl α → α → (ℕ → ℕ → Bool) → ℕ →
    ℕ × ℕ × Option ℕ × Option ℕ × ℕ
  | nil, _, _, _ => (0, 0, none, none, 1)
  | node k tc _ _ _ l r, c, cmp, activeId =>
    if c < k then
      let (cLt, cnt, p, q, st) := query l c cmp activeId
      (cLt, cnt, p, q, st + 1)
    else if k < c then
      let (cLt, cnt, p, q, st) := query r c cmp activeId
      (l.subSum + tc.size + cLt, cnt, p, q, st + 1)
    else
      let (cnt, p, q, st) := tc.querySplit cmp activeId
      (l.subSum, cnt, p, q, st + 1)

lemma query_spec [LinearOrder α] (c : α) {cmp : ℕ → ℕ → Bool} {activeId : ℕ} :
    ∀ {t : CharAvl α}, ShapeValid t →
      t.toList.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ t.toList, p.2.ShapeValid ∧
        p.2.toList.Pairwise (fun a b => cmp b activeId = true → cmp a activeId = true)) →
      let (cLt, cnt, p, q, st) := t.query c cmp activeId
      cLt = ((t.toList.filter fun e => decide (e.1 < c)).map fun e => e.2.size).sum ∧
      (∀ tc, (c, tc) ∈ t.toList →
        cnt = (tc.toList.filter fun u => cmp u activeId).length ∧
        p = (tc.toList.filter fun u => cmp u activeId).getLast? ∧
        q = (tc.toList.filter fun u => !cmp u activeId).head? ∧
        st ≤ t.height + tc.height + 2) ∧
      ((∀ tc, (c, tc) ∉ t.toList) → cnt = 0 ∧ p = none ∧ q = none ∧ st ≤ t.height + 1)
  | nil, _, _, _ => by simp [query, toList, height_nil]
  | node k tc h n s l r, ⟨hl, hr, hh, _, _, _, _⟩, hsort, hids => by
    simp only [toList, List.pairwise_append, List.pairwise_cons] at hsort
    rcases hsort with ⟨hls, ⟨hk_r, hrs⟩, hl_kr⟩
    have hidsL : ∀ e ∈ l.toList, e.2.ShapeValid ∧
        e.2.toList.Pairwise (fun a b => cmp b activeId = true → cmp a activeId = true) :=
      fun e he => hids e (by simp [toList, he])
    have hidsR : ∀ e ∈ r.toList, e.2.ShapeValid ∧
        e.2.toList.Pairwise (fun a b => cmp b activeId = true → cmp a activeId = true) :=
      fun e he => hids e (by simp [toList, he])
    have hidsK := hids (k, tc) (by simp [toList])
    dsimp only [query]
    by_cases hck : c < k
    · rw [ite_eq_left_iff.mpr fun h => absurd hck h]
      have hfltR : r.toList.filter (fun e => decide (e.1 < c)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp [not_lt_of_gt (lt_trans hck (hk_r e he))]
      have ih := query_spec c hl hls hidsL
      rcases hq : l.query c cmp activeId with ⟨cLt, cnt, p, q, st⟩
      rw [hq] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hcLt, hfound, hmiss⟩
      refine ⟨?_, fun tc0 hmem => ?_, fun hnone => ?_⟩
      · simp only [toList, List.filter_append, List.filter_cons, decide_eq_false (not_lt_of_gt hck),
          Bool.false_eq_true, ↓reduceIte, hfltR, List.append_nil, hcLt]
      · have hmemL : (c, tc0) ∈ l.toList := by
          simp only [toList, List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | heq | h2
          · exact h1
          · exact absurd (Prod.mk.inj heq).1 (ne_of_lt hck)
          · exact absurd (hk_r _ h2) (not_lt_of_gt hck)
        obtain ⟨h1, h2, h3, h4⟩ := hfound tc0 hmemL
        exact ⟨h1, h2, h3, by rw [height_node, hh]; omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hmiss (fun tc0 hm => hnone tc0 (by simp [toList, hm]))
        exact ⟨h1, h2, h3, by rw [height_node, hh]; omega⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hck]
      by_cases hkc : k < c
      · rw [ite_eq_left_iff.mpr fun h => absurd hkc h]
        have hfltL : l.toList.filter (fun e => decide (e.1 < c)) = l.toList :=
          List.filter_eq_self.mpr fun e he =>
            decide_eq_true (lt_trans (hl_kr e he (k, tc) List.mem_cons_self) hkc)
        have ih := query_spec c hr hrs hidsR
        rcases hq : r.query c cmp activeId with ⟨cLt, cnt, p, q, st⟩
        rw [hq] at ih; dsimp only at ih ⊢
        rcases ih with ⟨hcLt, hfound, hmiss⟩
        refine ⟨?_, fun tc0 hmem => ?_, fun hnone => ?_⟩
        · simp only [toList, List.filter_append, List.filter_cons, decide_eq_true hkc, ↓reduceIte,
            hfltL, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            hl.subSum_eq_sum, hcLt]
          omega
        · have hmemR : (c, tc0) ∈ r.toList := by
            simp only [toList, List.mem_append, List.mem_cons] at hmem
            rcases hmem with h1 | heq | h2
            · exact absurd (hl_kr _ h1 (k, tc) List.mem_cons_self) (not_lt_of_gt hkc)
            · exact absurd (Prod.mk.inj heq).1 (ne_of_gt hkc)
            · exact h2
          obtain ⟨h1, h2, h3, h4⟩ := hfound tc0 hmemR
          exact ⟨h1, h2, h3, by rw [height_node, hh]; omega⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hmiss (fun tc0 hm => hnone tc0 (by simp [toList, hm]))
          exact ⟨h1, h2, h3, by rw [height_node, hh]; omega⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hkc]
        have hceqk : c = k := le_antisymm (not_lt.mp hkc) (not_lt.mp hck)
        subst hceqk
        have hfltL : l.toList.filter (fun e => decide (e.1 < c)) = l.toList :=
          List.filter_eq_self.mpr fun e he => decide_eq_true (hl_kr e he (c, tc) List.mem_cons_self)
        have hfltR : r.toList.filter (fun e => decide (e.1 < c)) = [] := by
          rw [List.filter_eq_nil_iff]; intro e he; simp [not_lt_of_gt (hk_r e he)]
        have hqs := IdAvl.querySplit_spec hidsK.1 hidsK.2
        rcases hq : tc.querySplit cmp activeId with ⟨cnt, p, q, st⟩
        rw [hq] at hqs; dsimp only at hqs ⊢
        refine ⟨?_, fun tc0 hmem => ?_, fun hnone => absurd (by simp [toList]) (hnone tc)⟩
        · simp only [toList, List.filter_append, List.filter_cons, lt_self_iff_false,
            decide_false, Bool.false_eq_true, ↓reduceIte, hfltL, hfltR, List.append_nil,
            hl.subSum_eq_sum]
        · have htc0 : tc0 = tc := by
            simp only [toList, List.mem_append, List.mem_cons] at hmem
            rcases hmem with h1 | heq | h2
            · exact absurd (hl_kr _ h1 (c, tc) List.mem_cons_self) (lt_irrefl _)
            · exact (Prod.mk.inj heq).2
            · exact absurd (hk_r _ h2) (lt_irrefl _)
          subst htc0
          exact ⟨hqs.1, hqs.2.1, hqs.2.2.1, by rw [height_node, hh]; omega⟩

/-- Insert `activeId` into the `IdAvl` associated with character `c` (creating a new node if
absent). Returns `(updatedTree, steps)`. -/
@[expose] def insertId [LinearOrder α] : CharAvl α → α → (ℕ → ℕ → Bool) → ℕ → CharAvl α × ℕ
  | nil, c, _, activeId => (singleton c (IdAvl.singleton activeId), 1)
  | node k tc _ _ _ l r, c, cmp, activeId =>
    if c < k then
      let (l', st) := insertId l c cmp activeId
      (balance k tc l' r, st + 2)
    else if k < c then
      let (r', st) := insertId r c cmp activeId
      (balance k tc l r', st + 2)
    else
      let (tc', st) := tc.insert cmp activeId
      (mkNode k tc' l r, st + 1)

lemma insertId_spec [LinearOrder α] (c : α) {cmp : ℕ → ℕ → Bool} {activeId : ℕ} :
    ∀ {t : CharAvl α}, ShapeValid t →
      t.toList.Pairwise (fun a b => a.1 < b.1) →
      (∀ p ∈ t.toList, p.2.ShapeValid ∧
        (p.1 = c →
          p.2.toList.Pairwise (fun a b => cmp activeId a = true → cmp activeId b = true))) →
      let (t', st) := t.insertId c cmp activeId
      ShapeValid t' ∧
      t'.toList.Pairwise (fun a b => a.1 < b.1) ∧
      t.height ≤ t'.height ∧
      t'.height ≤ t.height + 1 ∧
      (∀ d, d ≠ c → ∀ tc, (d, tc) ∈ t'.toList ↔ (d, tc) ∈ t.toList) ∧
      (∃ tc', (c, tc') ∈ t'.toList ∧ tc'.ShapeValid ∧
        (((∀ tc, (c, tc) ∉ t.toList) → tc'.toList = [activeId] ∧ st ≤ 2 * t.height + 1) ∧
         (∀ tc, (c, tc) ∈ t.toList →
           tc'.toList = (tc.toList.filter fun u => !cmp activeId u) ++
             activeId :: (tc.toList.filter fun u => cmp activeId u) ∧
           st ≤ 2 * t.height + 2 * tc.height + 2)))
  | nil, _, _, _ => by
    refine ⟨shapeValid_mkNode trivial trivial (by simp [height_nil]) (by simp [height_nil]),
      by simp [singleton, mkNode, toList], by simp [singleton, height_mkNode, height_nil],
      by simp [singleton, height_mkNode, height_nil],
      fun d hdc tc => by simp [singleton, mkNode, toList, hdc],
      ⟨IdAvl.singleton activeId, by simp [singleton, mkNode, toList],
        IdAvl.shapeValid_mkNode trivial trivial
          (by simp [IdAvl.height_nil]) (by simp [IdAvl.height_nil]),
        fun _ => ⟨by simp [IdAvl.singleton, IdAvl.mkNode, IdAvl.toList], by simp [height_nil]⟩,
        fun _ hm => by simp [toList] at hm⟩⟩
  | node k tc h n s l r, ⟨hl, hr, hh, h1, h2, _, _⟩, hsort, hids => by
    simp only [toList, List.pairwise_append, List.pairwise_cons] at hsort
    rcases hsort with ⟨hls, ⟨hk_r, hrs⟩, hl_kr⟩
    have hidsL : ∀ p ∈ l.toList, p.2.ShapeValid ∧
        (p.1 = c →
          p.2.toList.Pairwise (fun a b => cmp activeId a = true → cmp activeId b = true)) :=
      fun p hp => hids p (by simp [toList, hp])
    have hidsR : ∀ p ∈ r.toList, p.2.ShapeValid ∧
        (p.1 = c →
          p.2.toList.Pairwise (fun a b => cmp activeId a = true → cmp activeId b = true)) :=
      fun p hp => hids p (by simp [toList, hp])
    have hidsK := hids (k, tc) (by simp [toList])
    dsimp only [insertId]
    by_cases hck : c < k
    · rw [ite_eq_left_iff.mpr fun h => absurd hck h]
      have ih := insertId_spec c hl hls hidsL
      rcases hi : l.insertId c cmp activeId with ⟨l', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hl'V, hl'S, hlo, hhi, hother, ⟨tc', htc'_mem, htc'V, hmiss, hhit⟩⟩
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec k tc hl'V hr (by omega) (by omega)
      have hkeys_l' : ∀ e ∈ l'.toList, e.1 < k := by
        intro e he
        by_cases hec : e.1 = c
        · exact hec ▸ hck
        · have he_old : e ∈ l.toList := (hother e.1 hec e.2).mp he
          exact hl_kr e he_old (k, tc) List.mem_cons_self
      have hsort' : (balance k tc l' r).toList.Pairwise (fun a b => a.1 < b.1) := by
        rw [hbL, List.pairwise_append, List.pairwise_cons]
        refine ⟨hl'S, ⟨hk_r, hrs⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hkeys_l' a ha
        · exact lt_trans (hkeys_l' a ha) (hk_r b hb')
      refine ⟨hbV, hsort', ?_, by rw [height_node, hh]; omega, ?_,
        ⟨tc', by rw [hbL]; exact List.mem_append_left _ htc'_mem, htc'V,
          fun hnot => ?_, fun tc0 hm => ?_⟩⟩
      · rw [height_node, hh]
        by_cases hbal : l'.height ≤ r.height + 1
        · have := hbeq hbal (by omega); omega
        · omega
      · intro d hdc tc0
        rw [hbL]; simp only [toList, List.mem_append, List.mem_cons, hother d hdc tc0]
      · obtain ⟨hL, hst⟩ := hmiss (fun tc0 hm => hnot tc0 (by simp [toList, hm]))
        exact ⟨hL, by rw [height_node, hh]; omega⟩
      · have hmL : (c, tc0) ∈ l.toList := by
          simp only [toList, List.mem_append, List.mem_cons] at hm
          rcases hm with h1 | heq | h2
          · exact h1
          · exact absurd (Prod.mk.inj heq).1 (ne_of_lt hck)
          · exact absurd (hk_r _ h2) (not_lt_of_gt hck)
        obtain ⟨hL, hst⟩ := hhit tc0 hmL
        exact ⟨hL, by rw [height_node, hh]; omega⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hck]
      by_cases hkc : k < c
      · rw [ite_eq_left_iff.mpr fun h => absurd hkc h]
        have ih := insertId_spec c hr hrs hidsR
        rcases hi : r.insertId c cmp activeId with ⟨r', st⟩
        rw [hi] at ih; dsimp only at ih ⊢
        rcases ih with ⟨hr'V, hr'S, hlo, hhi, hother, ⟨tc', htc'_mem, htc'V, hmiss, hhit⟩⟩
        obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec k tc hl hr'V (by omega) (by omega)
        have hkeys_r' : ∀ e ∈ r'.toList, k < e.1 := by
          intro e he
          by_cases hec : e.1 = c
          · exact hec ▸ hkc
          · have he_old : e ∈ r.toList := (hother e.1 hec e.2).mp he
            exact hk_r e he_old
        have hsort' : (balance k tc l r').toList.Pairwise (fun a b => a.1 < b.1) := by
          rw [hbL, List.pairwise_append, List.pairwise_cons]
          refine ⟨hls, ⟨hkeys_r', hr'S⟩, fun a ha b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hl_kr a ha (k, tc) List.mem_cons_self
          · exact lt_trans (hl_kr a ha (k, tc) List.mem_cons_self) (hkeys_r' b hb')
        refine ⟨hbV, hsort', ?_, by rw [height_node, hh]; omega, ?_,
          ⟨tc', by rw [hbL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ htc'_mem), htc'V,
            fun hnot => ?_, fun tc0 hm => ?_⟩⟩
        · rw [height_node, hh]
          by_cases hbal : r'.height ≤ l.height + 1
          · have := hbeq (by omega) hbal; omega
          · omega
        · intro d hdc tc0
          rw [hbL]; simp only [toList, List.mem_append, List.mem_cons, hother d hdc tc0]
        · obtain ⟨hL, hst⟩ := hmiss (fun tc0 hm => hnot tc0 (by simp [toList, hm]))
          exact ⟨hL, by rw [height_node, hh]; omega⟩
        · have hmR : (c, tc0) ∈ r.toList := by
            simp only [toList, List.mem_append, List.mem_cons] at hm
            rcases hm with h1 | heq | h2
            · exact absurd (hl_kr _ h1 (k, tc) List.mem_cons_self) (not_lt_of_gt hkc)
            · exact absurd (Prod.mk.inj heq).1 (ne_of_gt hkc)
            · exact h2
          obtain ⟨hL, hst⟩ := hhit tc0 hmR
          exact ⟨hL, by rw [height_node, hh]; omega⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hkc]
        have hceqk : c = k := le_antisymm (not_lt.mp hkc) (not_lt.mp hck)
        subst hceqk
        have hins := IdAvl.insert_spec hidsK.1 (hidsK.2 rfl)
        rcases hi : tc.insert cmp activeId with ⟨tc', st⟩
        rw [hi] at hins; dsimp only at hins ⊢
        rcases hins with ⟨htc'V, htc'L, _, _, hst⟩
        have hsort' : (mkNode c tc' l r).toList.Pairwise (fun a b => a.1 < b.1) := by
          rw [toList_mkNode, List.pairwise_append, List.pairwise_cons]
          refine ⟨hls, ⟨hk_r, hrs⟩, fun a ha b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hl_kr a ha (c, tc) List.mem_cons_self
          · exact hl_kr a ha b (List.mem_cons_of_mem _ hb')
        refine ⟨shapeValid_mkNode hl hr h1 h2, hsort',
          by rw [height_mkNode, height_node, hh], by rw [height_mkNode, height_node, hh]; omega,
          fun d hdc tc0 => by
            simp only [toList_mkNode, toList, List.mem_append, List.mem_cons, Prod.mk.injEq, hdc,
              false_and, false_or],
          ⟨tc', by simp [toList_mkNode], htc'V,
            fun hnot => absurd (by simp [toList]) (hnot tc),
            fun tc0 hm => ?_⟩⟩
        have htc0 : tc0 = tc := by
          simp only [toList, List.mem_append, List.mem_cons] at hm
          rcases hm with h1 | heq | h2
          · exact absurd (hl_kr _ h1 (c, tc) List.mem_cons_self) (lt_irrefl _)
          · exact (Prod.mk.inj heq).2
          · exact absurd (hk_r _ h2) (lt_irrefl _)
        subst htc0
        exact ⟨htc'L, by rw [height_node, hh]; omega⟩

end CharAvl

end

end Papers.arxiv_2510_16454
