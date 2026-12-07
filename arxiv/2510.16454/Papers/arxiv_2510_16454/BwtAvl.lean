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

public import Papers.arxiv_2510_16454.CpaCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Implicit-Key Order-Statistic and Dynamic RMQ AVL Tree (`BwtAvl`)

Implements the dynamic balanced range tree for the CPA / LCS array in Section 5.1 (`sec:alphai`,
`main.tex:284-289`), supporting `O(log n)` worst-case `getAtRank`, `rankOf` (via an `O(1)` live
order-maintenance comparator), `rangeMinOpt` (RMQ), `insertAtRank`, and `setLcpAtRank`.

## Main definitions
* `optMin`, `listMinOpt`: `Option ℕ` minimum semigroup with `none = +∞`.
* `BwtAvl`: implicit-key height-balanced AVL tree storing `(id, lcp)` entries with cached height,
  subtree size, and subtree minimum LCP.
* `BwtAvl.ShapeValid`: structural AVL balance, size, and cached-minimum invariant.
* `BwtAvl.getAtRank`, `BwtAvl.rankOf`, `BwtAvl.rangeMinOpt`, `BwtAvl.insertAtRank`,
  `BwtAvl.setLcpAtRank`.

## Main results
* `BwtAvl.ShapeValid.height_le_two_mul_log`: `t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1`.
* `BwtAvl.getAtRank_spec`, `BwtAvl.rankOf_spec`: `O(log n)` worst-case rank/select.
* `BwtAvl.rangeMinOpt_spec`, `BwtAvl.rangeMinOpt_eq_rangeMin`: `O(log n)` worst-case dynamic RMQ.
* `BwtAvl.insertAtRank_spec`, `BwtAvl.setLcpAtRank_spec`: `O(log n)` worst-case structural updates.
-/

namespace Papers.arxiv_2510_16454

public section

/-! ### Optional Minimum Helper (`Option ℕ` Semigroup with `none = +∞`) -/

/-- Minimum on `Option ℕ` where `none` acts as `+∞`. -/
@[expose] def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

lemma optMin_none_left (b : Option ℕ) : optMin none b = b := rfl

lemma optMin_none_right : ∀ (a : Option ℕ), optMin a none = a
  | none => rfl
  | some _ => rfl

lemma optMin_assoc : ∀ (a b c : Option ℕ), optMin (optMin a b) c = optMin a (optMin b c)
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some _, some _, none => rfl
  | some a, some b, some c => by simp [optMin, min_assoc]

/-- Exact minimum of a list `xs : List ℕ` as `Option ℕ` (`none` iff `xs = []`). -/
@[expose] def listMinOpt : List ℕ → Option ℕ
  | [] => none
  | v :: rest => some (rest.foldl min v)

lemma foldl_min_comm (a b : ℕ) : ∀ (xs : List ℕ),
    xs.foldl min (min a b) = min a (xs.foldl min b)
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons, min_assoc]
    exact foldl_min_comm a (min b x) xs

lemma listMinOpt_cons (v : ℕ) (xs : List ℕ) :
    listMinOpt (v :: xs) = optMin (some v) (listMinOpt xs) := by
  cases xs with
  | nil => rfl
  | cons u rest =>
    simp only [listMinOpt, optMin, List.foldl_cons, foldl_min_comm]

lemma listMinOpt_append : ∀ (xs ys : List ℕ),
    listMinOpt (xs ++ ys) = optMin (listMinOpt xs) (listMinOpt ys)
  | [], ys => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, listMinOpt_cons, listMinOpt_append xs ys, optMin_assoc]

lemma listMinOpt_eq_some_rangeMin {xs : List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < xs.length) :
    listMinOpt ((xs.drop lo).take (hi + 1 - lo)) = some (rangeMin xs lo hi) := by
  cases h : (xs.drop lo).take (hi + 1 - lo) with
  | nil =>
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  | cons v rest => rw [rangeMin_eq_foldl_of_cons h]; rfl

/-! ### `BwtAvl` — Implicit-Key Order-Statistic + RMQ AVL Tree -/

/-- Implicit-key height-balanced AVL tree storing `(id, lcp)` entries in CPA rank order, caching
subtree height `h`, subtree size `sz`, and subtree minimum LCP `minLcp`. -/
inductive BwtAvl where
  | nil
  | node (id lcp h sz : ℕ) (minLcp : Option ℕ) (l r : BwtAvl)

namespace BwtAvl

/-- Cached AVL height of a `BwtAvl`. -/
@[expose] def height : BwtAvl → ℕ
  | nil => 0
  | node _ _ h _ _ _ _ => h

/-- Cached node count of a `BwtAvl`. -/
@[expose] def size : BwtAvl → ℕ
  | nil => 0
  | node _ _ _ sz _ _ _ => sz

/-- Cached minimum LCP value over the subtree (`none` on `nil`). -/
@[expose] def minOpt : BwtAvl → Option ℕ
  | nil => none
  | node _ _ _ _ m _ _ => m

/-- In-order list of `(id, lcp)` entries stored in a `BwtAvl`. -/
@[expose] def toList : BwtAvl → List (ℕ × ℕ)
  | nil => []
  | node id lcp _ _ _ l r => l.toList ++ (id, lcp) :: r.toList

/-- Smart constructor computing cached height, size, and subtree minimum LCP. -/
@[expose] def mkNode (id lcp : ℕ) (l r : BwtAvl) : BwtAvl :=
  node id lcp (max l.height r.height + 1) (l.size + r.size + 1)
    (optMin l.minOpt (optMin (some lcp) r.minOpt)) l r

/-- Single-node `BwtAvl` containing `(id, lcp)`. -/
@[expose] def singleton (id lcp : ℕ) : BwtAvl := mkNode id lcp nil nil

lemma toList_nil : nil.toList = [] := rfl

lemma toList_singleton (id lcp : ℕ) : (singleton id lcp).toList = [(id, lcp)] := rfl

lemma height_nil : height nil = 0 := rfl
lemma height_node (id lcp h sz : ℕ) (m : Option ℕ) (l r : BwtAvl) :
    height (node id lcp h sz m l r) = h := rfl
lemma height_mkNode (id lcp : ℕ) (l r : BwtAvl) :
    height (mkNode id lcp l r) = max l.height r.height + 1 := rfl
lemma size_nil : size nil = 0 := rfl
lemma size_node (id lcp h sz : ℕ) (m : Option ℕ) (l r : BwtAvl) :
    size (node id lcp h sz m l r) = sz := rfl
lemma size_mkNode (id lcp : ℕ) (l r : BwtAvl) :
    size (mkNode id lcp l r) = l.size + r.size + 1 := rfl
lemma toList_mkNode (id lcp : ℕ) (l r : BwtAvl) :
    (mkNode id lcp l r).toList = l.toList ++ (id, lcp) :: r.toList := rfl

/-- Single/double AVL rebalancing constructor for `BwtAvl`. -/
@[expose] def balance (id lcp : ℕ) (l r : BwtAvl) : BwtAvl :=
  if l.height > r.height + 1 then
    match l with
    | node lid llcp _ _ _ ll lr =>
      if ll.height ≥ lr.height then
        mkNode lid llcp ll (mkNode id lcp lr r)
      else
        match lr with
        | node lrid lrlcp _ _ _ lrl lrr =>
          mkNode lrid lrlcp (mkNode lid llcp ll lrl) (mkNode id lcp lrr r)
        | nil => mkNode id lcp l r
    | nil => mkNode id lcp l r
  else if r.height > l.height + 1 then
    match r with
    | node rid rlcp _ _ _ rl rr =>
      if rr.height ≥ rl.height then
        mkNode rid rlcp (mkNode id lcp l rl) rr
      else
        match rl with
        | node rlid rllcp _ _ _ rll rlr =>
          mkNode rlid rllcp (mkNode id lcp l rll) (mkNode rid rlcp rlr rr)
        | nil => mkNode id lcp l r
    | nil => mkNode id lcp l r
  else
    mkNode id lcp l r

/-- Structural AVL + cached-size + cached-minimum invariant. -/
@[expose] def ShapeValid : BwtAvl → Prop
  | nil => True
  | node _ lcp h sz m l r =>
    ShapeValid l ∧ ShapeValid r ∧
    h = max l.height r.height + 1 ∧
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
    sz = l.size + r.size + 1 ∧
    m = optMin l.minOpt (optMin (some lcp) r.minOpt)

lemma ShapeValid.size_eq_length : ∀ {t : BwtAvl}, ShapeValid t → t.size = t.toList.length
  | nil, _ => rfl
  | node _ _ _ _ _ l r, ⟨hl, hr, _, _, _, hsz, _⟩ => by
    rw [size_node, hsz, toList, List.length_append, List.length_cons,
      hl.size_eq_length, hr.size_eq_length]
    omega

lemma ShapeValid.minOpt_eq_listMinOpt : ∀ {t : BwtAvl}, ShapeValid t →
    t.minOpt = listMinOpt (t.toList.map Prod.snd)
  | nil, _ => rfl
  | node _ lcp _ _ _ l r, ⟨hl, hr, _, _, _, _, hm⟩ => by
    rw [minOpt, hm, toList, List.map_append, List.map_cons, listMinOpt_append, listMinOpt_cons,
      hl.minOpt_eq_listMinOpt, hr.minOpt_eq_listMinOpt]

lemma ShapeValid.two_pow_half_height_le : ∀ {t : BwtAvl}, ShapeValid t →
    2 ^ (t.height / 2) ≤ t.size + 1
  | nil, _ => by simp [height_nil, size_nil]
  | node _ _ h sz _ l r, ⟨hl, hr, hh, h1, h2, hsz, _⟩ => by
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

lemma ShapeValid.height_le_two_mul_log {t : BwtAvl} (hV : ShapeValid t) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have h1 := Nat.le_log_of_pow_le (by omega : 1 < 2) hV.two_pow_half_height_le
  omega

lemma shapeValid_mkNode {id lcp : ℕ} {l r : BwtAvl} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 1) (h2 : r.height ≤ l.height + 1) :
    ShapeValid (mkNode id lcp l r) :=
  ⟨hl, hr, rfl, h1, h2, rfl, rfl⟩

lemma balance_spec (id lcp : ℕ) {l r : BwtAvl} (hl : ShapeValid l) (hr : ShapeValid r)
    (h1 : l.height ≤ r.height + 2) (h2 : r.height ≤ l.height + 2) :
    ShapeValid (balance id lcp l r) ∧
    (balance id lcp l r).toList = l.toList ++ (id, lcp) :: r.toList ∧
    max l.height r.height ≤ (balance id lcp l r).height ∧
    (balance id lcp l r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance id lcp l r).height = max l.height r.height + 1) := by
  unfold balance
  by_cases hlbig : l.height > r.height + 1
  · simp only [hlbig, ↓reduceIte]
    cases l with
    | nil => rw [height_nil] at hlbig; omega
    | node lid llcp lh lsz lm ll lr =>
      rcases hl with ⟨hll, hlr, hlh, hll1, hlr1, _, _⟩
      rw [height_node] at hlbig h1 h2 ⊢
      by_cases hllge : ll.height ≥ lr.height
      · simp only [hllge, ↓reduceIte]
        have hr1 := shapeValid_mkNode (id := id) (lcp := lcp) hlr hr (by omega) (by omega)
        have htop := shapeValid_mkNode (id := lid) (lcp := llcp) hll hr1
          (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
        refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
          by rw [height_mkNode, height_mkNode]; omega,
          by rw [height_mkNode, height_mkNode]; omega, fun h _ => by omega⟩
      · simp only [hllge, ↓reduceIte]
        cases lr with
        | nil => rw [height_nil] at hllge; omega
        | node lrid lrlcp lrh lrsz lrm lrl lrr =>
          rcases hlr with ⟨hlrl, hlrr, hlrh, _, _, _, _⟩
          rw [height_node] at hllge hll1 hlr1 hlh
          have hL := shapeValid_mkNode (id := lid) (lcp := llcp) hll hlrl (by omega) (by omega)
          have hR := shapeValid_mkNode (id := id) (lcp := lcp) hlrr hr (by omega) (by omega)
          have htop := shapeValid_mkNode (id := lrid) (lcp := lrlcp) hL hR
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
      | node rid rlcp rh rsz rm rl rr =>
        rcases hr with ⟨hrl, hrr, hrh, hrl1, hrr1, _, _⟩
        rw [height_node] at hrbig h1 h2 ⊢
        by_cases hrrge : rr.height ≥ rl.height
        · simp only [hrrge, ↓reduceIte]
          have hL := shapeValid_mkNode (id := id) (lcp := lcp) hl hrl (by omega) (by omega)
          have htop := shapeValid_mkNode (id := rid) (lcp := rlcp) hL hrr
            (by rw [height_mkNode]; omega) (by rw [height_mkNode]; omega)
          refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
            by rw [height_mkNode, height_mkNode]; omega,
            by rw [height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
        · simp only [hrrge, ↓reduceIte]
          cases rl with
          | nil => rw [height_nil] at hrrge; omega
          | node rlid rllcp rlh rlsz rlm rll rlr =>
            rcases hrl with ⟨hrll, hrlr, hrlh, _, _, _, _⟩
            rw [height_node] at hrrge hrl1 hrr1 hrh
            have hL := shapeValid_mkNode (id := id) (lcp := lcp) hl hrll (by omega) (by omega)
            have hR := shapeValid_mkNode (id := rid) (lcp := rlcp) hrlr hrr (by omega) (by omega)
            have htop := shapeValid_mkNode (id := rlid) (lcp := rllcp) hL hR
              (by rw [height_mkNode, height_mkNode]; omega)
              (by rw [height_mkNode, height_mkNode]; omega)
            refine ⟨htop, by simp [toList_mkNode, toList, List.append_assoc],
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega,
              by rw [height_mkNode, height_mkNode, height_mkNode]; omega, fun _ h => by omega⟩
    · simp only [hrbig, ↓reduceIte]
      exact ⟨shapeValid_mkNode hl hr (by omega) (by omega), rfl,
        by rw [height_mkNode]; omega, by rw [height_mkNode], fun _ _ => rfl⟩

/-- Order-statistic lookup: returns `(some id, steps)` for 0-based rank `r < t.size`. -/
@[expose] def getAtRank : BwtAvl → ℕ → Option ℕ × ℕ
  | nil, _ => (none, 1)
  | node id _ _ _ _ l r, k =>
    if k < l.size then
      let (res, st) := getAtRank l k
      (res, st + 1)
    else if k = l.size then
      (some id, 1)
    else
      let (res, st) := getAtRank r (k - l.size - 1)
      (res, st + 1)

lemma getAtRank_spec : ∀ {t : BwtAvl}, ShapeValid t → ∀ {k : ℕ} (hk : k < t.toList.length),
    let (res, st) := t.getAtRank k
    res = some (t.toList[k]'hk).1 ∧ st ≤ t.height + 1
  | nil, _, _, hk => by simp [toList] at hk
  | node id lcp h sz m l r, ⟨hl, hr, hh, _, _, _, _⟩, k, hk => by
    have hlsz := hl.size_eq_length
    dsimp only [getAtRank]
    by_cases hlt : k < l.size
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      have hkL : k < l.toList.length := hlsz ▸ hlt
      have ih := getAtRank_spec hl hkL
      rcases hg : l.getAtRank k with ⟨res, st⟩
      rw [hg] at ih; dsimp only at ih ⊢
      refine ⟨?_, by rw [height_node, hh]; omega⟩
      rw [ih.1]; congr 1
      simp only [toList, List.getElem_append_left hkL]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
      by_cases heq : k = l.size
      · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        simp only [toList]
        rw [List.getElem_append_right (by omega)]
        simp [show k - l.toList.length = 0 by omega]
      · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
        have hkR : k - l.size - 1 < r.toList.length := by
          simp only [toList, List.length_append, List.length_cons] at hk; omega
        have ih := getAtRank_spec hr hkR
        rcases hg : r.getAtRank (k - l.size - 1) with ⟨res, st⟩
        rw [hg] at ih; dsimp only at ih ⊢
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        rw [ih.1]; congr 1
        simp only [toList]
        rw [List.getElem_append_right (by omega)]
        have hpos : k - l.toList.length = (k - l.size - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]

/-- Compute the 0-based rank of `target` in `t` using an `O(1)` live comparator `cmp`. -/
@[expose] def rankOf : BwtAvl → (ℕ → ℕ → Bool) → ℕ → ℕ × ℕ
  | nil, _, _ => (0, 1)
  | node id _ _ _ _ l r, cmp, target =>
    if target == id then
      (l.size, 1)
    else if cmp target id then
      let (rk, st) := rankOf l cmp target
      (rk, st + 1)
    else
      let (rk, st) := rankOf r cmp target
      (l.size + 1 + rk, st + 1)

lemma rankOf_spec {cmp : ℕ → ℕ → Bool} {target : ℕ} :
    ∀ {t : BwtAvl}, ShapeValid t →
      let ids := t.toList.map Prod.fst
      ids.Nodup →
      target ∈ ids →
      (∀ u ∈ ids, cmp target u = true ↔ ids.idxOf target < ids.idxOf u) →
      let (rk, st) := t.rankOf cmp target
      rk = ids.idxOf target ∧ st ≤ t.height + 1
  | nil, _, _, hmem, _ => by simp [toList] at hmem
  | node id lcp h sz m l r, ⟨hl, hr, hh, _, _, _, _⟩, hnd, hmem, hcmp => by
    have hlsz := hl.size_eq_length
    have hids : (node id lcp h sz m l r).toList.map Prod.fst =
        l.toList.map Prod.fst ++ id :: r.toList.map Prod.fst := by
      simp [toList]
    have hnd' : (l.toList.map Prod.fst ++ id :: r.toList.map Prod.fst).Nodup := hids ▸ hnd
    rw [List.nodup_append, List.nodup_cons] at hnd'
    have hid_not_l : id ∉ l.toList.map Prod.fst := fun hm =>
      hnd'.2.2 id hm id List.mem_cons_self rfl
    have hidx_id : ((node id lcp h sz m l r).toList.map Prod.fst).idxOf id = l.size := by
      rw [hids, List.idxOf_append_of_notMem hid_not_l, List.idxOf_cons_self, List.length_map, hlsz]
      omega
    dsimp only [rankOf]
    by_cases heq : (target == id) = true
    · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
      have ht : target = id := beq_iff_eq.mp heq
      subst ht
      exact ⟨hidx_id.symm, by rw [height_node, hh]; omega⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
      have hne : target ≠ id := fun h => heq (beq_iff_eq.mpr h)
      have hid_mem : id ∈ (node id lcp h sz m l r).toList.map Prod.fst := by rw [hids]; simp
      have hmem' : target ∈ l.toList.map Prod.fst ∨ target ∈ r.toList.map Prod.fst := by
        rw [hids] at hmem
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd rfl hne
        · exact Or.inr h2
      by_cases hlt : cmp target id = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
        have hidx_lt : ((node id lcp h sz m l r).toList.map Prod.fst).idxOf target < l.size := by
          rw [← hidx_id]; exact (hcmp id hid_mem).mp hlt
        have ht_in_l : target ∈ l.toList.map Prod.fst := by
          rcases hmem' with h1 | h2
          · exact h1
          · exfalso
            have hnot_l : target ∉ l.toList.map Prod.fst := fun hm =>
              hnd'.2.2 target hm target (List.mem_cons_of_mem _ h2) rfl
            rw [hids, List.idxOf_append_of_notMem hnot_l, List.length_map, hlsz] at hidx_lt
            omega
        have hcmp_l : ∀ u ∈ l.toList.map Prod.fst,
            cmp target u = true ↔
              (l.toList.map Prod.fst).idxOf target < (l.toList.map Prod.fst).idxOf u := by
          intro u hu
          have h1 := hcmp u (by rw [hids]; exact List.mem_append_left _ hu)
          rw [hids, List.idxOf_append_of_mem ht_in_l, List.idxOf_append_of_mem hu] at h1
          exact h1
        have ih := rankOf_spec hl hnd'.1 ht_in_l hcmp_l
        rcases hrk : l.rankOf cmp target with ⟨rk, st⟩
        rw [hrk] at ih; dsimp only at ih ⊢
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        rw [ih.1, hids, List.idxOf_append_of_mem ht_in_l]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        have hidx_ge : l.size < ((node id lcp h sz m l r).toList.map Prod.fst).idxOf target := by
          have hnot_lt :
              ¬ (((node id lcp h sz m l r).toList.map Prod.fst).idxOf target < l.size) := by
            rw [← hidx_id]; exact fun h => hlt ((hcmp id hid_mem).mpr h)
          have hne_idx :
              ((node id lcp h sz m l r).toList.map Prod.fst).idxOf target ≠ l.size := by
            rw [← hidx_id]; intro he
            have h1 := List.idxOf_lt_length_iff.mpr hmem
            have h2 := List.idxOf_lt_length_iff.mpr hid_mem
            have hg1 := List.getElem_idxOf h1
            have hg2 := List.getElem_idxOf h2
            exact hne (by simp_all)
          omega
        have ht_in_r : target ∈ r.toList.map Prod.fst := by
          rcases hmem' with h1 | h2
          · exfalso
            rw [hids, List.idxOf_append_of_mem h1] at hidx_ge
            have := List.idxOf_lt_length_iff.mpr h1
            rw [List.length_map, ← hlsz] at this; omega
          · exact h2
        have ht_not_l : target ∉ l.toList.map Prod.fst := fun hm =>
          hnd'.2.2 target hm target (List.mem_cons_of_mem _ ht_in_r) rfl
        have hcons_ne : ∀ (a b : ℕ) (xs : List ℕ), a ≠ b → (a :: xs).idxOf b = xs.idxOf b + 1 := by
          intro a b xs hab
          simp [List.idxOf_cons, beq_false_of_ne hab]
        have hcmp_r : ∀ u ∈ r.toList.map Prod.fst,
            cmp target u = true ↔
              (r.toList.map Prod.fst).idxOf target < (r.toList.map Prod.fst).idxOf u := by
          intro u hu
          have hu_not_l : u ∉ l.toList.map Prod.fst := fun hm =>
            hnd'.2.2 u hm u (List.mem_cons_of_mem _ hu) rfl
          have hu_ne_id : u ≠ id := fun heq => hnd'.2.1.1 (heq ▸ hu)
          have h1 := hcmp u (by
            rw [hids]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu))
          rw [hids, List.idxOf_append_of_notMem ht_not_l, List.idxOf_append_of_notMem hu_not_l,
            hcons_ne id target _ (Ne.symm hne), hcons_ne id u _ (Ne.symm hu_ne_id)] at h1
          simpa using h1
        have ih := rankOf_spec hr hnd'.2.1.2 ht_in_r hcmp_r
        rcases hrk : r.rankOf cmp target with ⟨rk, st⟩
        rw [hrk] at ih; dsimp only at ih ⊢
        refine ⟨?_, by rw [height_node, hh]; omega⟩
        rw [ih.1, hids, List.idxOf_append_of_notMem ht_not_l,
          hcons_ne id target _ (Ne.symm hne), List.length_map, hlsz]
        omega

/-- Inclusive range minimum query on `[lo, hi]` (0-based ranks) returning `(Option ℕ, steps)`. -/
@[expose] def rangeMinOpt : BwtAvl → ℕ → ℕ → Option ℕ × ℕ
  | nil, _, _ => (none, 1)
  | node _ lcp _ sz m l r, lo, hi =>
    if hi < lo || sz ≤ lo then
      (none, 1)
    else if lo == 0 && sz - 1 ≤ hi then
      (m, 1)
    else
      let lsz := l.size
      let (ml, stL) :=
        if lo < lsz then rangeMinOpt l lo (min hi (lsz - 1)) else (none, 0)
      let mm := if lo ≤ lsz && lsz ≤ hi then some lcp else none
      let (mr, stR) :=
        if lsz < hi then rangeMinOpt r (lo - (lsz + 1)) (hi - (lsz + 1)) else (none, 0)
      (optMin ml (optMin mm mr), stL + stR + 1)

private lemma slice_append_cons (L R : List ℕ) (v lo hi : ℕ) :
    ((L ++ v :: R).drop lo).take (hi + 1 - lo) =
      (if lo < L.length ∧ lo ≤ hi then
        (L.drop lo).take (min hi (L.length - 1) + 1 - lo) else []) ++
      (if lo ≤ L.length ∧ L.length ≤ hi then [v] else []) ++
      (if L.length < hi ∧ lo ≤ hi then
        (R.drop (lo - (L.length + 1))).take
          (hi - (L.length + 1) + 1 - (lo - (L.length + 1))) else []) := by
  by_cases hbad : hi < lo
  · have h0 : hi + 1 - lo = 0 := by omega
    have hnot : ¬ (lo ≤ hi) := by omega
    have hnot2 : ¬ (lo ≤ L.length ∧ L.length ≤ hi) := by omega
    simp [h0, hnot, hnot2]
  · have hle : lo ≤ hi := by omega
    simp only [hle, and_true]
    rw [List.drop_append, List.take_append]
    have hL : (L.drop lo).take (hi + 1 - lo) =
        if lo < L.length then (L.drop lo).take (min hi (L.length - 1) + 1 - lo) else [] := by
      by_cases h1 : lo < L.length
      · simp only [h1, ↓reduceIte]
        have hlen : (L.drop lo).length = L.length - lo := List.length_drop
        by_cases h2 : hi ≤ L.length - 1
        · rw [Nat.min_eq_left h2]
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]
      · have hge : L.length ≤ lo := by omega
        simp [h1, List.drop_eq_nil_of_le hge]
    rw [hL]
    have hsub : hi + 1 - lo - (L.drop lo).length =
        if lo ≤ L.length then hi + 1 - L.length else hi + 1 - lo := by
      simp only [List.length_drop]; split_ifs <;> omega
    rw [hsub]
    by_cases hloL : lo ≤ L.length
    · simp only [hloL, ↓reduceIte, true_and, Nat.sub_eq_zero_of_le hloL, List.drop_zero]
      by_cases hhiL : L.length ≤ hi
      · simp only [hhiL, ↓reduceIte]
        have hpos : hi + 1 - L.length = (hi - L.length) + 1 := by omega
        rw [hpos, List.take_succ_cons]
        by_cases hgt : L.length < hi
        · have hsub1 : lo - (L.length + 1) = 0 := by omega
          have hsub2 : hi - L.length = hi - (L.length + 1) + 1 - 0 := by omega
          simp [hgt, hsub1, hsub2, List.append_assoc]
        · have heq : hi = L.length := by omega
          simp [heq]
      · have h0 : hi + 1 - L.length = 0 := by omega
        have hngt : ¬ (L.length < hi) := by omega
        simp [hhiL, h0, hngt]
    · have hgt : L.length < hi := by omega
      have hnotlt : ¬ (lo < L.length) := by omega
      have hne0 : lo - L.length = (lo - (L.length + 1)) + 1 := by omega
      have hlenR : hi + 1 - lo = hi - (L.length + 1) + 1 - (lo - (L.length + 1)) := by omega
      simp only [hnotlt, hloL, hgt, ↓reduceIte, false_and, List.nil_append, List.append_nil,
        hne0, List.drop_succ_cons, hlenR]

private lemma rangeMinOpt_full_steps {t : BwtAvl} {lo hi : ℕ}
    (h0 : lo = 0) (hhi : t.size - 1 ≤ hi) :
    (t.rangeMinOpt lo hi).2 ≤ 1 := by
  cases t with
  | nil => simp [rangeMinOpt]
  | node id lcp h sz m l r =>
    rw [size_node] at hhi
    subst h0
    dsimp only [rangeMinOpt]
    by_cases h1 : (hi < 0 || sz ≤ 0) = true
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      have h2 : (0 == 0 && sz - 1 ≤ hi) = true := by simp [hhi]
      rw [ite_eq_left_iff.mpr fun h => absurd h2 h]

lemma rangeMinOpt_spec : ∀ {t : BwtAvl}, ShapeValid t → ∀ (lo hi : ℕ),
    let (res, st) := t.rangeMinOpt lo hi
    res = listMinOpt (((t.toList.map Prod.snd).drop lo).take (hi + 1 - lo)) ∧
    (lo = 0 ∨ t.size - 1 ≤ hi → st ≤ 2 * t.height + 1) ∧
    st ≤ 4 * t.height + 1
  | nil, _, lo, hi => by simp [rangeMinOpt, toList, listMinOpt, height_nil]
  | node id lcp h sz m l r, hV, lo, hi => by
    rcases hV with ⟨hl, hr, hh, h1, h2, hsz, hm⟩
    have hVself : ShapeValid (node id lcp h sz m l r) := ⟨hl, hr, hh, h1, h2, hsz, hm⟩
    have hlsz := hl.size_eq_length
    have hmap : (node id lcp h sz m l r).toList.map Prod.snd =
        l.toList.map Prod.snd ++ lcp :: r.toList.map Prod.snd := by simp [toList]
    dsimp only [rangeMinOpt]
    by_cases hbad : hi < lo ∨ sz ≤ lo
    · have hbb : (hi < lo || sz ≤ lo) = true := by simp [hbad]
      rw [ite_eq_left_iff.mpr fun h => absurd hbb h]
      refine ⟨?_, fun _ => by rw [height_node, hh]; omega, by rw [height_node, hh]; omega⟩
      rcases hbad with hlt | hge
      · have h0 : hi + 1 - lo = 0 := by omega
        simp [h0, listMinOpt]
      · have hlen : ((node id lcp h sz m l r).toList.map Prod.snd).length = sz := by
          rw [List.length_map, ← hVself.size_eq_length, size_node]
        have hnil : ((node id lcp h sz m l r).toList.map Prod.snd).drop lo = [] :=
          List.drop_eq_nil_of_le (by omega)
        simp [hnil, listMinOpt]
    · have hbb : ¬ ((hi < lo || sz ≤ lo) = true) := by simp [hbad]
      rw [ite_eq_right_iff.mpr fun h => absurd h hbb]
      have hlo_le_hi : lo ≤ hi := by omega
      have hlo_lt_sz : lo < sz := by omega
      by_cases hfull : lo = 0 ∧ sz - 1 ≤ hi
      · have hfb : (lo == 0 && sz - 1 ≤ hi) = true := by simp [hfull]
        rw [ite_eq_left_iff.mpr fun h => absurd hfb h]
        refine ⟨?_, fun _ => by rw [height_node, hh]; omega, by rw [height_node, hh]; omega⟩
        have hm' := hVself.minOpt_eq_listMinOpt
        have hlen : ((node id lcp h sz m l r).toList.map Prod.snd).length = sz := by
          rw [List.length_map, ← hVself.size_eq_length, size_node]
        rw [hfull.1, List.drop_zero, List.take_of_length_le (by omega)]
        exact hm'
      · have hfb : ¬ ((lo == 0 && sz - 1 ≤ hi) = true) := by
          intro h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h; exact hfull h
        rw [ite_eq_right_iff.mpr fun h => absurd h hfb]
        dsimp only
        have ihL := rangeMinOpt_spec hl lo (min hi (l.size - 1))
        rcases hL : l.rangeMinOpt lo (min hi (l.size - 1)) with ⟨ml0, stL0⟩
        rw [hL] at ihL; dsimp only at ihL
        have ihR := rangeMinOpt_spec hr (lo - (l.size + 1)) (hi - (l.size + 1))
        rcases hR : r.rangeMinOpt (lo - (l.size + 1)) (hi - (l.size + 1)) with ⟨mr0, stR0⟩
        rw [hR] at ihR; dsimp only at ihR
        set ml := if lo < l.size then ml0 else none
        set stL := if lo < l.size then stL0 else 0
        set mm := if (lo ≤ l.size && l.size ≤ hi) = true then some lcp else none
        set mr := if l.size < hi then mr0 else none
        set stR := if l.size < hi then stR0 else 0
        have hpairL :
            (if lo < l.size then (ml0, stL0) else (none, 0)) = (ml, stL) := by
          by_cases hc : lo < l.size <;> simp [hc, ml, stL]
        have hpairR :
            (if l.size < hi then (mr0, stR0) else (none, 0)) = (mr, stR) := by
          by_cases hc : l.size < hi <;> simp [hc, mr, stR]
        rw [hpairL, hpairR]; dsimp only
        refine ⟨?_, fun hedge => ?_, ?_⟩
        · rw [hmap, slice_append_cons, listMinOpt_append, listMinOpt_append, optMin_assoc]
          have hll : (l.toList.map Prod.snd).length = l.size := by rw [List.length_map, hlsz]
          rw [hll]
          have hml_eq : ml = listMinOpt (if lo < l.size ∧ lo ≤ hi then
              ((l.toList.map Prod.snd).drop lo).take (min hi (l.size - 1) + 1 - lo) else []) := by
            by_cases hc : lo < l.size
            · simp [ml, hc, hlo_le_hi, ihL.1]
            · simp [ml, hc, listMinOpt]
          have hmm_eq : mm = listMinOpt (if lo ≤ l.size ∧ l.size ≤ hi then [lcp] else []) := by
            by_cases hc : lo ≤ l.size ∧ l.size ≤ hi <;> simp [mm, hc, listMinOpt]
          have hmr_eq : mr = listMinOpt (if l.size < hi ∧ lo ≤ hi then
              ((r.toList.map Prod.snd).drop (lo - (l.size + 1))).take
                (hi - (l.size + 1) + 1 - (lo - (l.size + 1))) else []) := by
            by_cases hc : l.size < hi
            · simp [mr, hc, hlo_le_hi, ihR.1]
            · simp [mr, hc, listMinOpt]
          rw [hml_eq, hmm_eq, hmr_eq]
        · rcases hedge with rfl | hhi_big
          · by_cases hlt : l.size < hi
            · have hstL1 : stL ≤ 1 := by
                by_cases h0 : 0 < l.size
                · simp only [stL, h0, ↓reduceIte]
                  have := rangeMinOpt_full_steps (t := l) rfl
                    (by omega : l.size - 1 ≤ min hi (l.size - 1))
                  rw [hL] at this; exact this
                · simp [stL, h0]
              have hstR1 : stR ≤ 2 * r.height + 1 := by
                simp only [stR, hlt, ↓reduceIte]
                exact ihR.2.1 (Or.inl (by omega))
              rw [height_node, hh]; omega
            · have hstR0 : stR = 0 := by simp [stR, hlt]
              have hstL1 : stL ≤ 2 * l.height + 1 := by
                by_cases h0 : 0 < l.size
                · simp only [stL, h0, ↓reduceIte]; exact ihL.2.1 (Or.inl rfl)
                · simp [stL, h0]
              rw [height_node, hh]; omega
          · rw [size_node] at hhi_big
            by_cases hlt : lo < l.size
            · have hstR1 : stR ≤ 1 := by
                by_cases hgt : l.size < hi
                · simp only [stR, hgt, ↓reduceIte]
                  have := rangeMinOpt_full_steps (t := r) (lo := lo - (l.size + 1))
                    (hi := hi - (l.size + 1)) (by omega) (by omega)
                  rw [hR] at this; exact this
                · simp [stR, hgt]
              have hstL1 : stL ≤ 2 * l.height + 1 := by
                simp only [stL, hlt, ↓reduceIte]
                exact ihL.2.1 (Or.inr (by omega))
              rw [height_node, hh]; omega
            · have hstL0 : stL = 0 := by simp [stL, hlt]
              have hstR1 : stR ≤ 2 * r.height + 1 := by
                by_cases hgt : l.size < hi
                · simp only [stR, hgt, ↓reduceIte]; exact ihR.2.1 (Or.inr (by omega))
                · simp [stR, hgt]
              rw [height_node, hh]; omega
        · by_cases hsplit : lo < l.size ∧ l.size < hi
          · have hstL1 : stL ≤ 2 * l.height + 1 := by
              simp only [stL, hsplit.1, ↓reduceIte]; exact ihL.2.1 (Or.inr (by omega))
            have hstR1 : stR ≤ 2 * r.height + 1 := by
              simp only [stR, hsplit.2, ↓reduceIte]; exact ihR.2.1 (Or.inl (by omega))
            rw [height_node, hh]; omega
          · by_cases hL1 : lo < l.size
            · have hR0 : ¬ (l.size < hi) := fun h => hsplit ⟨hL1, h⟩
              have hstR0 : stR = 0 := by simp [stR, hR0]
              have hstL1 : stL ≤ 4 * l.height + 1 := by
                simp only [stL, hL1, ↓reduceIte]; exact ihL.2.2
              rw [height_node, hh]; omega
            · have hstL0 : stL = 0 := by simp [stL, hL1]
              have hstR1 : stR ≤ 4 * r.height + 1 := by
                by_cases hR1 : l.size < hi
                · simp only [stR, hR1, ↓reduceIte]; exact ihR.2.2
                · simp [stR, hR1]
              rw [height_node, hh]; omega

lemma rangeMinOpt_eq_rangeMin {t : BwtAvl} (hV : ShapeValid t) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < t.toList.length) :
    (t.rangeMinOpt lo hi).1 = some (rangeMin (t.toList.map Prod.snd) lo hi) := by
  rw [(rangeMinOpt_spec hV lo hi).1]
  exact listMinOpt_eq_some_rangeMin hlo (by simpa using hhi)

/-- Insert `(newId, newLcp)` at 0-based rank `r` (`0 ≤ r ≤ t.size`). -/
@[expose] def insertAtRank : BwtAvl → ℕ → ℕ → ℕ → BwtAvl × ℕ
  | nil, _, newId, newLcp => (singleton newId newLcp, 1)
  | node id lcp _ _ _ l r, k, newId, newLcp =>
    if k ≤ l.size then
      let (l', st) := insertAtRank l k newId newLcp
      (balance id lcp l' r, st + 2)
    else
      let (r', st) := insertAtRank r (k - l.size - 1) newId newLcp
      (balance id lcp l r', st + 2)

lemma insertAtRank_spec : ∀ {t : BwtAvl}, ShapeValid t → ∀ {k : ℕ}, k ≤ t.toList.length →
    ∀ (newId newLcp : ℕ),
    let (t', st) := t.insertAtRank k newId newLcp
    ShapeValid t' ∧
    t'.toList = t.toList.take k ++ (newId, newLcp) :: t.toList.drop k ∧
    t.height ≤ t'.height ∧
    t'.height ≤ t.height + 1 ∧
    st ≤ 2 * t.height + 1
  | nil, _, k, hk, newId, newLcp => by
    have hk0 : k = 0 := by simp [toList] at hk; omega
    subst hk0
    exact ⟨shapeValid_mkNode trivial trivial (by simp [height_nil]) (by simp [height_nil]),
      rfl, by simp [singleton, height_mkNode, height_nil],
      by simp [singleton, height_mkNode, height_nil], by simp [height_nil]⟩
  | node id lcp h sz m l r, ⟨hl, hr, hh, h1, h2, _, _⟩, k, hk, newId, newLcp => by
    have hlsz := hl.size_eq_length
    dsimp only [insertAtRank]
    by_cases hle : k ≤ l.size
    · rw [ite_eq_left_iff.mpr fun h => absurd hle h]
      have hkL : k ≤ l.toList.length := hlsz ▸ hle
      have ih := insertAtRank_spec hl hkL newId newLcp
      rcases hi : l.insertAtRank k newId newLcp with ⟨l', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hl'V, hl'L, hlo, hhi, hst⟩
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec id lcp hl'V hr (by omega) (by omega)
      refine ⟨hbV, ?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · rw [hbL, hl'L]
        simp only [toList, List.take_append_of_le_length hkL,
          List.drop_append_of_le_length hkL, List.append_assoc, List.cons_append]
      · rw [height_node, hh]
        by_cases hbal : l'.height ≤ r.height + 1
        · have := hbeq hbal (by omega); omega
        · omega
      · rw [height_node, hh]; omega
    · rw [ite_eq_right_iff.mpr fun h => absurd h hle]
      have hkR : k - l.size - 1 ≤ r.toList.length := by
        simp only [toList, List.length_append, List.length_cons] at hk; omega
      have ih := insertAtRank_spec hr hkR newId newLcp
      rcases hi : r.insertAtRank (k - l.size - 1) newId newLcp with ⟨r', st⟩
      rw [hi] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hr'V, hr'L, hlo, hhi, hst⟩
      obtain ⟨hbV, hbL, hblo, hbhi, hbeq⟩ := balance_spec id lcp hl hr'V (by omega) (by omega)
      refine ⟨hbV, ?_, ?_, ?_, by rw [height_node, hh]; omega⟩
      · rw [hbL, hr'L]; simp only [toList]
        have hll : l.toList.length ≤ k := by omega
        have hsub : k - l.toList.length = (k - l.size - 1) + 1 := by omega
        rw [List.take_append, List.take_of_length_le hll, hsub, List.take_succ_cons,
          List.drop_append, List.drop_eq_nil_of_le hll, List.nil_append, hsub,
          List.drop_succ_cons]
        simp [List.append_assoc]
      · rw [height_node, hh]
        by_cases hbal : r'.height ≤ l.height + 1
        · have := hbeq (by omega) hbal; omega
        · omega
      · rw [height_node, hh]; omega

/-- Point update of `lcp` at 0-based rank `k < t.size` (height unchanged!). -/
@[expose] def setLcpAtRank : BwtAvl → ℕ → ℕ → BwtAvl × ℕ
  | nil, _, _ => (nil, 1)
  | node id lcp _ _ _ l r, k, newLcp =>
    if k < l.size then
      let (l', st) := setLcpAtRank l k newLcp
      (mkNode id lcp l' r, st + 1)
    else if k = l.size then
      (mkNode id newLcp l r, 1)
    else
      let (r', st) := setLcpAtRank r (k - l.size - 1) newLcp
      (mkNode id lcp l r', st + 1)

lemma setLcpAtRank_spec : ∀ {t : BwtAvl}, ShapeValid t → ∀ {k : ℕ}, k < t.toList.length →
    ∀ (newLcp : ℕ),
    let (t', st) := t.setLcpAtRank k newLcp
    ShapeValid t' ∧
    t'.height = t.height ∧
    t'.toList.map Prod.fst = t.toList.map Prod.fst ∧
    t'.toList.map Prod.snd = (t.toList.map Prod.snd).set k newLcp ∧
    st ≤ t.height + 1
  | nil, _, _, hk, _ => by simp [toList] at hk
  | node id lcp h sz m l r, ⟨hl, hr, hh, h1, h2, _, _⟩, k, hk, newLcp => by
    have hlsz := hl.size_eq_length
    dsimp only [setLcpAtRank]
    by_cases hlt : k < l.size
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      have hkL : k < l.toList.length := hlsz ▸ hlt
      have ih := setLcpAtRank_spec hl hkL newLcp
      rcases hs : l.setLcpAtRank k newLcp with ⟨l', st⟩
      rw [hs] at ih; dsimp only at ih ⊢
      rcases ih with ⟨hl'V, hl'h, hl'f, hl's, hst⟩
      refine ⟨shapeValid_mkNode hl'V hr (by omega) (by omega),
        by rw [height_mkNode, height_node, hh, hl'h],
        by simp [toList_mkNode, toList, hl'f], ?_, by rw [height_node, hh]; omega⟩
      simp only [toList_mkNode, toList, List.map_append, List.map_cons, hl's]
      rw [List.set_append]
      have hkL' : k < (l.toList.map Prod.snd).length := by simpa using hkL
      simp only [hkL', ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
      by_cases heq : k = l.size
      · rw [ite_eq_left_iff.mpr fun h => absurd heq h]
        refine ⟨shapeValid_mkNode hl hr h1 h2, by rw [height_mkNode, height_node, hh],
          by simp [toList_mkNode, toList], ?_, by rw [height_node, hh]; omega⟩
        simp only [toList_mkNode, toList, List.map_append, List.map_cons]
        have hlen : (l.toList.map Prod.snd).length = l.size := by rw [List.length_map, hlsz]
        rw [List.set_append]
        have hnotlt : ¬ (k < (l.toList.map Prod.snd).length) := by omega
        simp only [hnotlt, ↓reduceIte, show k - (l.toList.map Prod.snd).length = 0 by omega,
          List.set_cons_zero]
      · rw [ite_eq_right_iff.mpr fun h => absurd h heq]
        have hkR : k - l.size - 1 < r.toList.length := by
          simp only [toList, List.length_append, List.length_cons] at hk; omega
        have ih := setLcpAtRank_spec hr hkR newLcp
        rcases hs : r.setLcpAtRank (k - l.size - 1) newLcp with ⟨r', st⟩
        rw [hs] at ih; dsimp only at ih ⊢
        rcases ih with ⟨hr'V, hr'h, hr'f, hr's, hst⟩
        refine ⟨shapeValid_mkNode hl hr'V (by omega) (by omega),
          by rw [height_mkNode, height_node, hh, hr'h],
          by simp [toList_mkNode, toList, hr'f], ?_, by rw [height_node, hh]; omega⟩
        simp only [toList_mkNode, toList, List.map_append, List.map_cons, hr's]
        have hlen : (l.toList.map Prod.snd).length = l.size := by rw [List.length_map, hlsz]
        rw [List.set_append]
        have hnotlt : ¬ (k < (l.toList.map Prod.snd).length) := by omega
        simp only [hnotlt, ↓reduceIte,
          show k - (l.toList.map Prod.snd).length = (k - l.size - 1) + 1 by omega,
          List.set_cons_succ]

end BwtAvl

end

end Papers.arxiv_2510_16454
