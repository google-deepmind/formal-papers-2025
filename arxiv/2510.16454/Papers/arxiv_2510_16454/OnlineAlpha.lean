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

public import Papers.arxiv_2510_16454.OrderMaintenance
public import Papers.arxiv_2510_16454.BwtAvl
public import Papers.arxiv_2510_16454.CharAvl
public import CslibFrontier.DataStructure.StateTransition.Resource

import Mathlib.Tactic.Linarith

/-!
# Online Computation of $\alpha_i$ in Worst-Case $O(\log n)$ Time (Section 5.1)

This module formalizes the Section 5.1 theorem (`main.tex:287`) of Kucherov and Nekrich
(`arXiv:2510.16454`): the sequence $\alpha_i = \alpha(w[1..i])$ can be computed online in
worst-case $O(\log n)$ time per character over an arbitrary linearly ordered alphabet.

Our construction wires together:
* `OrderMaintenance` (`O(1)` worst-case comparison, `O(log n)` worst-case insertion) assigning
  stable handles to rows of the reversed-prefix array `cpa w`,
* `BwtAvl` (implicit-key order-statistic + RMQ AVL tree) storing `(id, lcp)` pairs in CPA order,
* `CharAvl α` (outer AVL over alphabet characters, inner `IdAvl` ordered by live `om.compare`)
  providing `O(log n)` rank and predecessor/successor queries on the online BWT column, and
* `CpaCore.cpa_step_correct` certifying exact updates of `cpa`, `activeRank`, `cpaBwt`, `cpaLcp`,
  and `alpha (w ++ [c])`.

## Main definitions

* `Papers.«arxiv-2510.16454».OnlineAlphaState`: combined online state `(om, bwtTree, alphaTree,
  activeId, len)`.
* `Papers.«arxiv-2510.16454».OnlineAlphaState.init`: initial state for the empty string `[]`.
* `Papers.«arxiv-2510.16454».OnlineAlphaState.step`: online character-append transition returning
  `(nextState, α(w ++ [c]), steps)`.
* `Papers.«arxiv-2510.16454».onlineAlphaSpec`, `onlineAlphaExec`, `onlineAlphaImpl`: `Cslib`
  state-transition specification and verified implementation.

## Main results

* `Papers.«arxiv-2510.16454».OnlineAlphaState.init_inv`: initial invariant for `[]`.
* `Papers.«arxiv-2510.16454».OnlineAlphaState.step_spec`: correctness and worst-case
  `≤ 6050 * Nat.log 2 (w.length + 2) + 49000` atomic-step bound per character.
* `Papers.«arxiv-2510.16454».theorem_online_alpha_worst_case`: Section 5.1 theorem (`main.tex:287`)
  certified as a `Cslib.DataStructure.Bound`.
-/

namespace Papers.arxiv_2510_16454

open Cslib.DataStructure

public section

variable {α : Type*}

/-! ### Helper List Lemmas -/

private lemma nodup_idxOf_getElem {l : List ℕ} (hnd : l.Nodup) (r : ℕ) (hr : r < l.length) :
    l.idxOf l[r] = r :=
  (hnd.getElem_inj_iff (hi := List.idxOf_lt_length_of_mem (List.getElem_mem hr)) (hj := hr)).mp
    (List.getElem_idxOf _)

private lemma eq_of_pairwise_lt_of_mem_iff : ∀ {xs ys : List ℕ},
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ a, a ∈ xs ↔ a ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => absurd ((hm y).mpr List.mem_cons_self) (List.not_mem_nil)
  | x :: _, [], _, _, hm => absurd ((hm x).mp List.mem_cons_self) (List.not_mem_nil)
  | x :: xs, y :: ys, hx, hy, hm => by
    rw [List.pairwise_cons] at hx hy
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hm x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (hm y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx_in with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp hy_in with h2 | h2
        · exact h2.symm
        · exact absurd (lt_trans (hx.1 y h2) (hy.1 x h1)) (lt_irrefl _)
    subst hxy
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff hx.2 hy.2 fun a => ?_
    constructor
    · intro ha
      have hne : a ≠ x := ne_of_gt (hx.1 a ha)
      rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_of_mem _ ha)) with rfl | ha'
      · exact absurd rfl hne
      · exact ha'
    · intro ha
      have hne : a ≠ x := ne_of_gt (hy.1 a ha)
      rcases List.mem_cons.mp ((hm a).mpr (List.mem_cons_of_mem _ ha)) with rfl | ha'
      · exact absurd rfl hne
      · exact ha'

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simpa using hij

private lemma range_filter_count_eq [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) (v : α) :
    ((List.range xs.length).filter fun r => decide (xs[r]? = some v)).length = xs.count v := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have hmap : ((List.range rest.length).map Nat.succ).filter
        (fun r => decide ((a :: rest)[r]? = some v)) =
        ((List.range rest.length).filter (fun r => decide (rest[r]? = some v))).map Nat.succ := by
      rw [List.filter_map]; rfl
    rw [List.count_cons]
    by_cases hav : a = v
    · subst hav; simp [hmap, ih]
    · have hne : ¬ (a = v) := hav
      simp [hne, hmap, ih]

private lemma sum_map_count_some [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (xs : List (Option α)) :
    (L.map fun d => xs.count (some d)).sum =
      xs.countP fun o => match o with | some d => decide (d ∈ L) | none => false := by
  induction xs with
  | nil =>
    simp [List.sum_eq_zero]
  | cons o rest ih =>
    cases o with
    | none =>
      simp only [List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero,
        List.countP_cons, Bool.false_eq_true]
      exact ih
    | some a =>
      have hsplit : ∀ M : List α,
          (M.map fun d => (some a :: rest).count (some d)) =
          List.zipWith (· + ·) (M.map fun d => if d = a then 1 else 0)
            (M.map fun d => rest.count (some d)) := by
        intro M
        induction M with
        | nil => rfl
        | cons d ds ihL =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, ihL]
          congr 1
          simp only [List.count_cons, beq_iff_eq, Option.some.injEq]
          by_cases hda : d = a
          · subst hda; simp [Nat.add_comm]
          · simp [hda, Ne.symm hda]
      have hsum_zip : ∀ (as bs : List ℕ), as.length = bs.length →
          (List.zipWith (· + ·) as bs).sum = as.sum + bs.sum := by
        intro as
        induction as with
        | nil => intro bs hbs; cases bs with | nil => rfl | cons _ _ => simp at hbs
        | cons x xs iha =>
          intro bs hbs
          cases bs with
          | nil => simp at hbs
          | cons y ys =>
            simp only [List.zipWith_cons_cons, List.sum_cons]
            have := iha ys (by simpa using hbs); omega
      have hsum_ind : ∀ (M : List α), M.Nodup →
          (M.map fun d => if d = a then 1 else 0).sum = if a ∈ M then 1 else 0 := by
        intro M hM
        induction M with
        | nil => simp
        | cons d ds ihM =>
          rw [List.nodup_cons] at hM
          rw [List.map_cons, List.sum_cons, ihM hM.2]
          by_cases hda : d = a
          · subst hda; simp [hM.1]
          · simp [hda, Ne.symm hda]
      rw [hsplit L, hsum_zip _ _ (by simp), hsum_ind L hnd, ih]
      simp only [List.countP_cons]
      by_cases ha : a ∈ L <;> simp [ha]; omega

private lemma insertAfterList_getElem_eq {ids : List ℕ} (hnd : ids.Nodup) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ ids.length) (newId : ℕ) :
    PPNode.insertAfterList (ids[r - 1]'(by omega)) newId ids =
      ids.take r ++ newId :: ids.drop r := by
  have ht : ids.take r = ids.take (r - 1) ++ [ids[r - 1]'(by omega)] := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    simp only [List.length_take] at hj1
    rw [List.getElem_take]
    by_cases hlt : j < r - 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · have hj_eq : j = r - 1 := by omega
      rw [List.getElem_append_right (by simp; omega : (ids.take (r - 1)).length ≤ j)]
      simp [hj_eq, show min (r - 1) ids.length = r - 1 by omega]
  have h1 : ids = ids.take (r - 1) ++ [ids[r - 1]'(by omega)] ++ ids.drop r := by
    rw [← ht, List.take_append_drop]
  have hmem_prev : ids[r - 1]'(by omega) ∈ ids := List.getElem_mem _
  obtain ⟨pre, suf, hpre, hins⟩ :=
    PPNode.insertAfterList_eq_of_mem (newId := newId) hnd hmem_prev
  have huniq : pre = ids.take (r - 1) ∧ suf = ids.drop r := by
    have hEq : pre ++ [ids[r - 1]'(by omega)] ++ suf =
        ids.take (r - 1) ++ [ids[r - 1]'(by omega)] ++ ids.drop r := hpre.symm.trans h1
    have hnd1 := hpre ▸ hnd
    have hnd2 := h1 ▸ hnd
    have hx_pre : ids[r - 1]'(by omega) ∉ pre := by
      rw [List.nodup_append, List.nodup_append] at hnd1
      intro hm; exact hnd1.1.2.2 _ hm _ List.mem_cons_self rfl
    have hx_take : ids[r - 1]'(by omega) ∉ ids.take (r - 1) := by
      rw [List.nodup_append, List.nodup_append] at hnd2
      intro hm; exact hnd2.1.2.2 _ hm _ List.mem_cons_self rfl
    have hidx1 : (pre ++ [ids[r - 1]'(by omega)] ++ suf).idxOf (ids[r - 1]'(by omega)) =
        pre.length := by
      rw [List.append_assoc, List.idxOf_append_of_notMem hx_pre]; simp
    have hidx2 : (ids.take (r - 1) ++ [ids[r - 1]'(by omega)] ++ ids.drop r).idxOf
        (ids[r - 1]'(by omega)) = (ids.take (r - 1)).length := by
      rw [List.append_assoc, List.idxOf_append_of_notMem hx_take]; simp
    have hlen : pre.length = (ids.take (r - 1)).length := by rw [← hidx1, ← hidx2, hEq]
    have hEq' : pre ++ (ids[r - 1]'(by omega) :: suf) =
        ids.take (r - 1) ++ (ids[r - 1]'(by omega) :: ids.drop r) := by
      rw [List.append_assoc, List.append_assoc] at hEq
      exact hEq
    obtain ⟨hp, hs⟩ := List.append_inj hEq' hlen
    exact ⟨hp, (List.cons.inj hs).2⟩
  rw [hins, huniq.1, huniq.2, ht, List.append_assoc, List.append_assoc]; rfl

private lemma idxOf_insert_at {ids : List ℕ} {r newId : ℕ}
    (hr : r ≤ ids.length) (hnew : newId ∉ ids) :
    let ids' := ids.take r ++ newId :: ids.drop r
    ids'.idxOf newId = r ∧
    ∀ u ∈ ids, ids'.idxOf u = if ids.idxOf u < r then ids.idxOf u else ids.idxOf u + 1 := by
  intro ids'
  have hlen_t : (ids.take r).length = r := by simp [hr]
  have hnew_t : newId ∉ ids.take r := fun hm => hnew (List.mem_of_mem_take hm)
  refine ⟨by
    simp only [ids']
    rw [List.idxOf_append_of_notMem hnew_t, List.idxOf_cons_self, hlen_t, Nat.add_zero], ?_⟩
  intro u hu
  have hsplit : ids = ids.take r ++ ids.drop r := (List.take_append_drop r ids).symm
  have hu_ne : u ≠ newId := fun heq => hnew (heq ▸ hu)
  by_cases hlt : ids.idxOf u < r
  · have hu_t : u ∈ ids.take r := by
      have hidx_lt : ids.idxOf u < ids.length := List.idxOf_lt_length_of_mem hu
      have hget : (ids.take r)[ids.idxOf u]'(by rw [hlen_t]; exact hlt) = u := by
        rw [List.getElem_take, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem (by rw [hlen_t]; exact hlt)
    have hidx_t : (ids.take r).idxOf u = ids.idxOf u := by
      conv_rhs => rw [hsplit]
      exact (List.idxOf_append_of_mem hu_t).symm
    simp only [hlt, ↓reduceIte, ids']
    rw [List.idxOf_append_of_mem hu_t, hidx_t]
  · have hu_nt : u ∉ ids.take r := by
      intro hm
      have h1 : ids.idxOf u = (ids.take r).idxOf u := by
        conv_lhs => rw [hsplit]; exact List.idxOf_append_of_mem hm
      have h2 := List.idxOf_lt_length_of_mem hm
      omega
    have hidx_d : ids.idxOf u = r + (ids.drop r).idxOf u := by
      conv_lhs => rw [hsplit]
      rw [List.idxOf_append_of_notMem hu_nt, hlen_t]
    simp only [hlt, ↓reduceIte, ids']
    rw [List.idxOf_append_of_notMem hu_nt, hlen_t, List.idxOf_cons_ne _ (Ne.symm hu_ne)]
    omega

/-! ### `OnlineAlphaState`, Initialization, Step, and Invariant -/

/-- Online state for maintaining $\alpha(w[1..i])$ in worst-case $O(\log n)$ time per character
(Section 5.1, `main.tex:287`). -/
structure OnlineAlphaState (α : Type*) where
  /-- Worst-case $O(\log n)$ order-maintenance structure ordering all reversed-prefix IDs. -/
  om : OrderMaintenance
  /-- Order-statistic AVL tree storing CPA entries with subtree-minimum LCP values. -/
  bwtTree : BwtAvl
  /-- Character-indexed AVL tree mapping each character `c` to its occurrence `IdAvl`. -/
  alphaTree : CharAvl α
  /-- Order-maintenance ID of the currently active (longest) reversed prefix. -/
  activeId : ℕ
  /-- Length $|w|$ of the processed prefix. -/
  len : ℕ

namespace OnlineAlphaState

/-- Initial state representing the empty string `[]`. -/
@[expose] def init {α : Type*} : OnlineAlphaState α :=
  { om := OrderMaintenance.singleton
    bwtTree := BwtAvl.singleton 0 0
    alphaTree := CharAvl.nil
    activeId := 0
    len := 0 }

/-- Append character `c` to the online string, returning `(nextState, α(w ++ [c]), steps)`. -/
@[expose] def step [LinearOrder α] (s : OnlineAlphaState α) (c : α) :
    OnlineAlphaState α × ℕ × ℕ :=
  let cmp := s.om.compare
  let (rStar, stR) := s.bwtTree.rankOf cmp s.activeId
  let (cLt, cnt, predId?, succId?, stQ) := s.alphaTree.query c cmp s.activeId
  let (pred?, stP) :=
    match predId? with
    | none => (none, 0)
    | some pId =>
      let (p, st) := s.bwtTree.rankOf cmp pId
      (some p, st)
  let (succ?, stS) :=
    match succId? with
    | none => (none, 0)
    | some qId =>
      let (q, st) := s.bwtTree.rankOf cmp qId
      (some q, st)
  let (lcpL, stL) :=
    match pred? with
    | none => (0, 0)
    | some p =>
      let (m, st) := s.bwtTree.rangeMinOpt (p + 1) rStar
      (1 + m.getD 0, st)
  let (lcpR, stRr) :=
    match succ? with
    | none => (0, 0)
    | some q =>
      let (m, st) := s.bwtTree.rangeMinOpt (rStar + 1) q
      (1 + m.getD 0, st)
  let rNew := 1 + cLt + cnt
  let (alphaTree', stAI) := s.alphaTree.insertId c cmp s.activeId
  let (predOmOpt, stGet) := s.bwtTree.getAtRank (rNew - 1)
  let predOmId := predOmOpt.getD 0
  let (om', newId, stOm) := s.om.insertAfter predOmId
  let (bwt1, stSet) :=
    if rNew < s.len + 1 then s.bwtTree.setLcpAtRank rNew lcpR else (s.bwtTree, 0)
  let (bwt2, stIns) := bwt1.insertAtRank rNew newId lcpL
  let alphaVal := 1 + max lcpL lcpR
  let steps := stR + stQ + stP + stS + stL + stRr + stAI + stGet + stOm + stSet + stIns + 10
  ({ om := om'
     bwtTree := bwt2
     alphaTree := alphaTree'
     activeId := newId
     len := s.len + 1 }, alphaVal, steps)

/-- Full inductive invariant connecting `s : OnlineAlphaState α` to the abstract reversed-prefix
arrays `cpa w`, `cpaBwt w`, `cpaLcp w`, and `activeRank w`. -/
@[expose] def Inv [LinearOrder α] (w : List α) (s : OnlineAlphaState α) : Prop :=
  s.len = w.length ∧
  s.om.Inv ∧
  s.om.total = w.length + 1 ∧
  s.bwtTree.ShapeValid ∧
  s.bwtTree.toList.map Prod.fst = s.om.toList ∧
  s.bwtTree.toList.map Prod.snd = cpaLcp w ∧
  s.activeId ∈ s.om.toList ∧
  s.om.toList.idxOf s.activeId = activeRank w ∧
  s.alphaTree.ShapeValid ∧
  s.alphaTree.toList.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ p ∈ s.alphaTree.toList,
    p.2.ShapeValid ∧
    p.2.toList ≠ [] ∧
    (∀ u ∈ p.2.toList, u ∈ s.om.toList) ∧
    p.2.toList.Pairwise (fun u v => s.om.toList.idxOf u < s.om.toList.idxOf v) ∧
    (∀ r (hr : r < s.om.toList.length),
      s.om.toList[r] ∈ p.2.toList ↔ (cpaBwt w)[r]? = some (some p.1))) ∧
  (∀ d : α, (∀ tc, (d, tc) ∉ s.alphaTree.toList) → ∀ (r : ℕ), (cpaBwt w)[r]? ≠ some (some d))

/-- Initial state `init` satisfies `Inv []`. -/
theorem init_inv [LinearOrder α] : Inv ([] : List α) (init (α := α)) := by
  obtain ⟨hom_inv, hom_list, hom_tot⟩ := OrderMaintenance.singleton_inv
  have hbwt0 : cpaBwt ([] : List α) = [none] := cpaBwt_nil
  have hlcp0 : cpaLcp ([] : List α) = [0] := cpaLcp_nil
  have hact0 : activeRank ([] : List α) = 0 := activeRank_nil
  refine ⟨rfl, hom_inv, by simpa [init] using hom_tot,
    BwtAvl.shapeValid_mkNode trivial trivial
      (by simp [BwtAvl.height_nil]) (by simp [BwtAvl.height_nil]),
    by simp [init, BwtAvl.toList_singleton, hom_list],
    by simp [init, BwtAvl.toList_singleton, hlcp0],
    by simp [init, hom_list],
    by simp [init, hom_list, hact0],
    trivial, List.Pairwise.nil, fun _ hm => by simp [init, CharAvl.toList_nil] at hm, ?_⟩
  intro d _ r
  rw [hbwt0]
  cases r <;> simp

/-- Exact characterization of `tc.toList.map ids.idxOf` for every `(d, tc)` in `s.alphaTree`. -/
private lemma tc_map_idxOf_eq [LinearOrder α] {w : List α} {ids : List ℕ} {d : α}
    {tc : IdAvl}
    (hnd : ids.Nodup) (hlen : ids.length = (cpaBwt w).length)
    (hsub : ∀ u ∈ tc.toList, u ∈ ids)
    (hpw : tc.toList.Pairwise fun u v => ids.idxOf u < ids.idxOf v)
    (hiff : ∀ r (hr : r < ids.length), ids[r] ∈ tc.toList ↔ (cpaBwt w)[r]? = some (some d)) :
    tc.toList.map ids.idxOf =
      (List.range (cpaBwt w).length).filter fun r => decide ((cpaBwt w)[r]? = some (some d)) := by
  refine eq_of_pairwise_lt_of_mem_iff ?_ ?_ ?_
  · exact List.pairwise_map.mpr hpw
  · exact (pairwise_lt_range _).filter _
  · intro r
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huid : u ∈ ids := hsub u hu
      have hlt : ids.idxOf u < ids.length := List.idxOf_lt_length_of_mem huid
      refine ⟨hlen ▸ hlt, (hiff (ids.idxOf u) hlt).mp ?_⟩
      simpa [List.getElem_idxOf hlt] using hu
    · rintro ⟨hr, hbwt⟩
      have hlt : r < ids.length := hlen.symm ▸ hr
      refine ⟨ids[r], (hiff r hlt).mpr hbwt, nodup_idxOf_getElem hnd r hlt⟩

/-- Non-dependent wrapper around `cpa_step_correct` avoiding dependent-match unification. -/
private lemma cpa_step_apply [LinearOrder α] (w : List α) (c : α)
    (pred? succ? : Option ℕ)
    (hpred : match pred? with
      | none => ∀ p < activeRank w, (cpaBwt w)[p]? ≠ some (some c)
      | some p => p < activeRank w ∧ (cpaBwt w)[p]? = some (some c) ∧
          ∀ p', p < p' → p' < activeRank w → (cpaBwt w)[p']? ≠ some (some c))
    (hsucc : match succ? with
      | none => ∀ q, activeRank w < q → (cpaBwt w)[q]? ≠ some (some c)
      | some q => activeRank w < q ∧ q < (cpa w).length ∧ (cpaBwt w)[q]? = some (some c) ∧
          ∀ q', activeRank w < q' → q' < q → (cpaBwt w)[q']? ≠ some (some c))
    (rNew lcpL lcpR : ℕ)
    (hrNew : rNew = 1 +
      (cpaBwt w).countP (fun o => match o with | some d => decide (d < c) | none => false) +
      ((cpaBwt w).take (activeRank w)).count (some c))
    (hlcpL : lcpL = pred?.elim 0 (fun p => 1 + rangeMin (cpaLcp w) (p + 1) (activeRank w)))
    (hlcpR : lcpR = succ?.elim 0 (fun q => 1 + rangeMin (cpaLcp w) (activeRank w + 1) q)) :
    activeRank (w ++ [c]) = rNew ∧
    cpaBwt (w ++ [c]) = ((cpaBwt w).set (activeRank w) (some c)).take rNew ++ [none] ++
      ((cpaBwt w).set (activeRank w) (some c)).drop rNew ∧
    cpaLcp (w ++ [c]) = (cpaLcp w).take rNew ++ [lcpL] ++
      (if rNew < (cpaLcp w).length then lcpR :: (cpaLcp w).drop (rNew + 1) else []) ∧
    alpha (w ++ [c]) = 1 + max lcpL lcpR := by
  have h := cpa_step_correct w c pred? succ? hpred hsucc
  have hcp :
      (cpaBwt w).countP (fun o => match o with | some d => decide (d < c) | none => false) =
      (cpaBwt w).countP (fun o => match o with | some d => decide (d < c) | none => false) :=
    List.countP_congr fun o _ => by cases o <;> rfl
  cases pred? <;> cases succ? <;>
  · dsimp only [Option.elim] at hlcpL hlcpR
    rw [hlcpL, hlcpR, hrNew]
    exact h.2

/-- Pure list lemma proving the `bwtTree` LCP sequence update matches `cpaLcp (w ++ [c])`. -/
private lemma bwt2_lcp_update {b1 b2 : List (ℕ × ℕ)} {lcp lcp' : List ℕ}
    {rNew newId lcpL lcpR : ℕ}
    (hb2 : b2 = b1.take rNew ++ (newId, lcpL) :: b1.drop rNew)
    (hb1 : b1.map Prod.snd = if rNew < lcp.length then lcp.set rNew lcpR else lcp)
    (hlcp' : lcp' = lcp.take rNew ++ [lcpL] ++
      (if rNew < lcp.length then lcpR :: lcp.drop (rNew + 1) else [])) :
    b2.map Prod.snd = lcp' := by
  rw [hb2, List.map_append, List.map_cons, List.map_take, List.map_drop, hb1, hlcp']
  by_cases hlt : rNew < lcp.length
  · simp only [hlt, ↓reduceIte]
    have htake_set : (lcp.set rNew lcpR).take rNew = lcp.take rNew := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.length_take, List.length_set] at hj1
      rw [List.getElem_take, List.getElem_take, List.getElem_set_ne (by omega)]
    have hdrop_set : (lcp.set rNew lcpR).drop rNew = lcpR :: lcp.drop (rNew + 1) := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      cases j with
      | zero => simp [List.getElem_drop]
      | succ k =>
        simp only [List.getElem_drop, List.getElem_cons_succ]
        rw [List.getElem_set_ne (by omega)]
        congr 1; omega
    rw [htake_set, hdrop_set]; simp [List.append_assoc]
  · simp only [hlt, ↓reduceIte]
    have hdrop_nil : lcp.drop rNew = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop_nil]; simp

/-- Pure list lemma transferring the `alphaTree` character-index invariant across one step
(factored out of `step_spec` so `OrderMaintenance.Inv` stays out of `omega`/`whnf` scope). -/
private lemma alphaTree_update_inv [LinearOrder α]
    {ids ids' : List ℕ} {bwt bwt' : List (Option α)} {c : α}
    {rStar rNew activeId newId : ℕ} {cmp : ℕ → ℕ → Bool}
    {entries entries' : List (α × IdAvl)} {tc' : IdAvl}
    (hids_nd : ids.Nodup)
    (hids_bwt : ids.length = bwt.length)
    (hrStar_lt : rStar < ids.length)
    (hrNew_le : rNew ≤ ids.length)
    (hact_mem : activeId ∈ ids)
    (hact_idx : ids.idxOf activeId = rStar)
    (hget_act : ids[rStar]'hrStar_lt = activeId)
    (hbwt_rStar : bwt[rStar]? = some none)
    (hnew_not_ids : newId ∉ ids)
    (hids'_eq : ids' = ids.take rNew ++ newId :: ids.drop rNew)
    (hbwt'_eq : bwt' = (bwt.set rStar (some c)).take rNew ++ [none] ++
      (bwt.set rStar (some c)).drop rNew)
    (hidx_old : ∀ u ∈ ids,
      ids'.idxOf u = if ids.idxOf u < rNew then ids.idxOf u else ids.idxOf u + 1)
    (hcmp_iff : ∀ u ∈ ids, ∀ v ∈ ids, cmp u v = true ↔ ids.idxOf u < ids.idxOf v)
    (halpha_ent : ∀ p ∈ entries,
      p.2.ShapeValid ∧ p.2.toList ≠ [] ∧ (∀ u ∈ p.2.toList, u ∈ ids) ∧
      p.2.toList.Pairwise (fun u v => ids.idxOf u < ids.idxOf v) ∧
      (∀ r (hr : r < ids.length), ids[r] ∈ p.2.toList ↔ bwt[r]? = some (some p.1)))
    (halpha_miss : ∀ d : α, (∀ tc, (d, tc) ∉ entries) → ∀ (r : ℕ), bwt[r]? ≠ some (some d))
    (halpha'S : entries'.Pairwise (fun a b => a.1 < b.1))
    (halpha'_other : ∀ d, d ≠ c → ∀ tc, (d, tc) ∈ entries' ↔ (d, tc) ∈ entries)
    (htc'_mem : (c, tc') ∈ entries')
    (htc'V : tc'.ShapeValid)
    (htc'_miss : (∀ tc, (c, tc) ∉ entries) → tc'.toList = [activeId])
    (htc'_hit : ∀ tc, (c, tc) ∈ entries →
      tc'.toList = (tc.toList.filter fun u => !cmp activeId u) ++
        activeId :: (tc.toList.filter fun u => cmp activeId u)) :
    (∀ p ∈ entries',
      p.2.ShapeValid ∧ p.2.toList ≠ [] ∧ (∀ u ∈ p.2.toList, u ∈ ids') ∧
      p.2.toList.Pairwise (fun u v => ids'.idxOf u < ids'.idxOf v) ∧
      (∀ r (hr : r < ids'.length), ids'[r] ∈ p.2.toList ↔ bwt'[r]? = some (some p.1))) ∧
    (∀ d : α, (∀ tc, (d, tc) ∉ entries') → ∀ (r : ℕ), bwt'[r]? ≠ some (some d)) := by
  set bwt1' := bwt.set rStar (some c)
  have hbwt1'_len : bwt1'.length = ids.length := by simp [bwt1', hids_bwt]
  have hids'_len : ids'.length = ids.length + 1 := by rw [hids'_eq]; simp; omega
  have hbwt'_len : bwt'.length = ids.length + 1 := by rw [hbwt'_eq]; simp [hbwt1'_len]; omega
  have hget_om'_bwt' : ∀ r (hr : r < ids'.length),
      (∀ _ : r < rNew, ids'[r] = ids[r]'(by omega) ∧ bwt'[r]? = bwt1'[r]?) ∧
      (r = rNew → ids'[r] = newId ∧ bwt'[r]? = some none) ∧
      (∀ _ : rNew < r, ids'[r] = ids[r - 1]'(by omega) ∧ bwt'[r]? = bwt1'[r - 1]?) := by
    intro r hr
    have hlt_take_ids : (ids.take rNew).length = rNew := by simp [hrNew_le]
    have hlt_take_bwt : (bwt1'.take rNew).length = rNew := by simp [hbwt1'_len, hrNew_le]
    refine ⟨fun hlt => ⟨?_, ?_⟩, fun heq => ⟨?_, ?_⟩, fun hgt => ⟨?_, ?_⟩⟩
    · simp only [hids'_eq]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [hbwt'_eq, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    · subst heq; simp only [hids'_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hlt_take_ids]
    · subst heq; rw [hbwt'_eq]
      rw [List.getElem?_append_left (by simp [hlt_take_bwt]),
        List.getElem?_append_right (by omega)]
      simp [hlt_take_bwt]
    · simp only [hids'_eq]
      rw [List.getElem_append_right (by omega)]
      have hpos : r - (ids.take rNew).length = (r - rNew - 1) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    · rw [hbwt'_eq, List.getElem?_append_right (by simp [hlt_take_bwt]; omega)]
      rw [List.getElem?_drop]
      congr 1; simp [hlt_take_bwt]; omega
  have htc'_base : tc'.toList ≠ [] ∧ (∀ u ∈ tc'.toList, u ∈ ids) ∧
      tc'.toList.Pairwise (fun u v => ids.idxOf u < ids.idxOf v) ∧
      (∀ r (hr : r < ids.length), ids[r] ∈ tc'.toList ↔ bwt1'[r]? = some (some c)) := by
    by_cases hex : ∃ tc, (c, tc) ∈ entries
    · rcases hex with ⟨tc, htc⟩
      have hL := htc'_hit tc htc
      obtain ⟨_, _, hsub, hpw, hiff⟩ := halpha_ent (c, tc) htc
      have hact_not_tc : activeId ∉ tc.toList := by
        intro hm
        have h1 := (hiff rStar hrStar_lt).mp (by rw [hget_act]; exact hm)
        rw [hbwt_rStar] at h1; cases h1
      have hmem_tc' : ∀ u, u ∈ tc'.toList ↔ u = activeId ∨ u ∈ tc.toList := by
        intro u; rw [hL]
        simp only [List.mem_append, List.mem_cons, List.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | rfl | ⟨h, _⟩)
          · exact Or.inr h
          · exact Or.inl rfl
          · exact Or.inr h
        · rintro (rfl | hu)
          · exact Or.inr (Or.inl rfl)
          · cases hc : cmp activeId u
            · exact Or.inl ⟨hu, by simp⟩
            · exact Or.inr (Or.inr ⟨hu, rfl⟩)
      refine ⟨by rw [hL]; simp, fun u hu => ?_, ?_, fun r hr => ?_⟩
      · rcases (hmem_tc' u).mp hu with rfl | hu'
        · exact hact_mem
        · exact hsub u hu'
      · rw [hL, List.pairwise_append, List.pairwise_cons]
        have hlt_left : ∀ a ∈ tc.toList.filter (fun u => !cmp activeId u),
            ids.idxOf a < ids.idxOf activeId := by
          intro a ha
          rcases List.mem_filter.mp ha with ⟨hat, hnc⟩
          have hne : a ≠ activeId := fun heq => hact_not_tc (heq ▸ hat)
          have hidx_ne : ids.idxOf a ≠ ids.idxOf activeId := fun heq =>
            hne ((List.idxOf_inj (hsub a hat)).mp heq)
          have hnotgt : ¬ (ids.idxOf activeId < ids.idxOf a) := by
            intro hgt
            have := (hcmp_iff activeId hact_mem a (hsub a hat)).mpr hgt
            simp [this] at hnc
          omega
        have hgt_right : ∀ b ∈ tc.toList.filter (fun u => cmp activeId u),
            ids.idxOf activeId < ids.idxOf b := by
          intro b hb
          rcases List.mem_filter.mp hb with ⟨hbt, hc⟩
          exact (hcmp_iff activeId hact_mem b (hsub b hbt)).mp hc
        refine ⟨hpw.filter _, ⟨hgt_right, hpw.filter _⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hlt_left a ha
        · exact lt_trans (hlt_left a ha) (hgt_right b hb')
      · rw [hmem_tc' ids[r]]
        by_cases hreq : r = rStar
        · subst hreq
          simp only [hget_act, true_or, true_iff, bwt1']
          rw [List.getElem?_set_self (by omega)]
        · have hne_act : ids[r] ≠ activeId := by
            intro heq
            have h1 := nodup_idxOf_getElem hids_nd r hr
            rw [heq, hact_idx] at h1; exact hreq h1.symm
          simp only [hne_act, false_or, bwt1', List.getElem?_set_ne (Ne.symm hreq)]
          exact hiff r hr
    · push Not at hex
      have hL := htc'_miss hex
      refine ⟨by rw [hL]; simp,
        fun u hu => by rw [hL, List.mem_singleton] at hu; exact hu ▸ hact_mem,
        by rw [hL]; simp, fun r hr => ?_⟩
      rw [hL, List.mem_singleton]
      by_cases hreq : r = rStar
      · subst hreq
        simp only [hget_act, true_iff, bwt1']
        rw [List.getElem?_set_self (by omega)]
      · have hne_act : ids[r] ≠ activeId := by
          intro heq
          have h1 := nodup_idxOf_getElem hids_nd r hr
          rw [heq, hact_idx] at h1; exact hreq h1.symm
        simp only [hne_act, false_iff, bwt1', List.getElem?_set_ne (Ne.symm hreq)]
        exact halpha_miss c hex r
  have htransfer : ∀ (d : α) (tc0 : IdAvl),
      tc0.ShapeValid → tc0.toList ≠ [] →
      (∀ u ∈ tc0.toList, u ∈ ids) →
      tc0.toList.Pairwise (fun u v => ids.idxOf u < ids.idxOf v) →
      (∀ r (hr : r < ids.length), ids[r] ∈ tc0.toList ↔ bwt1'[r]? = some (some d)) →
      tc0.ShapeValid ∧ tc0.toList ≠ [] ∧
      (∀ u ∈ tc0.toList, u ∈ ids') ∧
      tc0.toList.Pairwise (fun u v => ids'.idxOf u < ids'.idxOf v) ∧
      (∀ r (hr : r < ids'.length), ids'[r] ∈ tc0.toList ↔ bwt'[r]? = some (some d)) := by
    intro d tc0 hV hne hsub hpw hiff
    refine ⟨hV, hne, fun u hu => by
        rw [hids'_eq]
        have := hsub u hu
        rw [← List.take_append_drop rNew ids] at this
        rcases List.mem_append.mp this with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2),
      hpw.imp_of_mem fun {u v} hu hv huv => by
        rw [hidx_old u (hsub u hu), hidx_old v (hsub v hv)]
        split_ifs <;> omega,
      fun r hr => ?_⟩
    rcases lt_trichotomy r rNew with hlt | heq | hgt
    · obtain ⟨h1, h2⟩ := (hget_om'_bwt' r hr).1 hlt
      rw [h1, h2]; exact hiff r (by omega)
    · obtain ⟨h1, h2⟩ := (hget_om'_bwt' r hr).2.1 heq
      rw [h1, h2]
      exact ⟨fun hm => absurd (hsub newId hm) hnew_not_ids, fun h => by cases h⟩
    · obtain ⟨h1, h2⟩ := (hget_om'_bwt' r hr).2.2 hgt
      rw [h1, h2]; exact hiff (r - 1) (by omega)
  refine ⟨fun p hp => ?_, fun d hmiss r => ?_⟩
  · by_cases hpc : p.1 = c
    · have hp_eq : p = (c, tc') := by
        have h1 : (c, p.2) ∈ entries' := by rcases p with ⟨k, t⟩; exact hpc ▸ hp
        have huniq : p.2 = tc' := by
          have hmem_pair : ∀ x y, (c, x) ∈ entries' → (c, y) ∈ entries' → x = y := by
            intro x y hx hy
            obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hx
            obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hy
            rcases lt_trichotomy i j with hij | rfl | hij
            · have := List.pairwise_iff_getElem.mp halpha'S i j hi hj hij
              rw [hei, hej] at this; exact absurd this (lt_irrefl _)
            · exact (Prod.mk.inj (hei.symm.trans hej)).2
            · have := List.pairwise_iff_getElem.mp halpha'S j i hj hi hij
              rw [hei, hej] at this; exact absurd this (lt_irrefl _)
          exact hmem_pair p.2 tc' h1 htc'_mem
        rcases p with ⟨k, t⟩; dsimp only at hpc huniq; subst hpc huniq; rfl
      rw [hp_eq]
      exact htransfer c tc' htc'V htc'_base.1 htc'_base.2.1 htc'_base.2.2.1 htc'_base.2.2.2
    · have hp_old : p ∈ entries := by
        rcases p with ⟨d, tc0⟩; exact (halpha'_other d hpc tc0).mp hp
      obtain ⟨hV, hne, hsub, hpw, hiff⟩ := halpha_ent p hp_old
      refine htransfer p.1 p.2 hV hne hsub hpw fun r hr => ?_
      rw [hiff r hr]
      by_cases hreq : r = rStar
      · subst hreq
        rw [hbwt_rStar]; simp only [bwt1']
        rw [List.getElem?_set_self (by omega)]; simp [Ne.symm hpc]
      · simp [bwt1', List.getElem?_set_ne (Ne.symm hreq)]
  · have hdc : d ≠ c := fun h => hmiss tc' (h ▸ htc'_mem)
    have hmiss_old : ∀ tc, (d, tc) ∉ entries := fun tc hm =>
      hmiss tc ((halpha'_other d hdc tc).mpr hm)
    by_cases hr : r < ids'.length
    · rcases lt_trichotomy r rNew with hlt | heq | hgt
      · rw [(hget_om'_bwt' r hr).1 hlt |>.2]
        by_cases hreq : r = rStar
        · subst hreq; simp only [bwt1']; rw [List.getElem?_set_self (by omega)]; simp [Ne.symm hdc]
        · simp [bwt1', List.getElem?_set_ne (Ne.symm hreq), halpha_miss d hmiss_old r]
      · rw [(hget_om'_bwt' r hr).2.1 heq |>.2]; simp
      · rw [(hget_om'_bwt' r hr).2.2 hgt |>.2]
        by_cases hreq : r - 1 = rStar
        · rw [hreq]; simp only [bwt1']; rw [List.getElem?_set_self (by omega)]; simp [Ne.symm hdc]
        · simp [bwt1', List.getElem?_set_ne (Ne.symm hreq), halpha_miss d hmiss_old (r - 1)]
    · rw [List.getElem?_eq_none (by omega)]; simp

private lemma step_cost_arith {L hB stR stQ stP stS stL stRr stAI stGet stOm stSet stIns : ℕ}
    (h1 : hB ≤ 2 * L + 1) (h2 : stR ≤ hB + 1) (h3 : stQ ≤ 4 * L + 4)
    (h4 : stP ≤ 2 * L + 2) (h5 : stS ≤ 2 * L + 2) (h6 : stL ≤ 8 * L + 5)
    (h7 : stRr ≤ 8 * L + 5) (h8 : stAI ≤ 8 * L + 6) (h9 : stGet ≤ hB + 1)
    (h10 : stOm ≤ 6000 * L + 48000) (h11 : stSet ≤ 2 * L + 2) (h12 : stIns ≤ 2 * hB + 1) :
    stR + stQ + stP + stS + stL + stRr + stAI + stGet + stOm + stSet + stIns + 10 ≤
      6050 * L + 49000 := by
  omega

/-- **Master Online Step Theorem (Section 5.1)**: `step s c` preserves `Inv`, outputs the exact
value `alpha (w ++ [c])`, and executes at most `6050 * Nat.log 2 (w.length + 2) + 49000` atomic
steps in the worst case. -/
theorem step_spec [LinearOrder α] {w : List α} {s : OnlineAlphaState α}
    (h : Inv w s) (c : α) :
    let (s', alphaVal, steps) := s.step c
    Inv (w ++ [c]) s' ∧
    alphaVal = alpha (w ++ [c]) ∧
    steps ≤ 6050 * Nat.log 2 (w.length + 2) + 49000 := by
  rcases h with ⟨hlen, hom_inv, hom_tot, hbwtV, hbwt_fst, hbwt_snd, hact_mem, hact_idx,
    halphaV, halpha_sort, halpha_ent, halpha_miss⟩
  set ids := s.om.toList
  set bwt := cpaBwt w
  set lcp := cpaLcp w
  set rStar := activeRank w
  have hids_nd : ids.Nodup := hom_inv.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  have hids_len : ids.length = w.length + 1 := by
    have h1 : s.om.cur.total = s.om.cur.toList.length :=
      hom_inv.2.2.1.1.2.2.2.2.2.2.2.2.2.2.1
    have h2 : s.om.cur.total = s.om.total := hom_inv.2.2.2.1
    change s.om.cur.toList.length = w.length + 1
    omega
  have hbwt_len : bwt.length = w.length + 1 := cpaBwt_length w
  have hlcp_len : lcp.length = w.length + 1 := cpaLcp_length w
  have hids_bwt_len : ids.length = bwt.length := by omega
  have hrStar_lt : rStar < w.length + 1 := by
    have := activeRank_lt w; rw [(isCpa_cpa w).length_eq] at this; exact this
  have hget_act : ids[rStar]'(by omega) = s.activeId := by
    have hlt := List.idxOf_lt_length_of_mem hact_mem
    have h1 := List.getElem_idxOf hlt
    simpa only [hact_idx] using h1
  have hcmp_iff : ∀ u ∈ ids, ∀ v ∈ ids,
      s.om.compare u v = true ↔ ids.idxOf u < ids.idxOf v := fun u hu v hv =>
    OrderMaintenance.compare_iff_idxOf_lt hom_inv hu hv
  have hbwt_rStar : bwt[rStar]? = some none := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [bwt, cpaBwt_eq_map, List.getElem_map]
    rw [cpa_getElem_activeRank]
    simp
  -- 1. `rankOf activeId` returns `rStar`.
  have hrankAct := BwtAvl.rankOf_spec hbwtV (cmp := s.om.compare) (target := s.activeId)
    (by rw [hbwt_fst]; exact hids_nd)
    (by rw [hbwt_fst]; exact hact_mem)
    (fun u hu => by
      rw [hbwt_fst] at hu ⊢; exact hcmp_iff s.activeId hact_mem u hu)
  rcases hR_eq : s.bwtTree.rankOf s.om.compare s.activeId with ⟨rStar', stR⟩
  rw [hR_eq] at hrankAct; dsimp only at hrankAct
  have hrStar'_eq : rStar' = rStar := by
    rw [hrankAct.1, hbwt_fst, hact_idx]
  -- 2. `alphaTree.query` returns exact `(cLt, cnt, predId?, succId?, stQ)`.
  have hq_pre : ∀ p ∈ s.alphaTree.toList, p.2.ShapeValid ∧
      p.2.toList.Pairwise (fun a b =>
        s.om.compare b s.activeId = true → s.om.compare a s.activeId = true) := by
    intro p hp
    obtain ⟨hV, _, hsub, hpw, _⟩ := halpha_ent p hp
    refine ⟨hV, hpw.imp_of_mem fun {a b} ha hb hab hcmp => ?_⟩
    rw [hcmp_iff a (hsub a ha) s.activeId hact_mem]
    rw [hcmp_iff b (hsub b hb) s.activeId hact_mem] at hcmp
    exact lt_trans hab hcmp
  have hq := CharAvl.query_spec c halphaV halpha_sort hq_pre
  rcases hQ_eq : s.alphaTree.query c s.om.compare s.activeId with ⟨cLt, cnt, predId?, succId?, stQ⟩
  rw [hQ_eq] at hq; dsimp only at hq
  rcases hq with ⟨hcLt_eq, hq_found, hq_miss⟩
  -- Prove `tc.size = bwt.count (some d)` for every `(d, tc) ∈ s.alphaTree.toList`!
  have htc_map : ∀ p ∈ s.alphaTree.toList,
      p.2.toList.map ids.idxOf =
        (List.range bwt.length).filter fun r => decide (bwt[r]? = some (some p.1)) := by
    intro p hp
    obtain ⟨_, _, hsub, hpw, hiff⟩ := halpha_ent p hp
    exact tc_map_idxOf_eq hids_nd hids_bwt_len hsub hpw hiff
  have htc_size : ∀ p ∈ s.alphaTree.toList, p.2.size = bwt.count (some p.1) := by
    intro p hp
    obtain ⟨hV, _⟩ := halpha_ent p hp
    rw [hV.size_eq_length, ← List.length_map (f := ids.idxOf), htc_map p hp]
    exact range_filter_count_eq bwt (some p.1)
  -- Prove `cLt` matches `cpa_step_correct`!
  have hcLt_spec :
      cLt = bwt.countP (fun o => match o with | some d => decide (d < c) | none => false) := by
    set L := (s.alphaTree.toList.filter fun e => decide (e.1 < c)).map Prod.fst
    have hL_nd : L.Nodup := by
      have hpw_f := halpha_sort.filter (fun e => decide (e.1 < c))
      exact (List.pairwise_map.mpr hpw_f).imp (fun h => ne_of_lt h)
    have hsum_eq : cLt = (L.map fun d => bwt.count (some d)).sum := by
      rw [hcLt_eq]
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      exact htc_size p (List.mem_of_mem_filter hp)
    rw [hsum_eq, sum_map_count_some L hL_nd bwt]
    refine List.countP_congr fun o ho => ?_
    cases o with
    | none => rfl
    | some d =>
      simp only [decide_eq_true_eq]
      constructor
      · intro hd
        rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
        exact decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      · intro hdc
        obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem ho
        have hex : ∃ tc, (d, tc) ∈ s.alphaTree.toList := by
          by_contra hno; push Not at hno
          exact halpha_miss d hno r (by rw [List.getElem?_eq_getElem hr, hr_eq])
        rcases hex with ⟨tc, htc⟩
        exact List.mem_map.mpr ⟨(d, tc), List.mem_filter.mpr ⟨htc, decide_eq_true hdc⟩, rfl⟩
  -- Prove `cnt`, `pred?`, `succ?` satisfy `cpa_step_correct` hypotheses AND step bounds!
  set predPair :=
    match predId? with
    | none => (none, 0)
    | some pId => let (p, st) := s.bwtTree.rankOf s.om.compare pId; (some p, st)
  set succPair :=
    match succId? with
    | none => (none, 0)
    | some qId => let (q, st) := s.bwtTree.rankOf s.om.compare qId; (some q, st)
  set pred? := predPair.1
  set stP := predPair.2
  set succ? := succPair.1
  set stS := succPair.2
  -- Height bounds for `bwtTree`, `alphaTree`, and every `tc`.
  have hbwt_ht : s.bwtTree.height ≤ 2 * Nat.log 2 (w.length + 2) + 1 := by
    have h1 := hbwtV.height_le_two_mul_log
    have h2 : s.bwtTree.size = w.length + 1 := by
      rw [hbwtV.size_eq_length, ← List.length_map (f := Prod.fst), hbwt_fst, hids_len]
    rw [h2] at h1; exact h1
  have halpha_len : s.alphaTree.toList.length ≤ w.length + 1 := by
    have hkeys_nd : (s.alphaTree.toList.map Prod.fst).Nodup :=
      (List.pairwise_map.mpr halpha_sort).imp fun h => ne_of_lt h
    have hle_sum : s.alphaTree.toList.length ≤
        ((s.alphaTree.toList.map Prod.fst).map fun d => bwt.count (some d)).sum := by
      have h1 : ∀ (M : List (α × IdAvl)), (∀ p ∈ M, 1 ≤ bwt.count (some p.1)) →
          M.length ≤ ((M.map Prod.fst).map fun d => bwt.count (some d)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons p ps ihM =>
          have hp1 := hM p List.mem_cons_self
          have hps := ihM fun q hq => hM q (List.mem_cons_of_mem _ hq)
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      refine h1 s.alphaTree.toList fun p hp => ?_
      rw [← htc_size p hp, (halpha_ent p hp).1.size_eq_length]
      exact List.length_pos_of_ne_nil (halpha_ent p hp).2.1
    rw [sum_map_count_some _ hkeys_nd bwt] at hle_sum
    exact le_trans hle_sum (hbwt_len ▸ List.countP_le_length)
  have halpha_ht : s.alphaTree.height ≤ 2 * Nat.log 2 (w.length + 2) + 1 := by
    have h1 := halphaV.height_le_two_mul_log
    have hsz : s.alphaTree.nodeCount = s.alphaTree.toList.length := halphaV.nodeCount_eq_length
    have hlog := Nat.log_mono_right (b := 2) (by omega : s.alphaTree.nodeCount + 1 ≤ w.length + 2)
    omega
  have htc_ht : ∀ p ∈ s.alphaTree.toList, p.2.height ≤ 2 * Nat.log 2 (w.length + 2) + 1 := by
    intro p hp
    have hV := (halpha_ent p hp).1
    have h1 := hV.height_le_two_mul_log
    have hlen_p : p.2.size ≤ w.length + 1 := by
      rw [htc_size p hp]
      exact le_trans List.count_le_length (by omega)
    have hlog := Nat.log_mono_right (b := 2) (by omega : p.2.size + 1 ≤ w.length + 2)
    omega
  -- Prove `cnt`, `pred?`, `succ?`, `stQ`, `stP`, `stS` specifications!
  have hquery_all :
      cnt = (bwt.take rStar).count (some c) ∧
      (match pred? with
        | none => ∀ p < rStar, bwt[p]? ≠ some (some c)
        | some p => p < rStar ∧ bwt[p]? = some (some c) ∧
            ∀ p', p < p' → p' < rStar → bwt[p']? ≠ some (some c)) ∧
      (match succ? with
        | none => ∀ q, rStar < q → bwt[q]? ≠ some (some c)
        | some q => rStar < q ∧ q < (cpa w).length ∧ bwt[q]? = some (some c) ∧
            ∀ q', rStar < q' → q' < q → bwt[q']? ≠ some (some c)) ∧
      stQ ≤ 4 * Nat.log 2 (w.length + 2) + 4 ∧
      stP ≤ 2 * Nat.log 2 (w.length + 2) + 2 ∧
      stS ≤ 2 * Nat.log 2 (w.length + 2) + 2 := by
    by_cases hex : ∃ tc, (c, tc) ∈ s.alphaTree.toList
    · rcases hex with ⟨tc, htc_mem⟩
      obtain ⟨hcnt, hpid, hqid, hstQ⟩ := hq_found tc htc_mem
      obtain ⟨htcV, _, htc_sub, htc_pw, htc_iff⟩ := halpha_ent (c, tc) htc_mem
      have hact_not_tc : s.activeId ∉ tc.toList := by
        intro hm
        have h1 := (htc_iff rStar (by omega)).mp (by rw [hget_act]; exact hm)
        rw [hbwt_rStar] at h1; cases h1
      have hfiltL_map : (tc.toList.filter fun u => s.om.compare u s.activeId).map ids.idxOf =
          (List.range rStar).filter fun r => decide (bwt[r]? = some (some c)) := by
        refine eq_of_pairwise_lt_of_mem_iff
          (List.pairwise_map.mpr (htc_pw.filter _)) ((pairwise_lt_range _).filter _) fun r => ?_
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨u, ⟨hu, hcmp⟩, rfl⟩
          have huid := htc_sub u hu
          have hlt := (hcmp_iff u huid s.activeId hact_mem).mp hcmp
          rw [hact_idx] at hlt
          have hlt_len : ids.idxOf u < ids.length := List.idxOf_lt_length_of_mem huid
          refine ⟨hlt, (htc_iff (ids.idxOf u) hlt_len).mp ?_⟩
          simpa [List.getElem_idxOf hlt_len] using hu
        · rintro ⟨hr, hb⟩
          have hlt_len : r < ids.length := by omega
          have hmem_tc : ids[r] ∈ tc.toList := (htc_iff r hlt_len).mpr hb
          have hidx_r : ids.idxOf ids[r] = r := nodup_idxOf_getElem hids_nd r hlt_len
          refine ⟨ids[r], ⟨hmem_tc, ?_⟩, hidx_r⟩
          rw [hcmp_iff _ (List.getElem_mem hlt_len) s.activeId hact_mem, hidx_r, hact_idx]
          exact hr
      have hfiltR_map : (tc.toList.filter fun u => !s.om.compare u s.activeId).map ids.idxOf =
          (List.range bwt.length).filter
            fun r => decide (rStar < r ∧ bwt[r]? = some (some c)) := by
        refine eq_of_pairwise_lt_of_mem_iff
          (List.pairwise_map.mpr (htc_pw.filter _)) ((pairwise_lt_range _).filter _) fun r => ?_
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Bool.not_eq_true']
        constructor
        · rintro ⟨u, ⟨hu, hncmp⟩, rfl⟩
          have huid := htc_sub u hu
          have hnotlt : ¬ (ids.idxOf u < rStar) := by
            intro hlt
            have := (hcmp_iff u huid s.activeId hact_mem).mpr (hact_idx.symm ▸ hlt)
            rw [this] at hncmp; cases hncmp
          have hne_rStar : ids.idxOf u ≠ rStar := by
            intro heq
            have hequ : u = s.activeId :=
              (List.idxOf_inj huid).mp (heq.trans hact_idx.symm)
            exact hact_not_tc (hequ ▸ hu)
          have hlt_len : ids.idxOf u < ids.length := List.idxOf_lt_length_of_mem huid
          refine ⟨hids_bwt_len ▸ hlt_len, by omega, (htc_iff (ids.idxOf u) hlt_len).mp ?_⟩
          simpa [List.getElem_idxOf hlt_len] using hu
        · rintro ⟨hr, hgt, hb⟩
          have hlt_len : r < ids.length := hids_bwt_len.symm ▸ hr
          have hmem_tc : ids[r] ∈ tc.toList := (htc_iff r hlt_len).mpr hb
          have hidx_r : ids.idxOf ids[r] = r := nodup_idxOf_getElem hids_nd r hlt_len
          refine ⟨ids[r], ⟨hmem_tc, ?_⟩, hidx_r⟩
          cases hc : s.om.compare ids[r] s.activeId
          · rfl
          · have hlt := (hcmp_iff _ (List.getElem_mem hlt_len) s.activeId hact_mem).mp hc
            rw [hidx_r, hact_idx] at hlt; omega
      have hcnt_eq : cnt = (bwt.take rStar).count (some c) := by
        rw [hcnt, ← List.length_map (f := ids.idxOf), hfiltL_map]
        have htake_len : (bwt.take rStar).length = rStar := by simp; omega
        rw [← range_filter_count_eq (bwt.take rStar) (some c), htake_len]
        congr 1
        refine List.filter_congr fun r hr => ?_
        rw [List.mem_range] at hr
        rw [List.getElem?_take_of_lt hr]
      -- Pred spec
      have hpred_spec : (match pred? with
          | none => ∀ p < rStar, bwt[p]? ≠ some (some c)
          | some p => p < rStar ∧ bwt[p]? = some (some c) ∧
              ∀ p', p < p' → p' < rStar → bwt[p']? ≠ some (some c)) ∧
          stP ≤ 2 * Nat.log 2 (w.length + 2) + 2 := by
        cases hpid_case : predId? with
        | none =>
          have hp_none : pred? = none := by simp [pred?, predPair, hpid_case]
          have hst_0 : stP = 0 := by simp [stP, predPair, hpid_case]
          rw [hp_none, hst_0]
          refine ⟨fun p hp hb => ?_, by omega⟩
          rw [hpid_case] at hpid
          have hnil : tc.toList.filter (fun u => s.om.compare u s.activeId) = [] :=
            List.getLast?_eq_none_iff.mp hpid.symm
          have hmap_nil : ((List.range rStar).filter fun r =>
              decide (bwt[r]? = some (some c))) = [] := by
            rw [← hfiltL_map, hnil]; rfl
          have hmem : p ∈ (List.range rStar).filter fun r => decide (bwt[r]? = some (some c)) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hp, decide_eq_true hb⟩
          rw [hmap_nil] at hmem; cases hmem
        | some pId =>
          have hpId_mem_filt : pId ∈ tc.toList.filter (fun u => s.om.compare u s.activeId) := by
            rw [hpid_case] at hpid
            exact List.mem_of_getLast? hpid.symm
          have hpId_in_ids : pId ∈ ids := htc_sub pId (List.mem_of_mem_filter hpId_mem_filt)
          have hrP := BwtAvl.rankOf_spec hbwtV (cmp := s.om.compare) (target := pId)
            (by rw [hbwt_fst]; exact hids_nd) (by rw [hbwt_fst]; exact hpId_in_ids)
            (fun u hu => by rw [hbwt_fst] at hu ⊢; exact hcmp_iff pId hpId_in_ids u hu)
          rcases hrP_eq : s.bwtTree.rankOf s.om.compare pId with ⟨p, stP0⟩
          rw [hrP_eq] at hrP; dsimp only at hrP
          have hp_some : pred? = some p := by simp [pred?, predPair, hpid_case, hrP_eq]
          have hstP_eq : stP = stP0 := by simp [stP, predPair, hpid_case, hrP_eq]
          rw [hp_some, hstP_eq]
          have hp_eq : p = ids.idxOf pId := by rw [hrP.1, hbwt_fst]
          have hlast_map : ((List.range rStar).filter fun r =>
              decide (bwt[r]? = some (some c))).getLast? = some p := by
            rw [← hfiltL_map, List.getLast?_map, ← hpid, hpid_case, Option.map_some, hp_eq]
          have hp_mem := List.mem_of_getLast? hlast_map
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp_mem
          refine ⟨⟨hp_mem.1, hp_mem.2, fun p' hp'1 hp'2 hb' => ?_⟩, by omega⟩
          set FL := (List.range rStar).filter fun r => decide (bwt[r]? = some (some c))
          have hp'_mem : p' ∈ FL :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hp'2, decide_eq_true hb'⟩
          have hne : FL ≠ [] := fun h => by rw [h] at hp'_mem; cases hp'_mem
          have hlast_eq : FL.getLast hne = p := by
            rw [List.getLast?_eq_some_getLast hne] at hlast_map
            exact Option.some.inj hlast_map
          have hpw_FL : FL.Pairwise (· < ·) := (pairwise_lt_range rStar).filter _
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'_mem
          have hle_last : FL[i] ≤ FL.getLast hne := by
            rw [List.getLast_eq_getElem]
            by_cases heq : i = FL.length - 1
            · subst heq; exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw_FL i (FL.length - 1) hi
                (by omega) (by omega))
          rw [hlast_eq] at hle_last; omega
      -- Succ spec
      have hsucc_spec : (match succ? with
          | none => ∀ q, rStar < q → bwt[q]? ≠ some (some c)
          | some q => rStar < q ∧ q < (cpa w).length ∧ bwt[q]? = some (some c) ∧
              ∀ q', rStar < q' → q' < q → bwt[q']? ≠ some (some c)) ∧
          stS ≤ 2 * Nat.log 2 (w.length + 2) + 2 := by
        cases hqid_case : succId? with
        | none =>
          have hq_none : succ? = none := by simp [succ?, succPair, hqid_case]
          have hst_0 : stS = 0 := by simp [stS, succPair, hqid_case]
          rw [hq_none, hst_0]
          refine ⟨fun q hq hb => ?_, by omega⟩
          rw [hqid_case] at hqid
          have hnil : tc.toList.filter (fun u => !s.om.compare u s.activeId) = [] :=
            List.head?_eq_none_iff.mp hqid.symm
          have hmap_nil : ((List.range bwt.length).filter fun r =>
              decide (rStar < r ∧ bwt[r]? = some (some c))) = [] := by
            rw [← hfiltR_map, hnil]; rfl
          have hq_lt : q < bwt.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hb; cases hb
          have hmem : q ∈ (List.range bwt.length).filter fun r =>
              decide (rStar < r ∧ bwt[r]? = some (some c)) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, decide_eq_true ⟨hq, hb⟩⟩
          rw [hmap_nil] at hmem; cases hmem
        | some qId =>
          have hqId_mem_filt : qId ∈ tc.toList.filter (fun u => !s.om.compare u s.activeId) := by
            rw [hqid_case] at hqid
            exact List.mem_of_head? hqid.symm
          have hqId_in_ids : qId ∈ ids := htc_sub qId (List.mem_of_mem_filter hqId_mem_filt)
          have hrQ := BwtAvl.rankOf_spec hbwtV (cmp := s.om.compare) (target := qId)
            (by rw [hbwt_fst]; exact hids_nd) (by rw [hbwt_fst]; exact hqId_in_ids)
            (fun u hu => by rw [hbwt_fst] at hu ⊢; exact hcmp_iff qId hqId_in_ids u hu)
          rcases hrQ_eq : s.bwtTree.rankOf s.om.compare qId with ⟨q, stS0⟩
          rw [hrQ_eq] at hrQ; dsimp only at hrQ
          have hq_some : succ? = some q := by simp [succ?, succPair, hqid_case, hrQ_eq]
          have hstS_eq : stS = stS0 := by simp [stS, succPair, hqid_case, hrQ_eq]
          rw [hq_some, hstS_eq]
          have hq_eq : q = ids.idxOf qId := by rw [hrQ.1, hbwt_fst]
          have hhead_map : ((List.range bwt.length).filter fun r =>
              decide (rStar < r ∧ bwt[r]? = some (some c))).head? = some q := by
            rw [← hfiltR_map, List.head?_map, ← hqid, hqid_case, Option.map_some, hq_eq]
          have hq_mem := List.mem_of_head? hhead_map
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq_mem
          have hcpa_len : (cpa w).length = bwt.length := by
            rw [(isCpa_cpa w).length_eq, hbwt_len]
          refine ⟨⟨hq_mem.2.1, hcpa_len.symm ▸ hq_mem.1, hq_mem.2.2, fun q' hq'1 hq'2 hb' => ?_⟩,
            by omega⟩
          set FR := (List.range bwt.length).filter
            fun r => decide (rStar < r ∧ bwt[r]? = some (some c))
          have hq'_mem : q' ∈ FR :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hq'1, hb'⟩⟩
          have hpw_FR : FR.Pairwise (· < ·) := (pairwise_lt_range bwt.length).filter _
          cases hFR : FR with
          | nil => rw [hFR] at hq'_mem; cases hq'_mem
          | cons hd tl =>
            rw [hFR] at hhead_map hq'_mem hpw_FR
            have hhd : hd = q := Option.some.inj hhead_map
            subst hhd
            rw [List.pairwise_cons] at hpw_FR
            rcases List.mem_cons.mp hq'_mem with rfl | htl
            · omega
            · have := hpw_FR.1 q' htl; omega
      have htc_ht' : tc.height ≤ 2 * Nat.log 2 (w.length + 2) + 1 := htc_ht (c, tc) htc_mem
      exact ⟨hcnt_eq, hpred_spec.1, hsucc_spec.1, by omega, hpred_spec.2, hsucc_spec.2⟩
    · push Not at hex
      obtain ⟨hcnt0, hp0, hq0, hstQ⟩ := hq_miss hex
      have hp_none : pred? = none := by simp [pred?, predPair, hp0]
      have hstP_0 : stP = 0 := by simp [stP, predPair, hp0]
      have hq_none : succ? = none := by simp [succ?, succPair, hq0]
      have hstS_0 : stS = 0 := by simp [stS, succPair, hq0]
      have hcnt_zero : (bwt.take rStar).count (some c) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hm
        have hlt : r < rStar := by simp at hr; omega
        have hget : bwt[r]? = some (some c) := by
          rw [← List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hr, hreq]
        exact halpha_miss c hex r hget
      rw [hp_none, hq_none, hstP_0, hstS_0]
      exact ⟨by omega, fun p _ => halpha_miss c hex p, fun q _ => halpha_miss c hex q,
        by omega, by omega, by omega⟩
  rcases hquery_all with ⟨hcnt_spec, hpred_spec, hsucc_spec, hstQ_bd, hstP_bd, hstS_bd⟩
  -- 3. `rangeMinOpt` computes `lcpL` and `lcpR` exactly!
  set lcpLPair :=
    match pred? with
    | none => (0, 0)
    | some p => let (m, st) := s.bwtTree.rangeMinOpt (p + 1) rStar; (1 + m.getD 0, st)
  set lcpRPair :=
    match succ? with
    | none => (0, 0)
    | some q => let (m, st) := s.bwtTree.rangeMinOpt (rStar + 1) q; (1 + m.getD 0, st)
  set lcpL := lcpLPair.1
  set stL := lcpLPair.2
  set lcpR := lcpRPair.1
  set stRr := lcpRPair.2
  have hlcpL_eq : lcpL =
      pred?.elim 0 (fun p => 1 + rangeMin (cpaLcp w) (p + 1) (activeRank w)) := by
    have h : ∀ (pr : Option ℕ)
        (hp : match pr with
          | none => ∀ p < rStar, bwt[p]? ≠ some (some c)
          | some p => p < rStar ∧ bwt[p]? = some (some c) ∧
              ∀ p', p < p' → p' < rStar → bwt[p']? ≠ some (some c)),
        (match pr with
         | none => (0, 0)
         | some p => let (m, st) := s.bwtTree.rangeMinOpt (p + 1) rStar; (1 + m.getD 0, st)).1 =
        pr.elim 0 (fun p => 1 + rangeMin (cpaLcp w) (p + 1) (activeRank w)) := by
      intro pr hp
      cases pr with
      | none => rfl
      | some p =>
        dsimp only [Option.elim]
        have hrm := BwtAvl.rangeMinOpt_eq_rangeMin hbwtV (lo := p + 1) (hi := rStar)
          (by omega)
          (by rw [← List.length_map (f := Prod.fst), hbwt_fst, hids_len]; exact hrStar_lt)
        rw [hbwt_snd] at hrm
        rw [hrm]; rfl
    exact h pred? hpred_spec
  have hstL_bd : stL ≤ 8 * Nat.log 2 (w.length + 2) + 5 := by
    have h : ∀ (pr : Option ℕ),
        (match pr with
         | none => (0, 0)
         | some p => let (m, st) := s.bwtTree.rangeMinOpt (p + 1) rStar; (1 + m.getD 0, st)).2 ≤
        8 * Nat.log 2 (w.length + 2) + 5 := by
      intro pr; cases pr with
      | none => simp
      | some p =>
        dsimp only
        have hsp := (BwtAvl.rangeMinOpt_spec hbwtV (p + 1) rStar).2.2
        omega
    exact h pred?
  have hlcpR_eq : lcpR =
      succ?.elim 0 (fun q => 1 + rangeMin (cpaLcp w) (activeRank w + 1) q) := by
    have h : ∀ (sc : Option ℕ)
        (hs : match sc with
          | none => ∀ q, rStar < q → bwt[q]? ≠ some (some c)
          | some q => rStar < q ∧ q < (cpa w).length ∧ bwt[q]? = some (some c) ∧
              ∀ q', rStar < q' → q' < q → bwt[q']? ≠ some (some c)),
        (match sc with
         | none => (0, 0)
         | some q => let (m, st) := s.bwtTree.rangeMinOpt (rStar + 1) q; (1 + m.getD 0, st)).1 =
        sc.elim 0 (fun q => 1 + rangeMin (cpaLcp w) (activeRank w + 1) q) := by
      intro sc hs
      cases sc with
      | none => rfl
      | some q =>
        dsimp only [Option.elim]
        have hq_lt : q < s.bwtTree.toList.length := by
          rw [← List.length_map (f := Prod.fst), hbwt_fst, hids_len]
          have := hs.2.1; rw [(isCpa_cpa w).length_eq] at this; exact this
        have hrm := BwtAvl.rangeMinOpt_eq_rangeMin hbwtV (lo := rStar + 1) (hi := q)
          (by omega) hq_lt
        rw [hbwt_snd] at hrm
        rw [hrm]; rfl
    exact h succ? hsucc_spec
  have hstRr_bd : stRr ≤ 8 * Nat.log 2 (w.length + 2) + 5 := by
    have h : ∀ (sc : Option ℕ),
        (match sc with
         | none => (0, 0)
         | some q => let (m, st) := s.bwtTree.rangeMinOpt (rStar + 1) q; (1 + m.getD 0, st)).2 ≤
        8 * Nat.log 2 (w.length + 2) + 5 := by
      intro sc; cases sc with
      | none => simp
      | some q =>
        dsimp only
        have hsp := (BwtAvl.rangeMinOpt_spec hbwtV (rStar + 1) q).2.2
        omega
    exact h succ?
  -- 4. Invoke `cpa_step_apply`!
  set rNew := 1 + cLt + cnt
  have hrNew_eq : rNew = 1 +
      (cpaBwt w).countP (fun o => match o with | some d => decide (d < c) | none => false) +
      ((cpaBwt w).take (activeRank w)).count (some c) := by
    dsimp only [rNew]
    rw [hcLt_spec, hcnt_spec]
  rcases cpa_step_apply w c pred? succ? hpred_spec hsucc_spec rNew lcpL lcpR
      hrNew_eq hlcpL_eq hlcpR_eq with
    ⟨hact_new, hbwt_new, hlcp_new, halpha_new⟩
  have hrNew_le : rNew ≤ w.length + 1 := by
    have hlt := activeRank_lt (w ++ [c])
    rw [(isCpa_cpa (w ++ [c])).length_eq, List.length_append, List.length_singleton,
      hact_new] at hlt
    omega
  -- 5. `alphaTree.insertId` specification!
  have hinsA_pre : ∀ p ∈ s.alphaTree.toList, p.2.ShapeValid ∧
      (p.1 = c →
        p.2.toList.Pairwise fun a b =>
          s.om.compare s.activeId a = true → s.om.compare s.activeId b = true) := by
    intro p hp
    obtain ⟨hV, _, hsub, hpw, _⟩ := halpha_ent p hp
    refine ⟨hV, fun _ => hpw.imp_of_mem fun {a b} ha hb hab hcmp => ?_⟩
    rw [hcmp_iff s.activeId hact_mem b (hsub b hb)]
    rw [hcmp_iff s.activeId hact_mem a (hsub a ha)] at hcmp
    exact lt_trans hcmp hab
  have hinsA := CharAvl.insertId_spec c halphaV halpha_sort hinsA_pre
  rcases hAI_eq : s.alphaTree.insertId c s.om.compare s.activeId with ⟨alphaTree', stAI⟩
  rw [hAI_eq] at hinsA; dsimp only at hinsA
  rcases hinsA with ⟨halpha'V, halpha'S, _, _, halpha'_other,
    ⟨tc', htc'_mem, htc'V, htc'_miss, htc'_hit⟩⟩
  have hstAI_bd : stAI ≤ 8 * Nat.log 2 (w.length + 2) + 6 := by
    by_cases hex : ∃ tc, (c, tc) ∈ s.alphaTree.toList
    · rcases hex with ⟨tc, htc⟩
      have h1 := (htc'_hit tc htc).2
      have h2 : tc.height ≤ 2 * Nat.log 2 (w.length + 2) + 1 := htc_ht (c, tc) htc
      omega
    · push Not at hex
      have h1 := (htc'_miss hex).2
      omega
  -- 6. `getAtRank (rNew - 1)` and `om.insertAfter`!
  have hget := BwtAvl.getAtRank_spec hbwtV (k := rNew - 1)
    (by rw [← List.length_map (f := Prod.fst), hbwt_fst, hids_len]; omega)
  rcases hG_eq : s.bwtTree.getAtRank (rNew - 1) with ⟨predOmOpt, stGet⟩
  rw [hG_eq] at hget; dsimp only at hget
  have hpredOm_eq : predOmOpt.getD 0 = ids[rNew - 1]'(by omega) := by
    rw [hget.1]; simp only [Option.getD_some]
    have hlt_bwt : rNew - 1 < s.bwtTree.toList.length := by
      rw [← List.length_map (f := Prod.fst), hbwt_fst, hids_len]; omega
    have h1 : (s.bwtTree.toList.map Prod.fst)[rNew - 1]'(by simpa using hlt_bwt) =
        (s.bwtTree.toList[rNew - 1]'hlt_bwt).1 := List.getElem_map Prod.fst
    simpa only [hbwt_fst] using h1.symm
  have hpredOm_mem : predOmOpt.getD 0 ∈ ids := by
    rw [hpredOm_eq]; exact List.getElem_mem (by omega)
  have hom_ins := OrderMaintenance.insertAfter_spec hom_inv hpredOm_mem
  rcases hOm_eq : s.om.insertAfter (predOmOpt.getD 0) with ⟨om', newId, stOm⟩
  rw [hOm_eq] at hom_ins; dsimp only at hom_ins
  rcases hom_ins with ⟨hom'V, hnewId_eq, hom'_list, hom'_tot, hstOm⟩
  have hom'_toList : om'.toList = ids.take rNew ++ newId :: ids.drop rNew := by
    rw [hom'_list, hpredOm_eq]
    exact insertAfterList_getElem_eq hids_nd (by omega) (by omega) newId
  have hnew_not_ids : newId ∉ ids := by
    have hmem_om := hom_inv.2.2.2.2.2.2.2.2.1
    intro hm
    have := (hmem_om newId).mp hm
    omega
  obtain ⟨hidx_new, hidx_old⟩ := idxOf_insert_at (r := rNew) (by omega) hnew_not_ids
  rw [← hom'_toList] at hidx_new hidx_old
  -- 7. `bwtTree` update (`setLcpAtRank` + `insertAtRank`)!
  set bwt1Pair :=
    if rNew < s.len + 1 then s.bwtTree.setLcpAtRank rNew lcpR else (s.bwtTree, 0)
  set bwt1 := bwt1Pair.1
  set stSet := bwt1Pair.2
  have hbwt1_spec : bwt1.ShapeValid ∧ bwt1.height = s.bwtTree.height ∧
      bwt1.toList.map Prod.fst = ids ∧
      bwt1.toList.map Prod.snd = (if rNew < lcp.length then lcp.set rNew lcpR else lcp) ∧
      stSet ≤ 2 * Nat.log 2 (w.length + 2) + 2 := by
    by_cases hlt : rNew < s.len + 1
    · have hlt_t : rNew < s.bwtTree.toList.length := by
        rw [← List.length_map (f := Prod.fst), hbwt_fst, hids_len]; omega
      have hset := BwtAvl.setLcpAtRank_spec hbwtV hlt_t lcpR
      rcases hS_eq : s.bwtTree.setLcpAtRank rNew lcpR with ⟨b1, st1⟩
      rw [hS_eq] at hset; dsimp only at hset
      have hb1_eq : bwt1 = b1 := by simp [bwt1, bwt1Pair, hlt, hS_eq]
      have hst1_eq : stSet = st1 := by simp [stSet, bwt1Pair, hlt, hS_eq]
      rw [hb1_eq, hst1_eq]
      have hlt_lcp : rNew < lcp.length := by omega
      simp only [hlt_lcp, ↓reduceIte]
      exact ⟨hset.1, hset.2.1, hset.2.2.1.trans hbwt_fst,
        hset.2.2.2.1.trans (by rw [hbwt_snd]), by omega⟩
    · have hb1_eq : bwt1 = s.bwtTree := by simp [bwt1, bwt1Pair, hlt]
      have hst1_eq : stSet = 0 := by simp [stSet, bwt1Pair, hlt]
      rw [hb1_eq, hst1_eq]
      have hnlt_lcp : ¬ (rNew < lcp.length) := by omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hnlt_lcp]
      exact ⟨hbwtV, rfl, hbwt_fst, hbwt_snd, by omega⟩
  rcases hbwt1_spec with ⟨hbwt1V, hbwt1h, hbwt1_fst, hbwt1_snd, hstSet_bd⟩
  have hinsB := BwtAvl.insertAtRank_spec hbwt1V (k := rNew)
    (by rw [← List.length_map (f := Prod.fst), hbwt1_fst, hids_len]; exact hrNew_le) newId lcpL
  rcases hIB_eq : bwt1.insertAtRank rNew newId lcpL with ⟨bwt2, stIns⟩
  rw [hIB_eq] at hinsB; dsimp only at hinsB
  rcases hinsB with ⟨hbwt2V, hbwt2_list, _, _, hstIns_bd⟩
  -- Check `bwt2` maps!
  have hbwt2_fst : bwt2.toList.map Prod.fst = om'.toList := by
    rw [hbwt2_list, List.map_append, List.map_cons, List.map_take, List.map_drop,
      hbwt1_fst, hom'_toList]
  have hbwt2_snd : bwt2.toList.map Prod.snd = cpaLcp (w ++ [c]) :=
    bwt2_lcp_update hbwt2_list hbwt1_snd hlcp_new
  -- 8. Check `alphaTree'` entries & misses via `alphaTree_update_inv`!
  obtain ⟨halpha'_ent, halpha'_miss⟩ := alphaTree_update_inv hids_nd hids_bwt_len
    (by omega) (by omega) hact_mem hact_idx hget_act hbwt_rStar hnew_not_ids
    hom'_toList hbwt_new hidx_old hcmp_iff halpha_ent halpha_miss halpha'S halpha'_other
    htc'_mem htc'V (fun h => (htc'_miss h).1) (fun tc h => (htc'_hit tc h).1)
  -- Final assembly!
  have hstep_unfold : s.step c =
      ({ om := om'
         bwtTree := bwt2
         alphaTree := alphaTree'
         activeId := newId
         len := s.len + 1 },
        1 + max lcpL lcpR,
        stR + stQ + stP + stS + stL + stRr + stAI + stGet + stOm + stSet + stIns + 10) := by
    clear hpred_spec hsucc_spec hlcpL_eq hlcpR_eq
    dsimp only [step]
    rw [hR_eq]; dsimp only
    rw [hQ_eq]; dsimp only
    rw [hrStar'_eq]
    have hP : (match predId? with
        | none => (none, 0)
        | some pId => let (p, st) := s.bwtTree.rankOf s.om.compare pId; (some p, st)) =
        (pred?, stP) := rfl
    have hS : (match succId? with
        | none => (none, 0)
        | some qId => let (q, st) := s.bwtTree.rankOf s.om.compare qId; (some q, st)) =
        (succ?, stS) := rfl
    rw [hP, hS]; dsimp only
    clear hP hS
    have hL : (match pred? with
        | none => (0, 0)
        | some p => let (m, st) := s.bwtTree.rangeMinOpt (p + 1) rStar; (1 + m.getD 0, st)) =
        (lcpL, stL) := rfl
    have hRr : (match succ? with
        | none => (0, 0)
        | some q => let (m, st) := s.bwtTree.rangeMinOpt (rStar + 1) q; (1 + m.getD 0, st)) =
        (lcpR, stRr) := rfl
    rw [hL, hRr]; dsimp only
    rw [hAI_eq]; dsimp only
    have hRdef : 1 + cLt + cnt = rNew := rfl
    rw [hRdef, hG_eq]; dsimp only
    rw [hOm_eq]; dsimp only
    have hB1 : (if rNew < s.len + 1 then s.bwtTree.setLcpAtRank rNew lcpR else (s.bwtTree, 0)) =
        (bwt1, stSet) := rfl
    rw [hB1]; dsimp only
    rw [hIB_eq]
  rw [hstep_unfold]
  dsimp only
  have hlog_om : Nat.log 2 s.om.total ≤ Nat.log 2 (w.length + 2) :=
    Nat.log_mono_right (by linarith)
  have hstOm' : stOm ≤ 6000 * Nat.log 2 (w.length + 2) + 48000 := by
    have : 6000 * Nat.log 2 s.om.total ≤ 6000 * Nat.log 2 (w.length + 2) :=
      Nat.mul_le_mul_left 6000 hlog_om
    exact le_trans hstOm (Nat.add_le_add_right this 48000)
  have hstIns' : stIns ≤ 2 * s.bwtTree.height + 1 := by rwa [hbwt1h] at hstIns_bd
  have hcost_bd := step_cost_arith hbwt_ht hrankAct.2 hstQ_bd hstP_bd hstS_bd hstL_bd hstRr_bd
    hstAI_bd hget.2 hstOm' hstSet_bd hstIns'
  refine ⟨⟨by simp [hlen], hom'V, by rw [hom'_tot, hom_tot]; simp, hbwt2V, hbwt2_fst, hbwt2_snd,
      by rw [hom'_toList]; simp, by rw [hidx_new, hact_new], halpha'V, halpha'S,
      halpha'_ent, halpha'_miss⟩,
    halpha_new.symm, hcost_bd⟩

end OnlineAlphaState

/-! ### `Cslib.DataStructure` Specification & Section 5.1 Theorem -/

/-- Operations of the online $\alpha_i$ computation machine. -/
inductive OnlineAlphaOp (α : Type*) where
  | append (c : α)

/-- State-transition specification for online computation of $\alpha(w[1..i])$. -/
@[expose] def onlineAlphaSpec (α : Type*) [LinearOrder α] : StateTransitionSpec where
  State := List α
  Op := OnlineAlphaOp α
  Result _ := ℕ
  valid _ _ := True
  step w o w' a :=
    match o with
    | .append c => w' = w ++ [c] ∧ a = alpha (w ++ [c])

/-- Native atomic-step execution relation for `OnlineAlphaState α`. -/
@[expose] def onlineAlphaExec (α : Type*) [LinearOrder α] :
    Execution (onlineAlphaSpec α) (OnlineAlphaState α) (ULift ℕ) :=
  fun s o a s' cost =>
    match o with
    | .append c =>
      let (sNext, out, st) := s.step c
      a = out ∧ s' = sNext ∧ cost = ULift.up st

lemma onlineAlphaExec_of_step {α : Type*} [LinearOrder α] {s s' : OnlineAlphaState α}
    {c : α} {a st : ℕ} (h : s.step c = (s', a, st)) :
    onlineAlphaExec α s (.append c) a s' (ULift.up st) := by
  dsimp only [onlineAlphaExec]; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- Verified implementation of `onlineAlphaSpec α` by `OnlineAlphaState α`. -/
def onlineAlphaImpl (α : Type*) [LinearOrder α] :
    StateTransitionImpl (onlineAlphaSpec α) (onlineAlphaExec α) where
  rep w s := s.Inv w
  total o _ _ := by
    cases o with
    | append c => exact ⟨_, _, _, rfl, rfl, rfl⟩
  correct {w s o a s' cost} hr _ he := by
    cases o with
    | append c =>
      rcases he with ⟨rfl, rfl, rfl⟩
      obtain ⟨hInv, hEq, _⟩ := OnlineAlphaState.step_spec hr c
      let w0 : List α := w
      exact ⟨w0 ++ [c], ⟨rfl, hEq⟩, hInv⟩

/-- Initial `OnlineAlphaState.init` represents the empty string `[]`. -/
theorem onlineAlpha_init_rep [LinearOrder α] :
    (onlineAlphaImpl α).rep [] OnlineAlphaState.init :=
  OnlineAlphaState.init_inv

/-- **Section 5.1 Theorem (`main.tex:287`)**: $\alpha_i = \alpha(w[1..i])$ can be computed online
in worst-case $O(\log n)$ time (`≤ 6050 * ⌊log₂(n + 2)⌋ + 49000` atomic steps) per character over
an arbitrary linearly ordered alphabet. -/
theorem theorem_online_alpha_worst_case (α : Type*) [LinearOrder α] :
    Bound (onlineAlphaImpl α) ULift.down (fun w _ => 6050 * Nat.log 2 (w.length + 2) + 49000) := by
  intro w s o a s' cost hr _ he
  cases o with
  | append c =>
    rcases he with ⟨_, _, rfl⟩
    exact (OnlineAlphaState.step_spec hr c).2.2

end

end Papers.arxiv_2510_16454
