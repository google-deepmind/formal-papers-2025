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

public import Papers.arxiv_2510_16454.PingPongTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Operational Specifications for `PingPongTree`

Proves exact `toList`, `CntOk`, and `PosSync` preservation for `PPNode.popExtreme`,
`PPNode.pushCanon`, and `PPNode.moveOne` under `MoveFrontier`.

## Main definitions
* `PPNode.CntOk`: structural count consistency and non-empty leaf invariant.
* `PPNode.MoveFrontier`: canonical target frontier order condition for `moveOne`.

## Main results
* `PPNode.popExtreme_spec`: popping extreme elements matches `List.dropLast`/`tail` and preserves
  `CntOk` and `PosSync`.
* `PPNode.pushCanon_spec`: pushing at a frontier-bounded canonical slot preserves `toList`,
  `CntOk`, and `PosSync`.
* `PPNode.moveOne_toList_posSync`: every atomic shadow-half move preserves `toList` identically.
-/

namespace Papers.arxiv_2510_16454

public section

namespace PPNode

/-! ### Exact `toList` and `PosSync` Preservation for Every Atomic Operation -/

private lemma flatMap_nodup_disjoint {α β : Type*} (f : α → List β) :
    ∀ (l : List α), l.Nodup → (l.flatMap f).Nodup →
      ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ z, z ∈ f a → z ∉ f b
  | [], _, _, _, _, ha, _, _, _, _, _ => by cases ha
  | u :: us, hndu, hndf, a, b, ha, hb, hab, z, hza, hzb => by
    rw [List.nodup_cons] at hndu
    rw [List.flatMap_cons, List.nodup_append] at hndf
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · exact hab rfl
    · exact hndf.2.2 z hza z (List.mem_flatMap.mpr ⟨b, hb', hzb⟩) rfl
    · exact hndf.2.2 z hzb z (List.mem_flatMap.mpr ⟨a, ha', hza⟩) rfl
    · exact flatMap_nodup_disjoint f us hndu.2 hndf.2.1 a b ha' hb' hab z hza hzb

/-- Helper: `findSlotAll` returns the unique extreme non-empty slot. -/
lemma findSlotAll_spec {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (popMax : Bool) {i : Fin 32}
    (hf : findSlotAll ch popMax = some i) :
    (ch i).isSome = true ∧
    ∀ j : Fin 32, (if popMax then i.val < j.val else j.val < i.val) → ch j = none := by
  rw [findSlotAll_eq] at hf
  have h1 := List.find?_some hf
  refine ⟨h1, fun j hlt => ?_⟩
  have hnone := List.find?_eq_some_iff_append.mp hf
  rcases hnone with ⟨_, pre, suf, heq, hpre⟩
  -- `j` appears strictly before `i` in `order`!
  have hidx_j : j ∈ pre := by
    have hnd : (if popMax then (List.finRange 32).reverse else List.finRange 32).Nodup := by
      cases popMax <;> simp [List.nodup_finRange]
    have hmem_j : j ∈ pre ++ i :: suf := by
      rw [← heq]; cases popMax <;> simp [List.mem_finRange]
    have hne : j ≠ i := fun h => by cases popMax <;> simp [h] at hlt
    rcases List.mem_append.mp hmem_j with hjpre | hjsuf
    · exact hjpre
    · exfalso
      have hjsuf' : j ∈ suf := (List.mem_cons.mp hjsuf).resolve_left hne
      -- Show `order` is sorted (decreasing if `popMax`, increasing if `!popMax`), contradicting
      -- `hlt`!
      have hpw : (pre ++ i :: suf).Pairwise
          (fun a b : Fin 32 => if popMax then b.val < a.val else a.val < b.val) := by
        rw [← heq]
        cases popMax
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
        · simp only [↓reduceIte, List.pairwise_reverse]
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
      have hrel := ((List.pairwise_append.mp hpw).2.1 |> List.pairwise_cons.mp).1 j hjsuf'
      cases popMax <;> simp at hrel hlt <;> omega
  have hfalse := hpre j hidx_j
  cases hcj : ch j with
  | none => rfl
  | some _ => simp [hcj] at hfalse

lemma findSlotAll_eq_none_iff {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (popMax : Bool) :
    findSlotAll ch popMax = none ↔ ∀ i : Fin 32, ch i = none := by
  rw [findSlotAll_eq]
  rw [List.find?_eq_none]
  constructor
  · intro hall i
    have hmem : i ∈ (if popMax then (List.finRange 32).reverse else List.finRange 32) := by
      cases popMax <;> simp [List.mem_finRange]
    have hf := hall i hmem
    cases hc : ch i with
    | none => rfl
    | some _ => simp [hc] at hf
  · intro hall i _
    simp [hall i]

lemma findSlotInHalf_spec {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side findMax : Bool)
    {d : Fin 16} (hf : findSlotInHalf ch side findMax = some d) :
    (ch (halfSlot side d)).isSome = true ∧
    ∀ d' : Fin 16, (if findMax then d.val < d'.val else d'.val < d.val) →
      ch (halfSlot side d') = none := by
  rw [findSlotInHalf_eq] at hf
  have h1 := List.find?_some hf
  refine ⟨h1, fun d' hlt => ?_⟩
  rcases List.find?_eq_some_iff_append.mp hf with ⟨_, pre, suf, heq, hpre⟩
  have hd'_pre : d' ∈ pre := by
    have hmem : d' ∈ pre ++ d :: suf := by
      rw [← heq]; cases findMax <;> simp [List.mem_finRange]
    have hne : d' ≠ d := fun h => by cases findMax <;> simp [h] at hlt
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h1
    · exfalso
      have h2' : d' ∈ suf := (List.mem_cons.mp h2).resolve_left hne
      have hpw : (pre ++ d :: suf).Pairwise
          (fun a b : Fin 16 => if findMax then b.val < a.val else a.val < b.val) := by
        rw [← heq]
        cases findMax
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
        · simp only [↓reduceIte, List.pairwise_reverse]
          rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
      have hrel := ((List.pairwise_append.mp hpw).2.1 |> List.pairwise_cons.mp).1 d' h2'
      cases findMax <;> simp at hrel hlt <;> omega
  have hfalse := hpre d' hd'_pre
  cases hc : ch (halfSlot side d') with
  | none => rfl
  | some _ => simp [hc] at hfalse

lemma findSlotInHalf_eq_none_iff {h : ℕ} (ch : Fin 32 → Option (PPNode h)) (side findMax : Bool) :
    findSlotInHalf ch side findMax = none ↔ ∀ d : Fin 16, ch (halfSlot side d) = none := by
  rw [findSlotInHalf_eq]
  rw [List.find?_eq_none]
  constructor
  · intro hall d
    have hmem : d ∈ (if findMax then (List.finRange 16).reverse else List.finRange 16) := by
      cases findMax <;> simp [List.mem_finRange]
    have hf := hall d hmem
    cases hc : ch (halfSlot side d) with
    | none => rfl
    | some _ => simp [hc] at hf
  · intro hall d _
    simp [hall d]

/-- Basic structural invariants (non-empty leaves, exact `cnt = toList.length`). -/
@[expose] def CntOk : {h : ℕ} → PPNode h → Prop
  | 0, leaf es => es ≠ []
  | _ + 1, branch cnt _ _ ch =>
    cnt = allCnt ch ∧ 0 < cnt ∧ ∀ i t, ch i = some t → CntOk t

lemma cntOk_leaf_iff (es : List ℕ) : CntOk (leaf es) ↔ es ≠ [] := Iff.rfl

lemma cntOk_branch_iff {h : ℕ} (cnt : ℕ) (side : Bool) (job : Option PPJob)
    (ch : Fin 32 → Option (PPNode h)) :
    CntOk (branch cnt side job ch) ↔
      cnt = allCnt ch ∧ 0 < cnt ∧ ∀ i t, ch i = some t → CntOk t := Iff.rfl

lemma cntOf_eq_toList_length : ∀ {h : ℕ} {t : PPNode h}, CntOk t → t.cntOf = t.toList.length
  | 0, leaf _, _ => rfl
  | h + 1, branch cnt _ _ ch, ⟨hcnt, _, hch⟩ => by
    simp only [cntOf, toList, List.length_flatMap, hcnt, allCnt_eq_sum]
    congr 1; refine List.map_congr_left fun i _ => ?_
    cases hc : ch i with
    | none => rfl
    | some child => exact cntOf_eq_toList_length (hch i child hc)

lemma toList_ne_nil_of_cntOk {h : ℕ} {t : PPNode h} (hOk : CntOk t) : t.toList ≠ [] := by
  cases h with
  | zero => exact hOk
  | succ h' =>
    rcases t with ⟨cnt, side, job, ch⟩
    have hpos := hOk.2.1
    have hlen := cntOf_eq_toList_length hOk
    intro heq; rw [heq] at hlen; simp [cntOf_branch] at hlen; omega

lemma cntOf_pos_of_cntOk {h : ℕ} {t : PPNode h} (hOk : CntOk t) : 0 < t.cntOf := by
  rw [cntOf_eq_toList_length hOk]
  exact List.length_pos_of_ne_nil (toList_ne_nil_of_cntOk hOk)

/-- Helper: splitting `flatMap` over `List.finRange n` around an element `i : Fin n`. -/
lemma flatMap_finRange_split {n : ℕ} {α : Type*} (f : Fin n → List α) (i : Fin n) :
    (List.finRange n).flatMap f =
      ((List.finRange n).take i.val).flatMap f ++ f i ++
      ((List.finRange n).drop (i.val + 1)).flatMap f := by
  have h1 : List.finRange n =
      (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
    have hlt : i.val < (List.finRange n).length := by simp [i.isLt]
    have hget : (List.finRange n)[i.val]'hlt = i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
    rw [List.drop_eq_getElem_cons hlt, hget, ← List.singleton_append, List.append_assoc]
  conv_lhs => rw [h1]
  simp [List.flatMap_append]

lemma flatMap_finRange_update {n : ℕ} {α : Type*} (f : Fin n → List α) (i : Fin n) (v : List α) :
    (List.finRange n).flatMap (Function.update f i v) =
      ((List.finRange n).take i.val).flatMap f ++ v ++
      ((List.finRange n).drop (i.val + 1)).flatMap f := by
  rw [flatMap_finRange_split (Function.update f i v) i, Function.update_self]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ rfl) ?_
  · refine List.flatMap_congr fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_take, List.length_finRange] at hk
    have hne : ((List.finRange n).take i.val)[k] ≠ i := by
      simp only [List.getElem_take, List.getElem_finRange]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
  · refine List.flatMap_congr fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_drop, List.length_finRange] at hk
    have hne : ((List.finRange n).drop (i.val + 1))[k] ≠ i := by
      simp only [List.getElem_drop, List.getElem_finRange]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]

/-- **Exact `popExtreme` specification**: popping the rightmost (`popMax = true`) or leftmost
(`popMax = false`) element removes that exact element from `toList`, preserves `CntOk`, and
preserves `PosSync`! -/
theorem popExtreme_spec : ∀ {h : ℕ} (t : PPNode h) (baseTag : ℕ) (popMax : Bool)
    (pos : Array (ℕ × ℕ)),
    CntOk t →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    t.toList.Nodup →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length),
      pos[es[idx]]? = some (baseTag + tag, idx)) →
    ∃ e opt' pos' st,
      popExtreme t baseTag popMax pos = some (e, opt', pos', st) ∧
      (if popMax then t.toList = optToList opt' ++ [e] else t.toList = e :: optToList opt') ∧
      (∀ t', opt' = some t' → CntOk t') ∧
      (∀ t', opt' = some t' → t'.cntOf + 1 = t.cntOf) ∧
      (opt' = none → t.cntOf = 1) ∧
      pos'.size = pos.size ∧
      (∀ x, x ∉ t.toList → pos'[x]? = pos[x]?) ∧
      (∀ t', opt' = some t' → ∀ tag es, (tag, es) ∈ t'.leafEntries →
        ∀ idx (hidx : idx < es.length), pos'[es[idx]]? = some (baseTag + tag, idx))
  | 0, leaf es, baseTag, popMax, pos, hOk, hsz, hnd, hsync => by
    cases popMax
    · -- `popMax = false`: pop head!
      cases es with
      | nil => exact absurd rfl hOk
      | cons e rest =>
        simp only [popExtreme, Bool.false_eq_true, ↓reduceIte, toList]
        cases rest with
        | nil =>
          refine ⟨e, none, pos, 2, by simp, by simp [optToList],
            (fun _ h => by cases h), (fun _ h => by cases h), fun _ => rfl,
            rfl, fun _ _ => rfl, (fun _ h => by cases h)⟩
        | cons a rest' =>
          set rest := a :: rest'
          refine ⟨e, some (leaf rest), setBucketPos pos baseTag rest, 2 * (e :: rest).length + 2,
            by simp [rest], by simp [optToList_eq, toList_leaf],
            fun _ h => by injection h with h'; subst h'; simp [CntOk, rest],
            fun _ h => by injection h with h'; subst h'; simp [cntOf_leaf],
            (fun h => by cases h),
            setBucketPos_size pos baseTag rest,
            fun x hx => setBucketPos_get_of_notMem pos baseTag rest
              (fun hm => hx (List.mem_cons_of_mem _ hm)),
            fun t' ht' tag es' hmem idx hidx => ?_⟩
          injection ht' with ht'; subst ht'
          simp only [leafEntries_leaf, List.mem_singleton,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          rw [Nat.add_zero]
          have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
          have hsz_r : rest[idx] < pos.size := by
            have := hsz 0 (e :: rest) (by simp [leafEntries_leaf]) (idx +
              1) (by simp; omega)
            simpa using this
          exact setBucketPos_get_of_mem pos baseTag rest hnd_r hidx hsz_r
    · -- `popMax = true`: pop last!
      cases hrev : es.reverse with
      | nil =>
        have : es = [] := List.reverse_eq_nil_iff.mp hrev
        exact absurd this hOk
      | cons e revRest =>
        have hes : es = revRest.reverse ++ [e] := by
          have := congrArg List.reverse hrev
          simpa using this
        simp only [popExtreme_leaf, ↓reduceIte, hrev, toList_leaf]
        cases hrr : revRest.reverse with
        | nil =>
          refine ⟨e, none, pos, 2, by simp, by simp [optToList_eq, hes, hrr],
            (fun _ h => by cases h), (fun _ h => by cases h),
            fun _ => by simp [cntOf_leaf, hes, hrr],
            rfl, fun _ _ => rfl, (fun _ h => by cases h)⟩
        | cons a rest' =>
          set pre := a :: rest'
          refine ⟨e, some (leaf pre), setBucketPos pos baseTag pre, 2 * es.length + 2,
            by simp [pre], by simp [optToList_eq, toList_leaf, hes, hrr, pre],
            fun _ h => by injection h with h'; subst h'; simp [CntOk, pre],
            fun _ h => by injection h with h'; subst h'; simp [cntOf_leaf, hes, hrr,
              pre],
            (fun h => by cases h),
            setBucketPos_size pos baseTag pre,
            fun x hx => setBucketPos_get_of_notMem pos baseTag pre
              (fun hm => hx (by rw [hes, hrr]; exact List.mem_append_left _ hm)),
            fun t' ht' tag es' hmem idx hidx => ?_⟩
          injection ht' with ht'; subst ht'
          simp only [leafEntries_leaf, List.mem_singleton,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          rw [Nat.add_zero]
          have hnd_p : pre.Nodup := by
            rw [hes, hrr] at hnd; exact (List.nodup_append.mp hnd).1
          have hsz_p : pre[idx] < pos.size := by
            have h1 := hsz 0 es (by simp [leafEntries_leaf]) idx
              (by rw [hes, hrr]; simp; omega)
            have hget : es[idx]'(by rw [hes, hrr]; simp; omega) = pre[idx] := by
              simp only [hes, hrr, pre]; rw [List.getElem_append_left hidx]
            exact hget ▸ h1
          exact setBucketPos_get_of_mem pos baseTag pre hnd_p hidx hsz_p
  | h + 1, branch cnt side job ch, baseTag, popMax, pos, hOk, hsz, hnd, hsync => by
    rcases hOk with ⟨hcnt_eq, hcnt_pos, hch_ok⟩
    -- Since `cnt > 0`, `findSlotAll ch popMax` must return `some i`!
    have hex : ∃ i, findSlotAll ch popMax = some i := by
      cases hf : findSlotAll ch popMax with
      | some i => exact ⟨i, rfl⟩
      | none =>
        have hall := (findSlotAll_eq_none_iff ch popMax).mp hf
        have h0 : allCnt ch = 0 := by
          rw [allCnt_eq_sum]; simp [hall, optCnt_eq]
        omega
    rcases hex with ⟨i, hf⟩
    obtain ⟨his, hall_none⟩ := findSlotAll_spec ch popMax hf
    cases hci : ch i with
    | none => simp [hci] at his
    | some child =>
      have hchild_ok := hch_ok i child hci
      have hchild_base_sync : ∀ tag es, (tag, es) ∈ child.leafEntries →
          ∀ idx (hidx : idx < es.length),
            pos[es[idx]]? = some (baseTag + i.val * 32 ^ h + tag, idx) := by
        intro tag es hmem idx hidx
        have hmem_top : (i.val * 32 ^ h + tag, es) ∈ (branch cnt side job ch).leafEntries := by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simpa [hci] using hmem⟩
        simpa [Nat.add_assoc] using hsync _ _ hmem_top idx hidx
      have hchild_sz : ∀ tag es, (tag, es) ∈ child.leafEntries →
          ∀ idx (hidx : idx < es.length), es[idx] < pos.size := by
        intro tag es hmem idx hidx
        have hmem_top : (i.val * 32 ^ h + tag, es) ∈ (branch cnt side job ch).leafEntries := by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, by simpa [hci] using hmem⟩
        exact hsz _ _ hmem_top idx hidx
      have hsplit_top := flatMap_finRange_split (fun j => optToList (ch j)) i
      have hchild_nd : child.toList.Nodup := by
        have hnd' : ((List.finRange 32).flatMap fun j => optToList (ch j)).Nodup := hnd
        rw [hsplit_top, List.nodup_append, List.nodup_append] at hnd'
        simpa [optToList_eq, hci] using hnd'.1.2.1
      obtain ⟨e, child', pos', st, hpop_eq, hlist_eq, hok', hcnt', hnone', hpos_sz, hpos_out,
        hpos_in⟩ :=
        popExtreme_spec child (baseTag + i.val * 32 ^ h) popMax pos hchild_ok hchild_sz hchild_nd
          hchild_base_sync
      set ch' := Function.update ch i child'
      have hall_upd : allCnt ch' + 1 = cnt := by
        have h1 := allCnt_update ch i child'
        cases child' with
        | none =>
          have hce := hnone' rfl
          simp only [optCnt_eq, hci] at h1
          change allCnt ch' + child.cntOf = allCnt ch + 0 at h1
          omega
        | some t' =>
          have hce := hcnt' t' rfl
          simp only [optCnt_eq, hci] at h1
          change allCnt ch' + child.cntOf = allCnt ch + t'.cntOf at h1
          omega
      have hch'_ok : ∀ j t, ch' j = some t → CntOk t := by
        intro j t hjt
        by_cases hji : j = i
        · subst hji; simp only [ch', Function.update_self] at hjt; exact hok' t hjt
        · simp only [ch', Function.update_of_ne hji] at hjt; exact hch_ok j t hjt
      -- Show `toList` drops/tails `e` cleanly because all slots beyond `i` are `none`!
      have hother_empty :
          if popMax then ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) =
            []
          else ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) = [] := by
        cases popMax
        · simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
          intro j hj
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
          simp only [List.length_take, List.length_finRange] at hk
          have hjlt : ((List.finRange 32).take i.val)[k].val < i.val := by
            simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
          have hcn := hall_none ((List.finRange 32).take i.val)[k] (by simpa using hjlt)
          rw [hcn]; rfl
        · simp only [↓reduceIte, List.flatMap_eq_nil_iff]
          intro j hj
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
          simp only [List.length_drop, List.length_finRange] at hk
          have hjgt : i.val < ((List.finRange 32).drop (i.val + 1))[k].val := by
            simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega
          have hcn := hall_none ((List.finRange 32).drop (i.val + 1))[k] (by simpa using hjgt)
          rw [hcn]; rfl
      have hupd_flat : (List.finRange 32).flatMap (fun j => optToList (ch' j)) =
          ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ optToList child' ++
          ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
        have heq_fn : (fun j => optToList (ch' j)) =
            Function.update (fun j => optToList (ch j)) i (optToList child') := by
          ext j; by_cases hji : j = i
          · subst hji; simp [ch']
          · simp [ch', hji]
        rw [heq_fn, flatMap_finRange_update]
      have hpos_out_top : ∀ x, x ∉ (branch cnt side job ch).toList → pos'[x]? = pos[x]? := by
        intro x hx
        apply hpos_out
        intro hxc; apply hx
        have : x ∈ ((List.finRange 32).flatMap fun j => optToList (ch j)) :=
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simpa [optToList_eq, hci] using hxc⟩
        exact this
      by_cases hcnt1 : cnt - 1 = 0
      · -- Whole branch becomes empty (`none`)!
        have hch'_empty : ∀ j, ch' j = none := by
          intro j
          cases hcj : ch' j with
          | none => rfl
          | some t =>
            have hp := cntOf_pos_of_cntOk (hch'_ok j t hcj)
            have hle := optCnt_le_allCnt ch' j
            simp [optCnt_eq, hcj] at hle; omega
        have hflat_nil : (List.finRange 32).flatMap (fun j => optToList (ch' j)) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro j _; simp [hch'_empty j, optToList_eq]
        refine ⟨e, none, pos', st + 34, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h),
          fun _ => by simp [cntOf_branch]; omega, hpos_sz, hpos_out_top,
            (fun _ h => by cases h)⟩
        · simp only [popExtreme_branch, hf, hci, hpop_eq, hcnt1, beq_self_eq_true,
          ↓reduceIte]
        · rw [hupd_flat] at hflat_nil
          simp only [List.append_eq_nil_iff] at hflat_nil
          rcases hflat_nil with ⟨⟨hf1, hf2⟩, hf3⟩
          have htop : (branch cnt side job ch).toList =
              ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ child.toList ++
              ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
            simpa [toList_leaf, toList_branch, optToList_eq, hci] using hsplit_top
          cases popMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlist_eq ⊢ <;>
            (rw [htop, hlist_eq, hf1, hf2, hf3]; simp [optToList_eq])
      · -- Branch stays non-empty (`some (branch (cnt - 1) side' job' ch')`)!
        set sj := match job with
          | none => (side, none)
          | some _ => if (findSlotInHalf ch' side true).isNone then (!side, none) else (side, job)
        refine ⟨e, some (branch (cnt - 1) sj.1 sj.2 ch'), pos', st + 50, ?_, ?_, ?_, ?_,
          (fun h => by cases h), hpos_sz, hpos_out_top, ?_⟩
        · simp only [popExtreme_branch, hf, hci, hpop_eq, beq_iff_eq, hcnt1,
          ↓reduceIte]
          cases job <;> rfl
        · have htop : (branch cnt side job ch).toList =
              ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ child.toList ++
              ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
            simpa [toList_leaf, toList_branch, optToList_eq, hci] using hsplit_top
          have htop' : optToList (some (branch (cnt - 1) sj.1 sj.2 ch')) =
              ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++
              optToList child' ++
              ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
            simpa [optToList_eq, toList_leaf, toList_branch] using hupd_flat
          cases popMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlist_eq hother_empty ⊢
          · rw [htop, htop', hother_empty, hlist_eq]; simp
          · rw [htop, htop', hother_empty, hlist_eq]; simp [List.append_assoc]
        · intro t' ht'; injection ht' with ht'; subst ht'
          exact ⟨by omega, by omega, hch'_ok⟩
        · intro t' ht'; injection ht' with ht'; subst ht'
          simp [cntOf_branch]; omega
        · intro t' ht' tag es hmem idx hidx
          injection ht' with ht'; subst ht'
          simp only [leafEntries_branch, List.mem_flatMap] at hmem
          rcases hmem with ⟨j, _, hj⟩
          cases hcj : ch' j with
          | none => simp [hcj] at hj
          | some tj =>
            simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
            rcases hj with ⟨⟨tag', es'⟩, hmtj, rfl, rfl⟩
            by_cases hji : j = i
            · subst hji
              simp only [ch', Function.update_self] at hcj
              simpa [Nat.add_assoc] using hpos_in tj hcj tag' es' hmtj idx hidx
            · simp only [ch', Function.update_of_ne hji] at hcj
              have hnot_child : es'[idx] ∉ child.toList := by
                intro hmem_c
                have hmem_j : es'[idx] ∈ tj.toList := by
                  rw [← leafEntries_flatMap_snd tj, List.mem_flatMap]
                  exact ⟨(tag', es'), hmtj, List.getElem_mem hidx⟩
                -- `j ≠ i` and `t.toList.Nodup` contradict `es'[idx]` in both `ch i` and `ch j`!
                exact flatMap_nodup_disjoint (fun k => optToList (ch k))
                  (List.finRange 32) (List.nodup_finRange 32) hnd j i
                  (List.mem_finRange j) (List.mem_finRange i) hji (es'[idx])
                  (by simpa [optToList_eq, hcj] using hmem_j)
                  (by simpa [optToList_eq, hci] using hmem_c)
              rw [hpos_out _ hnot_child]
              have hmem_top : (j.val * 32 ^ h +
                tag', es') ∈ (branch cnt side job ch).leafEntries := by
                simp only [leafEntries_branch, List.mem_flatMap]
                exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmtj⟩
              exact hsync _ _ hmem_top idx hidx

/-- **Exact `pushCanon` specification**: pushing `e` at a canonical tag `subTag < 32^h` that lies
at or before all existing leaves (when `toFront = true`) or at or after all existing leaves (when
`toFront = false`) prepends/appends `e` to `toList`, preserves `CntOk`, and preserves `PosSync`! -/
theorem pushCanon_spec : ∀ {h : ℕ} (optT : Option (PPNode h)) (baseTag subTag e : ℕ)
    (toFront : Bool) (pos : Array (ℕ × ℕ)),
    subTag < 32 ^ h →
    e < pos.size →
    e ∉ optToList optT →
    (∀ t, optT = some t → CntOk t) →
    (∀ t, optT = some t → t.toList.Nodup) →
    (∀ t, optT = some t → ∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ t, optT = some t → ∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tag, idx)) →
    (∀ t, optT = some t → ∀ tag es, (tag, es) ∈ t.leafEntries →
      if toFront then subTag ≤ tag else tag ≤ subTag) →
    let r := pushCanon optT baseTag subTag e toFront pos
    r.1.toList = (if toFront then e :: optToList optT else optToList optT ++ [e]) ∧
    CntOk r.1 ∧
    r.1.cntOf = optCnt optT + 1 ∧
    r.2.1.size = pos.size ∧
    (∀ x, x ∉ r.1.toList → r.2.1[x]? = pos[x]?) ∧
    (∀ tag es, (tag, es) ∈ r.1.leafEntries →
      (if toFront then subTag ≤ tag else tag ≤ subTag) ∧
      ∀ idx (hidx : idx < es.length), r.2.1[es[idx]]? = some (baseTag + tag, idx))
  | 0, none, baseTag, subTag, e, toFront, pos, hsub, he_sz, _, _, _, _, _, _ => by
    have hsub0 : subTag = 0 := by simp at hsub; omega
    subst hsub0
    rw [pushCanon_leaf]; dsimp only
    have hbody : (if toFront = true then e :: [] else [] ++ [e]) = [e] := by
      cases toFront <;> rfl
    rw [hbody]
    refine ⟨?_, ?_, ?_, setBucketPos_size pos baseTag [e], ?_, ?_⟩
    · cases toFront <;> rfl
    · simp [CntOk]
    · simp [cntOf_leaf, optCnt_eq]
    · intro x hx
      exact setBucketPos_get_of_notMem pos baseTag [e] (by simpa [toList_leaf,
        toList_branch] using hx)
    · intro tag es_out hmem
      simp only [leafEntries_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨by cases toFront <;> simp, fun idx hidx => ?_⟩
      rw [Nat.add_zero]
      have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      exact setBucketPos_get_of_mem pos baseTag [e] (List.nodup_singleton e) hidx he_sz
  | 0, some (leaf es), baseTag, subTag, e, toFront, pos, hsub, he_sz, he_not, _, hnd, hsz, _,
    _ => by
    have hsub0 : subTag = 0 := by simp at hsub; omega
    subst hsub0
    have hnd_es : es.Nodup := hnd (leaf es) rfl
    have hsz_es : ∀ idx (hidx : idx < es.length), es[idx] < pos.size :=
      hsz (leaf es) rfl 0 es (by simp [leafEntries_leaf])
    have hnd_es' : (if toFront then e :: es else es ++ [e]).Nodup := by
      cases toFront
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_append]
        refine ⟨hnd_es, List.nodup_singleton e, fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        exact he_not ha
      · simp only [↓reduceIte, List.nodup_cons]
        exact ⟨fun h => he_not h, hnd_es⟩
    have hsz_es' : ∀ idx (hidx : idx < (if toFront then e :: es else es ++ [e]).length),
        (if toFront then e :: es else es ++ [e])[idx] < pos.size := by
      cases toFront
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro idx hidx
        have hmem : (es ++ [e])[idx] ∈ es ++ [e] := List.getElem_mem hidx
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h1; rw [← hj_eq]; exact hsz_es j hj
        · rw [h2]; exact he_sz
      · simp only [↓reduceIte]
        intro idx hidx
        have hmem : (e :: es)[idx] ∈ e :: es := List.getElem_mem hidx
        simp only [List.mem_cons] at hmem
        rcases hmem with h2 | h1
        · rw [h2]; exact he_sz
        · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h1; rw [← hj_eq]; exact hsz_es j hj
    rw [pushCanon_leaf]; dsimp only
    refine ⟨?_, ?_, ?_, setBucketPos_size pos baseTag _, ?_, ?_⟩
    · cases toFront <;> rfl
    · cases toFront <;> simp [CntOk]
    · cases toFront <;> simp [cntOf_leaf, optCnt_eq]
    · intro x hx
      exact setBucketPos_get_of_notMem pos baseTag _ (by simpa [toList_leaf,
        toList_branch] using hx)
    · intro tag es_out hmem
      simp only [leafEntries_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      refine ⟨by cases toFront <;> simp, fun idx hidx => ?_⟩
      rw [Nat.add_zero]
      exact setBucketPos_get_of_mem pos baseTag _ hnd_es' hidx (hsz_es' idx hidx)
  | h + 1, none, baseTag, subTag, e, toFront, pos, hsub, he_sz, _, _, _, _, _, _ => by
    have hdiv_lt : subTag / 32 ^ h < 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hsub
    set i : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.val = subTag / 32 ^ h := Nat.mod_eq_of_lt hdiv_lt
    set remTag := subTag % 32 ^ h
    have hrem_lt : remTag < 32 ^ h := Nat.mod_lt _ (by positivity)
    have hdecomp : i.val * 32 ^ h + remTag = subTag := by
      rw [hi_val, mul_comm]; exact Nat.div_add_mod subTag (32 ^ h)
    have ih := pushCanon_spec (h := h) none (baseTag + i.val * 32 ^ h) remTag e toFront pos
      hrem_lt he_sz (by simp [optToList_eq]) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    rcases hr0 : pushCanon (h := h) none (baseTag + i.val * 32 ^ h) remTag e toFront pos with
      ⟨c0, pos0, st0⟩
    rw [hr0] at ih
    dsimp only at ih
    rcases ih with ⟨ih_list, ih_ok, ih_cnt, ih_sz, ih_out, ih_in⟩
    set ch' := Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) i (some c0)
    have hflat : (branch 1 false none ch').toList = c0.toList := by
      have heq_fn : (fun j : Fin 32 => match ch' j with | none => [] | some t => t.toList) =
          Function.update (fun _ : Fin 32 => []) i c0.toList := by
        ext j; by_cases hji : j = i
        · subst hji; simp [ch']
        · simp [ch', hji]
      change (List.finRange 32).flatMap
        (fun j : Fin 32 => match ch' j with | none => [] | some t => t.toList) = _
      rw [heq_fn, flatMap_finRange_update]
      have hnil : ∀ l : List (Fin 32), l.flatMap (fun _ => ([] : List ℕ)) = [] := fun l =>
        List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      rw [hnil, hnil]; simp
    have hall1 : allCnt ch' = 1 := by
      have h1 := allCnt_update (fun _ : Fin 32 => (none : Option (PPNode h))) i (some c0)
      have h0 : allCnt (fun _ : Fin 32 => (none : Option (PPNode h))) = 0 := by
        rw [allCnt_eq_sum]; simp [optCnt_eq]
      simp only [h0, optCnt_eq, ih_cnt] at h1
      change allCnt ch' + 0 = 0 + (0 + 1) at h1
      omega
    rw [pushCanon_branch]; dsimp only
    rw [hr0]; dsimp only
    refine ⟨?_, ?_, by simp [cntOf_branch, optCnt_eq], ih_sz, ?_, ?_⟩
    · rw [hflat, ih_list]; cases toFront <;> simp [optToList_eq]
    · refine ⟨hall1.symm, by omega, fun j t hjt => ?_⟩
      change Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) i (some c0) j = some t
        at hjt
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hjt
        exact hjt ▸ ih_ok
      · simp [hji] at hjt
    · intro x hx; exact ih_out x (hflat ▸ hx)
    · intro tag es hmem
      simp only [leafEntries_branch, List.mem_flatMap] at hmem
      rcases hmem with ⟨j, _, hj⟩
      change (tag, es) ∈ match
          Function.update (fun _ : Fin 32 => (none : Option (PPNode h))) i (some c0) j with
        | none => []
        | some t => t.leafEntries.map fun (p : ℕ × List ℕ) => (j.val * 32 ^ h + p.1, p.2) at hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, List.mem_map, Prod.mk.injEq] at hj
        rcases hj with ⟨⟨tag', es'⟩, hmt, rfl, rfl⟩
        obtain ⟨hfr', hget'⟩ := ih_in tag' es' hmt
        refine ⟨?_, fun idx hidx => by simpa [Nat.add_assoc] using hget' idx hidx⟩
        cases toFront <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr' ⊢ <;> omega
      · simp [hji] at hj
  | h + 1, some (branch cnt side job ch), baseTag, subTag, e, toFront, pos, hsub, he_sz, he_not,
    hOk, hnd, hsz, hsync, hfr => by
    have hdiv_lt : subTag / 32 ^ h < 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hsub
    set i : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    have hi_val : i.val = subTag / 32 ^ h := Nat.mod_eq_of_lt hdiv_lt
    set remTag := subTag % 32 ^ h
    have hrem_lt : remTag < 32 ^ h := Nat.mod_lt _ (by positivity)
    have hdecomp : i.val * 32 ^ h + remTag = subTag := by
      rw [hi_val, mul_comm]; exact Nat.div_add_mod subTag (32 ^ h)
    rcases hOk _ rfl with ⟨hcnt_eq, hcnt_pos, hch_ok⟩
    have hsplit := flatMap_finRange_split (fun j => optToList (ch j)) i
    -- Because of the frontier hypothesis `hfr`, all slots `< i` (if `toFront`) or `> i` (if
    -- `!toFront`) are `none`!
    have hother_none : ∀ j : Fin 32,
        (if toFront then j.val < i.val else i.val < j.val) → ch j = none := by
      intro j hlt
      cases hcj : ch j with
      | none => rfl
      | some tj =>
        exfalso
        have hne := toList_ne_nil_of_cntOk (hch_ok j tj hcj)
        rw [← leafEntries_flatMap_snd tj] at hne
        have hle_ne : tj.leafEntries ≠ [] := fun h => hne (by simp [h])
        obtain ⟨⟨tag', es'⟩, hmt⟩ := List.exists_mem_of_ne_nil tj.leafEntries hle_ne
        have htag'_lt := leafEntries_tag_lt tj tag' es' hmt
        have hmem_top : (j.val * 32 ^ h +
          tag', es') ∈ (branch cnt side job ch).leafEntries := by
          simp only [leafEntries_branch, List.mem_flatMap]
          exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmt⟩
        have hcmp := hfr _ rfl _ _ hmem_top
        cases toFront <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt hcmp
        · have hmul : (i.val + 1) * 32 ^ h ≤ j.val * 32 ^ h := Nat.mul_le_mul_right _ hlt
          nlinarith
        · have hmul : (j.val + 1) * 32 ^ h ≤ i.val * 32 ^ h := Nat.mul_le_mul_right _ hlt
          nlinarith
    have hchild_not : e ∉ optToList (ch i) := by
      intro hm; apply he_not
      have : e ∈ (List.finRange 32).flatMap fun j => optToList (ch j) :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hm⟩
      exact this
    have hchild_nd : ∀ c, ch i = some c → c.toList.Nodup := by
      intro c hci
      have hnd' : ((List.finRange 32).flatMap fun j => optToList (ch j)).Nodup := hnd _ rfl
      rw [hsplit, List.nodup_append, List.nodup_append] at hnd'
      simpa [optToList_eq, hci] using hnd'.1.2.1
    have hchild_sz : ∀ c, ch i = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
        ∀ idx (hidx : idx < es.length), es[idx] < pos.size := by
      intro c hci tag es hmt idx hidx
      exact hsz _ rfl (i.val * 32 ^ h + tag) es (by
        simp only [leafEntries_branch, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
    have hchild_sync : ∀ c, ch i = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
        ∀ idx (hidx : idx < es.length),
          pos[es[idx]]? = some (baseTag + i.val * 32 ^ h + tag, idx) := by
      intro c hci tag es hmt idx hidx
      simpa [Nat.add_assoc] using hsync _ rfl (i.val * 32 ^ h + tag) es (by
        simp only [leafEntries_branch, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩) idx hidx
    have hchild_fr : ∀ c, ch i = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
        if toFront then remTag ≤ tag else tag ≤ remTag := by
      intro c hci tag es hmt
      have hcmp := hfr _ rfl (i.val * 32 ^ h + tag) es (by
        simp only [leafEntries_branch, List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, by simpa [hci] using hmt⟩)
      cases toFront <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢ <;> omega
    have ih := pushCanon_spec (h := h) (ch i) (baseTag + i.val * 32 ^ h) remTag e toFront pos
      hrem_lt he_sz hchild_not (fun c hci => hch_ok i c hci) hchild_nd hchild_sz
      hchild_sync hchild_fr
    rcases hr0 : pushCanon (h := h) (ch i) (baseTag + i.val * 32 ^ h) remTag e toFront pos with
      ⟨c0, pos0, st0⟩
    rw [hr0] at ih
    dsimp only at ih
    rcases ih with ⟨ih_list, ih_ok, ih_cnt, ih_sz, ih_out, ih_in⟩
    set ch' := Function.update ch i (some c0)
    have hupd_flat : (branch (cnt + 1) side job ch').toList =
        ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++ c0.toList ++
        ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) := by
      have heq_fn : (fun j => optToList (ch' j)) =
          Function.update (fun j => optToList (ch j)) i c0.toList := by
        ext j; by_cases hji : j = i
        · subst hji; simp [ch', optToList_eq]
        · simp [ch', hji]
      change (List.finRange 32).flatMap (fun j => optToList (ch' j)) = _
      rw [heq_fn, flatMap_finRange_update]
    have hside_empty :
        if toFront then ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) = []
        else ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) =
          [] := by
      cases toFront
      · simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
        intro j hj
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
        simp only [List.length_drop, List.length_finRange] at hk
        have hnone := hother_none ((List.finRange 32).drop (i.val + 1))[k]
          (by simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast,
            Bool.false_eq_true, ↓reduceIte]; omega)
        rw [hnone]; rfl
      · simp only [↓reduceIte, List.flatMap_eq_nil_iff]
        intro j hj
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
        simp only [List.length_take, List.length_finRange] at hk
        have hnone := hother_none ((List.finRange 32).take i.val)[k]
          (by simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast,
            ↓reduceIte]; omega)
        rw [hnone]; rfl
    have hall_upd : allCnt ch' = cnt + 1 := by
      have h1 := allCnt_update ch i (some c0)
      simp only [optCnt_eq, ih_cnt] at h1
      change allCnt ch' + optCnt (ch i) = allCnt ch + (optCnt (ch i) + 1) at h1
      omega
    rw [pushCanon_branch]; dsimp only
    rw [hr0]; dsimp only
    refine ⟨?_, ?_, by simp [cntOf_branch, optCnt_eq], ih_sz, ?_, ?_⟩
    · cases toFront <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih_list hside_empty ⊢
      · rw [hupd_flat, hside_empty, ih_list]
        have htop : optToList (some (branch cnt side job ch)) =
            ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++
              optToList (ch i) ++
              ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) :=
                hsplit
        rw [htop, hside_empty]; simp [List.append_assoc]
      · rw [hupd_flat, hside_empty, ih_list]
        have htop : optToList (some (branch cnt side job ch)) =
            ((List.finRange 32).take i.val).flatMap (fun j => optToList (ch j)) ++
              optToList (ch i) ++
              ((List.finRange 32).drop (i.val + 1)).flatMap (fun j => optToList (ch j)) :=
                hsplit
        rw [htop, hside_empty]; simp
    · refine ⟨hall_upd.symm, by omega, fun j t' hjt => ?_⟩
      change Function.update ch i (some c0) j = some t' at hjt
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hjt
        exact hjt ▸ ih_ok
      · simp only [Function.update_of_ne hji] at hjt; exact hch_ok j t' hjt
    · intro x hx
      apply ih_out
      intro hxr; apply hx
      rw [hupd_flat]; exact List.mem_append_left _ (List.mem_append_right _ hxr)
    · intro tag es hmem
      simp only [leafEntries_branch, List.mem_flatMap] at hmem
      rcases hmem with ⟨j, _, hj⟩
      change (tag, es) ∈ match Function.update ch i (some c0) j with
        | none => []
        | some t => t.leafEntries.map fun (p : ℕ × List ℕ) => (j.val * 32 ^ h + p.1, p.2) at hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, List.mem_map, Prod.mk.injEq] at hj
        rcases hj with ⟨⟨tag', es'⟩, hmt, rfl, rfl⟩
        obtain ⟨hfr', hget'⟩ := ih_in tag' es' hmt
        refine ⟨?_, fun idx hidx => by simpa [Nat.add_assoc] using hget' idx hidx⟩
        cases toFront <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfr' ⊢ <;> omega
      · simp only [Function.update_of_ne hji] at hj
        cases hcj : ch j with
        | none => simp [hcj] at hj
        | some tj =>
          simp only [hcj, List.mem_map, Prod.mk.injEq] at hj
          rcases hj with ⟨⟨tag', es'⟩, hmt, rfl, rfl⟩
          have hmem_top : (j.val * 32 ^ h +
            tag', es') ∈ (branch cnt side job ch).leafEntries := by
            simp only [leafEntries_branch, List.mem_flatMap]
            exact ⟨j, List.mem_finRange j, by simpa [hcj] using hmt⟩
          refine ⟨hfr _ rfl _ _ hmem_top, fun idx hidx => ?_⟩
          have hnot_r0 : es'[idx] ∉ c0.toList := by
            rw [ih_list]
            have hmem_j : es'[idx] ∈ tj.toList := by
              rw [← leafEntries_flatMap_snd tj, List.mem_flatMap]
              exact ⟨(tag', es'), hmt, List.getElem_mem hidx⟩
            have hne_e : es'[idx] ≠ e := by
              intro heq; apply he_not
              have : e ∈ (List.finRange 32).flatMap fun k => optToList (ch k) :=
                List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
                  by simpa [optToList_eq, hcj, heq] using hmem_j⟩
              exact this
            have hnot_ci : es'[idx] ∉ optToList (ch i) :=
              flatMap_nodup_disjoint (fun k => optToList (ch k))
                (List.finRange 32) (List.nodup_finRange 32) (hnd _ rfl) j i
                (List.mem_finRange j) (List.mem_finRange i) hji (es'[idx])
                (by simpa [optToList_eq, hcj] using hmem_j)
            cases toFront <;> simp [hne_e, hnot_ci]
          rw [ih_out _ hnot_r0]
          exact hsync _ rfl _ _ hmem_top idx hidx

/-! ### Exact Frontier-Preserving `toList` and `PosSync` Theorem for `moveOne` -/

/-- Frontier condition for a height-`h + 1` branch `branch cnt side (some j) ch`:
the next canonical target slot `cIdx = slotOf h side j.moved` lies at or before every occupied
leaf in `!side` (when `side = false`) or at or after every occupied leaf in `!side`
(when `side = true`). -/
@[expose] def MoveFrontier {h : ℕ} (side : Bool) (j : PPJob)
    (ch : Fin 32 → Option (PPNode h)) : Prop :=
  j.moved < 2 * ppCap (h + 1) ∧
  let dstTag := canonTag h (!side) (slotOf h side j.moved)
  ∀ d : Fin 16, ∀ t, ch (halfSlot (!side) d) = some t →
    ∀ tag es, (tag, es) ∈ t.leafEntries →
      let fullTag := (halfSlot (!side) d).val * 32 ^ h + tag
      if !side then dstTag ≤ fullTag else fullTag ≤ dstTag

/-- **Master `moveOne` Order & `PosSync` Preservation Theorem**:
Under `CntOk`, `PosSync`, and `MoveFrontier`, a single atomic `moveOne` step leaves `toList`
**identically equal** (`t'.toList = t.toList`), preserves `CntOk`, and preserves `PosSync`! -/
theorem moveOne_toList_posSync {h : ℕ} :
    ∀ (t : PPNode (h + 1)) (baseTag : ℕ) (pos : Array (ℕ × ℕ)),
    CntOk t →
    t.toList.Nodup →
    (∀ tag es, (tag, es) ∈ t.leafEntries → ∀ idx (hidx : idx < es.length), es[idx] < pos.size) →
    (∀ tag es, (tag, es) ∈ t.leafEntries →
      ∀ idx (hidx : idx < es.length), pos[es[idx]]? = some (baseTag + tag, idx)) →
    (match t with | branch _ side (some j) ch => MoveFrontier side j ch | _ => True) →
    let r := moveOne t baseTag pos
    r.1.toList = t.toList ∧
    CntOk r.1 ∧
    r.1.cntOf = t.cntOf ∧
    r.2.1.size = pos.size ∧
    (∀ x, x ∉ t.toList → r.2.1[x]? = pos[x]?) ∧
    (∀ tag es, (tag, es) ∈ r.1.leafEntries →
      ∀ idx (hidx : idx < es.length), r.2.1[es[idx]]? = some (baseTag + tag, idx))
  | branch cnt side job ch, baseTag, pos, hOk, hnd, hsz, hsync, hfr => by
    cases job with
    | none =>
      exact ⟨rfl, hOk, rfl, rfl, fun _ _ => rfl, hsync⟩
    | some j =>
      rcases hOk with ⟨hcnt_eq, hcnt_pos, hch_ok⟩
      rcases hfr with ⟨hmoved_lt, hfr_le⟩
      rw [moveOne_eq]; dsimp only
      cases hf : findSlotInHalf ch side (!side) with
      | none =>
        exact ⟨rfl, ⟨hcnt_eq, hcnt_pos, hch_ok⟩, rfl, rfl, fun _ _ => rfl, hsync⟩
      | some d =>
        dsimp only
        obtain ⟨hd_some, hd_ext⟩ := findSlotInHalf_spec ch side (!side) hf
        set srcSlot := halfSlot side d
        cases hcs : ch srcSlot with
        | none => simp [srcSlot, hcs] at hd_some
        | some srcChild =>
          dsimp only
          have hsrc_ok := hch_ok srcSlot srcChild hcs
          have hsplit_top := flatMap_finRange_split (fun k => optToList (ch k)) srcSlot
          have hsrc_nd : srcChild.toList.Nodup := by
            have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup := hnd
            rw [hsplit_top, List.nodup_append, List.nodup_append] at hnd'
            simpa [optToList_eq, hcs] using hnd'.1.2.1
          have hsrc_sz : ∀ tag es, (tag, es) ∈ srcChild.leafEntries →
              ∀ idx (hidx : idx < es.length), es[idx] < pos.size := by
            intro tag es hmt idx hidx
            exact hsz (srcSlot.val * 32 ^ h + tag) es (by
              simp only [leafEntries_branch, List.mem_flatMap]
              exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩) idx hidx
          have hsrc_sync : ∀ tag es, (tag, es) ∈ srcChild.leafEntries →
              ∀ idx (hidx : idx < es.length),
                pos[es[idx]]? = some (baseTag + srcSlot.val * 32 ^ h + tag, idx) := by
            intro tag es hmt idx hidx
            simpa [Nat.add_assoc] using hsync (srcSlot.val * 32 ^ h + tag) es (by
              simp only [leafEntries_branch, List.mem_flatMap]
              exact ⟨srcSlot, List.mem_finRange srcSlot, by simpa [hcs] using hmt⟩) idx hidx
          obtain ⟨e, srcChild', pos1, st1, hpop_eq, hsrc_list, hsrc'_ok, hsrc'_cnt, hsrc'_none,
              hpos1_sz, hpos1_out, hpos1_in⟩ :=
            popExtreme_spec srcChild (baseTag + srcSlot.val * 32 ^ h) (!side) pos hsrc_ok hsrc_sz
              hsrc_nd hsrc_sync
          rw [hpop_eq]
          dsimp only
          set ch1 := Function.update ch srcSlot srcChild'
          set cIdx := slotOf h side j.moved
          have hcIdx_lt : cIdx < 16 ^ (h + 1) := slotOf_lt h side j.moved hmoved_lt
          have hq_lt : cIdx / 16 ^ h < 16 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            simpa [pow_succ, mul_comm] using hcIdx_lt
          set dstDigit : Fin 16 := ⟨(cIdx / 16 ^ h) % 16, Nat.mod_lt _ (by omega)⟩
          have hdstD_val : dstDigit.val = cIdx / 16 ^ h := Nat.mod_eq_of_lt hq_lt
          set dstSlot := halfSlot (!side) dstDigit
          have hne_slots : dstSlot ≠ srcSlot := (halfSlot_ne_neg side d dstDigit).symm
          have hch1_dst : ch1 dstSlot = ch dstSlot := Function.update_of_ne hne_slots _ _
          set dstSubTag := canonTagLeft h (cIdx % 16 ^ h)
          have hdstSub_lt : dstSubTag < 32 ^ h :=
            canonTagLeft_lt h _ (Nat.mod_lt _ (by positivity))
          have hdstTag_eq : canonTag h (!side) cIdx = dstSlot.val * 32 ^ h + dstSubTag := by
            simp only [canonTag_eq, dstSlot, halfSlot_val_eq, hdstD_val, dstSubTag]
          -- `e` came from `srcChild`, so `e < pos1.size` and `e ∉ optToList (ch dstSlot)`!
          have he_mem_src : e ∈ srcChild.toList := by
            cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
              Bool.false_eq_true] at hsrc_list <;> simp [hsrc_list]
          have he_sz : e < pos1.size := by
            rw [hpos1_sz]
            rw [← leafEntries_flatMap_snd srcChild, List.mem_flatMap] at he_mem_src
            rcases he_mem_src with ⟨⟨te, ese⟩, hmte, hee⟩
            obtain ⟨ie, hie, rfl⟩ := List.getElem_of_mem hee
            exact hsrc_sz te ese hmte ie hie
          have hdisj_ch : ∀ a b : Fin 32, a ≠ b → ∀ z, z ∈ optToList (ch a) →
            z ∉ optToList (ch b) := fun a b hab z =>
            flatMap_nodup_disjoint (fun k => optToList (ch k))
              (List.finRange 32) (List.nodup_finRange 32) hnd a b
              (List.mem_finRange a) (List.mem_finRange b) hab z
          have he_not_dst : e ∉ optToList (ch1 dstSlot) := by
            rw [hch1_dst]
            exact hdisj_ch srcSlot dstSlot hne_slots.symm e (by simpa [optToList_eq,
              hcs] using he_mem_src)
          have hdst_ok : ∀ c, ch1 dstSlot = some c → CntOk c := by
            rw [hch1_dst]; exact hch_ok dstSlot
          have hdst_nd : ∀ c, ch1 dstSlot = some c → c.toList.Nodup := by
            rw [hch1_dst]; intro c hcd
            have hsp := flatMap_finRange_split (fun k => optToList (ch k)) dstSlot
            have hnd' : ((List.finRange 32).flatMap fun k => optToList (ch k)).Nodup := hnd
            rw [hsp, List.nodup_append, List.nodup_append] at hnd'
            simpa [optToList_eq, hcd] using hnd'.1.2.1
          have hdst_sz : ∀ c, ch1 dstSlot = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
              ∀ idx (hidx : idx < es.length), es[idx] < pos1.size := by
            rw [hch1_dst, hpos1_sz]; intro c hcd tag es hmt idx hidx
            exact hsz (dstSlot.val * 32 ^ h + tag) es (by
              simp only [leafEntries_branch, List.mem_flatMap]
              exact ⟨dstSlot, List.mem_finRange dstSlot, by simpa [hcd] using hmt⟩) idx hidx
          have hdst_sync : ∀ c, ch1 dstSlot = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
              ∀ idx (hidx : idx < es.length),
                pos1[es[idx]]? = some (baseTag + dstSlot.val * 32 ^ h + tag, idx) := by
            rw [hch1_dst]; intro c hcd tag es hmt idx hidx
            have hmem_c : es[idx] ∈ c.toList := by
              rw [← leafEntries_flatMap_snd c, List.mem_flatMap]
              exact ⟨(tag, es), hmt, List.getElem_mem hidx⟩
            have hnot_src : es[idx] ∉ srcChild.toList := by
              simpa [optToList_eq, hcs] using
                hdisj_ch dstSlot srcSlot hne_slots _ (by simpa [optToList_eq, hcd] using hmem_c)
            rw [hpos1_out _ hnot_src]
            simpa [Nat.add_assoc] using hsync (dstSlot.val * 32 ^ h + tag) es (by
              simp only [leafEntries_branch, List.mem_flatMap]
              exact ⟨dstSlot, List.mem_finRange dstSlot, by simpa [hcd] using hmt⟩) idx hidx
          have hdst_fr : ∀ c, ch1 dstSlot = some c → ∀ tag es, (tag, es) ∈ c.leafEntries →
              if !side then dstSubTag ≤ tag else tag ≤ dstSubTag := by
            rw [hch1_dst]; intro c hcd tag es hmt
            have hcmp := hfr_le dstDigit c hcd tag es hmt
            rw [hdstTag_eq] at hcmp
            dsimp only [dstSlot] at hcmp
            cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
              Bool.false_eq_true] at hcmp ⊢ <;> omega
          have hpush := pushCanon_spec (h := h) (ch1 dstSlot) (baseTag + dstSlot.val * 32 ^ h)
            dstSubTag e (!side) pos1 hdstSub_lt he_sz he_not_dst hdst_ok hdst_nd hdst_sz
            hdst_sync hdst_fr
          rcases hpush_eq : pushCanon (h := h) (ch1 dstSlot) (baseTag + dstSlot.val * 32 ^ h)
            dstSubTag e (!side) pos1 with ⟨cPush, pos2, st2⟩
          rw [hpush_eq] at hpush
          dsimp only at hpush ⊢
          rcases hpush with ⟨hpush_list, hpush_ok, hpush_cnt, hpos2_sz, hpos2_out, hpos2_in⟩
          set ch2 := Function.update ch1 dstSlot (some cPush)
          -- Show `allCnt ch2 = cnt`!
          have hall_ch2 : allCnt ch2 = cnt := by
            have h1 := allCnt_update ch srcSlot srcChild'
            have h2 := allCnt_update ch1 dstSlot (some cPush)
            have hsrc_diff : optCnt srcChild' + 1 = srcChild.cntOf := by
              cases srcChild' with
              | none => simp [optCnt_eq, hsrc'_none rfl]
              | some sc => simp [optCnt_eq, hsrc'_cnt sc rfl]
            simp only [optCnt_eq, hcs, hpush_cnt] at h1 h2
            change allCnt ch1 + srcChild.cntOf = allCnt ch + optCnt srcChild' at h1
            change allCnt ch2 + optCnt (ch1 dstSlot) = allCnt ch1 + (optCnt (ch1 dstSlot) + 1) at h2
            omega
          -- Show `halfToList ch2 false ++ halfToList ch2 true = halfToList ch false ++ halfToList
          -- ch true`!
          have hdst_ext : ∀ d' : Fin 16,
              (if !side then d'.val < dstDigit.val else dstDigit.val < d'.val) →
              ch (halfSlot (!side) d') = none := by
            intro d' hlt
            cases hcd' : ch (halfSlot (!side) d') with
            | none => rfl
            | some td =>
              exfalso
              have hne := toList_ne_nil_of_cntOk (hch_ok _ td hcd')
              rw [← leafEntries_flatMap_snd td] at hne
              have hle_ne : td.leafEntries ≠ [] := fun h => hne (by simp [h])
              obtain ⟨⟨tag', es'⟩, hmt⟩ := List.exists_mem_of_ne_nil td.leafEntries hle_ne
              have htag'_lt := leafEntries_tag_lt td tag' es' hmt
              have hcmp := hfr_le d' td hcd' tag' es' hmt
              rw [hdstTag_eq] at hcmp
              cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                Bool.false_eq_true] at hlt hcmp
              · have hdv : (halfSlot true d').val < dstSlot.val := by
                  simp only [dstSlot, Bool.not_false, halfSlot_val_true]; omega
                have hmul : ((halfSlot true d').val + 1) * 32 ^ h ≤ dstSlot.val * 32 ^ h :=
                  Nat.mul_le_mul_right _ hdv
                nlinarith
              · have hdv : dstSlot.val < (halfSlot false d').val := by
                  simp only [dstSlot, Bool.not_true, halfSlot_val_false]; omega
                have hmul : (dstSlot.val + 1) * 32 ^ h ≤ (halfSlot false d').val * 32 ^ h :=
                  Nat.mul_le_mul_right _ hdv
                nlinarith
          have hhalf_src_eq :
              if side then halfToList ch true = e :: halfToList ch2 true
              else halfToList ch false = halfToList ch2 false ++ [e] := by
            have hch2_src : ∀ d' : Fin 16, ch2 (halfSlot side d') = ch1 (halfSlot side d') := by
              intro d'; exact Function.update_of_ne (halfSlot_ne_neg side d' dstDigit) _ _
            have heq_src : (fun d' : Fin 16 => optToList (ch2 (halfSlot side d'))) =
                Function.update (fun d' : Fin 16 => optToList (ch (halfSlot side d'))) d
                  (optToList srcChild') := by
              ext d'; rw [hch2_src d']
              by_cases hdd : d' = d
              · subst hdd; simp [ch1, srcSlot]
              · have hne : halfSlot side d' ≠ srcSlot :=
                  fun he => hdd (halfSlot_injective side he)
                simp [ch1, hne, hdd]
            have hsp_old := flatMap_finRange_split (fun d' => optToList (ch (halfSlot side d'))) d
            have hsp_new : halfToList ch2 side =
                ((List.finRange 16).take d.val).flatMap
                  (fun d' => optToList (ch (halfSlot side d'))) ++
                optToList srcChild' ++
                ((List.finRange 16).drop (d.val + 1)).flatMap
                  (fun d' => optToList (ch (halfSlot side d'))) := by
              simp only [halfToList_eq, heq_src, flatMap_finRange_update]
            cases side
            · -- `side = false`: `!side = true` (`d` rightmost in `false`, drop empty)
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hsrc_list hd_ext ⊢
              have hdrop : ((List.finRange 16).drop (d.val + 1)).flatMap
                  (fun d' => optToList (ch (halfSlot false d'))) = [] := by
                rw [List.flatMap_eq_nil_iff]; intro d' hd'
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
                simp only [List.length_drop, List.length_finRange] at hk
                have hnone := hd_ext ((List.finRange 16).drop (d.val + 1))[k]
                  (by simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega)
                rw [hnone]; rfl
              have hcs' : ch (halfSlot false d) = some srcChild := hcs
              simp only [halfToList_eq] at hsp_new ⊢
              rw [hsp_old, hsp_new, hdrop, hcs']
              simp [optToList_eq, hsrc_list, List.append_assoc]
            · -- `side = true`: `!side = false` (`d` leftmost in `true`, take empty)
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hsrc_list hd_ext ⊢
              have htake : ((List.finRange 16).take d.val).flatMap
                  (fun d' => optToList (ch (halfSlot true d'))) = [] := by
                rw [List.flatMap_eq_nil_iff]; intro d' hd'
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
                simp only [List.length_take, List.length_finRange] at hk
                have hnone := hd_ext ((List.finRange 16).take d.val)[k]
                  (by simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega)
                rw [hnone]; rfl
              have hcs' : ch (halfSlot true d) = some srcChild := hcs
              simp only [halfToList_eq] at hsp_new ⊢
              rw [hsp_old, hsp_new, htake, hcs']
              simp [optToList_eq, hsrc_list]
          have hhalf_dst_eq :
              if side then halfToList ch2 false = halfToList ch false ++ [e]
              else halfToList ch2 true = e :: halfToList ch true := by
            have heq_dst : (fun d' : Fin 16 => optToList (ch2 (halfSlot (!side) d'))) =
                Function.update (fun d' : Fin 16 => optToList (ch (halfSlot (!side) d'))) dstDigit
                  cPush.toList := by
              ext d'
              by_cases hdd : d' = dstDigit
              · subst hdd; simp [ch2, dstSlot, optToList_eq]
              · have hne1 : halfSlot (!side) d' ≠ dstSlot :=
                  fun he => hdd (halfSlot_injective (!side) he)
                have hne2 : halfSlot (!side) d' ≠ srcSlot := (halfSlot_ne_neg side d d').symm
                simp [ch2, ch1, hne1, hne2, hdd]
            have hsp_old :=
              flatMap_finRange_split (fun d' => optToList (ch (halfSlot (!side) d'))) dstDigit
            have hsp_new : halfToList ch2 (!side) =
                ((List.finRange 16).take dstDigit.val).flatMap
                  (fun d' => optToList (ch (halfSlot (!side) d'))) ++
                cPush.toList ++
                ((List.finRange 16).drop (dstDigit.val + 1)).flatMap
                  (fun d' => optToList (ch (halfSlot (!side) d'))) := by
              simp only [halfToList_eq, heq_dst, flatMap_finRange_update]
            cases side
            · -- `side = false`: `!side = true` (`take dstDigit` empty, `e :: old`)
              simp only [Bool.false_eq_true, ↓reduceIte,
                Bool.not_false] at hpush_list hdst_ext hsp_old hsp_new ⊢
              have htake : ((List.finRange 16).take dstDigit.val).flatMap
                  (fun d' => optToList (ch (halfSlot true d'))) = [] := by
                rw [List.flatMap_eq_nil_iff]; intro d' hd'
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
                simp only [List.length_take, List.length_finRange] at hk
                have hnone := hdst_ext ((List.finRange 16).take dstDigit.val)[k]
                  (by simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega)
                rw [hnone]; rfl
              simp only [halfToList_eq] at hsp_new ⊢
              rw [hsp_new, hsp_old, htake, hpush_list, hch1_dst]
              simp [dstSlot]
            · -- `side = true`: `!side = false` (`drop (dstDigit+1)` empty, `old ++ [e]`)
              simp only [↓reduceIte, Bool.not_true,
                Bool.false_eq_true] at hpush_list hdst_ext hsp_old hsp_new ⊢
              have hdrop : ((List.finRange 16).drop (dstDigit.val + 1)).flatMap
                  (fun d' => optToList (ch (halfSlot false d'))) = [] := by
                rw [List.flatMap_eq_nil_iff]; intro d' hd'
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd'
                simp only [List.length_drop, List.length_finRange] at hk
                have hnone := hdst_ext ((List.finRange 16).drop (dstDigit.val + 1))[k]
                  (by simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega)
                rw [hnone]; rfl
              simp only [halfToList_eq] at hsp_new ⊢
              rw [hsp_new, hsp_old, hdrop, hpush_list, hch1_dst]
              simp [dstSlot, List.append_assoc]
          have htoList_eq : ∀ s' j',
              (branch cnt s' j' ch2).toList = (branch cnt side (some j) ch).toList := by
            intro s' j'
            rw [toList_branch_eq_halves, toList_branch_eq_halves]
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hhalf_src_eq hhalf_dst_eq
            · rw [hhalf_src_eq, hhalf_dst_eq]; simp [List.append_assoc]
            · rw [hhalf_src_eq, hhalf_dst_eq]; simp [List.append_assoc]
          refine ⟨?_, ?_, ?_, hpos2_sz.trans hpos1_sz, ?_, ?_⟩
          · exact htoList_eq _ _
          · split_ifs <;> refine ⟨hall_ch2.symm, hcnt_pos, fun k tk htk => ?_⟩ <;>
              (by_cases hkd : k = dstSlot
               · subst hkd; simp only [ch2, Function.update_self, Option.some.injEq] at htk
                 exact htk ▸ hpush_ok
               · simp only [ch2, Function.update_of_ne hkd] at htk
                 by_cases hks : k = srcSlot
                 · subst hks; simp only [ch1, Function.update_self] at htk; exact hsrc'_ok tk htk
                 · simp only [ch1, Function.update_of_ne hks] at htk; exact hch_ok k tk htk)
          · split_ifs <;> rfl
          · intro x hx
            have hx_not_rPush : x ∉ cPush.toList := by
              intro hm; apply hx
              rw [hpush_list, hch1_dst] at hm
              have hmem_top : x ∈ (List.finRange 32).flatMap fun k => optToList (ch k) := by
                cases side
                · simp only [Bool.not_false, ↓reduceIte, List.mem_cons] at hm
                  rcases hm with rfl | h2
                  · exact List.mem_flatMap.mpr ⟨srcSlot, List.mem_finRange _,
                    by simpa [optToList_eq,
                      hcs] using he_mem_src⟩
                  · exact List.mem_flatMap.mpr ⟨dstSlot, List.mem_finRange _, h2⟩
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append,
                    List.mem_singleton] at hm
                  rcases hm with h2 | rfl
                  · exact List.mem_flatMap.mpr ⟨dstSlot, List.mem_finRange _, h2⟩
                  · exact List.mem_flatMap.mpr ⟨srcSlot, List.mem_finRange _,
                    by simpa [optToList_eq,
                      hcs] using he_mem_src⟩
              exact hmem_top
            have hx_not_src : x ∉ srcChild.toList := by
              intro hm; apply hx
              exact List.mem_flatMap.mpr ⟨srcSlot, List.mem_finRange _, by simpa [optToList_eq,
                hcs] using hm⟩
            rw [hpos2_out x hx_not_rPush, hpos1_out x hx_not_src]
          · intro tag es hmem idx hidx
            have hmem' : (tag, es) ∈ (List.finRange 32).flatMap fun k =>
                match ch2 k with
                | none => []
                | some tk => tk.leafEntries.map fun (t0, e0) => (k.val * 32 ^ h + t0, e0) := by
              split_ifs at hmem <;> exact hmem
            rw [List.mem_flatMap] at hmem'
            rcases hmem' with ⟨k, _, hk⟩
            by_cases hkd : k = dstSlot
            · subst hkd
              simp only [ch2, Function.update_self, List.mem_map, Prod.mk.injEq] at hk
              rcases hk with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
              simpa [Nat.add_assoc] using (hpos2_in t0 e0 hmt0).2 idx hidx
            · simp only [ch2, Function.update_of_ne hkd] at hk
              by_cases hks : k = srcSlot
              · subst hks
                simp only [ch1, Function.update_self] at hk
                cases hsc' : srcChild' with
                | none => simp [hsc'] at hk
                | some sc =>
                  simp only [hsc', List.mem_map, Prod.mk.injEq] at hk
                  rcases hk with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
                  have hnot_rPush : e0[idx] ∉ cPush.toList := by
                    rw [hpush_list, hch1_dst]
                    have hmem_sc : e0[idx] ∈ sc.toList := by
                      rw [← leafEntries_flatMap_snd sc, List.mem_flatMap]
                      exact ⟨(t0, e0), hmt0, List.getElem_mem hidx⟩
                    have hmem_src : e0[idx] ∈ srcChild.toList := by
                      cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                        Bool.false_eq_true] at hsrc_list <;>
                        simp [hsrc_list, optToList_eq, hsc', hmem_sc]
                    have hne_e : e0[idx] ≠ e := by
                      intro heq
                      cases side <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
                        Bool.false_eq_true] at hsrc_list
                      · rw [hsrc_list, List.nodup_append] at hsrc_nd
                        exact hsrc_nd.2.2 _ (by simpa [optToList_eq, hsc'] using hmem_sc) e
                          (List.mem_singleton_self e) heq
                      · rw [hsrc_list, List.nodup_cons] at hsrc_nd
                        exact hsrc_nd.1 (heq ▸ by simpa [optToList_eq, hsc'] using hmem_sc)
                    have hnot_dst := hdisj_ch srcSlot dstSlot hne_slots.symm _
                      (by simpa [optToList_eq, hcs] using hmem_src)
                    cases side <;> simp [hne_e, hnot_dst]
                  rw [hpos2_out _ hnot_rPush]
                  simpa [Nat.add_assoc] using hpos1_in sc hsc' t0 e0 hmt0 idx hidx
              · simp only [ch1, Function.update_of_ne hks] at hk
                cases hck : ch k with
                | none => simp [hck] at hk
                | some tk =>
                  simp only [hck, List.mem_map, Prod.mk.injEq] at hk
                  rcases hk with ⟨⟨t0, e0⟩, hmt0, rfl, rfl⟩
                  have hmem_tk : e0[idx] ∈ tk.toList := by
                    rw [← leafEntries_flatMap_snd tk, List.mem_flatMap]
                    exact ⟨(t0, e0), hmt0, List.getElem_mem hidx⟩
                  have hnot_src : e0[idx] ∉ srcChild.toList := by
                    simpa [optToList_eq, hcs] using
                      hdisj_ch k srcSlot hks _ (by simpa [optToList_eq, hck] using hmem_tk)
                  have hnot_dst : e0[idx] ∉ optToList (ch dstSlot) :=
                    hdisj_ch k dstSlot hkd _ (by simpa [optToList_eq, hck] using hmem_tk)
                  have hne_e : e0[idx] ≠ e := fun heq => hnot_src (heq ▸ he_mem_src)
                  have hnot_rPush : e0[idx] ∉ cPush.toList := by
                    rw [hpush_list, hch1_dst]
                    cases side <;> simp [hne_e, hnot_dst]
                  rw [hpos2_out _ hnot_rPush, hpos1_out _ hnot_src]
                  exact hsync (k.val * 32 ^ h + t0) e0 (by
                    simp only [leafEntries_branch, List.mem_flatMap]
                    exact ⟨k, List.mem_finRange k, by simpa [hck] using hmt0⟩) idx hidx


/-! ### Exact Worst-Case Atomic Step Bounds (`O(H)` per `stepAtDepth`) -/

/-- Upper bound on the leaf bucket sizes inside `t : PPNode h`. -/
@[expose] def LeafCapOk (B : ℕ) : {h : ℕ} → PPNode h → Prop
  | 0, leaf es => es.length ≤ B
  | _ + 1, branch _ _ _ ch => ∀ i t, ch i = some t → LeafCapOk B t

lemma insertAtLeaf_steps_le : ∀ {h : ℕ} (t : PPNode h) (baseTag x newId : ℕ) (pos : Array (ℕ × ℕ)),
    LeafCapOk 32 t →
    (insertAtLeaf t baseTag x newId pos).2.2 ≤ 2 * h + 67
  | 0, leaf es, _, x, newId, _, hcap => by
    simp only [insertAtLeaf_leaf, insertAfterList_length]
    have : es.length ≤ 32 := hcap
    omega
  | h + 1, branch _ _ _ ch, baseTag, x, newId, pos, hcap => by
    simp only [insertAtLeaf_branch]
    set i : Fin 32 := ⟨((baseTag % 32 ^ (h + 1)) / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    cases hci : ch i with
    | none => simp
    | some child =>
      have ih := insertAtLeaf_steps_le child
        (baseTag / 32 ^ (h + 1) * 32 ^ (h + 1) + i.val * 32 ^ h + baseTag % 32 ^ (h + 1) % 32 ^ h)
        x newId pos (hcap i child hci)
      change (insertAtLeaf child _ x newId pos).2.2 + 2 ≤ 2 * (h + 1) + 67
      linarith

lemma popExtreme_steps_le : ∀ {h : ℕ} (t : PPNode h) (baseTag : ℕ) (popMax : Bool)
    (pos : Array (ℕ × ℕ)) {e opt' pos' st},
    LeafCapOk 32 t →
    popExtreme t baseTag popMax pos = some (e, opt', pos', st) →
    st ≤ 50 * h + 66
  | 0, leaf es, _, popMax, _, _, _, _, st, hcap, hpop => by
    have hes : es.length ≤ 32 := hcap
    cases popMax <;> simp only [popExtreme_leaf, ↓reduceIte, Bool.false_eq_true] at hpop
    · cases es with
      | nil => cases hpop
      | cons a rest =>
        simp only at hpop
        split_ifs at hpop
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          have hst := hpop.2.2.2; subst hst; omega
    · cases hrev : es.reverse with
      | nil => simp [hrev] at hpop
      | cons a rest =>
        simp only [hrev] at hpop
        split_ifs at hpop
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          have hst := hpop.2.2.2; subst hst; omega
  | h + 1, branch _ _ _ ch, baseTag, popMax, pos, e, opt', pos', st, hcap, hpop => by
    simp only [popExtreme_branch] at hpop
    cases hf : findSlotAll ch popMax with
    | none => simp [hf] at hpop
    | some i =>
      simp only [hf] at hpop
      cases hci : ch i with
      | none => simp [hci] at hpop
      | some child =>
        simp only [hci] at hpop
        cases hpe : popExtreme child (baseTag + i.val * 32 ^ h) popMax pos with
        | none => simp [hpe] at hpop
        | some r =>
          simp only [hpe] at hpop
          rcases r with ⟨e0, c0, p0, st0⟩
          have ih := popExtreme_steps_le child _ popMax pos (hcap i child hci) hpe
          split_ifs at hpop <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hpop; omega)

lemma pushCanon_steps_le : ∀ {h : ℕ} (optT : Option (PPNode h)) (baseTag subTag e : ℕ)
    (toFront : Bool) (pos : Array (ℕ × ℕ)),
    (∀ t, optT = some t → LeafCapOk 32 t) →
    (pushCanon optT baseTag subTag e toFront pos).2.2 ≤ 4 * h + 68
  | 0, optT, _, _, e, toFront, _, hcap => by
    cases optT with
    | none => simp only [pushCanon_leaf]; cases toFront <;> simp
    | some es =>
      let l : List ℕ := es
      have hes : l.length ≤ 32 := hcap _ rfl
      simp only [pushCanon_leaf]
      cases toFront
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlen : (l ++ [e]).length = l.length + 1 := by simp
        change 2 * (l ++ [e]).length + 2 ≤ 4 * 0 + 68
        omega
      · simp only [↓reduceIte]
        have hlen : (e :: l).length = l.length + 1 := by simp
        change 2 * (e :: l).length + 2 ≤ 4 * 0 + 68
        omega
  | h + 1, optT, baseTag, subTag, e, toFront, pos, hcap => by
    set i : Fin 32 := ⟨(subTag / 32 ^ h) % 32, Nat.mod_lt _ (by omega)⟩
    cases optT with
    | none =>
      simp only [pushCanon_branch]
      have ih := pushCanon_steps_le (h := h) none
        (baseTag + i.val * 32 ^ h) (subTag % 32 ^ h) e toFront pos (fun _ h => by cases h)
      change (pushCanon none _ _ e toFront pos).2.2 + 4 ≤ 4 * (h + 1) + 68
      linarith
    | some t =>
      rcases t with ⟨cnt, side, job, ch⟩
      simp only [pushCanon_branch]
      have ih := pushCanon_steps_le (h := h) (ch i)
        (baseTag + i.val * 32 ^ h) (subTag % 32 ^ h) e toFront pos
        (fun c hc => hcap _ rfl i c hc)
      change (pushCanon (ch i) _ _ e toFront pos).2.2 + 4 ≤ 4 * (h + 1) + 68
      linarith

lemma moveOne_steps_le {h : ℕ} (t : PPNode (h + 1)) (baseTag : ℕ) (pos : Array (ℕ × ℕ))
    (hcap : LeafCapOk 32 t) :
    (moveOne t baseTag pos).2.2 ≤ 54 * h + 174 := by
  rcases t with ⟨cnt, side, job, ch⟩
  cases job with
  | none => simp [moveOne_eq]
  | some j =>
    simp only [moveOne_eq]
    cases hf : findSlotInHalf ch side (!side) with
    | none => simp
    | some d =>
      set srcSlot := halfSlot side d
      cases hcs : ch srcSlot with
      | none => simp [srcSlot, hcs]
      | some srcChild =>
        cases hpe : popExtreme srcChild (baseTag + srcSlot.val * 32 ^ h) (!side) pos with
        | none => simp [srcSlot, hcs, hpe]
        | some r =>
          rcases r with ⟨e, srcChild', pos1, st1⟩
          have hst1 := popExtreme_steps_le srcChild _ (!side) pos (hcap srcSlot srcChild hcs) hpe
          set cIdx := slotOf h side j.moved
          set dstDigit : Fin 16 := ⟨(cIdx / 16 ^ h) % 16, Nat.mod_lt _ (by omega)⟩
          set dstSlot := halfSlot (!side) dstDigit
          have hcap_dst : ∀ c, Function.update ch srcSlot srcChild' dstSlot = some c →
              LeafCapOk 32 c := by
            have hne : dstSlot ≠ srcSlot := (halfSlot_ne_neg side d dstDigit).symm
            rw [Function.update_of_ne hne]
            exact hcap dstSlot
          have hst2 := pushCanon_steps_le (h := h) (Function.update ch srcSlot srcChild' dstSlot)
            (baseTag + dstSlot.val * 32 ^ h) (canonTagLeft h (cIdx % 16 ^ h)) e (!side) pos1
            hcap_dst
          simp only [srcSlot, hcs, hpe]
          change st1 + (pushCanon (Function.update ch srcSlot srcChild' dstSlot)
            (baseTag + dstSlot.val * 32 ^ h) (canonTagLeft h (cIdx % 16 ^ h)) e (!side) pos1).2.2 +
            40 ≤ 54 * h + 174
          linarith

end PPNode

end

end Papers.arxiv_2510_16454
