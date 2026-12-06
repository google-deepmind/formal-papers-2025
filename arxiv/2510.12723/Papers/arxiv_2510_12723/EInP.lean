module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.EInPState
public import Papers.arxiv_2510_12723.HInP
public import Papers.arxiv_2510_12723.PermCycles
public import Papers.arxiv_2510_12723.BarTableaux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Power-Sum Expansion of Signed Elementary Polysymmetric Functions

Formalizes Section 3.5 (`ssec:E-P`, `prop:E-P`, `psymTM_draft7.tex` lines 823–881) of
`arXiv:2510.12723v1` inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms,
building on `EInPState.lean`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries
open scoped Nat

private theorem list_perm_middle_5 {α : Type*} (a b c d e : List α) :
    (a ++ (b ++ (c ++ (d ++ e)))).Perm (a ++ (c ++ ((b ++ d) ++ e))) :=
  List.Perm.append_left _ <|
    by simpa only [List.append_assoc] using List.Perm.append_right _ List.perm_append_comm

/-! ### `epStep` Involution, Monomial Preservation, Length Shift, and Fixed Points -/

private theorem findLastRepeat_some_merge_prev {d : ℕ} (s : EpState d)
    (i : Fin s.items.length) (hfind : findLastRepeat s.items = some i)
    (hcands : splitCands s.items i none = []) (hh : findPrevMatch s.items i = none) : False := by
  have hrep := (isRepeatAt_iff s.items i).mp (finRange_reverse_find?_spec _ i hfind).1
  have hrows : 1 < (s.items[i.1].rows : ℕ) :=
    hrep.resolve_right fun ⟨t, htbar⟩ ↦ (findPrevMatch_none_iff s.items i).mp hh t htbar
  have hafter : 0 < (s.items[i.1].cyc.drop s.items[i.1].bar.lenNat).length := by
    rw [List.length_drop, s.items[i.1].cyc_len]
    have := s.items[i.1].bar.lenNat_pos
    have := Nat.mul_le_mul_right s.items[i.1].bar.lenNat hrows; omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hafter)
  have hzm : z ∈ splitCands s.items i none := by
    rw [splitCands_def, List.mem_filter]; exact ⟨hz, decide_eq_true (WithTop.coe_lt_top z)⟩
  rw [hcands] at hzm; exact List.not_mem_nil hzm

private def epStep {d : ℕ} (s : EpState d) : EpState d :=
  match hfind : findLastRepeat s.items with
  | none => s
  | some i =>
    let hOpt := findPrevMatch s.items i
    match hc : splitCands s.items i hOpt with
    | a :: as =>
      let x := s.items[i.1]; let dB := x.bar.lenNat; let after := x.cyc.drop dB
      let x₀ := as.foldl min a; let idx := dB + after.idxOf x₀
      let j := idx / dB; let c := idx % dB
      let p := ((s.items.take i.1).takeWhile fun y ↦ decide (x₀ < y.cycHead)).length
      have hspec := epSplitItems_isCanon s i hOpt rfl a as hc
      ⟨epSplitItems s.items i j c p hspec.1 hspec.2.1 hspec.2.2.1,
        hspec.2.2.2 hspec.1 hspec.2.1 hspec.2.2.1⟩
    | [] =>
      match hh : findPrevMatch s.items i with
      | none => False.elim (findLastRepeat_some_merge_prev s i hfind (hh ▸ hc) hh)
      | some h =>
        have hbar := findPrevMatch_bar hh
        ⟨epMergeItems s.items i.1 h.1 i.2 h.2 hbar, epMergeItems_isCanon s i h hbar⟩

private theorem epStep_of_none {d : ℕ} {s : EpState d} (h : findLastRepeat s.items = none) :
    epStep s = s := by
  dsimp only [epStep]; split <;> first | rfl | (rename_i h'; rw [h] at h'; cases h')

private theorem epStep_split {d : ℕ} {s : EpState d} {i : Fin s.items.length}
    (hfind : findLastRepeat s.items = some i) {a : Fin d} {as : List (Fin d)}
    (hc : splitCands s.items i (findPrevMatch s.items i) = a :: as) :
    let x := s.items[i.1]; let dB := x.bar.lenNat; let after := x.cyc.drop dB
    let x₀ := as.foldl min a; let idx := dB + after.idxOf x₀
    let j := idx / dB; let c := idx % dB
    let p := ((s.items.take i.1).takeWhile fun y ↦ decide (x₀ < y.cycHead)).length
    ∃ (hj1 : 1 ≤ j) (hjr : j < (x.rows : ℕ)) (hcb : c < dB),
      (epStep s).items = epSplitItems s.items i j c p hj1 hjr hcb := by
  have hspec := epSplitItems_isCanon s i (findPrevMatch s.items i) rfl a as hc
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
  dsimp only [epStep]; split
  · rename_i h'; rw [hfind] at h'; cases h'
  · rename_i i' h'; obtain rfl : i' = i := Option.some.inj (h'.symm.trans hfind)
    split
    · rename_i a' as' hc'; obtain ⟨rfl, rfl⟩ := List.cons.inj (hc'.symm.trans hc); rfl
    · rename_i hc'; rw [hc] at hc'; cases hc'

private theorem epStep_merge {d : ℕ} {s : EpState d} {i : Fin s.items.length}
    (hfind : findLastRepeat s.items = some i) {h : Fin i.1}
    (hh : findPrevMatch s.items i = some h)
    (hc : splitCands s.items i (findPrevMatch s.items i) = []) :
    (epStep s).items = epMergeItems s.items i.1 h.1 i.2 h.2 (findPrevMatch_bar hh) := by
  dsimp only [epStep]; split
  · rename_i h'; rw [hfind] at h'; cases h'
  · rename_i i' h'; obtain rfl : i' = i := Option.some.inj (h'.symm.trans hfind)
    split
    · rename_i hc'; rw [hc] at hc'; cases hc'
    · split
      · rename_i hh'; rw [hh] at hh'; cases hh'
      · rename_i h' hh'; obtain rfl : h' = h := Option.some.inj (hh'.symm.trans hh); rfl

private theorem epSplitItems_length {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (j c p : ℕ) (hj1 : 1 ≤ j) (hjr : j < (items[i.1].rows : ℕ)) (hc : c < items[i.1].bar.lenNat) :
    (epSplitItems items i j c p hj1 hjr hc).length = items.length + 1 := by
  rw [epSplitItems_def]
  have hi_len : (items.take i.1).length = i.1 := List.length_take_of_le i.2.le
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, hi_len]
  omega

private theorem epMergeItems_length {d : ℕ} (items : List (EpItem d)) (i h : ℕ)
    (hi : i < items.length) (hh : h < i) (hbar : items[h].bar = items[i].bar) :
    (epMergeItems items i h hi hh hbar).length = items.length - 1 := by
  rw [epMergeItems_def]
  have hi_len : (items.take i).length = i := List.length_take_of_le hi.le
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop, hi_len]
  omega

private theorem findLastRepeat_shift {d : ℕ} {l l' : List (EpItem d)} {i : Fin l.length}
    {i' : Fin l'.length} (hfind : findLastRepeat l = some i) (hrep : isRepeatAt l' i' = true)
    (hhi : ∀ k' : Fin l'.length, i'.1 < k'.1 → ∃ k₀ : ℕ, ∃ hk₀ : k₀ < l.length,
      i.1 < k₀ ∧ l'[k'.1] = l[k₀]'hk₀ ∧ ∀ x ∈ l'.take k'.1, ∃ y ∈ l.take k₀, x.bar = y.bar) :
    findLastRepeat l' = some i' := by
  rw [findLastRepeat_def]; refine finRange_reverse_find?_eq_some _ i' hrep fun k' hk' ↦ ?_
  obtain ⟨k₀, hk₀, hik₀, hget, hsub⟩ := hhi k' hk'
  exact isRepeatAt_false_of_subset
    ((finRange_reverse_find?_spec _ i hfind).2 ⟨k₀, hk₀⟩ hik₀) hget hsub

private theorem epSplit_roundTrip {d : ℕ} (s : EpState d) (i : Fin s.items.length)
    (hfind : findLastRepeat s.items = some i) {a : Fin d} {as : List (Fin d)}
    (hc : splitCands s.items i (findPrevMatch s.items i) = a :: as) :
    epStep (epStep s) = s := by
  obtain ⟨hj1, hjr, hcb, hs'_items⟩ := epStep_split hfind hc
  set x := s.items[i.1]; set dB := x.bar.lenNat; set after := x.cyc.drop dB
  set x₀ := as.foldl min a; set pos := after.idxOf x₀; set idx := dB + pos
  set j := idx / dB; set c := idx % dB; set pref := s.items.take i.1
  set p := (pref.takeWhile fun y ↦ decide (x₀ < y.cycHead)).length
  have hplen : pref.length = i.1 := List.length_take_of_le i.2.le
  have hp_le : p ≤ i.1 := hplen ▸ (List.takeWhile_sublist _).length_le
  have hpt_len : (pref.take p).length = p := by rw [List.length_take, hplen, min_eq_left hp_le]
  have hs'_len : (epStep s).items.length = s.items.length + 1 :=
    hs'_items ▸ epSplitItems_length s.items i j c p hj1 hjr hcb
  let i' : Fin (epStep s).items.length := ⟨i.1 + 1, by omega⟩
  let itemD := epSplitItemD x j hj1 hjr; let itemD' := epSplitItemD' x j c hjr hcb
  have hpref_ins_len : (pref.take p ++ itemD' :: pref.drop p).length = i.1 + 1 := by
    simp [List.length_append, List.length_cons, hpt_len, List.length_drop, hplen]; omega
  have hitems'_eq : (epStep s).items =
      (pref.take p ++ itemD' :: pref.drop p) ++ itemD :: s.items.drop (i.1 + 1) := hs'_items
  have hget_pref_ins : ∀ t : ℕ, (ht : t < i.1 + 1) →
      (epStep s).items[t]'(ht.trans_le (by omega)) =
        (pref.take p ++ itemD' :: pref.drop p)[t]'(hpref_ins_len ▸ ht) := fun t ht ↦ by
    simp_rw [hitems'_eq, List.getElem_append_left (hpref_ins_len ▸ ht)]
  have hget_p : (epStep s).items[p]'(by omega) = itemD' := by
    rw [hget_pref_ins p (by omega), List.getElem_append_right hpt_len.le]; simp [hpt_len]
  have hget_i' : (epStep s).items[i'.1] = itemD := by
    dsimp only [i']; simp_rw [hitems'_eq, List.getElem_append_right hpref_ins_len.le]
    simp [hpref_ins_len]
  have hget_mid : ∀ t : ℕ, p < t → (ht2 : t < i.1 + 1) →
      (epStep s).items[t]'(ht2.trans_le (by omega)) = s.items[t - 1]'(by omega) :=
    fun t ht1 ht2 ↦ by
      rw [hget_pref_ins t ht2, List.getElem_append_right (hpt_len.le.trans ht1.le),
        list_getElem_cons_of_pos _ _ (by omega)]
      simp only [hpt_len, List.getElem_drop, pref, List.getElem_take]; congr 1; omega
  have hget_hi : ∀ t : ℕ, i.1 + 1 < t → (ht2 : t < (epStep s).items.length) →
      (epStep s).items[t]'ht2 = s.items[t - 1]'(by have := ht2.trans_eq hs'_len; omega) :=
    fun t ht1 ht2 ↦ by
      simp_rw [hitems'_eq, List.getElem_append_right (hpref_ins_len.le.trans ht1.le)]
      rw [list_getElem_cons_of_pos _ _ (by omega)]; simp only [hpref_ins_len, List.getElem_drop]
      congr 1; omega
  have hfind_last : findLastRepeat (epStep s).items = some i' := by
    refine findLastRepeat_shift hfind ((isRepeatAt_iff _ _).mpr
      (Or.inr ⟨⟨p, by dsimp [i']; omega⟩, by rw [hget_p, hget_i']; rfl⟩)) fun k' hik' ↦ ?_
    have hik : i.1 + 1 < k'.1 := hik'
    have hkl : k'.1 < s.items.length + 1 := k'.2.trans_eq hs'_len
    refine ⟨k'.1 - 1, by omega, by omega, hget_hi k'.1 hik k'.2, fun z hz ↦ ?_⟩
    rcases List.mem_take_iff_getElem.mp hz with ⟨t, ht, rfl⟩
    have htk : t < k'.1 := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    rcases lt_trichotomy t p with htp | rfl | hpt
    · exact ⟨s.items[t]'(by omega), List.mem_take_iff_getElem.mpr ⟨t, by omega, rfl⟩, by
        rw [hget_pref_ins t (by omega), List.getElem_append_left (hpt_len.symm ▸ htp),
          List.getElem_take, List.getElem_take]⟩
    · exact ⟨x, List.mem_take_iff_getElem.mpr ⟨i.1, by omega, rfl⟩, by rw [hget_p]; rfl⟩
    · rcases lt_trichotomy t (i.1 + 1) with hti | rfl | hti
      · exact ⟨s.items[t - 1]'(by omega), List.mem_take_iff_getElem.mpr ⟨t - 1, by omega, rfl⟩,
          by rw [hget_mid t hpt hti]⟩
      · exact ⟨x, List.mem_take_iff_getElem.mpr ⟨i.1, by omega, rfl⟩, by
          change (epStep s).items[i'.1].bar = x.bar; rw [hget_i']; rfl⟩
      · exact ⟨s.items[t - 1]'(by omega), List.mem_take_iff_getElem.mpr ⟨t - 1, by omega, rfl⟩,
          by rw [hget_hi t hti (by omega)]⟩
  have hprev_eq : findPrevMatch (epStep s).items i' = some ⟨p, by dsimp [i']; omega⟩ := by
    rw [findPrevMatch_def]; refine finRange_reverse_find?_eq_some _ ⟨p, by dsimp [i']; omega⟩
      (by rw [decide_eq_true_eq, hget_p, hget_i']; rfl) fun t hpt ↦ ?_
    have hpt' : p < t.1 := hpt; have hti' : t.1 < i.1 + 1 := t.2
    rw [decide_eq_false_iff_not, hget_i', hget_mid t.1 hpt' hti']
    cases hh : findPrevMatch s.items i with
    | none => exact (findPrevMatch_none_iff s.items i).mp hh ⟨t.1 - 1, by omega⟩
    | some h =>
      have hx₀_lt : x₀ < (s.items[h.1]'(h.2.trans i.2)).cycHead := by
        have hm1 : x₀ ∈ splitCands s.items i (findPrevMatch s.items i) := hc ▸ foldl_min_mem a as
        have hm2 := of_decide_eq_true (List.mem_filter.mp hm1).2
        rw [hh, headBound_some] at hm2; exact WithTop.coe_lt_coe.mp hm2
      have hh_lt_p : h.1 < p := by
        by_contra hge
        have hmem_drop : s.items[h.1] ∈ pref.drop p := List.mem_drop_iff_getElem.mpr
          ⟨h.1 - p, by rw [hplen]; omega, by
            dsimp [pref]; rw [List.getElem_take]; congr 1; omega⟩
        exact absurd (hx₀_lt.trans_le (cycHead_le_of_mem_drop_takeWhile
          ((epState_heads_pairwise s).sublist ((List.take_sublist i.1 s.items).map EpItem.cycHead))
          x₀ hmem_drop)) (lt_irrefl _)
      exact of_decide_eq_false ((finRange_reverse_find?_spec _ h hh).2
        ⟨t.1 - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
  have hcands_nil : splitCands (epStep s).items i' (findPrevMatch (epStep s).items i') = [] := by
    rw [hprev_eq, splitCands_def, List.filter_eq_nil_iff]; intro z hz
    simp only [headBound_some, decide_eq_true_eq, WithTop.coe_lt_coe, not_lt, hget_p]
    have hx₀_mem : x₀ ∈ (after.filter fun w : Fin d ↦
        decide ((w : WithTop (Fin d)) < headBound s.items i (findPrevMatch s.items i))) := by
      have hm1 : x₀ ∈ splitCands s.items i (findPrevMatch s.items i) := hc ▸ foldl_min_mem a as
      dsimp only [after, dB, x]; rw [splitCands_def] at hm1; exact hm1
    have hpos_lt : pos < after.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_filter.mp hx₀_mem).1
    have hidx_eq : j * dB + c = dB + pos := by rw [mul_comm j dB]; exact Nat.div_add_mod idx dB
    rw [(epSplitItemD'_cycHead x j c hjr hcb hidx_eq hpos_lt).trans (List.getElem_idxOf hpos_lt)]
    have hz_after : z ∈ after := by
      rw [hget_i'] at hz; dsimp only [itemD] at hz; rw [epSplitItemD_cyc] at hz
      rw [List.drop_take] at hz; exact List.mem_of_mem_take hz
    by_contra hzx
    have hzm := lt_trans (WithTop.coe_lt_coe.mpr (not_le.mp hzx))
      (of_decide_eq_true (List.mem_filter.mp hx₀_mem).2)
    have hmem_z : z ∈ splitCands s.items i (findPrevMatch s.items i) := by
      rw [splitCands_def, List.mem_filter]; exact ⟨hz_after, decide_eq_true hzm⟩
    exact (not_le.mpr (not_le.mp hzx)) (foldl_min_le a as z (hc ▸ hmem_z))
  ext1; rw [epStep_merge hfind_last hprev_eq hcands_nil]; rw [epMergeItems_def]
  have htake_i' : (epStep s).items.take i'.1 = pref.take p ++ itemD' :: pref.drop p := by
    dsimp only [i']; rw [hitems'_eq, ← hpref_ins_len, List.take_left]
  have hdrop_i' : (epStep s).items.drop (i'.1 + 1) = s.items.drop (i.1 + 1) := by
    dsimp only [i']; rw [hitems'_eq, list_drop_succ_append_cons _ _ _ (by rw [hpref_ins_len])]
  have hitem_m : epMergeItemM (epStep s).items[i'.1] (epStep s).items[p]
      (findPrevMatch_bar hprev_eq) = x := by
    have hc_lt : c < (x.cyc.drop (j * dB)).length := by
      rw [List.length_drop, x.cyc_len, ← Nat.sub_mul]
      exact lt_of_lt_of_le hcb (Nat.le_mul_of_pos_left dB (Nat.sub_pos_of_lt hjr))
    refine EpItem.ext_val (by rw [epMergeItemM_bar, hget_i', epSplitItemD_bar])
      (by rw [epMergeItemM_rows, hget_i', hget_p, epSplitItemD_rows, epSplitItemD'_rows]
          exact Nat.add_sub_of_le hjr.le)
      (by rw [epMergeItemM_mark_val, hget_i', epSplitItemD_mark_val])
      (by rw [epMergeItemM_cyc, hget_i', hget_p]; dsimp only [itemD, itemD']
          rw [epSplitItemD_cyc, epSplitItemD'_cyc, epSplitItemD'_mark_val,
            rotate_rotateRight_cancel _ hc_lt, List.take_append_drop])
  rw [htake_i', list_take_append_cons _ _ _ hpt_len,
    list_drop_succ_append_cons _ _ _ (by rw [hpt_len]), hdrop_i', List.take_append_drop, hitem_m]
  exact (list_eq_take_cons_drop s.items i.2).symm

private theorem epMerge_roundTrip {d : ℕ} (s : EpState d) (i : Fin s.items.length)
    (hfind : findLastRepeat s.items = some i)
    (hc : splitCands s.items i (findPrevMatch s.items i) = []) :
    epStep (epStep s) = s := by
  cases hh : findPrevMatch s.items i with
  | none => exact False.elim (findLastRepeat_some_merge_prev s i hfind (hh ▸ hc) hh)
  | some h =>
    have hbar := findPrevMatch_bar hh; have hs'_items := epStep_merge hfind hh hc
    set x := s.items[i.1]; set y := s.items[h.1]'(h.2.trans i.2)
    set dB := x.bar.lenNat; set Chat := rotateRight y.cyc y.mark.1; set pref := s.items.take i.1
    have hplen : pref.length = i.1 := List.length_take_of_le i.2.le
    have hht : (pref.take h.1).length = h.1 := by rw [List.length_take, hplen, min_eq_left h.2.le]
    have hpref_len : (pref.take h.1 ++ pref.drop (h.1 + 1)).length = i.1 - 1 := by
      simp only [List.length_append, hht, List.length_drop, hplen]; have := h.2; omega
    have hs'_len : (epStep s).items.length = s.items.length - 1 :=
      hs'_items ▸ epMergeItems_length s.items i.1 h.1 i.2 h.2 hbar
    have hi_pos : 0 < i.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h.2
    let i' : Fin (epStep s).items.length := ⟨i.1 - 1, by omega⟩
    let itemM := epMergeItemM x y hbar
    have hitems'_eq : (epStep s).items =
        (pref.take h.1 ++ pref.drop (h.1 + 1)) ++ itemM :: s.items.drop (i.1 + 1) := hs'_items
    have hget_pref : ∀ t : ℕ, (ht : t < i.1 - 1) →
        (epStep s).items[t]'(ht.trans_le (by omega)) =
          (pref.take h.1 ++ pref.drop (h.1 + 1))[t]'(hpref_len ▸ ht) := fun t ht ↦ by
      simp_rw [hitems'_eq, List.getElem_append_left (hpref_len ▸ ht)]
    have hget_i' : (epStep s).items[i'.1] = itemM := by
      dsimp only [i']
      simp_rw [hitems'_eq, List.getElem_append_right hpref_len.le]; simp [hpref_len]
    have hget_hi : ∀ t : ℕ, i.1 - 1 < t → (ht2 : t < (epStep s).items.length) →
        (epStep s).items[t]'ht2 = s.items[t + 1]'(by have := ht2.trans_eq hs'_len; omega) :=
      fun t ht1 ht2 ↦ by
        simp_rw [hitems'_eq, List.getElem_append_right (hpref_len.le.trans ht1.le)]
        rw [list_getElem_cons_of_pos _ _ (by omega)]; simp only [hpref_len, List.getElem_drop]
        congr 1; omega
    have hfind_last : findLastRepeat (epStep s).items = some i' := by
      refine findLastRepeat_shift hfind ((isRepeatAt_iff _ _).mpr (Or.inl (by
        rw [hget_i']; dsimp only [itemM]; rw [epMergeItemM_rows]
        have := x.rows.pos; have := y.rows.pos; omega))) fun k' hik' ↦ ?_
      have hik : i.1 - 1 < k'.1 := hik'
      have hkl : k'.1 < s.items.length - 1 := k'.2.trans_eq hs'_len
      refine ⟨k'.1 + 1, by omega, by omega, hget_hi k'.1 hik k'.2, fun z hz ↦ ?_⟩
      rcases List.mem_take_iff_getElem.mp hz with ⟨t, ht, rfl⟩
      have htk : t < k'.1 := lt_of_lt_of_le ht (Nat.min_le_left _ _)
      rcases lt_trichotomy t (i.1 - 1) with ht1 | rfl | ht2
      · by_cases hth : t < h.1
        · exact ⟨s.items[t]'(by omega), List.mem_take_iff_getElem.mpr ⟨t, by omega, rfl⟩, by
            rw [hget_pref t ht1, List.getElem_append_left (hht.symm ▸ hth),
              List.getElem_take, List.getElem_take]⟩
        · refine ⟨s.items[t + 1]'(by omega),
            List.mem_take_iff_getElem.mpr ⟨t + 1, by omega, rfl⟩, ?_⟩
          rw [hget_pref t ht1, List.getElem_append_right (hht.le.trans (not_lt.mp hth)),
            List.getElem_drop, List.getElem_take]
          have hidx : h.1 + 1 + (t - (pref.take h.1).length) = t + 1 := by rw [hht]; omega
          simp only [hidx]
      · exact ⟨x, List.mem_take_iff_getElem.mpr ⟨i.1, by omega, rfl⟩, by
          change (epStep s).items[i'.1].bar = x.bar; rw [hget_i']; rfl⟩
      · exact ⟨s.items[t + 1]'(by omega), List.mem_take_iff_getElem.mpr ⟨t + 1, by omega, rfl⟩,
          by rw [hget_hi t ht2 (by omega)]⟩
    have hy_lt_bound : (y.cycHead : WithTop (Fin d)) <
        headBound (epStep s).items i' (findPrevMatch (epStep s).items i') := by
      cases hh' : findPrevMatch (epStep s).items i' with
      | none => rw [headBound_none]; exact WithTop.coe_lt_top _
      | some h₀ =>
        have h0_lt_i : h₀.1 < i.1 - 1 := h₀.2
        have h0_lt_h : h₀.1 < h.1 := by
          by_contra hge
          have hh₀_get : (epStep s).items[h₀.1]'(h₀.2.trans i'.2) = s.items[h₀.1 + 1] := by
            rw [hget_pref h₀.1 h₀.2, List.getElem_append_right (hht.le.trans (not_lt.mp hge)),
              List.getElem_drop, List.getElem_take]
            have hidx : h.1 + 1 + (h₀.1 - (pref.take h.1).length) = h₀.1 + 1 := by rw [hht]; omega
            simp only [hidx]
          have hh₀_bar : s.items[h₀.1 + 1].bar = x.bar := by
            have := findPrevMatch_bar hh'; rwa [hh₀_get, hget_i'] at this
          exact of_decide_eq_false ((finRange_reverse_find?_spec _ h hh).2
            ⟨h₀.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))) hh₀_bar
        have hh₀_get : (epStep s).items[h₀.1]'(h₀.2.trans i'.2) = s.items[h₀.1] := by
          rw [hget_pref h₀.1 h₀.2, List.getElem_append_left (hht.symm ▸ h0_lt_h),
            List.getElem_take, List.getElem_take]
        rw [headBound_some, hh₀_get, WithTop.coe_lt_coe]
        exact epState_head_gt_of_lt s h0_lt_h (h.2.trans i.2)
    have hy_in_Chat : y.cycHead ∈ Chat :=
      (rotateRight_perm y.cyc y.mark.1).mem_iff.mpr (List.head_mem y.cyc_ne)
    have hdB_le_x : dB ≤ x.cyc.length := by
      rw [x.cyc_len]; exact Nat.le_mul_of_pos_left dB x.rows.pos
    have hafter' : (epStep s).items[i'.1].cyc.drop dB = x.cyc.drop dB ++ Chat := by
      rw [hget_i']; dsimp only [itemM]
      rw [epMergeItemM_cyc, List.drop_append_of_le_length hdB_le_x]
    have hy_in_cands : y.cycHead ∈
        splitCands (epStep s).items i' (findPrevMatch (epStep s).items i') := by
      rw [splitCands_def, List.mem_filter, show (epStep s).items[i'.1].bar.lenNat = dB by
        rw [hget_i']; rfl, hafter']
      exact ⟨List.mem_append_right _ hy_in_Chat, decide_eq_true hy_lt_bound⟩
    have hmerge_no_lt : ∀ z ∈ x.cyc.drop dB, y.cycHead ≤ z := fun z hz ↦ by
      by_contra hlt
      have hzm : z ∈ splitCands s.items i (findPrevMatch s.items i) := by
        rw [splitCands_def, List.mem_filter]
        exact ⟨hz, decide_eq_true (by
          rw [hh, headBound_some, WithTop.coe_lt_coe]; exact not_le.mp hlt)⟩
      rw [hc] at hzm; exact List.not_mem_nil hzm
    cases hc' : splitCands (epStep s).items i' (findPrevMatch (epStep s).items i') with
    | nil => rw [hc'] at hy_in_cands; exact absurd hy_in_cands List.not_mem_nil
    | cons a' as' =>
      have hx₀'_eq : as'.foldl min a' = y.cycHead := by
        have h1 := foldl_min_le a' as' y.cycHead (hc' ▸ hy_in_cands)
        have hmem := foldl_min_mem a' as'; rw [← hc'] at hmem
        rw [splitCands_def, List.mem_filter, show (epStep s).items[i'.1].bar.lenNat = dB by
          rw [hget_i']; rfl, hafter'] at hmem
        have h2 : y.cycHead ≤ as'.foldl min a' := by
          rcases List.mem_append.mp hmem.1 with hzx | hzy
          · exact hmerge_no_lt _ hzx
          · exact epState_mem_head_min s (List.getElem_mem (h.2.trans i.2))
              ((rotateRight_perm y.cyc y.mark.1).mem_iff.mp hzy)
        exact le_antisymm h1 h2
      have hmy_dB : y.mark.1 < dB := Nat.lt_of_lt_of_eq y.mark.2 (congrArg Bar.lenNat hbar)
      have hmy_cyc : y.mark.1 < y.cyc.length :=
        lt_of_lt_of_le y.mark.2 (y.cyc_len ▸ Nat.le_mul_of_pos_left _ y.rows.pos)
      have hpos'_eq : (x.cyc.drop dB ++ Chat).idxOf y.cycHead =
          (x.cyc.drop dB).length + y.mark.1 := by
        have hnot_mem : y.cycHead ∉ x.cyc.drop dB := fun hmem ↦
          epState_cyc_disjoint s h.2.ne (h.2.trans i.2) i.2 (List.head_mem y.cyc_ne)
            (List.mem_of_mem_drop hmem)
        rw [List.idxOf_append_of_notMem hnot_mem]; congr 1
        have hrg := rotateRight_getElem y.cyc (List.length_pos_iff.mpr y.cyc_ne) y.mark.1
        simp only [Nat.mod_eq_of_lt hmy_cyc] at hrg
        have hChat_get : Chat[y.mark.1]'(by rw [rotateRight_length]; exact hmy_cyc) = y.cycHead :=
          hrg.trans y.cycHead_eq_getElem_zero.symm
        have hidx_c := nodup_idxOf_getElem ((rotateRight_perm y.cyc y.mark.1).nodup_iff.mpr
          (epState_cyc_nodup s (h.2.trans i.2))) (by rw [rotateRight_length]; exact hmy_cyc)
        rwa [hChat_get] at hidx_c
      obtain ⟨hw1, hwr, hwc, hs''_items⟩ := epStep_split hfind_last hc'
      ext1; rw [hs''_items]
      have htake_pref : (epStep s).items.take i'.1 = pref.take h.1 ++ pref.drop (h.1 + 1) := by
        dsimp only [i']; rw [hitems'_eq, ← hpref_len, List.take_left]
      have hdrop_rem : (epStep s).items.drop (i'.1 + 1) = s.items.drop (i.1 + 1) := by
        dsimp only [i']; rw [hitems'_eq, list_drop_succ_append_cons _ _ _ (by rw [hpref_len])]
      set p' := (((epStep s).items.take i'.1).takeWhile
        fun z ↦ decide (as'.foldl min a' < z.cycHead)).length
      have htw_len : p' = h.1 := by
        dsimp only [p']; rw [htake_pref, hx₀'_eq, takeWhile_append_of_forall]
        · exact hht
        · intro z hz; rcases List.mem_take_iff_getElem.mp hz with ⟨t, ht, rfl⟩
          dsimp only [pref]; rw [List.getElem_take]
          exact decide_eq_true (epState_head_gt_of_lt s
            (lt_of_lt_of_le ht (Nat.min_le_left _ _)) (h.2.trans i.2))
        · intro z hz; rcases List.mem_drop_iff_getElem.mp hz with ⟨u, hu, rfl⟩
          rw [List.getElem_take]; exact decide_eq_false (not_lt.mpr (le_of_lt
            (epState_head_gt_of_lt s (by omega : h.1 < h.1 + 1 + u)
              (by have := hu.trans_eq hplen; omega))))
      rw [epSplitItems_def]
      have hdB_i' : (epStep s).items[i'.1].bar.lenNat = dB := by rw [hget_i']; rfl
      have hsplit_idx_eq : (epStep s).items[i'.1].bar.lenNat +
          ((epStep s).items[i'.1].cyc.drop (epStep s).items[i'.1].bar.lenNat).idxOf
            (as'.foldl min a') = (x.rows : ℕ) * dB + y.mark.1 := by
        rw [hdB_i', hafter', hx₀'_eq, hpos'_eq, List.length_drop, x.cyc_len]
        have := Nat.le_mul_of_pos_left dB x.rows.pos; dsimp only [dB] at *; omega
      have hj_final : ((epStep s).items[i'.1].bar.lenNat +
          ((epStep s).items[i'.1].cyc.drop (epStep s).items[i'.1].bar.lenNat).idxOf
            (as'.foldl min a')) / (epStep s).items[i'.1].bar.lenNat = (x.rows : ℕ) := by
        rw [hsplit_idx_eq, hdB_i', mul_comm, Nat.mul_add_div x.bar.lenNat_pos,
          Nat.div_eq_of_lt hmy_dB, add_zero]
      have hc_final : ((epStep s).items[i'.1].bar.lenNat +
          ((epStep s).items[i'.1].cyc.drop (epStep s).items[i'.1].bar.lenNat).idxOf
            (as'.foldl min a')) % (epStep s).items[i'.1].bar.lenNat = y.mark.1 := by
        rw [hsplit_idx_eq, hdB_i']; exact Nat.mul_add_mod_of_lt hmy_dB
      have htake_p_eq : ((epStep s).items.take i'.1).take p' = pref.take h.1 := by
        rw [htw_len, htake_pref]; exact List.take_left' hht
      have hdrop_p_eq : ((epStep s).items.take i'.1).drop p' = pref.drop (h.1 + 1) := by
        rw [htw_len, htake_pref]; exact List.drop_left' hht
      have hitem_y : epSplitItemD' (epStep s).items[i'.1] _ _ hwr hwc = y := by
        refine EpItem.ext_val (by rw [epSplitItemD'_bar, hget_i']; exact hbar.symm)
          (by rw [epSplitItemD'_rows, hj_final, hget_i']; dsimp only [itemM]
              rw [epMergeItemM_rows]; omega)
          (by rw [epSplitItemD'_mark_val, hc_final]) ?_
        rw [epSplitItemD'_cyc, hj_final, hc_final, hdB_i',
          show (epStep s).items[i'.1].cyc = x.cyc ++ Chat by
            rw [hget_i']; exact epMergeItemM_cyc x y hbar,
          ← x.cyc_len, List.drop_left]
        exact rotateRight_rotate_cancel y.cyc hmy_cyc
      have hitem_x : epSplitItemD (epStep s).items[i'.1] _ hw1 hwr = x := by
        refine EpItem.ext_val (by rw [epSplitItemD_bar, hget_i']; rfl)
          (by rw [epSplitItemD_rows, hj_final])
          (by rw [epSplitItemD_mark_val, hget_i', epMergeItemM_mark_val]) ?_
        rw [epSplitItemD_cyc, hj_final, hdB_i',
          show (epStep s).items[i'.1].cyc = x.cyc ++ Chat by
            rw [hget_i']; exact epMergeItemM_cyc x y hbar,
          ← x.cyc_len, List.take_left]
      rw [htake_p_eq, hdrop_p_eq, hdrop_rem, hitem_y, hitem_x]
      have hsplit_pref : pref = pref.take h.1 ++ y :: pref.drop (h.1 + 1) := by
        have hh_pref : h.1 < pref.length := by simp [pref, h.2, i.2.le]
        simpa [pref, y] using list_eq_take_cons_drop pref hh_pref
      rw [← hsplit_pref]; exact (list_eq_take_cons_drop s.items i.2).symm

private theorem epStep_involutive {d : ℕ} (s : EpState d) : epStep (epStep s) = s := by
  cases hfind : findLastRepeat s.items with
  | none => rw [epStep_of_none hfind, epStep_of_none hfind]
  | some i =>
    cases hc : splitCands s.items i (findPrevMatch s.items i) with
    | cons _ _ => exact epSplit_roundTrip s i hfind hc
    | nil => exact epMerge_roundTrip s i hfind hc

private theorem epStep_monom {d : ℕ} (s : EpState d) : (epStep s).monom = s.monom := by
  cases hfind : findLastRepeat s.items with
  | none => rw [epStep_of_none hfind]
  | some i =>
    cases hc : splitCands s.items i (findPrevMatch s.items i) with
    | cons a as =>
      obtain ⟨hj1, hjr, hcb, hs'_items⟩ := epStep_split hfind hc
      set x := s.items[i.1]; set dB := x.bar.lenNat; set x₀ := as.foldl min a
      set j := (dB + (x.cyc.drop dB).idxOf x₀) / dB; set pref := s.items.take i.1
      set p := (pref.takeWhile fun y ↦ decide (x₀ < y.cycHead)).length
      have hsplit := list_eq_take_cons_drop s.items i.2
      rw [EpState.monom_def, EpState.monom_def, hs'_items, epSplitItems_def]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, EpItem.monom_def,
        epSplitItemD_rows, epSplitItemD_bar, epSplitItemD'_rows, epSplitItemD'_bar]
      conv_rhs => rw [hsplit]; simp only [List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, EpItem.monom_def]
      have hpref_sum : ((pref.take p).map EpItem.monom).sum +
          ((pref.drop p).map EpItem.monom).sum = (pref.map EpItem.monom).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      rw [← hpref_sum]
      have hsub : ((x.rows : ℕ) - j) • x.bar.monom + j • x.bar.monom =
          (x.rows : ℕ) • x.bar.monom := by rw [← add_smul, Nat.sub_add_cancel hjr.le]
      rw [← hsub]; abel
    | nil =>
      cases hh : findPrevMatch s.items i with
      | none => exact False.elim (findLastRepeat_some_merge_prev s i hfind (hh ▸ hc) hh)
      | some h =>
        have hbar := findPrevMatch_bar hh
        have hs'_items := epStep_merge hfind hh hc
        set x := s.items[i.1]; set y := s.items[h.1]'(h.2.trans i.2); set pref := s.items.take i.1
        have hsplit_pref : pref = pref.take h.1 ++ y :: pref.drop (h.1 + 1) := by
          have hh_pref : h.1 < pref.length := by simp [pref, h.2, i.2.le]
          simpa [pref, y] using list_eq_take_cons_drop pref hh_pref
        have hsplit := list_eq_take_cons_drop s.items i.2
        rw [EpState.monom_def, EpState.monom_def, hs'_items, epMergeItems_def]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          EpItem.monom_def, epMergeItemM_rows, epMergeItemM_bar]
        conv_rhs => rw [hsplit]; change (List.map EpItem.monom (pref ++ x :: _)).sum
        conv_rhs => rw [hsplit_pref]; simp only [List.map_append, List.map_cons,
          List.sum_append, List.sum_cons, EpItem.monom_def]
        rw [add_smul, hbar]; abel

private theorem findLastRepeat_some_length_ne {d : ℕ} {s : EpState d} {i : Fin s.items.length}
    (hfind : findLastRepeat s.items = some i) :
    (epStep s).items.length = s.items.length + 1 ∨
      s.items.length = (epStep s).items.length + 1 := by
  cases hc : splitCands s.items i (findPrevMatch s.items i) with
  | cons a as =>
    obtain ⟨hj1, hjr, hcb, hs'_items⟩ := epStep_split hfind hc
    exact Or.inl (hs'_items ▸ epSplitItems_length s.items i _ _ _ hj1 hjr hcb)
  | nil =>
    cases hh : findPrevMatch s.items i with
    | none => exact False.elim (findLastRepeat_some_merge_prev s i hfind (hh ▸ hc) hh)
    | some h₀ =>
      have hlen : (epStep s).items.length = s.items.length - 1 :=
        (epStep_merge hfind hh hc) ▸
          epMergeItems_length s.items i.1 h₀.1 i.2 h₀.2 (findPrevMatch_bar hh)
      have hs_pos : 0 < s.items.length := lt_trans (lt_of_le_of_lt (Nat.zero_le _) h₀.2) i.2
      exact Or.inr (by omega)

private theorem epStep_length_ne {d : ℕ} {s : EpState d} (h : epStep s ≠ s) :
    (epStep s).items.length = s.items.length + 1 ∨
      s.items.length = (epStep s).items.length + 1 := by
  cases hfind : findLastRepeat s.items with
  | none => exact absurd (epStep_of_none hfind) h
  | some i => exact findLastRepeat_some_length_ne hfind

private theorem epStep_fixed_iff {d : ℕ} (s : EpState d) :
    epStep s = s ↔ (∀ x ∈ s.items, x.rows = 1) ∧ (s.items.map EpItem.bar).Nodup := by
  rw [← findLastRepeat_none_iff]
  refine ⟨fun heq ↦ ?_, fun hnone ↦ epStep_of_none hnone⟩
  by_contra hne
  cases hfind : findLastRepeat s.items with
  | none => exact hne hfind
  | some i =>
    have hlen := congrArg (fun t : EpState d ↦ t.items.length) heq
    rcases findLastRepeat_some_length_ne hfind with h1 | h2 <;> omega

/-! ### Public Involution `epInv` and Fixed-Point Bijection -/

/-- Sign-reversing involution `ψ` on `(α : Composition d) × KAlpha α × MarkedPRBT (α^1)`
from Section 3.5 (`ssec:E-P`) of `arXiv:2510.12723v1`, splitting or merging at the last repeated
bar in scanning order while preserving monomial weight and changing `α.length` by `±1`. -/
def epInv (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) :=
  (epStateEquiv d).symm (epStep (epStateEquiv d q))

@[simp]
theorem epInv_involutive (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    epInv d (epInv d q) = q := by
  simp only [epInv, Equiv.apply_symm_apply, epStep_involutive, Equiv.symm_apply_apply]

@[simp]
theorem epInv_monom (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (epInv d q).2.2.monom = q.2.2.monom := by
  rw [epInv, epStateEquiv_symm_monom, epStep_monom, epStateEquiv_monom]

theorem epInv_length_ne {d : ℕ}
    {q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)}
    (h : epInv d q ≠ q) :
    (epInv d q).1.length = q.1.length + 1 ∨ q.1.length = (epInv d q).1.length + 1 := by
  have hs : epStep (epStateEquiv d q) ≠ epStateEquiv d q := fun heq ↦
    h (by rw [epInv, heq, (epStateEquiv d).symm_apply_apply])
  rcases epStep_length_ne hs with h1 | h2
  · exact Or.inl (by rw [epInv, epStateEquiv_symm_length, h1, epStateEquiv_length])
  · exact Or.inr (by
      rw [← epStateEquiv_length q, h2, ← epStateEquiv_symm_length (epStep (epStateEquiv d q))]; rfl)

theorem epInv_neg_pow_length (R : Type*) [CommRing R] {d : ℕ}
    {q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)}
    (h : epInv d q ≠ q) :
    (-1 : R) ^ (epInv d q).1.length = - (-1 : R) ^ q.1.length := by
  rcases epInv_length_ne h with h1 | h2
  exacts [by rw [h1, pow_succ, mul_neg_one], by rw [h2, pow_succ, mul_neg_one, neg_neg]]

theorem epInv_fixed_iff (d : ℕ)
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    epInv d q = q ↔ ((phiEquiv d).symm q).2.IsStrict := by
  have heq : epInv d q = q ↔ epStep (epStateEquiv d q) = epStateEquiv d q :=
    ⟨fun h ↦ by
      have h1 := congrArg (epStateEquiv d) h
      rwa [epInv, (epStateEquiv d).apply_symm_apply] at h1,
     fun h ↦ by rw [epInv, h, (epStateEquiv d).symm_apply_apply]⟩
  rw [heq, epStep_fixed_iff, phiEquiv_symm_isStrict_iff, epStateEquiv_bars]
  set s := epStateEquiv d q
  have hlen : s.items.length = (PolyComp.ofComposition q.1).blocks.length := by
    change (toEpState q).items.length = (PolyComp.ofComposition q.1).blocks.length
    simp [toEpState_length, PolyComp.ofComposition_blocks]
  have hrows_iff : (∀ x ∈ s.items, x.rows = 1) ↔ ∀ i, (q.2.2 i).numRows = 1 := by
    constructor
    · intro h i
      have hi : i.1 < s.items.length := i.2.trans_eq hlen.symm
      have hi_q : i.1 < q.1.blocks.length := by simpa [PolyComp.ofComposition_blocks] using i.2
      have hx : (s.items[i.1].rows : ℕ) = 1 := by
        rw [h s.items[i.1] (List.getElem_mem hi), PNat.one_coe]
      exact (toEpState_item_spec q hi_q).2.2.1.symm.trans hx
    · intro h x hx
      rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
      have hi_p : idx < (PolyComp.ofComposition q.1).blocks.length := hidx.trans_eq hlen
      have hi_q : idx < q.1.blocks.length := by simpa [PolyComp.ofComposition_blocks] using hi_p
      exact PNat.eq ((toEpState_item_spec q hi_q).2.2.1.trans (h ⟨idx, hi_p⟩))
  have hflat : (∀ x ∈ s.items, x.rows = 1) →
      (s.items.map fun x ↦ List.replicate (x.rows : ℕ) x.bar).flatten =
        s.items.map EpItem.bar := fun hrows ↦ by
    have hmap : (s.items.map fun x ↦ List.replicate (x.rows : ℕ) x.bar) =
        (s.items.map EpItem.bar).map fun b ↦ [b] := by
      rw [List.map_map]; exact List.map_congr_left fun x hx ↦ by
        rw [hrows x hx, PNat.one_coe, List.replicate_one]; rfl
    rw [hmap, list_flatten_map_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hrows_iff.mp h1, by rwa [hflat h1]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hrows_iff.mpr h1, by rwa [← hflat (hrows_iff.mpr h1)]⟩⟩

/-- Bijection between fixed points of `epInv d` and `ChoiceSeq d × SBT d` induced by
`(phiEquiv d).symm`. -/
def epInvFixedEquiv (d : ℕ) :
    { q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) //
        epInv d q = q } ≃
      ChoiceSeq d × SBT d where
  toFun q :=
    let p := (phiEquiv d).symm q.1
    (p.1, ⟨p.2, (epInv_fixed_iff d q.1).mp q.2⟩)
  invFun p :=
    ⟨phiEquiv d (p.1, p.2.toWBT), (epInv_fixed_iff d _).mpr (by
      rw [(phiEquiv d).symm_apply_apply]; exact p.2.strict)⟩
  left_inv q := Subtype.ext <| by
    have hp : (((phiEquiv d).symm q.1).1, ((phiEquiv d).symm q.1).2) = (phiEquiv d).symm q.1 :=
      Prod.eta _
    change phiEquiv d (((phiEquiv d).symm q.1).1, ((phiEquiv d).symm q.1).2) = q.1
    rw [hp, (phiEquiv d).apply_symm_apply]
  right_inv p := by
    rcases p with ⟨c, T⟩; dsimp only; rw [Prod.mk.injEq]
    refine ⟨by rw [(phiEquiv d).symm_apply_apply], SBT.ext ?_⟩
    dsimp only; rw [(phiEquiv d).symm_apply_apply]

@[simp]
theorem epInvFixedEquiv_monom (d : ℕ)
    (q : { q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) //
      epInv d q = q }) :
    (epInvFixedEquiv d q).2.monom = q.1.2.2.monom := by
  rw [SBT.monom_def]; exact phiEquiv_symm_monom d q.1

theorem epInvFixedEquiv_numRows (d : ℕ)
    (q : { q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) //
      epInv d q = q }) :
    (epInvFixedEquiv d q).2.numRows = q.1.1.length := by
  rw [SBT.numRows_apply]
  change ((phiEquiv d).symm q.1).2.bars.length = q.1.1.length
  rw [← WBT.numRows_apply]
  exact phiEquiv_symm_numRows_of_isStrict d q.1 ((epInv_fixed_iff d q.1).mp q.2)

theorem epInvFixedEquiv_sgn (R : Type*) [CommRing R] (d : ℕ)
    (q : { q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) //
      epInv d q = q }) :
    (epInvFixedEquiv d q).2.sgn R = (-1 : R) ^ q.1.1.length := by
  rw [SBT.sgn_def, ← SBT.numRows_apply, epInvFixedEquiv_numRows]

/-! ### Proposition `prop:E-P` in Factorial, Rational, Adams, and Partition Forms -/

/-- **Proposition (`prop:E-P`, factorial form over any `CommRing`)**:
`d! E_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} |K_δ| P_δ`. -/
theorem EGen_factorial_eq_sum_squarefree_PGen (R : Type*) [CommRing R] (d : ℕ) :
    (d ! : R) • EGen R d = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      ((-1 : R) ^ δ.1.length *
        (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv d).symm δ)) : R)) •
        evalComp (PGen R) δ.1 := by
  classical
  let fibA (e : MonoExp) :
      Finset (Σ γ : Composition d, KAlpha γ × MarkedPRBT (PolyComp.ofComposition γ)) :=
    Finset.univ.sigma fun γ : Composition d ↦
      (Finset.univ : Finset (KAlpha γ)) ×ˢ markedPrbtFiber (PolyComp.ofComposition γ) e
  let fibB (e : MonoExp) : Finset (ChoiceSeq d × SBT d) :=
    (Finset.univ : Finset (ChoiceSeq d)) ×ˢ sbtFiber d e
  have hA : ∀ (q : Σ γ : Composition d, KAlpha γ × MarkedPRBT (PolyComp.ofComposition γ)) e,
      q ∈ fibA e ↔ q.2.2.monom = e := fun q e ↦ by simp [fibA]
  have hB : ∀ (p : ChoiceSeq d × SBT d) e, p ∈ fibB e ↔ p.2.monom = e := fun p e ↦ by simp [fibB]
  have hrhs_eq : (∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      ((-1 : R) ^ δ.1.length *
        (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv d).symm δ)) : R)) •
        evalComp (PGen R) δ.1) =
      ∑ γ : Composition d, ((-1 : R) ^ γ.length * (Fintype.card (KAlpha γ) : R)) •
        evalComp (PGen R) (PolyComp.ofComposition γ) := by
    refine Fintype.sum_equiv (PolyComp.squarefreeEquiv d).symm _ _ fun δ ↦ ?_
    have hδ : PolyComp.ofComposition ((PolyComp.squarefreeEquiv d).symm δ) = δ.1 :=
      congrArg Subtype.val ((PolyComp.squarefreeEquiv d).apply_symm_apply δ)
    conv_lhs => rw [← hδ, PolyComp.ofComposition_length]
  rw [hrhs_eq]; symm
  refine PSym.eq_of_fiber_involution_equiv fibA fibB hA hB
    (fun q ↦ (-1 : R) ^ q.1.length) (fun p ↦ p.2.sgn R)
    (fun e ↦ ?_) (fun e ↦ ?_) (epInv d) (epInv_involutive d) (epInv_monom d)
    (fun q hne ↦ epInv_neg_pow_length R hne) (epInvFixedEquiv d) (epInvFixedEquiv_monom d)
    (fun q ↦ epInvFixedEquiv_sgn R d q)
  · change ((PSym R).val (∑ γ : Composition d, _)).coeff e = _
    rw [map_sum, map_sum]
    simp_rw [Subalgebra.val_apply, SetLike.val_smul, MvPowerSeries.coeff_smul,
      coeff_evalComp_PGen_eq_card_markedPrbtFiber]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_product]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [SetLike.val_smul, MvPowerSeries.coeff_smul, coeff_EGen_eq_sum_sbtFiber,
      Finset.sum_product]
    dsimp only; rw [Finset.sum_const, Finset.card_univ, card_choiceSeq, nsmul_eq_mul]

/-- **Proposition (`prop:E-P`, rational `1 / Z_δ` form)**:
`E_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} P_δ / Z_δ`. -/
theorem EGen_eq_sum_squarefree_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    EGen R d = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      ((-1 : R) ^ δ.1.length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) δ.1 := by
  have hfac := congrArg (algebraMap ℚ R (d ! : ℚ)⁻¹ • ·)
    (EGen_factorial_eq_sum_squarefree_PGen R d)
  have hd0 : (d ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have hlhs : algebraMap ℚ R (d ! : ℚ)⁻¹ • ((d ! : R) • EGen R d) = EGen R d := by
    rw [← map_natCast (algebraMap ℚ R), smul_smul, ← map_mul, inv_mul_cancel₀ hd0,
      map_one, one_smul]
  rw [hlhs, Finset.smul_sum] at hfac
  refine hfac.trans (Finset.sum_congr rfl fun δ _ ↦ ?_)
  set α := (PolyComp.squarefreeEquiv d).symm δ
  have hδ : δ.1 = PolyComp.ofComposition α :=
    (congrArg Subtype.val ((PolyComp.squarefreeEquiv d).apply_symm_apply δ)).symm
  have hz0 : (compProdZ α : ℚ) ≠ 0 := by exact_mod_cast (compProdZ_pos α).ne'
  have hcard : (Fintype.card (KAlpha α) : ℚ) * (compProdZ α : ℚ) = (d ! : ℚ) := by
    exact_mod_cast card_KAlpha_mul_compProdZ α
  have hq : (d ! : ℚ)⁻¹ * (Fintype.card (KAlpha α) : ℚ) = (polyCompProdZ δ.1 : ℚ)⁻¹ := by
    rw [hδ, polyCompProdZ_ofComposition]; field_simp; exact hcard
  rw [smul_smul, ← map_natCast (algebraMap ℚ R),
    show algebraMap ℚ R (d ! : ℚ)⁻¹ *
        ((-1 : R) ^ δ.1.length * algebraMap ℚ R (Fintype.card (KAlpha α) : ℚ)) =
      (-1 : R) ^ δ.1.length *
        (algebraMap ℚ R (d ! : ℚ)⁻¹ * algebraMap ℚ R (Fintype.card (KAlpha α) : ℚ)) by ring,
    ← map_mul, hq]

/-- **Proposition (`prop:E-P`, indexed by `Composition d`)**:
`E_d = ∑_{α ∈ Com(d)} (-1)^{ℓ(α)} P_{α^1} / Z_α`. -/
theorem EGen_eq_sum_comp_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    EGen R d = ∑ α : Composition d,
      ((-1 : R) ^ α.length * algebraMap ℚ R ((compProdZ α : ℚ)⁻¹)) •
        evalComp (PGen R) (PolyComp.ofComposition α) := by
  rw [EGen_eq_sum_squarefree_PGen]
  refine (Fintype.sum_equiv (PolyComp.squarefreeEquiv d) _ _ fun α ↦ ?_).symm
  have hα : (PolyComp.squarefreeEquiv d α).1 = PolyComp.ofComposition α := rfl
  rw [hα, PolyComp.ofComposition_length, polyCompProdZ_ofComposition]

/-- **Proposition (`prop:E-P`, Adams-scaled factorial form)** for `evalBlock (EGen R) b`. -/
theorem factorial_smul_evalBlock_EGen_eq_sum_squarefree_PGen (R : Type*) [CommRing R]
    (b : PolyBlock) :
    ((b.deg : ℕ)! : R) • evalBlock (EGen R) b =
      ∑ δ : { δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree },
        ((-1 : R) ^ δ.1.length *
          (Fintype.card (KAlpha ((PolyComp.squarefreeEquiv (b.deg : ℕ)).symm δ)) : R)) •
          evalComp (PGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def (EGen R) b, ← map_smul, EGen_factorial_eq_sum_squarefree_PGen R b.deg, map_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [map_smul, evalComp_adams]

/-- **Proposition (`prop:E-P`, Adams-scaled rational form)** for `adamsHom r (EGen R d)`. -/
theorem adamsHom_EGen_eq_sum_squarefree_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ+) (d : ℕ) :
    adamsHom r (EGen R d) = ∑ δ : { δ : PolyComp d // δ.IsSquarefree },
      ((-1 : R) ^ δ.1.length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) (δ.1.adams r) := by
  rw [EGen_eq_sum_squarefree_PGen, map_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; rw [map_smul, evalComp_adams]

/-- **Proposition (`prop:E-P`, Adams-scaled rational form)** for `evalBlock (EGen R) b`. -/
theorem evalBlock_EGen_eq_sum_squarefree_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    (b : PolyBlock) :
    evalBlock (EGen R) b = ∑ δ : { δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree },
      ((-1 : R) ^ δ.1.length * algebraMap ℚ R ((polyCompProdZ δ.1 : ℚ)⁻¹)) •
        evalComp (PGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def]; exact adamsHom_EGen_eq_sum_squarefree_PGen R b.mult b.deg

/-- **Proposition (`prop:E-P`, partition harmonic-mean form)** via `lem:z-harmonic`:
`E_d = ∑_{μ ∈ Par(d)} (-1)^{ℓ(μ)} P_{(μ)^1} / z_μ`. -/
theorem EGen_eq_sum_partition_PGen (R : Type*) [CommRing R] [Algebra ℚ R] (d : ℕ) :
    EGen R d = ∑ μ : Nat.Partition d,
      ((-1 : R) ^ μ.parts.card * algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹)) •
        evalType (PGen R) (polyTypeOfPartition μ) := by
  rw [EGen_eq_sum_comp_PGen,
    ← Fintype.sum_fiberwise (fun α : Composition d ↦ Nat.Partition.ofComposition d α)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hconst : ∀ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
      evalComp (PGen R) (PolyComp.ofComposition α.1) =
        evalType (PGen R) (polyTypeOfPartition μ) := fun α ↦ by
    rw [evalComp_eq_evalType_psort, psort_ofComposition_eq_polyTypeOfPartition, α.2]
  have hlen_eq : ∀ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
      α.1.length = μ.parts.card := fun α ↦ by
    have hparts : (Nat.Partition.ofComposition d α.1).parts = μ.parts :=
      congrArg Nat.Partition.parts α.2
    rw [← hparts, Nat.Partition.ofComposition_parts, Multiset.coe_card, Composition.length]
  have hsum_eq : (∑ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
      ((-1 : R) ^ α.1.length * algebraMap ℚ R ((compProdZ α.1 : ℚ)⁻¹)) •
        evalComp (PGen R) (PolyComp.ofComposition α.1)) =
      (∑ α : { α : Composition d // Nat.Partition.ofComposition d α = μ },
        (-1 : R) ^ μ.parts.card * algebraMap ℚ R ((compProdZ α.1 : ℚ)⁻¹)) •
        evalType (PGen R) (polyTypeOfPartition μ) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hconst α, hlen_eq α]
  rw [hsum_eq, ← Finset.mul_sum, ← map_sum, sum_inv_compProdZ_eq_inv_zPart]

/-- **Proposition (`prop:E-P`, Adams-scaled partition harmonic-mean form)** for
`evalBlock (EGen R) b`. -/
theorem evalBlock_EGen_eq_sum_partition_PGen (R : Type*) [CommRing R] [Algebra ℚ R]
    (b : PolyBlock) :
    evalBlock (EGen R) b = ∑ μ : Nat.Partition (b.deg : ℕ),
      ((-1 : R) ^ μ.parts.card * algebraMap ℚ R ((TauCeti.zPart μ : ℚ)⁻¹)) •
        evalComp (PGen R) ((polyTypeOfPartition μ).toPolyComp.adams b.mult) := by
  rw [evalBlock_def, EGen_eq_sum_partition_PGen R (b.deg : ℕ), map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, evalType_def, evalComp_adams]

end Papers.arxiv_2510_12723
