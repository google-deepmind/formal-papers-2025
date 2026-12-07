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

public import Papers.arxiv_2510_16454.FixedOM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Insertion Preservation for `FixedOM H` (`FixedOMStep`)

Proves `FixedOM.insertElem_spec`, `FixedOM.maintainMacro_spec`, and the master worst-case `O(H)`
theorem `FixedOM.insertAfter_spec` (`≤ 1000 * H + 3000` atomic steps).

## Main results

* `Papers.«arxiv-2510.16454».FixedOM.insertElem_spec`: micro-bucket insertion and split.
* `Papers.«arxiv-2510.16454».FixedOM.maintainMacro_spec`: `PingPongState` step or Pebble-Game split.
* `Papers.«arxiv-2510.16454».FixedOM.insertAfter_spec`: worst-case `O(H)` `insertAfter`.

## References

* P. F. Dietz and D. D. Sleator, *Two algorithms for maintaining order in a list*,
  Proc. 19th STOC (1987), pp. 365–372.
* G. Kucherov and Y. Nekrich, *Online computation of normalized substring complexity*,
  arXiv:2510.16454 (2025).
-/

namespace Papers.arxiv_2510_16454

public section

namespace FixedOM

private lemma array_getD_eq_of_getElem?_some {α : Type*} {a : Array α} {i : ℕ} {d v : α}
    (h : a[i]? = some v) : a.getD i d = v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

/-! ### Phase 1 Proof: `insertElem_spec` -/

lemma insertElem_spec {H : ℕ} {s : FixedOM H} (h : s.Inv)
    (hcap : s.total < 2 ^ H)
    {x newId : ℕ} (hx : x ∈ s.toList)
    (hnew_sz : newId < s.elemPos.size) (hnew_not : newId ∉ s.toList) :
    let (s', st) := s.insertElem x newId
    s'.MidInv ∧
    s'.toList = PPNode.insertAfterList x newId s.toList ∧
    s'.total = s.total + 1 ∧
    s'.elemPos.size = s.elemPos.size ∧
    st ≤ 58 * H + 30 := by
  have hmt_h := h.1.maxTree_height_le
  rcases h with ⟨hc, hrp, hph, hpeb⟩
  have hpp_ph_le : s.pendingAdds ≤ H := by
    have := hc.2.1.1; split_ifs at hph <;> omega
  -- Recover the unique micro `u` containing `x` and macro `m` containing `u`!
  rcases List.mem_flatMap.mp hx with ⟨u, hu_all, hx_u⟩
  have hu_lt : u < s.microElems.size := (hc.2.2.2.2.2.2.2.1 u).mp hu_all
  rcases List.mem_flatMap.mp hu_all with ⟨m, hm_pp, hu_m⟩
  have hm_lt : m < s.macroMicros.size := (hc.2.2.2.2.2.1 m).mp hm_pp
  have hm_len_le : (s.macroMicros.getD m []).length ≤ 21 * H :=
    (macro_micros_length_le_of_pebble hc (by omega) (by omega) hpeb hm_lt).2
  rcases hc with ⟨hH, hpp, hpp_sz, hms_sz, hmp_sz, hpp_mem, hall_nd, hall_mem, hmacro,
    hto_nd, htot, htot_pos, htot_le, hesz, hmicro, hmt_val, hmt_mem⟩
  have hu_eq : (s.elemPos.getD x (0, 0)).1 = u := by
    obtain ⟨ix, hix, hget⟩ := List.getElem_of_mem hx_u
    have h1 := (hmicro u hu_lt).2.2 ix hix
    rw [hget] at h1; simp [Array.getD_eq_getD_getElem?, h1]
  have hm_eq : (s.microPos.getD u (0, 0)).1 = m := by
    obtain ⟨iu, hiu, hget⟩ := List.getElem_of_mem hu_m
    have h1 := (hmacro m hm_lt).2.1 iu hiu
    rw [hget] at h1; simp [Array.getD_eq_getD_getElem?, h1]
  set es := s.microElems.getD u []
  set es' := PPNode.insertAfterList x newId es
  set oldSz := s.macroSize.getD m 0
  have hes_nd : es.Nodup := (List.nodup_flatMap.mp hto_nd).1 u hu_all
  have hes_not : newId ∉ es := fun hm => hnew_not (List.mem_flatMap.mpr ⟨u, hu_all, hm⟩)
  have hes'_len : es'.length = es.length + 1 := by
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hes_nd hx_u
    have h2' : es' = pre ++ [x, newId] ++ suf := h2
    rw [h2', h1]; simp; omega
  have hes'_nd : es'.Nodup := by
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hes_nd hx_u
    have h2' : es' = pre ++ [x, newId] ++ suf := h2
    rw [h2']; rw [h1] at hes_nd
    have hnp : newId ∉ pre := fun hm => hes_not (by rw [h1]; simp [hm])
    have hnx : newId ≠ x := fun heq => hes_not (by rw [h1]; simp [heq])
    have hns : newId ∉ suf := fun hm => hes_not (by rw [h1]; simp [hm])
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true] at hes_nd ⊢
    refine ⟨⟨hes_nd.1.1, ⟨⟨Ne.symm hnx, hes_nd.1.2.1⟩, fun a ha b hb => ?_⟩⟩, hes_nd.2.1,
      fun a ha b hb => ?_⟩
    · rcases hb with rfl | rfl
      · exact hes_nd.1.2.2 a ha b rfl
      · intro heq; exact hnp (heq ▸ ha)
    · rcases ha with hpre | (ha | ha)
      · exact hes_nd.2.2 a (Or.inl hpre) b hb
      · exact hes_nd.2.2 a (Or.inr ha) b hb
      · intro heq; rw [← ha, heq] at hns; exact hns hb
  have hes'_sz : ∀ z ∈ es', z < s.elemPos.size := by
    intro z hz
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hes_nd hx_u
    have h2' : es' = pre ++ [x, newId] ++ suf := h2
    rw [h2'] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (h | (h | h)) | h
    · exact hesz z (List.mem_flatMap.mpr ⟨u, hu_all, by change z ∈ es; rw [h1]; simp [h]⟩)
    · exact hesz z (List.mem_flatMap.mpr ⟨u, hu_all, by change z ∈ es; rw [h1]; simp [h]⟩)
    · exact h ▸ hnew_sz
    · exact hesz z (List.mem_flatMap.mpr ⟨u, hu_all, by change z ∈ es; rw [h1]; simp [h]⟩)
  have hdisj_u : ∀ v < s.microElems.size, v ≠ u → ∀ z ∈ s.microElems.getD v [], z ∉ es' := by
    intro v hv hvu z hzv hzes'
    have hzv_to : z ∈ s.toList := List.mem_flatMap.mpr ⟨v, (hall_mem v).mpr hv, hzv⟩
    have hnot_es : z ∉ es := by
      intro hzu
      have hz_pos_v : (s.elemPos.getD z (0, 0)).1 = v := by
        obtain ⟨iv, hiv, hg⟩ := List.getElem_of_mem hzv
        have := (hmicro v hv).2.2 iv hiv; rw [hg] at this; simp [Array.getD_eq_getD_getElem?, this]
      have hz_pos_u : (s.elemPos.getD z (0, 0)).1 = u := by
        obtain ⟨iu, hiu, hg⟩ := List.getElem_of_mem hzu
        have := (hmicro u hu_lt).2.2 iu hiu; rw [hg] at this; simp [Array.getD_eq_getD_getElem?,
          this]
      exact hvu (hz_pos_v.symm.trans hz_pos_u)
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hes_nd hx_u
    have h2' : es' = pre ++ [x, newId] ++ suf := h2
    rw [h2'] at hzes'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hzes'
    rcases hzes' with (h | (h | h)) | h
    · exact hnot_es (by rw [h1]; simp [h])
    · exact hnot_es (by rw [h1]; simp [h])
    · exact hnew_not (h ▸ hzv_to)
    · exact hnot_es (by rw [h1]; simp [h])
  -- `maxTree` update: erase `(oldSz, m)`, insert `(oldSz + 1, m)`!
  have he1 := MaxAvl.erase_spec (oldSz, m) hmt_val
  rcases hmt1_eq : s.maxTree.erase (oldSz, m) with ⟨mt1, st1⟩
  rw [hmt1_eq] at he1; dsimp only at he1
  rcases he1 with ⟨hmt1_val, hmt1_hi, _, hmt1_mem, hst1⟩
  have hi2 := MaxAvl.insert_spec (oldSz + 1, m) hmt1_val
  rcases hmt2_eq : mt1.insert (oldSz + 1, m) with ⟨mt2, st2⟩
  rw [hmt2_eq] at hi2; dsimp only at hi2
  rcases hi2 with ⟨hmt2_val, _, _, hmt2_mem, hst2⟩
  set macroSize' := s.macroSize.set! m (oldSz + 1)
  have hms'_get : ∀ k < s.macroMicros.size,
      macroSize'.getD k 0 = if k = m then oldSz + 1 else s.macroSize.getD k 0 := by
    intro k hk
    have hkm : k < s.macroSize.size := hms_sz ▸ hk
    have hmm : m < s.macroSize.size := hms_sz ▸ hm_lt
    simp only [macroSize', Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hkeq : k = m
    · subst hkeq; simp [hmm]
    · have hne : m ≠ k := Ne.symm hkeq
      simp [hkeq, hne]
  have hmt2_sync : ∀ e, e ∈ mt2.toList ↔
      ∃ k < s.macroMicros.size, e = (macroSize'.getD k 0, k) := by
    intro e
    rw [hmt2_mem, hmt1_mem, hmt_mem]
    constructor
    · rintro (rfl | ⟨hne, ⟨k, hk, rfl⟩⟩)
      · exact ⟨m, hm_lt, by rw [hms'_get m hm_lt]; simp⟩
      · have hkm : k ≠ m := fun heq => by subst heq; exact hne rfl
        exact ⟨k, hk, by rw [hms'_get k hk]; simp [hkm]⟩
    · rintro ⟨k, hk, rfl⟩
      rw [hms'_get k hk]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp only [hkm, ↓reduceIte]
        exact Or.inr ⟨fun heq => hkm (Prod.mk.inj heq).2, ⟨k, hk, rfl⟩⟩
  -- Pebble-game potential witness for `macroSize'`: same `base`, `sum` increases by `+1`!
  have hpeb' : ∃ base : ℕ → ℕ,
      (∀ k < s.macroMicros.size, base k ≤ macroSize'.getD k 0) ∧
      ((List.range s.macroMicros.size).map fun k => macroSize'.getD k 0 - base k).sum =
        s.pendingAdds + 1 ∧
      pebblePot H ((List.range s.macroMicros.size).map base) ≤ 2 + 86 * (s.rounds : ℝ) := by
    rcases hpeb with ⟨base, hble, hsum, hpot⟩
    refine ⟨base, fun k hk => ?_, ?_, hpot⟩
    · rw [hms'_get k hk]; split_ifs with hkm
      · subst hkm; have := hble k hm_lt; omega
      · exact hble k hk
    · have hcongr : ((List.range s.macroMicros.size).map fun k => macroSize'.getD k 0 - base k) =
          (List.range s.macroMicros.size).map fun k =>
            if k = m then (s.macroSize.getD k 0 - base k) + 1
            else s.macroSize.getD k 0 - base k := by
        apply List.map_congr_left
        intro k hk; rw [List.mem_range] at hk
        rw [hms'_get k hk]
        by_cases hkm : k = m
        · subst hkm; have := hble k hk; simp only [↓reduceIte]; omega
        · simp [hkm]
      rw [hcongr, sum_range_update_add hm_lt, hsum]
  -- Helper: `Nodup` of `insertAfterList x newId s.toList`!
  have hto'_nd : (PPNode.insertAfterList x newId s.toList).Nodup := by
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hto_nd hx
    rw [h2]; rw [h1] at hto_nd
    have hnp : newId ∉ pre := fun hm => hnew_not (by rw [h1]; simp [hm])
    have hnx : newId ≠ x := fun heq => hnew_not (by rw [h1]; simp [heq])
    have hns : newId ∉ suf := fun hm => hnew_not (by rw [h1]; simp [hm])
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true] at hto_nd ⊢
    refine ⟨⟨hto_nd.1.1, ⟨⟨Ne.symm hnx, hto_nd.1.2.1⟩, fun a ha b hb => ?_⟩⟩, hto_nd.2.1,
      fun a ha b hb => ?_⟩
    · rcases hb with rfl | rfl
      · exact hto_nd.1.2.2 a ha b rfl
      · intro heq; exact hnp (heq ▸ ha)
    · rcases ha with hpre | (ha | ha)
      · exact hto_nd.2.2 a (Or.inl hpre) b hb
      · exact hto_nd.2.2 a (Or.inr ha) b hb
      · intro heq; rw [← ha, heq] at hns; exact hns hb
  have hto'_len : (PPNode.insertAfterList x newId s.toList).length = s.toList.length + 1 := by
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hto_nd hx
    rw [h2, h1]; simp; omega
  have hto'_mem : ∀ z, z ∈ PPNode.insertAfterList x newId s.toList ↔ z = newId ∨ z ∈ s.toList := by
    intro z
    obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hto_nd hx
    rw [h2, h1]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  -- Unfold `insertElem` and branch on whether `es'.length == 2 * H`!
  rw [insertElem_eq]
  dsimp only
  rw [hu_eq, hm_eq, hmt1_eq, hmt2_eq]
  dsimp only
  have hes'_eq : PPNode.insertAfterList x newId (s.microElems.getD u []) = es' := rfl
  rw [hes'_eq]
  by_cases hsplit : (es'.length == 2 * H) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hsplit h]
    dsimp only
    have hlen_2H : es'.length = 2 * H := beq_iff_eq.mp hsplit
    set uL := es'.take H
    set uR := es'.drop H
    set newU := s.microElems.size
    set microElems' := (s.microElems.set! u uL).push uR
    set elemPos1 := PPNode.setBucketPos s.elemPos u uL
    set elemPos2 := PPNode.setBucketPos elemPos1 newU uR
    set ms := s.macroMicros.getD m []
    set ms' := PPNode.insertAfterList u newU ms
    set macroMicros' := s.macroMicros.set! m ms'
    set microPos1 := s.microPos.push (m, 0)
    set microPos2 := PPNode.setBucketPos microPos1 m ms'
    have huL_len : uL.length = H := by simp [uL, hlen_2H]; omega
    have huR_len : uR.length = H := by simp [uR, hlen_2H]; omega
    have huLR_app : uL ++ uR = es' := List.take_append_drop H es'
    have huLR_nd : uL.Nodup ∧ uR.Nodup ∧ ∀ a ∈ uL, a ∉ uR := by
      have h' := huLR_app ▸ hes'_nd
      rw [List.nodup_append] at h'
      exact ⟨h'.1, h'.2.1, fun a ha hr => h'.2.2 a ha a hr rfl⟩
    have hms_nd : ms.Nodup := (List.nodup_flatMap.mp hall_nd).1 m hm_pp
    have hnewU_not : newU ∉ s.allMicros := fun hm =>
      Nat.lt_irrefl newU ((hall_mem newU).mp hm)
    have hnewU_not_ms : newU ∉ ms := fun hm => hnewU_not (List.mem_flatMap.mpr ⟨m, hm_pp, hm⟩)
    have hms'_len : ms'.length = ms.length + 1 := by
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newU) hms_nd hu_m
      have h2' : ms' = pre ++ [u, newU] ++ suf := h2
      rw [h2', h1]; simp; omega
    have hms'_nd : ms'.Nodup := by
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newU) hms_nd hu_m
      have h2' : ms' = pre ++ [u, newU] ++ suf := h2
      rw [h2']; rw [h1] at hms_nd
      have hnp : newU ∉ pre := fun hm => hnewU_not_ms (by rw [h1]; simp [hm])
      have hnu : newU ≠ u := fun heq => hnewU_not_ms (by rw [h1]; simp [heq])
      have hns : newU ∉ suf := fun hm => hnewU_not_ms (by rw [h1]; simp [hm])
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true] at hms_nd ⊢
      refine ⟨⟨hms_nd.1.1, ⟨⟨Ne.symm hnu, hms_nd.1.2.1⟩, fun a ha b hb => ?_⟩⟩, hms_nd.2.1,
        fun a ha b hb => ?_⟩
      · rcases hb with rfl | rfl
        · exact hms_nd.1.2.2 a ha b rfl
        · intro heq; exact hnp (heq ▸ ha)
      · rcases ha with hpre | (ha | ha)
        · exact hms_nd.2.2 a (Or.inl hpre) b hb
        · exact hms_nd.2.2 a (Or.inr ha) b hb
        · intro heq; rw [← ha, heq] at hns; exact hns hb
    have hmacroM'_get : ∀ k < s.macroMicros.size,
        macroMicros'.getD k [] = if k = m then ms' else s.macroMicros.getD k [] := by
      intro k hk
      simp only [macroMicros', Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hkm : k = m
      · subst hkm; simp [hm_lt]
      · simp [hkm, Ne.symm hkm]
    have hmicroE'_get : ∀ v < newU + 1,
        microElems'.getD v [] =
          if v = newU then uR else if v = u then uL else s.microElems.getD v [] := by
      intro v hv
      by_cases hvN : v = newU
      · subst hvN
        simp only [microElems', newU, Array.getD_eq_getD_getElem?, Array.getElem?_push,
          Array.size_set!, ↓reduceIte, Option.getD_some]
      · simp only [hvN, ↓reduceIte]
        have hne_sz : v ≠ s.microElems.size := hvN
        simp only [microElems', Array.getD_eq_getD_getElem?, Array.getElem?_push,
          Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
        simp only [hne_sz, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu
          have hul : v < s.microElems.size := hu_lt
          simp [hul]
        · simp [hvu, Ne.symm hvu]
    have hall'_eq : (s.pp.tree.toList.flatMap fun k => macroMicros'.getD k []) =
        PPNode.insertAfterList u newU s.allMicros := by
      apply insertAfterList_flatMap_unique hall_nd hm_pp hu_m
      · rw [hmacroM'_get m hm_lt]; simp only [↓reduceIte]; rfl
      · intro k hk hkm; rw [hmacroM'_get k ((hpp_mem k).mp hk)]; simp [hkm]
    have hall'_nd : (PPNode.insertAfterList u newU s.allMicros).Nodup := by
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hall_nd hu_all
      rw [h2]; rw [h1] at hall_nd
      have hnp : newU ∉ pre := fun hm => hnewU_not (by rw [h1]; simp [hm])
      have hnu : newU ≠ u := fun heq => hnewU_not (by rw [h1]; simp [heq])
      have hns : newU ∉ suf := fun hm => hnewU_not (by rw [h1]; simp [hm])
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true] at hall_nd ⊢
      refine ⟨⟨hall_nd.1.1, ⟨⟨Ne.symm hnu, hall_nd.1.2.1⟩, fun a ha b hb => ?_⟩⟩, hall_nd.2.1,
        fun a ha b hb => ?_⟩
      · rcases hb with rfl | rfl
        · exact hall_nd.1.2.2 a ha b rfl
        · intro heq; exact hnp (heq ▸ ha)
      · rcases ha with hpre | (ha | ha)
        · exact hall_nd.2.2 a (Or.inl hpre) b hb
        · exact hall_nd.2.2 a (Or.inr ha) b hb
        · intro heq; rw [← ha, heq] at hns; exact hns hb
    have hall'_mem : ∀ v, v ∈ PPNode.insertAfterList u newU s.allMicros ↔ v < newU + 1 := by
      intro v
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hall_nd hu_all
      rw [h2]
      have hmem_v : v ∈ s.allMicros ↔ v < newU := hall_mem v
      rw [h1] at hmem_v
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_v ⊢
      constructor
      · rintro ((h | (rfl | rfl)) | h)
        · exact Nat.lt_succ_of_lt (hmem_v.mp (Or.inl (Or.inl h)))
        · exact Nat.lt_succ_of_lt (hmem_v.mp (Or.inl (Or.inr rfl)))
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hmem_v.mp (Or.inr h))
      · intro hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · rcases hmem_v.mpr hlt with (h | rfl) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr h
        · exact Or.inl (Or.inr (Or.inr rfl))
    have hto'_eq : (s.pp.tree.toList.flatMap fun k => macroMicros'.getD k []).flatMap
        (fun v => microElems'.getD v []) = PPNode.insertAfterList x newId s.toList := by
      rw [hall'_eq]
      obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem hall_nd hu_all
      rw [h2]
      have hpre_eq : pre.flatMap (fun v => microElems'.getD v []) =
          pre.flatMap (fun v => s.microElems.getD v []) := by
        apply List.flatMap_congr; intro v hv
        have hv_all : v ∈ s.allMicros := by rw [h1]; simp [hv]
        have hv_lt : v < newU := (hall_mem v).mp hv_all
        have hvu : v ≠ u := by
          rw [h1, List.nodup_append, List.nodup_append] at hall_nd
          intro heq; subst heq; exact hall_nd.1.2.2 v hv v List.mem_cons_self rfl
        rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hv_lt, hvu]
      have hsuf_eq : suf.flatMap (fun v => microElems'.getD v []) =
          suf.flatMap (fun v => s.microElems.getD v []) := by
        apply List.flatMap_congr; intro v hv
        have hv_all : v ∈ s.allMicros := by rw [h1]; simp [hv]
        have hv_lt : v < newU := (hall_mem v).mp hv_all
        have hvu : v ≠ u := by
          rw [h1, List.nodup_append, List.nodup_append] at hall_nd
          intro heq; subst heq
          exact hall_nd.2.2 v (List.mem_append_right _ List.mem_cons_self) v hv rfl
        rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hv_lt, hvu]
      have hu_get : microElems'.getD u [] = uL := by
        rw [hmicroE'_get u (by omega)]; simp [Nat.ne_of_lt hu_lt]
      have hnewU_get : microElems'.getD newU [] = uR := by
        rw [hmicroE'_get newU (by omega)]; simp
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hpre_eq, hsuf_eq, hu_get, hnewU_get, List.append_assoc]
      have h1' : s.toList =
          pre.flatMap (fun v => s.microElems.getD v []) ++ es ++
            suf.flatMap (fun v => s.microElems.getD v []) := by
        simp [toList_eq, h1, es]
      rw [← List.append_assoc uL, huLR_app]
      have hx_not_pre : x ∉ pre.flatMap (fun v => s.microElems.getD v []) := by
        intro hm
        have hnd1 : (pre.flatMap (fun v => s.microElems.getD v []) ++ es ++
            suf.flatMap (fun v => s.microElems.getD v [])).Nodup := h1' ▸ hto_nd
        rw [List.nodup_append, List.nodup_append] at hnd1
        exact hnd1.1.2.2 x hm x hx_u rfl
      have hpush : ∀ (l1 l2 : List ℕ), x ∉ l1 →
          PPNode.insertAfterList x newId (l1 ++ l2) = l1 ++ PPNode.insertAfterList x newId l2 := by
        intro l1 l2 hnot
        induction l1 with
        | nil => rfl
        | cons b bs ih1 =>
          have hbx : b ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
          simp only [List.cons_append, PPNode.insertAfterList_cons, hbx, ↓reduceIte,
            ih1 (fun hm => hnot (List.mem_cons_of_mem _ hm))]
      rw [h1', List.append_assoc, hpush _ _ hx_not_pre]
      congr 1
      obtain ⟨p1, s1, he1', he2'⟩ := PPNode.insertAfterList_eq_of_mem (newId := newId) hes_nd hx_u
      have he2'' : es' = p1 ++ [x, newId] ++ s1 := he2'
      have hnd_er : (es ++ suf.flatMap (fun v => s.microElems.getD v [])).Nodup := by
        have hnd0 : (pre.flatMap (fun v => s.microElems.getD v []) ++ es ++
            suf.flatMap (fun v => s.microElems.getD v [])).Nodup := h1' ▸ hto_nd
        rw [List.append_assoc] at hnd0
        exact (List.nodup_append.mp hnd0).2.1
      rw [he1', List.append_assoc, List.append_assoc] at hnd_er
      have hnot_p1 : x ∉ p1 := by
        rw [List.nodup_append] at hnd_er
        intro hm; exact hnd_er.2.2 x hm x (List.mem_cons_self) rfl
      rw [he2'']
      conv_rhs => rw [he1', List.append_assoc, List.append_assoc, hpush _ _ hnot_p1]
      simp only [PPNode.insertAfterList_cons, ↓reduceIte, List.append_assoc, List.cons_append]
    have hepos2_sz : elemPos2.size = s.elemPos.size := by
      simp [elemPos2, elemPos1, PPNode.setBucketPos_size]
    have hmpos2_sz : microPos2.size = microElems'.size := by
      simp [microPos2, microPos1, microElems', PPNode.setBucketPos_size, hmp_sz, newU]
    have hmacroM'_sz : macroMicros'.size = s.macroMicros.size := by simp [macroMicros']
    have hmacroS'_sz : macroSize'.size = s.macroMicros.size := by simp [macroSize', hms_sz]
    have hmicroE'_sz : microElems'.size = newU + 1 := by simp [microElems', newU]
    set s' : FixedOM H := {
      pp := s.pp
      macroMicros := macroMicros'
      macroSize := macroSize'
      microElems := microElems'
      elemPos := elemPos2
      microPos := microPos2
      maxTree := mt2
      total := s.total + 1
      rounds := s.rounds
      pendingAdds := s.pendingAdds + 1 }
    have hall_s' : s'.allMicros = PPNode.insertAfterList u newU s.allMicros := hall'_eq
    have hto_s' : s'.toList = PPNode.insertAfterList x newId s.toList := hto'_eq
    change s'.MidInv ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
      s'.total = s.total + 1 ∧ s'.elemPos.size = s.elemPos.size ∧
      2 * es'.length + 2 * ms'.length + st1 + st2 + 20 ≤ 58 * H + 30
    refine ⟨⟨⟨hH, hpp, by dsimp [s']; rw [hpp_sz, hmacroM'_sz],
        by dsimp [s']; rw [hmacroS'_sz, hmacroM'_sz], hmpos2_sz,
        fun k => by dsimp [s']; rw [hmacroM'_sz]; exact hpp_mem k,
        hall_s'.symm ▸ hall'_nd,
        fun v => by dsimp [s']; rw [hall_s', hmicroE'_sz]; exact hall'_mem v,
        ?_, hto_s'.symm ▸ hto'_nd,
        by dsimp [s']; rw [hto_s', hto'_len, htot], by dsimp [s']; omega, by dsimp [s']; omega,
        fun z hz => by
          dsimp [s']; rw [hepos2_sz]
          rw [hto_s'] at hz
          rcases (hto'_mem z).mp hz with rfl | hz0
          · exact hnew_sz
          · exact hesz z hz0,
        ?_, hmt2_val, fun e => by dsimp [s']; rw [hmacroM'_sz]; exact hmt2_sync e⟩,
        by dsimp [s']; omega, by dsimp [s']; omega,
        by dsimp [s']; split_ifs at hph ⊢ <;> omega,
        by dsimp [s']; rw [hmacroM'_sz]; exact hpeb'⟩,
      hto_s', rfl, hepos2_sz, by omega⟩
    · -- Macro invariant on `k < s'.macroMicros.size`:
      intro k hk
      have hk' : k < s.macroMicros.size := by simpa [s', hmacroM'_sz] using hk
      dsimp only [s']
      rw [hmacroM'_get k hk', hms'_get k hk']
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte]
        have hms'_ne : ms' ≠ [] := by
          intro h0; have := congrArg List.length h0; simp [hms'_len] at this
        have hms'_sz : ∀ j (hj : j < ms'.length), ms'[j] < microPos1.size := by
          intro j hj
          have hm1 : ms'[j] ∈ PPNode.insertAfterList u newU s.allMicros := by
            rw [← hall'_eq]
            exact List.mem_flatMap.mpr ⟨k, hm_pp,
              by rw [hmacroM'_get k hm_lt]; simp [List.getElem_mem hj]⟩
          have hlt := (hall'_mem _).mp hm1
          simp only [microPos1, Array.size_push, hmp_sz, newU]; omega
        refine ⟨hms'_ne, fun j hj => PPNode.setBucketPos_get_of_mem microPos1 k ms' hms'_nd hj
            (hms'_sz j hj), ?_, ?_⟩
        · -- `oldSz + 1 = (ms'.map fun v => (microElems'.getD v []).length).sum`!
          obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newU) hms_nd hu_m
          have h2' : ms' = pre ++ [u, newU] ++ suf := h2
          have hms_sum := (hmacro k hm_lt).2.2.1
          have hpre_l : pre.map (fun v => (microElems'.getD v []).length) =
              pre.map (fun v => (s.microElems.getD v []).length) := by
            apply List.map_congr_left; intro v hv
            have hv_lt : v < newU := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, by
              change v ∈ ms; rw [h1]; simp [hv]⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq; exact hms_nd.1.2.2 v hv v List.mem_cons_self rfl
            rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hv_lt, hvu]
          have hsuf_l : suf.map (fun v => (microElems'.getD v []).length) =
              suf.map (fun v => (s.microElems.getD v []).length) := by
            apply List.map_congr_left; intro v hv
            have hv_lt : v < newU := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, by
              change v ∈ ms; rw [h1]; simp [hv]⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq
              exact hms_nd.2.2 v (List.mem_append_right _ List.mem_cons_self) v hv rfl
            rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hv_lt, hvu]
          rw [h2']
          simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero, hpre_l, hsuf_l]
          rw [hmicroE'_get u (by omega), hmicroE'_get newU (by omega)]
          simp only [Nat.ne_of_lt hu_lt, ↓reduceIte, huL_len, huR_len]
          have h1' : s.macroMicros.getD k [] = pre ++ [u] ++ suf := h1
          rw [h1'] at hms_sum
          simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero] at hms_sum
          change oldSz + 1 = _
          have h_es_len : (s.microElems.getD u []).length = es.length := rfl
          omega
        · -- `2 ≤ ms'.length → ∀ v ∈ ms', H ≤ (microElems'.getD v []).length`!
          intro _ v hv
          obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newU) hms_nd hu_m
          have h2' : ms' = pre ++ [u, newU] ++ suf := h2
          rw [h2'] at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with (hv' | (rfl | rfl)) | hv'
          · have hv_m : v ∈ ms := by rw [h1]; simp [hv']
            have hms2 : 2 ≤ ms.length := by
              rw [h1]; simp only [List.length_append, List.length_cons, List.length_nil]
              have : 1 ≤ pre.length := List.length_pos_of_mem hv'
              omega
            have hv_lt : v < newU := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, hv_m⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq; exact hms_nd.1.2.2 v hv' v List.mem_cons_self rfl
            rw [hmicroE'_get v (by omega)]; simp only [Nat.ne_of_lt hv_lt, hvu, ↓reduceIte]
            exact (hmacro k hm_lt).2.2.2 hms2 v hv_m
          · rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hu_lt, huL_len]
          · rw [hmicroE'_get newU (by omega)]; simp [huR_len]
          · have hv_m : v ∈ ms := by rw [h1]; simp [hv']
            have hms2 : 2 ≤ ms.length := by
              rw [h1]; simp only [List.length_append, List.length_cons, List.length_nil]
              have : 1 ≤ suf.length := List.length_pos_of_mem hv'
              omega
            have hv_lt : v < newU := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, hv_m⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq
              exact hms_nd.2.2 v (List.mem_append_right _ List.mem_cons_self) v hv' rfl
            rw [hmicroE'_get v (by omega)]; simp only [Nat.ne_of_lt hv_lt, hvu, ↓reduceIte]
            exact (hmacro k hm_lt).2.2.2 hms2 v hv_m
      · simp only [hkm, ↓reduceIte]
        obtain ⟨hne, hpos_k, hsum_k, hge_k⟩ := hmacro k hk'
        have hdisj_km : ∀ v ∈ s.macroMicros.getD k [], v ∉ ms' ∧ v < newU ∧ v ≠ u := by
          intro v hv
          have hv_all : v ∈ s.allMicros := List.mem_flatMap.mpr ⟨k, (hpp_mem k).mpr hk', hv⟩
          have hv_lt := (hall_mem v).mp hv_all
          have hv_not_m : v ∉ ms := by
            intro hvm
            have hpk : (s.microPos.getD v (0, 0)).1 = k := by
              obtain ⟨ik, hik, hg⟩ := List.getElem_of_mem hv
              have := hpos_k ik hik; rw [hg] at this; simp [Array.getD_eq_getD_getElem?, this]
            have hpm : (s.microPos.getD v (0, 0)).1 = m := by
              obtain ⟨im, him, hg⟩ := List.getElem_of_mem hvm
              have := (hmacro m hm_lt).2.1 im him; rw [hg] at this
              simp [Array.getD_eq_getD_getElem?, this]
            exact hkm (hpk.symm.trans hpm)
          have hvu : v ≠ u := fun heq => hv_not_m (heq ▸ hu_m)
          refine ⟨?_, hv_lt, hvu⟩
          obtain ⟨pre, suf, h1, h2⟩ := PPNode.insertAfterList_eq_of_mem (newId := newU) hms_nd hu_m
          have h2' : ms' = pre ++ [u, newU] ++ suf := h2
          rw [h2']; intro hvm'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvm'
          rcases hvm' with (h | (h | h)) | h
          · exact hv_not_m (by rw [h1]; simp [h])
          · exact hv_not_m (by rw [h1]; simp [h])
          · exact Nat.ne_of_lt hv_lt h
          · exact hv_not_m (by rw [h1]; simp [h])
        refine ⟨hne, fun j hj => ?_, ?_, fun h2 v hv => ?_⟩
        · obtain ⟨hnot_ms', hv_lt, _⟩ := hdisj_km _ (List.getElem_mem hj)
          rw [PPNode.setBucketPos_get_of_notMem _ _ _ hnot_ms']
          have hne_sz : (s.macroMicros.getD k [])[j] ≠ s.microPos.size := by
            rw [hmp_sz]; exact Nat.ne_of_lt hv_lt
          simp only [microPos1, Array.getElem?_push, hne_sz, ↓reduceIte]
          exact hpos_k j hj
        · rw [hsum_k]; congr 1
          apply List.map_congr_left; intro v hv
          obtain ⟨_, hv_lt, hvu⟩ := hdisj_km v hv
          rw [hmicroE'_get v (by omega)]; simp [Nat.ne_of_lt hv_lt, hvu]
        · obtain ⟨_, hv_lt, hvu⟩ := hdisj_km v hv
          rw [hmicroE'_get v (by omega)]; simp only [Nat.ne_of_lt hv_lt, hvu, ↓reduceIte]
          exact hge_k h2 v hv
    · -- Micro invariant on `v < microElems'.size`:
      intro v hv
      have hv' : v < newU + 1 := by simpa [s', hmicroE'_sz] using hv
      dsimp only [s']
      rw [hmicroE'_get v hv']
      by_cases hvN : v = newU
      · subst hvN
        simp only [↓reduceIte]
        refine ⟨by omega, by omega, fun j hj =>
          PPNode.setBucketPos_get_of_mem elemPos1 newU uR huLR_nd.2.1 hj (by
            simp only [elemPos1, PPNode.setBucketPos_size]
            exact hes'_sz _ (huLR_app ▸ List.mem_append_right uL (List.getElem_mem hj)))⟩
      · simp only [hvN, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          refine ⟨by omega, by omega, fun j hj => ?_⟩
          have hnot_R : uL[j] ∉ uR := huLR_nd.2.2 _ (List.getElem_mem hj)
          rw [PPNode.setBucketPos_get_of_notMem _ _ _ hnot_R]
          exact PPNode.setBucketPos_get_of_mem s.elemPos v uL huLR_nd.1 hj
            (hes'_sz _ (huLR_app ▸ List.mem_append_left uR (List.getElem_mem hj)))
        · simp only [hvu, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := hmicro v (by omega)
          refine ⟨h1, h2, fun j hj => ?_⟩
          have hnot_es' : (s.microElems.getD v [])[j] ∉ es' :=
            hdisj_u v (by omega) hvu _ (List.getElem_mem hj)
          have hnot_L : (s.microElems.getD v [])[j] ∉ uL := fun hm =>
            hnot_es' (huLR_app ▸ List.mem_append_left uR hm)
          have hnot_R : (s.microElems.getD v [])[j] ∉ uR := fun hm =>
            hnot_es' (huLR_app ▸ List.mem_append_right uL hm)
          rw [PPNode.setBucketPos_get_of_notMem _ _ _ hnot_R,
            PPNode.setBucketPos_get_of_notMem _ _ _ hnot_L]
          exact h3 j hj
  · -- No micro-split (`es'.length < 2 * H`)!
    rw [ite_eq_right_iff.mpr fun h => absurd h hsplit]
    dsimp only
    have hlen_lt : es'.length < 2 * H := by
      have hne : es'.length ≠ 2 * H := fun heq => hsplit (beq_iff_eq.mpr heq)
      have h_es_lt : es.length < 2 * H := (hmicro u hu_lt).2.1
      omega
    set microElems' := s.microElems.set! u es'
    set elemPos' := PPNode.setBucketPos s.elemPos u es'
    have hmicroE'_get : ∀ v < s.microElems.size,
        microElems'.getD v [] = if v = u then es' else s.microElems.getD v [] := by
      intro v hv
      simp only [microElems', Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      by_cases hvu : v = u
      · subst hvu; simp [hu_lt]
      · simp [hvu, Ne.symm hvu]
    have hto'_eq : s.allMicros.flatMap (fun v => microElems'.getD v []) =
        PPNode.insertAfterList x newId s.toList := by
      apply insertAfterList_flatMap_unique hto_nd hu_all hx_u
      · rw [hmicroE'_get u hu_lt]; simp only [↓reduceIte]; rfl
      · intro v hv hvu; rw [hmicroE'_get v ((hall_mem v).mp hv)]; simp [hvu]
    have hepos'_sz : elemPos'.size = s.elemPos.size := PPNode.setBucketPos_size _ _ _
    have hmacroS'_sz : macroSize'.size = s.macroMicros.size := by simp [macroSize', hms_sz]
    have hmicroE'_sz : microElems'.size = s.microElems.size := by simp [microElems']
    set s' : FixedOM H := {
      pp := s.pp
      macroMicros := s.macroMicros
      macroSize := macroSize'
      microElems := microElems'
      elemPos := elemPos'
      microPos := s.microPos
      maxTree := mt2
      total := s.total + 1
      rounds := s.rounds
      pendingAdds := s.pendingAdds + 1 }
    have hall_s' : s'.allMicros = s.allMicros := rfl
    have hto_s' : s'.toList = PPNode.insertAfterList x newId s.toList := hto'_eq
    change s'.MidInv ∧ s'.toList = PPNode.insertAfterList x newId s.toList ∧
      s'.total = s.total + 1 ∧ s'.elemPos.size = s.elemPos.size ∧
      2 * es'.length + st1 + st2 + 12 ≤ 58 * H + 30
    refine ⟨⟨⟨hH, hpp, hpp_sz, hmacroS'_sz, by dsimp [s']; rw [hmicroE'_sz, hmp_sz],
        hpp_mem, hall_nd, fun v => by dsimp [s']; rw [hall_s', hmicroE'_sz]; exact hall_mem v,
        ?_, hto_s'.symm ▸ hto'_nd,
        by dsimp [s']; rw [hto_s', hto'_len, htot], by dsimp [s']; omega, by dsimp [s']; omega,
        fun z hz => by
          dsimp [s']; rw [hepos'_sz]
          rw [hto_s'] at hz
          rcases (hto'_mem z).mp hz with rfl | hz0
          · exact hnew_sz
          · exact hesz z hz0,
        ?_, hmt2_val, hmt2_sync⟩,
        by dsimp [s']; omega, by dsimp [s']; omega,
        by dsimp [s']; split_ifs at hph ⊢ <;> omega, hpeb'⟩,
      hto_s', rfl, hepos'_sz, by omega⟩
    · -- Macro invariant on `k < s.macroMicros.size`:
      intro k hk
      obtain ⟨hne, hpos_k, hsum_k, hge_k⟩ := hmacro k hk
      dsimp only [s']
      rw [hms'_get k hk]
      refine ⟨hne, hpos_k, ?_, fun h2 v hv => ?_⟩
      · by_cases hkm : k = m
        · subst hkm
          simp only [↓reduceIte]
          have hms_nd : (s.macroMicros.getD k []).Nodup := (List.nodup_flatMap.mp hall_nd).1 k hm_pp
          obtain ⟨pre, suf, h1, _⟩ := PPNode.insertAfterList_eq_of_mem (newId := 0) hms_nd hu_m
          rw [h1] at hsum_k ⊢
          have hpre_l : pre.map (fun v => (microElems'.getD v []).length) =
              pre.map (fun v => (s.microElems.getD v []).length) := by
            apply List.map_congr_left; intro v hv
            have hv_lt := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, by rw [h1]; simp [hv]⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq; exact hms_nd.1.2.2 v hv v List.mem_cons_self rfl
            rw [hmicroE'_get v hv_lt]; simp [hvu]
          have hsuf_l : suf.map (fun v => (microElems'.getD v []).length) =
              suf.map (fun v => (s.microElems.getD v []).length) := by
            apply List.map_congr_left; intro v hv
            have hv_lt := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, hm_pp, by rw [h1]; simp [hv]⟩)
            have hvu : v ≠ u := by
              rw [h1, List.nodup_append, List.nodup_append] at hms_nd
              intro heq; subst heq
              exact hms_nd.2.2 v (List.mem_append_right _ List.mem_cons_self) v hv rfl
            rw [hmicroE'_get v hv_lt]; simp [hvu]
          simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero, hpre_l, hsuf_l] at hsum_k ⊢
          rw [hmicroE'_get u hu_lt]; simp only [↓reduceIte, hes'_len]
          change oldSz + 1 = _
          have h_es_len : (s.microElems.getD u []).length = es.length := rfl
          omega
        · simp only [hkm, ↓reduceIte]
          rw [hsum_k]; congr 1
          apply List.map_congr_left; intro v hv
          have hv_lt := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, (hpp_mem k).mpr hk, hv⟩)
          have hvu : v ≠ u := by
            intro heq; subst heq
            have hpk : (s.microPos.getD v (0, 0)).1 = k := by
              obtain ⟨ik, hik, hg⟩ := List.getElem_of_mem hv
              have h1 := hpos_k ik hik; rw [hg] at h1
              exact congrArg Prod.fst (array_getD_eq_of_getElem?_some h1)
            exact hkm (hpk.symm.trans hm_eq)
          rw [hmicroE'_get v hv_lt]; simp [hvu]
      · have hv_lt := (hall_mem v).mp (List.mem_flatMap.mpr ⟨k, (hpp_mem k).mpr hk, hv⟩)
        rw [hmicroE'_get v hv_lt]
        have hprev := hge_k h2 v hv
        by_cases hvu : v = u
        · rw [ite_eq_left_iff.mpr fun h => absurd hvu h]
          subst hvu
          have h_es_len : (s.microElems.getD v []).length = es.length := rfl
          omega
        · rw [ite_eq_right_iff.mpr fun h => absurd h hvu]
          exact hprev
    · -- Micro invariant on `v < microElems'.size`:
      intro v hv
      have hv' : v < s.microElems.size := by simpa [s', hmicroE'_sz] using hv
      dsimp only [s']
      rw [hmicroE'_get v hv']
      by_cases hvu : v = u
      · subst hvu; simp only [↓reduceIte]
        refine ⟨by omega, hlen_lt, fun j hj =>
          PPNode.setBucketPos_get_of_mem s.elemPos v es' hes'_nd hj
            (hes'_sz _ (List.getElem_mem hj))⟩
      · simp only [hvu, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hmicro v hv'
        refine ⟨h1, h2, fun j hj => ?_⟩
        rw [PPNode.setBucketPos_get_of_notMem _ _ _ (hdisj_u v hv' hvu _ (List.getElem_mem hj))]
        exact h3 j hj

/-! ### Phase 2 Proof: `maintainMacro_spec` and Master `insertAfter_spec` -/

lemma maintainMacro_spec {H : ℕ} {s : FixedOM H} (h : s.MidInv) :
    let (s', st) := s.maintainMacro
    s'.Inv ∧
    s'.toList = s.toList ∧
    s'.total = s.total ∧
    s'.elemPos.size = s.elemPos.size ∧
    st ≤ 942 * H + 2970 := by
  have hmc := h.1.macroCount_le_total
  have hmt_h := h.1.maxTree_height_le
  rcases h with ⟨hc, hp_pos, hrp, hph, hpeb⟩
  have hp_le : s.pendingAdds ≤ H + 1 := by
    have := hc.2.1.1; split_ifs at hph <;> omega
  rw [maintainMacro_eq]
  dsimp only
  by_cases hpos_ph : s.pp.phase > 0
  · -- Phase > 0: advance `PingPongState` by 1 depth!
    rw [ite_eq_left_iff.mpr fun h => absurd hpos_ph h]
    dsimp only
    have hst := PingPongState.stepRebalance_spec hc.2.1
    rcases hr : s.pp.stepRebalance with ⟨pp', st⟩
    rw [hr] at hst; dsimp only at hst ⊢
    rcases hst with ⟨hpp', hpp_list, _, hpp_pos_sz, hpp_ph, hst_le⟩
    rcases hc with ⟨hH, hpp, hpp_sz, hms_sz, hmp_sz, hpp_mem, hall_nd, hall_mem, hmacro,
      hto_nd, htot, htot_pos, htot_le, hesz, hmicro, hmt_val, hmt_mem⟩
    have hph_ne0 : s.pp.phase ≠ 0 := by omega
    simp only [hph_ne0, ↓reduceIte] at hph
    have hph_new : if pp'.phase = 0 then s.pendingAdds ≤ H else s.pendingAdds + 1 = pp'.phase := by
      rw [hpp_ph]; simp only [hph_ne0, false_or]
      by_cases hge : s.pp.phase ≥ H
      · rw [ite_eq_left_iff.mpr fun h => absurd hge h]
        have := hpp.1
        simp only [↓reduceIte]; omega
      · rw [ite_eq_right_iff.mpr fun h => absurd h hge]
        have hne : s.pp.phase + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; omega
    have hlt_tot : s.rounds + s.pendingAdds < s.total := by omega
    exact ⟨⟨⟨hH, hpp', by rw [hpp_pos_sz, hpp_sz], hms_sz, hmp_sz,
        fun m => by rw [hpp_list]; exact hpp_mem m,
        by simpa [allMicros_eq, hpp_list] using hall_nd,
        fun u => by simpa [allMicros_eq, hpp_list] using hall_mem u,
        hmacro, by simpa [toList_eq, allMicros_eq, hpp_list] using hto_nd,
        by simpa [toList_eq, allMicros_eq, hpp_list] using htot, htot_pos, htot_le,
        by simpa [toList_eq, allMicros_eq, hpp_list] using hesz, hmicro, hmt_val, hmt_mem⟩,
        hlt_tot, hph_new, hpeb⟩,
      by simp [toList_eq, allMicros_eq, hpp_list], rfl, rfl, by omega⟩
  · -- Phase = 0: execute one round of the Splitting Pebble Game!
    have hph0 : s.pp.phase = 0 := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hpos_ph]
    simp only [hph0, ↓reduceIte] at hph
    have hfm := MaxAvl.findMax_spec hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hfm_eq : s.maxTree.findMax with ⟨maxOpt, stF⟩
    rw [hfm_eq] at hfm; dsimp only at hfm ⊢
    rcases hfm with ⟨hstF, hfm_spec⟩
    cases maxOpt with
    | none =>
      exfalso
      -- `s.macroMicros.size ≥ 1` since `s.total ≥ 1`, so `s.maxTree.toList ≠ []`!
      rcases hc with ⟨_, hpp, _, _, _, hpp_mem, _, _, _, _, htot, htot_pos, _, _, _, _, hmt_mem⟩
      have hne_pp : s.pp.tree.toList ≠ [] := by
        intro h0; have : s.toList = [] := by simp [toList_eq, allMicros_eq, h0]
        rw [this] at htot; simp at htot; omega
      rcases List.exists_mem_of_ne_nil _ hne_pp with ⟨m0, hm0⟩
      have hm0_lt := (hpp_mem m0).mp hm0
      have hmem : (s.macroSize.getD m0 0, m0) ∈ s.maxTree.toList :=
        (hmt_mem _).mpr ⟨m0, hm0_lt, rfl⟩
      rw [hfm_spec] at hmem; cases hmem
    | some p =>
      rcases p with ⟨maxSz, mMax⟩
      dsimp only
      rcases hfm_spec with ⟨hm_in_mt, hm_max⟩
      have hmMax_info := (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _).mp hm_in_mt
      rcases hmMax_info with ⟨m0, hm0_lt, heq_p⟩
      rcases Prod.mk.inj heq_p with ⟨hmaxSz_eq, rfl⟩
      have hmax_all : ∀ k < s.macroMicros.size, s.macroSize.getD k 0 ≤ maxSz := by
        intro k hk
        have hk_in : (s.macroSize.getD k 0, k) ∈ s.maxTree.toList :=
          (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _).mpr ⟨k, hk, rfl⟩
        rcases hm_max _ hk_in with heq | hlt
        · rw [(Prod.mk.inj heq).1]
        · rw [entryLt_iff] at hlt; omega
      by_cases hsmall : maxSz < 32 * H
      · -- No split needed: `pebble_round_no_split`!
        rw [ite_eq_left_iff.mpr fun h => absurd hsmall h]
        dsimp only
        have hpeb_new : ∃ base : ℕ → ℕ,
            (∀ k < s.macroMicros.size, base k ≤ s.macroSize.getD k 0) ∧
            ((List.range s.macroMicros.size).map fun k => s.macroSize.getD k 0 - base k).sum = 0 ∧
            pebblePot H ((List.range s.macroMicros.size).map base) ≤
              2 + 86 * ((s.rounds + 1 : ℕ) : ℝ) := by
          rcases hpeb with ⟨base, hble, hsum, hpot⟩
          refine ⟨fun k => s.macroSize.getD k 0, fun _ _ => le_rfl, by simp, ?_⟩
          have hzip :=
            zipWith_add_range s.macroMicros.size base (fun k => s.macroSize.getD k 0) hble
          rw [← hzip]
          refine pebble_round_no_split hc.1 hpot (by simp) (by rw [hsum]; exact hph) ?_
          intro x hx
          rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
          rw [List.mem_range] at hk
          have := hble k hk; have := hmax_all k hk; omega
        refine ⟨⟨hc, by dsimp only; omega, by simp [hph0], hpeb_new⟩, rfl, rfl, rfl, by omega⟩
      · -- Split `mMax` (`maxSz ≥ 32 * H`)!
        have hbig : 32 * H ≤ maxSz := by omega
        rw [ite_eq_right_iff.mpr fun h => absurd h hsmall]
        dsimp only
        have htot_le0 : s.total ≤ 2 ^ H := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hms_len_bd : (s.macroMicros.getD mMax []).length ≤ 21 * H :=
          (macro_micros_length_le_of_pebble hc (by omega) hp_le hpeb hm0_lt).2
        rcases hc with ⟨hH, hpp, hpp_sz, hms_sz, hmp_sz, hpp_mem, hall_nd, hall_mem, hmacro,
          hto_nd, htot, htot_pos, htot_le, hesz, hmicro, hmt_val, hmt_mem⟩
        set ms := s.macroMicros.getD mMax []
        set target := (maxSz + 1) / 2
        set weight : ℕ → ℕ := fun u => (s.microElems.getD u []).length
        have hms_sum : (ms.map weight).sum = maxSz := by
          rw [hmaxSz_eq]; exact (hmacro mMax hm0_lt).2.2.1.symm
        have hms_nd : ms.Nodup := (List.nodup_flatMap.mp hall_nd).1 mMax ((hpp_mem mMax).mpr hm0_lt)
        have hms_lt2H : ∀ u ∈ ms, weight u < 2 * H := by
          intro u hu
          have hu_lt := (hall_mem u).mp (List.mem_flatMap.mpr ⟨mMax, (hpp_mem mMax).mpr hm0_lt, hu⟩)
          exact (hmicro u hu_lt).2.1
        have hsp_spec := splitByWeightAux_spec weight target (2 * H) 0 ms
          (by omega) (by rw [Nat.zero_add, hms_sum]; omega) hms_lt2H
        rcases hsp : splitByWeightAux weight target 0 ms with ⟨msL, msR, szL⟩
        rw [hsp] at hsp_spec; dsimp only at hsp_spec ⊢
        rcases hsp_spec with ⟨happ, hmsL_ne, hszL_eq, hszL_ge, hszL_lt, hmsR_ne_fn⟩
        simp only [Nat.zero_add] at hszL_eq
        have hmsR_ne : msR ≠ [] := hmsR_ne_fn (by rw [Nat.zero_add, hms_sum]; omega)
        set szR := maxSz - szL
        have hszR_eq : (msR.map weight).sum = szR := by
          have h1 : (msL.map weight).sum + (msR.map weight).sum = maxSz := by
            rw [← List.sum_append, ← List.map_append, happ, hms_sum]
          omega
        have hszL_bd : szL ≤ maxSz / 2 + 2 * H := by omega
        have hszR_bd : szR ≤ maxSz / 2 := by omega
        -- `ms.length ≥ 2`, so every micro in `ms` ALREADY has length `≥ H`!
        have hms_len2 : 2 ≤ ms.length := by
          rw [← happ, List.length_append]
          have := List.length_pos_of_ne_nil hmsL_ne
          have := List.length_pos_of_ne_nil hmsR_ne
          omega
        have hms_geH : ∀ u ∈ ms, H ≤ weight u := (hmacro mMax hm0_lt).2.2.2 hms_len2
        have hLR_nd : msL.Nodup ∧ msR.Nodup ∧ ∀ u ∈ msL, u ∉ msR := by
          have h' := happ ▸ hms_nd
          rw [List.nodup_append] at h'
          exact ⟨h'.1, h'.2.1, fun u hu hr => h'.2.2 u hu u hr rfl⟩
        -- `MaxAvl` updates: erase `(maxSz, mMax)`, insert `(szL, mMax)`, insert `(szR, newM)`!
        set newM := s.macroMicros.size
        have he1 := MaxAvl.erase_spec (maxSz, mMax) hmt_val
        rcases hmt1_eq : s.maxTree.erase (maxSz, mMax) with ⟨mt1, stE⟩
        rw [hmt1_eq] at he1; dsimp only at he1 ⊢
        rcases he1 with ⟨hmt1_val, hmt1_hi, _, hmt1_mem, hstE⟩
        have hi1 := MaxAvl.insert_spec (szL, mMax) hmt1_val
        rcases hmt2_eq : mt1.insert (szL, mMax) with ⟨mt2, stI1⟩
        rw [hmt2_eq] at hi1; dsimp only at hi1 ⊢
        rcases hi1 with ⟨hmt2_val, _, hmt2_hi, hmt2_mem, hstI1⟩
        have hi2 := MaxAvl.insert_spec (szR, newM) hmt2_val
        rcases hmt3_eq : mt2.insert (szR, newM) with ⟨mt3, stI2⟩
        rw [hmt3_eq] at hi2; dsimp only at hi2 ⊢
        rcases hi2 with ⟨hmt3_val, _, _, hmt3_mem, hstI2⟩
        -- `PingPongState` updates: `growPos` then `insertLeaf mMax newM`!
        obtain ⟨hpp0_inv, hpp0_tree, hpp0_sz⟩ := PingPongState.growPos_inv hpp
        have hpp_cnt_eq : s.pp.tree.cntOf = s.macroMicros.size := by
          have hcnt : s.pp.tree.cntOf = s.pp.tree.toList.length := by
            have hval0 : PPNode.Valid s.pp.tree := by simpa [hph0] using hpp.2.2.2.2
            exact PPNode.cntOf_eq_toList_length hval0.cntOk
          have hfs : s.pp.tree.toList.toFinset = (List.range s.macroMicros.size).toFinset := by
            ext m; simp [hpp_mem, newM]
          have hc1 := List.toFinset_card_of_nodup hpp.2.1
          have hc2 := List.toFinset_card_of_nodup (List.nodup_range (n := s.macroMicros.size))
          rw [hfs, hc2, List.length_range] at hc1
          omega
        have hpp_cap : s.pp.growPos.tree.cntOf < ppCap H := by
          rw [hpp0_tree, hpp_cnt_eq]
          simp only [PPNode.ppCap_eq]; omega
        have hnewM_not : newM ∉ s.pp.growPos.tree.toList := by
          rw [hpp0_tree]; intro hm; exact Nat.lt_irrefl newM ((hpp_mem newM).mp hm)
        have hins_pp := PingPongState.insertLeaf_spec hpp0_inv hph0 hpp_cap
          (hpp0_tree.symm ▸ (hpp_mem mMax).mpr hm0_lt) (by rw [hpp0_sz, hpp_sz]; omega) hnewM_not
        rcases hpp1_eq : s.pp.growPos.insertLeaf mMax newM with ⟨pp1, stPP⟩
        rw [hpp1_eq] at hins_pp; dsimp only at hins_pp ⊢
        rcases hins_pp with ⟨hpp1_inv, hpp1_list, _, hpp1_sz, hpp1_ph, hstPP⟩
        rw [hpp0_tree] at hpp1_list
        set macroMicros' := (s.macroMicros.set! mMax msL).push msR
        set macroSize' := (s.macroSize.set! mMax szL).push szR
        set microPos1 := PPNode.setBucketPos s.microPos mMax msL
        set microPos2 := PPNode.setBucketPos microPos1 newM msR
        have hmacroM'_get : ∀ k < newM + 1,
            macroMicros'.getD k [] =
              if k = newM then msR else if k = mMax then msL else s.macroMicros.getD k [] := by
          intro k hk
          by_cases hkN : k = newM
          · subst hkN
            simp only [macroMicros', newM, Array.getD_eq_getD_getElem?, Array.getElem?_push,
              Array.size_set!, ↓reduceIte, Option.getD_some]
          · simp only [hkN, ↓reduceIte]
            have hne_sz : k ≠ s.macroMicros.size := hkN
            simp only [macroMicros', Array.getD_eq_getD_getElem?, Array.getElem?_push,
              Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
            simp only [hne_sz, ↓reduceIte]
            by_cases hkm : k = mMax
            · subst hkm
              have hml : k < s.macroMicros.size := hm0_lt
              simp [hml]
            · simp [hkm, Ne.symm hkm]
        have hmacroS'_get : ∀ k < newM + 1,
            macroSize'.getD k 0 =
              if k = newM then szR else if k = mMax then szL else s.macroSize.getD k 0 := by
          intro k hk
          by_cases hkN : k = newM
          · subst hkN
            simp only [macroSize', Array.getD_eq_getD_getElem?, Array.getElem?_push,
              Array.size_set!, hms_sz, newM, ↓reduceIte, Option.getD_some]
          · simp only [hkN, ↓reduceIte]
            have hne_sz : k ≠ s.macroSize.size := by rw [hms_sz]; exact hkN
            simp only [macroSize', Array.getD_eq_getD_getElem?, Array.getElem?_push,
              Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
            simp only [hne_sz, ↓reduceIte]
            by_cases hkm : k = mMax
            · subst hkm
              have hml : k < s.macroSize.size := hms_sz ▸ hm0_lt
              simp [hml]
            · simp [hkm, Ne.symm hkm]
        have hpp1_mem : ∀ k, k ∈ pp1.tree.toList ↔ k < newM + 1 := by
          intro k
          rw [hpp1_list]
          obtain ⟨pre, suf, h1, h2⟩ :=
            PPNode.insertAfterList_eq_of_mem hpp.2.1 ((hpp_mem mMax).mpr hm0_lt)
          rw [h2]
          have hmem_k := hpp_mem k
          rw [h1] at hmem_k
          change (k ∈ pre ++ [mMax] ++ suf) ↔ k < newM at hmem_k
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_k ⊢
          constructor
          · rintro ((h | (rfl | rfl)) | h)
            · exact Nat.lt_succ_of_lt (hmem_k.mp (Or.inl (Or.inl h)))
            · exact Nat.lt_succ_of_lt (hmem_k.mp (Or.inl (Or.inr rfl)))
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hmem_k.mp (Or.inr h))
          · intro hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · rcases hmem_k.mpr hlt with (h | rfl) | h
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inr h
            · exact Or.inl (Or.inr (Or.inr rfl))
        -- `allMicros` is COMPLETELY UNCHANGED!
        have hall_eq : (pp1.tree.toList.flatMap fun k => macroMicros'.getD k []) = s.allMicros := by
          rw [hpp1_list]
          obtain ⟨pre, suf, h1, h2⟩ :=
            PPNode.insertAfterList_eq_of_mem hpp.2.1 ((hpp_mem mMax).mpr hm0_lt)
          rw [h2]
          have hnd_pp := hpp.2.1
          rw [h1, List.nodup_append, List.nodup_append] at hnd_pp
          have hpre : pre.flatMap (fun k => macroMicros'.getD k []) =
              pre.flatMap (fun k => s.macroMicros.getD k []) := by
            apply List.flatMap_congr; intro k hk
            have hk_lt := (hpp_mem k).mp (by rw [h1]; simp [hk])
            have hkm : k ≠ mMax := by
              intro heq; subst heq; exact hnd_pp.1.2.2 k hk k List.mem_cons_self rfl
            rw [hmacroM'_get k (by omega)]; simp [Nat.ne_of_lt hk_lt, hkm]
          have hsuf : suf.flatMap (fun k => macroMicros'.getD k []) =
              suf.flatMap (fun k => s.macroMicros.getD k []) := by
            apply List.flatMap_congr; intro k hk
            have hk_lt := (hpp_mem k).mp (by rw [h1]; simp [hk])
            have hkm : k ≠ mMax := by
              intro heq; subst heq
              exact hnd_pp.2.2 k (List.mem_append_right _ List.mem_cons_self) k hk rfl
            rw [hmacroM'_get k (by omega)]; simp [Nat.ne_of_lt hk_lt, hkm]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hpre, hsuf]
          rw [hmacroM'_get mMax (by omega), hmacroM'_get newM (by omega)]
          simp only [Nat.ne_of_lt hm0_lt, ↓reduceIte, List.append_assoc]
          rw [← List.append_assoc msL, happ]
          simp [allMicros_eq, h1, ms, List.append_assoc]
        have hmt3_sync : ∀ e, e ∈ mt3.toList ↔
            ∃ k < newM + 1, e = (macroSize'.getD k 0, k) := by
          intro e
          rw [hmt3_mem, hmt2_mem, hmt1_mem, hmt_mem]
          constructor
          · rintro (rfl | rfl | ⟨hne, ⟨k, hk, rfl⟩⟩)
            · exact ⟨newM, by omega, by rw [hmacroS'_get newM (by omega)]; simp⟩
            · exact ⟨mMax, by omega,
              by rw [hmacroS'_get mMax (by omega)]; simp [Nat.ne_of_lt hm0_lt]⟩
            · have hkm : k ≠ mMax := fun heq => by
                subst heq; exact hne (by rw [hmaxSz_eq])
              exact ⟨k, by omega, by rw [hmacroS'_get k (by omega)]; simp [Nat.ne_of_lt hk, hkm]⟩
          · rintro ⟨k, hk, rfl⟩
            rw [hmacroS'_get k hk]
            by_cases hkN : k = newM
            · subst hkN; simp
            · simp only [hkN, ↓reduceIte]
              by_cases hkm : k = mMax
              · subst hkm; simp
              · simp only [hkm, ↓reduceIte]
                exact Or.inr (Or.inr ⟨fun heq => hkm (Prod.mk.inj heq).2, ⟨k, by omega, rfl⟩⟩)
        -- Pebble-game potential witness after split (`pebble_round_split`)!
        have hpeb_new : ∃ base : ℕ → ℕ,
            (∀ k < newM + 1, base k ≤ macroSize'.getD k 0) ∧
            ((List.range (newM + 1)).map fun k => macroSize'.getD k 0 - base k).sum = 0 ∧
            pebblePot H ((List.range (newM + 1)).map base) ≤
              2 + 86 * ((s.rounds + 1 : ℕ) : ℝ) := by
          rcases hpeb with ⟨base, hble, hsum, hpot⟩
          refine ⟨fun k => macroSize'.getD k 0, fun _ _ => le_rfl, by simp, ?_⟩
          have hcongr : (List.range (newM + 1)).map (fun k => macroSize'.getD k 0) =
              (List.range (newM + 1)).map
                (fun k => if k = mMax then szL else if k = newM then szR
                  else s.macroSize.getD k 0) := by
            apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
            rw [hmacroS'_get k hk]
            by_cases hkN : k = newM
            · subst hkN; simp [Nat.ne_of_gt hm0_lt]
            · simp [hkN]
          rw [hcongr]
          have hzip := zipWith_add_range newM base (fun k => s.macroSize.getD k 0) hble
          have hsplit_eq := pebblePot_split_range (H := H) (M := newM) (mMax := mMax)
            (szL := szL) (szR := szR) hm0_lt (fun k => s.macroSize.getD k 0)
          rw [← hmaxSz_eq, ← hzip] at hsplit_eq
          refine pebble_round_split hH hpot (by simp) (by rw [hsum]; exact hph)
            (fun x hx => by
              rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
              rw [List.mem_range] at hk
              have := hble k hk; have := hmax_all k hk; omega)
            hbig hszL_bd hszR_bd hsplit_eq
        have hpp1_ph' : pp1.phase = 1 := by
          rw [hpp1_ph]; split_ifs <;> omega
        have hmpos2_sz : microPos2.size = s.microElems.size := by
          simp [microPos2, microPos1, PPNode.setBucketPos_size, hmp_sz]
        have hmacroM'_sz : macroMicros'.size = newM + 1 := by simp [macroMicros', newM]
        have hmacroS'_sz : macroSize'.size = newM + 1 := by simp [macroSize', hms_sz, newM]
        set s' : FixedOM H := {
          pp := pp1
          macroMicros := macroMicros'
          macroSize := macroSize'
          microElems := s.microElems
          elemPos := s.elemPos
          microPos := microPos2
          maxTree := mt3
          total := s.total
          rounds := s.rounds + 1
          pendingAdds := 0 }
        have hall_s' : s'.allMicros = s.allMicros := hall_eq
        have hto_s' : s'.toList = s.toList := by simp [toList_eq, s', hall_s']
        change s'.Inv ∧ s'.toList = s.toList ∧ s'.total = s.total ∧
          s'.elemPos.size = s.elemPos.size ∧
          2 * ms.length + stF + stE + stI1 + stI2 + stPP + 20 ≤ 942 * H + 2970
        refine ⟨⟨⟨hH, hpp1_inv, by dsimp [s']; rw [hpp1_sz, hpp0_sz, hpp_sz, hmacroM'_sz],
            by dsimp [s']; rw [hmacroS'_sz, hmacroM'_sz], hmpos2_sz,
            fun k => by dsimp [s']; rw [hmacroM'_sz]; exact hpp1_mem k,
            hall_s'.symm ▸ hall_nd,
            fun u => by dsimp [s']; rw [hall_s']; exact hall_mem u,
            ?_, hto_s'.symm ▸ hto_nd,
            by dsimp [s']; rw [hto_s']; exact htot, htot_pos, htot_le,
            fun z hz => hesz z (hto_s' ▸ hz), hmicro,
            hmt3_val, fun e => by dsimp [s']; rw [hmacroM'_sz]; exact hmt3_sync e⟩,
            by dsimp [s']; omega, by dsimp [s']; simp [hpp1_ph'],
            by dsimp [s']; rw [hmacroM'_sz]; exact hpeb_new⟩,
          hto_s', rfl, rfl, by omega⟩
        -- Macro invariant on `k < s'.macroMicros.size`:
        intro k hk
        have hk' : k < newM + 1 := by simpa [s', hmacroM'_sz] using hk
        dsimp only [s']
        rw [hmacroM'_get k hk', hmacroS'_get k hk']
        have hms_pos_sz : ∀ u ∈ ms, u < s.microPos.size := fun u hu =>
          hmp_sz ▸ (hall_mem u).mp (List.mem_flatMap.mpr ⟨mMax, (hpp_mem mMax).mpr hm0_lt, hu⟩)
        by_cases hkN : k = newM
        · subst hkN
          simp only [↓reduceIte]
          refine ⟨hmsR_ne, fun j hj =>
            PPNode.setBucketPos_get_of_mem microPos1 newM msR hLR_nd.2.1 hj (by
              simp only [microPos1, PPNode.setBucketPos_size]
              exact hms_pos_sz _ (happ ▸ List.mem_append_right msL (List.getElem_mem hj))),
            hszR_eq.symm, fun _ u hu => hms_geH u (happ ▸ List.mem_append_right msL hu)⟩
        · simp only [hkN, ↓reduceIte]
          by_cases hkm : k = mMax
          · subst hkm
            simp only [↓reduceIte]
            refine ⟨hmsL_ne, fun j hj => ?_, hszL_eq,
              fun _ u hu => hms_geH u (happ ▸ List.mem_append_left msR hu)⟩
            have hnot_R : msL[j] ∉ msR := hLR_nd.2.2 _ (List.getElem_mem hj)
            rw [PPNode.setBucketPos_get_of_notMem _ _ _ hnot_R]
            exact PPNode.setBucketPos_get_of_mem s.microPos k msL hLR_nd.1 hj
              (hms_pos_sz _ (happ ▸ List.mem_append_left msR (List.getElem_mem hj)))
          · simp only [hkm, ↓reduceIte]
            obtain ⟨hne, hpos_k, hsum_k, hge_k⟩ := hmacro k (by omega)
            refine ⟨hne, fun j hj => ?_, hsum_k, hge_k⟩
            have hnot_ms : (s.macroMicros.getD k [])[j] ∉ ms := by
              intro hmem_m
              have hpk : (s.microPos.getD (s.macroMicros.getD k [])[j] (0, 0)).1 = k :=
                congrArg Prod.fst (array_getD_eq_of_getElem?_some (hpos_k j hj))
              have hpm : (s.microPos.getD (s.macroMicros.getD k [])[j] (0, 0)).1 = mMax := by
                obtain ⟨im, him, hg⟩ := List.getElem_of_mem hmem_m
                have h1 := (hmacro mMax hm0_lt).2.1 im him
                rw [hg] at h1
                exact congrArg Prod.fst (array_getD_eq_of_getElem?_some h1)
              exact hkm (hpk.symm.trans hpm)
            have hnot_L : (s.macroMicros.getD k [])[j] ∉ msL := fun hm =>
              hnot_ms (happ ▸ List.mem_append_left msR hm)
            have hnot_R : (s.macroMicros.getD k [])[j] ∉ msR := fun hm =>
              hnot_ms (happ ▸ List.mem_append_right msL hm)
            rw [PPNode.setBucketPos_get_of_notMem _ _ _ hnot_R,
              PPNode.setBucketPos_get_of_notMem _ _ _ hnot_L]
            exact hpos_k j hj

/-- **Master Worst-Case `O(H)` `FixedOM.insertAfter` Specification**: inserts `newId` right after
`x` in `s.toList`, preserves `Inv`, and takes at most `1000 * H + 3000` atomic steps! -/
theorem insertAfter_spec {H : ℕ} {s : FixedOM H} (h : s.Inv)
    (hcap : s.total < 2 ^ H)
    {x newId : ℕ} (hx : x ∈ s.toList)
    (hnew_sz : newId < s.elemPos.size) (hnew_not : newId ∉ s.toList) :
    let (s', st) := s.insertAfter x newId
    s'.Inv ∧
    s'.toList = PPNode.insertAfterList x newId s.toList ∧
    s'.total = s.total + 1 ∧
    s'.elemPos.size = s.elemPos.size ∧
    st ≤ 1000 * H + 3000 := by
  have h1 := insertElem_spec h hcap hx hnew_sz hnew_not
  rcases he : s.insertElem x newId with ⟨s1, st1⟩
  rw [he] at h1; dsimp only at h1
  rcases h1 with ⟨hmid, hlist1, htot1, hesz1, hst1⟩
  have h2 := maintainMacro_spec hmid
  rcases hm : s1.maintainMacro with ⟨s2, st2⟩
  rw [hm] at h2; dsimp only at h2
  rcases h2 with ⟨hinv2, hlist2, htot2, hesz2, hst2⟩
  rw [insertAfter_eq]
  dsimp only
  rw [he]; dsimp only; rw [hm]; dsimp only
  exact ⟨hinv2, hlist2.trans hlist1, htot2.trans htot1, hesz2.trans hesz1, by omega⟩

end FixedOM

end

end Papers.arxiv_2510_16454
