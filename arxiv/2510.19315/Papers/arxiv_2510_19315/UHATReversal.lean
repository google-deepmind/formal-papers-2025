module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
import Mathlib.Tactic.Linarith

/-!
# UHAT Attention Selection Specification, Reversal Duality, and Empty UHAT

This module proves:
- Exact argmax + tie-breaking characterization of `UHALayer.selectIndex` (`selectIndex_eq_none_iff`
  and `selectIndex_eq_some_iff`).
- Word-reversal duality `UHAT.reverse` mapping strict-future / rightmost UHATs to strict-past /
  leftmost UHATs (and strict-future / leftmost to strict-past / rightmost).
- The canonical empty-language UHAT `emptyUHAT` used in the equivalence hardness reduction.
-/

public section

namespace Papers.arxiv_2510_19315

private theorem pickBestAux_spec (τ : TieBreak) (sc : ℕ → ℚ)
    (b : ℕ) (js : List ℕ) (hsorted : (b :: js).Pairwise (· < ·)) :
    let res := pickBestAux τ sc b (sc b) js
    res ∈ b :: js ∧
      (∀ j ∈ b :: js, sc j ≤ sc res) ∧
      (τ = .leftmost → ∀ j ∈ b :: js, sc j = sc res → res ≤ j) ∧
      (τ = .rightmost → ∀ j ∈ b :: js, sc j = sc res → j ≤ res) := by
  induction js generalizing b with
  | nil =>
    simp
  | cons j js ih =>
    have hbj : b < j := (List.pairwise_cons.mp hsorted).1 j List.mem_cons_self
    have hsorted_j : (j :: js).Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    have hsorted_b : (b :: js).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun x hx ↦ (List.pairwise_cons.mp hsorted).1 x
        (List.mem_cons_of_mem j hx), (List.pairwise_cons.mp hsorted_j).2⟩
    cases τ with
    | leftmost =>
      dsimp only
      rw [pickBestAux_cons_leftmost]
      by_cases hlt : sc b < sc j
      · simp only [decide_eq_true hlt, ↓reduceIte]
        obtain ⟨hmem, hmax, hleft, _⟩ := ih j hsorted_j
        refine ⟨List.mem_cons_of_mem b hmem, ?_, ?_, fun h ↦ nomatch h⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt.le.trans (hmax j List.mem_cons_self)
          · exact hmax x hx
        · intro _ x hx heq
          rcases List.mem_cons.mp hx with rfl | hx
          · exfalso
            have := hmax j List.mem_cons_self
            linarith
          · exact hleft rfl x hx heq
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmem, hmax, hleft, _⟩ := ih b hsorted_b
        have hjb : sc j ≤ sc b := le_of_not_gt hlt
        refine ⟨?_, ?_, ?_, fun h ↦ nomatch h⟩
        · rcases List.mem_cons.mp hmem with hres_eq | hmem
          · rw [hres_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem b (List.mem_cons_of_mem j hmem)
        · intro x hx
          rcases List.mem_cons.mp hx with hx_eq | hx
          · rw [hx_eq]; exact hmax b List.mem_cons_self
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hjb.trans (hmax b List.mem_cons_self)
            · exact hmax x (List.mem_cons_of_mem b hx)
        · intro _ x hx heq
          rcases List.mem_cons.mp hx with hx_eq | hx
          · rw [hx_eq]; exact hleft rfl b List.mem_cons_self (hx_eq ▸ heq)
          · rcases List.mem_cons.mp hx with rfl | hx
            · have hres_le_b := hleft rfl b List.mem_cons_self (by
                have h1 := hmax b List.mem_cons_self
                linarith)
              omega
            · exact hleft rfl x (List.mem_cons_of_mem b hx) heq
    | rightmost =>
      dsimp only
      rw [pickBestAux_cons_rightmost]
      by_cases hle : sc b ≤ sc j
      · simp only [decide_eq_true hle, ↓reduceIte]
        obtain ⟨hmem, hmax, _, hright⟩ := ih j hsorted_j
        refine ⟨List.mem_cons_of_mem b hmem, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hle.trans (hmax j List.mem_cons_self)
          · exact hmax x hx
        · intro h; cases h
        · intro _ x hx heq
          rcases List.mem_cons.mp hx with rfl | hx
          · have hj_le := hright rfl j List.mem_cons_self (by
              have h1 := hmax j List.mem_cons_self
              linarith)
            omega
          · exact hright rfl x hx heq
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmem, hmax, _, hright⟩ := ih b hsorted_b
        have hjb : sc j < sc b := lt_of_not_ge hle
        refine ⟨?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hmem with hres_eq | hmem
          · rw [hres_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem b (List.mem_cons_of_mem j hmem)
        · intro x hx
          rcases List.mem_cons.mp hx with hx_eq | hx
          · rw [hx_eq]; exact hmax b List.mem_cons_self
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hjb.le.trans (hmax b List.mem_cons_self)
            · exact hmax x (List.mem_cons_of_mem b hx)
        · intro h; cases h
        · intro _ x hx heq
          rcases List.mem_cons.mp hx with hx_eq | hx
          · rw [hx_eq]; exact hright rfl b List.mem_cons_self (hx_eq ▸ heq)
          · rcases List.mem_cons.mp hx with rfl | hx
            · exfalso
              have := hmax b List.mem_cons_self
              linarith
            · exact hright rfl x (List.mem_cons_of_mem b hx) heq

/-- `UHALayer.selectIndex` returns `none` iff no unmasked position exists. -/
theorem UHALayer.selectIndex_eq_none_iff (L : UHALayer) (vs : List (List ℚ)) (i : ℕ) :
    L.selectIndex vs i = none ↔ ∀ j < vs.length, L.mask.holds i j = false := by
  set unmasked := (List.range vs.length).filter (fun j ↦ L.mask.holds i j)
  cases hunm : unmasked with
  | nil =>
    rw [L.selectIndex_of_filter_nil vs i hunm]
    simp only [true_iff]
    intro j hj
    have hnot : j ∉ unmasked := by rw [hunm]; simp
    simp only [unmasked, List.mem_filter, List.mem_range, not_and] at hnot
    exact Bool.eq_false_iff.mpr (hnot hj)
  | cons j₀ js =>
    rw [L.selectIndex_of_filter_cons vs i j₀ js hunm]
    simp only [reduceCtorEq, false_iff, not_forall]
    have hmem : j₀ ∈ unmasked := by rw [hunm]; exact List.mem_cons_self
    simp only [unmasked, List.mem_filter, List.mem_range] at hmem
    exact ⟨j₀, hmem.1, by simp [hmem.2]⟩

/-- Complete argmax + tie-breaking characterization of `UHALayer.selectIndex`. -/
theorem UHALayer.selectIndex_eq_some_iff (L : UHALayer) (vs : List (List ℚ)) (i jStar : ℕ) :
    L.selectIndex vs i = some jStar ↔
      jStar < vs.length ∧ L.mask.holds i jStar = true ∧
      (∀ j < vs.length, L.mask.holds i j = true →
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD j (List.replicate L.inDim 0)) ≤
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD jStar (List.replicate L.inDim 0))) ∧
      (L.tieBreak = .leftmost → ∀ j < vs.length, L.mask.holds i j = true →
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD j (List.replicate L.inDim 0)) =
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD jStar (List.replicate L.inDim 0)) →
        jStar ≤ j) ∧
      (L.tieBreak = .rightmost → ∀ j < vs.length, L.mask.holds i j = true →
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD j (List.replicate L.inDim 0)) =
        L.score (vs.getD i (List.replicate L.inDim 0)) (vs.getD jStar (List.replicate L.inDim 0)) →
        j ≤ jStar) := by
  set u := vs.getD i (List.replicate L.inDim 0)
  set sc := fun j ↦ L.score u (vs.getD j (List.replicate L.inDim 0))
  set unmasked := (List.range vs.length).filter (fun j ↦ L.mask.holds i j)
  have hpw : unmasked.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases hunm : unmasked with
  | nil =>
    rw [L.selectIndex_of_filter_nil vs i hunm]
    simp only [reduceCtorEq, false_iff, not_and]
    intro hlt hm
    have hmem : jStar ∈ unmasked := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hm⟩
    rw [hunm] at hmem
    simp at hmem
  | cons j₀ js =>
    rw [L.selectIndex_of_filter_cons vs i j₀ js hunm]
    rw [hunm] at hpw
    obtain ⟨hmem, hmax, hleft, hright⟩ := pickBestAux_spec L.tieBreak sc j₀ js hpw
    set res := pickBestAux L.tieBreak sc j₀ (sc j₀) js
    have hmem_iff : ∀ j, j ∈ j₀ :: js ↔ j < vs.length ∧ L.mask.holds i j = true := by
      intro j
      rw [← hunm]
      simp [unmasked]
    constructor
    · intro h
      have hres : res = jStar := Option.some.inj h
      subst hres
      obtain ⟨hlt, hm⟩ := (hmem_iff res).mp hmem
      refine ⟨hlt, hm, fun j hj hmj ↦ hmax j ((hmem_iff j).mpr ⟨hj, hmj⟩),
        fun hl j hj hmj heq ↦ hleft hl j ((hmem_iff j).mpr ⟨hj, hmj⟩) heq,
        fun hr j hj hmj heq ↦ hright hr j ((hmem_iff j).mpr ⟨hj, hmj⟩) heq⟩
    · rintro ⟨hlt, hm, hmax', hleft', hright'⟩
      have h1 : sc res ≤ sc jStar := hmax' res ((hmem_iff res).mp hmem).1 ((hmem_iff res).mp hmem).2
      have h2 : sc jStar ≤ sc res := hmax jStar ((hmem_iff jStar).mpr ⟨hlt, hm⟩)
      have heq : sc jStar = sc res := le_antisymm h2 h1
      have hres_eq : res = jStar := by
        cases hτ : L.tieBreak with
        | leftmost =>
          have ha : res ≤ jStar := hleft hτ jStar ((hmem_iff jStar).mpr ⟨hlt, hm⟩) heq
          have hb : jStar ≤ res :=
            hleft' hτ res ((hmem_iff res).mp hmem).1 ((hmem_iff res).mp hmem).2 heq.symm
          exact le_antisymm ha hb
        | rightmost =>
          have ha : jStar ≤ res := hright hτ jStar ((hmem_iff jStar).mpr ⟨hlt, hm⟩) heq
          have hb : res ≤ jStar :=
            hright' hτ res ((hmem_iff res).mp hmem).1 ((hmem_iff res).mp hmem).2 heq.symm
          exact le_antisymm hb ha
      exact congrArg some hres_eq

/-- Word-reversal dual of a `UHATLayer` (flips mask and tie-breaking on attention layers). -/
@[expose] def UHATLayer.reverse : UHATLayer → UHATLayer
  | .attn A => .attn { A with mask := A.mask.flip, tieBreak := A.tieBreak.flip }
  | .relu d k => .relu d k

/-- Reversal of an attention layer flips its mask and tie-breaking rule. -/
@[simp] theorem UHATLayer.reverse_attn (A : UHALayer) :
    (UHATLayer.attn A).reverse =
      .attn { A with mask := A.mask.flip, tieBreak := A.tieBreak.flip } := rfl

/-- Reversal fixes ReLU layers. -/
@[simp] theorem UHATLayer.reverse_relu (d k : ℕ) :
    (UHATLayer.relu d k).reverse = .relu d k := rfl

/-- Word-reversal dual of a `UHATLayer` is involutive. -/
@[simp] theorem UHATLayer.reverse_reverse (L : UHATLayer) : L.reverse.reverse = L := by
  cases L with
  | relu d k => rfl
  | attn A => cases A; simp [UHATLayer.reverse]

/-- Word-reversal dual of a `UHAT` (reverses all attention masks/tie-breaks and flips output
position). -/
@[expose, simps] def UHAT.reverse (T : UHAT) : UHAT :=
  { T with
    layers := T.layers.map UHATLayer.reverse
    outputPos := T.outputPos.flip }

/-- Word-reversal dual of a `UHAT` is involutive. -/
@[simp] theorem UHAT.reverse_reverse (T : UHAT) : T.reverse.reverse = T := by
  cases T with
  | mk alphSize embDim emb layers accept outputPos =>
    simp [UHAT.reverse, OutputPos.flip_flip, Function.comp_def]

private theorem reverse_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.reverse.getD (l.length - 1 - i) d = l.getD i d := by
  have hrev : l.length - 1 - i < l.reverse.length := by simp; omega
  rw [getD_eq_getElem _ _ hrev, getD_eq_getElem _ _ hi, List.getElem_reverse]
  congr 1
  omega

private theorem UHALayer.selectIndex_reverse (A : UHALayer) (vs : List (List ℚ)) {i : ℕ}
    (hi : i < vs.length) :
    let A' := { A with mask := A.mask.flip, tieBreak := A.tieBreak.flip }
    A'.selectIndex vs.reverse (vs.length - 1 - i) =
      (A.selectIndex vs i).map (fun j ↦ vs.length - 1 - j) := by
  intro A'
  have hlen : vs.reverse.length = vs.length := List.length_reverse
  have hrev_i : vs.reverse.getD (vs.length - 1 - i) (List.replicate A.inDim 0) =
      vs.getD i (List.replicate A.inDim 0) := reverse_getD_eq vs _ hi
  cases hsel : A.selectIndex vs i with
  | none =>
    simp only [Option.map_none]
    rw [UHALayer.selectIndex_eq_none_iff] at hsel ⊢
    intro j hj
    rw [hlen] at hj
    have hj' : vs.length - 1 - j < vs.length := by omega
    have h1 := hsel (vs.length - 1 - j) hj'
    have h2 := A.mask.holds_flip_rev hi hj'
    have hsub : vs.length - 1 - (vs.length - 1 - j) = j := by omega
    rw [hsub] at h2
    exact h2.trans h1
  | some jStar =>
    simp only [Option.map_some]
    rw [UHALayer.selectIndex_eq_some_iff] at hsel ⊢
    obtain ⟨hjStar, hmask, hmax, hleft, hright⟩ := hsel
    have hsub_j : ∀ j < vs.length, vs.length - 1 - (vs.length - 1 - j) = j := by omega
    have hsc_rev : ∀ j < vs.length,
        A'.score (vs.reverse.getD (vs.length - 1 - i) (List.replicate A'.inDim 0))
          (vs.reverse.getD j (List.replicate A'.inDim 0)) =
        A.score (vs.getD i (List.replicate A.inDim 0))
          (vs.getD (vs.length - 1 - j) (List.replicate A.inDim 0)) := by
      intro j hj
      have hj' : vs.length - 1 - j < vs.length := by omega
      have hrj := reverse_getD_eq vs (List.replicate A.inDim 0) hj'
      rw [hsub_j j hj] at hrj
      rw [UHALayer.score_eq_dotProd, UHALayer.score_eq_dotProd]
      simp only [A']
      rw [hrev_i, hrj]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · have h2 := A.mask.holds_flip_rev hi hjStar
      simpa [A'] using h2.trans hmask
    · intro j hj hmj
      rw [hlen] at hj
      have hj' : vs.length - 1 - j < vs.length := by omega
      have hmj' : A.mask.holds i (vs.length - 1 - j) = true := by
        have h2 := A.mask.holds_flip_rev hi hj'
        rw [hsub_j j hj] at h2
        exact h2.symm.trans hmj
      rw [hsc_rev j hj, hsc_rev (vs.length - 1 - jStar) (by omega), hsub_j jStar hjStar]
      exact hmax (vs.length - 1 - j) hj' hmj'
    · intro hl j hj hmj heq
      rw [hlen] at hj
      have hj' : vs.length - 1 - j < vs.length := by omega
      have hτ : A.tieBreak = .rightmost := by
        cases h : A.tieBreak <;> simp_all [A']
      have hmj' : A.mask.holds i (vs.length - 1 - j) = true := by
        have h2 := A.mask.holds_flip_rev hi hj'
        rw [hsub_j j hj] at h2
        exact h2.symm.trans hmj
      rw [hsc_rev j hj, hsc_rev (vs.length - 1 - jStar) (by omega), hsub_j jStar hjStar] at heq
      have := hright hτ (vs.length - 1 - j) hj' hmj' heq
      omega
    · intro hr j hj hmj heq
      rw [hlen] at hj
      have hj' : vs.length - 1 - j < vs.length := by omega
      have hτ : A.tieBreak = .leftmost := by
        cases h : A.tieBreak <;> simp_all [A']
      have hmj' : A.mask.holds i (vs.length - 1 - j) = true := by
        have h2 := A.mask.holds_flip_rev hi hj'
        rw [hsub_j j hj] at h2
        exact h2.symm.trans hmj
      rw [hsc_rev j hj, hsc_rev (vs.length - 1 - jStar) (by omega), hsub_j jStar hjStar] at heq
      have := hleft hτ (vs.length - 1 - j) hj' hmj' heq
      omega

private theorem UHATLayer.eval_reverse (L : UHATLayer) (vs : List (List ℚ)) :
    L.reverse.eval vs.reverse = (L.eval vs).reverse := by
  cases L with
  | relu d k =>
    simp [UHATLayer.reverse, List.map_reverse]
  | attn A =>
    apply List.ext_getElem
    · simp [UHATLayer.reverse, UHALayer.length_eval]
    · intro idx h1 h2
      have hidx : idx < vs.length := by
        simpa [UHATLayer.reverse, UHALayer.length_eval] using h1
      set i := vs.length - 1 - idx
      have hi : i < vs.length := by omega
      have hidx_eq : vs.length - 1 - i = idx := by omega
      simp only [UHATLayer.reverse_attn, UHATLayer.eval_attn, List.getElem_reverse,
        UHALayer.length_eval]
      rw [UHALayer.eval_getElem _ _ (by simpa using hidx),
        UHALayer.eval_getElem _ _ (by omega)]
      have hsel := UHALayer.selectIndex_reverse A vs hi
      dsimp only at hsel
      rw [hidx_eq] at hsel
      have hr_i := reverse_getD_eq vs (List.replicate A.inDim 0) hi
      rw [hidx_eq] at hr_i
      congr 1
      change vs.reverse.getD idx (List.replicate A.inDim 0) ++ _ =
        vs.getD i (List.replicate A.inDim 0) ++ _
      rw [hr_i]
      congr 1
      cases h : A.selectIndex vs i with
      | none =>
        rw [h] at hsel
        rw [UHALayer.attnVec_of_selectIndex_none hsel, A.attnVec_of_selectIndex_none h]
      | some j =>
        rw [h] at hsel
        rw [UHALayer.attnVec_of_selectIndex_some hsel, A.attnVec_of_selectIndex_some h]
        have hj : j < vs.length := ((UHALayer.selectIndex_eq_some_iff A vs i j).mp h).1
        simpa using reverse_getD_eq vs (List.replicate A.inDim 0) hj

/-- Reversal duality for UHATs: `T.reverse` recognizes the reversal of `T.language`. -/
theorem UHAT.mem_language_reverse (T : UHAT) (w : List (Fin T.alphSize)) :
    w ∈ T.reverse.language ↔ w.reverse ∈ T.language := by
  have heval : T.reverse.eval w = (T.eval w.reverse).reverse := by
    unfold UHAT.reverse
    rw [UHAT.eval_eq_foldl, UHAT.eval_eq_foldl]
    dsimp only
    have h0 : w.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0)) =
        (w.reverse.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0))).reverse := by
      simp [List.map_reverse]
    rw [h0]
    generalize w.reverse.map (fun a ↦ T.emb.getD a.val (List.replicate T.embDim 0)) = vs
    induction T.layers generalizing vs with
    | nil => rfl
    | cons L ls ih =>
      simp only [List.map_cons, List.foldl_cons, UHATLayer.eval_reverse, ih]
  have hvec : ∀ (h : 0 < w.length),
      (T.reverse.eval w).getD (T.reverse.outputPos.index w.length h).val [] =
      (T.eval w.reverse).getD
        (T.outputPos.index w.reverse.length (by simpa using h)).val [] := by
    intro h
    rw [heval]
    have hlen : (T.eval w.reverse).length = w.length := by
      rw [T.length_eval, List.length_reverse]
    cases hp : T.outputPos with
    | first =>
      simp only [UHAT.reverse, hp, OutputPos.flip_first, OutputPos.index_first,
        OutputPos.index_last]
      have h0 : 0 < (T.eval w.reverse).length := by omega
      have hr := reverse_getD_eq (T.eval w.reverse) [] h0
      rw [hlen] at hr
      simpa using hr
    | last =>
      simp only [UHAT.reverse, hp, OutputPos.flip_last, OutputPos.index_first, OutputPos.index_last,
        List.length_reverse]
      have hlast : w.length - 1 < (T.eval w.reverse).length := by omega
      have hr := reverse_getD_eq (T.eval w.reverse) [] hlast
      rw [hlen, show w.length - 1 - (w.length - 1) = 0 by omega] at hr
      simpa using hr
  change (∃ h : 0 < w.length,
      0 < dotProd T.reverse.accept
        ((T.reverse.eval w).getD (T.reverse.outputPos.index w.length h).val [])) ↔
    (∃ h : 0 < w.reverse.length,
      0 < dotProd T.accept
        ((T.eval w.reverse).getD (T.outputPos.index w.reverse.length h).val []))
  constructor
  · rintro ⟨h, hdot⟩
    refine ⟨by simpa using h, ?_⟩
    rw [← hvec h]
    exact hdot
  · rintro ⟨h, hdot⟩
    have hw : 0 < w.length := by simpa using h
    refine ⟨hw, ?_⟩
    change 0 < dotProd T.accept _
    rw [hvec hw]
    exact hdot

theorem UHAT.wellFormed_reverse (T : UHAT) (hT : T.WellFormed) : T.reverse.WellFormed := by
  rcases hT with ⟨ha, hd, hemb_len, hemb_w, hls, hacc⟩
  have hout : ∀ d ls, layersOutDim d (ls.map UHATLayer.reverse) = layersOutDim d ls := by
    intro d ls
    induction ls generalizing d with
    | nil => rfl
    | cons L ls ih =>
      cases L <;> simp [UHATLayer.reverse, ih]
  have hlwf : ∀ d ls, LayersWellFormed d ls → LayersWellFormed d (ls.map UHATLayer.reverse) := by
    intro d ls h
    induction ls generalizing d with
    | nil => trivial
    | cons L ls ih =>
      rcases h with ⟨hL, hin, hrest⟩
      cases L with
      | relu r k => exact ⟨hL, hin, ih r hrest⟩
      | attn A => exact ⟨hL, hin, ih A.outDim hrest⟩
  exact ⟨ha, hd, hemb_len, hemb_w, hlwf T.embDim T.layers hls, by
    simpa [UHAT.outDim_eq_layersOutDim, UHAT.reverse, hout] using hacc⟩

theorem UHAT.usesOnlyMaskTie_reverse (T : UHAT) {m : Mask} {τ : TieBreak}
    (h : T.UsesOnlyMaskTie m τ) : T.reverse.UsesOnlyMaskTie m.flip τ.flip := by
  intro L hL A hA
  simp only [UHAT.reverse, List.mem_map] at hL
  rcases hL with ⟨L₀, hL₀, rfl⟩
  cases L₀ with
  | relu _ _ => simp [UHATLayer.reverse] at hA
  | attn A₀ =>
    simp only [UHATLayer.reverse, UHATLayer.attn.injEq] at hA
    subst hA
    obtain ⟨hm, hτ⟩ := h (.attn A₀) hL₀ A₀ rfl
    exact ⟨by simp [hm], by simp [hτ]⟩

/-- Canonical empty-language UHAT over alphabet `Fin alphSize` (for `0 < alphSize`). -/
@[expose, simps] def emptyUHAT (alphSize : ℕ) : UHAT where
  alphSize := alphSize
  embDim := 1
  emb := List.replicate alphSize [0]
  layers := []
  accept := [0]
  outputPos := .last

theorem wellFormed_emptyUHAT {alphSize : ℕ} (h : 0 < alphSize) :
    (emptyUHAT alphSize).WellFormed := by
  refine ⟨h, Nat.one_pos, by simp [emptyUHAT], ?_, trivial, by
    simp [emptyUHAT, UHAT.outDim_eq_layersOutDim]⟩
  intro v hv
  simp only [emptyUHAT, List.mem_replicate] at hv
  simp [emptyUHAT, hv.2]

theorem language_emptyUHAT (alphSize : ℕ) : (emptyUHAT alphSize).language = 0 := by
  ext w
  change (∃ h : 0 < w.length,
      0 < dotProd (emptyUHAT alphSize).accept
        (((emptyUHAT alphSize).eval w).getD
          ((emptyUHAT alphSize).outputPos.index w.length h).val [])) ↔ False
  simp only [iff_false, not_exists]
  intro h
  have hvec : ((emptyUHAT alphSize).eval w).getD
      ((emptyUHAT alphSize).outputPos.index w.length h).val [] = [0] := by
    have hlen : w.length - 1 < ((emptyUHAT alphSize).eval w).length := by
      rw [UHAT.length_eval]; omega
    change ((emptyUHAT alphSize).eval w).getD (w.length - 1) [] = [0]
    rw [getD_eq_getElem _ _ hlen]
    have hmap : (emptyUHAT alphSize).eval w =
        w.map (fun a ↦ (emptyUHAT alphSize).emb.getD a.val [0]) := rfl
    simp only [hmap, List.getElem_map]
    have ha : (w[w.length - 1]'(by omega)).val < (emptyUHAT alphSize).emb.length := by
      simp only [emptyUHAT, List.length_replicate]
      exact (w[w.length - 1]'(by omega)).isLt
    rw [getD_eq_getElem _ _ ha]
    simp [emptyUHAT]
  rw [hvec]
  simp [emptyUHAT]

end Papers.arxiv_2510_19315
