module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.PlanarClean
public import Papers.arxiv_2506_03319.PlanarUnlockBase

import Mathlib.Data.Finset.Card

/-!
# Unlocking Pairs of $2$-Classes of Size at Least `5`: Phase 1 and $3$-Clean Activation

This module formalizes the first part of Lemma `\label{lem:locked_classes3}` in Section 3.5
(`\label{sec:weaklyclean}`) of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for
Independent Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`): shared token-jumping
combinators, the symmetric Phase 1 pair-clearing theorem for two size-`≥ 5` $2$-classes sharing a
key vertex, and Phase 3 activation when the clean target set `I` is $3$-clean.

## Main declarations

- `reach_clear_pair_five`: symmetric Phase 1 pair-clearing engine reconfiguring `I_s` to clear
  two size-`≥ 5` $2$-classes `Y_A = {x, y}` and `Y_B = {x, y'}` in both orientations.
- `activate_when_eq_first`, `align_pair_into_subsets`: reusable Phase 2 alignment helpers.
- `unlock_pair_five_activate_threeClean`: Phase 3 activation of a locked $3$-clean witness class
  `Y_C` from an unlockable pair of size-`≥ 5` $2$-classes sharing a key vertex.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 3.5 (`sec:weaklyclean`, L1436--1565).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 0. Shared Token-Jumping Combinators -/

section Helpers

variable {V : Type*} [DecidableEq V]

private lemma isIndepSet_insert_erase' {G : SimpleGraph V} {J : Finset V} {v w : V}
    (hJ : G.IsIndepSet (J : Set V)) (hno : ∀ u ∈ J.erase v, ¬ G.Adj u w) :
    G.IsIndepSet ((insert w (J.erase v) : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
  exacts [hpq rfl, hno q hq' hadj.symm, hno p hp' hadj,
    hJ (mem_of_mem_erase hp') (mem_of_mem_erase hq') hpq hadj]

/-- Union of two independent sets with no cross-edges is independent. -/
lemma isIndepSet_union_anti {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsIndepSet ((A ∪ B : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_union.mp hp with hpA | hpB <;> rcases mem_union.mp hq with hqA | hqB
  exacts [hA hpA hqA hpq hadj, hno p hpA q hqB hadj, hno q hqA p hpB hadj.symm, hB hpB hqB hpq hadj]

private lemma tokenJump_move' {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hS : G.IsIndepSet (S : Set V)) (hu : u ∈ S) (hv : v ∉ S)
    (hno : ∀ w ∈ S, w ≠ u → ¬ G.Adj w v) : TokenJumpAdj G S (insert v (S.erase u)) :=
  TokenJumpAdj.of_insert_erase hS
    (isIndepSet_insert_erase' hS fun w hw ↦ hno w (mem_of_mem_erase hw) (mem_erase.mp hw).1) hu hv

/-- Single token jump moving `u ∈ I_s \ R` onto `v ∉ I_s ∪ Add`. -/
lemma tokenJump_from_base' {G : SimpleGraph V} {I_s R Add : Finset V}
    {u v : V} (hInd : G.IsIndepSet (((I_s \ R) ∪ Add : Finset V) : Set V))
    (hdisj : Disjoint I_s Add) (huIs : u ∈ I_s) (huR : u ∉ R) (hvIs : v ∉ I_s) (hvAdd : v ∉ Add)
    (hnoIs : ∀ w ∈ I_s, w ∉ R → w ≠ u → ¬ G.Adj w v) (hnoAdd : ∀ w ∈ Add, ¬ G.Adj w v) :
    TokenJumpAdj G ((I_s \ R) ∪ Add) ((I_s \ insert u R) ∪ insert v Add) := by
  have heq : insert v (((I_s \ R) ∪ Add).erase u) = (I_s \ insert u R) ∪ insert v Add := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdisj huIs), sdiff_insert,
      union_insert]
  rw [← heq]
  exact tokenJump_move' hInd (mem_union_left _ (mem_sdiff.mpr ⟨huIs, huR⟩))
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hvIs (mem_sdiff.mp h1).1) hvAdd)
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 ↦ hnoIs w (mem_sdiff.mp h1).1 (mem_sdiff.mp h1).2 hwu) (hnoAdd w)

/-- Single token jump moving `u ∈ Add` onto `v ∉ I_s ∪ Add` while keeping `I_s \ R` fixed. -/
lemma tokenJump_in_add' {G : SimpleGraph V} {I_s R Add : Finset V}
    {u v : V} (hInd : G.IsIndepSet (((I_s \ R) ∪ Add : Finset V) : Set V))
    (hdisj : Disjoint I_s Add) (huAdd : u ∈ Add) (hvIs : v ∉ I_s) (hvAdd : v ∉ Add)
    (hnoIs : ∀ w ∈ I_s, w ∉ R → ¬ G.Adj w v) (hnoAdd : ∀ w ∈ Add, w ≠ u → ¬ G.Adj w v) :
    TokenJumpAdj G ((I_s \ R) ∪ Add) ((I_s \ R) ∪ insert v (Add.erase u)) := by
  have heq : insert v (((I_s \ R) ∪ Add).erase u) = (I_s \ R) ∪ insert v (Add.erase u) := by
    rw [erase_union_distrib,
      erase_eq_of_notMem fun h ↦ disjoint_right.mp hdisj huAdd (mem_sdiff.mp h).1, union_insert]
  rw [← heq]
  exact tokenJump_move' hInd (mem_union_right _ huAdd)
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hvIs (mem_sdiff.mp h1).1) hvAdd)
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 ↦ hnoIs w (mem_sdiff.mp h1).1 (mem_sdiff.mp h1).2) (fun h2 ↦ hnoAdd w h2 hwu)

/-- Single token jump returning `u ∈ Add` back to `v ∈ I_s ∩ R`. -/
lemma tokenJump_to_base' {G : SimpleGraph V} {I_s R Add : Finset V}
    {u v : V} (hInd : G.IsIndepSet (((I_s \ R) ∪ Add : Finset V) : Set V))
    (hIs : G.IsIndepSet (I_s : Set V)) (hdisj : Disjoint I_s Add)
    (huAdd : u ∈ Add) (hvIs : v ∈ I_s) (hvR : v ∈ R)
    (hnoAdd : ∀ w ∈ Add, w ≠ u → ¬ G.Adj w v) :
    TokenJumpAdj G ((I_s \ R) ∪ Add) ((I_s \ R.erase v) ∪ Add.erase u) := by
  have heq : insert v (((I_s \ R) ∪ Add).erase u) = (I_s \ R.erase v) ∪ Add.erase u := by
    rw [erase_union_distrib,
      erase_eq_of_notMem fun h ↦ disjoint_right.mp hdisj huAdd (mem_sdiff.mp h).1, ← insert_union]
    congr 1; ext w; simp only [mem_insert, mem_sdiff, mem_erase]
    exact ⟨fun h ↦ h.elim (fun e ↦ ⟨e ▸ hvIs, fun h' ↦ h'.1 e⟩)
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h' ↦ h2 h'.2⟩,
      fun ⟨h1, h2⟩ ↦ if hwv : w = v then Or.inl hwv else Or.inr ⟨h1, fun hR ↦ h2 ⟨hwv, hR⟩⟩⟩
  rw [← heq]
  exact tokenJump_move' hInd (mem_union_right _ huAdd)
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ (mem_sdiff.mp h1).2 hvR) (disjoint_left.mp hdisj hvIs))
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 hadj ↦ hIs (mem_sdiff.mp h1).1 hvIs hadj.ne hadj) (fun h2 ↦ hnoAdd w h2 hwu)

/-- Returns at most one auxiliary token `W` back to `M ⊆ I_s ∩ R` while keeping `F` in place. -/
lemma return_le_one {G : SimpleGraph V}
    {I_s R W F M : Finset V} (hIs : G.IsIndepSet (I_s : Set V))
    (hInd : G.IsIndepSet (((I_s \ R) ∪ (W ∪ F) : Finset V) : Set V))
    (hdisj_Is : Disjoint I_s (W ∪ F)) (hdisj_WF : Disjoint W F)
    (hM_sub_Is : M ⊆ I_s) (hM_sub_R : M ⊆ R)
    (hM_card : M.card = W.card) (hM_le1 : M.card ≤ 1)
    (hF_no_M : ∀ f ∈ F, ∀ m ∈ M, ¬ G.Adj f m) :
    TokenJumpReachable G ((I_s \ R) ∪ (W ∪ F)) ((I_s \ (R \ M)) ∪ F) := by
  rcases Nat.eq_zero_or_pos M.card with h0 | hpos
  · simp [card_eq_zero.mp h0, card_eq_zero.mp (show W.card = 0 by omega)]
  · obtain ⟨m, hm_eq⟩ := card_eq_one.mp (show M.card = 1 by omega)
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (show W.card = 1 by omega)
    have hmM : m ∈ M := hm_eq ▸ mem_singleton_self m
    have hwW : w ∈ W := hw_eq ▸ mem_singleton_self w
    have hstep := tokenJump_to_base' hInd hIs hdisj_Is (mem_union_left _ hwW)
      (hM_sub_Is hmM) (hM_sub_R hmM) fun x hx hne hadj ↦ (mem_union.mp hx).elim
        (fun hW ↦ hne (mem_singleton.mp (hw_eq ▸ hW))) (fun hF ↦ hF_no_M x hF m hmM hadj)
    rw [show R.erase m = R \ M by rw [hm_eq, sdiff_singleton_eq_erase],
      show (W ∪ F).erase w = F by
        rw [hw_eq, erase_union_distrib, erase_singleton, empty_union,
          erase_eq_of_notMem (disjoint_left.mp hdisj_WF hwW)]] at hstep
    exact .single hstep

/-- Three-jump buffer return routing `{wb, wc}` via `buf` back to `{m₁, m₂} ⊆ I_s ∩ R`. -/
lemma return_pair_buf {G : SimpleGraph V}
    {I_s R F : Finset V} {wb wc buf m₁ m₂ : V} (hIs : G.IsIndepSet (I_s : Set V))
    (hInd : G.IsIndepSet (((I_s \ R) ∪ ({wb, wc} ∪ F) : Finset V) : Set V))
    (hwbc : wb ≠ wc) (hm12 : m₁ ≠ m₂)
    (hdisj_Is : Disjoint I_s ({wb, wc} ∪ F)) (hdisj_WF : Disjoint ({wb, wc} : Finset V) F)
    (hbufIs : buf ∉ I_s) (hbufF : buf ∉ F) (hbufW : buf ∉ ({wb, wc} : Finset V))
    (hm₁Is : m₁ ∈ I_s) (hm₂Is : m₂ ∈ I_s) (hm₁R : m₁ ∈ R) (hm₂R : m₂ ∈ R)
    (hbuf_no_Is : ∀ u ∈ I_s, u ∉ R → ¬ G.Adj u buf)
    (hbuf_no_Add : ∀ x ∈ ({wb, wc} ∪ F : Finset V), ¬ G.Adj x buf)
    (hbuf_no_m₁ : ¬ G.Adj buf m₁)
    (hF_no_m₁ : ∀ f ∈ F, ¬ G.Adj f m₁) (hF_no_m₂ : ∀ f ∈ F, ¬ G.Adj f m₂) :
    TokenJumpReachable G ((I_s \ R) ∪ ({wb, wc} ∪ F)) ((I_s \ (R \ {m₁, m₂})) ∪ F) := by
  have hwbF : wb ∉ F := disjoint_left.mp hdisj_WF (by simp)
  have hwcF : wc ∉ F := disjoint_left.mp hdisj_WF (by simp)
  have hbuf_wc : buf ≠ wc := fun h ↦ hbufW (h ▸ by simp)
  have hstep1 := tokenJump_in_add' hInd hdisj_Is (mem_union_left _ (mem_insert_self _ _)) hbufIs
    (fun h ↦ (mem_union.mp h).elim hbufW hbufF) hbuf_no_Is (fun x hx _ ↦ hbuf_no_Add x hx)
  rw [show insert buf (({wb, wc} ∪ F : Finset V).erase wb) = insert wc (insert buf F) by
    rw [erase_union_distrib, erase_insert (by simp [hwbc]), erase_eq_of_notMem hwbF,
      singleton_union, insert_comm]] at hstep1
  have hdisj1 : Disjoint I_s (insert wc (insert buf F)) := disjoint_insert_right.mpr
    ⟨fun h ↦ disjoint_left.mp hdisj_Is h (mem_union_left _ (by simp)),
     disjoint_insert_right.mpr ⟨hbufIs, hdisj_Is.mono_right subset_union_right⟩⟩
  have hstep2 := tokenJump_to_base' hstep1.isIndepSet_right hIs hdisj1 (mem_insert_self _ _)
    hm₁Is hm₁R fun x hx hne hadj ↦ (mem_insert.mp hx).elim hne fun hx' ↦ (mem_insert.mp hx').elim
      (fun h ↦ hbuf_no_m₁ (h ▸ hadj)) (fun hF ↦ hF_no_m₁ x hF hadj)
  rw [erase_insert (fun h ↦ (mem_insert.mp h).elim hbuf_wc.symm hwcF)] at hstep2
  have hstep3 := tokenJump_to_base' hstep2.isIndepSet_right hIs
    (hdisj1.mono_right (subset_insert wc _)) (mem_insert_self _ _) hm₂Is
    (mem_erase.mpr ⟨hm12.symm, hm₂R⟩)
    fun x hx hne hadj ↦ (mem_insert.mp hx).elim hne (fun hxF ↦ hF_no_m₂ x hxF hadj)
  rw [show (R.erase m₁).erase m₂ = R \ {m₁, m₂} by rw [sdiff_insert, sdiff_singleton_eq_erase,
    erase_right_comm], erase_insert hbufF] at hstep3
  exact ((TokenJumpReachable.single hstep1).trans (.single hstep2)).trans (.single hstep3)

/-- Two non-adjacent vertices form an independent pair. -/
lemma isIndepSet_pair' {G : SimpleGraph V} {a b : V} (hnadj : ¬ G.Adj a b) :
    G.IsIndepSet (({a, b} : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
  exacts [hpq rfl, hnadj (mem_singleton.mp hq' ▸ hadj), hnadj (mem_singleton.mp hp' ▸ hadj.symm),
    hpq ((mem_singleton.mp hp').trans (mem_singleton.mp hq').symm)]

/-- Subset witness `{a, b} ⊆ S` from `a ∈ S` and `b ∈ S`. -/
lemma pair_sub {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset V) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)

/-- Extracts the second element of a $2$-element `Finset` containing `a`. -/
lemma pair_eq_of_mem_two {Y : Finset V} {a : V}
    (hY : Y.card = 2) (ha : a ∈ Y) : ∃ b ∈ Y, b ≠ a ∧ Y = {a, b} := by
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp (show (Y.erase a).card = 1 by rw [card_erase_of_mem ha, hY])
  have hb_mem : b ∈ Y.erase a := hb_eq ▸ mem_singleton_self b
  exact ⟨b, mem_of_mem_erase hb_mem, (mem_erase.mp hb_mem).1, by rw [← insert_erase ha, hb_eq]⟩

private lemma head_getElem_zero' {α : Type*} {L : List α} {a : α}
    (hhead : L.head? = some a) (h0 : 0 < L.length) : L[0] = a := by
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos h0), Option.some.injEq,
    List.head_eq_getElem_zero] at hhead; exact hhead

variable [Fintype V]

/-- No vertex of `projClass G X Y` belongs to `I_s ⊆ X`. -/
lemma not_mem_Is_of_proj {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {v : V} (hIsX : I_s ⊆ X) (hv : v ∈ projClass G X Y) : v ∉ I_s :=
  fun h ↦ (mem_projClass_iff.mp hv).1 (hIsX h)

/-- Any subset `W ⊆ projClass G X Y` is disjoint from `I_s ⊆ X`. -/
lemma disj_Is_of_sub_proj {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y W : Finset V} (hIsX : I_s ⊆ X) (hW : W ⊆ projClass G X Y) : Disjoint I_s W :=
  disjoint_left.mpr fun _ huIs huW ↦ not_mem_Is_of_proj hIsX (hW huW) huIs

/-- A vertex `u ∈ I_s ⊆ X` outside `Y = {a, b}` is non-adjacent to every `v ∈ projClass G X Y`. -/
lemma not_adj_of_proj_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {a b v u : V} (hIsX : I_s ⊆ X) (hY : Y = {a, b})
    (hv : v ∈ projClass G X Y) (hu : u ∈ I_s) (hua : u ≠ a) (hub : u ≠ b) : ¬ G.Adj u v :=
  fun hadj ↦ by
    have h := (adj_iff_mem_of_mem_projClass hv (hIsX hu)).mp hadj.symm; rw [hY] at h
    exact (mem_insert.mp h).elim hua (fun h' ↦ hub (mem_singleton.mp h'))

private lemma exists_indep_pair_twoClass' {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y S : Finset V} (hY : Y.card = 2)
    (hSsub : S ⊆ projClass G X Y) (hC5 : 5 ≤ (projClass G X Y).card) (hS3 : 3 ≤ S.card) :
    ∃ u v : V, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ G.Adj u v := by
  have hex : ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ 2 ≤ I.card := by
    by_cases heq : S = projClass G X Y
    · subst heq; obtain ⟨I, hIS, hIind, _⟩ :=
        exists_isIndepSet_twoClass_two_mul_card_add_one_ge hG hY
      exact ⟨I, hIS, hIind, by omega⟩
    · obtain ⟨I, hIS, hIind, _⟩ := exists_isIndepSet_ssubset_twoClass_two_mul_card_ge hG hY
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, heq⟩)
      exact ⟨I, hIS, hIind, by omega⟩
  obtain ⟨I, hIS, hIind, hI2⟩ := hex; obtain ⟨P, hPI, hP2⟩ := exists_subset_card_eq hI2
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP2
  exact ⟨u, v, hIS (hPI (by simp)), hIS (hPI (by simp)), huv,
    hIind (hPI (by simp)) (hPI (by simp)) huv⟩

/-- Identifies a locked $2$-class key pair `Y ⊆ I_s` with `{j₁, j₂}` from `IsWeaklyGreedyWith`. -/
lemma keyPair_eq_of_wg {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hY : Y ∈ twoClassKeys G X) (hYlock : Y ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂) (hi₁ : i₁ ∈ projClass G X Y) :
    Y = {j₁, j₂} := by
  obtain ⟨_, _, _, _, _, hjne, _, _, _, hgr⟩ := isWeaklyGreedyWith_iff.mp hwg
  have hsub : Y ⊆ ({j₁, j₂} : Finset V) := fun y hy ↦ by
    by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
    exact (isGreedy_iff.mp hgr).1 (mem_union_right _ (mem_insert_self _ _))
      (mem_union_left _ (mem_erase.mpr ⟨hnot.2, mem_erase.mpr ⟨hnot.1, hYlock hy⟩⟩))
      (adj_of_mem_projClass hi₁ hy).ne (adj_of_mem_projClass hi₁ hy)
  have := (mem_twoClassKeys_iff.mp hY).2.1; have := card_pair hjne
  exact eq_of_subset_of_card_le hsub (by omega)

private lemma reconfig_pair_with_static {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s R Y_A Y_B W_A W_A' W_B W_B' : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYA : Y_A ∈ twoClassKeys G X) (hYB : Y_B ∈ twoClassKeys G X) (hne : Y_A ≠ Y_B)
    (hA5 : 5 ≤ (projClass G X Y_A).card) (hB5 : 5 ≤ (projClass G X Y_B).card)
    (hAB_R : Y_A ∪ Y_B ⊆ R)
    (hWA : W_A ⊆ projClass G X Y_A) (hWA' : W_A' ⊆ projClass G X Y_A)
    (hWB : W_B ⊆ projClass G X Y_B) (hWB' : W_B' ⊆ projClass G X Y_B)
    (hWAi : G.IsIndepSet (W_A : Set V)) (hWA'i : G.IsIndepSet (W_A' : Set V))
    (hWBi : G.IsIndepSet (W_B : Set V)) (hWB'i : G.IsIndepSet (W_B' : Set V))
    (hcA : W_A.card = W_A'.card) (hcB : W_B.card = W_B'.card)
    (hleA : W_A.card ≤ 2) (hleB : W_B.card ≤ 2)
    (hanti : IsAnticomplete G W_A W_B) (hanti' : IsAnticomplete G W_A' W_B') :
    TokenJumpReachable G ((I_s \ R) ∪ (W_A ∪ W_B)) ((I_s \ R) ∪ (W_A' ∪ W_B')) := by
  have hwithin := tokenJumpReachableWithin_pair_twoClass_of_anticomplete hG hYA hYB hne hA5 hB5
    hWA hWA' hWB hWB' hWAi hWA'i hWBi hWB'i hcA hcB hleA hleB hanti hanti'
  have hlift := tokenJumpReachableWithin_union_of_anticomplete hwithin
    (hIs.mono (coe_subset.mpr sdiff_subset))
    (Set.disjoint_left.mpr fun u huF huAB ↦ (mem_union.mp huAB).elim
      (fun hA ↦ not_mem_Is_of_proj hIsX hA (mem_sdiff.mp huF).1)
      (fun hB ↦ not_mem_Is_of_proj hIsX hB (mem_sdiff.mp huF).1))
    (fun f hf s hs hadj ↦ by
      obtain ⟨hfIs, hfR⟩ := mem_sdiff.mp hf
      rcases mem_union.mp hs with hsA | hsB
      · exact hfR (hAB_R (mem_union_left _
          ((adj_iff_mem_of_mem_projClass hsA (hIsX hfIs)).mp hadj.symm)))
      · exact hfR (hAB_R (mem_union_right _
          ((adj_iff_mem_of_mem_projClass hsB (hIsX hfIs)).mp hadj.symm))))
  simpa [union_comm] using hlift.tokenJumpReachable

omit [DecidableEq V] [Fintype V] in
/-- Connected star helper for `G.induce (S : Set V)` when `c ∈ S` dominates `S.erase c`. -/
lemma preconnected_induce_star_finset {G : SimpleGraph V} {c : V} {S : Finset V}
    (hc : c ∈ S) (hadj : ∀ u ∈ S, u ≠ c → G.Adj c u) : (G.induce (S : Set V)).Preconnected := by
  classical
  intro a b
  let cSub : (S : Set V) := ⟨c, hc⟩
  have hreach : ∀ w : (S : Set V), (G.induce (S : Set V)).Reachable cSub w := fun w ↦
    if hwc : w.1 = c then by rw [show w = cSub from Subtype.ext hwc]
    else Adj.reachable (hadj w.1 w.2 hwc)
  exact (hreach a).symm.trans (hreach b)

end Helpers

/-! ### 1. Phase 1: Symmetric Pair-Clearing Engine for Two Size-`≥ 5` $2$-Classes -/

section Phase1PairFive

variable {V : Type*} [Fintype V] [DecidableEq V]

private def PairFivePred (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Prop :=
  Y ∈ twoClassKeys G X ∧ 5 ≤ (projClass G X Y).card ∧
    ∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty

private lemma pairFivePred_of_witness {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y Y' : Finset V} (hY : Y ∈ twoClassKeys G X) (h5 : 5 ≤ (projClass G X Y).card)
    (hY' : Y' ∈ twoClassKeys G X) (hne : Y' ≠ Y) (h5' : 5 ≤ (projClass G X Y').card)
    (hinter : (Y ∩ Y').Nonempty) : PairFivePred G X Y' :=
  ⟨hY', h5', Y, hY, hne.symm, h5, by rwa [inter_comm]⟩

private lemma clear_pair_of_nontrivial_unlock {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y_A Y_B Z A₀ B₀ : Finset V} {L : List (Finset V)} {I' : Finset V}
    (hlen : 2 ≤ L.length) {x y y' x_last z_last : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYA : Y_A ∈ twoClassKeys G X) (hYB : Y_B ∈ twoClassKeys G X)
    (hYA_eq : Y_A = {x, y}) (hYB_eq : Y_B = {x, y'}) (hy'_not_YA : y' ∉ Y_A)
    (hseq : IsTokenJumpSeq G L) (hhead : L.head? = some I_s) (hlast : L.getLast? = some I')
    (hYA_prev : Y_A ⊆ L[L.length - 2]'(by omega))
    (hYB_prev : Y_B ⊆ L[L.length - 2]'(by omega))
    (hx_last : x_last ∈ Y_A) (hz_prev : z_last ∉ L[L.length - 2]'(by omega))
    (hI'_eq : I' = insert z_last ((L[L.length - 2]'(by omega)).erase x_last))
    (hzZ : z_last ∈ Z)
    (hZ_disj : Disjoint Z (projClass G X Y_A ∪ projClass G X Y_B ∪ Y_A ∪ Y_B))
    (hout : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ Z → (w ∈ L[i] ↔ w ∈ I_s))
    (hmoves : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ Z ∧ v ∈ Z)
    (hA₀ : A₀ ⊆ projClass G X Y_A) (hB₀ : B₀ ⊆ projClass G X Y_B)
    (hAB_anti : IsAnticomplete G A₀ B₀)
    (hAZ_anti : IsAnticomplete G A₀ Z) (hBZ_anti : IsAnticomplete G B₀ Z)
    {a₁ b₁ c₃ : V} (ha₁ : a₁ ∈ A₀) (hb₁ : b₁ ∈ B₀)
    (hc₃_mem : c₃ ∈ A₀ ∨ c₃ ∈ B₀) (hc₃_ne_a : c₃ ≠ a₁) (hc₃_ne_b : c₃ ≠ b₁)
    (hc₃_nadj_a : ¬ G.Adj a₁ c₃) (hc₃_nadj_b : ¬ G.Adj b₁ c₃) :
    TokenJumpReachable G I_s ((I_s \ (Y_A ∪ Y_B)) ∪ {a₁, b₁, c₃}) := by
  set J_prev : Finset V := L[L.length - 2]'(by omega)
  have hreach_I' := tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr ⟨L, hseq, hhead, hlast⟩
  obtain ⟨x_oth, hx_oth_YA, hx_oth_ne, hYA_pair'⟩ :=
    pair_eq_of_mem_two (mem_twoClassKeys_iff.mp hYA).2.1 hx_last
  have hYA_pair : Y_A = {x_oth, x_last} := hYA_pair'.trans (pair_comm x_last x_oth)
  have hprev_sub : ∀ u ∈ J_prev, u ∈ Z ∨ u ∈ I_s := fun u hu ↦
    if huZ : u ∈ Z then Or.inl huZ else Or.inr ((hout (L.length - 2) (by omega) u huZ).mp hu)
  have hZA : Disjoint Z (projClass G X Y_A) :=
    hZ_disj.mono_right ((subset_union_left.trans subset_union_left).trans subset_union_left)
  have hZB : Disjoint Z (projClass G X Y_B) :=
    hZ_disj.mono_right ((subset_union_right.trans subset_union_left).trans subset_union_left)
  have hZYA : Disjoint Z Y_A := hZ_disj.mono_right (subset_union_right.trans subset_union_left)
  have hZYB : Disjoint Z Y_B := hZ_disj.mono_right subset_union_right
  have hw_not_I' : ∀ w ∈ projClass G X Y_A ∪ projClass G X Y_B, w ∉ I' := fun w hw hwI' ↦ by
    have hwZ : w ∉ Z := fun hZ ↦ (mem_union.mp hw).elim
      (disjoint_left.mp hZA hZ) (disjoint_left.mp hZB hZ)
    rcases mem_insert.mp (hI'_eq ▸ hwI') with rfl | hwP
    · exact hwZ hzZ
    · rcases hprev_sub w (mem_of_mem_erase hwP) with hZ | hIs_w
      · exact hwZ hZ
      · exact (mem_union.mp hw).elim (fun h ↦ not_mem_Is_of_proj hIsX h hIs_w)
          (fun h ↦ not_mem_Is_of_proj hIsX h hIs_w)
  have hstep1 := tokenJump_move' (hreach_I'.isIndepSet_right hIs)
    (hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hx_oth_ne, hYA_prev hx_oth_YA⟩))
    (hw_not_I' a₁ (mem_union_left _ (hA₀ ha₁)))
    (fun u hu hux hadj ↦ by
      rcases mem_insert.mp (hI'_eq ▸ hu) with rfl | hu'
      · exact (isAnticomplete_iff.mp hAZ_anti).2 a₁ ha₁ u hzZ hadj.symm
      · obtain ⟨hul, huP⟩ := mem_erase.mp hu'
        rcases hprev_sub u huP with huZ | huIs
        · exact (isAnticomplete_iff.mp hAZ_anti).2 a₁ ha₁ u huZ hadj.symm
        · exact not_adj_of_proj_pair hIsX hYA_pair (hA₀ ha₁) huIs hux hul hadj)
  set J₁ := insert a₁ (I'.erase x_oth)
  have hy'_J₁ : y' ∈ J₁ := mem_insert_of_mem (mem_erase.mpr
    ⟨fun h ↦ hy'_not_YA (h ▸ hx_oth_YA),
     hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hy'_not_YA (h ▸ hx_last),
       hYB_prev (hYB_eq ▸ by simp)⟩)⟩)
  have hb₁_not_J₁ : b₁ ∉ J₁ := fun h ↦ (mem_insert.mp h).elim
    (fun e ↦ disjoint_left.mp (isAnticomplete_iff.mp hAB_anti).1 ha₁ (e ▸ hb₁))
    (fun h' ↦ hw_not_I' b₁ (mem_union_right _ (hB₀ hb₁)) (mem_of_mem_erase h'))
  have hx_not_J₁ : x ∉ J₁ := fun h ↦ by
    rcases mem_insert.mp h with rfl | hx'
    · exact not_mem_Is_of_proj hIsX (hA₀ ha₁)
        ((hout (L.length - 2) (by omega) x
          (disjoint_right.mp hZYA (hYA_eq ▸ by simp))).mp (hYA_prev (hYA_eq ▸ by simp)))
    · obtain ⟨hxo, hxI'⟩ := mem_erase.mp hx'
      rcases mem_insert.mp (hI'_eq ▸ hxI') with hxz | hxl
      · exact disjoint_left.mp hZYA (hxz ▸ hzZ) (hYA_eq ▸ by simp)
      · have hxYA : x ∈ Y_A := hYA_eq ▸ by simp
        rw [hYA_pair] at hxYA
        rcases mem_insert.mp hxYA with rfl | h2
        · exact hxo rfl
        · exact (mem_erase.mp hxl).1 (mem_singleton.mp h2)
  have hstep2 := tokenJump_move' hstep1.isIndepSet_right hy'_J₁ hb₁_not_J₁
    (fun u hu huy' hadj ↦ by
      rcases mem_insert.mp hu with hu_eq | hu'
      · subst u; exact (isAnticomplete_iff.mp hAB_anti).2 a₁ ha₁ b₁ hb₁ hadj
      · obtain ⟨huxo, huI'⟩ := mem_erase.mp hu'
        rcases mem_insert.mp (hI'_eq ▸ huI') with hu_z | huP'
        · subst u; exact (isAnticomplete_iff.mp hBZ_anti).2 b₁ hb₁ z_last hzZ hadj.symm
        · obtain ⟨_, huP⟩ := mem_erase.mp huP'
          rcases hprev_sub u huP with huZ | huIs
          · exact (isAnticomplete_iff.mp hBZ_anti).2 b₁ hb₁ u huZ hadj.symm
          · exact not_adj_of_proj_pair hIsX hYB_eq (hB₀ hb₁) huIs
              (fun hux ↦ hx_not_J₁ (hux ▸ mem_insert_of_mem (mem_erase.mpr ⟨huxo, huI'⟩)))
              huy' hadj)
  set J₂ := insert b₁ (J₁.erase y')
  have hz_J₂ : z_last ∈ J₂ := mem_insert_of_mem (mem_erase.mpr
    ⟨fun h ↦ disjoint_left.mp hZYB (h ▸ hzZ) (hYB_eq ▸ by simp),
     mem_insert_of_mem (mem_erase.mpr
       ⟨fun h ↦ disjoint_left.mp hZYA (h ▸ hzZ) hx_oth_YA, hI'_eq ▸ mem_insert_self _ _⟩)⟩)
  have hc₃_AB : c₃ ∈ projClass G X Y_A ∪ projClass G X Y_B :=
    hc₃_mem.elim (fun h ↦ mem_union_left _ (hA₀ h)) (fun h ↦ mem_union_right _ (hB₀ h))
  have hc₃_not_J₂ : c₃ ∉ J₂ := fun h ↦ by
    rcases mem_insert.mp h with rfl | h1
    · exact hc₃_ne_b rfl
    · rcases mem_insert.mp (mem_of_mem_erase h1) with rfl | h2
      · exact hc₃_ne_a rfl
      · exact hw_not_I' c₃ hc₃_AB (mem_of_mem_erase h2)
  have hYAB_not_J₂ : ∀ v ∈ Y_A ∪ Y_B, v ∉ J₂ := fun v hv hvJ₂ ↦ by
    rcases mem_insert.mp hvJ₂ with rfl | hv1
    · exact (mem_union.mp hv).elim
        (fun h ↦ (mem_projClass_iff.mp (hB₀ hb₁)).1 ((mem_twoClassKeys_iff.mp hYA).1 h))
        (fun h ↦ (mem_projClass_iff.mp (hB₀ hb₁)).1 ((mem_twoClassKeys_iff.mp hYB).1 h))
    · obtain ⟨hvy', hvJ₁⟩ := mem_erase.mp hv1
      rcases mem_insert.mp hvJ₁ with rfl | hv2
      · exact (mem_union.mp hv).elim
          (fun h ↦ (mem_projClass_iff.mp (hA₀ ha₁)).1 ((mem_twoClassKeys_iff.mp hYA).1 h))
          (fun h ↦ (mem_projClass_iff.mp (hA₀ ha₁)).1 ((mem_twoClassKeys_iff.mp hYB).1 h))
      · obtain ⟨hvxo, hvI'⟩ := mem_erase.mp hv2
        rcases mem_insert.mp (hI'_eq ▸ hvI') with rfl | hv3
        · exact (mem_union.mp hv).elim (disjoint_left.mp hZYA hzZ) (disjoint_left.mp hZYB hzZ)
        · obtain ⟨hvxl, _⟩ := mem_erase.mp hv3
          rcases mem_union.mp hv with hvA | hvB
          · rw [hYA_pair] at hvA
            exact (mem_insert.mp hvA).elim hvxo (fun h ↦ hvxl (mem_singleton.mp h))
          · rw [hYB_eq] at hvB
            rcases mem_insert.mp hvB with rfl | h
            · exact hx_not_J₁ hvJ₁
            · exact hvy' (mem_singleton.mp h)
  have hstep3 := tokenJump_move' hstep2.isIndepSet_right hz_J₂ hc₃_not_J₂
    (fun u hu huz hadj ↦ by
      rcases mem_insert.mp hu with hu_b | hu1
      · subst u; exact hc₃_nadj_b hadj
      · obtain ⟨_, huJ₁⟩ := mem_erase.mp hu1
        rcases mem_insert.mp huJ₁ with hu_a | hu2
        · subst u; exact hc₃_nadj_a hadj
        · obtain ⟨_, huI'⟩ := mem_erase.mp hu2
          rcases mem_insert.mp (hI'_eq ▸ huI') with hu_z | hu3
          · exact huz hu_z
          · obtain ⟨_, huP⟩ := mem_erase.mp hu3
            rcases hprev_sub u huP with huZ | huIs
            · exact hc₃_mem.elim
                (fun hcA ↦ (isAnticomplete_iff.mp hAZ_anti).2 c₃ hcA u huZ hadj.symm)
                (fun hcB ↦ (isAnticomplete_iff.mp hBZ_anti).2 c₃ hcB u huZ hadj.symm)
            · rcases hc₃_mem with hcA | hcB
              · have huYA := (adj_iff_mem_of_mem_projClass (hA₀ hcA) (hIsX huIs)).mp hadj.symm
                exact hYAB_not_J₂ u (mem_union_left _ huYA) hu
              · have huYB := (adj_iff_mem_of_mem_projClass (hB₀ hcB) (hIsX huIs)).mp hadj.symm
                exact hYAB_not_J₂ u (mem_union_right _ huYB) hu)
  have hJ₃_eq : insert c₃ (J₂.erase z_last) = (J_prev \ (Y_A ∪ Y_B)) ∪ {a₁, b₁, c₃} := by
    have hb₁_ne_z : b₁ ≠ z_last := fun h ↦ disjoint_left.mp hZB (h ▸ hzZ) (hB₀ hb₁)
    have ha₁_ne_z : a₁ ≠ z_last := fun h ↦ disjoint_left.mp hZA (h ▸ hzZ) (hA₀ ha₁)
    have ha₁_ne_y' : a₁ ≠ y' := fun h ↦
      (mem_projClass_iff.mp (hA₀ ha₁)).1 ((mem_twoClassKeys_iff.mp hYB).1 (h ▸ hYB_eq ▸ by simp))
    have hx_mem : x = x_oth ∨ x = x_last := by
      have hxA : x ∈ Y_A := hYA_eq ▸ by simp
      rw [hYA_pair] at hxA; simpa using hxA
    ext w
    simp only [J₂, J₁, hI'_eq, mem_insert, mem_erase, mem_union, mem_sdiff, mem_singleton]
    by_cases hw_c3 : w = c₃
    · subst w; simp
    · by_cases hw_b1 : w = b₁
      · subst w; simp [hb₁_ne_z]
      · by_cases hw_a1 : w = a₁
        · subst w; simp [ha₁_ne_z, ha₁_ne_y']
        · by_cases hw_z : w = z_last
          · subst w; simp [hz_prev, ha₁_ne_z.symm, hb₁_ne_z.symm, hw_c3]
          · have hYAB_iff : (w ∈ Y_A ∨ w ∈ Y_B) ↔ w = x_oth ∨ w = x_last ∨ w = y' := by
              rw [hYA_pair, hYB_eq]
              simp only [mem_insert, mem_singleton]
              constructor
              · rintro ((h | h) | (rfl | h))
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact hx_mem.elim Or.inl (Or.inr ∘ Or.inl)
                · exact Or.inr (Or.inr h)
              · rintro (h | h | h)
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inr h)
            rw [hYAB_iff]
            simp only [hw_c3, hw_b1, hw_a1, hw_z, false_or, or_false, ne_eq, not_false_eq_true,
              true_and]
            push Not
            exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h4, h2, h3, h1⟩,
              fun ⟨h4, h2, h3, h1⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have hW_ind : G.IsIndepSet (({a₁, b₁, c₃} : Finset V) : Set V) := by
    intro p hp q hq hpq hadj
    have hab : ¬ G.Adj a₁ b₁ := (isAnticomplete_iff.mp hAB_anti).2 a₁ ha₁ b₁ hb₁
    simp only [mem_coe, mem_insert, mem_singleton] at hp hq
    rcases hp with hp | hp | hp <;> subst p <;> rcases hq with hq | hq | hq <;> subst q
    exacts [hpq rfl, hab hadj, hc₃_nadj_a hadj, hab hadj.symm, hpq rfl, hc₃_nadj_b hadj,
      hc₃_nadj_a hadj.symm, hc₃_nadj_b hadj.symm, hpq rfl]
  have hW_Z : IsAnticomplete G {a₁, b₁, c₃} Z := by
    rw [isAnticomplete_iff]
    refine ⟨disjoint_left.mpr fun w hw hz ↦ ?_, fun w hw z hz hadj ↦ ?_⟩
    · simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · exact disjoint_left.mp hZA hz (hA₀ ha₁)
      · exact disjoint_left.mp hZB hz (hB₀ hb₁)
      · exact hc₃_mem.elim (fun h ↦ disjoint_left.mp hZA hz (hA₀ h))
          (fun h ↦ disjoint_left.mp hZB hz (hB₀ h))
    · simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · exact (isAnticomplete_iff.mp hAZ_anti).2 a₁ ha₁ z hz hadj
      · exact (isAnticomplete_iff.mp hBZ_anti).2 b₁ hb₁ z hz hadj
      · exact hc₃_mem.elim (fun h ↦ (isAnticomplete_iff.mp hAZ_anti).2 c₃ h z hz hadj)
          (fun h ↦ (isAnticomplete_iff.mp hBZ_anti).2 c₃ h z hz hadj)
  have hW_Is : IsAnticomplete G {a₁, b₁, c₃} (I_s \ (Y_A ∪ Y_B)) := by
    rw [isAnticomplete_iff]
    refine ⟨disjoint_left.mpr fun w hw hu ↦ ?_, fun w hw u hu hadj ↦ ?_⟩
    · have huIs := (mem_sdiff.mp hu).1
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · exact not_mem_Is_of_proj hIsX (hA₀ ha₁) huIs
      · exact not_mem_Is_of_proj hIsX (hB₀ hb₁) huIs
      · exact hc₃_mem.elim (fun h ↦ not_mem_Is_of_proj hIsX (hA₀ h) huIs)
          (fun h ↦ not_mem_Is_of_proj hIsX (hB₀ h) huIs)
    · obtain ⟨huIs, huAB⟩ := mem_sdiff.mp hu
      have hnotA : ∀ v ∈ projClass G X Y_A, ¬ G.Adj v u := fun v hv hvu ↦
        huAB (mem_union_left _ ((adj_iff_mem_of_mem_projClass hv (hIsX huIs)).mp hvu))
      have hnotB : ∀ v ∈ projClass G X Y_B, ¬ G.Adj v u := fun v hv hvu ↦
        huAB (mem_union_right _ ((adj_iff_mem_of_mem_projClass hv (hIsX huIs)).mp hvu))
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · exact hnotA a₁ (hA₀ ha₁) hadj
      · exact hnotB b₁ (hB₀ hb₁) hadj
      · exact hc₃_mem.elim (fun h ↦ hnotA c₃ (hA₀ h) hadj) (fun h ↦ hnotB c₃ (hB₀ h) hadj)
  have hrev := reverse_unlock_prefix_with_static hlen hseq hhead hIs hmoves
    (disjoint_union_left.mpr ⟨hZYA.symm, hZYB.symm⟩) hW_ind hW_Z hW_Is
  exact (((hreach_I'.trans (.single hstep1)).trans (.single hstep2)).trans (.single hstep3)).trans
    (hJ₃_eq ▸ hrev)

/-- Symmetric Phase 1 pair-clearing theorem: if some $2$-class of size at least `5` sharing a key
vertex with a second $2$-class of size at least `5` can be unlocked from `I_s`, then there exist
two distinct $2$-classes `Y_A = {x, y}` and `Y_B = {x, y'}` of size at least `5` such that **for
both orientations** `(Y₁, Y₂) = (Y_A, Y_B)` and `(Y₁, Y₂) = (Y_B, Y_A)`, `I_s` reconfigures to
`(I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂)` with `W₁ ⊆ C_{Y₁}`, `W₂ ⊆ C_{Y₂}`, `IsAnticomplete G W₁ W₂`,
`|W₁| ≤ 2`, `|W₂| ≤ 1`, and `|W₁| + |W₂| = |I_s ∩ (Y₁ ∪ Y₂)|`. -/
theorem reach_clear_pair_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hcan : ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      CanUnlock G I_s Y) :
    ∃ Y_A ∈ twoClassKeys G X, ∃ Y_B ∈ twoClassKeys G X, ∃ x y y' : V,
      Y_A ≠ Y_B ∧ 5 ≤ (projClass G X Y_A).card ∧ 5 ≤ (projClass G X Y_B).card ∧
      Y_A = {x, y} ∧ Y_B = {x, y'} ∧ x ≠ y ∧ x ≠ y' ∧ y ≠ y' ∧
      (∀ Y₁ Y₂ : Finset V, (Y₁ = Y_A ∧ Y₂ = Y_B) ∨ (Y₁ = Y_B ∧ Y₂ = Y_A) →
        ∃ W₁ W₂ : Finset V,
          W₁ ⊆ projClass G X Y₁ ∧ W₂ ⊆ projClass G X Y₂ ∧
          G.IsIndepSet (W₁ : Set V) ∧ G.IsIndepSet (W₂ : Set V) ∧
          IsAnticomplete G W₁ W₂ ∧ W₁.card ≤ 2 ∧ W₂.card ≤ 1 ∧
          W₁.card + W₂.card = (I_s ∩ (Y₁ ∪ Y₂)).card ∧
          TokenJumpReachable G I_s ((I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂))) := by
  obtain ⟨Y₀, hY₀, h5₀, hpair₀, hc₀⟩ := hcan
  obtain ⟨Y_A, L, I', hPYA, hseq, hhead, hlast, hYA_unl, hlocked, hcase⟩ :=
    exists_minimal_unlock_sequence (P := PairFivePred G X) (fun _ h ↦ h.1) hIs
      ⟨Y₀, ⟨hY₀, h5₀, hpair₀⟩, hc₀⟩
  have ⟨hYA, hA5, Y_B, hYB, hBA_ne, hB5, ⟨x, hxAB⟩⟩ := hPYA
  have hPYB : PairFivePred G X Y_B :=
    pairFivePred_of_witness hYA hA5 hYB hBA_ne hB5 ⟨x, hxAB⟩
  have hxYA : x ∈ Y_A := (mem_inter.mp hxAB).1
  have hxYB : x ∈ Y_B := (mem_inter.mp hxAB).2
  have hYA2 := (mem_twoClassKeys_iff.mp hYA).2.1
  have hYB2 := (mem_twoClassKeys_iff.mp hYB).2.1
  obtain ⟨y, _, hy_ne_x, hYA_eq⟩ := pair_eq_of_mem_two hYA2 hxYA
  obtain ⟨y', _, hy'_ne_x, hYB_eq⟩ := pair_eq_of_mem_two hYB2 hxYB
  have hy_ne_y' : y ≠ y' := fun h ↦ hBA_ne (by rw [hYA_eq, hYB_eq, h])
  have hy'_not_YA : y' ∉ Y_A := by rw [hYA_eq]; simp [hy'_ne_x, hy_ne_y'.symm]
  refine ⟨Y_A, hYA, Y_B, hYB, x, y, y', hBA_ne.symm, hA5, hB5, hYA_eq, hYB_eq,
    hy_ne_x.symm, hy'_ne_x.symm, hy_ne_y', ?_⟩
  rcases hcase with ⟨_, hIeq⟩ | ⟨hlen, x_last, z_last, Z, hx_last, _, hz_prev, hI'eq, hzZ, hZconn,
      hZdisj, _, hout, hmoves⟩
  · rw [hIeq] at hYA_unl
    have hle1 : (I_s ∩ Y_A).card ≤ 1 := isUnlocked_iff.mp hYA_unl
    obtain ⟨f, hf_card, hf_anti⟩ := lem_deletion2perclass_all hG (Ys := {Y_A, Y_B}) fun Y hY ↦ by
      rcases mem_insert.mp hY with rfl | h'
      · exact hYA
      · exact (mem_singleton.mp h') ▸ hYB
    have hfA := hf_card Y_A (by simp)
    have hfB := hf_card Y_B (by simp)
    have hAB_anti : IsAnticomplete G (f Y_A) (f Y_B) :=
      hf_anti Y_A (by simp) Y_B (by simp) hBA_ne.symm
    obtain ⟨a₁, ha₁⟩ := card_pos.mp (show 0 < (f Y_A).card by omega)
    obtain ⟨b₁, hb₁⟩ := card_pos.mp (show 0 < (f Y_B).card by omega)
    have hstepA : ∃ W_A ⊆ f Y_A, G.IsIndepSet (W_A : Set V) ∧ W_A.card = (I_s ∩ Y_A).card ∧
        TokenJumpReachable G I_s ((I_s \ Y_A) ∪ W_A) := by
      rcases Nat.eq_zero_or_pos (I_s ∩ Y_A).card with h0 | hpos
      · have hsdiff : I_s \ Y_A = I_s :=
          sdiff_eq_self_iff_disjoint.mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0))
        exact ⟨∅, empty_subset _, by simp, by simp [h0], by simp [hsdiff]⟩
      · obtain ⟨u, hu_eq⟩ := card_eq_one.mp (show (I_s ∩ Y_A).card = 1 by omega)
        have huIs : u ∈ I_s := (mem_inter.mp (hu_eq ▸ mem_singleton_self u)).1
        have hmv := tokenJump_move' hIs huIs (not_mem_Is_of_proj hIsX (hfA.1 ha₁))
          fun w hw hwu hadj ↦ hwu (mem_singleton.mp (hu_eq ▸ mem_inter.mpr
            ⟨hw, (adj_iff_mem_of_mem_projClass (hfA.1 ha₁) (hIsX hw)).mp hadj.symm⟩))
        have heq : insert a₁ (I_s.erase u) = (I_s \ Y_A) ∪ {a₁} := by
          rw [← sdiff_inter_self_left I_s Y_A, hu_eq, sdiff_singleton_eq_erase, union_singleton]
        exact ⟨{a₁}, singleton_subset_iff.mpr ha₁, by simp, by simp [hu_eq], heq ▸ .single hmv⟩
    obtain ⟨W_A, hWA_f, hWA_ind, hWA_card, hreachA⟩ := hstepA
    have hstepB : ∃ W_B ⊆ f Y_B, G.IsIndepSet (W_B : Set V) ∧
        W_B.card ≤ 1 ∧ W_A.card + W_B.card = (I_s ∩ (Y_A ∪ Y_B)).card ∧
        TokenJumpReachable G ((I_s \ Y_A) ∪ W_A) ((I_s \ (Y_A ∪ Y_B)) ∪ (W_A ∪ W_B)) := by
      have hYAB_eq : Y_A ∪ Y_B = insert y' Y_A := by
        ext w; rw [mem_union, mem_insert, hYA_eq, hYB_eq]
        simp only [mem_insert, mem_singleton]; tauto
      by_cases hy'Is : y' ∈ I_s
      · have hmv := tokenJump_from_base' (hreachA.isIndepSet_right hIs)
          (disj_Is_of_sub_proj hIsX (hWA_f.trans hfA.1)) hy'Is hy'_not_YA
          (not_mem_Is_of_proj hIsX (hfB.1 hb₁))
          (fun h ↦ disjoint_left.mp (isAnticomplete_iff.mp hAB_anti).1 (hWA_f h) hb₁)
          (fun w hwIs hwYA hwy' hadj ↦ by
            have hwYB := (adj_iff_mem_of_mem_projClass (hfB.1 hb₁) (hIsX hwIs)).mp hadj.symm
            rw [hYB_eq] at hwYB
            rcases mem_insert.mp hwYB with rfl | h'
            · exact hwYA hxYA
            · exact hwy' (mem_singleton.mp h'))
          (fun w hw ↦ (isAnticomplete_iff.mp hAB_anti).2 w (hWA_f hw) b₁ hb₁)
        have hcard_inter : (I_s ∩ (Y_A ∪ Y_B)).card = (I_s ∩ Y_A).card + 1 := by
          rw [hYAB_eq, inter_insert_of_mem hy'Is,
            card_insert_of_notMem (fun h ↦ hy'_not_YA (mem_inter.mp h).2)]
        rw [← hYAB_eq, show insert b₁ W_A = W_A ∪ {b₁} by rw [union_singleton]] at hmv
        exact ⟨{b₁}, singleton_subset_iff.mpr hb₁, by simp, le_rfl,
          by simp [hWA_card, hcard_inter], .single hmv⟩
      · have hsdiff_eq : I_s \ (Y_A ∪ Y_B) = I_s \ Y_A := by
          rw [hYAB_eq]; ext w; simp only [mem_sdiff, mem_insert]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hA ↦ h2 (Or.inr hA)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun e ↦ hy'Is (e ▸ h1)) h2⟩⟩
        have hinter_eq : I_s ∩ (Y_A ∪ Y_B) = I_s ∩ Y_A := by
          rw [hYAB_eq, inter_insert_of_notMem hy'Is]
        exact ⟨∅, empty_subset _, by simp, by simp, by simp [hWA_card, hinter_eq],
          by simp [hsdiff_eq]⟩
    obtain ⟨W_B, hWB_f, hWB_ind, hWB_le1, hcard_sum, hreachB⟩ := hstepB
    have hreachAB := hreachA.trans hreachB
    have hW_anti : IsAnticomplete G W_A W_B := hAB_anti.mono hWA_f hWB_f
    intro Y₁ Y₂ hor
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst Y₁ Y₂
      exact ⟨W_A, W_B, hWA_f.trans hfA.1, hWB_f.trans hfB.1, hWA_ind, hWB_ind, hW_anti,
        by omega, hWB_le1, hcard_sum, hreachAB⟩
    · subst Y₁ Y₂
      refine ⟨W_B, W_A, hWB_f.trans hfB.1, hWA_f.trans hfA.1, hWB_ind, hWA_ind, hW_anti.symm,
        by omega, by omega, by rw [add_comm, union_comm Y_B Y_A]; exact hcard_sum, ?_⟩
      simpa [union_comm] using hreachAB
  · have hZA := hZdisj Y_A hPYA
    have hZB := hZdisj Y_B hPYB
    have hZ_all : Disjoint Z (projClass G X Y_A ∪ projClass G X Y_B ∪ Y_A ∪ Y_B) :=
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨disjoint_union_right.mpr ⟨hZA.1, hZB.1⟩, hZA.2⟩, hZB.2⟩
    obtain ⟨A₀, B₀, hA₀sub, hA₀card, hB₀sub, hB₀card, hAB_anti, hAZ_anti, hBZ_anti⟩ :=
      lem_deletion2perclass_upd_a hG hYA hYB hBA_ne.symm hZ_all hZconn.preconnected
    obtain ⟨a₁, a₂, ha₁, ha₂, ha12, hanadj⟩ :=
      exists_indep_pair_twoClass' hG hYA2 hA₀sub hA5 (by omega)
    obtain ⟨b₁, b₂, hb₁, hb₂, hb12, hbnadj⟩ :=
      exists_indep_pair_twoClass' hG hYB2 hB₀sub hB5 (by omega)
    have hYA_Is : Y_A ⊆ I_s := head_getElem_zero' hhead (by omega) ▸ hlocked 0 (by omega) Y_A hPYA
    have hYB_Is : Y_B ⊆ I_s := head_getElem_zero' hhead (by omega) ▸ hlocked 0 (by omega) Y_B hPYB
    have hYAB_card : (I_s ∩ (Y_A ∪ Y_B)).card = 3 := by
      rw [inter_eq_right.mpr (union_subset hYA_Is hYB_Is)]
      have heq : Y_A ∪ Y_B = {x, y, y'} := by
        ext w; rw [mem_union, hYA_eq, hYB_eq]; simp only [mem_insert, mem_singleton]; tauto
      rw [heq, card_insert_of_notMem (by simp [hy_ne_x.symm, hy'_ne_x.symm]), card_pair hy_ne_y']
    have hYA_prev := hlocked (L.length - 2) (by omega) Y_A hPYA
    have hYB_prev := hlocked (L.length - 2) (by omega) Y_B hPYB
    intro Y₁ Y₂ hor
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst Y₁ Y₂
      have hr := clear_pair_of_nontrivial_unlock hlen hIsX hIs hYA hYB hYA_eq hYB_eq hy'_not_YA
        hseq hhead hlast hYA_prev hYB_prev hx_last hz_prev hI'eq hzZ hZ_all hout hmoves
        hA₀sub hB₀sub hAB_anti hAZ_anti hBZ_anti ha₁ hb₁ (Or.inl ha₂) ha12.symm
        (fun e ↦ disjoint_left.mp (isAnticomplete_iff.mp hAB_anti).1 ha₂ (e ▸ hb₁))
        hanadj (fun h ↦ (isAnticomplete_iff.mp hAB_anti).2 a₂ ha₂ b₁ hb₁ h.symm)
      have hset : ({a₁, b₁, a₂} : Finset V) = {a₁, a₂} ∪ {b₁} := by
        ext w; simp only [mem_insert, mem_singleton, mem_union]; tauto
      exact ⟨{a₁, a₂}, {b₁}, (pair_sub ha₁ ha₂).trans hA₀sub,
        (singleton_subset_iff.mpr hb₁).trans hB₀sub, isIndepSet_pair' hanadj, by simp,
        hAB_anti.mono (pair_sub ha₁ ha₂) (singleton_subset_iff.mpr hb₁),
        by rw [card_pair ha12], by simp,
        by rw [card_pair ha12, card_singleton, hYAB_card], hset ▸ hr⟩
    · subst Y₁ Y₂
      have hr := clear_pair_of_nontrivial_unlock hlen hIsX hIs hYA hYB hYA_eq hYB_eq hy'_not_YA
        hseq hhead hlast hYA_prev hYB_prev hx_last hz_prev hI'eq hzZ hZ_all hout hmoves
        hA₀sub hB₀sub hAB_anti hAZ_anti hBZ_anti ha₁ hb₁ (Or.inr hb₂)
        (fun e ↦ disjoint_left.mp (isAnticomplete_iff.mp hAB_anti).1 ha₁ (e ▸ hb₂))
        hb12.symm ((isAnticomplete_iff.mp hAB_anti).2 a₁ ha₁ b₂ hb₂) hbnadj
      have hset : ({a₁, b₁, b₂} : Finset V) = {b₁, b₂} ∪ {a₁} := by
        ext w; simp only [mem_insert, mem_singleton, mem_union]; tauto
      have hYcomm : Y_B ∪ Y_A = Y_A ∪ Y_B := union_comm Y_B Y_A
      exact ⟨{b₁, b₂}, {a₁}, (pair_sub hb₁ hb₂).trans hB₀sub,
        (singleton_subset_iff.mpr ha₁).trans hA₀sub, isIndepSet_pair' hbnadj, by simp,
        hAB_anti.symm.mono (pair_sub hb₁ hb₂) (singleton_subset_iff.mpr ha₁),
        by rw [card_pair hb12], by simp,
        by rw [card_pair hb12, card_singleton, hYcomm, hYAB_card],
        by rw [hYcomm]; exact hset ▸ hr⟩

end Phase1PairFive

/-! ### 2. Phase 2 Alignment and $3$-Clean Phase 3 Activation -/

section ActivatePairFive

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Overlap case `Y_C = Y₁`: when the target $2$-class `Y_C ⊆ I_s` equals `Y₁` inside the cleared
pair `(Y₁, Y₂)` (`Y₁ = {x, y₁}`, `Y₂ = {x, y₂}`), reconfigures `(I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂)`
directly to `(I_s \ Y₁) ∪ {i₁, i₂}`. -/
lemma activate_when_eq_first {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y₁ Y₂ W₁ W₂ : Finset V} {x y₁ y₂ i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X) (hne12 : Y₁ ≠ Y₂)
    (h1_5 : 5 ≤ (projClass G X Y₁).card) (h2_5 : 5 ≤ (projClass G X Y₂).card)
    (hY₁_eq : Y₁ = {x, y₁}) (hY₂_eq : Y₂ = {x, y₂}) (hy12 : y₁ ≠ y₂) (hx_ne_y₂ : x ≠ y₂)
    (hY₁_Is : Y₁ ⊆ I_s)
    (hi₁ : i₁ ∈ projClass G X Y₁) (hi₂ : i₂ ∈ projClass G X Y₁)
    (hi12 : i₁ ≠ i₂) (hi_nadj : ¬ G.Adj i₁ i₂)
    (hW₁ : W₁ ⊆ projClass G X Y₁) (hW₂ : W₂ ⊆ projClass G X Y₂)
    (hW₁i : G.IsIndepSet (W₁ : Set V)) (hW₂i : G.IsIndepSet (W₂ : Set V))
    (hW_anti : IsAnticomplete G W₁ W₂) (hW₁_le2 : W₁.card ≤ 2) (hW₂_le1 : W₂.card ≤ 1)
    (hcard : W₁.card + W₂.card = (I_s ∩ (Y₁ ∪ Y₂)).card)
    (hreach0 : TokenJumpReachable G I_s ((I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂))) :
    TokenJumpReachable G I_s ((I_s \ Y₁) ∪ {i₁, i₂}) := by
  have hY₁2 := (mem_twoClassKeys_iff.mp hY₁).2.1
  have hY₂2 := (mem_twoClassKeys_iff.mp hY₂).2.1
  have hy₂_not_Y₁ : y₂ ∉ Y₁ := by rw [hY₁_eq]; simp [hx_ne_y₂.symm, hy12.symm]
  have hY12_ins : Y₁ ∪ Y₂ = insert y₂ Y₁ := by
    ext w; rw [mem_union, mem_insert, hY₁_eq, hY₂_eq]; simp only [mem_insert, mem_singleton]; tauto
  have hN1_le := rem_CC'_a_card (X := X) hG hY₁2 hY₂2 hne12
  set B₂ := (projClass G X Y₂).filter (fun v ↦ ∃ u ∈ projClass G X Y₁, G.Adj u v)
  let C₂_safe := projClass G X Y₂ \ B₂
  have hsafe_card : 3 ≤ C₂_safe.card := by
    have hs : C₂_safe.card + B₂.card = (projClass G X Y₂).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hB2 : B₂.card ≤ 2 := hN1_le
    omega
  obtain ⟨u₂, hu₂⟩ := card_pos.mp (show 0 < C₂_safe.card by omega)
  have hu₂_Y₂ : u₂ ∈ projClass G X Y₂ := (mem_sdiff.mp hu₂).1
  have hu₂_no_Y₁ : ∀ v ∈ projClass G X Y₁, ¬ G.Adj v u₂ := fun v hv hadj ↦
    (mem_sdiff.mp hu₂).2 (mem_filter.mpr ⟨hu₂_Y₂, v, hv, hadj⟩)
  by_cases hy₂Is : y₂ ∈ I_s
  · have hsum3 : W₁.card + W₂.card = 3 := by
      rw [hcard, hY12_ins, inter_insert_of_mem hy₂Is,
        card_insert_of_notMem (fun h ↦ hy₂_not_Y₁ (mem_inter.mp h).2),
        inter_eq_right.mpr hY₁_Is, hY₁2]
    have hc1 : W₁.card = 2 := by omega
    have hc2 : W₂.card = 1 := by omega
    have hreach1 := hreach0.trans (reconfig_pair_with_static hG hIsX hIs hY₁ hY₂ hne12 h1_5 h2_5
      Subset.rfl hW₁ (pair_sub hi₁ hi₂) hW₂ (singleton_subset_iff.mpr hu₂_Y₂)
      hW₁i (isIndepSet_pair' hi_nadj) hW₂i (by simp)
      (by rw [hc1, card_pair hi12]) (by rw [hc2, card_singleton]) hW₁_le2 (by omega) hW_anti
      (isAnticomplete_iff.mpr ⟨(disjoint_projClass hne12).mono (pair_sub hi₁ hi₂)
        (singleton_subset_iff.mpr hu₂_Y₂),
        fun a ha b hb ↦ mem_singleton.mp hb ▸ hu₂_no_Y₁ a (pair_sub hi₁ hi₂ ha)⟩))
    have hcomm : ({i₁, i₂} : Finset V) ∪ {u₂} = {u₂} ∪ {i₁, i₂} := union_comm _ _
    rw [hcomm] at hreach1
    have hret := return_le_one (M := {y₂}) hIs (hreach1.isIndepSet_right hIs)
      (disjoint_union_right.mpr ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hu₂_Y₂),
        disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
      ((disjoint_projClass hne12).symm.mono (singleton_subset_iff.mpr hu₂_Y₂) (pair_sub hi₁ hi₂))
      (singleton_subset_iff.mpr hy₂Is)
        (singleton_subset_iff.mpr (mem_union_right _ (hY₂_eq ▸ by simp)))
      rfl le_rfl (fun f hf m hm hadj ↦ by
        rw [mem_singleton.mp hm] at hadj
        exact not_adj_of_proj_pair hIsX hY₁_eq (pair_sub hi₁ hi₂ hf) hy₂Is hx_ne_y₂.symm hy12.symm
          hadj.symm)
    have hsdiff_eq : I_s \ ((Y₁ ∪ Y₂) \ {y₂}) = I_s \ Y₁ := by
      rw [hY12_ins, sdiff_singleton_eq_erase, erase_insert hy₂_not_Y₁]
    exact hreach1.trans (hsdiff_eq ▸ hret)
  · have hsum2 : W₁.card + W₂.card = 2 := by
      rw [hcard, hY12_ins, inter_insert_of_notMem hy₂Is, inter_eq_right.mpr hY₁_Is, hY₁2]
    have hsdiff_eq : I_s \ (Y₁ ∪ Y₂) = I_s \ Y₁ := by
      rw [hY12_ins]; ext w; simp only [mem_sdiff, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hA ↦ h2 (Or.inr hA)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.elim (fun e ↦ hy₂Is (e ▸ h1)) h2⟩⟩
    rcases Nat.eq_zero_or_pos W₂.card with hW2_0 | hW2_pos
    · have hc1 : W₁.card = 2 := by omega
      rw [card_eq_zero.mp hW2_0, union_empty, hsdiff_eq] at hreach0
      have hwithin := tokenJumpReachableWithin_twoClass_of_card_add_lt hG hY₁2 hW₁
        (pair_sub hi₁ hi₂) hW₁i (isIndepSet_pair' hi_nadj) (by rw [hc1, card_pair hi12])
        (by rw [hc1, card_pair hi12]; omega)
      have hlift := tokenJumpReachableWithin_union_of_anticomplete hwithin
        (hIs.mono (coe_subset.mpr sdiff_subset))
        (Set.disjoint_left.mpr fun _ hf hs ↦ not_mem_Is_of_proj hIsX hs (mem_sdiff.mp hf).1)
        (fun f hf s hs hadj ↦ (mem_sdiff.mp hf).2
          ((adj_iff_mem_of_mem_projClass hs (hIsX (mem_sdiff.mp hf).1)).mp hadj.symm))
      exact hreach0.trans (by simpa [union_comm] using hlift.tokenJumpReachable)
    · have hc2 : W₂.card = 1 := by omega
      have hc1 : W₁.card = 1 := by omega
      have hr := reconfig_pair_with_static hG hIsX hIs hY₁ hY₂ hne12 h1_5 h2_5
        Subset.rfl hW₁ (singleton_subset_iff.mpr hi₁) hW₂ (singleton_subset_iff.mpr hu₂_Y₂)
        hW₁i (by simp) hW₂i (by simp)
        (by rw [hc1, card_singleton]) (by rw [hc2, card_singleton]) hW₁_le2 (by omega) hW_anti
        (isAnticomplete_iff.mpr ⟨(disjoint_projClass hne12).mono (singleton_subset_iff.mpr hi₁)
          (singleton_subset_iff.mpr hu₂_Y₂),
          fun a ha b hb ↦ by
            rw [mem_singleton.mp ha, mem_singleton.mp hb]; exact hu₂_no_Y₁ i₁ hi₁⟩)
      have hreach1 := hreach0.trans hr
      rw [hsdiff_eq] at hreach1
      have hmv := tokenJump_in_add' (u := u₂) (v := i₂) (hreach1.isIndepSet_right hIs)
        (disjoint_union_right.mpr ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₁),
          disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hu₂_Y₂)⟩)
        (by simp) (not_mem_Is_of_proj hIsX hi₂)
        (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hi12.symm (mem_singleton.mp h1))
          (fun h2 ↦ disjoint_left.mp (disjoint_projClass hne12) hi₂ (mem_singleton.mp h2 ▸ hu₂_Y₂)))
        (fun w hwIs hwY₁ hadj ↦
          hwY₁ ((adj_iff_mem_of_mem_projClass hi₂ (hIsX hwIs)).mp hadj.symm))
        (fun w hw hwu₂ hadj ↦ (mem_union.mp hw).elim
          (fun h1 ↦ hi_nadj (mem_singleton.mp h1 ▸ hadj)) (fun h2 ↦ hwu₂ (mem_singleton.mp h2)))
      have her : insert i₂ (({i₁} ∪ {u₂} : Finset V).erase u₂) = {i₁, i₂} := by
        have hne_u : i₁ ≠ u₂ := fun h ↦ disjoint_left.mp (disjoint_projClass hne12) hi₁ (h ▸ hu₂_Y₂)
        rw [union_singleton, erase_insert (by simp [hne_u.symm]), pair_comm]
      exact hreach1.trans (.single (her ▸ hmv))

private lemma choose_aligned_pairs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y₁ Y₂ A₁ B₁ W₁ W₂ : Finset V}
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X)
    (h1_5 : 5 ≤ (projClass G X Y₁).card) (h2_5 : 5 ≤ (projClass G X Y₂).card)
    (hA₁ : A₁ ⊆ projClass G X Y₁) (hB₁ : B₁ ⊆ projClass G X Y₂)
    (hA₁_3 : 3 ≤ A₁.card) (hB₁_3 : 3 ≤ B₁.card)
    (hAB_anti : IsAnticomplete G A₁ B₁)
    (hW₁_le2 : W₁.card ≤ 2) (hW₂_le2 : W₂.card ≤ 2) :
    ∃ a₁ a₂ b₁ b₂ : V, ∃ W₁' W₂' : Finset V,
      a₁ ∈ A₁ ∧ a₂ ∈ A₁ ∧ a₁ ≠ a₂ ∧ ¬ G.Adj a₁ a₂ ∧
      b₁ ∈ B₁ ∧ b₂ ∈ B₁ ∧ b₁ ≠ b₂ ∧ ¬ G.Adj b₁ b₂ ∧
      W₁' ⊆ {a₁, a₂} ∧ W₂' ⊆ {b₁, b₂} ∧
      W₁'.card = W₁.card ∧ W₂'.card = W₂.card ∧
      G.IsIndepSet (({a₁, a₂, b₁, b₂} : Finset V) : Set V) ∧
      IsAnticomplete G W₁' W₂' := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha12, hanadj⟩ :=
    exists_indep_pair_twoClass' hG (mem_twoClassKeys_iff.mp hY₁).2.1 hA₁ h1_5 hA₁_3
  obtain ⟨b₁, b₂, hb₁, hb₂, hb12, hbnadj⟩ :=
    exists_indep_pair_twoClass' hG (mem_twoClassKeys_iff.mp hY₂).2.1 hB₁ h2_5 hB₁_3
  obtain ⟨W₁', hW₁'sub, hW₁'c⟩ :=
    exists_subset_card_eq (show W₁.card ≤ ({a₁, a₂} : Finset V).card by rw [card_pair ha12]; omega)
  obtain ⟨W₂', hW₂'sub, hW₂'c⟩ :=
    exists_subset_card_eq (show W₂.card ≤ ({b₁, b₂} : Finset V).card by rw [card_pair hb12]; omega)
  have h4ind : G.IsIndepSet (({a₁, a₂, b₁, b₂} : Finset V) : Set V) := by
    have heq : ({a₁, a₂, b₁, b₂} : Finset V) = {a₁, a₂} ∪ {b₁, b₂} := by
      ext w; simp only [mem_insert, mem_singleton, mem_union]; tauto
    rw [heq]
    exact isIndepSet_union_anti (isIndepSet_pair' hanadj) (isIndepSet_pair' hbnadj)
      fun u hu v hv ↦ (isAnticomplete_iff.mp hAB_anti).2 u (pair_sub ha₁ ha₂ hu)
        v (pair_sub hb₁ hb₂ hv)
  exact ⟨a₁, a₂, b₁, b₂, W₁', W₂', ha₁, ha₂, ha12, hanadj, hb₁, hb₂, hb12, hbnadj,
    hW₁'sub, hW₂'sub, hW₁'c, hW₂'c, h4ind,
    hAB_anti.mono (hW₁'sub.trans (pair_sub ha₁ ha₂)) (hW₂'sub.trans (pair_sub hb₁ hb₂))⟩

/-- Phase 2 alignment lemma: given anticomplete subsets `A₁ ⊆ C_{Y₁}`, `B₁ ⊆ C_{Y₂}` of size at
least `3` and an already cleared pair configuration `(I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂)`, selects
independent pairs `{a₁', a₂'} ⊆ A₁` and `{b₁', b₂'} ⊆ B₁` and reconfigures `(W₁, W₂)` onto
equicardinal subsets `(W₁', W₂')` inside `{a₁', a₂'}` and `{b₁', b₂'}`. -/
lemma align_pair_into_subsets {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y₁ Y₂ A₁ B₁ W₁ W₂ : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X) (hne12 : Y₁ ≠ Y₂)
    (h1_5 : 5 ≤ (projClass G X Y₁).card) (h2_5 : 5 ≤ (projClass G X Y₂).card)
    (hA₁ : A₁ ⊆ projClass G X Y₁) (hB₁ : B₁ ⊆ projClass G X Y₂)
    (hA₁_3 : 3 ≤ A₁.card) (hB₁_3 : 3 ≤ B₁.card)
    (hAB_anti : IsAnticomplete G A₁ B₁)
    (hW₁ : W₁ ⊆ projClass G X Y₁) (hW₂ : W₂ ⊆ projClass G X Y₂)
    (hW₁i : G.IsIndepSet (W₁ : Set V)) (hW₂i : G.IsIndepSet (W₂ : Set V))
    (hW_anti : IsAnticomplete G W₁ W₂) (hW₁_le2 : W₁.card ≤ 2) (hW₂_le1 : W₂.card ≤ 1)
    (hW_card : W₁.card + W₂.card = (I_s ∩ (Y₁ ∪ Y₂)).card)
    (hreach0 : TokenJumpReachable G I_s ((I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂))) :
    ∃ a₁' a₂' b₁' b₂' : V, ∃ W₁' W₂' : Finset V,
      a₁' ∈ A₁ ∧ a₂' ∈ A₁ ∧ a₁' ≠ a₂' ∧ ¬ G.Adj a₁' a₂' ∧
      b₁' ∈ B₁ ∧ b₂' ∈ B₁ ∧ b₁' ≠ b₂' ∧ ¬ G.Adj b₁' b₂' ∧
      W₁' ⊆ {a₁', a₂'} ∧ W₂' ⊆ {b₁', b₂'} ∧
      W₁'.card = W₁.card ∧ W₂'.card = W₂.card ∧
      G.IsIndepSet (({a₁', a₂', b₁', b₂'} : Finset V) : Set V) ∧
      IsAnticomplete G W₁' W₂' ∧
      W₁' ∪ W₂' ⊆ A₁ ∪ B₁ ∧ Disjoint I_s (A₁ ∪ B₁) ∧
      (W₁' ∪ W₂').card = (I_s ∩ (Y₁ ∪ Y₂)).card ∧
      TokenJumpReachable G I_s ((I_s \ (Y₁ ∪ Y₂)) ∪ (W₁' ∪ W₂')) := by
  obtain ⟨a₁', a₂', b₁', b₂', W₁', W₂', ha₁', ha₂', ha12', hanadj',
      hb₁', hb₂', hb12', hbnadj', hW₁'sub, hW₂'sub, hc1', hc2', h4ind, hW'_anti⟩ :=
    choose_aligned_pairs (W₁ := W₁) (W₂ := W₂) hG hY₁ hY₂ h1_5 h2_5 hA₁ hB₁ hA₁_3 hB₁_3
      hAB_anti hW₁_le2 (by omega)
  have hW₁'_A : W₁' ⊆ A₁ := hW₁'sub.trans (pair_sub ha₁' ha₂')
  have hW₂'_B : W₂' ⊆ B₁ := hW₂'sub.trans (pair_sub hb₁' hb₂')
  have hreach1 := hreach0.trans (reconfig_pair_with_static hG hIsX hIs hY₁ hY₂ hne12 h1_5 h2_5
    Subset.rfl hW₁ (hW₁'_A.trans hA₁) hW₂ (hW₂'_B.trans hB₁)
    hW₁i ((isIndepSet_pair' hanadj').mono (coe_subset.mpr hW₁'sub))
    hW₂i ((isIndepSet_pair' hbnadj').mono (coe_subset.mpr hW₂'sub))
    hc1'.symm hc2'.symm hW₁_le2 (by omega) hW_anti hW'_anti)
  exact ⟨a₁', a₂', b₁', b₂', W₁', W₂', ha₁', ha₂', ha12', hanadj', hb₁', hb₂', hb12', hbnadj',
    hW₁'sub, hW₂'sub, hc1', hc2', h4ind, hW'_anti,
    union_subset_union hW₁'_A hW₂'_B,
    disjoint_union_right.mpr ⟨disj_Is_of_sub_proj hIsX hA₁, disj_Is_of_sub_proj hIsX hB₁⟩,
    by rw [card_union_of_disjoint (isAnticomplete_iff.mp hW'_anti).1, hc1', hc2', hW_card],
    hreach1⟩

private lemma return_at_most_two_threeClean {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s R Y_C W_rem M : Finset V} {j₁ j₂ i₁ i₂ i₃ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hInd : G.IsIndepSet (((I_s \ R) ∪ (W_rem ∪ {i₁, i₂}) : Finset V) : Set V))
    (hYC_eq : Y_C = {j₁, j₂}) (hj₁R : j₁ ∈ R) (hj₂R : j₂ ∈ R)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C) (hi₃ : i₃ ∈ projClass G X Y_C)
    (hi₃1 : i₃ ≠ i₁) (hi₃2 : i₃ ≠ i₂)
    (hi_nadj13 : ¬ G.Adj i₁ i₃) (hi_nadj23 : ¬ G.Adj i₂ i₃)
    (hW_disj_Is : Disjoint I_s W_rem) (hW_disj_C : Disjoint W_rem (projClass G X Y_C))
    (hW_no_C : ∀ w ∈ W_rem, ∀ c ∈ projClass G X Y_C, ¬ G.Adj w c)
    (hM_Is : M ⊆ I_s) (hM_R : M ⊆ R) (hM_disj_YC : Disjoint M Y_C)
    (hM_card : M.card = W_rem.card) (hM_le2 : M.card ≤ 2) :
    TokenJumpReachable G ((I_s \ R) ∪ (W_rem ∪ {i₁, i₂})) ((I_s \ (R \ M)) ∪ {i₁, i₂}) := by
  have hdisj_Is_12 := disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)
  have hM_ne : ∀ m ∈ M, m ≠ j₁ ∧ m ≠ j₂ := fun m hm ↦
    ⟨fun e ↦ disjoint_left.mp hM_disj_YC hm (hYC_eq ▸ e ▸ by simp),
     fun e ↦ disjoint_left.mp hM_disj_YC hm (hYC_eq ▸ e ▸ by simp)⟩
  have hF_no_M : ∀ f ∈ ({i₁, i₂} : Finset V), ∀ m ∈ M, ¬ G.Adj f m := fun f hf m hm hadj ↦
    not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf) (hM_Is hm)
      (hM_ne m hm).1 (hM_ne m hm).2 hadj.symm
  by_cases hM1 : M.card ≤ 1
  · exact return_le_one hIs hInd (disjoint_union_right.mpr ⟨hW_disj_Is, hdisj_Is_12⟩)
      (hW_disj_C.mono_right (pair_sub hi₁ hi₂)) hM_Is hM_R hM_card hM1 hF_no_M
  · obtain ⟨m₁, m₂, hm12, hM_eq⟩ := card_eq_two.mp (show M.card = 2 by omega)
    obtain ⟨wb, wc, hwbc, hW_eq⟩ := card_eq_two.mp (show W_rem.card = 2 by omega)
    have hm₁M : m₁ ∈ M := hM_eq ▸ by simp
    have hm₂M : m₂ ∈ M := hM_eq ▸ by simp
    rw [hW_eq, hM_eq]
    rw [hW_eq] at hInd
    exact return_pair_buf (buf := i₃) hIs hInd hwbc hm12
      (disjoint_union_right.mpr ⟨hW_eq ▸ hW_disj_Is, hdisj_Is_12⟩)
      ((hW_eq ▸ hW_disj_C).mono_right (pair_sub hi₁ hi₂))
      (not_mem_Is_of_proj hIsX hi₃) (by simp [hi₃1, hi₃2])
      (fun h ↦ disjoint_left.mp hW_disj_C (hW_eq ▸ h) hi₃)
      (hM_Is hm₁M) (hM_Is hm₂M) (hM_R hm₁M) (hM_R hm₂M)
      (fun u huIs huR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₃ huIs
        (fun e ↦ huR (e ▸ hj₁R)) (fun e ↦ huR (e ▸ hj₂R)))
      (fun w hw ↦ (mem_union.mp hw).elim (fun h ↦ hW_no_C w (hW_eq ▸ h) i₃ hi₃)
        (fun h ↦ (mem_insert.mp h).elim (fun e ↦ e ▸ hi_nadj13)
          (fun e ↦ mem_singleton.mp e ▸ hi_nadj23)))
      (fun hadj ↦ not_adj_of_proj_pair hIsX hYC_eq hi₃ (hM_Is hm₁M)
        (hM_ne m₁ hm₁M).1 (hM_ne m₁ hm₁M).2 hadj.symm)
      (fun f hf ↦ hF_no_M f hf m₁ hm₁M) (fun f hf ↦ hF_no_M f hf m₂ hm₂M)

/-- Phase 3 activation for $3$-clean independent sets in Lemma `\label{lem:locked_classes3}`:
if `Y_C = {j₁, j₂} ⊆ I_s` is locked and some $2$-class of size at least `5` sharing a key vertex
with another $2$-class of size at least `5` can be unlocked from `I_s`, then `I_s` reconfigures to
`(I_s.erase j₁).erase j₂ ∪ {i₁, i₂}`. -/
theorem unlock_pair_five_activate_threeClean {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I Y_C : Finset V} {j₁ j₂ i₁ i₂ i₃ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC : Y_C ∈ twoClassKeys G X) (hYClock : Y_C ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C) (hi₃I : i₃ ∈ I) (hi₃1 : i₃ ≠ i₁) (hi₃2 : i₃ ≠ i₂)
    (hcan : ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      CanUnlock G I_s Y) :
    TokenJumpReachable G I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  obtain ⟨_, hIind, _, hj₁Is, hj₂Is, hjne, hi₁I, hi₂I, hi₁₂, _⟩ := isWeaklyGreedyWith_iff.mp hwg
  have hYC_eq : Y_C = {j₁, j₂} := keyPair_eq_of_wg hYC hYClock hwg hi₁
  have her_eq : (I_s.erase j₁).erase j₂ = I_s \ Y_C := by
    rw [hYC_eq, sdiff_insert, sdiff_singleton_eq_erase, erase_right_comm]
  rw [her_eq]
  obtain ⟨Y_A, hYA, Y_B, hYB, x, y, y', hAB_ne, hA5, hB5, hYA_eq, hYB_eq,
      hx_ne_y, hx_ne_y', hy_ne_y', hsym⟩ := reach_clear_pair_five hG hIsX hIs hcan
  by_cases hCA : Y_C = Y_A
  · subst hCA
    obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
      hsym Y_C Y_B (Or.inl ⟨rfl, rfl⟩)
    exact activate_when_eq_first hG hIsX hIs hYA hYB hAB_ne hA5 hB5 hYA_eq hYB_eq hy_ne_y'
      hx_ne_y' hYClock hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hW₁ hW₂ hW₁i hW₂i hW_anti hle1 hle2
      hcard hreach0
  · by_cases hCB : Y_C = Y_B
    · subst hCB
      obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
        hsym Y_C Y_A (Or.inr ⟨rfl, rfl⟩)
      exact activate_when_eq_first hG hIsX hIs hYB hYA hAB_ne.symm hB5 hA5 hYB_eq hYA_eq
        hy_ne_y'.symm hx_ne_y hYClock hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hW₁ hW₂ hW₁i hW₂i
        hW_anti hle1 hle2 hcard hreach0
    · obtain ⟨W_A, W_B, hWA, hWB, hWAi, hWBi, hW_anti, hWA_le2, hWB_le1, hW_card, hreach0⟩ :=
        hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨f, hf_card, hf_C, hf_anti⟩ :=
        lem_deletion2perclass hG (Ys := {Y_A, Y_B}) (Y_r := Y_C)
          (fun Y hY ↦ (mem_insert.mp hY).elim (· ▸ hYA) (fun h ↦ mem_singleton.mp h ▸ hYB))
          hYC (by simp [hCA, hCB])
      have hfA := hf_card Y_A (by simp); have hfB := hf_card Y_B (by simp)
      have hAC_anti := hf_C Y_A (by simp); have hBC_anti := hf_C Y_B (by simp)
      have hAB_f_anti := hf_anti Y_A (by simp) Y_B (by simp) hAB_ne
      obtain ⟨a₁', a₂', b₁', b₂', W_A', W_B', ha₁', ha₂', ha12', _,
          hb₁', hb₂', hb12', hbnadj', hWA'sub, hWB'sub, hcA', hcB', h4ind, _,
          hW'_sub_AB, hAB_disj_Is, hW'_card, hreach1⟩ :=
        align_pair_into_subsets hG hIsX hIs hYA hYB hAB_ne hA5 hB5 hfA.1 hfB.1
          (by omega) (by omega) hAB_f_anti hWA hWB hWAi hWBi hW_anti hWA_le2 hWB_le1 hW_card hreach0
      set S_key := Y_A ∪ Y_B
      set W' := W_A' ∪ W_B'
      have hSkey_eq : S_key = {x, y, y'} := by
        ext w; dsimp [S_key]; rw [mem_union, hYA_eq, hYB_eq]
        simp only [mem_insert, mem_singleton]; tauto
      have hSkey_card : S_key.card = 3 := by
        rw [hSkey_eq, card_insert_of_notMem (by simp [hx_ne_y, hx_ne_y']), card_pair hy_ne_y']
      have hAB_no_C : ∀ w ∈ f Y_A ∪ f Y_B, ∀ c ∈ projClass G X Y_C, ¬ G.Adj w c :=
        fun w hw c hc ↦ (mem_union.mp hw).elim
          (fun h ↦ (isAnticomplete_iff.mp hAC_anti).2 w h c hc)
          (fun h ↦ (isAnticomplete_iff.mp hBC_anti).2 w h c hc)
      have hAB_disj_C : Disjoint (f Y_A ∪ f Y_B) (projClass G X Y_C) :=
        disjoint_union_left.mpr ⟨(isAnticomplete_iff.mp hAC_anti).1,
          (isAnticomplete_iff.mp hBC_anti).1⟩
      by_cases hYC_sub_S : Y_C ⊆ S_key
      · have h2_le : 2 ≤ W'.card := by
          rw [hW'_card, ← card_pair hjne, ← hYC_eq]
          exact card_le_card (subset_inter hYClock hYC_sub_S)
        obtain ⟨P₂, hP₂_W', hP₂_card⟩ := exists_subset_card_eq h2_le
        obtain ⟨u₁, u₂, hu12, rfl⟩ := card_eq_two.mp hP₂_card
        have hu₁W : u₁ ∈ W' := hP₂_W' (by simp); have hu₂W : u₂ ∈ W' := hP₂_W' (by simp)
        have hstepA := tokenJump_in_add' (u := u₁) (v := i₁) (hreach1.isIndepSet_right hIs)
          (hAB_disj_Is.mono_right hW'_sub_AB) hu₁W (not_mem_Is_of_proj hIsX hi₁)
          (fun h ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h) hi₁)
          (fun w hwIs hwS ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
            (fun e ↦ hwS (hYC_sub_S (hYC_eq ▸ e ▸ by simp)))
            (fun e ↦ hwS (hYC_sub_S (hYC_eq ▸ e ▸ by simp))))
          (fun w hw _ ↦ hAB_no_C w (hW'_sub_AB hw) i₁ hi₁)
        have hstepB := tokenJump_in_add' (u := u₂) (v := i₂) hstepA.isIndepSet_right
          (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
            (hAB_disj_Is.mono_right hW'_sub_AB).mono_right (erase_subset _ _)⟩)
          (mem_insert_of_mem (mem_erase.mpr ⟨hu12.symm, hu₂W⟩)) (not_mem_Is_of_proj hIsX hi₂)
          (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
            (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB (mem_of_mem_erase h')) hi₂))
          (fun w hwIs hwS ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
            (fun e ↦ hwS (hYC_sub_S (hYC_eq ▸ e ▸ by simp)))
            (fun e ↦ hwS (hYC_sub_S (hYC_eq ▸ e ▸ by simp))))
          (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
            (fun e ↦ hIind hi₁I hi₂I hi₁₂ (e ▸ hadj))
            (fun h' ↦ hAB_no_C w (hW'_sub_AB (mem_of_mem_erase h')) i₂ hi₂ hadj))
        set W_rem := (W'.erase u₁).erase u₂
        have h_add_eq : insert i₂ ((insert i₁ (W'.erase u₁)).erase u₂) = W_rem ∪ {i₁, i₂} := by
          have hi₁_ne_u₂ : i₁ ≠ u₂ :=
            fun e ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB hu₂W) (e ▸ hi₁)
          rw [erase_insert_of_ne hi₁_ne_u₂, insert_comm, union_insert, union_singleton]
        rw [h_add_eq] at hstepB
        set M := (I_s ∩ S_key) \ Y_C
        have hWrem_card : M.card = W_rem.card := by
          have hsubM : Y_C ⊆ I_s ∩ S_key := subset_inter hYClock hYC_sub_S
          have h1 := card_sdiff_add_card_eq_card hsubM
          have h2 := card_erase_add_one (mem_erase.mpr ⟨hu12.symm, hu₂W⟩)
          have h3 := card_erase_add_one hu₁W
          have h4 := (mem_twoClassKeys_iff.mp hYC).2.1
          dsimp [M, W_rem] at *; omega
        have hM_le1 : M.card ≤ 1 := by
          have h1 : M ⊆ S_key \ Y_C := sdiff_subset_sdiff inter_subset_right Subset.rfl
          have h2 := card_sdiff_add_card_eq_card hYC_sub_S
          have h3 := card_le_card h1; have h4 := (mem_twoClassKeys_iff.mp hYC).2.1; omega
        have hreach2 := (hreach1.trans (.single hstepA)).trans (.single hstepB)
        have hWrem_AB : W_rem ⊆ f Y_A ∪ f Y_B :=
          ((erase_subset _ _).trans (erase_subset _ _)).trans hW'_sub_AB
        have hret := return_at_most_two_threeClean hIsX hIs (hreach2.isIndepSet_right hIs) hYC_eq
          (hYC_sub_S (hYC_eq ▸ by simp)) (hYC_sub_S (hYC_eq ▸ by simp)) hi₁ hi₂ hi₃ hi₃1 hi₃2
          (hIind hi₁I hi₃I hi₃1.symm) (hIind hi₂I hi₃I hi₃2.symm)
          (hAB_disj_Is.mono_right hWrem_AB) (hAB_disj_C.mono_left hWrem_AB)
          (fun w hw ↦ hAB_no_C w (hWrem_AB hw))
          (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_right)
          disjoint_sdiff_self_left hWrem_card (hM_le1.trans (by decide))
        have hsdiff_fin : I_s \ (S_key \ M) = I_s \ Y_C := by
          ext w; simp only [M, mem_sdiff, mem_inter]; by_cases hwYC : w ∈ Y_C
          · simp [hwYC, hYC_sub_S hwYC]
          · by_cases hwS : w ∈ S_key <;> simp [hwYC, hwS]
        exact hreach2.trans (hsdiff_fin ▸ hret)
      · by_cases hYC_inter : (Y_C ∩ S_key).Nonempty
        · have h1_of : ∀ ja jb : V, Y_C = {ja, jb} → ja ∈ S_key → jb ∉ S_key →
              TokenJumpReachable G ((I_s \ S_key) ∪ W') ((I_s \ Y_C) ∪ {i₁, i₂}) := by
            intro ja jb hYC_ab hjaS hjbS
            have hjaIs : ja ∈ I_s := hYClock (hYC_ab ▸ by simp)
            have hjbIs : jb ∈ I_s := hYClock (hYC_ab ▸ by simp)
            obtain ⟨w₀, hw₀⟩ := card_pos.mp (show 0 < W'.card by
              rw [hW'_card]; exact card_pos.mpr ⟨ja, mem_inter.mpr ⟨hjaIs, hjaS⟩⟩)
            have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
              (hAB_disj_Is.mono_right hW'_sub_AB) hjbIs hjbS (not_mem_Is_of_proj hIsX hi₁)
              (fun h ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h) hi₁)
              (fun w hwIs hwS hwb ↦ not_adj_of_proj_pair hIsX hYC_ab hi₁ hwIs
                (fun e ↦ hwS (e ▸ hjaS)) hwb)
              (fun w hw ↦ hAB_no_C w (hW'_sub_AB hw) i₁ hi₁)
            have hs2 := tokenJump_in_add' (u := w₀) (v := i₂) hs1.isIndepSet_right
              (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                hAB_disj_Is.mono_right hW'_sub_AB⟩)
              (mem_insert_of_mem hw₀) (not_mem_Is_of_proj hIsX hi₂)
              (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
                (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h') hi₂))
              (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_ab hi₂ hwIs
                (fun e ↦ hwR (mem_insert_of_mem (e ▸ hjaS)))
                  (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
              (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
                (fun e ↦ hIind hi₁I hi₂I hi₁₂ (e ▸ hadj))
                (fun h' ↦ hAB_no_C w (hW'_sub_AB h') i₂ hi₂ hadj))
            set W_rem := W'.erase w₀
            have h_eq2 : insert i₂ ((insert i₁ W').erase w₀) = W_rem ∪ {i₁, i₂} := by
              have hne : i₁ ≠ w₀ := fun e ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB hw₀) (e ▸ hi₁)
              rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]
            rw [h_eq2] at hs2
            set M := (I_s ∩ S_key).erase ja
            have hM_card : M.card = W_rem.card := by
              have h1 := card_erase_add_one (mem_inter.mpr ⟨hjaIs, hjaS⟩)
              have h2 := card_erase_add_one hw₀; dsimp [M, W_rem]; omega
            have hM_le2 : M.card ≤ 2 := by
              have h1 : M ⊆ S_key.erase ja := erase_subset_erase ja inter_subset_right
              have h2 := card_erase_add_one hjaS
              exact (card_le_card h1).trans (by omega)
            have hreach2 := ((TokenJumpReachable.single hs1).trans (.single hs2))
            have hWrem_AB : W_rem ⊆ f Y_A ∪ f Y_B := (erase_subset _ _).trans hW'_sub_AB
            have hret := return_at_most_two_threeClean hIsX hIs
              ((hreach1.trans hreach2).isIndepSet_right hIs) hYC_ab
              (mem_insert_of_mem hjaS) (mem_insert_self _ _) hi₁ hi₂ hi₃ hi₃1 hi₃2
              (hIind hi₁I hi₃I hi₃1.symm) (hIind hi₂I hi₃I hi₃2.symm)
              (hAB_disj_Is.mono_right hWrem_AB) (hAB_disj_C.mono_left hWrem_AB)
              (fun w hw ↦ hAB_no_C w (hWrem_AB hw))
              ((erase_subset _ _).trans inter_subset_left)
              (fun w hw ↦ mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hw)).2)
              (disjoint_left.mpr fun w hw hwYC ↦ by
                rw [hYC_ab] at hwYC
                rcases mem_insert.mp hwYC with rfl | h'
                · exact (mem_erase.mp hw).1 rfl
                · exact hjbS (mem_singleton.mp h' ▸ (mem_inter.mp (mem_of_mem_erase hw)).2))
              hM_card hM_le2
            have hsdiff_fin : I_s \ (insert jb S_key \ M) = I_s \ Y_C := by
              rw [hYC_ab]; ext w
              simp only [M, mem_sdiff, mem_insert, mem_erase, mem_inter, mem_singleton]
              by_cases hwa : w = ja
              · subst w; simp [hjaS]
              · by_cases hwb : w = jb
                · subst w; simp [hjbS]
                · simp only [ne_eq, hwa, hwb]; clear * - hwa hwb; tauto
            exact hreach2.trans (hsdiff_fin ▸ hret)
          obtain ⟨z, hz⟩ := hYC_inter
          rcases mem_insert.mp (hYC_eq ▸ (mem_inter.mp hz).1) with rfl | hzj2
          · exact hreach1.trans (h1_of z j₂ hYC_eq (mem_inter.mp hz).2
              (fun hj2S ↦ hYC_sub_S (hYC_eq ▸ pair_sub (mem_inter.mp hz).2 hj2S)))
          · have hzj : z = j₂ := mem_singleton.mp hzj2; subst hzj
            exact hreach1.trans (h1_of z j₁ (hYC_eq.trans (pair_comm j₁ z)) (mem_inter.mp hz).2
              (fun hj1S ↦ hYC_sub_S (hYC_eq ▸ pair_sub hj1S (mem_inter.mp hz).2)))
        · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hYC_inter
          have hj₁S : j₁ ∉ S_key := disjoint_left.mp hYC_inter (hYC_eq ▸ by simp)
          have hj₂S : j₂ ∉ S_key := disjoint_left.mp hYC_inter (hYC_eq ▸ by simp)
          by_cases hm2 : (I_s ∩ S_key).card ≤ 2
          · have heq4 : ({a₁', a₂', b₁', b₂'} : Finset V) = {a₁', a₂'} ∪ {b₁', b₂'} := by
              rw [insert_union, singleton_union]
            have h4card : ({a₁', a₂', b₁', b₂'} : Finset V).card = 4 := by
              have hdisj : Disjoint ({a₁', a₂'} : Finset V) {b₁', b₂'} :=
                (isAnticomplete_iff.mp hAB_f_anti).1.mono (pair_sub ha₁' ha₂') (pair_sub hb₁' hb₂')
              rw [heq4, card_union_of_disjoint hdisj, card_pair ha12', card_pair hb12']
            have hW'_sub4 : W' ⊆ {a₁', a₂', b₁', b₂'} :=
              heq4 ▸ union_subset_union hWA'sub hWB'sub
            obtain ⟨w_ex, hw_ex⟩ := card_pos.mp (show 0 < ({a₁', a₂', b₁', b₂'} \ W').card by
              have := card_sdiff_add_card_eq_card hW'_sub4; omega)
            obtain ⟨hw_ex4, hw_ex_notW⟩ := mem_sdiff.mp hw_ex
            have hw_ex_AB : w_ex ∈ f Y_A ∪ f Y_B := by
              simp only [mem_insert, mem_singleton] at hw_ex4
              rcases hw_ex4 with rfl | rfl | rfl | rfl
              exacts [mem_union_left _ ha₁', mem_union_left _ ha₂',
                mem_union_right _ hb₁', mem_union_right _ hb₂']
            have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
              (hAB_disj_Is.mono_right hW'_sub_AB) hj₁Is hj₁S
              (disjoint_right.mp hAB_disj_Is hw_ex_AB) hw_ex_notW
              (fun w hwIs hwS _ hadj ↦ by
                rcases mem_union.mp hw_ex_AB with hA | hB
                · exact hwS (mem_union_left _
                    ((adj_iff_mem_of_mem_projClass (hfA.1 hA) (hIsX hwIs)).mp hadj.symm))
                · exact hwS (mem_union_right _
                    ((adj_iff_mem_of_mem_projClass (hfB.1 hB) (hIsX hwIs)).mp hadj.symm)))
              (fun w hw hadj ↦ h4ind (hW'_sub4 hw) hw_ex4 hadj.ne hadj)
            have hs2 := tokenJump_from_base' hs1.isIndepSet_right
              (disjoint_insert_right.mpr ⟨disjoint_right.mp hAB_disj_Is hw_ex_AB,
                hAB_disj_Is.mono_right hW'_sub_AB⟩)
              hj₂Is (fun h ↦ (mem_insert.mp h).elim hjne.symm hj₂S)
              (not_mem_Is_of_proj hIsX hi₁)
              (fun h ↦ (mem_insert.mp h).elim
                (fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₁))
                (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h') hi₁))
              (fun w hwIs hwR hne2 ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
                (fun e ↦ hwR (e ▸ mem_insert_self _ _)) hne2)
              (fun w hw ↦ (mem_insert.mp hw).elim (fun e ↦ e ▸ hAB_no_C w_ex hw_ex_AB i₁ hi₁)
                (fun h' ↦ hAB_no_C w (hW'_sub_AB h') i₁ hi₁))
            have hs3 := tokenJump_in_add' (u := w_ex) (v := i₂) hs2.isIndepSet_right
              (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                disjoint_insert_right.mpr ⟨disjoint_right.mp hAB_disj_Is hw_ex_AB,
                  hAB_disj_Is.mono_right hW'_sub_AB⟩⟩)
              (mem_insert_of_mem (mem_insert_self _ _)) (not_mem_Is_of_proj hIsX hi₂)
              (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm fun h' ↦ (mem_insert.mp h').elim
                (fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₂))
                (fun h'' ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h'') hi₂))
              (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
                (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
              (fun w hw hwe hadj ↦ (mem_insert.mp hw).elim
                (fun e ↦ hIind hi₁I hi₂I hi₁₂ (e ▸ hadj))
                (fun h' ↦ (mem_insert.mp h').elim (fun e ↦ (hwe e).elim)
                  (fun h'' ↦ hAB_no_C w (hW'_sub_AB h'') i₂ hi₂ hadj)))
            have h_eq3 : insert i₂ ((insert i₁ (insert w_ex W')).erase w_ex) = W' ∪ {i₁, i₂} := by
              have hne1 : i₁ ≠ w_ex := fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₁)
              rw [erase_insert_of_ne hne1, erase_insert hw_ex_notW, insert_comm, union_insert,
                union_singleton]
            rw [h_eq3] at hs3
            have hreach2 := ((hreach1.trans (.single hs1)).trans (.single hs2)).trans (.single hs3)
            have hret := return_at_most_two_threeClean (M := I_s ∩ S_key) hIsX hIs
              (hreach2.isIndepSet_right hIs) hYC_eq
              (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
              hi₁ hi₂ hi₃ hi₃1 hi₃2 (hIind hi₁I hi₃I hi₃1.symm) (hIind hi₂I hi₃I hi₃2.symm)
              (hAB_disj_Is.mono_right hW'_sub_AB) (hAB_disj_C.mono_left hW'_sub_AB)
              (fun w hw ↦ hAB_no_C w (hW'_sub_AB hw))
              inter_subset_left
              (fun w hw ↦ mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hw).2))
              (hYC_inter.symm.mono_left inter_subset_right) hW'_card.symm hm2
            have hsdiff_fin : I_s \ (insert j₂ (insert j₁ S_key) \ (I_s ∩ S_key)) = I_s \ Y_C := by
              rw [hYC_eq]; ext w
              simp only [mem_sdiff, mem_insert, mem_inter, mem_singleton]
              by_cases hw1 : w = j₁
              · subst w; simp [hj₁S]
              · by_cases hw2 : w = j₂
                · subst w; simp [hj₂S]
                · simp only [hw1, hw2]; clear * - hw1 hw2; tauto
            exact hreach2.trans (hsdiff_fin ▸ hret)
          · have hm3 : (I_s ∩ S_key).card = 3 := by
              have := card_le_card (inter_subset_right : I_s ∩ S_key ⊆ S_key); omega
            have hS_sub_Is : S_key ⊆ I_s := by
              have heq := eq_of_subset_of_card_le (inter_subset_right : I_s ∩ S_key ⊆ S_key)
                (by omega)
              exact heq ▸ inter_subset_left
            have hcA2 : W_A'.card = 2 := by rw [hcA']; omega
            have hcB1 : W_B'.card = 1 := by rw [hcB']; omega
            have hWA'_eq : W_A' = {a₁', a₂'} :=
              eq_of_subset_of_card_le hWA'sub (by rw [card_pair ha12']; omega)
            obtain ⟨b_cur, hb_cur_eq⟩ := card_eq_one.mp hcB1
            obtain ⟨b_free, hb_free_pair, hb_free_ne⟩ : ∃ bf ∈ ({b₁', b₂'} : Finset V),
                bf ≠ b_cur := by
              by_cases h1 : b₁' = b_cur
              · exact ⟨b₂', by simp, h1 ▸ hb12'.symm⟩
              · exact ⟨b₁', by simp, h1⟩
            have hb_cur_B : b_cur ∈ f Y_B :=
              (hWB'sub.trans (pair_sub hb₁' hb₂')) (hb_cur_eq ▸ by simp)
            have hb_free_B : b_free ∈ f Y_B := pair_sub hb₁' hb₂' hb_free_pair
            have hbnadj_cf : ¬ G.Adj b_cur b_free :=
              (isIndepSet_pair' hbnadj') (hWB'sub (hb_cur_eq ▸ by simp)) hb_free_pair
                hb_free_ne.symm
            have hW'_eq : W' = {a₁', a₂', b_cur} := by
              dsimp only [W']; rw [hWA'_eq, hb_cur_eq, insert_union, singleton_union]
            rw [hW'_eq] at hreach1
            have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
              (hAB_disj_Is.mono_right (hW'_eq ▸ hW'_sub_AB)) hj₁Is hj₁S
              (not_mem_Is_of_proj hIsX (hfB.1 hb_free_B))
              (by simp [hb_free_ne,
                show b_free ≠ a₁' from fun e ↦ disjoint_left.mp
                  (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_free_B),
                show b_free ≠ a₂' from fun e ↦ disjoint_left.mp
                  (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_free_B)])
              (fun w hwIs hwS _ hadj ↦ hwS (mem_union_right _
                ((adj_iff_mem_of_mem_projClass (hfB.1 hb_free_B) (hIsX hwIs)).mp hadj.symm)))
              (fun w hw hadj ↦ by
                simp only [mem_insert, mem_singleton] at hw
                rcases hw with hw | hw | hw <;> subst w
                · exact (isAnticomplete_iff.mp hAB_f_anti).2 a₁' ha₁' b_free hb_free_B hadj
                · exact (isAnticomplete_iff.mp hAB_f_anti).2 a₂' ha₂' b_free hb_free_B hadj
                · exact hbnadj_cf hadj)
            have h4_AB : ({b_free, a₁', a₂', b_cur} : Finset V) ⊆ f Y_A ∪ f Y_B := fun w hw ↦ by
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with hw | hw | hw | hw <;> subst w
              exacts [mem_union_right _ hb_free_B, mem_union_left _ ha₁',
                mem_union_left _ ha₂', mem_union_right _ hb_cur_B]
            have hs2 := tokenJump_from_base' hs1.isIndepSet_right
              (hAB_disj_Is.mono_right h4_AB) hj₂Is
              (fun h ↦ (mem_insert.mp h).elim hjne.symm hj₂S)
              (not_mem_Is_of_proj hIsX hi₁)
              (fun h ↦ disjoint_left.mp hAB_disj_C (h4_AB h) hi₁)
              (fun w hwIs hwR hne2 ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
                (fun e ↦ hwR (e ▸ mem_insert_self _ _)) hne2)
              (fun w hw ↦ hAB_no_C w (h4_AB hw) i₁ hi₁)
            have hs3 := tokenJump_in_add' (u := a₁') (v := i₂) hs2.isIndepSet_right
              (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                hAB_disj_Is.mono_right h4_AB⟩)
              (by simp) (not_mem_Is_of_proj hIsX hi₂)
              (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
                (fun h' ↦ disjoint_left.mp hAB_disj_C (h4_AB h') hi₂))
              (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
                (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
              (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
                (fun e ↦ hIind hi₁I hi₂I hi₁₂ (e ▸ hadj))
                (fun h' ↦ hAB_no_C w (h4_AB h') i₂ hi₂ hadj))
            have h_er3 :
                insert i₂ ((insert i₁ ({b_free, a₁', a₂', b_cur} : Finset V)).erase a₁') =
                  {a₂', b_free, b_cur, i₁, i₂} := by
              have hi₁_ne : i₁ ≠ a₁' :=
                fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₁') (e ▸ hi₁)
              have hbf_ne : b_free ≠ a₁' := fun e ↦
                disjoint_left.mp (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_free_B)
              rw [erase_insert_of_ne hi₁_ne, erase_insert_of_ne hbf_ne,
                erase_insert (by simp [ha12',
                  show a₁' ≠ b_cur from fun e ↦ disjoint_left.mp
                    (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_cur_B)])]
              ext w; simp only [mem_insert, mem_singleton]; clear * -; tauto
            rw [h_er3] at hs3
            have hi₃_ne_a2 : i₃ ≠ a₂' :=
              fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂') (e ▸ hi₃)
            have hi₃_ne_bf : i₃ ≠ b_free :=
              fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_right _ hb_free_B) (e ▸ hi₃)
            have hi₃_ne_bc : i₃ ≠ b_cur :=
              fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_right _ hb_cur_B) (e ▸ hi₃)
            have hs4 := tokenJump_in_add' (u := a₂') (v := i₃) hs3.isIndepSet_right
              (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX (hfA.1 ha₂'),
                disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX (hfB.1 hb_free_B),
                disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX (hfB.1 hb_cur_B),
                  disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩⟩⟩)
              (by simp) (not_mem_Is_of_proj hIsX hi₃)
              (by simp [hi₃1, hi₃2, hi₃_ne_a2, hi₃_ne_bf, hi₃_ne_bc])
              (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₃ hwIs
                (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
              (fun w hw hne_a2 hadj ↦ by
                simp only [mem_insert, mem_singleton] at hw
                rcases hw with hw | hw | hw | hw | hw <;> subst w
                exacts [(hne_a2 rfl).elim,
                  hAB_no_C b_free (mem_union_right _ hb_free_B) i₃ hi₃ hadj,
                  hAB_no_C b_cur (mem_union_right _ hb_cur_B) i₃ hi₃ hadj,
                  hIind hi₁I hi₃I hi₃1.symm hadj, hIind hi₂I hi₃I hi₃2.symm hadj])
            have h_er4 : insert i₃ (({a₂', b_free, b_cur, i₁, i₂} : Finset V).erase a₂') =
                {b_free, b_cur} ∪ {i₃, i₁, i₂} := by
              rw [erase_insert (by simp [
                show a₂' ≠ b_free from fun e ↦ disjoint_left.mp
                  (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_free_B),
                show a₂' ≠ b_cur from fun e ↦ disjoint_left.mp
                  (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_cur_B),
                show a₂' ≠ i₁ from fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂')
                  (e ▸ hi₁),
                show a₂' ≠ i₂ from fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂')
                  (e ▸ hi₂)])]
              ext w; simp only [mem_insert, mem_singleton, mem_union]; clear * -; tauto
            rw [h_er4] at hs4
            have hyIs : y ∈ I_s := hS_sub_Is (mem_union_left _ (hYA_eq ▸ by simp))
            have hxIs : x ∈ I_s := hS_sub_Is (mem_union_left _ (hYA_eq ▸ by simp))
            have hy'Is : y' ∈ I_s := hS_sub_Is (mem_union_right _ (hYB_eq ▸ by simp))
            have hy_not_YC : ∀ c ∈ projClass G X Y_C, ¬ G.Adj c y := fun c hc hadj ↦
              disjoint_right.mp hYC_inter (mem_union_left _ (hYA_eq ▸ by simp))
                ((adj_iff_mem_of_mem_projClass hc (hIsX hyIs)).mp hadj)
            have hx_not_YC : ∀ c ∈ projClass G X Y_C, ¬ G.Adj c x := fun c hc hadj ↦
              disjoint_right.mp hYC_inter (mem_union_left _ (hYA_eq ▸ by simp))
                ((adj_iff_mem_of_mem_projClass hc (hIsX hxIs)).mp hadj)
            have hy'_not_YC : ∀ c ∈ projClass G X Y_C, ¬ G.Adj c y' := fun c hc hadj ↦
              disjoint_right.mp hYC_inter (mem_union_right _ (hYB_eq ▸ by simp))
                ((adj_iff_mem_of_mem_projClass hc (hIsX hy'Is)).mp hadj)
            have hs5 := tokenJump_to_base' (u := b_free) (v := y) hs4.isIndepSet_right hIs
              (disjoint_union_right.mpr
                ⟨disj_Is_of_sub_proj hIsX ((pair_sub hb_free_B hb_cur_B).trans hfB.1),
                 disj_Is_of_sub_proj hIsX (insert_subset hi₃ (pair_sub hi₁ hi₂))⟩)
              (by simp) hyIs
              (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (hYA_eq ▸ by simp))))
              (fun w hw hne_bf hadj ↦ by
                simp only [mem_union, mem_insert, mem_singleton] at hw
                rcases hw with (hw | hw) | (hw | hw | hw) <;> subst w
                · exact (hne_bf rfl).elim
                · exact not_adj_of_proj_pair hIsX hYB_eq (hfB.1 hb_cur_B) hyIs
                    hx_ne_y.symm hy_ne_y' hadj.symm
                · exact hy_not_YC i₃ hi₃ hadj
                · exact hy_not_YC i₁ hi₁ hadj
                · exact hy_not_YC i₂ hi₂ hadj)
            have h_er5 : (({b_free, b_cur} ∪ {i₃, i₁, i₂} : Finset V).erase b_free) =
                {b_cur} ∪ {i₃, i₁, i₂} := by
              rw [erase_union_distrib, erase_insert (by simp [hb_free_ne]),
                erase_eq_of_notMem (fun h ↦ disjoint_left.mp hAB_disj_C
                  (mem_union_right _ hb_free_B) (insert_subset hi₃ (pair_sub hi₁ hi₂) h))]
            rw [h_er5] at hs5
            have hs6 := tokenJump_to_base' (u := b_cur) (v := x) hs5.isIndepSet_right hIs
              (disjoint_union_right.mpr
                ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr (hfB.1 hb_cur_B)),
                 disj_Is_of_sub_proj hIsX (insert_subset hi₃ (pair_sub hi₁ hi₂))⟩)
              (by simp) hxIs
              (mem_erase.mpr ⟨hx_ne_y, mem_insert_of_mem (mem_insert_of_mem
                (mem_union_left _ (hYA_eq ▸ by simp)))⟩)
              (fun w hw hne_bc hadj ↦ by
                simp only [mem_union, mem_insert, mem_singleton] at hw
                rcases hw with hw | (hw | hw | hw) <;> subst w
                · exact (hne_bc rfl).elim
                · exact hx_not_YC i₃ hi₃ hadj
                · exact hx_not_YC i₁ hi₁ hadj
                · exact hx_not_YC i₂ hi₂ hadj)
            have h_er6 : (({b_cur} ∪ {i₃, i₁, i₂} : Finset V).erase b_cur) = {i₃} ∪ {i₁, i₂} := by
              rw [erase_union_distrib, erase_singleton, empty_union,
                erase_eq_of_notMem (fun h ↦ disjoint_left.mp hAB_disj_C
                  (mem_union_right _ hb_cur_B) (insert_subset hi₃ (pair_sub hi₁ hi₂) h)),
                singleton_union]
            rw [h_er6] at hs6
            have hs7 := tokenJump_to_base' (u := i₃) (v := y') hs6.isIndepSet_right hIs
              (disjoint_union_right.mpr
                ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₃),
                 disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
              (by simp) hy'Is
              (mem_erase.mpr ⟨hx_ne_y'.symm, mem_erase.mpr ⟨hy_ne_y'.symm,
                mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (hYB_eq ▸ by simp)))⟩⟩)
              (fun w hw hne_i3 hadj ↦ by
                simp only [mem_union, mem_insert, mem_singleton] at hw
                rcases hw with hw | (hw | hw) <;> subst w
                · exact (hne_i3 rfl).elim
                · exact hy'_not_YC i₁ hi₁ hadj
                · exact hy'_not_YC i₂ hi₂ hadj)
            have h_er7 : (({i₃} ∪ {i₁, i₂} : Finset V).erase i₃) = {i₁, i₂} := by
              rw [singleton_union, erase_insert (by simp [hi₃1, hi₃2])]
            have h_R7 : I_s \ (((insert j₂ (insert j₁ S_key)).erase y).erase x).erase y' =
                I_s \ Y_C := by
              have hj₁_not : j₁ ≠ x ∧ j₁ ≠ y ∧ j₁ ≠ y' := by simpa [hSkey_eq] using hj₁S
              have hj₂_not : j₂ ≠ x ∧ j₂ ≠ y ∧ j₂ ≠ y' := by simpa [hSkey_eq] using hj₂S
              rw [hSkey_eq, hYC_eq]; ext w
              simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton]
              by_cases hw1 : w = j₁
              · subst w; simp [hj₁_not.1, hj₁_not.2.1, hj₁_not.2.2]
              · by_cases hw2 : w = j₂
                · subst w; simp [hj₂_not.1, hj₂_not.2.1, hj₂_not.2.2]
                · by_cases hwx : w = x
                  · subst w; simp [hw1, hw2]
                  · by_cases hwy : w = y
                    · subst w; simp [hw1, hw2]
                    · by_cases hwy' : w = y'
                      · subst w; simp [hw1, hw2]
                      · simp [hw1, hw2, hwx, hwy, hwy']
            rw [h_er7, h_R7] at hs7
            exact ((((((hreach1.trans (.single hs1)).trans (.single hs2)).trans
              (.single hs3)).trans (.single hs4)).trans (.single hs5)).trans
              (.single hs6)).trans (.single hs7)

end ActivatePairFive

end Papers.arxiv_2506_03319
