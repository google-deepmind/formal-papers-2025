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

public import Papers.arxiv_2506_03319.Greedy
public import Papers.arxiv_2506_03319.PlanarSeparation

import Mathlib.Data.Finset.Card

/-!
# Unlocking Engines for Weakly Clean Independent Sets in Planar Graphs

Core reconfiguration engines for Section 3.5 (`sec:weaklyclean`) of Nicolas Bousquet and Daniel W.
Cranston, *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
(`arXiv:2506.03319v2`): minimal-length unlocking sequences with reverse-cancellation,
reconfiguration within pairs of $2$-classes, and the base theorem for unlocking a $2$-class of size
at least `7`.

## Main declarations

- `reverse_unlock_prefix_with_static`, `exists_minimal_unlock_sequence`,
  `tokenJumpReachable_replace_keyPair_of_unlock`: minimal unlocking sequence and reverse-cancel.
- `tokenJumpReachableWithin_union_of_anticomplete`,
  `tokenJumpReachableWithin_subset_twoClass_of_card_add_lt`,
  `tokenJumpReachableWithin_pair_twoClass_of_anticomplete`: lifting and $2$-class reconfiguration.
- `unlock_seven_activate_threeClean`, `unlock_seven_activate_twoTwoClean`, `unlock_seven_base`:
  base reconfiguration theorems when a $2$-class of size at least `7` can be unlocked.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 2.3 (`C2:sec`, `lem:unlock`) and Section 3.5 (`sec:weaklyclean`, L1219–1432).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 0. Shared Token-Jumping and Two-Class Combinatorics Helpers -/

section Helpers

variable {V : Type*}

private lemma tokenJumpAdj_exists_move [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : TokenJumpAdj G A B) : ∃ u ∈ A, ∃ v ∉ A, B = insert v (A.erase u) :=
  let ⟨_, _, u, hu, v, hv, hEq⟩ := tokenJumpAdj_iff_insert_erase.mp h; ⟨u, hu, v, hv, hEq⟩

private lemma isIndepSet_insert_erase [DecidableEq V] {G : SimpleGraph V} {J : Finset V} {v w : V}
    (hJ : G.IsIndepSet (J : Set V)) (hno : ∀ u ∈ J.erase v, ¬ G.Adj u w) :
    G.IsIndepSet ((insert w (J.erase v) : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
  exacts [hpq rfl, hno q hq' hadj.symm, hno p hp' hadj,
    hJ (mem_of_mem_erase hp') (mem_of_mem_erase hq') hpq hadj]

private lemma isIndepSet_union_of_anticomplete [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsIndepSet ((A ∪ B : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_union.mp hp with hpA | hpB <;> rcases mem_union.mp hq with hqA | hqB
  exacts [hA hpA hqA hpq hadj, hno p hpA q hqB hadj, hno q hqA p hpB hadj.symm, hB hpB hqB hpq hadj]

private lemma tokenJump_move [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hS : G.IsIndepSet (S : Set V)) (hu : u ∈ S) (hv : v ∉ S)
    (hno : ∀ w ∈ S, w ≠ u → ¬ G.Adj w v) : TokenJumpAdj G S (insert v (S.erase u)) :=
  TokenJumpAdj.of_insert_erase hS
    (isIndepSet_insert_erase hS fun w hw ↦ hno w (mem_of_mem_erase hw) (mem_erase.mp hw).1) hu hv

private lemma tokenJump_from_base [DecidableEq V] {G : SimpleGraph V} {I_s R Add : Finset V}
    {u v : V} (hInd : G.IsIndepSet (((I_s \ R) ∪ Add : Finset V) : Set V))
    (hdisj : Disjoint I_s Add) (huIs : u ∈ I_s) (huR : u ∉ R) (hvIs : v ∉ I_s) (hvAdd : v ∉ Add)
    (hnoIs : ∀ w ∈ I_s, w ∉ R → w ≠ u → ¬ G.Adj w v) (hnoAdd : ∀ w ∈ Add, ¬ G.Adj w v) :
    TokenJumpAdj G ((I_s \ R) ∪ Add) ((I_s \ insert u R) ∪ insert v Add) := by
  have heq : insert v (((I_s \ R) ∪ Add).erase u) = (I_s \ insert u R) ∪ insert v Add := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hdisj huIs), sdiff_insert,
      union_insert]
  rw [← heq]
  exact tokenJump_move hInd (mem_union_left _ (mem_sdiff.mpr ⟨huIs, huR⟩))
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hvIs (mem_sdiff.mp h1).1) hvAdd)
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 ↦ hnoIs w (mem_sdiff.mp h1).1 (mem_sdiff.mp h1).2 hwu) (hnoAdd w)

private lemma tokenJump_in_add [DecidableEq V] {G : SimpleGraph V} {I_s R Add : Finset V}
    {u v : V} (hInd : G.IsIndepSet (((I_s \ R) ∪ Add : Finset V) : Set V))
    (hdisj : Disjoint I_s Add) (huAdd : u ∈ Add) (hvIs : v ∉ I_s) (hvAdd : v ∉ Add)
    (hnoIs : ∀ w ∈ I_s, w ∉ R → ¬ G.Adj w v) (hnoAdd : ∀ w ∈ Add, w ≠ u → ¬ G.Adj w v) :
    TokenJumpAdj G ((I_s \ R) ∪ Add) ((I_s \ R) ∪ insert v (Add.erase u)) := by
  have heq : insert v (((I_s \ R) ∪ Add).erase u) = (I_s \ R) ∪ insert v (Add.erase u) := by
    rw [erase_union_distrib,
      erase_eq_of_notMem fun h ↦ disjoint_right.mp hdisj huAdd (mem_sdiff.mp h).1, union_insert]
  rw [← heq]
  exact tokenJump_move hInd (mem_union_right _ huAdd)
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hvIs (mem_sdiff.mp h1).1) hvAdd)
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 ↦ hnoIs w (mem_sdiff.mp h1).1 (mem_sdiff.mp h1).2) (fun h2 ↦ hnoAdd w h2 hwu)

private lemma tokenJump_to_base [DecidableEq V] {G : SimpleGraph V} {I_s R Add : Finset V}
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
  exact tokenJump_move hInd (mem_union_right _ huAdd)
    (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ (mem_sdiff.mp h1).2 hvR) (disjoint_left.mp hdisj hvIs))
    fun w hw hwu ↦ (mem_union.mp hw).elim
      (fun h1 hadj ↦ hIs (mem_sdiff.mp h1).1 hvIs hadj.ne hadj) (fun h2 ↦ hnoAdd w h2 hwu)

private lemma tokenJumpReachable_congr [DecidableEq V] {G : SimpleGraph V}
    {I_s R₁ R₂ A₁ A₂ R₂' A₂' : Finset V}
    (h : TokenJumpReachable G ((I_s \ R₁) ∪ A₁) ((I_s \ R₂) ∪ A₂))
    (hR : I_s \ R₂ = I_s \ R₂') (hA : A₂ = A₂') :
    TokenJumpReachable G ((I_s \ R₁) ∪ A₁) ((I_s \ R₂') ∪ A₂') := by rwa [hR, hA] at h

private lemma isIndepSet_pair [DecidableEq V] {G : SimpleGraph V} {a b : V} (hnadj : ¬ G.Adj a b) :
    G.IsIndepSet (({a, b} : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
  exacts [hpq rfl, hnadj (mem_singleton.mp hq' ▸ hadj), hnadj (mem_singleton.mp hp' ▸ hadj.symm),
    hpq ((mem_singleton.mp hp').trans (mem_singleton.mp hq').symm)]

private lemma pair_subset [DecidableEq V] {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset V) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)

private lemma le_card_sdiff_filter [DecidableEq V] {S : Finset V} (p : V → Prop) [DecidablePred p]
    {k : ℕ} (h : k + (S.filter p).card ≤ S.card) : k ≤ (S \ S.filter p).card := by
  have := card_sdiff_add_card_eq_card (filter_subset p S); omega

private lemma pair_eq_of_mem_card_two [DecidableEq V] {Y : Finset V} {a : V}
    (hY : Y.card = 2) (ha : a ∈ Y) : ∃ b ∈ Y, b ≠ a ∧ Y = {a, b} := by
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp (show (Y.erase a).card = 1 by rw [card_erase_of_mem ha, hY])
  have hb_mem : b ∈ Y.erase a := hb_eq ▸ mem_singleton_self b
  exact ⟨b, mem_of_mem_erase hb_mem, (mem_erase.mp hb_mem).1, by rw [← insert_erase ha, hb_eq]⟩

private lemma sdiff_insert_insert_sdiff_erase_inter [DecidableEq V] (I_s Y_D : Finset V) (ja jb : V)
    (hjbYD : jb ∉ Y_D) :
    I_s \ (insert jb (insert ja Y_D) \ ((I_s ∩ Y_D).erase ja)) = I_s \ ({ja, jb} : Finset V) := by
  ext u; simp only [mem_sdiff, mem_insert, mem_erase, mem_inter, mem_singleton, not_or]
  refine ⟨fun ⟨huIs, h⟩ ↦ ⟨huIs, fun hua ↦ h ⟨Or.inr (Or.inl hua), fun h' ↦ h'.1 hua⟩,
      fun hub ↦ h ⟨Or.inl hub, fun h' ↦ hjbYD (hub ▸ h'.2.2)⟩⟩,
    fun ⟨huIs, hua, hub⟩ ↦ ⟨huIs, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  rcases h1 with rfl | rfl | huD; exacts [hub rfl, hua rfl, h2 ⟨hua, huIs, huD⟩]

private lemma return_at_most_one_to_base [DecidableEq V] {G : SimpleGraph V}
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
    have hstep := tokenJump_to_base hInd hIs hdisj_Is (mem_union_left _ hwW)
      (hM_sub_Is hmM) (hM_sub_R hmM) fun x hx hne hadj ↦ (mem_union.mp hx).elim
        (fun hW ↦ hne (mem_singleton.mp (hw_eq ▸ hW))) (fun hF ↦ hF_no_M x hF m hmM hadj)
    rw [show R.erase m = R \ M by rw [hm_eq, sdiff_singleton_eq_erase],
      show (W ∪ F).erase w = F by
        rw [hw_eq, erase_union_distrib, erase_singleton, empty_union,
          erase_eq_of_notMem (disjoint_left.mp hdisj_WF hwW)]] at hstep
    exact .single hstep

private lemma return_pair_via_buffer [DecidableEq V] {G : SimpleGraph V}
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
  have hstep1 := tokenJump_in_add hInd hdisj_Is (mem_union_left _ (mem_insert_self _ _)) hbufIs
    (fun h ↦ (mem_union.mp h).elim hbufW hbufF) hbuf_no_Is (fun x hx _ ↦ hbuf_no_Add x hx)
  rw [show insert buf (({wb, wc} ∪ F : Finset V).erase wb) = insert wc (insert buf F) by
    rw [erase_union_distrib, erase_insert (by simp [hwbc]), erase_eq_of_notMem hwbF,
      singleton_union, insert_comm]] at hstep1
  have hdisj1 : Disjoint I_s (insert wc (insert buf F)) := disjoint_insert_right.mpr
    ⟨fun h ↦ disjoint_left.mp hdisj_Is h (mem_union_left _ (by simp)),
     disjoint_insert_right.mpr ⟨hbufIs, hdisj_Is.mono_right subset_union_right⟩⟩
  have hstep2 := tokenJump_to_base hstep1.isIndepSet_right hIs hdisj1 (mem_insert_self _ _)
    hm₁Is hm₁R fun x hx hne hadj ↦ (mem_insert.mp hx).elim hne fun hx' ↦ (mem_insert.mp hx').elim
      (fun h ↦ hbuf_no_m₁ (h ▸ hadj)) (fun hF ↦ hF_no_m₁ x hF hadj)
  rw [erase_insert (fun h ↦ (mem_insert.mp h).elim hbuf_wc.symm hwcF)] at hstep2
  have hstep3 := tokenJump_to_base hstep2.isIndepSet_right hIs
    (hdisj1.mono_right (subset_insert wc _)) (mem_insert_self _ _) hm₂Is
    (mem_erase.mpr ⟨hm12.symm, hm₂R⟩)
    fun x hx hne hadj ↦ (mem_insert.mp hx).elim hne (fun hxF ↦ hF_no_m₂ x hxF hadj)
  rw [show (R.erase m₁).erase m₂ = R \ {m₁, m₂} by rw [sdiff_insert, sdiff_singleton_eq_erase,
    erase_right_comm], erase_insert hbufF] at hstep3
  exact ((TokenJumpReachable.single hstep1).trans (.single hstep2)).trans (.single hstep3)

private lemma erase_erase_eq_sdiff_pair [DecidableEq V] (I_s : Finset V) (a b : V) :
    (I_s.erase a).erase b = I_s \ ({a, b} : Finset V) := by
  rw [sdiff_insert, sdiff_singleton_eq_erase, erase_right_comm]

private lemma isTokenJumpSeq_take {G : SimpleGraph V} {L : List (Finset V)}
    (h : IsTokenJumpSeq G L) (m : ℕ) : IsTokenJumpSeq G (L.take m) :=
  isTokenJumpSeq_iff.mpr ((isTokenJumpSeq_iff.mp h).take m)

private lemma head_getElem_zero {α : Type*} {L : List α} {a : α}
    (hhead : L.head? = some a) (h0 : 0 < L.length) : L[0] = a := by
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos h0), Option.some.injEq,
    List.head_eq_getElem_zero] at hhead; exact hhead

private lemma mem_getElem_iff_of_moves_in [DecidableEq V] {I₀ : Finset V} {L : List (Finset V)}
    {S : Set V} (hhead : L.head? = some I₀)
    (hmoves : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ S ∧ v ∈ S)
    (i : ℕ) (hi : i + 1 < L.length) (w : V) (hw : w ∉ S) : w ∈ L[i] ↔ w ∈ I₀ := by
  induction i with
  | zero => rw [head_getElem_zero hhead (by omega)]
  | succ j ih =>
    obtain ⟨u, _, v, _, hEq, huS, hvS⟩ := hmoves j (by omega)
    rw [hEq, mem_insert, mem_erase]
    simp only [show w ≠ v from fun h ↦ hw (h ▸ hvS), false_or,
      show w ≠ u from fun h ↦ hw (h ▸ huS), ne_eq, not_false_eq_true, true_and]
    exact ih (by omega)

private lemma take_succ_props {α : Type*} {L : List α} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).length = i + 1 ∧ L.take (i + 1) ≠ [] ∧
    (L.take (i + 1)).head? = L.head? ∧ (L.take (i + 1)).getLast? = some L[i] := by
  have hlen : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hne : L.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hlen, hne, by rw [List.head?_take]; simp, ?_⟩
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]; simp [hlen]

private lemma isTokenJumpSeq_append_singleton {G : SimpleGraph V} {M : List (Finset V)}
    {A B : Finset V} (hseq : IsTokenJumpSeq G M) (hlast : M.getLast? = some A)
    (hadj : TokenJumpAdj G A B) : IsTokenJumpSeq G (M ++ [B]) :=
  hseq.append (isTokenJumpSeq_singleton G B) fun X hX Y hY ↦ by
    rw [hlast, Option.mem_some_iff] at hX; rw [List.head?_cons, Option.mem_some_iff] at hY
    rw [← hX, ← hY]; exact hadj

private lemma tokenJumpReachable_getElem {G : SimpleGraph V} {I₀ : Finset V} {L : List (Finset V)}
    (hseq : IsTokenJumpSeq G L) (hhead : L.head? = some I₀) {i : ℕ} (hi : i < L.length) :
    TokenJumpReachable G I₀ L[i] :=
  let ⟨_, _, h1, h2⟩ := take_succ_props hi
  tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr
    ⟨L.take (i + 1), isTokenJumpSeq_take hseq (i + 1), h1.trans hhead, h2⟩

private lemma connected_component_induce {G : SimpleGraph V} {V'' : Set V} {z : V} (hz : z ∈ V'') :
    (G.induce {w : V | ∃ hw : w ∈ V'', (G.induce V'').Reachable ⟨z, hz⟩ ⟨w, hw⟩}).Connected := by
  set K : Set V := {w : V | ∃ hw : w ∈ V'', (G.induce V'').Reachable ⟨z, hz⟩ ⟨w, hw⟩}
  have hreach_z : ∀ w : K, (G.induce K).Reachable ⟨z, ⟨hz, .refl _⟩⟩ w := by
    rintro ⟨w, hwV, ⟨p⟩⟩
    have hwalk : ∀ {x y : V''} (q : (G.induce V'').Walk x y) (hxK : x.1 ∈ K),
        (G.induce K).Reachable ⟨x.1, hxK⟩ ⟨y.1, ⟨y.2, hxK.2.trans q.reachable⟩⟩ := by
      intro x y q hxK; induction q with
      | nil => exact .refl _
      | @cons a' b' _ hadj q' ih =>
        have hbK : b'.1 ∈ K := ⟨b'.2, hxK.2.trans hadj.reachable⟩
        exact (Adj.reachable (show (G.induce K).Adj ⟨a'.1, hxK⟩ ⟨b'.1, hbK⟩ from hadj)).trans
          (ih hbK)
    exact hwalk p ⟨hz, .refl _⟩
  exact @Connected.mk _ _ (fun a b ↦ (hreach_z a).symm.trans (hreach_z b)) ⟨⟨z, ⟨hz, .refl _⟩⟩⟩

private lemma build_projected_seq [DecidableEq V] {G : SimpleGraph V} {I₀ : Finset V}
    {V'' K : Set V} [DecidablePred (· ∈ K)] {L : List (Finset V)}
    (hI₀ind : G.IsIndepSet (I₀ : Set V)) (hK_sub : K ⊆ V'')
    (hK_closed : ∀ {u v : V}, u ∈ V'' → v ∈ V'' → G.Adj u v → (u ∈ K ↔ v ∈ K))
    (hhead : L.head? = some I₀)
    (hL_ind : ∀ (i : ℕ) (hi : i < L.length), G.IsIndepSet (L[i] : Set V))
    (hstep_props : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ V'' ∧ v ∈ V'' ∧ G.Adj u v) :
    let projK : Finset V → Finset V := fun A ↦ (A.filter (· ∈ K)) ∪ (I₀.filter (· ∉ K))
    (∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ V'' → (w ∈ L[i] ↔ w ∈ I₀)) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), G.IsIndepSet (projK L[i] : Set V)) ∧
    (∀ (m : ℕ) (hm : m + 1 < L.length), ∃ M : List (Finset V),
      IsTokenJumpSeq G M ∧ M.head? = some I₀ ∧ M.getLast? = some (projK L[m]) ∧
      M.length ≤ m + 1 ∧
      ((∃ i : ℕ, ∃ hi : i < m, ∃ u ∈ L[i]'(by omega), u ∉ L[i + 1]'(by omega) ∧ u ∉ K) →
        M.length < m + 1)) := by
  intro projK
  have hL_out : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ V'' → (w ∈ L[i] ↔ w ∈ I₀) :=
    mem_getElem_iff_of_moves_in hhead fun i hi ↦
      let ⟨u, hu, v, hv, hEq, huV, hvV, _⟩ := hstep_props i hi; ⟨u, hu, v, hv, hEq, huV, hvV⟩
  have hprojK_ind : ∀ (i : ℕ) (hi : i + 1 < L.length), G.IsIndepSet (projK L[i] : Set V) :=
    fun i hi ↦ isIndepSet_union_of_anticomplete
      ((hL_ind i (by omega)).mono (coe_subset.mpr (filter_subset _ _)))
      (hI₀ind.mono (coe_subset.mpr (filter_subset _ _))) fun _ ha b hb hadj ↦ by
        obtain ⟨haL, haK⟩ := mem_filter.mp ha; obtain ⟨hbI, hbnK⟩ := mem_filter.mp hb
        by_cases hbV : b ∈ V''
        · exact hbnK ((hK_closed (hK_sub haK) hbV hadj).mp haK)
        · exact hL_ind i (by omega) haL ((hL_out i hi b hbV).mpr hbI) hadj.ne hadj
  refine ⟨hL_out, hprojK_ind, fun m hm ↦ ?_⟩
  induction m with
  | zero =>
    have h0 : projK L[0] = I₀ := by
      dsimp only [projK]; rw [head_getElem_zero hhead (by omega), filter_union_filter_not_eq]
    exact ⟨[I₀], isTokenJumpSeq_singleton G I₀, rfl, by rw [List.getLast?_singleton, h0], le_rfl,
      fun ⟨_, hi, _⟩ ↦ by omega⟩
  | succ j ih =>
    obtain ⟨M, hMseq, hMhead, hMlast, hMlen, hMstrict⟩ := ih (by omega)
    obtain ⟨u, hu, v, hv, hEq, huV, hvV, huv⟩ := hstep_props j (by omega)
    by_cases huK : u ∈ K
    · have hvK : v ∈ K := (hK_closed huV hvV huv).mp huK
      have hproj_eq : projK L[j + 1] = insert v ((projK L[j]).erase u) := by
        ext w; simp only [projK, hEq, mem_union, mem_filter, mem_insert, mem_erase]
        by_cases hwK : w ∈ K <;> [simp [hwK]; simp [hwK, show w ≠ u from fun h ↦ hwK (h ▸ huK),
          show w ≠ v from fun h ↦ hwK (h ▸ hvK)]]
      have hadj : TokenJumpAdj G (projK L[j]) (projK L[j + 1]) :=
        hproj_eq ▸ TokenJumpAdj.of_insert_erase (hprojK_ind j (by omega))
          (hproj_eq ▸ hprojK_ind (j + 1) hm) (mem_union_left _ (mem_filter.mpr ⟨hu, huK⟩))
          (fun hmem ↦ (mem_union.mp hmem).elim (fun h ↦ hv (mem_filter.mp h).1)
            (fun h ↦ (mem_filter.mp h).2 hvK))
      refine ⟨M ++ [projK L[j + 1]], isTokenJumpSeq_append_singleton hMseq hMlast hadj,
        by rw [List.head?_append_of_ne_nil _ (fun h ↦ by simp [h] at hMhead), hMhead],
        by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton],
        by simp only [List.length_append, List.length_singleton]; omega,
        fun ⟨i, hi, u', hu'L, hu'not, hu'K⟩ ↦ ?_⟩
      simp only [List.length_append, List.length_singleton]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · have := hMstrict ⟨i, hilt, u', hu'L, hu'not, hu'K⟩; omega
      · exact (hu'K (by_contra fun hne ↦ hu'not (hEq ▸ mem_insert_of_mem
          (mem_erase.mpr ⟨fun h ↦ hne (h ▸ huK), hu'L⟩)))).elim
    · have hvK : v ∉ K := fun h ↦ huK ((hK_closed huV hvV huv).mpr h)
      have hproj_same : projK L[j + 1] = projK L[j] := by
        ext w; simp only [projK, hEq, mem_union, mem_filter, mem_insert, mem_erase]
        by_cases hwK : w ∈ K <;> [simp [hwK, show w ≠ u from fun h ↦ huK (h ▸ hwK),
          show w ≠ v from fun h ↦ hvK (h ▸ hwK)]; simp [hwK]]
      exact ⟨M, hMseq, hMhead, by rw [hMlast, hproj_same], by omega, fun _ ↦ by omega⟩

variable [Fintype V] [DecidableEq V]

private lemma not_mem_I_s_of_mem_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {v : V} (hIsX : I_s ⊆ X) (hv : v ∈ projClass G X Y) : v ∉ I_s :=
  fun h ↦ (mem_projClass_iff.mp hv).1 (hIsX h)

private lemma disjoint_I_s_of_subset_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y W : Finset V} (hIsX : I_s ⊆ X) (hW : W ⊆ projClass G X Y) : Disjoint I_s W :=
  disjoint_left.mpr fun _ huIs huW ↦ not_mem_I_s_of_mem_projClass hIsX (hW huW) huIs

private lemma disjoint_I_s_pair_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {a b : V} (hIsX : I_s ⊆ X)
    (ha : a ∈ projClass G X Y) (hb : b ∈ projClass G X Y) : Disjoint I_s ({a, b} : Finset V) :=
  disjoint_I_s_of_subset_projClass hIsX (pair_subset ha hb)

private lemma not_mem_pair_of_disjoint_projClass {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y₁ Y₂ : Finset V} {a b₁ b₂ : V} (hdisj : Disjoint (projClass G X Y₁) (projClass G X Y₂))
    (ha : a ∈ projClass G X Y₁) (hb₁ : b₁ ∈ projClass G X Y₂) (hb₂ : b₂ ∈ projClass G X Y₂) :
    a ∉ ({b₁, b₂} : Finset V) := fun h ↦ disjoint_left.mp hdisj ha (pair_subset hb₁ hb₂ h)

private lemma not_adj_of_mem_projClass_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {a b v u : V} (hIsX : I_s ⊆ X) (hY : Y = {a, b})
    (hv : v ∈ projClass G X Y) (hu : u ∈ I_s) (hua : u ≠ a) (hub : u ≠ b) : ¬ G.Adj u v :=
  fun hadj ↦ by
    have h := (adj_iff_mem_of_mem_projClass hv (hIsX hu)).mp hadj.symm; rw [hY] at h
    exact (mem_insert.mp h).elim hua (fun h' ↦ hub (mem_singleton.mp h'))

private lemma not_adj_pair_of_mem_projClass_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} {a b v₁ v₂ u : V} (hIsX : I_s ⊆ X) (hY : Y = {a, b})
    (hv₁ : v₁ ∈ projClass G X Y) (hv₂ : v₂ ∈ projClass G X Y)
    (hu : u ∈ I_s) (hua : u ≠ a) (hub : u ≠ b) :
    ∀ f ∈ ({v₁, v₂} : Finset V), ¬ G.Adj f u := fun _ hf hadj ↦
  (mem_insert.mp hf).elim
    (fun h ↦ not_adj_of_mem_projClass_pair hIsX hY hv₁ hu hua hub (h ▸ hadj).symm)
    (fun h ↦ not_adj_of_mem_projClass_pair hIsX hY hv₂ hu hua hub (mem_singleton.mp h ▸ hadj).symm)

private lemma return_pair_via_projClass_buffer {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s R F Y_D Y_B : Finset V} {wb wc buf m₁ m₂ b₁ b₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hInd : G.IsIndepSet (((I_s \ R) ∪ ({wb, wc} ∪ F) : Finset V) : Set V))
    (hDB : Y_D ≠ Y_B) (hYB : Y_B = {b₁, b₂}) (hb₁R : b₁ ∈ R) (hb₂R : b₂ ∈ R)
    (hwbD : wb ∈ projClass G X Y_D) (hwcD : wc ∈ projClass G X Y_D)
    (hbufB : buf ∈ projClass G X Y_B) (hwbc : wb ≠ wc) (hm12 : m₁ ≠ m₂)
    (hdisj_IsF : Disjoint I_s F) (hdisj_WF : Disjoint ({wb, wc} : Finset V) F) (hbufF : buf ∉ F)
    (hm₁Is : m₁ ∈ I_s) (hm₂Is : m₂ ∈ I_s) (hm₁R : m₁ ∈ R) (hm₂R : m₂ ∈ R)
    (hm₁b₁ : m₁ ≠ b₁) (hm₁b₂ : m₁ ≠ b₂)
    (hbuf_no_Add : ∀ x ∈ ({wb, wc} ∪ F : Finset V), ¬ G.Adj x buf)
    (hF_no_m₁ : ∀ f ∈ F, ¬ G.Adj f m₁) (hF_no_m₂ : ∀ f ∈ F, ¬ G.Adj f m₂) :
    TokenJumpReachable G ((I_s \ R) ∪ ({wb, wc} ∪ F)) ((I_s \ (R \ {m₁, m₂})) ∪ F) :=
  return_pair_via_buffer hIs hInd hwbc hm12
    (disjoint_union_right.mpr ⟨disjoint_I_s_pair_projClass hIsX hwbD hwcD, hdisj_IsF⟩)
    hdisj_WF (not_mem_I_s_of_mem_projClass hIsX hbufB) hbufF
    (not_mem_pair_of_disjoint_projClass (disjoint_projClass hDB).symm hbufB hwbD hwcD)
    hm₁Is hm₂Is hm₁R hm₂R
    (fun _ huIs huR ↦ not_adj_of_mem_projClass_pair hIsX hYB hbufB huIs
      (fun h ↦ huR (h ▸ hb₁R)) (fun h ↦ huR (h ▸ hb₂R)))
    hbuf_no_Add
    (fun hadj ↦ not_adj_of_mem_projClass_pair hIsX hYB hbufB hm₁Is hm₁b₁ hm₁b₂ hadj.symm)
    hF_no_m₁ hF_no_m₂

private lemma exists_indep_subset_twoClass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y S : Finset V} {k : ℕ} (hY : Y.card = 2)
    (hSsub : S ⊆ projClass G X Y) (hC : 2 * k + 1 ≤ (projClass G X Y).card)
    (hS : 2 * k - 1 ≤ S.card) :
    ∃ T : Finset V, T ⊆ S ∧ G.IsIndepSet (T : Set V) ∧ T.card = k := by
  have hex : ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ k ≤ I.card := by
    by_cases heq : S = projClass G X Y
    · subst heq; obtain ⟨I, hIS, hIind, _⟩ :=
        exists_isIndepSet_twoClass_two_mul_card_add_one_ge hG hY
      exact ⟨I, hIS, hIind, by omega⟩
    · obtain ⟨I, hIS, hIind, _⟩ := exists_isIndepSet_ssubset_twoClass_two_mul_card_ge hG hY
        (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, heq⟩)
      exact ⟨I, hIS, hIind, by omega⟩
  obtain ⟨I, hIS, hIind, hIk⟩ := hex; obtain ⟨T, hTI, hTk⟩ := exists_subset_card_eq hIk
  exact ⟨T, hTI.trans hIS, hIind.mono (coe_subset.mpr hTI), hTk⟩

private lemma exists_indep_pair_twoClass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X Y S : Finset V} (hY : Y.card = 2)
    (hSsub : S ⊆ projClass G X Y) (hC5 : 5 ≤ (projClass G X Y).card) (hS3 : 3 ≤ S.card) :
    ∃ u v : V, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ G.Adj u v := by
  obtain ⟨P, hPS, hPind, hP2⟩ := exists_indep_subset_twoClass (k := 2) hG hY hSsub hC5 hS3
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP2
  exact ⟨u, v, hPS (by simp), hPS (by simp), huv, hPind (by simp) (by simp) huv⟩

private lemma keyPair_eq_of_isWeaklyGreedyWith {G : SimpleGraph V} [DecidableRel G.Adj]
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

end Helpers

/-! ### 1. Minimal-Length Unlocking Sequence Engine -/

section MinimalUnlockSequence

variable {V : Type*} [DecidableEq V]

/-- Reverse-cancellation lemma: if every step `0, ..., L.length - 3` of a token-jump sequence `L`
starting at `I_s` only moves tokens inside `Z`, then replacing a subset `A` (disjoint from `Z`)
by an independent set `W` anticomplete to both `Z` and `I_s \ A` allows reversing the prefix of `L`
from `(L[L.length - 2] \ A) ∪ W` back to `(I_s \ A) ∪ W`. -/
theorem reverse_unlock_prefix_with_static {G : SimpleGraph V}
    {I_s A W Z : Finset V} {L : List (Finset V)} (hlen : 2 ≤ L.length)
    (hseq : IsTokenJumpSeq G L) (hhead : L.head? = some I_s)
    (hIs : G.IsIndepSet (I_s : Set V))
    (hmoves : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ Z ∧ v ∈ Z)
    (hAZ : Disjoint A Z) (hWind : G.IsIndepSet (W : Set V))
    (hWZ : IsAnticomplete G W Z) (hWIs : IsAnticomplete G W (I_s \ A)) :
    TokenJumpReachable G ((L[L.length - 2]'(by omega) \ A) ∪ W) ((I_s \ A) ∪ W) := by
  have hWZ' := isAnticomplete_iff.mp hWZ; have hWIs' := isAnticomplete_iff.mp hWIs
  have hout : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ Z → (w ∈ L[i] ↔ w ∈ I_s) :=
    mem_getElem_iff_of_moves_in (S := (Z : Set V)) hhead hmoves
  have hstep_ind : ∀ (i : ℕ) (hi : i + 1 < L.length),
      G.IsIndepSet (((L[i] \ A) ∪ W : Finset V) : Set V) := fun i hi ↦
    isIndepSet_union_of_anticomplete
      (((tokenJumpReachable_getElem hseq hhead (by omega)).isIndepSet_right hIs).mono
        (coe_subset.mpr sdiff_subset)) hWind fun a ha b hb hadj ↦
      let ⟨haL, haA⟩ := mem_sdiff.mp ha
      if haZ : a ∈ Z then hWZ'.2 b hb a haZ hadj.symm
      else hWIs'.2 b hb a (mem_sdiff.mpr ⟨(hout i hi a haZ).mp haL, haA⟩) hadj.symm
  have hfwd : ∀ (m : ℕ) (hm : m + 1 < L.length),
      TokenJumpReachable G ((I_s \ A) ∪ W) ((L[m] \ A) ∪ W) := by
    intro m; induction m with
    | zero => intro _; rw [head_getElem_zero hhead (by omega)]; exact .refl
    | succ j ih =>
      intro hj; obtain ⟨u, hu, v, hv, hEq, huZ, hvZ⟩ := hmoves j (by omega)
      have huA := disjoint_right.mp hAZ huZ; have hvA := disjoint_right.mp hAZ hvZ
      have huW := disjoint_right.mp hWZ'.1 huZ; have hvW := disjoint_right.mp hWZ'.1 hvZ
      have hJeq : (L[j + 1] \ A) ∪ W = insert v (((L[j] \ A) ∪ W).erase u) := by
        rw [hEq, erase_union_distrib, erase_eq_of_notMem huW, insert_sdiff_of_notMem _ hvA,
          ← insert_union, ← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase,
          sdiff_right_comm]
      exact (ih (by omega)).trans (.single (hJeq ▸ TokenJumpAdj.of_insert_erase
        (hstep_ind j (by omega)) (hJeq ▸ hstep_ind (j + 1) hj)
        (mem_union_left _ (mem_sdiff.mpr ⟨hu, huA⟩))
        (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ hv (mem_sdiff.mp h1).1) hvW)))
  exact (hfwd (L.length - 2) (by omega)).symm

variable [Fintype V]

private def UnlocksFamily (P : Finset V → Prop) (J : Finset V) : Prop :=
  ∃ Y : Finset V, P Y ∧ IsUnlocked J Y

private lemma subset_of_not_unlocksFamily {G : SimpleGraph V} [DecidableRel G.Adj]
    {X J Y : Finset V} {P : Finset V → Prop} (hP : ∀ Y', P Y' → Y' ∈ twoClassKeys G X)
    (hnot : ¬ UnlocksFamily P J) (hPY : P Y) : Y ⊆ J :=
  isLocked_iff.mp (not_not.mp ((isUnlocked_iff_not_isLocked
    (mem_twoClassKeys_iff.mp (hP Y hPY)).2.1).not.mp fun hu ↦ hnot ⟨Y, hPY, hu⟩))

private lemma disjoint_projClass_of_not_unlocksFamily {G : SimpleGraph V} [DecidableRel G.Adj]
    {X J Y : Finset V} {P : Finset V → Prop} (hP : ∀ Y', P Y' → Y' ∈ twoClassKeys G X)
    (hJ : G.IsIndepSet (J : Set V)) (hnot : ¬ UnlocksFamily P J) (hPY : P Y) :
    Disjoint J (projClass G X Y) :=
  disjoint_left.mpr fun _ hvJ hvC ↦ by
    obtain ⟨x, _, _, hYeq⟩ := card_eq_two.mp (mem_twoClassKeys_iff.mp (hP Y hPY)).2.1
    have hxY : x ∈ Y := hYeq ▸ mem_insert_self _ _
    exact hJ hvJ (subset_of_not_unlocksFamily hP hnot hPY hxY)
      (adj_of_mem_projClass hvC hxY).ne (adj_of_mem_projClass hvC hxY)

/-- Minimal-length unlocking sequence engine parametric in a family `P` of $2$-class key pairs.
Given `I_s` independent and some `Y` satisfying `P Y` that can be unlocked from `I_s`, there exist
a class `Y_D` with `P Y_D` and a shortest token-jump sequence `L` from `I_s` to an independent set
`I'` unlocking `Y_D` such that every strict prefix keeps all `P`-classes locked, and if
`2 ≤ L.length`, the last move removes a key vertex `x_last ∈ Y_D` to `y'`, while `y'` and every
vertex moved in steps `0, ..., L.length - 3` belong to a single connected vertex set `Z` disjoint
from `projClass G X Y ∪ Y` for every `Y` with `P Y`. -/
theorem exists_minimal_unlock_sequence {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s : Finset V} {P : Finset V → Prop}
    (hP : ∀ Y, P Y → Y ∈ twoClassKeys G X)
    (hIs : G.IsIndepSet (I_s : Set V))
    (hcan : ∃ Y, P Y ∧ CanUnlock G I_s Y) :
    ∃ Y_D : Finset V, ∃ L : List (Finset V), ∃ I' : Finset V,
      P Y_D ∧ IsTokenJumpSeq G L ∧ L.head? = some I_s ∧ L.getLast? = some I' ∧
      IsUnlocked I' Y_D ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), ∀ Y, P Y → Y ⊆ L[i]) ∧
      ((L.length = 1 ∧ I' = I_s) ∨
        (∃ (hlen : 2 ≤ L.length) (x_last y' : V) (Z : Finset V),
          x_last ∈ Y_D ∧
          x_last ∈ L[L.length - 2]'(by omega) ∧
          y' ∉ L[L.length - 2]'(by omega) ∧
          I' = insert y' ((L[L.length - 2]'(by omega)).erase x_last) ∧
          y' ∈ Z ∧ (G.induce (Z : Set V)).Connected ∧
          (∀ Y, P Y → Disjoint Z (projClass G X Y) ∧ Disjoint Z Y) ∧
          I' \ I_s ⊆ Z ∧
          (∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ Z → (w ∈ L[i] ↔ w ∈ I_s)) ∧
          (∀ (i : ℕ) (hi : i + 2 < L.length),
            ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ Z ∧ v ∈ Z))) := by
  classical
  have hex_seq : ∃ n : ℕ, ∃ L : List (Finset V),
      L.length = n ∧ IsTokenJumpSeq G L ∧ L.head? = some I_s ∧
      ∃ J, L.getLast? = some J ∧ UnlocksFamily P J := by
    obtain ⟨Y, hPY, hcanY⟩ := hcan; obtain ⟨J, hreach, hunl⟩ := canUnlock_iff.mp hcanY
    obtain ⟨L, hseq, hhead, hlast⟩ := tokenJumpReachable_iff_exists_isTokenJumpSeq.mp hreach
    exact ⟨L.length, L, rfl, hseq, hhead, J, hlast, Y, hPY, hunl⟩
  have hn_min : ∀ m < Nat.find hex_seq, _ := fun _ hm ↦ Nat.find_min hex_seq hm
  obtain ⟨L, hLlen, hLseq, hLhead, I', hLlast, Y_D, hPYD, hYD_unl⟩ := Nat.find_spec hex_seq
  have hLne : L ≠ [] := fun hnil ↦ by simp [hnil] at hLhead
  have hI'_ind : G.IsIndepSet (I' : Set V) :=
    (tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr
      ⟨L, hLseq, hLhead, hLlast⟩).isIndepSet_right hIs
  have hstrict_locked : ∀ (i : ℕ) (hi : i + 1 < L.length), ¬ UnlocksFamily P L[i] :=
    fun i hi hunl_i ↦ let ⟨hlen, _, h1, h2⟩ := take_succ_props (show i < L.length by omega)
      hn_min (i + 1) (by omega)
        ⟨L.take (i + 1), hlen, isTokenJumpSeq_take hLseq _, h1.trans hLhead, L[i], h2, hunl_i⟩
  have hL_ind : ∀ (i : ℕ) (hi : i < L.length), G.IsIndepSet (L[i] : Set V) :=
    fun i hi ↦ (tokenJumpReachable_getElem hLseq hLhead hi).isIndepSet_right hIs
  have hlocked_before : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ Y, P Y → Y ⊆ L[i] :=
    fun i hi Y hPY ↦ subset_of_not_unlocksFamily hP (hstrict_locked i hi) hPY
  refine ⟨Y_D, L, I', hPYD, hLseq, hLhead, hLlast, hYD_unl, hlocked_before, ?_⟩
  by_cases hlen1 : L.length ≤ 1
  · left; rcases L with _ | ⟨A, _ | ⟨B, tl⟩⟩
    · exact (hLne rfl).elim
    · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hLhead hLlast
      exact ⟨rfl, hLlast.symm.trans hLhead⟩
    · simp at hlen1
  · right; have hlen2 : 2 ≤ L.length := by omega
    have hstep_adj : ∀ (i : ℕ) (hi : i + 1 < L.length), TokenJumpAdj G L[i] L[i + 1] :=
      fun i hi ↦ List.isChain_iff_getElem.mp (isTokenJumpSeq_iff.mp hLseq) i hi
    have hlast_eq : L[L.length - 1] = I' := by
      rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq, List.getLast_eq_getElem] at hLlast
      exact hLlast
    have hlast_step : TokenJumpAdj G L[L.length - 2] I' := by
      have h := hstep_adj (L.length - 2) (by omega)
      rwa [show L[L.length - 2 + 1]'(by omega) = L[L.length - 1] by congr 1; omega, hlast_eq] at h
    obtain ⟨x_last, hx_last_mem, y', hy'_notmem, hI'_eq⟩ := tokenJumpAdj_exists_move hlast_step
    have hx_last_YD : x_last ∈ Y_D := by_contra fun hnot ↦
      (isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp (hP Y_D hPYD)).2.1).mp hYD_unl
        (isLocked_iff.mpr fun y hy ↦ hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr
          ⟨fun h ↦ hnot (h ▸ hy), hlocked_before (L.length - 2) (by omega) Y_D hPYD hy⟩))
    let V_out : Set V := {v : V | ∀ Y, P Y → v ∉ projClass G X Y ∧ v ∉ Y}
    have hy'_out : y' ∈ V_out := fun Y hPY ↦
      ⟨fun hy'C ↦ by
        have hYsub : Y ⊆ ({x_last} : Finset V) := fun y hy ↦ mem_singleton.mpr (by_contra fun hne ↦
          hI'_ind (hI'_eq ▸ mem_insert_self _ _) (hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr
            ⟨hne, hlocked_before (L.length - 2) (by omega) Y hPY hy⟩))
            (adj_of_mem_projClass hy'C hy).ne (adj_of_mem_projClass hy'C hy))
        have := (mem_twoClassKeys_iff.mp (hP Y hPY)).2.1
        have hle := card_le_card hYsub; rw [card_singleton] at hle; omega,
       fun hy'Y ↦ hy'_notmem (hlocked_before (L.length - 2) (by omega) Y hPY hy'Y)⟩
    have hstep_props : ∀ (i : ℕ) (hi : i + 2 < L.length),
        ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧
          u ∈ V_out ∧ v ∈ V_out ∧ G.Adj u v := by
      intro i hi; obtain ⟨u, hu, v, hv, hEq⟩ := tokenJumpAdj_exists_move (hstep_adj i (by omega))
      have hu_out : u ∈ V_out := fun Y hPY ↦
        ⟨fun huC ↦ disjoint_left.mp (disjoint_projClass_of_not_unlocksFamily hP
            (hL_ind i (by omega)) (hstrict_locked i (by omega)) hPY) hu huC,
         fun huY ↦ (mem_insert.mp (hEq ▸ hlocked_before (i + 1) (by omega) Y hPY huY)).elim
            (fun h : u = v ↦ hv (h ▸ hu)) (fun h ↦ (mem_erase.mp h).1 rfl)⟩
      have hv_out : v ∈ V_out := fun Y hPY ↦
        ⟨fun hvC ↦ disjoint_left.mp (disjoint_projClass_of_not_unlocksFamily hP
            (hL_ind (i + 1) (by omega)) (hstrict_locked (i + 1) (by omega)) hPY)
            (hEq ▸ mem_insert_self _ _) hvC,
         fun hvY ↦ hv (hlocked_before i (by omega) Y hPY hvY)⟩
      have huv_adj : G.Adj u v := by_contra fun hnadj ↦ by
        have hx_i := hlocked_before i (by omega) Y_D hPYD hx_last_YD
        let J_short : Finset V := insert v (L[i].erase x_last)
        have hJ_short_ind : G.IsIndepSet (J_short : Set V) :=
          isIndepSet_insert_erase (hL_ind i (by omega)) fun w hw hwv ↦
            if hwu : w = u then hnadj (hwu ▸ hwv)
            else hL_ind (i + 1) (by omega) (hEq ▸ mem_insert_of_mem
              (mem_erase.mpr ⟨hwu, mem_of_mem_erase hw⟩)) (hEq ▸ mem_insert_self _ _) hwv.ne hwv
        have hunl_s : IsUnlocked J_short Y_D := by
          rw [isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp (hP Y_D hPYD)).2.1, isLocked_iff]
          intro hsub; exact (mem_insert.mp (hsub hx_last_YD)).elim
            (fun h : x_last = v ↦ hv (h ▸ hx_i)) (fun h ↦ (mem_erase.mp h).1 rfl)
        obtain ⟨hlen_t, hne_t, hhead_t, hlast_t⟩ := take_succ_props (show i < L.length by omega)
        exact hn_min (i + 2) (by omega) ⟨L.take (i + 1) ++ [J_short], by simp [hlen_t],
          isTokenJumpSeq_append_singleton (isTokenJumpSeq_take hLseq _) hlast_t
            (TokenJumpAdj.of_insert_erase (hL_ind i (by omega)) hJ_short_ind hx_i hv),
          by rw [List.head?_append_of_ne_nil _ hne_t, hhead_t, hLhead],
          J_short, by simp, Y_D, hPYD, hunl_s⟩
      exact ⟨u, hu, v, hv, hEq, hu_out, hv_out, huv_adj⟩
    let K : Set V := {w : V | ∃ hw : w ∈ V_out, (G.induce V_out).Reachable ⟨y', hy'_out⟩ ⟨w, hw⟩}
    let Z : Finset V := univ.filter (· ∈ K)
    have hK_sub : K ⊆ V_out := fun _ ⟨hw, _⟩ ↦ hw; have hy'K : y' ∈ K := ⟨hy'_out, .refl _⟩
    have hK_closed : ∀ {u v : V}, u ∈ V_out → v ∈ V_out → G.Adj u v → (u ∈ K ↔ v ∈ K) :=
      fun hu hv hadj ↦ ⟨fun ⟨_, hr⟩ ↦ ⟨hv, hr.trans (Adj.reachable (G := G.induce V_out) hadj)⟩,
        fun ⟨_, hr⟩ ↦ ⟨hu, hr.trans (Adj.reachable (G := G.induce V_out) hadj.symm)⟩⟩
    obtain ⟨hL_out, hprojK_ind, hbuild⟩ :=
      build_projected_seq hIs hK_sub hK_closed hLhead hL_ind hstep_props
    have hmoves_Z : ∀ (i : ℕ) (hi : i + 2 < L.length),
        ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ Z ∧ v ∈ Z := by
      intro i hi; obtain ⟨u, hu, v, hv, hEq, huV, hvV, huv⟩ := hstep_props i hi
      suffices huK : u ∈ K from ⟨u, hu, v, hv, hEq, mem_filter.mpr ⟨mem_univ _, huK⟩,
        mem_filter.mpr ⟨mem_univ _, (hK_closed huV hvV huv).mp huK⟩⟩
      by_contra huNotK
      obtain ⟨M, hMseq, hMhead, hMlast, _, hMstrict⟩ := hbuild (L.length - 2) (by omega)
      have hMlt : M.length < L.length - 1 := by
        have := hMstrict ⟨i, by omega, u, hu, fun h ↦ (mem_insert.mp (hEq ▸ h)).elim
          (fun h1 : u = v ↦ hv (h1 ▸ hu)) (fun h2 ↦ (mem_erase.mp h2).1 rfl), huNotK⟩; omega
      let Q : Finset V := (L[L.length - 2]'(by omega)).filter (· ∈ K) ∪ I_s.filter (· ∉ K)
      have hx_notV : x_last ∉ V_out := fun h ↦ (h Y_D hPYD).2 hx_last_YD
      have hx_notK : x_last ∉ K := fun h ↦ hx_notV (hK_sub h)
      let Q' : Finset V := insert y' (Q.erase x_last)
      have hQ'_ind : G.IsIndepSet (Q' : Set V) :=
        isIndepSet_insert_erase (hprojK_ind (L.length - 2) (by omega)) fun w hw hwy' ↦ by
          obtain ⟨hwx, hwQ⟩ := mem_erase.mp hw
          have hy'I : y' ∈ I' := hI'_eq ▸ mem_insert_self _ _
          rcases mem_union.mp hwQ with hwK | hwNotK
          · exact hI'_ind (hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hwx, (mem_filter.mp hwK).1⟩))
              hy'I hwy'.ne hwy'
          · obtain ⟨hwI, hwnK⟩ := mem_filter.mp hwNotK
            by_cases hwV : w ∈ V_out
            · exact hwnK ((hK_closed hwV hy'_out hwy').mpr hy'K)
            · exact hI'_ind (hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr
                ⟨hwx, (hL_out (L.length - 2) (by omega) w hwV).mpr hwI⟩)) hy'I hwy'.ne hwy'
      have hadj_final := TokenJumpAdj.of_insert_erase (hprojK_ind (L.length - 2) (by omega)) hQ'_ind
        (mem_union_right _ (mem_filter.mpr
          ⟨(hL_out (L.length - 2) (by omega) x_last hx_notV).mp hx_last_mem, hx_notK⟩))
        (fun hmem ↦ (mem_union.mp hmem).elim (fun h ↦ hy'_notmem (mem_filter.mp h).1)
          (fun h ↦ (mem_filter.mp h).2 hy'K))
      have hunl_Q' : IsUnlocked Q' Y_D := by
        rw [isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp (hP Y_D hPYD)).2.1, isLocked_iff]
        intro hsub; exact (mem_insert.mp (hsub hx_last_YD)).elim
          (fun h ↦ hx_notK (h ▸ hy'K)) (fun h ↦ (mem_erase.mp h).1 rfl)
      exact hn_min (M ++ [Q']).length (by simp [← hLlen]; omega)
        ⟨M ++ [Q'], rfl, isTokenJumpSeq_append_singleton hMseq hMlast hadj_final,
          by rw [List.head?_append_of_ne_nil _ (fun h ↦ by simp [h] at hMhead), hMhead],
          Q', by simp, Y_D, hPYD, hunl_Q'⟩
    have hout_Z := mem_getElem_iff_of_moves_in (S := (Z : Set V)) hLhead hmoves_Z
    refine ⟨hlen2, x_last, y', Z, hx_last_YD, hx_last_mem, hy'_notmem, hI'_eq,
      mem_filter.mpr ⟨mem_univ _, hy'K⟩,
      (show (Z : Set V) = K by ext w; simp [Z]) ▸ connected_component_induce hy'_out,
      fun Y hPY ↦ ⟨disjoint_left.mpr fun _ hwZ hwC ↦ (hK_sub (mem_filter.mp hwZ).2 Y hPY).1 hwC,
        disjoint_left.mpr fun _ hwZ hwY ↦ (hK_sub (mem_filter.mp hwZ).2 Y hPY).2 hwY⟩,
      fun w hw ↦ (mem_insert.mp (hI'_eq ▸ (mem_sdiff.mp hw).1)).elim
        (fun h : w = y' ↦ h ▸ mem_filter.mpr ⟨mem_univ _, hy'K⟩)
        (fun h ↦ by_contra fun hwZ ↦ (mem_sdiff.mp hw).2
          ((hout_Z (L.length - 2) (by omega) w hwZ).mp (mem_of_mem_erase h))),
      hout_Z, hmoves_Z⟩

/-- Combines a nontrivial minimal unlocking sequence for `Y_D` with two moves into an independent
pair `{w₁, w₂} ⊆ projClass G X Y_D` (anticomplete to `Z`) and reverse-cancellation, reaching
`(I_s \ Y_D) ∪ {w₁, w₂}` from `I_s`. -/
theorem tokenJumpReachable_replace_keyPair_of_unlock {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y_D : Finset V} {L : List (Finset V)} {I' : Finset V}
    (hlen : 2 ≤ L.length) {x_last y' : V} {Z : Finset V} {w₁ w₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYD : Y_D ∈ twoClassKeys G X)
    (hseq : IsTokenJumpSeq G L) (hhead : L.head? = some I_s) (hlast : L.getLast? = some I')
    (hYD_prev : Y_D ⊆ L[L.length - 2]'(by omega))
    (hx_Y : x_last ∈ Y_D) (hy'_prev : y' ∉ L[L.length - 2]'(by omega))
    (hI'_eq : I' = insert y' ((L[L.length - 2]'(by omega)).erase x_last))
    (hy'Z : y' ∈ Z) (hZ_disjC : Disjoint Z (projClass G X Y_D)) (hZ_disjY : Disjoint Z Y_D)
    (hout : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ Z → (w ∈ L[i] ↔ w ∈ I_s))
    (hmoves : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ Z ∧ v ∈ Z)
    (hw₁ : w₁ ∈ projClass G X Y_D) (hw₂ : w₂ ∈ projClass G X Y_D)
    (hwne : w₁ ≠ w₂) (hwnadj : ¬ G.Adj w₁ w₂)
    (hw₁Z : ∀ z ∈ Z, ¬ G.Adj w₁ z) (hw₂Z : ∀ z ∈ Z, ¬ G.Adj w₂ z) :
    TokenJumpReachable G I_s ((I_s \ Y_D) ∪ {w₁, w₂}) := by
  set J_prev : Finset V := L[L.length - 2]'(by omega)
  have hreach_I' := tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr ⟨L, hseq, hhead, hlast⟩
  obtain ⟨x_other, hx_other_Y, hx_other_ne, hYD_eq'⟩ :=
    pair_eq_of_mem_card_two (mem_twoClassKeys_iff.mp hYD).2.1 hx_Y
  have hYD_eq : Y_D = {x_other, x_last} := hYD_eq'.trans (pair_comm x_last x_other)
  have hprev_sub : ∀ u ∈ J_prev, u ∈ Z ∨ u ∈ I_s := fun u hu ↦
    if huZ : u ∈ Z then Or.inl huZ else Or.inr ((hout (L.length - 2) (by omega) u huZ).mp hu)
  have hw_not_I' : ∀ w ∈ projClass G X Y_D, w ∉ I' := fun w hw hwI' ↦
    (mem_insert.mp (hI'_eq ▸ hwI')).elim (fun h ↦ disjoint_left.mp hZ_disjC (h ▸ hy'Z) hw) fun h ↦
      (hprev_sub w (mem_of_mem_erase h)).elim (fun hZ ↦ disjoint_left.mp hZ_disjC hZ hw)
        (fun hI ↦ not_mem_I_s_of_mem_projClass hIsX hw hI)
  have hw_no_out : ∀ {w : V}, w ∈ projClass G X Y_D → (∀ z ∈ Z, ¬ G.Adj w z) →
      ∀ u ∈ I', u ≠ x_other → ¬ G.Adj u w := fun hw hwZ u hu hux hadj ↦
    (mem_insert.mp (hI'_eq ▸ hu)).elim (fun h : u = y' ↦ hwZ u (h ▸ hy'Z) hadj.symm)
      fun hu' ↦ let ⟨hul, huP⟩ := mem_erase.mp hu'
      (hprev_sub u huP).elim (fun huZ ↦ hwZ u huZ hadj.symm)
        fun huIs ↦ not_adj_of_mem_projClass_pair hIsX hYD_eq hw huIs hux hul hadj
  have hstep1 := tokenJump_move (hreach_I'.isIndepSet_right hIs)
    (hI'_eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨hx_other_ne, hYD_prev hx_other_Y⟩))
    (hw_not_I' w₁ hw₁) (hw_no_out hw₁ hw₁Z)
  have hstep2 := tokenJump_move hstep1.isIndepSet_right
    (mem_insert_of_mem (mem_erase.mpr
      ⟨fun h ↦ disjoint_left.mp hZ_disjY (h ▸ hy'Z) hx_other_Y, hI'_eq ▸ by simp⟩))
    (fun h ↦ (mem_insert.mp h).elim hwne.symm fun h' ↦ hw_not_I' w₂ hw₂ (mem_of_mem_erase h'))
    fun u hu _ hadj ↦ (mem_insert.mp hu).elim (fun h ↦ hwnadj (h ▸ hadj)) fun hu' ↦
      let ⟨hux, huI'⟩ := mem_erase.mp hu'; hw_no_out hw₂ hw₂Z u huI' hux hadj
  have hJ₂_eq : insert w₂ ((insert w₁ (I'.erase x_other)).erase y') =
      (J_prev \ Y_D) ∪ {w₁, w₂} := by
    have h1 : w₁ ≠ y' := fun h ↦ disjoint_left.mp hZ_disjC (h ▸ hy'Z) hw₁
    have h2 : y' ≠ x_other := fun h ↦ disjoint_left.mp hZ_disjY (h ▸ hy'Z) hx_other_Y
    rw [erase_insert_of_ne h1, hI'_eq, erase_insert_of_ne h2, erase_insert
      (fun h ↦ hy'_prev (mem_of_mem_erase (mem_of_mem_erase h))), hYD_eq,
      ← erase_erase_eq_sdiff_pair, erase_right_comm, insert_comm w₂ w₁, union_insert,
      union_singleton]
  have hrev := reverse_unlock_prefix_with_static hlen hseq hhead hIs hmoves hZ_disjY.symm
    (isIndepSet_pair hwnadj)
    (isAnticomplete_iff.mpr ⟨hZ_disjC.symm.mono_left (pair_subset hw₁ hw₂),
      fun _ hw z hz ↦ (mem_insert.mp hw).elim (fun h ↦ h ▸ hw₁Z z hz)
        (fun h ↦ mem_singleton.mp h ▸ hw₂Z z hz)⟩)
    (isAnticomplete_iff.mpr
      ⟨(disjoint_I_s_pair_projClass hIsX hw₁ hw₂).symm.mono_right sdiff_subset,
      fun _ hw _ hu hadj ↦ let ⟨huIs, huYD⟩ := mem_sdiff.mp hu
        (mem_insert.mp hw).elim
          (fun h ↦ huYD ((adj_iff_mem_of_mem_projClass hw₁ (hIsX huIs)).mp (h ▸ hadj)))
          (fun h ↦ huYD ((adj_iff_mem_of_mem_projClass hw₂ (hIsX huIs)).mp
            (mem_singleton.mp h ▸ hadj)))⟩)
  exact ((hreach_I'.trans (.single hstep1)).trans (.single hstep2)).trans (hJ₂_eq ▸ hrev)

end MinimalUnlockSequence

/-! ### 2. Lifting and Reconfiguration Within Two $2$-Classes -/

section PairTwoClassReconfiguration

variable {V : Type*}

/-- Lifting restricted token-jumping reachability by taking the union with a disjoint static
independent set `F` anticomplete to the allowed region `S`. -/
theorem tokenJumpReachableWithin_union_of_anticomplete [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {A B F : Finset V} (hreach : TokenJumpReachableWithin G S A B)
    (hF : G.IsIndepSet (F : Set V)) (hdisj : Disjoint (F : Set V) S)
    (hno : ∀ f ∈ F, ∀ s ∈ S, ¬ G.Adj f s) :
    TokenJumpReachableWithin G (S ∪ (F : Set V)) (A ∪ F) (B ∪ F) := by
  rw [tokenJumpReachableWithin_iff] at hreach
  induction hreach with
  | refl => exact .refl
  | @tail X Y _ hstep ih =>
    rcases hstep with ⟨hadj, hXS, hYS⟩
    obtain ⟨u, huX, v, hvX, hYeq⟩ := tokenJumpAdj_exists_move hadj
    have huF : u ∉ F := fun huF ↦ Set.disjoint_left.mp hdisj huF (hXS huX)
    have hvF : v ∉ F := fun hvF ↦ Set.disjoint_left.mp hdisj hvF (hYS (hYeq ▸ mem_insert_self _ _))
    have hEq : Y ∪ F = insert v ((X ∪ F).erase u) := by
      rw [hYeq, erase_union_distrib, erase_eq_of_notMem huF, insert_union]
    have hadj' : TokenJumpAdj G (X ∪ F) (Y ∪ F) := hEq ▸ TokenJumpAdj.of_insert_erase
      (isIndepSet_union_of_anticomplete hadj.isIndepSet_left hF
        fun a ha f hf hadj' ↦ hno f hf a (hXS ha) hadj'.symm)
      (hEq ▸ isIndepSet_union_of_anticomplete hadj.isIndepSet_right hF
        fun a ha f hf hadj' ↦ hno f hf a (hYS ha) hadj'.symm)
      (mem_union_left _ huX) (fun h ↦ (mem_union.mp h).elim hvX hvF)
    exact ih.trans (.single hadj' (coe_union X F ▸ Set.union_subset_union_left _ hXS)
      (coe_union Y F ▸ Set.union_subset_union_left _ hYS))

variable [Fintype V] [DecidableEq V]

/-- Any two equicardinal independent sets `I₁, I₂` contained in a subset `S` of a planar $2$-class
`C` with `|I₁| + |I₂| < |C|` are token-jump reachable within `S`. -/
theorem tokenJumpReachableWithin_subset_twoClass_of_card_add_lt {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {X Y S I₁ I₂ : Finset V}
    (hY : Y.card = 2) (hS : S ⊆ projClass G X Y)
    (hI₁sub : I₁ ⊆ S) (hI₂sub : I₂ ⊆ S)
    (hI₁ : G.IsIndepSet (I₁ : Set V)) (hI₂ : G.IsIndepSet (I₂ : Set V))
    (hcard : I₁.card = I₂.card) (hlt : I₁.card + I₂.card < (projClass G X Y).card) :
    TokenJumpReachableWithin G (S : Set V) I₁ I₂ := by
  have hUsub : I₁ ∪ I₂ ⊆ S := union_subset hI₁sub hI₂sub
  have hUssub : I₁ ∪ I₂ ⊂ projClass G X Y := Finset.ssubset_iff_subset_ne.mpr ⟨hUsub.trans hS,
    fun heq ↦ by have := card_union_le I₁ I₂; rw [heq] at this; omega⟩
  have hacyc : (G.induce ((I₁ : Set V) ∪ (I₂ : Set V))).IsAcyclic :=
    coe_union I₁ I₂ ▸ isAcyclic_induce_of_ssubset_twoClass hG hY hUssub
  exact (tokenJumpReachableWithin_of_isAcyclic_induce hI₁ hI₂ hcard hacyc).mono_set
    (coe_union I₁ I₂ ▸ coe_subset.mpr hUsub)

/-- Three-step reconfiguration bridge across two distinct planar $2$-classes `C_A, C_B` of size at
least `5`: any two pairs of anticomplete independent sets `I_A, I_A' ⊆ C_A` and `I_B, I_B' ⊆ C_B`
with `|I_A| = |I_A'| ≤ 2` and `|I_B| = |I_B'| ≤ 2` satisfy
`TokenJumpReachableWithin G (C_A ∪ C_B) (I_A ∪ I_B) (I_A' ∪ I_B')`. -/
theorem tokenJumpReachableWithin_pair_twoClass_of_anticomplete {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) {X Y_A Y_B I_A I_A' I_B I_B' : Finset V}
    (hYA : Y_A ∈ twoClassKeys G X) (hYB : Y_B ∈ twoClassKeys G X) (hne : Y_A ≠ Y_B)
    (hA5 : 5 ≤ (projClass G X Y_A).card) (hB5 : 5 ≤ (projClass G X Y_B).card)
    (hIA_sub : I_A ⊆ projClass G X Y_A) (hIA'_sub : I_A' ⊆ projClass G X Y_A)
    (hIB_sub : I_B ⊆ projClass G X Y_B) (hIB'_sub : I_B' ⊆ projClass G X Y_B)
    (hIA_ind : G.IsIndepSet (I_A : Set V)) (hIA'_ind : G.IsIndepSet (I_A' : Set V))
    (hIB_ind : G.IsIndepSet (I_B : Set V)) (hIB'_ind : G.IsIndepSet (I_B' : Set V))
    (hcardA : I_A.card = I_A'.card) (hcardB : I_B.card = I_B'.card)
    (hA_le2 : I_A.card ≤ 2) (hB_le2 : I_B.card ≤ 2)
    (hanti : IsAnticomplete G I_A I_B) (hanti' : IsAnticomplete G I_A' I_B') :
    TokenJumpReachableWithin G ((projClass G X Y_A ∪ projClass G X Y_B : Finset V) : Set V)
      (I_A ∪ I_B) (I_A' ∪ I_B') := by
  classical
  have hYA2 := (mem_twoClassKeys_iff.mp hYA).2.1; have hYB2 := (mem_twoClassKeys_iff.mp hYB).2.1
  have hdisjAB := disjoint_projClass (G := G) (X := X) hne
  have hNB_le := rem_CC'_a_card (X := X) hG hYB2 hYA2 hne.symm
  let A_safe :=
    projClass G X Y_A \ (projClass G X Y_A).filter (fun v ↦ ∃ u ∈ projClass G X Y_B, G.Adj u v)
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12, hunadj⟩ := exists_indep_pair_twoClass (S := A_safe) hG hYA2
    sdiff_subset hA5 (le_card_sdiff_filter _ (by omega))
  obtain ⟨M_A, hMA_sub_pair, hMA_card⟩ := exists_subset_card_eq
    (show I_A.card ≤ ({u₁, u₂} : Finset V).card by rw [card_pair hu12]; exact hA_le2)
  have hMA_sub_safe : M_A ⊆ A_safe := hMA_sub_pair.trans (pair_subset hu₁ hu₂)
  have hMA_sub_A : M_A ⊆ projClass G X Y_A := hMA_sub_safe.trans sdiff_subset
  have hMA_ind := (isIndepSet_pair hunadj).mono (coe_subset.mpr hMA_sub_pair)
  have hMA_no_B : ∀ m ∈ M_A, ∀ b ∈ projClass G X Y_B, ¬ G.Adj m b := fun _ hm b hb hmb ↦
    (mem_sdiff.mp (hMA_sub_safe hm)).2 (mem_filter.mpr ⟨hMA_sub_A hm, b, hb, hmb.symm⟩)
  have hmoveA : ∀ {P Q F : Finset V}, P ⊆ projClass G X Y_A → Q ⊆ projClass G X Y_A →
      F ⊆ projClass G X Y_B → G.IsIndepSet (P : Set V) → G.IsIndepSet (Q : Set V) →
      G.IsIndepSet (F : Set V) → P.card = Q.card → P.card + Q.card < (projClass G X Y_A).card →
      (∀ p ∈ P, ∀ f ∈ F, ¬ G.Adj p f) → (∀ q ∈ Q, ∀ f ∈ F, ¬ G.Adj q f) →
      TokenJumpReachableWithin G ((projClass G X Y_A ∪ projClass G X Y_B : Finset V) : Set V)
        (P ∪ F) (Q ∪ F) :=
    fun {P Q F} hPA hQA hFB hPi hQi hFi hcard hlt hPF hQF ↦ by
      let S_F := (projClass G X Y_A).filter (fun a ↦ ∀ f ∈ F, ¬ G.Adj a f)
      exact (tokenJumpReachableWithin_union_of_anticomplete
        (tokenJumpReachableWithin_subset_twoClass_of_card_add_lt (S := S_F) hG hYA2
          (filter_subset _ _) (fun _ ha ↦ mem_filter.mpr ⟨hPA ha, hPF _ ha⟩)
          (fun _ ha ↦ mem_filter.mpr ⟨hQA ha, hQF _ ha⟩) hPi hQi hcard hlt)
        hFi (disjoint_coe.mpr (hdisjAB.symm.mono hFB (filter_subset _ _)))
        (fun f hf _ ha hadj ↦ (mem_filter.mp ha).2 f hf hadj.symm)).mono_set
        (coe_union (projClass G X Y_A) (projClass G X Y_B) ▸
          Set.union_subset_union (coe_subset.mpr (filter_subset _ _)) (coe_subset.mpr hFB))
  have hstep1 := hmoveA hIA_sub hMA_sub_A hIB_sub hIA_ind hMA_ind hIB_ind hMA_card.symm (by omega)
    (fun a ha b hb ↦ (isAnticomplete_iff.mp hanti).2 a ha b hb)
    (fun m hm b hb ↦ hMA_no_B m hm b (hIB_sub hb))
  have hstep2 : TokenJumpReachableWithin G
      ((projClass G X Y_A ∪ projClass G X Y_B : Finset V) : Set V) (M_A ∪ I_B) (M_A ∪ I_B') := by
    simpa [union_comm] using (tokenJumpReachableWithin_union_of_anticomplete
      (tokenJumpReachableWithin_subset_twoClass_of_card_add_lt hG hYB2 Subset.rfl
        hIB_sub hIB'_sub hIB_ind hIB'_ind hcardB (by omega))
      hMA_ind (disjoint_coe.mpr (hdisjAB.mono_left hMA_sub_A)) hMA_no_B).mono_set
      (by rw [Set.union_comm (projClass G X Y_B : Set V)]
          exact Set.union_subset_union (coe_subset.mpr hMA_sub_A) Subset.rfl)
  have hstep3 := hmoveA hMA_sub_A hIA'_sub hIB'_sub hMA_ind hIA'_ind hIB'_ind
    (hMA_card.trans hcardA) (by omega) (fun m hm b hb ↦ hMA_no_B m hm b (hIB'_sub hb))
    (fun a ha b hb ↦ (isAnticomplete_iff.mp hanti').2 a ha b hb)
  exact (hstep1.trans hstep2).trans hstep3

end PairTwoClassReconfiguration

/-! ### 3. Base Reconfiguration for Unlocking a $2$-Class of Size at Least `7` -/

section UnlockSevenBase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma reach_clear_seven_class {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y) :
    ∃ Y_D ∈ twoClassKeys G X, 7 ≤ (projClass G X Y_D).card ∧
      ∃ W : Finset V, W ⊆ projClass G X Y_D ∧ G.IsIndepSet (W : Set V) ∧
        W.card = (I_s ∩ Y_D).card ∧ TokenJumpReachable G I_s ((I_s \ Y_D) ∪ W) := by
  classical
  let P : Finset V → Prop := fun Y ↦ Y ∈ twoClassKeys G X ∧ 7 ≤ (projClass G X Y).card
  obtain ⟨Y_D, L, I', ⟨hYD, hD7⟩, hseq, hhead, hlast, hYD_unl, hlocked, hcase⟩ :=
    exists_minimal_unlock_sequence (P := P) (fun _ h ↦ h.1) hIs
      (let ⟨Y, hY, h7, hc⟩ := hcan; ⟨Y, ⟨hY, h7⟩, hc⟩)
  have hYD2 := (mem_twoClassKeys_iff.mp hYD).2.1
  rcases hcase with ⟨_, hIeq⟩ | ⟨hlen, x_last, y', Z, hxY, _, hy'prev, hI'eq, hy'Z, hZconn,
      hZdisj, _, hout, hmoves⟩
  · rw [hIeq] at hYD_unl; have hle1 : (I_s ∩ Y_D).card ≤ 1 := isUnlocked_iff.mp hYD_unl
    rcases Nat.eq_zero_or_pos (I_s ∩ Y_D).card with h0 | hpos
    · have hsdiff : I_s \ Y_D = I_s := by
        rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_iff_inter_eq_empty]
        exact card_eq_zero.mp h0
      exact ⟨Y_D, hYD, hD7, ∅, empty_subset _, by simp, by simp [h0], by simp [hsdiff]⟩
    · obtain ⟨x, hx_eq⟩ := card_eq_one.mp (show (I_s ∩ Y_D).card = 1 by omega)
      have hxIs : x ∈ I_s := (mem_inter.mp (hx_eq ▸ mem_singleton_self x)).1
      obtain ⟨w, hwD⟩ := card_pos.mp (show 0 < (projClass G X Y_D).card by omega)
      have hstep := tokenJump_move hIs hxIs (not_mem_I_s_of_mem_projClass hIsX hwD)
        fun u hu hux hadj ↦ hux (mem_singleton.mp (hx_eq ▸ mem_inter.mpr
          ⟨hu, (adj_iff_mem_of_mem_projClass hwD (hIsX hu)).mp hadj.symm⟩))
      have heq : insert w (I_s.erase x) = (I_s \ Y_D) ∪ {w} := by
        rw [← sdiff_inter_self_left I_s Y_D, hx_eq, sdiff_singleton_eq_erase, union_singleton]
      exact ⟨Y_D, hYD, hD7, {w}, singleton_subset_iff.mpr hwD, by simp, by simp [hx_eq],
        heq ▸ .single hstep⟩
  · have hZ_D := hZdisj Y_D ⟨hYD, hD7⟩
    have hYD_sub_Is : Y_D ⊆ I_s :=
      head_getElem_zero hhead (by omega) ▸ hlocked 0 (by omega) _ ⟨hYD, hD7⟩
    have hNZ_le := card_nbrs_in_twoClass_of_connected_le_two hG hYD2 hZ_D.1 hZ_D.2 hZconn
    let D' := projClass G X Y_D \ (projClass G X Y_D).filter (fun v ↦ ∃ z ∈ Z, G.Adj z v)
    obtain ⟨w₁, w₂, hw₁, hw₂, hwne, hwnadj⟩ := exists_indep_pair_twoClass (S := D') hG hYD2
      sdiff_subset (by omega) (le_card_sdiff_filter _ (by omega))
    have hw₁D := (mem_sdiff.mp hw₁).1; have hw₂D := (mem_sdiff.mp hw₂).1
    have hreach := tokenJumpReachable_replace_keyPair_of_unlock hlen hIsX hIs hYD hseq hhead hlast
      (hlocked (L.length - 2) (by omega) Y_D ⟨hYD, hD7⟩) hxY hy'prev hI'eq hy'Z hZ_D.1 hZ_D.2
      hout hmoves hw₁D hw₂D hwne hwnadj
      (fun z hz h ↦ (mem_sdiff.mp hw₁).2 (mem_filter.mpr ⟨hw₁D, z, hz, h.symm⟩))
      (fun z hz h ↦ (mem_sdiff.mp hw₂).2 (mem_filter.mpr ⟨hw₂D, z, hz, h.symm⟩))
    refine ⟨Y_D, hYD, hD7, {w₁, w₂}, pair_subset hw₁D hw₂D, isIndepSet_pair hwnadj, ?_, hreach⟩
    rw [card_pair hwne, inter_eq_right.mpr hYD_sub_Is, hYD2]

private lemma lift_reconfig_in_twoClass {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s R Y_D W₁ W₂ : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYD : Y_D ∈ twoClassKeys G X) (hYDR : Y_D ⊆ R)
    (hW₁sub : W₁ ⊆ projClass G X Y_D) (hW₂sub : W₂ ⊆ projClass G X Y_D)
    (hW₁ind : G.IsIndepSet (W₁ : Set V)) (hW₂ind : G.IsIndepSet (W₂ : Set V))
    (hcard : W₁.card = W₂.card) (hlt : W₁.card + W₂.card < (projClass G X Y_D).card) :
    TokenJumpReachable G ((I_s \ R) ∪ W₁) ((I_s \ R) ∪ W₂) := by
  simpa [union_comm] using (tokenJumpReachableWithin_union_of_anticomplete
    (tokenJumpReachableWithin_twoClass_of_card_add_lt hG (mem_twoClassKeys_iff.mp hYD).2.1
      hW₁sub hW₂sub hW₁ind hW₂ind hcard hlt)
    (hIs.mono (coe_subset.mpr sdiff_subset))
    (Set.disjoint_left.mpr fun _ huF huD ↦
      not_mem_I_s_of_mem_projClass hIsX huD (mem_sdiff.mp huF).1)
    (fun _ hf _ hs hadj ↦ (mem_sdiff.mp hf).2 (hYDR
      ((adj_iff_mem_of_mem_projClass hs (hIsX (mem_sdiff.mp hf).1)).mp
        hadj.symm)))).tokenJumpReachable

private lemma park_key_and_reconfig_seven {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y_D W W_tgt : Finset V} {j : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYD : Y_D ∈ twoClassKeys G X) (hD7 : 7 ≤ (projClass G X Y_D).card) (hjIs : j ∈ I_s)
    (hWsub : W ⊆ projClass G X Y_D) (hWind : G.IsIndepSet (W : Set V))
    (hWcard : W.card = (I_s ∩ Y_D).card)
    (hWt_sub : W_tgt ⊆ projClass G X Y_D) (hWt_ind : G.IsIndepSet (W_tgt : Set V))
    (hWt_card : W_tgt.card = (I_s ∩ insert j Y_D).card) :
    TokenJumpReachable G ((I_s \ Y_D) ∪ W) ((I_s \ insert j Y_D) ∪ W_tgt) := by
  have hIYD_le2 : (I_s ∩ Y_D).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (mem_twoClassKeys_iff.mp hYD).2.1.le
  by_cases hjYD : j ∈ Y_D
  · rw [insert_eq_of_mem hjYD] at hWt_card ⊢
    exact lift_reconfig_in_twoClass hG hIsX hIs hYD Subset.rfl hWsub hWt_sub hWind hWt_ind
      (hWcard.trans hWt_card.symm) (by omega)
  · have hWt_card' : W_tgt.card = W.card + 1 := by
      rw [hWt_card, inter_insert_of_mem hjIs,
        card_insert_of_notMem (fun h ↦ hjYD (mem_inter.mp h).2), hWcard]
    obtain ⟨w_new, hw_new⟩ := card_pos.mp (show 0 < W_tgt.card by omega)
    let W_mid := W_tgt.erase w_new
    have hWmid_card : W_mid.card = W.card := by rw [card_erase_of_mem hw_new]; omega
    have hWmid_sub : W_mid ⊆ projClass G X Y_D := (erase_subset _ _).trans hWt_sub
    have hWmid_ind : G.IsIndepSet (W_mid : Set V) :=
      hWt_ind.mono (coe_subset.mpr (erase_subset w_new W_tgt))
    have hstep1 := lift_reconfig_in_twoClass hG hIsX hIs hYD Subset.rfl hWsub hWmid_sub hWind
      hWmid_ind hWmid_card.symm (by omega)
    have hstep2 := tokenJump_from_base
      (isIndepSet_union_of_anticomplete (hIs.mono (coe_subset.mpr sdiff_subset))
        hWmid_ind fun _ hu _ hw hadj ↦ (mem_sdiff.mp hu).2
          ((adj_iff_mem_of_mem_projClass (hWmid_sub hw) (hIsX (mem_sdiff.mp hu).1)).mp hadj.symm))
      (disjoint_I_s_of_subset_projClass hIsX hWmid_sub) hjIs hjYD
      (not_mem_I_s_of_mem_projClass hIsX (hWt_sub hw_new)) (notMem_erase w_new W_tgt)
      (fun _ huIs huYD _ hadj ↦
        huYD ((adj_iff_mem_of_mem_projClass (hWt_sub hw_new) (hIsX huIs)).mp hadj.symm))
      (fun _ hw hadj ↦ hWt_ind (mem_of_mem_erase hw) hw_new (mem_erase.mp hw).1 hadj)
    rw [insert_erase hw_new] at hstep2; exact hstep1.trans (.single hstep2)

private lemma phase2_and_place_i1_i2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y_C Y_D W : Finset V} {ja jb i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC : Y_C ∈ twoClassKeys G X) (hYD : Y_D ∈ twoClassKeys G X) (hDC : Y_D ≠ Y_C)
    (hD7 : 7 ≤ (projClass G X Y_D).card) (hYC_ab : Y_C = {ja, jb})
    (hjaIs : ja ∈ I_s) (hjbIs : jb ∈ I_s) (hjab : ja ≠ jb) (hjbYD : jb ∉ Y_D)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₁₂ : i₁ ≠ i₂) (hi_nadj : ¬ G.Adj i₁ i₂)
    (hWsub : W ⊆ projClass G X Y_D) (hWind : G.IsIndepSet (W : Set V))
    (hWcard : W.card = (I_s ∩ Y_D).card) :
    let D_C := projClass G X Y_D \ (projClass G X Y_D).filter
      (fun v ↦ ∃ u ∈ projClass G X Y_C, G.Adj u v)
    ∃ W_rem : Finset V, W_rem ⊆ D_C ∧ G.IsIndepSet (W_rem : Set V) ∧
      W_rem.card = ((I_s ∩ Y_D).erase ja).card ∧
      TokenJumpReachable G ((I_s \ Y_D) ∪ W)
        ((I_s \ insert jb (insert ja Y_D)) ∪ (W_rem ∪ {i₁, i₂})) := by
  classical
  intro D_C
  have hYC2 := (mem_twoClassKeys_iff.mp hYC).2.1; have hYD2 := (mem_twoClassKeys_iff.mp hYD).2.1
  have hdisjCD := disjoint_projClass (G := G) (X := X) hDC
  have hNC_le := rem_CC'_a_card (X := X) hG hYC2 hYD2 (Ne.symm hDC)
  obtain ⟨T, hT_DC, hT_ind, hT_card⟩ := exists_indep_subset_twoClass (k := 3) (S := D_C) hG hYD2
    sdiff_subset hD7 (le_card_sdiff_filter _ (by omega))
  set R₀ := insert ja Y_D
  have hR₀_le3 : (I_s ∩ R₀).card ≤ 3 :=
    (card_le_card inter_subset_right).trans ((card_insert_le ja Y_D).trans (by omega))
  obtain ⟨W', hW'_T, hW'_card⟩ := exists_subset_card_eq (show (I_s ∩ R₀).card ≤ T.card by omega)
  have hW'_DC := hW'_T.trans hT_DC; have hW'_D := hW'_DC.trans sdiff_subset
  have hW'_ind : G.IsIndepSet (W' : Set V) := hT_ind.mono (coe_subset.mpr hW'_T)
  have hreach_park := park_key_and_reconfig_seven hG hIsX hIs hYD hD7 hjaIs hWsub hWind hWcard
    hW'_D hW'_ind hW'_card
  have hDC_anti : ∀ v ∈ D_C, ∀ c ∈ projClass G X Y_C, ¬ G.Adj v c := fun _ hv c hc hvc ↦
    (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, c, hc, hvc.symm⟩)
  have hdisj_Is_W' := disjoint_I_s_of_subset_projClass hIsX hW'_D
  have hstepA := tokenJump_from_base
    (isIndepSet_union_of_anticomplete (hIs.mono (coe_subset.mpr sdiff_subset))
      hW'_ind fun _ hu _ hw hadj ↦ (mem_sdiff.mp hu).2 (mem_insert_of_mem
        ((adj_iff_mem_of_mem_projClass (hW'_D hw) (hIsX (mem_sdiff.mp hu).1)).mp hadj.symm)))
    hdisj_Is_W' hjbIs (fun h ↦ (mem_insert.mp h).elim hjab.symm hjbYD)
    (not_mem_I_s_of_mem_projClass hIsX hi₁) (fun h ↦ disjoint_left.mp hdisjCD (hW'_D h) hi₁)
    (fun _ huIs huR hub ↦ not_adj_of_mem_projClass_pair hIsX hYC_ab hi₁ huIs
      (fun h ↦ huR (h ▸ mem_insert_self _ _)) hub) (fun w hw ↦ hDC_anti w (hW'_DC hw) i₁ hi₁)
  obtain ⟨wa, hwa⟩ := card_pos.mp (show 0 < W'.card by
    rw [hW'_card]; exact card_pos.mpr ⟨ja, mem_inter.mpr ⟨hjaIs, by simp [R₀]⟩⟩)
  have hstepB := tokenJump_in_add hstepA.isIndepSet_right
    (disjoint_insert_right.mpr ⟨not_mem_I_s_of_mem_projClass hIsX hi₁, hdisj_Is_W'⟩)
    (mem_insert_of_mem hwa) (not_mem_I_s_of_mem_projClass hIsX hi₂)
    (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm (fun h' ↦ disjoint_left.mp hdisjCD (hW'_D h') hi₂))
    (fun _ huIs huR ↦ not_adj_of_mem_projClass_pair hIsX hYC_ab hi₂ huIs
      (fun h ↦ huR (mem_insert_of_mem (h ▸ mem_insert_self _ _)))
      (fun h ↦ huR (h ▸ mem_insert_self _ _)))
    (fun w hw _ hadj ↦ (mem_insert.mp hw).elim (fun h ↦ hi_nadj (h ▸ hadj))
      (fun h ↦ hDC_anti w (hW'_DC h) i₂ hi₂ hadj))
  rw [show insert i₂ ((insert i₁ W').erase wa) = W'.erase wa ∪ {i₁, i₂} by
    have hne : i₁ ≠ wa := fun h ↦ Finset.disjoint_left.mp hdisjCD (hW'_D hwa) (h ▸ hi₁)
    rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]] at hstepB
  refine ⟨W'.erase wa, (erase_subset _ _).trans hW'_DC,
    hW'_ind.mono (coe_subset.mpr (erase_subset wa W')), ?_,
    (hreach_park.trans (.single hstepA)).trans (.single hstepB)⟩
  have h1 : (I_s ∩ R₀).card = ((I_s ∩ Y_D).erase ja).card + 1 := by
    rw [show I_s ∩ R₀ = insert ja ((I_s ∩ Y_D).erase ja) by
      rw [inter_insert_of_mem hjaIs]
      by_cases h : ja ∈ I_s ∩ Y_D <;> simp [erase_eq_of_notMem, h],
      card_insert_of_notMem (notMem_erase ja _)]
  have := card_erase_add_one hwa; omega

private lemma return_small_after_phase2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y_C Y_D W_rem : Finset V} {ja jb i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V)) (hDC : Y_D ≠ Y_C)
    (hYC_ab : Y_C = {ja, jb}) (hjbYD : jb ∉ Y_D)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hWrem_D : W_rem ⊆ projClass G X Y_D) (hWrem_card : W_rem.card = ((I_s ∩ Y_D).erase ja).card)
    (hM1 : ((I_s ∩ Y_D).erase ja).card ≤ 1)
    (hreachB : TokenJumpReachable G I_s ((I_s \ insert jb (insert ja Y_D)) ∪ (W_rem ∪ {i₁, i₂}))) :
    TokenJumpReachable G I_s ((I_s \ ({ja, jb} : Finset V)) ∪ {i₁, i₂}) :=
  hreachB.trans (tokenJumpReachable_congr (return_at_most_one_to_base hIs
    (hreachB.isIndepSet_right hIs)
    (disjoint_union_right.mpr ⟨disjoint_I_s_of_subset_projClass hIsX hWrem_D,
      disjoint_I_s_pair_projClass hIsX hi₁ hi₂⟩)
    ((disjoint_projClass hDC).mono hWrem_D (pair_subset hi₁ hi₂))
    (fun _ hu ↦ (mem_inter.mp (mem_of_mem_erase hu)).1)
    (fun _ hu ↦ mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hu)).2))
    hWrem_card.symm hM1 fun f hf _ hm ↦
      have hm1 := mem_inter.mp (mem_of_mem_erase hm)
      not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ hm1.1 (mem_erase.mp hm).1
        (fun h ↦ hjbYD (h ▸ hm1.2)) f hf)
    (sdiff_insert_insert_sdiff_erase_inter I_s Y_D ja jb hjbYD) rfl)

/-- Phase 3 activation for $3$-clean independent sets (`lem:locked_classes2`, L1269–1276):
assuming the witness class `Y_C` is locked (`Y_C ⊆ I_s`) and some $2$-class `Y_D` of size at least
`7` can be unlocked from `I_s`, we can reconfigure `I_s` to `(I_s.erase j₁).erase j₂ ∪ {i₁, i₂}`. -/
theorem unlock_seven_activate_threeClean {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I Y_C : Finset V} {j₁ j₂ i₁ i₂ i₃ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC : Y_C ∈ twoClassKeys G X) (hYClock : Y_C ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C) (hi₃I : i₃ ∈ I) (hi₃1 : i₃ ≠ i₁) (hi₃2 : i₃ ≠ i₂)
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y) :
    TokenJumpReachable G I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  classical
  obtain ⟨_, hIind, _, hj₁Is, hj₂Is, hjne, hi₁I, hi₂I, hi₁₂, _⟩ := isWeaklyGreedyWith_iff.mp hwg
  have hYC_eq : Y_C = {j₁, j₂} := keyPair_eq_of_isWeaklyGreedyWith hYC hYClock hwg hi₁
  obtain ⟨Y_D, hYD, hD7, W, hWsub, hWind, hWcard, hreach0⟩ :=
    reach_clear_seven_class hG hIsX hIs hcan
  have hYD2 := (mem_twoClassKeys_iff.mp hYD).2.1
  rw [erase_erase_eq_sdiff_pair]
  by_cases hDC : Y_D = Y_C
  · subst hDC; have := (inter_eq_right.mpr hYClock).symm ▸ hYD2; have := card_pair hi₁₂
    have hreach1 := lift_reconfig_in_twoClass hG hIsX hIs hYD Subset.rfl hWsub (pair_subset hi₁ hi₂)
      hWind (isIndepSet_pair (hIind hi₁I hi₂I hi₁₂)) (by omega) (by omega)
    rw [hYC_eq] at hreach0 hreach1; exact hreach0.trans hreach1
  · have hnot_both : ¬ (j₁ ∈ Y_D ∧ j₂ ∈ Y_D) := fun ⟨h1, h2⟩ ↦ hDC (by
      have := (mem_twoClassKeys_iff.mp hYC).2.1
      exact (eq_of_subset_of_card_le (hYC_eq ▸ pair_subset h1 h2) (by omega)).symm)
    suffices hsym : ∀ {ja jb : V}, ({ja, jb} : Finset V) = {j₁, j₂} → ja ∈ I_s → jb ∈ I_s →
        ja ≠ jb → jb ∉ Y_D →
        TokenJumpReachable G I_s ((I_s \ ({ja, jb} : Finset V)) ∪ {i₁, i₂}) by
      by_cases hj₂YD : j₂ ∈ Y_D
      · exact pair_comm j₂ j₁ ▸ hsym (pair_comm j₂ j₁) hj₂Is hj₁Is hjne.symm
          (fun h ↦ hnot_both ⟨h, hj₂YD⟩)
      · exact hsym rfl hj₁Is hj₂Is hjne hj₂YD
    intro ja jb hpair_eq hjaIs hjbIs hjab hjbYD
    have hYC_ab : Y_C = {ja, jb} := hYC_eq.trans hpair_eq.symm
    obtain ⟨W_rem, hWrem_DC, _, hWrem_card, hreachB_step⟩ :=
      phase2_and_place_i1_i2 hG hIsX hIs hYC hYD hDC hD7 hYC_ab hjaIs hjbIs hjab hjbYD
        hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hWsub hWind hWcard
    set R₁ := insert jb (insert ja Y_D); set M := (I_s ∩ Y_D).erase ja
    have hreachB := hreach0.trans hreachB_step
    have hWrem_D : W_rem ⊆ projClass G X Y_D := hWrem_DC.trans sdiff_subset
    have hM_le2 : M.card ≤ 2 := (card_le_card (erase_subset _ _)).trans
      ((card_le_card inter_subset_right).trans hYD2.le)
    by_cases hM1 : M.card ≤ 1
    · exact return_small_after_phase2 hIsX hIs hDC hYC_ab hjbYD hi₁ hi₂ hWrem_D
        hWrem_card hM1 hreachB
    · obtain ⟨m₁, m₂, hm12, hm_eq⟩ := card_eq_two.mp (show M.card = 2 by omega)
      obtain ⟨wb, wc, hwbc, hwb_eq⟩ := card_eq_two.mp (show W_rem.card = 2 by omega)
      have hm₁M : m₁ ∈ M := hm_eq ▸ mem_insert_self _ _
      have hm₂M : m₂ ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hM_sub_Is : M ⊆ I_s := fun _ hu ↦ (mem_inter.mp (mem_of_mem_erase hu)).1
      have hM_sub_R₁ : M ⊆ R₁ :=
        fun _ hu ↦ mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hu)).2)
      have hM_ne_ab : ∀ m ∈ M, m ≠ ja ∧ m ≠ jb := fun _ hm ↦
        ⟨(mem_erase.mp hm).1, fun h ↦ hjbYD (h ▸ (mem_inter.mp (mem_of_mem_erase hm)).2)⟩
      have hwbD := hWrem_D (hwb_eq ▸ mem_insert_self _ _)
      have hwcD := hWrem_D (hwb_eq ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [hwb_eq] at hreachB
      have hret := return_pair_via_projClass_buffer (buf := i₃) (m₁ := m₁) (m₂ := m₂)
        hIsX hIs (hreachB.isIndepSet_right hIs) hDC hYC_ab
        (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
        hwbD hwcD hi₃ hwbc hm12 (disjoint_I_s_pair_projClass hIsX hi₁ hi₂)
        ((disjoint_projClass hDC).mono (pair_subset hwbD hwcD) (pair_subset hi₁ hi₂))
        (by simp [hi₃1, hi₃2]) (hM_sub_Is hm₁M) (hM_sub_Is hm₂M) (hM_sub_R₁ hm₁M) (hM_sub_R₁ hm₂M)
        (hM_ne_ab m₁ hm₁M).1 (hM_ne_ab m₁ hm₁M).2
        (fun _ hx hadj ↦ (mem_union.mp hx).elim
          (fun hW ↦ (mem_sdiff.mp (hWrem_DC (hwb_eq ▸ hW))).2
            (mem_filter.mpr ⟨hWrem_D (hwb_eq ▸ hW), i₃, hi₃, hadj.symm⟩))
          (fun hF ↦ (mem_insert.mp hF).elim (fun h ↦ hIind hi₁I hi₃I hi₃1.symm (h ▸ hadj))
            (fun h ↦ hIind hi₂I hi₃I hi₃2.symm (mem_singleton.mp h ▸ hadj))))
        (not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ (hM_sub_Is hm₁M)
          (hM_ne_ab m₁ hm₁M).1 (hM_ne_ab m₁ hm₁M).2)
        (not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ (hM_sub_Is hm₂M)
          (hM_ne_ab m₂ hm₂M).1 (hM_ne_ab m₂ hm₂M).2)
      exact hreachB.trans (tokenJumpReachable_congr hret
        (hm_eq ▸ sdiff_insert_insert_sdiff_erase_inter I_s Y_D ja jb hjbYD) rfl)

private lemma unlock_seven_twoTwo_eq_C' {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y_C Y_C' W : Finset V} {x_sh jb j₃ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC' : Y_C' ∈ twoClassKeys G X) (hneCC' : Y_C ≠ Y_C') (hD7 : 7 ≤ (projClass G X Y_C').card)
    (hYC_ab : Y_C = {x_sh, jb}) (hYC'_eq : Y_C' = {x_sh, j₃}) (hYC'lock : Y_C' ⊆ I_s)
    (hjbIs : jb ∈ I_s) (hj₃Is : j₃ ∈ I_s) (hjab : x_sh ≠ jb) (hj₃_ne_x : j₃ ≠ x_sh)
    (hj₃_ne_jb : j₃ ≠ jb) (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C')
    (hi₁₂ : i₁ ≠ i₂) (hi₃₄ : i₃ ≠ i₄)
    (hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b)
    (hWsub : W ⊆ projClass G X Y_C') (hWind : G.IsIndepSet (W : Set V))
    (hWcard : W.card = (I_s ∩ Y_C').card)
    (hreach0 : TokenJumpReachable G I_s ((I_s \ Y_C') ∪ W)) :
    TokenJumpReachable G I_s ((I_s \ ({x_sh, jb} : Finset V)) ∪ {i₁, i₂}) := by
  have hdisj_CC' := disjoint_projClass (G := G) (X := X) hneCC'
  have := (inter_eq_right.mpr hYC'lock).symm ▸ (mem_twoClassKeys_iff.mp hYC').2.1
  have := card_pair hi₃₄
  have hreach1 := hreach0.trans (lift_reconfig_in_twoClass hG hIsX hIs hYC' Subset.rfl hWsub
    (pair_subset hi₃ hi₄) hWind (isIndepSet_pair (hi_nadj (by simp) (by simp)))
    (by omega) (by omega))
  have hdisj34 := disjoint_I_s_pair_projClass hIsX hi₃ hi₄
  have hs1 := tokenJump_from_base (hreach1.isIndepSet_right hIs) hdisj34 hjbIs
    (by rw [hYC'_eq]; simp [hjab.symm, hj₃_ne_jb.symm]) (not_mem_I_s_of_mem_projClass hIsX hi₁)
    (not_mem_pair_of_disjoint_projClass hdisj_CC' hi₁ hi₃ hi₄)
    (fun _ huIs huYD hub ↦ not_adj_of_mem_projClass_pair hIsX hYC_ab hi₁ huIs
      (fun h ↦ huYD (h ▸ hYC'_eq ▸ mem_insert_self _ _)) hub)
    (fun _ hw ↦ (mem_insert.mp hw).elim (fun h ↦ hi_nadj (h ▸ by simp) (by simp))
      (fun h ↦ hi_nadj (mem_singleton.mp h ▸ by simp) (by simp)))
  have hs2 := tokenJump_in_add (u := i₃) hs1.isIndepSet_right
    (disjoint_insert_right.mpr ⟨not_mem_I_s_of_mem_projClass hIsX hi₁, hdisj34⟩)
    (by simp) (not_mem_I_s_of_mem_projClass hIsX hi₂)
    (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
      (not_mem_pair_of_disjoint_projClass hdisj_CC' hi₂ hi₃ hi₄))
    (fun _ huIs huR ↦ not_adj_of_mem_projClass_pair hIsX hYC_ab hi₂ huIs
      (fun h ↦ huR (mem_insert_of_mem (h ▸ hYC'_eq ▸ mem_insert_self _ _)))
      (fun h ↦ huR (h ▸ mem_insert_self _ _)))
    (fun _ hw _ ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact hi_nadj (by simp) (by simp))
  rw [show insert i₂ (({i₁, i₃, i₄} : Finset V).erase i₃) = {i₄} ∪ {i₁, i₂} by
    have hne : i₁ ≠ i₃ := fun h ↦ Finset.disjoint_left.mp hdisj_CC' hi₁ (h ▸ hi₃)
    rw [erase_insert_of_ne hne, erase_insert (by simp [hi₃₄]), insert_comm, singleton_union,
      insert_comm i₄, pair_comm i₂ i₄]] at hs2
  have hret := return_at_most_one_to_base (M := {j₃}) hIs hs2.isIndepSet_right
    (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr (not_mem_I_s_of_mem_projClass hIsX hi₄),
      disjoint_I_s_pair_projClass hIsX hi₁ hi₂⟩)
    (disjoint_singleton_left.mpr (not_mem_pair_of_disjoint_projClass hdisj_CC'.symm hi₄ hi₁ hi₂))
    (singleton_subset_iff.mpr hj₃Is)
    (singleton_subset_iff.mpr (mem_insert_of_mem (hYC'_eq ▸ by simp))) rfl le_rfl
    fun f hf _ hm ↦ mem_singleton.mp hm ▸
      not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ hj₃Is hj₃_ne_x hj₃_ne_jb f hf
  have hR_eq : I_s \ (insert jb Y_C' \ {j₃}) = I_s \ ({x_sh, jb} : Finset V) := by
    rw [hYC'_eq, sdiff_singleton_eq_erase, erase_insert_of_ne hj₃_ne_jb.symm,
      erase_insert_of_ne hj₃_ne_x.symm, erase_singleton, insert_comm jb x_sh]
    rfl
  exact ((hreach1.trans (.single hs1)).trans (.single hs2)).trans
    (tokenJumpReachable_congr hret hR_eq rfl)

/-- Phase 3 activation for $(2,2)$-clean independent sets (`lem:locked_classes2`, L1354–1364):
assuming both witness classes `Y_C, Y_C'` are locked (`Y_C ⊆ I_s`, `Y_C' ⊆ I_s`) and some $2$-class
`Y_D` of size at least `7` can be unlocked from `I_s`, we can reconfigure `I_s` to
`(I_s.erase j₁).erase j₂ ∪ {i₁, i₂}`. -/
theorem unlock_seven_activate_twoTwoClean {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I Y_C Y_C' : Finset V} {x_sh j₁ j₂ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC : Y_C ∈ twoClassKeys G X) (hYC' : Y_C' ∈ twoClassKeys G X) (hneCC' : Y_C ≠ Y_C')
    (hxC : x_sh ∈ Y_C) (hxC' : x_sh ∈ Y_C')
    (hYClock : Y_C ⊆ I_s) (hYC'lock : Y_C' ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C')
    (hi₃I : i₃ ∈ I) (hi₄I : i₄ ∈ I) (hi₃₄ : i₃ ≠ i₄)
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y) :
    TokenJumpReachable G I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  classical
  obtain ⟨_, hIind, _, _, _, _, hi₁I, hi₂I, hi₁₂, _⟩ := isWeaklyGreedyWith_iff.mp hwg
  have hYC_eq : Y_C = {j₁, j₂} := keyPair_eq_of_isWeaklyGreedyWith hYC hYClock hwg hi₁
  have hYC2 := (mem_twoClassKeys_iff.mp hYC).2.1; have hYC'2 := (mem_twoClassKeys_iff.mp hYC').2.1
  obtain ⟨jb, hjbC, hjb_ne_x, hYC_ab⟩ := pair_eq_of_mem_card_two hYC2 hxC
  obtain ⟨j₃, hj₃C', hj₃_ne_x, hYC'_eq⟩ := pair_eq_of_mem_card_two hYC'2 hxC'
  have hjaIs : x_sh ∈ I_s := hYClock hxC; have hjbIs : jb ∈ I_s := hYClock hjbC
  have hj₃Is : j₃ ∈ I_s := hYC'lock hj₃C'
  have hj₃_ne_jb : j₃ ≠ jb := fun h ↦ hneCC' (by rw [hYC_ab, hYC'_eq, h])
  have hdisj_CC' := disjoint_projClass (G := G) (X := X) hneCC'
  have hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b := fun ha hb hadj ↦ by
    have hI : ∀ z ∈ ({i₁, i₂, i₃, i₄} : Finset V), z ∈ I := fun _ hz ↦ by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    exact hIind (hI _ ha) (hI _ hb) hadj.ne hadj
  obtain ⟨Y_D, hYD, hD7, W, hWsub, hWind, hWcard, hreach0⟩ :=
    reach_clear_seven_class hG hIsX hIs hcan
  have hYD2 := (mem_twoClassKeys_iff.mp hYD).2.1
  rw [erase_erase_eq_sdiff_pair, ← (hYC_ab.symm.trans hYC_eq)]
  by_cases hDC : Y_D = Y_C
  · subst hDC; have := (inter_eq_right.mpr hYClock).symm ▸ hYD2; have := card_pair hi₁₂
    have hreach1 := lift_reconfig_in_twoClass hG hIsX hIs hYD Subset.rfl hWsub (pair_subset hi₁ hi₂)
      hWind (isIndepSet_pair (hIind hi₁I hi₂I hi₁₂)) (by omega) (by omega)
    rw [hYC_ab] at hreach0 hreach1; exact hreach0.trans hreach1
  · by_cases hDC' : Y_D = Y_C'
    · subst hDC'
      exact unlock_seven_twoTwo_eq_C' hG hIsX hIs hYC' hneCC' hD7 hYC_ab hYC'_eq hYC'lock
        hjbIs hj₃Is hjb_ne_x.symm hj₃_ne_x hj₃_ne_jb hi₁ hi₂ hi₃ hi₄ hi₁₂ hi₃₄ hi_nadj
        hWsub hWind hWcard hreach0
    · have hdisjDC := disjoint_projClass (G := G) (X := X) hDC
      have hdisjDC' := disjoint_projClass (G := G) (X := X) hDC'
      by_cases hjbYD : jb ∈ Y_D
      · have hx_not_YD : x_sh ∉ Y_D := fun hxYD ↦ hDC
          (eq_of_subset_of_card_le (hYC_ab ▸ pair_subset hxYD hjbYD) (by omega)).symm
        obtain ⟨W_rem, hWrem_DC, _, hWrem_card, hreachB_step⟩ :=
          phase2_and_place_i1_i2 hG hIsX hIs hYC hYD hDC hD7 (hYC_ab.trans (pair_comm x_sh jb))
            hjbIs hjaIs hjb_ne_x hx_not_YD hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hWsub hWind hWcard
        have hM_le1 : ((I_s ∩ Y_D).erase jb).card ≤ 1 := by
          have h1 : (Y_D.erase jb).card = 1 := by rw [card_erase_of_mem hjbYD, hYD2]
          exact (card_le_card (erase_subset_erase jb inter_subset_right)).trans h1.le
        rw [pair_comm x_sh jb]
        exact return_small_after_phase2 hIsX hIs hDC (hYC_ab.trans (pair_comm x_sh jb))
          hx_not_YD hi₁ hi₂ (hWrem_DC.trans sdiff_subset) hWrem_card hM_le1
          (hreach0.trans hreachB_step)
      · obtain ⟨W_rem, hWrem_DC, hWrem_ind, hWrem_card, hreachB_step⟩ :=
          phase2_and_place_i1_i2 hG hIsX hIs hYC hYD hDC hD7 hYC_ab hjaIs hjbIs hjb_ne_x.symm hjbYD
            hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hWsub hWind hWcard
        set D_C := projClass G X Y_D \
          (projClass G X Y_D).filter (fun v ↦ ∃ u ∈ projClass G X Y_C, G.Adj u v)
        set R₁ := insert jb (insert x_sh Y_D); set M := (I_s ∩ Y_D).erase x_sh
        have hreachB := hreach0.trans hreachB_step
        have hWrem_D : W_rem ⊆ projClass G X Y_D := hWrem_DC.trans sdiff_subset
        have hM_le2 : M.card ≤ 2 := (card_le_card (erase_subset _ _)).trans
          ((card_le_card inter_subset_right).trans hYD2.le)
        by_cases hM1 : M.card ≤ 1
        · exact return_small_after_phase2 hIsX hIs hDC hYC_ab hjbYD hi₁ hi₂ hWrem_D
            hWrem_card hM1 hreachB
        · have hM2 : M.card = 2 := by omega
          have hWrem2 : W_rem.card = 2 := by omega
          have hR₁_sdiff := sdiff_insert_insert_sdiff_erase_inter I_s Y_D x_sh jb hjbYD
          have hM_sub_Is : M ⊆ I_s := fun _ hu ↦ (mem_inter.mp (mem_of_mem_erase hu)).1
          have hM_sub_R₁ : M ⊆ R₁ :=
            fun _ hu ↦ mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hu)).2)
          have hM_ne_ab : ∀ m ∈ M, m ≠ x_sh ∧ m ≠ jb := fun _ hm ↦
            ⟨(mem_erase.mp hm).1, fun h ↦ hjbYD (h ▸ (mem_inter.mp (mem_of_mem_erase hm)).2)⟩
          have hF_no_M : ∀ f ∈ ({i₁, i₂} : Finset V), ∀ m ∈ M, ¬ G.Adj f m := fun f hf m hm ↦
            not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ (hM_sub_Is hm)
              (hM_ne_ab m hm).1 (hM_ne_ab m hm).2 f hf
          let N_C := (projClass G X Y_D).filter (fun v ↦ ∃ u ∈ projClass G X Y_C, G.Adj u v)
          let N_C' := (projClass G X Y_D).filter (fun v ↦ ∃ u ∈ projClass G X Y_C', G.Adj u v)
          have hNC_le := rem_CC'_a_card (X := X) hG hYC2 hYD2 (Ne.symm hDC)
          have hNC'_le := rem_CC'_a_card (X := X) hG hYC'2 hYD2 (Ne.symm hDC')
          let D_CC' := projClass G X Y_D \ (N_C ∪ N_C')
          have hDCC'_card : 3 ≤ D_CC'.card := by
            have := card_sdiff_add_card_eq_card (union_subset (filter_subset _ _)
              (filter_subset _ _) : N_C ∪ N_C' ⊆ projClass G X Y_D)
            have := card_union_le N_C N_C'; dsimp [D_CC', N_C, N_C'] at *; omega
          obtain ⟨q₁, q₂, hq₁, hq₂, hq12, hqnadj⟩ :=
            exists_indep_pair_twoClass (S := D_CC') hG hYD2 sdiff_subset (by omega) hDCC'_card
          have hq₁D := (mem_sdiff.mp hq₁).1; have hq₂D := (mem_sdiff.mp hq₂).1
          have hQ_DC : ({q₁, q₂} : Finset V) ⊆ D_C := fun _ hu ↦
            have h1 := (mem_insert.mp hu).elim (· ▸ hq₁) (fun h ↦ mem_singleton.mp h ▸ hq₂)
            mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, fun h ↦ (mem_sdiff.mp h1).2 (mem_union_left _ h)⟩
          have hreachQ_raw := (tokenJumpReachableWithin_union_of_anticomplete
            (tokenJumpReachableWithin_subset_twoClass_of_card_add_lt hG hYD2 sdiff_subset
              hWrem_DC hQ_DC hWrem_ind (isIndepSet_pair hqnadj)
              (by rw [hWrem2, card_pair hq12]) (by rw [hWrem2, card_pair hq12]; omega))
            ((hreachB.isIndepSet_right hIs).mono (coe_subset.mpr fun _ hu ↦
              (mem_union.mp hu).elim (mem_union_left _)
                (fun h ↦ mem_union_right _ (mem_union_right _ h))))
            (Set.disjoint_left.mpr fun _ huF huD ↦
              (mem_union.mp huF).elim
                (fun h1 ↦
                  not_mem_I_s_of_mem_projClass hIsX (mem_sdiff.mp huD).1 (mem_sdiff.mp h1).1)
                (not_mem_pair_of_disjoint_projClass hdisjDC (mem_sdiff.mp huD).1 hi₁ hi₂))
            (fun f hf _ hs hadj ↦
              have hsD := (mem_sdiff.mp hs).1
              (mem_union.mp hf).elim
                (fun h1 ↦ (mem_sdiff.mp h1).2 (mem_insert_of_mem (mem_insert_of_mem
                  ((adj_iff_mem_of_mem_projClass hsD (hIsX (mem_sdiff.mp h1).1)).mp hadj.symm))))
                (fun h2 ↦ (mem_sdiff.mp hs).2
                  (mem_filter.mpr ⟨hsD, f, pair_subset hi₁ hi₂ h2, hadj⟩)))).tokenJumpReachable
          rw [union_left_comm W_rem, union_left_comm {q₁, q₂}] at hreachQ_raw
          have hreachQ := hreachB.trans hreachQ_raw
          have hdisj_Is_12 := disjoint_I_s_pair_projClass hIsX hi₁ hi₂
          have hdisj_Q_12 := hdisjDC.mono (pair_subset hq₁D hq₂D) (pair_subset hi₁ hi₂)
          have hi₃_not_12 := not_mem_pair_of_disjoint_projClass hdisj_CC'.symm hi₃ hi₁ hi₂
          have hi₄_not_12 := not_mem_pair_of_disjoint_projClass hdisj_CC'.symm hi₄ hi₁ hi₂
          have hQ_no_C' : ∀ x ∈ ({q₁, q₂} ∪ {i₁, i₂} : Finset V),
              ∀ c ∈ ({i₃, i₄} : Finset V), c ∈ projClass G X Y_C' → ¬ G.Adj x c :=
            fun _ hx c hc hcC' hadj ↦ (mem_union.mp hx).elim
              (fun hQ ↦
                have hq := (mem_insert.mp hQ).elim (· ▸ hq₁) (fun h ↦ mem_singleton.mp h ▸ hq₂)
                (mem_sdiff.mp hq).2 (mem_union_right _
                  (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, c, hcC', hadj.symm⟩)))
              (fun hF ↦ hi_nadj ((mem_insert.mp hF).elim (· ▸ by simp)
                  (fun h ↦ mem_singleton.mp h ▸ by simp))
                ((mem_insert.mp hc).elim (· ▸ by simp)
                  (fun h ↦ mem_singleton.mp h ▸ by simp)) hadj)
          by_cases hj₃M : j₃ ∈ M
          · obtain ⟨m_oth, hm_oth_M, hm_oth_ne, hM_pair'⟩ := pair_eq_of_mem_card_two hM2 hj₃M
            have hret := return_pair_via_projClass_buffer (buf := i₃) (m₁ := m_oth) (m₂ := j₃)
              hIsX hIs (hreachQ.isIndepSet_right hIs) hDC' hYC'_eq
              (mem_insert_of_mem (mem_insert_self _ _)) (hM_sub_R₁ hj₃M)
              hq₁D hq₂D hi₃ hq12 hm_oth_ne hdisj_Is_12 hdisj_Q_12 hi₃_not_12
              (hM_sub_Is hm_oth_M) hj₃Is (hM_sub_R₁ hm_oth_M) (hM_sub_R₁ hj₃M)
              (hM_ne_ab m_oth hm_oth_M).1 hm_oth_ne
              (fun x hx ↦ hQ_no_C' x hx i₃ (by simp) hi₃)
              (fun f hf ↦ hF_no_M f hf m_oth hm_oth_M) (fun f hf ↦ hF_no_M f hf j₃ hj₃M)
            exact hreachQ.trans
              (tokenJumpReachable_congr hret (hM_pair'.trans (pair_comm j₃ m_oth) ▸ hR₁_sdiff) rfl)
          · obtain ⟨m₁, m₂, hm12, hm_eq⟩ := card_eq_two.mp hM2
            have hm₁M : m₁ ∈ M := hm_eq ▸ mem_insert_self _ _
            have hm₂M : m₂ ∈ M := hm_eq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hj₃_not_R₁ : j₃ ∉ R₁ := fun h ↦ by
              simp only [R₁, mem_insert] at h
              rcases h with hjb | hx | hYD'
              exacts [hj₃_ne_jb hjb, hj₃_ne_x hx,
                hj₃M (mem_erase.mpr ⟨hj₃_ne_x, mem_inter.mpr ⟨hj₃Is, hYD'⟩⟩)]
            have hm_ne_j3 : ∀ m ∈ M, m ≠ j₃ := fun _ hm h ↦ hj₃M (h ▸ hm)
            have hstep1 := tokenJump_from_base (hreachQ.isIndepSet_right hIs)
              (disjoint_union_right.mpr ⟨disjoint_I_s_pair_projClass hIsX hq₁D hq₂D, hdisj_Is_12⟩)
              hj₃Is hj₃_not_R₁ (not_mem_I_s_of_mem_projClass hIsX hi₃)
              (fun h ↦ (mem_union.mp h).elim
                (not_mem_pair_of_disjoint_projClass hdisjDC'.symm hi₃ hq₁D hq₂D) hi₃_not_12)
              (fun _ huIs huR hu3 ↦ not_adj_of_mem_projClass_pair hIsX hYC'_eq hi₃ huIs
                (fun h ↦ huR (mem_insert_of_mem (h ▸ mem_insert_self _ _))) hu3)
              (fun w hw ↦ hQ_no_C' w hw i₃ (by simp) hi₃)
            rw [show insert i₃ (({q₁, q₂} : Finset V) ∪ {i₁, i₂}) =
              ({q₁, q₂} : Finset V) ∪ ({i₃} ∪ {i₁, i₂}) by
              rw [insert_eq, union_left_comm]] at hstep1
            have hdisj_Is_F1 : Disjoint I_s ({i₃} ∪ {i₁, i₂}) := disjoint_union_right.mpr
              ⟨disjoint_singleton_right.mpr (not_mem_I_s_of_mem_projClass hIsX hi₃), hdisj_Is_12⟩
            have hF1_no_M : ∀ m ∈ M, ∀ f ∈ ({i₃} ∪ {i₁, i₂} : Finset V), ¬ G.Adj f m :=
              fun m hm f hf hadj ↦ (mem_union.mp hf).elim
                (fun h3 ↦ not_adj_of_mem_projClass_pair hIsX hYC'_eq hi₃ (hM_sub_Is hm)
                  (hM_ne_ab m hm).1 (hm_ne_j3 m hm) (mem_singleton.mp h3 ▸ hadj).symm)
                (fun h12 ↦ hF_no_M f h12 m hm hadj)
            have hret2 := return_pair_via_projClass_buffer (buf := i₄) (m₁ := m₁) (m₂ := m₂)
              hIsX hIs hstep1.isIndepSet_right hDC' hYC'_eq
              (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _)
              hq₁D hq₂D hi₄ hq12 hm12 hdisj_Is_F1
              (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr
                (not_mem_pair_of_disjoint_projClass hdisjDC'.symm hi₃ hq₁D hq₂D), hdisj_Q_12⟩)
              (fun h ↦ (mem_union.mp h).elim (fun h3 ↦ hi₃₄ (mem_singleton.mp h3).symm) hi₄_not_12)
              (hM_sub_Is hm₁M) (hM_sub_Is hm₂M)
              (mem_insert_of_mem (hM_sub_R₁ hm₁M)) (mem_insert_of_mem (hM_sub_R₁ hm₂M))
              (hM_ne_ab m₁ hm₁M).1 (hm_ne_j3 m₁ hm₁M)
              (fun x hx hadj ↦ (mem_union.mp hx).elim
                (fun hQ ↦ hQ_no_C' x (mem_union_left _ hQ) i₄ (by simp) hi₄ hadj)
                (fun hF ↦ (mem_union.mp hF).elim
                  (fun h3 ↦ hi_nadj (mem_singleton.mp h3 ▸ by simp) (by simp) hadj)
                  (fun h12 ↦ hQ_no_C' x (mem_union_right _ h12) i₄ (by simp) hi₄ hadj)))
              (hF1_no_M m₁ hm₁M) (hF1_no_M m₂ hm₂M)
            have hreach2 := (hreachQ.trans (.single hstep1)).trans hret2
            have hret3 := return_at_most_one_to_base (M := {j₃}) hIs (hreach2.isIndepSet_right hIs)
              hdisj_Is_F1 (disjoint_singleton_left.mpr hi₃_not_12) (singleton_subset_iff.mpr hj₃Is)
              (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_insert_self _ _, fun h ↦
                (mem_insert.mp h).elim (hm_ne_j3 m₁ hm₁M).symm
                  (fun h2 ↦ (hm_ne_j3 m₂ hm₂M).symm (mem_singleton.mp h2))⟩))
              rfl le_rfl fun f hf _ hm ↦ mem_singleton.mp hm ▸
                not_adj_pair_of_mem_projClass_pair hIsX hYC_ab hi₁ hi₂ hj₃Is hj₃_ne_x hj₃_ne_jb f hf
            have hR_fin : I_s \ ((insert j₃ R₁ \ {m₁, m₂}) \ {j₃}) =
                I_s \ ({x_sh, jb} : Finset V) := by
              rw [show (insert j₃ R₁ \ {m₁, m₂}) \ {j₃} = R₁ \ M by
                rw [hm_eq, sdiff_right_comm, sdiff_singleton_eq_erase, erase_insert hj₃_not_R₁],
                hR₁_sdiff]
            exact hreach2.trans (tokenJumpReachable_congr hret3 hR_fin rfl)

/-- **Base Theorem for Lemma `\label{lem:locked_classes2}` (`|D| ≥ 7`, locked witness):**
for a planar graph `G`, an independent set `I_s ⊆ X`, and a weakly clean independent set `I` for
`I_s` whose witness class `C` (and `C'` in the `(2,2)`-clean case) is locked in `I_s`, if some
$2$-class `Y_D` of size at least `7` can be unlocked from `I_s`, then `I_s` can be reconfigured
into every `I_s.card`-element subset `J ⊆ I`. -/
theorem unlock_seven_base {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hclean :
      (∃ Y_C ∈ twoClassKeys G X, Y_C ⊆ I_s ∧ ∃ j₁ j₂ i₁ i₂ i₃ : V,
        IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
        i₁ ∈ projClass G X Y_C ∧ i₂ ∈ projClass G X Y_C ∧ i₃ ∈ projClass G X Y_C ∧
        i₃ ∈ I ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂) ∨
      (∃ Y_C ∈ twoClassKeys G X, ∃ Y_C' ∈ twoClassKeys G X,
        Y_C ≠ Y_C' ∧ Y_C ⊆ I_s ∧ Y_C' ⊆ I_s ∧ (∃ x, x ∈ Y_C ∧ x ∈ Y_C') ∧
        ∃ j₁ j₂ i₁ i₂ i₃ i₄ : V,
          IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
          i₁ ∈ projClass G X Y_C ∧ i₂ ∈ projClass G X Y_C ∧
          i₃ ∈ projClass G X Y_C' ∧ i₄ ∈ projClass G X Y_C' ∧
          i₃ ∈ I ∧ i₄ ∈ I ∧ i₃ ≠ i₄))
    (hcan : ∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y).card ∧ CanUnlock G I_s Y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachable G I_s J := by
  rcases hclean with ⟨Y_C, hYC, hYClock, j₁, j₂, i₁, i₂, i₃, hwg, hi₁, hi₂, hi₃, hi₃I, h31, h32⟩ |
      ⟨Y_C, hYC, Y_C', hYC', hne, hYClock, hYC'lock, ⟨x_sh, hxC, hxC'⟩,
        j₁, j₂, i₁, i₂, i₃, i₄, hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, h34⟩
  · exact (hwg.tokenJumpReachableWithin_of_activation (Set.subset_univ _)
      (tokenJumpReachableWithin_univ.mpr (unlock_seven_activate_threeClean hG hIsX hIs hYC hYClock
        hwg hi₁ hi₂ hi₃ hi₃I h31 h32 hcan)) hJI hJcard).tokenJumpReachable
  · exact (hwg.tokenJumpReachableWithin_of_activation (Set.subset_univ _)
      (tokenJumpReachableWithin_univ.mpr (unlock_seven_activate_twoTwoClean hG hIsX hIs hYC hYC' hne
        hxC hxC' hYClock hYC'lock hwg hi₁ hi₂ hi₃ hi₄ hi₃I hi₄I h34 hcan))
      hJI hJcard).tokenJumpReachable

end UnlockSevenBase

end Papers.arxiv_2506_03319
