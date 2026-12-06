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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Clean Independent Sets in Planar Graphs: Existence Theorem

This module formalizes Lemma `\label{lem:condition}` in Section 3.3 (`\label{sec:clean}`) of
Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for Independent Set Reconfiguration in
Planar Graphs* (`arXiv:2506.03319v2`), proving that every planar instance with at least `21 * k`
vertices in $2$-classes contains an independent set `I ⊆ classC2 G (keyVertices I_s I_t)` of size at
most `2 * k` that is clean for both `I_s` and `I_t`.

## Main declarations

- `lem_condition_strong`: strong two-sided clean-set existence theorem recording the good-class
  cardinality bound whenever `I` is not `I_s`-greedy or not `I_t`-greedy.
- `lem_condition`: Lemma `\label{lem:condition}`.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 3.3 (`sec:clean`, L991--1048).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 4. Lemma `\label{lem:condition}`: Constructing Clean Independent Sets -/

section RFHelpers

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma exists_three_mem {S : Finset V} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by
    have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
    have := Finset.card_erase_add_one ha; omega)
  exact ⟨a, ha, b, hb, c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc), hab,
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1, (Finset.mem_erase.mp hc).1⟩

private lemma sdiff_insert_inter_of_notMem {A F B : Finset V} {x : V} (hx : x ∉ B) :
    (A \ insert x F) ∩ B = (A \ F) ∩ B := by
  ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun hm ↦ h2 (Or.inr hm)⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, fun hm ↦ hm.elim (fun e ↦ hx (e ▸ h3)) h2⟩, h3⟩⟩

private lemma sdiff_insert_inter_erase {A F B : Finset V} {x : V} :
    (A \ insert x F) ∩ B = ((A \ F) ∩ B).erase x := by
  ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto

private lemma disjoint_pair_erase_erase (S : Finset V) (a b : V) :
    Disjoint ({a, b} : Finset V) ((S.erase a).erase b) := by
  rw [Finset.disjoint_left]; intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp

private lemma isIndepSet_union_insert {G : SimpleGraph V} {R T : Finset V} {u : V}
    (hRT : G.IsIndepSet ((R ∪ T : Finset V) : Set V))
    (huR : ∀ r ∈ R, ¬ G.Adj r u) (huT : ∀ t ∈ T, ¬ G.Adj t u) :
    G.IsIndepSet ((R ∪ insert u T : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at ha hb
  rcases ha with haR | rfl | haT <;> rcases hb with hbR | rfl | hbT
  exacts [hRT (Finset.mem_union_left _ haR) (Finset.mem_union_left _ hbR) hab hadj,
    huR a haR hadj, hRT (Finset.mem_union_left _ haR) (Finset.mem_union_right _ hbT) hab hadj,
    huR b hbR hadj.symm, hab rfl, huT b hbT hadj.symm,
    hRT (Finset.mem_union_right _ haT) (Finset.mem_union_left _ hbR) hab hadj,
    huT a haT hadj, hRT (Finset.mem_union_right _ haT) (Finset.mem_union_right _ hbT) hab hadj]

private lemma isIndepSet_union_pair {G : SimpleGraph V} {R : Finset V} {u v : V}
    (hR : G.IsIndepSet (R : Set V))
    (huR : ∀ r ∈ R, ¬ G.Adj r u) (hvR : ∀ r ∈ R, ¬ G.Adj r v) (huv : ¬ G.Adj u v) :
    G.IsIndepSet ((R ∪ {u, v} : Finset V) : Set V) :=
  isIndepSet_union_insert
    (by simpa using isIndepSet_union_insert (T := ∅) (by simpa using hR) hvR (by simp))
    huR (fun _ ht ↦ by rw [Finset.mem_singleton.mp ht]; exact fun h ↦ huv h.symm)

private lemma not_adj_of_disjoint_projClass [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X R Y : Finset V} {v : V} (hRX : R ⊆ X) (hv : v ∈ projClass G X Y)
    (hdisj : Disjoint Y R) : ∀ r ∈ R, ¬ G.Adj r v := fun _ hr hadj ↦
  Finset.disjoint_left.mp hdisj ((adj_iff_mem_of_mem_projClass hv (hRX hr)).mp hadj.symm) hr


private lemma isIndepSet_RF_step {G : SimpleGraph V} {R F I' : Finset V} {v w : V}
    (hRF : G.IsIndepSet ((R ∪ F : Finset V) : Set V)) (hI' : G.IsIndepSet (I' : Set V))
    (hFI' : F ⊆ I') (hwI' : w ∈ I') (hno : ∀ r ∈ R.erase v, ¬ G.Adj r w) :
    G.IsIndepSet ((R.erase v ∪ insert w F : Finset V) : Set V) :=
  isIndepSet_union_insert (hRF.mono (Finset.coe_subset.mpr
    (Finset.union_subset_union_left (Finset.erase_subset v R)))) hno
    (fun _ ht hadj ↦ hI' (hFI' ht) hwI' hadj.ne hadj)

private lemma isGreedy_step_RF {G : SimpleGraph V} {R F I' : Finset V} {v w : V}
    (hRF : G.IsIndepSet ((R ∪ F : Finset V) : Set V)) (hdisj : Disjoint R I')
    (hFI' : F ⊆ I') (hvR : v ∈ R) (hwI' : w ∈ I') (hwF : w ∉ F)
    (hnext : IsGreedy G (R.erase v ∪ insert w F) I') : IsGreedy G (R ∪ F) I' := by
  have hvI' : v ∉ I' := Finset.disjoint_left.mp hdisj hvR
  have hwRF : w ∉ R ∪ F := fun h ↦
    (Finset.mem_union.mp h).elim (Finset.disjoint_right.mp hdisj hwI') hwF
  have hnotF : v ∉ F := fun h ↦ hvI' (hFI' h)
  have heq : insert w ((R ∪ F).erase v) = R.erase v ∪ insert w F := by
    ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨hzv, hzR | hzF⟩)
      exacts [Or.inr (Or.inl rfl), Or.inl ⟨hzv, hzR⟩, Or.inr (Or.inr hzF)]
    · rintro (⟨hzv, hzR⟩ | rfl | hzF)
      exacts [Or.inr ⟨hzv, Or.inl hzR⟩, Or.inl rfl,
        Or.inr ⟨fun e ↦ hnotF (e ▸ hzF), Or.inr hzF⟩]
  exact IsGreedy.of_replace hRF (Finset.mem_union_left _ hvR) hvI' hwI' hwRF (heq ▸ hnext)

private lemma filter_adj_eq_inter_xNbr {G : SimpleGraph V} [DecidableRel G.Adj]
    {X R : Finset V} (hRX : R ⊆ X) (w : V) :
    R.filter (G.Adj w) = R ∩ xNbr G X w := by
  ext u; simp only [Finset.mem_filter, Finset.mem_inter, mem_xNbr_iff]
  exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨hu, hRX hu, hadj⟩, fun ⟨hu, _, hadj⟩ ↦ ⟨hu, hadj⟩⟩

end RFHelpers

section ConditionCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shared two-step unlocking move on a locked $2$-class `Y = {a, b} ⊆ R`: moves `a → w` (using a
free vertex `w ∈ I' \ F`) and then `b → u` (for `u ∈ (I' \ F) ∩ projClass G X Y`). -/
private lemma unlock_class_step_RF {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I' R F Y : Finset V} {u w : V}
    (hI'C2 : I' ⊆ classC2 G X) (hI'ind : G.IsIndepSet (I' : Set V))
    (hRX : R ⊆ X) (hFI' : F ⊆ I') (hRF : G.IsIndepSet ((R ∪ F : Finset V) : Set V))
    (hY2 : Y ∈ twoClassKeys G X) (hYR : Y ⊆ R)
    (huIF : u ∈ I' \ F) (huC : u ∈ projClass G X Y)
    (hwIF : w ∈ I' \ F) (hw0 : (R.filter (G.Adj w)).card = 0) :
    ∃ R₂ : Finset V,
      let F₂ : Finset V := insert u (insert w F)
      R₂ ⊆ R ∧ R₂.card + 2 = R.card ∧ Disjoint Y R₂ ∧
      F₂ ⊆ I' ∧ (I' \ F₂).card + 2 = (I' \ F).card ∧
      G.IsIndepSet ((R₂ ∪ F₂ : Finset V) : Set V) ∧
      (IsGreedy G (R₂ ∪ F₂) I' → IsGreedy G (R ∪ F) I') := by
  obtain ⟨a, b, hab, hYeq⟩ := Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hY2).2.1
  have haR : a ∈ R := hYR (hYeq ▸ by simp)
  have hbR : b ∈ R := hYR (hYeq ▸ by simp)
  have hdisj : Disjoint R I' := Finset.disjoint_left.mpr fun v hvR hvI' ↦
    (mem_classC2_iff.mp (hI'C2 hvI')).1 (hRX hvR)
  have hno_w : ∀ r ∈ R.erase a, ¬ G.Adj r w := fun r hr hadj ↦ by
    have : r ∈ R.filter (G.Adj w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hr, hadj.symm⟩
    rw [Finset.card_eq_zero.mp hw0] at this; exact Finset.notMem_empty r this
  have hwu : w ≠ u := fun h ↦ by
    subst h
    have : a ∈ R.filter (G.Adj w) :=
      Finset.mem_filter.mpr ⟨haR, adj_of_mem_projClass huC (hYeq ▸ by simp)⟩
    rw [Finset.card_eq_zero.mp hw0] at this; exact Finset.notMem_empty a this
  let R₁ := R.erase a; let F₁ := insert w F; let R₂ := R₁.erase b; let F₂ := insert u F₁
  have hR₂sub : R₂ ⊆ R := (Finset.erase_subset b R₁).trans (Finset.erase_subset a R)
  have hYdisj : Disjoint Y R₂ := hYeq ▸ disjoint_pair_erase_erase R a b
  have hRF₁ := isIndepSet_RF_step hRF hI'ind hFI' (Finset.mem_sdiff.mp hwIF).1 hno_w
  have hRF₂ := isIndepSet_RF_step hRF₁ hI'ind
    (Finset.insert_subset (Finset.mem_sdiff.mp hwIF).1 hFI')
    (Finset.mem_sdiff.mp huIF).1 (not_adj_of_disjoint_projClass (hR₂sub.trans hRX) huC hYdisj)
  have hbR₁ : b ∈ R₁ := Finset.mem_erase.mpr ⟨hab.symm, hbR⟩
  have hR₂card : R₂.card + 2 = R.card := by
    have h1 := Finset.card_erase_add_one hbR₁; have h2 := Finset.card_erase_add_one haR
    dsimp only [R₂, R₁] at *; omega
  have hF₂sub : F₂ ⊆ I' := Finset.insert_subset (Finset.mem_sdiff.mp huIF).1
    (Finset.insert_subset (Finset.mem_sdiff.mp hwIF).1 hFI')
  have hsdiff2 : (I' \ F₂).card + 2 = (I' \ F).card := by
    have heq : I' \ F₂ = ((I' \ F).erase w).erase u := by
      ext z; simp only [F₂, F₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hwu.symm, huIF⟩)
    have h2 := Finset.card_erase_add_one hwIF; rw [heq]; omega
  refine ⟨R₂, hR₂sub, hR₂card, hYdisj, hF₂sub, hsdiff2, hRF₂, fun hnext ↦
    isGreedy_step_RF hRF hdisj hFI' haR (Finset.mem_sdiff.mp hwIF).1 (Finset.mem_sdiff.mp hwIF).2
      (isGreedy_step_RF hRF₁ (hdisj.mono_left (Finset.erase_subset a R))
        (Finset.insert_subset (Finset.mem_sdiff.mp hwIF).1 hFI') hbR₁
        (Finset.mem_sdiff.mp huIF).1 (fun hm ↦ (Finset.mem_insert.mp hm).elim
          (fun h1 ↦ hwu h1.symm) (Finset.mem_sdiff.mp huIF).2) hnext)⟩

/-- Unified potential-based greedy-completion engine for states `(R, F)` with `R ⊆ X` and
`F ⊆ I' ⊆ classC2 G X`, tracking
`Φ(R, F) = ∑ Y ∈ twoClassKeys G X, (|(I' \ F) ∩ C_Y| - |Y ∩ R|)`. -/
private lemma isGreedy_of_potential {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I' : Finset V} (hI'C2 : I' ⊆ classC2 G X) (hI'ind : G.IsIndepSet (I' : Set V)) :
    ∀ n : ℕ, ∀ R F : Finset V, R.card = n → R ⊆ X → F ⊆ I' →
      G.IsIndepSet ((R ∪ F : Finset V) : Set V) → R.card ≤ (I' \ F).card →
      ((twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ R ∧ ((I' \ F) ∩ projClass G X Y).card = 1)).card ≤
          ∑ Y ∈ twoClassKeys G X, (((I' \ F) ∩ projClass G X Y).card - (Y ∩ R).card) →
      (((twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ R ∧ 2 ≤ ((I' \ F) ∩ projClass G X Y).card)).Nonempty →
          1 ≤ ((I' \ F).filter (fun w ↦ (R.filter (G.Adj w)).card = 0)).card) →
      IsGreedy G (R ∪ F) I' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R F hRn hRX hFI' hRF hcard hSmall hBig
    have hdisj : Disjoint R I' := Finset.disjoint_left.mpr fun v hvR hvI' ↦
      (mem_classC2_iff.mp (hI'C2 hvI')).1 (hRX hvR)
    have hfilt_eq : ∀ Y w, w ∈ projClass G X Y → R.filter (G.Adj w) = Y ∩ R := fun Y w hw ↦ by
      rw [filter_adj_eq_inter_xNbr hRX, (mem_projClass_iff.mp hw).2, Finset.inter_comm]
    have hxNbr_key : ∀ w ∈ I', xNbr G X w ∈ twoClassKeys G X ∧ w ∈ projClass G X (xNbr G X w) :=
      fun w hw ↦ by
        obtain ⟨hwX, hc⟩ := mem_classC2_iff.mp (hI'C2 hw)
        have hmem : w ∈ projClass G X (xNbr G X w) := mem_projClass_iff.mpr ⟨hwX, rfl⟩
        exact ⟨mem_twoClassKeys_iff.mpr ⟨xNbr_subset G X w, hc, w, hmem⟩, hmem⟩
    have hnot_proj : ∀ {Y₁ Y₂ : Finset V} {z : V}, Y₁ ≠ Y₂ → z ∈ projClass G X Y₂ →
        z ∉ projClass G X Y₁ :=
          fun hne hz hm ↦ Finset.disjoint_left.mp (disjoint_projClass hne) hm hz
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Finset.card_eq_zero.mp hRn, Finset.empty_union]; exact IsGreedy.of_subset hFI' hI'ind
    · let Free := (I' \ F).filter (fun w ↦ (R.filter (G.Adj w)).card = 0)
      let Half := (I' \ F).filter (fun w ↦ (R.filter (G.Adj w)).card = 1)
      let SmallL := (twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ R ∧ ((I' \ F) ∩ projClass G X Y).card = 1)
      let BigL := (twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ R ∧ 2 ≤ ((I' \ F) ∩ projClass G X Y).card)
      have hSmall' : SmallL.card ≤
          ∑ Y ∈ twoClassKeys G X, (((I' \ F) ∩ projClass G X Y).card - (Y ∩ R).card) := hSmall
      have hBig' : BigL.Nonempty → 1 ≤ Free.card := hBig
      by_cases hHalf : Half.Nonempty
      · obtain ⟨h, hh⟩ := hHalf
        obtain ⟨hhIF, hhdeg⟩ := Finset.mem_filter.mp hh
        obtain ⟨hhI', hhF⟩ := Finset.mem_sdiff.mp hhIF
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hhdeg
        have hvR : v ∈ R := (Finset.mem_filter.mp (hv_eq ▸ Finset.mem_singleton_self v)).1
        have hno : ∀ r ∈ R.erase v, ¬ G.Adj r h := fun r hr hadj ↦
          (Finset.mem_erase.mp hr).1 (Finset.mem_singleton.mp
            (hv_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hr, hadj.symm⟩))
        let R' := R.erase v; let F' := insert h F; let Yh := xNbr G X h
        obtain ⟨_, hhCYh⟩ := hxNbr_key h hhI'
        have hRF' := isIndepSet_RF_step hRF hI'ind hFI' hhI' hno
        have hR'card : R'.card + 1 = R.card := Finset.card_erase_add_one hvR
        have hsdiff' : (I' \ F').card + 1 = (I' \ F).card := by
          have heq : I' \ F' = (I' \ F).erase h := by
            ext z; simp only [F', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [heq]; exact Finset.card_erase_add_one hhIF
        have hFree_sub : Free ⊆ (I' \ F').filter (fun w ↦ (R'.filter (G.Adj w)).card = 0) :=
          fun u hu ↦ by
            obtain ⟨huIF, hu0⟩ := Finset.mem_filter.mp hu
            have huh : u ≠ h := fun heq ↦ by subst heq; omega
            have hle := Finset.card_le_card
              (Finset.filter_subset_filter (G.Adj u) (Finset.erase_subset v R))
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp huIF).1,
              fun hm ↦ (Finset.mem_insert.mp hm).elim huh (Finset.mem_sdiff.mp huIF).2⟩,
              by dsimp only [R']; omega⟩
        have hRem_ne : ∀ Y, Y ≠ Yh → (I' \ F') ∩ projClass G X Y = (I' \ F) ∩ projClass G X Y :=
          fun Y hne ↦ sdiff_insert_inter_of_notMem (hnot_proj hne hhCYh)
        have hYh_inter : Yh ∩ R = {v} := by rw [← hfilt_eq Yh h hhCYh, hv_eq]
        have hYh_inter' : Yh ∩ R' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          obtain ⟨hzY, hzR'⟩ := Finset.mem_inter.mp hz
          exact (Finset.mem_erase.mp hzR').1 (Finset.mem_singleton.mp
            (hYh_inter ▸ Finset.mem_inter.mpr ⟨hzY, Finset.mem_of_mem_erase hzR'⟩))
        have hPhi_le : ∑ Y ∈ twoClassKeys G X, (((I' \ F) ∩ projClass G X Y).card - (Y ∩ R).card) ≤
            ∑ Y ∈ twoClassKeys G X, (((I' \ F') ∩ projClass G X Y).card - (Y ∩ R').card) :=
          Finset.sum_le_sum fun Y _ ↦ by
            by_cases hYYh : Y = Yh
            · subst hYYh
              rw [sdiff_insert_inter_erase,
                Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hhIF, hhCYh⟩),
                hYh_inter, hYh_inter', Finset.card_singleton, Finset.card_empty, Nat.sub_zero]
            · rw [hRem_ne Y hYYh]
              exact Nat.sub_le_sub_left (Finset.card_le_card
                (Finset.inter_subset_inter_left (Finset.erase_subset v R))) _
        have hne_Yh : ∀ Y, Y ⊆ R' → Y ≠ Yh := fun Y hYR' e ↦ by
          subst e
          have hvY : v ∈ Yh := (Finset.mem_inter.mp (hYh_inter ▸ Finset.mem_singleton_self v)).1
          exact (Finset.mem_erase.mp (hYR' hvY)).1 rfl
        have hSmall_sub : (twoClassKeys G X).filter
            (fun Y ↦ Y ⊆ R' ∧ ((I' \ F') ∩ projClass G X Y).card = 1) ⊆ SmallL := fun Y hY ↦ by
          obtain ⟨hY2, hYR', h1⟩ := Finset.mem_filter.mp hY
          rw [hRem_ne Y (hne_Yh Y hYR')] at h1
          exact Finset.mem_filter.mpr ⟨hY2, hYR'.trans (Finset.erase_subset v R), h1⟩
        have hBig_sub : (twoClassKeys G X).filter
            (fun Y ↦ Y ⊆ R' ∧ 2 ≤ ((I' \ F') ∩ projClass G X Y).card) ⊆ BigL := fun Y hY ↦ by
          obtain ⟨hY2, hYR', h2⟩ := Finset.mem_filter.mp hY
          rw [hRem_ne Y (hne_Yh Y hYR')] at h2
          exact Finset.mem_filter.mpr ⟨hY2, hYR'.trans (Finset.erase_subset v R), h2⟩
        exact isGreedy_step_RF hRF hdisj hFI' hvR hhI' hhF
          (ih (n - 1) (by omega) R' F' (by rw [Finset.card_erase_of_mem hvR, hRn])
            ((Finset.erase_subset v R).trans hRX) (Finset.insert_subset hhI' hFI') hRF' (by omega)
            ((Finset.card_le_card hSmall_sub).trans (hSmall'.trans hPhi_le))
            (fun hne ↦ (hBig' (hne.mono hBig_sub)).trans (Finset.card_le_card hFree_sub)))
      · by_cases hBigNe : BigL.Nonempty
        · obtain ⟨Y, hY⟩ := hBigNe
          obtain ⟨hY2, hYR, hYcard2⟩ := Finset.mem_filter.mp hY
          obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega :
            1 < ((I' \ F) ∩ projClass G X Y).card)
          obtain ⟨hu₁IF, hu₁C⟩ := Finset.mem_inter.mp hu₁
          obtain ⟨hu₂IF, hu₂C⟩ := Finset.mem_inter.mp hu₂
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < Free.card by have := hBig' ⟨Y, hY⟩; omega)
          obtain ⟨hwIF, hw0⟩ := Finset.mem_filter.mp hw
          obtain ⟨hYw2, hwCYw⟩ := hxNbr_key w (Finset.mem_sdiff.mp hwIF).1
          let Yw := xNbr G X w
          have hYw_inter : Yw ∩ R = ∅ := by
            rw [← hfilt_eq Yw w hwCYw]; exact Finset.card_eq_zero.mp hw0
          have hYwneY : Yw ≠ Y := fun e ↦ by
            have hc := (mem_twoClassKeys_iff.mp hY2).2.1
            rw [e, Finset.inter_eq_left.mpr hYR] at hYw_inter; rw [hYw_inter] at hc; simp at hc
          obtain ⟨R₂, hR₂sub, hR₂card, hYdisj, hF₂sub, hsdiff2, hRF₂, hstep⟩ :=
            unlock_class_step_RF hI'C2 hI'ind hRX hFI' hRF hY2 hYR hu₁IF hu₁C hwIF hw0
          let F₂ := insert u₁ (insert w F)
          have hRem2_ne : ∀ Y', Y' ≠ Y → Y' ≠ Yw →
              (I' \ F₂) ∩ projClass G X Y' = (I' \ F) ∩ projClass G X Y' := fun Y' h1 h2 ↦ by
            rw [sdiff_insert_inter_of_notMem (hnot_proj h1 hu₁C),
              sdiff_insert_inter_of_notMem (hnot_proj h2 hwCYw)]
          have hkeep2 : ∀ Y' ∈ twoClassKeys G X, Y' ⊆ R₂ →
              (I' \ F₂) ∩ projClass G X Y' = (I' \ F) ∩ projClass G X Y' := fun Y' hY' hY'R₂ ↦ by
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [(mem_twoClassKeys_iff.mp hY').2.1]; omega)
            refine hRem2_ne Y' (fun e ↦ Finset.disjoint_left.mp hYdisj (e ▸ hc) (hY'R₂ hc))
              (fun e ↦ by
                have : c ∈ Yw ∩ R := Finset.mem_inter.mpr ⟨e ▸ hc, hR₂sub (hY'R₂ hc)⟩
                rw [hYw_inter] at this; exact Finset.notMem_empty c this)
          have hu2_in : u₂ ∈ (I' \ F₂).filter (fun z ↦ (R₂.filter (G.Adj z)).card = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu₂IF).1, fun hm ↦
              (Finset.mem_insert.mp hm).elim (fun h1 ↦ hu12 h1.symm)
                (fun hm' ↦ (Finset.mem_insert.mp hm').elim
                  (fun h2 ↦ hnot_proj hYwneY.symm hwCYw (h2 ▸ hu₂C))
                  (Finset.mem_sdiff.mp hu₂IF).2)⟩, by
              rw [filter_adj_eq_inter_xNbr (hR₂sub.trans hRX), (mem_projClass_iff.mp hu₂C).2,
                Finset.inter_comm, Finset.disjoint_iff_inter_eq_empty.mp hYdisj]; simp⟩
          have hPhi_le : ∑ Y' ∈ twoClassKeys G X,
                (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card) ≤
              ∑ Y' ∈ twoClassKeys G X,
                (((I' \ F₂) ∩ projClass G X Y').card - (Y' ∩ R₂).card) := by
            have hYw_in_er : Yw ∈ (twoClassKeys G X).erase Y := Finset.mem_erase.mpr ⟨hYwneY, hYw2⟩
            rw [← Finset.add_sum_erase _ _ hY2, ← Finset.add_sum_erase _ _ hYw_in_er]
            rw [← Finset.add_sum_erase _ _ hY2, ← Finset.add_sum_erase _ _ hYw_in_er]
            have hrest : ∑ Y' ∈ ((twoClassKeys G X).erase Y).erase Yw,
                  (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card) ≤
                ∑ Y' ∈ ((twoClassKeys G X).erase Y).erase Yw,
                  (((I' \ F₂) ∩ projClass G X Y').card - (Y' ∩ R₂).card) :=
              Finset.sum_le_sum fun Y' hY' ↦ by
                obtain ⟨h1, h2'⟩ := Finset.mem_erase.mp hY'
                rw [hRem2_ne Y' (Finset.mem_erase.mp h2').1 h1]
                exact Nat.sub_le_sub_left (Finset.card_le_card
                  (Finset.inter_subset_inter_left hR₂sub)) _
            have hRemY2 : (I' \ F₂) ∩ projClass G X Y = ((I' \ F) ∩ projClass G X Y).erase u₁ := by
              rw [sdiff_insert_inter_erase,
                sdiff_insert_inter_of_notMem (hnot_proj hYwneY.symm hwCYw)]
            have hRemYw2 : (I' \ F₂) ∩ projClass G X Yw =
                ((I' \ F) ∩ projClass G X Yw).erase w := by
              rw [sdiff_insert_inter_of_notMem (hnot_proj hYwneY hu₁C), sdiff_insert_inter_erase]
            have hY_R : (Y ∩ R).card = 2 := by
              rw [Finset.inter_eq_left.mpr hYR]; exact (mem_twoClassKeys_iff.mp hY2).2.1
            have hY_R2 : (Y ∩ R₂).card = 0 := by
              rw [Finset.disjoint_iff_inter_eq_empty.mp hYdisj]; simp
            have hYw_R2 : (Yw ∩ R₂).card = 0 := by
              have hsub := Finset.inter_subset_inter_left (s := Yw) hR₂sub
              rw [hYw_inter, Finset.subset_empty] at hsub; rw [hsub]; simp
            have hw_in : w ∈ (I' \ F) ∩ projClass G X Yw := Finset.mem_inter.mpr ⟨hwIF, hwCYw⟩
            have hw_pos : 1 ≤ ((I' \ F) ∩ projClass G X Yw).card := Finset.card_pos.mpr ⟨w, hw_in⟩
            rw [hRemY2, Finset.card_erase_of_mem hu₁, hRemYw2, Finset.card_erase_of_mem hw_in,
              hY_R, hY_R2, hYw_inter, Finset.card_empty, hYw_R2]; omega
          have hSmall2 : (twoClassKeys G X).filter
              (fun Y' ↦ Y' ⊆ R₂ ∧ ((I' \ F₂) ∩ projClass G X Y').card = 1) ⊆ SmallL :=
            fun Y' hY' ↦ by
              obtain ⟨hY'2, hY'R₂, h1⟩ := Finset.mem_filter.mp hY'
              rw [hkeep2 Y' hY'2 hY'R₂] at h1
              exact Finset.mem_filter.mpr ⟨hY'2, hY'R₂.trans hR₂sub, h1⟩
          exact hstep (ih R₂.card (by omega) R₂ F₂ rfl (hR₂sub.trans hRX) hF₂sub hRF₂
            (by dsimp only [F₂]; omega)
            ((Finset.card_le_card hSmall2).trans (hSmall'.trans hPhi_le))
            (fun _ ↦ Finset.card_pos.mpr ⟨u₂, hu2_in⟩))
        · by_cases hSmallNe : SmallL.Nonempty
          · obtain ⟨Y, hY⟩ := hSmallNe
            obtain ⟨hY2, hYR, hYcard1⟩ := Finset.mem_filter.mp hY
            obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hYcard1
            obtain ⟨hsIF, hsC⟩ := Finset.mem_inter.mp (hs_eq ▸ Finset.mem_singleton_self s)
            have hPhi_le_Free :
                ∑ Y' ∈ twoClassKeys G X, (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card) ≤
                  Free.card := by
              let Z0 := (twoClassKeys G X).filter (fun Y' ↦ (Y' ∩ R).card = 0)
              have hzero : ∀ Y' ∈ twoClassKeys G X, Y' ∉ Z0 →
                  ((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card = 0 := fun Y' hY' hnot ↦ by
                have hpos : 0 < (Y' ∩ R).card := by
                  have : (Y' ∩ R).card ≠ 0 := fun h0 ↦ hnot (Finset.mem_filter.mpr ⟨hY', h0⟩)
                  omega
                by_cases h1 : (Y' ∩ R).card = 1
                · suffices ((I' \ F) ∩ projClass G X Y').card = 0 by omega
                  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
                    fun z hz ↦ ?_)
                  obtain ⟨hzIF, hzC⟩ := Finset.mem_inter.mp hz
                  exact hHalf ⟨z, Finset.mem_filter.mpr ⟨hzIF, by rw [hfilt_eq Y' z hzC, h1]⟩⟩
                · have hY'sub : Y' ⊆ R := by
                    have hc := (mem_twoClassKeys_iff.mp hY').2.1
                    have heq : Y' ∩ R = Y' :=
                      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
                    exact heq ▸ Finset.inter_subset_right
                  have hlt2 : ((I' \ F) ∩ projClass G X Y').card < 2 := by
                    by_contra hge2; push Not at hge2
                    exact hBigNe ⟨Y', Finset.mem_filter.mpr ⟨hY', hY'sub, hge2⟩⟩
                  omega
              have hsum_eq : ∑ Y' ∈ twoClassKeys G X,
                    (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card) =
                  ∑ Y' ∈ Z0, ((I' \ F) ∩ projClass G X Y').card := by
                rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
                exact Finset.sum_congr rfl fun Y' hY' ↦ by
                  rw [(Finset.mem_filter.mp hY').2, Nat.sub_zero]
              rw [hsum_eq, ← Finset.card_biUnion (fun _ _ _ _ h ↦ (disjoint_projClass h).mono
                Finset.inter_subset_right Finset.inter_subset_right)]
              refine Finset.card_le_card fun z hz ↦ ?_
              obtain ⟨Y', hY'Z0, hzY'⟩ := Finset.mem_biUnion.mp hz
              obtain ⟨hzIF, hzC⟩ := Finset.mem_inter.mp hzY'
              exact Finset.mem_filter.mpr ⟨hzIF, by
                rw [hfilt_eq Y' z hzC, (Finset.mem_filter.mp hY'Z0).2]⟩
            have hSpos : 1 ≤ SmallL.card := Finset.card_pos.mpr ⟨Y, hY⟩
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < Free.card by omega)
            obtain ⟨hwIF, hw0⟩ := Finset.mem_filter.mp hw
            obtain ⟨hYw2, hwCYw⟩ := hxNbr_key w (Finset.mem_sdiff.mp hwIF).1
            let Yw := xNbr G X w
            have hYw_inter : Yw ∩ R = ∅ := by
              rw [← hfilt_eq Yw w hwCYw]; exact Finset.card_eq_zero.mp hw0
            have hYwneY : Yw ≠ Y := fun e ↦ by
              have hc := (mem_twoClassKeys_iff.mp hY2).2.1
              rw [e, Finset.inter_eq_left.mpr hYR] at hYw_inter; rw [hYw_inter] at hc; simp at hc
            obtain ⟨R₂, hR₂sub, hR₂card, hYdisj, hF₂sub, hsdiff2, hRF₂, hstep⟩ :=
              unlock_class_step_RF hI'C2 hI'ind hRX hFI' hRF hY2 hYR hsIF hsC hwIF hw0
            let F₂ := insert s (insert w F)
            have hRem2_ne : ∀ Y', Y' ≠ Y → Y' ≠ Yw →
                (I' \ F₂) ∩ projClass G X Y' = (I' \ F) ∩ projClass G X Y' := fun Y' h1 h2 ↦ by
              rw [sdiff_insert_inter_of_notMem (hnot_proj h1 hsC),
                sdiff_insert_inter_of_notMem (hnot_proj h2 hwCYw)]
            have hkeep2 : ∀ Y' ∈ twoClassKeys G X, Y' ⊆ R₂ →
                Y' ≠ Y ∧ (I' \ F₂) ∩ projClass G X Y' = (I' \ F) ∩ projClass G X Y' :=
              fun Y' hY' hY'R₂ ↦ by
                obtain ⟨c, hc⟩ := Finset.card_pos.mp
                  (by rw [(mem_twoClassKeys_iff.mp hY').2.1]; omega)
                have hneY : Y' ≠ Y := fun e ↦ Finset.disjoint_left.mp hYdisj (e ▸ hc) (hY'R₂ hc)
                refine ⟨hneY, hRem2_ne Y' hneY fun e ↦ ?_⟩
                have : c ∈ Yw ∩ R := Finset.mem_inter.mpr ⟨e ▸ hc, hR₂sub (hY'R₂ hc)⟩
                rw [hYw_inter] at this; exact Finset.notMem_empty c this
            have hPhi_sub : (∑ Y' ∈ twoClassKeys G X,
                  (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card)) - 1 ≤
                ∑ Y' ∈ twoClassKeys G X,
                  (((I' \ F₂) ∩ projClass G X Y').card - (Y' ∩ R₂).card) := by
              rw [← Finset.add_sum_erase _ _ hYw2, ← Finset.add_sum_erase _ _ hYw2]
              have hrest : ∑ Y' ∈ (twoClassKeys G X).erase Yw,
                    (((I' \ F) ∩ projClass G X Y').card - (Y' ∩ R).card) ≤
                  ∑ Y' ∈ (twoClassKeys G X).erase Yw,
                    (((I' \ F₂) ∩ projClass G X Y').card - (Y' ∩ R₂).card) :=
                Finset.sum_le_sum fun Y' hY' ↦ by
                  by_cases hY'Y : Y' = Y
                  · subst Y'
                    have : (Y ∩ R).card = 2 := by
                      rw [Finset.inter_eq_left.mpr hYR]; exact (mem_twoClassKeys_iff.mp hY2).2.1
                    rw [hYcard1, this]; simp
                  · rw [hRem2_ne Y' hY'Y (Finset.mem_erase.mp hY').1]
                    exact Nat.sub_le_sub_left (Finset.card_le_card
                      (Finset.inter_subset_inter_left hR₂sub)) _
              have hRemYw2 : (I' \ F₂) ∩ projClass G X Yw =
                  ((I' \ F) ∩ projClass G X Yw).erase w := by
                rw [sdiff_insert_inter_of_notMem (hnot_proj hYwneY hsC), sdiff_insert_inter_erase]
              have hYw_R2 : (Yw ∩ R₂).card = 0 := by
                have hsub := Finset.inter_subset_inter_left (s := Yw) hR₂sub
                rw [hYw_inter, Finset.subset_empty] at hsub; rw [hsub]; simp
              have hw_in : w ∈ (I' \ F) ∩ projClass G X Yw := Finset.mem_inter.mpr ⟨hwIF, hwCYw⟩
              dsimp only [Yw] at hrest hRemYw2 hYw_inter hYw_R2 hw_in
              rw [hRemYw2, Finset.card_erase_of_mem hw_in, hYw_inter, Finset.card_empty, hYw_R2]
              omega
            have hSmall2 : (twoClassKeys G X).filter
                (fun Y' ↦ Y' ⊆ R₂ ∧ ((I' \ F₂) ∩ projClass G X Y').card = 1) ⊆
                  SmallL.erase Y := fun Y' hY' ↦ by
              obtain ⟨hY'2, hY'R₂, h1⟩ := Finset.mem_filter.mp hY'
              obtain ⟨hneY, hke⟩ := hkeep2 Y' hY'2 hY'R₂; rw [hke] at h1
              exact Finset.mem_erase.mpr ⟨hneY,
                Finset.mem_filter.mpr ⟨hY'2, hY'R₂.trans hR₂sub, h1⟩⟩
            have hS2le := Finset.card_le_card hSmall2; rw [Finset.card_erase_of_mem hY] at hS2le
            have hBig2_empty : ¬ ((twoClassKeys G X).filter
                (fun Y' ↦ Y' ⊆ R₂ ∧ 2 ≤ ((I' \ F₂) ∩ projClass G X Y').card)).Nonempty := by
              rintro ⟨Y', hY'⟩; obtain ⟨hY'2, hY'R₂, h2⟩ := Finset.mem_filter.mp hY'
              rw [(hkeep2 Y' hY'2 hY'R₂).2] at h2
              exact hBigNe ⟨Y', Finset.mem_filter.mpr ⟨hY'2, hY'R₂.trans hR₂sub, h2⟩⟩
            exact hstep (ih R₂.card (by omega) R₂ F₂ rfl (hR₂sub.trans hRX) hF₂sub hRF₂
              (by dsimp only [F₂]; omega) (by omega) (fun hne ↦ (hBig2_empty hne).elim))
          · refine isGreedy_of_card_nbrs_le_one hRF hI'ind ?_ fun w hwI' ↦ ?_
            · have := Finset.card_union_of_disjoint (hdisj.mono_right hFI')
              have := Finset.card_sdiff_add_card_eq_card hFI'; omega
            · by_cases hwF : w ∈ F
              · suffices ((R ∪ F).filter (G.Adj w)).card = 0 by omega
                refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
                obtain ⟨huRF, hwu⟩ := Finset.mem_filter.mp hu
                exact hRF (Finset.mem_union_right _ hwF) huRF hwu.ne hwu
              · have hfilt_u : (R ∪ F).filter (G.Adj w) = R.filter (G.Adj w) := by
                  ext u; simp only [Finset.mem_filter, Finset.mem_union]
                  exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨hu.resolve_right fun huF ↦
                    hI'ind hwI' (hFI' huF) hadj.ne hadj, hadj⟩,
                    fun ⟨huR, hadj⟩ ↦ ⟨Or.inl huR, hadj⟩⟩
                rw [hfilt_u]; by_contra hgt; push Not at hgt
                have hYeq : R.filter (G.Adj w) = xNbr G X w := by
                  rw [filter_adj_eq_inter_xNbr hRX]
                  exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                    (by rw [(mem_classC2_iff.mp (hI'C2 hwI')).2, ← filter_adj_eq_inter_xNbr hRX]
                        omega)
                have hYR : xNbr G X w ⊆ R := hYeq ▸ Finset.filter_subset _ _
                have hpos : 1 ≤ ((I' \ F) ∩ projClass G X (xNbr G X w)).card :=
                  Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwI', hwF⟩,
                    (hxNbr_key w hwI').2⟩⟩
                by_cases h1 : ((I' \ F) ∩ projClass G X (xNbr G X w)).card = 1
                · exact hSmallNe ⟨xNbr G X w, Finset.mem_filter.mpr ⟨(hxNbr_key w hwI').1, hYR, h1⟩⟩
                · exact hBigNe ⟨xNbr G X w,
                    Finset.mem_filter.mpr ⟨(hxNbr_key w hwI').1, hYR, by omega⟩⟩

/-- Selects a maximal subfamily `Ms ⊆ Ms₀` of non-empty classes whose union with `S₀` has size at
most `k`, plus an optional partial subset `T` from a single remaining class `Y_last ∈ Ms₀ \ Ms` to
hit cardinality `k` exactly. -/
private lemma exists_maximal_big_classes {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_0 S₀ : Finset V} {Ms₀ : Finset (Finset V)} {k : ℕ}
    (hS0_disj : Disjoint S₀ (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)))
    (hpos : ∀ Y ∈ Ms₀, 0 < (I_0 ∩ projClass G X Y).card)
    (hlo : S₀.card ≤ k)
    (hhi : k ≤ S₀.card + (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)).card) :
    ∃ Ms ⊆ Ms₀, ∃ T ⊆ I_0,
      Disjoint (S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)) T ∧
      (S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) ∪ T).card = k ∧
      (T = ∅ ∨ ∃ Y_last ∈ Ms₀ \ Ms, T ⊆ I_0 ∩ projClass G X Y_last) := by
  let U : Finset (Finset V) → Finset V := fun M ↦ M.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)
  let Valid := Ms₀.powerset.filter (fun M ↦ S₀.card + (U M).card ≤ k)
  obtain ⟨Ms, hMs_mem, hMs_max⟩ := Finset.exists_max_image Valid (fun M ↦ (U M).card)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Ms₀, by simp [U, hlo]⟩⟩
  obtain ⟨hMs_pow, hMs_le⟩ := Finset.mem_filter.mp hMs_mem
  have hMs_sub : Ms ⊆ Ms₀ := Finset.mem_powerset.mp hMs_pow
  have hbase_card : (S₀ ∪ U Ms).card = S₀.card + (U Ms).card :=
    Finset.card_union_of_disjoint (hS0_disj.mono_right
      (Finset.biUnion_subset_biUnion_of_subset_left _ hMs_sub))
  by_cases heq : S₀.card + (U Ms).card = k
  · exact ⟨Ms, hMs_sub, ∅, Finset.empty_subset I_0, Finset.disjoint_empty_right _,
      by rw [Finset.union_empty]; exact hbase_card.trans heq, Or.inl rfl⟩
  · have hlt : S₀.card + (U Ms).card < k := by omega
    have hdiff_ne : (Ms₀ \ Ms).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      rw [Finset.Subset.antisymm hMs_sub hempty] at hlt; dsimp only [U] at hlt; omega
    obtain ⟨Y_last, hYlast⟩ := hdiff_ne
    obtain ⟨hYlast_Ms₀, hYlast_notMs⟩ := Finset.mem_sdiff.mp hYlast
    have hdisj_Y : Disjoint (U Ms) (I_0 ∩ projClass G X Y_last) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        obtain ⟨Y', hY'Ms, hz1'⟩ := Finset.mem_biUnion.mp hz1
        exact Finset.disjoint_left.mp
          (disjoint_projClass (fun h : Y' = Y_last ↦ hYlast_notMs (h ▸ hY'Ms)))
          (Finset.mem_inter.mp hz1').2 (Finset.mem_inter.mp hz2).2
    have hU_ins_card : (U (insert Y_last Ms)).card =
        (I_0 ∩ projClass G X Y_last).card + (U Ms).card := by
      rw [show U (insert Y_last Ms) = (I_0 ∩ projClass G X Y_last) ∪ U Ms by
        simp [U, Finset.biUnion_insert], Finset.card_union_of_disjoint hdisj_Y.symm]
    have hgt : k < S₀.card + (U (insert Y_last Ms)).card := by
      by_contra hle; push Not at hle
      have hmax := hMs_max (insert Y_last Ms) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hYlast_Ms₀ hMs_sub), hle⟩)
      have := hpos Y_last hYlast_Ms₀; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show k - (S₀.card + (U Ms).card) ≤ (I_0 ∩ projClass G X Y_last).card by omega)
    have hdisj_T : Disjoint (S₀ ∪ U Ms) T := (Finset.disjoint_union_left.mpr
      ⟨hS0_disj.mono_right (Finset.subset_biUnion_of_mem _ hYlast_Ms₀), hdisj_Y⟩).mono_right hTsub
    exact ⟨Ms, hMs_sub, T, hTsub.trans Finset.inter_subset_left, hdisj_T,
      by rw [Finset.card_union_of_disjoint hdisj_T, hbase_card, hTcard]; omega,
      Or.inr ⟨Y_last, hYlast, hTsub⟩⟩

private lemma isIndepSet_activate_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I' Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V)) (hI' : G.IsIndepSet (I' : Set V))
    (hYeq : Y = {j₁, j₂}) (hi₁I' : i₁ ∈ I') (hi₂I' : i₂ ∈ I')
    (hi₁C : i₁ ∈ projClass G X Y) (hi₂C : i₂ ∈ projClass G X Y) :
    G.IsIndepSet (((I_s.erase j₁).erase j₂ ∪ {i₁, i₂} : Finset V) : Set V) := by
  have hRsub : (I_s.erase j₁).erase j₂ ⊆ I_s :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hdisj : Disjoint Y ((I_s.erase j₁).erase j₂) := hYeq ▸ disjoint_pair_erase_erase I_s j₁ j₂
  exact isIndepSet_union_pair (hIs.mono (Finset.coe_subset.mpr hRsub))
    (not_adj_of_disjoint_projClass (hRsub.trans hIsX) hi₁C hdisj)
    (not_adj_of_disjoint_projClass (hRsub.trans hIsX) hi₂C hdisj)
    (fun hadj ↦ hI' hi₁I' hi₂I' hadj.ne hadj)

/-- Shared builder for `IsThreeClean G X I_s I'` when `I'` has at least `3` vertices in a locked
$2$-class `Y₀ ⊆ I_s` and the post-activation potential dominates the size-1 locked classes. -/
private lemma isThreeClean_of_three_in_class {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I' Y₀ : Finset V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hI'C2 : I' ⊆ classC2 G X) (hI'ind : G.IsIndepSet (I' : Set V))
    (hI'card : I_s.card ≤ I'.card) (hY02 : Y₀ ∈ twoClassKeys G X) (hY0Is : Y₀ ⊆ I_s)
    (h3 : 3 ≤ (I' ∩ projClass G X Y₀).card)
    (hPhi : ∀ F₀ ⊆ I' ∩ projClass G X Y₀, F₀.card = 2 →
      1 ≤ ∑ Y ∈ twoClassKeys G X,
        (((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ (I_s \ Y₀)).card) →
      ((twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ I_s \ Y₀ ∧ ((I' \ F₀) ∩ projClass G X Y).card = 1)).card ≤
          ∑ Y ∈ twoClassKeys G X,
            (((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ (I_s \ Y₀)).card)) :
    IsThreeClean G X I_s I' := by
  obtain ⟨j₁, j₂, hj12, hY0eq⟩ := Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hY02).2.1
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, hi12, hi31, hi32⟩ := exists_three_mem h3
  obtain ⟨hi₁I', hi₁C⟩ := Finset.mem_inter.mp hi₁
  obtain ⟨hi₂I', hi₂C⟩ := Finset.mem_inter.mp hi₂
  obtain ⟨hi₃I', hi₃C⟩ := Finset.mem_inter.mp hi₃
  let R₀ := (I_s.erase j₁).erase j₂; let F₀ : Finset V := {i₁, i₂}
  have hR0eq : R₀ = I_s \ Y₀ := by
    ext z; rw [hY0eq]; simp only [R₀, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hR0sub : R₀ ⊆ I_s := hR0eq ▸ Finset.sdiff_subset
  have hF0sub_inter : F₀ ⊆ I' ∩ projClass G X Y₀ :=
    Finset.insert_subset hi₁ (Finset.singleton_subset_iff.mpr hi₂)
  have hF0sub : F₀ ⊆ I' := hF0sub_inter.trans Finset.inter_subset_left
  have hF0card : F₀.card = 2 := Finset.card_pair hi12
  have hY0_R0 : Y₀ ∩ R₀ = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (hY0eq ▸ disjoint_pair_erase_erase I_s j₁ j₂)
  have hi₃_notF0 : i₃ ∉ F₀ := by simp [F₀, hi31, hi32]
  have hi₃_free : i₃ ∈ (I' \ F₀).filter (fun w ↦ (R₀.filter (G.Adj w)).card = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi₃I', hi₃_notF0⟩, by
      rw [filter_adj_eq_inter_xNbr (hR0sub.trans hIsX), (mem_projClass_iff.mp hi₃C).2,
        Finset.inter_comm, hY0_R0]; simp⟩
  have hPhi1 : 1 ≤ ∑ Y ∈ twoClassKeys G X, (((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ R₀).card) :=
    (show 1 ≤ ((I' \ F₀) ∩ projClass G X Y₀).card - (Y₀ ∩ R₀).card by
      rw [hY0_R0, Finset.card_empty, Nat.sub_zero]
      exact Finset.card_pos.mpr ⟨i₃, Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hi₃I', hi₃_notF0⟩, hi₃C⟩⟩).trans
      (Finset.single_le_sum (f := fun Y ↦ ((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ R₀).card)
        (fun _ _ ↦ Nat.zero_le _) hY02)
  have hR0card : R₀.card + 2 = I_s.card := by
    rw [hR0eq]; have := Finset.card_sdiff_add_card_eq_card hY0Is
    have := (mem_twoClassKeys_iff.mp hY02).2.1; omega
  have hgr0 : IsGreedy G (R₀ ∪ F₀) I' :=
    isGreedy_of_potential hI'C2 hI'ind R₀.card R₀ F₀ rfl (hR0sub.trans hIsX) hF0sub
      (isIndepSet_activate_pair hIsX hIs hI'ind hY0eq hi₁I' hi₂I' hi₁C hi₂C)
      (by have := Finset.card_sdiff_add_card_eq_card hF0sub; omega)
      (by rw [hR0eq]; exact hPhi F₀ hF0sub_inter hF0card (hR0eq ▸ hPhi1))
      (fun _ ↦ Finset.card_pos.mpr ⟨i₃, hi₃_free⟩)
  exact isThreeClean_iff.mpr ⟨hI'ind, hI'C2, Y₀, hY02, j₁, j₂, i₁, i₂, i₃,
    isWeaklyGreedyWith_iff.mpr ⟨hIs, hI'ind, Finset.disjoint_left.mpr fun v hvIs hvI' ↦
      (mem_classC2_iff.mp (hI'C2 hvI')).1 (hIsX hvIs),
      hY0Is (hY0eq ▸ by simp), hY0Is (hY0eq ▸ by simp), hj12, hi₁I', hi₂I', hi12, hgr0⟩,
    hi₁C, hi₂C, hi₃C, hi₃I', hi31, hi32⟩

/-- Shared `SmallL.card ≤ 1` bound for a maximal big-class packing `I' = S₀ ∪ UMs ∪ T`. -/
private lemma card_smallL_le_one_of_maximal {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_0 S₀ R F T : Finset V} {Ms₀ Ms : Finset (Finset V)}
    (hMs_sub : Ms ⊆ Ms₀)
    (hS0_disj : Disjoint S₀ (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)))
    (hF_sub : F ⊆ S₀) (hMs_ge2 : ∀ Y ∈ Ms₀, 2 ≤ (I_0 ∩ projClass G X Y).card)
    (hS0_nl : ∀ z ∈ S₀ \ F, ∀ Y ∈ twoClassKeys G X, z ∈ projClass G X Y → ¬ Y ⊆ R)
    (hT_case : T = ∅ ∨ ∃ Y_last ∈ Ms₀ \ Ms, T ⊆ I_0 ∩ projClass G X Y_last) :
    ((twoClassKeys G X).filter (fun Y ↦ Y ⊆ R ∧
      (((S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) ∪ T) \ F) ∩
        projClass G X Y).card = 1)).card ≤ 1 := by
  let I' := S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) ∪ T
  have hmemT : ∀ Y ∈ (twoClassKeys G X).filter
      (fun Y ↦ Y ⊆ R ∧ ((I' \ F) ∩ projClass G X Y).card = 1),
      ∃ t ∈ T, t ∈ projClass G X Y := fun Y hY ↦ by
    obtain ⟨hY2, hYR, hY1⟩ := Finset.mem_filter.mp hY
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((I' \ F) ∩ projClass G X Y).card)
    obtain ⟨hzIF, hzC⟩ := Finset.mem_inter.mp hz
    obtain ⟨hzI', hznF⟩ := Finset.mem_sdiff.mp hzIF
    rcases Finset.mem_union.mp hzI' with hzSU | hzT
    · rcases Finset.mem_union.mp hzSU with hzS0 | hzUM
      · exact (hS0_nl z (Finset.mem_sdiff.mpr ⟨hzS0, hznF⟩) Y hY2 hzC hYR).elim
      · obtain ⟨Ym, hYm, hzm⟩ := Finset.mem_biUnion.mp hzUM
        have hYYm : Y = Ym := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_projClass hne) hzC (Finset.mem_inter.mp hzm).2
        rw [hYYm] at hY1
        have hsub2 : I_0 ∩ projClass G X Ym ⊆ (I' \ F) ∩ projClass G X Ym := fun u hu ↦
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Ym, hYm,
              hu⟩)),
             fun hm ↦ Finset.disjoint_left.mp hS0_disj (hF_sub hm)
              (Finset.mem_biUnion.mpr ⟨Ym, hMs_sub hYm, hu⟩)⟩, (Finset.mem_inter.mp hu).2⟩
        have := hMs_ge2 Ym (hMs_sub hYm); have := Finset.card_le_card hsub2; omega
    · exact ⟨z, hzT, hzC⟩
  rcases hT_case with hT0 | ⟨Y_last, _, hTsub⟩
  · suffices (twoClassKeys G X).filter
        (fun Y ↦ Y ⊆ R ∧ ((I' \ F) ∩ projClass G X Y).card = 1) = ∅ by
      dsimp only [I'] at this; rw [this, Finset.card_empty]; exact Nat.zero_le 1
    refine Finset.eq_empty_iff_forall_notMem.mpr fun Y hY ↦ ?_
    obtain ⟨t, ht, _⟩ := hmemT Y hY; rw [hT0] at ht; exact Finset.notMem_empty t ht
  · refine (Finset.card_le_card (t := {Y_last}) fun Y hY ↦ ?_).trans (by simp)
    obtain ⟨t, ht, htC⟩ := hmemT Y hY
    refine Finset.mem_singleton.mpr (by_contra fun hne ↦
      Finset.disjoint_left.mp (disjoint_projClass hne) htC (Finset.mem_inter.mp (hTsub ht)).2)

/-- One-sided construction for Lemma `\label{lem:condition}` (`k ≥ 3`): from an independent set
`I_0 ⊆ classC2 G X` with `2 * |I_0| ≥ 9 * k`, extracts a `k`-element clean subset `I' ⊆ I_0` for
`I_s` (and records `(I_0 ∩ goodClassC2 G X I_s).card < k` whenever `I'` is not `I_s`-greedy). -/
private lemma exists_clean_subset_of_indep {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I_0 : Finset V} {k : ℕ}
    (hk : 3 ≤ k) (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V)) (hIscard : I_s.card = k)
    (hI0C2 : I_0 ⊆ classC2 G X) (hI0ind : G.IsIndepSet (I_0 : Set V))
    (hI0card : 9 * k ≤ 2 * I_0.card) :
    ∃ I' ⊆ I_0, I'.card = k ∧ IsClean G X I_s I' ∧
      (¬ IsGreedy G I_s I' → (I_0 ∩ goodClassC2 G X I_s).card < k) := by
  by_cases hgood : k ≤ (I_0 ∩ goodClassC2 G X I_s).card
  · obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hgood
    have hI'I0 : I' ⊆ I_0 := hI'sub.trans Finset.inter_subset_left
    have hI'ind : G.IsIndepSet (I' : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI'I0)
    have hgr : IsGreedy G I_s I' := isGreedy_of_subset_goodClassC2 hIsX hIs hI'ind
      (hI'sub.trans Finset.inter_subset_right) (by omega)
    exact ⟨I', hI'I0, hI'card, isClean_iff.mpr (Or.inl ⟨hI'ind, hI'I0.trans hI0C2, hgr⟩),
      fun hn ↦ (hn hgr).elim⟩
  · push Not at hgood
    have hpart := card_inter_good_add_bad (I_s := I_s) hI0C2
    have hbad_card : 7 * k + 2 ≤ 2 * (I_0 ∩ badClassC2 G X I_s).card := by omega
    have hdisj_I0 : Disjoint I_s I_0 := Finset.disjoint_left.mpr fun v hvIs hvI0 ↦
      (mem_classC2_iff.mp (hI0C2 hvI0)).1 (hIsX hvIs)
    have hbad_sum : (I_0 ∩ badClassC2 G X I_s).card =
        ∑ Y ∈ badTwoClassKeys G X I_s, (I_0 ∩ projClass G X Y).card := by
      have heq : I_0 ∩ badClassC2 G X I_s =
          (badTwoClassKeys G X I_s).biUnion (fun Y ↦ I_0 ∩ projClass G X Y) := by
        ext v; simp only [badClassC2_def, Finset.mem_inter, Finset.mem_biUnion]; tauto
      rw [heq, Finset.card_biUnion (fun _ _ _ _ hne ↦ (disjoint_projClass hne).mono
        Finset.inter_subset_right Finset.inter_subset_right)]
    have hbad_to2 : ∀ Y ∈ badTwoClassKeys G X I_s, Y ∈ twoClassKeys G X ∧ Y ⊆ I_s := fun Y hY ↦ by
      obtain ⟨h1, hc, hne, hsub⟩ := mem_badTwoClassKeys_iff.mp hY
      exact ⟨mem_twoClassKeys_iff.mpr ⟨h1, hc, hne⟩, hsub⟩
    by_cases hk3 : k = 3
    · subst hk3
      have hbad_le3 : (badTwoClassKeys G X I_s).card ≤ 3 := by
        have hsub : badTwoClassKeys G X I_s ⊆ I_s.powersetCard 2 := fun Y hY ↦
          Finset.mem_powersetCard.mpr ⟨(mem_badTwoClassKeys_iff.mp hY).2.2.2,
            (mem_badTwoClassKeys_iff.mp hY).2.1⟩
        calc (badTwoClassKeys G X I_s).card ≤ (I_s.powersetCard 2).card := Finset.card_le_card hsub
          _ = I_s.card.choose 2 := Finset.card_powersetCard 2 I_s
          _ = 3 := by rw [hIscard]; decide
      have hex3 : ∃ Y₀ ∈ badTwoClassKeys G X I_s, 3 ≤ (I_0 ∩ projClass G X Y₀).card := by
        by_contra hall; push Not at hall
        have hsum_le : ∑ Y ∈ badTwoClassKeys G X I_s, (I_0 ∩ projClass G X Y).card ≤
            ∑ _Y ∈ badTwoClassKeys G X I_s, 2 :=
          Finset.sum_le_sum fun Y hY ↦ Nat.le_of_lt_succ (hall Y hY)
        simp only [Finset.sum_const, smul_eq_mul] at hsum_le; omega
      obtain ⟨Y₀, hY0bad, hY0ge3⟩ := hex3
      obtain ⟨hY02, hY0Is⟩ := hbad_to2 Y₀ hY0bad
      obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hY0ge3
      have hI'I0 : I' ⊆ I_0 := hI'sub.trans Finset.inter_subset_left
      have h3c := isThreeClean_of_three_in_class hIsX hIs (hI'I0.trans hI0C2)
        (hI0ind.mono (Finset.coe_subset.mpr hI'I0)) (by omega) hY02 hY0Is
        (by rw [Finset.inter_eq_left.mpr (hI'sub.trans Finset.inter_subset_right)]; omega)
        fun F₀ _ _ _ ↦ by
          have : (twoClassKeys G X).filter
              (fun Y ↦ Y ⊆ I_s \ Y₀ ∧ ((I' \ F₀) ∩ projClass G X Y).card = 1) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun Y hY ↦ by
              have h1 := Finset.card_le_card (Finset.mem_filter.mp hY).2.1
              have h2 := Finset.card_sdiff_add_card_eq_card hY0Is
              have := (mem_twoClassKeys_iff.mp (Finset.mem_filter.mp hY).1).2.1
              have := (mem_twoClassKeys_iff.mp hY02).2.1; omega
          rw [this, Finset.card_empty]; exact Nat.zero_le _
      exact ⟨I', hI'I0, hI'card, isClean_iff.mpr (Or.inr (isWeaklyClean_iff.mpr (Or.inl h3c))),
        fun _ ↦ hgood⟩
    · let B_big := (badTwoClassKeys G X I_s).filter (fun Y ↦ 2 ≤ (I_0 ∩ projClass G X Y).card)
      let ℓ := B_big.card
      have hB_ge2 : ∀ Y ∈ B_big, 2 ≤ (I_0 ∩ projClass G X Y).card := fun Y hY ↦
        (Finset.mem_filter.mp hY).2
      have hB_2 : ∀ Y ∈ B_big, Y ∈ twoClassKeys G X ∧ Y ⊆ I_s := fun Y hY ↦
        hbad_to2 Y (Finset.mem_filter.mp hY).1
      have hdisj_C : ∀ M : Finset (Finset V),
          Set.PairwiseDisjoint (M : Set (Finset V)) (fun Y ↦ I_0 ∩ projClass G X Y) :=
        fun _ _ _ _ _ hne ↦ (disjoint_projClass hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      by_cases h22 : k < 2 * ℓ
      · have hnot_pw : ¬ Set.PairwiseDisjoint (B_big : Set (Finset V)) id := fun hpw ↦ by
          have hsub : B_big.biUnion id ⊆ I_s := Finset.biUnion_subset.mpr fun Y hY ↦ (hB_2 Y hY).2
          have hsum2 : ∑ Y ∈ B_big, Y.card = 2 * ℓ := by
            calc ∑ Y ∈ B_big, Y.card = ∑ _Y ∈ B_big, 2 :=
                  Finset.sum_congr rfl fun Y hY ↦ (mem_twoClassKeys_iff.mp (hB_2 Y hY).1).2.1
              _ = 2 * ℓ := by simp [ℓ, mul_comm]
          have := Finset.card_le_card hsub; rw [Finset.card_biUnion hpw] at this
          dsimp only [id] at this; rw [hsum2] at this; omega
        unfold Set.PairwiseDisjoint Set.Pairwise at hnot_pw; push Not at hnot_pw
        obtain ⟨Y₁, hY₁B, Y₂, hY₂B, hneY, hndisj⟩ := hnot_pw
        obtain ⟨x, hxY₁, hxY₂⟩ := Finset.not_disjoint_iff.mp hndisj
        obtain ⟨hY₁2, hY₁Is⟩ := hB_2 Y₁ hY₁B; obtain ⟨hY₂2, hY₂Is⟩ := hB_2 Y₂ hY₂B
        have hpair_of : ∀ Y ∈ twoClassKeys G X, x ∈ Y → ∃ j, Y = {x, j} ∧ x ≠ j := fun Y hY hx ↦ by
          obtain ⟨u, v, huv, hYuv⟩ := Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hY).2.1
          rcases Finset.mem_insert.mp (hYuv ▸ hx) with rfl | hv
          · exact ⟨v, hYuv, huv⟩
          · exact ⟨u, by rw [Finset.mem_singleton.mp hv, Finset.pair_comm]; exact hYuv,
              by rw [Finset.mem_singleton.mp hv]; exact huv.symm⟩
        obtain ⟨j₁, hY₁eq, hxj1⟩ := hpair_of Y₁ hY₁2 hxY₁
        obtain ⟨j₂, hY₂eq, hxj2⟩ := hpair_of Y₂ hY₂2 hxY₂
        have hj12 : j₁ ≠ j₂ := fun e ↦ hneY (by rw [hY₁eq, hY₂eq, e])
        have hxIs : x ∈ I_s := hY₁Is hxY₁; have hj₁Is : j₁ ∈ I_s := hY₁Is (hY₁eq ▸ by simp)
        have hj₂Is : j₂ ∈ I_s := hY₂Is (hY₂eq ▸ by simp)
        obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by have := hB_ge2 Y₁ hY₁B; omega :
          1 < (I_0 ∩ projClass G X Y₁).card)
        obtain ⟨i₃, hi₃, i₄, hi₄, hi34⟩ := Finset.one_lt_card.mp (by have := hB_ge2 Y₂ hY₂B; omega :
          1 < (I_0 ∩ projClass G X Y₂).card)
        obtain ⟨hi₁I0, hi₁C⟩ := Finset.mem_inter.mp hi₁
        obtain ⟨hi₂I0, hi₂C⟩ := Finset.mem_inter.mp hi₂
        obtain ⟨hi₃I0, hi₃C⟩ := Finset.mem_inter.mp hi₃
        obtain ⟨hi₄I0, hi₄C⟩ := Finset.mem_inter.mp hi₄
        have hd12 : ∀ a ∈ projClass G X Y₁, ∀ b ∈ projClass G X Y₂, a ≠ b := fun a ha b hb e ↦
          Finset.disjoint_left.mp (disjoint_projClass hneY) ha (e ▸ hb)
        let S₀ : Finset V := {i₁, i₂, i₃, i₄}; let Ms₀ := (B_big.erase Y₁).erase Y₂
        have hS0card : S₀.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hi12, hd12 i₁ hi₁C i₃ hi₃C,
            hd12 i₁ hi₁C i₄ hi₄C]), Finset.card_insert_of_notMem (by simp [hd12 i₂ hi₂C i₃ hi₃C,
            hd12 i₂ hi₂C i₄ hi₄C]), Finset.card_pair hi34]
        have hS0_I0 : S₀ ⊆ I_0 := fun z hz ↦ by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exacts [hi₁I0, hi₂I0, hi₃I0, hi₄I0]
        have hS0_disj : Disjoint S₀ (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
            obtain ⟨Y, hYM, hzY⟩ := Finset.mem_biUnion.mp hz2
            have hY2' := (Finset.mem_erase.mp hYM).1
            have hY1' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hYM)).1
            have hzC := (Finset.mem_inter.mp hzY).2
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl | rfl | rfl
            · exact Finset.disjoint_left.mp (disjoint_projClass hY1') hzC hi₁C
            · exact Finset.disjoint_left.mp (disjoint_projClass hY1') hzC hi₂C
            · exact Finset.disjoint_left.mp (disjoint_projClass hY2') hzC hi₃C
            · exact Finset.disjoint_left.mp (disjoint_projClass hY2') hzC hi₄C
        have hMs0_card : Ms₀.card + 2 = ℓ := by
          dsimp only [Ms₀, ℓ]
          have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hneY.symm, hY₂B⟩)
          have h2 := Finset.card_erase_add_one hY₁B; omega
        have hhi : k ≤ S₀.card + (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)).card := by
          rw [Finset.card_biUnion (hdisj_C Ms₀)]
          have hge : 2 * Ms₀.card ≤ ∑ Y ∈ Ms₀, (I_0 ∩ projClass G X Y).card := by
            calc 2 * Ms₀.card = ∑ _Y ∈ Ms₀, 2 := by simp [mul_comm]
              _ ≤ ∑ Y ∈ Ms₀, (I_0 ∩ projClass G X Y).card := Finset.sum_le_sum fun Y hY ↦
                  hB_ge2 Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY))
          omega
        obtain ⟨Ms, hMs_sub, T, hT_I0, _, hI'card, hT_case⟩ := exists_maximal_big_classes hS0_disj
          (fun Y hY ↦ by
            have := hB_ge2 Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY)); omega)
          (by omega) hhi
        let I' := S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) ∪ T
        have hI'I0 : I' ⊆ I_0 := Finset.union_subset (Finset.union_subset hS0_I0
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)) hT_I0
        have hI'ind : G.IsIndepSet (I' : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI'I0)
        have hS0I' : S₀ ⊆ I' := Finset.subset_union_left.trans Finset.subset_union_left
        have hi₁I' : i₁ ∈ I' := hS0I' (by simp [S₀]); have hi₂I' : i₂ ∈ I' := hS0I' (by simp [S₀])
        have hi₃I' : i₃ ∈ I' := hS0I' (by simp [S₀]); have hi₄I' : i₄ ∈ I' := hS0I' (by simp [S₀])
        let R₀ := (I_s.erase x).erase j₁; let F₀ : Finset V := {i₁, i₂}
        let R₁ := R₀.erase j₂; let F₁ := insert i₃ F₀
        have hj₂R₀ : j₂ ∈ R₀ :=
          Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hxj2.symm, hj₂Is⟩⟩
        have hR1sub : R₁ ⊆ I_s := fun z hz ↦
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hY2_disj : Disjoint Y₂ R₁ := by
          rw [Finset.disjoint_left]; intro z hz; rw [hY₂eq] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [R₁, R₀]
        have hY2_R1 : Y₂ ∩ R₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hY2_disj
        have hRF0 := isIndepSet_activate_pair hIsX hIs hI'ind hY₁eq hi₁I' hi₂I' hi₁C hi₂C
        have hF0sub : F₀ ⊆ I' := Finset.insert_subset hi₁I' (Finset.singleton_subset_iff.mpr hi₂I')
        have hRF1 := isIndepSet_RF_step hRF0 hI'ind hF0sub hi₃I'
          (not_adj_of_disjoint_projClass (hR1sub.trans hIsX) hi₃C hY2_disj)
        have hR1card : R₁.card + 3 = k := by
          have h1 := Finset.card_erase_add_one hj₂R₀
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxj1.symm, hj₁Is⟩)
          have h3 := Finset.card_erase_add_one hxIs
          dsimp only [R₁, R₀] at h1 ⊢; omega
        have hF1sub : F₁ ⊆ I' := Finset.insert_subset hi₃I' hF0sub
        have hF1card : F₁.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [F₀, (hd12 i₁ hi₁C i₃ hi₃C).symm,
            (hd12 i₂ hi₂C i₃ hi₃C).symm]), Finset.card_pair hi12]
        have hi₄_notF1 : i₄ ∉ F₁ := by
          simp [F₁, F₀, hi34.symm, (hd12 i₁ hi₁C i₄ hi₄C).symm, (hd12 i₂ hi₂C i₄ hi₄C).symm]
        have hi₄_free : i₄ ∈ (I' \ F₁).filter (fun w ↦ (R₁.filter (G.Adj w)).card = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi₄I', hi₄_notF1⟩, by
            rw [filter_adj_eq_inter_xNbr (hR1sub.trans hIsX), (mem_projClass_iff.mp hi₄C).2,
              Finset.inter_comm, hY2_R1]; simp⟩
        have hPhi1 : 1 ≤ ∑ Y ∈ twoClassKeys G X,
            (((I' \ F₁) ∩ projClass G X Y).card - (Y ∩ R₁).card) :=
          (show 1 ≤ ((I' \ F₁) ∩ projClass G X Y₂).card - (Y₂ ∩ R₁).card by
            rw [hY2_R1, Finset.card_empty, Nat.sub_zero]
            exact Finset.card_pos.mpr ⟨i₄, Finset.mem_inter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hi₄I', hi₄_notF1⟩, hi₄C⟩⟩).trans
            (Finset.single_le_sum (f := fun Y ↦ ((I' \ F₁) ∩ projClass G X Y).card - (Y ∩ R₁).card)
              (fun _ _ ↦ Nat.zero_le _) hY₂2)
        have hSmall1 := card_smallL_le_one_of_maximal (R := R₁) (F := F₁) hMs_sub hS0_disj
          (fun z hz ↦ by simp only [F₁, F₀, Finset.mem_insert, Finset.mem_singleton] at hz
                         rcases hz with rfl | rfl | rfl <;> simp [S₀])
          (fun Y hY ↦ hB_ge2 Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY)))
          (fun z hz Y _ hzC hYR ↦ by
            obtain ⟨hzS0, hznF⟩ := Finset.mem_sdiff.mp hz
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS0
            rcases hzS0 with rfl | rfl | rfl | rfl
            · exact hznF (by simp [F₁, F₀])
            · exact hznF (by simp [F₁, F₀])
            · exact hznF (by simp [F₁, F₀])
            · have hYY2 : Y = Y₂ := by_contra fun hne ↦
                Finset.disjoint_left.mp (disjoint_projClass hne) hzC hi₄C
              exact Finset.disjoint_left.mp hY2_disj hxY₂ (hYR (hYY2.symm ▸ hxY₂)))
          hT_case
        have hgr1 : IsGreedy G (R₁ ∪ F₁) I' := isGreedy_of_potential (hI'I0.trans hI0C2) hI'ind
          R₁.card R₁ F₁ rfl (hR1sub.trans hIsX) hF1sub hRF1
          (by have := Finset.card_sdiff_add_card_eq_card hF1sub; dsimp only [I'] at *; omega)
          (by dsimp only [I'] at hPhi1 ⊢; omega)
          (fun _ ↦ Finset.card_pos.mpr ⟨i₄, hi₄_free⟩)
        have hgr0 : IsGreedy G (R₀ ∪ F₀) I' := isGreedy_step_RF hRF0
          ((hdisj_I0.mono_left
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).mono_right hI'I0)
          hF0sub hj₂R₀ hi₃I'
          (by simp [F₀, (hd12 i₁ hi₁C i₃ hi₃C).symm, (hd12 i₂ hi₂C i₃ hi₃C).symm]) hgr1
        have h22c : IsTwoTwoClean G X I_s I' := isTwoTwoClean_iff.mpr
          ⟨hI'ind, hI'I0.trans hI0C2, Y₁, hY₁2, Y₂, hY₂2, hneY, ⟨x, hxY₁, hxY₂⟩,
            x, j₁, i₁, i₂, i₃, i₄, isWeaklyGreedyWith_iff.mpr ⟨hIs, hI'ind,
              hdisj_I0.mono_right hI'I0, hxIs, hj₁Is, hxj1, hi₁I', hi₂I', hi12, hgr0⟩,
            hi₁C, hi₂C, hi₃C, hi₄C, hi₃I', hi₄I', hi34⟩
        exact ⟨I', hI'I0, hI'card, isClean_iff.mpr (Or.inr (isWeaklyClean_iff.mpr (Or.inr h22c))),
          fun _ ↦ hgood⟩
      · push Not at h22
        let S_big := B_big.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)
        have hbad_le : (badTwoClassKeys G X I_s).card ≤ 3 * k := by
          rw [badTwoClassKeys_def, ← hIscard]; exact card_twoClassKeys_subset_le hG
        have hSbig_sum : S_big.card = ∑ Y ∈ B_big, (I_0 ∩ projClass G X Y).card :=
          Finset.card_biUnion (hdisj_C B_big)
        have hBsub_bad : B_big ⊆ badTwoClassKeys G X I_s := Finset.filter_subset _ _
        have hsmall_sum : ∑ Y ∈ badTwoClassKeys G X I_s \ B_big, (I_0 ∩ projClass G X Y).card ≤
            (badTwoClassKeys G X I_s).card - ℓ := by
          have hsd : (badTwoClassKeys G X I_s \ B_big).card =
            (badTwoClassKeys G X I_s).card - ℓ := by
            have := Finset.card_sdiff_add_card_eq_card hBsub_bad; dsimp only [ℓ]; omega
          calc ∑ Y ∈ badTwoClassKeys G X I_s \ B_big, (I_0 ∩ projClass G X Y).card
              ≤ ∑ _Y ∈ badTwoClassKeys G X I_s \ B_big, 1 := Finset.sum_le_sum fun Y hY ↦ by
                have hlt : ¬ 2 ≤ (I_0 ∩ projClass G X Y).card := fun h2 ↦
                  (Finset.mem_sdiff.mp hY).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hY).1,
                    h2⟩)
                omega
            _ = (badTwoClassKeys G X I_s).card - ℓ := by simp [hsd]
        have hsplit_bad : (I_0 ∩ badClassC2 G X I_s).card =
            S_big.card + ∑ Y ∈ badTwoClassKeys G X I_s \ B_big, (I_0 ∩ projClass G X Y).card := by
          rw [hbad_sum, hSbig_sum, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hBsub_bad]
        have hSbig_lb : k + 2 * ℓ + 2 ≤ 2 * S_big.card := by
          have := Finset.card_le_card hBsub_bad; omega
        have hex3 : ∃ Y₀ ∈ B_big, 3 ≤ (I_0 ∩ projClass G X Y₀).card := by
          by_contra hall; push Not at hall
          have hle2 : S_big.card ≤ 2 * ℓ := by
            rw [hSbig_sum]
            calc ∑ Y ∈ B_big, (I_0 ∩ projClass G X Y).card ≤ ∑ _Y ∈ B_big, 2 :=
                  Finset.sum_le_sum fun Y hY ↦ by have := hall Y hY; omega
              _ = 2 * ℓ := by simp [ℓ, mul_comm]
          omega
        obtain ⟨Y₀, hY0B, hY0ge3⟩ := hex3
        obtain ⟨hY02, hY0Is⟩ := hB_2 Y₀ hY0B
        by_cases hk_Sbig : k ≤ S_big.card
        · obtain ⟨S₀, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq
            (Nat.min_le_right k (I_0 ∩ projClass G X Y₀).card)
          let Ms₀ := B_big.erase Y₀
          have hS0_disj : Disjoint S₀ (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)) :=
            Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
              obtain ⟨Y, hYM, hzY⟩ := Finset.mem_biUnion.mp hz2
              exact Finset.disjoint_left.mp (disjoint_projClass (Finset.mem_erase.mp hYM).1)
                (Finset.mem_inter.mp hzY).2 (Finset.mem_inter.mp (hS0sub hz1)).2
          have hhi : k ≤ S₀.card + (Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y)).card := by
            by_cases hkY0 : k ≤ (I_0 ∩ projClass G X Y₀).card
            · omega
            · have hS0eq : S₀ = I_0 ∩ projClass G X Y₀ :=
                Finset.eq_of_subset_of_card_le hS0sub (by omega)
              have hUeq : S₀ ∪ Ms₀.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) = S_big := by
                rw [hS0eq]; dsimp only [S_big, Ms₀]
                rw [← Finset.biUnion_insert (s := B_big.erase Y₀) (a := Y₀)
                  (t := fun Y ↦ I_0 ∩ projClass G X Y), Finset.insert_erase hY0B]
              rw [← Finset.card_union_of_disjoint hS0_disj, hUeq]; exact hk_Sbig
          obtain ⟨Ms, hMs_sub, T, hT_I0, _, hI'card, hT_case⟩ := exists_maximal_big_classes hS0_disj
            (fun Y hY ↦ by have := hB_ge2 Y (Finset.mem_of_mem_erase hY); omega) (by omega) hhi
          let I' := S₀ ∪ Ms.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) ∪ T
          have hI'I0 : I' ⊆ I_0 := Finset.union_subset (Finset.union_subset
            (hS0sub.trans Finset.inter_subset_left)
            (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)) hT_I0
          have hI'Y0_eq : I' ∩ projClass G X Y₀ = S₀ := Finset.Subset.antisymm
            (fun z hz ↦ by
              obtain ⟨hzI', hzC⟩ := Finset.mem_inter.mp hz
              rcases Finset.mem_union.mp hzI' with hzSU | hzT
              · rcases Finset.mem_union.mp hzSU with hzS0 | hzUM
                · exact hzS0
                · obtain ⟨Y, hYM, hzY⟩ := Finset.mem_biUnion.mp hzUM
                  exact (Finset.disjoint_left.mp
                    (disjoint_projClass (Finset.mem_erase.mp (hMs_sub hYM)).1)
                    (Finset.mem_inter.mp hzY).2 hzC).elim
              · rcases hT_case with hT0 | ⟨Yl, hYl, hTsub⟩
                · rw [hT0] at hzT; exact (Finset.notMem_empty z hzT).elim
                · exact (Finset.disjoint_left.mp
                    (disjoint_projClass (Finset.mem_erase.mp (Finset.mem_sdiff.mp hYl).1).1)
                    (Finset.mem_inter.mp (hTsub hzT)).2 hzC).elim)
            (fun z hz ↦ Finset.mem_inter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hz),
                (Finset.mem_inter.mp (hS0sub hz)).2⟩)
          have h3c := isThreeClean_of_three_in_class hIsX hIs (hI'I0.trans hI0C2)
            (hI0ind.mono (Finset.coe_subset.mpr hI'I0)) (by dsimp only [I']; omega) hY02 hY0Is
            (by rw [hI'Y0_eq]; omega) fun F₀ hF0 _ hPhi1 ↦ by
              have hS1 := card_smallL_le_one_of_maximal (R := I_s \ Y₀) (F := F₀)
                hMs_sub hS0_disj (hI'Y0_eq ▸ hF0)
                (fun Y hY ↦ hB_ge2 Y (Finset.mem_of_mem_erase hY))
                (fun z hz Y _ hzC hYR ↦ by
                  have hYY0 : Y = Y₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
                    (disjoint_projClass hne) hzC (Finset.mem_inter.mp (hS0sub (Finset.mem_sdiff.mp
                      hz).1)).2
                  obtain ⟨c, hc⟩ := Finset.card_pos.mp
                    (by rw [(mem_twoClassKeys_iff.mp hY02).2.1]; omega)
                  exact (Finset.mem_sdiff.mp (hYR (hYY0 ▸ hc))).2 hc)
                hT_case
              dsimp only [I'] at hPhi1 ⊢; omega
          exact ⟨I', hI'I0, hI'card, isClean_iff.mpr (Or.inr (isWeaklyClean_iff.mpr (Or.inl h3c))),
            fun _ ↦ hgood⟩
        · push Not at hk_Sbig
          have hSbig_I0 : S_big ⊆ I_0 :=
            Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
            (show k - S_big.card ≤ (I_0 \ S_big).card by
              have := Finset.card_sdiff_add_card_eq_card hSbig_I0; omega)
          let I' := S_big ∪ T
          have hI'I0 : I' ⊆ I_0 := Finset.union_subset hSbig_I0 (hTsub.trans Finset.sdiff_subset)
          have hI'card : I'.card = k := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTsub),
              hTcard]; omega
          have hY0_I' : I_0 ∩ projClass G X Y₀ ⊆ I' ∩ projClass G X Y₀ := fun u hu ↦
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨Y₀, hY0B, hu⟩), (Finset.mem_inter.mp hu).2⟩
          have h3c := isThreeClean_of_three_in_class hIsX hIs (hI'I0.trans hI0C2)
            (hI0ind.mono (Finset.coe_subset.mpr hI'I0)) (by omega) hY02 hY0Is
            (hY0ge3.trans (Finset.card_le_card hY0_I')) fun F₀ hF0 hF0card _ ↦ by
              let R₀ := I_s \ Y₀
              have hsub_ne : ∀ Y ∈ B_big, Y ≠ Y₀ →
                  I_0 ∩ projClass G X Y ⊆ (I' \ F₀) ∩ projClass G X Y := fun Y hY hne u hu ↦
                Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Y, hY, hu⟩), fun hm ↦
                    Finset.disjoint_left.mp (disjoint_projClass hne)
                      (Finset.mem_inter.mp hu).2 (Finset.mem_inter.mp (hF0 hm)).2⟩,
                  (Finset.mem_inter.mp hu).2⟩
              have hSmall0_le : ((twoClassKeys G X).filter
                  (fun Y ↦ Y ⊆ R₀ ∧ ((I' \ F₀) ∩ projClass G X Y).card = 1)).card ≤ T.card := by
                let SL := (twoClassKeys G X).filter
                  (fun Y ↦ Y ⊆ R₀ ∧ ((I' \ F₀) ∩ projClass G X Y).card = 1)
                have hUsub : SL.biUnion (fun Y ↦ (I' \ F₀) ∩ projClass G X Y) ⊆ T := fun z hz ↦ by
                  obtain ⟨Y, hYSL, hzY⟩ := Finset.mem_biUnion.mp hz
                  obtain ⟨_, hYR0, hY1⟩ := Finset.mem_filter.mp hYSL
                  obtain ⟨hzIF0, hzC⟩ := Finset.mem_inter.mp hzY
                  refine (Finset.mem_union.mp (Finset.mem_sdiff.mp hzIF0).1).resolve_left
                    fun hzS ↦ ?_
                  obtain ⟨Yb, hYb, hzb⟩ := Finset.mem_biUnion.mp hzS
                  have hYYb : Y = Yb := by_contra fun hne ↦ Finset.disjoint_left.mp
                    (disjoint_projClass hne) hzC (Finset.mem_inter.mp hzb).2
                  subst hYYb
                  have hneY0 : Y ≠ Y₀ := fun e ↦ by
                    obtain ⟨c, hc⟩ := Finset.card_pos.mp
                      (by rw [(mem_twoClassKeys_iff.mp hY02).2.1]; omega)
                    exact (Finset.mem_sdiff.mp (hYR0 (e ▸ hc))).2 hc
                  have := hB_ge2 Y hYb; have := Finset.card_le_card (hsub_ne Y hYb hneY0); omega
                have hsum : (SL.biUnion (fun Y ↦ (I' \ F₀) ∩ projClass G X Y)).card = SL.card := by
                  rw [Finset.card_biUnion (fun _ _ _ _ h ↦ (disjoint_projClass h).mono
                    Finset.inter_subset_right Finset.inter_subset_right)]
                  calc ∑ Y ∈ SL, ((I' \ F₀) ∩ projClass G X Y).card = ∑ _Y ∈ SL, 1 :=
                        Finset.sum_congr rfl fun Y hY ↦ (Finset.mem_filter.mp hY).2.2
                    _ = SL.card := by simp
                exact hsum ▸ Finset.card_le_card hUsub
              have hsum_B : S_big.card - 2 * ℓ ≤
                  ∑ Y ∈ B_big, (((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ R₀).card) := by
                have hadd : (∑ Y ∈ B_big, ((I_0 ∩ projClass G X Y).card - 2)) + 2 * ℓ =
                    S_big.card := by
                  rw [hSbig_sum, show 2 * ℓ = ∑ _Y ∈ B_big, 2 by simp [ℓ, mul_comm],
                    ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun Y hY ↦ Nat.sub_add_cancel (hB_ge2 Y hY)
                rw [show S_big.card - 2 * ℓ = ∑ Y ∈ B_big, ((I_0 ∩ projClass G X Y).card - 2) by
                  omega]
                refine Finset.sum_le_sum fun Y hY ↦ ?_
                by_cases hYY0 : Y = Y₀
                · subst Y
                  have hF0_I0 : F₀ ⊆ I_0 ∩ projClass G X Y₀ :=
                    hF0.trans (Finset.inter_subset_inter_right hI'I0)
                  have hsub : (I_0 ∩ projClass G X Y₀) \ F₀ ⊆ (I' \ F₀) ∩ projClass G X Y₀ :=
                    fun u hu ↦ Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                      ⟨(Finset.mem_inter.mp (hY0_I' (Finset.mem_sdiff.mp hu).1)).1,
                        (Finset.mem_sdiff.mp hu).2⟩,
                      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2⟩
                  have hY0R : (Y₀ ∩ R₀).card = 0 := by
                    suffices Y₀ ∩ R₀ = ∅ by rw [this, Finset.card_empty]
                    ext z; simp [R₀]
                  have hsd := Finset.card_sdiff_add_card_eq_card hF0_I0
                  have := Finset.card_le_card hsub; omega
                · have hYR_le : (Y ∩ R₀).card ≤ 2 :=
                    (Finset.card_le_card Finset.inter_subset_left).trans
                      (mem_twoClassKeys_iff.mp (hB_2 Y hY).1).2.1.le
                  have := Finset.card_le_card (hsub_ne Y hY hYY0); omega
              have hle_all := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun Y ↦ ((I' \ F₀) ∩ projClass G X Y).card - (Y ∩ R₀).card)
                (fun Y hY ↦ (hB_2 Y hY).1) (fun _ _ _ ↦ Nat.zero_le _)
              dsimp only [R₀] at hSmall0_le hsum_B hle_all; omega
          exact ⟨I', hI'I0, hI'card, isClean_iff.mpr (Or.inr (isWeaklyClean_iff.mpr (Or.inl h3c))),
            fun _ ↦ hgood⟩

/-- **Strong Lemma `\label{lem:condition}`**: in a planar graph `G` with independent sets
`I_s, I_t` of size `k` and at least `21 * k` vertices in $2$-classes, there exists an independent
set `I ⊆ classC2 G (keyVertices I_s I_t)` of size at most `2 * k` that is clean for both `I_s` and
`I_t`; moreover, whenever `I` fails to be `I_s`-greedy (resp. `I_t`-greedy), the good $2$-classes
for `I_s` (resp. `I_t`) have total union strictly smaller than `2 * |goodTwoClassKeys| + 2 * k`. -/
theorem lem_condition_strong {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k)
    (hsize : 21 * k ≤ (classC2 G (keyVertices I_s I_t)).card) :
    ∃ I ⊆ classC2 G (keyVertices I_s I_t),
      G.IsIndepSet (I : Set V) ∧ I.card ≤ 2 * k ∧
      IsClean G (keyVertices I_s I_t) I_s I ∧
      IsClean G (keyVertices I_s I_t) I_t I ∧
      (¬ IsGreedy G I_s I →
        (goodClassC2 G (keyVertices I_s I_t) I_s).card <
          2 * (goodTwoClassKeys G (keyVertices I_s I_t) I_s).card + 2 * k) ∧
      (¬ IsGreedy G I_t I →
        (goodClassC2 G (keyVertices I_s I_t) I_t).card <
          2 * (goodTwoClassKeys G (keyVertices I_s I_t) I_t).card + 2 * k) := by
  set X := keyVertices I_s I_t with hX
  have hIsX : I_s ⊆ X := by rw [hX, keyVertices_def]; exact Finset.subset_union_left
  have hItX : I_t ⊆ X := by rw [hX, keyVertices_def]; exact Finset.subset_union_right
  obtain ⟨I_0, hI0_biU, hI0ind, hper⟩ :=
    exists_indep_of_twoClassKeys_family hG (Finset.Subset.refl (twoClassKeys G X))
  have hI0C2 : I_0 ⊆ classC2 G X := by rwa [← classC2_eq_biUnion] at hI0_biU
  have hI0_lb : 9 * k ≤ 2 * I_0.card := by
    have hbd := card_biUnion_projClass_le_of_per_class hper
    rw [← classC2_eq_biUnion, Finset.inter_eq_left.mpr hI0C2] at hbd
    have hcomp := (planar_complexity hG hIscard hItcard).2.1
    rw [numTwoClasses_def, ← hX] at hcomp; omega
  have hgood_bound : ∀ S : Finset V, (I_0 ∩ goodClassC2 G X S).card < k →
      (goodClassC2 G X S).card < 2 * (goodTwoClassKeys G X S).card + 2 * k := fun S hlt ↦ by
    have hbd := card_biUnion_projClass_le_of_per_class (Rs := goodTwoClassKeys G X S)
      fun Y hY ↦ hper Y (by rw [goodTwoClassKeys_def] at hY; exact (Finset.mem_filter.mp hY).1)
    rw [← goodClassC2_def] at hbd; omega
  match k with
  | 0 =>
    have hIs0 : I_s = ∅ := Finset.card_eq_zero.mp hIscard
    have hIt0 : I_t = ∅ := Finset.card_eq_zero.mp hItcard
    have he : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp
    refine ⟨∅, Finset.empty_subset _, he, by simp, ?_, ?_, ?_, ?_⟩
    · rw [hIs0]; exact isClean_iff.mpr (Or.inl ⟨he, Finset.empty_subset _, IsGreedy.refl he⟩)
    · rw [hIt0]; exact isClean_iff.mpr (Or.inl ⟨he, Finset.empty_subset _, IsGreedy.refl he⟩)
    · intro hn; rw [hIs0] at hn; exact (hn (IsGreedy.refl he)).elim
    · intro hn; rw [hIt0] at hn; exact (hn (IsGreedy.refl he)).elim
  | 1 =>
    obtain ⟨I, hI_I0, hIcard⟩ := Finset.exists_subset_card_eq (show 1 ≤ I_0.card by omega)
    have hIind : G.IsIndepSet (I : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI_I0)
    have hIC2 : I ⊆ classC2 G X := hI_I0.trans hI0C2
    have hIgood : ∀ S : Finset V, S.card = 1 → I ⊆ goodClassC2 G X S := fun S hSc v hv ↦ by
      obtain ⟨hvX, hc⟩ := mem_classC2_iff.mp (hIC2 hv)
      exact mem_goodClassC2_iff.mpr ⟨hvX, hc, fun hsub ↦ by have := Finset.card_le_card hsub; omega⟩
    have hgr_s := isGreedy_of_subset_goodClassC2 hIsX hIs hIind (hIgood I_s hIscard) (by omega)
    have hgr_t := isGreedy_of_subset_goodClassC2 hItX hIt hIind (hIgood I_t hItcard) (by omega)
    exact ⟨I, hIC2, hIind, by omega, isClean_iff.mpr (Or.inl ⟨hIind, hIC2, hgr_s⟩),
      isClean_iff.mpr (Or.inl ⟨hIind, hIC2, hgr_t⟩), fun hn ↦ (hn hgr_s).elim,
      fun hn ↦ (hn hgr_t).elim⟩
  | 2 =>
    have hmk_k2 : ∀ (S T_other : Finset V), S ⊆ X → T_other ⊆ X →
        G.IsIndepSet (S : Set V) → G.IsIndepSet (T_other : Set V) →
        S.card = 2 → T_other.card = 2 → (I_0 ∩ goodClassC2 G X S).card < 2 →
        ∃ I ⊆ classC2 G X, G.IsIndepSet (I : Set V) ∧ I.card ≤ 4 ∧
          IsClean G X S I ∧ IsClean G X T_other I ∧
          (¬ IsGreedy G S I → (goodClassC2 G X S).card < 2 * (goodTwoClassKeys G X S).card + 4) ∧
          (¬ IsGreedy G T_other I →
            (goodClassC2 G X T_other).card < 2 * (goodTwoClassKeys G X T_other).card + 4) := by
      intro S T_other hSX hTX hSind hTind hSc hTc hlt
      have hbad_ge3 : 3 ≤ (I_0 ∩ projClass G X S).card := by
        have hpart := card_inter_good_add_bad (I_s := S) hI0C2
        have hbad_eq : badClassC2 G X S ⊆ projClass G X S := fun v hv ↦ by
          obtain ⟨hvX, hc, hsub⟩ := mem_badClassC2_iff.mp hv
          exact mem_projClass_iff.mpr ⟨hvX, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
        have := Finset.card_le_card (Finset.inter_subset_inter_left (s := I_0) hbad_eq); omega
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hbad_ge3
      have hI_I0 : I ⊆ I_0 := hIsub.trans Finset.inter_subset_left
      have hIind : G.IsIndepSet (I : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI_I0)
      have hIC2 : I ⊆ classC2 G X := hI_I0.trans hI0C2
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have hS2 : S ∈ twoClassKeys G X :=
        mem_twoClassKeys_iff.mpr ⟨hSX, hSc, u₀, (Finset.mem_inter.mp (hIsub hu₀)).2⟩
      have h3cS := isThreeClean_of_three_in_class hSX hSind hIC2 hIind (by omega) hS2
        (Finset.Subset.refl S)
        (by rw [Finset.inter_eq_left.mpr (hIsub.trans Finset.inter_subset_right)]; omega)
        fun F₀ _ _ _ ↦ by
          have : (twoClassKeys G X).filter
              (fun Y ↦ Y ⊆ S \ S ∧ ((I \ F₀) ∩ projClass G X Y).card = 1) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun Y hY ↦ by
              have h1 := Finset.card_le_card (Finset.mem_filter.mp hY).2.1
              have := (mem_twoClassKeys_iff.mp (Finset.mem_filter.mp hY).1).2.1
              rw [Finset.sdiff_self, Finset.card_empty] at h1; omega
          rw [this, Finset.card_empty]; exact Nat.zero_le _
      have hcleanS : IsClean G X S I :=
        isClean_iff.mpr (Or.inr (isWeaklyClean_iff.mpr (Or.inl h3cS)))
      by_cases hST : T_other = S
      · subst T_other
        exact ⟨I, hIC2, hIind, by omega, hcleanS, hcleanS,
          fun _ ↦ hgood_bound S hlt, fun _ ↦ hgood_bound S hlt⟩
      · have hnot_sub : ¬ S ⊆ T_other := fun hsub ↦
          hST (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hIgoodT : I ⊆ goodClassC2 G X T_other := fun v hv ↦ by
          obtain ⟨hvX, hxv⟩ := mem_projClass_iff.mp (Finset.mem_inter.mp (hIsub hv)).2
          exact mem_goodClassC2_iff.mpr ⟨hvX, hxv.symm ▸ hSc, hxv.symm ▸ hnot_sub⟩
        have hgrT := isGreedy_of_subset_goodClassC2 hTX hTind hIind hIgoodT (by omega)
        exact ⟨I, hIC2, hIind, by omega, hcleanS, isClean_iff.mpr (Or.inl ⟨hIind, hIC2, hgrT⟩),
          fun _ ↦ hgood_bound S hlt, fun hn ↦ (hn hgrT).elim⟩
    by_cases hgs : 2 ≤ (I_0 ∩ goodClassC2 G X I_s).card
    · by_cases hgt : 2 ≤ (I_0 ∩ goodClassC2 G X I_t).card
      · obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hgs
        obtain ⟨I'', hI''sub, hI''card⟩ := Finset.exists_subset_card_eq hgt
        let I := I' ∪ I''
        have hI_I0 : I ⊆ I_0 := Finset.union_subset (hI'sub.trans Finset.inter_subset_left)
          (hI''sub.trans Finset.inter_subset_left)
        have hIind : G.IsIndepSet (I : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI_I0)
        have hIC2 : I ⊆ classC2 G X := hI_I0.trans hI0C2
        have hgr_s := (isGreedy_of_subset_goodClassC2 hIsX hIs
          (hI0ind.mono (Finset.coe_subset.mpr (hI'sub.trans Finset.inter_subset_left)))
          (hI'sub.trans Finset.inter_subset_right) (by omega)).mono_right
            Finset.subset_union_left hIind
        have hgr_t := (isGreedy_of_subset_goodClassC2 hItX hIt
          (hI0ind.mono (Finset.coe_subset.mpr (hI''sub.trans Finset.inter_subset_left)))
          (hI''sub.trans Finset.inter_subset_right) (by omega)).mono_right
            Finset.subset_union_right hIind
        exact ⟨I, hIC2, hIind, (Finset.card_union_le I' I'').trans (by omega),
          isClean_iff.mpr (Or.inl ⟨hIind, hIC2, hgr_s⟩),
          isClean_iff.mpr (Or.inl ⟨hIind, hIC2, hgr_t⟩),
          fun hn ↦ (hn hgr_s).elim, fun hn ↦ (hn hgr_t).elim⟩
      · push Not at hgt
        obtain ⟨I, hIC2, hIind, hIc, hct, hcs, hbt, hbs⟩ :=
          hmk_k2 I_t I_s hItX hIsX hIt hIs hItcard hIscard hgt
        exact ⟨I, hIC2, hIind, hIc, hcs, hct, hbs, hbt⟩
    · push Not at hgs
      exact hmk_k2 I_s I_t hIsX hItX hIs hIt hIscard hItcard hgs
  | k' + 3 =>
    have hk3 : 3 ≤ k' + 3 := by omega
    obtain ⟨I', hI'I0, hI'card, hclean_s, hnot_s⟩ :=
      exists_clean_subset_of_indep hG hk3 hIsX hIs hIscard hI0C2 hI0ind hI0_lb
    obtain ⟨I'', hI''I0, hI''card, hclean_t, hnot_t⟩ :=
      exists_clean_subset_of_indep hG hk3 hItX hIt hItcard hI0C2 hI0ind hI0_lb
    let I := I' ∪ I''
    have hI_I0 : I ⊆ I_0 := Finset.union_subset hI'I0 hI''I0
    have hIind : G.IsIndepSet (I : Set V) := hI0ind.mono (Finset.coe_subset.mpr hI_I0)
    have hIC2 : I ⊆ classC2 G X := hI_I0.trans hI0C2
    exact ⟨I, hIC2, hIind, (Finset.card_union_le I' I'').trans (by omega),
      hclean_s.mono_right Finset.subset_union_left hIind hIC2 hIsX,
      hclean_t.mono_right Finset.subset_union_right hIind hIC2 hItX,
      fun hn ↦ hgood_bound I_s (hnot_s fun hg ↦ hn (hg.mono_right Finset.subset_union_left hIind)),
      fun hn ↦ hgood_bound I_t (hnot_t fun hg ↦ hn (hg.mono_right Finset.subset_union_right hIind))⟩

/-- **Lemma `\label{lem:condition}`**: if `G` is a planar graph and `I_s, I_t` are independent sets
of size `k` such that at least `21 * k` vertices lie in $2$-classes relative to
`keyVertices I_s I_t`, then there exists an independent set `I ⊆ classC2 G (keyVertices I_s I_t)`
of size at most `2 * k` that is clean for both `I_s` and `I_t`. -/
theorem lem_condition {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k)
    (hsize : 21 * k ≤ (classC2 G (keyVertices I_s I_t)).card) :
    ∃ I ⊆ classC2 G (keyVertices I_s I_t),
      G.IsIndepSet (I : Set V) ∧ I.card ≤ 2 * k ∧
      IsClean G (keyVertices I_s I_t) I_s I ∧
      IsClean G (keyVertices I_s I_t) I_t I := by
  obtain ⟨I, h1, h2, h3, h4, h5, _, _⟩ := lem_condition_strong hG hIs hIt hIscard hItcard hsize
  exact ⟨I, h1, h2, h3, h4, h5⟩

end ConditionCore

end Papers.arxiv_2506_03319
