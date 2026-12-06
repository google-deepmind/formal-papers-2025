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

public import Papers.arxiv_2506_03319.PlanarUnlockPair

import Mathlib.Data.Finset.Card

/-!
# Unlocking Pairs of $2$-Classes of Size at Least `5`: $(2,2)$-Clean Activation

This module formalizes the $(2,2)$-clean half of Lemma `\label{lem:locked_classes3}` in Section 3.5
(`\label{sec:weaklyclean}`) of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for
Independent Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`), handling both disjoint
and overlapping configurations between the cleared size-`≥ 5` pair `(Y_A, Y_B)` and the locked
$(2,2)$-clean witness pair `(Y_C, Y_{C'})` (via `lem_deletion2perclass_upd_a` when
`x_sh ∉ Y_A ∪ Y_B` and via `lem_deletion2perclass_asym` when `x_sh ∈ Y_A ∪ Y_B`).

## Main declarations

- `unlock_pair_five_activate_twoTwoClean`: Phase 3 activation of a locked $(2,2)$-clean witness
  pair `(Y_C, Y_{C'})` from an unlockable pair of size-`≥ 5` $2$-classes sharing a key vertex.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 3.5 (`sec:weaklyclean`, L1566--1691).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

section ActivateTwoTwoPairFive

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bridge_C'_to_C {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y_C Y_C' : Finset V} {j₁ j₂ j₃ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hneCC' : Y_C ≠ Y_C') (hYC_eq : Y_C = {j₁, j₂}) (hYC'_eq : Y_C' = {j₁, j₃})
    (hj₂Is : j₂ ∈ I_s) (hj₃Is : j₃ ∈ I_s)
    (hj12 : j₁ ≠ j₂) (hj13 : j₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C')
    (hi12 : i₁ ≠ i₂) (hi34 : i₃ ≠ i₄)
    (hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b) :
    TokenJumpReachable G ((I_s \ ({j₁, j₃} : Finset V)) ∪ {i₃, i₄})
      ((I_s \ ({j₁, j₂} : Finset V)) ∪ {i₁, i₂}) := by
  have hdisj_CC' := disjoint_projClass (G := G) (X := X) hneCC'
  have h0_ind : G.IsIndepSet (((I_s \ ({j₁, j₃} : Finset V)) ∪ {i₃, i₄} : Finset V) : Set V) :=
    isIndepSet_union_anti (hIs.mono (coe_subset.mpr sdiff_subset))
      (isIndepSet_pair' (hi_nadj (by simp) (by simp)))
      (fun u hu c hc hadj ↦ by
        obtain ⟨huIs, hu13⟩ := mem_sdiff.mp hu
        exact not_adj_of_proj_pair hIsX hYC'_eq (pair_sub hi₃ hi₄ hc) huIs
          (fun e ↦ hu13 (e ▸ by simp)) (fun e ↦ hu13 (e ▸ by simp)) hadj)
  have hs1 := tokenJump_from_base' h0_ind
    (disj_Is_of_sub_proj hIsX (pair_sub hi₃ hi₄)) hj₂Is (by simp [hj12.symm, hj23])
    (not_mem_Is_of_proj hIsX hi₁)
    (fun h ↦ disjoint_left.mp hdisj_CC' hi₁ (pair_sub hi₃ hi₄ h))
    (fun w hwIs hwR hne2 ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
      (fun e ↦ hwR (e ▸ by simp)) hne2)
    (fun w hw ↦ (mem_insert.mp hw).elim (fun e ↦ hi_nadj (e ▸ by simp) (by simp))
      (fun e ↦ hi_nadj (mem_singleton.mp e ▸ by simp) (by simp)))
  have hs2 := tokenJump_in_add' (u := i₃) (v := i₂) hs1.isIndepSet_right
    (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
      disj_Is_of_sub_proj hIsX (pair_sub hi₃ hi₄)⟩)
    (by simp) (not_mem_Is_of_proj hIsX hi₂)
    (fun h ↦ (mem_insert.mp h).elim hi12.symm
      (fun h' ↦ disjoint_left.mp hdisj_CC' hi₂ (pair_sub hi₃ hi₄ h')))
    (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
      (fun e ↦ hwR (mem_insert_of_mem (e ▸ by simp))) (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
    (fun w hw _ ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact hi_nadj (by simp) (by simp))
  have h_er2 : insert i₂ (({i₁, i₃, i₄} : Finset V).erase i₃) = {i₄} ∪ {i₁, i₂} := by
    have hne : i₁ ≠ i₃ := fun e ↦ disjoint_left.mp hdisj_CC' hi₁ (e ▸ hi₃)
    rw [erase_insert_of_ne hne, erase_insert (by simp [hi34]), insert_comm, singleton_union,
      insert_comm i₄, pair_comm i₂ i₄]
  rw [h_er2] at hs2
  have hret := return_le_one (M := {j₃}) hIs hs2.isIndepSet_right
    (disjoint_union_right.mpr ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₄),
      disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
    (hdisj_CC'.symm.mono (singleton_subset_iff.mpr hi₄) (pair_sub hi₁ hi₂))
    (singleton_subset_iff.mpr hj₃Is) (singleton_subset_iff.mpr (by simp)) rfl le_rfl
    (fun f hf m hm hadj ↦ by
      rw [mem_singleton.mp hm] at hadj
      exact not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf) hj₃Is hj13.symm hj23.symm
        hadj.symm)
  have hR_eq : I_s \ (insert j₂ {j₁, j₃} \ {j₃}) = I_s \ {j₁, j₂} := by
    ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
    by_cases hw3 : w = j₃
    · subst w; simp [hj13.symm, hj23.symm]
    · simp only [hw3]; clear * - hw3; tauto
  exact ((TokenJumpReachable.single hs1).trans (.single hs2)).trans (hR_eq ▸ hret)

private lemma return_at_most_two_twoTwoClean {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s R Y_C Y_C' W_rem M : Finset V} {j₁ j₂ j₃ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hInd : G.IsIndepSet (((I_s \ R) ∪ (W_rem ∪ {i₁, i₂}) : Finset V) : Set V))
    (hneCC' : Y_C ≠ Y_C') (hYC_eq : Y_C = {j₁, j₂}) (hYC'_eq : Y_C' = {j₁, j₃})
    (hj₁R : j₁ ∈ R) (hj₃Is : j₃ ∈ I_s) (hj13 : j₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C') (hi34 : i₃ ≠ i₄)
    (hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b)
    (hW_disj_Is : Disjoint I_s W_rem)
    (hW_disj_C : Disjoint W_rem (projClass G X Y_C))
    (hW_disj_C' : Disjoint W_rem (projClass G X Y_C'))
    (hW_no_C' : ∀ w ∈ W_rem, ∀ c ∈ projClass G X Y_C', ¬ G.Adj w c)
    (hM_Is : M ⊆ I_s) (hM_R : M ⊆ R) (hj₁M : j₁ ∉ M) (hj₂M : j₂ ∉ M)
    (hM_card : M.card = W_rem.card) (hM_le2 : M.card ≤ 2) :
    TokenJumpReachable G ((I_s \ R) ∪ (W_rem ∪ {i₁, i₂})) ((I_s \ (R \ M)) ∪ {i₁, i₂}) := by
  have hdisj_CC' := disjoint_projClass (G := G) (X := X) hneCC'
  have hdisj_Is_12 := disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)
  have hM_ne : ∀ m ∈ M, m ≠ j₁ ∧ m ≠ j₂ := fun m hm ↦ ⟨fun e ↦ hj₁M (e ▸ hm), fun e ↦ hj₂M (e ▸ hm)⟩
  have hF_no_M : ∀ f ∈ ({i₁, i₂} : Finset V), ∀ m ∈ M, ¬ G.Adj f m := fun f hf m hm hadj ↦
    not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf) (hM_Is hm)
      (hM_ne m hm).1 (hM_ne m hm).2 hadj.symm
  by_cases hM1 : M.card ≤ 1
  · exact return_le_one hIs hInd (disjoint_union_right.mpr ⟨hW_disj_Is, hdisj_Is_12⟩)
      (hW_disj_C.mono_right (pair_sub hi₁ hi₂)) hM_Is hM_R hM_card hM1 hF_no_M
  · have hM2 : M.card = 2 := by omega
    obtain ⟨wb, wc, hwbc, hW_eq⟩ := card_eq_two.mp (show W_rem.card = 2 by omega)
    by_cases hj₃R : j₃ ∈ R
    · have hex_m : ∃ m₁ m₂ : V, m₁ ≠ m₂ ∧ M = {m₁, m₂} ∧ m₁ ≠ j₃ := by
        by_cases hj₃M : j₃ ∈ M
        · obtain ⟨m₁, _, hm13, hMeq⟩ := pair_eq_of_mem_two hM2 hj₃M
          exact ⟨m₁, j₃, hm13, hMeq.trans (pair_comm j₃ m₁), hm13⟩
        · obtain ⟨m₁, m₂, hm12, hMeq⟩ := card_eq_two.mp hM2
          exact ⟨m₁, m₂, hm12, hMeq, fun e ↦ hj₃M (hMeq ▸ e ▸ by simp)⟩
      obtain ⟨m₁, m₂, hm12, hM_eq, hm₁_ne_j3⟩ := hex_m
      have hm₁M : m₁ ∈ M := hM_eq ▸ by simp
      have hm₂M : m₂ ∈ M := hM_eq ▸ by simp
      rw [hW_eq, hM_eq]; rw [hW_eq] at hInd
      exact return_pair_buf (buf := i₃) hIs hInd hwbc hm12
        (disjoint_union_right.mpr ⟨hW_eq ▸ hW_disj_Is, hdisj_Is_12⟩)
        ((hW_eq ▸ hW_disj_C).mono_right (pair_sub hi₁ hi₂))
        (not_mem_Is_of_proj hIsX hi₃)
        (fun h ↦ disjoint_left.mp hdisj_CC'.symm hi₃ (pair_sub hi₁ hi₂ h))
        (fun h ↦ disjoint_left.mp hW_disj_C' (hW_eq ▸ h) hi₃)
        (hM_Is hm₁M) (hM_Is hm₂M) (hM_R hm₁M) (hM_R hm₂M)
        (fun u huIs huR ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ huIs
          (fun e ↦ huR (e ▸ hj₁R)) (fun e ↦ huR (e ▸ hj₃R)))
        (fun w hw ↦ (mem_union.mp hw).elim (fun h ↦ hW_no_C' w (hW_eq ▸ h) i₃ hi₃)
          (fun h ↦ (mem_insert.mp h).elim (fun e ↦ hi_nadj (e ▸ by simp) (by simp))
            (fun e ↦ hi_nadj (mem_singleton.mp e ▸ by simp) (by simp))))
        (fun hadj ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ (hM_Is hm₁M)
          (hM_ne m₁ hm₁M).1 hm₁_ne_j3 hadj.symm)
        (fun f hf ↦ hF_no_M f hf m₁ hm₁M) (fun f hf ↦ hF_no_M f hf m₂ hm₂M)
    · have hj₃M : j₃ ∉ M := fun h ↦ hj₃R (hM_R h)
      obtain ⟨m₁, m₂, hm12, hM_eq⟩ := card_eq_two.mp hM2
      have hm₁M : m₁ ∈ M := hM_eq ▸ by simp
      have hm₂M : m₂ ∈ M := hM_eq ▸ by simp
      have hs1 := tokenJump_from_base' hInd
        (disjoint_union_right.mpr ⟨hW_disj_Is, hdisj_Is_12⟩) hj₃Is hj₃R
        (not_mem_Is_of_proj hIsX hi₃)
        (fun h ↦ (mem_union.mp h).elim (fun h1 ↦ disjoint_left.mp hW_disj_C' h1 hi₃)
          (fun h2 ↦ disjoint_left.mp hdisj_CC'.symm hi₃ (pair_sub hi₁ hi₂ h2)))
        (fun u huIs huR hu3 ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ huIs
          (fun e ↦ huR (e ▸ hj₁R)) hu3)
        (fun w hw ↦ (mem_union.mp hw).elim (fun h ↦ hW_no_C' w h i₃ hi₃)
          (fun h ↦ (mem_insert.mp h).elim (fun e ↦ hi_nadj (e ▸ by simp) (by simp))
            (fun e ↦ hi_nadj (mem_singleton.mp e ▸ by simp) (by simp))))
      have h_ins : insert i₃ (W_rem ∪ {i₁, i₂}) = {wb, wc} ∪ ({i₃} ∪ {i₁, i₂}) := by
        rw [hW_eq, insert_eq, union_left_comm]
      rw [h_ins] at hs1
      have hdisj_F1 : Disjoint I_s ({i₃} ∪ {i₁, i₂}) := disjoint_union_right.mpr
        ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₃), hdisj_Is_12⟩
      have hF1_no_M : ∀ m ∈ M, ∀ f ∈ ({i₃} ∪ {i₁, i₂} : Finset V), ¬ G.Adj f m :=
        fun m hm f hf hadj ↦ (mem_union.mp hf).elim
          (fun h3 ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ (hM_Is hm) (hM_ne m hm).1
            (fun e ↦ hj₃M (e ▸ hm)) (mem_singleton.mp h3 ▸ hadj).symm)
          (fun h12 ↦ hF_no_M f h12 m hm hadj)
      have hret2 := return_pair_buf (buf := i₄) hIs hs1.isIndepSet_right hwbc hm12
        (disjoint_union_right.mpr ⟨hW_eq ▸ hW_disj_Is, hdisj_F1⟩)
        (disjoint_union_right.mpr ⟨(hW_eq ▸ hW_disj_C').mono_right (singleton_subset_iff.mpr hi₃),
          (hW_eq ▸ hW_disj_C).mono_right (pair_sub hi₁ hi₂)⟩)
        (not_mem_Is_of_proj hIsX hi₄)
        (fun h ↦ (mem_union.mp h).elim (fun h3 ↦ hi34 (mem_singleton.mp h3).symm)
          (fun h12 ↦ disjoint_left.mp hdisj_CC'.symm hi₄ (pair_sub hi₁ hi₂ h12)))
        (fun h ↦ disjoint_left.mp hW_disj_C' (hW_eq ▸ h) hi₄)
        (hM_Is hm₁M) (hM_Is hm₂M)
        (mem_insert_of_mem (hM_R hm₁M)) (mem_insert_of_mem (hM_R hm₂M))
        (fun u huIs huR' ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₄ huIs
          (fun e ↦ huR' (mem_insert_of_mem (e ▸ hj₁R))) (fun e ↦ huR' (e ▸ mem_insert_self _ _)))
        (fun w hw ↦ (mem_union.mp hw).elim (fun h ↦ hW_no_C' w (hW_eq ▸ h) i₄ hi₄)
          (fun hF ↦ (mem_union.mp hF).elim
            (fun h3 ↦ hi_nadj (mem_singleton.mp h3 ▸ by simp) (by simp))
            (fun h12 ↦ (mem_insert.mp h12).elim (fun e ↦ hi_nadj (e ▸ by simp) (by simp))
              (fun e ↦ hi_nadj (mem_singleton.mp e ▸ by simp) (by simp)))))
        (fun hadj ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₄ (hM_Is hm₁M)
          (hM_ne m₁ hm₁M).1 (fun e ↦ hj₃M (e ▸ hm₁M)) hadj.symm)
        (hF1_no_M m₁ hm₁M) (hF1_no_M m₂ hm₂M)
      have hreach2 := (TokenJumpReachable.single hs1).trans hret2
      have hret3 := return_le_one (M := {j₃}) hIs (hreach2.isIndepSet_right hInd)
        hdisj_F1 (hdisj_CC'.symm.mono (singleton_subset_iff.mpr hi₃) (pair_sub hi₁ hi₂))
        (singleton_subset_iff.mpr hj₃Is)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_insert_self _ _,
          fun h ↦ hj₃M (hM_eq ▸ h)⟩))
        rfl le_rfl (fun f hf m hm hadj ↦ by
          rw [mem_singleton.mp hm] at hadj
          exact not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf) hj₃Is hj13.symm hj23.symm
            hadj.symm)
      have hR_fin : I_s \ ((insert j₃ R \ {m₁, m₂}) \ {j₃}) = I_s \ (R \ M) := by
        rw [← hM_eq, sdiff_right_comm, sdiff_singleton_eq_erase, erase_insert hj₃R]
      exact hreach2.trans (hR_fin ▸ hret3)

private lemma activate_twoTwo_shared_key_in_target {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y_A Y_B Y_C W_A W_B : Finset V}
    {x y y' j_oth i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYA : Y_A ∈ twoClassKeys G X) (hYB : Y_B ∈ twoClassKeys G X) (hYC : Y_C ∈ twoClassKeys G X)
    (hAB_ne : Y_A ≠ Y_B) (hCA : Y_C ≠ Y_A) (hCB : Y_C ≠ Y_B)
    (hA5 : 5 ≤ (projClass G X Y_A).card) (hB5 : 5 ≤ (projClass G X Y_B).card)
    (hYA_eq : Y_A = {x, y}) (hYB_eq : Y_B = {x, y'}) (hYC_eq : Y_C = {x, j_oth})
    (hx_ne_y : x ≠ y) (hx_ne_y' : x ≠ y') (hy_ne_y' : y ≠ y')
    (hxIs : x ∈ I_s) (hj_oth_Is : j_oth ∈ I_s) (hx_ne_j : x ≠ j_oth)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi12 : i₁ ≠ i₂) (hi_nadj : ¬ G.Adj i₁ i₂)
    (hWA : W_A ⊆ projClass G X Y_A) (hWB : W_B ⊆ projClass G X Y_B)
    (hWAi : G.IsIndepSet (W_A : Set V)) (hWBi : G.IsIndepSet (W_B : Set V))
    (hW_anti : IsAnticomplete G W_A W_B) (hWA_le2 : W_A.card ≤ 2) (hWB_le1 : W_B.card ≤ 1)
    (hW_card : W_A.card + W_B.card = (I_s ∩ (Y_A ∪ Y_B)).card)
    (hreach0 : TokenJumpReachable G I_s ((I_s \ (Y_A ∪ Y_B)) ∪ (W_A ∪ W_B))) :
    TokenJumpReachable G I_s ((I_s \ Y_C) ∪ {i₁, i₂}) := by
  have hj_not_S : j_oth ∉ Y_A ∪ Y_B := fun h ↦ by
    rcases mem_union.mp h with h1 | h2
    · rw [hYA_eq] at h1; rcases mem_insert.mp h1 with e | e
      · exact hx_ne_j e.symm
      · exact hCA (by rw [hYC_eq, hYA_eq, mem_singleton.mp e])
    · rw [hYB_eq] at h2; rcases mem_insert.mp h2 with e | e
      · exact hx_ne_j e.symm
      · exact hCB (by rw [hYC_eq, hYB_eq, mem_singleton.mp e])
  obtain ⟨f, hf_card, hf_C, hf_anti⟩ :=
    lem_deletion2perclass hG (Ys := {Y_A, Y_B}) (Y_r := Y_C)
      (fun Y hY ↦ (mem_insert.mp hY).elim (· ▸ hYA) (fun h ↦ mem_singleton.mp h ▸ hYB))
      hYC (by simp [hCA, hCB])
  have hfA := hf_card Y_A (by simp); have hfB := hf_card Y_B (by simp)
  have hAC_anti := hf_C Y_A (by simp); have hBC_anti := hf_C Y_B (by simp)
  have hAB_f_anti := hf_anti Y_A (by simp) Y_B (by simp) hAB_ne
  obtain ⟨a₁', a₂', b₁', b₂', W_A', W_B', ha₁', ha₂', ha12', _,
      hb₁', hb₂', _, _, hWA'sub, hWB'sub, _, hcB', _, hW'_anti,
      hW'_sub_AB, hAB_disj_Is, hW'_card, hreach1⟩ :=
    align_pair_into_subsets hG hIsX hIs hYA hYB hAB_ne hA5 hB5 hfA.1 hfB.1
      (by omega) (by omega) hAB_f_anti hWA hWB hWAi hWBi hW_anti hWA_le2 hWB_le1 hW_card hreach0
  set S_key := Y_A ∪ Y_B
  set W' := W_A' ∪ W_B'
  have hSkey_eq : S_key = {x, y, y'} := by
    ext w; dsimp [S_key]; rw [mem_union, hYA_eq, hYB_eq]
    simp only [mem_insert, mem_singleton]; clear * -; tauto
  have hAB_no_C : ∀ w ∈ f Y_A ∪ f Y_B, ∀ c ∈ projClass G X Y_C, ¬ G.Adj w c :=
    fun w hw c hc ↦ (mem_union.mp hw).elim
      (fun h ↦ (isAnticomplete_iff.mp hAC_anti).2 w h c hc)
      (fun h ↦ (isAnticomplete_iff.mp hBC_anti).2 w h c hc)
  have hAB_disj_C : Disjoint (f Y_A ∪ f Y_B) (projClass G X Y_C) :=
    disjoint_union_left.mpr ⟨(isAnticomplete_iff.mp hAC_anti).1,
      (isAnticomplete_iff.mp hBC_anti).1⟩
  have hxS : x ∈ S_key := mem_union_left _ (hYA_eq ▸ by simp)
  set M := (I_s ∩ S_key).erase x
  by_cases hM1 : M.card ≤ 1
  · obtain ⟨w₀, hw₀⟩ := card_pos.mp (show 0 < W'.card by
      rw [hW'_card]; exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxIs, hxS⟩⟩)
    have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
      (hAB_disj_Is.mono_right hW'_sub_AB) hj_oth_Is hj_not_S (not_mem_Is_of_proj hIsX hi₁)
      (fun h ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h) hi₁)
      (fun w hwIs hwS hne_j ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
        (fun e ↦ hwS (e ▸ hxS)) hne_j)
      (fun w hw ↦ hAB_no_C w (hW'_sub_AB hw) i₁ hi₁)
    have hs2 := tokenJump_in_add' (u := w₀) (v := i₂) hs1.isIndepSet_right
      (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁, hAB_disj_Is.mono_right hW'_sub_AB⟩)
      (mem_insert_of_mem hw₀) (not_mem_Is_of_proj hIsX hi₂)
      (fun h ↦ (mem_insert.mp h).elim hi12.symm
        (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB h') hi₂))
      (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
        (fun e ↦ hwR (mem_insert_of_mem (e ▸ hxS))) (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
      (fun w hw _ hadj ↦ (mem_insert.mp hw).elim (fun e ↦ hi_nadj (e ▸ hadj))
        (fun h' ↦ hAB_no_C w (hW'_sub_AB h') i₂ hi₂ hadj))
    have h_er2 : insert i₂ ((insert i₁ W').erase w₀) = W'.erase w₀ ∪ {i₁, i₂} := by
      have hne : i₁ ≠ w₀ := fun e ↦ disjoint_left.mp hAB_disj_C (hW'_sub_AB hw₀) (e ▸ hi₁)
      rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]
    rw [h_er2] at hs2
    have hWrem_AB : W'.erase w₀ ⊆ f Y_A ∪ f Y_B := (erase_subset _ _).trans hW'_sub_AB
    have hM_card : M.card = (W'.erase w₀).card := by
      have h1 := card_erase_add_one (mem_inter.mpr ⟨hxIs, hxS⟩)
      have h2 := card_erase_add_one hw₀; dsimp [M]; omega
    have hreach2 := (hreach1.trans (.single hs1)).trans (.single hs2)
    have hret := return_le_one hIs (hreach2.isIndepSet_right hIs)
      (disjoint_union_right.mpr ⟨hAB_disj_Is.mono_right hWrem_AB,
        disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
      ((hAB_disj_C.mono_left hWrem_AB).mono_right (pair_sub hi₁ hi₂))
      ((erase_subset _ _).trans inter_subset_left)
      (fun w hw ↦ mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hw)).2)
      hM_card hM1 (fun f hf m hm hadj ↦
        not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf)
          (mem_inter.mp (mem_of_mem_erase hm)).1 (mem_erase.mp hm).1
          (fun e ↦ hj_not_S (e ▸ (mem_inter.mp (mem_of_mem_erase hm)).2)) hadj.symm)
    have hsdiff_fin : I_s \ (insert j_oth S_key \ M) = I_s \ Y_C := by
      rw [hYC_eq]; ext w
      simp only [M, mem_sdiff, mem_insert, mem_erase, mem_inter, mem_singleton]
      by_cases hwx : w = x
      · subst w; simp [hxS]
      · by_cases hwj : w = j_oth
        · subst w; simp [hj_not_S]
        · simp only [ne_eq, hwx, hwj]; clear * - hwx hwj; tauto
    exact hreach2.trans (hsdiff_fin ▸ hret)
  · have hM_sub : M ⊆ {y, y'} := fun w hw ↦ by
      obtain ⟨hwx, hwIS⟩ := mem_erase.mp hw
      have hwS := (mem_inter.mp hwIS).2
      rw [hSkey_eq] at hwS; simp only [mem_insert, mem_singleton] at hwS ⊢
      rcases hwS with h | h | h
      exacts [(hwx h).elim, Or.inl h, Or.inr h]
    have hM2 : M.card = 2 := by have := card_le_card hM_sub; have := card_pair hy_ne_y'; omega
    have hM_eq : M = {y, y'} := eq_of_subset_of_card_le hM_sub (by rw [card_pair hy_ne_y']; omega)
    have hyIs : y ∈ I_s := (mem_inter.mp (mem_of_mem_erase (hM_eq ▸ by simp : y ∈ M))).1
    have hy'Is : y' ∈ I_s := (mem_inter.mp (mem_of_mem_erase (hM_eq ▸ by simp : y' ∈ M))).1
    have hW'3 : W'.card = 3 := by
      have := card_erase_add_one (mem_inter.mpr ⟨hxIs, hxS⟩); dsimp [M] at hM2; omega
    have hWA_le2' : W_A'.card ≤ 2 := (card_le_card hWA'sub).trans (by rw [card_pair ha12'])
    have hWB_le1' : W_B'.card ≤ 1 := hcB' ▸ hWB_le1
    have hcA2 : W_A'.card = 2 := by
      rw [card_union_of_disjoint (isAnticomplete_iff.mp hW'_anti).1] at hW'3; omega
    have hcB1 : W_B'.card = 1 := by
      rw [card_union_of_disjoint (isAnticomplete_iff.mp hW'_anti).1] at hW'3; omega
    have hWA'_eq : W_A' = {a₁', a₂'} :=
      eq_of_subset_of_card_le hWA'sub (by rw [card_pair ha12']; omega)
    obtain ⟨b_cur, hb_cur_eq⟩ := card_eq_one.mp hcB1
    have hb_cur_B : b_cur ∈ f Y_B :=
      (hWB'sub.trans (pair_sub hb₁' hb₂')) (hb_cur_eq ▸ by simp)
    have hW'_eq : W' = {a₁', a₂', b_cur} := by
      dsimp only [W']; rw [hWA'_eq, hb_cur_eq, insert_union, singleton_union]
    rw [hW'_eq] at hreach1
    have h3_AB : ({a₁', a₂', b_cur} : Finset V) ⊆ f Y_A ∪ f Y_B := hW'_eq ▸ hW'_sub_AB
    have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
      (hAB_disj_Is.mono_right h3_AB) hj_oth_Is hj_not_S (not_mem_Is_of_proj hIsX hi₁)
      (fun h ↦ disjoint_left.mp hAB_disj_C (h3_AB h) hi₁)
      (fun w hwIs hwS hne_j ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
        (fun e ↦ hwS (e ▸ hxS)) hne_j)
      (fun w hw ↦ hAB_no_C w (h3_AB hw) i₁ hi₁)
    have hs2 := tokenJump_in_add' (u := a₁') (v := i₂) hs1.isIndepSet_right
      (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁, hAB_disj_Is.mono_right h3_AB⟩)
      (by simp) (not_mem_Is_of_proj hIsX hi₂)
      (fun h ↦ (mem_insert.mp h).elim hi12.symm
        (fun h' ↦ disjoint_left.mp hAB_disj_C (h3_AB h') hi₂))
      (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
        (fun e ↦ hwR (mem_insert_of_mem (e ▸ hxS))) (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
      (fun w hw _ hadj ↦ (mem_insert.mp hw).elim (fun e ↦ hi_nadj (e ▸ hadj))
        (fun h' ↦ hAB_no_C w (h3_AB h') i₂ hi₂ hadj))
    have h_er2 : insert i₂ ((insert i₁ ({a₁', a₂', b_cur} : Finset V)).erase a₁') =
        {a₂', b_cur} ∪ {i₁, i₂} := by
      have hi₁_ne : i₁ ≠ a₁' :=
        fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₁') (e ▸ hi₁)
      rw [erase_insert_of_ne hi₁_ne, erase_insert (by simp [ha12',
        show a₁' ≠ b_cur from fun e ↦ disjoint_left.mp
          (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_cur_B)])]
      ext w; simp only [mem_insert, mem_singleton, mem_union]; clear * -; tauto
    rw [h_er2] at hs2
    have hy_ne_j : y ≠ j_oth := fun e ↦ hj_not_S (e ▸ mem_union_left _ (hYA_eq ▸ by simp))
    have hy'_ne_j : y' ≠ j_oth := fun e ↦ hj_not_S (e ▸ mem_union_right _ (hYB_eq ▸ by simp))
    have hs3 := tokenJump_to_base' (u := a₂') (v := y) hs2.isIndepSet_right hIs
      (disjoint_union_right.mpr
        ⟨hAB_disj_Is.mono_right (pair_sub (mem_union_left _ ha₂') (mem_union_right _ hb_cur_B)),
         disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
      (by simp) hyIs (mem_insert_of_mem (mem_union_left _ (hYA_eq ▸ by simp)))
      (fun w hw hne_a2 hadj ↦ by
        simp only [mem_union, mem_insert, mem_singleton] at hw
        rcases hw with (hw | hw) | (hw | hw) <;> subst w
        · exact (hne_a2 rfl).elim
        · exact not_adj_of_proj_pair hIsX hYB_eq (hfB.1 hb_cur_B) hyIs hx_ne_y.symm hy_ne_y'
            hadj.symm
        · exact not_adj_of_proj_pair hIsX hYC_eq hi₁ hyIs hx_ne_y.symm hy_ne_j hadj.symm
        · exact not_adj_of_proj_pair hIsX hYC_eq hi₂ hyIs hx_ne_y.symm hy_ne_j hadj.symm)
    have h_er3 : (({a₂', b_cur} ∪ {i₁, i₂} : Finset V).erase a₂') = {b_cur} ∪ {i₁, i₂} := by
      rw [erase_union_distrib, erase_insert (by simp [
        show a₂' ≠ b_cur from fun e ↦ disjoint_left.mp
          (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_cur_B)]),
        erase_eq_of_notMem (fun h ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂')
          (pair_sub hi₁ hi₂ h))]
    rw [h_er3] at hs3
    have hs4 := tokenJump_to_base' (u := b_cur) (v := y') hs3.isIndepSet_right hIs
      (disjoint_union_right.mpr
        ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr (hfB.1 hb_cur_B)),
         disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
      (by simp) hy'Is
      (mem_erase.mpr ⟨hy_ne_y'.symm, mem_insert_of_mem (mem_union_right _ (hYB_eq ▸ by simp))⟩)
      (fun w hw hne_bc hadj ↦ by
        simp only [mem_union, mem_insert, mem_singleton] at hw
        rcases hw with hw | (hw | hw) <;> subst w
        · exact (hne_bc rfl).elim
        · exact not_adj_of_proj_pair hIsX hYC_eq hi₁ hy'Is hx_ne_y'.symm hy'_ne_j hadj.symm
        · exact not_adj_of_proj_pair hIsX hYC_eq hi₂ hy'Is hx_ne_y'.symm hy'_ne_j hadj.symm)
    have h_er4 : (({b_cur} ∪ {i₁, i₂} : Finset V).erase b_cur) = {i₁, i₂} := by
      rw [erase_union_distrib, erase_singleton, empty_union,
        erase_eq_of_notMem (fun h ↦ disjoint_left.mp hAB_disj_C (mem_union_right _ hb_cur_B)
          (pair_sub hi₁ hi₂ h))]
    have h_R4 : I_s \ ((insert j_oth S_key).erase y).erase y' = I_s \ Y_C := by
      rw [hSkey_eq, hYC_eq]; ext w
      simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton]
      by_cases hwx : w = x
      · subst hwx; simp [hx_ne_y, hx_ne_y']
      · by_cases hwj : w = j_oth
        · subst hwj; simp [hy_ne_j.symm, hy'_ne_j.symm]
        · by_cases hwy : w = y
          · subst hwy; simp [hwx, hwj]
          · by_cases hwy' : w = y'
            · subst hwy'; simp [hwx, hwj]
            · simp [hwx, hwj, hwy, hwy']
    rw [h_er4, h_R4] at hs4
    exact (((hreach1.trans (.single hs1)).trans (.single hs2)).trans (.single hs3)).trans
      (.single hs4)

private lemma activate_twoTwo_case1_shared_j1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s Y₁ Y₂ Y_C Y_C' W₁ W₂ : Finset V}
    {x y₁ j₁ j₂ j₃ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X)
    (hne12 : Y₁ ≠ Y₂) (hneCC' : Y_C ≠ Y_C')
    (hCA : Y_C ≠ Y₁) (hCB : Y_C ≠ Y₂) (hC'A : Y_C' ≠ Y₁)
    (h1_5 : 5 ≤ (projClass G X Y₁).card) (h2_5 : 5 ≤ (projClass G X Y₂).card)
    (hY₁_eq : Y₁ = {x, y₁}) (hY₂_eq : Y₂ = {x, j₁})
    (hYC_eq : Y_C = {j₁, j₂}) (hYC'_eq : Y_C' = {j₁, j₃})
    (hx_ne_y₁ : x ≠ y₁) (hx_ne_j₁ : x ≠ j₁) (hy₁_ne_j₁ : y₁ ≠ j₁)
    (hx_ne_j₂ : x ≠ j₂)
    (hj₁Is : j₁ ∈ I_s) (hj₂Is : j₂ ∈ I_s) (hj₃Is : j₃ ∈ I_s)
    (hj12 : j₁ ≠ j₂) (hj13 : j₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C')
    (hi12 : i₁ ≠ i₂) (hi34 : i₃ ≠ i₄)
    (hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b)
    (hW₁ : W₁ ⊆ projClass G X Y₁) (hW₂ : W₂ ⊆ projClass G X Y₂)
    (hW₁i : G.IsIndepSet (W₁ : Set V)) (hW₂i : G.IsIndepSet (W₂ : Set V))
    (hW_anti : IsAnticomplete G W₁ W₂) (hW₁_le2 : W₁.card ≤ 2) (hW₂_le1 : W₂.card ≤ 1)
    (hW_card : W₁.card + W₂.card = (I_s ∩ (Y₁ ∪ Y₂)).card)
    (hreach0 : TokenJumpReachable G I_s ((I_s \ (Y₁ ∪ Y₂)) ∪ (W₁ ∪ W₂))) :
    TokenJumpReachable G I_s ((I_s \ ({j₁, j₂} : Finset V)) ∪ {i₁, i₂}) := by
  let K₁ : Finset V := insert j₁ (projClass G X Y_C ∪ projClass G X Y_C')
  let K₂ : Finset V := insert j₂ (projClass G X Y_C)
  have hdisj1 : Disjoint K₁ (projClass G X Y₁ ∪ Y₁) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases mem_insert.mp hw1 with rfl | hwCC'
    · rcases mem_union.mp hw2 with hC1 | hY1
      · exact not_mem_Is_of_proj hIsX hC1 hj₁Is
      · rw [hY₁_eq] at hY1; simp [hx_ne_j₁.symm, hy₁_ne_j₁.symm] at hY1
    · rcases mem_union.mp hwCC' with hwC | hwC'
      · exact (mem_union.mp hw2).elim (disjoint_left.mp (disjoint_projClass hCA) hwC)
          (fun hY1 ↦ (mem_projClass_iff.mp hwC).1 ((mem_twoClassKeys_iff.mp hY₁).1 hY1))
      · exact (mem_union.mp hw2).elim (disjoint_left.mp (disjoint_projClass hC'A) hwC')
          (fun hY1 ↦ (mem_projClass_iff.mp hwC').1 ((mem_twoClassKeys_iff.mp hY₁).1 hY1))
  have hdisj2 : Disjoint K₂ (projClass G X Y₂ ∪ Y₂) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases mem_insert.mp hw1 with rfl | hwC
    · rcases mem_union.mp hw2 with hC2 | hY2
      · exact not_mem_Is_of_proj hIsX hC2 hj₂Is
      · rw [hY₂_eq] at hY2; simp [hx_ne_j₂.symm, hj12.symm] at hY2
    · exact (mem_union.mp hw2).elim (disjoint_left.mp (disjoint_projClass hCB) hwC)
        (fun hY2 ↦ (mem_projClass_iff.mp hwC).1 ((mem_twoClassKeys_iff.mp hY₂).1 hY2))
  have hconn1 : (G.induce (K₁ : Set V)).Preconnected :=
    preconnected_induce_star_finset (c := j₁) (mem_insert_self _ _) fun u hu hne ↦ by
      rcases mem_insert.mp hu with rfl | huCC'
      · exact (hne rfl).elim
      · exact (mem_union.mp huCC').elim
          (fun h ↦ (adj_of_mem_projClass h (hYC_eq ▸ by simp)).symm)
          (fun h ↦ (adj_of_mem_projClass h (hYC'_eq ▸ by simp)).symm)
  have hconn2 : (G.induce (K₂ : Set V)).Preconnected :=
    preconnected_induce_star_finset (c := j₂) (mem_insert_self _ _) fun u hu hne ↦ by
      rcases mem_insert.mp hu with rfl | huC
      · exact (hne rfl).elim
      · exact (adj_of_mem_projClass huC (hYC_eq ▸ by simp)).symm
  obtain ⟨C₁', C₂', hC₁'sub, hC₁'card, hC₂'sub, hC₂'card, h12_anti, h1K_anti, h2K_anti⟩ :=
    lem_deletion2perclass_asym hG hY₁ hY₂ hne12
      (mem_insert_of_mem (mem_union_left _ hi₁)) (mem_insert_of_mem hi₁)
      hdisj1 hdisj2 hconn1 hconn2
  obtain ⟨a₁', a₂', _, _, W₁', W₂', ha₁', ha₂', _, _,
      _, _, _, _, hW₁'sub, _, _, hc2', _, _,
      hW'_sub, h12_disj_Is, hW'_card, hreach1⟩ :=
    align_pair_into_subsets hG hIsX hIs hY₁ hY₂ hne12 h1_5 h2_5 hC₁'sub hC₂'sub
      (by omega) (by omega) h12_anti hW₁ hW₂ hW₁i hW₂i hW_anti hW₁_le2 hW₂_le1 hW_card hreach0
  have hW₁'_C : W₁' ⊆ C₁' := hW₁'sub.trans (pair_sub ha₁' ha₂')
  set S_key := Y₁ ∪ Y₂
  set W' := W₁' ∪ W₂'
  have hSkey_eq : S_key = {x, y₁, j₁} := by
    ext w; dsimp [S_key]; rw [mem_union, hY₁_eq, hY₂_eq]
    simp only [mem_insert, mem_singleton]; clear * -; tauto
  have hj₁S : j₁ ∈ S_key := mem_union_right _ (hY₂_eq ▸ by simp)
  have hC₁'_anti_C : IsAnticomplete G C₁' (projClass G X Y_C) :=
    h1K_anti.mono Subset.rfl (subset_union_left.trans (subset_insert _ _))
  have hC₁'_anti_C' : IsAnticomplete G C₁' (projClass G X Y_C') :=
    h1K_anti.mono Subset.rfl (subset_union_right.trans (subset_insert _ _))
  have hC₂'_anti_C : IsAnticomplete G C₂' (projClass G X Y_C) :=
    h2K_anti.mono Subset.rfl (subset_insert _ _)
  have h12_no_C : ∀ w ∈ C₁' ∪ C₂', ∀ c ∈ projClass G X Y_C, ¬ G.Adj w c :=
    fun w hw c hc ↦ (mem_union.mp hw).elim
      (fun h ↦ (isAnticomplete_iff.mp hC₁'_anti_C).2 w h c hc)
      (fun h ↦ (isAnticomplete_iff.mp hC₂'_anti_C).2 w h c hc)
  have h12_disj_C : Disjoint (C₁' ∪ C₂') (projClass G X Y_C) :=
    disjoint_union_left.mpr ⟨(isAnticomplete_iff.mp hC₁'_anti_C).1,
      (isAnticomplete_iff.mp hC₂'_anti_C).1⟩
  have hpick_w₀ : ∃ w₀ ∈ W', W'.erase w₀ ⊆ C₁' := by
    by_cases hW₂_ne : W₂'.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hW₂_ne
      refine ⟨w₀, mem_union_right _ hw₀, fun w hw ↦ ?_⟩
      obtain ⟨hww₀, hwU⟩ := mem_erase.mp hw
      refine (mem_union.mp hwU).elim (fun h ↦ hW₁'_C h) fun h2 ↦ ?_
      have h1 : W₂'.card = 1 := le_antisymm (hc2' ▸ hW₂_le1) (card_pos.mpr ⟨w₀, hw₀⟩)
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1
      rw [hz_eq] at hw₀ h2
      exact (hww₀ ((mem_singleton.mp h2).trans (mem_singleton.mp hw₀).symm)).elim
    · rw [not_nonempty_iff_eq_empty] at hW₂_ne
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (show 0 < W'.card by
        rw [hW'_card]; exact card_pos.mpr ⟨j₁, mem_inter.mpr ⟨hj₁Is, hj₁S⟩⟩)
      refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
      have hw' := mem_of_mem_erase hw; dsimp [W'] at hw'; rw [hW₂_ne, union_empty] at hw'
      exact hW₁'_C hw'
  obtain ⟨w₀, hw₀, hWrem_C₁⟩ := hpick_w₀
  by_cases hj₂_y₁ : j₂ = y₁
  · subst hj₂_y₁
    have hj₂S : j₂ ∈ S_key := mem_union_left _ (hY₁_eq ▸ by simp)
    have h2_le : 2 ≤ W'.card := by
      rw [hW'_card, ← card_pair hj12]
      exact card_le_card (pair_sub (mem_inter.mpr ⟨hj₁Is, hj₁S⟩) (mem_inter.mpr ⟨hj₂Is, hj₂S⟩))
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (show 0 < (W'.erase w₀).card by
      have := card_erase_add_one hw₀; omega)
    have hs1 := tokenJump_in_add' (u := w₀) (v := i₁) (hreach1.isIndepSet_right hIs)
      (h12_disj_Is.mono_right hW'_sub) hw₀ (not_mem_Is_of_proj hIsX hi₁)
      (fun h ↦ disjoint_left.mp h12_disj_C (hW'_sub h) hi₁)
      (fun w hwIs hwS ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
        (fun e ↦ hwS (e ▸ hj₁S)) (fun e ↦ hwS (e ▸ hj₂S)))
      (fun w hw _ ↦ h12_no_C w (hW'_sub hw) i₁ hi₁)
    have hs2 := tokenJump_in_add' (u := w₁) (v := i₂) hs1.isIndepSet_right
      (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
        (h12_disj_Is.mono_right hW'_sub).mono_right (erase_subset _ _)⟩)
      (mem_insert_of_mem hw₁) (not_mem_Is_of_proj hIsX hi₂)
      (fun h ↦ (mem_insert.mp h).elim hi12.symm
        (fun h' ↦ disjoint_left.mp h12_disj_C (hW'_sub (mem_of_mem_erase h')) hi₂))
      (fun w hwIs hwS ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
        (fun e ↦ hwS (e ▸ hj₁S)) (fun e ↦ hwS (e ▸ hj₂S)))
      (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
        (fun e ↦ hi_nadj (e ▸ by simp) (by simp) hadj)
        (fun h' ↦ h12_no_C w (hW'_sub (mem_of_mem_erase h')) i₂ hi₂ hadj))
    set W_rem2 := (W'.erase w₀).erase w₁
    have h_er2 : insert i₂ ((insert i₁ (W'.erase w₀)).erase w₁) = W_rem2 ∪ {i₁, i₂} := by
      have hne : i₁ ≠ w₁ :=
        fun e ↦ disjoint_left.mp h12_disj_C (hW'_sub (mem_of_mem_erase hw₁)) (e ▸ hi₁)
      rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]
    rw [h_er2] at hs2
    have hWrem2_C₁ : W_rem2 ⊆ C₁' := (erase_subset _ _).trans hWrem_C₁
    set M := (I_s ∩ S_key) \ {j₁, j₂}
    have hM_sub_x : M ⊆ {x} := fun w hw ↦ by
      obtain ⟨hwIS, hw12⟩ := mem_sdiff.mp hw
      have hwS := (mem_inter.mp hwIS).2
      rw [hSkey_eq] at hwS; simp only [mem_insert, mem_singleton] at hwS hw12 ⊢
      clear * - hwS hw12; tauto
    have hM_card : M.card = W_rem2.card := by
      have hsub12 : ({j₁, j₂} : Finset V) ⊆ I_s ∩ S_key :=
        pair_sub (mem_inter.mpr ⟨hj₁Is, hj₁S⟩) (mem_inter.mpr ⟨hj₂Is, hj₂S⟩)
      have h1 := card_sdiff_add_card_eq_card hsub12
      have h2 := card_erase_add_one hw₁; have h3 := card_erase_add_one hw₀
      have h4 := card_pair hj12; dsimp [M, W_rem2] at *; omega
    have hreach2 := (hreach1.trans (.single hs1)).trans (.single hs2)
    have hret := return_at_most_two_twoTwoClean hIsX hIs (hreach2.isIndepSet_right hIs)
      hneCC' hYC_eq hYC'_eq hj₁S hj₃Is hj13 hj23 hi₁ hi₂ hi₃ hi₄ hi34 hi_nadj
      (disj_Is_of_sub_proj hIsX (hWrem2_C₁.trans hC₁'sub))
      ((isAnticomplete_iff.mp hC₁'_anti_C).1.mono_left hWrem2_C₁)
      ((isAnticomplete_iff.mp hC₁'_anti_C').1.mono_left hWrem2_C₁)
      (fun w hw ↦ (isAnticomplete_iff.mp hC₁'_anti_C').2 w (hWrem2_C₁ hw))
      (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_right)
      (by simp) (by simp) hM_card
      ((card_le_card hM_sub_x).trans (by simp))
    have hsdiff_fin : I_s \ (S_key \ M) = I_s \ {j₁, j₂} := by
      ext w; simp only [M, mem_sdiff, mem_inter, mem_insert, mem_singleton]
      by_cases hw1 : w = j₁
      · subst w; simp [hj₁S]
      · by_cases hw2 : w = j₂
        · subst w; simp [hj₂S]
        · simp only [hw1, hw2]; clear * - hw1 hw2; tauto
    exact hreach2.trans (hsdiff_fin ▸ hret)
  · have hj₂_not_S : j₂ ∉ S_key := by
      rw [hSkey_eq]; simp [hx_ne_j₂.symm, hj₂_y₁, hj12.symm]
    have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
      (h12_disj_Is.mono_right hW'_sub) hj₂Is hj₂_not_S (not_mem_Is_of_proj hIsX hi₁)
      (fun h ↦ disjoint_left.mp h12_disj_C (hW'_sub h) hi₁)
      (fun w hwIs hwS hne2 ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
        (fun e ↦ hwS (e ▸ hj₁S)) hne2)
      (fun w hw ↦ h12_no_C w (hW'_sub hw) i₁ hi₁)
    have hs2 := tokenJump_in_add' (u := w₀) (v := i₂) hs1.isIndepSet_right
      (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁, h12_disj_Is.mono_right hW'_sub⟩)
      (mem_insert_of_mem hw₀) (not_mem_Is_of_proj hIsX hi₂)
      (fun h ↦ (mem_insert.mp h).elim hi12.symm
        (fun h' ↦ disjoint_left.mp h12_disj_C (hW'_sub h') hi₂))
      (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
        (fun e ↦ hwR (mem_insert_of_mem (e ▸ hj₁S))) (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
      (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
        (fun e ↦ hi_nadj (e ▸ by simp) (by simp) hadj)
        (fun h' ↦ h12_no_C w (hW'_sub h') i₂ hi₂ hadj))
    set W_rem := W'.erase w₀
    have h_er2 : insert i₂ ((insert i₁ W').erase w₀) = W_rem ∪ {i₁, i₂} := by
      have hne : i₁ ≠ w₀ := fun e ↦ disjoint_left.mp h12_disj_C (hW'_sub hw₀) (e ▸ hi₁)
      rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]
    rw [h_er2] at hs2
    set M := (I_s ∩ S_key).erase j₁
    have hM_card : M.card = W_rem.card := by
      have h1 := card_erase_add_one (mem_inter.mpr ⟨hj₁Is, hj₁S⟩)
      have h2 := card_erase_add_one hw₀; dsimp [M, W_rem]; omega
    have hM_le2 : M.card ≤ 2 := by
      have h1 : M ⊆ S_key.erase j₁ := erase_subset_erase j₁ inter_subset_right
      have hS3 : S_key.card = 3 := by
        rw [hSkey_eq, card_insert_of_notMem (by simp [hx_ne_y₁, hx_ne_j₁]), card_pair hy₁_ne_j₁]
      have h2 := card_erase_add_one hj₁S
      exact (card_le_card h1).trans (by omega)
    have hreach2 := (hreach1.trans (.single hs1)).trans (.single hs2)
    have hret := return_at_most_two_twoTwoClean hIsX hIs (hreach2.isIndepSet_right hIs)
      hneCC' hYC_eq hYC'_eq (mem_insert_of_mem hj₁S) hj₃Is hj13 hj23 hi₁ hi₂ hi₃ hi₄ hi34 hi_nadj
      (disj_Is_of_sub_proj hIsX (hWrem_C₁.trans hC₁'sub))
      ((isAnticomplete_iff.mp hC₁'_anti_C).1.mono_left hWrem_C₁)
      ((isAnticomplete_iff.mp hC₁'_anti_C').1.mono_left hWrem_C₁)
      (fun w hw ↦ (isAnticomplete_iff.mp hC₁'_anti_C').2 w (hWrem_C₁ hw))
      ((erase_subset _ _).trans inter_subset_left)
      (fun w hw ↦ mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hw)).2)
      (notMem_erase j₁ _)
      (fun h ↦ hj₂_not_S (mem_inter.mp (mem_of_mem_erase h)).2)
      hM_card hM_le2
    have hsdiff_fin : I_s \ (insert j₂ S_key \ M) = I_s \ {j₁, j₂} := by
      ext w; simp only [M, mem_sdiff, mem_insert, mem_erase, mem_inter, mem_singleton]
      by_cases hw1 : w = j₁
      · subst w; simp [hj₁S]
      · by_cases hw2 : w = j₂
        · subst w; simp [hj₂_not_S]
        · simp only [ne_eq, hw1, hw2]; clear * - hw1 hw2; tauto
    exact hreach2.trans (hsdiff_fin ▸ hret)

/-- Phase 3 activation for $(2,2)$-clean independent sets in Lemma `\label{lem:locked_classes3}`:
if both witness classes `Y_C, Y_{C'}` (sharing key vertex `x_sh`) are locked in `I_s` and some
$2$-class of size at least `5` sharing a key vertex with another $2$-class of size at least `5` can
be unlocked from `I_s`, then `I_s` reconfigures to `(I_s.erase j₁).erase j₂ ∪ {i₁, i₂}`. -/
theorem unlock_pair_five_activate_twoTwoClean {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I Y_C Y_C' : Finset V} {x_sh j₁ j₂ i₁ i₂ i₃ i₄ : V}
    (hIsX : I_s ⊆ X) (hIs : G.IsIndepSet (I_s : Set V))
    (hYC : Y_C ∈ twoClassKeys G X) (hYC' : Y_C' ∈ twoClassKeys G X) (hneCC' : Y_C ≠ Y_C')
    (hxC : x_sh ∈ Y_C) (hxC' : x_sh ∈ Y_C')
    (hYClock : Y_C ⊆ I_s) (hYC'lock : Y_C' ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y_C) (hi₂ : i₂ ∈ projClass G X Y_C)
    (hi₃ : i₃ ∈ projClass G X Y_C') (hi₄ : i₄ ∈ projClass G X Y_C')
    (hi₃I : i₃ ∈ I) (hi₄I : i₄ ∈ I) (hi₃₄ : i₃ ≠ i₄)
    (hcan : ∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y).card ∧
      (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y').card ∧ (Y ∩ Y').Nonempty) ∧
      CanUnlock G I_s Y) :
    TokenJumpReachable G I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  obtain ⟨_, hIind, _, _, _, _, hi₁I, hi₂I, hi₁₂, _⟩ := isWeaklyGreedyWith_iff.mp hwg
  have hYC_pair := keyPair_eq_of_wg hYC hYClock hwg hi₁
  obtain ⟨jb, hjbC, hjb_ne_x, hYC_eq⟩ := pair_eq_of_mem_two (mem_twoClassKeys_iff.mp hYC).2.1 hxC
  obtain ⟨j₃, hj₃C', hj₃_ne_x, hYC'_eq⟩ :=
    pair_eq_of_mem_two (mem_twoClassKeys_iff.mp hYC').2.1 hxC'
  have hx_sh_Is : x_sh ∈ I_s := hYClock hxC
  have hjbIs : jb ∈ I_s := hYClock hjbC
  have hj₃Is : j₃ ∈ I_s := hYC'lock hj₃C'
  have hjb_ne_j₃ : jb ≠ j₃ := fun e ↦ hneCC' (by rw [hYC_eq, hYC'_eq, e])
  have her_eq : (I_s.erase j₁).erase j₂ = I_s \ ({x_sh, jb} : Finset V) := by
    have hpair : ({j₁, j₂} : Finset V) = {x_sh, jb} := hYC_pair.symm.trans hYC_eq
    rw [← hpair]; ext w
    simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton, ne_eq]
    clear * -; tauto
  rw [her_eq, ← hYC_eq]
  have hi_nadj : ∀ {a b : V}, a ∈ ({i₁, i₂, i₃, i₄} : Finset V) →
      b ∈ ({i₁, i₂, i₃, i₄} : Finset V) → ¬ G.Adj a b := fun ha hb hadj ↦ by
    have hI : ∀ z ∈ ({i₁, i₂, i₃, i₄} : Finset V), z ∈ I := fun _ hz ↦ by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    exact hIind (hI _ ha) (hI _ hb) hadj.ne hadj
  have hbridge : TokenJumpReachable G ((I_s \ Y_C') ∪ {i₃, i₄}) ((I_s \ Y_C) ∪ {i₁, i₂}) := by
    rw [hYC'_eq, hYC_eq]
    exact bridge_C'_to_C hIsX hIs hneCC' hYC_eq hYC'_eq hjbIs hj₃Is hjb_ne_x.symm hj₃_ne_x.symm
      hjb_ne_j₃ hi₁ hi₂ hi₃ hi₄ hi₁₂ hi₃₄ hi_nadj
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
    · by_cases hC'A : Y_C' = Y_A
      · obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
          hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
        exact (hC'A ▸ activate_when_eq_first hG hIsX hIs hYA hYB hAB_ne hA5 hB5 hYA_eq hYB_eq
          hy_ne_y' hx_ne_y' (hC'A ▸ hYC'lock) (hC'A ▸ hi₃) (hC'A ▸ hi₄) hi₃₄
          (hIind hi₃I hi₄I hi₃₄) hW₁ hW₂ hW₁i hW₂i hW_anti hle1 hle2 hcard hreach0).trans hbridge
      · by_cases hC'B : Y_C' = Y_B
        · obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
            hsym Y_B Y_A (Or.inr ⟨rfl, rfl⟩)
          exact (hC'B ▸ activate_when_eq_first hG hIsX hIs hYB hYA hAB_ne.symm hB5 hA5 hYB_eq
            hYA_eq hy_ne_y'.symm hx_ne_y (hC'B ▸ hYC'lock) (hC'B ▸ hi₃) (hC'B ▸ hi₄) hi₃₄
            (hIind hi₃I hi₄I hi₃₄) hW₁ hW₂ hW₁i hW₂i hW_anti hle1 hle2 hcard hreach0).trans hbridge
        · by_cases hx_YC : x ∈ Y_C
          · obtain ⟨W_A, W_B, hWA, hWB, hWAi, hWBi, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
              hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
            obtain ⟨j_oth, hj_oth_YC, hj_oth_ne, hYC_x⟩ :=
              pair_eq_of_mem_two (mem_twoClassKeys_iff.mp hYC).2.1 hx_YC
            exact activate_twoTwo_shared_key_in_target hG hIsX hIs hYA hYB hYC hAB_ne hCA hCB
              hA5 hB5 hYA_eq hYB_eq hYC_x hx_ne_y hx_ne_y' hy_ne_y' (hYClock hx_YC)
              (hYClock hj_oth_YC) hj_oth_ne.symm hi₁ hi₂ hi₁₂ (hIind hi₁I hi₂I hi₁₂) hWA hWB
              hWAi hWBi hW_anti hle1 hle2 hcard hreach0
          · by_cases hx_YC' : x ∈ Y_C'
            · obtain ⟨W_A, W_B, hWA, hWB, hWAi, hWBi, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
                hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
              obtain ⟨j_oth, hj_oth_YC', hj_oth_ne, hYC'_x⟩ :=
                pair_eq_of_mem_two (mem_twoClassKeys_iff.mp hYC').2.1 hx_YC'
              exact (activate_twoTwo_shared_key_in_target hG hIsX hIs hYA hYB hYC' hAB_ne hC'A hC'B
                hA5 hB5 hYA_eq hYB_eq hYC'_x hx_ne_y hx_ne_y' hy_ne_y' (hYC'lock hx_YC')
                (hYC'lock hj_oth_YC') hj_oth_ne.symm hi₃ hi₄ hi₃₄ (hIind hi₃I hi₄I hi₃₄) hWA hWB
                hWAi hWBi hW_anti hle1 hle2 hcard hreach0).trans hbridge
            · have hx_ne_sh : x ≠ x_sh := fun e ↦ hx_YC (e ▸ hxC)
              have hx_ne_jb : x ≠ jb := fun e ↦ hx_YC (hYC_eq ▸ e ▸ by simp)
              have hx_ne_j3 : x ≠ j₃ := fun e ↦ hx_YC' (hYC'_eq ▸ e ▸ by simp)
              by_cases hsh_y : x_sh = y
              · subst hsh_y
                obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
                  hsym Y_B Y_A (Or.inr ⟨rfl, rfl⟩)
                rw [hYC_eq]
                exact activate_twoTwo_case1_shared_j1 hG hIsX hIs hYB hYA hAB_ne.symm
                  hneCC' hCB hCA hC'B hB5 hA5 hYB_eq hYA_eq hYC_eq hYC'_eq
                  hx_ne_y' hx_ne_y hy_ne_y'.symm hx_ne_jb hx_sh_Is hjbIs hj₃Is
                  hjb_ne_x.symm hj₃_ne_x.symm hjb_ne_j₃ hi₁ hi₂ hi₃ hi₄ hi₁₂ hi₃₄ hi_nadj
                  hW₁ hW₂ hW₁i hW₂i hW_anti hle1 hle2 hcard hreach0
              · by_cases hsh_y' : x_sh = y'
                · subst hsh_y'
                  obtain ⟨W₁, W₂, hW₁, hW₂, hW₁i, hW₂i, hW_anti, hle1, hle2, hcard, hreach0⟩ :=
                    hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
                  rw [hYC_eq]
                  exact activate_twoTwo_case1_shared_j1 hG hIsX hIs hYA hYB hAB_ne
                    hneCC' hCA hCB hC'A hA5 hB5 hYA_eq hYB_eq hYC_eq hYC'_eq
                    hx_ne_y hx_ne_y' hy_ne_y' hx_ne_jb hx_sh_Is hjbIs hj₃Is
                    hjb_ne_x.symm hj₃_ne_x.symm hjb_ne_j₃ hi₁ hi₂ hi₃ hi₄ hi₁₂ hi₃₄ hi_nadj
                    hW₁ hW₂ hW₁i hW₂i hW_anti hle1 hle2 hcard hreach0
                · obtain ⟨W_A, W_B, hWA, hWB, hWAi, hWBi, hW_anti, hWA_le2, hWB_le1, hW_card,
                      hreach0⟩ := hsym Y_A Y_B (Or.inl ⟨rfl, rfl⟩)
                  let K : Finset V := insert x_sh (projClass G X Y_C ∪ projClass G X Y_C')
                  have hK_disj : Disjoint K (projClass G X Y_A ∪ projClass G X Y_B ∪ Y_A ∪ Y_B)
                    := by
                    rw [Finset.disjoint_left]; intro w hwK hwAB
                    rcases mem_insert.mp hwK with rfl | hwCC'
                    · simp only [mem_union] at hwAB
                      rcases hwAB with ((hA | hB) | hYA') | hYB'
                      · exact not_mem_Is_of_proj hIsX hA hx_sh_Is
                      · exact not_mem_Is_of_proj hIsX hB hx_sh_Is
                      · rw [hYA_eq] at hYA'; simp [hx_ne_sh.symm, hsh_y] at hYA'
                      · rw [hYB_eq] at hYB'; simp [hx_ne_sh.symm, hsh_y'] at hYB'
                    · rcases mem_union.mp hwCC' with hwC | hwC'
                      · simp only [mem_union] at hwAB
                        rcases hwAB with ((hA | hB) | hYA') | hYB'
                        · exact disjoint_left.mp (disjoint_projClass hCA) hwC hA
                        · exact disjoint_left.mp (disjoint_projClass hCB) hwC hB
                        · exact (mem_projClass_iff.mp hwC).1 ((mem_twoClassKeys_iff.mp hYA).1 hYA')
                        · exact (mem_projClass_iff.mp hwC).1 ((mem_twoClassKeys_iff.mp hYB).1 hYB')
                      · simp only [mem_union] at hwAB
                        rcases hwAB with ((hA | hB) | hYA') | hYB'
                        · exact disjoint_left.mp (disjoint_projClass hC'A) hwC' hA
                        · exact disjoint_left.mp (disjoint_projClass hC'B) hwC' hB
                        · exact (mem_projClass_iff.mp hwC').1 ((mem_twoClassKeys_iff.mp hYA).1 hYA')
                        · exact (mem_projClass_iff.mp hwC').1 ((mem_twoClassKeys_iff.mp hYB).1 hYB')
                  have hK_conn : (G.induce (K : Set V)).Preconnected :=
                    preconnected_induce_star_finset (c := x_sh) (mem_insert_self _ _)
                      fun u hu hne ↦ by
                        rcases mem_insert.mp hu with rfl | huCC'
                        · exact (hne rfl).elim
                        · exact (mem_union.mp huCC').elim
                            (fun h ↦ (adj_of_mem_projClass h hxC).symm)
                            (fun h ↦ (adj_of_mem_projClass h hxC').symm)
                  obtain ⟨A₁, B₁, hA₁sub, hA₁card, hB₁sub, hB₁card, hAB_f_anti, hAK_anti,
                      hBK_anti⟩ := lem_deletion2perclass_upd_a hG hYA hYB hAB_ne hK_disj hK_conn
                  obtain ⟨a₁', a₂', b₁', b₂', W_A', W_B', ha₁', ha₂', ha12', _,
                      hb₁', hb₂', hb12', hbnadj', hWA'sub, hWB'sub, hcA', hcB', h4ind, _,
                      hW'_sub, hAB_disj_Is, hW'_card, hreach1⟩ :=
                    align_pair_into_subsets hG hIsX hIs hYA hYB hAB_ne hA5 hB5 hA₁sub hB₁sub
                      (by omega) (by omega) hAB_f_anti hWA hWB hWAi hWBi hW_anti hWA_le2 hWB_le1
                      hW_card hreach0
                  have hWB'_1 : W_B' ⊆ B₁ := hWB'sub.trans (pair_sub hb₁' hb₂')
                  set S_key := Y_A ∪ Y_B
                  set W' := W_A' ∪ W_B'
                  have hSkey_eq : S_key = {x, y, y'} := by
                    ext w; dsimp [S_key]; rw [mem_union, hYA_eq, hYB_eq]
                    simp only [mem_insert, mem_singleton]; clear * -; tauto
                  have hSkey_card : S_key.card = 3 := by
                    rw [hSkey_eq, card_insert_of_notMem (by simp [hx_ne_y, hx_ne_y']),
                      card_pair hy_ne_y']
                  have hsh_not_S : x_sh ∉ S_key := by
                    rw [hSkey_eq]; simp [hx_ne_sh.symm, hsh_y, hsh_y']
                  have hAB_no_CC' : ∀ w ∈ A₁ ∪ B₁,
                      ∀ c ∈ projClass G X Y_C ∪ projClass G X Y_C', ¬ G.Adj w c :=
                    fun w hw c hc ↦ (mem_union.mp hw).elim
                      (fun h ↦ (isAnticomplete_iff.mp hAK_anti).2 w h c (mem_insert_of_mem hc))
                      (fun h ↦ (isAnticomplete_iff.mp hBK_anti).2 w h c (mem_insert_of_mem hc))
                  have hAB_disj_C : Disjoint (A₁ ∪ B₁) (projClass G X Y_C) :=
                    disjoint_left.mpr fun w hw hc ↦ (mem_union.mp hw).elim
                      (fun h ↦ disjoint_left.mp (isAnticomplete_iff.mp hAK_anti).1 h
                        (mem_insert_of_mem (mem_union_left _ hc)))
                      (fun h ↦ disjoint_left.mp (isAnticomplete_iff.mp hBK_anti).1 h
                        (mem_insert_of_mem (mem_union_left _ hc)))
                  have hAB_disj_C' : Disjoint (A₁ ∪ B₁) (projClass G X Y_C') :=
                    disjoint_left.mpr fun w hw hc ↦ (mem_union.mp hw).elim
                      (fun h ↦ disjoint_left.mp (isAnticomplete_iff.mp hAK_anti).1 h
                        (mem_insert_of_mem (mem_union_right _ hc)))
                      (fun h ↦ disjoint_left.mp (isAnticomplete_iff.mp hBK_anti).1 h
                        (mem_insert_of_mem (mem_union_right _ hc)))
                  rw [hYC_eq]
                  by_cases hjbS : jb ∈ S_key
                  · obtain ⟨w₀, hw₀⟩ := card_pos.mp (show 0 < W'.card by
                      rw [hW'_card]; exact card_pos.mpr ⟨jb, mem_inter.mpr ⟨hjbIs, hjbS⟩⟩)
                    have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
                      (hAB_disj_Is.mono_right hW'_sub) hx_sh_Is hsh_not_S
                      (not_mem_Is_of_proj hIsX hi₁)
                      (fun h ↦ disjoint_left.mp hAB_disj_C (hW'_sub h) hi₁)
                      (fun w hwIs hwS hne_sh ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs hne_sh
                        (fun e ↦ hwS (e ▸ hjbS)))
                      (fun w hw ↦ hAB_no_CC' w (hW'_sub hw) i₁ (mem_union_left _ hi₁))
                    have hs2 := tokenJump_in_add' (u := w₀) (v := i₂) hs1.isIndepSet_right
                      (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                        hAB_disj_Is.mono_right hW'_sub⟩)
                      (mem_insert_of_mem hw₀) (not_mem_Is_of_proj hIsX hi₂)
                      (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
                        (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub h') hi₂))
                      (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
                        (fun e ↦ hwR (e ▸ mem_insert_self _ _))
                        (fun e ↦ hwR (mem_insert_of_mem (e ▸ hjbS))))
                      (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
                        (fun e ↦ hi_nadj (e ▸ by simp) (by simp) hadj)
                        (fun h' ↦ hAB_no_CC' w (hW'_sub h') i₂ (mem_union_left _ hi₂) hadj))
                    set W_rem := W'.erase w₀
                    have h_er2 : insert i₂ ((insert i₁ W').erase w₀) = W_rem ∪ {i₁, i₂} := by
                      have hne : i₁ ≠ w₀ :=
                        fun e ↦ disjoint_left.mp hAB_disj_C (hW'_sub hw₀) (e ▸ hi₁)
                      rw [erase_insert_of_ne hne, insert_comm, union_insert, union_singleton]
                    rw [h_er2] at hs2
                    set M := (I_s ∩ S_key).erase jb
                    have hM_card : M.card = W_rem.card := by
                      have h1 := card_erase_add_one (mem_inter.mpr ⟨hjbIs, hjbS⟩)
                      have h2 := card_erase_add_one hw₀; dsimp [M, W_rem]; omega
                    have hM_le2 : M.card ≤ 2 := by
                      have h1 : M ⊆ S_key.erase jb := erase_subset_erase jb inter_subset_right
                      have h2 := card_erase_add_one hjbS
                      exact (card_le_card h1).trans (by omega)
                    have hreach2 := (hreach1.trans (.single hs1)).trans (.single hs2)
                    have hWrem_sub : W_rem ⊆ A₁ ∪ B₁ := (erase_subset _ _).trans hW'_sub
                    have hret := return_at_most_two_twoTwoClean hIsX hIs
                      (hreach2.isIndepSet_right hIs) hneCC' hYC_eq hYC'_eq (mem_insert_self _ _)
                      hj₃Is hj₃_ne_x.symm hjb_ne_j₃ hi₁ hi₂ hi₃ hi₄ hi₃₄ hi_nadj
                      (hAB_disj_Is.mono_right hWrem_sub) (hAB_disj_C.mono_left hWrem_sub)
                      (hAB_disj_C'.mono_left hWrem_sub)
                      (fun w hw c hc ↦ hAB_no_CC' w (hWrem_sub hw) c (mem_union_right _ hc))
                      ((erase_subset _ _).trans inter_subset_left)
                      (fun w hw ↦ mem_insert_of_mem (mem_inter.mp (mem_of_mem_erase hw)).2)
                      (fun h ↦ hsh_not_S (mem_inter.mp (mem_of_mem_erase h)).2)
                      (notMem_erase jb _) hM_card hM_le2
                    have hsdiff_fin : I_s \ (insert x_sh S_key \ M) = I_s \ {x_sh, jb} := by
                      ext w; simp only [M, mem_sdiff, mem_insert, mem_erase, mem_inter,
                        mem_singleton]
                      by_cases hw1 : w = x_sh
                      · subst w; simp [hsh_not_S]
                      · by_cases hw2 : w = jb
                        · subst w; simp [hjbS]
                        · simp only [ne_eq, hw1, hw2]; clear * - hw1 hw2; tauto
                    exact hreach2.trans (hsdiff_fin ▸ hret)
                  · by_cases hm2 : (I_s ∩ S_key).card ≤ 2
                    · have heq4 : ({a₁', a₂', b₁', b₂'} : Finset V) = {a₁', a₂'} ∪ {b₁', b₂'} := by
                        rw [insert_union, singleton_union]
                      have h4card : ({a₁', a₂', b₁', b₂'} : Finset V).card = 4 := by
                        have hdisj : Disjoint ({a₁', a₂'} : Finset V) {b₁', b₂'} :=
                          (isAnticomplete_iff.mp hAB_f_anti).1.mono
                            (pair_sub ha₁' ha₂') (pair_sub hb₁' hb₂')
                        rw [heq4, card_union_of_disjoint hdisj, card_pair ha12', card_pair hb12']
                      have hW'_sub4 : W' ⊆ {a₁', a₂', b₁', b₂'} :=
                        heq4 ▸ union_subset_union hWA'sub hWB'sub
                      obtain ⟨w_ex, hw_ex⟩ := card_pos.mp
                        (show 0 < ({a₁', a₂', b₁', b₂'} \ W').card by
                          have := card_sdiff_add_card_eq_card hW'_sub4; omega)
                      obtain ⟨hw_ex4, hw_ex_notW⟩ := mem_sdiff.mp hw_ex
                      have hw_ex_AB : w_ex ∈ A₁ ∪ B₁ := by
                        simp only [mem_insert, mem_singleton] at hw_ex4
                        rcases hw_ex4 with hw | hw | hw | hw <;> subst w_ex
                        exacts [mem_union_left _ ha₁', mem_union_left _ ha₂',
                          mem_union_right _ hb₁', mem_union_right _ hb₂']
                      have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
                        (hAB_disj_Is.mono_right hW'_sub) hx_sh_Is hsh_not_S
                        (disjoint_right.mp hAB_disj_Is hw_ex_AB) hw_ex_notW
                        (fun w hwIs hwS _ hadj ↦ by
                          rcases mem_union.mp hw_ex_AB with hA | hB
                          · exact hwS (mem_union_left _
                              ((adj_iff_mem_of_mem_projClass (hA₁sub hA) (hIsX hwIs)).mp hadj.symm))
                          · exact hwS (mem_union_right _
                              ((adj_iff_mem_of_mem_projClass (hB₁sub hB)
                                (hIsX hwIs)).mp hadj.symm)))
                        (fun w hw hadj ↦ h4ind (hW'_sub4 hw) hw_ex4 hadj.ne hadj)
                      have hs2 := tokenJump_from_base' hs1.isIndepSet_right
                        (disjoint_insert_right.mpr ⟨disjoint_right.mp hAB_disj_Is hw_ex_AB,
                          hAB_disj_Is.mono_right hW'_sub⟩)
                        hjbIs (fun h ↦ (mem_insert.mp h).elim hjb_ne_x hjbS)
                        (not_mem_Is_of_proj hIsX hi₁)
                        (fun h ↦ (mem_insert.mp h).elim
                          (fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₁))
                          (fun h' ↦ disjoint_left.mp hAB_disj_C (hW'_sub h') hi₁))
                        (fun w hwIs hwR hne_jb ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
                          (fun e ↦ hwR (e ▸ mem_insert_self _ _)) hne_jb)
                        (fun w hw ↦ (mem_insert.mp hw).elim
                          (fun e ↦ e ▸ hAB_no_CC' w_ex hw_ex_AB i₁ (mem_union_left _ hi₁))
                          (fun h' ↦ hAB_no_CC' w (hW'_sub h') i₁ (mem_union_left _ hi₁)))
                      have hs3 := tokenJump_in_add' (u := w_ex) (v := i₂) hs2.isIndepSet_right
                        (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                          disjoint_insert_right.mpr ⟨disjoint_right.mp hAB_disj_Is hw_ex_AB,
                            hAB_disj_Is.mono_right hW'_sub⟩⟩)
                        (mem_insert_of_mem (mem_insert_self _ _)) (not_mem_Is_of_proj hIsX hi₂)
                        (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm fun h' ↦ (mem_insert.mp h').elim
                          (fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₂))
                          (fun h'' ↦ disjoint_left.mp hAB_disj_C (hW'_sub h'') hi₂))
                        (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
                          (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                          (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
                        (fun w hw hwe hadj ↦ (mem_insert.mp hw).elim
                          (fun e ↦ hi_nadj (e ▸ by simp) (by simp) hadj)
                          (fun h' ↦ (mem_insert.mp h').elim (fun e ↦ (hwe e).elim)
                            (fun h'' ↦ hAB_no_CC' w (hW'_sub h'') i₂ (mem_union_left _ hi₂) hadj)))
                      have h_eq3 : insert i₂ ((insert i₁ (insert w_ex W')).erase w_ex) =
                          W' ∪ {i₁, i₂} := by
                        have hne1 : i₁ ≠ w_ex :=
                          fun e ↦ disjoint_left.mp hAB_disj_C hw_ex_AB (e ▸ hi₁)
                        rw [erase_insert_of_ne hne1, erase_insert hw_ex_notW, insert_comm,
                          union_insert, union_singleton]
                      rw [h_eq3] at hs3
                      have hreach2 :=
                        ((hreach1.trans (.single hs1)).trans (.single hs2)).trans (.single hs3)
                      have hret := return_at_most_two_twoTwoClean (M := I_s ∩ S_key) hIsX hIs
                        (hreach2.isIndepSet_right hIs) hneCC' hYC_eq hYC'_eq
                        (mem_insert_of_mem (mem_insert_self _ _)) hj₃Is hj₃_ne_x.symm hjb_ne_j₃
                        hi₁ hi₂ hi₃ hi₄ hi₃₄ hi_nadj
                        (hAB_disj_Is.mono_right hW'_sub) (hAB_disj_C.mono_left hW'_sub)
                        (hAB_disj_C'.mono_left hW'_sub)
                        (fun w hw c hc ↦ hAB_no_CC' w (hW'_sub hw) c (mem_union_right _ hc))
                        inter_subset_left
                        (fun w hw ↦ mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hw).2))
                        (fun h ↦ hsh_not_S (mem_inter.mp h).2)
                        (fun h ↦ hjbS (mem_inter.mp h).2) hW'_card.symm hm2
                      have hsdiff_fin :
                          I_s \ (insert jb (insert x_sh S_key) \ (I_s ∩ S_key)) =
                            I_s \ {x_sh, jb} := by
                        ext w; simp only [mem_sdiff, mem_insert, mem_inter, mem_singleton]
                        by_cases hw1 : w = x_sh
                        · subst w; simp [hsh_not_S]
                        · by_cases hw2 : w = jb
                          · subst w; simp [hjbS]
                          · simp only [hw1, hw2]; clear * - hw1 hw2; tauto
                      exact hreach2.trans (hsdiff_fin ▸ hret)
                    · have hm3 : (I_s ∩ S_key).card = 3 := by
                        have := card_le_card (inter_subset_right : I_s ∩ S_key ⊆ S_key); omega
                      have hS_sub_Is : S_key ⊆ I_s :=
                        (eq_of_subset_of_card_le (inter_subset_right : I_s ∩ S_key ⊆ S_key)
                          (by omega)) ▸ inter_subset_left
                      have hcA2 : W_A'.card = 2 := by rw [hcA']; omega
                      have hcB1 : W_B'.card = 1 := by rw [hcB']; omega
                      have hWA'_eq : W_A' = {a₁', a₂'} :=
                        eq_of_subset_of_card_le hWA'sub (by rw [card_pair ha12']; omega)
                      obtain ⟨b_cur, hb_cur_eq⟩ := card_eq_one.mp hcB1
                      have hb_cur_B : b_cur ∈ B₁ := hWB'_1 (hb_cur_eq ▸ by simp)
                      have hW'_eq : W' = {a₁', a₂', b_cur} := by
                        dsimp only [W']; rw [hWA'_eq, hb_cur_eq, insert_union, singleton_union]
                      rw [hW'_eq] at hreach1
                      have h3_AB : ({a₁', a₂', b_cur} : Finset V) ⊆ A₁ ∪ B₁ := hW'_eq ▸ hW'_sub
                      obtain ⟨b_free, hb_free_pair, hb_free_ne⟩ :
                          ∃ bf ∈ ({b₁', b₂'} : Finset V), bf ≠ b_cur :=
                        if h1 : b₁' = b_cur then ⟨b₂', by simp, h1 ▸ hb12'.symm⟩
                        else ⟨b₁', by simp, h1⟩
                      have hb_free_B : b_free ∈ B₁ := pair_sub hb₁' hb₂' hb_free_pair
                      have hbnadj_cf : ¬ G.Adj b_cur b_free :=
                        (isIndepSet_pair' hbnadj') (hWB'sub (hb_cur_eq ▸ by simp))
                          hb_free_pair hb_free_ne.symm
                      have hs1 := tokenJump_from_base' (hreach1.isIndepSet_right hIs)
                        (hAB_disj_Is.mono_right h3_AB) hx_sh_Is hsh_not_S
                        (not_mem_Is_of_proj hIsX (hB₁sub hb_free_B))
                        (by simp [hb_free_ne,
                          show b_free ≠ a₁' from fun e ↦ disjoint_left.mp
                            (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_free_B),
                          show b_free ≠ a₂' from fun e ↦ disjoint_left.mp
                            (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_free_B)])
                        (fun w hwIs hwS _ hadj ↦ hwS (mem_union_right _
                          ((adj_iff_mem_of_mem_projClass (hB₁sub hb_free_B) (hIsX hwIs)).mp
                            hadj.symm)))
                        (fun w hw hadj ↦ by
                          simp only [mem_insert, mem_singleton] at hw
                          rcases hw with hw | hw | hw <;> subst w
                          · exact (isAnticomplete_iff.mp hAB_f_anti).2 a₁' ha₁' b_free hb_free_B
                              hadj
                          · exact (isAnticomplete_iff.mp hAB_f_anti).2 a₂' ha₂' b_free hb_free_B
                              hadj
                          · exact hbnadj_cf hadj)
                      have h4_AB : ({b_free, a₁', a₂', b_cur} : Finset V) ⊆ A₁ ∪ B₁ :=
                        fun w hw ↦ by
                          simp only [mem_insert, mem_singleton] at hw
                          rcases hw with hw | hw | hw | hw <;> subst w
                          exacts [mem_union_right _ hb_free_B, mem_union_left _ ha₁',
                            mem_union_left _ ha₂', mem_union_right _ hb_cur_B]
                      have hs2 := tokenJump_from_base' hs1.isIndepSet_right
                        (hAB_disj_Is.mono_right h4_AB) hjbIs
                        (fun h ↦ (mem_insert.mp h).elim hjb_ne_x hjbS)
                        (not_mem_Is_of_proj hIsX hi₁)
                        (fun h ↦ disjoint_left.mp hAB_disj_C (h4_AB h) hi₁)
                        (fun w hwIs hwR hne_jb ↦ not_adj_of_proj_pair hIsX hYC_eq hi₁ hwIs
                          (fun e ↦ hwR (e ▸ mem_insert_self _ _)) hne_jb)
                        (fun w hw ↦ hAB_no_CC' w (h4_AB hw) i₁ (mem_union_left _ hi₁))
                      have hs3 := tokenJump_in_add' (u := b_free) (v := i₂) hs2.isIndepSet_right
                        (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₁,
                          hAB_disj_Is.mono_right h4_AB⟩)
                        (by simp) (not_mem_Is_of_proj hIsX hi₂)
                        (fun h ↦ (mem_insert.mp h).elim hi₁₂.symm
                          (fun h' ↦ disjoint_left.mp hAB_disj_C (h4_AB h') hi₂))
                        (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC_eq hi₂ hwIs
                          (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                          (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
                        (fun w hw _ hadj ↦ (mem_insert.mp hw).elim
                          (fun e ↦ hi_nadj (e ▸ by simp) (by simp) hadj)
                          (fun h' ↦ hAB_no_CC' w (h4_AB h') i₂ (mem_union_left _ hi₂) hadj))
                      have h_er3 :
                          insert i₂ ((insert i₁ ({b_free, a₁', a₂', b_cur} : Finset V)).erase
                            b_free) = {a₁'} ∪ ({a₂', b_cur} ∪ {i₁, i₂}) := by
                        have hne1 : i₁ ≠ b_free :=
                          fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_right _ hb_free_B)
                            (e ▸ hi₁)
                        have hbf_not : b_free ∉ ({a₁', a₂', b_cur} : Finset V) := by
                          simp [hb_free_ne,
                            show b_free ≠ a₁' from fun e ↦ disjoint_left.mp
                              (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_free_B),
                            show b_free ≠ a₂' from fun e ↦ disjoint_left.mp
                              (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_free_B)]
                        rw [erase_insert_of_ne hne1, erase_insert hbf_not]
                        ext w; simp only [mem_insert, mem_singleton, mem_union]; clear * -; tauto
                      rw [h_er3] at hs3
                      have hreach2 :=
                        ((hreach1.trans (.single hs1)).trans (.single hs2)).trans (.single hs3)
                      by_cases hj₃S : j₃ ∈ S_key
                      · have hs4 := tokenJump_in_add' (u := a₁') (v := i₃)
                          (hreach2.isIndepSet_right hIs)
                          (disjoint_union_right.mpr ⟨disj_Is_of_sub_proj hIsX
                            (singleton_subset_iff.mpr (hA₁sub ha₁')),
                            disjoint_union_right.mpr ⟨hAB_disj_Is.mono_right
                              (pair_sub (mem_union_left _ ha₂') (mem_union_right _ hb_cur_B)),
                              disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩⟩)
                          (by simp) (not_mem_Is_of_proj hIsX hi₃)
                          (fun h ↦ by
                            simp only [mem_union, mem_insert, mem_singleton] at h
                            rcases h with rfl | (rfl | rfl) | (rfl | rfl)
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₁') hi₃
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₂') hi₃
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_right _ hb_cur_B) hi₃
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₁ hi₃
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₂ hi₃)
                          (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ hwIs
                            (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                            (fun e ↦ hwR (mem_insert_of_mem (mem_insert_of_mem (e ▸ hj₃S)))))
                          (fun w hw _ hadj ↦ by
                            simp only [mem_union, mem_insert, mem_singleton] at hw
                            rcases hw with hw | (hw | hw) | (hw | hw) <;> subst w
                            · exact hAB_no_CC' a₁' (mem_union_left _ ha₁') i₃
                                (mem_union_right _ hi₃) hadj
                            · exact hAB_no_CC' a₂' (mem_union_left _ ha₂') i₃
                                (mem_union_right _ hi₃) hadj
                            · exact hAB_no_CC' b_cur (mem_union_right _ hb_cur_B) i₃
                                (mem_union_right _ hi₃) hadj
                            · exact hi_nadj (by simp) (by simp) hadj
                            · exact hi_nadj (by simp) (by simp) hadj)
                        have h_er4 : insert i₃ (({a₁'} ∪ ({a₂', b_cur} ∪ {i₁,
                          i₂}) : Finset V).erase a₁') =
                            {a₂', b_cur} ∪ ({i₃} ∪ {i₁, i₂}) := by
                          have ha₁_ne_i₁ : a₁' ≠ i₁ :=
                            fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₁') (e ▸ hi₁)
                          have ha₁_ne_i₂ : a₁' ≠ i₂ :=
                            fun e ↦ disjoint_left.mp hAB_disj_C (mem_union_left _ ha₁') (e ▸ hi₂)
                          have ha₁_not : a₁' ∉ ({a₂', b_cur} ∪ {i₁, i₂} : Finset V) := by
                            simp [ha12', ha₁_ne_i₁, ha₁_ne_i₂,
                              show a₁' ≠ b_cur from fun e ↦ disjoint_left.mp
                                (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_cur_B)]
                          rw [singleton_union, erase_insert ha₁_not]
                          ext w; simp only [mem_insert, mem_singleton, mem_union]; clear * -; tauto
                        rw [h_er4] at hs4
                        obtain ⟨m₂, hm₂_er, hm₂_ne_x, hS_er⟩ :=
                          pair_eq_of_mem_two (show (S_key.erase j₃).card = 2 by
                            have := card_erase_add_one hj₃S; omega)
                            (mem_erase.mpr ⟨hx_ne_j3, mem_union_left _ (hYA_eq ▸ by simp)⟩)
                        have hxIs : x ∈ I_s := hS_sub_Is (mem_union_left _ (hYA_eq ▸ by simp))
                        have hm₂Is : m₂ ∈ I_s := hS_sub_Is (mem_of_mem_erase hm₂_er)
                        have hm₂_ne_j3 : m₂ ≠ j₃ := (mem_erase.mp hm₂_er).1
                        have hm₂_ne_sh : m₂ ≠ x_sh :=
                          fun e ↦ hsh_not_S (e ▸ mem_of_mem_erase hm₂_er)
                        have hm₂_ne_jb : m₂ ≠ jb := fun e ↦ hjbS (e ▸ mem_of_mem_erase hm₂_er)
                        have hdisj_F1 : Disjoint I_s ({i₃} ∪ {i₁, i₂}) := disjoint_union_right.mpr
                          ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₃),
                           disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩
                        have hret_pair := return_pair_buf (buf := i₄) (m₁ := x) (m₂ := m₂)
                          hIs hs4.isIndepSet_right
                          (fun e ↦ disjoint_left.mp (isAnticomplete_iff.mp hAB_f_anti).1 ha₂'
                            (e ▸ hb_cur_B))
                          hm₂_ne_x.symm
                          (disjoint_union_right.mpr ⟨hAB_disj_Is.mono_right
                            (pair_sub (mem_union_left _ ha₂') (mem_union_right _ hb_cur_B)),
                            hdisj_F1⟩)
                          (disjoint_union_right.mpr
                            ⟨(hAB_disj_C'.mono_left (pair_sub (mem_union_left _ ha₂')
                              (mem_union_right _ hb_cur_B))).mono_right
                              (singleton_subset_iff.mpr hi₃),
                             (hAB_disj_C.mono_left (pair_sub (mem_union_left _ ha₂')
                              (mem_union_right _ hb_cur_B))).mono_right (pair_sub hi₁ hi₂)⟩)
                          (not_mem_Is_of_proj hIsX hi₄)
                          (fun h ↦ (mem_union.mp h).elim (fun h3 ↦ hi₃₄ (mem_singleton.mp h3).symm)
                            (fun h12 ↦ disjoint_left.mp (disjoint_projClass hneCC').symm hi₄
                              (pair_sub hi₁ hi₂ h12)))
                          (fun h ↦ disjoint_left.mp hAB_disj_C'
                            (pair_sub (mem_union_left _ ha₂') (mem_union_right _ hb_cur_B) h) hi₄)
                          hxIs hm₂Is
                          (mem_insert_of_mem (mem_insert_of_mem
                            (mem_union_left _ (hYA_eq ▸ by simp))))
                          (mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hm₂_er)))
                          (fun u huIs huR ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₄ huIs
                            (fun e ↦ huR (mem_insert_of_mem (e ▸ mem_insert_self _ _)))
                            (fun e ↦ huR (mem_insert_of_mem (mem_insert_of_mem (e ▸ hj₃S)))))
                          (fun w hw ↦ (mem_union.mp hw).elim
                            (fun hW ↦ hAB_no_CC' w
                              (pair_sub (mem_union_left _ ha₂') (mem_union_right _ hb_cur_B) hW)
                              i₄ (mem_union_right _ hi₄))
                            (fun hF ↦ by
                              simp only [mem_union, mem_insert, mem_singleton] at hF
                              rcases hF with rfl | rfl | rfl <;>
                                exact hi_nadj (by simp) (by simp)))
                          (fun hadj ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₄ hxIs
                            hx_ne_sh hx_ne_j3 hadj.symm)
                          (fun f hf hadj ↦ (mem_union.mp hf).elim
                            (fun h3 ↦ not_adj_of_proj_pair hIsX hYC'_eq
                              (mem_singleton.mp h3 ▸ hi₃) hxIs hx_ne_sh hx_ne_j3 hadj.symm)
                            (fun h12 ↦ not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ h12)
                              hxIs hx_ne_sh hx_ne_jb hadj.symm))
                          (fun f hf hadj ↦ (mem_union.mp hf).elim
                            (fun h3 ↦ not_adj_of_proj_pair hIsX hYC'_eq
                              (mem_singleton.mp h3 ▸ hi₃) hm₂Is hm₂_ne_sh hm₂_ne_j3 hadj.symm)
                            (fun h12 ↦ not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ h12)
                              hm₂Is hm₂_ne_sh hm₂_ne_jb hadj.symm))
                        have hreach3 := (hreach2.trans (.single hs4)).trans hret_pair
                        have hret_j3 := return_le_one (M := {j₃}) hIs
                          (hreach3.isIndepSet_right hIs) hdisj_F1
                          ((disjoint_projClass hneCC').symm.mono
                            (singleton_subset_iff.mpr hi₃) (pair_sub hi₁ hi₂))
                          (singleton_subset_iff.mpr hj₃Is)
                          (singleton_subset_iff.mpr (mem_sdiff.mpr
                            ⟨mem_insert_of_mem (mem_insert_of_mem hj₃S),
                             by simp [hx_ne_j3.symm, hm₂_ne_j3.symm]⟩))
                          rfl le_rfl (fun f hf m hm hadj ↦ by
                            rw [mem_singleton.mp hm] at hadj
                            exact not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ hf) hj₃Is
                              hj₃_ne_x hjb_ne_j₃.symm hadj.symm)
                        have hR_fin :
                            I_s \ (((insert jb (insert x_sh S_key)) \ {x, m₂}) \ {j₃}) =
                              I_s \ {x_sh, jb} := by
                          have hS_full : S_key = insert j₃ {x, m₂} := by
                            rw [← hS_er, insert_erase hj₃S]
                          rw [hS_full]; ext w
                          simp only [mem_sdiff, mem_insert, mem_singleton]
                          by_cases hw1 : w = x_sh
                          · subst w; simp [hx_ne_sh.symm, hm₂_ne_sh.symm, hj₃_ne_x.symm]
                          · by_cases hw2 : w = jb
                            · subst w; simp [hx_ne_jb.symm, hm₂_ne_jb.symm, hjb_ne_j₃]
                            · by_cases hw3 : w = j₃
                              · subst w; simp [hw1, hw2]
                              · by_cases hwx : w = x
                                · subst w; simp [hw1, hw2]
                                · by_cases hwm : w = m₂
                                  · subst w; simp [hw1, hw2]
                                  · simp [hw1, hw2, hw3, hwx, hwm]
                        exact hreach3.trans (hR_fin ▸ hret_j3)
                      · have hyIs : y ∈ I_s := hS_sub_Is (mem_union_left _ (hYA_eq ▸ by simp))
                        have hy'Is : y' ∈ I_s := hS_sub_Is (mem_union_right _ (hYB_eq ▸ by simp))
                        have hxIs : x ∈ I_s := hS_sub_Is (mem_union_left _ (hYA_eq ▸ by simp))
                        have hy_ne_j3 : y ≠ j₃ :=
                          fun e ↦ hj₃S (e ▸ mem_union_left _ (hYA_eq ▸ by simp))
                        have hy'_ne_j3 : y' ≠ j₃ :=
                          fun e ↦ hj₃S (e ▸ mem_union_right _ (hYB_eq ▸ by simp))
                        have hy_ne_jb : y ≠ jb :=
                          fun e ↦ hjbS (e ▸ mem_union_left _ (hYA_eq ▸ by simp))
                        have hy'_ne_jb : y' ≠ jb :=
                          fun e ↦ hjbS (e ▸ mem_union_right _ (hYB_eq ▸ by simp))
                        have h3_add : ({a₁'} ∪ ({a₂', b_cur} ∪ {i₁, i₂}) : Finset V) =
                            {a₁', a₂', b_cur, i₁, i₂} := by
                          rw [singleton_union, insert_union, singleton_union]
                        rw [h3_add] at hreach2
                        have hdisj_5 : Disjoint I_s {a₁', a₂', b_cur, i₁, i₂} := by
                          rw [← h3_add]
                          exact disjoint_union_right.mpr
                            ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr (hA₁sub ha₁')),
                             disjoint_union_right.mpr
                               ⟨hAB_disj_Is.mono_right (pair_sub (mem_union_left _ ha₂')
                                 (mem_union_right _ hb_cur_B)),
                                disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩⟩
                        have hs4 := tokenJump_from_base' (hreach2.isIndepSet_right hIs) hdisj_5
                          hj₃Is (fun h ↦ (mem_insert.mp h).elim hjb_ne_j₃.symm
                            (fun h' ↦ (mem_insert.mp h').elim hj₃_ne_x hj₃S))
                          (not_mem_Is_of_proj hIsX hi₃)
                          (fun h ↦ by
                            simp only [mem_insert, mem_singleton] at h
                            rcases h with rfl | rfl | rfl | rfl | rfl
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₁') hi₃
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₂') hi₃
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_right _ hb_cur_B) hi₃
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₁ hi₃
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₂ hi₃)
                          (fun w hwIs hwR hne3 ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₃ hwIs
                            (fun e ↦ hwR (mem_insert_of_mem (e ▸ mem_insert_self _ _))) hne3)
                          (fun w hw ↦ by
                            simp only [mem_insert, mem_singleton] at hw
                            rcases hw with hw | hw | hw | hw | hw <;> subst w
                            · exact hAB_no_CC' a₁' (mem_union_left _ ha₁') i₃
                                (mem_union_right _ hi₃)
                            · exact hAB_no_CC' a₂' (mem_union_left _ ha₂') i₃
                                (mem_union_right _ hi₃)
                            · exact hAB_no_CC' b_cur (mem_union_right _ hb_cur_B) i₃
                                (mem_union_right _ hi₃)
                            · exact hi_nadj (by simp) (by simp)
                            · exact hi_nadj (by simp) (by simp))
                        have hs5 := tokenJump_in_add' (u := a₁') (v := i₄) hs4.isIndepSet_right
                          (disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₃, hdisj_5⟩)
                          (by simp) (not_mem_Is_of_proj hIsX hi₄)
                          (fun h ↦ by
                            simp only [mem_insert, mem_singleton] at h
                            rcases h with h | rfl | rfl | rfl | rfl | rfl
                            · exact hi₃₄ h.symm
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₁') hi₄
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₂') hi₄
                            · exact disjoint_left.mp hAB_disj_C' (mem_union_right _ hb_cur_B) hi₄
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₁ hi₄
                            · exact disjoint_left.mp (disjoint_projClass hneCC') hi₂ hi₄)
                          (fun w hwIs hwR ↦ not_adj_of_proj_pair hIsX hYC'_eq hi₄ hwIs
                            (fun e ↦ hwR (mem_insert_of_mem
                              (mem_insert_of_mem (e ▸ mem_insert_self _ _))))
                            (fun e ↦ hwR (e ▸ mem_insert_self _ _)))
                          (fun w hw _ hadj ↦ by
                            simp only [mem_insert, mem_singleton] at hw
                            rcases hw with hw | hw | hw | hw | hw | hw <;> subst w
                            · exact hi_nadj (by simp) (by simp) hadj
                            · exact hAB_no_CC' a₁' (mem_union_left _ ha₁') i₄
                                (mem_union_right _ hi₄) hadj
                            · exact hAB_no_CC' a₂' (mem_union_left _ ha₂') i₄
                                (mem_union_right _ hi₄) hadj
                            · exact hAB_no_CC' b_cur (mem_union_right _ hb_cur_B) i₄
                                (mem_union_right _ hi₄) hadj
                            · exact hi_nadj (by simp) (by simp) hadj
                            · exact hi_nadj (by simp) (by simp) hadj)
                        have h_er5 :
                            insert i₄
                              ((insert i₃ ({a₁', a₂', b_cur, i₁, i₂} : Finset V)).erase a₁') =
                              {a₂', b_cur} ∪ {i₄, i₃, i₁, i₂} := by
                          have hne3 : i₃ ≠ a₁' :=
                            fun e ↦ disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₁') (e ▸ hi₃)
                          have ha₁_not : a₁' ∉ ({a₂', b_cur, i₁, i₂} : Finset V) := by
                            simp [ha12',
                              show a₁' ≠ b_cur from fun e ↦ disjoint_left.mp
                                (isAnticomplete_iff.mp hAB_f_anti).1 ha₁' (e ▸ hb_cur_B),
                              show a₁' ≠ i₁ from fun e ↦ disjoint_left.mp hAB_disj_C
                                (mem_union_left _ ha₁') (e ▸ hi₁),
                              show a₁' ≠ i₂ from fun e ↦ disjoint_left.mp hAB_disj_C
                                (mem_union_left _ ha₁') (e ▸ hi₂)]
                          rw [erase_insert_of_ne hne3, erase_insert ha₁_not]
                          ext w; simp only [mem_insert, mem_singleton, mem_union]; clear * -; tauto
                        rw [h_er5] at hs5
                        have hdisj_I4 : Disjoint I_s {i₄, i₃, i₁, i₂} :=
                          disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₄,
                            disjoint_insert_right.mpr ⟨not_mem_Is_of_proj hIsX hi₃,
                              disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩⟩
                        have h_no_I4 : ∀ {u : V}, u ∈ I_s → u ≠ x_sh → u ≠ jb → u ≠ j₃ →
                            ∀ f ∈ ({i₄, i₃, i₁, i₂} : Finset V), ¬ G.Adj f u :=
                          fun {u} huIs h1 h2 h3 f hf hadj ↦ by
                            simp only [mem_insert, mem_singleton] at hf
                            rcases hf with hf | hf | hf | hf <;> subst f
                            · exact not_adj_of_proj_pair hIsX hYC'_eq hi₄ huIs h1 h3 hadj.symm
                            · exact not_adj_of_proj_pair hIsX hYC'_eq hi₃ huIs h1 h3 hadj.symm
                            · exact not_adj_of_proj_pair hIsX hYC_eq hi₁ huIs h1 h2 hadj.symm
                            · exact not_adj_of_proj_pair hIsX hYC_eq hi₂ huIs h1 h2 hadj.symm
                        have hs6 := tokenJump_to_base' (u := a₂') (v := y) hs5.isIndepSet_right hIs
                          (disjoint_union_right.mpr
                            ⟨hAB_disj_Is.mono_right (pair_sub (mem_union_left _ ha₂')
                              (mem_union_right _ hb_cur_B)), hdisj_I4⟩)
                          (by simp) hyIs
                          (mem_insert_of_mem (mem_insert_of_mem
                            (mem_insert_of_mem (mem_union_left _ (hYA_eq ▸ by simp)))))
                          (fun w hw hne_a2 hadj ↦ (mem_union.mp hw).elim
                            (fun hW ↦ (mem_insert.mp hW).elim (fun e ↦ (hne_a2 e).elim)
                              (fun hB ↦ not_adj_of_proj_pair hIsX hYB_eq
                                (hB₁sub (mem_singleton.mp hB ▸ hb_cur_B)) hyIs hx_ne_y.symm
                                hy_ne_y' hadj.symm))
                            (fun hI4 ↦ h_no_I4 hyIs (Ne.symm hsh_y) hy_ne_jb hy_ne_j3 w hI4 hadj))
                        have h_er6 : (({a₂', b_cur} ∪ {i₄, i₃, i₁, i₂} : Finset V).erase a₂') =
                            {b_cur} ∪ {i₄, i₃, i₁, i₂} := by
                          rw [erase_union_distrib, erase_insert (by simp [
                            show a₂' ≠ b_cur from fun e ↦ disjoint_left.mp
                              (isAnticomplete_iff.mp hAB_f_anti).1 ha₂' (e ▸ hb_cur_B)]),
                            erase_eq_of_notMem (fun h ↦ by
                              simp only [mem_insert, mem_singleton] at h
                              rcases h with rfl | rfl | rfl | rfl
                              · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₂') hi₄
                              · exact disjoint_left.mp hAB_disj_C' (mem_union_left _ ha₂') hi₃
                              · exact disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂') hi₁
                              · exact disjoint_left.mp hAB_disj_C (mem_union_left _ ha₂') hi₂)]
                        rw [h_er6] at hs6
                        have hs7 := tokenJump_to_base' (u := b_cur) (v := y') hs6.isIndepSet_right
                          hIs (disjoint_union_right.mpr
                            ⟨disj_Is_of_sub_proj hIsX
                              (singleton_subset_iff.mpr (hB₁sub hb_cur_B)), hdisj_I4⟩)
                          (by simp) hy'Is
                          (mem_erase.mpr ⟨hy_ne_y'.symm, mem_insert_of_mem (mem_insert_of_mem
                            (mem_insert_of_mem (mem_union_right _ (hYB_eq ▸ by simp))))⟩)
                          (fun w hw hne_bc hadj ↦ (mem_union.mp hw).elim
                            (fun hW ↦ (hne_bc (mem_singleton.mp hW)).elim)
                            (fun hI4 ↦
                              h_no_I4 hy'Is (Ne.symm hsh_y') hy'_ne_jb hy'_ne_j3 w hI4 hadj))
                        have h_er7 : (({b_cur} ∪ {i₄, i₃, i₁, i₂} : Finset V).erase b_cur) =
                            {i₄, i₃, i₁, i₂} := by
                          rw [erase_union_distrib, erase_singleton, empty_union,
                            erase_eq_of_notMem (fun h ↦ by
                              simp only [mem_insert, mem_singleton] at h
                              rcases h with rfl | rfl | rfl | rfl
                              · exact disjoint_left.mp hAB_disj_C' (mem_union_right _ hb_cur_B) hi₄
                              · exact disjoint_left.mp hAB_disj_C' (mem_union_right _ hb_cur_B) hi₃
                              · exact disjoint_left.mp hAB_disj_C (mem_union_right _ hb_cur_B) hi₁
                              · exact disjoint_left.mp hAB_disj_C (mem_union_right _ hb_cur_B) hi₂)]
                        rw [h_er7] at hs7
                        have hs8 := tokenJump_to_base' (u := i₄) (v := x) hs7.isIndepSet_right hIs
                          hdisj_I4 (by simp) hxIs
                          (mem_erase.mpr ⟨hx_ne_y', mem_erase.mpr ⟨hx_ne_y, mem_insert_of_mem
                            (mem_insert_of_mem (mem_insert_of_mem
                              (mem_union_left _ (hYA_eq ▸ by simp))))⟩⟩)
                          (fun w hw _ hadj ↦ h_no_I4 hxIs hx_ne_sh hx_ne_jb hx_ne_j3 w hw hadj)
                        have h_er8 : (({i₄, i₃, i₁, i₂} : Finset V).erase i₄) =
                            {i₃} ∪ {i₁, i₂} := by
                          rw [erase_insert (by simp [hi₃₄.symm,
                            show i₄ ≠ i₁ from fun e ↦ disjoint_left.mp
                              (disjoint_projClass hneCC').symm hi₄ (e ▸ hi₁),
                            show i₄ ≠ i₂ from fun e ↦ disjoint_left.mp
                              (disjoint_projClass hneCC').symm hi₄ (e ▸ hi₂)]),
                            singleton_union]
                        rw [h_er8] at hs8
                        have hs9 := tokenJump_to_base' (u := i₃) (v := j₃) hs8.isIndepSet_right hIs
                          (disjoint_union_right.mpr
                            ⟨disj_Is_of_sub_proj hIsX (singleton_subset_iff.mpr hi₃),
                             disj_Is_of_sub_proj hIsX (pair_sub hi₁ hi₂)⟩)
                          (by simp) hj₃Is
                          (mem_erase.mpr ⟨hx_ne_j3.symm, mem_erase.mpr ⟨hy'_ne_j3.symm,
                            mem_erase.mpr ⟨hy_ne_j3.symm, mem_insert_self _ _⟩⟩⟩)
                          (fun w hw hne3 hadj ↦ (mem_union.mp hw).elim
                            (fun h ↦ (hne3 (mem_singleton.mp h)).elim)
                            (fun h12 ↦ not_adj_of_proj_pair hIsX hYC_eq (pair_sub hi₁ hi₂ h12)
                              hj₃Is hj₃_ne_x hjb_ne_j₃.symm hadj.symm))
                        have h_er9 : (({i₃} ∪ {i₁, i₂} : Finset V).erase i₃) = {i₁, i₂} := by
                          rw [singleton_union, erase_insert (by simp [
                            show i₃ ≠ i₁ from fun e ↦ disjoint_left.mp
                              (disjoint_projClass hneCC').symm hi₃ (e ▸ hi₁),
                            show i₃ ≠ i₂ from fun e ↦ disjoint_left.mp
                              (disjoint_projClass hneCC').symm hi₃ (e ▸ hi₂)])]
                        have h_R9 : I_s \ ((((insert j₃ (insert jb (insert x_sh S_key))).erase
                            y).erase y').erase x).erase j₃ = I_s \ {x_sh, jb} := by
                          have hsh_not : x_sh ≠ x ∧ x_sh ≠ y ∧ x_sh ≠ y' := by
                            simpa [hSkey_eq] using hsh_not_S
                          have hjb_not : jb ≠ x ∧ jb ≠ y ∧ jb ≠ y' := by
                            simpa [hSkey_eq] using hjbS
                          rw [hSkey_eq]; ext w
                          simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton]
                          by_cases hw1 : w = x_sh
                          · subst w; simp [hsh_not.1, hsh_not.2.1, hsh_not.2.2, hj₃_ne_x.symm]
                          · by_cases hw2 : w = jb
                            · subst w; simp [hjb_not.1, hjb_not.2.1, hjb_not.2.2, hjb_ne_j₃]
                            · by_cases hw3 : w = j₃
                              · subst w; simp [hw1, hw2]
                              · by_cases hwx : w = x
                                · subst w; simp [hw1, hw2]
                                · by_cases hwy : w = y
                                  · subst w; simp [hw1, hw2]
                                  · by_cases hwy' : w = y'
                                    · subst w; simp [hw1, hw2]
                                    · simp [hw1, hw2, hw3, hwx, hwy, hwy']
                        rw [h_er9, h_R9] at hs9
                        exact (((((hreach2.trans (.single hs4)).trans (.single hs5)).trans
                          (.single hs6)).trans (.single hs7)).trans (.single hs8)).trans
                          (.single hs9)

end ActivateTwoTwoPairFive

end Papers.arxiv_2506_03319
