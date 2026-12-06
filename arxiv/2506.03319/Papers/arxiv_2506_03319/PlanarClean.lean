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
public import Papers.arxiv_2506_03319.GeneralC1C3
public import Papers.arxiv_2506_03319.PlanarSeparation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Clean Independent Sets in Planar Graphs: Unlocked and External-Vertex Lemmas

This module formalizes the first half of Section 3.3 (`\label{sec:clean}`) of Nicolas Bousquet and
Daniel W. Cranston, *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
(`arXiv:2506.03319v2`): Lemmas `\label{lem:hardcase}` and `\label{lem:atmost8}`, good and bad
$2$-classes, and Corollary `\label{cor:condition}`.

## Main declarations

- Lemma `\label{lem:hardcase}`: `lem_hardcase_threeClean`, `lem_hardcase_twoTwoClean`,
  `IsThreeClean.isLocked_or_reachable`, `IsTwoTwoClean.isLocked_or_reachable`.
- Lemma `\label{lem:atmost8}`: `lem_atmost8`, `lem_atmost8_of_planar`.
- Good and bad $2$-classes: `goodTwoClassKeys`, `badTwoClassKeys`, `goodClassC2`, `badClassC2`.
- Corollary `\label{cor:condition}`: `cor_condition`.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 3.3 (`sec:clean`, L922--985, L1050--1061).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 0. Private Token-Jump Helpers -/

section TokenJumpHelpers

variable {V : Type*}

private lemma exists_nonadj_of_K33_free {G : SimpleGraph V}
    (hK33 : ∀ A B : Finset V, A.card = 3 → B.card = 3 → Disjoint A B →
      ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {A : Finset V} (hA : 3 ≤ A.card) {b₁ b₂ b₃ : V}
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hdisj : ∀ a ∈ A, a ≠ b₁ ∧ a ≠ b₂ ∧ a ≠ b₃) :
    ∃ a ∈ A, ¬ G.Adj a b₁ ∨ ¬ G.Adj a b₂ ∨ ¬ G.Adj a b₃ := by
  classical
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hA
  have hB : ({b₁, b₂, b₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hAB : Disjoint A₀ {b₁, b₂, b₃} := Finset.disjoint_left.mpr fun a haA haB ↦ by
    have h := hdisj a (hA₀sub haA); simp only [Finset.mem_insert, Finset.mem_singleton] at haB
    rcases haB with rfl | rfl | rfl; exacts [h.1 rfl, h.2.1 rfl, h.2.2 rfl]
  have hnot := hK33 A₀ {b₁, b₂, b₃} hA₀card hB hAB; push Not at hnot
  obtain ⟨a, haA₀, b, hbB, hnadj⟩ := hnot
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbB
  rcases hbB with rfl | rfl | rfl
  exacts [⟨a, hA₀sub haA₀, Or.inl hnadj⟩, ⟨a, hA₀sub haA₀, Or.inr (Or.inl hnadj)⟩,
    ⟨a, hA₀sub haA₀, Or.inr (Or.inr hnadj)⟩]

private lemma exists_three_mem {S : Finset V} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ c ≠ a ∧ c ≠ b := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by
    have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
    have := Finset.card_erase_add_one ha; omega)
  exact ⟨a, ha, b, hb, c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc), hab,
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1, (Finset.mem_erase.mp hc).1⟩

variable [DecidableEq V]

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

private lemma isWeaklyGreedyWith_swap_left {G : SimpleGraph V} {I_s I : Finset V}
    {j₁ j₂ i₁ i₂ : V} (h : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂) :
    IsWeaklyGreedyWith G I_s I j₂ j₁ i₁ i₂ := by
  rw [isWeaklyGreedyWith_iff] at h ⊢
  rcases h with ⟨hIs, hI, hdisj, hj₁, hj₂, hjne, hi₁, hi₂, hine, hgr⟩
  exact ⟨hIs, hI, hdisj, hj₂, hj₁, hjne.symm, hi₁, hi₂, hine, by rwa [Finset.erase_right_comm]⟩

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

private lemma isIndepSet_union_triple {G : SimpleGraph V} {R : Finset V} {u v w : V}
    (hR : G.IsIndepSet (R : Set V))
    (huR : ∀ r ∈ R, ¬ G.Adj r u) (hvR : ∀ r ∈ R, ¬ G.Adj r v) (hwR : ∀ r ∈ R, ¬ G.Adj r w)
    (huv : ¬ G.Adj u v) (huw : ¬ G.Adj u w) (hvw : ¬ G.Adj v w) :
    G.IsIndepSet ((R ∪ {u, v, w} : Finset V) : Set V) :=
  isIndepSet_union_insert (isIndepSet_union_pair hR hvR hwR hvw) huR fun _ ht ↦
    (Finset.mem_insert.mp ht).elim (fun e h ↦ huv (e ▸ h.symm))
      (fun ht' h ↦ huw (Finset.mem_singleton.mp ht' ▸ h.symm))

private lemma jump_union {G : SimpleGraph V} {U : Set V} {R P Q : Finset V} {v w : V}
    (h1 : G.IsIndepSet ((R ∪ P : Finset V) : Set V))
    (h2 : G.IsIndepSet ((R ∪ Q : Finset V) : Set V))
    (hRU : (R : Set V) ⊆ U) (hPU : ∀ z ∈ P, z ∈ U) (hQU : ∀ z ∈ Q, z ∈ U)
    (hvP : v ∈ P) (hvR : v ∉ R) (hwR : w ∉ R) (hwP : w ∉ P)
    (hPQ : insert w (P.erase v) = Q) :
    TokenJumpReachableWithin G U (R ∪ P) (R ∪ Q) := by
  have heq : insert w ((R ∪ P).erase v) = R ∪ Q := by
    rw [← hPQ]; ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
    by_cases hzv : z = v
    · subst hzv; simp [hvR]
    · simp only [hzv, ne_eq, not_false_eq_true, true_and]; tauto
  have hsub : ∀ S : Finset V, (∀ z ∈ S, z ∈ U) → ((R ∪ S : Finset V) : Set V) ⊆ U :=
    fun S hS z hz ↦ (Finset.mem_union.mp hz).elim (fun h ↦ hRU h) (hS z)
  exact TokenJumpReachableWithin.single (by
    rw [← heq]
    exact TokenJumpAdj.of_insert_erase h1 (heq ▸ h2) (Finset.mem_union_right _ hvP)
      (by simp [hwR, hwP])) (hsub P hPU) (hsub Q hQU)

private lemma jump_pair_l {G : SimpleGraph V} {U : Set V} {R : Finset V} {v w c : V}
    (h1 : G.IsIndepSet ((R ∪ {v, c} : Finset V) : Set V))
    (h2 : G.IsIndepSet ((R ∪ {w, c} : Finset V) : Set V))
    (hRU : (R : Set V) ⊆ U) (hvU : v ∈ U) (hwU : w ∈ U) (hcU : c ∈ U)
    (hvR : v ∉ R) (hwR : w ∉ R) (hvc : v ≠ c) (hvw : v ≠ w) (hwc : w ≠ c) :
    TokenJumpReachableWithin G U (R ∪ {v, c}) (R ∪ {w, c}) :=
  jump_union h1 h2 hRU (by simp [hvU, hcU]) (by simp [hwU, hcU]) (by simp) hvR hwR
    (by simp [hvw.symm, hwc]) (by rw [Finset.erase_insert (by simp [hvc])])

private lemma jump_pair_r {G : SimpleGraph V} {U : Set V} {R : Finset V} {c v w : V}
    (h1 : G.IsIndepSet ((R ∪ {c, v} : Finset V) : Set V))
    (h2 : G.IsIndepSet ((R ∪ {c, w} : Finset V) : Set V))
    (hRU : (R : Set V) ⊆ U) (hcU : c ∈ U) (hvU : v ∈ U) (hwU : w ∈ U)
    (hvR : v ∉ R) (hwR : w ∉ R) (hvc : v ≠ c) (hvw : v ≠ w) (hwc : w ≠ c) :
    TokenJumpReachableWithin G U (R ∪ {c, v}) (R ∪ {c, w}) := by
  rw [Finset.pair_comm c v, Finset.pair_comm c w]
  exact jump_pair_l (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
    hRU hvU hwU hcU hvR hwR hvc hvw hwc

private lemma jump_triple_l {G : SimpleGraph V} {U : Set V} {R : Finset V} {v w c d : V}
    (h1 : G.IsIndepSet ((R ∪ {v, c, d} : Finset V) : Set V))
    (h2 : G.IsIndepSet ((R ∪ {w, c, d} : Finset V) : Set V))
    (hRU : (R : Set V) ⊆ U) (hvU : v ∈ U) (hwU : w ∈ U) (hcU : c ∈ U) (hdU : d ∈ U)
    (hvR : v ∉ R) (hwR : w ∉ R) (hvc : v ≠ c) (hvd : v ≠ d) (hvw : v ≠ w)
    (hwc : w ≠ c) (hwd : w ≠ d) :
    TokenJumpReachableWithin G U (R ∪ {v, c, d}) (R ∪ {w, c, d}) :=
  jump_union h1 h2 hRU (by simp [hvU, hcU, hdU]) (by simp [hwU, hcU, hdU]) (by simp) hvR hwR
    (by simp [hvw.symm, hwc, hwd]) (by rw [Finset.erase_insert (by simp [hvc, hvd])])

private lemma erase_erase_union_pair {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    (S.erase a).erase b ∪ {a, b} = S := by
  ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  by_cases hza : z = a <;> by_cases hzb : z = b <;> simp [hza, hzb, ha, hb]

private lemma not_adj_of_disjoint_projClass [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X R Y : Finset V} {v : V} (hRX : R ⊆ X) (hv : v ∈ projClass G X Y)
    (hdisj : Disjoint Y R) : ∀ r ∈ R, ¬ G.Adj r v := fun _ hr hadj ↦
  Finset.disjoint_left.mp hdisj ((adj_iff_mem_of_mem_projClass hv (hRX hr)).mp hadj.symm) hr

end TokenJumpHelpers

/-! ### 1. Lemma `\label{lem:hardcase}`: Unlocked Clean Independent Sets -/

section HardCase

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma inter_subset_pair_of_weaklyGreedy {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) : Y ∩ I_s ⊆ {j₁, j₂} := by
  have hact := (isGreedy_iff.mp (isWeaklyGreedyWith_iff.mp hwg).2.2.2.2.2.2.2.2.2).1
  intro y hy; obtain ⟨hyY, hyIs⟩ := Finset.mem_inter.mp hy; by_contra hnot
  have hadj := adj_of_mem_projClass hi₁ hyY
  exact hact (Finset.mem_union_right _ (by simp))
    (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hnot (by simp [h]),
      Finset.mem_erase.mpr ⟨fun h ↦ hnot (by simp [h]), hyIs⟩⟩)) hadj.ne hadj

private lemma eq_pair_of_locked_of_weaklyGreedy {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hY : Y ∈ twoClassKeys G X) (hlock : Y ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) : Y = {j₁, j₂} :=
  Finset.eq_of_subset_of_card_le
    (Finset.inter_eq_left.mpr hlock ▸ inter_subset_pair_of_weaklyGreedy hwg hi₁)
    (by rw [Finset.card_pair (isWeaklyGreedyWith_iff.mp hwg).2.2.2.2.2.1,
      (mem_twoClassKeys_iff.mp hY).2.1])

private lemma activate_of_not_isLocked {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hY : Y ∈ twoClassKeys G X) (hnot : ¬ Y ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) :
    TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V)
      I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  have hcase : j₂ ∉ Y ∨ j₁ ∉ Y := by
    by_contra hall; push Not at hall
    rcases isWeaklyGreedyWith_iff.mp hwg with ⟨_, _, _, hj₁, hj₂, hjne, _⟩
    have heq := Finset.eq_of_subset_of_card_le (s := ({j₁, j₂} : Finset V))
      (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hall.2)
        (fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hall.1))
      (by rw [Finset.card_pair hjne, (mem_twoClassKeys_iff.mp hY).2.1])
    exact hnot (heq ▸ fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hj₁)
      (fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hj₂))
  have hstep : ∀ a b : V, b ∉ Y → IsWeaklyGreedyWith G I_s I a b i₁ i₂ →
      TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V)
        I_s ((I_s.erase a).erase b ∪ {i₁, i₂}) := fun a b hbY hwg' ↦ by
    rcases isWeaklyGreedyWith_iff.mp hwg' with
      ⟨hIs, _, hdisj, ha, hb, hab, hi₁I, hi₂I, hi12, hgr⟩
    let R := (I_s.erase a).erase b; let U : Set V := ((I_s ∪ I : Finset V) : Set V)
    have hRsub : R ⊆ I_s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have haR : a ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hbR : b ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hnR : ∀ v ∈ I, v ∉ R := fun v hv h ↦ Finset.disjoint_right.mp hdisj hv (hRsub h)
    have hne : ∀ u ∈ I_s, ∀ v ∈ I, u ≠ v := fun _ hu _ hv e ↦
      Finset.disjoint_left.mp hdisj hu (e ▸ hv)
    have hI0 : G.IsIndepSet ((R ∪ {a, b} : Finset V) : Set V) := by
      rwa [erase_erase_union_pair ha hb]
    have hI1 : G.IsIndepSet ((R ∪ {i₁, b} : Finset V) : Set V) :=
      isIndepSet_union_pair (hIs.mono (Finset.coe_subset.mpr hRsub))
        (fun r hr hadj ↦ by
          have hrY := (adj_iff_mem_of_mem_projClass hi₁ (hIsX (hRsub hr))).mp hadj.symm
          rcases Finset.mem_insert.mp (inter_subset_pair_of_weaklyGreedy hwg' hi₁
            (Finset.mem_inter.mpr ⟨hrY, hRsub hr⟩)) with rfl | hrb
          exacts [haR hr, hbR (Finset.mem_singleton.mp hrb ▸ hr)])
        (fun r hr hadj ↦ hIs (hRsub hr) hb hadj.ne hadj)
        (fun hadj ↦ hbY ((adj_iff_mem_of_mem_projClass hi₁ (hIsX hb)).mp hadj))
    have hUR : (R : Set V) ⊆ U := Finset.coe_subset.mpr (hRsub.trans Finset.subset_union_left)
    have hUIs : ∀ z ∈ I_s, z ∈ U := fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
    have hUI : ∀ z ∈ I, z ∈ U := fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ hz)
    have hreach := (jump_pair_l hI0 hI1 hUR (hUIs a ha) (hUI i₁ hi₁I) (hUIs b hb) haR
      (hnR i₁ hi₁I) hab (hne a ha i₁ hi₁I) (hne b hb i₁ hi₁I).symm).trans
      (jump_pair_r hI1 (isGreedy_iff.mp hgr).1 hUR (hUI i₁ hi₁I) (hUIs b hb) (hUI i₂ hi₂I) hbR
        (hnR i₂ hi₂I) (hne b hb i₁ hi₁I) (hne b hb i₂ hi₂I) hi12.symm)
    rwa [erase_erase_union_pair ha hb] at hreach
  rcases hcase with hj2 | hj1
  · exact hstep j₁ j₂ hj2 hwg
  · rw [Finset.erase_right_comm]; exact hstep j₂ j₁ hj1 (isWeaklyGreedyWith_swap_left hwg)

/-- **Lemma `\label{lem:hardcase}` ($3$-clean case)**: if `I` is weakly `I_s`-greedy with
activation pair `(i₁, i₂)` in a $2$-class `projClass G X Y` that is not locked in `I_s`
(`¬ Y ⊆ I_s`), then `I_s` can be reconfigured into every `I_s.card`-element subset `J ⊆ I`
staying within `I_s ∪ I`. -/
theorem lem_hardcase_threeClean {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ : V}
    (hIsX : I_s ⊆ X) (hY : Y ∈ twoClassKeys G X) (hnot : ¬ Y ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V) I_s J :=
  hwg.tokenJumpReachableWithin_of_activation (by rw [Finset.coe_union])
    (activate_of_not_isLocked hIsX hY hnot hwg hi₁) hJI hJcard

/-- **Lemma `\label{lem:hardcase}` ($(2,2)$-clean case)**: if `I` is weakly `I_s`-greedy with
activation pair `(i₁, i₂)` in a $2$-class `projClass G X Y` sharing a key vertex `x` with another
$2$-class `projClass G X Y'` containing `i₃ ∈ I`, and `¬ (Y ∪ Y' ⊆ I_s)`, then `I_s` can be
reconfigured into every `I_s.card`-element subset `J ⊆ I` staying within `I_s ∪ I`. -/
theorem lem_hardcase_twoTwoClean {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y Y' : Finset V} {x j₁ j₂ i₁ i₂ i₃ : V}
    (hIsX : I_s ⊆ X) (hY : Y ∈ twoClassKeys G X) (hY' : Y' ∈ twoClassKeys G X)
    (hneY : Y ≠ Y') (hxY : x ∈ Y) (hxY' : x ∈ Y') (hnot : ¬ Y ∪ Y' ⊆ I_s)
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) (hi₂ : i₂ ∈ projClass G X Y)
    (hi₃ : i₃ ∈ projClass G X Y') (hi₃I : i₃ ∈ I)
    {J : Finset V} (hJI : J ⊆ I) (hJcard : J.card = I_s.card) :
    TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V) I_s J := by
  by_cases hYlock : Y ⊆ I_s
  · have hY'not : ¬ Y' ⊆ I_s := fun h ↦ hnot (Finset.union_subset hYlock h)
    have hYeq : Y = {j₁, j₂} := eq_pair_of_locked_of_weaklyGreedy hY hYlock hwg hi₁
    have hact_from : ∀ a b : V, a = x → Y = {a, b} → IsWeaklyGreedyWith G I_s I a b i₁ i₂ →
        TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V)
          I_s ((I_s.erase a).erase b ∪ {i₁, i₂}) := fun a b hax hYab hwg' ↦ by
      subst hax
      rcases isWeaklyGreedyWith_iff.mp hwg' with
        ⟨hIs, hI, hdisj, ha, hb, hab, hi₁I, hi₂I, hi12, hgr⟩
      have hY'inter : ∀ u ∈ I_s, G.Adj i₃ u → u = a := fun u huIs hadj ↦ by_contra fun hua ↦ by
        have hY'eq := Finset.eq_of_subset_of_card_le (s := ({a, u} : Finset V))
          (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hxY')
            (fun hz' ↦ Finset.mem_singleton.mp hz' ▸
              (adj_iff_mem_of_mem_projClass hi₃ (hIsX huIs)).mp hadj))
          (by rw [Finset.card_pair (Ne.symm hua), (mem_twoClassKeys_iff.mp hY').2.1])
        exact hY'not (hY'eq ▸ fun z hz ↦
          (Finset.mem_insert.mp hz).elim (· ▸ ha) (fun hz' ↦ Finset.mem_singleton.mp hz' ▸ huIs))
      let R := (I_s.erase a).erase b; let U : Set V := ((I_s ∪ I : Finset V) : Set V)
      have hRsub : R ⊆ I_s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hRind : G.IsIndepSet (R : Set V) := hIs.mono (Finset.coe_subset.mpr hRsub)
      have haR : a ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
      have hbR : b ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hnR : ∀ v ∈ I, v ∉ R := fun v hv h ↦ Finset.disjoint_right.mp hdisj hv (hRsub h)
      have hne : ∀ u ∈ I_s, ∀ v ∈ I, u ≠ v := fun _ hu _ hv e ↦
        Finset.disjoint_left.mp hdisj hu (e ▸ hv)
      have hi3_ne1 : i₃ ≠ i₁ :=
        fun e ↦ Finset.disjoint_left.mp (disjoint_projClass hneY) hi₁ (e ▸ hi₃)
      have hi3_ne2 : i₃ ≠ i₂ :=
        fun e ↦ Finset.disjoint_left.mp (disjoint_projClass hneY) hi₂ (e ▸ hi₃)
      have hR_i3 : ∀ r ∈ R, ¬ G.Adj r i₃ :=
        fun r hr hadj ↦ haR (hY'inter r (hRsub hr) hadj.symm ▸ hr)
      have hI0 : G.IsIndepSet ((R ∪ {a, b} : Finset V) : Set V) := by
        rwa [erase_erase_union_pair ha hb]
      have hI1 : G.IsIndepSet ((R ∪ {i₃, b} : Finset V) : Set V) :=
        isIndepSet_union_pair hRind hR_i3 (fun r hr hadj ↦ hIs (hRsub hr) hb hadj.ne hadj)
          (fun hadj ↦ hab (hY'inter b hb hadj).symm)
      have hI2 : G.IsIndepSet ((R ∪ {i₃, i₁} : Finset V) : Set V) :=
        isIndepSet_union_pair hRind hR_i3 (not_adj_of_disjoint_projClass (hRsub.trans hIsX) hi₁
          (hYab ▸ disjoint_pair_erase_erase I_s a b)) (fun hadj ↦ hI hi₃I hi₁I hadj.ne hadj)
      have hUR : (R : Set V) ⊆ U := Finset.coe_subset.mpr (hRsub.trans Finset.subset_union_left)
      have hUIs : ∀ z ∈ I_s, z ∈ U := fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
      have hUI : ∀ z ∈ I, z ∈ U := fun _ hz ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ hz)
      have hs1 := jump_pair_l hI0 hI1 hUR (hUIs a ha) (hUI i₃ hi₃I) (hUIs b hb) haR
        (hnR i₃ hi₃I) hab (hne a ha i₃ hi₃I) (hne b hb i₃ hi₃I).symm
      have hs2 := jump_pair_r hI1 hI2 hUR (hUI i₃ hi₃I) (hUIs b hb) (hUI i₁ hi₁I) hbR
        (hnR i₁ hi₁I) (hne b hb i₃ hi₃I) (hne b hb i₁ hi₁I) hi3_ne1.symm
      have hs3 : TokenJumpReachableWithin G U (R ∪ {i₃, i₁}) (R ∪ {i₁, i₂}) := by
        rw [Finset.pair_comm i₁ i₂]
        exact jump_pair_l hI2 (by rw [Finset.pair_comm]; exact (isGreedy_iff.mp hgr).1) hUR
          (hUI i₃ hi₃I) (hUI i₂ hi₂I) (hUI i₁ hi₁I) (hnR i₃ hi₃I) (hnR i₂ hi₂I)
          hi3_ne1 hi3_ne2 hi12.symm
      have hreach := (hs1.trans hs2).trans hs3
      rwa [erase_erase_union_pair ha hb] at hreach
    rcases Finset.mem_insert.mp (hYeq ▸ hxY) with hxj1 | hx2
    · exact hwg.tokenJumpReachableWithin_of_activation (by rw [Finset.coe_union])
        (hact_from j₁ j₂ hxj1.symm hYeq hwg) hJI hJcard
    · have hact := hact_from j₂ j₁ (Finset.mem_singleton.mp hx2).symm
        (by rw [Finset.pair_comm]; exact hYeq) (isWeaklyGreedyWith_swap_left hwg)
      rw [Finset.erase_right_comm] at hact
      exact hwg.tokenJumpReachableWithin_of_activation (by rw [Finset.coe_union]) hact hJI hJcard
  · exact lem_hardcase_threeClean hIsX hY hYlock hwg hi₁ hJI hJcard

/-- Dichotomy for a $3$-clean independent set `I`: either its witness $2$-class `Y` is locked in
`I_s` (with `Y = {j₁, j₂}` the $I_s$-activation pair), or `I_s` can be reconfigured into every
`I_s.card`-element subset `J ⊆ I` within `I_s ∪ I`. -/
theorem IsThreeClean.isLocked_or_reachable {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} (h : IsThreeClean G X I_s I) (hIsX : I_s ⊆ X) :
    (∃ Y ∈ twoClassKeys G X, IsLocked I_s Y ∧ ∃ j₁ j₂ i₁ i₂ i₃ : V,
      Y = {j₁, j₂} ∧ IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂ ∧
      i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧ i₃ ∈ projClass G X Y ∧
      i₃ ∈ I ∧ i₃ ≠ i₁ ∧ i₃ ≠ i₂) ∨
    (∀ J ⊆ I, J.card = I_s.card →
      TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V) I_s J) := by
  rcases isThreeClean_iff.mp h with
    ⟨_, _, Y, hY, j₁, j₂, i₁, i₂, i₃, hwg, hi₁, hi₂, hi₃, hi₃I, hne1, hne2⟩
  by_cases hlock : Y ⊆ I_s
  · exact Or.inl ⟨Y, hY, isLocked_iff.mpr hlock, j₁, j₂, i₁, i₂, i₃,
      eq_pair_of_locked_of_weaklyGreedy hY hlock hwg hi₁, hwg, hi₁, hi₂, hi₃, hi₃I, hne1, hne2⟩
  · exact Or.inr fun J hJI hJcard ↦ lem_hardcase_threeClean hIsX hY hlock hwg hi₁ hJI hJcard

/-- Dichotomy for a $(2,2)$-clean independent set `I`: either both witness $2$-classes `Y, Y'` are
locked in `I_s` (with `Y = {x, j₁}` the $I_s$-activation pair and `Y' = {x, j₂}` with `j₁ ≠ j₂`),
or `I_s` can be reconfigured into every `I_s.card`-element subset `J ⊆ I` within `I_s ∪ I`. -/
theorem IsTwoTwoClean.isLocked_or_reachable {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} (h : IsTwoTwoClean G X I_s I) (hIsX : I_s ⊆ X) :
    (∃ Y ∈ twoClassKeys G X, ∃ Y' ∈ twoClassKeys G X,
      Y ≠ Y' ∧ IsLocked I_s Y ∧ IsLocked I_s Y' ∧
      ∃ x j₁ j₂ i₁ i₂ i₃ i₄ : V,
        Y = {x, j₁} ∧ Y' = {x, j₂} ∧ j₁ ≠ j₂ ∧ IsWeaklyGreedyWith G I_s I x j₁ i₁ i₂ ∧
        i₁ ∈ projClass G X Y ∧ i₂ ∈ projClass G X Y ∧
        i₃ ∈ projClass G X Y' ∧ i₄ ∈ projClass G X Y' ∧
        i₃ ∈ I ∧ i₄ ∈ I ∧ i₃ ≠ i₄) ∨
    (∀ J ⊆ I, J.card = I_s.card →
      TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V) I_s J) := by
  rcases isTwoTwoClean_iff.mp h with
    ⟨_, _, Y, hY, Y', hY', hneY, ⟨x, hxY, hxY'⟩, j₁, j₂, i₁, i₂, i₃, i₄,
      hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, hne34⟩
  by_cases hlock : Y ∪ Y' ⊆ I_s
  · left
    have hYlock := Finset.subset_union_left.trans hlock
    have hY'lock := Finset.subset_union_right.trans hlock
    have hYeq := eq_pair_of_locked_of_weaklyGreedy hY hYlock hwg hi₁
    obtain ⟨u, v, _, hY'uv⟩ := Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hY').2.1
    obtain ⟨w, hY'eq⟩ : ∃ w, Y' = {x, w} := (Finset.mem_insert.mp (hY'uv ▸ hxY')).elim
      (fun hxu ↦ ⟨v, by rw [hxu]; exact hY'uv⟩)
      (fun hv ↦ ⟨u, by rw [Finset.mem_singleton.mp hv, Finset.pair_comm]; exact hY'uv⟩)
    rcases Finset.mem_insert.mp (hYeq ▸ hxY) with rfl | hx2
    · exact ⟨Y, hY, Y', hY', hneY, isLocked_iff.mpr hYlock, isLocked_iff.mpr hY'lock,
        x, j₂, w, i₁, i₂, i₃, i₄, hYeq, hY'eq, fun e ↦ hneY (by rw [hYeq, hY'eq, e]), hwg,
        hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, hne34⟩
    · have hxj2 : x = j₂ := Finset.mem_singleton.mp hx2; subst hxj2
      have hYeq' : Y = {x, j₁} := by rw [Finset.pair_comm]; exact hYeq
      exact ⟨Y, hY, Y', hY', hneY, isLocked_iff.mpr hYlock, isLocked_iff.mpr hY'lock,
        x, j₁, w, i₁, i₂, i₃, i₄, hYeq', hY'eq, fun e ↦ hneY (by rw [hYeq', hY'eq, e]),
        isWeaklyGreedyWith_swap_left hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, hne34⟩
  · exact Or.inr fun J hJI hJcard ↦
      lem_hardcase_twoTwoClean hIsX hY hY' hneY hxY hxY' hlock hwg hi₁ hi₂ hi₃ hi₃I hJI hJcard

end HardCase

/-! ### 2. Lemma `\label{lem:atmost8}`: Reconfiguration Using One External Vertex -/

section AtMost8

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma activate_with_nonadj_in_class {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y : Finset V} {j₁ j₂ i₁ i₂ i_b a : V}
    (hIsX : I_s ⊆ X) (hYeq : Y = {j₁, j₂})
    (hwg : IsWeaklyGreedyWith G I_s I j₁ j₂ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) (hi₂ : i₂ ∈ projClass G X Y)
    (hib : i_b ∈ projClass G X Y) (hibI : i_b ∈ I)
    (haIs : a ∉ I_s) (haNbr : ∀ u ∈ I_s, ¬ G.Adj u a) (hnadj : ¬ G.Adj a i_b) :
    TokenJumpReachableWithin G ((I_s ∪ I ∪ {a} : Finset V) : Set V)
      I_s ((I_s.erase j₁).erase j₂ ∪ {i₁, i₂}) := by
  rcases isWeaklyGreedyWith_iff.mp hwg with
    ⟨hIs, hI, hdisj, hj₁, hj₂, hj12, hi₁I, hi₂I, hi12, hgr⟩
  let R := (I_s.erase j₁).erase j₂; let U : Set V := ((I_s ∪ I ∪ {a} : Finset V) : Set V)
  have hRsub : R ⊆ I_s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hRind : G.IsIndepSet (R : Set V) := hIs.mono (Finset.coe_subset.mpr hRsub)
  have hj₁R : j₁ ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hj₂R : j₂ ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have haR : a ∉ R := fun h ↦ haIs (hRsub h)
  have hnR : ∀ v ∈ I, v ∉ R := fun _ hv h ↦ Finset.disjoint_right.mp hdisj hv (hRsub h)
  have haY : ∀ v ∈ projClass G X Y, a ≠ v := fun _ hv e ↦
    haNbr j₁ hj₁ (e ▸ (adj_of_mem_projClass hv (hYeq ▸ by simp)).symm)
  have hne : ∀ u ∈ I_s, ∀ v ∈ I, u ≠ v := fun _ hu _ hv e ↦
    Finset.disjoint_left.mp hdisj hu (e ▸ hv)
  have haIs' : ∀ u ∈ I_s, a ≠ u := fun _ hu e ↦ haIs (e ▸ hu)
  have hRY : ∀ v ∈ projClass G X Y, ∀ r ∈ R, ¬ G.Adj r v := fun _ hv ↦
    not_adj_of_disjoint_projClass (hRsub.trans hIsX) hv (hYeq ▸ disjoint_pair_erase_erase I_s j₁ j₂)
  have hI0 : G.IsIndepSet ((R ∪ {j₁, j₂} : Finset V) : Set V) := by
    rwa [erase_erase_union_pair hj₁ hj₂]
  have hI1 : G.IsIndepSet ((R ∪ {a, j₂} : Finset V) : Set V) :=
    isIndepSet_union_pair hRind (fun r hr ↦ haNbr r (hRsub hr))
      (fun r hr hadj ↦ hIs (hRsub hr) hj₂ hadj.ne hadj) (fun hadj ↦ haNbr j₂ hj₂ hadj.symm)
  have hI2 : G.IsIndepSet ((R ∪ {a, i_b} : Finset V) : Set V) :=
    isIndepSet_union_pair hRind (fun r hr ↦ haNbr r (hRsub hr)) (hRY i_b hib) hnadj
  have hUR : (R : Set V) ⊆ U := Finset.coe_subset.mpr
    (hRsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hUa : a ∈ U := Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hUIs : ∀ z ∈ I_s, z ∈ U := fun _ hz ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hUI : ∀ z ∈ I, z ∈ U := fun _ hz ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have hs12 := (jump_pair_l hI0 hI1 hUR (hUIs j₁ hj₁) hUa (hUIs j₂ hj₂) hj₁R haR hj12
      (haIs' j₁ hj₁).symm (haIs' j₂ hj₂)).trans
    (jump_pair_r hI1 hI2 hUR hUa (hUIs j₂ hj₂) (hUI i_b hibI) hj₂R (hnR i_b hibI)
      (haIs' j₂ hj₂).symm (hne j₂ hj₂ i_b hibI) (haY i_b hib).symm)
  have htail : TokenJumpReachableWithin G U (R ∪ {a, i_b}) (R ∪ {i₁, i₂}) := by
    by_cases h1 : i_b = i₁
    · subst i_b; rw [Finset.pair_comm i₁ i₂]
      exact jump_pair_l hI2 (by rw [Finset.pair_comm]; exact (isGreedy_iff.mp hgr).1) hUR hUa
        (hUI i₂ hi₂I) (hUI i₁ hi₁I) haR (hnR i₂ hi₂I) (haY i₁ hi₁) (haY i₂ hi₂) hi12.symm
    · by_cases h2 : i_b = i₂
      · subst i_b
        exact jump_pair_l hI2 (isGreedy_iff.mp hgr).1 hUR hUa (hUI i₁ hi₁I) (hUI i₂ hi₂I) haR
          (hnR i₁ hi₁I) (haY i₂ hi₂) (haY i₁ hi₁) hi12
      · have hI3 : G.IsIndepSet ((R ∪ {i₁, i_b} : Finset V) : Set V) :=
          isIndepSet_union_pair hRind (hRY i₁ hi₁) (hRY i_b hib)
            (fun hadj ↦ hI hi₁I hibI hadj.ne hadj)
        exact (jump_pair_l hI2 hI3 hUR hUa (hUI i₁ hi₁I) (hUI i_b hibI) haR (hnR i₁ hi₁I)
            (haY i_b hib) (haY i₁ hi₁) (Ne.symm h1)).trans
          (jump_pair_r hI3 (isGreedy_iff.mp hgr).1 hUR (hUI i₁ hi₁I) (hUI i_b hibI) (hUI i₂ hi₂I)
            (hnR i_b hibI) (hnR i₂ hi₂I) h1 h2 hi12.symm)
  have hreach := hs12.trans htail; rwa [erase_erase_union_pair hj₁ hj₂] at hreach

private lemma activate_twoTwoClean_with_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I Y Y' : Finset V} {x j₁ j₂ i₁ i₂ i₃ i₄ a : V}
    (hIsX : I_s ⊆ X) (hY' : Y' ∈ twoClassKeys G X) (hneY : Y ≠ Y') (hY'lock : Y' ⊆ I_s)
    (hYeq : Y = {x, j₁}) (hY'eq : Y' = {x, j₂}) (hj12 : j₁ ≠ j₂)
    (hwg : IsWeaklyGreedyWith G I_s I x j₁ i₁ i₂)
    (hi₁ : i₁ ∈ projClass G X Y) (hi₂ : i₂ ∈ projClass G X Y)
    (hi₃ : i₃ ∈ projClass G X Y') (hi₄ : i₄ ∈ projClass G X Y')
    (hi₃I : i₃ ∈ I) (hi₄I : i₄ ∈ I) (hne34 : i₃ ≠ i₄)
    (haIs : a ∉ I_s) (haNbr : ∀ u ∈ I_s, ¬ G.Adj u a) (hnadj : ¬ G.Adj a i₃) :
    TokenJumpReachableWithin G ((I_s ∪ I ∪ {a} : Finset V) : Set V)
      I_s ((I_s.erase x).erase j₁ ∪ {i₁, i₂}) := by
  rcases isWeaklyGreedyWith_iff.mp hwg with
    ⟨hIs, hI, hdisj, hxIs, hj₁Is, hxj1, hi₁I, hi₂I, hi12, _⟩
  have hj₂Is : j₂ ∈ I_s := hY'lock (hY'eq ▸ by simp)
  have hxj2 : x ≠ j₂ := fun e ↦ by
    subst e; have hc := (mem_twoClassKeys_iff.mp hY').2.1; rw [hY'eq] at hc; simp at hc
  let R := ((I_s.erase x).erase j₁).erase j₂
  let U : Set V := ((I_s ∪ I ∪ {a} : Finset V) : Set V)
  have hRsub : R ⊆ I_s :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _)
  have hRind : G.IsIndepSet (R : Set V) := hIs.mono (Finset.coe_subset.mpr hRsub)
  have hnx : x ∉ R := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
  have hnj1 : j₁ ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hnj2 : j₂ ∉ R := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hna : a ∉ R := fun h ↦ haIs (hRsub h)
  have hnI : ∀ v ∈ I, v ∉ R := fun _ hv h ↦ Finset.disjoint_right.mp hdisj hv (hRsub h)
  have hnAdj_I : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := fun _ hu _ hv h ↦ hI hu hv h.ne h
  have hnR_Is : ∀ z ∈ I_s, ∀ r ∈ R, ¬ G.Adj r z := fun _ hz _ hr h ↦ hIs (hRsub hr) hz h.ne h
  have hnR_a : ∀ r ∈ R, ¬ G.Adj r a := fun r hr ↦ haNbr r (hRsub hr)
  have hnR_Y : ∀ v ∈ projClass G X Y, ∀ r ∈ R, ¬ G.Adj r v := fun _ hv ↦
    not_adj_of_disjoint_projClass (hRsub.trans hIsX) hv
      ((hYeq ▸ disjoint_pair_erase_erase I_s x j₁).mono_right (Finset.erase_subset _ _))
  have hnR_Y' : ∀ v ∈ projClass G X Y', ∀ r ∈ R, ¬ G.Adj r v := fun _ hv ↦
    not_adj_of_disjoint_projClass (hRsub.trans hIsX) hv (Finset.disjoint_left.mpr fun _ hz ↦ by
      rw [hY'eq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exacts [hnx, hnj2])
  have hj1_Y' : ∀ v ∈ projClass G X Y', ¬ G.Adj j₁ v := fun _ hv h ↦ by
    have h1 := (adj_iff_mem_of_mem_projClass hv (hIsX hj₁Is)).mp h.symm
    rw [hY'eq] at h1; rcases Finset.mem_insert.mp h1 with e | e
    exacts [hxj1 e.symm, hj12 (Finset.mem_singleton.mp e)]
  have hj2_Y : ∀ v ∈ projClass G X Y, ¬ G.Adj j₂ v := fun _ hv h ↦ by
    have h2 := (adj_iff_mem_of_mem_projClass hv (hIsX hj₂Is)).mp h.symm
    rw [hYeq] at h2; rcases Finset.mem_insert.mp h2 with e | e
    exacts [hxj2 e.symm, hj12 (Finset.mem_singleton.mp e).symm]
  have hdYY' : ∀ u ∈ projClass G X Y, ∀ v ∈ projClass G X Y', u ≠ v := fun _ hu _ hv e ↦
    Finset.disjoint_left.mp (disjoint_projClass hneY) hu (e ▸ hv)
  have haY' : ∀ v ∈ projClass G X Y', a ≠ v := fun _ hv e ↦
    haNbr x hxIs (e ▸ (adj_of_mem_projClass hv (hY'eq ▸ by simp)).symm)
  have hneII : ∀ u ∈ I_s, ∀ v ∈ I, u ≠ v := fun _ hu _ hv e ↦
    Finset.disjoint_left.mp hdisj hu (e ▸ hv)
  have haIs' : ∀ u ∈ I_s, a ≠ u := fun _ hu e ↦ haIs (e ▸ hu)
  have hS0 : I_s = R ∪ {x, j₁, j₂} := by
    ext z; simp only [R, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h1 : z = x <;> by_cases h2 : z = j₁ <;> by_cases h3 : z = j₂ <;>
      simp [h1, h2, h3, hxIs, hj₁Is, hj₂Is]
  have hS6 : (I_s.erase x).erase j₁ ∪ {i₁, i₂} = R ∪ {j₂, i₁, i₂} := by
    ext z; simp only [R, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases h : z = j₂; · subst h; simp [hxj2.symm, hj12.symm, hj₂Is]
    · simp [h]
  have hI0 : G.IsIndepSet ((R ∪ {x, j₁, j₂} : Finset V) : Set V) := by rwa [← hS0]
  have hI1 : G.IsIndepSet ((R ∪ {a, j₁, j₂} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind hnR_a (hnR_Is j₁ hj₁Is) (hnR_Is j₂ hj₂Is)
      (fun h ↦ haNbr j₁ hj₁Is h.symm) (fun h ↦ haNbr j₂ hj₂Is h.symm)
      (fun h ↦ hIs hj₁Is hj₂Is hj12 h)
  have hI2 : G.IsIndepSet ((R ∪ {i₃, a, j₁} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind (hnR_Y' i₃ hi₃) hnR_a (hnR_Is j₁ hj₁Is)
      (fun h ↦ hnadj h.symm) (fun h ↦ hj1_Y' i₃ hi₃ h.symm) (fun h ↦ haNbr j₁ hj₁Is h.symm)
  have hI3 : G.IsIndepSet ((R ∪ {i₄, i₃, j₁} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind (hnR_Y' i₄ hi₄) (hnR_Y' i₃ hi₃) (hnR_Is j₁ hj₁Is)
      (hnAdj_I i₄ hi₄I i₃ hi₃I) (fun h ↦ hj1_Y' i₄ hi₄ h.symm) (fun h ↦ hj1_Y' i₃ hi₃ h.symm)
  have hI4 : G.IsIndepSet ((R ∪ {i₁, i₄, i₃} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind (hnR_Y i₁ hi₁) (hnR_Y' i₄ hi₄) (hnR_Y' i₃ hi₃)
      (hnAdj_I i₁ hi₁I i₄ hi₄I) (hnAdj_I i₁ hi₁I i₃ hi₃I) (hnAdj_I i₄ hi₄I i₃ hi₃I)
  have hI5 : G.IsIndepSet ((R ∪ {i₂, i₁, i₄} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind (hnR_Y i₂ hi₂) (hnR_Y i₁ hi₁) (hnR_Y' i₄ hi₄)
      (hnAdj_I i₂ hi₂I i₁ hi₁I) (hnAdj_I i₂ hi₂I i₄ hi₄I) (hnAdj_I i₁ hi₁I i₄ hi₄I)
  have hI6 : G.IsIndepSet ((R ∪ {j₂, i₁, i₂} : Finset V) : Set V) :=
    isIndepSet_union_triple hRind (hnR_Is j₂ hj₂Is) (hnR_Y i₁ hi₁) (hnR_Y i₂ hi₂)
      (hj2_Y i₁ hi₁) (hj2_Y i₂ hi₂) (hnAdj_I i₁ hi₁I i₂ hi₂I)
  have hUR : (R : Set V) ⊆ U := Finset.coe_subset.mpr
    (hRsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hUa : a ∈ U := Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self a))
  have hUIs : ∀ z ∈ I_s, z ∈ U := fun _ hz ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hUI : ∀ z ∈ I, z ∈ U := fun _ hz ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have hrot : ∀ p q r : V, ({p, q, r} : Finset V) = {r, p, q} := fun _ _ _ ↦ by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hsw : ∀ p q r : V, ({p, q, r} : Finset V) = {q, p, r} := fun _ _ _ ↦ by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs1 := jump_triple_l hI0 hI1 hUR (hUIs x hxIs) hUa (hUIs j₁ hj₁Is) (hUIs j₂ hj₂Is)
    hnx hna hxj1 hxj2 (haIs' x hxIs).symm (haIs' j₁ hj₁Is) (haIs' j₂ hj₂Is)
  have hs2 : TokenJumpReachableWithin G U (R ∪ {a, j₁, j₂}) (R ∪ {i₃, a, j₁}) := by
    rw [hrot a j₁ j₂]; exact jump_triple_l (by rwa [← hrot]) hI2 hUR (hUIs j₂ hj₂Is)
      (hUI i₃ hi₃I) hUa (hUIs j₁ hj₁Is) hnj2 (hnI i₃ hi₃I) (haIs' j₂ hj₂Is).symm hj12.symm
      (hneII j₂ hj₂Is i₃ hi₃I) (haY' i₃ hi₃).symm (hneII j₁ hj₁Is i₃ hi₃I).symm
  have hs3 : TokenJumpReachableWithin G U (R ∪ {i₃, a, j₁}) (R ∪ {i₄, i₃, j₁}) := by
    rw [hsw i₃ a j₁]; exact jump_triple_l (by rwa [← hsw]) hI3 hUR hUa (hUI i₄ hi₄I)
      (hUI i₃ hi₃I) (hUIs j₁ hj₁Is) hna (hnI i₄ hi₄I) (haY' i₃ hi₃) (haIs' j₁ hj₁Is)
      (haY' i₄ hi₄) hne34.symm (hneII j₁ hj₁Is i₄ hi₄I).symm
  have hs4 : TokenJumpReachableWithin G U (R ∪ {i₄, i₃, j₁}) (R ∪ {i₁, i₄, i₃}) := by
    rw [hrot i₄ i₃ j₁]; exact jump_triple_l (by rwa [← hrot]) hI4 hUR (hUIs j₁ hj₁Is)
      (hUI i₁ hi₁I) (hUI i₄ hi₄I) (hUI i₃ hi₃I) hnj1 (hnI i₁ hi₁I) (hneII j₁ hj₁Is i₄ hi₄I)
      (hneII j₁ hj₁Is i₃ hi₃I) (hneII j₁ hj₁Is i₁ hi₁I) (hdYY' i₁ hi₁ i₄ hi₄) (hdYY' i₁ hi₁ i₃ hi₃)
  have hs5 : TokenJumpReachableWithin G U (R ∪ {i₁, i₄, i₃}) (R ∪ {i₂, i₁, i₄}) := by
    rw [hrot i₁ i₄ i₃]; exact jump_triple_l (by rwa [← hrot]) hI5 hUR (hUI i₃ hi₃I)
      (hUI i₂ hi₂I) (hUI i₁ hi₁I) (hUI i₄ hi₄I) (hnI i₃ hi₃I) (hnI i₂ hi₂I)
      (hdYY' i₁ hi₁ i₃ hi₃).symm hne34 (hdYY' i₂ hi₂ i₃ hi₃).symm hi12.symm (hdYY' i₂ hi₂ i₄ hi₄)
  have hs6 : TokenJumpReachableWithin G U (R ∪ {i₂, i₁, i₄}) (R ∪ {j₂, i₁, i₂}) := by
    rw [hsw i₂ i₁ i₄, hrot i₁ i₂ i₄]
    exact jump_triple_l (by rwa [← hrot, ← hsw]) hI6 hUR (hUI i₄ hi₄I) (hUIs j₂ hj₂Is)
      (hUI i₁ hi₁I) (hUI i₂ hi₂I) (hnI i₄ hi₄I) hnj2 (hdYY' i₁ hi₁ i₄ hi₄).symm
      (hdYY' i₂ hi₂ i₄ hi₄).symm (hneII j₂ hj₂Is i₄ hi₄I).symm (hneII j₂ hj₂Is i₁ hi₁I)
      (hneII j₂ hj₂Is i₂ hi₂I)
  have hreach := ((((hs1.trans hs2).trans hs3).trans hs4).trans hs5).trans hs6
  rwa [← hS0, ← hS6] at hreach

/-- **Lemma `\label{lem:atmost8}` ($K_{3,3}$-subgraph-free form)**: if `G` contains no $K_{3,3}$
subgraph, `I` is clean for `I_s ⊆ X`, and at least `3` vertices lie outside the closed
neighborhood $N[I_s]$, then there exists a single external vertex `a ∉ I_s` (non-adjacent to `I_s`)
such that `I_s` can be reconfigured into every `I_s.card`-element subset `J ⊆ I` within
`I_s ∪ I ∪ {a}`. -/
theorem lem_atmost8 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK33 : ∀ A B : Finset V, A.card = 3 → B.card = 3 → Disjoint A B →
      ¬ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    {X I_s I : Finset V} (hIsX : I_s ⊆ X) (hclean : IsClean G X I_s I)
    (hfree : 3 ≤ (Finset.univ.filter fun v ↦ v ∉ I_s ∧ ∀ u ∈ I_s, ¬ G.Adj u v).card) :
    ∃ a : V, a ∉ I_s ∧ (∀ u ∈ I_s, ¬ G.Adj u a) ∧
      ∀ J ⊆ I, J.card = I_s.card →
        TokenJumpReachableWithin G ((I_s ∪ I ∪ {a} : Finset V) : Set V) I_s J := by
  set A : Finset V := Finset.univ.filter fun v ↦ v ∉ I_s ∧ ∀ u ∈ I_s, ¬ G.Adj u v
  have hA : ∀ a ∈ A, a ∉ I_s ∧ ∀ u ∈ I_s, ¬ G.Adj u a := fun _ ha ↦ (Finset.mem_filter.mp ha).2
  have hsub_u : ∀ a : V, ((I_s ∪ I : Finset V) : Set V) ⊆ ((I_s ∪ I ∪ {a} : Finset V) : Set V) :=
    fun _ ↦ Finset.coe_subset.mpr Finset.subset_union_left
  have hsub_u' : ∀ a : V, (I_s : Set V) ∪ (I : Set V) ⊆ ((I_s ∪ I ∪ {a} : Finset V) : Set V) :=
    fun a ↦ by rw [← Finset.coe_union]; exact hsub_u a
  have hof_reach : (∀ J ⊆ I, J.card = I_s.card →
      TokenJumpReachableWithin G ((I_s ∪ I : Finset V) : Set V) I_s J) →
      ∃ a : V, a ∉ I_s ∧ (∀ u ∈ I_s, ¬ G.Adj u a) ∧ ∀ J ⊆ I, J.card = I_s.card →
        TokenJumpReachableWithin G ((I_s ∪ I ∪ {a} : Finset V) : Set V) I_s J := fun hr ↦ by
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact ⟨a, (hA a haA).1, (hA a haA).2, fun J hJI hJc ↦ (hr J hJI hJc).mono_set (hsub_u a)⟩
  rcases isClean_iff.mp hclean with ⟨hIind, _, hgr⟩ | hweak
  · refine hof_reach fun J hJI hJcard ↦ ?_
    obtain ⟨I', hI'sub, hI'card, hreach1⟩ := hgr.exists_tokenJumpReachableWithin
    rw [Finset.coe_union]
    exact hreach1.trans ((tokenJumpReachableWithin_of_subset_isIndepSet hIind
      (Finset.coe_subset.mpr hI'sub) (Finset.coe_subset.mpr hJI)
      (hI'card.trans hJcard.symm)).mono_set Set.subset_union_right)
  · rcases isWeaklyClean_iff.mp hweak with h3 | h22
    · rcases h3.isLocked_or_reachable hIsX with
        ⟨Y, _, _, j₁, j₂, i₁, i₂, i₃, hYeq, hwg, hi₁, hi₂, hi₃, hi₃I, hne31, hne32⟩ | hreach
      · rcases isWeaklyGreedyWith_iff.mp hwg with ⟨_, _, _, hj₁, _, _, hi₁I, hi₂I, hi12, _⟩
        have hdisj : ∀ a ∈ A, a ≠ i₁ ∧ a ≠ i₂ ∧ a ≠ i₃ := fun a ha ↦
          ⟨fun e ↦ (hA a ha).2 j₁ hj₁ (e ▸ (adj_of_mem_projClass hi₁ (hYeq ▸ by simp)).symm),
           fun e ↦ (hA a ha).2 j₁ hj₁ (e ▸ (adj_of_mem_projClass hi₂ (hYeq ▸ by simp)).symm),
           fun e ↦ (hA a ha).2 j₁ hj₁ (e ▸ (adj_of_mem_projClass hi₃ (hYeq ▸ by simp)).symm)⟩
        obtain ⟨a, haA, hnadj⟩ := exists_nonadj_of_K33_free hK33 hfree hi12 hne31.symm hne32.symm
          hdisj
        obtain ⟨haIs, haNbr⟩ := hA a haA
        refine ⟨a, haIs, haNbr, fun J hJI hJcard ↦ hwg.tokenJumpReachableWithin_of_activation
          (hsub_u' a) ?_ hJI hJcard⟩
        rcases hnadj with hn | hn | hn
        exacts [activate_with_nonadj_in_class hIsX hYeq hwg hi₁ hi₂ hi₁ hi₁I haIs haNbr hn,
          activate_with_nonadj_in_class hIsX hYeq hwg hi₁ hi₂ hi₂ hi₂I haIs haNbr hn,
          activate_with_nonadj_in_class hIsX hYeq hwg hi₁ hi₂ hi₃ hi₃I haIs haNbr hn]
      · exact hof_reach hreach
    · rcases h22.isLocked_or_reachable hIsX with
        ⟨Y, _, Y', hY', hneY, _, hY'lock, x, j₁, j₂, i₁, i₂, i₃, i₄,
          hYeq, hY'eq, hj12, hwg, hi₁, hi₂, hi₃, hi₄, hi₃I, hi₄I, hne34⟩ | hreach
      · rcases isWeaklyGreedyWith_iff.mp hwg with ⟨_, _, _, hxIs, _, _, hi₁I, hi₂I, hi12, _⟩
        have hdisj : ∀ a ∈ A, a ≠ i₁ ∧ a ≠ i₂ ∧ a ≠ i₃ := fun a ha ↦
          ⟨fun e ↦ (hA a ha).2 x hxIs (e ▸ (adj_of_mem_projClass hi₁ (hYeq ▸ by simp)).symm),
           fun e ↦ (hA a ha).2 x hxIs (e ▸ (adj_of_mem_projClass hi₂ (hYeq ▸ by simp)).symm),
           fun e ↦ (hA a ha).2 x hxIs (e ▸ (adj_of_mem_projClass hi₃ (hY'eq ▸ by simp)).symm)⟩
        obtain ⟨a, haA, hnadj⟩ := exists_nonadj_of_K33_free hK33 hfree hi12
          (fun e ↦ Finset.disjoint_left.mp (disjoint_projClass hneY) hi₁ (e ▸ hi₃))
          (fun e ↦ Finset.disjoint_left.mp (disjoint_projClass hneY) hi₂ (e ▸ hi₃)) hdisj
        obtain ⟨haIs, haNbr⟩ := hA a haA
        refine ⟨a, haIs, haNbr, fun J hJI hJcard ↦ hwg.tokenJumpReachableWithin_of_activation
          (hsub_u' a) ?_ hJI hJcard⟩
        rcases hnadj with hn | hn | hn
        exacts [activate_with_nonadj_in_class hIsX hYeq hwg hi₁ hi₂ hi₁ hi₁I haIs haNbr hn,
          activate_with_nonadj_in_class hIsX hYeq hwg hi₁ hi₂ hi₂ hi₂I haIs haNbr hn,
          activate_twoTwoClean_with_aux hIsX hY' hneY (isLocked_iff.mp hY'lock) hYeq hY'eq
            hj12 hwg hi₁ hi₂ hi₃ hi₄ hi₃I hi₄I hne34 haIs haNbr hn]
      · exact hof_reach hreach

/-- Planar specialization of Lemma `\label{lem:atmost8}`: every topologically planar graph
excludes $K_{3,3}$ as a subgraph. -/
theorem lem_atmost8_of_planar {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I : Finset V} (hIsX : I_s ⊆ X)
    (hclean : IsClean G X I_s I)
    (hfree : 3 ≤ (Finset.univ.filter fun v ↦ v ∉ I_s ∧ ∀ u ∈ I_s, ¬ G.Adj u v).card) :
    ∃ a : V, a ∉ I_s ∧ (∀ u ∈ I_s, ¬ G.Adj u a) ∧
      ∀ J ⊆ I, J.card = I_s.card →
        TokenJumpReachableWithin G ((I_s ∪ I ∪ {a} : Finset V) : Set V) I_s J := by
  refine lem_atmost8 (fun A B hA hB hdisj hadj ↦ ?_) hIsX hclean hfree
  let eA : Fin 3 ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin 3 ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  refine ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp
      hG).not_isMinor_completeBipartiteGraph_fin3 <|
    IsMinor.of_injective_of_adj (f := Sum.elim (fun i ↦ (eA i).1) (fun j ↦ (eB j).1))
      (by rintro (i₁ | j₁) (i₂ | j₂) e
          · exact congrArg Sum.inl (eA.injective (Subtype.ext e))
          · simp only [Sum.elim_inl, Sum.elim_inr] at e
            exact (Finset.disjoint_left.mp hdisj (eA i₁).2 (e ▸ (eB j₂).2)).elim
          · simp only [Sum.elim_inl, Sum.elim_inr] at e
            exact (Finset.disjoint_right.mp hdisj (eB j₁).2 (e ▸ (eA i₂).2)).elim
          · exact congrArg Sum.inr (eB.injective (Subtype.ext e)))
      (fun u v huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · simp at huv
        · exact hadj (eA i).1 (eA i).2 (eB j').1 (eB j').2
        · exact (hadj (eA i').1 (eA i').2 (eB j).1 (eB j).2).symm
        · simp at huv)

end AtMost8

/-! ### 3. Good and Bad $2$-Classes and Corollary `\label{cor:condition}` -/

section GoodBadClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family of $2$-class key pairs `Y` that are good (unlocked) for `I_s`, i.e., `¬ Y ⊆ I_s`. -/
def goodTwoClassKeys (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    Finset (Finset V) :=
  (twoClassKeys G X).filter (fun Y ↦ ¬ Y ⊆ I_s)

/-- Explicit unfolding of `goodTwoClassKeys`. -/
theorem goodTwoClassKeys_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    goodTwoClassKeys G X I_s = (twoClassKeys G X).filter (fun Y ↦ ¬ Y ⊆ I_s) := by rfl

/-- Membership characterization of `goodTwoClassKeys`. -/
@[simp, grind =]
theorem mem_goodTwoClassKeys_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s Y : Finset V} :
    Y ∈ goodTwoClassKeys G X I_s ↔
      Y ⊆ X ∧ Y.card = 2 ∧ (projClass G X Y).Nonempty ∧ ¬ Y ⊆ I_s := by
  simp only [goodTwoClassKeys, Finset.mem_filter, mem_twoClassKeys_iff, and_assoc]

/-- The family of $2$-class key pairs `Y` that are bad (locked) for `I_s`, i.e., `Y ⊆ I_s`. -/
def badTwoClassKeys (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    Finset (Finset V) :=
  (twoClassKeys G X).filter (fun Y ↦ Y ⊆ I_s)

/-- Explicit unfolding of `badTwoClassKeys`. -/
theorem badTwoClassKeys_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    badTwoClassKeys G X I_s = (twoClassKeys G X).filter (fun Y ↦ Y ⊆ I_s) := by rfl

/-- Membership characterization of `badTwoClassKeys`. -/
@[simp, grind =]
theorem mem_badTwoClassKeys_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s Y : Finset V} :
    Y ∈ badTwoClassKeys G X I_s ↔
      Y ⊆ X ∧ Y.card = 2 ∧ (projClass G X Y).Nonempty ∧ Y ⊆ I_s := by
  simp only [badTwoClassKeys, Finset.mem_filter, mem_twoClassKeys_iff, and_assoc]

/-- The union of all $2$-classes that are good for `I_s`. -/
def goodClassC2 (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) : Finset V :=
  (goodTwoClassKeys G X I_s).biUnion (projClass G X)

/-- Explicit unfolding of `goodClassC2`. -/
theorem goodClassC2_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    goodClassC2 G X I_s = (goodTwoClassKeys G X I_s).biUnion (projClass G X) := by rfl

/-- Membership characterization of `goodClassC2`. -/
@[simp, grind =]
theorem mem_goodClassC2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s : Finset V} {v : V} :
    v ∈ goodClassC2 G X I_s ↔ v ∉ X ∧ (xNbr G X v).card = 2 ∧ ¬ xNbr G X v ⊆ I_s := by
  simp only [goodClassC2, Finset.mem_biUnion, mem_goodTwoClassKeys_iff, mem_projClass_iff]
  exact ⟨fun ⟨_, ⟨_, hc, _, hnot⟩, hv, h⟩ ↦ ⟨hv, h ▸ hc, h ▸ hnot⟩,
    fun ⟨hv, hc, hnot⟩ ↦ ⟨xNbr G X v, ⟨xNbr_subset G X v, hc,
      ⟨v, mem_projClass_iff.mpr ⟨hv, rfl⟩⟩, hnot⟩, hv, rfl⟩⟩

/-- The union of all $2$-classes that are bad for `I_s`. -/
def badClassC2 (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) : Finset V :=
  (badTwoClassKeys G X I_s).biUnion (projClass G X)

/-- Explicit unfolding of `badClassC2`. -/
theorem badClassC2_def (G : SimpleGraph V) [DecidableRel G.Adj] (X I_s : Finset V) :
    badClassC2 G X I_s = (badTwoClassKeys G X I_s).biUnion (projClass G X) := by rfl

/-- Membership characterization of `badClassC2`. -/
@[simp, grind =]
theorem mem_badClassC2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X I_s : Finset V} {v : V} :
    v ∈ badClassC2 G X I_s ↔ v ∉ X ∧ (xNbr G X v).card = 2 ∧ xNbr G X v ⊆ I_s := by
  simp only [badClassC2, Finset.mem_biUnion, mem_badTwoClassKeys_iff, mem_projClass_iff]
  exact ⟨fun ⟨_, ⟨_, hc, _, hsub⟩, hv, h⟩ ↦ ⟨hv, h ▸ hc, h ▸ hsub⟩,
    fun ⟨hv, hc, hsub⟩ ↦ ⟨xNbr G X v, ⟨xNbr_subset G X v, hc,
      ⟨v, mem_projClass_iff.mpr ⟨hv, rfl⟩⟩, hsub⟩, hv, rfl⟩⟩

/-- `goodClassC2 G X I_s` and `badClassC2 G X I_s` are disjoint. -/
theorem disjoint_goodClassC2_badClassC2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) : Disjoint (goodClassC2 G X I_s) (badClassC2 G X I_s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_goodClassC2_iff.mp h1).2.2 (mem_badClassC2_iff.mp h2).2.2

/-- `goodClassC2 G X I_s` and `badClassC2 G X I_s` partition `classC2 G X`. -/
theorem goodClassC2_union_badClassC2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) : goodClassC2 G X I_s ∪ badClassC2 G X I_s = classC2 G X := by
  ext v
  simp only [Finset.mem_union, mem_goodClassC2_iff, mem_badClassC2_iff, mem_classC2_iff]
  by_cases hsub : xNbr G X v ⊆ I_s <;> simp [hsub]

/-- Partition cardinality identity for an independent set inside `classC2 G X`. -/
theorem card_inter_good_add_bad {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I_0 : Finset V} (hI0C2 : I_0 ⊆ classC2 G X) :
    (I_0 ∩ goodClassC2 G X I_s).card + (I_0 ∩ badClassC2 G X I_s).card = I_0.card := by
  rw [← Finset.card_union_of_disjoint ((disjoint_goodClassC2_badClassC2 G X I_s).mono
    Finset.inter_subset_right Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
    goodClassC2_union_badClassC2, Finset.inter_eq_left.mpr hI0C2]

end GoodBadClasses

section GreedyFromGood

variable {V : Type*}

/-- Every independent set `I` of size at least `|I_s|` in which every vertex has at most one
neighbor in `I_s` is `I_s`-greedy. -/
theorem isGreedy_of_card_nbrs_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {I_s I : Finset V} (hIs : G.IsIndepSet (I_s : Set V)) (hI : G.IsIndepSet (I : Set V))
    (hcard : I_s.card ≤ I.card) (hdeg : ∀ w ∈ I, (I_s.filter (G.Adj w)).card ≤ 1) :
    IsGreedy G I_s I := by
  classical
  suffices h : ∀ n : ℕ, ∀ A : Finset V,
      G.IsIndepSet (A : Set V) → A.card ≤ I.card → (A \ I).card = n →
      (∀ w ∈ I, (A.filter (G.Adj w)).card ≤ 1) → IsGreedy G A I from
    h (I_s \ I).card I_s hIs hcard rfl hdeg
  intro n
  induction n with
  | zero =>
    intro A _ _ hsdiff _
    exact IsGreedy.of_subset
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)) hI
  | succ m ih =>
    intro A hA hAcard hsdiff hAdeg
    have hcardA := Finset.card_sdiff_add_card_inter A I
    have hcardI := Finset.card_sdiff_add_card_inter I A
    rw [Finset.inter_comm] at hcardI
    have hstep : ∃ v ∈ A \ I, ∃ w ∈ I \ A, ∀ u ∈ A.erase v, ¬ G.Adj u w := by
      by_cases hedge : ∃ v ∈ A \ I, ∃ w ∈ I \ A, G.Adj v w
      · obtain ⟨v, hv, w, hw, hvw⟩ := hedge
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        obtain ⟨huv, huA⟩ := Finset.mem_erase.mp hu
        have hpair : ({u, v} : Finset V) ⊆ A.filter (G.Adj w) := fun z hz ↦
          Finset.mem_filter.mpr ((Finset.mem_insert.mp hz).elim
            (fun e ↦ ⟨e ▸ huA, e ▸ hadj.symm⟩)
            (fun hz' ↦ ⟨Finset.mem_singleton.mp hz' ▸ (Finset.mem_sdiff.mp hv).1,
              Finset.mem_singleton.mp hz' ▸ hvw.symm⟩))
        have h2 : 2 ≤ (A.filter (G.Adj w)).card := by
          simpa [Finset.card_pair huv] using Finset.card_le_card hpair
        have h1 := hAdeg w (Finset.mem_sdiff.mp hw).1; omega
      · push Not at hedge
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (A \ I).card by omega)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (I \ A).card by omega)
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        by_cases huI : u ∈ I
        · exact hI huI (Finset.mem_sdiff.mp hw).1 hadj.ne hadj
        · exact hedge u (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu).2, huI⟩) w hw hadj
    obtain ⟨v, hv, w, hw, hno⟩ := hstep
    obtain ⟨hvA, hvI⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hwI, hwA⟩ := Finset.mem_sdiff.mp hw
    let A' : Finset V := insert w (A.erase v)
    have hA'ind : G.IsIndepSet (A' : Set V) := fun x hx y hy hxy hadj ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hxy rfl
      · exact hno y hy' hadj.symm
      · exact hno x hx' hadj
      · exact hA (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy hadj
    have hA'card : A'.card = A.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hwA (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hvA]
    have hsdiff_eq : A' \ I = (A \ I).erase v := by
      ext z; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hzw : z = w
      · subst hzw; simp [hwI]
      · simp [hzw, and_assoc]
    have hA'deg : ∀ z ∈ I, (A'.filter (G.Adj z)).card ≤ 1 := fun z hz ↦
      (Finset.card_le_card (t := A.filter (G.Adj z)) fun u hu ↦ by
        obtain ⟨huA', hzu⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_insert.mp huA' with rfl | hu'
        · exact (hI hz hwI hzu.ne hzu).elim
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu', hzu⟩).trans (hAdeg z hz)
    exact IsGreedy.of_replace hA hvA hvI hwI hwA
      (ih A' hA'ind (hA'card.le.trans hAcard)
        (by rw [hsdiff_eq, Finset.card_erase_of_mem hv, hsdiff, Nat.add_sub_cancel]) hA'deg)

end GreedyFromGood

section CorCondition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any independent subset `I ⊆ goodClassC2 G X I_s` of size at least `|I_s|` is `I_s`-greedy. -/
theorem isGreedy_of_subset_goodClassC2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} (hIsX : I_s ⊆ X)
    (hIs : G.IsIndepSet (I_s : Set V)) (hI : G.IsIndepSet (I : Set V))
    (hsub : I ⊆ goodClassC2 G X I_s) (hcard : I_s.card ≤ I.card) : IsGreedy G I_s I := by
  refine isGreedy_of_card_nbrs_le_one hIs hI hcard fun w hw ↦ ?_
  obtain ⟨_, hcard2, hnot⟩ := mem_goodClassC2_iff.mp (hsub hw)
  have hfilt : I_s.filter (G.Adj w) = I_s ∩ xNbr G X w := by
    ext u; simp only [Finset.mem_filter, Finset.mem_inter, mem_xNbr_iff]
    exact ⟨fun ⟨hu, hadj⟩ ↦ ⟨hu, hIsX hu, hadj⟩, fun ⟨hu, _, hadj⟩ ↦ ⟨hu, hadj⟩⟩
  rw [hfilt]
  exact isUnlocked_iff.mp ((isUnlocked_iff_not_isLocked hcard2).mpr (by rwa [isLocked_iff]))

/-- Planar independent-set extraction across a family `Qs` of $2$-classes: deleting at most `2`
boundary vertices per class via `lem_deletion2perclass_all` and taking a maximum independent set
in each remaining forest/cycle gives an independent set `I_0` capturing at least `(|C_Y| - 2) / 2`
vertices from every class `Y ∈ Qs`. -/
theorem exists_indep_of_twoClassKeys_family {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X : Finset V} {Qs : Finset (Finset V)}
    (hQs : Qs ⊆ twoClassKeys G X) :
    ∃ I_0 ⊆ Qs.biUnion (projClass G X), G.IsIndepSet (I_0 : Set V) ∧
      ∀ Y ∈ Qs, (projClass G X Y).card ≤ 2 * (I_0 ∩ projClass G X Y).card + 2 := by
  classical
  obtain ⟨f, hf_prop, hf_anti⟩ := lem_deletion2perclass_all hG (fun Y hY ↦ hQs hY)
  have hpick : ∀ Y ∈ Qs, ∃ S ⊆ f Y, G.IsIndepSet (S : Set V) ∧
      (projClass G X Y).card ≤ 2 * S.card + 2 := fun Y hY ↦ by
    obtain ⟨hf_sub, hf_card⟩ := hf_prop Y hY
    have hYcard : Y.card = 2 := (mem_twoClassKeys_iff.mp (hQs hY)).2.1
    by_cases heq : f Y = projClass G X Y
    · obtain ⟨S, hSsub, hSind, hScard⟩ :=
        exists_isIndepSet_twoClass_two_mul_card_add_one_ge hG (X := X) hYcard
      exact ⟨S, heq ▸ hSsub, hSind, by omega⟩
    · obtain ⟨S, hSsub, hSind, hScard⟩ := exists_isIndepSet_ssubset_twoClass_two_mul_card_ge
        hG hYcard (Finset.ssubset_iff_subset_ne.mpr ⟨hf_sub, heq⟩)
      exact ⟨S, hSsub, hSind, by omega⟩
  choose g hg using hpick
  let I_0 : Finset V := Qs.biUnion (fun Y ↦ if hY : Y ∈ Qs then g Y hY else ∅)
  have hI0_sub : I_0 ⊆ Qs.biUnion (projClass G X) := fun v hv ↦ by
    obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.mp hv; simp only [hY, ↓reduceDIte] at hvY
    exact Finset.mem_biUnion.mpr ⟨Y, hY, (hf_prop Y hY).1 ((hg Y hY).1 hvY)⟩
  have hI0_ind : G.IsIndepSet (I_0 : Set V) := fun u hu v hv hne hadj ↦ by
    obtain ⟨Y₁, hY₁, hu₁⟩ := Finset.mem_biUnion.mp hu; simp only [hY₁, ↓reduceDIte] at hu₁
    obtain ⟨Y₂, hY₂, hv₂⟩ := Finset.mem_biUnion.mp hv; simp only [hY₂, ↓reduceDIte] at hv₂
    by_cases hYeq : Y₁ = Y₂
    · subst hYeq; exact (hg Y₁ hY₁).2.1 hu₁ hv₂ hne hadj
    · exact (isAnticomplete_iff.mp (hf_anti Y₁ hY₁ Y₂ hY₂ hYeq)).2 u ((hg Y₁ hY₁).1 hu₁)
        v ((hg Y₂ hY₂).1 hv₂) hadj
  refine ⟨I_0, hI0_sub, hI0_ind, fun Y hY ↦ ?_⟩
  have hle : (g Y hY).card ≤ (I_0 ∩ projClass G X Y).card := Finset.card_le_card fun v hv ↦
    Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨Y, hY, by simp [hY, hv]⟩,
      (hf_prop Y hY).1 ((hg Y hY).1 hv)⟩
  have hcard := (hg Y hY).2.2; omega

/-- Union size bound across a family `Rs` of $2$-classes from per-class independent-set bounds. -/
theorem card_biUnion_projClass_le_of_per_class {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_0 : Finset V} {Rs : Finset (Finset V)}
    (hper : ∀ Y ∈ Rs, (projClass G X Y).card ≤ 2 * (I_0 ∩ projClass G X Y).card + 2) :
    (Rs.biUnion (projClass G X)).card ≤
      2 * (I_0 ∩ Rs.biUnion (projClass G X)).card + 2 * Rs.card := by
  have hinter : I_0 ∩ Rs.biUnion (projClass G X) = Rs.biUnion (fun Y ↦ I_0 ∩ projClass G X Y) := by
    ext v; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
  rw [Finset.card_biUnion (fun _ _ _ _ h ↦ disjoint_projClass h), hinter,
    Finset.card_biUnion (fun _ _ _ _ h ↦ (disjoint_projClass h).mono
      Finset.inter_subset_right Finset.inter_subset_right)]
  calc ∑ Y ∈ Rs, (projClass G X Y).card
      ≤ ∑ Y ∈ Rs, (2 * (I_0 ∩ projClass G X Y).card + 2) := Finset.sum_le_sum hper
    _ = 2 * ∑ Y ∈ Rs, (I_0 ∩ projClass G X Y).card + 2 * Rs.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
          mul_comm Rs.card 2]

/-- **Corollary `\label{cor:condition}`**: in a planar graph `G`, if a family `Qs` of good
$2$-classes for `I_s ⊆ X` (with `I_s` independent of size `k`) has total union size at least
`2 * Qs.card + 2 * k`, then there exists a `k`-element independent set `I` inside their union that
is `I_s`-greedy. -/
theorem cor_condition {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s : Finset V} {Qs : Finset (Finset V)} {k : ℕ}
    (hQs : Qs ⊆ goodTwoClassKeys G X I_s) (hIsX : I_s ⊆ X)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIscard : I_s.card = k)
    (hsize : 2 * Qs.card + 2 * k ≤ (Qs.biUnion (projClass G X)).card) :
    ∃ I ⊆ Qs.biUnion (projClass G X), I.card = k ∧ G.IsIndepSet (I : Set V) ∧ IsGreedy G I_s I := by
  have hQs2 : Qs ⊆ twoClassKeys G X := fun Y hY ↦ by
    obtain ⟨h1, h2, h3, _⟩ := mem_goodTwoClassKeys_iff.mp (hQs hY)
    exact mem_twoClassKeys_iff.mpr ⟨h1, h2, h3⟩
  obtain ⟨I_0, hI0sub, hI0ind, hper⟩ := exists_indep_of_twoClassKeys_family hG hQs2
  have hbound := card_biUnion_projClass_le_of_per_class hper
  rw [Finset.inter_eq_left.mpr hI0sub] at hbound
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (show k ≤ I_0.card by omega)
  have hI_U : I ⊆ Qs.biUnion (projClass G X) := hIsub.trans hI0sub
  have hIind : G.IsIndepSet (I : Set V) := hI0ind.mono (Finset.coe_subset.mpr hIsub)
  exact ⟨I, hI_U, hIcard, hIind, isGreedy_of_subset_goodClassC2 hIsX hIs hIind
    (hI_U.trans (Finset.biUnion_subset_biUnion_of_subset_left (projClass G X) hQs)) (by omega)⟩

end CorCondition


end Papers.arxiv_2506_03319
