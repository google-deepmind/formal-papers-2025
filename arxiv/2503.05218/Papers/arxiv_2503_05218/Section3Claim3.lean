module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_05218.Defs
public import Papers.arxiv_2503_05218.Preliminaries
public import Papers.arxiv_2503_05218.Section3Claims12

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Edge Cover for `S₃` Triangles (`Claim 2`)

This module formalizes `Claim 2` (`arxiv.tex:532-566`) of Mingyang Guo and Klas Markström,
*Density conditions for $k$ vertex-disjoint triangles in tripartite graphs* (`arXiv:2503.05218v1`,
DOI `10.1002/jgt.70079`), strictly under standard Lean axioms.

## Main declarations

- `IsS3Triangle`, `isS3Triangle_iff`: triangles meeting `V(𝓣₁) \ V₁` and one triangle in `𝓣₂`.
- `claim_s3_cover`: `Claim 2` (`arxiv.tex:532-566`).
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section ClaimS3

private noncomputable def R_edge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C Tᵢ Tⱼ : Finset V) (vⱼ : V) : Finset (Sym2 V) :=
  ((Tⱼ.erase vⱼ).image (fun x ↦ s(matchPartVtx A B C Tᵢ vⱼ, x))).filter (· ∈ G.edgeFinset)

private lemma R_edge_subset {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C Tᵢ Tⱼ : Finset V) (vⱼ : V) :
    R_edge G A B C Tᵢ Tⱼ vⱼ ⊆ G.edgeFinset := fun _ he ↦
  (Finset.mem_filter.mp he).2

private lemma card_R_edge_inter_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {Tᵢ Tⱼ : Finset V} (hTᵢ : G.IsNClique 3 Tᵢ) (hTⱼ : G.IsNClique 3 Tⱼ) (vⱼ : V)
    {X Y : Finset V} (hXY : Disjoint X Y)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) :
    ((R_edge G A B C Tᵢ Tⱼ vⱼ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1 ∧
      ((∀ x ∈ X, ¬ SamePart A B C x vⱼ) → (∀ y ∈ Y, ¬ SamePart A B C y vⱼ) →
        ((R_edge G A B C Tᵢ Tⱼ vⱼ).filter
          (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card = 0) := by
  classical
  let u₁ := matchPartVtx A B C Tᵢ vⱼ
  have hu₁_sp := (matchPartVtx_spec hG hTᵢ vⱼ).2
  have hle_part : ∀ Z : Finset V, (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) → (Tⱼ ∩ Z).card ≤ 1 :=
    fun Z hZ ↦ Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact hZ a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
        (hTⱼ.1 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hne)
  have hempty_of : u₁ ∉ X → u₁ ∉ Y →
      ((R_edge G A B C Tᵢ Tⱼ vⱼ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card = 0 :=
    fun hx hy ↦ Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 with
        ⟨w, _, rfl⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, v, hv, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hu1, _⟩ | ⟨hv1, _⟩
      · rw [← hu1] at hu; exact hx hu
      · rw [← hv1] at hv; exact hy hv
  refine ⟨?_, fun hXnp hYnp ↦ hempty_of (fun hx ↦ hXnp u₁ hx hu₁_sp)
    (fun hy ↦ hYnp u₁ hy hu₁_sp)⟩
  by_cases huX : u₁ ∈ X
  · have hsub : (R_edge G A B C Tᵢ Tⱼ vⱼ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ⊆
        (Tⱼ ∩ Y).image (fun w ↦ s(u₁, w)) := fun e he ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 with
        ⟨w, hw, rfl⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨u, _, v, hv, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw).2, hv⟩)
      · exact False.elim (Finset.disjoint_left.mp hXY huX hv)
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hle_part Y hYind)
  · by_cases huY : u₁ ∈ Y
    · have hsub : (R_edge G A B C Tᵢ Tⱼ vⱼ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ⊆
          (Tⱼ ∩ X).image (fun w ↦ s(u₁, w)) := fun e he ↦ by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1 with
          ⟨w, hw, rfl⟩
        rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, v, _, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact False.elim (Finset.disjoint_left.mp hXY hu huY)
        · exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw).2, hu⟩)
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hle_part X hXind)
    · exact (hempty_of huX huY).le.trans (Nat.zero_le 1)

private lemma triple_is3Clique_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (h : G.IsNClique 3 {a, b, c}) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := h.card_eq
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have : ({a, a, c} : Finset V).card ≤ 2 := by
      simpa only [Finset.insert_idem] using Finset.card_le_two
    omega
  · rintro rfl
    have hset : ({a, b, a} : Finset V) = {a, b} := by ext; simp; tauto
    have : ({a, b, a} : Finset V).card ≤ 2 := hset ▸ Finset.card_le_two
    omega
  · rintro rfl
    have hset : ({a, b, b} : Finset V) = {a, b} := by ext; simp
    have : ({a, b, b} : Finset V).card ≤ 2 := hset ▸ Finset.card_le_two
    omega

private lemma samePart_eq_of_not_samePart {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {x y z w : V} (hxy : ¬ SamePart A B C x y) (hxz : ¬ SamePart A B C x z)
    (hyz : ¬ SamePart A B C y z) (hwy : ¬ SamePart A B C w y) (hwz : ¬ SamePart A B C w z) :
    SamePart A B C w x := by
  rcases hG.mem_parts x with hx | hx | hx <;> rcases hG.mem_parts y with hy | hy | hy <;>
    rcases hG.mem_parts z with hz | hz | hz <;> rcases hG.mem_parts w with hw | hw | hw <;>
    simp_all [samePart_iff]

private lemma claim_s3_case2_impossible {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} (h𝓣₁ : 𝓣₁ ⊆ 𝓣) (h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁)
    {vGood : Finset V → V}
    (hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G (𝓣.biUnion id) (vGood T))
    {Tᵢ Tⱼ : Finset V} (hTᵢ : Tᵢ ∈ 𝓣₂) (hTⱼ : Tⱼ ∈ 𝓣₁)
    {x₂ x₃ u₂ u₃ v₁ w₁ : V} (hx₂ : x₂ ∈ Tⱼ.erase (vGood Tⱼ)) (hx₃ : x₃ ∈ Tⱼ.erase (vGood Tⱼ))
    (hx₂₃ : x₂ ≠ x₃) (hu₂ : u₂ = matchPartVtx A B C Tᵢ x₂) (hu₃ : u₃ = matchPartVtx A B C Tᵢ x₃)
    (hvw : v₁ ≠ w₁)
    (hT₁' : G.IsNClique 3 {v₁, x₂, u₃}) (hT₂' : G.IsNClique 3 {w₁, x₃, u₂})
    (hT₁'disj : Disjoint ({v₁, x₂, u₃} : Finset V) (𝓣₁.image vGood))
    (hT₂'disj : Disjoint ({w₁, x₃, u₂} : Finset V) (𝓣₁.image vGood))
    (hT₁'card : ({v₁, x₂, u₃} ∩ 𝓣₂.biUnion id).card = 1)
    (hT₂'card : ({w₁, x₃, u₂} ∩ 𝓣₂.biUnion id).card = 1) : False := by
  classical
  let V𝓣 := 𝓣.biUnion id
  let vⱼ := vGood Tⱼ
  have hTᵢs := Finset.mem_sdiff.mp (h𝓣₂ ▸ hTᵢ)
  have hTᵢ𝓣 : Tᵢ ∈ 𝓣 := hTᵢs.1
  have hTⱼ𝓣 : Tⱼ ∈ 𝓣 := h𝓣₁ hTⱼ
  have hTᵢⱼ : Tᵢ ≠ Tⱼ := fun heq ↦ hTᵢs.2 (heq ▸ hTⱼ)
  have hTᵢcl := h𝓣cl Tᵢ hTᵢ𝓣
  have hTⱼcl := h𝓣cl Tⱼ hTⱼ𝓣
  have hu₂_spec := hu₂ ▸ matchPartVtx_spec hG hTᵢcl x₂
  have hu₃_spec := hu₃ ▸ matchPartVtx_spec hG hTᵢcl x₃
  have hvⱼT : vⱼ ∈ Tⱼ := (hvGood Tⱼ hTⱼ).1
  have hx₂T : x₂ ∈ Tⱼ := Finset.mem_of_mem_erase hx₂
  have hx₃T : x₃ ∈ Tⱼ := Finset.mem_of_mem_erase hx₃
  have hvⱼx₂_np := not_samePart_of_adj hG (hTⱼcl.1 hvⱼT hx₂T (Finset.mem_erase.mp hx₂).1.symm)
  have hvⱼx₃_np := not_samePart_of_adj hG (hTⱼcl.1 hvⱼT hx₃T (Finset.mem_erase.mp hx₃).1.symm)
  have hx₂₃_np := not_samePart_of_adj hG (hTⱼcl.1 hx₂T hx₃T hx₂₃)
  have hne1 := triple_is3Clique_ne hT₁'
  have hne2 := triple_is3Clique_ne hT₂'
  have hv₁x₂_np := not_samePart_of_adj hG (hT₁'.1 (by simp) (by simp) hne1.1)
  have hv₁u₃_np := not_samePart_of_adj hG (hT₁'.1 (by simp) (by simp) hne1.2.1)
  have hv₁x₃_np : ¬ SamePart A B C v₁ x₃ := fun h ↦ hv₁u₃_np
    (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ h (samePart_symm hu₃_spec.2))
  have hv₁_sp := samePart_eq_of_not_samePart hG hvⱼx₂_np hvⱼx₃_np hx₂₃_np hv₁x₂_np hv₁x₃_np
  have hw₁x₃_np := not_samePart_of_adj hG (hT₂'.1 (by simp) (by simp) hne2.1)
  have hw₁u₂_np := not_samePart_of_adj hG (hT₂'.1 (by simp) (by simp) hne2.2.1)
  have hw₁x₂_np : ¬ SamePart A B C w₁ x₂ := fun h ↦ hw₁u₂_np
    (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ h (samePart_symm hu₂_spec.2))
  have hw₁_sp := samePart_eq_of_not_samePart hG hvⱼx₂_np hvⱼx₃_np hx₂₃_np hw₁x₂_np hw₁x₃_np
  have hu₂₃_ne : u₂ ≠ u₃ := fun heq ↦ hx₂₃_np (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩
    (samePart_symm hu₂_spec.2) (heq ▸ hu₃_spec.2))
  have hv₁_not_T₂ : v₁ ∉ 𝓣₂.biUnion id := fun h ↦ hne1.2.1 (Finset.card_le_one.mp hT₁'card.le
    v₁ (Finset.mem_inter.mpr ⟨by simp, h⟩)
    u₃ (Finset.mem_inter.mpr ⟨by simp, Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ, hu₃_spec.1⟩⟩))
  have hw₁_not_T₂ : w₁ ∉ 𝓣₂.biUnion id := fun h ↦ hne2.2.1 (Finset.card_le_one.mp hT₂'card.le
    w₁ (Finset.mem_inter.mpr ⟨by simp, h⟩)
    u₂ (Finset.mem_inter.mpr ⟨by simp, Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ, hu₂_spec.1⟩⟩))
  have hv₁_not_V₁ : v₁ ∉ 𝓣₁.image vGood := Finset.disjoint_left.mp hT₁'disj (by simp)
  have hw₁_not_V₁ : w₁ ∉ 𝓣₁.image vGood := Finset.disjoint_left.mp hT₂'disj (by simp)
  have hT₁₂_disj : Disjoint ({v₁, x₂, u₃} : Finset V) {w₁, x₃, u₂} := Finset.disjoint_left.mpr
    fun z hz1 hz2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact hvw h
      · exact hv₁x₃_np (h ▸ samePart_refl hG _)
      · exact hv₁x₂_np (h ▸ hu₂_spec.2)
      · exact hw₁x₂_np (h.symm ▸ samePart_refl hG _)
      · exact hx₂₃ h
      · exact Finset.disjoint_left.mp (h𝓣disj hTⱼ𝓣 hTᵢ𝓣 hTᵢⱼ.symm) hx₂T (h ▸ hu₂_spec.1)
      · exact hw₁x₃_np (h.symm ▸ hu₃_spec.2)
      · exact Finset.disjoint_left.mp (h𝓣disj hTᵢ𝓣 hTⱼ𝓣 hTᵢⱼ) hu₃_spec.1 (h ▸ hx₃T)
      · exact hu₂₃_ne h.symm
  let 𝓕 := 𝓣₁.filter (fun T ↦ ¬ Disjoint T {v₁, w₁, vⱼ})
  have h𝓕sub : 𝓕 ⊆ 𝓣₁ := Finset.filter_subset _ _
  have h𝓕sub𝓣 : 𝓕 ⊆ 𝓣 := h𝓕sub.trans h𝓣₁
  have hTⱼ𝓕 : Tⱼ ∈ 𝓕 := Finset.mem_filter.mpr ⟨hTⱼ, Finset.not_disjoint_iff.mpr ⟨vⱼ, hvⱼT, by simp⟩⟩
  have hvGood_inj : Set.InjOn vGood (𝓕 : Set (Finset V)) := fun T₁ h₁ T₂ h₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (h𝓣disj (h𝓕sub𝓣 h₁) (h𝓕sub𝓣 h₂) hne)
      (hvGood T₁ (h𝓕sub h₁)).1 (heq ▸ (hvGood T₂ (h𝓕sub h₂)).1)
  let S := 𝓕.image vGood
  let F : Finset V := ({v₁, w₁} : Finset V) \ V𝓣
  have hS_card : S.card = 𝓕.card := Finset.card_image_of_injOn hvGood_inj
  have h𝓕_le := card_filter_not_disjoint_le h𝓣₁ h𝓣disj {v₁, w₁, vⱼ}
  have hF_sub : F ⊆ ({v₁, w₁, vⱼ} : Finset V) \ V𝓣 := fun z hz ↦ by
    rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
    exact Finset.mem_sdiff.mpr
      ⟨by simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢; tauto,
      hz2⟩
  have hSF_le : S.card + F.card ≤ 3 := by
    have hs := Finset.card_inter_add_card_sdiff ({v₁, w₁, vⱼ} : Finset V) V𝓣
    have hle3 : ({v₁, w₁, vⱼ} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hF_le := Finset.card_le_card hF_sub
    change 𝓕.card ≤ (({v₁, w₁, vⱼ} : Finset V) ∩ V𝓣).card at h𝓕_le
    rw [hS_card]; dsimp [F, V𝓣] at *; omega
  have hS_unique_part : ∀ u ∈ S, SamePart A B C u vⱼ → u = vⱼ := fun u hu hu_sp ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hu
    by_cases hTTⱼ : T = Tⱼ
    · rw [hTTⱼ]
    · obtain ⟨z, hzT, hz3⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hT).2
      have hzvⱼ : z ≠ vⱼ := fun heq ↦ Finset.disjoint_left.mp
        (h𝓣disj (h𝓕sub𝓣 hT) hTⱼ𝓣 hTTⱼ) hzT (heq ▸ hvⱼT)
      have hz12 : z = v₁ ∨ z = w₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3; tauto
      have hz_sp : SamePart A B C z (vGood T) := samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩
        (hz12.elim (· ▸ hv₁_sp) (· ▸ hw₁_sp)) (samePart_symm hu_sp)
      have hzeq : z = vGood T := by
        by_contra hne
        exact not_samePart_of_adj hG ((h𝓣cl T (h𝓕sub𝓣 hT)).1 hzT (hvGood T (h𝓕sub hT)).1 hne)
          hz_sp
      have hz_in_V₁ := hzeq ▸ Finset.mem_image_of_mem vGood (h𝓕sub hT)
      rcases hz12 with h1 | h2
      exacts [False.elim (hv₁_not_V₁ (h1 ▸ hz_in_V₁)), False.elim (hw₁_not_V₁ (h2 ▸ hz_in_V₁))]
  have hvⱼS : vⱼ ∈ S := Finset.mem_image_of_mem vGood hTⱼ𝓕
  have hnot3 : ¬ (S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, SamePart A B C u v) := by
    rintro ⟨hS3, hall⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvⱼS, hS3]; decide :
      0 < (S.erase vⱼ).card)
    exact (Finset.mem_erase.mp hu).1
      (hS_unique_part u (Finset.mem_of_mem_erase hu) (hall u (Finset.mem_of_mem_erase hu) vⱼ hvⱼS))
  have hnot2 : ¬ (S.card = 2 ∧ F.card = 1 ∧ ∃ u ∈ S, ∃ v ∈ S, ∃ f ∈ F,
      u ≠ v ∧ SamePart A B C u v ∧ ¬ SamePart A B C u f) := by
    rintro ⟨hS2, _, u, huS, v, hvS, _, _, huv, huv_sp, _⟩
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hvⱼS, hS2])
    have hy_mem : y ∈ S.erase vⱼ := hy_eq ▸ Finset.mem_singleton_self y
    have hynp : ¬ SamePart A B C y vⱼ := fun h ↦
      (Finset.mem_erase.mp hy_mem).1 (hS_unique_part y (Finset.mem_of_mem_erase hy_mem) h)
    have hS_pair : ∀ z ∈ S, z = vⱼ ∨ z = y := fun z hz ↦
      if hzv : z = vⱼ then Or.inl hzv
      else Or.inr (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_erase.mpr ⟨hzv, hz⟩))
    rcases hS_pair u huS with rfl | rfl <;> rcases hS_pair v hvS with rfl | rfl
    exacts [huv rfl, hynp (samePart_symm huv_sp), hynp huv_sp, huv rfl]
  have hT₁₂_ne : ({v₁, x₂, u₃} : Finset V) ≠ {w₁, x₃, u₂} := fun heq ↦
    Finset.disjoint_left.mp hT₁₂_disj
      (Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_self _ _)
  have hsub_ins : insert Tᵢ 𝓕 ⊆ 𝓣 := Finset.insert_subset_iff.mpr ⟨hTᵢ𝓣, h𝓕sub𝓣⟩
  have hTᵢ_not_𝓕 : Tᵢ ∉ 𝓕 := fun h ↦ hTᵢs.2 (h𝓕sub h)
  have hle_k : 𝓕.card + 1 ≤ k - 1 := by
    have hc := Finset.card_le_card hsub_ins
    rwa [Finset.card_insert_of_notMem hTᵢ_not_𝓕, h𝓣card] at hc
  refine contradict_via_seeing_triangles hG hno h𝓣cl h𝓣disj h𝓣₁ hvGood h𝓕sub
    (F := F) hSF_le hnot3 hnot2 (𝓣rem := 𝓣 \ insert Tᵢ 𝓕)
    (𝓣extra := { {v₁, x₂, u₃}, {w₁, x₃, u₂} }) Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun T hT1 hT2 ↦
      (Finset.mem_sdiff.mp hT1).2 (Finset.mem_insert_of_mem hT2))
    (fun P hP ↦ (Finset.mem_insert.mp hP).elim (· ▸ hT₁')
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ hT₂'))
    (fun P₁ h₁ P₂ h₂ hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      exacts [absurd rfl hne, hT₁₂_disj, hT₁₂_disj.symm, absurd rfl hne])
    (fun P hP z hzP ↦ (Finset.mem_insert.mp hP).elim
      (fun h ↦ by
        rw [h] at hzP; simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with hz | rfl | rfl
        · by_cases hv : v₁ ∈ V𝓣
          · exact Finset.mem_union_left _ (by rw [hz]; exact hv)
          · exact Finset.mem_union_right _ (by rw [hz]; exact Finset.mem_sdiff.mpr ⟨by simp, hv⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Tⱼ, hTⱼ𝓣, hx₂T⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ𝓣, hu₃_spec.1⟩))
      (fun h ↦ by
        rw [Finset.mem_singleton.mp h] at hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with hz | rfl | rfl
        · by_cases hw : w₁ ∈ V𝓣
          · exact Finset.mem_union_left _ (by rw [hz]; exact hw)
          · exact Finset.mem_union_right _ (by rw [hz]; exact Finset.mem_sdiff.mpr ⟨by simp, hw⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Tⱼ, hTⱼ𝓣, hx₃T⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ𝓣, hu₂_spec.1⟩)))
    (fun P hP ↦ (Finset.mem_insert.mp hP).elim (· ▸ hT₁'disj)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ hT₂'disj))
    (fun P hP T hT ↦ by
      rcases Finset.mem_sdiff.mp hT with ⟨hT𝓣, hTnot⟩
      have hTTᵢ : T ≠ Tᵢ := fun h ↦ hTnot (h ▸ Finset.mem_insert_self _ _)
      have hTnot𝓕 : T ∉ 𝓕 := fun h ↦ hTnot (Finset.mem_insert_of_mem h)
      have hTTⱼ : T ≠ Tⱼ := fun h ↦ hTnot𝓕 (h ▸ hTⱼ𝓕)
      refine Finset.disjoint_left.mpr fun z hzP hzT ↦ ?_
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with hz | hz | hz
        · rw [hz] at hzT
          by_cases hT₁ : T ∈ 𝓣₁
          · exact hTnot𝓕 (Finset.mem_filter.mpr ⟨hT₁,
              Finset.not_disjoint_iff.mpr ⟨v₁, hzT, by simp⟩⟩)
          · exact hv₁_not_T₂ (Finset.mem_biUnion.mpr
              ⟨T, h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT𝓣, hT₁⟩, hzT⟩)
        · exact Finset.disjoint_left.mp (h𝓣disj hT𝓣 hTⱼ𝓣 hTTⱼ) (hz ▸ hzT) hx₂T
        · exact Finset.disjoint_left.mp (h𝓣disj hT𝓣 hTᵢ𝓣 hTTᵢ) (hz ▸ hzT) hu₃_spec.1
      · rw [Finset.mem_singleton.mp hP'] at hzP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with hz | hz | hz
        · rw [hz] at hzT
          by_cases hT₁ : T ∈ 𝓣₁
          · exact hTnot𝓕 (Finset.mem_filter.mpr ⟨hT₁,
              Finset.not_disjoint_iff.mpr ⟨w₁, hzT, by simp⟩⟩)
          · exact hw₁_not_T₂ (Finset.mem_biUnion.mpr
              ⟨T, h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hT𝓣, hT₁⟩, hzT⟩)
        · exact Finset.disjoint_left.mp (h𝓣disj hT𝓣 hTⱼ𝓣 hTTⱼ) (hz ▸ hzT) hx₃T
        · exact Finset.disjoint_left.mp (h𝓣disj hT𝓣 hTᵢ𝓣 hTTᵢ) (hz ▸ hzT) hu₂_spec.1)
    (by
      rw [Finset.card_sdiff_of_subset hsub_ins, Finset.card_insert_of_notMem hTᵢ_not_𝓕, h𝓣card,
        Finset.card_pair hT₁₂_ne, hS_card]; omega)

private lemma kill_adj_case3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {Tᵢ Tⱼ : Finset V} (hTᵢ𝓣 : Tᵢ ∈ 𝓣) (hTⱼ𝓣 : Tⱼ ∈ 𝓣) (hTᵢⱼ : Tᵢ ≠ Tⱼ)
    {vⱼ x_a x_b u₁ u_a u_b v : V}
    (hvⱼT : vⱼ ∈ Tⱼ) (hxaT : x_a ∈ Tⱼ) (hxbT : x_b ∈ Tⱼ)
    (hxab : x_a ≠ x_b) (hxav : x_a ≠ vⱼ) (hxbv : x_b ≠ vⱼ)
    (hu₁T : u₁ ∈ Tᵢ) (huaT : u_a ∈ Tᵢ) (hubT : u_b ∈ Tᵢ)
    (huab : u_a ≠ u_b) (h1a : u₁ ≠ u_a) (h1b : u₁ ≠ u_b)
    (hseen : SeenByThreeDisjointEdges G (𝓣.biUnion id) vⱼ) (hv_not : v ∉ 𝓣.biUnion id)
    (hvu : G.Adj v u_a) (hxvb : G.Adj v x_b) (hxbu : G.Adj x_b u_a)
    (hxaub : G.Adj x_a u_b) (hadj1 : G.Adj u₁ x_a) : False := by
  have hTᵢcl := h𝓣cl Tᵢ hTᵢ𝓣
  have hdisjᵢⱼ : Disjoint Tᵢ Tⱼ := h𝓣disj hTᵢ𝓣 hTⱼ𝓣 hTᵢⱼ
  obtain ⟨z₂, z₃, hz₂V, hz₃V, hz₂v, hz₃v, hsee⟩ :=
    exists_edge_avoiding_of_seenByThree hG ({v} : Finset V) hseen
      (fun S' hsub _ ↦ (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; decide))
  have hsee' := (edgeSeesVertex_iff G z₂ z₃ vⱼ).mp hsee
  have hP₁ : G.IsNClique 3 {v, u_a, x_b} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hvu, hxvb, hxbu.symm⟩
  have hP₂ : G.IsNClique 3 {u₁, x_a, u_b} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj1, hTᵢcl.1 hu₁T hubT h1b, hxaub⟩
  have hP₃ : G.IsNClique 3 {vⱼ, z₂, z₃} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hsee'.2.1.symm, hsee'.2.2.symm, hsee'.1⟩
  have hv_j : vⱼ ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tⱼ, hTⱼ𝓣, hvⱼT⟩
  have hxa_j : x_a ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tⱼ, hTⱼ𝓣, hxaT⟩
  have hxb_j : x_b ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tⱼ, hTⱼ𝓣, hxbT⟩
  have hu1_i : u₁ ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ𝓣, hu₁T⟩
  have hua_i : u_a ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ𝓣, huaT⟩
  have hub_i : u_b ∈ 𝓣.biUnion id := Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ𝓣, hubT⟩
  have hP₁₂ : Disjoint ({v, u_a, x_b} : Finset V) {u₁, x_a, u_b} := Finset.disjoint_left.mpr
    fun z hz1 hz2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact hv_not (h ▸ hu1_i)
      · exact hv_not (h ▸ hxa_j)
      · exact hv_not (h ▸ hub_i)
      · exact h1a h.symm
      · exact Finset.disjoint_left.mp hdisjᵢⱼ huaT (h ▸ hxaT)
      · exact huab h
      · exact Finset.disjoint_left.mp hdisjᵢⱼ (h ▸ hu₁T) hxbT
      · exact hxab.symm h
      · exact Finset.disjoint_left.mp hdisjᵢⱼ (h ▸ hubT) hxbT
  have hP₁₃ : Disjoint ({v, u_a, x_b} : Finset V) {vⱼ, z₂, z₃} := Finset.disjoint_left.mpr
    fun z hz1 hz3 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz3
      rcases hz1 with rfl | rfl | rfl <;> rcases hz3 with h | h | h
      · exact hv_not (h ▸ hv_j)
      · exact hz₂v (h.symm ▸ Finset.mem_singleton_self _)
      · exact hz₃v (h.symm ▸ Finset.mem_singleton_self _)
      · exact Finset.disjoint_left.mp hdisjᵢⱼ huaT (h ▸ hvⱼT)
      · exact hz₂V (h ▸ hua_i)
      · exact hz₃V (h ▸ hua_i)
      · exact hxbv h
      · exact hz₂V (h ▸ hxb_j)
      · exact hz₃V (h ▸ hxb_j)
  have hP₂₃ : Disjoint ({u₁, x_a, u_b} : Finset V) {vⱼ, z₂, z₃} := Finset.disjoint_left.mpr
    fun z hz2 hz3 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 hz3
      rcases hz2 with rfl | rfl | rfl <;> rcases hz3 with h | h | h
      · exact Finset.disjoint_left.mp hdisjᵢⱼ hu₁T (h ▸ hvⱼT)
      · exact hz₂V (h ▸ hu1_i)
      · exact hz₃V (h ▸ hu1_i)
      · exact hxav h
      · exact hz₂V (h ▸ hxa_j)
      · exact hz₃V (h ▸ hxa_j)
      · exact Finset.disjoint_left.mp hdisjᵢⱼ hubT (h ▸ hvⱼT)
      · exact hz₂V (h ▸ hub_i)
      · exact hz₃V (h ▸ hub_i)
  have hP₁₂_ne : ({v, u_a, x_b} : Finset V) ≠ {u₁, x_a, u_b} := fun h ↦
    Finset.disjoint_left.mp hP₁₂ (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  have hP₁₃_ne : ({v, u_a, x_b} : Finset V) ≠ {vⱼ, z₂, z₃} := fun h ↦
    Finset.disjoint_left.mp hP₁₃ (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  have hP₂₃_ne : ({u₁, x_a, u_b} : Finset V) ≠ {vⱼ, z₂, z₃} := fun h ↦
    Finset.disjoint_left.mp hP₂₃ (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
  let 𝓣rem := (𝓣.erase Tᵢ).erase Tⱼ
  have hrem_sub : 𝓣rem ⊆ 𝓣 := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hdisj_rem_aux : ∀ {P : Finset V},
      (∀ T ∈ 𝓣rem, Disjoint Tᵢ T → Disjoint Tⱼ T → Disjoint P T) →
      ∀ T ∈ 𝓣rem, Disjoint P T := fun h T hT ↦ by
    have hTne_j : T ≠ Tⱼ := (Finset.mem_erase.mp hT).1
    have hT2 := Finset.mem_erase.mp (Finset.mem_erase.mp hT).2
    exact h T hT (h𝓣disj hTᵢ𝓣 hT2.2 hT2.1.symm) (h𝓣disj hTⱼ𝓣 hT2.2 hTne_j.symm)
  have hrem1 : ∀ T ∈ 𝓣rem, Disjoint ({v, u_a, x_b} : Finset V) T :=
    hdisj_rem_aux fun T hT hdi hdj ↦ Finset.disjoint_left.mpr fun z hzP hzT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with rfl | rfl | rfl
      exacts [hv_not (Finset.mem_biUnion.mpr ⟨T, hrem_sub hT, hzT⟩),
        Finset.disjoint_left.mp hdi huaT hzT, Finset.disjoint_left.mp hdj hxbT hzT]
  have hrem2 : ∀ T ∈ 𝓣rem, Disjoint ({u₁, x_a, u_b} : Finset V) T :=
    hdisj_rem_aux fun T hT hdi hdj ↦ Finset.disjoint_left.mpr fun z hzP hzT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with rfl | rfl | rfl
      exacts [Finset.disjoint_left.mp hdi hu₁T hzT,
        Finset.disjoint_left.mp hdj hxaT hzT, Finset.disjoint_left.mp hdi hubT hzT]
  have hrem3 : ∀ T ∈ 𝓣rem, Disjoint ({vⱼ, z₂, z₃} : Finset V) T :=
    hdisj_rem_aux fun T hT _ hdj ↦ Finset.disjoint_left.mpr fun z hzP hzT ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
      rcases hzP with rfl | rfl | rfl
      exacts [Finset.disjoint_left.mp hdj hvⱼT hzT,
        hz₂V (Finset.mem_biUnion.mpr ⟨T, hrem_sub hT, hzT⟩),
        hz₃V (Finset.mem_biUnion.mpr ⟨T, hrem_sub hT, hzT⟩)]
  have hTⱼ_er : Tⱼ ∈ 𝓣.erase Tᵢ := Finset.mem_erase.mpr ⟨hTᵢⱼ.symm, hTⱼ𝓣⟩
  have hk3 : 3 ≤ k := by
    have hp := Finset.card_pos.mpr ⟨Tⱼ, hTⱼ_er⟩
    rw [Finset.card_erase_of_mem hTᵢ𝓣, h𝓣card] at hp
    omega
  have hrem_card : 𝓣rem.card = k - 3 := by
    rw [Finset.card_erase_of_mem hTⱼ_er, Finset.card_erase_of_mem hTᵢ𝓣, h𝓣card]
    omega
  let e : Fin (k - 3) ≃ 𝓣rem := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  let Q : Fin k → Finset V := fun idx ↦
    if h0 : idx.1 = 0 then {v, u_a, x_b}
    else if h1 : idx.1 = 1 then {u₁, x_a, u_b}
    else if h2 : idx.1 = 2 then {vⱼ, z₂, z₃}
    else (e ⟨idx.1 - 3, by have := idx.isLt; omega⟩).1
  refine hno ((hasDisjointTriangles_iff_fin G k).mpr ⟨Q, fun idx ↦ ?_, fun a b hab ↦ ?_⟩)
  · dsimp only [Q]
    split_ifs
    exacts [hP₁, hP₂, hP₃, h𝓣cl _ (hrem_sub (e _).2)]
  · dsimp only [Q]
    split_ifs with ha0 ha1 ha2 hb0 hb1 hb2
    · exact False.elim (hab (Fin.ext (by omega)))
    · exact hP₁₂
    · exact hP₁₃
    · exact hrem1 _ (e _).2
    · exact hP₁₂.symm
    · exact False.elim (hab (Fin.ext (by omega)))
    · exact hP₂₃
    · exact hrem2 _ (e _).2
    · exact hP₁₃.symm
    · exact hP₂₃.symm
    · exact False.elim (hab (Fin.ext (by omega)))
    · exact hrem3 _ (e _).2
    · exact (hrem1 _ (e _).2).symm
    · exact (hrem2 _ (e _).2).symm
    · exact (hrem3 _ (e _).2).symm
    · exact h𝓣disj (hrem_sub (e _).2) (hrem_sub (e _).2) fun heq ↦ hab (Fin.ext (by
        have := congrArg Fin.val (e.injective (Subtype.ext heq))
        dsimp at this; omega))

private lemma claim_s3_case3_no_R_edge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} (h𝓣₁ : 𝓣₁ ⊆ 𝓣) (h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁)
    {vGood : Finset V → V}
    (hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G (𝓣.biUnion id) (vGood T))
    {Tᵢ Tⱼ : Finset V} (hTᵢ : Tᵢ ∈ 𝓣₂) (hTⱼ : Tⱼ ∈ 𝓣₁)
    {x₂ x₃ u₁ u₂ u₃ v : V} (hx₂ : x₂ ∈ Tⱼ.erase (vGood Tⱼ)) (hx₃ : x₃ ∈ Tⱼ.erase (vGood Tⱼ))
    (hx₂₃ : x₂ ≠ x₃) (hu₁ : u₁ = matchPartVtx A B C Tᵢ (vGood Tⱼ))
    (hu₂ : u₂ = matchPartVtx A B C Tᵢ x₂) (hu₃ : u₃ = matchPartVtx A B C Tᵢ x₃)
    (hv_not : v ∉ 𝓣.biUnion id)
    (hT₁' : G.IsNClique 3 {v, x₂, u₃}) (hT₂' : G.IsNClique 3 {v, x₃, u₂}) :
    R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ) = ∅ := by
  classical
  let vⱼ := vGood Tⱼ
  have hTᵢs := Finset.mem_sdiff.mp (h𝓣₂ ▸ hTᵢ)
  have hTᵢ𝓣 : Tᵢ ∈ 𝓣 := hTᵢs.1
  have hTⱼ𝓣 : Tⱼ ∈ 𝓣 := h𝓣₁ hTⱼ
  have hTᵢⱼ : Tᵢ ≠ Tⱼ := fun heq ↦ hTᵢs.2 (heq ▸ hTⱼ)
  have hTᵢcl := h𝓣cl Tᵢ hTᵢ𝓣
  have hTⱼcl := h𝓣cl Tⱼ hTⱼ𝓣
  have hu₁_spec := hu₁ ▸ matchPartVtx_spec hG hTᵢcl vⱼ
  have hu₂_spec := hu₂ ▸ matchPartVtx_spec hG hTᵢcl x₂
  have hu₃_spec := hu₃ ▸ matchPartVtx_spec hG hTᵢcl x₃
  have hvⱼT : vⱼ ∈ Tⱼ := (hvGood Tⱼ hTⱼ).1
  have hx₂T : x₂ ∈ Tⱼ := Finset.mem_of_mem_erase hx₂
  have hx₃T : x₃ ∈ Tⱼ := Finset.mem_of_mem_erase hx₃
  have hx₂vⱼ_ne : x₂ ≠ vⱼ := (Finset.mem_erase.mp hx₂).1
  have hx₃vⱼ_ne : x₃ ≠ vⱼ := (Finset.mem_erase.mp hx₃).1
  have h_ne_sp : ∀ {a b : V}, a ∈ Tⱼ → b ∈ Tⱼ → a ≠ b →
      SamePart A B C (matchPartVtx A B C Tᵢ a) a →
      SamePart A B C (matchPartVtx A B C Tᵢ b) b →
      matchPartVtx A B C Tᵢ a ≠ matchPartVtx A B C Tᵢ b := fun haT hbT hab ha_sp hb_sp heq ↦
    not_samePart_of_adj hG (hTⱼcl.1 haT hbT hab)
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm ha_sp) (heq ▸ hb_sp))
  have h12_ne : u₁ ≠ u₂ := hu₁ ▸ hu₂ ▸ h_ne_sp hvⱼT hx₂T hx₂vⱼ_ne.symm
    (matchPartVtx_spec hG hTᵢcl vⱼ).2 (matchPartVtx_spec hG hTᵢcl x₂).2
  have h13_ne : u₁ ≠ u₃ := hu₁ ▸ hu₃ ▸ h_ne_sp hvⱼT hx₃T hx₃vⱼ_ne.symm
    (matchPartVtx_spec hG hTᵢcl vⱼ).2 (matchPartVtx_spec hG hTᵢcl x₃).2
  have h23_ne : u₂ ≠ u₃ := hu₂ ▸ hu₃ ▸ h_ne_sp hx₂T hx₃T hx₂₃
    (matchPartVtx_spec hG hTᵢcl x₂).2 (matchPartVtx_spec hG hTᵢcl x₃).2
  have hne1 := triple_is3Clique_ne hT₁'
  have hne2 := triple_is3Clique_ne hT₂'
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have heG := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).2
  rcases Finset.mem_image.mp (Finset.mem_filter.mp he).1 with ⟨x, hx, rfl⟩
  rw [← hu₁] at heG
  have hEq : ({x₂, x₃} : Finset V) = Tⱼ.erase vⱼ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx₂, Finset.singleton_subset_iff.mpr hx₃⟩)
    (by rw [Finset.card_pair hx₂₃, Finset.card_erase_of_mem hvⱼT, hTⱼcl.card_eq])
  rw [← hEq, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact kill_adj_case3 hG hno h𝓣card h𝓣cl h𝓣disj hTᵢ𝓣 hTⱼ𝓣 hTᵢⱼ hvⱼT hx₂T hx₃T
      hx₂₃ hx₂vⱼ_ne hx₃vⱼ_ne hu₁_spec.1 hu₂_spec.1 hu₃_spec.1 h23_ne h12_ne h13_ne
      (hvGood Tⱼ hTⱼ).2 hv_not (hT₂'.1 (by simp) (by simp) hne2.2.1)
      (hT₂'.1 (by simp) (by simp) hne2.1) (hT₂'.1 (by simp) (by simp) hne2.2.2)
      (hT₁'.1 (by simp) (by simp) hne1.2.2) heG
  · exact kill_adj_case3 hG hno h𝓣card h𝓣cl h𝓣disj hTᵢ𝓣 hTⱼ𝓣 hTᵢⱼ hvⱼT hx₃T hx₂T
      hx₂₃.symm hx₃vⱼ_ne hx₂vⱼ_ne hu₁_spec.1 hu₃_spec.1 hu₂_spec.1 h23_ne.symm h13_ne h12_ne
      (hvGood Tⱼ hTⱼ).2 hv_not (hT₁'.1 (by simp) (by simp) hne1.2.1)
      (hT₁'.1 (by simp) (by simp) hne1.1) (hT₁'.1 (by simp) (by simp) hne1.2.2)
      (hT₂'.1 (by simp) (by simp) hne2.2.2) heG

/-- Triangle `T` belonging to class `S₃` (`arxiv.tex:502`). -/
def IsS3Triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝓣₁ 𝓣₂ : Finset (Finset V)) (vGood : Finset V → V) (T : Finset V) : Prop :=
  G.IsNClique 3 T ∧ Disjoint T (𝓣₁.image vGood) ∧
    (T ∩ 𝓣₂.biUnion id).card = 1 ∧ ¬ Disjoint T (𝓣₁.biUnion id \ 𝓣₁.image vGood)

/-- Unfolding lemma for `IsS3Triangle`. -/
@[simp]
lemma isS3Triangle_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (𝓣₁ 𝓣₂ : Finset (Finset V)) (vGood : Finset V → V) (T : Finset V) :
    IsS3Triangle G 𝓣₁ 𝓣₂ vGood T ↔
      G.IsNClique 3 T ∧ Disjoint T (𝓣₁.image vGood) ∧
        (T ∩ 𝓣₂.biUnion id).card = 1 ∧
        ¬ Disjoint T (𝓣₁.biUnion id \ 𝓣₁.image vGood) := Iff.rfl

private lemma pair_R_add_le1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {Tᵢ Tⱼ : Finset V} (hTᵢ : G.IsNClique 3 Tᵢ) (hTⱼ : G.IsNClique 3 Tⱼ)
    {vⱼ a b : V} (ha : ¬ SamePart A B C a vⱼ) (hb : ¬ SamePart A B C b vⱼ)
    {X Y : Finset V} (hXY : Disjoint X Y) (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) (hXsp : ∀ u ∈ X, ∀ v ∈ X, SamePart A B C u v)
    (hYsp : ∀ u ∈ Y, ∀ v ∈ Y, SamePart A B C u v) :
    (({s(a, b)} ∪ R_edge G A B C Tᵢ Tⱼ vⱼ).filter
      (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1 := by
  classical
  have hR := card_R_edge_inter_le G hG hTᵢ hTⱼ vⱼ hXY hXind hYind
  by_cases he : ∃ u ∈ X, ∃ v ∈ Y, s(a, b) = s(u, v)
  · rcases he with ⟨u, huX, v, hvY, heq⟩
    rw [Sym2.eq_iff] at heq
    have huv : ¬ SamePart A B C u vⱼ ∧ ¬ SamePart A B C v vⱼ := by
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨ha, hb⟩, ⟨hb, ha⟩]
    have h0 := hR.2
      (fun x hx hxv ↦ huv.1 (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (hXsp u huX x hx) hxv))
      (fun y hy hyv ↦ huv.2 (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (hYsp v hvY y hy) hyv))
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    have hs1 : (({s(a, b)} : Finset (Sym2 V)).filter
        (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  · have hsub : ({s(a, b)} ∪ R_edge G A B C Tᵢ Tⱼ vⱼ).filter
        (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) ⊆
        (R_edge G A B C Tᵢ Tⱼ vⱼ).filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) := fun e hf ↦ by
      rcases Finset.mem_filter.mp hf with ⟨hu, hmem⟩
      rcases Finset.mem_union.mp hu with hs | hr
      · exact False.elim (he (by rwa [← Finset.mem_singleton.mp hs]))
      · exact Finset.mem_filter.mpr ⟨hr, hmem⟩
    exact (Finset.card_le_card hsub).trans hR.1

private lemma pair_two_le1 {V : Type*} [DecidableEq V] {A B C : Finset V}
    {a₁ a₂ b : V} (ha₁₂ : ¬ SamePart A B C a₁ a₂) {X Y : Finset V} (hXY : Disjoint X Y)
    (hXsp : ∀ u ∈ X, ∀ v ∈ X, SamePart A B C u v) (hYsp : ∀ u ∈ Y, ∀ v ∈ Y, SamePart A B C u v) :
    (({s(b, a₁), s(b, a₂)} : Finset (Sym2 V)).filter
      (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  rcases Finset.mem_filter.mp he₁ with ⟨hm₁, u₁, hu₁, v₁, hv₁, hq₁⟩
  rcases Finset.mem_filter.mp he₂ with ⟨hm₂, u₂, hu₂, v₂, hv₂, hq₂⟩
  have hdiff : ∀ {c₁ c₂ : V}, ¬ SamePart A B C c₁ c₂ →
      s(b, c₁) = s(u₁, v₁) → s(b, c₂) = s(u₂, v₂) → False := fun hc h1 h2 ↦ by
    rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩ <;> rcases h2 with ⟨hb2, hc2⟩ | ⟨hb2, hc2⟩
    · exact hc (hc1 ▸ hc2 ▸ hYsp v₁ hv₁ v₂ hv₂)
    · exact Finset.disjoint_left.mp hXY hu₁ (by rw [← hb1, hb2]; exact hv₂)
    · exact Finset.disjoint_left.mp hXY (by rw [← hb1, hb2]; exact hu₂) hv₁
    · exact hc (hc1 ▸ hc2 ▸ hXsp u₁ hu₁ u₂ hu₂)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · rfl
  · exact False.elim (hdiff ha₁₂ hq₁ hq₂)
  · exact False.elim (hdiff (fun h ↦ ha₁₂ (samePart_symm h)) hq₁ hq₂)
  · rfl

private lemma unpack_s3_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset V} (hT : G.IsNClique 3 T) {a b : V} (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) :
    ∃ v₁, T = {v₁, a, b} := by
  have hc1 : ((T.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hT.card_eq]
  obtain ⟨v₁, hv₁eq⟩ := Finset.card_eq_one.mp hc1
  have hv₁m := Finset.mem_erase.mp (hv₁eq ▸ Finset.mem_singleton_self v₁)
  have hv₁m2 := Finset.mem_erase.mp hv₁m.2
  exact ⟨v₁, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hv₁m2.2,
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩⟩)
    (by rw [Finset.card_insert_of_notMem (by simp [hv₁m2.1, hv₁m.1]),
      Finset.card_pair hab, hT.card_eq])).symm⟩

private lemma claim_s3_cover_one_side {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} {vGood : Finset V → V}
    {Tᵢ Tⱼ : Finset V} (hTᵢcl : G.IsNClique 3 Tᵢ) (hTⱼcl : G.IsNClique 3 Tⱼ)
    {x_a u_b x_b u_a : V}
    (hxa_np : ¬ SamePart A B C x_a (vGood Tⱼ)) (hub_np : ¬ SamePart A B C u_b (vGood Tⱼ))
    (hadj : G.Adj x_a u_b)
    (hRcov : ∀ {T : Finset V}, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
      ∀ x ∈ T ∩ Tⱼ.erase (vGood Tⱼ), ∀ u ∈ T ∩ Tᵢ,
      (x = x_a ∧ u = u_b) ∨ (x = x_b ∧ u = u_a) ∨
        (∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧ s(x', y') ∈ R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ)))
    (hother : ∀ {T : Finset V}, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T → x_b ∈ T → u_a ∈ T →
      ∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧
        s(x', y') ∈ 𝓣₁.biUnion (fun Tₚ ↦ R_edge G A B C Tᵢ Tₚ (vGood Tₚ))) :
    ∃ E_ij : Finset (Sym2 V), E_ij ⊆ G.edgeFinset ∧
      (∀ {X Y : Finset V}, Disjoint X Y →
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
        (∀ u ∈ X, ∀ v ∈ X, SamePart A B C u v) → (∀ u ∈ Y, ∀ v ∈ Y, SamePart A B C u v) →
        ((E_ij ∪ R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ)).filter
          (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1) ∧
      (∀ T : Finset V, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
        ∀ x ∈ T ∩ Tⱼ.erase (vGood Tⱼ), ∀ u ∈ T ∩ Tᵢ,
        ∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧
          s(x', y') ∈ E_ij ∪ R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ) ∪
            𝓣₁.biUnion (fun Tₚ ↦ R_edge G A B C Tᵢ Tₚ (vGood Tₚ))) := by
  refine ⟨{s(x_a, u_b)}, fun e he ↦ (Finset.mem_singleton.mp he) ▸
    SimpleGraph.mem_edgeFinset.mpr hadj,
    fun hXY hXind hYind hXsp hYsp ↦
      pair_R_add_le1 G hG hTᵢcl hTⱼcl hxa_np hub_np hXY hXind hYind hXsp hYsp,
    fun T hT x hx u hu ↦ ?_⟩
  rcases hRcov hT x hx u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x', hx', y', hy', hxy, hr⟩
  · exact ⟨x, (Finset.mem_inter.mp hx).1, u, (Finset.mem_inter.mp hu).1,
      (h1 ▸ h2 ▸ hadj).ne, Finset.mem_union_left _ (Finset.mem_union_left _
        (by rw [h1, h2]; exact Finset.mem_singleton_self _))⟩
  · obtain ⟨x', hx', y', hy', hxy, htp⟩ :=
      hother hT (h1 ▸ (Finset.mem_inter.mp hx).1) (h2 ▸ (Finset.mem_inter.mp hu).1)
    exact ⟨x', hx', y', hy', hxy, Finset.mem_union_right _ htp⟩
  · exact ⟨x', hx', y', hy', hxy, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩

/-- `Claim 2` (`arxiv.tex:532-566`): edge cover of `S₃` triangles. -/
lemma claim_s3_cover {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {k : ℕ} (hno : ¬ HasDisjointTriangles G k)
    {𝓣 : Finset (Finset V)} (h𝓣card : 𝓣.card = k - 1)
    (h𝓣cl : ∀ T ∈ 𝓣, G.IsNClique 3 T) (h𝓣disj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {𝓣₁ 𝓣₂ : Finset (Finset V)} (h𝓣₁ : 𝓣₁ ⊆ 𝓣) (h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁)
    {vGood : Finset V → V}
    (hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G (𝓣.biUnion id) (vGood T)) :
    ∃ Q₂ : Finset (Sym2 V), Q₂ ⊆ G.edgeFinset ∧
      (∀ T : Finset V, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ Q₂) ∧
      (Q₂.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))).card ≤ 𝓣₂.card * 𝓣₁.card ∧
      (Q₂.filter (fun e ↦ ∃ u ∈ B, ∃ v ∈ C, e = s(u, v))).card ≤ 𝓣₂.card * 𝓣₁.card ∧
      (Q₂.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ C, e = s(u, v))).card ≤ 𝓣₂.card * 𝓣₁.card := by
  classical
  have hex_ij : ∀ Tᵢ ∈ 𝓣₂, ∀ Tⱼ ∈ 𝓣₁, ∃ E_ij : Finset (Sym2 V),
      E_ij ⊆ G.edgeFinset ∧
      (∀ {X Y : Finset V}, Disjoint X Y →
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
        (∀ u ∈ X, ∀ v ∈ X, SamePart A B C u v) → (∀ u ∈ Y, ∀ v ∈ Y, SamePart A B C u v) →
        ((E_ij ∪ R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ)).filter
          (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 1) ∧
      (∀ T : Finset V, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
        ∀ x ∈ T ∩ Tⱼ.erase (vGood Tⱼ), ∀ u ∈ T ∩ Tᵢ,
        ∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧
          s(x', y') ∈ E_ij ∪ R_edge G A B C Tᵢ Tⱼ (vGood Tⱼ) ∪
            𝓣₁.biUnion (fun Tₚ ↦ R_edge G A B C Tᵢ Tₚ (vGood Tₚ))) := fun Tᵢ hTᵢ Tⱼ hTⱼ ↦ by
    let vⱼ := vGood Tⱼ
    have hvⱼT : vⱼ ∈ Tⱼ := (hvGood Tⱼ hTⱼ).1
    have hTᵢ𝓣 : Tᵢ ∈ 𝓣 := (Finset.mem_sdiff.mp (h𝓣₂ ▸ hTᵢ)).1
    have hTⱼ𝓣 : Tⱼ ∈ 𝓣 := h𝓣₁ hTⱼ
    have hTᵢcl : G.IsNClique 3 Tᵢ := h𝓣cl Tᵢ hTᵢ𝓣
    have hTⱼcl : G.IsNClique 3 Tⱼ := h𝓣cl Tⱼ hTⱼ𝓣
    obtain ⟨x₂, x₃, hx₂₃, hx_eq⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hvⱼT, hTⱼcl.card_eq])
    have hx₂ : x₂ ∈ Tⱼ.erase vⱼ := hx_eq ▸ Finset.mem_insert_self x₂ {x₃}
    have hx₃ : x₃ ∈ Tⱼ.erase vⱼ := hx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₃)
    have hx₂T : x₂ ∈ Tⱼ := Finset.mem_of_mem_erase hx₂
    have hx₃T : x₃ ∈ Tⱼ := Finset.mem_of_mem_erase hx₃
    have hx₂vⱼ : x₂ ≠ vⱼ := (Finset.mem_erase.mp hx₂).1
    have hx₃vⱼ : x₃ ≠ vⱼ := (Finset.mem_erase.mp hx₃).1
    have hvⱼx₂_np := not_samePart_of_adj hG (hTⱼcl.1 hvⱼT hx₂T hx₂vⱼ.symm)
    have hvⱼx₃_np := not_samePart_of_adj hG (hTⱼcl.1 hvⱼT hx₃T hx₃vⱼ.symm)
    have hx₂₃_np := not_samePart_of_adj hG (hTⱼcl.1 hx₂T hx₃T hx₂₃)
    let u₁ := matchPartVtx A B C Tᵢ vⱼ
    let u₂ := matchPartVtx A B C Tᵢ x₂
    let u₃ := matchPartVtx A B C Tᵢ x₃
    have hu₁ : u₁ ∈ Tᵢ ∧ SamePart A B C u₁ vⱼ := matchPartVtx_spec hG hTᵢcl vⱼ
    have hu₂ : u₂ ∈ Tᵢ ∧ SamePart A B C u₂ x₂ := matchPartVtx_spec hG hTᵢcl x₂
    have hu₃ : u₃ ∈ Tᵢ ∧ SamePart A B C u₃ x₃ := matchPartVtx_spec hG hTᵢcl x₃
    have h12 : u₁ ≠ u₂ := fun h ↦ hvⱼx₂_np
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm hu₁.2) (h ▸ hu₂.2))
    have h13 : u₁ ≠ u₃ := fun h ↦ hvⱼx₃_np
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm hu₁.2) (h ▸ hu₃.2))
    have h23 : u₂ ≠ u₃ := fun h ↦ hx₂₃_np
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm hu₂.2) (h ▸ hu₃.2))
    have hu_eq : Tᵢ = {u₁, u₂, u₃} := (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [hu₁.1, hu₂.1, hu₃.1])
      (by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23,
        hTᵢcl.card_eq])).symm
    have hu₂vⱼ_np : ¬ SamePart A B C u₂ vⱼ := fun h ↦
      hvⱼx₂_np (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm h) hu₂.2)
    have hu₃vⱼ_np : ¬ SamePart A B C u₃ vⱼ := fun h ↦
      hvⱼx₃_np (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm h) hu₃.2)
    have hx₂u₃ : x₂ ≠ u₃ := fun h ↦ hx₂₃_np
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (h ▸ hu₃.2) (samePart_refl hG _))
    have hx₃u₂ : x₃ ≠ u₂ := fun h ↦ hx₂₃_np
      (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ (samePart_symm (h ▸ hu₂.2)) (samePart_refl hG _))
    have hRcov : ∀ {T : Finset V}, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
        ∀ x ∈ T ∩ Tⱼ.erase vⱼ, ∀ u ∈ T ∩ Tᵢ,
        (x = x₂ ∧ u = u₃) ∨ (x = x₃ ∧ u = u₂) ∨
          (∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧ s(x', y') ∈ R_edge G A B C Tᵢ Tⱼ vⱼ) := by
      intro T hT x hx u hu
      have hxT := (Finset.mem_inter.mp hx).1
      have hxE := (Finset.mem_inter.mp hx).2
      have huT := (Finset.mem_inter.mp hu).1
      have huI := (Finset.mem_inter.mp hu).2
      have hxu_ne : x ≠ u := fun h ↦ Finset.disjoint_left.mp
        (h𝓣disj hTⱼ𝓣 hTᵢ𝓣 (fun heq ↦ (Finset.mem_sdiff.mp (h𝓣₂ ▸ hTᵢ)).2 (heq ▸ hTⱼ)))
        (Finset.mem_of_mem_erase hxE) (h ▸ huI)
      have hxu_np := not_samePart_of_adj hG (hT.1.1 hxT huT hxu_ne)
      rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hxE
      rw [hu_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huI
      rcases hxE with hx2 | hx3 <;> rcases huI with hu1 | hu2 | hu3
      · exact Or.inr (Or.inr ⟨u, huT, x, hxT, hxu_ne.symm, Finset.mem_filter.mpr
          ⟨hu1 ▸ Finset.mem_image_of_mem (fun z ↦ s(matchPartVtx A B C Tᵢ vⱼ, z))
            (Finset.mem_inter.mp hx).2,
           SimpleGraph.mem_edgeFinset.mpr (hT.1.1 huT hxT hxu_ne.symm)⟩⟩)
      · exact False.elim (hxu_np (hx2 ▸ hu2 ▸ samePart_symm hu₂.2))
      · exact Or.inl ⟨hx2, hu3⟩
      · exact Or.inr (Or.inr ⟨u, huT, x, hxT, hxu_ne.symm, Finset.mem_filter.mpr
          ⟨hu1 ▸ Finset.mem_image_of_mem (fun z ↦ s(matchPartVtx A B C Tᵢ vⱼ, z))
            (Finset.mem_inter.mp hx).2,
           SimpleGraph.mem_edgeFinset.mpr (hT.1.1 huT hxT hxu_ne.symm)⟩⟩)
      · exact Or.inr (Or.inl ⟨hx3, hu2⟩)
      · exact False.elim (hxu_np (hx3 ▸ hu3 ▸ samePart_symm hu₃.2))
    have hRcov' : ∀ {T : Finset V}, IsS3Triangle G 𝓣₁ 𝓣₂ vGood T →
        ∀ x ∈ T ∩ Tⱼ.erase vⱼ, ∀ u ∈ T ∩ Tᵢ,
        (x = x₃ ∧ u = u₂) ∨ (x = x₂ ∧ u = u₃) ∨
          (∃ x' ∈ T, ∃ y' ∈ T, x' ≠ y' ∧ s(x', y') ∈ R_edge G A B C Tᵢ Tⱼ vⱼ) :=
      fun hT x hx u hu ↦ by
        rcases hRcov hT x hx u hu with h1 | h2 | h3
        exacts [Or.inr (Or.inl h1), Or.inl h2, Or.inr (Or.inr h3)]
    let P₁ (T : Finset V) : Prop := IsS3Triangle G 𝓣₁ 𝓣₂ vGood T ∧ x₂ ∈ T ∧ u₃ ∈ T
    let P₂ (T : Finset V) : Prop := IsS3Triangle G 𝓣₁ 𝓣₂ vGood T ∧ x₃ ∈ T ∧ u₂ ∈ T
    by_cases hP₁ : ∃ T₁, P₁ T₁
    · by_cases hP₂ : ∃ T₂, P₂ T₂
      · obtain ⟨T₁, hT₁P⟩ := hP₁; obtain ⟨T₂, hT₂P⟩ := hP₂
        obtain ⟨v, hv_eq⟩ := unpack_s3_pair hT₁P.1.1 hx₂u₃ hT₁P.2.1 hT₁P.2.2
        obtain ⟨w₁, hw_eq⟩ := unpack_s3_pair hT₂P.1.1 hx₃u₂ hT₂P.2.1 hT₂P.2.2
        have hT₁cl : G.IsNClique 3 {v, x₂, u₃} := hv_eq ▸ hT₁P.1.1
        have hT₂cl : G.IsNClique 3 {w₁, x₃, u₂} := hw_eq ▸ hT₂P.1.1
        have hvw : v = w₁ := by
          by_contra hne
          exact claim_s3_case2_impossible hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood hTᵢ hTⱼ
            hx₂ hx₃ hx₂₃ rfl rfl hne hT₁cl hT₂cl (hv_eq ▸ hT₁P.1.2.1) (hw_eq ▸ hT₂P.1.2.1)
            (hv_eq ▸ hT₁P.1.2.2.1) (hw_eq ▸ hT₂P.1.2.2.1)
        subst hvw
        have hP₁_uniq : ∀ {T : Finset V}, P₁ T → T = {v, x₂, u₃} := fun {T} hP ↦ by
          obtain ⟨v', hv'⟩ := unpack_s3_pair hP.1.1 hx₂u₃ hP.2.1 hP.2.2
          by_cases heq : v' = v
          · exact hv'.trans (heq ▸ rfl)
          · exact False.elim (claim_s3_case2_impossible hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood
              hTᵢ hTⱼ hx₂ hx₃ hx₂₃ rfl rfl heq (hv' ▸ hP.1.1) hT₂cl
              (hv' ▸ hP.1.2.1) (hw_eq ▸ hT₂P.1.2.1) (hv' ▸ hP.1.2.2.1) (hw_eq ▸ hT₂P.1.2.2.1))
        have hP₂_uniq : ∀ {T : Finset V}, P₂ T → T = {v, x₃, u₂} := fun {T} hP ↦ by
          obtain ⟨w', hw'⟩ := unpack_s3_pair hP.1.1 hx₃u₂ hP.2.1 hP.2.2
          by_cases heq : v = w'
          · exact hw'.trans (heq ▸ rfl)
          · exact False.elim (claim_s3_case2_impossible hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood
              hTᵢ hTⱼ hx₂ hx₃ hx₂₃ rfl rfl heq hT₁cl (hw' ▸ hP.1.1)
              (hv_eq ▸ hT₁P.1.2.1) (hw' ▸ hP.1.2.1) (hv_eq ▸ hT₁P.1.2.2.1) (hw' ▸ hP.1.2.2.1))
        have hne1 := triple_is3Clique_ne hT₁cl
        have hne2 := triple_is3Clique_ne hT₂cl
        by_cases hvV : v ∈ 𝓣.biUnion id
        · have hv_not_V₁ : v ∉ 𝓣₁.image vGood :=
            Finset.disjoint_left.mp (hv_eq ▸ hT₁P.1.2.1) (Finset.mem_insert_self _ _)
          have hv_not_T₂ : v ∉ 𝓣₂.biUnion id := fun hv2 ↦ hne1.2.1 (Finset.card_le_one.mp
            (hv_eq ▸ hT₁P.1.2.2.1).le v (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv2⟩)
            u₃ (Finset.mem_inter.mpr ⟨by simp, Finset.mem_biUnion.mpr ⟨Tᵢ, hTᵢ, hu₃.1⟩⟩))
          obtain ⟨Tₚ, hTₚ, hvTₚ⟩ := Finset.mem_biUnion.mp hvV
          have hTₚ₁ : Tₚ ∈ 𝓣₁ := by
            by_contra hn
            exact hv_not_T₂ (Finset.mem_biUnion.mpr
              ⟨Tₚ, h𝓣₂ ▸ Finset.mem_sdiff.mpr ⟨hTₚ, hn⟩, hvTₚ⟩)
          have hv_ne_vp : v ≠ vGood Tₚ := fun h ↦
            hv_not_V₁ (h ▸ Finset.mem_image_of_mem vGood hTₚ₁)
          have hvpTₚ : vGood Tₚ ∈ Tₚ := (hvGood Tₚ hTₚ₁).1
          have hv_vp_np := not_samePart_of_adj hG ((h𝓣cl Tₚ hTₚ).1 hvTₚ hvpTₚ hv_ne_vp)
          have hvx₂_np := not_samePart_of_adj hG (hT₁cl.1 (by simp) (by simp) hne1.1)
          have hvu₃_np := not_samePart_of_adj hG (hT₁cl.1 (by simp) (by simp) hne1.2.1)
          have hvx₃_np : ¬ SamePart A B C v x₃ := fun h ↦ hvu₃_np
            (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ h (samePart_symm hu₃.2))
          have hv_sp_vj := samePart_eq_of_not_samePart hG hvⱼx₂_np hvⱼx₃_np hx₂₃_np hvx₂_np hvx₃_np
          have hvp_vj_np : ¬ SamePart A B C (vGood Tₚ) vⱼ := fun h ↦
            hv_vp_np (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩ hv_sp_vj (samePart_symm h))
          let w := matchPartVtx A B C Tⱼ (vGood Tₚ)
          obtain ⟨hwT, hw_sp⟩ := matchPartVtx_spec hG hTⱼcl (vGood Tₚ)
          change w ∈ Tⱼ at hwT
          change SamePart A B C w (vGood Tₚ) at hw_sp
          rw [← Finset.insert_erase hvⱼT, hx_eq] at hwT
          rcases Finset.mem_insert.mp hwT with hwvj | hw23
          · exact False.elim (hvp_vj_np (samePart_symm (hwvj ▸ hw_sp)))
          · rcases Finset.mem_insert.mp hw23 with hwx₂ | hwx₃
            · have hmp : matchPartVtx A B C Tᵢ (vGood Tₚ) = u₂ :=
                (matchPartVtx_unique hG hTᵢcl hu₂.1 (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩
                  hu₂.2 (hwx₂ ▸ hw_sp))).symm
              refine claim_s3_cover_one_side G hG hTᵢcl hTⱼcl
                (fun h ↦ hvⱼx₂_np (samePart_symm h)) hu₃vⱼ_np
                (hT₁cl.1 (by simp) (by simp) hne1.2.2) hRcov fun {T} hT hx₃m hu₂m ↦ ?_
              have hTeq := hP₂_uniq ⟨hT, hx₃m, hu₂m⟩
              exact ⟨u₂, hTeq ▸ by simp, v, hTeq ▸ by simp, hne2.2.1.symm,
                Finset.mem_biUnion.mpr ⟨Tₚ, hTₚ₁, Finset.mem_filter.mpr ⟨hmp ▸
                  Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv_ne_vp, hvTₚ⟩),
                  SimpleGraph.mem_edgeFinset.mpr (hT₂cl.1 (by simp) (by simp) hne2.2.1.symm)⟩⟩⟩
            · have hwx₃' : w = x₃ := Finset.mem_singleton.mp hwx₃
              have hmp : matchPartVtx A B C Tᵢ (vGood Tₚ) = u₃ :=
                (matchPartVtx_unique hG hTᵢcl hu₃.1 (samePart_trans ⟨hG.1, hG.2.1, hG.2.2.1⟩
                  hu₃.2 (hwx₃' ▸ hw_sp))).symm
              refine claim_s3_cover_one_side G hG hTᵢcl hTⱼcl
                (fun h ↦ hvⱼx₃_np (samePart_symm h)) hu₂vⱼ_np
                (hT₂cl.1 (by simp) (by simp) hne2.2.2) hRcov' fun {T} hT hx₂m hu₃m ↦ ?_
              have hTeq := hP₁_uniq ⟨hT, hx₂m, hu₃m⟩
              exact ⟨u₃, hTeq ▸ by simp, v, hTeq ▸ by simp, hne1.2.1.symm,
                Finset.mem_biUnion.mpr ⟨Tₚ, hTₚ₁, Finset.mem_filter.mpr ⟨hmp ▸
                  Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv_ne_vp, hvTₚ⟩),
                  SimpleGraph.mem_edgeFinset.mpr (hT₁cl.1 (by simp) (by simp) hne1.2.1.symm)⟩⟩⟩
        · have hR_empty := claim_s3_case3_no_R_edge hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood
            hTᵢ hTⱼ hx₂ hx₃ hx₂₃ rfl rfl rfl hvV hT₁cl hT₂cl
          refine ⟨{s(v, x₂), s(v, x₃)}, fun e he ↦ ?_,
            fun hXY _ _ hXsp hYsp ↦ by
              rw [hR_empty, Finset.union_empty]; exact pair_two_le1 hx₂₃_np hXY hXsp hYsp,
            fun T hT x hx u hu ↦ ?_⟩
          · rcases Finset.mem_insert.mp he with rfl | he'
            exacts [SimpleGraph.mem_edgeFinset.mpr (hT₁cl.1 (by simp) (by simp) hne1.1),
              (Finset.mem_singleton.mp he') ▸
                SimpleGraph.mem_edgeFinset.mpr (hT₂cl.1 (by simp) (by simp) hne2.1)]
          · rcases hRcov hT x hx u hu with
              ⟨hx₂eq, hu₃eq⟩ | ⟨hx₃eq, hu₂eq⟩ | ⟨x', hx', y', hy', hxy, hr⟩
            · have hTeq := hP₁_uniq ⟨hT, hx₂eq ▸ (Finset.mem_inter.mp hx).1,
                hu₃eq ▸ (Finset.mem_inter.mp hu).1⟩
              exact ⟨v, hTeq ▸ by simp, x₂, hx₂eq ▸ (Finset.mem_inter.mp hx).1, hne1.1,
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩
            · have hTeq := hP₂_uniq ⟨hT, hx₃eq ▸ (Finset.mem_inter.mp hx).1,
                hu₂eq ▸ (Finset.mem_inter.mp hu).1⟩
              exact ⟨v, hTeq ▸ by simp, x₃, hx₃eq ▸ (Finset.mem_inter.mp hx).1, hne2.1,
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
            · exact ⟨x', hx', y', hy', hxy, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
      · obtain ⟨T₁, hT₁P⟩ := hP₁
        obtain ⟨v, hv_eq⟩ := unpack_s3_pair hT₁P.1.1 hx₂u₃ hT₁P.2.1 hT₁P.2.2
        have hT₁cl : G.IsNClique 3 {v, x₂, u₃} := hv_eq ▸ hT₁P.1.1
        exact claim_s3_cover_one_side G hG hTᵢcl hTⱼcl
          (fun h ↦ hvⱼx₂_np (samePart_symm h)) hu₃vⱼ_np
          (hT₁cl.1 (by simp) (by simp) (triple_is3Clique_ne hT₁cl).2.2) hRcov
          fun {T} hT hx₃m hu₂m ↦ False.elim (hP₂ ⟨T, hT, hx₃m, hu₂m⟩)
    · by_cases hP₂ : ∃ T₂, P₂ T₂
      · obtain ⟨T₂, hT₂P⟩ := hP₂
        obtain ⟨w, hw_eq⟩ := unpack_s3_pair hT₂P.1.1 hx₃u₂ hT₂P.2.1 hT₂P.2.2
        have hT₂cl : G.IsNClique 3 {w, x₃, u₂} := hw_eq ▸ hT₂P.1.1
        exact claim_s3_cover_one_side G hG hTᵢcl hTⱼcl
          (fun h ↦ hvⱼx₃_np (samePart_symm h)) hu₂vⱼ_np
          (hT₂cl.1 (by simp) (by simp) (triple_is3Clique_ne hT₂cl).2.2) hRcov'
          fun {T} hT hx₂m hu₃m ↦ False.elim (hP₁ ⟨T, hT, hx₂m, hu₃m⟩)
      · refine ⟨∅, Finset.empty_subset _, fun hXY hXind hYind _ _ ↦ by
          rw [Finset.empty_union]
          exact (card_R_edge_inter_le G hG hTᵢcl hTⱼcl vⱼ hXY hXind hYind).1,
          fun T hT x hx u hu ↦ ?_⟩
        rcases hRcov hT x hx u hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x', hx', y', hy', hxy, hr⟩
        · exact False.elim (hP₁ ⟨T, hT, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hu).1⟩)
        · exact False.elim (hP₂ ⟨T, hT, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hu).1⟩)
        · exact ⟨x', hx', y', hy', hxy, Finset.mem_union_left _ (Finset.mem_union_right _ hr)⟩
  let E_of (Tᵢ Tⱼ : Finset V) : Finset (Sym2 V) :=
    if h : Tᵢ ∈ 𝓣₂ ∧ Tⱼ ∈ 𝓣₁ then (hex_ij Tᵢ h.1 Tⱼ h.2).choose else ∅
  let Q₂ : Finset (Sym2 V) :=
    (𝓣₂ ×ˢ 𝓣₁).biUnion (fun p ↦ E_of p.1 p.2 ∪ R_edge G A B C p.1 p.2 (vGood p.2))
  have hQ₂_pair : ∀ {X Y : Finset V}, Disjoint X Y →
      (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) → (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) →
      (∀ u ∈ X, ∀ v ∈ X, SamePart A B C u v) → (∀ u ∈ Y, ∀ v ∈ Y, SamePart A B C u v) →
      (Q₂.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card ≤ 𝓣₂.card * 𝓣₁.card := by
    intro X Y hXY hXind hYind hXsp hYsp
    rw [Finset.filter_biUnion]
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ p ∈ 𝓣₂ ×ˢ 𝓣₁, ((E_of p.1 p.2 ∪ R_edge G A B C p.1 p.2 (vGood p.2)).filter
          (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card
        ≤ ∑ _p ∈ 𝓣₂ ×ˢ 𝓣₁, 1 := Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          have hspec := (hex_ij p.1 h1 p.2 h2).choose_spec.2.1 hXY hXind hYind hXsp hYsp
          simpa only [E_of, h1, h2, and_self, dite_true] using hspec
      _ = 𝓣₂.card * 𝓣₁.card := by simp [Finset.card_product]
  have hpart_sp : ∀ Z ∈ ({A, B, C} : Finset (Finset V)), ∀ u ∈ Z, ∀ v ∈ Z, SamePart A B C u v :=
    fun Z hZ u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl <;> simp [samePart_iff, hu, hv]
  refine ⟨Q₂, fun e he ↦ ?_, fun T hT ↦ ?_,
    hQ₂_pair hG.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 (hpart_sp A (by simp)) (hpart_sp B (by simp)),
    hQ₂_pair hG.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2 (hpart_sp B (by simp)) (hpart_sp C (by simp)),
    hQ₂_pair hG.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2 (hpart_sp A (by simp)) (hpart_sp C (by simp))⟩
  · rcases Finset.mem_biUnion.mp he with ⟨⟨Tᵢ, Tⱼ⟩, hp, heu⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Finset.mem_union.mp heu with heE | heR
    · simp only [E_of, h1, h2, and_self, dite_true] at heE
      exact (hex_ij Tᵢ h1 Tⱼ h2).choose_spec.1 heE
    · exact R_edge_subset G A B C Tᵢ Tⱼ (vGood Tⱼ) heR
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hT.2.2.1]; decide : 0 < (T ∩ 𝓣₂.biUnion id).card)
    rcases Finset.mem_inter.mp hu with ⟨huT, hu2⟩
    obtain ⟨Tᵢ, hTᵢ, huTᵢ⟩ := Finset.mem_biUnion.mp hu2
    obtain ⟨x, hxT, hxV₂⟩ := Finset.not_disjoint_iff.mp hT.2.2.2
    rcases Finset.mem_sdiff.mp hxV₂ with ⟨hx1, hxV₁⟩
    obtain ⟨Tⱼ, hTⱼ, hxTⱼ⟩ := Finset.mem_biUnion.mp hx1
    have hxvⱼ : x ≠ vGood Tⱼ := fun h ↦ hxV₁ (h ▸ Finset.mem_image_of_mem vGood hTⱼ)
    have hcov := (hex_ij Tᵢ hTᵢ Tⱼ hTⱼ).choose_spec.2.2 T hT
      x (Finset.mem_inter.mpr ⟨hxT, Finset.mem_erase.mpr ⟨hxvⱼ, hxTⱼ⟩⟩)
      u (Finset.mem_inter.mpr ⟨huT, huTᵢ⟩)
    rcases hcov with ⟨x', hx', y', hy', hxy, hm⟩
    refine ⟨x', hx', y', hy', hxy, ?_⟩
    rcases Finset.mem_union.mp hm with hm1 | hmR
    · exact Finset.mem_biUnion.mpr ⟨(Tᵢ, Tⱼ), Finset.mem_product.mpr ⟨hTᵢ, hTⱼ⟩, by
        simpa only [E_of, hTᵢ, hTⱼ, and_self, dite_true] using hm1⟩
    · obtain ⟨Tₚ, hTₚ, heR⟩ := Finset.mem_biUnion.mp hmR
      exact Finset.mem_biUnion.mpr ⟨(Tᵢ, Tₚ), Finset.mem_product.mpr ⟨hTᵢ, hTₚ⟩,
        Finset.mem_union_right _ heR⟩

end ClaimS3

end Papers.arxiv_2503_05218
