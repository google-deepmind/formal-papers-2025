module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21477.OspOneTwo

/-!
# Defining Presentation of $\mathfrak{osp}(1|2)$

Formalization of the defining-relations isomorphism `ospOneTwoEquivOfRelations` and automatic
linear independence `ospOneTwo_linearIndependent_of_relations` used in Section 4.1 of Junseo Ko,
*Odd nilpotent element and $\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*,
`arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.ospOneTwoEquivOfRelations`: Lie superalgebra isomorphism
  `lieSpan K ℒ {H, E, F, e, f} ≃ₗₛ[K] ospOneTwoSubalgebra K` from linear independence and
  the 12 defining $\mathfrak{osp}(1|2)$-relations.
- `Papers.arxiv_2510_21477.ospOneTwo_linearIndependent_of_relations`: automatic linear
  independence over characteristic-zero fields when `E ≠ 0`.

## Source correspondence

- `main.tex` (Section 4.1, lines 878–885 and `\label{lem;lemma4}`).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix

private abbrev ospEndGrad (K : Type*) [CommRing K] :
    ZMod 2 → _root_.Submodule K (_root_.Module.End K (OspOneTwoVec K)) :=
  TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
    (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)

private def ospGenOsp (K : Type*) [CommRing K] :
    Fin 5 → _root_.Module.End K (OspOneTwoVec K) :=
  ![ospOneTwoH K, ospOneTwoE K, ospOneTwoF K, ospOneTwoOddE K, ospOneTwoOddF K]

private lemma ospGenOsp_zero (K : Type*) [CommRing K] : ospGenOsp K 0 = ospOneTwoH K := rfl
private lemma ospGenOsp_one (K : Type*) [CommRing K] : ospGenOsp K 1 = ospOneTwoE K := rfl
private lemma ospGenOsp_two (K : Type*) [CommRing K] : ospGenOsp K 2 = ospOneTwoF K := rfl
private lemma ospGenOsp_three (K : Type*) [CommRing K] : ospGenOsp K 3 = ospOneTwoOddE K := rfl
private lemma ospGenOsp_four (K : Type*) [CommRing K] : ospGenOsp K 4 = ospOneTwoOddF K := rfl

private def ospGenL {L : Type*} (H E F e f : L) : Fin 5 → L := ![H, E, F, e, f]

private lemma ospGenL_zero {L : Type*} (H E F e f : L) : ospGenL H E F e f 0 = H := rfl
private lemma ospGenL_one {L : Type*} (H E F e f : L) : ospGenL H E F e f 1 = E := rfl
private lemma ospGenL_two {L : Type*} (H E F e f : L) : ospGenL H E F e f 2 = F := rfl
private lemma ospGenL_three {L : Type*} (H E F e f : L) : ospGenL H E F e f 3 = e := rfl
private lemma ospGenL_four {L : Type*} (H E F e f : L) : ospGenL H E F e f 4 = f := rfl

section Lemma4Equiv

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

private lemma set_range_fin5 {α : Type*} (a b c d x : α) :
    Set.range (![a, b, c, d, x] : Fin 5 → α) = {a, b, c, d, x} := by
  ext y; constructor
  · rintro ⟨i, rfl⟩
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

private lemma ospOneTwo_lieSpan_eq_span {K L : Type*} [CommRing K] [AddCommGroup L]
    [_root_.Module K L] (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H) :
    (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule =
      _root_.Submodule.span K (Set.range (ospGenL H E F e f)) := by
  rw [ospGenL, set_range_fin5]
  refine LieSuperalgebra.lieSpan_eq_span_of_homogeneous ?_ ?_
  · rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, hH_mem⟩
    · exact ⟨0, hE_mem⟩
    · exact ⟨0, hF_mem⟩
    · exact ⟨1, he_mem⟩
    · exact ⟨1, hf_mem⟩
  · intro x hx y hy
    have hIn : ∀ z ∈ ({H, E, F, e, f} : Set L),
        z ∈ _root_.Submodule.span K {H, E, F, e, f} := fun _ hz ↦ _root_.Submodule.subset_span hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · rw [bracket_self_eq_zero_of_mem_zero ℒ hH_mem]; exact Submodule.zero_mem _
    · rw [hHE]; exact Submodule.smul_mem _ _ (hIn _ (by simp))
    · rw [hHF]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hIn _ (by simp)))
    · rw [hHe]; exact hIn _ (by simp)
    · rw [hHf]; exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [bracket_skew_of_mem_zero_left ℒ hE_mem _, hHE]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hIn _ (by simp)))
    · rw [bracket_self_eq_zero_of_mem_zero ℒ hE_mem]; exact Submodule.zero_mem _
    · rw [hEF]; exact hIn _ (by simp)
    · rw [hEe]; exact Submodule.zero_mem _
    · rw [hEf]; exact hIn _ (by simp)
    · rw [bracket_skew_of_mem_zero_left ℒ hF_mem _, hHF, neg_neg]
      exact Submodule.smul_mem _ _ (hIn _ (by simp))
    · rw [bracket_skew_of_mem_zero_left ℒ hF_mem _, hEF]
      exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [bracket_self_eq_zero_of_mem_zero ℒ hF_mem]; exact Submodule.zero_mem _
    · rw [hFe]; exact hIn _ (by simp)
    · rw [hFf]; exact Submodule.zero_mem _
    · rw [bracket_skew_of_mem_zero_right ℒ _ hH_mem, hHe]
      exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [bracket_skew_of_mem_zero_right ℒ _ hE_mem, hEe, neg_zero]; exact Submodule.zero_mem _
    · rw [bracket_skew_of_mem_zero_right ℒ _ hF_mem, hFe]
      exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [hee]; exact Submodule.smul_mem _ _ (hIn _ (by simp))
    · rw [hef]; exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [bracket_skew_of_mem_zero_right ℒ _ hH_mem, hHf, neg_neg]; exact hIn _ (by simp)
    · rw [bracket_skew_of_mem_zero_right ℒ _ hE_mem, hEf]
      exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [bracket_skew_of_mem_zero_right ℒ _ hF_mem, hFf, neg_zero]; exact Submodule.zero_mem _
    · rw [bracket_skew hf_mem he_mem, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, hef]
      exact Submodule.neg_mem _ (hIn _ (by simp))
    · rw [hff]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (hIn _ (by simp)))

private noncomputable def ospOneTwoBasisL {K L : Type*} [CommRing K] [AddCommGroup L]
    [_root_.Module K L] (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H) (hli : LinearIndependent K (ospGenL H E F e f)) :
    _root_.Module.Basis (Fin 5) K (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule :=
  let hS_eq := ospOneTwo_lieSpan_eq_span ℒ hH_mem hE_mem hF_mem he_mem hf_mem
    hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef
  (_root_.Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hS_eq.symm)

private lemma ospOneTwoBasisL_apply {K L : Type*} [CommRing K] [AddCommGroup L]
    [_root_.Module K L] (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H) (hli : LinearIndependent K (ospGenL H E F e f)) (i : Fin 5) :
    (ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem hHE hHF hEF hHe hHf hEf hEe
      hFe hFf hee hff hef hli i : L) = ospGenL H E F e f i := by
  dsimp only [ospOneTwoBasisL, _root_.Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  rw [_root_.Module.Basis.span_apply]

private noncomputable def ospOneTwoBasisOsp (K : Type*) [CommRing K] [Invertible (2 : K)] :
    _root_.Module.Basis (Fin 5) K (ospOneTwoSubalgebra K).toSubmodule :=
  let hOsp_eq : (ospOneTwoSubalgebra K).toSubmodule =
      _root_.Submodule.span K (Set.range (ospGenOsp K)) := by
    rw [ospGenOsp, set_range_fin5, ospOneTwoGenerators_span_eq_ospOneTwo K]
  (_root_.Module.Basis.span (ospOneTwo_linearIndependent K)).map
    (LinearEquiv.ofEq _ _ hOsp_eq.symm)

private lemma ospOneTwoBasisOsp_apply (K : Type*) [CommRing K] [Invertible (2 : K)]
    (i : Fin 5) :
    (ospOneTwoBasisOsp K i : _root_.Module.End K (OspOneTwoVec K)) = ospGenOsp K i := by
  dsimp only [ospOneTwoBasisOsp, _root_.Module.Basis.map_apply]
  change ((_root_.Module.Basis.span (ospOneTwo_linearIndependent K) i :
    _root_.Submodule.span K (Set.range (ospGenOsp K))) :
      _root_.Module.End K (OspOneTwoVec K)) = ospGenOsp K i
  exact congrArg Subtype.val (_root_.Module.Basis.span_apply _ i)

private lemma ospOneTwo_coe_br {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {S : LieSuperalgebra.Subalgebra K ℒ}
    (φlin : S.toSubmodule ≃ₗ[K] (ospOneTwoSubalgebra K).toSubmodule)
    {a b : L} (ha : a ∈ S) (hb : b ∈ S) {y : S.toSubmodule} (hy : bracket ℒ a b = (y : L)) :
    (φlin ⟨bracket ℒ a b, S.bracket_mem ha hb⟩ : _root_.Module.End K (OspOneTwoVec K)) =
      (φlin y : _root_.Module.End K (OspOneTwoVec K)) := by
  have heq : (⟨bracket ℒ a b, S.bracket_mem ha hb⟩ : S.toSubmodule) = y := Subtype.ext hy
  rw [heq]

private lemma ospGenL_mem_lieSpan {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (H E F e f : L) (k : Fin 5) :
    ospGenL H E F e f k ∈ LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f} :=
  subset_lieSpan (by rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp [ospGenL])

private lemma ospOneTwo_br_gen_row0 {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hHE : bracket ℒ H E = (2 : K) • E)
    (hHF : bracket ℒ H F = -((2 : K) • F)) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (bL : _root_.Module.Basis (Fin 5) K (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule)
    (φlin : (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule ≃ₗ[K]
      (ospOneTwoSubalgebra K).toSubmodule)
    (hbL : ∀ k : Fin 5, (bL k : L) = ospGenL H E F e f k)
    (hφ_gen : ∀ k : Fin 5, (φlin (bL k) : _root_.Module.End K (OspOneTwoVec K)) = ospGenOsp K k)
    (j : Fin 5) :
    bracket (ospEndGrad K) (ospGenOsp K 0) (ospGenOsp K j) =
      (φlin ⟨bracket ℒ (ospGenL H E F e f 0) (ospGenL H E F e f j),
        (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).bracket_mem
          (ospGenL_mem_lieSpan ℒ H E F e f 0) (ospGenL_mem_lieSpan ℒ H E F e f j)⟩ :
        _root_.Module.End K (OspOneTwoVec K)) := by
  have hm := ospOneTwo_generators_mem K
  have hrel := ospOneTwo_relations K
  have hS := ospGenL_mem_lieSpan ℒ H E F e f
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · rw [ospGenOsp_zero, bracket_self_eq_zero_of_mem_zero (ospEndGrad K) hm.1,
      ospOneTwo_coe_br ℒ φlin (hS 0) (hS 0) (y := 0)
        (by rw [ospGenL_zero]; exact bracket_self_eq_zero_of_mem_zero ℒ hH_mem),
      map_zero]; rfl
  · rw [ospGenOsp_zero, ospGenOsp_one, hrel.1, ← ospGenOsp_one, ← hφ_gen 1, ← SetLike.val_smul,
      ← map_smul]
    exact (ospOneTwo_coe_br ℒ φlin (hS 0) (hS 1) (y := (2 : K) • bL 1)
      (by rw [SetLike.val_smul, hbL, ospGenL_zero, ospGenL_one]; exact hHE)).symm
  · rw [ospGenOsp_zero, ospGenOsp_two, hrel.2.1, ← ospGenOsp_two, ← hφ_gen 2, ← SetLike.val_smul,
      ← Submodule.coe_neg, ← map_smul, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 0) (hS 2) (y := -((2 : K) • bL 2))
      (by rw [Submodule.coe_neg, SetLike.val_smul, hbL, ospGenL_zero, ospGenL_two]
          exact hHF)).symm
  · rw [ospGenOsp_zero, ospGenOsp_three, hrel.2.2.2.1, ← ospGenOsp_three, ← hφ_gen 3]
    exact (ospOneTwo_coe_br ℒ φlin (hS 0) (hS 3) (y := bL 3)
      (by rw [hbL, ospGenL_zero, ospGenL_three]; exact hHe)).symm
  · rw [ospGenOsp_zero, ospGenOsp_four, hrel.2.2.2.2.1, ← ospGenOsp_four, ← hφ_gen 4,
      ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 0) (hS 4) (y := -bL 4)
      (by rw [Submodule.coe_neg, hbL, ospGenL_zero, ospGenL_four]; exact hHf)).symm

private lemma ospOneTwo_br_gen_row12 {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {H E F e f : L}
    (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (bL : _root_.Module.Basis (Fin 5) K (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule)
    (φlin : (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule ≃ₗ[K]
      (ospOneTwoSubalgebra K).toSubmodule)
    (hbL : ∀ k : Fin 5, (bL k : L) = ospGenL H E F e f k)
    (hφ_gen : ∀ k : Fin 5, (φlin (bL k) : _root_.Module.End K (OspOneTwoVec K)) = ospGenOsp K k)
    (i : Fin 5) (hi : i = 1 ∨ i = 2) (j : Fin 5) :
    bracket (ospEndGrad K) (ospGenOsp K i) (ospGenOsp K j) =
      (φlin ⟨bracket ℒ (ospGenL H E F e f i) (ospGenL H E F e f j),
        (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).bracket_mem
          (ospGenL_mem_lieSpan ℒ H E F e f i) (ospGenL_mem_lieSpan ℒ H E F e f j)⟩ :
        _root_.Module.End K (OspOneTwoVec K)) := by
  have hm := ospOneTwo_generators_mem K
  have hrel := ospOneTwo_relations K
  have hS := ospGenL_mem_lieSpan ℒ H E F e f
  rcases hi with rfl | rfl <;> rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · rw [ospGenOsp_one, ospGenOsp_zero, bracket_skew_of_mem_zero_left (ospEndGrad K) hm.2.1 _,
      hrel.1, ← ospGenOsp_one, ← hφ_gen 1, ← SetLike.val_smul, ← Submodule.coe_neg, ← map_smul,
      ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 1) (hS 0) (y := -((2 : K) • bL 1))
      (by rw [Submodule.coe_neg, SetLike.val_smul, hbL, ospGenL_one, ospGenL_zero,
        bracket_skew_of_mem_zero_left ℒ hE_mem _, hHE])).symm
  · rw [ospGenOsp_one, bracket_self_eq_zero_of_mem_zero (ospEndGrad K) hm.2.1,
      ospOneTwo_coe_br ℒ φlin (hS 1) (hS 1) (y := 0)
        (by rw [ospGenL_one]; exact bracket_self_eq_zero_of_mem_zero ℒ hE_mem),
      map_zero]; rfl
  · rw [ospGenOsp_one, ospGenOsp_two, hrel.2.2.1, ← ospGenOsp_zero, ← hφ_gen 0]
    exact (ospOneTwo_coe_br ℒ φlin (hS 1) (hS 2) (y := bL 0)
      (by rw [hbL, ospGenL_one, ospGenL_two]; exact hEF)).symm
  · rw [ospGenOsp_one, ospGenOsp_three, hrel.2.2.2.2.2.2.1,
      ospOneTwo_coe_br ℒ φlin (hS 1) (hS 3) (y := 0)
        (by rw [ospGenL_one, ospGenL_three]; exact hEe), map_zero]; rfl
  · rw [ospGenOsp_one, ospGenOsp_four, hrel.2.2.2.2.2.1, ← ospGenOsp_three, ← hφ_gen 3]
    exact (ospOneTwo_coe_br ℒ φlin (hS 1) (hS 4) (y := bL 3)
      (by rw [hbL, ospGenL_one, ospGenL_four]; exact hEf)).symm
  · rw [ospGenOsp_two, ospGenOsp_zero, bracket_skew_of_mem_zero_left (ospEndGrad K) hm.2.2.1 _,
      hrel.2.1, neg_neg, ← ospGenOsp_two, ← hφ_gen 2, ← SetLike.val_smul, ← map_smul]
    exact (ospOneTwo_coe_br ℒ φlin (hS 2) (hS 0) (y := (2 : K) • bL 2)
      (by rw [SetLike.val_smul, hbL, ospGenL_two, ospGenL_zero,
        bracket_skew_of_mem_zero_left ℒ hF_mem _, hHF, neg_neg])).symm
  · rw [ospGenOsp_two, ospGenOsp_one, bracket_skew_of_mem_zero_left (ospEndGrad K) hm.2.2.1 _,
      hrel.2.2.1, ← ospGenOsp_zero, ← hφ_gen 0, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 2) (hS 1) (y := -bL 0)
      (by rw [Submodule.coe_neg, hbL 0, ospGenL_two, ospGenL_one, ospGenL_zero,
        bracket_skew_of_mem_zero_left ℒ hF_mem _, hEF])).symm
  · rw [ospGenOsp_two, bracket_self_eq_zero_of_mem_zero (ospEndGrad K) hm.2.2.1,
      ospOneTwo_coe_br ℒ φlin (hS 2) (hS 2) (y := 0)
        (by rw [ospGenL_two]; exact bracket_self_eq_zero_of_mem_zero ℒ hF_mem),
      map_zero]; rfl
  · rw [ospGenOsp_two, ospGenOsp_three, hrel.2.2.2.2.2.2.2.1, ← ospGenOsp_four, ← hφ_gen 4]
    exact (ospOneTwo_coe_br ℒ φlin (hS 2) (hS 3) (y := bL 4)
      (by rw [hbL, ospGenL_two, ospGenL_three]; exact hFe)).symm
  · rw [ospGenOsp_two, ospGenOsp_four, hrel.2.2.2.2.2.2.2.2.1,
      ospOneTwo_coe_br ℒ φlin (hS 2) (hS 4) (y := 0)
        (by rw [ospGenL_two, ospGenL_four]; exact hFf), map_zero]; rfl

private lemma ospOneTwo_br_gen_row34 {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H)
    (bL : _root_.Module.Basis (Fin 5) K (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule)
    (φlin : (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule ≃ₗ[K]
      (ospOneTwoSubalgebra K).toSubmodule)
    (hbL : ∀ k : Fin 5, (bL k : L) = ospGenL H E F e f k)
    (hφ_gen : ∀ k : Fin 5, (φlin (bL k) : _root_.Module.End K (OspOneTwoVec K)) = ospGenOsp K k)
    (i : Fin 5) (hi : i = 3 ∨ i = 4) (j : Fin 5) :
    bracket (ospEndGrad K) (ospGenOsp K i) (ospGenOsp K j) =
      (φlin ⟨bracket ℒ (ospGenL H E F e f i) (ospGenL H E F e f j),
        (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).bracket_mem
          (ospGenL_mem_lieSpan ℒ H E F e f i) (ospGenL_mem_lieSpan ℒ H E F e f j)⟩ :
        _root_.Module.End K (OspOneTwoVec K)) := by
  have hm := ospOneTwo_generators_mem K
  have hrel := ospOneTwo_relations K
  have hS := ospGenL_mem_lieSpan ℒ H E F e f
  rcases hi with rfl | rfl <;> rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · rw [ospGenOsp_three, ospGenOsp_zero, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.1,
      hrel.2.2.2.1, ← ospGenOsp_three, ← hφ_gen 3, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 3) (hS 0) (y := -bL 3)
      (by rw [Submodule.coe_neg, hbL, ospGenL_three, ospGenL_zero,
        bracket_skew_of_mem_zero_right ℒ _ hH_mem, hHe])).symm
  · rw [ospGenOsp_three, ospGenOsp_one, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.2.1,
      hrel.2.2.2.2.2.2.1, neg_zero, ospOneTwo_coe_br ℒ φlin (hS 3) (hS 1) (y := 0)
        (by rw [ospGenL_three, ospGenL_one, bracket_skew_of_mem_zero_right ℒ _ hE_mem, hEe,
          neg_zero]; rfl),
      map_zero]; rfl
  · rw [ospGenOsp_three, ospGenOsp_two, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.2.2.1,
      hrel.2.2.2.2.2.2.2.1, ← ospGenOsp_four, ← hφ_gen 4, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 3) (hS 2) (y := -bL 4)
      (by rw [Submodule.coe_neg, hbL 4, ospGenL_three, ospGenL_two, ospGenL_four,
        bracket_skew_of_mem_zero_right ℒ _ hF_mem, hFe])).symm
  · rw [ospGenOsp_three, hrel.2.2.2.2.2.2.2.2.2.1, ← ospGenOsp_one, ← hφ_gen 1,
      ← SetLike.val_smul, ← map_smul]
    exact (ospOneTwo_coe_br ℒ φlin (hS 3) (hS 3) (y := (2 : K) • bL 1)
      (by rw [SetLike.val_smul, hbL, ospGenL_three]; exact hee)).symm
  · rw [ospGenOsp_three, ospGenOsp_four, hrel.2.2.2.2.2.2.2.2.2.2.2, ← ospGenOsp_zero,
      ← hφ_gen 0, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 3) (hS 4) (y := -bL 0)
      (by rw [Submodule.coe_neg, hbL 0, ospGenL_three, ospGenL_four, ospGenL_zero]; exact hef)).symm
  · rw [ospGenOsp_four, ospGenOsp_zero, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.1,
      hrel.2.2.2.2.1, neg_neg, ← ospGenOsp_four, ← hφ_gen 4]
    exact (ospOneTwo_coe_br ℒ φlin (hS 4) (hS 0) (y := bL 4)
      (by rw [hbL, ospGenL_four, ospGenL_zero, bracket_skew_of_mem_zero_right ℒ _ hH_mem,
        hHf, neg_neg])).symm
  · rw [ospGenOsp_four, ospGenOsp_one, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.2.1,
      hrel.2.2.2.2.2.1, ← ospGenOsp_three, ← hφ_gen 3, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 4) (hS 1) (y := -bL 3)
      (by rw [Submodule.coe_neg, hbL 3, ospGenL_four, ospGenL_one, ospGenL_three,
        bracket_skew_of_mem_zero_right ℒ _ hE_mem, hEf])).symm
  · rw [ospGenOsp_four, ospGenOsp_two, bracket_skew_of_mem_zero_right (ospEndGrad K) _ hm.2.2.1,
      hrel.2.2.2.2.2.2.2.2.1, neg_zero, ospOneTwo_coe_br ℒ φlin (hS 4) (hS 2) (y := 0)
        (by rw [ospGenL_four, ospGenL_two, bracket_skew_of_mem_zero_right ℒ _ hF_mem, hFf,
          neg_zero]; rfl),
      map_zero]; rfl
  · rw [ospGenOsp_four, ospGenOsp_three, bracket_skew hm.2.2.2.2.1 hm.2.2.2.1, koszulSign_one_one,
      Units.neg_smul, one_smul, neg_neg, hrel.2.2.2.2.2.2.2.2.2.2.2, ← ospGenOsp_zero,
      ← hφ_gen 0, ← Submodule.coe_neg, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 4) (hS 3) (y := -bL 0)
      (by rw [Submodule.coe_neg, hbL 0, ospGenL_four, ospGenL_three, ospGenL_zero,
        bracket_skew hf_mem he_mem, koszulSign_one_one, Units.neg_smul, one_smul,
        neg_neg, hef])).symm
  · rw [ospGenOsp_four, hrel.2.2.2.2.2.2.2.2.2.2.1, ← ospGenOsp_two, ← hφ_gen 2,
      ← SetLike.val_smul, ← Submodule.coe_neg, ← map_smul, ← map_neg]
    exact (ospOneTwo_coe_br ℒ φlin (hS 4) (hS 4) (y := -((2 : K) • bL 2))
      (by rw [Submodule.coe_neg, SetLike.val_smul, hbL, ospGenL_four]; exact hff)).symm

private lemma ospOneTwo_map_mem {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hli : LinearIndependent K (ospGenL H E F e f))
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H) {p : ZMod 2}
    {x : (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule} (hx : (x : L) ∈ ℒ p) :
    (((ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem
      hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli).equiv
        (ospOneTwoBasisOsp K) (Equiv.refl (Fin 5)) x :
      _root_.Module.End K (OspOneTwoVec K))) ∈ ospEndGrad K p := by
  let bL := ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem
    hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli
  let φlin := bL.equiv (ospOneTwoBasisOsp K) (Equiv.refl (Fin 5))
  have hm := ospOneTwo_generators_mem K
  have hbL : ∀ i : Fin 5, (bL i : L) = ospGenL H E F e f i :=
    ospOneTwoBasisL_apply ℒ hH_mem hE_mem hF_mem he_mem hf_mem
      hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli
  have hφ_gen : ∀ i : Fin 5, (φlin (bL i) : _root_.Module.End K (OspOneTwoVec K)) =
      ospGenOsp K i := fun i ↦ by
    rw [show φlin (bL i) = ospOneTwoBasisOsp K i by simp [φlin]]
    exact ospOneTwoBasisOsp_apply K i
  have hmemL : ∀ i : Fin 5, ospGenL H E F e f i ∈ ℒ (if i.1 < 3 then 0 else 1) := fun i ↦ by
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp [ospGenL, hH_mem, hE_mem, hF_mem, he_mem, hf_mem]
  have hmemOsp : ∀ i : Fin 5, ospGenOsp K i ∈ ospEndGrad K (if i.1 < 3 then 0 else 1) :=
    fun i ↦ by
      rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        simp [ospGenOsp, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1]
  have hx_eq : (x : L) = ∑ i : Fin 5, bL.repr x i • ospGenL H E F e f i := by
    conv_lhs => rw [← bL.sum_repr x]
    simp only [Submodule.coe_sum, SetLike.val_smul, hbL]
  have hsum_even_odd : (∑ i : Fin 5, bL.repr x i • ospGenL H E F e f i) =
      (∑ i : Fin 5, if i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) +
      (∑ i : Fin 5, if ¬i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have h0_mem : (∑ i : Fin 5, if i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) ∈ ℒ 0 :=
    _root_.Submodule.sum_mem _ fun i _ ↦ by
      split_ifs with hi
      · exact _root_.Submodule.smul_mem _ _ (by simpa [hi] using hmemL i)
      · exact Submodule.zero_mem _
  have h1_mem : (∑ i : Fin 5, if ¬i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) ∈
      ℒ 1 :=
    _root_.Submodule.sum_mem _ fun i _ ↦ by
      split_ifs with hi
      · exact Submodule.zero_mem _
      · exact _root_.Submodule.smul_mem _ _ (by simpa [hi] using hmemL i)
  have h0_kill : p = 1 →
      (∑ i : Fin 5, if i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) = 0 :=
    fun hp ↦ by
      subst hp
      refine eq_zero_of_mem_of_mem_add_one ℒ h0_mem ?_
      have hx1 : (∑ i : Fin 5, if i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) +
          (∑ i : Fin 5, if ¬i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) ∈ ℒ 1 := by
        rwa [← hsum_even_odd, ← hx_eq]
      have hsub := _root_.Submodule.sub_mem _ hx1 h1_mem
      simpa [add_sub_cancel_right] using hsub
  have h1_kill : p = 0 →
      (∑ i : Fin 5, if ¬i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) = 0 :=
    fun hp ↦ by
      subst hp
      refine eq_zero_of_mem_of_mem_add_one ℒ h1_mem ?_
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
      have hx0 : (∑ i : Fin 5, if i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) +
          (∑ i : Fin 5, if ¬i.1 < 3 then bL.repr x i • ospGenL H E F e f i else 0) ∈ ℒ 0 := by
        rwa [← hsum_even_odd, ← hx_eq]
      have hsub := _root_.Submodule.sub_mem _ hx0 h0_mem
      simpa [add_sub_cancel_left] using hsub
  have hkill : ∀ i : Fin 5, (if i.1 < 3 then (0 : ZMod 2) else 1) ≠ p → bL.repr x i = 0 := by
    have hli0 := linearIndependent_iff'.mp hli
    intro i hi
    rcases eq_zero_or_eq_one p with rfl | rfl
    · have hhi : ¬i.1 < 3 := fun hc ↦ by simp [hc] at hi
      have heq : ∑ j : Fin 5, (if ¬j.1 < 3 then bL.repr x j else 0) • ospGenL H E F e f j = 0 :=
        by simpa [ite_smul, zero_smul] using h1_kill rfl
      simpa [hhi] using hli0 Finset.univ (fun j ↦ if ¬j.1 < 3 then bL.repr x j else 0) heq i
        (Finset.mem_univ i)
    · have hhi : i.1 < 3 := by by_contra hc; simp [hc] at hi
      have heq : ∑ j : Fin 5, (if j.1 < 3 then bL.repr x j else 0) • ospGenL H E F e f j = 0 :=
        by simpa [ite_smul, zero_smul] using h0_kill rfl
      simpa [hhi] using hli0 Finset.univ (fun j ↦ if j.1 < 3 then bL.repr x j else 0) heq i
        (Finset.mem_univ i)
  have hφ_eq : (φlin x : _root_.Module.End K (OspOneTwoVec K)) =
      ∑ i : Fin 5, bL.repr x i • ospGenOsp K i := by
    conv_lhs => rw [← bL.sum_repr x, map_sum]
    simp only [map_smul, Submodule.coe_sum, SetLike.val_smul, hφ_gen]
  rw [hφ_eq]
  refine _root_.Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hp' : (if i.1 < 3 then (0 : ZMod 2) else 1) = p
  · exact _root_.Submodule.smul_mem _ _ (hp' ▸ hmemOsp i)
  · rw [hkill i hp', zero_smul]; exact Submodule.zero_mem _

private lemma ospOneTwo_map_bracket {K L : Type*} [CommRing K] [AddCommGroup L] [_root_.Module K L]
    (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hli : LinearIndependent K (ospGenL H E F e f))
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H)
    (x y : (LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}).toSubmodule) :
    let bL := ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem
      hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli
    let φlin := bL.equiv (ospOneTwoBasisOsp K) (Equiv.refl (Fin 5))
    let S := LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}
    (φlin ⟨bracket ℒ (x : L) (y : L), S.bracket_mem x.2 y.2⟩ :
      _root_.Module.End K (OspOneTwoVec K)) =
      bracket (ospEndGrad K) (φlin x : _root_.Module.End K (OspOneTwoVec K))
        (φlin y : _root_.Module.End K (OspOneTwoVec K)) := by
  dsimp only
  let bL := ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem
    hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli
  let φlin := bL.equiv (ospOneTwoBasisOsp K) (Equiv.refl (Fin 5))
  let S := LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}
  have hbL : ∀ i : Fin 5, (bL i : L) = ospGenL H E F e f i :=
    ospOneTwoBasisL_apply ℒ hH_mem hE_mem hF_mem he_mem hf_mem
      hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli
  have hφ_gen : ∀ i : Fin 5, (φlin (bL i) : _root_.Module.End K (OspOneTwoVec K)) =
      ospGenOsp K i := fun i ↦ by
    rw [show φlin (bL i) = ospOneTwoBasisOsp K i by simp [φlin]]
    exact ospOneTwoBasisOsp_apply K i
  have hS := ospGenL_mem_lieSpan ℒ H E F e f
  have hx : (x : L) = ∑ i : Fin 5, bL.repr x i • ospGenL H E F e f i := by
    conv_lhs => rw [← bL.sum_repr x]
    simp only [Submodule.coe_sum, SetLike.val_smul, hbL]
  have hy : (y : L) = ∑ j : Fin 5, bL.repr y j • ospGenL H E F e f j := by
    conv_lhs => rw [← bL.sum_repr y]
    simp only [Submodule.coe_sum, SetLike.val_smul, hbL]
  have hφx : (φlin x : _root_.Module.End K (OspOneTwoVec K)) =
      ∑ i : Fin 5, bL.repr x i • ospGenOsp K i := by
    conv_lhs => rw [← bL.sum_repr x, map_sum]
    simp only [map_smul, Submodule.coe_sum, SetLike.val_smul, hφ_gen]
  have hφy : (φlin y : _root_.Module.End K (OspOneTwoVec K)) =
      ∑ j : Fin 5, bL.repr y j • ospGenOsp K j := by
    conv_lhs => rw [← bL.sum_repr y, map_sum]
    simp only [map_smul, Submodule.coe_sum, SetLike.val_smul, hφ_gen]
  have hL_sum : (⟨bracket ℒ (x : L) (y : L), S.bracket_mem x.2 y.2⟩ : S.toSubmodule) =
      ∑ i : Fin 5, ∑ j : Fin 5, (bL.repr x i * bL.repr y j) •
        ⟨bracket ℒ (ospGenL H E F e f i) (ospGenL H E F e f j), S.bracket_mem (hS i) (hS j)⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    calc bracket ℒ (x : L) (y : L)
        = bracket ℒ (∑ i : Fin 5, bL.repr x i • ospGenL H E F e f i)
            (∑ j : Fin 5, bL.repr y j • ospGenL H E F e f j) := by rw [← hx, ← hy]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (bL.repr x i * bL.repr y j) •
            bracket ℒ (ospGenL H E F e f i) (ospGenL H E F e f j) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_comm]
  rw [hL_sum, hφx, hφy]
  simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  calc ∑ i : Fin 5, ∑ j : Fin 5, (bL.repr x i * bL.repr y j) •
          (φlin ⟨bracket ℒ (ospGenL H E F e f i) (ospGenL H E F e f j),
            S.bracket_mem (hS i) (hS j)⟩ : _root_.Module.End K (OspOneTwoVec K))
      = ∑ i : Fin 5, ∑ j : Fin 5, bL.repr x i • bL.repr y j •
          bracket (ospEndGrad K) (ospGenOsp K i) (ospGenOsp K j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul]; congr 2
          rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
          · exact (ospOneTwo_br_gen_row0 ℒ hH_mem hHE hHF hHe hHf bL φlin hbL hφ_gen j).symm
          · exact (ospOneTwo_br_gen_row12 ℒ hE_mem hF_mem hHE hHF hEF hEf hEe hFe hFf
              bL φlin hbL hφ_gen 1 (Or.inl rfl) j).symm
          · exact (ospOneTwo_br_gen_row12 ℒ hE_mem hF_mem hHE hHF hEF hEf hEe hFe hFf
              bL φlin hbL hφ_gen 2 (Or.inr rfl) j).symm
          · exact (ospOneTwo_br_gen_row34 ℒ hH_mem hE_mem hF_mem he_mem hf_mem hHe hHf hEf hEe
              hFe hFf hee hff hef bL φlin hbL hφ_gen 3 (Or.inl rfl) j).symm
          · exact (ospOneTwo_br_gen_row34 ℒ hH_mem hE_mem hF_mem he_mem hf_mem hHe hHf hEf hEe
              hFe hFf hee hff hef bL φlin hbL hφ_gen 4 (Or.inr rfl) j).symm
    _ = ∑ i : Fin 5, bL.repr x i •
          ∑ j : Fin 5, bL.repr y j • bracket (ospEndGrad K) (ospGenOsp K i) (ospGenOsp K j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm
    _ = ∑ j : Fin 5, bL.repr y j •
          ∑ i : Fin 5, bL.repr x i • bracket (ospEndGrad K) (ospGenOsp K i) (ospGenOsp K j) := by
        simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- **Isomorphism with $\mathfrak{osp}(1|2)$ from the 12 relations and linear independence**:
if `{H, E, F, e, f}` in `(L, ℒ)` have parities `(0, 0, 0, 1, 1)`, are `K`-linearly independent,
and satisfy the 12 defining $\mathfrak{osp}(1|2)$-relations, then `lieSpan K ℒ {H, E, F, e, f}` is
isomorphic as a Lie superalgebra (`≃ₗₛ[K]`) to `ospOneTwoSubalgebra K`. -/
noncomputable def ospOneTwoEquivOfRelations {K L : Type*} [CommRing K] [AddCommGroup L]
    [_root_.Module K L] (ℒ : ZMod 2 → _root_.Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] [Invertible (2 : K)] {H E F e f : L}
    (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hli : LinearIndependent K ![H, E, F, e, f])
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hHe : bracket ℒ H e = e) (hHf : bracket ℒ H f = -f)
    (hEf : bracket ℒ E f = e) (hEe : bracket ℒ E e = 0)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) (hff : bracket ℒ f f = -((2 : K) • F))
    (hef : bracket ℒ e f = -H) :
    let S := LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let _ := (ospOneTwoSubalgebra K).instDecomposition
    let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
    subGrading ℒ S.toSubmodule ≃ₗₛ[K]
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
        (ospOneTwoVecGrading K) (ospOneTwoVecGrading K)) (ospOneTwoSubalgebra K).toSubmodule := by
  let S := LieSuperalgebra.lieSpan K ℒ {H, E, F, e, f}
  let _ : DirectSum.Decomposition (subGrading ℒ S.toSubmodule) := S.instDecomposition
  let _ : LieSuperalgebra K (subGrading ℒ S.toSubmodule) := S.toLieSuperalgebra
  let _ : DirectSum.Decomposition (subGrading (ospEndGrad K) (ospOneTwoSubalgebra K).toSubmodule) :=
    (ospOneTwoSubalgebra K).instDecomposition
  let _ : LieSuperalgebra K (subGrading (ospEndGrad K) (ospOneTwoSubalgebra K).toSubmodule) :=
    (ospOneTwoSubalgebra K).toLieSuperalgebra
  let φlin := (ospOneTwoBasisL ℒ hH_mem hE_mem hF_mem he_mem hf_mem
    hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef hli).equiv
      (ospOneTwoBasisOsp K) (Equiv.refl (Fin 5))
  exact @LieSuperalgebra.Equiv.mk K S.toSubmodule (ospOneTwoSubalgebra K).toSubmodule
    _ _ _ _ _ (subGrading ℒ S.toSubmodule)
    (subGrading (ospEndGrad K) (ospOneTwoSubalgebra K).toSubmodule)
    S.instDecomposition (ospOneTwoSubalgebra K).instDecomposition
    S.toLieSuperalgebra (ospOneTwoSubalgebra K).toLieSuperalgebra
    φlin
    (fun {p} _ hx ↦ mem_subGrading_iff.mpr (ospOneTwo_map_mem ℒ hH_mem hE_mem hF_mem
      he_mem hf_mem hli hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef
      (mem_subGrading_iff.mp hx)))
    (fun x y ↦ Subtype.ext (ospOneTwo_map_bracket ℒ hH_mem hE_mem hF_mem he_mem hf_mem hli
      hHE hHF hEF hHe hHf hEf hEe hFe hFf hee hff hef x y))

end Lemma4Equiv

section Lemma4LinearIndependence

private lemma smul_ne_zero_cancel {K L : Type*} [Field K] [AddCommGroup L] [_root_.Module K L]
    {c : K} {y : L} (hcy : c • y = 0) (hy : y ≠ 0) : c = 0 := by
  by_contra hc
  have hy0 : y = 0 := by
    calc y = (1 : K) • y := (one_smul K y).symm
      _ = (c⁻¹ * c) • y := by rw [inv_mul_cancel₀ hc]
      _ = c⁻¹ • (c • y) := mul_smul _ _ _
      _ = 0 := by rw [hcy, smul_zero]
  exact hy hy0

private lemma two_smul_ne_zero {K L : Type*} [Field K] [CharZero K] [AddCommGroup L]
    [_root_.Module K L] {y : L} (hy : y ≠ 0) : (2 : K) • y ≠ 0 := fun h ↦
  two_ne_zero (smul_ne_zero_cancel h hy)

/-- **Linear independence of `{H, E, F, e, f}` from the 12 defining
$\mathfrak{osp}(1|2)$-relations** over a characteristic-zero field when `E ≠ 0`. -/
theorem ospOneTwo_linearIndependent_of_relations {K L : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [_root_.Module K L] (ℒ : ZMod 2 → _root_.Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {H E F e f : L} (hH_mem : H ∈ ℒ 0) (hE_mem : E ∈ ℒ 0) (hF_mem : F ∈ ℒ 0)
    (he_mem : e ∈ ℒ 1) (hf_mem : f ∈ ℒ 1)
    (hE0 : E ≠ 0)
    (hHE : bracket ℒ H E = (2 : K) • E) (hHF : bracket ℒ H F = -((2 : K) • F))
    (hEF : bracket ℒ E F = H) (hEf : bracket ℒ E f = e)
    (hFe : bracket ℒ F e = f) (hFf : bracket ℒ F f = 0)
    (hee : bracket ℒ e e = (2 : K) • E) :
    LinearIndependent K ![H, E, F, e, f] := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  have h2E : (2 : K) • E ≠ 0 := two_smul_ne_zero hE0
  have hH0 : H ≠ 0 := fun h ↦ by
    rw [h, map_zero, LinearMap.zero_apply] at hHE; exact h2E hHE.symm
  have hF0 : F ≠ 0 := fun h ↦ by rw [h, map_zero] at hEF; exact hH0 hEF.symm
  have he0 : e ≠ 0 := fun h ↦ h2E (by simpa [h] using hee.symm)
  have hf0 : f ≠ 0 := fun h ↦ by rw [h, map_zero] at hEf; exact he0 hEf.symm
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_five] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  set x0 := c 0 • H + c 1 • E + c 2 • F
  set x1 := c 3 • e + c 4 • f
  have hx0_mem : x0 ∈ ℒ 0 :=
    _root_.Submodule.add_mem _ (_root_.Submodule.add_mem _
      (_root_.Submodule.smul_mem _ _ hH_mem) (_root_.Submodule.smul_mem _ _ hE_mem))
      (_root_.Submodule.smul_mem _ _ hF_mem)
  have hx1_mem : x1 ∈ ℒ 1 :=
    _root_.Submodule.add_mem _ (_root_.Submodule.smul_mem _ _ he_mem)
      (_root_.Submodule.smul_mem _ _ hf_mem)
  have hx0_zero : x0 = 0 := by
    refine eq_zero_of_mem_of_mem_add_one ℒ hx0_mem ?_
    have h1 : x0 = -x1 := eq_neg_of_add_eq_zero_left (by simpa [x0, x1, add_assoc] using hc)
    rw [h1]; exact _root_.Submodule.neg_mem _ hx1_mem
  have hx1_zero : x1 = 0 := by
    have h1 : x1 = -x0 := eq_neg_of_add_eq_zero_right (by simpa [x0, x1, add_assoc] using hc)
    rw [h1, hx0_zero, neg_zero]
  have hc3 : c 3 = 0 := by
    have hbr : bracket ℒ F x1 = c 3 • f := by simp [x1, map_add, map_smul, hFe, hFf]
    rw [hx1_zero, map_zero] at hbr
    exact smul_ne_zero_cancel hbr.symm hf0
  have hc4 : c 4 = 0 :=
    smul_ne_zero_cancel (by simpa [x1, hc3] using hx1_zero) hf0
  have hEx0 : bracket ℒ E (bracket ℒ E x0) = 0 := by rw [hx0_zero, map_zero, map_zero]
  have hEE : bracket ℒ E x0 = c 0 • (-((2 : K) • E)) + c 2 • H := by
    have hEH : bracket ℒ E H = -((2 : K) • E) := by
      rw [bracket_skew_of_mem_zero_left ℒ hE_mem H, hHE]
    simp [x0, map_add, map_smul, hEH, bracket_self_eq_zero_of_mem_zero ℒ hE_mem, hEF]
  have hc2 : c 2 = 0 := by
    have h2 : bracket ℒ E (bracket ℒ E x0) = c 2 • (-((2 : K) • E)) := by
      rw [hEE, map_add, map_smul, map_smul, map_neg, map_smul,
        bracket_self_eq_zero_of_mem_zero ℒ hE_mem, smul_zero, neg_zero, smul_zero, zero_add,
        bracket_skew_of_mem_zero_left ℒ hE_mem H, hHE]
    rw [h2] at hEx0
    exact smul_ne_zero_cancel hEx0 (neg_ne_zero.mpr h2E)
  have hc1 : c 1 = 0 := by
    have hFH : bracket ℒ F H = (2 : K) • F := by
      rw [bracket_skew_of_mem_zero_left ℒ hF_mem H, hHF, neg_neg]
    have hFE : bracket ℒ F E = -H := by
      rw [bracket_skew_of_mem_zero_left ℒ hF_mem E, hEF]
    have hbrF : bracket ℒ F (c 0 • ((2 : K) • F) + c 1 • (-H)) = 0 := by
      have hbr : bracket ℒ F x0 = c 0 • ((2 : K) • F) + c 1 • (-H) := by
        simp [x0, hc2, map_add, map_smul, hFH, hFE]
      rw [← hbr, hx0_zero, map_zero, map_zero]
    simp only [map_add, map_smul, map_neg, bracket_self_eq_zero_of_mem_zero ℒ hF_mem, smul_zero,
      zero_add, hFH] at hbrF
    have hneg : -(c 1 • ((2 : K) • F)) = 0 := by simpa [smul_neg] using hbrF
    exact smul_ne_zero_cancel (neg_eq_zero.mp hneg) (two_smul_ne_zero hF0)
  have hc0 : c 0 = 0 :=
    smul_ne_zero_cancel (by simpa [x0, hc1, hc2] using hx0_zero) hH0
  intro i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> assumption

end Lemma4LinearIndependence

end Papers.arxiv_2510_21477

