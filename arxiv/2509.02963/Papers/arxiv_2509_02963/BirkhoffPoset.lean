module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Pokidkin,
   "Combinatorics behind discriminants of polynomial systems", arXiv:2509.02963,
   https://arxiv.org/abs/2509.02963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02963.BKSet
public import PaperLib.Combinatorics.Polymatroid.SubspaceRealization
public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Combinatorics.Matroid.Greedoid.Antimatroid

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Birkhoff Poset and Antimatroid Structure of BK-Sets

Formalization of Remark 1.16 (`260213.tex`, ll. 409–413) and Section 5.1 (`260213.tex`,
ll. 907–938) of Vladislav Pokidkin, *Combinatorics behind discriminants of polynomial systems*
(`arXiv:2509.02963v2`, `260213.tex` revision dated 2026-02-14).

## Main declarations

- **Section 5.1 — Birkhoff poset of an independent or BK-polymatroid**:
  `BKSet.birkhoffOrderIso`, `BKSet.birkhoffOrderIso_def`, `BKSet.coe_birkhoffOrderIso_apply`,
  `BKSet.mem_birkhoffOrderIso_iff`, `posetRealizationSubspaces`, `posetRealizationSubspaces_def`,
  `posetRealizationSubspaces_apply`, `posetRealizationPolymatroid`,
  `posetRealizationPolymatroid_ground`, `isIndep_posetRealizationPolymatroid`,
  `isBKSet_posetRealizationPolymatroid_iff`, `instIsBKPosetRealizationPolymatroid`,
  `bkSetOrderIsoLowerSet`, `supIrred_lowerSet_Iic`, `supIrred_lowerSet_iff`,
  `supIrredLowerSetOrderIso`, `exists_realizable_isBK_birkhoffPoset_iso`.
- **Remark 1.16 — Antimatroid structure from the Birkhoff poset**:
  `lowerSetFinsets_isAntimatroid`, `lowerSetOrderIsoAntimatroid`,
  `IsIndep.bkSetOrderIsoAntimatroid`, `IsIndep.birkhoffPoset_isAntimatroid`,
  `isBaseBKSetOrderIsoAntimatroid`, `isBase_birkhoffPoset_isAntimatroid`.

## Source correspondence

Corresponds to `260213.tex`:
- Remark 1.16 (`260213.tex`, ll. 409–413):
  `lowerSetFinsets_isAntimatroid`, `lowerSetOrderIsoAntimatroid`,
  `IsIndep.bkSetOrderIsoAntimatroid`, `IsIndep.birkhoffPoset_isAntimatroid`,
  `isBaseBKSetOrderIsoAntimatroid`, `isBase_birkhoffPoset_isAntimatroid`.
- Section 5.1, Theorem 5.2 (`260213.tex`, ll. 907–938):
  `BKSet.birkhoffOrderIso`, `BKSet.birkhoffOrderIso_def`, `BKSet.coe_birkhoffOrderIso_apply`,
  `BKSet.mem_birkhoffOrderIso_iff`, `posetRealizationSubspaces`, `posetRealizationSubspaces_def`,
  `posetRealizationSubspaces_apply`, `posetRealizationPolymatroid`,
  `posetRealizationPolymatroid_ground`, `isIndep_posetRealizationPolymatroid`,
  `isBKSet_posetRealizationPolymatroid_iff`, `instIsBKPosetRealizationPolymatroid`,
  `bkSetOrderIsoLowerSet`, `supIrred_lowerSet_Iic`, `supIrred_lowerSet_iff`,
  `supIrredLowerSetOrderIso`, `exists_realizable_isBK_birkhoffPoset_iso`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

/-! ### 1. Section 5.1: Birkhoff Poset of a BK-Polymatroid -/

section Section5_1

/-- Birkhoff's order-ideal representation for the finite distributive lattice `BKSet P` of an
independent polymatroid `P`: `BKSet P` is order-isomorphic to
`LowerSet {K : BKSet P // SupIrred K}`. -/
@[expose] noncomputable def BKSet.birkhoffOrderIso {α : Type*} (P : Polymatroid α) [IsIndep P] :
    BKSet P ≃o LowerSet {K : BKSet P // SupIrred K} :=
  OrderIso.lowerSetSupIrredOfFinite (BKSet P)

/-- Unfolded definition of `BKSet.birkhoffOrderIso`. -/
lemma BKSet.birkhoffOrderIso_def {α : Type*} (P : Polymatroid α) [IsIndep P] :
    BKSet.birkhoffOrderIso P = OrderIso.lowerSetSupIrredOfFinite (BKSet P) := rfl

@[simp, grind =] theorem BKSet.coe_birkhoffOrderIso_apply {α : Type*} (P : Polymatroid α)
    [IsIndep P] (K : BKSet P) :
    (BKSet.birkhoffOrderIso P K : Set {K : BKSet P // SupIrred K}) = {J | J.1 ≤ K} := rfl

@[simp, grind =] theorem BKSet.mem_birkhoffOrderIso_iff {α : Type*} (P : Polymatroid α)
    [IsIndep P] (K : BKSet P) (J : {K : BKSet P // SupIrred K}) :
    J ∈ BKSet.birkhoffOrderIso P K ↔ J.1 ≤ K := Iff.rfl

/-- For a field `K` and a poset `ι`, the family of coordinate subspaces
`j ↦ span_K {e_i | i ≤ j}` inside `ι → K` realizing the order-ideal BK-polymatroid of `ι`. -/
@[expose] noncomputable def posetRealizationSubspaces (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] : ι → Submodule K (ι → K) :=
  let _ := Classical.decEq ι
  fun j ↦ Submodule.span K {Pi.single i (1 : K) | i ≤ j}

/-- Unfolded definition of `posetRealizationSubspaces`. -/
lemma posetRealizationSubspaces_def (K : Type*) [Field K] (ι : Type*) [PartialOrder ι] :
    posetRealizationSubspaces K ι =
      (let _ := Classical.decEq ι; fun j ↦ Submodule.span K {Pi.single i (1 : K) | i ≤ j}) :=
  rfl

@[simp, grind =] lemma posetRealizationSubspaces_apply (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [DecidableEq ι] (j : ι) :
    posetRealizationSubspaces K ι j = Submodule.span K {Pi.single i (1 : K) | i ≤ j} := by
  rw [posetRealizationSubspaces_def]
  dsimp only
  congr 1
  ext v
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›]

/-- The realizable polymatroid on a finite poset `ι` generated by
`posetRealizationSubspaces K ι`. -/
@[expose] noncomputable def posetRealizationPolymatroid (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] : Polymatroid ι :=
  Polymatroid.ofSubspaces Set.univ Set.finite_univ (posetRealizationSubspaces K ι)
    (fun _ _ ↦ inferInstance)

@[simp] lemma posetRealizationPolymatroid_ground (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] :
    (posetRealizationPolymatroid K ι).E = Set.univ := rfl

private lemma biSup_posetRealizationSubspaces (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [DecidableEq ι] (I : Set ι) :
    (⨆ j ∈ I, posetRealizationSubspaces K ι j) =
      Submodule.span K ((fun i : ι ↦ Pi.single i (1 : K)) '' (lowerClosure I : Set ι)) := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [posetRealizationSubspaces_apply, Submodule.span_le]
    rintro _ ⟨i, hij, rfl⟩
    exact Submodule.subset_span ⟨i, ⟨j, hj, hij⟩, rfl⟩
  · rintro _ ⟨i, ⟨j, hj, hij⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hj ?_
    rw [posetRealizationSubspaces_apply]
    exact Submodule.subset_span ⟨i, hij, rfl⟩

private lemma posetRealizationPolymatroid_rk (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] (I : Set ι) :
    (posetRealizationPolymatroid K ι).rk I = ((lowerClosure I : Set ι)).ncard := by
  classical
  rw [posetRealizationPolymatroid, ofSubspaces_rk_of_subset Set.finite_univ _ _ (subset_univ I),
    biSup_posetRealizationSubspaces]
  let S : Set ι := (lowerClosure I : Set ι)
  have _ : Fintype S := S.toFinite.fintype
  have hli : LinearIndependent K (fun x : S ↦ (Pi.single x.1 (1 : K) : ι → K)) := by
    have hfun : (fun x : S ↦ (Pi.single x.1 (1 : K) : ι → K)) =
        (Pi.basisFun K ι) ∘ Subtype.val :=
      funext fun x ↦ (Pi.basisFun_apply K ι x.1).symm
    rw [hfun]
    exact (Pi.basisFun K ι).linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : ((fun i : ι ↦ Pi.single i (1 : K)) '' S) =
      range (fun x : S ↦ (Pi.single x.1 (1 : K) : ι → K)) := by
    ext v; simp [S]
  rw [hrange, finrank_span_eq_card hli, ncard_eq_toFinset_card' S, toFinset_card]

/-- `posetRealizationPolymatroid K ι` is an independent polymatroid. -/
lemma isIndep_posetRealizationPolymatroid (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] :
    IsIndep (posetRealizationPolymatroid K ι) := by
  rw [isIndep_iff_forall_defect_nonneg]
  intro J _
  rw [defect_of_subset (subset_univ J), posetRealizationPolymatroid_rk]
  have hle : J.ncard ≤ ((lowerClosure J : Set ι)).ncard :=
    ncard_le_ncard subset_lowerClosure (toFinite _)
  omega

/-- A subset `I` of a finite poset `ι` is a BK-set of `posetRealizationPolymatroid K ι` iff `I`
is a lower set (`IsLowerSet I`). -/
theorem isBKSet_posetRealizationPolymatroid_iff {K : Type*} [Field K]
    {ι : Type*} [PartialOrder ι] [Finite ι] {I : Set ι} :
    IsBKSet (posetRealizationPolymatroid K ι) I ↔ IsLowerSet I := by
  have : IsIndep (posetRealizationPolymatroid K ι) := isIndep_posetRealizationPolymatroid K ι
  rw [IsIndep.isBKSet_iff_defect_eq_zero (subset_univ I), defect_of_subset (subset_univ I),
    posetRealizationPolymatroid_rk]
  constructor
  · intro hdef
    have heq : I = (lowerClosure I : Set ι) :=
      eq_of_subset_of_ncard_le subset_lowerClosure (by omega) (toFinite _)
    intro a b hba ha
    have hb : b ∈ (lowerClosure I : Set ι) := ⟨a, ha, hba⟩
    rwa [← heq] at hb
  · intro hlow
    have heq : (lowerClosure I : Set ι) = I :=
      Subset.antisymm (fun x ⟨b, hb, hxb⟩ ↦ hlow hxb hb) subset_lowerClosure
    rw [heq]; omega

/-- `posetRealizationPolymatroid K ι` is a BK-polymatroid. -/
instance instIsBKPosetRealizationPolymatroid (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] :
    IsBK (posetRealizationPolymatroid K ι) :=
  { toIsIndep := isIndep_posetRealizationPolymatroid K ι
    defect_ground := by
      have h : IsBKSet (posetRealizationPolymatroid K ι) Set.univ :=
        isBKSet_posetRealizationPolymatroid_iff.mpr isLowerSet_univ
      exact h.defect_eq_zero }

/-- Order isomorphism between `BKSet (posetRealizationPolymatroid K ι)` and `LowerSet ι`. -/
@[expose] noncomputable def bkSetOrderIsoLowerSet (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] :
    BKSet (posetRealizationPolymatroid K ι) ≃o LowerSet ι where
  toFun S := ⟨(S : Set ι), isBKSet_posetRealizationPolymatroid_iff.mp S.isBKSet⟩
  invFun I := ⟨(I : Set ι), isBKSet_posetRealizationPolymatroid_iff.mpr I.lower'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, norm_cast] lemma coe_bkSetOrderIsoLowerSet_apply (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι]
    (S : BKSet (posetRealizationPolymatroid K ι)) :
    ((bkSetOrderIsoLowerSet K ι S : LowerSet ι) : Set ι) = (S : Set ι) := rfl

@[simp, norm_cast] lemma coe_bkSetOrderIsoLowerSet_symm_apply (K : Type*) [Field K]
    (ι : Type*) [PartialOrder ι] [Finite ι] (I : LowerSet ι) :
    (((bkSetOrderIsoLowerSet K ι).symm I : BKSet (posetRealizationPolymatroid K ι)) : Set ι) =
      (I : Set ι) := rfl

/-- Every principal order ideal `LowerSet.Iic x` is join-irreducible in `LowerSet ι`. -/
lemma supIrred_lowerSet_Iic {ι : Type*} [PartialOrder ι] (x : ι) :
    SupIrred (LowerSet.Iic x) := by
  rw [supIrred_iff_ne_bot_and_forall]
  refine ⟨fun hbot ↦ ?_, fun I₁ I₂ hsup ↦ ?_⟩
  · have hx : x ∈ (LowerSet.Iic x : Set ι) := le_rfl
    rw [hbot] at hx
    exact hx
  · have hx : x ∈ I₁ ⊔ I₂ := hsup ▸ (le_rfl : x ≤ x)
    rcases hx with hx₁ | hx₂
    · left; exact le_antisymm (hsup ▸ le_sup_left) fun y hy ↦ I₁.lower hy hx₁
    · right; exact le_antisymm (hsup ▸ le_sup_right) fun y hy ↦ I₂.lower hy hx₂

/-- In a finite poset `ι`, the join-irreducible elements of `LowerSet ι` are precisely the
principal order ideals `LowerSet.Iic x`. -/
lemma supIrred_lowerSet_iff {ι : Type*} [PartialOrder ι] [Finite ι] (I : LowerSet ι) :
    SupIrred I ↔ ∃ x : ι, I = LowerSet.Iic x := by
  classical
  refine ⟨fun hI ↦ ?_, ?_⟩
  · let S : Finset ι := (I : Set ι).toFinite.toFinset
    have hle : I ≤ (S.image LowerSet.Iic).sup id := fun y hy ↦ by
      have hyS : y ∈ S := (Set.Finite.mem_toFinset _).mpr hy
      have hsub : LowerSet.Iic y ≤ (S.image LowerSet.Iic).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem LowerSet.Iic hyS)
      exact hsub (le_rfl : y ≤ y)
    obtain ⟨J, hJS, hIJ⟩ := hI.le_finset_sup_iff.mp hle
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hJS
    have hx : x ∈ I := (Set.Finite.mem_toFinset _).mp hxS
    exact ⟨x, le_antisymm hIJ fun y hy ↦ I.lower hy hx⟩
  · rintro ⟨x, rfl⟩
    exact supIrred_lowerSet_Iic x

/-- Order isomorphism between join-irreducible elements of `LowerSet ι` and `ι`. -/
@[expose] noncomputable def supIrredLowerSetOrderIso (ι : Type*) [PartialOrder ι] [Finite ι] :
    {I : LowerSet ι // SupIrred I} ≃o ι where
  toFun I := ((supIrred_lowerSet_iff I.1).mp I.2).choose
  invFun x := ⟨LowerSet.Iic x, supIrred_lowerSet_Iic x⟩
  left_inv I := by
    ext1
    exact ((supIrred_lowerSet_iff I.1).mp I.2).choose_spec.symm
  right_inv x := by
    have hspec : LowerSet.Iic x = LowerSet.Iic
        ((supIrred_lowerSet_iff (LowerSet.Iic x)).mp (supIrred_lowerSet_Iic x)).choose :=
      ((supIrred_lowerSet_iff (LowerSet.Iic x)).mp (supIrred_lowerSet_Iic x)).choose_spec
    exact le_antisymm (by rw [← LowerSet.mem_Iic_iff, hspec]; exact le_rfl)
      (by rw [← LowerSet.mem_Iic_iff, ← hspec]; exact le_rfl)
  map_rel_iff' {I₁ I₂} := by
    have h₁ := ((supIrred_lowerSet_iff I₁.1).mp I₁.2).choose_spec
    have h₂ := ((supIrred_lowerSet_iff I₂.1).mp I₂.2).choose_spec
    change (((supIrred_lowerSet_iff I₁.1).mp I₁.2).choose ≤
      ((supIrred_lowerSet_iff I₂.1).mp I₂.2).choose) ↔ I₁.1 ≤ I₂.1
    conv_rhs => rw [h₁, h₂]
    exact ⟨fun hxy z hz ↦ le_trans hz hxy, fun h ↦ h (le_rfl : _ ≤ _)⟩

@[simp] lemma supIrredLowerSetOrderIso_symm_apply (ι : Type*) [PartialOrder ι] [Finite ι]
    (x : ι) :
    (supIrredLowerSetOrderIso ι).symm x = ⟨LowerSet.Iic x, supIrred_lowerSet_Iic x⟩ := rfl

universe u v in
/-- **Theorem 5.2**: over any field `K`, every finite poset `ι` is order-isomorphic to the
Birkhoff poset `{J : BKSet P // SupIrred J}` of a realizable BK-polymatroid `P`. -/
theorem exists_realizable_isBK_birkhoffPoset_iso (K : Type u) [Field K]
    (ι : Type v) [PartialOrder ι] [Finite ι] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (E : Set ι) (hE : E.Finite) (L : ι → Submodule K V)
      (hL : ∀ i ∈ E, FiniteDimensional K (L i)),
      let P := Polymatroid.ofSubspaces E hE L hL
      ∃ _ : IsBK P, Nonempty ({J : BKSet P // SupIrred J} ≃o ι) := by
  refine ⟨ι → K, inferInstance, inferInstance, inferInstance, Set.univ, Set.finite_univ,
    posetRealizationSubspaces K ι, fun _ _ ↦ inferInstance, ?_⟩
  dsimp only
  let P := posetRealizationPolymatroid K ι
  have : IsIndep P := isIndep_posetRealizationPolymatroid K ι
  have hPBK : IsBK P := instIsBKPosetRealizationPolymatroid K ι
  refine ⟨hPBK, ⟨?_⟩⟩
  let eL : BKSet P ≃o LowerSet ι := bkSetOrderIsoLowerSet K ι
  let eSup : {J : BKSet P // SupIrred J} ≃o {I : LowerSet ι // SupIrred I} :=
    { toFun := fun J ↦ ⟨eL J.1, (eL.supIrred_iff (x := J.1)).mpr J.2⟩
      invFun := fun I ↦ ⟨eL.symm I.1, (eL.symm.supIrred_iff (x := I.1)).mpr I.2⟩
      left_inv := fun J ↦ by ext1; exact eL.left_inv J.1
      right_inv := fun I ↦ by ext1; exact eL.right_inv I.1
      map_rel_iff' := eL.map_rel_iff' }
  exact eSup.trans (supIrredLowerSetOrderIso ι)

end Section5_1

/-! ### 2. Remark 1.16: Antimatroid Structure from the Birkhoff Poset -/

section Remark1_16

open PaperLib

/-- **Remark 1.16 (poset-ideal antimatroid)**: for any finite poset `ι`, the family of lower-set
finsets `{S : Finset ι | IsLowerSet (S : Set ι)}` is an antimatroid on `Finset.univ`. -/
theorem lowerSetFinsets_isAntimatroid (ι : Type*) [PartialOrder ι] [Fintype ι] [DecidableEq ι] :
    Greedoid.IsAntimatroid (Finset.univ : Finset ι) {S : Finset ι | IsLowerSet (S : Set ι)} := by
  rw [Greedoid.isAntimatroid_iff]
  refine ⟨fun X _ ↦ Finset.subset_univ X, ?_, ?_, ?_, ?_⟩
  · simp [IsLowerSet]
  · simp [IsLowerSet]
  · intro X Y hX hY
    change IsLowerSet (((X ∪ Y : Finset ι) : Set ι))
    rw [Finset.coe_union]
    exact hX.union hY
  · intro X hX hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, _, hmax⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ X) x hx
    refine ⟨e, hmax.prop, ?_⟩
    intro b a hab hb
    rw [Finset.mem_coe, Finset.mem_erase] at hb ⊢
    exact ⟨fun hae ↦ hb.1 (hmax.eq_of_ge hb.2 (hae ▸ hab)), hX hab hb.2⟩

/-- Order isomorphism between `LowerSet ι` and the inclusion-ordered subtype of lower-set
finsets `{S : Finset ι | IsLowerSet (S : Set ι)}`. -/
noncomputable def lowerSetOrderIsoAntimatroid (ι : Type*) [PartialOrder ι] [Finite ι] :
    LowerSet ι ≃o ↥{S : Finset ι | IsLowerSet (S : Set ι)} where
  toFun I := ⟨(I : Set ι).toFinite.toFinset, by
    change IsLowerSet (((I : Set ι).toFinite.toFinset : Set ι))
    rw [Set.Finite.coe_toFinset]
    exact I.lower'⟩
  invFun S := ⟨(S.1 : Set ι), S.2⟩
  left_inv I := by
    ext x
    exact Set.Finite.mem_toFinset _
  right_inv S := by
    ext x
    exact Set.Finite.mem_toFinset _
  map_rel_iff' {I₁ I₂} := by
    change (I₁ : Set ι).toFinite.toFinset ⊆ (I₂ : Set ι).toFinite.toFinset ↔
      (I₁ : Set ι) ⊆ (I₂ : Set ι)
    rw [← Finset.coe_subset, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]

@[simp, norm_cast] lemma coe_lowerSetOrderIsoAntimatroid_apply (ι : Type*) [PartialOrder ι]
    [Finite ι] (I : LowerSet ι) :
    ((lowerSetOrderIsoAntimatroid ι I : ↥{S : Finset ι | IsLowerSet (S : Set ι)}) : Set ι) =
      (I : Set ι) :=
  Set.Finite.coe_toFinset _

@[simp] lemma lowerSetOrderIsoAntimatroid_symm_apply (ι : Type*) [PartialOrder ι] [Finite ι]
    (S : ↥{S : Finset ι | IsLowerSet (S : Set ι)}) :
    ((lowerSetOrderIsoAntimatroid ι).symm S : Set ι) = (S.1 : Set ι) := by
  simp [lowerSetOrderIsoAntimatroid]

/-- **Remark 1.16 (order isomorphism to the Birkhoff antimatroid)**: for any independent
polymatroid `P`, `BKSet P` is order-isomorphic to the antimatroid of lower-set finsets of its
Birkhoff poset `{K : BKSet P // SupIrred K}`. -/
noncomputable def IsIndep.bkSetOrderIsoAntimatroid {α : Type*} (P : Polymatroid α) [IsIndep P] :
    BKSet P ≃o ↥{S : Finset {K : BKSet P // SupIrred K} |
      IsLowerSet (S : Set {K : BKSet P // SupIrred K})} :=
  (BKSet.birkhoffOrderIso P).trans (lowerSetOrderIsoAntimatroid {K : BKSet P // SupIrred K})

/-- **Remark 1.16 (antimatroid structure on the Birkhoff poset)**: for any independent
polymatroid `P`, the lower-set finsets of its Birkhoff poset `{K : BKSet P // SupIrred K}` form
an antimatroid on `Finset.univ` whose feasible-set lattice is order-isomorphic to `BKSet P`. -/
theorem IsIndep.birkhoffPoset_isAntimatroid {α : Type*} (P : Polymatroid α) [IsIndep P] :
    let _ := Classical.decEq {K : BKSet P // SupIrred K}
    let _ := Fintype.ofFinite {K : BKSet P // SupIrred K}
    Greedoid.IsAntimatroid (Finset.univ : Finset {K : BKSet P // SupIrred K})
        {S : Finset {K : BKSet P // SupIrred K} |
          IsLowerSet (S : Set {K : BKSet P // SupIrred K})} ∧
      Nonempty (BKSet P ≃o ↥{S : Finset {K : BKSet P // SupIrred K} |
        IsLowerSet (S : Set {K : BKSet P // SupIrred K})}) := by
  let _ := Classical.decEq {K : BKSet P // SupIrred K}
  let _ := Fintype.ofFinite {K : BKSet P // SupIrred K}
  exact ⟨lowerSetFinsets_isAntimatroid _, ⟨IsIndep.bkSetOrderIsoAntimatroid P⟩⟩

/-- **Remark 1.16 (antimatroid order isomorphism on a basis)**: for any basis `B` of
`P.inducedMatroid`, `BKSet (P.restrict B)` is order-isomorphic to the antimatroid of lower-set
finsets of `{K : BKSet (P.restrict B) // SupIrred K}`. -/
noncomputable def isBaseBKSetOrderIsoAntimatroid {α : Type*} {P : Polymatroid α} {B : Set α}
    (hB : P.inducedMatroid.IsBase B) :
    let _ : IsIndep (P.restrict B) := isIndep_restrict_of_isBase hB
    BKSet (P.restrict B) ≃o ↥{S : Finset {K : BKSet (P.restrict B) // SupIrred K} |
      IsLowerSet (S : Set {K : BKSet (P.restrict B) // SupIrred K})} :=
  let _ : IsIndep (P.restrict B) := isIndep_restrict_of_isBase hB
  IsIndep.bkSetOrderIsoAntimatroid (P.restrict B)

/-- **Remark 1.16 (antimatroid structure on each basis of `P.inducedMatroid`)**: for any basis
`B` of `P.inducedMatroid`, the lower-set finsets of `{K : BKSet (P.restrict B) // SupIrred K}`
form an antimatroid on `Finset.univ` whose feasible-set lattice is order-isomorphic to
`BKSet (P.restrict B)`. -/
theorem isBase_birkhoffPoset_isAntimatroid {α : Type*} {P : Polymatroid α} {B : Set α}
    (hB : P.inducedMatroid.IsBase B) :
    let _ : IsIndep (P.restrict B) := isIndep_restrict_of_isBase hB
    let _ := Classical.decEq {K : BKSet (P.restrict B) // SupIrred K}
    let _ := Fintype.ofFinite {K : BKSet (P.restrict B) // SupIrred K}
    Greedoid.IsAntimatroid (Finset.univ : Finset {K : BKSet (P.restrict B) // SupIrred K})
        {S : Finset {K : BKSet (P.restrict B) // SupIrred K} |
          IsLowerSet (S : Set {K : BKSet (P.restrict B) // SupIrred K})} ∧
      Nonempty (BKSet (P.restrict B) ≃o
        ↥{S : Finset {K : BKSet (P.restrict B) // SupIrred K} |
          IsLowerSet (S : Set {K : BKSet (P.restrict B) // SupIrred K})}) :=
  let _ : IsIndep (P.restrict B) := isIndep_restrict_of_isBase hB
  IsIndep.birkhoffPoset_isAntimatroid (P.restrict B)

end Remark1_16

end

end Papers.arxiv_2509_02963
