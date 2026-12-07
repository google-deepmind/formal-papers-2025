/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew S. Scott, "Bilateral facial
   reduction: qualification-free subdifferential calculus and exact duality", arXiv:2510.12244
   (v5), https://arxiv.org/abs/2510.12244v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12244.LocalFaceLattice
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Minimal Supporting Subspaces and Nested Normals of Differences

Formalization of Sections 6.2 and 6.3 of `arXiv:2510.12244v5` together with Corollary 4.2:

1. Closure of supporting subspaces under finite intersections (`supportingSubspacesAt_inter`).
2. Existence and uniqueness of the generated supporting subspace `H_C(S)`
   (`isGeneratedSupportingSubspace_generatedSupportingSubspace`,
   `isGeneratedSupportingSubspace_unique`).
3. Mutual duality between `F_C(S)` and `H_C(S)`
   (`generatedFace_eq_inter_generatedSupportingSubspace`,
   `generatedSupportingSubspace_eq_span_sub`), and reformulation `T(C, D) = H_{C - D}(0)`
   (`jointSupportingSubspace_eq_generatedSupportingSubspace`).
4. Characterization of `H_C(S)` as the unique supporting subspace with trivial nested normal cone
   (`nestedNormalCone_generatedSupportingSubspace_eq_zero`,
   `eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero`).
5. Two-dimensional parabolic/indicator example illustrating why `ℱ(C; S) ∩ ℱ(D; S) ⊆ ℱ(C - D; 0)`
   can fail without synchronized nested normals (`example_mismatched_nested_normals`,
   `example_mismatched_nested_normals_synchronized`).
6. Normal cone of a Minkowski difference at `0` (`normalCone_sub_zero_eq`), inductive
   decomposition of supporting subspaces of `C - D` (`mem_supportingSubspacesAt_sub_zero_decomp`),
   synchronized nested-normal path characterization
   (`mem_supportingSubspacesAt_sub_zero_iff_exists_sync_chain`), and containment
   `(C ∩ D) - (C ∩ D) ⊆ T(C, D)` (`sub_inter_subset_jointSupportingSubspace`).

## Source correspondence

Read against `Longform_calculus_of_sub-differentials_output.tex`
(`arXiv:2510.12244v5`):

* Corollary `\label{loc:containment_of_the_intersection_in_the_joint_supporting_subspace.statement}`
  (lines 262–268 & 1220–1228): `sub_inter_subset_jointSupportingSubspace`.
* Section 6.2 (Minimal supporting subspace, lines 1007–1104):
  - Supporting subspaces closed under intersections: `supportingSubspacesAt_inter`.
  - Existence and uniqueness of `H_C(S)`:
    `isGeneratedSupportingSubspace_generatedSupportingSubspace`,
    `isGeneratedSupportingSubspace_unique`.
  - Relation between `F_C(S)` and `H_C(S)`:
    `generatedFace_eq_inter_generatedSupportingSubspace`,
    `generatedSupportingSubspace_eq_span_sub`.
  - Reformulated joint supporting subspace:
    `jointSupportingSubspace_eq_generatedSupportingSubspace`.
  - Characterization of `H_C(S)` via trivial nested normals:
    `nestedNormalCone_generatedSupportingSubspace_eq_zero`,
    `eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero`.
* Section 6.3 (Nested normals of a difference of sets, lines 1105–1228):
  - `\label{loc:example_mismatched_nested_normals.statement}`:
    `mismatchH`, `mismatchC`, `mismatchDNeg`, `mismatchDPos`,
    `example_mismatched_nested_normals`,
    `example_mismatched_nested_normals_synchronized`.
  - `\label{loc:normal_cone_of_the_difference_of_convex_sets.statement}`: `normalCone_sub_zero_eq`.
  - `\label{loc:decomposition_of_supporting_subspaces_of_differences.statement}`:
    `mem_supportingSubspacesAt_sub_zero_decomp`.
  - `\label{loc:characterization_of_the_faces_of_differences_of_convex_sets.statement}`:
    `mem_supportingSubspacesAt_sub_zero_iff_exists_sync_chain`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_12244

/-! ### Minimal supporting subspaces -/

section MinimalSupporting

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper: when `S - S ⊆ U` and `s₀ ∈ S`, `(U : Set E) + S` equals
`(AffineSubspace.mk' s₀ U : Set E)`. -/
private theorem submodule_add_set_eq_mk' {U : Submodule ℝ E} {S : Set E}
    (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U) {s₀ : E} (hs₀ : s₀ ∈ S) :
    (U : Set E) + S = (AffineSubspace.mk' s₀ U : Set E) := by
  ext x
  simp only [Set.mem_add, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  refine ⟨?_, fun hx ↦ ⟨x - s₀, hx, s₀, hs₀, sub_add_cancel x s₀⟩⟩
  rintro ⟨u, hu, s, hs, rfl⟩
  have heq : u + s - s₀ = u + (s - s₀) := by abel
  rw [heq]
  exact U.add_mem hu (hSU s hs s₀ hs₀)

/-- Helper: `Submodule.span ℝ (F - F)` belongs to `supportingSubspacesAt C S` whenever `F` is a
convex face of `C` containing `S`. -/
private theorem span_sub_mem_supportingSubspacesAt_of_isConvexFace
    {C S F : Set E} (hC : Convex ℝ C) (hF : Set.IsConvexFace C F) (hSF : S ⊆ F) :
    Submodule.span ℝ (F - F) ∈ supportingSubspacesAt C S := by
  rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff]
  refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ Submodule.subset_span (Set.sub_mem_sub (hSF hs₁) (hSF hs₂)),
    fun s hs ↦ ?_⟩
  have hsF : s ∈ F := hSF hs
  have hmk_eq : AffineSubspace.mk' s (Submodule.span ℝ (F - F)) = affineSpan ℝ F := by
    apply AffineSubspace.ext_of_direction_eq
    · rw [AffineSubspace.direction_mk', direction_affineSpan, vectorSpan_def]
      congr 1
    · exact ⟨s, AffineSubspace.self_mem_mk' s _, subset_affineSpan ℝ F hsF⟩
  rw [isAffineSupportingSubspace_iff, hmk_eq]
  have hface_prop := (isConvexFace_iff_affineSpan_inter_and_convex_sdiff hC hF.subset).mp hF
  have hsdiff : C \ (affineSpan ℝ F : Set E) = C \ F := by
    ext x
    simp only [mem_sdiff]
    refine ⟨fun hx ↦ ⟨hx.1, fun hxF ↦ hx.2 (subset_affineSpan ℝ F hxF)⟩,
      fun hx ↦ ⟨hx.1, fun hxaff ↦ hx.2 (hface_prop.1 ▸ ⟨hxaff, hx.1⟩)⟩⟩
  rw [hsdiff]
  exact hface_prop.2

/-- Supporting subspaces of a convex set `C` at `S` are closed under binary intersections. -/
theorem supportingSubspacesAt_inter
    {C S : Set E} (hC : Convex ℝ C)
    {U V : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt C S)
    (hV : V ∈ supportingSubspacesAt C S) :
    U ⊓ V ∈ supportingSubspacesAt C S := by
  rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff] at hU hV ⊢
  refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ ⟨hU.1 s₁ hs₁ s₂ hs₂, hV.1 s₁ hs₁ s₂ hs₂⟩, fun s hs ↦ ?_⟩
  rw [isAffineSupportingSubspace_iff_inter_isConvexFace hC]
  have hFU : Set.IsConvexFace C ((AffineSubspace.mk' s U : Set E) ∩ C) :=
    (isAffineSupportingSubspace_iff_inter_isConvexFace hC _).mp (hU.2 s hs)
  have hFV : Set.IsConvexFace C ((AffineSubspace.mk' s V : Set E) ∩ C) :=
    (isAffineSupportingSubspace_iff_inter_isConvexFace hC _).mp (hV.2 s hs)
  have hinter : ((AffineSubspace.mk' s (U ⊓ V) : Set E) ∩ C) =
      ((AffineSubspace.mk' s U : Set E) ∩ C) ∩ ((AffineSubspace.mk' s V : Set E) ∩ C) := by
    ext x
    simp only [mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_inf]
    tauto
  rw [hinter]
  exact hFU.inter hFV

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In finite dimensions, `generatedSupportingSubspace C S` is a generated supporting subspace of
`C` at `S`. -/
theorem isGeneratedSupportingSubspace_generatedSupportingSubspace
    {C S : Set E} (hC : Convex ℝ C) :
    IsGeneratedSupportingSubspace C S (generatedSupportingSubspace C S) := by
  let D : Set ℕ := (fun U : Submodule ℝ E ↦ Module.finrank ℝ U) '' supportingSubspacesAt C S
  have hD_ne : D.Nonempty :=
    ⟨Module.finrank ℝ (⊤ : Submodule ℝ E), ⊤, top_mem_supportingSubspacesAt C S, rfl⟩
  have hsInf_mem : sInf D ∈ D := Nat.sInf_mem hD_ne
  dsimp only [D] at hsInf_mem
  rw [Set.mem_image] at hsInf_mem
  obtain ⟨H₀, hH₀_mem, hH₀_rk⟩ := hsInf_mem
  have hH₀_min : ∀ U ∈ supportingSubspacesAt C S, H₀ ≤ U := by
    intro U hU
    have hinf_mem : H₀ ⊓ U ∈ supportingSubspacesAt C S :=
      supportingSubspacesAt_inter hC hH₀_mem hU
    have hrk_le : Module.finrank ℝ H₀ ≤ Module.finrank ℝ (↥(H₀ ⊓ U)) := by
      rw [hH₀_rk]
      exact Nat.sInf_le ⟨H₀ ⊓ U, hinf_mem, rfl⟩
    have hrk_ge : Module.finrank ℝ (↥(H₀ ⊓ U)) ≤ Module.finrank ℝ H₀ :=
      Submodule.finrank_mono inf_le_left
    have heq : H₀ ⊓ U = H₀ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (le_antisymm hrk_ge hrk_le)
    exact inf_eq_left.mp heq
  have hsInf_eq : generatedSupportingSubspace C S = H₀ := by
    rw [generatedSupportingSubspace_def]
    exact le_antisymm (sInf_le hH₀_mem) (le_sInf hH₀_min)
  rw [hsInf_eq]
  exact isGeneratedSupportingSubspace_iff.mpr ⟨hH₀_mem, hH₀_min⟩

/-- Uniqueness of the generated supporting subspace. -/
theorem isGeneratedSupportingSubspace_unique
    {C S : Set E} (hC : Convex ℝ C) :
    ∀ H : Submodule ℝ E, IsGeneratedSupportingSubspace C S H →
      H = generatedSupportingSubspace C S := by
  intro H hH
  have hgen := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)
  have hH' := isGeneratedSupportingSubspace_iff.mp hH
  exact le_antisymm (hH'.2 _ hgen.1) (hgen.2 _ hH'.1)

/-- The generated face equals the intersection of `C` with the affine translate of the generated
supporting subspace along `S`. -/
theorem generatedFace_eq_inter_generatedSupportingSubspace
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C) :
    generatedFace C S = C ∩ ((generatedSupportingSubspace C S : Set E) + S) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let H := generatedSupportingSubspace C S
  have hH := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)
  have hHS : (H : Set E) + S = (AffineSubspace.mk' s₀ H : Set E) :=
    submodule_add_set_eq_mk'
      (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hH.1)).1 hs₀
  have hF₀_face : Set.IsConvexFace C (C ∩ ((H : Set E) + S)) := by
    rw [hHS, inter_comm]
    exact (isAffineSupportingSubspace_iff_inter_isConvexFace hC _).mp
      ((isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hH.1)).2 s₀ hs₀)
  have hS_F₀ : S ⊆ C ∩ ((H : Set E) + S) := fun s hs ↦
    ⟨hSC hs, ⟨0, H.zero_mem, s, hs, zero_add s⟩⟩
  have hle₁ : generatedFace C S ⊆ C ∩ ((H : Set E) + S) :=
    generatedFace_subset hF₀_face hS_F₀
  let F := generatedFace C S
  have hF_face : Set.IsConvexFace C F := isConvexFace_generatedFace hC hSC
  have hSF : S ⊆ F := subset_generatedFace C S
  let U := Submodule.span ℝ (F - F)
  have hU_mem : U ∈ supportingSubspacesAt C S :=
    span_sub_mem_supportingSubspacesAt_of_isConvexFace hC hF_face hSF
  have hHU : H ≤ U := hH.2 U hU_mem
  have hs₀F : s₀ ∈ F := hSF hs₀
  have hmkU : AffineSubspace.mk' s₀ U = affineSpan ℝ F := by
    apply AffineSubspace.ext_of_direction_eq
    · rw [AffineSubspace.direction_mk', direction_affineSpan, vectorSpan_def]
      congr 1
    · exact ⟨s₀, AffineSubspace.self_mem_mk' s₀ _, subset_affineSpan ℝ F hs₀F⟩
  have hUS : (U : Set E) + S = (affineSpan ℝ F : Set E) := by
    rw [submodule_add_set_eq_mk'
      (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hU_mem)).1 hs₀, hmkU]
  have haff_inter : (affineSpan ℝ F : Set E) ∩ C = F :=
    ((isConvexFace_iff_affineSpan_inter_and_convex_sdiff hC hF_face.subset).mp hF_face).1
  have hle₂ : C ∩ ((H : Set E) + S) ⊆ F := by
    intro x ⟨hxC, hxHS⟩
    have hxUS : x ∈ (U : Set E) + S := by
      obtain ⟨h, hh, s, hs, rfl⟩ := hxHS
      exact ⟨h, hHU hh, s, hs, rfl⟩
    rw [hUS] at hxUS
    exact haff_inter ▸ ⟨hxUS, hxC⟩
  exact Subset.antisymm hle₁ hle₂

/-- The generated supporting subspace equals the linear span of differences of elements in the
generated face. -/
theorem generatedSupportingSubspace_eq_span_sub
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C) :
    generatedSupportingSubspace C S = Submodule.span ℝ (generatedFace C S - generatedFace C S) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let H := generatedSupportingSubspace C S
  let F := generatedFace C S
  have hH := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)
  have hF_face : Set.IsConvexFace C F := isConvexFace_generatedFace hC hSC
  have hU_mem : Submodule.span ℝ (F - F) ∈ supportingSubspacesAt C S :=
    span_sub_mem_supportingSubspacesAt_of_isConvexFace hC hF_face (subset_generatedFace C S)
  have hle₁ : H ≤ Submodule.span ℝ (F - F) := hH.2 _ hU_mem
  have hF_eq := generatedFace_eq_inter_generatedSupportingSubspace hC ⟨s₀, hs₀⟩ hSC
  have hHS : (H : Set E) + S = (AffineSubspace.mk' s₀ H : Set E) :=
    submodule_add_set_eq_mk'
      (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hH.1)).1 hs₀
  have hle₂ : Submodule.span ℝ (F - F) ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hxF, y, hyF, rfl⟩
    have hx_mk : x ∈ (AffineSubspace.mk' s₀ H : Set E) := by
      rw [← hHS]
      have hx' : x ∈ C ∩ ((H : Set E) + S) := hF_eq ▸ hxF
      exact hx'.2
    have hy_mk : y ∈ (AffineSubspace.mk' s₀ H : Set E) := by
      rw [← hHS]
      have hy' : y ∈ C ∩ ((H : Set E) + S) := hF_eq ▸ hyF
      exact hy'.2
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx_mk hy_mk
    have heq : x - y = (x - s₀) - (y - s₀) := by abel
    dsimp only
    rw [heq]
    exact H.sub_mem hx_mk hy_mk
  exact le_antisymm hle₁ hle₂

/-- Reformulation of the joint supporting subspace: `T(C, D) = H_{C - D}(0)`. -/
theorem jointSupportingSubspace_eq_generatedSupportingSubspace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    jointSupportingSubspace C D = generatedSupportingSubspace (C - D) {0} := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hCD
  have h0_sub : ({0} : Set E) ⊆ C - D :=
    singleton_subset_iff.mpr ⟨x₀, hx₀C, x₀, hx₀D, sub_self x₀⟩
  rw [jointSupportingSubspace_def,
    generatedSupportingSubspace_eq_span_sub (hC.sub hD) (singleton_nonempty 0) h0_sub]
  let F := generatedFace (C - D) {0}
  have h0F : (0 : E) ∈ F := subset_generatedFace (C - D) {0} rfl
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · intro x hxF
    exact ⟨x, hxF, 0, h0F, sub_zero x⟩
  · rintro _ ⟨x, hxF, y, hyF, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hxF) (Submodule.subset_span hyF)

end FiniteDimensional

end MinimalSupporting

/-! ### Characterization via nested normals -/

section NestedNormalCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generated supporting subspace `H_C(S)` has trivial nested normal cone `{0}`. -/
theorem nestedNormalCone_generatedSupportingSubspace_eq_zero
    {C S : Set E} (hC : Convex ℝ C) (hSC : S ⊆ C) :
    nestedNormalCone C S (generatedSupportingSubspace C S) = {0} := by
  let H := generatedSupportingSubspace C S
  have hH := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)
  ext v
  simp only [mem_nestedNormalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨hvH, hv_cone⟩ ↦ ?_, ?_⟩
  · by_contra hv0
    have hinf_mem : H ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ ∈ supportingSubspacesAt C S :=
      inf_orthogonal_mem_supportingSubspacesAt hC hSC
        (mem_nestedNormalCone_iff.mpr ⟨hvH, hv_cone⟩) hH.1 le_rfl
    have hle : H ≤ (Submodule.span ℝ ({v} : Set E))ᗮ :=
      le_trans (hH.2 _ hinf_mem) inf_le_right
    have hv_orth : inner ℝ v v = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hvH)
    exact hv0 (inner_self_eq_zero.mp hv_orth)
  · rintro rfl
    exact ⟨H.zero_mem, fun c _ s _ ↦ by simp⟩

/-- `H_C(S)` is the unique supporting subspace in `ℱ(C; S)` whose nested normal cone is `{0}`. -/
theorem eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C) :
    ∀ V ∈ supportingSubspacesAt C S,
      nestedNormalCone C S V = {0} → V = generatedSupportingSubspace C S := by
  intro V hV hcone
  let H := generatedSupportingSubspace C S
  have hH := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)
  have hHV : H ≤ V := hH.2 V hV
  by_contra hne
  have hlt : H < V := lt_of_le_of_ne hHV (Ne.symm hne)
  obtain ⟨W, _, hW0, _, hWstep⟩ := exists_nestedNormal_chain hC hSne hSC hH.1 hV hHV
  have hrk_lt : Module.finrank ℝ H < Module.finrank ℝ V := by
    by_contra hge
    push Not at hge
    exact hne (Submodule.eq_of_le_of_finrank_eq hHV
      (le_antisymm (Submodule.finrank_mono hHV) hge)).symm
  have hk_pos : 0 < Module.finrank ℝ V - Module.finrank ℝ H := Nat.sub_pos_of_lt hrk_lt
  obtain ⟨v, hv_cone, hv0, _⟩ := hWstep ⟨0, hk_pos⟩
  have hvV : v ∈ nestedNormalCone C S V := by
    have h0 : (⟨0, hk_pos⟩ : Fin (Module.finrank ℝ V - Module.finrank ℝ H)).castSucc = 0 := rfl
    rwa [h0, hW0] at hv_cone
  rw [hcone, mem_singleton_iff] at hvV
  exact hv0 hvV

end NestedNormalCharacterization

/-! ### Mismatched nested normals example -/

section MismatchedExample

/-- The quadratic function `h(x) = x ^ 2` used in the mismatched nested normals example. -/
def mismatchH (x : ℝ) : ℝ := x ^ 2

/-- Defining formula of `mismatchH`. -/
theorem mismatchH_def : mismatchH = fun x : ℝ ↦ x ^ 2 := by
  funext x
  dsimp only [mismatchH]

/-- Application formula for `mismatchH`. -/
@[simp, grind =] theorem mismatchH_apply (x : ℝ) : mismatchH x = x ^ 2 := by
  dsimp only [mismatchH]

/-- The epigraph `epi min(δ_{ℝ_-}, h)` in `ℝ²` (`WithLp 2 (ℝ × ℝ)`). -/
def mismatchC : Set (WithLp 2 (ℝ × ℝ)) :=
  {p | let q := WithLp.ofLp p; (q.1 ≤ 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.1 ^ 2 ≤ q.2)}

/-- Defining formula of `mismatchC`. -/
theorem mismatchC_def :
    mismatchC = {p : WithLp 2 (ℝ × ℝ) |
      let q := WithLp.ofLp p; (q.1 ≤ 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.1 ^ 2 ≤ q.2)} := by
  dsimp only [mismatchC]

/-- Membership characterization for `mismatchC`. -/
@[simp, grind =] theorem mem_mismatchC_iff {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ mismatchC ↔
      ((WithLp.ofLp p).1 ≤ 0 ∧ 0 ≤ (WithLp.ofLp p).2) ∨
        (0 ≤ (WithLp.ofLp p).1 ∧ (WithLp.ofLp p).1 ^ 2 ≤ (WithLp.ofLp p).2) := by
  dsimp only [mismatchC, mem_ofPred_eq]; exact Iff.rfl

/-- The hypograph `hypo max(-δ_{ℝ_-}, -h)` in `ℝ²` (`WithLp 2 (ℝ × ℝ)`). -/
def mismatchDNeg : Set (WithLp 2 (ℝ × ℝ)) :=
  {p | let q := WithLp.ofLp p; (q.1 ≤ 0 ∧ q.2 ≤ 0) ∨ (0 ≤ q.1 ∧ q.2 ≤ -q.1 ^ 2)}

/-- Defining formula of `mismatchDNeg`. -/
theorem mismatchDNeg_def :
    mismatchDNeg = {p : WithLp 2 (ℝ × ℝ) |
      let q := WithLp.ofLp p; (q.1 ≤ 0 ∧ q.2 ≤ 0) ∨ (0 ≤ q.1 ∧ q.2 ≤ -q.1 ^ 2)} := by
  dsimp only [mismatchDNeg]

/-- Membership characterization for `mismatchDNeg`. -/
@[simp, grind =] theorem mem_mismatchDNeg_iff {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ mismatchDNeg ↔
      ((WithLp.ofLp p).1 ≤ 0 ∧ (WithLp.ofLp p).2 ≤ 0) ∨
        (0 ≤ (WithLp.ofLp p).1 ∧ (WithLp.ofLp p).2 ≤ -(WithLp.ofLp p).1 ^ 2) := by
  dsimp only [mismatchDNeg, mem_ofPred_eq]; exact Iff.rfl

/-- The modified hypograph `hypo max(-δ_{ℝ_+}, -h)` in `ℝ²` (`WithLp 2 (ℝ × ℝ)`). -/
def mismatchDPos : Set (WithLp 2 (ℝ × ℝ)) :=
  {p | let q := WithLp.ofLp p; (0 ≤ q.1 ∧ q.2 ≤ 0) ∨ (q.1 ≤ 0 ∧ q.2 ≤ -q.1 ^ 2)}

/-- Defining formula of `mismatchDPos`. -/
theorem mismatchDPos_def :
    mismatchDPos = {p : WithLp 2 (ℝ × ℝ) |
      let q := WithLp.ofLp p; (0 ≤ q.1 ∧ q.2 ≤ 0) ∨ (q.1 ≤ 0 ∧ q.2 ≤ -q.1 ^ 2)} := by
  dsimp only [mismatchDPos]

/-- Membership characterization for `mismatchDPos`. -/
@[simp, grind =] theorem mem_mismatchDPos_iff {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ mismatchDPos ↔
      (0 ≤ (WithLp.ofLp p).1 ∧ (WithLp.ofLp p).2 ≤ 0) ∨
        ((WithLp.ofLp p).1 ≤ 0 ∧ (WithLp.ofLp p).2 ≤ -(WithLp.ofLp p).1 ^ 2) := by
  dsimp only [mismatchDPos, mem_ofPred_eq]; exact Iff.rfl

private theorem lp2_ext {p q : WithLp 2 (ℝ × ℝ)}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private theorem mk'_zero_bot_eq_lp2 :
    (AffineSubspace.mk' (0 : WithLp 2 (ℝ × ℝ))
      (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) : Set (WithLp 2 (ℝ × ℝ))) = {0} := by
  ext x
  simp

private theorem affineSpan_zero_eq_lp2 :
    (affineSpan ℝ ({(0 : WithLp 2 (ℝ × ℝ))} : Set (WithLp 2 (ℝ × ℝ))) :
      Set (WithLp 2 (ℝ × ℝ))) = {0} := by
  have hle : affineSpan ℝ ({(0 : WithLp 2 (ℝ × ℝ))} : Set (WithLp 2 (ℝ × ℝ))) ≤
      AffineSubspace.mk' (0 : WithLp 2 (ℝ × ℝ)) (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) :=
    affineSpan_le.mpr (by simp)
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_affineSpan ℝ _)
  have hx' : x ∈ (AffineSubspace.mk' (0 : WithLp 2 (ℝ × ℝ))
      (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) : Set (WithLp 2 (ℝ × ℝ))) := hle hx
  rwa [mk'_zero_bot_eq_lp2] at hx'

private theorem mem_mismatchC_iff_alt {p : WithLp 2 (ℝ × ℝ)} :
    p ∈ mismatchC ↔ 0 ≤ (WithLp.ofLp p).2 ∧
      (0 ≤ (WithLp.ofLp p).1 → (WithLp.ofLp p).1 ^ 2 ≤ (WithLp.ofLp p).2) := by
  rw [mem_mismatchC_iff]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hy, fun hx0 ↦ by
        have hx_eq : (WithLp.ofLp p).1 = 0 := le_antisymm hx hx0
        rw [hx_eq]
        norm_num
        exact hy⟩
    · exact ⟨le_trans (sq_nonneg _) hy, fun _ ↦ hy⟩
  · rintro ⟨hy, hsq⟩
    rcases le_total (WithLp.ofLp p).1 0 with hx | hx
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hsq hx⟩

private theorem convex_mismatchC : Convex ℝ mismatchC := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  obtain ⟨hy₁, hsq₁⟩ := mem_mismatchC_iff_alt.mp hp₁
  obtain ⟨hy₂, hsq₂⟩ := mem_mismatchC_iff_alt.mp hp₂
  rw [mem_mismatchC_iff_alt]
  have hy : 0 ≤ (WithLp.ofLp (a • p₁ + b • p₂)).2 := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith
  refine ⟨hy, fun hx ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at hx ⊢
  let x₁ := (WithLp.ofLp p₁).1
  let x₂ := (WithLp.ofLp p₂).1
  let y₁ := (WithLp.ofLp p₁).2
  let y₂ := (WithLp.ofLp p₂).2
  let u₁ := max x₁ 0
  let u₂ := max x₂ 0
  have hu₁_nonneg : 0 ≤ u₁ := le_max_right _ _
  have hu₂_nonneg : 0 ≤ u₂ := le_max_right _ _
  have hu₁_sq : u₁ ^ 2 ≤ y₁ := by
    dsimp [u₁]
    rcases le_total x₁ 0 with h | h
    · rw [max_eq_right h]; norm_num; exact hy₁
    · rw [max_eq_left h]; exact hsq₁ h
  have hu₂_sq : u₂ ^ 2 ≤ y₂ := by
    dsimp [u₂]
    rcases le_total x₂ 0 with h | h
    · rw [max_eq_right h]; norm_num; exact hy₂
    · rw [max_eq_left h]; exact hsq₂ h
  have hle_u : a * x₁ + b * x₂ ≤ a * u₁ + b * u₂ := by
    have h1 : x₁ ≤ u₁ := le_max_left _ _
    have h2 : x₂ ≤ u₂ := le_max_left _ _
    nlinarith
  have hsq_le : (a * x₁ + b * x₂) ^ 2 ≤ (a * u₁ + b * u₂) ^ 2 := by
    nlinarith
  have hquad : (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
    have hid : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
      calc
        a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2
            = (a + b) * (a * u₁ ^ 2 + b * u₂ ^ 2) - (a * u₁ + b * u₂) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u₁ - u₂) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u₁ - u₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  nlinarith

private def flipSndLp2 : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun p := WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)
  map_add' p q := lp2_ext (by simp) (by
    simp only [WithLp.ofLp_add, Prod.snd_add]; ring)
  map_smul' r p := lp2_ext (by simp) (by simp)

private theorem flipSndLp2_apply (p : WithLp 2 (ℝ × ℝ)) :
    flipSndLp2 p = WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2) := rfl

private theorem flipSndLp2_injective : Function.Injective flipSndLp2 := by
  intro p q h
  have h1 := congrArg (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).1) h
  have h2 := congrArg (fun x : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp x).2) h
  simp only [flipSndLp2_apply] at h1 h2
  exact lp2_ext h1 (by linarith)

private theorem mismatchDNeg_eq_preimage : mismatchDNeg = flipSndLp2 ⁻¹' mismatchC := by
  ext p
  simp only [mem_mismatchDNeg_iff, mem_preimage, mem_mismatchC_iff, flipSndLp2_apply]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl ⟨hx, neg_nonneg.mpr hy⟩
    · exact Or.inr ⟨hx, by linarith⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl ⟨hx, by linarith⟩
    · exact Or.inr ⟨hx, by linarith⟩

private theorem mismatchDPos_eq_preimage :
    mismatchDPos = (-LinearMap.id : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)) ⁻¹' mismatchC := by
  ext p
  simp only [mem_mismatchDPos_iff, mem_preimage, mem_mismatchC_iff, LinearMap.neg_apply,
    LinearMap.id_apply, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl ⟨neg_nonpos.mpr hx, neg_nonneg.mpr hy⟩
    · exact Or.inr ⟨neg_nonneg.mpr hx, by ring_nf at hy ⊢; linarith⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by ring_nf at hy ⊢; linarith⟩

private theorem convex_mismatchDNeg : Convex ℝ mismatchDNeg := by
  rw [mismatchDNeg_eq_preimage]
  exact convex_mismatchC.linear_preimage flipSndLp2

private theorem convex_mismatchDPos : Convex ℝ mismatchDPos := by
  rw [mismatchDPos_eq_preimage]
  exact convex_mismatchC.linear_preimage (-LinearMap.id)

private theorem isConvexFace_zero_of_nonneg_snd {K : Set (WithLp 2 (ℝ × ℝ))}
    (hK : Convex ℝ K) (h0K : (0 : WithLp 2 (ℝ × ℝ)) ∈ K)
    (hy_nonneg : ∀ p ∈ K, 0 ≤ (WithLp.ofLp p).2)
    (hx_nonpos : ∀ p ∈ K, (WithLp.ofLp p).2 = 0 → (WithLp.ofLp p).1 ≤ 0) :
    Set.IsConvexFace K {0} := by
  have h0_sub : ({0} : Set (WithLp 2 (ℝ × ℝ))) ⊆ K := singleton_subset_iff.mpr h0K
  rw [isConvexFace_iff_affineSpan_inter_and_convex_sdiff hK h0_sub]
  refine ⟨?_, ?_⟩
  · rw [affineSpan_zero_eq_lp2]
    exact inter_eq_left.mpr h0_sub
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨hK hp₁.1 hp₂.1 ha hb hab, fun h0 ↦ ?_⟩
    have hy₁ := hy_nonneg p₁ hp₁.1
    have hy₂ := hy_nonneg p₂ hp₂.1
    have hx0 : a * (WithLp.ofLp p₁).1 + b * (WithLp.ofLp p₂).1 = 0 := by
      have := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) h0
      simpa using this
    have hy0 : a * (WithLp.ofLp p₁).2 + b * (WithLp.ofLp p₂).2 = 0 := by
      have := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).2) h0
      simpa using this
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab
      simp only [zero_smul, zero_add, one_smul] at h0
      exact hp₂.2 h0
    · by_cases hb0 : b = 0
      · subst hb0; simp only [add_zero] at hab; subst hab
        simp only [zero_smul, add_zero, one_smul] at h0
        exact hp₁.2 h0
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hy₁_zero : (WithLp.ofLp p₁).2 = 0 := by nlinarith
        have hy₂_zero : (WithLp.ofLp p₂).2 = 0 := by nlinarith
        have hx₁_nonpos : (WithLp.ofLp p₁).1 ≤ 0 := hx_nonpos p₁ hp₁.1 hy₁_zero
        have hx₂_nonpos : (WithLp.ofLp p₂).1 ≤ 0 := hx_nonpos p₂ hp₂.1 hy₂_zero
        have hx₁_zero : (WithLp.ofLp p₁).1 = 0 := by nlinarith
        apply hp₁.2
        exact lp2_ext (by simpa using hx₁_zero) (by simpa using hy₁_zero)

private theorem isConvexFace_zero_linear_preimage
    {K : Set (WithLp 2 (ℝ × ℝ))} (hK : Convex ℝ K)
    (f : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ))
    (hf_inj : Function.Injective f) (hF : Set.IsConvexFace K {0}) :
    Set.IsConvexFace (f ⁻¹' K) {0} := by
  have h0_sub : ({0} : Set (WithLp 2 (ℝ × ℝ))) ⊆ f ⁻¹' K := by
    rw [singleton_subset_iff, mem_preimage, map_zero]
    exact hF.subset rfl
  have hsdiff_K : Convex ℝ (K \ {0}) :=
    ((isConvexFace_iff_affineSpan_inter_and_convex_sdiff hK hF.subset).mp hF).2
  have hsdiff_pre : (f ⁻¹' K) \ {0} = f ⁻¹' (K \ {0}) := by
    ext x
    simp only [mem_sdiff, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hxK, hx0⟩ ↦ ⟨hxK, fun hfx ↦ hx0 (hf_inj (hfx.trans (map_zero f).symm))⟩,
      fun ⟨hxK, hfx0⟩ ↦ ⟨hxK, fun hx0 ↦ hfx0 (hx0 ▸ map_zero f)⟩⟩
  rw [isConvexFace_iff_affineSpan_inter_and_convex_sdiff (hK.linear_preimage f) h0_sub]
  refine ⟨?_, ?_⟩
  · rw [affineSpan_zero_eq_lp2]
    exact inter_eq_left.mpr h0_sub
  · rw [hsdiff_pre]
    exact hsdiff_K.linear_preimage f

private theorem isConvexFace_mismatchC_zero : Set.IsConvexFace mismatchC {0} := by
  refine isConvexFace_zero_of_nonneg_snd convex_mismatchC
    (mem_mismatchC_iff.mpr (Or.inl ⟨le_rfl, le_rfl⟩))
    (fun p hp ↦ (mem_mismatchC_iff_alt.mp hp).1) (fun p hp hy0 ↦ ?_)
  have hsq := (mem_mismatchC_iff_alt.mp hp).2
  by_contra hgt; push Not at hgt
  have := hsq hgt.le
  nlinarith

private theorem isConvexFace_mismatchDNeg_zero : Set.IsConvexFace mismatchDNeg {0} := by
  rw [mismatchDNeg_eq_preimage]
  exact isConvexFace_zero_linear_preimage convex_mismatchC flipSndLp2 flipSndLp2_injective
    isConvexFace_mismatchC_zero

private theorem isConvexFace_mismatchDPos_zero : Set.IsConvexFace mismatchDPos {0} := by
  rw [mismatchDPos_eq_preimage]
  exact isConvexFace_zero_linear_preimage convex_mismatchC (-LinearMap.id) neg_injective
    isConvexFace_mismatchC_zero

private theorem mismatchC_sub_mismatchDPos_mem_prop {w : WithLp 2 (ℝ × ℝ)}
    (hw : w ∈ mismatchC - mismatchDPos) :
    0 ≤ (WithLp.ofLp w).2 ∧ ((WithLp.ofLp w).2 = 0 → (WithLp.ofLp w).1 ≤ 0) := by
  obtain ⟨c, hc, d, hd, rfl⟩ := hw
  obtain ⟨hc2, hcsq⟩ := mem_mismatchC_iff_alt.mp hc
  have hd2 : (WithLp.ofLp d).2 ≤ 0 := by
    rcases mem_mismatchDPos_iff.mp hd with h | h <;> linarith [sq_nonneg (WithLp.ofLp d).1]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  refine ⟨by linarith, fun hy0 ↦ ?_⟩
  have hc2_zero : (WithLp.ofLp c).2 = 0 := by linarith
  have hd2_zero : (WithLp.ofLp d).2 = 0 := by linarith
  have hc1_nonpos : (WithLp.ofLp c).1 ≤ 0 := by
    by_contra hgt; push Not at hgt
    have := hcsq hgt.le
    nlinarith
  have hd1_nonneg : 0 ≤ (WithLp.ofLp d).1 := by
    rcases mem_mismatchDPos_iff.mp hd with h | ⟨_, hsq⟩
    · exact h.1
    · by_contra hlt; push Not at hlt; nlinarith
  linarith

/-- Mismatched nested normals example (`\label{loc:example_mismatched_nested_normals.statement}`,
lines 1112–1118): for `C = epi min(δ_{ℝ_-}, h)` and `D = hypo max(-δ_{ℝ_-}, -h)`, `{0}` is a
convex face of both `C` and `D`, yet `C - D = ℝ × ℝ_+` and `{0} ∉ ℱ(C - D; 0)`. -/
theorem example_mismatched_nested_normals :
    Convex ℝ mismatchC ∧
      Convex ℝ mismatchDNeg ∧
      Set.IsConvexFace mismatchC {0} ∧
      Set.IsConvexFace mismatchDNeg {0} ∧
      mismatchC - mismatchDNeg = {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} ∧
      (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) ∉
        supportingSubspacesAt (mismatchC - mismatchDNeg) {0} := by
  have hdiff : mismatchC - mismatchDNeg = {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} := by
    ext p
    simp only [Set.mem_sub, mem_ofPred_eq]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨c, hc, d, hd, rfl⟩
      have hc2 : 0 ≤ (WithLp.ofLp c).2 := (mem_mismatchC_iff_alt.mp hc).1
      have hd2 : (WithLp.ofLp d).2 ≤ 0 := by
        rcases mem_mismatchDNeg_iff.mp hd with h | h <;> linarith [sq_nonneg (WithLp.ofLp d).1]
      simp only [WithLp.ofLp_sub, Prod.snd_sub]
      linarith
    · rcases le_total (WithLp.ofLp p).1 0 with hx | hx
      · refine ⟨p, mem_mismatchC_iff.mpr (Or.inl ⟨hx, hp⟩), 0,
          mem_mismatchDNeg_iff.mpr (Or.inl ⟨le_rfl, le_rfl⟩), sub_zero p⟩
      · refine ⟨WithLp.toLp 2 (0, (WithLp.ofLp p).2),
          mem_mismatchC_iff.mpr (Or.inl ⟨le_rfl, hp⟩),
          WithLp.toLp 2 (-(WithLp.ofLp p).1, 0),
          mem_mismatchDNeg_iff.mpr (Or.inl ⟨neg_nonpos.mpr hx, le_rfl⟩), ?_⟩
        exact lp2_ext (by simp) (by simp)
  refine ⟨convex_mismatchC, convex_mismatchDNeg, isConvexFace_mismatchC_zero,
    isConvexFace_mismatchDNeg_zero, hdiff, fun hbot ↦ ?_⟩
  have hconv : Convex ℝ ((mismatchC - mismatchDNeg) \ {0}) := by
    have haff := (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hbot)).2 0 rfl
    rwa [isAffineSupportingSubspace_iff, mk'_zero_bot_eq_lp2] at haff
  rw [hdiff] at hconv
  let p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 0)
  let p₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  have hp₁ : p₁ ∈ {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} \ {0} := by
    refine ⟨by simp [p₁], fun h ↦ ?_⟩
    have := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) h
    simp [p₁] at this
  have hp₂ : p₂ ∈ {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} \ {0} := by
    refine ⟨by simp [p₂], fun h ↦ ?_⟩
    have := congrArg (fun p : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp p).1) h
    simp [p₂] at this
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid0 : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = 0 :=
    lp2_ext (by simp [p₁, p₂]) (by simp [p₁, p₂])
  exact hmid.2 hmid0

/-- Synchronized modification of the mismatched nested normals example (lines 1154–1161): for
`C = epi min(δ_{ℝ_-}, h)` and `D = hypo max(-δ_{ℝ_+}, -h)`, `{0}` is a convex face of both `C`
and `D`, `(1, 0) ∉ C - D`, `C - D ≠ ℝ × ℝ_+`, and `{0} ∈ ℱ(C - D; 0)`. -/
theorem example_mismatched_nested_normals_synchronized :
    Convex ℝ mismatchC ∧
      Convex ℝ mismatchDPos ∧
      Set.IsConvexFace mismatchC {0} ∧
      Set.IsConvexFace mismatchDPos {0} ∧
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) ∉ mismatchC - mismatchDPos ∧
      mismatchC - mismatchDPos ≠ {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} ∧
      (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) ∈
        supportingSubspacesAt (mismatchC - mismatchDPos) {0} := by
  have hnotmem : (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) ∉ mismatchC - mismatchDPos := by
    intro hmem
    have h1 := (mismatchC_sub_mismatchDPos_mem_prop hmem).2 (by simp)
    linarith
  have hneq : mismatchC - mismatchDPos ≠ {p : WithLp 2 (ℝ × ℝ) | 0 ≤ (WithLp.ofLp p).2} := by
    intro heq
    apply hnotmem
    rw [heq]
    simp
  have hbot : (⊥ : Submodule ℝ (WithLp 2 (ℝ × ℝ))) ∈
      supportingSubspacesAt (mismatchC - mismatchDPos) {0} := by
    have h0_mem : (0 : WithLp 2 (ℝ × ℝ)) ∈ mismatchC - mismatchDPos :=
      ⟨0, mem_mismatchC_iff.mpr (Or.inl ⟨le_rfl, le_rfl⟩),
       0, mem_mismatchDPos_iff.mpr (Or.inl ⟨le_rfl, le_rfl⟩), sub_zero 0⟩
    have hface : Set.IsConvexFace (mismatchC - mismatchDPos) {0} :=
      isConvexFace_zero_of_nonneg_snd (convex_mismatchC.sub convex_mismatchDPos) h0_mem
        (fun w hw ↦ (mismatchC_sub_mismatchDPos_mem_prop hw).1)
        (fun w hw ↦ (mismatchC_sub_mismatchDPos_mem_prop hw).2)
    have hsub_conv := convex_mismatchC.sub convex_mismatchDPos
    rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff]
    refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ by simp [mem_singleton_iff.mp hs₁, mem_singleton_iff.mp hs₂],
      fun s hs ↦ ?_⟩
    rw [mem_singleton_iff.mp hs, isAffineSupportingSubspace_iff, mk'_zero_bot_eq_lp2]
    exact ((isConvexFace_iff_affineSpan_inter_and_convex_sdiff hsub_conv hface.subset).mp hface).2
  exact ⟨convex_mismatchC, convex_mismatchDPos, isConvexFace_mismatchC_zero,
    isConvexFace_mismatchDPos_zero, hnotmem, hneq, hbot⟩

end MismatchedExample

/-! ### Nested normals and supporting subspaces of differences -/

section DifferenceSupportingSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal cone of a Minkowski difference `C - D` at `{0}`:
`N_{C - D}(0) = N_C(S) ∩ (-N_D(S))` for any nonempty `S ⊆ C ∩ D`. -/
theorem normalCone_sub_zero_eq
    {C D S : Set E} (hSne : S.Nonempty) (hSC : S ⊆ C) (hSD : S ⊆ D) :
    setNormalCone (C - D) {0} = setNormalCone C S ∩ (-setNormalCone D S) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  ext v
  simp only [mem_setNormalCone_iff, mem_inter_iff, Set.mem_neg, mem_singleton_iff, forall_eq,
    sub_zero, Set.mem_sub]
  constructor
  · intro h
    refine ⟨fun s hs c hc ↦ h (c - s) ⟨c, hc, s, hSD hs, rfl⟩,
      fun s hs d hd ↦ ?_⟩
    have hle := h (s - d) ⟨s, hSC hs, d, hd, rfl⟩
    have heq : inner ℝ (d - s) (-v) = inner ℝ (s - d) v := by
      rw [← neg_sub s d, inner_neg_neg]
    rwa [heq]
  · rintro ⟨hC_cone, hD_cone⟩ _ ⟨c, hc, d, hd, rfl⟩
    have h1 : inner ℝ (c - s₀) v ≤ 0 := hC_cone s₀ hs₀ c hc
    have h2 : inner ℝ (s₀ - d) v ≤ 0 := by
      have h2' := hD_cone s₀ hs₀ d hd
      rwa [← neg_sub s₀ d, inner_neg_neg] at h2'
    have hsplit : c - d = (c - s₀) + (s₀ - d) := by abel
    rw [hsplit, inner_add_left]
    linarith

/-- Helper: `nestedNormalCone A B U = setNormalCone (A ∩ ((U : Set E) + B)) B ∩ (U : Set E)`. -/
private theorem nestedNormalCone_eq_setNormalCone_inter (A B : Set E) (U : Submodule ℝ E) :
    nestedNormalCone A B U = setNormalCone (A ∩ ((U : Set E) + B)) B ∩ (U : Set E) := by
  ext v
  simp only [mem_nestedNormalCone_iff, mem_inter_iff, mem_setNormalCone_iff, SetLike.mem_coe]
  tauto

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Inductive decomposition of supporting subspaces of `C - D` at `{0}`:
for every `U ∈ ℱ(C - D; 0)`, `U ∈ ℱ(C; S) ∩ ℱ(D; S)`,
`N_{C - D}^U(0) = N_C^U(S) ∩ (-N_D^U(S))`, and `(C ∩ (U + S)) - (D ∩ (U + S)) = (C - D) ∩ U`. -/
theorem mem_supportingSubspacesAt_sub_zero_decomp
    {C D S : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hSne : S.Nonempty) (hSC : S ⊆ C) (hSD : S ⊆ D)
    {U : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt (C - D) {0}) :
    U ∈ supportingSubspacesAt C S ∩ supportingSubspacesAt D S ∧
      nestedNormalCone (C - D) {0} U = nestedNormalCone C S U ∩ (-nestedNormalCone D S U) ∧
      (C ∩ ((U : Set E) + S)) - (D ∩ ((U : Set E) + S)) = (C - D) ∩ (U : Set E) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  have h0_sub : ({0} : Set E) ⊆ C - D :=
    singleton_subset_iff.mpr ⟨s₀, hSC hs₀, s₀, hSD hs₀, sub_self s₀⟩
  let P : Submodule ℝ E → Prop := fun W ↦
    W ∈ supportingSubspacesAt C S ∩ supportingSubspacesAt D S ∧
      nestedNormalCone (C - D) {0} W = nestedNormalCone C S W ∩ (-nestedNormalCone D S W) ∧
      (C ∩ ((W : Set E) + S)) - (D ∩ ((W : Set E) + S)) = (C - D) ∩ (W : Set E)
  have htop_add : (((⊤ : Submodule ℝ E) : Set E)) + S = Set.univ := by
    ext x
    simp only [Set.mem_add, Submodule.top_coe, mem_univ, iff_true]
    exact ⟨x - s₀, trivial, s₀, hs₀, sub_add_cancel x s₀⟩
  have htop_add0 : (((⊤ : Submodule ℝ E) : Set E)) + ({0} : Set E) = Set.univ := by
    ext x
    simp only [Set.mem_add, Submodule.top_coe, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨x, trivial, 0, rfl, add_zero x⟩
  have hP_top : P ⊤ := by
    refine ⟨⟨top_mem_supportingSubspacesAt C S, top_mem_supportingSubspacesAt D S⟩, ?_, ?_⟩
    · rw [nestedNormalCone_eq_setNormalCone_inter, nestedNormalCone_eq_setNormalCone_inter,
        nestedNormalCone_eq_setNormalCone_inter]
      rw [htop_add, htop_add0, Submodule.top_coe, inter_univ, inter_univ, inter_univ,
        normalCone_sub_zero_eq ⟨s₀, hs₀⟩ hSC hSD]
      ext v
      simp
    · rw [htop_add, Submodule.top_coe, inter_univ, inter_univ, inter_univ]
  have hP_step : ∀ V ∈ supportingSubspacesAt (C - D) {0},
      ∀ v ∈ nestedNormalCone (C - D) {0} V,
      P V → P (V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ) := by
    intro V _ v hv_cone ⟨hV_supp, hV_cone, hV_diff⟩
    let W := V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ
    have hv_both : v ∈ nestedNormalCone C S V ∧ v ∈ -nestedNormalCone D S V := by
      rw [hV_cone] at hv_cone
      exact hv_cone
    have hW_C : W ∈ supportingSubspacesAt C S :=
      inf_orthogonal_mem_supportingSubspacesAt hC hSC hv_both.1 hV_supp.1 le_rfl
    have hW_D : W ∈ supportingSubspacesAt D S := by
      have hspan_neg : Submodule.span ℝ ({-v} : Set E) = Submodule.span ℝ ({v} : Set E) := by
        refine le_antisymm
          (Submodule.span_le.mpr (singleton_subset_iff.mpr
            (Submodule.neg_mem _ (Submodule.subset_span rfl))))
          (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
        simpa using Submodule.neg_mem _ (Submodule.subset_span (mem_singleton (-v)))
      have hinf := inf_orthogonal_mem_supportingSubspacesAt hD hSD hv_both.2
        hV_supp.2 le_rfl
      rwa [hspan_neg] at hinf
    have hWV : W ≤ V := inf_le_left
    have hWS_sub_VS : (W : Set E) + S ⊆ (V : Set E) + S := by
      rintro _ ⟨w, hw, s, hs, rfl⟩
      exact ⟨w, hWV hw, s, hs, rfl⟩
    have hW_diff : (C ∩ ((W : Set E) + S)) - (D ∩ ((W : Set E) + S)) = (C - D) ∩ (W : Set E) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, ⟨hxC, hxWS⟩, y, ⟨hyD, hyWS⟩, rfl⟩
        refine ⟨⟨x, hxC, y, hyD, rfl⟩, ?_⟩
        obtain ⟨w₁, hw₁, s₁, hs₁, rfl⟩ := hxWS
        obtain ⟨w₂, hw₂, s₂, hs₂, rfl⟩ := hyWS
        have hs₁₂ : s₁ - s₂ ∈ W :=
          (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hW_C)).1 s₁ hs₁ s₂ hs₂
        have heq : (w₁ + s₁) - (w₂ + s₂) = w₁ - w₂ + (s₁ - s₂) := by abel
        dsimp only
        rw [SetLike.mem_coe, heq]
        exact W.add_mem (W.sub_mem hw₁ hw₂) hs₁₂
      · rintro w ⟨hwCD, hwW⟩
        have hwV : w ∈ (C - D) ∩ (V : Set E) := ⟨hwCD, hWV hwW⟩
        rw [← hV_diff] at hwV
        obtain ⟨z, ⟨hzC, hzVS⟩, y, ⟨hyD, hyVS⟩, rfl⟩ := hwV
        rw [SetLike.mem_coe] at hwW
        have hzy_orth : inner ℝ (z - y) v = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp hwW.2
        have hz_le : inner ℝ (z - s₀) v ≤ 0 :=
          (mem_nestedNormalCone_iff.mp hv_both.1).2 z ⟨hzC, hzVS⟩ s₀ hs₀
        have hy_ge : 0 ≤ inner ℝ (y - s₀) v := by
          have hy_le := (mem_nestedNormalCone_iff.mp hv_both.2).2 y ⟨hyD, hyVS⟩ s₀ hs₀
          rw [inner_neg_right] at hy_le
          linarith
        have hdiff_inner : inner ℝ (z - s₀) v - inner ℝ (y - s₀) v = 0 := by
          have heq : (z - s₀) - (y - s₀) = z - y := by abel
          rw [← inner_sub_left, heq, hzy_orth]
        have hz_zero : inner ℝ (z - s₀) v = 0 := by linarith
        have hy_zero : inner ℝ (y - s₀) v = 0 := by linarith
        have hVS_mk : (V : Set E) + S = (AffineSubspace.mk' s₀ V : Set E) :=
          submodule_add_set_eq_mk'
            (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hV_supp.1)).1 hs₀
        have hzV : z - s₀ ∈ V := by
          rw [hVS_mk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzVS
          exact hzVS
        have hyV : y - s₀ ∈ V := by
          rw [hVS_mk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hyVS
          exact hyVS
        have hzW : z - s₀ ∈ W :=
          ⟨hzV, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hz_zero⟩
        have hyW : y - s₀ ∈ W :=
          ⟨hyV, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hy_zero⟩
        exact ⟨z, ⟨hzC, ⟨z - s₀, hzW, s₀, hs₀, sub_add_cancel z s₀⟩⟩,
          y, ⟨hyD, ⟨y - s₀, hyW, s₀, hs₀, sub_add_cancel y s₀⟩⟩, rfl⟩
    have hW_cone : nestedNormalCone (C - D) {0} W =
        nestedNormalCone C S W ∩ (-nestedNormalCone D S W) := by
      rw [nestedNormalCone_eq_setNormalCone_inter, nestedNormalCone_eq_setNormalCone_inter,
        nestedNormalCone_eq_setNormalCone_inter]
      have hW0 : (W : Set E) + ({0} : Set E) = (W : Set E) := by
        ext x; simp
      rw [hW0, ← hW_diff]
      have hSC' : S ⊆ C ∩ ((W : Set E) + S) := fun s hs ↦
        ⟨hSC hs, ⟨0, W.zero_mem, s, hs, zero_add s⟩⟩
      have hSD' : S ⊆ D ∩ ((W : Set E) + S) := fun s hs ↦
        ⟨hSD hs, ⟨0, W.zero_mem, s, hs, zero_add s⟩⟩
      rw [normalCone_sub_zero_eq ⟨s₀, hs₀⟩ hSC' hSD']
      ext x
      simp only [mem_inter_iff, Set.mem_neg, SetLike.mem_coe]
      refine ⟨fun ⟨⟨hx1, hx2⟩, hxW⟩ ↦ ⟨⟨hx1, hxW⟩, ⟨hx2, W.neg_mem hxW⟩⟩,
        fun ⟨⟨hx1, hxW⟩, ⟨hx2, _⟩⟩ ↦ ⟨⟨hx1, hx2⟩, hxW⟩⟩
    exact ⟨⟨hW_C, hW_D⟩, hW_cone, hW_diff⟩
  exact nested_normal_induction (hC.sub hD) (singleton_nonempty 0) h0_sub hP_top hP_step U hU

/-- Characterization of supporting subspaces of `C - D` at `{0}` via synchronized chains of
nested normals of `C` and `D` at `S`. -/
theorem mem_supportingSubspacesAt_sub_zero_iff_exists_sync_chain
    {C D S : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hSne : S.Nonempty) (hSC : S ⊆ C) (hSD : S ⊆ D)
    {U : Submodule ℝ E} :
    U ∈ supportingSubspacesAt (C - D) {0} ↔
      U ∈ supportingSubspacesAt C S ∩ supportingSubspacesAt D S ∧
      ∃ (k : ℕ) (V : Fin (k + 1) → Submodule ℝ E) (v : Fin k → E),
        V 0 = ⊤ ∧
        V ⟨k, Nat.lt_succ_self k⟩ = U ∧
        (∀ j, V j ∈ supportingSubspacesAt C S ∩ supportingSubspacesAt D S) ∧
        ∀ i : Fin k,
          v i ∈ nestedNormalCone C S (V i.castSucc) ∩ (-nestedNormalCone D S (V i.castSucc)) ∧
          v i ≠ 0 ∧
          V i.succ = V i.castSucc ⊓ Submodule.orthogonal (Submodule.span ℝ {v i}) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hSne
  have h0_sub : ({0} : Set E) ⊆ C - D :=
    singleton_subset_iff.mpr ⟨s₀, hSC hs₀, s₀, hSD hs₀, sub_self s₀⟩
  constructor
  · intro hU
    have hU_decomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD hU
    obtain ⟨W, hW_supp, hW0, hWlast, hWstep⟩ :=
      exists_nestedNormal_chain (hC.sub hD) (singleton_nonempty 0) h0_sub hU
        (top_mem_supportingSubspacesAt (C - D) {0}) le_top
    let k := Module.finrank ℝ (⊤ : Submodule ℝ E) - Module.finrank ℝ U
    refine ⟨hU_decomp.1, k, W, fun i ↦ Classical.choose (hWstep i), hW0, hWlast, ?_, fun i ↦ ?_⟩
    · intro j
      exact (mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD (hW_supp j)).1
    · have hspec := Classical.choose_spec (hWstep i)
      have hcone_eq :=
        (mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD
          (hW_supp i.castSucc)).2.1
      refine ⟨?_, hspec.2.1, hspec.2.2⟩
      rw [← hcone_eq]
      exact hspec.1
  · rintro ⟨_, k, V, v, hV0, hVk, _, hstep⟩
    have h_ind : ∀ m : ℕ, (hm : m ≤ k) →
        V ⟨m, Nat.lt_succ_of_le hm⟩ ∈ supportingSubspacesAt (C - D) {0} := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, hV0]
        exact top_mem_supportingSubspacesAt (C - D) {0}
      | succ m ih =>
        intro hm1
        let i : Fin k := ⟨m, Nat.lt_of_succ_le hm1⟩
        have hVi : V i.castSucc ∈ supportingSubspacesAt (C - D) {0} :=
          ih (Nat.le_of_succ_le hm1)
        have hcone_eq :=
          (mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD hVi).2.1
        obtain ⟨hv_sync, _, hsucc⟩ := hstep i
        have hv_cone : v i ∈ nestedNormalCone (C - D) {0} (V i.castSucc) := by
          rw [hcone_eq]
          exact hv_sync
        have hVsucc : V i.succ ∈ supportingSubspacesAt (C - D) {0} := by
          rw [hsucc]
          exact inf_orthogonal_mem_supportingSubspacesAt (hC.sub hD)
            h0_sub hv_cone hVi le_rfl
        exact hVsucc
    rw [← hVk]
    exact h_ind k le_rfl

/-- Containment of the intersection in the joint supporting subspace:
`(C ∩ D) - (C ∩ D) ⊆ T(C, D)` for all convex sets `C, D`. -/
theorem sub_inter_subset_jointSupportingSubspace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    (C ∩ D) - (C ∩ D) ⊆ (jointSupportingSubspace C D : Set E) := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀C, hx₀D⟩ := hCD
    have h0_sub : ({0} : Set E) ⊆ C - D :=
      singleton_subset_iff.mpr ⟨x₀, hx₀C, x₀, hx₀D, sub_self x₀⟩
    have hCD' : (C ∩ D).Nonempty := ⟨x₀, mem_inter hx₀C hx₀D⟩
    rw [jointSupportingSubspace_eq_generatedSupportingSubspace hC hD hCD']
    have hgen := isGeneratedSupportingSubspace_iff.mp
      (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hC.sub hD))
    have hdecomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD hCD'
      inter_subset_left inter_subset_right hgen.1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (isSupportingSubspaceAt_iff.mp
      (mem_supportingSubspacesAt_iff.mp hdecomp.1.1)).1 x hx y hy
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [hCD, Set.empty_sub]
    exact empty_subset _

end FiniteDimensional

end DifferenceSupportingSubspaces

end Papers.arxiv_2510_12244

end
