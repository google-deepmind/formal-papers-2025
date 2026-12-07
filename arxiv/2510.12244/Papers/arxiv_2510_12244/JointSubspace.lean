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

public import Papers.arxiv_2510_12244.MinimalSupporting
public import PaperLib.Analysis.Convex.RelativeInteriorSeparation
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Intrinsic

/-!
# The Joint Supporting Subspace, Qualification-Free Regularity, and Bilateral Reduction

Formalization of Section 4 and Sections 7.1–7.3 of `arXiv:2510.12244v5`:

1. Affine translation characterization of `T_a(C, D)`
   (`affineJointSupportingSubspace_eq_add_singleton`).
2. Local normal cone characterization of hyperplane separation
   (`nestedNormalCone_inter_neg_ne_zero_iff_areSeparatedIn`).
3. Qualification-free regularity in `T_a(C, D)`: absence of separation
   (`not_areSeparatedIn_affineJointSupportingSubspace`) and nonemptiness of the intersection of
   relative interiors (`intrinsicInterior_inter_affineJointSupportingSubspace_nonempty`).
4. Nested normals of constrained sets (`nestedNormalCone_constrained_eq`) and conical projections
   (`inf_orthogonal_set_mem_supportingSubspacesAt`).
5. Formula for `H_C(C ∩ D)` (`generatedSupportingSubspace_inter_eq`), face revelation
   `T_a ∩ C = F_C(C ∩ D)` (`affineJointSupportingSubspace_inter_eq_generatedFace`), and
   characterizations of `T(C, D)` and `T_a(C, D)` via generated faces
   (`jointSupportingSubspace_eq_sup_generatedSupportingSubspace`, `span_sub_self_eq_span_sub`,
   `jointSupportingSubspace_eq_span_sub_generatedFace`,
   `affineJointSupportingSubspace_eq_affineSpan_union_generatedFace`).
6. Finite termination of iterative bilateral facial reduction and its simplified point-based
   formulation (`bilateralReductionSeq_terminates`,
   `simplifiedBilateralSeq_eq_bilateralReductionSeq`, `simplifiedBilateralSeq_terminates`).

## Source correspondence

Read against `Longform_calculus_of_sub-differentials_output.tex`
(`arXiv:2510.12244v5`):

* Section 4 (`\label{loc:body.the_joint_supporting_subspace}`, lines 249–415):
  - `\label{loc:the_joint_supporting_subspace.statement}`:
    `affineJointSupportingSubspace_eq_add_singleton`.
  - `\label{loc:the_joint_supporting_subspace_reveals_faces.statement}`:
    `affineJointSupportingSubspace_inter_eq_generatedFace`.
  - `\label{loc:characterization_through_generated_faces.statement}`:
    `jointSupportingSubspace_eq_sup_generatedSupportingSubspace`.
  - `\label{loc:joint_supporting_subspace_as_affine_hull.statement}`:
    `affineJointSupportingSubspace_eq_affineSpan_union_generatedFace`.
  - `\label{loc:joint_supporting_subspace_from_difference_of_faces.statement}`:
    `jointSupportingSubspace_eq_span_sub_generatedFace`.
  - `\label{loc:simplified_iterative_bilateral_facial_reduction.statement}`:
    `simplifiedBilateralSeq_eq_bilateralReductionSeq`, `simplifiedBilateralSeq_terminates`.
  - `\label{loc:qualification_conditions_always_hold_in_the_joint_supporting_subspace.statement}`:
    `not_areSeparatedIn_affineJointSupportingSubspace`.
  - `\label{loc:rint_qualification_holds_in_joint_supporting_subspace.statement}`:
    `intrinsicInterior_inter_affineJointSupportingSubspace_nonempty`.
* Section 7.1 (`\label{loc:body.proofs.regularity_in_the_joint_supporting_subspace}`,
  lines 1249–1299):
  - `\label{loc:separation_from_local_normal_cones.statement}`:
    `nestedNormalCone_inter_neg_ne_zero_iff_areSeparatedIn`.
* Section 7.2 (`\label{loc:body.proofs.analytical_characterizations}`, lines 1300–1488):
  - `\label{loc:nested_normals_of_constrained_set.statement}`: `nestedNormalCone_constrained_eq`.
  - `\label{loc:conical_projections_yield_supporting_subspaces.statement}`:
    `inf_orthogonal_set_mem_supportingSubspacesAt`.
  - `\label{loc:generated_supporting_subspace_of_one_of_the_two_convex_sets.statement}`:
    `generatedSupportingSubspace_inter_eq`.
  - `\label{loc:formulation_of_the_tangent_space.statement}`: `span_sub_self_eq_span_sub`.
* Section 7.3 (`\label{loc:body.proofs.second_characterization}`, lines 1489–1539):
  - `\label{loc:iterative_bilateral_facial_reduction.statement}`:
    `bilateralReductionSeq_terminates`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_12244

/-! ### Tangent span formulation -/

section TangentSpan

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Formulation of the tangent space: for any nonempty `S ⊆ C`,
`span ℝ (C - C) = span ℝ (C - S)`. -/
theorem span_sub_self_eq_span_sub
    {C S : Set E} (hSne : S.Nonempty) (hSC : S ⊆ C) :
    Submodule.span ℝ (C - C) = Submodule.span ℝ (C - S) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.sub_subset_sub_left hSC))
  obtain ⟨x, hx⟩ := hSne
  rintro _ ⟨u, hu, v, hv, rfl⟩
  change u - v ∈ Submodule.span ℝ (C - S)
  have heq : u - v = (u - x) - (v - x) := by abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨u, hu, x, hx, rfl⟩)
    (Submodule.subset_span ⟨v, hv, x, hx, rfl⟩)

end TangentSpan

/-! ### Separation from local normal cones -/

section LocalNormalSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Separation from local normal cones: for sets `C, D` and nonempty `S ⊆ C ∩ D`,
`N_C(S) ∩ (-N_D(S)) ≠ {0}` if and only if `C` and `D` are separated in `⊤`. -/
theorem nestedNormalCone_inter_neg_ne_zero_iff_areSeparatedIn
    {C D S : Set E} (hSne : S.Nonempty) (hSC : S ⊆ C) (hSD : S ⊆ D) :
    (setNormalCone C S ∩ (-setNormalCone D S) ≠ {0}) ↔ AreSeparatedIn ⊤ C D := by
  obtain ⟨s₀, hs₀⟩ := hSne
  have h0_mem : (0 : E) ∈ setNormalCone C S ∩ (-setNormalCone D S) := by
    refine ⟨?_, ?_⟩
    · rw [mem_setNormalCone_iff]
      intro s _ c _
      simp
    · rw [Set.mem_neg, neg_zero, mem_setNormalCone_iff]
      intro s _ d _
      simp
  rw [areSeparatedIn_iff]
  constructor
  · intro hne
    have hex : ∃ v ∈ setNormalCone C S ∩ (-setNormalCone D S), v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp only [mem_singleton_iff]
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ h0_mem⟩
    obtain ⟨v, ⟨hvC, hvD⟩, hv0⟩ := hex
    rw [mem_setNormalCone_iff] at hvC
    rw [Set.mem_neg, mem_setNormalCone_iff] at hvD
    have hv_dir : v ∈ (⊤ : AffineSubspace ℝ E).direction := by
      rw [AffineSubspace.direction_top]
      exact Submodule.mem_top
    refine ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, v, hv_dir, hv0, fun c hc d hd ↦ ?_⟩
    have h1 : inner ℝ (c - s₀) v ≤ 0 := hvC s₀ hs₀ c hc
    have h2 : inner ℝ (d - s₀) (-v) ≤ 0 := hvD s₀ hs₀ d hd
    rw [real_inner_comm, inner_sub_right, sub_nonpos] at h1
    rw [inner_neg_right, real_inner_comm, inner_sub_right, neg_sub, sub_nonpos] at h2
    linarith
  · rintro ⟨_, _, u, _, hu0, hsep⟩ h_eq
    have hu_mem : u ∈ setNormalCone C S ∩ (-setNormalCone D S) := by
      refine ⟨?_, ?_⟩
      · rw [mem_setNormalCone_iff]
        intro s hs c hc
        have hle := hsep c hc s (hSD hs)
        rw [real_inner_comm, inner_sub_right, sub_nonpos]
        exact hle
      · rw [Set.mem_neg, mem_setNormalCone_iff]
        intro s hs d hd
        have hle := hsep s (hSC hs) d hd
        rw [inner_neg_right, real_inner_comm, inner_sub_right, neg_sub, sub_nonpos]
        exact hle
    rw [h_eq, mem_singleton_iff] at hu_mem
    exact hu0 hu_mem

end LocalNormalSeparation

/-! ### Affine translation, qualification conditions, and characterizations in `T(C, D)` -/

section JointSubspaceResults

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Helper: `(U : Set E) + {x}` as a set equals `(AffineSubspace.mk' x U : Set E)`. -/
private theorem submodule_add_singleton_eq_mk' (U : Submodule ℝ E) (x : E) :
    (U : Set E) + {x} = (AffineSubspace.mk' x U : Set E) := by
  ext y
  simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨u, hu, z, rfl, rfl⟩
    simpa using hu
  · intro hy
    exact ⟨y - x, hy, x, rfl, sub_add_cancel y x⟩

omit [FiniteDimensional ℝ E] in
/-- Helper: when `S - S ⊆ U` and `x ∈ S`, `(U : Set E) + S = (U : Set E) + {x}`. -/
private theorem submodule_add_set_eq_singleton {U : Submodule ℝ E} {S : Set E}
    (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U) {x : E} (hx : x ∈ S) :
    (U : Set E) + S = (U : Set E) + {x} := by
  ext c
  simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, s, hs, rfl⟩
    refine ⟨u + (s - x), U.add_mem hu (hSU s hs x hx), x, rfl, ?_⟩
    abel
  · rintro ⟨u, hu, y, hy, rfl⟩
    rw [hy]
    exact ⟨u, hu, x, hx, rfl⟩

/-- Affine translation characterization of `T_a(C, D)`: for any `x ∈ C ∩ D`,
`T_a(C, D) = T(C, D) + {x}` and `C ∩ D ⊆ T_a(C, D)`. -/
theorem affineJointSupportingSubspace_eq_add_singleton
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) {x : E} (hx : x ∈ C ∩ D) :
    affineJointSupportingSubspace C D = (jointSupportingSubspace C D : Set E) + {x} ∧
      C ∩ D ⊆ affineJointSupportingSubspace C D := by
  have hsub := sub_inter_subset_jointSupportingSubspace hC hD
  have hSU : ∀ s₁ ∈ C ∩ D, ∀ s₂ ∈ C ∩ D, s₁ - s₂ ∈ jointSupportingSubspace C D :=
    fun s₁ hs₁ s₂ hs₂ ↦ hsub (Set.sub_mem_sub hs₁ hs₂)
  have heq : affineJointSupportingSubspace C D = (jointSupportingSubspace C D : Set E) + {x} := by
    rw [affineJointSupportingSubspace_def]
    exact submodule_add_set_eq_singleton hSU hx
  refine ⟨heq, fun y hy ↦ ?_⟩
  rw [affineJointSupportingSubspace_def]
  exact ⟨0, (jointSupportingSubspace C D).zero_mem, y, hy, zero_add y⟩

/-- Helper: symmetry `jointSupportingSubspace D C = jointSupportingSubspace C D`. -/
private theorem jointSupportingSubspace_comm
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    jointSupportingSubspace D C = jointSupportingSubspace C D := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hCD
  have hneg_supp : ∀ {A B : Set E} {U : Submodule ℝ E},
      U ∈ supportingSubspacesAt (A - B) {0} → U ∈ supportingSubspacesAt (B - A) {0} := by
    intro A B U hU
    rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff] at hU ⊢
    refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ by simp [mem_singleton_iff.mp hs₁, mem_singleton_iff.mp hs₂],
      fun s hs ↦ ?_⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst hs0
    have hU0 := isAffineSupportingSubspace_iff.mp (hU.2 0 rfl)
    rw [isAffineSupportingSubspace_iff]
    have hmap : (B - A) \ (AffineSubspace.mk' (0 : E) U : Set E) =
        (-LinearMap.id : E →ₗ[ℝ] E) '' ((A - B) \ (AffineSubspace.mk' (0 : E) U : Set E)) := by
      ext z
      simp only [mem_sdiff, Set.mem_sub, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        sub_zero, mem_image, LinearMap.neg_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨⟨b, hb, a, ha, rfl⟩, hnotU⟩
        refine ⟨a - b, ⟨⟨a, ha, b, hb, rfl⟩, fun habU ↦ hnotU ?_⟩, neg_sub a b⟩
        simpa using U.neg_mem habU
      · rintro ⟨w, ⟨⟨a, ha, b, hb, rfl⟩, hnotU⟩, rfl⟩
        refine ⟨⟨b, hb, a, ha, (neg_sub a b).symm⟩, fun hbaU ↦ hnotU ?_⟩
        simpa using U.neg_mem hbaU
    rw [hmap]
    exact hU0.linear_image (-LinearMap.id)
  rw [jointSupportingSubspace_eq_generatedSupportingSubspace hD hC ⟨x₀, hx₀D, hx₀C⟩,
    jointSupportingSubspace_eq_generatedSupportingSubspace hC hD ⟨x₀, hx₀C, hx₀D⟩]
  have hgen_CD := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hC.sub hD))
  have hgen_DC := isGeneratedSupportingSubspace_iff.mp
    (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hD.sub hC))
  exact le_antisymm (hgen_DC.2 _ (hneg_supp hgen_CD.1)) (hgen_CD.2 _ (hneg_supp hgen_DC.1))

/-- Helper: symmetry `affineJointSupportingSubspace D C = affineJointSupportingSubspace C D`. -/
private theorem affineJointSupportingSubspace_comm
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    affineJointSupportingSubspace D C = affineJointSupportingSubspace C D := by
  rw [affineJointSupportingSubspace_def, affineJointSupportingSubspace_def,
    jointSupportingSubspace_comm hC hD hCD, inter_comm]

/-- Qualification conditions always hold in the joint supporting subspace:
`C ∩ T_a(C, D)` and `D ∩ T_a(C, D)` are not separated in `T_a(C, D)`. -/
theorem not_areSeparatedIn_affineJointSupportingSubspace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (TaAff : AffineSubspace ℝ E)
    (hTa : (TaAff : Set E) = affineJointSupportingSubspace C D) :
    ¬ AreSeparatedIn TaAff
      (C ∩ affineJointSupportingSubspace C D) (D ∩ affineJointSupportingSubspace C D) := by
  intro hsep
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
    obtain ⟨hTa_eq, hCD_sub⟩ := affineJointSupportingSubspace_eq_add_singleton hC hD hx₀
    let T := jointSupportingSubspace C D
    let S := C ∩ D
    have hTa_mk : (TaAff : Set E) = (AffineSubspace.mk' x₀ T : Set E) := by
      rw [hTa, hTa_eq]
      exact submodule_add_singleton_eq_mk' T x₀
    have hAff_eq : TaAff = AffineSubspace.mk' x₀ T := SetLike.coe_injective hTa_mk
    have hdir_eq : TaAff.direction = T := by
      rw [hAff_eq]
      exact AffineSubspace.direction_mk' x₀ T
    obtain ⟨_, _, u, hu_dir, hu0, hsep_ineq⟩ := areSeparatedIn_iff.mp hsep
    rw [hdir_eq] at hu_dir
    have hTS_eq : (T : Set E) + S = affineJointSupportingSubspace C D := by
      rw [affineJointSupportingSubspace_def]
    have huC : u ∈ nestedNormalCone C S T := by
      rw [mem_nestedNormalCone_iff]
      refine ⟨hu_dir, fun c hc s hs ↦ ?_⟩
      rw [hTS_eq] at hc
      have hle := hsep_ineq c hc s ⟨hs.2, hCD_sub hs⟩
      rw [real_inner_comm, inner_sub_right, sub_nonpos]
      exact hle
    have huD : u ∈ -nestedNormalCone D S T := by
      rw [Set.mem_neg, mem_nestedNormalCone_iff]
      refine ⟨T.neg_mem hu_dir, fun d hd s hs ↦ ?_⟩
      rw [hTS_eq] at hd
      have hle := hsep_ineq s ⟨hs.1, hCD_sub hs⟩ d hd
      rw [inner_neg_right, real_inner_comm, inner_sub_right, neg_sub, sub_nonpos]
      exact hle
    have h0_sub : ({0} : Set E) ⊆ C - D :=
      singleton_subset_iff.mpr ⟨x₀, hx₀.1, x₀, hx₀.2, sub_self x₀⟩
    have hT_gen : T = generatedSupportingSubspace (C - D) {0} :=
      jointSupportingSubspace_eq_generatedSupportingSubspace hC hD hCD'
    have hT_supp : T ∈ supportingSubspacesAt (C - D) {0} := by
      rw [hT_gen]
      exact (isGeneratedSupportingSubspace_iff.mp
        (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hC.sub hD))).1
    have hdecomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD hCD'
      inter_subset_left inter_subset_right hT_supp
    have hu_cone : u ∈ nestedNormalCone (C - D) {0} T := by
      rw [hdecomp.2.1]
      exact ⟨huC, huD⟩
    have hcone_zero : nestedNormalCone (C - D) {0} T = {0} := by
      rw [hT_gen]
      exact nestedNormalCone_generatedSupportingSubspace_eq_zero (hC.sub hD) h0_sub
    rw [hcone_zero, mem_singleton_iff] at hu_cone
    exact hu0 hu_cone
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [affineJointSupportingSubspace_of_inter_empty hCD] at hTa
    have hTa_bot : TaAff = ⊥ := SetLike.coe_injective (by simpa using hTa)
    obtain ⟨_, _, u, hu_dir, hu0, _⟩ := areSeparatedIn_iff.mp hsep
    rw [hTa_bot, AffineSubspace.direction_bot] at hu_dir
    exact hu0 hu_dir

/-- Relative interior qualification holds in the joint supporting subspace:
`intrinsicInterior ℝ (C ∩ T_a(C, D)) ∩ intrinsicInterior ℝ (D ∩ T_a(C, D))` is nonempty. -/
theorem intrinsicInterior_inter_affineJointSupportingSubspace_nonempty
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    (intrinsicInterior ℝ (C ∩ affineJointSupportingSubspace C D) ∩
      intrinsicInterior ℝ (D ∩ affineJointSupportingSubspace C D)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hCD
  have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨hTa_eq, _⟩ := affineJointSupportingSubspace_eq_add_singleton hC hD hx₀
  let T := jointSupportingSubspace C D
  let Ta := affineJointSupportingSubspace C D
  let CT : Set T := {v : T | x₀ + (v : E) ∈ C}
  let DT : Set T := {v : T | x₀ + (v : E) ∈ D}
  let φ : T →ᵃⁱ[ℝ] E :=
    { toFun := fun v ↦ x₀ + (v : E)
      linear := T.subtypeₗᵢ
      map_vadd' := fun v₁ v₂ ↦ by simp [add_comm, add_left_comm]
      norm_map := fun _ ↦ rfl }
  have hCT_conv : Convex ℝ CT := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change x₀ + ((a • v₁ + b • v₂ : T) : E) ∈ C
    have hsplit : x₀ + ((a • v₁ + b • v₂ : T) : E) =
        a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      calc
        x₀ + (a • (v₁ : E) + b • (v₂ : E)) = (a + b) • x₀ + a • (v₁ : E) + b • (v₂ : E) := by
          rw [hab, one_smul, add_assoc]
        _ = (a • x₀ + a • (v₁ : E)) + (b • x₀ + b • (v₂ : E)) := by
          rw [add_smul]; abel
    rw [hsplit]
    exact hC hv₁ hv₂ ha hb hab
  have hDT_conv : Convex ℝ DT := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change x₀ + ((a • v₁ + b • v₂ : T) : E) ∈ D
    have hsplit : x₀ + ((a • v₁ + b • v₂ : T) : E) =
        a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      calc
        x₀ + (a • (v₁ : E) + b • (v₂ : E)) = (a + b) • x₀ + a • (v₁ : E) + b • (v₂ : E) := by
          rw [hab, one_smul, add_assoc]
        _ = (a • x₀ + a • (v₁ : E)) + (b • x₀ + b • (v₂ : E)) := by
          rw [add_smul]; abel
    rw [hsplit]
    exact hD hv₁ hv₂ ha hb hab
  have hCT_ne : CT.Nonempty := ⟨0, by simpa [CT] using hx₀.1⟩
  have hDT_ne : DT.Nonempty := ⟨0, by simpa [DT] using hx₀.2⟩
  have hTa_eq' : Ta = (T : Set E) + {x₀} := hTa_eq
  have hφ_CT : φ '' CT = C ∩ Ta := by
    ext y
    simp only [mem_image, CT, mem_ofPred_eq, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hv, ?_⟩
      change x₀ + (v : E) ∈ Ta
      rw [hTa_eq']
      exact ⟨(v : E), v.2, x₀, rfl, add_comm (v : E) x₀⟩
    · rintro ⟨hyC, hyTa⟩
      change y ∈ Ta at hyTa
      rw [hTa_eq', submodule_add_singleton_eq_mk', SetLike.mem_coe, AffineSubspace.mem_mk',
        vsub_eq_sub] at hyTa
      refine ⟨⟨y - x₀, hyTa⟩, ?_, ?_⟩
      · change x₀ + (y - x₀) ∈ C
        simpa using hyC
      · change x₀ + (y - x₀) = y
        exact add_sub_cancel x₀ y
  have hφ_DT : φ '' DT = D ∩ Ta := by
    ext y
    simp only [mem_image, DT, mem_ofPred_eq, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hv, ?_⟩
      change x₀ + (v : E) ∈ Ta
      rw [hTa_eq']
      exact ⟨(v : E), v.2, x₀, rfl, add_comm (v : E) x₀⟩
    · rintro ⟨hyD, hyTa⟩
      change y ∈ Ta at hyTa
      rw [hTa_eq', submodule_add_singleton_eq_mk', SetLike.mem_coe, AffineSubspace.mem_mk',
        vsub_eq_sub] at hyTa
      refine ⟨⟨y - x₀, hyTa⟩, ?_, ?_⟩
      · change x₀ + (y - x₀) ∈ D
        simpa using hyD
      · change x₀ + (y - x₀) = y
        exact add_sub_cancel x₀ y
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hdisj_Ta : Disjoint (intrinsicInterior ℝ (C ∩ Ta)) (intrinsicInterior ℝ (D ∩ Ta)) :=
    Set.disjoint_iff_inter_eq_empty.mpr h_empty
  have hdisj_T : Disjoint (intrinsicInterior ℝ CT) (intrinsicInterior ℝ DT) := by
    rw [Set.disjoint_left]
    intro v hvC hvD
    have h1 : φ v ∈ intrinsicInterior ℝ (C ∩ Ta) := by
      rw [← hφ_CT, φ.intrinsicInterior_image]
      exact ⟨v, hvC, rfl⟩
    have h2 : φ v ∈ intrinsicInterior ℝ (D ∩ Ta) := by
      rw [← hφ_DT, φ.intrinsicInterior_image]
      exact ⟨v, hvD, rfl⟩
    exact Set.disjoint_left.mp hdisj_Ta h1 h2
  obtain ⟨uT, β, huT_ne, hCT_le, hDT_ge, _⟩ :=
    Convex.exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior
      hCT_conv hDT_conv hCT_ne hDT_ne hdisj_T
  let TaAff : AffineSubspace ℝ E := AffineSubspace.mk' x₀ T
  have hTaAff_coe : (TaAff : Set E) = Ta := by
    change (AffineSubspace.mk' x₀ T : Set E) = Ta
    rw [hTa_eq', submodule_add_singleton_eq_mk']
  apply not_areSeparatedIn_affineJointSupportingSubspace hC hD TaAff hTaAff_coe
  rw [areSeparatedIn_iff]
  refine ⟨?_, ?_, (uT : E), ?_, ?_, fun c hc d hd ↦ ?_⟩
  · change C ∩ Ta ⊆ (TaAff : Set E)
    rw [hTaAff_coe]
    exact inter_subset_right
  · change D ∩ Ta ⊆ (TaAff : Set E)
    rw [hTaAff_coe]
    exact inter_subset_right
  · change (uT : E) ∈ (AffineSubspace.mk' x₀ T).direction
    rw [AffineSubspace.direction_mk']
    exact uT.2
  · exact Submodule.coe_eq_zero.not.mpr huT_ne
  · rw [← hφ_CT] at hc
    rw [← hφ_DT] at hd
    obtain ⟨v, hvCT, rfl⟩ := hc
    obtain ⟨w, hwDT, rfl⟩ := hd
    change inner ℝ (uT : E) (x₀ + (v : E)) ≤ inner ℝ (uT : E) (x₀ + (w : E))
    rw [inner_add_right, inner_add_right]
    have h1 : inner ℝ (uT : E) (v : E) ≤ β := hCT_le v hvCT
    have h2 : β ≤ inner ℝ (uT : E) (w : E) := hDT_ge w hwDT
    linarith

/-- Nested normals of constrained set: when `S - S ⊆ U ≤ V`,
`N_C^U(S) + (Uᗮ ⊓ V) = N_{C ∩ (U + S)}^V(S)`. -/
theorem nestedNormalCone_constrained_eq
    {C S : Set E} {U V : Submodule ℝ E}
    (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U) (hUV : U ≤ V) :
    nestedNormalCone C S U + ((Uᗮ ⊓ V : Submodule ℝ E) : Set E) =
      nestedNormalCone (C ∩ ((U : Set E) + S)) S V := by
  ext x
  simp only [Set.mem_add, mem_nestedNormalCone_iff, SetLike.mem_coe, Submodule.mem_inf,
    mem_inter_iff]
  constructor
  · rintro ⟨q, ⟨hqU, hq_cone⟩, z, ⟨hz_orth, hzV⟩, rfl⟩
    refine ⟨V.add_mem (hUV hqU) hzV, fun c ⟨⟨hcC, hcUS⟩, _⟩ s hs ↦ ?_⟩
    obtain ⟨u, hu, s', hs', rfl⟩ := hcUS
    have hcsU : (u + s') - s ∈ U := by
      have heq : (u + s') - s = u + (s' - s) := by abel
      rw [heq]
      exact U.add_mem hu (hSU s' hs' s hs)
    have horth : inner ℝ ((u + s') - s) z = 0 :=
      Submodule.inner_right_of_mem_orthogonal hcsU hz_orth
    have hle : inner ℝ ((u + s') - s) q ≤ 0 := hq_cone (u + s') ⟨hcC, ⟨u, hu, s', hs', rfl⟩⟩ s hs
    rw [inner_add_right, horth, add_zero]
    exact hle
  · rintro ⟨hxV, hx_cone⟩
    let q : E := U.starProjection x
    let z : E := x - U.starProjection x
    have hqU : q ∈ U := U.starProjection_apply_mem x
    have hz_orth : z ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
    have hzV : z ∈ V := V.sub_mem hxV (hUV hqU)
    refine ⟨q, ⟨hqU, fun c ⟨hcC, hcUS⟩ s hs ↦ ?_⟩, z, ⟨hz_orth, hzV⟩, add_sub_cancel _ _⟩
    obtain ⟨u, hu, s', hs', rfl⟩ := hcUS
    have hcsU : (u + s') - s ∈ U := by
      have heq : (u + s') - s = u + (s' - s) := by abel
      rw [heq]
      exact U.add_mem hu (hSU s' hs' s hs)
    have horth : inner ℝ ((u + s') - s) z = 0 :=
      Submodule.inner_right_of_mem_orthogonal hcsU hz_orth
    have hcVS : u + s' ∈ (V : Set E) + S := ⟨u, hUV hu, s', hs', rfl⟩
    have hle : inner ℝ ((u + s') - s) x ≤ 0 :=
      hx_cone (u + s') ⟨⟨hcC, ⟨u, hu, s', hs', rfl⟩⟩, hcVS⟩ s hs
    have hx_split : x = q + z := (add_sub_cancel (U.starProjection x) x).symm
    rw [hx_split, inner_add_right, horth, add_zero] at hle
    exact hle

/-- Helper: in finite dimensions, every subset `K : Set E` admits a finite subset `s : Finset E`
with `(s : Set E) ⊆ K` and `Submodule.span ℝ (s : Set E) = Submodule.span ℝ K`. -/
private theorem exists_finset_subset_span_eq (K : Set E) :
    ∃ s : Finset E, (s : Set E) ⊆ K ∧ Submodule.span ℝ (s : Set E) = Submodule.span ℝ K := by
  classical
  have hstep : ∀ d : ℕ, ∀ s : Finset E, (s : Set E) ⊆ K →
      Module.finrank ℝ (Submodule.span ℝ K) - Module.finrank ℝ (Submodule.span ℝ (s : Set E)) ≤ d →
      ∃ s' : Finset E, (s' : Set E) ⊆ K ∧ Submodule.span ℝ (s' : Set E) = Submodule.span ℝ K := by
    intro d
    induction d with
    | zero =>
      intro s hs hd
      refine ⟨s, hs, ?_⟩
      have hle : Submodule.span ℝ (s : Set E) ≤ Submodule.span ℝ K := Submodule.span_mono hs
      have hfin_le : Module.finrank ℝ (Submodule.span ℝ (s : Set E)) ≤
          Module.finrank ℝ (Submodule.span ℝ K) := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    | succ d ih =>
      intro s hs hd
      by_cases heq : Submodule.span ℝ (s : Set E) = Submodule.span ℝ K
      · exact ⟨s, hs, heq⟩
      · have hle : Submodule.span ℝ (s : Set E) ≤ Submodule.span ℝ K := Submodule.span_mono hs
        have hlt : Submodule.span ℝ (s : Set E) < Submodule.span ℝ K := lt_of_le_of_ne hle heq
        have hex_a : ∃ a ∈ K, a ∉ Submodule.span ℝ (s : Set E) := by
          by_contra hall
          push Not at hall
          exact hlt.not_ge (Submodule.span_le.mpr hall)
        obtain ⟨a, haK, ha_not⟩ := hex_a
        have hs' : ((insert a s : Finset E) : Set E) ⊆ K := by
          rw [Finset.coe_insert]
          exact insert_subset haK hs
        have hlt_ins : Submodule.span ℝ (s : Set E) <
            Submodule.span ℝ ((insert a s : Finset E) : Set E) := by
          refine lt_of_le_of_ne
            (Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a s))) ?_
          intro h_eq
          apply ha_not
          rw [h_eq]
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        have hrk_lt : Module.finrank ℝ (Submodule.span ℝ (s : Set E)) <
            Module.finrank ℝ (Submodule.span ℝ ((insert a s : Finset E) : Set E)) := by
          by_contra hge
          push Not at hge
          exact hlt_ins.ne (Submodule.eq_of_le_of_finrank_eq hlt_ins.le
            (le_antisymm (Submodule.finrank_mono hlt_ins.le) hge))
        exact ih (insert a s) hs' (by omega)
  exact hstep (Module.finrank ℝ (Submodule.span ℝ K)) ∅ (by simp) (by omega)

/-- Conical projections yield supporting subspaces: for `U ∈ supportingSubspacesAt C S` and
`K ⊆ nestedNormalCone C S U`, `U ⊓ (span ℝ K)ᗮ ∈ supportingSubspacesAt C S`. -/
theorem inf_orthogonal_set_mem_supportingSubspacesAt
    {C S : Set E} (hC : Convex ℝ C) (hSC : S ⊆ C)
    {U : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt C S)
    {K : Set E} (hK : K ⊆ nestedNormalCone C S U) :
    U ⊓ Submodule.orthogonal (Submodule.span ℝ K) ∈ supportingSubspacesAt C S := by
  classical
  obtain ⟨s, hsK, hspan_eq⟩ := exists_finset_subset_span_eq K
  have hfin : ∀ s' : Finset E, (s' : Set E) ⊆ K →
      U ⊓ Submodule.orthogonal (Submodule.span ℝ (s' : Set E)) ∈ supportingSubspacesAt C S := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top,
        inf_top_eq]
      exact hU
    | @insert a s'' ha ih =>
      intro hs''
      have hsK' : (s'' : Set E) ⊆ K :=
        Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s'')) hs''
      have haK : a ∈ K := hs'' (Finset.mem_coe.mpr (Finset.mem_insert_self a s''))
      have hspan_ins : Submodule.span ℝ ((insert a s'' : Finset E) : Set E) =
          Submodule.span ℝ ({a} : Set E) ⊔ Submodule.span ℝ (s'' : Set E) := by
        rw [Finset.coe_insert, Submodule.span_insert]
      have horth_sup : Submodule.orthogonal
          (Submodule.span ℝ ({a} : Set E) ⊔ Submodule.span ℝ (s'' : Set E)) =
          Submodule.orthogonal (Submodule.span ℝ ({a} : Set E)) ⊓
            Submodule.orthogonal (Submodule.span ℝ (s'' : Set E)) := by
        ext w
        simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
        refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
          fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
        rw [inner_add_left, h1 u hu, h2 v hv, add_zero]
      have hsub_eq :
          U ⊓ Submodule.orthogonal (Submodule.span ℝ ((insert a s'' : Finset E) : Set E)) =
          (U ⊓ Submodule.orthogonal (Submodule.span ℝ (s'' : Set E))) ⊓
            Submodule.orthogonal (Submodule.span ℝ ({a} : Set E)) := by
        rw [hspan_ins, horth_sup]
        ac_rfl
      rw [hsub_eq]
      exact inf_orthogonal_mem_supportingSubspacesAt hC hSC (hK haK) (ih hsK') inf_le_left
  rw [← hspan_eq]
  exact hfin s hsK

/-- Helper: `(C ∩ Ta) - (C ∩ Ta) ⊆ T ⊓ (span ℝ (nestedNormalCone C (C ∩ Ta) T))ᗮ`. -/
private theorem sub_inter_affineJoint_subset_inf_orthogonal
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    (C ∩ affineJointSupportingSubspace C D) - (C ∩ affineJointSupportingSubspace C D) ⊆
      ((jointSupportingSubspace C D ⊓
        Submodule.orthogonal
          (Submodule.span ℝ
            (nestedNormalCone C (C ∩ affineJointSupportingSubspace C D)
              (jointSupportingSubspace C D))) : Submodule ℝ E) : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hCD
  obtain ⟨hTa_eq, _⟩ := affineJointSupportingSubspace_eq_add_singleton hC hD hx₀
  let T := jointSupportingSubspace C D
  let Ta := affineJointSupportingSubspace C D
  have hTa_eq' : Ta = (T : Set E) + {x₀} := hTa_eq
  have hTa_mk : Ta = (AffineSubspace.mk' x₀ T : Set E) := by
    rw [hTa_eq']
    exact submodule_add_singleton_eq_mk' T x₀
  have hsub_T : ∀ y₁ ∈ C ∩ Ta, ∀ y₂ ∈ C ∩ Ta, y₁ - y₂ ∈ T := by
    intro y₁ ⟨_, hy₁⟩ y₂ ⟨_, hy₂⟩
    rw [hTa_mk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hy₁ hy₂
    have heq : y₁ - y₂ = (y₁ - x₀) - (y₂ - x₀) := by abel
    rw [heq]
    exact T.sub_mem hy₁ hy₂
  rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  refine ⟨hsub_T y₁ hy₁ y₂ hy₂, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
  intro v hv
  exact (nestedNormalCone_subset_orthogonal inter_subset_left hsub_T v hv).2 y₁ hy₁ y₂ hy₂

/-- Generated supporting subspace of one of the two convex sets:
`H_C(C ∩ D) = T(C, D) ⊓ N_C^{T(C, D)}(C ∩ T_a(C, D))ᗮ`. -/
theorem generatedSupportingSubspace_inter_eq
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    generatedSupportingSubspace C (C ∩ D) =
      jointSupportingSubspace C D ⊓
        Submodule.orthogonal
          (Submodule.span ℝ
            (nestedNormalCone C (C ∩ affineJointSupportingSubspace C D)
              (jointSupportingSubspace C D))) := by
  obtain ⟨x₀, hx₀⟩ := hCD
  have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨hTa_eq, hCD_sub⟩ := affineJointSupportingSubspace_eq_add_singleton hC hD hx₀
  let T := jointSupportingSubspace C D
  let Ta := affineJointSupportingSubspace C D
  let S := C ∩ D
  let U : Submodule ℝ E :=
    T ⊓ Submodule.orthogonal (Submodule.span ℝ (nestedNormalCone C (C ∩ Ta) T))
  have hTa_eq' : Ta = (T : Set E) + {x₀} := hTa_eq
  have hT_gen : T = generatedSupportingSubspace (C - D) {0} :=
    jointSupportingSubspace_eq_generatedSupportingSubspace hC hD hCD'
  have hT_supp_diff : T ∈ supportingSubspacesAt (C - D) {0} := by
    rw [hT_gen]
    exact (isGeneratedSupportingSubspace_iff.mp
      (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hC.sub hD))).1
  have hT_supp : T ∈ supportingSubspacesAt C S :=
    (mem_supportingSubspacesAt_sub_zero_decomp hC hD hCD'
      inter_subset_left inter_subset_right hT_supp_diff).1.1
  have hTa_mk : Ta = (AffineSubspace.mk' x₀ T : Set E) := by
    rw [hTa_eq']
    exact submodule_add_singleton_eq_mk' T x₀
  have hx₀_CTa : x₀ ∈ C ∩ Ta := ⟨hx₀.1, hCD_sub hx₀⟩
  have hsub_T : ∀ y₁ ∈ C ∩ Ta, ∀ y₂ ∈ C ∩ Ta, y₁ - y₂ ∈ T := by
    intro y₁ ⟨_, hy₁⟩ y₂ ⟨_, hy₂⟩
    rw [hTa_mk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hy₁ hy₂
    have heq : y₁ - y₂ = (y₁ - x₀) - (y₂ - x₀) := by abel
    rw [heq]
    exact T.sub_mem hy₁ hy₂
  have hT_CTa_eq : (T : Set E) + (C ∩ Ta) = Ta := by
    rw [submodule_add_set_eq_singleton hsub_T hx₀_CTa, ← hTa_eq']
  have hTS_eq : (T : Set E) + S = Ta := by
    dsimp [Ta, T, S]
    exact (affineJointSupportingSubspace_def C D).symm
  have hcone_sub : nestedNormalCone C (C ∩ Ta) T ⊆ nestedNormalCone C S T := by
    intro v hv
    rw [mem_nestedNormalCone_iff] at hv ⊢
    refine ⟨hv.1, fun c hc s hs ↦ ?_⟩
    rw [hTS_eq, ← hT_CTa_eq] at hc
    exact hv.2 c hc s ⟨hs.1, hCD_sub hs⟩
  have hU_supp : U ∈ supportingSubspacesAt C S :=
    inf_orthogonal_set_mem_supportingSubspacesAt hC inter_subset_left hT_supp hcone_sub
  have hU_cone : nestedNormalCone C S U = {0} := by
    have hCTa_inter_T : C ∩ Ta = C ∩ ((T : Set E) + (C ∩ Ta)) := by
      rw [hT_CTa_eq]
    have hsub_U : ∀ y₁ ∈ C ∩ Ta, ∀ y₂ ∈ C ∩ Ta, y₁ - y₂ ∈ U := fun y₁ hy₁ y₂ hy₂ ↦
      sub_inter_affineJoint_subset_inf_orthogonal hC hD hCD' (Set.sub_mem_sub hy₁ hy₂)
    have hU_CTa_eq : (U : Set E) + (C ∩ Ta) = (U : Set E) + {x₀} :=
      submodule_add_set_eq_singleton hsub_U hx₀_CTa
    have hCTa_inter_U : C ∩ Ta = C ∩ ((U : Set E) + (C ∩ Ta)) := by
      refine Subset.antisymm (fun y hy ↦ ⟨hy.1, ⟨0, U.zero_mem, y, hy, zero_add y⟩⟩) ?_
      rintro y ⟨hyC, hyU⟩
      refine ⟨hyC, ?_⟩
      rw [← hT_CTa_eq]
      obtain ⟨u, hu, z, hz, rfl⟩ := hyU
      exact ⟨u, (inf_le_left : U ≤ T) hu, z, hz, rfl⟩
    have hCTa_cone_zero : nestedNormalCone C (C ∩ Ta) U = {0} := by
      ext v
      simp only [mem_singleton_iff]
      refine ⟨fun hvU ↦ ?_, ?_⟩
      · have hv_orth_U := nestedNormalCone_subset_orthogonal inter_subset_left hsub_U v hvU
        have hv_in_T_cone : v ∈ nestedNormalCone C (C ∩ Ta) T :=
          (nestedNormalCone_eq_orthogonal_of_inter_eq inter_subset_left hsub_T hCTa_inter_T v).2
            ⟨(inf_le_left : U ≤ T) hv_orth_U.1, hv_orth_U.2⟩
        have hv_orth_span : v ∈ Submodule.orthogonal
            (Submodule.span ℝ (nestedNormalCone C (C ∩ Ta) T)) :=
          hv_orth_U.1.2
        have hvv : inner ℝ v v = 0 :=
          (Submodule.mem_orthogonal _ v).mp hv_orth_span v (Submodule.subset_span hv_in_T_cone)
        exact inner_self_eq_zero.mp hvv
      · rintro rfl
        rw [mem_nestedNormalCone_iff]
        exact ⟨U.zero_mem, fun c _ s _ ↦ by simp⟩
    obtain ⟨x_ri, hx_ri_C, hx_ri_D⟩ :=
      intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hC hD hCD'
    have hCTa_conv : Convex ℝ (C ∩ Ta) := by
      rw [hTa_mk]
      exact hC.inter (AffineSubspace.mk' x₀ T).convex
    have hx_ri_S : x_ri ∈ S :=
      ⟨(intrinsicInterior_subset hx_ri_C).1, (intrinsicInterior_subset hx_ri_D).1⟩
    have h_rep : nestedNormalCone C (C ∩ Ta) U = pointNestedNormalCone C x_ri U :=
      nestedNormalCone_eq_pointNestedNormalCone_of_mem_intrinsicInterior
        inter_subset_left hsub_U hx_ri_C
    ext v
    simp only [mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hv_pt : v ∈ pointNestedNormalCone C x_ri U := by
        rw [mem_nestedNormalCone_iff] at hv
        rw [mem_pointNestedNormalCone_iff]
        refine ⟨(intrinsicInterior_subset hx_ri_C).1, hv.1, fun c hc ↦ ?_⟩
        have hc_US : c ∈ C ∩ ((U : Set E) + S) := by
          refine ⟨hc.1, ?_⟩
          obtain ⟨u, hu, z, hz, rfl⟩ := hc.2
          rw [mem_singleton_iff.mp hz]
          exact ⟨u, hu, x_ri, hx_ri_S, rfl⟩
        exact hv.2 c hc_US x_ri hx_ri_S
      rw [← h_rep, hCTa_cone_zero, mem_singleton_iff] at hv_pt
      exact hv_pt
    · rintro rfl
      rw [mem_nestedNormalCone_iff]
      exact ⟨U.zero_mem, fun c _ s _ ↦ by simp⟩
  exact (eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero
    hC hCD' inter_subset_left U hU_supp hU_cone).symm

/-- The joint supporting subspace reveals faces:
`T_a(C, D) ∩ C = F_C(C ∩ D)`. -/
theorem affineJointSupportingSubspace_inter_eq_generatedFace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    affineJointSupportingSubspace C D ∩ C = generatedFace C (C ∩ D) := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
    obtain ⟨_, hCD_sub⟩ := affineJointSupportingSubspace_eq_add_singleton hC hD hx₀
    let T := jointSupportingSubspace C D
    let Ta := affineJointSupportingSubspace C D
    let S := C ∩ D
    let H_C := generatedSupportingSubspace C S
    have hHC_eq : H_C =
        T ⊓ Submodule.orthogonal (Submodule.span ℝ (nestedNormalCone C (C ∩ Ta) T)) :=
      generatedSupportingSubspace_inter_eq hC hD hCD'
    have hHC_le_T : H_C ≤ T := by
      rw [hHC_eq]
      exact inf_le_left
    have hsub_HC : (C ∩ Ta) - (C ∩ Ta) ⊆ (H_C : Set E) := by
      rw [hHC_eq]
      exact sub_inter_affineJoint_subset_inf_orthogonal hC hD hCD'
    have hTa_inter_eq : Ta ∩ C = C ∩ ((H_C : Set E) + S) := by
      refine Subset.antisymm ?_ ?_
      · rintro y ⟨hyTa, hyC⟩
        refine ⟨hyC, ?_⟩
        have hy_sub : y - x₀ ∈ (C ∩ Ta) - (C ∩ Ta) :=
          ⟨y, ⟨hyC, hyTa⟩, x₀, ⟨hx₀.1, hCD_sub hx₀⟩, rfl⟩
        exact ⟨y - x₀, hsub_HC hy_sub, x₀, hx₀, sub_add_cancel y x₀⟩
      · rintro y ⟨hyC, hyHCS⟩
        refine ⟨?_, hyC⟩
        change y ∈ affineJointSupportingSubspace C D
        rw [affineJointSupportingSubspace_def]
        obtain ⟨h, hh, s, hs, rfl⟩ := hyHCS
        exact ⟨h, hHC_le_T hh, s, hs, rfl⟩
    rw [hTa_inter_eq, generatedFace_eq_inter_generatedSupportingSubspace hC hCD' inter_subset_left]
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [hCD, affineJointSupportingSubspace_of_inter_empty hCD, empty_inter, generatedFace_empty]

/-- Characterization of the joint supporting subspace through generated faces:
`T(C, D) = H_C(C ∩ D) ⊔ H_D(C ∩ D)`. -/
theorem jointSupportingSubspace_eq_sup_generatedSupportingSubspace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    jointSupportingSubspace C D =
      generatedSupportingSubspace C (C ∩ D) ⊔ generatedSupportingSubspace D (C ∩ D) := by
  obtain ⟨x₀, hx₀⟩ := hCD
  have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
  let T := jointSupportingSubspace C D
  let Ta := affineJointSupportingSubspace C D
  let S := C ∩ D
  let H_C := generatedSupportingSubspace C S
  let H_D := generatedSupportingSubspace D S
  let T' := H_C ⊔ H_D
  have h0_sub : ({0} : Set E) ⊆ C - D :=
    singleton_subset_iff.mpr ⟨x₀, hx₀.1, x₀, hx₀.2, sub_self x₀⟩
  have hT_gen : T = generatedSupportingSubspace (C - D) {0} :=
    jointSupportingSubspace_eq_generatedSupportingSubspace hC hD hCD'
  have hT_supp_diff : T ∈ supportingSubspacesAt (C - D) {0} := by
    rw [hT_gen]
    exact (isGeneratedSupportingSubspace_iff.mp
      (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := {0}) (hC.sub hD))).1
  have hdecomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD hCD'
    inter_subset_left inter_subset_right hT_supp_diff
  have hHC_le : H_C ≤ T :=
    (isGeneratedSupportingSubspace_iff.mp
      (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hC)).2 T hdecomp.1.1
  have hHD_le : H_D ≤ T :=
    (isGeneratedSupportingSubspace_iff.mp
      (isGeneratedSupportingSubspace_generatedSupportingSubspace (S := S) hD)).2 T hdecomp.1.2
  have hT'_le : T' ≤ T := sup_le hHC_le hHD_le
  by_contra hne
  have hT'_lt : T' < T := lt_of_le_of_ne hT'_le (Ne.symm hne)
  have hrk_lt : Module.finrank ℝ T' < Module.finrank ℝ T := by
    by_contra hge
    push Not at hge
    exact hne (Submodule.eq_of_le_of_finrank_eq hT'_le
      (le_antisymm (Submodule.finrank_mono hT'_le) hge)).symm
  have horth_nontriv : T'ᗮ ⊓ T ≠ ⊥ := by
    intro hbot
    have h := Submodule.finrank_sup_add_finrank_inf_eq T'ᗮ T
    rw [hbot, finrank_bot, add_zero] at h
    have hsup_le : T'ᗮ ⊔ T ≤ ⊤ := le_top
    have hfin_top := Submodule.finrank_mono hsup_le
    rw [finrank_top] at hfin_top
    have horth_sum := Submodule.finrank_add_finrank_orthogonal T'
    omega
  rw [Submodule.ne_bot_iff] at horth_nontriv
  obtain ⟨v, ⟨hv_orth_T', hvT⟩, hv0⟩ := horth_nontriv
  have hTS_eq : (T : Set E) + S = Ta := by
    dsimp [Ta, T, S]
    exact (affineJointSupportingSubspace_def C D).symm
  have hFC_eq : Ta ∩ C = generatedFace C S :=
    affineJointSupportingSubspace_inter_eq_generatedFace hC hD
  have hFD_eq : Ta ∩ D = generatedFace D S := by
    have h1 := affineJointSupportingSubspace_inter_eq_generatedFace hD hC
    rw [affineJointSupportingSubspace_comm hC hD hCD', inter_comm D C] at h1
    exact h1
  have hHC_span : H_C = Submodule.span ℝ (generatedFace C S - generatedFace C S) :=
    generatedSupportingSubspace_eq_span_sub hC hCD' inter_subset_left
  have hHD_span : H_D = Submodule.span ℝ (generatedFace D S - generatedFace D S) :=
    generatedSupportingSubspace_eq_span_sub hD hCD' inter_subset_right
  have hv_orth_HC : v ∈ H_Cᗮ := Submodule.orthogonal_le le_sup_left hv_orth_T'
  have hv_orth_HD : v ∈ H_Dᗮ := Submodule.orthogonal_le le_sup_right hv_orth_T'
  have hv_cone_C : v ∈ nestedNormalCone C S T := by
    rw [mem_nestedNormalCone_iff]
    refine ⟨hvT, fun c hc s hs ↦ ?_⟩
    rw [hTS_eq, inter_comm] at hc
    have hcF : c ∈ generatedFace C S := hFC_eq ▸ hc
    have hsF : s ∈ generatedFace C S := subset_generatedFace C S hs
    have hcs_HC : c - s ∈ H_C := by
      rw [hHC_span]
      exact Submodule.subset_span ⟨c, hcF, s, hsF, rfl⟩
    exact le_of_eq ((Submodule.mem_orthogonal H_C v).mp hv_orth_HC (c - s) hcs_HC)
  have hv_cone_D : v ∈ -nestedNormalCone D S T := by
    rw [Set.mem_neg, mem_nestedNormalCone_iff]
    refine ⟨T.neg_mem hvT, fun d hd s hs ↦ ?_⟩
    rw [hTS_eq, inter_comm] at hd
    have hdF : d ∈ generatedFace D S := hFD_eq ▸ hd
    have hsF : s ∈ generatedFace D S := subset_generatedFace D S hs
    have hds_HD : d - s ∈ H_D := by
      rw [hHD_span]
      exact Submodule.subset_span ⟨d, hdF, s, hsF, rfl⟩
    rw [inner_neg_right, (Submodule.mem_orthogonal H_D v).mp hv_orth_HD (d - s) hds_HD, neg_zero]
  have hv_diff_cone : v ∈ nestedNormalCone (C - D) {0} T := by
    rw [hdecomp.2.1]
    exact ⟨hv_cone_C, hv_cone_D⟩
  have hcone_zero : nestedNormalCone (C - D) {0} T = {0} := by
    rw [hT_gen]
    exact nestedNormalCone_generatedSupportingSubspace_eq_zero (hC.sub hD) h0_sub
  rw [hcone_zero, mem_singleton_iff] at hv_diff_cone
  exact hv0 hv_diff_cone

/-- Joint supporting subspace as the linear span of the difference of generated faces:
`T(C, D) = span ℝ (F_C(C ∩ D) - F_D(C ∩ D))`. -/
theorem jointSupportingSubspace_eq_span_sub_generatedFace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) (hCD : (C ∩ D).Nonempty) :
    jointSupportingSubspace C D =
      Submodule.span ℝ (generatedFace C (C ∩ D) - generatedFace D (C ∩ D)) := by
  obtain ⟨x₀, hx₀⟩ := hCD
  have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
  let S := C ∩ D
  let F_C := generatedFace C S
  let F_D := generatedFace D S
  rw [jointSupportingSubspace_eq_sup_generatedSupportingSubspace hC hD hCD',
    generatedSupportingSubspace_eq_span_sub hC hCD' inter_subset_left,
    generatedSupportingSubspace_eq_span_sub hD hCD' inter_subset_right,
    span_sub_self_eq_span_sub hCD' (subset_generatedFace C S),
    span_sub_self_eq_span_sub hCD' (subset_generatedFace D S)]
  refine le_antisymm (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
    (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, s, hs, rfl⟩
    exact Submodule.subset_span ⟨x, hx, s, subset_generatedFace D S hs, rfl⟩
  · rintro _ ⟨y, hy, s, hs, rfl⟩
    change y - s ∈ Submodule.span ℝ (F_C - F_D)
    have hsy : s - y ∈ Submodule.span ℝ (F_C - F_D) :=
      Submodule.subset_span ⟨s, subset_generatedFace C S hs, y, hy, rfl⟩
    have heq : y - s = -(s - y) := (neg_sub s y).symm
    rw [heq]
    exact Submodule.neg_mem _ hsy
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ Submodule.span ℝ (F_C - S) ⊔ Submodule.span ℝ (F_D - S)
    have heq : x - y = (x - x₀) - (y - x₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, x₀, hx₀, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨y, hy, x₀, hx₀, rfl⟩))

/-- Joint supporting subspace as the affine hull of the union of generated faces:
`T_a(C, D) = affineSpan ℝ (F_C(C ∩ D) ∪ F_D(C ∩ D))`. -/
theorem affineJointSupportingSubspace_eq_affineSpan_union_generatedFace
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    affineJointSupportingSubspace C D =
      (affineSpan ℝ (generatedFace C (C ∩ D) ∪ generatedFace D (C ∩ D)) : Set E) := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    have hCD' : (C ∩ D).Nonempty := ⟨x₀, hx₀⟩
    let S := C ∩ D
    let F_C := generatedFace C S
    let F_D := generatedFace D S
    let T := jointSupportingSubspace C D
    have hx₀_FC : x₀ ∈ F_C := subset_generatedFace C S hx₀
    have hx₀_FD : x₀ ∈ F_D := subset_generatedFace D S hx₀
    have hx₀_union : x₀ ∈ F_C ∪ F_D := Or.inl hx₀_FC
    have hT_eq : T = vectorSpan ℝ (F_C ∪ F_D) := by
      dsimp [T]
      rw [vectorSpan_def, jointSupportingSubspace_eq_sup_generatedSupportingSubspace hC hD hCD',
        generatedSupportingSubspace_eq_span_sub hC hCD' inter_subset_left,
        generatedSupportingSubspace_eq_span_sub hD hCD' inter_subset_right]
      refine le_antisymm (sup_le (Submodule.span_mono ?_) (Submodule.span_mono ?_))
        (Submodule.span_le.mpr ?_)
      · exact Set.sub_subset_sub subset_union_left subset_union_left
      · exact Set.sub_subset_sub subset_union_right subset_union_right
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        change u - v ∈ Submodule.span ℝ (F_C - F_C) ⊔ Submodule.span ℝ (F_D - F_D)
        have heq : u - v = (u - x₀) - (v - x₀) := by abel
        have hu_mem : u - x₀ ∈ Submodule.span ℝ (F_C - F_C) ⊔ Submodule.span ℝ (F_D - F_D) := by
          rcases hu with huC | huD
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, huC, x₀, hx₀_FC, rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, huD, x₀, hx₀_FD, rfl⟩)
        have hv_mem : v - x₀ ∈ Submodule.span ℝ (F_C - F_C) ⊔ Submodule.span ℝ (F_D - F_D) := by
          rcases hv with hvC | hvD
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨v, hvC, x₀, hx₀_FC, rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v, hvD, x₀, hx₀_FD, rfl⟩)
        rw [heq]
        exact Submodule.sub_mem _ hu_mem hv_mem
    have haff_eq : AffineSubspace.mk' x₀ T = affineSpan ℝ (F_C ∪ F_D) := by
      apply AffineSubspace.ext_of_direction_eq
      · rw [AffineSubspace.direction_mk', direction_affineSpan]
        exact hT_eq
      · exact ⟨x₀, AffineSubspace.self_mem_mk' x₀ T, subset_affineSpan ℝ (F_C ∪ F_D) hx₀_union⟩
    rw [(affineJointSupportingSubspace_eq_add_singleton hC hD hx₀).1,
      submodule_add_singleton_eq_mk', haff_eq]
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [hCD, affineJointSupportingSubspace_of_inter_empty hCD, generatedFace_empty,
      generatedFace_empty, union_self]
    simp

/-! ### Iterative bilateral facial reduction -/

/-- Iterative bilateral facial reduction terminates in at most `Module.finrank ℝ E` steps
at `jointSupportingSubspace C D`. -/
theorem bilateralReductionSeq_terminates
    {C D S : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hSne : S.Nonempty) (hSC : S ⊆ C) (hSD : S ⊆ D) :
    ∃ l : ℕ, l ≤ Module.finrank ℝ E ∧
      (∀ i < l, bilateralReductionSeq C D S (i + 1) ≠ bilateralReductionSeq C D S i) ∧
      bilateralReductionSeq C D S (l + 1) = bilateralReductionSeq C D S l ∧
      bilateralReductionSeq C D S l = jointSupportingSubspace C D := by
  classical
  obtain ⟨s₀, hs₀⟩ := hSne
  have hCD' : (C ∩ D).Nonempty := ⟨s₀, hSC hs₀, hSD hs₀⟩
  have h0_sub : ({0} : Set E) ⊆ C - D :=
    singleton_subset_iff.mpr ⟨s₀, hSC hs₀, s₀, hSD hs₀, sub_self s₀⟩
  let T_seq := bilateralReductionSeq C D S
  have h_le : ∀ i : ℕ, T_seq (i + 1) ≤ T_seq i := fun i ↦ by
    dsimp [T_seq]
    rw [bilateralReductionSeq_succ, bilateralReductionStep_def]
    exact inf_le_left
  have h_supp : ∀ i : ℕ, T_seq i ∈ supportingSubspacesAt (C - D) {0} := by
    intro i
    induction i with
    | zero =>
      dsimp [T_seq]
      rw [bilateralReductionSeq_zero]
      exact top_mem_supportingSubspacesAt (C - D) {0}
    | succ i ih =>
      have hdecomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD ih
      dsimp [T_seq]
      rw [bilateralReductionSeq_succ, bilateralReductionStep_def, ← hdecomp.2.1]
      exact inf_orthogonal_set_mem_supportingSubspacesAt (hC.sub hD) h0_sub ih le_rfl
  have h_dim_bound : ∀ k : ℕ, (∀ i < k, T_seq (i + 1) ≠ T_seq i) →
      Module.finrank ℝ (T_seq k) + k ≤ Module.finrank ℝ E := by
    intro k
    induction k with
    | zero =>
      intro _
      have hle0 := Submodule.finrank_le (T_seq 0)
      omega
    | succ k ih =>
      intro hne
      have ih_k := ih fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
      have hne_k : T_seq (k + 1) ≠ T_seq k := hne k (Nat.lt_succ_self k)
      have hrk_lt : Module.finrank ℝ (T_seq (k + 1)) < Module.finrank ℝ (T_seq k) := by
        by_contra hge
        push Not at hge
        exact hne_k (Submodule.eq_of_le_of_finrank_eq (h_le k)
          (le_antisymm (Submodule.finrank_mono (h_le k)) hge))
      omega
  have hex_stab : ∃ m : ℕ, T_seq (m + 1) = T_seq m := by
    by_contra hall
    push Not at hall
    have hb := h_dim_bound (Module.finrank ℝ E + 1) fun i _ ↦ hall i
    omega
  let l : ℕ := Nat.find hex_stab
  have hl_stab : T_seq (l + 1) = T_seq l := Nat.find_spec hex_stab
  have hl_min : ∀ i < l, T_seq (i + 1) ≠ T_seq i := fun i hi ↦ Nat.find_min hex_stab hi
  have hl_le : l ≤ Module.finrank ℝ E := by
    have hb := h_dim_bound l hl_min
    omega
  have hl_cone : nestedNormalCone (C - D) {0} (T_seq l) = {0} := by
    have hdecomp := mem_supportingSubspacesAt_sub_zero_decomp hC hD ⟨s₀, hs₀⟩ hSC hSD (h_supp l)
    ext v
    simp only [mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hv_T : v ∈ T_seq l := (mem_nestedNormalCone_iff.mp hv).1
      have hv_sync : v ∈ nestedNormalCone C S (T_seq l) ∩ (-nestedNormalCone D S (T_seq l)) := by
        rw [← hdecomp.2.1]
        exact hv
      have hstep_eq : T_seq l ⊓
          Submodule.orthogonal
            (Submodule.span ℝ
              (nestedNormalCone C S (T_seq l) ∩ (-nestedNormalCone D S (T_seq l)))) = T_seq l := by
        have h1 : T_seq (l + 1) = T_seq l := hl_stab
        dsimp [T_seq] at h1 ⊢
        rw [bilateralReductionSeq_succ, bilateralReductionStep_def] at h1
        exact h1
      have hv_orth : v ∈ Submodule.orthogonal
          (Submodule.span ℝ
            (nestedNormalCone C S (T_seq l) ∩ (-nestedNormalCone D S (T_seq l)))) := by
        have hv_inf : v ∈ T_seq l ⊓ Submodule.orthogonal
            (Submodule.span ℝ
              (nestedNormalCone C S (T_seq l) ∩ (-nestedNormalCone D S (T_seq l)))) := by
          rwa [hstep_eq]
        exact hv_inf.2
      have hvv : inner ℝ v v = 0 :=
        (Submodule.mem_orthogonal _ v).mp hv_orth v (Submodule.subset_span hv_sync)
      exact inner_self_eq_zero.mp hvv
    · rintro rfl
      rw [mem_nestedNormalCone_iff]
      exact ⟨(T_seq l).zero_mem, fun c _ s _ ↦ by simp⟩
  have hl_eq_T : T_seq l = jointSupportingSubspace C D := by
    rw [jointSupportingSubspace_eq_generatedSupportingSubspace hC hD hCD']
    exact eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero
      (hC.sub hD) (singleton_nonempty 0) h0_sub (T_seq l) (h_supp l) hl_cone
  exact ⟨l, hl_le, hl_min, hl_stab, hl_eq_T⟩

/-- Helper: `simplifiedBilateralStep C D x U = bilateralReductionStep C D {x} U` for `x ∈ C ∩ D`. -/
private theorem simplifiedBilateralStep_eq_bilateralReductionStep
    {C D : Set E} {x : E} (hx : x ∈ C ∩ D) (U : Submodule ℝ E) :
    simplifiedBilateralStep C D x U = bilateralReductionStep C D {x} U := by
  have hpt_eq : ∀ A : Set E, x ∈ A →
      Optimization.normalCone (A ∩ ((U : Set E) + {x})) x =
        nestedNormalCone A {x} U + (Uᗮ : Set E) := by
    intro A hxA
    ext v
    simp only [Optimization.mem_normalCone_iff, mem_inter_iff, Set.mem_add,
      mem_nestedNormalCone_iff, SetLike.mem_coe, mem_singleton_iff, forall_eq]
    have hx_mem : x ∈ A ∧ ∃ u ∈ U, ∃ z : E, z = x ∧ u + z = x :=
      ⟨hxA, 0, U.zero_mem, x, rfl, zero_add x⟩
    constructor
    · rintro ⟨_, hv⟩
      refine ⟨U.starProjection v,
        ⟨U.starProjection_apply_mem v, fun c ⟨hcA, u, hu, z, hz, hux⟩ ↦ ?_⟩,
        v - U.starProjection v, U.sub_starProjection_mem_orthogonal v, add_sub_cancel _ _⟩
      subst z hux
      have hsubU : (u + x) - x ∈ U := by simpa using hu
      have horth : inner ℝ (v - U.starProjection v) ((u + x) - x) = 0 :=
        Submodule.inner_left_of_mem_orthogonal hsubU (U.sub_starProjection_mem_orthogonal v)
      have hle := hv (u + x) ⟨hcA, u, hu, x, rfl, rfl⟩
      have hv_split : v = U.starProjection v + (v - U.starProjection v) :=
        (add_sub_cancel (U.starProjection v) v).symm
      rw [hv_split, inner_add_left, horth, add_zero] at hle
      rw [real_inner_comm]
      exact hle
    · rintro ⟨q, ⟨_, hq⟩, z, hz_orth, rfl⟩
      refine ⟨hx_mem, fun c ⟨hcA, u, hu, y, hy, hux⟩ ↦ ?_⟩
      subst y hux
      have hsubU : (u + x) - x ∈ U := by simpa using hu
      have horth : inner ℝ z ((u + x) - x) = 0 :=
        Submodule.inner_left_of_mem_orthogonal hsubU hz_orth
      rw [inner_add_left, horth, add_zero, real_inner_comm]
      exact hq (u + x) ⟨hcA, u, hu, x, rfl, rfl⟩
  have hneg_add : ∀ K : Set E, -(K + (Uᗮ : Set E)) = (-K) + (Uᗮ : Set E) := by
    intro K
    ext v
    simp only [Set.mem_neg, Set.mem_add, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, z, hz, hkz⟩
      refine ⟨-k, by simpa using hk, -z, Uᗮ.neg_mem hz, ?_⟩
      calc
        -k + -z = -(k + z) := by abel
        _ = -(-v) := by rw [hkz]
        _ = v := neg_neg v
    · rintro ⟨k, hk, z, hz, rfl⟩
      refine ⟨-k, hk, -z, Uᗮ.neg_mem hz, ?_⟩
      abel
  have hinter_add : ∀ A B : Set E, A ⊆ (U : Set E) → B ⊆ (U : Set E) →
      (A + (Uᗮ : Set E)) ∩ (B + (Uᗮ : Set E)) = (A ∩ B) + (Uᗮ : Set E) := by
    intro A B hAU hBU
    ext v
    simp only [mem_inter_iff, Set.mem_add, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨a, ha, u₁, hu₁, rfl⟩, ⟨b, hb, u₂, hu₂, h_eq⟩⟩
      have hab_U : a - b ∈ U := U.sub_mem (hAU ha) (hBU hb)
      have hab_orth : a - b ∈ Uᗮ := by
        have heq : a - b = u₂ - u₁ := by
          calc
            a - b = (a + u₁) - b - u₁ := by abel
            _ = (b + u₂) - b - u₁ := by rw [← h_eq]
            _ = u₂ - u₁ := by abel
        rw [heq]
        exact Uᗮ.sub_mem hu₂ hu₁
      have hab0 : a - b = 0 := by
        have hmem : a - b ∈ U ⊓ Uᗮ := ⟨hab_U, hab_orth⟩
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
      have hab : a = b := sub_eq_zero.mp hab0
      exact ⟨a, ⟨ha, hab ▸ hb⟩, u₁, hu₁, rfl⟩
    · rintro ⟨w, ⟨hwA, hwB⟩, z, hz, rfl⟩
      exact ⟨⟨w, hwA, z, hz, rfl⟩, ⟨w, hwB, z, hz, rfl⟩⟩
  have horth_add : ∀ S₀ : Set E, S₀ ⊆ (U : Set E) →
      U ⊓ Submodule.orthogonal (Submodule.span ℝ (S₀ + (Uᗮ : Set E))) =
        U ⊓ Submodule.orthogonal (Submodule.span ℝ S₀) := by
    intro S₀ hS₀U
    refine le_antisymm ?_ ?_
    · refine inf_le_inf_left U (Submodule.orthogonal_le (Submodule.span_mono ?_))
      intro w hw
      exact ⟨w, hw, 0, Uᗮ.zero_mem, add_zero w⟩
    · rintro w ⟨hwU, hw_orth⟩
      refine ⟨hwU, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨s, hs, u_orth, hu_orth, rfl⟩
      rw [inner_add_left, (Submodule.mem_orthogonal _ w).mp hw_orth s (Submodule.subset_span hs),
        real_inner_comm, (Submodule.mem_orthogonal U u_orth).mp hu_orth w hwU, zero_add]
  rw [simplifiedBilateralStep_def, bilateralReductionStep_def,
    hpt_eq C hx.1, hpt_eq D hx.2, hneg_add]
  have hNC_U : nestedNormalCone C {x} U ⊆ (U : Set E) :=
    fun _ hv ↦ (mem_nestedNormalCone_iff.mp hv).1
  have hND_U : -nestedNormalCone D {x} U ⊆ (U : Set E) := by
    intro v hv
    rw [Set.mem_neg, mem_nestedNormalCone_iff] at hv
    simpa using U.neg_mem hv.1
  rw [hinter_add _ _ hNC_U hND_U]
  exact horth_add _ (fun _ hv ↦ hNC_U hv.1)

/-- For `x ∈ C ∩ D`, the simplified bilateral reduction sequence agrees pointwise with
`bilateralReductionSeq C D {x}`. -/
theorem simplifiedBilateralSeq_eq_bilateralReductionSeq
    {C D : Set E} {x : E} (hx : x ∈ C ∩ D) :
    ∀ i : ℕ, simplifiedBilateralSeq C D x i = bilateralReductionSeq C D {x} i := by
  intro i
  induction i with
  | zero => rw [simplifiedBilateralSeq_zero, bilateralReductionSeq_zero]
  | succ i ih =>
    rw [simplifiedBilateralSeq_succ, bilateralReductionSeq_succ, ih]
    exact simplifiedBilateralStep_eq_bilateralReductionStep hx _

/-- Simplified iterative bilateral facial reduction at `x ∈ C ∩ D` agrees with
`bilateralReductionSeq C D {x}` and terminates in at most `Module.finrank ℝ E` steps at
`jointSupportingSubspace C D`. -/
theorem simplifiedBilateralSeq_terminates
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) {x : E} (hx : x ∈ C ∩ D) :
    (∀ i : ℕ, simplifiedBilateralSeq C D x i = bilateralReductionSeq C D {x} i) ∧
      ∃ l : ℕ, l ≤ Module.finrank ℝ E ∧
        (∀ i < l, simplifiedBilateralSeq C D x (i + 1) ≠ simplifiedBilateralSeq C D x i) ∧
        simplifiedBilateralSeq C D x (l + 1) = simplifiedBilateralSeq C D x l ∧
        simplifiedBilateralSeq C D x l = jointSupportingSubspace C D := by
  have heq := simplifiedBilateralSeq_eq_bilateralReductionSeq hx
  refine ⟨heq, ?_⟩
  simp only [heq]
  exact bilateralReductionSeq_terminates hC hD (singleton_nonempty x)
    (singleton_subset_iff.mpr hx.1) (singleton_subset_iff.mpr hx.2)

end JointSubspaceResults

end Papers.arxiv_2510_12244

end
