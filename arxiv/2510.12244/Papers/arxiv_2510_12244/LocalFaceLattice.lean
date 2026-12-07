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

public import Papers.arxiv_2510_12244.Defs
public import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Local Face Lattice and Nested Normal Cones

Formalization of the local face lattice structure of convex sets via supporting subspaces and
nested normal cones:

1. Characterization of convex faces via affine spans and convex complements
   (`isConvexFace_iff_affineSpan_inter_and_convex_sdiff`).
2. Equivalence between affine supporting subspaces and convex faces
   (`isAffineSupportingSubspace_iff_inter_isConvexFace`,
   `isConvexFace_iff_exists_isAffineSupportingSubspace`).
3. Representative property of nested normal cones at points in the intrinsic interior
   (`nestedNormalCone_eq_pointNestedNormalCone_of_mem_intrinsicInterior`).
4. Orthogonality of nested normal cones to `S - S` and exact characterization when
   `S = C ∩ (U + S)` (`nestedNormalCone_subset_orthogonal`,
   `nestedNormalCone_eq_orthogonal_of_inter_eq`).
5. Induction of supporting subspaces via orthogonal complements of nested normals and
   preservation under affine slices (`inf_orthogonal_mem_supportingSubspacesAt`,
   `inf_mem_supportingSubspacesAt_inter`).
6. Completeness of nested normal chains and structural induction on supporting subspaces
   (`exists_nestedNormal_chain`, `nested_normal_induction`).

## Source correspondence

Read against `Longform_calculus_of_sub-differentials_output.tex`
(`arXiv:2510.12244v5`, Section 6):

* `\label{loc:characterization_of_convex_faces_by_supporting_subspaces.statement}`:
  `isConvexFace_iff_affineSpan_inter_and_convex_sdiff`.
* `\label{loc:relation_of_supporting_subspaces_to_faces.statement}`:
  `isAffineSupportingSubspace_iff_inter_isConvexFace`,
  `isConvexFace_iff_exists_isAffineSupportingSubspace`.
* `\label{loc:normal_cones_in_the_relative_interior_are_representative.statement}`:
  `nestedNormalCone_eq_pointNestedNormalCone_of_mem_intrinsicInterior`.
* `\label{loc:normal_cone_everywhere_is_the_orthogonal_subspace.statement}`:
  `nestedNormalCone_subset_orthogonal`, `nestedNormalCone_eq_orthogonal_of_inter_eq`.
* `\label{loc:nested_normals_induce_supporting_subspaces.statement}`:
  `inf_orthogonal_mem_supportingSubspacesAt`.
* `\label{loc:affine_slices_preserve_supporting_subspaces.statement}`:
  `inf_mem_supportingSubspacesAt_inter`.
* `\label{loc:completeness_of_the_composition_of_nested_normals.statement}`:
  `exists_nestedNormal_chain`.
* `\label{loc:induction_by_nested_normal.statement}`:
  `nested_normal_induction`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_12244

/-! ### Characterization of convex faces and affine supporting subspaces -/

section FacesAndSupportingSubspaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper: if `F ⊆ C` is a convex face of a convex set `C`, then
`(affineSpan ℝ F : Set E) ∩ C ⊆ F`. -/
private theorem affineSpan_inter_subset_of_isConvexFace {C F : Set E}
    (hFC : F ⊆ C) (hF : Set.IsConvexFace C F) :
    (affineSpan ℝ F : Set E) ∩ C ⊆ F := by
  classical
  intro z ⟨hz_aff, hzC⟩
  have hFne : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp at hz_aff
  obtain ⟨y₀, hy₀⟩ := hFne
  have hz_range : z ∈ affineSpan ℝ (Set.range (Subtype.val : F → E)) := by
    simpa [Subtype.range_coe] using hz_aff
  obtain ⟨s, w, hw1, hzw⟩ :=
    (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hz_range
  let cp : F → ℝ := fun i ↦ max (w i) 0
  let cm : F → ℝ := fun i ↦ max (-w i) 0
  have hcp_nonneg : ∀ i, 0 ≤ cp i := fun i ↦ le_max_right _ _
  have hcm_nonneg : ∀ i, 0 ≤ cm i := fun i ↦ le_max_right _ _
  have hw_split : ∀ i, w i = cp i - cm i := fun i ↦ by
    dsimp only [cp, cm]
    rcases le_total 0 (w i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  let P : ℝ := ∑ i ∈ s, cp i
  let Q : ℝ := ∑ i ∈ s, cm i
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ hcp_nonneg i
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ hcm_nonneg i
  have hz_vsub : z - y₀ = ∑ i ∈ s, w i • ((i : E) - y₀) := by
    rw [hzw, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s w
      Subtype.val hw1 y₀, vadd_eq_add, add_sub_cancel_right, Finset.weightedVSubOfPoint_apply]
    rfl
  have hbal : z + P • y₀ + ∑ i ∈ s, cm i • (i : E) =
      (1 + Q) • y₀ + ∑ i ∈ s, cp i • (i : E) := by
    have hsum_split : ∑ i ∈ s, w i • ((i : E) - y₀) =
        (∑ i ∈ s, cp i • (i : E) - P • y₀) - (∑ i ∈ s, cm i • (i : E) - Q • y₀) := by
      simp only [hw_split, sub_smul, smul_sub, Finset.sum_sub_distrib, P, Q, Finset.sum_smul]
      abel
    have h1 : z - y₀ =
        (∑ i ∈ s, cp i • (i : E) - P • y₀) - (∑ i ∈ s, cm i • (i : E) - Q • y₀) :=
      hz_vsub.trans hsum_split
    have h2 : z + P • y₀ + ∑ i ∈ s, cm i • (i : E) -
        ((1 + Q) • y₀ + ∑ i ∈ s, cp i • (i : E)) = 0 := by
      calc
        z + P • y₀ + ∑ i ∈ s, cm i • (i : E) - ((1 + Q) • y₀ + ∑ i ∈ s, cp i • (i : E))
            = (z - y₀) - ((∑ i ∈ s, cp i • (i : E) - P • y₀) -
                (∑ i ∈ s, cm i • (i : E) - Q • y₀)) := by
              rw [add_smul, one_smul]
              abel
        _ = 0 := sub_eq_zero.mpr h1
    exact sub_eq_zero.mp h2
  by_cases hPQ : P + Q = 0
  · have hP0 : P = 0 := by linarith
    have hQ0 : Q = 0 := by linarith
    have hcp0 : ∀ i ∈ s, cp i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hcp_nonneg i).mp hP0
    have hcm0 : ∀ i ∈ s, cm i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hcm_nonneg i).mp hQ0
    have hsum_cp : ∑ i ∈ s, cp i • (i : E) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hcp0 i hi]
    have hsum_cm : ∑ i ∈ s, cm i • (i : E) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hcm0 i hi]
    rw [hP0, hQ0, hsum_cp, hsum_cm] at hbal
    simp only [zero_smul, add_zero, one_smul] at hbal
    rwa [hbal]
  · have hPQ_pos : 0 < P + Q := lt_of_le_of_ne (add_nonneg hP_nonneg hQ_nonneg) (Ne.symm hPQ)
    let T : ℝ := 1 + P + Q
    have hT_pos : 0 < T := by linarith
    let s' : Finset (Option F) := insert none (s.image some)
    have hnotmem : (none : Option F) ∉ s.image some := by simp
    have hinj : Set.InjOn (Option.some : F → Option F) (s : Set F) :=
      fun _ _ _ _ h ↦ Option.some.inj h
    let pts : Option F → E := fun a ↦ match a with | none => y₀ | some i => (i : E)
    let wr : Option F → ℝ := fun a ↦ match a with | none => (1 + Q) / T | some i => cp i / T
    have hwr_nonneg : ∀ a ∈ s', 0 ≤ wr a := by
      intro a _
      cases a with
      | none => exact div_nonneg (by linarith) hT_pos.le
      | some i => exact div_nonneg (hcp_nonneg i) hT_pos.le
    have hwr_sum : ∑ a ∈ s', wr a = 1 := by
      simp only [s', Finset.sum_insert hnotmem, Finset.sum_image hinj, wr]
      rw [← Finset.sum_div, ← add_div]
      change (1 + Q + P) / T = 1
      have hnum : 1 + Q + P = T := by dsimp [T]; ring
      rw [hnum, div_self hT_pos.ne']
    have hpts_mem : ∀ a ∈ s', pts a ∈ F := by
      intro a _
      cases a with
      | none => exact hy₀
      | some i => exact i.2
    let w_rhs : E := ∑ a ∈ s', wr a • pts a
    have hw_rhs_mem : w_rhs ∈ F := hF.convex.sum_mem hwr_nonneg hwr_sum hpts_mem
    have hw_rhs_eq : w_rhs = ((1 + Q) / T) • y₀ + ∑ i ∈ s, (cp i / T) • (i : E) := by
      simp only [w_rhs, s', Finset.sum_insert hnotmem, Finset.sum_image hinj, wr, pts]
    let wl : Option F → ℝ := fun a ↦ match a with | none => P / (P + Q) | some i => cm i / (P + Q)
    have hwl_nonneg : ∀ a ∈ s', 0 ≤ wl a := by
      intro a _
      cases a with
      | none => exact div_nonneg hP_nonneg hPQ_pos.le
      | some i => exact div_nonneg (hcm_nonneg i) hPQ_pos.le
    have hwl_sum : ∑ a ∈ s', wl a = 1 := by
      simp only [s', Finset.sum_insert hnotmem, Finset.sum_image hinj, wl]
      rw [← Finset.sum_div, ← add_div]
      change (P + Q) / (P + Q) = 1
      exact div_self hPQ_pos.ne'
    let v_lhs : E := ∑ a ∈ s', wl a • pts a
    have hv_lhs_mem : v_lhs ∈ F := hF.convex.sum_mem hwl_nonneg hwl_sum hpts_mem
    have hv_lhs_eq : v_lhs = (P / (P + Q)) • y₀ + ∑ i ∈ s, (cm i / (P + Q)) • (i : E) := by
      simp only [v_lhs, s', Finset.sum_insert hnotmem, Finset.sum_image hinj, wl, pts]
    have hseg : w_rhs ∈ openSegment ℝ z v_lhs := by
      refine ⟨1 / T, (P + Q) / T, div_pos one_pos hT_pos, div_pos hPQ_pos hT_pos, ?_, ?_⟩
      · rw [← add_div]
        have : 1 + (P + Q) = T := by dsimp [T]; ring
        rw [this, div_self hT_pos.ne']
      · rw [hv_lhs_eq, hw_rhs_eq, smul_add, smul_smul, Finset.smul_sum]
        have h1 : ((P + Q) / T) * (P / (P + Q)) = P / T := by
          field_simp [hPQ_pos.ne', hT_pos.ne']
        have h2 : ∀ i ∈ s, ((P + Q) / T) • (cm i / (P + Q)) • (i : E) = (cm i / T) • (i : E) := by
          intro i _
          rw [smul_smul]
          congr 1
          field_simp [hPQ_pos.ne', hT_pos.ne']
        rw [h1, Finset.sum_congr rfl h2]
        have hscale : (1 / T) • (z + P • y₀ + ∑ i ∈ s, cm i • (i : E)) =
            (1 / T) • ((1 + Q) • y₀ + ∑ i ∈ s, cp i • (i : E)) :=
          congrArg ((1 / T) • ·) hbal
        simp only [smul_add, smul_smul, Finset.smul_sum, one_div_mul_eq_div] at hscale
        simpa [add_assoc] using hscale
    exact hF.isExtreme.left_mem_of_mem_openSegment hzC (hFC hv_lhs_mem) hw_rhs_mem hseg

/-- Characterization of convex faces of a convex set `C`: a subset `F ⊆ C` is a convex face of `C`
if and only if `(affineSpan ℝ F : Set E) ∩ C = F` and `C \ F` is convex. -/
theorem isConvexFace_iff_affineSpan_inter_and_convex_sdiff
    {C F : Set E} (hC : Convex ℝ C) (hFC : F ⊆ C) :
    Set.IsConvexFace C F ↔ (affineSpan ℝ F : Set E) ∩ C = F ∧ Convex ℝ (C \ F) := by
  constructor
  · intro hF
    refine ⟨Subset.antisymm (affineSpan_inter_subset_of_isConvexFace hFC hF) ?_, ?_⟩
    · exact subset_inter (subset_affineSpan ℝ F) hFC
    · intro x hx y hy a b ha hb hab
      refine ⟨hC hx.1 hy.1 ha hb hab, fun hmem ↦ ?_⟩
      by_cases ha0 : a = 0
      · subst ha0
        simp only [zero_add] at hab
        subst hab
        simp only [zero_smul, zero_add, one_smul] at hmem
        exact hy.2 hmem
      · by_cases hb0 : b = 0
        · subst hb0
          simp only [add_zero] at hab
          subst hab
          simp only [zero_smul, add_zero, one_smul] at hmem
          exact hx.2 hmem
        · have hseg : a • x + b • y ∈ openSegment ℝ x y :=
            ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, rfl⟩
          exact hx.2 (hF.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hmem hseg)
  · rintro ⟨haff, hdiff⟩
    refine Set.isConvexFace_iff.2 ⟨?_, ⟨hFC, ?_⟩⟩
    · rw [← haff]
      exact (affineSpan ℝ F).convex.inter hC
    · intro x hxC y hyC z hzF hzxy
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzxy
      by_cases hxF : x ∈ F
      · exact hxF
      · exfalso
        by_cases hyF : y ∈ F
        · have hz_aff : a • x + b • y ∈ affineSpan ℝ F := subset_affineSpan ℝ F hzF
          have hy_aff : y ∈ affineSpan ℝ F := subset_affineSpan ℝ F hyF
          have hdir : y -ᵥ (a • x + b • y) ∈ (affineSpan ℝ F).direction :=
            AffineSubspace.vsub_mem_direction hy_aff hz_aff
          have hvadd : ((-b / a) • (y -ᵥ (a • x + b • y))) +ᵥ (a • x + b • y) ∈
              affineSpan ℝ F :=
            AffineSubspace.vadd_mem_of_mem_direction
              ((affineSpan ℝ F).direction.smul_mem (-b / a) hdir) hz_aff
          have hval : ((-b / a) • (y -ᵥ (a • x + b • y))) +ᵥ (a • x + b • y) = x := by
            rw [vsub_eq_sub, vadd_eq_add, smul_sub, smul_add, smul_smul, smul_smul]
            have h1 : (-b / a) * a = -b := div_mul_cancel₀ (-b) ha.ne'
            have hab' : b = 1 - a := by linarith
            calc
              (-b / a) • y - ((-b / a * a) • x + (-b / a * b) • y) + (a • x + b • y)
                  = (b + a) • x + (-b / a - -b / a * b + b) • y := by
                    rw [h1]; module
              _ = x := by
                    have hba : b + a = 1 := by linarith
                    have hcy : -b / a - -b / a * b + b = 0 := by
                      rw [hab']
                      field_simp [ha.ne']
                      ring
                    rw [hba, hcy, one_smul, zero_smul, add_zero]
          rw [hval] at hvadd
          exact hxF (haff ▸ ⟨hvadd, hxC⟩)
        · exact (hdiff ⟨hxC, hxF⟩ ⟨hyC, hyF⟩ ha.le hb.le hab).2 hzF

/-- An affine subspace `L` is an affine supporting subspace of a convex set `C` if and only if
`(L : Set E) ∩ C` is a convex face of `C`. -/
theorem isAffineSupportingSubspace_iff_inter_isConvexFace
    {C : Set E} (hC : Convex ℝ C) (L : AffineSubspace ℝ E) :
    IsAffineSupportingSubspace C L ↔ Set.IsConvexFace C ((L : Set E) ∩ C) := by
  have hsdiff : C \ ((L : Set E) ∩ C) = C \ (L : Set E) := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [isAffineSupportingSubspace_iff,
    isConvexFace_iff_affineSpan_inter_and_convex_sdiff hC inter_subset_right, hsdiff]
  refine ⟨fun h ↦ ⟨Subset.antisymm ?_
    (subset_inter (subset_affineSpan ℝ _) inter_subset_right), h⟩, fun h ↦ h.2⟩
  have hle : affineSpan ℝ ((L : Set E) ∩ C) ≤ L := affineSpan_le.mpr inter_subset_left
  exact inter_subset_inter_left C hle

/-- A subset `F ⊆ C` of a convex set `C` is a convex face of `C` if and only if
`F = (L : Set E) ∩ C` for some affine supporting subspace `L` of `C`. -/
theorem isConvexFace_iff_exists_isAffineSupportingSubspace
    {C F : Set E} (hC : Convex ℝ C) (hFC : F ⊆ C) :
    Set.IsConvexFace C F ↔
      ∃ L : AffineSubspace ℝ E, IsAffineSupportingSubspace C L ∧ F = (L : Set E) ∩ C := by
  constructor
  · intro hF
    refine ⟨affineSpan ℝ F, ?_, ?_⟩
    · have h := (isConvexFace_iff_affineSpan_inter_and_convex_sdiff hC hFC).mp hF
      rw [isAffineSupportingSubspace_iff]
      have hsdiff : C \ (affineSpan ℝ F : Set E) = C \ F := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨hxC, hx_aff⟩
          exact ⟨hxC, fun hxF ↦ hx_aff (subset_affineSpan ℝ F hxF)⟩
        · rintro ⟨hxC, hxF⟩
          exact ⟨hxC, fun hx_aff ↦ hxF (h.1 ▸ ⟨hx_aff, hxC⟩)⟩
      rw [hsdiff]
      exact h.2
    · exact ((isConvexFace_iff_affineSpan_inter_and_convex_sdiff hC hFC).mp hF).1.symm
  · rintro ⟨L, hL, rfl⟩
    exact (isAffineSupportingSubspace_iff_inter_isConvexFace hC L).mp hL

/-- Helper: when `S - S ⊆ U` and `x ∈ S`, `(U : Set E) + S = (U : Set E) + {x}`. -/
private theorem submodule_add_set_eq_add_singleton {U : Submodule ℝ E} {S : Set E}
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

/-- Affine slices preserve supporting subspaces: if `U ∈ supportingSubspacesAt C S` and
`S - S ⊆ V`, then `U ⊓ V ∈ supportingSubspacesAt (C ∩ ((V : Set E) + S)) S`. -/
theorem inf_mem_supportingSubspacesAt_inter
    {C S : Set E} {U : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt C S)
    {V : Submodule ℝ E} (hSV : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ V) :
    U ⊓ V ∈ supportingSubspacesAt (C ∩ ((V : Set E) + S)) S := by
  rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff] at hU ⊢
  refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ ⟨hU.1 s₁ hs₁ s₂ hs₂, hSV s₁ hs₁ s₂ hs₂⟩, fun s hs ↦ ?_⟩
  rw [isAffineSupportingSubspace_iff]
  have hVS : (V : Set E) + S = (AffineSubspace.mk' s V : Set E) := by
    rw [submodule_add_set_eq_add_singleton hSV hs]
    ext y
    simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff, AffineSubspace.mem_mk',
      vsub_eq_sub]
    constructor
    · rintro ⟨v, hv, z, rfl, rfl⟩
      simpa using hv
    · intro hy
      exact ⟨y - s, hy, s, rfl, sub_add_cancel y s⟩
  have hsdiff : (C ∩ ((V : Set E) + S)) \ (AffineSubspace.mk' s (U ⊓ V) : Set E) =
      (C \ (AffineSubspace.mk' s U : Set E)) ∩ (AffineSubspace.mk' s V : Set E) := by
    rw [hVS]
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    have hmem_inf : y ∈ (AffineSubspace.mk' s (U ⊓ V) : Set E) ↔
        y ∈ (AffineSubspace.mk' s U : Set E) ∧ y ∈ (AffineSubspace.mk' s V : Set E) := by
      rw [SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe,
        AffineSubspace.mem_mk', AffineSubspace.mem_mk', AffineSubspace.mem_mk']
      rfl
    tauto
  rw [hsdiff]
  exact (isAffineSupportingSubspace_iff.mp (hU.2 s hs)).inter (AffineSubspace.mk' s V).convex

end FacesAndSupportingSubspaces

/-! ### Nested normal cones, induction of supporting subspaces, and completeness -/

section NestedNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nested normal cones at points in the intrinsic interior agree with the set nested normal cone:
for `x ∈ intrinsicInterior ℝ S`, `nestedNormalCone C S U = pointNestedNormalCone C x U`. -/
theorem nestedNormalCone_eq_pointNestedNormalCone_of_mem_intrinsicInterior
    {C S : Set E} (hSC : S ⊆ C)
    {U : Submodule ℝ E} (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U)
    {x : E} (hx : x ∈ intrinsicInterior ℝ S) :
    nestedNormalCone C S U = pointNestedNormalCone C x U := by
  have hxS : x ∈ S := intrinsicInterior_subset hx
  have hxC : x ∈ C := hSC hxS
  have hUS : (U : Set E) + S = (U : Set E) + {x} :=
    submodule_add_set_eq_add_singleton hSU hxS
  ext v
  simp only [mem_nestedNormalCone_iff, mem_pointNestedNormalCone_iff]
  refine ⟨fun ⟨hvU, h⟩ ↦ ⟨hxC, hvU, fun c hc ↦ ?_⟩, fun ⟨_, hvU, h⟩ ↦ ⟨hvU, fun c hc s hs ↦ ?_⟩⟩
  · rw [← hUS] at hc
    exact h c hc x hxS
  · have hs_le : ∀ s' ∈ S, inner ℝ (s' - x) v ≤ 0 := by
      intro s' hs'
      have hs'_mem : s' ∈ C ∩ ((U : Set E) + {x}) := by
        refine ⟨hSC hs', ?_⟩
        rw [← hUS]
        exact ⟨0, U.zero_mem, s', hs', zero_add s'⟩
      exact h s' hs'_mem
    have hs_eq : inner ℝ (s - x) v = 0 := by
      have hdir : s - x ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs) (subset_affineSpan ℝ S hxS)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hdir
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let ε : ℝ := -(δ / 2)
      have hε_neg : ε < 0 := by dsimp [ε]; linarith
      have hε_dist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        dsimp [ε]
        rw [abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hs'_mem : x + ε • (s - x) ∈ S := hδ hε_dist
      have hs'_le : inner ℝ ((x + ε • (s - x)) - x) v ≤ 0 := hs_le _ hs'_mem
      rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hs'_le
      have h_ge : 0 ≤ ε * inner ℝ (s - x) v :=
        mul_nonneg_of_nonpos_of_nonpos hε_neg.le (hs_le s hs)
      have hmul0 : ε * inner ℝ (s - x) v = 0 := le_antisymm hs'_le h_ge
      exact (mul_eq_zero.mp hmul0).resolve_left hε_neg.ne
    rw [hUS] at hc
    have hc_le : inner ℝ (c - x) v ≤ 0 := h c hc
    have hcs : c - s = (c - x) - (s - x) := by abel
    rw [hcs, inner_sub_left, hs_eq, sub_zero]
    exact hc_le

/-- Every vector in `nestedNormalCone C S U` lies in `U` and is orthogonal to `s₁ - s₂` for all
`s₁, s₂ ∈ S`. -/
theorem nestedNormalCone_subset_orthogonal
    {C S : Set E} {U : Submodule ℝ E} (hSC : S ⊆ C)
    (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U) :
    ∀ v ∈ nestedNormalCone C S U, v ∈ U ∧ ∀ s₁ ∈ S, ∀ s₂ ∈ S, inner ℝ v (s₁ - s₂) = 0 := by
  intro v hv
  rw [mem_nestedNormalCone_iff] at hv
  refine ⟨hv.1, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have h1 : s₁ ∈ C ∩ ((U : Set E) + S) :=
    ⟨hSC hs₁, ⟨s₁ - s₂, hSU s₁ hs₁ s₂ hs₂, s₂, hs₂, sub_add_cancel s₁ s₂⟩⟩
  have h2 : s₂ ∈ C ∩ ((U : Set E) + S) :=
    ⟨hSC hs₂, ⟨s₂ - s₁, hSU s₂ hs₂ s₁ hs₁, s₁, hs₁, sub_add_cancel s₂ s₁⟩⟩
  have hle1 : inner ℝ v (s₁ - s₂) ≤ 0 := by
    rw [real_inner_comm]
    exact hv.2 s₁ h1 s₂ hs₂
  have hle2 : inner ℝ v (s₂ - s₁) ≤ 0 := by
    rw [real_inner_comm]
    exact hv.2 s₂ h2 s₁ hs₁
  rw [← neg_sub s₁ s₂, inner_neg_right] at hle2
  linarith

/-- When `S = C ∩ ((U : Set E) + S)`, `nestedNormalCone C S U` coincides with the intersection of
`U` and the orthogonal complement of `S - S`. -/
theorem nestedNormalCone_eq_orthogonal_of_inter_eq
    {C S : Set E} {U : Submodule ℝ E} (hSC : S ⊆ C)
    (hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U) (hS_eq : S = C ∩ ((U : Set E) + S)) :
    ∀ v : E, v ∈ nestedNormalCone C S U ↔ v ∈ U ∧ ∀ s₁ ∈ S, ∀ s₂ ∈ S, inner ℝ v (s₁ - s₂) = 0 := by
  intro v
  refine ⟨nestedNormalCone_subset_orthogonal hSC hSU v, ?_⟩
  rintro ⟨hvU, horth⟩
  rw [mem_nestedNormalCone_iff]
  refine ⟨hvU, fun c hc s hs ↦ ?_⟩
  rw [← hS_eq] at hc
  rw [real_inner_comm, horth c hc s hs]

/-- If `v ∈ nestedNormalCone C S U`, `V ∈ supportingSubspacesAt C S`, and `V ≤ U`, then
`V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ ∈ supportingSubspacesAt C S`. -/
theorem inf_orthogonal_mem_supportingSubspacesAt
    {C S : Set E} (hC : Convex ℝ C) (hSC : S ⊆ C)
    {U V : Submodule ℝ E} {v : E} (hv : v ∈ nestedNormalCone C S U)
    (hV : V ∈ supportingSubspacesAt C S) (hVU : V ≤ U) :
    V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ ∈ supportingSubspacesAt C S := by
  rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff] at hV ⊢
  have hSU : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ - s₂ ∈ U := fun s₁ hs₁ s₂ hs₂ ↦ hVU (hV.1 s₁ hs₁ s₂ hs₂)
  have horth := (nestedNormalCone_subset_orthogonal hSC hSU v hv).2
  refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ ⟨hV.1 s₁ hs₁ s₂ hs₂, ?_⟩, fun s hs ↦ ?_⟩
  · change s₁ - s₂ ∈ (ℝ ∙ v)ᗮ
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth s₁ hs₁ s₂ hs₂)
  · by_cases hv0 : v = 0
    · subst hv0
      have hspan0 : Submodule.span ℝ ({(0 : E)} : Set E) = ⊥ :=
        Submodule.span_singleton_eq_bot.mpr rfl
      rw [hspan0, Submodule.bot_orthogonal_eq_top, inf_top_eq]
      exact hV.2 s hs
    · let LV := AffineSubspace.mk' s V
      let LW := AffineSubspace.mk' s (V ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ)
      have hFV : Set.IsConvexFace C ((LV : Set E) ∩ C) :=
        (isAffineSupportingSubspace_iff_inter_isConvexFace hC LV).mp (hV.2 s hs)
      rw [isAffineSupportingSubspace_iff_inter_isConvexFace hC LW]
      have hexp : IsExposedFace ((LV : Set E) ∩ C) ((LW : Set E) ∩ C) := by
        rw [isExposedFace_iff]
        refine ⟨v, hv0, ?_⟩
        ext y
        simp only [mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_inf,
          mem_ofPred_eq, LV, LW]
        simp only [vsub_eq_sub]
        have horth_iff : y - s ∈ (Submodule.span ℝ ({v} : Set E))ᗮ ↔ inner ℝ v (y - s) = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right
        rw [horth_iff]
        constructor
        · rintro ⟨⟨hyV, hyv⟩, hyC⟩
          refine ⟨⟨hyV, hyC⟩, fun z ⟨hzV, hzC⟩ ↦ ?_⟩
          have hz_mem : z ∈ C ∩ ((U : Set E) + S) :=
            ⟨hzC, ⟨z - s, hVU hzV, s, hs, sub_add_cancel z s⟩⟩
          have hz_le : inner ℝ (z - s) v ≤ 0 :=
            (mem_nestedNormalCone_iff.mp hv).2 z hz_mem s hs
          rw [inner_sub_left, sub_nonpos] at hz_le
          have hyv' : inner ℝ y v = inner ℝ s v := by
            rw [← sub_eq_zero, ← inner_sub_left, real_inner_comm]
            exact hyv
          linarith
        · rintro ⟨⟨hyV, hyC⟩, hmax⟩
          refine ⟨⟨hyV, ?_⟩, hyC⟩
          have hy_mem : y ∈ C ∩ ((U : Set E) + S) :=
            ⟨hyC, ⟨y - s, hVU hyV, s, hs, sub_add_cancel y s⟩⟩
          have hy_le : inner ℝ (y - s) v ≤ 0 :=
            (mem_nestedNormalCone_iff.mp hv).2 y hy_mem s hs
          rw [inner_sub_left, sub_nonpos] at hy_le
          have hs_mem : s ∈ (LV : Set E) ∩ C := by
            simp [LV, sub_self, V.zero_mem, hSC hs]
          have hs_le : inner ℝ s v ≤ inner ℝ y v := hmax s hs_mem
          rw [real_inner_comm, inner_sub_left, sub_eq_zero]
          exact le_antisymm hy_le hs_le
      exact hFV.trans (hexp.isConvexFace hFV.convex)

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Helper: given `U, V ∈ supportingSubspacesAt C S` with `U < V`, there exists a nonzero nested
normal `v ∈ nestedNormalCone C S V` orthogonal to `U`. -/
private theorem exists_nestedNormal_orthogonal_of_lt
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C)
    {U V : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt C S)
    (hV : V ∈ supportingSubspacesAt C S) (hUV : U < V) :
    ∃ v ∈ nestedNormalCone C S V, v ≠ 0 ∧ U ≤ (Submodule.span ℝ ({v} : Set E))ᗮ := by
  obtain ⟨s₀, hs₀⟩ := hSne
  have hU_prop := (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hU))
  have hV_prop := (isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hV))
  let C' : Set E := C ∩ ((V : Set E) + S)
  have hVS : (V : Set E) + S = (AffineSubspace.mk' s₀ V : Set E) := by
    rw [submodule_add_set_eq_add_singleton hV_prop.1 hs₀]
    ext y
    simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff, AffineSubspace.mem_mk',
      vsub_eq_sub]
    constructor
    · rintro ⟨v, hv, z, rfl, rfl⟩; simpa using hv
    · intro hy; exact ⟨y - s₀, hy, s₀, rfl, sub_add_cancel y s₀⟩
  have hC'_conv : Convex ℝ C' := by
    dsimp [C']
    rw [hVS]
    exact hC.inter (AffineSubspace.mk' s₀ V).convex
  have hSC' : S ⊆ C' := fun s hs ↦
    ⟨hSC hs, ⟨s - s₀, hV_prop.1 s hs s₀ hs₀, s₀, hs₀, sub_add_cancel s s₀⟩⟩
  have hU_in_C' : U ∈ supportingSubspacesAt C' S := by
    have hinf := inf_mem_supportingSubspacesAt_inter hU hV_prop.1
    rwa [inf_eq_left.mpr hUV.le] at hinf
  let LU := AffineSubspace.mk' s₀ U
  let FU : Set E := (LU : Set E) ∩ C'
  have hFU_face : Set.IsConvexFace C' FU :=
    (isAffineSupportingSubspace_iff_inter_isConvexFace hC'_conv LU).mp
      ((isSupportingSubspaceAt_iff.mp (mem_supportingSubspacesAt_iff.mp hU_in_C')).2 s₀ hs₀)
  have hs₀_FU : s₀ ∈ FU := ⟨by simp [LU], hSC' hs₀⟩
  let p : E →ₗ[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E) - U.starProjection.toLinearMap
  have hp_apply : ∀ y : E, p y = y - U.starProjection y := fun _ ↦ rfl
  have hp_mem_orth : ∀ y : E, p y ∈ Uᗮ := fun y ↦ U.sub_starProjection_mem_orthogonal y
  have hp_eq_zero_iff : ∀ y : E, p y = 0 ↔ y ∈ U := by
    intro y
    rw [hp_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  let x₀ : E := p s₀
  have hLU_iff_p : ∀ y : E, y ∈ (LU : Set E) ↔ p y = x₀ := by
    intro y
    dsimp [LU]
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, ← hp_eq_zero_iff, map_sub,
      sub_eq_zero]
  let C_bar : Set E := p '' C'
  have hC_bar_conv : Convex ℝ C_bar := hC'_conv.linear_image p
  have hx₀_C_bar : x₀ ∈ C_bar := ⟨s₀, hs₀_FU.2, rfl⟩
  let W₀ : Submodule ℝ E := V ⊓ Uᗮ
  have hC_bar_sub : C_bar ⊆ (AffineSubspace.mk' x₀ W₀ : Set E) := by
    rintro _ ⟨c, ⟨_, hcVS⟩, rfl⟩
    rw [hVS, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hcVS
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have hpc : p c - x₀ = p (c - s₀) := by simp [x₀]
    rw [hpc]
    refine ⟨?_, hp_mem_orth _⟩
    rw [hp_apply]
    exact V.sub_mem hcVS (hUV.le (U.starProjection_apply_mem _))
  by_cases hC_bar_sub_singleton : C_bar ⊆ {x₀}
  · have hW₀_nontriv : ∃ v₀ ∈ W₀, v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hW₀_bot : W₀ = ⊥ := (Submodule.eq_bot_iff W₀).mpr hall
      have hV_le_U : V ≤ U := by
        intro y hyV
        have hpy : p y ∈ W₀ := by
          rw [hp_apply]
          exact ⟨V.sub_mem hyV (hUV.le (U.starProjection_apply_mem y)), hp_mem_orth y⟩
        rw [hW₀_bot, Submodule.mem_bot, hp_eq_zero_iff] at hpy
        exact hpy
      exact hUV.not_ge hV_le_U
    obtain ⟨v₀, hv₀W, hv₀_ne⟩ := hW₀_nontriv
    refine ⟨v₀, ?_, hv₀_ne, ?_⟩
    · rw [mem_nestedNormalCone_iff]
      refine ⟨hv₀W.1, fun c hc s hs ↦ ?_⟩
      have hpc_eq : p c = x₀ := mem_singleton_iff.mp (hC_bar_sub_singleton ⟨c, hc, rfl⟩)
      have hps_eq : p s = x₀ := mem_singleton_iff.mp (hC_bar_sub_singleton ⟨s, hSC' hs, rfl⟩)
      have hcs_U : c - s ∈ U := by
        rw [← hp_eq_zero_iff, map_sub, hpc_eq, hps_eq, sub_self]
      exact le_of_eq ((Submodule.mem_orthogonal U v₀).mp hv₀W.2 (c - s) hcs_U)
    · intro u hu
      change u ∈ (ℝ ∙ v₀)ᗮ
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((Submodule.mem_orthogonal U v₀).mp hv₀W.2 u hu)
  · have hx₀_not_int : x₀ ∉ intrinsicInterior ℝ C_bar := by
      intro hx₀_int
      rw [not_subset] at hC_bar_sub_singleton
      obtain ⟨z_bar, hz_bar_mem, hz_bar_ne⟩ := hC_bar_sub_singleton
      rw [mem_singleton_iff] at hz_bar_ne
      have hdir : z_bar - x₀ ∈ (affineSpan ℝ C_bar).direction :=
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ C_bar hz_bar_mem) (subset_affineSpan ℝ C_bar hx₀_C_bar)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀_int hdir
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let ε : ℝ := -(δ / 2)
      have hε_neg : ε < 0 := by dsimp [ε]; linarith
      have hε_dist : dist ε 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        dsimp [ε]
        rw [abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hy_bar_mem : x₀ + ε • (z_bar - x₀) ∈ C_bar := hδ hε_dist
      obtain ⟨y, hyC', hpy⟩ := hy_bar_mem
      obtain ⟨z, hzC', hpz⟩ := hz_bar_mem
      let η : ℝ := -ε
      have hη_pos : 0 < η := neg_pos.mpr hε_neg
      let a : ℝ := 1 / (1 + η)
      let b : ℝ := η / (1 + η)
      have ha_pos : 0 < a := div_pos one_pos (by linarith)
      have hb_pos : 0 < b := div_pos hη_pos (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, div_self (by linarith)]
      let w : E := a • y + b • z
      have hw_seg : w ∈ openSegment ℝ y z := ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
      have hw_C' : w ∈ C' := hC'_conv hyC' hzC' ha_pos.le hb_pos.le hab
      have hpw : p w = x₀ := by
        simp only [w, map_add, map_smul, hpy, hpz]
        have hε_eq : ε = -η := (neg_neg ε).symm
        rw [hε_eq]
        calc
          a • (x₀ + (-η) • (z_bar - x₀)) + b • z_bar
              = (a + a * η) • x₀ + (b - a * η) • z_bar := by module
          _ = x₀ := by
                have h1 : a + a * η = 1 := by
                  dsimp [a]; field_simp [(by linarith : 1 + η ≠ 0)]
                have h2 : b - a * η = 0 := by
                  dsimp [a, b]; ring
                rw [h1, h2, one_smul, zero_smul, add_zero]
      have hw_FU : w ∈ FU := ⟨(hLU_iff_p w).mpr hpw, hw_C'⟩
      have hz_FU : z ∈ FU :=
        hFU_face.isExtreme.right_mem_of_mem_openSegment hyC' hzC' hw_FU hw_seg
      have hpz_eq : p z = x₀ := (hLU_iff_p z).mp hz_FU.1
      exact hz_bar_ne (hpz.symm.trans hpz_eq)
    let K : Set W₀ := {w : W₀ | x₀ + (w : E) ∈ C_bar}
    have hK_conv : Convex ℝ K := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change x₀ + ((a • w₁ + b • w₂ : W₀) : E) ∈ C_bar
      have hsplit : x₀ + ((a • w₁ + b • w₂ : W₀) : E) =
          a • (x₀ + (w₁ : E)) + b • (x₀ + (w₂ : E)) := by
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
        calc
          x₀ + (a • (w₁ : E) + b • (w₂ : E)) = (a + b) • x₀ + a • (w₁ : E) + b • (w₂ : E) := by
            rw [hab, one_smul, add_assoc]
          _ = (a • x₀ + a • (w₁ : E)) + (b • x₀ + b • (w₂ : E)) := by
            rw [add_smul]; abel
      rw [hsplit]
      exact hC_bar_conv hw₁ hw₂ ha hb hab
    have h0_K : (0 : W₀) ∈ K := by simpa [K] using hx₀_C_bar
    let φ : W₀ →ᵃⁱ[ℝ] E :=
      { toFun := fun w ↦ x₀ + (w : E)
        linear := W₀.subtypeₗᵢ
        map_vadd' := fun w₁ w₂ ↦ by simp [add_assoc, add_comm, add_left_comm]
        norm_map := fun _ ↦ rfl }
    have hφ_image : φ '' K = C_bar := by
      ext y
      simp only [mem_image, K, mem_ofPred_eq]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
      · have hyW : y - x₀ ∈ W₀ := by
          have hy' := hC_bar_sub hy
          simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hy'
        exact ⟨⟨y - x₀, hyW⟩, by simpa using hy, add_sub_cancel x₀ y⟩
    have h0_not_int_K : (0 : W₀) ∉ intrinsicInterior ℝ K := by
      intro h0_int
      have hx₀_mem : φ 0 ∈ φ '' intrinsicInterior ℝ K := ⟨0, h0_int, rfl⟩
      rw [← φ.intrinsicInterior_image, hφ_image] at hx₀_mem
      have hφ0 : φ 0 = x₀ := add_zero x₀
      rw [hφ0] at hx₀_mem
      exact hx₀_not_int hx₀_mem
    have hex_v₀ : ∃ v₀ : W₀, v₀ ≠ 0 ∧ ∀ w ∈ K, 0 ≤ inner ℝ v₀ w := by
      let M : Submodule ℝ W₀ := (affineSpan ℝ K).direction
      by_cases hM : M = ⊤
      · have hint_eq : intrinsicInterior ℝ K = interior K := by
          ext w
          rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds]
          have hall_aff : ∀ y : W₀, y ∈ affineSpan ℝ K := by
            intro y
            have h0_aff : (0 : W₀) ∈ affineSpan ℝ K := subset_affineSpan ℝ K h0_K
            have hy_dir : y -ᵥ (0 : W₀) ∈ (affineSpan ℝ K).direction := by
              change y -ᵥ (0 : W₀) ∈ M
              rw [hM]
              exact Submodule.mem_top
            simpa using AffineSubspace.vadd_mem_of_mem_direction hy_dir h0_aff
          refine ⟨fun h ↦ Filter.mem_of_superset h.2 fun y hy ↦ hy (hall_aff y),
            fun h ↦ ⟨hall_aff w, Filter.mem_of_superset h fun y hy _ ↦ hy⟩⟩
        rw [hint_eq] at h0_not_int_K
        obtain ⟨f, hf⟩ :=
          geometric_hahn_banach_point_open hK_conv.interior isOpen_interior h0_not_int_K
        let v₀ : W₀ := (InnerProductSpace.toDual ℝ W₀).symm f
        have hv₀_pos : ∀ w ∈ interior K, 0 < inner ℝ v₀ w := by
          intro w hw
          rw [InnerProductSpace.toDual_symm_apply]
          simpa using hf w hw
        have hint_ne : (interior K).Nonempty := by
          rw [← hint_eq]
          exact Set.Nonempty.intrinsicInterior hK_conv ⟨0, h0_K⟩
        obtain ⟨w_int, hw_int⟩ := hint_ne
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          have := hv₀_pos w_int hw_int
          simp [h0] at this
        refine ⟨v₀, hv₀_ne, fun w hwK ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        let t : ℝ := (-inner ℝ v₀ w) / (-inner ℝ v₀ w + inner ℝ v₀ w_int)
        have hw_int_pos : 0 < inner ℝ v₀ w_int := hv₀_pos w_int hw_int
        have hdenom_pos : 0 < -inner ℝ v₀ w + inner ℝ v₀ w_int := by linarith
        have ht_pos : 0 < t := div_pos (by linarith) hdenom_pos
        have ht_lt_one : t < 1 := by
          rw [div_lt_one hdenom_pos]
          linarith
        let z_mid : W₀ := (1 - t) • w + t • w_int
        have hz_mid_int : z_mid ∈ interior K :=
          hK_conv.openSegment_interior_self_subset_interior hw_int hwK
            ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt_one, add_sub_cancel t 1, by simp [z_mid, add_comm]⟩
        have hmid_pos : 0 < inner ℝ v₀ z_mid := hv₀_pos z_mid hz_mid_int
        have hmid_zero : inner ℝ v₀ z_mid = 0 := by
          dsimp [z_mid, t]
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          have h1 : (1 - -inner ℝ v₀ w / (-inner ℝ v₀ w + inner ℝ v₀ w_int)) * inner ℝ v₀ w +
              (-inner ℝ v₀ w / (-inner ℝ v₀ w + inner ℝ v₀ w_int)) * inner ℝ v₀ w_int = 0 := by
            field_simp [hdenom_pos.ne']
            ring
          exact h1
        linarith
      · have hM_orth_ne : Mᗮ ≠ ⊥ := by
          intro hbot
          apply hM
          have h := Submodule.finrank_add_finrank_orthogonal M
          rw [hbot, finrank_bot, add_zero] at h
          exact Submodule.eq_top_of_finrank_eq h
        rw [Submodule.ne_bot_iff] at hM_orth_ne
        obtain ⟨v₀, hv₀M, hv₀_ne⟩ := hM_orth_ne
        refine ⟨v₀, hv₀_ne, fun w hwK ↦ ?_⟩
        have hwM : w ∈ M := by
          have h := AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ K hwK) (subset_affineSpan ℝ K h0_K)
          simpa [M] using h
        rw [real_inner_comm, (Submodule.mem_orthogonal M v₀).mp hv₀M w hwM]
    obtain ⟨v₀, hv₀_ne, hv₀_nonneg⟩ := hex_v₀
    refine ⟨-(v₀ : E), ?_, neg_ne_zero.mpr (Submodule.coe_eq_zero.not.mpr hv₀_ne), ?_⟩
    · rw [mem_nestedNormalCone_iff]
      refine ⟨V.neg_mem v₀.2.1, fun c hc s hs ↦ ?_⟩
      have hpc_mem : p c ∈ C_bar := ⟨c, hc, rfl⟩
      have hpcW : p c - x₀ ∈ W₀ := by
        have h := hC_bar_sub hpc_mem
        simpa [AffineSubspace.mem_mk', vsub_eq_sub] using h
      let wc : W₀ := ⟨p c - x₀, hpcW⟩
      have hwc_K : wc ∈ K := by
        change x₀ + (p c - x₀) ∈ C_bar
        simpa using hpc_mem
      have h_inner_ge : 0 ≤ inner ℝ (v₀ : E) (p c - x₀) := hv₀_nonneg wc hwc_K
      have hps_eq : p s = x₀ := by
        rw [← hLU_iff_p s]
        dsimp [LU]
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact hU_prop.1 s hs s₀ hs₀
      have hcs_decomp : c - s = U.starProjection c + (p c - x₀) + (-U.starProjection s) := by
        have hc_eq : U.starProjection c + p c = c := by simp [hp_apply]
        have hs_eq : U.starProjection s + p s = s := by simp [hp_apply]
        rw [← hps_eq]
        calc
          c - s = (U.starProjection c + p c) - (U.starProjection s + p s) := by rw [hc_eq, hs_eq]
          _ = U.starProjection c + (p c - p s) + (-U.starProjection s) := by abel
      have horth1 : inner ℝ (U.starProjection c) (v₀ : E) = 0 :=
        (Submodule.mem_orthogonal U (v₀ : E)).mp v₀.2.2 _ (U.starProjection_apply_mem c)
      have horth2 : inner ℝ (-U.starProjection s) (v₀ : E) = 0 := by
        rw [inner_neg_left, (Submodule.mem_orthogonal U (v₀ : E)).mp v₀.2.2 _
          (U.starProjection_apply_mem s), neg_zero]
      rw [inner_neg_right, hcs_decomp, inner_add_left, inner_add_left, horth1, horth2,
        zero_add, add_zero, real_inner_comm]
      linarith
    · intro u hu
      have hmem_orth : u ∈ (ℝ ∙ -(v₀ : E))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right,
          (Submodule.mem_orthogonal U (v₀ : E)).mp v₀.2.2 u hu, neg_zero]
      exact hmem_orth

/-- Helper: intersecting `W` with `(span {v})ᗮ` when `v ∈ W` and `v ≠ 0` drops `finrank` by 1. -/
private theorem finrank_inf_orthogonal_singleton_add_one
    {W : Submodule ℝ E} {v : E} (hvW : v ∈ W) (hv0 : v ≠ 0) :
    Module.finrank ℝ (↥(W ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ)) + 1 = Module.finrank ℝ W := by
  let L : Submodule ℝ E := ℝ ∙ v
  have hL_le : L ≤ W := Submodule.span_le.mpr (singleton_subset_iff.mpr hvW)
  have hsup : (W ⊓ Lᗮ) ⊔ L = W := by
    refine le_antisymm (sup_le inf_le_left hL_le) fun x hxW ↦ ?_
    let α : ℝ := inner ℝ v x / inner ℝ v v
    have hvv : inner ℝ v v ≠ 0 := inner_self_ne_zero.mpr hv0
    have hdecomp : x = (x - α • v) + α • v := (sub_add_cancel x (α • v)).symm
    rw [hdecomp]
    refine Submodule.add_mem_sup ⟨W.sub_mem hxW (W.smul_mem α hvW), ?_⟩
      (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩)
    change x - α • v ∈ (ℝ ∙ v)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
    dsimp [α]
    rw [div_mul_cancel₀ _ hvv, sub_self]
  have hinf : (W ⊓ Lᗮ) ⊓ L = ⊥ := by
    rw [inf_assoc, inf_comm Lᗮ L, Submodule.inf_orthogonal_eq_bot, inf_bot_eq]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ Lᗮ) L
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hdim
  exact hdim.symm

private theorem submodule_eq_of_le_of_finrank_eq
    {S₁ S₂ : Submodule ℝ E} (hle : S₁ ≤ S₂) (hd : Module.finrank ℝ S₁ = Module.finrank ℝ S₂) :
    S₁ = S₂ :=
  Submodule.eq_of_le_of_finrank_eq hle hd

/-- Completeness of nested normal chains: for any `U, V ∈ supportingSubspacesAt C S` with `U ≤ V`,
there is a maximal chain of supporting subspaces from `V` down to `U` of length
`finrank ℝ V - finrank ℝ U`, where each step intersects with the orthogonal complement of a
nonzero nested normal. -/
theorem exists_nestedNormal_chain
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C)
    {U V : Submodule ℝ E} (hU : U ∈ supportingSubspacesAt C S)
    (hV : V ∈ supportingSubspacesAt C S) (hUV : U ≤ V) :
    ∃ W : Fin (Module.finrank ℝ V - Module.finrank ℝ U + 1) → Submodule ℝ E,
      (∀ i, W i ∈ supportingSubspacesAt C S) ∧
      W 0 = V ∧
      W (Fin.last _) = U ∧
      ∀ i : Fin (Module.finrank ℝ V - Module.finrank ℝ U),
        ∃ v ∈ nestedNormalCone C S (W i.castSucc),
          v ≠ 0 ∧ W i.succ = W i.castSucc ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ := by
  classical
  let rk : Submodule ℝ E → ℕ := fun M ↦ Module.finrank ℝ M
  let k : ℕ := rk V - rk U
  have hfin_le : rk U ≤ rk V := Submodule.finrank_mono hUV
  let step : Submodule ℝ E → Submodule ℝ E := fun W ↦
    if h : W ∈ supportingSubspacesAt C S ∧ U < W then
      let v := Classical.choose (exists_nestedNormal_orthogonal_of_lt hC hSne hSC hU h.1 h.2)
      W ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ
    else W
  let seq : ℕ → Submodule ℝ E := Nat.rec V (fun _ W ↦ step W)
  have hseq_prop : ∀ n : ℕ,
      seq n ∈ supportingSubspacesAt C S ∧
      U ≤ seq n ∧
      (n ≤ k → rk (seq n) = rk V - n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hV, hUV, fun _ ↦ by simp [seq]⟩
    | succ n ih =>
      obtain ⟨hWn, hUWn, hdim⟩ := ih
      change step (seq n) ∈ supportingSubspacesAt C S ∧
        U ≤ step (seq n) ∧
        (n + 1 ≤ k → rk (step (seq n)) = rk V - (n + 1))
      rcases eq_or_lt_of_le hUWn with heq | hlt
      · have hcond : ¬ (seq n ∈ supportingSubspacesAt C S ∧ U < seq n) :=
          fun h ↦ heq.symm.not_gt h.2
        have hstep_eq : step (seq n) = seq n := by
          simp only [step, hcond, ↓reduceDIte]
        rw [hstep_eq]
        refine ⟨hWn, hUWn, fun hn1 ↦ ?_⟩
        exfalso
        have hdim_n := hdim (Nat.le_of_succ_le hn1)
        have hrank_eq : rk U = rk (seq n) := congrArg rk heq
        omega
      · have hcond : seq n ∈ supportingSubspacesAt C S ∧ U < seq n := ⟨hWn, hlt⟩
        let v := Classical.choose (exists_nestedNormal_orthogonal_of_lt hC hSne hSC hU hWn hlt)
        have hstep_eq : step (seq n) = seq n ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ := by
          simp only [step, hcond, and_self, ↓reduceDIte, v]
        have hv_spec := Classical.choose_spec
          (exists_nestedNormal_orthogonal_of_lt hC hSne hSC hU hWn hlt)
        rw [hstep_eq]
        refine ⟨inf_orthogonal_mem_supportingSubspacesAt hC hSC hv_spec.1 hWn le_rfl,
          le_inf hUWn hv_spec.2.2, fun hn1 ↦ ?_⟩
        have hv_mem : v ∈ seq n := (mem_nestedNormalCone_iff.mp hv_spec.1).1
        have hdrop : rk (seq n ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ) + 1 = rk (seq n) :=
          finrank_inf_orthogonal_singleton_add_one hv_mem hv_spec.2.1
        have hdim_n := hdim (Nat.le_of_succ_le hn1)
        omega
  refine ⟨fun i ↦ seq i.val, fun i ↦ (hseq_prop i.val).1, rfl, ?_, fun i ↦ ?_⟩
  · have hk_prop := hseq_prop k
    have hUk : U ≤ seq k := hk_prop.2.1
    have hdim_k : rk (seq k) = rk U := by
      have := hk_prop.2.2 le_rfl
      dsimp [k] at this ⊢
      omega
    exact (submodule_eq_of_le_of_finrank_eq hUk hdim_k.symm).symm
  · have hi_lt_k : i.val < k := i.isLt
    have hi_prop := hseq_prop i.val
    have hdim_i : rk (seq i.val) = rk V - i.val :=
      hi_prop.2.2 hi_lt_k.le
    have hlt : U < seq i.val := by
      have hlt_dim : rk U < rk (seq i.val) := by
        dsimp [k] at hi_lt_k; omega
      exact lt_of_le_of_ne hi_prop.2.1 fun heq ↦ by
        have : rk U = rk (seq i.val) := congrArg rk heq
        omega
    have hcond : seq i.val ∈ supportingSubspacesAt C S ∧ U < seq i.val := ⟨hi_prop.1, hlt⟩
    let v := Classical.choose (exists_nestedNormal_orthogonal_of_lt hC hSne hSC hU hi_prop.1 hlt)
    have hv_spec := Classical.choose_spec
      (exists_nestedNormal_orthogonal_of_lt hC hSne hSC hU hi_prop.1 hlt)
    refine ⟨v, hv_spec.1, hv_spec.2.1, ?_⟩
    change step (seq i.val) = seq i.val ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ
    simp only [step, hcond, and_self, ↓reduceDIte, v]

/-- Structural induction on supporting subspaces via nested normals: if a predicate `P` holds at
`⊤` and is preserved under intersecting `U ∈ supportingSubspacesAt C S` with `(span {v})ᗮ` for
every `v ∈ nestedNormalCone C S U`, then `P` holds for every `V ∈ supportingSubspacesAt C S`. -/
theorem nested_normal_induction
    {C S : Set E} (hC : Convex ℝ C) (hSne : S.Nonempty) (hSC : S ⊆ C)
    {P : Submodule ℝ E → Prop}
    (h_top : P ⊤)
    (h_step : ∀ U ∈ supportingSubspacesAt C S, ∀ v ∈ nestedNormalCone C S U,
      P U → P (U ⊓ (Submodule.span ℝ ({v} : Set E))ᗮ)) :
    ∀ V ∈ supportingSubspacesAt C S, P V := by
  intro V hV
  obtain ⟨W, hW_supp, hW0, hWlast, hWstep⟩ :=
    exists_nestedNormal_chain hC hSne hSC hV (top_mem_supportingSubspacesAt C S) le_top
  let k : ℕ := Module.finrank ℝ (⊤ : Submodule ℝ E) - Module.finrank ℝ V
  have h_ind : ∀ m : ℕ, (hm : m ≤ k) → P (W ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, hW0]
      exact h_top
    | succ m ih =>
      intro hm1
      let j : Fin k := ⟨m, Nat.lt_of_succ_le hm1⟩
      have hPm : P (W j.castSucc) := ih (Nat.le_of_succ_le hm1)
      obtain ⟨v, hv_cone, _, hsucc⟩ := hWstep j
      have hPsucc : P (W j.succ) := by
        rw [hsucc]
        exact h_step (W j.castSucc) (hW_supp j.castSucc) v hv_cone hPm
      exact hPsucc
  have hVk : W ⟨k, Nat.lt_succ_self k⟩ = V := hWlast
  rw [← hVk]
  exact h_ind k le_rfl

end FiniteDimensional

end NestedNormals

end Papers.arxiv_2510_12244

end
