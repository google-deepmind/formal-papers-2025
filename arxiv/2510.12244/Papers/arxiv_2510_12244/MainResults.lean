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

public import Papers.arxiv_2510_12244.JointSubspace
public import PaperLib.Optimization.Convex.RelativeInteriorDuality
public import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Qualification-Free Subdifferential Calculus and Exact Duality

Formalization of Section 5 and the Section 1 boundary pathology resolution of `arXiv:2510.12244v5`:

1. Recovery of classical qualification conditions when relative interiors intersect
   (`generatedFace_singleton_eq_self_of_mem_intrinsicInterior`,
   `recovery_of_classical_results`).
2. Qualification-free subdifferential sum rule via localization to `T_a(dom f, dom g)`
   (`subdifferential_add_eq_localized`).
3. Qualification-free normal cone of the intersection of two convex sets
   (`normalCone_inter_eq_localized`).
4. Qualification-free subdifferential chain rule for linear maps and matrices via localization to
   `T(dom g, range A)` (`subdifferential_comp_eq_localized`,
   `subdifferential_comp_matrix_eq_localized`).
5. Always-attained infimal convolution for the Fenchel conjugate of a sum
   (`fenchelConjugate_add_eq_infimalConv_localized`).
6. Strong consistency of the localized composite convex program
   (`strong_consistency_localized_program`), exact Fenchel–Rockafellar strong duality
   (`exact_fenchel_rockafellar_dual`), and qualification-free KKT optimality conditions
   (`kkt_conditions_exact_dual`).
7. Resolution of the Section 1 boundary pathology for `TauCeti.negSqrtRay` and
   `TauCeti.nonposIndicator` (`negSqrtRay_nonposIndicator_localized_sum_rule`).

## Source correspondence

Read against `Longform_calculus_of_sub-differentials_output.tex`
(`arXiv:2510.12244v5`):

* Section 1 (boundary counterexample and resolution, lines 55–85):
  `negSqrtRay_nonposIndicator_localized_sum_rule`.
* Section 5 (`\label{loc:body.main_results}`, lines 416–633 & 1231–1248):
  - `\label{loc:recovery_of_the_classical_results.statement}`:
    `generatedFace_singleton_eq_self_of_mem_intrinsicInterior`, `recovery_of_classical_results`.
  - `\label{loc:qualification:free_subdifferential_additivity.statement}`:
    `subdifferential_add_eq_localized`.
  - `\label{loc:normal_cone_of_the_intersection_of_convex_sets.statement}`:
    `normalCone_inter_eq_localized`.
  - `\label{loc:generalized_subdifferential_chain_rule.statement}`:
    `subdifferential_comp_eq_localized`, `subdifferential_comp_matrix_eq_localized`.
  - `\label{loc:attained_infimal_convolution_in_the_conjugate_of_a_sum.statement}`:
    `fenchelConjugate_add_eq_infimalConv_localized`.
  - `\label{loc:strong_consistency_of_the_localized_program.statement}`:
    `strong_consistency_localized_program`.
  - `\label{loc:exact_fenchel:rockafellar_dual.statement}`:
    `exact_fenchel_rockafellar_dual`.
  - `\label{loc:optimality_condition_for_the_exact_fr_dual.statement}`:
    `kkt_conditions_exact_dual`, `kkt_conditions_exact_dual_unrepaired_counterexample`.

## Formalization Notes

* In Section 5.3 (`\label{loc:optimality_condition_for_the_exact_fr_dual.statement}`,
  lines 616–625 of `arXiv:2510.12244v5`), the first KKT condition is printed as
  `A x ∈ ∂(g + ι_{T_a})^*(y)` alongside `A^T y ∈ ∂(f + ι_{A^{-1}(T_a)})(x)`. Under the
  standing assumptions (`E = F = ℝ`, `A = id`, `f(x) = x^2 / 2`, `g(w) = w`), `x = -1` is the
  unique minimizer, `T_a = ℝ`, `∂(g + ι_{T_a})^*(y)` is nonempty only at `y = 1`, and
  `∂(f + ι_{A^{-1}(T_a)})(-1) = {-1}` requires `y = -1`, so no `y` satisfies both conditions
  (`kkt_conditions_exact_dual_unrepaired_counterexample`). The sharp repair replaces `y` by `-y`
  in the first condition (`A x ∈ ∂(g + ι_{T_a})^*(-y)`), matching
  `\label{loc:exact_fenchel:rockafellar_dual.statement}` (line 596) and Rockafellar (*Convex
  Analysis*, Corollary 31.3.1), formalized in `kkt_conditions_exact_dual`.
-/

public section

open Set
open scoped Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_12244

/-! ### Private localization and regularity helpers -/

section Helpers

private lemma adj_inner_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F) (x : E) (y : F) :
    innerₗ E x ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap y) =
      innerₗ F (A x) y := by
  simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]

private lemma add_erealIndicator_ne_bot {H : Type*} {h : H → EReal}
    (hh_bot : ∀ x, h x ≠ ⊥) (S : Set H) (x : H) :
    (h + TauCeti.erealIndicator S) x ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨hh_bot x, TauCeti.erealIndicator_ne_bot S x⟩

private lemma dom_add_erealIndicator {H : Type*} {h : H → EReal}
    (hh_bot : ∀ x, h x ≠ ⊥) (S : Set H) :
    {x : H | (h + TauCeti.erealIndicator S) x ≠ ⊤} = {x : H | h x ≠ ⊤} ∩ S := by
  ext x
  simp only [Pi.add_apply, mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun hne ↦ ⟨fun htop ↦ hne ?_, by_contra fun hxS ↦ hne ?_⟩, fun ⟨hx_dom, hxS⟩ ↦ ?_⟩
  · rw [htop, EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot S x)]
  · rw [TauCeti.erealIndicator_of_notMem hxS, EReal.add_top_of_ne_bot (hh_bot x)]
  · rw [TauCeti.erealIndicator_of_mem hxS, add_zero]
    exact hx_dom

private lemma convex_epigraph_add_erealIndicator {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {h : H → EReal} (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_bot : ∀ x, h x ≠ ⊥) {S : Set H} (hS : Convex ℝ S) :
    Convex ℝ {p : H × ℝ | (h + TauCeti.erealIndicator S) p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply] at hp₁ hp₂ ⊢
  have hp₁_top : h p₁.1 + TauCeti.erealIndicator S p₁.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
  have hp₂_top : h p₂.1 + TauCeti.erealIndicator S p₂.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂
  have hp₁_mem : p₁.1 ∈ {x : H | h x ≠ ⊤} ∩ S := by
    rw [← dom_add_erealIndicator hh_bot S]
    exact hp₁_top
  have hp₂_mem : p₂.1 ∈ {x : H | h x ≠ ⊤} ∩ S := by
    rw [← dom_add_erealIndicator hh_bot S]
    exact hp₂_top
  rw [TauCeti.erealIndicator_of_mem hp₁_mem.2, add_zero] at hp₁
  rw [TauCeti.erealIndicator_of_mem hp₂_mem.2, add_zero] at hp₂
  have hcombS : (a • p₁ + b • p₂).1 ∈ S := hS hp₁_mem.2 hp₂_mem.2 ha hb hab
  rw [TauCeti.erealIndicator_of_mem hcombS, add_zero]
  exact hh hp₁ hp₂ ha hb hab

private lemma convex_affineJointSupportingSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {C D : Set H} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    Convex ℝ (affineJointSupportingSubspace C D) := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    rw [(affineJointSupportingSubspace_eq_add_singleton hC hD hx₀).1]
    exact (jointSupportingSubspace C D).convex.add (convex_singleton x₀)
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [affineJointSupportingSubspace_of_inter_empty hCD]
    exact convex_empty

private lemma isClosed_affineJointSupportingSubspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {C D : Set H} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    IsClosed (affineJointSupportingSubspace C D) := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    have hmk : affineJointSupportingSubspace C D =
        (AffineSubspace.mk' x₀ (jointSupportingSubspace C D) : Set H) := by
      rw [(affineJointSupportingSubspace_eq_add_singleton hC hD hx₀).1]
      ext y
      simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff, AffineSubspace.mem_mk',
        vsub_eq_sub]
      exact ⟨by rintro ⟨u, hu, z, rfl, rfl⟩; simpa using hu,
        fun hy ↦ ⟨y - x₀, hy, x₀, rfl, sub_add_cancel y x₀⟩⟩
    rw [hmk]
    exact (AffineSubspace.mk' x₀ (jointSupportingSubspace C D)).isClosed_of_finiteDimensional
  · rw [not_nonempty_iff_eq_empty] at hCD
    rw [affineJointSupportingSubspace_of_inter_empty hCD]
    exact isClosed_empty

private lemma lowerSemicontinuous_add_erealIndicator {H : Type*} [TopologicalSpace H]
    {h : H → EReal} (hh_bot : ∀ x, h x ≠ ⊥) (hlsc : LowerSemicontinuous h)
    {S : Set H} (hS : IsClosed S) :
    LowerSemicontinuous (h + TauCeti.erealIndicator S) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : (h + TauCeti.erealIndicator S) ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact add_erealIndicator_ne_bot hh_bot S x
    rw [hemp]
    exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : (h + TauCeti.erealIndicator S) ⁻¹' Iic (y : EReal) =
      S ∩ (h ⁻¹' Iic (y : EReal)) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_inter_iff, Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [TauCeti.erealIndicator_of_mem hx, add_zero]
      exact ⟨fun hle ↦ ⟨hx, hle⟩, fun h' ↦ h'.2⟩
    · rw [TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hh_bot x)]
      simp [hx, EReal.coe_ne_top]
  rw [hpre]
  exact hS.inter (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc (y : EReal))

private lemma add_eq_add_erealIndicator_affineJoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f g : H → EReal} (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    let Ta := affineJointSupportingSubspace {x | f x ≠ ⊤} {x | g x ≠ ⊤}
    f + g = (f + TauCeti.erealIndicator Ta) + (g + TauCeti.erealIndicator Ta) := by
  dsimp only
  set C := {x : H | f x ≠ ⊤}
  set D := {x : H | g x ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hf
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top hg
  ext x
  simp only [Pi.add_apply]
  by_cases hxCD : x ∈ C ∩ D
  · have hxTa : x ∈ Ta := (affineJointSupportingSubspace_eq_add_singleton hC hD hxCD).2 hxCD
    rw [TauCeti.erealIndicator_of_mem hxTa, add_zero, add_zero]
  · have hcases : f x = ⊤ ∨ g x = ⊤ := by
      by_contra hboth
      push Not at hboth
      exact hxCD ⟨hboth.1, hboth.2⟩
    rcases hcases with hfx | hgx
    · rw [hfx, EReal.top_add_of_ne_bot (hg_bot x),
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot Ta x),
        EReal.top_add_of_ne_bot
          (EReal.add_ne_bot_iff.2 ⟨hg_bot x, TauCeti.erealIndicator_ne_bot Ta x⟩)]
    · rw [hgx, EReal.add_top_of_ne_bot (hf_bot x),
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot Ta x),
        EReal.add_top_of_ne_bot
          (EReal.add_ne_bot_iff.2 ⟨hf_bot x, TauCeti.erealIndicator_ne_bot Ta x⟩)]

private lemma subdifferential_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun _ : H ↦ (0 : EReal)) x = {0} := by
  ext y
  rw [TauCeti.mem_subdifferential_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun hy ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun z ↦ by
    simp [hy]⟩⟩
  have h1 := h (x + y)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm, zero_add, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at h1
  exact inner_self_eq_zero.1 (le_antisymm h1 real_inner_self_nonneg)

private lemma fenchelConjugate_top_eq_bot {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) :
    TauCeti.fenchelConjugate B (⊤ : H → EReal) = ⊥ := by
  ext y
  rw [Pi.bot_apply, TauCeti.fenchelConjugate_eq_bot_iff]
  intro _
  rfl

end Helpers

/-! ### Recovery of classical qualification conditions -/

section ClassicalRecovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point in the intrinsic interior of a convex set `C` generates the whole set as its minimal
convex face: `F_C(x) = C` whenever `x ∈ intrinsicInterior ℝ C`. -/
theorem generatedFace_singleton_eq_self_of_mem_intrinsicInterior
    {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ intrinsicInterior ℝ C) :
    generatedFace C {x} = C := by
  have hxC : x ∈ C := intrinsicInterior_subset (𝕜 := ℝ) hx
  let V : Submodule ℝ E := Submodule.span ℝ (C - C)
  have hmk_aff : (AffineSubspace.mk' x V : Set E) = (affineSpan ℝ C : Set E) := by
    have haff_eq : AffineSubspace.mk' x V = affineSpan ℝ C := by
      apply AffineSubspace.ext_of_direction_eq
      · rw [AffineSubspace.direction_mk', direction_affineSpan, vectorSpan_def]
        congr 1
      · exact ⟨x, AffineSubspace.self_mem_mk' x V, subset_affineSpan ℝ C hxC⟩
    rw [haff_eq]
  have hV_add : (V : Set E) + {x} = (affineSpan ℝ C : Set E) := by
    rw [← hmk_aff]
    ext y
    simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff, AffineSubspace.mem_mk',
      vsub_eq_sub]
    exact ⟨by rintro ⟨u, hu, z, rfl, rfl⟩; simpa using hu,
      fun hy ↦ ⟨y - x, hy, x, rfl, sub_add_cancel y x⟩⟩
  have hV_supp : V ∈ supportingSubspacesAt C {x} := by
    rw [mem_supportingSubspacesAt_iff, isSupportingSubspaceAt_iff]
    refine ⟨fun s₁ hs₁ s₂ hs₂ ↦ ?_, fun s hs ↦ ?_⟩
    · rw [mem_singleton_iff.1 hs₁, mem_singleton_iff.1 hs₂, sub_self]
      exact V.zero_mem
    · rw [mem_singleton_iff.1 hs, isAffineSupportingSubspace_iff, hmk_aff]
      have hsdiff : C \ (affineSpan ℝ C : Set E) = ∅ :=
        Set.sdiff_eq_empty.2 (subset_affineSpan ℝ C)
      rw [hsdiff]
      exact convex_empty
  have hV_cone : nestedNormalCone C {x} V = {0} := by
    ext v
    simp only [mem_nestedNormalCone_iff, mem_singleton_iff, forall_eq]
    refine ⟨fun ⟨hvV, hcone⟩ ↦ ?_, ?_⟩
    · have hv_dir : v ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan, vectorSpan_def]
        exact hvV
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hv_dir
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
      let ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hmemC : x + ε • v ∈ C :=
        hδ (y := ε) (by rw [Real.dist_0_eq_abs, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
      have hmem_inter : x + ε • v ∈ C ∩ ((V : Set E) + {x}) :=
        ⟨hmemC, hV_add.symm ▸ subset_affineSpan ℝ C hmemC⟩
      have hle := hcone (x + ε • v) hmem_inter
      rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hle
      have hv_self : inner ℝ v v ≤ 0 := nonpos_of_mul_nonpos_right hle hε_pos
      exact inner_self_eq_zero.1 (le_antisymm hv_self real_inner_self_nonneg)
    · rintro rfl
      exact ⟨V.zero_mem, fun c _ ↦ by simp⟩
  have hH_eq : generatedSupportingSubspace C {x} = V :=
    (eq_generatedSupportingSubspace_of_nestedNormalCone_eq_zero
      hC (singleton_nonempty x) (singleton_subset_iff.2 hxC) V hV_supp hV_cone).symm
  rw [generatedFace_eq_inter_generatedSupportingSubspace hC (singleton_nonempty x)
    (singleton_subset_iff.2 hxC), hH_eq, hV_add]
  exact Set.inter_eq_left.2 (subset_affineSpan ℝ C)

/-- **Recovery of classical qualification conditions**
(`\label{loc:recovery_of_the_classical_results.statement}` of `arXiv:2510.12244`): if the relative
interiors of two convex sets `C, D ⊆ E` intersect, then
`C ∪ D ⊆ affineJointSupportingSubspace C D`. -/
theorem recovery_of_classical_results
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hri : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) :
    C ∪ D ⊆ affineJointSupportingSubspace C D := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hri
  have hx₀C_mem : x₀ ∈ C := intrinsicInterior_subset (𝕜 := ℝ) hx₀C
  have hx₀D_mem : x₀ ∈ D := intrinsicInterior_subset (𝕜 := ℝ) hx₀D
  have hCD : (C ∩ D).Nonempty := ⟨x₀, hx₀C_mem, hx₀D_mem⟩
  have hsubC : C ⊆ affineJointSupportingSubspace C D := by
    have h1 := affineJointSupportingSubspace_inter_eq_generatedFace hC hD
    have h2 : generatedFace C {x₀} ⊆ generatedFace C (C ∩ D) :=
      generatedFace_mono (singleton_subset_iff.2 ⟨hx₀C_mem, hx₀D_mem⟩)
    rw [generatedFace_singleton_eq_self_of_mem_intrinsicInterior hC hx₀C, ← h1] at h2
    exact h2.trans inter_subset_left
  have hsubD : D ⊆ affineJointSupportingSubspace C D := by
    have h1 := affineJointSupportingSubspace_inter_eq_generatedFace hD hC
    have h2 : generatedFace D {x₀} ⊆ generatedFace D (D ∩ C) :=
      generatedFace_mono (singleton_subset_iff.2 (show x₀ ∈ D ∩ C from ⟨hx₀D_mem, hx₀C_mem⟩))
    rw [generatedFace_singleton_eq_self_of_mem_intrinsicInterior hD hx₀D, ← h1] at h2
    have hcomm : affineJointSupportingSubspace D C = affineJointSupportingSubspace C D := by
      have ha := (affineJointSupportingSubspace_eq_add_singleton
        hD hC (show x₀ ∈ D ∩ C from ⟨hx₀D_mem, hx₀C_mem⟩)).1
      have hb := (affineJointSupportingSubspace_eq_add_singleton hC hD ⟨hx₀C_mem, hx₀D_mem⟩).1
      rw [ha, hb]
      congr 1
      have hj1 := jointSupportingSubspace_eq_sup_generatedSupportingSubspace
        hD hC ⟨x₀, hx₀D_mem, hx₀C_mem⟩
      have hj2 := jointSupportingSubspace_eq_sup_generatedSupportingSubspace hC hD hCD
      rw [hj1, hj2, inter_comm D C, sup_comm]
    rw [hcomm] at h2
    exact h2.trans inter_subset_left
  exact union_subset hsubC hsubD

end ClassicalRecovery

/-! ### Qualification-free subdifferential calculus and infimal convolution -/

section SubdifferentialAndConjugateCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Qualification-free subdifferential sum rule**
(`\label{loc:qualification:free_subdifferential_additivity.statement}` of `arXiv:2510.12244v5`):
for proper convex functions `f, g : E → EReal` and
`Ta := affineJointSupportingSubspace (dom f) (dom g)`,
`∂(f + g)(x) = ∂(f + ι_{Ta})(x) + ∂(g + ι_{Ta})(x)` for every `x : E`. -/
theorem subdifferential_add_eq_localized {f g : E → EReal}
    (hf_proper : TauCeti.IsProper f) (hg_proper : TauCeti.IsProper g)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (x : E) :
    let Ta := affineJointSupportingSubspace {x | f x ≠ ⊤} {x | g x ≠ ⊤}
    TauCeti.subdifferential (innerₗ E) (f + g) x =
      TauCeti.subdifferential (innerₗ E) (f + TauCeti.erealIndicator Ta) x +
        TauCeti.subdifferential (innerₗ E) (g + TauCeti.erealIndicator Ta) x := by
  dsimp only
  set C := {x : E | f x ≠ ⊤}
  set D := {x : E | g x ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hf
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top hg
  by_cases hCD : (C ∩ D).Nonempty
  · have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
    have hfTa_conv : Convex ℝ {p : E × ℝ | (f + TauCeti.erealIndicator Ta) p.1 ≤ p.2} :=
      convex_epigraph_add_erealIndicator hf hf_proper.ne_bot hTa_conv
    have hgTa_conv : Convex ℝ {q : E × ℝ | (g + TauCeti.erealIndicator Ta) q.1 ≤ q.2} :=
      convex_epigraph_add_erealIndicator hg hg_proper.ne_bot hTa_conv
    have hqual : (intrinsicInterior ℝ {x : E | (f + TauCeti.erealIndicator Ta) x ≠ ⊤} ∩
        intrinsicInterior ℝ {w : E | (g + TauCeti.erealIndicator Ta) w ≠ ⊤}).Nonempty := by
      rw [dom_add_erealIndicator hf_proper.ne_bot Ta, dom_add_erealIndicator hg_proper.ne_bot Ta]
      exact intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hC hD hCD
    rw [add_eq_add_erealIndicator_affineJoint hf hg hf_proper.ne_bot hg_proper.ne_bot]
    exact ConvexAnalysis.subdifferential_add_eq_of_relativeInterior hfTa_conv hgTa_conv
      (add_erealIndicator_ne_bot hf_proper.ne_bot Ta)
      (add_erealIndicator_ne_bot hg_proper.ne_bot Ta) hqual x
  · rw [not_nonempty_iff_eq_empty] at hCD
    have hTa_empty : Ta = ∅ := affineJointSupportingSubspace_of_inter_empty hCD
    have hfTa_top : (f + TauCeti.erealIndicator Ta) x = ⊤ := by
      simp [Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
        EReal.add_top_of_ne_bot (hf_proper.ne_bot x)]
    have hfg_top : (f + g) x = ⊤ := by
      have hnot : x ∉ C ∩ D := by rw [hCD]; exact notMem_empty x
      rw [mem_inter_iff, not_and_or] at hnot
      simp only [Pi.add_apply]
      rcases hnot with hfx | hgx
      · rw [not_not.1 hfx, EReal.top_add_of_ne_bot (hg_proper.ne_bot x)]
      · rw [not_not.1 hgx, EReal.add_top_of_ne_bot (hf_proper.ne_bot x)]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hfg_top,
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hfTa_top, empty_add]

/-- **Qualification-free normal cone of an intersection**
(`\label{loc:normal_cone_of_the_intersection_of_convex_sets.statement}` of `arXiv:2510.12244v5`):
for convex sets `C, D ⊆ E`, `x ∈ C ∩ D`, and `Ta := affineJointSupportingSubspace C D`,
`N_{C ∩ D}(x) = N_{C ∩ Ta}(x) + N_{D ∩ Ta}(x)`. -/
theorem normalCone_inter_eq_localized
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) {x : E} (hx : x ∈ C ∩ D) :
    let Ta := affineJointSupportingSubspace C D
    Optimization.normalCone (C ∩ D) x =
      Optimization.normalCone (C ∩ Ta) x + Optimization.normalCone (D ∩ Ta) x := by
  dsimp only
  set Ta := affineJointSupportingSubspace C D
  have hnorm_iff : ∀ (K : Set E) (y : E),
      y ∈ Optimization.normalCone K x ↔
        y ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.erealIndicator K) x := by
    intro K y
    rw [Optimization.mem_normalCone_iff, TauCeti.mem_subdifferential_iff]
    constructor
    · rintro ⟨hxK, hy⟩
      refine ⟨TauCeti.erealIndicator_ne_bot K x,
        TauCeti.erealIndicator_eq_top_iff.not.2 (not_not.2 hxK), fun c ↦ ?_⟩
      rw [TauCeti.erealIndicator_of_mem hxK, zero_add]
      by_cases hcK : c ∈ K
      · rw [TauCeti.erealIndicator_of_mem hcK, innerₗ_apply_apply, ← EReal.coe_zero,
          EReal.coe_le_coe_iff, real_inner_comm]
        exact hy c hcK
      · rw [TauCeti.erealIndicator_of_notMem hcK]
        exact le_top
    · rintro ⟨_, hxK_top, hy⟩
      have hxK : x ∈ K := not_not.1 (TauCeti.erealIndicator_eq_top_iff.not.1 hxK_top)
      refine ⟨hxK, fun c hcK ↦ ?_⟩
      have hle := hy c
      rw [TauCeti.erealIndicator_of_mem hxK, TauCeti.erealIndicator_of_mem hcK, zero_add,
        innerₗ_apply_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm] at hle
      exact hle
  have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
  have h_ind_sum : TauCeti.erealIndicator (C ∩ Ta) + TauCeti.erealIndicator (D ∩ Ta) =
      TauCeti.erealIndicator (C ∩ D) := by
    ext z
    simp only [Pi.add_apply]
    by_cases hz : z ∈ C ∩ D
    · have hzTa : z ∈ Ta := (affineJointSupportingSubspace_eq_add_singleton hC hD hx).2 hz
      rw [TauCeti.erealIndicator_of_mem (show z ∈ C ∩ Ta from ⟨hz.1, hzTa⟩),
        TauCeti.erealIndicator_of_mem (show z ∈ D ∩ Ta from ⟨hz.2, hzTa⟩),
        TauCeti.erealIndicator_of_mem hz, add_zero]
    · rw [TauCeti.erealIndicator_of_notMem hz]
      rw [mem_inter_iff, not_and_or] at hz
      rcases hz with hzC | hzD
      · rw [TauCeti.erealIndicator_of_notMem (fun h : z ∈ C ∩ Ta ↦ hzC h.1),
          EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ z)]
      · rw [TauCeti.erealIndicator_of_notMem (fun h : z ∈ D ∩ Ta ↦ hzD h.1),
          EReal.add_top_of_ne_bot (TauCeti.erealIndicator_ne_bot _ z)]
  have hdom_eq : ∀ K : Set E, {z : E | TauCeti.erealIndicator K z ≠ ⊤} = K := by
    intro K; ext z; simp [TauCeti.erealIndicator_eq_top_iff]
  have hqual :
      (intrinsicInterior ℝ {z : E | TauCeti.erealIndicator (C ∩ Ta) z ≠ ⊤} ∩
        intrinsicInterior ℝ {z : E | TauCeti.erealIndicator (D ∩ Ta) z ≠ ⊤}).Nonempty := by
    rw [hdom_eq, hdom_eq]
    exact intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hC hD ⟨x, hx⟩
  have hsub := ConvexAnalysis.subdifferential_add_eq_of_relativeInterior
    (TauCeti.convex_epigraph_erealIndicator_iff.2 (hC.inter hTa_conv))
    (TauCeti.convex_epigraph_erealIndicator_iff.2 (hD.inter hTa_conv))
    (TauCeti.erealIndicator_ne_bot _) (TauCeti.erealIndicator_ne_bot _) hqual x
  rw [h_ind_sum] at hsub
  ext y
  rw [hnorm_iff (C ∩ D) y, hsub]
  simp only [Set.mem_add, hnorm_iff]

/-- **Qualification-free subdifferential chain rule**
(`\label{loc:generalized_subdifferential_chain_rule.statement}` of `arXiv:2510.12244v5`,
linear-map form): for proper convex `g : F → EReal`, `A : E →ₗ[ℝ] F`, and
`T := jointSupportingSubspace (dom g) (Set.range A)`,
`∂(g ∘ A)(x) = A†(∂(g + ι_T)(A x))` for every `x : E`. -/
theorem subdifferential_comp_eq_localized {g : F → EReal}
    (hg_proper : TauCeti.IsProper g) (hg : Convex ℝ {q : F × ℝ | g q.1 ≤ q.2})
    (A : E →ₗ[ℝ] F) (x : E) :
    let T := jointSupportingSubspace {w : F | g w ≠ ⊤} (Set.range A)
    let Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
    TauCeti.subdifferential (innerₗ E) (fun z ↦ g (A z)) x =
      Astar '' TauCeti.subdifferential (innerₗ F)
        (g + TauCeti.erealIndicator (T : Set F)) (A x) := by
  dsimp only
  set D := {w : F | g w ≠ ⊤}
  set R := Set.range A
  set T := jointSupportingSubspace D R
  set Ta := affineJointSupportingSubspace D R
  set Astar := (ContinuousLinearMap.adjoint A.toContinuousLinearMap).toLinearMap
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top hg
  have hR_eq : R = (LinearMap.range A : Set F) := rfl
  have hR : Convex ℝ R := hR_eq ▸ (LinearMap.range A).convex
  by_cases hDR : (D ∩ R).Nonempty
  · have hface_conv : Set.IsConvexFace R (generatedFace R (D ∩ R)) :=
      isConvexFace_generatedFace hR inter_subset_right
    have hface_R : generatedFace R (D ∩ R) = R := by
      refine Subset.antisymm hface_conv.subset ?_
      obtain ⟨w₀, hw₀D, hw₀R⟩ := hDR
      have hw₀F : w₀ ∈ generatedFace R (D ∩ R) :=
        subset_generatedFace R (D ∩ R) ⟨hw₀D, hw₀R⟩
      intro w hwR
      have hwR' : w ∈ LinearMap.range A := hwR
      have hw₀R' : w₀ ∈ LinearMap.range A := hw₀R
      have hw2R : (2 : ℝ) • w₀ - w ∈ R :=
        (LinearMap.range A).sub_mem ((LinearMap.range A).smul_mem (2 : ℝ) hw₀R') hwR'
      have hseg : w₀ ∈ openSegment ℝ w ((2 : ℝ) • w₀ - w) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        rw [smul_sub, smul_smul]
        norm_num
      exact hface_conv.isExtreme.left_mem_of_mem_openSegment hwR hw2R hw₀F hseg
    have hRD_ne : (R ∩ D).Nonempty := ⟨hDR.some, hDR.some_mem.2, hDR.some_mem.1⟩
    have hcomm : affineJointSupportingSubspace R D = Ta := by
      dsimp only [Ta]
      have ha := (affineJointSupportingSubspace_eq_add_singleton
        hR hD (show hDR.some ∈ R ∩ D from ⟨hDR.some_mem.2, hDR.some_mem.1⟩)).1
      have hb := (affineJointSupportingSubspace_eq_add_singleton hD hR hDR.some_mem).1
      rw [ha, hb]
      congr 1
      have hj1 := jointSupportingSubspace_eq_sup_generatedSupportingSubspace hR hD hRD_ne
      have hj2 := jointSupportingSubspace_eq_sup_generatedSupportingSubspace hD hR hDR
      rw [hj1, hj2, inter_comm R D, sup_comm]
    have hR_sub_Ta : R ⊆ Ta := by
      have h1 := affineJointSupportingSubspace_inter_eq_generatedFace hR hD
      rw [inter_comm R D, hface_R] at h1
      rw [hcomm] at h1
      exact h1 ▸ inter_subset_left
    have h0_mem_Ta : (0 : F) ∈ Ta := hR_sub_Ta ⟨0, map_zero A⟩
    have hTa_eq_T : Ta = (T : Set F) := by
      obtain ⟨t, ht, w₀, hw₀, h0_eq⟩ := mem_affineJointSupportingSubspace_iff.1 h0_mem_Ta
      have hw₀_T : w₀ ∈ T := by
        have hw₀_eq : w₀ = -t := eq_neg_of_add_eq_zero_right h0_eq.symm
        rw [hw₀_eq]
        exact T.neg_mem ht
      have hTa_add := (affineJointSupportingSubspace_eq_add_singleton hD hR hw₀).1
      change Ta = (T : Set F) + {w₀} at hTa_add
      rw [hTa_add]
      ext z
      simp only [Set.mem_add, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨by rintro ⟨u, hu, y, rfl, rfl⟩; exact T.add_mem hu hw₀_T,
        fun hz ↦ ⟨z - w₀, T.sub_mem hz hw₀_T, w₀, rfl, sub_add_cancel z w₀⟩⟩
    have hR_sub_T : R ⊆ (T : Set F) := hTa_eq_T ▸ hR_sub_Ta
    have h0_conv : Convex ℝ {p : E × ℝ | (0 : EReal) ≤ p.2} := by
      have hset : {p : E × ℝ | (0 : EReal) ≤ p.2} = {p : E × ℝ | 0 ≤ p.2} := by
        ext p; simp [← EReal.coe_zero]
      rw [hset]
      exact convex_halfSpace_ge (LinearMap.snd ℝ E ℝ).isLinear 0
    have hgT_conv : Convex ℝ {q : F × ℝ | (g + TauCeti.erealIndicator (T : Set F)) q.1 ≤ q.2} :=
      convex_epigraph_add_erealIndicator hg hg_proper.ne_bot T.convex
    have hqual : ConvexAnalysis.HasRelativeInteriorQualification A
        (fun _ : E ↦ (0 : EReal)) (g + TauCeti.erealIndicator (T : Set F)) := by
      rw [ConvexAnalysis.hasRelativeInteriorQualification_iff_nonempty_inter h0_conv]
      have hdom0 : {z : E | (0 : EReal) ≠ ⊤} = Set.univ := by ext z; simp
      rw [hdom0, Set.image_univ]
      change (intrinsicInterior ℝ R ∩
        intrinsicInterior ℝ {w : F | (g + TauCeti.erealIndicator (T : Set F)) w ≠ ⊤}).Nonempty
      rw [dom_add_erealIndicator hg_proper.ne_bot (T : Set F), ← hTa_eq_T]
      have hR_inter : R = R ∩ Ta := (Set.inter_eq_left.2 hR_sub_Ta).symm
      rw [hR_inter, ← hcomm]
      exact intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hR hD hRD_ne
    have hchain := ConvexAnalysis.subdifferential_add_comp_eq_of_relativeInterior
      A h0_conv hgT_conv (fun _ ↦ EReal.zero_ne_bot)
      (add_erealIndicator_ne_bot hg_proper.ne_bot (T : Set F)) hqual x
    dsimp only at hchain
    have hcomp_eq : (fun z : E ↦ (0 : EReal) + (g + TauCeti.erealIndicator (T : Set F)) (A z)) =
        fun z : E ↦ g (A z) := by
      ext z
      simp only [Pi.add_apply, zero_add]
      rw [TauCeti.erealIndicator_of_mem (hR_sub_T ⟨z, rfl⟩), add_zero]
    rw [hcomp_eq, subdifferential_const_zero] at hchain
    exact hchain.trans (zero_add _)
  · rw [not_nonempty_iff_eq_empty] at hDR
    have hAx_notD : ∀ z : E, A z ∉ D := fun z hzD ↦ by
      have hmem : A z ∈ D ∩ R := ⟨hzD, ⟨z, rfl⟩⟩
      rw [hDR] at hmem
      exact notMem_empty (A z) hmem
    have hlhs_top : (fun z ↦ g (A z)) x = ⊤ := not_not.1 (hAx_notD x)
    have hrhs_top : (g + TauCeti.erealIndicator (T : Set F)) (A x) = ⊤ := by
      simp only [Pi.add_apply]
      rw [not_not.1 (hAx_notD x),
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot (T : Set F) (A x))]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hlhs_top,
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ F) hrhs_top, Set.image_empty]

/-- **Qualification-free subdifferential chain rule**
(`\label{loc:generalized_subdifferential_chain_rule.statement}` of `arXiv:2510.12244v5`,
matrix specialization): for proper convex `g : EuclideanSpace ℝ (Fin m) → EReal` and
`A : Matrix (Fin m) (Fin n) ℝ`, `∂(g ∘ A)(x) = Aᵀ(∂(g + ι_T)(A x))`. -/
theorem subdifferential_comp_matrix_eq_localized {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EReal}
    (hg_proper : TauCeti.IsProper g)
    (hg : Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | g q.1 ≤ q.2})
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let A_lin := Matrix.toEuclideanLin A
    let T := jointSupportingSubspace {w | g w ≠ ⊤} (Set.range A_lin)
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ g (A_lin z)) x =
      (Matrix.toEuclideanLin Aᵀ) '' TauCeti.subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin m)))
        (g + TauCeti.erealIndicator (T : Set (EuclideanSpace ℝ (Fin m)))) (A_lin x) := by
  dsimp only
  set A_lin := Matrix.toEuclideanLin A
  have hadj : (ContinuousLinearMap.adjoint A_lin.toContinuousLinearMap).toLinearMap =
      Matrix.toEuclideanLin Aᵀ := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro z
    have h1 := adj_inner_eq A_lin z y
    simp only [innerₗ_apply_apply] at h1
    rw [h1, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [← hadj]
  exact subdifferential_comp_eq_localized hg_proper hg A_lin x

/-- **Always-attained infimal convolution in the conjugate of a sum**
(`\label{loc:attained_infimal_convolution_in_the_conjugate_of_a_sum.statement}` of
`arXiv:2510.12244v5`): for proper convex functions `f, g : E → EReal` and
`Ta := affineJointSupportingSubspace (dom f) (dom g)`,
`(f + g)⋆ = (f + ι_{Ta})⋆ □ (g + ι_{Ta})⋆`, and the infimal convolution is attained everywhere. -/
theorem fenchelConjugate_add_eq_infimalConv_localized {f g : E → EReal}
    (hf_proper : TauCeti.IsProper f) (hg_proper : TauCeti.IsProper g)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) :
    let Ta := affineJointSupportingSubspace {x | f x ≠ ⊤} {x | g x ≠ ⊤}
    TauCeti.fenchelConjugate (innerₗ E) (f + g) =
        TauCeti.infimalConv
          (TauCeti.fenchelConjugate (innerₗ E) (f + TauCeti.erealIndicator Ta))
          (TauCeti.fenchelConjugate (innerₗ E) (g + TauCeti.erealIndicator Ta)) ∧
      ∀ y : E, TauCeti.IsExactInfimalConv
        (TauCeti.fenchelConjugate (innerₗ E) (f + TauCeti.erealIndicator Ta))
        (TauCeti.fenchelConjugate (innerₗ E) (g + TauCeti.erealIndicator Ta)) y := by
  dsimp only
  set C := {x : E | f x ≠ ⊤}
  set D := {x : E | g x ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hf
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top hg
  by_cases hCD : (C ∩ D).Nonempty
  · have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
    have hfTa_conv : Convex ℝ {p : E × ℝ | (f + TauCeti.erealIndicator Ta) p.1 ≤ p.2} :=
      convex_epigraph_add_erealIndicator hf hf_proper.ne_bot hTa_conv
    have hgTa_conv : Convex ℝ {q : E × ℝ | (g + TauCeti.erealIndicator Ta) q.1 ≤ q.2} :=
      convex_epigraph_add_erealIndicator hg hg_proper.ne_bot hTa_conv
    have hqual : (intrinsicInterior ℝ {x : E | (f + TauCeti.erealIndicator Ta) x ≠ ⊤} ∩
        intrinsicInterior ℝ {w : E | (g + TauCeti.erealIndicator Ta) w ≠ ⊤}).Nonempty := by
      rw [dom_add_erealIndicator hf_proper.ne_bot Ta, dom_add_erealIndicator hg_proper.ne_bot Ta]
      exact intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hC hD hCD
    rw [add_eq_add_erealIndicator_affineJoint hf hg hf_proper.ne_bot hg_proper.ne_bot]
    obtain ⟨hconj, hattain⟩ :=
      ConvexAnalysis.fenchelConjugate_add_eq_infimalConv_of_relativeInterior
        hfTa_conv hgTa_conv
        (add_erealIndicator_ne_bot hf_proper.ne_bot Ta)
        (add_erealIndicator_ne_bot hg_proper.ne_bot Ta) hqual
    refine ⟨hconj, fun y ↦ ?_⟩
    rcases eq_or_ne
      (TauCeti.fenchelConjugate (innerₗ E)
        ((f + TauCeti.erealIndicator Ta) + (g + TauCeti.erealIndicator Ta)) y) ⊤ with
      htop | hne_top
    · refine TauCeti.isExactInfimalConv_iff.2 ⟨0, ?_⟩
      have hinf_top : TauCeti.infimalConv
          (TauCeti.fenchelConjugate (innerₗ E) (f + TauCeti.erealIndicator Ta))
          (TauCeti.fenchelConjugate (innerₗ E) (g + TauCeti.erealIndicator Ta)) y = ⊤ := by
        rw [← hconj, htop]
      rw [hinf_top]
      exact (top_le_iff.1 (hinf_top ▸ TauCeti.infimalConv_le _ _ y 0)).symm
    · exact hattain y hne_top
  · rw [not_nonempty_iff_eq_empty] at hCD
    have hTa_empty : Ta = ∅ := affineJointSupportingSubspace_of_inter_empty hCD
    have hfg_top : f + g = ⊤ := by
      ext z
      have hnot : z ∉ C ∩ D := by rw [hCD]; exact notMem_empty z
      rw [mem_inter_iff, not_and_or] at hnot
      simp only [Pi.add_apply, Pi.top_apply]
      rcases hnot with hfz | hgz
      · rw [not_not.1 hfz, EReal.top_add_of_ne_bot (hg_proper.ne_bot z)]
      · rw [not_not.1 hgz, EReal.add_top_of_ne_bot (hf_proper.ne_bot z)]
    have hfTa_top : f + TauCeti.erealIndicator Ta = ⊤ := by
      ext z
      simp [Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
        EReal.add_top_of_ne_bot (hf_proper.ne_bot z)]
    have hgTa_top : g + TauCeti.erealIndicator Ta = ⊤ := by
      ext z
      simp [Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
        EReal.add_top_of_ne_bot (hg_proper.ne_bot z)]
    obtain ⟨x₀, _⟩ := hf_proper.exists_ne_top
    have : Nonempty E := ⟨x₀⟩
    have hinf_bot : TauCeti.infimalConv (⊥ : E → EReal) (⊥ : E → EReal) = ⊥ := by
      ext y
      rw [TauCeti.infimalConv_apply]
      simp
    rw [hfg_top, hfTa_top, hgTa_top, fenchelConjugate_top_eq_bot (innerₗ E), hinf_bot]
    refine ⟨rfl, fun y ↦ TauCeti.isExactInfimalConv_iff.2 ⟨0, ?_⟩⟩
    simp [hinf_bot]

end SubdifferentialAndConjugateCalculus

/-! ### Strong consistency, exact Fenchel–Rockafellar duality, and KKT conditions -/

section CompositeOptimization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Strong consistency of the localized program**
(`\label{loc:strong_consistency_of_the_localized_program.statement}` of `arXiv:2510.12244v5`):
for a composite convex program `P` and `Ta := affineJointSupportingSubspace (A '' dom f) (dom g)`,
`f(x) + g(A x) = (f(x) + ι_{A⁻¹(Ta)}(x)) + (g(A x) + ι_{Ta}(A x))` for all `x : E`, and whenever the
feasible set is nonempty, the localized program satisfies relative-interior qualification. -/
theorem strong_consistency_localized_program (P : CompositeConvexProgram E F) :
    let Ta := affineJointSupportingSubspace (P.A '' {x | P.f x ≠ ⊤}) {w | P.g w ≠ ⊤}
    (∀ x : E, P.f x + P.g (P.A x) =
        (P.f x + TauCeti.erealIndicator (P.A ⁻¹' Ta) x) +
          (P.g (P.A x) + TauCeti.erealIndicator Ta (P.A x))) ∧
      ({x : E | (P.f x + P.g (P.A x)) ≠ ⊤}.Nonempty →
        (P.A '' intrinsicInterior ℝ {x : E | (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) x ≠ ⊤} ∩
          intrinsicInterior ℝ {w : F | (P.g + TauCeti.erealIndicator Ta) w ≠ ⊤}).Nonempty) := by
  dsimp only
  set C := P.A '' {x : E | P.f x ≠ ⊤}
  set D := {w : F | P.g w ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  have hC : Convex ℝ C := (TauCeti.convex_setOf_ne_top P.hf_convex).linear_image P.A
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top P.hg_convex
  refine ⟨fun x ↦ ?_, fun hfeas ↦ ?_⟩
  · by_cases hfx : P.f x = ⊤
    · rw [hfx, EReal.top_add_of_ne_bot (P.hg_proper.ne_bot (P.A x)),
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot (P.A ⁻¹' Ta) x),
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨P.hg_proper.ne_bot (P.A x), TauCeti.erealIndicator_ne_bot Ta (P.A x)⟩)]
    by_cases hgAx : P.g (P.A x) = ⊤
    · rw [hgAx, EReal.add_top_of_ne_bot (P.hf_proper.ne_bot x),
        EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot Ta (P.A x)),
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨P.hf_proper.ne_bot x, TauCeti.erealIndicator_ne_bot (P.A ⁻¹' Ta) x⟩)]
    have hPAx : P.A x ∈ C ∩ D := ⟨⟨x, hfx, rfl⟩, hgAx⟩
    have hPAx_Ta : P.A x ∈ Ta := (affineJointSupportingSubspace_eq_add_singleton hC hD hPAx).2 hPAx
    have hx_pre : x ∈ P.A ⁻¹' Ta := hPAx_Ta
    rw [TauCeti.erealIndicator_of_mem hx_pre, TauCeti.erealIndicator_of_mem hPAx_Ta,
      add_zero, add_zero]
  · obtain ⟨x₀, hx₀⟩ := hfeas
    have hfx₀ : P.f x₀ ≠ ⊤ := fun htop ↦
      hx₀ (by simp [htop, EReal.top_add_of_ne_bot (P.hg_proper.ne_bot (P.A x₀))])
    have hgAx₀ : P.g (P.A x₀) ≠ ⊤ := fun htop ↦
      hx₀ (by simp [htop, EReal.add_top_of_ne_bot (P.hf_proper.ne_bot x₀)])
    have hCD : (C ∩ D).Nonempty := ⟨P.A x₀, ⟨x₀, hfx₀, rfl⟩, hgAx₀⟩
    have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
    have hdom_f : {x : E | (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) x ≠ ⊤} =
        {x : E | P.f x ≠ ⊤} ∩ (P.A ⁻¹' Ta) :=
      dom_add_erealIndicator P.hf_proper.ne_bot (P.A ⁻¹' Ta)
    have hdom_g : {w : F | (P.g + TauCeti.erealIndicator Ta) w ≠ ⊤} = D ∩ Ta :=
      dom_add_erealIndicator P.hg_proper.ne_bot Ta
    have hdom_f_conv : Convex ℝ ({x : E | P.f x ≠ ⊤} ∩ (P.A ⁻¹' Ta)) :=
      (TauCeti.convex_setOf_ne_top P.hf_convex).inter (hTa_conv.linear_preimage P.A)
    have himg : P.A '' intrinsicInterior ℝ ({x : E | P.f x ≠ ⊤} ∩ (P.A ⁻¹' Ta)) =
        intrinsicInterior ℝ (C ∩ Ta) := by
      rw [LinearMap.intrinsicInterior_image P.A hdom_f_conv]
      congr 1
      exact Set.image_inter_preimage P.A {x : E | P.f x ≠ ⊤} Ta
    rw [hdom_f, hdom_g, himg]
    exact intrinsicInterior_inter_affineJointSupportingSubspace_nonempty hC hD hCD

/-- **Exact Fenchel–Rockafellar dual**
(`\label{loc:exact_fenchel:rockafellar_dual.statement}` of `arXiv:2510.12244v5`):
for every composite convex program `P`, strong duality holds unconditionally with dual attainment
at some `y : F`. -/
theorem exact_fenchel_rockafellar_dual (P : CompositeConvexProgram E F) :
    let Ta := affineJointSupportingSubspace (P.A '' {x | P.f x ≠ ⊤}) {w | P.g w ≠ ⊤}
    let Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
    ∃ y : F, primalValue P.f P.g P.A =
        -TauCeti.fenchelConjugate (innerₗ E)
          (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) (Astar y) -
        TauCeti.fenchelConjugate (innerₗ F)
          (P.g + TauCeti.erealIndicator Ta) (-y) ∧
      IsGreatest ((fun w : F ↦
        -TauCeti.fenchelConjugate (innerₗ E)
          (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) (Astar w) -
        TauCeti.fenchelConjugate (innerₗ F)
          (P.g + TauCeti.erealIndicator Ta) (-w)) '' Set.univ)
        (primalValue P.f P.g P.A) := by
  dsimp only
  set C := P.A '' {x : E | P.f x ≠ ⊤}
  set D := {w : F | P.g w ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  set Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
  set f' := P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)
  set g' := P.g + TauCeti.erealIndicator Ta
  have hC : Convex ℝ C := (TauCeti.convex_setOf_ne_top P.hf_convex).linear_image P.A
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top P.hg_convex
  obtain ⟨hobj_eq, hri_qual⟩ := strong_consistency_localized_program P
  have hprimal_eq : primalValue P.f P.g P.A = ⨅ x : E, (f' x + g' (P.A x)) := by
    rw [primalValue_def]
    exact iInf_congr fun x ↦ hobj_eq x
  by_cases hfeas : {x : E | (P.f x + P.g (P.A x)) ≠ ⊤}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hfeas
    have hfx₀ : P.f x₀ ≠ ⊤ := fun htop ↦
      hx₀ (by simp [htop, EReal.top_add_of_ne_bot (P.hg_proper.ne_bot (P.A x₀))])
    have hgAx₀ : P.g (P.A x₀) ≠ ⊤ := fun htop ↦
      hx₀ (by simp [htop, EReal.add_top_of_ne_bot (P.hf_proper.ne_bot x₀)])
    have hPAx₀_Ta : P.A x₀ ∈ Ta :=
      (affineJointSupportingSubspace_eq_add_singleton hC hD ⟨⟨x₀, hfx₀, rfl⟩, hgAx₀⟩).2
        ⟨⟨x₀, hfx₀, rfl⟩, hgAx₀⟩
    by_cases hμ_bot : primalValue P.f P.g P.A ≠ ⊥
    · have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
      have hf'_conv : Convex ℝ {p : E × ℝ | f' p.1 ≤ p.2} :=
        convex_epigraph_add_erealIndicator P.hf_convex P.hf_proper.ne_bot
          (hTa_conv.linear_preimage P.A)
      have hg'_conv : Convex ℝ {q : F × ℝ | g' q.1 ≤ q.2} :=
        convex_epigraph_add_erealIndicator P.hg_convex P.hg_proper.ne_bot hTa_conv
      have hri_inter : (intrinsicInterior ℝ (P.A '' {x : E | f' x ≠ ⊤}) ∩
          intrinsicInterior ℝ {w : F | g' w ≠ ⊤}).Nonempty := by
        have h1 := hri_qual ⟨x₀, hx₀⟩
        change (P.A '' intrinsicInterior ℝ {x : E | f' x ≠ ⊤} ∩
          intrinsicInterior ℝ {w : F | g' w ≠ ⊤}).Nonempty at h1
        rwa [LinearMap.intrinsicInterior_image P.A (TauCeti.convex_setOf_ne_top hf'_conv)] at h1
      have hqual : ConvexAnalysis.HasRelativeInteriorQualification P.A f' g' :=
        (ConvexAnalysis.hasRelativeInteriorQualification_iff_nonempty_inter hf'_conv).2 hri_inter
      obtain ⟨_, ⟨y, _, _, hgap⟩, hgreatest⟩ :=
        ConvexAnalysis.fenchel_rockafellar_duality_of_relativeInterior
          P.A hf'_conv hg'_conv
          (add_erealIndicator_ne_bot P.hf_proper.ne_bot (P.A ⁻¹' Ta))
          (add_erealIndicator_ne_bot P.hg_proper.ne_bot Ta)
          hqual (hprimal_eq ▸ hμ_bot)
      rw [← hprimal_eq] at hgap hgreatest
      refine ⟨y, hgap, ⟨y, Set.mem_univ y, hgap.symm⟩, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E) f' (Astar w)) ⊤ with hwf | hwf
      · simp [hwf]
      rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) g' (-w)) ⊤ with hwg | hwg
      · simp [hwg]
      exact hgreatest.2 ⟨w, ⟨hwf, hwg⟩, rfl⟩
    · have hμ_eq_bot : primalValue P.f P.g P.A = ⊥ := not_not.1 hμ_bot
      have hf'_bot : ∀ z, f' z ≠ ⊥ := add_erealIndicator_ne_bot P.hf_proper.ne_bot (P.A ⁻¹' Ta)
      have hg'_bot : ∀ w, g' w ≠ ⊥ := add_erealIndicator_ne_bot P.hg_proper.ne_bot Ta
      have hdual_bot : ∀ w : F,
          -TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) -
            TauCeti.fenchelConjugate (innerₗ F) g' (-w) = ⊥ := by
        intro w
        rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E) f' (Astar w)) ⊤ with hwf | hwf
        · simp [hwf]
        rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) g' (-w)) ⊤ with hwg | hwg
        · simp [hwg]
        have hweak : -TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) -
            TauCeti.fenchelConjugate (innerₗ F) g' (-w) ≤ ⨅ z : E, (f' z + g' (P.A z)) :=
          TauCeti.weak_fenchel_duality_le_iInf (innerₗ E) (innerₗ F) P.A Astar
            (adj_inner_eq P.A) hf'_bot hg'_bot (y := w) hwf hwg
        rw [← hprimal_eq, hμ_eq_bot, le_bot_iff] at hweak
        exact hweak
      rw [hμ_eq_bot]
      refine ⟨(0 : F), (hdual_bot 0).symm, ⟨0, Set.mem_univ 0, hdual_bot 0⟩, ?_⟩
      rintro _ ⟨w, _, rfl⟩
      dsimp only
      rw [hdual_bot w]
  · rw [not_nonempty_iff_eq_empty] at hfeas
    have hall_top : ∀ x : E, P.f x + P.g (P.A x) = ⊤ := by
      intro x
      have hnot : x ∉ {z : E | (P.f z + P.g (P.A z)) ≠ ⊤} := by rw [hfeas]; exact notMem_empty x
      exact not_not.1 hnot
    have hCD_empty : C ∩ D = ∅ := by
      ext w
      simp only [C, D, mem_inter_iff, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_and]
      rintro ⟨x, hfx, rfl⟩ hgAx
      have htop := hall_top x
      rcases eq_or_ne (P.f x) ⊤ with h1 | h1
      · exact hfx h1
      · rw [← EReal.coe_toReal h1 (P.hf_proper.ne_bot x),
          ← EReal.coe_toReal hgAx (P.hg_proper.ne_bot (P.A x)), ← EReal.coe_add] at htop
        exact EReal.coe_ne_top _ htop
    have hTa_empty : Ta = ∅ := affineJointSupportingSubspace_of_inter_empty hCD_empty
    have hf'_top : f' = ⊤ := by
      ext z
      simp [f', Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
        EReal.add_top_of_ne_bot (P.hf_proper.ne_bot z)]
    have hg'_top : g' = ⊤ := by
      ext w
      simp [g', Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
        EReal.add_top_of_ne_bot (P.hg_proper.ne_bot w)]
    obtain ⟨x₀, _⟩ := P.hf_proper.exists_ne_top
    have : Nonempty E := ⟨x₀⟩
    have hprimal_top : primalValue P.f P.g P.A = ⊤ := by
      rw [primalValue_def]
      simp [hall_top]
    rw [hf'_top, hg'_top, fenchelConjugate_top_eq_bot (innerₗ E),
      fenchelConjugate_top_eq_bot (innerₗ F), hprimal_top]
    refine ⟨0, by simp, ⟨0, Set.mem_univ 0, by simp⟩, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    simp

/-- **Qualification-free KKT optimality conditions**
(`\label{loc:optimality_condition_for_the_exact_fr_dual.statement}` of `arXiv:2510.12244v5`,
repaired with `-y` in the dual subdifferential): for a composite convex program `P`, a point
`x : E` is a minimizer if and only if there exists `y : F` such that
`P.A x ∈ ∂(g + ι_{Ta})^*(-y)` and `A† y ∈ ∂(f + ι_{A⁻¹(Ta)})(x)`. -/
theorem kkt_conditions_exact_dual (P : CompositeConvexProgram E F) (x : E) :
    let Ta := affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤}
    let Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
    IsProgramMinimizer P.f P.g P.A x ↔
      ∃ y : F, P.A x ∈ TauCeti.subdifferential (innerₗ F)
          (TauCeti.fenchelConjugate (innerₗ F) (P.g + TauCeti.erealIndicator Ta)) (-y) ∧
        Astar y ∈ TauCeti.subdifferential (innerₗ E)
          (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) x := by
  dsimp only
  set C := P.A '' {z : E | P.f z ≠ ⊤}
  set D := {w : F | P.g w ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  set Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
  set f' := P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)
  set g' := P.g + TauCeti.erealIndicator Ta
  have hC : Convex ℝ C := (TauCeti.convex_setOf_ne_top P.hf_convex).linear_image P.A
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top P.hg_convex
  have hTa_conv : Convex ℝ Ta := convex_affineJointSupportingSubspace hC hD
  have hTa_closed : IsClosed Ta := isClosed_affineJointSupportingSubspace hC hD
  have hf'_bot : ∀ z, f' z ≠ ⊥ := add_erealIndicator_ne_bot P.hf_proper.ne_bot (P.A ⁻¹' Ta)
  have hg'_bot : ∀ w, g' w ≠ ⊥ := add_erealIndicator_ne_bot P.hg_proper.ne_bot Ta
  have hf'_conv : Convex ℝ {p : E × ℝ | f' p.1 ≤ p.2} :=
    convex_epigraph_add_erealIndicator P.hf_convex P.hf_proper.ne_bot
      (hTa_conv.linear_preimage P.A)
  have hg'_conv : Convex ℝ {q : F × ℝ | g' q.1 ≤ q.2} :=
    convex_epigraph_add_erealIndicator P.hg_convex P.hg_proper.ne_bot hTa_conv
  have hg'_lsc : LowerSemicontinuous g' :=
    lowerSemicontinuous_add_erealIndicator P.hg_proper.ne_bot P.hg_lsc hTa_closed
  have hg'_biconj :
      TauCeti.fenchelConjugate (innerₗ F) (TauCeti.fenchelConjugate (innerₗ F) g') = g' :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg'_conv hg'_lsc hg'_bot
  have hflip_F : (innerₗ F).flip = innerₗ F := by
    ext u v
    simp
  have hrecip : ∀ y : F,
      P.A x ∈ TauCeti.subdifferential (innerₗ F) (TauCeti.fenchelConjugate (innerₗ F) g') (-y) ↔
        -y ∈ TauCeti.subdifferential (innerₗ F) g' (P.A x) := by
    intro y
    have h1 := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ F) (f := g')
      (x := P.A x) (y := -y) (by rw [hflip_F]; exact congrFun hg'_biconj (P.A x))
    rwa [hflip_F] at h1
  obtain ⟨hobj_eq, _⟩ := strong_consistency_localized_program P
  have hprimal_eq : primalValue P.f P.g P.A = ⨅ z : E, (f' z + g' (P.A z)) := by
    rw [primalValue_def]
    exact iInf_congr fun z ↦ hobj_eq z
  constructor
  · intro hx_min
    rw [isProgramMinimizer_iff] at hx_min
    obtain ⟨hμ_bot, hμ_top, hx_att⟩ := hx_min
    obtain ⟨y, hgap, _⟩ := exact_fenchel_rockafellar_dual P
    have hfx_top : f' x ≠ ⊤ := fun htop ↦
      hμ_top (by
        rw [← hx_att, hobj_eq x]
        change f' x + g' (P.A x) = ⊤
        rw [htop, EReal.top_add_of_ne_bot (hg'_bot (P.A x))])
    have hgAx_top : g' (P.A x) ≠ ⊤ := fun htop ↦
      hμ_top (by
        rw [← hx_att, hobj_eq x]
        change f' x + g' (P.A x) = ⊤
        rw [htop, EReal.add_top_of_ne_bot (hf'_bot x)])
    have hyf_top : TauCeti.fenchelConjugate (innerₗ E) f' (Astar y) ≠ ⊤ := by
      intro htop
      have hgb := TauCeti.fenchelConjugate_ne_bot (innerₗ F) hgAx_top (-y)
      apply hμ_bot
      rw [hgap, htop]
      simp
    have hyg_top : TauCeti.fenchelConjugate (innerₗ F) g' (-y) ≠ ⊤ := by
      intro htop
      apply hμ_bot
      rw [hgap, htop]
      simp
    have hobj_x : P.f x + P.g (P.A x) = f' x + g' (P.A x) := hobj_eq x
    have hgap_x : f' x + g' (P.A x) =
        -TauCeti.fenchelConjugate (innerₗ E) f' (Astar y) -
          TauCeti.fenchelConjugate (innerₗ F) g' (-y) := by
      rw [← hobj_x, hx_att, hgap]
    obtain ⟨hsub_f, hsub_g⟩ :=
      (TauCeti.kuhn_tucker_fenchel_iff (innerₗ E) (innerₗ F) P.A Astar
        (adj_inner_eq P.A) hf'_bot hg'_bot x y).1
        ⟨hfx_top, hgAx_top, hyf_top, hyg_top, hgap_x⟩
    exact ⟨y, (hrecip y).2 hsub_g, hsub_f⟩
  · rintro ⟨y, hsub_gstar, hsub_f⟩
    have hsub_g : -y ∈ TauCeti.subdifferential (innerₗ F) g' (P.A x) := (hrecip y).1 hsub_gstar
    obtain ⟨hfx_top, hgAx_top, _, _, _⟩ :=
      (TauCeti.kuhn_tucker_fenchel_iff (innerₗ E) (innerₗ F) P.A Astar
        (adj_inner_eq P.A) hf'_bot hg'_bot x y).2 ⟨hsub_f, hsub_g⟩
    obtain ⟨hatt_eq, _⟩ :=
      TauCeti.isGreatest_and_eq_iInf_of_mem_subdifferential (innerₗ E) (innerₗ F) P.A Astar
        (adj_inner_eq P.A) hf'_bot hg'_bot hsub_f hsub_g
    rw [isProgramMinimizer_iff, hprimal_eq, ← hatt_eq, hobj_eq x]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨hf'_bot x, hg'_bot (P.A x)⟩,
      EReal.add_ne_top hfx_top hgAx_top, rfl⟩

/-- **Counterexample to the sign in Section 5.3**
(`\label{loc:optimality_condition_for_the_exact_fr_dual.statement}` of `arXiv:2510.12244v5`):
on `E = F = ℝ` with `A = id`, `f(x) = x^2 / 2`, and `g(w) = w`, `x = -1` is a minimizer of
`f(x) + g(A x)`, yet no `y : ℝ` satisfies both `A x ∈ ∂(g + ι_{Ta})^*(y)` and
`A^T y ∈ ∂(f + ι_{A⁻¹(Ta)})(x)`. -/
theorem kkt_conditions_exact_dual_unrepaired_counterexample :
    ∃ (P : CompositeConvexProgram ℝ ℝ) (x : ℝ),
      let Ta := affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤}
      let Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
      IsProgramMinimizer P.f P.g P.A x ∧
        ¬ ∃ y : ℝ, P.A x ∈ TauCeti.subdifferential (innerₗ ℝ)
            (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g + TauCeti.erealIndicator Ta)) y ∧
          Astar y ∈ TauCeti.subdifferential (innerₗ ℝ)
            (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) x := by
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 / 2 : ℝ) : EReal)
  let g₀ : ℝ → EReal := fun w ↦ (w : EReal)
  have hf₀_conv : Convex ℝ {p : ℝ × ℝ | f₀ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, f₀, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
    have hsq : (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := by
      have hdiff := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁.1 - p₂.1))
      calc (a * p₁.1 + b * p₂.1) ^ 2
          = (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - a * b * (p₁.1 - p₂.1) ^ 2 := by ring
        _ ≤ 1 * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - 0 := by rw [hab]; linarith
        _ = a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := by ring
    nlinarith
  have hg₀_conv : Convex ℝ {q : ℝ × ℝ | g₀ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    simp only [mem_ofPred_eq, g₀, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
    nlinarith
  let P : CompositeConvexProgram ℝ ℝ :=
    { f := f₀
      g := g₀
      A := LinearMap.id
      hf_proper := TauCeti.isProper_coe (fun z : ℝ ↦ z ^ 2 / 2)
      hg_proper := TauCeti.isProper_coe (fun w : ℝ ↦ w)
      hf_convex := hf₀_conv
      hg_convex := hg₀_conv
      hf_lsc := continuous_coe_real_ereal.comp (by fun_prop) |>.lowerSemicontinuous
      hg_lsc := continuous_coe_real_ereal.comp continuous_id |>.lowerSemicontinuous }
  refine ⟨P, (-1 : ℝ), ?_, ?_⟩
  · rw [isProgramMinimizer_iff]
    have hval : ∀ z : ℝ, P.f z + P.g (P.A z) = ((z ^ 2 / 2 + z : ℝ) : EReal) := by
      intro z; simp [P, f₀, g₀, ← EReal.coe_add]
    have hmin_ge : ((-1 / 2 : ℝ) : EReal) ≤ primalValue P.f P.g P.A := by
      rw [primalValue_def]
      refine le_iInf fun z ↦ ?_
      rw [hval z, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (z + 1)]
    have hmin_le : primalValue P.f P.g P.A ≤ ((-1 / 2 : ℝ) : EReal) := by
      rw [primalValue_def]
      refine (iInf_le _ (-1)).trans_eq ?_
      rw [hval (-1)]
      norm_num
    have hprimal : primalValue P.f P.g P.A = ((-1 / 2 : ℝ) : EReal) := le_antisymm hmin_le hmin_ge
    rw [hprimal, hval (-1)]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    norm_num
  · rintro ⟨y, hy_g, hy_f⟩
    have hdom_g : {w : ℝ | P.g w ≠ ⊤} = Set.univ := by ext w; simp [P, g₀]
    have hdom_f : P.A '' {z : ℝ | P.f z ≠ ⊤} = Set.univ := by
      ext w; simp [P, f₀]
    have h0_ri : (0 : ℝ) ∈ intrinsicInterior ℝ (Set.univ : Set ℝ) := by
      rw [mem_intrinsicInterior]
      refine ⟨⟨0, subset_affineSpan ℝ Set.univ (mem_univ 0)⟩, ?_, rfl⟩
      rw [Set.preimage_univ, interior_univ]
      exact mem_univ _
    have hTa_univ : affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤} =
        Set.univ := by
      rw [hdom_f, hdom_g]
      have hsub := recovery_of_classical_results convex_univ convex_univ ⟨0, h0_ri, h0_ri⟩
      rw [Set.union_self] at hsub
      exact Set.eq_univ_of_univ_subset hsub
    have hg_ind : P.g + TauCeti.erealIndicator
        (affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤}) = P.g := by
      rw [hTa_univ, TauCeti.erealIndicator_univ, add_zero]
    have hf_ind : P.f + TauCeti.erealIndicator
        (P.A ⁻¹' affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤}) = P.f := by
      rw [hTa_univ, Set.preimage_univ, TauCeti.erealIndicator_univ, add_zero]
    rw [hg_ind] at hy_g
    rw [hf_ind] at hy_f
    have hy_eq_1 : y = 1 := by
      have hconj_ne := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hy_g
      by_contra hy1
      apply hconj_ne
      rw [TauCeti.fenchelConjugate_apply, EReal.eq_top_iff_forall_lt]
      intro r
      have hy_sub : y - 1 ≠ 0 := sub_ne_zero.2 hy1
      let w₀ : ℝ := (r + 1) / (y - 1)
      refine lt_of_lt_of_le ?_ (le_iSup (fun w : ℝ ↦ ((innerₗ ℝ w y : ℝ) : EReal) - P.g w) w₀)
      simp only [P, g₀, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff]
      have hcalc : w₀ * y - w₀ = r + 1 := by
        dsimp only [w₀]
        calc (r + 1) / (y - 1) * y - (r + 1) / (y - 1)
            = (r + 1) * ((y - 1) / (y - 1)) := by ring
          _ = r + 1 := by rw [div_self hy_sub, mul_one]
      linarith
    have hadj_y :
        (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap y = y := by
      apply ext_inner_left ℝ
      intro z
      have h1 := adj_inner_eq P.A z y
      simpa [P, innerₗ_apply_apply] using h1
    rw [hadj_y] at hy_f
    have hy_eq_neg1 : y = -1 := by
      rw [TauCeti.mem_subdifferential_iff] at hy_f
      have h1 := hy_f.2.2 0
      have h2 := hy_f.2.2 (-2)
      simp only [P, f₀, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      linarith
    linarith

end CompositeOptimization

/-! ### Resolution of the Section 1 boundary pathology -/

section BoundaryResolution

/-- **Resolution of the Section 1 boundary counterexample** (`arXiv:2510.12244v5`, lines 55–85):
for `TauCeti.negSqrtRay` (`f(x) = -√x` on `[0, ∞)`) and `TauCeti.nonposIndicator` (`ι_{(-∞, 0]}`),
their affine joint supporting subspace is `{0}`, and the localized subdifferential sum rule
restores exact additivity at `0`:
`∂(f + g)(0) = ∂(f + ι_{{0}})(0) + ∂(g + ι_{{0}})(0)`. -/
theorem negSqrtRay_nonposIndicator_localized_sum_rule :
    affineJointSupportingSubspace
        {x : ℝ | TauCeti.negSqrtRay x ≠ ⊤} {x : ℝ | TauCeti.nonposIndicator x ≠ ⊤} = {0} ∧
      TauCeti.subdifferential (innerₗ ℝ) (TauCeti.negSqrtRay + TauCeti.nonposIndicator) 0 =
        TauCeti.subdifferential (innerₗ ℝ)
            (TauCeti.negSqrtRay + TauCeti.erealIndicator {0}) 0 +
          TauCeti.subdifferential (innerₗ ℝ)
            (TauCeti.nonposIndicator + TauCeti.erealIndicator {0}) 0 := by
  set C := {x : ℝ | TauCeti.negSqrtRay x ≠ ⊤}
  set D := {x : ℝ | TauCeti.nonposIndicator x ≠ ⊤}
  have hC_eq : C = Set.Ici (0 : ℝ) := by
    ext x
    simp only [C, mem_ofPred_eq, mem_Ici, TauCeti.negSqrtRay_def, ne_eq, ite_eq_right_iff,
      EReal.coe_ne_top, imp_false, not_not]
  have hD_eq : D = Set.Iic (0 : ℝ) := by
    ext x
    simp only [D, mem_ofPred_eq, mem_Iic, TauCeti.nonposIndicator_def, ne_eq, ite_eq_right_iff,
      EReal.zero_ne_top, imp_false, not_not]
  have hCD : C ∩ D = {0} := TauCeti.dom_negSqrtRay_inter_dom_nonposIndicator
  have hsub_eq : C - D = Set.Ici (0 : ℝ) := by
    rw [hC_eq, hD_eq]
    ext z
    simp only [Set.mem_sub, mem_Ici, mem_Iic]
    exact ⟨by rintro ⟨c, hc, d, hd, rfl⟩; linarith,
      fun hz ↦ ⟨z, hz, 0, le_rfl, sub_zero z⟩⟩
  have hface_0 : generatedFace (Set.Ici (0 : ℝ)) {0} = {0} := by
    refine generatedFace_eq_self (Set.isConvexFace_iff.2 ⟨convex_singleton (0 : ℝ),
      ⟨singleton_subset_iff.2 le_rfl, ?_⟩⟩)
    intro x hx y hy z hz hzxy
    rw [mem_singleton_iff] at hz ⊢
    subst hz
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hzxy
    rw [smul_eq_mul, smul_eq_mul] at heq
    have hax_nonneg : 0 ≤ a * x := mul_nonneg ha.le hx
    have hby_nonneg : 0 ≤ b * y := mul_nonneg hb.le hy
    have hax_zero : a * x = 0 := by linarith
    exact (mul_eq_zero.1 hax_zero).resolve_left ha.ne'
  have hT_bot : jointSupportingSubspace C D = ⊥ := by
    rw [jointSupportingSubspace_def, hsub_eq, hface_0, Submodule.span_singleton_eq_bot]
  have hTa_zero : affineJointSupportingSubspace C D = {0} := by
    rw [affineJointSupportingSubspace_def, hT_bot, hCD]
    ext z
    simp
  refine ⟨hTa_zero, ?_⟩
  have hsum := subdifferential_add_eq_localized
    TauCeti.isProper_negSqrtRay TauCeti.isProper_nonposIndicator
    TauCeti.convex_epigraph_negSqrtRay TauCeti.convex_epigraph_nonposIndicator 0
  dsimp only at hsum
  rw [hTa_zero] at hsum
  exact hsum

end BoundaryResolution

end Papers.arxiv_2510_12244

end
