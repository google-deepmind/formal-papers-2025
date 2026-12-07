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

public import Papers.arxiv_2510_12244.MainResults
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Structural Bridges, Counterexample Negations, and Non-Degenerate Witnesses

Companion verification and bridge theorems for `arXiv:2510.12244v5`:

1. Point nested normal cone formula `N_C^U(x) = N_{C ∩ (U + {x})}(x) ∩ U`
   (`pointNestedNormalCone_eq_normalCone_inter`).
2. Separation bridges (`AreProperlySeparatedIn.areSeparatedIn`,
   `areProperlySeparatedIn_top_iff_disjoint_intrinsicInterior`,
   `exists_affineSubspace_eq_affineJointSupportingSubspace`).
3. Minimization formulation of exact Fenchel–Rockafellar strong duality
   (`exact_fenchel_rockafellar_dual_min`).
4. Explicit universal negation of the unrepaired Section 5.3 KKT sign statement
   (`not_kkt_conditions_exact_dual_unrepaired`).
5. Complete Section 1 naive subdifferential sum-rule failure on `TauCeti.negSqrtRay` and
   `TauCeti.nonposIndicator` (`negSqrtRay_nonposIndicator_naive_sum_rule_fails`).
6. Unconditional non-degenerate 2D composite convex program witness on `EuclideanSpace ℝ (Fin 2)`
   (`compositeConvexProgram_nondegenerate_2d_witness`).

## Source correspondence

Read against `Longform_calculus_of_sub-differentials_output.tex`
(`arXiv:2510.12244v5`):

* Section 1 (boundary counterexample, lines 55–85):
  `negSqrtRay_nonposIndicator_naive_sum_rule_fails`.
* Section 4 (`\label{loc:proper_separation_of_sets.statement}`, lines 350–380):
  `AreProperlySeparatedIn.areSeparatedIn`,
  `areProperlySeparatedIn_top_iff_disjoint_intrinsicInterior`,
  `exists_affineSubspace_eq_affineJointSupportingSubspace`.
* Section 5 (`\label{loc:exact_fenchel:rockafellar_dual.statement}`, lines 590–625):
  `exact_fenchel_rockafellar_dual_min`, `not_kkt_conditions_exact_dual_unrepaired`,
  `compositeConvexProgram_nondegenerate_2d_witness`.
* Section 6.1 (point nested normal cone definition, line 789):
  `pointNestedNormalCone_eq_normalCone_inter`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_12244

/-! ### Point nested normal cones and separation bridges -/

section Bridges

/-- Point nested normal cone formula (`arXiv:2510.12244v5`, line 789):
`N_C^U(x) = N_{C ∩ (U + {x})}(x) ∩ U`. -/
theorem pointNestedNormalCone_eq_normalCone_inter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (x : E) (U : Submodule ℝ E) :
    pointNestedNormalCone C x U =
      Optimization.normalCone (C ∩ ((U : Set E) + {x})) x ∩ (U : Set E) := by
  ext v
  simp only [mem_inter_iff, mem_pointNestedNormalCone_iff, Optimization.mem_normalCone_iff,
    SetLike.mem_coe]
  have hx_add : x ∈ (U : Set E) + {x} := ⟨0, U.zero_mem, x, rfl, zero_add x⟩
  refine ⟨fun ⟨hxC, hvU, hcone⟩ ↦ ⟨⟨⟨hxC, hx_add⟩, fun y hy ↦ ?_⟩, hvU⟩,
    fun ⟨⟨⟨hxC, _⟩, hcone⟩, hvU⟩ ↦ ⟨hxC, hvU, fun y hy ↦ ?_⟩⟩
  · rw [real_inner_comm]; exact hcone y hy
  · rw [real_inner_comm]; exact hcone y hy

/-- Proper separation in an affine subspace `V` implies separation in `V`. -/
theorem AreProperlySeparatedIn.areSeparatedIn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : AffineSubspace ℝ E} {C D : Set E}
    (h : AreProperlySeparatedIn V C D) : AreSeparatedIn V C D := by
  rcases areProperlySeparatedIn_iff.1 h with ⟨hC, hD, u, hu_dir, hu0, hle, _⟩
  exact areSeparatedIn_iff.2 ⟨hC, hD, u, hu_dir, hu0, hle⟩

/-- In finite dimensions, nonempty convex sets `C, D` are properly separated in `⊤` if and only
if their intrinsic interiors are disjoint. -/
theorem areProperlySeparatedIn_top_iff_disjoint_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    AreProperlySeparatedIn ⊤ C D ↔ Disjoint (intrinsicInterior ℝ C) (intrinsicInterior ℝ D) := by
  rw [areProperlySeparatedIn_iff,
    Convex.disjoint_intrinsicInterior_iff_exists_hyperplane_properly_separating hC hD hCne hDne]
  constructor
  · rintro ⟨_, _, u, _, hu0, hle, ⟨c₀, hc₀, d₀, hd₀, hlt⟩⟩
    let S : Set ℝ := (fun c ↦ inner ℝ u c) '' C
    have hSne : S.Nonempty := hCne.image _
    have hSbdd : BddAbove S := ⟨inner ℝ u d₀, by rintro _ ⟨c, hc, rfl⟩; exact hle c hc d₀ hd₀⟩
    refine ⟨u, sSup S, hu0, fun c hc ↦ le_csSup hSbdd ⟨c, hc, rfl⟩, fun d hd ↦ ?_,
      ⟨c₀, hc₀, d₀, hd₀, hlt⟩⟩
    exact csSup_le hSne (by rintro _ ⟨c, hc, rfl⟩; exact hle c hc d hd)
  · rintro ⟨u, β, hu0, hC_le, hD_ge, ⟨c₀, hc₀, d₀, hd₀, hlt⟩⟩
    have hu_dir : u ∈ (⊤ : AffineSubspace ℝ E).direction := by
      rw [AffineSubspace.direction_top]; exact Submodule.mem_top
    exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, u, hu_dir, hu0,
      fun c hc d hd ↦ (hC_le c hc).trans (hD_ge d hd), ⟨c₀, hc₀, d₀, hd₀, hlt⟩⟩

/-- For convex sets `C, D` in a finite-dimensional real inner product space,
`affineJointSupportingSubspace C D` is the underlying set of an `AffineSubspace ℝ E`. -/
theorem exists_affineSubspace_eq_affineJointSupportingSubspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    ∃ TaAff : AffineSubspace ℝ E, (TaAff : Set E) = affineJointSupportingSubspace C D := by
  by_cases hCD : (C ∩ D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hCD
    refine ⟨AffineSubspace.mk' x₀ (jointSupportingSubspace C D), ?_⟩
    rw [(affineJointSupportingSubspace_eq_add_singleton hC hD hx₀).1]
    ext y
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_add,
      mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨y - x₀, hy, x₀, rfl, sub_add_cancel y x₀⟩,
      by rintro ⟨u, hu, z, rfl, rfl⟩; simpa using hu⟩
  · rw [not_nonempty_iff_eq_empty] at hCD
    refine ⟨(⊥ : AffineSubspace ℝ E), ?_⟩
    simp [affineJointSupportingSubspace_of_inter_empty hCD]

end Bridges

/-! ### Dual minimization form, KKT sign negation, and Section 1 boundary pathology -/

section DualityAndBoundaryWitnesses

private lemma ereal_neg_add_of_same_bot_status {a b : EReal}
    (h : (a ≠ ⊥ ∧ b ≠ ⊥) ∨ (a = ⊥ ∧ b = ⊥)) :
    -(a + b) = -a - b := by
  rcases h with ⟨ha, hb⟩ | ⟨rfl, rfl⟩
  · rcases eq_or_ne a ⊤ with rfl | ha_top
    · rw [EReal.top_add_of_ne_bot hb]; simp
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · rw [EReal.add_top_of_ne_bot ha]; simp
    lift a to ℝ using ⟨ha_top, ha⟩
    lift b to ℝ using ⟨hb_top, hb⟩
    simp only [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_sub]
    ring_nf
  · simp

private lemma ereal_neg_le_of_neg_le {a b : EReal} (h : -a ≤ b) : -b ≤ a := by
  cases a <;> cases b <;> simp_all [← EReal.coe_neg]; linarith

/-- **Minimization form of the exact Fenchel–Rockafellar dual**: the negated primal optimal value
`-primalValue P.f P.g P.A` is attained as the global minimum (`IsLeast`) of the localized dual
objective `w ↦ (f + ι_{A⁻¹(Ta)})⋆(A† w) + (g + ι_{Ta})⋆(-w)`. -/
theorem exact_fenchel_rockafellar_dual_min
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : CompositeConvexProgram E F) :
    let Ta := affineJointSupportingSubspace (P.A '' {x | P.f x ≠ ⊤}) {w | P.g w ≠ ⊤}
    let Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
    ∃ y : F, primalValue P.f P.g P.A =
        -(TauCeti.fenchelConjugate (innerₗ E)
            (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) (Astar y) +
          TauCeti.fenchelConjugate (innerₗ F)
            (P.g + TauCeti.erealIndicator Ta) (-y)) ∧
      IsLeast ((fun w : F ↦
        TauCeti.fenchelConjugate (innerₗ E)
          (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) (Astar w) +
        TauCeti.fenchelConjugate (innerₗ F)
          (P.g + TauCeti.erealIndicator Ta) (-w)) '' Set.univ)
        (-primalValue P.f P.g P.A) := by
  dsimp only
  set C := P.A '' {x : E | P.f x ≠ ⊤}
  set D := {w : F | P.g w ≠ ⊤}
  set Ta := affineJointSupportingSubspace C D
  set Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
  set f' := P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)
  set g' := P.g + TauCeti.erealIndicator Ta
  have hC : Convex ℝ C := (TauCeti.convex_setOf_ne_top P.hf_convex).linear_image P.A
  have hD : Convex ℝ D := TauCeti.convex_setOf_ne_top P.hg_convex
  have hsame : ∀ w : F,
      (TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) ≠ ⊥ ∧
        TauCeti.fenchelConjugate (innerₗ F) g' (-w) ≠ ⊥) ∨
      (TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) = ⊥ ∧
        TauCeti.fenchelConjugate (innerₗ F) g' (-w) = ⊥) := by
    intro w
    by_cases hCD : (C ∩ D).Nonempty
    · obtain ⟨_, ⟨x₀, hfx₀, rfl⟩, hgAx₀⟩ := hCD
      change P.f x₀ ≠ ⊤ at hfx₀
      change P.g (P.A x₀) ≠ ⊤ at hgAx₀
      have hPAx₀_Ta : P.A x₀ ∈ Ta :=
        (affineJointSupportingSubspace_eq_add_singleton hC hD ⟨⟨x₀, hfx₀, rfl⟩, hgAx₀⟩).2
          ⟨⟨x₀, hfx₀, rfl⟩, hgAx₀⟩
      have hf'_x₀ : f' x₀ ≠ ⊤ := by
        simp [f', Pi.add_apply, TauCeti.erealIndicator_of_mem (show x₀ ∈ P.A ⁻¹' Ta from hPAx₀_Ta),
          hfx₀]
      have hg'_Ax₀ : g' (P.A x₀) ≠ ⊤ := by
        simp [g', Pi.add_apply, TauCeti.erealIndicator_of_mem hPAx₀_Ta, hgAx₀]
      exact Or.inl ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ E) hf'_x₀ (Astar w),
        TauCeti.fenchelConjugate_ne_bot (innerₗ F) hg'_Ax₀ (-w)⟩
    · rw [not_nonempty_iff_eq_empty] at hCD
      have hTa_empty : Ta = ∅ := affineJointSupportingSubspace_of_inter_empty hCD
      have hf'_top : f' = ⊤ := by
        ext z
        simp [f', Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
          EReal.add_top_of_ne_bot (P.hf_proper.ne_bot z)]
      have hg'_top : g' = ⊤ := by
        ext z
        simp [g', Pi.add_apply, hTa_empty, TauCeti.erealIndicator_empty,
          EReal.add_top_of_ne_bot (P.hg_proper.ne_bot z)]
      exact Or.inr ⟨by rw [hf'_top, TauCeti.fenchelConjugate_eq_bot_iff]; intro _; rfl,
        by rw [hg'_top, TauCeti.fenchelConjugate_eq_bot_iff]; intro _; rfl⟩
  have hneg_obj : ∀ w : F,
      -TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) -
        TauCeti.fenchelConjugate (innerₗ F) g' (-w) =
      -(TauCeti.fenchelConjugate (innerₗ E) f' (Astar w) +
        TauCeti.fenchelConjugate (innerₗ F) g' (-w)) :=
    fun w ↦ (ereal_neg_add_of_same_bot_status (hsame w)).symm
  obtain ⟨y, hgap, hgreatest⟩ := exact_fenchel_rockafellar_dual P
  have hgap' : primalValue P.f P.g P.A =
      -(TauCeti.fenchelConjugate (innerₗ E) f' (Astar y) +
        TauCeti.fenchelConjugate (innerₗ F) g' (-y)) := by rw [hgap, hneg_obj y]
  refine ⟨y, hgap', ⟨y, Set.mem_univ y, by rw [hgap', neg_neg]⟩, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  have hle := hgreatest.2 ⟨w, Set.mem_univ w, rfl⟩
  dsimp only at hle
  rw [hneg_obj w] at hle
  exact ereal_neg_le_of_neg_le hle

/-- **Universal negation of the unrepaired Section 5.3 KKT conditions**
(`\label{loc:optimality_condition_for_the_exact_fr_dual.statement}` of `arXiv:2510.12244v5`):
the printed equivalence with `+y` in the dual subdifferential fails for composite convex programs
even on `ℝ`. -/
theorem not_kkt_conditions_exact_dual_unrepaired :
    ¬ ∀ (P : CompositeConvexProgram ℝ ℝ) (x : ℝ),
      let Ta := affineJointSupportingSubspace (P.A '' {z | P.f z ≠ ⊤}) {w | P.g w ≠ ⊤}
      let Astar := (ContinuousLinearMap.adjoint P.A.toContinuousLinearMap).toLinearMap
      IsProgramMinimizer P.f P.g P.A x ↔
        ∃ y : ℝ, P.A x ∈ TauCeti.subdifferential (innerₗ ℝ)
            (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g + TauCeti.erealIndicator Ta)) y ∧
          Astar y ∈ TauCeti.subdifferential (innerₗ ℝ)
            (P.f + TauCeti.erealIndicator (P.A ⁻¹' Ta)) x := by
  intro hall
  obtain ⟨P, x, hmin, hnot⟩ := kkt_conditions_exact_dual_unrepaired_counterexample
  exact hnot ((hall P x).1 hmin)

private lemma mem_subdifferential_inner_real_iff (f : ℝ → EReal) (x v : ℝ) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) f x ↔
      (v • ContinuousLinearMap.id ℝ ℝ) ∈
        TauCeti.subdifferential (topDualPairing ℝ ℝ).flip f x := by
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, RCLike.inner_apply,
    conj_trivial, LinearMap.flip_apply, topDualPairing_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]

private lemma add_erealIndicator_singleton_zero {f : ℝ → EReal}
    (hf0 : f 0 = 0) (hfbot : ∀ x, f x ≠ ⊥) :
    f + TauCeti.erealIndicator ({0} : Set ℝ) = TauCeti.erealIndicator {0} := by
  ext x
  simp only [Pi.add_apply]
  by_cases hx : x = 0
  · subst hx; rw [hf0, TauCeti.erealIndicator_of_mem (mem_singleton 0), add_zero]
  · rw [TauCeti.erealIndicator_of_notMem (mem_singleton_iff.not.2 hx),
      EReal.add_top_of_ne_bot (hfbot x)]

private lemma subdifferential_erealIndicator_singleton_zero :
    TauCeti.subdifferential (innerₗ ℝ) (TauCeti.erealIndicator ({0} : Set ℝ)) 0 = Set.univ := by
  ext v
  simp only [mem_univ, iff_true, TauCeti.mem_subdifferential_iff,
    TauCeti.erealIndicator_of_mem (mem_singleton (0 : ℝ)), ne_eq, EReal.zero_ne_bot,
    not_false_eq_true, EReal.zero_ne_top, zero_add, sub_zero, true_and]
  intro x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [TauCeti.erealIndicator_of_notMem (mem_singleton_iff.not.2 hx)]; exact le_top

/-- **Failure of the naive subdifferential sum rule vs. localized restoration**
(`arXiv:2510.12244v5`, Section 1): for `f = TauCeti.negSqrtRay` and `g = TauCeti.nonposIndicator`,
`∂f(0) = ∅`, `∂g(0) = [0, ∞)`, `∂f(0) + ∂g(0) = ∅`, while `∂(f + g)(0) = ℝ` and both localized
subdifferentials `∂(f + ι_{{0}})(0)` and `∂(g + ι_{{0}})(0)` equal `ℝ`. -/
theorem negSqrtRay_nonposIndicator_naive_sum_rule_fails :
    TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 = ∅ ∧
      TauCeti.subdifferential (innerₗ ℝ) TauCeti.nonposIndicator 0 =
        {v : ℝ | 0 ≤ v} ∧
      TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 +
        TauCeti.subdifferential (innerₗ ℝ) TauCeti.nonposIndicator 0 = ∅ ∧
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.negSqrtRay + TauCeti.nonposIndicator) 0 = Set.univ ∧
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.negSqrtRay + TauCeti.erealIndicator {0}) 0 = Set.univ ∧
      TauCeti.subdifferential (innerₗ ℝ)
        (TauCeti.nonposIndicator + TauCeti.erealIndicator {0}) 0 = Set.univ := by
  have h1 : TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 = ∅ := by
    ext v; rw [mem_subdifferential_inner_real_iff, TauCeti.subdifferential_negSqrtRay_zero]; simp
  have h2 : TauCeti.subdifferential (innerₗ ℝ) TauCeti.nonposIndicator 0 = {v : ℝ | 0 ≤ v} := by
    ext v; rw [mem_subdifferential_inner_real_iff,
      TauCeti.subdifferential_nonposIndicator_zero]; simp
  have h3 : TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 +
      TauCeti.subdifferential (innerₗ ℝ) TauCeti.nonposIndicator 0 = ∅ := by
    rw [h1, Set.empty_add]
  have h4 : TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.negSqrtRay + TauCeti.nonposIndicator) 0 = Set.univ := by
    ext v
    rw [mem_subdifferential_inner_real_iff,
      TauCeti.subdifferential_negSqrtRay_add_nonposIndicator_zero]
    simp
  have h5 : TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.negSqrtRay + TauCeti.erealIndicator {0}) 0 = Set.univ := by
    rw [add_erealIndicator_singleton_zero (by simp) TauCeti.isProper_negSqrtRay.ne_bot,
      subdifferential_erealIndicator_singleton_zero]
  have h6 : TauCeti.subdifferential (innerₗ ℝ)
      (TauCeti.nonposIndicator + TauCeti.erealIndicator {0}) 0 = Set.univ := by
    rw [add_erealIndicator_singleton_zero (by simp) TauCeti.isProper_nonposIndicator.ne_bot,
      subdifferential_erealIndicator_singleton_zero]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end DualityAndBoundaryWitnesses

/-! ### Non-degenerate 2D composite convex program witness -/

section NonDegenerateWitness

private def witnessUpperHalf : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1}

private def witnessLowerHalf : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w : EuclideanSpace ℝ (Fin 2) | w 1 ≤ 0}

private def witnessHorizAxis : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0}
  add_mem' {a b} ha hb := by
    change a 1 = 0 at ha; change b 1 = 0 at hb; change (a + b) 1 = 0; simp [ha, hb]
  zero_mem' := by change (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; simp
  smul_mem' c {x} hx := by
    change x 1 = 0 at hx; change (c • x) 1 = 0; simp [hx]

private lemma mem_witnessHorizAxis_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ witnessHorizAxis ↔ z 1 = 0 := Iff.rfl

private lemma convex_witnessUpperHalf : Convex ℝ witnessUpperHalf := by
  intro x hx y hy a b ha hb hab
  simp only [witnessUpperHalf, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  nlinarith

private lemma convex_witnessLowerHalf : Convex ℝ witnessLowerHalf := by
  intro x hx y hy a b ha hb hab
  simp only [witnessLowerHalf, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  nlinarith

private noncomputable def witnessG : EuclideanSpace ℝ (Fin 2) → EReal :=
  fun w ↦ ((w 0 ^ 2 / 2 : ℝ) : EReal) + TauCeti.erealIndicator witnessLowerHalf w

private lemma witnessG_proper : TauCeti.IsProper witnessG := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun w ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    TauCeti.erealIndicator_ne_bot _ w⟩, 0, ?_⟩
  simp [witnessG, witnessLowerHalf]

private lemma witnessG_convex : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | witnessG q.1 ≤
    q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [witnessG, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd] at hq₁ hq₂ ⊢
  have h1_top : ((q₁.1 0 ^ 2 / 2 : ℝ) : EReal) + TauCeti.erealIndicator witnessLowerHalf q₁.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hq₁
  have h2_top : ((q₂.1 0 ^ 2 / 2 : ℝ) : EReal) + TauCeti.erealIndicator witnessLowerHalf q₂.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hq₂
  have hq₁_mem : q₁.1 ∈ witnessLowerHalf := by
    by_contra hnot; apply h1_top
    rw [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hq₂_mem : q₂.1 ∈ witnessLowerHalf := by
    by_contra hnot; apply h2_top
    rw [TauCeti.erealIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  rw [TauCeti.erealIndicator_of_mem hq₁_mem, add_zero, EReal.coe_le_coe_iff] at hq₁
  rw [TauCeti.erealIndicator_of_mem hq₂_mem, add_zero, EReal.coe_le_coe_iff] at hq₂
  rw [TauCeti.erealIndicator_of_mem (convex_witnessLowerHalf hq₁_mem hq₂_mem ha hb hab),
    add_zero, EReal.coe_le_coe_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq : (a * q₁.1 0 + b * q₂.1 0) ^ 2 ≤ a * q₁.1 0 ^ 2 + b * q₂.1 0 ^ 2 := by
    have hdiff := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (q₁.1 0 - q₂.1 0))
    calc (a * q₁.1 0 + b * q₂.1 0) ^ 2
        = (a + b) * (a * q₁.1 0 ^ 2 + b * q₂.1 0 ^ 2) - a * b * (q₁.1 0 - q₂.1 0) ^ 2 := by ring
      _ ≤ 1 * (a * q₁.1 0 ^ 2 + b * q₂.1 0 ^ 2) - 0 := by rw [hab]; linarith
      _ = a * q₁.1 0 ^ 2 + b * q₂.1 0 ^ 2 := by ring
  nlinarith

private lemma witnessG_lsc : LowerSemicontinuous witnessG := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp [isClosed_univ]
  rcases eq_or_ne y ⊥ with rfl | hy_bot
  · have hemp : witnessG ⁻¹' Iic ⊥ = ∅ := by
      ext w; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact witnessG_proper.ne_bot w
    rw [hemp]; exact isClosed_empty
  lift y to ℝ using ⟨hy_top, hy_bot⟩
  have hpre : witnessG ⁻¹' Iic (y : EReal) =
      witnessLowerHalf ∩ {w : EuclideanSpace ℝ (Fin 2) | w 0 ^ 2 / 2 ≤ y} := by
    ext w
    simp only [witnessG, mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    by_cases hw : w ∈ witnessLowerHalf
    · rw [TauCeti.erealIndicator_of_mem hw, add_zero, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩
    · rw [TauCeti.erealIndicator_of_notMem hw, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hw, EReal.coe_ne_top]
  rw [hpre]
  have hcl : IsClosed witnessLowerHalf :=
    isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1) continuous_const
  exact hcl.inter (isClosed_le (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).pow 2).div_const 2)
    continuous_const)

private noncomputable def witnessProgram :
    CompositeConvexProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  f := TauCeti.erealIndicator witnessUpperHalf
  g := witnessG
  A := LinearMap.id
  hf_proper := TauCeti.isProper_erealIndicator_iff.2 ⟨0, by simp [witnessUpperHalf]⟩
  hg_proper := witnessG_proper
  hf_convex := TauCeti.convex_epigraph_erealIndicator_iff.2 convex_witnessUpperHalf
  hg_convex := witnessG_convex
  hf_lsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))
  hg_lsc := witnessG_lsc

private lemma jointSupportingSubspace_witness_eq :
    jointSupportingSubspace witnessUpperHalf witnessLowerHalf = witnessHorizAxis := by
  refine le_antisymm ?_ ?_
  · have hsub_eq : witnessUpperHalf - witnessLowerHalf = witnessUpperHalf := by
      ext z
      simp only [Set.mem_sub, witnessUpperHalf, witnessLowerHalf, mem_ofPred_eq]
      refine ⟨?_, fun hz ↦ ⟨z, hz, 0, by simp, sub_zero z⟩⟩
      rintro ⟨c, hc, d, hd, rfl⟩
      change 0 ≤ c 1 - d 1
      linarith
    rw [jointSupportingSubspace_def, hsub_eq]
    have hface : Set.IsConvexFace witnessUpperHalf (witnessHorizAxis : Set _) := by
      refine Set.isConvexFace_iff.2 ⟨witnessHorizAxis.convex,
        ⟨fun z hz ↦ by
          rw [SetLike.mem_coe, mem_witnessHorizAxis_iff] at hz
          change 0 ≤ z 1; linarith, ?_⟩⟩
      intro x hx y hy z hz hzxy
      obtain ⟨a, b, ha, hb, _, rfl⟩ := hzxy
      rw [SetLike.mem_coe, mem_witnessHorizAxis_iff] at hz ⊢
      change 0 ≤ x 1 at hx; change 0 ≤ y 1 at hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz
      have hax : a * x 1 = 0 := by nlinarith
      exact (mul_eq_zero.1 hax).resolve_left ha.ne'
    exact Submodule.span_le.2 (generatedFace_subset hface
      (singleton_subset_iff.2 witnessHorizAxis.zero_mem))
  · intro z hz
    rw [mem_witnessHorizAxis_iff] at hz
    have hz_inter : z ∈ witnessUpperHalf ∩ witnessLowerHalf :=
      ⟨by change 0 ≤ z 1; linarith, by change z 1 ≤ 0; linarith⟩
    have h0_inter : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessUpperHalf ∩ witnessLowerHalf := by
      simp [witnessUpperHalf, witnessLowerHalf]
    have hsub := sub_inter_subset_jointSupportingSubspace
      convex_witnessUpperHalf convex_witnessLowerHalf
    simpa using hsub ⟨z, hz_inter, 0, h0_inter, rfl⟩

/-- **Unconditional non-degenerate 2D composite convex program witness**: on
`EuclideanSpace ℝ (Fin 2)`, taking `C = {x | 0 ≤ x 1}` and `D = {w | w 1 ≤ 0}` with
`f = ι_C`, `g(w) = w_0^2 / 2 + ι_D(w)`, and `A = id` yields a proper nontrivial joint supporting
subspace `⊥ < T < ⊤` (`T = {z | z 1 = 0}`), a nonempty proper affine joint supporting subspace
`∅ ≠ T_a ≠ univ`, disjoint relative interiors `rint(C) ∩ rint(D) = ∅`, and primal attainment at
`x₀ = 0`. -/
theorem compositeConvexProgram_nondegenerate_2d_witness :
    ∃ (P : CompositeConvexProgram (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (x₀ : EuclideanSpace ℝ (Fin 2)),
      let C := P.A '' {x | P.f x ≠ ⊤}
      let D := {w | P.g w ≠ ⊤}
      let T := jointSupportingSubspace C D
      let Ta := affineJointSupportingSubspace C D
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) < T ∧
        T < ⊤ ∧
        Ta.Nonempty ∧
        Ta ≠ Set.univ ∧
        intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D = ∅ ∧
        IsProgramMinimizer P.f P.g P.A x₀ := by
  refine ⟨witnessProgram, 0, ?_⟩
  dsimp only
  have hC_eq : witnessProgram.A '' {x | witnessProgram.f x ≠ ⊤} = witnessUpperHalf := by
    ext x; simp [witnessProgram, TauCeti.erealIndicator_eq_top_iff]
  have hD_eq : {w | witnessProgram.g w ≠ ⊤} = witnessLowerHalf := by
    ext w
    simp only [witnessProgram, witnessG, mem_ofPred_eq, ne_eq]
    by_cases hw : w ∈ witnessLowerHalf
    · simp [hw, EReal.coe_ne_top]
    · rw [TauCeti.erealIndicator_of_notMem hw, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hw]
  rw [hC_eq, hD_eq]
  have hT_eq : jointSupportingSubspace witnessUpperHalf witnessLowerHalf = witnessHorizAxis :=
    jointSupportingSubspace_witness_eq
  have h0_CD : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessUpperHalf ∩ witnessLowerHalf := by
    simp [witnessUpperHalf, witnessLowerHalf]
  have hTa_eq : affineJointSupportingSubspace witnessUpperHalf witnessLowerHalf =
      (witnessHorizAxis : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [(affineJointSupportingSubspace_eq_add_singleton
      convex_witnessUpperHalf convex_witnessLowerHalf h0_CD).1, hT_eq]
    ext z; simp
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_mem : e₀ ∈ witnessHorizAxis := by rw [mem_witnessHorizAxis_iff]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at h0
  have he₁_notMem : e₁ ∉ witnessHorizAxis := by rw [mem_witnessHorizAxis_iff]; simp [e₁]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT_eq, bot_lt_iff_ne_bot]
    intro hbot; rw [hbot, Submodule.mem_bot] at he₀_mem; exact he₀_ne he₀_mem
  · rw [hT_eq, lt_top_iff_ne_top]
    intro htop; apply he₁_notMem; rw [htop]; exact Submodule.mem_top
  · rw [hTa_eq]; exact ⟨0, witnessHorizAxis.zero_mem⟩
  · rw [hTa_eq]; intro huniv; apply he₁_notMem; rw [← SetLike.mem_coe, huniv]; exact mem_univ e₁
  · have hu_dir : -e₁ ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction := by
      rw [AffineSubspace.direction_top]; exact Submodule.mem_top
    rw [← Set.disjoint_iff_inter_eq_empty,
      ← areProperlySeparatedIn_top_iff_disjoint_intrinsicInterior
        convex_witnessUpperHalf convex_witnessLowerHalf ⟨0, h0_CD.1⟩ ⟨0, h0_CD.2⟩,
      areProperlySeparatedIn_iff]
    refine ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, -e₁, hu_dir, neg_ne_zero.2 ?_,
      fun c hc d hd ↦ ?_, ⟨e₁, ?_, 0, h0_CD.2, ?_⟩⟩
    · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at h1
    · simp only [witnessUpperHalf, witnessLowerHalf, mem_ofPred_eq] at hc hd
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff]
      simp only [e₁, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      linarith
    · simp [witnessUpperHalf, e₁]
    · simp only [inner_neg_left, inner_zero_right, Left.neg_neg_iff]
      simp [e₁]
  · rw [isProgramMinimizer_iff]
    have hval0 : witnessProgram.f 0 + witnessProgram.g (witnessProgram.A 0) = 0 := by
      simp only [witnessProgram, witnessG, LinearMap.id_apply,
        TauCeti.erealIndicator_of_mem h0_CD.1, TauCeti.erealIndicator_of_mem h0_CD.2]
      simp
    have hnonneg : ∀ z : EuclideanSpace ℝ (Fin 2),
        (0 : EReal) ≤ witnessProgram.f z + witnessProgram.g (witnessProgram.A z) := by
      intro z
      by_cases hzC : z ∈ witnessUpperHalf
      · by_cases hzD : z ∈ witnessLowerHalf
        · simp only [witnessProgram, witnessG, LinearMap.id_apply,
            TauCeti.erealIndicator_of_mem hzC, TauCeti.erealIndicator_of_mem hzD, ← EReal.coe_zero]
          norm_cast; positivity
        · simp only [witnessProgram, witnessG, LinearMap.id_apply,
            TauCeti.erealIndicator_of_mem hzC, TauCeti.erealIndicator_of_notMem hzD,
            zero_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), le_top]
      · simp only [witnessProgram, LinearMap.id_apply, TauCeti.erealIndicator_of_notMem hzC,
          EReal.top_add_of_ne_bot (witnessG_proper.ne_bot z), le_top]
    have hprimal : primalValue witnessProgram.f witnessProgram.g witnessProgram.A = 0 := by
      rw [primalValue_def]
      exact le_antisymm ((iInf_le _ 0).trans_eq hval0) (le_iInf hnonneg)
    rw [hprimal, hval0]
    exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, rfl⟩

end NonDegenerateWitness

end Papers.arxiv_2510_12244

end
