module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauritz van Luijk, Alexander Stottmeister,
   Henrik Wilming, "Uniqueness of purifications is equivalent to Haag duality", arXiv:2509.12911
   (v1), https://arxiv.org/abs/2509.12911v1, DOI: https://doi.org/10.1103/d7nm-gx37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Zorn
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Maximal Partial Isometries Between Projections in a von Neumann Algebra

Zorn's lemma construction of a maximal partial isometry `w₀ ∈ M` with initial projection below `e`
and final projection below `f`, used in Section 3 of van Luijk, Stottmeister, and Wilming
(`arXiv:2509.12911v1`) to extend a partial isometry to an isometry on a central carrier projection.

## Main declarations

* `Papers.arxiv_2509_12911.exists_maximal_partialIsometry_between`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder

namespace Papers.arxiv_2509_12911

section PartialIsometryOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma partialIsometry_star_mul_self_of_le {x₁ x₂ : H →L[ℂ] H}
    (hx₁ : x₁ * star x₁ * x₁ = x₁) (hx₂ : x₂ * star x₂ * x₂ = x₂)
    (h : x₂ * (star x₁ * x₁) = x₁) :
    (star x₂ * x₂) * (star x₁ * x₁) = star x₁ * x₁ ∧
      (star x₁ * x₁) * (star x₂ * x₂) = star x₁ * x₁ := by
  let p₁ : H →L[ℂ] H := star x₁ * x₁
  let p₂ : H →L[ℂ] H := star x₂ * x₂
  have hp_eq : p₂ * p₁ = star x₂ * x₁ := by dsimp [p₂, p₁]; rw [mul_assoc, h]
  have hp_eq_star : p₁ * p₂ = star x₁ * x₂ := by
    dsimp [p₁, p₂]
    have := congrArg star hp_eq
    dsimp [p₁, p₂] at this
    simpa [star_mul, star_star] using this
  have hp121 : p₁ * p₂ * p₁ = p₁ := by
    calc p₁ * p₂ * p₁ = (star x₁ * x₂) * (star x₁ * x₁) := by rw [hp_eq_star]
      _ = star x₁ * (x₂ * (star x₁ * x₁)) := by simp only [mul_assoc]
      _ = star x₁ * x₁ := by rw [h]
  have hp1_idem : p₁ * p₁ = p₁ := by
    dsimp [p₁]
    calc star x₁ * x₁ * (star x₁ * x₁)
        = star x₁ * (x₁ * star x₁ * x₁) := by simp only [mul_assoc]
      _ = star x₁ * x₁ := by rw [hx₁]
  have hp2_idem : p₂ * p₂ = p₂ := by
    dsimp [p₂]
    calc star x₂ * x₂ * (star x₂ * x₂)
        = star x₂ * (x₂ * star x₂ * x₂) := by simp only [mul_assoc]
      _ = star x₂ * x₂ := by rw [hx₂]
  have hp21 : p₂ * p₁ = p₁ := by
    ext v
    have hnorm : ‖(1 - p₂) (p₁ v)‖ ^ 2 = 0 := by
      have h1p2_sa : star (1 - p₂) = 1 - p₂ := by
        dsimp [p₂]; rw [star_sub, star_one, star_mul, star_star]
      have hp1_sa : star p₁ = p₁ := by dsimp [p₁]; rw [star_mul, star_star]
      have h1p2_idem : (1 - p₂) * (1 - p₂) = 1 - p₂ := by
        calc (1 - p₂) * (1 - p₂)
            = 1 - p₂ - p₂ + p₂ * p₂ := by
                simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
          _ = 1 - p₂ := by rw [hp2_idem]; abel
      have hzero : p₁ * (1 - p₂) * p₁ = 0 := by
        calc p₁ * (1 - p₂) * p₁
            = p₁ * p₁ - p₁ * p₂ * p₁ := by
                simp only [sub_mul, mul_sub, mul_one]
          _ = p₁ - p₁ := by rw [hp1_idem, hp121]
          _ = 0 := sub_self p₁
      have hinner : inner ℂ ((1 - p₂) (p₁ v)) ((1 - p₂) (p₁ v)) = 0 := by
        calc inner ℂ ((1 - p₂) (p₁ v)) ((1 - p₂) (p₁ v))
            = inner ℂ ((star (1 - p₂)) ((1 - p₂) (p₁ v))) (p₁ v) := by
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = inner ℂ ((1 - p₂) (p₁ v)) (p₁ v) := by
                rw [h1p2_sa, ← mul_apply_eq_comp, h1p2_idem]
          _ = inner ℂ ((star p₁) ((1 - p₂) (p₁ v))) v := by
                rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = inner ℂ ((p₁ * (1 - p₂) * p₁) v) v := by
                rw [hp1_sa, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_assoc]
          _ = 0 := by rw [hzero, zero_apply, inner_zero_left]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, map_zero]
    have hv0 : (1 - p₂) (p₁ v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hv0
    exact hv0.symm
  have hp12 : p₁ * p₂ = p₁ := by
    have := congrArg star hp21
    have hp1_sa : star p₁ = p₁ := by dsimp [p₁]; rw [star_mul, star_star]
    have hp2_sa : star p₂ = p₂ := by dsimp [p₂]; rw [star_mul, star_star]
    simpa [star_mul, hp1_sa, hp2_sa] using this
  exact ⟨hp21, hp12⟩

/-- Existence of a maximal partial isometry `w₀ ∈ M` with initial projection below `e` and final
projection below `f`, such that `(e - w₀* w₀) y* y = y* y` and `(f - w₀ w₀*) y y* = y y*` forces
`y = 0` for every partial isometry `y ∈ M`. -/
theorem exists_maximal_partialIsometry_between
    {M : VonNeumannAlgebra H} {e f : H →L[ℂ] H}
    (he_sa : star e = e) (he_idem : e * e = e)
    (hf_sa : star f = f) (hf_idem : f * f = f) :
    ∃ w₀ ∈ M, w₀ * star w₀ * w₀ = w₀ ∧ e * (star w₀ * w₀) = star w₀ * w₀ ∧
      f * (w₀ * star w₀) = w₀ * star w₀ ∧
      ∀ y ∈ M, y * star y * y = y →
        (e - star w₀ * w₀) * (star y * y) = star y * y →
        (f - w₀ * star w₀) * (y * star y) = y * star y → y = 0 := by
  let PI : Set (H →L[ℂ] H) :=
    {x | x ∈ M ∧ x * star x * x = x ∧ e * (star x * x) = star x * x ∧ f * (x * star x) = x * star x}
  let rel : PI → PI → Prop := fun x₁ x₂ ↦ x₂.1 * (star x₁.1 * x₁.1) = x₁.1
  have hrel_refl : ∀ x : PI, rel x x := fun x ↦ by
    dsimp [rel]; rw [← mul_assoc]; exact x.2.2.1
  have hrel_trans : ∀ x₁ x₂ x₃ : PI, rel x₁ x₂ → rel x₂ x₃ → rel x₁ x₃ := fun x₁ x₂ x₃ h12 h23 ↦ by
    dsimp [rel] at h12 h23 ⊢
    have hp12 := (partialIsometry_star_mul_self_of_le x₁.2.2.1 x₂.2.2.1 h12).1
    calc x₃.1 * (star x₁.1 * x₁.1)
        = x₃.1 * ((star x₂.1 * x₂.1) * (star x₁.1 * x₁.1)) := by rw [hp12]
      _ = (x₃.1 * (star x₂.1 * x₂.1)) * (star x₁.1 * x₁.1) := by simp only [mul_assoc]
      _ = x₁.1 := by rw [h23, h12]
  have hchain : ∀ C : Set PI, IsChain rel C → ∃ ub : PI, ∀ x ∈ C, rel x ub := by
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨⟨0, zero_mem M, by simp, by simp, by simp⟩, fun _ hx ↦ False.elim hx⟩
    have hdom : ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∃ x₃ ∈ C,
        x₃.1 * (star x₁.1 * x₁.1) = x₁.1 ∧ x₃.1 * (star x₂.1 * x₂.1) = x₂.1 := by
      intro x₁ hx₁ x₂ hx₂
      rcases eq_or_ne x₁ x₂ with rfl | hne
      · exact ⟨x₁, hx₁, hrel_refl x₁, hrel_refl x₁⟩
      · rcases hC hx₁ hx₂ hne with h12 | h21
        · exact ⟨x₂, hx₂, h12, hrel_refl x₂⟩
        · exact ⟨x₁, hx₁, hrel_refl x₁, h21⟩
    let K₀ : Submodule ℂ H :=
      { carrier := {u | ∃ x ∈ C, (star x.1 * x.1) u = u}
        add_mem' := by
          rintro u v ⟨x₁, hx₁, hu⟩ ⟨x₂, hx₂, hv⟩
          obtain ⟨x₃, hx₃, h13, h23⟩ := hdom x₁ hx₁ x₂ hx₂
          refine ⟨x₃, hx₃, ?_⟩
          have hp1 := (partialIsometry_star_mul_self_of_le x₁.2.2.1 x₃.2.2.1 h13).1
          have hp2 := (partialIsometry_star_mul_self_of_le x₂.2.2.1 x₃.2.2.1 h23).1
          have hu3 : (star x₃.1 * x₃.1) u = u := by
            calc (star x₃.1 * x₃.1) u
                = (star x₃.1 * x₃.1) ((star x₁.1 * x₁.1) u) := congrArg _ hu.symm
              _ = ((star x₃.1 * x₃.1) * (star x₁.1 * x₁.1)) u :=
                  (mul_apply_eq_comp _ _ u).symm
              _ = (star x₁.1 * x₁.1) u := by rw [hp1]
              _ = u := hu
          have hv3 : (star x₃.1 * x₃.1) v = v := by
            calc (star x₃.1 * x₃.1) v
                = (star x₃.1 * x₃.1) ((star x₂.1 * x₂.1) v) := congrArg _ hv.symm
              _ = ((star x₃.1 * x₃.1) * (star x₂.1 * x₂.1)) v :=
                  (mul_apply_eq_comp _ _ v).symm
              _ = (star x₂.1 * x₂.1) v := by rw [hp2]
              _ = v := hv
          rw [map_add, hu3, hv3]
        zero_mem' := by
          obtain ⟨x₀, hx₀⟩ := hCne
          exact ⟨x₀, hx₀, map_zero _⟩
        smul_mem' := by
          rintro c u ⟨x, hx, hu⟩
          exact ⟨x, hx, by rw [map_smul, hu]⟩ }
    have hagree : ∀ (x₁ : PI) (_ : x₁ ∈ C) (x₂ : PI) (_ : x₂ ∈ C) (u : H),
        (star x₁.1 * x₁.1) u = u → (star x₂.1 * x₂.1) u = u → x₁.1 u = x₂.1 u := by
      intro x₁ hx₁ x₂ hx₂ u hu₁ hu₂
      obtain ⟨x₃, _, h13, h23⟩ := hdom x₁ hx₁ x₂ hx₂
      have h1 : x₃.1 u = x₁.1 u := by
        calc x₃.1 u = x₃.1 ((star x₁.1 * x₁.1) u) := congrArg _ hu₁.symm
          _ = (x₃.1 * (star x₁.1 * x₁.1)) u := (mul_apply_eq_comp _ _ u).symm
          _ = x₁.1 u := by rw [h13]
      have h2 : x₃.1 u = x₂.1 u := by
        calc x₃.1 u = x₃.1 ((star x₂.1 * x₂.1) u) := congrArg _ hu₂.symm
          _ = (x₃.1 * (star x₂.1 * x₂.1)) u := (mul_apply_eq_comp _ _ u).symm
          _ = x₂.1 u := by rw [h23]
      exact h1.symm.trans h2
    let y₀Fun : K₀ → H := fun u ↦ (Classical.choose u.2).1 u.1
    have hy₀_apply : ∀ (x : PI) (_ : x ∈ C) (u : K₀),
        (star x.1 * x.1) u.1 = u.1 → y₀Fun u = x.1 u.1 := by
      intro x hx u hux
      have hspec := Classical.choose_spec u.2
      exact hagree _ hspec.1 x hx u.1 hspec.2 hux
    let y₀ : K₀ →ₗ[ℂ] H :=
      { toFun := y₀Fun
        map_add' := fun u v ↦ by
          obtain ⟨x₁, hx₁, hu₁⟩ := u.2
          obtain ⟨x₂, hx₂, hv₂⟩ := v.2
          obtain ⟨x₃, hx₃, h13, h23⟩ := hdom x₁ hx₁ x₂ hx₂
          have hp1 := (partialIsometry_star_mul_self_of_le x₁.2.2.1 x₃.2.2.1 h13).1
          have hp2 := (partialIsometry_star_mul_self_of_le x₂.2.2.1 x₃.2.2.1 h23).1
          have hu3 : (star x₃.1 * x₃.1) u.1 = u.1 := by
            calc (star x₃.1 * x₃.1) u.1
                = (star x₃.1 * x₃.1) ((star x₁.1 * x₁.1) u.1) := congrArg _ hu₁.symm
              _ = ((star x₃.1 * x₃.1) * (star x₁.1 * x₁.1)) u.1 :=
                  (mul_apply_eq_comp _ _ u.1).symm
              _ = (star x₁.1 * x₁.1) u.1 := by rw [hp1]
              _ = u.1 := hu₁
          have hv3 : (star x₃.1 * x₃.1) v.1 = v.1 := by
            calc (star x₃.1 * x₃.1) v.1
                = (star x₃.1 * x₃.1) ((star x₂.1 * x₂.1) v.1) := congrArg _ hv₂.symm
              _ = ((star x₃.1 * x₃.1) * (star x₂.1 * x₂.1)) v.1 :=
                  (mul_apply_eq_comp _ _ v.1).symm
              _ = (star x₂.1 * x₂.1) v.1 := by rw [hp2]
              _ = v.1 := hv₂
          have huv₃ : (star x₃.1 * x₃.1) (u + v).1 = (u + v).1 := by
            change (star x₃.1 * x₃.1) (u.1 + v.1) = u.1 + v.1
            rw [map_add, hu3, hv3]
          rw [hy₀_apply x₃ hx₃ (u + v) huv₃, hy₀_apply x₃ hx₃ u hu3, hy₀_apply x₃ hx₃ v hv3,
            Submodule.coe_add, map_add]
        map_smul' := fun c u ↦ by
          obtain ⟨x, hx, hu⟩ := u.2
          have hcu : (star x.1 * x.1) (c • u).1 = (c • u).1 := by
            change (star x.1 * x.1) (c • u.1) = c • u.1
            rw [map_smul, hu]
          rw [RingHom.id_apply, hy₀_apply x hx (c • u) hcu, hy₀_apply x hx u hu,
            Submodule.coe_smul, map_smul] }
    let K : Submodule ℂ H := K₀.topologicalClosure
    have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure K₀
    have : CompleteSpace K := hK_closed.completeSpace_coe
    let inc : K₀ →ₗ[ℂ] K := K₀.inclusion (Submodule.le_topologicalClosure K₀)
    have hinc_dense : DenseRange inc := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      rintro ⟨v, hv⟩
      change v ∈ (K₀.topologicalClosure : Set H) at hv
      rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hv
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨w, hw_mem, hw_dist⟩ := hv ε hε
      exact ⟨inc ⟨w, hw_mem⟩, ⟨⟨w, hw_mem⟩, rfl⟩, hw_dist⟩
    have hy₀_iso : ∀ u : K₀, ‖y₀ u‖ = ‖inc u‖ := by
      intro u
      obtain ⟨x, hx, hu⟩ := u.2
      change ‖y₀Fun u‖ = ‖u.1‖
      rw [hy₀_apply x hx u hu, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp, hu]
    let yIso : K →ₗᵢ[ℂ] H := y₀.extendOfIsometry hinc_dense hy₀_iso
    have hyIso_inc : ∀ u : K₀, yIso (inc u) = y₀ u := fun u ↦
      y₀.extendOfIsometry_eq hinc_dense hy₀_iso u
    let projK : H →L[ℂ] K :=
      ContinuousLinearMap.codRestrict K.starProjection K (Submodule.starProjection_apply_mem K)
    let y : H →L[ℂ] H := yIso.toContinuousLinearMap.comp projK
    have hK_proj_sa : star K.starProjection = K.starProjection := by
      ext x
      refine ext_inner_left ℂ fun w ↦ ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        Submodule.inner_starProjection_left_eq_right]
    have hy_star_y : star y * y = K.starProjection := by
      ext v
      refine ext_inner_right ℂ fun w ↦ ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      dsimp [y]
      rw [LinearIsometry.inner_map_map]
      change inner ℂ (K.starProjection v) (K.starProjection w) = inner ℂ (K.starProjection v) w
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hK_proj_sa,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K w),
        Submodule.inner_starProjection_left_eq_right]
    have hy_pi : y * star y * y = y := by
      ext v
      rw [mul_assoc, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hy_star_y]
      dsimp [y]
      congr 1
      exact Subtype.ext
        (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v))
    have hy_ext : ∀ x ∈ C, y * (star x.1 * x.1) = x.1 := by
      intro x hx
      ext v
      rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
      dsimp [y]
      have hx_fix : (star x.1 * x.1) ((star x.1 * x.1) v) = (star x.1 * x.1) v := by
        rw [← mul_apply_eq_comp]
        refine congrArg (fun L : H →L[ℂ] H ↦ L v) ?_
        calc star x.1 * x.1 * (star x.1 * x.1)
            = star x.1 * (x.1 * star x.1 * x.1) := by simp only [mul_assoc]
          _ = star x.1 * x.1 := by rw [x.2.2.1]
      have hmem : (star x.1 * x.1) v ∈ K₀ := ⟨x, hx, hx_fix⟩
      have hpK : projK ((star x.1 * x.1) v) = inc ⟨(star x.1 * x.1) v, hmem⟩ :=
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr
          (Submodule.le_topologicalClosure K₀ hmem))
      rw [hpK, hyIso_inc]
      change y₀Fun ⟨(star x.1 * x.1) v, hmem⟩ = x.1 v
      rw [hy₀_apply x hx _ hx_fix]
      calc x.1 ((star x.1 * x.1) v)
          = (x.1 * star x.1 * x.1) v := by simp only [mul_apply_eq_comp, mul_assoc]
        _ = x.1 v := by rw [x.2.2.1]
    have hyM : y ∈ M := by
      rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro z hz
      have hz_comm : ∀ x ∈ C, Commute z x.1 := fun x hx ↦
        (VonNeumannAlgebra.mem_commutant_iff.mp hz x.1 x.2.1).symm
      have hK_red : K.IsReducing z := by
        have hinv : K ∈ Module.End.invtSubmodule (z : Module.End ℂ H) := by
          rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
          refine Submodule.topologicalClosure_minimal K₀ ?_ (hK_closed.preimage z.continuous)
          rintro u ⟨x, hx, hu⟩
          refine Submodule.le_topologicalClosure K₀ ⟨x, hx, ?_⟩
          have hc : Commute z (star x.1 * x.1) :=
            (VonNeumannAlgebra.mem_commutant_iff.mp hz _ (mul_mem (star_mem x.2.1) x.2.1)).symm
          change (star x.1 * x.1) (z u) = z u
          rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hu]
        have hinv_adj : K ∈ Module.End.invtSubmodule (z† : Module.End ℂ H) := by
          rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
          refine Submodule.topologicalClosure_minimal K₀ ?_ (hK_closed.preimage (z†).continuous)
          rintro u ⟨x, hx, hu⟩
          refine Submodule.le_topologicalClosure K₀ ⟨x, hx, ?_⟩
          have hz_star : star z ∈ M.commutant := star_mem hz
          have hc : Commute (z†) (star x.1 * x.1) := by
            rw [← ContinuousLinearMap.star_eq_adjoint]
            exact (VonNeumannAlgebra.mem_commutant_iff.mp hz_star _
              (mul_mem (star_mem x.2.1) x.2.1)).symm
          change (star x.1 * x.1) ((z†) u) = (z†) u
          rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hu]
        exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hinv_adj⟩
      have hproj_comm : ∀ v : H, K.starProjection (z v) = z (K.starProjection v) := fun v ↦ by
        have hc := congrArg (fun L : H →L[ℂ] H ↦ L v)
          (Submodule.isReducing_coe_iff_commute_starProjection.mp hK_red).eq
        simpa only [mul_apply_eq_comp] using hc
      have hp_comm : ∀ v : H, projK (z v) =
          ⟨z (K.starProjection v), Submodule.starProjection_eq_self_iff.mp (by
            rw [← hproj_comm v]
            exact Submodule.starProjection_eq_self_iff.mpr
              (Submodule.starProjection_apply_mem K (z v)))⟩ := fun v ↦
        Subtype.ext (hproj_comm v)
      have hz_mem_K : ∀ w : K, z (w : H) ∈ K := fun w ↦ by
        apply Submodule.starProjection_eq_self_iff.mp
        rw [hproj_comm (w : H), Submodule.starProjection_eq_self_iff.mpr w.2]
      have hcomm_K : ∀ w : K, yIso ⟨z (w : H), hz_mem_K w⟩ = z (yIso w) := by
        let lhs : K → H := fun w ↦ yIso ⟨z (w : H), hz_mem_K w⟩
        let rhs : K → H := fun w ↦ z (yIso w)
        have hlhs_cont : Continuous lhs :=
          yIso.continuous.comp (Continuous.subtype_mk (z.continuous.comp continuous_subtype_val) _)
        have hrhs_cont : Continuous rhs := z.continuous.comp yIso.continuous
        refine congrFun (hinc_dense.equalizer hlhs_cont hrhs_cont (funext fun u ↦ ?_))
        obtain ⟨x, hx, hu⟩ := u.2
        have hzu_mem : (star x.1 * x.1) (z u.1) = z u.1 := by
          have hc : Commute z (star x.1 * x.1) :=
            (VonNeumannAlgebra.mem_commutant_iff.mp hz _ (mul_mem (star_mem x.2.1) x.2.1)).symm
          change (star x.1 * x.1) (z u.1) = z u.1
          rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hu]
        change yIso (inc ⟨z u.1, ⟨x, hx, hzu_mem⟩⟩) = z (yIso (inc u))
        rw [hyIso_inc, hyIso_inc]
        change y₀Fun ⟨z u.1, ⟨x, hx, hzu_mem⟩⟩ = z (y₀Fun u)
        rw [hy₀_apply x hx _ hzu_mem, hy₀_apply x hx u hu]
        simpa only [mul_apply_eq_comp] using
          congrArg (fun L : H →L[ℂ] H ↦ L u.1) (hz_comm x hx).eq.symm
      ext v
      simp only [mul_apply_eq_comp]
      dsimp [y]
      rw [hp_comm v]
      exact (hcomm_K (projK v)).symm
    have he_y : e * (star y * y) = star y * y := by
      ext v
      have hmem : (star y * y) v ∈ K := by
        rw [hy_star_y]; exact Submodule.starProjection_apply_mem K v
      have hle : K ≤ LinearMap.ker (1 - e : H →ₗ[ℂ] H) := by
        refine Submodule.topologicalClosure_minimal K₀ ?_ (1 - e).isClosed_ker
        rintro u ⟨x, hx, hu⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply]
        change (1 : H →L[ℂ] H) u - e u = 0
        rw [one_apply_eq_self, sub_eq_zero]
        calc u = (star x.1 * x.1) u := hu.symm
          _ = (e * (star x.1 * x.1)) u := by rw [x.2.2.2.1]
          _ = e ((star x.1 * x.1) u) := mul_apply_eq_comp e (star x.1 * x.1) u
          _ = e u := by rw [hu]
      have hker := hle hmem
      rw [LinearMap.mem_ker, LinearMap.sub_apply] at hker
      change (1 : H →L[ℂ] H) ((star y * y) v) - e ((star y * y) v) = 0 at hker
      rw [one_apply_eq_self, sub_eq_zero] at hker
      exact hker.symm
    have hf_y : f * (y * star y) = y * star y := by
      have hfy : f * y = y := by
        ext v
        have hmem : K.starProjection v ∈ K := Submodule.starProjection_apply_mem K v
        have hle : K ≤ Submodule.comap y.toLinearMap (LinearMap.ker (1 - f : H →ₗ[ℂ] H)) := by
          refine Submodule.topologicalClosure_minimal K₀ ?_
            ((1 - f).isClosed_ker.preimage y.continuous :
              IsClosed ((Submodule.comap y.toLinearMap
                (LinearMap.ker (1 - f : H →ₗ[ℂ] H)) : Submodule ℂ H) : Set H))
          rintro u ⟨x, hx, hu⟩
          rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply]
          change (1 : H →L[ℂ] H) (y u) - f (y u) = 0
          rw [one_apply_eq_self, sub_eq_zero]
          have hy_u : y u = x.1 u := by
            calc y u = y ((star x.1 * x.1) u) := congrArg y hu.symm
              _ = (y * (star x.1 * x.1)) u := (mul_apply_eq_comp y (star x.1 * x.1) u).symm
              _ = x.1 u := by rw [hy_ext x hx]
          rw [hy_u]
          have hfx : f * x.1 = x.1 := by
            calc f * x.1 = f * (x.1 * star x.1 * x.1) := by rw [x.2.2.1]
              _ = (f * (x.1 * star x.1)) * x.1 := by simp only [mul_assoc]
              _ = x.1 := by rw [x.2.2.2.2, x.2.2.1]
          rw [← mul_apply_eq_comp]
          exact congrArg (fun L : H →L[ℂ] H ↦ L u) hfx.symm
        have hker := hle hmem
        rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.sub_apply] at hker
        have hy_proj : y (K.starProjection v) = y v := by
          dsimp [y]
          congr 1
          exact Subtype.ext
            (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v))
        change (1 : H →L[ℂ] H) (y (K.starProjection v)) - f (y (K.starProjection v)) = 0 at hker
        rw [hy_proj, one_apply_eq_self, sub_eq_zero] at hker
        exact hker.symm
      rw [← mul_assoc, hfy]
    exact ⟨⟨y, hyM, hy_pi, he_y, hf_y⟩, hy_ext⟩
  obtain ⟨M_chain, _, hM_max⟩ := zorn_subset_nonempty {S : Set PI | IsChain rel S}
    (fun 𝒞 h𝒞 hchain_𝒞 _ ↦ ⟨⋃₀ 𝒞, by
      intro x hx y hy hne
      obtain ⟨S₁, hS₁, hx₁⟩ := Set.mem_sUnion.mp hx
      obtain ⟨S₂, hS₂, hy₂⟩ := Set.mem_sUnion.mp hy
      rcases hchain_𝒞.total hS₁ hS₂ with h12 | h21
      · exact h𝒞 hS₂ (h12 hx₁) hy₂ hne
      · exact h𝒞 hS₁ hx₁ (h21 hy₂) hne,
      fun S hS ↦ Set.subset_sUnion_of_mem hS⟩)
    ∅ IsChain.empty
  have hM_chain : IsChain rel M_chain := hM_max.prop
  obtain ⟨w₀, hw₀_ub⟩ := hchain M_chain hM_chain
  have hw₀_max : ∀ w₁ : PI, rel w₀ w₁ → w₁ = w₀ := by
    intro w₁ hw₀₁
    have hchain1 : IsChain rel (insert w₁ M_chain) := by
      intro a ha b hb hne
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inr (hrel_trans b w₀ a (hw₀_ub b hb') hw₀₁)
      · exact Or.inl (hrel_trans a w₀ b (hw₀_ub a ha') hw₀₁)
      · exact hM_chain ha' hb' hne
    have hsub1 : insert w₁ M_chain = M_chain :=
      hM_max.eq_of_ge hchain1 (Set.subset_insert w₁ M_chain)
    have hw₁_mem : w₁ ∈ M_chain := hsub1 ▸ Set.mem_insert w₁ M_chain
    have hw₁₀ : rel w₁ w₀ := hw₀_ub w₁ hw₁_mem
    apply Subtype.ext
    have hp := (partialIsometry_star_mul_self_of_le w₀.2.2.1 w₁.2.2.1 hw₀₁).1
    calc w₁.1 = w₀.1 * (star w₁.1 * w₁.1) := hw₁₀.symm
      _ = (w₁.1 * (star w₀.1 * w₀.1)) * (star w₁.1 * w₁.1) := by rw [hw₀₁]
      _ = w₁.1 * ((star w₁.1 * w₁.1) * (star w₀.1 * w₀.1)) := by
          rw [mul_assoc, (partialIsometry_star_mul_self_of_le w₀.2.2.1 w₁.2.2.1 hw₀₁).2, hp]
      _ = w₁.1 * (star w₀.1 * w₀.1) := by rw [hp]
      _ = w₀.1 := hw₀₁
  refine ⟨w₀.1, w₀.2.1, w₀.2.2.1, w₀.2.2.2.1, w₀.2.2.2.2, ?_⟩
  intro y hyM hy_pi he1_y hf1_y
  have h_orth_p : (star w₀.1 * w₀.1) * (star y * y) = 0 := by
    have he_p0 : (star w₀.1 * w₀.1) * e = star w₀.1 * w₀.1 := by
      have := congrArg star w₀.2.2.2.1
      simpa [star_mul, he_sa] using this
    calc (star w₀.1 * w₀.1) * (star y * y)
        = (star w₀.1 * w₀.1) * ((e - star w₀.1 * w₀.1) * (star y * y)) := by rw [he1_y]
      _ = ((star w₀.1 * w₀.1) * e - (star w₀.1 * w₀.1) * (star w₀.1 * w₀.1)) * (star y * y) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 := by
          have hp0_idem : (star w₀.1 * w₀.1) * (star w₀.1 * w₀.1) = star w₀.1 * w₀.1 := by
            calc star w₀.1 * w₀.1 * (star w₀.1 * w₀.1)
                = star w₀.1 * (w₀.1 * star w₀.1 * w₀.1) := by simp only [mul_assoc]
              _ = star w₀.1 * w₀.1 := by rw [w₀.2.2.1]
          rw [he_p0, hp0_idem, sub_self, zero_mul]
  have h_orth_p' : (star y * y) * (star w₀.1 * w₀.1) = 0 := by
    have := congrArg star h_orth_p; simpa [star_mul] using this
  have h_orth_q : (w₀.1 * star w₀.1) * (y * star y) = 0 := by
    have hf_q0 : (w₀.1 * star w₀.1) * f = w₀.1 * star w₀.1 := by
      have := congrArg star w₀.2.2.2.2
      simpa [star_mul, hf_sa] using this
    calc (w₀.1 * star w₀.1) * (y * star y)
        = (w₀.1 * star w₀.1) * ((f - w₀.1 * star w₀.1) * (y * star y)) := by rw [hf1_y]
      _ = ((w₀.1 * star w₀.1) * f - (w₀.1 * star w₀.1) * (w₀.1 * star w₀.1)) * (y * star y) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 := by
          have hq0_idem : (w₀.1 * star w₀.1) * (w₀.1 * star w₀.1) = w₀.1 * star w₀.1 := by
            calc w₀.1 * star w₀.1 * (w₀.1 * star w₀.1)
                = (w₀.1 * star w₀.1 * w₀.1) * star w₀.1 := by simp only [mul_assoc]
              _ = w₀.1 * star w₀.1 := by rw [w₀.2.2.1]
          rw [hf_q0, hq0_idem, sub_self, zero_mul]
  have hw0_star_y : star w₀.1 * y = 0 := by
    calc star w₀.1 * y = star w₀.1 * (y * star y * y) := by rw [hy_pi]
      _ = (star w₀.1 * (w₀.1 * star w₀.1) * (y * star y)) * y := by
          have h1 : star w₀.1 * (w₀.1 * star w₀.1) = star w₀.1 := by
            have := congrArg star w₀.2.2.1; simpa [star_mul, mul_assoc] using this
          rw [h1]; simp only [mul_assoc]
      _ = (star w₀.1 * ((w₀.1 * star w₀.1) * (y * star y))) * y := by simp only [mul_assoc]
      _ = 0 := by rw [h_orth_q, mul_zero, zero_mul]
  have hy_star_w0 : star y * w₀.1 = 0 := by
    have := congrArg star hw0_star_y; simpa [star_mul] using this
  have hw0_y_star : w₀.1 * star y = 0 := by
    calc w₀.1 * star y = (w₀.1 * star w₀.1 * w₀.1) * star y := by rw [w₀.2.2.1]
      _ = w₀.1 * ((star w₀.1 * w₀.1) * (star y * y)) * star y := by
          have h1 : (star y * y) * star y = star y := by
            have := congrArg star hy_pi; simpa [star_mul, mul_assoc] using this
          conv_lhs => rw [← h1]
          simp only [mul_assoc]
      _ = 0 := by rw [h_orth_p, mul_zero, zero_mul]
  have hy_w0_star : y * star w₀.1 = 0 := by
    have := congrArg star hw0_y_star; simpa [star_mul] using this
  have hp_sum : star (w₀.1 + y) * (w₀.1 + y) = star w₀.1 * w₀.1 + star y * y := by
    calc star (w₀.1 + y) * (w₀.1 + y)
        = (star w₀.1 + star y) * (w₀.1 + y) := by rw [star_add]
      _ = star w₀.1 * w₀.1 + star w₀.1 * y + star y * w₀.1 + star y * y := by
          simp only [add_mul, mul_add]; abel
      _ = star w₀.1 * w₀.1 + star y * y := by rw [hw0_star_y, hy_star_w0]; abel
  have hq_sum : (w₀.1 + y) * star (w₀.1 + y) = w₀.1 * star w₀.1 + y * star y := by
    calc (w₀.1 + y) * star (w₀.1 + y)
        = (w₀.1 + y) * (star w₀.1 + star y) := by rw [star_add]
      _ = w₀.1 * star w₀.1 + w₀.1 * star y + y * star w₀.1 + y * star y := by
          simp only [add_mul, mul_add]; abel
      _ = w₀.1 * star w₀.1 + y * star y := by rw [hw0_y_star, hy_w0_star]; abel
  have hw1_pi : (w₀.1 + y) * star (w₀.1 + y) * (w₀.1 + y) = w₀.1 + y := by
    rw [mul_assoc, hp_sum]
    calc (w₀.1 + y) * (star w₀.1 * w₀.1 + star y * y)
        = (w₀.1 * star w₀.1 * w₀.1) + w₀.1 * (star y * y) +
          y * (star w₀.1 * w₀.1) + (y * star y * y) := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = w₀.1 + y := by
          have h1 : w₀.1 * (star y * y) = 0 := by
            rw [← w₀.2.2.1]; simp only [mul_assoc, h_orth_p, mul_zero]
          have h2 : y * (star w₀.1 * w₀.1) = 0 := by
            rw [← hy_pi]; simp only [mul_assoc, h_orth_p', mul_zero]
          rw [w₀.2.2.1, hy_pi, h1, h2]; abel
  have he_w1 : e * (star (w₀.1 + y) * (w₀.1 + y)) = star (w₀.1 + y) * (w₀.1 + y) := by
    have he_y0 : e * (star y * y) = star y * y := by
      calc e * (star y * y) = e * ((e - star w₀.1 * w₀.1) * (star y * y)) := by rw [he1_y]
        _ = (e * e - e * (star w₀.1 * w₀.1)) * (star y * y) := by
            simp only [sub_mul, mul_sub]; abel
        _ = (e - star w₀.1 * w₀.1) * (star y * y) := by rw [he_idem, w₀.2.2.2.1]
        _ = star y * y := he1_y
    rw [hp_sum, mul_add, w₀.2.2.2.1, he_y0]
  have hf_w1 : f * ((w₀.1 + y) * star (w₀.1 + y)) = (w₀.1 + y) * star (w₀.1 + y) := by
    have hf_y0 : f * (y * star y) = y * star y := by
      calc f * (y * star y) = f * ((f - w₀.1 * star w₀.1) * (y * star y)) := by rw [hf1_y]
        _ = (f * f - f * (w₀.1 * star w₀.1)) * (y * star y) := by
            simp only [sub_mul, mul_sub]; abel
        _ = (f - w₀.1 * star w₀.1) * (y * star y) := by rw [hf_idem, w₀.2.2.2.2]
        _ = y * star y := hf1_y
    rw [hq_sum, mul_add, w₀.2.2.2.2, hf_y0]
  have hw1_rel : (w₀.1 + y) * (star w₀.1 * w₀.1) = w₀.1 := by
    have h2 : y * (star w₀.1 * w₀.1) = 0 := by
      rw [← hy_pi]; simp only [mul_assoc, h_orth_p', mul_zero]
    rw [add_mul, ← mul_assoc, w₀.2.2.1, h2, add_zero]
  have heq : w₀.1 + y = w₀.1 :=
    congrArg Subtype.val (hw₀_max ⟨w₀.1 + y, add_mem w₀.2.1 hyM, hw1_pi, he_w1, hf_w1⟩ hw1_rel)
  exact sub_eq_zero.mp (by rw [← add_sub_cancel_left w₀.1 y, heq, sub_self, sub_self])

end PartialIsometryOrder

end Papers.arxiv_2509_12911
