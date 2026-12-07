module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15686.Defs
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Core Norm Equivalence and Induced-Norm Results for `arXiv:2508.15686`

This module formalizes the core Section 1 and Section 2 results of Isneri, Baca, and Fernandes
(*Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces*, `arXiv:2508.15686`):
- Continuity of a linear operator between normed spaces via boundedness
  (`linearMap_continuous_iff_bound`).
- Topological characterization of equivalent norms (`normsEquivalent_iff_continuous_id`) and the
  Open Mapping Theorem criterion when both norms are complete (`normsEquivalent_of_le`).
- The linear isometric equivalence `inducedLinearIsometryEquiv` induced by a linear bijection
  `T : E ≃ₗ[𝕜] F` into a normed space `F`, together with all items of Lemma 2.1
  (`lemma3_1_a`, `inducedInnerProductSpace`, `lemma3_1_c`–`lemma3_1_g`) and Theorem 1.2
  (`theorem1_2`).
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology

section LinearMapBound

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A linear map `T : E →ₗ[𝕜] F` between normed spaces is continuous if and only if there exists
a constant `C > 0` such that `‖T u‖ ≤ C * ‖u‖` for all `u ∈ E`. -/
theorem linearMap_continuous_iff_bound (T : E →ₗ[𝕜] F) :
    Continuous T ↔ ∃ C : ℝ, 0 < C ∧ ∀ u : E, ‖T u‖ ≤ C * ‖u‖ := by
  constructor
  · intro hcont
    have h0 : ContinuousAt T 0 := hcont.continuousAt
    rw [Metric.continuousAt_iff] at h0
    obtain ⟨δ, hδ_pos, hδ⟩ := h0 1 zero_lt_one
    refine ⟨2 / δ, div_pos zero_lt_two hδ_pos, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · rw [hu, map_zero, norm_zero, norm_zero, mul_zero]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let r : ℝ := 2 * ‖u‖ / δ
      have hr_pos : 0 < r := div_pos (mul_pos zero_lt_two hunorm) hδ_pos
      let c : 𝕜 := (r : 𝕜)⁻¹
      have hc_norm : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr_pos]
      have hcu_dist : dist (c • u) 0 < δ := by
        rw [dist_eq_norm, sub_zero, norm_smul, hc_norm]
        have hcalc : r⁻¹ * ‖u‖ = δ / 2 := by
          simp only [r]
          field_simp [hunorm.ne', hδ_pos.ne']
        rw [hcalc]
        exact half_lt_self hδ_pos
      have hTcu : ‖T (c • u)‖ < 1 := by
        simpa [dist_eq_norm, sub_zero, map_zero] using hδ hcu_dist
      rw [map_smul, norm_smul, hc_norm] at hTcu
      have hle : ‖T u‖ ≤ r := by
        have hmul := mul_le_mul_of_nonneg_left hTcu.le hr_pos.le
        rwa [mul_inv_cancel_left₀ hr_pos.ne', mul_one] at hmul
      calc ‖T u‖ ≤ 2 * ‖u‖ / δ := hle
        _ = 2 / δ * ‖u‖ := by ring
  · rintro ⟨C, _, hC⟩
    exact AddMonoidHomClass.continuous_of_bound T.toAddMonoidHom C hC

end LinearMapBound

section NormEquivalenceTopology

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Equivalence of two norms on a `𝕜`-vector space is equivalent to bicontinuity of the identity
operator. -/
theorem normsEquivalent_iff_continuous_id (ν₁ ν₂ : VectorNorm 𝕜 E) :
    NormsEquivalent ν₁ ν₂ ↔
      @Continuous E E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id ∧
      @Continuous E E ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id := by
  have h1 := @linearMap_continuous_iff_bound 𝕜 _ E E
    ν₁.toNormedAddCommGroup ν₁.toNormedSpace ν₂.toNormedAddCommGroup ν₂.toNormedSpace LinearMap.id
  have h2 := @linearMap_continuous_iff_bound 𝕜 _ E E
    ν₂.toNormedAddCommGroup ν₂.toNormedSpace ν₁.toNormedAddCommGroup ν₁.toNormedSpace LinearMap.id
  simp only [LinearMap.id_coe] at h1 h2
  rw [normsEquivalent_iff, h1, h2]
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hb⟩
    refine ⟨⟨c₂, hc₂, fun u ↦ (hb u).2⟩, ⟨c₁⁻¹, inv_pos.mpr hc₁, fun u ↦ ?_⟩⟩
    rw [le_inv_mul_iff₀ hc₁]
    exact (hb u).1
  · rintro ⟨⟨c₂, hc₂, hb2⟩, ⟨d, hd, hb1⟩⟩
    refine ⟨d⁻¹, c₂, inv_pos.mpr hd, hc₂, fun u ↦ ⟨?_, hb2 u⟩⟩
    rw [inv_mul_le_iff₀ hd]
    exact hb1 u

private theorem continuous_symm_of_linearEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗ[𝕜] E₂) (hcont : Continuous e) : Continuous e.symm := by
  let clm : E₁ →L[𝕜] E₂ := ⟨e.toLinearMap, hcont⟩
  let cle : E₁ ≃L[𝕜] E₂ := ContinuousLinearEquiv.ofBijective clm
    (LinearMap.ker_eq_bot.mpr e.injective) (LinearMap.range_eq_top.mpr e.surjective)
  have heq : (e.symm : E₂ → E₁) = cle.symm := by
    ext y
    apply e.injective
    change e (e.symm y) = clm (cle.symm y)
    rw [e.apply_symm_apply, ContinuousLinearEquiv.ofBijective_apply_symm_apply]
  rw [heq]
  exact cle.symm.continuous

/-- Open Mapping Theorem criterion: if `(E, ν₁)` and `(E, ν₂)` are both Banach spaces and there
exists `c > 0` such that `ν₁ u ≤ c * ν₂ u` for all `u ∈ E`, then `ν₁` and `ν₂` are equivalent. -/
theorem normsEquivalent_of_le (ν₁ ν₂ : VectorNorm 𝕜 E)
    (hc₁ : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hc₂ : @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace)
    {c : ℝ} (hc_pos : 0 < c)
    (hle : ∀ u : E, ν₁ u ≤ c * ν₂ u) :
    NormsEquivalent ν₁ ν₂ := by
  have hcont21 : @Continuous E E ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace (LinearMap.id : E →ₗ[𝕜] E) :=
    (@linearMap_continuous_iff_bound 𝕜 _ E E
      ν₂.toNormedAddCommGroup ν₂.toNormedSpace ν₁.toNormedAddCommGroup ν₁.toNormedSpace
      LinearMap.id).mpr ⟨c, hc_pos, hle⟩
  have hcont12 : @Continuous E E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace id :=
    @continuous_symm_of_linearEquiv 𝕜 _ E E
      ν₂.toNormedAddCommGroup ν₂.toNormedSpace hc₂
      ν₁.toNormedAddCommGroup ν₁.toNormedSpace hc₁
      (LinearEquiv.refl 𝕜 E) hcont21
  exact (normsEquivalent_iff_continuous_id ν₁ ν₂).mpr ⟨hcont12, hcont21⟩

end NormEquivalenceTopology

section InducedNorm

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F]

/-- The linear bijection `T : E ≃ₗ[𝕜] F` viewed as a surjective linear isometry from
`(E, ‖T ·‖_F)` onto `F`. -/
def inducedLinearIsometryEquiv [NormedSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) :
    @LinearIsometryEquiv 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) _ _ E F
      (inducedNormedAddCommGroup T).toSeminormedAddCommGroup _
      (inducedNormedSpace T).toModule _ :=
  let _ := inducedNormedAddCommGroup T
  { toLinearEquiv := T
    norm_map' := fun _ ↦ rfl }

@[simp]
theorem inducedLinearIsometryEquiv_apply [NormedSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) (u : E) :
    let _ := inducedNormedAddCommGroup T
    inducedLinearIsometryEquiv T u = T u := by
  rfl

@[simp]
theorem inducedLinearIsometryEquiv_symm_apply [NormedSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) (v : F) :
    let _ := inducedNormedAddCommGroup T
    (inducedLinearIsometryEquiv T).symm v = T.symm v := by
  rfl

@[simp]
theorem inducedLinearIsometryEquiv_toLinearEquiv [NormedSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) :
    let _ := inducedNormedAddCommGroup T
    (inducedLinearIsometryEquiv T).toLinearEquiv = T := by
  rfl

/-- The pullback function `u ↦ ‖T u‖_F` satisfies definiteness, homogeneity, and the triangle
inequality. -/
theorem lemma3_1_a [NormedSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) :
    (∀ u : E, VectorNorm.induced T u = 0 ↔ u = 0) ∧
    (∀ (c : 𝕜) (u : E), VectorNorm.induced T (c • u) = ‖c‖ * VectorNorm.induced T u) ∧
    (∀ u v : E, VectorNorm.induced T (u + v) ≤
      VectorNorm.induced T u + VectorNorm.induced T v) :=
  ⟨fun u ↦ ⟨(VectorNorm.induced T).eq_zero_of_map_eq_zero' u,
      fun h ↦ h ▸ (VectorNorm.induced T).map_zero'⟩,
    (VectorNorm.induced T).map_smul',
    (VectorNorm.induced T).add_le'⟩

/-- **Lemma 2.1(b)**: If `F` is an inner product space, then `⟪u, v⟫ := ⟪T u, T v⟫_F` defines an
inner product on `E` inducing the norm `‖u‖ = ‖T u‖_F`. -/
@[instance_reducible]
noncomputable def inducedInnerProductSpace [InnerProductSpace 𝕜 F] (T : E ≃ₗ[𝕜] F) :
    @InnerProductSpace 𝕜 E _ (inducedNormedAddCommGroup T).toSeminormedAddCommGroup :=
  let _ := inducedNormedAddCommGroup T
  { inducedNormedSpace T with
    inner := fun u v ↦ inner 𝕜 (T u) (T v)
    norm_sq_eq_re_inner := fun u ↦
      @InnerProductSpace.norm_sq_eq_re_inner 𝕜 F _ _ _ (T u)
    conj_inner_symm := fun u v ↦ InnerProductSpace.conj_inner_symm (T u) (T v)
    add_left := fun u v w ↦ by
      rw [map_add]
      exact InnerProductSpace.add_left (T u) (T v) (T w)
    smul_left := fun u v r ↦ by
      rw [map_smul]
      exact InnerProductSpace.smul_left (T u) (T v) r }

/-- If `F` is a Banach space and `T : E ≃ₗ[𝕜] F` is a linear bijection, then `(E, ‖T ·‖_F)` is a
Banach space. -/
theorem lemma3_1_c [NormedSpace 𝕜 F] [CompleteSpace F] (T : E ≃ₗ[𝕜] F) :
    @CompleteSpace E (inducedNormedAddCommGroup T).toUniformSpace := by
  let _ := inducedNormedAddCommGroup T
  exact (inducedLinearIsometryEquiv T).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Given a vector space `E`, a Banach space `F`, and a bijective linear operator `T : E ≃ₗ[𝕜] F`,
the norm `‖u‖ = ‖T u‖_F` makes `E` a Banach space. -/
theorem theorem1_2 [NormedSpace 𝕜 F] [CompleteSpace F] (T : E ≃ₗ[𝕜] F) :
    @CompleteSpace E (inducedNormedAddCommGroup T).toUniformSpace :=
  lemma3_1_c T

/-- If `F` is separable, then `(E, ‖T ·‖_F)` is separable. -/
theorem lemma3_1_e [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace F] (T : E ≃ₗ[𝕜] F) :
    @TopologicalSpace.SeparableSpace E
      (inducedNormedAddCommGroup T).toUniformSpace.toTopologicalSpace := by
  let _ := inducedNormedAddCommGroup T
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense F
  refine ⟨⟨T.symm '' s, hs_count.image T.symm, ?_⟩⟩
  rw [Metric.dense_iff] at hs_dense ⊢
  intro u ε hε
  obtain ⟨w, hw_mem, hw_dist⟩ := hs_dense (T u) ε hε
  refine ⟨T.symm w, ⟨?_, w, hw_dist, rfl⟩⟩
  rw [Metric.mem_ball] at hw_mem ⊢
  have hdist : dist (T.symm w) u = dist w (T u) := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T (T.symm w - u)‖ = ‖w - T u‖
    rw [map_sub, T.apply_symm_apply]
  rwa [hdist]

/-- If `F` is not separable, then `(E, ‖T ·‖_F)` is not separable. -/
theorem lemma3_1_d [NormedSpace 𝕜 F] (hF : ¬ TopologicalSpace.SeparableSpace F) (T : E ≃ₗ[𝕜] F) :
    ¬ @TopologicalSpace.SeparableSpace E
      (inducedNormedAddCommGroup T).toUniformSpace.toTopologicalSpace := by
  intro hE
  apply hF
  let _ := inducedNormedAddCommGroup T
  obtain ⟨A, hA_count, hA_dense⟩ := @TopologicalSpace.exists_countable_dense E
    (inducedNormedAddCommGroup T).toUniformSpace.toTopologicalSpace hE
  refine ⟨⟨T '' A, hA_count.image T, ?_⟩⟩
  rw [Metric.dense_iff] at hA_dense ⊢
  intro v ε hε
  obtain ⟨w, hw_mem, hw_dist⟩ := hA_dense (T.symm v) ε hε
  refine ⟨T w, ⟨?_, w, hw_dist, rfl⟩⟩
  rw [Metric.mem_ball] at hw_mem ⊢
  have hdist : dist (T w) v = dist w (T.symm v) := by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖T w - v‖ = ‖T (w - T.symm v)‖
    rw [map_sub, T.apply_symm_apply]
  rwa [hdist]

/-- Given another norm `ν₁` on `E`, `ν₁` is equivalent to the induced norm `‖T ·‖_F` if and only
if `T : (E, ν₁) → F` and `T⁻¹ : F → (E, ν₁)` are continuous. -/
theorem lemma3_1_f [NormedSpace 𝕜 F] (ν₁ : VectorNorm 𝕜 E) (T : E ≃ₗ[𝕜] F) :
    NormsEquivalent ν₁ (VectorNorm.induced T) ↔
      @Continuous E F ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ T ∧
      @Continuous F E _ ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T.symm := by
  have h1 := @linearMap_continuous_iff_bound 𝕜 _ E F
    ν₁.toNormedAddCommGroup ν₁.toNormedSpace inferInstance inferInstance T.toLinearMap
  have h2 := @linearMap_continuous_iff_bound 𝕜 _ F E
    inferInstance inferInstance ν₁.toNormedAddCommGroup ν₁.toNormedSpace T.symm.toLinearMap
  simp only [LinearEquiv.coe_coe] at h1 h2
  rw [normsEquivalent_iff, h1, h2]
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hb⟩
    refine ⟨⟨c₂, hc₂, fun u ↦ (hb u).2⟩, ⟨c₁⁻¹, inv_pos.mpr hc₁, fun v ↦ ?_⟩⟩
    have h1' := (hb (T.symm v)).1
    simp only [VectorNorm.induced_apply, T.apply_symm_apply] at h1'
    rw [le_inv_mul_iff₀ hc₁]
    exact h1'
  · rintro ⟨⟨c₂, hc₂, hbT⟩, ⟨d, hd, hbTinv⟩⟩
    refine ⟨d⁻¹, c₂, inv_pos.mpr hd, hc₂, fun u ↦ ⟨?_, hbT u⟩⟩
    have h1' := hbTinv (T u)
    simp only [T.symm_apply_apply] at h1'
    rw [inv_mul_le_iff₀ hd, VectorNorm.induced_apply]
    exact h1'

/-- Two norms `ν₁` and `‖T ·‖_F` are not equivalent if and only if `T` or `T⁻¹` fails to be
continuous. -/
theorem lemma3_1_g [NormedSpace 𝕜 F] (ν₁ : VectorNorm 𝕜 E) (T : E ≃ₗ[𝕜] F) :
    ¬ NormsEquivalent ν₁ (VectorNorm.induced T) ↔
      ¬ @Continuous E F ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ T ∨
      ¬ @Continuous F E _ ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T.symm := by
  rw [lemma3_1_f ν₁ T, not_and_or]

end InducedNorm

end Papers.arxiv_2508_15686
