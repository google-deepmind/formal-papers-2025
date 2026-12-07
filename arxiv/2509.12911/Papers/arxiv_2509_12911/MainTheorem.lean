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

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Papers.arxiv_2509_12911.Defs
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Operator.Extend
import Papers.arxiv_2509_12911.UnitaryApprox
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Equivalence of Uniqueness of Purifications (Uhlmann Property) and Haag Duality

Formalization of the main theorem (Theorem 2, Section 2 and Section 3) of van Luijk,
Stottmeister, and Wilming (`arXiv:2509.12911v1`):

> For a pair of commuting von Neumann algebras $M_A, M_B \subseteq \mathcal{B}(\mathcal{H})$ on a
> complex Hilbert space $\mathcal{H}$, $(M_A, M_B)$ has the **Uhlmann property** if and only if
> **Haag duality** $M_B = M_A'$ holds. Moreover, in this case, whenever two state vectors
> $\Psi, \Phi \in \mathcal{H}$ have the same $M_A$-marginal, there exists a partial isometry
> $v \in M_B$ with $v \Psi = \Phi$.

Both directions are proved in full generality on arbitrary (not necessarily separable) complex
Hilbert spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_12911.cyclicSubspaceIntertwiner`
* `Papers.arxiv_2509_12911.partialIsometry_of_hasSameMarginal_of_hasHaagDuality`
* `Papers.arxiv_2509_12911.hasUhlmannProperty_of_hasHaagDuality`
* `Papers.arxiv_2509_12911.hasHaagDuality_of_hasUhlmannProperty`
* `Papers.arxiv_2509_12911.uhlmannProperty_iff_hasHaagDuality`
* `Papers.arxiv_2509_12911.HasUhlmannProperty.symm`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder

namespace Papers.arxiv_2509_12911

section MainProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Part 1: Haag Duality Implies Partial Isometry Intertwiner and Uhlmann Property -/

/-- Orbit map `a ↦ a Ψ` from `M_A` into the cyclic subspace `M_A.cyclicSubspace Ψ`. -/
@[expose] noncomputable def cyclicOrbitMap (M_A : VonNeumannAlgebra H) (Ψ : H) :
    M_A.toStarSubalgebra →ₗ[ℂ] M_A.cyclicSubspace Ψ where
  toFun a := ⟨(a : H →L[ℂ] H) Ψ, M_A.apply_mem_cyclicSubspace a.2 Ψ⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)

/-- Evaluation formula for `cyclicOrbitMap`. -/
theorem cyclicOrbitMap_apply (M_A : VonNeumannAlgebra H) (Ψ : H) (a : M_A.toStarSubalgebra) :
    (cyclicOrbitMap M_A Ψ a : H) = (a : H →L[ℂ] H) Ψ := rfl

/-- The orbit map `a ↦ a Ψ` has dense range in `M_A.cyclicSubspace Ψ`. -/
lemma denseRange_cyclicOrbitMap (M_A : VonNeumannAlgebra H) (Ψ : H) :
    DenseRange (cyclicOrbitMap M_A Ψ) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  rintro ⟨v, hv⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff] at hv
  obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ := hv ε hε
  refine ⟨cyclicOrbitMap M_A Ψ ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
  simpa [Subtype.dist_eq, cyclicOrbitMap] using hdist

/-- Equal marginals on `M_A` imply equal norms along the cyclic orbit maps. -/
lemma norm_cyclicOrbitMap_eq {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (hmarg : HasSameMarginal M_A Ψ Φ) (a : M_A.toStarSubalgebra) :
    ‖cyclicOrbitMap M_A Φ a‖ = ‖cyclicOrbitMap M_A Ψ a‖ := by
  have hsq : ‖cyclicOrbitMap M_A Φ a‖ ^ 2 = ‖cyclicOrbitMap M_A Ψ a‖ ^ 2 := by
    have hΦ : (‖cyclicOrbitMap M_A Φ a‖ : ℂ) ^ 2 =
        ⟪Φ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) Φ⟫_ℂ := by
      calc (‖(a : H →L[ℂ] H) Φ‖ : ℂ) ^ 2
          = ⟪(a : H →L[ℂ] H) Φ, (a : H →L[ℂ] H) Φ⟫_ℂ :=
              (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((a : H →L[ℂ] H) Φ)).symm
        _ = ⟪Φ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) Φ⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              ← mul_apply_eq_comp]
    have hΨ : (‖cyclicOrbitMap M_A Ψ a‖ : ℂ) ^ 2 =
        ⟪Ψ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) Ψ⟫_ℂ := by
      calc (‖(a : H →L[ℂ] H) Ψ‖ : ℂ) ^ 2
          = ⟪(a : H →L[ℂ] H) Ψ, (a : H →L[ℂ] H) Ψ⟫_ℂ :=
              (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((a : H →L[ℂ] H) Ψ)).symm
        _ = ⟪Ψ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) Ψ⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              ← mul_apply_eq_comp]
    have hm := hmarg _ (mul_mem (star_mem a.2) a.2)
    have hceq : (‖cyclicOrbitMap M_A Φ a‖ : ℂ) ^ 2 = (‖cyclicOrbitMap M_A Ψ a‖ : ℂ) ^ 2 := by
      rw [hΦ, hΨ, hm]
    exact Complex.ofReal_injective (by simpa using hceq)
  nlinarith [norm_nonneg (cyclicOrbitMap M_A Φ a), norm_nonneg (cyclicOrbitMap M_A Ψ a)]

/-- Canonical unitary equivalence `M_A.cyclicSubspace Ψ ≃ₗᵢ[ℂ] M_A.cyclicSubspace Φ` intertwining
the action of `M_A` when `Ψ` and `Φ` have the same marginal on `M_A` (uniqueness of the cyclic
GNS representation). -/
noncomputable def cyclicSubspaceIntertwiner {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (hmarg : HasSameMarginal M_A Ψ Φ) :
    M_A.cyclicSubspace Ψ ≃ₗᵢ[ℂ] M_A.cyclicSubspace Φ :=
  have : CompleteSpace (M_A.cyclicSubspace Ψ) := (M_A.isClosed_cyclicSubspace Ψ).completeSpace_coe
  have : CompleteSpace (M_A.cyclicSubspace Φ) := (M_A.isClosed_cyclicSubspace Φ).completeSpace_coe
  (LinearEquiv.refl ℂ M_A.toStarSubalgebra).extendOfIsometry
    (cyclicOrbitMap M_A Ψ) (cyclicOrbitMap M_A Φ)
    (denseRange_cyclicOrbitMap M_A Ψ) (denseRange_cyclicOrbitMap M_A Φ)
    (norm_cyclicOrbitMap_eq hmarg)

/-- `cyclicSubspaceIntertwiner` sends `a Ψ` to `a Φ` for every `a ∈ M_A`. -/
theorem cyclicSubspaceIntertwiner_apply_orbit {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (hmarg : HasSameMarginal M_A Ψ Φ) {a : H →L[ℂ] H} (ha : a ∈ M_A) :
    (cyclicSubspaceIntertwiner hmarg ⟨a Ψ, M_A.apply_mem_cyclicSubspace ha Ψ⟩ : H) = a Φ := by
  have : CompleteSpace (M_A.cyclicSubspace Ψ) := (M_A.isClosed_cyclicSubspace Ψ).completeSpace_coe
  have : CompleteSpace (M_A.cyclicSubspace Φ) := (M_A.isClosed_cyclicSubspace Φ).completeSpace_coe
  have heq := LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.refl ℂ M_A.toStarSubalgebra)
    (cyclicOrbitMap M_A Ψ) (cyclicOrbitMap M_A Φ)
    (denseRange_cyclicOrbitMap M_A Ψ) (denseRange_cyclicOrbitMap M_A Φ)
    (norm_cyclicOrbitMap_eq hmarg) ⟨a, ha⟩
  simpa [cyclicSubspaceIntertwiner, cyclicOrbitMap] using congrArg Subtype.val heq

/-- `cyclicSubspaceIntertwiner` sends `Ψ` to `Φ`. -/
theorem cyclicSubspaceIntertwiner_apply_self {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (hmarg : HasSameMarginal M_A Ψ Φ) :
    (cyclicSubspaceIntertwiner hmarg ⟨Ψ, M_A.self_mem_cyclicSubspace Ψ⟩ : H) = Φ := by
  have h1 := cyclicSubspaceIntertwiner_apply_orbit hmarg (one_mem M_A)
  simpa using h1

/-- `cyclicSubspaceIntertwiner` intertwines every `b ∈ M_A` on `M_A.cyclicSubspace Ψ`. -/
theorem cyclicSubspaceIntertwiner_intertwines {M_A : VonNeumannAlgebra H} {Ψ Φ : H}
    (hmarg : HasSameMarginal M_A Ψ Φ) {b : H →L[ℂ] H} (hb : b ∈ M_A)
    (ξ : M_A.cyclicSubspace Ψ) :
    (cyclicSubspaceIntertwiner hmarg
      ⟨b (ξ : H), by
        have hξ2 : (ξ : H) ∈ (M_A.cyclicSubspace Ψ : Set H) := ξ.2
        rw [VonNeumannAlgebra.coe_cyclicSubspace] at hξ2
        rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_cyclicSubspace]
        have hmap := mem_closure_image b.continuous.continuousAt hξ2
        refine closure_mono ?_ hmap
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨b * a, mul_mem hb ha, rfl⟩⟩ : H) =
      b (cyclicSubspaceIntertwiner hmarg ξ : H) := by
  let lhs : M_A.cyclicSubspace Ψ → H := fun η ↦
    (cyclicSubspaceIntertwiner hmarg
      ⟨b (η : H), by
        have hη2 : (η : H) ∈ (M_A.cyclicSubspace Ψ : Set H) := η.2
        rw [VonNeumannAlgebra.coe_cyclicSubspace] at hη2
        rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_cyclicSubspace]
        have hmap := mem_closure_image b.continuous.continuousAt hη2
        refine closure_mono ?_ hmap
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨b * a, mul_mem hb ha, rfl⟩⟩ : H)
  let rhs : M_A.cyclicSubspace Ψ → H := fun η ↦
    b (cyclicSubspaceIntertwiner hmarg η : H)
  have hlhs_cont : Continuous lhs := by
    refine continuous_subtype_val.comp ((cyclicSubspaceIntertwiner hmarg).continuous.comp ?_)
    refine Continuous.subtype_mk (b.continuous.comp continuous_subtype_val) _
  have hrhs_cont : Continuous rhs :=
    b.continuous.comp (continuous_subtype_val.comp (cyclicSubspaceIntertwiner hmarg).continuous)
  have heq_fn : lhs = rhs := by
    refine (denseRange_cyclicOrbitMap M_A Ψ).equalizer hlhs_cont hrhs_cont (funext fun a ↦ ?_)
    dsimp [lhs, rhs, cyclicOrbitMap]
    have h1 := cyclicSubspaceIntertwiner_apply_orbit hmarg (mul_mem hb a.2)
    have h2 := cyclicSubspaceIntertwiner_apply_orbit hmarg a.2
    have hsub : (⟨b ((a : H →L[ℂ] H) Ψ), _⟩ : M_A.cyclicSubspace Ψ) =
        ⟨(b * (a : H →L[ℂ] H)) Ψ, M_A.apply_mem_cyclicSubspace (mul_mem hb a.2) Ψ⟩ :=
      Subtype.ext rfl
    rw [hsub, h1, h2]
    rfl
  exact congrFun heq_fn ξ

/-- **Second claim of Theorem 2**: if Haag duality `M_B = M_A'` holds and two
vectors `Ψ, Φ : H` have the same marginal on `M_A`, then there exists a partial isometry
`v ∈ M_B` such that `v Ψ = Φ`. -/
theorem partialIsometry_of_hasSameMarginal_of_hasHaagDuality
    {M_A M_B : VonNeumannAlgebra H} (hhaag : HasHaagDuality M_A M_B)
    {Ψ Φ : H} (hmarg : HasSameMarginal M_A Ψ Φ) :
    ∃ v ∈ M_B, v.IsPartialIsometry ∧ v Ψ = Φ := by
  let KΨ := M_A.cyclicSubspace Ψ
  let KΦ := M_A.cyclicSubspace Φ
  let u := cyclicSubspaceIntertwiner hmarg
  let projKΨ : H →L[ℂ] KΨ :=
    ContinuousLinearMap.codRestrict KΨ.starProjection KΨ (Submodule.starProjection_apply_mem KΨ)
  let v : H →L[ℂ] H :=
    KΦ.subtypeL.comp (u.toLinearIsometry.toContinuousLinearMap.comp projKΨ)
  have hv_apply : ∀ x : H, v x = (u (projKΨ x) : H) := fun _ ↦ rfl
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hasHaagDuality_iff.mp hhaag, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    ext x
    rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    change b (u (projKΨ x) : H) = (u (projKΨ (b x)) : H)
    have hp_comm : KΨ.starProjection (b x) = b (KΨ.starProjection x) := by
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp
        (M_A.starProjection_cyclicSubspace_mem_commutant Ψ) b hb
      exact congrArg (fun L : H →L[ℂ] H ↦ L x) hcomm.symm
    have hsub : projKΨ (b x) =
        ⟨b (KΨ.starProjection x), by
          rw [← hp_comm]; exact Submodule.starProjection_apply_mem KΨ (b x)⟩ :=
      Subtype.ext hp_comm
    rw [hsub]
    exact (cyclicSubspaceIntertwiner_intertwines hmarg hb (projKΨ x)).symm
  · have hv_adj_v : ∀ x : H, (v†) (v x) = KΨ.starProjection x := by
      intro x
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, hv_apply, hv_apply, ← Submodule.coe_inner,
        LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
      change inner ℂ (KΨ.starProjection x) (KΨ.starProjection y) =
        inner ℂ (KΨ.starProjection x) y
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem KΨ y),
        ← Submodule.inner_starProjection_left_eq_right]
    rw [ContinuousLinearMap.isPartialIsometry_iff]
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hvv : (v† ∘L v) x = KΨ.starProjection x :=
      (ContinuousLinearMap.comp_apply _ _ x).trans (hv_adj_v x)
    rw [hvv]
    change (u (projKΨ (KΨ.starProjection x)) : H) = (u (projKΨ x) : H)
    congr 2
    exact Subtype.ext
      (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem KΨ x))
  · rw [hv_apply]
    have hpΨ : projKΨ Ψ = ⟨Ψ, M_A.self_mem_cyclicSubspace Ψ⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (M_A.self_mem_cyclicSubspace Ψ))
    rw [hpΨ]
    exact cyclicSubspaceIntertwiner_apply_self hmarg

/-- **Forward direction of Theorem 2**: Haag duality `M_B = M_A'` implies
the Uhlmann property for `(M_A, M_B)`. -/
theorem hasUhlmannProperty_of_hasHaagDuality {M_A M_B : VonNeumannAlgebra H}
    (hhaag : HasHaagDuality M_A M_B) : HasUhlmannProperty M_A M_B := by
  intro Φ Ψ hΦ hΨ hmarg ε hε
  obtain ⟨v, hvM, hv, hvΨ⟩ := partialIsometry_of_hasSameMarginal_of_hasHaagDuality hhaag hmarg
  exact wot_approx_partialIsometry_by_unitary hvM hv hΨ hΦ hvΨ hε

/-! ### Part 2: Uhlmann Property Implies Haag Duality -/

omit [CompleteSpace H] in
private lemma starProjection_eq_zero_of_mem_orthogonal (K : Submodule ℂ H) [CompleteSpace K]
    {x : H} (hx : x ∈ Kᗮ) : K.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff K).mpr hx

private lemma starProjection_add_orthogonal_eq_self (K : Submodule ℂ H) [CompleteSpace K]
    (x : H) : K.starProjection x + Kᗮ.starProjection x = x := by
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
  have hu1 : K.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have hu2 : Kᗮ.starProjection u = 0 :=
    starProjection_eq_zero_of_mem_orthogonal Kᗮ ((Submodule.le_orthogonal_orthogonal K) hu)
  have hv1 : K.starProjection v = 0 := starProjection_eq_zero_of_mem_orthogonal K hv
  have hv2 : Kᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  simp [map_add, hu1, hu2, hv1, hv2]

private lemma unitary_commutant_maps_cyclicSubspace {M_A M_B : VonNeumannAlgebra H}
    (hUhl : HasUhlmannProperty M_A M_B) (w : unitary M_A.commutant) (Ψ : H) :
    (w : H →L[ℂ] H) Ψ ∈ M_B.cyclicSubspace Ψ := by
  let W : H →L[ℂ] H := (w : M_A.commutant.toStarSubalgebra)
  by_cases hΨ0 : Ψ = 0
  · subst hΨ0; simp
  let r : ℝ := ‖Ψ‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hΨ0
  let Ψ₀ : H := r⁻¹ • Ψ
  have hΨ₀_norm : ‖Ψ₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  let Φ₀ : H := W Ψ₀
  have hΦ₀_norm : ‖Φ₀‖ = 1 := by
    have hW_star : star W * W = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self w)
    have hsq : ‖Φ₀‖ ^ 2 = ‖Ψ₀‖ ^ 2 := by
      have hinner_eq : ⟪Φ₀, Φ₀⟫_ℂ = ⟪Ψ₀, Ψ₀⟫_ℂ := by
        change ⟪W Ψ₀, W Ψ₀⟫_ℂ = ⟪Ψ₀, Ψ₀⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp, hW_star, one_apply_eq_self]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner_eq]
    nlinarith [norm_nonneg Φ₀, norm_nonneg Ψ₀, hΨ₀_norm]
  have hmarg : HasSameMarginal M_A Ψ₀ Φ₀ := hasSameMarginal_of_unitary_commutant w Ψ₀
  let K := M_B.cyclicSubspace Ψ
  have : CompleteSpace K := (M_B.isClosed_cyclicSubspace Ψ).completeSpace_coe
  let P : H →L[ℂ] H := K.starProjection
  have hP_ge : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ ‖P Φ₀‖ := by
    intro ε hε
    obtain ⟨u, hu⟩ := hUhl hΦ₀_norm hΨ₀_norm hmarg ε hε
    let U : H →L[ℂ] H := (u : M_B.toStarSubalgebra)
    have hUM : U ∈ M_B := (u : M_B.toStarSubalgebra).2
    have hU_star_norm : ‖(star U) Ψ₀‖ = 1 := by
      have hU_mul_star : U * star U = 1 := congrArg Subtype.val (Unitary.coe_mul_star_self u)
      have hsq : ‖(star U) Ψ₀‖ ^ 2 = ‖Ψ₀‖ ^ 2 := by
        have hinner_eq : ⟪(star U) Ψ₀, (star U) Ψ₀⟫_ℂ = ⟪Ψ₀, Ψ₀⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            star_star, ← mul_apply_eq_comp, hU_mul_star, one_apply_eq_self]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner_eq]
      nlinarith [norm_nonneg ((star U) Ψ₀), norm_nonneg Ψ₀, hΨ₀_norm]
    have hmem_K : (star U) Ψ₀ ∈ K := by
      have h1 : (star U) Ψ ∈ K := M_B.apply_mem_cyclicSubspace (star_mem hUM) Ψ
      have h2 : (star U) Ψ₀ = (r⁻¹ : ℂ) • ((star U) Ψ) := by
        dsimp [Ψ₀]; rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]; simp
      rw [h2]; exact K.smul_mem (r⁻¹ : ℂ) h1
    have hP_starU : P ((star U) Ψ₀) = (star U) Ψ₀ :=
      Submodule.starProjection_eq_self_iff.mpr hmem_K
    have hinner : ⟪Ψ₀, U Φ₀⟫_ℂ = ⟪(star U) Ψ₀, P Φ₀⟫_ℂ := by
      calc ⟪Ψ₀, U Φ₀⟫_ℂ
          = ⟪(star U) Ψ₀, Φ₀⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        _ = ⟪P ((star U) Ψ₀), Φ₀⟫_ℂ := by rw [hP_starU]
        _ = ⟪(star U) Ψ₀, P Φ₀⟫_ℂ := Submodule.inner_starProjection_left_eq_right K _ _
    have hle : ‖⟪Ψ₀, U Φ₀⟫_ℂ‖ ≤ ‖P Φ₀‖ := by
      rw [hinner]
      calc ‖⟪(star U) Ψ₀, P Φ₀⟫_ℂ‖ ≤ ‖(star U) Ψ₀‖ * ‖P Φ₀‖ := norm_inner_le_norm _ _
        _ = ‖P Φ₀‖ := by rw [hU_star_norm, one_mul]
    exact hu.trans hle
  have hP_norm1 : 1 ≤ ‖P Φ₀‖ := le_of_forall_pos_le_add fun ε hε ↦ by
    have := hP_ge ε hε; linarith
  have hpyth : ‖K.starProjection Φ₀‖ ^ 2 + ‖Kᗮ.starProjection Φ₀‖ ^ 2 = ‖Φ₀‖ ^ 2 := by
    have hdecomp := starProjection_add_orthogonal_eq_self K Φ₀
    have hinner0 : ⟪K.starProjection Φ₀, Kᗮ.starProjection Φ₀⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.starProjection_apply_mem K Φ₀)
        (Submodule.starProjection_apply_mem Kᗮ Φ₀)
    have hinner0' : ⟪Kᗮ.starProjection Φ₀, K.starProjection Φ₀⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp hinner0
    have hsq : (‖Φ₀‖ ^ 2 : ℂ) =
        (‖K.starProjection Φ₀‖ ^ 2 : ℂ) + (‖Kᗮ.starProjection Φ₀‖ ^ 2 : ℂ) := by
      calc (‖Φ₀‖ ^ 2 : ℂ) = ⟪Φ₀, Φ₀⟫_ℂ := (inner_self_eq_norm_sq_to_K Φ₀).symm
        _ = ⟪K.starProjection Φ₀ + Kᗮ.starProjection Φ₀,
              K.starProjection Φ₀ + Kᗮ.starProjection Φ₀⟫_ℂ := by
            rw [hdecomp]
        _ = ⟪K.starProjection Φ₀, K.starProjection Φ₀⟫_ℂ +
              ⟪Kᗮ.starProjection Φ₀, Kᗮ.starProjection Φ₀⟫_ℂ := by
            rw [inner_add_left, inner_add_right, inner_add_right, hinner0, hinner0']
            ring
        _ = (‖K.starProjection Φ₀‖ ^ 2 : ℂ) + (‖Kᗮ.starProjection Φ₀‖ ^ 2 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; rfl
    exact_mod_cast hsq.symm
  have hperp0 : Kᗮ.starProjection Φ₀ = 0 := by
    have hsq0 : ‖Kᗮ.starProjection Φ₀‖ ^ 2 = 0 := by
      have hP_eq : ‖K.starProjection Φ₀‖ = ‖P Φ₀‖ := rfl
      rw [hP_eq, hΦ₀_norm] at hpyth
      nlinarith [norm_nonneg (P Φ₀), norm_nonneg (Kᗮ.starProjection Φ₀)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hΦ₀_K : Φ₀ ∈ K := by
    have hdecomp := starProjection_add_orthogonal_eq_self K Φ₀
    rw [hperp0, add_zero] at hdecomp
    rw [← hdecomp]
    exact Submodule.starProjection_apply_mem K Φ₀
  have hΨ_eq : W Ψ = (r : ℂ) • Φ₀ := by
    dsimp [Φ₀, Ψ₀]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      ← map_smul, smul_smul]
    simp [hr_pos.ne']
  change W Ψ ∈ K
  rw [hΨ_eq]; exact K.smul_mem (r : ℂ) hΦ₀_K

private lemma cyclicProjection_mem_of_hasUhlmannProperty {M_A M_B : VonNeumannAlgebra H}
    (hUhl : HasUhlmannProperty M_A M_B) (Ψ : H) :
    (M_B.cyclicSubspace Ψ).starProjection ∈ M_A := by
  let K := M_B.cyclicSubspace Ψ
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hunit (w : unitary M_A.commutant.toStarSubalgebra) :
      Commute ((w : M_A.commutant.toStarSubalgebra) : H →L[ℂ] H) K.starProjection := by
    let W : H →L[ℂ] H := (w : M_A.commutant.toStarSubalgebra)
    have hinv_of_unit (u : unitary M_A.commutant.toStarSubalgebra) :
        K ∈ Module.End.invtSubmodule
          (((u : M_A.commutant.toStarSubalgebra) : H →L[ℂ] H) : Module.End ℂ H) := by
      rw [Module.End.mem_invtSubmodule_iff_map_le]
      rintro _ ⟨ξ, hξ, rfl⟩
      have hsub : M_B.cyclicSubspace ξ ≤ K := by
        refine Submodule.topologicalClosure_minimal _ ?_ hK_closed
        rintro _ ⟨b, hb, rfl⟩
        have hξ' : ξ ∈ (M_B.cyclicSubspace Ψ : Set H) := hξ
        rw [VonNeumannAlgebra.coe_cyclicSubspace] at hξ'
        change b ξ ∈ K
        rw [← SetLike.mem_coe]
        change b ξ ∈ (M_B.cyclicSubspace Ψ : Set H)
        rw [VonNeumannAlgebra.coe_cyclicSubspace]
        have hmap := mem_closure_image b.continuous.continuousAt hξ'
        refine closure_mono ?_ hmap
        rintro _ ⟨_, ⟨b', hb', rfl⟩, rfl⟩
        exact ⟨b * b', mul_mem hb hb', rfl⟩
      exact hsub (unitary_commutant_maps_cyclicSubspace hUhl u ξ)
    have hinv : K ∈ Module.End.invtSubmodule (W : Module.End ℂ H) := hinv_of_unit w
    have hinv_adj : K ∈ Module.End.invtSubmodule (W† : Module.End ℂ H) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact hinv_of_unit (star w)
    have hred := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hinv_adj⟩
    exact (Submodule.isReducing_coe_iff_commute_starProjection.mp hred).symm
  rw [← M_A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  obtain ⟨u, c, hy_eq, -⟩ :=
    CStarAlgebra.exists_sum_four_unitary (⟨y, hy⟩ : M_A.commutant.toStarSubalgebra)
  have hy_val : y = ∑ i : Fin 4, c i • ((u i : M_A.commutant.toStarSubalgebra) : H →L[ℂ] H) := by
    simpa using congrArg Subtype.val hy_eq
  rw [hy_val, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, mul_smul_comm, (hunit (u i)).eq]

private lemma projection_mem_of_hasUhlmannProperty {M_A M_B : VonNeumannAlgebra H}
    (hUhl : HasUhlmannProperty M_A M_B) {p : H →L[ℂ] H}
    (hpM' : p ∈ M_B.commutant) (hp_sa : star p = p) (hp_idem : p * p = p) :
    p ∈ M_A := by
  let R : Submodule ℂ H := LinearMap.ker (1 - p : H →ₗ[ℂ] H)
  have hR_closed : IsClosed (R : Set H) := (1 - p).isClosed_ker
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have hp_eq : p = R.starProjection := by
    ext x
    have hmem : p x ∈ R := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      change (1 : H →L[ℂ] H) (p x) - p (p x) = 0
      rw [one_apply_eq_self, sub_eq_zero, ← mul_apply_eq_comp, hp_idem]
    have horth : x - p x ∈ Rᗮ := by
      intro y hy
      rw [LinearMap.mem_ker, LinearMap.sub_apply] at hy
      change (1 : H →L[ℂ] H) y - p y = 0 at hy
      rw [one_apply_eq_self, sub_eq_zero] at hy
      have h1 : x - p x = (1 - p) x := by simp [sub_apply]
      rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        star_sub, star_one, hp_sa, sub_apply, one_apply_eq_self, hy.symm, sub_self,
        inner_zero_left]
    have hdecomp := starProjection_add_orthogonal_eq_self R x
    have h1 : R.starProjection (p x) = p x := Submodule.starProjection_eq_self_iff.mpr hmem
    have h2 : R.starProjection (x - p x) = 0 := starProjection_eq_zero_of_mem_orthogonal R horth
    have hlin : R.starProjection x = R.starProjection (p x) + R.starProjection (x - p x) := by
      rw [← map_add, add_sub_cancel]
    rw [hlin, h1, h2, add_zero]
  let S : Submodule ℂ H := ⨆ Ω : R, M_B.cyclicSubspace (Ω : H)
  have hR_span : R = S.topologicalClosure := by
    refine le_antisymm ?_ ?_
    · intro Ω hΩ
      exact Submodule.le_topologicalClosure S
        (Submodule.mem_iSup_of_mem ⟨Ω, hΩ⟩ (M_B.self_mem_cyclicSubspace Ω))
    · refine Submodule.topologicalClosure_minimal _ ?_ hR_closed
      refine iSup_le fun ⟨Ω, hΩ⟩ ↦ ?_
      refine Submodule.topologicalClosure_minimal _ ?_ hR_closed
      rintro _ ⟨b, hb, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply] at hΩ ⊢
      change (1 : H →L[ℂ] H) Ω - p Ω = 0 at hΩ
      rw [one_apply_eq_self, sub_eq_zero] at hΩ
      change (1 : H →L[ℂ] H) (b Ω) - p (b Ω) = 0
      rw [one_apply_eq_self, sub_eq_zero]
      have hpb : p * b = b * p := (VonNeumannAlgebra.mem_commutant_iff.mp hpM' b hb).symm
      calc b Ω = b (p Ω) := by rw [← hΩ]
        _ = (b * p) Ω := (mul_apply_eq_comp b p Ω).symm
        _ = (p * b) Ω := by rw [hpb]
        _ = p (b Ω) := mul_apply_eq_comp p b Ω
  rw [← M_A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  have hinv_of : ∀ z ∈ M_A.commutant, R ∈ Module.End.invtSubmodule (z : Module.End ℂ H) := by
    intro z hz
    have hz_each : ∀ Ω : H, (M_B.cyclicSubspace Ω).IsReducing z := fun Ω ↦ by
      refine Submodule.isReducing_coe_iff_commute_starProjection.mpr ?_
      rw [commute_iff_eq]
      exact VonNeumannAlgebra.mem_commutant_iff.mp hz _
        (cyclicProjection_mem_of_hasUhlmannProperty hUhl Ω)
    have hz_sup : S.IsReducing z := Submodule.IsReducing.iSup fun Ω : R ↦ hz_each Ω
    rw [hR_span, Module.End.mem_invtSubmodule]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.isClosed_topologicalClosure S).preimage z.continuous)
    intro x hx
    exact Submodule.le_topologicalClosure S (hz_sup.mem_invtSubmodule hx)
  have hred_R : R.IsReducing y :=
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨hinv_of y hy, by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact hinv_of (star y) (star_mem hy)⟩
  rw [hp_eq]
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp hred_R).symm.eq

/-- **Reverse direction of Theorem 2**: if a commuting pair `(M_A, M_B)` has
the Uhlmann property, then Haag duality `M_B = M_A'` holds. -/
theorem hasHaagDuality_of_hasUhlmannProperty {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hUhl : HasUhlmannProperty M_A M_B) :
    HasHaagDuality M_A M_B := by
  have hle : M_B.commutant ≤ M_A := by
    have hsa_mem : ∀ a : H →L[ℂ] H, a ∈ M_B.commutant → IsSelfAdjoint a → a ∈ M_A := by
      intro a haM' hsa
      have : IsStarNormal a := hsa.isStarNormal
      have hcomm_proj : ∀ (E : Set (spectrum ℂ a)) (hE : MeasurableSet E),
          a.spectralPVM.proj E hE ∈ M_B.commutant := by
        intro E hE
        rw [VonNeumannAlgebra.mem_commutant_iff]
        intro b hb
        have hba : Commute b a := by
          rw [commute_iff_eq]
          exact VonNeumannAlgebra.mem_commutant_iff.mp haM' b hb
        exact ((a.forall_commute_spectralPVM_proj_iff b).2 hba E hE).eq
      have hproj_A : ∀ (E : Set (spectrum ℂ a)) (hE : MeasurableSet E),
          a.spectralPVM.proj E hE ∈ M_A := fun E hE ↦
        projection_mem_of_hasUhlmannProperty hUhl (hcomm_proj E hE)
          (a.spectralPVM.isSelfAdjoint_proj E hE).star_eq (a.spectralPVM.proj_idem E hE)
      rw [← M_A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro y hy
      have hy_comm_proj : ∀ (E : Set (spectrum ℂ a)) (hE : MeasurableSet E),
          Commute y (a.spectralPVM.proj E hE) := fun E hE ↦ by
        rw [commute_iff_eq]
        exact (VonNeumannAlgebra.mem_commutant_iff.mp hy _ (hproj_A E hE)).symm
      exact ((a.forall_commute_spectralPVM_proj_iff y).1 hy_comm_proj).eq
    intro x hx
    let xRe : H →L[ℂ] H := (2⁻¹ : ℂ) • (x + star x)
    let xIm : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (x - star x)
    have hx_decomp : xRe + Complex.I • xIm = x := by
      dsimp [xRe, xIm]
      rw [smul_smul, mul_comm (-2⁻¹ : ℂ) Complex.I, ← mul_assoc, Complex.I_mul_I]
      module
    have hxRe_sa : IsSelfAdjoint xRe := by
      dsimp [xRe]; rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
      congr 1; simp
    have hxIm_sa : IsSelfAdjoint xIm := by
      dsimp [xIm]; rw [IsSelfAdjoint, star_smul, star_sub, star_star, star_mul, Complex.star_def,
        Complex.conj_I]
      have hcoeff : -Complex.I * (starRingEnd ℂ) (-(2⁻¹ : ℂ)) = -(-(2⁻¹ : ℂ) * Complex.I) := by
        simp only [map_neg, map_inv₀, Complex.conj_ofNat]
        ring
      rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
    have hxRe_A : xRe ∈ M_A :=
      hsa_mem xRe (M_B.commutant.toStarSubalgebra.smul_mem (add_mem hx (star_mem hx)) (2⁻¹ : ℂ))
        hxRe_sa
    have hxIm_A : xIm ∈ M_A :=
      hsa_mem xIm (M_B.commutant.toStarSubalgebra.smul_mem (sub_mem hx (star_mem hx))
        (-(2⁻¹ : ℂ) * Complex.I)) hxIm_sa
    rw [← hx_decomp]
    exact add_mem hxRe_A (M_A.toStarSubalgebra.smul_mem hxIm_A Complex.I)
  have hge : M_A.commutant ≤ M_B := by
    have := VonNeumannAlgebra.commutant_le_commutant hle
    rwa [VonNeumannAlgebra.commutant_commutant] at this
  exact le_antisymm hcomm.symm hge

/-- **Theorem 2**: For a pair of commuting von Neumann algebras `M_A, M_B`
on a complex Hilbert space `H`, `(M_A, M_B)` has the Uhlmann property if and only if Haag duality
`M_B = M_A'` holds. -/
theorem uhlmannProperty_iff_hasHaagDuality {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) :
    HasUhlmannProperty M_A M_B ↔ HasHaagDuality M_A M_B :=
  ⟨hasHaagDuality_of_hasUhlmannProperty hcomm, hasUhlmannProperty_of_hasHaagDuality⟩

/-- **Symmetry of the Uhlmann property**: for a commuting pair `(M_A, M_B)`, `(M_A, M_B)` has the
Uhlmann property if and only if `(M_B, M_A)` has the Uhlmann property. -/
theorem HasUhlmannProperty.symm {M_A M_B : VonNeumannAlgebra H}
    (hcomm : IsCommutingPair M_A M_B) (hUhl : HasUhlmannProperty M_A M_B) :
    HasUhlmannProperty M_B M_A :=
  hasUhlmannProperty_of_hasHaagDuality
    (hasHaagDuality_comm_iff.mp (hasHaagDuality_of_hasUhlmannProperty hcomm hUhl))

end MainProof

end Papers.arxiv_2509_12911
