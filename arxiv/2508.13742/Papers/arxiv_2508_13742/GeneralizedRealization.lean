/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Generalized Realization Theorems (Theorems 1.16 and 2.13)

Formalizes Theorems 1.16 (`\label{genRealiz-intro}`, `intro.tex:215-231`) and 2.13
(`\label{genRealiz}`, `singularitiesSAd.tex:117-178`) of Agler--Evans--Lykova--Young,
*Boundary behavior of functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`):

* `GeneralizedModel.nonempty_realization`: contractive generalized realization on `L`.
* `GeneralizedModel.exists_enlarged_unitaryRealization`: isometric embedding into the separable
  enlarged Hilbert space `EnlargedModelSpace L` with a unitary generalized realization satisfying
  the generalized transfer-function formula.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TopologicalSpace ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

universe u

private lemma withLp_fst_norm_le_gr {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.fst‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.snd‖]

private lemma withLp_snd_norm_le_gr {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.snd‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.fst‖]

private lemma withLp_toLp_norm_le_add_gr {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
    change ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 at h
    rw [h, add_sq]; linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

private lemma exists_colligationCLM_eq' {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (V : WithLp 2 (ℂ × L) →L[ℂ] WithLp 2 (ℂ × L)) :
    ∃ (a : ℂ) (β γ : L) (D : L →L[ℂ] L), colligationCLM a β γ D = V := by
  let inl₂ : L →L[ℂ] WithLp 2 (ℂ × L) := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (0, x)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl) }
    1 fun x ↦ by
      rw [one_mul]
      exact (withLp_toLp_norm_le_add_gr (0 : ℂ) x).trans_eq (by rw [norm_zero, zero_add])
  let fstL : WithLp 2 (ℂ × L) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun p ↦ p.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by rw [one_mul]; exact withLp_fst_norm_le_gr p
  let sndL : WithLp 2 (ℂ × L) →L[ℂ] L := LinearMap.mkContinuous
    { toFun := fun p ↦ p.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by rw [one_mul]; exact withLp_snd_norm_le_gr p
  let e₀ : WithLp 2 (ℂ × L) := WithLp.toLp 2 (1, 0)
  let β : L := (InnerProductSpace.toDual ℂ L).symm (fstL.comp (V.comp inl₂))
  refine ⟨(V e₀).fst, β, (V e₀).snd, sndL.comp (V.comp inl₂), ?_⟩; ext p
  have hp : p = p.fst • e₀ + inl₂ p.snd := WithLp.ofLp_injective 2 <|
    Prod.ext (by change p.fst = p.fst * 1 + 0; ring)
      (by change p.snd = p.fst • (0 : L) + p.snd; simp)
  have hβ : ∀ x : L, ⟪β, x⟫_ℂ = (V (inl₂ x)).fst := fun x ↦ by
    change InnerProductSpace.toDual ℂ L β x = _; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  conv_rhs => rw [hp, map_add, map_smul]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by change (V e₀).fst * p.fst + ⟪β, p.snd⟫_ℂ = p.fst * (V e₀).fst + (V (inl₂ p.snd)).fst
        rw [hβ, mul_comm]) rfl

private def lurkingEquivOfInnerEq' {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ξ η : ι → K) (hinner : ∀ i j, ⟪ξ i, ξ j⟫_ℂ = ⟪η i, η j⟫_ℂ) :
    let F₁ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ ξ
    let F₂ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ η
    { U₀ : (LinearMap.range F₁).topologicalClosure ≃ₗᵢ[ℂ] (LinearMap.range F₂).topologicalClosure //
      ∀ i : ι, (U₀ ⟨ξ i, Submodule.le_topologicalClosure _
        ⟨Finsupp.single i 1, by simp [F₁]⟩⟩ : K) = η i } := by
  classical
  intro F₁ F₂; let S₁ := (LinearMap.range F₁).topologicalClosure
  let S₂ := (LinearMap.range F₂).topologicalClosure
  let _ : CompleteSpace S₁ := (LinearMap.range F₁).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₂ := (LinearMap.range F₂).isClosed_topologicalClosure.completeSpace_coe
  have hF_norm : ∀ c : ι →₀ ℂ, ‖F₁ c‖ = ‖F₂ c‖ := fun c ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
      simp only [F₁, F₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner]
  let pick : LinearMap.range F₁ → (ι →₀ ℂ) := fun y ↦ (LinearMap.mem_range.mp y.2).choose
  have hpick : ∀ y : LinearMap.range F₁, F₁ (pick y) = y :=
    fun y ↦ (LinearMap.mem_range.mp y.2).choose_spec
  have hF₂_eq : ∀ c₁ c₂, F₁ c₁ = F₁ c₂ → F₂ c₁ = F₂ c₂ := fun c₁ c₂ eq ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp <| by rw [← map_sub, ← hF_norm, map_sub, eq, sub_self, norm_zero]
  let gPre : LinearMap.range F₁ →ₗ[ℂ] S₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), Submodule.le_topologicalClosure _ ⟨pick y, rfl⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂); rw [← map_add]
        exact hF₂_eq _ _ (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y); rw [← map_smul]
        exact hF₂_eq _ _ (by rw [map_smul, hpick, hpick, Submodule.coe_smul]) }
  let incl₁ : LinearMap.range F₁ →ₗ[ℂ] S₁ := Submodule.inclusion (Submodule.le_topologicalClosure _)
  have hd₁ : DenseRange incl₁ := fun ⟨x, hx⟩ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨y, hy, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (LinearMap.range F₁ : Set K)) ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
  have hnorm_g : ∀ y : LinearMap.range F₁, ‖gPre y‖ = ‖incl₁ y‖ := fun y ↦ by
    change ‖F₂ (pick y)‖ = ‖(y : K)‖; rw [← hF_norm, hpick y]
  let U₀_isom : S₁ →ₗᵢ[ℂ] S₂ := gPre.extendOfIsometry hd₁ hnorm_g
  have hU₀_c : ∀ c : ι →₀ ℂ,
      (U₀_isom ⟨F₁ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩ : K) = F₂ c := fun c ↦
    (congr_arg Subtype.val (LinearMap.extendOfIsometry_eq gPre hd₁ hnorm_g
      ⟨F₁ c, ⟨c, rfl⟩⟩)).trans (hF₂_eq _ _ (hpick _))
  have hsurj : Function.Surjective U₀_isom := fun ⟨x, hx⟩ ↦ by
    change (⟨x, hx⟩ : S₂) ∈ Set.range U₀_isom
    rw [← U₀_isom.isometry.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨c, rfl⟩, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (LinearMap.range F₂ : Set K)) ε hε
    exact ⟨⟨F₂ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩,
      ⟨⟨F₁ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩, Subtype.ext (hU₀_c c)⟩, hxy⟩
  refine ⟨LinearIsometryEquiv.ofSurjective U₀_isom hsurj, fun i ↦ ?_⟩
  have h1 : F₁ (Finsupp.single i 1) = ξ i := by simp [F₁]
  have h2 : F₂ (Finsupp.single i 1) = η i := by simp [F₂]
  have hc := hU₀_c (Finsupp.single i 1); simp only [h1, h2] at hc
  exact (congr_arg Subtype.val (congr_fun (LinearIsometryEquiv.coe_ofSurjective U₀_isom hsurj)
    ⟨ξ i, Submodule.le_topologicalClosure _ ⟨Finsupp.single i 1, h1⟩⟩)).trans hc

private def halmosBlockSwap' {A B C D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] (U₀ : A ≃ₗᵢ[ℂ] C) :
    WithLp 2 (WithLp 2 (A × B) × WithLp 2 (C × D)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (C × D) × WithLp 2 (A × B)) where
  toFun p := WithLp.toLp 2
    (WithLp.toLp 2 (U₀ p.fst.fst, p.snd.snd), WithLp.toLp 2 (U₀.symm p.snd.fst, p.fst.snd))
  invFun q := WithLp.toLp 2
    (WithLp.toLp 2 (U₀.symm q.fst.fst, q.snd.snd), WithLp.toLp 2 (U₀ q.snd.fst, q.fst.snd))
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext
    (U₀.symm_apply_apply _) rfl) (WithLp.ofLp_injective 2 <| Prod.ext (U₀.apply_symm_apply _) rfl)
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext
    (U₀.apply_symm_apply _) rfl) (WithLp.ofLp_injective 2 <| Prod.ext (U₀.symm_apply_apply _) rfl)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext
    (map_add U₀ _ _) rfl) (WithLp.ofLp_injective 2 <| Prod.ext (map_add U₀.symm _ _) rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext
    (map_smul U₀ _ _) rfl) (WithLp.ofLp_injective 2 <| Prod.ext (map_smul U₀.symm _ _) rfl)
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change ‖U₀ p.fst.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 + (‖U₀.symm p.snd.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2) =
      ‖p.fst.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    rw [U₀.norm_map, U₀.symm.norm_map]; ring

private def assocWithLpEquiv' (A B C : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C] :
    WithLp 2 (A × WithLp 2 (B × C)) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (A × B) × C) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.fst.snd, q.snd))
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2); ring

private lemma GeneralizedModel.lurking_inner_eq {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (gm : GeneralizedModel φ L) (p q : polydisc d) :
    ⟪WithLp.toLp 2 ((1 : ℂ), gm.I p.1 (gm.u p.1)),
      WithLp.toLp 2 ((1 : ℂ), gm.I q.1 (gm.u q.1))⟫_ℂ =
    ⟪WithLp.toLp 2 (φ p.1, gm.u p.1), WithLp.toLp 2 (φ q.1, gm.u q.1)⟫_ℂ := by
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, map_one, mul_one]
  change 1 + ⟪gm.I p.1 (gm.u p.1), gm.I q.1 (gm.u q.1)⟫_ℂ =
    φ q.1 * (starRingEnd ℂ) (φ p.1) + ⟪gm.u p.1, gm.u q.1⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, mul_comm (φ q.1)]
  have hid := gm.model_eq p.1 p.2 q.1 q.2
  change 1 - (starRingEnd ℂ) (φ p.1) * φ q.1 =
    ⟪gm.u p.1, gm.u q.1 - ((gm.I p.1)†) (gm.I q.1 (gm.u q.1))⟫_ℂ at hid
  rw [inner_sub_right] at hid; linear_combination hid

/-- **Contractive generalized realization on the same Hilbert space `L`.** -/
theorem GeneralizedModel.nonempty_realization {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (gm : GeneralizedModel φ L) : Nonempty (GeneralizedRealization gm) := by
  let K := WithLp 2 (ℂ × L)
  let ξ : polydisc d → K := fun p ↦ WithLp.toLp 2 (1, gm.I p.1 (gm.u p.1))
  let η : polydisc d → K := fun p ↦ WithLp.toLp 2 (φ p.1, gm.u p.1)
  obtain ⟨U₀, hU₀⟩ := lurkingEquivOfInnerEq' ξ η gm.lurking_inner_eq
  let S₁ := (LinearMap.range (Finsupp.linearCombination ℂ ξ)).topologicalClosure
  let S₂ := (LinearMap.range (Finsupp.linearCombination ℂ η)).topologicalClosure
  let _ : CompleteSpace S₁ :=
    (LinearMap.range (Finsupp.linearCombination ℂ ξ)).isClosed_topologicalClosure.completeSpace_coe
  let V : K →L[ℂ] K :=
    S₂.subtypeL ∘L U₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L S₁.orthogonalProjectionOnto
  have hV_norm : ‖V‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; change ‖(U₀ (S₁.orthogonalProjectionOnto x) : K)‖ ≤ ‖x‖
    rw [Submodule.norm_coe, U₀.norm_map]; change ‖S₁.starProjection x‖ ≤ ‖x‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have horth : ⟪S₁.starProjection x, x - S₁.starProjection x⟫_ℂ = 0 :=
        (S₁.sub_starProjection_mem_orthogonal x _ (S₁.starProjection_apply_mem x)).symm ▸ by simp
      have hdecomp : ‖x‖ ^ 2 = ‖S₁.starProjection x‖ ^ 2 + ‖x - S₁.starProjection x‖ ^ 2 := by
        conv_lhs => rw [show x = S₁.starProjection x + (x - S₁.starProjection x) by abel]
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      linarith [sq_nonneg ‖x - S₁.starProjection x‖]
  obtain ⟨a, β, γ, D, hcoll⟩ := exists_colligationCLM_eq' V
  refine ⟨⟨a, β, γ, D, hcoll ▸ hV_norm, fun z hz ↦ ?_⟩⟩; rw [hcoll]
  have hmem : ξ ⟨z, hz⟩ ∈ S₁ :=
    Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
  change (U₀ (S₁.orthogonalProjectionOnto (ξ ⟨z, hz⟩)) : K) = η ⟨z, hz⟩
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ξ ⟨z, hz⟩, hmem⟩]; exact hU₀ ⟨z, hz⟩

/-- **Theorems 1.16 and 2.13 (`\label{genRealiz-intro}` / `\label{genRealiz}`).** Every
generalized model `gm : GeneralizedModel φ L` embeds isometrically via `ι : L →ₗᵢ[ℂ] M` into the
separable enlarged Hilbert space `M := EnlargedModelSpace L` with extended model `gm'` whose
operator `gm'.I z` agrees with `gm.I z` on `L` and vanishes on `Lᗮ`, together with a unitary
realization `r : GeneralizedUnitaryRealization gm'` satisfying the generalized transfer formula. -/
theorem GeneralizedModel.exists_enlarged_unitaryRealization {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (gm : GeneralizedModel φ L) :
    ∃ (ι : L →ₗᵢ[ℂ] EnlargedModelSpace L) (gm' : GeneralizedModel φ (EnlargedModelSpace L))
      (r : GeneralizedUnitaryRealization gm'),
      (∀ z, gm'.u z = ι (gm.u z)) ∧
      (∀ z x, gm'.I z (ι x) = ι (gm.I z x)) ∧
      (∀ z (p : EnlargedModelSpace L), p ∈ (LinearMap.range ι.toLinearMap)ᗮ → gm'.I z p = 0) ∧
      (∀ z ∈ polydisc d,
        φ z = r.a + ⟪r.β, gm'.I z (gm'.u z)⟫_ℂ ∧
        r.γ = ((1 : EnlargedModelSpace L →L[ℂ] EnlargedModelSpace L) - r.D ∘L gm'.I z) (gm'.u z) ∧
        φ z = r.a + ⟪r.β, gm'.I z
          (Ring.inverse ((1 : EnlargedModelSpace L →L[ℂ] EnlargedModelSpace L) -
            r.D ∘L gm'.I z) r.γ)⟫_ℂ) := by
  let K := WithLp 2 (ℂ × L); let M := EnlargedModelSpace L
  let _ : SeparableSpace L := gm.separable
  let eq1 := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ L).symm
  let _ : SeparableSpace K := eq1.surjective.denseRange.separableSpace eq1.continuous
  let eq2 := (WithLp.prodContinuousLinearEquiv 2 ℂ L K).symm
  let hsepM : SeparableSpace M := eq2.surjective.denseRange.separableSpace eq2.continuous
  let inlM : L →L[ℂ] M := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm) }
    1 fun x ↦ by
      rw [one_mul]; exact (withLp_toLp_norm_le_add_gr x 0).trans_eq (by rw [norm_zero, add_zero])
  let fstM : M →L[ℂ] L := LinearMap.mkContinuous
    { toFun := fun p ↦ p.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by rw [one_mul]; exact withLp_fst_norm_le_gr p
  let ι : L →ₗᵢ[ℂ] M :=
    { toLinearMap := inlM.toLinearMap
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, (0 : K)))
        change ‖WithLp.toLp 2 (x, (0 : K))‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : K)‖ ^ 2 at h
        rw [norm_zero, zero_pow two_ne_zero, add_zero] at h; exact h }
  let I_ext : (Fin d → ℂ) → (M →L[ℂ] M) := fun z ↦ inlM ∘L gm.I z ∘L fstM
  let gm' : GeneralizedModel φ M :=
    { separable := hsepM, u := fun z ↦ ι (gm.u z), I := I_ext
      differentiableOn_u := inlM.differentiable.comp_differentiableOn gm.differentiableOn_u
      differentiableOn_I := ((ContinuousLinearMap.compL ℂ M L M inlM).differentiable.comp
        ((ContinuousLinearMap.compL ℂ M L L).flip fstM).differentiable).comp_differentiableOn
        gm.differentiableOn_I
      norm_I_lt_one := fun z hz ↦ (opNorm_le_bound _ (norm_nonneg (gm.I z)) fun p ↦ by
        change ‖ι (gm.I z p.fst)‖ ≤ ‖gm.I z‖ * ‖p‖; rw [ι.norm_map]
        exact ((gm.I z).le_opNorm p.fst).trans
          (mul_le_mul_of_nonneg_left (withLp_fst_norm_le_gr p) (norm_nonneg _))).trans_lt
        (gm.norm_I_lt_one z hz)
      model_eq := fun μ hμ z hz ↦ by
        rw [gm.model_eq μ hμ z hz]
        change ⟪gm.u μ, gm.u z - ((gm.I μ)†) (gm.I z (gm.u z))⟫_ℂ =
          ⟪ι (gm.u μ), ι (gm.u z) - ((I_ext μ)†) (I_ext z (ι (gm.u z)))⟫_ℂ
        rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
        change ⟪gm.u μ, gm.u z⟫_ℂ - ⟪gm.I μ (gm.u μ), gm.I z (gm.u z)⟫_ℂ =
          ⟪ι (gm.u μ), ι (gm.u z)⟫_ℂ - ⟪ι (gm.I μ (gm.u μ)), ι (gm.I z (gm.u z))⟫_ℂ
        rw [ι.inner_map_map, ι.inner_map_map] }
  let ξ : polydisc d → K := fun p ↦ WithLp.toLp 2 (1, gm.I p.1 (gm.u p.1))
  let η : polydisc d → K := fun p ↦ WithLp.toLp 2 (φ p.1, gm.u p.1)
  obtain ⟨U₀, hU₀⟩ := lurkingEquivOfInnerEq' ξ η gm.lurking_inner_eq
  let S₁ := (LinearMap.range (Finsupp.linearCombination ℂ ξ)).topologicalClosure
  let S₂ := (LinearMap.range (Finsupp.linearCombination ℂ η)).topologicalClosure
  let _ : CompleteSpace S₁ := (LinearMap.range _).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₂ := (LinearMap.range _).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₁ᗮ := S₁.isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace S₂ᗮ := S₂.isClosed_orthogonal.completeSpace_coe
  let W : WithLp 2 (K × K) ≃ₗᵢ[ℂ] WithLp 2 (K × K) :=
    (S₁.orthogonalDecomposition.withLpProdCongr 2 S₂.orthogonalDecomposition).trans
      ((halmosBlockSwap' U₀).trans
        (S₂.orthogonalDecomposition.symm.withLpProdCongr 2 S₁.orthogonalDecomposition.symm))
  let eKM : WithLp 2 (ℂ × M) ≃ₗᵢ[ℂ] WithLp 2 (K × K) := assocWithLpEquiv' ℂ L K
  let U_full : WithLp 2 (ℂ × M) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × M) := eKM.trans (W.trans eKM.symm)
  obtain ⟨a, β, γ, D, hcoll⟩ :=
    exists_colligationCLM_eq' U_full.toContinuousLinearEquiv.toContinuousLinearMap
  have happly : ∀ z ∈ polydisc d,
      colligationCLM a β γ D (WithLp.toLp 2 (1, gm'.I z (gm'.u z))) =
        WithLp.toLp 2 (φ z, gm'.u z) := fun z hz ↦ by
    rw [hcoll]
    change eKM.symm (W (WithLp.toLp 2 (ξ ⟨z, hz⟩, 0))) = WithLp.toLp 2 (φ z, gm'.u z)
    have hmem₁ : ξ ⟨z, hz⟩ ∈ S₁ :=
      Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
    have hmem₂ : η ⟨z, hz⟩ ∈ S₂ :=
      Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
    have hdec₁ : S₁.orthogonalDecomposition (ξ ⟨z, hz⟩) =
        WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ)) :=
      S₁.orthogonalDecomposition.symm.injective <|
        (LinearIsometryEquiv.symm_apply_apply _ _).trans (add_zero (ξ ⟨z, hz⟩)).symm
    let p₁ : WithLp 2 (WithLp 2 (S₁ × S₁ᗮ) × WithLp 2 (S₂ × S₂ᗮ)) :=
      WithLp.toLp 2 (WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, 0), WithLp.toLp 2 (0, 0))
    let p₂ : WithLp 2 (WithLp 2 (S₂ × S₂ᗮ) × WithLp 2 (S₁ × S₁ᗮ)) :=
      WithLp.toLp 2 (WithLp.toLp 2 (⟨η ⟨z, hz⟩, hmem₂⟩, 0), WithLp.toLp 2 (0, 0))
    have hW : W (WithLp.toLp 2 (ξ ⟨z, hz⟩, 0)) = WithLp.toLp 2 (η ⟨z, hz⟩, 0) := by
      dsimp only [W, LinearIsometryEquiv.trans_apply]
      rw [show (S₁.orthogonalDecomposition.withLpProdCongr 2 S₂.orthogonalDecomposition)
          (WithLp.toLp 2 (ξ ⟨z, hz⟩, 0)) = p₁ from
          WithLp.ofLp_injective 2 <| Prod.ext hdec₁ (map_zero S₂.orthogonalDecomposition),
        show halmosBlockSwap' U₀ p₁ = p₂ from WithLp.ofLp_injective 2 <| Prod.ext
          (WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext (hU₀ ⟨z, hz⟩)) rfl)
          (WithLp.ofLp_injective 2 <| Prod.ext (map_zero U₀.symm) rfl)]
      exact WithLp.ofLp_injective 2 <|
        Prod.ext (add_zero (η ⟨z, hz⟩)) (map_zero S₁.orthogonalDecomposition.symm)
    rw [hW]; rfl
  let r : GeneralizedUnitaryRealization gm' :=
    ⟨a, β, γ, D, hcoll ▸ U_full.isometry, hcoll ▸ U_full.surjective, happly⟩
  refine ⟨ι, gm', r, fun _ ↦ rfl, fun _ _ ↦ rfl, fun z p hp ↦ ?_, fun z hz ↦ ?_⟩
  · have hmem : ι p.fst ∈ LinearMap.range ι.toLinearMap := ⟨p.fst, rfl⟩
    have h0 : ⟪ι p.fst, p⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hp
    have hprod : ⟪ι p.fst, p⟫_ℂ = ⟪p.fst, p.fst⟫_ℂ + ⟪(0 : K), p.snd⟫_ℂ :=
      WithLp.prod_inner_apply (WithLp.toLp 2 (p.fst, (0 : K))) p
    rw [inner_zero_left, add_zero] at hprod
    have hfst0 : p.fst = 0 := inner_self_eq_zero.mp (hprod.symm.trans h0)
    change inlM (gm.I z p.fst) = 0; rw [hfst0, map_zero, map_zero]
  · have h1 := r.toGeneralizedRealization.phi_eq_inner hz
    have h2 := (r.toGeneralizedRealization.one_sub_apply_u hz).symm
    have h3 := r.toGeneralizedRealization.transfer_eq hz
    simp only [GeneralizedUnitaryRealization.toGeneralizedRealization_a,
      GeneralizedUnitaryRealization.toGeneralizedRealization_β,
      GeneralizedUnitaryRealization.toGeneralizedRealization_γ,
      GeneralizedUnitaryRealization.toGeneralizedRealization_D] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

end Papers.arxiv_2508_13742
