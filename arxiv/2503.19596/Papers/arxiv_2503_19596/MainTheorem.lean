/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Classification of gradient
   Einstein-type Kähler manifolds with $α=0$", arXiv:2503.19596 (v1),
   https://arxiv.org/abs/2503.19596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2503_19596.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.HessianSplitting
import PaperLib.Geometry.Riemannian.TashiroRigidityExt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2503_19596.KeyLemma
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Classification of Gradient Einstein-Type Kähler Manifolds with `α = 0` (`arXiv:2503.19596v1`)

Formalizes Theorem 1.1 (with sharp repairs for `(II)(B)`, `(III)`, and `(IV)`, and explicit
Kähler intertwining with `stdKahlerJ m` on `ℝ^{2m} ≅ ℂ^m`), Corollary 1.3, and Corollary 1.4
from Shun Maeta's preprint *"Classification of gradient Einstein-type Kähler manifolds with
$\alpha=0$"* (`arXiv:2503.19596v1`), under standard Lean axioms:

* **Case (I) & Corollary 1.3**: `isTrivialPotential_of_mgradient_eq_zero`,
  `isTrivialPotential_of_beta_eq_zero`, `phi_eq_zero_of_beta_eq_zero`, `theorem_main_part_I`,
  `corollary_alpha_beta_zero`.
* **Cases (II)–(IV)**: `exists_const_phi_mul_exp_neg_mul`, `classification_mu_eq_zero`,
  `classification_mu_eq_zero_of_exists_ne_zero`, `classification_beta_mu_ne_zero`,
  `classification_same_sign_maeta_form`, `classification_opposite_sign_form`.
* **Unified Theorem 1.1, compact triviality & Corollary 1.4**: `theorem_main`,
  `theorem_main_of_completeSpace`, `isTrivialPotential_of_compactSpace`, the five soliton
  theorems `isRotationallySymmetricPotential_of_gradient*`,
  `not_isNontrivialPotential_of_gradientQuasiYamabeSoliton`,
  `corollary_soliton_rotational_symmetry`,
  and `corollary_soliton_rotational_symmetry_of_completeSpace`.

## Source correspondence

* `main.tex` (`arXiv:2503.19596v1`): Theorem 1.1 (`main.tex:164-193`), Corollary 1.3
  (`main.tex:499-501`), and Corollary 1.4 (`main.tex:506-520`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti

namespace Papers.arxiv_2503_19596

universe u

section Helpers

private def euclideanCongr {a b : ℕ} (h : a = b) :
    EuclideanSpace ℝ (Fin a) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

private def negRealIsom : RiemannianIsometry 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ :=
  ({ toLinearEquiv := LinearEquiv.neg ℝ
     norm_map' := norm_neg } : ℝ ≃ₗᵢ[ℝ] ℝ).toAffineIsometryEquiv.toRiemannianIsometry

private lemma negRealIsom_apply (r : ℝ) : negRealIsom r = -r := by
  rw [negRealIsom, AffineIsometryEquiv.coe_toRiemannianIsometry]
  rfl

private lemma isRotationallySymmetricPotential_of_dim_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} (hdim : Module.finrank ℝ E = d) {F : M → ℝ} (f : ℝ → ℝ)
    (Φ : RiemannianIsometry (𝓡 d) I (EuclideanSpace ℝ (Fin d)) M)
    (hΦ : ∀ x : EuclideanSpace ℝ (Fin d), F (Φ x) = f ‖x‖) :
    IsRotationallySymmetricPotential I F := by
  let L := euclideanCongr hdim
  refine ⟨L.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ, f, fun x ↦ ?_⟩
  rw [RiemannianIsometry.trans_apply, AffineIsometryEquiv.coe_toRiemannianIsometry]
  change F (Φ (L x)) = f ‖x‖
  rw [hΦ (L x), L.norm_map x]

private lemma exists_kahlerIsometry_euclideanSpace {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M) :
    ∃ A : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)),
      let Φ' := A.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ
      ∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
        mfderiv (𝓡 (2 * m)) I Φ' x (stdKahlerJ m x v) =
          J (Φ' x) (mfderiv (𝓡 (2 * m)) I Φ' x v) := by
  let K : SmoothAlmostComplexStructure (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) :=
    J.pullback Φ.toDiffeomorph
  have hK_const : ∀ (x v₀ : EuclideanSpace ℝ (Fin (2 * m))), K x v₀ = K 0 v₀ := by
    intro x v₀
    let V : Π y : EuclideanSpace ℝ (Fin (2 * m)), TangentSpace (𝓡 (2 * m)) y := fun _ ↦ v₀
    let Y : Π z : M, TangentSpace I z := VectorField.mpullback I (𝓡 (2 * m)) Φ.symm V
    let JY : Π z : M, TangentSpace I z := fun z ↦ J z (Y z)
    let W : Π y : EuclideanSpace ℝ (Fin (2 * m)), TangentSpace (𝓡 (2 * m)) y :=
      VectorField.mpullback (𝓡 (2 * m)) I Φ JY
    have hV_cmd : CMDiff ∞ (T% V) :=
      contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := v₀))
    have hY_cmd : CMDiff ∞ (T% Y) :=
      Φ.symm.isLocalRiemannianIsometry.contMDiff_mpullback hV_cmd
    have hJY_cmd : CMDiff ∞ (T% JY) := J.toEndomorphism.contMDiff.clm_bundle_apply hY_cmd
    have hW_cmd : CMDiff ∞ (T% W) :=
      Φ.isLocalRiemannianIsometry.contMDiff_mpullback hJY_cmd
    have hW_eq (y : EuclideanSpace ℝ (Fin (2 * m))) : W y = K y v₀ := by
      have hY_at : Y (Φ y) = mfderiv (𝓡 (2 * m)) I Φ y v₀ := by
        dsimp only [Y, VectorField.mpullback]
        change (mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)).inverse
          (v₀ : TangentSpace (𝓡 (2 * m)) (Φ.symm (Φ y))) = _
        have hinv := (Φ.symm.isLocalRiemannianIsometry.isInvertible_mfderiv (Φ y))
        apply hinv.bijective.1
        have hself := hinv.self_apply_inverse
          (v₀ : TangentSpace (𝓡 (2 * m)) (Φ.symm (Φ y)))
        have hcomp := Diffeomorph.mfderiv_symm_apply_mfderiv_apply Φ.toDiffeomorph
          (by simp) y (v₀ : TangentSpace (𝓡 (2 * m)) y)
        rw [hself, RiemannianIsometry.coe_symm]
        rw [RiemannianIsometry.coe_toDiffeomorph] at hcomp
        exact hcomp.symm
      dsimp only [W, JY, K, VectorField.mpullback]
      have hpa := SmoothAlmostComplexStructure.pullback_apply Φ.toDiffeomorph J y
        (v₀ : TangentSpace (𝓡 (2 * m)) y)
      rw [hY_at]
      exact hpa.symm
    have hW_diff (y : EuclideanSpace ℝ (Fin (2 * m))) : DifferentiableAt ℝ W y :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
        (hW_cmd.mdifferentiableAt (x := y) (by simp))
    have hfderiv_zero (y u : EuclideanSpace ℝ (Fin (2 * m))) : fderiv ℝ W y u = 0 := by
      have hcast := leviCivitaConnection_eq_fderiv_model_space
        (F := EuclideanSpace ℝ (Fin (2 * m))) (hW_diff y) u
      have hu_eq : (tangentSpaceCastModel (𝓡 (2 * m)) y).symm u =
          (u : TangentSpace (𝓡 (2 * m)) y) := rfl
      have hnablaV : leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) V
          (Φ.symm (Φ y)) (mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))) = 0 := by
        have hV_diff : DifferentiableAt ℝ V (Φ.symm (Φ y)) := differentiableAt_const v₀
        have hcv := leviCivitaConnection_eq_fderiv_model_space
          (F := EuclideanSpace ℝ (Fin (2 * m))) hV_diff
          (mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)))
        have hfd : fderiv ℝ V (Φ.symm (Φ y)) (mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))) = 0 := by
          have hV_eq : (V : EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m))) =
              fun _ ↦ v₀ := rfl
          rw [hV_eq]
          exact congrArg (fun f : EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ]
              EuclideanSpace ℝ (Fin (2 * m)) ↦ f _)
            (hasFDerivAt_const v₀ (Φ.symm (Φ y))).fderiv
        exact (tangentSpaceCastModel (𝓡 (2 * m)) (Φ.symm (Φ y))).injective
          (hcv.trans (hfd.trans (map_zero _).symm))
      have hnablaY : leviCivitaConnection I M Y (Φ y)
          (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)) = 0 := by
        have hnat := Φ.symm.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (hV_cmd.mdifferentiableAt (x := Φ.symm (Φ y)) (by simp))
          (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))
        change mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)
            (leviCivitaConnection I M Y (Φ y)
              (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))) =
          leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) V (Φ.symm (Φ y))
            (mfderiv I (𝓡 (2 * m)) Φ.symm (Φ y)
              (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))) at hnat
        rw [hnablaV] at hnat
        apply Φ.symm.isLocalRiemannianIsometry.mfderiv_injective (Φ y)
        exact hnat.trans (map_zero _).symm
      have hnablaJY : leviCivitaConnection I M JY (Φ y)
          (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)) = 0 := by
        have hhom := hJ.leviCivita_hom_eq_zero (Φ y)
          (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)) (Y (Φ y))
        rw [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M)
          (J.toEndomorphism.contMDiff.mdifferentiableAt (x := Φ y) (by simp))
          (hY_cmd.mdifferentiableAt (x := Φ y) (by simp))
          (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))] at hhom
        have heq := sub_eq_zero.mp hhom
        change leviCivitaConnection I M JY (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)) =
          (J.toEndomorphism (Φ y)) (leviCivitaConnection I M Y (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y))) at heq
        rw [heq, hnablaY, map_zero]
      have hnablaW : leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) W y u =
          0 := by
        have hnat := Φ.isLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback
          (hJY_cmd.mdifferentiableAt (x := Φ y) (by simp)) (u : TangentSpace (𝓡 (2 * m)) y)
        change mfderiv (𝓡 (2 * m)) I Φ y
            (leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) W y u) =
          leviCivitaConnection I M JY (Φ y)
            (mfderiv (𝓡 (2 * m)) I Φ y (u : TangentSpace (𝓡 (2 * m)) y)) at hnat
        rw [hnablaJY] at hnat
        apply Φ.isLocalRiemannianIsometry.mfderiv_injective y
        exact hnat.trans (map_zero _).symm
      rw [← hcast, hu_eq, hnablaW, map_zero]
    have hconst : W x = W 0 := is_const_of_fderiv_eq_zero (fun y ↦ hW_diff y)
      (fun y ↦ ContinuousLinearMap.ext (fun u ↦ hfderiv_zero y u)) x 0
    rw [← hW_eq x, ← hW_eq 0, hconst]
  let J₀ : TauCeti.AlmostComplexStructure (EuclideanSpace ℝ (Fin (2 * m))) :=
    K.almostComplexStructureAt 0
  have hnorm_ts (w : TangentSpace (𝓡 (2 * m)) (0 : EuclideanSpace ℝ (Fin (2 * m)))) :
      ‖w‖ = ‖NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin (2 * m))) w‖ := by
    rw [norm_eq_sqrt_real_inner,
      inner_tangentSpace_vectorSpace (x := (0 : EuclideanSpace ℝ (Fin (2 * m)))),
      ← norm_eq_sqrt_real_inner]
  have hJ₀_norm (v : EuclideanSpace ℝ (Fin (2 * m))) : ‖J₀ v‖ = ‖v‖ := by
    let x₀ : EuclideanSpace ℝ (Fin (2 * m)) := 0
    let w : TangentSpace (𝓡 (2 * m)) x₀ := (NormedSpace.fromTangentSpace x₀).symm v
    have hw_eq : NormedSpace.fromTangentSpace x₀ w = v :=
      (NormedSpace.fromTangentSpace x₀).apply_symm_apply v
    have h0 : J₀ v = NormedSpace.fromTangentSpace x₀ (K x₀ w) :=
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply K x₀ w
    have h1 : mfderiv (𝓡 (2 * m)) I Φ x₀ (K x₀ w) = J (Φ x₀) (mfderiv (𝓡 (2 * m)) I Φ x₀ w) :=
      SmoothAlmostComplexStructure.mfderiv_pullback_apply Φ.toDiffeomorph J x₀ w
    have h2 : ‖K x₀ w‖ = ‖mfderiv (𝓡 (2 * m)) I Φ x₀ (K x₀ w)‖ :=
      (Φ.norm_mfderiv x₀ (K x₀ w)).symm
    have h3 : ‖mfderiv (𝓡 (2 * m)) I Φ x₀ w‖ = ‖w‖ := Φ.norm_mfderiv x₀ w
    calc
      ‖J₀ v‖ = ‖NormedSpace.fromTangentSpace x₀ (K x₀ w)‖ := by rw [h0]
      _ = ‖K x₀ w‖ := (hnorm_ts (K x₀ w)).symm
      _ = ‖mfderiv (𝓡 (2 * m)) I Φ x₀ (K x₀ w)‖ := h2
      _ = ‖J (Φ x₀) (mfderiv (𝓡 (2 * m)) I Φ x₀ w)‖ := by rw [h1]
      _ = ‖mfderiv (𝓡 (2 * m)) I Φ x₀ w‖ :=
        hJ.isRiemannianHermitian.norm_apply (Φ x₀) (mfderiv (𝓡 (2 * m)) I Φ x₀ w)
      _ = ‖w‖ := h3
      _ = ‖v‖ := by rw [hnorm_ts w, hw_eq]
  obtain ⟨b, hb⟩ := TauCeti.AlmostComplexStructure.exists_adapted_orthonormalBasis
    J₀ hJ₀_norm m (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * m))
  let e := EuclideanSpace.basisFun (Fin (2 * m)) ℝ
  let A : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    e.repr.trans b.repr.symm
  have hA_single (i : Fin (2 * m)) : A (EuclideanSpace.single i 1) = b i := by
    change b.repr.symm (e.repr (EuclideanSpace.single i 1)) = b i
    have hei : EuclideanSpace.single i (1 : ℝ) = e i := by
      ext j
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hei, e.repr_self, OrthonormalBasis.repr_symm_single]
  let ts0 := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin (2 * m)))
  let lhsLM : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    A.toLinearEquiv.toLinearMap.comp
      (ts0.toLinearEquiv.toLinearMap.comp
        ((((stdKahlerJ m).toEndomorphism (0 : EuclideanSpace ℝ (Fin (2 * m)))).toLinearMap).comp
          ts0.symm.toLinearEquiv.toLinearMap))
  let rhsLM : EuclideanSpace ℝ (Fin (2 * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    J₀.toLinearMap.comp A.toLinearEquiv.toLinearMap
  have hLM_eq : lhsLM = rhsLM := by
    apply e.toBasis.ext
    intro i
    change A (stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m))) (e i)) = J₀ (A (e i))
    have hei : e i = EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hei]
    rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
    · have hkm : k < m := by omega
      have hi1 : i = ⟨2 * k, by omega⟩ := Fin.ext hk
      have hstep := stdKahlerJ_single_even m (0 : EuclideanSpace ℝ (Fin (2 * m))) ⟨k, hkm⟩
      have hbk : b ⟨2 * k + 1, by omega⟩ = J₀ (b ⟨2 * k, by omega⟩) := hb ⟨k, hkm⟩
      rw [hi1, hstep, hA_single, hA_single]
      exact hbk
    · have hkm : k < m := by omega
      have hi2 : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
      have hstep := stdKahlerJ_single_even m (0 : EuclideanSpace ℝ (Fin (2 * m))) ⟨k, hkm⟩
      have hsq : stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m)))
          (stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m)))
            (EuclideanSpace.single ⟨2 * k, by omega⟩ 1)) =
          -(EuclideanSpace.single ⟨2 * k, by omega⟩ 1) :=
        (stdKahlerJ m).apply_apply (0 : EuclideanSpace ℝ (Fin (2 * m))) _
      have hneg : stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m)))
          (EuclideanSpace.single ⟨2 * k + 1, by omega⟩ 1) =
          -(EuclideanSpace.single ⟨2 * k, by omega⟩ 1) :=
        (congrArg (stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m)))) hstep).symm.trans hsq
      have hbk : b ⟨2 * k + 1, by omega⟩ = J₀ (b ⟨2 * k, by omega⟩) := hb ⟨k, hkm⟩
      rw [hi2, hneg, map_neg, hA_single, hA_single, hbk, J₀.apply_apply]
  have hA_intertwine (v : EuclideanSpace ℝ (Fin (2 * m))) :
      A (stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m))) v) = J₀ (A v) :=
    LinearMap.congr_fun hLM_eq v
  refine ⟨A, fun x v ↦ ?_⟩
  let f := A.toAffineIsometryEquiv.toRiemannianIsometry
  let Φ' := f.trans Φ
  have hf_eq (z : EuclideanSpace ℝ (Fin (2 * m))) : f z = A z := by
    change A.toAffineIsometryEquiv.toRiemannianIsometry z = A z
    rw [AffineIsometryEquiv.coe_toRiemannianIsometry]
    rfl
  have hΦ'_fn : (Φ' : EuclideanSpace ℝ (Fin (2 * m)) → M) = Φ ∘ f :=
    funext fun z ↦ RiemannianIsometry.trans_apply f Φ z
  have hcomp_apply (w : TangentSpace (𝓡 (2 * m)) x) :
      mfderiv (𝓡 (2 * m)) I (Φ ∘ f) x w =
        mfderiv (𝓡 (2 * m)) I Φ (f x) (mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) f x w) :=
    mfderiv_comp_apply x (Φ.mdifferentiableAt (f x)) (f.mdifferentiableAt x) w
  have hmfdA (w : TangentSpace (𝓡 (2 * m)) x) :
      mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) f x w =
        (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w) : TangentSpace (𝓡 (2 * m)) (f x)) := by
    have hf_fn : (f : EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m))) =
        (A.toContinuousLinearEquiv.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m))) :=
      funext hf_eq
    have hmf : mfderiv (𝓡 (2 * m)) (𝓡 (2 * m))
        (A.toContinuousLinearEquiv.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m))) x w =
        A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w) := by
      rw [mfderiv_eq_fderiv]
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (A x)).symm
        (fderiv ℝ (A.toContinuousLinearEquiv.toContinuousLinearMap) x
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w)) =
        A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w)
      rw [ContinuousLinearMap.fderiv]
      rfl
    have hcongr : mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) f x w =
        mfderiv (𝓡 (2 * m)) (𝓡 (2 * m))
          (A.toContinuousLinearEquiv.toContinuousLinearMap :
            EuclideanSpace ℝ (Fin (2 * m)) → EuclideanSpace ℝ (Fin (2 * m))) x w := by
      rw [hf_fn]
    exact hcongr.trans hmf
  have hstd0 : stdKahlerJ m x v = stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m))) v :=
    (stdKahlerJ_apply m x v).trans (stdKahlerJ_apply m (0 : EuclideanSpace ℝ (Fin (2 * m))) v).symm
  change mfderiv (𝓡 (2 * m)) I (Φ' : EuclideanSpace ℝ (Fin (2 * m)) → M) x (stdKahlerJ m x v) =
    J (Φ' x) (mfderiv (𝓡 (2 * m)) I (Φ' : EuclideanSpace ℝ (Fin (2 * m)) → M) x v)
  rw [hΦ'_fn, hcomp_apply, hcomp_apply, hmfdA, hmfdA]
  have hKx : J₀ (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) =
      K (f x) (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) :=
    (SmoothAlmostComplexStructure.almostComplexStructureAt_apply K
      (0 : EuclideanSpace ℝ (Fin (2 * m))) _).trans
      (hK_const (f x) (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v))).symm
  have hinter : A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (stdKahlerJ m x v)) =
      J₀ (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) := by
    have hstd' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (stdKahlerJ m x v)) =
        stdKahlerJ m (0 : EuclideanSpace ℝ (Fin (2 * m))) v := hstd0
    rw [hstd']
    exact hA_intertwine v
  change mfderiv (𝓡 (2 * m)) I Φ (f x)
      (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (stdKahlerJ m x v))) =
    J (Φ (f x)) (mfderiv (𝓡 (2 * m)) I Φ (f x)
      (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)))
  rw [hinter, hKx]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply Φ.toDiffeomorph J (f x)
    (A (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v))

end Helpers

section Constancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A differentiable real-valued function with identically vanishing gradient on a preconnected
manifold is constant (`IsTrivialPotential`). -/
theorem isTrivialPotential_of_mgradient_eq_zero [PreconnectedSpace M]
    {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hzero : ∀ x : M, mgradient I f x = 0) :
    IsTrivialPotential f := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine fun x y ↦ hf.apply_eq_of_mfderiv_eq_zero (fun z ↦ ?_) x y
  ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) (mgradient_eq_zero_iff.mp (hzero z))

end Constancy

section MainResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Case (I) and Corollary 1.3 (`main.tex:168`, `main.tex:499-501`) -/

omit [T2Space M] in
/-- On a connected Riemannian manifold of dimension at least `2`, any solution to Eq. (1.3)
(`main.tex:198-201`) with `β = 0` has constant potential `F`. -/
theorem isTrivialPotential_of_beta_eq_zero (hdim : 2 ≤ Module.finrank ℝ E) [ConnectedSpace M]
    {μ : ℝ} {F phi : M → ℝ} (h : IsGradientEinsteinTypeAlphaZero I 0 μ F phi) :
    IsTrivialPotential F := by
  rcases h with ⟨hne, hF, -, heq⟩
  have hμ : μ ≠ 0 := fun h0 ↦ hne (by subst h0; rfl)
  have hgrad0 : ∀ x : M, mgradient I F x = 0 := fun x ↦ by
    by_contra hg
    let L : TangentSpace I x →ₗ[ℝ] ℝ := (innerSL ℝ (mgradient I F x)).toLinearMap
    have hdim_tx : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
      rwa [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    obtain ⟨w, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < finrank ℝ L.ker)
    have hmv_w : mvfderiv I F x (w : TangentSpace I x) = 0 := by
      rw [← inner_mgradient]; exact LinearMap.mem_ker.mp w.2
    have heqw := heq x w w
    rw [zero_mul, zero_add, hmv_w, mul_zero, mul_zero] at heqw
    have hphi_x : phi x = 0 :=
      (mul_eq_zero.mp heqw.symm).resolve_right
        (inner_self_ne_zero.mpr (Subtype.coe_ne_coe.mpr hw_ne))
    have heqg := heq x (mgradient I F x) (mgradient I F x)
    rw [zero_mul, zero_add, hphi_x, zero_mul, mvfderiv_apply_mgradient] at heqg
    have hinner_g : inner ℝ (mgradient I F x) (mgradient I F x) ≠ 0 := inner_self_ne_zero.mpr hg
    exact absurd heqg (mul_ne_zero hμ (mul_ne_zero hinner_g hinner_g))
  exact isTrivialPotential_of_mgradient_eq_zero I (hF.mdifferentiable (by simp)) hgrad0

omit [T2Space M] in
/-- Companion to `isTrivialPotential_of_beta_eq_zero`: when `α = β = 0` in dimension `≥ 2`, the
multiplier `φ` vanishes identically as well. -/
theorem phi_eq_zero_of_beta_eq_zero (hdim : 2 ≤ Module.finrank ℝ E) [ConnectedSpace M]
    {μ : ℝ} {F phi : M → ℝ} (h : IsGradientEinsteinTypeAlphaZero I 0 μ F phi) (x : M) :
    phi x = 0 := by
  have hF_const : F = fun _ ↦ F x :=
    funext fun y ↦ isTrivialPotential_of_beta_eq_zero I hdim h y x
  have hdim_tx : 0 < Module.finrank ℝ (TangentSpace I x) := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]; omega
  have : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos hdim_tx
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I x)
  have heqw := h.2.2.2 x w w
  rw [zero_mul, zero_add, hF_const, mvfderiv_const, zero_apply, mul_zero, mul_zero] at heqw
  exact (mul_eq_zero.mp heqw.symm).resolve_right (inner_self_ne_zero.mpr hw)

/-- **Theorem 1.1(I)** (`main.tex:168`): if `α = β = 0` on a `2m`-dimensional (`m > 1`) connected
manifold, there is no non-trivial gradient Einstein-type potential `F`. -/
theorem theorem_main_part_I {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    [ConnectedSpace M] {μ ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 0 μ ρ F lam) :
    ¬ IsNontrivialPotential F := by
  rw [← not_isTrivialPotential_iff, not_not]
  exact isTrivialPotential_of_beta_eq_zero I (by omega) h.toAlphaZero

/-- **Corollary 1.3** (`main.tex:499-501`): any `n`-dimensional (`n ≥ 3`) connected gradient
Einstein-type manifold with `α = β = 0` has trivial potential `F`. -/
theorem corollary_alpha_beta_zero (hdim : 3 ≤ Module.finrank ℝ E) [ConnectedSpace M]
    {μ ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 0 μ ρ F lam) :
    IsTrivialPotential F :=
  isTrivialPotential_of_beta_eq_zero I (by omega) h.toAlphaZero

/-! ### 2. Constant weighted function and Case (II) (`main.tex:171-175`) -/

/-- On a `2m`-dimensional (`m > 1`) connected Kähler manifold satisfying Eq. (1.7)
(`main.tex:238-241`, `∇∇F = φ g + c ∇F ⊗ ∇F`), the weighted function `φ exp(-c F)` is constant.
-/
theorem exists_const_phi_mul_exp_neg_mul {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [ConnectedSpace M] {c : ℝ} {F phi : M → ℝ}
    (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi) :
    ∃ k₀ : ℝ, ∀ x : M, phi x * Real.exp (-c * F x) = k₀ := by
  let g : M → ℝ := fun x ↦ phi x * Real.exp (-c * F x)
  have hF_md : MDifferentiable I 𝓘(ℝ) F := h.1.mdifferentiable (by simp)
  have hphi_md : MDifferentiable I 𝓘(ℝ) phi := h.2.1.mdifferentiable (by simp)
  have hw_md : MDifferentiable I 𝓘(ℝ) (fun x ↦ Real.exp (-c * F x)) :=
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul h.1)).mdifferentiable (by simp)
  have hgrad0 : ∀ x : M, mgradient I g x = 0 := fun x ↦ by
    have hmul : mgradient I g x = phi x • mgradient I (fun y ↦ Real.exp (-c * F y)) x +
        Real.exp (-c * F x) • mgradient I phi x := congrFun (mgradient_mul hphi_md hw_md) x
    have hexp : mgradient I (fun y ↦ Real.exp (-c * F y)) x =
        (-c * Real.exp (-c * F x)) • mgradient I F x := by
      have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * F x)) (F x) := by
        simpa [mul_comm, one_mul] using ((hasDerivAt_id (F x)).const_mul (-c)).exp
      exact mgradient_comp_hasDerivAt hd (hF_md x)
    rw [hmul, hexp, kahler_mgradient_phi_eq I hm hdim hJ h x]
    module
  have htriv : IsTrivialPotential g :=
    isTrivialPotential_of_mgradient_eq_zero I (hphi_md.mul hw_md) hgrad0
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  exact ⟨g x₀, fun x ↦ htriv x x₀⟩

/-- **Theorem 1.1(II) (sharp repair)** (`main.tex:171-175`): when `α = 0`, `μ = 0`, and `F` is
non-trivial, either `(A)` `M` splits isometrically as `ℝ × N` with `F(Φ(r, y)) = a r + b`
(`0 < a`), or `(B)` `M` is Kähler-isometric to `(ℝ^{2m}, stdKahlerJ m) ≅ ℂ^m` with
`F(Φ(x)) = a ‖x‖² + b` (`a ≠ 0`). -/
theorem classification_mu_eq_zero {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure) [I.Boundaryless]
    [ConnectedSpace M] (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {β ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 β 0 ρ F lam)
    (hnc : IsNontrivialPotential F) :
    (∃ (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * m - 1))) N) (_ : T2Space N)
        (_ : ConnectedSpace N) (_ : IsManifold (𝓡 (2 * m - 1)) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 (2 * m - 1)) ∞ (EuclideanSpace ℝ (Fin (2 * m - 1)))
          (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (2 * m - 1))) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 (2 * m - 1)) N y) ∧
        ∃ a b : ℝ, 0 < a ∧ ∀ (r : ℝ) (y : N), F (Φ (r, y)) = a * r + b) ∨
      (∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
        (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
          mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
            J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
        ∃ (a b : ℝ), a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
          F (Φ x) = a * ‖x‖ ^ 2 + b) := by
  have hβ : β ≠ 0 := fun h0 ↦ h.1 (by subst h0; rfl)
  let phi : M → ℝ := fun x ↦ (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) / β
  have hnorm : IsNormalizedGradientEinsteinTypeAlphaZero I 0 F phi := by
    simpa [phi] using h.toAlphaZero.toNormalized I hβ
  obtain ⟨k₀, hk₀⟩ := exists_const_phi_mul_exp_neg_mul I hm hdim hJ hnorm
  have hphi_eq : ∀ x : M, phi x = k₀ := fun x ↦ by simpa using hk₀ x
  have hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I F x u v = k₀ * inner ℝ u v := by
    intro x u v; simpa [hphi_eq x] using hnorm.2.2 x u v
  rcases eq_or_ne k₀ 0 with rfl | hk_ne
  · left
    have hhess0 : ∀ (x : M) (u v : TangentSpace I x), hessian I F x u v = 0 := fun x u v ↦ by
      simpa using hhess x u v
    obtain ⟨N, _, _, _, _, _, _, _, Φ, hcompN, a, b, ha_ne, haff⟩ :=
      isometric_splitting_of_hessian_eq_zero (by omega : finrank ℝ E = (2 * m - 1) + 1)
        hcomp h.2.1 hnc hhess0
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance,
        (negRealIsom.prodCongr (RiemannianIsometry.refl _ N)).trans Φ,
        hcompN, -a, b, neg_pos.mpr ha_neg, fun r y ↦ ?_⟩
      rw [RiemannianIsometry.trans_apply, RiemannianIsometry.prodCongr_apply,
        RiemannianIsometry.refl_apply, negRealIsom_apply, haff (-r) y]; ring
    · exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, Φ, hcompN, a, b, ha_pos, haff⟩
  · right
    obtain ⟨Φ₀, hΦ₀⟩ := exists_riemannianIsometry_of_hessian_eq_smul_inner hcomp h.2.1 hk_ne hhess
    let L := euclideanCongr hdim.symm
    let Φ₁ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M :=
      L.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ₀
    obtain ⟨A, hA⟩ := exists_kahlerIsometry_euclideanSpace hJ Φ₁
    refine ⟨A.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ₁, hA, k₀ / 2, F (Φ₀ 0),
      div_ne_zero hk_ne two_ne_zero, fun x ↦ ?_⟩
    rw [RiemannianIsometry.trans_apply, AffineIsometryEquiv.coe_toRiemannianIsometry]
    change F (Φ₁ (A x)) = _
    dsimp only [Φ₁]
    rw [RiemannianIsometry.trans_apply, AffineIsometryEquiv.coe_toRiemannianIsometry]
    change F (Φ₀ (L (A x))) = _
    rw [hΦ₀ (L (A x)), L.norm_map (A x), A.norm_map x]
    ring

/-- Under the hypotheses of `classification_mu_eq_zero`, if `ρ R + λ` is nonzero at some point,
Case `(B)` (global Kähler Euclidean isometry with quadratic potential) holds directly. -/
theorem classification_mu_eq_zero_of_exists_ne_zero {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β 0 ρ F lam) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, ρ * (leviCivitaConnection I M).scalarCurvature x + lam x ≠ 0) :
    ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
      (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
        mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
          J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
      ∃ (a b : ℝ), a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
        F (Φ x) = a * ‖x‖ ^ 2 + b := by
  rcases classification_mu_eq_zero I hm hdim hJ hcomp h hnc with hA | hB
  · exfalso
    obtain ⟨N, _, _, _, _, _, _, _, Φ, -, a, b, -, haff⟩ := hA
    obtain ⟨x₀, hx₀⟩ := hne
    have hdim_tx : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
      rw [(tangentSpaceCastModel I x₀).toLinearEquiv.finrank_eq, hdim]; omega
    have : Nontrivial (TangentSpace I x₀) := Module.nontrivial_of_finrank_pos hdim_tx
    obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I x₀)
    let _ : IsManifold (𝓡 (2 * m - 1)) 2 N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 (2 * m - 1)) 1 (EuclideanSpace ℝ (Fin (2 * m - 1)))
        (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have h0 : hessian I F x₀ u u = 0 :=
      hessian_eq_zero_of_prod_isometry_affine Φ (h.2.1.of_le (by simp)) haff x₀ u u
    have heq := h.2.2.2 x₀ u u
    rw [zero_mul, zero_add, h0, mul_zero, zero_add, mul_zero] at heq
    exact hx₀ ((mul_eq_zero.mp heq.symm).resolve_right (inner_self_ne_zero.mpr hu))
  · exact hB

/-! ### 3. Repaired Cases (III) and (IV) (`main.tex:177-191`) -/

private lemma beta_mu_ne_zero_auxiliary {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) (hβ : β ≠ 0) (hμ : μ ≠ 0)
    (hnc : IsNontrivialPotential F) :
    let c := -μ / β
    let phi := fun x : M ↦ (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) / β
    ∃ (k₀ : ℝ), (∀ x : M, phi x * Real.exp (-c * F x) = k₀) ∧ 0 < -c * k₀ ∧
      ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
        (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
          mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
            J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
        ∃ (u₀ : ℝ), 0 < u₀ ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
          Real.exp (-c * F (Φ x)) = u₀ + ((-c * k₀) / 2) * ‖x‖ ^ 2 := by
  let c : ℝ := -μ / β
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hμ) hβ
  let phi : M → ℝ := fun x ↦ (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) / β
  have hnorm : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi :=
    h.toAlphaZero.toNormalized I hβ
  obtain ⟨k₀, hk₀⟩ := exists_const_phi_mul_exp_neg_mul I hm hdim hJ hnorm
  obtain ⟨hcl, hΔw⟩ := isClosedConformalGradient_exp_neg_mul I hnorm
  let u : M → ℝ := fun x ↦ Real.exp (-c * F x)
  have hu_nc : ∃ x y : M, u x ≠ u y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨x, y, fun heq ↦ hxy (mul_left_cancel₀ (neg_ne_zero.mpr hc) (Real.exp_injective heq))⟩
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by rw [hdim]; exact Nat.cast_ne_zero.mpr (by omega)
  have hu_hess : ∀ (x : M) (a b : TangentSpace I x),
      hessian I u x a b = (-c * k₀) * inner ℝ a b := fun x a b ↦ by
    have hh := hcl.hessian_eq x a b
    have hdiv : laplaceBeltrami I u x / (Module.finrank ℝ E : ℝ) = -c * k₀ := by
      change laplaceBeltrami I (fun y ↦ Real.exp (-c * F y)) x / (Module.finrank ℝ E : ℝ) = _
      rw [hΔw x]
      have hmul : -(Module.finrank ℝ E : ℝ) * c * phi x * Real.exp (-c * F x) =
          (Module.finrank ℝ E : ℝ) * (-c * (phi x * Real.exp (-c * F x))) := by ring
      rw [hmul, hk₀ x, mul_div_cancel_left₀ _ hd_ne]
    rwa [hdiv] at hh
  obtain ⟨hkpos, Φ₀, hu₀, hΦ₀⟩ := exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos
    hcomp hcl.contMDiff (fun x ↦ Real.exp_pos _) hu_nc hu_hess
  let L := euclideanCongr hdim.symm
  let Φ₁ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M :=
    L.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ₀
  obtain ⟨A, hA⟩ := exists_kahlerIsometry_euclideanSpace hJ Φ₁
  refine ⟨k₀, hk₀, hkpos, A.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ₁, hA, u (Φ₀ 0),
    hu₀, fun x ↦ ?_⟩
  rw [RiemannianIsometry.trans_apply, AffineIsometryEquiv.coe_toRiemannianIsometry]
  change u (Φ₁ (A x)) = _
  dsimp only [Φ₁]
  rw [RiemannianIsometry.trans_apply, AffineIsometryEquiv.coe_toRiemannianIsometry]
  change u (Φ₀ (L (A x))) = _
  dsimp only [u]
  rw [hΦ₀ (L (A x)), L.norm_map (A x), A.norm_map x]

/-- **Unified classification for `β ≠ 0` and `μ ≠ 0`**: `(M, g, J)` is globally Kähler-isometric
to `(ℝ^{2m}, stdKahlerJ m) ≅ ℂ^m` with `F(Φ(x)) = -(1 / c) log(u₀ + (k / 2) ‖x‖²)`
(`u₀ > 0`, `k > 0`, `c = -μ / β`). -/
theorem classification_beta_mu_ne_zero {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure) [I.Boundaryless]
    [ConnectedSpace M] (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {β μ ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 β μ ρ F lam)
    (hβ : β ≠ 0) (hμ : μ ≠ 0) (hnc : IsNontrivialPotential F) :
    let c := -μ / β
    ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
      (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
        mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
          J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
      ∃ (u₀ k : ℝ), 0 < u₀ ∧ 0 < k ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
        F (Φ x) = -(1 / c) * Real.log (u₀ + (k / 2) * ‖x‖ ^ 2) := by
  intro c
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hμ) hβ
  obtain ⟨k₀, -, hkpos, Φ, hΦJ, u₀, hu₀, hΦ⟩ :=
    beta_mu_ne_zero_auxiliary I hm hdim hJ hcomp h hβ hμ hnc
  refine ⟨Φ, hΦJ, u₀, -c * k₀, hu₀, hkpos, fun x ↦ ?_⟩
  have hlog := congrArg Real.log (hΦ x); rw [Real.log_exp] at hlog
  have hmul := congrArg (-(1 / c) * ·) hlog
  have hid : -(1 / c) * (-c * F (Φ x)) = F (Φ x) := by field_simp [hc]
  rwa [hid] at hmul

/-- **Theorem 1.1(IV) (same-sign Maeta form)** (`main.tex:180-191`): when `β * μ > 0`,
`(M, g, J)` is Kähler-isometric to `(ℝ^{2m}, stdKahlerJ m) ≅ ℂ^m` with
`F(Φ(x)) = -(1 / c) log(c (-(a / 2) ‖x‖² - c₁))` with `a > 0`, `c₁ > 0` (`c = -μ / β < 0`). -/
theorem classification_same_sign_maeta_form {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) (hsign : 0 < β * μ)
    (hnc : IsNontrivialPotential F) :
    let c := -μ / β
    ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
      (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
        mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
          J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
      ∃ (a c₁ : ℝ), 0 < a ∧ 0 < c₁ ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
        F (Φ x) = -(1 / c) * Real.log (c * (-(a / 2) * ‖x‖ ^ 2 - c₁)) := by
  intro c
  have hβ : β ≠ 0 := left_ne_zero_of_mul hsign.ne'
  have hμ : μ ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have hnegc : 0 < -c := by
    dsimp only [c]; rw [neg_div, neg_neg]
    rcases mul_pos_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [div_pos h2 h1, div_pos_of_neg_of_neg h2 h1]
  obtain ⟨Φ, hΦJ, u₀, k, hu₀, hk, hΦ⟩ :=
    classification_beta_mu_ne_zero I hm hdim hJ hcomp h hβ hμ hnc
  refine ⟨Φ, hΦJ, k / (-c), u₀ / (-c), div_pos hk hnegc, div_pos hu₀ hnegc, fun x ↦ ?_⟩
  rw [hΦ x, show u₀ + (k / 2) * ‖x‖ ^ 2 = c * (-(k / (-c) / 2) * ‖x‖ ^ 2 - u₀ / (-c)) from by
    have hc_ne : c ≠ 0 := neg_ne_zero.mp hnegc.ne'; field_simp [hc_ne]; ring]

/-- **Repaired Case (III) (opposite-sign form)** (`main.tex:177`): when `β * μ < 0`,
`(M, g, J)` is Kähler-isometric to `(ℝ^{2m}, stdKahlerJ m) ≅ ℂ^m` with
`F(Φ(x)) = -(1 / c) log(c ((a / 2) ‖x‖² + c₁))` with `a > 0`, `c₁ > 0` (`c = -μ / β > 0`). -/
theorem classification_opposite_sign_form {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) (hsign : β * μ < 0)
    (hnc : IsNontrivialPotential F) :
    let c := -μ / β
    ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
      (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
        mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
          J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
      ∃ (a c₁ : ℝ), 0 < a ∧ 0 < c₁ ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
        F (Φ x) = -(1 / c) * Real.log (c * ((a / 2) * ‖x‖ ^ 2 + c₁)) := by
  intro c
  have hβ : β ≠ 0 := left_ne_zero_of_mul hsign.ne
  have hμ : μ ≠ 0 := right_ne_zero_of_mul hsign.ne
  have hc_pos : 0 < c := by
    dsimp only [c]; rcases mul_neg_iff.mp hsign with ⟨hβp, hμn⟩ | ⟨hβn, hμp⟩
    exacts [div_pos (neg_pos.mpr hμn) hβp, div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hμp) hβn]
  obtain ⟨Φ, hΦJ, u₀, k, hu₀, hk, hΦ⟩ :=
    classification_beta_mu_ne_zero I hm hdim hJ hcomp h hβ hμ hnc
  refine ⟨Φ, hΦJ, k / c, u₀ / c, div_pos hk hc_pos, div_pos hu₀ hc_pos, fun x ↦ ?_⟩
  rw [hΦ x, show u₀ + (k / 2) * ‖x‖ ^ 2 = c * ((k / c / 2) * ‖x‖ ^ 2 + u₀ / c) from by
    field_simp [hc_pos.ne']; ring]

/-! ### 4. Unified Theorem 1.1 and Compact Triviality -/

/-- **Theorem 1.1 (unified sharp classification)** (`main.tex:164-193`): any `2m`-dimensional
(`m > 1`) non-trivial, complete, connected, boundaryless gradient Einstein-type Kähler manifold
with `α = 0` has `β ≠ 0`, and either `μ = 0` (`ℝ × N` splitting or quadratic potential on
Kähler `(ℝ^{2m}, stdKahlerJ m)`) or `μ ≠ 0` (logarithmic potential on Kähler
`(ℝ^{2m}, stdKahlerJ m)`). -/
theorem theorem_main {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure) [I.Boundaryless]
    [ConnectedSpace M] (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {β μ ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 β μ ρ F lam)
    (hnc : IsNontrivialPotential F) :
    β ≠ 0 ∧ ((μ = 0 ∧ ((∃ (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * m - 1))) N) (_ : T2Space N)
        (_ : ConnectedSpace N) (_ : IsManifold (𝓡 (2 * m - 1)) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 (2 * m - 1)) ∞ (EuclideanSpace ℝ (Fin (2 * m - 1)))
          (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (2 * m - 1))) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 (2 * m - 1)) N y) ∧
        ∃ a b : ℝ, 0 < a ∧ ∀ (r : ℝ) (y : N), F (Φ (r, y)) = a * r + b) ∨
      (∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
        (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
          mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
            J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
        ∃ (a b : ℝ), a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
          F (Φ x) = a * ‖x‖ ^ 2 + b))) ∨
      (μ ≠ 0 ∧ let c := -μ / β
        ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
          (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
            mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
              J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
          ∃ (u₀ k : ℝ), 0 < u₀ ∧ 0 < k ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
            F (Φ x) = -(1 / c) * Real.log (u₀ + (k / 2) * ‖x‖ ^ 2))) := by
  have hβ : β ≠ 0 := fun h0 ↦ theorem_main_part_I I hm hdim (h0 ▸ h) hnc
  refine ⟨hβ, ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact Or.inl ⟨rfl, classification_mu_eq_zero I hm hdim hJ hcomp h hnc⟩
  · exact Or.inr ⟨hμ, classification_beta_mu_ne_zero I hm hdim hJ hcomp h hβ hμ hnc⟩

/-- **Compact triviality** (`main.tex:399`): every compact, connected, boundaryless, geodesically
complete `2m`-dimensional (`m > 1`) gradient Einstein-type Kähler manifold with `α = 0` has
trivial (constant) potential `F`. -/
theorem isTrivialPotential_of_compactSpace {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M] [CompactSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) :
    IsTrivialPotential F := by
  by_contra hnt
  have hmain := theorem_main I hm hdim hJ hcomp h ((not_isTrivialPotential_iff F).mp hnt)
  have not_compact_euc
      (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M) : False := by
    have : CompactSpace (EuclideanSpace ℝ (Fin (2 * m))) :=
      Φ.toDiffeomorph.toHomeomorph.symm.compactSpace
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * m))) :=
      nontrivial_iff.mpr ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h0 ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m)) ↦ v ⟨0, by omega⟩) h0⟩
    exact not_compactSpace_iff.mpr
      (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin (2 * m)))) ‹_›
  rcases hmain.2 with ⟨_, ⟨N, _, _, _, _, _, _, _, Φ, _⟩ | ⟨Φ, _⟩⟩ | ⟨_, Φ, _⟩
  · have : CompactSpace (ℝ × N) := Φ.toDiffeomorph.toHomeomorph.symm.compactSpace
    exact not_compactSpace_iff.mpr (Prod.noncompactSpace_iff.mpr
      (Or.inl ⟨NormedSpace.noncompactSpace ℝ ℝ, inferInstance⟩)) ‹_›
  · exact not_compact_euc Φ
  · exact not_compact_euc Φ

/-! ### 5. Corollary 1.4 (`main.tex:506-520`): Rotational Symmetry of Solitons -/

private lemma isRotationallySymmetricPotential_of_mu_eq_zero {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {β ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β 0 ρ F lam) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, ρ * (leviCivitaConnection I M).scalarCurvature x + lam x ≠ 0) :
    IsRotationallySymmetricPotential I F := by
  obtain ⟨Φ, -, a, b, -, hΦ⟩ :=
    classification_mu_eq_zero_of_exists_ne_zero I hm hdim hJ hcomp h hnc hne
  exact isRotationallySymmetricPotential_of_dim_eq hdim (fun r ↦ a * r ^ 2 + b) Φ hΦ

/-- **Corollary 1.4(1)**: non-trivial complete gradient Yamabe solitons (`R ≠ -λ` somewhere)
are rotationally symmetric. -/
theorem isRotationallySymmetricPotential_of_gradientYamabeSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {F : M → ℝ} {lam : ℝ}
    (h : IsGradientYamabeSoliton I F lam) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam) :
    IsRotationallySymmetricPotential I F :=
  isRotationallySymmetricPotential_of_mu_eq_zero I hm hdim hJ hcomp h hnc <| by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, fun h0 ↦ hx (by linarith)⟩

/-- **Corollary 1.4(2)**: non-trivial complete gradient almost Yamabe solitons (`R ≠ -λ`
somewhere) are rotationally symmetric. -/
theorem isRotationallySymmetricPotential_of_gradientAlmostYamabeSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {F lam : M → ℝ}
    (h : IsGradientAlmostYamabeSoliton I F lam) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam x) :
    IsRotationallySymmetricPotential I F :=
  isRotationallySymmetricPotential_of_mu_eq_zero I hm hdim hJ hcomp h hnc <| by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, fun h0 ↦ hx (by linarith)⟩

/-- **Corollary 1.4(3)**: non-trivial complete gradient `k`-Yamabe solitons (`σ_k ≠ ν` somewhere)
are rotationally symmetric. -/
theorem isRotationallySymmetricPotential_of_gradientKYamabeSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {k : ℕ} {F : M → ℝ} {nu : ℝ}
    (h : IsGradientKYamabeSoliton I k F nu) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, kthSchoutenCurvature I k x ≠ nu) :
    IsRotationallySymmetricPotential I F :=
  isRotationallySymmetricPotential_of_mu_eq_zero I hm hdim hJ hcomp h hnc <| by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, fun h0 ↦ hx (by linarith)⟩

/-- **Corollary 1.4(4)**: non-trivial complete gradient conformal solitons (`λ ≠ 0` somewhere) are
rotationally symmetric. -/
theorem isRotationallySymmetricPotential_of_gradientConformalSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {F lam : M → ℝ}
    (h : IsGradientConformalSoliton I F lam) (hnc : IsNontrivialPotential F)
    (hne : ∃ x : M, lam x ≠ 0) :
    IsRotationallySymmetricPotential I F :=
  isRotationallySymmetricPotential_of_mu_eq_zero I hm hdim hJ hcomp h hnc <| by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa using hx⟩

/-- **Corollary 1.4(5)**: non-trivial complete gradient quasi-Yamabe solitons on `2m`-dimensional
(`m > 1`) connected Kähler manifolds are rotationally symmetric. -/
theorem isRotationallySymmetricPotential_of_gradientQuasiYamabeSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {k : ℝ} {F : M → ℝ} {lam : ℝ}
    (h : IsGradientQuasiYamabeSoliton I k F lam) (hnc : IsNontrivialPotential F) :
    IsRotationallySymmetricPotential I F := by
  have hμ : -k⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h.1)
  obtain ⟨Φ, -, u₀, k', -, -, hΦ⟩ :=
    classification_beta_mu_ne_zero I hm hdim hJ hcomp h.2 one_ne_zero hμ hnc
  exact isRotationallySymmetricPotential_of_dim_eq hdim
    (fun r ↦ -(1 / (-(-k⁻¹) / 1)) * Real.log (u₀ + (k' / 2) * r ^ 2)) Φ hΦ

/-- **Sharp rigidity for complete Kähler gradient quasi-Yamabe solitons**: every geodesically
complete `2m`-dimensional (`m > 1`) connected gradient quasi-Yamabe soliton on a Kähler manifold
has trivial (constant) potential `F`. -/
theorem not_isNontrivialPotential_of_gradientQuasiYamabeSoliton {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {k : ℝ} {F : M → ℝ} {lam : ℝ}
    (h : IsGradientQuasiYamabeSoliton I k F lam) :
    ¬ IsNontrivialPotential F := by
  intro hnc
  have hμ : -k⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h.1)
  obtain ⟨k₀, hk₀, hkpos, Φ, -, _⟩ :=
    beta_mu_ne_zero_auxiliary I hm hdim hJ hcomp h.2 one_ne_zero hμ hnc
  have hR0 : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 0 := fun x ↦ by
    rw [← Φ.apply_symm_apply x, Φ.isLocalRiemannianIsometry.scalarCurvature_map,
      scalarCurvature_leviCivitaConnection_model_space]
  let c : ℝ := -(-k⁻¹) / 1
  have hconst : ∀ x : M, lam * Real.exp (-c * F x) = k₀ := fun x ↦ by
    have hkx := hk₀ x; dsimp only at hkx; rw [hR0 x] at hkx; simpa [c] using hkx
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by simp [h0] at hkpos
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hk₀_ne (by simpa [h0] using (hconst x₀).symm)
  obtain ⟨x, y, hxy⟩ := hnc
  have hc_ne : c ≠ 0 := by dsimp only [c]; simpa using inv_ne_zero h.1
  exact hxy (mul_left_cancel₀ (neg_ne_zero.mpr hc_ne)
    (Real.exp_injective (mul_left_cancel₀ hlam_ne ((hconst x).trans (hconst y).symm))))

/-- **Corollary 1.4 (unified 5-way statement)** (`main.tex:506-520`): any non-trivial,
geodesically complete `2m`-dimensional (`m > 1`) connected Kähler manifold satisfying any of
the five soliton hypotheses `(1)`–`(5)` is rotationally symmetric. -/
theorem corollary_soliton_rotational_symmetry {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) [I.Boundaryless] [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {F : M → ℝ} (hnc : IsNontrivialPotential F)
    (hsol : (∃ lam : ℝ, IsGradientYamabeSoliton I F lam ∧
        ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam) ∨
      (∃ lam : M → ℝ, IsGradientAlmostYamabeSoliton I F lam ∧
        ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam x) ∨
      (∃ (k : ℕ) (nu : ℝ), IsGradientKYamabeSoliton I k F nu ∧
        ∃ x : M, kthSchoutenCurvature I k x ≠ nu) ∨
      (∃ lam : M → ℝ, IsGradientConformalSoliton I F lam ∧ ∃ x : M, lam x ≠ 0) ∨
      (∃ (k lam : ℝ), IsGradientQuasiYamabeSoliton I k F lam)) :
    IsRotationallySymmetricPotential I F := by
  rcases hsol with ⟨lam, h, hne⟩ | ⟨lam, h, hne⟩ | ⟨k, nu, h, hne⟩ | ⟨lam, h, hne⟩ | ⟨k, lam, h⟩
  · exact isRotationallySymmetricPotential_of_gradientYamabeSoliton I hm hdim hJ hcomp h hnc hne
  · exact isRotationallySymmetricPotential_of_gradientAlmostYamabeSoliton I hm hdim hJ hcomp h
      hnc hne
  · exact isRotationallySymmetricPotential_of_gradientKYamabeSoliton I hm hdim hJ hcomp h hnc hne
  · exact isRotationallySymmetricPotential_of_gradientConformalSoliton I hm hdim hJ hcomp h
      hnc hne
  · exact isRotationallySymmetricPotential_of_gradientQuasiYamabeSoliton I hm hdim hJ hcomp h hnc

end MainResults

section CompleteMetricSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Metric-completeness form of `theorem_main`. -/
theorem theorem_main_of_completeSpace {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {β μ ρ : ℝ} {F lam : M → ℝ} (h : IsGradientEinsteinType I 0 β μ ρ F lam)
    (hnc : IsNontrivialPotential F) :
    β ≠ 0 ∧ ((μ = 0 ∧ ((∃ (N : Type u) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * m - 1))) N) (_ : T2Space N)
        (_ : ConnectedSpace N) (_ : IsManifold (𝓡 (2 * m - 1)) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 (2 * m - 1)) ∞ (EuclideanSpace ℝ (Fin (2 * m - 1)))
          (fun y : N ↦ TangentSpace (𝓡 (2 * m - 1)) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 (2 * m - 1))) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 (2 * m - 1)) N y) ∧
        ∃ a b : ℝ, 0 < a ∧ ∀ (r : ℝ) (y : N), F (Φ (r, y)) = a * r + b) ∨
      (∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
        (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
          mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
            J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
        ∃ (a b : ℝ), a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
          F (Φ x) = a * ‖x‖ ^ 2 + b))) ∨
      (μ ≠ 0 ∧ let c := -μ / β
        ∃ (Φ : RiemannianIsometry (𝓡 (2 * m)) I (EuclideanSpace ℝ (Fin (2 * m))) M),
          (∀ (x : EuclideanSpace ℝ (Fin (2 * m))) (v : TangentSpace (𝓡 (2 * m)) x),
            mfderiv (𝓡 (2 * m)) I Φ x (stdKahlerJ m x v) =
              J (Φ x) (mfderiv (𝓡 (2 * m)) I Φ x v)) ∧
          ∃ (u₀ k : ℝ), 0 < u₀ ∧ 0 < k ∧ ∀ x : EuclideanSpace ℝ (Fin (2 * m)),
            F (Φ x) = -(1 / c) * Real.log (u₀ + (k / 2) * ‖x‖ ^ 2))) :=
  theorem_main I hm hdim hJ (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace x) h hnc

/-- Metric-completeness form of `corollary_soliton_rotational_symmetry`. -/
theorem corollary_soliton_rotational_symmetry_of_completeSpace {m : ℕ} (hm : 1 < m)
    (hdim : Module.finrank ℝ E = 2 * m) {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsKahlerStructure) {F : M → ℝ} (hnc : IsNontrivialPotential F)
    (hsol : (∃ lam : ℝ, IsGradientYamabeSoliton I F lam ∧
        ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam) ∨
      (∃ lam : M → ℝ, IsGradientAlmostYamabeSoliton I F lam ∧
        ∃ x : M, (leviCivitaConnection I M).scalarCurvature x ≠ -lam x) ∨
      (∃ (k : ℕ) (nu : ℝ), IsGradientKYamabeSoliton I k F nu ∧
        ∃ x : M, kthSchoutenCurvature I k x ≠ nu) ∨
      (∃ lam : M → ℝ, IsGradientConformalSoliton I F lam ∧ ∃ x : M, lam x ≠ 0) ∨
      (∃ (k lam : ℝ), IsGradientQuasiYamabeSoliton I k F lam)) :
    IsRotationallySymmetricPotential I F :=
  corollary_soliton_rotational_symmetry I hm hdim hJ
    (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace x) hnc hsol

end CompleteMetricSpace

end Papers.arxiv_2503_19596

end
