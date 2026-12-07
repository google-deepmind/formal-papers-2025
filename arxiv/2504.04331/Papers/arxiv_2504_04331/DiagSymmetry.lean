module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2504_04331.DiagCurvature
public import Papers.arxiv_2504_04331.DiagMetric
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Killing Fields, Local-Isometry Curvature Invariance, and Geodesics for Diagonal Metrics

Coordinate Killing-field criterion, preservation of Riemann/Ricci/scalar/Kretschmann invariants
under `ContMDiffNondegenerateMetric.IsLocalIsometry`, coordinate geodesic equations, and signed
geodesic curvature on `TauCeti.WithMetric (diagRiemannianMetric ...)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace Papers.arxiv_2504_04331

section KillingAndLocalIsometry

/-- If all diagonal metric components `d i` have zero derivative along `∂_k`, then `coordVec U k`
is a Killing vector field of `diagMetric`. -/
theorem diagMetric_isKillingField_coordVec {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0) (k : Fin n)
    (hk : ∀ i : Fin n, ∀ y : U, fderiv ℝ (d i) y.1 (coordBasis n k) = 0) :
    (diagMetric U d hd hnz).IsKillingField (diagMetric U d hd hnz).leviCivitaConnection
      (coordVec U k) := by
  let g := diagMetric U d hd hnz
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isKillingField_iff]
  intro x
  ext u v
  rw [LinearMap.BilinForm.zero_apply]
  have hbasis (i j : Fin n) :
      g.lieDerivMetric g.leviCivitaConnection (coordVec U k) x
        (openCoordBasis x i) (openCoordBasis x j) = 0 := by
    rw [openCoordBasis_apply, openCoordBasis_apply,
      g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
        ((coordVec_contMDiff U k).mdifferentiable (by simp) x)
        ((coordVec_contMDiff U i).mdifferentiable (by simp) x)
        ((coordVec_contMDiff U j).mdifferentiable (by simp) x),
      mlieBracket_coordVec, mlieBracket_coordVec, map_zero, zero_apply, map_zero,
      sub_zero, sub_zero]
    have hfun : (fun y : U ↦ g y (coordVec U i y) (coordVec U j y)) =
        fun y : U ↦ if i = j then d i y.1 else 0 :=
      funext fun y ↦ diagMetric_coordVec U d hd hnz y i j
    rw [hfun]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hd_i : DifferentiableAt ℝ (d i) x.1 :=
        ((hd i).contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
      rw [mvfderiv_comp_subtypeVal hd_i, openTangentEquiv_coordVec, hk i x]
    · simp only [hij, ↓reduceIte, mvfderiv_const, zero_apply]
  dsimp only [g] at hbasis
  rw [← (openCoordBasis x).sum_repr u, ← (openCoordBasis x).sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hbasis,
    mul_zero, Finset.sum_const_zero]

section LocalIsometryCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Naturality of the curvature operator under local isometries of nondegenerate metrics.** -/
theorem isLocalIsometry_mfderiv_curvatureOperator_mpullback
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    [ContMDiffCovariantDerivative cov' ∞]
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x (cov.curvatureOperator (mpullback I J f X) (mpullback I J f Y)
        (mpullback I J f Z) x) =
      cov'.curvatureOperator X Y Z (f x) := by
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull : ∀ {W : Π y : N, TangentSpace J y},
      (fun y ↦ cov (mpullback I J f Z) y (mpullback I J f W y)) =
        mpullback I J f (fun y ↦ cov' Z y (W y)) := fun {W} ↦
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hZd (f y))
  have hsmooth : ∀ {W : Π y : N, TangentSpace J y}, CMDiff ∞ (T% W) →
      MDiff (T% (fun y ↦ cov' Z y (W y))) := fun hW ↦
    (cov'.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp)
  have hbracket : mlieBracket I (mpullback I J f X) (mpullback I J f Y) x =
      mpullback I J f (mlieBracket J X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [curvatureOperator_apply, curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hsmooth hY (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hsmooth hX (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection hcov hcov' (hZd (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

variable [T2Space M] [T2Space N]

/-- **Naturality of the Riemann curvature tensor under local isometries of nondegenerate
metrics.** -/
theorem isLocalIsometry_mfderiv_curvatureTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (x : M) (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      cov'.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) := by
  have exists_pull (q : TangentSpace I x) : ∃ X : Π y : N, TangentSpace J y,
      CMDiff ∞ (T% X) ∧ mpullback I J f X x = q ∧ X (f x) = mfderiv I J f x q := by
    obtain ⟨X, hX, hXq⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (mfderiv I J f x q)
    refine ⟨X, hX, ?_, hXq⟩
    apply (hf.isInvertible_mfderiv x).injective
    rw [hf.mfderiv_apply_mpullback, hXq]
  obtain ⟨X, hX, hXu, hXf⟩ := exists_pull u
  obtain ⟨Y, hY, hYv, hYf⟩ := exists_pull v
  obtain ⟨Z, hZ, hZw, hZf⟩ := exists_pull w
  rw [← hXf, ← hYf, ← hZf, curvatureTensor_apply _ _ hX hY hZ, ← hXu, ← hYv, ← hZw,
    curvatureTensor_apply _ _ (hX.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv
      (by simp))
      (hY.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp))
      (hZ.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp))]
  exact isLocalIsometry_mfderiv_curvatureOperator_mpullback hf hcov hcov' hX hY hZ x

/-- **Invariance of the Ricci tensor under local isometries of nondegenerate metrics.** -/
theorem isLocalIsometry_ricciTensor_mfderiv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (x : M) (u v : TangentSpace I x) :
    cov'.ricciTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      cov.ricciTensor x u v := by
  obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv x
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x) := A.toLinearEquiv
  have he : ∀ z, e z = mfderiv I J f x z := fun z ↦ by
    rw [← hA]
    rfl
  rw [g.ricciTensor_eq_metricTrace cov x u v, g'.ricciTensor_eq_metricTrace cov' (f x) _ _,
    LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g'.nondegenerate (f x)) _ e
      (fun w z ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply, he] using
        hf.apply_mfderiv x w z)]
  congr 1
  ext w z
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, he,
    LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.flip_apply]
  rw [← isLocalIsometry_mfderiv_curvatureTensor hf hcov hcov' x w u v, hf.apply_mfderiv]

/-- **Invariance of scalar curvature under local isometries of nondegenerate metrics.** -/
theorem isLocalIsometry_scalarCurvature_map
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (x : M) :
    g'.scalarCurvature cov' (f x) = g.scalarCurvature cov x := by
  obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv x
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x) := A.toLinearEquiv
  have he : ∀ z, e z = mfderiv I J f x z := fun z ↦ by
    rw [← hA]
    rfl
  rw [g'.scalarCurvature_def, g.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g'.nondegenerate (f x)) _ e
      (fun w z ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply, he] using
        hf.apply_mfderiv x w z)]
  congr 1
  ext u v
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, he]
  exact isLocalIsometry_ricciTensor_mfderiv hf hcov hcov' x u v

/-- **Invariance of the Kretschmann scalar under local isometries of nondegenerate metrics.** -/
theorem isLocalIsometry_kretschmannScalar_map
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hcov : g.IsLeviCivitaConnection cov) (hcov' : g'.IsLeviCivitaConnection cov')
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (x : M) :
    kretschmannScalar g' cov' (f x) = kretschmannScalar g cov x := by
  obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv x
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x) := A.toLinearEquiv
  have he : ∀ z, e z = mfderiv I J f x z := fun z ↦ by
    rw [← hA]
    rfl
  have he_g : ∀ w z, (g' (f x)).toBilinForm (e w) (e z) = (g x).toBilinForm w z := fun w z ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply, he] using hf.apply_mfderiv x w z
  rw [kretschmannScalar_def, kretschmannScalar_def,
    LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g'.nondegenerate (f x)) _ e he_g]
  congr 1
  ext a a'
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, kretschmannB1_apply]
  rw [LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g'.nondegenerate (f x)) _ e
      he_g]
  congr 1
  ext b b'
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, kretschmannB2_apply]
  rw [LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g'.nondegenerate (f x)) _ e
      he_g]
  congr 1
  ext c c'
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, kretschmannB3_apply, he]
  rw [← isLocalIsometry_mfderiv_curvatureTensor hf hcov hcov' x a b c,
    ← isLocalIsometry_mfderiv_curvatureTensor hf hcov hcov' x a' b' c', hf.apply_mfderiv]

end LocalIsometryCurvature

end KillingAndLocalIsometry

section GeodesicsAndGeodesicCurvature

variable {n : ℕ}

private lemma openTangentEquiv_curveVelocity {U : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) :
    openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) =
      deriv (fun r : ℝ ↦ (γ r).1) t := by
  have hcomp :
      curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Subtype.val ∘ γ) Set.univ t =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          Subtype.val (γ t)
          (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ Set.univ t) :=
    curveVelocityWithin_map (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ, curveVelocity_eq_deriv,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hcomp
  rw [openTangentEquiv_apply, NormedSpace.fromTangentSpace_apply, ← hcomp]
  rfl

private lemma curveVelocity_eq_sum_coordVec {U : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) :
    curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t =
      ∑ i : Fin n, deriv (fun r : ℝ ↦ (γ r).1 i) t • coordVec U i (γ t) := by
  apply (openTangentEquiv (γ t)).injective
  rw [openTangentEquiv_curveVelocity hγ, map_sum]
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, openTangentEquiv_coordVec, PiLp.smul_apply, smul_eq_mul, coordBasis_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hd : DifferentiableAt ℝ (fun r : ℝ ↦ (γ r).1) t :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp t hγ)
  have hproj : HasDerivAt (fun r : ℝ ↦ (coordProj n i) (γ r).1)
      (coordProj n i (deriv (fun r ↦ (γ r).1) t)) t :=
    (coordProj n i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  simpa only [coordProj_apply] using hproj.deriv.symm

/-- Coordinate form of covariant acceleration for a smooth diagonal metric on an open subset of
`EuclideanSpace ℝ (Fin n)`. -/
theorem diagMetric_acceleration_coord (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)}
    (hcov : (diagMetric U d hd hnz).IsLeviCivitaConnection cov)
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γ s) {t : ℝ} (ht : t ∈ s)
    (k : Fin n) :
    openTangentEquiv (γ t) (CovariantDerivative.acceleration cov γ t) k =
      deriv (deriv (fun r : ℝ ↦ (γ r).1 k)) t +
        ∑ i : Fin n, ∑ j : Fin n,
          diagChristoffel d (γ t).1 k i j *
            deriv (fun r : ℝ ↦ (γ r).1 i) t * deriv (fun r : ℝ ↦ (γ r).1 j) t := by
  let g := diagMetric U d hd hnz
  have hγ_md : ∀ᶠ r in nhds t,
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ r := by
    filter_upwards [hs.mem_nhds ht] with r hr
    exact (hγ.contMDiffAt (hs.mem_nhds hr)).mdifferentiableAt two_ne_zero
  have hcont : ContinuousAt γ t := (hγ_md.self_of_nhds).continuousAt
  have hbase : ∀ᶠ r in nhds t, γ r ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (γ t)).baseSet :=
    hcont.preimage_mem_nhds
      ((trivializationAt _ _ (γ t)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t)))
  have hγc : ContDiffAt ℝ 2 (fun r : ℝ ↦ (γ r).1) t := by
    have h := contMDiff_subtype_val.contMDiffAt.comp t (hγ.contMDiffAt (hs.mem_nhds ht))
    exact contMDiffAt_iff_contDiffAt.mp h
  have hf_diff (i : Fin n) : DifferentiableAt ℝ (deriv (fun u : ℝ ↦ (γ u).1 i)) t := by
    have hi : ContDiffAt ℝ 2 (fun u : ℝ ↦ (γ u).1 i) t := by
      simpa only [Function.comp_def, coordProj_apply] using
        (coordProj n i).contDiff.contDiffAt.comp t hγc
    exact (hi.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hacc_sum :
      CovariantDerivative.acceleration cov γ t =
        ∑ i : Fin n, CovariantDerivative.alongCurve cov γ
          (fun r ↦ deriv (fun u : ℝ ↦ (γ u).1 i) r • coordVec U i (γ r)) t := by
    let term : Fin n → ∀ r, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (γ r) :=
      fun i r ↦ deriv (fun u : ℝ ↦ (γ u).1 i) r • coordVec U i (γ r)
    have hvel_ev' : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ =ᶠ[nhds t]
        fun r ↦ ∑ i : Fin n, term i r := by
      filter_upwards [hγ_md] with r hr
      exact curveVelocity_eq_sum_coordVec hr
    rw [CovariantDerivative.acceleration_def]
    refine (CovariantDerivative.alongCurve_congr cov γ _ hvel_ev').trans
      (CovariantDerivative.alongCurve_sum cov γ Finset.univ term fun i _ ↦ ?_)
    change DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
      ((fun r ↦ deriv (fun u : ℝ ↦ (γ u).1 i) r) • (fun r ↦ coordVec U i (γ r))) (γ t)) t
    rw [TauCeti.Manifold.sectionCoord_smul]
    refine (hf_diff i).smul ((differentiableAt_const (coordBasis n i)).congr_of_eventuallyEq ?_)
    filter_upwards [hbase,
      hcont.preimage_mem_nhds (eventually_trivializationAt_opens_snd (γ t))] with r hb hr
    rw [TauCeti.Manifold.sectionCoord_apply,
      (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (γ t)).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hb,
      hr, openTangentEquiv_coordVec]
  rw [hacc_sum]
  have hterm_eq (i : Fin n) :
      CovariantDerivative.alongCurve cov γ
          (fun r ↦ deriv (fun u : ℝ ↦ (γ u).1 i) r • coordVec U i (γ r)) t =
        deriv (deriv (fun u : ℝ ↦ (γ u).1 i)) t • coordVec U i (γ t) +
          deriv (fun u : ℝ ↦ (γ u).1 i) t •
            cov (coordVec U i) (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) := by
    refine (CovariantDerivative.alongCurve_smul cov γ _ _ (hf_diff i) ?_).trans ?_
    · refine (differentiableAt_const (coordBasis n i)).congr_of_eventuallyEq ?_
      filter_upwards [hbase,
        hcont.preimage_mem_nhds (eventually_trivializationAt_opens_snd (γ t))] with r hb hr
      rw [TauCeti.Manifold.sectionCoord_apply,
        (trivializationAt (EuclideanSpace ℝ (Fin n))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (γ t)).continuousLinearMapAt_apply_of_mem
          (R := ℝ) hb,
        hr, openTangentEquiv_coordVec]
    · rw [CovariantDerivative.alongCurve_pullback cov γ (coordVec U i)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_md.self_of_nhds))
        ((coordVec_contMDiff U i).mdifferentiable (by simp) (γ t))]
  simp_rw [hterm_eq, Finset.sum_add_distrib]
  have hsecond (i : Fin n) :
      cov (coordVec U i) (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) =
        ∑ j : Fin n, deriv (fun u : ℝ ↦ (γ u).1 j) t •
          ∑ m : Fin n, diagChristoffel d (γ t).1 m i j • coordVec U m (γ t) := by
    rw [curveVelocity_eq_sum_coordVec (hγ_md.self_of_nhds), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hcov.uniqueness g.isLeviCivitaConnection_leviCivitaConnection
      ((coordVec_contMDiff U i).mdifferentiable (by simp) (γ t)), diagMetric_leviCivita_coordVec]
    simp_rw [diagChristoffel_symm d (γ t).1 _ j i]
  simp only [hsecond, map_add, map_sum, map_smul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, openTangentEquiv_coordVec, coordBasis_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Geodesic equation on an open parameter interval in coordinates for a smooth diagonal metric. -/
theorem diagMetric_isPseudoGeodesicCurveOn_iff_of_isOpen (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hnz : ∀ i, ∀ x ∈ U, d i x ≠ 0)
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s) :
    (diagMetric U d hd hnz).IsPseudoGeodesicCurveOn γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γ s ∧
        ∀ t ∈ s, ∀ k : Fin n,
          deriv (deriv (fun r : ℝ ↦ (γ r).1 k)) t +
            ∑ i : Fin n, ∑ j : Fin n,
              diagChristoffel d (γ t).1 k i j *
                deriv (fun r : ℝ ↦ (γ r).1 i) t * deriv (fun r : ℝ ↦ (γ r).1 j) t = 0 := by
  let g := diagMetric U d hd hnz
  rw [g.isPseudoGeodesicCurveOn_iff_of_isOpen hs]
  constructor
  · rintro ⟨hγ, hacc⟩
    refine ⟨hγ, fun t ht k ↦ ?_⟩
    rw [← diagMetric_acceleration_coord U d hd hnz g.isLeviCivitaConnection_leviCivitaConnection
        hs hγ ht k, hacc t ht, map_zero, PiLp.zero_apply]
  · rintro ⟨hγ, hcoord⟩
    refine ⟨hγ, fun t ht ↦ ?_⟩
    apply (openTangentEquiv (γ t)).injective
    rw [map_zero]
    ext k
    rw [PiLp.zero_apply,
      diagMetric_acceleration_coord U d hd hnz g.isLeviCivitaConnection_leviCivitaConnection
        hs hγ ht k]
    exact hcoord t ht k

/-- Coordinate formula for the signed geodesic curvature on
`WithMetric (diagRiemannianMetric ...)`. -/
theorem diagRiemannianMetric_geodesicCurvature_eq (U : Opens (EuclideanSpace ℝ (Fin n)))
    (d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hd : ∀ i, ContDiffOn ℝ ∞ (d i) U) (hpos : ∀ i, ∀ x ∈ U, 0 < d i x)
    {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γ s) {t : ℝ} (ht : t ∈ s)
    (normal : ∀ r, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (TauCeti.WithMetric.toWithMetric (diagRiemannianMetric U d hd hpos) (γ r))) :
    let gm := diagRiemannianMetric U d hd hpos
    let γw : ℝ → TauCeti.WithMetric gm := fun r ↦ TauCeti.WithMetric.toWithMetric gm (γ r)
    TauCeti.Manifold.geodesicCurvature γw normal t =
      (∑ k : Fin n, d k (γ t).1 *
          (deriv (deriv (fun r : ℝ ↦ (γ r).1 k)) t +
            ∑ i : Fin n, ∑ j : Fin n,
              diagChristoffel d (γ t).1 k i j *
                deriv (fun r : ℝ ↦ (γ r).1 i) t * deriv (fun r : ℝ ↦ (γ r).1 j) t) *
          (openTangentEquiv (γ t) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            𝓘(ℝ, EuclideanSpace ℝ (Fin n)) WithMetric.ofWithMetric (γw t) (normal t))) k) /
        (∑ k : Fin n, d k (γ t).1 * (deriv (fun r : ℝ ↦ (γ r).1 k) t) ^ 2) := by
  dsimp only
  let gm := diagRiemannianMetric U d hd hpos
  let g := diagMetric U d hd (fun i y hy ↦ (hpos i y hy).ne')
  let γw : ℝ → TauCeti.WithMetric gm := fun r ↦ TauCeti.WithMetric.toWithMetric gm (γ r)
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    ⟨gm.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n))
      (fun x : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    Bundle.instIsContMDiffRiemannianBundle gm
  have hg_inner : ∀ y (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y),
      g y u v = inner ℝ u v := fun y u v ↦ by
    change diagMetric U d hd _ y u v = gm.inner y u v
    rw [← Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      diagRiemannianMetric_toNondegenerateMetric]
  let covU := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) U
  have hcovU : g.IsLeviCivitaConnection covU :=
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      hg_inner).mpr (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection _)
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (WithMetric.ofWithMetric : WithMetric gm → U) :=
    { contMDiff := WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun z ↦ by
        rw [WithMetric.mfderiv_ofWithMetric]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      inner_mfderiv := fun z u v ↦ (WithMetric.inner_def z u v).symm }
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t :=
    (hγ.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hγw_cont : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 γw s :=
    WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hγ
  have hγw_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γw t :=
    (hγw_cont.contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hacc_eq :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        WithMetric.ofWithMetric (γw t)
        (CovariantDerivative.acceleration
          (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (WithMetric gm))
          γw t) =
        CovariantDerivative.acceleration covU γ t := by
    have h1 := hiso.mfderiv_accelerationWithin hs.uniqueDiffOn hγw_cont ht
    have hcomp : (WithMetric.ofWithMetric : WithMetric gm → U) ∘ γw = γ := rfl
    rw [hcomp, CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (hs.mem_nhds ht),
      CovariantDerivative.accelerationWithin_of_mem_nhds _ _ (hs.mem_nhds ht)] at h1
    exact h1
  have hvel_eq :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        WithMetric.ofWithMetric (γw t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γw t) =
        curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t := by
    have h1 := curveVelocityWithin_map (s := Set.univ)
      (WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero)
      uniqueDiffWithinAt_univ hγw_md.mdifferentiableWithinAt
    have hcomp : (WithMetric.ofWithMetric : WithMetric gm → U) ∘ γw = γ := rfl
    rw [curveVelocityWithin_univ, curveVelocityWithin_univ, hcomp] at h1
    exact h1.symm
  have hvel_coord (k : Fin n) :
      openTangentEquiv (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t) k =
        deriv (fun r : ℝ ↦ (γ r).1 k) t := by
    rw [openTangentEquiv_curveVelocity hγ_md]
    have hd : DifferentiableAt ℝ (fun r : ℝ ↦ (γ r).1) t :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp t hγ_md)
    have hproj : HasDerivAt (fun r : ℝ ↦ (coordProj n k) (γ r).1)
        (coordProj n k (deriv (fun r ↦ (γ r).1) t)) t :=
      (coordProj n k).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    simpa only [coordProj_apply] using hproj.deriv.symm
  rw [TauCeti.Manifold.geodesicCurvature_def, ← real_inner_self_eq_norm_sq,
    WithMetric.inner_def (γw t), WithMetric.inner_def (γw t), hacc_eq, hvel_eq]
  change (gm.inner (γ t) (CovariantDerivative.acceleration covU γ t)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        WithMetric.ofWithMetric (γw t) (normal t))) /
      (gm.inner (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ t)) = _
  rw [diagRiemannianMetric_inner, diagRiemannianMetric_inner]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagMetric_acceleration_coord U d hd _ hcovU hs hγ ht k]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hvel_coord k, sq, mul_assoc]

end GeodesicsAndGeodesicCurvature

end Papers.arxiv_2504_04331
