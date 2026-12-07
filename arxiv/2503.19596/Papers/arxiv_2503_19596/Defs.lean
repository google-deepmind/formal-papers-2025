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

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.SchoutenCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Definitions for Gradient Einstein-Type Kähler Manifolds (`arXiv:2503.19596v1`)

Formalizes the core definitions from Section 1 of Shun Maeta's preprint
*"Classification of gradient Einstein-type Kähler manifolds with $\alpha=0$"*
(`arXiv:2503.19596v1`):

* **Einstein-type manifolds (Eq. (1.1), `main.tex:129-133`)** via canonical
  `TauCeti.Manifold.lieDerivMetric`: `Papers.arxiv_2503_19596.IsEinsteinType`.
* **Gradient Einstein-type manifolds (Eq. (1.2), `main.tex:135-138`) and $\alpha = 0$ reductions
  (Eqs. (1.3), (1.7), `main.tex:198-241`)**:
  `Papers.arxiv_2503_19596.IsGradientEinsteinType`,
  `Papers.arxiv_2503_19596.IsGradientEinsteinTypeAlphaZero`,
  `Papers.arxiv_2503_19596.IsNormalizedGradientEinsteinTypeAlphaZero`.
* **Soliton classes, canonical complex Euclidean structure, and rotational symmetry**:
  `Papers.arxiv_2503_19596.IsGradientYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientAlmostYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientKYamabeSoliton`,
  `Papers.arxiv_2503_19596.IsGradientConformalSoliton`,
  `Papers.arxiv_2503_19596.IsGradientQuasiYamabeSoliton`,
  `Papers.arxiv_2503_19596.stdKahlerJ`,
  `Papers.arxiv_2503_19596.IsRotationallySymmetricPotential`.

## Source correspondence

* `main.tex` (`arXiv:2503.19596v1`, Section 1):
  Eqs. (1.1), (1.2), (1.3), (1.7), and the five soliton specializations (`main.tex:128-241`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2503_19596

section Potentials

variable {M : Type*}

/-- A potential function `F : M → ℝ` is **trivial** if it is constant on `M`. -/
@[expose] def IsTrivialPotential (F : M → ℝ) : Prop :=
  ∀ x y : M, F x = F y

/-- A potential function `F : M → ℝ` is **non-trivial** if it is non-constant on `M`. -/
@[expose] def IsNontrivialPotential (F : M → ℝ) : Prop :=
  ∃ x y : M, F x ≠ F y

@[simp]
theorem not_isTrivialPotential_iff (F : M → ℝ) :
    ¬ IsTrivialPotential F ↔ IsNontrivialPotential F := by
  simp [IsTrivialPotential, IsNontrivialPotential]

end Potentials

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein-type manifold** (Eq. (1.1), `main.tex:129-133`):
`α Ric + (β / 2) L_X g + μ X♭ ⊗ X♭ = (ρ R + λ) g` with `(α, β, μ) ≠ (0, 0, 0)`,
`X ∈ 𝔛(M)`, and `λ ∈ C^∞(M)`, using the canonical metric Lie derivative
`TauCeti.Manifold.lieDerivMetric`. -/
@[expose] def IsEinsteinType (α β μ ρ : ℝ) (X : Π x : M, TangentSpace I x) (lam : M → ℝ) : Prop :=
  (α, β, μ) ≠ (0, 0, 0) ∧
    CMDiff ∞ (T% X) ∧
    ContMDiff I 𝓘(ℝ) ∞ lam ∧
    ∀ (x : M) (u v : TangentSpace I x),
      α * (leviCivitaConnection I M).ricciTensor x u v +
        (β / 2) * lieDerivMetric I X x u v +
        μ * (inner ℝ (X x) u * inner ℝ (X x) v) =
      (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) * inner ℝ u v

/-- **Gradient Einstein-type manifold** (Eq. (1.2), `main.tex:135-138`):
`α Ric + β ∇∇F + μ ∇F ⊗ ∇F = (ρ R + λ) g` with `(α, β, μ) ≠ (0, 0, 0)` and
`F, λ ∈ C^∞(M)`. -/
@[expose] def IsGradientEinsteinType (α β μ ρ : ℝ) (F lam : M → ℝ) : Prop :=
  (α, β, μ) ≠ (0, 0, 0) ∧
    ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ lam ∧
    ∀ (x : M) (u v : TangentSpace I x),
      α * (leviCivitaConnection I M).ricciTensor x u v +
        β * hessian I F x u v +
        mvfderiv I F x u * mvfderiv I F x v * μ =
      (ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) * inner ℝ u v

/-- Equivalence between `IsEinsteinType` with `X = ∇F` and `IsGradientEinsteinType` for smooth
`F`. -/
theorem isEinsteinType_mgradient_iff {α β μ ρ : ℝ} {F lam : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) :
    IsEinsteinType I α β μ ρ (mgradient I F) lam ↔ IsGradientEinsteinType I α β μ ρ F lam := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I F)) := contMDiff_mgradient hF
  refine ⟨fun ⟨hne, _, hlam, heq⟩ ↦ ⟨hne, hF, hlam, fun x u v ↦ ?_⟩,
    fun ⟨hne, _, hlam, heq⟩ ↦ ⟨hne, hG, hlam, fun x u v ↦ ?_⟩⟩
  · have h := heq x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hF x u v,
      inner_mgradient, inner_mgradient] at h
    linarith
  · have h := heq x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hF x u v,
      inner_mgradient, inner_mgradient]
    linarith

/-- **Gradient Einstein-type equation with `α = 0`** (Eq. (1.3), `main.tex:198-201`):
`β ∇∇F + μ ∇F ⊗ ∇F = φ g` with `(β, μ) ≠ (0, 0)` and `F, φ ∈ C^∞(M)`. -/
@[expose] def IsGradientEinsteinTypeAlphaZero (β μ : ℝ) (F phi : M → ℝ) : Prop :=
  (β, μ) ≠ (0, 0) ∧
    ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ phi ∧
    ∀ (x : M) (u v : TangentSpace I x),
      β * hessian I F x u v + μ * (mvfderiv I F x u * mvfderiv I F x v) = phi x * inner ℝ u v

/-- **Normalized gradient Einstein-type equation with `α = 0` and `β ≠ 0`**
(Eq. (1.7), `main.tex:238-241`): `∇∇F = φ g + c ∇F ⊗ ∇F` with `F, φ ∈ C^∞(M)`. -/
@[expose] def IsNormalizedGradientEinsteinTypeAlphaZero (c : ℝ) (F phi : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ F ∧
    ContMDiff I 𝓘(ℝ) ∞ phi ∧
    ∀ (x : M) (u v : TangentSpace I x),
      hessian I F x u v = phi x * inner ℝ u v + c * (mvfderiv I F x u * mvfderiv I F x v)

/-- Reduction of Eq. (1.2) with `α = 0` to Eq. (1.3) by setting `φ = ρ R + λ`. -/
theorem IsGradientEinsteinType.toAlphaZero {β μ ρ : ℝ} {F lam : M → ℝ}
    (h : IsGradientEinsteinType I 0 β μ ρ F lam) :
    IsGradientEinsteinTypeAlphaZero I β μ F
      (fun x ↦ ρ * (leviCivitaConnection I M).scalarCurvature x + lam x) := by
  rcases h with ⟨hne, hF, hlam, heq⟩
  refine ⟨fun hbm ↦ hne (by rcases hbm with ⟨rfl, rfl⟩; rfl), hF,
    (contMDiff_const.mul (leviCivitaConnection I M).contMDiff_scalarCurvature).add hlam,
    fun x u v ↦ ?_⟩
  have hx := heq x u v
  rw [zero_mul, zero_add] at hx
  linarith

omit [T2Space M] in
/-- Normalization of Eq. (1.3) when `β ≠ 0` to Eq. (1.7) with `c = -μ / β` and
redefined `φ_norm = φ / β`. -/
theorem IsGradientEinsteinTypeAlphaZero.toNormalized {β μ : ℝ} {F phi : M → ℝ}
    (h : IsGradientEinsteinTypeAlphaZero I β μ F phi) (hβ : β ≠ 0) :
    IsNormalizedGradientEinsteinTypeAlphaZero I (-μ / β) F (fun x ↦ phi x / β) := by
  rcases h with ⟨-, hF, hphi, heq⟩
  refine ⟨hF, hphi.div_const β, fun x u v ↦ ?_⟩
  have hx := congrArg (· / β) (heq x u v)
  field_simp [hβ] at hx ⊢
  linarith

/-! ### Soliton specializations and rotational symmetry -/

/-- **Gradient Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, 0, 1)` with constant `λ`. -/
@[expose] def IsGradientYamabeSoliton (F : M → ℝ) (lam : ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 1 F (fun _ ↦ lam)

/-- **Gradient almost Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, 0, 1)` with smooth `λ`. -/
@[expose] def IsGradientAlmostYamabeSoliton (F lam : M → ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 1 F lam

/-- **Gradient `k`-Yamabe soliton**: `(α, β, μ, ρ) = (0, 1 / (2 (n - 1)), 0, 0)` and
`λ = σ_k(P) - ν` for a constant `ν`, where `σ_k(P)` is `kthSchoutenCurvature I k`. -/
@[expose] def IsGradientKYamabeSoliton (k : ℕ) (F : M → ℝ) (nu : ℝ) : Prop :=
  IsGradientEinsteinType I 0 (1 / (2 * ((Module.finrank ℝ E : ℝ) - 1))) 0 0 F
    (fun x ↦ kthSchoutenCurvature I k x - nu)

/-- **Gradient conformal soliton**: `(α, β, μ, ρ) = (0, 1, 0, 0)` with smooth `λ`. -/
@[expose] def IsGradientConformalSoliton (F lam : M → ℝ) : Prop :=
  IsGradientEinsteinType I 0 1 0 0 F lam

/-- **Gradient quasi-Yamabe soliton**: `(α, β, μ, ρ) = (0, 1, -1 / k, 1)` with `k ≠ 0` and
constant `λ`. -/
@[expose] def IsGradientQuasiYamabeSoliton (k : ℝ) (F : M → ℝ) (lam : ℝ) : Prop :=
  k ≠ 0 ∧ IsGradientEinsteinType I 0 1 (-k⁻¹) 1 F (fun _ ↦ lam)

/-- **Rotational symmetry** in Euclidean space: `(M, g)` is globally smoothly isometric to
`EuclideanSpace ℝ (Fin d)` (`d = finrank ℝ E`) via `Φ`, and `F (Φ x)` depends only on `‖x‖`. -/
@[expose] def IsRotationallySymmetricPotential (F : M → ℝ) : Prop :=
  ∃ (Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M) (f : ℝ → ℝ),
    ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), F (Φ x) = f ‖x‖

end Definitions

section ComplexEuclidean

private def mulICLM (m : ℕ) : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ Complex.I • z
      map_add' := fun x y ↦ smul_add Complex.I x y
      map_smul' := fun r x ↦ smul_comm Complex.I r x }

private def stdJ0CLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  let toEuc := (complexEuclideanRealLinearIsometryEquiv m).toContinuousLinearEquiv
  toEuc.toContinuousLinearMap.comp ((mulICLM m).comp toEuc.symm.toContinuousLinearMap)

private lemma stdJ0CLM_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (2 * m))) :
    stdJ0CLM m v =
      complexEuclideanRealLinearIsometryEquiv m
        (Complex.I • (complexEuclideanRealLinearIsometryEquiv m).symm v) :=
  rfl

private theorem stdJ0CLM_sq (m : ℕ) (v : EuclideanSpace ℝ (Fin (2 * m))) :
    stdJ0CLM m (stdJ0CLM m v) = -v := by
  simp only [stdJ0CLM_apply, LinearIsometryEquiv.symm_apply_apply, smul_smul, Complex.I_mul_I]
  rw [neg_one_smul, map_neg, LinearIsometryEquiv.apply_symm_apply]

/-- The canonical constant complex structure on `EuclideanSpace ℝ (Fin (2 * m))` induced by
scalar multiplication by `i` on `ℂ^m` under `TauCeti.complexEuclideanRealLinearIsometryEquiv m`
(acting on coordinate pairs `(x_{2k}, x_{2k+1}) ↦ (-x_{2k+1}, x_{2k})`). -/
def stdKahlerJ (m : ℕ) :
    SmoothAlmostComplexStructure (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) :=
  SmoothAlmostComplexStructure.const (stdJ0CLM m) (stdJ0CLM_sq m)

/-- Pointwise evaluation of `stdKahlerJ m` in terms of `complexEuclideanRealLinearIsometryEquiv m`
and scalar multiplication by `Complex.I` on `ℂ^m`. -/
theorem stdKahlerJ_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m)))
    (v : TangentSpace (𝓡 (2 * m)) x) :
    stdKahlerJ m x v =
      complexEuclideanRealLinearIsometryEquiv m
        (Complex.I • (complexEuclideanRealLinearIsometryEquiv m).symm v) :=
  SmoothAlmostComplexStructure.const_apply (stdJ0CLM m) (stdJ0CLM_sq m) x v

/-- Action of `stdKahlerJ m` on the standard orthonormal basis vectors of
`EuclideanSpace ℝ (Fin (2 * m))`: `stdKahlerJ m x (e_{2k}) = e_{2k+1}`. -/
theorem stdKahlerJ_single_even (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) (k : Fin m) :
    stdKahlerJ m x (EuclideanSpace.single ⟨2 * k.val, by omega⟩ 1) =
      EuclideanSpace.single ⟨2 * k.val + 1, by omega⟩ 1 := by
  have hstd := stdKahlerJ_apply m x (EuclideanSpace.single ⟨2 * k.val, by omega⟩ 1)
  have h1 : (complexEuclideanRealLinearIsometryEquiv m).symm
      (EuclideanSpace.single ⟨2 * k.val, by omega⟩ 1) =
      EuclideanSpace.single k (1 : ℂ) := by
    ext j
    simp only [complexEuclideanRealLinearIsometryEquiv_symm_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.ext_iff]
    by_cases hj : (j : ℕ) = k
    · simp [hj]
    · have h0 : 2 * (j : ℕ) ≠ 2 * (k : ℕ) := by omega
      have h1' : 1 + 2 * (j : ℕ) ≠ 2 * (k : ℕ) := by omega
      simp [hj, h0, h1']
  have h2 : (complexEuclideanRealLinearIsometryEquiv m).symm
      (EuclideanSpace.single ⟨2 * k.val + 1, by omega⟩ 1) =
      EuclideanSpace.single k Complex.I := by
    ext j
    simp only [complexEuclideanRealLinearIsometryEquiv_symm_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.ext_iff]
    by_cases hj : (j : ℕ) = k
    · simp [hj, Nat.add_comm]
    · have h0 : 2 * (j : ℕ) ≠ 2 * (k : ℕ) + 1 := by omega
      have h1' : 1 + 2 * (j : ℕ) ≠ 2 * (k : ℕ) + 1 := by omega
      simp [hj, h0, h1']
  have hsmul : Complex.I • EuclideanSpace.single k (1 : ℂ) = EuclideanSpace.single k Complex.I := by
    ext j; simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> simp
  exact hstd.trans (by
    rw [h1, hsmul, ← h2]
    exact (complexEuclideanRealLinearIsometryEquiv m).apply_symm_apply _)

/-- The canonical complex structure `stdKahlerJ m` on `EuclideanSpace ℝ (Fin (2 * m))` is Kähler. -/
theorem isKahlerStructure_stdKahlerJ (m : ℕ) : (stdKahlerJ m).IsKahlerStructure := by
  refine ⟨fun x u v ↦ ?_, fun x u v ↦ ?_⟩
  · rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
    have hnorm (z : EuclideanSpace ℝ (Fin (2 * m))) : ‖stdJ0CLM m z‖ = ‖z‖ := by
      rw [stdJ0CLM_apply, (complexEuclideanRealLinearIsometryEquiv m).norm_map,
        norm_smul, Complex.norm_I, one_mul,
        (complexEuclideanRealLinearIsometryEquiv m).symm.norm_map]
    let u₀ : EuclideanSpace ℝ (Fin (2 * m)) := u
    let v₀ : EuclideanSpace ℝ (Fin (2 * m)) := v
    have hu : NormedSpace.fromTangentSpace x (stdKahlerJ m x u) = stdJ0CLM m u₀ :=
      SmoothAlmostComplexStructure.const_apply (stdJ0CLM m) (stdJ0CLM_sq m) x u
    have hv : NormedSpace.fromTangentSpace x (stdKahlerJ m x v) = stdJ0CLM m v₀ :=
      SmoothAlmostComplexStructure.const_apply (stdJ0CLM m) (stdJ0CLM_sq m) x v
    have hu0 : NormedSpace.fromTangentSpace x u = u₀ := rfl
    have hv0 : NormedSpace.fromTangentSpace x v = v₀ := rfl
    rw [hu, hv, hu0, hv0]
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two u₀ v₀]
    rw [← map_sub, hnorm u₀, hnorm v₀, hnorm (u₀ - v₀)]
  · have hA := (stdKahlerJ m).toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    let v₀ : EuclideanSpace ℝ (Fin (2 * m)) := v
    let V : Π y : EuclideanSpace ℝ (Fin (2 * m)), TangentSpace (𝓡 (2 * m)) y := fun _ ↦ v₀
    let w₀ : EuclideanSpace ℝ (Fin (2 * m)) := (stdKahlerJ m).toEndomorphism x v₀
    let W : Π y : EuclideanSpace ℝ (Fin (2 * m)), TangentSpace (𝓡 (2 * m)) y := fun _ ↦ w₀
    have hV : MDiffAt (T% V) x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v₀)
    have hhom := (leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m)))).hom_apply
      (leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m)))) hA hV u
    have hu : u = (tangentSpaceCastModel (𝓡 (2 * m)) x).symm
        (tangentSpaceCastModel (𝓡 (2 * m)) x u) :=
      ((tangentSpaceCastModel (𝓡 (2 * m)) x).symm_apply_apply u).symm
    have h1 : leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))) V x u = 0 := by
      apply (tangentSpaceCastModel (𝓡 (2 * m)) x).injective
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin (2 * m)))
        (differentiableAt_const v₀)]; simp
    have hJV : (fun y : EuclideanSpace ℝ (Fin (2 * m)) ↦
        (stdKahlerJ m).toEndomorphism y (V y)) = W :=
      funext fun y ↦ (stdKahlerJ_apply m y (V y)).trans (stdKahlerJ_apply m x v).symm
    have h2 : leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m)))
        (fun y ↦ (stdKahlerJ m).toEndomorphism y (V y)) x u = 0 := by
      rw [hJV]; apply (tangentSpaceCastModel (𝓡 (2 * m)) x).injective
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin (2 * m)))
        (differentiableAt_const w₀)]; simp
    change (leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m)))).hom
      (leviCivitaConnection (𝓡 (2 * m)) (EuclideanSpace ℝ (Fin (2 * m))))
      (stdKahlerJ m).toEndomorphism x u (V x) = 0
    rw [hhom, h1, h2, map_zero, sub_zero]

end ComplexEuclidean

end Papers.arxiv_2503_19596

end
