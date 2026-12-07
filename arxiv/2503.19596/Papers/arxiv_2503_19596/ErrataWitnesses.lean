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

public import PaperLib.Geometry.Riemannian.HessianSplitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_19596.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Counterexamples and Non-Vacuity Witnesses (`arXiv:2503.19596v1`)

Explicit disproofs of the literally false parts of Theorem 1.1 (`main.tex`) and concrete
non-vacuity witnesses for Theorem 1.1(II)(A), Theorem 1.1(IV), and Corollary 1.4(1)-(4) on the
canonical flat Kähler manifold `(EuclideanSpace ℝ (Fin 4), stdKahlerJ4)` (`m = 2 > 1`):

* **Canonical flat Kähler structure (`stdKahlerJ4`)**:
  `Papers.arxiv_2503_19596.stdKahlerJ4`,
  `Papers.arxiv_2503_19596.stdKahlerJ4_toEndomorphism_apply`,
  `Papers.arxiv_2503_19596.stdKahlerJ4_apply`,
  `Papers.arxiv_2503_19596.isKahlerStructure_stdKahlerJ4`.
* **Disproof of literal Theorem 1.1(III) (`main.tex:177`)**:
  `Papers.arxiv_2503_19596.counterexample_theorem_main_part_III`,
  `Papers.arxiv_2503_19596.not_theorem_main_part_III_literal`.
* **Disproof of literal `a > 0` in Theorem 1.1(II)(B) (`main.tex:174`)**:
  `Papers.arxiv_2503_19596.counterexample_theorem_main_part_II_B_pos`.
* **Disproof of literal unscaled `ψ(r) = F'(r) e^{-c F(r)}` in Theorem 1.1(IV)
  (`main.tex:181-182`)**:
  `Papers.arxiv_2503_19596.counterexample_theorem_main_part_IV_warping_scale`.
* **Non-vacuity witnesses**:
  `Papers.arxiv_2503_19596.witness_theorem_main_part_II_A`,
  `Papers.arxiv_2503_19596.witness_solitons_corollary_four`.

## Source correspondence

* `main.tex` (`arXiv:2503.19596v1`): Theorem 1.1(II)(A), (II)(B),
  (III), (IV) and Corollary 1.4(1)-(4).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2503_19596

/-! ### 1. Canonical flat Kähler structure on `EuclideanSpace ℝ (Fin 4)` -/

private def stdJ0Fun (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-x 1, x 0, -x 3, x 2]

private def stdJ0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := stdJ0Fun
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [stdJ0Fun, add_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [stdJ0Fun] }

private theorem stdJ0_sq (v : EuclideanSpace ℝ (Fin 4)) : stdJ0 (stdJ0 v) = -v := by
  ext i; fin_cases i <;> simp [stdJ0, stdJ0Fun]

/-- The canonical constant complex structure `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def stdKahlerJ4 : SmoothAlmostComplexStructure (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  SmoothAlmostComplexStructure.const stdJ0 stdJ0_sq

/-- Pointwise endomorphism evaluation of `stdKahlerJ4` on `EuclideanSpace ℝ (Fin 4)`. -/
@[simp]
theorem stdKahlerJ4_toEndomorphism_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    stdKahlerJ4.toEndomorphism x v =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-v 1, v 0, -v 3, v 2] :=
  SmoothAlmostComplexStructure.const_apply stdJ0 stdJ0_sq x v

/-- Pointwise evaluation of `stdKahlerJ4` in standard coordinates on `EuclideanSpace ℝ (Fin 4)`. -/
theorem stdKahlerJ4_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    stdKahlerJ4 x v = (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-v 1, v 0, -v 3, v 2] :=
  stdKahlerJ4_toEndomorphism_apply x v

/-- The canonical complex structure `stdKahlerJ4` on `EuclideanSpace ℝ (Fin 4)` is Kähler. -/
theorem isKahlerStructure_stdKahlerJ4 : stdKahlerJ4.IsKahlerStructure := by
  refine ⟨fun x u v ↦ ?_, fun x u v ↦ ?_⟩
  · rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
    have hJ (z : TangentSpace (𝓡 4) x) :
        NormedSpace.fromTangentSpace x (stdKahlerJ4.toEndomorphism x z) =
          (EuclideanSpace.equiv (Fin 4) ℝ).symm
            ![-(NormedSpace.fromTangentSpace x z) 1, (NormedSpace.fromTangentSpace x z) 0,
              -(NormedSpace.fromTangentSpace x z) 3, (NormedSpace.fromTangentSpace x z) 2] :=
      stdKahlerJ4_toEndomorphism_apply x (NormedSpace.fromTangentSpace x z)
    rw [hJ u, hJ v, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [RCLike.inner_apply, conj_trivial]; ring
  · have hA := stdKahlerJ4.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    let v₀ : EuclideanSpace ℝ (Fin 4) := v
    let V : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace (𝓡 4) y := fun _ ↦ v₀
    let w₀ : EuclideanSpace ℝ (Fin 4) := stdKahlerJ4.toEndomorphism x v₀
    let W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace (𝓡 4) y := fun _ ↦ w₀
    have hV : MDiffAt (T% V) x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v₀)
    have hhom := (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).hom_apply
      (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))) hA hV u
    have hu : u = (tangentSpaceCastModel (𝓡 4) x).symm (tangentSpaceCastModel (𝓡 4) x u) :=
      ((tangentSpaceCastModel (𝓡 4) x).symm_apply_apply u).symm
    have h1 : leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) V x u = 0 := by
      apply (tangentSpaceCastModel (𝓡 4) x).injective
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 4))
        (differentiableAt_const v₀)]; simp
    have hJV : (fun y : EuclideanSpace ℝ (Fin 4) ↦ stdKahlerJ4.toEndomorphism y (V y)) = W :=
      funext fun y ↦ by
        dsimp only [V, W, w₀]
        rw [stdKahlerJ4_toEndomorphism_apply, stdKahlerJ4_toEndomorphism_apply]
    have h2 : leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (fun y ↦ stdKahlerJ4.toEndomorphism y (V y)) x u = 0 := by
      rw [hJV]; apply (tangentSpaceCastModel (𝓡 4) x).injective
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 4))
        (differentiableAt_const w₀)]; simp
    change (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).hom
      (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      stdKahlerJ4.toEndomorphism x u (V x) = 0
    rw [hhom, h1, h2, map_zero, sub_zero]

/-! ### 2. Private calculus helpers on `EuclideanSpace ℝ (Fin 4)` -/

private theorem toDual_symm_innerSL (x : EuclideanSpace ℝ (Fin 4)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm (innerSL ℝ x) = x := by
  have hdual : innerSL ℝ x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))) x := by
    ext y; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hdual, LinearIsometryEquiv.symm_apply_apply]

private theorem hessian_smul_norm_sq_euc4 (a : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace (𝓡 4) x) :
    hessian (𝓡 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ a * ‖y‖ ^ 2) x u v =
      (2 * a) * inner ℝ u v := by
  have hgrad_eq : gradient (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 4) ↦ (2 : ℝ) • y := funext fun y ↦ by
    rw [gradient, fderiv_norm_sq_apply, map_nsmul, toDual_symm_innerSL, two_smul, two_smul]
  have hgrad : DifferentiableAt ℝ (gradient fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) x :=
    hgrad_eq ▸ differentiableAt_id.const_smul (2 : ℝ)
  have hbase : hessian (𝓡 4) (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) x u v =
      2 * inner ℝ u v := by
    rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      TauCeti.fderiv_fderiv_norm_sq_apply, ← inner_tangentSpace_vectorSpace]
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ) 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) :=
    contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ a * ‖y‖ ^ 2) =
      (a • fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) := rfl
  rw [heq, hessian_smul (𝓡 4) a hsm x u v, hbase]; ring

private theorem isNontrivialPotential_smul_norm_sq_euc4 {a : ℝ} (ha : a ≠ 0) :
    IsNontrivialPotential (fun x : EuclideanSpace ℝ (Fin 4) ↦ a * ‖x‖ ^ 2) :=
  ⟨0, EuclideanSpace.single 0 1, by simp [PiLp.norm_single, ha.symm]⟩

private theorem hasFDerivAt_quad_weight {u₀ k : ℝ} (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ u₀ + (k / 2) * ‖y‖ ^ 2)
      (k • innerSL ℝ x) x := by
  have hns : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have hd := (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 4)) (n := 1)).differentiable
      one_ne_zero x |>.hasFDerivAt
    rwa [fderiv_norm_sq_apply] at hd
  convert (hns.const_mul (k / 2)).const_add u₀ using 1
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private theorem isGradientEinsteinType_log_quad
    {u₀ k c β μ ρ : ℝ} (hu₀ : 0 < u₀) (hk : 0 < k) (hβ : β ≠ 0) (hc : c ≠ 0)
    (hc_eq : c = -μ / β) :
    let F : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ -(1 / c) * Real.log (u₀ + (k / 2) * ‖x‖ ^ 2)
    let lam : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ -(β / c) * (k / (u₀ + (k / 2) * ‖x‖ ^ 2))
    IsGradientEinsteinType (𝓡 4) 0 β μ ρ F lam ∧ IsNontrivialPotential F := by
  let u : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ u₀ + (k / 2) * ‖x‖ ^ 2
  let a : ℝ := -(1 / c)
  let F : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ a * Real.log (u x)
  let lam : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ -(β / c) * (k / u x)
  have hu_pos : ∀ x, 0 < u x := fun x ↦ by dsimp [u]; positivity
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hF_cd : ContDiff ℝ ∞ F := contDiff_const.mul (hu_cd.log fun x ↦ (hu_pos x).ne')
  have hlam_cd : ContDiff ℝ ∞ lam :=
    contDiff_const.mul (contDiff_const.div hu_cd fun x ↦ (hu_pos x).ne')
  have hF_fd (x : EuclideanSpace ℝ (Fin 4)) :
      HasFDerivAt F ((a * k / u x) • innerSL ℝ x) x := by
    have hl := (Real.hasDerivAt_log (hu_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_quad_weight x)
    simpa [F, a, u, smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hl.const_mul a
  have hgrad_eq (x : EuclideanSpace ℝ (Fin 4)) : mgradient (𝓡 4) F x = (a * k / u x) • x := by
    rw [mgradient_eq_gradient, gradient, (hF_fd x).fderiv, map_smul, toDual_symm_innerSL]
  have hgrad_fd (x : EuclideanSpace ℝ (Fin 4)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (a * k / u y) • y)
        (((-(a * k ^ 2 / u x ^ 2)) • innerSL ℝ x).smulRight x +
          (a * k / u x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x := by
    have hinv : HasFDerivAt (fun y ↦ (u y)⁻¹) ((-(u x ^ 2)⁻¹) • (k • innerSL ℝ x)) x :=
      (hasDerivAt_inv (hu_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_quad_weight x)
    have hcoeff : HasFDerivAt (fun y ↦ a * k / u y)
        ((-(a * k ^ 2 / u x ^ 2)) • innerSL ℝ x) x := by
      have hm := hinv.const_mul (a * k)
      rw [show (fun y ↦ a * k * (u y)⁻¹) = (fun y ↦ a * k / u y) from
        funext fun y ↦ (div_eq_mul_inv _ _).symm] at hm
      convert hm using 1
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
    simpa [add_comm] using hcoeff.fun_smul (hasFDerivAt_id x)
  have hhess (x : EuclideanSpace ℝ (Fin 4)) (v w : TangentSpace (𝓡 4) x) :
      hessian (𝓡 4) F x v w = (a * k / u x) * inner ℝ v w - (a * k ^ 2 / u x ^ 2) *
        (inner ℝ x (NormedSpace.fromTangentSpace x v) *
          inner ℝ x (NormedSpace.fromTangentSpace x w)) := by
    rw [hessian_def]
    have hm : mgradient (𝓡 4) F = fun y ↦ (a * k / u y) • y := funext hgrad_eq
    have hd : DifferentiableAt ℝ (mgradient (𝓡 4) F) x := hm ▸ (hgrad_fd x).differentiableAt
    have hv : v = (tangentSpaceCastModel (𝓡 4) x).symm (NormedSpace.fromTangentSpace x v) :=
      ((tangentSpaceCastModel (𝓡 4) x).symm_apply_apply v).symm
    have hconn := leviCivitaConnection_eq_fderiv_model_space hd (NormedSpace.fromTangentSpace x v)
    rw [hv, inner_tangentSpace_vectorSpace]
    change inner ℝ (tangentSpaceCastModel (𝓡 4) x _) _ = _
    rw [hconn, hm, (hgrad_fd x).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
      inner_smul_left, starRingEnd_apply, star_trivial, ← hv]
    rw [← inner_tangentSpace_vectorSpace v w]; ring
  refine ⟨⟨fun h0 ↦ hβ (by rcases h0 with ⟨_, rfl, _⟩; rfl),
    contMDiff_iff_contDiff.mpr hF_cd, contMDiff_iff_contDiff.mpr hlam_cd, fun x v w ↦ ?_⟩, ?_⟩
  · have hmv (z : TangentSpace (𝓡 4) x) :
        mvfderiv (𝓡 4) F x z = (a * k / u x) * inner ℝ x (NormedSpace.fromTangentSpace x z) := by
      rw [mvfderiv_eq_fderiv, (hF_fd x).fderiv]; simp [innerSL_apply_apply]
    have hcoeff_cancel : β * (-(a * k ^ 2 / u x ^ 2)) + μ * (a * k / u x) ^ 2 = 0 := by
      have hμ : μ = -β * c := by
        have := congrArg (· * β) hc_eq; field_simp [hβ] at this; linarith
      rw [hμ]; dsimp only [a]; field_simp [hc, (hu_pos x).ne']; ring
    rw [zero_mul, zero_add, scalarCurvature_leviCivitaConnection_model_space, mul_zero, zero_add,
      hhess, hmv v, hmv w]
    dsimp only [lam, a]
    have hmul : β * ((a * k / u x) * inner ℝ v w - (a * k ^ 2 / u x ^ 2) *
          (inner ℝ x (NormedSpace.fromTangentSpace x v) *
            inner ℝ x (NormedSpace.fromTangentSpace x w))) +
        ((a * k / u x) * inner ℝ x (NormedSpace.fromTangentSpace x v)) *
          ((a * k / u x) * inner ℝ x (NormedSpace.fromTangentSpace x w)) * μ =
        (β * (a * k / u x)) * inner ℝ v w +
          (β * (-(a * k ^ 2 / u x ^ 2)) + μ * (a * k / u x) ^ 2) *
            (inner ℝ x (NormedSpace.fromTangentSpace x v) *
              inner ℝ x (NormedSpace.fromTangentSpace x w)) := by ring
    rw [hmul, hcoeff_cancel, zero_mul, add_zero]; dsimp only [a]; ring
  · refine ⟨0, EuclideanSpace.single 0 1, fun heq ↦ ?_⟩
    have hlog_eq : Real.log u₀ = Real.log (u₀ + k / 2) := by
      simpa [F, a, hc, PiLp.norm_single] using heq
    have hlog_lt := Real.log_lt_log hu₀ (by linarith : u₀ < u₀ + k / 2)
    linarith

/-! ### 3. Public disproof theorems (standard Lean axioms only) -/

/-- Disproof of literal Theorem 1.1(III) (`main.tex:177`): flat Kähler `ℝ⁴` (`m = 2 > 1`) admits
a non-trivial complete gradient Einstein-type structure with `α = 0` and `β * μ < 0`
(`β = 1, μ = -1`, `F(x) = -Real.log (1 + (1 / 2) * ‖x‖ ^ 2)`). -/
theorem counterexample_theorem_main_part_III :
    ∃ (F lam : EuclideanSpace ℝ (Fin 4) → ℝ),
      (1 : ℝ) * (-1 : ℝ) < 0 ∧
      stdKahlerJ4.IsKahlerStructure ∧
      IsGradientEinsteinType (𝓡 4) 0 1 (-1) 0 F lam ∧
      IsNontrivialPotential F := by
  have h := isGradientEinsteinType_log_quad (u₀ := 1) (k := 1) (c := 1) (β := 1) (μ := -1)
    (ρ := 0) one_pos one_pos one_ne_zero one_ne_zero (by norm_num)
  exact ⟨_, _, by norm_num, isKahlerStructure_stdKahlerJ4, h.1, h.2⟩

/-- Negated universal form of literal Theorem 1.1(III) (`main.tex:177`): the statement that every
complete `2m`-dimensional (`m > 1`) gradient Einstein-type Kähler manifold with `α = 0` and
`β * μ < 0` has trivial potential is false. -/
theorem not_theorem_main_part_III_literal :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
        [IsManifold I ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
        (m : ℕ), 1 < m → Module.finrank ℝ E = 2 * m →
        (∀ x : M, IsGeodesicallyCompleteAt I M x) →
        ∀ (J : SmoothAlmostComplexStructure I M), J.IsKahlerStructure →
        ∀ (β μ ρ : ℝ) (F lam : M → ℝ),
          β * μ < 0 → IsGradientEinsteinType I 0 β μ ρ F lam → ¬ IsNontrivialPotential F) := by
  intro hAll
  obtain ⟨F, lam, hneg, hK, hGET, hnt⟩ := counterexample_theorem_main_part_III
  exact hAll (𝓡 4) 2 (by norm_num) (by simp)
    (fun x ↦ isGeodesicallyCompleteAt_model_space x) stdKahlerJ4 hK 1 (-1) 0 F lam hneg hGET hnt

/-- Disproof of the literal `a > 0` restriction in Theorem 1.1(II)(B) (`main.tex:174`): on flat
Kähler `ℝ⁴`, `F(x) = -‖x‖ ^ 2` defines a non-trivial gradient Yamabe soliton (`λ = -2`, `μ = 0`)
that admits neither a `Φ`-pulled-back `a * ‖x‖ ^ 2 + b` representation with `a > 0` nor an
isometric product splitting `ℝ × N` with affine potential. -/
theorem counterexample_theorem_main_part_II_B_pos :
    ∃ (F : EuclideanSpace ℝ (Fin 4) → ℝ),
      stdKahlerJ4.IsKahlerStructure ∧
      IsGradientYamabeSoliton (𝓡 4) F (-2) ∧
      IsNontrivialPotential F ∧
      ¬ (∃ (Φ : RiemannianIsometry (𝓡 4) (𝓡 4)
            (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))) (a b : ℝ),
          0 < a ∧ ∀ x, F (Φ x) = a * ‖x‖ ^ 2 + b) ∧
      ¬ (∃ (N : Type) (_ : TopologicalSpace N)
            (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
            (_ : IsManifold (𝓡 3) 2 N)
            (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 3) y))
            (_ : IsContMDiffRiemannianBundle (𝓡 3) 2 (EuclideanSpace ℝ (Fin 3))
              (fun y : N ↦ TangentSpace (𝓡 3) y))
            (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
              (ℝ × N) (EuclideanSpace ℝ (Fin 4)))
            (a b : ℝ),
          ∀ (r : ℝ) (y : N), F (Φ (r, y)) = a * r + b) := by
  let F : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ (-1 : ℝ) * ‖x‖ ^ 2
  have hF_sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ F :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hhess (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
      hessian (𝓡 4) F x u v = -2 * inner ℝ u v := by
    rw [hessian_smul_norm_sq_euc4 (-1) x u v]; ring
  have hYam : IsGradientYamabeSoliton (𝓡 4) F (-2) := by
    refine ⟨by simp, hF_sm, contMDiff_const, fun x u v ↦ ?_⟩
    rw [zero_mul, zero_add, one_mul, hhess, mul_zero, add_zero,
      scalarCurvature_leviCivitaConnection_model_space, one_mul, zero_add]
  have hno_pos : ¬ (∃ (Φ : RiemannianIsometry (𝓡 4) (𝓡 4)
        (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))) (a b : ℝ),
      0 < a ∧ ∀ x, F (Φ x) = a * ‖x‖ ^ 2 + b) := by
    rintro ⟨Φ, a, b, ha, hΦ⟩
    let y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (Real.sqrt (max 0 (-b) + 1))
    have hy : F (Φ (Φ.symm y)) = a * ‖Φ.symm y‖ ^ 2 + b := hΦ (Φ.symm y)
    rw [Φ.apply_symm_apply] at hy
    have hyn : ‖y‖ ^ 2 = max 0 (-b) + 1 := by
      simp only [y, PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (by positivity)
    have hle : b ≤ a * ‖Φ.symm y‖ ^ 2 + b :=
      le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _))
    have hFy : F y = -‖y‖ ^ 2 := by simp [F]
    linarith [le_max_right (0 : ℝ) (-b)]
  have hno_prod : ¬ (∃ (N : Type) (_ : TopologicalSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
        (_ : IsManifold (𝓡 3) 2 N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 3) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 3) 2 (EuclideanSpace ℝ (Fin 3))
          (fun y : N ↦ TangentSpace (𝓡 3) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
          (ℝ × N) (EuclideanSpace ℝ (Fin 4)))
        (a b : ℝ),
      ∀ (r : ℝ) (y : N), F (Φ (r, y)) = a * r + b) := by
    rintro ⟨N, _, _, _, _, _, Φ, a, b, haff⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 3) 1 (EuclideanSpace ℝ (Fin 3))
        (fun y : N ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    let _ : IsManifold (𝓡 4) 2 (EuclideanSpace ℝ (Fin 4)) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 4) 1 (EuclideanSpace ℝ (Fin 4))
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by norm_num)
    let e0 : TangentSpace (𝓡 4) (0 : EuclideanSpace ℝ (Fin 4)) :=
      (tangentSpaceCastModel (𝓡 4) 0).symm (EuclideanSpace.single 0 1)
    have hzero := hessian_eq_zero_of_prod_isometry_affine Φ (hF_sm.of_le (by simp)) haff 0 e0 e0
    have hval := hhess 0 e0 e0
    have he0 : inner ℝ e0 e0 = (1 : ℝ) := by
      rw [inner_tangentSpace_vectorSpace, real_inner_self_eq_norm_sq]
      simp [e0, NormedSpace.fromTangentSpace, PiLp.norm_single]
    rw [hzero, he0] at hval; norm_num at hval
  exact ⟨F, isKahlerStructure_stdKahlerJ4, hYam,
    isNontrivialPotential_smul_norm_sq_euc4 (by norm_num), hno_pos, hno_prod⟩

/-- Disproof of the literal unscaled warping formula `ψ(r) = F'(r) e^{-c F(r)}` in Theorem 1.1(IV)
(`main.tex:181-182`): on flat Kähler `ℝ⁴`, `F(x) = Real.log (1 + ‖x‖ ^ 2)` solves the same-sign
(`β = 1, μ = 1`, `c = -1`) equation with radial profile `f(r) = Real.log (1 + r ^ 2)` satisfying
`f'(r) e^{-c f(r)} = 2 * r`, so `f'(1) e^{-c f(1)} = 2 ≠ 1`. -/
theorem counterexample_theorem_main_part_IV_warping_scale :
    ∃ (F lam : EuclideanSpace ℝ (Fin 4) → ℝ) (f : ℝ → ℝ),
      stdKahlerJ4.IsKahlerStructure ∧
      IsGradientEinsteinType (𝓡 4) 0 1 1 0 F lam ∧
      IsNontrivialPotential F ∧
      (∀ x, F x = f ‖x‖) ∧
      (∀ r : ℝ, deriv f r * Real.exp (-(-1 : ℝ) * f r) = 2 * r) ∧
      deriv f 1 * Real.exp (-(-1 : ℝ) * f 1) ≠ 1 := by
  have h := isGradientEinsteinType_log_quad (u₀ := 1) (k := 2) (c := -1) (β := 1) (μ := 1)
    (ρ := 0) one_pos two_pos one_ne_zero (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun r ↦ Real.log (1 + r ^ 2)
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin 4),
      (-(1 / (-1 : ℝ)) * Real.log (1 + (2 / 2 : ℝ) * ‖x‖ ^ 2)) = f ‖x‖ := fun x ↦ by simp [f]
  have hderiv : ∀ r : ℝ, deriv f r * Real.exp (-(-1 : ℝ) * f r) = 2 * r := fun r ↦ by
    have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hd_arg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    have hd_f : HasDerivAt f ((1 + r ^ 2)⁻¹ * (2 * r)) r := by
      change HasDerivAt (Real.log ∘ fun t : ℝ ↦ 1 + t ^ 2) _ r
      exact (Real.hasDerivAt_log hpos.ne').comp r hd_arg
    rw [hd_f.deriv]; simp only [f, neg_neg, one_mul, Real.exp_log hpos]; field_simp [hpos.ne']
  refine ⟨_, _, f, isKahlerStructure_stdKahlerJ4, h.1, h.2, hF_eq, hderiv, ?_⟩
  rw [hderiv 1]; norm_num

/-! ### 4. Public non-vacuity witnesses -/

/-- Non-vacuity witness for Theorem 1.1(II)(A) (`main.tex:172`): `F(x) = x 0` on flat Kähler
`ℝ⁴` satisfies `IsGradientEinsteinType (𝓡 4) 0 1 0 1 F (fun _ ↦ 0)`. -/
theorem witness_theorem_main_part_II_A :
    ∃ (F : EuclideanSpace ℝ (Fin 4) → ℝ),
      stdKahlerJ4.IsKahlerStructure ∧
      IsGradientEinsteinType (𝓡 4) 0 1 0 1 F (fun _ ↦ 0) ∧
      IsNontrivialPotential F := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let F : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hF_sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ F := contMDiff_iff_contDiff.mpr L.contDiff
  have hgrad : mgradient (𝓡 4) F = fun _ ↦ e₀ := funext fun x ↦ by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient]; change mvfderiv (𝓡 4) L x w = _
    rw [mvfderiv_eq_fderiv, L.fderiv]
    change (NormedSpace.fromTangentSpace x w : EuclideanSpace ℝ (Fin 4)) 0 =
      inner ℝ e₀ (tangentSpaceCastModel (𝓡 4) x w)
    dsimp only [e₀]; rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp [NormedSpace.fromTangentSpace]
  have hhess (x : EuclideanSpace ℝ (Fin 4)) (u v : TangentSpace (𝓡 4) x) :
      hessian (𝓡 4) F x u v = 0 := by
    rw [hessian_def, hgrad]
    have hu : u = (tangentSpaceCastModel (𝓡 4) x).symm (tangentSpaceCastModel (𝓡 4) x u) :=
      ((tangentSpaceCastModel (𝓡 4) x).symm_apply_apply u).symm
    have hcov : leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (fun _ ↦ e₀) x u = 0 := by
      apply (tangentSpaceCastModel (𝓡 4) x).injective
      rw [hu, leviCivitaConnection_eq_fderiv_model_space (differentiableAt_const e₀)]; simp
    rw [hcov, inner_zero_left]
  refine ⟨F, isKahlerStructure_stdKahlerJ4,
    ⟨by simp, hF_sm, contMDiff_const, fun x u v ↦ ?_⟩, ⟨0, e₀, by simp [F, e₀]⟩⟩
  rw [zero_mul, zero_add, one_mul, hhess, mul_zero, add_zero,
    scalarCurvature_leviCivitaConnection_model_space, one_mul, zero_add, zero_mul]

/-- Non-vacuity witnesses on flat Kähler `ℝ⁴` for Corollary 1.4(1)-(4) (`main.tex:506-517`) and
the same-sign Theorem 1.1(IV) regime (`β = 1, μ = 1`, `F(x) = Real.log (1 + (1 / 2) * ‖x‖ ^ 2)`).
For the gradient `2`-Yamabe soliton (`β = 1 / 6`), `ν = 1` pairs with `F(x) = -3 * ‖x‖ ^ 2`. -/
theorem witness_solitons_corollary_four :
    stdKahlerJ4.IsKahlerStructure ∧
    (∃ (F : EuclideanSpace ℝ (Fin 4) → ℝ) (lam : ℝ),
      IsGradientYamabeSoliton (𝓡 4) F lam ∧
      IsNontrivialPotential F ∧
      (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).scalarCurvature 0 ≠ -lam) ∧
    (∃ (F lam : EuclideanSpace ℝ (Fin 4) → ℝ),
      IsGradientAlmostYamabeSoliton (𝓡 4) F lam ∧
      IsNontrivialPotential F ∧
      (leviCivitaConnection (𝓡 4) (EuclideanSpace ℝ (Fin 4))).scalarCurvature 0 ≠ -lam 0) ∧
    (∃ (F : EuclideanSpace ℝ (Fin 4) → ℝ) (nu : ℝ),
      IsGradientKYamabeSoliton (𝓡 4) 2 F nu ∧
      IsNontrivialPotential F ∧
      kthSchoutenCurvature (𝓡 4) 2 (0 : EuclideanSpace ℝ (Fin 4)) ≠ nu) ∧
    (∃ (F lam : EuclideanSpace ℝ (Fin 4) → ℝ),
      IsGradientConformalSoliton (𝓡 4) F lam ∧
      IsNontrivialPotential F ∧
      lam 0 ≠ 0) ∧
    (∃ (F lam : EuclideanSpace ℝ (Fin 4) → ℝ),
      (0 : ℝ) < 1 * 1 ∧
      IsGradientEinsteinType (𝓡 4) 0 1 1 0 F lam ∧
      IsNontrivialPotential F) := by
  let Fhalf : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hFhalf_sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ Fhalf :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hFhalf_nt := isNontrivialPotential_smul_norm_sq_euc4 (a := 1 / 2) (by norm_num)
  have hYam : IsGradientYamabeSoliton (𝓡 4) Fhalf 1 := by
    refine ⟨by simp, hFhalf_sm, contMDiff_const, fun x u v ↦ ?_⟩
    rw [zero_mul, zero_add, one_mul, hessian_smul_norm_sq_euc4 (1 / 2), mul_zero, add_zero,
      scalarCurvature_leviCivitaConnection_model_space]; ring
  have hConf : IsGradientConformalSoliton (𝓡 4) Fhalf (fun _ ↦ 1) := by
    refine ⟨by simp, hFhalf_sm, contMDiff_const, fun x u v ↦ ?_⟩
    rw [zero_mul, zero_add, one_mul, hessian_smul_norm_sq_euc4 (1 / 2), mul_zero, add_zero,
      scalarCurvature_leviCivitaConnection_model_space]; ring
  let Fk : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ (-3 : ℝ) * ‖x‖ ^ 2
  have hFk_sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ Fk :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hFk_lam_sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ kthSchoutenCurvature (𝓡 4) 2 x - 1) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 4) ↦ kthSchoutenCurvature (𝓡 4) 2 x - 1) =
        fun _ ↦ (-1 : ℝ) from funext fun x ↦ by
      rw [kthSchoutenCurvature_euclidean_four_witness (by norm_num) x, zero_sub]]
    exact contMDiff_const
  have hKYam : IsGradientKYamabeSoliton (𝓡 4) 2 Fk 1 := by
    refine ⟨by norm_num, hFk_sm, hFk_lam_sm, fun x u v ↦ ?_⟩
    dsimp only
    rw [zero_mul, zero_add, hessian_smul_norm_sq_euc4 (-3), mul_zero, add_zero,
      scalarCurvature_leviCivitaConnection_model_space, mul_zero, zero_add,
      kthSchoutenCurvature_euclidean_four_witness (k := 2) (by norm_num) x,
      finrank_euclideanSpace_fin]
    norm_num; ring
  have hIV := isGradientEinsteinType_log_quad (u₀ := 1) (k := 1) (c := -1) (β := 1) (μ := 1)
    (ρ := 0) one_pos one_pos one_ne_zero (by norm_num) (by norm_num)
  refine ⟨isKahlerStructure_stdKahlerJ4,
    ⟨Fhalf, 1, hYam, hFhalf_nt, by
      rw [scalarCurvature_leviCivitaConnection_model_space]; norm_num⟩,
    ⟨Fhalf, fun _ ↦ 1, hYam, hFhalf_nt, by
      rw [scalarCurvature_leviCivitaConnection_model_space]; norm_num⟩,
    ⟨Fk, 1, hKYam, isNontrivialPotential_smul_norm_sq_euc4 (a := -3) (by norm_num), by
      rw [kthSchoutenCurvature_euclidean_four_witness (by norm_num)]; norm_num⟩,
    ⟨Fhalf, fun _ ↦ 1, hConf, hFhalf_nt, by norm_num⟩,
    ⟨_, _, by norm_num, hIV.1, hIV.2⟩⟩

end Papers.arxiv_2503_19596

end
