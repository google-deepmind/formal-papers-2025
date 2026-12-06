module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2510_05409.DirectionalPoincare
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.RepresentationTheory.Compact.UnitaryModel

import PaperLib.RepresentationTheory.Continuous.CompactLieCartan
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Exponential.Generation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Infinitesimal Symbols of Left-Invariant Vector Fields and Greenfield--Wallach Torus Rigidity

This module connects the Fourier-multiplier symbol calculus of Section 3.1
(`Papers.arxiv_2510_05409.DirectionalPoincare`) to genuine real left-invariant vector fields
`Y : LeftInvariantDerivation 𝓘(ℝ, E) G` on a compact connected Hausdorff smooth Lie group `G`,
and proves Greenfield--Wallach torus rigidity (`greenfield_wallach_torus_rigidity`), the sufficiency
direction of Proposition 3.1 (`directional_poincare_meanZero_mpr`), and Corollary 3.2
(`coro_poincare_implies_torus`) unconditionally under standard Lean axioms:

1. **Infinitesimal representations and matrix symbols (`lieVectorFieldSymbol`)**:
   For any finite-dimensional norm-continuous complex representation `π : ContRepresentation ℂ G V`
   of a compact Hausdorff smooth Lie group `G`, Cartan convolution smoothing
   (`ContRepresentation.mdifferentiableAt_one`) together with smoothness of one-parameter subgroups
   (`contMDiff_oneParameterSubgroup`) yields the infinitesimal differential
   `infinitesimalRep π Y = \left.\frac{d}{dt}\right|_{t=0} \pi(\exp(tY))`. Evaluating in the
   canonical orthonormal basis `(models i).basis` defines the matrix symbol
   `lieVectorFieldSymbol models Y i`, which is skew-Hermitian
   (`lieVectorFieldSymbol_skew_hermitian`) and vanishes on the trivial representation
   (`lieVectorFieldSymbol_trivial`).
2. **Greenfield--Wallach torus rigidity (`greenfield_wallach_torus_rigidity`)**:
   If a real left-invariant vector field `Y` on a compact connected Hausdorff smooth Lie group `G`
   satisfies `\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for all
   non-trivial `[\xi] \ne [\mathbf{1}_G]` (so `d\xi(Y)` is injective on every non-trivial
   irreducible unitary representation), then `G` is commutative (`IsMulCommutative G`) and every
   irreducible unitary representation of `G` has dimension `1` (Greenfield--Wallach, *Topology* 12
   (1973), 247--253).
3. **Unconditional Proposition 3.1 and Corollary 3.2 (`directional_poincare_meanZero_mpr`,
   `directional_poincare_meanZero_iff`, `coro_poincare_implies_torus`)**:
   Combining `greenfield_wallach_torus_rigidity` with `directional_poincare_meanZero_mp` and
   `directional_poincare_meanZero_of_dim_eq_one` establishes the full equivalence of Proposition 3.1
   (`main.tex:279`) and the torus rigidity corollary
   (Corollary 3.2, `main.tex:331`) unconditionally.

## Main declarations

* `Papers.arxiv_2510_05409.infinitesimalRep`
* `Papers.arxiv_2510_05409.lieVectorFieldSymbol`,
  `Papers.arxiv_2510_05409.lieVectorFieldSymbol_skew_hermitian`,
  `Papers.arxiv_2510_05409.lieVectorFieldSymbol_trivial`,
  `Papers.arxiv_2510_05409.lieRealVectorFieldSymbol`
* `Papers.arxiv_2510_05409.greenfield_wallach_torus_rigidity`
* `Papers.arxiv_2510_05409.directional_poincare_meanZero_mpr`,
  `Papers.arxiv_2510_05409.directional_poincare_meanZero_iff`,
  `Papers.arxiv_2510_05409.coro_poincare_implies_torus`

## Source correspondence

* `main.tex`:
  * Section 2: matrix symbol `\sigma_Y(\xi) = d\xi(Y)` of a real
    left-invariant vector field `Y` (`lieVectorFieldSymbol`, `lieVectorFieldSymbol_skew_hermitian`).
  * Proposition 3.1: `directional_poincare_meanZero_mpr`,
    `directional_poincare_meanZero_iff`.
  * Corollary 3.2: `greenfield_wallach_torus_rigidity`,
    `coro_poincare_implies_torus`.
-/

public section

open Manifold MeasureTheory Matrix TauCeti
open scoped ContDiff InnerProductSpace BigOperators

namespace Papers.arxiv_2510_05409

/-! ### 1. Infinitesimal representation and matrix symbol of a left-invariant vector field -/

section InfinitesimalSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The curve `t ↦ lieExp (t • X)` is manifold-differentiable at `t = 0`. -/
private theorem mdifferentiableAt_lieExp_smul_zero (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => lieExp (I := 𝓘(ℝ, E)) (t • X)) 0 := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => lieExp (I := 𝓘(ℝ, E)) (t • X)) := by
    simpa only [oneParameterSubgroup_apply] using
      contMDiff_oneParameterSubgroup (I := 𝓘(ℝ, E)) X
  exact hγ.mdifferentiableAt (by simp)

/-- For a norm-continuous finite-dimensional complex representation `π` of a compact Lie group `G`,
the map `t ↦ π (lieExp (t • X))` is differentiable at `t = 0`. -/
theorem differentiableAt_comp_lieExp_smul [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    DifferentiableAt ℝ (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X))) 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) π 1 :=
    π.mdifferentiableAt_one hπ
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t : ℝ => lieExp (I := 𝓘(ℝ, E)) (t • X)) 0 :=
    mdifferentiableAt_lieExp_smul_zero X
  have h0 : lieExp (I := 𝓘(ℝ, E)) ((0 : ℝ) • X) = (1 : G) := by
    rw [zero_smul, lieExp_zero]
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V →L[ℂ] V)
      (π ∘ fun t : ℝ => lieExp (I := 𝓘(ℝ, E)) (t • X)) 0 :=
    (h0.symm ▸ h1).comp 0 h2
  exact mdifferentiableAt_iff_differentiableAt.mp hcomp

/-- Infinitesimal representation `dπ(X) = \left.\frac{d}{dt}\right|_{t=0} \pi(\exp(tX))` of a
left-invariant vector field `X` in a continuous complex representation `π`. -/
noncomputable def infinitesimalRep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : ContRepresentation ℂ G V)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) : V →L[ℂ] V :=
  deriv (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X))) 0

/-- Definitional unfolding of `infinitesimalRep`. -/
theorem infinitesimalRep_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : ContRepresentation ℂ G V)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep π X = deriv (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X))) 0 :=
  (rfl)

/-- Derivative at `t = 0` of `t ↦ π (lieExp (t • X))`. -/
theorem hasDerivAt_comp_lieExp_smul [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    HasDerivAt (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X))) (infinitesimalRep π X) 0 :=
  (differentiableAt_comp_lieExp_smul π hπ X).hasDerivAt

/-- Pointwise derivative at `t = 0` of `t ↦ π (lieExp (t • X)) v`. -/
theorem hasDerivAt_comp_lieExp_smul_apply [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (v : V) :
    HasDerivAt (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X)) v)
      (infinitesimalRep π X v) 0 := by
  let ev : (V →L[ℂ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_comp_lieExp_smul π hπ X)

/-- `infinitesimalRep` intertwines equivalent continuous representations. -/
theorem infinitesimalRep_congr [CompactSpace G]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (e : V ≃L[ℂ] W) (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (v : V) :
    infinitesimalRep (ContinuousLinearEquiv.congr e π) X (e v) = e (infinitesimalRep π X v) := by
  have h1 := hasDerivAt_comp_lieExp_smul_apply
    (ContinuousLinearEquiv.congr e π) (ContinuousLinearEquiv.continuous_congr e hπ) X (e v)
  have h2 := (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_comp_lieExp_smul_apply π hπ X v)
  have hfun : (fun t : ℝ => ContinuousLinearEquiv.congr e π (lieExp (I := 𝓘(ℝ, E)) (t • X)) (e v)) =
      (⇑(e.toContinuousLinearMap.restrictScalars ℝ) ∘
        fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X)) v) := by
    funext t
    simp
  rw [hfun] at h1
  exact h1.unique h2

/-- `infinitesimalRep` restricts cleanly to an invariant subspace. -/
theorem infinitesimalRep_subrepresentation_apply [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (U : Submodule ℂ V) (hU : ∀ g, ∀ u ∈ U, π g u ∈ U)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (u : U) :
    ((infinitesimalRep (ContRepresentation.subrepresentation π U hU) X u : U) : V) =
      infinitesimalRep π X (u : V) := by
  have h1 := (U.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_comp_lieExp_smul_apply (ContRepresentation.subrepresentation π U hU)
      (ContRepresentation.continuous_subrepresentation hπ) X u)
  have h2 := hasDerivAt_comp_lieExp_smul_apply π hπ X (u : V)
  have hfun : (⇑(U.subtypeL.restrictScalars ℝ) ∘ fun t : ℝ =>
      ContRepresentation.subrepresentation π U hU (lieExp (I := 𝓘(ℝ, E)) (t • X)) u) =
      (fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • X)) (u : V)) := by
    funext t
    exact ContRepresentation.coe_subrepresentation_apply _ _
  rw [hfun] at h1
  exact h1.unique h2

/-- If `π (lieExp (t • X)) v = v` for all `t : ℝ`, then `infinitesimalRep π X v = 0`. -/
theorem infinitesimalRep_apply_eq_zero_of_fixed [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) {v : V}
    (hfix : ∀ t : ℝ, π (lieExp (I := 𝓘(ℝ, E)) (t • X)) v = v) :
    infinitesimalRep π X v = 0 := by
  have h1 := hasDerivAt_comp_lieExp_smul_apply π hπ X v
  simp_rw [hfix] at h1
  exact h1.unique (hasDerivAt_const 0 v)

/-- For a unitary representation `π`, `infinitesimalRep π X` is skew-adjoint:
`\langle d\pi(X)v, w\rangle + \langle v, d\pi(X)w\rangle = 0`. -/
theorem isSkewAdjoint_infinitesimalRep [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {π : ContRepresentation ℂ G V} (hπ : Continuous π)
    (hu : ContRepresentation.IsUnitary π) (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (v w : V) :
    ⟪infinitesimalRep π X v, w⟫_ℂ + ⟪v, infinitesimalRep π X w⟫_ℂ = 0 := by
  have h1 := (hasDerivAt_comp_lieExp_smul_apply π hπ X v).inner ℂ
    (hasDerivAt_comp_lieExp_smul_apply π hπ X w)
  have hconst : (fun t : ℝ =>
      ⟪π (lieExp (I := 𝓘(ℝ, E)) (t • X)) v, π (lieExp (I := 𝓘(ℝ, E)) (t • X)) w⟫_ℂ) =
      fun _ : ℝ => ⟪v, w⟫_ℂ := by
    funext t
    exact hu.inner_map_map _ v w
  rw [hconst] at h1
  have h0 : π (lieExp (I := 𝓘(ℝ, E)) ((0 : ℝ) • X)) = 1 := by
    rw [zero_smul, lieExp_zero, map_one]
  rw [h0, one_apply_eq_self, one_apply_eq_self] at h1
  have huniq := h1.unique (hasDerivAt_const 0 ⟪v, w⟫_ℂ)
  rwa [add_comm] at huniq

/-- Global matrix symbol `\sigma_Y(\xi) = d\xi(Y)` of a real left-invariant vector field
`Y : LeftInvariantDerivation 𝓘(ℝ, E) G` in the canonical orthonormal basis of each model
`(models i).basis`. -/
noncomputable def lieVectorFieldSymbol {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) :
    Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ :=
  LinearMap.toMatrix (models i).basis.toBasis (models i).basis.toBasis
    (infinitesimalRep (models i).rep Y).toLinearMap

/-- Definitional unfolding of `lieVectorFieldSymbol`. -/
theorem lieVectorFieldSymbol_def {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) :
    lieVectorFieldSymbol models Y i =
      LinearMap.toMatrix (models i).basis.toBasis (models i).basis.toBasis
        (infinitesimalRep (models i).rep Y).toLinearMap :=
  (rfl)

/-- Entry formula `(lieVectorFieldSymbol models Y i) r c = (infinitesimalRep (models i).rep Y
((models i).basis c)) r`. -/
theorem lieVectorFieldSymbol_apply {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) (r c : Fin (models i).dim) :
    lieVectorFieldSymbol models Y i r c =
      infinitesimalRep (models i).rep Y ((models i).basis c) r := by
  simp [lieVectorFieldSymbol_def, LinearMap.toMatrix_apply, TauCeti.IrrepModel.basis_def,
    EuclideanSpace.basisFun_repr]

/-- `Matrix.toEuclideanLin (lieVectorFieldSymbol models Y i)` agrees with
`infinitesimalRep (models i).rep Y`. -/
theorem toEuclideanLin_lieVectorFieldSymbol {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι)
    (v : EuclideanSpace ℂ (Fin (models i).dim)) :
    Matrix.toEuclideanLin (lieVectorFieldSymbol models Y i) v =
      infinitesimalRep (models i).rep Y v := by
  ext r
  have hv : v = ∑ c : Fin (models i).dim,
      ((models i).basis.repr v c) • (models i).basis c :=
    ((models i).basis.sum_repr v).symm
  have hrhs : (infinitesimalRep (models i).rep Y v) r =
      ∑ c : Fin (models i).dim,
        (lieVectorFieldSymbol models Y i r c) * (v.ofLp c) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, lieVectorFieldSymbol_apply, TauCeti.IrrepModel.basis_def,
      EuclideanSpace.basisFun_repr]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact mul_comm _ _
  rw [hrhs]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private theorem infinitesimalRep_eq_mfderiv [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (Z : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep π Z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) π 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
          BoundarylessManifold.isInteriorPoint Z) := by
  let v := leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    BoundarylessManifold.isInteriorPoint Z
  have h1 := (π.mdifferentiableAt_one hπ).hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero v
  have hfun : (fun t : ℝ => π (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (t • v))) =
      fun t : ℝ => π (lieExp (I := 𝓘(ℝ, E)) (t • Z)) := by
    funext t
    rw [lieExp_eq_mulInvariantExp, map_smul]
  rw [hfun] at h1
  exact (hasDerivAt_comp_lieExp_smul π hπ Z).unique h1

/-- `infinitesimalRep` is additive in the left-invariant vector field. -/
theorem infinitesimalRep_add [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (X Y : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep π (X + Y) = infinitesimalRep π X + infinitesimalRep π Y := by
  rw [infinitesimalRep_eq_mfderiv π hπ (X + Y), infinitesimalRep_eq_mfderiv π hπ X,
    infinitesimalRep_eq_mfderiv π hπ Y, map_add, map_add]
  ext v; rfl

/-- `infinitesimalRep` is `ℝ`-homogeneous in the left-invariant vector field. -/
theorem infinitesimalRep_smul [CompactSpace G]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (c : ℝ) (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    infinitesimalRep π (c • X) = c • infinitesimalRep π X := by
  rw [infinitesimalRep_eq_mfderiv π hπ (c • X), infinitesimalRep_eq_mfderiv π hπ X, map_smul,
    map_smul]
  ext v; rfl

/-- `lieVectorFieldSymbol` is additive in the left-invariant vector field. -/
theorem lieVectorFieldSymbol_add [CompactSpace G]
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (X Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) :
    lieVectorFieldSymbol models (X + Y) i =
      lieVectorFieldSymbol models X i + lieVectorFieldSymbol models Y i := by
  ext r c
  rw [Matrix.add_apply, lieVectorFieldSymbol_apply, lieVectorFieldSymbol_apply,
    lieVectorFieldSymbol_apply, infinitesimalRep_add (models i).rep (models i).continuous_rep X Y,
    FunLike.coe_add, Pi.add_apply, PiLp.add_apply]

/-- `lieVectorFieldSymbol` is `ℝ`-homogeneous in the left-invariant vector field. -/
theorem lieVectorFieldSymbol_smul [CompactSpace G]
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (c : ℝ) (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) :
    lieVectorFieldSymbol models (c • X) i =
      (c : ℂ) • lieVectorFieldSymbol models X i := by
  ext r c'
  rw [Matrix.smul_apply, lieVectorFieldSymbol_apply, lieVectorFieldSymbol_apply,
    infinitesimalRep_smul (models i).rep (models i).continuous_rep c X,
    FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, Complex.coe_smul]

/-- The matrix symbol `\sigma_Y(\xi)` of a real left-invariant vector field `Y` is skew-Hermitian
on every unitary irreducible model: `\sigma_Y(\xi)^* = -\sigma_Y(\xi)`. -/
theorem lieVectorFieldSymbol_skew_hermitian [CompactSpace G]
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι) :
    (lieVectorFieldSymbol models Y i)ᴴ = -lieVectorFieldSymbol models Y i := by
  ext r c
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, lieVectorFieldSymbol_apply,
    lieVectorFieldSymbol_apply]
  have hskew := isSkewAdjoint_infinitesimalRep (models i).continuous_rep (models i).isUnitary Y
    ((models i).basis r) ((models i).basis c)
  have h1 : ⟪infinitesimalRep (models i).rep Y ((models i).basis r), (models i).basis c⟫_ℂ =
      star (infinitesimalRep (models i).rep Y ((models i).basis r) c) := by
    simp [TauCeti.IrrepModel.basis_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.basisFun_apply]
  have h2 : ⟪(models i).basis r, infinitesimalRep (models i).rep Y ((models i).basis c)⟫_ℂ =
      infinitesimalRep (models i).rep Y ((models i).basis c) r := by
    simp [TauCeti.IrrepModel.basis_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [h1, h2] at hskew
  exact eq_neg_of_add_eq_zero_left hskew

/-- The matrix symbol `\sigma_Y(\mathbf{1}_G)` vanishes on the trivial representation. -/
theorem lieVectorFieldSymbol_trivial [CompactSpace G]
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    lieVectorFieldSymbol models Y i₀ = 0 := by
  ext r c
  rw [Matrix.zero_apply, lieVectorFieldSymbol_apply]
  have h0 := infinitesimalRep_apply_eq_zero_of_fixed (models i₀).rep (models i₀).continuous_rep Y
    (v := (models i₀).basis c) fun t => by simp [hTriv]
  rw [h0]
  rfl

/-- Bundles `lieVectorFieldSymbol models Y` together with its order-`1` growth bound as a
`RealVectorFieldSymbol models ν i₀`. -/
noncomputable def lieRealVectorFieldSymbol [CompactSpace G]
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G)
    (ν : ι → ℝ) {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (hOrder : ∃ C > 0, ∀ i : ι,
      ‖(Matrix.toEuclideanLin (lieVectorFieldSymbol models Y i)).toContinuousLinearMap‖ ≤
        C * laplacianWeight (ν i) ^ (1 : ℝ)) :
    RealVectorFieldSymbol models ν i₀ where
  symbol := lieVectorFieldSymbol models Y
  bound := hOrder
  skew_hermitian := lieVectorFieldSymbol_skew_hermitian models Y
  symbol_trivial := lieVectorFieldSymbol_trivial models hTriv Y

/-- If `lieVectorFieldSymbol models Y i` has a nonzero kernel vector, then
`smallestSingularValue (lieVectorFieldSymbol models Y i) = 0`. -/
theorem smallestSingularValue_lieVectorFieldSymbol_eq_zero_of_ker {ι : Type*}
    (models : ι → TauCeti.IrrepModel ℂ G) (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) (i : ι)
    {v : EuclideanSpace ℂ (Fin (models i).dim)} (hv : v ≠ 0)
    (hker : infinitesimalRep (models i).rep Y v = 0) :
    smallestSingularValue (lieVectorFieldSymbol models Y i) = 0 := by
  have hle := smallestSingularValue_mul_norm_le (lieVectorFieldSymbol models Y i) v
  rw [toEuclideanLin_lieVectorFieldSymbol, hker, norm_zero] at hle
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact le_antisymm (nonpos_of_mul_nonpos_left hle hnorm_pos)
    (smallestSingularValue_nonneg _)

end InfinitesimalSymbol

/-- Complexified Lie algebra carrier `\mathfrak{g} \times \mathfrak{g}` with complex scalar
multiplication `(a + b i) \cdot (u, v) = (a u - b v, a v + b u)`. -/
private structure ComplexLieAlg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] where
  re : LeftInvariantDerivation 𝓘(ℝ, E) G
  im : LeftInvariantDerivation 𝓘(ℝ, E) G

/-! ### 2. Greenfield--Wallach torus rigidity (`greenfield_wallach_torus_rigidity`) -/

section GreenfieldWallach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- If `G` is commutative, every irreducible finite-dimensional complex representation model has
dimension `1` (by Schur's lemma on commuting operators over `ℂ`). -/
private theorem dim_eq_one_of_isMulCommutative (hcomm : IsMulCommutative G)
    (m : TauCeti.IrrepModel ℂ G) : m.dim = 1 := by
  let V := EuclideanSpace ℂ (Fin m.dim)
  have hdim_pos : 0 < m.dim := m.dim_pos
  have hfin_pos : 0 < Module.finrank ℂ V := by simpa [V] using hdim_pos
  have : Nontrivial V := Module.finrank_pos_iff.mp hfin_pos
  have hscalar : ∀ g : G, ∃ μ : ℂ, ∀ v : V, m.rep g v = μ • v := by
    intro g
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (m.rep g).toLinearMap
    let Eμ : Submodule ℂ V := Module.End.eigenspace (m.rep g).toLinearMap μ
    have hEμ_ne : Eμ ≠ ⊥ := hμ
    have hEμ_inv : ∀ h : G, ∀ v ∈ Eμ, m.rep h v ∈ Eμ := by
      intro h v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change (m.rep g) v = μ • v at hv
      have hhg : h * g = g * h := hcomm.is_comm.comm h g
      calc (m.rep g).toLinearMap (m.rep h v)
          = m.rep (g * h) v := by simp [map_mul]
        _ = m.rep (h * g) v := by rw [hhg]
        _ = m.rep h (m.rep g v) := by simp [map_mul]
        _ = m.rep h (μ • v) := by rw [hv]
        _ = μ • m.rep h v := map_smul _ _ _
    let σ : Subrepresentation m.rep.toRepresentation :=
      { toSubmodule := Eμ
        apply_mem_toSubmodule := fun h _ hv => hEμ_inv h _ hv }
    have hσ_ne : σ ≠ ⊥ := fun hbot => hEμ_ne (congrArg Subrepresentation.toSubmodule hbot)
    have hσ_top : σ = ⊤ := (m.isIrreducible.eq_bot_or_eq_top σ).resolve_left hσ_ne
    have hEμ_top : Eμ = ⊤ := congrArg Subrepresentation.toSubmodule hσ_top
    refine ⟨μ, fun v => ?_⟩
    have hv : v ∈ Eμ := hEμ_top ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let L : Submodule ℂ V := Submodule.span ℂ {v₀}
  have hL_ne : L ≠ ⊥ := by
    rw [ne_eq, Submodule.span_singleton_eq_bot]
    exact hv₀
  have hL_inv : ∀ g : G, ∀ w ∈ L, m.rep g w ∈ L := by
    intro g w hw
    obtain ⟨μ, hμ⟩ := hscalar g
    rw [hμ w]
    exact L.smul_mem μ hw
  let σL : Subrepresentation m.rep.toRepresentation :=
    { toSubmodule := L
      apply_mem_toSubmodule := fun g _ hw => hL_inv g _ hw }
  have hσL_ne : σL ≠ ⊥ := fun hbot => hL_ne (congrArg Subrepresentation.toSubmodule hbot)
  have hσL_top : σL = ⊤ := (m.isIrreducible.eq_bot_or_eq_top σL).resolve_left hσL_ne
  have hL_top : L = ⊤ := congrArg Subrepresentation.toSubmodule hσL_top
  have hfin_le : Module.finrank ℂ V ≤ 1 := by
    rw [← finrank_top, ← hL_top]
    exact (finrank_span_singleton hv₀).le
  have hdim_le : m.dim ≤ 1 := by simpa [V] using hfin_le
  omega

/-- If every pair of left-invariant derivations has zero Lie bracket, then the connected Lie group
`G` is commutative. -/
private theorem isMulCommutative_of_lie_eq_zero [T2Space G] [PreconnectedSpace G]
    (hlie : ∀ X Z : LeftInvariantDerivation 𝓘(ℝ, E) G, ⁅X, Z⁆ = 0) :
    IsMulCommutative G := by
  have hcomm_exp : ∀ X Z : LeftInvariantDerivation 𝓘(ℝ, E) G,
      Commute (lieExp (I := 𝓘(ℝ, E)) X) (lieExp (I := 𝓘(ℝ, E)) Z) :=
    fun X Z => TauCeti.Lie.commute_lieExp_of_lie_eq_zero (hlie X Z)
  have hcl_comm : IsMulCommutative
      (Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G)))) := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨X, rfl⟩ _ ⟨Z, rfl⟩ _
    exact hcomm_exp X Z
  have htop : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) = ⊤ :=
    TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := G)
  refine ⟨⟨fun g h => ?_⟩⟩
  have hg : g ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) :=
    htop ▸ Subgroup.mem_top g
  have hh : h ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) :=
    htop ▸ Subgroup.mem_top h
  exact congrArg Subtype.val (hcl_comm.is_comm.comm ⟨g, hg⟩ ⟨h, hh⟩)

private theorem ComplexLieAlg.ext_re_im {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace E' G'] [LieGroup 𝓘(ℝ, E') ∞ G']
    {x y : ComplexLieAlg E' G'} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

private noncomputable instance instAddCommGroupComplexLieAlg :
    AddCommGroup (ComplexLieAlg E G) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul z x := ⟨z • x.re, z • x.im⟩
  add_assoc _ _ _ := ComplexLieAlg.ext_re_im (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ComplexLieAlg.ext_re_im (zero_add _) (zero_add _)
  add_zero _ := ComplexLieAlg.ext_re_im (add_zero _) (add_zero _)
  nsmul_zero _ := ComplexLieAlg.ext_re_im (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ComplexLieAlg.ext_re_im (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ComplexLieAlg.ext_re_im (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := ComplexLieAlg.ext_re_im
    (SubNegMonoid.zsmul_succ' n x.re) (SubNegMonoid.zsmul_succ' n x.im)
  zsmul_neg' n x := ComplexLieAlg.ext_re_im
    (SubNegMonoid.zsmul_neg' n x.re) (SubNegMonoid.zsmul_neg' n x.im)
  neg_add_cancel _ := ComplexLieAlg.ext_re_im (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ComplexLieAlg.ext_re_im (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ComplexLieAlg.ext_re_im (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private noncomputable instance instModuleComplexLieAlg : Module ℂ (ComplexLieAlg E G) where
  smul z x := ⟨z.re • x.re - z.im • x.im, z.re • x.im + z.im • x.re⟩
  one_smul x := ComplexLieAlg.ext_re_im
    (by
      change (1 : ℂ).re • x.re - (1 : ℂ).im • x.im = x.re
      simp)
    (by
      change (1 : ℂ).re • x.im + (1 : ℂ).im • x.re = x.im
      simp)
  mul_smul z w x := ComplexLieAlg.ext_re_im
    (by
      change (z * w).re • x.re - (z * w).im • x.im =
        z.re • (w.re • x.re - w.im • x.im) - z.im • (w.re • x.im + w.im • x.re)
      simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add, mul_smul]
      abel)
    (by
      change (z * w).re • x.im + (z * w).im • x.re =
        z.re • (w.re • x.im + w.im • x.re) + z.im • (w.re • x.re - w.im • x.im)
      simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add, mul_smul]
      abel)
  smul_zero z := ComplexLieAlg.ext_re_im
    (by
      change z.re • (0 : LeftInvariantDerivation 𝓘(ℝ, E) G) -
        z.im • (0 : LeftInvariantDerivation 𝓘(ℝ, E) G) = 0
      simp)
    (by
      change z.re • (0 : LeftInvariantDerivation 𝓘(ℝ, E) G) +
        z.im • (0 : LeftInvariantDerivation 𝓘(ℝ, E) G) = 0
      simp)
  smul_add z x y := ComplexLieAlg.ext_re_im
    (by
      change z.re • (x.re + y.re) - z.im • (x.im + y.im) =
        (z.re • x.re - z.im • x.im) + (z.re • y.re - z.im • y.im)
      simp only [smul_add]
      abel)
    (by
      change z.re • (x.im + y.im) + z.im • (x.re + y.re) =
        (z.re • x.im + z.im • x.re) + (z.re • y.im + z.im • y.re)
      simp only [smul_add]
      abel)
  add_smul z w x := ComplexLieAlg.ext_re_im
    (by
      change (z + w).re • x.re - (z + w).im • x.im =
        (z.re • x.re - z.im • x.im) + (w.re • x.re - w.im • x.im)
      simp only [Complex.add_re, Complex.add_im, add_smul]
      abel)
    (by
      change (z + w).re • x.im + (z + w).im • x.re =
        (z.re • x.im + z.im • x.re) + (w.re • x.im + w.im • x.re)
      simp only [Complex.add_re, Complex.add_im, add_smul]
      abel)
  zero_smul x := ComplexLieAlg.ext_re_im
    (by
      change (0 : ℂ).re • x.re - (0 : ℂ).im • x.im = 0
      simp)
    (by
      change (0 : ℂ).re • x.im + (0 : ℂ).im • x.re = 0
      simp)

private noncomputable instance instModuleRealComplexLieAlg : Module ℝ (ComplexLieAlg E G) where
  smul r x := ⟨r • x.re, r • x.im⟩
  one_smul x := ComplexLieAlg.ext_re_im (one_smul ℝ x.re) (one_smul ℝ x.im)
  mul_smul r s x := ComplexLieAlg.ext_re_im (mul_smul r s x.re) (mul_smul r s x.im)
  smul_zero r := ComplexLieAlg.ext_re_im (smul_zero r) (smul_zero r)
  smul_add r x y := ComplexLieAlg.ext_re_im (smul_add r x.re y.re) (smul_add r x.im y.im)
  add_smul r s x := ComplexLieAlg.ext_re_im (add_smul r s x.re) (add_smul r s x.im)
  zero_smul x := ComplexLieAlg.ext_re_im (zero_smul ℝ x.re) (zero_smul ℝ x.im)

private instance instIsScalarTowerComplexLieAlg :
    IsScalarTower ℝ ℂ (ComplexLieAlg E G) where
  smul_assoc r z x := ComplexLieAlg.ext_re_im
    (by
      change (r • z).re • x.re - (r • z).im • x.im = r • (z.re • x.re - z.im • x.im)
      simp [smul_sub, mul_smul])
    (by
      change (r • z).re • x.im + (r • z).im • x.re = r • (z.re • x.im + z.im • x.re)
      simp [smul_add, mul_smul])

private instance instFiniteDimensionalRealComplexLieAlg :
    FiniteDimensional ℝ (ComplexLieAlg E G) := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e : ComplexLieAlg E G ≃ₗ[ℝ]
      LeftInvariantDerivation 𝓘(ℝ, E) G × LeftInvariantDerivation 𝓘(ℝ, E) G :=
    { toFun := fun x => (x.re, x.im)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => ComplexLieAlg.ext_re_im rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

private instance instFiniteDimensionalComplexLieAlg :
    FiniteDimensional ℂ (ComplexLieAlg E G) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (ComplexLieAlg E G)

/-- `ℂ`-linear adjoint action of `g : G` on `ComplexLieAlg E G`. -/
private noncomputable def adComplexLinear (g : G) :
    ComplexLieAlg E G →ₗ[ℂ] ComplexLieAlg E G where
  toFun x := ⟨TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.re, TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.im⟩
  map_add' _ _ := ComplexLieAlg.ext_re_im (map_add _ _ _) (map_add _ _ _)
  map_smul' z x := ComplexLieAlg.ext_re_im
    (by
      change TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (z.re • x.re - z.im • x.im) =
        z.re • TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.re - z.im • TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.im
      simp [map_sub, map_smul])
    (by
      change TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g (z.re • x.im + z.im • x.re) =
        z.re • TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.im + z.im • TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.re
      simp [map_add, map_smul])

/-- **Greenfield--Wallach torus rigidity** (Proposition 3.1,
Corollary 3.2):
if a real left-invariant vector field `Y` on a compact connected Hausdorff smooth Lie group `G`
satisfies `\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for all
non-trivial `[\xi] \ne [\mathbf{1}_G]`, then `G` is a torus (`IsMulCommutative G` and every
irreducible unitary representation of `G` has dimension `1`). -/
theorem greenfield_wallach_torus_rigidity
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (hSkel : TauCeti.IsIrrepSkeleton models)
    {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G)
    {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {δ C : ℝ} (hC : 0 < C)
    (hsv : ∀ i : ι, i ≠ i₀ →
      smallestSingularValue (lieVectorFieldSymbol models Y i) ≥
        C * laplacianWeight (ν i) ^ (-(δ - 1))) :
    IsMulCommutative G ∧ ∀ i : ι, (models i).dim = 1 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  -- Every non-trivial irreducible model has trivial kernel for `d\xi(Y)`.
  have hker_triv : ∀ i : ι, i ≠ i₀ →
      ∀ v : EuclideanSpace ℂ (Fin (models i).dim),
        infinitesimalRep (models i).rep Y v = 0 → v = 0 := by
    intro i hi v hv
    by_contra hv_ne
    have hsv0 := smallestSingularValue_lieVectorFieldSymbol_eq_zero_of_ker models Y i hv_ne hv
    have hpos : 0 < C * laplacianWeight (ν i) ^ (-(δ - 1)) :=
      mul_pos hC (Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _)
    linarith [hsv i hi]
  -- Transport `adComplexLinear` to a standard Euclidean space `V` to apply unitarization.
  let d := Module.finrank ℂ (ComplexLieAlg E G)
  let V := EuclideanSpace ℂ (Fin d)
  let φ : ComplexLieAlg E G ≃ₗ[ℂ] V :=
    LinearEquiv.ofFinrankEq (ComplexLieAlg E G) V
      (by dsimp [d, V]; exact (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := d)).symm)
  let adRep : ContRepresentation ℂ G V :=
    { toMonoidHom :=
        { toFun := fun g =>
            ((φ.toLinearMap.comp (adComplexLinear g)).comp
              φ.symm.toLinearMap).toContinuousLinearMap
          map_one' := by
            apply ContinuousLinearMap.ext
            intro v
            have h1 : adComplexLinear (1 : G) (φ.symm v) = φ.symm v :=
              ComplexLieAlg.ext_re_im
                (by simp [adComplexLinear, TauCeti.Lie.Ad_one])
                (by simp [adComplexLinear, TauCeti.Lie.Ad_one])
            change φ (adComplexLinear (1 : G) (φ.symm v)) = v
            rw [h1, φ.apply_symm_apply]
          map_mul' := fun g h => by
            apply ContinuousLinearMap.ext
            intro v
            have hmul : adComplexLinear (g * h) (φ.symm v) =
                adComplexLinear g (adComplexLinear h (φ.symm v)) :=
              ComplexLieAlg.ext_re_im
                (by simp [adComplexLinear, TauCeti.Lie.Ad_mul])
                (by simp [adComplexLinear, TauCeti.Lie.Ad_mul])
            change φ (adComplexLinear (g * h) (φ.symm v)) =
              φ (adComplexLinear g (φ.symm (φ (adComplexLinear h (φ.symm v)))))
            rw [φ.symm_apply_apply, hmul] } }
  have hadRep_apply : ∀ (g : G) (v : V), adRep g v = φ (adComplexLinear g (φ.symm v)) :=
    fun _ _ => rfl
  have hadRep_cont : Continuous adRep := by
    let eE := _root_.leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓘(ℝ, E)) (G := G)
    have htan :=
      (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := 𝓘(ℝ, E)) (G := G)).continuous
    have hAd_apply_cont : ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) G,
        Continuous fun g : G => TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X := by
      intro X
      have heq : (fun g : G => TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g X) =
          eE.symm ∘ ((ContinuousLinearMap.apply ℝ E (eE X)) ∘
            fun g : G =>
              (show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℝ, E)) g)) := by
        funext g
        apply eE.injective
        have h1 := TauCeti.Lie.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad
          (I := 𝓘(ℝ, E)) g X
        dsimp only at h1
        simp only [eE, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
        exact h1.trans (TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, E)) g _)
      rw [heq]
      exact eE.symm.continuous.comp
        ((ContinuousLinearMap.apply ℝ E (eE X)).continuous.comp htan)
    refine continuous_clm_apply.mpr fun v => ?_
    let x := φ.symm v
    let mkAlg :
        (LeftInvariantDerivation 𝓘(ℝ, E) G × LeftInvariantDerivation 𝓘(ℝ, E) G) →ₗ[ℝ]
          ComplexLieAlg E G :=
      { toFun := fun p => ⟨p.1, p.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let pairToV :
        (LeftInvariantDerivation 𝓘(ℝ, E) G × LeftInvariantDerivation 𝓘(ℝ, E) G) →ₗ[ℝ] V :=
      (φ.restrictScalars ℝ).toLinearMap.comp mkAlg
    have heq_v : (fun g : G => adRep g v) =
        pairToV.toContinuousLinearMap ∘
          fun g : G => (TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.re,
            TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g x.im) := by
      funext g
      rfl
    rw [heq_v]
    exact pairToV.toContinuousLinearMap.continuous.comp
      ((hAd_apply_cont x.re).prodMk (hAd_apply_cont x.im))
  -- Unitarize `adRep` via Weyl's unitarian trick.
  obtain ⟨eU, hρU⟩ := adRep.exists_isUnitary_congr hadRep_cont
  let ρ := ContinuousLinearEquiv.congr eU adRep
  have hρC : Continuous ρ := ContinuousLinearEquiv.continuous_congr eU hadRep_cont
  -- Split `V = ρ.invariants ⊕ ρ.invariantsᗮ`.
  by_cases hW_bot : ρ.invariantsᗮ = ⊥
  · -- Case 1: `ρ.invariants = ⊤`, so `Ad g = id` for all `g : G`, hence `[𝔤, 𝔤] = 0` and `G` is a
    -- torus.
    have hinv_top : ρ.invariants = ⊤ := by
      have hsup := ρ.invariants.sup_orthogonal_of_hasOrthogonalProjection
      rwa [hW_bot, sup_bot_eq] at hsup
    have hAd_id : ∀ (g : G) (Z : LeftInvariantDerivation 𝓘(ℝ, E) G),
        TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g Z = Z := by
      intro g Z
      let z0 : ComplexLieAlg E G := ⟨Z, 0⟩
      have hmem : eU (φ z0) ∈ ρ.invariants := hinv_top ▸ Submodule.mem_top
      have hfix : ρ g (eU (φ z0)) = eU (φ z0) := hmem g
      have had_fix : adRep g (φ z0) = φ z0 := by
        apply eU.injective
        simpa [ρ] using hfix
      rw [hadRep_apply, φ.symm_apply_apply] at had_fix
      exact congrArg ComplexLieAlg.re (φ.injective had_fix)
    have hlie : ∀ X Z : LeftInvariantDerivation 𝓘(ℝ, E) G, ⁅X, Z⁆ = 0 := by
      intro X Z
      let A : LeftInvariantDerivation 𝓘(ℝ, E) G →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
        LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) X)
      have h1 : HasDerivAt (fun t : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
          (lieExp (I := 𝓘(ℝ, E)) (t • X)) Z) (A Z) 0 := by
        have hexp := ((ContinuousLinearMap.apply ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
          Z).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A 0))
        have hfun : (fun t : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
            (lieExp (I := 𝓘(ℝ, E)) (t • X)) Z) =
            (⇑(ContinuousLinearMap.apply ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) Z) ∘
              fun t : ℝ => NormedSpace.exp (t • A)) := by
          funext t
          simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
          rw [LeftInvariantDerivation.Ad_lieExp_apply]
          have had_smul : LinearMap.toContinuousLinearMap
              (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (t • X)) = t • A := by
            ext W
            simp [A, LieAlgebra.ad_apply]
          rw [had_smul]
        rw [hfun]
        simpa using hexp
      have h2 : HasDerivAt (fun t : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
          (lieExp (I := 𝓘(ℝ, E)) (t • X)) Z) 0 0 := by
        simp_rw [hAd_id]
        exact hasDerivAt_const 0 Z
      have hAZ : A Z = 0 := h1.unique h2
      simpa [A, LieAlgebra.ad_apply] using hAZ
    have hcomm := isMulCommutative_of_lie_eq_zero hlie
    exact ⟨hcomm, fun i => dim_eq_one_of_isMulCommutative hcomm (models i)⟩
  · -- Case 2: `W = ρ.invariantsᗮ ≠ ⊥`. Produce a nonzero vector in `W` annihilated by `dρ(Y)`,
    -- project onto an irreducible subrepresentation of `W`, and match against `hSkel`.
    exfalso
    let W := ρ.invariantsᗮ
    have hWinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
      intro g w hw
      simpa [ρ, W] using (hρU.invariantsOrthogonal g ⟨w, hw⟩).property
    -- Step A: `y = eU (φ (Y, 0))` is fixed by `ρ (lieExp (t • Y))`, giving `w ∈ W \ {0}` with
    -- `infinitesimalRep ρ Y w = 0`.
    let y : V := eU (φ ⟨Y, 0⟩)
    have hy_fix : ∀ t : ℝ, ρ (lieExp (I := 𝓘(ℝ, E)) (t • Y)) y = y := by
      intro t
      have hAdY : TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) (t • Y)) Y = Y :=
        TauCeti.Lie.Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (lie_self Y) t
      have hcompY : adComplexLinear (lieExp (I := 𝓘(ℝ, E)) (t • Y)) ⟨Y, 0⟩ = ⟨Y, 0⟩ :=
        ComplexLieAlg.ext_re_im (by simp [adComplexLinear, hAdY]) (by simp [adComplexLinear])
      have hadY : adRep (lieExp (I := 𝓘(ℝ, E)) (t • Y)) (φ ⟨Y, 0⟩) = φ ⟨Y, 0⟩ := by
        rw [hadRep_apply, φ.symm_apply_apply, hcompY]
      simp [ρ, y, hadY]
    have hdy : infinitesimalRep ρ Y y = 0 :=
      infinitesimalRep_apply_eq_zero_of_fixed ρ hρC Y hy_fix
    let y₀ : V := ρ.invariants.starProjection y
    let w₀ : V := y - y₀
    have hy₀_mem : y₀ ∈ ρ.invariants := ρ.invariants.starProjection_apply_mem y
    have hw₀_mem : w₀ ∈ W := ρ.invariants.sub_starProjection_mem_orthogonal y
    have hdy₀ : infinitesimalRep ρ Y y₀ = 0 :=
      infinitesimalRep_apply_eq_zero_of_fixed ρ hρC Y fun t => hy₀_mem _
    have hdw₀ : infinitesimalRep ρ Y w₀ = 0 := by
      have hsub : w₀ = y - y₀ := rfl
      rw [hsub, map_sub, hdy, hdy₀, sub_zero]
    have hex_w : ∃ w ∈ W, w ≠ 0 ∧ infinitesimalRep ρ Y w = 0 := by
      by_cases hw₀_ne : w₀ = 0
      · have hy_inv : y ∈ ρ.invariants := by
          have : y - y₀ = 0 := hw₀_ne
          rw [sub_eq_zero.mp this]
          exact hy₀_mem
        have hAd_fixY : ∀ g : G, TauCeti.Lie.Ad (I := 𝓘(ℝ, E)) g Y = Y := by
          intro g
          have hfixg : ρ g y = y := hy_inv g
          have hadg0 : adRep g (φ ⟨Y, 0⟩) = φ ⟨Y, 0⟩ := by
            apply eU.injective
            simpa [ρ, y] using hfixg
          rw [hadRep_apply, φ.symm_apply_apply] at hadg0
          exact congrArg ComplexLieAlg.re (φ.injective hadg0)
        have hlie_YZ : ∀ Z : LeftInvariantDerivation 𝓘(ℝ, E) G, ⁅Y, Z⁆ = 0 := by
          intro Z
          let AZ : LeftInvariantDerivation 𝓘(ℝ, E) G →L[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) G :=
            LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) Z)
          have h1 : HasDerivAt (fun s : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
              (lieExp (I := 𝓘(ℝ, E)) (s • Z)) Y) (AZ Y) 0 := by
            have hexp := ((ContinuousLinearMap.apply ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
              Y).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' AZ 0))
            have hfun : (fun s : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
                (lieExp (I := 𝓘(ℝ, E)) (s • Z)) Y) =
                (⇑(ContinuousLinearMap.apply ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) Y) ∘
                  fun s : ℝ => NormedSpace.exp (s • AZ)) := by
              funext s
              simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
              rw [LeftInvariantDerivation.Ad_lieExp_apply]
              have had_smul : LinearMap.toContinuousLinearMap
                  (LieAlgebra.ad ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) (s • Z)) = s • AZ := by
                ext U
                simp [AZ, LieAlgebra.ad_apply]
              rw [had_smul]
            rw [hfun]
            simpa using hexp
          have h2 : HasDerivAt (fun s : ℝ => TauCeti.Lie.Ad (I := 𝓘(ℝ, E))
              (lieExp (I := 𝓘(ℝ, E)) (s • Z)) Y) 0 0 := by
            simp_rw [hAd_fixY]
            exact hasDerivAt_const 0 Y
          have hZY : ⁅Z, Y⁆ = 0 := by simpa [AZ, LieAlgebra.ad_apply] using h1.unique h2
          rw [← lie_skew Y Z, hZY, neg_zero]
        obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
        refine ⟨w, hwW, hw_ne, infinitesimalRep_apply_eq_zero_of_fixed ρ hρC Y fun t => ?_⟩
        have hcomp_id : adComplexLinear (lieExp (I := 𝓘(ℝ, E)) (t • Y))
            (φ.symm (eU.symm w)) = φ.symm (eU.symm w) :=
          ComplexLieAlg.ext_re_im
            (by simp [adComplexLinear,
              TauCeti.Lie.Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (hlie_YZ _) t])
            (by simp [adComplexLinear,
              TauCeti.Lie.Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (hlie_YZ _) t])
        have had_id : adRep (lieExp (I := 𝓘(ℝ, E)) (t • Y)) (eU.symm w) = eU.symm w := by
          rw [hadRep_apply, hcomp_id, φ.apply_symm_apply]
        simp [ρ, had_id]
      · exact ⟨w₀, hw₀_mem, hw₀_ne, hdw₀⟩
    obtain ⟨w, hwW, hw_ne, hdw⟩ := hex_w
    -- Step B: Decompose `ρW = hρU.invariantsOrthogonal` into orthogonal irreducible blocks.
    let ρW := hρU.invariantsOrthogonal
    have hρWC : Continuous ρW := by
      refine continuous_clm_apply.mpr fun x => ?_
      refine continuous_induced_rng.mpr ?_
      have heq : (Subtype.val ∘ fun g : G => ρW g x) = fun g : G => ρ g (x : V) :=
        funext fun g => hρU.coe_invariantsOrthogonal_apply g x
      rw [heq]
      exact (ContinuousLinearMap.apply ℂ V (x : V)).continuous.comp hρC
    have hρWU : ContRepresentation.IsUnitary ρW := hρU.isUnitary_invariantsOrthogonal
    obtain ⟨n, U, hirr, _, hint, _⟩ := hρWU.exists_orthogonal_irreducible_decomposition
    let wSub : W := ⟨w, hwW⟩
    have hwSub_ne : wSub ≠ 0 := fun h0 => hw_ne (congrArg Subtype.val h0)
    -- At least one block `U k` has nonzero orthogonal projection of `wSub`.
    have hex_k : ∃ k : Fin n, (U k).toSubmodule.starProjection wSub ≠ 0 := by
      by_contra! hall
      let Kperp : Submodule ℂ W :=
        { carrier := {x : W | ⟪x, wSub⟫_ℂ = 0}
          zero_mem' := inner_zero_left _
          add_mem' := fun {a b} ha hb => by
            change ⟪a + b, wSub⟫_ℂ = 0
            rw [inner_add_left, ha, hb, add_zero]
          smul_mem' := fun c {x} ha => by
            change ⟪c • x, wSub⟫_ℂ = 0
            rw [inner_smul_left, ha, mul_zero] }
      have hle : ∀ k : Fin n, (U k).toSubmodule ≤ Kperp := by
        intro k x hx
        change ⟪x, wSub⟫_ℂ = 0
        calc ⟪x, wSub⟫_ℂ
            = ⟪(U k).toSubmodule.starProjection x, wSub⟫_ℂ := by
                rw [(U k).toSubmodule.starProjection_eq_self_iff.mpr hx]
          _ = ⟪x, (U k).toSubmodule.starProjection wSub⟫_ℂ :=
                (U k).toSubmodule.inner_starProjection_left_eq_right x wSub
          _ = ⟪x, 0⟫_ℂ := by rw [hall k]
          _ = 0 := inner_zero_right _
      have htop : (⊤ : Submodule ℂ W) ≤ Kperp := hint.submodule_iSup_eq_top ▸ iSup_le hle
      have hself0 : ⟪wSub, wSub⟫_ℂ = 0 := htop Submodule.mem_top
      exact hwSub_ne (inner_self_eq_zero.mp hself0)
    obtain ⟨k, hk_ne⟩ := hex_k
    let Uk : Submodule ℂ W := (U k).toSubmodule
    let uSub : W := Uk.starProjection wSub
    have hu_mem : uSub ∈ Uk := Uk.starProjection_apply_mem wSub
    have hUk_inv : ∀ g : G, ∀ x ∈ Uk, ρW g x ∈ Uk :=
      fun g _ hx => (U k).apply_mem_toSubmodule g hx
    have hdwSub : infinitesimalRep ρW Y wSub = 0 := by
      have h1 := (W.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_comp_lieExp_smul_apply ρW hρWC Y wSub)
      have h2 := hasDerivAt_comp_lieExp_smul_apply ρ hρC Y w
      have hfun : (⇑(W.subtypeL.restrictScalars ℝ) ∘
          fun t : ℝ => ρW (lieExp (I := 𝓘(ℝ, E)) (t • Y)) wSub) =
          (fun t : ℝ => ρ (lieExp (I := 𝓘(ℝ, E)) (t • Y)) w) := by
        funext t
        exact hρU.coe_invariantsOrthogonal_apply _ wSub
      rw [hfun] at h1
      have hval := h1.unique h2
      rw [hdw] at hval
      exact Subtype.ext hval
    have hduSub : infinitesimalRep ρW Y uSub = 0 := by
      have h1 := (Uk.starProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_comp_lieExp_smul_apply ρW hρWC Y wSub)
      have h2 := hasDerivAt_comp_lieExp_smul_apply ρW hρWC Y uSub
      have hfun : (⇑(Uk.starProjection.restrictScalars ℝ) ∘
          fun t : ℝ => ρW (lieExp (I := 𝓘(ℝ, E)) (t • Y)) wSub) =
          (fun t : ℝ => ρW (lieExp (I := 𝓘(ℝ, E)) (t • Y)) uSub) := by
        funext t
        exact hρWU.starProjection_apply_comm hUk_inv _ wSub
      rw [hfun] at h1
      have heq := h1.unique h2
      rw [hdwSub, map_zero] at heq
      exact heq.symm
    -- Step C: Restrict to `Uk`, transport to a standard model via `hSkel`, and derive a
    -- contradiction with `hker_triv`.
    let ρUk := ContRepresentation.subrepresentation ρW Uk hUk_inv
    have hρUkC : Continuous ρUk := ContRepresentation.continuous_subrepresentation hρWC
    have hρUkU : ContRepresentation.IsUnitary ρUk := hρWU.subrepresentation hUk_inv
    have hρUkIrr : ρUk.toRepresentation.IsIrreducible := by
      rw [ContRepresentation.toRepresentation_subrepresentation]
      exact hirr k
    let u0 : Uk := ⟨uSub, hu_mem⟩
    have hu0_ne : u0 ≠ 0 := fun h0 => hk_ne (congrArg Subtype.val h0)
    have hdu0 : infinitesimalRep ρUk Y u0 = 0 := by
      apply Subtype.ext
      rw [infinitesimalRep_subrepresentation_apply ρW hρWC Uk hUk_inv Y u0]
      exact hduSub
    let b := (stdOrthonormalBasis ℂ Uk).repr
    obtain ⟨i, e', hi_eq⟩ := hSkel.exists_congr_eq (Module.finrank ℂ Uk)
      (ContinuousLinearEquiv.congr b.toContinuousLinearEquiv ρUk)
      (ContinuousLinearEquiv.continuous_congr _ hρUkC)
      (hρUkU.congr b)
      (ContinuousLinearEquiv.isIrreducible_congr _ hρUkIrr)
    let eTot : Uk ≃L[ℂ] EuclideanSpace ℂ (Fin (models i).dim) :=
      (b.trans e').toContinuousLinearEquiv
    have hcongr_tot : ∀ (g : G) (v : EuclideanSpace ℂ (Fin (models i).dim)),
        ContinuousLinearEquiv.congr eTot ρUk g v = (models i).rep g v := by
      intro g v
      have h1 := DFunLike.congr_fun (DFunLike.congr_fun hi_eq g) v
      simpa [eTot] using h1
    let v : EuclideanSpace ℂ (Fin (models i).dim) := eTot u0
    have hv_ne : v ≠ 0 := fun h0 => hu0_ne (eTot.injective (h0.trans (map_zero eTot).symm))
    have hdv : infinitesimalRep (models i).rep Y v = 0 := by
      have hcurve : (fun t : ℝ => (models i).rep (lieExp (I := 𝓘(ℝ, E)) (t • Y))) =
          (fun t : ℝ => ContinuousLinearEquiv.congr eTot ρUk (lieExp (I := 𝓘(ℝ, E)) (t • Y))) := by
        funext t
        exact ContinuousLinearMap.ext fun w => (hcongr_tot _ w).symm
      have hinf_eq : infinitesimalRep (models i).rep Y v =
          infinitesimalRep (ContinuousLinearEquiv.congr eTot ρUk) Y v := by
        simp only [infinitesimalRep_def, hcurve]
      rw [hinf_eq, infinitesimalRep_congr eTot ρUk hρUkC Y u0, hdu0, map_zero]
    have hi_ne : i ≠ i₀ := by
      intro hieq
      have hTriv_i : ∀ g : G, (models i).rep g = 1 := hieq ▸ hTriv
      have huSub_fixed : ∀ g : G, ρW g uSub = uSub := by
        intro g
        have h1 : (models i).rep g v = v := by simp [hTriv_i]
        rw [← hcongr_tot g v, ContinuousLinearEquiv.congr_apply, eTot.symm_apply_apply] at h1
        have hval : ((ρUk g u0 : Uk) : W) = (u0 : W) :=
          congrArg Subtype.val (eTot.injective h1)
        rw [ContRepresentation.coe_subrepresentation_apply] at hval
        exact hval
      have huSub_mem_inv : uSub ∈ ρW.invariants := huSub_fixed
      rw [hρU.invariants_invariantsOrthogonal, Submodule.mem_bot] at huSub_mem_inv
      exact hk_ne huSub_mem_inv
    exact hv_ne (hker_triv i hi_ne v hdv)

/-- **Proposition 3.1, unconditional sufficiency direction**:
For any real left-invariant vector field `Y` on a compact connected Hausdorff smooth Lie group `G`
and `\delta \ge 1`, `\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for
all non-trivial `[\xi] \ne [\mathbf{1}_G]` implies the directional Poincaré inequality on all
mean-value-zero `u \in H^1(G)`. -/
theorem directional_poincare_meanZero_mpr
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (hSkel : TauCeti.IsIrrepSkeleton models)
    {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (hOrder : ∃ C > 0, ∀ i : ι,
      ‖(Matrix.toEuclideanLin (lieVectorFieldSymbol models Y i)).toContinuousLinearMap‖ ≤
        C * laplacianWeight (ν i) ^ (1 : ℝ))
    {δ : ℝ} (hδ : 1 ≤ δ)
    (hSym : ∃ C > 0, ∀ i : ι, i ≠ i₀ →
      smallestSingularValue (lieVectorFieldSymbol models Y i) ≥
        C * laplacianWeight (ν i) ^ (-(δ - 1))) :
    ∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν 1 u → u i₀ = 0 →
      gradientNorm ν u ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply (lieVectorFieldSymbol models Y) u) ≥
        c * sobolevNorm ν 0 u ^ δ := by
  obtain ⟨C, hC, hsv⟩ := hSym
  obtain ⟨_, hdim⟩ := greenfield_wallach_torus_rigidity hSkel hTriv Y hν hC hsv
  let Ysym := lieRealVectorFieldSymbol models ν hTriv Y hOrder
  exact (directional_poincare_meanZero_of_dim_eq_one hdim hν hMin hGap
    Ysym.toFourierMultiplierSymbol Ysym.symbol_trivial hδ).mpr ⟨C, hC, hsv⟩

/-- **Proposition 3.1, unconditional full equivalence**:
For any real left-invariant vector field `Y` on a compact connected Hausdorff smooth Lie group `G`
and `\delta \ge 1`, the directional Poincaré inequality holds on all mean-value-zero
`u \in H^1(G)` if and only if there exists `C > 0` such that
`\lambda_{\min}[\sigma_Y(\xi)] \ge C \langle \xi \rangle^{-(\delta - 1)}` for all non-trivial
`[\xi] \in \widehat{G}`. -/
theorem directional_poincare_meanZero_iff
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (hSkel : TauCeti.IsIrrepSkeleton models)
    {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (hOrder : ∃ C > 0, ∀ i : ι,
      ‖(Matrix.toEuclideanLin (lieVectorFieldSymbol models Y i)).toContinuousLinearMap‖ ≤
        C * laplacianWeight (ν i) ^ (1 : ℝ))
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν 1 u → u i₀ = 0 →
      gradientNorm ν u ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply (lieVectorFieldSymbol models Y) u) ≥
        c * sobolevNorm ν 0 u ^ δ) ↔
    (∃ C > 0, ∀ i : ι, i ≠ i₀ →
      smallestSingularValue (lieVectorFieldSymbol models Y i) ≥
        C * laplacianWeight (ν i) ^ (-(δ - 1))) :=
  ⟨directional_poincare_meanZero_mp hν hδ,
    directional_poincare_meanZero_mpr hSkel hν hTriv hMin hGap Y hOrder hδ⟩

private theorem piCircleLieGroup (n : ℕ) :
    LieGroup (ModelWithCorners.pi fun _ : Fin n => 𝓡 1) ∞ (Fin n → Circle) where
  contMDiff_mul := by
    rw [contMDiff_pi_iff]
    intro i
    exact ((contMDiff_apply (Ii := fun _ : Fin n => 𝓡 1) (i := i)).comp contMDiff_fst).mul
      ((contMDiff_apply (Ii := fun _ : Fin n => 𝓡 1) (i := i)).comp contMDiff_snd)
  contMDiff_inv := by
    rw [contMDiff_pi_iff]
    intro i
    exact (contMDiff_apply (Ii := fun _ : Fin n => 𝓡 1) (i := i)).inv

/-- **Corollary 3.2, unconditional**:
If a real left-invariant vector field `Y` on a compact connected Hausdorff smooth Lie group `G`
satisfies the directional Poincaré inequality on all mean-value-zero `u \in H^1(G)`, then `G` is a
torus: `G` is commutative, every irreducible unitary representation of `G` is one-dimensional,
and `G` is isomorphic as a smooth Lie group to `\mathbb{T}^{\dim G}`
(`Fin (Module.finrank ℝ E) → Circle`). -/
theorem coro_poincare_implies_torus
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (hSkel : TauCeti.IsIrrepSkeleton models)
    {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    {i₀ : ι} (hTriv : ∀ g : G, (models i₀).rep g = 1)
    (Y : LeftInvariantDerivation 𝓘(ℝ, E) G) {δ : ℝ} (hδ : 1 ≤ δ)
    (hP : ∃ c > 0, ∀ u : FourierSeq models, MemSobolev ν 1 u → u i₀ = 0 →
      gradientNorm ν u ^ (δ - 1) *
          sobolevNorm ν 0 (multiplierApply (lieVectorFieldSymbol models Y) u) ≥
        c * sobolevNorm ν 0 u ^ δ) :
    IsMulCommutative G ∧ (∀ i : ι, (models i).dim = 1) ∧
      ∃ e : G ≃ₜ* (Fin (Module.finrank ℝ E) → Circle),
        ContMDiff 𝓘(ℝ, E)
          (ModelWithCorners.pi fun _ : Fin (Module.finrank ℝ E) => 𝓡 1) ∞ e ∧
        ContMDiff (ModelWithCorners.pi fun _ : Fin (Module.finrank ℝ E) => 𝓡 1)
          𝓘(ℝ, E) ∞ e.symm := by
  obtain ⟨C, hC, hsv⟩ := directional_poincare_meanZero_mp hν hδ hP
  obtain ⟨hcomm, hdim⟩ := greenfield_wallach_torus_rigidity hSkel hTriv Y hν hC hsv
  refine ⟨hcomm, hdim, ?_⟩
  have : IsMulCommutative G := hcomm
  have : LieGroup (ModelWithCorners.pi fun _ : Fin (Module.finrank ℝ E) => 𝓡 1) ∞
      (Fin (Module.finrank ℝ E) → Circle) := piCircleLieGroup (Module.finrank ℝ E)
  obtain ⟨e⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle (I := 𝓘(ℝ, E)) (G := G)
  exact ⟨e,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e e.continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm e.symm.continuous⟩

end GreenfieldWallach

end Papers.arxiv_2510_05409
