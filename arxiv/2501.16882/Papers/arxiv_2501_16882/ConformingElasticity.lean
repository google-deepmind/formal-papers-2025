module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import Papers.arxiv_2501_16882.HybridConvergence

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# General-Dimension Conforming Simplicial Elasticity and Contact Inverse Bound

This module instantiates the abstract hybridized Nitsche contact framework of `HybridConvergence`
on general `d`-dimensional (`0 < d`) connected bounded Lipschitz domains covered by conforming,
shape-regular, quasi-uniform simplicial meshes (`FiniteElement.IsConformingMesh`) in Lean with
standard axioms:

1. **Conforming simplicial elasticity & clamped Korn coercivity**:
   `conformingVecFEToSobolev`, `conformingMixedDirichletIncl`, `conformingElasticBilin`,
   `conformingElasticBilin_coercive_of_clamped` embed `ConformingVecFE hmesh k` into
   `TauCeti.PDE.SobolevH1Vec`, map `zeroOnFacetsVecSubmodule hmesh k Γ_D` into
   `TauCeti.PDE.MixedDirichletH1Vec` on the clamped boundary subset `⋃ b ∈ Γ_D, simplexFace b.1 b.2`
   (of positive `(d - 1)`-Hausdorff measure whenever `Γ_D.Nonempty`), and deduce strict
   `H^1(Ω)`-coercivity and `L²(Ω)`-coercivity of `elasticBodyBilinearForm lam μ` for all
   thermodynamic Lamé moduli `μ > 0`, `0 < 2 * μ + d * lam`.
2. **Normal stress operator & discrete inverse inequality**:
   `conformingNormalStress`, `conformingNormalStress_discrete_inverse_le` define the elementwise
   polynomial normal traction on boundary contact facets `Γ_C` using `scalarNormalStress`, and
   prove the sharp `O(h⁻¹)` discrete inverse bound
   `h_mesh * ‖σ_n(v)‖_{L²(Γ_C)}^2 ≤ C_inv * a(v, v)` directly from
   `FiniteElement.diam_mul_setIntegral_simplexFace_sq_le` and mesh shape-regularity and
   quasi-uniformity.
3. **Combined Section 3 instantiation**:
   `conformingContact_existsUnique_and_best_approx` combines clamped coercivity and the discrete
   inverse bound to instantiate both Proposition 3.1 (unique discrete solution) and Theorem 3.1
   (best approximation) on arbitrary conforming two-body contact meshes.

The Remark 3.1 continuous simplicial trace bound, contact-patch split, and optimal convergence rates
live in `Papers.arxiv_2501_16882.ConvergenceRates`.

## Main declarations

* Clamped conforming elasticity: `conformingClampedSet`,
  `euclideanSurfaceMeasure_conformingClampedSet_pos`, `conformingVecFEToSobolev`,
  `conformingMixedDirichletIncl`, `conformingElasticBilin`,
  `conformingElasticBilin_coercive_of_clamped`.
* Contact normal stress & inverse bounds: `conformingContactMeasure`, `conformingNormalStress`,
  `conformingNormalStress_discrete_inverse_h1_le`,
  `conformingNormalStress_discrete_inverse_le`,
  `conformingContact_existsUnique_and_best_approx`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.2--3.1 (eqs. (43)--(52), lines 202--436):
  `conformingElasticBilin`, `conformingElasticBilin_coercive_of_clamped`,
  `conformingNormalStress`, `conformingNormalStress_discrete_inverse_h1_le`,
  `conformingNormalStress_discrete_inverse_le`.
* Section 3.2 (Proposition 3.1, Theorem 3.1, lines 441--588):
  `conformingContact_existsUnique_and_best_approx`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Bornology Filter Function MeasureTheory Metric Module Set Submodule TopologicalSpace WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. General `d`-Dimensional Clamped Conforming Elasticity and Korn Coercivity -/

section ClampedConformingElasticity

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Physical Dirichlet boundary subset `Γ_D_set = ⋃ b ∈ Γ_D, simplexFace b.1 b.2 ⊆ frontier Ω`.
-/
@[expose]
def conformingClampedSet (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) : Set Euc[d] :=
  ⋃ b ∈ Γ_D, FiniteElement.simplexFace b.1 b.2

/-- Definitional unfolding of `conformingClampedSet`. -/
theorem conformingClampedSet_def (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) :
    conformingClampedSet Γ_D = ⋃ b ∈ Γ_D, FiniteElement.simplexFace b.1 b.2 := rfl

/-- `conformingClampedSet Γ_D` is measurable. -/
theorem measurableSet_conformingClampedSet (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) :
    MeasurableSet (conformingClampedSet Γ_D) :=
  Finset.measurableSet_biUnion Γ_D fun b _ ↦ FiniteElement.measurableSet_simplexFace b.1 b.2

/-- Whenever `Γ_D ⊆ boundaryMeshFacets Ω mesh`, `conformingClampedSet Γ_D ⊆ frontier Ω`. -/
theorem conformingClampedSet_subset_frontier {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ FiniteElement.boundaryMeshFacets Ω mesh) :
    conformingClampedSet Γ_D ⊆ frontier Ω :=
  iUnion₂_subset fun _ hb ↦ (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ hb)).2

/-- Whenever `Γ_D.Nonempty` and `Γ_D ⊆ boundaryMeshFacets Ω mesh`, the Euclidean surface measure
of `conformingClampedSet Γ_D` on `Ω` is strictly positive. -/
theorem euclideanSurfaceMeasure_conformingClampedSet_pos [NeZero d]
    {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_D ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (hne : Γ_D.Nonempty) :
    0 < TauCeti.PDE.euclideanSurfaceMeasure Ω (conformingClampedSet Γ_D) := by
  obtain ⟨⟨T, i⟩, hb⟩ := hne
  have hface_sub_clamped : FiniteElement.simplexFace T i ⊆ conformingClampedSet Γ_D := by
    intro x hx
    exact Set.mem_biUnion hb hx
  have hface_sub_front : FiniteElement.simplexFace T i ⊆ frontier Ω :=
    (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ hb)).2
  have hpos_haus : 0 < μHE[d - 1] (FiniteElement.simplexFace T i) :=
    FiniteElement.euclideanHausdorffMeasure_simplexFace_pos T i
  have hle : μHE[d - 1] (FiniteElement.simplexFace T i) ≤
      TauCeti.PDE.euclideanSurfaceMeasure Ω (conformingClampedSet Γ_D) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ (measurableSet_conformingClampedSet Γ_D)]
    exact measure_mono (subset_inter hface_sub_clamped hface_sub_front)
  exact lt_of_lt_of_le hpos_haus hle

variable [NeZero d]

/-- Canonical linear Sobolev embedding
`ConformingVecFE hmesh k →ₗ[ℝ] TauCeti.PDE.SobolevH1Vec ⟨Ω, hmesh.isOpen⟩`. -/
@[expose]
def conformingVecFEToSobolev (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteElement.ConformingVecFE hmesh k →ₗ[ℝ]
      TauCeti.PDE.SobolevH1Vec ⟨Ω, hmesh.isOpen⟩ :=
  (WithLp.linearEquiv 2 ℝ
      (Fin d → TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)).symm.toLinearMap.comp
    (FiniteElement.vecFEToW1p hmesh)

/-- Componentwise evaluation of `conformingVecFEToSobolev`. -/
@[simp, grind =]
theorem conformingVecFEToSobolev_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (u : FiniteElement.ConformingVecFE hmesh k) (c : Fin d) :
    conformingVecFEToSobolev hmesh k u c =
      FiniteElement.scalarFEToW1p hmesh (u.coord c) := rfl

/-- Every `u ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D` maps into `MixedDirichletH1Vec` on any
measurable boundary subset `Γ_D_set ⊆ conformingClampedSet Γ_D`. -/
theorem conformingVecFEToSobolev_mem_mixedDirichletSubmodule_of_subset
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {Γ_D_set : Set Euc[d]} (hΓD_meas : MeasurableSet Γ_D_set)
    {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hcover : Γ_D_set ⊆ conformingClampedSet Γ_D) (k : ℕ)
    {u : FiniteElement.ConformingVecFE hmesh k}
    (hu : u ∈ FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D) :
    conformingVecFEToSobolev hmesh k u ∈
      TauCeti.PDE.mixedDirichletSubmodule (Ω := ⟨Ω, hmesh.isOpen⟩)
        (NeZero.pos d) hΩ Γ_D_set := by
  rw [TauCeti.PDE.mem_mixedDirichletSubmodule_iff]
  refine PiLp.ext fun c ↦ ?_
  rw [TauCeti.PDE.vecPartialBoundaryTraceL_apply, conformingVecFEToSobolev_apply]
  have htr_ae :
      TauCeti.PDE.frontierTraceEuclidL (NeZero.pos d) hΩ
          (FiniteElement.scalarFEToW1p hmesh (u.coord c)) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure Ω]
        (u.coord c : Euc[d] → ℝ) :=
    TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn (NeZero.pos d) hΩ
      (u.coord c).continuousOn_closure (FiniteElement.value_scalarFEToW1p_ae hmesh (u.coord c))
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  have hres_ae :
      TauCeti.PDE.partialBoundaryTraceL (Ω := ⟨Ω, hmesh.isOpen⟩) (NeZero.pos d) hΩ
          Γ_D_set (FiniteElement.scalarFEToW1p hmesh (u.coord c)) =ᵐ[
        (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict Γ_D_set]
        TauCeti.PDE.frontierTraceEuclidL (Ω := ⟨Ω, hmesh.isOpen⟩) (NeZero.pos d) hΩ
          (FiniteElement.scalarFEToW1p hmesh (u.coord c)) :=
    TauCeti.PDE.partialBoundaryTraceL_ae_eq (NeZero.pos d) hΩ Γ_D_set _
  have hzero_ae :
      (u.coord c : Euc[d] → ℝ) =ᵐ[
        (TauCeti.PDE.euclideanSurfaceMeasure Ω).restrict Γ_D_set] 0 := by
    refine (ae_restrict_iff' hΓD_meas).mpr ?_
    refine Eventually.of_forall fun x hx ↦ ?_
    obtain ⟨b, hb, hx_face⟩ := mem_iUnion₂.mp (hcover hx)
    have hux := hu b hb x hx_face
    change (u x).ofLp c = 0
    rw [hux]; rfl
  exact EventuallyEq.trans hres_ae (EventuallyEq.trans (ae_restrict_of_ae htr_ae) hzero_ae)

/-- Every `u ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D` maps into `MixedDirichletH1Vec` on
`conformingClampedSet Γ_D`. -/
theorem conformingVecFEToSobolev_mem_mixedDirichletSubmodule
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))} (k : ℕ)
    {u : FiniteElement.ConformingVecFE hmesh k}
    (hu : u ∈ FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D) :
    conformingVecFEToSobolev hmesh k u ∈
      TauCeti.PDE.mixedDirichletSubmodule (Ω := ⟨Ω, hmesh.isOpen⟩)
        (NeZero.pos d) hΩ (conformingClampedSet Γ_D) :=
  conformingVecFEToSobolev_mem_mixedDirichletSubmodule_of_subset hmesh hΩ
    (measurableSet_conformingClampedSet Γ_D) Subset.rfl k hu

/-- Canonical continuous linear inclusion of clamped conforming vector elements into
`TauCeti.PDE.MixedDirichletH1Vec`. -/
@[expose]
def conformingMixedDirichletIncl (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))) (k : ℕ) :
    FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D →L[ℝ]
      TauCeti.PDE.MixedDirichletH1Vec (Ω := ⟨Ω, hmesh.isOpen⟩)
        (NeZero.pos d) hΩ (conformingClampedSet Γ_D) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        ⟨conformingVecFEToSobolev hmesh k u.1,
          conformingVecFEToSobolev_mem_mixedDirichletSubmodule hmesh hΩ k u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add (conformingVecFEToSobolev hmesh k) u₁.1 u₂.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (conformingVecFEToSobolev hmesh k) r u.1) }

/-- Isotropic Hooke–Lamé bilinear form on `FiniteElement.ConformingVecFE hmesh k`, pulled back
directly from `elasticBodyBilinearForm lam μ` on `TauCeti.PDE.SobolevH1Vec`. -/
@[expose]
def conformingElasticBilin (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (lam μ : ℝ) :
    FiniteElement.ConformingVecFE hmesh k →L[ℝ]
      FiniteElement.ConformingVecFE hmesh k →L[ℝ] ℝ :=
  let incl := LinearMap.toContinuousLinearMap (conformingVecFEToSobolev hmesh k)
  (((elasticBodyBilinearForm (Ω := ⟨Ω, hmesh.isOpen⟩) lam μ).comp incl).flip.comp incl).flip

/-- Definitional evaluation of `conformingElasticBilin`. -/
@[simp, grind =]
theorem conformingElasticBilin_apply (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (lam μ : ℝ) (u v : FiniteElement.ConformingVecFE hmesh k) :
    conformingElasticBilin hmesh k lam μ u v =
      elasticBodyBilinearForm (Ω := ⟨Ω, hmesh.isOpen⟩) lam μ
        (conformingVecFEToSobolev hmesh k u) (conformingVecFEToSobolev hmesh k v) := rfl

/-- Symmetry of `conformingElasticBilin`. -/
theorem conformingElasticBilin_symm (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) (lam μ : ℝ) (u v : FiniteElement.ConformingVecFE hmesh k) :
    conformingElasticBilin hmesh k lam μ u v = conformingElasticBilin hmesh k lam μ v u :=
  elasticBodyBilinearForm_symm lam μ _ _

/-- Nonnegativity of `conformingElasticBilin` for `0 < μ` and `0 < 2 * μ + d * lam`. -/
theorem conformingElasticBilin_nonneg (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (k : ℕ) {lam μ : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (u : FiniteElement.ConformingVecFE hmesh k) :
    0 ≤ conformingElasticBilin hmesh k lam μ u u :=
  (mul_nonneg (lt_min (by positivity) hbulk).le (sq_nonneg _)).trans
    (elasticBodyBilinearForm_strain_coercive hμ hbulk (conformingVecFEToSobolev hmesh k u))

end ClampedConformingElasticity

section UniformClampedCoercivity

variable {d : ℕ} [NeZero d]

/-- **Mesh-independent clamped `H¹(Ω)` Korn/Hooke coercivity across conforming simplicial mesh
families**: for any connected bounded Lipschitz open domain `Ω` with continuum Dirichlet boundary
`Γ_D_set ⊆ frontier Ω` of positive `(d - 1)`-dimensional Hausdorff surface measure and physical
Lamé moduli `μ > 0`, `0 < 2 * μ + d * lam`, there exists a single constant `α_coer > 0`
(independent of mesh, shape regularity, quasi-uniformity, and polynomial degree) such that for
every conforming mesh `hmesh : IsConformingMesh Ω mesh σ Q`, degree `k`, and Dirichlet facet set
`Γ_D` covering `Γ_D_set`, every `u ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D` satisfies both
`α_coer * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 ≤ conformingElasticBilin hmesh k lam μ u u` and
`α_coer * ‖u‖ ^ 2 ≤ conformingElasticBilin hmesh k lam μ u u`. -/
theorem conformingElasticBilin_coercive_of_clamped
    {Ω : Set Euc[d]} (hΩ_open : IsOpen Ω)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω)
    {Γ_D_set : Set Euc[d]} (hΓD_meas : MeasurableSet Γ_D_set)
    (hΓD_front : Γ_D_set ⊆ frontier Ω)
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure Ω Γ_D_set)
    {lam μ : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ α_coer > (0 : ℝ),
      ∀ {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
        (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
        {Γ_D : Finset (MeshSimplex[d] × Fin (d + 1))},
        Γ_D_set ⊆ conformingClampedSet Γ_D →
        (∀ u ∈ FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D,
          α_coer * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 ≤
            conformingElasticBilin hmesh k lam μ u u) ∧
        (∀ u ∈ FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D,
          α_coer * ‖u‖ ^ 2 ≤ conformingElasticBilin hmesh k lam μ u u) := by
  obtain ⟨c_el, hc_el, hcoer⟩ :=
    TauCeti.PDE.isCoercive_clampedElasticBilin (Ω := ⟨Ω, hΩ_open⟩)
      (NeZero.pos d) hΩ hconn hΓD_meas hΓD_front hΓD_pos hμ hbulk
  refine ⟨c_el, hc_el, fun {mesh σ Q} hmesh k {Γ_D} hcover ↦ ⟨?_, ?_⟩⟩
  · intro u hu
    let uM : TauCeti.PDE.MixedDirichletH1Vec (Ω := ⟨Ω, hΩ_open⟩)
        (NeZero.pos d) hΩ Γ_D_set :=
      ⟨conformingVecFEToSobolev hmesh k u,
        conformingVecFEToSobolev_mem_mixedDirichletSubmodule_of_subset
          hmesh hΩ hΓD_meas hcover k hu⟩
    have hcl := hcoer uM
    rw [TauCeti.PDE.clampedElasticBilin_apply] at hcl
    change c_el * ‖conformingVecFEToSobolev hmesh k u‖ *
        ‖conformingVecFEToSobolev hmesh k u‖ ≤ conformingElasticBilin hmesh k lam μ u u at hcl
    linarith [show c_el * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 =
      c_el * ‖conformingVecFEToSobolev hmesh k u‖ *
        ‖conformingVecFEToSobolev hmesh k u‖ by ring]
  · intro u hu
    let uM : TauCeti.PDE.MixedDirichletH1Vec (Ω := ⟨Ω, hΩ_open⟩)
        (NeZero.pos d) hΩ Γ_D_set :=
      ⟨conformingVecFEToSobolev hmesh k u,
        conformingVecFEToSobolev_mem_mixedDirichletSubmodule_of_subset
          hmesh hΩ hΓD_meas hcover k hu⟩
    have hcl := hcoer uM
    rw [TauCeti.PDE.clampedElasticBilin_apply] at hcl
    have hL2_le_H1 : ‖u‖ ^ 2 ≤ ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 := by
      have hu_norm : ‖u‖ ^ 2 = ∑ c : Fin d, ‖u.coord c‖ ^ 2 := by
        rw [FiniteElement.ConformingFE.norm_sq_eq_setIntegral]
        have hpt : (fun x : Euc[d] ↦ ‖u x‖ ^ 2) =
            fun x : Euc[d] ↦ ∑ c : Fin d, ‖(u x).ofLp c‖ ^ 2 := by
          ext x
          rw [EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        have hint : ∀ c : Fin d, IntegrableOn (fun x : Euc[d] ↦ ‖(u x).ofLp c‖ ^ 2) Ω volume :=
          fun c ↦ ((u.coord c).continuousOn_closure.norm.pow 2 |>.integrableOn_compact
            hmesh.isCompact_closure).mono_set subset_closure
        rw [hpt, integral_finsetSum Finset.univ fun c _ ↦ hint c]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [FiniteElement.ConformingFE.norm_sq_eq_setIntegral]
        rfl
      have hH1_norm : ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 =
          ∑ c : Fin d, ‖FiniteElement.scalarFEToW1p hmesh (u.coord c)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
      rw [hu_norm, hH1_norm]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← FiniteElement.norm_value_scalarFEToW1p_sq hmesh (u.coord c),
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg
        ‖TauCeti.W1p.gradient (FiniteElement.scalarFEToW1p hmesh (u.coord c))‖]
    have h1 : c_el * ‖u‖ ^ 2 ≤ c_el * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hL2_le_H1 hc_el.le
    have h2 : c_el * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 ≤
        conformingElasticBilin hmesh k lam μ u u := by
      change c_el * ‖conformingVecFEToSobolev hmesh k u‖ *
          ‖conformingVecFEToSobolev hmesh k u‖ ≤ conformingElasticBilin hmesh k lam μ u u at hcl
      linarith [show c_el * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 =
        c_el * ‖conformingVecFEToSobolev hmesh k u‖ *
          ‖conformingVecFEToSobolev hmesh k u‖ by ring]
    exact h1.trans h2

end UniformClampedCoercivity

/-! ### 2. Contact Surface Measure, Normal Stress, and Discrete Inverse Inequality -/

section ContactNormalStressAndInverse

variable {d : ℕ}

private lemma continuous_gradient_localPolyRep [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (q : FiniteElement.ConformingScalarFE hmesh k) :
    Continuous (gradient
      (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM q) : Euc[d] → ℝ)) :=
  (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (FiniteElement.localPolyRep hT (FiniteElement.ConformingFE.toSubmoduleLM q)).2).2

/-- Every continuous function on `ℝ^d` is integrable over a simplex face `simplexFace T i` with
respect to `(d - 1)`-dimensional Hausdorff measure `μHE[d - 1]`. -/
theorem integrableOn_simplexFace_continuous [NeZero d] {T : MeshSimplex[d]}
    (i : Fin (d + 1)) {f : Euc[d] → ℝ} (hf : Continuous f) :
    IntegrableOn f (FiniteElement.simplexFace T i) μHE[d - 1] := by
  have : IsFiniteMeasure ((μHE[d - 1]).restrict (FiniteElement.simplexFace T i)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ :=
    (FiniteElement.isCompact_simplexFace T i).exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (FiniteElement.measurableSet_simplexFace T i)).mpr
      (.of_forall hM))).integrable le_top

/-- Boundary contact surface measure `μC = μHE[d - 1] ⌞ (⋃ b ∈ Γ_C, simplexFace b.1 b.2)`
supported on the contact facets `Γ_C ⊆ boundaryMeshFacets Ω mesh`. -/
@[expose]
def conformingContactMeasure (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))) :
    Measure Euc[d] :=
  (μHE[d - 1]).restrict (conformingClampedSet Γ_C)

/-- Definitional unfolding of `conformingContactMeasure`. -/
theorem conformingContactMeasure_def (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))) :
    conformingContactMeasure Γ_C = (μHE[d - 1]).restrict (conformingClampedSet Γ_C) := rfl

scoped instance instIsFiniteMeasureConformingContactMeasure [NeZero d]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))) :
    IsFiniteMeasure (conformingContactMeasure Γ_C) := by
  refine ⟨?_⟩
  rw [conformingContactMeasure_def, Measure.restrict_apply_univ, conformingClampedSet_def]
  refine lt_of_le_of_lt (measure_biUnion_finset_le Γ_C _) ?_
  exact ENNReal.sum_lt_top.mpr fun b _ ↦
    FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top b.1 b.2

variable [NeZero d]

/-- Local elementwise Jacobian matrix `G_{r, c}(x) = (∇ p_{u_r, T}(x))_c` on cell `T ∈ mesh`. -/
@[expose]
def localJacMatrix {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (u : FiniteElement.ConformingVecFE hmesh k)
    (x : Euc[d]) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ (gradient
    (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c

private lemma localJacMatrix_add {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (u v : FiniteElement.ConformingVecFE hmesh k)
    (x : Euc[d]) :
    localJacMatrix hT (u + v) x = localJacMatrix hT u x + localJacMatrix hT v x := by
  ext r c
  change (gradient (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM ((u + v).coord r)) : Euc[d] → ℝ) x).ofLp c = _
  have hcoord : (u + v).coord r = u.coord r + v.coord r := rfl
  rw [hcoord, map_add, map_add, FiniteElement.gradient_polyFun_add, WithLp.ofLp_add, Pi.add_apply]
  rfl

private lemma localJacMatrix_smul {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (a : ℝ) (u : FiniteElement.ConformingVecFE hmesh k)
    (x : Euc[d]) :
    localJacMatrix hT (a • u) x = a • localJacMatrix hT u x := by
  ext r c
  change (gradient (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM ((a • u).coord r)) : Euc[d] → ℝ) x).ofLp c = _
  have hcoord : (a • u).coord r = a • u.coord r := rfl
  rw [hcoord, map_smul, map_smul, FiniteElement.gradient_polyFun_smul, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

private lemma continuous_scalarNormalStress_localJacMatrix {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {T : MeshSimplex[d]} (hT : T ∈ mesh) (lam μ : ℝ) (n : Euc[d])
    (u : FiniteElement.ConformingVecFE hmesh k) :
    Continuous fun y : Euc[d] ↦ scalarNormalStress lam μ n (localJacMatrix hT u y) := by
  have hjac : ∀ r c : Fin d, Continuous fun y : Euc[d] ↦ localJacMatrix hT u y r c := fun r c ↦
    (PiLp.continuous_apply 2 _ c).comp (continuous_gradient_localPolyRep hmesh hT (u.coord r))
  have htr : Continuous fun y : Euc[d] ↦ Matrix.trace (localJacMatrix hT u y) :=
    continuous_finsetSum Finset.univ fun r _ ↦ hjac r r
  have hquad : Continuous fun y : Euc[d] ↦
      ∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat (localJacMatrix hT u y) i j * n j := by
    refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hsymm : Continuous fun y : Euc[d] ↦ symmStrainMat (localJacMatrix hT u y) i j :=
      continuous_const.mul ((hjac i j).add (hjac j i))
    exact (continuous_const.mul hsymm).mul continuous_const
  have heq : (fun y : Euc[d] ↦ scalarNormalStress lam μ n (localJacMatrix hT u y)) =
      fun y ↦ lam * Matrix.trace (localJacMatrix hT u y) * ‖n‖ ^ 2 +
        2 * μ * ∑ i : Fin d, ∑ j : Fin d,
          n i * symmStrainMat (localJacMatrix hT u y) i j * n j := by
    ext y; exact scalarNormalStress_eq_quadratic lam μ n (localJacMatrix hT u y)
  rw [heq]
  exact ((continuous_const.mul htr).mul continuous_const).add (continuous_const.mul hquad)

/-- Pointwise piecewise normal stress on contact facets `Γ_C`: on each facet `b ∈ Γ_C`, evaluates
`scalarNormalStress lam μ (simplexOutwardNormal b.1 b.2) (localJacMatrix hT u x)`, summed over
`b ∈ Γ_C` weighted by facet indicators (which are `μHE[d - 1]`-almost disjoint on
`boundaryMeshFacets`). -/
@[expose]
def conformingNormalStressFun {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (k : ℕ) (lam μ : ℝ)
    (u : FiniteElement.ConformingVecFE hmesh k) (x : Euc[d]) : ℝ :=
  ∑ b ∈ Γ_C.attach,
    (FiniteElement.simplexFace b.1.1 b.1.2).indicator
      (fun y ↦ scalarNormalStress lam μ
        (FiniteElement.simplexOutwardNormal b.1.1 b.1.2)
        (localJacMatrix (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ b.2)).1 u y)) x

lemma memLp_conformingNormalStressFun {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (k : ℕ) (lam μ : ℝ)
    (u : FiniteElement.ConformingVecFE hmesh k) :
    MemLp (conformingNormalStressFun hmesh hΓ k lam μ u) 2 (conformingContactMeasure Γ_C) := by
  refine memLp_finsetSum Γ_C.attach fun b _ ↦ ?_
  let hT : b.1.1 ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ b.2)).1
  let f : Euc[d] → ℝ := fun y ↦ scalarNormalStress lam μ
    (FiniteElement.simplexOutwardNormal b.1.1 b.1.2) (localJacMatrix hT u y)
  have hf_cont : Continuous f :=
    continuous_scalarNormalStress_localJacMatrix hmesh hT lam μ
      (FiniteElement.simplexOutwardNormal b.1.1 b.1.2) u
  obtain ⟨M, hM⟩ :=
    (FiniteElement.isCompact_simplexFace b.1.1 b.1.2).exists_bound_of_continuousOn
      hf_cont.continuousOn
  refine (memLp_top_of_bound
    (hf_cont.aestronglyMeasurable.indicator (FiniteElement.measurableSet_simplexFace b.1.1 b.1.2))
    (max M 0) (Eventually.of_forall fun y ↦ ?_)).mono_exponent le_top
  by_cases hy : y ∈ FiniteElement.simplexFace b.1.1 b.1.2
  · rw [Set.indicator_of_mem hy]
    exact (hM y hy).trans (le_max_left _ _)
  · simp [hy]

/-- Genuine linear boundary normal stress operator
`ConformingVecFE hmesh k →ₗ[ℝ] Lp ℝ 2 (conformingContactMeasure Γ_C)`. -/
@[expose]
def conformingNormalStress {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (k : ℕ) (lam μ : ℝ) :
    FiniteElement.ConformingVecFE hmesh k →ₗ[ℝ] Lp ℝ 2 (conformingContactMeasure Γ_C) where
  toFun u :=
    (memLp_conformingNormalStressFun hmesh hΓ k lam μ u).toLp
      (conformingNormalStressFun hmesh hΓ k lam μ u)
  map_add' u₁ u₂ := by
    rw [← (memLp_conformingNormalStressFun hmesh hΓ k lam μ u₁).toLp_add
      (memLp_conformingNormalStressFun hmesh hΓ k lam μ u₂), MemLp.toLp_eq_toLp_iff]
    refine Eventually.of_forall fun x ↦ ?_
    simp only [conformingNormalStressFun, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hx : x ∈ FiniteElement.simplexFace b.1.1 b.1.2
    · simp only [Set.indicator_of_mem hx]
      rw [localJacMatrix_add, scalarNormalStress_add]
    · simp [hx]
  map_smul' a u := by
    rw [RingHom.id_apply, ← (memLp_conformingNormalStressFun hmesh hΓ k lam μ u).toLp_const_smul a,
      MemLp.toLp_eq_toLp_iff]
    refine Eventually.of_forall fun x ↦ ?_
    simp only [conformingNormalStressFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hx : x ∈ FiniteElement.simplexFace b.1.1 b.1.2
    · simp only [Set.indicator_of_mem hx]
      rw [localJacMatrix_smul, scalarNormalStress_smul]
    · simp [hx]

/-- Almost-everywhere evaluation of `conformingNormalStress`. -/
theorem coeFn_conformingNormalStress {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (k : ℕ) (lam μ : ℝ)
    (u : FiniteElement.ConformingVecFE hmesh k) :
    conformingNormalStress hmesh hΓ k lam μ u =ᵐ[conformingContactMeasure Γ_C]
      conformingNormalStressFun hmesh hΓ k lam μ u :=
  MemLp.coeFn_toLp (memLp_conformingNormalStressFun hmesh hΓ k lam μ u)

private theorem norm_conformingNormalStress_sq_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓ : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh) (k : ℕ) (lam μ : ℝ)
    (u : FiniteElement.ConformingVecFE hmesh k) :
    ‖conformingNormalStress hmesh hΓ k lam μ u‖ ^ 2 =
      ∑ b ∈ Γ_C.attach,
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal b.1.1 b.1.2)
            (localJacMatrix (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ b.2)).1 u x)) ^ 2
            ∂μHE[d - 1] := by
  classical
  have hnorm_eq_int :
      ‖conformingNormalStress hmesh hΓ k lam μ u‖ ^ 2 =
        ∫ x, ‖conformingNormalStress hmesh hΓ k lam μ u x‖ ^ 2
          ∂conformingContactMeasure Γ_C :=
    (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
      (conformingNormalStress hmesh hΓ k lam μ u)).symm
  rw [hnorm_eq_int]
  have hae : (fun x : Euc[d] ↦ ‖conformingNormalStress hmesh hΓ k lam μ u x‖ ^ 2) =ᵐ[
      conformingContactMeasure Γ_C]
      fun x : Euc[d] ↦ (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2 := by
    filter_upwards [coeFn_conformingNormalStress hmesh hΓ k lam μ u] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae]
  have hcov : conformingClampedSet Γ_C = ⋃ b ∈ Γ_C, FiniteElement.simplexFace b.1 b.2 := rfl
  let fTerm : MeshSimplex[d] × Fin (d + 1) → Euc[d] → ℝ := fun b x ↦
    if hb : b ∈ Γ_C then
      scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal b.1 b.2)
        (localJacMatrix (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ hb)).1 u x)
    else 0
  have hcont_b : ∀ b : {p // p ∈ Γ_C}, Continuous (fTerm b.1) := fun b ↦ by
    let hT := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓ b.2)).1
    have heq : fTerm b.1 = fun x ↦
        scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal b.1.1 b.1.2)
          (localJacMatrix hT u x) := by
      ext x; dsimp only [fTerm]; rw [dite_eq_left b.2]
    rw [heq]
    exact continuous_scalarNormalStress_localJacMatrix hmesh hT lam μ
      (FiniteElement.simplexOutwardNormal b.1.1 b.1.2) u
  have hcongr_sum :
      ∫ x in conformingClampedSet Γ_C,
          (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2 ∂μHE[d - 1] =
        ∑ b ∈ Γ_C, ∫ x in FiniteElement.simplexFace b.1 b.2, (fTerm b x) ^ 2 ∂μHE[d - 1] := by
    have hdisj : Set.Pairwise (Γ_C : Set (MeshSimplex[d] × Fin (d + 1)))
        (AEDisjoint μHE[d - 1] on fun b ↦ FiniteElement.simplexFace b.1 b.2) :=
      fun b₁ hb₁ b₂ hb₂ hne ↦ hmesh.aeDisjoint_boundaryMeshFacets (hΓ hb₁) (hΓ hb₂) hne
    have hdisj_ae : ∀ b ∈ Γ_C,
        ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
          ∀ b' ∈ Γ_C, b' ≠ b → x ∉ FiniteElement.simplexFace b'.1 b'.2 := fun b hb ↦ by
      refine (MeasureTheory.ae_ball_iff (Finset.countable_toSet Γ_C)).mpr fun b' hb' ↦ ?_
      by_cases hne : b' = b
      · subst hne; exact Eventually.of_forall fun _ hne' ↦ (hne' rfl).elim
      · have hnull : (μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2)
            (FiniteElement.simplexFace b'.1 b'.2) = 0 := by
          rw [Measure.restrict_apply (FiniteElement.measurableSet_simplexFace b'.1 b'.2),
            Set.inter_comm]
          exact hmesh.aeDisjoint_boundaryMeshFacets (hΓ hb) (hΓ hb') (Ne.symm hne)
        have hnotmem : ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
            x ∉ FiniteElement.simplexFace b'.1 b'.2 := by
          rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact hnull
        exact hnotmem.mono fun x hx _ ↦ hx
    have hpiece : ∀ b ∈ Γ_C,
        ∫ x in FiniteElement.simplexFace b.1 b.2,
            (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2 ∂μHE[d - 1] =
          ∫ x in FiniteElement.simplexFace b.1 b.2, (fTerm b x) ^ 2 ∂μHE[d - 1] := fun b hb ↦ by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (FiniteElement.measurableSet_simplexFace b.1 b.2),
        hdisj_ae b hb] with x hxb hx_other
      have hsum_single :
          conformingNormalStressFun hmesh hΓ k lam μ u x = fTerm b x := by
        rw [conformingNormalStressFun, Finset.sum_eq_single ⟨b, hb⟩]
        · dsimp only [fTerm]
          rw [Set.indicator_of_mem hxb, dite_eq_left hb]
        · intro b' _ hne'
          have hne_val : b'.1 ≠ b := fun h ↦ hne' (Subtype.ext h)
          exact Set.indicator_of_notMem (hx_other b'.1 b'.2 hne_val) _
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      rw [hsum_single]
    have hint_union_pieces : ∀ b ∈ Γ_C,
        IntegrableOn (fun x ↦ (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2)
          (FiniteElement.simplexFace b.1 b.2) μHE[d - 1] := fun b hb ↦ by
      refine (integrableOn_simplexFace_continuous b.2 ((hcont_b ⟨b, hb⟩).pow 2)).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem (FiniteElement.measurableSet_simplexFace b.1 b.2),
        hdisj_ae b hb] with x hxb hx_other
      have hsum_single :
          conformingNormalStressFun hmesh hΓ k lam μ u x = fTerm b x := by
        rw [conformingNormalStressFun, Finset.sum_eq_single ⟨b, hb⟩]
        · dsimp only [fTerm]
          rw [Set.indicator_of_mem hxb, dite_eq_left hb]
        · intro b' _ hne'
          have hne_val : b'.1 ≠ b := fun h ↦ hne' (Subtype.ext h)
          exact Set.indicator_of_notMem (hx_other b'.1 b'.2 hne_val) _
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
      change (fTerm b x) ^ 2 = _
      rw [hsum_single]
    have hint_union :
        IntegrableOn (fun x ↦ (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2)
          (⋃ b ∈ Γ_C, FiniteElement.simplexFace b.1 b.2) μHE[d - 1] :=
      MeasureTheory.integrableOn_finset_iUnion.mpr hint_union_pieces
    have hsplit :=
      TauCeti.MeasureTheory.integral_biUnion_finset₀ Γ_C hdisj
        (fun b _ ↦ (FiniteElement.measurableSet_simplexFace b.1 b.2).nullMeasurableSet)
        hint_union
    rw [conformingClampedSet_def, hsplit]
    exact Finset.sum_congr rfl hpiece
  change ∫ x in conformingClampedSet Γ_C,
      (conformingNormalStressFun hmesh hΓ k lam μ u x) ^ 2 ∂μHE[d - 1] = _
  rw [hcongr_sum, ← Finset.sum_attach Γ_C
    (fun b ↦ ∫ x in FiniteElement.simplexFace b.1 b.2, (fTerm b x) ^ 2 ∂μHE[d - 1])]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace b.1.1 b.1.2) fun x _ ↦ ?_
  dsimp only [fTerm]; rw [dite_eq_left b.2]

omit [NeZero d] in
/-- Pointwise quadratic bound on `scalarNormalStress lam μ n G`:
`(scalarNormalStress lam μ n G)^2 ≤ (|lam| * √d + 2 * |μ|)^2 * ∑ r, ∑ c, (G r c)^2`
whenever `‖n‖ = 1`. -/
theorem scalarNormalStress_sq_le {lam μ : ℝ} {n : Euc[d]} (hn : ‖n‖ = 1)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    (scalarNormalStress lam μ n G) ^ 2 ≤
      (|lam| * Real.sqrt d + 2 * |μ|) ^ 2 * ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 := by
  have hn_sq : ∑ i : Fin d, (n.ofLp i) ^ 2 = 1 := by
    have h1 := hn
    rw [EuclideanSpace.norm_eq] at h1
    have h2 : ∑ i : Fin d, ‖n.ofLp i‖ ^ 2 = 1 := by
      have hs := congrArg (· ^ 2) h1
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hs
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have htr_abs :
      |Matrix.trace G| ≤ Real.sqrt d * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
    have hdiag : |Matrix.trace G| ≤ ∑ r : Fin d, |G r r| := by
      change |∑ r : Fin d, G r r| ≤ ∑ r : Fin d, |G r r|
      exact Finset.abs_sum_le_sum_abs _ _
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ |G r r|)
    have hone : ∑ _r : Fin d, (1 : ℝ) ^ 2 = d := by simp
    have hdiag_le : ∑ r : Fin d, |G r r| ^ 2 ≤ ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [sq_abs]
      exact Finset.single_le_sum (fun c _ ↦ sq_nonneg (G r c)) (Finset.mem_univ r)
    calc
      |Matrix.trace G| ≤ ∑ r : Fin d, (1 : ℝ) * |G r r| := by simpa using hdiag
      _ ≤ Real.sqrt (∑ _r : Fin d, (1 : ℝ) ^ 2) * Real.sqrt (∑ r : Fin d, |G r r| ^ 2) := hcs
      _ ≤ Real.sqrt d * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
          rw [hone]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiag_le) (Real.sqrt_nonneg _)
  have hquad_abs :
      |∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j| ≤
        Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
    let F : Fin d × Fin d → ℝ := fun p ↦ symmStrainMat G p.1 p.2
    let N : Fin d × Fin d → ℝ := fun p ↦ n.ofLp p.1 * n.ofLp p.2
    have hsum_eq :
        (∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j) =
          ∑ p : Fin d × Fin d, N p * F p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [N, F]; ring
    have hN_sq : ∑ p : Fin d × Fin d, (N p) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have hfac : ∀ i : Fin d,
          ∑ j : Fin d, (N (i, j)) ^ 2 = (n.ofLp i) ^ 2 * ∑ j : Fin d, (n.ofLp j) ^ 2 :=
        fun i ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [N]; ring
      simp_rw [hfac, hn_sq, mul_one, hn_sq]
    have hF_sq : ∑ p : Fin d × Fin d, (F p) ^ 2 ≤ ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i j : Fin d, (symmStrainMat G i j) ^ 2 ≤
          (1 / 2 : ℝ) * (G i j) ^ 2 + (1 / 2 : ℝ) * (G j i) ^ 2 := fun i j ↦ by
        rw [symmStrainMat_apply]
        nlinarith [sq_nonneg (G i j - G j i)]
      have hsum_le : ∑ i : Fin d, ∑ j : Fin d, (F (i, j)) ^ 2 ≤
          ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * (G i j) ^ 2 + (1 / 2 : ℝ) * (G j i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      have hswap : ∑ i : Fin d, ∑ j : Fin d, (G j i) ^ 2 =
          ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 :=
        Finset.sum_comm
      have hid : ∑ i : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (G i j) ^ 2 + (1 / 2 : ℝ) * (G j i) ^ 2) =
          ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
        ring
      exact hsum_le.trans_eq hid
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
      (fun p ↦ |N p|) (fun p ↦ |F p|)
    have hN_abs : ∑ p : Fin d × Fin d, |N p| ^ 2 = 1 := by simpa [sq_abs] using hN_sq
    have hF_abs : ∑ p : Fin d × Fin d, |F p| ^ 2 ≤ ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 := by
      simpa [sq_abs] using hF_sq
    calc
      |∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j| =
          |∑ p : Fin d × Fin d, N p * F p| := by
        rw [hsum_eq]
      _ ≤ ∑ p : Fin d × Fin d, |N p| * |F p| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [abs_mul]
      _ ≤ Real.sqrt (∑ p : Fin d × Fin d, |N p| ^ 2) *
            Real.sqrt (∑ p : Fin d × Fin d, |F p| ^ 2) := hcs
      _ ≤ 1 * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
          rw [hN_abs, Real.sqrt_one]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF_abs) zero_le_one
      _ = Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := one_mul _
  have habs :
      |scalarNormalStress lam μ n G| ≤
        (|lam| * Real.sqrt d + 2 * |μ|) * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
    rw [scalarNormalStress_eq_quadratic, hn, one_pow, mul_one]
    calc
      |lam * Matrix.trace G + 2 * μ * ∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j|
          ≤ |lam * Matrix.trace G| +
              |2 * μ * ∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j| := abs_add_le _ _
      _ = |lam| * |Matrix.trace G| +
            2 * |μ| * |∑ i : Fin d, ∑ j : Fin d, n i * symmStrainMat G i j * n j| := by
          rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc]
      _ ≤ |lam| * (Real.sqrt d * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2)) +
            2 * |μ| * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left htr_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hquad_abs (by positivity))
      _ = (|lam| * Real.sqrt d + 2 * |μ|) *
            Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2) := by
          ring
  have hsq : |scalarNormalStress lam μ n G| ^ 2 ≤
      ((|lam| * Real.sqrt d + 2 * |μ|) * Real.sqrt (∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hS_nn : 0 ≤ ∑ r : Fin d, ∑ c : Fin d, (G r c) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sq_abs, mul_pow, Real.sq_sqrt hS_nn] at hsq
  exact hsq

/-- **Explicit `H¹(Ω)` discrete normal-stress inverse inequality on `(σ, Q)`-conforming meshes**:
for every `u : ConformingVecFE hmesh k`,
`simplexMeshDiam mesh * ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2 ≤
  ((d + 1) * Q * (discreteTraceConst d k σ) ^ 2 * (|lam| * √d + 2 * |μ|) ^ 2) *
  ‖conformingVecFEToSobolev hmesh k u‖ ^ 2`. -/
theorem conformingNormalStress_discrete_inverse_h1_le
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh)
    (k : ℕ) (lam μ : ℝ) (u : FiniteElement.ConformingVecFE hmesh k) :
    FiniteElement.simplexMeshDiam mesh *
        ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2 ≤
      ((d : ℝ) + 1) * Q * (FiniteElement.discreteTraceConst d k σ) ^ 2 *
        (|lam| * Real.sqrt d + 2 * |μ|) ^ 2 *
        ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 := by
  classical
  let C_stress : ℝ := (|lam| * Real.sqrt d + 2 * |μ|) ^ 2
  let C_tr : ℝ := FiniteElement.discreteTraceConst d k σ
  have hnorm_eq := norm_conformingNormalStress_sq_eq hmesh hΓC k lam μ u
  have hmesh_diam_nn : 0 ≤ FiniteElement.simplexMeshDiam mesh :=
    FiniteElement.simplexMeshDiam_nonneg mesh
  let gradCell : MeshSimplex[d] → ℝ := fun T ↦
    if hT : T ∈ mesh then
      ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
        ((gradient (FiniteElement.localPolyRep hT
          (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2
    else 0
  have hterm : ∀ b : {p // p ∈ Γ_C},
      FiniteElement.simplexMeshDiam mesh *
        ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
          (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal b.1.1 b.1.2)
            (localJacMatrix (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC b.2)).1 u x)) ^ 2
            ∂μHE[d - 1] ≤
      Q * C_tr ^ 2 * C_stress * gradCell b.1.1 := fun b ↦ by
    let T := b.1.1
    let i := b.1.2
    have hT : T ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC b.2)).1
    have hQ_diam : FiniteElement.simplexMeshDiam mesh ≤ Q * Metric.diam T.closedInterior :=
      hmesh.simplexMeshDiam_le_mul_diam hT
    have hσ_T := hmesh.isShapeRegularSimplex hT
    have hnorm_n : ‖FiniteElement.simplexOutwardNormal T i‖ = 1 :=
      FiniteElement.norm_simplexOutwardNormal T i
    have hint_poly : ∀ r c : Fin d,
        IntegrableOn (fun x : Euc[d] ↦ ((gradient (FiniteElement.localPolyRep hT
          (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2)
          (FiniteElement.simplexFace T i) μHE[d - 1] := fun r c ↦
      integrableOn_simplexFace_continuous i
        (((PiLp.continuous_apply 2 _ c).comp
          (continuous_gradient_localPolyRep hmesh hT (u.coord r))).pow 2)
    have hint_sum_face :
        IntegrableOn (fun x : Euc[d] ↦ ∑ r : Fin d, ∑ c : Fin d,
            ((gradient (FiniteElement.localPolyRep hT
              (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2)
          (FiniteElement.simplexFace T i) μHE[d - 1] :=
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_poly r c
    have hint_lhs :
        IntegrableOn (fun x : Euc[d] ↦
            (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal T i)
              (localJacMatrix hT u x)) ^ 2)
          (FiniteElement.simplexFace T i) μHE[d - 1] :=
      integrableOn_simplexFace_continuous i
        ((continuous_scalarNormalStress_localJacMatrix hmesh hT lam μ
          (FiniteElement.simplexOutwardNormal T i) u).pow 2)
    have hpt :
        ∫ x in FiniteElement.simplexFace T i,
            (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal T i)
              (localJacMatrix hT u x)) ^ 2 ∂μHE[d - 1] ≤
          C_stress * ∫ x in FiniteElement.simplexFace T i,
            ∑ r : Fin d, ∑ c : Fin d,
              ((gradient (FiniteElement.localPolyRep hT
                (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2
              ∂μHE[d - 1] := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_lhs (hint_sum_face.const_mul C_stress)
        (FiniteElement.measurableSet_simplexFace T i) fun x _ ↦ ?_
      exact scalarNormalStress_sq_le hnorm_n (localJacMatrix hT u x)
    have htrace :
        Metric.diam T.closedInterior *
          ∫ x in FiniteElement.simplexFace T i,
            ∑ r : Fin d, ∑ c : Fin d,
              ((gradient (FiniteElement.localPolyRep hT
                (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2
              ∂μHE[d - 1] ≤
          C_tr ^ 2 * gradCell T := by
      have hint_cell : ∀ r c : Fin d,
          IntegrableOn (fun x : Euc[d] ↦ ((gradient (FiniteElement.localPolyRep hT
            (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x).ofLp c) ^ 2)
            T.closedInterior volume := fun r c ↦
        (((PiLp.continuous_apply 2 _ c).comp
          (continuous_gradient_localPolyRep hmesh hT (u.coord r))).pow 2
            |>.continuousOn).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
      rw [integral_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_poly r c]
      simp_rw [integral_finsetSum Finset.univ fun c _ ↦ hint_poly _ c, Finset.mul_sum]
      calc
        ∑ r : Fin d, ∑ c : Fin d, Metric.diam T.closedInterior *
            ∫ x in FiniteElement.simplexFace T i,
              ((gradient (FiniteElement.localPolyRep hT
                (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) :
                  Euc[d] → ℝ) x).ofLp c) ^ 2 ∂μHE[d - 1]
          ≤ ∑ r : Fin d, ∑ c : Fin d, C_tr ^ 2 *
              ∫ x in T.closedInterior,
                ((gradient (FiniteElement.localPolyRep hT
                  (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) :
                    Euc[d] → ℝ) x).ofLp c) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
            exact FiniteElement.diam_mul_setIntegral_simplexFace_sq_le hσ_T i
              (FiniteElement.gradComp_mem_polyFunSubmodule
                (FiniteElement.localPolyRep hT
                  (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r))) c)
        _ = C_tr ^ 2 * gradCell T := by
            simp_rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun c _ ↦ hint_cell _ c]
            rw [← integral_finsetSum Finset.univ fun r _ ↦
              integrable_finsetSum Finset.univ fun c _ ↦ hint_cell r c]
            dsimp only [gradCell]; rw [dite_eq_left hT]
    have hface_nn : 0 ≤ ∫ x in FiniteElement.simplexFace T i,
        (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal T i)
          (localJacMatrix hT u x)) ^ 2 ∂μHE[d - 1] :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hC_stress_nn : 0 ≤ C_stress := sq_nonneg _
    have hQ_nn : 0 ≤ Q := hmesh.Q_pos.le
    calc
      FiniteElement.simplexMeshDiam mesh *
          ∫ x in FiniteElement.simplexFace T i,
            (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal T i)
              (localJacMatrix hT u x)) ^ 2 ∂μHE[d - 1]
        ≤ (Q * Metric.diam T.closedInterior) *
            ∫ x in FiniteElement.simplexFace T i,
              (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal T i)
                (localJacMatrix hT u x)) ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_right hQ_diam hface_nn
      _ ≤ (Q * Metric.diam T.closedInterior) *
            (C_stress * ∫ x in FiniteElement.simplexFace T i,
              ∑ r : Fin d, ∑ c : Fin d,
                ((gradient (FiniteElement.localPolyRep hT
                  (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) :
                    Euc[d] → ℝ) x).ofLp c) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hpt (mul_nonneg hQ_nn Metric.diam_nonneg)
      _ = Q * C_stress *
            (Metric.diam T.closedInterior *
              ∫ x in FiniteElement.simplexFace T i,
                ∑ r : Fin d, ∑ c : Fin d,
                  ((gradient (FiniteElement.localPolyRep hT
                    (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) :
                      Euc[d] → ℝ) x).ofLp c) ^ 2 ∂μHE[d - 1]) := by ring
      _ ≤ Q * C_stress * (C_tr ^ 2 * gradCell T) :=
          mul_le_mul_of_nonneg_left htrace (mul_nonneg hQ_nn hC_stress_nn)
      _ = Q * C_tr ^ 2 * C_stress * gradCell T := by ring
  have hsum_facets :
      FiniteElement.simplexMeshDiam mesh * ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2 ≤
        ((d : ℝ) + 1) * Q * C_tr ^ 2 * C_stress * ∑ T ∈ mesh, gradCell T := by
    rw [hnorm_eq, Finset.mul_sum]
    have hstep1 :
        ∑ b ∈ Γ_C.attach, FiniteElement.simplexMeshDiam mesh *
          ∫ x in FiniteElement.simplexFace b.1.1 b.1.2,
            (scalarNormalStress lam μ (FiniteElement.simplexOutwardNormal b.1.1 b.1.2)
              (localJacMatrix (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC b.2)).1 u x)) ^ 2
              ∂μHE[d - 1] ≤
        ∑ b ∈ Γ_C.attach, Q * C_tr ^ 2 * C_stress * gradCell b.1.1 :=
      Finset.sum_le_sum fun b _ ↦ hterm b
    let gTerm : MeshSimplex[d] × Fin (d + 1) → ℝ := fun b ↦
      if b ∈ Γ_C then Q * C_tr ^ 2 * C_stress * gradCell b.1 else 0
    have hattach_eq :
        ∑ b ∈ Γ_C.attach, Q * C_tr ^ 2 * C_stress * gradCell b.1.1 = ∑ b ∈ Γ_C, gTerm b := by
      rw [← Finset.sum_attach Γ_C gTerm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [gTerm]; rw [ite_eq_left b.2]
    have hgrad_nn : ∀ T : MeshSimplex[d], 0 ≤ gradCell T := fun T ↦ by
      dsimp only [gradCell]
      by_cases hT : T ∈ mesh
      · rw [dite_eq_left hT]
        exact integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · rw [dite_eq_right hT]
    have hg_nn : ∀ b : MeshSimplex[d] × Fin (d + 1), 0 ≤ gTerm b := fun b ↦ by
      dsimp only [gTerm]
      by_cases hb : b ∈ Γ_C
      · rw [ite_eq_left hb]
        exact mul_nonneg (mul_nonneg (mul_nonneg hmesh.Q_pos.le (sq_nonneg C_tr)) (sq_nonneg _))
          (hgrad_nn b.1)
      · rw [ite_eq_right hb]
    have hsub_prod :
        ∑ b ∈ Γ_C, gTerm b ≤ ∑ b ∈ mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))), gTerm b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb ↦ Finset.mem_product.mpr
          ⟨(FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC hb)).1, Finset.mem_univ _⟩)
        fun b _ _ ↦ hg_nn b
    have hprod_le :
        ∑ b ∈ mesh ×ˢ (Finset.univ : Finset (Fin (d + 1))), gTerm b ≤
          ∑ T ∈ mesh, ∑ _i : Fin (d + 1), Q * C_tr ^ 2 * C_stress * gradCell T := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [gTerm]
      by_cases hmem : (T, i) ∈ Γ_C
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem]
        exact mul_nonneg (mul_nonneg (mul_nonneg hmesh.Q_pos.le (sq_nonneg C_tr)) (sq_nonneg _))
          (hgrad_nn T)
    have hprod_eq :
        ∑ T ∈ mesh, ∑ _i : Fin (d + 1), Q * C_tr ^ 2 * C_stress * gradCell T =
          ((d : ℝ) + 1) * Q * C_tr ^ 2 * C_stress * ∑ T ∈ mesh, gradCell T := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
      ring
    exact hstep1.trans (hattach_eq ▸ hsub_prod.trans (hprod_le.trans_eq hprod_eq))
  have hgrad_sum_le : ∑ T ∈ mesh, gradCell T ≤ ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 := by
    have hgrad_cell_sum :
        ∑ T ∈ mesh, gradCell T =
          ∫ x in Ω, ∑ r : Fin d, ‖(u.coord r).grad x‖ ^ 2 := by
      have hint_r : ∀ r : Fin d,
          IntegrableOn (fun x : Euc[d] ↦ ‖(u.coord r).grad x‖ ^ 2) Ω volume := fun r ↦
        (FiniteElement.memLp_piecewiseGrad hmesh
          (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r))).norm.integrable_sq
      have hint_all :
          IntegrableOn (fun x : Euc[d] ↦ ∑ r : Fin d, ‖(u.coord r).grad x‖ ^ 2) Ω volume :=
        integrable_finsetSum Finset.univ fun r _ ↦ hint_r r
      rw [hmesh.setIntegral_eq_sum_closedInterior hint_all]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      dsimp only [gradCell]; rw [dite_eq_left hT]
      refine integral_congr_ae ?_
      filter_upwards [Filter.eventually_all.2 fun r ↦
        hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
          (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r))] with x hrx
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hgx : (u.coord r).grad x =
          gradient (FiniteElement.localPolyRep hT
            (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r)) : Euc[d] → ℝ) x := hrx r
      rw [hgx, EuclideanSpace.real_norm_sq_eq]
    have hsob_grad :
        ∑ r : Fin d, ‖TauCeti.W1p.gradient (conformingVecFEToSobolev hmesh k u r)‖ ^ 2 =
          ∫ x in Ω, ∑ r : Fin d, ‖(u.coord r).grad x‖ ^ 2 := by
      have hint_r : ∀ r : Fin d,
          IntegrableOn (fun x : Euc[d] ↦ ‖(u.coord r).grad x‖ ^ 2) Ω volume := fun r ↦
        (FiniteElement.memLp_piecewiseGrad hmesh
          (FiniteElement.ConformingFE.toSubmoduleLM (u.coord r))).norm.integrable_sq
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [conformingVecFEToSobolev_apply, FiniteElement.norm_gradient_scalarFEToW1p_sq]
    have hsob_norm :
        ∑ r : Fin d, ‖TauCeti.W1p.gradient (conformingVecFEToSobolev hmesh k u r)‖ ^ 2 ≤
          ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.value (conformingVecFEToSobolev hmesh k u r)‖]
    linarith [hgrad_cell_sum, hsob_grad, hsob_norm]
  have hpref_nn : 0 ≤ ((d : ℝ) + 1) * Q * C_tr ^ 2 * C_stress := by
    have hQ : 0 ≤ Q := hmesh.Q_pos.le
    positivity
  exact hsum_facets.trans (mul_le_mul_of_nonneg_left hgrad_sum_le hpref_nn)

/-- **Mesh-independent discrete normal-stress inverse inequality across `(σ, Q)`-conforming mesh
families**: for any connected bounded Lipschitz open domain `Ω` with continuum clamped boundary
`Γ_D_set ⊆ frontier Ω` of positive `(d - 1)`-dimensional Hausdorff surface measure, fixed
regularity parameters `(σ, Q)`, polynomial degree `k`, and Lamé moduli `μ > 0`,
`0 < 2 * μ + d * lam`, there exists a single constant `C_inv ≥ 0` (independent of `mesh`, `Γ_D`,
and `Γ_C`) such that for every `(σ, Q)`-conforming mesh `hmesh`, Dirichlet facet set `Γ_D`
covering `Γ_D_set`, contact facet set `Γ_C ⊆ boundaryMeshFacets Ω mesh`, and
`u ∈ zeroOnFacetsVecSubmodule hmesh k Γ_D`,
`simplexMeshDiam mesh * ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2 ≤
  C_inv * conformingElasticBilin hmesh k lam μ u u`. -/
theorem conformingNormalStress_discrete_inverse_le
    {Ω : Set Euc[d]} (hΩ_open : IsOpen Ω)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω)
    {Γ_D_set : Set Euc[d]} (hΓD_meas : MeasurableSet Γ_D_set)
    (hΓD_front : Γ_D_set ⊆ frontier Ω)
    (hΓD_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure Ω Γ_D_set)
    (σ Q : ℝ) (k : ℕ) {lam μ : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C_inv ≥ (0 : ℝ),
      ∀ {mesh : Finset MeshSimplex[d]}
        (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
        {Γ_D Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))},
        Γ_D_set ⊆ conformingClampedSet Γ_D →
        ∀ (hΓC : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh),
        ∀ u ∈ FiniteElement.zeroOnFacetsVecSubmodule hmesh k Γ_D,
          FiniteElement.simplexMeshDiam mesh *
              ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2 ≤
            C_inv * conformingElasticBilin hmesh k lam μ u u := by
  obtain ⟨α_coer, hα_pos, hKorn_all⟩ :=
    conformingElasticBilin_coercive_of_clamped hΩ_open hΩ hconn hΓD_meas hΓD_front hΓD_pos
      hμ hbulk
  let C_stress : ℝ := (|lam| * Real.sqrt d + 2 * |μ|) ^ 2
  let C_tr : ℝ := FiniteElement.discreteTraceConst d k σ
  let C_inv : ℝ := ((d : ℝ) + 1) * max Q 0 * C_tr ^ 2 * C_stress / α_coer
  have hC_inv_nn : 0 ≤ C_inv := by positivity
  refine ⟨C_inv, hC_inv_nn, fun {mesh} hmesh {Γ_D Γ_C} hcover hΓC u hu ↦ ?_⟩
  have hQ_eq : max Q 0 = Q := max_eq_left hmesh.Q_pos.le
  have hh1 := conformingNormalStress_discrete_inverse_h1_le hmesh hΓC k lam μ u
  have hKorn := (hKorn_all hmesh k hcover).1 u hu
  calc
    FiniteElement.simplexMeshDiam mesh * ‖conformingNormalStress hmesh hΓC k lam μ u‖ ^ 2
      ≤ ((d : ℝ) + 1) * Q * C_tr ^ 2 * C_stress *
          ‖conformingVecFEToSobolev hmesh k u‖ ^ 2 := hh1
    _ = C_inv * (α_coer * ‖conformingVecFEToSobolev hmesh k u‖ ^ 2) := by
        dsimp only [C_inv]; rw [hQ_eq]; field_simp [hα_pos.ne']
    _ ≤ C_inv * conformingElasticBilin hmesh k lam μ u u :=
        mul_le_mul_of_nonneg_left hKorn hC_inv_nn

/-- **Mesh-independent conforming simplicial two-body contact well-posedness and best
approximation**: given two connected bounded Lipschitz open elastic bodies `(Ω_i, Γ_{D,i})` with
positive `(d - 1)`-dimensional Dirichlet surface measure, fixed shape-regularity/quasi-uniformity
parameters `(σ_i, Q_i)`, polynomial degrees `k_i`, and Lamé moduli `μ_i > 0`,
`0 < 2 * μ_i + d * λ_i`, there exist mesh-independent constants `α_coer > 0` and `C_inv ≥ 0` such
that across **all** `(σ_i, Q_i)`-conforming meshes `mesh_i`, Dirichlet facet sets `Γ_{D,i}`
covering `Γ_{D,set,i}`, contact facet sets `Γ_{C,i}`, finite-dimensional hybrid spaces `Vh₀`,
independent Case 2 coercive forms `a₀`, and penalty parameters `6 * C_inv < γ₀`, unique discrete
solvability holds and best approximation holds in any compatible ambient body space family
`W_body` extending `Vh` (such as `H¹(Ω_i; ℝ^d)` or piecewise-`H²` solution spaces). -/
theorem conformingContact_existsUnique_and_best_approx
    {Ω : Fin 2 → Set Euc[d]} (hΩ_open : ∀ i : Fin 2, IsOpen (Ω i))
    (hΩ : ∀ i : Fin 2, MeasureTheory.IsBoundedLipschitzDomain (Ω i))
    (hconn : ∀ i : Fin 2, IsConnected (Ω i))
    {Γ_D_set : Fin 2 → Set Euc[d]}
    (hΓD_meas : ∀ i : Fin 2, MeasurableSet (Γ_D_set i))
    (hΓD_front : ∀ i : Fin 2, Γ_D_set i ⊆ frontier (Ω i))
    (hΓD_pos : ∀ i : Fin 2, 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω i) (Γ_D_set i))
    (σ Q : Fin 2 → ℝ) (k : Fin 2 → ℕ) {lam μ : Fin 2 → ℝ}
    (hμ : ∀ i : Fin 2, 0 < μ i) (hbulk : ∀ i : Fin 2, 0 < 2 * μ i + (d : ℝ) * lam i) :
    ∃ (α_coer : ℝ) (C_inv : ℝ), 0 < α_coer ∧ 0 ≤ C_inv ∧
      ∀ {mesh : Fin 2 → Finset MeshSimplex[d]}
        (hmesh : ∀ i : Fin 2, FiniteElement.IsConformingMesh (Ω i) (mesh i) (σ i) (Q i))
        {Γ_D Γ_C : Fin 2 → Finset (MeshSimplex[d] × Fin (d + 1))},
        (∀ i : Fin 2, Γ_D_set i ⊆ conformingClampedSet (Γ_D i)) →
        ∀ (hΓC : ∀ i : Fin 2, Γ_C i ⊆ FiniteElement.boundaryMeshFacets (Ω i) (mesh i)),
        let V := fun i : Fin 2 ↦ FiniteElement.ConformingVecFE (hmesh i) (k i)
        let Vh := fun i : Fin 2 ↦ FiniteElement.zeroOnFacetsVecSubmodule (hmesh i) (k i) (Γ_D i)
        let aBody := fun i : Fin 2 ↦ conformingElasticBilin (hmesh i) (k i) (lam i) (μ i)
        let μC := fun i : Fin 2 ↦ conformingContactMeasure (Γ_C i)
        let σn := fun i : Fin 2 ↦ conformingNormalStress (hmesh i) (hΓC i) (k i) (lam i) (μ i)
        let h := fun i : Fin 2 ↦ FiniteElement.simplexMeshDiam (mesh i)
        (∀ i, ∀ w ∈ Vh i, α_coer * ‖w‖ ^ 2 ≤ aBody i w w) ∧
        (∀ (V₀ : Type) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
          (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
          (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
          (Vh₀ : Submodule ℝ V₀) [FiniteDimensional ℝ Vh₀]
          (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
          (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
          (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ},
          0 < γ₀ → 6 * C_inv < γ₀ →
          ∀ (mode : Fin 2 → ConstraintMode),
          (hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x) →
          (hc = .case2 → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ v₀ : V₀, α₀ * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀) →
          (hc = .case1 → l₀ = 0) →
          (hc = .case1 →
            ∃ i₀ : Fin 2, mode i₀ = .equality ∧ ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0) →
          (∃! u_h : discreteProductSubmodule Vh₀ Vh,
            ∀ v : discreteProductSubmodule Vh₀ Vh,
              formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
                formL l₀ lBody v.1) ∧
          (∀ u_h : discreteProductSubmodule Vh₀ Vh,
            (∀ v : discreteProductSubmodule Vh₀ Vh,
              formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
                formL l₀ lBody v.1) →
            ∀ (W_body : Fin 2 → Type)
              [∀ i, NormedAddCommGroup (W_body i)] [∀ i, NormedSpace ℝ (W_body i)]
              (ι : ∀ i : Fin 2, Vh i →ₗ[ℝ] W_body i)
              (aBody_amb : ∀ i : Fin 2, W_body i →L[ℝ] W_body i →L[ℝ] ℝ)
              (lBody_amb : ∀ i : Fin 2, StrongDual ℝ (W_body i))
              (σn_amb : ∀ i : Fin 2, W_body i →ₗ[ℝ] Lp ℝ 2 (μC i))
              (jumpBody_amb : ∀ i : Fin 2, W_body i →L[ℝ] Lp ℝ 2 (μC i)),
              (∀ i (x y : W_body i), aBody_amb i x y = aBody_amb i y x) →
              (∀ i (x : W_body i), 0 ≤ aBody_amb i x x) →
              (∀ i (x y : Vh i), aBody_amb i (ι i x) (ι i y) = aBody i x.1 y.1) →
              (∀ i (x : Vh i), lBody_amb i (ι i x) = lBody i x.1) →
              (∀ i (x : Vh i), σn_amb i (ι i x) = σn i x.1) →
              (∀ i (x : Vh i), jumpBody_amb i (ι i x) = jumpBody i x.1) →
              let Vh_amb := fun i : Fin 2 ↦ LinearMap.range (ι i)
              let u_h_amb : ProductDisp V₀ W_body :=
                mkProductDisp u_h.1.fst (fun i ↦ ι i ⟨u_h.1.snd i, u_h.2.2 i⟩)
              ∀ (u : ProductDisp V₀ W_body),
                (∀ v ∈ discreteProductSubmodule Vh₀ Vh_amb,
                  formA μC hc a₀ aBody_amb σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode u v =
                    formL l₀ lBody_amb v) →
                ∀ v_h ∈ discreteProductSubmodule Vh₀ Vh_amb,
                  activeEnergyNormSq hc a₀ aBody_amb (u - u_h_amb) +
                      ∑ i : Fin 2,
                        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
                          (nitscheStressOp μC σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode i u -
                            nitscheStressOp μC σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode i
                              u_h_amb) ≤
                    (max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2) *
                      (max (1 + 3 * C_inv) 2 *
                        ((1 + γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody_amb (u - v_h) +
                          ∑ i : Fin 2,
                            (γ₀⁻¹ *
                                meshBoundaryNormSq (h i) (-(1 / 2))
                                  (σn_amb i ((u - v_h).snd i)) +
                              γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                                (jumpDisp μC jumpHybrid jumpBody_amb i (u - v_h))))))) := by
  obtain ⟨α₀, hα₀_pos, hcoer₀⟩ := conformingElasticBilin_coercive_of_clamped
    (hΩ_open 0) (hΩ 0) (hconn 0) (hΓD_meas 0) (hΓD_front 0) (hΓD_pos 0) (hμ 0) (hbulk 0)
  obtain ⟨α₁, hα₁_pos, hcoer₁⟩ := conformingElasticBilin_coercive_of_clamped
    (hΩ_open 1) (hΩ 1) (hconn 1) (hΓD_meas 1) (hΓD_front 1) (hΓD_pos 1) (hμ 1) (hbulk 1)
  obtain ⟨C₀, hC₀_nn, hinv₀⟩ := conformingNormalStress_discrete_inverse_le
    (hΩ_open 0) (hΩ 0) (hconn 0) (hΓD_meas 0) (hΓD_front 0) (hΓD_pos 0)
    (σ 0) (Q 0) (k 0) (hμ 0) (hbulk 0)
  obtain ⟨C₁, hC₁_nn, hinv₁⟩ := conformingNormalStress_discrete_inverse_le
    (hΩ_open 1) (hΩ 1) (hconn 1) (hΓD_meas 1) (hΓD_front 1) (hΓD_pos 1)
    (σ 1) (Q 1) (k 1) (hμ 1) (hbulk 1)
  refine ⟨min α₀ α₁, max C₀ C₁, lt_min hα₀_pos hα₁_pos, le_trans hC₀_nn (le_max_left _ _), ?_⟩
  intro mesh hmesh Γ_D Γ_C hΓD_cover hΓC V Vh aBody μC σn h
  have hcoerL2₀ := (hcoer₀ (hmesh 0) (k 0) (hΓD_cover 0)).2
  have hcoerL2₁ := (hcoer₁ (hmesh 1) (k 1) (hΓD_cover 1)).2
  have hcoer_all : ∀ i, ∀ w ∈ Vh i, min α₀ α₁ * ‖w‖ ^ 2 ≤ aBody i w w := by
    intro i w hw
    fin_cases i
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hcoerL2₀ w hw)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hcoerL2₁ w hw)
  refine ⟨hcoer_all, ?_⟩
  intro V₀ _ _ hc a₀ l₀ lBody Vh₀ _ jumpHybrid jumpBody ρ γ₀ hγ hγ_large mode ha₀_symm
    ha₀_coer hl₀_case1 hcase1_eq
  have hC_nn : 0 ≤ max C₀ C₁ := le_trans hC₀_nn (le_max_left _ _)
  have hh_pos : ∀ i : Fin 2, 0 < h i := fun i ↦ (hmesh i).simplexMeshDiam_pos
  have haBody_nn : ∀ i (w : V i), 0 ≤ aBody i w w := fun i w ↦
    conformingElasticBilin_nonneg (hmesh i) (k i) (hμ i) (hbulk i) w
  have ha₀_nn : hc = .case2 → ∀ v₀ : V₀, 0 ≤ a₀ v₀ v₀ := fun hc2 v₀ ↦ by
    obtain ⟨α_hyb, hα_hyb_pos, hα_hyb⟩ := ha₀_coer hc2
    exact le_trans (mul_nonneg hα_hyb_pos.le (sq_nonneg _)) (hα_hyb v₀)
  have hinv_all : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤
        max C₀ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w := by
    intro w hw
    rw [stressSeminormSq_def]
    have hterm : ∀ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (w.snd i)) ≤
          max C₀ C₁ * γ₀⁻¹ * aBody i (w.snd i) (w.snd i) := fun i ↦ by
      rw [meshBoundaryNormSq_neg_half]
      have hi_le : h i * ‖σn i (w.snd i)‖ ^ 2 ≤ max C₀ C₁ * aBody i (w.snd i) (w.snd i) := by
        fin_cases i
        · exact (hinv₀ (hmesh 0) (hΓD_cover 0) (hΓC 0) (w.snd 0) (hw.2 0)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (haBody_nn 0 _))
        · exact (hinv₁ (hmesh 1) (hΓD_cover 1) (hΓC 1) (w.snd 1) (hw.2 1)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (haBody_nn 1 _))
      calc
        γ₀⁻¹ * (h i * ‖σn i (w.snd i)‖ ^ 2)
          ≤ γ₀⁻¹ * (max C₀ C₁ * aBody i (w.snd i) (w.snd i)) :=
            mul_le_mul_of_nonneg_left hi_le (inv_nonneg.mpr hγ.le)
        _ = max C₀ C₁ * γ₀⁻¹ * aBody i (w.snd i) (w.snd i) := by ring
    have hsum :
        ∑ i : Fin 2, γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (w.snd i)) ≤
          max C₀ C₁ * γ₀⁻¹ * ∑ i : Fin 2, aBody i (w.snd i) (w.snd i) := by
      have hsum0 :
          ∑ i : Fin 2, γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (w.snd i)) ≤
            ∑ i : Fin 2, max C₀ C₁ * γ₀⁻¹ * aBody i (w.snd i) (w.snd i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      exact hsum0.trans_eq (Finset.mul_sum _ _ _).symm
    cases hc
    · simpa [activeEnergyNormSq_def] using hsum
    · have ha0 := ha₀_nn rfl w.fst
      have h0_nn : 0 ≤ max C₀ C₁ * γ₀⁻¹ * a₀ w.fst w.fst :=
        mul_nonneg (mul_nonneg hC_nn (inv_nonneg.mpr hγ.le)) ha0
      rw [activeEnergyNormSq_def, activeFormA_case2, mul_add]
      linarith
  have haBody_coer_sub : ∀ i (w : Vh i), min α₀ α₁ * ‖w‖ ^ 2 ≤ aBody i w.1 w.1 :=
    fun i w ↦ hcoer_all i w.1 w.2
  have hcoer_eff : ∃ α_eff : ℝ, 0 < α_eff ∧
      (hc = .case2 → ∀ v₀ : V₀, α_eff * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀) ∧
      (∀ i (w : Vh i), α_eff * ‖w‖ ^ 2 ≤ aBody i w.1 w.1) := by
    cases hc with
    | case1 =>
      exact ⟨min α₀ α₁, lt_min hα₀_pos hα₁_pos, fun h ↦ HybridCase.noConfusion h, haBody_coer_sub⟩
    | case2 =>
      obtain ⟨α_hyb, hα_hyb_pos, hα_hyb⟩ := ha₀_coer rfl
      refine ⟨min α_hyb (min α₀ α₁), lt_min hα_hyb_pos (lt_min hα₀_pos hα₁_pos),
        fun _ v₀ ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
          (hα_hyb v₀),
        fun i w ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
          (haBody_coer_sub i w)⟩
  obtain ⟨α_eff, hα_eff_pos, ha₀_coer_eff, haBody_coer_eff⟩ := hcoer_eff
  let aBodySub : ∀ i : Fin 2, Vh i →L[ℝ] Vh i →L[ℝ] ℝ := fun i ↦
    ((aBody i).comp (Vh i).subtypeL).flip.comp (Vh i).subtypeL |>.flip
  let lBodySub : ∀ i : Fin 2, StrongDual ℝ (Vh i) := fun i ↦ (lBody i).comp (Vh i).subtypeL
  let σnSub : ∀ i : Fin 2, Vh i →ₗ[ℝ] Lp ℝ 2 (μC i) := fun i ↦ (σn i).comp (Vh i).subtype
  let jumpBodySub : ∀ i : Fin 2, Vh i →L[ℝ] Lp ℝ 2 (μC i) := fun i ↦
    (jumpBody i).comp (Vh i).subtypeL
  let Wh := discreteProductSubmodule Vh₀ Vh
  let WhSub := discreteProductSubmodule Vh₀ (fun i : Fin 2 ↦ (⊤ : Submodule ℝ (Vh i)))
  let emb : ProductDisp V₀ (fun i ↦ Vh i) →ₗ[ℝ] ProductDisp V₀ V :=
    { toFun := fun x ↦ mkProductDisp x.fst (fun i ↦ (x.snd i).1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hemb_mem : ∀ x : WhSub, emb x.1 ∈ Wh := fun x ↦ ⟨x.2.1, fun i ↦ (x.1.snd i).2⟩
  have hmem_emb : ∀ v ∈ Wh, ∃ x : WhSub, emb x.1 = v := fun v hv ↦ by
    refine ⟨⟨mkProductDisp v.fst (fun i ↦ ⟨v.snd i, hv.2 i⟩), ⟨hv.1, fun _ ↦ Submodule.mem_top⟩⟩,
      productDisp_ext rfl fun _ ↦ rfl⟩
  have hemb_formA : ∀ (x y : ProductDisp V₀ (fun i ↦ Vh i)),
      formA μC hc a₀ aBodySub σnSub jumpHybrid jumpBodySub ρ γ₀ h mode x y =
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode (emb x) (emb y) := fun x y ↦ by
    have ha_eq : activeFormA hc a₀ aBodySub x y =
        activeFormA hc a₀ aBody (emb x) (emb y) := by
      cases hc <;> rfl
    have hc_eq : formC μC σnSub γ₀ h x y = formC μC σn γ₀ h (emb x) (emb y) := rfl
    have hb_eq : formB μC σnSub jumpHybrid jumpBodySub ρ γ₀ h mode x y =
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode (emb x) (emb y) := by
      rw [formB_def, formB_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [formBi_def, formBi_def, nitscheStressOp_def, nitscheNormalStress_def,
        nitscheStressDeriv_def, jumpDisp_def, nitscheStressOp_def, nitscheNormalStress_def,
        nitscheStressDeriv_def, jumpDisp_def]
      rfl
    rw [formA_def, formA_def, ha_eq, hb_eq, hc_eq]
  have hemb_formL : ∀ (y : ProductDisp V₀ (fun i ↦ Vh i)),
      formL l₀ lBodySub y = formL l₀ lBody (emb y) := fun _ ↦ rfl
  have hinv_sub : ∀ w ∈ WhSub,
      stressSeminormSq μC σnSub γ₀ h w ≤
        max C₀ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBodySub w := fun w hw ↦ by
    have hs_eq : stressSeminormSq μC σnSub γ₀ h w = stressSeminormSq μC σn γ₀ h (emb w) := rfl
    have ha_eq : activeEnergyNormSq hc a₀ aBodySub w =
        activeEnergyNormSq hc a₀ aBody (emb w) := by
      cases hc <;> rfl
    rw [hs_eq, ha_eq]
    exact hinv_all (emb w) ⟨hw.1, fun i ↦ (w.snd i).2⟩
  have hC_lt : max C₀ C₁ < γ₀ := by linarith
  have hex_sub :=
    (existsUnique_discrete_solution_and_stability μC hc a₀ aBodySub l₀ lBodySub
      Vh₀ (fun _ ↦ ⊤) σnSub jumpHybrid jumpBodySub ρ hγ hC_lt hα_eff_pos hh_pos
      mode hl₀_case1 hcase1_eq ha₀_coer_eff haBody_coer_eff hinv_sub).1
  refine ⟨?_, ?_⟩
  · obtain ⟨u_sub, hu_sub_sol, hu_sub_uniq⟩ := hex_sub
    refine ⟨⟨emb u_sub.1, hemb_mem u_sub⟩, fun v ↦ ?_, fun u' hu' ↦ ?_⟩
    · obtain ⟨v_sub, hv_eq⟩ := hmem_emb v.1 v.2
      rw [← hv_eq, ← hemb_formA, ← hemb_formL]
      exact hu_sub_sol v_sub
    · obtain ⟨u_sub', hu'_eq⟩ := hmem_emb u'.1 u'.2
      have hsol_sub : ∀ v_sub : WhSub,
          formA μC hc a₀ aBodySub σnSub jumpHybrid jumpBodySub ρ γ₀ h mode u_sub'.1 v_sub.1 =
            formL l₀ lBodySub v_sub.1 := fun v_sub ↦ by
        rw [hemb_formA, hemb_formL, hu'_eq]
        exact hu' ⟨emb v_sub.1, hemb_mem v_sub⟩
      have heq_sub := hu_sub_uniq u_sub' hsol_sub
      exact Subtype.ext (hu'_eq.symm.trans (congrArg (fun z : WhSub ↦ emb z.1) heq_sub))
  · intro u_h huh_sol W_body _ _ ι aBody_amb lBody_amb σn_amb jumpBody_amb
      haBody_amb_symm haBody_amb_nn haBody_compat hlBody_compat hσn_compat hjump_compat
      Vh_amb u_h_amb u hu_sol v_h hv_h
    have hu_h_amb_mem : u_h_amb ∈ discreteProductSubmodule Vh₀ Vh_amb :=
      ⟨u_h.2.1, fun i ↦ ⟨⟨u_h.1.snd i, u_h.2.2 i⟩, rfl⟩⟩
    have hcompat_formA : ∀ (x y : discreteProductSubmodule Vh₀ Vh),
        formA μC hc a₀ aBody_amb σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode
          (mkProductDisp x.1.fst (fun i ↦ ι i ⟨x.1.snd i, x.2.2 i⟩))
          (mkProductDisp y.1.fst (fun i ↦ ι i ⟨y.1.snd i, y.2.2 i⟩)) =
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode x.1 y.1 := fun x y ↦ by
      have ha_eq : activeFormA hc a₀ aBody_amb
            (mkProductDisp x.1.fst (fun i ↦ ι i ⟨x.1.snd i, x.2.2 i⟩))
            (mkProductDisp y.1.fst (fun i ↦ ι i ⟨y.1.snd i, y.2.2 i⟩)) =
          activeFormA hc a₀ aBody x.1 y.1 := by
        cases hc
        · simp [activeFormA_case1, haBody_compat]
        · simp [activeFormA_case2, haBody_compat]
      have hc_eq : formC μC σn_amb γ₀ h
            (mkProductDisp x.1.fst (fun i ↦ ι i ⟨x.1.snd i, x.2.2 i⟩))
            (mkProductDisp y.1.fst (fun i ↦ ι i ⟨y.1.snd i, y.2.2 i⟩)) =
          formC μC σn γ₀ h x.1 y.1 := by
        rw [formC_def, formC_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [formCi_def, formCi_def, mkProductDisp_snd, mkProductDisp_snd, hσn_compat, hσn_compat]
      have hb_eq : formB μC σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode
            (mkProductDisp x.1.fst (fun i ↦ ι i ⟨x.1.snd i, x.2.2 i⟩))
            (mkProductDisp y.1.fst (fun i ↦ ι i ⟨y.1.snd i, y.2.2 i⟩)) =
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode x.1 y.1 := by
        rw [formB_def, formB_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [formBi_def, nitscheStressOp_def, nitscheNormalStress_def,
          nitscheStressDeriv_def, jumpDisp_def, mkProductDisp_fst, mkProductDisp_snd,
          hσn_compat, hjump_compat]
      rw [formA_def, formA_def, ha_eq, hb_eq, hc_eq]
    have hinv_amb : ∀ w ∈ discreteProductSubmodule Vh₀ Vh_amb,
        stressSeminormSq μC σn_amb γ₀ h w ≤
          max C₀ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody_amb w := fun w hw ↦ by
      choose x hx using hw.2
      let w_disc : ProductDisp V₀ V := mkProductDisp w.fst (fun i ↦ (x i).1)
      have hw_disc_mem : w_disc ∈ discreteProductSubmodule Vh₀ Vh := ⟨hw.1, fun i ↦ (x i).2⟩
      have hw_eq : w = mkProductDisp w.fst (fun i ↦ ι i (x i)) :=
        productDisp_ext rfl (fun i ↦ (hx i).symm)
      have hs_eq : stressSeminormSq μC σn_amb γ₀ h w = stressSeminormSq μC σn γ₀ h w_disc := by
        rw [hw_eq, stressSeminormSq_def, stressSeminormSq_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [w_disc, mkProductDisp_snd, hσn_compat]
      have ha_eq : activeEnergyNormSq hc a₀ aBody_amb w =
          activeEnergyNormSq hc a₀ aBody w_disc := by
        rw [hw_eq, activeEnergyNormSq_def, activeEnergyNormSq_def]
        cases hc
        · simp [w_disc, activeFormA_case1, haBody_compat]
        · simp [w_disc, activeFormA_case2, haBody_compat]
      rw [hs_eq, ha_eq]
      exact hinv_all w_disc hw_disc_mem
    have huh_sol_amb : ∀ v ∈ discreteProductSubmodule Vh₀ Vh_amb,
        formA μC hc a₀ aBody_amb σn_amb jumpHybrid jumpBody_amb ρ γ₀ h mode u_h_amb v =
          formL l₀ lBody_amb v := fun v hv ↦ by
      choose x hx using hv.2
      let v_disc : discreteProductSubmodule Vh₀ Vh :=
        ⟨mkProductDisp v.fst (fun i ↦ (x i).1), ⟨hv.1, fun i ↦ (x i).2⟩⟩
      have hv_eq : v = mkProductDisp v_disc.1.fst (fun i ↦ ι i ⟨v_disc.1.snd i, v_disc.2.2 i⟩) :=
        productDisp_ext rfl (fun i ↦ (hx i).symm)
      have hl_eq : formL l₀ lBody_amb v = formL l₀ lBody v_disc.1 := by
        rw [hv_eq, formL_def, formL_def]
        simp only [v_disc, mkProductDisp_fst, mkProductDisp_snd, hlBody_compat]
      rw [hl_eq, hv_eq, hcompat_formA u_h v_disc]
      exact huh_sol v_disc
    exact best_approximation_estimate μC hc a₀ aBody_amb l₀ lBody_amb Vh₀ Vh_amb σn_amb
      jumpHybrid jumpBody_amb ρ hγ hC_nn hγ_large hh_pos mode ha₀_symm ha₀_nn
      haBody_amb_symm haBody_amb_nn hinv_amb hu_h_amb_mem hu_sol huh_sol_amb hv_h

end ContactNormalStressAndInverse

end Papers.arxiv_2501_16882
