module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.SmoothGaussGreen
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.VariationMeasure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Intrinsic Exterior-Boundary Divergence Theorem on Polyhedral Lipschitz Domains

This module proves an intrinsic exterior-boundary divergence theorem for `x`-primitives on
arbitrary un-decomposed bounded Lipschitz domains `Ω ⊆ EuclideanSpace ℝ (Fin 3)` (`Section 3
Step (ii)` of Sommariva and Vianello, `arXiv:2502.03446v1`), without requiring decomposition into
convex cells:

1. **General Lipschitz-domain `x`-primitive Gauss–Green identity**:
   `setIntegral_isBoundedLipschitzDomain_coord0_primitive` applies the Euclidean Gauss–Green
   identity and reduced-boundary frontier identification to express `∫_{WithLp.ofLp '' Ω} φ` as
   `∫_{frontier Ω} Φ(p) * (outerNormal Ω p) 0 ∂μHE[2]`.
2. **Local half-space outer normal identification & exterior-face divergence theorem**:
   `outerNormal_eq_of_eventually_eq_halfSpace` proves `outerNormal Ω p = ν` whenever `Ω` agrees
   almost everywhere in a ball around `p ∈ ∂*Ω` with `{z | ⟪z, ν⟫ < ⟪p, ν⟫}`, and
   `setIntegral_polyhedralDomain_coord0_primitive` sums the exterior face integrals
   `∑ i, (ν i 0) * ∫_{F i} Φ ∂μHE[2]` over any `μHE[2]`-a.e. disjoint face partition of
   `frontier Ω`.
3. **Uniform translating-chart helper & un-decomposed nonconvex 3D L-prism (`lPrismDomain`)**:
   `matchesCylinder_of_translating` constructs uniform `BoundaryGraphChart 3` charts for locally
   translating Lipschitz level sets, and we certify `IsBoundedLipschitzDomain` plus an exact
   8-face exterior boundary partition (with no internal wall at `x₀ = 0`) for `lPrismDomain`.
   (The multiply-connected square-torus prism builds on this module in `TorusPrismDomain.lean`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2502_03446

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. General Bounded Lipschitz Domain Gauss–Green & Half-Space Normal Identification -/

section LipschitzDivergence

private lemma continuous_inner_right (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, v⟫_ℝ) := by
  fun_prop

private lemma setIntegral_ofLp_image' (S : Set (EuclideanSpace ℝ (Fin 3)))
    (f : (Fin 3 → ℝ) → ℝ) :
    ∫ x in WithLp.ofLp '' S, f x = ∫ p in S, f (WithLp.ofLp p) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_image_emb
    ((WithLp.measurable_ofLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (WithLp.equiv 2 (Fin 3 → ℝ)).injective) f S

/-- **Intrinsic `x`-primitive Gauss–Green identity on a bounded Lipschitz domain in `ℝ³`**: for
`Ω : Set (EuclideanSpace ℝ (Fin 3))` satisfying `MeasureTheory.IsBoundedLipschitzDomain Ω`
and `C¹` function `Φ` with `∂_{x₀} Φ = φ`, `∫_{WithLp.ofLp '' Ω} φ` equals
`∫_{frontier Ω} Φ(p) * (outerNormal Ω p) 0 ∂μHE[2]`. -/
theorem setIntegral_isBoundedLipschitzDomain_coord0_primitive
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)))
    (hderiv : ∀ p : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) = φ (WithLp.ofLp p)) :
    ∫ x in WithLp.ofLp '' Ω, φ x =
      ∫ p in frontier Ω, Φ (WithLp.ofLp p) *
        (TauCeti.outerNormal volume (⊤ : Opens _) Ω p) 0 ∂μHE[2] := by
  have hlhs : ∫ x in WithLp.ofLp '' Ω, φ x =
      ∫ p in Ω, fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) := by
    rw [setIntegral_ofLp_image']
    exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun p _ ↦ (hderiv p).symm
  have hgg :=
    hΩ.integral_fderiv_single_eq_integral_outerNormal isOpen_univ (subset_univ _) hΦ.contDiffOn 0
  have hae : (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) =ᵐ[
      μHE[2]] frontier Ω := by
    simpa [finrank_euclideanSpace_fin] using hΩ.reducedBoundary_ae_eq_frontier
  rw [hlhs, hgg]
  simpa [finrank_euclideanSpace_fin] using setIntegral_congr_set hae

/-- **Local half-space outer normal identification**: if `Ω` is a bounded Lipschitz domain,
`p ∈ ∂*Ω`, and `Ω` agrees a.e. in `ball p δ` (`0 < δ`) with
`{z | ⟪z, ν⟫ < ⟪p, ν⟫}` (`‖ν‖ = 1`), then
`TauCeti.outerNormal volume ⊤ Ω p = ν`. -/
theorem outerNormal_eq_of_eventually_eq_halfSpace
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    {p ν : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω)
    (hν : ‖ν‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hae : Ω =ᵐ[volume.restrict (ball p δ)] {z | ⟪z, ν⟫_ℝ < ⟪p, ν⟫_ℝ}) :
    TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p = ν := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball p δ, isOpen_ball⟩
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪z, ν⟫_ℝ < ⟪p, ν⟫_ℝ}
  have hpU_mem : p ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) := mem_ball_self hδ
  have hloc := hΩ.hasLocallyFinitePerimeterOn
  have hpU_Ω : p ∈ TauCeti.reducedBoundary volume U Ω := by
    rw [reducedBoundary_mono_opens hloc le_top]; exact ⟨hp, hpU_mem⟩
  have hnorm_loc : TauCeti.outerNormal volume U Ω p =
      TauCeti.outerNormal volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) Ω p :=
    outerNormal_mono_opens hloc le_top hpU_Ω
  have hpU_H : p ∈ TauCeti.reducedBoundary volume U H := by
    rwa [← TauCeti.reducedBoundary_congr_ae hae]
  have hnorm_H : TauCeti.outerNormal volume U Ω p = TauCeti.outerNormal volume U H p :=
    congrFun (TauCeti.outerNormal_congr_ae hae) p
  rw [← hnorm_loc, hnorm_H]
  obtain ⟨huH, hfinH⟩ :=
    TauCeti.locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hpU_H
  let varH : Measure U := TauCeti.variationMeasure volume U (H.indicator 1)
  let M₁ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    varH.map ((↑) : U → EuclideanSpace ℝ (Fin 3))
  let M₂ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ {z | ⟪z, ν⟫_ℝ = ⟪p, ν⟫_ℝ})
  have hM₂_fin : M₂ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    have hsub : (U : Set _) ∩ {z | ⟪z, ν⟫_ℝ = ⟪p, ν⟫_ℝ} =
        {z | ⟪z, ν⟫_ℝ = ⟪p, ν⟫_ℝ} ∩ ball p δ := by
      ext z; simp [U, and_comm]
    rw [hsub]
    have hlt := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν ⟪p, ν⟫_ℝ
    have himg : (μHE[2].restrict
        {z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν⟫_ℝ = ⟪p, ν⟫_ℝ})
          (ball p δ) < ⊤ := by
      have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
        rw [finrank_euclideanSpace_fin]
      rw [← hfin_dim, hlt, Measure.map_apply
        ((TauCeti.isometry_smul_add_coe (ν := ν) ⟪p, ν⟫_ℝ).continuous.measurable)
        measurableSet_ball]
      have hpre : (fun y : (ℝ ∙ ν)ᗮ ↦
            ⟪p, ν⟫_ℝ • ν + (y : EuclideanSpace ℝ (Fin 3))) ⁻¹' ball p δ ⊆
          ball 0 (δ + ‖p - ⟪p, ν⟫_ℝ • ν‖) := fun y hy ↦ by
        simp only [mem_preimage, mem_ball, dist_zero_right] at hy ⊢
        calc ‖(y : EuclideanSpace ℝ (Fin 3))‖
            = dist (⟪p, ν⟫_ℝ • ν + (y : EuclideanSpace ℝ (Fin 3)))
                (⟪p, ν⟫_ℝ • ν) := by simp [dist_eq_norm]
          _ ≤ dist (⟪p, ν⟫_ℝ • ν + (y : EuclideanSpace ℝ (Fin 3))) p +
                dist p (⟪p, ν⟫_ℝ • ν) := dist_triangle _ _ _
          _ < δ + ‖p - ⟪p, ν⟫_ℝ • ν‖ :=
              add_lt_add_of_lt_of_le hy (by rw [dist_eq_norm])
      exact (measure_mono hpre).trans_lt measure_ball_lt_top
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_comm] at himg
    exact himg
  have hM_open : ∀ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W → M₁ W = M₂ W := by
    intro W hW
    let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨W ∩ U, hW.inter U.isOpen⟩
    have hVU : V ≤ U := Set.inter_subset_right
    have hpre_eq : ((↑) : U → EuclideanSpace ℝ (Fin 3)) ⁻¹' W =
        ((↑) : U → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          (V : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext y; exact ⟨fun hy ↦ ⟨hy, y.2⟩, fun hy ↦ hy.1⟩
    rw [Measure.map_apply continuous_subtype_val.measurable hW.measurableSet, hpre_eq,
      TauCeti.variationMeasure_preimage_coe huH hfinH hVU, ← TauCeti.perimeter_def,
      TauCeti.perimeter_setOf_inner_lt hν ⟪p, ν⟫_ℝ V]
    have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    rw [hfin_dim, Measure.restrict_apply hW.measurableSet]
    congr 1; ext z; simp [V, and_comm, and_left_comm]
  have hM₁_fin : IsFiniteMeasure M₁ := ⟨by rw [hM_open univ isOpen_univ]; exact hM₂_fin⟩
  have hM₂_fin' : IsFiniteMeasure M₂ := ⟨hM₂_fin⟩
  have hM_eq : M₁ = M₂ := Measure.OuterRegular.ext_isOpen hM_open
  have : IsLocallyFiniteMeasure varH := by
    refine ⟨fun x ↦ ⟨univ, Filter.univ_mem, ?_⟩⟩
    have htop : M₁ univ < ⊤ := measure_lt_top M₁ univ
    simpa [M₁, Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] using htop
  have hσ_loc : LocallyIntegrable (fun _ : U ↦ -ν) varH := locallyIntegrable_const (-ν)
  have hpair : ∀ φ : 𝓓(U, EuclideanSpace ℝ (Fin 3)),
      ∫ x, TestFunction.divergenceCLM φ x * H.indicator 1 x =
        -∫ y : U, ⟪φ y, -ν⟫_ℝ ∂varH := by
    intro φ
    have hdiv : (fun x ↦ TestFunction.divergenceCLM φ x * H.indicator 1 x) =
        H.indicator (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) := by
      ext x; by_cases hx : x ∈ H <;> simp [hx, TestFunction.divergenceCLM_apply]
    rw [hdiv, integral_indicator (isOpen_lt (continuous_inner_right ν)
      continuous_const).measurableSet]
    have hhs := TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hν ⟪p, ν⟫_ℝ
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
      rw [finrank_euclideanSpace_fin]
    rw [hfin_dim] at hhs
    rw [hhs]
    have hrhs : -∫ y : U, ⟪φ y, -ν⟫_ℝ ∂varH =
        ∫ y : U, ⟪(φ : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3)) y, ν⟫_ℝ ∂varH := by
      simp_rw [inner_neg_right, integral_neg, neg_neg]
    rw [hrhs]
    have hemb : MeasurableEmbedding ((↑) : U → EuclideanSpace ℝ (Fin 3)) :=
      MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
    rw [← hemb.integral_map (fun x ↦ ⟪(φ : _ → _) x, ν⟫_ℝ)]
    change _ = ∫ x : EuclideanSpace ℝ (Fin 3), ⟪(φ : _ → _) x, ν⟫_ℝ ∂M₁
    rw [hM_eq]
    have hsup : ∫ x : EuclideanSpace ℝ (Fin 3), ⟪(φ : _ → _) x, ν⟫_ℝ ∂M₂ =
        ∫ x in {z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν⟫_ℝ = ⟪p, ν⟫_ℝ},
          ⟪(φ : _ → _) x, ν⟫_ℝ ∂μHE[2] := by
      dsimp only [M₂]
      rw [← integral_indicator (U.isOpen.measurableSet.inter
        ((isClosed_eq (continuous_inner_right ν) continuous_const).measurableSet)),
        ← integral_indicator
          ((isClosed_eq (continuous_inner_right ν) continuous_const).measurableSet)]
      congr 1; ext x
      by_cases hxH : ⟪x, ν⟫_ℝ = ⟪p, ν⟫_ℝ <;> by_cases hxU : x ∈ (U : Set _)
      · simp [hxH, hxU]
      · have h0 : (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 :=
          Function.notMem_support.mp fun hm ↦ hxU (φ.tsupport_subset (subset_closure hm))
        simp [hxH, hxU, h0]
      · simp [hxH, hxU]
      · simp [hxH, hxU]
    exact hsup.symm
  have hae_pol := TauCeti.ae_eq_polarDensity huH hfinH hσ_loc hpair
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (⨍ y in ((↑) : U → EuclideanSpace ℝ (Fin 3)) ⁻¹' closedBall p r,
        TauCeti.polarDensity volume U (H.indicator 1) y ∂varH) = -ν := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hne0 : varH (((↑) : U → EuclideanSpace ℝ (Fin 3)) ⁻¹' closedBall p r) ≠ 0 :=
      TauCeti.variationMeasure_preimage_closedBall_ne_zero hpU_H hr.1
    have hnetop : varH (((↑) : U → EuclideanSpace ℝ (Fin 3)) ⁻¹' closedBall p r) ≠ ⊤ := by
      have htop : M₁ univ < ⊤ := measure_lt_top M₁ univ
      have hvar_top : varH univ < ⊤ := by
        simpa [M₁, Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ]
          using htop
      exact (lt_of_le_of_lt (measure_mono (subset_univ _)) hvar_top).ne
    rw [average_congr (ae_restrict_of_ae hae_pol.symm), setAverage_const hne0 hnetop]
  have ht := TauCeti.tendsto_setAverage_polarDensity hpU_H
  have ht' : Filter.Tendsto (fun _ : ℝ ↦ -ν) (𝓝[>] (0 : ℝ)) (𝓝 (-ν)) :=
    tendsto_const_nhds
  exact neg_inj.mp (tendsto_nhds_unique (ht.congr' hev) ht')

/-- The intersection of two non-parallel planes in `ℝ³` has `μHE[2]` measure zero. -/
theorem euclideanHausdorffMeasure_two_inter_hyperplanes_eq_zero
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin 3)} (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (hne₁ : ν₁ ≠ ν₂) (hne₂ : ν₁ ≠ -ν₂) (c₁ c₂ : ℝ) :
    μHE[2] ({p : EuclideanSpace ℝ (Fin 3) |
      ⟪p, ν₁⟫_ℝ = c₁ ∧ ⟪p, ν₂⟫_ℝ = c₂}) = 0 := by
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  have heq : μHE[2] ({p : EuclideanSpace ℝ (Fin 3) |
        ⟪p, ν₁⟫_ℝ = c₁ ∧ ⟪p, ν₂⟫_ℝ = c₂}) =
      (μHE[2].restrict {p : EuclideanSpace ℝ (Fin 3) | ⟪p, ν₁⟫_ℝ = c₁})
        {p : EuclideanSpace ℝ (Fin 3) | ⟪p, ν₂⟫_ℝ = c₂} := by
    rw [Measure.restrict_apply
      ((isClosed_eq (continuous_inner_right ν₂) continuous_const).measurableSet)]
    congr 1; ext p; simp [and_comm]
  rw [heq, ← hfin_dim, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν₁ c₁,
    Measure.map_apply ((TauCeti.isometry_smul_add_coe (ν := ν₁) c₁).continuous.measurable)
      ((isClosed_eq (continuous_inner_right ν₂) continuous_const).measurableSet)]
  let S : Set (ℝ ∙ ν₁)ᗮ :=
    (fun y : (ℝ ∙ ν₁)ᗮ ↦ c₁ • ν₁ + (y : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      {p : EuclideanSpace ℝ (Fin 3) | ⟪p, ν₂⟫_ℝ = c₂}
  let A : AffineSubspace ℝ (ℝ ∙ ν₁)ᗮ :=
    { carrier := S
      smul_vsub_vadd_mem' := fun t x y z hx hy hz ↦ by
        simp only [S, mem_preimage, mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul,
          Submodule.coe_sub, vsub_eq_sub, vadd_eq_add] at hx hy hz ⊢
        simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at hx hy hz ⊢
        rw [show c₁ * ⟪ν₁, ν₂⟫_ℝ +
            (t * (⟪(x : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ -
              ⟪(y : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ) +
              ⟪(z : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ) =
            t * ((c₁ * ⟪ν₁, ν₂⟫_ℝ + ⟪(x : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ) -
              (c₁ * ⟪ν₁, ν₂⟫_ℝ + ⟪(y : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ)) +
              (c₁ * ⟪ν₁, ν₂⟫_ℝ + ⟪(z : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ) by ring,
          hx, hy, hz]
        ring }
  change volume (A : Set (ℝ ∙ ν₁)ᗮ) = 0
  by_cases hne : (A : Set (ℝ ∙ ν₁)ᗮ).Nonempty
  · refine Measure.addHaar_affineSubspace volume A fun htop ↦ ?_
    obtain ⟨y₀, hy₀⟩ := hne
    let w₀ : EuclideanSpace ℝ (Fin 3) := ν₂ - ⟪ν₂, ν₁⟫_ℝ • ν₁
    have hw₀_orth : w₀ ∈ (ℝ ∙ ν₁)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [w₀, inner_sub_left, real_inner_smul_left, hν₁]
    let w : (ℝ ∙ ν₁)ᗮ := ⟨w₀, hw₀_orth⟩
    have hmem : y₀ + w ∈ (A : Set (ℝ ∙ ν₁)ᗮ) := by rw [htop]; trivial
    have hy0 : ⟪c₁ • ν₁ + (y₀ : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ = c₂ := hy₀
    have hy1 :
        ⟪c₁ • ν₁ + ((y₀ + w : (ℝ ∙ ν₁)ᗮ) : EuclideanSpace ℝ (Fin 3)), ν₂⟫_ℝ =
          c₂ := hmem
    have hw_in : ⟪w₀, ν₂⟫_ℝ = 1 - ⟪ν₂, ν₁⟫_ℝ ^ 2 := by
      simp only [w₀, inner_sub_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, hν₂,
        show ⟪ν₁, ν₂⟫_ℝ = ⟪ν₂, ν₁⟫_ℝ from real_inner_comm _ _]
      ring
    have hw_zero : ⟪w₀, ν₂⟫_ℝ = 0 := by
      have := hy1; simp only [Submodule.coe_add, w] at this
      rw [show c₁ • ν₁ + ((y₀ : EuclideanSpace ℝ (Fin 3)) + w₀) =
          (c₁ • ν₁ + (y₀ : EuclideanSpace ℝ (Fin 3))) + w₀ by abel,
        inner_add_left, hy0] at this
      linarith
    have hsq : ⟪ν₂, ν₁⟫_ℝ ^ 2 = 1 := by linarith
    have hpm : ⟪ν₂, ν₁⟫_ℝ = 1 ∨ ⟪ν₂, ν₁⟫_ℝ = -1 := sq_eq_one_iff.mp hsq
    rcases hpm with h1 | h1
    · have hnorm0 : ‖ν₁ - ν₂‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hν₁, hν₂, real_inner_comm, h1]; norm_num
      have h0 : ‖ν₁ - ν₂‖ = 0 := by nlinarith [norm_nonneg (ν₁ - ν₂)]
      exact hne₁ (sub_eq_zero.mp (norm_eq_zero.mp h0))
    · have hnorm0 : ‖ν₁ + ν₂‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hν₁, hν₂, real_inner_comm, h1]; norm_num
      have h0 : ‖ν₁ + ν₂‖ = 0 := by nlinarith [norm_nonneg (ν₁ + ν₂)]
      exact hne₂ (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0))
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, measure_empty]

private lemma setIntegral_iUnion_ae_finset {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (hFm : ∀ i, MeasurableSet (F i))
    (hdisj : Pairwise fun i j ↦ μ (F i ∩ F j) = 0)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hint : ∀ i, IntegrableOn g (F i) μ) :
    ∫ p in ⋃ i : ι, F i, g p ∂μ = ∑ i : ι, ∫ p in F i, g p ∂μ := by
  classical
  have hmain : ∀ s : Finset ι,
      (∀ i ∈ s, IntegrableOn g (F i) μ) →
      ∫ p in ⋃ i ∈ s, F i, g p ∂μ = ∑ i ∈ s, ∫ p in F i, g p ∂μ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert his]
      have hsub_int : IntegrableOn g (⋃ j ∈ s, F j) μ :=
        integrableOn_finset_iUnion.mpr fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      have hi_int : IntegrableOn g (F i) μ := hs i (Finset.mem_insert_self i s)
      have hnull : μ (F i ∩ ⋃ j ∈ s, F j) = 0 := by
        rw [Set.inter_iUnion₂]
        exact measure_biUnion_null_iff s.countable_toSet |>.mpr fun j hj ↦
          hdisj (fun h ↦ his (h ▸ hj))
      have hint_un : ∫ p in F i ∪ ⋃ j ∈ s, F j, g p ∂μ =
          (∫ p in F i, g p ∂μ) + ∫ p in ⋃ j ∈ s, F j, g p ∂μ :=
        setIntegral_union₀ hnull
          (Finset.measurableSet_biUnion s fun j _ ↦ hFm j).nullMeasurableSet hi_int hsub_int
      rw [hint_un, ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
  simpa using hmain Finset.univ fun i _ ↦ hint i

/-- **Intrinsic exterior-boundary divergence theorem on un-decomposed polyhedral domains**: if
`Ω ⊆ EuclideanSpace ℝ (Fin 3)` is a bounded Lipschitz domain whose `frontier Ω` is covered
`μHE[2]`-a.e. by finitely many measurable faces `F i ⊆ frontier Ω` with pairwise `μHE[2]`-null
intersections, and on each face `F i` (`μHE[2]`-a.e.) `Ω` matches `{z | ⟪z, ν i⟫ < ⟪p, ν i⟫}`
locally (`‖ν i‖ = 1`), then for any `C¹` `x`-primitive `Φ` of `φ`,
`∫_{WithLp.ofLp '' Ω} φ = ∑ i, (ν i 0) * ∫_{F i} Φ ∂μHE[2]`. -/
theorem setIntegral_polyhedralDomain_coord0_primitive
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (F : ι → Set (EuclideanSpace ℝ (Fin 3))) (ν : ι → EuclideanSpace ℝ (Fin 3))
    (hFm : ∀ i, MeasurableSet (F i)) (hν : ∀ i, ‖ν i‖ = 1)
    (hcov : μHE[2] (frontier Ω \ ⋃ i : ι, F i) = 0)
    (hF_sub : ∀ i, F i ⊆ frontier Ω)
    (hF_disj : Pairwise fun i j ↦ μHE[2] (F i ∩ F j) = 0)
    (hF_half : ∀ i, ∀ᵐ p ∂(μHE[2].restrict (F i)),
      ∃ δ > 0, Ω =ᵐ[volume.restrict (ball p δ)] {z | ⟪z, ν i⟫_ℝ < ⟪p, ν i⟫_ℝ})
    {φ Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)))
    (hderiv : ∀ p : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) = φ (WithLp.ofLp p)) :
    ∫ x in WithLp.ofLp '' Ω, φ x =
      ∑ i : ι, (ν i 0) * ∫ p in F i, Φ (WithLp.ofLp p) ∂μHE[2] := by
  rw [setIntegral_isBoundedLipschitzDomain_coord0_primitive hΩ hΦ hderiv]
  have hPhi_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)) :=
    hΦ.continuous
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hPhi_cont.continuousOn
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    Φ (WithLp.ofLp p) *
      (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p) 0
  have hg_meas : Measurable g :=
    hPhi_cont.measurable.mul
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0).measurable.comp
        TauCeti.measurable_outerNormal)
  have hae_rb : ∀ᵐ p ∂(μHE[2].restrict (frontier Ω)),
      p ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω := by
    rw [ae_restrict_iff' isClosed_frontier.measurableSet]
    have hae : (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) =ᵐ[
        μHE[2]] frontier Ω := by
      simpa [finrank_euclideanSpace_fin] using hΩ.reducedBoundary_ae_eq_frontier
    rw [ae_eq_set] at hae
    have hnull : μHE[2] (frontier Ω \
        TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω) = 0 :=
      hae.2
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp hpfr
    by_contra hnot
    exact hp ⟨hpfr, hnot⟩
  have hg_int_fr : IntegrableOn g (frontier Ω) μHE[2] := by
    have : IsFiniteMeasure ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
      ⟨by
        rw [Measure.restrict_apply_univ, Measure.euclideanHausdorffMeasure_lt_top_iff]
        exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
    refine Integrable.mono' (integrable_const (max M 0)) hg_meas.aestronglyMeasurable ?_
    filter_upwards [hae_rb, ae_restrict_mem isClosed_frontier.measurableSet] with p hprb hpfr
    have hnorm_p :
        ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p‖ = 1 :=
      TauCeti.norm_outerNormal hprb
    have hcomp0 :
        |(TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p) 0| ≤ 1 := by
      have h0 :
          ‖(TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p) 0‖ ≤
            ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p‖ :=
        PiLp.norm_apply_le _ 0
      simpa [Real.norm_eq_abs, hnorm_p] using h0
    have hΦp : ‖Φ (WithLp.ofLp p)‖ ≤ max M 0 :=
      (hM p (frontier_subset_closure hpfr)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Φ (WithLp.ofLp p)| *
          |(TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω p) 0|
        ≤ (max M 0) * 1 := mul_le_mul hΦp hcomp0 (abs_nonneg _) (le_max_right _ _)
      _ = max M 0 := mul_one _
  have hfr_ae : frontier Ω =ᵐ[μHE[2]] ⋃ i : ι, F i := by
    rw [ae_eq_set]
    refine ⟨hcov, measure_mono_null (fun _ hx ↦ False.elim ?_) measure_empty⟩
    rcases Set.mem_iUnion.mp hx.1 with ⟨i, hi⟩
    exact hx.2 (hF_sub i hi)
  rw [setIntegral_congr_set hfr_ae,
    setIntegral_iUnion_ae_finset F hFm hF_disj fun i ↦ hg_int_fr.mono_set (hF_sub i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hae_i_rb : ∀ᵐ p ∂(μHE[2].restrict (F i)),
      p ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω :=
    ae_mono (Measure.restrict_mono (hF_sub i) le_rfl) hae_rb
  have hae_g_i : g =ᵐ[μHE[2].restrict (F i)] fun p ↦ Φ (WithLp.ofLp p) * (ν i 0) := by
    filter_upwards [hae_i_rb, hF_half i] with p hprb ⟨δ, hδ, hae_ball⟩
    dsimp [g]
    rw [outerNormal_eq_of_eventually_eq_halfSpace hΩ hprb (hν i) hδ hae_ball]
  rw [setIntegral_congr_ae (hFm i) ((ae_restrict_iff' (hFm i)).mp hae_g_i), integral_mul_const]
  exact mul_comm _ _

end LipschitzDivergence

/-! ### 2. Uniform Translating-Chart Helper -/

section TranslatingCharts

private lemma lipschitz_coord_add (k : Fin 3) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |(x k + b) - (y k + b)| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, show (x k + b) - (y k + b) = (x - y) k by simp]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private lemma lipschitz_neg_coord_add (k : Fin 3) (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |(b - x k) - (b - y k)| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, show (b - x k) - (b - y k) = -((x - y) k) by rw [PiLp.sub_apply]; ring, abs_neg]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private lemma lipschitz_neg_coord (k : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    |(-x k) - (-y k)| ≤ 1 * ‖x - y‖ := by
  rw [one_mul, show (-x k) - (-y k) = -((x - y) k) by rw [PiLp.sub_apply]; ring, abs_neg]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k

private lemma lipschitz_min {L : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin 3)) :
    |min (f x) (g x) - min (f y) (g y)| ≤ L * ‖x - y‖ := by
  rw [abs_le]
  have hfx := abs_le.mp (hf x y); have hgx := abs_le.mp (hg x y)
  rcases min_cases (f x) (g x) with ⟨hfxm, _⟩ | ⟨hfxm, _⟩ <;>
    rcases min_cases (f y) (g y) with ⟨hfym, _⟩ | ⟨hfym, _⟩ <;>
    rw [hfxm, hfym] <;> constructor <;> linarith

private lemma lipschitz_max {L : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (hg : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin 3)) :
    |max (f x) (g x) - max (f y) (g y)| ≤ L * ‖x - y‖ := by
  rw [abs_le]
  have hfx := abs_le.mp (hf x y); have hgx := abs_le.mp (hg x y)
  rcases max_cases (f x) (g x) with ⟨hfxm, _⟩ | ⟨hfxm, _⟩ <;>
    rcases max_cases (f y) (g y) with ⟨hfym, _⟩ | ⟨hfym, _⟩ <;>
    rw [hfxm, hfym] <;> constructor <;> linarith

private lemma exists_linearIsometryEquiv_map_eq
    (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), Q u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [huv]⟩
  · let w : EuclideanSpace ℝ (Fin 3) := u - v
    have hw0 : w ≠ 0 := sub_ne_zero.mpr huv
    have hwnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0)
    have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    let R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ x - (2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) • w
        map_add' := fun x y ↦ by
          simp only [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun r x ↦ by
          simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
          congr 2; ring }
    have hR_inv : ∀ x, R (R x) = x := fun x ↦ by
      dsimp [R]
      rw [inner_sub_left, real_inner_smul_left, hww]
      have hcoef :
          2 * (⟪x, w⟫_ℝ - 2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
            -(2 * ⟪x, w⟫_ℝ / ‖w‖ ^ 2) := by
        field_simp [hwnorm]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      dsimp [R]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hww, real_inner_comm w x]
      field_simp [hwnorm]; ring
    let Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive R hR_inv
        norm_map' := hR_norm }
    refine ⟨Q, ?_⟩
    change R u = v
    dsimp [R]
    have h2uw : 2 * ⟪u, w⟫_ℝ = ‖w‖ ^ 2 := by
      have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      have hv2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
      rw [← hww]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_comm v u, hu2, hv2]; ring
    rw [h2uw, div_self hwnorm, one_smul, sub_sub_cancel]

/-- **Uniform translating-chart construction**: if `g` is `L`-Lipschitz, vanishes at `z`,
satisfies `g (x + t • u) = g x + c * t` (`‖u‖ = 1`, `c > 0`), and `Ω ∩ ball z R` matches
`{g > 0}`, then there exists a `BoundaryGraphChart 3` matching `Ω` on
`boundaryCylinder 3 r₀ M`. -/
theorem matchesCylinder_of_translating
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (z : EuclideanSpace ℝ (Fin 3))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    {R c L : ℝ} (_hR : 0 < R) (hc : 0 < c) (_hL : 0 ≤ L)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg0 : g z = 0)
    (hglip : ∀ x y, |g x - g y| ≤ L * ‖x - y‖)
    (hgtrans : ∀ x (t : ℝ), g (x + t • u) = g x + c * t)
    (hgΩ : Ω ∩ ball z R = {x | x ∈ ball z R ∧ 0 < g x})
    {r₀ M : ℝ} (_hr₀ : 0 < r₀) (hM : c⁻¹ * L ≤ M) (hrR : (2 * M + 3) * r₀ ≤ R) :
    ∃ C : BoundaryGraphChart 3,
      C.center = z ∧ C.profile 0 = 0 ∧
      (∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖) ∧
      C.MatchesCylinder r₀ M Ω := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := @euclideanSplitJoin 3 0 1
  have he₂ : ‖e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e₂) zero_le_one,
      norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    simp
  obtain ⟨Q, hQu⟩ := exists_linearIsometryEquiv_map_eq u e₂ hu he₂
  have hQsymm : Q.symm e₂ = u := Q.symm_apply_eq.mpr hQu.symm
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y' ↦ -(c⁻¹) * g (z + Q.symm (@euclideanSplitJoin 3 y' 0))
  let C : BoundaryGraphChart 3 := { center := z, rotation := Q, profile := ψ }
  have hsplit0 : (@euclideanSplitJoin 3 (0 : EuclideanSpace ℝ (Fin 2)) 0 :
      EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i; simp [euclideanSplitJoin_apply]
  have hψ0 : C.profile 0 = 0 := by
    simp [C, ψ, hsplit0, hg0]
  have hψlip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := by
    intro a b
    dsimp [C, ψ]
    rw [show -(c⁻¹) * g (z + Q.symm (@euclideanSplitJoin 3 a 0)) -
        (-(c⁻¹) * g (z + Q.symm (@euclideanSplitJoin 3 b 0))) =
        c⁻¹ * (g (z + Q.symm (@euclideanSplitJoin 3 b 0)) -
          g (z + Q.symm (@euclideanSplitJoin 3 a 0))) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hc)]
    have hnorm : ‖(z + Q.symm (@euclideanSplitJoin 3 b 0)) -
        (z + Q.symm (@euclideanSplitJoin 3 a 0))‖ = ‖a - b‖ := by
      have hdiff : (z + Q.symm (@euclideanSplitJoin 3 b 0)) -
          (z + Q.symm (@euclideanSplitJoin 3 a 0)) =
          Q.symm (@euclideanSplitJoin 3 (b - a) 0) := by
        rw [add_sub_add_left_eq_sub, ← map_sub]
        congr 1; ext i; fin_cases i <;> simp [euclideanSplitJoin_apply]
      rw [hdiff, Q.symm.norm_map]
      have hdist := (@isometry_euclideanSplitJoin_zero 3).dist_eq (b - a) 0
      simp only [hsplit0, dist_zero_right] at hdist
      rw [hdist, norm_sub_rev]
    calc c⁻¹ * |g (z + Q.symm (@euclideanSplitJoin 3 b 0)) -
            g (z + Q.symm (@euclideanSplitJoin 3 a 0))|
        ≤ c⁻¹ * (L * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left (hnorm ▸ hglip _ _) (inv_pos.mpr hc).le
      _ = (c⁻¹ * L) * ‖a - b‖ := by ring
      _ ≤ M * ‖a - b‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  refine ⟨C, rfl, hψ0, hψlip, ?_⟩
  have hg_from : ∀ y : EuclideanSpace ℝ (Fin 3),
      g (C.fromCoord y) = c * (verticalCoord y - C.profile (tangentialCoord y)) := by
    intro y
    have hy_split :
        y = @euclideanSplitJoin 3 (tangentialCoord y) 0 + (verticalCoord y) • e₂ := by
      ext i; fin_cases i <;>
        simp [e₂, euclideanSplitJoin_apply, tangentialCoord_apply]
    have hfrom : C.fromCoord y =
        (z + Q.symm (@euclideanSplitJoin 3 (tangentialCoord y) 0)) +
          (verticalCoord y) • u := by
      rw [BoundaryGraphChart.fromCoord_apply]
      conv_lhs => rw [hy_split]
      rw [map_add, map_smul, hQsymm]; abel
    rw [hfrom, hgtrans]
    dsimp [C, ψ]
    have hcne : c ≠ 0 := hc.ne'
    field_simp [hcne]; ring
  have hball_of_cyl : ∀ y ∈ boundaryCylinder 3 r₀ M, C.fromCoord y ∈ ball z R := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    rw [mem_ball, BoundaryGraphChart.fromCoord_apply]
    dsimp [C]
    rw [dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]
    have hy_split :
        y = @euclideanSplitJoin 3 (tangentialCoord y) 0 + (verticalCoord y) • e₂ := by
      ext i; fin_cases i <;>
        simp [e₂, euclideanSplitJoin_apply, tangentialCoord_apply]
    have hny : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      conv_lhs => rw [hy_split]
      refine (norm_add_le _ _).trans ?_
      have hn1 : ‖@euclideanSplitJoin 3 (tangentialCoord y) 0‖ = ‖tangentialCoord y‖ := by
        simpa [hsplit0, dist_eq_norm] using
          isometry_euclideanSplitJoin_zero.dist_eq (tangentialCoord y) 0
      rw [hn1, norm_smul, he₂, mul_one, Real.norm_eq_abs]
    calc ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := hny
      _ < r₀ + (2 * M + 2) * r₀ := add_lt_add hty hvy
      _ = (2 * M + 3) * r₀ := by ring
      _ ≤ R := hrR
  have hg_pos_iff : ∀ y ∈ boundaryCylinder 3 r₀ M,
      C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y := by
    intro y hy
    have hmemB := hball_of_cyl y hy
    have h1 : C.fromCoord y ∈ Ω ↔ C.fromCoord y ∈ Ω ∩ ball z R :=
      ⟨fun h ↦ ⟨h, hmemB⟩, fun h ↦ h.1⟩
    rw [h1, hgΩ, mem_ofPred_eq, hg_from]
    exact ⟨fun h ↦ sub_pos.mp ((mul_pos_iff_of_pos_left hc).mp h.2),
      fun h ↦ ⟨hmemB, mul_pos hc (sub_pos.mpr h)⟩⟩
  have hfr_eq : frontier Ω ∩ ball z R = {x | x ∈ ball z R ∧ g x = 0} := by
    have hg_cont : Continuous g :=
      Metric.continuous_iff.mpr fun x ε hε ↦ by
        refine ⟨ε / (L + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
        rw [Real.dist_eq]
        calc |g y - g x| ≤ L * ‖y - x‖ := hglip y x
          _ ≤ (L + 1) * dist y x := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
    ext x
    constructor
    · rintro ⟨hxfr, hxB⟩
      refine ⟨hxB, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hopen : IsOpen (ball z R ∩ {w | g w < 0}) :=
          isOpen_ball.inter (isOpen_lt hg_cont continuous_const)
        have hdisj : Disjoint (ball z R ∩ {w | g w < 0}) Ω := by
          rw [Set.disjoint_left]
          intro w hw hwΩ
          have hmem : w ∈ Ω ∩ ball z R := ⟨hwΩ, hw.1⟩
          rw [hgΩ] at hmem
          linarith [(show g w < 0 from hw.2), (show 0 < g w from hmem.2)]
        have hnotcl : x ∉ closure Ω := by
          rw [_root_.mem_closure_iff]
          push Not
          exact ⟨ball z R ∩ {w | g w < 0}, hopen, ⟨hxB, hlt⟩, by
            rw [Set.inter_comm, ← Set.disjoint_iff_inter_eq_empty]; exact hdisj.symm⟩
        exact hnotcl (frontier_subset_closure hxfr)
      · have hsub : ball z R ∩ {w | 0 < g w} ⊆ Ω := fun w hw ↦
          (hgΩ.symm ▸ ⟨hw.1, hw.2⟩ : w ∈ Ω ∩ ball z R).1
        have hopen : IsOpen (ball z R ∩ {w | 0 < g w}) :=
          isOpen_ball.inter (isOpen_lt continuous_const hg_cont)
        have hxint : x ∈ interior Ω :=
          mem_interior.mpr ⟨_, hsub, hopen, ⟨hxB, hgt⟩⟩
        exact hxfr.2 hxint
    · rintro ⟨hxB, hgx⟩
      refine ⟨?_, hxB⟩
      have hcl1 : x ∈ closure Ω := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_ball.mem_nhds hxB |> Metric.mem_nhds_iff.mp
        let t := min (ε / 2) (δ / 2)
        have ht : 0 < t := lt_min (half_pos hε) (half_pos hδ)
        refine ⟨x + t • u, ?_, ?_⟩
        · have hmemB : x + t • u ∈ ball z R := by
            apply hδB
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
              Real.norm_of_nonneg ht.le]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
          have hgt : 0 < g (x + t • u) := by
            rw [hgtrans, hgx, zero_add]; exact mul_pos hc ht
          exact (hgΩ.symm ▸ ⟨hmemB, hgt⟩ : x + t • u ∈ Ω ∩ ball z R).1
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one,
            Real.norm_of_nonneg ht.le]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hcl2 : x ∈ closure Ωᶜ := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_ball.mem_nhds hxB |> Metric.mem_nhds_iff.mp
        let t := min (ε / 2) (δ / 2)
        have ht : 0 < t := lt_min (half_pos hε) (half_pos hδ)
        refine ⟨x + (-t) • u, ?_, ?_⟩
        · intro hmemΩ
          have hmemB : x + (-t) • u ∈ ball z R := by
            apply hδB
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
              Real.norm_of_nonpos (neg_nonpos.mpr ht.le), neg_neg]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
          have hpos : 0 < g (x + (-t) • u) :=
            (hgΩ.subset ⟨hmemΩ, hmemB⟩).2
          rw [hgtrans, hgx, zero_add] at hpos
          linarith [mul_pos hc ht]
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one,
            Real.norm_eq_abs, abs_neg, abs_of_pos ht]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      refine ⟨hcl1, fun hxint ↦ ?_⟩
      obtain ⟨w, hwint, hwΩc⟩ := _root_.mem_closure_iff.mp hcl2 (interior Ω) isOpen_interior hxint
      exact hwΩc (interior_subset hwint)
  have hg_zero_iff : ∀ y ∈ boundaryCylinder 3 r₀ M,
      C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = C.profile (tangentialCoord y) := by
    intro y hy
    have hmemB := hball_of_cyl y hy
    have h1 : C.fromCoord y ∈ frontier Ω ↔ C.fromCoord y ∈ frontier Ω ∩ ball z R :=
      ⟨fun h ↦ ⟨h, hmemB⟩, fun h ↦ h.1⟩
    rw [h1, hfr_eq, mem_ofPred_eq, hg_from, mul_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ sub_eq_zero.mp (h.resolve_left hc.ne'),
      fun h ↦ ⟨hmemB, Or.inr (sub_eq_zero.mpr h)⟩⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, mem_ofPred_eq]
    exact ⟨fun ⟨hΩ, hy⟩ ↦ ⟨hy, (hg_pos_iff y hy).mp hΩ⟩,
      fun ⟨hy, hlt⟩ ↦ ⟨(hg_pos_iff y hy).mpr hlt, hy⟩⟩
  · simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord, mem_ofPred_eq]
    exact ⟨fun ⟨hfr, hy⟩ ↦ ⟨hy, (hg_zero_iff y hy).mp hfr⟩,
      fun ⟨hy, heq⟩ ↦ ⟨(hg_zero_iff y hy).mpr heq, hy⟩⟩

end TranslatingCharts

/-! ### 3. Un-Decomposed Nonconvex 3D L-Prism (`lPrismDomain`) -/

section LPrismDomain

/-- Un-decomposed open nonconvex 3D L-shaped prism in `EuclideanSpace ℝ (Fin 3)`:
`(-1/2, 1/2)^3 ∩ {x | x 0 < 0 ∨ x 1 < 0}`. -/
def lPrismDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -1 / 2 < x 0 ∧ x 0 < 1 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 ∧
    -1 / 2 < x 2 ∧ x 2 < 1 / 2 ∧ (x 0 < 0 ∨ x 1 < 0)}

@[grind =]
theorem mem_lPrismDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lPrismDomain ↔ -1 / 2 < x 0 ∧ x 0 < 1 / 2 ∧ -1 / 2 < x 1 ∧ x 1 < 1 / 2 ∧
      -1 / 2 < x 2 ∧ x 2 < 1 / 2 ∧ (x 0 < 0 ∨ x 1 < 0) := Iff.rfl

theorem isOpen_lPrismDomain : IsOpen lPrismDomain := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  refine (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt continuous_const (hc 1)).inter
    ((isOpen_lt (hc 1) continuous_const).inter
    ((isOpen_lt continuous_const (hc 2)).inter
    ((isOpen_lt (hc 2) continuous_const).inter
    ((isOpen_lt (hc 0) continuous_const).union (isOpen_lt (hc 1) continuous_const)))))))

theorem isBounded_lPrismDomain : Bornology.IsBounded lPrismDomain := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun p hp ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg p) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, _⟩ := mem_lPrismDomain_iff.mp hp
  nlinarith

theorem lPrismDomain_subset_refCube :
    WithLp.ofLp '' lPrismDomain ⊆
      {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1) 1} := by
  rintro _ ⟨p, hp, rfl⟩ k
  obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, _⟩ := mem_lPrismDomain_iff.mp hp
  fin_cases k <;> dsimp <;> constructor <;> linarith

theorem not_convex_lPrismDomain : ¬ Convex ℝ lPrismDomain := by
  intro hconv
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 4, 1 / 4, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, -1 / 4, 0]
  have hp1 : p₁ ∈ lPrismDomain := mem_lPrismDomain_iff.mpr (by norm_num [p₁])
  have hp2 : p₂ ∈ lPrismDomain := mem_lPrismDomain_iff.mpr (by norm_num [p₂])
  have hmid := hconv hp1 hp2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, h0 | h1⟩ := mem_lPrismDomain_iff.mp hmid
  · norm_num [p₁, p₂] at h0
  · norm_num [p₁, p₂] at h1

theorem volume_lPrismDomain_pos : 0 < volume.real (WithLp.ofLp '' lPrismDomain) := by
  let B₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun k : Fin 3 ↦
    if k = 0 then Set.Ioo (-1 / 2 : ℝ) 0 else Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hB₀_sub : B₀ ⊆ WithLp.ofLp '' lPrismDomain := fun x hx ↦ by
    rw [Set.mem_univ_pi] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
    exact ⟨WithLp.toLp 2 x, mem_lPrismDomain_iff.mpr
      ⟨h0.1, by linarith [h0.2], h1.1, h1.2, h2.1, h2.2, Or.inl h0.2⟩, rfl⟩
  have hB₀_pos : 0 < volume B₀ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_three]
    simp [Real.volume_Ioo]; norm_num
  have hsub_pi : {x : Fin 3 → ℝ | ∀ k : Fin 3, x k ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := Set.ext fun _ ↦ Set.mem_univ_pi.symm
  have hlt_top : volume (WithLp.ofLp '' lPrismDomain) < ⊤ :=
    (measure_mono lPrismDomain_subset_refCube).trans_lt
      (hsub_pi ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top)
  exact ENNReal.toReal_pos (hB₀_pos.trans_le (measure_mono hB₀_sub)).ne' hlt_top.ne

private def lPrismClosure : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | -1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ -1 / 2 ≤ x 1 ∧ x 1 ≤ 1 / 2 ∧
    -1 / 2 ≤ x 2 ∧ x 2 ≤ 1 / 2 ∧ (x 0 ≤ 0 ∨ x 1 ≤ 0)}

private lemma isClosed_lPrismClosure : IsClosed lPrismClosure := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  refine (isClosed_le continuous_const (hc 0)).inter
    ((isClosed_le (hc 0) continuous_const).inter
    ((isClosed_le continuous_const (hc 1)).inter
    ((isClosed_le (hc 1) continuous_const).inter
    ((isClosed_le continuous_const (hc 2)).inter
    ((isClosed_le (hc 2) continuous_const).inter
    ((isClosed_le (hc 0) continuous_const).union (isClosed_le (hc 1) continuous_const)))))))

private lemma closure_lPrismDomain_eq : closure lPrismDomain = lPrismClosure := by
  refine Subset.antisymm (isClosed_lPrismClosure.closure_subset_iff.mpr fun x hx ↦ ?_) ?_
  · obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := mem_lPrismDomain_iff.mp hx
    exact ⟨h0l.le, h0r.le, h1l.le, h1r.le, h2l.le, h2r.le, h01.elim (fun h ↦ Or.inl h.le)
      (fun h ↦ Or.inr h.le)⟩
  · intro z hz
    let s : Fin 3 → ℝ := fun k ↦
      if k = 0 then (if z 0 ≤ -1 / 4 then 1 else -1)
      else if k = 1 then (if z 1 ≤ -1 / 4 then 1 else -1)
      else (if z 2 ≤ 0 then 1 else -1)
    let sv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 s
    have hsv : ‖sv‖ = Real.sqrt 3 := by
      have hsq : ‖sv‖ ^ 2 = 3 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hs0 : (s 0) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hs1 : (s 1) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hs2 : (s 2) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
        simp only [sv, Real.norm_eq_abs, sq_abs]
        linarith
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq, Real.sq_sqrt (by norm_num)]
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (1 / 16 : ℝ) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨z + t • sv, ?_, ?_⟩
    · obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := hz
      rw [mem_lPrismDomain_iff]
      have h0 : -1 / 2 < (z + t • sv) 0 ∧ (z + t • sv) 0 < 1 / 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, s, ↓reduceIte]
        split_ifs <;> constructor <;> linarith
      have h1 : -1 / 2 < (z + t • sv) 1 ∧ (z + t • sv) 1 < 1 / 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, s, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> constructor <;> linarith
      have h2 : -1 / 2 < (z + t • sv) 2 ∧ (z + t • sv) 2 < 1 / 2 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, s, Fin.reduceEq, ↓reduceIte]
        split_ifs <;> constructor <;> linarith
      have hc : (z + t • sv) 0 < 0 ∨ (z + t • sv) 1 < 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sv, s, Fin.reduceEq, ↓reduceIte]
        split_ifs with h0c h1c
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
        · exact h01.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
      exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hc⟩
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hsv,
        Real.norm_of_nonneg ht_pos.le]
      have hs3 : Real.sqrt 3 < 2 := by
        rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      calc t * Real.sqrt 3 ≤ (ε / 4) * Real.sqrt 3 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
        _ < (ε / 4) * 2 := mul_lt_mul_of_pos_left hs3 (by positivity)
        _ < ε := by linarith

/-- The 8 actual exterior planar faces of `lPrismDomain` (no internal wall at `x₀ = 0`). -/
def lPrismFace (i : Fin 8) : Set (EuclideanSpace ℝ (Fin 3)) :=
  match i with
  | 0 => {p | p 0 = -1 / 2 ∧ -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 1 => {p | p 0 = 1 / 2 ∧ -1 / 2 ≤ p 1 ∧ p 1 ≤ 0 ∧ -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 2 => {p | p 1 = -1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 3 => {p | p 1 = 1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 0 ∧ -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 4 => {p | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧ -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 5 => {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧ -1 / 2 ≤ p 2 ∧ p 2 ≤ 1 / 2}
  | 6 => {p | p 2 = -1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧ (p 0 ≤ 0 ∨ p 1 ≤ 0)}
  | 7 => {p | p 2 = 1 / 2 ∧ -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧
      -1 / 2 ≤ p 1 ∧ p 1 ≤ 1 / 2 ∧ (p 0 ≤ 0 ∨ p 1 ≤ 0)}

/-- Exterior unit outer normals for the 8 faces of `lPrismDomain`. -/
def lPrismNormal (i : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  match i with
  | 0 => -EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 0 1
  | 2 => -EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 1 1
  | 4 => EuclideanSpace.single 0 1
  | 5 => EuclideanSpace.single 1 1
  | 6 => -EuclideanSpace.single 2 1
  | 7 => EuclideanSpace.single 2 1

theorem norm_lPrismNormal (i : Fin 8) : ‖lPrismNormal i‖ = 1 := by
  fin_cases i <;> simp [lPrismNormal, PiLp.norm_single]

theorem measurableSet_lPrismFace (i : Fin 8) : MeasurableSet (lPrismFace i) := by
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  have hisc : ∀ k : Fin 3, ∀ c : ℝ,
      IsClosed {x : EuclideanSpace ℝ (Fin 3) | x k = c} := fun k c ↦
    isClosed_eq (hc k) continuous_const
  fin_cases i <;> dsimp [lPrismFace] <;> first
    | exact ((hisc _ _).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le continuous_const (hc _)).inter
        (isClosed_le (hc _) continuous_const))))).measurableSet
    | exact ((hisc _ _).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le continuous_const (hc _)).inter
        ((isClosed_le (hc _) continuous_const).inter
        ((isClosed_le (hc 0) continuous_const).union
          (isClosed_le (hc 1) continuous_const))))))).measurableSet

theorem frontier_lPrismDomain_eq_iUnion_lPrismFace :
    frontier lPrismDomain = ⋃ i : Fin 8, lPrismFace i := by
  rw [frontier, closure_lPrismDomain_eq, isOpen_lPrismDomain.interior_eq]
  ext p
  simp only [mem_sdiff, mem_lPrismDomain_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩, hnot⟩
    by_cases h0e : p 0 = -1 / 2
    · exact ⟨0, h0e, h1l, h1r, h2l, h2r⟩
    by_cases h0f : p 0 = 1 / 2
    · have hp1 : p 1 ≤ 0 := h01.elim (fun h ↦ by linarith) id
      exact ⟨1, h0f, h1l, hp1, h2l, h2r⟩
    by_cases h1e : p 1 = -1 / 2
    · exact ⟨2, h1e, h0l, h0r, h2l, h2r⟩
    by_cases h1f : p 1 = 1 / 2
    · have hp0 : p 0 ≤ 0 := h01.elim id (fun h ↦ by linarith)
      exact ⟨3, h1f, h0l, hp0, h2l, h2r⟩
    by_cases h2e : p 2 = -1 / 2
    · exact ⟨6, h2e, h0l, h0r, h1l, h1r, h01⟩
    by_cases h2f : p 2 = 1 / 2
    · exact ⟨7, h2f, h0l, h0r, h1l, h1r, h01⟩
    have h0s : -1 / 2 < p 0 ∧ p 0 < 1 / 2 := ⟨lt_of_le_of_ne h0l (Ne.symm h0e),
      lt_of_le_of_ne h0r h0f⟩
    have h1s : -1 / 2 < p 1 ∧ p 1 < 1 / 2 := ⟨lt_of_le_of_ne h1l (Ne.symm h1e),
      lt_of_le_of_ne h1r h1f⟩
    have h2s : -1 / 2 < p 2 ∧ p 2 < 1 / 2 := ⟨lt_of_le_of_ne h2l (Ne.symm h2e),
      lt_of_le_of_ne h2r h2f⟩
    have hge : 0 ≤ p 0 ∧ 0 ≤ p 1 := by
      by_contra hlt
      apply hnot
      refine ⟨h0s.1, h0s.2, h1s.1, h1s.2, h2s.1, h2s.2, ?_⟩
      by_contra hneg; push Not at hneg; exact hlt ⟨hneg.1, hneg.2⟩
    rcases h01 with hle0 | hle1
    · exact ⟨4, le_antisymm hle0 hge.1, hge.2, h1r, h2l, h2r⟩
    · exact ⟨5, le_antisymm hle1 hge.2, hge.1, h0r, h2l, h2r⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> dsimp [lPrismFace] at hi
    · exact ⟨⟨hi.1.symm.le, by linarith [hi.1], hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2,
        Or.inl (by linarith [hi.1])⟩, fun h ↦ by linarith [h.1, hi.1]⟩
    · exact ⟨⟨by linarith [hi.1], hi.1.le, hi.2.1, by linarith [hi.2.2.1], hi.2.2.2.1,
        hi.2.2.2.2, Or.inr hi.2.2.1⟩, fun h ↦ by linarith [h.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.1.symm.le, by linarith [hi.1], hi.2.2.2.1, hi.2.2.2.2,
        Or.inr (by linarith [hi.1])⟩, fun h ↦ by linarith [h.2.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, by linarith [hi.2.2.1], by linarith [hi.1], hi.1.le, hi.2.2.2.1,
        hi.2.2.2.2, Or.inl hi.2.2.1⟩, fun h ↦ by linarith [h.2.2.2.1, hi.1]⟩
    · exact ⟨⟨by linarith [hi.1], by linarith [hi.1], by linarith [hi.2.1], hi.2.2.1,
        hi.2.2.2.1, hi.2.2.2.2, Or.inl hi.1.le⟩, fun h ↦ by
        rcases h.2.2.2.2.2.2 with h0 | h1 <;> linarith [hi.1, hi.2.1]⟩
    · exact ⟨⟨by linarith [hi.2.1], hi.2.2.1, by linarith [hi.1], by linarith [hi.1],
        hi.2.2.2.1, hi.2.2.2.2, Or.inr hi.1.le⟩, fun h ↦ by
        rcases h.2.2.2.2.2.2 with h0 | h1 <;> linarith [hi.1, hi.2.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.1.symm.le, by linarith [hi.1],
        hi.2.2.2.2.2⟩, fun h ↦ by linarith [h.2.2.2.2.1, hi.1]⟩
    · exact ⟨⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, by linarith [hi.1], hi.1.le,
        hi.2.2.2.2.2⟩, fun h ↦ by linarith [h.2.2.2.2.2.1, hi.1]⟩

/-- The un-decomposed nonconvex 3D L-prism `lPrismDomain` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_lPrismDomain : IsBoundedLipschitzDomain lPrismDomain := by
  rw [isBoundedLipschitzDomain_iff]
  let M : ℝ := Real.sqrt 3 + 1
  let r₀ : ℝ := (1 / 16 : ℝ) / (2 * M + 4)
  have hM_pos : 0 < M := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨isBounded_lPrismDomain, r₀, M, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨by omega, hr₀_pos, hM_pos, isOpen_lPrismDomain, ?_⟩
  intro z hz
  have hz_cl : z ∈ lPrismClosure :=
    closure_lPrismDomain_eq ▸ frontier_subset_closure hz
  have hz_nmem : z ∉ lPrismDomain := by
    intro hmem; exact hz.2 (isOpen_lPrismDomain.interior_eq.symm ▸ hmem)
  let s : Fin 3 → ℝ := fun k ↦
    if k = 0 then (if z 0 ≤ -1 / 4 then 1 else -1)
    else if k = 1 then (if z 1 ≤ -1 / 4 then 1 else -1)
    else (if z 2 ≤ 0 then 1 else -1)
  let u : EuclideanSpace ℝ (Fin 3) := (Real.sqrt 3)⁻¹ • WithLp.toLp 2 s
  have hu : ‖u‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 s‖ ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hs0 : (s 0) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hs1 : (s 1) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hs2 : (s 2) ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    have hnorm : ‖WithLp.toLp 2 s‖ = Real.sqrt 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), hsq, Real.sq_sqrt (by norm_num)]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).le,
      hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  let b0 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 0 ≤ -1 / 4 then fun x ↦ x 0 + 1 / 2 else fun x ↦ 1 / 2 - x 0
  let b1 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 1 ≤ -1 / 4 then fun x ↦ x 1 + 1 / 2 else fun x ↦ 1 / 2 - x 1
  let b2 : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 2 ≤ 0 then fun x ↦ x 2 + 1 / 2 else fun x ↦ 1 / 2 - x 2
  let bcut : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ max (-x 0) (-x 1)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    if z 0 ≤ -1 / 4 ∨ z 1 ≤ -1 / 4 then fun x ↦ min (b0 x) (min (b1 x) (b2 x))
    else fun x ↦ min (b0 x) (min (b1 x) (min (b2 x) (bcut x)))
  have hc_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hb0_lip : ∀ x y, |b0 x - b0 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b0]; split_ifs
    · exact lipschitz_coord_add 0 (1 / 2)
    · exact lipschitz_neg_coord_add 0 (1 / 2)
  have hb1_lip : ∀ x y, |b1 x - b1 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b1]; split_ifs
    · exact lipschitz_coord_add 1 (1 / 2)
    · exact lipschitz_neg_coord_add 1 (1 / 2)
  have hb2_lip : ∀ x y, |b2 x - b2 y| ≤ 1 * ‖x - y‖ := by
    dsimp [b2]; split_ifs
    · exact lipschitz_coord_add 2 (1 / 2)
    · exact lipschitz_neg_coord_add 2 (1 / 2)
  have hbcut_lip : ∀ x y, |bcut x - bcut y| ≤ 1 * ‖x - y‖ := fun x y ↦
    lipschitz_max (lipschitz_neg_coord 0) (lipschitz_neg_coord 1) x y
  have hglip : ∀ x y, |g x - g y| ≤ 1 * ‖x - y‖ := by
    intro x y; dsimp [g]; split_ifs
    · exact lipschitz_min hb0_lip (lipschitz_min hb1_lip hb2_lip) x y
    · exact lipschitz_min hb0_lip (lipschitz_min hb1_lip (lipschitz_min hb2_lip hbcut_lip)) x y
  have hb0_tr : ∀ x (t : ℝ), b0 (x + t • u) = b0 x + (Real.sqrt 3)⁻¹ * t := fun x t ↦ by
    dsimp [b0, u, s]
    split_ifs <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hb1_tr : ∀ x (t : ℝ), b1 (x + t • u) = b1 x + (Real.sqrt 3)⁻¹ * t := fun x t ↦ by
    dsimp [b1, u, s]
    split_ifs <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hb2_tr : ∀ x (t : ℝ), b2 (x + t • u) = b2 x + (Real.sqrt 3)⁻¹ * t := fun x t ↦ by
    dsimp [b2, u, s]
    split_ifs <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hgtrans : ∀ x (t : ℝ), g (x + t • u) = g x + (Real.sqrt 3)⁻¹ * t := by
    intro x t; dsimp [g]; split_ifs with h01
    · simp_rw [hb0_tr, hb1_tr, hb2_tr, min_add_add_right]
    · have h01' := not_or.mp h01
      have hcut_tr : bcut (x + t • u) = bcut x + (Real.sqrt 3)⁻¹ * t := by
        have hs0 : u 0 = -(Real.sqrt 3)⁻¹ := by
          dsimp [u, s]; split_ifs with h <;> [exact absurd h h01'.1; simp]
        have hs1 : u 1 = -(Real.sqrt 3)⁻¹ := by
          dsimp [u, s]; split_ifs with h <;> [exact absurd h h01'.2; simp]
        simp only [bcut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, hs1]
        rw [show -(x 0 + t * -(Real.sqrt 3)⁻¹) = -x 0 + (Real.sqrt 3)⁻¹ * t by ring,
          show -(x 1 + t * -(Real.sqrt 3)⁻¹) = -x 1 + (Real.sqrt 3)⁻¹ * t by ring,
          max_add_add_right]
      simp_rw [hb0_tr, hb1_tr, hb2_tr, hcut_tr, min_add_add_right]
  have hgz : g z = 0 := by
    obtain ⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩ := hz_cl
    rw [mem_lPrismDomain_iff] at hz_nmem
    have hb0_ge : 0 ≤ b0 z := by dsimp [b0]; split_ifs <;> linarith
    have hb1_ge : 0 ≤ b1 z := by dsimp [b1]; split_ifs <;> linarith
    have hb2_ge : 0 ≤ b2 z := by dsimp [b2]; split_ifs <;> linarith
    have hgt : 0 ≤ g z := by
      dsimp [g]
      split_ifs
      · exact le_min hb0_ge (le_min hb1_ge hb2_ge)
      · have hcut_ge : 0 ≤ bcut z := by
          dsimp [bcut]; exact le_max_iff.mpr (h01.elim (fun h ↦ Or.inl (by linarith))
            (fun h ↦ Or.inr (by linarith)))
        exact le_min hb0_ge (le_min hb1_ge (le_min hb2_ge hcut_ge))
    have hle : g z ≤ 0 := by
      by_contra hpos; push Not at hpos
      apply hz_nmem
      have hb0p : 0 < b0 z := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos <;> exact hpos.1
      have hb1p : 0 < b1 z := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos <;> exact hpos.2.1
      have hb2p : 0 < b2 z := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos
        · exact hpos.2.2
        · exact hpos.2.2.1
      have h0s : -1 / 2 < z 0 ∧ z 0 < 1 / 2 := by
        dsimp [b0] at hb0p; split_ifs at hb0p <;> constructor <;> linarith
      have h1s : -1 / 2 < z 1 ∧ z 1 < 1 / 2 := by
        dsimp [b1] at hb1p; split_ifs at hb1p <;> constructor <;> linarith
      have h2s : -1 / 2 < z 2 ∧ z 2 < 1 / 2 := by
        dsimp [b2] at hb2p; split_ifs at hb2p <;> constructor <;> linarith
      have h01' : z 0 < 0 ∨ z 1 < 0 := by
        dsimp [g, bcut] at hpos; split_ifs at hpos with hcut01
        · exact hcut01.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
        · simp only [lt_min_iff, lt_max_iff] at hpos
          exact hpos.2.2.2.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
      exact ⟨h0s.1, h0s.2, h1s.1, h1s.2, h2s.1, h2s.2, h01'⟩
    exact le_antisymm hle hgt
  have hgΩ : lPrismDomain ∩ ball z (1 / 16) = {x | x ∈ ball z (1 / 16) ∧ 0 < g x} := by
    ext x
    simp only [mem_inter_iff, mem_ball, dist_eq_norm, mem_ofPred_eq, mem_lPrismDomain_iff]
    constructor
    · rintro ⟨⟨h0l, h0r, h1l, h1r, h2l, h2r, h01⟩, hdist⟩
      refine ⟨hdist, ?_⟩
      have hb0_pos : 0 < b0 x := by dsimp [b0]; split_ifs <;> linarith
      have hb1_pos : 0 < b1 x := by dsimp [b1]; split_ifs <;> linarith
      have hb2_pos : 0 < b2 x := by dsimp [b2]; split_ifs <;> linarith
      dsimp [g]
      split_ifs
      · exact lt_min hb0_pos (lt_min hb1_pos hb2_pos)
      · have hcut_pos : 0 < bcut x := by
          dsimp [bcut]; exact lt_max_iff.mpr (h01.elim (fun h ↦ Or.inl (by linarith))
            (fun h ↦ Or.inr (by linarith)))
        exact lt_min hb0_pos (lt_min hb1_pos (lt_min hb2_pos hcut_pos))
    · rintro ⟨hdist, hpos⟩
      refine ⟨?_, hdist⟩
      have hn0 : |x 0 - z 0| < 1 / 16 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 0) hdist
      have hn1 : |x 1 - z 1| < 1 / 16 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 1) hdist
      have hn2 : |x 2 - z 2| < 1 / 16 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) 2) hdist
      rw [abs_lt] at hn0 hn1 hn2
      have hb0p : 0 < b0 x := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos <;> exact hpos.1
      have hb1p : 0 < b1 x := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos <;> exact hpos.2.1
      have hb2p : 0 < b2 x := by
        dsimp [g] at hpos; split_ifs at hpos <;> simp only [lt_min_iff] at hpos
        · exact hpos.2.2
        · exact hpos.2.2.1
      have h0s : -1 / 2 < x 0 ∧ x 0 < 1 / 2 := by
        dsimp [b0] at hb0p; split_ifs at hb0p <;> constructor <;> linarith
      have h1s : -1 / 2 < x 1 ∧ x 1 < 1 / 2 := by
        dsimp [b1] at hb1p; split_ifs at hb1p <;> constructor <;> linarith
      have h2s : -1 / 2 < x 2 ∧ x 2 < 1 / 2 := by
        dsimp [b2] at hb2p; split_ifs at hb2p <;> constructor <;> linarith
      have h01' : x 0 < 0 ∨ x 1 < 0 := by
        dsimp [g, bcut] at hpos; split_ifs at hpos with hcut01
        · exact hcut01.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
        · simp only [lt_min_iff, lt_max_iff] at hpos
          exact hpos.2.2.2.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
      exact ⟨h0s.1, h0s.2, h1s.1, h1s.2, h2s.1, h2s.2, h01'⟩
  have hM_le : (Real.sqrt 3)⁻¹⁻¹ * 1 ≤ M := by
    rw [inv_inv, mul_one]; dsimp [M]; linarith
  have hrR : (2 * M + 3) * r₀ ≤ 1 / 16 := by
    dsimp [r₀]
    have hpos24 : (0 : ℝ) < 2 * M + 4 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos24]
    linarith
  exact matchesCylinder_of_translating z hu (by norm_num) hc_pos zero_le_one g hgz
    hglip hgtrans hgΩ hr₀_pos hM_le hrR

private def lPrismFaceCoord : Fin 8 → Fin 3
  | 0 | 1 | 4 => 0
  | 2 | 3 | 5 => 1
  | 6 | 7 => 2

private def lPrismFaceVal : Fin 8 → ℝ
  | 0 | 2 | 6 => -1 / 2
  | 1 | 3 | 7 => 1 / 2
  | 4 | 5 => 0

private lemma mem_lPrismFace_coord {i : Fin 8} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ lPrismFace i) : p (lPrismFaceCoord i) = lPrismFaceVal i := by
  fin_cases i <;> exact hp.1

private lemma lPrismNormal_eq_single_or_neg (i : Fin 8) :
    lPrismNormal i = EuclideanSpace.single (lPrismFaceCoord i) 1 ∨
      lPrismNormal i = -EuclideanSpace.single (lPrismFaceCoord i) 1 := by
  fin_cases i <;> simp [lPrismNormal, lPrismFaceCoord]

private lemma lPrism_inter_hyperplane_null {i : Fin 8} {k : Fin 3}
    (hk : k ≠ lPrismFaceCoord i) (c₀ : ℝ) :
    μHE[2] (lPrismFace i ∩ {p : EuclideanSpace ℝ (Fin 3) | p k = c₀}) = 0 := by
  have he : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [PiLp.norm_single]
  have hne1 : lPrismNormal i ≠ EuclideanSpace.single k 1 := fun h ↦ by
    rcases lPrismNormal_eq_single_or_neg i with hpos | hneg
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hpos.symm.trans h)
      simp [hk.symm] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hneg.symm.trans h)
      simp [hk.symm] at this
  have hne2 : lPrismNormal i ≠ -EuclideanSpace.single k 1 := fun h ↦ by
    rcases lPrismNormal_eq_single_or_neg i with hpos | hneg
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hpos.symm.trans h)
      simp [hk.symm] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) (hneg.symm.trans h)
      simp [hk.symm] at this
  have hplane : ∃ c₁ : ℝ, lPrismFace i ⊆
      {p : EuclideanSpace ℝ (Fin 3) | ⟪p, lPrismNormal i⟫_ℝ = c₁} := by
    fin_cases i
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨0, fun p hp ↦ by simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨0, fun p hp ↦ by simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]; norm_num⟩
    · exact ⟨1 / 2, fun p hp ↦ by
        simp [lPrismNormal, EuclideanSpace.inner_single_right, hp.1]⟩
  obtain ⟨c₁, hc₁⟩ := hplane
  refine measure_mono_null (fun p (hp : p ∈ _) ↦
      show p ∈ {p : EuclideanSpace ℝ (Fin 3) | ⟪p, lPrismNormal i⟫_ℝ = c₁ ∧
        ⟪p, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = c₀} from ⟨hc₁ hp.1, ?_⟩)
    (euclideanHausdorffMeasure_two_inter_hyperplanes_eq_zero (norm_lPrismNormal i) he
      hne1 hne2 c₁ c₀)
  simpa [EuclideanSpace.inner_single_right] using hp.2

theorem pairwise_disjoint_ae_lPrismFace :
    Pairwise fun i j : Fin 8 ↦ μHE[2] (lPrismFace i ∩ lPrismFace j) = 0 := by
  intro i j hij
  by_cases hcoord : lPrismFaceCoord i = lPrismFaceCoord j
  · have hval : lPrismFaceVal i ≠ lPrismFaceVal j := by
      fin_cases i <;> fin_cases j <;> simp [lPrismFaceCoord, lPrismFaceVal] at hcoord hij ⊢ <;>
        norm_num
    have hemp : lPrismFace i ∩ lPrismFace j = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun p ⟨hp1, hp2⟩ ↦ by
        have h1 := mem_lPrismFace_coord hp1
        have h2 := mem_lPrismFace_coord hp2
        rw [← hcoord] at h2
        exact hval (h1.symm.trans h2)
    rw [hemp, measure_empty]
  · refine measure_mono_null (fun p (hp : p ∈ _) ↦
        show p ∈ lPrismFace i ∩ {p : EuclideanSpace ℝ (Fin 3) |
          p (lPrismFaceCoord j) = lPrismFaceVal j} from
        ⟨hp.1, mem_lPrismFace_coord hp.2⟩)
      (lPrism_inter_hyperplane_null (Ne.symm hcoord) (lPrismFaceVal j))

theorem ae_halfSpace_lPrismFace (i : Fin 8) :
    ∀ᵐ p ∂(μHE[2].restrict (lPrismFace i)),
      ∃ δ > 0, lPrismDomain =ᵐ[volume.restrict (ball p δ)]
        {z | ⟪z, lPrismNormal i⟫_ℝ < ⟪p, lPrismNormal i⟫_ℝ} := by
  let bad : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ (k : Fin 3) (_ : k ≠ lPrismFaceCoord i) (c₀ ∈ ({-1 / 2, 0, 1 / 2} : Finset ℝ)),
      lPrismFace i ∩ {p | p k = c₀}
  have hbad_null : μHE[2] bad = 0 :=
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun hk ↦
      measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun c₀ _ ↦
        lPrism_inter_hyperplane_null hk c₀
  have hae_not_bad :
      ∀ᵐ p ∂(μHE[2].restrict (lPrismFace i)), p ∈ lPrismFace i ∧ p ∉ bad := by
    rw [ae_restrict_iff' (measurableSet_lPrismFace i)]
    filter_upwards [compl_mem_ae_iff.mpr hbad_null] with p hp hpF
    exact ⟨hpF, hp⟩
  filter_upwards [hae_not_bad] with p ⟨hpF, hp_nb⟩
  have hne : ∀ k : Fin 3, k ≠ lPrismFaceCoord i →
      p k ≠ -1 / 2 ∧ p k ≠ 0 ∧ p k ≠ 1 / 2 := fun k hk ↦ by
    have hm : ∀ c₀ ∈ ({-1 / 2, 0, 1 / 2} : Finset ℝ), p k ≠ c₀ := fun c₀ hc₀ heq ↦
      hp_nb (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk,
        Set.mem_iUnion₂.mpr ⟨c₀, hc₀, hpF, heq⟩⟩⟩)
    exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
  have hc : ∀ k : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) := fun k ↦
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
  have hlt : ∀ {k : Fin 3} {a : ℝ}, a < p k → ∀ᶠ z in 𝓝 p, a < z k := fun h ↦
    (isOpen_lt continuous_const (hc _)).mem_nhds h
  have hgt : ∀ {k : Fin 3} {b : ℝ}, p k < b → ∀ᶠ z in 𝓝 p, z k < b := fun h ↦
    (isOpen_lt (hc _) continuous_const).mem_nhds h
  have hnhds : ∀ᶠ z in 𝓝 p,
      z ∈ lPrismDomain ↔ ⟪z, lPrismNormal i⟫_ℝ < ⟪p, lPrismNormal i⟫_ℝ := by
    fin_cases i
    · have h1 := hne 1 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hgt (by linarith [hpF.1] : p 0 < 0),
        hlt (lt_of_le_of_ne hpF.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z hz0 h1l h1r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro h; linarith [hpF.1]
      · intro hlt'; exact ⟨by linarith [hpF.1], by linarith, h1l, h1r, h2l, h2r, Or.inl hz0⟩
    · have h1 := hne 1 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 0),
        hlt (lt_of_le_of_ne hpF.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z hz0 h1l h1r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      constructor
      · intro h; linarith [hpF.1]
      · intro hlt'; exact ⟨hz0, by linarith [hpF.1], h1l, by linarith, h2l, h2r, Or.inr h1r⟩
    · have h0 := hne 0 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hgt (by linarith [hpF.1] : p 1 < 0),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z hz1 h0l h0r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor
      · intro h; linarith [hpF.1]
      · intro hlt'; exact ⟨h0l, h0r, by linarith [hpF.1], by linarith, h2l, h2r, Or.inr hz1⟩
    · have h0 := hne 0 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 1),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.1),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z hz1 h0l h0r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      constructor
      · intro h; linarith [hpF.1]
      · intro hlt'; exact ⟨h0l, by linarith, hz1, by linarith [hpF.1], h2l, h2r, Or.inl h0r⟩
    · have h1 := hne 1 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 0),
        hgt (by linarith [hpF.1] : p 0 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h1.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h1.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z h0l h0r h1l h1r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, hlt' | hlt'⟩ <;> linarith [hpF.1]
      · intro hlt'; exact ⟨h0l, h0r, by linarith, h1r, h2l, h2r, Or.inl (by linarith [hpF.1])⟩
    · have h0 := hne 0 (by simp [lPrismFaceCoord]); have h2 := hne 2 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 1),
        hgt (by linarith [hpF.1] : p 1 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.2.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h2.1.symm),
        hgt (lt_of_le_of_ne hpF.2.2.2.2 h2.2.2)] with z h1l h1r h0l h0r h2l h2r
      simp only [mem_lPrismDomain_iff, lPrismNormal, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      constructor
      · rintro ⟨_, _, _, _, _, _, hlt' | hlt'⟩ <;> linarith [hpF.1]
      · intro hlt'; exact ⟨by linarith, h0r, h1l, h1r, h2l, h2r, Or.inr (by linarith [hpF.1])⟩
    · have h0 := hne 0 (by simp [lPrismFaceCoord]); have h1 := hne 1 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      have hp01 : ∀ᶠ z in 𝓝 p, z 0 < 0 ∨ z 1 < 0 := by
        rcases hpF.2.2.2.2.2 with hp0 | hp1
        · exact (hgt (lt_of_le_of_ne hp0 h0.2.1)).mono fun _ h ↦ Or.inl h
        · exact (hgt (lt_of_le_of_ne hp1 h1.2.1)).mono fun _ h ↦ Or.inr h
      filter_upwards [hgt (by linarith [hpF.1] : p 2 < 1 / 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.2.2.1 h1.2.2),
        hp01] with z hz2 h0l h0r h1l h1r h01
      simp only [mem_lPrismDomain_iff, lPrismNormal, inner_neg_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial]
      constructor <;> intro h <;> [linarith [hpF.1];
        exact ⟨h0l, h0r, h1l, h1r, by linarith [hpF.1], hz2, h01⟩]
    · have h0 := hne 0 (by simp [lPrismFaceCoord]); have h1 := hne 1 (by simp [lPrismFaceCoord])
      dsimp [lPrismFace] at hpF
      have hp01 : ∀ᶠ z in 𝓝 p, z 0 < 0 ∨ z 1 < 0 := by
        rcases hpF.2.2.2.2.2 with hp0 | hp1
        · exact (hgt (lt_of_le_of_ne hp0 h0.2.1)).mono fun _ h ↦ Or.inl h
        · exact (hgt (lt_of_le_of_ne hp1 h1.2.1)).mono fun _ h ↦ Or.inr h
      filter_upwards [hlt (by linarith [hpF.1] : -1 / 2 < p 2),
        hlt (lt_of_le_of_ne hpF.2.1 h0.1.symm), hgt (lt_of_le_of_ne hpF.2.2.1 h0.2.2),
        hlt (lt_of_le_of_ne hpF.2.2.2.1 h1.1.symm), hgt (lt_of_le_of_ne hpF.2.2.2.2.1 h1.2.2),
        hp01] with z hz2 h0l h0r h1l h1r h01
      simp only [mem_lPrismDomain_iff, lPrismNormal, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      constructor <;> intro h <;> [linarith [hpF.1];
        exact ⟨h0l, h0r, h1l, h1r, hz2, by linarith [hpF.1], h01⟩]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hnhds
  exact ⟨δ, hδ, by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hball hz⟩

end LPrismDomain

end Papers.arxiv_2502_03446

end
