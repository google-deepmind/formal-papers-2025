module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2507_13836.ElasticGeodesics
public import Papers.arxiv_2507_13836.VariationalNewton

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_13836.IntegralCalculusHelpers
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Obstacle Problem for Elastic Geodesics and `S²` Retraction

Formalization under standard Lean axioms of the curved `S²` manifold retraction (Section 3.5 /
Section 6.1) and the foundational definitions, first variations, and north-pole cap
specialization on `H1Curve T d = H¹((0, T); ℝ^d)` for Section 6.2 in Laura Weigl, Ronny Bergmann,
and Anton Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II: Application
to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Curved 2-sphere manifold retraction (`IsRetraction (𝓡 2)`)**:
  `sphereNormRetraction_mvfderiv_mem_sphere`, `sphereManifoldRetraction`,
  `coe_sphereManifoldRetraction`, `isRetraction_sphereManifoldRetraction`,
  `not_isManifoldNewtonDifferentiableAt_sphere_antipodalJump`.
- **Moreau–Yosida positive-part semismoothness and Section 6.2 obstacle problem on `H1Curve`**:
  `posPart`, `posPartNewtonDeriv`, `posPart_mul_posPartNewtonDeriv`,
  `posPart_isNewtonDifferentiableAt`, `isNewtonDifferentiableAt_posPart`,
  `hasDerivAt_half_posPart_sq`, `IsObstacleFeasible`, `obstaclePenaltyEnergy`,
  `obstaclePenaltyEnergy_eq_geodesicDirichletEnergy_of_feasible`, `obstaclePenaltyDeriv`,
  `obstaclePenaltyDeriv_eq_newtonForm`, `hasDerivAt_obstaclePenaltyEnergy`,
  `obstaclePenaltySecondDeriv`, `obstacleCovariantSecondDeriv`.
- **North-pole spherical cap specialization**:
  `northPoleCapConstraint`, `hasFDerivAt_northPoleCapConstraint`, `fderiv_northPoleCapConstraint`,
  `fderiv_fderiv_northPoleCapConstraint`, `obstaclePenaltyDeriv_northPoleCap`,
  `obstaclePenaltySecondDeriv_northPoleCap`.
- **Normed `C¹` curve space `C1Curve T E` and tangent subspace `TangentC1Curve`**:
  `c1CurveSubmodule`, `C1Curve`, `c1CurveVal`, `c1CurveVel`, `c1CurveOfContDiff`,
  `tangentC1CurveSubmodule`, `TangentC1Curve`, `tangentC1CurveOfContDiff`, `extUicc`,
  `tangentC1Curve_deriv_eq`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Pointwise normalization retraction bridged to abstract manifold retractions (Section 3.5,
  lines 278–289, and Section 6.1, line 739):
  `sphereManifoldRetraction`, `isRetraction_sphereManifoldRetraction`.
- Section 6.2 (lines 811–905), Moreau–Yosida obstacle penalization, positive-part Newton derivative,
  and the north-pole spherical cap specialization: `posPart`, `posPartNewtonDeriv`,
  `isNewtonDifferentiableAt_posPart`, `IsObstacleFeasible`, `obstaclePenaltyEnergy`,
  `obstaclePenaltyEnergy_eq_geodesicDirichletEnergy_of_feasible`, `obstaclePenaltyDeriv`,
  `hasDerivAt_obstaclePenaltyEnergy`, `obstaclePenaltySecondDeriv`,
  `obstacleCovariantSecondDeriv`, `northPoleCapConstraint`, `obstaclePenaltyDeriv_northPoleCap`,
  `obstaclePenaltySecondDeriv_northPoleCap` (bounded CLM operators and semismoothness proofs on
  `H1Curve` follow in `ObstacleOperators.lean` and `ObstacleSemismooth.lean`).

## Formalization Notes

- Section 6.2 is formalized directly on the Hilbert Sobolev space `H¹((0, T); ℝ^d)`
  (`H1Curve T d` from `SobolevCurves.lean`) using the continuous representative `h1CurveExtVal`
  and weak derivative `h1CurveVel`.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

/-! ### Curved 2-sphere manifold retraction (`IsRetraction (𝓡 2)`) -/

section SphereManifoldRetraction

/-- For every tangent vector `p` in the tangent bundle `T S²` of the unit 2-sphere `S² ⊂ ℝ³`,
applying `sphereNormRetraction` to `p.proj` and `dι(p.2)` yields a point on `S²`. -/
theorem sphereNormRetraction_mvfderiv_mem_sphere
    (p : TangentBundle (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    sphereNormRetraction (p.proj : EuclideanSpace ℝ (Fin 3))
      (mvfderiv (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        p.proj p.2) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact sphereNormRetraction_mem_sphere (by simp)
    (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.proj p.2)

/-- Normalization retraction `R : T S² → S²` on the unit 2-sphere manifold `S² ⊂ ℝ³`, mapping
`p ∈ T S²` to `‖p.proj + dι(p.2)‖⁻¹ • (p.proj + dι(p.2)) ∈ S²`. -/
noncomputable def sphereManifoldRetraction
    (p : TangentBundle (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereNormRetraction (p.proj : EuclideanSpace ℝ (Fin 3))
    (mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p.proj p.2),
    sphereNormRetraction_mvfderiv_mem_sphere p⟩

/-- Definitional formula for `sphereManifoldRetraction`. -/
theorem sphereManifoldRetraction_def
    (p : TangentBundle (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    sphereManifoldRetraction p =
      ⟨sphereNormRetraction (p.proj : EuclideanSpace ℝ (Fin 3))
        (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p.proj p.2),
        sphereNormRetraction_mvfderiv_mem_sphere p⟩ := by rfl

/-- Ambient `ℝ³` coercion of `sphereManifoldRetraction`. -/
@[simp, grind =]
theorem coe_sphereManifoldRetraction
    (p : TangentBundle (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (sphereManifoldRetraction p : EuclideanSpace ℝ (Fin 3)) =
      sphereNormRetraction (p.proj : EuclideanSpace ℝ (Fin 3))
        (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p.proj p.2) := by rfl

/-- Zero-vector centering property `sphereManifoldRetraction ⟨y, 0⟩ = y` on `S²`. -/
@[simp]
theorem sphereManifoldRetraction_zero
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereManifoldRetraction ⟨y, 0⟩ = y := by
  ext1
  rw [coe_sphereManifoldRetraction, map_zero]
  exact sphereNormRetraction_zero (by simp)

/-- `sphereManifoldRetraction` is a genuine `C¹` manifold retraction on the curved 2-sphere
manifold `S² ⊂ ℝ³` modelled on `𝓡 2`. -/
theorem isRetraction_sphereManifoldRetraction :
    IsRetraction (𝓡 2) sphereManifoldRetraction := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let E3 := EuclideanSpace ℝ (Fin 3)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let S2 := Metric.sphere (0 : E3) 1
  let ι : S2 → E3 := Subtype.val
  refine ⟨?_, sphereManifoldRetraction_zero, fun y v ↦ ?_⟩
  · let u : TangentBundle (𝓡 2) S2 → E3 :=
      normedSpaceRetraction ∘ tangentMap (𝓡 2) 𝓘(ℝ, E3) ι
    have hu_eq : ∀ p : TangentBundle (𝓡 2) S2,
        u p = (p.proj : E3) + mvfderiv (𝓡 2) ι p.proj p.2 := fun p ↦ by
      simp only [u, Function.comp_apply, tangentMap, normedSpaceRetraction_apply,
        NormedSpace.fromTangentSpace_apply, mvfderiv_apply_eq_mfderiv_apply]
      rfl
    have hu_cmdiff : ContMDiff ((𝓡 2).tangent) 𝓘(ℝ, E3) 1 u :=
      isRetraction_normedSpaceRetraction.contMDiff.comp
        ((contMDiff_coe_sphere (E := E3) (m := 2) (n := 2)).contMDiff_tangentMap le_rfl)
    have hu_ne : ∀ p : TangentBundle (𝓡 2) S2, u p ≠ 0 := fun p h0 ↦ by
      have hsq : ‖u p‖ ^ 2 = 1 + ‖mvfderiv (𝓡 2) ι p.proj p.2‖ ^ 2 := by
        rw [hu_eq p]
        exact norm_add_sq_eq_one_add_norm_sq (by simp)
          (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.proj p.2)
      have : (1 : ℝ) + ‖mvfderiv (𝓡 2) ι p.proj p.2‖ ^ 2 = 0 := by simpa [h0] using hsq.symm
      linarith [sq_nonneg ‖mvfderiv (𝓡 2) ι p.proj p.2‖]
    have hAmb : ContMDiff ((𝓡 2).tangent) 𝓘(ℝ, E3) 1
        (fun p : TangentBundle (𝓡 2) S2 ↦
          sphereNormRetraction (p.proj : E3) (mvfderiv (𝓡 2) ι p.proj p.2)) := by
      intro p₀
      have hNormInv : ContDiffAt ℝ 1 (fun z : E3 ↦ ‖z‖⁻¹ • z) (u p₀) :=
        ((contDiffAt_norm ℝ (hu_ne p₀)).inv (norm_ne_zero_iff.mpr (hu_ne p₀))).smul contDiffAt_id
      have hComp : ContMDiffAt ((𝓡 2).tangent) 𝓘(ℝ, E3) 1
          (fun p : TangentBundle (𝓡 2) S2 ↦ ‖u p‖⁻¹ • u p) p₀ :=
        hNormInv.comp_contMDiffAt (hu_cmdiff p₀)
      refine hComp.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [sphereNormRetraction_apply, hu_eq p]
    exact hAmb.codRestrict_sphere sphereNormRetraction_mvfderiv_mem_sphere
  · let L : E2 →L[ℝ] E3 :=
      (mvfderiv (𝓡 2) ι y).comp (tangentSpaceCastModel (𝓡 2) y).symm.toContinuousLinearMap
    let g : E2 → E3 := fun w ↦ sphereNormRetraction (y : E3) (L w)
    have hg_mem : ∀ w : E2, g w ∈ Metric.sphere (0 : E3) 1 := fun w ↦
      sphereNormRetraction_mem_sphere (by simp)
        (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere y ((tangentSpaceCastModel (𝓡 2) y).symm w))
    let f : E2 → S2 := fun w ↦
      retractionAt sphereManifoldRetraction y ((tangentSpaceCastModel (𝓡 2) y).symm w)
    have hf_eq : f = Set.codRestrict g (Metric.sphere (0 : E3) 1) hg_mem := by
      funext w; ext1
      change ((retractionAt sphereManifoldRetraction y
        ((tangentSpaceCastModel (𝓡 2) y).symm w) : S2) : E3) = g w
      rw [retractionAt_apply, coe_sphereManifoldRetraction]
      rfl
    have hg_diff : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro w₀
      have hw_ne : (y : E3) + L w₀ ≠ 0 := fun h0 ↦ by
        have hsq : ‖(y : E3) + L w₀‖ ^ 2 = 1 + ‖L w₀‖ ^ 2 :=
          norm_add_sq_eq_one_add_norm_sq (by simp)
            (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere y
              ((tangentSpaceCastModel (𝓡 2) y).symm w₀))
        have : (1 : ℝ) + ‖L w₀‖ ^ 2 = 0 := by simpa [h0] using hsq.symm
        linarith [sq_nonneg ‖L w₀‖]
      have hNormInv : ContDiffAt ℝ 1 (fun z : E3 ↦ ‖z‖⁻¹ • z) ((y : E3) + L w₀) :=
        ((contDiffAt_norm ℝ hw_ne).inv (norm_ne_zero_iff.mpr hw_ne)).smul contDiffAt_id
      have hAff : ContDiffAt ℝ 1 (fun w : E2 ↦ (y : E3) + L w) w₀ :=
        (contDiffAt_const (c := (y : E3))).add L.contDiff.contDiffAt
      exact (ContDiffAt.comp w₀ hNormInv hAff).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [g, sphereNormRetraction_apply])
    have hf_mdiff : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) f 0 := by
      rw [hf_eq]
      exact ((hg_diff.contMDiff).codRestrict_sphere hg_mem 0).mdifferentiableAt one_ne_zero
    have hι_mdiff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) ι (f 0) :=
      (contMDiff_coe_sphere (E := E3) (m := 1) (n := 2) (f 0)).mdifferentiableAt one_ne_zero
    let w₀ : TangentSpace 𝓘(ℝ, E2) (0 : E2) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2)).symm (tangentSpaceCastModel (𝓡 2) y v)
    have hChain : mvfderiv (𝓡 2) ι (f 0) (mfderiv 𝓘(ℝ, E2) (𝓡 2) f 0 w₀) =
        mvfderiv 𝓘(ℝ, E2) (ι ∘ f) 0 w₀ := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
        ← ContinuousLinearMap.comp_apply, ← mfderiv_comp 0 hι_mdiff hf_mdiff]
    have hg_fderiv : HasFDerivAt g ((sphereOrthProj (y : E3)).comp L) 0 := by
      have hy1 : ‖(y : E3)‖ = 1 := by simp
      have hR0 : HasFDerivAt (sphereNormRetraction (y : E3)) (sphereOrthProj (y : E3)) (L 0) := by
        simpa only [map_zero] using hasFDerivAt_sphereNormRetraction_zero hy1
      exact hR0.comp 0 L.hasFDerivAt
    have hComp_val : mvfderiv 𝓘(ℝ, E2) (ι ∘ f) 0 w₀ = mvfderiv (𝓡 2) ι y v := by
      have hcomp_eq : ι ∘ f = g := by
        funext w
        change ((retractionAt sphereManifoldRetraction y
          ((tangentSpaceCastModel (𝓡 2) y).symm w) : S2) : E3) = g w
        rw [retractionAt_apply, coe_sphereManifoldRetraction]
        rfl
      rw [hcomp_eq, TauCeti.mvfderiv_eq_fderiv_apply, hg_fderiv.fderiv]
      have hw₀ : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2) w₀ =
          tangentSpaceCastModel (𝓡 2) y v :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      change sphereOrthProj (y : E3) (L (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E2) w₀)) =
        mvfderiv (𝓡 2) ι y v
      rw [hw₀]
      have hLv : L (tangentSpaceCastModel (𝓡 2) y v) = mvfderiv (𝓡 2) ι y v := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [hLv]
      exact sphereOrthProj_eq_self_of_inner_eq_zero
        (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere y v)
    have hf0 : f 0 = y := by
      change retractionAt sphereManifoldRetraction y
        ((tangentSpaceCastModel (𝓡 2) y).symm 0) = y
      rw [retractionAt_apply, map_zero, sphereManifoldRetraction_zero]
    have hEq_emb :
        mvfderiv (𝓡 2) ι y (hf0 ▸ mfderiv 𝓘(ℝ, E2) (𝓡 2) f 0 w₀) =
          mvfderiv (𝓡 2) ι y v := by
      rw [← hComp_val, ← hChain]
      have hrec : ∀ (z₀ : S2) (hz : z₀ = y) (u₀ : TangentSpace (𝓡 2) z₀),
          mvfderiv (𝓡 2) ι y (hz ▸ u₀) = mvfderiv (𝓡 2) ι z₀ u₀ := by
        rintro _ rfl _
        rfl
      exact hrec (f 0) hf0 (mfderiv 𝓘(ℝ, E2) (𝓡 2) f 0 w₀)
    exact injective_mvfderiv_subtypeVal_sphere y hEq_emb

/-- **Non-Newton-differentiability via antipodal jump on `S²`:** if `F : ℝ → S²` maps `0` to
`y₀ = (1, 0, 0)` and every `x ≠ 0` to the antipode `-y₀`, then `F` does not map any neighborhood
of `0` into the stereographic chart source of `y₀` and hence is not manifold Newton-differentiable
at `0` with respect to any derivative candidate `F'`. -/
theorem not_isManifoldNewtonDifferentiableAt_sphere_antipodalJump :
    let y₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        norm_num⟩
    let F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun x ↦ if x = 0 then y₀ else -y₀
    ∀ F' : ∀ x : ℝ, TangentSpace 𝓘(ℝ) x →L[ℝ] TangentSpace (𝓡 2) (F x),
      ¬ IsManifoldNewtonDifferentiableAt 𝓘(ℝ) (𝓡 2) F F' 0 := by
  intro y₀ F F'
  refine not_isManifoldNewtonDifferentiableAt_of_not_eventually_mem_source fun hMem ↦ ?_
  have hEvNe : ∀ᶠ x in 𝓝[≠] (0 : ℝ), F x ∈ (extChartAt (𝓡 2) (F 0)).source :=
    hMem.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hxMem, hxNe⟩ := (hEvNe.and self_mem_nhdsWithin).exists
  have hF0 : F 0 = y₀ := by simp [F]
  have hxNe' : x ≠ 0 := mem_singleton_iff.not.mp hxNe
  have hFx : F x = -y₀ := by simp [F, hxNe']
  have hSrc : (extChartAt (𝓡 2) y₀).source = {-y₀}ᶜ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [extChartAt_source]
    exact stereographic'_source (-y₀)
  rw [hF0, hSrc, hFx, mem_compl_iff, mem_singleton_iff] at hxMem
  exact hxMem rfl

end SphereManifoldRetraction

/-! ### Moreau–Yosida positive-part semismoothness -/

section PosPartSection

/-- Positive-part function `m(x) = max(0, x)` used in quadratic Moreau–Yosida penalization. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Definitional formula for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max 0 x := by rfl

/-- Newton derivative `m'(x)` of `posPart`: `0` for `x < 0`, `1` for `x > 0`, and `c` at `0`. -/
noncomputable def posPartNewtonDeriv (c x : ℝ) : ℝ :=
  if x < 0 then 0 else if 0 < x then 1 else c

/-- Definitional formula for `posPartNewtonDeriv`. -/
theorem posPartNewtonDeriv_def (c x : ℝ) :
    posPartNewtonDeriv c x = if x < 0 then 0 else if 0 < x then 1 else c := by rfl

/-- Complementarity identity `m(x) m'(x) = m(x)` for every real `x` and `c`. -/
theorem posPart_mul_posPartNewtonDeriv (c x : ℝ) :
    posPart x * posPartNewtonDeriv c x = posPart x := by
  rw [posPart_def, posPartNewtonDeriv_def]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, max_eq_left hx.le]
  · simp
  · simp [not_lt.mpr hx.le, hx, max_eq_right hx.le]

/-- Scalar Newton-differentiability quotient limit for `posPart` at every `xStar : ℝ`. -/
theorem posPart_isNewtonDifferentiableAt (c xStar : ℝ) :
    Tendsto
      (fun x ↦ |posPartNewtonDeriv c x * (x - xStar) - (posPart x - posPart xStar)| /
        |x - xStar|)
      (𝓝[≠] xStar) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_trichotomy xStar 0 with hlt | rfl | hgt
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with x hx
    have hx' : x < 0 := hx
    simp [posPartNewtonDeriv_def, posPart_def, hx', max_eq_left hx'.le, max_eq_left hlt.le]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · simp [posPartNewtonDeriv_def, posPart_def, hxlt, max_eq_left hxlt.le]
    · simp [posPartNewtonDeriv_def, posPart_def, not_lt.mpr hxgt.le, hxgt, max_eq_right hxgt.le]
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with x hx
    have hx' : 0 < x := hx
    simp [posPartNewtonDeriv_def, posPart_def, not_lt.mpr hx'.le, hx',
      max_eq_right hx'.le, max_eq_right hgt.le]

/-- `posPart` satisfies `IsNewtonDifferentiableAt` on `ℝ` at every `xStar` with Newton derivative
`x ↦ posPartNewtonDeriv c x • ContinuousLinearMap.id ℝ ℝ` for arbitrary `c : ℝ`. -/
theorem isNewtonDifferentiableAt_posPart (c xStar : ℝ) :
    IsNewtonDifferentiableAt posPart
      (fun x ↦ posPartNewtonDeriv c x • ContinuousLinearMap.id ℝ ℝ) xStar := by
  rw [isNewtonDifferentiableAt_def]
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs] using posPart_isNewtonDifferentiableAt c xStar

/-- Differentiability of `(1 / 2) * (posPart t) ^ 2` with derivative `posPart x`. -/
theorem hasDerivAt_half_posPart_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (posPart t) ^ 2) (posPart x) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hEq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (posPart t) ^ 2) =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have ht' : t < 0 := ht
      simp [posPart_def, max_eq_left ht'.le]
    simpa [posPart_def, max_eq_left hlt.le] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [posPart_def, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hm : max 0 h ^ 2 ≤ |h| ^ 2 := by
      have hle := max_le (abs_nonneg h) (le_abs_self h)
      have h0 := le_max_left 0 h
      nlinarith
    have hnorm : ‖(1 / 2 : ℝ) * max 0 h ^ 2‖ ≤ (1 / 2 : ℝ) * |h| * |h| := by
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith
    have hle2 : (1 / 2 : ℝ) * |h| ≤ c := by linarith
    calc ‖(1 / 2 : ℝ) * max 0 h ^ 2‖ ≤ (1 / 2 : ℝ) * |h| * |h| := hnorm
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hle2 (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  · have hEq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (posPart t) ^ 2) =ᶠ[𝓝 x]
        fun t ↦ (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      have ht' : 0 < t := ht
      simp [posPart_def, max_eq_right ht'.le]
    simpa [posPart_def, max_eq_right hgt.le] using
      ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq hEq

end PosPartSection

/-! ### Penalized obstacle problem for elastic geodesics on `H1Curve` -/

section ObstacleProblem

private lemma ae_uIoc_of_ae_Ioo_obs {T : ℝ} (hT : 0 < T) {E : Type*} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → f t = g t := by
  have h' : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), f t = g t := h
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at h'
  rw [Set.uIoc_of_le hT.le]
  have hNe := MeasureTheory.compl_mem_ae_iff.mpr
    (MeasureTheory.measure_singleton (μ := volume) T)
  filter_upwards [h', hNe] with t ht hTne hIoc
  exact ht ⟨hIoc.1, lt_of_le_of_ne hIoc.2 (by simpa using hTne)⟩

/-- Pointwise obstacle feasibility `cᵢ(γ(t)) ≤ 0` for all `t ∈ Set.Icc 0 T` and `i : Fin l` on
`γ : H1Curve T d`. -/
def IsObstacleFeasible {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    {T : ℝ} (hT : 0 < T) (γ : H1Curve T d) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin l, c i (h1CurveExtVal hT γ t) ≤ 0

/-- Definitional formula for `IsObstacleFeasible`. -/
theorem isObstacleFeasible_def {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    {T : ℝ} (hT : 0 < T) (γ : H1Curve T d) :
    IsObstacleFeasible c hT γ =
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin l, c i (h1CurveExtVal hT γ t) ≤ 0) := by rfl

/-- Characterization of `IsObstacleFeasible`. -/
theorem isObstacleFeasible_iff {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    {T : ℝ} (hT : 0 < T) (γ : H1Curve T d) :
    IsObstacleFeasible c hT γ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin l, c i (h1CurveExtVal hT γ t) ≤ 0 := by exact Iff.rfl

/-- Penalized obstacle energy `f(γ) = (1/2) ∫₀ᵀ (‖γ'(t)‖² + p ∑ᵢ max(0, cᵢ(γ(t)))²) dt` on
`H1Curve T d`. -/
noncomputable def obstaclePenaltyEnergy {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (γ : H1Curve T d) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in (0 : ℝ)..T,
      (‖h1CurveVel γ t‖ ^ 2 + p * ∑ i : Fin l, (posPart (c i (h1CurveExtVal hT γ t))) ^ 2)

/-- Definitional formula for `obstaclePenaltyEnergy`. -/
theorem obstaclePenaltyEnergy_def {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (γ : H1Curve T d) :
    obstaclePenaltyEnergy hT p c γ =
      (1 / 2 : ℝ) *
        ∫ t in (0 : ℝ)..T,
          (‖h1CurveVel γ t‖ ^ 2 +
            p * ∑ i : Fin l, (posPart (c i (h1CurveExtVal hT γ t))) ^ 2) := by rfl

/-- On any obstacle-feasible `H¹` curve `γ`, the Moreau–Yosida penalty vanishes identically and
`obstaclePenaltyEnergy` reduces to `geodesicDirichletEnergy`. -/
theorem obstaclePenaltyEnergy_eq_geodesicDirichletEnergy_of_feasible {l : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ} {d : ℕ} {c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ} {γ : H1Curve T d}
    (hfeas : IsObstacleFeasible c hT γ) :
    obstaclePenaltyEnergy hT p c γ = geodesicDirichletEnergy hT γ := by
  rw [obstaclePenaltyEnergy_def, geodesicDirichletEnergy_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT.le] at ht
  have hsum : (∑ i : Fin l, (posPart (c i (h1CurveExtVal hT γ t))) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [posPart_def, max_eq_left (hfeas t ht' i)]
  rw [hsum, mul_zero, add_zero]

/-- First derivative of the penalized obstacle energy `f'(γ)φ` on `H1Curve T d`. -/
noncomputable def obstaclePenaltyDeriv {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ φ : H1Curve T d) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
      p * ∑ i : Fin l,
        posPart (c i (h1CurveExtVal hT γ t)) *
          c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))

/-- Definitional formula for `obstaclePenaltyDeriv`. -/
theorem obstaclePenaltyDeriv_def {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ φ : H1Curve T d) :
    obstaclePenaltyDeriv hT p c c' γ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
          p * ∑ i : Fin l,
            posPart (c i (h1CurveExtVal hT γ t)) *
              c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) := by rfl

/-- Equivalence between the unreduced Newton-derivative form of `f'(γ)φ` and
`obstaclePenaltyDeriv` via `m(x) m'(x) = m(x)`. -/
theorem obstaclePenaltyDeriv_eq_newtonForm {l : ℕ} {T : ℝ} (hT : 0 < T) (p s : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ φ : H1Curve T d) :
    (∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
        p * ∑ i : Fin l,
          posPart (c i (h1CurveExtVal hT γ t)) *
            posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
            c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))) =
      obstaclePenaltyDeriv hT p c c' γ φ := by
  simp only [obstaclePenaltyDeriv_def, posPart_mul_posPartNewtonDeriv]

/-- Exact directional derivative of `obstaclePenaltyEnergy` in direction `φ` on `H1Curve T d`. -/
theorem hasDerivAt_obstaclePenaltyEnergy {l : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ} {d : ℕ}
    {c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ i, ContDiff ℝ 1 (c i))
    (γ φ : H1Curve T d) :
    HasDerivAt (fun ε ↦ obstaclePenaltyEnergy hT p c (γ + ε • φ))
      (obstaclePenaltyDeriv hT p c (fun i x ↦ fderiv ℝ (c i) x) γ φ) (0 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let x : ℝ → ℝ → E := fun ε t ↦ h1CurveExtVal hT γ t + ε • h1CurveExtVal hT φ t
  let v : ℝ → ℝ → E := fun ε t ↦ h1CurveVel γ t + ε • h1CurveVel φ t
  let G : ℝ → ℝ → ℝ := fun ε t ↦
    (1 / 2 : ℝ) * ‖v ε t‖ ^ 2 +
      p * ∑ i : Fin l, (1 / 2 : ℝ) * (posPart (c i (x ε t))) ^ 2
  let G' : ℝ → ℝ → ℝ := fun ε t ↦
    ⟪v ε t, h1CurveVel φ t⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (x ε t)) * fderiv ℝ (c i) (x ε t) (h1CurveExtVal hT φ t)
  have hx_cont : Continuous (fun q : ℝ × ℝ ↦ x q.1 q.2) :=
    (continuous_h1CurveExtVal hT γ).comp continuous_snd |>.add
      (continuous_fst.smul ((continuous_h1CurveExtVal hT φ).comp continuous_snd))
  have hx_comp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hPosCont : Continuous posPart := continuous_const.max continuous_id
  have hMC_exists : ∀ i : Fin l, ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, |posPart (c i (x q.1 q.2))| ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := hx_comp.exists_bound_of_continuousOn
      ((hPosCont.comp (hc i).continuous).comp hx_cont).continuousOn
    exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩,
      left_mem_Icc.mpr hT.le⟩), fun q hq ↦ by simpa [Real.norm_eq_abs] using hM q hq⟩
  have hMDC_exists : ∀ i : Fin l, ∃ M : ℝ, 0 ≤ M ∧
      ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, ‖fderiv ℝ (c i) (x q.1 q.2)‖ ≤ M :=
    fun i ↦ by
      obtain ⟨M, hM⟩ := hx_comp.exists_bound_of_continuousOn
        (((hc i).continuous_fderiv one_ne_zero).comp hx_cont).continuousOn
      exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩,
        left_mem_Icc.mpr hT.le⟩), hM⟩
  choose MC hMC_nn hMC using hMC_exists
  choose MDC hMDC_nn hMDC using hMDC_exists
  let Kφ : ℝ := TauCeti.sobolevIntervalConst T * ‖φ‖
  have hKφ_nn : 0 ≤ Kφ := mul_nonneg (TauCeti.sobolevIntervalConst_nonneg T) (norm_nonneg _)
  have hφ0_bd := norm_h1CurveExtVal_le hT φ
  let S : ℝ → ℝ := fun t ↦ ‖h1CurveVel γ t‖ + ‖h1CurveVel φ t‖ + 1
  let Ktot : ℝ := 1 + |p| * ∑ i : Fin l, MC i * MDC i * Kφ
  have hSum_nn : 0 ≤ |p| * ∑ i : Fin l, MC i * MDC i * Kφ := mul_nonneg (abs_nonneg p)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hMC_nn i) (hMDC_nn i)) hKφ_nn)
  have hKtot_nn : 0 ≤ Ktot := add_nonneg zero_le_one hSum_nn
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hγ_m : AEStronglyMeasurable (h1CurveVel γ) μ0 := (memLp_h1CurveVel γ).aestronglyMeasurable
  have hφ_m : AEStronglyMeasurable (h1CurveVel φ) μ0 := (memLp_h1CurveVel φ).aestronglyMeasurable
  have hS_mem : MemLp S 2 μ0 := by
    have : IsFiniteMeasure μ0 := ⟨by simp [μ0]⟩
    exact ((memLp_h1CurveVel γ).norm.add (memLp_h1CurveVel φ).norm).add (memLp_const 1)
  have hBi : IntervalIntegrable (fun t ↦ Ktot * S t ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae ((hS_mem.integrable_sq).const_mul Ktot) Ioo_ae_eq_Ioc.symm
  have hxε_cont : ∀ ε : ℝ, Continuous (x ε) := fun ε ↦
    (continuous_h1CurveExtVal hT γ).add
      ((continuous_const (y := ε)).smul (continuous_h1CurveExtVal hT φ))
  have hG_aesm : ∀ ε : ℝ, AEStronglyMeasurable (G ε) μ0 := fun ε ↦ by
    have hpen : Continuous (fun t ↦ p * ∑ i : Fin l, (1 / 2 : ℝ) * (posPart (c i (x ε t))) ^ 2) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((hPosCont.comp ((hc i).continuous.comp (hxε_cont ε))).pow 2))
    exact (((hγ_m.add (hφ_m.const_smul ε)).norm.pow 2).const_mul (1 / 2 : ℝ)).add
      (hpen.aestronglyMeasurable (μ := μ0))
  have hGm : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      AEStronglyMeasurable (G ε) (volume.restrict (Set.uIoc 0 T)) := fun ε _ ↦ by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hG_aesm ε
  have hGi : IntervalIntegrable (G 0) volume 0 T := by
    have h1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖h1CurveVel γ t‖ ^ 2) volume 0 T :=
      (intervalIntegrable_norm_h1CurveVel_sq hT.le γ).const_mul (1 / 2 : ℝ)
    have h2 : IntervalIntegrable
        (fun t ↦ p * ∑ i : Fin l, (1 / 2 : ℝ) * (posPart (c i (x 0 t))) ^ 2) volume 0 T :=
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((hPosCont.comp
          ((hc i).continuous.comp (hxε_cont 0))).pow 2))).continuousOn.intervalIntegrable
    exact (h1.add h2).congr fun t _ ↦ by simp [G, v]
  have hG'm : AEStronglyMeasurable (G' 0) (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hpen : Continuous (fun t ↦ p * ∑ i : Fin l,
        posPart (c i (x 0 t)) * fderiv ℝ (c i) (x 0 t) (h1CurveExtVal hT φ t)) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        (hPosCont.comp ((hc i).continuous.comp (hxε_cont 0))).mul
          ((((hc i).continuous_fderiv one_ne_zero).comp (hxε_cont 0)).clm_apply
            (continuous_h1CurveExtVal hT φ)))
    have hT1 : AEStronglyMeasurable (fun t ↦ ⟪v 0 t, h1CurveVel φ t⟫_ℝ) μ0 :=
      (hγ_m.add (hφ_m.const_smul (0 : ℝ))).inner (𝕜 := ℝ) hφ_m
    exact hT1.add (hpen.aestronglyMeasurable (μ := μ0))
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖G' ε t‖ ≤ Ktot * S t ^ 2 :=
    Eventually.of_forall fun t ht ε hε ↦ by
      rw [Set.uIoc_of_le hT.le] at ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
      have hq : (ε, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T :=
        ⟨⟨hε.1.le, hε.2.le⟩, Set.Ioc_subset_Icc_self ht⟩
      have hS1 : (1 : ℝ) ≤ S t := by
        dsimp only [S]; linarith [norm_nonneg (h1CurveVel γ t), norm_nonneg (h1CurveVel φ t)]
      have hS0 : 0 ≤ S t := zero_le_one.trans hS1
      have hSsq : (1 : ℝ) ≤ S t ^ 2 := one_le_pow₀ hS1
      have hv_bd : ‖v ε t‖ ≤ S t := by
        have h1 : ‖ε • h1CurveVel φ t‖ ≤ ‖h1CurveVel φ t‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hε.1.le, hε.2.le⟩)
        have htri :=
          (norm_add_le (h1CurveVel γ t) (ε • h1CurveVel φ t)).trans (add_le_add le_rfl h1)
        dsimp only [S]; linarith
      have hφ_bd : ‖h1CurveVel φ t‖ ≤ S t := by
        dsimp only [S]; linarith [norm_nonneg (h1CurveVel γ t)]
      have hTerm1 : |⟪v ε t, h1CurveVel φ t⟫_ℝ| ≤ 1 * S t ^ 2 :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hv_bd hφ_bd (norm_nonneg _) hS0).trans_eq (by ring))
      have hTerm2 : |p * ∑ i : Fin l, posPart (c i (x ε t)) *
            fderiv ℝ (c i) (x ε t) (h1CurveExtVal hT φ t)| ≤
          (|p| * ∑ i : Fin l, MC i * MDC i * Kφ) * S t ^ 2 := by
        have hsum : ∑ i : Fin l, |posPart (c i (x ε t)) *
              fderiv ℝ (c i) (x ε t) (h1CurveExtVal hT φ t)| ≤
            ∑ i : Fin l, MC i * MDC i * Kφ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
          have hfi := (ContinuousLinearMap.le_opNorm (fderiv ℝ (c i) (x ε t))
            (h1CurveExtVal hT φ t)).trans
            (mul_le_mul (hMDC i (ε, t) hq) (hφ0_bd t) (norm_nonneg _) (hMDC_nn i))
          exact mul_le_mul (hMC i (ε, t) hq) hfi (norm_nonneg _) (hMC_nn i) |>.trans_eq (by ring)
        have hmul : |p * ∑ i : Fin l, posPart (c i (x ε t)) *
              fderiv ℝ (c i) (x ε t) (h1CurveExtVal hT φ t)| ≤
            |p| * ∑ i : Fin l, MC i * MDC i * Kφ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum)
            (abs_nonneg p)
        exact hmul.trans (le_mul_of_one_le_right hSum_nn hSsq)
      rw [Real.norm_eq_abs]; dsimp only [G', Ktot]
      exact (abs_add_le _ _).trans ((add_le_add hTerm1 hTerm2).trans_eq (by ring))
  have hderiv : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun y ↦ G y t) (G' ε t) ε :=
    Eventually.of_forall fun t _ ε _ ↦ by
      have hTerm1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖h1CurveVel γ t + y • h1CurveVel φ t‖ ^ 2)
          ⟪v ε t, h1CurveVel φ t⟫_ℝ ε := by
        convert ((hasDerivAt_const_add_smul (h1CurveVel γ t) (h1CurveVel φ t) ε).norm_sq).const_mul
          (1 / 2 : ℝ) using 1
        ring
      have hTerm2 : HasDerivAt
          (fun y ↦ p * ∑ i : Fin l, (1 / 2 : ℝ) * (posPart (c i (x y t))) ^ 2)
          (p * ∑ i : Fin l,
            posPart (c i (x ε t)) * fderiv ℝ (c i) (x ε t) (h1CurveExtVal hT φ t)) ε :=
        HasDerivAt.const_mul p (HasDerivAt.fun_sum fun i _ ↦
          (hasDerivAt_half_posPart_sq _).comp ε
            (((hc i).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε
              (hasDerivAt_const_add_smul (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) ε)))
      exact hTerm1.fun_add hTerm2
  have hIntDeriv := hasDerivAt_intervalIntegral_of_dominated_ae hGm hGi hG'm hbound hBi hderiv
  have hFunEq : (fun ε ↦ obstaclePenaltyEnergy hT p c (γ + ε • φ)) =
      fun ε ↦ ∫ t in (0 : ℝ)..T, G ε t := by
    ext ε; rw [obstaclePenaltyEnergy_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hvel := (h1CurveVel_add γ (ε • φ)).trans (EventuallyEq.rfl.add (h1CurveVel_smul ε φ))
    filter_upwards [ae_uIoc_of_ae_Ioo_obs hT hvel] with t ht htmem
    have hteq := ht htmem; simp only [Pi.add_apply] at hteq
    dsimp only [G, v, x]
    rw [hteq, h1CurveExtVal_add, h1CurveExtVal_smul]
    rw [mul_add, ← mul_assoc, mul_comm (1 / 2 : ℝ) p, mul_assoc, Finset.mul_sum]
  rw [hFunEq]; simpa [G', x, v, obstaclePenaltyDeriv_def] using hIntDeriv

/-- Ambient Euclidean Newton second derivative `f''_{\mathbb{R}^d}(γ)δγ φ` on `H1Curve T d`. -/
noncomputable def obstaclePenaltySecondDeriv {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (c'' : Fin l → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (γ δγ φ : H1Curve T d) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
      p * ∑ i : Fin l,
        posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
          (c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)) *
          (c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) +
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        c'' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))

/-- Definitional formula for `obstaclePenaltySecondDeriv`. -/
theorem obstaclePenaltySecondDeriv_def {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (c'' : Fin l → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (s : ℝ) (γ δγ φ : H1Curve T d) :
    obstaclePenaltySecondDeriv hT p c c' c'' s γ δγ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
          p * ∑ i : Fin l,
            posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
              (c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)) *
              (c' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) +
          p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
            c'' i (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) := by rfl

/-- Covariant Newton second derivative `Q^*_{f'(γ)} ∘ f''(γ)δγ φ = f''_{\mathbb{R}^d}(γ)δγ φ +
f'(γ)(P'(γ)δγ φ)` for the obstacle problem on `H1Curve T d`. -/
noncomputable def obstacleCovariantSecondDeriv {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (c'' : Fin l → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (s : ℝ) (γ δγ φ : H1Curve T d) : ℝ :=
  obstaclePenaltySecondDeriv hT p c c' c'' s γ δγ φ +
    obstaclePenaltyDeriv hT p c c' γ (bilinearEvalH1Curve hT P' hP' γ δγ φ)

/-- Definitional formula for `obstacleCovariantSecondDeriv`. -/
theorem obstacleCovariantSecondDeriv_def {l : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ) {d : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (c' : Fin l → EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (c'' : Fin l → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (P' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP' : ContDiff ℝ 1 P') (s : ℝ) (γ δγ φ : H1Curve T d) :
    obstacleCovariantSecondDeriv hT p c c' c'' P' hP' s γ δγ φ =
      obstaclePenaltySecondDeriv hT p c c' c'' s γ δγ φ +
        obstaclePenaltyDeriv hT p c c' γ (bilinearEvalH1Curve hT P' hP' γ δγ φ) := by rfl

end ObstacleProblem

/-! ### North-pole spherical cap obstacle specialization -/

section NorthPoleCap

/-- North-pole spherical cap constraint `c(y) = y₂ - 1 + h_ref` on `ℝ³`. -/
def northPoleCapConstraint (hRef : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := y 2 - 1 + hRef

/-- Definitional formula for `northPoleCapConstraint`. -/
theorem northPoleCapConstraint_def (hRef : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    northPoleCapConstraint hRef y = y 2 - 1 + hRef := by rfl

/-- Exact Fréchet derivative `c'(y) = (0, 0, 1)` of `northPoleCapConstraint`. -/
theorem hasFDerivAt_northPoleCapConstraint (hRef : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (northPoleCapConstraint hRef)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) y := by
  have h : northPoleCapConstraint hRef = fun z : EuclideanSpace ℝ (Fin 3) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 z + (hRef - 1) := by
    ext z
    simp [northPoleCapConstraint_def]
    ring
  rw [h]
  simpa using
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.add_const (hRef - 1)

/-- `fderiv` of `northPoleCapConstraint` equals `EuclideanSpace.proj 2`. -/
@[simp]
theorem fderiv_northPoleCapConstraint (hRef : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (northPoleCapConstraint hRef) y = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 :=
  (hasFDerivAt_northPoleCapConstraint hRef y).fderiv

/-- Second `fderiv` of `northPoleCapConstraint` vanishes identically. -/
@[simp]
theorem fderiv_fderiv_northPoleCapConstraint (hRef : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (northPoleCapConstraint hRef)) y = 0 := by
  have hConst : fderiv ℝ (northPoleCapConstraint hRef) =
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 := by
    ext z u
    simp
  rw [hConst]
  simp

/-- Specialization of `obstaclePenaltyDeriv` to `northPoleCapConstraint` on `H1Curve T 3`. -/
theorem obstaclePenaltyDeriv_northPoleCap {T : ℝ} (hT : 0 < T) (p hRef : ℝ)
    (γ φ : H1Curve T 3) :
    obstaclePenaltyDeriv hT p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
      (fun _ _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) γ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ +
          p * posPart (h1CurveExtVal hT γ t 2 - 1 + hRef) * h1CurveExtVal hT φ t 2) := by
  simp [obstaclePenaltyDeriv_def, northPoleCapConstraint_def, mul_assoc]

/-- Specialization of `obstaclePenaltySecondDeriv` to `northPoleCapConstraint` on
`H1Curve T 3`. -/
theorem obstaclePenaltySecondDeriv_northPoleCap {T : ℝ} (hT : 0 < T) (p hRef s : ℝ)
    (γ δγ φ : H1Curve T 3) :
    obstaclePenaltySecondDeriv hT p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
      (fun _ _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))) s γ δγ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
          p * posPartNewtonDeriv s (h1CurveExtVal hT γ t 2 - 1 + hRef) *
            h1CurveExtVal hT δγ t 2 * h1CurveExtVal hT φ t 2) := by
  simp [obstaclePenaltySecondDeriv_def, northPoleCapConstraint_def, mul_assoc]

/-- Non-degenerate feasible equatorial `S²` curve witness for `IsObstacleFeasible` with
`northPoleCapConstraint (1 / 5)`. -/
theorem isObstacleFeasible_northPoleCap_witness :
    ∃ γ : H1Curve 1 3, h1CurveExtVal zero_lt_one γ 0 ≠ h1CurveExtVal zero_lt_one γ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        h1CurveExtVal zero_lt_one γ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsObstacleFeasible (fun _ : Fin 1 ↦ northPoleCapConstraint (1 / 5 : ℝ)) zero_lt_one γ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]
  have hf : ContDiff ℝ 1 f :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
        · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
        · exact contDiff_const)
  refine ⟨h1CurveOfContDiff zero_lt_one hf, fun hEq ↦ ?_, fun t ht ↦ ?_, fun t ht _ ↦ ?_⟩
  · have h0 := congrArg (· 0) hEq
    rw [h1CurveExtVal_h1CurveOfContDiff zero_lt_one hf ⟨le_rfl, zero_le_one⟩,
      h1CurveExtVal_h1CurveOfContDiff zero_lt_one hf ⟨zero_le_one, le_rfl⟩] at h0
    simp [f] at h0; norm_num at h0
  · rw [h1CurveExtVal_h1CurveOfContDiff zero_lt_one hf ht, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp [f, Real.norm_eq_abs, sq_abs]
  · rw [h1CurveExtVal_h1CurveOfContDiff zero_lt_one hf ht]
    simp [northPoleCapConstraint_def, f]; norm_num

end NorthPoleCap

/-! ### Normed `C¹` curve space `C1Curve T E` and tangent test-curve subspace -/

section C1CurveSpace

local instance instCompactSpaceUIcc (T : ℝ) : CompactSpace (Set.uIcc (0 : ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

/-- Closed `ℝ`-submodule of `C([0, T], E) × C([0, T], E)` consisting of `(f, g)` represented on
`Set.uIcc 0 T` by `(γ, deriv γ)` for some `C¹` curve `γ : ℝ → E`. -/
def c1CurveSubmodule (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (C(Set.uIcc (0 : ℝ) T, E) × C(Set.uIcc (0 : ℝ) T, E)) where
  carrier := {p | ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧
    ∀ t : Set.uIcc (0 : ℝ) T, p.1 t = γ t ∧ p.2 t = deriv γ t}
  zero_mem' := ⟨0, contDiff_zero_fun, fun _ ↦ ⟨rfl, by simp⟩⟩
  add_mem' := by
    rintro p q ⟨γp, hγp, hp⟩ ⟨γq, hγq, hq⟩
    refine ⟨γp + γq, hγp.add hγq, fun t ↦ ⟨?_, ?_⟩⟩
    · simp [(hp t).1, (hq t).1]
    · have hd : deriv (γp + γq) t = deriv γp t + deriv γq t :=
        ((hγp.differentiable one_ne_zero t).hasDerivAt.add
          (hγq.differentiable one_ne_zero t).hasDerivAt).deriv
      simp [hd, (hp t).2, (hq t).2]
  smul_mem' := by
    rintro a p ⟨γp, hγp, hp⟩
    refine ⟨a • γp, contDiff_const.smul hγp, fun t ↦ ⟨?_, ?_⟩⟩
    · simp [(hp t).1]
    · have hd : deriv (a • γp) t = a • deriv γp t :=
        ((hγp.differentiable one_ne_zero t).hasDerivAt.const_smul a).deriv
      simp [hd, (hp t).2]

/-- Normed `C¹` curve space on `Set.uIcc 0 T` embedded in `C([0, T], E) × C([0, T], E)` with the
`C¹`-sup norm. -/
abbrev C1Curve (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(c1CurveSubmodule T E)

/-- Normed additive commutative group structure on `C1Curve T E` inherited from
`c1CurveSubmodule T E`. -/
noncomputable scoped instance instNormedAddCommGroupC1Curve (T : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (C1Curve T E) :=
  Submodule.normedAddCommGroup (c1CurveSubmodule T E)

/-- Normed `ℝ`-vector space structure on `C1Curve T E` inherited from `c1CurveSubmodule T E`. -/
noncomputable scoped instance instNormedSpaceC1Curve (T : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (C1Curve T E) :=
  Submodule.normedSpace (c1CurveSubmodule T E)

/-- Value component `γ|_{[0, T]} : C([0, T], E)` of `u : C1Curve T E`. -/
def c1CurveVal {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) : C(Set.uIcc (0 : ℝ) T, E) := u.1.1

/-- Velocity component `γ'|_{[0, T]} : C([0, T], E)` of `u : C1Curve T E`. -/
def c1CurveVel {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) : C(Set.uIcc (0 : ℝ) T, E) := u.1.2

@[simp]
theorem c1CurveVal_zero {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    c1CurveVal (0 : C1Curve T E) = 0 := by rfl

@[simp]
theorem c1CurveVel_zero {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    c1CurveVel (0 : C1Curve T E) = 0 := by rfl

@[simp]
theorem c1CurveVal_add {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : C1Curve T E) : c1CurveVal (u + v) = c1CurveVal u + c1CurveVal v := by rfl

@[simp]
theorem c1CurveVel_add {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : C1Curve T E) : c1CurveVel (u + v) = c1CurveVel u + c1CurveVel v := by rfl

@[simp]
theorem c1CurveVal_sub {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : C1Curve T E) : c1CurveVal (u - v) = c1CurveVal u - c1CurveVal v := by rfl

@[simp]
theorem c1CurveVel_sub {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : C1Curve T E) : c1CurveVel (u - v) = c1CurveVel u - c1CurveVel v := by rfl

@[simp]
theorem c1CurveVal_smul {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u : C1Curve T E) : c1CurveVal (a • u) = a • c1CurveVal u := by rfl

@[simp]
theorem c1CurveVel_smul {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u : C1Curve T E) : c1CurveVel (a • u) = a • c1CurveVel u := by rfl

/-- Pointwise value bound `‖c1CurveVal u t‖ ≤ ‖u‖` for `u : C1Curve T E`. -/
theorem norm_c1CurveVal_le {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) (t : Set.uIcc (0 : ℝ) T) : ‖c1CurveVal u t‖ ≤ ‖u‖ :=
  ((c1CurveVal u).norm_coe_le_norm t).trans (le_max_left _ _)

/-- Pointwise velocity bound `‖c1CurveVel u t‖ ≤ ‖u‖` for `u : C1Curve T E`. -/
theorem norm_c1CurveVel_le {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) (t : Set.uIcc (0 : ℝ) T) : ‖c1CurveVel u t‖ ≤ ‖u‖ :=
  ((c1CurveVel u).norm_coe_le_norm t).trans (le_max_right _ _)

/-- Canonical `C1Curve T E` element built from a `ContDiff ℝ 1` map `γ : ℝ → E`. -/
noncomputable def c1CurveOfContDiff (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) : C1Curve T E :=
  ⟨⟨⟨fun t ↦ γ t, hγ.continuous.comp continuous_subtype_val⟩,
    ⟨fun t ↦ deriv γ t, (hγ.continuous_deriv le_rfl).comp continuous_subtype_val⟩⟩,
    ⟨γ, hγ, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

@[simp]
theorem c1CurveVal_ofContDiff (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (t : Set.uIcc (0 : ℝ) T) :
    c1CurveVal (c1CurveOfContDiff T γ hγ) t = γ t := by rfl

@[simp]
theorem c1CurveVel_ofContDiff (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ) (t : Set.uIcc (0 : ℝ) T) :
    c1CurveVel (c1CurveOfContDiff T γ hγ) t = deriv γ t := by rfl

/-- Submodule of `C1Curve T E` consisting of test curves tangent to the embedded submanifold
along `γStar` (`P (γStar t) (φ t) = φ t` on `Set.uIcc 0 T`). -/
def tangentC1CurveSubmodule (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → E →L[ℝ] E) (γStar : C1Curve T E) : Submodule ℝ (C1Curve T E) where
  carrier := {φ | ∀ t : Set.uIcc (0 : ℝ) T,
    P (c1CurveVal γStar t) (c1CurveVal φ t) = c1CurveVal φ t}
  zero_mem' := fun _ ↦ by simp [c1CurveVal]
  add_mem' := fun {φ ψ} hφ hψ t ↦ by
    change P (c1CurveVal γStar t) (c1CurveVal φ t + c1CurveVal ψ t) =
      c1CurveVal φ t + c1CurveVal ψ t
    rw [map_add, hφ t, hψ t]
  smul_mem' := fun a {φ} hφ t ↦ by
    change P (c1CurveVal γStar t) (a • c1CurveVal φ t) = a • c1CurveVal φ t
    rw [map_smul, hφ t]

/-- Normed space of tangent `C¹` test curves along `γStar` wrt projection `P`. -/
abbrev TangentC1Curve (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → E →L[ℝ] E) (γStar : C1Curve T E) :=
  ↥(tangentC1CurveSubmodule T P γStar)

/-- Normed additive commutative group structure on `TangentC1Curve T P γStar` inherited from
`tangentC1CurveSubmodule T P γStar`. -/
noncomputable scoped instance instNormedAddCommGroupTangentC1Curve (T : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E → E →L[ℝ] E) (γStar : C1Curve T E) :
    NormedAddCommGroup (TangentC1Curve T P γStar) :=
  Submodule.normedAddCommGroup (tangentC1CurveSubmodule T P γStar)

/-- Normed `ℝ`-vector space structure on `TangentC1Curve T P γStar` inherited from
`tangentC1CurveSubmodule T P γStar`. -/
noncomputable scoped instance instNormedSpaceTangentC1Curve (T : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E → E →L[ℝ] E) (γStar : C1Curve T E) :
    NormedSpace ℝ (TangentC1Curve T P γStar) :=
  Submodule.normedSpace (tangentC1CurveSubmodule T P γStar)

/-- Canonical `TangentC1Curve` element built from a `ContDiff ℝ 1` tangent test curve `φ`. -/
noncomputable def tangentC1CurveOfContDiff (T : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E → E →L[ℝ] E) (γStar : C1Curve T E) (φ : ℝ → E)
    (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t : Set.uIcc (0 : ℝ) T, P (c1CurveVal γStar t) (φ t) = φ t) :
    TangentC1Curve T P γStar :=
  ⟨c1CurveOfContDiff T φ hφ, htan⟩

@[simp]
theorem val_tangentC1CurveOfContDiff (T : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E → E →L[ℝ] E) (γStar : C1Curve T E) (φ : ℝ → E)
    (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t : Set.uIcc (0 : ℝ) T, P (c1CurveVal γStar t) (φ t) = φ t) :
    (tangentC1CurveOfContDiff T P γStar φ hφ htan).1 = c1CurveOfContDiff T φ hφ := by rfl

/-- Zero-extension of a continuous map `f : C(Set.uIcc 0 T, E)` from `Set.uIcc 0 T` to `ℝ`. -/
noncomputable def extUicc {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (f : C(Set.uIcc (0 : ℝ) T, E)) (t : ℝ) : E := by
  classical
  exact if ht : t ∈ Set.uIcc (0 : ℝ) T then f ⟨t, ht⟩ else 0

@[simp]
theorem extUicc_of_mem {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (f : C(Set.uIcc (0 : ℝ) T, E)) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) T) :
    extUicc f t = f ⟨t, ht⟩ := by classical simp [extUicc, ht]

@[simp]
theorem extUicc_zero {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E] (t : ℝ) :
    extUicc (0 : C(Set.uIcc (0 : ℝ) T, E)) t = 0 := by
  classical by_cases ht : t ∈ Set.uIcc (0 : ℝ) T <;> simp [extUicc, ht]

@[simp]
theorem extUicc_add {T : ℝ} {E : Type*} [TopologicalSpace E] [AddZeroClass E]
    [ContinuousAdd E] (f g : C(Set.uIcc (0 : ℝ) T, E)) (t : ℝ) :
    extUicc (f + g) t = extUicc f t + extUicc g t := by
  classical by_cases ht : t ∈ Set.uIcc (0 : ℝ) T <;> simp [extUicc, ht]

@[simp]
theorem extUicc_sub {T : ℝ} {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] (f g : C(Set.uIcc (0 : ℝ) T, E)) (t : ℝ) :
    extUicc (f - g) t = extUicc f t - extUicc g t := by
  classical by_cases ht : t ∈ Set.uIcc (0 : ℝ) T <;> simp [extUicc, ht]

@[simp]
theorem extUicc_smul {T : ℝ} {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] (a : ℝ) (f : C(Set.uIcc (0 : ℝ) T, E)) (t : ℝ) :
    extUicc (a • f) t = a • extUicc f t := by
  classical by_cases ht : t ∈ Set.uIcc (0 : ℝ) T <;> simp [extUicc, ht]

/-- Continuity of `extUicc f` restricted to `Set.uIcc 0 T`. -/
theorem continuousOn_extUicc {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (f : C(Set.uIcc (0 : ℝ) T, E)) : ContinuousOn (extUicc f) (Set.uIcc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun t ↦ (extUicc_of_mem f t.2).symm

/-- Pointwise norm bound on `extUicc (c1CurveVal u) t` for `t ∈ Set.uIcc 0 T`. -/
theorem norm_extUicc_val_le {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) T) :
    ‖extUicc (c1CurveVal u) t‖ ≤ ‖u‖ := by
  rw [extUicc_of_mem _ ht]; exact norm_c1CurveVal_le u ⟨t, ht⟩

/-- Pointwise norm bound on `extUicc (c1CurveVel u) t` for `t ∈ Set.uIcc 0 T`. -/
theorem norm_extUicc_vel_le {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : C1Curve T E) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) T) :
    ‖extUicc (c1CurveVel u) t‖ ≤ ‖u‖ := by
  rw [extUicc_of_mem _ ht]; exact norm_c1CurveVel_le u ⟨t, ht⟩

/-- Along a `ContDiff ℝ 1` projection `P` and `φ : TangentC1Curve T P γStar`, the ambient
velocity `φ'` equals `(P ∘ γStar)' φ + P(γStar) φ'` pointwise on `Set.uIcc 0 T` (for `T ≠ 0`). -/
theorem tangentC1Curve_deriv_eq {T : ℝ} (hT : T ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P) (γStar : C1Curve T E)
    (φ : TangentC1Curve T P γStar) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) T) :
    fderiv ℝ P (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVel γStar) t)
        (extUicc (c1CurveVal φ.1) t) +
      P (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVel φ.1) t) =
      extUicc (c1CurveVel φ.1) t ∧
    P (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ.1) t) =
      extUicc (c1CurveVal φ.1) t := by
  obtain ⟨γ₀, hγ₀, hγ₀_eq⟩ := γStar.2
  obtain ⟨φ₀, hφ₀, hφ₀_eq⟩ := φ.1.2
  have hTan : ∀ s ∈ Set.uIcc (0 : ℝ) T, P (γ₀ s) (φ₀ s) = φ₀ s := fun s hs ↦ by
    have hPφ := φ.2 ⟨s, hs⟩
    rwa [c1CurveVal, c1CurveVal, (hγ₀_eq ⟨s, hs⟩).1, (hφ₀_eq ⟨s, hs⟩).1] at hPφ
  have hDiff : HasDerivAt (fun s ↦ P (γ₀ s) (φ₀ s))
      (fderiv ℝ P (γ₀ t) (deriv γ₀ t) (φ₀ t) + P (γ₀ t) (deriv φ₀ t)) t :=
    ((hP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hγ₀.differentiable one_ne_zero t).hasDerivAt).clm_apply
      (hφ₀.differentiable one_ne_zero t).hasDerivAt
  have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) T) :=
    uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hT))
  have hd : fderiv ℝ P (γ₀ t) (deriv γ₀ t) (φ₀ t) + P (γ₀ t) (deriv φ₀ t) = deriv φ₀ t := by
    rw [← hDiff.hasDerivWithinAt.derivWithin (huniq.uniqueDiffWithinAt ht),
      ← (hφ₀.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin
        (huniq.uniqueDiffWithinAt ht)]
    exact derivWithin_congr hTan (hTan t ht)
  simp only [extUicc_of_mem _ ht, c1CurveVal, c1CurveVel, (hγ₀_eq ⟨t, ht⟩).1, (hγ₀_eq ⟨t, ht⟩).2,
    (hφ₀_eq ⟨t, ht⟩).1, (hφ₀_eq ⟨t, ht⟩).2, hd, hTan t ht, and_self]

end C1CurveSpace

end Papers.arxiv_2507_13836
