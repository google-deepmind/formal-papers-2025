module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12804.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Pohozaev Flux Constancy, Radial-Angular Equipartition, and the Unit Radial Benchmark

Establishes the radial constancy of the planar Pohozaev flux for smooth harmonic maps on punctured
disks, its vanishing and spherical `L²` radial-angular equipartition under an asymptotic flux
sequence, and the explicit non-removable benchmark map `x ↦ x / ‖x‖` into the unit circle `S¹` in
standard Lean axioms for Changyou Wang, *"A remark on isolated removable singularity of
harmonic maps in dimension two"* (`arXiv:2503.12804`):

1. **Vector-valued Pohozaev flux constancy**: if `U : ℝ² → ℝ^L` is `C²` on `B_R(0) \ {0}` and
   `vecLaplacian U x` is pointwise orthogonal to the Euler radial derivative `DU(x)(x)`, then
   `pohozaevFlux U` is constant on `(0, R)`.
2. **Pohozaev flux constancy for punctured-disk harmonic maps**: for any boundaryless smooth
   Riemannian manifold `N` isometrically embedded in `ℝ^L` via `ι` and any smooth harmonic map
   `u : B_R(0) \ {0} → N`, `r ↦ pohozaevFlux (ι ∘ u) r` is constant on `(0, R)`.
3. **Vanishing Pohozaev flux and spherical `L²` equipartition**: if `pohozaevFlux U` is constant on
   `(0, R)` and tends to `0` along a sequence `r_i → 0⁺`, then `pohozaevFlux U r = 0` for all
   `r ∈ (0, R)` and the radial and angular energy densities on `∂B_r(0)` each equal half of the
   total spherical gradient energy `∫_{∂B_r(0)} |∇U|² dμHE[1]`.
4. **Unit radial benchmark `x ↦ x / ‖x‖`**: `unitRadialMap : ℝ² → S¹` is smooth and harmonic away
   from the origin, satisfies `|∇d(x)|² = 1 / ‖x‖²` and `|∇d(x)| = 1 / ‖x‖` for `x ≠ 0`, has
   infinite Dirichlet energy on `B_1(0)`, admits no extension continuous at `0`, and has constant
   nonzero Pohozaev flux `-2π` on `(0, ∞)`.

## Main declarations

* `Papers.«arxiv-2503.12804».pohozaevFlux_eq_of_vecLaplacian_inner_fderiv_self_eq_zero`.
* `Papers.«arxiv-2503.12804».pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall`,
  `Papers.«arxiv-2503.12804».exists_const_pohozaevFlux_of_isHarmonicMapOn_puncturedBall`.
* `Papers.«arxiv-2503.12804».pohozaevFlux_eq_zero_of_const_of_tendsto_zero`,
  `Papers.«arxiv-2503.12804».pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall`,
  `Papers.«arxiv-2503.12804».setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq`,
  `Papers.«arxiv-2503.12804».setIntegral_sphere_radialDeriv_sq_eq_one_div_sq_mul_angularDeriv_sq`,
  `Papers.«arxiv-2503.12804».setIntegral_sphere_radialDeriv_sq_eq_half_gradSq`,
  `Papers.«arxiv-2503.12804».setIntegral_sphere_angularDeriv_sq_div_eq_half_gradSq`.
* `Papers.«arxiv-2503.12804».unitRadialMap`,
  `Papers.«arxiv-2503.12804».unitRadialMap_def`,
  `Papers.«arxiv-2503.12804».unitRadialMap_coe_of_ne_zero`,
  `Papers.«arxiv-2503.12804».contMDiffOn_unitRadialMap`,
  `Papers.«arxiv-2503.12804».isHarmonicMapAt_unitRadialMap`,
  `Papers.«arxiv-2503.12804».gradSq_unitRadialMap`,
  `Papers.«arxiv-2503.12804».gradNorm_unitRadialMap`,
  `Papers.«arxiv-2503.12804».lintegral_ball_gradSq_unitRadialMap_eq_top`,
  `Papers.«arxiv-2503.12804».not_integrableOn_ball_gradSq_unitRadialMap`,
  `Papers.«arxiv-2503.12804».not_exists_continuousAt_zero_extension_unitRadialMap`,
  `Papers.«arxiv-2503.12804».pohozaevFlux_unitRadialMap`.

## Source correspondence

* `main.tex`:
  * Lemma 2.1 (`\label{equal-dist1}`, `\eqref{equal-dist2}`):
    `pohozaevFlux_eq_of_vecLaplacian_inner_fderiv_self_eq_zero`,
    `pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall`,
    `exists_const_pohozaevFlux_of_isHarmonicMapOn_puncturedBall`.
  * `\eqref{equal-dist0}` and `\eqref{equal-dist3}`:
    `pohozaevFlux_eq_zero_of_const_of_tendsto_zero`,
    `pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall`,
    `setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq`,
    `setIntegral_sphere_radialDeriv_sq_eq_one_div_sq_mul_angularDeriv_sq`,
    `setIntegral_sphere_radialDeriv_sq_eq_half_gradSq`,
    `setIntegral_sphere_angularDeriv_sq_div_eq_half_gradSq`.
  * Section 1 benchmark `d(x) = x / |x|` and Remark 2.2:
    `unitRadialMap`, `contMDiffOn_unitRadialMap`, `isHarmonicMapAt_unitRadialMap`,
    `gradSq_unitRadialMap`, `gradNorm_unitRadialMap`,
    `lintegral_ball_gradSq_unitRadialMap_eq_top`,
    `not_integrableOn_ball_gradSq_unitRadialMap`,
    `not_exists_continuousAt_zero_extension_unitRadialMap`,
    `pohozaevFlux_unitRadialMap`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_12804

open Bundle Complex Filter Function InnerProductSpace Laplacian Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold Real Topology

/-! ### 1. Vector-Valued Planar Pohozaev Flux Constancy -/

private lemma isOpen_puncturedBall (R : ℝ) :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}) :=
  Metric.isOpen_ball.sdiff isClosed_singleton

private lemma polarPoint_mem_puncturedBall {R r : ℝ} (hr : r ∈ Set.Ioo 0 R) (θ : ℝ) :
    polarPoint r θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0} := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_polarPoint hr.1.le]
    exact hr.2
  · exact norm_ne_zero_iff.mp (by rw [norm_polarPoint hr.1.le]; exact hr.1.ne')

private lemma planeToComplex_symm_mem_puncturedBall_of_mem_closedAnnulus {R r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo 0 R) (hr₂ : r₂ ∈ Set.Ioo 0 R) {z : ℂ}
    (hz : z ∈ TauCeti.PDE.closedAnnulus 0 r₁ r₂) :
    planeToComplex.symm z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0} := by
  rw [TauCeti.PDE.mem_closedAnnulus_iff, sub_zero] at hz
  have hnorm : ‖planeToComplex.symm z‖ = ‖z‖ := planeToComplex.symm.norm_map z
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, hnorm]
    exact lt_of_le_of_lt hz.2 hr₂.2
  · exact norm_ne_zero_iff.mp (by rw [hnorm]; exact (lt_of_lt_of_le hr₁.1 hz.1).ne')

private lemma pohozaevFlux_eq_of_le {L : ℕ} {R : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (horth : ∀ x ∈ Metric.ball 0 R \ {0}, ⟪vecLaplacian U x, fderiv ℝ U x x⟫_ℝ = 0)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 R) (hr₂ : r₂ ∈ Set.Ioo 0 R) (hr₁₂ : r₁ ≤ r₂) :
    pohozaevFlux U r₁ = pohozaevFlux U r₂ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R \ {0}
  have hS_open : IsOpen S := isOpen_puncturedBall R
  let S_c : Set ℂ := planeToComplex.symm ⁻¹' S
  have hSc_open : IsOpen S_c := hS_open.preimage planeToComplex.symm.continuous
  let u_c : Fin L → ℂ → ℝ := fun ℓ z ↦ U (planeToComplex.symm z) ℓ
  have hu_c_cd (ℓ : Fin L) : ContDiffOn ℝ 2 (u_c ℓ) S_c :=
    (EuclideanSpace.proj ℓ).contDiff.comp_contDiffOn
      (hU.comp planeToComplex.symm.toContinuousLinearMap.contDiff.contDiffOn fun _ hz ↦ hz)
  have hann_sub : TauCeti.PDE.closedAnnulus 0 r₁ r₂ ⊆ S_c :=
    fun _ hz ↦ planeToComplex_symm_mem_puncturedBall_of_mem_closedAnnulus hr₁ hr₂ hz
  have hu_c_at (ℓ : Fin L) (z : ℂ) (hz : z ∈ TauCeti.PDE.closedAnnulus 0 r₁ r₂) :
      ContDiffAt ℝ 2 (u_c ℓ) z :=
    (hu_c_cd ℓ).contDiffAt (hSc_open.mem_nhds (hann_sub hz))
  have hint_ann (ℓ : Fin L) : IntegrableOn
      (fun z ↦ Δ (u_c ℓ) z * TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) z)
      (TauCeti.PDE.closedAnnulus 0 r₁ r₂) := by
    have hcont_lap : ContinuousOn (Δ (u_c ℓ)) S_c := (hu_c_cd ℓ).continuousOn_laplacian hSc_open
    have hcont_fd : ContinuousOn (fderiv ℝ (u_c ℓ)) S_c :=
      (hu_c_cd ℓ).continuousOn_fderiv_of_isOpen hSc_open (by norm_num)
    have hcont_rad : ContinuousOn (TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ)) S_c := by
      have heq : TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) = fun z ↦ fderiv ℝ (u_c ℓ) z (z - 0) :=
        funext (TauCeti.PDE.centeredRadialDeriv_def 0 (u_c ℓ))
      rw [heq]
      exact hcont_fd.clm_apply (continuousOn_id.sub continuousOn_const)
    exact ((hcont_lap.mul hcont_rad).mono hann_sub).integrableOn_compact
      (TauCeti.PDE.isCompact_closedAnnulus 0 r₁ r₂)
  have hbdry_int {r : ℝ} (hr : r ∈ Set.Ioo 0 R) (ℓ : Fin L) : IntervalIntegrable
      (fun θ ↦ TauCeti.PDE.pohozaevBdryIntegrand 0 (u_c ℓ) (u_c ℓ) r θ)
      volume (-Real.pi) Real.pi := by
    have hcm_cont : Continuous (circleMap 0 r) := by
      have hcm_eq : circleMap 0 r = planeToComplex ∘ polarPoint r :=
        funext fun θ ↦ (planeToComplex_polarPoint r θ).symm
      rw [hcm_eq]
      exact planeToComplex.continuous.comp (continuous_polarPoint r)
    have hcm_mem (θ : ℝ) : circleMap 0 r θ ∈ S_c := by
      rw [← planeToComplex_polarPoint]
      change planeToComplex.symm (planeToComplex (polarPoint r θ)) ∈ S
      rw [planeToComplex.symm_apply_apply]
      exact polarPoint_mem_puncturedBall hr θ
    have hcont_fd : Continuous fun θ ↦ fderiv ℝ (u_c ℓ) (circleMap 0 r θ) :=
      ((hu_c_cd ℓ).continuousOn_fderiv_of_isOpen hSc_open (by norm_num)).comp_continuous
        hcm_cont hcm_mem
    have hcont_bdry : Continuous
        (fun θ ↦ TauCeti.PDE.pohozaevBdryIntegrand 0 (u_c ℓ) (u_c ℓ) r θ) := by
      simp_rw [TauCeti.PDE.pohozaevBdryIntegrand_def]
      have h0 : Continuous fun θ ↦ fderiv ℝ (u_c ℓ) (circleMap 0 r θ) (circleMap 0 r θ) :=
        hcont_fd.clm_apply hcm_cont
      have h1 : Continuous fun θ ↦ fderiv ℝ (u_c ℓ) (circleMap 0 r θ) 1 :=
        hcont_fd.clm_apply continuous_const
      have hI : Continuous fun θ ↦ fderiv ℝ (u_c ℓ) (circleMap 0 r θ) I :=
        hcont_fd.clm_apply continuous_const
      exact ((continuous_const.mul h0).mul h0).sub
        (continuous_const.mul ((h1.mul h1).add (hI.mul hI)))
    exact hcont_bdry.intervalIntegrable _ _
  have hbdry_sum {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
      (∑ ℓ : Fin L, ∫ θ in -Real.pi..Real.pi,
        TauCeti.PDE.pohozaevBdryIntegrand 0 (u_c ℓ) (u_c ℓ) r θ) = pohozaevFlux U r := by
    rw [← intervalIntegral.integral_finsetSum (fun ℓ _ ↦ hbdry_int hr ℓ)]
    have hcongr : (fun θ ↦ ∑ ℓ : Fin L,
          TauCeti.PDE.pohozaevBdryIntegrand 0 (u_c ℓ) (u_c ℓ) r θ) =
        fun θ ↦ r ^ 2 * (‖radialDeriv U (polarPoint r θ)‖ ^ 2 -
          ‖angularDeriv U (polarPoint r θ)‖ ^ 2 / r ^ 2) := by
      ext θ
      have hdiff : DifferentiableAt ℝ U (polarPoint r θ) :=
        (hU.contDiffAt (hS_open.mem_nhds (polarPoint_mem_puncturedBall hr θ))).differentiableAt
          (by norm_num)
      exact sum_pohozaevBdryIntegrand_eq U hr.1 θ hdiff
    rw [hcongr, intervalIntegral.integral_const_mul, ← pohozaevFlux_eq_intervalIntegral U hr.1]
  have hpoh_sum :
      (∑ ℓ : Fin L, 2 * ∫ z in TauCeti.PDE.closedAnnulus 0 r₁ r₂,
        Δ (u_c ℓ) z * TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) z) =
      pohozaevFlux U r₂ - pohozaevFlux U r₁ := by
    simp_rw [TauCeti.PDE.integral_annulus_laplacian_mul_radialDeriv_self hr₁.1.le hr₁₂ (hu_c_at _)]
    rw [Finset.sum_sub_distrib, hbdry_sum hr₂, hbdry_sum hr₁]
  have hlhs_zero :
      (∑ ℓ : Fin L, 2 * ∫ z in TauCeti.PDE.closedAnnulus 0 r₁ r₂,
        Δ (u_c ℓ) z * TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) z) = 0 := by
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun ℓ _ ↦ hint_ann ℓ)]
    have hint_zero : EqOn
        (fun z ↦ ∑ ℓ : Fin L, Δ (u_c ℓ) z * TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) z)
        0 (TauCeti.PDE.closedAnnulus 0 r₁ r₂) := fun z hz ↦ by
      set x := planeToComplex.symm z
      have hxS : x ∈ S := hann_sub hz
      have hU_diff : DifferentiableAt ℝ U x :=
        (hU.contDiffAt (hS_open.mem_nhds hxS)).differentiableAt (by norm_num)
      have hlap (ℓ : Fin L) : Δ (u_c ℓ) z = vecLaplacian U x ℓ := by
        have hcomp : u_c ℓ = (fun y ↦ U y ℓ) ∘ planeToComplex.symm := rfl
        rw [hcomp, congrFun
          (TauCeti.laplacian_comp_linearIsometryEquiv_right planeToComplex.symm
            (fun y ↦ U y ℓ)) z,
          Function.comp_apply, vecLaplacian_apply]
      have hrad (ℓ : Fin L) : TauCeti.PDE.centeredRadialDeriv 0 (u_c ℓ) z = fderiv ℝ U x x ℓ := by
        rw [TauCeti.PDE.centeredRadialDeriv_def, sub_zero]
        have h1 := (EuclideanSpace.proj ℓ).hasFDerivAt.comp x hU_diff.hasFDerivAt
        have h2 := h1.comp z planeToComplex.symm.toContinuousLinearMap.hasFDerivAt
        exact (DFunLike.congr_fun h2.fderiv z).trans (by simp [x])
      simp_rw [hlap, hrad]
      have hinner := horth x hxS
      rw [PiLp.inner_apply] at hinner
      simpa [mul_comm] using hinner
    rw [setIntegral_congr_fun (TauCeti.PDE.measurableSet_closedAnnulus 0 r₁ r₂) hint_zero]
    simp
  linarith

/-- **Vector-valued planar Pohozaev flux constancy**: if `U : ℝ² → ℝ^L` is `C²` on the punctured
disk `B_R(0) \ {0}` and `vecLaplacian U x` is pointwise orthogonal to `DU(x)(x)`, then
`pohozaevFlux U` takes the same value at any two radii in `(0, R)`. -/
theorem pohozaevFlux_eq_of_vecLaplacian_inner_fderiv_self_eq_zero {L : ℕ} {R : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (horth : ∀ x ∈ Metric.ball 0 R \ {0}, ⟪vecLaplacian U x, fderiv ℝ U x x⟫_ℝ = 0)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 R) (hr₂ : r₂ ∈ Set.Ioo 0 R) :
    pohozaevFlux U r₁ = pohozaevFlux U r₂ := by
  rcases le_total r₁ r₂ with hle | hle
  · exact pohozaevFlux_eq_of_le hU horth hr₁ hr₂ hle
  · exact (pohozaevFlux_eq_of_le hU horth hr₂ hr₁ hle).symm

/-! ### 2. Pohozaev Flux Constancy for Punctured-Disk Harmonic Maps -/

section HarmonicMapFlux

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [I_N.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Pohozaev flux constancy for punctured-disk harmonic maps**: for an isometric embedding
`ι : N → ℝ^L` of a boundaryless smooth Riemannian manifold `N` and a smooth harmonic map
`u : B_R(0) \ {0} → N`, the radial-angular flux `pohozaevFlux (ι ∘ u)` is constant on `(0, R)`. -/
theorem pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → N}
    (hu_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u (Metric.ball 0 R \ {0}))
    (hu_harm : ∀ x ∈ Metric.ball 0 R \ {0},
      TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 R) (hr₂ : r₂ ∈ Set.Ioo 0 R) :
    pohozaevFlux (ι ∘ u) r₁ = pohozaevFlux (ι ∘ u) r₂ := by
  have hS_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0}) :=
    isOpen_puncturedBall R
  have hU_cd : ContDiffOn ℝ 2 (ι ∘ u) (Metric.ball 0 R \ {0}) :=
    (contMDiffOn_iff_contDiffOn.mp (hι.contMDiff.comp_contMDiffOn hu_smooth)).of_le (by simp)
  refine pohozaevFlux_eq_of_vecLaplacian_inner_fderiv_self_eq_zero hU_cd (fun x hx ↦ ?_) hr₁ hr₂
  have hu_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x :=
    (hu_smooth.contMDiffAt (hS_open.mem_nhds hx)).of_le (by simp)
  have hdf : fderiv ℝ (ι ∘ u) x x =
      NormedSpace.fromTangentSpace (ι (u x))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x x)) := by
    have hm := mvfderiv_comp_apply x
      ((hι.contMDiff (u x)).mdifferentiableAt (by simp))
      (hu_at.mdifferentiableAt (by norm_num))
      (x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    rwa [mvfderiv_eq_fderiv] at hm
  rw [hdf]
  exact (isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero hι hu_at).mp (hu_harm x hx)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x x)

/-- Existence of a single constant value `c : ℝ` attained by `pohozaevFlux (ι ∘ u) r` for all
`r ∈ (0, R)` when `u : B_R(0) \ {0} → N` is a smooth harmonic map. -/
theorem exists_const_pohozaevFlux_of_isHarmonicMapOn_puncturedBall {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → N}
    (hu_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u (Metric.ball 0 R \ {0}))
    (hu_harm : ∀ x ∈ Metric.ball 0 R \ {0},
      TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) :
    ∃ c : ℝ, ∀ r ∈ Set.Ioo 0 R, pohozaevFlux (ι ∘ u) r = c := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun _ hr ↦ False.elim (by linarith [hr.1, hr.2])⟩
  · refine ⟨pohozaevFlux (ι ∘ u) (R / 2), fun r hr ↦ ?_⟩
    exact pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall hι hu_smooth hu_harm hr
      ⟨by linarith, by linarith⟩

end HarmonicMapFlux

/-! ### 3. Vanishing Pohozaev Flux and Radial-Angular `L²` Equipartition -/

section VanishingAndEquipartition

/-- If `pohozaevFlux U` is constant on `(0, R)` and tends to `0` along a sequence `r_seq → 0⁺`,
then `pohozaevFlux U r = 0` for every `r ∈ (0, R)`. -/
theorem pohozaevFlux_eq_zero_of_const_of_tendsto_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ}
    {U : EuclideanSpace ℝ (Fin 2) → F}
    (hconst : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Set.Ioo 0 R → r₂ ∈ Set.Ioo 0 R →
      pohozaevFlux U r₁ = pohozaevFlux U r₂)
    (htend : ∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
      Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun i ↦ pohozaevFlux U (r_seq i)) Filter.atTop (nhds 0)) :
    ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0 := by
  intro r hr
  obtain ⟨r_seq, hr_pos, hr_zero, hflux_zero⟩ := htend
  have hR_pos : (0 : ℝ) < R := lt_trans hr.1 hr.2
  have hev : (fun i ↦ pohozaevFlux U (r_seq i)) =ᶠ[Filter.atTop] fun _ ↦ pohozaevFlux U r := by
    filter_upwards [hr_zero.eventually (isOpen_Iio.mem_nhds hR_pos)] with i hiR
    exact hconst ⟨hr_pos i, hiR⟩ hr
  exact tendsto_nhds_unique tendsto_const_nhds (hflux_zero.congr' hev)

/-- If `u : B_R(0) \ {0} → N` is a smooth harmonic map whose Pohozaev flux tends to `0` along a
sequence of positive radii converging to `0`, then `pohozaevFlux (ι ∘ u) r = 0` for all
`r ∈ (0, R)`. -/
theorem pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [I_N.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {L : ℕ} {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → N}
    (hu_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u (Metric.ball 0 R \ {0}))
    (hu_harm : ∀ x ∈ Metric.ball 0 R \ {0},
      TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x)
    (htend : ∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
      Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun i ↦ pohozaevFlux (ι ∘ u) (r_seq i)) Filter.atTop (nhds 0)) :
    ∀ r ∈ Set.Ioo 0 R, pohozaevFlux (ι ∘ u) r = 0 :=
  pohozaevFlux_eq_zero_of_const_of_tendsto_zero
    (pohozaevFlux_eq_of_isHarmonicMapOn_puncturedBall hι hu_smooth hu_harm) htend

section SphereEquipartition

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma integrableOn_sphere_radialDeriv_sq {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    IntegrableOn (fun x ↦ ‖radialDeriv U x‖ ^ 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) μHE[1] := by
  rw [integrableOn_sphere_iff_intervalIntegrable_polarPoint hr.1]
  have hfd : Continuous fun θ ↦ fderiv ℝ U (polarPoint r θ) :=
    (hU.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall R) le_rfl).comp_continuous
      (continuous_polarPoint r) (polarPoint_mem_puncturedBall hr)
  have hrad : (fun θ ↦ ‖radialDeriv U (polarPoint r θ)‖ ^ 2) =
      fun θ ↦ ‖fderiv ℝ U (polarPoint r θ) (polarPoint 1 θ)‖ ^ 2 := by
    ext θ
    rw [radialDeriv_def, unitRadial_polarPoint hr.1 θ]
  rw [hrad]
  exact ((hfd.clm_apply (continuous_polarPoint 1)).norm.pow 2).intervalIntegrable _ _

private lemma integrableOn_sphere_angularDeriv_sq {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    IntegrableOn (fun x ↦ ‖angularDeriv U x‖ ^ 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) μHE[1] := by
  rw [integrableOn_sphere_iff_intervalIntegrable_polarPoint hr.1]
  have hfd : Continuous fun θ ↦ fderiv ℝ U (polarPoint r θ) :=
    (hU.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall R) le_rfl).comp_continuous
      (continuous_polarPoint r) (polarPoint_mem_puncturedBall hr)
  have hang : (fun θ ↦ ‖angularDeriv U (polarPoint r θ)‖ ^ 2) =
      fun θ ↦ ‖fderiv ℝ U (polarPoint r θ) (rot90 (polarPoint r θ))‖ ^ 2 := by
    ext θ
    rw [angularDeriv_def]
  rw [hang]
  exact ((hfd.clm_apply (rot90.continuous.comp
    (continuous_polarPoint r))).norm.pow 2).intervalIntegrable _ _

private lemma setIntegral_sphere_gradSq_eq_add {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1] =
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ‖radialDeriv U x‖ ^ 2 ∂μHE[1]) +
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        (‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1]) := by
  have heq : EqOn (gradSq U)
      (fun x ↦ ‖radialDeriv U x‖ ^ 2 + ‖angularDeriv U x‖ ^ 2 / r ^ 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := fun x hx ↦ by
    have hnorm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.1.ne')
    rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq U hx0, hnorm]
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet heq,
    integral_add (integrableOn_sphere_radialDeriv_sq hr hU)
      ((integrableOn_sphere_angularDeriv_sq hr hU).div_const (r ^ 2))]

/-- **Spherical `L²` radial-angular equipartition**: when `U` is `C¹` on `B_R(0) \ {0}` and
`pohozaevFlux U r = 0` at `r ∈ (0, R)`, the radial and angular energy integrals on `∂B_r(0)`
coincide. -/
theorem setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hflux : pohozaevFlux U r = 0) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ‖radialDeriv U x‖ ^ 2 ∂μHE[1] =
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        (‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1] := by
  rw [pohozaevFlux_def] at hflux
  have hint_zero : ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
      (‖radialDeriv U x‖ ^ 2 - ‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1] = 0 :=
    (mul_eq_zero.mp hflux).resolve_left hr.1.ne'
  rw [integral_sub (integrableOn_sphere_radialDeriv_sq hr hU)
    ((integrableOn_sphere_angularDeriv_sq hr hU).div_const (r ^ 2))] at hint_zero
  exact sub_eq_zero.mp hint_zero

/-- Factored form `(1 / r ^ 2) * ∫_{∂B_r(0)} ‖angularDeriv U x‖ ^ 2 dμHE[1]` of the spherical
radial-angular `L²` equipartition identity. -/
theorem setIntegral_sphere_radialDeriv_sq_eq_one_div_sq_mul_angularDeriv_sq
    {R r : ℝ} (hr : r ∈ Set.Ioo 0 R) {U : EuclideanSpace ℝ (Fin 2) → F}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) (hflux : pohozaevFlux U r = 0) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ‖radialDeriv U x‖ ^ 2 ∂μHE[1] =
      (1 / r ^ 2) * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        ‖angularDeriv U x‖ ^ 2 ∂μHE[1] := by
  rw [setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq hr hU hflux, ← integral_const_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ ↦ ?_
  ring

/-- When `pohozaevFlux U r = 0` at `r ∈ (0, R)`, the radial `L²` energy on `∂B_r(0)` equals half of
the total spherical gradient energy `∫_{∂B_r(0)} gradSq U dμHE[1]`. -/
theorem setIntegral_sphere_radialDeriv_sq_eq_half_gradSq {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hflux : pohozaevFlux U r = 0) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, ‖radialDeriv U x‖ ^ 2 ∂μHE[1] =
      (1 / 2 : ℝ) *
        ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1] := by
  have heq := setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq hr hU hflux
  have hadd := setIntegral_sphere_gradSq_eq_add hr hU
  linarith

/-- When `pohozaevFlux U r = 0` at `r ∈ (0, R)`, the normalized angular `L²` energy on `∂B_r(0)`
equals half of the total spherical gradient energy `∫_{∂B_r(0)} gradSq U dμHE[1]`. -/
theorem setIntegral_sphere_angularDeriv_sq_div_eq_half_gradSq {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : EuclideanSpace ℝ (Fin 2) → F} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hflux : pohozaevFlux U r = 0) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        (‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1] =
      (1 / 2 : ℝ) *
        ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1] := by
  rw [← setIntegral_sphere_radialDeriv_sq_eq_angularDeriv_sq hr hU hflux]
  exact setIntegral_sphere_radialDeriv_sq_eq_half_gradSq hr hU hflux

end SphereEquipartition

end VanishingAndEquipartition

/-! ### 4. Unit Radial Benchmark `d(x) = x / ‖x‖` into `S¹` -/

section UnitRadialBenchmark

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  IsManifold.of_le (n := ω) le_top

local instance : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

/-- Planar unit radial map `x ↦ x / ‖x‖` into the round unit circle `S¹ ⊂ ℝ²` (sending `0` to
`!₂[1, 0]`). -/
def unitRadialMap (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  if hx : x = 0 then
    ⟨!₂[1, 0], by
      have h10 : !₂[(1 : ℝ), 0] = polarPoint 1 0 := by
        ext i; fin_cases i <;> simp [polarPoint_def]
      rw [h10]
      exact polarPoint_mem_sphere zero_le_one 0⟩
  else ⟨unitRadial x, mem_sphere_zero_iff_norm.mpr (norm_unitRadial hx)⟩

/-- Unfolded formula for `unitRadialMap`. -/
theorem unitRadialMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitRadialMap x =
      if hx : x = 0 then
        ⟨!₂[1, 0], by
          have h10 : !₂[(1 : ℝ), 0] = polarPoint 1 0 := by
            ext i; fin_cases i <;> simp [polarPoint_def]
          rw [h10]
          exact polarPoint_mem_sphere zero_le_one 0⟩
      else ⟨unitRadial x, mem_sphere_zero_iff_norm.mpr (norm_unitRadial hx)⟩ := rfl

/-- Away from the origin, `unitRadialMap x` coerces in `ℝ²` to `unitRadial x = ‖x‖⁻¹ • x`. -/
theorem unitRadialMap_coe_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (unitRadialMap x : EuclideanSpace ℝ (Fin 2)) = unitRadial x := by
  simp [unitRadialMap, hx]

private lemma contMDiffAt_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ unitRadialMap x := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let y₀ : U := ⟨x, hx⟩
  have hnorm := TauCeti.contMDiff_normalize_sphere
    (E := EuclideanSpace ℝ (Fin 2)) (m := ∞) (n := 1) y₀
  have hfun : (unitRadialMap ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin 2))) =
      fun z : U ↦ (⟨NormedSpace.normalize (z : EuclideanSpace ℝ (Fin 2)),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 z.2)⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext z i
    change ((unitRadialMap z.1 : EuclideanSpace ℝ (Fin 2)) i) =
      (NormedSpace.normalize (z : EuclideanSpace ℝ (Fin 2))) i
    rw [unitRadialMap_coe_of_ne_zero z.2, unitRadial_def, NormedSpace.normalize]
  rw [← hfun] at hnorm
  exact contMDiffAt_subtype_iff.mp hnorm

/-- `unitRadialMap` is smooth (`C^∞`) on the punctured plane `ℝ² \ {0}`. -/
theorem contMDiffOn_unitRadialMap :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ unitRadialMap ({0}ᶜ) :=
  fun _ hx ↦ (contMDiffAt_unitRadialMap hx).contMDiffWithinAt

private lemma eventuallyEq_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (Subtype.val ∘ unitRadialMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x]
      fun y ↦ ‖y‖⁻¹ • y := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  rw [Function.comp_apply, unitRadialMap_coe_of_ne_zero hy, unitRadial_def]

private lemma hasFDerivAt_inv_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
      (-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
  have h1d : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (-(2 * ‖x‖ ^ 3)⁻¹) (‖x‖ ^ 2) := by
    refine ((Real.hasDerivAt_sqrt hsq_pos.ne').inv
      (Real.sqrt_pos.mpr hsq_pos).ne').congr_deriv ?_
    rw [Real.sqrt_sq hnx.le]
    field_simp [hnx.ne']
  have hcomp := h1d.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfun : ((fun t : ℝ ↦ (Real.sqrt t)⁻¹) ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
      fun y ↦ ‖y‖⁻¹ := by
    ext y
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp [hnx.ne']
  ring

private lemma hasFDerivAt_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (Subtype.val ∘ unitRadialMap :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (‖x‖ ^ 3)⁻¹ • (innerSL ℝ x).smulRight x) x := by
  have hsmul := (hasFDerivAt_inv_norm hx).smul (hasFDerivAt_id x)
  refine (hsmul.congr_of_eventuallyEq (eventuallyEq_coe_unitRadialMap hx)).congr_fderiv ?_
  ext v i
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, id_eq]
  ring

private lemma radialDeriv_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    radialDeriv (Subtype.val ∘ unitRadialMap) x = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [radialDeriv_def, (hasFDerivAt_coe_unitRadialMap hx).fderiv, unitRadial_def, map_smul]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_smul]
  have hcancel : ‖x‖⁻¹ - (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 2 = 0 := by
    field_simp [hnx]
    ring
  rw [← sub_smul, hcancel, zero_smul, smul_zero]

private lemma angularDeriv_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    angularDeriv (Subtype.val ∘ unitRadialMap) x = ‖x‖⁻¹ • rot90 x := by
  rw [angularDeriv_def, (hasFDerivAt_coe_unitRadialMap hx).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_self_rot90, zero_smul, smul_zero,
    sub_zero]

private lemma norm_angularDeriv_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖angularDeriv (Subtype.val ∘ unitRadialMap) x‖ = 1 := by
  rw [angularDeriv_coe_unitRadialMap hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    norm_rot90, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma vecLaplacian_coe_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    vecLaplacian (Subtype.val ∘ unitRadialMap) x = -(‖x‖ ^ 3)⁻¹ • x := by
  set V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Subtype.val ∘ unitRadialMap
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hV_cd : ContDiffAt ℝ 2 V x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiff_coe_sphere (m := 2) (unitRadialMap x)).comp x
        ((contMDiffAt_unitRadialMap hx).of_le (by simp))))
  have hD1_diff : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [vecLaplacian_eq_laplacian hV_cd,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hD1_diff]
  have hinv3' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ ^ 3)
      ((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_inv_norm hx).pow 3).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, inv_pow]
    field_simp [hnx]
    ring
  have hinv3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 3)⁻¹)
      ((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
    simpa only [inv_pow] using hinv3'
  have hterm (i : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ V y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
          (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        (-2 * (‖x‖ ^ 3)⁻¹ * x i) • (EuclideanSpace.basisFun (Fin 2) ℝ i) +
          (3 * (‖x‖ ^ 5)⁻¹ * x i ^ 2 - (‖x‖ ^ 3)⁻¹) • x := by
    set e := (EuclideanSpace.basisFun (Fin 2) ℝ i : EuclideanSpace ℝ (Fin 2))
    have he_inner (y : EuclideanSpace ℝ (Fin 2)) : ⟪e, y⟫_ℝ = y i := by
      simpa [e, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply y i).symm
    have he_self : e i = 1 := by
      simp [e, EuclideanSpace.basisFun_apply]
    have hev : (fun y ↦ fderiv ℝ V y e) =ᶠ[𝓝 x]
        fun y ↦ ‖y‖⁻¹ • e - ((‖y‖ ^ 3)⁻¹ * innerSL ℝ e y) • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      rw [(hasFDerivAt_coe_unitRadialMap hy).fderiv]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_comm y e, smul_smul]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ • e)
        ((-(‖x‖ ^ 3)⁻¹ • innerSL ℝ x).smulRight e) x :=
      (hasFDerivAt_inv_norm hx).smul_const e
    have hd2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖y‖ ^ 3)⁻¹ * innerSL ℝ e y) • y)
        ((((-3 * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x).smulRight (innerSL ℝ e x) +
            (‖x‖ ^ 3)⁻¹ • innerSL ℝ e).smulRight x +
          ((‖x‖ ^ 3)⁻¹ * innerSL ℝ e x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      ((hinv3.mul (innerSL ℝ e).hasFDerivAt).smul (hasFDerivAt_id x)).congr_fderiv (by
        ext v j
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
          Pi.mul_apply, smul_eq_mul, id_eq]
        ring)
    have hd := (hd1.sub hd2).congr_of_eventuallyEq hev
    rw [hd.fderiv]
    ext j
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_comm e x, he_inner, he_self,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx_decomp :
      x 0 • (EuclideanSpace.basisFun (Fin 2) ℝ 0 : EuclideanSpace ℝ (Fin 2)) +
        x 1 • (EuclideanSpace.basisFun (Fin 2) ℝ 1 : EuclideanSpace ℝ (Fin 2)) = x := by
    ext j
    fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  have hvec :
      ((-2 * (‖x‖ ^ 3)⁻¹ * x 0) •
          (EuclideanSpace.basisFun (Fin 2) ℝ 0 : EuclideanSpace ℝ (Fin 2)) +
        (3 * (‖x‖ ^ 5)⁻¹ * x 0 ^ 2 - (‖x‖ ^ 3)⁻¹) • x) +
      ((-2 * (‖x‖ ^ 3)⁻¹ * x 1) •
          (EuclideanSpace.basisFun (Fin 2) ℝ 1 : EuclideanSpace ℝ (Fin 2)) +
        (3 * (‖x‖ ^ 5)⁻¹ * x 1 ^ 2 - (‖x‖ ^ 3)⁻¹) • x) =
      (-4 * (‖x‖ ^ 3)⁻¹ + 3 * (‖x‖ ^ 5)⁻¹ * (x 0 ^ 2 + x 1 ^ 2)) • x := by
    calc _ = (-2 * (‖x‖ ^ 3)⁻¹) •
            (x 0 • (EuclideanSpace.basisFun (Fin 2) ℝ 0 : EuclideanSpace ℝ (Fin 2)) +
              x 1 • (EuclideanSpace.basisFun (Fin 2) ℝ 1 : EuclideanSpace ℝ (Fin 2))) +
          ((3 * (‖x‖ ^ 5)⁻¹ * x 0 ^ 2 - (‖x‖ ^ 3)⁻¹) +
            (3 * (‖x‖ ^ 5)⁻¹ * x 1 ^ 2 - (‖x‖ ^ 3)⁻¹)) • x := by
            rw [smul_add, smul_smul, smul_smul, add_smul]
            abel
      _ = (-4 * (‖x‖ ^ 3)⁻¹ + 3 * (‖x‖ ^ 5)⁻¹ * (x 0 ^ 2 + x 1 ^ 2)) • x := by
            rw [hx_decomp, ← add_smul]
            congr 1
            ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1, hvec, hnorm_sq]
  congr 1
  field_simp [hnx]
  ring

/-- `unitRadialMap : ℝ² → S¹` is a harmonic map at every nonzero point `x ∈ ℝ² \ {0}`. -/
theorem isHarmonicMapAt_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) unitRadialMap x := by
  set ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := Subtype.val
  have hι : TauCeti.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ι :=
    (TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 1).of_le le_top
  have hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) 2 unitRadialMap x :=
    (contMDiffAt_unitRadialMap hx).of_le (by simp)
  rw [isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero hι hu]
  intro w
  have hlap : vecLaplacian (ι ∘ unitRadialMap) x =
      (-(‖x‖ ^ 3)⁻¹ * ‖x‖) • (unitRadialMap x : EuclideanSpace ℝ (Fin 2)) := by
    rw [vecLaplacian_coe_unitRadialMap hx, ← smul_smul, unitRadialMap_coe_of_ne_zero hx,
      norm_smul_unitRadial]
  have hm : NormedSpace.fromTangentSpace (ι (unitRadialMap x))
      (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι (unitRadialMap x) w) =
      mvfderiv (𝓡 1) Subtype.val (unitRadialMap x) w := rfl
  rw [hlap, hm, real_inner_smul_left,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (unitRadialMap x) w, mul_zero]

/-- Squared Hilbert-Schmidt gradient norm `gradSq (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖ ^ 2`
for `x ≠ 0`. -/
theorem gradSq_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradSq (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖ ^ 2 := by
  rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq _ hx, radialDeriv_coe_unitRadialMap hx,
    norm_angularDeriv_coe_unitRadialMap hx, norm_zero]
  ring

/-- Hilbert-Schmidt gradient norm `gradNorm (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖` for
`x ≠ 0`. -/
theorem gradNorm_unitRadialMap {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradNorm (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradNorm_def, gradSq_unitRadialMap hx, one_div, Real.sqrt_inv, Real.sqrt_sq hnx.le, one_div]

private lemma lintegral_Ioo_two_pi_div_eq_top :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.pi / r) = ⊤ := by
  let I_seg : ℕ → Set ℝ := fun k ↦ Set.Ioc ((1 / 2 : ℝ) ^ (k + 2)) ((1 / 2 : ℝ) ^ (k + 1))
  have hmeas : ∀ k, MeasurableSet (I_seg k) := fun _ ↦ measurableSet_Ioc
  have hdisj_lt : ∀ {j k : ℕ}, j < k → Disjoint (I_seg j) (I_seg k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro r hrj hrk
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [hrj.1, hrk.2]
  have hdisj : Pairwise (Disjoint on I_seg) := fun j k hne ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hdisj_lt hlt
    · exact (hne rfl).elim
    · exact (hdisj_lt hgt).symm
  have hsub : (⋃ k : ℕ, I_seg k) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro r hr
    simp only [Set.mem_iUnion] at hr
    rcases hr with ⟨k, hrk⟩
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)
    have hle_half : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.le_add_left 1 k)
    exact ⟨lt_trans hpos hrk.1, lt_of_le_of_lt hrk.2 (by linarith)⟩
  have hseg_ge (k : ℕ) :
      ENNReal.ofReal Real.pi ≤ ∫⁻ r in I_seg k, ENNReal.ofReal (2 * Real.pi / r) := by
    have hle_on : ∀ r ∈ I_seg k,
        ENNReal.ofReal (2 * Real.pi * 2 ^ (k + 1)) ≤ ENNReal.ofReal (2 * Real.pi / r) := by
      intro r hr
      apply ENNReal.ofReal_le_ofReal
      have hr_pos : 0 < r := lt_trans (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)) hr.1
      rw [le_div_iff₀ hr_pos]
      have hrmul : r * (2 : ℝ) ^ (k + 1) ≤ 1 := by
        calc r * (2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
              gcongr
              exact hr.2
          _ = 1 := by rw [← mul_pow]; norm_num
      nlinarith [Real.pi_pos]
    have hmono := setLIntegral_mono' (μ := volume) (hmeas k) hle_on
    rw [setLIntegral_const, Real.volume_Ioc] at hmono
    have hlen : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 2) := by ring
    have hprod : (2 * Real.pi * (2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ (k + 2) = Real.pi := by
      rw [pow_succ (1 / 2 : ℝ) (k + 1), ← mul_assoc, mul_assoc (2 * Real.pi), ← mul_pow]
      norm_num
      ring
    rw [hlen, ← ENNReal.ofReal_mul (by positivity), hprod] at hmono
    exact hmono
  rw [eq_top_iff]
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal Real.pi :=
        (ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr Real.pi_pos).ne').symm
    _ ≤ ∑' k : ℕ, ∫⁻ r in I_seg k, ENNReal.ofReal (2 * Real.pi / r) :=
        tsum_le_tsum hseg_ge
    _ = ∫⁻ r in ⋃ k : ℕ, I_seg k, ENNReal.ofReal (2 * Real.pi / r) :=
        (lintegral_iUnion hmeas hdisj _).symm
    _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.pi / r) :=
        lintegral_mono_set hsub

/-- `unitRadialMap` has infinite Dirichlet energy on the unit disk `B_1(0) ⊂ ℝ²`. -/
theorem lintegral_ball_gradSq_unitRadialMap_eq_top :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ENNReal.ofReal (gradSq (Subtype.val ∘ unitRadialMap) x) = ⊤ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (gradSq (Subtype.val ∘ unitRadialMap) x)
  have hf_eq : f = fun x ↦
      if x = 0 then ENNReal.ofReal (gradSq (Subtype.val ∘ unitRadialMap) 0)
      else ENNReal.ofReal (1 / ‖x‖ ^ 2) := by
    ext x
    by_cases hx : x = 0
    · simp [f, hx]
    · simp [f, hx, gradSq_unitRadialMap hx]
  have hf_meas : Measurable f := by
    rw [hf_eq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.div (measurable_norm.pow_const 2)).ennreal_ofReal
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  have hpolar := TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin 2)) 1 hf_meas
  rw [hdim] at hpolar
  change ∫⁻ x in Metric.ball 0 1, f x = _
  rw [hpolar]
  have hslice : EqOn (fun r ↦ ∫⁻ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, f y ∂μHE[1])
      (fun r ↦ ENNReal.ofReal (2 * Real.pi / r)) (Set.Ioo 0 1) := fun r hr ↦ by
    dsimp only
    have hcongr : EqOn f (fun _ ↦ ENNReal.ofReal (1 / r ^ 2))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) := fun y hy ↦ by
      have hy_norm : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm.trans_ne hr.1.ne')
      simp only [f, gradSq_unitRadialMap hy0, hy_norm]
    have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / r ^ 2 : ℝ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) μHE[1] :=
      (integrableOn_sphere_iff_intervalIntegrable_polarPoint hr.1).mpr intervalIntegrable_const
    rw [setLIntegral_congr_fun isClosed_sphere.measurableSet hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_const (ae_of_all _ fun _ ↦ by positivity),
      setIntegral_sphere_eq_intervalIntegral_polarPoint hr.1, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    congr 1
    field_simp [hr.1.ne']
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice]
  exact lintegral_Ioo_two_pi_div_eq_top

/-- `gradSq (Subtype.val ∘ unitRadialMap)` is not integrable on the unit disk `B_1(0) ⊂ ℝ²`. -/
theorem not_integrableOn_ball_gradSq_unitRadialMap :
    ¬ IntegrableOn (gradSq (Subtype.val ∘ unitRadialMap))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  have heq : (fun x ↦ ‖gradSq (Subtype.val ∘ unitRadialMap) x‖ₑ) =
      fun x ↦ ENNReal.ofReal (gradSq (Subtype.val ∘ unitRadialMap) x) := by
    ext x
    exact Real.eNorm_eq_ofReal (gradSq_nonneg _ x)
  rw [heq, lintegral_ball_gradSq_unitRadialMap_eq_top] at hfin
  exact lt_irrefl ⊤ hfin

/-- The origin `0 ∈ ℝ²` is a non-removable singularity for `unitRadialMap`: no map `ℝ² → S¹`
agreeing with `unitRadialMap` on `ℝ² \ {0}` is continuous at `0`. -/
theorem not_exists_continuousAt_zero_extension_unitRadialMap :
    ¬ ∃ u_ext : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Set.EqOn u_ext unitRadialMap ({0}ᶜ) ∧ ContinuousAt u_ext 0 := by
  rintro ⟨u_ext, heq, hcont⟩
  let r_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos (n : ℕ) : 0 < r_seq n := by positivity
  have hr_tend : Filter.Tendsto r_seq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim (θ : ℝ) : (u_ext 0 : EuclideanSpace ℝ (Fin 2)) = polarPoint 1 θ := by
    have hpt_tend : Filter.Tendsto (fun n ↦ polarPoint (r_seq n) θ) Filter.atTop (nhds 0) := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) • polarPoint 1 θ := by simp
      rw [h0]
      simpa only [← polarPoint_eq_smul] using hr_tend.smul_const (polarPoint 1 θ)
    have hu_tend : Filter.Tendsto
        (fun n ↦ (u_ext (polarPoint (r_seq n) θ) : EuclideanSpace ℝ (Fin 2)))
        Filter.atTop (nhds (u_ext 0 : EuclideanSpace ℝ (Fin 2))) :=
      (continuous_subtype_val.tendsto (u_ext 0)).comp (hcont.tendsto.comp hpt_tend)
    have hconst_seq : (fun n ↦ (u_ext (polarPoint (r_seq n) θ) : EuclideanSpace ℝ (Fin 2))) =
        fun _ ↦ polarPoint 1 θ := by
      ext n
      have hne : polarPoint (r_seq n) θ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_polarPoint (hr_pos n).le]; exact (hr_pos n).ne')
      rw [heq hne, unitRadialMap_coe_of_ne_zero hne, unitRadial_polarPoint (hr_pos n) θ]
    rw [hconst_seq] at hu_tend
    exact tendsto_nhds_unique hu_tend tendsto_const_nhds
  have h01 : polarPoint 1 0 = polarPoint 1 Real.pi := (hlim 0).symm.trans (hlim Real.pi)
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
  simp only [polarPoint_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, one_mul, Real.cos_zero,
    Real.cos_pi] at hcoord
  norm_num at hcoord

/-- For every radius `r > 0`, the Pohozaev radial-angular flux of `unitRadialMap` equals `-2π`. -/
theorem pohozaevFlux_unitRadialMap {r : ℝ} (hr : 0 < r) :
    pohozaevFlux (Subtype.val ∘ unitRadialMap) r = -(2 * Real.pi) := by
  rw [pohozaevFlux_eq_intervalIntegral _ hr]
  have hconst : (fun θ ↦ ‖radialDeriv (Subtype.val ∘ unitRadialMap) (polarPoint r θ)‖ ^ 2 -
        ‖angularDeriv (Subtype.val ∘ unitRadialMap) (polarPoint r θ)‖ ^ 2 / r ^ 2) =
      fun _ ↦ -(1 / r ^ 2) := by
    ext θ
    have hne : polarPoint r θ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_polarPoint hr.le]; exact hr.ne')
    rw [radialDeriv_coe_unitRadialMap hne, norm_angularDeriv_coe_unitRadialMap hne, norm_zero]
    ring
  rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hr.ne']
  ring

end UnitRadialBenchmark

end Papers.arxiv_2503_12804

end
