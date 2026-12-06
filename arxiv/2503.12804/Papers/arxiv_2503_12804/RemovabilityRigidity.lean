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
public import Papers.arxiv_2503_12804.PohozaevFlux

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2503_12804.EllipticBootstrap
import Papers.arxiv_2503_12804.EnergyDecay
import Papers.arxiv_2503_12804.PointwiseDecay
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Isolated Singularity Removability, Punctured-Plane Rigidity, and Benchmark Witnesses

Completes the formalization under standard Lean axioms of the main isolated singularity
removability theorem and punctured-plane Liouville rigidity corollary for smooth harmonic maps in
dimension two from Changyou Wang, *"A remark on isolated removable singularity of harmonic maps in
dimension two"* (`arXiv:2503.12804`), together with intrinsic-extrinsic gradient norm equivalences
and intended-domain non-vacuity and sharpness witnesses on the round unit circle `S¹ ⊂ ℝ²`:

1. **Intrinsic-extrinsic gradient norm bridge**: defines the intrinsic squared Hilbert-Schmidt
   differential norm `intrinsicGradSq` and norm `intrinsicGradNorm` of a map `u : ℝ² → N` into a
   Riemannian manifold, and proves that composition with a smooth isometric embedding
   `ι : N → ℝ^L` preserves both quantities (`gradSq_comp_isometricEmbedding`,
   `gradNorm_comp_isometricEmbedding`).
2. **Isolated singularity removability**: proves `exists_eps_removable_singularity` and its
   intrinsic counterpart `exists_eps_removable_singularity_intrinsic`, establishing a uniform
   threshold `ε₀ > 0` depending only on `(N, ι)` such that every smooth harmonic map on a punctured
   disk `B_R(0) \ {0}` with `|∇u(x)| ≤ ε₀ / ‖x‖` and Pohozaev radial-angular flux tending to `0`
   along some sequence `r_i → 0⁺` extends smoothly and harmonically across `0` to `B_R(0)`.
3. **Punctured-plane Liouville rigidity**: proves `exists_eps_punctured_plane_rigidity` and
   `exists_eps_punctured_plane_rigidity_intrinsic`, showing that every smooth harmonic map on
   `ℝ² \ {0}` satisfying the same small self-similar gradient bound and vanishing Pohozaev flux
   sequence is constant on `ℝ² \ {0}`.
4. **Intended-domain non-vacuity and sharpness witnesses**: constructs the smooth non-constant
   harmonic geodesic family `geodesicCircleMap` into `S¹` satisfying every hypothesis of the
   removability theorem for arbitrary `R > 0` and `ε₀ > 0`
   (`nonvacuity_removable_singularity_geodesicCircleMap`), and packages the sharpness witness
   `unitRadialMap_sharpness` demonstrating necessity of both smallness of `ε₀` and vanishing
   asymptotic Pohozaev flux.

## Main declarations

* `Papers.«arxiv-2503.12804».intrinsicGradSq`,
  `Papers.«arxiv-2503.12804».intrinsicGradNorm`,
  `Papers.«arxiv-2503.12804».gradSq_comp_isometricEmbedding`,
  `Papers.«arxiv-2503.12804».gradNorm_comp_isometricEmbedding`.
* `Papers.«arxiv-2503.12804».exists_eps_removable_singularity`,
  `Papers.«arxiv-2503.12804».exists_eps_removable_singularity_intrinsic`.
* `Papers.«arxiv-2503.12804».exists_eps_punctured_plane_rigidity`,
  `Papers.«arxiv-2503.12804».exists_eps_punctured_plane_rigidity_intrinsic`.
* `Papers.«arxiv-2503.12804».geodesicCircleMap`,
  `Papers.«arxiv-2503.12804».nonvacuity_removable_singularity_geodesicCircleMap`,
  `Papers.«arxiv-2503.12804».unitRadialMap_sharpness`.

## Source correspondence

* `main.tex`:
  * `\eqref{self-similar1}`, `\eqref{self-similar2}`: `intrinsicGradSq`, `intrinsicGradNorm`,
    `gradSq_comp_isometricEmbedding`, `gradNorm_comp_isometricEmbedding`.
  * Theorem 1.2 (`\label{removability}`, lines 253–265 and proof on lines 326–467):
    `exists_eps_removable_singularity`, `exists_eps_removable_singularity_intrinsic`.
  * Corollary 1.3 (`\label{rigidity}`, lines 268–278 and proof on lines 470–480):
    `exists_eps_punctured_plane_rigidity`, `exists_eps_punctured_plane_rigidity_intrinsic`.
  * Section 1 benchmark `d(x) = x / |x|` (lines 245–248) and Remark 2.2 (line 322):
    `geodesicCircleMap`, `nonvacuity_removable_singularity_geodesicCircleMap`,
    `unitRadialMap_sharpness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_12804

open Bundle Filter Function InnerProductSpace Laplacian Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

/-! ### 1. Intrinsic-Extrinsic Gradient Norm Bridge -/

section IntrinsicGradient

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- Intrinsic squared Hilbert-Schmidt differential norm
`∑_{i=0}^1 ‖du_x(e_i)‖²` of a map `u : ℝ² → N` at `x ∈ ℝ²` with respect to the Riemannian metric
on `TangentSpace I_N (u x)`. -/
def intrinsicGradSq (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)‖ ^ 2

/-- Unfolded formula for `intrinsicGradSq`. -/
theorem intrinsicGradSq_def (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)) :
    intrinsicGradSq I_N u x =
      ∑ i : Fin 2,
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)‖ ^ 2 := by
  rfl

/-- Intrinsic Hilbert-Schmidt differential norm `√(intrinsicGradSq I_N u x)` of `u : ℝ² → N` at
`x ∈ ℝ²`. -/
def intrinsicGradNorm (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (intrinsicGradSq I_N u x)

/-- Unfolded formula for `intrinsicGradNorm`. -/
theorem intrinsicGradNorm_def (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)) :
    intrinsicGradNorm I_N u x = Real.sqrt (intrinsicGradSq I_N u x) := by rfl

variable {I_N}

/-- Composition with a smooth Riemannian isometric embedding `ι : N → ℝ^L` preserves the squared
Hilbert-Schmidt differential norm at every point `x` where `u : ℝ² → N` is differentiable. -/
theorem gradSq_comp_isometricEmbedding {L : ℕ} {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) :
    gradSq (ι ∘ u) x = intrinsicGradSq I_N u x := by
  rw [gradSq_def, intrinsicGradSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdf : fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1) =
      mvfderiv I_N ι (u x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)) := by
    have hm := mvfderiv_comp_apply x ((hι.contMDiff (u x)).mdifferentiableAt (by simp)) hu
      (EuclideanSpace.single i 1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    rwa [mvfderiv_eq_fderiv] at hm
  rw [hdf, ← TauCeti.norm_mfderiv_eq_norm_mvfderiv, hι.norm_mfderiv]

/-- Composition with a smooth Riemannian isometric embedding `ι : N → ℝ^L` preserves the
Hilbert-Schmidt differential norm at every point `x` where `u : ℝ² → N` is differentiable. -/
theorem gradNorm_comp_isometricEmbedding {L : ℕ} {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) :
    gradNorm (ι ∘ u) x = intrinsicGradNorm I_N u x := by
  rw [gradNorm_def, intrinsicGradNorm_def, gradSq_comp_isometricEmbedding hι hu]

end IntrinsicGradient

/-! ### 2. Isolated Singularity Removability for Two-Dimensional Harmonic Maps -/

section RemovabilityAndRigidity

private lemma norm_vecLaplacian_le_of_ambient_pde {L : ℕ} {C_A : ℝ}
    {A_amb : EuclideanSpace ℝ (Fin L) →
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L))}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)} {x : EuclideanSpace ℝ (Fin 2)}
    (hCA : ‖A_amb (U x)‖ ≤ C_A)
    (hpde : vecLaplacian U x +
      ∑ i : Fin 2, A_amb (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
        (fderiv ℝ U x (EuclideanSpace.single i 1)) = 0) :
    ‖vecLaplacian U x‖ ≤ C_A * gradSq U x := by
  rw [eq_neg_of_add_eq_zero_left hpde, norm_neg]
  calc ‖∑ i : Fin 2, A_amb (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
          (fderiv ℝ U x (EuclideanSpace.single i 1))‖
      ≤ ∑ i : Fin 2, ‖A_amb (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
          (fderiv ℝ U x (EuclideanSpace.single i 1))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 2, C_A * ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (ContinuousLinearMap.le_opNorm₂ (A_amb (U x)) _ _).trans ?_
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right hCA (sq_nonneg _)
    _ = C_A * gradSq U x := by rw [← Finset.mul_sum, gradSq_def]

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N} [I_N.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- **Isolated singularity removability for two-dimensional harmonic maps (extrinsic gradient
form)**: for a compact boundaryless smooth Riemannian manifold `N` isometrically embedded in `ℝ^L`
via `ι`, there exists `ε₀ > 0` depending only on `(N, ι)` such that for any radius `R : ℝ` and any
smooth harmonic map `u : B_R(0) \ {0} → N` satisfying `gradNorm (ι ∘ u) x ≤ ε₀ / ‖x‖` on
`B_R(0) \ {0}` and `pohozaevFlux (ι ∘ u) (r_seq i) → 0` along a sequence `r_seq i → 0⁺`, `u`
extends to a smooth harmonic map `u_ext` on `B_R(0)`. -/
theorem exists_eps_removable_singularity [CompactSpace N] {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι) :
    ∃ ε₀ > 0, ∀ {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → N},
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u (Metric.ball 0 R \ {0}) →
      (∀ x ∈ Metric.ball 0 R \ {0},
        TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) →
      (∀ x ∈ Metric.ball 0 R \ {0}, gradNorm (ι ∘ u) x ≤ ε₀ / ‖x‖) →
      (∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
        Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun i ↦ pohozaevFlux (ι ∘ u) (r_seq i)) Filter.atTop (nhds 0)) →
      ∃ u_ext : EuclideanSpace ℝ (Fin 2) → N,
        Set.EqOn u_ext u (Metric.ball 0 R \ {0}) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u_ext (Metric.ball 0 R) ∧
        (∀ x ∈ Metric.ball 0 R,
          TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u_ext x) := by
  by_cases hN : Nonempty N
  · have : Nonempty N := hN
    obtain ⟨W, π_N, A_amb, C_A, hW_open, hW_range, hπ_smooth, hπ_retr, hA_smooth,
      hCA_nn, hCA_bound, -, hpde_of_harm, hpde_iff⟩ :=
      exists_smooth_retraction_and_ambientSecondFundForm (I_N := I_N) hι
    let ε₀ : ℝ := 1 / (4 * (C_A + 1) * (Real.pi + 1))
    have hε₀_pos : 0 < ε₀ := by positivity
    have hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4 := by
      dsimp only [ε₀]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    refine ⟨ε₀, hε₀_pos, fun {R u} hu_smooth hu_harm hu_grad hflux_seq ↦ ?_⟩
    rcases le_or_gt R 0 with hR | hR
    · have hempty : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R = ∅ :=
        Metric.ball_eq_empty.mpr hR
      exact ⟨u, Set.eqOn_refl _ _, hempty ▸ contMDiffOn_empty,
        fun x hx ↦ False.elim (by simp [hempty] at hx)⟩
    set S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R \ {0}
    have hS_open : IsOpen S := isOpen_ball.sdiff isClosed_singleton
    let U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L) := ι ∘ u
    let K : Set (EuclideanSpace ℝ (Fin L)) := Set.range ι
    have hK_compact : IsCompact K := isCompact_range hι.contMDiff.continuous
    have hU_smooth : ContDiffOn ℝ ∞ U S :=
      contMDiffOn_iff_contDiffOn.mp (hι.contMDiff.comp_contMDiffOn hu_smooth)
    have hU_smooth2 : ContDiffOn ℝ 2 U S := hU_smooth.of_le (by simp)
    have hU_mem : ∀ x ∈ S, U x ∈ K := fun x _ ↦ Set.mem_range_self (u x)
    have hU_pde_vec : ∀ x ∈ S, vecLaplacian U x +
        ∑ i : Fin 2, A_amb (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
          (fderiv ℝ U x (EuclideanSpace.single i 1)) = 0 :=
      fun x hx ↦ hpde_of_harm u x (hu_harm x hx)
    have hU_pde : ∀ x ∈ S, ∀ ℓ : Fin L,
        Δ (fun y ↦ U y ℓ) x +
          (∑ i : Fin 2, A_amb (U x) (fderiv ℝ U x (EuclideanSpace.single i 1))
            (fderiv ℝ U x (EuclideanSpace.single i 1))) ℓ = 0 := fun x hx ℓ ↦ by
      simpa only [PiLp.add_apply, PiLp.zero_apply, vecLaplacian_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin L) ↦ v ℓ) (hU_pde_vec x hx)
    have hU_lap : ∀ x ∈ S, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x :=
      fun x hx ↦ norm_vecLaplacian_le_of_ambient_pde (hCA_bound (u x)) (hU_pde_vec x hx)
    have hU_gradSq : ∀ x ∈ S,
        ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 ≤ ε₀ ^ 2 / ‖x‖ ^ 2 :=
      fun x hx ↦ by
        rw [← gradSq_def, ← sq_gradNorm, ← div_pow]
        exact pow_le_pow_left₀ (gradNorm_nonneg U x) (hu_grad x hx) 2
    have hU_flux : ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0 :=
      pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall hι hu_smooth hu_harm hflux_seq
    -- Pass 1: Initial power-law energy decay (`α = 1 / 4`) and continuous extension across `0`
    have hinit := dirichletEnergy_bound_and_initial_decay hε₀_pos.le hsmall
      hU_smooth2 hU_lap hu_grad hU_flux
    let r₀ : ℝ := R / 3
    have hr₀_Ioo : r₀ ∈ Set.Ioo 0 R := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
    have hr₀_Ioc : r₀ ∈ Set.Ioc 0 (R / 2) := ⟨hr₀_Ioo.1, by dsimp [r₀]; linarith⟩
    have hint_r₀ : IntegrableOn (gradSq U) (Metric.ball 0 r₀) := (hinit.1 r₀ hr₀_Ioo).1
    let E_r₀ : ℝ := ∫ x in Metric.ball 0 r₀, gradSq U x
    have hE_r₀_nn : 0 ≤ E_r₀ :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ gradSq_nonneg U x
    let M₁ : ℝ := E_r₀ / r₀ ^ (1 / 2 : ℝ)
    have hM₁_nn : 0 ≤ M₁ := div_nonneg hE_r₀_nn (Real.rpow_nonneg hr₀_Ioo.1.le _)
    have hdecay₁ : ∀ r ∈ Set.Ioc 0 r₀,
        ∫ x in Metric.ball 0 r, gradSq U x ≤ M₁ * r ^ (2 * (1 / 4 : ℝ)) := fun r hr ↦ by
      refine (hinit.2.2 hr₀_Ioo r hr).trans_eq ?_
      rw [Real.div_rpow hr.1.le hr₀_Ioo.1.le, show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num]
      dsimp only [M₁, E_r₀]
      ring
    obtain ⟨U_ext, hU_ext_eq, hU_ext_cont, hU_ext_mem⟩ :=
      (exists_continuous_extension_and_fderiv_rpow_bound hR hr₀_Ioc hε₀_pos.le hM₁_nn
        ⟨by norm_num, by norm_num⟩ hW_open hK_compact hW_range hA_smooth hU_smooth hU_mem
        hU_pde hU_gradSq hint_r₀ hdecay₁).2
    -- Pass 2: Boosted subcritical energy decay (`α = 5 / 6`) and `O(‖x‖^{-1/6})` gradient decay
    obtain ⟨r₁, hr₁_Ioo, hint_r₁, hdecay_r₁⟩ :=
      exists_subcritical_energy_decay_of_continuous_extension hR hCA_nn hε₀_pos.le hsmall
        hU_smooth2 hU_lap hu_grad hU_flux hU_ext_cont hU_ext_eq
    have hr₁_Ioc : r₁ ∈ Set.Ioc 0 (R / 2) := ⟨hr₁_Ioo.1, hr₁_Ioo.2.le⟩
    let E_r₁ : ℝ := ∫ x in Metric.ball 0 r₁, gradSq U x
    have hE_r₁_nn : 0 ≤ E_r₁ :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ gradSq_nonneg U x
    let M₂ : ℝ := E_r₁ / r₁ ^ (5 / 3 : ℝ)
    have hM₂_nn : 0 ≤ M₂ := div_nonneg hE_r₁_nn (Real.rpow_nonneg hr₁_Ioo.1.le _)
    have hdecay₂ : ∀ r ∈ Set.Ioc 0 r₁,
        ∫ x in Metric.ball 0 r, gradSq U x ≤ M₂ * r ^ (2 * (5 / 6 : ℝ)) := fun r hr ↦ by
      refine (hdecay_r₁ r hr).trans_eq ?_
      rw [Real.div_rpow hr.1.le hr₁_Ioo.1.le, show (2 : ℝ) * (5 / 6 : ℝ) = 5 / 3 by norm_num]
      dsimp only [M₂, E_r₁]
      ring
    obtain ⟨δ, hδ_Ioo, C₁, -, hfderiv_U⟩ :=
      (exists_continuous_extension_and_fderiv_rpow_bound hR hr₁_Ioc hε₀_pos.le hM₂_nn
        ⟨by norm_num, by norm_num⟩ hW_open hK_compact hW_range hA_smooth hU_smooth hU_mem
        hU_pde hU_gradSq hint_r₁ hdecay₂).1
    -- Pass 3: Transfer punctured properties to `U_ext` and bootstrap to `C^∞` across `0`
    have hev_punc : ∀ x ∈ S, U_ext =ᶠ[𝓝 x] U :=
      fun x hx ↦ Filter.eventuallyEq_of_mem (hS_open.mem_nhds hx) hU_ext_eq
    have hU_ext_smooth_punc : ContDiffOn ℝ ∞ U_ext S := fun x hx ↦
      ((hU_smooth.contDiffAt (hS_open.mem_nhds hx)).congr_of_eventuallyEq
        (hev_punc x hx)).contDiffWithinAt
    have hU_ext_W : ∀ x ∈ Metric.ball 0 R, U_ext x ∈ W :=
      fun x hx ↦ hW_range (hU_ext_mem x hx)
    have hU_ext_pde : ∀ x ∈ S, ∀ ℓ : Fin L,
        Δ (fun y ↦ U_ext y ℓ) x +
          (∑ i : Fin 2, A_amb (U_ext x) (fderiv ℝ U_ext x (EuclideanSpace.single i 1))
            (fderiv ℝ U_ext x (EuclideanSpace.single i 1))) ℓ = 0 := fun x hx ℓ ↦ by
      have hlap_eq : Δ (fun y ↦ U_ext y ℓ) x = Δ (fun y ↦ U y ℓ) x :=
        (laplacian_congr_nhds
          ((hev_punc x hx).fun_comp (fun v : EuclideanSpace ℝ (Fin L) ↦ v ℓ))).eq_of_nhds
      rw [hlap_eq, hU_ext_eq hx, (hev_punc x hx).fderiv_eq]
      exact hU_pde x hx ℓ
    have hδ_lt_R : δ < R := (hδ_Ioo.2.trans hr₁_Ioo.2).trans (half_lt_self hR)
    have hU_ext_grad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ \ {0},
        ‖fderiv ℝ U_ext x‖ ≤ C₁ * ‖x‖ ^ (-(1 / 6 : ℝ)) := fun x hx ↦ by
      have hxS : x ∈ S := ⟨Metric.ball_subset_ball hδ_lt_R.le hx.1, hx.2⟩
      rw [(hev_punc x hxS).fderiv_eq, show (-(1 / 6 : ℝ)) = (5 / 6 : ℝ) - 1 by norm_num]
      exact hfderiv_U x hx
    have hU_ext_smooth : ContDiffOn ℝ ∞ U_ext (Metric.ball 0 R) :=
      contDiffOn_of_subcritical_puncturedBall_semilinear_poisson hR hδ_Ioo.1 hA_smooth
        hU_ext_cont hU_ext_smooth_punc hU_ext_W hU_ext_pde hU_ext_grad
    -- Pass 4: Retract `U_ext` back to `N` and establish harmonicity across `0`
    let u_ext : EuclideanSpace ℝ (Fin 2) → N := π_N ∘ U_ext
    have hu_ext_eq : Set.EqOn u_ext u S := fun x hx ↦ by
      change π_N (U_ext x) = u x
      rw [hU_ext_eq hx]
      exact hπ_retr (u x)
    have hu_ext_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u_ext
        (Metric.ball 0 R) :=
      hπ_smooth.comp (contMDiffOn_iff_contDiffOn.mpr hU_ext_smooth) hU_ext_W
    have hι_u_ext_eq : Set.EqOn (ι ∘ u_ext) U_ext (Metric.ball 0 R) := fun x hx ↦ by
      obtain ⟨y, hy⟩ := hU_ext_mem x hx
      change ι (π_N (U_ext x)) = U_ext x
      rw [← hy, hπ_retr y]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L) := fun x ↦
      vecLaplacian U_ext x +
        ∑ i : Fin 2, A_amb (U_ext x) (fderiv ℝ U_ext x (EuclideanSpace.single i 1))
          (fderiv ℝ U_ext x (EuclideanSpace.single i 1))
    have hP_cont : ContinuousOn P (Metric.ball 0 R) := by
      have hfd1 : ContDiffOn ℝ ∞ (fderiv ℝ U_ext) (Metric.ball 0 R) :=
        hU_ext_smooth.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
      have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ U_ext)) (Metric.ball 0 R) :=
        (hfd1.of_le (m := 1) (by simp)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have hlap_eq_on : Set.EqOn (vecLaplacian U_ext)
          (fun x ↦ fderiv ℝ (fderiv ℝ U_ext) x (EuclideanSpace.single 0 1)
              (EuclideanSpace.single 0 1) +
            fderiv ℝ (fderiv ℝ U_ext) x (EuclideanSpace.single 1 1)
              (EuclideanSpace.single 1 1))
          (Metric.ball 0 R) := fun x hx ↦ by
        rw [vecLaplacian_eq_sum_fderiv_fderiv
          ((hU_ext_smooth.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)),
          Fin.sum_univ_two]
      have hlap_cont : ContinuousOn (vecLaplacian U_ext) (Metric.ball 0 R) :=
        (((hfd2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).add
          ((hfd2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)).congr
          hlap_eq_on
      have hA_cont : ContinuousOn (fun x ↦ A_amb (U_ext x)) (Metric.ball 0 R) :=
        hA_smooth.continuousOn.comp hU_ext_cont hU_ext_W
      have hfd_cont : ContinuousOn (fderiv ℝ U_ext) (Metric.ball 0 R) :=
        (hU_ext_smooth.of_le (m := 1) (by simp)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
      have hterm_cont (i : Fin 2) : ContinuousOn
          (fun x ↦ A_amb (U_ext x) (fderiv ℝ U_ext x (EuclideanSpace.single i 1))
            (fderiv ℝ U_ext x (EuclideanSpace.single i 1))) (Metric.ball 0 R) :=
        (hA_cont.clm_apply (hfd_cont.clm_apply continuousOn_const)).clm_apply
          (hfd_cont.clm_apply continuousOn_const)
      have hsum_cont : ContinuousOn
          (fun x ↦ ∑ i : Fin 2, A_amb (U_ext x) (fderiv ℝ U_ext x (EuclideanSpace.single i 1))
            (fderiv ℝ U_ext x (EuclideanSpace.single i 1))) (Metric.ball 0 R) := by
        simp_rw [Fin.sum_univ_two]
        exact (hterm_cont 0).add (hterm_cont 1)
      exact hlap_cont.add hsum_cont
    have hP_punc : ∀ x ∈ S, P x = 0 := fun x hx ↦ by
      ext ℓ
      simpa only [P, PiLp.add_apply, PiLp.zero_apply, vecLaplacian_apply] using hU_ext_pde x hx ℓ
    have hP_zero : ∀ x ∈ Metric.ball 0 R, P x = 0 := fun x hx ↦ by
      rcases ne_or_eq x 0 with hx0 | rfl
      · exact hP_punc x ⟨hx, hx0⟩
      · let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
          fun k ↦ (R / ((k : ℝ) + 2)) • EuclideanSpace.single 0 1
        have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
          rw [← EuclideanSpace.basisFun_apply]
          exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
        have hx_seq_mem : ∀ k : ℕ, x_seq k ∈ S := fun k ↦ by
          have hrk_pos : 0 < R / ((k : ℝ) + 2) := div_pos hR (by positivity)
          have hrk_lt : R / ((k : ℝ) + 2) < R := div_lt_self hR (by linarith)
          have hnorm_k : ‖x_seq k‖ = R / ((k : ℝ) + 2) := by
            rw [norm_smul, Real.norm_of_nonneg hrk_pos.le, hnorm_e0, mul_one]
          exact ⟨mem_ball_zero_iff.mpr (hnorm_k.trans_lt hrk_lt),
            norm_ne_zero_iff.mp (hnorm_k.trans_ne hrk_pos.ne')⟩
        have htend_coeff : Filter.Tendsto (fun k : ℕ ↦ R / ((k : ℝ) + 2))
            Filter.atTop (nhds 0) := by
          rw [show (0 : ℝ) = R * 0 by ring]
          simpa only [div_eq_mul_inv, Function.comp_def] using tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have htend_x : Filter.Tendsto x_seq Filter.atTop (nhds 0) := by
          rw [show (0 : EuclideanSpace ℝ (Fin 2)) =
            (0 : ℝ) • EuclideanSpace.single 0 1 by simp]
          exact htend_coeff.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        have htend_P : Filter.Tendsto (P ∘ x_seq) Filter.atTop (nhds (P 0)) :=
          (hP_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).tendsto.comp htend_x
        have hP_seq_zero : P ∘ x_seq = fun _ ↦ 0 := funext fun k ↦ hP_punc (x_seq k) (hx_seq_mem k)
        rw [hP_seq_zero] at htend_P
        exact tendsto_nhds_unique htend_P tendsto_const_nhds
    refine ⟨u_ext, hu_ext_eq, hu_ext_smooth, fun x hx ↦ ?_⟩
    have hu_ext_at2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u_ext x :=
      (hu_ext_smooth.contMDiffAt (isOpen_ball.mem_nhds hx)).of_le (by simp)
    have hev_ball : (ι ∘ u_ext) =ᶠ[𝓝 x] U_ext :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hι_u_ext_eq
    have hlap_eq : vecLaplacian (ι ∘ u_ext) x = vecLaplacian U_ext x := by
      ext ℓ
      rw [vecLaplacian_apply, vecLaplacian_apply]
      exact (laplacian_congr_nhds
        (hev_ball.fun_comp (fun v : EuclideanSpace ℝ (Fin L) ↦ v ℓ))).eq_of_nhds
    have hι_pt : ι (u_ext x) = U_ext x := hι_u_ext_eq hx
    rw [hpde_iff u_ext x hu_ext_at2, hlap_eq, hι_pt, hev_ball.fderiv_eq]
    exact hP_zero x hx
  · exact ⟨1, zero_lt_one, fun {R u} _ _ _ _ ↦ False.elim (hN ⟨u 0⟩)⟩

/-- **Isolated singularity removability for two-dimensional harmonic maps (intrinsic gradient
form)**: intrinsic formulation of `exists_eps_removable_singularity` in terms of
`intrinsicGradNorm I_N u x ≤ ε₀ / ‖x‖`. -/
theorem exists_eps_removable_singularity_intrinsic [CompactSpace N] {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι) :
    ∃ ε₀ > 0, ∀ {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → N},
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u (Metric.ball 0 R \ {0}) →
      (∀ x ∈ Metric.ball 0 R \ {0},
        TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) →
      (∀ x ∈ Metric.ball 0 R \ {0}, intrinsicGradNorm I_N u x ≤ ε₀ / ‖x‖) →
      (∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
        Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun i ↦ pohozaevFlux (ι ∘ u) (r_seq i)) Filter.atTop (nhds 0)) →
      ∃ u_ext : EuclideanSpace ℝ (Fin 2) → N,
        Set.EqOn u_ext u (Metric.ball 0 R \ {0}) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u_ext (Metric.ball 0 R) ∧
        (∀ x ∈ Metric.ball 0 R,
          TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u_ext x) := by
  obtain ⟨ε₀, hε₀, hrem⟩ := exists_eps_removable_singularity (I_N := I_N) hι
  refine ⟨ε₀, hε₀, fun {R u} hu_smooth hu_harm hu_grad hflux ↦
    hrem hu_smooth hu_harm (fun x hx ↦ ?_) hflux⟩
  have hu_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x :=
    (hu_smooth.contMDiffAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hx)).mdifferentiableAt (by simp)
  rw [gradNorm_comp_isometricEmbedding hι hu_md]
  exact hu_grad x hx

/-! ### 3. Punctured-Plane Liouville Rigidity -/

private lemma eq_of_segment_subset_compl_zero {L : ℕ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_diff : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → DifferentiableAt ℝ U z)
    (hU_fd : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → fderiv ℝ U z = 0)
    {a b : EuclideanSpace ℝ (Fin 2)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) :
    U a = U b := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • a + t • b
  have hγ : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t ↦ by
    refine ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a).add
      ((hasDerivAt_id t).smul_const b)).congr_deriv ?_
    simp [sub_eq_add_neg, add_comm]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := U ∘ γ) (f' := fun _ ↦ 0) (C := 0) (s := Set.Icc 0 1)
    (fun t ht ↦ by
      have hd : HasFDerivAt U 0 (γ t) :=
        hU_fd (γ t) (hseg t ht) ▸ (hU_diff (γ t) (hseg t ht)).hasFDerivAt
      simpa using (hd.comp_hasDerivAt t (hγ t)).hasDerivWithinAt)
    (fun _ _ ↦ by simp) (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hnorm0 : ‖U b - U a‖ ≤ 0 := by simpa [γ] using hmvt
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm

private lemma affine_comb_ne_zero_of_inner_eq_zero {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hb : b ≠ 0) (horth : ⟪a, b⟫_ℝ = 0) (t : ℝ) :
    (1 - t) • a + t • b ≠ 0 := by
  intro h0
  have hinner : (1 - t) * ‖a‖ ^ 2 = 0 := by
    have h := congrArg (fun v ↦ ⟪a, v⟫_ℝ) h0
    simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, horth] using h
  have ht1 : t = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hinner).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)))).symm
  rw [ht1, sub_self, zero_smul, zero_add, one_smul] at h0
  exact hb h0

private lemma eq_on_compl_zero_of_fderiv_eq_zero {L : ℕ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_diff : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → DifferentiableAt ℝ U z)
    (hU_fd : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → fderiv ℝ U z = 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hy : y ≠ 0) :
    U x = U y := by
  by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0
  · exact eq_of_segment_subset_compl_zero hU_diff hU_fd hseg
  · push Not at hseg
    obtain ⟨s, -, hs_eq⟩ := hseg
    have hs_ne : s ≠ 0 := by
      rintro rfl
      rw [sub_zero, one_smul, zero_smul, add_zero] at hs_eq
      exact hx hs_eq
    have hrot_ne : rot90 x ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_rot90]; exact norm_ne_zero_iff.mpr hx)
    have hx_rot : U x = U (rot90 x) :=
      eq_of_segment_subset_compl_zero hU_diff hU_fd fun t _ ↦
        affine_comb_ne_zero_of_inner_eq_zero hx hrot_ne (inner_self_rot90 x) t
    have horth_y : ⟪rot90 x, y⟫_ℝ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪rot90 x, v⟫_ℝ) hs_eq
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm x (rot90 x), inner_self_rot90, mul_zero, zero_add, inner_zero_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left hs_ne
    have hrot_y : U (rot90 x) = U y :=
      eq_of_segment_subset_compl_zero hU_diff hU_fd fun t _ ↦
        affine_comb_ne_zero_of_inner_eq_zero hrot_ne hy horth_y t
    exact hx_rot.trans hrot_y

/-- **Punctured-plane Liouville rigidity for two-dimensional harmonic maps (extrinsic gradient
form)**: for a compact boundaryless smooth Riemannian manifold `N` isometrically embedded in `ℝ^L`
via `ι`, there exists `ε₀ > 0` depending only on `(N, ι)` such that every smooth harmonic map
`u : ℝ² \ {0} → N` with `gradNorm (ι ∘ u) x ≤ ε₀ / ‖x‖` for `x ≠ 0` and vanishing asymptotic
Pohozaev flux sequence near `0` is constant on `ℝ² \ {0}`. -/
theorem exists_eps_punctured_plane_rigidity [CompactSpace N] {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι) :
    ∃ ε₀ > 0, ∀ {u : EuclideanSpace ℝ (Fin 2) → N},
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u ({0}ᶜ) →
      (∀ x ≠ 0, TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) →
      (∀ x ≠ 0, gradNorm (ι ∘ u) x ≤ ε₀ / ‖x‖) →
      (∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
        Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun i ↦ pohozaevFlux (ι ∘ u) (r_seq i)) Filter.atTop (nhds 0)) →
      ∃ y₀ : N, ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → u x = y₀ := by
  by_cases hN : Nonempty N
  · have : Nonempty N := hN
    obtain ⟨_, _, A_amb, C_A, _, _, _, _, _, hCA_nn, hCA_bound, -, hpde_of_harm, -⟩ :=
      exists_smooth_retraction_and_ambientSecondFundForm (I_N := I_N) hι
    let ε₀ : ℝ := 1 / (4 * (C_A + 1) * (Real.pi + 1))
    have hε₀_pos : 0 < ε₀ := by positivity
    have hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4 := by
      dsimp only [ε₀]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    refine ⟨ε₀, hε₀_pos, fun {u} hu_smooth hu_harm hu_grad hflux_seq ↦ ?_⟩
    let U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L) := ι ∘ u
    have hU_smooth : ContDiffOn ℝ ∞ U ({0}ᶜ) :=
      contMDiffOn_iff_contDiffOn.mp (hι.contMDiff.comp_contMDiffOn hu_smooth)
    have hU_lap : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ‖vecLaplacian U x‖ ≤ C_A * gradSq U x :=
      fun x hx ↦ norm_vecLaplacian_le_of_ambient_pde (hCA_bound (u x))
        (hpde_of_harm u x (hu_harm x hx))
    have hgradSq_zero : ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 → gradSq U x₀ = 0 := by
      intro x₀ hx₀
      by_contra hne
      have hpos : 0 < gradSq U x₀ := lt_of_le_of_ne (gradSq_nonneg U x₀) (Ne.symm hne)
      have hfd_cont : ContinuousAt (fderiv ℝ U) x₀ :=
        ((hU_smooth.of_le (m := 1) (by simp)).continuousOn_fderiv_of_isOpen isOpen_compl_singleton
          le_rfl).continuousAt (isOpen_compl_singleton.mem_nhds hx₀)
      have hgrad_cont : ContinuousAt (gradSq U) x₀ := by
        rw [funext (gradSq_eq_add U)]
        exact (((hfd_cont.clm_apply continuousAt_const).norm).pow 2).add
          (((hfd_cont.clm_apply continuousAt_const).norm).pow 2)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.mp hgrad_cont (gradSq U x₀ / 2) (half_pos hpos)
      have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      let δ : ℝ := min δ₁ (‖x₀‖ / 2)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hx₀_pos)
      let r : ℝ := 2 * ‖x₀‖
      have hr_pos : 0 < r := by positivity
      have hball_sub : Metric.ball x₀ δ ⊆ Metric.ball 0 r := fun x hx ↦ by
        rw [mem_ball_zero_iff]
        have hdist : ‖x - x₀‖ < ‖x₀‖ / 2 :=
          (mem_ball_iff_norm.mp hx).trans_le (min_le_right _ _)
        have htri := norm_add_le (x - x₀) x₀
        rw [sub_add_cancel] at htri
        dsimp only [r]
        linarith
      have hlower : ∀ x ∈ Metric.ball x₀ δ, gradSq U x₀ / 2 ≤ gradSq U x := fun x hx ↦ by
        have hlt : |gradSq U x - gradSq U x₀| < gradSq U x₀ / 2 := by
          simpa only [Real.dist_eq] using hδ₁ ((mem_ball.mp hx).trans_le (min_le_left _ _))
        linarith [(abs_lt.mp hlt).1]
      have hball_energy_le : ∀ k : ℕ, IntegrableOn (gradSq U) (Metric.ball 0 r) ∧
          ∫ x in Metric.ball 0 r, gradSq U x ≤ ((k : ℝ) + 2)⁻¹ * (8 * Real.pi * ε₀ ^ 2) := by
        intro k
        let m : ℝ := (k : ℝ) + 2
        have hm_ge : 2 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hm_pos : 0 < m := by linarith
        have hm_gt : 1 < m ^ 2 := by nlinarith
        let r₀_k : ℝ := r * m ^ 2
        have hr₀_pos : 0 < r₀_k := mul_pos hr_pos (sq_pos_of_pos hm_pos)
        let R_k : ℝ := 2 * r₀_k
        have hr₀_Ioo : r₀_k ∈ Set.Ioo 0 R_k := ⟨hr₀_pos, by dsimp [R_k]; linarith⟩
        have hr_lt_r₀ : r < r₀_k := by dsimp [r₀_k]; nlinarith
        have hr_Ioo : r ∈ Set.Ioo 0 R_k := ⟨hr_pos, hr_lt_r₀.trans hr₀_Ioo.2⟩
        have hr_Ioc : r ∈ Set.Ioc 0 r₀_k := ⟨hr_pos, hr_lt_r₀.le⟩
        have hflux_k : ∀ s ∈ Set.Ioo 0 R_k, pohozaevFlux U s = 0 :=
          pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall hι
            (hu_smooth.mono fun _ hy ↦ hy.2) (fun y hy ↦ hu_harm y hy.2) hflux_seq
        have hdec := dirichletEnergy_bound_and_initial_decay hε₀_pos.le hsmall
          ((hU_smooth.of_le (by simp)).mono fun _ hy ↦ hy.2) (fun y hy ↦ hU_lap y hy.2)
          (fun y hy ↦ hu_grad y hy.2) hflux_k
        refine ⟨(hdec.1 r hr_Ioo).1, ?_⟩
        have hratio : (r / r₀_k) ^ (1 / 2 : ℝ) = m⁻¹ := by
          have hdiv : r / r₀_k = (m⁻¹) ^ 2 := by
            dsimp [r₀_k]
            field_simp [hr_pos.ne', hm_pos.ne']
          rw [hdiv, ← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_nonneg.mpr hm_pos.le)]
        calc ∫ x in Metric.ball 0 r, gradSq U x
            ≤ (r / r₀_k) ^ (1 / 2 : ℝ) * ∫ x in Metric.ball 0 r₀_k, gradSq U x :=
              hdec.2.2 hr₀_Ioo r hr_Ioc
          _ ≤ m⁻¹ * (8 * Real.pi * ε₀ ^ 2) := by
              rw [hratio]
              exact mul_le_mul_of_nonneg_left (hdec.1 r₀_k hr₀_Ioo).2 (inv_nonneg.mpr hm_pos.le)
      have hint_r : IntegrableOn (gradSq U) (Metric.ball 0 r) := (hball_energy_le 0).1
      let η₀ : ℝ := (gradSq U x₀ / 2) * volume.real (Metric.ball x₀ δ)
      have hvol_pos : 0 < volume.real (Metric.ball x₀ δ) :=
        ENNReal.toReal_pos (measure_ball_pos volume x₀ hδ_pos).ne' measure_ball_lt_top.ne
      have hη₀_pos : 0 < η₀ := mul_pos (half_pos hpos) hvol_pos
      have hη₀_le : η₀ ≤ ∫ x in Metric.ball 0 r, gradSq U x := by
        calc η₀ = ∫ _ in Metric.ball x₀ δ, (gradSq U x₀ / 2) := by
                dsimp only [η₀]
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in Metric.ball x₀ δ, gradSq U x :=
              setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                (hint_r.mono_set hball_sub) measurableSet_ball hlower
          _ ≤ ∫ x in Metric.ball 0 r, gradSq U x :=
              setIntegral_mono_set hint_r (ae_of_all _ fun x ↦ gradSq_nonneg U x)
                hball_sub.eventuallySubset
      obtain ⟨k, hk⟩ := exists_nat_gt ((8 * Real.pi * ε₀ ^ 2) / η₀)
      have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
      have hupper_lt : ((k : ℝ) + 2)⁻¹ * (8 * Real.pi * ε₀ ^ 2) < η₀ := by
        rw [inv_mul_lt_iff₀ hk2_pos, mul_comm]
        have hlt1 : 8 * Real.pi * ε₀ ^ 2 < η₀ * (k : ℝ) := (div_lt_iff₀' hη₀_pos).mp hk
        linarith
      linarith [(hball_energy_le k).2]
    have hU_diff : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → DifferentiableAt ℝ U x := fun x hx ↦
      (hU_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    have hU_fd : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → fderiv ℝ U x = 0 := fun x hx ↦ by
      refine norm_le_zero_iff.mp ((norm_fderiv_le_gradNorm U x).trans ?_)
      rw [gradNorm_def, hgradSq_zero x hx, Real.sqrt_zero]
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx₁ : x₁ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [x₁] at h1
    refine ⟨u x₁, fun x hx ↦ hι.injective ?_⟩
    exact eq_on_compl_zero_of_fderiv_eq_zero hU_diff hU_fd hx hx₁
  · exact ⟨1, zero_lt_one, fun {u} _ _ _ _ ↦ False.elim (hN ⟨u 0⟩)⟩

/-- **Punctured-plane Liouville rigidity for two-dimensional harmonic maps (intrinsic gradient
form)**: intrinsic formulation of `exists_eps_punctured_plane_rigidity` in terms of
`intrinsicGradNorm I_N u x ≤ ε₀ / ‖x‖`. -/
theorem exists_eps_punctured_plane_rigidity_intrinsic [CompactSpace N] {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι) :
    ∃ ε₀ > 0, ∀ {u : EuclideanSpace ℝ (Fin 2) → N},
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N ∞ u ({0}ᶜ) →
      (∀ x ≠ 0, TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) →
      (∀ x ≠ 0, intrinsicGradNorm I_N u x ≤ ε₀ / ‖x‖) →
      (∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
        Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun i ↦ pohozaevFlux (ι ∘ u) (r_seq i)) Filter.atTop (nhds 0)) →
      ∃ y₀ : N, ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → u x = y₀ := by
  obtain ⟨ε₀, hε₀, hrig⟩ := exists_eps_punctured_plane_rigidity (I_N := I_N) hι
  refine ⟨ε₀, hε₀, fun {u} hu_smooth hu_harm hu_grad hflux ↦
    hrig hu_smooth hu_harm (fun x hx ↦ ?_) hflux⟩
  have hu_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x :=
    (hu_smooth.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [gradNorm_comp_isometricEmbedding hι hu_md]
  exact hu_grad x hx

end RemovabilityAndRigidity

/-! ### 4. Joint Intended-Domain Non-Vacuity and Hypothesis Sharpness Witnesses -/

section SphereWitnesses

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  IsManifold.of_le (n := ω) le_top

local instance : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

/-- Smooth geodesic harmonic map `x ↦ (cos(δ x₀), sin(δ x₀))` from `ℝ²` into the round unit circle
`S¹ ⊂ ℝ²`. -/
def geodesicCircleMap (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨polarPoint 1 (δ * x 0), polarPoint_mem_sphere zero_le_one (δ * x 0)⟩

/-- Unfolded formula for `geodesicCircleMap`. -/
theorem geodesicCircleMap_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    geodesicCircleMap δ x =
      ⟨polarPoint 1 (δ * x 0), polarPoint_mem_sphere zero_le_one (δ * x 0)⟩ := by rfl

private lemma contDiff_coe_geodesicCircleMap (δ : ℝ) :
    ContDiff ℝ ∞ (Subtype.val ∘ geodesicCircleMap δ :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfun : (Subtype.val ∘ geodesicCircleMap δ :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ Real.cos (δ * proj₀ x) • EuclideanSpace.single 0 1 +
        Real.sin (δ * proj₀ x) • EuclideanSpace.single 1 1 := by
    ext x i
    fin_cases i <;> simp [geodesicCircleMap_def, polarPoint_def, proj₀]
  rw [hfun]
  have hθ : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ δ * proj₀ x) :=
    contDiff_const.mul proj₀.contDiff
  exact ((Real.contDiff_cos.comp hθ).smul contDiff_const).add
    ((Real.contDiff_sin.comp hθ).smul contDiff_const)

private lemma contMDiff_geodesicCircleMap (δ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ (geodesicCircleMap δ) :=
  (contDiff_coe_geodesicCircleMap δ).contMDiff.codRestrict_sphere fun x ↦
    polarPoint_mem_sphere zero_le_one (δ * x 0)

private lemma hasFDerivAt_coe_geodesicCircleMap (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (Subtype.val ∘ geodesicCircleMap δ :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      ((δ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
        (rot90 (polarPoint 1 (δ * x 0)))) x := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hθ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ δ * y 0) (δ • proj₀) x :=
    proj₀.hasFDerivAt.const_mul δ
  refine ((hasDerivAt_polarPoint_theta 1 (δ * x 0)).hasFDerivAt.comp x hθ).congr_fderiv ?_
  ext v i
  simp [proj₀, mul_assoc]

private lemma gradSq_coe_geodesicCircleMap (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradSq (Subtype.val ∘ geodesicCircleMap δ) x = δ ^ 2 := by
  rw [gradSq_eq_add, (hasFDerivAt_coe_geodesicCircleMap δ x).fderiv]
  have h0 : (((δ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (rot90 (polarPoint 1 (δ * x 0)))) (EuclideanSpace.single 0 1)) =
      δ • rot90 (polarPoint 1 (δ * x 0)) := by
    simp
  have h1 : (((δ • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (rot90 (polarPoint 1 (δ * x 0)))) (EuclideanSpace.single 1 1)) = 0 := by
    simp
  rw [h0, h1, norm_smul, Real.norm_eq_abs, norm_rot90, norm_polarPoint zero_le_one, mul_one,
    sq_abs, norm_zero, sq (0 : ℝ), mul_zero, add_zero]

private lemma gradNorm_coe_geodesicCircleMap {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradNorm (Subtype.val ∘ geodesicCircleMap δ) x = δ := by
  rw [gradNorm_def, gradSq_coe_geodesicCircleMap, Real.sqrt_sq hδ]

private lemma vecLaplacian_coe_geodesicCircleMap (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vecLaplacian (Subtype.val ∘ geodesicCircleMap δ) x = -(δ ^ 2) • polarPoint 1 (δ * x 0) := by
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Subtype.val ∘ geodesicCircleMap δ
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hV_cd : ContDiffAt ℝ 2 V x := ((contDiff_coe_geodesicCircleMap δ).of_le (by simp)).contDiffAt
  have hD1_diff : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happ (e : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fderiv ℝ V) x e e = fderiv ℝ (fun y ↦ fderiv ℝ V y e) x e := by
    let ev := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) e
    exact (DFunLike.congr_fun (ev.hasFDerivAt.comp x hD1_diff.hasFDerivAt).fderiv e).symm
  rw [vecLaplacian_eq_sum_fderiv_fderiv hV_cd, Fin.sum_univ_two, happ, happ]
  have hf0 : (fun y ↦ fderiv ℝ V y (EuclideanSpace.single 0 1)) =
      fun y ↦ δ • rot90 (polarPoint 1 (δ * y 0)) := by
    ext y i
    rw [(hasFDerivAt_coe_geodesicCircleMap δ y).fderiv]
    simp
  have hf1 : (fun y ↦ fderiv ℝ V y (EuclideanSpace.single 1 1)) = fun _ ↦ 0 := by
    ext y i
    rw [(hasFDerivAt_coe_geodesicCircleMap δ y).fderiv]
    simp
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ δ • rot90 (polarPoint 1 (δ * y 0)))
      (δ • (rot90.toContinuousLinearMap.comp
        ((δ • proj₀).smulRight (rot90 (polarPoint 1 (δ * x 0)))))) x :=
    ((rot90.toContinuousLinearMap.hasFDerivAt.comp x
      (hasFDerivAt_coe_geodesicCircleMap δ x))).const_smul δ
  rw [hf0, hf1, hd0.fderiv, fderiv_const_apply, zero_apply, add_zero]
  ext i
  fin_cases i <;> simp [proj₀, sq, mul_assoc]

private lemma isHarmonicMapAt_geodesicCircleMap (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1)
      (geodesicCircleMap δ) x := by
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := Subtype.val
  have hι : TauCeti.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ι :=
    (TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 1).of_le le_top
  have hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) 2 (geodesicCircleMap δ) x :=
    ((contMDiff_geodesicCircleMap δ).contMDiffAt).of_le (by simp)
  rw [isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero hι hu]
  intro w
  have hm : NormedSpace.fromTangentSpace (ι (geodesicCircleMap δ x))
      (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ι (geodesicCircleMap δ x) w) =
      mvfderiv (𝓡 1) Subtype.val (geodesicCircleMap δ x) w := rfl
  rw [vecLaplacian_coe_geodesicCircleMap, hm, real_inner_smul_left]
  change -(δ ^ 2) * ⟪(geodesicCircleMap δ x : EuclideanSpace ℝ (Fin 2)),
    mvfderiv (𝓡 1) Subtype.val (geodesicCircleMap δ x) w⟫_ℝ = 0
  rw [TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (geodesicCircleMap δ x) w, mul_zero]

private lemma pohozaevFlux_geodesicCircleMap (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    pohozaevFlux (Subtype.val ∘ geodesicCircleMap δ) r = 0 := by
  let ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := Subtype.val
  let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ι ∘ geodesicCircleMap δ
  have hι : TauCeti.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ι :=
    (TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 1).of_le le_top
  have hbound : ∀ s : ℝ, 0 < s → |pohozaevFlux V s| ≤ 2 * Real.pi * δ ^ 2 * s ^ 2 := by
    intro s hs
    rw [pohozaevFlux_eq_intervalIntegral V hs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have hpt : ∀ θ : ℝ, |‖radialDeriv V (polarPoint s θ)‖ ^ 2 -
        ‖angularDeriv V (polarPoint s θ)‖ ^ 2 / s ^ 2| ≤ δ ^ 2 := fun θ ↦ by
      have hne : polarPoint s θ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_polarPoint hs.le]; exact hs.ne')
      have hsum := gradSq_eq_radialDeriv_sq_add_angularDeriv_sq V hne
      rw [gradSq_coe_geodesicCircleMap, norm_polarPoint hs.le] at hsum
      have h1 : 0 ≤ ‖radialDeriv V (polarPoint s θ)‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖angularDeriv V (polarPoint s θ)‖ ^ 2 / s ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := δ ^ 2) fun θ _ ↦ by rw [Real.norm_eq_abs]; exact hpt θ
    have h2pi : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
      exact abs_of_pos (mul_pos zero_lt_two Real.pi_pos)
    rw [Real.norm_eq_abs, h2pi] at hint
    exact (mul_le_mul_of_nonneg_left hint (sq_nonneg s)).trans_eq (by ring)
  let r_seq : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
  have hr_pos : ∀ i : ℕ, 0 < r_seq i := fun i ↦ by positivity
  have hr_tend : Filter.Tendsto r_seq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hflux_tend : Filter.Tendsto (fun i ↦ pohozaevFlux V (r_seq i)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun i ↦ 2 * Real.pi * δ ^ 2 * r_seq i ^ 2) (fun i ↦ ?_) ?_
    · simpa only [Real.norm_eq_abs] using hbound (r_seq i) (hr_pos i)
    · rw [show (0 : ℝ) = (2 * Real.pi * δ ^ 2) * 0 ^ 2 by ring]
      exact tendsto_const_nhds.mul (hr_tend.pow 2)
  exact pohozaevFlux_eq_zero_of_isHarmonicMapOn_puncturedBall (R := r + 1) hι
    (contMDiff_geodesicCircleMap δ).contMDiffOn
    (fun x _ ↦ isHarmonicMapAt_geodesicCircleMap δ x)
    ⟨r_seq, hr_pos, hr_tend, hflux_tend⟩ r ⟨hr, by linarith⟩

/-- **Joint intended-domain non-vacuity of the removability hypotheses**: for every `R > 0` and
every `ε₀ > 0`, the round unit circle `S¹ ⊂ ℝ²` is compact and isometrically embedded via
`Subtype.val`, and the smooth map `geodesicCircleMap (min 1 (ε₀ / R))` is non-constant on
`B_R(0) \ {0}` while jointly satisfying every hypothesis of `exists_eps_removable_singularity`
(smoothness, harmonicity on `B_R(0) \ {0}`, the self-similar gradient bound
`gradNorm (Subtype.val ∘ u) x ≤ ε₀ / ‖x‖`, and vanishing asymptotic Pohozaev flux). -/
theorem nonvacuity_removable_singularity_geodesicCircleMap {R ε₀ : ℝ}
    (hR : 0 < R) (hε₀ : 0 < ε₀) :
    TauCeti.IsIsometricEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) ∧
    ∃ u : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      u = geodesicCircleMap (min 1 (ε₀ / R)) ∧
      (∃ x ∈ Metric.ball 0 R \ {0}, ∃ y ∈ Metric.ball 0 R \ {0}, u x ≠ u y) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ u (Metric.ball 0 R \ {0}) ∧
      (∀ x ∈ Metric.ball 0 R \ {0},
        TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) u x) ∧
      (∀ x ∈ Metric.ball 0 R \ {0}, gradNorm (Subtype.val ∘ u) x ≤ ε₀ / ‖x‖) ∧
      (∃ r_seq : ℕ → ℝ, (∀ i, 0 < r_seq i) ∧
        Filter.Tendsto r_seq Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun i ↦ pohozaevFlux (Subtype.val ∘ u) (r_seq i))
          Filter.atTop (nhds 0)) := by
  let δ : ℝ := min 1 (ε₀ / R)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε₀ hR)
  refine ⟨(TauCeti.isIsometricEmbedding_coe_sphere_euclideanSpace 1).of_le le_top,
    geodesicCircleMap δ, rfl, ?_, (contMDiff_geodesicCircleMap δ).contMDiffOn,
    fun x _ ↦ isHarmonicMapAt_geodesicCircleMap δ x, ?_, ?_⟩
  · let a : ℝ := min (R / 2) (Real.pi / (2 * δ))
    have ha_pos : 0 < a := lt_min (half_pos hR) (div_pos Real.pi_pos (by positivity))
    have ha_lt : a < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, R / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[a, 0]
    have hx₁_eq : x₁ = polarPoint (R / 2) (Real.pi / 2) := by
      ext i; fin_cases i <;> simp [x₁, polarPoint_def]
    have hx₂_eq : x₂ = polarPoint a 0 := by
      ext i; fin_cases i <;> simp [x₂, polarPoint_def]
    have hx₁_mem : x₁ ∈ Metric.ball 0 R \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hx₁_eq, norm_polarPoint (half_pos hR).le]
        exact half_lt_self hR
      · exact norm_ne_zero_iff.mp
          (by rw [hx₁_eq, norm_polarPoint (half_pos hR).le]; exact (half_pos hR).ne')
    have hx₂_mem : x₂ ∈ Metric.ball 0 R \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hx₂_eq, norm_polarPoint ha_pos.le]
        exact ha_lt
      · exact norm_ne_zero_iff.mp (by rw [hx₂_eq, norm_polarPoint ha_pos.le]; exact ha_pos.ne')
    refine ⟨x₁, hx₁_mem, x₂, hx₂_mem, fun heq ↦ ?_⟩
    have hcoord := congrArg
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (z : EuclideanSpace ℝ (Fin 2)) 1) heq
    have h1 : (geodesicCircleMap δ x₁ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      simp [geodesicCircleMap_def, polarPoint_def, x₁]
    have h2 : (geodesicCircleMap δ x₂ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin (δ * a) := by
      simp [geodesicCircleMap_def, polarPoint_def, x₂]
    have hδa_pos : 0 < δ * a := mul_pos hδ_pos ha_pos
    have hδa_lt_pi : δ * a < Real.pi := by
      have hle_half : δ * a ≤ Real.pi / 2 := by
        calc δ * a ≤ δ * (Real.pi / (2 * δ)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hδ_pos.le
          _ = Real.pi / 2 := by field_simp [hδ_pos.ne']
      linarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (δ * a) := Real.sin_pos_of_pos_of_lt_pi hδa_pos hδa_lt_pi
    rw [h1, h2] at hcoord
    exact hsin_pos.ne hcoord
  · intro x hx
    rw [gradNorm_coe_geodesicCircleMap hδ_pos.le]
    exact (min_le_right 1 (ε₀ / R)).trans
      (div_le_div_of_nonneg_left hε₀.le (norm_pos_iff.mpr hx.2) (mem_ball_zero_iff.mp hx.1).le)
  · let r_seq : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
    have hr_pos : ∀ i : ℕ, 0 < r_seq i := fun i ↦ by positivity
    have hr_tend : Filter.Tendsto r_seq Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨r_seq, hr_pos, hr_tend, ?_⟩
    have hzero : (fun i ↦ pohozaevFlux (Subtype.val ∘ geodesicCircleMap δ) (r_seq i)) =
        fun _ ↦ 0 :=
      funext fun i ↦ pohozaevFlux_geodesicCircleMap δ (hr_pos i)
    rw [hzero]
    exact tendsto_const_nhds

/-- **Hypothesis sharpness witness (`unitRadialMap : ℝ² \ {0} → S¹`)**: the unit radial map
`x ↦ x / ‖x‖` is smooth and harmonic on `ℝ² \ {0}` and satisfies the self-similar gradient identity
`gradNorm (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖` (`C = 1`), yet has constant nonzero Pohozaev
flux `-2π` on `(0, ∞)`, infinite Dirichlet energy on `B_1(0)`, no extension continuous at `0`, and
is non-constant on `ℝ² \ {0}` (`unitRadialMap !₂[1, 0] ≠ unitRadialMap !₂[-1, 0]`). -/
theorem unitRadialMap_sharpness :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ unitRadialMap ({0}ᶜ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) unitRadialMap x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      gradNorm (Subtype.val ∘ unitRadialMap) x = 1 / ‖x‖) ∧
    (∀ r : ℝ, 0 < r → pohozaevFlux (Subtype.val ∘ unitRadialMap) r = -(2 * Real.pi)) ∧
    ¬ IntegrableOn (gradSq (Subtype.val ∘ unitRadialMap))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (¬ ∃ u_ext : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Set.EqOn u_ext unitRadialMap ({0}ᶜ) ∧ ContinuousAt u_ext 0) ∧
    unitRadialMap !₂[1, 0] ≠ unitRadialMap !₂[-1, 0] := by
  refine ⟨contMDiffOn_unitRadialMap, fun _ hx ↦ isHarmonicMapAt_unitRadialMap hx,
    fun _ hx ↦ gradNorm_unitRadialMap hx, fun _ hr ↦ pohozaevFlux_unitRadialMap hr,
    not_integrableOn_ball_gradSq_unitRadialMap,
    not_exists_continuousAt_zero_extension_unitRadialMap, ?_⟩
  have hp_eq : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = polarPoint 1 0 := by
    ext i; fin_cases i <;> simp [polarPoint_def]
  have hm_eq : (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = polarPoint 1 Real.pi := by
    ext i; fin_cases i <;> simp [polarPoint_def]
  have hp_ne : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hp_eq, norm_polarPoint zero_le_one]; exact one_ne_zero)
  have hm_ne : (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hm_eq, norm_polarPoint zero_le_one]; exact one_ne_zero)
  intro heq
  have hcoord := congrArg
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (z : EuclideanSpace ℝ (Fin 2)) 0) heq
  rw [unitRadialMap_coe_of_ne_zero hp_ne, unitRadialMap_coe_of_ne_zero hm_ne,
    hp_eq, hm_eq, unitRadial_polarPoint zero_lt_one, unitRadial_polarPoint zero_lt_one] at hcoord
  simp only [polarPoint_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, one_mul, Real.cos_zero,
    Real.cos_pi] at hcoord
  norm_num at hcoord

end SphereWitnesses

end Papers.arxiv_2503_12804

end
