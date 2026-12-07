module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.BallRobinSpectrum
import PaperLib.Analysis.PDE.PolyharmonicGreen
import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Spectral Completeness, Eigenspace Decomposition, and Theorem 1.1 on the Unit Ball

This module proves full classical spectral completeness, exact classical eigenspace
characterization, global first/second eigenvalue and negative-count theorems on the full classical
spectrum, the two-dimensional Bucur–Freitas–Kennedy transcendental identities, and the unified
master Theorem 1.1 from Guowei Dai and Yingxin Sun, *"Complete spectrum of the Robin eigenvalue
problem on the ball"* (`arXiv:2510.26331v3`, `Robin_spectral.tex`, Theorem 1.1 and Section 3).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_26331

open Filter Set Real MeasureTheory Topology
open scoped Nat Real ContDiff InnerProductSpace Laplacian MvPolynomial

/-! ## Section 1: Spherical-Harmonic Projection and Wronskian via Green's Second Identity -/

private noncomputable abbrev S1 (N : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

private noncomputable abbrev μSphere (N : ℕ) : Measure (S1 N) :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

private noncomputable def sphericalProjection (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (P : MvPolynomial (Fin N) ℝ) (R : ℝ) : ℝ :=
  ∫ ξ : S1 N, u (R • (ξ : EuclideanSpace ℝ (Fin N))) *
    MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P ∂μSphere N

private lemma integrable_toSphere {N : ℕ} {f : S1 N → ℝ} (hf : Continuous f) :
    Integrable f (μSphere N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma uniqueDiffOn_closedBall_zero_one (N : ℕ) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩

private lemma smul_sphere_mem_closedBall {N : ℕ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ξ : S1 N) :
    r • (ξ : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
    Real.norm_of_nonneg hr.1]
  exact hr.2

private lemma smul_sphere_mem_ball {N : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (ξ : S1 N) :
    r • (ξ : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
    Real.norm_of_nonneg hr.1.le]
  exact hr.2

private lemma continuousOn_fderiv_ball {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    ContinuousOn (fderiv ℝ u) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ((hu.mono Metric.ball_subset_closedBall).continuousOn_fderivWithin
    Metric.isOpen_ball.uniqueDiffOn (by norm_num)).congr fun _ hx ↦
    (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm

private lemma fderivWithin_closedBall_eq_fderiv {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :
    fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) x = fderiv ℝ u x :=
  (((hu.mono Metric.ball_subset_closedBall).contDiffAt
    (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    |>.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_closedBall_zero_one N _ (Metric.ball_subset_closedBall hx))

private lemma continuous_eval_sphere {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Continuous (fun ξ : S1 N ↦ MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P) :=
  (contDiff_eval_euclidean P).continuous.comp continuous_subtype_val

private lemma integrable_mul_eval_sphere {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (P : MvPolynomial (Fin N) ℝ) {R : ℝ} (hR : R ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ : S1 N ↦ f (R • (ξ : EuclideanSpace ℝ (Fin N))) *
      MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P) (μSphere N) :=
  integrable_toSphere ((hf.comp_continuous ((continuous_const_smul R).comp continuous_subtype_val)
    fun ξ ↦ smul_sphere_mem_closedBall hR ξ).mul (continuous_eval_sphere P))

private lemma inner_toLp_sphere {N : ℕ} (f g : C(S1 N, ℝ)) :
    ⟪ContinuousMap.toLp 2 (μSphere N) ℝ f, ContinuousMap.toLp 2 (μSphere N) ℝ g⟫_ℝ =
      ∫ ξ : S1 N, f ξ * g ξ ∂μSphere N := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun _, g.coeFn_toAEEqFun _] with ξ h1 h2; simp [h1, h2, mul_comm]

private noncomputable def unitSpherePoint {N : ℕ} (hN : 2 ≤ N) : S1 N :=
  ⟨EuclideanSpace.basisFun (Fin N) ℝ ⟨0, by omega⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.1 ⟨0, by omega⟩⟩

private lemma hasDerivAt_sphericalProjection {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (P : MvPolynomial (Fin N) ℝ) {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (sphericalProjection N u P)
      (∫ ξ : S1 N, fderiv ℝ u (R • (ξ : EuclideanSpace ℝ (Fin N)))
          (ξ : EuclideanSpace ℝ (Fin N)) *
        MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P ∂μSphere N) R := by
  let F : ℝ → S1 N → ℝ := fun r ξ ↦
    u (r • (ξ : EuclideanSpace ℝ (Fin N))) * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P
  let F' : ℝ → S1 N → ℝ := fun r ξ ↦
    fderiv ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N))) (ξ : EuclideanSpace ℝ (Fin N)) *
      MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P
  let δ : ℝ := (1 - R) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hR.2]
  let r₀ : ℝ := (1 + R) / 2
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; linarith [hR.2]
  have hcont_fd := continuousOn_fderiv_ball hu
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀).exists_bound_of_continuousOn
      (hcont_fd.mono (Metric.closedBall_subset_ball hr₀_lt))
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_eval_sphere P).continuousOn
  have h_mem_r₀ {r : ℝ} (hr : r ∈ Metric.ball R δ) (ξ : S1 N) :
      r • (ξ : EuclideanSpace ℝ (Fin N)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀ := by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
      Real.norm_eq_abs]
    have h1 : |r| ≤ |r - R| + |R| := by simpa using abs_add_le (r - R) R
    rw [abs_of_pos hR.1] at h1; dsimp only [δ, r₀] at hr ⊢; linarith
  have hcont_F {r : ℝ} (hr : r ∈ Metric.ball R δ) : Continuous (F r) :=
    (hu.continuousOn.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val)
      fun ξ ↦ Metric.ball_subset_closedBall
        (Metric.closedBall_subset_ball hr₀_lt (h_mem_r₀ hr ξ))).mul (continuous_eval_sphere P)
  have hcont_F' : Continuous (F' R) :=
    ((hcont_fd.comp_continuous ((continuous_const_smul R).comp continuous_subtype_val)
      (smul_sphere_mem_ball hR)).clm_apply continuous_subtype_val).mul (continuous_eval_sphere P)
  have hbound : ∀ᵐ ξ ∂μSphere N, ∀ r ∈ Metric.ball R δ, ‖F' r ξ‖ ≤ max M₁ 0 * max M₂ 0 :=
    ae_of_all _ fun ξ r hr ↦ by
      have hop : ‖fderiv ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N)))
          (ξ : EuclideanSpace ℝ (Fin N))‖ ≤ ‖fderiv ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N)))‖ := by
        simpa [norm_eq_of_mem_sphere ξ] using ContinuousLinearMap.le_opNorm
          (fderiv ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N)))) (ξ : EuclideanSpace ℝ (Fin N))
      rw [show ‖F' r ξ‖ = ‖fderiv ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N)))
          (ξ : EuclideanSpace ℝ (Fin N))‖ * ‖MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P‖
          from norm_mul _ _]
      exact mul_le_mul (hop.trans ((hM₁ _ (h_mem_r₀ hr ξ)).trans (le_max_left _ _)))
        ((hM₂ ξ (mem_univ ξ)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hdiff : ∀ᵐ ξ ∂μSphere N, ∀ r ∈ Metric.ball R δ, HasDerivAt (fun t ↦ F t ξ) (F' r ξ) r :=
    ae_of_all _ fun ξ r hr ↦ by
      have hud : DifferentiableAt ℝ u (r • (ξ : EuclideanSpace ℝ (Fin N))) :=
        ((hu.mono Metric.ball_subset_closedBall).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr₀_lt
            (h_mem_r₀ hr ξ)))).differentiableAt (by norm_num)
      exact (hud.hasFDerivAt.comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const (ξ : EuclideanSpace ℝ (Fin N)))).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds R hδ_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds R hδ_pos) fun r hr ↦
      (hcont_F hr).aestronglyMeasurable)
    (integrable_toSphere (hcont_F (Metric.mem_ball_self hδ_pos)))
    hcont_F'.aestronglyMeasurable hbound (integrable_const _) hdiff).2

private lemma tendsto_integral_sphere_nhdsLT {N : ℕ} {G : ℝ → S1 N → ℝ}
    (hG_cont : ∀ r ∈ Ioo (0 : ℝ) 1, Continuous (G r))
    (hG_lim : ∀ ξ : S1 N, Tendsto (fun r ↦ G r ξ) (𝓝[<] 1) (𝓝 (G 1 ξ)))
    {M : ℝ} (hG_bound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ : S1 N, ‖G r ξ‖ ≤ M) :
    Tendsto (fun r ↦ ∫ ξ : S1 N, G r ξ ∂μSphere N) (𝓝[<] 1)
      (𝓝 (∫ ξ : S1 N, G 1 ξ ∂μSphere N)) :=
  MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
      (hG_cont r hr).aestronglyMeasurable)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ae_of_all _ (hG_bound r hr))
    (integrable_const _) (ae_of_all _ hG_lim)

private lemma tendsto_smul_closedBall_nhdsLT {N : ℕ} (ξ : S1 N) :
    Tendsto (fun r : ℝ ↦ r • (ξ : EuclideanSpace ℝ (Fin N))) (𝓝[<] 1)
      (𝓝[Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1]
        ((1 : ℝ) • (ξ : EuclideanSpace ℝ (Fin N)))) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦
        smul_sphere_mem_closedBall ⟨hr.1.le, hr.2.le⟩ ξ⟩

private lemma tendsto_sphericalProjection_nhdsLT {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (P : MvPolynomial (Fin N) ℝ) :
    Tendsto (sphericalProjection N u P) (𝓝[<] 1) (𝓝 (sphericalProjection N u P 1)) := by
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
      hu.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_eval_sphere P).continuousOn
  refine tendsto_integral_sphere_nhdsLT
    (G := fun r ξ ↦ u (r • (ξ : EuclideanSpace ℝ (Fin N))) *
      MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P)
    (M := max M₁ 0 * max M₂ 0)
    (fun r hr ↦ (hu.continuousOn.comp_continuous ((continuous_const_smul r).comp
      continuous_subtype_val) fun ξ ↦ smul_sphere_mem_closedBall ⟨hr.1.le, hr.2.le⟩ ξ).mul
      (continuous_eval_sphere P))
    (fun ξ ↦ ((hu.continuousOn _ (smul_sphere_mem_closedBall ⟨zero_le_one, le_rfl⟩ ξ)).tendsto
      |>.comp (tendsto_smul_closedBall_nhdsLT ξ)).mul_const _)
    fun r hr ξ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul ((hM₁ _ (smul_sphere_mem_closedBall ⟨hr.1.le, hr.2.le⟩ ξ)).trans
    (le_max_left _ _)) ((hM₂ ξ (mem_univ ξ)).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma tendsto_robin_bc_sphericalProjection {N : ℕ} {α μ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u)
    (P : MvPolynomial (Fin N) ℝ) :
    Tendsto (fun R : ℝ ↦ deriv (sphericalProjection N u P) R + α * sphericalProjection N u P R)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hu_cd, _, _, hu_bc⟩ := (isBallRobinEigenpair_iff ..).mp hu
  have hfd_cont : ContinuousOn
      (fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    hu_cd.continuousOn_fderivWithin (uniqueDiffOn_closedBall_zero_one N) (by norm_num)
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn hfd_cont
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_eval_sphere P).continuousOn
  let g : ℝ → S1 N → ℝ := fun R ξ ↦
    fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
        (R • (ξ : EuclideanSpace ℝ (Fin N))) (ξ : EuclideanSpace ℝ (Fin N)) *
      MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P
  have hg_deriv : ∀ᶠ R in 𝓝[<] (1 : ℝ),
      deriv (sphericalProjection N u P) R = ∫ ξ : S1 N, g R ξ ∂μSphere N :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦ by
      rw [(hasDerivAt_sphericalProjection hu_cd P hR).deriv]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only [g]; rw [fderivWithin_closedBall_eq_fderiv hu_cd (smul_sphere_mem_ball hR ξ)])
  have hlim_deriv : Tendsto (deriv (sphericalProjection N u P)) (𝓝[<] 1)
      (𝓝 (∫ ξ : S1 N, g 1 ξ ∂μSphere N)) := by
    have hG_lim (ξ : S1 N) : Tendsto (fun r ↦ g r ξ) (𝓝[<] 1) (𝓝 (g 1 ξ)) := by
      have h1 : ContinuousAt (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
          L (ξ : EuclideanSpace ℝ (Fin N)))
          (fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
            ((1 : ℝ) • (ξ : EuclideanSpace ℝ (Fin N)))) :=
        (continuous_id.clm_apply continuous_const).continuousAt
      exact (h1.tendsto.comp ((hfd_cont _ (smul_sphere_mem_closedBall
        ⟨zero_le_one, le_rfl⟩ ξ)).tendsto.comp (tendsto_smul_closedBall_nhdsLT ξ))).mul_const _
    refine (tendsto_integral_sphere_nhdsLT (G := g) (M := max M₁ 0 * max M₂ 0)
      (fun R hR ↦ (((hfd_cont.comp_continuous ((continuous_const_smul R).comp
        continuous_subtype_val) fun ξ ↦ smul_sphere_mem_closedBall ⟨hR.1.le, hR.2.le⟩ ξ).clm_apply
        continuous_subtype_val).mul (continuous_eval_sphere P)))
      hG_lim fun R hR ξ ↦ ?_).congr' (hg_deriv.mono fun _ h ↦ h.symm)
    have hop := ContinuousLinearMap.le_opNorm
      (fderivWithin ℝ u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
        (R • (ξ : EuclideanSpace ℝ (Fin N)))) (ξ : EuclideanSpace ℝ (Fin N))
    rw [norm_eq_of_mem_sphere ξ, mul_one] at hop
    rw [show ‖g R ξ‖ = _ from norm_mul _ _]
    exact mul_le_mul (hop.trans ((hM₁ _ (smul_sphere_mem_closedBall
        ⟨hR.1.le, hR.2.le⟩ ξ)).trans (le_max_left _ _)))
      ((hM₂ ξ (mem_univ ξ)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have h1 : Integrable (g 1) (μSphere N) :=
    integrable_toSphere (((hfd_cont.comp_continuous ((continuous_const_smul 1).comp
      continuous_subtype_val) fun ξ ↦ smul_sphere_mem_closedBall ⟨zero_le_one, le_rfl⟩ ξ).clm_apply
      continuous_subtype_val).mul (continuous_eval_sphere P))
  have hsum_zero : (∫ ξ : S1 N, g 1 ξ ∂μSphere N) + α * sphericalProjection N u P 1 = 0 := by
    rw [sphericalProjection, ← integral_const_mul, ← integral_add h1
      ((integrable_mul_eval_sphere hu_cd.continuousOn P ⟨zero_le_one, le_rfl⟩).const_mul α)]
    simp_rw [show ∀ ξ : S1 N, g 1 ξ + α * (u ((1 : ℝ) • (ξ : EuclideanSpace ℝ (Fin N))) *
        MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P) = 0 from fun ξ ↦ by
      dsimp only [g]; rw [one_smul]
      linear_combination MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P * hu_bc ξ,
      integral_zero]
  rw [← hsum_zero]; exact hlim_deriv.add ((tendsto_sphericalProjection_nhdsLT hu_cd P).const_mul α)

private lemma fderiv_comp_const_smul {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f (R • x)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ f (R • y)) x = R • fderiv ℝ f (R • x) := by
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ f (R • y))
      ((fderiv ℝ f (R • x)).comp (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R)
  rw [hcomp.fderiv]; ext v; simp

private lemma laplacian_comp_const_smul {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {R : ℝ} {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f (R • x)) :
    Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ f (R • y)) x = R ^ 2 * Δ f (R • x) := by
  have hf_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (R • y) :=
    ((continuous_const_smul R).continuousAt.tendsto.eventually (hf.eventually (by decide))).mono
      fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hf_fd_diff : DifferentiableAt ℝ (fderiv ℝ f) (R • x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ f (R • y)) x :=
    hf.comp x (contDiff_id.const_smul R).contDiffAt
  have hg_fd_diff := (hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hg_fd_diff,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_fd_diff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ f (R • z)) y (b i)) =ᶠ[𝓝 x]
      fun y ↦ R * fderiv ℝ f (R • y) (b i) :=
    hf_diff_nhds.mono fun y hy ↦ by dsimp only; rw [fderiv_comp_const_smul hy]; simp
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ f (R • y) (b i))
      ((fderiv ℝ (fun z ↦ fderiv ℝ f z (b i)) (R • x)).comp
        (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) x :=
    ((hf_fd_diff.clm_apply (differentiableAt_const (b i)))).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R)
  rw [hfun.fderiv_eq, (h1.const_mul R).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]; ring

private lemma wronskian_sphericalProjection_eq_zero {N : ℕ} (hN : 2 ≤ N) {μ : ℝ}
    {u w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hw : ContDiff ℝ 2 w)
    (hPDE_u : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -Δ u x = μ * u x)
    (hPDE_w : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -Δ w x = μ * w x)
    {P : MvPolynomial (Fin N) ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ R ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f R)
    (hw_sep : ∀ R : ℝ, 0 < R → ∀ ξ : S1 N, w (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      f R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P)
    {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    deriv f R * sphericalProjection N u P R - f R * deriv (sphericalProjection N u P) R = 0 := by
  let uR : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u (R • y)
  let wR : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ w (R • y)
  let U : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 (1 / R)
  have hu_ball := hu.mono Metric.ball_subset_closedBall
  have h_smul_maps : MapsTo (fun y : EuclideanSpace ℝ (Fin N) ↦ R • y) U
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.1.le]
    calc R * ‖y‖ < R * (1 / R) := mul_lt_mul_of_pos_left hy hR.1
      _ = 1 := mul_one_div_cancel hR.1.ne'
  have huR_cd : ContDiffOn ℝ 2 uR U :=
    hu_ball.comp (contDiff_id.const_smul R).contDiffOn h_smul_maps
  have hwR_cd : ContDiff ℝ 2 wR := hw.comp (contDiff_id.const_smul R)
  have hgreen := TauCeti.PDE.green_second_identity_unitBall (by omega : 1 ≤ N) Metric.isOpen_ball
    (Metric.closedBall_subset_ball ((one_lt_div hR.1).mpr hR.2)) huR_cd hwR_cd.contDiffOn
  have hlhs_zero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      (uR x * Δ wR x - Δ uR x * wR x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_, integral_zero]
    have hRx : R • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hR.1.le]; nlinarith [norm_nonneg x, hR.2]
    dsimp only [uR, wR]
    rw [laplacian_comp_const_smul (hu_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hRx)),
      laplacian_comp_const_smul hw.contDiffAt]
    linear_combination R ^ 2 * w (R • x) * hPDE_u (R • x) hRx -
      R ^ 2 * u (R • x) * hPDE_w (R • x) hRx
  have hw_rderiv (ξ : S1 N) :
      fderiv ℝ w (R • (ξ : EuclideanSpace ℝ (Fin N))) (ξ : EuclideanSpace ℝ (Fin N)) =
        deriv f R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P := by
    have h1 := (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt R
      (by simpa using (hasDerivAt_id R).smul_const (ξ : EuclideanSpace ℝ (Fin N)))
    have hev : (fun r : ℝ ↦ w (r • (ξ : EuclideanSpace ℝ (Fin N)))) =ᶠ[𝓝 R]
        fun r : ℝ ↦ f r * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P :=
      Filter.eventually_of_mem (Ioi_mem_nhds hR.1) fun r hr ↦ hw_sep r hr ξ
    exact h1.unique (((hf_diff R hR).hasDerivAt.mul_const _).congr_of_eventuallyEq hev)
  have hu_diff_sphere (ξ : S1 N) :
      DifferentiableAt ℝ u (R • (ξ : EuclideanSpace ℝ (Fin N))) :=
    (hu_ball.contDiffAt (Metric.isOpen_ball.mem_nhds
      (smul_sphere_mem_ball hR ξ))).differentiableAt (by norm_num)
  have hrad_eq (ξ : S1 N) :
      uR (ξ : EuclideanSpace ℝ (Fin N)) * TauCeti.PDE.radialDeriv wR (ξ : EuclideanSpace ℝ (Fin N))
        - TauCeti.PDE.radialDeriv uR (ξ : EuclideanSpace ℝ (Fin N)) *
          wR (ξ : EuclideanSpace ℝ (Fin N)) =
      R * (deriv f R * (u (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P) -
          f R * (fderiv ℝ u (R • (ξ : EuclideanSpace ℝ (Fin N))) (ξ : EuclideanSpace ℝ (Fin N)) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P)) := by
    rw [TauCeti.PDE.radialDeriv_apply, TauCeti.PDE.radialDeriv_apply]; dsimp only [uR, wR]
    rw [fderiv_comp_const_smul (hu_diff_sphere ξ),
      fderiv_comp_const_smul (hw.differentiable (by norm_num) _),
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hw_rderiv ξ, hw_sep R hR.1 ξ]; ring
  have hint2 : Integrable (fun ξ : S1 N ↦ f R * (fderiv ℝ u (R • (ξ : EuclideanSpace ℝ (Fin N)))
      (ξ : EuclideanSpace ℝ (Fin N)) *
      MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P)) (μSphere N) :=
    integrable_toSphere (((((continuousOn_fderiv_ball hu).comp_continuous
      ((continuous_const_smul R).comp continuous_subtype_val)
      (smul_sphere_mem_ball hR)).clm_apply continuous_subtype_val).mul
      (continuous_eval_sphere P)).const_mul _)
  rw [hlhs_zero] at hgreen; simp_rw [hrad_eq] at hgreen
  rw [integral_const_mul,
    integral_sub ((integrable_mul_eval_sphere hu.continuousOn P ⟨hR.1.le, hR.2.le⟩).const_mul
      (deriv f R)) hint2,
    integral_const_mul, integral_const_mul, ← sphericalProjection,
    ← (hasDerivAt_sphericalProjection hu P hR).deriv] at hgreen
  exact (mul_eq_zero.mp hgreen.symm).resolve_left hR.1.ne'

/-! ## Section 2: Elementary Locally-Constant Wronskian Proportionality Lemma -/

private lemma div_eq_of_wronskian_eq_zero_on_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f r)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g r)
    (hW : ∀ r ∈ Ioo (0 : ℝ) 1, deriv f r * g r - f r * deriv g r = 0)
    (hne : ∀ r ∈ Icc a b, f r ≠ 0) : g b / f b = g a / f a := by
  have hcont : ContinuousOn (fun r ↦ g r / f r) (Icc a b) := fun r hr ↦
    ((hg r (hsub hr)).continuousAt.div (hf r (hsub hr)).continuousAt (hne r hr)).continuousWithinAt
  have hderiv : ∀ r ∈ Ioo a b, HasDerivAt (fun t ↦ g t / f t) 0 r := fun r hr ↦ by
    have h := Ioo_subset_Icc_self hr
    refine ((hg r (hsub h)).hasDerivAt.div (hf r (hsub h)).hasDerivAt (hne r h)).congr_deriv ?_
    rw [show deriv g r * f r - g r * deriv f r = 0 by linarith [hW r (hsub h)], zero_div]
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ g t / f t) (fun _ ↦ 0) hab hcont hderiv
  have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne'); linarith

private lemma eq_const_mul_of_wronskian_eq_zero {f g : ℝ → ℝ}
    (hf : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f r)
    (hg : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ g r)
    (hW : ∀ r ∈ Ioo (0 : ℝ) 1, deriv f r * g r - f r * deriv g r = 0)
    (hsimple : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≠ 0 ∨ deriv f r ≠ 0) :
    ∃ c : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, g r = c * f r := by
  let c : ℝ → ℝ := fun r ↦ if f r ≠ 0 then g r / f r else deriv g r / deriv f r
  have hc_ne {t : ℝ} (ht : f t ≠ 0) : c t = g t / f t := ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hc_eq {t : ℝ} (ht : f t = 0) : c t = deriv g t / deriv f t :=
    ite_eq_right_iff.mpr fun h ↦ absurd ht h
  have hg_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hfr : f r = 0) : g r = 0 := by
    have h := hW r hr; rw [hfr, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ((hsimple r hr).resolve_left (not_not.mpr hfr))
  have hdiv {a b : ℝ} (hab : a < b) (ha : 0 < a) (hb : b < 1) (hne : ∀ s ∈ Icc a b, f s ≠ 0) :
      g b / f b = g a / f a :=
    div_eq_of_wronskian_eq_zero_on_Icc hab
      (fun s hs ↦ ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩) hf hg hW hne
  have hloc : IsLocallyConstant (fun x : Ioo (0 : ℝ) 1 ↦ c x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]; rintro ⟨R₀, hR₀⟩
    by_cases hfr0 : f R₀ ≠ 0
    · obtain ⟨δ, _, hδ⟩ :=
        Metric.eventually_nhds_iff.mp ((hf R₀ hR₀).continuousAt.eventually_ne hfr0)
      filter_upwards [continuous_subtype_val.continuousAt
        (Ioo_mem_nhds (by linarith : R₀ - δ < R₀) (by linarith : R₀ < R₀ + δ))] with ⟨r, hr⟩ hy
      have hne (t : ℝ) (ht : t ∈ Ioo (R₀ - δ) (R₀ + δ)) : f t ≠ 0 :=
        hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      change c r = c R₀; rw [hc_ne (hne r hy), hc_ne hfr0]
      rcases lt_trichotomy r R₀ with hlt | rfl | hgt
      · exact (hdiv hlt hr.1 hR₀.2 fun s hs ↦
          hne s ⟨by linarith [hy.1, hs.1], by linarith [hs.2]⟩).symm
      · rfl
      · exact hdiv hgt hR₀.1 hr.2 fun s hs ↦
          hne s ⟨by linarith [hs.1], by linarith [hy.2, hs.2]⟩
    · push Not at hfr0
      have hfd0 := (hsimple R₀ hR₀).resolve_left (not_not.mpr hfr0)
      have hgr0 : g R₀ = 0 := hg_zero hR₀ hfr0
      have hslope_f := hasDerivAt_iff_tendsto_slope.mp (hf R₀ hR₀).hasDerivAt
      have hratio : Tendsto (fun t ↦ g t / f t) (𝓝[≠] R₀) (𝓝 (deriv g R₀ / deriv f R₀)) :=
        ((hasDerivAt_iff_tendsto_slope.mp (hg R₀ hR₀).hasDerivAt).div hslope_f hfd0).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          dsimp only [Pi.div_apply]
          rw [slope_def_field, slope_def_field, hfr0, hgr0, sub_zero, sub_zero]
          field_simp [sub_ne_zero.mpr ht])
      have hf_ev : ∀ᶠ t in 𝓝[≠] R₀, f t ≠ 0 := by
        filter_upwards [hslope_f.eventually_ne hfd0, self_mem_nhdsWithin] with t hst _ hft
        exact hst (by rw [slope_def_field, hft, hfr0, sub_self, zero_div])
      obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf_ev)
      filter_upwards [continuous_subtype_val.continuousAt
        (Ioo_mem_nhds (by linarith : R₀ - δ < R₀) (by linarith : R₀ < R₀ + δ))]
        with ⟨r, hr⟩ hy
      have hne_p (t : ℝ) (ht : t ∈ Ioo (R₀ - δ) (R₀ + δ)) (hne : t ≠ R₀) : f t ≠ 0 :=
        hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hne
      change c r = c R₀
      rcases lt_trichotomy r R₀ with hlt | rfl | hgt
      · rw [hc_ne (hne_p r hy hlt.ne), hc_eq hfr0]
        refine tendsto_nhds_unique (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hlt) fun t ht ↦
            (hdiv ht.1 hr.1 (lt_trans ht.2 hR₀.2) fun s hs ↦ hne_p s
              ⟨by linarith [hy.1, hs.1], by linarith [ht.2, hs.2]⟩
              (by linarith [ht.2, hs.2])).symm))
          (hratio.mono_left (nhdsWithin_mono R₀ fun _ h ↦ ne_of_lt h))
      · rfl
      · rw [hc_ne (hne_p r hy hgt.ne'), hc_eq hfr0]
        refine tendsto_nhds_unique (tendsto_const_nhds.congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT hgt) fun t ht ↦
            hdiv ht.2 (lt_trans hR₀.1 ht.1) hr.2 fun s hs ↦ hne_p s
              ⟨by linarith [ht.1, hs.1], by linarith [hy.2, hs.2]⟩ (by linarith [ht.1, hs.1])))
          (hratio.mono_left (nhdsWithin_mono R₀ fun _ h ↦ ne_of_gt h))
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨c (1 / 2), fun r hr ↦ ?_⟩
  rw [← hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨r, hr⟩)
    (mem_univ ⟨1 / 2, hhalf⟩)]
  by_cases hfr : f r ≠ 0
  · rw [hc_ne hfr, div_mul_cancel₀ (g r) hfr]
  · push Not at hfr; rw [hfr, hg_zero hr hfr, mul_zero]

private lemma sphericalProjection_prop_of_mode {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ}
    {u w : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u)
    (hw : ContDiff ℝ 2 w)
    (hPDE_w : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, -Δ w x = μ * w x)
    {P : MvPolynomial (Fin N) ℝ} {f : ℝ → ℝ}
    (hf_diff : ∀ R ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f R)
    (hf_cd : ContDiffAt ℝ 2 f 1)
    (hsimple : ∀ R ∈ Ioo (0 : ℝ) 1, f R ≠ 0 ∨ deriv f R ≠ 0)
    (hw_sep : ∀ R : ℝ, 0 < R → ∀ ξ : S1 N, w (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      f R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P) :
    ∃ c : ℝ, (∀ R ∈ Ioc (0 : ℝ) 1, sphericalProjection N u P R = c * f R) ∧
      c * (deriv f 1 + α * f 1) = 0 := by
  obtain ⟨hu_cd, _, hu_pde, _⟩ := (isBallRobinEigenpair_iff ..).mp hu
  have hg_diff (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ (sphericalProjection N u P) R :=
    (hasDerivAt_sphericalProjection hu_cd P hR).differentiableAt
  obtain ⟨c, hc_Ioo⟩ := eq_const_mul_of_wronskian_eq_zero hf_diff hg_diff
    (fun R hR ↦ wronskian_sphericalProjection_eq_zero hN hu_cd hw hu_pde hPDE_w hf_diff hw_sep hR)
    hsimple
  have hf_cont : ContinuousAt f 1 := hf_cd.continuousAt
  have hf'_cont : ContinuousAt (deriv f) 1 :=
    (hf_cd.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hc_one : sphericalProjection N u P 1 = c * f 1 :=
    tendsto_nhds_unique ((tendsto_sphericalProjection_nhdsLT hu_cd P).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦ hc_Ioo R hR))
      ((hf_cont.tendsto.mono_left nhdsWithin_le_nhds).const_mul c)
  have hc : ∀ R ∈ Ioc (0 : ℝ) 1, sphericalProjection N u P R = c * f R := fun R hR ↦
    (eq_or_lt_of_le hR.2).elim (fun h ↦ h ▸ hc_one) (fun hlt ↦ hc_Ioo R ⟨hR.1, hlt⟩)
  refine ⟨c, hc, ?_⟩
  have hderiv_ev : ∀ᶠ R in 𝓝[<] (1 : ℝ), deriv (sphericalProjection N u P) R +
      α * sphericalProjection N u P R = c * deriv f R + α * (c * f R) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun R hR ↦ by
      have hev : sphericalProjection N u P =ᶠ[𝓝 R] fun t ↦ c * f t :=
        Filter.eventually_of_mem (Ioo_mem_nhds hR.1 hR.2) fun t ht ↦ hc_Ioo t ht
      rw [hev.deriv_eq, (hf_diff R hR).hasDerivAt.const_mul c |>.deriv, hc_Ioo R hR]
  have hlim_rhs : Tendsto (fun R ↦ c * deriv f R + α * (c * f R)) (𝓝[<] 1)
      (𝓝 (c * deriv f 1 + α * (c * f 1))) :=
    ((hf'_cont.tendsto.mono_left nhdsWithin_le_nhds).const_mul c).add
      (((hf_cont.tendsto.mono_left nhdsWithin_le_nhds).const_mul c).const_mul α)
  have hzero := tendsto_nhds_unique
    ((tendsto_robin_bc_sphericalProjection hu P).congr' hderiv_ev) hlim_rhs
  linarith

private lemma norm_smul_sphere {N : ℕ} {R : ℝ} (hR : 0 < R) (ξ : S1 N) :
    ‖R • (ξ : EuclideanSpace ℝ (Fin N))‖ = R ∧ R • (ξ : EuclideanSpace ℝ (Fin N)) ≠ 0 := by
  have h : ‖R • (ξ : EuclideanSpace ℝ (Fin N))‖ = R := by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hR.le]
  exact ⟨h, norm_pos_iff.mp (h.symm ▸ hR)⟩

private lemma ballCartesianPosMode_smul_sphere {N l : ℕ} {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous l) (ξ : S1 N) :
    ballCartesianPosMode N l k P (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      ballRadialPosProfile N l k R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P := by
  obtain ⟨hn, hne⟩ := norm_smul_sphere hR ξ
  rw [ballCartesianPosMode_eq_radial_mul_sphereEval hk hP hne, MvPolynomial.sphereEval_apply]
  dsimp only; rw [hn, inv_smul_smul₀ hR.ne']

private lemma ballCartesianZeroMode_smul_sphere {N l : ℕ} {R : ℝ} (hR : 0 < R)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous l) (ξ : S1 N) :
    ballCartesianZeroMode N P (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      ballRadialZeroProfile l R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P := by
  obtain ⟨hn, hne⟩ := norm_smul_sphere hR ξ
  rw [ballCartesianZeroMode_eq_radial_mul_sphereEval hP hne, MvPolynomial.sphereEval_apply]
  dsimp only; rw [hn, inv_smul_smul₀ hR.ne']

private lemma ballCartesianNegMode_smul_sphere {N l : ℕ} {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous l) (ξ : S1 N) :
    ballCartesianNegMode N l k P (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      ballRadialNegProfile N l k R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P := by
  obtain ⟨hn, hne⟩ := norm_smul_sphere hR ξ
  rw [ballCartesianNegMode_eq_radial_mul_sphereEval hk hP hne, MvPolynomial.sphereEval_apply]
  dsimp only; rw [hn, inv_smul_smul₀ hR.ne']

private lemma sphericalProjection_prop_pos {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) (l : ℕ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) :
    ∃ c : ℝ,
      (∀ R ∈ Ioc (0 : ℝ) 1, sphericalProjection N u P R = c * ballRadialPosProfile N l (√μ) R) ∧
      c * robinBesselResidual (ballNu N) l α (√μ) = 0 := by
  have hk : 0 < √μ := sqrt_pos.mpr hμ
  have hsimple (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) :
      ballRadialPosProfile N l (√μ) R ≠ 0 ∨ deriv (ballRadialPosProfile N l (√μ)) R ≠ 0 := by
    by_cases h0 : ballRadialPosProfile N l (√μ) R = 0
    · refine Or.inr ?_; rw [ballRadialPosProfile_apply, mul_eq_zero] at h0
      have hJ0 := h0.resolve_left (rpow_pos_of_pos hR.1 _).ne'
      have hJ1 := besselJ_add_one_ne_zero_of_besselJ_eq_zero (ballNu_add_nat_nonneg hN l)
        (mul_pos hk hR.1) hJ0
      rw [deriv_ballRadialPosProfile N l hk hR.1, hJ0, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero hk.ne' (rpow_pos_of_pos hR.1 _).ne') hJ1
    · exact Or.inl h0
  obtain ⟨c, hc, hbc⟩ := sphericalProjection_prop_of_mode hN hu
    ((contDiff_ballCartesianPosMode N l (√μ) P).of_le (by norm_num))
    (fun x _ ↦ by rw [laplacian_ballCartesianPosMode (√μ) hP x, sq_sqrt hμ.le]; ring)
    (fun R hR ↦ (hasDerivAt_ballRadialPosProfile N l hk hR.1).differentiableAt)
    (((contDiffOn_ballRadialPosProfile N l hk).of_le (by norm_num)).contDiffAt
      (Ioi_mem_nhds zero_lt_one))
    hsimple
    (fun r hr ξ ↦ ballCartesianPosMode_smul_sphere hk hr
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 ξ)
  exact ⟨c, hc, by linear_combination c * deriv_ballRadialPosProfile_one_add_mul N l α hk - hbc⟩

private lemma sphericalProjection_prop_zero {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α 0 u) (l : ℕ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) :
    ∃ c : ℝ,
      (∀ R ∈ Ioc (0 : ℝ) 1, sphericalProjection N u P R = c * ballRadialZeroProfile l R) ∧
      c * ((l : ℝ) + α) = 0 := by
  obtain ⟨hPhom, hPΔ⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hP
  obtain ⟨c, hc, hbc⟩ := sphericalProjection_prop_of_mode hN hu
    ((contDiff_ballCartesianZeroMode N P).of_le (by norm_num))
    (fun x _ ↦ by
      rw [show ballCartesianZeroMode N P =
          (fun y : EuclideanSpace ℝ (Fin N) ↦ MvPolynomial.eval y P) from
        funext (ballCartesianZeroMode_apply N P), laplacian_eval_mvPolynomial, hPΔ, map_zero,
        neg_zero, zero_mul])
    (fun R hR ↦ (hasDerivAt_ballRadialZeroProfile l hR.1).differentiableAt)
    ((show ContDiff ℝ 2 (ballRadialZeroProfile l) from
      funext (ballRadialZeroProfile_apply l) ▸ (contDiff_id (n := 2)).pow l).contDiffAt)
    (fun R hR ↦ Or.inl (by rw [ballRadialZeroProfile_apply]; exact pow_ne_zero l hR.1.ne'))
    (fun r hr ξ ↦ ballCartesianZeroMode_smul_sphere hr hPhom ξ)
  exact ⟨c, hc, by linear_combination hbc - c * deriv_ballRadialZeroProfile_one_add_mul l α⟩

private lemma sphericalProjection_prop_neg {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ} (hμ : μ < 0)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) (l : ℕ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) :
    ∃ c : ℝ,
      (∀ R ∈ Ioc (0 : ℝ) 1, sphericalProjection N u P R = c * ballRadialNegProfile N l (√(-μ)) R) ∧
      c * robinModifiedBesselResidual (ballNu N) l α (√(-μ)) = 0 := by
  have hneg : 0 < -μ := neg_pos.mpr hμ; have hk : 0 < √(-μ) := sqrt_pos.mpr hneg
  obtain ⟨c, hc, hbc⟩ := sphericalProjection_prop_of_mode hN hu
    ((contDiff_ballCartesianNegMode N l (√(-μ)) P).of_le (by norm_num))
    (fun x _ ↦ by rw [laplacian_ballCartesianNegMode (√(-μ)) hP x, sq_sqrt hneg.le]; ring)
    (fun R hR ↦ (hasDerivAt_ballRadialNegProfile N l hk hR.1).differentiableAt)
    (((contDiffOn_ballRadialNegProfile N l hk).of_le (by norm_num)).contDiffAt
      (Ioi_mem_nhds zero_lt_one))
    (fun R hR ↦ Or.inl (ballRadialNegProfile_pos hN l hk hR.1).ne')
    (fun r hr ξ ↦ ballCartesianNegMode_smul_sphere hk hr
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1 ξ)
  exact ⟨c, hc, by linear_combination hbc - c * deriv_ballRadialNegProfile_one_add_mul N l α hk⟩

/-! ## Section 3: Full Classical Spectral Completeness and Divergence in $l$ -/

private lemma exists_m_of_robinBesselResidual_eq_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ)
    {k : ℝ} (hk : 0 < k) (hres : robinBesselResidual (ballNu N) l α k = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ k = robinRootPos (ballNu N) l α m ∧
      ballRobinEigenvalue N α l m = k ^ 2 := by
  have hν := ballNu_nonneg hN; have hνl := neg_one_lt_ballNu_add_nat hN l
  have hJ_ne : besselJ (ballNu N + (l : ℝ)) k ≠ 0 := fun hJ0 ↦ by
    have hJ1 := besselJ_add_one_ne_zero_of_besselJ_eq_zero (ballNu_add_nat_nonneg hN l) hk hJ0
    rw [robinBesselResidual_apply, hJ0, mul_zero, sub_zero] at hres
    exact hJ1 ((mul_eq_zero.mp hres).resolve_left hk.ne')
  have htilde := (tildeH_eq_iff_robinBesselResidual_eq_zero hk.ne' hJ_ne).mpr hres
  have hex : ∃ n : ℕ, k < besselJOrderZero (ballNu N + (l : ℝ)) n :=
    ((tendsto_besselJOrderZero_atTop hνl).eventually_gt_atTop k).exists
  classical
  let m : ℕ := Nat.find hex
  have hm_lt : k < besselJOrderZero (ballNu N + (l : ℝ)) m := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega, besselJOrderZero_zero] at hm_lt; linarith
  have hm_sub_le := not_lt.mp (Nat.find_min hex (by omega : m - 1 < m))
  rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
  · have hmem : k ∈ Ioo 0 (besselJOrderZero (ballNu N + (l : ℝ)) 1) := ⟨hk, hm_eq1 ▸ hm_lt⟩
    have hα_gt : -(l : ℝ) < α := by
      have hlt := strictMonoOn_tildeH_Ico_first_zero hν l
        ⟨le_rfl, besselJOrderZero_pos hνl le_rfl⟩ ⟨hk.le, hmem.2⟩ hk
      rwa [tildeH_zero, htilde] at hlt
    have hk_eq := eq_robinRootPos_one_of_tildeH_eq hν l hα_gt hmem htilde
    exact ⟨1, le_rfl, hk_eq, by rw [ballRobinEigenvalue_of_gt N hα_gt 1, hk_eq]⟩
  · have hm_sub_lt : besselJOrderZero (ballNu N + (l : ℝ)) (m - 1) < k :=
      lt_of_le_of_ne hm_sub_le fun heq ↦
        hJ_ne (heq ▸ besselJ_besselJOrderZero hνl (by omega : 1 ≤ m - 1))
    have hk_eq := eq_robinRootPos_of_tildeH_eq hν l α hm2 ⟨hm_sub_lt, hm_lt⟩ htilde
    exact ⟨m, hm1, hk_eq, by rw [ballRobinEigenvalue_of_two_le N α l hm2, hk_eq]⟩

private lemma sphericalProjection_eq_zero_of_forall_ne {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) (l : ℕ)
    (hne : ∀ m : ℕ, 1 ≤ m → ballRobinEigenvalue N α l m ≠ μ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l)
    {R : ℝ} (hR : R ∈ Ioc (0 : ℝ) 1) : sphericalProjection N u P R = 0 := by
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · obtain ⟨c, hc, hres⟩ := sphericalProjection_prop_neg hN hμ_neg hu l hP
    have hres_ne : robinModifiedBesselResidual (ballNu N) l α (√(-μ)) ≠ 0 := fun hz ↦ by
      have hk := sqrt_pos.mpr (neg_pos.mpr hμ_neg)
      have hhat :=
        (hatH_eq_iff_robinModifiedBesselResidual_eq_zero (neg_one_lt_ballNu_add_nat hN l) hk).mpr hz
      have hα_lt := hhat ▸ hatH_lt_neg_natCast (ballNu_nonneg hN) l hk
      have hk_eq := eq_robinRootNeg_of_hatH_eq (ballNu_nonneg hN) l hα_lt hk hhat
      refine hne 1 le_rfl ?_
      rw [ballRobinEigenvalue_one_of_lt N hα_lt, ← hk_eq, sq_sqrt (neg_pos.mpr hμ_neg).le, neg_neg]
    rw [hc R hR, (mul_eq_zero.mp hres).resolve_right hres_ne, zero_mul]
  · obtain ⟨c, hc, hres⟩ := sphericalProjection_prop_zero hN hu l hP
    rw [hc R hR, (mul_eq_zero.mp hres).resolve_right fun hz ↦
      hne 1 le_rfl (ballRobinEigenvalue_one_of_eq N (by linarith)), zero_mul]
  · obtain ⟨c, hc, hres⟩ := sphericalProjection_prop_pos hN hμ_pos hu l hP
    have hres_ne : robinBesselResidual (ballNu N) l α (√μ) ≠ 0 := fun hz ↦ by
      obtain ⟨m, hm, _, heig⟩ :=
        exists_m_of_robinBesselResidual_eq_zero hN α l (sqrt_pos.mpr hμ_pos) hz
      rw [sq_sqrt hμ_pos.le] at heig; exact hne m hm heig
    rw [hc R hR, (mul_eq_zero.mp hres).resolve_right hres_ne, zero_mul]

private lemma eq_zero_of_forall_integral_harmonic_eq_zero {N : ℕ} (hN : 2 ≤ N) {g : C(S1 N, ℝ)}
    (h : ∀ l : ℕ, ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
      ∫ ξ : S1 N, g ξ * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P ∂μSphere N = 0) :
    g = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let G : Lp ℝ 2 (μSphere N) := ContinuousMap.toLp 2 (μSphere N) ℝ g
  have horth : G ∈ (⨆ l : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin N) l)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hle : (⨆ l : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin N) l) ≤
        Submodule.orthogonal (Submodule.span ℝ {G}) := by
      refine iSup_le fun l w hw ↦ (Submodule.mem_orthogonal _ _).mpr fun z hz ↦ ?_
      rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      obtain ⟨Y, hY, rfl⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hw
      obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
      rw [inner_toLp_sphere g (MvPolynomial.sphereEval P),
        show ∫ ξ : S1 N, g ξ * MvPolynomial.sphereEval P ξ ∂μSphere N = 0 by
          simpa only [MvPolynomial.sphereEval_apply] using h l P hP, mul_zero]
    exact (real_inner_comm G v).trans
      (((Submodule.mem_orthogonal _ _).mp (hle hv)) G (Submodule.mem_span_singleton_self G))
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot,
    Submodule.mem_bot] at horth
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (μSphere N) (horth.trans (map_zero _).symm)

private lemma eq_zero_on_ball_of_forall_sphericalProjection_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hproj : ∀ l : ℕ, ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalProjection N v P R = 0) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, v x = 0 := by
  have hv_pos (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) (ξ : S1 N) :
      v (R • (ξ : EuclideanSpace ℝ (Fin N))) = 0 :=
    congrFun (congrArg DFunLike.coe (eq_zero_of_forall_integral_harmonic_eq_zero hN
      (g := ⟨fun ξ ↦ v (R • (ξ : EuclideanSpace ℝ (Fin N))),
        hv_cont.comp_continuous ((continuous_const_smul R).comp continuous_subtype_val)
          (smul_sphere_mem_ball hR)⟩)
      fun l P hP ↦ hproj l P hP R hR)) ξ
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; let e₀ := unitSpherePoint hN
    have hv_at0 : ContinuousAt v 0 :=
      hv_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hs0 : Tendsto (fun t : ℝ ↦ t • (e₀ : EuclideanSpace ℝ (Fin N))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • (e₀ : EuclideanSpace ℝ (Fin N))) 0 :=
        continuousAt_id.smul continuousAt_const
      simpa only [zero_smul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hv_at0.tendsto.comp hs0) (tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hv_pos t ht e₀).symm))
  · rw [Metric.mem_ball, dist_zero_right] at hx
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let ξ : S1 N := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx0)⟩
    rw [show x = ‖x‖ • (ξ : EuclideanSpace ℝ (Fin N)) by
      dsimp only [ξ]; rw [smul_inv_smul₀ hnorm_pos.ne']]
    exact hv_pos ‖x‖ ⟨hnorm_pos, hx⟩ ξ

/-- **Full classical spectral completeness (`Robin_spectral.tex`, Theorem 1.1, lines 224–227,
605–606)**: for every dimension $N \ge 2$, boundary parameter $\alpha \in \mathbb{R}$, and
$\mu \in \mathbb{R}$, $\mu$ is a classical Robin eigenvalue on $B \subset \mathbb{R}^N$ if and only
if $\mu = \mu_{l, m}$ for some $l \in \mathbb{N}$ and $m \ge 1$. -/
theorem isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue {N : ℕ} (hN : 2 ≤ N) (α μ : ℝ) :
    IsBallRobinEigenvalue N α μ ↔ ∃ l m : ℕ, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m := by
  constructor
  · intro hμ
    obtain ⟨u, hu⟩ := (isBallRobinEigenvalue_iff N α μ).mp hμ
    by_contra hnot
    have hproj : ∀ l : ℕ, ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
        ∀ R ∈ Ioo (0 : ℝ) 1, sphericalProjection N u P R = 0 := fun l P hP R hR ↦
      sphericalProjection_eq_zero_of_forall_ne hN hu l
        (fun m hm heq ↦ hnot ⟨l, m, hm, heq.symm⟩) hP ⟨hR.1, hR.2.le⟩
    obtain ⟨hu_cd, ⟨x, hx_mem, hx_ne⟩, _, _⟩ := (isBallRobinEigenpair_iff ..).mp hu
    exact hx_ne (eq_zero_on_ball_of_forall_sphericalProjection_eq_zero hN
      (hu_cd.continuousOn.mono Metric.ball_subset_closedBall) hproj x hx_mem)
  · rintro ⟨l, m, hm, rfl⟩; exact isBallRobinEigenvalue_ballRobinEigenvalue hN α l hm

/-! ## Section 4: Exact Classical Eigenspace Characterization (Theorem 1.1(b)) -/

private lemma eval_smul_mv {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (a : ℝ)
    (P : MvPolynomial (Fin N) ℝ) : MvPolynomial.eval x (a • P) = a * MvPolynomial.eval x P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private noncomputable def ballRobinRadialProfile (N : ℕ) (α : ℝ) (l m : ℕ) (r : ℝ) : ℝ :=
  if -(l : ℝ) < α ∨ 2 ≤ m then ballRadialPosProfile N l (robinRootPos (ballNu N) l α m) r
  else if α = -(l : ℝ) then ballRadialZeroProfile l r
  else ballRadialNegProfile N l (robinRootNeg (ballNu N) l α) r

private lemma ballRobinRadialProfile_of_gt_or_two_le (N : ℕ) {α : ℝ} {l m : ℕ}
    (h : -(l : ℝ) < α ∨ 2 ≤ m) (r : ℝ) :
    ballRobinRadialProfile N α l m r =
      ballRadialPosProfile N l (robinRootPos (ballNu N) l α m) r :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ballRobinRadialProfile_one_of_eq (N : ℕ) {α : ℝ} {l : ℕ} (hα : α = -(l : ℝ))
    (r : ℝ) : ballRobinRadialProfile N α l 1 r = ballRadialZeroProfile l r := by
  have h1 : ¬ (-(l : ℝ) < α ∨ 2 ≤ (1 : ℕ)) := by rw [hα]; push Not; exact ⟨le_rfl, by omega⟩
  rw [ballRobinRadialProfile, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_left_iff.mpr fun h ↦ absurd hα h]

private lemma ballRobinRadialProfile_one_of_lt (N : ℕ) {α : ℝ} {l : ℕ} (hα : α < -(l : ℝ))
    (r : ℝ) : ballRobinRadialProfile N α l 1 r =
      ballRadialNegProfile N l (robinRootNeg (ballNu N) l α) r := by
  have h1 : ¬ (-(l : ℝ) < α ∨ 2 ≤ (1 : ℕ)) := by push Not; exact ⟨hα.le, by omega⟩
  rw [ballRobinRadialProfile, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne]

private lemma robinRootPos_pos_of_gt_or_two_le {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l m : ℕ}
    (hm : 1 ≤ m) (h : -(l : ℝ) < α ∨ 2 ≤ m) : 0 < robinRootPos (ballNu N) l α m :=
  h.elim (fun hα ↦ (eq_or_lt_of_le hm).elim (fun h1 ↦ h1 ▸ robinRootPos_one_pos (ballNu_nonneg hN)
    l hα) (robinRootPos_pos_of_two_le (ballNu_nonneg hN) l α))
    (robinRootPos_pos_of_two_le (ballNu_nonneg hN) l α)

private lemma continuous_ballRobinMode (N : ℕ) (α : ℝ) (l : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (P : MvPolynomial (Fin N) ℝ) : Continuous (ballRobinMode N α l m P) := by
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m
  · rw [ballRobinMode_of_gt_or_two_le N hgt P]; exact (contDiff_ballCartesianPosMode ..).continuous
  · push Not at hgt; obtain rfl : m = 1 := by omega
    rcases eq_or_lt_of_le hgt.1 with hα | hα
    · rw [ballRobinMode_one_of_eq N hα P]; exact (contDiff_ballCartesianZeroMode ..).continuous
    · rw [ballRobinMode_one_of_lt N hα P]; exact (contDiff_ballCartesianNegMode ..).continuous

private lemma ballRobinMode_smul_sphere {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous l) {R : ℝ} (hR : 0 < R)
    (ξ : S1 N) : ballRobinMode N α l m P (R • (ξ : EuclideanSpace ℝ (Fin N))) =
      ballRobinRadialProfile N α l m R * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) P := by
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m
  · rw [ballRobinMode_of_gt_or_two_le N hgt P, ballRobinRadialProfile_of_gt_or_two_le N hgt R]
    exact ballCartesianPosMode_smul_sphere (robinRootPos_pos_of_gt_or_two_le hN hm hgt) hR hP ξ
  · push Not at hgt; obtain rfl : m = 1 := by omega
    rcases eq_or_lt_of_le hgt.1 with hα | hα
    · rw [ballRobinMode_one_of_eq N hα P, ballRobinRadialProfile_one_of_eq N hα R]
      exact ballCartesianZeroMode_smul_sphere hR hP ξ
    · rw [ballRobinMode_one_of_lt N hα P, ballRobinRadialProfile_one_of_lt N hα R]
      exact ballCartesianNegMode_smul_sphere (robinRootNeg_pos (ballNu_nonneg hN) l hα) hR hP ξ

private lemma exists_ballRobinRadialProfile_ne_zero {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (l : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : ∃ r ∈ Ioo (0 : ℝ) 1, ballRobinRadialProfile N α l m r ≠ 0 := by
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m
  · obtain ⟨r, hr, hne⟩ :=
      exists_ballRadialPosProfile_ne_zero hN l (robinRootPos_pos_of_gt_or_two_le hN hm hgt)
    exact ⟨r, hr, (ballRobinRadialProfile_of_gt_or_two_le N hgt r).symm ▸ hne⟩
  · push Not at hgt; obtain rfl : m = 1 := by omega
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rcases eq_or_lt_of_le hgt.1 with hα | hα
    · rw [ballRobinRadialProfile_one_of_eq N hα, ballRadialZeroProfile_apply]
      exact pow_ne_zero l (by norm_num)
    · rw [ballRobinRadialProfile_one_of_lt N hα]
      exact (ballRadialNegProfile_pos hN l (robinRootNeg_pos (ballNu_nonneg hN) l hα)
        (by norm_num)).ne'

private lemma sphericalProjection_prop_of_eq {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ} {l m : ℕ}
    (hm : 1 ≤ m) (heq : ballRobinEigenvalue N α l m = μ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u)
    {P : MvPolynomial (Fin N) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) :
    ∃ c : ℝ, ∀ R ∈ Ioc (0 : ℝ) 1,
      sphericalProjection N u P R = c * ballRobinRadialProfile N α l m R := by
  by_cases hgt : -(l : ℝ) < α ∨ 2 ≤ m
  · have hk := robinRootPos_pos_of_gt_or_two_le hN hm hgt
    have hμ : μ = (robinRootPos (ballNu N) l α m) ^ 2 := heq.symm.trans (hgt.elim
      (fun hα ↦ ballRobinEigenvalue_of_gt N hα m) (ballRobinEigenvalue_of_two_le N α l))
    obtain ⟨c, hc, _⟩ := sphericalProjection_prop_pos hN (hμ ▸ sq_pos_of_pos hk) hu l hP
    exact ⟨c, fun R hR ↦ by
      rw [hc R hR, hμ, sqrt_sq hk.le, ballRobinRadialProfile_of_gt_or_two_le N hgt R]⟩
  · push Not at hgt; obtain rfl : m = 1 := by omega
    rcases eq_or_lt_of_le hgt.1 with hα | hα
    · obtain rfl : μ = 0 := heq.symm.trans (ballRobinEigenvalue_one_of_eq N hα)
      obtain ⟨c, hc, _⟩ := sphericalProjection_prop_zero hN hu l hP
      exact ⟨c, fun R hR ↦ by rw [hc R hR, ballRobinRadialProfile_one_of_eq N hα R]⟩
    · have hk := robinRootNeg_pos (ballNu_nonneg hN) l hα
      have hμ : μ = -(robinRootNeg (ballNu N) l α) ^ 2 :=
        heq.symm.trans (ballRobinEigenvalue_one_of_lt N hα)
      obtain ⟨c, hc, _⟩ :=
        sphericalProjection_prop_neg hN (hμ ▸ neg_lt_zero.mpr (sq_pos_of_pos hk)) hu l hP
      exact ⟨c, fun R hR ↦ by
        rw [hc R hR, hμ, neg_neg, sqrt_sq hk.le, ballRobinRadialProfile_one_of_lt N hα R]⟩

private lemma exists_orthonormal_harmonic_basis (N l : ℕ) :
    ∃ (n : ℕ) (Qfun : Fin n → MvPolynomial (Fin N) ℝ),
      (∀ j, Qfun j ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) ∧
      (∀ i j, ∫ ξ : S1 N, MvPolynomial.sphereEval (Qfun i) ξ *
          MvPolynomial.sphereEval (Qfun j) ξ ∂μSphere N = if i = j then 1 else 0) ∧
      (∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, ∃ a : Fin n → ℝ, ∀ ξ : S1 N,
        MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
          ∑ j, a j * MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) (Qfun j)) := by
  let V := MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin N) l
  let b := stdOrthonormalBasis ℝ V
  have hlift (j : Fin (Module.finrank ℝ V)) :
      ∃ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
        ContinuousMap.toLp 2 (μSphere N) ℝ (MvPolynomial.sphereEval Q) =
          (b j : Lp ℝ 2 (μSphere N)) := by
    obtain ⟨Y, hY, hY_eq⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp (b j).2
    obtain ⟨Q, hQ, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
    exact ⟨Q, hQ, hY_eq⟩
  classical
  let Qfun : Fin (Module.finrank ℝ V) → MvPolynomial (Fin N) ℝ := fun j ↦ (hlift j).choose
  have hQlp (j) : ContinuousMap.toLp 2 (μSphere N) ℝ (MvPolynomial.sphereEval (Qfun j)) =
      (b j : Lp ℝ 2 (μSphere N)) := (hlift j).choose_spec.2
  refine ⟨Module.finrank ℝ V, Qfun, fun j ↦ (hlift j).choose_spec.1, fun i j ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [← inner_toLp_sphere, hQlp i, hQlp j]; exact orthonormal_iff_ite.mp b.orthonormal i j
  · let qLp : V := ⟨ContinuousMap.toLp 2 (μSphere N) ℝ (MvPolynomial.sphereEval Q),
      MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
        ⟨MvPolynomial.sphereEval Q, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hQ, rfl⟩⟩
    let a : Fin (Module.finrank ℝ V) → ℝ := fun j ↦ ⟪b j, qLp⟫_ℝ
    refine ⟨a, fun ξ ↦ ?_⟩
    let Q' : MvPolynomial (Fin N) ℝ := ∑ j, a j • Qfun j
    have hse_Q' : MvPolynomial.sphereEval Q' = ∑ j, a j • MvPolynomial.sphereEval (Qfun j) := by
      dsimp only [Q']; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ext η; simp [MvPolynomial.sphereEval_apply]
    have hmap : ContinuousMap.toLp 2 (μSphere N) ℝ (MvPolynomial.sphereEval Q) =
        ContinuousMap.toLp 2 (μSphere N) ℝ (MvPolynomial.sphereEval Q') := by
      rw [hse_Q', map_sum]; simp_rw [map_smul, hQlp]
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (b.sum_repr' qLp)).symm
    have hpt := congrArg (fun f : C(S1 N, ℝ) ↦ f ξ)
      (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (μSphere N) hmap)
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply] at hpt
    rw [hpt, show Q' = ∑ j, a j • Qfun j from rfl, map_sum (MvPolynomial.eval _)]
    exact Finset.sum_congr rfl fun j _ ↦ eval_smul_mv _ _ _

private lemma exists_harmonic_matching_projection {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ} {l m : ℕ}
    (hm : 1 ≤ m) (heq : ballRobinEigenvalue N α l m = μ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
      ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, ∀ R ∈ Ioc (0 : ℝ) 1,
        sphericalProjection N (ballRobinMode N α l m P) Q R = sphericalProjection N u Q R := by
  obtain ⟨n, Qfun, hQmem, horth, hspan⟩ := exists_orthonormal_harmonic_basis N l
  obtain ⟨r₀, hr₀_Ioo, hr₀_ne⟩ := exists_ballRobinRadialProfile_ne_zero hN α l hm
  let coeff_j : Fin n → ℝ := fun j ↦
    sphericalProjection N u (Qfun j) r₀ / ballRobinRadialProfile N α l m r₀
  let P : MvPolynomial (Fin N) ℝ := ∑ j, coeff_j j • Qfun j
  have hP_mem : P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hQmem j)
  have hP_hom : P.IsHomogeneous l := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP_mem).1
  have hmatch_j (j : Fin n) (R : ℝ) (hR : R ∈ Ioc (0 : ℝ) 1) :
      sphericalProjection N (ballRobinMode N α l m P) (Qfun j) R =
        sphericalProjection N u (Qfun j) R := by
    obtain ⟨c, hc⟩ := sphericalProjection_prop_of_eq hN hm heq hu (hQmem j)
    have hc_eq : c = coeff_j j := by
      dsimp only [coeff_j]; rw [hc r₀ ⟨hr₀_Ioo.1, hr₀_Ioo.2.le⟩, mul_div_cancel_right₀ c hr₀_ne]
    rw [hc R hR, hc_eq, sphericalProjection]
    have hpt (ξ : S1 N) : ballRobinMode N α l m P (R • (ξ : EuclideanSpace ℝ (Fin N))) *
          MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) (Qfun j) =
        ballRobinRadialProfile N α l m R * ∑ i, coeff_j i *
          (MvPolynomial.sphereEval (Qfun i) ξ * MvPolynomial.sphereEval (Qfun j) ξ) := by
      rw [ballRobinMode_smul_sphere hN α l hm hP_hom hR.1 ξ]
      dsimp only [P]; rw [map_sum (MvPolynomial.eval _), mul_assoc, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [eval_smul_mv, MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply]; ring
    have hint (i : Fin n) : Integrable (fun ξ : S1 N ↦ coeff_j i *
        (MvPolynomial.sphereEval (Qfun i) ξ * MvPolynomial.sphereEval (Qfun j) ξ)) (μSphere N) :=
      integrable_toSphere (((MvPolynomial.sphereEval (Qfun i)).continuous.mul
        (MvPolynomial.sphereEval (Qfun j)).continuous).const_mul _)
    simp_rw [hpt]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i,
      Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [integral_const_mul, horth i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ j) hnot),
      integral_const_mul, horth j j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, mul_comm]
  refine ⟨P, hP_mem, fun Q hQ R hR ↦ ?_⟩
  obtain ⟨a, hQ_sphere⟩ := hspan Q hQ
  have hexpand (f : EuclideanSpace ℝ (Fin N) → ℝ)
      (hf_cont : ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) :
      sphericalProjection N f Q R = ∑ j, a j * sphericalProjection N f (Qfun j) R := by
    rw [sphericalProjection]
    have hpt (ξ : S1 N) : f (R • (ξ : EuclideanSpace ℝ (Fin N))) *
          MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
        ∑ j, a j * (f (R • (ξ : EuclideanSpace ℝ (Fin N))) *
          MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) (Qfun j)) := by
      rw [hQ_sphere ξ, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]; rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_mul_eval_sphere hf_cont (Qfun j) ⟨hR.1.le, hR.2⟩).const_mul (a j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, sphericalProjection]
  rw [hexpand _ (continuous_ballRobinMode N α l hm P).continuousOn,
    hexpand _ ((isBallRobinEigenpair_iff ..).mp hu).1.continuousOn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hmatch_j j R hR]

/-- **General classical eigenspace decomposition (`Robin_spectral.tex`, Theorem 1.1(b), lines
229–235)**: every classical Robin eigenfunction $u$ of eigenvalue $\mu$ on the unit ball
$B \subset \mathbb{R}^N$ ($N \ge 2$) equals on $B$ a finite sum of separated eigenmodes
`ballRobinMode N α l m (P l)` over the finitely many pairs $(l, m)$ with $\mu_{l, m} = \mu$. -/
theorem ballRobinEigenpair_eq_sum_ballRobinMode {N : ℕ} (hN : 2 ≤ N) {α μ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) :
    ∃ (S : Finset (ℕ × ℕ)) (P : ℕ → MvPolynomial (Fin N) ℝ),
      (∀ p ∈ S, 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ) ∧
      (∀ l : ℕ, P l ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        u x = ∑ p ∈ S, ballRobinMode N α p.1 p.2 (P p.1) x := by
  classical
  let S : Finset (ℕ × ℕ) := (finite_ballRobinEigenvalue_eq hN α μ).toFinset
  have hS_iff (p : ℕ × ℕ) : p ∈ S ↔ 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ :=
    Set.Finite.mem_toFinset _
  have hm_uniq {l m₁ m₂ : ℕ} (h1 : (l, m₁) ∈ S) (h2 : (l, m₂) ∈ S) : m₁ = m₂ := by
    obtain ⟨hm₁, heq₁⟩ := (hS_iff (l, m₁)).mp h1; obtain ⟨hm₂, heq₂⟩ := (hS_iff (l, m₂)).mp h2
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact ((ballRobinEigenvalue_strictMono_m hN α l hm₁ hlt).ne (heq₁.trans heq₂.symm)).elim
    · rfl
    · exact ((ballRobinEigenvalue_strictMono_m hN α l hm₂ hgt).ne (heq₂.trans heq₁.symm)).elim
  have hex_P (l : ℕ) : ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
      ∀ m : ℕ, (l, m) ∈ S → ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, ∀ R ∈ Ioc (0 : ℝ) 1,
        sphericalProjection N (ballRobinMode N α l m P) Q R = sphericalProjection N u Q R := by
    by_cases hex : ∃ m : ℕ, (l, m) ∈ S
    · obtain ⟨m₀, hm₀⟩ := hex; obtain ⟨hm₀1, hm₀_eq⟩ := (hS_iff (l, m₀)).mp hm₀
      obtain ⟨P, hP, hmatch⟩ := exists_harmonic_matching_projection hN hm₀1 hm₀_eq hu
      exact ⟨P, hP, fun m hm Q hQ R hR ↦ by rw [hm_uniq hm hm₀]; exact hmatch Q hQ R hR⟩
    · exact ⟨0, Submodule.zero_mem _, fun m hm ↦ (hex ⟨m, hm⟩).elim⟩
  let P : ℕ → MvPolynomial (Fin N) ℝ := fun l ↦ (hex_P l).choose
  have hP_mem (l : ℕ) : P l ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l := (hex_P l).choose_spec.1
  refine ⟨S, P, fun p hp ↦ (hS_iff p).mp hp, hP_mem, ?_⟩
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    u x - ∑ p ∈ S, ballRobinMode N α p.1 p.2 (P p.1) x
  have hv_cont : ContinuousOn v (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (((isBallRobinEigenpair_iff ..).mp hu).1.continuousOn.mono Metric.ball_subset_closedBall).sub
      (continuous_finsetSum S fun p hp ↦
        continuous_ballRobinMode N α p.1 ((hS_iff p).mp hp).1 _).continuousOn
  have hproj_v : ∀ l : ℕ, ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
      ∀ R ∈ Ioo (0 : ℝ) 1, sphericalProjection N v Q R = 0 := by
    intro l Q hQ R hR
    have hint_mode (p : ℕ × ℕ) (hp : p ∈ S) :=
      integrable_mul_eval_sphere
        (continuous_ballRobinMode N α p.1 ((hS_iff p).mp hp).1 (P p.1)).continuousOn Q
        ⟨hR.1.le, hR.2.le⟩
    have hsplit : sphericalProjection N v Q R = sphericalProjection N u Q R -
        ∑ p ∈ S, sphericalProjection N (ballRobinMode N α p.1 p.2 (P p.1)) Q R := by
      rw [sphericalProjection]
      simp_rw [show ∀ ξ : S1 N, v (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
          u (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q -
          ∑ p ∈ S, ballRobinMode N α p.1 p.2 (P p.1) (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q from fun ξ ↦ by
        dsimp only [v]; rw [sub_mul, Finset.sum_mul]]
      rw [integral_sub
          (integrable_mul_eval_sphere ((isBallRobinEigenpair_iff ..).mp hu).1.continuousOn Q
            ⟨hR.1.le, hR.2.le⟩)
          (integrable_finsetSum S hint_mode), integral_finsetSum S hint_mode]; rfl
    have hterm_ne (p : ℕ × ℕ) (hp : p ∈ S) (hne : p.1 ≠ l) :
        sphericalProjection N (ballRobinMode N α p.1 p.2 (P p.1)) Q R = 0 := by
      rw [sphericalProjection]
      simp_rw [show ∀ ξ : S1 N, ballRobinMode N α p.1 p.2 (P p.1)
            (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
          ballRobinRadialProfile N α p.1 p.2 R *
            (MvPolynomial.sphereEval (P p.1) ξ * MvPolynomial.sphereEval Q ξ) from fun ξ ↦ by
        rw [ballRobinMode_smul_sphere hN α p.1 ((hS_iff p).mp hp).1
          (MvPolynomial.mem_harmonicSubmodule_iff.mp (hP_mem p.1)).1 hR.1 ξ]
        simp only [MvPolynomial.sphereEval_apply, mul_assoc]]
      rw [integral_const_mul,
        MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne (hP_mem p.1) hQ hne, mul_zero]
    rw [hsplit]
    by_cases hex : ∃ m : ℕ, (l, m) ∈ S
    · obtain ⟨m, hm⟩ := hex
      rw [Finset.sum_eq_single (l, m) (fun p hp hp_ne ↦ hterm_ne p hp fun hp1 ↦
          hp_ne (Prod.ext hp1 (hm_uniq (hp1 ▸ hp) hm))) (fun hnot ↦ (hnot hm).elim),
        (hex_P l).choose_spec.2 m hm Q hQ R ⟨hR.1, hR.2.le⟩, sub_self]
    · rw [Finset.sum_eq_zero fun p hp ↦ hterm_ne p hp fun hp1 ↦ hex ⟨p.2, hp1 ▸ hp⟩,
        sphericalProjection_eq_zero_of_forall_ne hN hu l
          (fun m hm heq ↦ hex ⟨m, (hS_iff (l, m)).mpr ⟨hm, heq⟩⟩) hQ ⟨hR.1, hR.2.le⟩, sub_self]
  intro x hx
  have hv0 := eq_zero_on_ball_of_forall_sphericalProjection_eq_zero hN hv_cont hproj_v x hx
  dsimp only [v] at hv0; linarith

private lemma ballRobinMode_zero_poly (N : ℕ) (α : ℝ) (l m : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : ballRobinMode N α l m 0 x = 0 := by
  rw [ballRobinMode_def]
  split_ifs <;> simp [ballCartesianPosMode_apply, ballCartesianZeroMode_apply,
    ballCartesianNegMode_apply]

/-- **Exact eigenspace for any non-degenerate $(l, m)$**: whenever $\mu_{l, m}$ is not attained by
any other index pair $(l', m') \neq (l, m)$, every classical Robin eigenfunction of $\mu_{l, m}$
coincides on the open unit ball with `ballRobinMode N α l m P` for some nonzero degree-$l$
harmonic polynomial $P \in \mathcal{H}_l(\mathbb{R}^N)$ (`Robin_spectral.tex`, Theorem 1.1(b)). -/
theorem ballRobinEigenpair_eq_ballRobinMode_of_unique {N : ℕ} (hN : 2 ≤ N) {α : ℝ} {l m : ℕ}
    (_hm : 1 ≤ m)
    (huniq : ∀ l' m' : ℕ, 1 ≤ m' →
      ballRobinEigenvalue N α l' m' = ballRobinEigenvalue N α l m → l' = l ∧ m' = m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsBallRobinEigenpair N α (ballRobinEigenvalue N α l m) u) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, P ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = ballRobinMode N α l m P x := by
  obtain ⟨S, P, hS, hP, hsum⟩ := ballRobinEigenpair_eq_sum_ballRobinMode hN hu
  obtain ⟨_, ⟨x₀, hx₀_mem, hx₀_ne⟩, _, _⟩ := (isBallRobinEigenpair_iff ..).mp hu
  have hS_sub : ∀ p ∈ S, p = (l, m) := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := huniq p.1 p.2 (hS p hp).1 (hS p hp).2; exact Prod.ext h1 h2
  have hlm_mem : (l, m) ∈ S := by
    by_contra hnot
    have hS_empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ hnot (hS_sub p hp ▸ hp)
    have h0 := hsum x₀ hx₀_mem; rw [hS_empty, Finset.sum_empty] at h0; exact hx₀_ne h0
  have hS_eq : S = {(l, m)} := by
    ext p; simp only [Finset.mem_singleton]; exact ⟨hS_sub p, fun h ↦ h ▸ hlm_mem⟩
  have hu_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      u x = ballRobinMode N α l m (P l) x := fun x hx ↦ by
    have h := hsum x hx; rwa [hS_eq, Finset.sum_singleton] at h
  refine ⟨P l, hP l, fun hP0 ↦ ?_, hu_eq⟩
  have h0 := hu_eq x₀ hx₀_mem; rw [hP0, ballRobinMode_zero_poly] at h0; exact hx₀_ne h0

private lemma eval_eq_eval_zero_of_isHomogeneous_zero {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous 0) (x : EuclideanSpace ℝ (Fin N)) :
    MvPolynomial.eval x P = MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin N)) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : (Finsupp.weight 1) d = 0 := hP (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
  have hd0 : ∀ i : Fin N, d i = 0 := fun i ↦ by
    by_contra hi
    have hzero := (Finset.sum_eq_zero_iff.mp hdeg) i (Finsupp.mem_support_iff.mpr hi)
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hzero; exact hi hzero
  simp [hd0]

private lemma ballRobinMode_zero_eq_const_mul {N : ℕ} (α : ℝ) (m : ℕ)
    {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous 0) (x : EuclideanSpace ℝ (Fin N)) :
    ballRobinMode N α 0 m P x =
      MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin N)) P * ballRobinMode N α 0 m 1 x := by
  have hev := eval_eq_eval_zero_of_isHomogeneous_zero hP x
  rw [ballRobinMode_def, ballRobinMode_def]
  split_ifs <;> simp only [ballCartesianPosMode_apply, ballCartesianZeroMode_apply,
    ballCartesianNegMode_apply, hev, map_one, mul_one] <;> ring

private lemma isBallRobinEigenpair_const_mul {N : ℕ} {α μ c : ℝ} (hc : c ≠ 0)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsBallRobinEigenpair N α μ u) :
    IsBallRobinEigenpair N α μ (fun x ↦ c * u x) := by
  obtain ⟨hu_cd, ⟨x₀, hx₀, hx₀_ne⟩, hu_pde, hu_bc⟩ := (isBallRobinEigenpair_iff ..).mp hu
  rw [isBallRobinEigenpair_iff]
  refine ⟨contDiffOn_const.mul hu_cd, ⟨x₀, hx₀, mul_ne_zero hc hx₀_ne⟩, fun x hx ↦ ?_,
    fun ξ ↦ ?_⟩
  · have hu_at := (hu_cd.mono Metric.ball_subset_closedBall).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
    rw [show (fun y ↦ c * u y) = c • u from rfl, InnerProductSpace.laplacian_smul c hu_at]
    simp only [smul_eq_mul]; linear_combination c * hu_pde x hx
  · have hξ : (ξ : EuclideanSpace ℝ (Fin N)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := Metric.sphere_subset_closedBall ξ.2
    rw [fderivWithin_const_mul (uniqueDiffOn_closedBall_zero_one N _ hξ)
      (hu_cd.differentiableOn (by norm_num) _ hξ) c, smul_apply, smul_eq_mul]
    linear_combination c * hu_bc ξ

private lemma isBallRobinEigenpair_of_eqOn_ball {N : ℕ} {α μ : ℝ}
    {u w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hw : IsBallRobinEigenpair N α μ w)
    (heq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x = w x) :
    IsBallRobinEigenpair N α μ u := by
  obtain ⟨hw_cd, ⟨x₀, hx₀, hx₀_ne⟩, hw_pde, hw_bc⟩ := (isBallRobinEigenpair_iff ..).mp hw
  have hcl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆
      closure (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by rw [closure_ball 0 one_ne_zero]
  have heq_cl := Set.EqOn.of_subset_closure heq hu_cd.continuousOn hw_cd.continuousOn
    Metric.ball_subset_closedBall hcl
  have hfd_ball : EqOn (fderiv ℝ u) (fderiv ℝ w) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    fun x hx ↦ Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) heq)
  have hfd_cl := Set.EqOn.of_subset_closure
    (fun x hx ↦ by
      rw [fderivWithin_closedBall_eq_fderiv hu_cd hx, fderivWithin_closedBall_eq_fderiv hw_cd hx]
      exact hfd_ball hx)
    (hu_cd.continuousOn_fderivWithin (uniqueDiffOn_closedBall_zero_one N) (by norm_num))
    (hw_cd.continuousOn_fderivWithin (uniqueDiffOn_closedBall_zero_one N) (by norm_num))
    Metric.ball_subset_closedBall hcl
  rw [isBallRobinEigenpair_iff]
  refine ⟨hu_cd, ⟨x₀, hx₀, (heq x₀ hx₀).symm ▸ hx₀_ne⟩, fun x hx ↦ ?_, fun ξ ↦ ?_⟩
  · let b := EuclideanSpace.basisFun (Fin N) ℝ
    have hu_at := (hu_cd.mono Metric.ball_subset_closedBall).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
    have hw_at := (hw_cd.mono Metric.ball_subset_closedBall).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
    have hΔ : Δ u x = Δ w x := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((hw_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
      refine Finset.sum_congr rfl fun i _ ↦
        congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (b i))
          (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx)
            fun y hy ↦ congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ L (b i)) (hfd_ball hy)))
    rw [hΔ, heq x hx]; exact hw_pde x hx
  · rw [hfd_cl (Metric.sphere_subset_closedBall ξ.2), heq_cl (Metric.sphere_subset_closedBall ξ.2)]
    exact hw_bc ξ

/-- **Simplicity of the first Robin eigenvalue $\mu_{0, 1}$ (`Robin_spectral.tex`, Theorem 1.1(b),
lines 236, 608)**: for every $N \ge 2$ and $\alpha \in \mathbb{R}$, every classical Robin
eigenfunction of $\mu_{0, 1}$ is a nonzero scalar multiple of the positive radial ground state
`ballRobinMode N α 0 1 1` on the open unit ball $B$. -/
theorem ballRobinEigenpair_zero_one_eq_smul {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsBallRobinEigenpair N α (ballRobinEigenvalue N α 0 1) u) :
    ∃ c : ℝ, c ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        u x = c * ballRobinMode N α 0 1 1 x := by
  have huniq : ∀ l' m' : ℕ, 1 ≤ m' →
      ballRobinEigenvalue N α l' m' = ballRobinEigenvalue N α 0 1 → l' = 0 ∧ m' = 1 :=
    fun l' m' hm' heq ↦ by_contra fun hne ↦ (ballRobinEigenvalue_zero_one_lt hN α hm'
      fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩).ne' heq
  obtain ⟨P, hP, _, hu_eq⟩ := ballRobinEigenpair_eq_ballRobinMode_of_unique hN le_rfl huniq hu
  have hPhom : P.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1
  refine ⟨MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin N)) P, fun hc0 ↦ ?_,
    fun x hx ↦ by rw [hu_eq x hx, ballRobinMode_zero_eq_const_mul α 1 hPhom x]⟩
  obtain ⟨_, ⟨x₀, hx₀, hx₀_ne⟩, _, _⟩ := (isBallRobinEigenpair_iff ..).mp hu
  have h0 := hu_eq x₀ hx₀
  rw [ballRobinMode_zero_eq_const_mul α 1 hPhom x₀, hc0, zero_mul] at h0; exact hx₀_ne h0

/-- Exact characterization of the classical $\mu_{0, 1}$-eigenspace on $B \subset \mathbb{R}^N$
($N \ge 2$, $\alpha \in \mathbb{R}$): a function $u$ is a classical Robin eigenfunction of
$\mu_{0, 1}$ if and only if $u \in C^2(\overline{B})$ and $u$ coincides on $B$ with a nonzero
scalar multiple of `ballRobinMode N α 0 1 1`. -/
theorem ballRobinEigenpair_zero_one_iff {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsBallRobinEigenpair N α (ballRobinEigenvalue N α 0 1) u ↔
      ContDiffOn ℝ 2 u (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ∧ ∃ c : ℝ, c ≠ 0 ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          u x = c * ballRobinMode N α 0 1 1 x :=
  ⟨fun hu ↦ ⟨((isBallRobinEigenpair_iff ..).mp hu).1, ballRobinEigenpair_zero_one_eq_smul hN α hu⟩,
   fun ⟨hu_cd, _, hc, heq⟩ ↦ isBallRobinEigenpair_of_eqOn_ball hu_cd
     (isBallRobinEigenpair_const_mul hc
       (isBallRobinEigenpair_ballRobinMode hN α 0 le_rfl (one_mem_harmonicSubmodule_zero N)
         one_ne_zero)) heq⟩

/-- **Exact $N$-dimensional eigenspace of the second Robin eigenvalue $\mu_{1, 1}$
(`Robin_spectral.tex`, Theorem 1.1(b), (d), (e))**: for every $N \ge 2$ and $\alpha \in \mathbb{R}$,
every classical Robin eigenfunction of $\mu_{1, 1}$ coincides on the open unit ball with
`ballRobinMode N α 1 1 P` for a nonzero degree-$1$ harmonic polynomial
$P \in \mathcal{H}_1(\mathbb{R}^N)$ (whose dimension is $N$). -/
theorem ballRobinEigenpair_one_one_eq_ballRobinMode {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsBallRobinEigenpair N α (ballRobinEigenvalue N α 1 1) u) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ 1, P ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        u x = ballRobinMode N α 1 1 P x := by
  refine ballRobinEigenpair_eq_ballRobinMode_of_unique hN le_rfl (fun l' m' hm' heq ↦ ?_) hu
  by_contra hne; by_cases h0 : (l', m') = (0, 1)
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    exact (ballRobinEigenvalue_zero_one_lt hN α le_rfl (by decide)).ne heq
  · exact (ballRobinEigenvalue_one_one_lt hN α hm' h0
      fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩).ne' heq

/-- **Radial simplicity for $\mu_{0, m}$ ($m \ge 1$, `Robin_spectral.tex`, Theorem 1.1(b),
lines 236–238, 608–611)**: every radially symmetric classical Robin eigenfunction of $\mu_{0, m}$
coincides on the open unit ball with a nonzero scalar multiple of `ballRobinMode N α 0 m 1`. -/
theorem radial_ballRobinEigenpair_zero_eq_smul {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {m : ℕ} (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsBallRobinEigenpair N α (ballRobinEigenvalue N α 0 m) u)
    (hrad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → u x = u y) :
    ∃ c : ℝ, c ≠ 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        u x = c * ballRobinMode N α 0 m 1 x := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
  let ξ₀ := unitSpherePoint hN
  have hmass_pos : 0 < (μSphere N Set.univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero (μSphere N) ⟨ξ₀, mem_univ _⟩)
      (measure_ne_top (μSphere N) _)
  obtain ⟨c₁, hc₁⟩ :=
    sphericalProjection_prop_of_eq hN hm rfl hu (one_mem_harmonicSubmodule_zero N)
  let c : ℝ := c₁ / (μSphere N Set.univ).toReal
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - c * ballRobinMode N α 0 m 1 x
  have hv_cont : ContinuousOn v (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (((isBallRobinEigenpair_iff ..).mp hu).1.continuousOn.mono Metric.ball_subset_closedBall).sub
      (continuous_const.mul (continuous_ballRobinMode N α 0 hm 1)).continuousOn
  have hproj_v : ∀ l : ℕ, ∀ Q ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l,
      ∀ R ∈ Ioo (0 : ℝ) 1, sphericalProjection N v Q R = 0 := by
    intro l Q hQ R hR; rw [sphericalProjection]
    rcases eq_or_ne l 0 with rfl | hl_ne
    · simp_rw [show ∀ ξ : S1 N, v (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
          MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin N)) Q *
            (u (R • (ξ : EuclideanSpace ℝ (Fin N))) *
              MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) (1 : MvPolynomial (Fin N) ℝ) -
            c * ballRobinRadialProfile N α 0 m R) from fun ξ ↦ by
        rw [eval_eq_eval_zero_of_isHomogeneous_zero
          (MvPolynomial.mem_harmonicSubmodule_iff.mp hQ).1]; dsimp only [v]
        rw [ballRobinMode_smul_sphere hN α 0 hm (MvPolynomial.isHomogeneous_one (Fin N) ℝ) hR.1 ξ,
          map_one, mul_one]; ring]
      rw [integral_const_mul, integral_sub
        (integrable_mul_eval_sphere ((isBallRobinEigenpair_iff ..).mp hu).1.continuousOn 1
          ⟨hR.1.le, hR.2.le⟩)
        (integrable_const _), ← sphericalProjection, hc₁ R ⟨hR.1, hR.2.le⟩, integral_const,
        Measure.real, smul_eq_mul]
      dsimp only [c]
      rw [show (μSphere N Set.univ).toReal * (c₁ / (μSphere N Set.univ).toReal *
            ballRobinRadialProfile N α 0 m R) =
          c₁ * ballRobinRadialProfile N α 0 m R by field_simp [hmass_pos.ne'], sub_self, mul_zero]
    · simp_rw [show ∀ ξ : S1 N, v (R • (ξ : EuclideanSpace ℝ (Fin N))) *
            MvPolynomial.eval (ξ : EuclideanSpace ℝ (Fin N)) Q =
          v (R • (ξ₀ : EuclideanSpace ℝ (Fin N))) *
            (MvPolynomial.sphereEval (1 : MvPolynomial (Fin N) ℝ) ξ *
              MvPolynomial.sphereEval Q ξ) from fun ξ ↦ by
        have hnorm : ‖R • (ξ : EuclideanSpace ℝ (Fin N))‖ = ‖R • (ξ₀ : EuclideanSpace ℝ (Fin N))‖ :=
          by rw [norm_smul, norm_smul, norm_eq_of_mem_sphere ξ, norm_eq_of_mem_sphere ξ₀]
        have hRξ : R • (ξ : EuclideanSpace ℝ (Fin N)) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ξ,
            Real.norm_of_nonneg hR.1.le, mul_one]
          exact hR.2
        have hRξ₀ : R • (ξ₀ : EuclideanSpace ℝ (Fin N)) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ξ₀,
            Real.norm_of_nonneg hR.1.le, mul_one]
          exact hR.2
        have hv_c : v (R • (ξ : EuclideanSpace ℝ (Fin N))) =
            v (R • (ξ₀ : EuclideanSpace ℝ (Fin N))) := by
          dsimp only [v]; rw [hrad _ hRξ _ hRξ₀ hnorm,
            ballRobinMode_smul_sphere hN α 0 hm (MvPolynomial.isHomogeneous_one (Fin N) ℝ) hR.1 ξ,
            ballRobinMode_smul_sphere hN α 0 hm (MvPolynomial.isHomogeneous_one (Fin N) ℝ) hR.1 ξ₀,
            map_one, map_one]
        rw [hv_c]; simp [MvPolynomial.sphereEval_apply]]
      rw [integral_const_mul, MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne
        (one_mem_harmonicSubmodule_zero N) hQ hl_ne.symm, mul_zero]
  have hu_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      u x = c * ballRobinMode N α 0 m 1 x := fun x hx ↦ by
    have hv0 := eq_zero_on_ball_of_forall_sphericalProjection_eq_zero hN hv_cont hproj_v x hx
    dsimp only [v] at hv0; linarith
  refine ⟨c, fun hc0 ↦ ?_, hu_eq⟩
  obtain ⟨_, ⟨x₀, hx₀, hx₀_ne⟩, _, _⟩ := (isBallRobinEigenpair_iff ..).mp hu
  have h0 := hu_eq x₀ hx₀; rw [hc0, zero_mul] at h0; exact hx₀_ne h0

/-! ## Section 5: Global First/Second Eigenvalue, Negative Count, $N = 2$ Formulas, Theorem 1.1 -/

/-- **Global first Robin eigenvalue (`Robin_spectral.tex`, Theorem 1.1(d)–(e))**: for every
$N \ge 2$ and $\alpha \in \mathbb{R}$, $\mu_{0, 1}$ is the least element of the full classical
Robin spectrum `{μ | IsBallRobinEigenvalue N α μ}`. -/
theorem isLeast_isBallRobinEigenvalue_zero_one {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    IsLeast {μ : ℝ | IsBallRobinEigenvalue N α μ} (ballRobinEigenvalue N α 0 1) := by
  refine ⟨isBallRobinEigenvalue_ballRobinEigenvalue hN α 0 le_rfl, fun μ hμ ↦ ?_⟩
  obtain ⟨l, m, hm, rfl⟩ := (isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue hN α μ).mp hμ
  by_cases h01 : (l, m) = (0, 1)
  · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; exact le_rfl
  · exact (ballRobinEigenvalue_zero_one_lt hN α hm h01).le

/-- **Global second Robin eigenvalue (`Robin_spectral.tex`, Theorem 1.1(d)–(e))**: for every
$N \ge 2$ and $\alpha \in \mathbb{R}$, $\mu_{1, 1}$ is the least classical Robin eigenvalue
strictly greater than (equivalently, distinct from) $\mu_{0, 1}$. -/
theorem isLeast_isBallRobinEigenvalue_one_one {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    IsLeast {μ : ℝ | IsBallRobinEigenvalue N α μ ∧ μ ≠ ballRobinEigenvalue N α 0 1}
      (ballRobinEigenvalue N α 1 1) := by
  refine ⟨⟨isBallRobinEigenvalue_ballRobinEigenvalue hN α 1 le_rfl,
    (ballRobinEigenvalue_zero_one_lt hN α le_rfl (by decide)).ne'⟩, fun μ ⟨hμ, hne⟩ ↦ ?_⟩
  obtain ⟨l, m, hm, rfl⟩ := (isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue hN α μ).mp hμ
  have hne0 : (l, m) ≠ (0, 1) := fun h01 ↦ by
    rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; exact hne rfl
  by_cases h11 : (l, m) = (1, 1)
  · rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩; exact le_rfl
  · exact (ballRobinEigenvalue_one_one_lt hN α hm hne0 h11).le

/-- **Global negative eigenvalue count (`Robin_spectral.tex`, Theorem 1.1(e), lines 248–250)**:
for every $N \ge 2$, $L \in \mathbb{N}$, and $-L \le \alpha < 1 - L$, the full classical Robin
spectrum contains precisely $L$ distinct negative eigenvalues. -/
theorem natCard_isBallRobinEigenvalue_neg {N L : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα_ge : -(L : ℝ) ≤ α) (hα_lt : α < 1 - (L : ℝ)) :
    Nat.card {μ : ℝ | IsBallRobinEigenvalue N α μ ∧ μ < 0} = L := by
  have hset : {μ : ℝ | IsBallRobinEigenvalue N α μ ∧ μ < 0} =
      {μ : ℝ | (∃ l m, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m) ∧ μ < 0} := by
    ext μ; simp [isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue hN α μ]
  rw [hset]; exact natCard_ballRobinEigenvalue_neg hN hα_ge hα_lt

/-- **Section 3 ($N = 2$) positive-spectrum Bucur–Freitas–Kennedy identity**
(`Robin_spectral.tex`, lines 454–457): for every $k \in \mathbb{N}$, $\alpha \in \mathbb{R}$, and
$s = \sqrt{\mu} > 0$,
$\alpha J_k(s) + \frac{s}{2}(J_{k-1}(s) - J_{k+1}(s)) = 0 \iff
s J_{k+1}(s) - (\alpha + k) J_k(s) = 0$. -/
theorem bucur_freitas_kennedy_pos_iff (k : ℕ) (α s : ℝ) :
    α * besselJ (k : ℝ) s + (s / 2) * (besselJ ((k : ℝ) - 1) s - besselJ ((k : ℝ) + 1) s) = 0 ↔
      robinBesselResidual 0 k α s = 0 := by
  have hid : α * besselJ (k : ℝ) s +
        (s / 2) * (besselJ ((k : ℝ) - 1) s - besselJ ((k : ℝ) + 1) s) =
      -robinBesselResidual 0 k α s := by
    rw [robinBesselResidual_apply, zero_add]
    linear_combination -(1 / 2 : ℝ) * Real.two_mul_self_mul_besselJ (k : ℝ) s
  rw [hid, neg_eq_zero]

/-- **Section 3 ($N = 2$) negative-spectrum Bucur–Freitas–Kennedy identity**
(`Robin_spectral.tex`, lines 458–461): for every $k \in \mathbb{N}$, $\alpha \in \mathbb{R}$, and
$s = \sqrt{-\mu} > 0$,
$\alpha = -\frac{s(I_{k-1}(s) + I_{k+1}(s))}{2 I_k(s)} \iff \alpha = \widehat{h}_k(s)$. -/
theorem bucur_freitas_kennedy_neg_iff (k : ℕ) (α : ℝ) {s : ℝ} (hs : 0 < s) :
    α = -(s * (besselI ((k : ℝ) - 1) s + besselI ((k : ℝ) + 1) s)) / (2 * besselI (k : ℝ) s) ↔
      α = hatH 0 k s := by
  have hI_ne : besselI (k : ℝ) s ≠ 0 :=
    (besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs).ne'
  have hid : -(s * (besselI ((k : ℝ) - 1) s + besselI ((k : ℝ) + 1) s)) / (2 * besselI (k : ℝ) s) =
      hatH 0 k s := by
    rw [hatH_of_pos 0 k hs, zero_add]; field_simp [hI_ne]
    linear_combination Real.two_mul_self_mul_besselI (k : ℝ) s
  rw [hid]

/-- **Master Theorem 1.1 (`Robin_spectral.tex`, lines 224–251)**: complete spectral structure of
the Robin eigenvalue problem $-\Delta u = \mu u$ in $B \subset \mathbb{R}^N$ ($N \ge 2$),
$\partial_{\mathrm{n}} u + \alpha u = 0$ on $\partial B$, uniting full classical spectral
completeness, parts (a)–(e) (with the sharp boundary/simplicity refinements documented in
`README.md#formalization-notes`), global first and second eigenvalues, exact negative-eigenvalue
count, and
eigenfunction characterization under standard Lean axioms. -/
theorem theorem_1_1 {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (∀ μ : ℝ, IsBallRobinEigenvalue N α μ ↔ ∃ l m : ℕ, 1 ≤ m ∧ μ = ballRobinEigenvalue N α l m) ∧
    (∀ l m : ℕ, 1 ≤ m →
      ((-(l : ℝ) < α ∨ 2 ≤ m) →
          ballRobinEigenvalue N α l m = (robinRootPos (ballNu N) l α m) ^ 2 ∧
            robinBesselResidual (ballNu N) l α (robinRootPos (ballNu N) l α m) = 0) ∧
      (α = -(l : ℝ) → ballRobinEigenvalue N α l 1 = 0) ∧
      (α < -(l : ℝ) →
          ballRobinEigenvalue N α l 1 = -(robinRootNeg (ballNu N) l α) ^ 2 ∧
            robinModifiedBesselResidual (ballNu N) l α (robinRootNeg (ballNu N) l α) = 0)) ∧
    ((∀ l m : ℕ, 1 ≤ m → ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l, P ≠ 0 →
        IsBallRobinEigenpair N α (ballRobinEigenvalue N α l m) (ballRobinMode N α l m P)) ∧
      (∀ μ u, IsBallRobinEigenpair N α μ u →
        ∃ (S : Finset (ℕ × ℕ)) (P : ℕ → MvPolynomial (Fin N) ℝ),
          (∀ p ∈ S, 1 ≤ p.2 ∧ ballRobinEigenvalue N α p.1 p.2 = μ) ∧
          (∀ l : ℕ, P l ∈ MvPolynomial.harmonicSubmodule (Fin N) ℝ l) ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            u x = ∑ p ∈ S, ballRobinMode N α p.1 p.2 (P p.1) x) ∧
      (∀ u, IsBallRobinEigenpair N α (ballRobinEigenvalue N α 0 1) u →
        ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          u x = c * ballRobinMode N α 0 1 1 x) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ u, IsBallRobinEigenpair N α (ballRobinEigenvalue N α 0 m) u →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → u x = u y) →
        ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          u x = c * ballRobinMode N α 0 m 1 x) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        0 < ballRobinMode N α 0 1 1 x) ∧
      (∀ m : ℕ, 2 ≤ m →
        Nat.card {r : ℝ | r ∈ Ioo (0 : ℝ) 1 ∧
          ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) r = 0} = m - 1 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m) r = 0 →
          deriv (ballRadialPosProfile N 0 (robinRootPos (ballNu N) 0 α m)) r ≠ 0)) ∧
    ((∀ l m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ →
        ballRobinEigenvalue N α l m₁ < ballRobinEigenvalue N α l m₂) ∧
      (∀ l : ℕ, Tendsto (ballRobinEigenvalue N α l) atTop atTop) ∧
      (∀ m : ℕ, 1 ≤ m → StrictMono (fun l : ℕ ↦ ballRobinEigenvalue N α l m)) ∧
      Tendsto (fun l : ℕ ↦ ballRobinEigenvalue N α l 1) atTop atTop) ∧
    ((∀ l m : ℕ, 1 ≤ m →
        (-(l : ℝ) ≤ α →
          0 ≤ robinRootPos (ballNu N) l α 1 ∧
          robinRootPos (ballNu N) l α 1 < besselJOrderZero (ballNu N + (l : ℝ)) 1) ∧
        (2 ≤ m →
          besselJOrderZero (ballNu N + (l : ℝ)) (m - 1) < robinRootPos (ballNu N) l α m ∧
          robinRootPos (ballNu N) l α m < besselJOrderZero (ballNu N + (l : ℝ)) m ∧
          (-(l : ℝ) < α →
            besselJOrderZero (ballNu N + (l : ℝ) + 1) (m - 1) <
              robinRootPos (ballNu N) l α m))) ∧
      IsLeast {μ : ℝ | IsBallRobinEigenvalue N α μ} (ballRobinEigenvalue N α 0 1) ∧
      IsLeast {μ : ℝ | IsBallRobinEigenvalue N α μ ∧ μ ≠ ballRobinEigenvalue N α 0 1}
        (ballRobinEigenvalue N α 1 1) ∧
      (∀ l m : ℕ, 1 ≤ m → StrictMono (fun β : ℝ ↦ ballRobinEigenvalue N β l m)) ∧
      (∀ l m : ℕ, 1 ≤ m →
        Tendsto (fun β : ℝ ↦ ballRobinEigenvalue N β l m) atTop
          (𝓝 (besselJOrderZero (ballNu N + (l : ℝ)) m ^ 2)))) ∧
    (∀ L : ℕ, -(L : ℝ) ≤ α → α < 1 - (L : ℝ) →
      Nat.card {μ : ℝ | IsBallRobinEigenvalue N α μ ∧ μ < 0} = L ∧
      (IsBallRobinEigenvalue N α 0 ↔ α = -(L : ℝ))) := by
  have hν : 0 ≤ ballNu N := ballNu_nonneg hN
  refine ⟨isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue hN α, ?_, ?_, ?_, ?_, ?_⟩
  · intro l m hm
    refine ⟨fun hgt ↦ ?_, fun hα ↦ ballRobinEigenvalue_one_of_eq N hα, fun hα ↦
      ⟨ballRobinEigenvalue_one_of_lt N hα, robinModifiedBesselResidual_robinRootNeg hν l hα⟩⟩
    rcases hgt with hα | hm2
    · refine ⟨ballRobinEigenvalue_of_gt N hα m, ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hm2
      · exact robinBesselResidual_robinRootPos_one hν l hα
      · exact robinBesselResidual_robinRootPos_of_two_le hν l α hm2
    · exact ⟨ballRobinEigenvalue_of_two_le N α l hm2,
        robinBesselResidual_robinRootPos_of_two_le hν l α hm2⟩
  · exact ⟨fun l m hm P hP hP_ne ↦ isBallRobinEigenpair_ballRobinMode hN α l hm hP hP_ne,
      fun μ u hu ↦ ballRobinEigenpair_eq_sum_ballRobinMode hN hu,
      fun u hu ↦ ballRobinEigenpair_zero_one_eq_smul hN α hu,
      fun m hm u hu hrad ↦ radial_ballRobinEigenpair_zero_eq_smul hN α hm hu hrad,
      fun x hx ↦ ballRobinMode_zero_one_pos hN α hx,
      fun m hm ↦ ⟨natCard_ballRadialPosProfile_zero_robinRootPos_zeros hN α hm,
        fun r hr hz ↦ deriv_ballRadialPosProfile_zero_robinRootPos_ne_zero hN α hm hr hz⟩⟩
  · exact ⟨fun l m₁ m₂ hm₁ hlt ↦ ballRobinEigenvalue_strictMono_m hN α l hm₁ hlt,
      fun l ↦ tendsto_ballRobinEigenvalue_m_atTop hN α l,
      fun m hm ↦ ballRobinEigenvalue_strictMono_l hN α hm,
      tendsto_ballRobinEigenvalue_l_atTop hN α⟩
  · exact ⟨fun l m hm ↦ ⟨fun _ ↦ ⟨robinRootPos_one_nonneg hν l α,
          robinRootPos_lt_besselJOrderZero hν l α le_rfl⟩,
        fun hm2 ↦ ⟨besselJOrderZero_sub_one_lt_robinRootPos hν l α hm2,
          robinRootPos_lt_besselJOrderZero hν l α hm,
          fun hα ↦ (besselJOrderZero_add_one_lt_robinRootPos hν l hα hm2).1⟩⟩,
      isLeast_isBallRobinEigenvalue_zero_one hN α, isLeast_isBallRobinEigenvalue_one_one hN α,
      fun l m hm ↦ ballRobinEigenvalue_strictMono_alpha hN l hm,
      fun l m hm ↦ tendsto_ballRobinEigenvalue_alpha_atTop hN l hm⟩
  · intro L hα_ge hα_lt
    refine ⟨natCard_isBallRobinEigenvalue_neg hN hα_ge hα_lt, ?_⟩
    rw [isBallRobinEigenvalue_iff_exists_ballRobinEigenvalue hN α 0]
    refine ⟨fun ⟨l, m, hm, hz⟩ ↦ ?_, fun hα_eq ↦
      ⟨L, 1, le_rfl, (ballRobinEigenvalue_one_of_eq N hα_eq).symm⟩⟩
    obtain ⟨rfl, hαl⟩ := (ballRobinEigenvalue_eq_zero_iff hN α l hm).mp hz.symm
    have h1 : l ≤ L := by exact_mod_cast (show (l : ℝ) ≤ (L : ℝ) by linarith)
    have h2 : L < l + 1 := by
      exact_mod_cast (show (L : ℝ) < ((l + 1 : ℕ) : ℝ) by push_cast; linarith)
    rw [hαl, show l = L by omega]

end Papers.arxiv_2510_26331
