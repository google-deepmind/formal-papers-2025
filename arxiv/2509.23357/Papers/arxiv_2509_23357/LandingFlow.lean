module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.LandingFlowBase

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.PeanoLinearGrowth
import Papers.arxiv_2509_23357.ScoreProjection
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Positive-Noise ($\sigma > 0$) Denoising Landing Flow

Formalizes Section 4 Theorem 3 (`thm:flowSigmaPositive`, `iclr2026_conference_camera.tex:565-581`,
proof lines 2289–2351) of `arXiv:2509.23357v2` inside `namespace Papers.arxiv_2509_23357` (see
`Papers/arxiv_2509_23357/LandingFlowErrata.lean` for the two $\mathbb{S}^1$ counterexamples to the
paper's $\tau_0$ factor-of-$1/2$ and non-gradient claims):

- `mapsTo_tubularNhbd_of_projUniformApprox_lt` and `contDiff_scoreProjector`: tubular
  self-mapping under `ProjUniformApprox` with $\epsilon' < \tau$ and $C^1$ regularity of
  $P_\sigma = \pi_\sigma'$.
- `flowSigmaPositive_distance_invariance` and
  `flowSigmaPositive_scoreUniformApprox_distance_invariance`: global forward ODE existence, tubular
  sublevel invariance, asymptotic tube attraction to $\mathrm{dist}_{\mathcal{M}}(x) \le
  (C/\eta + 1)\epsilon'$, and accumulation-point localization for arbitrary $C^1$ vector fields
  $s$ satisfying `ProjUniformApprox M τ ε' s` or `ScoreUniformApprox μ σ M τ ε s`.
- `hasGradientAt_gradientLandingPotential`, `flowSigmaPositive_gradientField`,
  `flowSigmaPositive_scoreUniformApprox_gradientField`, and `flowSigmaPositive_tweedie`: full
  Lyapunov convergence and Riemannian gradient bound at accumulation points for $C^1$ gradient
  fields $s = \nabla g$ (and in particular $s = \pi_\sigma$).
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

noncomputable section

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Tubular Approximation Invariance, Local Lipschitz Bounds, and $C^1$ Score Projector -/

/-- Under `ProjUniformApprox M τ ε' s` with `ε' < r`, `s` maps `tubularNhbd M τ` into
`tubularNhbd M r`. -/
theorem mapsTo_tubularNhbd_of_projUniformApprox_lt {d : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {τ ε' r : ℝ} (hτ_le : ENNReal.ofReal τ ≤ Metric.federerReachEdist M)
    (hεr : ε' < r) {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ProjUniformApprox M τ ε' s) :
    MapsTo s (tubularNhbd M τ) (tubularNhbd M r) := by
  intro x hx; rw [mem_tubularNhbd_iff_infDist_lt hM_ne]
  have hpM := nearestPointProj_mem_of_mem_tubularNhbd hM_ne hM_closed hτ_le hx
  exact (Metric.infDist_le_dist_of_mem hpM).trans_lt
    (by rw [dist_eq_norm]; exact (hs x hx).1.trans_lt hεr)

lemma isCompact_infDist_le_tube {d : ℕ} {M : Set (Euc (Fin d))}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M) (r_rad : ℝ) :
    IsCompact {y | Metric.infDist y M ≤ r_rad} := by
  obtain ⟨R, hMR⟩ := hM_comp.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : Euc (Fin d)) (r_rad + R)).of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt M) continuous_const) fun y hy ↦ ?_
  obtain ⟨p, hpM, hyp⟩ := hM_comp.isClosed.exists_infDist_eq_dist hM_ne y
  exact mem_closedBall.mpr ((dist_triangle y p 0).trans
    (by linarith [hyp, show Metric.infDist y M ≤ r_rad from hy, mem_closedBall.mp (hMR hpM)]))

private lemma eq_of_mapClusterPt_of_tendsto' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : ℝ → X} {g : X → Y} {x : X} {y : Y} (hx : MapClusterPt x atTop f)
    (hg : ContinuousAt g x) (htend : Tendsto (fun t ↦ g (f t)) atTop (𝓝 y)) : g x = y :=
  have : (𝓝 x ⊓ map f atTop).NeBot := ⟨hx.ne⟩
  tendsto_nhds_unique (hg.tendsto.mono_left inf_le_left)
    ((by rw [Tendsto, Filter.map_map]; exact htend : Tendsto g (map f atTop) (𝓝 y)).mono_left
      inf_le_right)

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {U : Set E} {n : WithTop ℕ∞} (hn : n ≠ 0) (hU : IsOpen U)
    (hg : ContDiffOn ℝ n g U) : ContinuousOn (fderiv ℝ g) U :=
  fun _ hz ↦ ((hg.contDiffAt (hU.mem_nhds hz)).continuousAt_fderiv hn).continuousWithinAt

private lemma exists_lipschitzOn_of_contDiffOn_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) :
    ∃ L : ℝ≥0, LipschitzOnWith L g K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, by simp⟩
  have hrad : ∀ x : E, ∃ r : ℝ, x ∈ K → 0 < r ∧ Metric.closedBall x r ⊆ U := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      exact ⟨r₂ / 2, fun _ ↦
        ⟨half_pos hr₂, (Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hball⟩⟩
    · exact ⟨1, fun h ↦ absurd h hx⟩
  choose r hr_spec using hrad
  obtain ⟨t_fin, ht_cov⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x / 2))
    (fun x hx ↦ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hr_spec x hx).1)))
  have ht_ne : t_fin.Nonempty := by
    rcases hK_ne with ⟨x₀, hx₀⟩; obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov.2 hx₀); exact ⟨i, hi⟩
  let δ : ℝ := t_fin.inf' ht_ne (fun x ↦ r x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun x hx ↦
    half_pos (hr_spec x (ht_cov.1 x hx)).1
  have hloc : ∀ x : E, ∃ B : ℝ≥0, x ∈ K → LipschitzOnWith B g (Metric.closedBall x (r x)) := by
    intro x; by_cases hx : x ∈ K
    · obtain ⟨hrx_pos, hrx_sub⟩ := hr_spec x hx
      obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall x (r x)).exists_isMaxOn
        ⟨x, Metric.mem_closedBall_self hrx_pos.le⟩
        (continuous_nnNorm.comp_continuousOn
          ((continuousOn_fderiv_of_contDiffOn one_ne_zero hU hg).mono hrx_sub))
      refine ⟨‖fderiv ℝ g z_max‖₊, fun _ ↦
        (convex_closedBall x (r x)).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun z hz ↦ (hg.contDiffAt (hU.mem_nhds (hrx_sub hz))).differentiableAt one_ne_zero)
          (fun z hz ↦ hz_max hz)⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose B hB using hloc
  let B_loc : ℝ≥0 := t_fin.sup' ht_ne B
  obtain ⟨z_g, _, hz_g⟩ := hK.exists_isMaxOn hK_ne (hg.continuousOn.mono hKU).norm
  let M_g : ℝ := max ‖g z_g‖ 0
  let B_far : ℝ≥0 := (2 * M_g / δ).toNNReal
  refine ⟨max B_loc B_far, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  by_cases hnear : dist a b < δ
  · obtain ⟨x, hx_t, ha_ball⟩ := mem_iUnion₂.mp (ht_cov.2 ha)
    have hxK : x ∈ K := ht_cov.1 x hx_t
    have ha_cb : a ∈ Metric.closedBall x (r x) := Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp ha_ball).le.trans (half_le_self (hr_spec x hxK).1.le))
    have hb_cb : b ∈ Metric.closedBall x (r x) := by
      rw [Metric.mem_closedBall]; have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (fun y ↦ r y / 2) hx_t
      linarith [dist_triangle b a x, dist_comm b a, Metric.mem_ball.mp ha_ball]
    have hBx_le : (B x : ℝ) ≤ max B_loc B_far := by
      exact_mod_cast le_trans (Finset.le_sup' B hx_t) (le_max_left B_loc B_far)
    exact ((hB x hxK).dist_le_mul a ha_cb b hb_cb).trans
      (mul_le_mul_of_nonneg_right hBx_le dist_nonneg)
  · rw [not_lt] at hnear; have hM_g0 : 0 ≤ M_g := le_max_right _ _
    have hga_le : ‖g a‖ ≤ M_g := (hz_g ha).trans (le_max_left ‖g z_g‖ 0)
    have hgb_le : ‖g b‖ ≤ M_g := (hz_g hb).trans (le_max_left ‖g z_g‖ 0)
    have hdist_g : dist (g a) (g b) ≤ 2 * M_g := by
      rw [dist_eq_norm]; linarith [norm_sub_le (g a) (g b)]
    have hfar_eq : ((2 * M_g / δ).toNNReal : ℝ) * δ = 2 * M_g := by
      rw [Real.coe_toNNReal _ (by positivity)]; exact div_mul_cancel₀ _ hδ_pos.ne'
    have hmax_le : (B_far : ℝ) ≤ max B_loc B_far := by exact_mod_cast le_max_right B_loc B_far
    calc dist (g a) (g b) ≤ 2 * M_g := hdist_g
      _ = (B_far : ℝ) * δ := hfar_eq.symm
      _ ≤ (B_far : ℝ) * dist a b := mul_le_mul_of_nonneg_left hnear (NNReal.coe_nonneg _)
      _ ≤ (max B_loc B_far : ℝ) * dist a b := mul_le_mul_of_nonneg_right hmax_le dist_nonneg

private lemma norm_pow_mul_exp_neg_le {F : Type*} [SeminormedAddCommGroup F]
    {σ : ℝ} (hσ : 0 < σ) (u : F) :
    ‖u‖ * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 + 2 * σ ^ 2 ∧
    ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 2 * σ ^ 2 ∧
    ‖u‖ ^ 3 * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 + 8 * σ ^ 4 := by
  set t : ℝ := ‖u‖ ^ 2 / (2 * σ ^ 2); have ht0 : 0 ≤ t := by positivity
  have hexp1 : Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have ht1 : t * (Real.exp t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)
  have ht2 : t ^ 2 * (Real.exp t)⁻¹ ≤ 2 := by
    have hexp : t ^ 2 / 2 ≤ Real.exp t := by
      have h1 := Real.sum_le_exp_of_nonneg ht0 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]; linarith
  have hexp_t : Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; simp [t]; ring
  have h2 : ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 2 * σ ^ 2 := by
    rw [hexp_t, show ‖u‖ ^ 2 = (2 * σ ^ 2) * t by simp [t]; field_simp [hσ.ne'], mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ht1
  have h4 : ‖u‖ ^ 4 * Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) ≤ 8 * σ ^ 4 := by
    rw [hexp_t, show ‖u‖ ^ 4 = (4 * σ ^ 4) * t ^ 2 by simp [t]; field_simp [hσ.ne']; norm_num,
      mul_assoc]
    exact (mul_le_mul_of_nonneg_left ht2 (by positivity)).trans_eq (by ring)
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hm1 := mul_le_mul_of_nonneg_right (show ‖u‖ ≤ 1 + ‖u‖ ^ 2 by nlinarith [sq_nonneg (‖u‖ - 1)])
    (Real.exp_nonneg (-‖u‖ ^ 2 / (2 * σ ^ 2)))
  have hm3 := mul_le_mul_of_nonneg_right
    (show ‖u‖ ^ 3 ≤ 1 + ‖u‖ ^ 4 by nlinarith [sq_nonneg (‖u‖ ^ 2 - 1), sq_nonneg (‖u‖ - 1), hu0])
    (Real.exp_nonneg (-‖u‖ ^ 2 / (2 * σ ^ 2)))
  rw [add_mul, one_mul] at hm1 hm3
  exact ⟨by linarith, h2, by linarith⟩

private def realToDualL (d : ℕ) : Euc (Fin d) →L[ℝ] StrongDual ℝ (Euc (Fin d)) :=
  (InnerProductSpace.toDual ℝ (Euc (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap

private def kernelOuterDeriv {d : ℕ} (σ : ℝ) (x y : Euc (Fin d)) :
    Euc (Fin d) →L[ℝ] (Euc (Fin d) →L[ℝ] Euc (Fin d)) :=
  let k := gaussianKernel d σ (x - y)
  let w := x - y
  let smulL := ContinuousLinearMap.smulRightL ℝ (Euc (Fin d)) (Euc (Fin d))
  (((-(1 / σ ^ 2) * k) • realToDualL d w).smulRight ((realToDualL d w).smulRight w)) +
    k • ((smulL.comp (realToDualL d)).flip w + smulL (realToDualL d w))

private lemma continuous_kernelOuterDeriv_prod {d : ℕ} (σ : ℝ) :
    Continuous (fun p : Euc (Fin d) × Euc (Fin d) ↦ kernelOuterDeriv σ p.1 p.2) := by
  let smulL := ContinuousLinearMap.smulRightL ℝ (Euc (Fin d)) (Euc (Fin d))
  have hw : Continuous (fun p : Euc (Fin d) × Euc (Fin d) ↦ p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hk : Continuous (fun p : Euc (Fin d) × Euc (Fin d) ↦ gaussianKernel d σ (p.1 - p.2)) := by
    simp_rw [gaussianKernel_def, gaussianNormConst_def]; fun_prop
  have hS : Continuous (fun p : Euc (Fin d) × Euc (Fin d) ↦
      (realToDualL d (p.1 - p.2)).smulRight (p.1 - p.2)) :=
    (smulL.continuous.comp ((realToDualL d).continuous.comp hw)).clm_apply hw
  exact (((ContinuousLinearMap.smulRightL ℝ (Euc (Fin d))
      (Euc (Fin d) →L[ℝ] Euc (Fin d))).continuous.comp
      ((continuous_const.mul hk).smul ((realToDualL d).continuous.comp hw))).clm_apply hS).add
    (hk.smul (((smulL.comp (realToDualL d)).flip.continuous.comp hw).add
      (smulL.continuous.comp ((realToDualL d).continuous.comp hw))))

private lemma hasFDerivAt_kernelOuter {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (x y : Euc (Fin d)) :
    HasFDerivAt (fun z ↦ gaussianKernel d σ (z - y) • (realToDualL d (z - y)).smulRight (z - y))
      (kernelOuterDeriv σ x y) x := by
  let smulL := ContinuousLinearMap.smulRightL ℝ (Euc (Fin d)) (Euc (Fin d))
  have hk_fd : HasFDerivAt (fun z ↦ gaussianKernel d σ (z - y))
      ((-(1 / σ ^ 2) * gaussianKernel d σ (x - y)) • realToDualL d (x - y)) x := by
    have hg := hasGradientAt_blurredDensity (μ := MeasureTheory.Measure.dirac y) hσ x
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      rw [blurredDensity_def, MeasureTheory.integral_dirac])).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [MeasureTheory.integral_dirac]
    change (InnerProductSpace.toDual ℝ (Euc (Fin d))
      (-(1 / σ ^ 2) • gaussianKernel d σ (x - y) • (x - y))) v =
      (-(1 / σ ^ 2) * gaussianKernel d σ (x - y)) *
        (InnerProductSpace.toDual ℝ (Euc (Fin d)) (x - y)) v
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, mul_assoc]
  have hsub : HasFDerivAt (fun z : Euc (Fin d) ↦ z - y)
      (ContinuousLinearMap.id ℝ (Euc (Fin d))) x := (hasFDerivAt_id x).sub_const y
  have hS_fd : HasFDerivAt (fun z ↦ (realToDualL d (z - y)).smulRight (z - y))
      ((smulL.comp (realToDualL d)).flip (x - y) + smulL (realToDualL d (x - y))) x := by
    have hbil := (smulL.hasFDerivAt.comp x ((realToDualL d).hasFDerivAt.comp x hsub)).clm_apply hsub
    refine (hbil.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun u ↦ ?_
    simp only [smulL, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  refine (hk_fd.smul hS_fd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [kernelOuterDeriv, smulL, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  module

private lemma norm_kernelOuterDeriv_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (x y : Euc (Fin d)) :
    ‖kernelOuterDeriv σ x y‖ ≤
      (gaussianNormConst d σ)⁻¹ * ((1 / σ ^ 2) * (1 + 8 * σ ^ 4) + 2 * (1 + 2 * σ ^ 2)) := by
  have hZ_pos : 0 < gaussianNormConst d σ := gaussianNormConst_pos d hσ.ne'
  have hdual_norm : ∀ u : Euc (Fin d), ‖realToDualL d u‖ = ‖u‖ :=
    fun u ↦ LinearIsometryEquiv.norm_map _ u
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set k := gaussianKernel d σ (x - y); set w := x - y
  have hk0 : 0 ≤ k := by dsimp [k]; rw [gaussianKernel_def, gaussianNormConst_def]; positivity
  obtain ⟨hp1, _, hp3⟩ := norm_pow_mul_exp_neg_le hσ w
  have hcube : k * ‖w‖ ^ 3 ≤ (gaussianNormConst d σ)⁻¹ * (1 + 8 * σ ^ 4) := by
    dsimp [k]; rw [mul_comm, gaussianKernel_def, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp3 (inv_nonneg.mpr hZ_pos.le)
  have hkw : k * ‖w‖ ≤ (gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2) := by
    dsimp [k]; rw [mul_comm, gaussianKernel_def, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp1 (inv_nonneg.mpr hZ_pos.le)
  have h1 : ‖(-(1 / σ ^ 2) * k * ⟪w, v⟫) • (realToDualL d w).smulRight w‖ ≤
      (gaussianNormConst d σ)⁻¹ * ((1 / σ ^ 2) * (1 + 8 * σ ^ 4)) * ‖v‖ := by
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, hdual_norm, ← sq, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2),
      abs_of_nonneg hk0]
    calc (1 / σ ^ 2) * k * |⟪w, v⟫| * ‖w‖ ^ 2
        ≤ (1 / σ ^ 2) * k * (‖w‖ * ‖v‖) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (abs_real_inner_le_norm w v) (by positivity)) (sq_nonneg _)
      _ = (1 / σ ^ 2) * (k * ‖w‖ ^ 3) * ‖v‖ := by ring
      _ ≤ (1 / σ ^ 2) * ((gaussianNormConst d σ)⁻¹ * (1 + 8 * σ ^ 4)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity))
            (norm_nonneg v)
      _ = (gaussianNormConst d σ)⁻¹ * ((1 / σ ^ 2) * (1 + 8 * σ ^ 4)) * ‖v‖ := by ring
  have h2 : ‖k • ((realToDualL d v).smulRight w + (realToDualL d w).smulRight v)‖ ≤
      (gaussianNormConst d σ)⁻¹ * (2 * (1 + 2 * σ ^ 2)) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk0]
    have hlin : ‖(realToDualL d v).smulRight w + (realToDualL d w).smulRight v‖ ≤
      2 * ‖w‖ * ‖v‖ := by
      have ha : ‖(realToDualL d v).smulRight w‖ ≤ ‖w‖ * ‖v‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, hdual_norm, mul_comm]
      have hb : ‖(realToDualL d w).smulRight v‖ ≤ ‖w‖ * ‖v‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply, hdual_norm]
      linarith [(norm_add_le _ _).trans (add_le_add ha hb)]
    calc k * ‖(realToDualL d v).smulRight w + (realToDualL d w).smulRight v‖
        ≤ k * (2 * ‖w‖ * ‖v‖) := mul_le_mul_of_nonneg_left hlin hk0
      _ = 2 * (k * ‖w‖) * ‖v‖ := by ring
      _ ≤ 2 * ((gaussianNormConst d σ)⁻¹ * (1 + 2 * σ ^ 2)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkw zero_le_two) (norm_nonneg v)
      _ = (gaussianNormConst d σ)⁻¹ * (2 * (1 + 2 * σ ^ 2)) * ‖v‖ := by ring
  have happ : kernelOuterDeriv σ x y v =
      (-(1 / σ ^ 2) * k * ⟪w, v⟫) • (realToDualL d w).smulRight w +
        k • ((realToDualL d v).smulRight w + (realToDualL d w).smulRight v) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [kernelOuterDeriv, k, w, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, realToDualL, ContinuousLinearEquiv.coe_coe]
    rfl
  rw [happ]; linarith [(norm_add_le _ _).trans (add_le_add h1 h2)]

private def kernelOuterMoment {d : ℕ} (μ : Measure (Euc (Fin d))) (σ : ℝ) (x : Euc (Fin d)) :
    Euc (Fin d) →L[ℝ] Euc (Fin d) :=
  ∫ y, gaussianKernel d σ (x - y) • (realToDualL d (x - y)).smulRight (x - y) ∂μ

private lemma integrable_kernelOuterMoment {d : ℕ} {μ : Measure (Euc (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    Integrable
      (fun y ↦ gaussianKernel d σ (x - y) • (realToDualL d (x - y)).smulRight (x - y)) μ := by
  have hZ_pos : 0 < gaussianNormConst d σ := gaussianNormConst_pos d hσ.ne'
  have hk : Continuous (fun y : Euc (Fin d) ↦ gaussianKernel d σ (x - y)) := by
    simp_rw [gaussianKernel_def, gaussianNormConst_def]; fun_prop
  have hS : Continuous (fun y : Euc (Fin d) ↦ (realToDualL d (x - y)).smulRight (x - y)) :=
    ((ContinuousLinearMap.smulRightL ℝ (Euc (Fin d)) (Euc (Fin d))).continuous.comp
      ((realToDualL d).continuous.comp (continuous_const.sub continuous_id))).clm_apply
      (continuous_const.sub continuous_id)
  refine Integrable.of_bound (hk.smul hS).aestronglyMeasurable
    ((gaussianNormConst d σ)⁻¹ * (2 * σ ^ 2)) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hk0 : 0 ≤ gaussianKernel d σ (x - y) := by
    rw [gaussianKernel_def, gaussianNormConst_def]; positivity
  rw [norm_smul, Real.norm_of_nonneg hk0, ContinuousLinearMap.norm_smulRight_apply]
  change gaussianKernel d σ (x - y) *
    (‖(InnerProductSpace.toDual ℝ (Euc (Fin d))) (x - y)‖ * ‖x - y‖) ≤ _
  rw [LinearIsometryEquiv.norm_map, ← sq, mul_comm, gaussianKernel_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_pow_mul_exp_neg_le hσ (x - y)).2.1
    (inv_nonneg.mpr hZ_pos.le)

private lemma hasFDerivAt_kernelOuterMoment {d : ℕ} {μ : Measure (Euc (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) (x : Euc (Fin d)) :
    HasFDerivAt (kernelOuterMoment μ σ) (∫ y, kernelOuterDeriv σ x y ∂μ) x := by
  let C_M : ℝ :=
    (gaussianNormConst d σ)⁻¹ * ((1 / σ ^ 2) * (1 + 8 * σ ^ 4) + 2 * (1 + 2 * σ ^ 2))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Filter.Eventually.of_forall fun z ↦ (integrable_kernelOuterMoment hσ z).aestronglyMeasurable)
    (integrable_kernelOuterMoment hσ x)
    ((continuous_kernelOuterDeriv_prod σ).comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y z _ ↦ norm_kernelOuterDeriv_le hσ z y)
    (integrable_const C_M)
    (Filter.Eventually.of_forall fun y z _ ↦ hasFDerivAt_kernelOuter hσ z y)

private lemma aestronglyMeasurable_kernelOuterDeriv {d : ℕ} {μ : Measure (Euc (Fin d))}
    (σ : ℝ) (x : Euc (Fin d)) :
    AEStronglyMeasurable (kernelOuterDeriv σ x) μ :=
  ((continuous_kernelOuterDeriv_prod σ).comp (continuous_const.prodMk continuous_id)
    ).aestronglyMeasurable

private lemma continuous_kernelOuterDeriv_fst {d : ℕ} (σ : ℝ) (y : Euc (Fin d)) :
    Continuous (fun x : Euc (Fin d) ↦ kernelOuterDeriv σ x y) := by
  let smulL := ContinuousLinearMap.smulRightL ℝ (Euc (Fin d)) (Euc (Fin d))
  have hw : Continuous (fun x : Euc (Fin d) ↦ x - y) := continuous_id.sub continuous_const
  have hk : Continuous (fun x : Euc (Fin d) ↦ gaussianKernel d σ (x - y)) := by
    simp_rw [gaussianKernel_def, gaussianNormConst_def]; fun_prop
  have hS : Continuous (fun x : Euc (Fin d) ↦
      (realToDualL d (x - y)).smulRight (x - y)) :=
    (smulL.continuous.comp ((realToDualL d).continuous.comp hw)).clm_apply hw
  exact (((ContinuousLinearMap.smulRightL ℝ (Euc (Fin d))
      (Euc (Fin d) →L[ℝ] Euc (Fin d))).continuous.comp
      ((continuous_const.mul hk).smul ((realToDualL d).continuous.comp hw))).clm_apply hS).add
    (hk.smul (((smulL.comp (realToDualL d)).flip.continuous.comp hw).add
      (smulL.continuous.comp ((realToDualL d).continuous.comp hw))))

private lemma continuous_integral_kernelOuterDeriv {d : ℕ} {μ : Measure (Euc (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun x ↦ ∫ y, kernelOuterDeriv σ x y ∂μ) := by
  let C_M : ℝ :=
    (gaussianNormConst d σ)⁻¹ * ((1 / σ ^ 2) * (1 + 8 * σ ^ 4) + 2 * (1 + 2 * σ ^ 2))
  exact MeasureTheory.continuous_of_dominated
    (F := fun x y ↦ kernelOuterDeriv σ x y) (bound := fun _ ↦ C_M)
    (aestronglyMeasurable_kernelOuterDeriv σ)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ norm_kernelOuterDeriv_le hσ x y)
    (integrable_const C_M)
    (Filter.Eventually.of_forall fun y ↦ continuous_kernelOuterDeriv_fst σ y)

private lemma contDiff_kernelOuterMoment {d : ℕ} {μ : Measure (Euc (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 1 (kernelOuterMoment μ σ) := by
  have hfd : ∀ x, HasFDerivAt (kernelOuterMoment μ σ) (∫ y, kernelOuterDeriv σ x y ∂μ) x :=
    hasFDerivAt_kernelOuterMoment hσ
  have hderiv_eq : fderiv ℝ (kernelOuterMoment μ σ) = fun x ↦ ∫ y, kernelOuterDeriv σ x y ∂μ :=
    funext fun x ↦ (hfd x).fderiv
  exact contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hfd x).differentiableAt, hderiv_eq ▸ continuous_integral_kernelOuterDeriv hσ⟩

/-- For $\sigma > 0$, the score projector $P_\sigma = \pi_\sigma'$ is $C^1$ on $\mathbb{R}^d$. -/
theorem contDiff_scoreProjector {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 1 (scoreProjector μ σ) := by
  have hp_cd2 : ContDiff ℝ 2 (blurredDensity μ σ) := contDiff_blurredDensity hσ
  have hp_cd1 : ContDiff ℝ 1 (blurredDensity μ σ) := hp_cd2.of_le one_le_two
  let id_fn : Euc (Fin d) → Euc (Fin d) →L[ℝ] Euc (Fin d) :=
    fun _ ↦ ContinuousLinearMap.id ℝ (Euc (Fin d))
  have hgrad_fd_eq : fderiv ℝ (∇ (blurredDensity μ σ)) =
      fun x ↦ -(1 / σ ^ 2) • (blurredDensity μ σ x • id_fn x -
        (1 / σ ^ 2) • kernelOuterMoment μ σ x) :=
    funext fun x ↦ (hasFDerivAt_gradient_blurredDensity hσ x).fderiv
  have hgrad_cd2 : ContDiff ℝ 2 (∇ (blurredDensity μ σ)) :=
    (contDiff_succ_iff_fderiv (n := (1 : ℕ))).mpr
      ⟨fun x ↦ (hasFDerivAt_gradient_blurredDensity hσ x).differentiableAt,
        fun h ↦ absurd h (by decide),
        hgrad_fd_eq ▸
          (((hp_cd1.smul (contDiff_const : ContDiff ℝ 1 id_fn)).sub
            ((contDiff_kernelOuterMoment hσ).const_smul (1 / σ ^ 2))
            ).const_smul (-(1 / σ ^ 2)))⟩
  have hstein_eq : steinScore μ σ =
      fun x ↦ (blurredDensity μ σ x)⁻¹ • ∇ (blurredDensity μ σ) x := funext fun x ↦ by
    have hg : HasGradientAt (blurredDensity μ σ) (∇ (blurredDensity μ σ) x) x :=
      (gradient_blurredDensity (μ := μ) hσ x).symm ▸ hasGradientAt_blurredDensity (μ := μ) hσ x
    exact (HasDerivAt.comp_hasGradientAt (g := blurredDensity μ σ)
      (Real.hasDerivAt_log (blurredDensity_pos hσ x).ne') hg).gradient
  have hstein_cd2 : ContDiff ℝ 2 (steinScore μ σ) := by
    rw [hstein_eq]; exact (hp_cd2.inv fun x ↦ (blurredDensity_pos hσ x).ne').smul hgrad_cd2
  have hproj_eq : scoreProjector μ σ =
      fun x ↦ ContinuousLinearMap.id ℝ (Euc (Fin d)) + σ ^ 2 • fderiv ℝ (steinScore μ σ) x :=
    funext fun x ↦ scoreProjector_def μ σ x
  rw [hproj_eq]
  exact contDiff_const.add ((hstein_cd2.fderiv_right (m := 1) (by decide)).const_smul (σ ^ 2))

lemma lipschitz_pair_of_contDiffOn_two {d : ℕ} {U K : Set (Euc (Fin d))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {s : Euc (Fin d) → Euc (Fin d)} (hs_cd : ContDiffOn ℝ 2 s U) :
    ∃ L_s : ℝ≥0, LipschitzOnWith L_s s K ∧ LipschitzOnWith L_s (fderiv ℝ s) K := by
  obtain ⟨L₁, hL₁⟩ := exists_lipschitzOn_of_contDiffOn_one hU hK hKU (hs_cd.of_le one_le_two)
  obtain ⟨L₂, hL₂⟩ := exists_lipschitzOn_of_contDiffOn_one hU hK hKU
    (fun z hz ↦ ((hs_cd.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) le_rfl).contDiffWithinAt)
  refine ⟨max L₁ L₂,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ (hL₁.dist_le_mul a ha b hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left L₁ L₂) dist_nonneg),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ (hL₂.dist_le_mul a ha b hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right L₁ L₂) dist_nonneg)⟩

/-! ### 2. Section 4 Theorem 3: Distance Invariance and Gradient-Field Convergence -/

lemma exists_cutoff_lipschitz_landingField {d : ℕ}
    {M : Set (Euc (Fin d))} (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    {τ η C L r_max : ℝ} (hη : 0 < η) (hC0 : 0 ≤ C) (hr_max_lt : r_max < τ)
    {s : Euc (Fin d) → Euc (Fin d)}
    (hs_cont : ContinuousOn s (tubularNhbd M τ))
    (hds_cont : ContinuousOn (fderiv ℝ s) (tubularNhbd M τ))
    (hs_lip : ∀ K, IsCompact K → K ⊆ tubularNhbd M τ →
      ∃ L_s : ℝ≥0, LipschitzOnWith L_s s K ∧ LipschitzOnWith L_s (fderiv ℝ s) K)
    (hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ))
    {f : Euc (Fin d) → ℝ}
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {x₀ : Euc (Fin d)} (hx₀_r : Metric.infDist x₀ M ≤ r_max) :
    let K₀ : Set (Euc (Fin d)) := {y | Metric.infDist y M ≤ r_max}
    ∃ (χ : Euc (Fin d) → ℝ) (K_cut : ℝ≥0),
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ K₀, χ y = 1) ∧
      LipschitzWith K_cut (fun y ↦ χ y • landingField s f η y) := by
  intro K₀
  have hK₀_comp : IsCompact K₀ := isCompact_infDist_le_tube hM_ne hM_comp r_max
  have hK₀_sub : K₀ ⊆ tubularNhbd M τ := fun y hy ↦
    (mem_tubularNhbd_iff_infDist_lt hM_ne).mpr
      ((show Metric.infDist y M ≤ r_max from hy).trans_lt hr_max_lt)
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    hK₀_comp.exists_contDiff_cutoff (isOpen_tubularNhbd M τ) hK₀_sub
  let K₁ : Set (Euc (Fin d)) := tsupport χ
  have hx₀_K₁ : x₀ ∈ K₁ := subset_tsupport χ (Function.mem_support.mpr
    ((interior_subset (hχ_one hx₀_r) : χ x₀ = 1) ▸ one_ne_zero))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    hχ_cpt.isCompact.exists_thickening_subset_open (isOpen_tubularNhbd M τ) hχ_tsupp
  let δ : ℝ≥0 := ⟨δ₀ / 2, (half_pos hδ₀_pos).le⟩; have hδ_pos : (0 : ℝ) < δ := half_pos hδ₀_pos
  let K₂ : Set (Euc (Fin d)) := Metric.cthickening (δ : ℝ) K₁
  have hK₂_comp : IsCompact K₂ := hχ_cpt.isCompact.cthickening
  have hK₂_sub : K₂ ⊆ tubularNhbd M τ :=
    (Metric.cthickening_subset_thickening (half_lt_self hδ₀_pos) K₁).trans hδ₀_sub
  obtain ⟨L_s, hL_s, hL_ds⟩ := hs_lip K₂ hK₂_comp hK₂_sub
  obtain ⟨z_ds, _, hz_ds⟩ := hK₂_comp.exists_isMaxOn
    ⟨x₀, Metric.self_subset_cthickening K₁ hx₀_K₁⟩ ((hds_cont.mono hK₂_sub).norm)
  let B_ds : ℝ := max ‖fderiv ℝ s z_ds‖ 0
  have hB_ds0 : 0 ≤ B_ds := le_max_right _ _
  have hB_ds : ∀ y ∈ K₂, ‖fderiv ℝ s y‖ ≤ B_ds := fun y hy ↦ (hz_ds hy).trans (le_max_left _ _)
  let L_max : ℝ := max L 0
  let L_V : ℝ := B_ds * L_max * (L_s : ℝ) + (L_s : ℝ) * C + η * ((L_s : ℝ) + 1)
  have hV_lip_K₂ : ∀ y ∈ K₂, ∀ z ∈ K₂,
      ‖landingField s f η y - landingField s f η z‖ ≤ L_V * dist y z := by
    intro y hy z hz
    have hsplit : landingField s f η y - landingField s f η z =
        -((fderiv ℝ s y) (∇ f (s y) - ∇ f (s z)) +
          (fderiv ℝ s y - fderiv ℝ s z) (∇ f (s z))) + η • ((s y - s z) - (y - z)) := by
      simp only [landingField_def, map_sub, sub_apply]; module
    have hs_yz : ‖s y - s z‖ ≤ (L_s : ℝ) * dist y z := by
      rw [← dist_eq_norm]; exact hL_s.dist_le_mul y hy z hz
    have hg_yz : ‖∇ f (s y) - ∇ f (s z)‖ ≤ L_max * ((L_s : ℝ) * dist y z) :=
      ((hL (s y) (hs_maps (hK₂_sub hy)) (s z) (hs_maps (hK₂_sub hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hs_yz (le_max_right L 0))
    have ht1 : ‖(fderiv ℝ s y) (∇ f (s y) - ∇ f (s z))‖ ≤
        B_ds * L_max * (L_s : ℝ) * dist y z :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hB_ds y hy) hg_yz
        (norm_nonneg _) hB_ds0).trans_eq (by ring))
    have ht2 : ‖(fderiv ℝ s y - fderiv ℝ s z) (∇ f (s z))‖ ≤ (L_s : ℝ) * C * dist y z :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
        (by rw [← dist_eq_norm]; exact hL_ds.dist_le_mul y hy z hz)
        (hC (s z) (hs_maps (hK₂_sub hz))) (norm_nonneg _)
        (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).trans_eq (by ring))
    have ht3 : ‖η • ((s y - s z) - (y - z))‖ ≤ η * ((L_s : ℝ) + 1) * dist y z := by
      rw [norm_smul, Real.norm_of_nonneg hη.le]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add hs_yz (by rw [← dist_eq_norm]))) hη.le).trans_eq (by ring)
    have htot := hsplit.symm ▸ (norm_add_le _ _).trans (add_le_add
      ((norm_neg _).le.trans ((norm_add_le _ _).trans (add_le_add ht1 ht2))) ht3)
    dsimp [L_V]; linarith
  have hV_cont : ContinuousOn (landingField s f η) (tubularNhbd M τ) := by
    have hg_cont : ContinuousOn (∇ f) (tubularNhbd M τ) :=
      (LipschitzOnWith.of_dist_le_mul (K := L_max.toNNReal) fun y hy z hz ↦ by
        rw [Real.coe_toNNReal L_max (le_max_right L 0), dist_eq_norm, dist_eq_norm]
        exact (hL y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 0)
          (norm_nonneg _))).continuousOn
    exact (hds_cont.clm_apply (hg_cont.comp hs_cont hs_maps)).neg.add
      ((hs_cont.sub continuousOn_id).const_smul η)
  obtain ⟨z_V, _, hz_V⟩ :=
    hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩ ((hV_cont.mono hχ_tsupp).norm)
  let B_V : ℝ := max ‖landingField s f η z_V‖ 0
  have hB_V : ∀ y ∈ K₁, ‖landingField s f η y‖ ≤ B_V := fun y hy ↦ (hz_V hy).trans (le_max_left _ _)
  obtain ⟨z_χ, _, hz_χ⟩ := hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩
    (hχ_cd.continuous_fderiv (by simp)).norm.continuousOn
  let K_χ : ℝ := ‖fderiv ℝ χ z_χ‖
  have hχ_lip : ∀ y z, |χ y - χ z| ≤ K_χ * dist y z := fun y z ↦ by
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (C := K_χ.toNNReal)
      (hχ_cd.differentiable (by simp)) fun w ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K_χ (norm_nonneg _)]
        by_cases hw : w ∈ K₁
        · exact hz_χ hw
        · rw [← TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.gradient_of_notMem_tsupport hw,
            norm_zero]; exact norm_nonneg _
    simpa only [Real.dist_eq, Real.coe_toNNReal K_χ (norm_nonneg _)] using hlip.dist_le_mul y z
  let v_cut : Euc (Fin d) → Euc (Fin d) := fun y ↦ χ y • landingField s f η y
  have hv_bd : ∀ y, ‖v_cut y‖ ≤ B_V := fun y ↦ by
    by_cases hy : y ∈ K₁
    · rw [show v_cut y = χ y • landingField s f η y from rfl, norm_smul,
        Real.norm_of_nonneg (hχ_range ⟨y, rfl⟩).1]
      exact (mul_le_mul (hχ_range ⟨y, rfl⟩).2 (hB_V y hy) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · simp only [v_cut, image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      exact le_max_right _ _
  let K_cut : ℝ := max (K_χ * B_V + L_V) (2 * B_V / δ)
  refine ⟨χ, K_cut.toNNReal, fun y ↦ hχ_range ⟨y, rfl⟩,
    fun y hy ↦ interior_subset (hχ_one hy), LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_trans (by positivity) (le_max_left _ _)), dist_eq_norm]
  by_cases hfar : δ ≤ dist y z
  · refine ((norm_sub_le _ _).trans (add_le_add (hv_bd y) (hv_bd z))).trans ?_
    rw [show B_V + B_V = (2 * B_V / δ) * δ by field_simp [hδ_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_left hfar (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · rw [not_le] at hfar
    have hnear_aux : ∀ a b, a ∈ K₁ → dist a b < δ →
        ‖v_cut a - v_cut b‖ ≤ (K_χ * B_V + L_V) * dist a b := fun a b haK hab ↦ by
      have hbK₂ : b ∈ K₂ := Metric.thickening_subset_cthickening δ K₁
        (Metric.mem_thickening_iff.mpr ⟨a, haK, by rw [dist_comm]; exact hab⟩)
      rw [show v_cut a - v_cut b = (χ a - χ b) • landingField s f η a +
          χ b • (landingField s f η a - landingField s f η b) by dsimp [v_cut]; module]
      have h1 : ‖(χ a - χ b) • landingField s f η a‖ ≤ K_χ * B_V * dist a b := by
        rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul (hχ_lip a b) (hB_V a haK)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) dist_nonneg)).trans_eq (by ring)
      have h2 : ‖χ b • (landingField s f η a - landingField s f η b)‖ ≤ L_V * dist a b := by
        rw [norm_smul, Real.norm_of_nonneg (hχ_range ⟨b, rfl⟩).1]
        exact (mul_le_mul (hχ_range ⟨b, rfl⟩).2
          (hV_lip_K₂ a (Metric.self_subset_cthickening K₁ haK) b hbK₂)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    by_cases hyK : y ∈ K₁
    · exact (hnear_aux y z hyK hfar).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · by_cases hzK : z ∈ K₁
      · rw [norm_sub_rev, dist_comm]
        exact (hnear_aux z y hzK (dist_comm y z ▸ hfar)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · rw [image_eq_zero_of_notMem_tsupport hyK,
          image_eq_zero_of_notMem_tsupport hzK, zero_smul, zero_smul, sub_self, norm_zero]
        exact mul_nonneg (le_trans (by positivity) (le_max_left _ _)) dist_nonneg

private lemma exists_cutoff_continuous_bounded_landingField {d : ℕ}
    {M : Set (Euc (Fin d))} (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    {τ η L r_max : ℝ} (hr_max_lt : r_max < τ)
    {s : Euc (Fin d) → Euc (Fin d)} (hs_cd : ContDiffOn ℝ 1 s (tubularNhbd M τ))
    (hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ))
    {f : Euc (Fin d) → ℝ}
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {x₀ : Euc (Fin d)} (hx₀_r : Metric.infDist x₀ M ≤ r_max) :
    let K₀ : Set (Euc (Fin d)) := {y | Metric.infDist y M ≤ r_max}
    ∃ (χ : Euc (Fin d) → ℝ) (B_V : ℝ),
      0 ≤ B_V ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ K₀, χ y = 1) ∧
      Continuous (fun y ↦ χ y • landingField s f η y) ∧
      (∀ y, ‖χ y • landingField s f η y‖ ≤ B_V) := by
  intro K₀
  have hK₀_comp : IsCompact K₀ := isCompact_infDist_le_tube hM_ne hM_comp r_max
  have hK₀_sub : K₀ ⊆ tubularNhbd M τ := fun y hy ↦
    (mem_tubularNhbd_iff_infDist_lt hM_ne).mpr
      ((show Metric.infDist y M ≤ r_max from hy).trans_lt hr_max_lt)
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    hK₀_comp.exists_contDiff_cutoff (isOpen_tubularNhbd M τ) hK₀_sub
  let K₁ : Set (Euc (Fin d)) := tsupport χ
  have hx₀_K₁ : x₀ ∈ K₁ := subset_tsupport χ (Function.mem_support.mpr
    ((interior_subset (hχ_one hx₀_r) : χ x₀ = 1) ▸ one_ne_zero))
  have hs_cont : ContinuousOn s (tubularNhbd M τ) := hs_cd.continuousOn
  have hds_cont : ContinuousOn (fderiv ℝ s) (tubularNhbd M τ) :=
    continuousOn_fderiv_of_contDiffOn one_ne_zero (isOpen_tubularNhbd M τ) hs_cd
  have hg_cont : ContinuousOn (∇ f) (tubularNhbd M τ) :=
    (LipschitzOnWith.of_dist_le_mul (K := (max L 0).toNNReal) fun y hy z hz ↦ by
      rw [Real.coe_toNNReal _ (le_max_right L 0), dist_eq_norm, dist_eq_norm]
      exact (hL y hy z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).continuousOn
  have hV_cont : ContinuousOn (landingField s f η) (tubularNhbd M τ) :=
    (hds_cont.clm_apply (hg_cont.comp hs_cont hs_maps)).neg.add
      ((hs_cont.sub continuousOn_id).const_smul η)
  obtain ⟨z_V, _, hz_V⟩ :=
    hχ_cpt.isCompact.exists_isMaxOn ⟨x₀, hx₀_K₁⟩ ((hV_cont.mono hχ_tsupp).norm)
  let B_V : ℝ := max ‖landingField s f η z_V‖ 0
  have hB_V0 : 0 ≤ B_V := le_max_right _ _
  have hB_V : ∀ y ∈ K₁, ‖landingField s f η y‖ ≤ B_V := fun y hy ↦ (hz_V hy).trans (le_max_left _ _)
  let v_cut : Euc (Fin d) → Euc (Fin d) := fun y ↦ χ y • landingField s f η y
  have hv_cont : Continuous v_cut := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tubularNhbd M τ
    · exact ((hχ_cd.continuous.continuousOn.smul hV_cont).continuousAt
        ((isOpen_tubularNhbd M τ).mem_nhds hy))
    · have hy_not_K₁ : y ∈ (tsupport χ)ᶜ := fun hmem ↦ hy (hχ_tsupp hmem)
      have hzero : v_cut =ᶠ[𝓝 y] (0 : Euc (Fin d) → Euc (Fin d)) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy_not_K₁] with z hz
        simp [v_cut, image_eq_zero_of_notMem_tsupport hz]
      exact continuousAt_const.congr hzero.symm
  have hv_bd : ∀ y, ‖v_cut y‖ ≤ B_V := fun y ↦ by
    by_cases hy : y ∈ K₁
    · rw [show v_cut y = χ y • landingField s f η y from rfl, norm_smul,
        Real.norm_of_nonneg (hχ_range ⟨y, rfl⟩).1]
      exact (mul_le_mul (hχ_range ⟨y, rfl⟩).2 (hB_V y hy) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · simp only [v_cut, image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      exact hB_V0
  exact ⟨χ, B_V, hB_V0, fun y ↦ hχ_range ⟨y, rfl⟩,
    fun y hy ↦ interior_subset (hχ_one hy), hv_cont, hv_bd⟩

private lemma exists_forwardRay_hasDerivAt_of_continuous_bounded {d : ℕ}
    {v : Euc (Fin d) → Euc (Fin d)} (hv_cont : Continuous v)
    {B : ℝ} (hB : 0 ≤ B) (hv_bd : ∀ y, ‖v y‖ ≤ B) (x₀ : Euc (Fin d)) :
    ∃ x : ℝ → Euc (Fin d),
      x 0 = x₀ ∧
      HasDerivWithinAt x (v (x 0)) (Icc (0 : ℝ) 1) 0 ∧
      ∀ t > 0, HasDerivAt x (v (x t)) t := by
  let g : ℝ → Euc (Fin d) → Euc (Fin d) := fun _ y ↦ v y
  let F : ℕ → Euc (Fin d) → ℝ → Euc (Fin d) :=
    fun n ξ ↦ ODE.linearGrowthFlow g (n : ℝ) ((n : ℝ) + 1) ξ
  let stepPt : ℕ → Euc (Fin d) := Nat.rec x₀ (fun n prev ↦ F n prev ((n : ℝ) + 1))
  let seg : ℕ → ℝ → Euc (Fin d) := fun n ↦ F n (stepPt n)
  let fwd : ℝ → Euc (Fin d) := fun t ↦ seg (Nat.floor t) t
  have hg_cont : ∀ n : ℕ, ContinuousOn (uncurry g) (Icc (n : ℝ) ((n : ℝ) + 1) ×ˢ univ) :=
    fun _ ↦ (hv_cont.comp continuous_snd).continuousOn
  have hg_bd : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), ∀ y, ‖g t y‖ ≤ B * (1 + ‖y‖) :=
    fun _ _ _ y ↦ (hv_bd y).trans (le_mul_of_one_le_right hB (by linarith [norm_nonneg y]))
  have hseg_init : ∀ n : ℕ, seg n (n : ℝ) = stepPt n :=
    fun n ↦ ODE.linearGrowthFlow_init g (n : ℝ) ((n : ℝ) + 1) (stepPt n)
  have hseg_succ : ∀ n : ℕ, seg n ((n : ℝ) + 1) = stepPt (n + 1) := fun _ ↦ rfl
  have hseg_deriv : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivWithinAt (seg n) (v (seg n t)) (Icc (n : ℝ) ((n : ℝ) + 1)) t := fun n ↦
    ODE.hasDerivWithinAt_linearGrowthFlow (by linarith) hB (hg_cont n) (hg_bd n) (stepPt n)
  have hfwd_eqOn : ∀ n : ℕ, EqOn fwd (seg n) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    intro n s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
        rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      dsimp [fwd]
      rw [hfl, hseg_succ n, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hseg_init (n + 1)
    · have hfl : Nat.floor s = n :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hs.1)).mpr ⟨hs.1, hs_lt⟩
      dsimp [fwd]
      rw [hfl]
  have hfwd0 : fwd 0 = x₀ := by
    dsimp [fwd]; rw [Nat.floor_zero]
    simpa [stepPt] using hseg_init 0
  have hfwd_right : HasDerivWithinAt fwd (v (fwd 0)) (Icc (0 : ℝ) 1) 0 := by
    have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) := by norm_num
    have hd := (hseg_deriv 0 0 h0_mem).congr (fun s hs ↦ hfwd_eqOn 0 (by simpa using hs))
      (hfwd_eqOn 0 h0_mem)
    simpa [hfwd_eqOn 0 h0_mem] using hd
  refine ⟨fwd, hfwd0, hfwd_right, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor t
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht.le
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases eq_or_lt_of_le hn_le with h_eq | hn_lt
  · have hn_ne : n ≠ 0 := by
      intro h0; rw [h0] at h_eq; simp at h_eq; linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have ht_eq : t = (m : ℝ) + 1 := by rw [← h_eq, hm]; push_cast; ring
    have hmem_left : t ∈ Icc (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith, ht_eq.le⟩
    have hmem_right : t ∈ Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := ⟨ht_eq.ge, by linarith⟩
    have hd_left : HasDerivWithinAt fwd (v (fwd t)) (Icc (m : ℝ) ((m : ℝ) + 1)) t := by
      have hd := (hseg_deriv m t hmem_left).congr (fun s hs ↦ hfwd_eqOn m hs)
        (hfwd_eqOn m hmem_left)
      rwa [← hfwd_eqOn m hmem_left] at hd
    have hd_right : HasDerivWithinAt fwd (v (fwd t)) (Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) t := by
      have hIcc :
          Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) = Icc ((m : ℝ) + 1) ((m : ℝ) + 2) := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]; norm_num
      have hmem' : t ∈ Icc ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1) := hIcc.symm ▸ hmem_right
      have hd := (hseg_deriv (m + 1) t hmem').congr
        (fun s hs ↦ hfwd_eqOn (m + 1) hs) (hfwd_eqOn (m + 1) hmem')
      rw [hIcc] at hd
      rwa [← hfwd_eqOn (m + 1) hmem'] at hd
    have hd_union := hd_left.union hd_right
    rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hd_union
    exact hd_union.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  · have hmem : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨hn_lt.le, ht_lt.le⟩
    have hd := (hseg_deriv n t hmem).congr (fun s hs ↦ hfwd_eqOn n hs) (hfwd_eqOn n hmem)
    rw [← hfwd_eqOn n hmem] at hd
    exact hd.hasDerivAt (Icc_mem_nhds hn_lt ht_lt)

private lemma exists_global_hasDerivAt_of_continuous_bounded {d : ℕ}
    {v : Euc (Fin d) → Euc (Fin d)} (hv_cont : Continuous v)
    {B : ℝ} (hB : 0 ≤ B) (hv_bd : ∀ y, ‖v y‖ ≤ B) (x₀ : Euc (Fin d)) :
    ∃ x : ℝ → Euc (Fin d), x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (v (x t)) t := by
  obtain ⟨fwd, hfwd0, hfwd_right, hfwd_pos⟩ :=
    exists_forwardRay_hasDerivAt_of_continuous_bounded hv_cont hB hv_bd x₀
  obtain ⟨bwd, hbwd0, hbwd_right, hbwd_pos⟩ :=
    exists_forwardRay_hasDerivAt_of_continuous_bounded hv_cont.neg hB
      (fun y ↦ by simpa only [Pi.neg_apply, norm_neg] using hv_bd y) x₀
  let x : ℝ → Euc (Fin d) := fun t ↦ if 0 ≤ t then fwd t else bwd (-t)
  have hx0 : x 0 = x₀ := by simp [x, hfwd0]
  refine ⟨x, hx0, fun t ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h_ev : x =ᶠ[𝓝 t] fun s ↦ bwd (-s) := by
      filter_upwards [Iio_mem_nhds ht_neg] with s hs
      simp [x, not_le.mpr hs]
    have hd_comp : HasDerivAt (fun s ↦ bwd (-s)) (v (bwd (-t))) t :=
      ((hbwd_pos (-t) (neg_pos.mpr ht_neg)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
    have hxt : x t = bwd (-t) := by simp [x, not_le.mpr ht_neg]
    rw [hxt]
    exact hd_comp.congr_of_eventuallyEq h_ev
  · have heq_right : EqOn x fwd (Icc (0 : ℝ) 1) := fun s hs ↦ by simp [x, hs.1]
    have heq_left : EqOn x (fun s ↦ bwd (-s)) (Icc (-1 : ℝ) 0) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · simp [x, hfwd0, hbwd0]
      · simp [x, not_le.mpr hs_lt]
    have hd_right : HasDerivWithinAt x (v (x 0)) (Icc (0 : ℝ) 1) 0 := by
      have hx_0 : x 0 = fwd 0 := by simp [x]
      rw [hx_0]
      exact hfwd_right.congr heq_right hx_0
    have hd_left : HasDerivWithinAt x (v (x 0)) (Icc (-1 : ℝ) 0) 0 := by
      have hd_bwd : HasDerivWithinAt (fun s ↦ bwd (-s)) (v (bwd 0)) (Icc (-1 : ℝ) 0) 0 := by
        have hbwd_right' : HasDerivWithinAt bwd ((-v) (bwd (-0))) (Icc (0 : ℝ) 1) (-0) := by
          simpa only [neg_zero] using hbwd_right
        have hcomp : HasDerivWithinAt (fun s ↦ bwd (-s)) ((-1 : ℝ) • ((-v) (bwd (-0))))
            (Icc (-1 : ℝ) 0) 0 :=
          hbwd_right'.scomp 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
            (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        exact hcomp.congr_deriv (by simp [neg_zero])
      have hxb0 : x 0 = bwd (-0) := by simp [x, hfwd0, hbwd0]
      rw [show x 0 = bwd 0 by simpa using hxb0]
      exact hd_bwd.congr heq_left hxb0
    have hd_union := hd_left.union hd_right
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hd_union
    exact hd_union.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  · have h_ev : x =ᶠ[𝓝 t] fwd := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      simp [x, hs.le]
    have hxt : x t = fwd t := by simp [x, ht_pos.le]
    rw [hxt]
    exact (hfwd_pos t ht_pos).congr_of_eventuallyEq h_ev

private lemma sqDist_deriv_nonpos_of_ge_tauInv {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (Euc (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' η C : ℝ} (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η)
    {s : Euc (Fin d) → Euc (Fin d)} (hs_approx : ProjUniformApprox M τ ε' s)
    {f : Euc (Fin d) → ℝ} (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {χ : Euc (Fin d) → ℝ} (hχ_nonneg : ∀ y, 0 ≤ χ y) {x : ℝ → Euc (Fin d)}
    {u : ℝ} (hu_tub : x u ∈ tubularNhbd M τ)
    (hu_ge : (C / η + 1) * ε' ≤ Metric.infDist (x u) M) :
    ⟪x u - Metric.nearestPointProj M (x u), χ (x u) • landingField s f η (x u)⟫ ≤ 0 := by
  rw [real_inner_smul_right, ← gradient_sqDist hM.1 hM.2.1.isClosed hτ_lt.le hu_tub]
  have hlie := lieDerivative_sqDist_le hM hr hτ_lt.le hη.le f hs_approx hs_C hu_tub
  set r_u := Metric.infDist (x u) M; have hr_u0 : 0 ≤ r_u := Metric.infDist_nonneg
  have hsqrt_u : Real.sqrt (2 * sqDist M (x u)) = r_u := by
    rw [sqDist_def, show 2 * ((1 / 2 : ℝ) * r_u ^ 2) = r_u ^ 2 by ring, Real.sqrt_sq hr_u0]
  have hquad : -2 * η * sqDist M (x u) + ε' * (C + η) * Real.sqrt (2 * sqDist M (x u)) =
      -η * r_u * (r_u - (C / η + 1) * ε') := by
    rw [hsqrt_u, sqDist_def]; field_simp [hη.ne']; ring
  rw [hquad] at hlie
  exact mul_nonpos_of_nonneg_of_nonpos (hχ_nonneg (x u))
    (hlie.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr_u0) (sub_nonneg.mpr hu_ge)))

lemma sublevel_invariance_of_sqDist_deriv {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (Euc (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' η C : ℝ} (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) (hη : 0 < η)
    (hτ_inv_lt : (C / η + 1) * ε' < τ)
    {s : Euc (Fin d) → Euc (Fin d)} (hs_approx : ProjUniformApprox M τ ε' s)
    {f : Euc (Fin d) → ℝ} (hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C)
    {χ : Euc (Fin d) → ℝ} (hχ_nonneg : ∀ y, 0 ≤ χ y)
    {x : ℝ → Euc (Fin d)} (hx_deriv : ∀ t, HasDerivAt x (χ (x t) • landingField s f η (x t)) t)
    {t_start : ℝ} (hstart_lt : Metric.infDist (x t_start) M < τ) {T : ℝ} (hT : t_start ≤ T) :
    Metric.infDist (x T) M ≤ max (Metric.infDist (x t_start) M) ((C / η + 1) * ε') := by
  let b_0 : ℝ := max (Metric.infDist (x t_start) M) ((C / η + 1) * ε')
  have hb0_lt : b_0 < τ := max_lt hstart_lt hτ_inv_lt
  by_contra hnot; rw [not_le] at hnot
  let b : ℝ := (b_0 + min (Metric.infDist (x T) M) τ) / 2
  have hb_gt : b_0 < b := by
    have : b_0 < min (Metric.infDist (x T) M) τ := lt_min hnot hb0_lt; dsimp [b]; linarith
  have hb_lt_τ : b < τ := by
    have : min (Metric.infDist (x T) M) τ ≤ τ := min_le_right _ _; dsimp [b]; linarith
  have hb_le_T : b ≤ Metric.infDist (x T) M := by
    have : min (Metric.infDist (x T) M) τ ≤ Metric.infDist (x T) M := min_le_left _ _
    dsimp [b]; linarith
  have hinf_cont : Continuous (fun u ↦ Metric.infDist (x u) M) :=
    (Metric.continuous_infDist_pt M).comp
      (continuous_iff_continuousAt.mpr fun u ↦ (hx_deriv u).continuousAt)
  let E_b : Set ℝ := {u ∈ Icc t_start T | b ≤ Metric.infDist (x u) M}
  have hE_closed : IsClosed E_b := isClosed_Icc.inter (isClosed_le continuous_const hinf_cont)
  have hE_bdd : BddBelow E_b := ⟨t_start, fun _ h ↦ h.1.1⟩
  let t₁ : ℝ := sInf E_b
  have ht₁_mem : t₁ ∈ E_b := hE_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hb_le_T⟩ hE_bdd
  have ht₁_in_tub : ∀ u ∈ Icc t_start t₁, x u ∈ tubularNhbd M τ := by
    intro u hu; rw [mem_tubularNhbd_iff_infDist_lt hM.1]
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · have hle_b : Metric.infDist (x t₁) M ≤ b := by
        by_contra hgt_b; rw [not_le] at hgt_b
        have ht₁_gt_start : t_start < t₁ := by
          rcases eq_or_lt_of_le ht₁_mem.1.1 with h_eq | h_lt
          · linarith [show Metric.infDist (x t_start) M ≤ b_0 from le_max_left _ _,
              show b ≤ Metric.infDist (x t₁) M from ht₁_mem.2, h_eq ▸ ht₁_mem.2]
          · exact h_lt
        obtain ⟨u', hu'_mem, hu'_eq⟩ := intermediate_value_Icc ht₁_gt_start.le
          hinf_cont.continuousOn ⟨(show Metric.infDist (x t_start) M ≤ b by
            linarith [show Metric.infDist (x t_start) M ≤ b_0 from le_max_left _ _]), ht₁_mem.2⟩
        exact (fun hmem ↦ not_lt_of_ge (csInf_le hE_bdd hmem) (by
          rcases eq_or_lt_of_le hu'_mem.2 with rfl | hlt
          · linarith
          · exact hlt)) ⟨⟨hu'_mem.1, hu'_mem.2.trans ht₁_mem.1.2⟩, hu'_eq.ge⟩
      exact hle_b.trans_lt hb_lt_τ
    · have hlt_b : Metric.infDist (x u) M < b := by
        by_contra hge_b
        exact (fun hmem ↦ not_lt_of_ge (csInf_le hE_bdd hmem) hu_lt)
          ⟨⟨hu.1, hu_lt.le.trans ht₁_mem.1.2⟩, not_lt.mp hge_b⟩
      exact hlt_b.trans hb_lt_τ
  let S_0 : Set ℝ := {u ∈ Icc t_start t₁ | Metric.infDist (x u) M ≤ b_0}
  have hS0_comp : IsCompact S_0 :=
    isCompact_Icc.inter_right (isClosed_le hinf_cont continuous_const)
  let t₀ : ℝ := sSup S_0
  have ht₀_mem : t₀ ∈ S_0 :=
    hS0_comp.sSup_mem ⟨t_start, ⟨le_rfl, ht₁_mem.1.1⟩, le_max_left _ _⟩
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht₀_mem.1.2 with heq | hlt
    · linarith [ht₀_mem.2, heq ▸ ht₁_mem.2]
    · exact hlt
  have hge_b0 : ∀ u ∈ Icc t₀ t₁, b_0 ≤ Metric.infDist (x u) M := by
    intro u hu; rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
    · by_contra hlt_b0; rw [not_le] at hlt_b0
      obtain ⟨δ₁, hδ₁, hball_lt⟩ := Metric.isOpen_iff.mp
        (isOpen_lt hinf_cont continuous_const) t₀ hlt_b0
      let u' := min (t₀ + δ₁ / 2) t₁
      have ht₀_lt_u' : t₀ < u' := lt_min (by linarith) ht₀_lt_t₁
      exact not_lt_of_ge (le_csSup hS0_comp.bddAbove
        (⟨⟨ht₀_mem.1.1.trans ht₀_lt_u'.le, min_le_right _ _⟩,
          (hball_lt (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_lt_u'.le)]
            linarith [min_le_left (t₀ + δ₁ / 2) t₁]))).le⟩ : u' ∈ S_0)) ht₀_lt_u'
    · by_contra hlt_b0; rw [not_le] at hlt_b0
      exact not_lt_of_ge (le_csSup hS0_comp.bddAbove
        (⟨⟨ht₀_mem.1.1.trans hu_gt.le, hu.2⟩, hlt_b0.le⟩ : u ∈ S_0)) hu_gt
  have hant : AntitoneOn (fun u ↦ sqDist M (x u)) (Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
      (fun u hu ↦ ((hasDerivAt_sqDist_comp hM.1 hM.2.1.isClosed hτ_lt.le
        (ht₁_in_tub u ⟨ht₀_mem.1.1.trans hu.1,
          hu.2⟩) (hx_deriv u)).continuousAt.continuousWithinAt))
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hasDerivAt_sqDist_comp hM.1 hM.2.1.isClosed hτ_lt.le
          (ht₁_in_tub u ⟨ht₀_mem.1.1.trans hu.1.le, hu.2.le⟩) (hx_deriv u)).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact sqDist_deriv_nonpos_of_ge_tauInv hM hr hτ_lt hη hs_approx hs_C hχ_nonneg
          (ht₁_in_tub u ⟨ht₀_mem.1.1.trans hu.1.le, hu.2.le⟩)
          ((le_max_right _ _).trans (hge_b0 u ⟨hu.1.le, hu.2.le⟩)))
  have hsq_le := hant ⟨le_rfl, ht₀_lt_t₁.le⟩ ⟨ht₀_lt_t₁.le, le_rfl⟩ ht₀_lt_t₁.le
  dsimp only at hsq_le; rw [sqDist_def, sqDist_def] at hsq_le
  have hinf_t₁_le : Metric.infDist (x t₁) M ≤ Metric.infDist (x t₀) M := by
    nlinarith [sq_nonneg (Metric.infDist (x t₁) M), sq_nonneg (Metric.infDist (x t₀) M),
      Metric.infDist_nonneg (x := x t₁) (s := M), Metric.infDist_nonneg (x := x t₀) (s := M)]
  linarith [ht₀_mem.2, ht₁_mem.2]

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`, distance invariance and asymptotic tube
attraction): for any $C^1$ vector field $s$ satisfying `ProjUniformApprox M τ ε' s` with
$(C/\eta + 1)\epsilon' < \tau$, the denoising landing flow starting in $\mathcal{T}(\tau)$ exists
globally for all $t \ge 0$, preserves sublevel tubes $\mathrm{dist}_{\mathcal{M}}(x(t)) \le
\max\{\mathrm{dist}_{\mathcal{M}}(x_0), (C/\eta + 1)\epsilon'\}$, attracts trajectories into
arbitrarily small neighborhoods of $\{y \mid \mathrm{dist}_{\mathcal{M}}(y) \le (C/\eta +
1)\epsilon'\}$,
and has all forward accumulation points inside $\{y \mid \mathrm{dist}_{\mathcal{M}}(y) \le
(C/\eta + 1)\epsilon'\} \subseteq \mathcal{T}(\tau)$. -/
theorem flowSigmaPositive_distance_invariance {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' η C L : ℝ} (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hη : 0 < η) (hC0 : 0 ≤ C) (hε' : 0 ≤ ε') (hτ_inv_lt : (C / η + 1) * ε' < τ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_cd : ContDiffOn ℝ 1 s (tubularNhbd M τ)) (hs_approx : ProjUniformApprox M τ ε' s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    let τ_inv := (C / η + 1) * ε'
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd M τ) ∧
      (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
      (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      ∀ xStar, MapClusterPt xStar atTop x →
        Metric.infDist xStar M ≤ τ_inv ∧ xStar ∈ tubularNhbd M τ := by
  intro τ_inv
  have hε'_lt_τ : ε' < τ := by
    have h1 : ε' ≤ τ_inv := by dsimp [τ_inv]; nlinarith [div_nonneg hC0 hη.le]
    exact h1.trans_lt hτ_inv_lt
  have hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ) :=
    mapsTo_tubularNhbd_of_projUniformApprox_lt hM.1 hM.2.1.isClosed hτ_lt.le hε'_lt_τ hs_approx
  have hs_C : ∀ y ∈ tubularNhbd M τ, ‖∇ f (s y)‖ ≤ C := fun y hy ↦ hC (s y) (hs_maps hy)
  let r_max : ℝ := max (Metric.infDist x₀ M) τ_inv
  have hr_max_lt : r_max < τ := max_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀) hτ_inv_lt
  obtain ⟨χ, B_V, hB_V0, hχ_range, hχ_one, hv_cont, hv_bd⟩ :=
    exists_cutoff_continuous_bounded_landingField hM.1 hM.2.1 hr_max_lt hs_cd hs_maps hL
      (le_max_left _ _)
  obtain ⟨x, hx0, hx_vcut⟩ :=
    exists_global_hasDerivAt_of_continuous_bounded hv_cont hB_V0 hv_bd x₀
  have hdist_le : ∀ t ≥ 0, Metric.infDist (x t) M ≤ r_max := fun t ht ↦ by
    have h1 := sublevel_invariance_of_sqDist_deriv hM hr hτ_lt hη hτ_inv_lt hs_approx hs_C
      (fun y ↦ (hχ_range y).1) hx_vcut (hx0 ▸ (mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀) ht
    rwa [hx0] at h1
  have hsub : ∀ t_start ≥ 0, ∀ t ≥ t_start,
      Metric.infDist (x t) M ≤ max (Metric.infDist (x t_start) M) τ_inv := fun t_start ht_s t ht ↦
    sublevel_invariance_of_sqDist_deriv hM hr hτ_lt hη hτ_inv_lt hs_approx hs_C
      (fun y ↦ (hχ_range y).1) hx_vcut ((hdist_le t_start ht_s).trans_lt hr_max_lt) ht
  have hx_ode : ∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd M τ := by
    intro t ht; have hd_cut := hx_vcut t
    rw [hχ_one (x t) (hdist_le t ht), one_smul] at hd_cut
    exact ⟨hd_cut, (mem_tubularNhbd_iff_infDist_lt hM.1).mpr ((hdist_le t ht).trans_lt hr_max_lt)⟩
  have hattract : ∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ := by
    intro δ hδ; let δ₂ : ℝ := δ / 2; have hδ₂ : 0 < δ₂ := half_pos hδ
    by_cases hex : ∃ t_start ≥ 0, Metric.infDist (x t_start) M ≤ τ_inv + δ₂
    · obtain ⟨t_start, ht_start, hle⟩ := hex; refine ⟨t_start, ht_start, fun t ht ↦ ?_⟩
      have h1 := hsub t_start ht_start t ht
      have hmax : max (Metric.infDist (x t_start) M) τ_inv ≤ τ_inv + δ₂ := max_le hle (by linarith)
      exact (h1.trans hmax).trans_lt (by dsimp [δ₂]; linarith)
    · push Not at hex; have hτ_inv0 : 0 ≤ τ_inv := by dsimp [τ_inv]; positivity
      let c : ℝ := η * (τ_inv + δ₂) * δ₂; have hc_pos : 0 < c := by positivity
      have hderiv_le : ∀ t ≥ 0,
          HasDerivAt (fun u ↦ sqDist M (x u) + c * u)
            (⟪x t - Metric.nearestPointProj M (x t), landingField s f η (x t)⟫ + c) t ∧
          ⟪x t - Metric.nearestPointProj M (x t), landingField s f η (x t)⟫ + c ≤ 0 := by
        intro t ht
        have hhd := (hasDerivAt_sqDist_comp hM.1 hM.2.1.isClosed hτ_lt.le (hx_ode t ht).2
          (hx_ode t ht).1).add ((hasDerivAt_id t).const_mul c)
        rw [mul_one] at hhd; refine ⟨hhd, ?_⟩
        rw [← gradient_sqDist hM.1 hM.2.1.isClosed hτ_lt.le (hx_ode t ht).2]
        have hlie := lieDerivative_sqDist_le hM hr hτ_lt.le hη.le f hs_approx hs_C (hx_ode t ht).2
        set r_t := Metric.infDist (x t) M; have hr_gt : τ_inv + δ₂ < r_t := hex t ht
        have hr_t0 : 0 ≤ r_t := Metric.infDist_nonneg
        have hsqrt_t : Real.sqrt (2 * sqDist M (x t)) = r_t := by
          rw [sqDist_def, show 2 * ((1 / 2 : ℝ) * r_t ^ 2) = r_t ^ 2 by ring, Real.sqrt_sq hr_t0]
        have hquad : -2 * η * sqDist M (x t) + ε' * (C + η) * Real.sqrt (2 * sqDist M (x t)) =
            -η * r_t * (r_t - τ_inv) := by
          rw [hsqrt_t, sqDist_def]; dsimp [τ_inv]; field_simp [hη.ne']; ring
        rw [hquad] at hlie
        have h1 : η * (τ_inv + δ₂) ≤ η * r_t := mul_le_mul_of_nonneg_left hr_gt.le hη.le
        have h2 : (η * (τ_inv + δ₂)) * δ₂ ≤ (η * r_t) * (r_t - τ_inv) :=
          mul_le_mul h1 (by linarith) hδ₂.le (mul_nonneg hη.le hr_t0)
        change η * (τ_inv + δ₂) * δ₂ ≤ η * r_t * (r_t - τ_inv) at h2; linarith
      let T_bad : ℝ := (sqDist M x₀ + 1) / c
      have hT_bad0 : 0 ≤ T_bad := div_nonneg (by linarith [sqDist_nonneg M x₀]) hc_pos.le
      have hant : AntitoneOn (fun u ↦ sqDist M (x u) + c * u) (Icc 0 T_bad) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T_bad)
          (fun u hu ↦ (hderiv_le u hu.1).1.continuousAt.continuousWithinAt)
          (fun u hu ↦ by rw [interior_Icc] at hu; exact (hderiv_le u hu.1.le).1.hasDerivWithinAt)
          (fun u hu ↦ by rw [interior_Icc] at hu; exact (hderiv_le u hu.1.le).2)
      have hle_0 := hant ⟨le_rfl, hT_bad0⟩ ⟨hT_bad0, le_rfl⟩ hT_bad0
      simp only [mul_zero, add_zero, hx0] at hle_0
      have hcT : c * T_bad = sqDist M x₀ + 1 := mul_div_cancel₀ _ hc_pos.ne'
      linarith [sqDist_nonneg M (x T_bad)]
  have hcl : ∃ xStar, MapClusterPt xStar atTop x :=
    ((isCompact_infDist_le_tube hM.1 hM.2.1 r_max).exists_mapClusterPt_of_frequently
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdist_le t ht).frequently).imp
      fun _ h ↦ h.2
  refine ⟨x, hx0, hx_ode, hdist_le, hattract, hcl, fun xStar hxStar_cl ↦ ?_⟩
  have hinf_le : Metric.infDist xStar M ≤ τ_inv := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; obtain ⟨T, _, hT⟩ := hattract δ hδ
    exact (isClosed_le (Metric.continuous_infDist_pt M) continuous_const).mem_of_mapClusterPt
      hxStar_cl ((eventually_ge_atTop T).mono fun t ht ↦ (hT t ht).le)
  exact ⟨hinf_le, (mem_tubularNhbd_iff_infDist_lt hM.1).mpr (hinf_le.trans_lt hτ_inv_lt)⟩

/-- Gradient identity for the gradient-field landing potential
$V(x) = f(s(x)) + \eta(\frac{1}{2}\|x\|^2 - g(x))$ when $s = \nabla g$ is $C^1$ on an open set. -/
theorem hasGradientAt_gradientLandingPotential {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (η : ℝ)
    (hs_cd : ContDiffOn ℝ 1 s U) (hg_diff : DifferentiableOn ℝ g U)
    (hs_grad : ∀ x ∈ U, s x = ∇ g x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hf_sx : DifferentiableAt ℝ f (s x)) :
    HasGradientAt (fun z ↦ f (s z) + η * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - g z))
      (landingNegField s f η x) x := by
  have hs_diff : DifferentiableAt ℝ s x :=
    (hs_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hsym : (fderiv ℝ s x : Euc (Fin d) →ₗ[ℝ] Euc (Fin d)).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Filter.Eventually.mono (hU.mem_nhds hx) fun z hz ↦ hg_diff.differentiableAt (hU.mem_nhds hz))
      (hs_diff.hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.mono (hU.mem_nhds hx) fun z hz ↦ (hs_grad z hz).symm))
  have hf_comp : HasGradientAt (fun z ↦ f (s z)) ((fderiv ℝ s x) (∇ f (s x))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hf_sx.hasGradientAt.hasFDerivAt.comp x hs_diff.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (hsym (∇ f (s x)) v).symm
  have hnorm : HasGradientAt (fun z : Euc (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x
  have hpen : HasGradientAt (fun z ↦ η * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - g z)) (η • (x - s x)) x := by
    have hg_grad := (hg_diff.differentiableAt (hU.mem_nhds hx)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hnorm hg_grad ⊢
    refine ((hnorm.sub hg_grad).const_smul η |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp only [smul_apply, sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
      real_inner_smul_left, smul_eq_mul, hs_grad x hx]
  rw [hasGradientAt_iff_hasFDerivAt] at hf_comp hpen ⊢
  refine ((hf_comp.add hpen).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v; simp only [add_apply, InnerProductSpace.toDual_apply_apply, landingNegField_def,
    inner_add_left]

private lemma riemannianGrad_le_of_landingNegField_eq_zero {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (Euc (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' η C L : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hη : 0 < η) (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hε' : 0 ≤ ε') (hτ_inv_lt : (C / η + 1) * ε' < τ)
    {s : Euc (Fin d) → Euc (Fin d)} (hs_approx : ProjUniformApprox M τ ε' s)
    (hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ))
    {f : Euc (Fin d) → ℝ}
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {xStar : Euc (Fin d)} (hinf_le : Metric.infDist xStar M ≤ (C / η + 1) * ε')
    (hG0 : landingNegField s f η xStar = 0) :
    ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
      (2 * (L + C + η) + 2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by
  let τ_inv : ℝ := (C / η + 1) * ε'
  let R_bound : ℝ :=
    (2 * (L + C + η) + 2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε'
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  let φ : ℝ → ℝ :=
    fun t ↦ 2 * (L + C + η) * ε' + 2 * ((t * invReach M) / (1 - t * invReach M)) * C
  have hτ_inv0 : 0 ≤ τ_inv := by dsimp [τ_inv]; positivity
  have hτ_mul_lt1 : τ * invReach M < 1 := mul_invReach_lt_one hτ_pos.le hτ_lt
  have hτ_inv_mul_lt1 : τ_inv * invReach M < 1 :=
    (mul_le_mul_of_nonneg_right hτ_inv_lt.le (invReach_nonneg M)).trans_lt hτ_mul_lt1
  have hφ_cont : ContinuousAt φ τ_inv :=
    ContinuousAt.add continuousAt_const (ContinuousAt.mul
      (continuousAt_const.mul (ContinuousAt.div (continuousAt_id.mul continuousAt_const)
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by linarith)))
      continuousAt_const)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hφ_cont γ hγ
  let t_tilde : ℝ := τ_inv + min (δ₁ / 2) ((τ - τ_inv) / 2)
  have ht_step_pos : 0 < min (δ₁ / 2) ((τ - τ_inv) / 2) :=
    lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr hτ_inv_lt))
  have ht_tilde_le_τ : t_tilde ≤ τ := by
    have : min (δ₁ / 2) ((τ - τ_inv) / 2) ≤ (τ - τ_inv) / 2 := min_le_right _ _
    dsimp [t_tilde]; linarith
  have hacc := accumulationPoint_riemannianGrad_le hM hr hτ_pos hτ_lt hε' hη.le le_rfl hL0 hC0
    (by dsimp [t_tilde]; linarith) ht_tilde_le_τ hs_approx hs_maps hC hL
    ((mem_tubularNhbd_iff_infDist_lt hM.1).mpr (hinf_le.trans_lt (by dsimp [t_tilde]; linarith)))
    (by rw [hG0, norm_zero])
  have hφ_near : φ t_tilde ≤ φ τ_inv + γ := by
    have hdist_t : dist t_tilde τ_inv < δ₁ := by
      rw [Real.dist_eq, show t_tilde - τ_inv = min (δ₁ / 2) ((τ - τ_inv) / 2) by
        dsimp [t_tilde]; ring, abs_of_nonneg ht_step_pos.le]
      linarith [min_le_left (δ₁ / 2) ((τ - τ_inv) / 2)]
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hδ₁ hdist_t)).2]
  have hφ_le_R : φ τ_inv ≤ R_bound := by
    have hdiv_le : (τ_inv * invReach M) / (1 - τ_inv * invReach M) ≤
        (τ_inv * invReach M) / (1 - τ * invReach M) :=
      div_le_div_of_nonneg_left (mul_nonneg hτ_inv0 (invReach_nonneg M)) (sub_pos.mpr hτ_mul_lt1)
        (by nlinarith [invReach_nonneg M, hτ_inv_lt])
    dsimp [φ, R_bound, τ_inv] at hdiv_le ⊢
    have halg : 2 * (L + C + η) * ε' +
        2 * (((C / η + 1) * ε' * invReach M) / (1 - τ * invReach M)) * C =
        (2 * (L + C + η) +
          2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by ring
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv_le (show (0 : ℝ) ≤ 2 by norm_num)) hC0]
  change ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤ R_bound + γ
  change ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤ φ t_tilde + 0 at hacc; linarith

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`, gradient-field case): when $s = \nabla g$ is
$C^1$ on $\mathcal{T}(\tau)$ and satisfies `ProjUniformApprox M τ ε' s` with
$(C/\eta + 1)\epsilon' < \tau$, the Lyapunov potential $V(x) = f(s(x)) +
\eta(\frac{1}{2}\|x\|^2 - g(x))$ decreases monotonically along trajectories with
$\frac{d}{dt} V(x(t)) = -\|G_s^\eta(x(t))\|^2$, every accumulation point $x_*$ satisfies
$\mathrm{dist}_{\mathcal{M}}(x_*) \le (C/\eta + 1)\epsilon'$ and $G_s^\eta(x_*) = 0$, and
$\|\mathrm{grad}_{\mathcal{M}} f(\pi(x_*))\| \le
\bigl(2(L + C + \eta) + \frac{2(1 +
  C/\eta)/\tau_{\mathcal{M}}}{1 - \tau/\tau_{\mathcal{M}}} C\bigr)\epsilon'$. -/
theorem flowSigmaPositive_gradientField {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {τ ε' η C L : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hη : 0 < η) (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hε' : 0 ≤ ε') (hτ_inv_lt : (C / η + 1) * ε' < τ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_cd : ContDiffOn ℝ 1 s (tubularNhbd M τ)) (hs_approx : ProjUniformApprox M τ ε' s)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hg_diff : DifferentiableOn ℝ g (tubularNhbd M τ))
    (hs_grad : ∀ x ∈ tubularNhbd M τ, s x = ∇ g x)
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    let τ_inv := (C / η + 1) * ε'
    let V : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ f (s z) + η * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - g z)
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd M τ) ∧
      (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
      (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
      (∀ t ≥ 0, HasDerivAt (V ∘ x) (-‖landingNegField s f η (x t)‖ ^ 2) t) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      ∀ xStar, MapClusterPt xStar atTop x →
        Metric.infDist xStar M ≤ τ_inv ∧
        xStar ∈ tubularNhbd M τ ∧
        landingNegField s f η xStar = 0 ∧
        ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
          (2 * (L + C + η) +
            2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by
  intro τ_inv V
  obtain ⟨x, hx0, hx_ode, hdist_le, hattract, hcl, hcl_loc⟩ :=
    flowSigmaPositive_distance_invariance hM hr hτ_lt hη hC0 hε' hτ_inv_lt hs_cd hs_approx hC hL hx₀
  have hε'_lt_τ : ε' < τ := by
    have h1 : ε' ≤ τ_inv := by dsimp [τ_inv]; nlinarith [div_nonneg hC0 hη.le]
    exact h1.trans_lt hτ_inv_lt
  have hs_maps : MapsTo s (tubularNhbd M τ) (tubularNhbd M τ) :=
    mapsTo_tubularNhbd_of_projUniformApprox_lt hM.1 hM.2.1.isClosed hτ_lt.le hε'_lt_τ hs_approx
  have hds_cont : ContinuousOn (fderiv ℝ s) (tubularNhbd M τ) :=
    continuousOn_fderiv_of_contDiffOn one_ne_zero (isOpen_tubularNhbd M τ) hs_cd
  have hV_deriv : ∀ t ≥ 0, HasDerivAt (V ∘ x) (-‖landingNegField s f η (x t)‖ ^ 2) t := by
    intro t ht; have hxt_U := (hx_ode t ht).2
    have hf_sx : DifferentiableAt ℝ f (s (x t)) :=
      hf_diff.differentiableAt ((isOpen_tubularNhbd M τ).mem_nhds (hs_maps hxt_U))
    refine ((hasGradientAt_gradientLandingPotential (isOpen_tubularNhbd M τ) η hs_cd hg_diff
      hs_grad hxt_U hf_sx).hasFDerivAt.comp_hasDerivAt t (hx_ode t ht).1).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, landingField_eq_neg_landingNegField,
      inner_neg_right, real_inner_self_eq_norm_sq]
  let K₀ : Set (Euc (Fin d)) := {y | Metric.infDist y M ≤ max (Metric.infDist x₀ M) τ_inv}
  have hK₀_comp : IsCompact K₀ := isCompact_infDist_le_tube hM.1 hM.2.1 _
  have hK₀_sub : K₀ ⊆ tubularNhbd M τ := fun y hy ↦
    (mem_tubularNhbd_iff_infDist_lt hM.1).mpr
      ((show Metric.infDist y M ≤ max (Metric.infDist x₀ M) τ_inv from hy).trans_lt
        (max_lt ((mem_tubularNhbd_iff_infDist_lt hM.1).mp hx₀) hτ_inv_lt))
  have hV_cont : ContinuousOn V (tubularNhbd M τ) :=
    (hf_diff.continuousOn.comp hs_cd.continuousOn hs_maps).add
      (continuousOn_const.mul
        ((continuousOn_const.mul (continuous_norm.pow 2).continuousOn).sub hg_diff.continuousOn))
  obtain ⟨z_min, _, hz_min⟩ :=
    hK₀_comp.exists_isMinOn ⟨x₀, show Metric.infDist x₀ M ≤ _ from le_max_left _ _⟩
      (hV_cont.mono hK₀_sub)
  let u : ℝ → ℝ := fun t ↦ ‖landingNegField s f η (x t)‖ ^ 2
  have hg_ant : AntitoneOn (V ∘ x) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; exact (hV_deriv t (le_of_lt ht)).hasDerivWithinAt)
      (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))
  have hg_lim := TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hg_ant
    ⟨V z_min, by rintro _ ⟨t, ht, rfl⟩; exact hz_min (hdist_le t ht)⟩
  have hu_int : IntegrableOn u (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [u] using (integrableOn_Ioi_deriv_of_nonpos (a := 0) (g := V ∘ x) (g' := fun t ↦ -u t)
      (hV_deriv 0 le_rfl).continuousAt.continuousWithinAt
      (fun t (ht : 0 < t) ↦ hV_deriv t ht.le)
      (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _)) hg_lim).neg
  have hgrad_cont : ContinuousOn (∇ f) (tubularNhbd M τ) :=
    (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun y hy z hz ↦ by
      rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm]; exact hL y hy z hz).continuousOn
  have hG_cont : ContinuousOn (landingNegField s f η) (tubularNhbd M τ) :=
    (hds_cont.clm_apply (hgrad_cont.comp hs_cd.continuousOn hs_maps)).add
      ((continuousOn_id.sub hs_cd.continuousOn).const_smul η)
  obtain ⟨z_max, _, hz_max⟩ :=
    hK₀_comp.exists_isMaxOn ⟨x₀, show Metric.infDist x₀ M ≤ _ from le_max_left _ _⟩
      ((hG_cont.mono hK₀_sub).norm)
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hu_int
      ((hK₀_comp.uniformContinuousOn_of_continuous ((hG_cont.mono hK₀_sub).norm.pow 2)).comp
        ((convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (C := ‖landingNegField s f η z_max‖₊) (fun t ht ↦ (hx_ode t ht).1.hasDerivWithinAt)
          (fun t ht ↦ by
            have hnorm_eq : ‖landingField s f η (x t)‖ = ‖landingNegField s f η (x t)‖ := by
              rw [landingField_eq_neg_landingNegField, norm_neg]
            change ‖landingField s f η (x t)‖ ≤ ‖landingNegField s f η z_max‖
            rw [hnorm_eq]; exact hz_max (hdist_le t ht))).uniformContinuousOn
        (fun t ht ↦ hdist_le t ht))
  refine ⟨x, hx0, hx_ode, hdist_le, hattract, hV_deriv, hcl, fun xStar hxStar_cl ↦ ?_⟩
  obtain ⟨hinf_le, hxStar_U⟩ := hcl_loc xStar hxStar_cl
  have hu_xStar : ‖landingNegField s f η xStar‖ ^ 2 = 0 :=
    eq_of_mapClusterPt_of_tendsto' (X := Euc (Fin d)) (Y := ℝ) hxStar_cl
      ((hG_cont.norm.pow 2).continuousAt ((isOpen_tubularNhbd M τ).mem_nhds hxStar_U)) hu_tend
  have hG0 : landingNegField s f η xStar = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu_xStar)
  exact ⟨hinf_le, hxStar_U, hG0, riemannianGrad_le_of_landingNegField_eq_zero hM hr hτ_pos hτ_lt
    hη hC0 hL0 hε' hτ_inv_lt hs_approx hs_maps hC hL hinf_le hG0⟩

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`) instantiated at the exact Tweedie score
$s = \pi_\sigma$ ($\sigma > 0$), where $V(x) =
  F_\sigma^\eta(x)$ is `regularizedObjective μ σ f η`. -/
theorem flowSigmaPositive_tweedie {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 2 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {σ τ ε' η C L : ℝ} (hσ : 0 < σ) (hτ_pos : 0 < τ)
    (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M)
    (hη : 0 < η) (hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hε' : 0 ≤ ε') (hτ_inv_lt : (C / η + 1) * ε' < τ)
    (hs_approx : ProjUniformApprox M τ ε' (tweedieScore μ σ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
    (hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
    (hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ tubularNhbd M τ) :
    let τ_inv := (C / η + 1) * ε'
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = x₀ ∧
      (∀ t ≥ 0,
        HasDerivAt x (landingField (tweedieScore μ σ) f η (x t)) t ∧
        x t ∈ tubularNhbd M τ) ∧
      (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
      (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
      (∀ t ≥ 0,
        HasDerivAt (regularizedObjective μ σ f η ∘ x)
          (-‖landingNegField (tweedieScore μ σ) f η (x t)‖ ^ 2) t) ∧
      (∃ xStar, MapClusterPt xStar atTop x) ∧
      ∀ xStar, MapClusterPt xStar atTop x →
        Metric.infDist xStar M ≤ τ_inv ∧
        xStar ∈ tubularNhbd M τ ∧
        landingNegField (tweedieScore μ σ) f η xStar = 0 ∧
        ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
          (2 * (L + C + η) +
            2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by
  let g : Euc (Fin d) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + σ ^ 2 * Real.log (blurredDensity μ σ z)
  have htw_cd1 : ContDiff ℝ 1 (tweedieScore μ σ) :=
    contDiff_one_iff_fderiv.mpr
      ⟨fun z ↦ (hasFDerivAt_tweedieScore (μ := μ) hσ z).differentiableAt,
        (funext fun z ↦ fderiv_tweedieScore_eq_scoreProjector (μ := μ) hσ z) ▸
          (contDiff_scoreProjector (μ := μ) hσ).continuous⟩
  have hV_eq : (fun z ↦ f (tweedieScore μ σ z) + η * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - g z)) =
      regularizedObjective μ σ f η := funext fun z ↦ by
    rw [regularizedObjective_def, smoothedSqDist_def]; dsimp [g]; ring
  obtain ⟨x, hx0, hx_ode, hdist, hattr, hV_d, hcl, hcl_prop⟩ :=
    flowSigmaPositive_gradientField hM hr hτ_pos hτ_lt hη hC0 hL0 hε' hτ_inv_lt htw_cd1.contDiffOn
      hs_approx hf_diff
      (fun z _ ↦ (hasGradientAt_half_norm_sq_add_log_blurredDensity (μ := μ) hσ z
        ).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (tweedieScore_eq_posteriorMean (μ := μ) hσ z).trans
        (hasGradientAt_half_norm_sq_add_log_blurredDensity (μ := μ) hσ z).gradient.symm)
      hC hL hx₀
  exact ⟨x, hx0, hx_ode, hdist, hattr, fun t ht ↦ hV_eq ▸ hV_d t ht, hcl, hcl_prop⟩

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`, direct `ScoreUniformApprox` distance
invariance): for a compact $C^3$ submanifold $\mathcal{M}$ with strictly positive $C^3$ manifold
density $\rho$ and $\tau \in (0, \tau_{\mathcal{M}})$, there exist $K > 0$ and $\bar{\sigma} > 0$
such that for any $\epsilon \ge 0$, $\sigma \in (0, \bar{\sigma})$, and $C^1$ vector field $s$
satisfying `ScoreUniformApprox μ σ M τ ε s` with $(C/\eta + 1)\epsilon' < \tau$
($\epsilon' := \epsilon + K\sigma\lvert\log\sigma\rvert^3$), the denoising landing flow starting in
$\mathcal{T}(\tau)$ exists globally for $t \ge 0$, remains in $\mathcal{T}(\tau)$, is attracted to
$\{y \mid \mathrm{dist}_{\mathcal{M}}(y) \le (C/\eta + 1)\epsilon'\}$, and has all forward
accumulation points inside $\{y \mid \mathrm{dist}_{\mathcal{M}}(y) \le (C/\eta + 1)\epsilon'\}$. -/
theorem flowSigmaPositive_scoreUniformApprox_distance_invariance {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0,
      ∀ {ε σ η C L : ℝ}
        (_hε : 0 ≤ ε) (_hσ : σ ∈ Set.Ioo 0 σBar) (_hη : 0 < η) (_hC0 : 0 ≤ C) (_hL0 : 0 ≤ L)
        (_hτ_inv_lt : (C / η + 1) * (ε + K * (σ * |Real.log σ| ^ 3)) < τ)
        {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (_hs_cd : ContDiffOn ℝ 1 s (tubularNhbd M τ))
        (_hs_approx : ScoreUniformApprox μ σ M τ ε s)
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
        (_hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_hx₀ : x₀ ∈ tubularNhbd M τ),
        let ε' := ε + K * (σ * |Real.log σ| ^ 3)
        let τ_inv := (C / η + 1) * ε'
        ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd M τ) ∧
          (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
          (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          ∀ xStar, MapClusterPt xStar atTop x →
            Metric.infDist xStar M ≤ τ_inv ∧ xStar ∈ tubularNhbd M τ := by
  obtain ⟨K, hK, σBar, hσBar, hthm1⟩ := uniformScoreProjectionJacobian_tweedie hM.1 hM.2.1
    (Manifold.isEmbeddedSubmanifold_mono_regularity (by exact_mod_cast hr) hM.2.2.1)
    hμ hρ_pos hτ_pos hτ_lt
  refine ⟨K, hK, σBar, hσBar, ?_⟩
  intro ε σ η C L hε hσ hη hC0 hL0 hτ_inv_lt s hs_cd hs_approx f hC hL x₀ hx₀
  have hε' : 0 ≤ ε + K * (σ * |Real.log σ| ^ 3) :=
    add_nonneg hε (mul_nonneg hK.le (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)))
  exact flowSigmaPositive_distance_invariance hM (by omega) hτ_lt hη hC0 hε' hτ_inv_lt hs_cd
    (projUniformApprox_of_scoreUniformApprox hσ.1 hs_approx (hthm1 σ hσ)) hC hL hx₀

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`, direct `ScoreUniformApprox` gradient-field
form): under the hypotheses of `flowSigmaPositive_scoreUniformApprox_distance_invariance`, when
moreover $s = \nabla g$ on $\mathcal{T}(\tau)$ for a differentiable potential $g$ and $f$ is
differentiable on $\mathcal{T}(\tau)$, the Lyapunov potential decreases monotonically along
trajectories and every forward accumulation point $x_*$ satisfies the repaired Riemannian gradient
bound of Theorem 3 with $\epsilon' = \epsilon + K\sigma\lvert\log\sigma\rvert^3$. -/
theorem flowSigmaPositive_scoreUniformApprox_gradientField {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0,
      ∀ {ε σ η C L : ℝ}
        (_hε : 0 ≤ ε) (_hσ : σ ∈ Set.Ioo 0 σBar) (_hη : 0 < η) (_hC0 : 0 ≤ C) (_hL0 : 0 ≤ L)
        (_hτ_inv_lt : (C / η + 1) * (ε + K * (σ * |Real.log σ| ^ 3)) < τ)
        {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        (_hs_cd : ContDiffOn ℝ 1 s (tubularNhbd M τ))
        (_hs_approx : ScoreUniformApprox μ σ M τ ε s)
        {f g : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
        (_hg_diff : DifferentiableOn ℝ g (tubularNhbd M τ))
        (_hs_grad : ∀ x ∈ tubularNhbd M τ, s x = ∇ g x)
        (_hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
        (_hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_hx₀ : x₀ ∈ tubularNhbd M τ),
        let ε' := ε + K * (σ * |Real.log σ| ^ 3)
        let τ_inv := (C / η + 1) * ε'
        let V : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun z ↦ f (s z) + η * ((1 / 2 : ℝ) * ‖z‖ ^ 2 - g z)
        ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧
          (∀ t ≥ 0, HasDerivAt x (landingField s f η (x t)) t ∧ x t ∈ tubularNhbd M τ) ∧
          (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
          (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
          (∀ t ≥ 0, HasDerivAt (V ∘ x) (-‖landingNegField s f η (x t)‖ ^ 2) t) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          ∀ xStar, MapClusterPt xStar atTop x →
            Metric.infDist xStar M ≤ τ_inv ∧
            xStar ∈ tubularNhbd M τ ∧
            landingNegField s f η xStar = 0 ∧
            ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
              (2 * (L + C + η) +
                2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by
  obtain ⟨K, hK, σBar, hσBar, hthm1⟩ := uniformScoreProjectionJacobian_tweedie hM.1 hM.2.1
    (Manifold.isEmbeddedSubmanifold_mono_regularity (by exact_mod_cast hr) hM.2.2.1)
    hμ hρ_pos hτ_pos hτ_lt
  refine ⟨K, hK, σBar, hσBar, ?_⟩
  intro ε σ η C L hε hσ hη hC0 hL0 hτ_inv_lt s hs_cd hs_approx f g hf_diff hg_diff hs_grad
    hC hL x₀ hx₀
  have hε' : 0 ≤ ε + K * (σ * |Real.log σ| ^ 3) :=
    add_nonneg hε (mul_nonneg hK.le (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)))
  exact flowSigmaPositive_gradientField hM (by omega) hτ_pos hτ_lt hη hC0 hL0 hε' hτ_inv_lt
    hs_cd (projUniformApprox_of_scoreUniformApprox hσ.1 hs_approx (hthm1 σ hσ))
    hf_diff hg_diff hs_grad hC hL hx₀

/-- Section 4 Theorem 3 (`thm:flowSigmaPositive`, direct Theorem 1 instantiation at exact Tweedie
score $s = \pi_\sigma$): for $\sigma \in (0, \bar{\sigma})$ with
$(C/\eta + 1)(K\sigma\lvert\log\sigma\rvert^3) < \tau$, trajectories of eq. (9) satisfy the full
Lyapunov convergence and Riemannian gradient estimate with potential `regularizedObjective μ σ f η`.
-/
theorem flowSigmaPositive_scoreUniformApprox_tweedie {d k r : ℕ} {τ₀ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ₀ M_bound M) (hr : 3 ≤ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0,
      ∀ {σ η C L : ℝ}
        (_hσ : σ ∈ Set.Ioo 0 σBar) (_hη : 0 < η) (_hC0 : 0 ≤ C) (_hL0 : 0 ≤ L)
        (_hτ_inv_lt : (C / η + 1) * (K * (σ * |Real.log σ| ^ 3)) < τ)
        {f : EuclideanSpace ℝ (Fin d) → ℝ}
        (_hf_diff : DifferentiableOn ℝ f (tubularNhbd M τ))
        (_hC : ∀ y ∈ tubularNhbd M τ, ‖∇ f y‖ ≤ C)
        (_hL : ∀ x ∈ tubularNhbd M τ, ∀ y ∈ tubularNhbd M τ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_hx₀ : x₀ ∈ tubularNhbd M τ),
        let ε' := K * (σ * |Real.log σ| ^ 3)
        let τ_inv := (C / η + 1) * ε'
        ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
          x 0 = x₀ ∧
          (∀ t ≥ 0,
            HasDerivAt x (landingField (tweedieScore μ σ) f η (x t)) t ∧
            x t ∈ tubularNhbd M τ) ∧
          (∀ t ≥ 0, Metric.infDist (x t) M ≤ max (Metric.infDist x₀ M) τ_inv) ∧
          (∀ δ > 0, ∃ T ≥ 0, ∀ t ≥ T, Metric.infDist (x t) M < τ_inv + δ) ∧
          (∀ t ≥ 0,
            HasDerivAt (regularizedObjective μ σ f η ∘ x)
              (-‖landingNegField (tweedieScore μ σ) f η (x t)‖ ^ 2) t) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          ∀ xStar, MapClusterPt xStar atTop x →
            Metric.infDist xStar M ≤ τ_inv ∧
            xStar ∈ tubularNhbd M τ ∧
            landingNegField (tweedieScore μ σ) f η xStar = 0 ∧
            ‖riemannianGrad M f (Metric.nearestPointProj M xStar)‖ ≤
              (2 * (L + C + η) +
                2 * ((1 + C / η) * invReach M) / (1 - τ * invReach M) * C) * ε' := by
  obtain ⟨K, hK, σBar, hσBar, hthm1⟩ := uniformScoreProjectionJacobian_tweedie hM.1 hM.2.1
    (Manifold.isEmbeddedSubmanifold_mono_regularity (by exact_mod_cast hr) hM.2.2.1)
    hμ hρ_pos hτ_pos hτ_lt
  refine ⟨K, hK, σBar, hσBar, ?_⟩
  intro σ η C L hσ hη hC0 hL0 hτ_inv_lt f hf_diff hC hL x₀ hx₀
  have hε' : 0 ≤ K * (σ * |Real.log σ| ^ 3) :=
    mul_nonneg hK.le (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
  exact flowSigmaPositive_tweedie hM (by omega) hσ.1 hτ_pos hτ_lt hη hC0 hL0 hε' hτ_inv_lt
    (hthm1 σ hσ) hf_diff hC hL hx₀

end

end Papers.arxiv_2509_23357
