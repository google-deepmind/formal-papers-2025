module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2509_13493.Innovations

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Probability.StochasticApproximation.AttractorTrap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Stochastic Approximation Convergence and Hurwitz Affine ODE Tracking

This module proves the almost-sure convergence theorem for bounded Robbins–Monro stochastic
approximation recursions driven by smooth or continuously differentiable vector fields on
`EuclideanSpace ℝ V` admitting a forward-complete ODE semiflow and a globally asymptotically
stable equilibrium, together with its vanishing-perturbation extension and its specialization to
Hurwitz-stable affine drift fields `x ↦ K x + c` (including random limiting drift vectors `c(ω)`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.benaim_perturbed_deterministic_tendsto`: deterministic pathwise
  convergence to `xStar` for bounded Robbins–Monro recursions under Kushner–Clark noise and
  vanishing drift perturbations around a `C¹` globally asymptotically stable ODE vector field.
- `Papers.arxiv_2509_13493.benaim_perturbed_ae_tendsto`: almost-sure convergence for bounded
  martingale-difference stochastic approximation with vanishing drift perturbations `b_n → 0`.
- `Papers.arxiv_2509_13493.benaim_ae_tendsto`: almost-sure convergence for smooth vector fields
  with deterministic initial condition `X_0 = x_0` and bounded iterates and innovations.
- `Papers.arxiv_2509_13493.affineVecField`,
  `Papers.arxiv_2509_13493.isGloballyAsymptoticallyStableIn_affineVecField`: the affine drift
  field `x ↦ K x + c` on `EuclideanSpace ℝ V` and its smoothness, forward completeness, and global
  asymptotic stability at `-(K⁻¹ *ᵥ c)` when `K.IsHurwitzStable`.
- `Papers.arxiv_2509_13493.hurwitz_affine_deterministic_tendsto`,
  `Papers.arxiv_2509_13493.hurwitz_affine_sa_ae_tendsto`,
  `Papers.arxiv_2509_13493.hurwitz_affine_reinforced_ae_tendsto`: deterministic and almost-sure
  convergence to `-(K⁻¹ *ᵥ cLim)` for Hurwitz affine stochastic approximation with random limiting
  drift `cLim : Ω → V → ℝ`.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Theorem `\label{benaim}` at
  lines 270–284, affine ODE application at lines 311–316, and vanishing-perturbation stochastic
  approximation argument in the proof of Theorem `\label{forcing}` at lines 404–411).

## Formalization Notes

None in this module.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Radial Retraction Cutoff and Semiflow Continuity for `C¹` Vector Fields -/

section CutoffSemiflow

variable {V : Type*} [Fintype V]

private noncomputable def radialRetract (M : ℝ) (z : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  if ‖z‖ ≤ M then z else (M / ‖z‖) • z

private lemma radialRetract_of_norm_le {M : ℝ} {z : EuclideanSpace ℝ V} (hz : ‖z‖ ≤ M) :
    radialRetract M z = z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

private lemma radialRetract_mem_closedBall {M : ℝ} (hM : 0 < M) (z : EuclideanSpace ℝ V) :
    radialRetract M z ∈ Metric.closedBall (0 : EuclideanSpace ℝ V) M := by
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only [radialRetract]
  split_ifs with hz
  · exact hz
  · have hpos : 0 < ‖z‖ := hM.trans (not_le.mp hz)
    rw [norm_smul, Real.norm_of_nonneg (div_pos hM hpos).le, div_mul_cancel₀ M hpos.ne']

private lemma norm_radialRetract_sub_le {M : ℝ} (hM : 0 < M) (x y : EuclideanSpace ℝ V) :
    ‖radialRetract M x - radialRetract M y‖ ≤ 2 * ‖x - y‖ := by
  have hmixed : ∀ u w : EuclideanSpace ℝ V, ‖u‖ ≤ M → ¬ ‖w‖ ≤ M →
      ‖u - (M / ‖w‖) • w‖ ≤ 2 * ‖u - w‖ := by
    intro u w hu hw
    have hw_gt : M < ‖w‖ := not_le.mp hw
    have hw_pos : 0 < ‖w‖ := hM.trans hw_gt
    have hsplit : u - (M / ‖w‖) • w = (u - w) + ((‖w‖ - M) / ‖w‖) • w := by
      rw [sub_div, div_self hw_pos.ne', sub_smul, one_smul]; abel
    have hrem : ‖((‖w‖ - M) / ‖w‖) • w‖ = ‖w‖ - M := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hw_gt.le) hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    calc ‖u - (M / ‖w‖) • w‖ ≤ ‖u - w‖ + ‖((‖w‖ - M) / ‖w‖) • w‖ := hsplit ▸ norm_add_le _ _
      _ = ‖u - w‖ + (‖w‖ - M) := by rw [hrem]
      _ ≤ 2 * ‖u - w‖ := by linarith [norm_sub_norm_le w u, norm_sub_rev w u]
  dsimp only [radialRetract]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact hmixed x y hx hy
  · rw [norm_sub_rev, norm_sub_rev x y]; exact hmixed y x hy hx
  · have hx_gt : M < ‖x‖ := not_le.mp hx
    have hy_gt : M < ‖y‖ := not_le.mp hy
    have hx_pos : 0 < ‖x‖ := hM.trans hx_gt
    have hy_pos : 0 < ‖y‖ := hM.trans hy_gt
    have hsplit : (M / ‖x‖) • x - (M / ‖y‖) • y =
        (M / ‖x‖) • (x - y) + (M / ‖x‖ - M / ‖y‖) • y := by rw [smul_sub, sub_smul]; abel
    have h1 : ‖(M / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hM hx_pos).le]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx_gt.le)
    have h2 : ‖(M / ‖x‖ - M / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      have hfrac : M / ‖x‖ - M / ‖y‖ = (M / ‖x‖) * ((‖y‖ - ‖x‖) / ‖y‖) := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hfrac, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hM hx_pos),
        abs_div, abs_of_pos hy_pos, mul_assoc, div_mul_cancel₀ _ hy_pos.ne']
      have habs : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := abs_sub_comm ‖y‖ ‖x‖ ▸ abs_norm_sub_norm_le x y
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hx_pos).mpr hx_gt.le)).trans habs
    calc ‖(M / ‖x‖) • x - (M / ‖y‖) • y‖
      ≤ ‖(M / ‖x‖) • (x - y)‖ + ‖(M / ‖x‖ - M / ‖y‖) • y‖ := hsplit ▸ norm_add_le _ _
      _ ≤ 2 * ‖x - y‖ := by linarith

private lemma lipschitzWith_radialRetract {M : ℝ} (hM : 0 < M) :
    LipschitzWith 2 (radialRetract (V := V) M) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using norm_radialRetract_sub_le hM x y

private lemma exists_lipschitzWith_comp_radialRetract
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z ↦ F (radialRetract M z)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ V) M).bddAbove_image
    (hF.continuous_fderiv one_ne_zero).nnNorm.continuousOn
  have hlip_ball : LipschitzOnWith C F (Metric.closedBall 0 M) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x _ ↦ (hF.differentiable one_ne_zero) x)
      (fun x hx ↦ hC ⟨x, hx, rfl⟩) (convex_closedBall 0 M)
  refine ⟨C * 2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have h1 := hlip_ball.dist_le_mul _ (radialRetract_mem_closedBall hM x)
    _ (radialRetract_mem_closedBall hM y)
  have h2 := (lipschitzWith_radialRetract hM).dist_le_mul x y
  push_cast at h2 ⊢; nlinarith [C.coe_nonneg]

private noncomputable def forwardSemiflow (F : EuclideanSpace ℝ V → EuclideanSpace ℝ V)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    (t : ℝ) (y : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  if 0 ≤ t then (hflow y).choose t else y

private lemma isGlobalForwardODESol_forwardSemiflow {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    (y : EuclideanSpace ℝ V) :
    ODE.IsGlobalForwardODESol F Set.univ y (fun u ↦ forwardSemiflow F hflow u y) :=
  (hflow y).choose_spec.congr fun _ hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h

private lemma forwardSemiflow_zero {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    (y : EuclideanSpace ℝ V) : forwardSemiflow F hflow 0 y = y :=
  (isGlobalForwardODESol_forwardSemiflow hflow y).apply_zero

private lemma isGlobalForwardODESol_forwardSemiflow_self
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    (y : EuclideanSpace ℝ V) :
    ODE.IsGlobalForwardODESol F Set.univ (forwardSemiflow F hflow 0 y)
      (fun u ↦ forwardSemiflow F hflow u y) := by
  rw [forwardSemiflow_zero]; exact isGlobalForwardODESol_forwardSemiflow hflow y

private lemma forwardSemiflow_add {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (y : EuclideanSpace ℝ V) :
    forwardSemiflow F hflow (t + s) y =
      forwardSemiflow F hflow t (forwardSemiflow F hflow s y) :=
  ODE.eqOn_Ici_of_locallyLipschitzOn hF.locallyLipschitz.locallyLipschitzOn
    ((isGlobalForwardODESol_forwardSemiflow hflow y).shift hs)
    (isGlobalForwardODESol_forwardSemiflow hflow (forwardSemiflow F hflow s y)) ht

private lemma forwardSemiflow_eq_globalSolution_of_norm_semiflow_le
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {M : ℝ} {K : ℝ≥0} (hlip : LipschitzWith K (fun z ↦ F (radialRetract M z)))
    {T : ℝ} (hT : 0 ≤ T) {y : EuclideanSpace ℝ V}
    (hbdd : ∀ u ∈ Set.Icc 0 T, ‖forwardSemiflow F hflow u y‖ ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    forwardSemiflow F hflow u y =
      ODE.globalSolution (fun z ↦ F (radialRetract M z)) hlip y u := by
  let FM := fun z ↦ F (radialRetract M z)
  have hsol_F := (isGlobalForwardODESol_forwardSemiflow hflow y).restrict_Icc hT
  have hsol_S : ODE.IsLocalForwardODESol FM Set.univ y T (fun s ↦ forwardSemiflow F hflow s y) :=
    ⟨hT, hsol_F.apply_zero, fun _ _ ↦ trivial, fun s hs ↦ by
      dsimp only [FM]; rw [radialRetract_of_norm_le (hbdd s hs)]
      exact hsol_F.hasDerivWithinAt hs⟩
  have hsol_G : ODE.IsLocalForwardODESol FM Set.univ y T (ODE.globalSolution FM hlip y) :=
    ⟨hT, ODE.globalSolution_zero FM hlip y, fun _ _ ↦ trivial, fun s _ ↦
      (ODE.hasDerivAt_globalSolution FM hlip y s).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn hlip.locallyLipschitz.locallyLipschitzOn
    hsol_S hsol_G hu

private lemma forwardSemiflow_eq_globalSolution_of_norm_globalSolution_le
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {M : ℝ} {K : ℝ≥0} (hlip : LipschitzWith K (fun z ↦ F (radialRetract M z)))
    {T : ℝ} (hT : 0 ≤ T) {y : EuclideanSpace ℝ V}
    (hbdd : ∀ u ∈ Set.Icc 0 T,
      ‖ODE.globalSolution (fun z ↦ F (radialRetract M z)) hlip y u‖ ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    forwardSemiflow F hflow u y =
      ODE.globalSolution (fun z ↦ F (radialRetract M z)) hlip y u := by
  let FM := fun z ↦ F (radialRetract M z)
  have hsol_G : ODE.IsLocalForwardODESol F Set.univ y T (ODE.globalSolution FM hlip y) :=
    ⟨hT, ODE.globalSolution_zero FM hlip y, fun _ _ ↦ trivial, fun s hs ↦ by
      have heq : F (ODE.globalSolution FM hlip y s) = FM (ODE.globalSolution FM hlip y s) := by
        dsimp only [FM]; rw [radialRetract_of_norm_le (hbdd s hs)]
      rw [heq]; exact (ODE.hasDerivAt_globalSolution FM hlip y s).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn hF.locallyLipschitz.locallyLipschitzOn
    ((isGlobalForwardODESol_forwardSemiflow hflow y).restrict_Icc hT) hsol_G hu

private lemma continuousOn_uncurry_forwardSemiflow
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ) :
    ContinuousOn (Function.uncurry (forwardSemiflow F hflow))
      (Set.Ici 0 ×ˢ (Set.univ : Set (EuclideanSpace ℝ V))) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, -⟩
  let T : ℝ := t₀ + 1
  have hT_pos : 0 < T := by dsimp only [T]; linarith [show 0 ≤ t₀ from ht₀]
  have ht₀_lt : t₀ ∈ Set.Iio T := Set.mem_Iio.mpr (by dsimp only [T]; linarith)
  have hcont_y₀ : ContinuousOn (fun u ↦ forwardSemiflow F hflow u y₀) (Set.Icc 0 T) :=
    ((isGlobalForwardODESol_forwardSemiflow hflow y₀).continuousOn).mono Set.Icc_subset_Ici_self
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image_of_continuousOn hcont_y₀).isBounded.exists_pos_norm_le
  let M : ℝ := B₀ + 2
  obtain ⟨K, hlip⟩ := exists_lipschitzWith_comp_radialRetract hF (M := M) (by dsimp [M]; linarith)
  let FM := fun z ↦ F (radialRetract M z)
  have heq_y₀ : ∀ u ∈ Set.Icc 0 T,
      forwardSemiflow F hflow u y₀ = ODE.globalSolution FM hlip y₀ u := fun u hu ↦
    forwardSemiflow_eq_globalSolution_of_norm_semiflow_le hflow hlip hT_pos.le
      (fun s hs ↦ (hB₀.2 _ ⟨s, hs, rfl⟩).trans (by dsimp only [M]; linarith)) hu
  let δ : ℝ := Real.exp (-(K : ℝ) * T)
  have hδ_pos : 0 < δ := Real.exp_pos _
  have heq_nbhd : ∀ p ∈ (Set.Ici 0 ×ˢ (Set.univ : Set (EuclideanSpace ℝ V))) ∩
      (Set.Iio T ×ˢ Metric.ball y₀ δ),
      Function.uncurry (forwardSemiflow F hflow) p = ODE.globalSolution FM hlip p.2 p.1 := by
    rintro ⟨u, y⟩ ⟨⟨hu0, -⟩, ⟨huT, hy⟩⟩
    refine forwardSemiflow_eq_globalSolution_of_norm_globalSolution_le hF hflow hlip hT_pos.le
      (fun s hs ↦ ?_) ⟨hu0, (Set.mem_Iio.mp huT).le⟩
    have hdist_le := ODE.dist_globalSolution_le FM hlip y y₀ s
    have hexp_le : Real.exp ((K : ℝ) * |s|) ≤ Real.exp ((K : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) K.coe_nonneg)
    have hlt_one : dist (ODE.globalSolution FM hlip y s) (ODE.globalSolution FM hlip y₀ s) < 1 :=
      calc dist (ODE.globalSolution FM hlip y s) (ODE.globalSolution FM hlip y₀ s)
          ≤ dist y y₀ * Real.exp ((K : ℝ) * T) :=
            hdist_le.trans (mul_le_mul_of_nonneg_left hexp_le dist_nonneg)
        _ < δ * Real.exp ((K : ℝ) * T) :=
            mul_lt_mul_of_pos_right (Metric.mem_ball.mp hy) (Real.exp_pos _)
        _ = 1 := by dsimp only [δ]; rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hy₀_le : ‖ODE.globalSolution FM hlip y₀ s‖ ≤ B₀ := by
      rw [← heq_y₀ s hs]; exact hB₀.2 _ ⟨s, hs, rfl⟩
    rw [dist_eq_norm] at hlt_one
    have htri :=
      norm_sub_norm_le (ODE.globalSolution FM hlip y s) (ODE.globalSolution FM hlip y₀ s)
    dsimp only [M]; linarith
  have hopen_nbhd : Set.Iio T ×ˢ Metric.ball y₀ δ ∈ 𝓝 (t₀, y₀) :=
    (isOpen_Iio.prod Metric.isOpen_ball).mem_nhds ⟨ht₀_lt, Metric.mem_ball_self hδ_pos⟩
  have hev : Function.uncurry (forwardSemiflow F hflow) =ᶠ[
      𝓝[Set.Ici 0 ×ˢ (Set.univ : Set (EuclideanSpace ℝ V))] (t₀, y₀)]
      fun p ↦ ODE.globalSolution FM hlip p.2 p.1 := by
    filter_upwards [inter_mem_nhdsWithin _ hopen_nbhd] with p hp using heq_nbhd p hp
  exact (ODE.continuous_globalSolution FM hlip).continuousWithinAt.congr_of_eventuallyEq hev
    (heq_nbhd (t₀, y₀) ⟨⟨ht₀, trivial⟩, ⟨ht₀_lt, Metric.mem_ball_self hδ_pos⟩⟩)

private lemma isContinuousSemigroup_forwardSemiflow
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ) :
    Dynamics.Semigroup.IsContinuousSemigroup (forwardSemiflow F hflow) :=
  ProbabilityTheory.isContinuousSemigroup_of_continuousOn_uncurry
    (forwardSemiflow_zero hflow) (fun _ _ ht hs y ↦ forwardSemiflow_add hF hflow ht hs y)
    (continuousOn_uncurry_forwardSemiflow hF hflow)

private lemma uniformlyAttracts_singleton_of_isCompact
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {xStar : EuclideanSpace ℝ V}
    (hgas : ODE.IsGloballyAsymptoticallyStableIn F Set.univ xStar)
    {D : Set (EuclideanSpace ℝ V)} (hD : IsCompact D) :
    Dynamics.Semigroup.UniformlyAttracts (forwardSemiflow F hflow) {xStar} D := by
  have hS := isContinuousSemigroup_forwardSemiflow hF hflow
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact Dynamics.Semigroup.uniformlyAttracts_empty (forwardSemiflow F hflow) {xStar}
  rw [Dynamics.Semigroup.uniformlyAttracts_iff, ENNReal.tendsto_nhds_zero]
  intro ε_enn hε_enn
  obtain ⟨ε, _, hε_pos_enn, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_enn
  have hε : 0 < ε := ENNReal.ofReal_pos.mp hε_pos_enn
  obtain ⟨η, hη_pos, hlyap⟩ := hgas.isLyapunovStable.norm_lt_of_global hε
  have hhit : ∀ y ∈ D, ∃ T ≥ (0 : ℝ), forwardSemiflow F hflow T y ∈ Metric.ball xStar η := by
    intro y _
    have htend := hgas.2.2 (fun u ↦ forwardSemiflow F hflow u y)
      (isGlobalForwardODESol_forwardSemiflow_self hflow y) trivial
    exact ((eventually_ge_atTop (0 : ℝ)).and
      (htend.eventually (Metric.ball_mem_nhds xStar hη_pos))).exists
  choose! T hT_nn hT_ball using hhit
  let U : EuclideanSpace ℝ V → Set (EuclideanSpace ℝ V) :=
    fun y ↦ forwardSemiflow F hflow (T y) ⁻¹' Metric.ball xStar η
  have hU_open : ∀ y ∈ D, IsOpen (U y) := fun y hy ↦
    Metric.isOpen_ball.preimage (hS.continuous_map (hT_nn y hy))
  have hD_cov : D ⊆ ⋃ y ∈ D, U y := fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, hT_ball y hy⟩
  obtain ⟨G, hGD, hG_fin, hG_cov⟩ := hD.elim_finite_subcover_image hU_open hD_cov
  have hG_ne : hG_fin.toFinset.Nonempty := by
    rcases hD_ne with ⟨z₀, hz₀⟩
    obtain ⟨y, hyG, _⟩ := mem_iUnion₂.mp (hG_cov hz₀)
    exact ⟨y, hG_fin.mem_toFinset.mpr hyG⟩
  refine eventually_atTop.mpr ⟨hG_fin.toFinset.sup' hG_ne T,
    fun t ht ↦ Metric.hausdorffESemidist_le_iff.mpr ?_⟩
  rintro _ ⟨z, hzD, rfl⟩
  obtain ⟨y, hyG, hzU⟩ := mem_iUnion₂.mp (hG_cov hzD)
  have hTy_nn : 0 ≤ T y := hT_nn y (hGD hyG)
  have hsub_nn : 0 ≤ t - T y :=
    sub_nonneg.mpr ((Finset.le_sup' T (hG_fin.mem_toFinset.mpr hyG)).trans ht)
  have hnorm_lt : ‖forwardSemiflow F hflow (T y) z - xStar‖ < η := by
    change forwardSemiflow F hflow (T y) z ∈ Metric.ball xStar η at hzU
    simpa only [Metric.mem_ball, dist_eq_norm] using hzU
  have hstep :
      ‖forwardSemiflow F hflow (t - T y) (forwardSemiflow F hflow (T y) z) - xStar‖ < ε :=
    hlyap (fun u ↦ forwardSemiflow F hflow u (forwardSemiflow F hflow (T y) z))
      (isGlobalForwardODESol_forwardSemiflow_self hflow (forwardSemiflow F hflow (T y) z))
      (by rwa [forwardSemiflow_zero]) (t - T y) hsub_nn
  have heq : forwardSemiflow F hflow t z =
      forwardSemiflow F hflow (t - T y) (forwardSemiflow F hflow (T y) z) := by
    rw [← forwardSemiflow_add hF hflow hsub_nn hTy_nn z, sub_add_cancel]
  rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm, heq]
  exact (ENNReal.ofReal_le_ofReal hstep.le).trans hε_lt.le

end CutoffSemiflow

/-! ### 2. Benaïm's Stochastic Approximation Convergence Theorem & Perturbation Extension -/

section BenaimTheorem

/-- **Deterministic perturbed ODE tracking convergence**: if `F` is continuously differentiable on
`EuclideanSpace ℝ V` with forward-complete ODE solutions and globally asymptotically stable
equilibrium `xStar`, and if a bounded sequence `x : ℕ → EuclideanSpace ℝ V` satisfies the
Robbins–Monro recursion `x (n + 1) = x n + r n • (F (x n) + b n + ζ n)` with Kushner–Clark noise
`ζ` and vanishing drift perturbation `b n → 0`, then `x n → xStar`. -/
theorem benaim_perturbed_deterministic_tendsto {V : Type*} [Fintype V]
    {r : ℕ → ℝ} (hr : IsStepSize r)
    {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {xStar : EuclideanSpace ℝ V}
    (hgas : ODE.IsGloballyAsymptoticallyStableIn F Set.univ xStar)
    {x ζ b : ℕ → EuclideanSpace ℝ V} {R : ℝ} (hx_bdd : ∀ n, ‖x n‖ ≤ R)
    (hζ : IsKushnerClarkNoise r ζ) (hb : Tendsto b atTop (𝓝 0))
    (hrec : ∀ n, x (n + 1) = x n + r n • (F (x n) + b n + ζ n)) :
    Tendsto x atTop (𝓝 xStar) := by
  let S := forwardSemiflow F hflow
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  let K_ball : Set (EuclideanSpace ℝ V) := Metric.closedBall 0 R₀
  have hK_comp : IsCompact K_ball := isCompact_closedBall 0 R₀
  have hx_mem : ∀ n, x n ∈ K_ball := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hx_bdd n).trans (le_max_left R 0)
  have hpath_mem : ∀ t : ℝ, interpolatedPath r x t ∈ K_ball :=
    ProbabilityTheory.interpolatedPath_mem_of_convex hr.pos hr.robbinsMonro.not_summable
      (convex_closedBall 0 R₀) hx_mem
  have hAPT : IsAsymptoticPseudotrajectory S (interpolatedPath r x) := by
    rw [isAsymptoticPseudotrajectory_iff]
    intro T hT ε hε
    have hcont_prod : ContinuousOn (Function.uncurry S) (Set.Icc 0 T ×ˢ K_ball) :=
      (continuousOn_uncurry_forwardSemiflow hF hflow).mono
        (Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _))
    obtain ⟨B, hB⟩ := ((isCompact_Icc.prod hK_comp).image_of_continuousOn
      hcont_prod).isBounded.exists_pos_norm_le
    let M : ℝ := max R₀ B + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [hR₀_nn, le_max_left R₀ B]
    have hR₀_le_M : R₀ ≤ M := by dsimp only [M]; linarith [le_max_left R₀ B]
    obtain ⟨L_nn, hlip_M⟩ := exists_lipschitzWith_comp_radialRetract hF hM_pos
    let FM := fun z ↦ F (radialRetract M z)
    let SM : ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
      fun t y ↦ ODE.globalSolution FM hlip_M y t
    have heq_on_ball : ∀ y ∈ K_ball, ∀ s ∈ Set.Icc 0 T, S s y = SM s y := fun y hy s hs ↦
      forwardSemiflow_eq_globalSolution_of_norm_semiflow_le hflow hlip_M hT.le
        (fun u hu ↦ by
          have hle_B : ‖S u y‖ ≤ B := hB.2 _ ⟨(u, y), ⟨hu, hy⟩, rfl⟩
          dsimp only [M]; linarith [le_max_right R₀ B]) hs
    have hrec_M : ∀ n, x (n + 1) = x n + r n • (FM (x n) + ζ n + b n) := fun n ↦ by
      have hxn_le : ‖x n‖ ≤ M := (hx_bdd n).trans ((le_max_left R 0).trans hR₀_le_M)
      have hFM_eq : FM (x n) = F (x n) := by dsimp only [FM]; rw [radialRetract_of_norm_le hxn_le]
      rw [hFM_eq, hrec n]; congr 2; abel
    have hAPT_M : IsAsymptoticPseudotrajectory SM (interpolatedPath r x) :=
      ProbabilityTheory.isAsymptoticPseudotrajectory_interpolatedPath_of_hasDerivAt
        (L := L_nn) L_nn.coe_nonneg
        (fun u v ↦ by simpa only [dist_eq_norm] using hlip_M.dist_le_mul u v)
        (fun y ↦ ODE.globalSolution_zero FM hlip_M y)
        (fun y u _ s _ ↦ ODE.globalSolution_add FM hlip_M y u s)
        (fun y u ↦ ODE.hasDerivAt_globalSolution FM hlip_M y u)
        hr.pos hr.robbinsMonro.not_summable hr.tendsto_zero
        hrec_M (hK_comp.isBounded.subset (Set.range_subset_iff.mpr hx_mem)) hζ hb
    obtain ⟨t₀, ht₀⟩ := isAsymptoticPseudotrajectory_iff.mp hAPT_M T hT ε hε
    refine ⟨t₀, fun t ht s hs ↦ ?_⟩
    rw [heq_on_ball (interpolatedPath r x t) (hpath_mem t) s hs]
    exact ht₀ t ht s hs
  have hthick_sub : Metric.thickening (1 / 2 : ℝ) ({xStar} : Set (EuclideanSpace ℝ V)) ⊆
      Metric.closedBall xStar 1 := fun z hz ↦ by
    rw [Metric.mem_thickening_iff_infEDist_lt, Metric.infEDist_singleton, edist_dist] at hz
    rw [Metric.mem_closedBall]
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hz]
  have hU_attr : Dynamics.Semigroup.UniformlyAttracts S {xStar}
      (Metric.thickening (1 / 2 : ℝ) {xStar}) :=
    (uniformlyAttracts_singleton_of_isCompact hF hflow hgas
      (isCompact_closedBall xStar 1)).mono_right hthick_sub
  have hK_attr : Dynamics.Semigroup.UniformlyAttracts S {xStar} K_ball :=
    uniformlyAttracts_singleton_of_isCompact hF hflow hgas hK_comp
  obtain ⟨htend_edist, -⟩ := hAPT.tendsto_infEDist_of_uniformlyAttracts
    isClosed_singleton (by norm_num : (0 : ℝ) < 1 / 2) hU_attr hK_attr
    hr.robbinsMonro.tendsto_stepClock_atTop
    (fun k ↦ by rw [interpolatedPath_stepClock hr.pos]; exact hx_mem k)
  have htend_path : Tendsto (interpolatedPath r x) atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (htend_edist.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have hlt := hT₀ t ht
    rw [Metric.infEDist_singleton, edist_dist] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  exact (htend_path.comp hr.robbinsMonro.tendsto_stepClock_atTop).congr fun n ↦
    interpolatedPath_stepClock hr.pos x n

private lemma ae_isKushnerClarkNoise_of_ae_norm_le {Ω V : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → EuclideanSpace ℝ V}
    (hd : IsMartingaleDifference d ℱ P) {C : ℝ} (hbdd : ∀ n, ∀ᵐ ω ∂P, ‖d n ω‖ ≤ C) :
    ∀ᵐ ω ∂P, IsKushnerClarkNoise r (fun n ↦ d n ω) := by
  let C₀ : ℝ := max C 0
  have hd_bdd₀ : ∀ n, ∀ᵐ ω ∂P, ‖d n ω‖ ≤ C₀ := fun n ↦
    (hbdd n).mono fun _ hω ↦ hω.trans (le_max_left C 0)
  have hd_L2 : ∀ n, MemLp (d n) 2 P := fun n ↦
    MemLp.of_bound ((hd.stronglyMeasurable_succ n).mono (ℱ.le (n + 1))).aestronglyMeasurable
      C₀ (hd_bdd₀ n)
  refine ae_isKushnerClarkNoise_of_bdd_second_moment hd hd_L2 hr.robbinsMonro ⟨C₀ ^ 2, fun n ↦ ?_⟩
  calc ∫ ω, ‖d n ω‖ ^ 2 ∂P ≤ ∫ _ : Ω, C₀ ^ 2 ∂P := by
        refine integral_mono_ae ((hd_L2 n).integrable_norm_pow two_ne_zero)
          (integrable_const _) ?_
        filter_upwards [hd_bdd₀ n] with _ hω using pow_le_pow_left₀ (norm_nonneg _) hω 2
    _ = C₀ ^ 2 := by simp

/-- **Perturbed stochastic approximation convergence**: in a filtered probability space, if `F` is
a `C¹` vector field on `EuclideanSpace ℝ V` admitting forward-complete ODE solutions and globally
asymptotically stable equilibrium `xStar`, `(W (n + 1))` is a martingale-difference sequence,
`b n → 0` almost surely, `X (n + 1) = X n + r n • (F (X n) + b n + W (n + 1))` almost surely, and
`‖X n‖ + ‖W n‖ ≤ C` almost surely for all `n ≥ 1`, then `X n → xStar` almost surely. -/
theorem benaim_perturbed_ae_tendsto {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hF : ContDiff ℝ 1 F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {xStar : EuclideanSpace ℝ V} (hgas : ODE.IsGloballyAsymptoticallyStableIn F Set.univ xStar)
    {X W b : ℕ → Ω → EuclideanSpace ℝ V} (hW : IsMartingaleDifference (fun n ↦ W (n + 1)) ℱ P)
    (hb : ∀ᵐ ω ∂P, Tendsto (fun n ↦ b n ω) atTop (𝓝 0))
    (hrec : ∀ᵐ ω ∂P, ∀ n, X (n + 1) ω = X n ω + r n • (F (X n ω) + b n ω + W (n + 1) ω))
    {C : ℝ} (hbdd : ∀ n ≥ 1, ∀ᵐ ω ∂P, ‖X n ω‖ + ‖W n ω‖ ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  have hkc := ae_isKushnerClarkNoise_of_ae_norm_le hr hW fun n ↦
    (hbdd (n + 1) (Nat.succ_pos n)).mono fun _ hω ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans hω
  have hbdd_all : ∀ᵐ ω ∂P, ∀ n, ‖X (n + 1) ω‖ + ‖W (n + 1) ω‖ ≤ C :=
    ae_all_iff.mpr fun n ↦ hbdd (n + 1) (Nat.succ_pos n)
  filter_upwards [hkc, hb, hrec, hbdd_all] with ω hω_kc hω_b hω_rec hω_bdd
  have hx_bdd : ∀ n, ‖X n ω‖ ≤ max ‖X 0 ω‖ C := fun n ↦ by
    cases n with
    | zero => exact le_max_left _ _
    | succ k =>
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hω_bdd k)).trans (le_max_right _ _)
  exact benaim_perturbed_deterministic_tendsto hr hF hflow hgas hx_bdd hω_kc hω_b hω_rec

/-- **Benaïm's stochastic approximation convergence theorem**: in a filtered probability space,
let `W` satisfy `IsMartingaleDifference (fun n ↦ W (n + 1)) ℱ P` and let `X` evolve according to
`X (n + 1) ω = X n ω + r n • (F (X n ω) + W (n + 1) ω)` with deterministic initial state
`X 0 ω = x₀`, where `F` is smooth (`C^∞`) on `EuclideanSpace ℝ V` and `\dot{x} = F(x)` has
forward-complete solutions and a globally asymptotically stable equilibrium `xStar`. If there
exists `C` such that `‖X n ω‖ + ‖W n ω‖ ≤ C` for every `n ≥ 1`, then `X n → xStar` a.s. -/
theorem benaim_ae_tendsto {Ω V : Type*} {mΩ : MeasurableSpace Ω} [Fintype V]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {F : EuclideanSpace ℝ V → EuclideanSpace ℝ V}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hflow : ∀ y : EuclideanSpace ℝ V,
      ∃ γ : ℝ → EuclideanSpace ℝ V, ODE.IsGlobalForwardODESol F Set.univ y γ)
    {xStar x₀ : EuclideanSpace ℝ V}
    (hgas : ODE.IsGloballyAsymptoticallyStableIn F Set.univ xStar)
    {X W : ℕ → Ω → EuclideanSpace ℝ V} (hW : IsMartingaleDifference (fun n ↦ W (n + 1)) ℱ P)
    (hX0 : ∀ ω, X 0 ω = x₀)
    (hrec : ∀ ω n, X (n + 1) ω = X n ω + r n • (F (X n ω) + W (n + 1) ω))
    {C : ℝ} (hbdd : ∀ n ≥ 1, ∀ ω, ‖X n ω‖ + ‖W n ω‖ ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  have hkc := ae_isKushnerClarkNoise_of_ae_norm_le hr hW fun n ↦
    ae_of_all P fun ω ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hbdd (n + 1) (Nat.succ_pos n) ω)
  filter_upwards [hkc] with ω hω_kc
  have hx_bdd : ∀ n, ‖X n ω‖ ≤ max ‖x₀‖ C := fun n ↦ by
    cases n with
    | zero => rw [hX0 ω]; exact le_max_left _ _
    | succ k =>
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
        (hbdd (k + 1) (Nat.succ_pos k) ω)).trans (le_max_right _ _)
  exact benaim_perturbed_deterministic_tendsto hr (hF.of_le (by simp)) hflow hgas hx_bdd hω_kc
    tendsto_const_nhds (fun n ↦ by simpa only [add_zero] using hrec ω n)

end BenaimTheorem

/-! ### 3. Hurwitz-Stable Affine Drift Fields and Stochastic Approximation Bridge -/

section HurwitzAffineBridge

variable {V : Type*} [Fintype V]

/-- The affine drift vector field `x ↦ K x + c` on `EuclideanSpace ℝ V`. -/
noncomputable def affineVecField (K : Matrix V V ℝ) (c : V → ℝ)
    (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (K *ᵥ (WithLp.equiv 2 (V → ℝ)) x + c)

/-- Definitional expansion of `affineVecField`. -/
theorem affineVecField_def (K : Matrix V V ℝ) (c : V → ℝ) :
    affineVecField K c = fun x ↦
      (WithLp.equiv 2 (V → ℝ)).symm (K *ᵥ (WithLp.equiv 2 (V → ℝ)) x + c) := by rfl

/-- Coordinatewise evaluation of `affineVecField`. -/
@[simp, grind =]
theorem affineVecField_apply (K : Matrix V V ℝ) (c : V → ℝ) (x : EuclideanSpace ℝ V) (i : V) :
    affineVecField K c x i = (K *ᵥ (WithLp.equiv 2 (V → ℝ)) x) i + c i := by rfl

private noncomputable abbrev euclideanPiCLE : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ ℝ)

private noncomputable def matrixEuclideanCLM (K : Matrix V V ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (euclideanPiCLE (V := V)).symm.toContinuousLinearMap.comp
    (K.mulVecLin.toContinuousLinearMap.comp (euclideanPiCLE (V := V)).toContinuousLinearMap)

private lemma affineVecField_eq_clm_add (K : Matrix V V ℝ) (c : V → ℝ) (x : EuclideanSpace ℝ V) :
    affineVecField K c x = matrixEuclideanCLM K x + (WithLp.equiv 2 (V → ℝ)).symm c := by
  ext i; simp [affineVecField_apply, matrixEuclideanCLM, PiLp.coe_continuousLinearEquiv]

private lemma lipschitzWith_affineVecField (K : Matrix V V ℝ) (c : V → ℝ) :
    LipschitzWith ‖matrixEuclideanCLM K‖₊ (affineVecField K c) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, affineVecField_eq_clm_add, affineVecField_eq_clm_add,
      add_sub_add_right_eq_sub, ← map_sub]
    exact (matrixEuclideanCLM K).le_opNorm (x - y)

/-- If `K : Matrix V V ℝ` is Hurwitz-stable, then `affineVecField K c` is `C^∞` smooth, admits
global forward ODE solutions from every initial condition, and has `-(K⁻¹ *ᵥ c)` as its globally
asymptotically stable equilibrium on `EuclideanSpace ℝ V`. -/
theorem isGloballyAsymptoticallyStableIn_affineVecField [DecidableEq V] {K : Matrix V V ℝ}
    (hK : K.IsHurwitzStable) (c : V → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (affineVecField K c) ∧
      (∀ y : EuclideanSpace ℝ V, ∃ γ : ℝ → EuclideanSpace ℝ V,
        ODE.IsGlobalForwardODESol (affineVecField K c) Set.univ y γ) ∧
      ODE.IsGloballyAsymptoticallyStableIn (affineVecField K c) Set.univ
        ((WithLp.equiv 2 (V → ℝ)).symm (-(K⁻¹ *ᵥ c))) := by
  let eCLE : EuclideanSpace ℝ V ≃L[ℝ] (V → ℝ) := euclideanPiCLE (V := V)
  let xStar : EuclideanSpace ℝ V := (WithLp.equiv 2 (V → ℝ)).symm (-(K⁻¹ *ᵥ c))
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (affineVecField K c) := by
    rw [funext (affineVecField_eq_clm_add K c)]
    exact (matrixEuclideanCLM K).contDiff.add contDiff_const
  have hlip := lipschitzWith_affineVecField K c
  have hflow : ∀ y : EuclideanSpace ℝ V, ∃ γ : ℝ → EuclideanSpace ℝ V,
      ODE.IsGlobalForwardODESol (affineVecField K c) Set.univ y γ := fun y ↦
    ⟨ODE.globalSolution (affineVecField K c) hlip y,
      ODE.globalSolution_zero (affineVecField K c) hlip y, fun _ _ ↦ trivial,
      fun s _ ↦ (ODE.hasDerivAt_globalSolution (affineVecField K c) hlip y s).hasDerivWithinAt⟩
  have hmul_inv : K *ᵥ (-(K⁻¹ *ᵥ c)) + c = 0 := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK.isUnit_det,
      Matrix.one_mulVec, neg_add_cancel]
  have heq_zero : affineVecField K c xStar = 0 := by
    ext i; simpa [affineVecField_apply, xStar] using congr_fun hmul_inv i
  have hsub_star : ∀ z : EuclideanSpace ℝ V,
      affineVecField K c z = matrixEuclideanCLM K (z - xStar) := fun z ↦ by
    rw [map_sub, affineVecField_eq_clm_add,
      show matrixEuclideanCLM K xStar = -((WithLp.equiv 2 (V → ℝ)).symm c) by
        have h := affineVecField_eq_clm_add K c xStar
        rw [heq_zero] at h; exact eq_neg_of_add_eq_zero_left h.symm,
      sub_neg_eq_add]
  have herr_deriv : ∀ y : EuclideanSpace ℝ V, ∀ s : ℝ,
      HasDerivAt
        (fun t ↦ eCLE (ODE.globalSolution (affineVecField K c) hlip y t - xStar))
        (K *ᵥ eCLE (ODE.globalSolution (affineVecField K c) hlip y s - xStar)) s := by
    intro y s
    have hsol_d := (ODE.hasDerivAt_globalSolution (affineVecField K c) hlip y s).sub_const xStar
    have hcomp := eCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hsol_d
    have heq_d : eCLE.toContinuousLinearMap
        (affineVecField K c (ODE.globalSolution (affineVecField K c) hlip y s)) =
        K *ᵥ eCLE (ODE.globalSolution (affineVecField K c) hlip y s - xStar) := by
      ext i; rw [hsub_star]; simp [eCLE, matrixEuclideanCLM, PiLp.coe_continuousLinearEquiv]
    exact heq_d ▸ hcomp
  obtain ⟨K₀, α, hK₀_pos, hα_pos, hexp⟩ := hK.exists_exp_decay
  refine ⟨hsmooth, hflow, ODE.isGloballyAsymptoticallyStableIn_iff.mpr ⟨trivial, ?_, ?_⟩⟩
  · rw [ODE.isLyapunovStable_iff]
    refine ⟨heq_zero, fun ε hε ↦ ?_⟩
    let C_norm : ℝ := ‖eCLE.symm.toContinuousLinearMap‖ * K₀ * ‖eCLE.toContinuousLinearMap‖ + 1
    have hC_pos : 0 < C_norm := by positivity
    refine ⟨ε / C_norm, div_pos hε hC_pos, fun T hT x hx hinit t ht ↦ ?_⟩
    have hx_eq : x t = ODE.globalSolution (affineVecField K c) hlip (x 0) t :=
      ODE.eqOn_Icc_of_locallyLipschitzOn hlip.locallyLipschitz.locallyLipschitzOn hx
        ⟨hT, ODE.globalSolution_zero _ hlip (x 0), fun _ _ ↦ trivial,
          fun s _ ↦ (ODE.hasDerivAt_globalSolution _ hlip (x 0) s).hasDerivWithinAt⟩ ht
    let e : ℝ → V → ℝ := fun s ↦
      eCLE (ODE.globalSolution (affineVecField K c) hlip (x 0) s - xStar)
    have he_le : ‖e t‖ ≤ K₀ * Real.exp (-α * t) * ‖e 0‖ := hexp t ht.1 e (herr_deriv (x 0))
    have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα_pos, ht.1])
    have he0 : ‖e 0‖ ≤ ‖eCLE.toContinuousLinearMap‖ * ‖x 0 - xStar‖ := by
      dsimp only [e]; rw [ODE.globalSolution_zero]
      exact eCLE.toContinuousLinearMap.le_opNorm (x 0 - xStar)
    have hxt : ‖x t - xStar‖ ≤ ‖eCLE.symm.toContinuousLinearMap‖ * ‖e t‖ := by
      rw [hx_eq, show ODE.globalSolution (affineVecField K c) hlip (x 0) t - xStar =
        eCLE.symm (e t) from (eCLE.symm_apply_apply _).symm]
      exact eCLE.symm.toContinuousLinearMap.le_opNorm (e t)
    have h1 : ‖e t‖ ≤ K₀ * ‖e 0‖ := he_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK₀_pos.le hexp_le) (norm_nonneg _))
    have h2 : ‖x t - xStar‖ ≤
        (‖eCLE.symm.toContinuousLinearMap‖ * K₀ * ‖eCLE.toContinuousLinearMap‖) * ‖x 0 - xStar‖ :=
      calc ‖x t - xStar‖ ≤ ‖eCLE.symm.toContinuousLinearMap‖ * (K₀ * ‖e 0‖) :=
            hxt.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        _ ≤ ‖eCLE.symm.toContinuousLinearMap‖ *
            (K₀ * (‖eCLE.toContinuousLinearMap‖ * ‖x 0 - xStar‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he0 hK₀_pos.le) (norm_nonneg _)
        _ = _ := by ring
    calc ‖x t - xStar‖ ≤ C_norm * ‖x 0 - xStar‖ := by
          dsimp [C_norm]; nlinarith [norm_nonneg (x 0 - xStar)]
      _ < C_norm * (ε / C_norm) := mul_lt_mul_of_pos_left hinit hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  · intro x hx _
    have hcomp := (eCLE.symm.continuous.tendsto 0).comp
      (hK.tendsto_atTop_zero (herr_deriv (x 0)))
    rw [map_zero] at hcomp
    have hsub_tend : Tendsto
        (fun s ↦ ODE.globalSolution (affineVecField K c) hlip (x 0) s - xStar) atTop (𝓝 0) :=
      hcomp.congr fun _ ↦ eCLE.symm_apply_apply _
    have hglob_tend : Tendsto (ODE.globalSolution (affineVecField K c) hlip (x 0))
        atTop (𝓝 xStar) := by
      simpa only [zero_add, sub_add_cancel] using hsub_tend.add_const xStar
    have heq_Ici : EqOn (ODE.globalSolution (affineVecField K c) hlip (x 0)) x (Set.Ici 0) :=
      ODE.eqOn_Ici_of_locallyLipschitzOn hlip.locallyLipschitz.locallyLipschitzOn
        ⟨ODE.globalSolution_zero _ hlip (x 0), fun _ _ ↦ trivial,
          fun s _ ↦ (ODE.hasDerivAt_globalSolution _ hlip (x 0) s).hasDerivWithinAt⟩ hx
    exact hglob_tend.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ heq_Ici ht)

/-- **Deterministic Hurwitz affine tracking convergence**: if `K : Matrix V V ℝ` is Hurwitz-stable
and a bounded sequence `x : ℕ → V → ℝ` satisfies
`x (n + 1) = x n + r n • (K *ᵥ x n + cSeq n + ζ n)` with `IsKushnerClarkNoise r (toLp ∘ ζ)` and
coordinatewise limit `cSeq n i → cLim i`, then `x n → -(K⁻¹ *ᵥ cLim)`. -/
theorem hurwitz_affine_deterministic_tendsto [DecidableEq V]
    {r : ℕ → ℝ} (hr : IsStepSize r) {K : Matrix V V ℝ} (hK : K.IsHurwitzStable)
    {x ζ cSeq : ℕ → V → ℝ} {cLim : V → ℝ} {R : ℝ}
    (hx_bdd : ∀ n, ‖(WithLp.equiv 2 (V → ℝ)).symm (x n)‖ ≤ R)
    (hζ : IsKushnerClarkNoise r (fun n ↦ (WithLp.equiv 2 (V → ℝ)).symm (ζ n)))
    (hc : ∀ i, Tendsto (fun n ↦ cSeq n i) atTop (𝓝 (cLim i)))
    (hrec : ∀ n, x (n + 1) = x n + r n • (K *ᵥ x n + cSeq n + ζ n)) :
    Tendsto x atTop (𝓝 (-(K⁻¹ *ᵥ cLim))) := by
  obtain ⟨hsmooth, hflow, hgas⟩ := isGloballyAsymptoticallyStableIn_affineVecField hK cLim
  let xE : ℕ → EuclideanSpace ℝ V := fun n ↦ (WithLp.equiv 2 (V → ℝ)).symm (x n)
  let ζE : ℕ → EuclideanSpace ℝ V := fun n ↦ (WithLp.equiv 2 (V → ℝ)).symm (ζ n)
  let bE : ℕ → EuclideanSpace ℝ V := fun n ↦ (WithLp.equiv 2 (V → ℝ)).symm (cSeq n - cLim)
  have hb_pi : Tendsto (fun n ↦ cSeq n - cLim) atTop (𝓝 (0 : V → ℝ)) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_self] using (hc i).sub_const (cLim i)
  have hb : Tendsto bE atTop (𝓝 0) := by
    have hcomp := ((euclideanPiCLE (V := V)).symm.continuous.tendsto 0).comp hb_pi
    rw [map_zero] at hcomp; exact hcomp.congr fun _ ↦ rfl
  have hrecE : ∀ n, xE (n + 1) = xE n + r n • (affineVecField K cLim (xE n) + bE n + ζE n) := by
    intro n; ext i; have hi := congr_fun (hrec n) i
    simp only [xE, ζE, bE, affineVecField_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply, WithLp.equiv_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply] at hi ⊢
    linarith
  have htendE := benaim_perturbed_deterministic_tendsto hr (hsmooth.of_le (by simp)) hflow hgas
    hx_bdd hζ hb hrecE
  exact (((euclideanPiCLE (V := V)).continuous.tendsto _).comp htendE).congr fun _ ↦ rfl

/-- **Almost-sure Hurwitz affine stochastic approximation convergence (with random limiting
drift)**: if `K : Matrix V V ℝ` is Hurwitz-stable, `d` is an `L²`-bounded martingale-difference
sequence in `EuclideanSpace ℝ V`, `vecState Z` is a.s. bounded, `cSeq n ω i → cLim ω i` a.s. for a
(possibly random) vector `cLim : Ω → V → ℝ`, and
`vecState Z (n + 1) = vecState Z n + r n • (toLp (K *ᵥ Z n + cSeq n) + d n)` a.s., then
`Z n ω → -(K⁻¹ *ᵥ cLim ω)` almost surely. -/
theorem hurwitz_affine_sa_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq V]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {K : Matrix V V ℝ} (hK : K.IsHurwitzStable)
    {Z cSeq : ℕ → Ω → V → ℝ} {cLim : Ω → V → ℝ} {d : ℕ → Ω → EuclideanSpace ℝ V}
    (hd : IsMartingaleDifference d ℱ P) (hd_L2 : ∀ n, MemLp (d n) 2 P)
    (hd_bdd : ∃ C : ℝ, ∀ n, ∫ ω, ‖d n ω‖ ^ 2 ∂P ≤ C)
    {R : ℝ} (hZ_bdd : ∀ᵐ ω ∂P, ∀ n, ‖vecState Z n ω‖ ≤ R)
    (hc : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ cSeq n ω i) atTop (𝓝 (cLim ω i)))
    (hrec : ∀ᵐ ω ∂P, ∀ n, vecState Z (n + 1) ω =
      vecState Z n ω + r n • ((WithLp.equiv 2 (V → ℝ)).symm (K *ᵥ Z n ω + cSeq n ω) + d n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (-(K⁻¹ *ᵥ cLim ω))) := by
  filter_upwards [ae_isKushnerClarkNoise_of_bdd_second_moment hd hd_L2 hr.robbinsMonro hd_bdd,
    hZ_bdd, hc, hrec] with ω hω_kc hω_bdd hω_c hω_rec
  refine hurwitz_affine_deterministic_tendsto hr hK (ζ := fun n ↦ WithLp.equiv 2 (V → ℝ) (d n ω))
    (fun n ↦ by simpa only [vecState_def] using hω_bdd n) (by simpa using hω_kc) hω_c fun n ↦ ?_
  ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ V ↦ v i) (hω_rec n)
  simpa only [vecState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_apply, WithLp.equiv_apply, Pi.add_apply, Pi.smul_apply] using hi

/-- Ready-to-apply specialization of `hurwitz_affine_sa_ae_tendsto` to any
`IsReinforcedBase r ℱ Z Y` system driven by `vecInnovation Y ℱ P`. -/
theorem hurwitz_affine_reinforced_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq V]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r)
    {ℱ : Filtration ℕ mΩ} {K : Matrix V V ℝ} (hK : K.IsHurwitzStable)
    {Z Y cSeq : ℕ → Ω → V → ℝ} {cLim : Ω → V → ℝ} (hbase : IsReinforcedBase r ℱ Z Y)
    (hc : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n ↦ cSeq n ω i) atTop (𝓝 (cLim ω i)))
    (hrec : ∀ᵐ ω ∂P, ∀ n, vecState Z (n + 1) ω = vecState Z n ω + r n •
      ((WithLp.equiv 2 (V → ℝ)).symm (K *ᵥ Z n ω + cSeq n ω) + vecInnovation Y ℱ P n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (-(K⁻¹ *ᵥ cLim ω))) := by
  obtain ⟨hd_L2, hd_bdd⟩ := memLp_two_and_integral_norm_sq_vecInnovation_le (P := P) hbase
  exact hurwitz_affine_sa_ae_tendsto hr hK (isMartingaleDifference_vecInnovation hbase)
    hd_L2 hd_bdd (ae_of_all P fun ω n ↦ hbase.norm_vecState_le hr n ω) hc hrec

end HurwitzAffineBridge

end Papers.arxiv_2509_13493
