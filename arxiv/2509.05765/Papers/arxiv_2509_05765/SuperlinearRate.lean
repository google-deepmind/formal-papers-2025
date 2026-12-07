module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.EigenvalueAndLocalFBE

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Superlinear Convergence Rate of Algorithm 1 (PGSSN)

Formalization of the main local superlinear convergence results from Section 5 of Yuqia Wu,
Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for
Prox-regular Optimization Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `eventually_unit_ssnStep` (Lemma 5.1): eventual acceptance of the
  unit step-size `l_k = 0` (`y^{k+1} = x^k + d^k`).
- `eventually_gk_newton_eq` (Proposition 5.1): eventual strict positivity of `G_k`
  and exact Newton equation `G_k d^k + Q_*(x^k) ℛ_*(x^k) = 0`.
- `infDist_x_le_mul_infDist_y`: distance comparison `dist(x^k, 𝒳*) ≤ √(L̃ / κ₀) dist(y^k, 𝒳*)`.
- `superlinear_convergence_of_localRegime` (Theorem 5.1): `1 + τ`-order
  superlinear directions and `1 + τ`-order superlinear convergence of `dist(y^k, 𝒳*)`.

## Source correspondence & clarifications

- Assumption 4 (`Final_version.tex:736-744`), Lemma 5.1 (`Final_version.tex:751-780`),
  Proposition 5.1 (`Final_version.tex:794-825`), Theorem 5.1 (`Final_version.tex:829-883`).
- `Final_version.tex:875, 879, 881` writes `\kappa_2` for the quadratic-growth constant `\kappa_0`
  of `Eq. (22)` (distinct from `\kappa_2` in `(C3)` at `Final_version.tex:788`).
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Lemma 5.1, Proposition 5.1, and Theorem 5.1 -/

section Section5Main

variable {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : EuclideanSpace ℝ (Fin n) → EReal}
  {β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
  {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
  {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m l : ℕ → ℕ}

private lemma run_const
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) :
    IsPGSSNConstants β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh :=
  (isPGSSNRun_iff.1 hrun).1

private lemma run_step
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l) (k : ℕ) :
    y k ∈ O ∧ γ k ∈ Icc (1 / (L + α)) γBar ∧ x k ∈ pgMap f g (γ k) (y k) ∧
      (compositeObj f g (x k)).toReal ≤
        (forwardBackwardEnvelope f g (γ k) (y k)).toReal - (α / 2) * ‖x k - y k‖ ^ 2 ∧
      γTilde k = lTilde⁻¹ * β ^ m k ∧
      IsLeast {j : ℕ | IsLocallySingleValuedLipschitzAt (pgMap f g (lTilde⁻¹ * β ^ j)) (x k)}
        (m k) ∧
      H k ∈ fbeGenHessian f g (γTilde k) (x k) ∧ σ k ∈ Icc σLow σHigh ∧ ς k ∈ Icc ςLow ςHigh ∧
      d k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ) ∧
      IsMinOn (ssnSubproblemObj f g (γTilde k) τ (σ k) (x k) (H k))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
          (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ)) (d k) ∧
      IsLeast {j : ℕ | IsSSNLineSearchAccepted O f g β L (γTilde k) (x k) (d k) j} (l k) ∧
      y (k + 1) = ssnTrialPoint f g β (γTilde k) (x k) (d k) (l k) := by
  have hs := (isPGSSNRun_iff.1 hrun).2 k; rwa [isPGSSNStep_def] at hs

private lemma inv_lTilde_facts (hL : 0 < L) (hα : 0 < α) (hlTilde : lTilde = L + 2 * α)
    (hprox : IsProxRegularObjective g L) :
    0 < lTilde ∧ 0 < lTilde⁻¹ ∧ lTilde⁻¹ < 1 / L ∧ lTilde⁻¹ * L < 1 ∧
      ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 := by
  have h1 : 0 < lTilde := by linarith
  have h2 : 0 < lTilde⁻¹ := inv_pos.2 h1
  have h3 : lTilde⁻¹ < 1 / L := by rw [one_div]; exact inv_strictAnti₀ hL (by linarith)
  have h4 : lTilde⁻¹ * L < 1 := (mul_lt_mul_of_pos_right h3 hL).trans_eq (one_div_mul_cancel hL.ne')
  have h5 : ENNReal.ofReal lTilde⁻¹ < highOrderProxThreshold g 2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.2 hL)).2 h3).trans_le
      (isProxRegularObjective_iff.1 hprox).2
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma res_single_of_pgMap {U : Set (EuclideanSpace ℝ (Fin n))}
    (hsingle : ∀ w ∈ U, pgMapStar f g lTilde w = {pgSelectionStar f g lTilde w}) :
    ∀ w ∈ U, pgResidualSetStar f g lTilde w = {pgResidualStar f g lTilde w} := fun w hw ↦ by
  rw [pgResidualSetStar_apply, pgResidualStar_apply]
  exact pgResidualSet_eq_singleton_pgResidual
    (by simpa [pgMapStar_apply, pgSelectionStar_apply] using hsingle w hw)

private lemma dk_eq_zero_of_pgResidualStar_eq_zero (hϱ0 : 0 < ϱ)
    {xk dk : EuclideanSpace ℝ (Fin n)} {γTk ςk : ℝ} (hγ_eq : γTk = lTilde⁻¹)
    (hdb : dk ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ςk * ‖pgResidual f g γTk xk‖ ^ ϱ))
    (hr0 : pgResidualStar f g lTilde xk = 0) : dk = 0 := by
  rw [hγ_eq, ← pgResidualStar_apply, hr0, norm_zero, Real.zero_rpow hϱ0.ne', mul_zero,
    Metric.mem_closedBall, dist_zero_right] at hdb
  exact norm_eq_zero.1 (le_antisymm hdb (norm_nonneg _))

private lemma proj_ball_facts {ε₀ r : ℝ} (hε₀ : 0 < ε₀) (hr : r ≤ ε₀ / 6)
    {xStar z : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ stationarySetStar f g lTilde)
    (hsingle : ∀ w ∈ Metric.ball xStar ε₀,
      pgResidualSetStar f g lTilde w = {pgResidualStar f g lTilde w})
    (hcont : ContinuousOn (pgResidualStar f g lTilde) (Metric.ball xStar ε₀))
    (hz : z ∈ Metric.ball xStar r) :
    ∃ xBar ∈ metricProjSet (stationarySetStar f g lTilde) z,
      xBar ∈ Metric.ball xStar ε₀ ∧ ‖xBar - xStar‖ ≤ 2 * ‖z - xStar‖ ∧
        ‖xBar - z‖ = Metric.infDist z (stationarySetStar f g lTilde) ∧
        pgResidualStar f g lTilde xBar = 0 := by
  have hz6 : z ∈ Metric.ball xStar (ε₀ / 6) := Metric.ball_subset_ball hr hz
  obtain ⟨⟨xBar, hxBar_proj⟩, hxBar_bd⟩ :=
    exists_metricProj_stationarySetStar_closedBall hε₀ hxStar hsingle hcont hz6
  have hxBar_mem := (mem_metricProjSet_iff.1 hxBar_proj).1
  have hdist_star : ‖xBar - xStar‖ ≤ 2 * ‖z - xStar‖ := hxBar_bd xBar hxBar_proj
  have hz_norm : ‖z - xStar‖ < ε₀ / 6 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz6
  have hxBar_ball0 : xBar ∈ Metric.ball xStar ε₀ := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; linarith
  have hxBar_r0 : pgResidualStar f g lTilde xBar = 0 := by
    rw [mem_stationarySetStar_iff, hsingle xBar hxBar_ball0, mem_singleton_iff] at hxBar_mem
    exact hxBar_mem.symm
  refine ⟨xBar, hxBar_proj, hxBar_ball0, hdist_star, ?_, hxBar_r0⟩
  rw [← dist_eq_norm, dist_comm]; exact (mem_metricProjSet_iff.1 hxBar_proj).2

private lemma subreg_apply {ε ε₀ κ : ℝ} {xStar z : EuclideanSpace ℝ (Fin n)}
    (hball_O : Metric.ball xStar ε₀ ⊆ O)
    (hres_single : ∀ w ∈ Metric.ball xStar ε₀,
      pgResidualSetStar f g lTilde w = {pgResidualStar f g lTilde w})
    (hsubreg : ∀ w ∈ Metric.closedBall xStar ε ∩ O, (pgResidualSetStar f g lTilde w).Nonempty →
      Metric.infDist w (stationarySetStar f g lTilde) ≤
        κ * Metric.infDist 0 (pgResidualSetStar f g lTilde w))
    (hz_ε : z ∈ Metric.closedBall xStar ε) (hz_ball0 : z ∈ Metric.ball xStar ε₀) :
    Metric.infDist z (stationarySetStar f g lTilde) ≤ κ * ‖pgResidualStar f g lTilde z‖ := by
  have hne : (pgResidualSetStar f g lTilde z).Nonempty :=
    (hres_single z hz_ball0).symm ▸ Set.singleton_nonempty _
  have hs := hsubreg z ⟨hz_ε, hball_O hz_ball0⟩ hne
  rwa [hres_single z hz_ball0, Metric.infDist_singleton, dist_zero_left] at hs

/-- Lemma 5.1: under Assumptions 1–4 and `IsSuperlinearDirectionSeq`,
the semismooth Newton line search eventually accepts the unit step-size `l k = 0` and sets
`y (k + 1) = x k + d k`. -/
theorem eventually_unit_ssnStep
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar)
    (hsuper : IsSuperlinearDirectionSeq x d (stationarySetStar f g lTilde)) :
    ∃ kBar : ℕ, ∀ k > kBar, l k = 0 ∧ y (k + 1) = x k + d k := by
  have hreg_copy := hreg
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, hconv, hdom, hL, _, hfc2, hlip, _, hg_prop, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _, _, hϱ, _⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with
    ⟨hx_lim, hxStar_stat, hF_min, _, _, _, _, _, εBar, hεBar, hconst_fbe⟩
  obtain ⟨hlTilde_pos, hinv_pos, _, _, _⟩ := inv_lTilde_facts hL hα hlTilde hprox
  have hbdd := isBounded_range_of_tendsto hx_lim
  obtain ⟨ε₀, hε₀, _, _, hball_O, hsingle, hsel_lip, _, hres_lip, _, hpg_star, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun hbdd hmod (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  obtain ⟨K₁, hK₁⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde hreg_copy hprox hrun hbdd
    hmod
  obtain ⟨δ₀, hδ₀, κ₀, hκ₀, hqg⟩ :=
    exists_quadGrowth_fbeStar_of_localRegime hreg_copy hprox hrun hmod hlocal
  obtain ⟨_, _, hF_eq_fbe⟩ :=
    toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar hreg_copy hprox hα hlTilde
      hxStar_stat
  have hxd_lim : Tendsto (fun k ↦ x k + d k) atTop (𝓝 xStar) := by
    simpa using hx_lim.add (tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_d_zero hreg_copy hprox hrun hbdd))
  have hsel_xStar : pgSelectionStar f g lTilde xStar = xStar := by
    rw [pgSelectionStar_apply]
    exact pgSelection_eq_of_eq_singleton (by simpa [pgMapStar_apply] using hpg_star)
  have hsel_lim : Tendsto (fun k ↦ pgSelectionStar f g lTilde (x k)) atTop (𝓝 xStar) := by
    have h := ((hsel_lip.continuousOn.continuousWithinAt (Metric.mem_ball_self hε₀)).continuousAt
      (Metric.ball_mem_nhds xStar hε₀)).tendsto.comp hx_lim
    rwa [hsel_xStar] at h
  obtain ⟨c, hc_lim, hc_ev⟩ := isSuperlinearDirectionSeq_iff.1 hsuper
  have hc_sq : Tendsto (fun k ↦ lTilde * (c k) ^ 2) atTop (𝓝 0) := by
    simpa using (hc_lim.pow 2).const_mul lTilde
  let rProj : ℝ := min (ε₀ / 6) (εBar / 3)
  have hrProj : 0 < rProj := lt_min (by positivity) (by linarith [hεBar.1])
  have hev_all : ∀ᶠ k in atTop,
      K₁ < k ∧ x k ∈ Metric.closedBall xStar δ₀ ∧ x k ∈ Metric.ball xStar (ε₀ / 6) ∧
        x k + d k ∈ Metric.ball xStar rProj ∧
        compositeObj f g xStar ≤ compositeObj f g (pgSelectionStar f g lTilde (x k)) ∧
        Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ≤
          c k * Metric.infDist (x k) (stationarySetStar f g lTilde) ∧
        lTilde * (c k) ^ 2 < κ₀ / 2 :=
    (eventually_gt_atTop K₁).and <|
      (hx_lim.eventually (Metric.closedBall_mem_nhds xStar hδ₀)).and <|
      (hx_lim.eventually (Metric.ball_mem_nhds xStar (by positivity))).and <|
      (hxd_lim.eventually (Metric.ball_mem_nhds xStar hrProj)).and <|
      (hsel_lim.eventually hF_min).and <| hc_ev.and (hc_sq.eventually (gt_mem_nhds (half_pos hκ₀)))
  obtain ⟨kBar, hkBar⟩ := eventually_atTop.1 hev_all
  refine ⟨kBar, fun k hk ↦ ?_⟩
  rcases hkBar k hk.le with ⟨hk_K₁, hx_δ₀, hx_ball6, hxd_ball, hF_sel_min, hsuper_k, hck_lt⟩
  have hγ_eq : γTilde k = lTilde⁻¹ := (hK₁ k hk_K₁).2.1
  have hstep := run_step hrun k
  have hres_single' := res_single_of_pgMap hsingle
  have hacc0 : IsSSNLineSearchAccepted O f g β L (γTilde k) (x k) (d k) 0 := by
    rw [isSSNLineSearchAccepted_iff, ssnTrialPoint_zero]
    have hx_ball0 : x k ∈ Metric.ball xStar ε₀ := Metric.ball_subset_ball (by linarith) hx_ball6
    have hxd_ball0 : x k + d k ∈ Metric.ball xStar ε₀ :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hxd_ball
    refine ⟨hball_O hxd_ball0, ?_⟩
    by_cases hdist0 : Metric.infDist (x k) (stationarySetStar f g lTilde) = 0
    · obtain ⟨xBar, hxBar_proj, _, _, hxBar_dist, _⟩ := proj_ball_facts hε₀ le_rfl hxStar_stat
        hres_single' hres_lip.continuousOn hx_ball6
      have hxk_eq : xBar = x k := sub_eq_zero.1 (norm_eq_zero.1 (hxBar_dist.trans hdist0))
      have hxk_stat : x k ∈ stationarySetStar f g lTilde :=
        hxk_eq ▸ (mem_metricProjSet_iff.1 hxBar_proj).1
      have hr0 : pgResidualStar f g lTilde (x k) = 0 := by
        rw [mem_stationarySetStar_iff, hres_single' (x k) hx_ball0, mem_singleton_iff] at hxk_stat
        exact hxk_stat.symm
      have hd0 := dk_eq_zero_of_pgResidualStar_eq_zero hϱ hγ_eq hstep.2.2.2.2.2.2.2.2.2.1 hr0
      rw [pgResidualStar_apply, ← hγ_eq] at hr0; simp [hd0, hr0]
    · have hdist_pos : 0 < Metric.infDist (x k) (stationarySetStar f g lTilde) :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hdist0)
      obtain ⟨xBar, hxBar_proj, _, hxBar_bd, _, _⟩ := proj_ball_facts hε₀ (min_le_left _ _)
        hxStar_stat hres_single' hres_lip.continuousOn hxd_ball
      have hxd_norm : ‖x k + d k - xStar‖ < εBar / 3 := by
        simpa [dist_eq_norm] using (Metric.mem_ball.1 hxd_ball).trans_le (min_le_right _ _)
      have hxBar_εBar : xBar ∈ Metric.closedBall xStar εBar ∩ stationarySetStar f g lTilde :=
        ⟨Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hεBar.1]),
         (mem_metricProjSet_iff.1 hxBar_proj).1⟩
      have hdesc_xd := toReal_fbeStar_sub_le_lTilde_mul_infDist_sq hreg_copy hprox hα hlTilde
        (hball_O hxd_ball0) hxBar_proj (hconst_fbe xBar hxBar_εBar)
      have hsq_super : Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ^ 2 ≤
          (c k) ^ 2 * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ Metric.infDist_nonneg hsuper_k 2
      have hqg_x := hqg (x k) hx_δ₀
      have hxd_lt_half :
          (fbeStar f g lTilde (x k + d k)).toReal - (fbeStar f g lTilde xStar).toReal <
            (1 / 2 : ℝ) *
              ((fbeStar f g lTilde (x k)).toReal - (fbeStar f g lTilde xStar).toReal) :=
        calc (fbeStar f g lTilde (x k + d k)).toReal - (fbeStar f g lTilde xStar).toReal
            ≤ lTilde * Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ^ 2 := hdesc_xd
          _ ≤ (lTilde * (c k) ^ 2) * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ 2 := by
              nlinarith only [hlTilde_pos, hsq_super]
          _ < (κ₀ / 2) * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ 2 :=
              mul_lt_mul_of_pos_right hck_lt (sq_pos_of_pos hdist_pos)
          _ ≤ _ := by linarith only [hqg_x]
      have hsel_mem : pgSelectionStar f g lTilde (x k) ∈ pgMap f g lTilde⁻¹ (x k) := by
        have hm : pgSelectionStar f g lTilde (x k) ∈ pgMapStar f g lTilde (x k) :=
          (hsingle (x k) hx_ball0).symm ▸ Set.mem_singleton _
        simpa [pgMapStar_apply] using hm
      have hF_star_le_sel : (fbeStar f g lTilde xStar).toReal ≤
          (compositeObj f g (pgSelectionStar f g lTilde (x k))).toReal := by
        rw [← hF_eq_fbe]
        exact EReal.toReal_le_toReal hF_sel_min (compositeObj_ne_bot f hg_prop xStar)
          (compositeObj_ne_top_iff.2 (mem_effDom_iff.2
            (apply_ne_top_of_mem_highOrderProxOp (mem_pgMap_iff.1 hsel_mem))))
      have hpg_sub := compositeObj_le_forwardBackwardEnvelope_sub hconv hO hdom
        (hfc2.of_le one_le_two) hlip hg_prop hinv_pos (hball_O hx_ball0) hsel_mem
      have hsel_diff : pgSelectionStar f g lTilde (x k) - x k =
          -(lTilde⁻¹ • pgResidualStar f g lTilde (x k)) := by
        rw [pgSelectionStar_apply, pgResidualStar_apply, pgResidual_def,
          smul_inv_smul₀ hinv_pos.ne']; abel
      have hcoef_eq : ((1 - lTilde⁻¹ * L) / (2 * lTilde⁻¹)) *
          ‖pgSelectionStar f g lTilde (x k) - x k‖ ^ 2 =
          ((lTilde⁻¹ - lTilde⁻¹ ^ 2 * L) / 2) * ‖pgResidualStar f g lTilde (x k)‖ ^ 2 := by
        rw [hsel_diff, norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos.le, mul_pow]
        field_simp [hinv_pos.ne']
      rw [hcoef_eq, ← fbeStar_apply] at hpg_sub
      rw [hγ_eq, ← fbeStar_apply, ← fbeStar_apply, ← pgResidualStar_apply]
      linarith only [hxd_lt_half, hF_star_le_sel, hpg_sub]
  have hl0 : l k = 0 := Nat.eq_zero_of_le_zero (hstep.2.2.2.2.2.2.2.2.2.2.2.1.2 hacc0)
  exact ⟨hl0, by rw [hstep.2.2.2.2.2.2.2.2.2.2.2.2, hl0, ssnTrialPoint_zero]⟩

private lemma ssnSubproblemObj_sub_eq_half_inner {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {γTilde τ σ : ℝ} {x dBar : EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsym : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪H u, v⟫ = ⟪u, H v⟫)
    (hnewton : (H + (‖pgResidual f g γTilde x‖ ^ τ * σ) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) dBar +
      hessianShift f γTilde x (pgResidual f g γTilde x) = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    ssnSubproblemObj f g γTilde τ σ x H v - ssnSubproblemObj f g γTilde τ σ x H dBar =
      (1 / 2 : ℝ) * ⟪v - dBar, (H + (‖pgResidual f g γTilde x‖ ^ τ * σ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (v - dBar)⟫ := by
  set G := H + (‖pgResidual f g γTilde x‖ ^ τ * σ) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hG_sym : ∀ a b : EuclideanSpace ℝ (Fin n), ⟪G a, b⟫ = ⟪a, G b⟫ := fun a b ↦ by
    simp only [G, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hsym a b]
  have hq : hessianShift f γTilde x (pgResidual f g γTilde x) = -G dBar :=
    eq_neg_of_add_eq_zero_right hnewton
  rw [ssnSubproblemObj_def, ssnSubproblemObj_def, hq, inner_neg_left, inner_neg_left,
    hG_sym dBar v, hG_sym dBar dBar]
  have hexp : ⟪v - dBar, G (v - dBar)⟫ = ⟪v, G v⟫ - 2 * ⟪dBar, G v⟫ + ⟪dBar, G dBar⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (G dBar) v,
      hG_sym dBar v]; ring
  rw [hexp]; ring

/-- Proposition 5.1: under Assumptions 1–4 and `(C1)`–`(C2)`, eventually
`G_k := H_k + σ_k ‖ℛ_*(x^k)‖^τ I` satisfies `(1/2) σ_k ‖ℛ_*(x^k)‖^τ ‖v‖² ≤ ⟪v, G_k v⟫` and the
constrained Newton step `d^k` solves `G_k d^k + Q_*(x^k) ℛ_*(x^k) = 0`. -/
theorem eventually_gk_newton_eq
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar)
    (hc1 : HasCalmGenHessian O f g lTilde τ xStar)
    (hc2 : HasPosSemidefGenHessian f g lTilde xStar) :
    ∃ kBar : ℕ, ∀ k > kBar,
      (∀ v : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * σ k * ‖pgResidualStar f g lTilde (x k)‖ ^ τ * ‖v‖ ^ 2 ≤
          ⟪v, (H k + (‖pgResidualStar f g lTilde (x k)‖ ^ τ * σ k) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v⟫) ∧
      (H k + (‖pgResidualStar f g lTilde (x k)‖ ^ τ * σ k) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (d k) +
        hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k)) = 0 := by
  have hreg_copy := hreg
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, _, hL, _, _, hlip, _, _, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with
    ⟨_, _, hα, _, hlTilde, hτ0, _, hϱ0, hϱ1, hςLow, _, hσLow, _⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with
    ⟨hx_lim, hxStar_stat, _, ε, hε, κ, hκ, hsubreg, _⟩
  rcases hasCalmGenHessian_iff.1 hc1 with ⟨ε₁, hε₁, κ₁, hκ₁, ρ₁, hρ₁, hcalm⟩
  rcases hasPosSemidefGenHessian_iff.1 hc2 with ⟨δ, hδ, hpsd_set⟩
  obtain ⟨_, hinv_pos, hinv_lt_L, hinvL, _⟩ := inv_lTilde_facts hL hα hlTilde hprox
  have hbdd := isBounded_range_of_tendsto hx_lim
  obtain ⟨ε₀, hε₀, KSel, _, hball_O, hsingle, hsel_lip, _, hres_lip, _, _, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun hbdd hmod (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  obtain ⟨K₁, hK₁⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde hreg_copy hprox hrun hbdd
    hmod
  have hr_star_zero : Tendsto (fun k ↦ ‖pgResidualStar f g lTilde (x k)‖) atTop (𝓝 0) :=
    (tendsto_norm_pgResidual_zero hreg_copy hprox hrun hbdd).congr'
      (eventually_atTop.2 ⟨K₁ + 1, fun k hk ↦ by dsimp; rw [pgResidualStar_apply, (hK₁ k hk).2.1]⟩)
  have hpow1 : Tendsto (fun k ↦ κ₁ * κ ^ ρ₁ * ‖pgResidualStar f g lTilde (x k)‖ ^ (ρ₁ - τ))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.2 hρ₁.1).ne'] using
      (hr_star_zero.rpow_const (Or.inr (sub_pos.2 hρ₁.1).le)).const_mul (κ₁ * κ ^ ρ₁)
  have hpow2 : Tendsto (fun k ↦ (4 / σLow) * ‖pgResidualStar f g lTilde (x k)‖ ^ (1 - τ - ϱ))
      atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : 0 < 1 - τ - ϱ).ne'] using
      (hr_star_zero.rpow_const (Or.inr (by linarith : 0 ≤ 1 - τ - ϱ))).const_mul (4 / σLow)
  let rBall : ℝ := min (ε₀ / 6) (min ε (min ε₁ (δ / 3)))
  have hrBall : 0 < rBall := lt_min (by positivity) (lt_min hε (lt_min hε₁ (by positivity)))
  have hev_all : ∀ᶠ k in atTop,
      K₁ < k ∧ x k ∈ Metric.ball xStar rBall ∧
        κ₁ * κ ^ ρ₁ * ‖pgResidualStar f g lTilde (x k)‖ ^ (ρ₁ - τ) ≤ σLow / 2 ∧
        (4 / σLow) * ‖pgResidualStar f g lTilde (x k)‖ ^ (1 - τ - ϱ) < ςLow :=
    (eventually_gt_atTop K₁).and <| (hx_lim.eventually (Metric.ball_mem_nhds xStar hrBall)).and <|
      ((hpow1.eventually (gt_mem_nhds (half_pos hσLow))).mono fun _ h ↦ h.le).and
      (hpow2.eventually (gt_mem_nhds hςLow))
  obtain ⟨kBar, hkBar⟩ := eventually_atTop.1 hev_all
  refine ⟨kBar, fun k hk ↦ ?_⟩
  rcases hkBar k hk.le with ⟨hk_K₁, hx_ball, hc_pow1, hc_pow2⟩
  have hstep := run_step hrun k
  have hγ_eq : γTilde k = lTilde⁻¹ := (hK₁ k hk_K₁).2.1
  have hx_dist_rBall : ‖x k - xStar‖ < rBall := by
    simpa [dist_eq_norm] using Metric.mem_ball.1 hx_ball
  simp only [rBall, lt_min_iff] at hx_dist_rBall
  rcases hx_dist_rBall with ⟨hx_ball6', hx_ε', hx_ε₁', hx_δ3⟩
  have hx_ball6 : x k ∈ Metric.ball xStar (ε₀ / 6) := Metric.mem_ball.2 (by rwa [dist_eq_norm])
  have hx_ball0 : x k ∈ Metric.ball xStar ε₀ := Metric.ball_subset_ball (by linarith) hx_ball6
  have hx_O : x k ∈ O := hball_O hx_ball0
  have hHk_mem : H k ∈ fbeGenHessian f g lTilde⁻¹ (x k) := hγ_eq ▸ hstep.2.2.2.2.2.2.1
  have hHk_sym : LinearMap.IsSymmetric (H k : _ →ₗ[ℝ] _) := fun u v ↦
    fbeGenHessian_symm_of_pgMap hreg_copy hprox hinv_pos hinv_lt_L hx_O
      (by simpa [pgMapStar_def] using (hK₁ k hk_K₁).2.2.1) (H k) hHk_mem u v
  have hres_single' := res_single_of_pgMap hsingle
  set r_k := pgResidualStar f g lTilde (x k)
  set G_k := H k + (‖r_k‖ ^ τ * σ k) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  by_cases hr0 : r_k = 0
  · have hd0 := dk_eq_zero_of_pgResidualStar_eq_zero hϱ0 hγ_eq hstep.2.2.2.2.2.2.2.2.2.1 hr0
    have hxk_stat : x k ∈ stationarySetStar f g lTilde := by
      rw [mem_stationarySetStar_iff, hres_single' (x k) hx_ball0, mem_singleton_iff]; exact hr0.symm
    have hxk_δ : x k ∈ stationarySetStar f g lTilde ∩ Metric.closedBall xStar δ :=
      ⟨hxk_stat, Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)⟩
    refine ⟨fun v ↦ ?_, by simp [hd0, hr0]⟩
    have hv_eq : ⟪v, G_k v⟫ = ⟪v, H k v⟫ := by simp [G_k, hr0, Real.zero_rpow hτ0.ne']
    rw [hr0, norm_zero, Real.zero_rpow hτ0.ne', mul_zero, zero_mul, hv_eq]
    exact hpsd_set (x k) hxk_δ (H k) hHk_mem v
  · obtain ⟨xBar, hxBar_proj, hxBar_ball0, hxBar_bd, hxBar_dist, _⟩ := proj_ball_facts hε₀
      (min_le_left _ _) hxStar_stat hres_single' hres_lip.continuousOn hx_ball
    have hx_ε₁ : x k ∈ Metric.closedBall xStar ε₁ ∩ O :=
      ⟨Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hx_ε₁'.le), hx_O⟩
    obtain ⟨HBar, hHBar_mem, hHBar_norm⟩ := hcalm (x k) hx_ε₁ xBar hxBar_proj (H k) hHk_mem
    have hxBar_δ : xBar ∈ stationarySetStar f g lTilde ∩ Metric.closedBall xStar δ :=
      ⟨(mem_metricProjSet_iff.1 hxBar_proj).1,
       Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith)⟩
    have hloc_xBar : IsLocallySingleValuedLipschitzAt (pgMap f g lTilde⁻¹) xBar :=
      isLocallySingleValuedLipschitzAt_iff.2 ⟨Metric.ball xStar ε₀,
        Metric.isOpen_ball.mem_nhds hxBar_ball0, KSel, pgSelectionStar f g lTilde,
        fun z hz ↦ by simpa [pgMapStar_apply, pgSelectionStar_apply] using hsingle z hz, hsel_lip⟩
    have hHBar_sym : LinearMap.IsSymmetric (HBar : _ →ₗ[ℝ] _) := fun u v ↦
      fbeGenHessian_symm_of_pgMap hreg_copy hprox hinv_pos hinv_lt_L (hball_O hxBar_ball0)
        hloc_xBar HBar hHBar_mem u v
    have hneg_eig := negPart_minEigenval_le_norm_of_psd (H k) HBar hHk_sym hHBar_sym
      (hpsd_set xBar hxBar_δ HBar hHBar_mem)
    have hdist_sub := subreg_apply hball_O hres_single' hsubreg
      (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hx_ε'.le)) hx_ball0
    have hr_pos : 0 < ‖r_k‖ := norm_pos_iff.2 hr0
    have hneg_le : -minEigenval (H k) hHk_sym ≤ (1 / 2 : ℝ) * σ k * ‖r_k‖ ^ τ := by
      have h1 : -minEigenval (H k) hHk_sym ≤ κ₁ * (κ * ‖r_k‖) ^ ρ₁ :=
        calc -minEigenval (H k) hHk_sym ≤ max (-minEigenval (H k) hHk_sym) 0 := le_max_left _ _
          _ ≤ ‖H k - HBar‖ := hneg_eig
          _ ≤ κ₁ * ‖x k - xBar‖ ^ ρ₁ := hHBar_norm
          _ = κ₁ * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ ρ₁ := by
              rw [norm_sub_rev, hxBar_dist]
          _ ≤ κ₁ * (κ * ‖r_k‖) ^ ρ₁ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow Metric.infDist_nonneg hdist_sub (hτ0.trans hρ₁.1).le) hκ₁.le
      have h2 : κ₁ * (κ * ‖r_k‖) ^ ρ₁ = (κ₁ * κ ^ ρ₁ * ‖r_k‖ ^ (ρ₁ - τ)) * ‖r_k‖ ^ τ := by
        rw [Real.mul_rpow hκ.le (norm_nonneg _), mul_assoc, mul_assoc, ← Real.rpow_add hr_pos,
          sub_add_cancel]
      have h3 := mul_le_mul_of_nonneg_right
        (hc_pow1.trans (div_le_div_of_nonneg_right hstep.2.2.2.2.2.2.2.1.1 zero_le_two))
        (Real.rpow_nonneg hr_pos.le τ)
      linarith only [h1, h2, h3]
    have hG_coerc : ∀ v : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * σ k * ‖r_k‖ ^ τ * ‖v‖ ^ 2 ≤ ⟪v, G_k v⟫ := fun v ↦ by
      have hray := minEigenval_mul_norm_sq_le_inner (H k) hHk_sym v
      have hexp : ⟪v, G_k v⟫ = ⟪v, H k v⟫ + ‖r_k‖ ^ τ * σ k * ‖v‖ ^ 2 := by
        simp only [G_k, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hneg_v := mul_le_mul_of_nonneg_right hneg_le (sq_nonneg ‖v‖)
      linarith only [hray, hexp, hneg_v]
    have hσ_pos : 0 < σ k := hσLow.trans_le hstep.2.2.2.2.2.2.2.1.1
    have hG_inj : Function.Injective G_k := fun u v huv ↦ by
      have hle := hG_coerc (u - v)
      rw [map_sub, huv, sub_self, inner_zero_right] at hle
      have hsq0 := nonpos_of_mul_nonpos_right hle
        (mul_pos (mul_pos (by norm_num) hσ_pos) (Real.rpow_pos_of_pos hr_pos τ))
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
    have hG_lin_inj : Function.Injective
        (G_k : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := hG_inj
    obtain ⟨dBar, hdBar_eq⟩ := LinearMap.injective_iff_surjective.1 hG_lin_inj
      (-hessianShift f lTilde⁻¹ (x k) r_k)
    have hdBar_eq' : G_k dBar = -hessianShift f lTilde⁻¹ (x k) r_k := hdBar_eq
    have hdBar_newton : G_k dBar + hessianShift f lTilde⁻¹ (x k) r_k = 0 := by
      rw [hdBar_eq', neg_add_cancel]
    have hQ_norm : ‖hessianShift f lTilde⁻¹ (x k)‖ ≤ 2 := by
      have h1 := norm_hessianShift_le hO hL.le hinv_pos.le hlip hx_O; linarith only [h1, hinvL]
    have hdBar_norm : ‖dBar‖ ≤ (4 / σLow) * ‖r_k‖ ^ (1 - τ) := by
      by_cases hdBar0 : dBar = 0
      · rw [hdBar0, norm_zero]; positivity
      · have hdBar_pos : 0 < ‖dBar‖ := norm_pos_iff.2 hdBar0
        have hGd : ⟪dBar, G_k dBar⟫ = -⟪dBar, hessianShift f lTilde⁻¹ (x k) r_k⟫ := by
          rw [hdBar_eq', inner_neg_right]
        have hcs : -⟪dBar, hessianShift f lTilde⁻¹ (x k) r_k⟫ ≤
            ‖dBar‖ * ‖hessianShift f lTilde⁻¹ (x k) r_k‖ := by
          rw [← inner_neg_right, ← norm_neg (hessianShift f lTilde⁻¹ (x k) r_k)]
          exact real_inner_le_norm dBar (-hessianShift f lTilde⁻¹ (x k) r_k)
        have hQr := ((hessianShift f lTilde⁻¹ (x k)).le_opNorm r_k).trans
          (mul_le_mul_of_nonneg_right hQ_norm hr_pos.le)
        have h1 : (1 / 2 : ℝ) * σ k * ‖r_k‖ ^ τ * ‖dBar‖ ^ 2 ≤ 2 * ‖r_k‖ * ‖dBar‖ := by
          have := (hG_coerc dBar).trans
            (hGd ▸ hcs.trans (mul_le_mul_of_nonneg_left hQr hdBar_pos.le))
          linarith only [this]
        have h2 : (1 / 2 : ℝ) * σLow * ‖r_k‖ ^ τ * ‖dBar‖ ≤ 2 * ‖r_k‖ := by
          have hσ_le : (1 / 2 : ℝ) * σLow * ‖r_k‖ ^ τ * ‖dBar‖ * ‖dBar‖ ≤
              (1 / 2 : ℝ) * σ k * ‖r_k‖ ^ τ * ‖dBar‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hstep.2.2.2.2.2.2.2.1.1 (Real.rpow_nonneg hr_pos.le τ)
            nlinarith only [this, sq_nonneg ‖dBar‖]
          exact le_of_mul_le_mul_right (hσ_le.trans h1) hdBar_pos
        have hdiv := (le_div_iff₀' (mul_pos (mul_pos (by norm_num) hσLow)
          (Real.rpow_pos_of_pos hr_pos τ))).2 h2
        have hdiv_eq : 2 * ‖r_k‖ / ((1 / 2 : ℝ) * σLow * ‖r_k‖ ^ τ) =
            (4 / σLow) * ‖r_k‖ ^ (1 - τ) := by
          rw [Real.rpow_sub hr_pos, Real.rpow_one]
          field_simp [hσLow.ne', (Real.rpow_pos_of_pos hr_pos τ).ne']; ring
        rwa [hdiv_eq] at hdiv
    have hdBar_ball : dBar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (ς k * ‖pgResidual f g (γTilde k) (x k)‖ ^ ϱ) := by
      rw [hγ_eq, ← pgResidualStar_apply, Metric.mem_closedBall, dist_zero_right]
      have hpow_split : ‖r_k‖ ^ (1 - τ) = ‖r_k‖ ^ (1 - τ - ϱ) * ‖r_k‖ ^ ϱ := by
        rw [← Real.rpow_add hr_pos, sub_add_cancel]
      have hς_lt := hc_pow2.trans_le hstep.2.2.2.2.2.2.2.2.1.1
      calc ‖dBar‖ ≤ (4 / σLow) * ‖r_k‖ ^ (1 - τ) := hdBar_norm
        _ = ((4 / σLow) * ‖r_k‖ ^ (1 - τ - ϱ)) * ‖r_k‖ ^ ϱ := by rw [hpow_split]; ring
        _ ≤ ς k * ‖r_k‖ ^ ϱ := mul_le_mul_of_nonneg_right hς_lt.le (Real.rpow_nonneg hr_pos.le ϱ)
    have hmin_le : ssnSubproblemObj f g lTilde⁻¹ τ (σ k) (x k) (H k) (d k) ≤
        ssnSubproblemObj f g lTilde⁻¹ τ (σ k) (x k) (H k) dBar := by
      simpa [hγ_eq] using isMinOn_iff.1 hstep.2.2.2.2.2.2.2.2.2.2.1 dBar hdBar_ball
    have hdBar_eq_pg : (H k + (‖pgResidual f g lTilde⁻¹ (x k)‖ ^ τ * σ k) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) dBar +
        hessianShift f lTilde⁻¹ (x k) (pgResidual f g lTilde⁻¹ (x k)) = 0 := by
      have h := hdBar_newton; dsimp only [G_k, r_k] at h; rwa [pgResidualStar_apply] at h
    have hcomp := ssnSubproblemObj_sub_eq_half_inner hHk_sym hdBar_eq_pg (d k)
    have hquad_le : (1 / 4 : ℝ) * σ k * ‖r_k‖ ^ τ * ‖d k - dBar‖ ^ 2 ≤ 0 := by
      have hlb := hG_coerc (d k - dBar); rw [← pgResidualStar_apply] at hcomp
      linarith only [hmin_le, hcomp, hlb]
    have hdk_eq : d k = dBar := sub_eq_zero.1 <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      le_antisymm (nonpos_of_mul_nonpos_right hquad_le (mul_pos (mul_pos (by norm_num) hσ_pos)
        (Real.rpow_pos_of_pos hr_pos τ))) (sq_nonneg _)
    exact ⟨hG_coerc, hdk_eq ▸ hdBar_newton⟩

/-- Bridge bound `dist(x^k, 𝒳*) ≤ √(L̃ / κ₀) dist(y^k, 𝒳*)` between the proximal-gradient and
Newton iterate distances to `𝒳*` (`Final_version.tex:875-879`). -/
theorem infDist_x_le_mul_infDist_y
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar) :
    ∃ κ₀ > (0 : ℝ), ∀ᶠ k in atTop,
      Metric.infDist (x k) (stationarySetStar f g lTilde) ≤
        Real.sqrt (lTilde / κ₀) * Metric.infDist (y k) (stationarySetStar f g lTilde) := by
  have hreg_copy := hreg
  have hL := (isCompositeRegular_iff.1 hreg).2.2.2.1
  have hg_prop := (isCompositeRegular_iff.1 hreg).2.2.2.2.2.2.2.2.1
  rcases isPGSSNConstants_iff.1 (run_const hrun) with ⟨_, _, hα, _, hlTilde, _⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with
    ⟨hx_lim, hxStar_stat, _, _, _, _, _, _, εBar, hεBar, hconst_fbe⟩
  obtain ⟨hlTilde_pos, hinv_pos, _, _, hinv_thresh⟩ := inv_lTilde_facts hL hα hlTilde hprox
  obtain ⟨ε₀, hε₀, _, _, hball_O, hsingle, _, _, hres_lip, _, _, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun (isBounded_range_of_tendsto hx_lim) hmod
      (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  obtain ⟨δ₀, hδ₀, κ₀, hκ₀, hqg⟩ :=
    exists_quadGrowth_fbeStar_of_localRegime hreg_copy hprox hrun hmod hlocal
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    simpa using hx_lim.sub (tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_x_sub_y_zero hreg_copy hprox hrun))
  let rProj : ℝ := min (ε₀ / 6) (εBar / 3)
  have hrProj : 0 < rProj := lt_min (by positivity) (by linarith [hεBar.1])
  refine ⟨κ₀, hκ₀, ?_⟩
  filter_upwards [hx_lim.eventually (Metric.closedBall_mem_nhds xStar hδ₀),
    hy_lim.eventually (Metric.ball_mem_nhds xStar hrProj)] with k hx_δ₀ hy_ball
  obtain ⟨yBar, hyBar_proj, _, hyBar_bd, _, _⟩ := proj_ball_facts hε₀ (min_le_left _ _)
    hxStar_stat (res_single_of_pgMap hsingle) hres_lip.continuousOn hy_ball
  have hy_norm : ‖y k - xStar‖ < εBar / 3 := by
    simpa [dist_eq_norm] using (Metric.mem_ball.1 hy_ball).trans_le (min_le_right _ _)
  have hyBar_εBar : yBar ∈ Metric.closedBall xStar εBar ∩ stationarySetStar f g lTilde :=
    ⟨Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hεBar.1]),
     (mem_metricProjSet_iff.1 hyBar_proj).1⟩
  have hy_ball0 : y k ∈ Metric.ball xStar ε₀ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hy_ball
  have hdesc_y := toReal_fbeStar_sub_le_lTilde_mul_infDist_sq hreg_copy hprox hα hlTilde
    (hball_O hy_ball0) hyBar_proj (hconst_fbe yBar hyBar_εBar)
  have hqg_x := hqg (x k) hx_δ₀
  have hF_le_x : (fbeStar f g lTilde (x k)).toReal ≤ (compositeObj f g (x k)).toReal := by
    rw [fbeStar_apply]
    exact toReal_forwardBackwardEnvelope_le_compositeObj f hg_prop hinv_pos hinv_thresh
      (pgSSNRun_x_mem_effDom hrun k)
  have hstep := run_step hrun k
  have hF_le_y : (compositeObj f g (x k)).toReal ≤
      (forwardBackwardEnvelope f g (γ k) (y k)).toReal := by
    have hnn : 0 ≤ (α / 2) * ‖x k - y k‖ ^ 2 := by positivity
    linarith [hstep.2.2.2.1]
  have hγ_le_inv : lTilde⁻¹ ≤ γ k := by
    have h1 : lTilde⁻¹ ≤ 1 / (L + α) := by
      rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    exact h1.trans hstep.2.1.1
  have hfin_y : forwardBackwardEnvelope f g (γ k) (y k) ≠ ⊥ := by
    rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g (hinv_pos.trans_le hγ_le_inv).ne']
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
      highOrderMoreauEnv_ne_bot_of_mem_highOrderProxOp (mem_pgMap_iff.1 hstep.2.2.1)⟩
  have hanti_y : (forwardBackwardEnvelope f g (γ k) (y k)).toReal ≤
      (fbeStar f g lTilde (y k)).toReal := by
    rw [fbeStar_apply]
    exact toReal_forwardBackwardEnvelope_antitone_gamma f g hinv_pos hγ_le_inv hfin_y
      (forwardBackwardEnvelope_ne_top f hg_prop hinv_pos (y k))
  have hsq_le : Metric.infDist (x k) (stationarySetStar f g lTilde) ^ 2 ≤
      (lTilde / κ₀) * Metric.infDist (y k) (stationarySetStar f g lTilde) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hκ₀]; linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_mul (div_nonneg hlTilde_pos.le hκ₀.le),
    Real.sqrt_sq Metric.infDist_nonneg] at hsqrt_le

/-- Theorem 5.1: under Assumptions 1–4 and `(C1)`–`(C3)`, `{d^k}` is a
sequence of `1 + τ`-order superlinear directions, the line search eventually accepts `l_k = 0`
(`y^{k+1} = x^k + d^k`), and `dist(y^k, 𝒳*)` converges to `0` at rate `1 + τ`. -/
theorem superlinear_convergence_of_localRegime
    (hreg : IsCompositeRegular O f g L L₂) (hprox : IsProxRegularObjective g L)
    (hrun : IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
      x y d γ γTilde σ ς H m l)
    (hmod : IsClusterProxModulusBounded f g lTilde x)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hlocal : IsLocalConvergenceRegime O f g lTilde x xStar)
    (hc1 : HasCalmGenHessian O f g lTilde τ xStar)
    (hc2 : HasPosSemidefGenHessian f g lTilde xStar)
    (hc3 : HasOrderSemismoothResidual O f g lTilde τ xStar) :
    (∃ cTilde₁ > (0 : ℝ), ∀ᶠ k in atTop,
      ‖d k‖ ≤ cTilde₁ * Metric.infDist (x k) (stationarySetStar f g lTilde)) ∧
    (∃ cTilde > (0 : ℝ), ∀ᶠ k in atTop,
      Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ≤
        cTilde * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ (1 + τ)) ∧
    IsSuperlinearDirectionSeq x d (stationarySetStar f g lTilde) ∧
    (∃ kBar : ℕ, ∀ k > kBar, l k = 0 ∧ y (k + 1) = x k + d k) ∧
    (∃ cTilde₂ > (0 : ℝ), ∀ᶠ k in atTop,
      Metric.infDist (y (k + 1)) (stationarySetStar f g lTilde) ≤
        cTilde₂ * Metric.infDist (y k) (stationarySetStar f g lTilde) ^ (1 + τ)) := by
  have hreg_copy := hreg
  rcases isCompositeRegular_iff.1 hreg with ⟨hO, _, hdom, hL, _, _, hlip, _, _, _, _⟩
  rcases isPGSSNConstants_iff.1 (run_const hrun) with
    ⟨_, _, hα, _, hlTilde, hτ0, _, hϱ0, _, _, _, hσLow, hσHigh⟩
  rcases isLocalConvergenceRegime_iff.1 hlocal with
    ⟨hx_lim, hxStar_stat, _, ε, hε, κ, hκ, hsubreg, _⟩
  rcases hasOrderSemismoothResidual_iff.1 hc3 with ⟨ε₂, hε₂, κ₂, hκ₂, ρ₂, hρ₂, hsemi⟩
  obtain ⟨hlTilde_pos, hinv_pos, hinv_lt_L, hinvL, _⟩ := inv_lTilde_facts hL hα hlTilde hprox
  have hbdd := isBounded_range_of_tendsto hx_lim
  obtain ⟨ε₀, hε₀, _, KRes, hball_O, hsingle, _, _, hres_lip, hpg_loc, _, _⟩ :=
    exists_ball_locallySingleValued_lipschitz_pgResidualStar_of_mem_seqClusterSet
      hreg_copy hprox hrun hbdd hmod (mem_seqClusterSet_of_tendsto_subseq strictMono_id hx_lim)
  obtain ⟨K₁, hK₁⟩ := eventually_m_eq_zero_and_gammaTilde_eq_inv_lTilde hreg_copy hprox hrun hbdd
    hmod
  obtain ⟨K_eq, hK_eq⟩ := eventually_gk_newton_eq hreg_copy hprox hrun hmod hlocal hc1 hc2
  have hxStar_dom : xStar ∈ effDom g :=
    (toReal_compositeObj_eq_toReal_fbeStar_of_mem_stationarySetStar hreg_copy hprox hα hlTilde
      hxStar_stat).1
  have hprox_loc : IsLocallySingleValuedLipschitzAt (highOrderProxOp g 2 lTilde⁻¹)
      (xStar - lTilde⁻¹ • gradient f xStar) :=
    (isLocallySingleValuedLipschitzAt_pgMap_iff_proxOp hreg_copy (hdom hxStar_dom) hinv_pos
      hinvL).1 (by simpa [pgMapStar_def] using hpg_loc)
  obtain ⟨δ_J, hδ_J, _, _, _, hclarke⟩ := clarkeJacobian_pgResidual_eq_and_symmetric
    hreg_copy hprox hxStar_dom hinv_pos hinv_lt_L hprox_loc
  have hxd_lim : Tendsto (fun k ↦ x k + d k) atTop (𝓝 xStar) := by
    simpa using hx_lim.add (tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_norm_d_zero hreg_copy hprox hrun hbdd))
  have hres_single' := res_single_of_pgMap hsingle
  let rS : ℝ := min (ε₀ / 6) (min ε (min (ε₂ / 3) (min δ_J (1 / 2))))
  have hrS : 0 < rS :=
    lt_min (by positivity) (lt_min hε (lt_min (by positivity) (lt_min hδ_J (by norm_num))))
  have hev_base : ∀ᶠ k in atTop, K₁ < k ∧ K_eq < k ∧ x k ∈ Metric.ball xStar rS ∧
      x k + d k ∈ Metric.closedBall xStar (min ε ε₂) ∩ Metric.ball xStar ε₀ :=
    (eventually_gt_atTop K₁).and <| (eventually_gt_atTop K_eq).and <|
      (hx_lim.eventually (Metric.ball_mem_nhds xStar hrS)).and
      (hxd_lim.eventually (Filter.inter_mem
        (Metric.closedBall_mem_nhds xStar (lt_min hε hε₂)) (Metric.ball_mem_nhds xStar hε₀)))
  let cTilde₁ : ℝ := (2 / σLow) * κ ^ τ * (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) + 1
  have hcTilde₁_nn : 0 ≤ (2 / σLow) * κ ^ τ * (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) :=
    mul_nonneg (mul_nonneg (div_nonneg zero_le_two hσLow.le) (Real.rpow_nonneg hκ.le τ))
      (add_nonneg (mul_nonneg zero_le_two hκ₂.le)
        (mul_nonneg (hσLow.trans hσHigh).le (Real.rpow_nonneg KRes.coe_nonneg τ)))
  have hcTilde₁_pos : 0 < cTilde₁ := by linarith only [hcTilde₁_nn]
  let cTilde : ℝ := κ * (L / (2 * α) + 1) *
    (2 * κ₂ * cTilde₁ ^ (1 + ρ₂) + σHigh * (KRes : ℝ) ^ τ * cTilde₁)
  have hcTilde_pos : 0 < cTilde :=
    mul_pos (mul_pos hκ (by positivity)) (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos two_pos hκ₂) (Real.rpow_pos_of_pos hcTilde₁_pos _))
      (mul_nonneg (mul_nonneg (hσLow.trans hσHigh).le (Real.rpow_nonneg KRes.coe_nonneg τ))
        hcTilde₁_pos.le))
  have hsteps_ev : ∀ᶠ k in atTop,
      ‖d k‖ ≤ cTilde₁ * Metric.infDist (x k) (stationarySetStar f g lTilde) ∧
      Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ≤
        cTilde * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ (1 + τ) := by
    refine hev_base.mono fun k hk ↦ ?_
    rcases hk with ⟨hk_K₁, hk_eq, hx_ball, hxd_mem⟩
    have hstep := run_step hrun k
    have hγ_eq : γTilde k = lTilde⁻¹ := (hK₁ k hk_K₁).2.1
    obtain ⟨hG_coerc, hG_newton⟩ := hK_eq k hk_eq
    set r_k := pgResidualStar f g lTilde (x k)
    set dist_k := Metric.infDist (x k) (stationarySetStar f g lTilde)
    have hx_dist_rS : ‖x k - xStar‖ < rS := by
      simpa [dist_eq_norm] using Metric.mem_ball.1 hx_ball
    simp only [rS, lt_min_iff] at hx_dist_rS
    rcases hx_dist_rS with ⟨hx_ball6', hx_ε', hx_ε₂3, hx_δJ', hx_half⟩
    have hx_ball6 : x k ∈ Metric.ball xStar (ε₀ / 6) := Metric.mem_ball.2 (by rwa [dist_eq_norm])
    have hx_ball0 : x k ∈ Metric.ball xStar ε₀ := Metric.ball_subset_ball (by linarith) hx_ball6
    have hx_O : x k ∈ O := hball_O hx_ball0
    by_cases hr0 : r_k = 0
    · have hd0 := dk_eq_zero_of_pgResidualStar_eq_zero hϱ0 hγ_eq hstep.2.2.2.2.2.2.2.2.2.1 hr0
      have hxk_stat : x k ∈ stationarySetStar f g lTilde := by
        rw [mem_stationarySetStar_iff, hres_single' (x k) hx_ball0, mem_singleton_iff]
        exact hr0.symm
      refine ⟨by rw [hd0, norm_zero]; exact mul_nonneg hcTilde₁_pos.le Metric.infDist_nonneg, ?_⟩
      rw [hd0, add_zero, Metric.infDist_zero_of_mem hxk_stat]
      exact mul_nonneg hcTilde_pos.le (Real.rpow_nonneg Metric.infDist_nonneg _)
    · obtain ⟨xBar, _, hxBar_ball0, hxBar_bd, hxBar_dist, hxBar_r0⟩ := proj_ball_facts
        hε₀ (min_le_left _ _) hxStar_stat hres_single' hres_lip.continuousOn hx_ball
      have hHk_mem : H k ∈ fbeGenHessian f g lTilde⁻¹ (x k) := hγ_eq ▸ hstep.2.2.2.2.2.2.1
      rw [mem_fbeGenHessian_iff] at hHk_mem
      rcases hHk_mem with ⟨Wk, hWk, hHk_eq⟩
      let Jk : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (lTilde⁻¹)⁻¹ • (ContinuousLinearMap.id ℝ _ - Wk.comp (hessianShift f lTilde⁻¹ (x k)))
      have hx_δJ : x k ∈ Metric.closedBall xStar δ_J :=
        Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hx_δJ'.le)
      have hJk_mem : Jk ∈ clarkeJacobian (pgResidualStar f g lTilde) (x k) := by
        rw [pgResidualStar_def, (hclarke (x k) hx_δJ).2.2.2.1]; exact ⟨Wk, hWk, rfl⟩
      have hHk_comp : H k = (hessianShift f lTilde⁻¹ (x k)).comp Jk := by
        rw [hHk_eq, ContinuousLinearMap.comp_smul]
      have hx_ε₂ : x k ∈ Metric.closedBall xStar ε₂ ∩ O :=
        ⟨Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hε₂]), hx_O⟩
      have hxBar_ε₂ : xBar ∈ Metric.closedBall xStar ε₂ ∩ O :=
        ⟨Metric.mem_closedBall.2 (by rw [dist_eq_norm]; linarith), hball_O hxBar_ball0⟩
      have hQ_norm : ‖hessianShift f lTilde⁻¹ (x k)‖ ≤ 2 := by
        have h1 := norm_hessianShift_le hO hL.le hinv_pos.le hlip hx_O; linarith only [h1, hinvL]
      have hr_pos : 0 < ‖r_k‖ := norm_pos_iff.2 hr0
      have hr_le_dist : ‖r_k‖ ≤ (KRes : ℝ) * dist_k := by
        have hlip_k := hres_lip.dist_le_mul (x k) hx_ball0 xBar hxBar_ball0
        rwa [hxBar_r0, dist_zero_right, dist_eq_norm, norm_sub_rev, hxBar_dist] at hlip_k
      have hdist_pos : 0 < dist_k := by
        refine lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ hr0 ?_
        rw [← h0, mul_zero] at hr_le_dist
        exact norm_eq_zero.1 (le_antisymm hr_le_dist (norm_nonneg _))
      have hdist_le_one : dist_k ≤ 1 := (Metric.infDist_le_dist_of_mem hxStar_stat).trans
        (by rw [dist_eq_norm]; linarith only [hx_half])
      have hr_pow_le : ‖r_k‖ ^ τ ≤ (KRes : ℝ) ^ τ * dist_k ^ τ := by
        rw [← Real.mul_rpow KRes.coe_nonneg hdist_pos.le]
        exact Real.rpow_le_rpow (norm_nonneg _) hr_le_dist hτ0.le
      have hσ_pos : 0 < σ k := hσLow.trans_le hstep.2.2.2.2.2.2.2.1.1
      have hσ_le : σ k ≤ σHigh := hstep.2.2.2.2.2.2.2.1.2
      have h1τ_le : 1 + τ ≤ 1 + ρ₂ := by linarith only [hρ₂.1]
      have hsemi_bar := hsemi (x k) hx_ε₂ xBar hxBar_ε₂ Jk hJk_mem
      rw [hxBar_r0, zero_sub] at hsemi_bar
      set G_k := H k + (‖r_k‖ ^ τ * σ k) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
      let w_k : EuclideanSpace ℝ (Fin n) := d k - (xBar - x k)
      let v_k : EuclideanSpace ℝ (Fin n) := -(hessianShift f lTilde⁻¹ (x k) r_k) - G_k (xBar - x k)
      have hGw : G_k w_k = v_k := by
        dsimp only [w_k, v_k]; rw [map_sub, eq_neg_of_add_eq_zero_left hG_newton]
      have hv_eq : v_k = -(hessianShift f lTilde⁻¹ (x k) (r_k + Jk (xBar - x k))) -
          (‖r_k‖ ^ τ * σ k) • (xBar - x k) := by
        dsimp only [v_k, G_k]
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hHk_comp,
          ContinuousLinearMap.comp_apply, map_add]; abel
      have hv_norm : ‖v_k‖ ≤ (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k ^ (1 + τ) := by
        rw [hv_eq]
        have hsemi_neg : ‖r_k + Jk (xBar - x k)‖ ≤ κ₂ * ‖xBar - x k‖ ^ (1 + ρ₂) := by
          rw [← norm_neg, show -(r_k + Jk (xBar - x k)) = -r_k - Jk (xBar - x k) by abel]
          exact hsemi_bar
        have h_t1 : ‖-(hessianShift f lTilde⁻¹ (x k) (r_k + Jk (xBar - x k)))‖ ≤
            2 * κ₂ * dist_k ^ (1 + τ) := by
          rw [norm_neg]
          calc ‖hessianShift f lTilde⁻¹ (x k) (r_k + Jk (xBar - x k))‖
              ≤ ‖hessianShift f lTilde⁻¹ (x k)‖ * ‖r_k + Jk (xBar - x k)‖ :=
                  (hessianShift f lTilde⁻¹ (x k)).le_opNorm _
            _ ≤ 2 * (κ₂ * ‖xBar - x k‖ ^ (1 + ρ₂)) :=
                  mul_le_mul hQ_norm hsemi_neg (norm_nonneg _) zero_le_two
            _ = 2 * κ₂ * dist_k ^ (1 + ρ₂) := by rw [hxBar_dist]; ring
            _ ≤ 2 * κ₂ * dist_k ^ (1 + τ) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge' Metric.infDist_nonneg hdist_le_one
                    (by linarith only [hτ0]) h1τ_le) (by positivity)
        have h_t2 : ‖(‖r_k‖ ^ τ * σ k) • (xBar - x k)‖ ≤
            (σHigh * (KRes : ℝ) ^ τ) * dist_k ^ (1 + τ) := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le τ) hσ_pos.le),
            hxBar_dist]
          calc ‖r_k‖ ^ τ * σ k * dist_k
              ≤ ((KRes : ℝ) ^ τ * dist_k ^ τ) * σHigh * dist_k :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hr_pow_le hσ_le hσ_pos.le
                    (mul_nonneg (Real.rpow_nonneg KRes.coe_nonneg τ)
                      (Real.rpow_nonneg hdist_pos.le τ))) hdist_pos.le
            _ = (σHigh * (KRes : ℝ) ^ τ) * (dist_k ^ τ * dist_k) := by ring
            _ = (σHigh * (KRes : ℝ) ^ τ) * dist_k ^ (1 + τ) := by
                rw [← Real.rpow_add_one hdist_pos.ne', add_comm τ 1]
        exact (norm_sub_le _ _).trans ((add_le_add h_t1 h_t2).trans_eq (by ring))
      have hdist_sub := subreg_apply hball_O hres_single' hsubreg
        (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hx_ε'.le)) hx_ball0
      have hw_norm : ‖w_k‖ ≤ (2 / σLow) * κ ^ τ * (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k := by
        by_cases hw0 : w_k = 0
        · rw [hw0, norm_zero]; exact mul_nonneg hcTilde₁_nn Metric.infDist_nonneg
        · have hw_pos : 0 < ‖w_k‖ := norm_pos_iff.2 hw0
          have hr_lb : dist_k ^ τ / κ ^ τ ≤ ‖r_k‖ ^ τ := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hκ τ), ← Real.mul_rpow hr_pos.le hκ.le]
            exact Real.rpow_le_rpow hdist_pos.le (by linarith only [hdist_sub]) hτ0.le
          have hco := hG_coerc w_k; rw [hGw] at hco
          have hcs := (real_inner_le_norm w_k v_k).trans
            (mul_le_mul_of_nonneg_left hv_norm hw_pos.le)
          have hden_pos : 0 < (1 / 2 : ℝ) * σLow * (dist_k ^ τ / κ ^ τ) :=
            mul_pos (mul_pos (by norm_num) hσLow)
              (div_pos (Real.rpow_pos_of_pos hdist_pos τ) (Real.rpow_pos_of_pos hκ τ))
          have hσ1 : (1 / 2 : ℝ) * σLow * (dist_k ^ τ / κ ^ τ) * ‖w_k‖ ^ 2 ≤
              (1 / 2 : ℝ) * σ k * ‖r_k‖ ^ τ * ‖w_k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
              hstep.2.2.2.2.2.2.2.1.1 (by norm_num)) hr_lb (by positivity)
              (mul_nonneg (by norm_num) hσ_pos.le)) (sq_nonneg _)
          have hmul_le : (1 / 2 : ℝ) * σLow * (dist_k ^ τ / κ ^ τ) * ‖w_k‖ * ‖w_k‖ ≤
              ((2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k ^ (1 + τ)) * ‖w_k‖ := by
            have hsq : ‖w_k‖ ^ 2 = ‖w_k‖ * ‖w_k‖ := sq ‖w_k‖
            linarith only [hσ1, hco, hcs, hsq]
          have hdiv := (le_div_iff₀' hden_pos).2 (le_of_mul_le_mul_right hmul_le hw_pos)
          have hdiv_eq : (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k ^ (1 + τ) /
              ((1 / 2 : ℝ) * σLow * (dist_k ^ τ / κ ^ τ)) =
              (2 / σLow) * κ ^ τ * (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k := by
            rw [add_comm 1 τ, Real.rpow_add_one hdist_pos.ne']
            field_simp [hσLow.ne', (Real.rpow_pos_of_pos hdist_pos τ).ne',
              (Real.rpow_pos_of_pos hκ τ).ne']
          rwa [hdiv_eq] at hdiv
      have hd_norm : ‖d k‖ ≤ cTilde₁ * dist_k := by
        calc ‖d k‖ = ‖w_k + (xBar - x k)‖ := by dsimp only [w_k]; abel_nf
          _ ≤ ‖w_k‖ + ‖xBar - x k‖ := norm_add_le _ _
          _ ≤ (2 / σLow) * κ ^ τ * (2 * κ₂ + σHigh * (KRes : ℝ) ^ τ) * dist_k + dist_k := by
              rw [hxBar_dist]; linarith only [hw_norm]
          _ = cTilde₁ * dist_k := by dsimp only [cTilde₁]; ring
      refine ⟨hd_norm, ?_⟩
      have hsub_xd := subreg_apply hball_O hres_single' hsubreg
        (Metric.closedBall_subset_closedBall (min_le_left _ _) hxd_mem.1) hxd_mem.2
      have hxd_ε₂ : x k + d k ∈ Metric.closedBall xStar ε₂ ∩ O :=
        ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hxd_mem.1, hball_O hxd_mem.2⟩
      have hco_xd := norm_le_one_add_div_mul_norm_hessianShift hreg_copy hα hlTilde hx_O
        (pgResidualStar f g lTilde (x k + d k))
      have hQr_eq : hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k + d k)) =
          hessianShift f lTilde⁻¹ (x k)
            (pgResidualStar f g lTilde (x k + d k) - r_k - Jk (x k + d k - x k)) -
            (‖r_k‖ ^ τ * σ k) • d k := by
        have h0 := hG_newton
        simp only [G_k, add_apply, smul_apply, ContinuousLinearMap.id_apply, hHk_comp,
          ContinuousLinearMap.comp_apply] at h0
        calc hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k + d k))
            = hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k + d k)) -
                (hessianShift f lTilde⁻¹ (x k) (Jk (d k)) +
                  (‖r_k‖ ^ τ * σ k) • d k + hessianShift f lTilde⁻¹ (x k) r_k) := by
              rw [h0, sub_zero]
          _ = hessianShift f lTilde⁻¹ (x k)
                (pgResidualStar f g lTilde (x k + d k) - r_k - Jk (x k + d k - x k)) -
                (‖r_k‖ ^ τ * σ k) • d k := by
              simp only [add_sub_cancel_left, map_sub]; abel
      have hsemi_xd : ‖pgResidualStar f g lTilde (x k + d k) - r_k - Jk (x k + d k - x k)‖ ≤
          κ₂ * ‖d k‖ ^ (1 + ρ₂) := by
        have hs := hsemi (x k) hx_ε₂ (x k + d k) hxd_ε₂ Jk hJk_mem
        simpa only [add_sub_cancel_left] using hs
      have hQr_bd : ‖hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k + d k))‖ ≤
          (2 * κ₂ * cTilde₁ ^ (1 + ρ₂) + σHigh * (KRes : ℝ) ^ τ * cTilde₁) * dist_k ^ (1 + τ) := by
        rw [hQr_eq]
        have h_a : ‖hessianShift f lTilde⁻¹ (x k)
            (pgResidualStar f g lTilde (x k + d k) - r_k - Jk (x k + d k - x k))‖ ≤
            2 * κ₂ * cTilde₁ ^ (1 + ρ₂) * dist_k ^ (1 + τ) :=
          calc _ ≤ ‖hessianShift f lTilde⁻¹ (x k)‖ *
                ‖pgResidualStar f g lTilde (x k + d k) - r_k - Jk (x k + d k - x k)‖ :=
                  (hessianShift f lTilde⁻¹ (x k)).le_opNorm _
            _ ≤ 2 * (κ₂ * ‖d k‖ ^ (1 + ρ₂)) :=
                  mul_le_mul hQ_norm hsemi_xd (norm_nonneg _) zero_le_two
            _ ≤ 2 * (κ₂ * (cTilde₁ * dist_k) ^ (1 + ρ₂)) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd_norm
                    (by linarith only [hτ0, hρ₂.1])) hκ₂.le) zero_le_two
            _ = 2 * κ₂ * cTilde₁ ^ (1 + ρ₂) * dist_k ^ (1 + ρ₂) := by
                rw [Real.mul_rpow hcTilde₁_pos.le hdist_pos.le]; ring
            _ ≤ 2 * κ₂ * cTilde₁ ^ (1 + ρ₂) * dist_k ^ (1 + τ) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge' Metric.infDist_nonneg hdist_le_one
                    (by linarith only [hτ0]) h1τ_le) (by positivity)
        have h_b : ‖(‖r_k‖ ^ τ * σ k) • d k‖ ≤
            (σHigh * (KRes : ℝ) ^ τ * cTilde₁) * dist_k ^ (1 + τ) := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le τ) hσ_pos.le)]
          have hσK_nn : 0 ≤ ((KRes : ℝ) ^ τ * dist_k ^ τ) * σHigh :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg KRes.coe_nonneg τ)
              (Real.rpow_nonneg hdist_pos.le τ)) (hσLow.trans hσHigh).le
          calc ‖r_k‖ ^ τ * σ k * ‖d k‖
              ≤ ((KRes : ℝ) ^ τ * dist_k ^ τ) * σHigh * (cTilde₁ * dist_k) :=
                  mul_le_mul (mul_le_mul hr_pow_le hσ_le hσ_pos.le
                    (mul_nonneg (Real.rpow_nonneg KRes.coe_nonneg τ)
                      (Real.rpow_nonneg hdist_pos.le τ))) hd_norm (norm_nonneg _) hσK_nn
            _ = (σHigh * (KRes : ℝ) ^ τ * cTilde₁) * (dist_k ^ τ * dist_k) := by ring
            _ = (σHigh * (KRes : ℝ) ^ τ * cTilde₁) * dist_k ^ (1 + τ) := by
                rw [← Real.rpow_add_one hdist_pos.ne', add_comm τ 1]
        exact (norm_sub_le _ _).trans ((add_le_add h_a h_b).trans_eq (by ring))
      calc Metric.infDist (x k + d k) (stationarySetStar f g lTilde)
          ≤ κ * ‖pgResidualStar f g lTilde (x k + d k)‖ := hsub_xd
        _ ≤ κ * ((L / (2 * α) + 1) *
              ‖hessianShift f lTilde⁻¹ (x k) (pgResidualStar f g lTilde (x k + d k))‖) :=
            mul_le_mul_of_nonneg_left hco_xd hκ.le
        _ ≤ cTilde * dist_k ^ (1 + τ) := by
            have hLα : 0 ≤ L / (2 * α) + 1 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hQr_bd (mul_nonneg hκ.le hLα)
            simpa only [cTilde, mul_assoc] using hmul
  have hstep1_ev : ∀ᶠ k in atTop,
      ‖d k‖ ≤ cTilde₁ * Metric.infDist (x k) (stationarySetStar f g lTilde) :=
    hsteps_ev.mono fun _ h ↦ h.1
  have hstep2_ev : ∀ᶠ k in atTop,
      Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ≤
        cTilde * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ (1 + τ) :=
    hsteps_ev.mono fun _ h ↦ h.2
  have hdist_zero : Tendsto (fun k ↦ Metric.infDist (x k) (stationarySetStar f g lTilde))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_le_dist_of_mem hxStar_stat) (tendsto_iff_dist_tendsto_zero.1 hx_lim)
  have hsuper : IsSuperlinearDirectionSeq x d (stationarySetStar f g lTilde) := by
    refine isSuperlinearDirectionSeq_iff.2 ⟨fun k ↦ cTilde *
      Metric.infDist (x k) (stationarySetStar f g lTilde) ^ τ, ?_, ?_⟩
    · simpa [Real.zero_rpow hτ0.ne'] using (hdist_zero.rpow_const (Or.inr hτ0.le)).const_mul cTilde
    · refine hstep2_ev.mono fun k hk ↦ hk.trans_eq ?_
      by_cases h0 : Metric.infDist (x k) (stationarySetStar f g lTilde) = 0
      · simp [h0, Real.zero_rpow (by linarith only [hτ0] : (1 + τ) ≠ 0)]
      · rw [add_comm 1 τ, Real.rpow_add_one h0]; ring
  obtain ⟨kBar, hkBar⟩ := eventually_unit_ssnStep hreg_copy hprox hrun hmod hlocal hsuper
  obtain ⟨κ₀, hκ₀, hxy_ev⟩ := infDist_x_le_mul_infDist_y hreg_copy hprox hrun hmod hlocal
  let cTilde₂ : ℝ := cTilde * (Real.sqrt (lTilde / κ₀)) ^ (1 + τ)
  have hcTilde₂_pos : 0 < cTilde₂ :=
    mul_pos hcTilde_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (div_pos hlTilde_pos hκ₀)) _)
  have hy_rate : ∀ᶠ k in atTop,
      Metric.infDist (y (k + 1)) (stationarySetStar f g lTilde) ≤
        cTilde₂ * Metric.infDist (y k) (stationarySetStar f g lTilde) ^ (1 + τ) := by
    filter_upwards [eventually_gt_atTop kBar, hstep2_ev, hxy_ev] with k hk hxd hxy
    have hrpow := Real.rpow_le_rpow (z := 1 + τ) Metric.infDist_nonneg hxy (by linarith only [hτ0])
    rw [Real.mul_rpow (Real.sqrt_nonneg _) Metric.infDist_nonneg] at hrpow
    calc Metric.infDist (y (k + 1)) (stationarySetStar f g lTilde)
        ≤ cTilde * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ (1 + τ) := by
          simpa only [(hkBar k hk).2] using hxd
      _ ≤ cTilde * (Real.sqrt (lTilde / κ₀) ^ (1 + τ) *
            Metric.infDist (y k) (stationarySetStar f g lTilde) ^ (1 + τ)) :=
          mul_le_mul_of_nonneg_left hrpow hcTilde_pos.le
      _ = cTilde₂ * Metric.infDist (y k) (stationarySetStar f g lTilde) ^ (1 + τ) := by
          dsimp only [cTilde₂]; ring
  exact ⟨⟨cTilde₁, hcTilde₁_pos, hstep1_ev⟩, ⟨cTilde, hcTilde_pos, hstep2_ev⟩, hsuper,
    ⟨kBar, hkBar⟩, ⟨cTilde₂, hcTilde₂_pos, hy_rate⟩⟩

end Section5Main

end Papers.arxiv_2509_05765
