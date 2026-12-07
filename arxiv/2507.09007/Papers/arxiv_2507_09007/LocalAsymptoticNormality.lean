module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.BernsteinVonMises

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic

/-!
# Uniform Local Asymptotic Normality, MLE Consistency, and Deviance Expansions

This module develops uniform local asymptotic normality (LAN), global MLE existence and
$\sqrt{n}$-consistency, linear MLE expansion, and Wilks deviance quadratic approximations under
single-observation regularity conditions (`IsRegularIIDModel`) without twice differentiability:

1. **Local log-likelihood ratio and quadratic algebra**: `localLogLikRatio`, `lanQuadApprox`,
   `exists_closedBall_subset_ball_of_isCompact`, `exists_fisherInfo_quad_bounds`, and
   `lanQuadApprox_complete_square`.
2. **Uniform score and efficient-score tightness**: `measureReal_iid_norm_score_sum_ge_le` and
   `measureReal_iid_norm_efficientScoreSeq_ge_le`.
3. **Uniform LAN on local balls**: `tendsto_unif_lan_ball`.
4. **Global MLE existence, `√n`-consistency, linear expansion, and quadratic deviance**:
   `tendsto_unif_mle_ball_and_exists`, `tendsto_unif_sqrt_mle_tight_ball`,
   `tendsto_unif_deviance_and_mle_linear_ball`, `tendsto_unif_mle_exists_and_close_compact`,
   `tendsto_unif_sampleDeviance_sub_whitened_score`,
   `tendsto_prob_sqrt_mle_sub_efficientScoreSeq`, and `tendsto_prob_sampleDeviance_local_shift`.

## Main declarations

- `Papers.arxiv_2507_09007.localLogLikRatio`, `Papers.arxiv_2507_09007.lanQuadApprox`
- `Papers.arxiv_2507_09007.tendsto_unif_lan_ball`
- `Papers.arxiv_2507_09007.tendsto_unif_mle_ball_and_exists`
- `Papers.arxiv_2507_09007.tendsto_unif_sqrt_mle_tight_ball`
- `Papers.arxiv_2507_09007.tendsto_unif_deviance_and_mle_linear_ball`
- `Papers.arxiv_2507_09007.tendsto_unif_mle_exists_and_close_compact`
- `Papers.arxiv_2507_09007.tendsto_unif_sampleDeviance_sub_whitened_score`
- `Papers.arxiv_2507_09007.tendsto_prob_sqrt_mle_sub_efficientScoreSeq`
- `Papers.arxiv_2507_09007.tendsto_prob_sampleDeviance_local_shift`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.3.2, Theorem 3 (`imreview.tex:523-536`): uniform LAN, MLE
  existence and $\sqrt{n}$-consistency, linear expansion of `mleSeq`, and Wilks deviance quadratic
  expansion under first-order regularity `IsRegularIIDModel`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Local Log-Likelihood Ratio, Quadratic Algebra, and Compact Helpers -/

section LocalDefsAndHelpers

variable {Z : Type*} {d : ℕ}

/-- Local log-likelihood ratio around `θ` at scaled offset `u`:
`Λ_n(θ, u, w) = ℓ_n(w, θ + n⁻¹/² u) - ℓ_n(w, θ)`. -/
def localLogLikRatio (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (w : Fin n → Z) : ℝ :=
  sampleLogLik p n (θ + ((n : ℝ).sqrt)⁻¹ • u) w - sampleLogLik p n θ w

/-- Unfolding formula for `localLogLikRatio`. -/
lemma localLogLikRatio_def (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) :
    localLogLikRatio p n θ u =
      fun w ↦ sampleLogLik p n (θ + ((n : ℝ).sqrt)⁻¹ • u) w - sampleLogLik p n θ w := by rfl

/-- Pointwise evaluation of `localLogLikRatio`. -/
@[simp, grind =]
lemma localLogLikRatio_apply (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (w : Fin n → Z) :
    localLogLikRatio p n θ u w =
      sampleLogLik p n (θ + ((n : ℝ).sqrt)⁻¹ • u) w - sampleLogLik p n θ w := by rfl

/-- Quadratic LAN expansion `⟪u, n⁻¹/² ∑ s_θ(w_i)⟫ - (1 / 2) ⟪u, I_θ u⟫`. -/
def lanQuadApprox (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (w : Fin n → Z) : ℝ :=
  ⟪u, ((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, score θ (w i)⟫ -
    (1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫

/-- Unfolding formula for `lanQuadApprox`. -/
lemma lanQuadApprox_def (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) :
    lanQuadApprox score fisherInfo n θ u =
      fun w ↦ ⟪u, ((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, score θ (w i)⟫ -
        (1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫ := by rfl

/-- Pointwise evaluation of `lanQuadApprox`. -/
@[simp, grind =]
lemma lanQuadApprox_apply (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (θ u : EuclideanSpace ℝ (Fin d)) (w : Fin n → Z) :
    lanQuadApprox score fisherInfo n θ u w =
      ⟪u, ((n : ℝ).sqrt)⁻¹ • ∑ i : Fin n, score θ (w i)⟫ -
        (1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫ := by rfl

/-- Any compact subset `K` of an open ball `Metric.ball θ_star r` (`r > 0`) admits a uniform
margin `ρ > 0` such that `closedBall θ ρ ⊆ ball θ_star r` for every `θ ∈ K`. -/
lemma exists_closedBall_subset_ball_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {θ_star : E} {r : ℝ} (hr : 0 < r) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Metric.ball θ_star r) :
    ∃ ρ > 0, ∀ θ ∈ K, Metric.closedBall θ ρ ⊆ Metric.ball θ_star r := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨r / 2, half_pos hr, fun _ h ↦ False.elim h⟩
  · obtain ⟨θ_m, hθ_m, hmax⟩ :=
      hK_comp.exists_isMaxOn hK_ne (continuous_id.dist continuous_const).continuousOn
    have hm_lt : dist θ_m θ_star < r := Metric.mem_ball.mp (hK_sub hθ_m)
    refine ⟨(r - dist θ_m θ_star) / 2, half_pos (sub_pos.mpr hm_lt), fun θ hθ y hy ↦ ?_⟩
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
    calc dist y θ_star ≤ dist y θ + dist θ θ_star := dist_triangle y θ θ_star
      _ ≤ (r - dist θ_m θ_star) / 2 + dist θ_m θ_star := add_le_add hy (hmax hθ)
      _ < r := by linarith

variable [MeasurableSpace Z]
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Uniform upper and lower quadratic-form bounds for `fisherInfo θ` on a compact `K ⊆ TT`. -/
lemma exists_fisherInfo_quad_bounds
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∀ θ ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      c₀ * ‖v‖ ^ 2 ≤ ⟪v, (fisherInfo θ).toEuclideanLin v⟫ ∧
        ‖(fisherInfo θ).toEuclideanLin v‖ ≤ C₀ * ‖v‖ := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ :=
    exists_inv_fisherInfo_opNorm_bound hreg hK_sub hK_comp
  have hcont : ContinuousOn (fun θ ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)‖) K :=
    fun θ hθ ↦ (continuous_norm.comp
      (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ))).continuousAt.tendsto.comp
      ((hreg.continuousOn_fisherInfo θ (hK_sub hθ)).mono hK_sub)
  obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn hcont).bddAbove
  refine ⟨C_inv⁻¹, inv_pos.mpr hC_inv_pos, max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1),
    fun θ hθ v ↦ ⟨?_, ?_⟩⟩
  · have hI : (fisherInfo θ).PosDef := hreg.posDef_fisherInfo θ (hK_sub hθ)
    let w : EuclideanSpace ℝ (Fin d) := (CFC.sqrt (fisherInfo θ)).toEuclideanLin v
    have hw_inv : ((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin w = v := by
      dsimp [w]
      have hmul : (CFC.sqrt (fisherInfo θ))⁻¹ * CFC.sqrt (fisherInfo θ) = 1 :=
        hI.inv_cfc_sqrt_mul_cfc_sqrt
      ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]
    have hw_sq : ‖w‖ ^ 2 = ⟪v, (fisherInfo θ).toEuclideanLin v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
        (CFC.sqrt (fisherInfo θ)) (1 : Matrix (Fin d) (Fin d) ℝ) v
      have h1v (y : EuclideanSpace ℝ (Fin d)) :
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by simp
      have hct : (CFC.sqrt (fisherInfo θ))ᴴ = CFC.sqrt (fisherInfo θ) :=
        hI.posDef_cfc_sqrt.isHermitian.eq
      have hsq : CFC.sqrt (fisherInfo θ) * CFC.sqrt (fisherInfo θ) = fisherInfo θ :=
        CFC.sqrt_mul_sqrt_self (fisherInfo θ) hI.posSemidef.nonneg
      simpa only [w, h1v, hct, Matrix.mul_one, hsq] using h1
    have hnorm_v : ‖v‖ ≤ Real.sqrt C_inv * ‖w‖ := by rw [← hw_inv]; exact (hC_inv θ hθ).2 w
    have hsq_le : ‖v‖ ^ 2 ≤ C_inv * ⟪v, (fisherInfo θ).toEuclideanLin v⟫ := by
      calc ‖v‖ ^ 2 ≤ (Real.sqrt C_inv * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2
        _ = C_inv * ‖w‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC_inv_pos.le]
        _ = C_inv * ⟪v, (fisherInfo θ).toEuclideanLin v⟫ := by rw [hw_sq]
    calc C_inv⁻¹ * ‖v‖ ^ 2 ≤ C_inv⁻¹ * (C_inv * ⟪v, (fisherInfo θ).toEuclideanLin v⟫) :=
          mul_le_mul_of_nonneg_left hsq_le (inv_pos.mpr hC_inv_pos).le
      _ = ⟪v, (fisherInfo θ).toEuclideanLin v⟫ := by field_simp [hC_inv_pos.ne']
  · have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)‖ ≤ max B 1 :=
      (hB (mem_image_of_mem _ hθ)).trans (le_max_left B 1)
    exact (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)) v).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v))

/-- Algebraic square-completion identity for `lanQuadApprox` at positive-definite `fisherInfo θ`:
`2 * lanQuadApprox ... = ‖(CFC.sqrt (I_θ))⁻¹ U_n‖² - ⟪u - Δ_n, I_θ (u - Δ_n)⟫`. -/
lemma lanQuadApprox_complete_square
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ TT) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (w : Fin (n + 1) → Z) :
    let U : EuclideanSpace ℝ (Fin d) := ((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)
    let Δ : EuclideanSpace ℝ (Fin d) := efficientScoreSeq score fisherInfo (n + 1) θ w
    2 * lanQuadApprox score fisherInfo (n + 1) θ u w =
      ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2 -
        ⟪u - Δ, (fisherInfo θ).toEuclideanLin (u - Δ)⟫ := by
  intro U Δ
  have hI : (fisherInfo θ).PosDef := hreg.posDef_fisherInfo θ hθ
  have hmul : fisherInfo θ * (fisherInfo θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hI.det_pos.ne')
  have hIΔ : (fisherInfo θ).toEuclideanLin Δ = U := by
    dsimp [Δ]; rw [efficientScoreSeq_def]; ext a
    simp only [U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, WithLp.toLp_ofLp, Nat.cast_add, Nat.cast_one]
  have hsymm : ⟪Δ, (fisherInfo θ).toEuclideanLin u⟫ = ⟪u, (fisherInfo θ).toEuclideanLin Δ⟫ := by
    have hadj := LinearMap.adjoint_inner_right ((fisherInfo θ).toEuclideanLin) Δ u
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hI.isHermitian.eq] at hadj
    exact hadj.trans (real_inner_comm _ _)
  have hmah : ⟪Δ, U⟫ = ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2 := by
    have hU_eq : (((n + 1 : ℕ) : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i) = U := by
      simp [U, Nat.cast_add, Nat.cast_one]
    dsimp [Δ]; rw [efficientScoreSeq_def, hU_eq, ← mahalanobisForm_eq_norm_sq_inv_cfcSqrt hI,
      mahalanobisForm_def, real_inner_comm]
  rw [lanQuadApprox_apply, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm, hIΔ]
  have hU_eq' : (((n + 1 : ℕ) : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i) = U := by
    simp [U, Nat.cast_add, Nat.cast_one]
  rw [hU_eq', ← hmah]; ring

end LocalDefsAndHelpers

/-! ### 2. Uniform Score and Efficient-Score Tightness -/

section UniformScoreTightness

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Uniform second-moment Chebyshev tail bound on the normalized score sum over compact `K ⊆ TT`.
-/
lemma measureReal_iid_norm_score_sum_ge_le
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) :
    ∃ C_sc ≥ 0, ∀ θ ∈ K, ∀ (n : ℕ) {M : ℝ}, 0 < M →
      (iidLaw P (n + 1) θ).real
        {w : Fin (n + 1) → Z |
          M ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)‖} ≤
        C_sc / M ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨0, le_rfl, fun θ hθ n M hM ↦ ?_⟩
    let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθ)
    have hemp : {w : Fin (n + 1) → Z |
        M ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)‖} = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ by
        have hz : ((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i) = 0 :=
          Subsingleton.elim _ 0
        rw [Set.mem_ofPred_eq, hz, norm_zero] at hw; linarith
    rw [hemp, measureReal_empty, zero_div]
  · have hcont : ContinuousOn (fun θ ↦ ∑ a : Fin d, fisherInfo θ a a) K :=
      continuousOn_finsetSum Finset.univ fun a _ ↦
        (Continuous.matrix_elem continuous_id a a).comp_continuousOn
          (hreg.continuousOn_fisherInfo.mono hK_sub)
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨B, hB⟩ := (hK_comp.image_of_continuousOn hcont).bddAbove
      let C_tr : ℝ := max B 0
      refine ⟨(d : ℝ) ^ 2 * C_tr, by positivity, fun θ hθ n M hM ↦ ?_⟩
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθ)
      have hLp := memLp_two_score_of_mem_compact hreg hK_sub hK_comp hθ
      have htr_le : ∑ a : Fin d, fisherInfo θ a a ≤ C_tr :=
        (hB (mem_image_of_mem _ hθ)).trans (le_max_left B 0)
      have hdiag_nn (a : Fin d) : 0 ≤ fisherInfo θ a a := by
        rw [← cov_score_apply hreg hK_sub hK_comp hθ a a]
        exact integral_nonneg fun z ↦ mul_self_nonneg _
      have hdiag_le (a : Fin d) : fisherInfo θ a a ≤ C_tr :=
        (Finset.single_le_sum (fun b _ ↦ hdiag_nn b) (Finset.mem_univ a)).trans htr_le
      have hsub : {w : Fin (n + 1) → Z |
            M ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)‖} ⊆
          ⋃ a : Fin d, {w : Fin (n + 1) → Z |
            (M / Real.sqrt d) / (n + 1 : ℝ).sqrt ≤
              |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), (score θ (w i)).ofLp a -
                ∫ z, (score θ z).ofLp a ∂(P θ)|} := by
        intro w hw; simp only [Set.mem_ofPred_eq, mem_iUnion] at hw ⊢
        have hsq : M ^ 2 ≤
            ∑ a : Fin d, (((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a) ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq]; exact pow_le_pow_left₀ hM.le hw 2
        by_contra hnot; push Not at hnot
        have hmean (a : Fin d) : ∫ z, (score θ z).ofLp a ∂(P θ) = 0 := by
          simpa [EuclideanSpace.proj, hreg.integral_score_eq_zero θ (hK_sub hθ)] using
            (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hLp.integrable one_le_two)
        have hcoord (a : Fin d) :
            |(((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a)| < M / Real.sqrt d := by
          have ha := hnot a; rw [hmean a, sub_zero] at ha
          have hpos_r : (0 : ℝ) < (n + 1 : ℝ).sqrt := by positivity
          have heq : ((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i)).ofLp a) =
              (n + 1 : ℝ).sqrt * ((n + 1 : ℝ)⁻¹ * ∑ i, (score θ (w i)).ofLp a) := by
            have hsum_ofLp : (∑ i : Fin (n + 1), score θ (w i)).ofLp =
                ∑ i : Fin (n + 1), (score θ (w i)).ofLp := by rw [WithLp.ofLp_sum]
            rw [PiLp.smul_apply, smul_eq_mul, hsum_ofLp, Finset.sum_apply]
            have hsqn : (n + 1 : ℝ).sqrt * (n + 1 : ℝ)⁻¹ = ((n + 1 : ℝ).sqrt)⁻¹ := by
              have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
              calc (n + 1 : ℝ).sqrt * (n + 1 : ℝ)⁻¹
                  = (n + 1 : ℝ).sqrt * ((n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt)⁻¹ := by
                      rw [Real.mul_self_sqrt hpos.le]
                _ = ((n + 1 : ℝ).sqrt)⁻¹ := by field_simp [hpos_r.ne']
            rw [← mul_assoc, hsqn]
          rw [heq, abs_mul, abs_of_pos hpos_r]
          calc (n + 1 : ℝ).sqrt * |(n + 1 : ℝ)⁻¹ * ∑ i, (score θ (w i)).ofLp a|
              < (n + 1 : ℝ).sqrt * ((M / Real.sqrt d) / (n + 1 : ℝ).sqrt) :=
                mul_lt_mul_of_pos_left ha hpos_r
            _ = M / Real.sqrt d := by field_simp [hpos_r.ne']
        have hterm (a : Fin d) :
            (((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a) ^ 2 < M ^ 2 / (d : ℝ) := by
          have hb := abs_lt.mp (hcoord a)
          have hsq1 : (((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a) ^ 2 <
              (M / Real.sqrt d) ^ 2 :=
            sq_lt_sq' (by linarith [hb.1]) (by linarith [hb.2])
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact hsq1.trans_eq (by rw [div_pow, Real.sq_sqrt hd_nn])
        let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
        have hlt_sum : ∑ a : Fin d,
            (((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a) ^ 2 < M ^ 2 := by
          calc ∑ a : Fin d, (((((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))).ofLp a) ^ 2
              < ∑ _ : Fin d, (M ^ 2 / (d : ℝ)) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hterm a
            _ = M ^ 2 := by
                have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_ne]
        linarith
      refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
      have hterm_le (a : Fin d) (_ : a ∈ Finset.univ) :
          (iidLaw P (n + 1) θ).real
            {w : Fin (n + 1) → Z |
              (M / Real.sqrt d) / (n + 1 : ℝ).sqrt ≤
                |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), (score θ (w i)).ofLp a -
                  ∫ z, (score θ z).ofLp a ∂(P θ)|} ≤
            (d : ℝ) * C_tr / M ^ 2 := by
        have hmeas_a : Measurable fun z ↦ (score θ z).ofLp a :=
          (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp
            (hreg.measurable_score θ (hK_sub hθ))
        have hsq_int : Integrable (fun z ↦ ((score θ z).ofLp a) ^ 2) (P θ) :=
          (memLp_two_iff_integrable_sq hmeas_a.aestronglyMeasurable).mp
            ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hLp)
        have hsq_le : ∫ z, ((score θ z).ofLp a) ^ 2 ∂(P θ) ≤ C_tr := by
          simpa only [sq] using
            (cov_score_apply hreg hK_sub hK_comp hθ a a).trans_le (hdiag_le a)
        have ht_pos : 0 < (M / Real.sqrt d) / (n + 1 : ℝ).sqrt := by
          have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos; positivity
        rw [iidLaw_def]
        refine (measureReal_iid_avg_sub_integral_ge_le hmeas_a hsq_int hsq_le n ht_pos).trans_eq ?_
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [max_eq_left (by positivity : 0 ≤ C_tr), div_pow, div_pow, Real.sq_sqrt hd_nn,
          Real.sq_sqrt hn_pos.le]
        field_simp [hd_ne, hn_pos.ne', hM.ne']
      calc ∑ a ∈ Finset.univ, (iidLaw P (n + 1) θ).real _
          ≤ ∑ _ ∈ Finset.univ, ((d : ℝ) * C_tr / M ^ 2) := Finset.sum_le_sum hterm_le
        _ = (d : ℝ) ^ 2 * C_tr / M ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Uniform second-moment tail bound on `‖efficientScoreSeq score fisherInfo (n + 1) θ w‖` over
compact `K ⊆ TT`. -/
lemma measureReal_iid_norm_efficientScoreSeq_ge_le
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub : K ⊆ TT) (hK_comp : IsCompact K) :
    ∃ C_eff ≥ 0, ∀ θ ∈ K, ∀ (n : ℕ) {M : ℝ}, 0 < M →
      (iidLaw P (n + 1) θ).real
        {w : Fin (n + 1) → Z | M ≤ ‖efficientScoreSeq score fisherInfo (n + 1) θ w‖} ≤
        C_eff / M ^ 2 := by
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ :=
    exists_inv_fisherInfo_opNorm_bound hreg hK_sub hK_comp
  obtain ⟨C_sc, _, hsc⟩ := measureReal_iid_norm_score_sum_ge_le hreg hK_sub hK_comp
  refine ⟨C_inv ^ 2 * C_sc, by positivity, fun θ hθ n M hM ↦ ?_⟩
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθ)
  have hsub : {w : Fin (n + 1) → Z | M ≤ ‖efficientScoreSeq score fisherInfo (n + 1) θ w‖} ⊆
      {w : Fin (n + 1) → Z |
        M / C_inv ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)‖} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [efficientScoreSeq_def, ← Matrix.toEuclideanCLM_apply] at hw
    simp only [Nat.cast_add, Nat.cast_one] at hw
    have hop := (ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfo θ)⁻¹)
      (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i))).trans
      (mul_le_mul_of_nonneg_right (hC_inv θ hθ).1 (norm_nonneg _))
    exact (div_le_iff₀' hC_inv_pos).mpr (hw.trans hop)
  exact (measureReal_mono hsub).trans ((hsc θ hθ n (by positivity)).trans_eq (by
    rw [div_pow]; field_simp [hC_inv_pos.ne', hM.ne']))

end UniformScoreTightness

/-! ### 3. Uniform Local Asymptotic Normality on Local Balls -/

section UniformLAN

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **Uniform Local Asymptotic Normality (LAN)** on a compact subset `K ⊆ ball θ_star r`
(`closedBall θ_star r ⊆ TT`): uniformly over `θ ∈ K` and `u ∈ closedBall 0 R`, the remainder
`|localLogLikRatio p (n + 1) θ u w - lanQuadApprox score fisherInfo (n + 1) θ u w|` converges to
`0` in `iidLaw P (n + 1) θ`-probability. -/
theorem tendsto_unif_lan_ball
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.closedBall θ_star r ⊆ TT)
    {M : Z → ℝ} {C_M C_exp : ℝ}
    (hM_meas : Measurable M) (hM_nn : ∀ z, 0 ≤ M z) (hC_exp : 0 ≤ C_exp)
    (hM_sq : ∀ θ ∈ Metric.closedBall θ_star r,
      Integrable (fun z ↦ (M z) ^ 2) (P θ) ∧ ∫ z, (M z) ^ 2 ∂(P θ) ≤ C_M)
    (hlip : ∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
      ‖score θ₁ z - score θ₂ z‖ ≤ M z * ‖θ₁ - θ₂‖)
    (hexp : ∀ θ ∈ Metric.closedBall θ_star r, ∀ ϑ ∈ Metric.closedBall θ_star r,
      ‖(∫ z, (score ϑ z - score θ z) ∂(P θ)) + (fisherInfo θ).toEuclideanLin (ϑ - θ)‖ ≤
        C_exp * ‖ϑ - θ‖ ^ 2)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_ball : K ⊆ Metric.ball θ_star r) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ε ≤ |localLogLikRatio p (n + 1) θ u w -
          lanQuadApprox score fisherInfo (n + 1) θ u w|}) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp only [Set.image_empty, Real.sSup_empty, tendsto_const_nhds]
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_closedBall_subset_ball_of_isCompact hr_pos hK_comp hK_ball
  let B_M : ℝ := Real.sqrt (max C_M 0) + 1
  have hB_M_pos : 0 < B_M := by positivity
  let δ_net : ℝ := ε / (6 * B_M * (R + 1) + 1)
  have hδ_pos : 0 < δ_net := by positivity
  obtain ⟨s_net, hs_cov_raw⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).elim_finite_subcover
      (fun c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ↦ Metric.ball c.1 δ_net)
      (fun _ ↦ Metric.isOpen_ball)
      (fun u hu ↦ mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self hδ_pos⟩)
  classical
  have hs_cov : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∃ c ∈ s_net, ‖u - c.1‖ < δ_net := fun u hu ↦ by
    obtain ⟨c, hc_iU⟩ := mem_iUnion.mp (hs_cov_raw hu)
    obtain ⟨hc_mem, hdist⟩ := mem_iUnion.mp hc_iU
    exact ⟨c, hc_mem, by simpa [dist_eq_norm] using hdist⟩
  let C_num : ℝ := max C_M 0 + (s_net.card : ℝ) * (R ^ 4 * max C_M 0 / (ε / 3) ^ 2)
  have hdom : Tendsto (fun n : ℕ ↦ C_num / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hN_ev : ∀ᶠ n : ℕ in atTop,
      R / (n + 1 : ℝ).sqrt ≤ ρ ∧ C_exp * R ^ 3 / (n + 1 : ℝ).sqrt < ε / 3 := by
    have hsqrt : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ).sqrt)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    have h1 : Tendsto (fun n : ℕ ↦ R / (n + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsqrt
    have h2 : Tendsto (fun n : ℕ ↦ C_exp * R ^ 3 / (n + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hsqrt
    exact (h1.eventually (Iic_mem_nhds hρ_pos)).and (h2.eventually (gt_mem_nhds (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun n ↦ le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨θ, hθK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem))) ?_
  filter_upwards [hN_ev] with n ⟨hn_rad, hn_bias⟩
  refine csSup_le (hK_ne.image _) ?_
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  have hθ_ball : θ ∈ Metric.ball θ_star r := hK_ball hθK
  have hθ_cb : θ ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall hθ_ball
  have hu_ball {u : EuclideanSpace ℝ (Fin d)}
      (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
      θ + ((n + 1 : ℝ).sqrt)⁻¹ • u ∈ Metric.ball θ_star r := by
    refine hρ_sub θ hθK ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    calc ((n + 1 : ℝ).sqrt)⁻¹ * ‖u‖ ≤ ((n + 1 : ℝ).sqrt)⁻¹ * R :=
          mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = R / (n + 1 : ℝ).sqrt := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ρ := hn_rad
  let rem (ϑ : EuclideanSpace ℝ (Fin d)) (z : Z) : ℝ :=
    Real.log (p ϑ z) - Real.log (p θ z) - ⟪ϑ - θ, score θ z⟫
  have hM_int : Integrable M (P θ) :=
    ((memLp_two_iff_integrable_sq hM_meas.aestronglyMeasurable).mpr
      (hM_sq θ hθ_cb).1).integrable one_le_two
  have hrem_int {ϑ : EuclideanSpace ℝ (Fin d)} (hϑ : ϑ ∈ Metric.closedBall θ_star r) :
      Integrable (rem ϑ) (P θ) := by
    have hm : Measurable (rem ϑ) :=
      ((Real.measurable_log.comp (hreg.measurable_density ϑ (hball hϑ))).sub
        (Real.measurable_log.comp (hreg.measurable_density θ (hK_sub hθK)))).sub
        ((innerSL ℝ (ϑ - θ)).continuous.measurable.comp (hreg.measurable_score θ (hK_sub hθK)))
    refine Integrable.mono' (hM_int.mul_const (‖ϑ - θ‖ ^ 2)) hm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have h0 := abs_log_density_increment_sub_score_le hreg hball hM_nn hlip hθ_cb hθ_cb hϑ z
    simpa [rem, Real.norm_eq_abs, sq, mul_assoc] using h0
  let Z_emp (u : EuclideanSpace ℝ (Fin d)) (w : Fin (n + 1) → Z) : ℝ :=
    ∑ i : Fin (n + 1), (rem (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) (w i) -
      ∫ z, rem (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) z ∂(P θ))
  let E_M : Set (Fin (n + 1) → Z) :=
    {w | 1 ≤ |((n + 1 : ℝ))⁻¹ * (∑ i, M (w i)) - ∫ z, M z ∂(P θ)|}
  let E_c (c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) : Set (Fin (n + 1) → Z) :=
    {w | ε / 3 ≤ |Z_emp c.1 w|}
  have hsub_bad :
      {w : Fin (n + 1) → Z | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ε ≤ |localLogLikRatio p (n + 1) θ u w -
          lanQuadApprox score fisherInfo (n + 1) θ u w|} ⊆
      E_M ∪ ⋃ c ∈ s_net, E_c c := by
    rintro w ⟨u, hu, hge⟩
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hw_M, hw_c⟩ := hnot
    obtain ⟨c, hc_mem, huc⟩ := hs_cov u hu
    have hwc_raw : w ∉ E_c c := hw_c c hc_mem
    dsimp only [E_M, E_c, Set.mem_ofPred_eq] at hw_M hwc_raw
    have hwM := not_le.mp hw_M; have hwc := not_le.mp hwc_raw
    have hEM_le : ∫ z, M z ∂(P θ) ≤ Real.sqrt (max C_M 0) := by
      have hM_Lp : MemLp M 2 (P θ) :=
        (memLp_two_iff_integrable_sq hM_meas.aestronglyMeasurable).mpr (hM_sq θ hθ_cb).1
      have hsq : (∫ z, M z ∂(P θ)) ^ 2 ≤ (Real.sqrt (max C_M 0)) ^ 2 := by
        rw [Real.sq_sqrt (le_max_right C_M 0)]
        have hv := variance_nonneg M (P θ); rw [variance_eq_sub hM_Lp] at hv
        change 0 ≤ (∫ z, (M z) ^ 2 ∂(P θ)) - (∫ z, M z ∂(P θ)) ^ 2 at hv
        linarith [(hM_sq θ hθ_cb).2, le_max_left C_M 0]
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have havg_M : ((n + 1 : ℝ))⁻¹ * ∑ i, M (w i) < B_M := by
      dsimp [B_M]; linarith [(abs_lt.mp hwM).2, hEM_le]
    let ϑ_u := θ + ((n + 1 : ℝ).sqrt)⁻¹ • u
    let ϑ_c := θ + ((n + 1 : ℝ).sqrt)⁻¹ • c.1
    have hϑu_cb : ϑ_u ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall (hu_ball hu)
    have hϑc_cb : ϑ_c ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall (hu_ball c.2)
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn_sq : (n + 1 : ℝ).sqrt ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt hn_pos.le
    have hd_bnd {v : EuclideanSpace ℝ (Fin d)}
        (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
        ‖θ + ((n + 1 : ℝ).sqrt)⁻¹ • v - θ‖ ≤ R / (n + 1 : ℝ).sqrt := by
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_comm R]
      exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have huc_pt (z : Z) : |rem ϑ_u z - rem ϑ_c z| ≤ M z * (R * ‖u - c.1‖ / (n + 1 : ℝ)) := by
      have hinc := abs_log_density_increment_sub_score_le hreg
        hball hM_nn hlip hθ_cb hϑc_cb hϑu_cb z
      have hd_uc : ‖ϑ_u - ϑ_c‖ = ‖u - c.1‖ / (n + 1 : ℝ).sqrt := by
        rw [show ϑ_u - ϑ_c = ((n + 1 : ℝ).sqrt)⁻¹ • (u - c.1) by simp [ϑ_u, ϑ_c, smul_sub],
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv,
          mul_comm]
      refine hinc.trans ?_
      rw [hd_uc]
      have hmul1 : M z * max ‖ϑ_c - θ‖ ‖ϑ_u - θ‖ ≤ M z * (R / (n + 1 : ℝ).sqrt) :=
        mul_le_mul_of_nonneg_left (max_le (hd_bnd c.2) (hd_bnd hu)) (hM_nn z)
      calc M z * max ‖ϑ_c - θ‖ ‖ϑ_u - θ‖ * (‖u - c.1‖ / (n + 1 : ℝ).sqrt)
          ≤ M z * (R / (n + 1 : ℝ).sqrt) * (‖u - c.1‖ / (n + 1 : ℝ).sqrt) :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity)
        _ = M z * (R * ‖u - c.1‖ / (n + 1 : ℝ)) := by
            rw [mul_assoc, div_mul_div_comm, ← sq, hn_sq]
    have hZ_diff : |Z_emp u w - Z_emp c.1 w| < ε / 3 := by
      have h1 : |∑ i : Fin (n + 1), (rem ϑ_u (w i) - rem ϑ_c (w i))| ≤
          B_M * R * ‖u - c.1‖ := by
        calc |∑ i : Fin (n + 1), (rem ϑ_u (w i) - rem ϑ_c (w i))|
            ≤ ∑ i : Fin (n + 1), |rem ϑ_u (w i) - rem ϑ_c (w i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin (n + 1), (M (w i) * (R * ‖u - c.1‖ / (n + 1 : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ huc_pt (w i)
          _ = (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), M (w i)) * (R * ‖u - c.1‖) := by
              simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]; ring
          _ ≤ B_M * (R * ‖u - c.1‖) := mul_le_mul_of_nonneg_right havg_M.le (by positivity)
          _ = B_M * R * ‖u - c.1‖ := by ring
      have h2 : |(n + 1 : ℝ) * (∫ z, rem ϑ_u z ∂(P θ) - ∫ z, rem ϑ_c z ∂(P θ))| ≤
          B_M * R * ‖u - c.1‖ := by
        rw [← integral_sub (hrem_int hϑu_cb) (hrem_int hϑc_cb), abs_mul, abs_of_pos hn_pos]
        have hint_le : |∫ z, (rem ϑ_u z - rem ϑ_c z) ∂(P θ)| ≤
            ∫ z, M z * (R * ‖u - c.1‖ / (n + 1 : ℝ)) ∂(P θ) :=
          abs_integral_le_integral_abs.trans (integral_mono
            ((hrem_int hϑu_cb).sub (hrem_int hϑc_cb)).abs (hM_int.mul_const _) huc_pt)
        rw [integral_mul_const] at hint_le
        calc (n + 1 : ℝ) * |∫ z, (rem ϑ_u z - rem ϑ_c z) ∂(P θ)|
            ≤ (n + 1 : ℝ) * ((∫ z, M z ∂(P θ)) * (R * ‖u - c.1‖ / (n + 1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hint_le hn_pos.le
          _ = (∫ z, M z ∂(P θ)) * R * ‖u - c.1‖ := by field_simp [hn_pos.ne']
          _ ≤ B_M * R * ‖u - c.1‖ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR) (norm_nonneg _)
              dsimp [B_M]; linarith [hEM_le]
      have hZ_eq : Z_emp u w - Z_emp c.1 w =
          (∑ i : Fin (n + 1), (rem ϑ_u (w i) - rem ϑ_c (w i))) -
            (n + 1 : ℝ) * (∫ z, rem ϑ_u z ∂(P θ) - ∫ z, rem ϑ_c z ∂(P θ)) := by
        dsimp [Z_emp, ϑ_u, ϑ_c]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring
      rw [hZ_eq]
      calc |(∑ i, (rem ϑ_u (w i) - rem ϑ_c (w i))) -
            (n + 1 : ℝ) * (∫ z, rem ϑ_u z ∂(P θ) - ∫ z, rem ϑ_c z ∂(P θ))|
          ≤ |∑ i, (rem ϑ_u (w i) - rem ϑ_c (w i))| +
            |(n + 1 : ℝ) * (∫ z, rem ϑ_u z ∂(P θ) - ∫ z, rem ϑ_c z ∂(P θ))| := abs_sub _ _
        _ ≤ 2 * B_M * R * ‖u - c.1‖ := by linarith
        _ ≤ 2 * B_M * (R + 1) * ‖u - c.1‖ := by nlinarith [hB_M_pos, norm_nonneg (u - c.1)]
        _ < 2 * B_M * (R + 1) * δ_net :=
            mul_lt_mul_of_pos_left huc (by positivity : 0 < 2 * B_M * (R + 1))
        _ ≤ ε / 3 := by
            dsimp [δ_net]
            rw [div_eq_mul_inv, ← mul_assoc, mul_comm (2 * B_M * (R + 1)) ε, mul_assoc]
            have hden : 0 < 6 * B_M * (R + 1) + 1 := by positivity
            have hrat : (2 * B_M * (R + 1)) * (6 * B_M * (R + 1) + 1)⁻¹ ≤ 1 / 3 := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 3)]; linarith
            nlinarith
    have hsplit_eq : localLogLikRatio p (n + 1) θ u w -
          lanQuadApprox score fisherInfo (n + 1) θ u w =
        Z_emp u w + ((n + 1 : ℝ) * ((∫ z, rem ϑ_u z ∂(P θ)) +
          (1 / 2) * ⟪ϑ_u - θ, (fisherInfo θ).toEuclideanLin (ϑ_u - θ)⟫)) := by
      rw [localLogLikRatio_apply, lanQuadApprox_apply, sampleLogLik_def, sampleLogLik_def,
        ← Finset.sum_sub_distrib]
      have hsc_sum : ⟪u, ((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)⟫ =
          ∑ i : Fin (n + 1), ⟪ϑ_u - θ, score θ (w i)⟫ := by
        rw [Finset.smul_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ϑ_u - θ = ((n + 1 : ℝ).sqrt)⁻¹ • u by simp [ϑ_u], real_inner_smul_left,
          real_inner_smul_right]
      have hq_eq : (n + 1 : ℝ) * ((1 / 2) * ⟪ϑ_u - θ, (fisherInfo θ).toEuclideanLin (ϑ_u - θ)⟫) =
          (1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫ := by
        rw [show ϑ_u - θ = ((n + 1 : ℝ).sqrt)⁻¹ • u by simp [ϑ_u], map_smul,
          real_inner_smul_left, real_inner_smul_right]
        have hsqinv : ((n + 1 : ℝ).sqrt)⁻¹ * ((n + 1 : ℝ).sqrt)⁻¹ = (n + 1 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
        calc (n + 1 : ℝ) * ((1 / 2) * (((n + 1 : ℝ).sqrt)⁻¹ * (((n + 1 : ℝ).sqrt)⁻¹ *
              ⟪u, (fisherInfo θ).toEuclideanLin u⟫)))
            = (n + 1 : ℝ) * (n + 1 : ℝ)⁻¹ * ((1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫) := by
              linear_combination (n + 1 : ℝ) * ((1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫) *
                hsqinv
          _ = (1 / 2) * ⟪u, (fisherInfo θ).toEuclideanLin u⟫ := by field_simp [hn_pos.ne']
      dsimp [Z_emp, rem, ϑ_u]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      rw [hsc_sum]; linarith
    have hbias_le : |(n + 1 : ℝ) *
        ((∫ z, rem ϑ_u z ∂(P θ)) + (1 / 2) * ⟪ϑ_u - θ, (fisherInfo θ).toEuclideanLin (ϑ_u - θ)⟫)| <
        ε / 3 := by
      have hrem_b := abs_integral_log_density_sub_score_add_quad_le hreg
        hball hM_meas hM_nn (hM_sq θ hθ_cb).1 hC_exp hlip (hexp θ hθ_cb) hθ_ball (hu_ball hu)
      rw [abs_mul, abs_of_pos hn_pos]
      calc (n + 1 : ℝ) * |∫ z, rem ϑ_u z ∂(P θ) +
            (1 / 2) * ⟪ϑ_u - θ, (fisherInfo θ).toEuclideanLin (ϑ_u - θ)⟫|
          ≤ (n + 1 : ℝ) * (C_exp * ‖ϑ_u - θ‖ ^ 3) := mul_le_mul_of_nonneg_left hrem_b hn_pos.le
        _ ≤ (n + 1 : ℝ) * (C_exp * (R / (n + 1 : ℝ).sqrt) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd_bnd hu) 3) hC_exp)
              hn_pos.le
        _ = C_exp * R ^ 3 / (n + 1 : ℝ).sqrt := by
            rw [div_pow, show (n + 1 : ℝ).sqrt ^ 3 =
              (n + 1 : ℝ).sqrt ^ 2 * (n + 1 : ℝ).sqrt by ring, hn_sq]
            field_simp [hn_pos.ne']
        _ < ε / 3 := hn_bias
    rw [hsplit_eq] at hge
    have hZ_abs : |Z_emp u w| < 2 * ε / 3 := by
      calc |Z_emp u w| ≤ |Z_emp u w - Z_emp c.1 w| + |Z_emp c.1 w| := by
            simpa only [sub_zero] using abs_sub_le (Z_emp u w) (Z_emp c.1 w) 0
        _ < ε / 3 + ε / 3 := add_lt_add hZ_diff hwc
        _ = 2 * ε / 3 := by ring
    linarith [abs_add_le (Z_emp u w) ((n + 1 : ℝ) *
      ((∫ z, rem ϑ_u z ∂(P θ)) + (1 / 2) * ⟪ϑ_u - θ, (fisherInfo θ).toEuclideanLin (ϑ_u - θ)⟫))]
  have hprob_M : (iidLaw P (n + 1) θ).real E_M ≤ max C_M 0 / (n + 1 : ℝ) := by
    dsimp only [E_M]; rw [iidLaw_def]; simpa using
      measureReal_iid_avg_sub_integral_ge_le hM_meas (hM_sq θ hθ_cb).1 (hM_sq θ hθ_cb).2
        n zero_lt_one
  have hprob_c (c : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (_ : c ∈ s_net) :
      (iidLaw P (n + 1) θ).real (E_c c) ≤ (R ^ 4 * max C_M 0 / (ε / 3) ^ 2) / (n + 1 : ℝ) := by
    let ϑ_c := θ + ((n + 1 : ℝ).sqrt)⁻¹ • c.1
    have hϑc_cb : ϑ_c ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall (hu_ball c.2)
    let f_c : Z → ℝ := fun z ↦ (n + 1 : ℝ) * rem ϑ_c z
    have hfc_meas : Measurable f_c := measurable_const.mul
      (((Real.measurable_log.comp (hreg.measurable_density ϑ_c (hball hϑc_cb))).sub
        (Real.measurable_log.comp (hreg.measurable_density θ (hK_sub hθK)))).sub
        ((innerSL ℝ (ϑ_c - θ)).continuous.measurable.comp (hreg.measurable_score θ (hK_sub hθK))))
    have hfc_bound (z : Z) : |f_c z| ≤ R ^ 2 * M z := by
      have h0 := abs_log_density_increment_sub_score_le hreg hball hM_nn hlip hθ_cb hθ_cb hϑc_cb z
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn_sq : (n + 1 : ℝ).sqrt ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt hn_pos.le
      have hc_norm : ‖ϑ_c - θ‖ ^ 2 ≤ R ^ 2 / (n + 1 : ℝ) := by
        have hc2 := c.2; rw [Metric.mem_closedBall, dist_zero_right] at hc2
        rw [show ϑ_c - θ = ((n + 1 : ℝ).sqrt)⁻¹ • c.1 by simp [ϑ_c], norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, hn_sq, div_eq_mul_inv,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc2 2) (by positivity)
      have h0' : |rem ϑ_c z| ≤ M z * (R ^ 2 / (n + 1 : ℝ)) := by
        have h0'' : |rem ϑ_c z| ≤ M z * ‖ϑ_c - θ‖ ^ 2 := by
          simpa [rem, sq, mul_assoc] using h0
        exact h0''.trans (mul_le_mul_of_nonneg_left hc_norm (hM_nn z))
      dsimp [f_c]; rw [abs_mul, abs_of_pos hn_pos]
      calc (n + 1 : ℝ) * |rem ϑ_c z| ≤ (n + 1 : ℝ) * (M z * (R ^ 2 / (n + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left h0' hn_pos.le
        _ = R ^ 2 * M z := by field_simp [hn_pos.ne']
    have hfc_sq : Integrable (fun z ↦ (f_c z) ^ 2) (P θ) := by
      refine Integrable.mono' ((hM_sq θ hθ_cb).1.const_mul (R ^ 4))
        (hfc_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (abs_nonneg _) (hfc_bound z) 2
      simpa [sq_abs, mul_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring] using this
    have hfc_int : ∫ z, (f_c z) ^ 2 ∂(P θ) ≤ R ^ 4 * max C_M 0 := by
      calc ∫ z, (f_c z) ^ 2 ∂(P θ) ≤ ∫ z, R ^ 4 * (M z) ^ 2 ∂(P θ) := by
            refine integral_mono hfc_sq ((hM_sq θ hθ_cb).1.const_mul (R ^ 4)) fun z ↦ ?_
            have := pow_le_pow_left₀ (abs_nonneg _) (hfc_bound z) 2
            simpa [sq_abs, mul_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring] using this
        _ = R ^ 4 * ∫ z, (M z) ^ 2 ∂(P θ) := integral_const_mul _ _
        _ ≤ R ^ 4 * max C_M 0 := mul_le_mul_of_nonneg_left
            ((hM_sq θ hθ_cb).2.trans (le_max_left C_M 0)) (by positivity)
    have hset_eq : E_c c = {w : Fin (n + 1) → Z |
        ε / 3 ≤ |((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), f_c (w i)) - ∫ z, f_c z ∂(P θ)|} := by
      ext w; simp only [E_c, Set.mem_ofPred_eq, Z_emp, f_c, integral_const_mul, ← Finset.mul_sum]
      have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
      have h1 : ((n + 1 : ℝ))⁻¹ * ((n + 1 : ℝ) * ∑ i, rem ϑ_c (w i)) -
            (n + 1 : ℝ) * ∫ z, rem ϑ_c z ∂(P θ) =
          ∑ i, (rem ϑ_c (w i) - ∫ z, rem ϑ_c z ∂(P θ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      simp only [ϑ_c]; rw [h1]
    rw [hset_eq, iidLaw_def]
    refine (measureReal_iid_avg_sub_integral_ge_le hfc_meas hfc_sq hfc_int n
      (by positivity)).trans_eq ?_
    rw [max_eq_left (by positivity : 0 ≤ R ^ 4 * max C_M 0), div_div, mul_comm (n + 1 : ℝ)]
  have hsum_c : (∑ c ∈ s_net, (iidLaw P (n + 1) θ).real (E_c c)) ≤
      ((s_net.card : ℝ) * (R ^ 4 * max C_M 0 / (ε / 3) ^ 2)) / (n + 1 : ℝ) := by
    calc ∑ c ∈ s_net, (iidLaw P (n + 1) θ).real (E_c c)
        ≤ ∑ _ ∈ s_net, ((R ^ 4 * max C_M 0 / (ε / 3) ^ 2) / (n + 1 : ℝ)) :=
          Finset.sum_le_sum hprob_c
      _ = ((s_net.card : ℝ) * (R ^ 4 * max C_M 0 / (ε / 3) ^ 2)) / (n + 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine (measureReal_mono hsub_bad).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add le_rfl (by simpa only [Finset.coe_sort_coe] using
    measureReal_biUnion_finset_le s_net E_c)).trans ?_
  exact (add_le_add hprob_M hsum_c).trans_eq (by dsimp [C_num]; ring)

end UniformLAN

/-! ### 4. Global MLE Existence, Consistency, Linear Expansion, and Quadratic Deviance -/

section MLEAndDeviance

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Uniform in `θ ∈ K` (`K ⊆ ball θ_star r` compact) probability tending to `1` that `sampleDensity`
attains a global maximum on `TT` and `‖mleSeq TT p (n + 1) w - θ‖ < δ`. -/
theorem tendsto_unif_mle_ball_and_exists
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.closedBall θ_star r ⊆ TT)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_ball : K ⊆ Metric.ball θ_star r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z |
        ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
          ‖mleSeq TT p (n + 1) w - θ‖ < δ)}) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp_rw [Set.image_empty, Real.sSup_empty]; exact tendsto_const_nhds
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_closedBall_subset_ball_of_isCompact hr_pos hK_comp hK_ball
  let δ₀ : ℝ := min δ ρ
  have hδ₀_pos : 0 < δ₀ := lt_min hδ hρ_pos
  obtain ⟨η, hη_pos, hwald⟩ :=
    tendsto_unif_wald_outer_separation hreg hK_sub hK_comp hK_ne hδ₀_pos
  refine squeeze_zero
    (fun n ↦ le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨ϑ, hϑK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem)))
    (fun n ↦ csSup_le (hK_ne.image _) ?_) hwald
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  have hsub : {w : Fin (n + 1) → Z |
      ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
        ‖mleSeq TT p (n + 1) w - θ‖ < δ)} ⊆
      {w : Fin (n + 1) → Z | ∃ ϑ ∈ TT, δ₀ ≤ ‖ϑ - θ‖ ∧
        -η * (n + 1 : ℝ) ≤ sampleLogLik p (n + 1) ϑ w - sampleLogLik p (n + 1) θ w} := by
    intro w hw; by_contra hnot; simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have houter (ϑ : EuclideanSpace ℝ (Fin d)) (hϑ : ϑ ∈ TT) (hdist : δ₀ ≤ ‖ϑ - θ‖) :
        sampleDensity p (n + 1) ϑ w < sampleDensity p (n + 1) θ w := by
      have hll := hnot ϑ hϑ hdist
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hneg : sampleLogLik p (n + 1) ϑ w < sampleLogLik p (n + 1) θ w := by nlinarith
      rw [← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density ϑ hϑ),
        ← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density θ (hK_sub hθK)), Real.exp_lt_exp]
      exact hneg
    have hcb_sub : Metric.closedBall θ δ₀ ⊆ TT :=
      (Metric.closedBall_subset_closedBall (min_le_right δ ρ)).trans
        ((hρ_sub θ hθK).trans (Metric.ball_subset_closedBall.trans hball))
    have hcont_sd :
        ContinuousOn (fun ϑ ↦ sampleDensity p (n + 1) ϑ w) (Metric.closedBall θ δ₀) := by
      have heq : EqOn (fun ϑ ↦ sampleDensity p (n + 1) ϑ w)
          (fun ϑ ↦ Real.exp (sampleLogLik p (n + 1) ϑ w)) (Metric.closedBall θ δ₀) :=
        fun ϑ hϑ ↦ (exp_sampleLogLik_eq_sampleDensity (hreg.pos_density ϑ (hcb_sub hϑ)) w).symm
      refine ContinuousOn.congr ?_ heq
      refine Real.continuous_exp.comp_continuousOn ?_
      simp_rw [sampleLogLik_def]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦
        (hreg.continuousOn_log_density (w i)).mono hcb_sub
    obtain ⟨ϑ_max, hϑ_max_cb, hϑ_max⟩ := (isCompact_closedBall θ δ₀).exists_isMaxOn
      ⟨θ, Metric.mem_closedBall_self hδ₀_pos.le⟩ hcont_sd
    have hex : ∃ ϑ ∈ TT, ∀ ϑ' ∈ TT,
        sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w := by
      refine ⟨ϑ_max, hcb_sub hϑ_max_cb, fun ϑ' hϑ' ↦ ?_⟩
      by_cases hcb : ϑ' ∈ Metric.closedBall θ δ₀
      · exact hϑ_max hcb
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hcb
        exact (houter ϑ' hϑ' hcb.le).le.trans (hϑ_max (Metric.mem_closedBall_self hδ₀_pos.le))
    have hmle_spec := mleSeq_mem_and_le_of_exists hex
    have hmle_lt : ‖mleSeq TT p (n + 1) w - θ‖ < δ₀ := by
      by_contra hfar; push Not at hfar
      have h1 := houter (mleSeq TT p (n + 1) w) hmle_spec.1 hfar
      have h2 := hmle_spec.2 θ (hK_sub hθK)
      linarith
    exact hw ⟨hex, hmle_lt.trans_le (min_le_left δ ρ)⟩
  have hbdd : BddAbove ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
      {w : Fin (n + 1) → Z | ∃ ϑ' ∈ TT, δ₀ ≤ ‖ϑ' - ϑ‖ ∧
        -η * (n + 1 : ℝ) ≤ sampleLogLik p (n + 1) ϑ' w - sampleLogLik p (n + 1) ϑ w}) '' K) :=
    ⟨1, by
      rintro _ ⟨ϑ, hϑK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑK)
      exact measureReal_le_one⟩
  exact (measureReal_mono hsub).trans (le_csSup hbdd (mem_image_of_mem _ hθK))

/-- Uniform `√n`-tightness (`O_p(1)`) of `mleSeq TT p (n + 1) w - θ` over compact
`K ⊆ ball θ_star r`. -/
theorem tendsto_unif_sqrt_mle_tight_ball
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.closedBall θ_star r ⊆ TT)
    {κ : Z → ℝ} {c_κ C_κ : ℝ} (hκ_meas : Measurable κ) (hc_κ : 0 < c_κ)
    (hκ_int : ∀ θ ∈ Metric.closedBall θ_star r,
      Integrable (fun z ↦ (κ z) ^ 2) (P θ) ∧ c_κ ≤ ∫ z, κ z ∂(P θ) ∧
        ∫ z, (κ z) ^ 2 ∂(P θ) ≤ C_κ)
    (hconc : ∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
      Real.log (p θ₂ z) - Real.log (p θ₁ z) - ⟪θ₂ - θ₁, score θ₁ z⟫ ≤
        -(1 / 2) * κ z * ‖θ₂ - θ₁‖ ^ 2)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_ball : K ⊆ Metric.ball θ_star r) :
    ∀ δ_prob > 0, ∃ R > 0, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ K,
      (iidLaw P (n + 1) θ).real
        {w : Fin (n + 1) → Z | R < (n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖} < δ_prob := by
  intro δ_prob hδ_prob
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ h ↦ False.elim h⟩
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_closedBall_subset_ball_of_isCompact hr_pos hK_comp hK_ball
  obtain ⟨C_sc, hC_sc_nn, hsc⟩ :=
    measureReal_iid_norm_score_sum_ge_le hreg hK_sub hK_comp
  let M_u : ℝ := Real.sqrt (4 * C_sc / δ_prob) + 1
  have hMu_pos : 0 < M_u := by positivity
  have hsc_lt : C_sc / M_u ^ 2 < δ_prob / 3 := by
    have hsq : 4 * C_sc / δ_prob < M_u ^ 2 := by
      have hs0 : Real.sqrt (4 * C_sc / δ_prob) ^ 2 = 4 * C_sc / δ_prob :=
        Real.sq_sqrt (by positivity)
      dsimp [M_u]; nlinarith [Real.sqrt_nonneg (4 * C_sc / δ_prob)]
    calc C_sc / M_u ^ 2 ≤ C_sc / (4 * C_sc / δ_prob) := by
          rcases eq_or_lt_of_le hC_sc_nn with rfl | hpos
          · simp only [mul_zero, zero_div, div_zero, le_refl]
          · exact div_le_div_of_nonneg_left hC_sc_nn (by positivity) hsq.le
      _ ≤ δ_prob / 4 := by
          rcases eq_or_lt_of_le hC_sc_nn with rfl | hpos
          · simp only [mul_zero, zero_div, div_zero]; positivity
          · rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpos hδ_prob]
      _ < δ_prob / 3 := by linarith
  let R : ℝ := (4 / c_κ) * M_u + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, ?_⟩
  have hmle_ev := (tendsto_unif_mle_ball_and_exists hreg
    hr_pos hball hK_comp hK_ball hρ_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 3))
  have hkap_ev : ∀ᶠ n : ℕ in atTop, max C_κ 0 / ((n + 1 : ℝ) * (c_κ / 2) ^ 2) < δ_prob / 3 := by
    have hlim : Tendsto (fun n : ℕ ↦ (max C_κ 0 / (c_κ / 2) ^ 2) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    refine (hlim.eventually (gt_mem_nhds (by positivity : 0 < δ_prob / 3))).mono fun n hn ↦ ?_
    simpa [div_div, mul_comm (n + 1 : ℝ)] using hn
  filter_upwards [hmle_ev, hkap_ev] with n hn_mle hn_kap θ hθK
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  have hθ_cb : θ ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall (hK_ball hθK)
  let E₁ : Set (Fin (n + 1) → Z) :=
    {w | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
      ‖mleSeq TT p (n + 1) w - θ‖ < ρ)}
  let E₂ : Set (Fin (n + 1) → Z) :=
    {w | c_κ / 2 ≤ |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (w i) - ∫ z, κ z ∂(P θ)|}
  let E₃ : Set (Fin (n + 1) → Z) :=
    {w | M_u ≤ ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)‖}
  have hsub : {w : Fin (n + 1) → Z |
      R < (n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖} ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro w hw; by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hnot
    dsimp only [E₁, E₂, E₃, Set.mem_ofPred_eq] at hw1 hw2 hw3
    push Not at hw1 hw2 hw3
    obtain ⟨hex, hmle_lt⟩ := hw1
    have hθ_hat_cb : mleSeq TT p (n + 1) w ∈ Metric.closedBall θ_star r :=
      Metric.ball_subset_closedBall (hρ_sub θ hθK (Metric.mem_closedBall.mpr
        (by simpa [dist_eq_norm] using hmle_lt.le)))
    have hmle_spec := mleSeq_mem_and_le_of_exists hex
    have hlog_ge : 0 ≤ sampleLogLik p (n + 1) (mleSeq TT p (n + 1) w) w -
        sampleLogLik p (n + 1) θ w := by
      have hd := hmle_spec.2 θ (hK_sub hθK)
      rw [← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density θ (hK_sub hθK)),
        ← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density _ hmle_spec.1), Real.exp_le_exp] at hd
      linarith
    have hconc_sum : sampleLogLik p (n + 1) (mleSeq TT p (n + 1) w) w -
          sampleLogLik p (n + 1) θ w ≤
        ⟪mleSeq TT p (n + 1) w - θ, ∑ i : Fin (n + 1), score θ (w i)⟫ -
          (1 / 2) * (∑ i : Fin (n + 1), κ (w i)) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 := by
      rw [sampleLogLik_def, sampleLogLik_def, ← Finset.sum_sub_distrib, inner_sum]
      calc ∑ i : Fin (n + 1),
            (Real.log (p (mleSeq TT p (n + 1) w) (w i)) - Real.log (p θ (w i)))
          ≤ ∑ i : Fin (n + 1), (⟪mleSeq TT p (n + 1) w - θ, score θ (w i)⟫ -
              (1 / 2) * κ (w i) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            linarith [hconc (w i) θ hθ_cb (mleSeq TT p (n + 1) w) hθ_hat_cb]
        _ = (∑ i, ⟪mleSeq TT p (n + 1) w - θ, score θ (w i)⟫) -
              (1 / 2) * (∑ i, κ (w i)) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hkap_sum : (n + 1 : ℝ) * (c_κ / 2) ≤ ∑ i : Fin (n + 1), κ (w i) := by
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have havg_ge : c_κ / 2 ≤ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), κ (w i) := by
        linarith [(abs_lt.mp hw2).1, (hκ_int θ hθ_cb).2.1]
      calc (n + 1 : ℝ) * (c_κ / 2) ≤ (n + 1 : ℝ) * (((n + 1 : ℝ))⁻¹ * ∑ i, κ (w i)) :=
            mul_le_mul_of_nonneg_left havg_ge hn_pos.le
        _ = ∑ i, κ (w i) := by field_simp [hn_pos.ne']
    have hquad_le : (1 / 4) * c_κ * (n + 1 : ℝ) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 ≤
        ‖mleSeq TT p (n + 1) w - θ‖ * (n + 1 : ℝ).sqrt * M_u := by
      have hsc_in : ⟪mleSeq TT p (n + 1) w - θ, ∑ i : Fin (n + 1), score θ (w i)⟫ ≤
          ‖mleSeq TT p (n + 1) w - θ‖ * ((n + 1 : ℝ).sqrt * M_u) := by
        have hsum_eq : ∑ i : Fin (n + 1), score θ (w i) =
            (n + 1 : ℝ).sqrt • (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)) := by
          have hn_r : (n + 1 : ℝ).sqrt ≠ 0 := by positivity
          rw [smul_smul, mul_inv_cancel₀ hn_r, one_smul]
        rw [hsum_eq, real_inner_smul_right]
        have hcs := abs_real_inner_le_norm (mleSeq TT p (n + 1) w - θ)
          (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i))
        have hcs2 := (le_abs_self _).trans hcs
        have hm1 : ‖mleSeq TT p (n + 1) w - θ‖ *
            ‖((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i)‖ ≤
            ‖mleSeq TT p (n + 1) w - θ‖ * M_u :=
          mul_le_mul_of_nonneg_left hw3.le (norm_nonneg _)
        nlinarith [Real.sqrt_nonneg (n + 1 : ℝ)]
      have hkap_term : (1 / 4) * c_κ * (n + 1 : ℝ) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 ≤
          (1 / 2) * (∑ i : Fin (n + 1), κ (w i)) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkap_sum (by positivity : (0 : ℝ) ≤ 1 / 2))
          (sq_nonneg ‖mleSeq TT p (n + 1) w - θ‖)
        linarith
      linarith
    have hnorm_pos : 0 < ‖mleSeq TT p (n + 1) w - θ‖ := by
      rw [Set.mem_ofPred_eq] at hw
      by_contra h0; push Not at h0
      have hz : ‖mleSeq TT p (n + 1) w - θ‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [hz, mul_zero] at hw; linarith [hR_pos]
    have hle_R : (n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖ ≤ (4 / c_κ) * M_u := by
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have h1 : (1 / 4) * c_κ * ‖mleSeq TT p (n + 1) w - θ‖ *
          ((n + 1 : ℝ).sqrt * ((n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖)) ≤
          ‖mleSeq TT p (n + 1) w - θ‖ * ((n + 1 : ℝ).sqrt * M_u) := by
        have hsq_m : ((n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖) ^ 2 =
            (n + 1 : ℝ) * ‖mleSeq TT p (n + 1) w - θ‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
        nlinarith [hquad_le, hsq_m]
      have h2 : (1 / 4) * c_κ * ((n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖) ≤ M_u := by
        nlinarith [hnorm_pos, show (0 : ℝ) < (n + 1 : ℝ).sqrt from by positivity]
      calc (n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖
          = (4 / c_κ) * ((1 / 4) * c_κ * ((n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖)) := by
            field_simp [hc_κ.ne']
        _ ≤ (4 / c_κ) * M_u := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [Set.mem_ofPred_eq] at hw; dsimp [R] at hw; linarith
  have hp1 : (iidLaw P (n + 1) θ).real E₁ < δ_prob / 3 := by
    have hbdd : BddAbove ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
        {w | ¬ ((∃ ϑ' ∈ TT, ∀ ϑ'' ∈ TT, sampleDensity p (n + 1) ϑ'' w ≤
          sampleDensity p (n + 1) ϑ' w) ∧ ‖mleSeq TT p (n + 1) w - ϑ‖ < ρ)}) '' K) :=
      ⟨1, by
        rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
        let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ')
        exact measureReal_le_one⟩
    exact (le_csSup hbdd (mem_image_of_mem _ hθK)).trans_lt hn_mle
  have hp2 : (iidLaw P (n + 1) θ).real E₂ < δ_prob / 3 := by
    dsimp [E₂]; rw [iidLaw_def]
    exact (measureReal_iid_avg_sub_integral_ge_le hκ_meas (hκ_int θ hθ_cb).1 (hκ_int θ hθ_cb).2.2
      n (half_pos hc_κ)).trans_lt hn_kap
  have hp3 : (iidLaw P (n + 1) θ).real E₃ < δ_prob / 3 := (hsc θ hθK n hMu_pos).trans_lt hsc_lt
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add (measureReal_union_le _ _ |>.trans_lt (add_lt_add hp1 hp2)) hp3).trans_eq
      (by ring)))

/-- **Joint local quadratic deviance and MLE linear-expansion theorem** on a compact subset
`K ⊆ ball θ_star r` (`closedBall θ_star r ⊆ TT`): with `iidLaw P (n + 1) θ`-probability tending
to `1` uniformly in `θ ∈ K`, the global MLE exists, `sampleDeviance` at `θ` matches the squared
whitened score norm, `√(n+1) (θ̂ - θ)` matches `efficientScoreSeq`, and `sampleDeviance` at
`θ + (n+1)⁻¹/² u` matches `⟪u - Δ_n, I_θ (u - Δ_n)⟫` uniformly over `u ∈ closedBall 0 R_u`. -/
theorem tendsto_unif_deviance_and_mle_linear_ball
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.closedBall θ_star r ⊆ TT)
    {M κ : Z → ℝ} {C_M C_exp c_κ C_κ : ℝ}
    (hM_meas : Measurable M) (hM_nn : ∀ z, 0 ≤ M z) (hκ_meas : Measurable κ) (hc_κ : 0 < c_κ)
    (hC_exp : 0 ≤ C_exp)
    (hM_sq : ∀ θ ∈ Metric.closedBall θ_star r,
      Integrable (fun z ↦ (M z) ^ 2) (P θ) ∧ ∫ z, (M z) ^ 2 ∂(P θ) ≤ C_M)
    (hκ_int : ∀ θ ∈ Metric.closedBall θ_star r,
      Integrable (fun z ↦ (κ z) ^ 2) (P θ) ∧ c_κ ≤ ∫ z, κ z ∂(P θ) ∧
        ∫ z, (κ z) ^ 2 ∂(P θ) ≤ C_κ)
    (hlip : ∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
      ‖score θ₁ z - score θ₂ z‖ ≤ M z * ‖θ₁ - θ₂‖)
    (hexp : ∀ θ ∈ Metric.closedBall θ_star r, ∀ ϑ ∈ Metric.closedBall θ_star r,
      ‖(∫ z, (score ϑ z - score θ z) ∂(P θ)) + (fisherInfo θ).toEuclideanLin (ϑ - θ)‖ ≤
        C_exp * ‖ϑ - θ‖ ^ 2)
    (hconc : ∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
      Real.log (p θ₂ z) - Real.log (p θ₁ z) - ⟪θ₂ - θ₁, score θ₁ z⟫ ≤
        -(1 / 2) * κ z * ‖θ₂ - θ₁‖ ^ 2)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_ball : K ⊆ Metric.ball θ_star r) {R_u : ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z | ¬ (
        (∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
        |sampleDeviance TT p (n + 1) w θ - ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
          (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i))‖ ^ 2| < ε ∧
        ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) w - θ) -
          efficientScoreSeq score fisherInfo (n + 1) θ w‖ < ε ∧
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_u,
          |sampleDeviance TT p (n + 1) w (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
            ⟪u - efficientScoreSeq score fisherInfo (n + 1) θ w,
              (fisherInfo θ).toEuclideanLin
                (u - efficientScoreSeq score fisherInfo (n + 1) θ w)⟫| < ε)}) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp_rw [Set.image_empty, Real.sSup_empty]; exact tendsto_const_nhds
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  obtain ⟨c₀, hc₀_pos, _, _, hquad⟩ := exists_fisherInfo_quad_bounds hreg hK_sub hK_comp
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_closedBall_subset_ball_of_isCompact hr_pos hK_comp hK_ball
  obtain ⟨C_eff, hC_eff_nn, heff⟩ :=
    measureReal_iid_norm_efficientScoreSeq_ge_le hreg hK_sub hK_comp
  rw [Metric.tendsto_atTop]
  intro δ_prob hδ_prob
  obtain ⟨R_mle, hR_mle_pos, hmle_tight⟩ := tendsto_unif_sqrt_mle_tight_ball hreg
    hr_pos hball hκ_meas hc_κ hκ_int hconc hK_comp hK_ball (δ_prob / 5) (by positivity)
  let M_Δ : ℝ := Real.sqrt (6 * C_eff / δ_prob) + 1
  have hMΔ_pos : 0 < M_Δ := by positivity
  have hΔ_lt : C_eff / M_Δ ^ 2 < δ_prob / 5 := by
    have hsq : 6 * C_eff / δ_prob < M_Δ ^ 2 := by
      have hs0 : Real.sqrt (6 * C_eff / δ_prob) ^ 2 = 6 * C_eff / δ_prob :=
        Real.sq_sqrt (by positivity)
      dsimp [M_Δ]; nlinarith [Real.sqrt_nonneg (6 * C_eff / δ_prob)]
    rcases eq_or_lt_of_le hC_eff_nn with rfl | hpos
    · simp only [zero_div]; positivity
    · calc C_eff / M_Δ ^ 2 ≤ C_eff / (6 * C_eff / δ_prob) :=
            div_le_div_of_nonneg_left hC_eff_nn (by positivity) hsq.le
        _ < δ_prob / 5 := by
            rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpos hδ_prob]
  let R : ℝ := max (max R_mle M_Δ) R_u + 1
  have hR_pos : 0 < R := by positivity
  let η : ℝ := min (ε / 5) (c₀ * ε ^ 2 / 5)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hlan := (tendsto_unif_lan_ball hreg
    hr_pos hball hM_meas hM_nn hC_exp hM_sq hlip hexp hK_comp hK_ball
    hR_pos.le hη_pos).eventually (gt_mem_nhds (by positivity : 0 < δ_prob / 5))
  have hmle_ev := (tendsto_unif_mle_ball_and_exists hreg
    hr_pos hball hK_comp hK_ball hρ_pos).eventually
    (gt_mem_nhds (by positivity : 0 < δ_prob / 5))
  have hrad_ev : ∀ᶠ n : ℕ in atTop, R / (n + 1 : ℝ).sqrt ≤ ρ := by
    have hlim : Tendsto (fun n : ℕ ↦ R / (n + 1 : ℝ).sqrt) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
    exact hlim.eventually (Iic_mem_nhds hρ_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmle_tight.and (hlan.and (hmle_ev.and hrad_ev)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmle_t, hlan_n, hmle_e, hrad_n⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ?_]
  swap
  · exact le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨θ, hθK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem))
  refine (csSup_le (hK_ne.image _) ?_).trans_lt (by linarith : 4 * δ_prob / 5 < δ_prob)
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  let E₁ : Set (Fin (n + 1) → Z) :=
    {w | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
      ‖mleSeq TT p (n + 1) w - θ‖ < ρ)}
  let E₂ : Set (Fin (n + 1) → Z) :=
    {w | R_mle < (n + 1 : ℝ).sqrt * ‖mleSeq TT p (n + 1) w - θ‖}
  let E₃ : Set (Fin (n + 1) → Z) :=
    {w | M_Δ ≤ ‖efficientScoreSeq score fisherInfo (n + 1) θ w‖}
  let E₄ : Set (Fin (n + 1) → Z) :=
    {w | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      η ≤ |localLogLikRatio p (n + 1) θ u w - lanQuadApprox score fisherInfo (n + 1) θ u w|}
  have hsub : {w : Fin (n + 1) → Z | ¬ (
        (∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
        |sampleDeviance TT p (n + 1) w θ - ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
          (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i))‖ ^ 2| < ε ∧
        ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) w - θ) -
          efficientScoreSeq score fisherInfo (n + 1) θ w‖ < ε ∧
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_u,
          |sampleDeviance TT p (n + 1) w (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
            ⟪u - efficientScoreSeq score fisherInfo (n + 1) θ w,
              (fisherInfo θ).toEuclideanLin
                (u - efficientScoreSeq score fisherInfo (n + 1) θ w)⟫| < ε)} ⊆
      E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro w hw; by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := hnot
    dsimp only [E₁, E₂, E₃, E₄, Set.mem_ofPred_eq] at hw1 hw2 hw3 hw4
    push Not at hw1 hw2 hw3 hw4
    obtain ⟨hex, _⟩ := hw1
    have hmle_spec := mleSeq_mem_and_le_of_exists hex
    let θHat := mleSeq TT p (n + 1) w
    let U := ((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i)
    let Δ := efficientScoreSeq score fisherInfo (n + 1) θ w
    let u_hat := (n + 1 : ℝ).sqrt • (θHat - θ)
    have hn_r : (n + 1 : ℝ).sqrt ≠ 0 := by positivity
    have hu_hat_eq : θ + ((n + 1 : ℝ).sqrt)⁻¹ • u_hat = θHat := by
      dsimp [u_hat, θHat]; rw [smul_smul, inv_mul_cancel₀ hn_r, one_smul]; abel
    have hu_hat_mem : u_hat ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u_hat]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hw2.trans (by
        dsimp [R]; linarith [le_max_left (max R_mle M_Δ) R_u, le_max_left R_mle M_Δ])
    have hΔ_mem : Δ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw3.le.trans (by
        dsimp [R]; linarith [le_max_left (max R_mle M_Δ) R_u, le_max_right R_mle M_Δ])
    have hθ_Δ_mem : θ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ ∈ TT := by
      refine hball (Metric.ball_subset_closedBall (hρ_sub θ hθK ?_))
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Metric.mem_closedBall, dist_zero_right] at hΔ_mem
      calc ((n + 1 : ℝ).sqrt)⁻¹ * ‖Δ‖ ≤ ((n + 1 : ℝ).sqrt)⁻¹ * R :=
            mul_le_mul_of_nonneg_left hΔ_mem (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = R / (n + 1 : ℝ).sqrt := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ ρ := hrad_n
    have hsSup_eq : sSup ((fun ϑ ↦ sampleLogLik p (n + 1) ϑ w) '' TT) =
        sampleLogLik p (n + 1) θHat w := by
      refine le_antisymm (csSup_le ⟨_, ⟨θHat, hmle_spec.1, rfl⟩⟩ ?_)
        (le_csSup (bddAbove_sampleLogLik_on_paramSet hreg
          ⟨θ, hK_sub hθK⟩ (n + 1) w) ⟨θHat, hmle_spec.1, rfl⟩)
      rintro _ ⟨ϑ, hϑ, rfl⟩; dsimp only
      have hd := hmle_spec.2 ϑ hϑ
      rwa [← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density ϑ hϑ),
        ← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density θHat hmle_spec.1),
        Real.exp_le_exp] at hd
    have hdev_eq (ϑ : EuclideanSpace ℝ (Fin d)) :
        sampleDeviance TT p (n + 1) w ϑ =
          2 * (sampleLogLik p (n + 1) θHat w - sampleLogLik p (n + 1) ϑ w) := by
      rw [sampleDeviance_def, hsSup_eq]
    have hdev_θ_eq : sampleDeviance TT p (n + 1) w θ =
        2 * localLogLikRatio p (n + 1) θ u_hat w := by
      rw [hdev_eq θ, localLogLikRatio_apply]
      simp only [Nat.cast_add, Nat.cast_one, hu_hat_eq]
    have hlan_u := hw4 u_hat hu_hat_mem
    have hlan_Δ := hw4 Δ hΔ_mem
    have hq_u := lanQuadApprox_complete_square hreg (hK_sub hθK) n u_hat w
    have hq_Δ := lanQuadApprox_complete_square hreg (hK_sub hθK) n Δ w
    dsimp only [Δ] at hq_Δ
    simp only [sub_self, map_zero, inner_zero_right, sub_zero] at hq_Δ
    have hloc_le : localLogLikRatio p (n + 1) θ Δ w ≤ localLogLikRatio p (n + 1) θ u_hat w := by
      rw [localLogLikRatio_apply, localLogLikRatio_apply]
      simp only [Nat.cast_add, Nat.cast_one, hu_hat_eq]
      have hd := hmle_spec.2 (θ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ) hθ_Δ_mem
      rw [← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density _ hθ_Δ_mem),
        ← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density _ hmle_spec.1),
        Real.exp_le_exp] at hd
      linarith
    have hquad_pos : 0 ≤ ⟪u_hat - Δ, (fisherInfo θ).toEuclideanLin (u_hat - Δ)⟫ :=
      (mul_nonneg hc₀_pos.le (sq_nonneg _)).trans (hquad θ hθK (u_hat - Δ)).1
    have hdev_err : |sampleDeviance TT p (n + 1) w θ -
        ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2| < 2 * η := by
      rw [hdev_θ_eq]
      have h1 : 2 * localLogLikRatio p (n + 1) θ u_hat w -
          ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2 < 2 * η := by
        linarith [(abs_lt.mp hlan_u).2, hq_u, hquad_pos]
      have h2 : ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2 -
          2 * localLogLikRatio p (n + 1) θ u_hat w < 2 * η := by
        linarith [(abs_lt.mp hlan_Δ).1, hq_Δ, hloc_le]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdev_ok : |sampleDeviance TT p (n + 1) w θ -
        ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2| < ε :=
      hdev_err.trans_le (by dsimp [η]; linarith [min_le_left (ε / 5) (c₀ * ε ^ 2 / 5)])
    have hlin_ok : ‖u_hat - Δ‖ < ε := by
      have hquad_lt : ⟪u_hat - Δ, (fisherInfo θ).toEuclideanLin (u_hat - Δ)⟫ < 4 * η := by
        linarith [(abs_lt.mp hlan_u).2, (abs_lt.mp hlan_Δ).1, hq_u, hq_Δ, hloc_le]
      have hsq_lt : ‖u_hat - Δ‖ ^ 2 < ε ^ 2 := by
        have h1 : c₀ * ‖u_hat - Δ‖ ^ 2 < 4 * η := (hquad θ hθK (u_hat - Δ)).1.trans_lt hquad_lt
        have h2 : 4 * η < c₀ * ε ^ 2 := by
          dsimp [η]
          linarith [min_le_right (ε / 5) (c₀ * ε ^ 2 / 5), mul_pos hc₀_pos (sq_pos_of_pos hε)]
        nlinarith [hc₀_pos]
      exact (abs_lt_of_sq_lt_sq' hsq_lt hε.le).2
    have hshift_ok : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_u,
        |sampleDeviance TT p (n + 1) w (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
          ⟪u - Δ, (fisherInfo θ).toEuclideanLin (u - Δ)⟫| < ε := by
      intro u hu
      have huR : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
        exact hu.trans (by dsimp [R]; linarith [le_max_right (max R_mle M_Δ) R_u])
      have hlan_pt := hw4 u huR
      have hq_pt := lanQuadApprox_complete_square hreg (hK_sub hθK) n u w
      have hdev_u : sampleDeviance TT p (n + 1) w (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) =
          sampleDeviance TT p (n + 1) w θ - 2 * localLogLikRatio p (n + 1) θ u w := by
        rw [hdev_eq, hdev_eq, localLogLikRatio_apply]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [hdev_u]
      have hdiff_eq : (sampleDeviance TT p (n + 1) w θ - 2 * localLogLikRatio p (n + 1) θ u w) -
            ⟪u - Δ, (fisherInfo θ).toEuclideanLin (u - Δ)⟫ =
          (sampleDeviance TT p (n + 1) w θ -
            ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin U‖ ^ 2) -
            2 * (localLogLikRatio p (n + 1) θ u w -
              lanQuadApprox score fisherInfo (n + 1) θ u w) := by
        linarith [hq_pt]
      rw [hdiff_eq]
      have h2_err : |2 * (localLogLikRatio p (n + 1) θ u w -
          lanQuadApprox score fisherInfo (n + 1) θ u w)| < 2 * η := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        exact mul_lt_mul_of_pos_left hlan_pt (by positivity)
      have htri := (abs_sub _ _).trans_lt (add_lt_add hdev_err h2_err)
      exact htri.trans_le (by dsimp [η]; linarith [min_le_left (ε / 5) (c₀ * ε ^ 2 / 5)])
    exact hw ⟨hex, hdev_ok, hlin_ok, hshift_ok⟩
  have hp1 : (iidLaw P (n + 1) θ).real E₁ < δ_prob / 5 := by
    have hbdd : BddAbove ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
        {w | ¬ ((∃ ϑ' ∈ TT, ∀ ϑ'' ∈ TT, sampleDensity p (n + 1) ϑ'' w ≤
          sampleDensity p (n + 1) ϑ' w) ∧ ‖mleSeq TT p (n + 1) w - ϑ‖ < ρ)}) '' K) :=
      ⟨1, by
        rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
        let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ')
        exact measureReal_le_one⟩
    exact (le_csSup hbdd (mem_image_of_mem _ hθK)).trans_lt hmle_e
  have hp2 : (iidLaw P (n + 1) θ).real E₂ < δ_prob / 5 := hmle_t θ hθK
  have hp3 : (iidLaw P (n + 1) θ).real E₃ < δ_prob / 5 := (heff θ hθK n hMΔ_pos).trans_lt hΔ_lt
  have hp4 : (iidLaw P (n + 1) θ).real E₄ < δ_prob / 5 := by
    have hbdd : BddAbove ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
        {w | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          η ≤ |localLogLikRatio p (n + 1) ϑ u w - lanQuadApprox score fisherInfo (n + 1) ϑ u w|}) ''
        K) :=
      ⟨1, by
        rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
        let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ')
        exact measureReal_le_one⟩
    exact (le_csSup hbdd (mem_image_of_mem _ hθK)).trans_lt hlan_n
  refine (measureReal_mono hsub).trans ?_
  have hun : (iidLaw P (n + 1) θ).real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤
      (iidLaw P (n + 1) θ).real E₁ + (iidLaw P (n + 1) θ).real E₂ +
        (iidLaw P (n + 1) θ).real E₃ + (iidLaw P (n + 1) θ).real E₄ := by
    linarith [measureReal_union_le (μ := iidLaw P (n + 1) θ) (E₁ ∪ E₂ ∪ E₃) E₄,
      measureReal_union_le (μ := iidLaw P (n + 1) θ) (E₁ ∪ E₂) E₃,
      measureReal_union_le (μ := iidLaw P (n + 1) θ) E₁ E₂]
  linarith

/-- Uniform-in-`θ` global MLE existence and `δ`-consistency on any compact subset `K ⊆ TT`. -/
theorem tendsto_unif_mle_exists_and_close_compact
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ TT)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z |
        ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
          ‖mleSeq TT p (n + 1) w - θ‖ < δ)}) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp_rw [Set.image_empty, Real.sSup_empty]; exact tendsto_const_nhds
  choose r_fn hr_fn using fun x : K ↦ hreg.local_score_and_concavity x.1 (hK_sub x.2)
  obtain ⟨s_cov, hs_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball x.1 ((r_fn x) / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun θ hθ ↦ mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (half_pos (hr_fn ⟨θ, hθ⟩).1)⟩)
  have hpiece (x : K) : Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z |
        ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT, sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
          ‖mleSeq TT p (n + 1) w - θ‖ < δ)}) '' (K ∩ Metric.closedBall x.1 ((r_fn x) / 2))))
      atTop (𝓝 0) :=
    tendsto_unif_mle_ball_and_exists hreg
      (hr_fn x).1 (hr_fn x).2.1
      (hK_comp.inter_right Metric.isClosed_closedBall)
      (fun θ hθ ↦ Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hθ.2)
        (half_lt_self (hr_fn x).1))) hδ
  have hsum_tend : Tendsto (fun n : ℕ ↦ ∑ x ∈ s_cov,
      sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
        {w : Fin (n + 1) → Z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT,
          sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
          ‖mleSeq TT p (n + 1) w - θ‖ < δ)}) '' (K ∩ Metric.closedBall x.1 ((r_fn x) / 2))))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s_cov fun x _ ↦ hpiece x
  refine squeeze_zero
    (fun n ↦ le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨θ, hθK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem)))
    (fun n ↦ csSup_le (hK_ne.image _) ?_) hsum_tend
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  obtain ⟨x, hx_cov, hθ_ball⟩ := mem_iUnion₂.mp (hs_cov hθK)
  have hθ_piece : θ ∈ K ∩ Metric.closedBall x.1 ((r_fn x) / 2) :=
    ⟨hθK, Metric.ball_subset_closedBall hθ_ball⟩
  have hbdd : BddAbove ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
      {w | ¬ ((∃ ϑ' ∈ TT, ∀ ϑ'' ∈ TT, sampleDensity p (n + 1) ϑ'' w ≤
        sampleDensity p (n + 1) ϑ' w) ∧ ‖mleSeq TT p (n + 1) w - ϑ‖ < δ)}) ''
      (K ∩ Metric.closedBall x.1 ((r_fn x) / 2))) :=
    ⟨1, by
      rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ'.1)
      exact measureReal_le_one⟩
  refine (le_csSup hbdd (mem_image_of_mem _ hθ_piece)).trans ?_
  exact Finset.single_le_sum (f := fun y : K ↦ sSup ((fun ϑ ↦ (iidLaw P (n + 1) ϑ).real
      {w : Fin (n + 1) → Z | ¬ ((∃ ϑ' ∈ TT, ∀ ϑ'' ∈ TT, sampleDensity p (n + 1) ϑ'' w ≤
        sampleDensity p (n + 1) ϑ' w) ∧ ‖mleSeq TT p (n + 1) w - ϑ‖ < δ)}) ''
      (K ∩ Metric.closedBall y.1 ((r_fn y) / 2))))
    (fun y _ ↦ by
      rcases (K ∩ Metric.closedBall y.1 ((r_fn y) / 2)).eq_empty_or_nonempty with he | hne
      · rw [he, Set.image_empty, Real.sSup_empty]
      · refine le_trans measureReal_nonneg (le_csSup ⟨1, by
          rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
          let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ'.1)
          exact measureReal_le_one⟩ (mem_image_of_mem _ hne.some_mem))) hx_cov

/-- Uniform quadratic approximation of `sampleDeviance` on any compact subset `K ⊆ ball θ_star r`
(`closedBall θ_star r ⊆ TT`). -/
theorem tendsto_unif_sampleDeviance_sub_whitened_score_ball
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star : EuclideanSpace ℝ (Fin d)} (hθ_star : θ_star ∈ TT)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_ball : K ⊆ Metric.ball θ_star (hreg.local_score_and_concavity θ_star hθ_star).choose)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦ (iidLaw P (n + 1) θ).real
      {w : Fin (n + 1) → Z |
        ε ≤ |sampleDeviance TT p (n + 1) w θ -
          ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
            (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i : Fin (n + 1), score θ (w i))‖ ^ 2|}) '' K))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp_rw [Set.image_empty, Real.sSup_empty]; exact tendsto_const_nhds
  obtain ⟨hr_pos, hball, M, κ, C_M, C_exp, c_κ, C_κ, hM_meas, hM_nn, hκ_meas, hc_κ, hC_exp,
    hM_sq, hκ_int, hlip, hexp, hconc⟩ :=
    (hreg.local_score_and_concavity θ_star hθ_star).choose_spec
  have hK_sub : K ⊆ TT := hK_ball.trans (Metric.ball_subset_closedBall.trans hball)
  have hjoint :=
    tendsto_unif_deviance_and_mle_linear_ball hreg
      hr_pos hball hM_meas hM_nn hκ_meas hc_κ hC_exp hM_sq hκ_int hlip
      hexp hconc hK_comp hK_ball (R_u := 0) hε
  refine squeeze_zero
    (fun n ↦ le_trans measureReal_nonneg (le_csSup ⟨1, by
      rintro _ ⟨θ, hθK, rfl⟩; dsimp only
      let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
      exact measureReal_le_one⟩ (mem_image_of_mem _ hK_ne.some_mem)))
    (fun n ↦ csSup_le (hK_ne.image _) ?_) hjoint
  rintro _ ⟨θ, hθK, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hK_sub hθK)
  have hsub : {w : Fin (n + 1) → Z | ε ≤ |sampleDeviance TT p (n + 1) w θ -
        ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
          (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))‖ ^ 2|} ⊆
      {w : Fin (n + 1) → Z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT,
        sampleDensity p (n + 1) ϑ' w ≤ sampleDensity p (n + 1) ϑ w) ∧
        |sampleDeviance TT p (n + 1) w θ - ‖((CFC.sqrt (fisherInfo θ))⁻¹).toEuclideanLin
          (((n + 1 : ℝ).sqrt)⁻¹ • ∑ i, score θ (w i))‖ ^ 2| < ε ∧
        ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) w - θ) -
          efficientScoreSeq score fisherInfo (n + 1) θ w‖ < ε ∧
        ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 0,
          |sampleDeviance TT p (n + 1) w (θ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
            ⟪u - efficientScoreSeq score fisherInfo (n + 1) θ w,
              (fisherInfo θ).toEuclideanLin
                (u - efficientScoreSeq score fisherInfo (n + 1) θ w)⟫| < ε)} := by
    intro w hw hgood; exact (not_le_of_gt hgood.2.1) hw
  exact (measureReal_mono hsub).trans (le_csSup ⟨1, by
    rintro _ ⟨ϑ, hϑ', rfl⟩; dsimp only
    let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ (hK_sub hϑ')
    exact measureReal_le_one⟩ (mem_image_of_mem _ hθK))

/-- **Linear expansion of `mleSeq` at fixed `θ₀ ∈ TT`**:
`(n + 1).sqrt • (mleSeq TT p (n + 1) z - θ₀) - efficientScoreSeq score fisherInfo (n + 1) θ₀ z → 0`
in `iidLaw P (n + 1) θ₀`-probability. -/
theorem tendsto_prob_sqrt_mle_sub_efficientScoreSeq
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT) {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ε ≤ ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) -
        efficientScoreSeq score fisherInfo (n + 1) θ₀ z‖}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  obtain ⟨r, hr_pos, hball, M, κ, C_M, C_exp, c_κ, C_κ, hM_meas, hM_nn, hκ_meas, hc_κ, hC_exp,
    hM_sq, hκ_int, hlip, hexp, hconc⟩ := hreg.local_score_and_concavity θ₀ hθ₀
  have hjoint := tendsto_unif_deviance_and_mle_linear_ball hreg
    hr_pos hball hM_meas hM_nn hκ_meas hc_κ hC_exp
    hM_sq hκ_int hlip hexp hconc isCompact_singleton
    (singleton_subset_iff.mpr (Metric.mem_ball_self hr_pos)) (R_u := 0) hε
  simp only [image_singleton, csSup_singleton] at hjoint
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hjoint
  intro z hz hgood; exact (not_le_of_gt hgood.2.2.1) hz

/-- **Uniform local-shift quadratic deviance expansion at `θ₀ ∈ TT`**: for any `R : ℝ`, uniformly
for `u ∈ closedBall 0 R`, `sampleDeviance TT p (n + 1) z (θ₀ + (n + 1)⁻¹/² u)` converges in
`iidLaw P (n + 1) θ₀`-probability to `⟪u - Δ_n(θ₀, z), I_{θ₀}(u - Δ_n(θ₀, z))⟫`. -/
theorem tendsto_prob_sampleDeviance_local_shift
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT) {R : ℝ} {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z | ∃ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ε ≤ |sampleDeviance TT p (n + 1) z (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • u) -
          ⟪u - efficientScoreSeq score fisherInfo (n + 1) θ₀ z,
            (fisherInfo θ₀).toEuclideanLin
              (u - efficientScoreSeq score fisherInfo (n + 1) θ₀ z)⟫|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  obtain ⟨r, hr_pos, hball, M, κ, C_M, C_exp, c_κ, C_κ, hM_meas, hM_nn, hκ_meas, hc_κ, hC_exp,
    hM_sq, hκ_int, hlip, hexp, hconc⟩ := hreg.local_score_and_concavity θ₀ hθ₀
  have hjoint := tendsto_unif_deviance_and_mle_linear_ball hreg
    hr_pos hball hM_meas hM_nn hκ_meas hc_κ hC_exp
    hM_sq hκ_int hlip hexp hconc isCompact_singleton
    (singleton_subset_iff.mpr (Metric.mem_ball_self hr_pos)) (R_u := R) hε
  simp only [image_singleton, csSup_singleton] at hjoint
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hjoint
  intro z ⟨u, hu, hge⟩ hgood; exact (not_le_of_gt (hgood.2.2.2 u hu)) hge

end MLEAndDeviance

end Papers.arxiv_2507_09007
