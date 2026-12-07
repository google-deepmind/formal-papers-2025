module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.LQAdmissibility

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Closed-Loop LQ Feedback Policies, State Indistinguishability, and Admissibility

This module constructs the closed-loop Gaussian randomized and deterministic linear feedback
policies, their canonical strong $G$-SDE state realizations, open-loop state identification, and
full admissibility proofs under closed-loop discount dominance for `arXiv:2506.13207v2`, proved
under standard Lean axioms:

1. **Closed-loop policies and strong $G$-SDE states**:
   `optimalGaussianFeedbackPolicy`, `optimalExploratoryState`, `optimalExploratoryControl`,
   `optimalNonExploratoryState`, `optimalNonExploratoryControl`, and their strong $G$-SDE solution
   properties (`isStrongGSDESolution_optimalExploratoryState`,
   `isStrongGSDESolution_optimalNonExploratoryState`).
2. **Continuity of Gaussian set integrals and open-loop/closed-loop indistinguishability**:
   `continuous_setIntegral_gaussianPDFReal`, `exploratoryState_optimal_indist`, and
   `nonExploratoryState_optimal_indist`.
3. **Closed-loop admissibility under discount dominance**:
   `affine_sq_dom_integrable`, `quadratic_reward_integrable_of_sq`,
   `optimalExploratoryControl_admissible`, and `optimalNonExploratoryControl_admissible`.

## Source correspondence

Formalizes the closed-loop feedback realizations and admissibility proofs of Section IV
(`\label{eq:21}`, proof of Proposition 1), Section V-A, Section V-B (Proposition 2), and
Appendix A of `document.tex` (`arXiv:2506.13207v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Closed-loop policies, strong $G$-SDE realizations, and open-loop indistinguishability -/

section ClosedLoopPolicies

private lemma sigmaFinite_nnvolume_lqc : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

/-- Optimal Gaussian randomized feedback density `θ*(u; x) = N(u | μ_2(x), σ_2^2)`. -/
def optimalGaussianFeedbackPolicy (F C D I Q K σHigh lam α₂ α₁ x u : ℝ) : ℝ :=
  gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
    ⟨max 0 (lqOptimalPolicyVar lam K D σHigh α₂), le_max_left 0 _⟩ u

/-- Definitional unfolding of `optimalGaussianFeedbackPolicy`. -/
theorem optimalGaussianFeedbackPolicy_def (F C D I Q K σHigh lam α₂ α₁ x u : ℝ) :
    optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u =
      gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
        ⟨max 0 (lqOptimalPolicyVar lam K D σHigh α₂), le_max_left 0 _⟩ u := by rfl

@[simp, grind =]
theorem optimalGaussianFeedbackPolicy_apply (F C D I Q K σHigh lam α₂ α₁ x u : ℝ) :
    optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u =
      gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
        ⟨max 0 (lqOptimalPolicyVar lam K D σHigh α₂), le_max_left 0 _⟩ u := by rfl

/-- Exact variance-guarded representation of `optimalGaussianFeedbackPolicy` when `0 < lam`,
`0 < K`, and `α₂ ≤ 0`. -/
theorem optimalGaussianFeedbackPolicy_eq_gaussianPDFReal (F C D I Q : ℝ) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) (σHigh : ℝ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) (α₁ x u : ℝ) :
    optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u =
      gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
        ⟨lqOptimalPolicyVar lam K D σHigh α₂,
          (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂).le⟩ u := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  rw [optimalGaussianFeedbackPolicy_def]
  exact congrArg (fun v : ℝ≥0 ↦ gaussianPDFReal _ v u) (Subtype.ext (max_eq_right hv.le))

/-- Canonical closed-loop exploratory LQ state process `X*` under `ϑ`. -/
def optimalExploratoryState (A F C D I Q K σHigh lam α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) : ℝ≥0 → SingleWienerSpace → ℝ :=
  strongGSDESolution ϑ x
    (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
    (fun _ y _ ↦ Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * y +
      closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)))

/-- Definitional unfolding of `optimalExploratoryState`. -/
theorem optimalExploratoryState_def (A F C D I Q K σHigh lam α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) :
    optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ =
      strongGSDESolution ϑ x
        (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
        (fun _ y _ ↦ Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * y +
          closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂))) := by
  rfl

/-- Open-loop randomized control `θ*_t = θ*(·; X*_t)` generated by `optimalGaussianFeedbackPolicy`.
-/
def optimalExploratoryControl (A F C D I Q K σHigh lam α₂ α₁ x : ℝ) :
    VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ :=
  fun ϑ s ω u ↦ optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁
    (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω) u

/-- Definitional unfolding of `optimalExploratoryControl`. -/
theorem optimalExploratoryControl_def (A F C D I Q K σHigh lam α₂ α₁ x : ℝ) :
    optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x =
      fun ϑ s ω u ↦ optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁
        (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω) u := by rfl

@[simp, grind =]
theorem optimalExploratoryControl_apply (A F C D I Q K σHigh lam α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) (s : ℝ≥0) (ω : SingleWienerSpace) (u : ℝ) :
    optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u =
      optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁
        (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω) u := by rfl

/-- Canonical closed-loop non-exploratory LQ state process `x*` under `ϑ`. -/
def optimalNonExploratoryState (A F C D I Q K σHigh α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) : ℝ≥0 → SingleWienerSpace → ℝ :=
  strongGSDESolution ϑ x
    (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
    (fun _ y _ ↦ closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁)

/-- Definitional unfolding of `optimalNonExploratoryState`. -/
theorem optimalNonExploratoryState_def (A F C D I Q K σHigh α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) :
    optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ =
      strongGSDESolution ϑ x
        (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
        (fun _ y _ ↦ closedLoopB1 F C D I K σHigh α₂ * y +
          closedLoopB2 F D Q K σHigh α₂ α₁) := by rfl

/-- Open-loop deterministic control `u*_t = u*(x*_t)` generated by `lqOptimalPolicyMean`. -/
def optimalNonExploratoryControl (A F C D I Q K σHigh α₂ α₁ x : ℝ) :
    VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
  fun ϑ s ω ↦ lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁
    (optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ s ω)

/-- Definitional unfolding of `optimalNonExploratoryControl`. -/
theorem optimalNonExploratoryControl_def (A F C D I Q K σHigh α₂ α₁ x : ℝ) :
    optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x =
      fun ϑ s ω ↦ lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁
        (optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ s ω) := by rfl

@[simp, grind =]
theorem optimalNonExploratoryControl_apply (A F C D I Q K σHigh α₂ α₁ x : ℝ)
    (ϑ : VolatilityProcess) (s : ℝ≥0) (ω : SingleWienerSpace) :
    optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x ϑ s ω =
      lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁
        (optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ s ω) := by rfl

/-- Strong $G$-SDE solution property for `optimalExploratoryState`. -/
theorem isStrongGSDESolution_optimalExploratoryState {σLow σHigh : ℝ}
    {ϑ : VolatilityProcess} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    (A F C D I Q K lam α₂ α₁ x : ℝ) :
    IsStrongGSDESolution ϑ x
      (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
      (fun _ y _ ↦ Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * y +
        closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)))
      (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ) :=
  isStrongGSDESolution_strongGSDESolution hϑ x
    (isLipschitzGSDECoeff_affine_sqrt_const _ _ _ _ _ (le_max_left 0 _))

/-- Strong $G$-SDE solution property for `optimalNonExploratoryState`. -/
theorem isStrongGSDESolution_optimalNonExploratoryState {σLow σHigh : ℝ}
    {ϑ : VolatilityProcess} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    (A F C D I Q K α₂ α₁ x : ℝ) :
    IsStrongGSDESolution ϑ x
      (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁)
      (fun _ y _ ↦ closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁)
      (optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ) :=
  isStrongGSDESolution_strongGSDESolution hϑ x (isLipschitzGSDECoeff_affine_const _ _ _ _)

/-- Continuity of the Gaussian set-probability map `m ↦ ∫ u in S, gaussianPDFReal m vNN u` for
every measurable set `S : Set ℝ` and nonnegative variance `vNN : ℝ≥0`. -/
theorem continuous_setIntegral_gaussianPDFReal (S : Set ℝ) (vNN : ℝ≥0) :
    Continuous (fun m : ℝ ↦ ∫ u in S, gaussianPDFReal m vNN u) := by
  by_cases hv : vNN = 0
  · subst hv
    simp only [gaussianPDFReal_zero_var, Pi.zero_apply, integral_zero]
    exact continuous_const
  · have hv_pos : 0 < (vNN : ℝ) := lt_of_le_of_ne vNN.2 (NNReal.coe_ne_zero.mpr hv).symm
    let v2 : ℝ≥0 := 2 * vNN
    let K : ℝ := (Real.sqrt (2 * Real.pi * (v2 : ℝ)) / Real.sqrt (2 * Real.pi * (vNN : ℝ))) *
      Real.exp (1 / (2 * (vNN : ℝ)))
    rw [continuous_iff_continuousAt]
    intro m₀
    let bound : ℝ → ℝ := fun u ↦ K * gaussianPDFReal m₀ v2 u
    have hbound_int : Integrable bound (volume.restrict S) :=
      ((integrable_gaussianPDFReal m₀ v2).const_mul K).integrableOn
    have hmeas : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (gaussianPDFReal m vNN) (volume.restrict S) :=
      Filter.Eventually.of_forall fun m ↦
        (measurable_gaussianPDFReal m vNN).aestronglyMeasurable
    have hbound_ev : ∀ᶠ m in 𝓝 m₀, ∀ᵐ u ∂(volume.restrict S),
        ‖gaussianPDFReal m vNN u‖ ≤ bound u := by
      filter_upwards [Metric.ball_mem_nhds m₀ zero_lt_one] with m hm
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have hdist : |m - m₀| ≤ 1 := (Real.dist_eq m m₀ ▸ Metric.mem_ball.mp hm).le
      have hg_nn : 0 ≤ gaussianPDFReal m vNN u := gaussianPDFReal_nonneg m vNN u
      dsimp only [bound, v2]
      rw [Real.norm_of_nonneg hg_nn, gaussianPDFReal_def, gaussianPDFReal_def,
        NNReal.coe_mul, NNReal.coe_two]
      have hsq : (u - m₀) ^ 2 ≤ 2 * (u - m) ^ 2 + 2 := by
        have htri : (u - m₀) ^ 2 ≤ 2 * (u - m) ^ 2 + 2 * (m - m₀) ^ 2 := by
          nlinarith [sq_nonneg ((u - m) - (m - m₀))]
        have hm2 : (m - m₀) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (m - m₀)]
        linarith
      have hexp_le : -(u - m) ^ 2 / (2 * (vNN : ℝ)) ≤
          1 / (2 * (vNN : ℝ)) - (u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ))) := by
        have hpos : 0 < 4 * (vNN : ℝ) := by positivity
        rw [← sub_nonneg]
        have hcomb : 1 / (2 * (vNN : ℝ)) - (u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ))) -
            -(u - m) ^ 2 / (2 * (vNN : ℝ)) =
            (2 * (u - m) ^ 2 + 2 - (u - m₀) ^ 2) / (4 * (vNN : ℝ)) := by
          field_simp [hv_pos.ne']; ring
        rw [hcomb]
        exact div_nonneg (by linarith) hpos.le
      have hexp_mono := Real.exp_le_exp.mpr hexp_le
      have hexp_split : Real.exp (1 / (2 * (vNN : ℝ)) - (u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ)))) =
          Real.exp (1 / (2 * (vNN : ℝ))) *
            Real.exp (-(u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ)))) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_div]
      have hpre : (Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹ =
          (Real.sqrt (2 * Real.pi * (2 * (vNN : ℝ))) / Real.sqrt (2 * Real.pi * (vNN : ℝ))) *
            (Real.sqrt (2 * Real.pi * (2 * (vNN : ℝ))))⁻¹ := by
        have hs2 : Real.sqrt (2 * Real.pi * (2 * (vNN : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs2]
      calc (Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹ * Real.exp (-(u - m) ^ 2 / (2 * (vNN : ℝ)))
          ≤ (Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹ *
              (Real.exp (1 / (2 * (vNN : ℝ))) *
                Real.exp (-(u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ))))) := by
            refine mul_le_mul_of_nonneg_left (hexp_mono.trans_eq hexp_split) ?_
            exact inv_nonneg.mpr (Real.sqrt_nonneg _)
        _ = K * ((Real.sqrt (2 * Real.pi * (2 * (vNN : ℝ))))⁻¹ *
              Real.exp (-(u - m₀) ^ 2 / (2 * (2 * (vNN : ℝ))))) := by
            rw [hpre]; dsimp only [K, v2]; rw [NNReal.coe_mul, NNReal.coe_two]; ring
    have hlim_pt : ∀ᵐ u ∂(volume.restrict S),
        Tendsto (fun m ↦ gaussianPDFReal m vNN u) (𝓝 m₀) (𝓝 (gaussianPDFReal m₀ vNN u)) := by
      refine Filter.Eventually.of_forall fun u ↦ ?_
      simp only [gaussianPDFReal_def]
      refine Continuous.continuousAt ?_
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).pow 2).neg).div_const _))
    exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbound_ev hbound_int hlim_pt

/-- Pathwise indistinguishability identifying the open-loop `exploratoryState` under
`optimalExploratoryControl` with `optimalExploratoryState`. -/
theorem exploratoryState_optimal_indist (A F C D I Q : ℝ) {K lam : ℝ} (hK : 0 < K)
    (hlam : 0 < lam) {σLow σHigh : ℝ} {ϑ : VolatilityProcess}
    (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) {α₂ : ℝ} (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    exploratoryState A F C D x (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) ϑ
      ≡ᵐ[stdWienerInfinitePi] optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ := by
  let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
  let Xopt := optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x
  have hv_pos := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  have hC₁_nn : 0 ≤ closedLoopC1 lam K D σHigh α₂ := by
    rw [closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]; positivity
  have hXopt_sol := isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam α₂ α₁ x
  have hmean (s : ℝ≥0) (ω : SingleWienerSpace) :
      policyMean (θopt ϑ s ω) = lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (Xopt ϑ s ω) := by
    change policyMean (optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ (Xopt ϑ s ω)) =
      _
    rw [funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂ α₁ _)]
    exact policyMean_gaussianPDFReal _ hv_pos
  have hvar (s : ℝ≥0) (ω : SingleWienerSpace) :
      policyVar (θopt ϑ s ω) = lqOptimalPolicyVar lam K D σHigh α₂ := by
    change policyVar (optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ (Xopt ϑ s ω)) = _
    rw [funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂ α₁ _)]
    exact policyVar_gaussianPDFReal _ hv_pos
  have hXopt_ol : IsStrongGSDESolution ϑ x (exploratoryDriftCoeff A F (θopt ϑ))
      (exploratoryVolCoeff C D (θopt ϑ)) (Xopt ϑ) := by
    rw [isStrongGSDESolution_iff]
    have hm := isStrongGSDESolution_iff.mp hXopt_sol
    have hbd : (fun s ω ↦ exploratoryDriftCoeff A F (θopt ϑ) s (Xopt ϑ s ω) ω) =
        fun s ω ↦ closedLoopA1 A F C D I K σHigh α₂ * Xopt ϑ s ω +
          closedLoopA2 F D Q K σHigh α₂ α₁ := by
      ext s ω
      rw [exploratoryDriftCoeff_apply, hmean s ω, ← lqDrift_def, lqDrift_lqOptimalPolicyMean]
    have hsd : (fun (_ : Unit) s ω ↦
          exploratoryVolCoeff C D (θopt ϑ) s (Xopt ϑ s ω) ω * ϑ s ω) =
        fun (_ : Unit) s ω ↦
          Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * Xopt ϑ s ω +
            closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh α₂)) *
          ϑ s ω := by
      ext _ s ω
      rw [exploratoryVolCoeff_apply, hmean s ω, hvar s ω, max_eq_right hv_pos.le,
        max_eq_right hC₁_nn, ← lqVol_def, lqVol_lqOptimalPolicyMean,
        ← closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
    rwa [hbd, hsd]
  have hbi_μ : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      (fun s ω ↦ policyMean (θopt ϑ s ω)) := by
    rw [show (fun s ω ↦ policyMean (θopt ϑ s ω)) =
        fun s ω ↦ lqFeedbackGain F C D I K σHigh α₂ * Xopt ϑ s ω +
          lqFeedbackIntercept F D Q K σHigh α₂ α₁ by
      ext s ω; rw [hmean s ω, lqOptimalPolicyMean_eq_gain_add_intercept]]
    exact (hXopt_sol.brownianIntegrable.const_mul _).add
      ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩)
  have hbi_v : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
      (fun s ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ s ω)))) := by
    have hconst : (fun s ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ s ω)))) =
        fun _ _ ↦ Real.sqrt (lqOptimalPolicyVar lam K D σHigh α₂) := by
      ext s ω; rw [hvar s ω, max_eq_right hv_pos.le]
    rw [hconst]
    exact (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩
  have hLip : IsLipschitzGSDECoeff (exploratoryDriftCoeff A F (θopt ϑ))
      (exploratoryVolCoeff C D (θopt ϑ)) := by
    rw [exploratoryDriftCoeff_def, exploratoryVolCoeff_def]
    exact isLipschitzGSDECoeff_of_affine_exploratory A F C D hbi_μ (fun _ _ ↦ le_max_left 0 _) hbi_v
  rw [exploratoryState_def]
  exact (indist_strongGSDESolution hϑ hLip hXopt_ol).symm

/-- Pathwise indistinguishability identifying the open-loop `nonExploratoryState` under
`optimalNonExploratoryControl` with `optimalNonExploratoryState`. -/
theorem nonExploratoryState_optimal_indist (A F C D I Q K : ℝ)
    {σLow σHigh : ℝ} {ϑ : VolatilityProcess} (hϑ : IsAdmissibleVolatility σLow σHigh ϑ)
    (α₂ α₁ x : ℝ) :
    nonExploratoryState A F C D x (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) ϑ
      ≡ᵐ[stdWienerInfinitePi] optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x ϑ := by
  let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
  let xopt := optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x
  have hxopt_sol := isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K α₂ α₁ x
  have hxopt_ol : IsStrongGSDESolution ϑ x (nonExploratoryDriftCoeff A F (uopt ϑ))
      (nonExploratoryVolCoeff C D (uopt ϑ)) (xopt ϑ) := by
    rw [isStrongGSDESolution_iff]
    have hm := isStrongGSDESolution_iff.mp hxopt_sol
    have hbd : (fun s ω ↦ nonExploratoryDriftCoeff A F (uopt ϑ) s (xopt ϑ s ω) ω) =
        fun s ω ↦ closedLoopA1 A F C D I K σHigh α₂ * xopt ϑ s ω +
          closedLoopA2 F D Q K σHigh α₂ α₁ := by
      ext s ω; simp only [nonExploratoryDriftCoeff_apply, uopt, optimalNonExploratoryControl_apply]
      rw [← lqDrift_def, lqDrift_lqOptimalPolicyMean]
    have hsd : (fun (_ : Unit) s ω ↦
          nonExploratoryVolCoeff C D (uopt ϑ) s (xopt ϑ s ω) ω * ϑ s ω) =
        fun (_ : Unit) s ω ↦ (closedLoopB1 F C D I K σHigh α₂ * xopt ϑ s ω +
          closedLoopB2 F D Q K σHigh α₂ α₁) * ϑ s ω := by
      ext _ s ω; simp only [nonExploratoryVolCoeff_apply, uopt, optimalNonExploratoryControl_apply]
      rw [← lqVol_def, lqVol_lqOptimalPolicyMean]
    rwa [hbd, hsd]
  have hbi_u : BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (uopt ϑ) := by
    have hu_eq : uopt ϑ = fun s ω ↦
        lqFeedbackGain F C D I K σHigh α₂ * xopt ϑ s ω +
          lqFeedbackIntercept F D Q K σHigh α₂ α₁ := by
      ext s ω; exact lqOptimalPolicyMean_eq_gain_add_intercept F C D I Q K σHigh α₂ α₁ _
    rw [hu_eq]
    exact (hxopt_sol.brownianIntegrable.const_mul _).add
      ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩)
  have hLip := isLipschitzGSDECoeff_of_affine_control A F C D hbi_u
  rw [nonExploratoryState_def]
  exact (indist_strongGSDESolution hϑ hLip hxopt_ol).symm

end ClosedLoopPolicies

/-! ### 2. Admissibility of closed-loop exploratory and non-exploratory LQ policies -/

section ClosedLoopAdmissibility

/-- Discounted transversality and infinite-horizon `L²` integrability for any strong $G$-SDE
solution dominated by an affine-variance quadratic generator under `2 * A₁ + σHigh ^ 2 * B₁ ^ 2
< ρ`. -/
theorem affine_sq_dom_integrable {σLow σHigh ρ A₁ A₂ B₁ B₂ C₁ x : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ)
    (hdom : 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ)
    {bCtrl σCtrl : VolatilityProcess → ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (bCtrl ϑ) (σCtrl ϑ) (X ϑ))
    (hcoeff : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤
          2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2) :
    TransversalityCondition σLow σHigh ρ X ∧
    (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi)) ∧
    IsScenarioIntegrable σLow σHigh
      (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume) ∧
    ∃ C ≥ 0, ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi ≤ C := by
  have hasymp := affine_exploratory_asymptotic_and_integrable h₀ hσ x hX hρ hdom hcoeff
  let ε : ℝ := (ρ - (2 * A₁ + σHigh ^ 2 * B₁ ^ 2)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let α : ℝ := 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 + ε
  let β : ℝ := (A₂ + σHigh ^ 2 * B₁ * B₂) ^ 2 / ε + σHigh ^ 2 * (B₂ ^ 2 + C₁)
  have hρα : α < ρ := by dsimp only [α, ε]; linarith
  have hgen : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace),
        2 * y * bCtrl ϑ s y ω + (σCtrl ϑ s y ω) ^ 2 * σHigh ^ 2 ≤ α * y ^ 2 + β :=
    fun ϑ hϑ s y ω ↦
      (hcoeff ϑ hϑ s y ω).trans (affine_exploratory_generator_le_eps hε A₁ A₂ B₁ B₂ C₁ σHigh y)
  have hsiT (T : ℝ≥0) : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ (X ϑ T ω) ^ 2) := by
    refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦
      ((hX ϑ hϑ).memLp T).integrable_sq, ⟨0, ?_⟩,
      ⟨Real.exp (α * (T : ℝ)) * x ^ 2 + β * ∫ s in (0 : ℝ)..(T : ℝ),
        Real.exp (α * ((T : ℝ) - s)), ?_⟩⟩
    · rintro _ ⟨ϑ, -, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      exact (hX ϑ hϑ).integral_sq_le_exp_gronwall h₀ hϑ (hgen ϑ hϑ) T
  have hprod (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    (hX ϑ hϑ).integrable_and_integral_exp_neg_mul_sq_le h₀ hϑ hρα hρ (hgen ϑ hϑ)
  refine ⟨TransversalityCondition.of_tendsto_zero hsiT hasymp.1, fun ϑ hϑ ↦ (hprod ϑ hϑ).1,
    hasymp.2.1, x ^ 2 / (ρ - α) + max 0 β / (ρ * (ρ - α)), by positivity,
    fun ϑ hϑ ↦ (hprod ϑ hϑ).2.2.2⟩

/-- Discounted absolute integrability and scenario-integrability for any strongly predictable
function dominated quadratically by a discounted `L²` state process `X`. -/
theorem quadratic_reward_integrable_of_sq {σLow σHigh ρ : ℝ} (hρ : 0 < ρ)
    {X : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX_prod : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2)
        (nnvolume.prod stdWienerInfinitePi))
    (hX_bd : ∃ C ≥ 0, ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume)
        ∂stdWienerInfinitePi ≤ C)
    {f : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hf_meas : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStronglyPredictable singleWienerFiltration (f ϑ))
    {C₂ C₀ : ℝ} (hC₂ : 0 ≤ C₂)
    (hle : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ s ω, |f ϑ s ω| ≤ C₂ * (X ϑ s ω) ^ 2 + C₀) :
    (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * |f ϑ p.1 p.2|)
        (nnvolume.prod stdWienerInfinitePi)) ∧
    IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * |f ϑ s ω| ∂nnvolume) := by
  have := sigmaFinite_nnvolume_lqc
  obtain ⟨CX, _, hCX⟩ := hX_bd
  have hE_int := integrable_exp_neg_mul_prod_nnvolume hρ
  have hint (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * |f ϑ p.1 p.2|)
        (nnvolume.prod stdWienerInfinitePi) := by
    have hdom : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        C₂ * (Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2) +
          C₀ * Real.exp (-ρ * (p.1 : ℝ))) (nnvolume.prod stdWienerInfinitePi) :=
      ((hX_prod ϑ hϑ).const_mul C₂).add (hE_int.const_mul C₀)
    have hfm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) * |f ϑ p.1 p.2|) (nnvolume.prod stdWienerInfinitePi) := by
      have hm := ((hf_meas ϑ hϑ).mono singleWienerFiltration.predictable_le_prod).measurable
      exact (((Real.continuous_exp.measurable.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst)))).mul
        (continuous_abs.measurable.comp hm)).aestronglyMeasurable
    refine hdom.mono' hfm (Filter.Eventually.of_forall fun p ↦ ?_)
    have hle_p := hle ϑ hϑ p.1 p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_abs]
    nlinarith [Real.exp_pos (-ρ * (p.1 : ℝ))]
  have hbd_tot : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * |f ϑ s ω| ∂nnvolume) ∂stdWienerInfinitePi ≤
        C₂ * CX + C₀ / ρ := fun ϑ hϑ ↦ by
    have hprod_le : ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * |f ϑ p.1 p.2|
        ∂(nnvolume.prod stdWienerInfinitePi) ≤
        ∫ p, (C₂ * (Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2) +
          C₀ * Real.exp (-ρ * (p.1 : ℝ))) ∂(nnvolume.prod stdWienerInfinitePi) := by
      refine integral_mono (hint ϑ hϑ) (((hX_prod ϑ hϑ).const_mul C₂).add (hE_int.const_mul C₀))
        fun p ↦ by
          have hle_p := hle ϑ hϑ p.1 p.2
          nlinarith [Real.exp_pos (-ρ * (p.1 : ℝ))]
    have hsplit : ∫ p, (C₂ * (Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2) +
          C₀ * Real.exp (-ρ * (p.1 : ℝ))) ∂(nnvolume.prod stdWienerInfinitePi) =
        C₂ * ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2
          ∂(nnvolume.prod stdWienerInfinitePi) +
        C₀ * ∫ p, Real.exp (-ρ * (p.1 : ℝ)) ∂(nnvolume.prod stdWienerInfinitePi) := by
      rw [integral_add ((hX_prod ϑ hϑ).const_mul C₂) (hE_int.const_mul C₀),
        integral_const_mul, integral_const_mul]
    have hX_eval : ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (X ϑ p.1 p.2) ^ 2
        ∂(nnvolume.prod stdWienerInfinitePi) =
        ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume)
          ∂stdWienerInfinitePi :=
      integral_prod_symm _ (hX_prod ϑ hϑ)
    have hE_eval : ∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ))
        ∂(nnvolume.prod stdWienerInfinitePi) = 1 / ρ := by
      rw [integral_prod _ hE_int]
      simp only [integral_const, measure_univ, ENNReal.toReal_one, Measure.real, smul_eq_mul,
        one_mul]
      exact integral_exp_neg_mul_nnvolume hρ
    rw [← integral_prod_symm _ (hint ϑ hϑ)]
    calc ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * |f ϑ p.1 p.2| ∂(nnvolume.prod stdWienerInfinitePi)
        ≤ C₂ * (∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (X ϑ s ω) ^ 2 ∂nnvolume)
            ∂stdWienerInfinitePi) + C₀ * (1 / ρ) := by
          rw [hX_eval, hE_eval] at hsplit; linarith
      _ ≤ C₂ * CX + C₀ / ρ := by
          have := mul_le_mul_of_nonneg_left (hCX ϑ hϑ) hC₂
          linarith [show C₀ * (1 / ρ) = C₀ / ρ by ring]
  refine ⟨hint, isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ (hint ϑ hϑ).integral_prod_right,
    ⟨0, ?_⟩, ⟨C₂ * CX + C₀ / ρ, ?_⟩⟩⟩
  · rintro _ ⟨ϑ, -, rfl⟩
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  · rintro _ ⟨ϑ, hϑ, rfl⟩; exact hbd_tot ϑ hϑ

/-- Admissibility `θ* ∈ 𝒜(x)` of `optimalExploratoryControl` whenever `0 ≤ σLow ≤ σHigh`, `0 < ρ`,
`0 < K`, `0 < lam`, `α₂ ≤ 0`, and `2 * closedLoopA1 + σHigh ^ 2 * closedLoopB1 ^ 2 < ρ`. -/
theorem optimalExploratoryControl_admissible {σLow σHigh ρ K lam α₂ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hα₂ : α₂ ≤ 0) (A F C D M I P Q α₁ x : ℝ)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh α₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ) :
    IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
      (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) := by
  have := sigmaFinite_nnvolume_lqc
  let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
  let Xopt := optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x
  have hv_pos := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  let vNN : ℝ≥0 := ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv_pos.le⟩
  have hC₁_nn : 0 ≤ closedLoopC1 lam K D σHigh α₂ := by
    rw [closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]; positivity
  have hθ_eq (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      θopt ϑ s ω =
        gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (Xopt ϑ s ω)) vNN := by
    ext u; exact optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂ α₁ _ u
  have hmean (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      policyMean (θopt ϑ s ω) = lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (Xopt ϑ s ω) := by
    rw [hθ_eq ϑ s ω]; exact policyMean_gaussianPDFReal _ hv_pos
  have hvar (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
      policyVar (θopt ϑ s ω) = lqOptimalPolicyVar lam K D σHigh α₂ := by
    rw [hθ_eq ϑ s ω]; exact policyVar_gaussianPDFReal _ hv_pos
  have hXopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam α₂ α₁ x
  have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
      (_ : SingleWienerSpace) :
      2 * y * (closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁) +
        (Real.sqrt ((closedLoopB1 F C D I K σHigh α₂ * y +
          closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
          max 0 (closedLoopC1 lam K D σHigh α₂))) ^ 2 * σHigh ^ 2 ≤
        2 * y * (closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁) +
          ((closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 +
            closedLoopC1 lam K D σHigh α₂) * σHigh ^ 2 := by
    rw [max_eq_right hC₁_nn, Real.sq_sqrt (by positivity)]
  obtain ⟨htrans_Xopt, hXopt_prod, -, CX, hCX_nn, hCX⟩ :=
    affine_sq_dom_integrable h₀ hσ hρ hdom hXopt_sol hcoeff
  have h1 : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂stdWienerInfinitePi,
        IsActionDensity Set.univ (θopt ϑ t ω) ∧
        Integrable (fun u ↦ u * θopt ϑ t ω u) volume ∧
        Integrable (fun u ↦ u ^ 2 * θopt ϑ t ω u) volume ∧
        Integrable (fun u ↦ θopt ϑ t ω u * Real.log (θopt ϑ t ω u)) volume) ∧
      ∀ᵐ p ∂(nnvolume.prod stdWienerInfinitePi),
        IsActionDensity Set.univ (θopt ϑ p.1 p.2) ∧
        Integrable (fun u ↦ u * θopt ϑ p.1 p.2 u) volume ∧
        Integrable (fun u ↦ u ^ 2 * θopt ϑ p.1 p.2 u) volume ∧
        Integrable (fun u ↦ θopt ϑ p.1 p.2 u * Real.log (θopt ϑ p.1 p.2 u)) volume := by
    intro ϑ _
    have hall : ∀ s ω, IsActionDensity Set.univ (θopt ϑ s ω) ∧
        Integrable (fun u ↦ u * θopt ϑ s ω u) volume ∧
        Integrable (fun u ↦ u ^ 2 * θopt ϑ s ω u) volume ∧
        Integrable (fun u ↦ θopt ϑ s ω u * Real.log (θopt ϑ s ω u)) volume := fun s ω ↦ by
      rw [hθ_eq ϑ s ω]
      exact ⟨isActionDensity_gaussianPDFReal _ hv_pos, integrable_mul_gaussianPDFReal _ vNN,
        integrable_sq_mul_gaussianPDFReal _ vNN,
        integrableOn_univ.mp (integrableOn_mul_log_gaussianPDFReal _ hv_pos)⟩
    exact ⟨fun t ↦ .of_forall fun ω ↦ hall t ω, .of_forall fun p ↦ hall p.1 p.2⟩
  have h2 : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      (∀ S : Set ℝ, MeasurableSet S →
        IsStronglyPredictable singleWienerFiltration (fun t ω ↦ ∫ u in S, θopt ϑ t ω u)) ∧
      IsStronglyPredictable singleWienerFiltration (fun t ω ↦ policyMean (θopt ϑ t ω)) ∧
      IsStronglyPredictable singleWienerFiltration
        (fun t ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ t ω)))) ∧
      IsStronglyPredictable singleWienerFiltration
        (fun t ω ↦ actionEntropy Set.univ (θopt ϑ t ω)) := by
    intro ϑ hϑ
    have hXp := (hXopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X
    have hmean_cont : Continuous (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁) := by
      rw [funext (lqOptimalPolicyMean_eq_gain_add_intercept F C D I Q K σHigh α₂ α₁)]
      exact (continuous_const.mul continuous_id).add continuous_const
    have hmean_pred : IsStronglyPredictable singleWienerFiltration
        (fun t ω ↦ policyMean (θopt ϑ t ω)) := by
      rw [show (fun t ω ↦ policyMean (θopt ϑ t ω)) =
          fun t ω ↦ lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (Xopt ϑ t ω) by
        ext t ω; exact hmean ϑ t ω]
      exact hmean_cont.comp_stronglyMeasurable hXp
    refine ⟨fun S _ ↦ ?_, hmean_pred, ?_, ?_⟩
    · rw [show (fun t ω ↦ ∫ u in S, θopt ϑ t ω u) =
          fun t ω ↦ (fun m ↦ ∫ u in S, gaussianPDFReal m vNN u)
            (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (Xopt ϑ t ω)) by
        ext t ω; rw [hθ_eq ϑ t ω]]
      exact (continuous_setIntegral_gaussianPDFReal S vNN).comp_stronglyMeasurable
        (hmean_cont.comp_stronglyMeasurable hXp)
    · rw [show (fun t ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ t ω)))) =
          fun _ _ ↦ Real.sqrt (lqOptimalPolicyVar lam K D σHigh α₂) by
        ext t ω; rw [hvar ϑ t ω, max_eq_right hv_pos.le]]
      exact stronglyMeasurable_const
    · rw [show (fun t ω ↦ actionEntropy Set.univ (θopt ϑ t ω)) =
          fun _ _ ↦ (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
            lqOptimalPolicyVar lam K D σHigh α₂) by
        ext t ω; rw [hθ_eq ϑ t ω, actionEntropy_gaussianPDFReal _ hv_pos]]
      exact stronglyMeasurable_const
  let L := lqFeedbackGain F C D I K σHigh α₂
  let m := lqFeedbackIntercept F D Q K σHigh α₂ α₁
  let vopt := lqOptimalPolicyVar lam K D σHigh α₂
  have hbi : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun t ω ↦ policyMean (θopt ϑ t ω)) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun t ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ t ω)))) := fun ϑ hϑ ↦ by
    refine ⟨?_, ?_⟩
    · rw [show (fun t ω ↦ policyMean (θopt ϑ t ω)) = fun t ω ↦ L * Xopt ϑ t ω + m by
        ext t ω; rw [hmean ϑ t ω, lqOptimalPolicyMean_eq_gain_add_intercept]]
      exact ((hXopt_sol ϑ hϑ).brownianIntegrable.const_mul L).add
        ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
          ⟨stronglyMeasurable_const, memLp_const m⟩)
    · rw [show (fun t ω ↦ Real.sqrt (max 0 (policyVar (θopt ϑ t ω)))) =
          fun _ _ ↦ Real.sqrt vopt by
        ext t ω; rw [hvar ϑ t ω, max_eq_right hv_pos.le]]
      exact (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩
  have h3a (T : ℝ≥0) : IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦
      ∫ s in Set.Ioc 0 T, (policyMean (θopt ϑ s ω)) ^ 2 +
        max 0 (policyVar (θopt ϑ s ω)) ∂nnvolume) := by
    have hpt (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
        (policyMean (θopt ϑ s ω)) ^ 2 + max 0 (policyVar (θopt ϑ s ω)) ≤
          2 * L ^ 2 * (Xopt ϑ s ω) ^ 2 + (2 * m ^ 2 + vopt) := by
      rw [hmean ϑ s ω, hvar ϑ s ω, lqOptimalPolicyMean_eq_gain_add_intercept,
        max_eq_right hv_pos.le]
      nlinarith [sq_nonneg (L * Xopt ϑ s ω - m)]
    have hprod_ctrl (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          (policyMean (θopt ϑ p.1 p.2)) ^ 2 + max 0 (policyVar (θopt ϑ p.1 p.2)))
          ((timeMeasure T).prod stdWienerInfinitePi) := by
      have hm1 := ((hbi ϑ hϑ).1.memLp_timeMeasure T).integrable_sq
      have hm2 : Integrable (fun _ : ℝ≥0 × SingleWienerSpace ↦ max 0 vopt)
          ((timeMeasure T).prod stdWienerInfinitePi) := integrable_const _
      have hrew : (fun p : ℝ≥0 × SingleWienerSpace ↦
          (policyMean (θopt ϑ p.1 p.2)) ^ 2 + max 0 (policyVar (θopt ϑ p.1 p.2))) =
          fun p ↦ (policyMean (θopt ϑ p.1 p.2)) ^ 2 + max 0 vopt := by
        ext p; rw [hvar ϑ p.1 p.2]
      rw [hrew]; exact hm1.add hm2
    have hbd (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        ∫ ω, (∫ s in Set.Ioc 0 T, (policyMean (θopt ϑ s ω)) ^ 2 +
          max 0 (policyVar (θopt ϑ s ω)) ∂nnvolume) ∂stdWienerInfinitePi ≤
          2 * L ^ 2 * (Real.exp (ρ * (T : ℝ)) * CX) + (2 * m ^ 2 + vopt) * (T : ℝ) := by
      have hX_prod_sq : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (Xopt ϑ p.1 p.2) ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        ((hXopt_sol ϑ hϑ).brownianIntegrable.memLp_timeMeasure T).integrable_sq
      have hprod_eq : (nnvolume.prod stdWienerInfinitePi).restrict (Set.Ioc 0 T ×ˢ Set.univ) =
          (timeMeasure T).prod stdWienerInfinitePi := by
        rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
      have hX_disc_tm : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2)
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        hprod_eq ▸ (hXopt_prod ϑ hϑ).integrableOn
      have hX_Ioc_le : ∫ p, (Xopt ϑ p.1 p.2) ^ 2 ∂((timeMeasure T).prod stdWienerInfinitePi) ≤
          Real.exp (ρ * (T : ℝ)) * CX := by
        have htm_le : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
        have hpt_ae : ∀ᵐ p ∂((timeMeasure T).prod stdWienerInfinitePi),
            (Xopt ϑ p.1 p.2) ^ 2 ≤ Real.exp (ρ * (T : ℝ)) *
              (Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2) := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually htm_le]
            with p hp
          have hexp_le : Real.exp (-ρ * (T : ℝ)) ≤ Real.exp (-ρ * (p.1 : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hp])
          have hmul : Real.exp (ρ * (T : ℝ)) * Real.exp (-ρ * (T : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          calc (Xopt ϑ p.1 p.2) ^ 2
              = Real.exp (ρ * (T : ℝ)) *
                  (Real.exp (-ρ * (T : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2) := by
                rw [← mul_assoc, hmul, one_mul]
            _ ≤ Real.exp (ρ * (T : ℝ)) *
                  (Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2) := by
                gcongr
        have hdisc_le : ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2
              ∂((timeMeasure T).prod stdWienerInfinitePi) ≤ CX := by
          have hm : ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2
                ∂((timeMeasure T).prod stdWienerInfinitePi) ≤
              ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2
                ∂(nnvolume.prod stdWienerInfinitePi) := by
            rw [← hprod_eq]
            exact setIntegral_le_integral (hXopt_prod ϑ hϑ)
              (.of_forall fun p ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          have heq : ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2
                ∂(nnvolume.prod stdWienerInfinitePi) =
              ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * (Xopt ϑ s ω) ^ 2 ∂nnvolume)
                ∂stdWienerInfinitePi := integral_prod_symm _ (hXopt_prod ϑ hϑ)
          exact hm.trans (heq ▸ hCX ϑ hϑ)
        calc ∫ p, (Xopt ϑ p.1 p.2) ^ 2 ∂((timeMeasure T).prod stdWienerInfinitePi)
            ≤ ∫ p, Real.exp (ρ * (T : ℝ)) *
                (Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2)
                ∂((timeMeasure T).prod stdWienerInfinitePi) :=
              integral_mono_ae hX_prod_sq (hX_disc_tm.const_mul _) hpt_ae
          _ = Real.exp (ρ * (T : ℝ)) * ∫ p, Real.exp (-ρ * (p.1 : ℝ)) * (Xopt ϑ p.1 p.2) ^ 2
                ∂((timeMeasure T).prod stdWienerInfinitePi) := integral_const_mul _ _
          _ ≤ Real.exp (ρ * (T : ℝ)) * CX :=
              mul_le_mul_of_nonneg_left hdisc_le (Real.exp_pos _).le
      have hdom_int : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          2 * L ^ 2 * (Xopt ϑ p.1 p.2) ^ 2 + (2 * m ^ 2 + vopt))
          ((timeMeasure T).prod stdWienerInfinitePi) :=
        (hX_prod_sq.const_mul (2 * L ^ 2)).add (integrable_const _)
      have hconst_eval : ∫ _ : ℝ≥0 × SingleWienerSpace, (2 * m ^ 2 + vopt)
          ∂((timeMeasure T).prod stdWienerInfinitePi) = (2 * m ^ 2 + vopt) * (T : ℝ) := by
        rw [integral_const, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          timeMeasure_univ, measure_univ, mul_one, ENNReal.coe_toReal, smul_eq_mul, mul_comm]
      calc ∫ ω, (∫ s in Set.Ioc 0 T, (policyMean (θopt ϑ s ω)) ^ 2 +
            max 0 (policyVar (θopt ϑ s ω)) ∂nnvolume) ∂stdWienerInfinitePi
          = ∫ p, (policyMean (θopt ϑ p.1 p.2)) ^ 2 + max 0 (policyVar (θopt ϑ p.1 p.2))
              ∂((timeMeasure T).prod stdWienerInfinitePi) := by
            simp_rw [← timeMeasure_eq_nnvolume_restrict]
            exact (integral_prod_symm _ (hprod_ctrl ϑ hϑ)).symm
        _ ≤ ∫ p, (2 * L ^ 2 * (Xopt ϑ p.1 p.2) ^ 2 + (2 * m ^ 2 + vopt))
              ∂((timeMeasure T).prod stdWienerInfinitePi) :=
            integral_mono (hprod_ctrl ϑ hϑ) hdom_int fun p ↦ hpt ϑ p.1 p.2
        _ = 2 * L ^ 2 * ∫ p, (Xopt ϑ p.1 p.2) ^ 2 ∂((timeMeasure T).prod stdWienerInfinitePi) +
              (2 * m ^ 2 + vopt) * (T : ℝ) := by
            rw [integral_add (hX_prod_sq.const_mul (2 * L ^ 2)) (integrable_const _),
              integral_const_mul, hconst_eval]
        _ ≤ 2 * L ^ 2 * (Real.exp (ρ * (T : ℝ)) * CX) + (2 * m ^ 2 + vopt) * (T : ℝ) := by
            gcongr
    refine isScenarioIntegrable_iff.mpr ⟨fun ϑ hϑ ↦ by
      simpa only [timeMeasure_eq_nnvolume_restrict] using (hprod_ctrl ϑ hϑ).integral_prod_right,
      ⟨0, ?_⟩, ⟨2 * L ^ 2 * (Real.exp (ρ * (T : ℝ)) * CX) + (2 * m ^ 2 + vopt) * (T : ℝ), ?_⟩⟩
    · rintro _ ⟨ϑ, -, rfl⟩
      exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        add_nonneg (sq_nonneg _) (le_max_left _ _)
    · rintro _ ⟨ϑ, hϑ, rfl⟩; exact hbd ϑ hϑ
  have hind : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      exploratoryState A F C D x θopt ϑ ≡ᵐ[stdWienerInfinitePi] Xopt ϑ := fun ϑ hϑ ↦
    exploratoryState_optimal_indist A F C D I Q hK hlam hϑ hα₂ α₁ x
  have h4 : TransversalityCondition σLow σHigh ρ (exploratoryState A F C D x θopt) :=
    transversalityCondition_congr_indist hind htrans_Xopt
  have h5 : (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ p.1 p.2)
            (θopt ϑ p.1 p.2)|) (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ s ω)
          (θopt ϑ s ω)| ∂nnvolume) := by
    let a₂ : ℝ := -((M / 2) + I * L + (K / 2) * L ^ 2)
    let a₁ : ℝ := -(I * m + K * L * m + P + Q * L)
    let a₀ : ℝ := -((K / 2) * m ^ 2 + Q * m) - (K / 2) * vopt +
      (lam / 2) * Real.log (2 * Real.pi * Real.exp 1 * vopt)
    let phi : ℝ → ℝ := fun y ↦ a₂ * y ^ 2 + a₁ * y + a₀
    have hphi_eq (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
        lqRunningReturn M I K P Q lam (Xopt ϑ s ω) (θopt ϑ s ω) = phi (Xopt ϑ s ω) := by
      rw [hθ_eq ϑ s ω, lqRunningReturn_gaussianPDFReal M I K P Q lam (Xopt ϑ s ω) _ hv_pos,
        lqReward_def, lqOptimalPolicyMean_eq_gain_add_intercept]
      dsimp only [phi, a₂, a₁, a₀, L, m, vopt]; ring
    have hphi_cont : Continuous phi :=
      ((continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul continuous_id)).add continuous_const
    have hfX_meas (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        IsStronglyPredictable singleWienerFiltration
          (fun s ω ↦ lqRunningReturn M I K P Q lam (Xopt ϑ s ω) (θopt ϑ s ω)) := by
      rw [show (fun s ω ↦ lqRunningReturn M I K P Q lam (Xopt ϑ s ω) (θopt ϑ s ω)) =
          fun s ω ↦ phi (Xopt ϑ s ω) by ext s ω; exact hphi_eq ϑ s ω]
      exact hphi_cont.comp_stronglyMeasurable
        (hXopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X
    let C₂ : ℝ := |a₂| + |a₁| / 2
    let C₀ : ℝ := |a₁| / 2 + |a₀|
    have hphi_le (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
        |lqRunningReturn M I K P Q lam (Xopt ϑ s ω) (θopt ϑ s ω)| ≤ C₂ * (Xopt ϑ s ω) ^ 2 + C₀ := by
      rw [hphi_eq ϑ s ω]; dsimp only [phi, C₂, C₀]
      have hy : |Xopt ϑ s ω| ≤ ((Xopt ϑ s ω) ^ 2 + 1) / 2 := by
        have h0 : 0 ≤ (|Xopt ϑ s ω| - 1) ^ 2 := sq_nonneg _
        have hsq : (|Xopt ϑ s ω| - 1) ^ 2 = (Xopt ϑ s ω) ^ 2 - 2 * |Xopt ϑ s ω| + 1 := by
          calc (|Xopt ϑ s ω| - 1) ^ 2 = |Xopt ϑ s ω| ^ 2 - 2 * |Xopt ϑ s ω| + 1 := by ring
            _ = (Xopt ϑ s ω) ^ 2 - 2 * |Xopt ϑ s ω| + 1 := by rw [sq_abs]
        linarith
      calc |a₂ * (Xopt ϑ s ω) ^ 2 + a₁ * Xopt ϑ s ω + a₀|
          ≤ |a₂ * (Xopt ϑ s ω) ^ 2 + a₁ * Xopt ϑ s ω| + |a₀| := abs_add_le _ _
        _ ≤ |a₂ * (Xopt ϑ s ω) ^ 2| + |a₁ * Xopt ϑ s ω| + |a₀| := by gcongr; exact abs_add_le _ _
        _ = |a₂| * (Xopt ϑ s ω) ^ 2 + |a₁| * |Xopt ϑ s ω| + |a₀| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ |a₂| * (Xopt ϑ s ω) ^ 2 + |a₁| * (((Xopt ϑ s ω) ^ 2 + 1) / 2) + |a₀| := by gcongr
        _ = (|a₂| + |a₁| / 2) * (Xopt ϑ s ω) ^ 2 + (|a₁| / 2 + |a₀|) := by ring
    obtain ⟨hfX_prod, hfX_si⟩ := quadratic_reward_integrable_of_sq hρ hXopt_prod
      ⟨CX, hCX_nn, hCX⟩ hfX_meas (by positivity) hphi_le
    have hprodY (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ p.1 p.2)
            (θopt ϑ p.1 p.2)|) (nnvolume.prod stdWienerInfinitePi) := by
      refine (hfX_prod ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind ϑ hϑ)]
        with p hp
      rw [hp p.1]
    have hae_int (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ s ω)
            (θopt ϑ s ω)| ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqRunningReturn M I K P Q lam (Xopt ϑ s ω) (θopt ϑ s ω)| ∂nnvolume := by
      filter_upwards [hind ϑ hϑ] with ω hω
      congr 1 with s; rw [hω s]
    obtain ⟨hsi_int, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isScenarioIntegrable_iff.mp hfX_si
    refine ⟨hprodY, isScenarioIntegrable_iff.mpr
      ⟨fun ϑ hϑ ↦ (hsi_int ϑ hϑ).congr (hae_int ϑ hϑ).symm, ⟨a, ?_⟩, ⟨b, ?_⟩⟩⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae_int ϑ hϑ)] using ha ⟨ϑ, hϑ, rfl⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae_int ϑ hϑ)] using hb ⟨ϑ, hϑ, rfl⟩
  exact isAdmissibleExploratoryLQControl_iff.mpr ⟨h1, h2, ⟨h3a, hbi⟩, h4, h5⟩

/-- Admissibility `u* ∈ 𝒜^{ne}(x)` of `optimalNonExploratoryControl` whenever
`0 ≤ σLow ≤ σHigh`, `0 < ρ`, and
`2 * closedLoopA1 + σHigh ^ 2 * closedLoopB1 ^ 2 < ρ`. -/
theorem optimalNonExploratoryControl_admissible {σLow σHigh ρ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ)
    (A F C D M I K P Q α₂ α₁ x : ℝ)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh α₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ) :
    IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
      (optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x) := by
  have := sigmaFinite_nnvolume_lqc
  let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
  let xopt := optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x
  let L := lqFeedbackGain F C D I K σHigh α₂
  let m := lqFeedbackIntercept F D Q K σHigh α₂ α₁
  have hxopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :=
    isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K α₂ α₁ x
  have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
      (_ : SingleWienerSpace) :
      2 * y * (closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁) +
        (closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 *
          σHigh ^ 2 ≤
        2 * y * (closedLoopA1 A F C D I K σHigh α₂ * y + closedLoopA2 F D Q K σHigh α₂ α₁) +
          ((closedLoopB1 F C D I K σHigh α₂ * y +
            closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 + 0) * σHigh ^ 2 := by
    rw [add_zero]
  obtain ⟨htrans_xopt, hxopt_prod, -, Cx, hCx_nn, hCx⟩ :=
    affine_sq_dom_integrable h₀ hσ hρ hdom hxopt_sol hcoeff
  have h1 : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStronglyPredictable singleWienerFiltration (uopt ϑ) ∧
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi (uopt ϑ) := fun ϑ hϑ ↦ by
    have hu_eq : uopt ϑ = fun s ω ↦ L * xopt ϑ s ω + m := by
      ext s ω; exact lqOptimalPolicyMean_eq_gain_add_intercept F C D I Q K σHigh α₂ α₁ _
    have hcont : Continuous (fun y : ℝ ↦ L * y + m) :=
      (continuous_const.mul continuous_id).add continuous_const
    refine ⟨?_, ?_⟩
    · rw [hu_eq]
      exact hcont.comp_stronglyMeasurable
        (hxopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X
    · rw [hu_eq]
      exact ((hxopt_sol ϑ hϑ).brownianIntegrable.const_mul L).add
        ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
          ⟨stronglyMeasurable_const, memLp_const m⟩)
  have hind : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      nonExploratoryState A F C D x uopt ϑ ≡ᵐ[stdWienerInfinitePi] xopt ϑ := fun ϑ hϑ ↦
    nonExploratoryState_optimal_indist A F C D I Q K hϑ α₂ α₁ x
  have h2 : TransversalityCondition σLow σHigh ρ (nonExploratoryState A F C D x uopt) :=
    transversalityCondition_congr_indist hind htrans_xopt
  have h34 : (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ p.1 p.2)
            (uopt ϑ p.1 p.2)|) (nnvolume.prod stdWienerInfinitePi)) ∧
      IsScenarioIntegrable σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        |lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ s ω)
          (uopt ϑ s ω)| ∂nnvolume) := by
    let a₂ : ℝ := -((M / 2) + I * L + (K / 2) * L ^ 2)
    let a₁ : ℝ := -(I * m + K * L * m + P + Q * L)
    let a₀ : ℝ := -((K / 2) * m ^ 2 + Q * m)
    let phi : ℝ → ℝ := fun y ↦ a₂ * y ^ 2 + a₁ * y + a₀
    have hphi_eq (ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
        lqReward M I K P Q (xopt ϑ s ω) (uopt ϑ s ω) = phi (xopt ϑ s ω) := by
      simp only [uopt, optimalNonExploratoryControl_apply,
        lqOptimalPolicyMean_eq_gain_add_intercept, lqReward_apply, phi, a₂, a₁, a₀, L, m]
      ring
    have hphi_cont : Continuous phi :=
      ((continuous_const.mul (continuous_id.pow 2)).add
        (continuous_const.mul continuous_id)).add continuous_const
    have hfX_meas (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        IsStronglyPredictable singleWienerFiltration
          (fun s ω ↦ lqReward M I K P Q (xopt ϑ s ω) (uopt ϑ s ω)) := by
      rw [show (fun s ω ↦ lqReward M I K P Q (xopt ϑ s ω) (uopt ϑ s ω)) =
          fun s ω ↦ phi (xopt ϑ s ω) by ext s ω; exact hphi_eq ϑ s ω]
      exact hphi_cont.comp_stronglyMeasurable
        (hxopt_sol ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X
    let C₂ : ℝ := |a₂| + |a₁| / 2
    let C₀ : ℝ := |a₁| / 2 + |a₀|
    have hphi_le (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (ω : SingleWienerSpace) :
        |lqReward M I K P Q (xopt ϑ s ω) (uopt ϑ s ω)| ≤ C₂ * (xopt ϑ s ω) ^ 2 + C₀ := by
      rw [hphi_eq ϑ s ω]; dsimp only [phi, C₂, C₀]
      have hy : |xopt ϑ s ω| ≤ ((xopt ϑ s ω) ^ 2 + 1) / 2 := by
        have h0 : 0 ≤ (|xopt ϑ s ω| - 1) ^ 2 := sq_nonneg _
        have hsq : (|xopt ϑ s ω| - 1) ^ 2 = (xopt ϑ s ω) ^ 2 - 2 * |xopt ϑ s ω| + 1 := by
          calc (|xopt ϑ s ω| - 1) ^ 2 = |xopt ϑ s ω| ^ 2 - 2 * |xopt ϑ s ω| + 1 := by ring
            _ = (xopt ϑ s ω) ^ 2 - 2 * |xopt ϑ s ω| + 1 := by rw [sq_abs]
        linarith
      calc |a₂ * (xopt ϑ s ω) ^ 2 + a₁ * xopt ϑ s ω + a₀|
          ≤ |a₂ * (xopt ϑ s ω) ^ 2 + a₁ * xopt ϑ s ω| + |a₀| := abs_add_le _ _
        _ ≤ |a₂ * (xopt ϑ s ω) ^ 2| + |a₁ * xopt ϑ s ω| + |a₀| := by gcongr; exact abs_add_le _ _
        _ = |a₂| * (xopt ϑ s ω) ^ 2 + |a₁| * |xopt ϑ s ω| + |a₀| := by
            rw [abs_mul, abs_mul, abs_sq]
        _ ≤ |a₂| * (xopt ϑ s ω) ^ 2 + |a₁| * (((xopt ϑ s ω) ^ 2 + 1) / 2) + |a₀| := by gcongr
        _ = (|a₂| + |a₁| / 2) * (xopt ϑ s ω) ^ 2 + (|a₁| / 2 + |a₀|) := by ring
    obtain ⟨hfX_prod, hfX_si⟩ := quadratic_reward_integrable_of_sq hρ hxopt_prod
      ⟨Cx, hCx_nn, hCx⟩ hfX_meas (by positivity) hphi_le
    have hprodY (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ p.1 p.2)
            (uopt ϑ p.1 p.2)|) (nnvolume.prod stdWienerInfinitePi) := by
      refine (hfX_prod ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind ϑ hϑ)]
        with p hp
      rw [hp p.1]
    have hae_int (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ s ω)
            (uopt ϑ s ω)| ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          |lqReward M I K P Q (xopt ϑ s ω) (uopt ϑ s ω)| ∂nnvolume := by
      filter_upwards [hind ϑ hϑ] with ω hω
      congr 1 with s; rw [hω s]
    obtain ⟨hsi_int, ⟨a, ha⟩, ⟨b, hb⟩⟩ := isScenarioIntegrable_iff.mp hfX_si
    refine ⟨hprodY, isScenarioIntegrable_iff.mpr
      ⟨fun ϑ hϑ ↦ (hsi_int ϑ hϑ).congr (hae_int ϑ hϑ).symm, ⟨a, ?_⟩, ⟨b, ?_⟩⟩⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae_int ϑ hϑ)] using ha ⟨ϑ, hϑ, rfl⟩
    · rintro _ ⟨ϑ, hϑ, rfl⟩
      simpa only [integral_congr_ae (hae_int ϑ hϑ)] using hb ⟨ϑ, hϑ, rfl⟩
  exact isAdmissibleNonExploratoryLQControl_iff.mpr ⟨h1, h2, h34.1, h34.2⟩

end ClosedLoopAdmissibility

end Papers.arxiv_2506_13207

end
end
