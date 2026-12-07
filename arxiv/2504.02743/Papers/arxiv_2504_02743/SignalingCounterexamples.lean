module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aneesh Raghavan, M. Umar B. Niazi, and Karl H.
   Johansson, "Sequential Binary Hypothesis Testing with Competing Agents under Information
   Asymmetry", arXiv:2504.02743 (v1), https://arxiv.org/abs/2504.02743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.SequentialPosterior
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2504_02743.CondIIDSpace
public import Papers.arxiv_2504_02743.Defs

/-!
# Signaling Objective and Counterexamples to Literal Proposition 1

This module formalizes the signaling objective (Problem (7) in Section II-C) and constructs
explicit counterexamples demonstrating why the unrestricted statement of Proposition 1 (source
label `Proposition 2`) in Aneesh Raghavan, M. Umar B. Niazi, and Karl H. Johansson, *"Sequential
Binary Hypothesis Testing with Competing Agents under Information Asymmetry"* (`arXiv:2504.02743v1`,
`main-cdc2025.tex`) fails without additional structural assumptions:

1. **Fused-belief signaling objective**: `Papers.arxiv_2504_02743.fusedSignalingObjective`
   (Problem (7) via Eq. (5)) and its zero-weight MAP reduction
   `fusedSignalingObjective_zero_weight_map`.
2. **Threshold counterexample (`proposition2_counterexample_threshold`)**: even at
   $w^{\sim i}_n = 0$, when $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/5 < 1/2$ and
   $\pi^i_n = [1/10, 9/10]^T$, $\alpha^i = 1/2$ yields continuation error `0` whereas
   $\alpha^i = 0$ yields strictly positive error `1/10`.
3. **Fusion-weight counterexample (`proposition2_counterexample_weight`)**: even under MAP
   thresholds $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/2$, at $w^{\sim i}_n = 1/2$,
   $\pi^{\sim i}_n = [9/20, 11/20]^T$, and $\pi^i_n = [1/10, 9/10]^T$, choosing $\alpha^i = 1/2$
   yields fused error `19/40` whereas $\alpha^i = 7/16$ yields `1/2`.
4. **Measure-theoretic true-error counterexamples (`proposition2_counterexample_true_error` and
   `proposition2_counterexample_cond_error`)**: on the canonical conditionally i.i.d. experiment
   `asymmetricSignalingSpec`, under $w^{\mathsf{B}}_1 = 0$ and MAP thresholds
   $T^{\mathsf{B}}_0 = T^{\mathsf{B}}_1 = 1/2$, the true unconditional error probability
   $\mathbb{P}(D^{\mathsf{B}}_1 \ne \theta)$ is `9/10` at $\alpha^{\mathsf{A}} = 0$ versus `1/2`
   at $\alpha^{\mathsf{A}} = 1/2$, and on $\{Y^{\mathsf{A}}_0 = \mathrm{true},
   Y^{\mathsf{B}}_0 = \mathrm{true}\}$ the conditional error probability is `27/29` at
   $\alpha^{\mathsf{A}} = 0$ versus `2/29` at $\alpha^{\mathsf{A}} = 1/2$.

## Main declarations

- `Papers.arxiv_2504_02743.fusedSignalingObjective`,
  `Papers.arxiv_2504_02743.fusedSignalingObjective_zero_weight_map`
- `Papers.arxiv_2504_02743.proposition2_counterexample_threshold`,
  `Papers.arxiv_2504_02743.proposition2_counterexample_weight`
- `Papers.arxiv_2504_02743.asymmetricSignalingSpec`,
  `Papers.arxiv_2504_02743.proposition2_counterexample_true_error`,
  `Papers.arxiv_2504_02743.proposition2_counterexample_cond_error`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section II-C (Problem (7),
lines 279--286) and Section III-A (`Optimal Signaling`, Proposition 1, lines 307--351).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Signaling objective and algebraic counterexamples to literal Proposition 2 -/

section SignalingObjective

/-- Fused-belief signaling objective (Problem (7) via Eq. (5)):
conditional error probability of agent $\sim i$ under fusion weight $w_{\mathrm{other}} \in [0, 1]$,
thresholds $(T_0, T_1)$, local belief $\pi_{\mathrm{other}}$, sender belief $\pi_{\mathrm{own}}$,
and truthfulness parameter $\alpha \in [0, 1]$. -/
@[expose] noncomputable def fusedSignalingObjective (wOther T₀ T₁ : ℝ) (hw0 : 0 ≤ wOther)
    (hw1 : wOther ≤ 1) (πOther πOwn : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ℝ :=
  let πbar := fusedBelief wOther hw0 hw1 πOther (inducedSignaledBelief α hα0 hα1 πOwn)
  fusedErrorProb (decisionPolicy T₀ T₁ πbar) πbar

theorem fusedSignalingObjective_def (wOther T₀ T₁ : ℝ) (hw0 : 0 ≤ wOther) (hw1 : wOther ≤ 1)
    (πOther πOwn : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fusedSignalingObjective wOther T₀ T₁ hw0 hw1 πOther πOwn α hα0 hα1 =
      fusedErrorProb
        (decisionPolicy T₀ T₁
          (fusedBelief wOther hw0 hw1 πOther (inducedSignaledBelief α hα0 hα1 πOwn)))
        (fusedBelief wOther hw0 hw1 πOther (inducedSignaledBelief α hα0 hα1 πOwn)) :=
  rfl

/-- Closed form of `fusedSignalingObjective` when $w_{\mathrm{other}} = 0$ and MAP thresholds
$T_0 = T_1 = 1/2$ are used. -/
theorem fusedSignalingObjective_zero_weight_map (hw0 : 0 ≤ (0 : ℝ)) (hw1 : (0 : ℝ) ≤ 1)
    (πOther πOwn : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fusedSignalingObjective 0 (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 =
      min (α * πOwn.prob State.theta0 + (1 - α) * πOwn.prob State.theta1)
        (α * πOwn.prob State.theta1 + (1 - α) * πOwn.prob State.theta0) := by
  rw [fusedSignalingObjective_def, fusedBelief_zero]
  change fusedErrorProb (mapDecisionPolicy (inducedSignaledBelief α hα0 hα1 πOwn))
    (inducedSignaledBelief α hα0 hα1 πOwn) = _
  rw [fusedErrorProb_mapDecisionPolicy_eq_minProb, BinaryBelief.minProb_def,
    inducedSignaledBelief_prob, inducedSignaledBelief_prob]
  rfl

/-- **Counterexample 1 to literal Proposition 1 (sub-MAP thresholds, lines 307--351)**: even at
$w^{\sim i}_n = 0$, when $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/5 < 1/2$ and
$\pi^i_n = [1/10, 9/10]^T$, choosing $\alpha^i = 1/2$ yields continuation error `0` whereas
$\alpha^i = 0$ yields strictly positive error `1/10`. -/
theorem proposition2_counterexample_threshold :
    ∃ (wOther T₀ T₁ : ℝ) (hw0 : 0 ≤ wOther) (hw1 : wOther ≤ 1)
      (πOther πOwn : BinaryBelief),
      0 ≤ T₀ ∧ T₀ ≤ 1 ∧ 0 ≤ T₁ ∧ T₁ ≤ 1 ∧
      fusedSignalingObjective wOther T₀ T₁ hw0 hw1 πOther πOwn (1 / 2) (by norm_num)
        (by norm_num) <
      fusedSignalingObjective wOther T₀ T₁ hw0 hw1 πOther πOwn 0 le_rfl zero_le_one := by
  let πOwn : BinaryBelief := ⟨9 / 10, by norm_num, by norm_num⟩
  refine ⟨0, 1 / 5, 1 / 5, le_rfl, zero_le_one, BinaryBelief.uniform, πOwn,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [fusedSignalingObjective_def, fusedBelief_zero, inducedSignaledBelief_half,
    fusedSignalingObjective_def, fusedBelief_zero, inducedSignaledBelief_zero]
  have hdec1 : decisionPolicy (1 / 5) (1 / 5) BinaryBelief.uniform = Decision.continue :=
    (decisionPolicy_eq_continue_iff _ _ _).mpr ⟨by norm_num, by norm_num⟩
  have hdec2 : decisionPolicy (1 / 5) (1 / 5) πOwn.invert = Decision.stop State.theta0 := by
    refine (decisionPolicy_eq_stop_theta0_of_sum_lt (by norm_num) _).mpr ?_
    simp [πOwn]
    norm_num
  rw [hdec1, hdec2, fusedErrorProb_continue, fusedErrorProb_stop_theta0]
  simp only [BinaryBelief.prob_theta1, πOwn]
  norm_num

/-- **Counterexample 2 to literal Proposition 1 (positive fusion weight under MAP thresholds,
lines 307--351)**: even with MAP thresholds $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/2$,
at $w^{\sim i}_n = 1/2$, $\pi^{\sim i}_n = [9/20, 11/20]^T$, and $\pi^i_n = [1/10, 9/10]^T$,
choosing $\alpha^i = 1/2$ yields fused error `19/40` whereas $\alpha^i = 7/16$ yields `1/2`. -/
theorem proposition2_counterexample_weight :
    ∃ (wOther : ℝ) (hw0 : 0 ≤ wOther) (hw1 : wOther ≤ 1)
      (πOther πOwn : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      fusedSignalingObjective wOther (1 / 2) (1 / 2) hw0 hw1 πOther πOwn (1 / 2) (by norm_num)
        (by norm_num) <
      fusedSignalingObjective wOther (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 := by
  let πOther : BinaryBelief := ⟨11 / 20, by norm_num, by norm_num⟩
  let πOwn : BinaryBelief := ⟨9 / 10, by norm_num, by norm_num⟩
  refine ⟨1 / 2, by norm_num, by norm_num, πOther, πOwn, 7 / 16, by norm_num, by norm_num, ?_⟩
  dsimp only [fusedSignalingObjective]
  change fusedErrorProb (mapDecisionPolicy _) _ < fusedErrorProb (mapDecisionPolicy _) _
  rw [fusedErrorProb_mapDecisionPolicy_eq_minProb, fusedErrorProb_mapDecisionPolicy_eq_minProb,
    BinaryBelief.minProb_def, BinaryBelief.minProb_def,
    fusedBelief_prob, fusedBelief_prob, fusedBelief_prob, fusedBelief_prob,
    inducedSignaledBelief_prob, inducedSignaledBelief_prob,
    inducedSignaledBelief_prob, inducedSignaledBelief_prob]
  simp only [State.other_theta0, State.other_theta1, BinaryBelief.prob_theta0,
    BinaryBelief.prob_theta1]
  have h1 : πOther.prob1 = 11 / 20 := rfl
  have h2 : πOwn.prob1 = 9 / 10 := rfl
  rw [h1, h2]
  norm_num

end SignalingObjective

/-! ### Measure-theoretic true-error counterexamples on a conditionally i.i.d. space -/

section TrueErrorCounterexample

/-- Binary conditionally i.i.d. experiment parameterizing agent $\mathsf{A}$'s truthfulness
$\alpha^{\mathsf{A}} \in [0, 1]$ for `proposition2_counterexample_true_error`. -/
noncomputable def asymmetricSignalingSpec (αA : ℝ) (h0 : 0 ≤ αA) (h1 : αA ≤ 1) :
    CondIIDHypothesisSpec Bool Bool where
  prior0 := 1 / 2
  prior1 := 1 / 2
  prior0_pos := by norm_num
  prior1_pos := by norm_num
  prior_sum := by norm_num
  lawA0 := CondIIDHypothesisSpec.coinPMF (1 / 10) (by norm_num) (by norm_num)
  lawA1 := CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num)
  lawA_ne := by
    intro h
    have htrue := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    have h10 : (0 : ℝ) ≤ 1 / 10 := by norm_num
    have h90 : (0 : ℝ) ≤ 9 / 10 := by norm_num
    simp only [CondIIDHypothesisSpec.coinPMF_true, ENNReal.toReal_ofReal h10,
      ENNReal.toReal_ofReal h90] at htrue
    norm_num at htrue
  lawB0 := CondIIDHypothesisSpec.coinPMF (2 / 5) (by norm_num) (by norm_num)
  lawB1 := CondIIDHypothesisSpec.coinPMF (3 / 5) (by norm_num) (by norm_num)
  lawB_ne := by
    intro h
    have htrue := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    have h25 : (0 : ℝ) ≤ 2 / 5 := by norm_num
    have h35 : (0 : ℝ) ≤ 3 / 5 := by norm_num
    simp only [CondIIDHypothesisSpec.coinPMF_true, ENNReal.toReal_ofReal h25,
      ENNReal.toReal_ofReal h35] at htrue
    norm_num at htrue
  alphaA := αA
  alphaA_nonneg := h0
  alphaA_le_one := h1
  alphaB := 1 / 2
  alphaB_nonneg := by norm_num
  alphaB_le_one := by norm_num

private lemma spec_theta_obsA0_prob (spec : CondIIDHypothesisSpec Bool Bool) (y : Bool) :
    spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) =
      ENNReal.ofReal spec.prior0 * spec.lawA0 y ∧
    spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) =
      ENNReal.ofReal spec.prior1 * spec.lawA1 y := by
  have hQ0_e0 : spec.condMeasureGivenState State.theta0 spec.toSpace.event0 = 1 := by
    rw [← spec.cond_toSpace_event0, cond_apply spec.toSpace.measurableSet_event0,
      Set.inter_self, ENNReal.inv_mul_cancel spec.toSpace.event0_ne_zero (measure_ne_top _ _)]
  have hQ1_e0 : spec.condMeasureGivenState State.theta1 spec.toSpace.event0 = 0 := by
    rw [← spec.cond_toSpace_event1, cond_apply spec.toSpace.measurableSet_event1,
      spec.toSpace.event1_eq_compl_event0, Set.compl_inter_self, measure_empty, mul_zero]
  have hQ1_e1 : spec.condMeasureGivenState State.theta1 spec.toSpace.event1 = 1 := by
    rw [← spec.cond_toSpace_event1, cond_apply spec.toSpace.measurableSet_event1,
      Set.inter_self, ENNReal.inv_mul_cancel spec.toSpace.event1_ne_zero (measure_ne_top _ _)]
  have hQ0_e1 : spec.condMeasureGivenState State.theta0 spec.toSpace.event1 = 0 := by
    rw [← spec.cond_toSpace_event0, cond_apply spec.toSpace.measurableSet_event0,
      spec.toSpace.event0_eq_compl_event1, Set.compl_inter_self, measure_empty, mul_zero]
  have hPe0 : spec.toSpace.P spec.toSpace.event0 = ENNReal.ofReal spec.prior0 := by
    rw [spec.toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hQ0_e0, hQ1_e0, mul_one, mul_zero, add_zero]
  have hPe1 : spec.toSpace.P spec.toSpace.event1 = ENNReal.ofReal spec.prior1 := by
    rw [spec.toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hQ0_e1, hQ1_e1, mul_zero, mul_one, zero_add]
  refine ⟨?_, ?_⟩
  · have hcond : spec.condMeasureGivenState State.theta0
        (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)) =
        (spec.toSpace.P spec.toSpace.event0)⁻¹ *
          spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) := by
      rw [← spec.cond_toSpace_event0, cond_apply spec.toSpace.measurableSet_event0]
    rw [← Measure.map_apply (spec.toSpace.measObsA 0) (measurableSet_singleton y),
      spec.map_obsA_cond State.theta0 0,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hPe0] at hcond
    have hmul1 :
        spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) *
          (ENNReal.ofReal spec.prior0 * (ENNReal.ofReal spec.prior0)⁻¹) =
        spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) := by
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr spec.prior0_pos).ne'
        ENNReal.ofReal_ne_top, mul_one]
    calc
      spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)))
        = spec.toSpace.P (spec.toSpace.event0 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) *
            (ENNReal.ofReal spec.prior0 * (ENNReal.ofReal spec.prior0)⁻¹) := hmul1.symm
      _ = ENNReal.ofReal spec.prior0 * ((ENNReal.ofReal spec.prior0)⁻¹ *
            spec.toSpace.P (spec.toSpace.event0 ∩
              (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)))) := by ring
      _ = ENNReal.ofReal spec.prior0 * spec.lawA0 y := by rw [← hcond]
  · have hcond : spec.condMeasureGivenState State.theta1
        (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)) =
        (spec.toSpace.P spec.toSpace.event1)⁻¹ *
          spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) := by
      rw [← spec.cond_toSpace_event1, cond_apply spec.toSpace.measurableSet_event1]
    rw [← Measure.map_apply (spec.toSpace.measObsA 0) (measurableSet_singleton y),
      spec.map_obsA_cond State.theta1 0,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), hPe1] at hcond
    have hmul1 :
        spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) *
          (ENNReal.ofReal spec.prior1 * (ENNReal.ofReal spec.prior1)⁻¹) =
        spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) := by
      rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr spec.prior1_pos).ne'
        ENNReal.ofReal_ne_top, mul_one]
    calc
      spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)))
        = spec.toSpace.P (spec.toSpace.event1 ∩ (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool))) *
            (ENNReal.ofReal spec.prior1 * (ENNReal.ofReal spec.prior1)⁻¹) := hmul1.symm
      _ = ENNReal.ofReal spec.prior1 * ((ENNReal.ofReal spec.prior1)⁻¹ *
            spec.toSpace.P (spec.toSpace.event1 ∩
              (spec.toSpace.obsA 0 ⁻¹' ({y} : Set Bool)))) := by ring
      _ = ENNReal.ofReal spec.prior1 * spec.lawA1 y := by rw [← hcond]

private lemma spec0_decision_eq_ae (spec0 : CondIIDHypothesisSpec Bool Bool)
    (hspec : spec0 = asymmetricSignalingSpec 0 le_rfl zero_le_one) :
    ∀ᵐ ω ∂spec0.toSpace.P,
      mapDecisionPolicy
        (fusedBelief 0 le_rfl zero_le_one (spec0.toSpace.localBelief Agent.B 1 ω)
          (inducedSignaledBelief 0 le_rfl zero_le_one
            (spec0.toSpace.localBelief Agent.A 1 ω))) =
        if spec0.toSpace.obsA 0 ω = true then
          Decision.stop State.theta0
        else
          Decision.stop State.theta1 := by
  subst hspec
  set sp := asymmetricSignalingSpec 0 le_rfl zero_le_one
  filter_upwards [sp.localBelief_toSpace_ae_eq_discretePosteriorProb Agent.A 1] with ω hω
  rw [fusedBelief_zero, inducedSignaledBelief_zero]
  have hprob1 : (sp.toSpace.localBelief Agent.A 1 ω).prob1 =
      discretePosteriorProb sp.prior0 sp.prior1
        (fun y ↦ (sp.lawA0 y).toReal) (fun y ↦ (sp.lawA1 y).toReal)
        (fun k ↦ sp.toSpace.obsA k ω) 1 := by
    simpa using hω
  have hinv_prob : (sp.toSpace.localBelief Agent.A 1 ω).invert.prob1 =
      if sp.toSpace.obsA 0 ω = true then 1 / 10 else 9 / 10 := by
    rw [BinaryBelief.invert_prob1, hprob1, discretePosteriorProb_def,
      Finset.range_one, Finset.prod_singleton, Finset.prod_singleton]
    cases hobs : sp.toSpace.obsA 0 ω
    · change 1 - ((1 / 2 : ℝ) *
          (CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num) false).toReal) /
          ((1 / 2 : ℝ) *
            (CondIIDHypothesisSpec.coinPMF (1 / 10) (by norm_num) (by norm_num) false).toReal +
           (1 / 2 : ℝ) *
            (CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num) false).toReal) =
        if false = true then 1 / 10 else 9 / 10
      rw [CondIIDHypothesisSpec.coinPMF_false, CondIIDHypothesisSpec.coinPMF_false,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    · change 1 - ((1 / 2 : ℝ) *
          (CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num) true).toReal) /
          ((1 / 2 : ℝ) *
            (CondIIDHypothesisSpec.coinPMF (1 / 10) (by norm_num) (by norm_num) true).toReal +
           (1 / 2 : ℝ) *
            (CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num) true).toReal) =
        if true = true then 1 / 10 else 9 / 10
      rw [CondIIDHypothesisSpec.coinPMF_true, CondIIDHypothesisSpec.coinPMF_true,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
  cases hy : sp.toSpace.obsA 0 ω
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mapDecisionPolicy_eq_stop_theta1_iff, BinaryBelief.prob_theta0,
      BinaryBelief.prob_theta1, hinv_prob, hy]
    norm_num
  · simp only [↓reduceIte]
    rw [mapDecisionPolicy_eq_stop_theta0_iff, BinaryBelief.prob_theta1,
      BinaryBelief.prob_theta0, hinv_prob, hy]
    norm_num

/-- **Counterexample 3 to literal Proposition 1 (true error probability on a canonical
conditionally i.i.d. experiment, lines 307--351)**: on `asymmetricSignalingSpec`, at iteration
$n = 1$ with $w^{\mathsf{B}}_1 = 0$ and MAP thresholds $T^{\mathsf{B}}_0 = T^{\mathsf{B}}_1 = 1/2$,
the true unconditional error probability $\mathbb{P}(D^{\mathsf{B}}_1 \ne \theta)$ under
distributional fusion is `9/10` at $\alpha^{\mathsf{A}} = 0$ versus `1/2` at
$\alpha^{\mathsf{A}} = 1/2$. -/
theorem proposition2_counterexample_true_error :
    let err : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ℝ := fun α h0 h1 ↦
      let sp := asymmetricSignalingSpec α h0 h1
      sp.toSpace.P.real {ω |
        mapDecisionPolicy
          (fusedBelief 0 le_rfl zero_le_one (sp.toSpace.localBelief Agent.B 1 ω)
            (inducedSignaledBelief α h0 h1 (sp.toSpace.localBelief Agent.A 1 ω))) ≠
          Decision.stop (sp.toSpace.theta ω)}
    err (1 / 2) (by norm_num) (by norm_num) < err 0 le_rfl zero_le_one := by
  intro err
  set spec0 := asymmetricSignalingSpec 0 le_rfl zero_le_one
  set specHalf := asymmetricSignalingSpec (1 / 2) (by norm_num) (by norm_num)
  have herr_half : err (1 / 2) (by norm_num) (by norm_num) = 1 / 2 := by
    dsimp only [err]
    change specHalf.toSpace.P.real _ = 1 / 2
    have hset : {ω : CondIIDHypothesisSpec.SampleOmega Bool Bool |
        mapDecisionPolicy
          (fusedBelief 0 le_rfl zero_le_one (specHalf.toSpace.localBelief Agent.B 1 ω)
            (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
              (specHalf.toSpace.localBelief Agent.A 1 ω))) ≠
          Decision.stop (specHalf.toSpace.theta ω)} = specHalf.toSpace.event0 := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [fusedBelief_zero, inducedSignaledBelief_half]
      have hmap : mapDecisionPolicy BinaryBelief.uniform = Decision.stop State.theta1 := by
        rw [mapDecisionPolicy_eq_stop_theta1_iff]
        norm_num
      rw [hmap]
      change (Decision.stop State.theta1 ≠ Decision.stop (specHalf.toSpace.theta ω)) ↔
        (specHalf.toSpace.theta ω = State.theta0)
      cases specHalf.toSpace.theta ω <;> simp
    rw [hset]
    have hQ0 : specHalf.condMeasureGivenState State.theta0 specHalf.toSpace.event0 = 1 := by
      rw [← specHalf.cond_toSpace_event0, cond_apply specHalf.toSpace.measurableSet_event0,
        Set.inter_self, ENNReal.inv_mul_cancel specHalf.toSpace.event0_ne_zero
          (measure_ne_top _ _)]
    have hQ1 : specHalf.condMeasureGivenState State.theta1 specHalf.toSpace.event0 = 0 := by
      rw [← specHalf.cond_toSpace_event1, cond_apply specHalf.toSpace.measurableSet_event1,
        specHalf.toSpace.event1_eq_compl_event0, Set.compl_inter_self, measure_empty, mul_zero]
    have hprior : specHalf.prior0 = 1 / 2 := rfl
    rw [measureReal_def, specHalf.toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, hQ0, hQ1, mul_one, mul_zero, add_zero, hprior,
      ENNReal.toReal_ofReal (by norm_num)]
  have herr_zero : err 0 le_rfl zero_le_one = 9 / 10 := by
    dsimp only [err]
    change spec0.toSpace.P.real _ = 9 / 10
    let E : Set (CondIIDHypothesisSpec.SampleOmega Bool Bool) :=
      (spec0.toSpace.event0 ∩ (spec0.toSpace.obsA 0 ⁻¹' ({false} : Set Bool))) ∪
        (spec0.toSpace.event1 ∩ (spec0.toSpace.obsA 0 ⁻¹' ({true} : Set Bool)))
    have hset_ae :
        ({ω : CondIIDHypothesisSpec.SampleOmega Bool Bool |
          mapDecisionPolicy
            (fusedBelief 0 le_rfl zero_le_one (spec0.toSpace.localBelief Agent.B 1 ω)
              (inducedSignaledBelief 0 le_rfl zero_le_one
                (spec0.toSpace.localBelief Agent.A 1 ω))) ≠
            Decision.stop (spec0.toSpace.theta ω)} : Set _) =ᵐ[spec0.toSpace.P] E := by
      have hsub : ∀ᵐ ω ∂spec0.toSpace.P,
          (mapDecisionPolicy
            (fusedBelief 0 le_rfl zero_le_one (spec0.toSpace.localBelief Agent.B 1 ω)
              (inducedSignaledBelief 0 le_rfl zero_le_one
                (spec0.toSpace.localBelief Agent.A 1 ω))) ≠
            Decision.stop (spec0.toSpace.theta ω)) ↔ (ω ∈ E) := by
        filter_upwards [spec0_decision_eq_ae spec0 rfl] with ω hdec
        rw [hdec]
        change ((if spec0.toSpace.obsA 0 ω = true then Decision.stop State.theta0
            else Decision.stop State.theta1) ≠ Decision.stop (spec0.toSpace.theta ω)) ↔
          ((spec0.toSpace.theta ω = State.theta0 ∧ spec0.toSpace.obsA 0 ω = false) ∨
           (spec0.toSpace.theta ω = State.theta1 ∧ spec0.toSpace.obsA 0 ω = true))
        cases spec0.toSpace.theta ω <;> cases spec0.toSpace.obsA 0 ω <;> simp
      filter_upwards [hsub] with ω hω
      exact hω
    rw [measureReal_def, measure_congr hset_ae]
    have hdisj : Disjoint
        (spec0.toSpace.event0 ∩ (spec0.toSpace.obsA 0 ⁻¹' ({false} : Set Bool)))
        (spec0.toSpace.event1 ∩ (spec0.toSpace.obsA 0 ⁻¹' ({true} : Set Bool))) := by
      rw [Set.disjoint_left]
      intro ω ⟨h0, _⟩ ⟨h1, _⟩
      rw [spec0.toSpace.event1_eq_compl_event0] at h1
      exact h1 h0
    have hm2 : MeasurableSet
        (spec0.toSpace.event1 ∩ (spec0.toSpace.obsA 0 ⁻¹' ({true} : Set Bool))) :=
      spec0.toSpace.measurableSet_event1.inter
        (spec0.toSpace.measObsA 0 (measurableSet_singleton _))
    rw [measure_union hdisj hm2, (spec_theta_obsA0_prob spec0 false).1,
      (spec_theta_obsA0_prob spec0 true).2]
    have ha0f : spec0.lawA0 false = ENNReal.ofReal (1 - 1 / 10) :=
      CondIIDHypothesisSpec.coinPMF_false (1 / 10) (by norm_num) (by norm_num)
    have ha1t : spec0.lawA1 true = ENNReal.ofReal (9 / 10) :=
      CondIIDHypothesisSpec.coinPMF_true (9 / 10) (by norm_num) (by norm_num)
    have hp0 : spec0.prior0 = 1 / 2 := rfl
    have hp1 : spec0.prior1 = 1 / 2 := rfl
    rw [ha0f, ha1t, hp0, hp1, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

private lemma spec_event_obsA0_obsB0_prob (spec : CondIIDHypothesisSpec Bool Bool) :
    let E : Set (CondIIDHypothesisSpec.SampleOmega Bool Bool) :=
      {ω | spec.toSpace.obsA 0 ω = true ∧ spec.toSpace.obsB 0 ω = true}
    spec.toSpace.P (spec.toSpace.event0 ∩ E) =
      ENNReal.ofReal spec.prior0 * spec.lawA0 true * spec.lawB0 true ∧
    spec.toSpace.P (spec.toSpace.event1 ∩ E) =
      ENNReal.ofReal spec.prior1 * spec.lawA1 true * spec.lawB1 true ∧
    spec.toSpace.P E =
      ENNReal.ofReal spec.prior0 * spec.lawA0 true * spec.lawB0 true +
        ENNReal.ofReal spec.prior1 * spec.lawA1 true * spec.lawB1 true := by
  intro E
  let A_set : Set (ℕ → Bool) := (fun f : ℕ → Bool ↦ f 0) ⁻¹' {true}
  let B_set : Set (ℕ → Bool) := (fun g : ℕ → Bool ↦ g 0) ⁻¹' {true}
  have hA_meas : MeasurableSet A_set :=
    (measurable_pi_apply 0) (measurableSet_singleton true)
  have hB_meas : MeasurableSet B_set :=
    (measurable_pi_apply 0) (measurableSet_singleton true)
  have hAB_meas : MeasurableSet (A_set ×ˢ (B_set ×ˢ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool))))) :=
    hA_meas.prod (hB_meas.prod MeasurableSet.univ)
  have hcond_eval : ∀ k j : State,
      spec.condMeasureGivenState k (({j} : Set State) ×ˢ
          (A_set ×ˢ (B_set ×ˢ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool)))))) =
        (if k = j then 1 else 0) *
          (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1) true *
          (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1) true := by
    intro k j
    rw [CondIIDHypothesisSpec.condMeasureGivenState_def, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod,
      Measure.dirac_apply' _ (measurableSet_singleton j), measure_univ, mul_one]
    have hmA :
        (Measure.infinitePi (fun _ : ℕ ↦
          (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1).toMeasure))
          A_set =
        (match k with | State.theta0 => spec.lawA0 | State.theta1 => spec.lawA1) true := by
      have hpre : A_set = (fun f : ℕ → Bool ↦ f 0) ⁻¹' ({true} : Set Bool) := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        Measure.infinitePi_map_eval]
      cases k <;>
        exact PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true)
    have hmB :
        (Measure.infinitePi (fun _ : ℕ ↦
          (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1).toMeasure))
          B_set =
        (match k with | State.theta0 => spec.lawB0 | State.theta1 => spec.lawB1) true := by
      have hpre : B_set = (fun g : ℕ → Bool ↦ g 0) ⁻¹' ({true} : Set Bool) := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        Measure.infinitePi_map_eval]
      cases k <;>
        exact PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true)
    erw [hmA, hmB]
    by_cases hkj : k = j <;> simp [hkj]
  have hset0 : spec.toSpace.event0 ∩ E = ({State.theta0} : Set State) ×ˢ
      (A_set ×ˢ (B_set ×ˢ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool))))) := by
    ext ⟨s, f, g, c1, c2⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rfl
  have hset1 : spec.toSpace.event1 ∩ E = ({State.theta1} : Set State) ×ˢ
      (A_set ×ˢ (B_set ×ˢ (Set.univ : Set ((ℕ → Bool) × (ℕ → Bool))))) := by
    ext ⟨s, f, g, c1, c2⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rfl
  have hP0 : spec.toSpace.P (spec.toSpace.event0 ∩ E) =
      ENNReal.ofReal spec.prior0 * spec.lawA0 true * spec.lawB0 true := by
    rw [hset0, spec.toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hcond_eval State.theta0 State.theta0, hcond_eval State.theta1 State.theta0]
    simp [mul_assoc]
  have hP1 : spec.toSpace.P (spec.toSpace.event1 ∩ E) =
      ENNReal.ofReal spec.prior1 * spec.lawA1 true * spec.lawB1 true := by
    rw [hset1, spec.toSpace_P_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hcond_eval State.theta0 State.theta1, hcond_eval State.theta1 State.theta1]
    simp [mul_assoc]
  have hPE : spec.toSpace.P E =
      ENNReal.ofReal spec.prior0 * spec.lawA0 true * spec.lawB0 true +
        ENNReal.ofReal spec.prior1 * spec.lawA1 true * spec.lawB1 true := by
    have hE_eq : E = (spec.toSpace.event0 ∩ E) ∪ (spec.toSpace.event1 ∩ E) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, CompetitiveHypothesisSpace.event0_def,
        CompetitiveHypothesisSpace.event1_def, Set.mem_ofPred_eq]
      cases spec.toSpace.theta ω <;> tauto
    have hdisj : Disjoint (spec.toSpace.event0 ∩ E) (spec.toSpace.event1 ∩ E) := by
      rw [Set.disjoint_left]
      intro ω ⟨h0, _⟩ ⟨h1, _⟩
      rw [spec.toSpace.event1_eq_compl_event0] at h1
      exact h1 h0
    have hm1 : MeasurableSet (spec.toSpace.event1 ∩ E) := by
      rw [hset1]
      exact (measurableSet_singleton State.theta1).prod hAB_meas
    rw [hE_eq, measure_union hdisj hm1, hP0, hP1]
  exact ⟨hP0, hP1, hPE⟩

/-- **Counterexample 4 to literal Proposition 1 (source label `Proposition 2`, true conditional
error probability on a canonical conditionally i.i.d. experiment)**: on `asymmetricSignalingSpec`,
conditioned on the positive-probability observation event $E = \{Y^{\mathsf{A}}_0 = \mathrm{true},\,
Y^{\mathsf{B}}_0 = \mathrm{true}\}$ ($\mathbb{P}(E) = 29/100 > 0$), at iteration $n = 1$ with
$w^{\mathsf{B}}_1 = 0$ and MAP thresholds $T^{\mathsf{B}}_0 = T^{\mathsf{B}}_1 = 1/2$, the true
conditional error probability $\mathbb{P}(D^{\mathsf{B}}_1 \ne \theta \mid E)$ equals `27/29` at
$\alpha^{\mathsf{A}} = 0$ versus `2/29` at $\alpha^{\mathsf{A}} = 1/2$. -/
theorem proposition2_counterexample_cond_error :
    let condErr : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ℝ := fun α h0 h1 ↦
      let sp := asymmetricSignalingSpec α h0 h1
      let E : Set (CondIIDHypothesisSpec.SampleOmega Bool Bool) :=
        {ω | sp.toSpace.obsA 0 ω = true ∧ sp.toSpace.obsB 0 ω = true}
      (sp.toSpace.P[|E]).real {ω |
        mapDecisionPolicy
          (fusedBelief 0 le_rfl zero_le_one (sp.toSpace.localBelief Agent.B 1 ω)
            (inducedSignaledBelief α h0 h1 (sp.toSpace.localBelief Agent.A 1 ω))) ≠
          Decision.stop (sp.toSpace.theta ω)}
    condErr (1 / 2) (by norm_num) (by norm_num) < condErr 0 le_rfl zero_le_one := by
  intro condErr
  set spec0 := asymmetricSignalingSpec 0 le_rfl zero_le_one
  set specHalf := asymmetricSignalingSpec (1 / 2) (by norm_num) (by norm_num)
  have hE_meas : ∀ sp : CondIIDHypothesisSpec Bool Bool,
      MeasurableSet ({ω | sp.toSpace.obsA 0 ω = true ∧ sp.toSpace.obsB 0 ω = true} :
        Set (CondIIDHypothesisSpec.SampleOmega Bool Bool)) := fun sp ↦
    (sp.toSpace.measObsA 0 (measurableSet_singleton true)).inter
      (sp.toSpace.measObsB 0 (measurableSet_singleton true))
  have hspec_probs : ∀ sp : CondIIDHypothesisSpec Bool Bool,
      sp.prior0 = 1 / 2 → sp.prior1 = 1 / 2 →
      sp.lawA0 = CondIIDHypothesisSpec.coinPMF (1 / 10) (by norm_num) (by norm_num) →
      sp.lawA1 = CondIIDHypothesisSpec.coinPMF (9 / 10) (by norm_num) (by norm_num) →
      sp.lawB0 = CondIIDHypothesisSpec.coinPMF (2 / 5) (by norm_num) (by norm_num) →
      sp.lawB1 = CondIIDHypothesisSpec.coinPMF (3 / 5) (by norm_num) (by norm_num) →
      let E : Set (CondIIDHypothesisSpec.SampleOmega Bool Bool) :=
        {ω | sp.toSpace.obsA 0 ω = true ∧ sp.toSpace.obsB 0 ω = true}
      sp.toSpace.P (sp.toSpace.event0 ∩ E) = ENNReal.ofReal (1 / 50) ∧
      sp.toSpace.P (sp.toSpace.event1 ∩ E) = ENNReal.ofReal (27 / 100) ∧
      sp.toSpace.P E = ENNReal.ofReal (29 / 100) := by
    intro sp hp0 hp1 ha0 ha1 hb0 hb1 E
    obtain ⟨h0, h1, hE⟩ := spec_event_obsA0_obsB0_prob sp
    rw [hp0, ha0, hb0, CondIIDHypothesisSpec.coinPMF_true,
      CondIIDHypothesisSpec.coinPMF_true] at h0
    rw [hp1, ha1, hb1, CondIIDHypothesisSpec.coinPMF_true,
      CondIIDHypothesisSpec.coinPMF_true] at h1
    rw [hp0, hp1, ha0, ha1, hb0, hb1,
      CondIIDHypothesisSpec.coinPMF_true, CondIIDHypothesisSpec.coinPMF_true,
      CondIIDHypothesisSpec.coinPMF_true, CondIIDHypothesisSpec.coinPMF_true] at hE
    have h0' : sp.toSpace.P (sp.toSpace.event0 ∩ E) = ENNReal.ofReal (1 / 50) := by
      rw [h0, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h1' : sp.toSpace.P (sp.toSpace.event1 ∩ E) = ENNReal.ofReal (27 / 100) := by
      rw [h1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hE' : sp.toSpace.P E = ENNReal.ofReal (29 / 100) := by
      rw [hE, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact ⟨h0', h1', hE'⟩
  have herr_half : condErr (1 / 2) (by norm_num) (by norm_num) = 2 / 29 := by
    dsimp only [condErr]
    set E := ({ω : CondIIDHypothesisSpec.SampleOmega Bool Bool |
      specHalf.toSpace.obsA 0 ω = true ∧ specHalf.toSpace.obsB 0 ω = true})
    obtain ⟨h0, _, hE⟩ := hspec_probs specHalf rfl rfl rfl rfl rfl rfl
    have herr_eq : {ω : CondIIDHypothesisSpec.SampleOmega Bool Bool |
        mapDecisionPolicy
          (fusedBelief 0 le_rfl zero_le_one (specHalf.toSpace.localBelief Agent.B 1 ω)
            (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
              (specHalf.toSpace.localBelief Agent.A 1 ω))) ≠
          Decision.stop (specHalf.toSpace.theta ω)} = specHalf.toSpace.event0 := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [fusedBelief_zero, inducedSignaledBelief_half]
      have hmap : mapDecisionPolicy BinaryBelief.uniform = Decision.stop State.theta1 := by
        rw [mapDecisionPolicy_eq_stop_theta1_iff]
        norm_num
      rw [hmap]
      change (Decision.stop State.theta1 ≠ Decision.stop (specHalf.toSpace.theta ω)) ↔
        (specHalf.toSpace.theta ω = State.theta0)
      cases specHalf.toSpace.theta ω <;> simp
    rw [herr_eq, measureReal_def, cond_apply (hE_meas specHalf), Set.inter_comm E _, h0, hE,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have herr_zero : condErr 0 le_rfl zero_le_one = 27 / 29 := by
    dsimp only [condErr]
    set E := ({ω : CondIIDHypothesisSpec.SampleOmega Bool Bool |
      spec0.toSpace.obsA 0 ω = true ∧ spec0.toSpace.obsB 0 ω = true})
    obtain ⟨_, h1, hE⟩ := hspec_probs spec0 rfl rfl rfl rfl rfl rfl
    set errSet : Set (CondIIDHypothesisSpec.SampleOmega Bool Bool) := {ω |
      mapDecisionPolicy
        (fusedBelief 0 le_rfl zero_le_one (spec0.toSpace.localBelief Agent.B 1 ω)
          (inducedSignaledBelief 0 le_rfl zero_le_one
            (spec0.toSpace.localBelief Agent.A 1 ω))) ≠
        Decision.stop (spec0.toSpace.theta ω)}
    have hinter_ae : (E ∩ errSet : Set _) =ᵐ[spec0.toSpace.P]
        (spec0.toSpace.event1 ∩ E : Set _) := by
      have hiff : ∀ᵐ ω ∂spec0.toSpace.P, (ω ∈ E ∩ errSet) ↔ (ω ∈ spec0.toSpace.event1 ∩ E) := by
        filter_upwards [spec0_decision_eq_ae spec0 rfl] with ω hdec
        change ((spec0.toSpace.obsA 0 ω = true ∧ spec0.toSpace.obsB 0 ω = true) ∧
          mapDecisionPolicy
            (fusedBelief 0 le_rfl zero_le_one (spec0.toSpace.localBelief Agent.B 1 ω)
              (inducedSignaledBelief 0 le_rfl zero_le_one
                (spec0.toSpace.localBelief Agent.A 1 ω))) ≠
            Decision.stop (spec0.toSpace.theta ω)) ↔
          (spec0.toSpace.theta ω = State.theta1 ∧
            (spec0.toSpace.obsA 0 ω = true ∧ spec0.toSpace.obsB 0 ω = true))
        rw [hdec]
        cases hA : spec0.toSpace.obsA 0 ω <;>
          cases hB : spec0.toSpace.obsB 0 ω <;>
          cases hth : spec0.toSpace.theta ω <;>
          simp
      filter_upwards [hiff] with ω hω
      exact hω
    rw [measureReal_def, cond_apply (hE_meas spec0),
      measure_congr hinter_ae, h1, hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

end TrueErrorCounterexample

end Papers.arxiv_2504_02743
