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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2504_02743.SignalingCounterexamples

/-!
# Repaired Optimal Signaling, Entropy Interpretation, and Remark 1

This module formalizes the repaired optimality theorems for Proposition 1 (source label
`Proposition 2`), the information-theoretic entropy interpretation, and Remark 1 from Section III-A
(`Optimal Signaling`) of Aneesh Raghavan, M. Umar B. Niazi, and Karl H. Johansson, *"Sequential
Binary Hypothesis Testing with Competing Agents under Information Asymmetry"* (`arXiv:2504.02743v1`,
`main-cdc2025.tex`):

1. **Repaired Proposition 1 optimality theorems** (lines 307--351):
   - `proposition2_repaired_zero_weight_map`: under $w^{\sim i}_n = 0$ and MAP thresholds
     $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/2$, the objective equals
     $\min(\alpha \pi(\theta^0) + (1 - \alpha)\pi(\theta^1),
     \alpha \pi(\theta^1) + (1 - \alpha)\pi(\theta^0))$, is concave on $[0, 1]$, and attains its
     global maximum `1/2` at $\alpha^i = 1/2$ (strictly when $\pi^i_n \ne [1/2, 1/2]^T$).
   - `proposition2_repaired_minimax_map`: for any $w^{\sim i}_n \in [0, 1]$, the worst-case MAP
     fused error over $\pi^{\sim i}_n \in \Delta(\Theta)$ equals
     $(1 - w^{\sim i}_n) \cdot (\mathrm{inducedSignaledBelief}\,\alpha^i\,\pi^i_n).\mathrm{minProb}$
     and attains its global maximum $(1 - w^{\sim i}_n) / 2$ at $\alpha^i = 1/2$.
   - `proposition2_repaired_bayes_risk`: algebraic maximization showing that the closed-form
     Bayes-optimal error expression $\min(\alpha^i \pi^i_n(\theta^0) +
     (1-\alpha^i)\pi^i_n(\theta^1),
     \alpha^i \pi^i_n(\theta^1) + (1-\alpha^i)\pi^i_n(\theta^0))$ is globally maximized at
     $\alpha^i = 1/2$ with value $1/2$.
2. **Entropy-based interpretation** (lines 360--369 and `bernoulli-entropy.png`):
   - `bernoulliEntropyBits`, `beliefEntropyNats`, `beliefEntropyBits`, symmetry under belief
     inversion (`beliefEntropyNats_invert`, `beliefEntropyBits_invert`), concavity and
     maximization at $\alpha^i = 1/2$ (`inducedSignaledBelief_entropy_concave_and_max`), the
     joint Shannon entropy chain-rule identity `joint_entropy_signaledBelief`
     ($H(U, Z) = H(U) + H(Z \mid U) = H(U) + H(Z)$), the general data-processing upper bound
     `signaledBelief_entropy_le_add`, the sharp equality under antipodal-disjointness
     `signaledBelief_entropy_eq_add`, and the strict-inequality witness
     `signaledBelief_entropy_strict_lt_example`.
3. **Belief fusion degradation (Remark 1, lines 371--393)**:
   - `remark1_fusedBelief_half` (Eq. (9)) and `remark1_fusedErrorProb_map_ge`.

## Main declarations

- `Papers.arxiv_2504_02743.proposition2_repaired_zero_weight_map`,
  `Papers.arxiv_2504_02743.proposition2_repaired_minimax_map`,
  `Papers.arxiv_2504_02743.proposition2_repaired_bayes_risk`
- `Papers.arxiv_2504_02743.bernoulliEntropyBits`,
  `Papers.arxiv_2504_02743.beliefEntropyNats`,
  `Papers.arxiv_2504_02743.beliefEntropyBits`,
  `Papers.arxiv_2504_02743.beliefEntropyNats_invert`,
  `Papers.arxiv_2504_02743.inducedSignaledBelief_entropy_concave_and_max`,
  `Papers.arxiv_2504_02743.joint_entropy_signaledBelief`,
  `Papers.arxiv_2504_02743.signaledBelief_entropy_le_add`,
  `Papers.arxiv_2504_02743.signaledBelief_entropy_eq_add`,
  `Papers.arxiv_2504_02743.signaledBelief_entropy_strict_lt_example`
- `Papers.arxiv_2504_02743.remark1_fusedBelief_half`,
  `Papers.arxiv_2504_02743.remark1_fusedErrorProb_map_ge`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section III-A (`Optimal
Signaling`, Proposition 1, Entropy-based interpretation, and Remark 1,
lines 307--393).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function InformationTheory MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Repaired Proposition 1 optimality theorems (lines 307--351) -/

section RepairedProposition2

private lemma min_signaled_eq_half_sub_abs (p α : ℝ) :
    min (α * (1 - p) + (1 - α) * p) (α * p + (1 - α) * (1 - p)) =
      1 / 2 - |2 * α - 1| * |2 * p - 1| / 2 := by
  rcases le_total α (1 / 2) with hα | hα <;> rcases le_total p (1 / 2) with hp | hp
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      min_eq_left (by nlinarith)]
    ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
      min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      min_eq_left (by nlinarith)]
    ring

/-- **Repaired Proposition 1 (zero counterpart fusion weight and MAP thresholds, lines 307--351)**:
when $w^{\sim i}_n = 0$ and $T^{\sim i}_{\theta^0} = T^{\sim i}_{\theta^1} = 1/2$, the signaling
objective is concave on $[0, 1]$ and attains its global maximum `1/2` at $\alpha^i = 1/2$
(strictly so for all $\alpha^i \ne 1/2$ whenever $\pi^i_n \ne [1/2, 1/2]^T$). -/
theorem proposition2_repaired_zero_weight_map (hw0 : 0 ≤ (0 : ℝ)) (hw1 : (0 : ℝ) ≤ 1)
    (πOther πOwn : BinaryBelief) :
    (ConcaveOn ℝ (Set.Icc 0 1) fun α ↦
      min (α * πOwn.prob State.theta0 + (1 - α) * πOwn.prob State.theta1)
        (α * πOwn.prob State.theta1 + (1 - α) * πOwn.prob State.theta0)) ∧
    (∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      fusedSignalingObjective 0 (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 ≤
        fusedSignalingObjective 0 (1 / 2) (1 / 2) hw0 hw1 πOther πOwn (1 / 2)
          (by norm_num) (by norm_num)) ∧
    (πOwn ≠ BinaryBelief.uniform → ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1), α ≠ 1 / 2 →
      fusedSignalingObjective 0 (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 <
        fusedSignalingObjective 0 (1 / 2) (1 / 2) hw0 hw1 πOther πOwn (1 / 2)
          (by norm_num) (by norm_num)) := by
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) fun α ↦
      min (α * πOwn.prob State.theta0 + (1 - α) * πOwn.prob State.theta1)
        (α * πOwn.prob State.theta1 + (1 - α) * πOwn.prob State.theta0) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1' : a * (x * πOwn.prob State.theta0 + (1 - x) * πOwn.prob State.theta1) +
        b * (y * πOwn.prob State.theta0 + (1 - y) * πOwn.prob State.theta1) =
        (a * x + b * y) * πOwn.prob State.theta0 +
          (1 - (a * x + b * y)) * πOwn.prob State.theta1 := by
      calc a * (x * πOwn.prob State.theta0 + (1 - x) * πOwn.prob State.theta1) +
            b * (y * πOwn.prob State.theta0 + (1 - y) * πOwn.prob State.theta1)
          = (a * x + b * y) * πOwn.prob State.theta0 +
              (a + b - (a * x + b * y)) * πOwn.prob State.theta1 := by ring
        _ = (a * x + b * y) * πOwn.prob State.theta0 +
              (1 - (a * x + b * y)) * πOwn.prob State.theta1 := by rw [hab]
    have h2' : a * (x * πOwn.prob State.theta1 + (1 - x) * πOwn.prob State.theta0) +
        b * (y * πOwn.prob State.theta1 + (1 - y) * πOwn.prob State.theta0) =
        (a * x + b * y) * πOwn.prob State.theta1 +
          (1 - (a * x + b * y)) * πOwn.prob State.theta0 := by
      calc a * (x * πOwn.prob State.theta1 + (1 - x) * πOwn.prob State.theta0) +
            b * (y * πOwn.prob State.theta1 + (1 - y) * πOwn.prob State.theta0)
          = (a * x + b * y) * πOwn.prob State.theta1 +
              (a + b - (a * x + b * y)) * πOwn.prob State.theta0 := by ring
        _ = (a * x + b * y) * πOwn.prob State.theta1 +
              (1 - (a * x + b * y)) * πOwn.prob State.theta0 := by rw [hab]
    simp only [smul_eq_mul]
    rw [← h1', ← h2']
    exact le_min
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb))
      (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb))
  refine ⟨hconc, ?_, ?_⟩
  · intro α hα0 hα1
    rw [fusedSignalingObjective_zero_weight_map hw0 hw1 πOther πOwn α hα0 hα1,
      fusedSignalingObjective_zero_weight_map hw0 hw1 πOther πOwn (1 / 2)
        (by norm_num) (by norm_num)]
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1,
      min_signaled_eq_half_sub_abs πOwn.prob1]
    have hnn : 0 ≤ |2 * α - 1| * |2 * πOwn.prob1 - 1| / 2 := by positivity
    norm_num
    linarith
  · intro hne α hα0 hα1 hα_ne
    rw [fusedSignalingObjective_zero_weight_map hw0 hw1 πOther πOwn α hα0 hα1,
      fusedSignalingObjective_zero_weight_map hw0 hw1 πOther πOwn (1 / 2)
        (by norm_num) (by norm_num)]
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1,
      min_signaled_eq_half_sub_abs πOwn.prob1]
    have hp_ne : πOwn.prob1 ≠ 1 / 2 := fun heq ↦ hne (by ext; exact heq)
    have hpos1 : 0 < |2 * α - 1| := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hα_ne (by linarith)))
    have hpos2 : 0 < |2 * πOwn.prob1 - 1| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hp_ne (by linarith)))
    have hpos : 0 < |2 * α - 1| * |2 * πOwn.prob1 - 1| / 2 := by positivity
    norm_num
    linarith

/-- **Repaired Proposition 1 (source label `Proposition 2`, minimax over unknown counterpart belief
for arbitrary $w^{\sim i}_n \in [0, 1]$)**: for any fusion weight $w^{\sim i}_n \in [0, 1]$, the
worst-case MAP fused error $\inf_{\pi^{\sim i}_n \in \Delta(\Theta)}
\mathrm{fusedSignalingObjective}(w^{\sim i}_n, \tfrac{1}{2}, \tfrac{1}{2}, \pi^{\sim i}_n,
\pi^i_n, \alpha^i)$ equals $(1 - w^{\sim i}_n) \cdot (\mathrm{inducedSignaledBelief}\,\alpha^i\,
\pi^i_n).\mathrm{minProb}$ and attains its global maximum $(1 - w^{\sim i}_n)/2$ at
$\alpha^i = 1/2$. -/
theorem proposition2_repaired_minimax_map (wOther : ℝ) (hw0 : 0 ≤ wOther) (hw1 : wOther ≤ 1)
    (πOwn : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∀ πOther : BinaryBelief,
      (1 - wOther) * (inducedSignaledBelief α hα0 hα1 πOwn).minProb ≤
        fusedSignalingObjective wOther (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1) ∧
    (∃ πOther : BinaryBelief,
      fusedSignalingObjective wOther (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 =
        (1 - wOther) * (inducedSignaledBelief α hα0 hα1 πOwn).minProb) ∧
    ((1 - wOther) * (inducedSignaledBelief α hα0 hα1 πOwn).minProb ≤
      (1 - wOther) * (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) πOwn).minProb) := by
  set πSig := inducedSignaledBelief α hα0 hα1 πOwn
  have hlow : ∀ πOther : BinaryBelief,
      (1 - wOther) * πSig.minProb ≤
        fusedSignalingObjective wOther (1 / 2) (1 / 2) hw0 hw1 πOther πOwn α hα0 hα1 := by
    intro πOther
    rw [fusedSignalingObjective_def]
    change (1 - wOther) * πSig.minProb ≤ fusedErrorProb (mapDecisionPolicy _) _
    rw [fusedErrorProb_mapDecisionPolicy_eq_minProb, BinaryBelief.minProb_def,
      BinaryBelief.minProb_def]
    simp only [fusedBelief_prob]
    have h0 : (1 - wOther) * πSig.prob State.theta0 ≤
        wOther * πOther.prob State.theta0 + (1 - wOther) * πSig.prob State.theta0 :=
      le_add_of_nonneg_left (mul_nonneg hw0 (πOther.prob_nonneg State.theta0))
    have h1 : (1 - wOther) * πSig.prob State.theta1 ≤
        wOther * πOther.prob State.theta1 + (1 - wOther) * πSig.prob State.theta1 :=
      le_add_of_nonneg_left (mul_nonneg hw0 (πOther.prob_nonneg State.theta1))
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hw1)]
    exact le_min ((min_le_left _ _).trans h0) ((min_le_right _ _).trans h1)
  refine ⟨hlow, ?_, ?_⟩
  · by_cases hle : πSig.prob State.theta0 ≤ πSig.prob State.theta1
    · let π1 : BinaryBelief := ⟨1, zero_le_one, le_rfl⟩
      refine ⟨π1, ?_⟩
      change fusedErrorProb (mapDecisionPolicy
        (fusedBelief wOther hw0 hw1 π1 πSig)) (fusedBelief wOther hw0 hw1 π1 πSig) =
        (1 - wOther) * πSig.minProb
      rw [fusedErrorProb_mapDecisionPolicy_eq_minProb, BinaryBelief.minProb_def,
        BinaryBelief.minProb_def, min_eq_left hle, fusedBelief_prob, fusedBelief_prob,
        BinaryBelief.prob_theta0, BinaryBelief.prob_theta1, BinaryBelief.prob_theta0,
        BinaryBelief.prob_theta1]
      rw [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] at hle
      change min (wOther * (1 - 1) + (1 - wOther) * (1 - πSig.prob1))
          (wOther * 1 + (1 - wOther) * πSig.prob1) =
        (1 - wOther) * (1 - πSig.prob1)
      have hmul : (1 - wOther) * (1 - πSig.prob1) ≤ (1 - wOther) * πSig.prob1 :=
        mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hw1)
      exact (min_eq_left (by linarith)).trans (by ring)
    · have hge : πSig.prob State.theta1 ≤ πSig.prob State.theta0 := (not_le.mp hle).le
      let π0 : BinaryBelief := ⟨0, le_rfl, zero_le_one⟩
      refine ⟨π0, ?_⟩
      change fusedErrorProb (mapDecisionPolicy
        (fusedBelief wOther hw0 hw1 π0 πSig)) (fusedBelief wOther hw0 hw1 π0 πSig) =
        (1 - wOther) * πSig.minProb
      rw [fusedErrorProb_mapDecisionPolicy_eq_minProb, BinaryBelief.minProb_def,
        BinaryBelief.minProb_def, min_eq_right hge, fusedBelief_prob, fusedBelief_prob,
        BinaryBelief.prob_theta0, BinaryBelief.prob_theta1, BinaryBelief.prob_theta0,
        BinaryBelief.prob_theta1]
      rw [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] at hge
      change min (wOther * (1 - 0) + (1 - wOther) * (1 - πSig.prob1))
          (wOther * 0 + (1 - wOther) * πSig.prob1) =
        (1 - wOther) * πSig.prob1
      have hmul : (1 - wOther) * πSig.prob1 ≤ (1 - wOther) * (1 - πSig.prob1) :=
        mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hw1)
      exact (min_eq_right (by linarith)).trans (by ring)
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hw1)
    rw [inducedSignaledBelief_half, BinaryBelief.minProb_uniform]
    exact πSig.minProb_le_half

/-- **Repaired Proposition 1 (algebraic closed-form Bayes risk maximization)**: for any local
belief $\pi^i_n$ and truthfulness parameter $\alpha^i \in \mathbb{R}$, the closed-form
Bayes-optimal error expression $\min(\alpha^i \pi^i_n(\theta^0) + (1-\alpha^i)\pi^i_n(\theta^1),
\alpha^i \pi^i_n(\theta^1) + (1-\alpha^i)\pi^i_n(\theta^0))$ is globally maximized at
$\alpha^i = 1/2$ with value $1/2$. -/
theorem proposition2_repaired_bayes_risk (πOwn : BinaryBelief) (α : ℝ) :
    let bayesRisk : ℝ → ℝ := fun a ↦
      min (a * πOwn.prob State.theta0 + (1 - a) * πOwn.prob State.theta1)
        (a * πOwn.prob State.theta1 + (1 - a) * πOwn.prob State.theta0)
    bayesRisk α ≤ bayesRisk (1 / 2) ∧ bayesRisk (1 / 2) = 1 / 2 := by
  intro bayesRisk
  simp only [bayesRisk, BinaryBelief.prob_theta0, BinaryBelief.prob_theta1,
    min_signaled_eq_half_sub_abs πOwn.prob1]
  have hnn : 0 ≤ |2 * α - 1| * |2 * πOwn.prob1 - 1| / 2 := by positivity
  refine ⟨by norm_num; linarith, by norm_num⟩

end RepairedProposition2

/-! ### Information-theoretic entropy interpretation -/

section EntropyInterpretation

private lemma binEntropy_le_log_two (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.log 2 := by
  rw [← Real.binEntropy_two_inv]
  rcases le_total p 2⁻¹ with h | h
  · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact Real.binEntropy_strictAntiOn.antitoneOn ⟨le_rfl, (by norm_num : (2⁻¹ : ℝ) ≤ 1)⟩
      ⟨h, hp1⟩ h

private lemma binEntropy_eq_log_two_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p = Real.log 2 ↔ p = 1 / 2 := by
  rw [← Real.binEntropy_two_inv]
  constructor
  · intro heq
    rcases lt_trichotomy p 2⁻¹ with hlt | rfl | hgt
    · exact absurd heq (Real.binEntropy_strictMonoOn ⟨hp0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).ne
    · norm_num
    · have hlt_ant : Real.binEntropy p < Real.binEntropy (2⁻¹ : ℝ) :=
        Real.binEntropy_strictAntiOn ⟨le_rfl, (by norm_num : (2⁻¹ : ℝ) ≤ 1)⟩ ⟨hgt.le, hp1⟩ hgt
      exact absurd heq hlt_ant.ne
  · rintro rfl
    norm_num

/-- Binary Shannon entropy in bits $H_2(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$. -/
@[expose] noncomputable def bernoulliEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem bernoulliEntropyBits_def (p : ℝ) :
    bernoulliEntropyBits p = Real.binEntropy p / Real.log 2 := rfl

/-- Shannon entropy of a `BinaryBelief` in nats via `InformationTheory.pmfShannonEntropyReal`. -/
@[expose] noncomputable def beliefEntropyNats (b : BinaryBelief) : ℝ :=
  pmfShannonEntropyReal b.toPMF

/-- Shannon entropy of a `BinaryBelief` in bits. -/
@[expose] noncomputable def beliefEntropyBits (b : BinaryBelief) : ℝ :=
  beliefEntropyNats b / Real.log 2

theorem beliefEntropyNats_def (b : BinaryBelief) :
    beliefEntropyNats b = pmfShannonEntropyReal b.toPMF := rfl

theorem beliefEntropyBits_def (b : BinaryBelief) :
    beliefEntropyBits b = beliefEntropyNats b / Real.log 2 := rfl

/-- Exact equality between `beliefEntropyNats b` and Mathlib's `Real.binEntropy b.prob1`. -/
theorem beliefEntropyNats_eq_binEntropy (b : BinaryBelief) :
    beliefEntropyNats b = Real.binEntropy b.prob1 := by
  rw [beliefEntropyNats_def b, pmfShannonEntropyReal_def, State.sum_univ,
    BinaryBelief.toPMF_apply_toReal, BinaryBelief.toPMF_apply_toReal,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, BinaryBelief.prob_theta0,
    BinaryBelief.prob_theta1, add_comm]

theorem beliefEntropyBits_eq_bernoulliEntropyBits (b : BinaryBelief) :
    beliefEntropyBits b = bernoulliEntropyBits b.prob1 := by
  rw [beliefEntropyBits_def b, bernoulliEntropyBits_def, beliefEntropyNats_eq_binEntropy b]

/-- **Symmetry of binary entropy under belief inversion** (Figure 3, source label `fig:entropy`):
$H(\pi) = H(1 - \pi)$ in both nats and bits. -/
@[simp] theorem beliefEntropyNats_invert (b : BinaryBelief) :
    beliefEntropyNats b.invert = beliefEntropyNats b := by
  rw [beliefEntropyNats_eq_binEntropy, beliefEntropyNats_eq_binEntropy,
    BinaryBelief.invert_prob1, Real.binEntropy_one_sub]

@[simp] theorem beliefEntropyBits_invert (b : BinaryBelief) :
    beliefEntropyBits b.invert = beliefEntropyBits b := by
  rw [beliefEntropyBits_def b.invert, beliefEntropyBits_def b, beliefEntropyNats_invert b]

/-- Maximum uncertainty of `BinaryBelief.uniform`: $H(\pi) \le \log 2$ nats ($= 1$ bit), with
equality if and only if $\pi = [1/2, 1/2]^T$. -/
theorem beliefEntropyNats_le_log_two (b : BinaryBelief) :
    beliefEntropyNats b ≤ Real.log 2 := by
  simpa [beliefEntropyNats_def] using pmfShannonEntropyReal_le_log_card b.toPMF

theorem beliefEntropyNats_eq_log_two_iff (b : BinaryBelief) :
    beliefEntropyNats b = Real.log 2 ↔ b = BinaryBelief.uniform := by
  rw [beliefEntropyNats_eq_binEntropy, binEntropy_eq_log_two_iff b.prob1 b.nonneg b.le_one]
  exact ⟨fun h ↦ by ext; exact h, fun h ↦ by rw [h, BinaryBelief.uniform_prob1]⟩

theorem beliefEntropyBits_le_one (b : BinaryBelief) :
    beliefEntropyBits b ≤ 1 := by
  rw [beliefEntropyBits_def, div_le_one (Real.log_pos (by norm_num))]
  exact beliefEntropyNats_le_log_two b

theorem beliefEntropyBits_eq_one_iff (b : BinaryBelief) :
    beliefEntropyBits b = 1 ↔ b = BinaryBelief.uniform := by
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [beliefEntropyBits_def, div_eq_one_iff_eq hlog_ne]
  exact beliefEntropyNats_eq_log_two_iff b

/-- Concavity and $\alpha = 1/2$ optimality of the induced signaled belief entropy
$H(\mathrm{inducedSignaledBelief}\,\alpha\,\pi)$. -/
theorem inducedSignaledBelief_entropy_concave_and_max (b : BinaryBelief) :
    (ConcaveOn ℝ (Set.Icc 0 1) fun α ↦
      Real.binEntropy (α * b.prob1 + (1 - α) * (1 - b.prob1))) ∧
    (∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
      beliefEntropyNats (inducedSignaledBelief α hα0 hα1 b) ≤
        beliefEntropyNats (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) b)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b0 ha hb hab ↦ ?_⟩
    have hx_mem : x * b.prob1 + (1 - x) * (1 - b.prob1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by nlinarith [hx.1, hx.2, b.nonneg, b.le_one],
        by nlinarith [hx.1, hx.2, b.nonneg, b.le_one]⟩
    have hy_mem : y * b.prob1 + (1 - y) * (1 - b.prob1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by nlinarith [hy.1, hy.2, b.nonneg, b.le_one],
        by nlinarith [hy.1, hy.2, b.nonneg, b.le_one]⟩
    have hconc := Real.strictConcave_binEntropy.concaveOn.2 hx_mem hy_mem ha hb hab
    simp only [smul_eq_mul] at hconc ⊢
    have hcomb : a * (x * b.prob1 + (1 - x) * (1 - b.prob1)) +
        b0 * (y * b.prob1 + (1 - y) * (1 - b.prob1)) =
        (a * x + b0 * y) * b.prob1 + (1 - (a * x + b0 * y)) * (1 - b.prob1) := by
      calc a * (x * b.prob1 + (1 - x) * (1 - b.prob1)) +
            b0 * (y * b.prob1 + (1 - y) * (1 - b.prob1))
          = (a * x + b0 * y) * b.prob1 + (a + b0 - (a * x + b0 * y)) * (1 - b.prob1) := by ring
        _ = (a * x + b0 * y) * b.prob1 + (1 - (a * x + b0 * y)) * (1 - b.prob1) := by rw [hab]
    rwa [hcomb] at hconc
  · intro α hα0 hα1
    rw [inducedSignaledBelief_half, beliefEntropyNats_eq_binEntropy BinaryBelief.uniform,
      BinaryBelief.uniform_prob1, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact beliefEntropyNats_le_log_two _

/-- **Joint entropy chain rule for independent signaling** (lines 367--368):
for any independent finite-valued random variable $U : \Omega \to X$ and Bernoulli coin
$Z : \Omega \to \mathrm{Bool}$ with $\mathbb{P}(Z = \mathrm{true}) = \alpha$,
$$H_{P,\mathbb{R}}(U, Z) = H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(Z \mid U) =
H_{P,\mathbb{R}}(U) + H_{\mathrm{bin}}(\alpha) \le H_{P,\mathbb{R}}(U) + \log 2,$$
with equality if and only if $\alpha = 1/2$. -/
theorem joint_entropy_signaledBelief {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} (hU : AEMeasurable U P)
    {Z : Ω → Bool} (hZ : AEMeasurable Z P) (hind : U ⟂ᵢ[P] Z)
    {α : ℝ} (hα : P.real (Z ⁻¹' ({true} : Set Bool)) = α) :
    shannonEntropyRVReal (fun ω ↦ (U ω, Z ω)) P =
      shannonEntropyRVReal U P + condEntropyRVReal Z U P ∧
    condEntropyRVReal Z U P = Real.binEntropy α ∧
    shannonEntropyRVReal (fun ω ↦ (U ω, Z ω)) P ≤ shannonEntropyRVReal U P + Real.log 2 ∧
    (shannonEntropyRVReal (fun ω ↦ (U ω, Z ω)) P = shannonEntropyRVReal U P + Real.log 2 ↔
      α = 1 / 2) := by
  have hchain : shannonEntropyRVReal (fun ω ↦ (U ω, Z ω)) P =
      shannonEntropyRVReal U P + condEntropyRVReal Z U P := by
    have hswap := shannonEntropyRVReal_comp_equiv
      (MeasurableEquiv.prodComm (α := X) (β := Bool)).symm (hZ.prodMk hU)
    have hfn : (MeasurableEquiv.prodComm (α := X) (β := Bool)).symm ∘
        (fun ω ↦ (Z ω, U ω)) = fun ω ↦ (U ω, Z ω) := rfl
    rw [hfn] at hswap
    rw [hswap, shannonEntropyRVReal_prod_eq_right hZ hU]
  have hcond : condEntropyRVReal Z U P = shannonEntropyRVReal Z P :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hZ hU).mpr hind.symm
  have hZ_ent : shannonEntropyRVReal Z P = Real.binEntropy α := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
    have ht : (P.map Z).real ({true} : Set Bool) = α := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton true),
        ← Measure.real, hα]
    have hf : (P.map Z).real ({false} : Set Bool) = 1 - α := by
      have hZ_eq : (Z ⁻¹' ({false} : Set Bool) : Set Ω) =ᵐ[P]
          ((hZ.mk Z) ⁻¹' ({true} : Set Bool))ᶜ := by
        filter_upwards [hZ.ae_eq_mk] with ω hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, ← hω]
        cases Z ω <;> simp
      have hZ_true : (Z ⁻¹' ({true} : Set Bool) : Set Ω) =ᵐ[P]
          ((hZ.mk Z) ⁻¹' ({true} : Set Bool)) := by
        filter_upwards [hZ.ae_eq_mk] with ω hω
        simp [hω]
      rw [Measure.real, Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton false),
        ← Measure.real, measureReal_congr hZ_eq,
        probReal_compl_eq_one_sub (hZ.measurable_mk (measurableSet_singleton true)),
        ← measureReal_congr hZ_true, hα]
    rw [ht, hf, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hα0 : 0 ≤ α := hα ▸ measureReal_nonneg
  have hα1 : α ≤ 1 := hα ▸ measureReal_le_one
  refine ⟨hchain, hcond.trans hZ_ent, ?_, ?_⟩
  · rw [hchain, hcond, hZ_ent]
    linarith [binEntropy_le_log_two α hα0 hα1]
  · rw [hchain, hcond, hZ_ent, add_right_inj]
    exact binEntropy_eq_log_two_iff α hα0 hα1

/-- When a finite-valued belief statistic $b : X \to \mathrm{BinaryBelief}$ is injective with
disjoint inverted image (`∀ x₁ x₂, b x₁ ≠ (b x₂).invert`), the realized signaled belief
$\tilde{\pi}(\omega) = \mathrm{signaledBelief}(b(U(\omega)), Z(\omega))$ preserves exact joint
entropy $H(U) + H_{\mathrm{bin}}(\alpha)$. -/
theorem signaledBelief_entropy_eq_add {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} (hU : AEMeasurable U P)
    (b : X → BinaryBelief) (hb_inj : Function.Injective b)
    (hno_inv : ∀ x₁ x₂ : X, b x₁ ≠ (b x₂).invert)
    {Z : Ω → Bool} (hZ : AEMeasurable Z P) (hind : U ⟂ᵢ[P] Z)
    {α : ℝ} (hα : P.real (Z ⁻¹' ({true} : Set Bool)) = α) :
    let g : X × Bool → BinaryBelief := fun p ↦ signaledBelief (b p.1) p.2
    let _ : Fintype (Set.range g) := Fintype.ofFinite (Set.range g)
    let _ : MeasurableSpace (Set.range g) := ⊤
    let _ : MeasurableSingletonClass (Set.range g) := ⟨fun _ ↦ trivial⟩
    shannonEntropyRVReal
        (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) P =
      shannonEntropyRVReal U P + Real.binEntropy α := by
  intro g _ _ _
  have hg_inj : Function.Injective g := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h
    dsimp only [g] at h
    have hx : x₁ = x₂ := by
      cases z₁ <;> cases z₂ <;> simp only [signaledBelief_true, signaledBelief_false] at h
      · exact hb_inj (by rw [← BinaryBelief.invert_invert (b x₁), h, BinaryBelief.invert_invert])
      · exact absurd h.symm (hno_inv x₂ x₁)
      · exact absurd h (hno_inv x₁ x₂)
      · exact hb_inj h
    subst hx
    have hz : z₁ = z₂ := by
      cases z₁ <;> cases z₂ <;> simp only [signaledBelief_true, signaledBelief_false] at h ⊢
      · exact absurd h.symm (hno_inv x₁ x₁)
      · exact absurd h (hno_inv x₁ x₁)
    subst hz
    rfl
  let e : (X × Bool) ≃ Set.range g := Equiv.ofInjective g hg_inj
  let me : (X × Bool) ≃ᵐ Set.range g :=
    { toEquiv := e
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp :
      (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) =
        me ∘ (fun ω ↦ (U ω, Z ω)) := rfl
  rw [hcomp, shannonEntropyRVReal_comp_equiv me (hU.prodMk hZ)]
  obtain ⟨hchain, hcond, _, _⟩ := joint_entropy_signaledBelief hU hZ hind hα
  rw [hchain, hcond]

/-- For any finite-valued belief statistic $b : X \to \mathrm{BinaryBelief}$ and independent
Bernoulli signaling coin $Z$ with $\mathbb{P}(Z = \mathrm{true}) = \alpha$, the realized signaled
belief $\tilde{\pi}(\omega) = \mathrm{signaledBelief}(b(U(\omega)), Z(\omega))$ always satisfies
the data-processing upper bound $H(\tilde{\pi}) \le H(U) + H_{\mathrm{bin}}(\alpha)$. -/
theorem signaledBelief_entropy_le_add {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} (hU : AEMeasurable U P)
    (b : X → BinaryBelief)
    {Z : Ω → Bool} (hZ : AEMeasurable Z P) (hind : U ⟂ᵢ[P] Z)
    {α : ℝ} (hα : P.real (Z ⁻¹' ({true} : Set Bool)) = α) :
    let g : X × Bool → BinaryBelief := fun p ↦ signaledBelief (b p.1) p.2
    let _ : Fintype (Set.range g) := Fintype.ofFinite (Set.range g)
    let _ : MeasurableSpace (Set.range g) := ⊤
    let _ : MeasurableSingletonClass (Set.range g) := ⟨fun _ ↦ trivial⟩
    shannonEntropyRVReal
        (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) P ≤
      shannonEntropyRVReal U P + Real.binEntropy α := by
  intro g _ _ _
  let q : X × Bool → Set.range g := fun p ↦ ⟨g p, ⟨p, rfl⟩⟩
  have hcomp :
      (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) =
        q ∘ (fun ω ↦ (U ω, Z ω)) := rfl
  have hle := shannonEntropyRVReal_comp_le (hU.prodMk hZ) (Measurable.of_discrete : Measurable q)
  obtain ⟨hchain, hcond, _, _⟩ := joint_entropy_signaledBelief hU hZ hind hα
  rw [hcomp]
  linarith

/-- Strict inequality witness for Sec. III-A entropy without antipodal-disjointness: when $U$ is
uniform on `Bool` with antipodal beliefs `b true = [1/4, 3/4]` and `b false = [3/4, 1/4]` and
$Z \sim \mathrm{Bernoulli}(1/2)$ is independent of $U$, the realized signaled belief $\tilde{\pi}$
merges `(true, false)` with `(false, true)` and `(false, false)` with `(true, true)`, so
$H(\tilde{\pi}) \le \log 2 < 2 \log 2 = H(U) + H_{\mathrm{bin}}(1/2)$. -/
theorem signaledBelief_entropy_strict_lt_example :
    let μ : Measure Bool :=
      (CondIIDHypothesisSpec.coinPMF (1 / 2) (by norm_num) (by norm_num)).toMeasure
    let P : Measure (Bool × Bool) := μ.prod μ
    let U : Bool × Bool → Bool := Prod.fst
    let Z : Bool × Bool → Bool := Prod.snd
    let b : Bool → BinaryBelief := fun x ↦
      if x then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩
    let g : Bool × Bool → BinaryBelief := fun p ↦ signaledBelief (b p.1) p.2
    let _ : Fintype (Set.range g) := Fintype.ofFinite (Set.range g)
    let _ : MeasurableSpace (Set.range g) := ⊤
    let _ : MeasurableSingletonClass (Set.range g) := ⟨fun _ ↦ trivial⟩
    Function.Injective b ∧
      U ⟂ᵢ[P] Z ∧
      P.real (Z ⁻¹' ({true} : Set Bool)) = 1 / 2 ∧
      shannonEntropyRVReal
          (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) P <
        shannonEntropyRVReal U P + Real.binEntropy (1 / 2) := by
  intro μ P U Z b g _ _ _
  have hμ_prob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hb_inj : Function.Injective b := by
    intro x₁ x₂ hx
    have hprob := congrArg BinaryBelief.prob1 hx
    cases x₁ <;> cases x₂ <;> simp [b] at hprob ⊢ <;> norm_num at hprob
  have hind : U ⟂ᵢ[P] Z := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : U ⁻¹' s ∩ Z ⁻¹' t = s ×ˢ t := by ext ⟨u, z⟩; simp [U, Z]
    have h2 : U ⁻¹' s = s ×ˢ Set.univ := by ext ⟨u, z⟩; simp [U]
    have h3 : Z ⁻¹' t = Set.univ ×ˢ t := by ext ⟨u, z⟩; simp [Z]
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  have hα : P.real (Z ⁻¹' ({true} : Set Bool)) = 1 / 2 := by
    have hpre : Z ⁻¹' ({true} : Set Bool) = (Set.univ : Set Bool) ×ˢ ({true} : Set Bool) := by
      ext ⟨u, z⟩
      simp [Z]
    rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul,
      PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
      CondIIDHypothesisSpec.coinPMF_true, ENNReal.toReal_ofReal (by norm_num)]
  have hU_ent : shannonEntropyRVReal U P = Real.log 2 := by
    have hmap : P.map U = μ := by
      rw [show U = Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
    have hlog_eq : shannonEntropyReal μ = Real.log (Fintype.card Bool) := by
      rw [shannonEntropyReal_eq_log_card_iff μ]
      intro x
      rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), Fintype.card_bool]
      cases x
      · rw [CondIIDHypothesisSpec.coinPMF_false]
        norm_num
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      · rw [CondIIDHypothesisSpec.coinPMF_true]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
        simp
    rw [shannonEntropyRVReal_def, hmap, hlog_eq, Fintype.card_bool]
    norm_num
  have hbin : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  classical
  let cls : Set.range g → Bool := fun y ↦ decide (y.1 = b true)
  have hcls_inj : Function.Injective cls := by
    rintro ⟨y₁, ⟨x₁, z₁⟩, rfl⟩ ⟨y₂, ⟨x₂, z₂⟩, rfl⟩ heq
    have hcases : ∀ x z, g (x, z) = b true ∨ g (x, z) = b false := by
      intro x z
      cases x <;> cases z
      · exact Or.inl (by ext; simp [g, b, BinaryBelief.invert_prob1]; norm_num)
      · exact Or.inr (by simp [g])
      · exact Or.inr (by ext; simp [g, b, BinaryBelief.invert_prob1]; norm_num)
      · exact Or.inl (by simp [g])
    have hne : b false ≠ b true := fun h ↦ Bool.false_ne_true (hb_inj h)
    rcases hcases x₁ z₁ with h1 | h1 <;> rcases hcases x₂ z₂ with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      have hheq : decide (g (x₁, z₁) = b true) = decide (g (x₂, z₂) = b true) := heq
      rw [h1, h2] at hheq
      simp [hne] at hheq
    · exfalso
      have hheq : decide (g (x₁, z₁) = b true) = decide (g (x₂, z₂) = b true) := heq
      rw [h1, h2] at hheq
      simp [hne] at hheq
    · exact Subtype.ext (h1.trans h2.symm)
  have hcard : Fintype.card (Set.range g) ≤ 2 := by
    simpa [Fintype.card_bool] using Fintype.card_le_of_injective cls hcls_inj
  have hsig_le : shannonEntropyRVReal
      (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)) P ≤ Real.log 2 := by
    rw [shannonEntropyRVReal_def]
    have hmap_prob : IsProbabilityMeasure
        (P.map (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g))) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have h1 := shannonEntropyReal_le_log_card
      (P.map (fun ω ↦ (⟨g (U ω, Z ω), ⟨(U ω, Z ω), rfl⟩⟩ : Set.range g)))
    have hcard_pos : (0 : ℝ) < Fintype.card (Set.range g) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hlog : Real.log (Fintype.card (Set.range g)) ≤ Real.log 2 :=
      Real.log_le_log hcard_pos (by exact_mod_cast hcard)
    exact h1.trans hlog
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hb_inj, hind, hα, ?_⟩
  linarith

end EntropyInterpretation

/-! ### Belief fusion degradation under unbiased coin flipping (Remark 1) -/

section Remark1

/-- **Remark 1 (Eq. (9))**: when $\alpha^{\mathsf{A}} = 1/2$, agent $\mathsf{B}$'s fused belief
reduces to $\bar{\pi}^{\mathsf{B}}_n = w^{\mathsf{B}}_n \pi^{\mathsf{B}}_n +
(1 - w^{\mathsf{B}}_n)[1/2, 1/2]^T$. -/
theorem remark1_fusedBelief_half (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (bB bA : BinaryBelief) :
    fusedBelief w hw0 hw1 bB (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) bA) =
      fusedBelief w hw0 hw1 bB BinaryBelief.uniform := by
  rw [inducedSignaledBelief_half]

/-- **Remark 1 error degradation**: for any $w^{\mathsf{B}}_n \in [0, 1]$, $\pi^{\mathsf{A}}_n$,
and $\pi^{\mathsf{B}}_n$, the MAP error probability based on $\bar{\pi}^{\mathsf{B}}_n$ under
$\alpha^{\mathsf{A}} = 1/2$ is greater than or equal to that based on $\pi^{\mathsf{B}}_n$, with
strict inequality whenever $w^{\mathsf{B}}_n < 1$ and $\pi^{\mathsf{B}}_n \ne [1/2, 1/2]^T$. -/
theorem remark1_fusedErrorProb_map_ge (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (bB bA : BinaryBelief) :
    let bbarB :=
      fusedBelief w hw0 hw1 bB (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) bA)
    fusedErrorProb (mapDecisionPolicy bB) bB ≤ fusedErrorProb (mapDecisionPolicy bbarB) bbarB ∧
    (w < 1 → bB ≠ BinaryBelief.uniform →
      fusedErrorProb (mapDecisionPolicy bB) bB <
        fusedErrorProb (mapDecisionPolicy bbarB) bbarB) := by
  intro bbarB
  have hpi : bbarB = fusedBelief w hw0 hw1 bB BinaryBelief.uniform :=
    remark1_fusedBelief_half w hw0 hw1 bB bA
  rw [hpi, fusedErrorProb_mapDecisionPolicy_eq_minProb,
    fusedErrorProb_mapDecisionPolicy_eq_minProb, BinaryBelief.minProb_def,
    BinaryBelief.minProb_def]
  simp only [fusedBelief_prob, BinaryBelief.uniform_prob]
  have hmin_eq : min (w * bB.prob State.theta0 + (1 - w) * (1 / 2))
      (w * bB.prob State.theta1 + (1 - w) * (1 / 2)) =
      w * min (bB.prob State.theta0) (bB.prob State.theta1) + (1 - w) * (1 / 2) := by
    rw [min_add_add_right, mul_min_of_nonneg _ _ hw0]
  rw [hmin_eq, ← BinaryBelief.minProb_def]
  have hle : bB.minProb ≤ 1 / 2 := bB.minProb_le_half
  refine ⟨by nlinarith, fun hw_lt hne ↦ ?_⟩
  have hlt : bB.minProb < 1 / 2 := by
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    rw [BinaryBelief.minProb_def] at heq
    have h0 : 1 / 2 ≤ bB.prob State.theta0 := heq ▸ min_le_left _ _
    have h1 : 1 / 2 ≤ bB.prob State.theta1 := heq ▸ min_le_right _ _
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] at h0 h1
    ext
    rw [BinaryBelief.uniform_prob1]
    linarith
  nlinarith

end Remark1

end Papers.arxiv_2504_02743
