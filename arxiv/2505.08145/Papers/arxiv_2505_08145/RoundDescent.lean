module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08145.DriftBounds

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Round Client-Drift Bound and One-Round Expected Descent for QMLHFL

This module completes the inductive multi-layer conditional client-drift bound on `blockDriftSq`
and `roundDriftSq` and combines it with `TauCeti.HasLipschitzGrad`, the exact inner-product
identity (`integral_prod_inner_qmlhflRound_sub_eq`), and the repaired second-moment bound
(`integral_prod_norm_qmlhflRound_sub_sq_le`) to establish the one-round expected descent inequality
`one_round_expected_descent` for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.integral_prod_blockDriftSq_le`: inductive multi-layer conditional
  `L^2` client-drift upper bound on `blockDriftSq` at arbitrary layer `k < N` and partial step
  count `m ≤ τ k`.
* `Papers.arxiv_2505_08145.integral_prod_roundDriftSq_le`: global-round conditional `L^2`
  client-drift upper bound on `roundDriftSq` in terms of `repairedRoundDriftSigmaCoeff` and
  `repairedRoundDriftGradCoeff`.
* `Papers.arxiv_2505_08145.one_round_expected_descent`: repaired one-round expected descent
  inequality under `repairedStepSizeCondition` and `TauCeti.HasLipschitzGrad`.

## Source correspondence

* Appendix A (`Proof of Theorem 1`): `integral_prod_blockDriftSq_le`,
  `integral_prod_roundDriftSq_le`, `one_round_expected_descent`.

## Formalization notes

* Replaces the literally false one-round descent bound in Appendix A
  (`QMLHFL_Revised2.tex:1053–1069`, refuted by `wPot_minus_bound_counterexample`) with
  `one_round_expected_descent` using the Young-split coefficients `repairedRoundDriftSigmaCoeff`,
  `repairedRoundDriftGradCoeff`, `repairedCloudVarCoeff`, and `noiseFactor`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Global Round Drift Bound and One-Round Expected Descent -/

section RoundDescent

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

section DescentAssumptions

variable [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
  {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : Fin N → ℝ}
  (hF : TauCeti.HasLipschitzGrad L F gradF)
  (hg_meas : ∀ i, StronglyMeasurable (Function.uncurry (g_loc i)))
  (hg_mem : ∀ i w, MemLp (g_loc i w) 2 μ_g)
  (hg_var : ∀ i w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
  (hQ_meas : ∀ n, StronglyMeasurable (Function.uncurry (Q n)))
  (hQ_comp : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) (q n))

include hF hg_meas hg_mem hg_var hQ_meas hQ_comp

private theorem integral_prod_blockDriftSq_le_max
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x_ref 2 P₀ → MemLp x 2 P₀ →
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
          blockDriftSq H τ μ g_loc Q (x_ref p.1) k hk u m hm p.2 (x p.1)
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) ≤
        noiseFactor N τ k hk m * (H.deviceCount u : ℝ) * meanGradCoeff τ k m *
            ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
          repairedDriftSigmaCoeff H q τ k hk u m * μ ^ 2 * σ ^ 2 +
          repairedDriftGradCoeff H q τ k hk u m * μ ^ 2 *
            ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
              blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)
              ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, _, _, hxref, hx =>
    blockDriftSq_zero_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hg_unbiased hq h0 i m hm P₀ hxref hx
  | k + 1, hk, u, m, hm, _, _, P₀, _, _, _, hxref, hx =>
    blockDriftSq_succ_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hg_unbiased hq hk u m hm P₀ hxref hx fun v _ _ P₀' _ _ _ hxref' hx' ↦
        integral_prod_blockDriftSq_le_max hg_unbiased hq k (Nat.lt_of_succ_lt hk) v
          (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl P₀' hxref' hx'

/-- Inductive multi-layer conditional `L^2` client-drift upper bound on `blockDriftSq` at any
layer `k < N` and partial step count `m ≤ τ k`. -/
theorem integral_prod_blockDriftSq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hxref : MemLp x_ref 2 P₀) (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        blockDriftSq H τ μ g_loc Q (x_ref p.1) k hk u m hm p.2 (x p.1)
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) ≤
      noiseFactor N τ k hk m * (H.deviceCount u : ℝ) * meanGradCoeff τ k m *
          ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
        repairedDriftSigmaCoeff H q τ k hk u m * μ ^ 2 * σ ^ 2 +
        repairedDriftGradCoeff H q τ k hk u m * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
            blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  let x_ref' : ULift.{u, v} Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ x_ref (MeasurableEquiv.ulift.{v, u} ω)
  let x' : ULift.{u, v} Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ x (MeasurableEquiv.ulift.{v, u} ω)
  have hxref' : MemLp x_ref' 2 (uliftMeasure.{u, v} P₀) :=
    hxref.comp_measurePreserving (mp_ulift_down.{u, v} P₀)
  have hx' : MemLp x' 2 (uliftMeasure.{u, v} P₀) :=
    hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)
  have h1 := integral_prod_ulift_eq P₀ (blockNoiseMeasure H τ μ_g μ_q k hk)
    (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
      blockDriftSq H τ μ g_loc Q (x_ref p.1) k hk u m hm p.2 (x p.1))
  have h2 := integral_prod_ulift_eq P₀ (blockNoiseMeasure H τ μ_g μ_q k hk)
    (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
      blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1))
  have h3 : ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ =
      ∫ ω₀ : ULift.{u, v} Ω₀, ‖x' ω₀ - x_ref' ω₀‖ ^ 2 ∂(uliftMeasure.{u, v} P₀) :=
    (mp_integral_comp (mp_ulift_down.{u, v} P₀)
      ((hx.sub hxref).aestronglyMeasurable.norm.pow 2)).symm
  have hmax := integral_prod_blockDriftSq_le_max H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
    hQ_meas hQ_comp hg_unbiased hq k hk u m hm (uliftMeasure.{u, v} P₀) hxref' hx'
  rw [h1, h2, h3]
  exact hmax

/-- Global-round conditional `L^2` client-drift upper bound on `roundDriftSq` in terms of
`repairedRoundDriftSigmaCoeff` and `repairedRoundDriftGradCoeff`. -/
theorem integral_prod_roundDriftSq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN, roundDriftSq H τ μ g_loc Q hN p.2 (x p.1)
      ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) ≤
      repairedRoundDriftSigmaCoeff H q τ hN * μ ^ 2 * σ ^ 2 +
        repairedRoundDriftGradCoeff H q τ hN * μ ^ 2 *
          ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
            roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)
            ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hint_du : ∀ u ∈ H.children kTop (topCloud H hN),
      Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        blockDriftSq H τ μ g_loc Q (x p.1) kTop.val kTop.isLt u (τ kTop) le_rfl
          ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u)
          (x p.1)) (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := fun u _ ↦
    (mp_prod_round_child H τ P₀ μ_g μ_q hN u).integrable_comp_of_integrable
      (integrable_blockDriftSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx hx)
  have hint_gu : ∀ u ∈ H.children kTop (topCloud H hN),
      Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
          ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u)
          (x p.1)) (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := fun u _ ↦
    (mp_prod_round_child H τ P₀ μ_g μ_q hN u).integrable_comp_of_integrable
      (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx)
  have hgs_eq :
      (∑ u ∈ H.children kTop (topCloud H hN),
          ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
            blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt))) =
        ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)
          ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
    simp_rw [roundGradSq_def]
    rw [integral_finsetSum (H.children kTop (topCloud H hN)) hint_gu]
    exact Finset.sum_congr rfl fun u _ ↦ (mp_integral_comp (mp_prod_round_child H τ P₀ μ_g μ_q hN u)
      (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx).aestronglyMeasurable).symm
  have hds_eq :
      ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          roundDriftSq H τ μ g_loc Q hN p.2 (x p.1)
          ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) =
        ∑ u ∈ H.children kTop (topCloud H hN),
          ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
            blockDriftSq H τ μ g_loc Q (x r.1) kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) := by
    simp_rw [roundDriftSq_def]
    rw [integral_finsetSum (H.children kTop (topCloud H hN)) hint_du]
    exact Finset.sum_congr rfl fun u _ ↦ mp_integral_comp (mp_prod_round_child H τ P₀ μ_g μ_q hN u)
      (integrable_blockDriftSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx hx).aestronglyMeasurable
  have hterm : ∀ u ∈ H.children kTop (topCloud H hN),
      ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
          blockDriftSq H τ μ g_loc Q (x r.1) kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
          ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) ≤
        repairedDriftSigmaCoeff H q τ kTop.val kTop.isLt u (τ kTop) * μ ^ 2 * σ ^ 2 +
          repairedRoundDriftGradCoeff H q τ hN * μ ^ 2 *
            ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
              blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
              ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) := by
    intro u hu
    have hb := integral_prod_blockDriftSq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
      hQ_meas hQ_comp hg_unbiased hq kTop.val kTop.isLt u (τ kTop) le_rfl hx hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_add] at hb
    have hsup : repairedDriftGradCoeff H q τ kTop.val kTop.isLt u (τ kTop) ≤
        repairedRoundDriftGradCoeff H q τ hN := by
      rw [repairedRoundDriftGradCoeff_def]
      exact Finset.le_sup' (f := fun v ↦
        repairedDriftGradCoeff H q τ kTop.val kTop.isLt v (τ kTop)) hu
    let I_u := ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
      blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt))
    have hgs_nn : 0 ≤ μ ^ 2 * I_u :=
      mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ blockGradSq_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hmul : repairedDriftGradCoeff H q τ kTop.val kTop.isLt u (τ kTop) * μ ^ 2 * I_u ≤
        repairedRoundDriftGradCoeff H q τ hN * μ ^ 2 * I_u := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsup hgs_nn
    exact hb.trans (add_le_add le_rfl hmul)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    ← repairedRoundDriftSigmaCoeff_def, hgs_eq, ← hds_eq] at hsum
  exact hsum

/-- Repaired one-round expected descent inequality for `N`-layer QMLHFL under Assumptions 1–3 and
`repairedStepSizeCondition`. -/
theorem one_round_expected_descent
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    (hstep : repairedStepSizeCondition H q τ L μ hN)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
        (F (qmlhflRound H τ μ g_loc Q hN p.2 (x p.1)) - F (x p.1))
      ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) ≤
      -(μ / 2) * (totalLocalSteps τ : ℝ) * ∫ ω₀, ‖gradF (x ω₀)‖ ^ 2 ∂P₀ +
        (L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
          repairedRoundDriftSigmaCoeff H q τ hN +
        (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (totalLocalSteps τ : ℝ) := by
  let ν := roundNoiseMeasure H τ μ_g μ_q hN
  rw [repairedStepSizeCondition_def] at hstep
  have hμ_nn : 0 ≤ μ := hstep.1
  have hL_nn : 0 ≤ L := hF.nonneg
  have hntot_pos : (0 : ℝ) < (H.totalDevices : ℝ) := H.cast_totalDevices_pos
  have hntot_ne : (H.totalDevices : ℝ) ≠ 0 := H.cast_totalDevices_ne_zero
  have hy_mem := memLp_qmlhflRound H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN hx
  have hgrad_mem := memLp_grad_comp hF hx
  have hdx_mem : MemLp (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
      qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1) 2 (P₀.prod ν) :=
    hy_mem.sub (hx.comp_fst _)
  have hint_Fy := integrable_comp_of_hasLipschitzGrad hF hy_mem
  have hint_Fx := integrable_comp_of_hasLipschitzGrad hF (hx.comp_fst ν)
  have hint_in := integrable_inner_two (hgrad_mem.comp_fst ν) hdx_mem
  have hint_sq := ((memLp_two_iff_integrable_sq_norm hdx_mem.aestronglyMeasurable).mp
    hdx_mem).const_mul (L / 2)
  have hint_lip_l : Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
      F (qmlhflRound H τ μ g_loc Q hN p.2 (x p.1)) - F (x p.1)) (P₀.prod ν) :=
    hint_Fy.sub hint_Fx
  have hint_lip_r : Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
      ⟪gradF (x p.1), qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1⟫_ℝ +
        L / 2 * ‖qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1‖ ^ 2) (P₀.prod ν) :=
    hint_in.add hint_sq
  have hlip := integral_mono hint_lip_l hint_lip_r fun p ↦ by
    have h := hF.apply_le_add_inner_add_div_norm_sq (x p.1)
      (qmlhflRound H τ μ g_loc Q hN p.2 (x p.1))
    dsimp only; linarith
  rw [integral_add hint_in hint_sq, integral_const_mul] at hlip
  have hfirst := integral_prod_inner_qmlhflRound_sub_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
    hg_var hQ_meas hQ_comp hg_unbiased hN hx hgrad_mem
  have hint_g0 := ((memLp_two_iff_integrable_sq_norm
    (hgrad_mem.comp_fst ν).aestronglyMeasurable).mp (hgrad_mem.comp_fst ν)).const_mul
      ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ)
  have hint_rg :=
    integrable_roundGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN hx
  have hint_rd := (integrable_roundDriftSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
    hN hx).const_mul (L ^ 2)
  have hint_gv := (integrable_inner_two (hgrad_mem.comp_fst ν)
    (memLp_roundGradVec H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN hx)).const_mul 2
  have hint_g0_rg : Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
      ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * ‖gradF (x p.1)‖ ^ 2 +
        roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)) (P₀.prod ν) :=
    hint_g0.add hint_rg
  have hint_smooth_l : Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
      ((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * ‖gradF (x p.1)‖ ^ 2 +
        roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1) -
        L ^ 2 * roundDriftSq H τ μ g_loc Q hN p.2 (x p.1)) (P₀.prod ν) :=
    hint_g0_rg.sub hint_rd
  have hsmooth := integral_mono hint_smooth_l hint_gv fun p ↦
    two_mul_inner_gradF_roundGradVec_ge H τ μ g_loc Q hF hN p.2 (x p.1)
  rw [integral_sub hint_g0_rg hint_rd, integral_add hint_g0 hint_rg, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_fun_fst (fun ω₀ ↦ ‖gradF (x ω₀)‖ ^ 2), probReal_univ, one_smul] at hsmooth
  have hfirst_le :
      ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          ⟪gradF (x p.1), qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1⟫_ℝ ∂(P₀.prod ν) ≤
        -(μ / 2) * (totalLocalSteps τ : ℝ) * ∫ ω₀, ‖gradF (x ω₀)‖ ^ 2 ∂P₀ -
          (μ / (2 * (H.totalDevices : ℝ))) *
            ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1) ∂(P₀.prod ν) +
          (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
            ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundDriftSq H τ μ g_loc Q hN p.2 (x p.1) ∂(P₀.prod ν) := by
    have hmul := mul_le_mul_of_nonneg_left hsmooth (show 0 ≤ μ / (2 * (H.totalDevices : ℝ)) by
      positivity)
    have hsc : -(μ / (H.totalDevices : ℝ)) *
          ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
            ⟪gradF (x p.1), roundGradVec H τ μ g_loc Q gradF hN p.2 (x p.1)⟫_ℝ ∂(P₀.prod ν) =
        -(μ / (2 * (H.totalDevices : ℝ))) *
          (2 * ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
            ⟪gradF (x p.1), roundGradVec H τ μ g_loc Q gradF hN p.2 (x p.1)⟫_ℝ ∂(P₀.prod ν)) := by
      field_simp [hntot_ne]
    have hlhs_simp : (μ / (2 * (H.totalDevices : ℝ))) *
          (((totalLocalSteps τ * H.totalDevices : ℕ) : ℝ) * ∫ ω₀, ‖gradF (x ω₀)‖ ^ 2 ∂P₀ +
            ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1) ∂(P₀.prod ν) -
            L ^ 2 * ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundDriftSq H τ μ g_loc Q hN p.2 (x p.1) ∂(P₀.prod ν)) =
        (μ / 2) * (totalLocalSteps τ : ℝ) * ∫ ω₀, ‖gradF (x ω₀)‖ ^ 2 ∂P₀ +
          (μ / (2 * (H.totalDevices : ℝ))) *
            ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1) ∂(P₀.prod ν) -
          (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
            ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
              roundDriftSq H τ μ g_loc Q hN p.2 (x p.1) ∂(P₀.prod ν) := by
      rw [Nat.cast_mul]; field_simp [hntot_ne]
    dsimp only [ν] at hfirst hmul hsc hlhs_simp ⊢
    linarith [hfirst, hmul, hsc, hlhs_simp]
  have hdrift := mul_le_mul_of_nonneg_left
    (integral_prod_roundDriftSq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hg_unbiased hq hN hx)
    (show 0 ≤ L ^ 2 * μ / (2 * (H.totalDevices : ℝ)) by positivity)
  have hsec := mul_le_mul_of_nonneg_left
    (integral_prod_norm_qmlhflRound_sub_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
      hQ_meas hQ_comp hg_unbiased hq hN hx)
    (show 0 ≤ L / 2 by positivity)
  let G := ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
    roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1) ∂(P₀.prod ν)
  have hG_nn : 0 ≤ G :=
    integral_nonneg fun p ↦ roundGradSq_nonneg H τ μ g_loc Q gradF hN p.2 (x p.1)
  have hstep_neg :
      (L / 2 * ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
          (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) +
        (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
          (repairedRoundDriftGradCoeff H q τ hN * μ ^ 2) -
        μ / (2 * (H.totalDevices : ℝ))) * G ≤ 0 := by
    have hcoeff_le :
        L / 2 * ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
            (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) +
          (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
            (repairedRoundDriftGradCoeff H q τ hN * μ ^ 2) -
          μ / (2 * (H.totalDevices : ℝ)) ≤ 0 := by
      have hfac :
          L / 2 * ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
              (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) +
            (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
              (repairedRoundDriftGradCoeff H q τ hN * μ ^ 2) -
            μ / (2 * (H.totalDevices : ℝ)) =
          (μ / (2 * (H.totalDevices : ℝ))) *
            (L * μ * (totalLocalSteps τ : ℝ) +
              (L * μ / (H.totalDevices : ℝ)) * repairedCloudVarCoeff H q τ hN +
              L ^ 2 * μ ^ 2 * repairedRoundDriftGradCoeff H q τ hN - 1) := by
        field_simp [hntot_ne]
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hstep.2])
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff_le hG_nn
  have hdrift_alg :
      (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
          (repairedRoundDriftSigmaCoeff H q τ hN * μ ^ 2 * σ ^ 2 +
            repairedRoundDriftGradCoeff H q τ hN * μ ^ 2 * G) =
        (L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
            repairedRoundDriftSigmaCoeff H q τ hN +
          (L ^ 2 * μ / (2 * (H.totalDevices : ℝ))) *
            (repairedRoundDriftGradCoeff H q τ hN * μ ^ 2) * G := by ring
  have hsec_alg :
      L / 2 * ((μ ^ 2 * σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N *
            noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
              (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
            (totalLocalSteps τ : ℝ) +
          ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
            (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) * G) =
        (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
            noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
              (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
            (totalLocalSteps τ : ℝ) +
          L / 2 * ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
            (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) * G := by ring
  dsimp only [ν, G] at hlip hfirst_le hdrift hsec hstep_neg hdrift_alg hsec_alg ⊢
  linarith [hlip, hfirst_le, hdrift, hsec, hstep_neg, hdrift_alg, hsec_alg]

end DescentAssumptions

end

end RoundDescent

end Papers.arxiv_2505_08145
