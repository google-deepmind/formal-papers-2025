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

public import Papers.arxiv_2505_08145.ComplementaryGP
public import Papers.arxiv_2505_08145.RoundDescent

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence Guarantees, Special Cases, Structural Remarks, and Joint Non-Vacuity

This module establishes the multi-round convergence rate guarantees for `N`-layer QMLHFL
(`arXiv:2505.08145v2`, Section IV) under standard Lean axioms, together with:

1. **Repaired Theorem 1** (`qmlhfl_convergence_repaired`, `qmlhfl_convergence_exp_free`):
   multi-round telescoping of `one_round_expected_descent` using `repairedRoundDriftSigmaCoeff_le`
   and `noiseFactor_le_two`.
2. **Corollaries 1 & 2** (`corollary1_no_quantization`, `corollary1_unit_schedule`,
   `corollary2_two_layer`): specialization to zero quantization (`q = 0`), unit schedule
   (`∀ n, τ n = 1`, recovering exact `0 < μ ∧ L * μ ≤ 1` and `L * μ * σ ^ 2 / N_tot`), and
   two-layer hierarchical FL (`N = 2`).
3. **Link to Section V & Structural Remarks 3–9** (`rateErrorBracket_eq_errorBracket`,
   `convergence_speed_improves_with_totalLocalSteps`, `rateErrorBracket_mono_layerCard`,
   `rateErrorBracket_mono_quant`, `quantProd_const_eq_pow`, `quantProd_ge_one_add_sum`,
   `lower_layer_quant_amplification`): formalizing the rate-error bracket equivalence and the
   monotone architectural, depth, and quantization sensitivities.
4. **Joint `N = 2` non-vacuity witness** (`exists_joint_qmlhfl_convergence_instance`):
   simultaneously instantiating every hypothesis of `qmlhfl_convergence_repaired` on a concrete
   2-layer hierarchy (`uniformBranchingHierarchy ![2, 2]`), `EuclideanSpace ℝ (Fin 2)`,
   `τ = ![2, 2]`, `F(w) = ‖w‖ ^ 2 / 2`, `fairCoinMeasure`, `rademacherCompressor`, `T = 2`,
   and explicit positive learning rate `μ = 1 / 10000`.

## Main declarations

* `Papers.arxiv_2505_08145.qmlhfl_telescoping_bound`, `qmlhfl_convergence_repaired`,
  `qmlhfl_convergence_exp_free`: repaired Theorem 1 multi-round convergence bounds.
* `Papers.arxiv_2505_08145.corollary1_no_quantization`, `corollary1_unit_schedule`,
  `corollary2_two_layer`: repaired Corollaries 1 and 2 and unit-schedule exact recovery.
* `Papers.arxiv_2505_08145.rateErrorBracket_eq_errorBracket`,
  `convergence_speed_improves_with_totalLocalSteps`, `rateErrorBracket_mono_layerCard`,
  `rateErrorBracket_mono_quant`, `quantProd_const_eq_pow`, `quantProd_ge_one_add_sum`,
  `lower_layer_quant_amplification`: Section IV Remarks 3–9 and Section V objective link.
* `Papers.arxiv_2505_08145.exists_joint_qmlhfl_convergence_instance`: joint non-vacuity theorem.

## Source correspondence

* Section IV (`Convergence Analysis`, Theorem 1, Corollaries 1–2, Remarks 3–9):
  `qmlhfl_convergence_repaired`,
  `qmlhfl_convergence_exp_free`, `corollary1_no_quantization`, `corollary1_unit_schedule`,
  `corollary2_two_layer`, `rateErrorBracket_mono_layerCard`, `rateErrorBracket_mono_quant`,
  `quantProd_const_eq_pow`, `quantProd_ge_one_add_sum`.
* Appendix A (`Proof of Theorem 1`): `qmlhfl_telescoping_bound`.

## Formalization notes

* Replaces the literal Theorem 1 `A_n` index slip (`paperLiteralA_eq` vs. `appendixRepairedA_eq`)
  and the invalid multi-step variance splitting in Appendix A Steps `(a)`–`(c)` and
  `QMLHFL_Revised2.tex:1053–1069` (`wPot_minus_bound_counterexample`) with
  `repairedStepSizeCondition` and the Young-split drift factor
  `2 * (1 + 2 * N) * L ^ 2 * μ ^ 2 * rateErrorBracket H q τ * σ ^ 2`
  plus `noiseFactor`-weighted quantization variance term (bounded uniformly by `2` via
  `noiseFactor_le_two` and equal to `1` when `∀ n, τ n = 1`).
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u

/-! ### Multi-Round Telescoping and Repaired Theorem 1 -/

section ConvergenceTheorems

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

section StandingAssumptions

variable [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
  {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hF : TauCeti.HasLipschitzGrad L F gradF)
  (hg_meas : ∀ i, StronglyMeasurable (Function.uncurry (g_loc i)))
  (hg_mem : ∀ i w, MemLp (g_loc i w) 2 μ_g)
  (hg_var : ∀ i w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
  (hQ_meas : ∀ n, StronglyMeasurable (Function.uncurry (Q n)))

include hF hg_meas hg_mem hg_var hQ_meas

section WithCompressor

variable {q : Fin N → ℝ}
  (hQ_comp : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) (q n))

include hQ_comp

/-- Expected one-round objective change along a `T`-round QMLHFL trajectory at round `t : Fin T`,
obtained by pushing `loopSampleMeasure` forward to the `t`-round prefix and step `t`. -/
theorem round_t_expected_descent
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    (hstep : repairedStepSizeCondition H q τ L μ hN)
    {T : ℕ} (w₀ : EuclideanSpace ℝ (Fin d)) (t : Fin T) :
    ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
        F (qmlhflState H τ μ g_loc Q hN (t.val + 1) t.isLt ξ w₀)
        ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) -
      ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
        F (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)
        ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) ≤
      -(μ / 2) * (totalLocalSteps τ : ℝ) *
          ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
            ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
            ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) +
        (L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
          repairedRoundDriftSigmaCoeff H q τ hN +
        (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (totalLocalSteps τ : ℝ) := by
  let ν := roundNoiseMeasure H τ μ_g μ_q hN
  let PT := loopSampleMeasure ν T
  let Pt := loopSampleMeasure ν t.val
  have hx_t : MemLp (fun ζ : LoopSample (RoundNoise H τ R_g R_q hN) t.val ↦
      runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val ζ w₀) 2 Pt :=
    memLp_runLoopSteps_qmlhflRound H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hN w₀ t.val
  have hdesc := one_round_expected_descent H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp hg_unbiased hq hN hstep hx_t
  have hmp_pair := measurePreserving_loopSamplePrefix_prod_stepAt ν t.isLt
  have hmp_pref := measurePreserving_loopSamplePrefix ν t.isLt.le
  have hy_mem := memLp_qmlhflRound H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN hx_t
  have hint_Fy := integrable_comp_of_hasLipschitzGrad hF hy_mem
  have hint_Fx := integrable_comp_of_hasLipschitzGrad hF (hx_t.comp_fst ν)
  have hint_diff : Integrable (fun p : LoopSample (RoundNoise H τ R_g R_q hN) t.val ×
      RoundNoise H τ R_g R_q hN ↦
      F (qmlhflRound H τ μ g_loc Q hN p.2
        (runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val p.1 w₀)) -
      F (runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val p.1 w₀)) (Pt.prod ν) :=
    hint_Fy.sub hint_Fx
  have hpull_diff :
      ∫ p : LoopSample (RoundNoise H τ R_g R_q hN) t.val × RoundNoise H τ R_g R_q hN,
          (F (qmlhflRound H τ μ g_loc Q hN p.2
            (runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val p.1 w₀)) -
          F (runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val p.1 w₀)) ∂(Pt.prod ν) =
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          (F (qmlhflState H τ μ g_loc Q hN (t.val + 1) t.isLt ξ w₀) -
          F (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)) ∂PT :=
    (mp_integral_comp_eq hmp_pair hint_diff.aestronglyMeasurable fun ξ ↦ by
      rw [qmlhflState_succ, qmlhflState_def, loopIntermediate_def]).symm
  have hint_T1 := integrable_comp_of_hasLipschitzGrad hF
    (memLp_qmlhflState H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN t.isLt w₀)
  have hint_T0 := integrable_comp_of_hasLipschitzGrad hF
    (memLp_qmlhflState H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN
      t.isLt.le w₀)
  rw [integral_sub hint_T1 hint_T0] at hpull_diff
  have hgrad_t := memLp_grad_comp hF hx_t
  have hpull_g :
      ∫ ζ : LoopSample (RoundNoise H τ R_g R_q hN) t.val,
          ‖gradF (runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t.val ζ w₀)‖ ^ 2 ∂Pt =
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2 ∂PT :=
    (mp_integral_comp_eq hmp_pref (hgrad_t.aestronglyMeasurable.norm.pow 2) fun ξ ↦ by
      rw [qmlhflState_def, loopIntermediate_def]; rfl).symm
  dsimp only [ν, PT, Pt] at hdesc hpull_diff hpull_g ⊢
  rw [hpull_diff, hpull_g] at hdesc
  exact hdesc

/-- Multi-round telescoping descent bound over `T` global rounds
(Appendix A `QMLHFL_Revised2.tex:1076`, repaired). -/
theorem qmlhfl_telescoping_bound
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    (hstep : repairedStepSizeCondition H q τ L μ hN)
    (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
        F (qmlhflFinal H τ μ g_loc Q hN T ξ w₀)
        ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) - F w₀ ≤
      -(μ / 2) * (totalLocalSteps τ : ℝ) *
          ∑ t : Fin T,
            ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
              ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
              ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) +
        (T : ℝ) * ((L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
            repairedRoundDriftSigmaCoeff H q τ hN +
          (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
            noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
              (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
            (totalLocalSteps τ : ℝ)) := by
  let ν := roundNoiseMeasure H τ μ_g μ_q hN
  let PT := loopSampleMeasure ν T
  have hsum :
      (∑ t : Fin T,
        (∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
            F (qmlhflState H τ μ g_loc Q hN (t.val + 1) t.isLt ξ w₀) ∂PT -
          ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
            F (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀) ∂PT)) ≤
      ∑ t : Fin T,
        (-(μ / 2) * (totalLocalSteps τ : ℝ) *
            ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
              ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2 ∂PT +
          (L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
            repairedRoundDriftSigmaCoeff H q τ hN +
          (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
            noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
              (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
            (totalLocalSteps τ : ℝ)) :=
    Finset.sum_le_sum fun t _ ↦
      round_t_expected_descent H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        hg_unbiased hq hN hstep w₀ t
  let f : ℕ → ℝ := fun k ↦
    if hk : k ≤ T then
      ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
        F (qmlhflState H τ μ g_loc Q hN k hk ξ w₀) ∂PT
    else 0
  have htele :
      (∑ t : Fin T,
        (∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
            F (qmlhflState H τ μ g_loc Q hN (t.val + 1) t.isLt ξ w₀) ∂PT -
          ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
            F (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀) ∂PT)) =
      ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
        F (qmlhflFinal H τ μ g_loc Q hN T ξ w₀) ∂PT - F w₀ := by
    have hcongr :
        (∑ t : Fin T,
          (∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
              F (qmlhflState H τ μ g_loc Q hN (t.val + 1) t.isLt ξ w₀) ∂PT -
            ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
              F (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀) ∂PT)) =
        ∑ k ∈ Finset.range T, (f (k + 1) - f k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [f]
      split_ifs with h1 h2
      · rfl
      · exact absurd t.isLt.le h2
      · exact absurd t.isLt h1
      · exact absurd t.isLt h1
    rw [hcongr, Finset.sum_range_sub f T]
    dsimp only [f]
    split_ifs with h1 h2
    · have htop : ∀ ξ, qmlhflState H τ μ g_loc Q hN T h1 ξ w₀ =
          qmlhflFinal H τ μ g_loc Q hN T ξ w₀ :=
        fun ξ ↦ qmlhflState_top H τ μ g_loc Q hN T ξ w₀
      have hzero : ∀ ξ, qmlhflState H τ μ g_loc Q hN 0 h2 ξ w₀ = w₀ :=
        fun ξ ↦ qmlhflState_zero H τ μ g_loc Q hN ξ w₀
      simp_rw [htop, hzero, integral_const, probReal_univ, one_smul]
    · exact absurd (Nat.zero_le T) h2
    · exact absurd le_rfl h1
    · exact absurd le_rfl h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
  dsimp only [ν, PT] at htele hsum ⊢
  rw [htele] at hsum
  linarith [hsum]

/-- **Repaired Theorem 1** (`arXiv:2505.08145v2`, Section IV):
time-averaged expected squared gradient norm bound for `N`-layer QMLHFL after `T > 0` global rounds
under Assumptions 1–3, `repairedStepSizeCondition`, and global lower bound `∀ w, FStar ≤ F w`. -/
theorem qmlhfl_convergence_repaired
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    (hstep : repairedStepSizeCondition H q τ L μ hN)
    (hμ_pos : 0 < μ) (hτ_pos : ∀ n, 0 < τ n)
    {T : ℕ} (hT : 0 < T) {FStar : ℝ} (hFStar : ∀ w, FStar ≤ F w)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
          ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) ≤
      2 * (F w₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ : ℝ)) +
        2 * (1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 2 * rateErrorBracket H q τ * σ ^ 2 +
        L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by
  let ν := roundNoiseMeasure H τ μ_g μ_q hN
  let PT := loopSampleMeasure ν T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hK_pos_nat : 0 < totalLocalSteps τ := by
    rw [totalLocalSteps_def]; exact Finset.prod_pos fun n _ ↦ hτ_pos n
  have hK_pos : (0 : ℝ) < (totalLocalSteps τ : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hntot_pos : (0 : ℝ) < (H.totalDevices : ℝ) := H.cast_totalDevices_pos
  have hntot_ne : (H.totalDevices : ℝ) ≠ 0 := H.cast_totalDevices_ne_zero
  have hdenom_pos : 0 < (μ / 2) * (totalLocalSteps τ : ℝ) * (T : ℝ) := by positivity
  have htele := qmlhfl_telescoping_bound H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp hg_unbiased hq hN hstep T w₀
  have hFT_ge : FStar ≤ ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
      F (qmlhflFinal H τ μ g_loc Q hN T ξ w₀) ∂PT := by
    have hint_FT := integrable_comp_of_hasLipschitzGrad hF
      (memLp_runLoopSteps_qmlhflRound H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp hN w₀ T)
    have hmono := integral_mono (integrable_const FStar) hint_FT fun ξ ↦ hFStar _
    simpa only [qmlhflFinal_def, integral_const, probReal_univ, one_smul] using hmono
  have hdrift_bd := repairedRoundDriftSigmaCoeff_le H q τ hN
  have hdrift_mul :
      (L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) *
          repairedRoundDriftSigmaCoeff H q τ hN ≤
        (1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 3 * (totalLocalSteps τ : ℝ) *
          rateErrorBracket H q τ * σ ^ 2 := by
    have hc_nn : 0 ≤ L ^ 2 * μ ^ 3 * σ ^ 2 / (2 * (H.totalDevices : ℝ)) := by positivity
    refine (mul_le_mul_of_nonneg_left hdrift_bd hc_nn).trans_eq ?_
    field_simp [hntot_ne]
  let S := ∑ t : Fin T,
    ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
      ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2 ∂PT
  have hS_le :
      (μ / 2) * (totalLocalSteps τ : ℝ) * S ≤
        (F w₀ - FStar) +
          (T : ℝ) * ((1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 3 * (totalLocalSteps τ : ℝ) *
              rateErrorBracket H q τ * σ ^ 2 +
            (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
              noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
                (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
              (totalLocalSteps τ : ℝ)) := by
    have hT_drift := mul_le_mul_of_nonneg_left
      (add_le_add_right hdrift_mul
        ((L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (totalLocalSteps τ : ℝ)))
      hT_pos.le
    dsimp only [ν, PT, S] at htele hFT_ge ⊢
    linarith [htele, hFT_ge, hT_drift]
  have hdiv := div_le_div_of_nonneg_right hS_le hdenom_pos.le
  have hlhs_eq :
      ((μ / 2) * (totalLocalSteps τ : ℝ) * S) / ((μ / 2) * (totalLocalSteps τ : ℝ) * (T : ℝ)) =
        (1 / (T : ℝ)) * S := by
    field_simp [hμ_pos.ne', hK_pos.ne', hT_pos.ne']
  have hrhs_eq :
      ((F w₀ - FStar) +
          (T : ℝ) * ((1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 3 * (totalLocalSteps τ : ℝ) *
              rateErrorBracket H q τ * σ ^ 2 +
            (L * μ ^ 2 * σ ^ 2 / (2 * (H.totalDevices : ℝ))) * quantProd q N *
              noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
                (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
              (totalLocalSteps τ : ℝ))) /
        ((μ / 2) * (totalLocalSteps τ : ℝ) * (T : ℝ)) =
      2 * (F w₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ : ℝ)) +
        2 * (1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 2 * rateErrorBracket H q τ * σ ^ 2 +
        L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by
    field_simp [hμ_pos.ne', hK_pos.ne', hT_pos.ne', hntot_ne]; ring
  rw [hlhs_eq, hrhs_eq] at hdiv
  exact hdiv

/-- Exponential-free repaired Theorem 1 convergence bound using `noiseFactor_le_two`, yielding a
depth-uniform factor `2` on the stochastic quantization variance term. -/
theorem qmlhfl_convergence_exp_free
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    (hstep : repairedStepSizeCondition H q τ L μ hN)
    (hμ_pos : 0 < μ) (hτ_pos : ∀ n, 0 < τ n)
    {T : ℕ} (hT : 0 < T) {FStar : ℝ} (hFStar : ∀ w, FStar ≤ F w)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
          ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) ≤
      2 * (F w₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ : ℝ)) +
        2 * (1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 2 * rateErrorBracket H q τ * σ ^ 2 +
        2 * L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N := by
  have hmain := qmlhfl_convergence_repaired H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp hg_unbiased hq hN hstep hμ_pos hτ_pos hT hFStar w₀
  have hnf := noiseFactor_le_two τ hN (N - 1) (Nat.sub_lt hN zero_lt_one)
    (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
  have hL_nn : 0 ≤ L := hF.nonneg
  have hqp := quantProd_nonneg hq N
  have hc_nn : 0 ≤ L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N := by positivity
  have hmul := mul_le_mul_of_nonneg_left hnf hc_nn
  linarith [hmain, hmul]

end WithCompressor

/-! ### Corollaries 1 & 2 and Unit-Schedule Specialization -/

/-- **Repaired Corollary 1** (`arXiv:2505.08145v2`, Section IV, zero quantization `q ≡ 0`):
perfect transmission (`Q n = fun _ x ↦ x`) removes all quantization factors `quantProd q k = 1`. -/
theorem corollary1_no_quantization
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hN : 0 < N)
    (hQ_id : ∀ n, Q n = fun _ x ↦ x)
    (hstep : repairedStepSizeCondition H (fun _ ↦ 0) τ L μ hN)
    (hμ_pos : 0 < μ) (hτ_pos : ∀ n, 0 < τ n)
    {T : ℕ} (hT : 0 < T) {FStar : ℝ} (hFStar : ∀ w, FStar ≤ F w)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
          ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) ≤
      2 * (F w₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ : ℝ)) +
        2 * (1 + 2 * (N : ℝ)) * L ^ 2 * μ ^ 2 *
          (∑ n : Fin N, ((H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ)) *
            ((τ n - 1 : ℕ) : ℝ) * (prefixSteps τ n.val : ℝ)) * σ ^ 2 +
        2 * L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) := by
  have hQ_zero : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) 0 := fun n ↦ by
    rw [hQ_id n]; exact Optimization.isUnbiasedCompressor_id (μ_q n)
  have hmain := qmlhfl_convergence_exp_free H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_zero hg_unbiased (fun _ ↦ le_rfl) hN hstep hμ_pos hτ_pos hT hFStar w₀
  have hbr : rateErrorBracket H (fun _ ↦ 0) τ =
      ∑ n : Fin N, ((H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ)) *
        ((τ n - 1 : ℕ) : ℝ) * (prefixSteps τ n.val : ℝ) := by
    rw [rateErrorBracket_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [quantProd_zero_profile, mul_one]
  rw [hbr, quantProd_zero_profile, mul_one] at hmain
  exact hmain

/-- **Unit-Schedule Specialization of Corollary 1** (`q ≡ 0` and `∀ n, τ n = 1`): recovers the
exact unquantized SGD step-size condition `0 < μ ∧ L * μ ≤ 1` and exact variance rate
`2 * (F w₀ - FStar) / (μ * T) + L * μ * σ ^ 2 / N_tot` with unit constant `1`. -/
theorem corollary1_unit_schedule
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hN : 0 < N)
    (hQ_id : ∀ n, Q n = fun _ x ↦ x) (hτ : ∀ n, τ n = 1)
    (hμ_pos : 0 < μ) (hLμ : L * μ ≤ 1)
    {T : ℕ} (hT : 0 < T) {FStar : ℝ} (hFStar : ∀ w, FStar ≤ F w)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q hN) T,
          ‖gradF (qmlhflState H τ μ g_loc Q hN t.val t.isLt.le ξ w₀)‖ ^ 2
          ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) ≤
      2 * (F w₀ - FStar) / (μ * (T : ℝ)) + L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) := by
  have hQ_zero : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) 0 := fun n ↦ by
    rw [hQ_id n]; exact Optimization.isUnbiasedCompressor_id (μ_q n)
  have hstep : repairedStepSizeCondition H (fun _ ↦ 0) τ L μ hN :=
    (repairedStepSizeCondition_unit_zero_quant_iff H hτ L μ hN).mpr ⟨hμ_pos.le, hLμ⟩
  have hmain := qmlhfl_convergence_repaired H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_zero hg_unbiased (fun _ ↦ le_rfl) hN hstep hμ_pos (fun n ↦ by rw [hτ n]; exact zero_lt_one)
    hT hFStar w₀
  have htot : totalLocalSteps τ = 1 := by
    rw [totalLocalSteps_def]; exact Finset.prod_eq_one fun n _ ↦ hτ n
  have hnf : noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
      (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) = 1 :=
    noiseFactor_eq_one_of_unit hτ (N - 1) (Nat.sub_lt hN zero_lt_one)
      (by rw [hτ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩])
  rw [htot, Nat.cast_one, mul_one, rateErrorBracket_eq_zero_of_unit H _ hτ,
    quantProd_zero_profile, hnf] at hmain
  simpa only [mul_zero, zero_mul, add_zero, mul_one] using hmain

end StandingAssumptions

end

end ConvergenceTheorems

section TwoLayerCorollary

noncomputable section

/-- **Repaired Corollary 2** (`arXiv:2505.08145v2`, Section IV, two-layer hierarchical FL `N = 2`):
explicit two-layer rate expression separating `(τ 0 - 1)` and
`(C_1 / N_tot) * (τ 1 - 1) * (1 + q 0) * τ 0` and quantization variance `(1 + q 0) * (1 + q 1)`. -/
theorem corollary2_two_layer
    {d : ℕ} (H : Hierarchy.{u} 2) (τ : Fin 2 → ℕ) (μ : ℝ)
    {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin 2 → Type u} [∀ n, MeasurableSpace (R_q n)]
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (Q : ∀ n : Fin 2, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)]
    {L σ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : Fin 2 → ℝ}
    (hF : TauCeti.HasLipschitzGrad L F gradF)
    (hg_meas : ∀ i, StronglyMeasurable (Function.uncurry (g_loc i)))
    (hg_mem : ∀ i w, MemLp (g_loc i w) 2 μ_g)
    (hg_var : ∀ i w, ∫ r, ‖g_loc i w r - gradF w‖ ^ 2 ∂μ_g ≤ σ ^ 2)
    (hQ_meas : ∀ n, StronglyMeasurable (Function.uncurry (Q n)))
    (hQ_comp : ∀ n, Optimization.IsUnbiasedCompressor (Q n) (μ_q n) (q n))
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    (hstep : repairedStepSizeCondition H q τ L μ (by decide : 0 < 2))
    (hμ_pos : 0 < μ) (hτ_pos : ∀ n, 0 < τ n)
    {T : ℕ} (hT : 0 < T) {FStar : ℝ} (hFStar : ∀ w, FStar ≤ F w)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (T : ℝ)) * ∑ t : Fin T,
        ∫ ξ : LoopSample (RoundNoise H τ R_g R_q (by decide : 0 < 2)) T,
          ‖gradF (qmlhflState H τ μ g_loc Q (by decide : 0 < 2) t.val t.isLt.le ξ w₀)‖ ^ 2
          ∂(loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q (by decide : 0 < 2)) T) ≤
      2 * (F w₀ - FStar) / (μ * (T : ℝ) * ((τ 0 : ℝ) * (τ 1 : ℝ))) +
        10 * L ^ 2 * μ ^ 2 *
          (((τ 0 - 1 : ℕ) : ℝ) +
            ((H.layerCard 1 : ℝ) / (H.totalDevices : ℝ)) * ((τ 1 - 1 : ℕ) : ℝ) *
              (1 + q 0) * (τ 0 : ℝ)) * σ ^ 2 +
        2 * L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * ((1 + q 0) * (1 + q 1)) := by
  have hmain := qmlhfl_convergence_exp_free H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp hg_unbiased hq (by decide : 0 < 2) hstep hμ_pos hτ_pos hT hFStar w₀
  have htot : (totalLocalSteps τ : ℝ) = (τ 0 : ℝ) * (τ 1 : ℝ) := by
    rw [totalLocalSteps_def, Fin.prod_univ_two, Nat.cast_mul]
  have hqp1 : quantProd q 1 = 1 + q 0 := by
    rw [quantProd_succ q (by decide : 0 < 2), quantProd_zero, mul_one]; rfl
  have hqp2 : quantProd q 2 = (1 + q 0) * (1 + q 1) := by
    rw [quantProd_ge q le_rfl, Fin.prod_univ_two]
  have hpre1 : prefixSteps τ 1 = τ 0 := by
    change prefixSteps τ ((0 : Fin 2).val + 1) = τ 0
    rw [prefixSteps_succ τ 0, Fin.val_zero, prefixSteps_zero, one_mul]
  have hbr : rateErrorBracket H q τ =
      ((τ 0 - 1 : ℕ) : ℝ) +
        ((H.layerCard 1 : ℝ) / (H.totalDevices : ℝ)) * ((τ 1 - 1 : ℕ) : ℝ) *
          (1 + q 0) * (τ 0 : ℝ) := by
    rw [rateErrorBracket_def, Fin.sum_univ_two]
    have h0 : H.layerCard (0 : Fin 2).castSucc = H.totalDevices := H.layerCard_zero
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    simp only [Fin.val_zero, Fin.val_one, h0, h1, div_self H.cast_totalDevices_ne_zero,
      quantProd_zero, prefixSteps_zero, hqp1, hpre1, Nat.cast_one, one_mul, mul_one]
  rw [htot, hqp2, hbr] at hmain
  norm_num at hmain ⊢
  linarith [hmain]

end

end TwoLayerCorollary

/-! ### Section V Objective Link and Structural Remarks 3–9 -/

section RemarksAndBridge

variable {N : ℕ}

/-- Exact equivalence between `rateErrorBracket` (Section IV, integer schedule `τ : Fin N → ℕ`)
and `errorBracket` (Section V, real schedule `fun n ↦ (τ n : ℝ)`) whenever `∀ n, 0 < τ n`. -/
theorem rateErrorBracket_eq_errorBracket (H : Hierarchy.{u} N) (q : Fin N → ℝ)
    {τ : Fin N → ℕ} (hτ : ∀ n, 0 < τ n) :
    rateErrorBracket H q τ = errorBracket H q (fun n ↦ (τ n : ℝ)) := by
  rw [rateErrorBracket_def H, errorBracket_def H]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : ((τ n - 1 : ℕ) : ℝ) = (τ n : ℝ) - 1 := by rw [Nat.cast_sub (hτ n), Nat.cast_one]
  have hfilt : Finset.univ.filter (fun m : Fin N ↦ m.val < n.val) =
      Finset.univ.filter (fun m : Fin N ↦ m < n) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.lt_def.symm
  have hqp : quantProd q n.val = ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < n), (1 + q m) := by
    rw [quantProd_def, hfilt]
  have hpre : (prefixSteps τ n.val : ℝ) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin N ↦ m < n), (τ m : ℝ) := by
    rw [prefixSteps_def, hfilt, Nat.cast_prod]
  rw [hsub, hqp, hpre]

/-- **Remarks 3–4**: increasing the total intra-layer local step product `totalLocalSteps τ₁ ≤
totalLocalSteps τ₂` monotonically decreases the convergence-speed leading term
`2 * (F₀ - FStar) / (μ * T * totalLocalSteps τ)`. -/
theorem convergence_speed_improves_with_totalLocalSteps {τ₁ τ₂ : Fin N → ℕ}
    (hτ₁ : ∀ n, 0 < τ₁ n) (hle : ∀ n, τ₁ n ≤ τ₂ n)
    {μ F₀ FStar : ℝ} (hμ : 0 < μ) (hF : FStar ≤ F₀) {T : ℕ} (hT : 0 < T) :
    2 * (F₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ₂ : ℝ)) ≤
      2 * (F₀ - FStar) / (μ * (T : ℝ) * (totalLocalSteps τ₁ : ℝ)) := by
  have hK₁ : 0 < totalLocalSteps τ₁ := by
    rw [totalLocalSteps_def]; exact Finset.prod_pos fun n _ ↦ hτ₁ n
  have hK_le : totalLocalSteps τ₁ ≤ totalLocalSteps τ₂ := by
    rw [totalLocalSteps_def, totalLocalSteps_def]
    exact Finset.prod_le_prod fun n _ ↦ hle n
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd₁ : 0 < μ * (T : ℝ) * (totalLocalSteps τ₁ : ℝ) :=
    mul_pos (mul_pos hμ hT_pos) (Nat.cast_pos.mpr hK₁)
  exact div_le_div_of_nonneg_left (by linarith) hd₁
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK_le) (mul_pos hμ hT_pos).le)

/-- **Remarks 3 & 8**: holding the total number of devices fixed (`H₁.totalDevices =
H₂.totalDevices`), adding edge servers at any layer (`∀ n, H₁.layerCard n ≤ H₂.layerCard n`)
monotonically increases `rateErrorBracket`. -/
theorem rateErrorBracket_mono_layerCard (H₁ H₂ : Hierarchy.{u} N)
    (hdev : H₁.totalDevices = H₂.totalDevices)
    (hcard : ∀ n : Fin N, H₁.layerCard n.castSucc ≤ H₂.layerCard n.castSucc)
    {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) (τ : Fin N → ℕ) :
    rateErrorBracket H₁ q τ ≤ rateErrorBracket H₂ q τ := by
  rw [rateErrorBracket_def, rateErrorBracket_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hqp := quantProd_nonneg hq n.val
  have hfrac : (H₁.layerCard n.castSucc : ℝ) / (H₁.totalDevices : ℝ) ≤
      (H₂.layerCard n.castSucc : ℝ) / (H₂.totalDevices : ℝ) := by
    rw [hdev]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard n)) (Nat.cast_nonneg _)
  have hrhs_nn : 0 ≤ ((τ n - 1 : ℕ) : ℝ) * quantProd q n.val * (prefixSteps τ n.val : ℝ) := by
    positivity
  calc
    (H₁.layerCard n.castSucc : ℝ) / (H₁.totalDevices : ℝ) * ((τ n - 1 : ℕ) : ℝ) *
        quantProd q n.val * (prefixSteps τ n.val : ℝ)
      = ((H₁.layerCard n.castSucc : ℝ) / (H₁.totalDevices : ℝ)) *
          (((τ n - 1 : ℕ) : ℝ) * quantProd q n.val * (prefixSteps τ n.val : ℝ)) := by ring
    _ ≤ ((H₂.layerCard n.castSucc : ℝ) / (H₂.totalDevices : ℝ)) *
          (((τ n - 1 : ℕ) : ℝ) * quantProd q n.val * (prefixSteps τ n.val : ℝ)) :=
        mul_le_mul_of_nonneg_right hfrac hrhs_nn
    _ = (H₂.layerCard n.castSucc : ℝ) / (H₂.totalDevices : ℝ) * ((τ n - 1 : ℕ) : ℝ) *
          quantProd q n.val * (prefixSteps τ n.val : ℝ) := by ring

/-- **Remark 9 (monotonicity in quantization variance)**: increasing layer-wise quantization
variances (`q₁ ≤ q₂`) monotonically increases `rateErrorBracket`. -/
theorem rateErrorBracket_mono_quant (H : Hierarchy.{u} N) {q₁ q₂ : Fin N → ℝ}
    (hq₁ : ∀ n, 0 ≤ q₁ n) (hq : ∀ n, q₁ n ≤ q₂ n) (τ : Fin N → ℕ) :
    rateErrorBracket H q₁ τ ≤ rateErrorBracket H q₂ τ := by
  rw [rateErrorBracket_def, rateErrorBracket_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hqp := quantProd_mono_q hq₁ hq n.val
  have hleft : 0 ≤ (H.layerCard n.castSucc : ℝ) / (H.totalDevices : ℝ) * ((τ n - 1 : ℕ) : ℝ) := by
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp hleft) (Nat.cast_nonneg _)

/-- **Remark 9 (uniform quantization exponential depth growth)**: for constant quantization variance
`q_n = q₀`, the full product equals `(1 + q₀) ^ N`. -/
theorem quantProd_const_eq_pow (N : ℕ) (q₀ : ℝ) :
    quantProd (fun _ : Fin N ↦ q₀) N = (1 + q₀) ^ N := by
  rw [quantProd_ge _ le_rfl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Remark 9 (linear lower bound in small-quantization regime)**: for nonnegative `q`,
`1 + ∑_{r < k} q r ≤ quantProd q k`. -/
theorem quantProd_ge_one_add_sum {q : Fin N → ℝ} (hq : ∀ n, 0 ≤ q n) (k : ℕ) :
    1 + ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < k), q r ≤ quantProd q k := by
  rw [quantProd_def]
  refine Finset.induction_on (Finset.univ.filter (fun r : Fin N ↦ r.val < k))
    (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.prod_insert ha]
  have hs_nn : 0 ≤ ∑ r ∈ s, q r := Finset.sum_nonneg fun r _ ↦ hq r
  have ha_nn : 0 ≤ q a := hq a
  nlinarith

/-- **Remark 9 (lower-layer prefix amplification)**: for any layer `m : Fin N`, every higher
layer's prefix product `quantProd q n.val` (`m < n`) factors linearly through `(1 + q m)`. -/
theorem lower_layer_quant_amplification (q : Fin N → ℝ) (m n : Fin N) (hmn : m < n) :
    quantProd q n.val =
      (1 + q m) * ∏ r ∈ (Finset.univ.filter (fun r : Fin N ↦ r.val < n.val)).erase m,
        (1 + q r) := by
  have hm_mem : m ∈ Finset.univ.filter (fun r : Fin N ↦ r.val < n.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmn⟩
  rw [quantProd_def, ← Finset.mul_prod_erase _ (fun r ↦ 1 + q r) hm_mem]

end RemarksAndBridge

/-! ### Joint `N = 2` Non-Vacuity Theorem for Repaired Theorem 1 -/

section JointNonVacuity

private def nvHierarchy : Hierarchy.{0} 2 :=
  uniformBranchingHierarchy ![2, 2] fun i ↦ by fin_cases i <;> decide

private def nvTau : Fin 2 → ℕ := ![2, 2]

private def nvQ : Fin 2 → ℝ := ![1, 1]

private noncomputable def nvLocalGrad {α : Type} (_ : α) (w : EuclideanSpace ℝ (Fin 2))
    (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  w + (if b then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single 0 1

private theorem nvLocalGrad_stronglyMeasurable {α : Type} (i : α) :
    StronglyMeasurable (Function.uncurry (nvLocalGrad i)) := by
  change StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
    p.1 + (if p.2 then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single 0 1)
  have h1 : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ p.1) :=
    continuous_fst.stronglyMeasurable
  have h2 : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦
      (if p.2 then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have hb : StronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ)) :=
      StronglyMeasurable.of_discrete
    exact (hb.comp_measurable measurable_snd).smul stronglyMeasurable_const
  exact h1.add h2

private theorem nvLocalGrad_memLp {α : Type} (i : α) (w : EuclideanSpace ℝ (Fin 2)) :
    MemLp (nvLocalGrad i w) 2 Optimization.fairCoinMeasure := by
  refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (‖w‖ + 1)
    (ae_of_all _ fun b ↦ ?_)
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hsign : ‖(if b then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ =
      1 := by
    cases b <;> simp [hsingle]
  calc
    ‖nvLocalGrad i w b‖
      ≤ ‖w‖ + ‖(if b then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
        norm_add_le _ _
    _ = ‖w‖ + 1 := by rw [hsign]

private theorem nvLocalGrad_unbiased {α : Type} (i : α) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ b, nvLocalGrad i w b ∂Optimization.fairCoinMeasure = id w := by
  rw [Optimization.integral_fairCoinMeasure]
  simp only [nvLocalGrad, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, id_eq]
  ext k; simp; ring

private theorem nvLocalGrad_var {α : Type} (i : α) (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ b, ‖nvLocalGrad i w b - id w‖ ^ 2 ∂Optimization.fairCoinMeasure ≤ (1 : ℝ) ^ 2 := by
  rw [Optimization.integral_fairCoinMeasure]
  have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hT : ‖nvLocalGrad i w true - id w‖ ^ 2 = 1 := by
    simp [nvLocalGrad, hsingle]
  have hF : ‖nvLocalGrad i w false - id w‖ ^ 2 = 1 := by
    simp [nvLocalGrad, hsingle]
  rw [hT, hF]
  norm_num

private theorem nvHierarchy_totalDevices : nvHierarchy.totalDevices = 4 := by
  have h := uniformBranchingHierarchy_totalDevices ![2, 2]
    (fun i ↦ by fin_cases i <;> decide)
  change nvHierarchy.totalDevices = ∏ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i at h
  rw [h, Fin.prod_univ_two]; rfl

private theorem nvHierarchy_deviceCount_one (u : nvHierarchy.Node 1) :
    nvHierarchy.deviceCount u = 2 := by
  have h := uniformBranchingHierarchy_deviceCount ![2, 2]
    (fun i ↦ by fin_cases i <;> decide) (k := 1) u
  change nvHierarchy.deviceCount u =
    ∏ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m.val < 1), (![2, 2] : Fin 2 → ℕ) m at h
  have hfilt : Finset.univ.filter (fun m : Fin 2 ↦ m.val < 1) = {0} := by
    ext m; fin_cases m <;> decide
  rw [h, hfilt, Finset.prod_singleton]; rfl

private theorem nv_repairedStepSizeCondition :
    repairedStepSizeCondition nvHierarchy nvQ nvTau 1 (1 / 10000) (by decide : 0 < 2) := by
  have htot : totalLocalSteps nvTau = 4 := by
    rw [totalLocalSteps_def, Fin.prod_univ_two]; rfl
  have hpre0 : prefixSteps nvTau 0 = 1 := prefixSteps_zero nvTau
  have hpre1 : prefixSteps nvTau 1 = 2 := by
    change prefixSteps nvTau ((0 : Fin 2).val + 1) = 2
    rw [prefixSteps_succ nvTau 0, Fin.val_zero, prefixSteps_zero, one_mul]; rfl
  have hrv0_le : ∀ (i : nvHierarchy.Node 0) (m : ℕ), m ≤ 2 →
      repairedVarCoeff nvHierarchy nvQ nvTau 0 (by decide : 0 < 2) i m ≤ 10 := by
    intro i m hm
    rw [repairedVarCoeff_zero, nvHierarchy.deviceCount_zero, Nat.cast_one, meanGradCoeff_zero]
    split_ifs
    · norm_num
    · have hm' : (m : ℝ) ≤ 2 := Nat.cast_le.mpr hm
      norm_num; linarith
  have hrv1_le : ∀ (u : nvHierarchy.Node 1) (m : ℕ), m ≤ 2 →
      repairedVarCoeff nvHierarchy nvQ nvTau 1 (by decide : 1 < 2) u m ≤ 100 := by
    intro u m hm
    rw [repairedVarCoeff_succ]
    have hsup : (nvHierarchy.children ⟨0, by decide⟩ u).sup'
        (nvHierarchy.children_nonempty ⟨0, by decide⟩ u)
        (fun v ↦ (nvHierarchy.deviceCount v : ℝ) * nvQ ⟨0, by decide⟩ *
            meanGradCoeff nvTau 0 (nvTau ⟨0, by decide⟩) +
          (1 + nvQ ⟨0, by decide⟩) *
            repairedVarCoeff nvHierarchy nvQ nvTau 0 (by decide) v (nvTau ⟨0, by decide⟩)) ≤
        22 := by
      refine Finset.sup'_le _ _ fun v _ ↦ ?_
      have hv := hrv0_le v 2 le_rfl
      have hnvQ0 : nvQ ⟨0, by decide⟩ = 1 := rfl
      have hnvT0 : nvTau ⟨0, by decide⟩ = 2 := rfl
      rw [nvHierarchy.deviceCount_zero, Nat.cast_one, hnvQ0, hnvT0, meanGradCoeff_zero]
      norm_num at hv ⊢
    have hu : (nvHierarchy.deviceCount u : ℝ) = 2 := by
      rw [nvHierarchy_deviceCount_one u]; norm_num
    have hmg : meanGradCoeff nvTau (0 + 1) m ≤ 4 := by
      change meanGradCoeff nvTau 1 m ≤ 4
      rw [meanGradCoeff_def, hpre1]
      have hm' : (m : ℝ) ≤ 2 := Nat.cast_le.mpr hm
      norm_num; linarith
    split_ifs <;> nlinarith [hu, hmg, hsup]
  have hcloud_le : repairedCloudVarCoeff nvHierarchy nvQ nvTau (by decide : 0 < 2) ≤ 210 := by
    rw [repairedCloudVarCoeff_def]
    refine Finset.sup'_le _ _ fun u _ ↦ ?_
    have hu : (nvHierarchy.deviceCount u : ℝ) = 2 := by
      rw [nvHierarchy_deviceCount_one u]; norm_num
    have hrv := hrv1_le u 2 le_rfl
    have hnvQ1 : nvQ 1 = 1 := rfl
    have hnvT1 : nvTau 1 = 2 := rfl
    have hmg : meanGradCoeff nvTau 1 2 = 4 := by
      rw [meanGradCoeff_def, hpre1]; norm_num
    change (nvHierarchy.deviceCount u : ℝ) * nvQ 1 * meanGradCoeff nvTau 1 (nvTau 1) +
        (1 + nvQ 1) * repairedVarCoeff nvHierarchy nvQ nvTau 1 (by decide) u (nvTau 1) ≤ 210
    rw [hu, hnvQ1, hnvT1, hmg]; linarith
  have hdg0_le : ∀ i : nvHierarchy.Node 0,
      repairedDriftGradCoeff nvHierarchy nvQ nvTau 0 (by decide : 0 < 2) i (nvTau 0) ≤ 150 := by
    intro i
    let i' : nvHierarchy.Node ⟨0, by decide⟩ := i
    rw [repairedDriftGradCoeff_zero,
      show driftLocalGradCoeff nvHierarchy nvQ nvTau 0 (by decide) i (nvTau 0) =
        driftLocalGradCoeff nvHierarchy nvQ nvTau 0 (by decide) i' (nvTau 0) from rfl,
      driftLocalGradCoeff_def]
    have hnvT0 : nvTau 0 = 2 := rfl
    rw [hnvT0]; split_ifs
    · norm_num
    · rw [hpre0, Fin.sum_univ_two]
      have h0 := hrv0_le i 0 (by decide)
      have h1 := hrv0_le i 1 (by decide)
      simp only [Fin.val_zero, Fin.val_one, meanGradCoeff_zero, nvHierarchy.deviceCount_zero,
        Nat.cast_one, div_one, Nat.cast_zero]
      norm_num at h0 h1 ⊢
  have hdg1_le : ∀ u : nvHierarchy.Node 1,
      repairedDriftGradCoeff nvHierarchy nvQ nvTau 1 (by decide : 1 < 2) u (nvTau 1) ≤ 2500 := by
    intro u
    rw [repairedDriftGradCoeff_succ]
    have hsup : (nvHierarchy.children ⟨0, by decide⟩ u).sup'
        (nvHierarchy.children_nonempty ⟨0, by decide⟩ u)
        (fun v ↦ repairedDriftGradCoeff nvHierarchy nvQ nvTau 0 (by decide) v
          (nvTau ⟨0, by decide⟩)) ≤ 150 :=
      Finset.sup'_le _ _ fun v _ ↦ hdg0_le v
    have hloc : driftLocalGradCoeff nvHierarchy nvQ nvTau (0 + 1) (by decide) u (nvTau 1) ≤
        2350 := by
      change driftLocalGradCoeff nvHierarchy nvQ nvTau 1 (by decide) u (nvTau 1) ≤ 2350
      rw [driftLocalGradCoeff_def]
      have hnvT1 : nvTau 1 = 2 := rfl
      rw [hnvT1]; split_ifs
      · norm_num
      · rw [hpre1, Fin.sum_univ_two]
        have hu : (nvHierarchy.deviceCount u : ℝ) = 2 := by
          rw [nvHierarchy_deviceCount_one u]; norm_num
        have h0 := hrv1_le u 0 (by decide)
        have h1 := hrv1_le u 1 (by decide)
        have hm0 : meanGradCoeff nvTau 1 0 = 0 := by rw [meanGradCoeff_def]; simp
        have hm1 : meanGradCoeff nvTau 1 1 = 2 := by rw [meanGradCoeff_def, hpre1]; norm_num
        simp only [Fin.val_zero, Fin.val_one, hm0, hm1, hu]
        norm_num at h0 h1 ⊢; linarith
    linarith
  have hdr_le : repairedRoundDriftGradCoeff nvHierarchy nvQ nvTau (by decide : 0 < 2) ≤ 2500 := by
    rw [repairedRoundDriftGradCoeff_def]
    exact Finset.sup'_le _ _ fun u _ ↦ hdg1_le u
  rw [repairedStepSizeCondition_def, htot, nvHierarchy_totalDevices]
  constructor
  · norm_num
  · norm_num at hcloud_le hdr_le ⊢; linarith

/-- **Joint Non-Vacuity Theorem**: every hypothesis of `qmlhfl_convergence_repaired` holds
simultaneously on a concrete 2-layer, 4-device QMLHFL system (`N = 2`, `d = 2`, `τ = ![2, 2]`,
`q = ![1, 1]`, `F(w) = ‖w‖ ^ 2 / 2`, `rademacherCompressor`, `fairCoinMeasure`, `T = 2`,
`μ = 1 / 10000`), yielding a concrete finite non-degenerate convergence upper bound. -/
theorem exists_joint_qmlhfl_convergence_instance :
    ∃ (H : Hierarchy.{0} 2) (τ : Fin 2 → ℕ) (μ L σ FStar : ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : Fin 2 → ℝ)
      (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (Q : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w₀ : EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad L F gradF ∧
      (∀ i, StronglyMeasurable (Function.uncurry (g_loc i))) ∧
      (∀ i w, MemLp (g_loc i w) 2 Optimization.fairCoinMeasure) ∧
      (∀ i w, ∫ b, g_loc i w b ∂Optimization.fairCoinMeasure = gradF w) ∧
      (∀ i w, ∫ b, ‖g_loc i w b - gradF w‖ ^ 2 ∂Optimization.fairCoinMeasure ≤ σ ^ 2) ∧
      (∀ n, StronglyMeasurable (Function.uncurry (Q n))) ∧
      (∀ n, Optimization.IsUnbiasedCompressor (Q n) Optimization.fairCoinMeasure (q n)) ∧
      (∀ n, 0 ≤ q n) ∧
      repairedStepSizeCondition H q τ L μ (by decide : 0 < 2) ∧
      0 < μ ∧ (∀ n, 0 < τ n) ∧ (∀ w, FStar ≤ F w) ∧
      0 < ‖gradF w₀‖ ∧
      (1 / (2 : ℝ)) * ∑ t : Fin 2,
          ∫ ξ : LoopSample (RoundNoise H τ Bool (fun _ ↦ Bool) (by decide : 0 < 2)) 2,
            ‖gradF (qmlhflState H τ μ g_loc Q (by decide : 0 < 2) t.val t.isLt.le ξ w₀)‖ ^ 2
            ∂(loopSampleMeasure (roundNoiseMeasure H τ Optimization.fairCoinMeasure
              (fun _ ↦ Optimization.fairCoinMeasure) (by decide : 0 < 2)) 2) ≤
        2 * (F w₀ - FStar) / (μ * (2 : ℝ) * (totalLocalSteps τ : ℝ)) +
          2 * (1 + 2 * (2 : ℝ)) * L ^ 2 * μ ^ 2 * rateErrorBracket H q τ * σ ^ 2 +
          L * μ * (σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q 2 *
            noiseFactor 2 τ 1 (by decide : 1 < 2) (τ 1) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
  let Q : Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ Optimization.rademacherCompressor
  let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hF : TauCeti.HasLipschitzGrad 1 F id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hQ_meas : ∀ n : Fin 2, StronglyMeasurable (Function.uncurry (Q n)) := fun _ ↦
    Optimization.stronglyMeasurable_uncurry_rademacherCompressor
  have hQ_comp : ∀ n : Fin 2,
      Optimization.IsUnbiasedCompressor (Q n) Optimization.fairCoinMeasure (nvQ n) := fun n ↦ by
    fin_cases n <;> exact Optimization.isUnbiasedCompressor_rademacherCompressor
  have hq : ∀ n : Fin 2, 0 ≤ nvQ n := fun n ↦ by fin_cases n <;> norm_num [nvQ]
  have hτ : ∀ n : Fin 2, 0 < nvTau n := fun n ↦ by fin_cases n <;> decide
  have hFStar : ∀ w : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ F w := fun w ↦ by
    dsimp only [F]; positivity
  have hw₀ : 0 < ‖id w₀‖ := by
    simp [w₀, PiLp.norm_single]
  have hconv := qmlhfl_convergence_repaired nvHierarchy nvTau (1 / 10000) nvLocalGrad Q
    Optimization.fairCoinMeasure (fun _ ↦ Optimization.fairCoinMeasure) hF
    nvLocalGrad_stronglyMeasurable nvLocalGrad_memLp nvLocalGrad_var hQ_meas hQ_comp
    nvLocalGrad_unbiased hq (by decide : 0 < 2) nv_repairedStepSizeCondition (by norm_num) hτ
    (by decide : 0 < 2) hFStar w₀
  exact ⟨nvHierarchy, nvTau, 1 / 10000, 1, 1, 0, F, id, nvQ, nvLocalGrad, Q, w₀,
    hF, nvLocalGrad_stronglyMeasurable, nvLocalGrad_memLp, nvLocalGrad_unbiased, nvLocalGrad_var,
    hQ_meas, hQ_comp, hq, nv_repairedStepSizeCondition, by norm_num, hτ, hFStar, hw₀, hconv⟩

end JointNonVacuity

end Papers.arxiv_2505_08145
