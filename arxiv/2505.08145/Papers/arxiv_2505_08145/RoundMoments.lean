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

public import Papers.arxiv_2505_08145.MomentBounds

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Round Conditional Moment Bounds and Trajectory Integrability

This module derives the combined second-moment bound for partial block steps, the exact global
communication-round conditional expectation and second-moment upper bound for `qmlhflRound`,
`L^2` closure for multi-round trajectories `qmlhflState`, and Bochner integrability of `L`-smooth
losses on `L^2` iterates for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.integral_prod_norm_blockStep_sub_sq_le`: combined conditional
  second-moment upper bound for `blockStep` summing mean and fluctuation bounds.
* `Papers.arxiv_2505_08145.integral_prod_inner_qmlhflRound_sub_eq`,
  `integral_prod_norm_qmlhflRound_sub_sq_le`: exact global-round conditional inner-product
  expectation and second-moment upper bound for `qmlhflRound`.
* `Papers.arxiv_2505_08145.memLp_runLoopSteps_qmlhflRound`, `memLp_qmlhflState`,
  `integrable_comp_of_hasLipschitzGrad`: `L^2` closure along `qmlhflState` and `L`-smooth loss
  integrability.

## Source correspondence

* Appendix A (`Proof of Theorem 1`):
  `integral_prod_inner_qmlhflRound_sub_eq`, `integral_prod_norm_qmlhflRound_sub_sq_le`.

## Formalization notes

* Uses `repairedCloudVarCoeff` and `noiseFactor` in `integral_prod_norm_qmlhflRound_sub_sq_le`,
  replacing the extraneous `|C_{n-1}|` factor in Theorem 1 (`QMLHFL_Revised2.tex:458–471`) and
  the invalid direct variance splitting in Appendix A Steps `(a)`–`(c)`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Combined Block Increments, Global-Round Moments, and Trajectory Closure -/

section RoundMoments

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

section RoundAssumptions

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

/-- Combined conditional second-moment bound on `‖blockStep ... - x‖^2` at any layer `k < N` and
partial step count `m ≤ τ k`. -/
theorem integral_prod_norm_blockStep_sub_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1‖ ^ 2
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q k *
          noiseFactor N τ k hk m * meanGradCoeff τ k m +
        (meanGradCoeff τ k m / (H.deviceCount u : ℝ) +
          repairedVarCoeff H q τ k hk u m / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
            blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  let ν := blockNoiseMeasure H τ μ_g μ_q k hk
  have hsplit := integral_prod_norm_blockStep_sub_sq_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
    hg_var hQ_meas hQ_comp k hk u m hm hx
  have hmean_mem := memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp k hk u m hm hx
  have hint1 : Integrable (fun ω₀ ↦
      ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x ω₀)‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hmean_mem.aestronglyMeasurable).mp hmean_mem
  have hint2 : Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
      blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)) (P₀.prod ν) :=
    integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k hk u m hm hx
  let c := (meanGradCoeff τ k m / (H.deviceCount u : ℝ)) * μ ^ 2
  have hmono := integral_mono hint1 (hint2.integral_prod_left.const_mul c) fun ω₀ ↦
    norm_meanBlock_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hg_unbiased k hk u m hm (x ω₀)
  rw [integral_const_mul, ← integral_prod _ hint2] at hmono
  have hfst : ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2 ∂(P₀.prod ν) =
      ∫ ω₀, ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x ω₀)‖ ^ 2 ∂P₀ := by
    rw [integral_fun_fst (fun ω₀ ↦ ‖meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x ω₀)‖ ^ 2),
      probReal_univ, one_smul]
  have hvar := integral_prod_norm_blockStep_sub_mean_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas
    hg_mem hg_var hQ_meas hQ_comp hg_unbiased hq k hk u m hm hx
  let I := ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
      blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1) ∂(P₀.prod ν)
  have hcomb : c * I + (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
        repairedVarCoeff H q τ k hk u m * I =
      (meanGradCoeff τ k m / (H.deviceCount u : ℝ) +
        repairedVarCoeff H q τ k hk u m / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 * I := by
    dsimp only [c]; ring
  dsimp only [ν, I] at hsplit hmono hfst hint2 hcomb
  linarith [hsplit, hmono, hfst, hvar, hcomb]

/-- Exact global-round conditional inner-product identity for `qmlhflRound`. -/
theorem integral_prod_inner_qmlhflRound_sub_eq
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hN : 0 < N)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {x z : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) (hz : MemLp z 2 P₀) :
    ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
        ⟪z p.1, qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1⟫_ℝ
      ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) =
      -(μ / (H.totalDevices : ℝ)) * ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
        ⟪z p.1, roundGradVec H τ μ g_loc Q gradF hN p.2 (x p.1)⟫_ℝ
        ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hagg_mem : MemLp (fun q_s : Ω₀ × StepNoise H τ R_g R_q kTop ↦
      aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) 2
      (P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) :=
    (memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop
      (topCloud H hN) hx).sub (hx.comp_fst _)
  have hdr_mem := memLp_driftAgg_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp kTop (topCloud H hN) hx
  have hmp_r := (MeasurePreserving.id P₀).prod (measurePreserving_roundNoiseEquiv H τ μ_g μ_q hN)
  have hstep1 :
      ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          ⟪z p.1, qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1⟫_ℝ
        ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) =
      ∫ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
          ⟪z q_s.1, aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1⟫_ℝ
        ∂(P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) :=
    mp_integral_comp_eq hmp_r
      (integrable_inner_two (hz.comp_fst _) hagg_mem).aestronglyMeasurable
      fun p ↦ by rw [qmlhflRound_apply]; rfl
  have horth := horth_aggStep H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop
    (topCloud H hN) P₀ hz hx
  have hsub_in : ∀ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
      ⟪z q_s.1, (aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
        driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)⟫_ℝ =
      ⟪z q_s.1, aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1⟫_ℝ -
        ⟪z q_s.1, driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)⟫_ℝ :=
    fun _ ↦ inner_sub_right _ _ _
  simp_rw [hsub_in] at horth
  rw [integral_sub (integrable_inner_two (hz.comp_fst _) hagg_mem)
    (integrable_inner_two (hz.comp_fst _) (hdr_mem.comp_fst _)),
    integral_fun_fst (fun ω₀ ↦ ⟪z ω₀, driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN)
      (x ω₀)⟫_ℝ), probReal_univ, one_smul] at horth
  have hstep2 :
      ∫ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
          ⟪z q_s.1, aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1⟫_ℝ
        ∂(P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) =
      ∫ ω₀, ⟪z ω₀, driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x ω₀)⟫_ℝ ∂P₀ := by
    linarith
  have hda : ∀ ω₀, ⟪z ω₀, driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x ω₀)⟫_ℝ =
      ∑ u ∈ H.children kTop (topCloud H hN),
        ((H.deviceCount u : ℝ) / (H.totalDevices : ℝ)) *
          ⟪z ω₀, meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u (τ kTop) le_rfl (x ω₀)⟫_ℝ :=
    fun ω₀ ↦ by
      rw [driftAgg_def, deviceCount_topCloud, inner_sum]
      exact Finset.sum_congr rfl fun u _ ↦ inner_smul_right _ _ _
  simp_rw [hda] at hstep2
  rw [integral_finsetSum (H.children kTop (topCloud H hN)) fun u _ ↦
    (integrable_inner_two hz (memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
      hQ_meas hQ_comp kTop.val kTop.isLt u (τ kTop) le_rfl hx)).const_mul _] at hstep2
  have hrhs_term : ∀ u ∈ H.children kTop (topCloud H hN),
      ∫ ω₀, ((H.deviceCount u : ℝ) / (H.totalDevices : ℝ)) *
          ⟪z ω₀, meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u (τ kTop) le_rfl (x ω₀)⟫_ℝ
        ∂P₀ =
      -(μ / (H.totalDevices : ℝ)) * ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
        ⟪z p.1, blockGradVec H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
          ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u)
          (x p.1)⟫_ℝ ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
    intro u _
    let ν_top := blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt
    have hmb_int : ∫ ω₀, ⟪z ω₀, meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u (τ kTop) le_rfl
          (x ω₀)⟫_ℝ ∂P₀ =
        -(μ / (H.deviceCount u : ℝ)) * ∫ q_b : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
          ⟪z q_b.1, blockGradVec H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl q_b.2
            (x q_b.1)⟫_ℝ ∂(P₀.prod ν_top) := by
      have hsub_m : MemLp (fun q_b : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt ↦
          blockStep H τ μ g_loc Q kTop.val kTop.isLt u (τ kTop) le_rfl q_b.2 (x q_b.1) -
            x q_b.1) 2 (P₀.prod ν_top) :=
        (memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
          kTop.val kTop.isLt u (τ kTop) le_rfl hx).sub (hx.comp_fst _)
      have hz_o := integral_prod_inner_sub_cond_mean_eq_zero hsub_m hz
      have hsub_in : ∀ q_b : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
          ⟪z q_b.1, (blockStep H τ μ g_loc Q kTop.val kTop.isLt u (τ kTop) le_rfl q_b.2 (x q_b.1) -
            x q_b.1) - meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u (τ kTop) le_rfl
              (x q_b.1)⟫_ℝ =
          ⟪z q_b.1, blockStep H τ μ g_loc Q kTop.val kTop.isLt u (τ kTop) le_rfl q_b.2 (x q_b.1) -
            x q_b.1⟫_ℝ -
          ⟪z q_b.1, meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u (τ kTop) le_rfl
            (x q_b.1)⟫_ℝ := fun _ ↦ inner_sub_right _ _ _
      dsimp only [ν_top] at hz_o
      simp_rw [← meanBlock_def, hsub_in] at hz_o
      rw [integral_sub (integrable_inner_two (hz.comp_fst _) hsub_m) (integrable_inner_two
        (hz.comp_fst _) ((memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
          hQ_meas hQ_comp kTop.val kTop.isLt u (τ kTop) le_rfl hx).comp_fst _)),
        integral_fun_fst (fun ω₀ ↦ ⟪z ω₀, meanBlock H τ μ g_loc Q μ_g μ_q kTop.val kTop.isLt u
          (τ kTop) le_rfl (x ω₀)⟫_ℝ), probReal_univ, one_smul] at hz_o
      have hb := integral_prod_inner_blockStep_sub_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
        hg_var hQ_meas hQ_comp hg_unbiased kTop.val kTop.isLt u (τ kTop) le_rfl hx hz
      linarith
    have hpull := mp_integral_comp (mp_prod_round_child H τ P₀ μ_g μ_q hN u)
      (integrable_inner_two (hz.comp_fst _) (memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem
        hg_var hQ_meas hQ_comp kTop.val kTop.isLt u (τ kTop) le_rfl hx)).aestronglyMeasurable
    rw [integral_const_mul, hmb_int, ← hpull]
    have hu_ne := H.cast_deviceCount_ne_zero u
    dsimp only [kTop]
    field_simp [hu_ne]
  have hint_u : ∀ u ∈ H.children kTop (topCloud H hN),
      Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
        ⟪z p.1, blockGradVec H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
          ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u)
          (x p.1)⟫_ℝ) (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := fun u _ ↦
    integrable_inner_two (hz.comp_fst _) ((memLp_blockGradVec H τ μ g_loc Q hF hg_meas hg_mem
      hg_var hQ_meas hQ_comp kTop.val kTop.isLt u (τ kTop) le_rfl hx).comp_measurePreserving
        (mp_prod_round_child H τ P₀ μ_g μ_q hN u))
  rw [hstep1, hstep2, Finset.sum_congr rfl hrhs_term, ← Finset.mul_sum,
    ← integral_finsetSum (H.children kTop (topCloud H hN)) hint_u]
  simp_rw [← inner_sum]
  dsimp only [kTop]
  simp_rw [← roundGradVec_def]

/-- Exact one-round second-moment upper bound for `qmlhflRound` under Assumptions 1–3. -/
theorem integral_prod_norm_qmlhflRound_sub_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) (hN : 0 < N)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
        ‖qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1‖ ^ 2
      ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) ≤
      (μ ^ 2 * σ ^ 2 / (H.totalDevices : ℝ)) * quantProd q N *
          noiseFactor N τ (N - 1) (Nat.sub_lt hN zero_lt_one)
            (τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) *
          (totalLocalSteps τ : ℝ) +
        ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ) +
          (μ ^ 2 / (H.totalDevices : ℝ) ^ 2) * repairedCloudVarCoeff H q τ hN) *
          ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
            roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)
            ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hagg_mem : MemLp (fun q_s : Ω₀ × StepNoise H τ R_g R_q kTop ↦
      aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) 2
      (P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) :=
    (memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop
      (topCloud H hN) hx).sub (hx.comp_fst _)
  have hdr_mem := memLp_driftAgg_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp kTop (topCloud H hN) hx
  have hdiff_mem : MemLp (fun q_s : Ω₀ × StepNoise H τ R_g R_q kTop ↦
      (aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
        driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)) 2
      (P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) :=
    hagg_mem.sub (hdr_mem.comp_fst _)
  have hmp_r := (MeasurePreserving.id P₀).prod (measurePreserving_roundNoiseEquiv H τ μ_g μ_q hN)
  have heq_step :
      ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          ‖qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1‖ ^ 2
        ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) =
      ∫ ω₀, ‖driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x ω₀)‖ ^ 2 ∂P₀ +
        ∫ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
          ‖(aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
            driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)‖ ^ 2
          ∂(P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) := by
    have h1 : ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          ‖qmlhflRound H τ μ g_loc Q hN p.2 (x p.1) - x p.1‖ ^ 2
          ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) =
        ∫ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
          ‖aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1‖ ^ 2
          ∂(P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) :=
      mp_integral_comp_eq hmp_r (hagg_mem.aestronglyMeasurable.norm.pow 2) fun p ↦ by
        rw [qmlhflRound_apply]; rfl
    have hint1 := (memLp_two_iff_integrable_sq_norm (hdr_mem.comp_fst _).aestronglyMeasurable).mp
      (hdr_mem.comp_fst (stepNoiseMeasure H τ μ_g μ_q kTop))
    have hint2 := (integrable_inner_two (hdr_mem.comp_fst
      (stepNoiseMeasure H τ μ_g μ_q kTop)) hdiff_mem).const_mul 2
    have hint3 := (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
    have hexp : ∀ q_s : Ω₀ × StepNoise H τ R_g R_q kTop,
        ‖aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1‖ ^ 2 =
          ‖driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)‖ ^ 2 +
            2 * ⟪driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1),
              (aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
                driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)⟫_ℝ +
            ‖(aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
              driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)‖ ^ 2 :=
      fun q_s ↦ by
        have hsum : aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1 =
            driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1) +
              ((aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
                driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)) := by abel
        conv_lhs => rw [hsum, norm_add_sq_real]
    have h12 : Integrable (fun q_s : Ω₀ × StepNoise H τ R_g R_q kTop ↦
        ‖driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)‖ ^ 2 +
          2 * ⟪driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1),
            (aggStep H τ μ g_loc Q kTop (topCloud H hN) q_s.2 (x q_s.1) - x q_s.1) -
              driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x q_s.1)⟫_ℝ)
        (P₀.prod (stepNoiseMeasure H τ μ_g μ_q kTop)) := hint1.add hint2
    rw [h1]; simp_rw [hexp]
    rw [integral_add h12 hint3, integral_add hint1 hint2,
      integral_const_mul, horth_aggStep H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp kTop (topCloud H hN) P₀ hdr_mem hx, mul_zero, add_zero,
      integral_fun_fst (fun ω₀ ↦ ‖driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN)
        (x ω₀)‖ ^ 2), probReal_univ, one_smul]
  have hgs_round_eq :
      (∑ u ∈ H.children kTop (topCloud H hN),
          ∫ r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt,
            blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt))) =
        ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
          roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)
          ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
    have hint_u : ∀ u ∈ H.children kTop (topCloud H hN),
        Integrable (fun p : Ω₀ × RoundNoise H τ R_g R_q hN ↦
          blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl
            ((stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN p.2)).1 u)
            (x p.1)) (P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := fun u _ ↦
      (mp_prod_round_child H τ P₀ μ_g μ_q hN u).integrable_comp_of_integrable
        (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
          kTop.isLt u (τ kTop) le_rfl hx)
    simp_rw [roundGradSq_def]
    rw [integral_finsetSum (H.children kTop (topCloud H hN)) hint_u]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hint_r := integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      kTop.val kTop.isLt u (τ kTop) le_rfl hx
    exact (mp_integral_comp (mp_prod_round_child H τ P₀ μ_g μ_q hN u)
      hint_r.aestronglyMeasurable).symm
  have htot : prefixSteps τ (kTop.val + 1) = totalLocalSteps τ := by
    change prefixSteps τ (N - 1 + 1) = totalLocalSteps τ
    rw [Nat.sub_add_cancel hN, prefixSteps_ge τ le_rfl]
  have hdr_bound :
      ∫ ω₀, ‖driftAgg H τ μ g_loc Q μ_g μ_q kTop (topCloud H hN) (x ω₀)‖ ^ 2 ∂P₀ ≤
        ((totalLocalSteps τ : ℝ) * μ ^ 2 / (H.totalDevices : ℝ)) *
          ∫ p : Ω₀ × RoundNoise H τ R_g R_q hN,
            roundGradSq H τ μ g_loc Q gradF hN p.2 (x p.1)
            ∂(P₀.prod (roundNoiseMeasure H τ μ_g μ_q hN)) := by
    have hint_d := (memLp_two_iff_integrable_sq_norm hdr_mem.aestronglyMeasurable).mp hdr_mem
    have hint_r : ∀ u ∈ H.children kTop (topCloud H hN),
        Integrable (fun r : Ω₀ × BlockNoise H τ R_g R_q kTop.val kTop.isLt ↦
          blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1))
          (P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) := fun u _ ↦
      integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp kTop.val
        kTop.isLt u (τ kTop) le_rfl hx
    let c := ((prefixSteps τ (kTop.val + 1) : ℝ) / (H.deviceCount (topCloud H hN) : ℝ)) * μ ^ 2
    have hint_rhs : Integrable (fun ω₀ ↦ c * ∑ u ∈ H.children kTop (topCloud H hN),
        ∫ ω, blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl ω (x ω₀)
          ∂(blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) P₀ :=
      (integrable_finsetSum (H.children kTop (topCloud H hN)) fun u hu ↦
        (hint_r u hu).integral_prod_left).const_mul c
    have hpt := integral_mono hint_d hint_rhs fun ω₀ ↦
      norm_driftAgg_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        hg_unbiased kTop (topCloud H hN) (x ω₀)
    rw [integral_const_mul, integral_finsetSum (H.children kTop (topCloud H hN)) fun u hu ↦
      (hint_r u hu).integral_prod_left] at hpt
    refine hpt.trans_eq ?_
    have hsum_eq : (∑ u ∈ H.children kTop (topCloud H hN),
        ∫ ω₀, ∫ ω, blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl ω (x ω₀)
          ∂(blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt) ∂P₀) =
        ∑ u ∈ H.children kTop (topCloud H hN),
          ∫ r, blockGradSq H τ μ g_loc Q gradF kTop.val kTop.isLt u (τ kTop) le_rfl r.2 (x r.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q kTop.val kTop.isLt)) :=
      Finset.sum_congr rfl fun u hu ↦ (integral_prod _ (hint_r u hu)).symm
    rw [hsum_eq, hgs_round_eq]; dsimp only [c]
    rw [htot, deviceCount_topCloud]; ring
  have hagg_bound := integral_prod_aggStep_sub_driftAgg_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas
    hg_mem hg_var hQ_meas hQ_comp hg_unbiased hq kTop (topCloud H hN) P₀ hx fun u _ ↦ by
      simpa only [blockStep_top] using
        integral_prod_norm_blockStep_sub_mean_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
          hQ_meas hQ_comp hg_unbiased hq kTop.val kTop.isLt u (τ kTop) le_rfl hx
  have htop_eq : kTop.val + 1 = N := Nat.sub_add_cancel hN
  rw [hgs_round_eq, htot, deviceCount_topCloud, htop_eq, ← repairedCloudVarCoeff_def] at hagg_bound
  linarith [heq_step, hdr_bound, hagg_bound]

/-- `L^2` closure for `runLoopSteps (qmlhflRound ...) t` on `LoopSample (RoundNoise ...) t`. -/
theorem memLp_runLoopSteps_qmlhflRound (hN : 0 < N) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ,
      MemLp (fun ξ : LoopSample (RoundNoise H τ R_g R_q hN) t ↦
          runLoopSteps (qmlhflRound H τ μ g_loc Q hN) t ξ w₀) 2
        (loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) t)
  | 0 => memLp_const w₀
  | t + 1 => by
    let ν := roundNoiseMeasure H τ μ_g μ_q hN
    have hprev := memLp_runLoopSteps_qmlhflRound hN w₀ t
    have hmp := measurePreserving_loopSamplePrefix_prod_stepAt ν (Nat.lt_succ_self t)
    have hround := (memLp_qmlhflRound H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp hN
      hprev).comp_measurePreserving hmp
    refine hround.ae_eq (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Function.comp_def]
    have heq := loopIntermediate_succ (qmlhflRound H τ μ g_loc Q hN) (Nat.lt_succ_self t) ξ w₀
    rw [loopIntermediate_top, loopIntermediate_def] at heq
    exact heq.symm

/-- `L^2` closure for `qmlhflState ... t ht ξ w₀` along the `T`-round product measure. -/
theorem memLp_qmlhflState (hN : 0 < N) {T t : ℕ} (ht : t ≤ T)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ξ : LoopSample (RoundNoise H τ R_g R_q hN) T ↦
        qmlhflState H τ μ g_loc Q hN t ht ξ w₀) 2
      (loopSampleMeasure (roundNoiseMeasure H τ μ_g μ_q hN) T) :=
  ((memLp_runLoopSteps_qmlhflRound H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
    hQ_comp hN w₀ t).comp_measurePreserving (measurePreserving_loopSamplePrefix
      (roundNoiseMeasure H τ μ_g μ_q hN) ht)).ae_eq
        (ae_of_all _ fun ξ ↦ by
          dsimp only [Function.comp_def]; rw [qmlhflState_def, loopIntermediate_def])

omit [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] hF hg_meas hg_mem hg_var
  hQ_meas hQ_comp in
/-- Bochner integrability of `F ∘ x` whenever `F` has `L`-Lipschitz gradient and `x ∈ L^2(P₀)`. -/
theorem integrable_comp_of_hasLipschitzGrad {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L F gradF) {x : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hx : MemLp x 2 P₀) : Integrable (fun ω ↦ F (x ω)) P₀ := by
  have hae := hF.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ |F 0| + ‖gradF 0‖ * ‖x ω‖ + L / 2 * ‖x ω‖ ^ 2) P₀ :=
    ((integrable_const |F 0|).add ((hx.integrable one_le_two).norm.const_mul ‖gradF 0‖)).add
      (((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx).const_mul (L / 2))
  refine h1.mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hs := hF.abs_sub_sub_inner_le 0 (x ω)
  rw [sub_zero] at hs
  have hcs : |⟪gradF 0, x ω⟫_ℝ| ≤ ‖gradF 0‖ * ‖x ω‖ := abs_real_inner_le_norm (gradF 0) (x ω)
  have htri : |F (x ω)| ≤ |F (x ω) - F 0 - ⟪gradF 0, x ω⟫_ℝ| + |F 0| + |⟪gradF 0, x ω⟫_ℝ| := by
    calc |F (x ω)|
        = |(F (x ω) - F 0 - ⟪gradF 0, x ω⟫_ℝ) + F 0 + ⟪gradF 0, x ω⟫_ℝ| := by congr 1; ring
      _ ≤ |(F (x ω) - F 0 - ⟪gradF 0, x ω⟫_ℝ) + F 0| + |⟪gradF 0, x ω⟫_ℝ| := abs_add_le _ _
      _ ≤ |F (x ω) - F 0 - ⟪gradF 0, x ω⟫_ℝ| + |F 0| + |⟪gradF 0, x ω⟫_ℝ| := by
          linarith [abs_add_le (F (x ω) - F 0 - ⟪gradF 0, x ω⟫_ℝ) (F 0)]
  linarith

end RoundAssumptions

end

end RoundMoments

end Papers.arxiv_2505_08145
