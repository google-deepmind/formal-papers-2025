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

public import Papers.arxiv_2505_08145.BlockMoments

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Layer Conditional Variance Bounds for QMLHFL

This module establishes the single-step quantized aggregation variance bound and the inductive
multi-layer conditional variance bound for `blockStep` across all layers `k < N` for
`arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.integral_prod_aggStep_sub_driftAgg_sq_le`: one-step quantized
  aggregation conditional variance bound combining child block variances with unbiased compression.
* `Papers.arxiv_2505_08145.integral_prod_norm_blockStep_sub_mean_sq_le`: inductive multi-layer
  conditional variance bound via martingale-difference Young splitting and unbiased compression.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:946–982`):
  `integral_prod_aggStep_sub_driftAgg_sq_le`, `integral_prod_norm_blockStep_sub_mean_sq_le`.

## Formalization notes

* Replaces Appendix A Steps `(a)`–`(c)` with
  the exact inductive variance recursion `repairedVarCoeff` and Young-splitting martingale factors
  `noiseFactor`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Quantized Aggregation and Inductive Multi-Layer Conditional Variance Bounds -/

section MomentBounds

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

section MomentAssumptions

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

/-- One-step quantized aggregation conditional variance bound for `aggStep` at layer `k : Fin N`,
given child block variance bounds at layer `k`. -/
theorem integral_prod_aggStep_sub_driftAgg_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    (k : Fin N) (u : H.Node k.succ) {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
    [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)} (hy : MemLp y 2 P₁)
    (hchild : ∀ v ∈ H.children k u,
      ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
          ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
        ∂(P₁.prod (blockNoiseMeasure H τ μ_g μ_q k.val k.isLt)) ≤
        (μ ^ 2 * σ ^ 2 / (H.deviceCount v : ℝ)) * quantProd q k.val *
            noiseFactor N τ k.val k.isLt (τ k) * meanGradCoeff τ k.val (τ k) +
          (μ ^ 2 / (H.deviceCount v : ℝ) ^ 2) *
            repairedVarCoeff H q τ k.val k.isLt v (τ k) *
            ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
              blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
              ∂(P₁.prod (blockNoiseMeasure H τ μ_g μ_q k.val k.isLt))) :
    ∫ q_s : Ω₁ × StepNoise H τ R_g R_q k,
        ‖(aggStep H τ μ g_loc Q k u q_s.2 (y q_s.1) - y q_s.1) -
          driftAgg H τ μ g_loc Q μ_g μ_q k u (y q_s.1)‖ ^ 2
      ∂(P₁.prod (stepNoiseMeasure H τ μ_g μ_q k)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k.val + 1) *
          noiseFactor N τ k.val k.isLt (τ k) * (prefixSteps τ (k.val + 1) : ℝ) +
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((H.children k u).sup' (H.children_nonempty k u) fun v ↦
            (H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
              (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
          ∑ v ∈ H.children k u,
            ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
              blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
              ∂(P₁.prod (blockNoiseMeasure H τ μ_g μ_q k.val k.isLt)) := by
  let ν_b := blockNoiseMeasure H τ μ_g μ_q k.val k.isLt
  let P_c := Measure.pi fun _ : H.Node k.castSucc ↦ ν_b
  let P_q := Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k
  let wt : H.Node k.castSucc → ℝ := fun v ↦ (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)
  let Vv (v : H.Node k.castSucc)
      (q_c : Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) :=
    nodeBlock H τ μ g_loc Q k.val k.isLt v (q_c.2 v) (y q_c.1) - y q_c.1
  let f_v (v : H.Node k.castSucc) (r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt) :=
    nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1
  have hf_mem : ∀ v, MemLp (f_v v) 2 (P₁.prod ν_b) := fun v ↦
    (memLp_nodeBlock H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val k.isLt v hy).sub
      (hy.comp_fst _)
  have hVv : ∀ v ∈ H.children k u, MemLp (Vv v) 2 (P₁.prod P_c) := fun v _ ↦
    (hf_mem v).comp_measurePreserving (mp_prod_pi_eval P₁ (fun _ : H.Node k.castSucc ↦ ν_b) v)
  let cErr (q_c : Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) :=
    ∑ v ∈ H.children k u,
      wt v • (Vv v q_c - meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y q_c.1))
  have hcErr : MemLp cErr 2 (P₁.prod P_c) := memLp_finsetSum (H.children k u) fun v hv ↦
    ((hVv v hv).sub ((memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp k.val k.isLt v (τ k) le_rfl hy).comp_fst P_c)).const_smul (wt v)
  have hmem_lhs : MemLp (fun q_s : Ω₁ × StepNoise H τ R_g R_q k ↦
      (aggStep H τ μ g_loc Q k u q_s.2 (y q_s.1) - y q_s.1) -
        driftAgg H τ μ g_loc Q μ_g μ_q k u (y q_s.1)) 2
      (P₁.prod (stepNoiseMeasure H τ μ_g μ_q k)) :=
    ((memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k u hy).sub
      (hy.comp_fst _)).sub ((memLp_driftAgg_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
        hQ_meas hQ_comp k u hy).comp_fst _)
  have hmem_rhs : MemLp (fun p : (Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) ×
      (H.Node k.castSucc → R_q k) ↦
      cErr p.1 + ∑ v ∈ H.children k u, wt v • (Q k (p.2 v) (Vv v p.1) - Vv v p.1)) 2
      ((P₁.prod P_c).prod P_q) :=
    (hcErr.comp_fst P_q).add
      (IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub (hQ_comp k) (hQ_meas k) (H.children k u)
        wt hVv)
  have hmp := mp_prod_stepNoiseEquiv H τ P₁ μ_g μ_q k
  have heq_step :
      ∫ q_s : Ω₁ × StepNoise H τ R_g R_q k,
          ‖(aggStep H τ μ g_loc Q k u q_s.2 (y q_s.1) - y q_s.1) -
            driftAgg H τ μ g_loc Q μ_g μ_q k u (y q_s.1)‖ ^ 2
        ∂(P₁.prod (stepNoiseMeasure H τ μ_g μ_q k)) =
      ∫ p : (Ω₁ × (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt)) ×
          (H.Node k.castSucc → R_q k),
          ‖cErr p.1 + ∑ v ∈ H.children k u, wt v • (Q k (p.2 v) (Vv v p.1) - Vv v p.1)‖ ^ 2
        ∂((P₁.prod P_c).prod P_q) := by
    refine mp_integral_comp_eq hmp (hmem_rhs.aestronglyMeasurable.norm.pow 2) fun q_s ↦ ?_
    congr 2; rw [aggStep_apply, add_sub_cancel_left]
    dsimp only [cErr, Vv, wt]
    rw [driftAgg_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← smul_sub, ← smul_add]; congr 1; abel
  have hcomp_bound := IsUnbiasedCompressor.integral_prod_pi_norm_add_sum_smul_sub_sq_le
    (hQ_comp k) (hQ_meas k) (H.children k u) wt hcErr hVv
  have hce : ∀ q_c, cErr q_c = ∑ v ∈ H.children k u, wt v •
      (f_v v (q_c.1, q_c.2 v) - ∫ r, f_v v (q_c.1, r) ∂ν_b) := fun q_c ↦ by
    dsimp only [cErr, Vv, f_v, ν_b]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 2; rw [meanBlock_def]; simp_rw [blockStep_top]
  have hrh : ∀ v (r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt),
      f_v v r - ∫ ω, f_v v (r.1, ω) ∂ν_b =
        (nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
          meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1) := fun v r ↦ by
    dsimp only [f_v, ν_b]; rw [meanBlock_def]; simp_rw [blockStep_top]
  have hcErr_eq : ∫ q_c, ‖cErr q_c‖ ^ 2 ∂(P₁.prod P_c) =
      ∑ v ∈ H.children k u, wt v ^ 2 *
        ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
          ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
          ∂(P₁.prod ν_b) := by
    have h1 := integral_prod_pi_norm_sum_smul_sub_mean_sq_eq (H.children k u) wt (f := f_v)
      fun v _ ↦ hf_mem v
    simp_rw [← hce] at h1
    simp_rw [hrh] at h1
    exact h1
  have hVv_sq : ∀ v ∈ H.children k u,
      ∫ q_c, ‖Vv v q_c‖ ^ 2 ∂(P₁.prod P_c) =
        ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
          ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
          ∂(P₁.prod ν_b) +
        ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
          ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
          ∂(P₁.prod ν_b) := fun v _ ↦ by
    have h1 := mp_integral_comp (mp_prod_pi_eval P₁ (fun _ : H.Node k.castSucc ↦ ν_b) v)
      ((hf_mem v).aestronglyMeasurable.norm.pow 2)
    have h2 := integral_prod_norm_blockStep_sub_sq_eq H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
      hg_var hQ_meas hQ_comp k.val k.isLt v (τ k) le_rfl hy
    simp only [blockStep_top] at h2
    exact h1.trans h2
  have hq_nn : 0 ≤ q k := hq k
  have hcomb : ∫ q_c, ‖cErr q_c‖ ^ 2 ∂(P₁.prod P_c) +
        q k * ∑ v ∈ H.children k u, wt v ^ 2 * ∫ q_c, ‖Vv v q_c‖ ^ 2 ∂(P₁.prod P_c) =
      q k * ∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ ω₁, ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2 ∂P₁ +
        (1 + q k) * ∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
              meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
            ∂(P₁.prod ν_b) := by
    rw [hcErr_eq]
    have hsum_v : (∑ v ∈ H.children k u, wt v ^ 2 * ∫ q_c, ‖Vv v q_c‖ ^ 2 ∂(P₁.prod P_c)) =
        (∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ ω₁, ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2 ∂P₁) +
        (∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
              meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
            ∂(P₁.prod ν_b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hVv_sq v hv, integral_fun_fst
        (fun ω₁ ↦ ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2),
        probReal_univ, one_smul, mul_add]
    rw [hsum_v]; ring
  have hmean_bound : ∀ v ∈ H.children k u,
      wt v ^ 2 * ∫ ω₁, ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2
        ∂P₁ ≤
      (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
        ((H.deviceCount v : ℝ) * meanGradCoeff τ k.val (τ k)) *
        ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
          blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
          ∂(P₁.prod ν_b) := by
    intro v _
    have hm1 := memLp_meanBlock_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      k.val k.isLt v (τ k) le_rfl hy
    have hint1 : Integrable (fun ω₁ ↦
        ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2) P₁ :=
      (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1
    have hint2 : Integrable (fun r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt ↦
        blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)) (P₁.prod ν_b) :=
      integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k.val k.isLt v
        (τ k) le_rfl hy
    let c := (meanGradCoeff τ k.val (τ k) / (H.deviceCount v : ℝ)) * μ ^ 2
    have hmono := integral_mono hint1 (hint2.integral_prod_left.const_mul c) fun ω₁ ↦
      norm_meanBlock_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        hg_unbiased k.val k.isLt v (τ k) le_rfl (y ω₁)
    rw [integral_const_mul, ← integral_prod _ hint2] at hmono
    refine (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans_eq ?_
    have hv_ne := H.cast_deviceCount_ne_zero v
    dsimp only [wt, c]; field_simp [hv_ne]
  have hsum_mean :
      q k * ∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ ω₁, ‖meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y ω₁)‖ ^ 2 ∂P₁ ≤
        ∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k)) *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
            ∂(P₁.prod ν_b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    exact (mul_le_mul_of_nonneg_left (hmean_bound v hv) hq_nn).trans_eq (by ring)
  have hsum_var :
      (1 + q k) * ∑ v ∈ H.children k u, wt v ^ 2 *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
              meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
            ∂(P₁.prod ν_b) ≤
        (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k.val + 1) *
            noiseFactor N τ k.val k.isLt (τ k) * (prefixSteps τ (k.val + 1) : ℝ) +
          ∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
            ((1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
            ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
              blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
              ∂(P₁.prod ν_b) := by
    rw [Finset.mul_sum]
    have hsplit : ∀ v ∈ H.children k u,
        (1 + q k) * (wt v ^ 2 *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            ‖(nodeBlock H τ μ g_loc Q k.val k.isLt v r.2 (y r.1) - y r.1) -
              meanBlock H τ μ g_loc Q μ_g μ_q k.val k.isLt v (τ k) le_rfl (y r.1)‖ ^ 2
            ∂(P₁.prod ν_b)) ≤
          wt v * ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k.val + 1) *
              noiseFactor N τ k.val k.isLt (τ k) * (prefixSteps τ (k.val + 1) : ℝ)) +
            (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
              ((1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
              ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
                blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
                ∂(P₁.prod ν_b) := by
      intro v hv
      have h1q : 0 ≤ (1 + q k) * wt v ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      refine (le_trans (le_of_eq (mul_assoc _ _ _).symm)
        (mul_le_mul_of_nonneg_left (hchild v hv) h1q)).trans_eq ?_
      have hv_ne := H.cast_deviceCount_ne_zero v
      have hu_ne := H.cast_deviceCount_ne_zero u
      rw [quantProd_succ q k.isLt, meanGradCoeff_tau_eq_prefixSteps]
      dsimp only [wt, ν_b]; field_simp [hv_ne, hu_ne]
    refine (Finset.sum_le_sum hsplit).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_children_deviceCount_div H k u, one_mul]
  let supNum := (H.children k u).sup' (H.children_nonempty k u) fun v ↦
    (H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
      (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)
  have hsup_le :
      (∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
            (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
            ∂(P₁.prod ν_b)) ≤
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) * supNum *
          ∑ v ∈ H.children k u,
            ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
              blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
              ∂(P₁.prod ν_b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hcoeff_le : (H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
        (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k) ≤ supNum :=
      Finset.le_sup' (f := fun v ↦
        (H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
          (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) hv
    have hgs_nn : 0 ≤ ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
        blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
        ∂(P₁.prod ν_b) :=
      integral_nonneg fun _ ↦ blockGradSq_nonneg H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff_le (by positivity)) hgs_nn
  have hsum_add :
      (∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k)) *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
            ∂(P₁.prod ν_b)) +
        (∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
            ∂(P₁.prod ν_b)) =
      ∑ v ∈ H.children k u, (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((H.deviceCount v : ℝ) * q k * meanGradCoeff τ k.val (τ k) +
            (1 + q k) * repairedVarCoeff H q τ k.val k.isLt v (τ k)) *
          ∫ r : Ω₁ × BlockNoise H τ R_g R_q k.val k.isLt,
            blockGradSq H τ μ g_loc Q gradF k.val k.isLt v (τ k) le_rfl r.2 (y r.1)
            ∂(P₁.prod ν_b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  linarith [heq_step, hcomp_bound, hcomb, hsum_mean, hsum_var, hsup_le, hsum_add]

omit hQ_meas hQ_comp in
private theorem blockStep_zero_sub_mean_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w)
    (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        ‖(blockStep H τ μ g_loc Q 0 h0 i m hm p.2 (x p.1) - x p.1) -
          meanBlock H τ μ g_loc Q μ_g μ_q 0 h0 i m hm (x p.1)‖ ^ 2
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) * quantProd q 0 *
          noiseFactor N τ 0 h0 m * meanGradCoeff τ 0 m +
        (μ ^ 2 / (H.deviceCount i : ℝ) ^ 2) * repairedVarCoeff H q τ 0 h0 i m *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) := by
  have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
      MemLp (fun q_s : Ω₁ × R_g ↦ localStep H μ g_loc i q_s.2 (y q_s.1)) 2 (P₁.prod μ_g) := by
    intro _ _ P₁ _ y hy; simp only [localStep_apply]
    exact (hy.comp_fst μ_g).sub
      ((memLp_prod_g_loc H g_loc hF i (hg_meas i) (hg_mem i) (hg_var i) hy).const_smul μ)
  have hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
      MemLp (fun ω₁ ↦ (-μ) • gradF (y ω₁)) 2 P₁ := by
    intro _ _ _ _ _ hy; exact (memLp_grad_comp hF hy).const_smul (-μ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h0
  have hζ : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  have hloop := integral_prod_norm_loopIntermediate_sub_mean_sq_le μ_g (localStep H μ g_loc i)
    (fun w ↦ (-μ) • gradF w) hstep hdrift
    (by intro _ _ P₁ _ _ _ hw hy
        exact horth_localStep H μ g_loc μ_g hF hg_meas hg_mem hg_var hg_unbiased i P₁ hw hy)
    m hm hζ P₀ hx
  have hmp := (MeasurePreserving.id P₀).prod
    (measurePreserving_blockNoiseZeroEquiv H τ μ_g μ_q h0)
  have hmb : ∀ ω₀ : Ω₀, meanBlock H τ μ g_loc Q μ_g μ_q 0 h0 i m hm (x ω₀) =
      ∫ ω, (loopIntermediate (localStep H μ g_loc i) m hm ω (x ω₀) - x ω₀)
        ∂(loopSampleMeasure μ_g (τ ⟨0, h0⟩)) := fun ω₀ ↦ by
    erw [meanBlock_def]
    have hslice : AEStronglyMeasurable (fun ω ↦
        loopIntermediate (localStep H μ g_loc i) m hm ω (x ω₀) - x ω₀)
        (loopSampleMeasure μ_g (τ ⟨0, h0⟩)) := by
      have hm0 := (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i) hstep m hm
        (Measure.dirac ω₀) (memLp_const (x ω₀))).sub (memLp_const (x ω₀))
      have hm1 : MemLp (fun ω ↦
          loopIntermediate (localStep H μ g_loc i) m hm ω (x ω₀) - x ω₀) 2
          (loopSampleMeasure μ_g (τ ⟨0, h0⟩)) := by
        simpa [ae_dirac_iff] using memLp_prod_right_ae hm0
      exact hm1.aestronglyMeasurable
    exact mp_integral_comp_eq (measurePreserving_blockNoiseZeroEquiv H τ μ_g μ_q h0) hslice
      fun ω ↦ by rw [blockStep_zero]
  have hlhs_eq :
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          ‖(blockStep H τ μ g_loc Q 0 h0 i m hm p.2 (x p.1) - x p.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q 0 h0 i m hm (x p.1)‖ ^ 2
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) =
      ∫ p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩),
          ‖(loopIntermediate (localStep H μ g_loc i) m hm p.2 (x p.1) - x p.1) -
            ∫ ω, (loopIntermediate (localStep H μ g_loc i) m hm ω (x p.1) - x p.1)
              ∂(loopSampleMeasure μ_g (τ ⟨0, h0⟩))‖ ^ 2
        ∂(P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := by
    have hm_rhs := (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i) hstep m hm P₀ hx).sub
      (hx.comp_fst _)
    have hm_sub := hm_rhs.sub ((memLp_cond_mean hm_rhs).comp_fst _)
    refine mp_integral_comp_eq hmp (hm_sub.aestronglyMeasurable.norm.pow 2) fun p ↦ ?_
    rw [blockStep_zero, hmb]
    rfl
  have hvar_step : ∀ s : Fin m,
      ∫ q_s : (Ω₀ × LoopSample R_g s.val) × R_g,
          ‖(localStep H μ g_loc i q_s.2
              (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
              runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
            (-μ) • gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2
        ∂((P₀.prod (loopSampleMeasure μ_g s.val)).prod μ_g) ≤ μ ^ 2 * σ ^ 2 := by
    intro s
    have hprev := memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i) hstep s.val le_rfl P₀ hx
    have hsub : MemLp (fun q_s : (Ω₀ × LoopSample R_g s.val) × R_g ↦
        (-μ) • (g_loc i (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))
          q_s.2 - gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2
          (x q_s.1.1)))) 2 ((P₀.prod (loopSampleMeasure μ_g s.val)).prod μ_g) :=
      ((memLp_prod_g_loc H g_loc hF i (hg_meas i) (hg_mem i) (hg_var i)
        hprev).sub ((memLp_grad_comp hF hprev).comp_fst μ_g)).const_smul (-μ)
    have hint_l : Integrable (fun q_s : (Ω₀ × LoopSample R_g s.val) × R_g ↦
        μ ^ 2 * ‖g_loc i (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))
          q_s.2 -
          gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2)
        ((P₀.prod (loopSampleMeasure μ_g s.val)).prod μ_g) := by
      have hmem := (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
      refine hmem.congr (ae_of_all _ fun q_s ↦ ?_)
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hpt : ∀ q_s : (Ω₀ × LoopSample R_g s.val) × R_g,
        ‖(localStep H μ g_loc i q_s.2
            (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
            runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
          (-μ) • gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2 =
          μ ^ 2 * ‖g_loc i (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))
            q_s.2 -
            gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2 :=
      fun q_s ↦ by
        have heq : (localStep H μ g_loc i q_s.2
            (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
            runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
            (-μ) • gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) =
            (-μ) • (g_loc i (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))
              q_s.2 - gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2
                (x q_s.1.1))) := by rw [localStep_apply]; module
        rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    simp_rw [hpt]
    rw [integral_prod _ hint_l]
    have hslice : ∀ ω₁ : Ω₀ × LoopSample R_g s.val,
        ∫ r, μ ^ 2 * ‖g_loc i (runLoopSteps (localStep H μ g_loc i) s.val ω₁.2 (x ω₁.1)) r -
          gradF (runLoopSteps (localStep H μ g_loc i) s.val ω₁.2 (x ω₁.1))‖ ^ 2 ∂μ_g ≤
          μ ^ 2 * σ ^ 2 := fun ω₁ ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg_var i _) (sq_nonneg μ)
    exact (integral_mono hint_l.integral_prod_left (integrable_const _) hslice).trans_eq (by simp)
  have hsum_var : (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) *
        (∑ s : Fin m, ∫ q_s : (Ω₀ × LoopSample R_g s.val) × R_g,
          ‖(localStep H μ g_loc i q_s.2
              (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
              runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1)) -
            (-μ) • gradF (runLoopSteps (localStep H μ g_loc i) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2
          ∂((P₀.prod (loopSampleMeasure μ_g s.val)).prod μ_g)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) * quantProd q 0 *
        noiseFactor N τ 0 h0 m * meanGradCoeff τ 0 m := by
    have hle := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) ↦ hvar_step s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) by split_ifs <;> positivity)
    refine hmul.trans_eq ?_
    rw [H.deviceCount_zero, Nat.cast_one, div_one, quantProd_zero, noiseFactor_zero,
      meanGradCoeff_zero]
    ring
  have hdrift_bound : (if m ≤ 1 then 0 else (1 + (1 / (2 * (N : ℝ)))⁻¹) *
        ∫ p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩),
          ‖∑ s : Fin m, (-μ) • gradF (loopIntermediate (localStep H μ g_loc i) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
          ∂(P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩)))) ≤
      (μ ^ 2 / (H.deviceCount i : ℝ) ^ 2) * repairedVarCoeff H q τ 0 h0 i m *
        ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1)
          ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) := by
    split_ifs with hm1
    · have hr0 : repairedVarCoeff H q τ 0 h0 i m = 0 := by
        rw [repairedVarCoeff_zero]; simp only [hm1, ↓reduceIte]
      rw [hr0, mul_zero, zero_mul]
    · have hgs_eq :
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
              blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) =
          ∫ p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩),
              ∑ s : Fin m, ‖gradF (loopIntermediate (localStep H μ g_loc i) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := by
        have hint_g : Integrable (fun p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩) ↦
            ∑ s : Fin m, ‖gradF (loopIntermediate (localStep H μ g_loc i) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2)
            (P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) :=
          integrable_finsetSum Finset.univ fun s _ ↦ by
            have hg := memLp_grad_comp hF (memLp_prod_loopIntermediate μ_g
              (localStep H μ g_loc i) hstep s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)
            exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
        exact mp_integral_comp_eq hmp hint_g.aestronglyMeasurable fun p ↦ by
          rw [blockGradSq_zero]; rfl
      have hint_sum : Integrable (fun p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩) ↦
          ‖∑ s : Fin m, (-μ) • gradF (loopIntermediate (localStep H μ g_loc i) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2)
          (P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) := by
        have hm_s := memLp_finsetSum (Finset.univ : Finset (Fin m)) fun s _ ↦
          (memLp_grad_comp hF (memLp_prod_loopIntermediate μ_g (localStep H μ g_loc i) hstep
            s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)).const_smul (-μ)
        exact (memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s
      have hint_r : Integrable (fun p : Ω₀ × LoopSample R_g (τ ⟨0, h0⟩) ↦
          (μ ^ 2 * (m : ℝ)) * ∑ s : Fin m, ‖gradF (loopIntermediate (localStep H μ g_loc i)
            s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2)
          (P₀.prod (loopSampleMeasure μ_g (τ ⟨0, h0⟩))) :=
        (integrable_finsetSum Finset.univ fun s _ ↦ by
          have hg := memLp_grad_comp hF (memLp_prod_loopIntermediate μ_g
            (localStep H μ g_loc i) hstep s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)
          exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul _
      have hmono := integral_mono hint_sum hint_r fun p ↦ by
        rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
        have hle := norm_sum_fin_sq_le fun s : Fin m ↦
          gradF (loopIntermediate (localStep H μ g_loc i) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))
        exact (mul_le_mul_of_nonneg_left hle (sq_nonneg μ)).trans_eq (by ring)
      rw [integral_const_mul, ← hgs_eq] at hmono
      refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
      rw [repairedVarCoeff_zero, H.deviceCount_zero, Nat.cast_one, one_pow, div_one,
        mul_one, meanGradCoeff_zero, one_div, inv_inv]
      simp only [hm1, ↓reduceIte]
      ring
  linarith [hlhs_eq, hloop, hsum_var, hdrift_bound]

private theorem blockStep_succ_sub_mean_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀)
    (hih : ∀ (v : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).castSucc)
      {Ω₀' : Type (max u v)} [MeasurableSpace Ω₀'] (P₀' : Measure Ω₀') [IsProbabilityMeasure P₀']
      {x' : Ω₀' → EuclideanSpace ℝ (Fin d)}, MemLp x' 2 P₀' →
      ∫ p : Ω₀' × BlockNoise H τ R_g R_q k (Nat.lt_of_succ_lt hk),
          ‖(blockStep H τ μ g_loc Q k (Nat.lt_of_succ_lt hk) v
              (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl p.2 (x' p.1) - x' p.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q k (Nat.lt_of_succ_lt hk) v
              (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl (x' p.1)‖ ^ 2
        ∂(P₀'.prod (blockNoiseMeasure H τ μ_g μ_q k (Nat.lt_of_succ_lt hk))) ≤
        (μ ^ 2 * σ ^ 2 / (H.deviceCount v : ℝ)) * quantProd q k *
            noiseFactor N τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩) *
            meanGradCoeff τ k (τ ⟨k, Nat.lt_of_succ_lt hk⟩) +
          (μ ^ 2 / (H.deviceCount v : ℝ) ^ 2) *
            repairedVarCoeff H q τ k (Nat.lt_of_succ_lt hk) v (τ ⟨k, Nat.lt_of_succ_lt hk⟩) *
            ∫ p : Ω₀' × BlockNoise H τ R_g R_q k (Nat.lt_of_succ_lt hk),
              blockGradSq H τ μ g_loc Q gradF k (Nat.lt_of_succ_lt hk) v
                (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl p.2 (x' p.1)
              ∂(P₀'.prod (blockNoiseMeasure H τ μ_g μ_q k (Nat.lt_of_succ_lt hk)))) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
        ‖(blockStep H τ μ g_loc Q (k + 1) hk u m hm p.2 (x p.1) - x p.1) -
          meanBlock H τ μ g_loc Q μ_g μ_q (k + 1) hk u m hm (x p.1)‖ ^ 2
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
          noiseFactor N τ (k + 1) hk m * meanGradCoeff τ (k + 1) m +
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) * repairedVarCoeff H q τ (k + 1) hk u m *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
  let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  let νk := stepNoiseMeasure H τ μ_g μ_q k'
  have hstep : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
      MemLp (fun q_s : Ω₁ × StepNoise H τ R_g R_q k' ↦ aggStep H τ μ g_loc Q k' u q_s.2 (y q_s.1))
        2 (P₁.prod νk) := by
    intro _ _ _ _ _ hy
    exact memLp_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k' u hy
  have hdrift : ∀ {Ω₁ : Type (max u v)} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁)
      [IsProbabilityMeasure P₁] {y : Ω₁ → EuclideanSpace ℝ (Fin d)}, MemLp y 2 P₁ →
      MemLp (fun ω₁ ↦ driftAgg H τ μ g_loc Q μ_g μ_q k' u (y ω₁)) 2 P₁ := by
    intro _ _ _ _ _ hy
    exact memLp_driftAgg_comp H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k' u hy
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hk)
  have hζ : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  have hloop := integral_prod_norm_loopIntermediate_sub_mean_sq_le νk
    (aggStep H τ μ g_loc Q k' u) (driftAgg H τ μ g_loc Q μ_g μ_q k' u) hstep hdrift
    (by intro _ _ P₁ _ _ _ hw hy
        exact horth_aggStep H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k' u
          P₁ hw hy) m hm hζ P₀ hx
  have hmp := (MeasurePreserving.id P₀).prod
    (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk)
  have hmb : ∀ ω₀, meanBlock H τ μ g_loc Q μ_g μ_q (k + 1) hk u m hm (x ω₀) =
      ∫ ω, (loopIntermediate (aggStep H τ μ g_loc Q k' u) m hm ω (x ω₀) - x ω₀)
        ∂(loopSampleMeasure νk (τ ⟨k + 1, hk⟩)) := fun ω₀ ↦ by
    rw [meanBlock_def]
    have hslice : AEStronglyMeasurable (fun ω ↦
        loopIntermediate (aggStep H τ μ g_loc Q k' u) m hm ω (x ω₀) - x ω₀)
        (loopSampleMeasure νk (τ ⟨k + 1, hk⟩)) := by
      have hm0 := (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep m hm
        (Measure.dirac ω₀) (memLp_const (x ω₀))).sub (memLp_const (x ω₀))
      have hm1 : MemLp (fun ω ↦
          loopIntermediate (aggStep H τ μ g_loc Q k' u) m hm ω (x ω₀) - x ω₀) 2
          (loopSampleMeasure νk (τ ⟨k + 1, hk⟩)) := by
        simpa [ae_dirac_iff] using memLp_prod_right_ae hm0
      exact hm1.aestronglyMeasurable
    exact mp_integral_comp_eq (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk) hslice
      fun ω ↦ by rw [blockStep_succ]
  have hlhs_eq :
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          ‖(blockStep H τ μ g_loc Q (k + 1) hk u m hm p.2 (x p.1) - x p.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q (k + 1) hk u m hm (x p.1)‖ ^ 2
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) =
      ∫ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
          ‖(loopIntermediate (aggStep H τ μ g_loc Q k' u) m hm p.2 (x p.1) - x p.1) -
            ∫ ω, (loopIntermediate (aggStep H τ μ g_loc Q k' u) m hm ω (x p.1) - x p.1)
              ∂(loopSampleMeasure νk (τ ⟨k + 1, hk⟩))‖ ^ 2
        ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) := by
    have hm_rhs := (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep m hm P₀
      hx).sub (hx.comp_fst _)
    have hm_sub := hm_rhs.sub ((memLp_cond_mean hm_rhs).comp_fst _)
    refine mp_integral_comp_eq hmp (hm_sub.aestronglyMeasurable.norm.pow 2) fun p ↦ ?_
    rw [blockStep_succ, hmb]; rfl
  have hgs_sum_eq :
      (∑ s : Fin m, ∑ v ∈ H.children k' u,
        ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt,
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) =
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
        blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
    have hint_sv : ∀ s : Fin m, ∀ v ∈ H.children k' u,
        Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk ↦
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1)))
          (P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := fun s v _ ↦
      (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm)
        v).integrable_comp_of_integrable (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem
          hg_var hQ_meas hQ_comp k k'.isLt v (τ k') le_rfl (memLp_runLoopSteps_aggStep H τ μ
            g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp (k := k') u s.val P₀ hx))
    have hterm : ∀ s : Fin m, ∀ v ∈ H.children k' u,
        ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt,
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) =
        ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1))
          ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
      intro s v hv
      have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp (k := k') u s.val P₀ hx
      have hint_r := integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        k k'.isLt v (τ k') le_rfl hprev
      exact (mp_integral_comp_eq (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk
        (lt_of_lt_of_le s.isLt hm) v) hint_r.aestronglyMeasurable fun p ↦ by
          simp only [loopIntermediate_def]; dsimp only [k']).symm
    simp_rw [blockGradSq_succ]
    rw [integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum (H.children k' u) (hint_sv s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum (H.children k' u) (hint_sv s)]
    exact Finset.sum_congr rfl fun v hv ↦ hterm s v hv
  let supNum := (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
    (H.deviceCount v : ℝ) * q k' * meanGradCoeff τ k' (τ k') +
      (1 + q k') * repairedVarCoeff H q τ k k'.isLt v (τ k')
  have hstep_var : ∀ s : Fin m,
      ∫ q_s : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) × StepNoise H τ R_g R_q k',
          ‖(aggStep H τ μ g_loc Q k' u q_s.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1)) -
            driftAgg H τ μ g_loc Q μ_g μ_q k' u
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2
        ∂((P₀.prod (loopSampleMeasure νk s.val)).prod νk) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
          noiseFactor N τ k k'.isLt (τ k') * (prefixSteps τ (k + 1) : ℝ) +
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) * supNum *
          ∑ v ∈ H.children k' u,
            ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
                BlockNoise H τ R_g R_q k k'.isLt,
              blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
              ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
                (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
    intro s
    have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp (k := k') u s.val P₀ hx
    have hchild : ∀ v ∈ H.children k' u,
        ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k'.val k'.isLt,
          ‖(nodeBlock H τ μ g_loc Q k'.val k'.isLt v r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)) -
            meanBlock H τ μ g_loc Q μ_g μ_q k'.val k'.isLt v (τ k') le_rfl
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))‖ ^ 2
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k'.val k'.isLt)) ≤
        (μ ^ 2 * σ ^ 2 / (H.deviceCount v : ℝ)) * quantProd q k'.val *
            noiseFactor N τ k'.val k'.isLt (τ k') * meanGradCoeff τ k'.val (τ k') +
          (μ ^ 2 / (H.deviceCount v : ℝ) ^ 2) *
            repairedVarCoeff H q τ k'.val k'.isLt v (τ k') *
            ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
                BlockNoise H τ R_g R_q k'.val k'.isLt,
              blockGradSq H τ μ g_loc Q gradF k'.val k'.isLt v (τ k') le_rfl r.2
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
              ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
                (blockNoiseMeasure H τ μ_g μ_q k'.val k'.isLt)) := fun v _ ↦ by
      have h := hih v (P₀.prod (loopSampleMeasure νk s.val)) hprev
      simp_rw [blockStep_top] at h
      exact h
    have hagg := integral_prod_aggStep_sub_driftAgg_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
      hg_var hQ_meas hQ_comp hg_unbiased hq k' u (P₀.prod (loopSampleMeasure νk s.val)) hprev
      hchild
    dsimp only [supNum]
    exact hagg
  have hsum_mart : (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) *
        (∑ s : Fin m, ∫ q_s : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            StepNoise H τ R_g R_q k',
          ‖(aggStep H τ μ g_loc Q k' u q_s.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1)) -
              runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1)) -
            driftAgg H τ μ g_loc Q μ_g μ_q k' u
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.1.2 (x q_s.1.1))‖ ^ 2
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod νk)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
          noiseFactor N τ (k + 1) hk m * meanGradCoeff τ (k + 1) m +
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
          ((if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) * supNum) *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
    have hle := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) ↦ hstep_var s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hgs_sum_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (if m ≤ 1 then 1 else 1 + 1 / (2 * (N : ℝ))) by split_ifs <;> positivity)
    refine hmul.trans_eq ?_
    rw [mul_add, noiseFactor_succ, meanGradCoeff_def]
    ring
  have hdrift_bound : (if m ≤ 1 then 0 else (1 + (1 / (2 * (N : ℝ)))⁻¹) *
        ∫ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
          ‖∑ s : Fin m, driftAgg H τ μ g_loc Q μ_g μ_q k' u
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
          ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩)))) ≤
      (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) *
        (if m ≤ 1 then 0 else (1 + 2 * (N : ℝ)) * (H.deviceCount u : ℝ) *
          meanGradCoeff τ (k + 1) m) *
        ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
          ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
    split_ifs with hm1
    · simp
    · have hnorm_int : Integrable (fun p :
          Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩) ↦
          ‖∑ s : Fin m, driftAgg H τ μ g_loc Q μ_g μ_q k' u
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2)
          (P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) := by
        have hm_sum := memLp_finsetSum (Finset.univ : Finset (Fin m)) fun s _ ↦
          hdrift _ (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)
        exact (memLp_two_iff_integrable_sq_norm hm_sum.aestronglyMeasurable).mp hm_sum
      have hr_int : Integrable (fun p :
          Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩) ↦
          (m : ℝ) * ∑ s : Fin m, ‖driftAgg H τ μ g_loc Q μ_g μ_q k' u
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2)
          (P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) :=
        (integrable_finsetSum Finset.univ fun s _ ↦ by
          have hm_s := hdrift _ (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep
            s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)
          exact (memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s).const_mul _
      have hmono := integral_mono hnorm_int hr_int fun p ↦ norm_sum_fin_sq_le _
      rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦ by
        have hm_s := hdrift _ (memLp_prod_loopIntermediate νk (aggStep H τ μ g_loc Q k' u) hstep
          s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) P₀ hx)
        exact (memLp_two_iff_integrable_sq_norm hm_s.aestronglyMeasurable).mp hm_s] at hmono
      have hterm : ∀ s : Fin m,
          ∫ p : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') (τ ⟨k + 1, hk⟩),
            ‖driftAgg H τ μ g_loc Q μ_g μ_q k' u
              (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) ≤
          ((prefixSteps τ (k + 1) : ℝ) / (H.deviceCount u : ℝ)) * μ ^ 2 *
            ∑ v ∈ H.children k' u,
              ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
                  BlockNoise H τ R_g R_q k k'.isLt,
                blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
                  (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
                ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
                  (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
        intro s
        have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
          hQ_comp (k := k') u s.val P₀ hx
        have hpref_mp := (MeasurePreserving.id P₀).prod
          (measurePreserving_loopSamplePrefix νk (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)))
        have hint_q := (memLp_two_iff_integrable_sq_norm (hdrift _ hprev).aestronglyMeasurable).mp
          (hdrift _ hprev)
        have hpull :
            ∫ p, ‖driftAgg H τ μ g_loc Q μ_g μ_q k' u
                (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
                  (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1))‖ ^ 2
              ∂(P₀.prod (loopSampleMeasure νk (τ ⟨k + 1, hk⟩))) =
            ∫ q_s, ‖driftAgg H τ μ g_loc Q μ_g μ_q k' u
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.2 (x q_s.1))‖ ^ 2
              ∂(P₀.prod (loopSampleMeasure νk s.val)) :=
          mp_integral_comp_eq hpref_mp hint_q.aestronglyMeasurable fun p ↦ by
            simp only [loopIntermediate_def]; rfl
        rw [hpull]
        have hint_r : ∀ v ∈ H.children k' u,
            Integrable (fun r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
                BlockNoise H τ R_g R_q k k'.isLt ↦
              blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
                (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1)))
              ((P₀.prod (loopSampleMeasure νk s.val)).prod
                (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := fun v _ ↦
          integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp k
            k'.isLt v (τ k') le_rfl hprev
        let c := ((prefixSteps τ (k + 1) : ℝ) / (H.deviceCount u : ℝ)) * μ ^ 2
        have hint_rhs : Integrable (fun q_s : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val ↦
            c * ∑ v ∈ H.children k' u, ∫ ω, blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k')
              le_rfl ω (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q_s.2 (x q_s.1))
              ∂(blockNoiseMeasure H τ μ_g μ_q k k'.isLt))
            (P₀.prod (loopSampleMeasure νk s.val)) :=
          (integrable_finsetSum (H.children k' u) fun v hv ↦
            (hint_r v hv).integral_prod_left).const_mul c
        have hpt := integral_mono hint_q hint_rhs fun q_s ↦
          norm_driftAgg_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
            hg_unbiased k' u _
        rw [integral_const_mul, integral_finsetSum (H.children k' u) fun v hv ↦
          (hint_r v hv).integral_prod_left] at hpt
        refine hpt.trans_eq ?_
        congr 1; exact Finset.sum_congr rfl fun v hv ↦ (integral_prod _ (hint_r v hv)).symm
      have hsum_dr := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun (s : Fin m) _ ↦ hterm s) (Nat.cast_nonneg m)
      rw [← Finset.mul_sum, hgs_sum_eq] at hsum_dr
      have hmul := mul_le_mul_of_nonneg_left (hmono.trans hsum_dr)
        (show 0 ≤ 1 + (1 / (2 * (N : ℝ)))⁻¹ by positivity)
      refine hmul.trans_eq ?_
      have hu_ne := H.cast_deviceCount_ne_zero u
      rw [meanGradCoeff_def, one_div, inv_inv]
      field_simp [hu_ne]
  rw [repairedVarCoeff_succ]
  linarith [hlhs_eq, hloop, hsum_mart, hdrift_bound]

private theorem integral_prod_norm_blockStep_sub_mean_sq_le_max
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
      {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      {x : Ω₀ → EuclideanSpace ℝ (Fin d)}, MemLp x 2 P₀ →
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
          ‖(blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1) -
            meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2
        ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) ≤
        (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q k *
            noiseFactor N τ k hk m * meanGradCoeff τ k m +
          (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) * repairedVarCoeff H q τ k hk u m *
            ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
              blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)
              ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk))
  | 0, h0, i, m, hm, _, _, P₀, _, _, hx =>
    blockStep_zero_sub_mean_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var
      hg_unbiased h0 i m hm P₀ hx
  | k + 1, hk, u, m, hm, _, _, P₀, _, _, hx =>
    blockStep_succ_sub_mean_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      hg_unbiased hq hk u m hm P₀ hx fun v _ _ P₀' _ _ hx' ↦
        integral_prod_norm_blockStep_sub_mean_sq_le_max hg_unbiased hq k (Nat.lt_of_succ_lt hk) v
          (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl P₀' hx'

/-- Inductive multi-layer conditional variance bound for `blockStep` at any layer `k < N` and
partial step count `m ≤ τ k`. -/
theorem integral_prod_norm_blockStep_sub_mean_sq_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩) (m : ℕ) (hm : m ≤ τ ⟨k, hk⟩)
    {x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
        ‖(blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1) -
          meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) ≤
      (μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q k *
          noiseFactor N τ k hk m * meanGradCoeff τ k m +
        (μ ^ 2 / (H.deviceCount u : ℝ) ^ 2) * repairedVarCoeff H q τ k hk u m *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q k hk,
            blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q k hk)) := by
  have := isProb_uliftMeasure.{u, v} P₀
  let x' : ULift.{u, v} Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω ↦ x (MeasurableEquiv.ulift.{v, u} ω)
  have hx' : MemLp x' 2 (uliftMeasure.{u, v} P₀) :=
    hx.comp_measurePreserving (mp_ulift_down.{u, v} P₀)
  have h1 := integral_prod_ulift_eq P₀ (blockNoiseMeasure H τ μ_g μ_q k hk)
    (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
      ‖(blockStep H τ μ g_loc Q k hk u m hm p.2 (x p.1) - x p.1) -
        meanBlock H τ μ g_loc Q μ_g μ_q k hk u m hm (x p.1)‖ ^ 2)
  have h2 := integral_prod_ulift_eq P₀ (blockNoiseMeasure H τ μ_g μ_q k hk)
    (fun p : Ω₀ × BlockNoise H τ R_g R_q k hk ↦
      blockGradSq H τ μ g_loc Q gradF k hk u m hm p.2 (x p.1))
  have hmax := integral_prod_norm_blockStep_sub_mean_sq_le_max H τ μ g_loc Q μ_g μ_q hF hg_meas
    hg_mem hg_var hQ_meas hQ_comp hg_unbiased hq k hk u m hm (uliftMeasure.{u, v} P₀) hx'
  rw [h1, h2]
  exact hmax

end MomentAssumptions

end

end MomentBounds

end Papers.arxiv_2505_08145
