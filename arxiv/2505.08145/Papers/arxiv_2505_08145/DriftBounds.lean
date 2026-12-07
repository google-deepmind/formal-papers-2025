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

public import Papers.arxiv_2505_08145.DriftCoefficients
public import Papers.arxiv_2505_08145.RoundMoments

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recursive Block-Level Client-Drift Bounds for QMLHFL

This module establishes the layer-`0` base case and layer-`(k + 1)` inductive step for the `L^2`
conditional client-drift upper bound on `blockDriftSq` using `noiseFactor`,
`repairedDriftSigmaCoeff`, and `repairedDriftGradCoeff` for `arXiv:2505.08145v2` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.blockDriftSq_zero_le`: layer-`0` conditional `L^2` client-drift bound
  for `m ≤ τ 0` local SGD steps.
* `Papers.arxiv_2505_08145.blockDriftSq_succ_le`: inductive layer-`(k + 1)` conditional `L^2`
  client-drift bound reducing `blockDriftSq` at layer `k + 1` to layer-`k` blocks and Young
  splitting.

## Source correspondence

* Appendix A (`Proof of Theorem 1`, `QMLHFL_Revised2.tex:922–982`): `blockDriftSq_zero_le`,
  `blockDriftSq_succ_le`.

## Formalization notes

* Replaces the literally false multi-step variance splitting in Appendix A Steps `(a)`–`(c)` with
  Young-split recursive bounds tracking `noiseFactor` across layers with `m > 1`.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace

universe u v

/-! ### Recursive Layer-`0` and Layer-`(k + 1)` Block-Drift Bounds -/

section DriftBounds

noncomputable section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))

private theorem integral_young_split_prod {N d : ℕ} (hN : 0 < N)
    {Ω₀ Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    (P₀ : Measure Ω₀) (ν : Measure Ξ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure ν]
    {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)} {y : Ω₀ × Ξ → EuclideanSpace ℝ (Fin d)}
    (hxref : MemLp x_ref 2 P₀) (hx : MemLp x 2 P₀) (hy : MemLp y 2 (P₀.prod ν)) :
    ∫ p : Ω₀ × Ξ, ‖y p - x_ref p.1‖ ^ 2 ∂(P₀.prod ν) ≤
      (1 + 1 / (2 * (N : ℝ))) * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
        (1 + 2 * (N : ℝ)) * ∫ p : Ω₀ × Ξ, ‖y p - x p.1‖ ^ 2 ∂(P₀.prod ν) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hζ : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  have hm_ref : MemLp (fun p : Ω₀ × Ξ ↦ y p - x_ref p.1) 2 (P₀.prod ν) :=
    hy.sub (hxref.comp_fst _)
  have hm_x : MemLp (fun p : Ω₀ × Ξ ↦ x p.1 - x_ref p.1) 2 (P₀.prod ν) :=
    (hx.sub hxref).comp_fst _
  have hm_dx : MemLp (fun p : Ω₀ × Ξ ↦ y p - x p.1) 2 (P₀.prod ν) :=
    hy.sub (hx.comp_fst _)
  have hint_l := (memLp_two_iff_integrable_sq_norm hm_ref.aestronglyMeasurable).mp hm_ref
  have hint_a :=
    ((memLp_two_iff_integrable_sq_norm hm_x.aestronglyMeasurable).mp hm_x).const_mul
      (1 + 1 / (2 * (N : ℝ)))
  have hint_b :=
    ((memLp_two_iff_integrable_sq_norm hm_dx.aestronglyMeasurable).mp hm_dx).const_mul
      (1 + (1 / (2 * (N : ℝ)))⁻¹)
  have hint_ab : Integrable (fun p : Ω₀ × Ξ ↦
      (1 + 1 / (2 * (N : ℝ))) * ‖x p.1 - x_ref p.1‖ ^ 2 +
        (1 + (1 / (2 * (N : ℝ)))⁻¹) * ‖y p - x p.1‖ ^ 2) (P₀.prod ν) := hint_a.add hint_b
  have hpt := integral_mono hint_l hint_ab fun p ↦ by
    have hsplit : y p - x_ref p.1 = (x p.1 - x_ref p.1) + (y p - x p.1) := by abel
    dsimp only; rw [hsplit]
    exact Optimization.norm_add_sq_le_young _ _ hζ
  rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun ω₀ ↦ ‖x ω₀ - x_ref ω₀‖ ^ 2), probReal_univ, one_smul] at hpt
  exact hpt.trans_eq (by
    rw [show 1 + (1 / (2 * (N : ℝ)))⁻¹ = 1 + 2 * (N : ℝ) by rw [one_div, inv_inv]])

section DriftAssumptions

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

/-- Base-layer (`k = 0`) conditional `L^2` client-drift upper bound on `blockDriftSq` across
`m ≤ τ 0` local SGD iterations. -/
theorem blockDriftSq_zero_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    (h0 : 0 < N) (i : H.Node 0) (m : ℕ) (hm : m ≤ τ ⟨0, h0⟩)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hxref : MemLp x_ref 2 P₀) (hx : MemLp x 2 P₀) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        blockDriftSq H τ μ g_loc Q (x_ref p.1) 0 h0 i m hm p.2 (x p.1)
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) ≤
      noiseFactor N τ 0 h0 m * (H.deviceCount i : ℝ) * meanGradCoeff τ 0 m *
          ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
        repairedDriftSigmaCoeff H q τ 0 h0 i m * μ ^ 2 * σ ^ 2 +
        repairedDriftGradCoeff H q τ 0 h0 i m * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q 0 h0)) := by
  let ν := blockNoiseMeasure H τ μ_g μ_q 0 h0
  by_cases hm1 : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · have h0_eq : ∀ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          blockDriftSq H τ μ g_loc Q (x_ref p.1) 0 h0 i 0 hm p.2 (x p.1) = 0 := fun _ ↦ by
        simp [blockDriftSq_zero]
      simp_rw [h0_eq, integral_zero]
      have hgrad_nn : 0 ≤ repairedDriftGradCoeff H q τ 0 h0 i 0 * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i 0 hm p.2 (x p.1) ∂(P₀.prod ν) := by
        have := repairedDriftGradCoeff_nonneg H hq τ 0 h0 i 0
        have : 0 ≤ ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i 0 hm p.2 (x p.1) ∂(P₀.prod ν) :=
          integral_nonneg fun _ ↦ blockGradSq_nonneg H τ μ g_loc Q gradF 0 h0 i 0 hm _ _
        positivity
      have hsig_nn : 0 ≤ repairedDriftSigmaCoeff H q τ 0 h0 i 0 * μ ^ 2 * σ ^ 2 := by
        have := repairedDriftSigmaCoeff_nonneg H hq τ 0 h0 i 0; positivity
      have href_nn : 0 ≤ noiseFactor N τ 0 h0 0 * (H.deviceCount i : ℝ) *
          meanGradCoeff τ 0 0 * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ := by
        have := noiseFactor_nonneg τ 0 h0 0; have := meanGradCoeff_nonneg τ 0 0
        have := integral_nonneg (μ := P₀) fun ω₀ ↦ sq_nonneg ‖x ω₀ - x_ref ω₀‖
        positivity
      dsimp only [ν] at hgrad_nn
      linarith
    · have h1_eq : ∀ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          blockDriftSq H τ μ g_loc Q (x_ref p.1) 0 h0 i 1 hm p.2 (x p.1) =
            ‖x p.1 - x_ref p.1‖ ^ 2 := fun p ↦ by
        simp [blockDriftSq_zero, loopIntermediate_zero]
      simp_rw [h1_eq, integral_fun_fst (fun ω₀ ↦ ‖x ω₀ - x_ref ω₀‖ ^ 2), probReal_univ, one_smul]
      rw [noiseFactor_zero, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, H.deviceCount_zero,
        Nat.cast_one, meanGradCoeff_zero, Nat.cast_one, mul_one, mul_one, one_mul,
        repairedDriftSigmaCoeff_zero, driftLocalSigmaCoeff_eq_zero_of_le_one N q τ 0 h0 hm1,
        zero_mul, zero_mul, add_zero, repairedDriftGradCoeff_zero,
        driftLocalGradCoeff_eq_zero_of_le_one H q τ 0 h0 i hm1, zero_mul, zero_mul, add_zero]
  · have hy_mem : ∀ s : Fin m, MemLp (fun p : Ω₀ × BlockNoise H τ R_g R_q 0 h0 ↦
        blockStep H τ μ g_loc Q 0 h0 i s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2
          (x p.1)) 2 (P₀.prod ν) := fun s ↦
      memLp_blockStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i s.val _ hx
    have hterm_s : ∀ s : Fin m,
        ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
          ‖blockStep H τ μ g_loc Q 0 h0 i s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2
              (x p.1) - x_ref p.1‖ ^ 2 ∂(P₀.prod ν) ≤
        (1 + 1 / (2 * (N : ℝ))) * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
          (1 + 2 * (N : ℝ)) *
            ((μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) * quantProd q 0 *
                noiseFactor N τ 0 h0 s.val * meanGradCoeff τ 0 s.val +
              (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
                repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 *
                ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
                  blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν)) := by
      intro s
      have hpt := integral_young_split_prod h0 P₀ ν hxref hx (hy_mem s)
      have hsub := integral_prod_norm_blockStep_sub_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
        hg_var hQ_meas hQ_comp hg_unbiased hq 0 h0 i s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
        hx
      have hgs_mono :
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1) ∂(P₀.prod ν) ≤
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν) :=
        integral_mono
          (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i
            s.val _ hx)
          (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp 0 h0 i m
            hm hx)
          fun p ↦ blockGradSq_mono H τ μ g_loc Q gradF 0 h0 i s.isLt.le hm p.2 (x p.1)
      have hcoeff_nn : 0 ≤ (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
          repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 := by
        have := meanGradCoeff_nonneg τ 0 s.val
        have := repairedVarCoeff_nonneg H hq τ 0 h0 i s.val; positivity
      have hsub2 := hsub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgs_mono hcoeff_nn))
      exact hpt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub2 (by positivity)))
    have hint_s : ∀ s : Fin m, Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q 0 h0 ↦
        ‖blockStep H τ μ g_loc Q 0 h0 i s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2
          (x p.1) - x_ref p.1‖ ^ 2) (P₀.prod ν) := fun s ↦
      (memLp_two_iff_integrable_sq_norm
        ((hy_mem s).sub (hxref.comp_fst _)).aestronglyMeasurable).mp
          ((hy_mem s).sub (hxref.comp_fst _))
    have hbd_eq : ∀ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        blockDriftSq H τ μ g_loc Q (x_ref p.1) 0 h0 i m hm p.2 (x p.1) =
          ∑ s : Fin m, ‖blockStep H τ μ g_loc Q 0 h0 i s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1) - x_ref p.1‖ ^ 2 := fun p ↦ by
      simp_rw [blockDriftSq_zero, blockStep_zero]
    simp_rw [hbd_eq]
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint_s s]
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) ↦ hterm_s s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have href_eq : (m : ℝ) * ((1 + 1 / (2 * (N : ℝ))) * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀) =
        noiseFactor N τ 0 h0 m * (H.deviceCount i : ℝ) * meanGradCoeff τ 0 m *
          ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ := by
      rw [noiseFactor_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm1, H.deviceCount_zero,
        Nat.cast_one, meanGradCoeff_zero]
      ring
    have hsig_le : (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
          ((μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) * quantProd q 0 *
            noiseFactor N τ 0 h0 s.val * meanGradCoeff τ 0 s.val)) ≤
        repairedDriftSigmaCoeff H q τ 0 h0 i m * μ ^ 2 * σ ^ 2 := by
      have hterm : ∀ s : Fin m, (1 + 2 * (N : ℝ)) * ((μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) *
            quantProd q 0 * noiseFactor N τ 0 h0 s.val * meanGradCoeff τ 0 s.val) ≤
          4 * (1 + 2 * (N : ℝ)) * (s.val : ℝ) * μ ^ 2 * σ ^ 2 := fun s ↦ by
        have hnf := noiseFactor_le_two τ h0 0 h0 s.val
        have hnonneg : 0 ≤ (1 + 2 * (N : ℝ)) * (s.val : ℝ) * μ ^ 2 * σ ^ 2 := by positivity
        rw [H.deviceCount_zero, Nat.cast_one, div_one, quantProd_zero, mul_one,
          meanGradCoeff_zero]
        refine le_trans (le_of_eq (by ring))
          ((mul_le_mul_of_nonneg_left (hnf.trans (by norm_num : (2 : ℝ) ≤ 4)) hnonneg).trans_eq
            (by ring))
      refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_val_eq_mul_pred,
        repairedDriftSigmaCoeff_zero, driftLocalSigmaCoeff_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm1, quantProd_zero,
        prefixSteps_zero, Nat.cast_one, one_pow, one_mul, mul_one]
    have hgrad_le : (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
          ((meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
            repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 *
            ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
              blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν))) ≤
        repairedDriftGradCoeff H q τ 0 h0 i m * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν) := by
      have hterm : ∀ s : Fin m, (1 + 2 * (N : ℝ)) *
            (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) ≤
          2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ 0 : ℝ) *
            (meanGradCoeff τ 0 s.val +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ)) := fun s ↦ by
        have h1 : 0 ≤ (1 + 2 * (N : ℝ)) * (meanGradCoeff τ 0 s.val +
            repairedVarCoeff H q τ 0 h0 i s.val) := by
          have := meanGradCoeff_nonneg τ 0 s.val
          have := repairedVarCoeff_nonneg H hq τ 0 h0 i s.val
          positivity
        rw [H.deviceCount_zero, Nat.cast_one, one_pow, div_one, div_one,
          prefixSteps_zero, Nat.cast_one, mul_one]
        linarith
      let I := ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
        blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν)
      have hfac_l :
          (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
            ((meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 * I)) =
          (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
            (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2)) *
            (μ ^ 2 * I) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hgs_nn : 0 ≤ μ ^ 2 * I :=
        mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ ↦ blockGradSq_nonneg H τ μ g_loc Q gradF 0 h0 i m hm _ _)
      have hsum_c :
          (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
            (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2)) ≤
          2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ 0 : ℝ) *
            ∑ s : Fin m, (meanGradCoeff τ 0 s.val +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦ hterm s
      change (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
          ((meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
            repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 * I)) ≤
        repairedDriftGradCoeff H q τ 0 h0 i m * μ ^ 2 * I
      let i' : H.Node ⟨0, Nat.lt_succ_of_lt h0⟩ := i
      rw [hfac_l, repairedDriftGradCoeff_zero,
        show driftLocalGradCoeff H q τ 0 h0 i m = driftLocalGradCoeff H q τ 0 h0 i' m from rfl,
        driftLocalGradCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
      exact (mul_le_mul_of_nonneg_right hsum_c hgs_nn).trans_eq (mul_assoc _ _ _).symm
    have hsplit_sum : (∑ s : Fin m, (1 + 2 * (N : ℝ)) *
          ((μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) * quantProd q 0 *
              noiseFactor N τ 0 h0 s.val * meanGradCoeff τ 0 s.val +
            (meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
              repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 *
              ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
                blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν))) =
        (∑ s : Fin m, (1 + 2 * (N : ℝ)) * ((μ ^ 2 * σ ^ 2 / (H.deviceCount i : ℝ)) *
          quantProd q 0 * noiseFactor N τ 0 h0 s.val * meanGradCoeff τ 0 s.val)) +
        (∑ s : Fin m, (1 + 2 * (N : ℝ)) * ((meanGradCoeff τ 0 s.val / (H.deviceCount i : ℝ) +
          repairedVarCoeff H q τ 0 h0 i s.val / (H.deviceCount i : ℝ) ^ 2) * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q 0 h0,
            blockGradSq H τ μ g_loc Q gradF 0 h0 i m hm p.2 (x p.1) ∂(P₀.prod ν))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    dsimp only [ν] at hsum hgrad_le hsplit_sum ⊢
    linarith [hsum, href_eq, hsig_le, hgrad_le, hsplit_sum]

/-- Inductive layer-`(k + 1)` conditional `L^2` client-drift upper bound on `blockDriftSq` across
`m ≤ τ (k + 1)` aggregation steps given the layer-`k` bound `hih`. -/
theorem blockDriftSq_succ_le
    (hg_unbiased : ∀ i w, ∫ r, g_loc i w r ∂μ_g = gradF w) (hq : ∀ n, 0 ≤ q n)
    {k : ℕ} (hk : k + 1 < N) (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (m : ℕ) (hm : m ≤ τ ⟨k + 1, hk⟩)
    {Ω₀ : Type (max u v)} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {x_ref x : Ω₀ → EuclideanSpace ℝ (Fin d)} (hxref : MemLp x_ref 2 P₀) (hx : MemLp x 2 P₀)
    (hih : ∀ (v : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).castSucc)
      {Ω₀' : Type (max u v)} [MeasurableSpace Ω₀'] (P₀' : Measure Ω₀') [IsProbabilityMeasure P₀']
      {x_ref' x' : Ω₀' → EuclideanSpace ℝ (Fin d)}, MemLp x_ref' 2 P₀' → MemLp x' 2 P₀' →
      ∫ p : Ω₀' × BlockNoise H τ R_g R_q k (Nat.lt_of_succ_lt hk),
          blockDriftSq H τ μ g_loc Q (x_ref' p.1) k (Nat.lt_of_succ_lt hk) v
            (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl p.2 (x' p.1)
        ∂(P₀'.prod (blockNoiseMeasure H τ μ_g μ_q k (Nat.lt_of_succ_lt hk))) ≤
        noiseFactor N τ k (Nat.lt_of_succ_lt hk) (τ ⟨k, Nat.lt_of_succ_lt hk⟩) *
            (H.deviceCount v : ℝ) * meanGradCoeff τ k (τ ⟨k, Nat.lt_of_succ_lt hk⟩) *
            ∫ ω₀, ‖x' ω₀ - x_ref' ω₀‖ ^ 2 ∂P₀' +
          repairedDriftSigmaCoeff H q τ k (Nat.lt_of_succ_lt hk) v
            (τ ⟨k, Nat.lt_of_succ_lt hk⟩) * μ ^ 2 * σ ^ 2 +
          repairedDriftGradCoeff H q τ k (Nat.lt_of_succ_lt hk) v
            (τ ⟨k, Nat.lt_of_succ_lt hk⟩) * μ ^ 2 *
            ∫ p : Ω₀' × BlockNoise H τ R_g R_q k (Nat.lt_of_succ_lt hk),
              blockGradSq H τ μ g_loc Q gradF k (Nat.lt_of_succ_lt hk) v
                (τ ⟨k, Nat.lt_of_succ_lt hk⟩) le_rfl p.2 (x' p.1)
              ∂(P₀'.prod (blockNoiseMeasure H τ μ_g μ_q k (Nat.lt_of_succ_lt hk)))) :
    ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
        blockDriftSq H τ μ g_loc Q (x_ref p.1) (k + 1) hk u m hm p.2 (x p.1)
      ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) ≤
      noiseFactor N τ (k + 1) hk m * (H.deviceCount u : ℝ) * meanGradCoeff τ (k + 1) m *
          ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
        repairedDriftSigmaCoeff H q τ (k + 1) hk u m * μ ^ 2 * σ ^ 2 +
        repairedDriftGradCoeff H q τ (k + 1) hk u m * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
            ∂(P₀.prod (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)) := by
  let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  let νk := stepNoiseMeasure H τ μ_g μ_q k'
  let ν := blockNoiseMeasure H τ μ_g μ_q (k + 1) hk
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hk
  have hint_sv : ∀ s : Fin m, ∀ v ∈ H.children k' u,
      Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk ↦
        blockDriftSq H τ μ g_loc Q (x_ref p.1) k k'.isLt v (τ k') le_rfl
          ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
            (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
          (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
            (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
            (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1))) (P₀.prod ν) := fun s v _ ↦
    (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm)
      v).integrable_comp_of_integrable (integrable_blockDriftSq H τ μ g_loc Q hF hg_meas hg_mem
        hg_var hQ_meas hQ_comp k k'.isLt v (τ k') le_rfl (hxref.comp_fst _)
        (memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
          (k := k') u s.val P₀ hx))
  have hgs_sum_eq :
      (∑ s : Fin m, ∑ v ∈ H.children k' u,
        ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt,
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) =
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
        blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν) := by
    have hint_gsv : ∀ s : Fin m, ∀ v ∈ H.children k' u,
        Integrable (fun p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk ↦
          blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt s.val (lt_of_lt_of_le s.isLt hm)
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1))) (P₀.prod ν) := fun s v _ ↦
      (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk (lt_of_lt_of_le s.isLt hm)
        v).integrable_comp_of_integrable (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem
          hg_var hQ_meas hQ_comp k k'.isLt v (τ k') le_rfl
          (memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
            (k := k') u s.val P₀ hx))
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
              (blockNoiseSuccEquiv H τ R_g R_q hk p.2) (x p.1)) ∂(P₀.prod ν) := fun s v _ ↦ by
      have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp (k := k') u s.val P₀ hx
      have hint_r := integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
        k k'.isLt v (τ k') le_rfl hprev
      exact (mp_integral_comp_eq (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk
        (lt_of_lt_of_le s.isLt hm) v) hint_r.aestronglyMeasurable fun p ↦ by
          simp only [loopIntermediate_def]; dsimp only [k']).symm
    simp_rw [blockGradSq_succ]
    rw [integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum (H.children k' u) (hint_gsv s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum (H.children k' u) (hint_gsv s)]
    exact Finset.sum_congr rfl fun v hv ↦ hterm s v hv
  have hbd_pull :
      ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          blockDriftSq H τ μ g_loc Q (x_ref p.1) (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν) =
        ∑ s : Fin m, ∑ v ∈ H.children k' u,
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            blockDriftSq H τ μ g_loc Q (x_ref r.1.1) k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
    simp_rw [blockDriftSq_succ]
    rw [integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum (H.children k' u) (hint_sv s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum (H.children k' u) (hint_sv s)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp (k := k') u s.val P₀ hx
    have hint_r := integrable_blockDriftSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp
      k k'.isLt v (τ k') le_rfl (hxref.comp_fst _) hprev
    exact mp_integral_comp_eq (mp_blockSucc_step_child H τ P₀ μ_g μ_q hk
      (lt_of_lt_of_le s.isLt hm) v) hint_r.aestronglyMeasurable fun p ↦ by
        simp only [loopIntermediate_def]; dsimp only [k']
  let supG := (H.children k' u).sup' (H.children_nonempty k' u) fun v ↦
    repairedDriftGradCoeff H q τ k k'.isLt v (τ k')
  have hstep_s : ∀ s : Fin m,
      (∑ v ∈ H.children k' u,
        ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
            BlockNoise H τ R_g R_q k k'.isLt,
          blockDriftSq H τ μ g_loc Q (x_ref r.1.1) k k'.isLt v (τ k') le_rfl r.2
            (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
          ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
            (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) ≤
      noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) * (prefixSteps τ (k + 1) : ℝ) *
          ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val,
            ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x_ref q.1‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure νk s.val)) +
        (∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k')) * μ ^ 2 *
          σ ^ 2 +
        supG * μ ^ 2 * ∑ v ∈ H.children k' u,
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
    intro s
    have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
      hQ_comp (k := k') u s.val P₀ hx
    have hchild := Finset.sum_le_sum fun v (_ : v ∈ H.children k' u) ↦
      hih v (P₀.prod (loopSampleMeasure νk s.val)) (hxref.comp_fst _) hprev
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hchild
    have href_sum :
        (∑ v ∈ H.children k' u,
          noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount v : ℝ) * meanGradCoeff τ k (τ k') *
            ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val,
              ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x_ref q.1‖ ^ 2
              ∂(P₀.prod (loopSampleMeasure νk s.val))) =
        noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) * (prefixSteps τ (k + 1) : ℝ) *
          ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val,
            ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x_ref q.1‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure νk s.val)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
        ← H.deviceCount_succ_eq_sum_children k' u,
        show meanGradCoeff τ k (τ k') = meanGradCoeff τ k'.val (τ k') from rfl,
        meanGradCoeff_tau_eq_prefixSteps]
    have hsig_sum :
        (∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k') * μ ^ 2 * σ ^ 2) =
          (∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k')) *
            μ ^ 2 * σ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hgrad_sum :
        (∑ v ∈ H.children k' u, repairedDriftGradCoeff H q τ k k'.isLt v (τ k') * μ ^ 2 *
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) ≤
        supG * μ ^ 2 * ∑ v ∈ H.children k' u,
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hsup_v : repairedDriftGradCoeff H q τ k k'.isLt v (τ k') ≤ supG :=
        Finset.le_sup' (f := fun v ↦ repairedDriftGradCoeff H q τ k k'.isLt v (τ k')) hv
      let I_v := ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
          BlockNoise H τ R_g R_q k k'.isLt,
        blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
          (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
        ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
          (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))
      have hgs_nn : 0 ≤ μ ^ 2 * I_v :=
        mul_nonneg (sq_nonneg _)
          (integral_nonneg fun _ ↦ blockGradSq_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
      change repairedDriftGradCoeff H q τ k k'.isLt v (τ k') * μ ^ 2 * I_v ≤ supG * μ ^ 2 * I_v
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsup_v hgs_nn
    linarith [hchild, href_sum, hsig_sum, hgrad_sum]
  by_cases hm1 : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hbd_pull
      have href_nn : 0 ≤ noiseFactor N τ (k + 1) hk 0 * (H.deviceCount u : ℝ) *
          meanGradCoeff τ (k + 1) 0 * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ := by
        have := noiseFactor_nonneg τ (k + 1) hk 0; have := meanGradCoeff_nonneg τ (k + 1) 0
        have := integral_nonneg (μ := P₀) fun ω₀ ↦ sq_nonneg ‖x ω₀ - x_ref ω₀‖; positivity
      have hsig_nn : 0 ≤ repairedDriftSigmaCoeff H q τ (k + 1) hk u 0 * μ ^ 2 * σ ^ 2 := by
        have := repairedDriftSigmaCoeff_nonneg H hq τ (k + 1) hk u 0; positivity
      have hgs_nn : 0 ≤ ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          blockGradSq H τ μ g_loc Q gradF (k + 1) hk u 0 hm p.2 (x p.1) ∂(P₀.prod ν) :=
        integral_nonneg fun p ↦ blockGradSq_nonneg H τ μ g_loc Q gradF (k + 1) hk u 0 hm p.2
          (x p.1)
      have hgrad_nn : 0 ≤ repairedDriftGradCoeff H q τ (k + 1) hk u 0 * μ ^ 2 *
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u 0 hm p.2 (x p.1) ∂(P₀.prod ν) := by
        have := repairedDriftGradCoeff_nonneg H hq τ (k + 1) hk u 0; positivity
      dsimp only [ν] at hbd_pull hgrad_nn ⊢
      linarith
    · have h1 := hstep_s 0
      simp only [Fin.val_zero] at h1
      have hy0_eq :
          ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') 0,
            ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) 0 q.2 (x q.1) - x_ref q.1‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure νk 0)) =
          ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ := by
        simp_rw [runLoopSteps_zero]
        rw [integral_fun_fst (fun ω₀ ↦ ‖x ω₀ - x_ref ω₀‖ ^ 2), probReal_univ, one_smul]
      rw [hbd_pull, Fin.sum_univ_one]
      have hg1 : (∑ v ∈ H.children k' u,
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') 0) × BlockNoise H τ R_g R_q k k'.isLt,
            blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) 0 r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk 0)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) =
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u 1 hm p.2 (x p.1) ∂(P₀.prod ν) := by
        simpa only [Fin.sum_univ_one, Fin.val_zero] using hgs_sum_eq
      rw [hy0_eq, hg1] at h1
      have hnf_eq : noiseFactor N τ (k + 1) hk 1 * (H.deviceCount u : ℝ) *
            meanGradCoeff τ (k + 1) 1 =
          noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) := by
        rw [noiseFactor_succ, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, one_mul,
          meanGradCoeff_def, Nat.cast_one, one_mul]
      have hsig_eq : repairedDriftSigmaCoeff H q τ (k + 1) hk u 1 =
          ∑ v ∈ H.children k' u, repairedDriftSigmaCoeff H q τ k k'.isLt v (τ k') := by
        rw [repairedDriftSigmaCoeff_succ,
          driftLocalSigmaCoeff_eq_zero_of_le_one N q τ (k + 1) hk hm1, zero_add, Nat.cast_one,
          one_mul]
      have hgrad_eq : repairedDriftGradCoeff H q τ (k + 1) hk u 1 = supG := by
        rw [repairedDriftGradCoeff_succ,
          driftLocalGradCoeff_eq_zero_of_le_one H q τ (k + 1) hk u hm1, zero_add]
      rw [hnf_eq, hsig_eq, hgrad_eq]
      exact h1
  · have hterm_ys : ∀ s : Fin m,
        ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val,
            ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x_ref q.1‖ ^ 2
            ∂(P₀.prod (loopSampleMeasure νk s.val)) ≤
          (1 + 1 / (2 * (N : ℝ))) * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
            (1 + 2 * (N : ℝ)) *
              ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
                  noiseFactor N τ (k + 1) hk s.val * meanGradCoeff τ (k + 1) s.val +
                (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 *
                  ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
                    blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
                    ∂(P₀.prod ν)) := by
      intro s
      let Ps := P₀.prod (loopSampleMeasure νk s.val)
      have hprev := memLp_runLoopSteps_aggStep H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas
        hQ_comp (k := k') u s.val P₀ hx
      have hm_dx : MemLp (fun q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val ↦
          runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x q.1) 2 Ps :=
        hprev.sub (hx.comp_fst _)
      have hpt := integral_young_split_prod hN P₀ (loopSampleMeasure νk s.val) hxref hx hprev
      have hmp_p := (MeasurePreserving.id P₀).prod
        ((measurePreserving_loopSamplePrefix νk (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))).comp
          (measurePreserving_blockNoiseSuccEquiv H τ μ_g μ_q hk))
      have hpull_dx :
          ∫ q : Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val,
            ‖runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val q.2 (x q.1) - x q.1‖ ^ 2 ∂Ps =
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            ‖blockStep H τ μ g_loc Q (k + 1) hk u s.val (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm))
              p.2 (x p.1) - x p.1‖ ^ 2 ∂(P₀.prod ν) :=
        (mp_integral_comp_eq hmp_p (hm_dx.aestronglyMeasurable.norm.pow 2) fun p ↦ by
          rw [blockStep_succ, loopIntermediate_def]; rfl).symm
      have hsub := integral_prod_norm_blockStep_sub_sq_le H τ μ g_loc Q μ_g μ_q hF hg_meas hg_mem
        hg_var hQ_meas hQ_comp hg_unbiased hq (k + 1) hk u s.val
        (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) hx
      have hgs_mono :
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u s.val
              (Nat.le_of_lt (lt_of_lt_of_le s.isLt hm)) p.2 (x p.1) ∂(P₀.prod ν) ≤
          ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
            blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν) :=
        integral_mono
          (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp (k + 1) hk
            u s.val _ hx)
          (integrable_blockGradSq H τ μ g_loc Q hF hg_meas hg_mem hg_var hQ_meas hQ_comp (k + 1) hk
            u m hm hx)
          fun p ↦ blockGradSq_mono H τ μ g_loc Q gradF (k + 1) hk u s.isLt.le hm p.2 (x p.1)
      have hcoeff_nn : 0 ≤ (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
          repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 := by
        have := meanGradCoeff_nonneg τ (k + 1) s.val
        have := repairedVarCoeff_nonneg H hq τ (k + 1) hk u s.val; positivity
      have hsub2 := hsub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgs_mono hcoeff_nn))
      rw [hpull_dx] at hpt
      exact hpt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub2 (by positivity)))
    have hsum_all := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) ↦ by
      have hnf_k_nn : 0 ≤ noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
          (prefixSteps τ (k + 1) : ℝ) := by
        have := noiseFactor_nonneg τ k k'.isLt (τ k'); positivity
      exact (hstep_s s).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hterm_ys s)
        hnf_k_nn) le_rfl) le_rfl)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    have hgs_fac : (∑ s : Fin m, supG * μ ^ 2 * ∑ v ∈ H.children k' u,
          ∫ r : (Ω₀ × LoopSample (StepNoise H τ R_g R_q k') s.val) ×
              BlockNoise H τ R_g R_q k k'.isLt,
            blockGradSq H τ μ g_loc Q gradF k k'.isLt v (τ k') le_rfl r.2
              (runLoopSteps (aggStep H τ μ g_loc Q k' u) s.val r.1.2 (x r.1.1))
            ∂((P₀.prod (loopSampleMeasure νk s.val)).prod
              (blockNoiseMeasure H τ μ_g μ_q k k'.isLt))) =
        supG * μ ^ 2 * ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
          blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν) := by
      rw [← Finset.mul_sum, hgs_sum_eq]
    rw [hgs_fac] at hsum_all
    have href_eq :
        (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) *
            ((1 + 1 / (2 * (N : ℝ))) * ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀)) =
          noiseFactor N τ (k + 1) hk m * (H.deviceCount u : ℝ) * meanGradCoeff τ (k + 1) m *
            ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, noiseFactor_succ,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm1, meanGradCoeff_def]
      ring
    have hsig_le :
        (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
                noiseFactor N τ (k + 1) hk s.val * meanGradCoeff τ (k + 1) s.val))) ≤
          driftLocalSigmaCoeff N q τ (k + 1) hk m * μ ^ 2 * σ ^ 2 := by
      have hu_ne := H.cast_deviceCount_ne_zero u
      have hterm : ∀ s : Fin m,
          noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
              (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
                ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
                  noiseFactor N τ (k + 1) hk s.val * meanGradCoeff τ (k + 1) s.val)) ≤
            4 * (1 + 2 * (N : ℝ)) * quantProd q (k + 1) *
              ((prefixSteps τ (k + 1) : ℝ) ^ 2 * (s.val : ℝ)) * μ ^ 2 * σ ^ 2 := fun s ↦ by
        have hnf1 := noiseFactor_le_two τ hN k k'.isLt (τ k')
        have hnf2 := noiseFactor_le_two τ hN (k + 1) hk s.val
        have hnf12 : noiseFactor N τ k k'.isLt (τ k') * noiseFactor N τ (k + 1) hk s.val ≤ 4 := by
          have := noiseFactor_nonneg τ (k + 1) hk s.val
          nlinarith
        have hqp := quantProd_nonneg hq (k + 1)
        have hnn : 0 ≤ (1 + 2 * (N : ℝ)) * quantProd q (k + 1) *
            ((prefixSteps τ (k + 1) : ℝ) ^ 2 * (s.val : ℝ)) * μ ^ 2 * σ ^ 2 := by positivity
        have heq_l : noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
              (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
                ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
                  noiseFactor N τ (k + 1) hk s.val * meanGradCoeff τ (k + 1) s.val)) =
            (noiseFactor N τ k k'.isLt (τ k') * noiseFactor N τ (k + 1) hk s.val) *
              ((1 + 2 * (N : ℝ)) * quantProd q (k + 1) *
                ((prefixSteps τ (k + 1) : ℝ) ^ 2 * (s.val : ℝ)) * μ ^ 2 * σ ^ 2) := by
          rw [meanGradCoeff_def]; field_simp [hu_ne]
        rw [heq_l]
        exact (mul_le_mul_of_nonneg_right hnf12 hnn).trans_eq (by ring)
      refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_fin_val_eq_mul_pred, driftLocalSigmaCoeff_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
    have hgrad_le :
        (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 *
                ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
                  blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
                  ∂(P₀.prod ν)))) ≤
          driftLocalGradCoeff H q τ (k + 1) hk u m * μ ^ 2 *
            ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
              blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν) := by
      have hu_ne := H.cast_deviceCount_ne_zero u
      let I := ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
        blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1) ∂(P₀.prod ν)
      have hgs_nn : 0 ≤ μ ^ 2 * I :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦
          blockGradSq_nonneg H τ μ g_loc Q gradF (k + 1) hk u m hm _ _)
      have hterm_c : ∀ s : Fin m,
          noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
              (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
                (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2)) ≤
            2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ (k + 1) : ℝ) *
              (meanGradCoeff τ (k + 1) s.val +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ)) := fun s ↦ by
        have hnf := noiseFactor_le_two τ hN k k'.isLt (τ k')
        have hnn : 0 ≤ (1 + 2 * (N : ℝ)) * (prefixSteps τ (k + 1) : ℝ) *
            (meanGradCoeff τ (k + 1) s.val +
              repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ)) := by
          have := meanGradCoeff_nonneg τ (k + 1) s.val
          have := repairedVarCoeff_nonneg H hq τ (k + 1) hk u s.val; positivity
        have heq_l : noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
              (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
                (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2)) =
            noiseFactor N τ k k'.isLt (τ k') *
              ((1 + 2 * (N : ℝ)) * (prefixSteps τ (k + 1) : ℝ) *
                (meanGradCoeff τ (k + 1) s.val +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ))) := by
          field_simp [hu_ne]
        rw [heq_l]
        exact (mul_le_mul_of_nonneg_right hnf hnn).trans_eq (by ring)
      have hfac_l :
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) *
                μ ^ 2 * I))) =
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2))) *
            (μ ^ 2 * I) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hsum_c :
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
              (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
                (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2))) ≤
            2 * (1 + 2 * (N : ℝ)) * (prefixSteps τ (k + 1) : ℝ) *
              ∑ s : Fin m, (meanGradCoeff τ (k + 1) s.val +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ ↦ hterm_c s
      change (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) *
                μ ^ 2 * I))) ≤
        driftLocalGradCoeff H q τ (k + 1) hk u m * μ ^ 2 * I
      rw [hfac_l, driftLocalGradCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
      exact (mul_le_mul_of_nonneg_right hsum_c hgs_nn).trans_eq (mul_assoc _ _ _).symm
    have hsplit_s :
        (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 1 / (2 * (N : ℝ))) *
                ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀ +
              (1 + 2 * (N : ℝ)) * ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) *
                  quantProd q (k + 1) * noiseFactor N τ (k + 1) hk s.val *
                  meanGradCoeff τ (k + 1) s.val +
                (meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                  repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 *
                  ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
                    blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
                    ∂(P₀.prod ν)))) =
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 1 / (2 * (N : ℝ))) *
              ∫ ω₀, ‖x ω₀ - x_ref ω₀‖ ^ 2 ∂P₀)) +
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((μ ^ 2 * σ ^ 2 / (H.deviceCount u : ℝ)) * quantProd q (k + 1) *
                noiseFactor N τ (k + 1) hk s.val * meanGradCoeff τ (k + 1) s.val))) +
          (∑ s : Fin m, noiseFactor N τ k k'.isLt (τ k') * (H.deviceCount u : ℝ) *
            (prefixSteps τ (k + 1) : ℝ) * ((1 + 2 * (N : ℝ)) *
              ((meanGradCoeff τ (k + 1) s.val / (H.deviceCount u : ℝ) +
                repairedVarCoeff H q τ (k + 1) hk u s.val / (H.deviceCount u : ℝ) ^ 2) * μ ^ 2 *
                ∫ p : Ω₀ × BlockNoise H τ R_g R_q (k + 1) hk,
                  blockGradSq H τ μ g_loc Q gradF (k + 1) hk u m hm p.2 (x p.1)
                  ∂(P₀.prod ν)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [repairedDriftSigmaCoeff_succ, repairedDriftGradCoeff_succ]
    dsimp only [ν, k', supG] at hbd_pull hsum_all href_eq hsig_le hgrad_le hsplit_s ⊢
    linarith [hbd_pull, hsum_all, href_eq, hsig_le, hgrad_le, hsplit_s]

end DriftAssumptions

end

end DriftBounds

end Papers.arxiv_2505_08145
