module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09904.Architecture
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.Variance

/-!
# Stability of Transformers under Layer Normalization: Forward Growth Bounds

This module formalizes the forward hidden-state growth analysis of Pre-LN and Peri-LN Transformers
from Kelvin Kan et al., *Stability of Transformers under Layer Normalization*
(`arXiv:2510.09904v2`), together with the `Δt`-scaled residual step generalizations:

1. **Frobenius matrix bounds (`frobenius_norm_mul_le`, `attnWeightsMat_frobenius_le`,
   `rmsNormMat_frobenius_le`, `rmsNormMat_frobenius_le_mul_of_col_ge`)**: Frobenius norm
   submultiplicativity via Cauchy-Schwarz, the `√n` Frobenius bound on column-stochastic attention
   weight matrices, and both unconditional and column-lower-bounded Frobenius estimates for
   unregularized RMSNorm.
2. **Repaired Pre-LN growth bounds (`preLNRMS1HStep`, `preLNRMS1HRollout`, `preLNRMS1HPrefix`,
   `preLNRMS1HRollout_frobenius_le`, `preLNRMS1HRollout_meanAbs_le`,
   `preLNRMS1HRollout_frobenius_le_add`, `preLNRMS1HRollout_meanAbs_le_add`)**: the simplified
   single-head RMSNorm Pre-LN attention rollout, the repaired multiplicative exponential bound
   incorporating the missing `√d` factor from `RMS(x) = ‖x‖₂ / √d` and an explicit uniform column
   norm lower bound `0 < c_min`, and an unconditional additive linear-in-depth bound valid for all
   inputs including arbitrarily small `X_0`.
3. **Peri-LN sublayer bounds and controlled discrete growth (`layerNormMat_frobenius_le`,
   `periLNAttn_frobenius_le`, `periLNFFN_frobenius_le`, `periLNRolloutScaled_frobenius_le`,
   `periLNRolloutScaled_meanAbs_le`, `periLNRolloutScaled_entryVar_le`,
   `periLNRollout_frobenius_le`, `periLNRollout_meanAbs_le`, `periLNRollout_entryVar_le`)**:
   uniform `√(n d)(γ_max + β_max)` Frobenius bounds on Peri-LN sublayers for every `0 ≤ eps`,
   linear growth of `meanAbs`, and quadratic growth of `entryVar`, for both `Δt`-scaled and
   standard (`Δt = 1`) Peri-LN rollouts.
4. **Measurability, continuity, and datawise variance (`measurable_periLNRolloutScaled`,
   `continuous_periLNRolloutScaled`, `periLNRolloutScaled_datawise_variance_le`,
   `periLNRollout_datawise_variance_le`)**: Borel measurability for any `eps` and measurable
   activation, continuity for `0 < eps` and continuous activation, quadratic-in-depth upper bounds
   on entrywise datawise variance `ProbabilityTheory.variance`, and non-degenerate concrete
   instantiations (`exists_nondegenerate_periLN_growth_bounds`,
   `exists_nondegenerate_preLN_growth_bounds`).

## Main declarations

- `Papers.«arxiv-2510.09904».frobenius_norm_mul_le`,
  `Papers.«arxiv-2510.09904».attnWeightsMat_frobenius_le`,
  `Papers.«arxiv-2510.09904».rmsNormMat_frobenius_le`,
  `Papers.«arxiv-2510.09904».rmsNormMat_frobenius_le_mul_of_col_ge`.
- `Papers.«arxiv-2510.09904».preLNRMS1HStep`,
  `Papers.«arxiv-2510.09904».preLNRMS1HRollout`,
  `Papers.«arxiv-2510.09904».preLNRMS1HPrefix`,
  `Papers.«arxiv-2510.09904».preLNRMS1HRollout_frobenius_le`,
  `Papers.«arxiv-2510.09904».preLNRMS1HRollout_meanAbs_le`,
  `Papers.«arxiv-2510.09904».preLNRMS1HRollout_frobenius_le_add`,
  `Papers.«arxiv-2510.09904».preLNRMS1HRollout_meanAbs_le_add`.
- `Papers.«arxiv-2510.09904».layerNormMat_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNAttn_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNFFN_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_meanAbs_le`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_entryVar_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_frobenius_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_meanAbs_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_entryVar_le`.
- `Papers.«arxiv-2510.09904».measurable_periLNRolloutScaled`,
  `Papers.«arxiv-2510.09904».continuous_periLNRolloutScaled`,
  `Papers.«arxiv-2510.09904».periLNRolloutScaled_datawise_variance_le`,
  `Papers.«arxiv-2510.09904».periLNRollout_datawise_variance_le`,
  `Papers.«arxiv-2510.09904».exists_nondegenerate_periLN_growth_bounds`,
  `Papers.«arxiv-2510.09904».exists_nondegenerate_preLN_growth_bounds`.

## Source correspondence

- Section 3.2 `thm:PreLN_expo_growth` and Appendix G (`\label{eq:PreLN_Tran_sim}`):
  `preLNRMS1HStep`, `preLNRMS1HRollout`, `preLNRMS1HPrefix`,
  `preLNRMS1HRollout_frobenius_le`, `preLNRMS1HRollout_meanAbs_le`,
  `preLNRMS1HRollout_frobenius_le_add`, `preLNRMS1HRollout_meanAbs_le_add`.
- Section 3.3 `thm:linear_growth_discrete` (`\label{eq:linear_growth_discrete}`,
  `\label{eq:variance_entry_growth_discrete}`), Section 5 scaled residual steps, and Appendix I:
  `layerNormMat_frobenius_le`, `periLNAttn_frobenius_le`, `periLNFFN_frobenius_le`,
  `periLNRolloutScaled_frobenius_le`, `periLNRolloutScaled_meanAbs_le`,
  `periLNRolloutScaled_entryVar_le`, `periLNRollout_frobenius_le`,
  `periLNRollout_meanAbs_le`, `periLNRollout_entryVar_le`.
- Section 3.3 `thm:datawise_variance` (`\label{eq:variance_across_data}`), Section 5 scaled
  residual steps, and Appendix I: `measurable_periLNRolloutScaled`,
  `periLNRolloutScaled_datawise_variance_le`, `periLNRollout_datawise_variance_le`.

-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal Matrix.Norms.Frobenius

/-! ### Frobenius Matrix, Softmax, and RMSNorm Bounds -/

section FrobeniusBounds

/-- Frobenius norm submultiplicativity `‖A * B‖ ≤ ‖A‖ * ‖B‖` via Cauchy-Schwarz. -/
theorem frobenius_norm_mul_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, mul_pow,
      frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    have hcs (r : Fin l) (j : Fin n) :
        (A * B) r j ^ 2 ≤ (∑ s : Fin m, A r s ^ 2) * ∑ s : Fin m, B s j ^ 2 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ A r s) (fun s ↦ B s j)
    calc
      ∑ r : Fin l, ∑ j : Fin n, (A * B) r j ^ 2
        ≤ ∑ r : Fin l, ∑ j : Fin n,
            (∑ s : Fin m, A r s ^ 2) * ∑ s : Fin m, B s j ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ hcs r j
      _ = (∑ r : Fin l, ∑ s : Fin m, A r s ^ 2) * ∑ j : Fin n, ∑ s : Fin m, B s j ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ r : Fin l, ∑ s : Fin m, A r s ^ 2) * ∑ s : Fin m, ∑ j : Fin n, B s j ^ 2 := by
          congr 1; exact Finset.sum_comm
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg B))

/-- Frobenius norm bound `‖attnWeightsMat head Z‖ ≤ √n` for column-wise softmax weights. -/
theorem attnWeightsMat_frobenius_le {d k n : ℕ} (head : AttnHead d k)
    (Z : Matrix (Fin d) (Fin n) ℝ) : ‖attnWeightsMat head Z‖ ≤ Real.sqrt n := by
  by_cases hn : 0 < n
  · have hcol : ∀ j : Fin n, ∑ l : Fin n, colVec (attnWeightsMat head Z) j l ^ 2 ≤ 1 ^ 2 := by
      intro j
      calc
        ∑ l : Fin n, colVec (attnWeightsMat head Z) j l ^ 2
          = ∑ l : Fin n, attnWeightsMat head Z l j ^ 2 := rfl
        _ ≤ ∑ l : Fin n, attnWeightsMat head Z l j :=
            Finset.sum_le_sum fun l _ ↦ by
              rw [sq]
              exact mul_le_of_le_one_right (attnWeightsMat_nonneg head Z l j)
                (attnWeightsMat_le_one head Z l j)
        _ = 1 ^ 2 := by rw [sum_attnWeightsMat_col hn head Z j, one_pow]
    simpa only [mul_one] using frobenius_norm_le_of_colVec_sq_le (attnWeightsMat head Z)
      zero_le_one hcol
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hsq : ‖attnWeightsMat head Z‖ ^ 2 = 0 := by
      rw [frobenius_norm_sq_eq_sum_colVec]
      simp
    have h0 : ‖attnWeightsMat head Z‖ = 0 := sq_eq_zero_iff.mp hsq
    rw [h0]
    simp

private lemma colVec_rmsNormMat_sq_sum_le {d n : ℕ} (γ : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    ∑ r : Fin d, colVec (rmsNormMat 0 γ X) j r ^ 2 ≤ (Real.sqrt d * vecMaxAbs γ) ^ 2 := by
  set x : Fin d → ℝ := colVec X j
  by_cases hx0 : ∑ r : Fin d, x r ^ 2 = 0
  · have hden : rmsNormDenom 0 x = 0 := by
      rw [rmsNormDenom_def, hx0, zero_div, add_zero, Real.sqrt_zero]
    have hsum : ∑ r : Fin d, colVec (rmsNormMat 0 γ X) j r ^ 2 = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [colVec_rmsNormMat, rmsNormVec_apply, hden, div_zero, mul_zero, sq_eq_zero_iff]
    rw [hsum]
    exact sq_nonneg _
  · have hx_pos : 0 < ∑ r : Fin d, x r ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hx0)
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
      subst hd_eq
      simp at hx0
    have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hden_sq : rmsNormDenom 0 x ^ 2 = (∑ r : Fin d, x r ^ 2) / d := by
      rw [sq_rmsNormDenom le_rfl, add_zero]
    have hden_sq_pos : 0 < rmsNormDenom 0 x ^ 2 := by
      rw [hden_sq]
      exact div_pos hx_pos hdR_pos
    have hterm (r : Fin d) :
        colVec (rmsNormMat 0 γ X) j r ^ 2 ≤
          vecMaxAbs γ ^ 2 * (x r ^ 2 / rmsNormDenom 0 x ^ 2) := by
      rw [colVec_rmsNormMat, rmsNormVec_apply, mul_pow, div_pow]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) hden_sq_pos.le)
      exact sq_le_sq' (abs_le.mp (vecMaxAbs_apply_le γ r)).1
        (abs_le.mp (vecMaxAbs_apply_le γ r)).2
    calc
      ∑ r : Fin d, colVec (rmsNormMat 0 γ X) j r ^ 2
        ≤ ∑ r : Fin d, vecMaxAbs γ ^ 2 * (x r ^ 2 / rmsNormDenom 0 x ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = vecMaxAbs γ ^ 2 * ((∑ r : Fin d, x r ^ 2) / rmsNormDenom 0 x ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = vecMaxAbs γ ^ 2 * d := by
          rw [hden_sq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hx_pos.ne']
      _ = (Real.sqrt d * vecMaxAbs γ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hdR_pos.le, mul_comm]

/-- Unconditional Frobenius bound `‖rmsNormMat 0 γ X‖ ≤ √(n * d) * vecMaxAbs γ`. -/
theorem rmsNormMat_frobenius_le {d n : ℕ} (γ : Fin d → ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖rmsNormMat 0 γ X‖ ≤ Real.sqrt (n * d) * vecMaxAbs γ := by
  have hC : 0 ≤ Real.sqrt d * vecMaxAbs γ :=
    mul_nonneg (Real.sqrt_nonneg d) (vecMaxAbs_nonneg γ)
  calc
    ‖rmsNormMat 0 γ X‖ ≤ Real.sqrt n * (Real.sqrt d * vecMaxAbs γ) :=
      frobenius_norm_le_of_colVec_sq_le (rmsNormMat 0 γ X) hC
        (colVec_rmsNormMat_sq_sum_le γ X)
    _ = Real.sqrt (n * d) * vecMaxAbs γ := by
      rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n)]

/-- Frobenius bound on `rmsNormMat 0 γ X` under a uniform column `ℓ²` lower bound `0 < c_min`. -/
theorem rmsNormMat_frobenius_le_mul_of_col_ge {d n : ℕ} (γ : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) {c_min : ℝ} (hc_pos : 0 < c_min)
    (hcol : ∀ j : Fin n, c_min ≤ Real.sqrt (∑ r : Fin d, colVec X j r ^ 2)) :
    ‖rmsNormMat 0 γ X‖ ≤ (Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖ := by
  by_cases hn : 0 < n
  · let j₀ : Fin n := ⟨0, hn⟩
    have hc_j₀ : c_min ≤ Real.sqrt (∑ r : Fin d, colVec X j₀ r ^ 2) := hcol j₀
    have hsum_j₀ : 0 < ∑ r : Fin d, colVec X j₀ r ^ 2 := by
      have hsq_pos : 0 < c_min ^ 2 := sq_pos_of_pos hc_pos
      have hle : c_min ^ 2 ≤ ∑ r : Fin d, colVec X j₀ r ^ 2 := by
        calc
          c_min ^ 2 ≤ Real.sqrt (∑ r : Fin d, colVec X j₀ r ^ 2) ^ 2 :=
            pow_le_pow_left₀ hc_pos.le hc_j₀ 2
          _ = ∑ r : Fin d, colVec X j₀ r ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact lt_of_lt_of_le hsq_pos hle
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
      subst hd_eq
      simp at hsum_j₀
    have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hC_nn : 0 ≤ Real.sqrt d * vecMaxAbs γ / c_min :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg d) (vecMaxAbs_nonneg γ)) hc_pos.le
    have hcol_sq (j : Fin n) :
        ∑ r : Fin d, colVec (rmsNormMat 0 γ X) j r ^ 2 ≤
          (Real.sqrt d * vecMaxAbs γ / c_min) ^ 2 * ∑ r : Fin d, colVec X j r ^ 2 := by
      set x : Fin d → ℝ := colVec X j
      have hle_sum : c_min ^ 2 ≤ ∑ r : Fin d, x r ^ 2 := by
        calc
          c_min ^ 2 ≤ Real.sqrt (∑ r : Fin d, x r ^ 2) ^ 2 :=
            pow_le_pow_left₀ hc_pos.le (hcol j) 2
          _ = ∑ r : Fin d, x r ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hden_ge : c_min ^ 2 / d ≤ rmsNormDenom 0 x ^ 2 := by
        rw [sq_rmsNormDenom le_rfl, add_zero]
        exact div_le_div_of_nonneg_right hle_sum hdR_pos.le
      have hden_min_pos : 0 < c_min ^ 2 / d := div_pos (sq_pos_of_pos hc_pos) hdR_pos
      have hden_pos : 0 < rmsNormDenom 0 x ^ 2 := lt_of_lt_of_le hden_min_pos hden_ge
      have hterm (r : Fin d) :
          colVec (rmsNormMat 0 γ X) j r ^ 2 ≤
            (Real.sqrt d * vecMaxAbs γ / c_min) ^ 2 * x r ^ 2 := by
        rw [colVec_rmsNormMat, rmsNormVec_apply, mul_pow, div_pow]
        have hγ_sq : γ r ^ 2 ≤ vecMaxAbs γ ^ 2 :=
          sq_le_sq' (abs_le.mp (vecMaxAbs_apply_le γ r)).1
            (abs_le.mp (vecMaxAbs_apply_le γ r)).2
        have hdiv : x r ^ 2 / rmsNormDenom 0 x ^ 2 ≤ x r ^ 2 / (c_min ^ 2 / d) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_min_pos hden_ge
        calc
          γ r ^ 2 * (x r ^ 2 / rmsNormDenom 0 x ^ 2)
            ≤ vecMaxAbs γ ^ 2 * (x r ^ 2 / (c_min ^ 2 / d)) :=
              mul_le_mul hγ_sq hdiv (div_nonneg (sq_nonneg _) hden_pos.le) (sq_nonneg _)
          _ = (Real.sqrt d * vecMaxAbs γ / c_min) ^ 2 * x r ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hdR_pos.le]
              field_simp [hc_pos.ne', hdR_pos.ne']
      calc
        ∑ r : Fin d, colVec (rmsNormMat 0 γ X) j r ^ 2
          ≤ ∑ r : Fin d, (Real.sqrt d * vecMaxAbs γ / c_min) ^ 2 * x r ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (Real.sqrt d * vecMaxAbs γ / c_min) ^ 2 * ∑ r : Fin d, x r ^ 2 := by
            rw [← Finset.mul_sum]
    have hsq : ‖rmsNormMat 0 γ X‖ ^ 2 ≤ ((Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_colVec, mul_pow, frobenius_norm_sq_eq_sum_colVec,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hcol_sq j
    exact le_of_sq_le_sq hsq (mul_nonneg hC_nn (norm_nonneg X))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have h0 : ‖rmsNormMat 0 γ X‖ = 0 := by
      have hsq : ‖rmsNormMat 0 γ X‖ ^ 2 = 0 := by
        rw [frobenius_norm_sq_eq_sum_colVec]
        simp
      exact sq_eq_zero_iff.mp hsq
    have hX0 : ‖X‖ = 0 := by
      have hsq : ‖X‖ ^ 2 = 0 := by
        rw [frobenius_norm_sq_eq_sum_colVec]
        simp
      exact sq_eq_zero_iff.mp hsq
    rw [h0, hX0, mul_zero]

end FrobeniusBounds

/-! ### Pre-LN Exponential Growth (Repaired Multiplicative and Unconditional Additive Bounds) -/

section PreLNGrowth

/-- Single simplified single-head RMSNorm Pre-LN attention step
`X + selfAttnHead head (rmsNormMat 0 γ X)`. -/
noncomputable def preLNRMS1HStep {d k n : ℕ} (γ : Fin d → ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  X + selfAttnHead head (rmsNormMat 0 γ X)

/-- Definitional expansion of `preLNRMS1HStep`. -/
lemma preLNRMS1HStep_def {d k n : ℕ} (γ : Fin d → ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    preLNRMS1HStep γ head X = X + selfAttnHead head (rmsNormMat 0 γ X) := rfl

/-- Entrywise evaluation of `preLNRMS1HStep`. -/
@[simp, grind =]
lemma preLNRMS1HStep_apply {d k n : ℕ} (γ : Fin d → ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (r : Fin d) (j : Fin n) :
    preLNRMS1HStep γ head X r j = X r j + selfAttnHead head (rmsNormMat 0 γ X) r j := rfl

/-- Depth-`D` rollout of the simplified single-head RMSNorm Pre-LN attention model. -/
noncomputable def preLNRMS1HRollout {d k n : ℕ} :
    ∀ {D : ℕ}, (Fin D → Fin d → ℝ) → (Fin D → AttnHead d k) →
      Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ
  | 0, _, _, X0 => X0
  | D + 1, γs, heads, X0 =>
      preLNRMS1HStep (γs (Fin.last D)) (heads (Fin.last D))
        (preLNRMS1HRollout (fun i : Fin D ↦ γs i.castSucc)
          (fun i : Fin D ↦ heads i.castSucc) X0)

/-- Base case `D = 0` for `preLNRMS1HRollout`. -/
@[simp, grind =]
lemma preLNRMS1HRollout_zero {d k n : ℕ} (γs : Fin 0 → Fin d → ℝ)
    (heads : Fin 0 → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRMS1HRollout γs heads X0 = X0 := rfl

/-- Inductive step `D + 1` for `preLNRMS1HRollout`. -/
lemma preLNRMS1HRollout_succ {d k n D : ℕ} (γs : Fin (D + 1) → Fin d → ℝ)
    (heads : Fin (D + 1) → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRMS1HRollout γs heads X0 =
      preLNRMS1HStep (γs (Fin.last D)) (heads (Fin.last D))
        (preLNRMS1HRollout (fun i : Fin D ↦ γs i.castSucc)
          (fun i : Fin D ↦ heads i.castSucc) X0) := rfl

/-- Prefix rollout state of `preLNRMS1HRollout` after `m ≤ D` layers. -/
noncomputable def preLNRMS1HPrefix {d k n D : ℕ} (γs : Fin D → Fin d → ℝ)
    (heads : Fin D → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (m : ℕ) (hm : m ≤ D) : Matrix (Fin d) (Fin n) ℝ :=
  preLNRMS1HRollout (fun t : Fin m ↦ γs (Fin.castLE hm t))
    (fun t : Fin m ↦ heads (Fin.castLE hm t)) X0

/-- Definitional expansion of `preLNRMS1HPrefix`. -/
lemma preLNRMS1HPrefix_def {d k n D : ℕ} (γs : Fin D → Fin d → ℝ)
    (heads : Fin D → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (m : ℕ) (hm : m ≤ D) :
    preLNRMS1HPrefix γs heads X0 m hm =
      preLNRMS1HRollout (fun t : Fin m ↦ γs (Fin.castLE hm t))
        (fun t : Fin m ↦ heads (Fin.castLE hm t)) X0 := rfl

/-- Base case `m = 0` for `preLNRMS1HPrefix`. -/
@[simp, grind =]
lemma preLNRMS1HPrefix_zero {d k n D : ℕ} (γs : Fin D → Fin d → ℝ)
    (heads : Fin D → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (h0 : 0 ≤ D) :
    preLNRMS1HPrefix γs heads X0 0 h0 = X0 := rfl

/-- Inductive step `m + 1 ≤ D` for `preLNRMS1HPrefix`. -/
lemma preLNRMS1HPrefix_succ {d k n D : ℕ} (γs : Fin D → Fin d → ℝ)
    (heads : Fin D → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ)
    (m : ℕ) (hm : m + 1 ≤ D) :
    preLNRMS1HPrefix γs heads X0 (m + 1) hm =
      preLNRMS1HStep (γs ⟨m, hm⟩) (heads ⟨m, hm⟩)
        (preLNRMS1HPrefix γs heads X0 m (Nat.le_of_lt hm)) := by
  rw [preLNRMS1HPrefix_def, preLNRMS1HRollout_succ, preLNRMS1HPrefix_def]
  have hlast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := Fin.ext rfl
  simp only [hlast, Fin.castLE_castSucc]

/-- Full-depth prefix `m = D` recovers `preLNRMS1HRollout`. -/
@[simp, grind =]
lemma preLNRMS1HPrefix_self {d k n D : ℕ} (γs : Fin D → Fin d → ℝ)
    (heads : Fin D → AttnHead d k) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    preLNRMS1HPrefix γs heads X0 D le_rfl = preLNRMS1HRollout γs heads X0 := by
  simp only [preLNRMS1HPrefix_def, Fin.castLE_rfl, id_eq]

private lemma selfAttnHead_frobenius_le_add {d k n : ℕ} (γ : Fin d → ℝ)
    (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖selfAttnHead head (rmsNormMat 0 γ X)‖ ≤
      Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ := by
  set Z : Matrix (Fin d) (Fin n) ℝ := rmsNormMat 0 γ X
  set A : Matrix (Fin n) (Fin n) ℝ := attnWeightsMat head Z
  have hZA : ‖Z * A‖ ≤ Real.sqrt (n * d) * vecMaxAbs γ := by
    by_cases hn : 0 < n
    · have hC : 0 ≤ Real.sqrt d * vecMaxAbs γ :=
        mul_nonneg (Real.sqrt_nonneg d) (vecMaxAbs_nonneg γ)
      have hcol : ∀ j : Fin n,
          ∑ r : Fin d, colVec (Z * A) j r ^ 2 ≤ (Real.sqrt d * vecMaxAbs γ) ^ 2 := by
        intro j
        set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (colVec (Z * A) j)
        have hu_eq : u = ∑ l : Fin n, A l j • WithLp.toLp 2 (colVec Z l) := by
          ext r
          rw [PiLp.toLp_apply, colVec_apply, Matrix.mul_apply, WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, colVec_apply, mul_comm]
        have hnorm_u : ‖u‖ ≤ Real.sqrt d * vecMaxAbs γ := by
          calc
            ‖u‖ = ‖∑ l : Fin n, A l j • WithLp.toLp 2 (colVec Z l)‖ := by rw [hu_eq]
            _ ≤ ∑ l : Fin n, ‖A l j • WithLp.toLp 2 (colVec Z l)‖ := norm_sum_le _ _
            _ = ∑ l : Fin n, A l j * ‖WithLp.toLp 2 (colVec Z l)‖ :=
                Finset.sum_congr rfl fun l _ ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (attnWeightsMat_nonneg head Z l j)]
            _ ≤ ∑ l : Fin n, A l j * (Real.sqrt d * vecMaxAbs γ) := by
                refine Finset.sum_le_sum fun l _ ↦
                  mul_le_mul_of_nonneg_left ?_ (attnWeightsMat_nonneg head Z l j)
                rw [EuclideanSpace.norm_eq]
                simp only [Real.norm_eq_abs, sq_abs]
                calc
                  Real.sqrt (∑ r : Fin d, colVec Z l r ^ 2)
                    ≤ Real.sqrt ((Real.sqrt d * vecMaxAbs γ) ^ 2) :=
                      Real.sqrt_le_sqrt (colVec_rmsNormMat_sq_sum_le γ X l)
                  _ = Real.sqrt d * vecMaxAbs γ := Real.sqrt_sq hC
            _ = (∑ l : Fin n, A l j) * (Real.sqrt d * vecMaxAbs γ) := by
                rw [← Finset.sum_mul]
            _ = Real.sqrt d * vecMaxAbs γ := by
                rw [sum_attnWeightsMat_col hn head Z j, one_mul]
        have hsq : ∑ r : Fin d, colVec (Z * A) j r ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
          simp [u, sq_abs]
        rw [hsq]
        exact pow_le_pow_left₀ (norm_nonneg u) hnorm_u 2
      calc
        ‖Z * A‖ ≤ Real.sqrt n * (Real.sqrt d * vecMaxAbs γ) :=
          frobenius_norm_le_of_colVec_sq_le (Z * A) hC hcol
        _ = Real.sqrt (n * d) * vecMaxAbs γ := by
          rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n)]
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have h0 : ‖Z * A‖ = 0 := by
        have hsq : ‖Z * A‖ ^ 2 = 0 := by
          rw [frobenius_norm_sq_eq_sum_colVec]
          simp
        exact sq_eq_zero_iff.mp hsq
      rw [h0]
      simp
  rw [selfAttnHead_def, Matrix.mul_assoc (head.W * head.V) Z A]
  calc
    ‖(head.W * head.V) * (Z * A)‖ ≤ ‖head.W * head.V‖ * ‖Z * A‖ :=
      frobenius_norm_mul_le _ _
    _ ≤ ‖head.W * head.V‖ * (Real.sqrt (n * d) * vecMaxAbs γ) :=
      mul_le_mul_of_nonneg_left hZA (norm_nonneg _)
    _ = Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ := by ring

private lemma preLNRMS1HStep_frobenius_le_add {d k n : ℕ} (γ : Fin d → ℝ)
    (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖preLNRMS1HStep γ head X‖ ≤
      ‖X‖ + Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ := by
  rw [preLNRMS1HStep_def]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (selfAttnHead_frobenius_le_add γ head X))

private lemma preLNRMS1HStep_frobenius_le_mul {d k n : ℕ} (γ : Fin d → ℝ)
    (head : AttnHead d k) (X : Matrix (Fin d) (Fin n) ℝ) {c_min : ℝ}
    (hc_pos : 0 < c_min)
    (hcol : ∀ j : Fin n, c_min ≤ Real.sqrt (∑ r : Fin d, colVec X j r ^ 2)) :
    ‖preLNRMS1HStep γ head X‖ ≤
      (1 + Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ := by
  have hZ : ‖rmsNormMat 0 γ X‖ ≤ (Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖ :=
    rmsNormMat_frobenius_le_mul_of_col_ge γ X hc_pos hcol
  have hA : ‖attnWeightsMat head (rmsNormMat 0 γ X)‖ ≤ Real.sqrt n :=
    attnWeightsMat_frobenius_le head (rmsNormMat 0 γ X)
  have hmul1 : ‖head.W * head.V * rmsNormMat 0 γ X‖ ≤
      ‖head.W * head.V‖ * ‖rmsNormMat 0 γ X‖ :=
    frobenius_norm_mul_le (head.W * head.V) (rmsNormMat 0 γ X)
  have hmul2 : ‖head.W * head.V * rmsNormMat 0 γ X‖ ≤
      ‖head.W * head.V‖ * ((Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖) :=
    hmul1.trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg (head.W * head.V)))
  have hmul3 : ‖selfAttnHead head (rmsNormMat 0 γ X)‖ ≤
      ‖head.W * head.V * rmsNormMat 0 γ X‖ * ‖attnWeightsMat head (rmsNormMat 0 γ X)‖ := by
    rw [selfAttnHead_def]
    exact frobenius_norm_mul_le (head.W * head.V * rmsNormMat 0 γ X)
      (attnWeightsMat head (rmsNormMat 0 γ X))
  have hbound_nn : 0 ≤ ‖head.W * head.V‖ * ((Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖) :=
    mul_nonneg (norm_nonneg _)
      (mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg d) (vecMaxAbs_nonneg γ))
        hc_pos.le) (norm_nonneg X))
  have hattn : ‖selfAttnHead head (rmsNormMat 0 γ X)‖ ≤
      (Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ := by
    calc
      ‖selfAttnHead head (rmsNormMat 0 γ X)‖
        ≤ ‖head.W * head.V * rmsNormMat 0 γ X‖ * ‖attnWeightsMat head (rmsNormMat 0 γ X)‖ :=
          hmul3
      _ ≤ (‖head.W * head.V‖ * ((Real.sqrt d * vecMaxAbs γ / c_min) * ‖X‖)) * Real.sqrt n :=
          mul_le_mul hmul2 hA (norm_nonneg _) hbound_nn
      _ = (Real.sqrt n * Real.sqrt d * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ := by ring
      _ = (Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
  rw [preLNRMS1HStep_def]
  calc
    ‖X + selfAttnHead head (rmsNormMat 0 γ X)‖
      ≤ ‖X‖ + ‖selfAttnHead head (rmsNormMat 0 γ X)‖ := norm_add_le _ _
    _ ≤ ‖X‖ + (Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ :=
        add_le_add le_rfl hattn
    _ = (1 + Real.sqrt (n * d) * vecMaxAbs γ * ‖head.W * head.V‖ / c_min) * ‖X‖ := by ring

/-- Repaired multiplicative exponential Frobenius norm bound for the simplified single-head RMSNorm
Pre-LN rollout under an explicit uniform column `ℓ²` lower bound `0 < c_min`. -/
theorem preLNRMS1HRollout_frobenius_le {d k n D : ℕ}
    (γs : Fin D → Fin d → ℝ) (heads : Fin D → AttnHead d k)
    (X0 : Matrix (Fin d) (Fin n) ℝ) {c_min γ_max W_max : ℝ}
    (hc_pos : 0 < c_min)
    (hcol : ∀ (i : Fin D) (j : Fin n),
      c_min ≤ Real.sqrt (∑ r : Fin d,
        colVec (preLNRMS1HPrefix γs heads X0 i.val i.isLt.le) j r ^ 2))
    (hγ : ∀ i : Fin D, vecMaxAbs (γs i) ≤ γ_max)
    (hW : ∀ i : Fin D, ‖(heads i).W * (heads i).V‖ ≤ W_max) :
    ‖preLNRMS1HRollout γs heads X0‖ ≤
      (1 + Real.sqrt (n * d) * γ_max * W_max / c_min) ^ D * ‖X0‖ := by
  set C : ℝ := Real.sqrt (n * d) * γ_max * W_max / c_min
  have hpref : ∀ (m : ℕ) (hm : m ≤ D),
      ‖preLNRMS1HPrefix γs heads X0 m hm‖ ≤ (1 + C) ^ m * ‖X0‖ := by
    intro m
    induction m with
    | zero =>
        intro hm
        rw [preLNRMS1HPrefix_zero, pow_zero, one_mul]
    | succ m ih =>
        intro hm
        let i : Fin D := ⟨m, hm⟩
        have hγ_nn : 0 ≤ γ_max := (vecMaxAbs_nonneg (γs i)).trans (hγ i)
        have hW_nn : 0 ≤ W_max := (norm_nonneg ((heads i).W * (heads i).V)).trans (hW i)
        have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) hγ_nn) hW_nn) hc_pos.le
        have h1C_nn : 0 ≤ 1 + C := by linarith
        have hstep_loc :
            ‖preLNRMS1HStep (γs i) (heads i)
                (preLNRMS1HPrefix γs heads X0 m (Nat.le_of_lt hm))‖ ≤
              (1 + Real.sqrt (n * d) * vecMaxAbs (γs i) * ‖(heads i).W * (heads i).V‖ / c_min) *
                ‖preLNRMS1HPrefix γs heads X0 m (Nat.le_of_lt hm)‖ :=
          preLNRMS1HStep_frobenius_le_mul (γs i) (heads i) _ hc_pos (hcol i)
        have hcoeff_le :
            Real.sqrt (n * d) * vecMaxAbs (γs i) * ‖(heads i).W * (heads i).V‖ / c_min ≤ C := by
          refine div_le_div_of_nonneg_right ?_ hc_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hγ i) (Real.sqrt_nonneg _)) (hW i)
            (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hγ_nn)
        have hih := ih (Nat.le_of_lt hm)
        rw [preLNRMS1HPrefix_succ]
        calc
          ‖preLNRMS1HStep (γs i) (heads i)
              (preLNRMS1HPrefix γs heads X0 m (Nat.le_of_lt hm))‖
            ≤ (1 + C) * ‖preLNRMS1HPrefix γs heads X0 m (Nat.le_of_lt hm)‖ :=
              hstep_loc.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoeff_le)
                (norm_nonneg _))
          _ ≤ (1 + C) * ((1 + C) ^ m * ‖X0‖) := mul_le_mul_of_nonneg_left hih h1C_nn
          _ = (1 + C) ^ (m + 1) * ‖X0‖ := by ring
  simpa only [preLNRMS1HPrefix_self] using hpref D le_rfl

/-- Repaired multiplicative exponential bound on `meanAbs` for the simplified single-head RMSNorm
Pre-LN rollout when `0 < n` and `0 < d`. -/
theorem preLNRMS1HRollout_meanAbs_le {d k n D : ℕ} (hn : 0 < n) (hd : 0 < d)
    (γs : Fin D → Fin d → ℝ) (heads : Fin D → AttnHead d k)
    (X0 : Matrix (Fin d) (Fin n) ℝ) {c_min γ_max W_max : ℝ}
    (hc_pos : 0 < c_min)
    (hcol : ∀ (i : Fin D) (j : Fin n),
      c_min ≤ Real.sqrt (∑ r : Fin d,
        colVec (preLNRMS1HPrefix γs heads X0 i.val i.isLt.le) j r ^ 2))
    (hγ : ∀ i : Fin D, vecMaxAbs (γs i) ≤ γ_max)
    (hW : ∀ i : Fin D, ‖(heads i).W * (heads i).V‖ ≤ W_max) :
    meanAbs (preLNRMS1HRollout γs heads X0) ≤
      (1 + Real.sqrt (n * d) * γ_max * W_max / c_min) ^ D / Real.sqrt (n * d) * ‖X0‖ := by
  have hF := preLNRMS1HRollout_frobenius_le γs heads X0 hc_pos hcol hγ hW
  calc
    meanAbs (preLNRMS1HRollout γs heads X0)
      ≤ ‖preLNRMS1HRollout γs heads X0‖ / Real.sqrt (n * d) :=
        meanAbs_le_frobenius_div_sqrt hd hn _
    _ ≤ ((1 + Real.sqrt (n * d) * γ_max * W_max / c_min) ^ D * ‖X0‖) / Real.sqrt (n * d) :=
        div_le_div_of_nonneg_right hF (Real.sqrt_nonneg _)
    _ = (1 + Real.sqrt (n * d) * γ_max * W_max / c_min) ^ D / Real.sqrt (n * d) * ‖X0‖ := by
        rw [mul_div_right_comm]

/-- Unconditional additive Frobenius bound for the simplified single-head RMSNorm Pre-LN rollout,
holding for every initial state `X0` without any column lower-bound hypothesis. -/
theorem preLNRMS1HRollout_frobenius_le_add {d k n D : ℕ}
    (γs : Fin D → Fin d → ℝ) (heads : Fin D → AttnHead d k)
    (X0 : Matrix (Fin d) (Fin n) ℝ) {γ_max W_max : ℝ}
    (hγ : ∀ i : Fin D, vecMaxAbs (γs i) ≤ γ_max)
    (hW : ∀ i : Fin D, ‖(heads i).W * (heads i).V‖ ≤ W_max) :
    ‖preLNRMS1HRollout γs heads X0‖ ≤ ‖X0‖ + (D : ℝ) * Real.sqrt (n * d) * γ_max * W_max := by
  induction D with
  | zero =>
      rw [preLNRMS1HRollout_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
  | succ D ih =>
      have hγ' : ∀ i : Fin D, vecMaxAbs (γs i.castSucc) ≤ γ_max := fun i ↦ hγ i.castSucc
      have hW' : ∀ i : Fin D, ‖(heads i.castSucc).W * (heads i.castSucc).V‖ ≤ W_max :=
        fun i ↦ hW i.castSucc
      have hih := ih (fun i ↦ γs i.castSucc) (fun i ↦ heads i.castSucc) hγ' hW'
      have hγ_last := hγ (Fin.last D)
      have hW_last := hW (Fin.last D)
      have hγ_nn : 0 ≤ γ_max := (vecMaxAbs_nonneg _).trans hγ_last
      have hstep := preLNRMS1HStep_frobenius_le_add (γs (Fin.last D)) (heads (Fin.last D))
        (preLNRMS1HRollout (fun i : Fin D ↦ γs i.castSucc)
          (fun i : Fin D ↦ heads i.castSucc) X0)
      have hterm : Real.sqrt (n * d) * vecMaxAbs (γs (Fin.last D)) *
          ‖(heads (Fin.last D)).W * (heads (Fin.last D)).V‖ ≤
          Real.sqrt (n * d) * γ_max * W_max :=
        mul_le_mul (mul_le_mul_of_nonneg_left hγ_last (Real.sqrt_nonneg _)) hW_last
          (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hγ_nn)
      rw [preLNRMS1HRollout_succ]
      calc
        ‖preLNRMS1HStep (γs (Fin.last D)) (heads (Fin.last D))
            (preLNRMS1HRollout (fun i : Fin D ↦ γs i.castSucc)
              (fun i : Fin D ↦ heads i.castSucc) X0)‖
          ≤ ‖preLNRMS1HRollout (fun i : Fin D ↦ γs i.castSucc)
                (fun i : Fin D ↦ heads i.castSucc) X0‖ +
              Real.sqrt (n * d) * γ_max * W_max :=
            hstep.trans (add_le_add le_rfl hterm)
        _ ≤ (‖X0‖ + (D : ℝ) * Real.sqrt (n * d) * γ_max * W_max) +
              Real.sqrt (n * d) * γ_max * W_max :=
            add_le_add hih le_rfl
        _ = ‖X0‖ + ((D + 1 : ℕ) : ℝ) * Real.sqrt (n * d) * γ_max * W_max := by
            push_cast; ring

/-- Unconditional additive bound on `meanAbs` for the simplified single-head RMSNorm Pre-LN rollout
when `0 < n` and `0 < d`. -/
theorem preLNRMS1HRollout_meanAbs_le_add {d k n D : ℕ} (hn : 0 < n) (hd : 0 < d)
    (γs : Fin D → Fin d → ℝ) (heads : Fin D → AttnHead d k)
    (X0 : Matrix (Fin d) (Fin n) ℝ) {γ_max W_max : ℝ}
    (hγ : ∀ i : Fin D, vecMaxAbs (γs i) ≤ γ_max)
    (hW : ∀ i : Fin D, ‖(heads i).W * (heads i).V‖ ≤ W_max) :
    meanAbs (preLNRMS1HRollout γs heads X0) ≤
      ‖X0‖ / Real.sqrt (n * d) + (D : ℝ) * γ_max * W_max := by
  have hnd_pos : 0 < Real.sqrt (n * d) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd))
  have hF := preLNRMS1HRollout_frobenius_le_add γs heads X0 hγ hW
  calc
    meanAbs (preLNRMS1HRollout γs heads X0)
      ≤ ‖preLNRMS1HRollout γs heads X0‖ / Real.sqrt (n * d) :=
        meanAbs_le_frobenius_div_sqrt hd hn _
    _ ≤ (‖X0‖ + (D : ℝ) * Real.sqrt (n * d) * γ_max * W_max) / Real.sqrt (n * d) :=
        div_le_div_of_nonneg_right hF hnd_pos.le
    _ = ‖X0‖ / Real.sqrt (n * d) + (D : ℝ) * γ_max * W_max := by
        rw [add_div]
        congr 1
        field_simp [hnd_pos.ne']

end PreLNGrowth

/-! ### Peri-LN Sublayer Bounds and Controlled Discrete Growth -/

section PeriLNGrowth

private lemma periLNBlockStepScaled_eq {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blk : PeriLNBlock d k H d_ff) (X : Matrix (Fin d) (Fin n) ℝ) :
    periLNBlockStepScaled dt eps blk X =
      (X + dt • periLNAttn eps blk X) +
        dt • periLNFFN eps blk (X + dt • periLNAttn eps blk X) := rfl

private lemma periLNRolloutScaled_zero_eq {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blocks : Fin 0 → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    periLNRolloutScaled dt eps blocks X0 = X0 := rfl

private lemma periLNRolloutScaled_succ_eq {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin (D + 1) → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    periLNRolloutScaled dt eps blocks X0 =
      periLNBlockStepScaled dt eps (blocks (Fin.last D))
        (periLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0) := rfl

/-- Uniform Frobenius norm bound `‖layerNormMat eps γ β Y‖ ≤ √(n * d) * (γ_max + β_max)` for
every `0 ≤ eps`. -/
theorem layerNormMat_frobenius_le {d n : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (γ β : Fin d → ℝ) {γ_max β_max : ℝ}
    (hγ : ∀ l : Fin d, |γ l| ≤ γ_max) (hβ : ∀ l : Fin d, |β l| ≤ β_max)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    ‖layerNormMat eps γ β Y‖ ≤ Real.sqrt (n * d) * (γ_max + β_max) := by
  by_cases hd : 0 < d
  · let l₀ : Fin d := ⟨0, hd⟩
    have hγ_nn : 0 ≤ γ_max := (abs_nonneg (γ l₀)).trans (hγ l₀)
    have hβ_nn : 0 ≤ β_max := (abs_nonneg (β l₀)).trans (hβ l₀)
    have hC_nn : 0 ≤ Real.sqrt d * (γ_max + β_max) :=
      mul_nonneg (Real.sqrt_nonneg d) (add_nonneg hγ_nn hβ_nn)
    have hcol (j : Fin n) :
        ∑ l : Fin d, colVec (layerNormMat eps γ β Y) j l ^ 2 ≤
          (Real.sqrt d * (γ_max + β_max)) ^ 2 := by
      set x : Fin d → ℝ := colVec Y j
      set u : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun l ↦ NeuralNetwork.layerNorm eps γ 0 x l)
      set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 β
      have hcol_eq : WithLp.toLp 2 (colVec (layerNormMat eps γ β Y) j) = u + v := by
        ext l
        change NeuralNetwork.layerNorm eps γ β x l = NeuralNetwork.layerNorm eps γ 0 x l + β l
        rw [NeuralNetwork.layerNorm_apply, NeuralNetwork.layerNorm_apply, Pi.zero_apply, add_zero]
      have hunit_sq : ∑ l : Fin d, (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 ≤ (d : ℝ) := by
        simpa only [Pi.zero_apply, sub_zero, Pi.one_apply, one_pow, div_one] using
          closedEllipsoid_mem_of_layerNorm_reg heps (γ := (1 : Fin d → ℝ)) (β := 0) (x := x)
            (fun _ ↦ one_ne_zero)
      have hu_norm : ‖u‖ ≤ Real.sqrt d * γ_max := by
        rw [EuclideanSpace.norm_eq]
        have hsum_u : ∑ l : Fin d, ‖u l‖ ^ 2 ≤ (Real.sqrt d * γ_max) ^ 2 := by
          calc
            ∑ l : Fin d, ‖u l‖ ^ 2
              = ∑ l : Fin d, γ l ^ 2 * (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 :=
                Finset.sum_congr rfl fun l _ ↦ by
                  rw [PiLp.toLp_apply, NeuralNetwork.layerNorm_apply,
                    NeuralNetwork.layerNorm_apply, Pi.one_apply, Pi.zero_apply, one_mul,
                    add_zero, add_zero, Real.norm_eq_abs, sq_abs, mul_pow]
            _ ≤ ∑ l : Fin d, γ_max ^ 2 * (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 :=
                Finset.sum_le_sum fun l _ ↦ by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  exact sq_le_sq' (abs_le.mp (hγ l)).1 (abs_le.mp (hγ l)).2
            _ = γ_max ^ 2 * ∑ l : Fin d, (NeuralNetwork.layerNorm eps 1 0 x l) ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ γ_max ^ 2 * (d : ℝ) :=
                mul_le_mul_of_nonneg_left hunit_sq (sq_nonneg _)
            _ = (Real.sqrt d * γ_max) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
        calc
          Real.sqrt (∑ l : Fin d, ‖u l‖ ^ 2)
            ≤ Real.sqrt ((Real.sqrt d * γ_max) ^ 2) := Real.sqrt_le_sqrt hsum_u
          _ = Real.sqrt d * γ_max := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hγ_nn)
      have hv_norm : ‖v‖ ≤ Real.sqrt d * β_max := by
        rw [EuclideanSpace.norm_eq]
        have hsum_v : ∑ l : Fin d, ‖v l‖ ^ 2 ≤ (Real.sqrt d * β_max) ^ 2 := by
          calc
            ∑ l : Fin d, ‖v l‖ ^ 2
              = ∑ l : Fin d, β l ^ 2 :=
                Finset.sum_congr rfl fun l _ ↦ by simp [v, Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ _l : Fin d, β_max ^ 2 :=
                Finset.sum_le_sum fun l _ ↦
                  sq_le_sq' (abs_le.mp (hβ l)).1 (abs_le.mp (hβ l)).2
            _ = (Real.sqrt d * β_max) ^ 2 := by
                simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
        calc
          Real.sqrt (∑ l : Fin d, ‖v l‖ ^ 2)
            ≤ Real.sqrt ((Real.sqrt d * β_max) ^ 2) := Real.sqrt_le_sqrt hsum_v
          _ = Real.sqrt d * β_max := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hβ_nn)
      have huv : ‖u + v‖ ≤ Real.sqrt d * (γ_max + β_max) :=
        (norm_add_le u v).trans (by
          calc
            ‖u‖ + ‖v‖ ≤ Real.sqrt d * γ_max + Real.sqrt d * β_max := add_le_add hu_norm hv_norm
            _ = Real.sqrt d * (γ_max + β_max) := by ring)
      have hsq_eq : ∑ l : Fin d, colVec (layerNormMat eps γ β Y) j l ^ 2 = ‖u + v‖ ^ 2 := by
        rw [← hcol_eq, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) huv 2
    calc
      ‖layerNormMat eps γ β Y‖ ≤ Real.sqrt n * (Real.sqrt d * (γ_max + β_max)) :=
        frobenius_norm_le_of_colVec_sq_le (layerNormMat eps γ β Y) hC_nn hcol
      _ = Real.sqrt (n * d) * (γ_max + β_max) := by
        rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have h0 : ‖layerNormMat eps γ β Y‖ = 0 := by
      have hsq : ‖layerNormMat eps γ β Y‖ ^ 2 = 0 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        simp
      exact sq_eq_zero_iff.mp hsq
    rw [h0]
    simp

/-- Frobenius norm bound on a single Peri-LN attention residual `periLNAttn eps (blocks i) X`
for any `0 ≤ eps`. -/
theorem periLNAttn_frobenius_le {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNAttn eps (blocks i) X‖ ≤
      Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) := by
  rw [periLNAttn_def, layerNormAffineMat_def]
  exact layerNormMat_frobenius_le heps (blocks i).lnAttnOut.gain (blocks i).lnAttnOut.bias
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periGammaMax_attn_apply_le blocks i l)
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periBetaMax_attn_apply_le blocks i l) _

/-- Frobenius norm bound on a single Peri-LN feed-forward residual `periLNFFN eps (blocks i) X`
for any `0 ≤ eps`. -/
theorem periLNFFN_frobenius_le {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (i : Fin D)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNFFN eps (blocks i) X‖ ≤
      Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) := by
  rw [periLNFFN_def, layerNormAffineMat_def]
  exact layerNormMat_frobenius_le heps (blocks i).lnFFNOut.gain (blocks i).lnFFNOut.bias
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periGammaMax_ffn_apply_le blocks i l)
    (fun l ↦ by simpa only [Real.norm_eq_abs] using periBetaMax_ffn_apply_le blocks i l) _

/-- Linear-in-depth Frobenius norm growth bound for `Δt`-scaled Peri-LN Transformer rollouts
when `0 ≤ dt` and `0 ≤ eps`. -/
theorem periLNRolloutScaled_frobenius_le {d k H d_ff n D : ℕ} {dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNRolloutScaled dt eps blocks X0‖ ≤
      ‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) := by
  induction D with
  | zero =>
      rw [periLNRolloutScaled_zero_eq]
      simp
  | succ D ih =>
      let blocks' : Fin D → PeriLNBlock d k H d_ff := fun i ↦ blocks i.castSucc
      let blk : PeriLNBlock d k H d_ff := blocks (Fin.last D)
      let X_D := periLNRolloutScaled dt eps blocks' X0
      let U := X_D + dt • periLNAttn eps blk X_D
      have ha : ‖periLNAttn eps blk X_D‖ ≤
          Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) :=
        periLNAttn_frobenius_le heps blocks (Fin.last D) X_D
      have hf : ‖periLNFFN eps blk U‖ ≤
          Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) :=
        periLNFFN_frobenius_le heps blocks (Fin.last D) U
      have hsub : periGammaMax blocks' + periBetaMax blocks' ≤
          periGammaMax blocks + periBetaMax blocks :=
        add_le_add (periGammaMax_castSucc_le blocks) (periBetaMax_castSucc_le blocks)
      have hcoeff : 0 ≤ 2 * (D : ℝ) * dt * Real.sqrt (n * d) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg D)) hdt)
          (Real.sqrt_nonneg _)
      have hih : ‖X_D‖ ≤ ‖X0‖ +
          2 * (D : ℝ) * dt * Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) :=
        (ih blocks').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub hcoeff))
      have hnorm_dt : ‖dt‖ = dt := Real.norm_of_nonneg hdt
      rw [periLNRolloutScaled_succ_eq, periLNBlockStepScaled_eq]
      calc
        ‖U + dt • periLNFFN eps blk U‖
          ≤ ‖U‖ + ‖dt • periLNFFN eps blk U‖ := norm_add_le _ _
        _ ≤ (‖X_D‖ + ‖dt • periLNAttn eps blk X_D‖) + ‖dt • periLNFFN eps blk U‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖X_D‖ + dt * ‖periLNAttn eps blk X_D‖ + dt * ‖periLNFFN eps blk U‖ := by
            simp only [norm_smul, hnorm_dt]
        _ ≤ (‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
                (periGammaMax blocks + periBetaMax blocks)) +
              dt * (Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks)) +
              dt * (Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks)) :=
            add_le_add (add_le_add hih (mul_le_mul_of_nonneg_left ha hdt))
              (mul_le_mul_of_nonneg_left hf hdt)
        _ = ‖X0‖ + 2 * ((D + 1 : ℕ) : ℝ) * dt * Real.sqrt (n * d) *
              (periGammaMax blocks + periBetaMax blocks) := by
            push_cast; ring

/-- Linear-in-depth growth bound on `meanAbs` for `Δt`-scaled Peri-LN Transformer rollouts
when `0 < n`, `0 < d`, `0 ≤ dt`, and `0 ≤ eps`. -/
theorem periLNRolloutScaled_meanAbs_le {d k H d_ff n D : ℕ} (hn : 0 < n) (hd : 0 < d)
    {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    meanAbs (periLNRolloutScaled dt eps blocks X0) ≤
      ‖X0‖ / Real.sqrt (n * d) +
        2 * (D : ℝ) * dt * (periGammaMax blocks + periBetaMax blocks) := by
  have hnd_pos : 0 < Real.sqrt (n * d) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd))
  have hF := periLNRolloutScaled_frobenius_le hdt heps blocks X0
  calc
    meanAbs (periLNRolloutScaled dt eps blocks X0)
      ≤ ‖periLNRolloutScaled dt eps blocks X0‖ / Real.sqrt (n * d) :=
        meanAbs_le_frobenius_div_sqrt hd hn _
    _ ≤ (‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
          (periGammaMax blocks + periBetaMax blocks)) / Real.sqrt (n * d) :=
        div_le_div_of_nonneg_right hF hnd_pos.le
    _ = ‖X0‖ / Real.sqrt (n * d) +
          2 * (D : ℝ) * dt * (periGammaMax blocks + periBetaMax blocks) := by
        rw [add_div]
        congr 1
        field_simp [hnd_pos.ne']

/-- Quadratic-in-depth growth bound on `entryVar` for `Δt`-scaled Peri-LN Transformer rollouts
when `1 < n * d`, `0 ≤ dt`, and `0 ≤ eps`. -/
theorem periLNRolloutScaled_entryVar_le {d k H d_ff n D : ℕ} (hnd : 1 < n * d)
    {dt eps : ℝ} (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    entryVar (periLNRolloutScaled dt eps blocks X0) ≤
      (‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
        (periGammaMax blocks + periBetaMax blocks)) ^ 2 / (((n * d : ℕ) : ℝ) - 1) := by
  have hden_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) - 1 := by
    have h1 : (1 : ℝ) < ((n * d : ℕ) : ℝ) := by exact_mod_cast hnd
    linarith
  have hF := periLNRolloutScaled_frobenius_le hdt heps blocks X0
  have hF_sq : ‖periLNRolloutScaled dt eps blocks X0‖ ^ 2 ≤
      (‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
        (periGammaMax blocks + periBetaMax blocks)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hF 2
  exact (entryVar_le_frobenius_sq_div hnd _).trans
    (div_le_div_of_nonneg_right hF_sq hden_pos.le)

/-- Linear-in-depth Frobenius norm growth bound for standard (`Δt = 1`) Peri-LN Transformer
rollouts when `0 ≤ eps`. -/
theorem periLNRollout_frobenius_le {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    ‖periLNRollout eps blocks X0‖ ≤
      ‖X0‖ + 2 * (D : ℝ) * Real.sqrt (n * d) * (periGammaMax blocks + periBetaMax blocks) := by
  simpa only [periLNRolloutScaled_one, mul_one] using
    periLNRolloutScaled_frobenius_le zero_le_one heps blocks X0

/-- Linear-in-depth growth bound on `meanAbs` for standard (`Δt = 1`) Peri-LN Transformer rollouts
when `0 < n`, `0 < d`, and `0 ≤ eps`. -/
theorem periLNRollout_meanAbs_le {d k H d_ff n D : ℕ} (hn : 0 < n) (hd : 0 < d)
    {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    meanAbs (periLNRollout eps blocks X0) ≤
      ‖X0‖ / Real.sqrt (n * d) + 2 * (D : ℝ) * (periGammaMax blocks + periBetaMax blocks) := by
  simpa only [periLNRolloutScaled_one, mul_one] using
    periLNRolloutScaled_meanAbs_le hn hd zero_le_one heps blocks X0

/-- Quadratic-in-depth growth bound on `entryVar` for standard (`Δt = 1`) Peri-LN Transformer
rollouts when `1 < n * d` and `0 ≤ eps`. -/
theorem periLNRollout_entryVar_le {d k H d_ff n D : ℕ} (hnd : 1 < n * d)
    {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff) (X0 : Matrix (Fin d) (Fin n) ℝ) :
    entryVar (periLNRollout eps blocks X0) ≤
      (‖X0‖ + 2 * (D : ℝ) * Real.sqrt (n * d) *
        (periGammaMax blocks + periBetaMax blocks)) ^ 2 / (((n * d : ℕ) : ℝ) - 1) := by
  simpa only [periLNRolloutScaled_one, mul_one] using
    periLNRolloutScaled_entryVar_le hnd zero_le_one heps blocks X0

end PeriLNGrowth

/-! ### Measurability, Continuity, and Datawise Variance Growth -/

section DatawiseVariance

private lemma measurable_colVec {d n : ℕ} (j : Fin n) :
    Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦ colVec X j) :=
  measurable_pi_iff.mpr fun r ↦ Matrix.measurable_apply (i := r) (j := j)

private lemma measurable_coordMean {d : ℕ} :
    Measurable (NeuralNetwork.coordMean (d := d)) := by
  change Measurable (fun x : Fin d → ℝ ↦ (∑ i : Fin d, x i) / d)
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _

private lemma measurable_coordVar {d : ℕ} :
    Measurable (NeuralNetwork.coordVar (d := d)) := by
  change Measurable (fun x : Fin d → ℝ ↦ (∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2) / d)
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  exact ((measurable_pi_apply i).sub measurable_coordMean).pow_const 2

private lemma measurable_layerNorm {d : ℕ} (eps : ℝ) (γ β : Fin d → ℝ) :
    Measurable (NeuralNetwork.layerNorm eps γ β) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable (fun x : Fin d → ℝ ↦
    γ i * ((x i - NeuralNetwork.coordMean x) /
      Real.sqrt (NeuralNetwork.coordVar x + eps)) + β i)
  have hden : Measurable (fun x : Fin d → ℝ ↦ Real.sqrt (NeuralNetwork.coordVar x + eps)) :=
    Real.continuous_sqrt.measurable.comp (measurable_coordVar.add measurable_const)
  have hnum : Measurable (fun x : Fin d → ℝ ↦ x i - NeuralNetwork.coordMean x) :=
    (measurable_pi_apply i).sub measurable_coordMean
  exact (measurable_const.mul (hnum.div hden)).add measurable_const

private lemma measurable_layerNormMat {d n : ℕ} (eps : ℝ) (γ β : Fin d → ℝ) :
    Measurable (layerNormMat eps γ β (n := n)) :=
  Matrix.measurable_iff.mpr fun r j ↦ by
    have h : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
        NeuralNetwork.layerNorm eps γ β (colVec X j) r) :=
      (measurable_pi_apply r).comp ((measurable_layerNorm eps γ β).comp (measurable_colVec j))
    simpa only [layerNormMat_apply] using h

private lemma measurable_matrixMul_left {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    Measurable (fun X : Matrix (Fin m) (Fin n) ℝ ↦ A * X) := by
  refine Matrix.measurable_iff.mpr fun r j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun s _ ↦ measurable_const.mul Matrix.measurable_apply

private lemma measurable_attnScoreMat {d k n : ℕ} (head : AttnHead d k) :
    Measurable (attnScoreMat head (n := n)) := by
  refine Matrix.measurable_iff.mpr fun l j ↦ ?_
  simp only [attnScoreMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine (Finset.measurable_sum Finset.univ fun s _ ↦ ?_).div_const _
  exact (Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.mul Matrix.measurable_apply).mul
    (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul Matrix.measurable_apply)

private lemma measurable_attnWeightsMat {d k n : ℕ} (head : AttnHead d k) :
    Measurable (attnWeightsMat head (n := n)) := by
  refine Matrix.measurable_iff.mpr fun l j ↦ ?_
  simp only [attnWeightsMat_apply, Finset.softmax_apply]
  have hscore (l' : Fin n) : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
      attnScoreMat head X l' j) :=
    Matrix.measurable_apply.comp (measurable_attnScoreMat head)
  have hexp (l' : Fin n) : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦
      Real.exp (attnScoreMat head X l' j)) :=
    Real.continuous_exp.measurable.comp (hscore l')
  exact (hexp l).div (Finset.measurable_sum Finset.univ fun l' _ ↦ hexp l')

private lemma measurable_selfAttnHead {d k n : ℕ} (head : AttnHead d k) :
    Measurable (selfAttnHead head (n := n)) := by
  refine Matrix.measurable_iff.mpr fun r j ↦ ?_
  simp only [selfAttnHead_apply, Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  have hleft : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦ (head.W * head.V * X) r l) :=
    Matrix.measurable_apply.comp (measurable_matrixMul_left (head.W * head.V))
  have hright : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦ attnWeightsMat head X l j) :=
    Matrix.measurable_apply.comp (measurable_attnWeightsMat head)
  exact hleft.mul hright

private lemma measurable_selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H) :
    Measurable (selfAttnMat mha (n := n)) := by
  refine Matrix.measurable_iff.mpr fun r j ↦ ?_
  simp only [selfAttnMat_apply]
  exact Finset.measurable_sum Finset.univ fun h _ ↦
    Matrix.measurable_apply.comp (measurable_selfAttnHead (mha.heads h))

private lemma measurable_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (hact : Measurable ffn.act) :
    Measurable (ffnMat ffn (n := n)) := by
  refine Matrix.measurable_iff.mpr fun r j ↦ ?_
  simp_rw [ffnMat_eq_mul_act, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul ?_
  exact hact.comp (Matrix.measurable_apply.comp (measurable_matrixMul_left ffn.W1))

private lemma measurable_layerNormAffineMat {d n : ℕ} (ln : NeuralNetwork.LayerNormAffine d)
    (eps : ℝ) :
    Measurable (layerNormAffineMat eps ln (n := n)) := by
  have heq : layerNormAffineMat eps ln (n := n) = layerNormMat eps ln.gain ln.bias :=
    funext fun X ↦ layerNormAffineMat_def eps ln X
  rw [heq]
  exact measurable_layerNormMat eps ln.gain ln.bias

/-- Measurability of a single `Δt`-scaled Peri-LN block transition for any `eps : ℝ` and
measurable activation `blk.ffn.act`. -/
theorem measurable_periLNBlockStepScaled {d k H d_ff n : ℕ} (dt eps : ℝ)
    (blk : PeriLNBlock d k H d_ff) (hact : Measurable blk.ffn.act) :
    Measurable (periLNBlockStepScaled dt eps blk (n := n)) := by
  have hattn : Measurable (periLNAttn eps blk (n := n)) := by
    have heq : periLNAttn eps blk (n := n) =
        fun X ↦ layerNormAffineMat eps blk.lnAttnOut
          (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) :=
      funext fun X ↦ periLNAttn_def eps blk X
    rw [heq]
    exact (measurable_layerNormAffineMat blk.lnAttnOut eps).comp
      ((measurable_selfAttnMat blk.attn).comp (measurable_layerNormAffineMat blk.lnAttnIn eps))
  have hU : Measurable (fun X : Matrix (Fin d) (Fin n) ℝ ↦ X + dt • periLNAttn eps blk X) :=
    Matrix.measurable_iff.mpr fun r j ↦
      Matrix.measurable_apply.add (measurable_const.mul (Matrix.measurable_apply.comp hattn))
  have hffn : Measurable (periLNFFN eps blk (n := n)) := by
    have heq : periLNFFN eps blk (n := n) =
        fun X ↦ layerNormAffineMat eps blk.lnFFNOut
          (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) :=
      funext fun X ↦ periLNFFN_def eps blk X
    rw [heq]
    exact (measurable_layerNormAffineMat blk.lnFFNOut eps).comp
      ((measurable_ffnMat blk.ffn hact).comp (measurable_layerNormAffineMat blk.lnFFNIn eps))
  have hfull : periLNBlockStepScaled dt eps blk (n := n) =
      fun X ↦ (X + dt • periLNAttn eps blk X) +
        dt • periLNFFN eps blk (X + dt • periLNAttn eps blk X) := by
    ext X r j; rw [periLNBlockStepScaled_eq]
  rw [hfull]
  exact Matrix.measurable_iff.mpr fun r j ↦
    (Matrix.measurable_apply.comp hU).add
      (measurable_const.mul (Matrix.measurable_apply.comp (hffn.comp hU)))

/-- Measurability of a depth-`D` `Δt`-scaled Peri-LN Transformer rollout for any `eps : ℝ` when
every block activation `(blocks i).ffn.act` is measurable. -/
theorem measurable_periLNRolloutScaled {d k H d_ff n D : ℕ} (dt eps : ℝ)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act) :
    Measurable (periLNRolloutScaled dt eps blocks (n := n)) := by
  induction D with
  | zero =>
      have h0 : periLNRolloutScaled dt eps blocks (n := n) = id := by
        ext X r j; rw [periLNRolloutScaled_zero_eq]; rfl
      rw [h0]
      exact measurable_id
  | succ D ih =>
      have hrec : periLNRolloutScaled dt eps blocks (n := n) =
          fun X0 ↦ periLNBlockStepScaled dt eps (blocks (Fin.last D))
            (periLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0) := by
        ext X0 r j; rw [periLNRolloutScaled_succ_eq]
      rw [hrec]
      exact (measurable_periLNBlockStepScaled dt eps (blocks (Fin.last D))
        (hact (Fin.last D))).comp (ih _ fun i ↦ hact i.castSucc)

private lemma continuous_colVec {d n : ℕ} (j : Fin n) :
    Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ colVec X j) :=
  continuous_pi fun r ↦ continuous_apply_apply r j

private lemma continuous_coordMean {d : ℕ} :
    Continuous (NeuralNetwork.coordMean (d := d)) := by
  change Continuous (fun x : Fin d → ℝ ↦ (∑ i : Fin d, x i) / d)
  exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).div_const _

private lemma continuous_coordVar {d : ℕ} :
    Continuous (NeuralNetwork.coordVar (d := d)) := by
  change Continuous (fun x : Fin d → ℝ ↦ (∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2) / d)
  refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).div_const _
  exact ((continuous_apply i).sub continuous_coordMean).pow 2

private lemma continuous_layerNorm {d : ℕ} {eps : ℝ} (heps : 0 < eps) (γ β : Fin d → ℝ) :
    Continuous (NeuralNetwork.layerNorm eps γ β) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun x : Fin d → ℝ ↦
    γ i * ((x i - NeuralNetwork.coordMean x) /
      Real.sqrt (NeuralNetwork.coordVar x + eps)) + β i)
  have hden : Continuous (fun x : Fin d → ℝ ↦ Real.sqrt (NeuralNetwork.coordVar x + eps)) :=
    (continuous_coordVar.add continuous_const).sqrt
  have hden_ne : ∀ x : Fin d → ℝ,
      Real.sqrt (NeuralNetwork.coordVar x + eps) ≠ 0 := fun x ↦
    (Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos x heps)).ne'
  exact (continuous_const.mul
    (((continuous_apply i).sub continuous_coordMean).div hden hden_ne)).add continuous_const

private lemma continuous_layerNormMat {d n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (γ β : Fin d → ℝ) : Continuous (layerNormMat eps γ β (n := n)) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  have h : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦
      NeuralNetwork.layerNorm eps γ β (colVec X j) r) :=
    (continuous_apply r).comp ((continuous_layerNorm heps γ β).comp (continuous_colVec j))
  simpa only [layerNormMat_apply] using h

private lemma continuous_layerNormAffineMat {d n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (ln : NeuralNetwork.LayerNormAffine d) :
    Continuous (layerNormAffineMat eps ln (n := n)) := by
  have heq : layerNormAffineMat eps ln (n := n) = layerNormMat eps ln.gain ln.bias :=
    funext fun X ↦ layerNormAffineMat_def eps ln X
  rw [heq]
  exact continuous_layerNormMat heps ln.gain ln.bias

private lemma continuous_matrixMul_left {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    Continuous (fun X : Matrix (Fin m) (Fin n) ℝ ↦ A * X) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun s _ ↦
    continuous_const.mul (continuous_apply_apply s j)

private lemma continuous_attnScoreMat {d k n : ℕ} (head : AttnHead d k) :
    Continuous (attnScoreMat head (n := n)) := by
  refine continuous_pi fun l ↦ continuous_pi fun j ↦ ?_
  simp only [attnScoreMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine (continuous_finsetSum Finset.univ fun s _ ↦ ?_).div_const _
  exact (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul (continuous_apply_apply r l)).mul
    (continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul (continuous_apply_apply r j))

private lemma continuous_attnWeightsMat {d k n : ℕ} (head : AttnHead d k) :
    Continuous (attnWeightsMat head (n := n)) := by
  by_cases hn : 0 < n
  · refine continuous_pi fun l ↦ continuous_pi fun j ↦ ?_
    simp only [attnWeightsMat_apply, Finset.softmax_apply]
    have hexp (l' : Fin n) : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦
        Real.exp (attnScoreMat head X l' j)) :=
      Real.continuous_exp.comp ((continuous_apply_apply l' j).comp (continuous_attnScoreMat head))
    refine (hexp l).div (continuous_finsetSum Finset.univ fun l' _ ↦ hexp l') fun X ↦ ?_
    exact (Finset.sum_exp_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _).ne'
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact continuous_of_discreteTopology

private lemma continuous_selfAttnHead {d k n : ℕ} (head : AttnHead d k) :
    Continuous (selfAttnHead head (n := n)) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp only [selfAttnHead_apply, Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
  exact ((continuous_apply_apply r l).comp (continuous_matrixMul_left (head.W * head.V))).mul
    ((continuous_apply_apply l j).comp (continuous_attnWeightsMat head))

private lemma continuous_selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H) :
    Continuous (selfAttnMat mha (n := n)) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp only [selfAttnMat_apply]
  exact continuous_finsetSum Finset.univ fun h _ ↦
    (continuous_apply_apply r j).comp (continuous_selfAttnHead (mha.heads h))

private lemma continuous_ffnMat {d d_ff n : ℕ} (ffn : MatrixFFN d d_ff)
    (hact : Continuous ffn.act) :
    Continuous (ffnMat ffn (n := n)) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp_rw [ffnMat_eq_mul_act, Matrix.mul_apply, Matrix.of_apply]
  refine continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul ?_
  exact hact.comp ((continuous_apply_apply a j).comp (continuous_matrixMul_left ffn.W1))

/-- Continuity of a depth-`D` `Δt`-scaled Peri-LN Transformer rollout when `0 < eps` and every
block activation `(blocks i).ffn.act` is continuous. -/
theorem continuous_periLNRolloutScaled {d k H d_ff n D : ℕ} (dt : ℝ) {eps : ℝ}
    (heps : 0 < eps) (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Continuous (blocks i).ffn.act) :
    Continuous (periLNRolloutScaled dt eps blocks (n := n)) := by
  have hstep (blk : PeriLNBlock d k H d_ff) (hblk : Continuous blk.ffn.act) :
      Continuous (periLNBlockStepScaled dt eps blk (n := n)) := by
    have hattn : Continuous (periLNAttn eps blk (n := n)) := by
      have heq : periLNAttn eps blk (n := n) =
          fun X ↦ layerNormAffineMat eps blk.lnAttnOut
            (selfAttnMat blk.attn (layerNormAffineMat eps blk.lnAttnIn X)) :=
        funext fun X ↦ periLNAttn_def eps blk X
      rw [heq]
      exact (continuous_layerNormAffineMat heps blk.lnAttnOut).comp
        ((continuous_selfAttnMat blk.attn).comp (continuous_layerNormAffineMat heps blk.lnAttnIn))
    have hU : Continuous (fun X : Matrix (Fin d) (Fin n) ℝ ↦ X + dt • periLNAttn eps blk X) :=
      continuous_id.add (hattn.const_smul dt)
    have hffn : Continuous (periLNFFN eps blk (n := n)) := by
      have heq : periLNFFN eps blk (n := n) =
          fun X ↦ layerNormAffineMat eps blk.lnFFNOut
            (ffnMat blk.ffn (layerNormAffineMat eps blk.lnFFNIn X)) :=
        funext fun X ↦ periLNFFN_def eps blk X
      rw [heq]
      exact (continuous_layerNormAffineMat heps blk.lnFFNOut).comp
        ((continuous_ffnMat blk.ffn hblk).comp (continuous_layerNormAffineMat heps blk.lnFFNIn))
    have hfull : periLNBlockStepScaled dt eps blk (n := n) =
        fun X ↦ (X + dt • periLNAttn eps blk X) +
          dt • periLNFFN eps blk (X + dt • periLNAttn eps blk X) := by
      ext X r j; rw [periLNBlockStepScaled_eq]
    rw [hfull]
    exact hU.add ((hffn.comp hU).const_smul dt)
  induction D with
  | zero =>
      have h0 : periLNRolloutScaled dt eps blocks (n := n) = id := by
        ext X r j; rw [periLNRolloutScaled_zero_eq]; rfl
      rw [h0]
      exact continuous_id
  | succ D ih =>
      have hrec : periLNRolloutScaled dt eps blocks (n := n) =
          fun X0 ↦ periLNBlockStepScaled dt eps (blocks (Fin.last D))
            (periLNRolloutScaled dt eps (fun i : Fin D ↦ blocks i.castSucc) X0) := by
        ext X0 r j; rw [periLNRolloutScaled_succ_eq]
      rw [hrec]
      exact (hstep (blocks (Fin.last D)) (hact (Fin.last D))).comp
        (ih _ fun i ↦ hact i.castSucc)

/-- Quadratic-in-depth datawise entry variance bound for `Δt`-scaled Peri-LN Transformer rollouts
over any probability measure `P` with finite second Frobenius moment. -/
theorem periLNRolloutScaled_datawise_variance_le {d k H d_ff n D : ℕ} {dt eps : ℝ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (P : MeasureTheory.Measure (Matrix (Fin d) (Fin n) ℝ)) [MeasureTheory.IsProbabilityMeasure P]
    (hX2 : MeasureTheory.Integrable (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ ‖X0‖ ^ 2) P)
    (r : Fin d) (j : Fin n) :
    ProbabilityTheory.variance (fun X0 ↦ periLNRolloutScaled dt eps blocks X0 r j) P ≤
      ∫ X0, (‖X0‖ + 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
        (periGammaMax blocks + periBetaMax blocks)) ^ 2 ∂P := by
  set B : ℝ := 2 * (D : ℝ) * dt * Real.sqrt (n * d) *
    (periGammaMax blocks + periBetaMax blocks)
  set f : Matrix (Fin d) (Fin n) ℝ → ℝ := fun X0 ↦ periLNRolloutScaled dt eps blocks X0 r j
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (Nat.cast_nonneg D)) hdt) (Real.sqrt_nonneg _))
    (add_nonneg (periGammaMax_nonneg blocks) (periBetaMax_nonneg blocks))
  have hf_meas : Measurable f :=
    Matrix.measurable_apply.comp (measurable_periLNRolloutScaled dt eps blocks hact)
  have hvar_le : ProbabilityTheory.variance f P ≤ ∫ X0, f X0 ^ 2 ∂P :=
    ProbabilityTheory.variance_le_expectation_sq hf_meas.aestronglyMeasurable
  have hnorm_meas : Measurable (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ ‖X0‖) := by
    have hnorm_eq : (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ ‖X0‖) =
        fun X0 ↦ Real.sqrt (∑ a : Fin d, ∑ b : Fin n, X0 a b ^ 2) := by
      ext X0
      rw [← Real.sqrt_sq (norm_nonneg X0), frobenius_norm_sq_eq_sum_sq]
    rw [hnorm_eq]
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun a _ ↦
      Finset.measurable_sum Finset.univ fun b _ ↦ Matrix.measurable_apply.pow_const 2)
  have hX1 : MeasureTheory.Integrable (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ ‖X0‖) P := by
    refine (hX2.add (MeasureTheory.integrable_const (1 : ℝ))).mono'
      hnorm_meas.aestronglyMeasurable (MeasureTheory.ae_of_all P fun X0 ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg X0)]
    dsimp only [Pi.add_apply]
    nlinarith [norm_nonneg X0]
  have hbound_int :
      MeasureTheory.Integrable (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ (‖X0‖ + B) ^ 2) P := by
    have hexp : (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ (‖X0‖ + B) ^ 2) =
        fun X0 ↦ ‖X0‖ ^ 2 + (2 * B) * ‖X0‖ + B ^ 2 := by
      ext X0; ring
    rw [hexp]
    exact (hX2.add (hX1.const_mul (2 * B))).add (MeasureTheory.integrable_const (B ^ 2))
  have hpt : ∀ X0 : Matrix (Fin d) (Fin n) ℝ, f X0 ^ 2 ≤ (‖X0‖ + B) ^ 2 := by
    intro X0
    have h1 : |f X0| ≤ ‖periLNRolloutScaled dt eps blocks X0‖ := by
      simpa only [f, Real.norm_eq_abs] using
        Matrix.norm_apply_le_frobenius_norm (periLNRolloutScaled dt eps blocks X0) r j
    have h2 : ‖periLNRolloutScaled dt eps blocks X0‖ ≤ ‖X0‖ + B :=
      periLNRolloutScaled_frobenius_le hdt heps blocks X0
    have h12 : |f X0| ≤ ‖X0‖ + B := h1.trans h2
    calc
      f X0 ^ 2 = |f X0| ^ 2 := (sq_abs _).symm
      _ ≤ (‖X0‖ + B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h12 2
  have hf2_int : MeasureTheory.Integrable (fun X0 ↦ f X0 ^ 2) P :=
    hbound_int.mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (MeasureTheory.ae_of_all P fun X0 ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt X0)
  exact hvar_le.trans (MeasureTheory.integral_mono hf2_int hbound_int hpt)

/-- Quadratic-in-depth datawise entry variance bound for standard (`Δt = 1`) Peri-LN Transformer
rollouts over any probability measure `P` with finite second Frobenius moment. -/
theorem periLNRollout_datawise_variance_le {d k H d_ff n D : ℕ} {eps : ℝ} (heps : 0 ≤ eps)
    (blocks : Fin D → PeriLNBlock d k H d_ff)
    (hact : ∀ i : Fin D, Measurable (blocks i).ffn.act)
    (P : MeasureTheory.Measure (Matrix (Fin d) (Fin n) ℝ)) [MeasureTheory.IsProbabilityMeasure P]
    (hX2 : MeasureTheory.Integrable (fun X0 : Matrix (Fin d) (Fin n) ℝ ↦ ‖X0‖ ^ 2) P)
    (r : Fin d) (j : Fin n) :
    ProbabilityTheory.variance (fun X0 ↦ periLNRollout eps blocks X0 r j) P ≤
      ∫ X0, (‖X0‖ + 2 * (D : ℝ) * Real.sqrt (n * d) *
        (periGammaMax blocks + periBetaMax blocks)) ^ 2 ∂P := by
  have h := periLNRolloutScaled_datawise_variance_le zero_le_one heps blocks hact P hX2 r j
  simpa only [periLNRolloutScaled_one, mul_one] using h

end DatawiseVariance

/-! ### Non-Degenerate Sanity Instantiation -/

section Witness

/-- Concrete non-degenerate Peri-LN growth witness instantiating the `meanAbs`, `entryVar`, and
datawise `ProbabilityTheory.variance` bounds on a 2-layer (`d = 3, n = 2`) `Real.tanh` Peri-LN
Transformer and a nontrivial 2-point data distribution. -/
theorem exists_nondegenerate_periLN_growth_bounds :
    ∃ (blocks : Fin 2 → PeriLNBlock 3 2 2 4) (X0 : Matrix (Fin 3) (Fin 2) ℝ)
      (P : MeasureTheory.Measure (Matrix (Fin 3) (Fin 2) ℝ)),
      MeasureTheory.IsProbabilityMeasure P ∧
      periLNRollout 1 blocks X0 ≠ X0 ∧
      0 < periGammaMax blocks ∧
      0 < periBetaMax blocks ∧
      meanAbs (periLNRollout 1 blocks X0) ≤
        ‖X0‖ / Real.sqrt ((2 : ℕ) * (3 : ℕ)) +
          2 * (2 : ℝ) * (periGammaMax blocks + periBetaMax blocks) ∧
      entryVar (periLNRollout 1 blocks X0) ≤
        (‖X0‖ + 2 * (2 : ℝ) * Real.sqrt ((2 : ℕ) * (3 : ℕ)) *
          (periGammaMax blocks + periBetaMax blocks)) ^ 2 / (((2 * 3 : ℕ) : ℝ) - 1) ∧
      ProbabilityTheory.variance (fun X ↦ periLNRollout 1 blocks X 0 0) P ≤
        ∫ X, (‖X‖ + 2 * (2 : ℝ) * Real.sqrt ((2 : ℕ) * (3 : ℕ)) *
          (periGammaMax blocks + periBetaMax blocks)) ^ 2 ∂P := by
  obtain ⟨blocks, X0, _, hnorm, _, hact, _, hne, _⟩ := exists_nondegenerate_periLN_rollout
  let P : MeasureTheory.Measure (Matrix (Fin 3) (Fin 2) ℝ) :=
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac X0 +
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-X0)
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, ENNReal.inv_two_add_inv_two]
  have hmeas_act : ∀ i : Fin 2, Measurable (blocks i).ffn.act := fun i ↦ by
    rw [(hact i).2.2]
    exact (NeuralNetwork.contDiff_tanh (k := 0)).continuous.measurable
  have hX2_int : MeasureTheory.Integrable (fun X : Matrix (Fin 3) (Fin 2) ℝ ↦ ‖X‖ ^ 2) P :=
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp))
  have hγ_pos : 0 < periGammaMax blocks := by
    have h0 := (hnorm 0).1 0
    have hle : |(blocks 0).lnAttnOut.gain 0| ≤ periGammaMax blocks := by
      simpa only [Real.norm_eq_abs] using periGammaMax_attn_apply_le blocks 0 0
    exact lt_of_lt_of_le (abs_pos.mpr h0) hle
  have hβ_pos : 0 < periBetaMax blocks := by
    have hne0 := (hnorm 0).2.2.1
    have ⟨l, hl⟩ : ∃ l : Fin 3, (blocks 0).lnAttnOut.bias l ≠ 0 := by
      by_contra h0; push Not at h0; exact hne0 (funext h0)
    have hle : |(blocks 0).lnAttnOut.bias l| ≤ periBetaMax blocks := by
      simpa only [Real.norm_eq_abs] using periBetaMax_attn_apply_le blocks 0 l
    exact lt_of_lt_of_le (abs_pos.mpr hl) hle
  have hma := periLNRollout_meanAbs_le (d := 3) (n := 2) (by norm_num) (by norm_num)
    zero_le_one blocks X0
  have hvar := periLNRollout_entryVar_le (d := 3) (n := 2) (by norm_num) zero_le_one blocks X0
  have hdvar := periLNRollout_datawise_variance_le (d := 3) (n := 2) zero_le_one blocks
    hmeas_act P hX2_int 0 0
  refine ⟨blocks, X0, P, hP_prob, hne, hγ_pos, hβ_pos, ?_, ?_, ?_⟩
  · simpa using hma
  · simpa using hvar
  · simpa using hdvar

/-- Concrete non-degenerate Pre-LN growth witness instantiating both the repaired multiplicative
bound and the unconditional additive bound on a 1-layer (`d = 2, n = 2`) identity-weight
`preLNRMS1HRollout` with nontrivial input `X0 = 1`. -/
theorem exists_nondegenerate_preLN_growth_bounds :
    ∃ (γs : Fin 1 → Fin 2 → ℝ) (heads : Fin 1 → AttnHead 2 2)
      (X0 : Matrix (Fin 2) (Fin 2) ℝ),
      X0 ≠ 0 ∧
      meanAbs (preLNRMS1HRollout γs heads X0) ≤
        (1 + Real.sqrt ((2 : ℕ) * (2 : ℕ)) * 1 * Real.sqrt 2 / 1) ^ 1 /
          Real.sqrt ((2 : ℕ) * (2 : ℕ)) * ‖X0‖ ∧
      meanAbs (preLNRMS1HRollout γs heads ((1 / 100 : ℝ) • X0)) ≤
        ‖(1 / 100 : ℝ) • X0‖ / Real.sqrt ((2 : ℕ) * (2 : ℕ)) +
          (1 : ℝ) * 1 * Real.sqrt 2 := by
  let γs : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let heads : Fin 1 → AttnHead 2 2 := fun _ ↦ ⟨1, 1, 1, 1⟩
  let X0 : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hX0_ne : X0 ≠ 0 := one_ne_zero
  have hγ : ∀ i : Fin 1, vecMaxAbs (γs i) ≤ 1 := by
    intro i
    have hnn : vecMaxAbsNN (γs i) ≤ 1 := Finset.sup_le fun l _ ↦ by
      simp [γs]
    exact NNReal.coe_le_coe.mpr hnn
  have hW : ∀ i : Fin 1, ‖(heads i).W * (heads i).V‖ ≤ Real.sqrt 2 := by
    intro i
    have hsq : ‖(heads i).W * (heads i).V‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [heads, Fin.sum_univ_two]
      norm_num
    refine le_of_eq ?_
    calc
      ‖(heads i).W * (heads i).V‖ = Real.sqrt (‖(heads i).W * (heads i).V‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 2 := by rw [hsq]
  have hcol : ∀ (i : Fin 1) (j : Fin 2),
      (1 : ℝ) ≤ Real.sqrt (∑ r : Fin 2,
        colVec (preLNRMS1HPrefix γs heads X0 i.val i.isLt.le) j r ^ 2) := by
    intro i j
    have hpref : preLNRMS1HPrefix γs heads X0 i.val i.isLt.le = X0 := by
      cases i with
      | mk v hv =>
          obtain rfl : v = 0 := Nat.lt_one_iff.mp hv
          rfl
    rw [hpref]
    fin_cases j <;> simp [X0, Fin.sum_univ_two]
  have hmul := preLNRMS1HRollout_meanAbs_le (d := 2) (n := 2) (by norm_num) (by norm_num)
    γs heads X0 zero_lt_one hcol hγ hW
  have hadd := preLNRMS1HRollout_meanAbs_le_add (d := 2) (n := 2) (by norm_num) (by norm_num)
    γs heads ((1 / 100 : ℝ) • X0) hγ hW
  refine ⟨γs, heads, X0, hX0_ne, hmul, ?_⟩
  simpa using hadd

end Witness

end Papers.arxiv_2510_09904
